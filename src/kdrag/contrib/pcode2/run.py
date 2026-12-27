"""Run a program fast: its blocks as the cases of a ``kdrag.contrib.wasm`` Stepper."""

from __future__ import annotations

from functools import cache
from operator import add, sub

import z3

import kdrag as kd
from kdrag import smt
from kdrag.contrib.wasm.stepper import Stepper

from . import Block, Instruction, Program


def stepper(
    p: Program, state: smt.DatatypeRef, init: smt.DatatypeRef | None = None
) -> Stepper:
    """A machine whose variable ``state`` takes ``p.next`` steps, one block each.

    ``init`` is a closed term, by default zeros. ``run`` stops where ``p.halted`` would.
    """
    halt = None
    faults = [
        smt.And(p.pc(state) == b.address, b.fault(state))
        for b in p.blocks.values()
        if b.fault is not None
    ]
    if faults:
        halt = faster(smt.Or(*faults))
    return Stepper(
        {state: p.state() if init is None else init},
        halt=halt,  # type: ignore
        on=p.pc(state),
        cases={a: {state: effect(p, state, b)} for a, b in p.blocks.items()},
    )


def effect(
    p: Program, state: smt.DatatypeRef, code: Block | Instruction
) -> smt.DatatypeRef:
    """``code.exec(state)`` with the definitions of its instructions unfolded, so
    that a register written twice, such as a flag, is computed once."""
    make = p.State.constructor(0)
    fields = [p.State.accessor(0, i) for i in range(make.arity())]
    values = [f(state) for f in fields]
    for insn in code.instructions if isinstance(code, Block) else [code]:
        defn = kd.kernel.defns[insn.exec]
        (s,) = defn.args
        after = smt.substitute(defn.body, *((f(s), v) for f, v in zip(fields, values)))
        if after.eq(s):  # every path faults, so this never runs
            break
        values = after.children()
    return faster(make(*values))  # type: ignore


@cache
def _overflow(op, bits: int) -> kd.Proof:
    """Signed overflow of ``op``, without the extra bit: wasm has no 65-bit numbers."""
    x, y = smt.BitVecs("x y", bits)
    wide = op(smt.SignExt(1, x), smt.SignExt(1, y)) != smt.SignExt(1, op(x, y))
    r = op(x, y)
    signs = (x ^ r) & (y ^ r) if op is add else (x ^ y) & (x ^ r)
    return kd.prove(smt.ForAll([x, y], wide == (signs < 0)))


@cache
def _parity(popcount: smt.FuncDeclRef) -> kd.Proof:
    """The parity of the low byte, which x86 computes in every comparison, without
    adding up all the bits."""
    x = smt.BitVec("x", popcount.domain(0).size())
    out = popcount.range().size()
    odd = smt.LShR(smt.BitVecVal(0x6996, x.size()), (x ^ smt.LShR(x, 4)) & 15)
    return kd.prove(
        smt.ForAll(x, popcount(x & 0xFF) & 1 == smt.Extract(out - 1, 0, odd) & 1),
        by=popcount.defn,
    )


@cache
def _shift(kind: int, bits: int, by: int) -> kd.Proof:
    """A shift by a constant, without the test for shifting everything out."""
    x, n = smt.BitVec("x", bits), smt.BitVecVal(by, bits)
    high = smt.Extract(bits - 1, by, x)
    if kind == z3.Z3_OP_BSHL:
        rest = smt.Extract(bits - 1 - by, 0, x)
        eq = x << n == smt.Concat(rest, smt.BitVecVal(0, by))
    elif kind == z3.Z3_OP_BLSHR:
        eq = smt.LShR(x, n) == smt.ZeroExt(by, high)
    else:
        eq = x >> n == smt.SignExt(by, high)
    return kd.prove(smt.ForAll(x, eq))


_SHIFTS = (z3.Z3_OP_BSHL, z3.Z3_OP_BLSHR, z3.Z3_OP_BASHR)


def _equation(t: smt.ExprRef) -> smt.BoolRef | None:
    """A proved equation from ``t`` to a term that runs faster, or at all."""
    if smt.is_distinct(t) and isinstance(wide := t.arg(0), smt.BitVecRef):
        op = {z3.Z3_OP_BADD: add, z3.Z3_OP_BSUB: sub}.get(wide.decl().kind())
        if op is not None and all(a.num_args() == 1 for a in wide.children()):
            x, y = (a.arg(0) for a in wide.children())
            if x.sort() == y.sort() and isinstance(x, smt.BitVecRef):
                return _overflow(op, x.size())(x, y).thm
    if smt.is_app(t) and t.decl().kind() in _SHIFTS:
        x, n = t.children()
        if isinstance(n, smt.BitVecNumRef) and 0 < n.as_long() < n.size():
            return _shift(t.decl().kind(), n.size(), n.as_long())(x).thm
    if smt.is_app_of(t, z3.Z3_OP_BAND):
        count = t.arg(0)
        if (
            smt.is_app(count)
            and count.decl().name() == "popcount"
            and smt.is_app_of(count.arg(0), z3.Z3_OP_BAND)
            and count.arg(0).arg(0).size() >= 16
        ):
            return _parity(count.decl())(count.arg(0).arg(0)).thm
    return None


def faster(t: smt.ExprRef) -> smt.ExprRef:
    """``t`` rewritten by the equations of ``_equation``."""
    memo: dict[int, tuple[smt.ExprRef, smt.ExprRef]] = {}

    def worker(t: smt.ExprRef) -> smt.ExprRef:
        if t.get_id() not in memo:
            equation, new = _equation(t), t
            if equation is not None and equation.arg(0).eq(t):
                new = equation.arg(1)
            if smt.is_app(new) and new.num_args():
                new = new.decl()(*map(worker, new.children()))
            memo[t.get_id()] = (t, new)
        return memo[t.get_id()][1]

    return worker(t)
