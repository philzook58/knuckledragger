"""Run a program fast: its blocks as the cases of a ``kdrag.contrib.wasm`` Stepper."""

from __future__ import annotations

from functools import cache
from operator import add, sub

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
    faulting = [b for b in p.blocks.values() if b.fault is not None]
    halt = None
    if faulting:
        at = [smt.And(p.pc(state) == b.address, b.fault(state)) for b in faulting]
        halt = narrow(smt.Or(*at))
    return Stepper(
        {state: p.state() if init is None else init},
        halt=halt,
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
    return narrow(make(*values))


@cache
def _overflow(op, bits: int) -> kd.Proof:
    """Signed overflow of ``op``, without the extra bit: wasm has no 65-bit numbers."""
    x, y = smt.BitVecs("x y", bits)
    wide = op(smt.SignExt(1, x), smt.SignExt(1, y)) != smt.SignExt(1, op(x, y))
    r = op(x, y)
    signs = (x ^ r) & (y ^ r) if op is add else (x ^ y) & (x ^ r)
    return kd.prove(smt.ForAll([x, y], wide == (signs < 0)))


def narrow(t: smt.ExprRef) -> smt.ExprRef:
    """``t`` with signed overflow computed by the equations ``_overflow``."""
    changes = []
    for u in kd.utils.subterms(t):
        if not smt.is_distinct(u) or not isinstance(u.arg(0), smt.BitVecRef):
            continue
        wide = u.arg(0)
        op = add if smt.is_app_of(wide, smt.Z3_OP_BADD) else sub
        if wide.num_args() != 2 or wide.arg(0).num_args() != 1:
            continue
        x, y = (a.arg(0) for a in wide.children())
        if not isinstance(x, smt.BitVecRef) or not isinstance(y, smt.BitVecRef):
            continue
        equation = _overflow(op, x.size())(x, y).thm
        if equation.arg(0).eq(u):
            changes.append((u, equation.arg(1)))
    # inside out, since the operands can have overflows in them too
    memo: dict[int, tuple[smt.ExprRef, smt.ExprRef]] = {}
    table = {u.get_id(): (u, v) for u, v in changes}

    def worker(t: smt.ExprRef) -> smt.ExprRef:
        if t.get_id() not in memo:
            new = table[t.get_id()][1] if t.get_id() in table else t
            if smt.is_app(new) and new.num_args():
                new = new.decl()(*map(worker, new.children()))
            memo[t.get_id()] = (t, new)
        return memo[t.get_id()][1]

    return worker(t) if changes else t
