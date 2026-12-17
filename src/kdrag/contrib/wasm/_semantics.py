"""
One body, two definitions.

Each definition of the interpreter is a Python body over z3 terms. `build`
makes it a `kd.define` for proofs, and also a z3 `RecFunction` in a separate
context, which `smt.simplify` evaluates in C++ on concrete arguments. Tests
that run the evaluation copy therefore check the terms that proofs unfold,
and the recursive definitions never reach a solver in the main context.
"""

from types import FunctionType
from typing import Callable

import z3

import kdrag as kd
import kdrag.smt as smt

_bodies: dict[str, tuple[dict[str, smt.SortRef], smt.SortRef, Callable]] = {}
_context = smt.Context()
_proof: dict[str, smt.FuncDeclRef] = {}  # wasm.f, translated into _context
_evaluation: dict[str, smt.FuncDeclRef] = {}  # wasm.f.eval in _context
_pairs: list[tuple[smt.FuncDeclRef, smt.ExprRef]] = []  # for _swap


def definition(returns: smt.SortRef, **params: smt.SortRef):
    """Register the decorated function as the body of `wasm.<name>`; return its declaration."""

    def wrap(builder: FunctionType) -> smt.FuncDeclRef:
        name = builder.__name__
        assert name not in _bodies, name
        _bodies[name] = (params, returns, builder)
        return smt.Function(f"wasm.{name}", *params.values(), returns)

    return wrap


def build() -> None:
    """Define every registered body, for proofs and for evaluation."""
    defined = {}
    for name, (params, returns, builder) in _bodies.items():
        args = [smt.Const(p, s) for p, s in params.items()]
        body = builder(*args)
        kd.define(f"wasm.{name}", args, body)
        defined[name] = (args, body)
        sorts = [s.translate(_context) for s in [*params.values(), returns]]
        _proof[name] = smt.Function(f"wasm.{name}", *sorts)
        _evaluation[name] = z3.RecFunction(f"wasm.{name}.eval", *sorts)
    for name, f in _proof.items():
        vs = [smt.Var(i, f.domain(i)) for i in range(f.arity())]
        _pairs.append((f, _evaluation[name](*vs)))
    for name, (args, body) in defined.items():
        z3.RecAddDefinition(
            _evaluation[name],
            [a.translate(_context) for a in args],
            _swap(body.translate(_context)),
        )


def _swap(t: smt.ExprRef) -> smt.ExprRef:
    """Replace the proof declarations by the evaluation ones, in `_context`."""
    return smt.substitute_funs(t, *_pairs)


def call(f: smt.FuncDeclRef, *args: smt.ExprRef) -> smt.ExprRef | None:
    """
    Evaluate `f(*args)` for arguments free of definitions, or None if z3
    stops short of a constructor application.

    z3 unfolds a call only once its arguments are values, so for `run`,
    which returns its argument, a constructor application is a value.
    """
    g = _evaluation[f.name().removeprefix("wasm.")]
    out = smt.simplify(g(*[a.translate(_context) for a in args]))
    if out.decl().kind() != z3.Z3_OP_DT_CONSTRUCTOR:
        return None
    return out.translate(smt.main_ctx())
