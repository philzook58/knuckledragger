"""
Straight-line floating-point programs as relations.

Write a float computation as a real expression with a rounding marker around each operation,
e.g. `r(1 - r(r(x * x) / 2))` for `r = rn(binary32)`. `relational` turns it into the form the
theorems are stated in: one fresh real per rounding and an `rnd_n_pt` hypothesis tying it to the
exact value of its argument. The same marked expression prints to Gappa (`solvers.gappa`), which
proposes bounds that a kdrag proof then establishes.
"""

import functools

import kdrag.smt as smt
import kdrag.solvers.gappa as gappa
from kdrag.contrib.float.flt import FLT_format
from kdrag.contrib.float.rnd import rnd_n_pt

_formats: dict[str, tuple[int, int]] = {}


@functools.cache
def rn(fmt: tuple[int, int]) -> smt.FuncDeclRef:
    """
    The rounding marker for an FLT format (precision, emin): round to nearest, any tie-breaking.

    >>> rn((24, -149))
    rn_24_m149
    """
    p, emin = fmt
    f = smt.Function(f"rn_{p}_m{-emin}", smt.RealSort(), smt.RealSort())
    _formats[f.name()] = fmt
    gappa.rounding_ops[f.name()] = f"float<{p},{emin},ne>"
    return f


def relational(
    e: smt.ArithRef, prefix: str = "t"
) -> tuple[smt.ArithRef, list[smt.ArithRef], list[smt.BoolRef]]:
    """
    Replace each rounding marker, innermost first, by a fresh real.
    Returns the result, the fresh reals in evaluation order, and their `rnd_n_pt` hypotheses.
    A repeated subterm is one computed value, so it gets one variable.

    >>> x = smt.Real("x")
    >>> r = rn((24, -149))
    >>> relational(r(1 - r(x * x)))
    (t1, [t0, t1], [rnd_n_pt(FLT_format(24, -149), x*x, t0), rnd_n_pt(FLT_format(24, -149), 1 - t0, t1)])
    """
    vs: list[smt.ArithRef] = []
    hyps: list[smt.BoolRef] = []
    cache: dict[int, smt.ExprRef] = {}

    def worker(e):
        key = e.get_id()
        if key in cache:
            return cache[key]
        if smt.is_app(e) and e.decl().name() in _formats:
            arg = worker(e.arg(0))
            t = smt.Real(f"{prefix}{len(vs)}")
            hyps.append(rnd_n_pt(FLT_format(*_formats[e.decl().name()]), arg, t))
            vs.append(t)
            res = t
        elif smt.is_app(e) and e.num_args() > 0:
            res = e.decl()(*[worker(c) for c in e.children()])
        else:
            res = e
        cache[key] = res
        return res

    return worker(e), vs, hyps
