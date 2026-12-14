"""Certified enclosures. Python selects endpoints, Knuckledragger checks them."""

from fractions import Fraction
from kdrag import Theorem, prove
from kdrag.smt import ForAll, Int, Real, RealVal, ToReal, simplify, is_rational_value
import kdrag.real as R
from kdrag.contrib.analysis.sine import (
    sin_series,
    sin_terms,
    sin_terms_zero,
    sin_terms_succ,
    abs_sin_terms_succ,
    has_sum_sin_terms,
)
from kdrag.contrib.analysis.series import has_sum_error_of_geometric_decay
from kdrag.real.rseq import cumsum, cumsum_succ

x, n = Real("x"), Int("n")
a = sin_terms(x)
sixth = RealVal("1/6")


@Theorem(
    ForAll(
        [x, n],
        R.abs(x) <= 1,
        n >= 0,
        R.abs(sin_series(x) - cumsum(a)[n]) <= 6 * R.abs(a[n]) / 5,
    )
)
def sin_tail(l):
    """For n retained terms the first omitted term controls the whole tail."""
    u, k = l.fixes()
    l.intros()
    terms = sin_terms(u)
    l.have(u * u <= 1, by=[R.abs.defn(u)])
    l.have(ForAll(n, n >= k, R.abs(terms[n + 1]) <= sixth * R.abs(terms[n])))
    i = l.fix()
    l.intro()
    l.have(u * u / (ToReal(2 * i + 2) * ToReal(2 * i + 3)) <= sixth, by=[])
    l.auto(by=[abs_sin_terms_succ(u, i), R.abs_pos(terms[i])])
    l.auto(
        by=[
            has_sum_sin_terms(u),
            has_sum_error_of_geometric_decay(terms, sixth, k, sin_series(u)),
        ]
    )


def _rational(q):
    if isinstance(q, (int, str, Fraction)) and not isinstance(q, bool):
        q = RealVal(str(Fraction(q)))
    if not is_rational_value(q):
        raise TypeError("expected an exact rational")
    return q


def sine_bounds(q):
    """Yield icc proofs for sin_series(q), starting with zero terms, |q| <= 1."""
    q = _rational(q)
    if abs(q.as_fraction()) > 1:
        raise ValueError("sine argument outside [-1,1]")
    terms = sin_terms(q)
    v = sin_series(q)
    t, s = q, RealVal(0)
    tp = sin_terms_zero(q)
    sp = prove(cumsum(terms)[0] == s, by=[cumsum.defn(terms)])
    i = 0
    while True:
        e = RealVal(str(abs(t.as_fraction()) * 6 / 5))
        lo, hi = simplify(s - e), simplify(s + e)
        yield prove(
            R.icc(lo, hi)[v],
            by=[
                sin_tail(q, i),
                R.abs.defn(q),
                tp,
                sp,
                R.abs.defn(terms[i]),
                R.abs.defn(v - cumsum(terms)[i]),
                R.icc.defn(lo, hi),
            ],
        )
        s = simplify(s + t)
        t = simplify(-q * q / ((2 * i + 2) * (2 * i + 3)) * t)
        sp = prove(cumsum(terms)[i + 1] == s, by=[sp, tp, cumsum_succ(terms, i)])
        tp = prove(terms[i + 1] == t, by=[tp, sin_terms_succ(q, i)])
        i += 1


def sqrt_bounds(q):
    """Yield certified Newton brackets for sqrt(q), q >= 0."""
    q = _rational(q)
    if q.as_fraction() < 0:
        raise ValueError("negative radicand")
    v = R.sqrt(q)
    facts = [R.sqrt_pos(q), R.sqr_sqrt(q), R.sqr.defn(v)]
    hi = simplify(q + 1)
    while True:
        if q.as_fraction() == 0:
            lo = hi = q
        else:
            lo = simplify(q / hi)
        yield prove(R.icc(lo, hi)[v], by=[*facts, R.icc.defn(lo, hi)])
        hi = simplify((hi + lo) / 2)


def refine(bounds, eps):
    """Return the first icc proof of width at most eps from a shrinking stream."""
    width = _rational(eps).as_fraction()
    if width <= 0:
        raise ValueError("expected positive tolerance")
    for pf in bounds:
        lo, hi = pf.thm.arg(0).children()
        if hi.as_fraction() - lo.as_fraction() <= width:
            return pf
    raise ValueError("no sufficiently narrow enclosure")
