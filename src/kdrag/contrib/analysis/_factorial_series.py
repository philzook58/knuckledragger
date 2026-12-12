"""Shared convergence and differentiation facts for factorial power series."""

from kdrag import Theorem, prove
from kdrag.int import fact, fact_ge_1
import kdrag.real as real
from kdrag.real import rseq
from kdrag.smt import Exists, ForAll, Int, Lambda, Real, RealVal, ToInt, ToReal

from .powerseries import power_series_at, power_series_sum
from .series import (
    exists_has_sum_of_geometric_decay,
    has_sum_error_of_geometric_decay,
    is_summable_of_eventually_abs_le,
)

x, total, u, v, d = [Real(name) for name in ("x", "total", "u", "v", "d")]
n = Int("n")
a = rseq.a
half = RealVal("1/2")


_majorant_bound = prove(ForAll([u, v, d], d > 0, v >= 0, u <= 1 / d, u * v <= v / d))


@Theorem(
    ForAll(
        [a, x],
        ForAll(n, n >= 0, real.abs(a[n]) <= 1 / ToReal(fact(n))),
        rseq.is_summable(power_series_at(a, x)),
    )
)
def factorial_series_summable(l):
    a, point = l.fixes()
    bound = l.intro()
    terms = power_series_at(a, point)
    majorant = Lambda(n, real.abs(real.pownat(point, n)) / ToReal(fact(n)))
    cutoff = 2 * ToInt(real.abs(point)) + 2
    l.have(
        ForAll(
            n, n >= cutoff, real.abs(majorant[n + 1]) <= half * real.abs(majorant[n])
        )
    )
    with l:
        k = l.fix()
        l.intro()
        l.have(k >= 0, by=[real.abs_pos(point)])
        l.have(2 * real.abs(point) <= ToReal(k + 1), by=[])
        l.have(
            ToReal(fact(k + 1)) == ToReal(k + 1) * ToReal(fact(k)),
            by=[fact.defn(k + 1)],
        )
        l.have(
            real.abs(real.pownat(point, k + 1))
            == real.abs(point) * real.abs(real.pownat(point, k)),
            by=[real.pownat_succ(point, k), real.abs_mul(point, real.pownat(point, k))],
        )
        l.auto(
            by=[
                fact_ge_1(k),
                fact_ge_1(k + 1),
                real.abs.defn(majorant[k]),
                real.abs.defn(majorant[k + 1]),
                real.abs_pos(real.pownat(point, k)),
                real.abs_pos(real.pownat(point, k + 1)),
            ]
        )
    l.have(
        Exists(total, rseq.has_sum(majorant, total)),
        by=[exists_has_sum_of_geometric_decay(majorant, half, cutoff)],
    )
    l.have(rseq.is_summable(majorant), by=[rseq.is_summable.defn(majorant)])
    l.have(ForAll(n, n >= 0, real.abs(terms[n]) <= majorant[n]))
    with l:
        k = l.fix()
        l.intro()
        l.specialize(bound, k)
        power = real.pownat(point, k)
        l.auto(
            by=[
                real.abs_mul(a[k], power),
                real.abs_pos(power),
                fact_ge_1(k),
                _majorant_bound(real.abs(a[k]), real.abs(power), ToReal(fact(k))),
            ]
        )
    l.auto(by=[is_summable_of_eventually_abs_le(terms, majorant, 0)])


@Theorem(ForAll(a, power_series_sum(a)[0] == a[0]))
def power_series_at_zero(l):
    coeffs = l.fix()
    terms = power_series_at(coeffs, RealVal(0))
    partial = rseq.cumsum(terms)
    value = coeffs[0]
    l.have(partial[0] == 0, by=[rseq.cumsum.defn(terms)])
    l.have(partial[1] == value, by=[rseq.cumsum_succ(terms, 0), real.pownat_zero(0)])
    zero_tail = l.have(ForAll(n, n >= 1, terms[n] == 0))
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[real.pownat_succ(0, k - 1)])
    l.have(ForAll(n, n >= 1, real.abs(terms[n + 1]) <= half * real.abs(terms[n])))
    with l:
        k = l.fix()
        l.intro()
        l.specialize(zero_tail, k, keep=True)
        l.specialize(zero_tail, k + 1, keep=True)
        l.auto(by=[real.abs.defn(0)])
    h = l.have(
        Exists(total, rseq.has_sum(terms, total)),
        by=[exists_has_sum_of_geometric_decay(terms, half, 1)],
    )
    actual, _ = l.obtain(h)
    l.have(
        actual == value,
        by=[has_sum_error_of_geometric_decay(terms, half, 1, actual), real.abs.defn],
    )
    l.have(rseq.has_lim(partial, actual), by=[rseq.has_sum.defn(terms, actual)])
    l.have(rseq.is_conv(partial), by=[rseq.is_conv.defn(partial)])
    l.auto(
        by=[
            power_series_sum.defn(coeffs),
            rseq.lim_defn(partial),
            rseq.lim_unique(partial, actual, rseq.lim(partial)),
        ]
    )
