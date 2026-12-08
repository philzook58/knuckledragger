"""Homework 5: sequences and series (Stewart §§11.1-11.6).

The ratio test may be imported; the work is to show its hypotheses hold.
"""

from kdrag import Theorem
from kdrag.smt import And, ForAll, Int, Lambda, Real, RealVal, ToReal
import kdrag.theories.real as real
import kdrag.theories.int as int_
from kdrag.theories.int import fact, fact_ge_1
from kdrag.theories.real.rseq import (
    eventually,
    geom,
    has_lim,
    has_lim_inv,
    has_sum,
    is_summable,
    shift,
)
from kdrag.contrib.analysis.rseq import (
    has_lim_congr_eventually,
    has_lim_shift,
    lim_lemma,
)
from kdrag.contrib.analysis.series import (
    has_sum_geom,
    is_summable_of_eventually_abs_le,
    summable_of_ratio_test,
)
from kdrag.contrib.analysis.powerseries import pownat_pos

n = Int("n")
x = Real("x")


# 11.1 #? lim (2n + 1) / n = 2.
# For n != 0 the term is 2 + 1/n, whose limit `lim_lemma` computes. The two
# sequences differ at n = 0 (z3's 1/0 is unspecified), so they only agree
# eventually.
@Theorem(has_lim(Lambda(n, (2 * ToReal(n) + 1) / ToReal(n)), 2))
def lim_ratio_linear(l):
    simple = Lambda(n, 2 + RealVal(1) / ToReal(n))
    seq = Lambda(n, (2 * ToReal(n) + 1) / ToReal(n))
    l.have(has_lim(simple, 2), by=[lim_lemma(2 + RealVal(1) / ToReal(n), n)])
    l.have(eventually(Lambda(n, simple[n] == seq[n])), by=[eventually.defn])
    l.auto(by=[has_lim_congr_eventually(simple, seq, 2)])


# 11.2 #? The geometric series sum (1/2)^n is 2.
@Theorem(has_sum(geom(RealVal(1) / 2), 2))
def sum_half_pow(l):
    l.auto(by=[has_sum_geom(RealVal(1) / 2), real.abs.defn])


# 11.6 #? Use the ratio test: sum n / 2^n converges.
# `ToReal(n) / 2**n` silently becomes an integer power z3 can't use;
# `real.pownat` is the real power with natural exponent.
# For n >= 1 the ratio |a(n+1) / a(n)| is (n + 1) / (2n) = 1/2 + (1/2)(1/n).
@Theorem(is_summable(Lambda(n, ToReal(n) / real.pownat(2, n))))
def summable_n_div_pow(l):
    a = Lambda(n, ToReal(n) / real.pownat(2, n))
    ratio = Lambda(n, real.abs(a[n + 1] / a[n]))
    simple = Lambda(n, RealVal(1) / 2 + RealVal(1) / 2 * (RealVal(1) / ToReal(n)))
    l.have(eventually(Lambda(n, a[n] != 0)), by=[eventually.defn, pownat_pos])
    l.have(has_lim(simple, RealVal(1) / 2), by=[lim_lemma(simple[n], n)])
    l.have(eventually(Lambda(n, simple[n] == ratio[n])))
    with l:
        l.unfold(eventually)
        l.exists(0)
        k = l.fix()
        l.intro()
        l.auto(by=[real.pownat_succ(2, k), pownat_pos(2, k), real.abs.defn])
    half = RealVal(1) / 2
    l.have(has_lim(ratio, half), by=[has_lim_congr_eventually(simple, ratio, half)])
    l.auto(by=[summable_of_ratio_test(a, RealVal(1) / 2)])


# A helper the library lacks next to `pownat_pos` (copied from its proof).
@Theorem(ForAll([x, n], x != 0, n >= 0, real.pownat(x, n) != 0))
def pownat_ne_zero(l):
    x, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x)])
    k = l.fix()
    l.intros()
    l.auto(by=[real.pownat_succ(x, k)])


inv_succ = Lambda(n, RealVal(1) / ToReal(n + 1))


# lim 1/(n + 1) = 0. `lim_lemma` doesn't know it, so it comes from 1/n by a shift.
@Theorem(has_lim(inv_succ, 0))
def has_lim_inv_succ(l):
    inv = Lambda(n, RealVal(1) / ToReal(n))
    l.auto(by=[has_lim_shift(inv, 0, -1), has_lim_inv, shift.defn])


# 11.8 #? The exponential power series sum x^n / n! converges for every x.
# The ratio test needs nonzero terms, so x = 0 is a separate case: there the
# terms vanish from n = 1 on and the series is dominated by geom(0).
# For x != 0 the ratio is |x| / (n + 1).
@Theorem(ForAll(x, is_summable(Lambda(n, real.pownat(x, n) / ToReal(fact(n))))))
def summable_exp_series(l):
    x = l.fix()
    a = Lambda(n, real.pownat(x, n) / ToReal(fact(n)))
    # `l.cases(x == 0)` alone splits into hypotheses `(x == 0) == True/False`,
    # which `l.case(x == 0)` then rejects; name both cases.
    l.cases(x == 0, x != 0)
    with l.case(x == 0):
        l.have(
            is_summable(geom(0)), by=[is_summable.defn, has_sum_geom(0), real.abs.defn]
        )
        l.have(ForAll(n, n >= 1, real.abs(a[n]) <= geom(0)[n]))
        with l:
            k = l.fix()
            l.intro()
            l.auto(by=[geom.defn, real.pownat_succ(0, k - 1), real.abs.defn, fact_ge_1])
        l.auto(by=[is_summable_of_eventually_abs_le(a, geom(0), 1)])
    simple = Lambda(n, real.abs(x) * inv_succ[n])
    l.have(has_lim(simple, 0), by=[lim_lemma(simple[n], n, by=[has_lim_inv_succ])])
    ratio = Lambda(n, real.abs(a[n + 1] / a[n]))
    l.have(eventually(Lambda(n, simple[n] == ratio[n])))
    with l:
        l.unfold(eventually)
        l.exists(0)
        k = l.fix()
        l.intro()
        # One `auto` over the whole ratio returned unknown; name the pieces.
        P, F = real.pownat(x, k), ToReal(fact(k))
        l.have(real.pownat(x, k + 1) == x * P, by=[real.pownat_succ(x, k)])
        l.have(ToReal(fact(k + 1)) == ToReal(k + 1) * F, by=[fact.defn(k + 1)])
        l.have(And(P != 0, F >= 1), by=[pownat_ne_zero(x, k), fact_ge_1(k)])
        l.have(a[k + 1] / a[k] == x / ToReal(k + 1), by=[])
        l.auto(by=[real.abs_div(x, ToReal(k + 1)), real.abs.defn(ToReal(k + 1))])
    l.have(eventually(Lambda(n, a[n] != 0)))
    with l:
        l.unfold(eventually)
        l.exists(0)
        k = l.fix()
        l.intro()
        l.auto(by=[pownat_ne_zero(x, k), fact_ge_1(k)])
    l.have(has_lim(ratio, 0), by=[has_lim_congr_eventually(simple, ratio, 0)])
    l.auto(by=[summable_of_ratio_test(a, 0)])
