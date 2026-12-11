"""Cosine constructed from its power series."""

from kdrag import Theorem, define, kernel, prove
from kdrag.contrib.analysis.deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_iff_remainder,
)
from kdrag.contrib.analysis.sin import cont_at_sin
from kdrag.contrib.analysis.series import (
    exists_has_sum_of_geometric_decay,
    has_sum_error_of_geometric_decay,
)
from kdrag.smt import Exists, ForAll, Int, IntVal, Lambda, Real, RealVal, ToInt, ToReal
from kdrag.int import fact, fact_ge_1
import kdrag.real as real
from kdrag.contrib.junk_drawer.theories.real import axioms as real_axioms
from kdrag.real.rseq import cumsum, cumsum_succ, has_sum

x, S = Real("x"), Real("S")
n = Int("n")


cos_terms = define(
    "analysis.cos_terms",
    x,
    Lambda(
        n,
        real.pownat(RealVal(-1), n) * real.pownat(x, 2 * n) / ToReal(fact(2 * n)),
    ),
)


@Theorem(ForAll(x, cos_terms(x)[0] == 1))
def cos_terms_zero(l):
    x = l.fix()
    l.auto(
        by=[
            cos_terms.defn(x),
            real.pownat_zero(RealVal(-1)),
            real.pownat_zero(x),
            fact.defn(IntVal(0)),
        ]
    )


@Theorem(
    ForAll(
        [x, n],
        n >= 0,
        cos_terms(x)[n + 1]
        == -(x * x) / (ToReal(2 * n + 1) * ToReal(2 * n + 2)) * cos_terms(x)[n],
    )
)
def cos_terms_succ(l):
    x, n = l.fixes()
    l.intro()
    even = 2 * n
    l.have(
        fact(even + 2) == (even + 2) * (even + 1) * fact(even),
        by=[fact.defn(even + 2), fact.defn(even + 1)],
    )
    l.have(
        real.pownat(x, even + 2) == x * x * real.pownat(x, even),
        by=[real.pownat_succ(x, even + 1), real.pownat_succ(x, even)],
    )
    l.auto(by=[cos_terms.defn(x), real.pownat_succ(RealVal(-1), n), fact_ge_1(even)])


@Theorem(
    ForAll(
        [x, n],
        n >= 0,
        real.abs(cos_terms(x)[n + 1])
        == (x * x)
        / (ToReal(2 * n + 1) * ToReal(2 * n + 2))
        * real.abs(cos_terms(x)[n]),
    )
)
def abs_cos_terms_succ(l):
    x, n = l.fixes()
    l.intro()
    ratio = -(x * x) / (ToReal(2 * n + 1) * ToReal(2 * n + 2))
    l.auto(
        by=[
            cos_terms_succ(x, n),
            real.abs_mul(ratio, cos_terms(x)[n]),
            real.abs.defn(ratio),
        ]
    )


@Theorem(ForAll(x, Exists(S, has_sum(cos_terms(x), S))))
def exists_has_sum_cos_terms(l):
    x = l.fix()
    cutoff = ToInt(x * x) + 1
    half = RealVal("1/2")
    l.have(
        ForAll(
            n,
            n >= cutoff,
            real.abs(cos_terms(x)[n + 1]) <= half * real.abs(cos_terms(x)[n]),
        )
    )
    index = l.fix()
    l.intro()
    l.have(index >= 0, by=[])
    l.have(x * x <= ToReal(index), by=[])
    l.have(
        x * x / (ToReal(2 * index + 1) * ToReal(2 * index + 2)) <= half,
        by=[],
    )
    l.auto(by=[abs_cos_terms_succ(x, index), real.abs_pos(cos_terms(x)[index])])
    l.auto(by=[exists_has_sum_of_geometric_decay(cos_terms(x), half, cutoff)])


(_cosine,), _cosine_spec = kernel.choose(exists_has_sum_cos_terms)
cos_series = define("analysis.cos_series", x, _cosine(x))
has_sum_cos_terms = prove(
    ForAll(x, has_sum(cos_terms(x), cos_series(x))),
    by=[cos_series.defn, _cosine_spec],
)


@Theorem(ForAll(x, real.abs(x) <= 1, real.abs(cos_series(x) - 1) <= 3 * x * x / 5))
def cos_series_error(l):
    x = l.fix()
    l.intro()
    terms = cos_terms(x)
    sixth = RealVal("1/6")
    l.have(x * x <= 1, by=[real.abs.defn(x)])
    l.have(ForAll(n, n >= 1, real.abs(terms[n + 1]) <= sixth * real.abs(terms[n])))
    index = l.fix()
    l.intro()
    l.have(x * x / (ToReal(2 * index + 1) * ToReal(2 * index + 2)) <= sixth, by=[])
    l.auto(by=[abs_cos_terms_succ(x, index), real.abs_pos(terms[index])])
    l.have(
        cumsum(terms)[1] == 1,
        by=[cumsum_succ(terms, 0), cumsum.defn(terms), cos_terms_zero(x)],
    )
    l.have(
        real.abs(terms[1]) == x * x / 2,
        by=[abs_cos_terms_succ(x, 0), cos_terms_zero(x), real.abs.defn(1)],
    )
    l.auto(
        by=[
            has_sum_cos_terms(x),
            has_sum_error_of_geometric_decay(terms, sixth, 1, cos_series(x)),
        ]
    )


@Theorem(cos_series(0) == 1)
def cos_series_zero(l):
    l.auto(by=[cos_series_error(0), real.abs.defn(0), real.abs.defn(cos_series(0) - 1)])


@Theorem(has_deriv_at(Lambda(x, cos_series(x)), 0, 0))
def has_deriv_at_cos_series_zero(l):
    l.rw(has_deriv_at_iff_remainder)
    epsilon = l.fix()
    l.intro()
    l.exists(real.min(1, epsilon))
    l.split()
    l.auto(by=[real.min.defn(1, epsilon)])

    x = l.fix()
    l.intro()
    l.have(real.abs(x) < 1, by=[real.min.defn(1, epsilon)])
    l.have(real.abs(x) < epsilon, by=[real.min.defn(1, epsilon)])
    l.have(3 * x * x / 5 <= epsilon * real.abs(x), by=[real.abs.defn(x)])
    l.auto(by=[cos_series_error(x), cos_series_zero, real.abs_pos(x)])


@Theorem(real.has_lim_at(Lambda(x, (cos_series(x) - 1) / x), 0, 0))
def has_lim_at_cos_series_div_zero(l):
    l.auto(
        by=[
            has_deriv_at_cos_series_zero,
            has_deriv_at.defn(Lambda(x, cos_series(x)), 0, 0),
            cos_series_zero,
        ]
    )


@Theorem(real.cont_at(Lambda(x, cos_series(x)), 0))
def cont_at_cos_series_zero(l):
    f = Lambda(x, cos_series(x))
    l.auto(by=[has_deriv_at_cos_series_zero, cont_at_of_has_deriv_at(f, 0, 0)])


@Theorem(ForAll(x, real.cos(x) == 1 - 2 * real.sin(x / 2) ** 2))
def cos_half_angle(l):
    x = l.fix()
    l.auto(by=[real_axioms.cos_add(x / 2, x / 2), real_axioms.pythag(x / 2)])


@Theorem(ForAll(x, real.cont_at(Lambda(S, real.cos(S)), x)))
def cont_at_cos(l):
    p = l.fix()
    l.unfold(real.cont_at)
    eps = l.fix()
    l.intro()
    f = Lambda(x, real.sin(x))
    h = l.have(real.cont_at(f, p / 2), by=[cont_at_sin(p / 2)])
    l.unfold(real.cont_at, at=h)
    h = l.ctx[-1]
    positive = l.have(eps / 4 > 0, by=[])
    delta, _ = l.obtain(l.specialize(h, eps / 4, positive))
    l.exists(2 * delta)
    l.split()
    l.auto()
    y = l.fix()
    l.intro()
    a, b = real.sin(p / 2), real.sin(y / 2)
    l.have(real.abs(p / 2 - y / 2) < delta, by=[real.abs.defn])
    l.have(real.abs(a - b) < eps / 4, by=[])
    l.auto(
        by=[
            cos_half_angle(p),
            cos_half_angle(y),
            real_axioms.sin_range(p / 2),
            real_axioms.sin_range(y / 2),
            real.abs.defn,
        ]
    )


@Theorem(real.is_cont(Lambda(x, real.cos(x))))
def is_cont_cos(l):
    l.unfold(real.is_cont)
    l.auto(by=[cont_at_cos])
