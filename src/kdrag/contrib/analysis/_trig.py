"""Continuity of locally absolutely convergent series of monomials."""

from kdrag import Theorem
import kdrag.int as integers
import kdrag.real as real
from kdrag.real import cont as real_cont, rseq
from kdrag.smt import (
    Array,
    Const,
    Exists,
    ForAll,
    IntSort,
    Ints,
    Lambda,
    RealVal,
    Reals,
    ToInt,
    ToReal,
)

from .cont import cont_on, cont_within_at, cont_within_at_of_cont_at
from .funseq import has_pointwise_lim_on
from .funseries import (
    cont_on_of_has_uniform_sum_on,
    has_pointwise_sum_on,
    has_uniform_sum_on,
    partial_sums_at,
    weierstrass_m_test,
)
from .powerseries import (
    abs_pownat_le,
    has_pointwise_sum_on_of_has_uniform_sum_on,
    has_uniform_sum_on_restrict,
)
from .series import (
    exists_abs_prefix_bound_of_geometric_decay,
    exists_has_sum_of_nonneg_of_bounded,
)

x, y, p, radius, c, eps = Reals("x y p radius c eps")
n, i, m, start = Ints("n i m start")
a, b = rseq.a, rseq.b
degrees = Array("degrees", IntSort(), IntSort())
f, g = (Const(name, real.RFun) for name in ("f", "g"))


@Theorem(ForAll(n, n >= 0, real.is_cont(Lambda(x, real.pownat(x, n)))))
def is_cont_pownat(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=integers.induct_nat)
    unit = Lambda(x, real.pownat(x, 0))
    l.have(unit == real.const(1), by=[real.pownat_zero, real.const.defn(1)])
    l.auto(by=[real_cont.continuous_const(1), real.const.defn(1)])
    k = l.fix()
    _, continuous = l.intros()
    power = Lambda(x, real.pownat(x, k))
    step = Lambda(x, real.pownat(x, k + 1))
    l.have(step == real.X * power)
    with l:
        l.ext()
        point = l.fix()
        l.auto(by=[real.ident.defn, real.pownat_succ(point, k)])
    l.auto(
        by=[
            real_cont.is_cont_mul(real.X, power),
            real_cont.continuous_id,
            real.ident.defn,
        ]
    )


@Theorem(ForAll([c, n], n >= 0, real.is_cont(Lambda(x, c * real.pownat(x, n)))))
def is_cont_monomial(l):
    c, n = l.fixes()
    l.intro()
    power = Lambda(x, real.pownat(x, n))
    monomial = Lambda(x, c * real.pownat(x, n))
    l.have(monomial == real.const(c) * power)
    with l:
        l.ext()
        l.fix()
        l.auto(by=[real.const.defn(c)])
    l.auto(
        by=[
            real_cont.is_cont_mul(real.const(c), power),
            real_cont.continuous_const(c),
            real.const.defn(c),
            is_cont_pownat(n),
        ]
    )


@Theorem(
    ForAll(
        [a, c, start],
        0 <= c,
        c < 1,
        ForAll(m, m >= start, real.abs(a[m + 1]) <= c * real.abs(a[m])),
        rseq.is_summable(rseq.abs(a)),
    )
)
def abs_summable_of_geometric_decay(l):
    a, c, start = l.fixes()
    nonneg, small, decay = l.intros()
    values = rseq.abs(a)
    bound, _ = l.obtain(
        l.specialize(
            exists_abs_prefix_bound_of_geometric_decay,
            a,
            c,
            start,
            nonneg,
            small,
            decay,
        )
    )
    l.have(ForAll(n, values[n] >= 0))
    with l:
        k = l.fix()
        l.auto(by=[rseq.abs_ext(a, k), real.abs_pos(a[k])])
    l.auto(
        by=[
            exists_has_sum_of_nonneg_of_bounded(values, bound),
            rseq.is_summable.defn(values),
        ]
    )


def monomials(numerators, denominators, powers):
    return Lambda(
        i, Lambda(x, numerators[i] * real.pownat(x, powers[i]) / denominators[i])
    )


@Theorem(
    ForAll(
        [a, b, degrees, f, p, radius],
        real.abs(p) < radius,
        ForAll(n, n >= 0, degrees[n] >= 0),
        ForAll(n, n >= 0, b[n] != 0),
        rseq.is_summable(rseq.abs(Lambda(i, monomials(a, b, degrees)[i][radius]))),
        ForAll(y, rseq.has_sum(Lambda(i, monomials(a, b, degrees)[i][y]), f[y])),
        real.cont_at(f, p),
    )
)
def cont_at_of_monomial_series(l):
    a, b, degrees, f, p, radius = l.fixes()
    _, nonneg, nonzero, _, sums = l.intros()
    terms = monomials(a, b, degrees)
    domain = real.icc(-radius, radius)
    at_radius = Lambda(i, terms[i][radius])
    majorant = rseq.abs(at_radius)
    l.have(
        ForAll(y, domain[y], ForAll(n, n >= 0, real.abs(terms[n][y]) <= majorant[n]))
    )
    with l:
        sample = l.fix()
        l.intro()
        k = l.fix()
        l.intro()
        degree = degrees[k]
        l.specialize(nonneg, k, keep=True)
        l.specialize(nonzero, k, keep=True)
        l.have(
            real.abs(sample) <= real.abs(radius),
            by=[
                real.icc.defn(-radius, radius),
                real.abs.defn(sample),
                real.abs.defn(radius),
                real.abs_pos(p),
            ],
        )
        left, right = real.pownat(sample, degree), real.pownat(radius, degree)
        l.have(
            real.abs(left) <= real.abs(right),
            by=[abs_pownat_le(sample, radius, degree)],
        )
        scale = a[k] / b[k]
        l.have(majorant[k] == real.abs(scale * right), by=[rseq.abs_ext(at_radius, k)])
        l.have(real.abs(terms[k][sample]) == real.abs(scale * left), by=[])
        l.auto(
            by=[
                real.abs_mul(scale, left),
                real.abs_mul(scale, right),
                real.abs_pos(scale),
            ]
        )

    limit, _ = l.obtain(
        l.have(
            Exists(g, has_uniform_sum_on(terms, g, domain)),
            by=[weierstrass_m_test(terms, majorant, domain)],
        )
    )
    pointwise = l.have(
        has_pointwise_sum_on(terms, limit, domain),
        by=[has_pointwise_sum_on_of_has_uniform_sum_on(terms, limit, domain)],
    )
    l.unfold(has_pointwise_sum_on, at=pointwise)
    l.unfold(has_pointwise_lim_on, at=l.ctx[-1])
    pointwise = l.ctx[-1]
    l.have(ForAll(y, domain[y], f[y] == limit[y]))
    with l:
        sample = l.fix()
        member = l.intro()
        l.specialize(sums, sample, keep=True)
        l.specialize(pointwise, sample, member, keep=True)
        sequence = Lambda(i, terms[i][sample])
        l.have(
            rseq.has_lim(rseq.cumsum(sequence), limit[sample]),
            by=[partial_sums_at(terms, sample)],
        )
        l.auto(
            by=[
                rseq.has_sum.defn(sequence, f[sample]),
                rseq.lim_unique(rseq.cumsum(sequence), f[sample], limit[sample]),
            ]
        )

    l.have(
        has_uniform_sum_on(terms, f, domain),
        by=[has_uniform_sum_on_restrict(terms, f, limit, domain, domain)],
    )
    l.have(ForAll(n, n >= 0, cont_on(terms[n], domain)))
    with l:
        k = l.fix()
        l.intro()
        l.specialize(nonneg, k, keep=True)
        l.specialize(nonzero, k, keep=True)
        scale = a[k] / b[k]
        term = Lambda(x, scale * real.pownat(x, degrees[k]))
        l.have(terms[k] == term)
        with l:
            l.ext()
            l.fix()
            l.auto()
        l.have(real.is_cont(term), by=[is_cont_monomial(scale, degrees[k])])
        l.unfold(cont_on)
        point = l.fix()
        l.intro()
        l.auto(
            by=[
                real_cont.cont_at_of_is_cont(term, point),
                cont_within_at_of_cont_at(term, domain, point),
            ]
        )
    l.have(domain[p], by=[real.icc.defn(-radius, radius), real.abs.defn(p)])
    within = l.have(
        cont_within_at(f, domain, p),
        by=[
            cont_on_of_has_uniform_sum_on(terms, f, domain),
            cont_on.defn(f, domain),
        ],
    )
    l.unfold(real.cont_at)
    tolerance = l.fix()
    positive = l.intro()
    l.unfold(cont_within_at, at=within)
    delta, _ = l.obtain(l.specialize(l.ctx[-2], tolerance, positive))
    gap = radius - real.abs(p)
    l.exists(real.min(delta, gap))
    l.split()
    with l:
        l.auto(by=[real.min.defn(delta, gap)])
    with l:
        sample = l.fix()
        l.intro()
        l.have(
            domain[sample],
            by=[
                real.min.defn(delta, gap),
                real.icc.defn(-radius, radius),
                real.abs.defn(p),
                real.abs.defn(p - sample),
                real.abs.defn(sample),
            ],
        )
        l.auto(by=[real.min.defn(delta, gap)])


def prove_trig_continuity(l, terms, value, shift, decay, value_sum):
    """Instantiate the monomial-series argument for sine or cosine."""
    p = l.fix()
    outer = real.abs(p) + 1
    half = RealVal("1/2")

    powers = Lambda(i, 2 * i + shift)
    numerators = Lambda(i, real.pownat(RealVal(-1), i))
    denominators = Lambda(i, ToReal(integers.fact(2 * i + shift)))
    family = monomials(numerators, denominators, powers)
    l.have(ForAll(n, n >= 0, powers[n] >= 0), by=[])
    l.have(ForAll(n, n >= 0, denominators[n] != 0))
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[integers.fact_ge_1(2 * k + shift)])
    equality = l.have(ForAll(y, Lambda(i, family[i][y]) == terms(y)))
    with l:
        point = l.fix()
        l.ext()
        l.fix()
        l.unfold(terms)
        l.auto()

    radius_terms = terms(outer)
    l.have(
        rseq.is_summable(rseq.abs(radius_terms)),
        by=[
            abs_summable_of_geometric_decay(
                radius_terms, half, ToInt(outer * outer) + 1
            ),
            decay(outer),
        ],
    )
    l.specialize(equality, outer, keep=True)
    l.have(rseq.is_summable(rseq.abs(Lambda(i, family[i][outer]))), by=[])
    l.have(ForAll(y, rseq.has_sum(Lambda(i, family[i][y]), value(y))))
    with l:
        point = l.fix()
        l.specialize(equality, point, keep=True)
        l.auto(by=[value_sum(point)])
    l.auto(
        by=[
            cont_at_of_monomial_series(
                numerators, denominators, powers, Lambda(x, value(x)), p, outer
            )
        ]
    )
