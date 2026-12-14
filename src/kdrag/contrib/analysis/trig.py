"""Trigonometric identities for the sine and cosine power series."""

from kdrag import Theorem, prove
from kdrag.int import fact, fact_ge_1, induct_nat
import kdrag.real as real
from kdrag.real import rseq
from kdrag.smt import And, Consts, ForAll, If, Int, Lambda, Reals, RealVal, ToReal

from .cos import (
    cos_series as cos,
    cos_series_zero as cos_zero,
    cos_terms,
    has_sum_cos_terms,
)
from .deriv import (
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_comp,
    has_deriv_at_const,
    has_deriv_at_const_mul,
    has_deriv_at_id,
    has_deriv_at_sq,
    has_deriv_at_sub,
)
from .mvt import constant_by_mvt
from .power_series_derivative import (
    deriv_coefficients,
    deriv_coefficients_at,
    has_deriv_at_power_series_sum,
)
from .powerseries import _mul_div_rearrange, power_series_at, power_series_sum
from .rseq import has_lim_congr_nonneg, lim_eq_of_has_lim
from .sine import (
    sin_series as sin,
    sin_series_zero as sin_zero,
    sin_terms,
    has_sum_sin_terms,
)

x, y, t, total = Reals("x y t total")
n, offset = Int("n"), Int("offset")
a, b = rseq.a, rseq.b
f, g = Consts("f g", real.RFun)
sine, cosine = Lambda(t, sin(t)), Lambda(t, cos(t))
sin_coefficients = Lambda(
    n, If(n % 2 == 1, real.pownat(RealVal(-1), n / 2) / ToReal(fact(n)), 0)
)
cos_coefficients = deriv_coefficients(sin_coefficients)


@Theorem(
    ForAll(
        [a, b, offset, n],
        offset >= 0,
        offset <= 1,
        ForAll(n, n >= 0, a[n] == If(n % 2 == offset, b[n / 2], 0)),
        n >= 0,
        rseq.cumsum(a)[n] == rseq.cumsum(b)[(n + 1 - offset) / 2],
    )
)
def _compressed_partial_sums(l):
    a, b, offset, n = l.fixes()
    _, _, terms, _ = l.intros()
    l.induct(n, using=induct_nat)
    l.auto(by=[rseq.cumsum.defn(a), rseq.cumsum.defn(b)])
    k = l.fix()
    l.intros()
    l.specialize(terms, k, keep=True)
    l.cases(k % 2 == offset)
    l.have((k + 1 - offset) / 2 == k / 2, by=[])
    l.have((k + 2 - offset) / 2 == k / 2 + 1, by=[])
    l.auto(by=[rseq.cumsum_succ(a, k), rseq.cumsum_succ(b, k / 2)])
    l.auto(by=[rseq.cumsum_succ(a, k)])


@Theorem(
    ForAll(
        [a, b, offset, total],
        offset >= 0,
        offset <= 1,
        ForAll(n, n >= 0, a[n] == If(n % 2 == offset, b[n / 2], 0)),
        rseq.has_sum(b, total),
        rseq.has_sum(a, total),
    )
)
def _sum_of_compressed_series(l):
    a, b, offset, total = l.fixes()
    l.intros()
    l.unfold(rseq.has_sum)
    l.unfold(rseq.has_lim)
    eps = l.fix()
    positive = l.intro()
    l.have(rseq.has_lim(rseq.cumsum(b), total), by=[rseq.has_sum.defn(b, total)])
    neighborhood = l.have(
        rseq.has_lim.defn(rseq.cumsum(b), total).thm.arg(1),
        by=[rseq.has_lim.defn(rseq.cumsum(b), total)],
    )
    N, tail = l.obtain(l.specialize(neighborhood, eps, positive))
    l.exists(If(N >= 0, 2 * N + 1, 1))
    k = l.fix()
    l.intro()
    l.have(k >= 0, by=[])
    l.specialize(tail, (k + 1 - offset) / 2)
    l.auto(by=[_compressed_partial_sums(a, b, offset, k)])


@Theorem(
    ForAll(
        n,
        n >= 0,
        cos_coefficients[n]
        == If(n % 2 == 0, real.pownat(RealVal(-1), n / 2) / ToReal(fact(n)), 0),
    )
)
def _cos_coefficients(l):
    k = l.fix()
    l.intro()
    l.rw(deriv_coefficients_at(sin_coefficients, k))
    l.cases(k % 2 == 0)
    l.have((k + 1) / 2 == k / 2, by=[])
    l.auto(by=[fact.defn(k + 1), fact_ge_1(k)])
    l.auto(by=[])


@Theorem(ForAll(x, rseq.has_sum(power_series_at(sin_coefficients, x), sin(x))))
def _has_sum_dense_sin(l):
    x = l.fix()
    dense, sparse = power_series_at(sin_coefficients, x), sin_terms(x)
    l.have(ForAll(n, n >= 0, dense[n] == If(n % 2 == 1, sparse[n / 2], 0)))
    with l:
        k = l.fix()
        l.intro()
        l.cases(k % 2 == 1)
        l.have(k == 2 * (k / 2) + 1, by=[])
        l.have(
            sparse[k / 2]
            == real.pownat(RealVal(-1), k / 2) * real.pownat(x, k) / ToReal(fact(k)),
            by=[sin_terms.defn(x)],
        )
        l.auto(
            by=[
                _mul_div_rearrange(
                    real.pownat(RealVal(-1), k / 2), real.pownat(x, k), ToReal(fact(k))
                ),
                fact_ge_1(k),
            ]
        )
        l.auto(by=[])
    l.specialize(_sum_of_compressed_series, dense, sparse, 1, sin(x))
    l.auto(by=[has_sum_sin_terms(x)])


@Theorem(ForAll(x, rseq.has_sum(power_series_at(cos_coefficients, x), cos(x))))
def _has_sum_dense_cos(l):
    x = l.fix()
    dense, sparse = power_series_at(cos_coefficients, x), cos_terms(x)
    l.have(ForAll(n, n >= 0, dense[n] == If(n % 2 == 0, sparse[n / 2], 0)))
    with l:
        k = l.fix()
        l.intro()
        l.cases(k % 2 == 0)
        l.have(k == 2 * (k / 2) + 0, by=[])
        l.have(
            sparse[k / 2]
            == real.pownat(RealVal(-1), k / 2) * real.pownat(x, k) / ToReal(fact(k)),
            by=[cos_terms.defn(x)],
        )
        l.auto(
            by=[
                _mul_div_rearrange(
                    real.pownat(RealVal(-1), k / 2), real.pownat(x, k), ToReal(fact(k))
                ),
                fact_ge_1(k),
                _cos_coefficients(k),
            ]
        )
        l.auto(by=[_cos_coefficients(k)])
    l.specialize(_sum_of_compressed_series, dense, sparse, 0, cos(x))
    l.auto(by=[has_sum_cos_terms(x)])


@Theorem(
    ForAll(
        [a, x, total],
        rseq.has_sum(power_series_at(a, x), total),
        power_series_sum(a)[x] == total,
    )
)
def _power_series_value(l):
    a, x, total = l.fixes()
    l.intro()
    terms = power_series_at(a, x)
    sums = rseq.cumsum(terms)
    l.have(rseq.has_lim(sums, total), by=[rseq.has_sum.defn(terms, total)])
    l.auto(by=[power_series_sum.defn(a), lim_eq_of_has_lim(sums, total)])


@Theorem(ForAll(t, has_deriv_at(sine, cos(t), t)))
def has_deriv_at_sin(l):
    x = l.fix()
    larger = real.abs(x) + 1
    l.have(sine == power_series_sum(sin_coefficients))
    with l:
        l.ext()
        point = l.fix()
        l.auto(
            by=[
                _power_series_value(sin_coefficients, point, sin(point)),
                _has_sum_dense_sin(point),
            ]
        )
    endpoint_terms = power_series_at(sin_coefficients, larger)
    summable = l.have(rseq.is_summable(endpoint_terms))
    with l:
        l.unfold(rseq.is_summable)
        l.exists(sin(larger))
        l.auto(by=[_has_sum_dense_sin(larger)])
    inside = l.have(
        real.abs(x) < real.abs(larger), by=[real.abs_pos(x), real.abs.defn(larger)]
    )
    l.specialize(
        has_deriv_at_power_series_sum, sin_coefficients, x, larger, inside, summable
    )
    l.have(
        power_series_sum(cos_coefficients)[x] == cos(x),
        by=[_power_series_value(cos_coefficients, x, cos(x)), _has_sum_dense_cos(x)],
    )
    l.auto(by=[])


@Theorem(
    ForAll(n, n >= 0, deriv_coefficients(cos_coefficients)[n] == -sin_coefficients[n])
)
def _deriv_cos_coefficients(l):
    """Differentiating the sine coefficients twice negates them."""
    k = l.fix()
    l.intro()
    l.rw(deriv_coefficients_at(cos_coefficients, k))
    l.rw(deriv_coefficients_at(sin_coefficients, k + 1))
    l.cases(k % 2 == 0, k % 2 == 1)
    l.auto(by=[])
    l.have((k + 2) / 2 == k / 2 + 1, by=[])
    l.have(
        ToReal(fact(k + 2)) == ToReal(k + 2) * ToReal(fact(k + 1)),
        by=[fact.defn(k + 2)],
    )
    l.have(
        ToReal(fact(k + 1)) == ToReal(k + 1) * ToReal(fact(k)),
        by=[fact.defn(k + 1)],
    )
    l.auto(by=[real.pownat_succ(-1, k / 2), fact_ge_1(k)])


@Theorem(
    ForAll(
        [x, n],
        n >= 0,
        rseq.cumsum(power_series_at(deriv_coefficients(cos_coefficients), x))[n]
        == -rseq.cumsum(power_series_at(sin_coefficients, x))[n],
    )
)
def _deriv_cos_partial_sums(l):
    point, k = l.fixes()
    l.intro()
    terms = power_series_at(deriv_coefficients(cos_coefficients), point)
    sine_terms = power_series_at(sin_coefficients, point)
    l.induct(k, using=induct_nat)
    l.auto(by=[rseq.cumsum.defn(terms), rseq.cumsum.defn(sine_terms)])
    j = l.fix()
    l.intros()
    l.auto(
        by=[
            rseq.cumsum_succ(terms, j),
            rseq.cumsum_succ(sine_terms, j),
            _deriv_cos_coefficients(j),
        ]
    )


@Theorem(ForAll(t, has_deriv_at(cosine, -sin(t), t)))
def has_deriv_at_cos(l):
    x = l.fix()
    larger = real.abs(x) + 1
    terms = power_series_at(sin_coefficients, x)
    sums = rseq.cumsum(terms)
    coeffs = deriv_coefficients(cos_coefficients)
    target = power_series_at(coeffs, x)
    target_sums = rseq.cumsum(target)
    agreement = l.have(ForAll(n, n >= 0, (-sums)[n] == target_sums[n]))
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[rseq.neg.defn(sums), _deriv_cos_partial_sums(x, k)])
    l.have(
        rseq.has_lim(sums, sin(x)),
        by=[_has_sum_dense_sin(x), rseq.has_sum.defn(terms, sin(x))],
    )
    l.have(
        rseq.has_lim(target_sums, -sin(x)),
        by=[
            rseq.has_lim_neg(sums, sin(x)),
            has_lim_congr_nonneg(-sums, target_sums, -sin(x)),
        ],
    )
    l.clear(agreement)
    l.have(rseq.has_sum(target, -sin(x)), by=[rseq.has_sum.defn(target, -sin(x))])
    l.have(cosine == power_series_sum(cos_coefficients))
    with l:
        l.ext()
        point = l.fix()
        l.auto(
            by=[
                _power_series_value(cos_coefficients, point, cos(point)),
                _has_sum_dense_cos(point),
            ]
        )
    endpoint_terms = power_series_at(cos_coefficients, larger)
    summable = l.have(rseq.is_summable(endpoint_terms))
    with l:
        l.unfold(rseq.is_summable)
        l.exists(cos(larger))
        l.auto(by=[_has_sum_dense_cos(larger)])
    inside = l.have(
        real.abs(x) < real.abs(larger), by=[real.abs_pos(x), real.abs.defn(larger)]
    )
    l.specialize(
        has_deriv_at_power_series_sum, cos_coefficients, x, larger, inside, summable
    )
    l.have(
        power_series_sum(coeffs)[x] == -sin(x),
        by=[_power_series_value(coeffs, x, -sin(x))],
    )
    l.auto(by=[])


_sq_add_sq_eq_zero = prove(ForAll([x, y], x * x + y * y == 0, And(x == 0, y == 0)))


@Theorem(
    ForAll(
        [f, g, x, y],
        ForAll(t, has_deriv_at(f, g[t], t)),
        ForAll(t, has_deriv_at(g, -f[t], t)),
        f[x] * f[x] + g[x] * g[x] == f[y] * f[y] + g[y] * g[y],
    )
)
def _oscillator_energy(l):
    """The squared norm of a solution to f' = g, g' = -f is constant."""
    f, g, x, y = l.fixes()
    df, dg = l.intros()
    square = Lambda(t, t * t)
    ff, gg = Lambda(t, f[t] * f[t]), Lambda(t, g[t] * g[t])
    energy = Lambda(t, ff[t] + gg[t])
    derivatives = l.have(ForAll(t, has_deriv_at(energy, 0, t)))
    with l:
        p = l.fix()
        l.specialize(df, p)
        l.specialize(dg, p)
        for func, squared, deriv in ((f, ff, g[p]), (g, gg, -f[p])):
            l.have(
                has_deriv_at(squared, 2 * func[p] * deriv, p),
                by=[
                    has_deriv_at_sq(func[p]),
                    has_deriv_at_comp(func, square, p, deriv, 2 * func[p]),
                ],
            )
        l.auto(by=[has_deriv_at_add(ff, gg, p, 2 * f[p] * g[p], -2 * f[p] * g[p])])
    l.specialize(constant_by_mvt, energy, x, y, derivatives)
    l.auto(by=[])


@Theorem(ForAll(x, sin(x) * sin(x) + cos(x) * cos(x) == 1))
def pythag(l):
    x = l.fix()
    l.have(
        sin(x) * sin(x) + cos(x) * cos(x) == sin(0) * sin(0) + cos(0) * cos(0),
        by=[_oscillator_energy(sine, cosine, x, 0), has_deriv_at_sin, has_deriv_at_cos],
    )
    l.auto(by=[sin_zero, cos_zero])


pythag_1 = prove(ForAll(x, 1 - sin(x) ** 2 == cos(x) ** 2), by=[pythag])
pythag_2 = prove(ForAll(x, 1 - cos(x) ** 2 == sin(x) ** 2), by=[pythag])
cos_range = prove(ForAll(x, And(cos(x) >= -1, cos(x) <= 1)), by=[pythag])
sin_range = prove(ForAll(x, And(sin(x) >= -1, sin(x) <= 1)), by=[pythag])
cos_abs_le = prove(ForAll(x, real.abs(cos(x)) <= 1), by=[cos_range, real.abs.defn])
sin_abs_le = prove(ForAll(x, real.abs(sin(x)) <= 1), by=[sin_range, real.abs.defn])


@Theorem(
    ForAll(
        [x, y],
        And(
            sin(x + y) == sin(x) * cos(y) + cos(x) * sin(y),
            cos(x + y) == cos(x) * cos(y) - sin(x) * sin(y),
        ),
    )
)
def sin_cos_add(l):
    """The translated and rotated pair solve the same system with the same initial values."""
    x, y = l.fixes()
    shift = Lambda(t, t + y)
    s, c = Lambda(t, sin(shift[t])), Lambda(t, cos(shift[t]))
    sin_cos = Lambda(t, cos(y) * sin(t))
    cos_sin = Lambda(t, sin(y) * cos(t))
    cos_cos = Lambda(t, cos(y) * cos(t))
    sin_sin = Lambda(t, sin(y) * sin(t))
    sf = Lambda(t, s[t] - (sin_cos[t] + cos_sin[t]))
    cf = Lambda(t, c[t] - (cos_cos[t] - sin_sin[t]))
    ds = l.have(ForAll(t, has_deriv_at(sf, cf[t], t)))
    with l:
        p = l.fix()
        l.have(
            has_deriv_at(shift, 1, p),
            by=[
                has_deriv_at_id(p),
                has_deriv_at_const(y, p),
                has_deriv_at_add(Lambda(t, t), Lambda(t, y), p, 1, 0),
            ],
        )
        l.have(
            has_deriv_at(s, c[p], p),
            by=[has_deriv_at_sin(shift[p]), has_deriv_at_comp(shift, sine, p, 1, c[p])],
        )
        l.have(
            has_deriv_at(sin_cos, cos_cos[p], p),
            by=[has_deriv_at_sin(p), has_deriv_at_const_mul(cos(y), sine, p, cos(p))],
        )
        l.have(
            has_deriv_at(cos_sin, -sin_sin[p], p),
            by=[
                has_deriv_at_cos(p),
                has_deriv_at_const_mul(sin(y), cosine, p, -sin(p)),
            ],
        )
        l.have(
            has_deriv_at(sin_cos + cos_sin, cos_cos[p] - sin_sin[p], p),
            by=[has_deriv_at_add(sin_cos, cos_sin, p, cos_cos[p], -sin_sin[p])],
        )
        l.auto(
            by=[
                has_deriv_at_sub(s, sin_cos + cos_sin, p, c[p], cos_cos[p] - sin_sin[p])
            ]
        )
    dc = l.have(ForAll(t, has_deriv_at(cf, -sf[t], t)))
    with l:
        p = l.fix()
        l.have(
            has_deriv_at(shift, 1, p),
            by=[
                has_deriv_at_id(p),
                has_deriv_at_const(y, p),
                has_deriv_at_add(Lambda(t, t), Lambda(t, y), p, 1, 0),
            ],
        )
        l.have(
            has_deriv_at(c, -s[p], p),
            by=[
                has_deriv_at_cos(shift[p]),
                has_deriv_at_comp(shift, cosine, p, 1, -s[p]),
            ],
        )
        l.have(
            has_deriv_at(cos_cos, -sin_cos[p], p),
            by=[
                has_deriv_at_cos(p),
                has_deriv_at_const_mul(cos(y), cosine, p, -sin(p)),
            ],
        )
        l.have(
            has_deriv_at(sin_sin, cos_sin[p], p),
            by=[has_deriv_at_sin(p), has_deriv_at_const_mul(sin(y), sine, p, cos(p))],
        )
        rotated_cos = Lambda(t, cos_cos[t] - sin_sin[t])
        l.have(
            has_deriv_at(rotated_cos, -sin_cos[p] - cos_sin[p], p),
            by=[has_deriv_at_sub(cos_cos, sin_sin, p, -sin_cos[p], cos_sin[p])],
        )
        l.auto(
            by=[has_deriv_at_sub(c, rotated_cos, p, -s[p], -sin_cos[p] - cos_sin[p])]
        )
    l.specialize(_oscillator_energy, sf, cf, x, 0, ds, dc)
    # The quantified derivative facts are used up; left in context they can time out the arithmetic below (#235).
    l.clear(ds)
    l.clear(dc)
    l.have(sf[0] == 0, by=[sin_zero, cos_zero])
    l.have(cf[0] == 0, by=[sin_zero, cos_zero])
    l.have(And(sf[x] == 0, cf[x] == 0), by=[_sq_add_sq_eq_zero(sf[x], cf[x])])
    l.auto(by=[])


sin_add = prove(
    ForAll([x, y], sin(x + y) == sin(x) * cos(y) + cos(x) * sin(y)), by=[sin_cos_add]
)
cos_add = prove(
    ForAll([x, y], cos(x + y) == cos(x) * cos(y) - sin(x) * sin(y)), by=[sin_cos_add]
)


@Theorem(ForAll(x, And(sin(-x) == -sin(x), cos(-x) == cos(x))))
def sin_cos_neg(l):
    x = l.fix()
    l.have(sin(x) * cos(-x) + cos(x) * sin(-x) == 0, by=[sin_add(x, -x), sin_zero])
    l.have(cos(x) * cos(-x) - sin(x) * sin(-x) == 1, by=[cos_add(x, -x), cos_zero])
    l.auto(by=[pythag(x)])


sin_neg = prove(ForAll(x, sin(-x) == -sin(x)), by=[sin_cos_neg])
cos_neg = prove(ForAll(x, cos(-x) == cos(x)), by=[sin_cos_neg])


@Theorem(ForAll([x, y], cos(x - y) == cos(x) * cos(y) + sin(x) * sin(y)))
def cos_diff(l):
    x, y = l.fixes()
    l.auto(by=[cos_add(x, -y), cos_neg(y), sin_neg(y)])


@Theorem(ForAll(x, cos(x) == 1 - 2 * sin(x / 2) ** 2))
def cos_half_angle(l):
    x = l.fix()
    l.auto(by=[cos_add(x / 2, x / 2), pythag(x / 2)])
