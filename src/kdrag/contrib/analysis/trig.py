"""Sine and cosine defined by convergent power series."""

from kdrag import Theorem, define
from kdrag.smt import (
    Const,
    Exists,
    ForAll,
    If,
    Int,
    Lambda,
    Real,
    RealVal,
    ToInt,
    ToReal,
)
from kdrag.theories.int import fact, fact_ge_1, induct_nat
from kdrag.theories.real import fmul, rseq

from . import real
from .deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_comp,
    has_deriv_at_linear_combination,
    has_deriv_at_mul,
    has_deriv_at_scaled_shift,
    has_deriv_at_sq,
    linear_combination,
)
from .mvt import constant_by_mvt
from .power_series_derivative import (
    deriv_coefficients,
    differentiated_power_series_summable,
    has_deriv_at_power_series_sum,
)
from .powerseries import power_series_at, power_series_sum
from .rseq import has_lim_congr_nonneg
from .series import (
    exists_has_sum_of_geometric_decay,
    has_sum_error_of_geometric_decay,
    is_summable_of_eventually_abs_le,
)

__all__ = [
    "sin",
    "cos",
    "sin_coefficients",
    "cos_coefficients",
    "sin_series_summable",
    "sin_zero",
    "cos_zero",
    "has_deriv_at_sin",
    "has_deriv_at_cos",
    "has_deriv_at_sin_comp",
    "has_deriv_at_cos_comp",
    "sin_sq_add_cos_sq",
    "sin_sub",
    "sin_is_cont",
    "has_lim_at_sin_div_zero",
]


x, total = Real("x"), Real("total")
y = Real("y")
n = Int("n")
t = Real("t")
half = RealVal("1/2")
f, df = Const("f", real.RFun), Real("df")

sin_coefficients = Lambda(
    n, If(n % 2 == 1, real.pownat(RealVal(-1), n / 2) / ToReal(fact(n)), 0)
)
cos_coefficients = deriv_coefficients(sin_coefficients)

sin = define("analysis.sin", x, power_series_sum(sin_coefficients)[x])
cos = define("analysis.cos", x, power_series_sum(cos_coefficients)[x])


@Theorem(ForAll(n, n >= 0, real.abs(real.pownat(RealVal(-1), n)) == 1))
def _abs_sign_power(l):
    index = l.fix()
    l.intro()
    l.induct(index, using=induct_nat)
    l.auto(by=[real.pownat_zero(RealVal(-1)), real.abs.defn(1)])
    k = l.fix()
    l.intro()
    l.auto(by=[real.pownat_succ(RealVal(-1), k), real.abs.defn])


@Theorem(ForAll(x, rseq.is_summable(power_series_at(sin_coefficients, x))))
def sin_series_summable(l):
    point = l.fix()
    terms = power_series_at(sin_coefficients, point)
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
        l.auto(by=[fact_ge_1(k), fact_ge_1(k + 1), real.abs.defn])
    l.have(
        Exists(total, rseq.has_sum(majorant, total)),
        by=[exists_has_sum_of_geometric_decay(majorant, half, cutoff)],
    )
    l.have(rseq.is_summable(majorant), by=[rseq.is_summable.defn(majorant)])
    l.have(ForAll(n, n >= 0, real.abs(terms[n]) <= majorant[n]))
    with l:
        k = l.fix()
        l.intro()
        l.have(
            real.abs(real.pownat(RealVal(-1), k / 2)) == 1, by=[_abs_sign_power(k / 2)]
        )
        l.auto(by=[fact_ge_1(k), real.abs.defn])
    l.auto(by=[is_summable_of_eventually_abs_le(terms, majorant, 0)])


@Theorem(ForAll(x, has_deriv_at(Lambda(t, sin(t)), cos(x), x)))
def has_deriv_at_sin(l):
    point = l.fix()
    larger = real.abs(point) + 1
    f = power_series_sum(sin_coefficients)
    l.have(Lambda(x, sin(x)) == f, by=[sin.defn])
    l.auto(
        by=[
            has_deriv_at_power_series_sum(sin_coefficients, point, larger),
            sin_series_summable(larger),
            cos.defn(point),
            real.abs.defn(larger),
            real.abs_pos(point),
        ]
    )


@Theorem(
    ForAll(n, n >= 0, deriv_coefficients(cos_coefficients)[n] == -sin_coefficients[n])
)
def _deriv_cos_coefficients(l):
    """Differentiating the sine coefficients twice negates them."""
    k = l.fix()
    l.intro()
    result = l.have(
        deriv_coefficients(cos_coefficients)[k]
        == ToReal(k + 1) * ToReal(k + 2) * sin_coefficients[k + 2],
        by=[
            deriv_coefficients.defn(cos_coefficients),
            deriv_coefficients.defn(sin_coefficients),
        ],
    )
    l.rw(result)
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


@Theorem(ForAll(x, has_deriv_at(Lambda(t, cos(t)), -sin(x), x)))
def has_deriv_at_cos(l):
    """The differentiated cosine series sums to minus sine."""
    point = l.fix()
    larger = real.abs(point) + 1
    endpoint = real.abs(point) + 2
    sine_terms = power_series_at(sin_coefficients, point)
    sine_sums = rseq.cumsum(sine_terms)
    deriv_coeffs = deriv_coefficients(cos_coefficients)
    deriv_sums = rseq.cumsum(power_series_at(deriv_coeffs, point))

    summable = l.have(
        Exists(total, rseq.has_sum(sine_terms, total)),
        by=[sin_series_summable(point), rseq.is_summable.defn(sine_terms)],
    )
    value, _ = l.obtain(summable)
    l.have(rseq.has_lim(sine_sums, value), by=[rseq.has_sum.defn(sine_terms, value)])
    l.have(rseq.is_conv(sine_sums), by=[rseq.is_conv.defn(sine_sums)])
    l.have(
        sin(point) == value,
        by=[
            sin.defn(point),
            power_series_sum.defn(sin_coefficients),
            rseq.lim_defn.forall([rseq.A])(sine_sums),
            rseq.lim_unique(sine_sums, rseq.lim(sine_sums), value),
        ],
    )

    l.have(ForAll(n, n >= 0, (-sine_sums)[n] == deriv_sums[n]))
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[rseq.neg.defn(sine_sums), _deriv_cos_partial_sums(point, k)])
    l.have(
        rseq.has_lim(deriv_sums, -value),
        by=[
            rseq.has_lim_neg(sine_sums, value),
            has_lim_congr_nonneg(-sine_sums, deriv_sums, -value),
        ],
    )
    l.have(rseq.is_conv(deriv_sums), by=[rseq.is_conv.defn(deriv_sums)])
    l.have(
        rseq.lim(deriv_sums) == -value,
        by=[
            rseq.lim_defn.forall([rseq.A])(deriv_sums),
            rseq.lim_unique(deriv_sums, rseq.lim(deriv_sums), -value),
        ],
    )

    l.have(
        rseq.is_summable(power_series_at(cos_coefficients, larger)),
        by=[
            differentiated_power_series_summable(sin_coefficients, larger, endpoint),
            sin_series_summable(endpoint),
            real.abs_pos(point),
            real.abs.defn(larger),
            real.abs.defn(endpoint),
        ],
    )
    l.have(Lambda(t, cos(t)) == power_series_sum(cos_coefficients), by=[cos.defn])
    l.auto(
        by=[
            has_deriv_at_power_series_sum(cos_coefficients, point, larger),
            power_series_sum.defn(deriv_coeffs),
            real.abs_pos(point),
            real.abs.defn(larger),
        ]
    )


@Theorem(
    ForAll(
        [f, df, x],
        has_deriv_at(f, df, x),
        has_deriv_at(Lambda(t, sin(f[t])), df * cos(f[x]), x),
    )
)
def has_deriv_at_sin_comp(l):
    f, df, x = l.fixes()
    l.intro()
    l.auto(
        by=[
            has_deriv_at_sin(f[x]),
            has_deriv_at_comp(f, Lambda(t, sin(t)), x, df, cos(f[x])),
        ]
    )


@Theorem(
    ForAll(
        [f, df, x],
        has_deriv_at(f, df, x),
        has_deriv_at(Lambda(t, cos(f[t])), -df * sin(f[x]), x),
    )
)
def has_deriv_at_cos_comp(l):
    f, df, x = l.fixes()
    l.intro()
    l.auto(
        by=[
            has_deriv_at_cos(f[x]),
            has_deriv_at_comp(f, Lambda(t, cos(t)), x, df, -sin(f[x])),
        ]
    )


@Theorem(real.is_cont(Lambda(x, sin(x))))
def sin_is_cont(l):
    l.unfold(real.is_cont)
    point = l.fix()
    f = Lambda(x, sin(x))
    l.auto(by=[has_deriv_at_sin(point), cont_at_of_has_deriv_at(f, point, cos(point))])


@Theorem(ForAll(rseq.a, power_series_sum(rseq.a)[0] == rseq.a[0]))
def _power_series_at_zero(l):
    coeffs = l.fix()
    terms = power_series_at(coeffs, RealVal(0))
    partial = rseq.cumsum(terms)
    value = coeffs[0]
    l.have(partial[0] == 0, by=[rseq.cumsum.defn(terms)])
    l.have(partial[1] == value, by=[rseq.cumsum_succ(terms, 0), real.pownat_zero(0)])
    l.have(ForAll(n, n >= 1, terms[n] == 0))
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[real.pownat_succ(0, k - 1)])
    l.have(ForAll(n, n >= 1, real.abs(terms[n + 1]) <= half * real.abs(terms[n])))
    with l:
        l.fix()
        l.intro()
        l.auto(by=[real.abs.defn(0)])
    h = l.have(
        Exists(total, rseq.has_sum(terms, total)),
        by=[exists_has_sum_of_geometric_decay(terms, half, 1)],
    )
    actual, _ = l.obtain(h)
    l.have(
        partial[1] == value, by=[rseq.cumsum_succ(terms, 0), rseq.cumsum.defn(terms)]
    )
    l.have(
        actual == value,
        by=[has_sum_error_of_geometric_decay(terms, half, 1, actual), real.abs.defn],
    )
    l.have(rseq.has_lim(partial, actual), by=[rseq.has_sum.defn(terms, actual)])
    l.have(rseq.is_conv(partial), by=[rseq.is_conv.defn(partial)])
    l.auto(
        by=[
            power_series_sum.defn(coeffs),
            rseq.lim_defn.forall([rseq.A])(partial),
            rseq.lim_unique(partial, actual, rseq.lim(partial)),
        ]
    )


@Theorem(sin(0) == 0)
def sin_zero(l):
    l.auto(by=[sin.defn(0), _power_series_at_zero(sin_coefficients)])


@Theorem(cos(0) == 1)
def cos_zero(l):
    l.auto(
        by=[
            cos.defn(0),
            _power_series_at_zero(cos_coefficients),
            deriv_coefficients.defn(sin_coefficients),
            real.pownat_zero(-1),
            fact.defn(1),
            fact.defn(0),
        ]
    )


@Theorem(ForAll(x, sin(x) * sin(x) + cos(x) * cos(x) == 1))
def sin_sq_add_cos_sq(l):
    """The sum of the squares has zero derivative and starts at one."""
    x = l.fix()
    sine, cosine = Lambda(t, sin(t)), Lambda(t, cos(t))
    square = Lambda(t, t * t)
    sine_sq, cosine_sq = Lambda(t, square[sine[t]]), Lambda(t, square[cosine[t]])
    energy = sine_sq + cosine_sq
    derivative = l.have(ForAll(t, has_deriv_at(energy, 0, t)))
    with l:
        point = l.fix()
        ds = 2 * sin(point) * cos(point)
        dc = 2 * cos(point) * -sin(point)
        l.have(
            has_deriv_at(sine_sq, ds, point),
            by=[
                has_deriv_at_sin(point),
                has_deriv_at_sq(sin(point)),
                has_deriv_at_comp(sine, square, point, cos(point), 2 * sin(point)),
            ],
        )
        l.have(
            has_deriv_at(cosine_sq, dc, point),
            by=[
                has_deriv_at_cos(point),
                has_deriv_at_sq(cos(point)),
                has_deriv_at_comp(cosine, square, point, -sin(point), 2 * cos(point)),
            ],
        )
        l.auto(by=[has_deriv_at_add(sine_sq, cosine_sq, point, ds, dc)])
    l.specialize(constant_by_mvt, energy, x, 0, derivative)
    l.auto(by=[sin_zero, cos_zero])


@Theorem(real.has_lim_at(Lambda(t, sin(t) / t), 0, 1))
def has_lim_at_sin_div_zero(l):
    f = Lambda(t, sin(t))
    l.auto(
        by=[has_deriv_at_sin(0), sin_zero, cos_zero, has_deriv_at.defn(f, cos(0), 0)]
    )


@Theorem(ForAll([x, y], sin(x - y) == sin(x) * cos(y) - cos(x) * sin(y)))
def sin_sub(l):
    """Subtracting the same angle from both arguments preserves the sine difference."""
    x, y = l.fixes()
    phase_x, phase_y = Lambda(t, x - t), Lambda(t, y - t)
    sx, cx = Lambda(t, sin(phase_x[t])), Lambda(t, cos(phase_x[t]))
    sy, cy = Lambda(t, sin(phase_y[t])), Lambda(t, cos(phase_y[t]))
    left, right = sx * cy, cx * sy
    difference = linear_combination(RealVal(1), left, RealVal(-1), right)
    derivative = l.have(ForAll(t, has_deriv_at(difference, 0, t)))
    with l:
        point = l.fix()
        for origin, phase in ((x, phase_x), (y, phase_y)):
            l.have(
                has_deriv_at(phase, -1, point),
                by=[
                    has_deriv_at_scaled_shift(-1, origin, point),
                ],
            )
            l.have(
                has_deriv_at(Lambda(t, sin(phase[t])), -cos(phase[point]), point),
                by=[
                    has_deriv_at_sin_comp(phase, -1, point),
                ],
            )
            l.have(
                has_deriv_at(Lambda(t, cos(phase[t])), sin(phase[point]), point),
                by=[
                    has_deriv_at_cos_comp(phase, -1, point),
                ],
            )
        # Both products have the same derivative at every angle.
        value = sx[point] * sy[point] - cx[point] * cy[point]
        dleft = l.have(
            has_deriv_at(left, value, point),
            by=[
                has_deriv_at_mul(sx, cy, point, -cx[point], sy[point]),
            ],
        )
        dright = l.have(
            has_deriv_at(right, value, point),
            by=[
                has_deriv_at_mul(cx, sy, point, sx[point], -cy[point]),
            ],
        )
        l.specialize(
            has_deriv_at_linear_combination,
            1,
            left,
            -1,
            right,
            point,
            value,
            value,
            dleft,
            dright,
        )
        l.auto(by=[])
    endpoint_values = l.specialize(constant_by_mvt, difference, 0, y, derivative)
    l.beta(at=endpoint_values)
    for point in (RealVal(0), y):
        for f, g in ((sx, cy), (cx, sy)):
            l.have((f * g)[point] == f[point] * g[point], by=[fmul.defn(f, g)])
    l.auto(by=[sin_zero, cos_zero])
