"""Pi and the principal inverse trigonometric functions."""

from fractions import Fraction
from math import factorial

from kdrag import Theorem, define, define_const, prove
import kdrag.real as real
from kdrag.real import rseq
from kdrag.smt import And, ArithRef, Exists, ForAll, Lambda, Reals, RealVal
from kdrag.tactics import choose_fun, skolem

from .cont import cont_on
from .cos import (
    cos_series_error,
    cos_terms,
    cos_terms_geometric_decay,
    cos_terms_succ,
    cos_terms_zero,
    has_sum_cos_terms,
)
from .deriv import cont_on_of_has_deriv_at
from .ivt import intermediate_value_of_nested_intervals
from .series import has_sum_error_of_geometric_decay
from .sine import sin_series_error
from .trig import (
    cos,
    cos_add,
    cos_zero,
    cosine,
    cos_neg,
    has_deriv_at_cos,
    has_deriv_at_sin,
    pythag,
    sin,
    sin_add,
    sin_neg,
    sine,
)

x, y = Reals("x y")
_lo = RealVal("3.14159") / 2
_hi = RealVal("3.14160") / 2


def _cos_rational_sign(q: Fraction):
    """Check the sign of cos(q) with a finite rational sum and a geometric tail."""
    cutoff = 8
    point = RealVal(str(q))
    terms = cos_terms(point)
    sums = rseq.cumsum(terms)
    term = cos_terms_zero(point)
    partial = prove(sums[0] == 0, by=[rseq.cumsum.defn(terms)])
    value = Fraction(0)
    for index in range(cutoff):
        value += Fraction((-1) ** index, factorial(2 * index)) * q ** (2 * index)
        partial = prove(
            sums[index + 1] == RealVal(str(value)),
            by=[partial, term, rseq.cumsum_succ(terms, index)],
        )
        next_term = Fraction((-1) ** (index + 1), factorial(2 * (index + 1))) * q ** (
            2 * (index + 1)
        )
        term = prove(
            terms[index + 1] == RealVal(str(next_term)),
            by=[term, cos_terms_succ(point, index)],
        )
    error = 2 * abs(next_term)
    tail = prove(
        real.abs(cos(point) - RealVal(str(value))) <= RealVal(str(error)),
        by=[
            partial,
            term,
            real.abs.defn(terms[cutoff]),
            has_sum_cos_terms(point),
            cos_terms_geometric_decay(point),
            has_sum_error_of_geometric_decay(terms, RealVal("1/2"), cutoff, cos(point)),
        ],
    )
    return prove(
        cos(point) > 0 if value > 0 else cos(point) < 0,
        by=[tail, real.abs.defn(cos(point) - RealVal(str(value)))],
    )


@Theorem(Exists(x, _lo < x, x < _hi, cos(x) == 0))
def _exists_half_pi(l):
    l.have(
        cont_on(cosine, real.icc(_lo, _hi)),
        by=[
            cont_on_of_has_deriv_at(cosine, Lambda(x, -sin(x)), _lo, _hi),
            has_deriv_at_cos,
        ],
    )
    l.auto(
        by=[
            intermediate_value_of_nested_intervals(cosine, _lo, _hi, 0),
            _cos_rational_sign(Fraction(314159, 200000)),
            _cos_rational_sign(Fraction(314160, 200000)),
        ]
    )


(half_pi,), _half_pi_spec = skolem(_exists_half_pi)
assert isinstance(half_pi, ArithRef)
pi = define_const("analysis.pi", 2 * half_pi)
pi_bnd = prove(
    And(RealVal("3.14159") < pi, pi < RealVal("3.14160")), by=[_half_pi_spec, pi.defn]
)


@Theorem(ForAll(x, x > 0, x < 2, sin(x) > 0))
def sin_pos_on_zero_two(l):
    x = l.fix()
    l.intros()
    h = x / 2
    l.have(
        sin(h) > 0,
        by=[sin_series_error(h), real.abs.defn(h), real.abs.defn(sin(h) - h)],
    )
    l.have(
        cos(h) > 0,
        by=[cos_series_error(h), real.abs.defn(h), real.abs.defn(cos(h) - 1)],
    )
    l.auto(by=[sin_add(h, h)])


sin_half_pi = prove(
    sin(half_pi) == 1, by=[sin_pos_on_zero_two(half_pi), _half_pi_spec, pythag(half_pi)]
)
cos_pi = prove(
    cos(pi) == -1, by=[cos_add(half_pi, half_pi), _half_pi_spec, pi.defn, sin_half_pi]
)
sin_pi = prove(sin(pi) == 0, by=[pythag(pi), cos_pi])


@Theorem(ForAll(x, 0 < x, x < pi, sin(x) > 0))
def _sin_positive_on_principal_interval(l):
    x = l.fix()
    l.intros()
    l.cases(x <= half_pi)
    l.auto(by=[_half_pi_spec, sin_pos_on_zero_two(x)])
    l.have(sin(pi - x) == sin(x), by=[sin_add(pi, -x), sin_neg(x), sin_pi, cos_pi])
    l.auto(by=[pi.defn, _half_pi_spec, sin_pos_on_zero_two(pi - x)])


@Theorem(ForAll([x, y], 0 <= x, x < y, y <= pi, cos(y) < cos(x)))
def cos_strict_decreasing_on_principal_interval(l):
    x, y = l.fixes()
    l.intros()
    center, radius = (x + y) / 2, (y - x) / 2
    l.have(
        cos(x) - cos(y) == 2 * sin(center) * sin(radius),
        by=[
            cos_add(center, radius),
            cos_add(center, -radius),
            cos_neg(radius),
            sin_neg(radius),
        ],
    )
    l.auto(
        by=[
            _sin_positive_on_principal_interval(center),
            _sin_positive_on_principal_interval(radius),
        ]
    )


@Theorem(ForAll(x, -half_pi < x, x < half_pi, cos(x) > 0))
def _cos_positive_on_principal_interval(l):
    x = l.fix()
    l.intros()
    l.cases(x >= 0)
    for point in (x, -x):
        l.auto(
            by=[
                cos_strict_decreasing_on_principal_interval(point, half_pi),
                cos_neg(x),
                _half_pi_spec,
                pi.defn,
            ]
        )


@Theorem(ForAll([x, y], -half_pi <= x, x < y, y <= half_pi, sin(x) < sin(y)))
def sin_strict_increasing_on_principal_interval(l):
    x, y = l.fixes()
    l.intros()
    center, radius = (x + y) / 2, (y - x) / 2
    l.have(
        sin(y) - sin(x) == 2 * cos(center) * sin(radius),
        by=[
            sin_add(center, radius),
            sin_add(center, -radius),
            cos_neg(radius),
            sin_neg(radius),
        ],
    )
    l.auto(
        by=[
            _cos_positive_on_principal_interval(center),
            _half_pi_spec,
            sin_pos_on_zero_two(radius),
        ]
    )


@Theorem(ForAll(x, x >= -1, x <= 1, Exists(y, 0 <= y, y <= pi, cos(y) == x)))
def _exists_acos(l):
    x = l.fix()
    l.intros()
    l.cases(x == -1, x == 1, And(-1 < x, x < 1))
    l.exists(pi)
    l.auto(by=[cos_pi, pi_bnd])
    l.exists(RealVal(0))
    l.auto(by=[cos_zero, pi_bnd])
    l.have(
        cont_on(cosine, real.icc(0, pi)),
        by=[
            cont_on_of_has_deriv_at(cosine, Lambda(x, -sin(x)), 0, pi),
            has_deriv_at_cos,
        ],
    )
    angle, _ = l.obtain(
        l.have(
            Exists(y, 0 < y, y < pi, cos(y) == x),
            by=[
                intermediate_value_of_nested_intervals(cosine, 0, pi, x),
                cos_zero,
                cos_pi,
                pi_bnd,
            ],
        )
    )
    l.exists(angle)
    l.auto(by=[])


@Theorem(
    ForAll(x, x >= -1, x <= 1, Exists(y, -half_pi <= y, y <= half_pi, sin(y) == x))
)
def _exists_asin(l):
    x = l.fix()
    l.intros()
    l.cases(x == -1, x == 1, And(-1 < x, x < 1))
    l.exists(-half_pi)
    l.auto(by=[sin_half_pi, sin_neg(half_pi), _half_pi_spec])
    l.exists(half_pi)
    l.auto(by=[sin_half_pi, _half_pi_spec])
    l.have(
        cont_on(sine, real.icc(-half_pi, half_pi)),
        by=[cont_on_of_has_deriv_at(sine, cosine, -half_pi, half_pi), has_deriv_at_sin],
    )
    angle, _ = l.obtain(
        l.have(
            Exists(y, -half_pi < y, y < half_pi, sin(y) == x),
            by=[
                intermediate_value_of_nested_intervals(sine, -half_pi, half_pi, x),
                sin_half_pi,
                sin_neg(half_pi),
                _half_pi_spec,
            ],
        )
    )
    l.exists(angle)
    l.auto(by=[])


(_acos,), _acos_spec = choose_fun([x], Exists(y, 0 <= y, y <= pi, cos(y) == x))
(_asin,), _asin_spec = choose_fun(
    [x], Exists(y, -half_pi <= y, y <= half_pi, sin(y) == x)
)
acos = define("analysis.acos", x, _acos(x))
asin = define("analysis.asin", x, _asin(x))


@Theorem(
    ForAll(x, x >= -1, x <= 1, And(0 <= acos(x), acos(x) <= pi, cos(acos(x)) == x))
)
def _acos_correct(l):
    x = l.fix()
    l.intros()
    l.auto(by=[_exists_acos(x), _acos_spec(x), acos.defn(x)])


@Theorem(
    ForAll(
        x,
        x >= -1,
        x <= 1,
        And(-half_pi <= asin(x), asin(x) <= half_pi, sin(asin(x)) == x),
    )
)
def _asin_correct(l):
    x = l.fix()
    l.intros()
    l.auto(by=[_exists_asin(x), _asin_spec(x), asin.defn(x)])


@Theorem(ForAll(x, x >= -1, x <= 1, cos(acos(x)) == x))
def acos_cos(l):
    x = l.fix()
    l.intros()
    l.auto(by=[_acos_correct(x)])


@Theorem(ForAll(x, x >= -1, x <= 1, And(0 <= acos(x), acos(x) <= pi)))
def acos_range(l):
    x = l.fix()
    l.intros()
    l.auto(by=[_acos_correct(x)])


@Theorem(ForAll(x, x >= -1, x <= 1, sin(asin(x)) == x))
def asin_sin(l):
    x = l.fix()
    l.intros()
    l.auto(by=[_asin_correct(x)])


@Theorem(ForAll(x, x >= -1, x <= 1, And(-pi / 2 <= asin(x), asin(x) <= pi / 2)))
def asin_range(l):
    x = l.fix()
    l.intros()
    l.auto(by=[_asin_correct(x), pi.defn])
