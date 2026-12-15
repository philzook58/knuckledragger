"""Certified midpoint quadrature for Lipschitz functions."""

from math import ceil

from kdrag import Theorem, kernel, prove, smt
from kdrag.contrib.analysis.cont import cont_on, cont_on_mono, cont_within_at
from kdrag.contrib.analysis.darboux_algebra import darboux_integral_mono
from kdrag.contrib.analysis.darboux_ftc import darboux_integral_eq_sub_of_has_deriv_at
from kdrag.contrib.analysis.darboux_integral import (
    exists_darboux_integral_of_cont_on,
    has_darboux_integral,
)
from kdrag.contrib.analysis.darboux_split import has_darboux_integral_join
from kdrag.contrib.analysis.deriv import (
    cont_on_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_const,
    has_deriv_at_const_mul,
    has_deriv_at_id,
    has_deriv_at_sq,
)
import kdrag.real as R
from kdrag.real.rset import icc_subset_icc_iff

from .bounds import _rational
from .interval import endpoints
from .modulus import has_lipschitz_on

a, b, u, v, x, k, c, d, I, eta = smt.Reals("a b u v x k c d I eta")
f = smt.Const("f", R.RFun)
A = smt.Const("A", R.icc(0, 1).sort())
affine = smt.Lambda(x, c + d * x)
primitive = smt.Lambda(x, c * x + (d / 2) * (x * x))


@Theorem(smt.ForAll([c, d, x], has_deriv_at(primitive, affine[x], x)))
def _affine_primitive(l):
    offset, slope, point = l.fixes()
    identity, square = smt.Lambda(x, x), smt.Lambda(x, x * x)
    linear = smt.Lambda(x, offset * x)
    quadratic = smt.Lambda(x, (slope / 2) * (x * x))
    l.have(
        has_deriv_at(linear, offset, point),
        by=[has_deriv_at_id(point), has_deriv_at_const_mul(offset, identity, point, 1)],
    )
    l.have(
        has_deriv_at(quadratic, slope * point, point),
        by=[
            has_deriv_at_sq(point),
            has_deriv_at_const_mul(slope / 2, square, point, 2 * point),
        ],
    )
    l.auto(by=[has_deriv_at_add(linear, quadratic, point, offset, slope * point)])


@Theorem(
    smt.ForAll(
        [c, d, u, v],
        u <= v,
        has_darboux_integral(affine, u, v, (v - u) * (c + d * (u + v) / 2)),
    )
)
def _affine_integral(l):
    offset, slope, left, right = l.fixes()
    l.intro()
    fun = smt.Lambda(x, offset + slope * x)
    prim = smt.Lambda(x, offset * x + (slope / 2) * (x * x))
    l.have(smt.ForAll(x, has_deriv_at(fun, slope, x)))
    with l:
        point = l.fix()
        l.auto(
            by=[
                has_deriv_at_id(point),
                has_deriv_at_const_mul(slope, smt.Lambda(x, x), point, 1),
                has_deriv_at_const(offset, point),
                has_deriv_at_add(
                    smt.Lambda(x, offset), smt.Lambda(x, slope * x), point, 0, slope
                ),
            ]
        )
    l.have(
        cont_on(fun, R.icc(left, right)),
        by=[cont_on_of_has_deriv_at(fun, smt.Lambda(x, slope), left, right)],
    )
    value, _ = l.obtain(
        l.have(
            smt.Exists(I, has_darboux_integral(fun, left, right, I)),
            by=[exists_darboux_integral_of_cont_on(fun, left, right)],
        )
    )
    l.have(smt.ForAll(x, has_deriv_at(prim, fun[x], x)))
    with l:
        point = l.fix()
        l.auto(by=[_affine_primitive(offset, slope, point)])
    l.have(
        cont_on(prim, R.icc(left, right)),
        by=[cont_on_of_has_deriv_at(prim, fun, left, right)],
    )
    l.have(
        value == prim[right] - prim[left],
        by=[
            darboux_integral_eq_sub_of_has_deriv_at(prim, fun, left, right, value),
        ],
    )
    l.auto()


@Theorem(smt.ForAll([f, A, k], has_lipschitz_on(f, A, k), cont_on(f, A)))
def _lipschitz_continuous(l):
    _, _, K = l.fixes()
    l.unfold(has_lipschitz_on, cont_on)
    _, lip = l.andE(l.intro())
    p = l.fix()
    l.unfold(cont_within_at)
    l.intro()
    eps = l.fix()
    l.intro()
    l.exists(eps / K)
    l.split()
    l.auto()
    q = l.fix()
    l.intros()
    l.specialize(lip, p, q)
    l.auto()


def _cell_error(left, right, K, tolerance):
    width = right - left
    return K * width * width / 4 + tolerance * width


@Theorem(
    smt.ForAll(
        [f, a, b, u, v, k, c, eta],
        has_lipschitz_on(f, R.icc(a, b), k),
        a <= u,
        u <= v,
        v <= b,
        eta >= 0,
        R.abs(f[(u + v) / 2] - c) <= eta,
        smt.Exists(
            I,
            has_darboux_integral(f, u, v, I),
            R.abs(I - (v - u) * c) <= _cell_error(u, v, k, eta),
        ),
    )
)
def midpoint_cell(l):
    """Integrate the two affine sides of the Lipschitz bound around the midpoint."""
    F, left, right, p, q, K, sample, tol = l.fixes()
    l.intros()
    midpoint = (p + q) / 2
    domain = R.icc(left, right)
    l.have(cont_on(F, domain), by=[_lipschitz_continuous(F, domain, K)])
    for start, end, sign in ((p, midpoint, -1), (midpoint, q, 1)):
        cell = R.icc(start, end)
        l.have(
            cont_on(F, cell),
            by=[
                cont_on_mono(F, domain, cell),
                icc_subset_icc_iff(start, end, left, right),
            ],
        )
        val, _ = l.obtain(
            l.have(
                smt.Exists(I, has_darboux_integral(F, start, end, I)),
                by=[exists_darboux_integral_of_cont_on(F, start, end)],
            )
        )
        if sign == -1:
            left_value = val
        else:
            right_value = val
        for direction in (-1, 1):
            gradient = direction * sign * K
            offset = sample + direction * tol - gradient * midpoint
            line = smt.Lambda(x, offset + gradient * x)
            line_area = (end - start) * (offset + gradient * (start + end) / 2)
            if direction == -1:
                ordered = smt.ForAll(x, start <= x, x <= end, line[x] <= F[x])
                bound = darboux_integral_mono(line, F, start, end, line_area, val)
            else:
                ordered = smt.ForAll(x, start <= x, x <= end, F[x] <= line[x])
                bound = darboux_integral_mono(F, line, start, end, val, line_area)
            l.have(ordered)
            with l:
                z = l.fix()
                l.intros()
                l.have(
                    R.abs(F[z] - F[midpoint]) <= K * R.abs(z - midpoint),
                    by=[has_lipschitz_on.defn(F, domain, K), R.icc.defn(left, right)],
                )
                l.auto(
                    by=[
                        R.abs.defn(F[z] - F[midpoint]),
                        R.abs.defn(z - midpoint),
                        R.abs.defn(F[midpoint] - sample),
                    ]
                )
            l.have(
                line_area <= val if direction == -1 else val <= line_area,
                by=[bound, _affine_integral(offset, gradient, start, end)],
            )
    l.exists(left_value + right_value)
    l.auto(
        by=[
            has_darboux_integral_join(F, p, midpoint, q, left_value, right_value),
            R.abs.defn(left_value + right_value - (q - p) * sample),
        ]
    )


def midpoint_integral(f, lo, hi, lipschitz, width, *, by, evaluate):
    """Prove existence of a Darboux integral in a rational enclosure.

    Supply a proof of has_lipschitz_on(f, icc(lo, hi), lipschitz).
    evaluate(q, w) encloses f[q] in a rational interval of width at most w.
    The requested width is the full width of the resulting enclosure.
    """
    lo, hi, K, width = map(_rational, (lo, hi, lipschitz, width))
    length = hi.as_fraction() - lo.as_fraction()
    K_exact = K.as_fraction()
    requested = width.as_fraction()
    if length <= 0 or K_exact <= 0 or requested <= 0:
        raise ValueError("expected lo < hi and a positive Lipschitz bound and width")
    n = ceil(K_exact * length**2 / requested)
    step = length / n
    tolerance = requested / (4 * length)
    slope = prove(has_lipschitz_on(f, R.icc(lo, hi), K), by=list(by))
    left = lo
    center = 0
    prefix = None
    error_facts = []
    for i in range(n):
        right = _rational(lo.as_fraction() + (i + 1) * step)
        midpoint = _rational((left.as_fraction() + right.as_fraction()) / 2)
        sample = evaluate(midpoint, _rational(2 * tolerance))
        low, high = endpoints(sample)
        if not 0 <= high - low <= 2 * tolerance:
            raise ValueError("sample enclosure exceeds the requested width")
        value = (low + high) / 2
        point, error = _rational(value), _rational(tolerance)
        cell_center = _rational(step * value)
        cell_radius = _rational(K_exact * step**2 / 4 + tolerance * step)

        def cell_claim(integral_value):
            return smt.And(
                has_darboux_integral(f, left, right, integral_value),
                R.abs(integral_value - cell_center) <= cell_radius,
            )

        exists = prove(
            smt.Exists(I, cell_claim(I)),
            by=[
                slope,
                midpoint_cell(f, lo, hi, left, right, K, point, error),
                sample,
                R.icc.defn(_rational(low), _rational(high)),
                R.abs.defn(f[midpoint] - point),
            ],
        )
        exists_thm = exists.thm
        assert isinstance(exists_thm, smt.QuantifierRef)
        (cell_value,), choice = kernel.obtain(exists_thm)
        cell_fact = prove(cell_claim(cell_value), by=[exists, choice])
        if prefix is None:
            prefix = cell_value, cell_fact
        else:
            integral, certificate = prefix
            join = has_darboux_integral_join(f, lo, left, right, integral, cell_value)
            total = integral + cell_value
            prefix = (
                total,
                prove(
                    has_darboux_integral(f, lo, right, total),
                    by=[certificate, cell_fact, join],
                ),
            )
        error_facts.extend((cell_fact, R.abs.defn(cell_value - cell_center)))
        center += step * value
        left = right

    assert prefix is not None
    integral, certificate = prefix
    radius = n * (K_exact * step**2 / 4 + tolerance * step)
    lower, upper = _rational(center - radius), _rational(center + radius)
    enclosure = prove(
        R.icc(lower, upper)[integral], by=[*error_facts, R.icc.defn(lower, upper)]
    )
    return prove(
        smt.Exists(I, has_darboux_integral(f, lo, hi, I), R.icc(lower, upper)[I]),
        by=[certificate, enclosure],
    )
