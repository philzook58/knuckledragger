from fractions import Fraction
from itertools import islice
import pytest
from kdrag import QForAll, prove
from kdrag.smt import Lambda, Real, RealVal, simplify
import kdrag.real as R
from kdrag.contrib.analysis.sine import sin_series
from kdrag.contrib.canalysis.bounds import refine, sine_bounds, sqrt_bounds
from kdrag.contrib.canalysis.modulus import (
    inverse_residual,
    lower_slope_on,
    lipschitz_modulus,
    has_lipschitz_on,
    forget_modulus,
    sqrt_modulus,
)


@pytest.mark.parametrize(
    "stream,fun,qs",
    [
        (sine_bounds, sin_series, ["-1", "-1/2", "0", "1/2", "1"]),
        (sqrt_bounds, R.sqrt, ["0", "1/4", "2", "9"]),
    ],
)
def test_bounds(stream, fun, qs):
    for q in qs:
        pf = refine(islice(stream(q), 12), Fraction(1, 10**8))
        lo, hi = pf.thm.arg(0).children()
        assert pf.thm.eq(R.icc(lo, hi)[fun(RealVal(q))])
        assert 0 <= hi.as_fraction() - lo.as_fraction() <= Fraction(1, 10**8)


def test_invalid():
    with pytest.raises(ValueError):
        next(sine_bounds(2))
    with pytest.raises(ValueError):
        next(sqrt_bounds(-1))
    with pytest.raises(TypeError):
        next(sine_bounds(0.1))
    with pytest.raises(ValueError):
        refine(sqrt_bounds(2), 0)


def test_inverse_square():
    x = Real("x")
    f = Lambda(x, x * x)
    A = R.icc(1, 2)
    slope = prove(
        lower_slope_on(f, A, 2), by=[lower_slope_on.defn(f, A, 2), R.icc.defn(1, 2)]
    )
    # (7/5)^2 misses 2 by 1/25. The lower slope halves that error.
    u, v = RealVal("7/5"), R.sqrt(2)
    e = RealVal("1/25")
    prove(
        R.icc(RealVal("69/50"), RealVal("71/50"))[v],
        by=[
            inverse_residual(f, A, 2, u, v, 2, e),
            slope,
            R.sqrt_pos(2),
            R.sqr_sqrt(2),
            R.sqr.defn(v),
            R.icc.defn(1, 2),
            R.abs.defn(u * u - 2),
        ],
    )


def test_continuity():
    x = Real("x")
    f = Lambda(x, x * x)
    A = R.icc(1, 2)
    lip = prove(
        has_lipschitz_on(f, A, 4),
        by=[has_lipschitz_on.defn(f, A, 4), R.icc.defn(1, 2), R.abs.defn],
    )
    from kdrag.contrib.analysis.cont import uniform_cont_on

    prove(
        uniform_cont_on(f, A),
        by=[lip, lipschitz_modulus(f, A, 4), forget_modulus(f, A, Lambda(x, x / 4))],
    )
    prove(
        uniform_cont_on(Lambda(x, R.sqrt(x)), Lambda(x, x >= 0)),
        by=[
            sqrt_modulus,
            forget_modulus(Lambda(x, R.sqrt(x)), Lambda(x, x >= 0), Lambda(x, x * x)),
        ],
    )


def test_interval():
    from kdrag.contrib.canalysis.interval import bound, endpoints

    t = sin_series(RealVal("1/2"))
    s = R.sqrt(RealVal(2))
    facts = [next(sine_bounds("1/2")), next(sqrt_bounds(2))]
    assert endpoints(bound(t * t, by=facts)) == (0, Fraction(9, 25))
    assert endpoints(bound((1 - t * t) / s, by=facts)) == (
        Fraction(16, 75),
        Fraction(3, 2),
    )
    assert endpoints(bound(-s + t, by=facts)) == (Fraction(-18, 5), Fraction(-1, 15))
    with pytest.raises(ValueError, match="zero"):
        bound(s / t, by=facts)
    with pytest.raises(ValueError, match="missing"):
        bound(s)


@pytest.mark.parametrize(
    "target, expected",
    [
        ("9/4", [(1, 2), (Fraction(5, 4), Fraction(7, 4))]),
        ("3", [(1, 2), (Fraction(3, 2), 2)]),
        ("1", [(1, 2), (1, Fraction(3, 2))]),
    ],
)
def test_bridger_inverse(target, expected):
    from kdrag.contrib.canalysis.inverse import inverse_bounds

    x = Real("x")
    f = Lambda(x, x * x)
    A = R.icc(1, 2)
    slope = prove(
        lower_slope_on(f, A, 2), by=[lower_slope_on.defn(f, A, 2), R.icc.defn(1, 2)]
    )
    b = RealVal(target)

    def approximate(width):
        # Use a nonzero-width enclosure even when the target is rational.
        lo, hi = b - width / 2, b + width / 2
        lo, hi = simplify(lo), simplify(hi)
        return prove(R.icc(lo, hi)[b], by=[R.icc.defn(lo, hi)])

    def evaluate(q, width):
        v = RealVal(str(q.as_fraction() ** 2))
        return prove(R.icc(v, v)[f[q]], by=[R.icc.defn(v, v)])

    bounds = list(
        islice(
            inverse_bounds(
                f, 1, 2, b, 2, by=[slope], evaluate=evaluate, approximate=approximate
            ),
            10,
        )
    )
    y = Real("y")
    for pf, (lo, hi) in zip(bounds, expected):
        assert pf.thm.body().eq(
            QForAll(
                [y], A[y], f[y] == b, R.icc(RealVal(str(lo)), RealVal(str(hi)))[y]
            ).body()
        )


def test_exp_enclosures():
    from kdrag.contrib.canalysis.exponential import exp, exp_bounds
    from kdrag.contrib.canalysis.interval import endpoints

    for q in ("0", "1/2", "1"):
        pf = refine(islice(exp_bounds(q), 20), "1/1000000")
        lo, hi = endpoints(pf)
        assert 0 <= hi - lo <= Fraction(1, 1000000)
        assert pf.thm.arg(1).eq(exp(RealVal(q)))
    with pytest.raises(ValueError):
        next(exp_bounds("3/2"))


def test_log2_from_exp_enclosures():
    from kdrag.contrib.canalysis.exponential import log2, log2_bounds
    from kdrag.contrib.canalysis.interval import endpoints

    pf = refine(islice(log2_bounds(), 21), "1/1000000")
    lo, hi = endpoints(pf)
    assert hi - lo == Fraction(1, 2**20)
    assert Fraction("0.693146") < lo < hi < Fraction("0.693148")
    assert pf.thm.arg(1).eq(log2)
