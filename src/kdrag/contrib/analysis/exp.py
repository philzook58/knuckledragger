"""Analytic derivatives for the real exponential."""

from kdrag import Theorem
from kdrag.smt import Const, ForAll, Lambda, Reals, RealVal
import kdrag.theories.real as real

from .deriv import has_deriv_at, has_deriv_at_comp, has_deriv_at_iff_remainder

__all__ = ["has_deriv_at_exp", "has_deriv_at_exp_comp"]

f = Const("f", real.RFun)
t, p, df = Reals("t p df")


@Theorem(ForAll(p, has_deriv_at(Lambda(t, real.exp(t)), real.exp(p), p)))
def has_deriv_at_exp(l):
    """Recover the analytic derivative from the existing exponential laws."""
    p = l.fix()
    l.rw(has_deriv_at_iff_remainder(Lambda(t, real.exp(t)), real.exp(p), p))
    eps = l.fix()
    l.intro()
    l.have(real.exp(p) > 0, by=[real.exp_pos(p)])
    radius = real.min(RealVal("1/2"), eps / (2 * real.exp(p)))
    l.exists(radius)
    l.split()
    l.auto(by=[real.min.defn])
    point = l.fix()
    l.intro()
    h = point - p
    l.have(real.abs(h) < RealVal("1/2"), by=[real.min.defn])
    l.have(1 - h > RealVal("1/2"), by=[real.abs.defn(h)])
    l.have(real.exp(h) * real.exp(-h) == 1, by=[real.exp_add(h, -h), real.exp_zero])
    l.have((1 - h) * real.exp(h) <= 1, by=[real.exp_lower(-h), real.exp_pos(h)])
    error = real.exp(h) - 1 - h
    l.have(0 <= error, by=[real.exp_lower(h)])
    l.have((1 - h) * error <= h * h, by=[])
    l.have(error <= 2 * real.abs(h) * real.abs(h), by=[real.abs.defn(h)])
    l.have(real.exp(p) * 2 * real.abs(h) <= eps, by=[real.min.defn])
    remainder = l.have(
        real.exp(point) - real.exp(p) - real.exp(p) * h == real.exp(p) * error,
        by=[real.exp_add(p, h)],
    )
    l.have(real.exp(p) * error <= eps * real.abs(h), by=[real.abs_pos(h)])
    l.rw(remainder)
    l.auto(by=[real.abs.defn(real.exp(p) * error)])


@Theorem(
    ForAll(
        [f, df, p],
        has_deriv_at(f, df, p),
        has_deriv_at(Lambda(t, real.exp(f[t])), df * real.exp(f[p]), p),
    )
)
def has_deriv_at_exp_comp(l):
    f, df, p = l.fixes()
    l.intro()
    l.auto(
        by=[
            has_deriv_at_exp(f[p]),
            has_deriv_at_comp(f, Lambda(t, real.exp(t)), p, df, real.exp(f[p])),
        ]
    )
