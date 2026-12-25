"""Polar representation and multiplication (Bak & Newman §1.2).

`cis(t) = cos t + i sin t` uses the analytic sine and cosine of
`contrib.analysis.trig`, whose addition formulas give `cis_mul`; the
principal angle comes from `contrib.analysis.inverse_trig.acos`.
"""

from kdrag import Complex, Theorem, define
from kdrag.smt import And, Consts, Exists, ForAll, If, RealVal, Reals
import kdrag.real as real
from kdrag.contrib.analysis.inverse_trig import (
    acos,
    acos_cos,
    acos_range,
    pi,
    pi_bnd,
    sin_pi,
)
from kdrag.contrib.analysis.trig import (
    cos,
    cos_add,
    cos_neg,
    pythag,
    sin,
    sin_add,
    sin_neg,
)
from kdrag.contrib.complex.basic import (
    abs_re_le_norm,
    mul,
    mul_assoc,
    mul_comm,
    norm,
    norm_eq_of_mul_self,
    norm_mul_self_eq_norm_sq,
    norm_nonneg,
    norm_sq,
)

z = Consts("z", Complex)[0]
r, s, t, u = Reals("r s t u")

cis = define("C.cis", [t], Complex.C(cos(t), sin(t)))
rcis = define("C.rcis", [r, t], Complex.C(r, 0) * cis(t))


@Theorem(ForAll([t, u], cis(t) * cis(u) == cis(t + u)))
def cis_mul(l):
    """The addition formulas for cosine and sine."""
    t, u = l.fixes()
    ct, st, cu, su = cos(t), sin(t), cos(u), sin(u)
    product = cis(t) * cis(u)
    # Multiply on coordinates, then apply the addition formulas.
    l.have(cis(t) == Complex.C(ct, st), by=[cis.defn(t)])
    l.have(cis(u) == Complex.C(cu, su), by=[cis.defn(u)])
    l.have(product.re == ct * cu - st * su, by=[mul.defn(cis(t), cis(u))])
    l.have(product.im == ct * su + st * cu, by=[mul.defn(cis(t), cis(u))])
    l.have(cos(t + u) == ct * cu - st * su, by=[cos_add(t, u)])
    l.have(sin(t + u) == st * cu + ct * su, by=[sin_add(t, u)])
    l.auto(by=[cis.defn(t + u)])


@Theorem(ForAll([r, t], rcis(r, t) == Complex.C(r * cos(t), r * sin(t))))
def rcis_coords(l):
    r, t = l.fixes()
    l.auto(by=[rcis.defn(r, t), mul.defn(Complex.C(r, 0), cis(t)), cis.defn(t)])


@Theorem(ForAll([r, t], norm(rcis(r, t)) == real.abs(r)))
def norm_rcis(l):
    r, t = l.fixes()
    point = rcis(r, t)
    l.have(
        norm_sq(point) == r * r, by=[norm_sq.defn(point), rcis_coords(r, t), pythag(t)]
    )
    l.auto(by=[norm_eq_of_mul_self(point, real.abs(r)), real.abs.defn(r)])


@Theorem(ForAll([t], norm(cis(t)) == RealVal(1)))
def norm_cis(l):
    t = l.fix()
    l.have(
        norm_sq(cis(t)) == RealVal(1), by=[norm_sq.defn(cis(t)), cis.defn(t), pythag(t)]
    )
    l.auto(by=[norm_eq_of_mul_self(cis(t), RealVal(1))])


@Theorem(ForAll([r, s, t, u], rcis(r, t) * rcis(s, u) == rcis(r * s, t + u)))
def rcis_mul(l):
    r, s, t, u = l.fixes()
    a, b = Complex.C(r, 0), Complex.C(s, 0)
    ct, cu = cis(t), cis(u)
    l.rw(rcis.defn(r, t))
    l.rw(rcis.defn(s, u))
    l.rw(rcis.defn(r * s, t + u))
    # (a cis t)(b cis u) = (a b)(cis t cis u).
    l.rw(mul_assoc(a, ct, b * cu), rev=True)
    l.rw(mul_assoc(ct, b, cu))
    l.rw(mul_comm(ct, b))
    l.rw(mul_assoc(b, ct, cu), rev=True)
    l.rw(mul_assoc(a, b, ct * cu))
    l.rw(cis_mul(t, u))
    l.auto(by=[mul.defn(a, b)])


@Theorem(ForAll([z], Exists([t], And(-pi < t, t <= pi, z == rcis(norm(z), t)))))
def exists_rcis(l):
    """Every point has polar form with radius |z| and angle in (-π, π]."""
    z = l.fix()
    radius = norm(z)
    l.have(
        radius * radius == z.re * z.re + z.im * z.im,
        by=[norm_mul_self_eq_norm_sq(z), norm_sq.defn(z)],
    )
    l.have(RealVal(0) <= radius, by=[norm_nonneg(z)])
    l.cases(radius == 0)
    with l:
        l.exists(RealVal(0))
        l.auto(by=[rcis_coords(radius, RealVal(0)), pi_bnd])
    with l:
        x = z.re / radius
        angle = acos(x)
        l.have(x >= -1, by=[abs_re_le_norm(z), real.abs.defn(z.re)])
        l.have(x <= 1, by=[abs_re_le_norm(z), real.abs.defn(z.re)])
        l.have(radius * cos(angle) == z.re, by=[acos_cos(x)])
        y = radius * sin(angle)
        l.have(y * y == z.im * z.im, by=[pythag(angle)])
        # Either sign of the sine is available without changing the cosine.
        witness = If(y == z.im, angle, -angle)
        l.have(
            z == rcis(radius, witness),
            by=[rcis_coords(radius, witness), cos_neg(angle), sin_neg(angle)],
        )
        # At π the sine vanishes, so the witness keeps π and avoids -π.
        l.have(And(-pi < witness, witness <= pi), by=[acos_range(x), sin_pi, pi_bnd])
        l.exists(witness)
        l.auto()
