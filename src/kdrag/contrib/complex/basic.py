"""The complex plane: conjugate, modulus, and the triangle inequality.

Bak & Newman §1.2. A complex number is the `kdrag.Complex` record of its
real and imaginary parts; the field operations come from `kdrag`. The modulus
is `norm`, following mathlib's `‖z‖`, and its square without the root is
`norm_sq` (mathlib `Complex.normSq`, Isabelle `(cmod z)²`).
"""

from kdrag import Complex, Theorem, complex_add as add, complex_mul as mul, define
import kdrag.notation as notation
from kdrag.smt import Consts, ForAll, RealVal, Reals
import kdrag.real as real

z, w = Consts("z w", Complex)
t = Reals("t")[0]

# `kdrag` defines only `+`, `*`, `/` on `Complex`.
neg = notation.neg.define([z], Complex.C(-z.re, -z.im))
sub = notation.sub.define([z, w], Complex.C(z.re - w.re, z.im - w.im))
u = Consts("u", Complex)[0]
one, zero = Complex.C(1, 0), Complex.C(0, 0)

# Ring laws, proved on coordinates.
mul_one = ForAll(z, z * one == z).by(mul.defn)
mul_zero = ForAll(z, z * zero == zero).by(mul.defn)
mul_comm = ForAll([z, w], z * w == w * z).by(mul.defn)
mul_assoc = ForAll([z, w, u], z * (w * u) == (z * w) * u).by(mul.defn)
mul_left_comm = ForAll([z, w, u], z * (w * u) == w * (z * u)).by(mul.defn)
one_mul = ForAll(z, one * z == z).by(mul.defn)
neg_one_mul = ForAll(z, Complex.C(-1, 0) * z == -z).by(mul.defn, neg.defn)
mul_add = ForAll([z, w, u], z * (w + u) == z * w + z * u).by(add.defn, mul.defn)
mul_sub = ForAll([z, w, u], z * (w - u) == z * w - z * u).by(sub.defn, mul.defn)
add_sub_cancel = ForAll([z, w], z + (w - z) == w).by(add.defn, sub.defn)
conj = define("C.conj", [z], Complex.C(z.re, -z.im))
norm_sq = define("C.norm_sq", [z], z.re * z.re + z.im * z.im)
norm = define("C.norm", [z], real.sqrt(norm_sq(z)))


@Theorem(ForAll([z], RealVal(0) <= norm_sq(z)))
def norm_sq_nonneg(l):
    l.fix()
    l.auto(by=[norm_sq.defn])


@Theorem(ForAll([z], z * conj(z) == Complex.C(norm_sq(z), 0)))
def mul_conj(l):
    l.fix()
    l.auto(by=[mul.defn, conj.defn, norm_sq.defn])


@Theorem(ForAll([z, w], norm_sq(z * w) == norm_sq(z) * norm_sq(w)))
def norm_sq_mul(l):
    l.fixes()
    l.auto(by=[mul.defn, norm_sq.defn])


@Theorem(ForAll([z], RealVal(0) <= norm(z)))
def norm_nonneg(l):
    z = l.fix()
    l.auto(by=[norm.defn, real.sqrt_pos, norm_sq_nonneg(z)])


@Theorem(ForAll([z], norm(z) * norm(z) == norm_sq(z)))
def norm_mul_self_eq_norm_sq(l):
    z = l.fix()
    l.auto(by=[norm.defn, real.sqrt_square, norm_sq_nonneg(z)])


@Theorem(ForAll([z, t], RealVal(0) <= t, t * t == norm_sq(z), norm(z) == t))
def norm_eq_of_mul_self(l):
    """The modulus is the unique nonnegative square root of `norm_sq`."""
    z, t = l.fixes()
    l.intros()
    # Two nonnegative reals with equal squares are equal.
    l.auto(by=[norm_nonneg(z), norm_mul_self_eq_norm_sq(z)])


@Theorem(ForAll([z], real.abs(z.re) <= norm(z)))
def abs_re_le_norm(l):
    z = l.fix()
    l.auto(
        by=[real.abs.defn, norm_sq.defn, norm_nonneg(z), norm_mul_self_eq_norm_sq(z)]
    )


@Theorem(ForAll([z], real.abs(z.im) <= norm(z)))
def abs_im_le_norm(l):
    z = l.fix()
    l.auto(
        by=[real.abs.defn, norm_sq.defn, norm_nonneg(z), norm_mul_self_eq_norm_sq(z)]
    )


@Theorem(ForAll([z], norm(z) <= real.abs(z.re) + real.abs(z.im)))
def norm_le_abs_re_add_abs_im(l):
    z = l.fix()
    l.auto(
        by=[real.abs.defn, norm_sq.defn, norm_nonneg(z), norm_mul_self_eq_norm_sq(z)]
    )


@Theorem(ForAll([z, w], norm(z * w) == norm(z) * norm(w)))
def norm_mul(l):
    z, w = l.fixes()
    l.have(RealVal(0) <= norm(z) * norm(w), by=[norm_nonneg(z), norm_nonneg(w)])
    l.have(
        (norm(z) * norm(w)) * (norm(z) * norm(w)) == norm_sq(z * w),
        by=[norm_mul_self_eq_norm_sq(z), norm_mul_self_eq_norm_sq(w), norm_sq_mul],
    )
    l.auto(by=[norm_eq_of_mul_self(z * w, norm(z) * norm(w))])


@Theorem(ForAll([z], norm(conj(z)) == norm(z)))
def norm_conj(l):
    z = l.fix()
    l.have(norm_sq(conj(z)) == norm_sq(z), by=[conj.defn, norm_sq.defn])
    l.auto(
        by=[
            norm_eq_of_mul_self(conj(z), norm(z)),
            norm_nonneg(z),
            norm_mul_self_eq_norm_sq(z),
        ]
    )


@Theorem(ForAll([z, w], z.re * w.re + z.im * w.im <= norm(z) * norm(w)))
def re_mul_conj_le_norm_mul_norm(l):
    """Cauchy–Schwarz in the plane: `Re (z * conj w) ≤ |z| |w|`."""
    z, w = l.fixes()
    # Re (z w̄) ≤ |z w̄| = |z| |w̄| = |z| |w|.
    l.have((z * conj(w)).re == z.re * w.re + z.im * w.im, by=[mul.defn, conj.defn])
    l.auto(
        by=[
            abs_re_le_norm(z * conj(w)),
            norm_mul(z, conj(w)),
            norm_conj(w),
            real.abs.defn((z * conj(w)).re),
        ]
    )


@Theorem(ForAll([z, w], norm(z + w) <= norm(z) + norm(w)))
def norm_add_le(l):
    """The triangle inequality (Bak & Newman §1.2)."""
    z, w = l.fixes()
    s, u, v = norm(z), norm(w), norm(z + w)
    # Expand |z + w|² and bound the cross term by Cauchy–Schwarz.
    l.have(
        v * v == s * s + u * u + 2 * (z.re * w.re + z.im * w.im),
        by=[
            norm_mul_self_eq_norm_sq(z),
            norm_mul_self_eq_norm_sq(w),
            norm_mul_self_eq_norm_sq(z + w),
            norm_sq.defn,
            add.defn,
        ],
    )
    l.have(v * v <= (s + u) * (s + u), by=[re_mul_conj_le_norm_mul_norm(z, w)])
    # Compare nonnegative reals through their squares.
    l.auto(by=[norm_nonneg(z), norm_nonneg(w), norm_nonneg(z + w)])


@Theorem(ForAll(z, z != Complex.C(0, 0), norm(z) > 0))
def norm_pos(l):
    z = l.fix()
    l.intro()
    # A zero modulus forces both coordinates to vanish.
    l.auto(by=[norm_nonneg(z), norm_mul_self_eq_norm_sq(z), norm_sq.defn(z)])


@Theorem(ForAll([z, w], norm(z - w) == norm(w - z)))
def norm_sub_rev(l):
    z, w = l.fixes()
    l.have(norm_sq(z - w) == norm_sq(w - z), by=[norm_sq.defn, sub.defn])
    l.auto(
        by=[
            norm_eq_of_mul_self(w - z, norm(z - w)),
            norm_nonneg(z - w),
            norm_mul_self_eq_norm_sq(z - w),
        ]
    )


@Theorem(ForAll([z, w], real.abs(norm(z) - norm(w)) <= norm(z - w)))
def abs_norm_sub_norm_le(l):
    """The reverse triangle inequality."""
    z, w = l.fixes()
    # |z| <= |z - w| + |w| and |w| <= |w - z| + |z|.
    l.have((z - w) + w == z, by=[add.defn, sub.defn])
    l.have((w - z) + z == w, by=[add.defn, sub.defn])
    l.auto(
        by=[
            norm_add_le(z - w, w),
            norm_add_le(w - z, z),
            norm_sub_rev(z, w),
            real.abs.defn(norm(z) - norm(w)),
        ]
    )


@Theorem(norm(Complex.C(0, 0)) == 0)
def norm_zero(l):
    l.auto(by=[norm_eq_of_mul_self(Complex.C(0, 0), 0), norm_sq.defn(Complex.C(0, 0))])


@Theorem(ForAll(t, norm(Complex.C(t, 0)) == real.abs(t)))
def norm_of_real(l):
    t = l.fix()
    l.auto(
        by=[
            norm_eq_of_mul_self(Complex.C(t, 0), real.abs(t)),
            norm_sq.defn(Complex.C(t, 0)),
            real.abs.defn(t),
        ]
    )
