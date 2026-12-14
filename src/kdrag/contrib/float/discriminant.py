"""
Kahan's accurate discriminant b^2 - a c (Boldo & Melquiond §6.7), in FLX(p): no underflow or overflow.

    P = RN(b * b); Q = RN(a * c)
    if P + Q <= 3 |P - Q|:  d = RN(P - Q)                                  (naive branch)
    else:                   d = RN(RN(P - Q) + RN(fma(b, b, -P) - fma(a, c, -Q)))   (accurate branch)

This is the FMA variant; the book's version computes the product errors with Dekker's algorithm.
As in the book's §6.7.1, the branch condition is taken on the computed reals P and Q, not on its
floating-point evaluation. Proved here, with u = 2^-p:
- Lemma 6.14: in the accurate branch, P - Q is exact;
- naive branch: |d - (b^2 - ac)| <= 5u |P - Q|;
- accurate branch: |d - (b^2 - ac)| <= u |b^2 - ac| + 2u^2 (b^2 + |ac|), where the naive formula has
  an error of order u (b^2 + |ac|).
Not yet: the book's 2-ulp bound (needs ulp and the cases next to a power of two) and the cases where
the floating-point test disagrees with the real one (§6.7.2).
"""

from kdrag import Theorem, prove
from kdrag.smt import Abs, And, ForAll, Ints, RealVal, Reals
from kdrag.contrib.float.bpow import bpow, bpow_le, bpow_neg, bpow_pos, bpow_val
from kdrag.contrib.float.eft import mult_error, sterbenz_flx
from kdrag.contrib.float.flt import FLX_format, flt_mem, flx_of_flt, rnd_n_pt_flx_error
from kdrag.contrib.float.rnd import rnd_n_pt, rnd_n_pt_ge_of_mem, rnd_n_pt_idempotent

(p,) = Ints("p")
a, b, c, P, Q, dp, dq, d1, d2, d = Reals("a b c P Q dp dq d1 d2 d")


@Theorem(ForAll([p], p >= 2, And(RealVal(0) < bpow(-p), bpow(-p) <= RealVal("1/4"))))
def _u_le(l):
    """u = 2^-p <= 1/4 once p >= 2."""
    p = l.fix()
    l.intro()
    l.auto(by=[bpow_le(2, p), bpow_val(2), bpow_neg(p), bpow_pos(-p)])


u_, D_, x0, r1, r2, r3, s1, s2, e2, aB = Reals("u D x0 r1 r2 r3 s1 s2 e2 aB")

# The final arithmetic of each branch, over plain reals, so the main proofs only instantiate it.
_naive_arith = prove(
    ForAll(
        [u_, D_, x0, r1, r2, r3, s1, s2],
        RealVal(0) < u_,
        x0 <= r1 + r2 + r3,
        r1 <= u_ * D_,
        r2 <= u_ * s1,
        r3 <= u_ * s2,
        s1 + s2 <= 4 * D_,
        x0 <= 5 * u_ * D_,
    )
)
_accurate_arith = prove(
    ForAll(
        [u_, D_, x0, e2, aB, s1],
        RealVal(0) < u_,
        u_ <= RealVal("1/4"),
        RealVal(0) <= e2,
        x0 <= u_ * D_ + (1 + u_) * e2,
        e2 <= u_ * aB,
        aB <= u_ * s1,
        x0 <= u_ * D_ + 2 * u_ * u_ * s1,
    )
)


@Theorem(
    ForAll(
        [p, b, c, a, P, Q],
        p >= 1,
        rnd_n_pt(FLX_format(p), b * b, P),
        rnd_n_pt(FLX_format(p), a * c, Q),
        P + Q > 3 * Abs(P - Q),
        FLX_format(p)[P - Q],
    )
)
def discr_sub_exact(l):
    """Lemma 6.14: when P + Q > 3|P - Q|, P and Q are within a factor 2, so P - Q is exact."""
    p, b, c, a, P, Q = l.fixes()
    l.intros()
    F = FLX_format(p)
    # P >= 0 because 0 is in the format and b^2 >= 0; then Q/2 <= P <= 2Q
    l.have(
        F[RealVal(0)],
        by=[flt_mem(p, 0, 0, 0), bpow_pos(p), flx_of_flt(p, 0, RealVal(0))],
    )
    l.have(RealVal(0) <= P, by=[rnd_n_pt_ge_of_mem(F, b * b, P, RealVal(0))])
    l.have(And(F[P], F[Q]), by=[rnd_n_pt.defn(F, b * b, P), rnd_n_pt.defn(F, a * c, Q)])
    l.auto(by=[sterbenz_flx(p, P, Q)])


@Theorem(
    ForAll(
        [p, b, c, a, P, Q, d],
        p >= 2,
        rnd_n_pt(FLX_format(p), b * b, P),
        rnd_n_pt(FLX_format(p), a * c, Q),
        P + Q <= 3 * Abs(P - Q),
        rnd_n_pt(FLX_format(p), P - Q, d),
        Abs(d - (b * b - a * c)) <= 5 * bpow(-p) * Abs(P - Q),
    )
)
def discr_naive(l):
    """Naive branch: without cancellation, the error is at most 5u times the computed difference."""
    p, b, c, a, P, Q, d = l.fixes()
    l.intros()
    F = FLX_format(p)
    u = bpow(-p)
    l.have(And(RealVal(0) < u, u <= RealVal("1/4")), by=[_u_le(p)])
    l.have(Abs(P - b * b) <= u * (b * b), by=[rnd_n_pt_flx_error(p, b * b, P)])
    l.have(Abs(Q - a * c) <= u * Abs(a * c), by=[rnd_n_pt_flx_error(p, a * c, Q)])
    l.have(Abs(d - (P - Q)) <= u * Abs(P - Q), by=[rnd_n_pt_flx_error(p, P - Q, d)])
    # |P| + |Q| <= 3|P - Q| (P >= 0), so b^2 + |ac| <= 4|P - Q| since u <= 1/4
    l.have(
        F[RealVal(0)],
        by=[flt_mem(p, 0, 0, 0), bpow_pos(p), flx_of_flt(p, 0, RealVal(0))],
    )
    l.have(RealVal(0) <= P, by=[rnd_n_pt_ge_of_mem(F, b * b, P, RealVal(0))])
    S, D = b * b + Abs(a * c), Abs(P - Q)
    l.have(P + Abs(Q) <= 3 * D, by=[])
    l.have((1 - u) * S <= P + Abs(Q), by=[])
    l.have(S <= 4 * D, by=[])
    # |d - Δ| <= |d - (P - Q)| + |P - b^2| + |Q - ac| <= u D + u S <= 5u D
    l.have(
        Abs(d - (b * b - a * c)) <= Abs(d - (P - Q)) + Abs(P - b * b) + Abs(Q - a * c),
        by=[],
    )
    l.auto(
        by=[
            _naive_arith(
                u,
                D,
                Abs(d - (b * b - a * c)),
                Abs(d - (P - Q)),
                Abs(P - b * b),
                Abs(Q - a * c),
                b * b,
                Abs(a * c),
            )
        ]
    )


@Theorem(
    ForAll(
        [p, b, c, a, P, Q, dp, dq, d1, d2, d],
        p >= 2,
        FLX_format(p)[a],
        FLX_format(p)[b],
        FLX_format(p)[c],
        rnd_n_pt(FLX_format(p), b * b, P),
        rnd_n_pt(FLX_format(p), a * c, Q),
        P + Q > 3 * Abs(P - Q),
        rnd_n_pt(FLX_format(p), b * b - P, dp),
        rnd_n_pt(FLX_format(p), a * c - Q, dq),
        rnd_n_pt(FLX_format(p), P - Q, d1),
        rnd_n_pt(FLX_format(p), dp - dq, d2),
        rnd_n_pt(FLX_format(p), d1 + d2, d),
        Abs(d - (b * b - a * c))
        <= bpow(-p) * Abs(b * b - a * c)
        + 2 * bpow(-p) * bpow(-p) * (b * b + Abs(a * c)),
    )
)
def discr_accurate(l):
    """Accurate branch (FMA): the error is u|b^2 - ac| plus a second-order term."""
    p, b, c, a, P, Q, dp, dq, d1, d2, d = l.fixes()
    l.intros()
    F = FLX_format(p)
    u = bpow(-p)
    l.have(And(RealVal(0) < u, u <= RealVal("1/4")), by=[_u_le(p)])
    # the product errors and P - Q are exact
    l.have(
        dp == b * b - P,
        by=[mult_error(p, b, b, P), rnd_n_pt_idempotent(F, b * b - P, dp)],
    )
    l.have(
        dq == a * c - Q,
        by=[mult_error(p, a, c, Q), rnd_n_pt_idempotent(F, a * c - Q, dq)],
    )
    l.have(
        d1 == P - Q,
        by=[discr_sub_exact(p, b, c, a, P, Q), rnd_n_pt_idempotent(F, P - Q, d1)],
    )
    # B = dp - dq is small, and only d2 = RN(B) and the final addition round
    B, D = dp - dq, b * b - a * c
    l.have(Abs(P - b * b) <= u * (b * b), by=[rnd_n_pt_flx_error(p, b * b, P)])
    l.have(Abs(Q - a * c) <= u * Abs(a * c), by=[rnd_n_pt_flx_error(p, a * c, Q)])
    l.have(Abs(B) <= u * (b * b + Abs(a * c)), by=[])
    l.have(Abs(d2 - B) <= u * Abs(B), by=[rnd_n_pt_flx_error(p, B, d2)])
    l.have(
        Abs(d - (d1 + d2)) <= u * Abs(d1 + d2), by=[rnd_n_pt_flx_error(p, d1 + d2, d)]
    )
    # d1 + B = b^2 - ac, so |d - D| <= u |D| + (1 + u) |d2 - B| <= u |D| + 2u^2 (b^2 + |ac|)
    l.have(d1 + B == D, by=[])
    l.have(u * Abs(d1 + d2) <= u * Abs(D) + u * Abs(d2 - B), by=[])
    l.have(Abs(d - D) <= Abs(d - (d1 + d2)) + Abs(d2 - B), by=[])
    l.have(Abs(d - D) <= u * Abs(D) + (1 + u) * Abs(d2 - B), by=[])
    l.auto(
        by=[
            _accurate_arith(
                u, Abs(D), Abs(d - D), Abs(d2 - B), Abs(B), b * b + Abs(a * c)
            )
        ]
    )
