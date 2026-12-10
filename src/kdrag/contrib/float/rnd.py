"""
Rounding as a relation between a real number and a representable one.

Boldo & Melquiond, *Computer Arithmetic and Formal Proofs*, §3.2.1 (Flocq `Round_pred`).
A format `F` is any set of reals; `rnd_dn_pt(F, x, f)` says f is x rounded down in F.
No totality is assumed here: whether a rounding exists depends on the format.
"""

from kdrag import Theorem, define, prove
from kdrag.smt import Abs, And, Const, Exists, ForAll, Or, RealSort, Reals, SetSort

F = Const("F", SetSort(RealSort()))
x, y, f, g, x1, x2, f1, f2, d, u = Reals("x y f g x1 x2 f1 f2 d u")

rnd_dn_pt = define(
    "rnd_dn_pt", [F, x, f], And(F[f], f <= x, ForAll([g], F[g], g <= x, g <= f))
)
rnd_up_pt = define(
    "rnd_up_pt", [F, x, f], And(F[f], x <= f, ForAll([g], F[g], x <= g, f <= g))
)
rnd_n_pt = define(
    "rnd_n_pt", [F, x, f], And(F[f], ForAll([g], F[g], Abs(f - x) <= Abs(g - x)))
)

# Lemmas 3.21–3.23: rounding down is monotone, hence a partial function, and fixes F.
rnd_dn_pt_monotone = prove(
    ForAll(
        [F, x1, x2, f1, f2],
        rnd_dn_pt(F, x1, f1),
        rnd_dn_pt(F, x2, f2),
        x1 <= x2,
        f1 <= f2,
    ),
    by=[rnd_dn_pt.defn],
)
rnd_dn_pt_unique = prove(
    ForAll([F, x, f1, f2], rnd_dn_pt(F, x, f1), rnd_dn_pt(F, x, f2), f1 == f2),
    by=[rnd_dn_pt_monotone],
)
rnd_dn_pt_refl = prove(ForAll([F, x], F[x], rnd_dn_pt(F, x, x)), by=[rnd_dn_pt.defn])
rnd_dn_pt_idempotent = prove(
    ForAll([F, x, f], rnd_dn_pt(F, x, f), F[x], f == x), by=[rnd_dn_pt.defn]
)

rnd_up_pt_monotone = prove(
    ForAll(
        [F, x1, x2, f1, f2],
        rnd_up_pt(F, x1, f1),
        rnd_up_pt(F, x2, f2),
        x1 <= x2,
        f1 <= f2,
    ),
    by=[rnd_up_pt.defn],
)
rnd_up_pt_unique = prove(
    ForAll([F, x, f1, f2], rnd_up_pt(F, x, f1), rnd_up_pt(F, x, f2), f1 == f2),
    by=[rnd_up_pt_monotone],
)
rnd_up_pt_refl = prove(ForAll([F, x], F[x], rnd_up_pt(F, x, x)), by=[rnd_up_pt.defn])
rnd_up_pt_idempotent = prove(
    ForAll([F, x, f], rnd_up_pt(F, x, f), F[x], f == x), by=[rnd_up_pt.defn]
)

# Lemma 3.24: nothing in F lies strictly between the two directed roundings.
only_dn_or_up = prove(
    ForAll(
        [F, x, d, u, f],
        rnd_dn_pt(F, x, d),
        rnd_up_pt(F, x, u),
        F[f],
        d <= f,
        f <= u,
        Or(f == d, f == u),
    ),
    by=[rnd_dn_pt.defn, rnd_up_pt.defn],
)

# A nearest point is one of the two directed roundings (Flocq `Rnd_N_pt_DN_or_UP`) ...
rnd_n_pt_dn_or_up = prove(
    ForAll([F, x, f], rnd_n_pt(F, x, f), Or(rnd_dn_pt(F, x, f), rnd_up_pt(F, x, f))),
    by=[rnd_n_pt.defn, rnd_dn_pt.defn, rnd_up_pt.defn],
)

# ... and whichever directed rounding is closer is a nearest point (`Rnd_N_pt_DN`, `Rnd_N_pt_UP`).
rnd_n_pt_of_dn = prove(
    ForAll(
        [F, x, d, u],
        rnd_dn_pt(F, x, d),
        rnd_up_pt(F, x, u),
        x - d <= u - x,
        rnd_n_pt(F, x, d),
    ),
    by=[rnd_n_pt.defn, rnd_dn_pt.defn, rnd_up_pt.defn],
)
rnd_n_pt_of_up = prove(
    ForAll(
        [F, x, d, u],
        rnd_dn_pt(F, x, d),
        rnd_up_pt(F, x, u),
        u - x <= x - d,
        rnd_n_pt(F, x, u),
    ),
    by=[rnd_n_pt.defn, rnd_dn_pt.defn, rnd_up_pt.defn],
)

# Lemmas 3.26–3.27: nearest rounding is monotone on strict inequalities and fixes F.
rnd_n_pt_monotone = prove(
    ForAll(
        [F, x1, x2, f1, f2], rnd_n_pt(F, x1, f1), rnd_n_pt(F, x2, f2), x1 < x2, f1 <= f2
    ),
    by=[rnd_n_pt.defn],
)
rnd_n_pt_refl = prove(ForAll([F, x], F[x], rnd_n_pt(F, x, x)), by=[rnd_n_pt.defn])
rnd_n_pt_idempotent = prove(
    ForAll([F, x, f], rnd_n_pt(F, x, f), F[x], f == x), by=[rnd_n_pt.defn]
)


def _symmetric(F):
    return ForAll([y], F[y], F[-y])


# Negation swaps rounding down and up, and preserves nearest points, in a symmetric format.
rnd_up_pt_of_neg = prove(
    ForAll([F, x, f], _symmetric(F), rnd_dn_pt(F, -x, f), rnd_up_pt(F, x, -f)),
    by=[rnd_dn_pt.defn, rnd_up_pt.defn],
)
rnd_n_pt_neg = prove(
    ForAll([F, x, f], _symmetric(F), rnd_n_pt(F, x, f), rnd_n_pt(F, -x, -f)),
    by=[rnd_n_pt.defn],
)

# A point of the format on one side of x bounds a nearest point on that side.
rnd_n_pt_ge_of_mem = prove(
    ForAll([F, x, f, g], F[g], g <= x, rnd_n_pt(F, x, f), g <= f),
    by=[rnd_n_pt.defn],
)
rnd_n_pt_le_of_mem = prove(
    ForAll([F, x, f, g], F[g], x <= g, rnd_n_pt(F, x, f), f <= g),
    by=[rnd_n_pt.defn],
)


@Theorem(
    ForAll(
        [F, x, d, u],
        rnd_dn_pt(F, x, d),
        rnd_up_pt(F, x, u),
        Exists([f], rnd_n_pt(F, x, f)),
    )
)
def exists_rnd_n_pt_of_dn_up(l):
    """If x can be rounded down and up, it can be rounded to nearest: take the closer one."""
    F_, x, d, u = l.fixes()
    l.intros()
    l.cases(x - d <= u - x, u - x <= x - d)
    with l.case(x - d <= u - x):
        l.exists(d)
        l.auto(by=[rnd_n_pt_of_dn(F_, x, d, u)])
    with l.case(u - x <= x - d):
        l.exists(u)
        l.auto(by=[rnd_n_pt_of_up(F_, x, d, u)])
