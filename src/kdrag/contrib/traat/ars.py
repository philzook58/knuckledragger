"""Abstract reduction systems (TRAAT §2.1).

A reduction on a sort ``T`` is a relation ``R : Array(T, T, Bool)``. Everything
is built by ``ars(T)``, cached per sort, because TRAAT Ch. 2 is used at several
sorts (terms, ℕ, lexicographic products, multisets) and kdrag cannot
instantiate a theorem about an uninterpreted sort at another sort.

Closures follow Definition 2.1.1: ``rpow(R, n, x, y)`` is the ``n``-fold
composition ``x →ⁿ y``, extended at the end (``→ⁿ⁺¹ = →ⁿ ∘ →``), and
``star(R)`` is the union of the ``rpow``s.

>>> A = ars(smt.DeclareSort("T"))
>>> A.church_rosser_iff_confluent
|= ForAll(R, church_rosser(R) == confluent(R))
"""

import functools
from typing import NamedTuple

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag.smt import And, Exists, ForAll, Implies, Lambda, Or


class ARS(NamedTuple):
    Rel: smt.ArraySortRef
    rpow: smt.FuncDeclRef
    star: smt.FuncDeclRef
    plus: smt.FuncDeclRef
    sym: smt.FuncDeclRef
    conv: smt.FuncDeclRef
    joinable: smt.FuncDeclRef
    church_rosser: smt.FuncDeclRef
    confluent: smt.FuncDeclRef
    semi_confluent: smt.FuncDeclRef
    star_refl: kd.Proof
    star_snoc: kd.Proof
    star_of_rel: kd.Proof
    plus_of_rel: kd.Proof
    plus_snoc: kd.Proof
    rpow_add: kd.Proof
    star_trans: kd.Proof
    star_cons: kd.Proof
    conv_of_star: kd.Proof
    conv_symm: kd.Proof
    confluent_of_church_rosser: kd.Proof
    semi_confluent_of_confluent: kd.Proof
    church_rosser_of_semi_confluent: kd.Proof
    church_rosser_iff_confluent: kd.Proof
    confluent_iff_semi_confluent: kd.Proof
    rpow_succ_left: kd.Proof
    star_cases_left: kd.Proof
    strict_order: smt.FuncDeclRef
    normal: smt.FuncDeclRef
    is_nf: smt.FuncDeclRef
    normalizing: smt.FuncDeclRef
    nf: smt.FuncDeclRef
    nf_spec: kd.Proof
    eq_of_star_normal: kd.Proof
    star_of_conv_normal: kd.Proof
    eq_of_conv_normal: kd.Proof
    nf_unique: kd.Proof
    exists_unique_nf: kd.Proof
    conv_iff_nf_eq: kd.Proof


@functools.cache
def ars(T: smt.SortRef) -> ARS:
    """Definitions and Theorem 2.1.5 for reductions on ``T``."""
    Rel = smt.ArraySort(T, T, smt.BoolSort())
    R = smt.Const("R", Rel)
    x, y, z, w, y1, y2 = smt.Consts("x y z w y1 y2", T)
    n, m = smt.Ints("n m")

    rpow = smt.Function("rpow", Rel, smt.IntSort(), T, T, smt.BoolSort())
    rpow = kd.define(
        "rpow",
        [R, n, x, y],
        smt.If(n <= 0, x == y, Exists([z], And(rpow(R, n - 1, x, z), R[z, y]))),
    )
    star = kd.define(
        "star", [R], Lambda([x, y], Exists([n], And(n >= 0, rpow(R, n, x, y))))
    )
    plus = kd.define(
        "plus", [R], Lambda([x, y], Exists([z], And(R[x, z], star(R)[z, y])))
    )
    sym = kd.define("sym", [R], Lambda([x, y], Or(R[x, y], R[y, x])))
    conv = kd.define("conv", [R], star(sym(R)))
    joinable = kd.define(
        "joinable", [R, x, y], Exists([z], And(star(R)[x, z], star(R)[y, z]))
    )
    church_rosser = kd.define(
        "church_rosser", [R], ForAll([x, y], Implies(conv(R)[x, y], joinable(R, x, y)))
    )
    confluent = kd.define(
        "confluent",
        [R],
        ForAll(
            [x, y1, y2],
            Implies(And(star(R)[x, y1], star(R)[x, y2]), joinable(R, y1, y2)),
        ),
    )
    semi_confluent = kd.define(
        "semi_confluent",
        [R],
        ForAll(
            [x, y1, y2], Implies(And(R[x, y1], star(R)[x, y2]), joinable(R, y1, y2))
        ),
    )

    # Inside proofs, fixed variables are Q (a relation), a b c d e (points)
    # and i j (lengths), so they never shadow the binders R x y z w n m.

    @kd.Theorem(ForAll([R, x], star(R)[x, x]))
    def star_refl(l):
        Q, a = l.fixes()
        l.unfold(star)
        l.exists(smt.IntVal(0))
        l.auto(by=[rpow.defn])

    @kd.Theorem(ForAll([R, x, y, z], star(R)[x, y], R[y, z], star(R)[x, z]))
    def star_snoc(l):
        Q, a, b, c = l.fixes()
        l.intros()
        l.unfold(star, at=0)
        l.unfold(star)
        i, _ = l.obtain(0)
        # one more step at the end
        l.exists(i + 1)
        l.auto(by=[rpow.defn(Q, i + 1, a, c)])

    @kd.Theorem(ForAll([R, x, y], R[x, y], star(R)[x, y]))
    def star_of_rel(l):
        Q, a, b = l.fixes()
        l.intro()
        l.auto(by=[star_refl(Q, a), star_snoc(Q, a, a, b)])

    @kd.Theorem(ForAll([R, x, y], R[x, y], plus(R)[x, y]))
    def plus_of_rel(l):
        Q, a, b = l.fixes()
        l.intro()
        l.auto(by=[plus.defn(Q), star_refl(Q, b)])

    @kd.Theorem(ForAll([R, x, y, z], plus(R)[x, y], R[y, z], plus(R)[x, z]))
    def plus_snoc(l):
        Q, a, b, c = l.fixes()
        l.intros()
        l.unfold(plus, at=0)
        d, _ = l.obtain(0)
        l.unfold(plus)
        l.exists(d)
        l.auto(by=[star_snoc(Q, d, b, c)])

    # Paths compose: x →ⁿ y →ᵐ z gives x →ⁿ⁺ᵐ z, by induction on m.
    @kd.Theorem(
        ForAll(
            [R, m],
            m >= 0,
            ForAll(
                [n, x, y, z],
                n >= 0,
                rpow(R, n, x, y),
                rpow(R, m, y, z),
                rpow(R, n + m, x, z),
            ),
        )
    )
    def rpow_add(l):
        Q, j = l.fixes()
        l.intro()
        l.induct(j, using=int_.induct_nat)
        l.auto(by=[rpow.defn])
        # step: split the last step off b →ʲ⁺¹ c
        j = l.fix()
        l.intros()
        i, a, b, c = l.fixes()
        l.intros()
        l.have(
            Exists([w], And(rpow(Q, j, b, w), Q[w, c])), by=[rpow.defn(Q, j + 1, b, c)]
        )
        d, _ = l.obtain(-1)
        l.have(rpow(Q, i + j, a, d), by=[])
        l.auto(by=[rpow.defn(Q, i + j + 1, a, c)])
        l.auto()

    @kd.Theorem(ForAll([R, x, y, z], star(R)[x, y], star(R)[y, z], star(R)[x, z]))
    def star_trans(l):
        Q, a, b, c = l.fixes()
        l.intros()
        l.unfold(star, at=0)
        l.unfold(star, at=1)
        l.unfold(star)
        i, _ = l.obtain(0)
        j, _ = l.obtain(1)
        l.exists(i + j)
        l.auto(by=[rpow_add(Q, j)])

    @kd.Theorem(ForAll([R, x, y, z], R[x, y], star(R)[y, z], star(R)[x, z]))
    def star_cons(l):
        Q, a, b, c = l.fixes()
        l.intros()
        l.auto(by=[star_of_rel(Q, a, b), star_trans(Q, a, b, c)])

    @kd.Theorem(ForAll([R, x, y], star(R)[x, y], conv(R)[x, y]))
    def conv_of_star(l):
        Q, a, b = l.fixes()
        l.intro()
        l.unfold(star, at=0)
        i, _ = l.obtain(0)
        # induction on the length of the path
        l.have(ForAll([n], n >= 0, ForAll([y], rpow(Q, n, a, y), conv(Q)[a, y])))
        with l:
            i1 = l.fix()
            l.intro()
            l.induct(i1, using=int_.induct_nat)
            l.auto(by=[rpow.defn, conv.defn, star_refl(sym(Q), a)])
            j = l.fix()
            l.intros()
            c = l.fix()
            l.intro()
            l.have(
                Exists([w], And(rpow(Q, j, a, w), Q[w, c])),
                by=[rpow.defn(Q, j + 1, a, c)],
            )
            d, _ = l.obtain(-1)
            l.auto(by=[conv.defn, sym.defn, star_snoc(sym(Q), a, d, c)])
            l.auto()
        l.auto()

    @kd.Theorem(ForAll([R, x, y], conv(R)[x, y], conv(R)[y, x]))
    def conv_symm(l):
        Q, a, b = l.fixes()
        l.intro()
        S = sym(Q)
        l.unfold(conv, at=0)
        l.unfold(conv)
        l.unfold(star, at=0)
        i, _ = l.obtain(0)
        # induction on the length of the conversion
        l.have(ForAll([n], n >= 0, ForAll([y], rpow(S, n, a, y), star(S)[y, a])))
        with l:
            i1 = l.fix()
            l.intro()
            l.induct(i1, using=int_.induct_nat)
            l.auto(by=[rpow.defn, star_refl(S, a)])
            j = l.fix()
            l.intros()
            c = l.fix()
            l.intro()
            l.have(
                Exists([w], And(rpow(S, j, a, w), S[w, c])),
                by=[rpow.defn(S, j + 1, a, c)],
            )
            d, _ = l.obtain(-1)
            l.auto(by=[sym.defn, star_cons(S, c, d, a)])
            l.auto()
        l.auto()

    # Theorem 2.1.5: Church-Rosser, confluent and semi-confluent coincide.
    @kd.Theorem(ForAll([R], church_rosser(R), confluent(R)))
    def confluent_of_church_rosser(l):
        Q = l.fix()
        l.intro()
        l.unfold(confluent)
        a, b1, b2 = l.fixes()
        l.intro()
        # b1 ↞ a ↠ b2 is a conversion b1 ↔* b2
        l.have(conv(Q)[b1, a], by=[conv_of_star(Q, a, b1), conv_symm(Q, a, b1)])
        l.have(conv(Q)[a, b2], by=[conv_of_star(Q, a, b2)])
        l.have(conv(Q)[b1, b2], by=[conv.defn, star_trans(sym(Q), b1, a, b2)])
        l.auto(by=[church_rosser.defn(Q)])

    @kd.Theorem(ForAll([R], confluent(R), semi_confluent(R)))
    def semi_confluent_of_confluent(l):
        Q = l.fix()
        l.intro()
        l.unfold(semi_confluent)
        a, b1, b2 = l.fixes()
        l.intro()
        l.auto(by=[star_of_rel(Q, a, b1), confluent.defn(Q)])

    @kd.Theorem(ForAll([R], semi_confluent(R), church_rosser(R)))
    def church_rosser_of_semi_confluent(l):
        Q = l.fix()
        l.intro()
        S = sym(Q)
        l.unfold(church_rosser)
        a, b = l.fixes()
        l.intro()
        l.unfold(conv, at=-1)
        l.unfold(star, at=-1)
        i, _ = l.obtain(-1)
        # induction on the length of a ↔ⁿ y
        l.have(ForAll([n], n >= 0, ForAll([y], rpow(S, n, a, y), joinable(Q, a, y))))
        with l:
            i1 = l.fix()
            l.intro()
            l.induct(i1, using=int_.induct_nat)
            l.auto(by=[rpow.defn, joinable.defn, star_refl(Q, a)])
            j = l.fix()
            l.intros()
            c = l.fix()
            l.intro()
            l.have(
                Exists([w], And(rpow(S, j, a, w), S[w, c])),
                by=[rpow.defn(S, j + 1, a, c)],
            )
            d, _ = l.obtain(-1)
            # a ↠ e ↞ d by the induction hypothesis
            l.have(joinable(Q, a, d), by=[])
            l.unfold(joinable, at=-1)
            e, _ = l.obtain(-1)
            l.unfold(joinable)
            l.have(Or(Q[c, d], Q[d, c]), by=[sym.defn])
            l.cases(Q[c, d])
            # c → d ↠ e
            l.exists(e)
            l.auto(by=[star_cons(Q, c, d, e)])
            # d → c and d ↠ e: semi-confluence joins c and e at some f
            l.have(joinable(Q, c, e), by=[semi_confluent.defn(Q)])
            l.unfold(joinable, at=-1)
            f, _ = l.obtain(-1)
            l.exists(f)
            l.auto(by=[star_trans(Q, a, e, f)])
            l.auto()
        l.auto()

    @kd.Theorem(ForAll([R], church_rosser(R) == confluent(R)))
    def church_rosser_iff_confluent(l):
        Q = l.fix()
        l.auto(
            by=[
                confluent_of_church_rosser(Q),
                semi_confluent_of_confluent(Q),
                church_rosser_of_semi_confluent(Q),
            ]
        )

    @kd.Theorem(ForAll([R], confluent(R) == semi_confluent(R)))
    def confluent_iff_semi_confluent(l):
        Q = l.fix()
        l.auto(
            by=[
                confluent_of_church_rosser(Q),
                semi_confluent_of_confluent(Q),
                church_rosser_of_semi_confluent(Q),
            ]
        )

    # Paths can also be split at the front.
    @kd.Theorem(
        ForAll(
            [R, n],
            n >= 0,
            ForAll(
                [x, y],
                rpow(R, n + 1, x, y),
                Exists([z], And(R[x, z], rpow(R, n, z, y))),
            ),
        )
    )
    def rpow_succ_left(l):
        Q, j = l.fixes()
        l.intro()
        l.induct(j, using=int_.induct_nat)
        l.auto(by=[rpow.defn])
        # step: split the last step off a →ʲ⁺² c, then use the hypothesis on a →ʲ⁺¹ d
        j = l.fix()
        l.intros()
        a, c = l.fixes()
        l.intro()
        l.have(
            Exists([w], And(rpow(Q, j + 1, a, w), Q[w, c])),
            by=[rpow.defn(Q, j + 2, a, c)],
        )
        d, _ = l.obtain(-1)
        l.have(Exists([z], And(Q[a, z], rpow(Q, j, z, d))), by=[])
        e, _ = l.obtain(-1)
        l.exists(e)
        l.auto(by=[rpow.defn(Q, j + 1, e, c)])
        l.auto()

    @kd.Theorem(
        ForAll(
            [R, x, y],
            star(R)[x, y],
            Or(x == y, Exists([z], And(R[x, z], star(R)[z, y]))),
        )
    )
    def star_cases_left(l):
        Q, a, b = l.fixes()
        l.intro()
        l.unfold(star, at=0)
        i, _ = l.obtain(0)
        l.cases(i == 0)
        l.auto(by=[rpow.defn(Q, i, a, b)])
        l.have(
            Exists([z], And(Q[a, z], rpow(Q, i - 1, z, b))),
            by=[rpow_succ_left(Q, i - 1)],
        )
        c, _ = l.obtain(-1)
        l.unfold(star)
        l.auto()

    # Normal forms (terminology after Definition 2.1.1)
    strict_order = kd.define(
        "strict_order",
        [R],
        And(
            ForAll([x], smt.Not(R[x, x])),
            ForAll([x, y, z], Implies(And(R[x, y], R[y, z]), R[x, z])),
        ),
    )
    normal = kd.define("normal", [R, x], smt.Not(Exists([y], R[x, y])))
    is_nf = kd.define("is_nf", [R, x, y], And(star(R)[x, y], normal(R, y)))
    """``y`` is a normal form of ``x``."""
    normalizing = kd.define(
        "normalizing", [R], ForAll([x], Exists([y], is_nf(R, x, y)))
    )
    (nf,), nf_spec = kd.tactics.choose_fun([R, x], Exists([y], is_nf(R, x, y)))
    """``nf(R, x)`` is a normal form of ``x`` whenever ``x`` has one (``x↓``)."""

    @kd.Theorem(ForAll([R, x, y], normal(R, x), star(R)[x, y], x == y))
    def eq_of_star_normal(l):
        Q, a, b = l.fixes()
        l.intros()
        l.auto(by=[star_cases_left(Q, a, b), normal.defn(Q, a)])

    # Corollary 2.1.6
    @kd.Theorem(
        ForAll([R, x, y], confluent(R), conv(R)[x, y], normal(R, y), star(R)[x, y])
    )
    def star_of_conv_normal(l):
        Q, a, b = l.fixes()
        l.intros()
        l.have(
            joinable(Q, a, b),
            by=[church_rosser_iff_confluent(Q), church_rosser.defn(Q)],
        )
        l.unfold(joinable, at=-1)
        c, _ = l.obtain(-1)
        # a ↠ c ↞ b and b is normal, so c = b
        l.have(b == c, by=[eq_of_star_normal(Q, b, c)])
        l.auto()

    @kd.Theorem(
        ForAll(
            [R, x, y],
            confluent(R),
            conv(R)[x, y],
            normal(R, x),
            normal(R, y),
            x == y,
        )
    )
    def eq_of_conv_normal(l):
        Q, a, b = l.fixes()
        l.intros()
        l.auto(by=[star_of_conv_normal(Q, a, b), eq_of_star_normal(Q, a, b)])

    # Fact 2.1.7
    @kd.Theorem(
        ForAll([R, x, y, z], confluent(R), is_nf(R, x, y), is_nf(R, x, z), y == z)
    )
    def nf_unique(l):
        Q, a, b, c = l.fixes()
        l.intros()
        l.unfold(is_nf, at=1)
        l.unfold(is_nf, at=2)
        # b ↞ a ↠ c is a conversion between normal forms
        l.have(conv(Q)[b, a], by=[conv_of_star(Q, a, b), conv_symm(Q, a, b)])
        l.have(conv(Q)[a, c], by=[conv_of_star(Q, a, c)])
        l.have(conv(Q)[b, c], by=[conv.defn, star_trans(sym(Q), b, a, c)])
        l.auto(by=[eq_of_conv_normal(Q, b, c)])

    # Lemma 2.1.8
    @kd.Theorem(
        ForAll(
            [R, x],
            normalizing(R),
            confluent(R),
            Exists([y], And(is_nf(R, x, y), ForAll([z], is_nf(R, x, z), z == y))),
        )
    )
    def exists_unique_nf(l):
        Q, a = l.fixes()
        l.intros()
        l.exists(nf(Q, a))
        l.have(is_nf(Q, a, nf(Q, a)), by=[normalizing.defn(Q), nf_spec(Q, a)])
        l.split()
        l.auto()
        c = l.fix()
        l.intro()
        l.auto(by=[nf_unique(Q, a, c, nf(Q, a))])

    # Theorem 2.1.9
    @kd.Theorem(
        ForAll(
            [R, x, y],
            confluent(R),
            normalizing(R),
            conv(R)[x, y] == (nf(R, x) == nf(R, y)),
        )
    )
    def conv_iff_nf_eq(l):
        Q, a, b = l.fixes()
        l.intros()
        l.have(is_nf(Q, a, nf(Q, a)), by=[normalizing.defn(Q), nf_spec(Q, a)])
        l.have(is_nf(Q, b, nf(Q, b)), by=[normalizing.defn(Q), nf_spec(Q, b)])
        l.unfold(is_nf, at=-1)
        l.unfold(is_nf, at=-2)
        # a ↔* a↓ and b ↔* b↓
        l.have(conv(Q)[a, nf(Q, a)], by=[conv_of_star(Q, a, nf(Q, a))])
        l.have(
            conv(Q)[nf(Q, b), b],
            by=[conv_of_star(Q, b, nf(Q, b)), conv_symm(Q, b, nf(Q, b))],
        )
        l.split()
        # ⇒: a↓ ↔* a ↔* b ↔* b↓ between normal forms
        l.intro()
        l.have(conv(Q)[nf(Q, a), a], by=[conv_symm(Q, a, nf(Q, a))])
        l.have(conv(Q)[nf(Q, a), b], by=[conv.defn, star_trans(sym(Q), nf(Q, a), a, b)])
        l.have(
            conv(Q)[nf(Q, a), nf(Q, b)],
            by=[
                conv.defn,
                conv_symm(Q, nf(Q, b), b),
                star_trans(sym(Q), nf(Q, a), b, nf(Q, b)),
            ],
        )
        l.auto(by=[eq_of_conv_normal(Q, nf(Q, a), nf(Q, b))])
        # ⇐: a ↔* a↓ = b↓ ↔* b
        l.intro()
        l.auto(by=[conv.defn, star_trans(sym(Q), a, nf(Q, a), b)])

    return ARS(
        Rel,
        rpow,
        star,
        plus,
        sym,
        conv,
        joinable,
        church_rosser,
        confluent,
        semi_confluent,
        star_refl,
        star_snoc,
        star_of_rel,
        plus_of_rel,
        plus_snoc,
        rpow_add,
        star_trans,
        star_cons,
        conv_of_star,
        conv_symm,
        confluent_of_church_rosser,
        semi_confluent_of_confluent,
        church_rosser_of_semi_confluent,
        church_rosser_iff_confluent,
        confluent_iff_semi_confluent,
        rpow_succ_left,
        star_cases_left,
        strict_order,
        normal,
        is_nf,
        normalizing,
        nf,
        nf_spec,
        eq_of_star_normal,
        star_of_conv_normal,
        eq_of_conv_normal,
        nf_unique,
        exists_unique_nf,
        conv_iff_nf_eq,
    )
