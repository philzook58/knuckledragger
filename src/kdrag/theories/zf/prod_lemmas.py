from kdrag import QExists, Theorem
from kdrag.smt import And, Const, Consts, Eq, ForAll, Implies
import kdrag.theories.zf.zf as zf

Set = zf.ZFSet
A, B, p = Consts("A B p", Set)
R = Const("R", Set)
X = Const("X", Set)
Y = Const("Y", Set)
x, y = Consts("x y", Set)


@Theorem(
    ForAll(
        [A, B, p],
        Eq(
            zf.elem(p, zf.prod(A, B)),
            QExists(
                [x, y],
                And(zf.elem(x, A), zf.elem(y, B)),
                p == zf.pair(x, y),
            ),
        ),
    )
)
def elem_prod_strong(l):
    A, B, p = l.fixes()
    l.split()

    # -> direction: use elem_prod and pick fst/snd as witnesses.
    l.intro()
    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.exists(zf.fst(p), zf.snd(p))
    l.split()
    l.auto()
    l.auto()

    # <- direction: use the witnesses to rebuild the fst/snd form.
    l.intro()
    (x1, y1), _ = l.obtain(0)
    l.split(at=0)
    l.rw(zf.elem_prod)
    l.split()
    l.have(p == zf.pair(x1, y1))
    l.auto()
    l.rw(-1)
    l.rw(zf.fst_pair)
    l.auto()
    l.rw(-1)
    l.rw(zf.snd_pair)
    l.auto()
    l.rw(-1)
    l.rw(zf.fst_pair)
    l.rw(zf.snd_pair)
    l.auto()


@Theorem(
    ForAll(
        [A, B, p],
        Eq(
            zf.elem(p, zf.prod(A, B)),
            And(
                zf.elem(zf.fst(p), A),
                And(zf.elem(zf.snd(p), B), p == zf.pair(zf.fst(p), zf.snd(p))),
            ),
        ),
    )
)
def elem_prod_fst_snd_eq(l):
    A, B, p = l.fixes()
    l.rw(zf.elem_prod)
    l.auto()


@Theorem(
    ForAll(
        [R],
        Implies(
            zf.is_rel(R),
            R <= zf.prod(zf.dom(R), zf.ran(R)),
        ),
    )
)
def rel_le_prod(l):
    R = l.fix()
    l.intro()
    l.unfold(zf.le)
    p = l.fix()
    l.intro()

    # Use relation-ness to extract pair witnesses for p.
    l.unfold(zf.is_rel, at=0)
    l.specialize(0, p)
    l.have(zf.is_pair(p), by=[])
    l.unfold(zf.is_pair, at=-1)
    (x1, y1), _ = l.obtain(-1)
    l.have(zf.elem(zf.pair(x1, y1), R))
    l.rw(-1)
    l.auto()

    l.rw(zf.elem_prod)
    l.split()

    # dom(R)
    l.have(p == zf.pair(x1, y1))
    l.auto()
    l.rw(-1)
    l.rw(zf.fst_pair)
    l.unfold(zf.dom)
    l.rw(zf.elem_sep)
    l.split()
    l.exists(y1)
    l.auto()

    # x1 in bigunion(bigunion(R))
    l.rw(zf.bigunion_ax)
    l.exists(zf.sing(x1))
    l.split()
    l.rw(zf.bigunion_ax)
    l.exists(zf.pair(x1, y1))
    l.split()
    l.auto()
    l.rw(zf.elem_pair)
    l.auto()
    l.rw(zf.elem_sing)
    l.auto()

    # ran(R)
    l.have(p == zf.pair(x1, y1))
    l.auto()
    l.rw(-1)
    l.rw(zf.snd_pair)
    l.unfold(zf.ran)
    l.rw(zf.elem_sep)
    l.split()
    l.exists(x1)
    l.auto()

    # y1 in bigunion(bigunion(R))
    l.rw(zf.bigunion_ax)
    l.exists(zf.upair(x1, y1))
    l.split()
    l.rw(zf.bigunion_ax)
    l.exists(zf.pair(x1, y1))
    l.split()
    l.auto()
    l.rw(zf.elem_pair)
    l.auto()
    l.rw(zf.elem_upair)
    l.auto()

    l.have(p == zf.pair(x1, y1))
    l.auto()
    l.rw(-1)
    l.rw(zf.fst_pair)
    l.rw(zf.snd_pair)
    l.auto()


@Theorem(
    ForAll(
        [A, B, X],
        zf.prod(A | B, X) == zf.prod(A, X) | zf.prod(B, X),
    )
)
def prod_union_left(l):
    A, B, X = l.fixes()
    l.rw(zf.ext_ax)
    _p = l.fix()
    l.rw(zf.elem_union)
    l.split()

    # -> : element of prod(A | B, X) is in prod(A, X) or prod(B, X)
    l.intro()
    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.rw(zf.elem_union, at=0)
    l.split(at=0)
    l.right()
    l.rw(zf.elem_prod)
    l.auto()

    l.left()
    l.rw(zf.elem_prod)
    l.auto()

    # <- : element of prod(A, X) or prod(B, X) is in prod(A | B, X)
    l.intro()
    l.split(at=0)

    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.rw(zf.elem_prod)
    l.split()
    l.rw(zf.elem_union)
    l.auto()
    l.auto()
    l.auto()
    # The prod(B, X) branch.
    l.auto(by=[zf.elem_prod, zf.elem_union])


@Theorem(
    ForAll(
        [A, B, X, Y, p],
        Implies(
            zf.elem(p, zf.prod(A & B, X & Y)),
            zf.elem(p, zf.prod(A, X) & zf.prod(B, Y)),
        ),
    )
)
def prod_inter_le(l):
    A, B, X, Y, p = l.fixes()
    l.intro()
    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.rw(zf.elem_inter, at=0)
    l.split(at=0)
    l.rw(zf.elem_inter, at=2)
    l.split(at=2)
    l.rw(zf.elem_inter)
    l.split()
    l.rw(zf.elem_prod)
    l.auto()
    l.rw(zf.elem_prod)
    l.auto()


@Theorem(
    ForAll(
        [A, B, X, Y, p],
        Implies(
            zf.elem(p, zf.prod(A, X) & zf.prod(B, Y)),
            zf.elem(p, zf.prod(A & B, X & Y)),
        ),
    )
)
def prod_inter_ge(l):
    A, B, X, Y, p = l.fixes()
    l.intro()
    l.rw(zf.elem_inter, at=0)
    l.split(at=0)

    l.rw(zf.elem_prod, at=0)
    l.split(at=0)

    l.rw(zf.elem_prod, at=3)
    l.split(at=3)

    l.rw(zf.elem_prod)
    l.split()
    l.rw(zf.elem_inter)
    l.auto()
    l.rw(zf.elem_inter)
    l.auto()
    l.auto()


@Theorem(
    ForAll(
        [A, B, X, Y],
        zf.prod(A & B, X & Y) == zf.prod(A, X) & zf.prod(B, Y),
    )
)
def prod_inter_dist(l):
    A, B, X, Y = l.fixes()
    l.rw(zf.ext_ax)
    _p = l.fix()
    l.split()

    # left -> right
    l.intro()
    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.rw(zf.elem_inter, at=0)
    l.split(at=0)
    l.rw(zf.elem_inter, at=2)
    l.split(at=2)
    l.rw(zf.elem_inter)
    l.split()
    l.rw(zf.elem_prod)
    l.auto()
    l.rw(zf.elem_prod)
    l.auto()

    # right -> left
    l.intro()
    l.rw(zf.elem_inter, at=0)
    l.split(at=0)

    l.rw(zf.elem_prod, at=0)
    l.split(at=0)

    l.rw(zf.elem_prod, at=3)
    l.split(at=3)

    l.rw(zf.elem_prod)
    l.split()
    l.rw(zf.elem_inter)
    l.auto()
    l.rw(zf.elem_inter)
    l.auto()
    l.auto()


@Theorem(
    ForAll(
        [A, B, X],
        zf.prod(X, A | B) == zf.prod(X, A) | zf.prod(X, B),
    )
)
def prod_union_right(l):
    A, B, X = l.fixes()
    l.rw(zf.ext_ax)
    _p = l.fix()
    l.rw(zf.elem_union)
    l.split()

    # -> : element of prod(X, A | B) is in prod(X, A) or prod(X, B)
    l.intro()
    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.rw(zf.elem_union, at=1)
    l.split(at=1)
    l.right()
    l.rw(zf.elem_prod)
    l.auto()

    l.left()
    l.rw(zf.elem_prod)
    l.auto()

    # <- : element of prod(X, A) or prod(X, B) is in prod(X, A | B)
    l.intro()
    l.split(at=0)

    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.rw(zf.elem_prod)
    l.split()
    l.auto()
    l.rw(zf.elem_union)
    l.auto()
    l.auto()

    l.rw(zf.elem_prod, at=0)
    l.split(at=0)
    l.rw(zf.elem_prod)
    l.split()
    l.auto()
    l.rw(zf.elem_union)
    l.auto()
    l.auto()
