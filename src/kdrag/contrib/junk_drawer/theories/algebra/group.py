import kdrag as kd
from kdrag import Theorem, axiom, define_const, prove
import kdrag.smt as smt
from kdrag.smt import (
    Const,
    Consts,
    DeclareSort,
    ForAll,
    Function,
    IntSort,
    IntVal,
    Ints,
)

from kdrag.contrib.junk_drawer.generic import TypeClass


# https://isabelle.in.tum.de/library/HOL/HOL/Groups.html
class Semigroup(TypeClass):
    key: smt.SortRef
    assoc: kd.Proof

    def check(self, T):
        # All of these are kind of redundant
        # assert isinstance(T, smt.SortRef)
        # assert T in kd.notation.mul or hasattr(smt.FreshConst(T), "__mul__")
        # assert self.key in property.assoc
        x, y, z = Consts("x y z", T)
        assert kd.utils.alpha_eq(
            self.assoc.thm, ForAll([x, y, z], x * (y * z) == (x * y) * z)
        )


n, m, k = Ints("n m k")
Semigroup.register(
    IntSort(), assoc=prove(ForAll([n, m, k], n * (m * k) == (n * m) * k))
)


class AbelSemiGroup(TypeClass):
    key: smt.SortRef
    comm: kd.Proof

    def check(self, T):
        self.Semigroup = Semigroup(T)
        x, y, z = Consts("x y z", T)
        assert kd.utils.alpha_eq(self.comm.thm, ForAll([x, y], x * y == y * x))
        self.assoc = self.Semigroup.assoc
        self.left_commute = prove(
            ForAll([x, y, z], x * (y * z) == y * (x * z)),
            by=[self.comm, self.assoc],
        )


AbelSemiGroup.register(IntSort(), comm=prove(ForAll([n, m], n * m == m * n)))


class Monoid(TypeClass):
    e: smt.ExprRef
    id_left: kd.Proof
    id_right: kd.Proof

    def check(self, T):
        self.Semigroup = Semigroup(T)
        self.assoc = self.Semigroup.assoc
        x = Const("x", T)
        assert kd.utils.alpha_eq(self.id_left.thm, ForAll([x], self.e * x == x))
        assert kd.utils.alpha_eq(self.id_right.thm, ForAll([x], x * self.e == x))


Monoid.register(
    IntSort(),
    e=IntVal(1),
    id_left=prove(ForAll([n], 1 * n == n)),
    id_right=prove(ForAll([n], n * 1 == n)),
)


class Group(TypeClass):
    inv: smt.FuncDeclRef
    inv_left: kd.Proof
    inv_right: kd.Proof

    def check(self, T):
        self.Monoid = Monoid(T)
        self.e = self.Monoid.e
        self.assoc = self.Monoid.assoc
        x = Const("x", T)
        assert kd.utils.alpha_eq(
            self.inv_left.thm, ForAll([x], self.inv(x) * x == self.e)
        )
        assert kd.utils.alpha_eq(
            self.inv_right.thm, ForAll([x], x * self.inv(x) == self.e)
        )


# https://en.wikipedia.org/wiki/Group_(mathematics)

G = DeclareSort("G")
mul = Function("mul", G, G, G)
kd.notation.mul.register(G, mul)
e = Const("e", G)
inv = Function("inv", G, G)
x, y, z = Consts("x y z", G)

mul_assoc = axiom(ForAll([x, y, z], x * (y * z) == (x * y) * z))
id_left = axiom(ForAll([x], e * x == x))
inv_left = axiom(ForAll([x], inv(x) * x == e))

Semigroup.register(G, assoc=mul_assoc)

x, y, z = smt.Consts("x y z", G)

# A right identity equals e: e = e * x = x
id_unique1 = ForAll(x, ForAll([y], y * x == y), e == x).fun(
    lambda x, goal: goal.by(id_left(x))
)


@Theorem(ForAll([x], x * inv(x) == e))
def inv_right(l):
    x = l.fix()
    l.symm()
    l.eq(e * (x * inv(x)), by=[id_left])
    l.eq((inv(inv(x)) * inv(x)) * (x * inv(x)), by=[inv_left])
    l.eq(inv(inv(x)) * ((inv(x) * x) * inv(x)), by=[mul_assoc])
    l.eq(inv(inv(x)) * (e * inv(x)), by=[inv_left])
    l.eq(inv(inv(x)) * inv(x), by=[id_left])
    l.eq(e, by=[inv_left])


@Theorem(ForAll([x], x * e == x))
def id_right(l):
    x = l.fix()
    l.symm()
    l.eq(x * (inv(x) * x), by=[inv_left])
    l.eq((x * inv(x)) * x, by=[mul_assoc])
    l.eq(e * x, by=[inv_right])
    l.eq(x, by=[id_left])


Monoid.register(
    G,
    e=e,
    id_left=id_left,
    id_right=id_right,
)

Group.register(
    G,
    inv=inv,
    inv_left=inv_left,
    inv_right=inv_right,
)


@Theorem(ForAll([x], ForAll([y], x * y == y), x == e))
def id_unique2(l):
    x = l.fix()
    l.intro()
    l.eq(x * e)
    l.eq(x, by=[id_right(x)])


@Theorem(ForAll([x, y], y * x == e, y == inv(x)))
def inv_unique1(l):
    x, y = l.fixes()
    l.intro()
    l.symm()
    l.eq(y * e, by=[id_right])
    l.eq(y * (x * inv(x)), by=[inv_right])
    l.eq((y * x) * inv(x), by=[mul_assoc])
    l.eq(e * inv(x), by=[inv_right])
    l.eq(inv(x), by=[id_left])


abelian = define_const("abelian", ForAll([x, y], x * y == y * x))
