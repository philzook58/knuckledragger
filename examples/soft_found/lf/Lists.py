import kdrag as kd
from kdrag import Inductive, Lemma, Struct, define, prove, simp
from kdrag.smt import Const, Consts, ForAll, Function, If
import kdrag.contrib.junk_drawer.theories.nat as nat

NatProd = Struct("NatProd", ("n1", nat.Nat), ("n2", nat.Nat))

q = NatProd(nat.from_int(3), nat.from_int(5))
print(q.sort())

n, m, k = Consts("n m k", nat.Nat)
p = Const("p", NatProd)
fst = define("fst", [p], p.n1)
snd = define("snd", [p], p.n2)

simp(fst(q))
simp(snd(q))

import kdrag.reflect
# kd.reflect.eval_(fst(q))
# kd.reflect.eval_(snd(q))

swap_pair = define("swap_pair", [p], NatProd(p.n2, p.n1))

nat_prod_surj = prove(
    ForAll([n, m], swap_pair(NatProd(n, m)) == NatProd(m, n)), by=swap_pair.defn
)

NatList = Inductive("NatList")
NatList.declare("Nil")
NatList.declare("Cons", ("head", nat.Nat), ("tail", NatList))
NatList = NatList.create()


def natlist(*args):
    if len(args) == 0:
        return NatList.Nil
    else:
        return NatList.Cons(args[0], natlist(*args[1:]))


natlist(nat.from_int(1), nat.from_int(2), nat.from_int(3))

n, count = Consts("n count", nat.Nat)
repeat = Function("repeat", nat.Nat, nat.Nat, NatList)
repeat = define(
    "repeat",
    [n, count],
    If(count.is_Z, NatList.Nil, NatList.Cons(n, repeat(n, count.pred))),
    decreases=count,
)

length = Function("length", NatList, nat.Nat)
l = Const("l", NatList)
length = define("length", [l], If(l.is_Nil, nat.Nat.Z, nat.Nat.S(length(l.tail))))

append = Function("append", NatList, NatList, NatList)
l1, l2 = Consts("l1 l2", NatList)
append = define(
    "append", [l1, l2], If(l1.is_Nil, l2, NatList.Cons(l1.head, append(l1.tail, l2)))
)

kd.notation.add.register(NatList, append)

x = list(nat.from_int(i) for i in range(1, 10))
prove(
    natlist(x[0], x[1], x[2]) + natlist(x[4], x[5])
    == natlist(x[0], x[1], x[2], x[4], x[5]),
    by=append.defn,
)
prove(NatList.Nil + natlist(x[4], x[5]) == natlist(x[4], x[5]), by=append.defn)
prove(
    natlist(x[0], x[1], x[2]) + NatList.Nil == natlist(x[0], x[1], x[2]), by=append.defn
)

head = define("head", [l, n], If(l.is_Nil, n, l.head))
tail = define("tail", [l], If(l.is_Nil, NatList.Nil, l.tail))

l = natlist(x[0], x[1], x[2])
prove(head(l, nat.Nat.Z) == x[0], by=head.defn)
prove(head(NatList.Nil, nat.Nat.Z) == nat.Nat.Z, by=head.defn)
prove(tail(l) == natlist(x[1], x[2]), by=tail.defn)

l = Const("l", NatList)
nil_app = prove(ForAll([l], append(NatList.Nil, l) == l), by=append.defn)


l = Lemma(ForAll([l], nat.safe_pred(length(l)) == length(tail(l))))
_l = l.fix()
l.cases(_l)
print(l)
l.auto(by=[length.defn, tail.defn, nat.safe_pred.defn])
l.auto(by=[length.defn, tail.defn, nat.safe_pred.defn])

from kdrag import Theorem

l1, l2, l3 = Consts("l1 l2 l3", NatList)


@Theorem(ForAll([l1, l2, l3], (l1 + l2) + l3 == l1 + (l2 + l3)))
def append_assoc(l):
    l1, l2, l3 = l.fixes()
    l.induct(l1)
    # l.top_goal()
    # l.auto(by=append.defn)
    l.unfold(append)
    l.auto(by=append.defn(NatList.Nil, l2))
    # l.auto(by=[append.defn(NatList.Nil, l2), append.defn(NatList.Nil, l2 + l3)])
    l.auto(by=[append.defn])


rev = Function("rev", NatList, NatList)
l = Const("l", NatList)
rev = define("rev", [l], If(l.is_Nil, NatList.Nil, rev(l.tail) + natlist(l.head)))


append_Nil = prove(ForAll([l], append(NatList.Nil, l) == l), by=append.defn)
append_Cons = prove(
    ForAll([l1, l2, n], NatList.Cons(n, l1) + l2 == NatList.Cons(n, l1 + l2)),
    by=append.defn,
)

# rev_Nil = kd.prove(rev(NatList.Nil) == NatList.Nil, by=rev.defn) # This doesn't work? What? Ematching failure. I see. No. Do I see?
rev_Nil = prove(rev(NatList.Nil) == NatList.Nil, by=rev.defn(NatList.Nil))
rev_Cons = prove(
    ForAll([l, n], rev(NatList.Cons(n, l)) == rev(l) + natlist(n)), by=rev.defn
)

prove(
    rev(natlist(x[0], x[1], x[2])) == natlist(x[2], x[1], x[0]),
    by=[append_Nil, append_Cons, rev_Cons, rev_Nil],
)

# This should be less painful
l = Lemma(rev(natlist(x[0], x[1], x[2])) == natlist(x[2], x[1], x[0]))
for i in range(4):
    l.unfold()
# l.unfold(rev,rev,rev,rev)
l.simp()

# l.rw(append_Nil)
l.unfold(append)
# l.rw(append_Cons)
# l.simp()
print(l)
# l.auto(by=[append_Nil, append_Cons])
l.auto()
l.qed()

prove(rev(NatList.Nil) == NatList.Nil, by=rev.defn(NatList.Nil))

from kdrag import Theorem

length_Cons = prove(
    ForAll([l1, n], length(NatList.Cons(n, l1)) == nat.Nat.S(length(l1))),
    by=length.defn,
)
length_Nil = prove(length(NatList.Nil) == nat.Nat.Z, by=length.defn(NatList.Nil))


@Theorem(ForAll([l1, l2], length(l1 + l2) == length(l1) + length(l2)))
def app_length(l):
    l1, l2 = l.fixes()
    l.induct(l1)
    l.rw(length.defn(NatList.Nil))
    l.simp()
    # l.auto(by=[length.defn, append.defn, nat.add.defn]) # TODO: unstable
    l.auto(by=[append_Nil, nat.add_Z])
    l.fixes()
    l.intro()

    l.rw(append_Cons)
    l.rw(length_Cons)
    l.rw(length_Cons)
    l.auto(by=[nat.add.defn])


# l.unfold(nat.add)
# l.unfold(length)

l = Lemma(ForAll([l1], length(rev(l1)) == length(l1)))
_l1 = l.fix()
l.induct(_l1)

l.rw(rev.defn)
l.auto()

_tl, _head = l.fixes()
l.intro()
# TODO: rw should write through quantifiers?
l.rw(length_Cons)
l.rw(rev_Cons)
l.rw(app_length)
