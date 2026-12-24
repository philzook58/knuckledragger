# # Welcome to Knuckledragger!
#
# From a checkout, install with `python -m pip install -e .`
# and run `python examples/tutorial.py`.
#
# The documentation for Knuckledragger is available at
# https://www.philipzucker.com/knuckledragger/.

# # A Quick Tour
#
# Knuckledragger is heavily built around the well used and appreciated python bindings to the SMT solver [Z3](https://microsoft.github.io/z3guide/). The terms and formulas are literally reexported Z3Py objects and there should be ZERO overhead interoperating any usage of Z3Py from other software into Knuckledragger.
#
# Anything Z3 can do on it's own, we can "prove" with no extra work

import kdrag as kd
import kdrag.smt as smt  # smt is literally a reexporting of z3


p, q = smt.Bools("p q")
simple_taut = kd.prove(smt.Implies(p, smt.Or(p, q)))
print(simple_taut)

# The returned objects are `Proof`, not `smt.ExprRef` formulas

assert kd.kernel.is_proof(simple_taut)
assert not isinstance(simple_taut, smt.ExprRef)
print(type(simple_taut))

print(simple_taut.thm)

print(type(simple_taut.thm))

# `kd.prove` will throw an error if the theorem is not provable

try:
    false_lemma = kd.prove(smt.Implies(p, smt.And(p, q)), timeout=10)
    print("This will not be reached")
except kd.kernel.LemmaError as _:
    pass

# Z3 also supports things like Reals, Ints, BitVectors and strings

x = smt.Real("x")
real_trich = kd.prove(smt.ForAll([x], smt.Or(x < 0, x == 0, 0 < x)))
print(real_trich)

x = smt.BitVec("x", 32)
or_idem = kd.prove(smt.ForAll([x], x | x == x))
print(or_idem)

# ## Help Z3 Out
#
# But the point of Knuckledragger is really for the things Z3 can't do in one shot. Knuckledragger supports a wrapped Z3 Boolean object called `kd.Proof` that only Knuckledragger knows how to build. This is how we distinguish between Z3 formulas that are _to be proven_ from those that _have been proven_. This `kd.Proof` object also retains a record of the previous calls to Z3, which can be considered a form of proof.
#
# Knuckledragger support algebraic datatypes and induction

Nat = kd.Inductive("MyNat")
Zero = Nat.declare("Zero")
Succ = Nat.declare("Succ", ("pred", Nat))
Nat = Nat.create()

# We can define an addition function by cases
n, m = smt.Consts("n m", Nat)
add = smt.Function("add", Nat, Nat, Nat)
add = kd.define(
    "add", [n, m], kd.cond((n.is_Zero, m), (n.is_Succ, Nat.Succ(add(n.pred, m))))
)
print(add.defn)

# There is a notation overloading mechanism modelled after python's singledispatch
kd.notation.add.register(Nat, add)
print(n + m)

# The definitional lemma is not available to the solver unless you give it
add_zero_x = kd.prove(smt.ForAll([n], Nat.Zero + n == n), by=[add.defn])
add_succ_x = kd.prove(
    smt.ForAll([n, m], Nat.Succ(n) + m == Nat.Succ(n + m)), by=[add.defn]
)

# More involved proofs can be more easily done in an interactive tactic
# Under the hood, this boils down to calls to kd.prove
# These proofs are best understood by seeing the interactive output in a Jupyter notebook
from kdrag import Theorem


@Theorem(smt.ForAll([n], n + Nat.Zero == n))
def add_x_zero(l):
    n = l.fix()

    l.induct(n)

    # Case n!0 == Nat.Zero

    l.auto(by=[add.defn])

    # Case n!0 == Nat.Succ(n.pred)

    l.auto(by=[add.defn])

    # Finally the actual Proof is built


# ## Axiomatic Theories
#
# But we can also build our own sorts and axiomatic theories, like a theory of groups <https://en.wikipedia.org/wiki/Group_(mathematics)>. The following defines a signature of a group.

G = smt.DeclareSort("G")
mul = smt.Function("mul", G, G, G)
e = smt.Const("e", G)
inv = smt.Function("inv", G, G)
kd.notation.mul.register(G, mul)

# There are also some axioms a group satisfies.

x, y, z = smt.Consts("x y z", G)
mul_assoc = kd.axiom(smt.ForAll([x, y, z], x * (y * z) == (x * y) * z))
id_left = kd.axiom(smt.ForAll([x], e * x == x))
inv_left = kd.axiom(smt.ForAll([x], inv(x) * x == e))

# The right inverse law actually follows from this minimal set of axioms. This proof was constructed by following the wikipedia page.


# The eq tactic allows explicit equational proofs, one step at a time
@kd.Theorem(smt.ForAll([x], x * inv(x) == e))
def inv_right(l):
    x = l.fix()
    l.eq(e * (x * inv(x)), by=[id_left])
    l.eq((inv(inv(x)) * inv(x)) * (x * inv(x)), by=[inv_left])
    l.eq(inv(inv(x)) * ((inv(x) * x) * inv(x)), by=[mul_assoc])
    l.eq(inv(inv(x)) * (e * inv(x)), by=[inv_left])
    l.eq(inv(inv(x)) * inv(x), by=[id_left])
    l.eq(e, by=[inv_left])


# # Intro to Z3
#
# Knuckledragger is heavily based around the preexisting SMT solver Z3. Knowing about Z3 is useful even if you aren't interested
#
# You can find a tutorial notebook and video I made here https://github.com/philzook58/z3_tutorial

import z3

# We then declare our variables, state a set of constraints we wish to hold, and then call the convenience function solve to get a solution.

x = z3.Int("x")
y = z3.Int("y")
z3.solve(x > 2, y < 10, x + 2 * y == 7)

# We can also use z3 to prove properties and theorems.

p = z3.Bool("p")
my_true_thm = z3.Implies(p, p)
print(my_true_thm)

z3.prove(my_true_thm)

# If the property is not true, smt can supply a counterexample.

q = z3.Bool("q")
my_false_thm = z3.Implies(q, p)
print(my_false_thm)

z3.prove(my_false_thm)

# # Why Knuckledragger?
#
# Z3 is a tour de force. It's beautiful. However, it falls short of solving or verifying many kinds of problems we may be interested in.
#
# 1. It may in principle be able to solve something, but times out
# 2. Many mathematical and verification questions involve induction, which Z3 does not have strong built in support for. In general automating this is a tough problem
# 3. We may want to spell out what Z3 can do for use automatically, to make sure we understand
# 4. Z3 may not have good built in understanding of problem domains other systems like Mathematica and sympy do
# 5. A systematic approach to hide or abstract things z3 should not care about
#
# For all these reasons, we may want a principled way to use Z3 to confirm
#
# In comes Knuckledragger.
#
# In principle, Knuckledragger is designed to be extremely minimalist. It can be implemented as a small number of idioms. There is a library however.
#
# 1. Lots of little niceties. Pretty printing, useful combinators, tactics. The more easily you can write your statements, the more likely they are to correspond to what's in your head
# 2. A library of axiomatized theories
# 3. A bit of rigidity to guide you towards proofs that are more likely to be sound.


def axiom(thm):
    return thm


def lemma(thm, by=[]):
    z3.prove(z3.Implies(z3.And(by), thm))
    return thm


# 1. Distinguishing between theorems to be proven and theorems that have been proven
# 2. It is convenient and builds confidence to record a trace of the result coming in through these functions. These traces are recorded in a `Proof` tree which exactly reflects the call tree to `lemma` and `axiom` that produced to the Proof.

from dataclasses import dataclass


@dataclass
class Proof:
    thm: z3.BoolRef
    reasons: list["Proof"]


def axiom(thm):
    return Proof(thm, [])


def lemma(thm, by=[]):
    assert all(isinstance(x, Proof) for x in by)
    z3.prove(z3.Implies(z3.And(by), thm))
    return Proof(thm, by)


# This is in essence the contents of `knuckledragger.kernel`.

# # Knuckledragger
#
# But this has been packaged up for you in the `knuckledragger` package alongside many other goodies.

import kdrag as kd
import kdrag.smt as smt  # z3 is re-exported as kdrag.smt
# or from kdrag.all import *

G = smt.DeclareSort("G")
inv = smt.Function("inv", G, G)
mul = smt.Function("mul", G, G, G)
kd.notation.mul.register(G, mul)  # enables e * inv(e) notation
e = smt.Const("e", G)
x, y, z = smt.Consts("x y z", G)
mul_assoc = kd.axiom(smt.ForAll([x, y, z], x * (y * z) == (x * y) * z))
mul_id = kd.axiom(smt.ForAll([x], x * e == x))
mul_inv = kd.axiom(smt.ForAll([x], x * inv(x) == e))

group_db = [mul_assoc, mul_id, mul_inv]


def glemma(thm, by=[]):
    return kd.prove(thm, by + group_db)


# # External Solvers
#
# Knuckledragger is designed to be used with other solvers. The experience using Z3 is by far the most polished due to the excellence of it's bindings. For some domain specific problems, or those requiring significant quantifier reasoning, the architecture of Z3 is not the best choice.
#
# Some of the installed solvers include
#
# - Vampire
# - E Prover
# - Twee
# - nanoCoP-i
# - Gappa
# - and More!

# Run `bash install.sh` from the repository root to build external solvers.
