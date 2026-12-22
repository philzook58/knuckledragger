# # Knuckledragger: A Low Barrier Proof Assistant
# ## Philip Zucker
# ### Draper Laboratory
#
# <img src="https://raw.githubusercontent.com/philzook58/knuckledragger/main/docs/logo.webp" alt="drawing" width="200"/>
#
# Install from a checkout with `python -m pip install -e '.[dev,solvers]'`,
# then run `python examples/short_talk.py`.

# # Today
# - Z3 is Awesome
# - Z3 is not perfect
# - Enter Knuckledragger
# - The Kernel
# - Feature Smorgasbord

# # Motivation
#
# - Z3 is an awesome SMT solver
# - Its python bindings are great

import z3

x = z3.BitVec("x", 64)
or_idem = z3.ForAll([x], x | x == x)
print(or_idem)

z3.prove(or_idem)

Nat = z3.Datatype("MyNat")
Nat.declare("Zero")
Nat.declare("Succ", ("pred", Nat))
Nat = Nat.create()

n, x, y = z3.Consts("n x y", Nat)

add = z3.Function("add", Nat, Nat, Nat)
add_def = z3.ForAll(
    [x, y], add(x, y) == z3.If(Nat.is_Zero(x), y, Nat.Succ(add(Nat.pred(x), y)))
)
print(add_def)

add_zero_left = z3.ForAll([n], add(Nat.Zero, n) == n)
print(add_zero_left)

z3.prove(z3.Implies(add_def, add_zero_left))

# ## But it can't do everything.
#
# - Quantifiers are dicey
# - No built in induction
# - Shear scale

add_zero_right = z3.ForAll([n], add(n, Nat.Zero) == n)
print(add_zero_right)

solver = z3.Solver()
solver.set(timeout=3000)
solver.add(add_def, z3.Not(add_zero_right))
print(solver.check())

# # Enter Knuckledragger
#
# - Interactive theorem prover as a library in Python
# - Shallowly based around Z3py
# - Proof Objects vs Formulas

import kdrag as kd
from kdrag import Inductive, Lemma, cond, define, prove, search
from kdrag.smt import (
    BitVec,
    BoolSort,
    Const,
    Consts,
    DeclareSort,
    ForAll,
    Function,
    Int,
    IntVal,
    Ints,
    Lambda,
    Real,
    Reals,
    simplify,
)

x = BitVec("x", 32)
or_idem = prove(ForAll([x], x | x == x))
print(or_idem)
# type(or_idem)
# or_idem.thm

# Knuckledragger support algebraic datatypes and induction
Nat = Inductive("MyNat")
Zero = Nat.declare("Zero")
Succ = Nat.declare("Succ", ("pred", Nat))
Nat = Nat.create()

# We can define an addition function by cases
n, m = Consts("n m", Nat)
add = Function("add", Nat, Nat, Nat)
add = define("add", [n, m], cond((n.is_Zero, m), (n.is_Succ, Nat.Succ(add(n.pred, m)))))

kd.notation.add.register(Nat, add)

add_zero_x = prove(ForAll([n], Nat.Zero + n == n), by=[add.defn])
print(add_zero_x)

l = Lemma(ForAll([n], n + Nat.Zero == n))
# _n = l.fix()
# l.induct(_n)
# l.auto(by=[add.defn])
# l.auto(by=[add.defn])
# add_x_zero = l.qed()
# add_x_zero

# # The Core Idea
#
# - Hilbert style proof system
# - LCF style kernel
#     + Proof datatype
#     + Small number of trusted constructors
# - Proof objects are basically trees of recorded z3 calls
# - Design is not python or Z3 specific
#
# $$
# \frac{
#   t_1\ \text{True} \quad t_2\ \text{True} \quad \cdots \quad \lnot  (t_1 \land t_2 \land \cdots \rightarrow t) \ \text{unsat}
# }{
#   t\ \text{True}
# }
# \quad \text{prove}
# $$

x = Int("x")
xpos = kd.kernel.axiom(x > 0)
# ---------------------------
print(kd.kernel.prove(x > -1, by=[xpos]))

print(kd.kernel.prove(x > -1, by=[xpos]).reason)

# ## But Not Quite the Whole Story
# - Quantifier axiom schema
# - Induction axiom schema
# - User and theory specific schema

vs, pf = kd.kernel.herb(ForAll([x], x > 0))
print(pf)

pf = prove(ForAll([x], x > x - 1))
print(kd.kernel.instan([IntVal(42)], pf))

import kdrag.contrib.junk_drawer.theories.nat as nat

n = Const("n", nat.Nat)
P = Function("P", nat.Nat, BoolSort())
print(kd.kernel.induct_inductive(n, Lambda([n], P(n))))

# # Backwards Tactics
#
# - Mutable `Lemma` object with list of goals and lemmas
# - tactics:
#     + Pop goal
#     + record `Proof`  into lemmas
#     + push new goals
# - `l.qed()` assembles lemmas via `prove` call

# # Smorgasbord

# ## Theories

import kdrag.real as real
import kdrag.contrib.junk_drawer.theories.bool as bool_
import kdrag.contrib.junk_drawer.theories.bitvec as bitvec
import kdrag.contrib.junk_drawer.theories.seq as seq
import kdrag.contrib.junk_drawer.theories.nat as nat
import kdrag.int as int_
import kdrag.contrib.junk_drawer.theories.list as list_
import kdrag.contrib.junk_drawer.theories.option as option
import kdrag.contrib.junk_drawer.theories.set as set_
import kdrag.contrib.junk_drawer.theories.real.complex as complex
import kdrag.contrib.junk_drawer.theories.algebra.group as group
import kdrag.contrib.junk_drawer.theories.algebra.lattice
import kdrag.contrib.junk_drawer.theories.algebra.ordering
import kdrag.contrib.junk_drawer.theories.fixed
import kdrag.contrib.junk_drawer.theories.float

# import kdrag.contrib.junk_drawer.theories.real.arb
# import kdrag.real.sympy
import kdrag.contrib.junk_drawer.theories.real.vec

# shallow embeddings of logics
import kdrag.contrib.junk_drawer.theories.logic.intuitionistic
import kdrag.contrib.junk_drawer.theories.logic.temporal

# ### Quickcheck
#
# - Uses python hypothesis to quickcheck goals
# - Relate implementations to axiomatization

import kdrag.contrib.junk_drawer.hypothesis as hyp
import kdrag.contrib.junk_drawer.theories.nat as nat

n = Const("n", nat.Nat)
hyp.quickcheck(ForAll([n], n + nat.Z == n))

try:
    hyp.quickcheck(ForAll([n], n + nat.Z == n + nat.one))
except AssertionError as exc:
    if exc.args[:1] != ("Found a counterexample",):
        raise
    print(*exc.args)

# ### Search
#
# - Finding the right lemmas is half the battle

from kdrag.contrib.junk_drawer.theories.real import axioms

x = Real("x")
print(search(real.cos(x) ** 2))

# ### Rewriting
#
# - Controlled rewriting of Z3 expressions

x, y, z = Reals("x y z")
unit = prove(ForAll([x], x + 0 == x))
mul_zero = prove(ForAll([x], x * 0 == 0))
print(kd.rewrite.rewrite(0 + x + y * 0 + z + 0 + x * 0, [unit, mul_zero]))

print(simplify(0 + x + y * 0 + z + 0 + x * 0))

# ### Syntactic Utilities
#
# - Locally nameless combinators
# - Unification and pattern matching
# - Term orderings

x, y, z = Ints("x y z")
print(kd.utils.open_binder(ForAll([x, y], x + y == y + x)))

print(kd.utils.unify([x, y, z], x + (x + z), y + (x + 0)))

n = Const("n", Nat)
print(n.match_((Nat.Zero, m), (Nat.Succ(n), Nat.Succ(add(n, m)))))

# ### Knuth Bendix Completion

import kdrag.solvers.kb as kb

# https://www.philipzucker.com/knuth_bendix_knuck/
T = DeclareSort("AbstractGroup")
x, y, z = Consts("x y z", T)
e = Const("a_e", T)
inv = Function("c_inv", T, T)
mul = Function("b_mul", T, T, T)
kd.notation.mul.register(T, mul)
kd.notation.invert.register(T, inv)
E = [
    ForAll([x], e * x == x),
    ForAll([x], inv(x) * x == e),
    ForAll([x, y, z], (x * y) * z == x * (y * z)),
]
print(kb.huet(E, order=kd.rewrite.lpo))

# ### External Solvers
# - Print to smt and tptp
# - Eprover, Vampire

s = kd.solvers.EProverTHFSolver()
for eq in E:
    s.add(eq)
s.add(ForAll([x], x * e != x))
s.check()
print(s.res.stdout.decode())

s = kd.solvers.VampireSolver()
for eq in E:
    s.add(eq)
s.add(ForAll([x], x * e != x))
s.check()
print(s.res.stdout.decode())

# ### Reflection
# - An applicative subset of Python into z3
# - Evaluation from z3 into python

import kdrag.reflect as reflect


@reflect.reflect
def reflected_factorial(x: int) -> int:
    if x <= 0:
        return 1
    else:
        return x * reflected_factorial(x - 1)


print(reflected_factorial.defn)

print(reflect.eval_(Nat.Zero + Nat.Zero))

# ### Other Subsystems
# - Operator Overloading
# - Typeclasses and Generics
# - Sympy interop
# - Arb
# - Inductive Relations
# - Prolog

# # Future Work
# - Textual proof certificates and standalone checkers
# - Fill out more theories
# - Software Foundations
# - Extraction to C, Rust, Lean, Verilog
# - E-graph rewriting
# - Applications
#     + Binary Verification via Ghidra
#     + Verilog importing via yosys
#     + Got ideas? Come chat!

# # Knuckledragger
# - A low barrier interactive theorem prover based around z3
# - http://www.kdrag.com
# - Thanks for listening!
