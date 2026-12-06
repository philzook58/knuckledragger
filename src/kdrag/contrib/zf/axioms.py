"""
Every axiom `contrib.zf` adds to `kdrag.theories.zf.zf`, in one place.

1. `infinity_ax` (Halmos §11): some set contains 0 and is closed under succ.
2. `elem_repl`, the axiom of substitution (Replacement, Halmos §19): the image
   `repl(F, A)` of a set under any function is a set.
3. `the_eq`, definite description, as Isabelle's THE: `the(P)` is the unique x
   with P x when there is exactly one. It only picks unique objects, so it adds
   no choice.
4. `choice_ax`, the axiom of choice in Halmos' form (§15): every collection of
   nonempty sets has a choice function.

There is no Foundation, and the global-choice `zf.pick` is never used.
`tests/test_zf_contrib.py` checks that this is the only file in `contrib.zf`
that calls `axiom`, and which modules may depend on 2-4: Replacement and
description from `ordinal` on, choice only in `choice`, `zorn`, `wellord`, and
`cardinal`.

Strength: in `elem_repl`, F ranges over all HOL functions ZFSet → ZFSet, not
only first-order definable ones, so Replacement here is stronger than the
first-order schema. This is the setting of Isabelle's ZFC_in_HOL, which is
consistent relative to ZFC with an inaccessible cardinal (take V_κ).
"""

from kdrag import axiom, define
from kdrag.smt import And, ArraySort, BoolSort, Consts, Exists, ForAll, Function, Not
import kdrag.theories.zf.zf as zf
from kdrag.theories.zf.zf import ZFSet, bigunion, elem, succ, zero
from kdrag.contrib.zf.fun import app, is_func

A, C, f, x, y = Consts("A C f x y", ZFSet)
F = Consts("F", ArraySort(ZFSet, ZFSet))[0]
P = Consts("P", ArraySort(ZFSet, BoolSort()))[0]

# 1. Infinity, in Halmos' successor-set form.
is_inductive = define(
    "is_inductive",
    [A],
    And(elem(zero, A), ForAll(x, elem(x, A), elem(succ(x), A))),
)
infinity_ax = axiom(Exists(A, is_inductive(A)))

# 2. Substitution (Replacement), in HOL form.
repl = Function("repl", ArraySort(ZFSet, ZFSet), ZFSet, ZFSet)
elem_repl = axiom(
    ForAll([F, A, y], elem(y, repl(F, A)) == Exists(x, And(elem(x, A), F[x] == y)))
)

# 3. Definite description.
the = Function("the", ArraySort(ZFSet, BoolSort()), ZFSet)
the_eq = axiom(ForAll([P, x], P[x], ForAll(y, P[y], y == x), the(P) == x))

# 4. Choice: every collection of nonempty sets has a choice function.
choice_ax = axiom(
    ForAll(
        C,
        Not(elem(zf.emp, C)),
        Exists(
            f,
            And(
                is_func(f, C, bigunion(C)),
                ForAll(A, elem(A, C), elem(app(f, A), A)),
            ),
        ),
    )
)
