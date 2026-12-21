import subprocess
import sys

import pytest

import kdrag.smt as smt
from kdrag.contrib.traat.ars import ars
from kdrag.contrib.traat.term import App, Term, Var, subst, subst_var, terms


@pytest.mark.parametrize(
    "modules,seed",
    [
        ("term ars wf lex multiset confluence", 0),
        ("term ars wf lex multiset confluence", 3),
        ("confluence multiset lex wf ars term", 0),
        ("confluence multiset lex wf ars term", 5),
    ],
)
def test_traat_proofs(modules, seed):
    # Fresh process: both import orders, each solver call under 0.5 s.
    subprocess.run(
        [
            sys.executable,
            "-c",
            """
import importlib
import sys
import kdrag.config as config
import kdrag.smt as smt
smt.set_param("smt.random_seed", int(sys.argv[1]))
config.timing = True
for module in sys.argv[2].split():
    importlib.import_module("kdrag.contrib.traat." + module)
from kdrag.contrib.traat.ars import ars
from kdrag.contrib.traat.confluence import confluence
from kdrag.contrib.traat.lex import prod_lex, seq_lex
from kdrag.contrib.traat.multiset import multiset, multiset_wf
from kdrag.contrib.traat.term import Term, evaluation
from kdrag.contrib.traat.wf import measure, terminating_of_embedding
T = smt.DeclareSort("T")
evaluation(smt.IntSort())
for S in [T, Term, smt.IntSort()]:
    ars(S)
measure(T)
terminating_of_embedding(T, smt.IntSort())
confluence(T)
prod_lex(T, smt.IntSort())
seq_lex(T)
multiset_wf(T)
solves = [(thm, elapsed) for tag, thm, elapsed in config.perf_log
          if tag == "solver.check"]
assert solves
for thm, elapsed in solves:
    assert elapsed < 0.5, ("solver.check", thm, elapsed)
""",
            str(seed),
            modules,
        ],
        check=True,
    )


def test_ars_at_term():
    A = ars(Term)
    R = smt.Const("R", A.Rel)
    assert A.church_rosser_iff_confluent(R).thm.eq(A.church_rosser(R) == A.confluent(R))


def test_orders():
    from kdrag.contrib.traat.orders import lex, mul, num_ord
    from kdrag.rewrite import Order

    assert lex(num_ord, [2, 0], [1, 9]) == Order.GR
    assert mul(num_ord, [3], [2, 2, 1]) == Order.GR
    assert mul(num_ord, [2, 2, 1], [3]) == Order.NGE


def test_subst_native_decide():
    from kdrag.contrib.wasm import native_decide

    x = smt.Int("x")
    shift = smt.Lambda([x], Var(x + 1))
    t = App(0, terms(Var(0), App(1, terms(Var(1)))))
    out = App(0, terms(Var(1), App(1, terms(Var(2)))))
    native_decide(subst(shift, t) == out)
    native_decide(subst(subst_var(), t) == t)
