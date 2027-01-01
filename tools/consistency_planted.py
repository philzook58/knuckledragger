"""Measure how well tools/consistency.py finds planted contradictions.

Each case adds one false axiom to a real module's facts, so the prover has to
find the contradiction among that module's lemmas, and seeds SInE with it.

    python tools/consistency_planted.py --timeout 5 --attempts 3
"""

import argparse
import sys

from kdrag.smt import And, Exists, ForAll, Implies, Ints, Not, Real, Const

import consistency as C

import kdrag.int as I
import kdrag.real as R
import kdrag.zf as Z
from kdrag.contrib.junk_drawer.theories import nat as N


def cases():
    n, m = Ints("n m")
    x = Real("x")
    a, b = Const("a", Z.ZFSet), Const("b", Z.ZFSet)
    k, j = Const("k", N.Nat), Const("j", N.Nat)
    f = Const("f", R.RFun)
    A = Const("A", R.RSet)
    s = Real("s")
    return [
        # name, module, planted axiom, what refuting it needs
        (
            "int_mul_comm_off",
            "kdrag.int",
            ForAll([n, m], n * m == m * n + 1),
            "arithmetic",
        ),
        (
            "real_abs_pos",
            "kdrag.real",
            ForAll([x], R.abs(x) > 0),
            "instance x = 0, definition",
        ),
        (
            "int_even_and_odd",
            "kdrag.int",
            Exists([n], And(I.even(n), I.odd(n))),
            "two definitions, parity",
        ),
        (
            "int_fact_lt_100",
            "kdrag.int",
            ForAll([n], I.fact(n) < 100),
            "unfold fact 5 times",
        ),
        (
            "nat_succ_surj",
            "kdrag.contrib.junk_drawer.theories.nat",
            ForAll([k], Exists([j], N.S(j) == k)),
            "datatype case Z",
        ),
        (
            "nat_add_comm_off",
            "kdrag.contrib.junk_drawer.theories.nat",
            ForAll([k], N.add(k, N.Z) == N.S(k)),
            "definition at Z",
        ),
        (
            "zf_russell",
            "kdrag.zf",
            Exists([a], ForAll([b], Z.elem(b, a) == Not(Z.elem(b, b)))),
            "Russell, first order",
        ),
        (
            "zf_universal_set",
            "kdrag.zf",
            Exists([a], ForAll([b], Z.elem(b, a))),
            "Russell through separation",
        ),
        (
            "real_all_bounded",
            "kdrag.real",
            ForAll([A], Exists([s], ForAll([x], Implies(A[x], x <= s)))),
            "unbounded witness set",
        ),
        (
            "real_all_cont",
            "kdrag.real",
            ForAll([f], R.cont_at(f, 0)),
            "step witness, epsilon-delta",
        ),
    ]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--timeout", type=int, default=5, help="seconds per Vampire run")
    ap.add_argument("--attempts", type=int, default=3, help="runs with different seeds")
    ap.add_argument("--cores", type=int, default=4)
    args = ap.parse_args(argv)
    groups = C.groups(C.load(C.PACKAGES))
    print("| case | needs | facts | Vampire | z3 recheck | core | time (s) |")
    print("|---|---|---|---|---|---|---|")
    found = 0
    for name, module, thm, needs in cases():
        facts = dict(groups[module])
        facts["planted"] = thm
        r = C.check(
            facts, args.timeout, args.cores, frozenset(["planted"]), args.attempts
        )
        found += r["status"] == "Unsatisfiable"
        core = ", ".join(
            u.rsplit("_", 1)[-1] if u != "planted" else u for u in r["used"][:6]
        )
        print(
            f"| {name} | {needs} | {len(facts)} | {r['status']} | {r['z3']} | {core} | {r['time']:.1f} |"
        )
    print(f"\nFound {found} of {len(cases())}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
