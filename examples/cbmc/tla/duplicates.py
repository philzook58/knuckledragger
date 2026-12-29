"""A PlusCal algorithm that looks for duplicates, proved for every list of length 4.

``duplicates.tla`` includes the output of the PlusCal translator, so this does
not need Java. After an edit to the algorithm, run
``kdrag.solvers.tla.pluscal_translate("duplicates.tla")``.
"""

from itertools import combinations
from pathlib import Path

from kdrag import smt
from kdrag.contrib.cbmc import tla

dup = tla.load(Path(__file__).with_name("duplicates.tla"))


def loop_invariant(s: smt.ExprRef) -> smt.BoolRef:
    """``seen`` and ``is_unique`` are right for the entries before ``index``."""
    index = dup.value(s, "index")
    seq = {i: dup.value(s, f"seq[{i}]") for i in range(1, 5)}
    return smt.And(
        1 <= index,
        index <= 5,
        smt.Implies(dup.value(s, "pc") == dup.atoms["Done"], index == 5),
        *(
            dup.value(s, f"seen{{{v}}}")
            == smt.Or(*(smt.And(i < index, seq[i] == v) for i in seq))
            for v in (1, 2, 3)
        ),
        dup.value(s, "is_unique")
        == smt.And(
            *(smt.Implies(j < index, seq[i] != seq[j]) for i, j in combinations(seq, 2))
        ),
    )


always_correct = dup.prove_invariants(loop_invariant)


def main() -> None:
    print("IsCorrect holds in every state of duplicates.tla")


if __name__ == "__main__":
    main()
