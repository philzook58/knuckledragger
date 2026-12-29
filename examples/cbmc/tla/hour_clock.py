"""The hour clock of Specifying Systems, with its theorem stated about integers."""

from pathlib import Path

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import tla

clock = tla.load(Path(__file__).with_name("HourClock.tla"))
s = smt.Const("s", clock.State)
trace = smt.Const("trace", smt.ArraySort(smt.IntSort(), clock.State))
i = smt.Int("i")


def hour(state: smt.ExprRef) -> smt.ArithRef:
    return clock.value(state, "hr")


safe_hour = kd.prove(
    smt.ForAll([s], clock.safe(s), smt.And(1 <= hour(s), hour(s) <= 12)),
    unfold=[clock.safe],
)

always_safe = clock.prove_invariants()


@kd.Theorem(
    smt.ForAll(
        [trace, i],
        clock.behavior(trace),
        i >= 0,
        smt.And(1 <= hour(trace[i]), hour(trace[i]) <= 12),
    )
)
def always_hour(l):
    """HC => []HCini"""
    trace, i = l.fixes()
    l.auto(by=[always_safe(trace, i), safe_hour(trace[i])])


def main() -> None:
    print(always_hour)


if __name__ == "__main__":
    main()
