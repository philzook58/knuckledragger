"""An interrupt handler races with ``gIndex--`` in the main loop.

``GIndexAtomic.tla`` treats the decrement as one step, and its invariant is
proved. ``GIndexRace.tla`` splits it into a load and a store, as the compiler
does, and EBMC finds the lost update. A trace recorded with GDB from the real
code is not a behavior of the atomic module either.
"""

import subprocess
from pathlib import Path

import cbmcpy as cp
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import tla

HERE = Path(__file__).parent

# Twelve bits hold every count up to 1000. That no value needs more is proved too.
atomic = tla.load(HERE / "GIndexAtomic.tla", int_width=12)
always_balanced = atomic.prove_invariants()

s = smt.Const("s", atomic.State)


def wide(name: str) -> smt.BitVecRef:
    """One more bit, so that the sum below cannot wrap."""
    return atomic.value(s, name, bits=13)


safe_balanced = kd.prove(
    smt.ForAll(
        [s],
        atomic.safe(s),
        wide("msgReceived") == wide("msgProcessed") + wide("gIndex"),
    ),
    unfold=[atomic.safe],
)


def first_rejected(model: tla.Model, trace: list[dict[str, int]]) -> int | None:
    """The index of the first observation that no behavior of the model allows."""
    solver = smt.Solver()
    states = [smt.Const(f"s{i}", model.State) for i in range(len(trace))]
    for i, (state, observed) in enumerate(zip(states, trace)):
        allowed = model.step(states[i - 1], state) if i else model.init(state)
        solver.add(kd.rewrite.unfold(allowed))
        solver.add(*(model.variables[name](state) == v for name, v in observed.items()))
        result = solver.check()
        assert result != smt.unknown, solver.reason_unknown()
        if result == smt.unsat:
            return i
    return None


def observations(rows: list[tuple[int, int, int]]) -> list[dict[str, int]]:
    names = "msgReceived", "msgProcessed", "gIndex"
    return [dict(zip(names, row)) for row in rows]


# Recorded from race.c in QEMU. The seventh observation loses an increment:
# the main loop had loaded gIndex = 4 before the fifth message arrived.
GDB_TRACE = observations(
    [(0, 0, 0), (1, 0, 1), (2, 0, 2), (3, 0, 3), (4, 0, 4), (5, 0, 5), (5, 1, 3)]
)


def main() -> None:
    print(always_balanced)
    assert first_rejected(atomic, GDB_TRACE[:-1]) is None
    assert first_rejected(atomic, GDB_TRACE) == 6
    print("The GDB trace leaves GIndexAtomic.tla at observation 6")

    race = subprocess.run(
        [cp.ebmc_path, HERE / "GIndexRace.tla", "--bound", "7", "--trace"],
        capture_output=True,
        text=True,
    )
    assert "invariant Balance: REFUTED" in race.stdout, race.stdout + race.stderr
    print("EBMC refutes Balance in GIndexRace.tla")


if __name__ == "__main__":
    main()
