"""The hour clock of Specifying Systems, proved for a TLA+ module and x86 code.

EBMC reads ``HourClock.tla``. ``always_hour`` is its theorem ``HC => []HCini``
about integers, and ``prove_tick_refines_clock`` shows that every path through the
loop in ``clock.s`` is a step of the module.
"""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import kdrag as kd
import kdrag.contrib.pcode as pcode
from kdrag import smt
from kdrag.contrib.cbmc import tla

HERE = Path(__file__).parent

clock = tla.load(HERE / "HourClock.tla")
s, t = smt.Consts("s t", clock.State)
trace = smt.Const("trace", smt.ArraySort(smt.IntSort(), clock.State))
i = smt.Int("i")


def hour(state: smt.ExprRef) -> smt.ArithRef:
    return clock.value(state, "hr")


def next_hour(hr: smt.ArithRef) -> smt.ArithRef:
    """The right-hand side of HCnxt."""
    return smt.If(hr == 12, 1, hr + 1)


safe_hour = kd.prove(
    smt.ForAll([s], clock.safe(s), smt.And(1 <= hour(s), hour(s) <= 12)),
    unfold=[clock.safe],
)

# EBMC's transition is [HCnxt]_hr, so its bitvectors do not wrap.
step_hour = kd.prove(
    smt.ForAll(
        [s, t],
        clock.safe(s),
        clock.step(s, t),
        smt.Or(hour(t) == next_hour(hour(s)), hour(t) == hour(s)),
    ),
    unfold=[clock.safe, clock.step],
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


def prove_tick_refines_clock() -> list[kd.Proof]:
    """Each path from ``tick`` back to ``tick`` is a step of the clock."""
    with TemporaryDirectory() as directory:
        binary = f"{directory}/clock.o"
        zig = [sys.executable, "-m", "ziglang", "cc", "-target", "x86_64-linux-gnu"]
        subprocess.run([*zig, "-c", HERE / "clock.s", "-o", binary], check=True)
        ctx = pcode.BinaryContext(binary)
        before = ctx.init_mem()
        paths = ctx.execute_trace_frags(before, cuts=["tick"])[("tick", "tick")]
    rdi = before.get_reg(ctx, "RDI")

    def shows(state: smt.ExprRef, rdi: smt.BitVecRef) -> smt.BoolRef:
        hr = clock.variables["hr"](state)
        return smt.SignExt(rdi.size() - hr.size(), hr) == rdi

    return [
        kd.prove(
            smt.Implies(
                smt.And(
                    clock.safe(s),
                    shows(s, rdi),
                    *path.path_cond,
                    shows(t, path.memstate.get_reg(ctx, "RDI")),
                ),
                # The code never stutters, so this is HCnxt and not [HCnxt]_hr.
                hour(t) == next_hour(hour(s)),
            ),
            unfold=[clock.safe, ctx.select64],
        )
        for path in paths
    ]


def main() -> None:
    print(always_hour)
    refinements = prove_tick_refines_clock()
    assert len(refinements) == 2  # one path wraps to 1, the other increments
    print("Both paths of clock.s are steps of HourClock.tla")


if __name__ == "__main__":
    main()
