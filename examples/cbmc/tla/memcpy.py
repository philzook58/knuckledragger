"""A byte copy as a transition system: the copied range equals the source.

``MemcpyRel.cfg`` fixes 8 addresses, 16 values, and copies 3 cells from 1 to 4.
"""

from pathlib import Path

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import tla

memcpy = tla.load(Path(__file__).with_name("MemcpyRel.tla"))


def progress(state: smt.ExprRef) -> smt.BoolRef:
    """The pointers advance as len counts down."""

    def value(name: str) -> smt.ArithRef:
        return memcpy.value(state, name)

    copied = 3 - value("len")
    pc = memcpy.variables["pc"](state)
    return smt.And(
        value("src0") == 1,
        value("dst0") == 4,
        value("len0") == 3,
        value("src") == 1 + copied,
        value("dst") == 4 + copied,
        smt.Implies(pc == memcpy.atoms["mycpy"], copied == 0),
        smt.Implies(pc == memcpy.atoms["loop"], value("len") >= 1),
    )


always_copies = memcpy.prove_invariants(progress)

s = smt.Const("s", memcpy.State)
done_copied = kd.prove(
    smt.ForAll(
        [s],
        memcpy.safe(s),
        progress(s),
        memcpy.variables["pc"](s) == memcpy.atoms["done"],
        smt.And(
            *(
                memcpy.value(s, f"ram[{4 + k}]") == memcpy.value(s, f"ram0[{1 + k}]")
                for k in range(3)
            )
        ),
    ),
    unfold=[memcpy.safe],
)


def main() -> None:
    print(always_copies)


if __name__ == "__main__":
    main()
