"""bump's C contract, checked through CBMC's own contract instrumentation.

``enforce_contracts`` wraps ``bump``: assume ``requires``, save
``__CPROVER_old`` values, call the original body (whose writes assert
``assigns``), then assert ``ensures``. The contract is ``valid_no_fail`` of the
wrapper.
"""

from pathlib import Path

import kdrag as kd
from kdrag.contrib.cbmc import goto_model, reflect
from kdrag.contrib.cbmc.memory import allocated, null_or_valid
from kdrag.smt import And, BitVec, BoolRef, Const, ForAll

from examples.cbmc.bump_proof import prove_bump

source = Path(__file__).with_name("bump.c")
goto = goto_model(source, function="bump", enforce=["bump"])
program = reflect(goto, entries=("bump",))

p = BitVec("p", 64)
world = Const("world", program.World)

bump_spec: BoolRef = ForAll(
    [p, world],
    program.valid_no_fail(
        "bump",
        p,
        world=world,
        # Passing p to __CPROVER_rw_ok in the contract is itself checked.
        requires=And(allocated(program, world, p), null_or_valid(program, world, p)),
    ),
)


def main() -> kd.Proof:
    """Prove bump's contract."""
    pf = prove_bump(program, bump_spec)
    assert pf.thm.eq(bump_spec)
    return pf


if __name__ == "__main__":
    print(kd.pretty_expr(main().thm))
