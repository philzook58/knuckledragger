"""bump's C contract, checked through CBMC's own contract instrumentation.

``enforce_contracts`` wraps ``bump``: assume ``requires``, save
``__CPROVER_old`` values, call the original body (whose writes assert
``assigns``), then assert ``ensures``. The contract is ``valid_no_fail`` of the
wrapper.
"""

from pathlib import Path

import cbmcpy
import kdrag as kd
from kdrag.contrib.cbmc import reflect
from kdrag.contrib.cbmc.memory import allocated
from kdrag.smt import BitVec, BoolRef, Const, ForAll

from examples.cbmc.bump_proof import prove_bump

source = Path(__file__).with_name("bump.c")
goto = cbmcpy.initialize_goto_model([str(source)], {"function": "bump"})
cbmcpy.remove_function_pointers(goto)
cbmcpy.ensure_one_backedge_per_target(goto)
contracts = cbmcpy.code_contractst(goto, cbmcpy.loop_contract_configt())
contracts.enforce_contracts({"bump"})
cbmcpy.goto_check_c({"pointer-check": True}, goto)
program = reflect(goto, entries=("bump",))

p = BitVec("p", 64)
world = Const("world", program.World)

bump_spec: BoolRef = ForAll(
    [p, world],
    program.valid_no_fail(
        "bump", p, world=world, requires=allocated(program, world, p)
    ),
)


def main() -> kd.Proof:
    """Prove bump's contract."""
    pf = prove_bump(program, bump_spec)
    assert pf.thm.eq(bump_spec)
    return pf


if __name__ == "__main__":
    print(kd.pretty_expr(main().thm))
