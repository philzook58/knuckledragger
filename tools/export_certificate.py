"""Export a trusted certificate project for replay without running tactics.

Run only on your own trusted project (Lake executes code). For an untrusted
solution use the sandboxed 'lake comparator' in a clean project instead.
"""

import json
from pathlib import Path
import subprocess
import sys

# Match Lake.CLI.Check.compareIt in the pinned Lean 4.35 toolchain. Missing
# primitives can otherwise prevent comparison even for well-typed proofs.
BUILTINS = """
Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
String.mk Char optParam autoParam semiOutParam outParam
""".split()


def export(directory: Path):
    config = json.loads((directory / "comparator.json").read_text())
    targets = config["theorem_names"] + config["permitted_axioms"] + BUILTINS
    subprocess.run(
        ["lake", "build", "Challenge", "Solution"], cwd=directory, check=True
    )
    for module in ["Challenge", "Solution"]:
        result = subprocess.run(
            ["lake", "env", "leanexport", module, "--", *targets],
            cwd=directory,
            stdout=subprocess.PIPE,
            check=True,
        )
        dest = directory / (module + ".ndjson")
        dest.write_bytes(result.stdout)
        print(dest, len(result.stdout), "bytes")


if __name__ == "__main__":
    export(Path(sys.argv[1]))
