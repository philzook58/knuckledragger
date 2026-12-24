import kdrag.solvers
import subprocess
from dataclasses import dataclass, field
import kdrag.smt as smt
import zipfile
import os
import shutil
import tempfile


verus_path = kdrag.solvers.binpath("verus/verus-x86-linux/verus")


def install():
    if os.path.exists(verus_path):
        return
    zipname = "verus-0.2026.07.12.0b42f4c-x86-linux.zip"
    kdrag.solvers.download(
        "https://github.com/verus-lang/verus/releases/download/release%2F0.2026.07.12.0b42f4c/verus-0.2026.07.12.0b42f4c-x86-linux.zip",
        zipname,
        "f6f4f5d08e07d3e1ad721d775bda5ba96b9dd0c73b48fc17f2e071866fbd01c0",
    )

    # Extract into a private directory and rename it into place, so
    # concurrent imports (e.g. pytest-xdist workers) don't race.
    tmp = tempfile.mkdtemp(dir=kdrag.solvers.binpath(""))
    with zipfile.ZipFile(kdrag.solvers.binpath(zipname), "r") as zip_ref:
        zip_ref.extractall(tmp)
    for exe in ["verus", "rust_verify", "z3"]:
        os.chmod(os.path.join(tmp, "verus-x86-linux", exe), 0o755)
    try:
        os.rename(tmp, kdrag.solvers.binpath("verus"))
    except OSError:  # another process installed it first
        shutil.rmtree(tmp)


def run_verus(args: list[str]) -> subprocess.CompletedProcess:
    install()
    return subprocess.run(
        [verus_path] + args,
        capture_output=True,
        check=True,
    )


# There is already one in kdrag.printers.rust
# @dataclass
# class Module:
#    name : str


@dataclass
class TransitionSystem:
    name: str
    fields: list[smt.ExprRef]
    init: tuple[str, smt.BoolRef]
    transitions: tuple[str, smt.BoolRef]
    invariants: dict[str, smt.BoolRef] = field(default_factory=dict)
    # inductive # proofs?
