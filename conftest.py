"""Repo-wide pytest configuration.

``pytest --fast`` runs a quick (~6s) subset for local iteration. It skips
whole files and directories rather than marking tests, because most of the
time in the full suite is spent *importing* proof modules during collection
(every proof in a module is checked when the module is imported). A marker
like ``-m fast`` would still pay that import cost.

Skipped by ``--fast``:

- doctests of ``kdrag.int``, ``kdrag.real``, ``kdrag.zf``, ``kdrag.contrib`` and ``kdrag.solvers``
  (``--doctest-modules`` imports every module, which checks all library proofs);
- the subprocess seed-sweep tests that re-check whole proof modules;
- tests that shell out to external solvers (vampire, eprover, TLA+ tools, ...);
- tests whose module-level imports load large proof developments.

Use plain ``pytest`` (or ``pytest -n 8``) for the full suite.

Optional dependencies
---------------------

Plain ``pytest`` passes on a core install (``uv sync``): code that needs an
optional module or solver binary is skipped when it is missing. Test files
call ``pytest.importorskip``; doctests can't, so they are listed below. The
full-extras CI job imports every optional module first, so a broken install
fails there rather than silently skipping.
"""

import importlib.util
import shutil

import pytest

FAST_SKIP = {
    # Doctests of proof-heavy modules and packages.
    "src/kdrag/int.py",
    "src/kdrag/real",
    "src/kdrag/zf",
    "src/kdrag/contrib",
    "src/kdrag/solvers",
    # Subprocess seed sweeps over whole proof modules.
    "tests/test_zf_contrib.py",
    "tests/test_real_cont.py",
    # External solver subprocesses.
    "tests/test_vampire.py",
    "tests/test_eprover.py",
    "tests/test_tla.py",
    "tests/test_sbv_examples.py",
    "tests/test_solver_names.py",
    # Module-level imports of large proof developments (analysis, rseq, pcode).
    "tests/test_real_diff.py",
    "tests/test_rseq.py",
    "tests/test_parsers.py",
    "tests/test_pcode.py",
    "tests/test_bisim.py",
}


def has_module(name: str) -> bool:
    return importlib.util.find_spec(name) is not None


# Modules (or packages) whose doctests import an optional package at top level.
collect_ignore = [
    path
    for path, module in {
        "src/kdrag/contrib/pcode": "pypcode",
        "src/kdrag/solvers/bdd.py": "dd",
        "src/kdrag/solvers/egglog.py": "egglog",
        "src/kdrag/solvers/scryer.py": "scryer",
        "src/kdrag/contrib/junk_drawer/theories/real/arb.py": "flint",
    }.items()
    if not has_module(module)
]

# Single doctests that need an optional module or solver binary.
OPTIONAL_DOCTESTS = {
    "src/kdrag/solvers/__init__.py::kdrag.solvers.CVC5Solver": shutil.which("cvc5"),
    "src/kdrag/tactics.py::kdrag.tactics.ProofState.cvc5": shutil.which("cvc5"),
    "src/kdrag/tactics.py::kdrag.tactics.vprove": has_module("vampire"),
    "src/kdrag/tactics.py::kdrag.tactics.ProofState.vampire": has_module("vampire"),
    "src/kdrag/contrib/hoare.py::kdrag.contrib.hoare.wp_str": has_module("vampire"),
}


def pytest_collection_modifyitems(items):
    skip = pytest.mark.skip(reason="optional dependency not installed")
    for item in items:
        if item.nodeid in OPTIONAL_DOCTESTS and not OPTIONAL_DOCTESTS[item.nodeid]:
            item.add_marker(skip)


def pytest_addoption(parser):
    parser.addoption(
        "--fast",
        action="store_true",
        help="Run a quick subset; skips proof-heavy imports and external solvers.",
    )


def pytest_ignore_collect(collection_path, config):
    if not config.getoption("fast"):
        return None
    try:
        rel = collection_path.relative_to(config.rootpath).as_posix()
    except ValueError:
        return None
    if rel in FAST_SKIP:
        return True
    return None
