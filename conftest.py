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
"""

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
    "tests/test_cbmc_reflect.py",  # also whole CBMC example proofs
    "tests/test_cbmc_examples.py",
    "tests/test_pcode2.py",  # gcc and as, and whole machine-code proofs
    # Module-level imports of large proof developments (analysis, rseq, pcode).
    "tests/test_real_diff.py",
    "tests/test_rseq.py",
    "tests/test_parsers.py",
    "tests/test_pcode.py",
    "tests/test_bisim.py",
    "tests/test_hardware_pipeline.py",
}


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
