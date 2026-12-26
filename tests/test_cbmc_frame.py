import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.cbmc import goto_model, reflect
from kdrag.contrib.cbmc._frame import loop_frames
from kdrag.contrib.cbmc.proof import prove_wp

n = smt.BitVec("n", 32)

LOCAL = """
int f(int n) {
    int k = n / 2, i = 0;
    while (i < k) __CPROVER_loop_invariant(i <= k) i++;
    return i;
}"""
BRANCH = """
int f(int n) {
    if (n < 0) n = 0;
    int i = 0;
    while (i < n) __CPROVER_loop_invariant(i <= n) i++;
    return i;
}"""
NESTED = """
int f(int n) {
    int i = 0;
    while (i < n) __CPROVER_loop_invariant(1) {
        int j = 0;
        while (j < 3) __CPROVER_loop_invariant(1) j++;
        i++;  // no overflow, because the inner loop keeps i < n
    }
    return n;
}"""
SEQUENCE = """
int f(int n) {
    int k = 7, i;
    for (i = 0; i < 4; i++) __CPROVER_loop_invariant(1);
    for (i = 0; i < 4; i++) __CPROVER_loop_invariant(1);
    return k;
}"""
GLOBAL = """
int g, h;
int f(int n) {
    g = 5;
    while (n > 0) __CPROVER_loop_invariant(1) { n--; h = n; }
    return g;
}"""
MEMORY = """
int f(int n) {
    int x = 7;
    int *p = &x;
    while (n > 0) __CPROVER_loop_invariant(1) { n--; WRITE }
    return *p;
}"""


def load(tmp_path, source):
    path = tmp_path / "f.c"
    path.write_text(source)
    return reflect(goto_model(path, function="f"), entries=("f",))


@pytest.mark.parametrize(
    "source, requires, result",
    [
        pytest.param(LOCAL, n >= 0, n / 2, id="local"),
        pytest.param(BRANCH, True, smt.If(n < 0, 0, n), id="branch"),
        pytest.param(NESTED, True, n, id="nested"),
        pytest.param(SEQUENCE, True, 7, id="sequence"),
        pytest.param(GLOBAL, True, 5, id="global"),
        pytest.param(MEMORY.replace("WRITE", ""), True, 7, id="memory"),
    ],
)
def test_loop_keeps(tmp_path, source, requires, result):
    pf = prove_wp(
        load(tmp_path, source),
        "f",
        [n],
        requires=requires,
        ensures=lambda r, w: r == result,
    )
    assert isinstance(pf, kd.Proof)


def test_loop_changes(tmp_path):
    program = load(tmp_path, GLOBAL.replace("h = n", "g = n"))
    with pytest.raises((kd.kernel.SolverFailure, TimeoutError)):
        prove_wp(program, "f", [n], ensures=lambda r, w: r == 5, timeout=1000)

    # The frame says that x holds 7, unless the loop writes to memory
    for write, keeps in (("", True), ("*p = 8;", False)):
        program = load(tmp_path, MEMORY.replace("WRITE", write))
        fn = program.functions["f"]
        (frame,) = loop_frames(program, fn, program.entry("f", n), {}).values()
        assert ("store4" in frame(smt.Const("s", program.State)).sexpr()) == keeps


def test_too_many_paths(tmp_path, monkeypatch):
    monkeypatch.setattr("kdrag.contrib.cbmc._frame.MAX_PATHS", 0)
    program = load(tmp_path, "int f(int n) { int i = 0; while (i < 3) i++; return n; }")
    (head,) = program.functions["f"].loop_heads
    pf = prove_wp(
        program,
        "f",
        [n],
        ensures=lambda r, w: r == n,
        loop_invariants={head: lambda s: smt.BoolVal(True)},
    )
    assert isinstance(pf, kd.Proof)
