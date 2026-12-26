import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.cbmc import goto_model, reflect
from kdrag.contrib.cbmc.proof import prove_wp
from kdrag.contrib.cbmc.suggest import suggest_loop_invariants
from kdrag.smt import And

k, m, n = smt.BitVecs("k m n", 32)

COUNT = """
int count(int n) {
    int c = 0;
    for (int i = 0; i < n; i++) INV
        c++;
    return c;
}"""
SEARCH = """
int search(int n, int k) {
    int lo = 0, hi = n;
    while (lo < hi) INV
    {
        int mid = lo + (hi - lo) / 2;
        if (mid < k) lo = mid + 1; else hi = mid;
    }
    return lo;
}"""
UPTO = """
unsigned upto(unsigned n) {
    unsigned i = 0;
    while (i < n && i < 10) INV
        i++;
    return i;
}"""
TWICE = """
int twice(int n) {
    int c = 0;
    for (int i = 0; i < n; i++) INV
        c += 2;
    return c;
}"""
MOVE = """
int move(int a, int b) {
    while (b > 0) INV
    {
        a++;
        b--;
    }
    return a;
}"""
DOWN = """
int down(int n) {
    while (n > 0) INV
        n--;
    return n;
}"""
NESTED = """
int nested(int m, int n) {
    int c = 0;
    for (int i = 0; i < m; i++) {
        c = 0;
        for (int j = 0; j < n; j++) c++;
    }
    return c;
}"""


def load(tmp_path, source, name):
    path = tmp_path / f"{name}.c"
    path.write_text(source)
    return reflect(goto_model(path, function=name), entries=(name,))


@pytest.mark.parametrize(
    "source, name, inputs, requires, ensures",
    [
        pytest.param(COUNT, "count", [n], n >= 0, lambda r, w: r == n, id="count"),
        pytest.param(
            SEARCH,
            "search",
            [n, k],
            And(0 <= k, k <= n),
            lambda r, w: r == k,
            id="search",
        ),
        pytest.param(UPTO, "upto", [n], True, lambda r, w: smt.ULE(r, 10), id="upto"),
        pytest.param(
            TWICE,
            "twice",
            [n],
            And(0 <= n, n < 1000),
            lambda r, w: r == 2 * n,
            id="twice",
        ),
        pytest.param(
            MOVE,
            "move",
            [m, n],
            And(0 <= m, m < 1000, 0 <= n, n < 1000),
            lambda r, w: r == m + n,
            id="move",
        ),
        pytest.param(DOWN, "down", [n], n >= 0, lambda r, w: r == 0, id="down"),
    ],
)
def test_suggestion_proves(tmp_path, source, name, inputs, requires, ensures):
    program = load(tmp_path, source.replace("INV", ""), name)
    spec = {"requires": smt.And(requires), "ensures": ensures}
    loops = suggest_loop_invariants(program, name, inputs, **spec)
    assert loops.enough
    pf = prove_wp(program, name, inputs, **spec, loop_invariants=loops)
    assert isinstance(pf, kd.Proof)

    # What it prints is C, unless it needs the first value of an input
    if name == "move":
        assert "a0" in str(loops)
        return
    clause = str(loops).split("  ", 1)[1]
    program = load(tmp_path, source.replace("INV", clause), name)
    assert isinstance(prove_wp(program, name, inputs, **spec), kd.Proof)


def test_nested(tmp_path):
    program = load(tmp_path, NESTED, "nested")
    spec = {"requires": And(m > 0, n >= 0), "ensures": lambda r, w: r == n}
    loops = suggest_loop_invariants(program, "nested", [m, n], **spec)
    assert loops.enough and len(loops) == 2
    pf = prove_wp(program, "nested", [m, n], **spec, loop_invariants=loops)
    assert isinstance(pf, kd.Proof)


def test_not_enough(tmp_path):
    program = load(tmp_path, COUNT.replace("INV", ""), "count")
    loops = suggest_loop_invariants(
        program, "count", [n], requires=n >= 0, ensures=lambda r, w: r == n + 1
    )
    assert not loops.enough
    assert str(loops).startswith("// not enough")
    assert "c == i" in str(loops)


def test_unsupported(tmp_path):
    calls = """
int g(int n) { return n; }
int f(int n) { while (n > 0) n = g(n) - 1; return n; }"""
    with pytest.raises(NotImplementedError, match="f: call to g"):
        suggest_loop_invariants(load(tmp_path, calls, "f"), "f", [n])

    # `goto b` enters the loop in the middle, so CBMC finds no loop head
    jumps = """
int f(int n) {
    int i = 0;
    if (n > 5) goto b;
a:  i++;
b:  if (i < n) { i++; goto a; }
    return i;
}"""
    with pytest.raises(ValueError, match="f: cycle without a loop head"):
        suggest_loop_invariants(load(tmp_path, jumps, "f"), "f", [n])
