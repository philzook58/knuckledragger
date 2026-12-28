import random
import shutil

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.rust import ALLOW, RustFunction, RustTrap, build, emit, runtime

pytestmark = pytest.mark.skipif(shutil.which("rustc") is None, reason="needs rustc")

x, y = smt.BitVecs("x y", 13)
n, m = smt.Ints("n m")
mem = smt.Array("mem", smt.BitVecSort(16), smt.BitVecSort(8))
at = smt.BitVec("at", 16)


@pytest.mark.parametrize(
    "vs, body",
    [
        ([x, y], smt.If(x < y, x * y - 1, smt.LShR(x, 3) ^ ~y)),
        ([x, y], smt.Extract(12, 0, smt.SignExt(9, x) >> smt.ZeroExt(9, y))),
        ([x, y], x / y + smt.SRem(x, y)),
        ([n, m], smt.If(m == 0, n, n / m * 1000 + n % m)),
    ],
)
def test_scalars_match_z3(vs, body):
    f = RustFunction(vs, body)
    rng = random.Random(0)
    for _ in range(20):
        args = [rng.choice([-1, 0, 1, rng.randrange(-4096, 4096)]) for _ in vs]
        values = [
            smt._py2expr(a) if v.sort() == smt.IntSort() else smt.BitVecVal(a, 13)
            for a, v in zip(args, vs)
        ]
        want = smt.simplify(smt.substitute(body, *zip(vs, values)))
        want = want.as_long() if want.sort() == smt.IntSort() else want.as_signed_long()
        assert f(*args) == want, args


def test_int_overflow_panics():
    f = RustFunction([n], n * n)
    assert f(3) == 9
    with pytest.raises(RustTrap):
        f(2**40)


def test_old_versions_survive_a_store():
    a = smt.Store(smt.K(at.sort(), smt.BitVecVal(7, 8)), 1, 2)
    b = smt.Store(a, 1, 3)
    f = RustFunction([at], smt.Concat(a[at], b[at]))
    assert f(1) == 0x0203 and f(2) == 0x0707


def test_last_use_moves():
    fill = smt.Function("rust_fill", mem.sort(), at.sort(), mem.sort())
    fill = kd.define(
        "rust_fill",
        [mem, at],
        smt.If(at == 0, mem, fill(smt.Store(mem, at, 1), at - 1)),
    )
    assert "clone" not in emit(fill, runtime=False)


def static_program(f):
    code = emit(f, heap="static", runtime=False)
    return (
        ALLOW
        + "mod rt {\n"
        + runtime("static")
        + "}\nuse rt::*;\n"
        + code
        + "fn main() {}\n"
    )


def test_static_heap_has_one_owner():
    bump = kd.define("rust_bump", [mem, at], smt.Store(mem, at, mem[at] + 1))
    build(static_program(bump))
    fork = kd.define(
        "rust_fork", [mem, at], smt.Store(mem, at, smt.Store(mem, at + 1, 7)[at])
    )
    with pytest.raises(SyntaxError, match="clone"):
        build(static_program(fork))


def test_reads_come_before_the_write():
    # Both arguments read the old table, one of them only in a branch.
    old = smt.If(at == 3, mem[at + 1], 0)
    f = kd.define(
        "rust_swap", [mem, at], smt.Store(smt.Store(mem, at, old), at + 1, mem[at])
    )
    assert "clone" not in emit(f, runtime=False)
    build(static_program(f))
    start = smt.Store(smt.K(at.sort(), smt.BitVecVal(0, 8)), 4, 9)
    g = RustFunction([at], smt.Concat(f(start, at)[3], f(start, at)[4]))
    assert g(3) == 0x0900 and g(4) == 0x0000


def test_reading_borrows():
    f = kd.define("rust_get", [mem, at], mem[at])
    assert "&Dense" in emit(f, runtime=False)
