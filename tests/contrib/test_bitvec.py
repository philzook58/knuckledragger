import subprocess
import sys

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.bitvec.auto import bv_auto
from kdrag.contrib.bitvec.bitstream import BitStream, one, trunc, wf
import kdrag.contrib.bitvec.of_int as oi
from kdrag.contrib.bitvec.reflect import reflect, to_bv


@pytest.mark.parametrize("a", [0, 5, -1, -3, 300, -129])
def test_of_int_low_byte_is_python_twos_complement(a):
    R = reflect(8)
    kd.prove(
        smt.Eq(to_bv(8, oi.of_int(smt.IntVal(a))), smt.BitVecVal(a % 256, 8)),
        by=[R.to_bv.defn, oi.get_of_int, oi.test_bit.defn],
    )


def test_reflect_decides_fixed_width_stream_identity():
    # trunc(8, _) factors through BitVec(8), where z3 bit-blasts the question.
    R = reflect(8)
    s, t = smt.Consts("s t", BitStream)
    kd.prove(
        smt.ForAll([s, t], trunc(8, (s + t) - t) == trunc(8, s)),
        by=[R.of_bv_to_bv, R.to_bv_add, R.to_bv_sub],
    )


x, y, z = smt.Consts("x y z", BitStream)


@pytest.mark.parametrize(
    "thm",
    [
        smt.ForAll([x, y], x - y == ~(~x + y)),
        smt.ForAll([x, y], x ^ y == (x | y) - (x & y)),
        smt.ForAll([x], -x == ~x + one),
        smt.ForAll([x, y, z], (x + y) + z == x + (y + z)),
        smt.ForAll([x, y], (x << 2) + (y << 2) == (x + y) << 2),
        smt.ForAll([x], wf(x), ~~x == x),
    ],
)
def test_bv_auto_proves_identity_at_every_width(thm):
    assert bv_auto(thm).thm.eq(thm)


def test_bv_auto_rejects_with_counterexample():
    with pytest.raises(ValueError, match="fails at width 1"):
        bv_auto(smt.ForAll([x, y], x + y == x | y))


@pytest.mark.parametrize("seed", [0, 13, 34])
def test_bitvec_proofs_seed(seed):
    # Seeds 13 and 34 timed out or slowed quantified versions of adc_assoc and test_bit_succ.
    subprocess.run(
        [
            sys.executable,
            "-c",
            """
import sys
import kdrag.config as config
import kdrag.smt as smt
smt.set_param("smt.random_seed", int(sys.argv[1]))
config.timing = True
import kdrag.contrib.bitvec.of_int
from kdrag.contrib.bitvec.reflect import reflect
from kdrag.contrib.bitvec.auto import bv_auto
from kdrag.contrib.bitvec.bitstream import BitStream
reflect(8)
x, y, z = smt.Consts("x y z", BitStream)
bv_auto(smt.ForAll([x, y], x + y == (x ^ y) + ((x & y) << 1)))
bv_auto(smt.ForAll([x, y, z], (x - y) + (y - z) == x - z))
for tag, thm, elapsed in config.perf_log:
    if tag == "solver.check":
        assert elapsed < 0.5, (thm, elapsed)
""",
            str(seed),
        ],
        check=True,
    )
