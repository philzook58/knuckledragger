"""
Toccata's approximated cosine (https://toccata.lri.fr/gallery/my_cosine.en.html):
for a binary32 x with |x| <= 2^-5, `1 - x * x * 0.5` evaluated in single precision
is within 2^-23 of cos x.

The proof splits the error into a method error, `contrib.analysis.cos.cos_bound`
(|cos x - (1 - x^2/2)| <= 5 x^4 / 96 <= 0.84 * 2^-24), and a rounding error. The rounding error
uses only the standard model `flt.rnd_n_pt_error(binary32)` for each of the three operations
(about 2^-24). Gappa finds the sharper rounding bound 1025 * 2^-35 (about 2^-25); the test
suite checks that.
"""

import kdrag.contrib.analysis.cos as cos
import kdrag.real as real
from kdrag import Theorem
from kdrag.smt import Abs, ForAll, Real, RealVal
from kdrag.contrib.float.flt import FLT_format, binary32, rnd_n_pt_error
from kdrag.contrib.float.prog import relational, rn


def pow2(k: int):
    """2^k as an exact real numeral."""
    return RealVal(2**k) if k >= 0 else RealVal(f"1/{2**-k}")


x = Real("x")
half = RealVal("1/2")
r32 = rn(binary32)
program = r32(1 - r32(r32(x * x) * half))
result, (t0, t1, t2), hyps = relational(program)


@Theorem(
    ForAll(
        [x, t0, t1, t2],
        FLT_format(*binary32)[x],
        Abs(x) <= RealVal("1/32"),
        *hyps,
        Abs(result - cos.cos_series(x)) <= pow2(-23),
    )
)
def my_cosine(l):
    x, t0, t1, t2 = l.fixes()
    l.intros()
    err = rnd_n_pt_error(binary32)
    # x^2 <= 2^-10 and x^4 <= 2^-20
    l.have(x * x <= RealVal("1/1024"), by=[])
    l.have(x * x * (x * x) <= pow2(-20), by=[])
    # method error of 1 - x^2/2
    l.have(
        Abs(cos.cos_series(x) - (1 - x * x / 2)) <= x * x * (x * x) * 5 / 96,
        by=[
            cos.cos_bound(x),
            real.abs.defn(x),
            real.abs.defn(cos.cos_series(x) - (1 - x * x / 2)),
        ],
    )
    # rounding error of each operation (standard model, binary32)
    l.have(
        Abs(t0 - x * x) <= pow2(-24) * (x * x) + pow2(-150),
        by=[err(x * x, t0)],
    )
    l.have(
        Abs(t1 - t0 * half) <= pow2(-24) * Abs(t0 * half) + pow2(-150),
        by=[err(t0 * half, t1)],
    )
    l.have(
        Abs(t2 - (1 - t1)) <= pow2(-24) * Abs(1 - t1) + pow2(-150),
        by=[err(1 - t1, t2)],
    )
    l.auto()
