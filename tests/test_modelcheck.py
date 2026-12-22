import random

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.modelcheck import Unsafe, model_check


@pytest.mark.parametrize("seed", range(4))
def test_matches_python_search(seed):
    """Random 4-bit systems, against reachability computed in Python."""
    rng = random.Random(seed)
    x = smt.BitVec("x", 4)
    tables = [[rng.randrange(16) for _ in range(16)] for _ in range(2)]
    actions = [
        kd.define(
            f"mc_random{seed}_{i}",
            [x],
            kd.cond(
                *((x == k, smt.BitVecVal(v, 4)) for k, v in enumerate(table)), default=x
            ),
        )
        for i, table in enumerate(tables)
    ]
    reachable = {0}
    while (more := reachable | {t[k] for t in tables for k in reachable}) != reachable:
        reachable = more
    assert len(reachable) < 16
    outside = next(k for k in range(16) if k not in reachable)
    inside = max(reachable)

    def avoids(k):
        return kd.define(f"mc_avoids{seed}_{k}", [x], x != k)

    model_check([smt.BitVecVal(0, 4)], actions, avoids(outside))
    with pytest.raises(Unsafe):
        model_check([smt.BitVecVal(0, 4)], actions, avoids(inside))


def test_unsupported_states():
    for sort, message in ((smt.IntSort(), "not Int"), (smt.BitVecSort(33), "33 bits")):
        x = smt.Const("x", sort)
        f = kd.define("mc_id", [x], x)
        safe = kd.define("mc_true", [x], smt.BoolVal(True))
        with pytest.raises(NotImplementedError, match=message):
            model_check([x], [f], safe)


def test_peterson():
    from examples.wasm.peterson import swapped_counterexample

    trace = swapped_counterexample().splitlines()
    assert trace[-1].startswith("  Peterson(Critical, Critical,")
