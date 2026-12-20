"""Prove count(trace[tick]) == tick % 10 for every tick of every valid trace.

A valid trace starts in an initial frame and follows the step relation between
adjacent frames. The same proof applies to EBMC and both Yosys models.
"""

from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import cbmcpy as cp
import kdrag as kd
from kdrag import smt
from kdrag.contrib import yosys
from kdrag.contrib.cbmc import ebmc
from kdrag.int import induct_nat


def prove_counter(frame_sort, initial, step, count, *, unfold):
    """Prove the value of count at every index of every valid finite trace."""
    before, after = smt.Consts("before after", frame_sort)

    def increment(value):
        return smt.If(value == 9, smt.BitVecVal(0, 4), value + 1)

    base = kd.prove(
        kd.QForAll([before], initial(before), count(before) == 0),
        unfold=unfold,
    )
    advance = kd.prove(
        kd.QForAll(
            [before, after],
            step(before, after),
            count(after) == increment(count(before)),
        ),
        unfold=unfold,
    )

    trace = smt.Const("trace", smt.SeqSort(frame_sort))
    tick, i = smt.Ints("tick i")
    value = smt.BitVec("value", 4)
    modulo_step = kd.prove(
        kd.QForAll(
            [i, value],
            smt.BV2Int(value) == i % 10,
            smt.BV2Int(increment(value)) == (i + 1) % 10,
        )
    )

    def valid_trace(trace):
        return smt.And(
            smt.Length(trace) > 0,
            initial(trace[0]),
            kd.QForAll(
                [i], 0 <= i, i + 1 < smt.Length(trace), step(trace[i], trace[i + 1])
            ),
        )

    def holds_at(trace, tick):
        return kd.QImplies(
            valid_trace(trace),
            tick < smt.Length(trace),
            smt.BV2Int(count(trace[tick])) == tick % 10,
        )

    theorem = kd.Lemma(kd.QForAll([trace, tick], 0 <= tick, holds_at(trace, tick)))
    trace, tick = theorem.fixes()
    at_zero = kd.prove(holds_at(trace, smt.IntVal(0)), by=[base(trace[0])])
    at_next = kd.Lemma(
        kd.QForAll([i], 0 <= i, holds_at(trace, i), holds_at(trace, i + 1)),
    )
    i = at_next.fix()
    at_next.auto(by=[advance(trace[i], trace[i + 1]), modulo_step(i, count(trace[i]))])
    theorem.auto(
        by=[at_zero, at_next.qed(), induct_nat(tick, lambda t: holds_at(trace, t))]
    )
    return theorem.qed()


def main():
    # The functional exporter writes an SMT-LIB file beside its input.
    with TemporaryDirectory() as directory:
        source = Path(directory) / "counter.v"
        copyfile(Path(__file__).with_suffix(".v"), source)
        ebmc_model = ebmc.reflect(
            cp.get_transition_system([str(source)], top="mod10_counter")
        )
        functional = yosys.VerilogModule.from_file("mod10_counter", source)
        relational = yosys.VerilogModuleRel.from_file(
            "mod10_counter", ["count"], source
        )

    ebmc_proof = prove_counter(
        ebmc_model.Frame,
        ebmc_model.init,
        ebmc_model.step,
        ebmc_model.signals["mod10_counter.count"],
        unfold=[ebmc_model.init, ebmc_model.step],
    )
    count_wire = relational.wires["count"]
    relational_proof = prove_counter(
        relational.state_sort,
        relational.initial,
        relational.step,
        count_wire,
        unfold=[relational.initial, relational.step, count_wire],
    )

    # The only input is the clock, whose edge is implicit in the transition.
    inputs, other_inputs = smt.Consts("inputs other_inputs", functional.input_sort)
    start = smt.Const("mod10_counter-initial", functional.state_sort)
    state = smt.Const("state", functional.state_sort)
    kd.prove(
        smt.ForAll(
            [inputs, other_inputs, state],
            functional.trans_fun(inputs, state)
            == functional.trans_fun(other_inputs, state),
        ),
        unfold=[functional.trans_fun],
    )

    def initial(state):
        return smt.substitute(smt.And(*functional.init_constrs), (start, state))

    def step(before, after):
        return functional.trans_fun(inputs, before).second == after

    def count(state):
        return functional.trans_fun(inputs, state).first.mod10_counter_Outputs_count

    functional_proof = prove_counter(
        functional.state_sort,
        initial,
        step,
        count,
        unfold=[functional.trans_fun],
    )

    for name, proof in [
        ("EBMC", ebmc_proof),
        ("Yosys functional", functional_proof),
        ("Yosys relational", relational_proof),
    ]:
        print(f"{name}\n{proof.thm}\n")


if __name__ == "__main__":
    main()
