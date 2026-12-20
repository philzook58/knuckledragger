"""Prove the TD4 Verilog implements the reference Python interpreter."""

import argparse
from dataclasses import dataclass
from itertools import pairwise
from pathlib import Path

import td4
from rtl import DESIGNS, RTL

import kdrag as kd
from kdrag import smt
from kdrag.contrib import yosys
from kdrag.reflect import reflect

Nibble = smt.BitVecSort(4)
Byte = smt.BitVecSort(8)
State = kd.Struct(
    "TD4.State",
    ("a", Nibble),
    ("b", Nibble),
    ("pc", Nibble),
    ("out", Nibble),
    ("carry", smt.BoolSort()),
)


def concrete(state: td4.State):
    return State.mk(state.a, state.b, state.pc, state.out, state.carry)


RESET = concrete(td4.State())

# Interpret the word operations in the concrete interpreter at their machine widths.
REFLECTION = {
    "State": State,
    "Nibble": Nibble,
    "Byte": Byte,
    "opcode": lambda insn: smt.Extract(7, 4, insn),
    "nibble": lambda value: smt.Extract(3, 0, value),
    "add_nibbles": lambda a, b: smt.ZeroExt(1, a) + smt.ZeroExt(1, b),
}
step = reflect(td4.step, globals=REFLECTION)
legal_opcode = reflect(td4.legal_opcode, globals=REFLECTION)


@dataclass(frozen=True)
class CPU:
    top: str
    carry: str
    frame_sort: smt.SortRef
    init: smt.FuncDeclRef
    step: smt.FuncDeclRef
    wires: dict[str, smt.FuncDeclRef]

    def signal(self, frame, name):
        return self.wires[name](frame)

    def state(self, frame):
        return State(
            *(self.signal(frame, name) for name in ("A", "B", "pc", "outp", self.carry))
        )


def load_ebmc(path: Path, top: str, carry: str) -> CPU:
    import cbmcpy as cp

    from kdrag.contrib.cbmc import ebmc

    system = cp.get_transition_system([str(path)], top=top)
    model = ebmc.reflect(system, namespace=top)
    wires = {name.removeprefix(top + "."): wire for name, wire in model.signals.items()}
    return CPU(top, carry, model.Frame, model.init, model.step, wires)


def load_yosys(path: Path, top: str, carry: str) -> CPU:
    wires = ["notreset", "insn", "inp", "A", "B", "pc", "outp", carry]
    model = yosys.VerilogModuleRel.from_file(top, wires, path)
    return CPU(top, carry, model.state_sort, model.initial, model.step, model.wires)


def prove_simulation(cpu: CPU) -> tuple[kd.Proof, kd.Proof]:
    """Reset establishes the simulation relation, and any ROM step preserves it."""
    before, after = smt.Consts("before after", cpu.frame_sort)
    edge = cpu.step(before, after)
    released = cpu.signal(before, "notreset")

    reset = kd.prove(
        smt.ForAll([before, after], edge, smt.Not(released), cpu.state(after) == RESET),
        unfold=1,
    )

    rom = smt.Array("rom", Nibble, Byte)
    reference = smt.Const("reference", State)
    switches = smt.Const("switches", Nibble)
    instruction = rom[State.pc(reference)]
    successor = step(reference, instruction, switches)
    simulation = kd.prove(
        smt.ForAll(
            [before, after, rom, reference, switches],
            edge,
            released,
            cpu.signal(after, "notreset"),
            cpu.state(before) == reference,
            cpu.signal(before, "insn") == rom[cpu.signal(before, "pc")],
            cpu.signal(before, "inp") == switches,
            legal_opcode(instruction),
            cpu.state(after) == successor,
        ),
        unfold=1,
    )
    return reset, simulation


def compare_frontends(ebmc_cpu: CPU, yosys_cpu: CPU) -> tuple[kd.Proof, kd.Proof]:
    """Directly check the paired EBMC and Yosys transitions."""
    a, a_next = smt.Consts("ebmc_before ebmc_after", ebmc_cpu.frame_sort)
    b, b_next = smt.Consts("yosys_before yosys_after", yosys_cpu.frame_sort)
    frames = [a, a_next, b, b_next]
    edges = smt.And(ebmc_cpu.step(a, a_next), yosys_cpu.step(b, b_next))
    match_next = ebmc_cpu.state(a_next) == yosys_cpu.state(b_next)
    both_active = [ebmc_cpu.signal(a, "notreset"), yosys_cpu.signal(b, "notreset")]
    reset = kd.prove(
        smt.ForAll(frames, edges, *(smt.Not(s) for s in both_active), match_next),
        unfold=1,
    )
    running = kd.prove(
        smt.ForAll(
            frames,
            edges,
            *both_active,
            ebmc_cpu.signal(a_next, "notreset"),
            yosys_cpu.signal(b_next, "notreset"),
            ebmc_cpu.state(a) == yosys_cpu.state(b),
            ebmc_cpu.signal(a, "insn") == yosys_cpu.signal(b, "insn"),
            ebmc_cpu.signal(a, "inp") == yosys_cpu.signal(b, "inp"),
            legal_opcode(ebmc_cpu.signal(a, "insn")),
            match_next,
        ),
        unfold=1,
    )
    return reset, running


def check_counting_program(cpu: CPU, reset: kd.Proof, simulation: kd.Proof) -> None:
    """Run ADD B,1; OUT B; JMP 0 for two loops and prove the complete trace."""
    program = bytes([0x51, 0x90, 0xF0])
    expected = td4.run(program, [0] * 6)
    rom = smt.K(Nibble, Byte.cast(0))
    for address, insn in enumerate(program):
        rom = smt.Store(rom, address, insn)

    frames = [smt.Const(f"clock_{i}", cpu.frame_sort) for i in range(len(expected) + 1)]
    edges = [cpu.step(a, b) for a, b in pairwise(frames)]
    setup = [cpu.init(frames[0]), smt.Not(cpu.signal(frames[0], "notreset"))]
    setup.extend(cpu.signal(frame, "notreset") for frame in frames[1:])
    facts = [reset(*frames[:2])]
    for (before, after), state in zip(pairwise(frames[1:]), expected[:-1], strict=True):
        setup.extend(
            [
                cpu.signal(before, "insn") == rom[cpu.signal(before, "pc")],
                cpu.signal(before, "inp") == 0,
            ]
        )
        reference = concrete(state)
        instruction = rom[State.pc(reference)]
        facts.extend(
            [
                simulation(before, after, rom, reference, Nibble.cast(0)),
                legal_opcode.defn(instruction),
                step.defn(reference, instruction, Nibble.cast(0)),
            ]
        )
    states_match = smt.And(
        *(
            cpu.state(frame) == concrete(s)
            for frame, s in zip(frames[1:], expected, strict=True)
        )
    )
    kd.prove(smt.Implies(smt.And(*setup, *edges), states_match), by=facts)

    # A satisfiable run rules out a vacuous trace proof for this ROM.
    solver = smt.Solver()
    solver.add(kd.rewrite.unfold(smt.And(*setup, *edges)))
    if solver.check() != smt.sat:
        raise RuntimeError(f"{cpu.top} has no feasible counting trace")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=["ebmc", "yosys", "both"], default="ebmc")
    args = parser.parse_args()
    for filename, top, carry in DESIGNS:
        cpus = {}
        for name, load in [("ebmc", load_ebmc), ("yosys", load_yosys)]:
            if args.backend in (name, "both"):
                cpu = load(RTL / filename, top, carry)
                cpus[name] = cpu
                reset, simulation = prove_simulation(cpu)
                check_counting_program(cpu, reset, simulation)
                print(
                    f"{top} ({name}): reset and ROM-step simulation proved, counting trace checked"
                )
        if args.backend == "both":
            compare_frontends(cpus["ebmc"], cpus["yosys"])
            print(
                f"{top}: EBMC and Yosys agree on reset and documented instruction steps"
            )


if __name__ == "__main__":
    main()
