"""Compile the Yosys TD4 transition functions to WebAssembly and run programs."""

import argparse
from collections.abc import Callable
from pathlib import Path

import td4
import wasmtime
from rtl import DESIGNS, RTL

from kdrag import smt
from kdrag.contrib import yosys
from kdrag.contrib.wasm import WasmFunction


def fields(sort: smt.DatatypeSortRef) -> list[smt.FuncDeclRef]:
    return [sort.accessor(0, i) for i in range(sort.constructor(0).arity())]


def compile_step(model: yosys.VerilogModule, top: str) -> tuple[WasmFunction, int]:
    """Compile one sampled step with a packed, scalar Wasm interface."""
    registers = fields(model.state_sort)
    widths = [field.range().size() for field in registers]
    state_width = sum(widths)
    packed = smt.BitVec("packed_state", state_width)
    insn = smt.BitVec("insn", 8)
    switches = smt.BitVec("switches", 4)
    released = smt.BitVec("notreset", 1)

    slots = []
    upper = state_width
    for width in widths:
        lower = upper - width
        slots.append(smt.Extract(upper - 1, lower, packed))
        upper = lower
    state = model.state_sort.constructor(0)(*slots)

    def inputs(reset_level: smt.BitVecRef) -> smt.DatatypeRef:
        pins = {
            "clk": smt.BitVecVal(0, 1),  # formalff advances one sampled clock per call
            "insn": insn,
            "inp": switches,
            "notreset": reset_level,
        }
        return model.input_sort.constructor(0)(
            *(
                pins[field.name().removeprefix(f"{top}_Inputs_")]
                for field in fields(model.input_sort)
            )
        )

    updated = model.trans_fun(inputs(released), state).second
    # Functional outputs are from the supplied state. Observe the updated
    # registers with reset released, as at the start of the next instruction.
    observed = model.trans_fun(inputs(smt.BitVecVal(1, 1)), updated).first
    ports = {
        field.name().removeprefix(f"{top}_Outputs_"): field(observed)
        for field in fields(model.output_sort)
    }
    result = smt.Concat(
        *(ports[name] for name in ("A", "B", "pc", "outp")),
        *(field(updated) for field in registers),
    )
    return WasmFunction([packed, insn, switches, released], result), state_width


def check_program(
    step: Callable[[int, int, int, int], int],
    state_width: int,
    program: bytes,
    switches: list[int],
) -> None:
    expected = td4.run(program, switches)
    mask = (1 << state_width) - 1
    packed = step(mask, 0, 0, 0)  # Reset from nonzero raw state.

    for frame, reference in enumerate(expected):
        visible = packed >> state_width
        actual = tuple((visible >> shift) & 0xF for shift in (12, 8, 4, 0))
        wanted = (reference.a, reference.b, reference.pc, reference.out)
        if actual != wanted:
            raise RuntimeError(f"TD4 mismatch at frame {frame}: {actual} != {wanted}")
        if frame < len(switches):
            pc = actual[2]
            packed = step(packed & mask, program[pc], switches[frame], 1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, help="also save the Wasm modules")
    args = parser.parse_args()
    for filename, top, _ in DESIGNS:
        model = yosys.VerilogModule.from_file(top, RTL / filename)
        step, state_width = compile_step(model, top)
        check_program(step, state_width, bytes([0x51, 0x90, 0xF0]), [0] * 6)
        # Overflow B, then check that JNC falls through and outputs 3.
        check_program(step, state_width, bytes([0x7F, 0x51, 0xE4, 0xB3, 0xB9]), [0] * 4)
        print(f"{top}: counting and carry/jump traces matched Python in Wasmtime")
        if args.output_dir is not None:
            args.output_dir.mkdir(parents=True, exist_ok=True)
            (args.output_dir / f"{top}.wasm").write_bytes(wasmtime.wat2wasm(step.wat))


if __name__ == "__main__":
    main()
