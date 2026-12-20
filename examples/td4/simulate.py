"""Compare TD4 RTL and optional Yosys Wasm against the Python interpreter."""

import argparse
import os
from collections.abc import Callable
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory

import cocotb
import td4
from cocotb.triggers import ReadOnly, Timer
from rtl import DESIGNS, RTL


def check_state(dut, expected: td4.State, where: str) -> None:
    for port in (dut.behavioral, dut.chips):
        value = port.value
        assert value.is_resolvable, f"{port._name} at {where}: {value} contains X/Z"
        bits = int(value)
        actual = td4.State(
            *(td4.nibble(bits >> shift) for shift in (13, 9, 5, 1)),
            carry=bool(bits & 1),
        )
        assert actual == expected, f"{port._name} at {where}: {actual} != {expected}"


async def reset(dut, where: str) -> None:
    # Check the asynchronous reset with the clock held low.
    dut.clk.value = 0
    dut.notreset.value = 1
    await Timer(5, "ns")
    dut.notreset.value = 0
    await Timer(5, "ns")
    await ReadOnly()
    check_state(dut, td4.State(), where)
    await Timer(5, "ns")
    dut.notreset.value = 1
    await Timer(5, "ns")
    await ReadOnly()
    check_state(dut, td4.State(), f"{where}, after release")
    await Timer(5, "ns")


@cocotb.test()
async def compare_program(dut) -> None:
    rom = bytes.fromhex(os.environ["TD4_ROM"])
    switches = [int(word, 16) for word in os.environ["TD4_SWITCHES"]]
    expected = td4.run(rom, switches)

    dut.insn.value = 0
    dut.inp.value = 0
    await reset(dut, "initial reset")
    for cycle, inp in enumerate(switches):
        # Both DUT PCs have already been checked against this fetch address.
        pc = expected[cycle].pc
        insn = rom[pc]
        dut.clk.value = 0
        dut.insn.value = insn
        dut.inp.value = inp
        await Timer(5, "ns")
        dut.clk.value = 1
        await Timer(5, "ns")
        await ReadOnly()
        check_state(
            dut,
            expected[cycle + 1],
            f"cycle {cycle} pc={pc:x} insn={insn:02x} inp={inp:x}",
        )
        await Timer(5, "ns")
    await reset(dut, "reset after execution")


def load_wasm(directory: Path) -> list[tuple[str, Callable[[int, int, int, int], int]]]:
    import wasmtime

    from kdrag.contrib.wasm import new_engine

    engine = new_engine()
    steps = []
    for _, top, _ in DESIGNS:
        store = wasmtime.Store(engine)
        store.set_epoch_deadline(1)
        module = wasmtime.Module.from_file(engine, directory / f"{top}.wasm")
        step = wasmtime.Instance(store, module, []).exports(store)["main"]
        steps.append((top, partial(step, store)))
    return steps


def run(args: argparse.Namespace, dest: Path) -> None:
    try:
        from cocotb_tools.runner import get_results, get_runner
    except ModuleNotFoundError:
        from cocotb.runner import get_results, get_runner

    sources = [RTL / file for file, _, _ in DESIGNS]
    sources.append(Path(__file__).with_name("sim_top.sv").resolve())
    simulators = ("icarus", "verilator") if args.sim == "both" else (args.sim,)
    runners = {}
    for sim in simulators:
        runner = get_runner(sim)
        # Keep the notebook RTL intact and show its width and case warnings.
        runner.build(
            sources=sources,
            hdl_toplevel="td4_sim",
            build_dir=dest / sim,
            build_args=["-Wno-fatal"] if sim == "verilator" else [],
        )
        runners[sim] = runner

    wasm_steps = load_wasm(args.wasm_dir) if args.wasm_dir else []
    count, cycles = 0, 0

    def check(rom: bytes, switches: list[int]) -> None:
        nonlocal count, cycles
        switch_hex = "".join(f"{word:x}" for word in switches)
        for sim, runner in runners.items():
            log = dest / sim / "sim.log"
            results = runner.test(
                hdl_toplevel="td4_sim",
                test_module=Path(__file__).stem,
                extra_env={"TD4_ROM": rom.hex(), "TD4_SWITCHES": switch_hex},
                log_file=log,
            )
            if get_results(results) != (1, 0):
                raise AssertionError(
                    f"{sim} failure. Replay with --replay {rom.hex()} {switch_hex}\n"
                    + log.read_text(encoding="utf-8")
                )
        if wasm_steps:
            from wasm import check_program

            for top, step in wasm_steps:
                try:
                    check_program(step, 17, rom, switches)
                except RuntimeError as error:
                    raise AssertionError(
                        f"{top} Wasm failure. Replay with --replay {rom.hex()} {switch_hex}"
                    ) from error
        count += 1
        cycles += len(switches)

    if args.replay:
        rom, switches = args.replay
        check(bytes.fromhex(rom), [int(word, 16) for word in switches])
    else:
        from hypothesis import example, given, seed, settings
        from hypothesis import strategies as st

        instructions = st.sampled_from([i for i in range(256) if td4.legal_opcode(i)])
        roms = st.lists(instructions, min_size=16, max_size=16).map(bytes)
        inputs = st.lists(st.integers(0, 15), min_size=1, max_size=64)

        @settings(max_examples=args.examples, deadline=None)
        @given(roms, inputs)
        @example(bytes.fromhex("51 90 f0"), [0] * 16)
        @example(bytes.fromhex("e2 b9 7f 51 e6 b3 b9"), [0] * 5)
        @example(bytes.fromhex("2f6f 9f"), [1, 15, 0])
        @example(bytes(16), [0] * 17)
        def generated(rom: bytes, switches: list[int]) -> None:
            check(rom, switches)

        campaign = generated if args.seed is None else seed(args.seed)(generated)
        campaign()

    models = "Python and Yosys Wasm" if wasm_steps else "Python"
    print(
        f"{', '.join(simulators)}: both RTLs matched {models} "
        f"on {count} programs, {cycles} cycles"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--sim", choices=["icarus", "verilator", "both"], default="icarus"
    )
    parser.add_argument("--examples", type=int, default=40)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--replay", nargs=2, metavar=("ROM_HEX", "SWITCH_HEX"))
    parser.add_argument("--wasm-dir", type=Path, help="modules emitted by wasm.py")
    args = parser.parse_args()
    with TemporaryDirectory() as temporary:
        run(args, Path(temporary))


if __name__ == "__main__":
    main()
