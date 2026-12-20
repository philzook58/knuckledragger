"""Replay the TD4 program against both RTL implementations in Icarus."""

import argparse
import os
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


def main() -> None:
    from cocotb_tools.runner import get_results, get_runner

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--replay",
        nargs=2,
        metavar=("ROM_HEX", "SWITCH_HEX"),
        default=("5190f0", "000000"),
    )
    args = parser.parse_args()
    rom, switches = args.replay
    td4.run(bytes.fromhex(rom), [int(word, 16) for word in switches])

    with TemporaryDirectory() as temporary:
        build = Path(temporary)
        runner = get_runner("icarus")
        sources = [RTL / file for file, _, _ in DESIGNS]
        sources.append(Path(__file__).with_name("sim_top.sv").resolve())
        runner.build(sources=sources, hdl_toplevel="td4_sim", build_dir=build)
        log = build / "sim.log"
        results = runner.test(
            hdl_toplevel="td4_sim",
            test_module=Path(__file__).stem,
            extra_env={"TD4_ROM": rom, "TD4_SWITCHES": switches},
            log_file=log,
        )
        if get_results(results) != (1, 0):
            raise AssertionError(log.read_text(encoding="utf-8"))
    print(f"Icarus: both TD4 designs matched Python for {len(switches)} steps")


if __name__ == "__main__":
    main()
