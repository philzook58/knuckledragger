"""The proofs run when the examples are imported."""

import doctest

import examples.reflect2.hack as hack
import examples.reflect2.td4 as td4


def test_td4():
    assert doctest.testmod(td4).failed == 0
    # MOV A, 8; ADD A, 8 carries, so JNC falls through to OUT 5
    program = [0x38, 0x08, 0xE0, 0xB5]
    assert td4.run(program, td4.RESET, 0, 4) == (0, 0, 4, 5, False)
    assert td4.run.agrees(program, td4.RESET, 0, 4)


def test_hack():
    assert doctest.testmod(hack).failed == 0
    # Words wrap in Python too
    add, x, y = hack.Word(0b000010), hack.Word(30000), hack.Word(10000)
    assert hack.alu(add, x, y) == 40000 - 2**16
    assert hack.alu.agrees(add, x, y)
