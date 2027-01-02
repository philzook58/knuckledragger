"""
Numbers 0, 1, 2, ... go through two one-place fifos and are added up.

    source -> a -> b -> total

There are three steps. A step that can not run now does nothing.
A cycle, all that happens between two ticks of the clock, is some steps one after the other.
Each step is proved once, and then any cycle made of them is right.
"""

from dataclasses import dataclass, replace
from typing import Annotated

from examples.hardware.hardware import (
    Module,
    follows,
    implements,
    reflect_yosys,
    verilog,
)

import kdrag as kd
from kdrag import smt
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import And, ForAll, If, Not, Or

type Byte = Annotated[int, smt.BitVecSort(8)]


@dataclass(frozen=True)
class Fifo:
    full: bool
    data: Byte


@dataclass(frozen=True)
class Top:
    n: Byte
    a: Fifo
    b: Fifo
    total: Byte


# ---- the steps ----


@reflect
def push(s: Top) -> Top:
    if s.a.full:
        return s
    return replace(s, n=s.n + 1, a=Fifo(True, s.n))


@reflect
def move(s: Top) -> Top:
    if s.b.full or not s.a.full:
        return s
    return replace(s, a=replace(s.a, full=False), b=s.a)


@reflect
def pop(s: Top) -> Top:
    if not s.b.full:
        return s
    return replace(s, b=replace(s.b, full=False), total=s.total + s.b.data)


@reflect
def cycle(s: Top) -> Top:
    return push(move(pop(s)))


# ---- the spec has no fifos ----


@dataclass(frozen=True)
class Sum:
    next: Byte
    total: Byte


@reflect
def spec(v: Sum) -> Sum:
    return Sum(v.next + 1, v.total + v.next)


@reflect
def view(s: Top) -> Sum:
    """The numbers in the fifos do not count yet."""
    next = s.n
    if s.a.full:
        next = next - 1
    if s.b.full:
        next = next - 1
    return Sum(next, s.total)


@reflect
def inv(s: Top) -> bool:
    a_ok = not s.a.full or s.a.data == s.n - 1
    b_ok = not s.b.full or s.b.data == view(s).next
    return a_ok and b_ok


# ---- each step does one step of the spec, or nothing that the spec can see ----

s = smt.Const("s", smt.sort_of(Top))


def about(step, *claims):
    return kd.prove(ForAll([s], inv(s), And(inv(step(s)), *claims)), unfold=2)


push_ok = about(push, view(push(s)) == view(s), push(s).a.full, push(s).b == s.b)
move_ok = about(
    move, view(move(s)) == view(s), move(s).b.full == Or(s.a.full, s.b.full)
)
pop_ok = about(
    pop,
    view(pop(s)) == If(s.b.full, spec(view(s)), view(s)),
    pop(s).a == s.a,
    Not(pop(s).b.full),
)

# ---- a cycle, proved without opening the steps ----


def facts(s):
    return [cycle.defn(s), pop_ok(s), move_ok(pop(s)), push_ok(move(pop(s)))]


cycle_ok = follows(
    ForAll(
        [s],
        inv(s),
        And(inv(cycle(s)), view(cycle(s)) == If(s.b.full, spec(view(s)), view(s))),
    ),
    facts,
)
keeps_going = follows(
    ForAll([s], inv(s), s.a.full, And(cycle(s).a.full, cycle(s).b.full)), facts
)

# ---- the hardware ----


@dataclass(frozen=True)
class FifoOut:
    out: Byte


@reflect
def fifos(s: Top) -> tuple[FifoOut, Top]:
    return FifoOut(s.total), cycle(s)


START = Top(0, Fifo(False, 0), Fifo(False, 0), 0)
FIFOS = Module(fifos, START)

if __name__ == "__main__":
    state = START
    for _ in range(8):  # the steps are also plain Python
        state = cycle(state)
        print(state.total, end=" ")
    print()
    text = verilog(FIFOS)
    print(text)
    print(cycle_ok)
    implements(reflect_yosys(FIFOS, text), FIFOS)
