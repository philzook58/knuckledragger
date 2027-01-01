"""
Numbers 0, 1, 2, ... go through two one-place fifos and are added up.

    source -> a -> b -> total

There are three steps. A step that can not run now does nothing.
A cycle, all that happens between two ticks of the clock, is some steps one after the other.
Each step is proved once, and then any cycle made of them is right.
"""

from kdrag.all import *

from examples.hardware.hardware import Module, follows, read_back, verilog

Byte = smt.BitVecSort(8)
Fifo = kd.Struct("Fifo", ("full", smt.BoolSort()), ("data", Byte))
Top = kd.Struct("Top", ("n", Byte), ("a", Fifo), ("b", Fifo), ("total", Byte))
s, s1, after_pop, after_move = smt.Consts("s s1 after_pop after_move", Top)

# ---- the steps ----

pushed = s._replace(n=s.n + 1, a=Fifo(True, s.n))
moved = s._replace(a=Fifo(False, s.a.data), b=s.a)
popped = s._replace(b=Fifo(False, s.b.data), total=s.total + s.b.data)

push = kd.define("push", [s], If(s.a.full, s, pushed))
move = kd.define("move", [s], If(And(s.a.full, Not(s.b.full)), moved, s))
pop = kd.define("pop", [s], If(s.b.full, popped, s))

# ---- the spec has no fifos ----

Sum = kd.Struct("Sum", ("next", Byte), ("total", Byte))
v = smt.Const("v", Sum)
spec = kd.define("spec", [v], Sum(v.next + 1, v.total + v.next))


def count(full):
    return If(full, smt.BitVecVal(1, 8), smt.BitVecVal(0, 8))


view = kd.define("view", [s], Sum(s.n - count(s.a.full) - count(s.b.full), s.total))
inv = kd.define(
    "inv",
    [s],
    And(
        Implies(s.a.full, s.a.data == s.n - 1),
        Implies(s.b.full, s.b.data == view(s).next),
    ),
)

# ---- each step does one step of the spec, or nothing that the spec can see ----


def about(step, *claims):
    return kd.prove(
        ForAll([s], inv(s), And(inv(step(s)), *claims)),
        unfold=[step, inv, view, spec],
        by=[view.defn],
    )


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

cycle = kd.define("cycle", [s], push(move(pop(s))))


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

# ---- the hardware is the same cycle, with a name for the wires after each step ----

out = smt.BitVec("out", 8)
fifos = kd.define("fifos", [out, s, s1], smt.Exists([after_pop, after_move], And(
    out == s.total,
    after_pop == pop(s),
    after_move == move(after_pop),
    s1 == push(after_move))))  # fmt: skip
fifos_ok = kd.prove(
    ForAll([out, s, s1], fifos(out, s, s1) == And(out == s.total, s1 == cycle(s))),
    by=[fifos.defn, cycle.defn],
)

empty = Fifo(False, smt.BitVecVal(0, 8))
start = Top(smt.BitVecVal(0, 8), empty, empty, smt.BitVecVal(0, 8))
starts_ok = kd.prove(inv(start), unfold=[inv])

FIFOS = Module(fifos, [], [out], s, s1, start)

if __name__ == "__main__":
    print(cycle_ok)
    print(verilog(FIFOS))
    print(read_back(FIFOS))
