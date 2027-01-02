"""
The pipeline of `pipeline.py` runs the program as `rv32i.py` says.

Both keep a log: one `Report` for each instruction that is done. A cycle in which nothing leaves the pipeline adds nothing, so the
logs say nothing about time. The log is not in the hardware. It is a function of the run, and only the theorems have it.

To know what is proved, read `same_log` and `gets_on` at the end and the functions in them. The rest is checked by the kernel.
"""

from collections.abc import Callable

import kdrag as kd
from examples.hardware.hardware import follows, in_parts
from examples.hardware.pipeline import *
from examples.hardware.rv32i import mem, regs, step
from kdrag import smt
from kdrag.smt import And, ForAll, If, Implies, Not, Or

# ---- what is said about an instruction that is done ----


@dataclass(frozen=True)
class Report:
    pc: Word
    insn: Word
    a: Word  # what it read from rs1 and rs2
    b: Word
    next: Word  # the pc after it
    value: Word  # what goes to rd, or 0
    at: Word  # where a load or store goes, or 0
    mask: Word  # the bits that a store writes
    data: Word


@reflect
def says(r: Running) -> Report:
    """Only what is in the registers of the pipeline when the instruction leaves"""
    op, at = opcode(r.insn), r.a + imm(r.insn)
    store = op == STORE
    return Report(
        r.pc, r.insn, r.a, r.b, r.next, r.value if writes(r.insn) else 0, at if store or op == LOAD else 0,
        mask(r.insn, at) if store else 0, r.b << offset(at) if store else 0,
    )  # fmt: skip


@reflect
def should_say(rom: Mem, s: Arch) -> Report:
    """The next instruction of the program"""
    insn = rom(place(s.pc))
    a, b, op = s.regs(rs1(insn)), s.regs(rs2(insn)), opcode(insn)
    at, store = a + imm(insn), op == STORE
    return Report(
        s.pc, insn, a, b, step(rom, s).pc, step(rom, s).regs(rd(insn)) if writes(insn) else 0, at if store or op == LOAD else 0,
        mask(insn, at) if store else 0, b << offset(at) if store else 0,
    )  # fmt: skip


# ---- whole runs. `ready(i)`: does the memory answer in cycle `i`? ----

type When = Callable[[int], bool]


@reflect
def run(n: int, rom: Mem, ready: When, x: Machine) -> Machine:
    return x if n <= 0 else cycle(rom, run(n - 1, rom, ready, x), ready(n - 1))


@reflect
def log(n: int, rom: Mem, ready: When, x: Machine) -> list[Report]:
    """The pipeline after `n` cycles"""
    if n <= 0:
        return []
    before = log(n - 1, rom, ready, x)
    last = answers(rom, run(n - 1, rom, ready, x), ready(n - 1)).cpu
    return before + [says(last.r0)] if commits(last) else before


@reflect
def program(k: int, rom: Mem, s: Arch) -> Arch:
    return s if k <= 0 else step(rom, program(k - 1, rom, s))


@reflect
def program_log(k: int, rom: Mem, s: Arch) -> list[Report]:
    """The program after `k` instructions"""
    return [] if k <= 0 else program_log(k - 1, rom, s) + [should_say(rom, program(k - 1, rom, s))]


@reflect
def done(n: int, rom: Mem, ready: When, x: Machine) -> int:
    """How many instructions are done after `n` cycles"""
    if n <= 0:
        return 0
    before = done(n - 1, rom, ready, x)
    return before + 1 if commits(answers(rom, run(n - 1, rom, ready, x), ready(n - 1)).cpu) else before


# ---- what is true between the steps ----


@reflect
def running_ok(rom: Mem, m: Arch, r: Running) -> bool:
    """It has the right instruction and operands, and the right result if it is done"""
    value = loaded(r.insn, r.a + imm(r.insn), m.mem(place(r.a + imm(r.insn)))) if opcode(r.insn) == LOAD else result(r.insn, r.pc, r.a, r.b)
    ready = r.insn == rom(place(r.pc)) and r.a == m.regs(rs1(r.insn)) and r.b == m.regs(rs2(r.insn))
    good = not r.done or (r.value == value and r.next == next_pc(r.insn, r.pc, r.a, r.b))
    return not r.full or (ready and good and (not r.asked or (opcode(r.insn) == LOAD and not r.done)))


@reflect
def link(full: bool, now: bool, pc: Word, next_now: bool, next_pc: Word) -> bool:
    """If this one is of this epoch, then so is the next younger one, and it follows in memory"""
    return not full or not now or (next_now and pc + 4 == next_pc)


@reflect
def order_ok(s: Pipeline) -> bool:
    now = s.epoch
    f1, f1_now = (s.f1.pc, s.f1.epoch == now) if s.f1.full else (s.pc, True)
    f0, f0_now = (s.f0.pc, s.f0.epoch == now) if s.f0.full else (s.pc, True)
    r1, r1_now = (s.r1.pc, s.r1.epoch == now) if s.r1.full else (f0, f0_now)
    fetched = link(s.f1.full, s.f1.epoch == now, s.f1.pc, True, s.pc) and link(s.f0.full, s.f0.epoch == now, s.f0.pc, f1_now, f1)
    running = link(s.r1.full, s.r1.epoch == now, s.r1.pc, f0_now, f0) and link(s.r0.full, s.r0.epoch == now, s.r0.pc, r1_now, r1)
    return fetched and running and (s.f0.full or not s.f1.full) and (s.r0.full or not s.r1.full)


@reflect
def port_ok(s: Pipeline) -> bool:
    """The request is the one that somebody waits for"""
    f0, f1 = s.f0.full and not s.f0.here, s.f1.full and not s.f1.here
    r0, r1 = s.r0.full and s.r0.asked, s.r1.full and s.r1.asked
    fetch = (s.req.full and s.req.fetch and not s.req.store) == (f0 or f1)
    load = (s.req.full and not s.req.fetch and not s.req.store) == (r0 or r1)
    fetched = (not f0 or (s.req.at == s.f0.pc and not s.f1.full)) and (not f1 or s.req.at == s.f1.pc)
    loaded = (not r0 or (s.req.at == s.r0.a + imm(s.r0.insn) and not r1)) and (not r1 or s.req.at == s.r1.a + imm(s.r1.insn))
    return fetch and load and fetched and loaded and not (s.req.store and s.req.fetch)


@reflect
def hazards_ok(s: Pipeline) -> bool:
    """The younger one does not depend on the older one, by a register or by memory"""
    early = opcode(s.r1.insn) == LOAD and (s.r1.asked or s.r1.done)
    return not s.r1.full or (not conflict(s.r0, s.r1.insn) and not (early and s.r0.full and opcode(s.r0.insn) == STORE))


@reflect
def inv(rom: Mem, x: Machine) -> bool:
    s, m = x.cpu, view(x)
    f0, f1 = s.f0, s.f1
    fetched = (not f0.full or not f0.here or f0.insn == rom(place(f0.pc))) and (not f1.full or not f1.here or f1.insn == rom(place(f1.pc)))
    return fetched and running_ok(rom, m, s.r0) and running_ok(rom, m, s.r1) and order_ok(s) and port_ok(s) and hazards_ok(s)


# ---- each step does one instruction of the program, or nothing that it can see ----

rom, x, s = smt.Const("rom", smt.sort_of(Mem)), smt.Const("x", smt.sort_of(Machine)), smt.Const("s", smt.sort_of(Arch))
now, n, k = smt.Bool("now"), smt.Int("n"), smt.Int("k")
ready = smt.Const("ready", smt.sort_of(When))
insn, pc, a, b = smt.BitVecs("insn pc a b", 32)
STATE = [inv, view, after_store, running_ok, order_ok, link, port_ok, hazards_ok, conflict]
load_next = kd.prove(ForAll([insn, pc, a, b], opcode(insn) == LOAD, next_pc(insn, pc, a, b) == pc + 4), unfold=[next_pc])


def step_ok(after, sees, decls):
    """From a good state to a good state, and the program sees `sees`"""
    return in_parts(
        ForAll([rom, x, now], inv(rom, x), And(inv(rom, after), view(after) == sees)), [[d] for d in [*decls, *STATE, *STATE]],
        lambda rom, x, now: [load_next(r.insn, r.pc, r.a, r.b) for r in [x.cpu.r0, x.cpu.r1]])  # fmt: skip


same = view(x)
answers_ok = step_ok(answers(rom, x, now), same, [answers, answer, arrived])
retires_ok = step_ok(retires(x), If(commits(x.cpu), step(rom, same), same), [retires, retire, commits, step, set_reg])
executes_ok = step_ok(executes(x), same, [executes, execute])
asks_ok = step_ok(asks(x), same, [asks, ask, load])
dispatches_ok = step_ok(dispatches(x), same, [dispatches, dispatch])
fetches_ok = step_ok(fetches(x), same, [fetches, fetch])


def cycle_facts(rom, x, now):
    a = answers(rom, x, now)
    b = retires(a)
    c = executes(b)
    d = asks(c)
    return [cycle.defn(rom, x, now), answers_ok(rom, x, now), retires_ok(rom, a, now), executes_ok(rom, b, now), asks_ok(rom, c, now),
            dispatches_ok(rom, d, now), fetches_ok(rom, dispatches(d), now)]  # fmt: skip


after = cycle(rom, x, now)
commit = commits(answers(rom, x, now).cpu)
cycle_ok = follows(ForAll([rom, x, now], inv(rom, x),
    And(inv(rom, after), view(after) == If(commit, step(rom, same), same))), cycle_facts)  # fmt: skip
says_ok = in_parts(
    ForAll([rom, x], inv(rom, x), commits(x.cpu), says(x.cpu.r0) == should_say(rom, same)),
    [[d] for d in [says, should_say, commits, step, set_reg, *STATE]])  # fmt: skip

# ---- so the log is right after any number of cycles ----


def log_is(n, rom, ready, x):
    k = done(n, rom, ready, x)
    y = run(n, rom, ready, x)
    return And(inv(rom, y), view(y) == program(k, rom, view(x)), k >= 0, log(n, rom, ready, x) == program_log(k, rom, view(x)))


l = kd.Lemma(ForAll([rom, ready, x, n], inv(rom, x), n >= 0, log_is(n, rom, ready, x)))
_rom, _ready, _x, _n = l.fixes()
l.intros()
l.induct(_n, using=kd.int.induct_nat)
l.auto(by=[f.defn(0, _rom, _ready, _x) for f in [run, log, done]] + [f.defn(0, _rom, view(_x)) for f in [program, program_log]])
_i = l.fix()
_y, _k = run(_i, _rom, _ready, _x), done(_i, _rom, _ready, _x)
_z = answers(_rom, _y, _ready[_i])
l.auto(by=[f.defn(_i + 1, _rom, _ready, _x) for f in [run, log, done]] + [f.defn(_k + 1, _rom, view(_x)) for f in [program, program_log]]
       + [cycle_ok(_rom, _y, _ready[_i]), answers_ok(_rom, _y, _ready[_i]), says_ok(_rom, _z)])  # fmt: skip
log_ok = l.qed()

# ---- THE THEOREMS ----

on, first = power_on(regs, mem), smt.sort_of(Arch)(smt.BitVecVal(0, 32), regs, mem)
on_ok = in_parts(ForAll([rom, regs, mem], And(inv(rom, on), view(on) == first)), [[power_on], STATE, STATE, STATE])

same_log = follows(
    ForAll([rom, regs, mem, ready, n], n >= 0,
           log(n, rom, ready, on) == program_log(done(n, rom, ready, on), rom, first)),
    lambda rom, regs, mem, ready, n: [on_ok(rom, regs, mem), log_ok(rom, ready, power_on(regs, mem), n)])  # fmt: skip
"""
From power-on, for every program, memory and number of cycles, and whenever the memory answers:
the log of the pipeline is the log of the first instructions of the program, as many as are done.
"""


@reflect
def old(s: Pipeline, full: bool, epoch: bool) -> int:
    """Cycles to get rid of an instruction of the old epoch"""
    return 7 if full and epoch != s.epoch else 0


@reflect
def rank(s: Pipeline) -> int:
    """At most so many cycles until an instruction is done, if the memory always answers"""
    late = old(s, s.f0.full, s.f0.epoch) + old(s, s.f1.full, s.f1.epoch) + old(s, s.r0.full, s.r0.epoch) + old(s, s.r1.full, s.r1.epoch)
    if s.r0.full:
        return late + (1 if s.r0.done else 3 if opcode(s.r0.insn) == LOAD and not s.r0.asked else 2)
    return late + (4 if s.f0.full and s.f0.here else 5 if s.f0.full else 6)


def less(x, now, commit, after):
    """An instruction is done, or `rank` goes down. While the memory does not answer, it may stay"""
    return And(rank(x.cpu) >= 0, Or(commit, rank(after.cpu) < If(now, rank(x.cpu), rank(x.cpu) + 1)))


rank_ok = in_parts(
    ForAll([rom, x, now], inv(rom, x), less(x, now, commit, after)),
    [[d] for d in [rank, old, cycle, fetches, dispatches, asks, executes, retires, answers, fetch, dispatch, ask, load, execute, retire, commits,
                   answer, arrived, *STATE, *STATE]])  # fmt: skip

at_n, at_next = run(n, rom, ready, on), run(n + 1, rom, ready, on)
one_more = done(n + 1, rom, ready, on) == done(n, rom, ready, on) + 1
gets_on = follows(
    ForAll([rom, regs, mem, ready, n], n >= 0, less(at_n, ready[n], one_more, at_next)),
    lambda rom, regs, mem, ready, n: [
        on_ok(rom, regs, mem), log_ok(rom, ready, power_on(regs, mem), n), rank_ok(rom, run(n, rom, ready, power_on(regs, mem)), ready[n]),
        run.defn(n + 1, rom, ready, power_on(regs, mem)), done.defn(n + 1, rom, ready, power_on(regs, mem))])  # fmt: skip
"""
It does not hang: in each cycle after power-on an instruction is done, or `rank` goes down, or the memory does not answer.
`same_log` alone is also true for a CPU that does nothing.
"""

# ---- and the module that is printed is this `cycle` ----

word, value1, value2 = smt.BitVecs("word value1 value2", 32)
both = riscv.term(x.cpu, now, word, value1, value2)
ports, next_cpu = [both.sort().accessor(0, i)(both) for i in range(2)]
req = x.cpu.req

next_to_memory = in_parts(
    ForAll([rom, x, now, word, value1, value2],
           word == If(req.fetch, rom[place(req.at)], x.mem[place(req.at)]),
           value1 == x.regs[ports.read1], value2 == x.regs[ports.read2],
           And(after.cpu == next_cpu,
               after.regs == If(ports.write, set_reg(x.regs, ports.dest, ports.value), x.regs),
               after.mem == If(now, after_store(req, x.mem), x.mem))),
    [[d] for d in [riscv, cycle, fetches, dispatches, asks, executes, retires, answers, set_reg]])  # fmt: skip
"""`riscv` does `cycle`, if the memory and the registers outside give it the right words and do what its ports say."""
