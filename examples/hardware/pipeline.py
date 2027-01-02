"""
A RISC-V CPU with a pipeline, after Fife in "Learn RISC-V CPU Implementation and BSV" by Rishiyur Nikhil.

    fetch -> f0, f1 -> dispatch -> r0, r1 -> retire

- `fetch` guesses that the next instruction is the next one in memory. After a wrong guess `retire` starts a new epoch,
  and what is left of the old epoch is thrown away when it gets to the end.
- `dispatch` reads the registers. It waits while an older instruction is going to write one of them.
- `execute` and the memory finish in any order. `retire` takes the oldest.
- Fetch, load and store share one port to memory, which answers when it likes.

It is smaller than Fife: no traps, no store buffer, and no forwarding of results.
"""

from dataclasses import dataclass, replace

from examples.hardware.hardware import Module
from examples.hardware.rv32i import (
    LOAD, STORE, Arch, Mem, Reg, Regs, Word, imm, loaded, mask, next_pc, offset, opcode, place, rd, result, rs1, rs2, set_reg, stored,
    writes,
)  # fmt: skip

from kdrag.contrib.reflect2 import reflect


@dataclass(frozen=True)
class Fetched:
    full: bool
    epoch: bool
    pc: Word
    here: bool  # did the memory answer?
    insn: Word


@dataclass(frozen=True)
class Running:
    full: bool
    epoch: bool
    pc: Word
    insn: Word
    a: Word
    b: Word
    asked: bool  # a load that is waiting for memory
    done: bool
    value: Word
    next: Word


@dataclass(frozen=True)
class Request:
    full: bool
    fetch: bool
    store: bool  # a load if it is none of the two
    at: Word
    mask: Word
    data: Word


@dataclass(frozen=True)
class Pipeline:
    pc: Word
    epoch: bool
    f0: Fetched
    f1: Fetched
    r0: Running  # the oldest
    r1: Running
    req: Request


# ---- the steps. A step that can not run now does nothing ----


@reflect
def arrived(r: Running, word: Word) -> Running:
    value = loaded(r.insn, r.a + imm(r.insn), word)
    return replace(r, asked=False, done=True, value=value, next=r.pc + 4)


@reflect
def answer(s: Pipeline, ready: bool, word: Word) -> Pipeline:
    """The memory answers the request"""
    if not s.req.full or not ready:
        return s
    s = replace(s, req=replace(s.req, full=False))
    if s.req.store:
        return s
    if s.req.fetch and not s.f0.here:
        return replace(s, f0=replace(s.f0, here=True, insn=word))
    if s.req.fetch:
        return replace(s, f1=replace(s.f1, here=True, insn=word))
    if s.r0.asked:
        return replace(s, r0=arrived(s.r0, word))
    return replace(s, r1=arrived(s.r1, word))


@reflect
def commits(s: Pipeline) -> bool:
    """Does `retire` do an instruction of the program now?"""
    waits = opcode(s.r0.insn) == STORE and s.req.full
    return s.r0.full and s.r0.done and s.r0.epoch == s.epoch and not waits


@reflect
def retire(s: Pipeline) -> Pipeline:
    """The oldest instruction leaves"""
    old = s.r0
    popped = replace(s, r0=s.r1, r1=replace(s.r1, full=False))
    if old.full and old.done and old.epoch != s.epoch:
        return popped
    if not commits(s):
        return s
    s = popped
    if opcode(old.insn) == STORE:
        at = old.a + imm(old.insn)
        s = replace(s, req=Request(True, False, True, at, mask(old.insn, at), old.b << offset(at)))
    if old.next != old.pc + 4:
        s = replace(s, pc=old.next, epoch=not s.epoch)
    return s


@reflect
def execute(s: Pipeline) -> Pipeline:
    """All but loads. It may overtake a load"""
    first = s.r0.full and not s.r0.done and opcode(s.r0.insn) != LOAD
    second = s.r1.full and not s.r1.done and opcode(s.r1.insn) != LOAD
    r = s.r0 if first else s.r1  # choose first, so that there is one ALU
    r = replace(r, done=True, value=result(r.insn, r.pc, r.a, r.b), next=next_pc(r.insn, r.pc, r.a, r.b))
    if first:
        return replace(s, r0=r)
    return replace(s, r1=r) if second else s


@reflect
def load(r: Running) -> Request:
    return Request(True, False, False, r.a + imm(r.insn), 0, 0)


@reflect
def ask(s: Pipeline) -> Pipeline:
    """A load goes to memory, but not before an older store"""
    if s.req.full:
        return s
    if s.r0.full and not s.r0.done and opcode(s.r0.insn) == LOAD:
        return replace(s, r0=replace(s.r0, asked=True), req=load(s.r0))
    if s.r1.full and not s.r1.done and opcode(s.r1.insn) == LOAD and not (s.r0.full and opcode(s.r0.insn) == STORE):
        return replace(s, r1=replace(s.r1, asked=True), req=load(s.r1))
    return s


@reflect
def conflict(old: Running, insn: Word) -> bool:
    """Does the older instruction write a register that this one reads?"""
    return old.full and writes(old.insn) and (rd(old.insn) == rs1(insn) or rd(old.insn) == rs2(insn))


@reflect
def dispatch(s: Pipeline, a: Word, b: Word) -> Pipeline:
    f = s.f0
    if not f.full or not f.here or s.r1.full or conflict(s.r0, f.insn):
        return s
    s = replace(s, f0=s.f1, f1=replace(s.f1, full=False))
    new = Running(True, f.epoch, f.pc, f.insn, a, b, False, False, 0, 0)
    return replace(s, r1=new) if s.r0.full else replace(s, r0=new)


@reflect
def fetch(s: Pipeline) -> Pipeline:
    if s.req.full or s.f1.full:
        return s
    new = Fetched(True, s.epoch, s.pc, False, 0)
    s = replace(s, pc=s.pc + 4, req=Request(True, True, False, s.pc, 0, 0))
    return replace(s, f1=new) if s.f0.full else replace(s, f0=new)


# ---- the same steps next to registers and memory ----


@dataclass(frozen=True)
class Machine:
    cpu: Pipeline
    regs: Regs
    mem: Mem


@reflect
def after_store(req: Request, mem: Mem) -> Mem:
    return stored(mem, req.at, req.mask, req.data) if req.full and req.store else mem


@reflect
def answers(rom: Mem, x: Machine, ready: bool) -> Machine:
    req = x.cpu.req
    word = rom(place(req.at)) if req.fetch else x.mem(place(req.at))
    return Machine(answer(x.cpu, ready, word), x.regs, after_store(req, x.mem) if ready else x.mem)


@reflect
def retires(x: Machine) -> Machine:
    old = x.cpu.r0
    regs = set_reg(x.regs, rd(old.insn), old.value) if commits(x.cpu) and writes(old.insn) else x.regs
    return Machine(retire(x.cpu), regs, x.mem)


@reflect
def executes(x: Machine) -> Machine:
    return replace(x, cpu=execute(x.cpu))


@reflect
def asks(x: Machine) -> Machine:
    return replace(x, cpu=ask(x.cpu))


@reflect
def dispatches(x: Machine) -> Machine:
    insn = x.cpu.f0.insn
    return replace(x, cpu=dispatch(x.cpu, x.regs(rs1(insn)), x.regs(rs2(insn))))


@reflect
def fetches(x: Machine) -> Machine:
    return replace(x, cpu=fetch(x.cpu))


@reflect
def cycle(rom: Mem, x: Machine, ready: bool) -> Machine:
    return fetches(dispatches(asks(executes(retires(answers(rom, x, ready))))))


# ---- the hardware. Registers and memory are outside ----


@dataclass(frozen=True)
class Ports:
    ask: bool  # the request to memory after this cycle
    fetch: bool
    store: bool
    at: Word
    mask: Word
    data: Word
    read1: Reg
    read2: Reg
    write: bool
    dest: Reg
    value: Word


@reflect
def riscv(s: Pipeline, ready: bool, word: Word, value1: Word, value2: Word) -> tuple[Ports, Pipeline]:
    s = answer(s, ready, word)
    old = s.r0
    write, dest = commits(s) and writes(old.insn), rd(old.insn)
    s = ask(execute(retire(s)))
    read1, read2 = rs1(s.f0.insn), rs2(s.f0.insn)
    # the register may be written in this very cycle
    a = old.value if write and dest == read1 else value1
    b = old.value if write and dest == read2 else value2
    s = fetch(dispatch(s, a, b))
    q = s.req
    return Ports(q.full, q.fetch, q.store, q.at, q.mask, q.data, read1, read2, write, dest, old.value), s


_f = Fetched(False, False, 0, False, 0)
_r = Running(False, False, 0, 0, 0, 0, False, False, 0, 0)
START = Pipeline(0, False, _f, _f, _r, _r, Request(False, False, False, 0, 0, 0))
RISCV = Module(riscv, START)


@reflect
def power_on(regs: Regs, mem: Mem) -> Machine:
    f = Fetched(False, False, 0, False, 0)
    r = Running(False, False, 0, 0, 0, 0, False, False, 0, 0)
    return Machine(Pipeline(0, False, f, f, r, r, Request(False, False, False, 0, 0, 0)), regs, mem)


# ---- what the program sees ----


@reflect
def view(x: Machine) -> Arch:
    """The oldest instruction of this epoch is the next one of the program"""
    s = x.cpu
    pc = s.pc
    if s.f1.full and s.f1.epoch == s.epoch:
        pc = s.f1.pc
    if s.f0.full and s.f0.epoch == s.epoch:
        pc = s.f0.pc
    if s.r1.full and s.r1.epoch == s.epoch:
        pc = s.r1.pc
    if s.r0.full and s.r0.epoch == s.epoch:
        pc = s.r0.pc
    return Arch(pc, x.regs, after_store(s.req, x.mem))
