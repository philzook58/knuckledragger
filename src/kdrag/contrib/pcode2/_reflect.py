"""Build a Program: decode reachable code, define the state, instructions and blocks."""

from __future__ import annotations

from collections.abc import Iterable, Mapping

import kdrag as kd
from kdrag import smt

from . import Block, Instruction, Program, UnsupportedPcode, abi
from ._lift import as_bv, PathValues, Lifter, conjoin, merge_paths, pretty_op


def build(
    code: bytes | Mapping[int, bytes],
    langid: str,
    entries: Iterable[int | str],
    base: int,
    name: str,
    registers: Iterable[str],
    symbols: Mapping[str, int],
) -> Program:
    """See ``reflect``."""
    image = {base: code} if isinstance(code, bytes) else dict(code)
    registers = tuple(registers)
    symbols = dict(symbols)
    entries = [symbols[e] if isinstance(e, str) else e for e in entries]
    key = (
        tuple(sorted(image.items())),
        langid,
        tuple(entries),
        registers,
        tuple(sorted(symbols.items())),
    )
    if name in _reflected:
        old_key, program = _reflected[name]
        if old_key != key:
            raise ValueError(f"{name!r} already names a different reflected program")
        return program
    lifter = Lifter(langid, image)

    # Decode everything reachable, and find the registers it uses.
    # The calling convention's registers get fields, so contracts can name them.
    # A field is a whole register: an extra name such as EAX becomes RAX.
    extra = set()
    for reg in registers:
        v = lifter.ctx.registers.get(reg)
        if v is None:
            raise KeyError(f"{langid} has no register {reg}")
        extra.add(lifter.canonical(v.offset, v.size)[0])
    abi_regs = abi.registers(langid)
    decoded, todo, used = {}, list(entries), {lifter.pc_name, *extra, *abi_regs}
    # For errors: the instruction an address was first reached from.
    reached_from: dict[int, int] = {}
    while todo:
        addr = todo.pop()
        if addr in decoded:
            continue
        try:
            text, length, ops = lifter.translate(addr)
        except UnsupportedPcode as e:
            if addr not in reached_from:
                raise
            src = reached_from[addr]
            raise UnsupportedPcode(
                f"{e}, reached from {src:#x}: {decoded[src][0]}"
            ) from e
        flow = lifter.scan(addr, ops)
        decoded[addr] = (text, length, ops, flow)
        used |= flow.registers
        returns_here = flow.falls_through or flow.call
        succ = [*flow.targets, *([addr + length] if returns_here else [])]
        succ = [a for a in succ if any(b <= a < b + len(d) for b, d in image.items())]
        for a in succ:
            reached_from.setdefault(a, addr)
        todo.extend(succ)
    for reg in used:
        if reg not in lifter.ctx.registers:
            raise KeyError(f"{langid} has no register {reg}")

    # The state: whole registers in register-file order, then memory.
    regs = sorted(used, key=lambda n: (lifter.ctx.registers[n].offset, n))
    fields = [(n, smt.BitVecSort(8 * lifter.ctx.registers[n].size)) for n in regs]
    mem_sort = smt.ArraySort(smt.BitVecSort(lifter.addr_bits), smt.BitVecSort(8))
    State = kd.Struct(f"{name}.State", *fields, ("mem", mem_sort))
    accessors = {
        State.accessor(0, i).name(): State.accessor(0, i)
        for i in range(len(fields) + 1)
    }
    mem = accessors.pop("mem")
    pc = accessors[lifter.pc_name]
    if pc.range().size() != lifter.addr_bits:
        raise UnsupportedPcode(f"{lifter.pc_name} is not {lifter.addr_bits} bits wide")
    s = smt.Const("s", State)
    # The fields of s, built once: every instruction starts from them.
    fields_s = {n: f(s) for n, f in accessors.items()}
    mem_s = mem(s)
    register_bits = {n: f.range().size() for n, f in accessors.items()}
    state_constructor = State.constructor(0)

    instructions = {}
    for addr, (text, length, ops, flow) in sorted(decoded.items()):
        env = PathValues(dict(fields_s), {}, mem_s)
        # SLEIGH reads the PC register as the address of the current instruction.
        env.regs[lifter.pc_name] = smt.BitVecVal(addr, lifter.addr_bits)
        exits, faults = lifter.execute(addr, length, ops, env)
        body = s  # When every path faults, the result is irrelevant.
        writes = set()
        if exits:
            _, final = merge_paths([(c, e) for c, e, _ in exits])
            next_pc = exits[-1][2]
            for c, _, p in reversed(exits[:-1]):
                next_pc = p if p.eq(next_pc) else smt.If(c, p, next_pc)
            final.regs[lifter.pc_name] = next_pc
            # One constructor application, not a chain of field updates: z3
            # then reads each field directly (about half the solver time).
            values = [as_bv(final.regs[n], bits) for n, bits in register_bits.items()]
            writes = {n for n, v in zip(accessors, values) if not v.eq(fields_s[n])}
            if not final.mem.eq(mem_s):
                writes.add("mem")
            body = state_constructor(*values, final.mem)
        exec_ = kd.define(f"{name}.insn_{addr:x}", [s], body)
        fault = (
            kd.define(f"{name}.fault_{addr:x}", [s], smt.Or(*faults))
            if faults
            else None
        )
        instructions[addr] = Instruction(
            address=addr,
            length=length,
            text=text,
            pcode=tuple(pretty_op(op) for op in ops),
            exec=exec_,
            fault=fault,
            targets=flow.targets,
            falls_through=flow.falls_through,
            indirect=flow.indirect,
            call=flow.call,
            writes=frozenset(writes),
        )

    blocks = {
        a: _block(name, s, insns)
        for a, insns in _basic_blocks(instructions, entries).items()
    }

    # The transition system: run the block at the PC, unless it faults.
    def runs(block: Block) -> smt.BoolRef:
        no_fault = [] if block.fault is None else [smt.Not(block.fault(s))]
        return conjoin(fields_s[lifter.pc_name] == block.address, *no_fault)

    guards = {a: runs(block) for a, block in blocks.items()}
    halted = kd.define(
        f"{name}.halted",
        [s],
        smt.Not(smt.Or(*guards.values())),
    )
    after = s
    for a, block in blocks.items():
        after = smt.If(guards[a], block.exec(s), after)
    next_ = kd.define(f"{name}.next", [s], after)
    n = smt.Int("n")
    run = smt.Function(f"{name}.run", smt.IntSort(), State, State)
    run = kd.define(f"{name}.run", [n, s], smt.If(n <= 0, s, run(n - 1, next_(s))))
    addr = smt.Const("addr", pc.range())
    in_code = kd.define(f"{name}.in_code", [addr], smt.Or(*(addr == a for a in blocks)))
    program = Program(
        name=name,
        langid=langid,
        State=State,
        registers=accessors,
        subregisters={
            sub: (reg, 8 * (v.offset - whole.offset), 8 * v.size)
            for reg in accessors
            for whole in [lifter.ctx.registers[reg]]
            for sub, v in lifter.ctx.registers.items()
            if whole.offset <= v.offset
            and v.offset + v.size <= whole.offset + whole.size
            and v.size < whole.size
        },
        pc=pc,
        mem=mem,
        addr_bits=lifter.addr_bits,
        instructions=instructions,
        blocks=blocks,
        next=next_,
        run=run,
        halted=halted,
        in_code=in_code,
        symbols=symbols,
    )
    _reflected[name] = (key, program)
    return program


_reflected: dict[str, tuple[tuple, Program]] = {}


def _basic_blocks(
    instructions: dict[int, Instruction], entries: Iterable[int]
) -> dict[int, list[Instruction]]:
    """Split decoded instructions at entries, branch targets and return sites."""
    ends = {
        a
        for a, i in instructions.items()
        if any(x != i.next for x in i.targets)
        or i.indirect
        or i.call
        or not i.falls_through
    }
    leaders = set(entries)
    for a in ends:
        i = instructions[a]
        leaders |= set(i.targets)
        if i.falls_through or i.call:
            leaders.add(i.next)
    blocks = {}
    for a in sorted(leaders):
        if a not in instructions:
            continue
        insns = [instructions[a]]
        while insns[-1].address not in ends and insns[-1].next not in leaders:
            if insns[-1].next not in instructions:
                break
            insns.append(instructions[insns[-1].next])
        blocks[a] = insns
    return blocks


def _block(name: str, s: smt.ExprRef, insns: list[Instruction]) -> Block:
    """A block's definitions: its instructions, composed."""
    state, faults = s, []
    for insn in insns:
        if insn.fault is not None:
            faults.append(insn.fault(state))
        state = insn.exec(state)
    a = insns[0].address
    exec_ = kd.define(f"{name}.block_{a:x}", [s], state)
    fault = (
        kd.define(f"{name}.blockfault_{a:x}", [s], smt.Or(*faults)) if faults else None
    )
    return Block(a, tuple(insns), exec_, fault)
