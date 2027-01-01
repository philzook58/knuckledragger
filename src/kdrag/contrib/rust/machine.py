"""A machine as Rust: registers that are written, arrays that are moved, and a function per program counter.

>>> from kdrag import smt
>>> pc, x = smt.BitVecs("pc x", 8)
>>> m = smt.Array("m", smt.BitVecSort(8), smt.BitVecSort(8))
>>> cases = {0: {x: m[x] + 1, m: smt.Store(m, x, x), pc: pc + 1}}
>>> print(emit_machine([pc, x, m], pc, cases))
#[derive(Clone, Debug, Default)]
pub struct Regs {
    pub pc: U8,
    pub x: U8,
}
pub fn step_0(s: &mut Regs, m: Dense<U8, U8>) -> Dense<U8, U8> {
    let t = m.select(s.x);
    let new_0 = t + U8::new(1);
    let new_1 = s.pc + U8::new(1);
    let new_2 = store(s.x, s.x, m);
    s.x = new_0;
    s.pc = new_1;
    new_2
}
/// Up to `steps` steps, until there is no case. The second result is how many are left.
pub fn run(s: &mut Regs, mut m: Dense<U8, U8>, mut steps: u64) -> (Dense<U8, U8>, u64) {
    while steps > 0 {
        m = match s.pc.get() {
            0 => step_0(s, m),
            _ => return (m, steps),
        };
        steps -= 1;
    }
    (m, 0)
}
<BLANKLINE>
"""

import math

import kdrag.smt as smt
from kdrag.contrib.rust._compile import OWN, Program, _bare, _braces, _Printer, _scalar


class _Step(_Printer):
    """Prints ``state(new values)`` as writing the registers and returning the arrays."""

    written: list[str]  # the registers that get a new value, in order

    def call(self, t, kind, live, tail):
        if t.decl().name() != "machine_state":
            return super().call(t, kind, live, tail)
        codes = self.args(t.children(), [OWN] * t.num_args(), live)
        lets = "".join(f"let new_{i} = {_bare(c)}; " for i, c in enumerate(codes))
        lets += "".join(f"{name} = new_{i}; " for i, name in enumerate(self.written))
        arrays = [f"new_{i}" for i in range(len(self.written), len(codes))]
        return (
            f"{{ {lets}{arrays[0] if len(arrays) == 1 else f'({", ".join(arrays)})'} }}"
        )


def emit_machine(variables: list, on, cases: dict[int, dict], dense: int = 16) -> str:
    """``cases[k]`` gives some variables their next value, for when ``on`` is ``k``."""
    from kdrag.contrib.rust import rustfmt

    program = Program(dense)
    program.globals |= {"Regs", "Step", "STEPS", "run"}
    arrays = [v for v in variables if not _scalar(v.sort())]
    registers = [v for v in variables if _scalar(v.sort())]
    names = _Step(program)
    field = {v.get_id(): names.variable(v.decl().name(), v).name for v in registers}
    types = [program.rust(a.sort()) for a in arrays]
    result_type = types[0] if len(types) == 1 else f"({', '.join(types)})"
    steps = {}
    for k, new in cases.items():
        printer = _Step(program)
        printer.names = {"s", *(f"new_{i}" for i in range(len(variables)))}
        for v in registers:
            printer.variable(v.decl().name(), v).name = f"s.{field[v.get_id()]}"
        mems = [printer.variable(a.decl().name(), a).name for a in arrays]
        after = {v.get_id(): program.expand(t) for v, t in new.items()}
        printer.written = [f"s.{field[v.get_id()]}" for v in new if _scalar(v.sort())]
        values = [after[v.get_id()] for v in new if _scalar(v.sort())]
        values += [after.get(a.get_id(), a) for a in arrays]
        state = smt.Function(
            "machine_state", *(v.sort() for v in values), smt.BoolSort()
        )
        body = printer.block(state(*values), set())
        params = "".join(f", {m}: {t}" for m, t in zip(mems, types))
        steps[k] = program.fresh(f"step_{k:x}")
        program.code.append(
            f"pub fn {steps[k]}(s: &mut Regs{params}) -> {result_type} {_braces(body)}\n"
        )
    code = program.source()
    regs = "".join(
        f"pub {field[v.get_id()]}: {program.rust(v.sort())},\n" for v in registers
    )
    params = "".join(f", mut {m}: {t}" for m, t in zip(mems, types))
    result = mems[0] if len(mems) == 1 else f"({', '.join(mems)})"
    start = (
        "/// Up to `steps` steps, until there is no case. The second result is how many are left.\n"
        f"pub fn run(s: &mut Regs{params}, mut steps: u64) -> ({result_type}, u64) {{\n"
    )
    pc, stop = f"s.{field[on.get_id()]}", f"return ({result}, steps)"
    if len(cases) <= 256:
        arms = "".join(f"{k} => {f}(s, {', '.join(mems)}),\n" for k, f in steps.items())
        table = ""
        step = f"{result} = match {pc}.get() {{\n{arms}_ => {stop} }};"
    else:  # rustc is slow on a match with thousands of arms
        low, stride = min(cases), math.gcd(*(k - min(cases) for k in cases))
        entries = [
            f"Some({steps[k]})" if k in steps else "None"
            for k in range(low, max(cases) + 1, stride)
        ]
        table = (
            f"type Step = fn(&mut Regs, {', '.join(types)}) -> {result_type};\n"
            f"static STEPS: [Option<Step>; {len(entries)}] = [{', '.join(entries)}];\n"
        )
        step = (
            f"let k = ({pc}.get() as usize).wrapping_sub({low});\n"
            f"let step = match STEPS.get(k / {stride}) {{ Some(Some(f)) if k % {stride} == 0 => f, _ => {stop} }};\n"
            f"{result} = step(s, {', '.join(mems)});"
        )
    run = f"{table}{start}while steps > 0 {{ {step} steps -= 1; }}\n({result}, 0) }}\n"
    struct = f"#[derive(Clone, Debug, Default)]\npub struct Regs {{\n{regs}}}\n"
    return rustfmt(struct + code + run)
