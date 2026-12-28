"""A machine as Rust: registers that are written, arrays that are moved, and a function per program counter.

>>> from kdrag import smt
>>> pc, x = smt.BitVecs("pc x", 8)
>>> m = smt.Array("m", smt.BitVecSort(8), smt.BitVecSort(8))
>>> cases = {0: {x: m[x] + 1, m: smt.Store(m, x, x), pc: pc + 1}}
>>> print(emit_machine([pc, x, m], pc, cases))
#[derive(Clone, Debug, Default)]
pub struct Regs {
    pub pc: u8,
    pub x: u8,
}
<BLANKLINE>
pub fn step_0(s: &mut Regs, m: Dense<u8, u8>) -> Dense<u8, u8> {
    let t = m.select(s.x).wrapping_add(1u8);
    let new_x = t;
    let new_pc = s.pc.wrapping_add(1u8);
    let new_m = store(s.x, s.x, m);
    s.x = new_x;
    s.pc = new_pc;
    new_m
}
/// Up to `steps` steps, until there is no case. The second result is how many are left.
pub fn run(s: &mut Regs, mut m: Dense<u8, u8>, mut steps: u64) -> (Dense<u8, u8>, u64) {
    while steps > 0 {
        m = match s.pc {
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
from kdrag.contrib.rust._compile import Program, _local


def emit_machine(variables: list, on, cases: dict[int, dict], dense: int = 16) -> str:
    """``cases[k]`` gives some variables their next value, for when ``on`` is ``k``."""
    from kdrag.contrib.rust import rustfmt

    program = Program(dense)
    names = [program.sorts.fresh("Regs"), program.sorts.fresh("run")]
    arrays = [v for v in variables if isinstance(v, smt.ArrayRef)]
    scalars = {
        v.get_id(): (_local(v), v) for v in variables if not isinstance(v, smt.ArrayRef)
    }
    steps = {
        k: program.add_step(f"step_{k:x}", names[0], scalars, arrays, list(new.items()))
        for k, new in cases.items()
    }
    code = program.source()
    regs = "".join(
        f"pub {n}: {program.sorts.rust(v.sort())},\n" for n, v in scalars.values()
    )
    types = [program.sorts.rust(a.sort()) for a in arrays]
    mems = [_local(a) for a in arrays]
    params = "".join(f", mut {m}: {t}" for m, t in zip(mems, types))
    result = mems[0] if len(mems) == 1 else f"({', '.join(mems)})"
    result_type = types[0] if len(mems) == 1 else f"({', '.join(types)})"
    start = (
        "/// Up to `steps` steps, until there is no case. The second result is how many are left.\n"
        f"pub fn {names[1]}(s: &mut {names[0]}{params}, mut steps: u64) -> ({result_type}, u64) {{\n"
    )
    pc, stop = f"s.{scalars[on.get_id()][0]}", f"return ({result}, steps)"
    if len(cases) <= 256:
        arms = "".join(f"{k} => {f}(s, {', '.join(mems)}),\n" for k, f in steps.items())
        table = ""
        step = f"{result} = match {pc} {{\n{arms}_ => {stop} }};"
    else:  # rustc is slow on a match with thousands of arms
        low, stride = min(cases), math.gcd(*(k - min(cases) for k in cases))
        entries = [
            f"Some({steps[k]})" if k in steps else "None"
            for k in range(low, max(cases) + 1, stride)
        ]
        table = (
            f"type Step = fn(&mut {names[0]}, {', '.join(types)}) -> {result_type};\n"
            f"static STEPS: [Option<Step>; {len(entries)}] = [{', '.join(entries)}];\n"
        )
        step = (
            f"let k = ({pc} as usize).wrapping_sub({low});\n"
            f"let step = match STEPS.get(k / {stride}) {{ Some(Some(f)) if k % {stride} == 0 => f, _ => {stop} }};\n"
            f"{result} = step(s, {', '.join(mems)});"
        )
    run = f"{table}{start}while steps > 0 {{ {step} steps -= 1; }}\n({result}, 0) }}\n"
    struct = f"#[derive(Clone, Debug, Default)]\npub struct {names[0]} {{\n{regs}}}\n"
    return rustfmt(struct + code + run)
