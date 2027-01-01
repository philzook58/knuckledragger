"""
A module is a relation between its inputs, its outputs, its state and its next state.

The relation is an `And` of equations `wire == value`, and `Exists` hides the wires inside.
`verilog` prints it and `read_back` proves that Yosys reads the same relation from the text.
"""

import tempfile
from dataclasses import dataclass
from pathlib import Path

import kdrag as kd
import kdrag.rewrite as rw
from kdrag import smt
from kdrag.contrib import yosys


@dataclass
class Module:
    rel: smt.FuncDeclRef
    """`rel(*ins, *outs, now, next)`"""
    ins: list[smt.ExprRef]
    outs: list[smt.ExprRef]
    now: smt.ExprRef
    next: smt.ExprRef
    start: smt.ExprRef
    """The state at power on"""

    @property
    def args(self):
        return [*self.ins, *self.outs, self.now, self.next]


def follows(thm, facts):
    """Prove `ForAll(xs, ...)` from `facts(*xs)`, which says about which state each fact is needed."""
    l = kd.Lemma(thm)
    l.auto(by=facts(*l.fixes()))
    return l.qed()


# ---- structs become one wire for each field ----


def is_struct(sort):
    return isinstance(sort, smt.DatatypeSortRef) and sort.num_constructors() == 1


def fields(e):
    sort = e.sort()
    return [sort.accessor(0, i)(e) for i in range(sort.constructor(0).arity())]


def spread(v):
    """The struct constant `v` as a constructor of constants `v_field`"""
    if not is_struct(v.sort()):
        return v
    return v.sort().constructor(0)(
        *[spread(smt.Const(f"{v}_{f.decl()}", f.sort())) for f in fields(v)]
    )


def leaves(e):
    return (
        [l for f in fields(e) for l in leaves(f)]
        if is_struct(e.sort())
        else [compute(e)]
    )


def compute(e):
    """Take fields out of constructors, also through `If`. Nothing else changes."""
    if not smt.is_app(e) or e.num_args() == 0:
        return e
    args = [compute(c) for c in e.children()]
    if e.decl().kind() == smt.Z3_OP_DT_ACCESSOR and is_struct(args[0].sort()):
        [x] = args
        if smt.is_if(x):
            yes, no = compute(e.decl()(x.arg(1))), compute(e.decl()(x.arg(2)))
            return yes if yes.eq(no) else smt.If(x.arg(0), yes, no)
        if x.decl() == x.sort().constructor(0):
            return x.arg([f.decl() for f in fields(x)].index(e.decl()))
    return e.decl()(*args)


# ---- the relation as one value for each wire ----


def equations(m: Module) -> dict[smt.ExprRef, smt.ExprRef]:
    """What drives each wire"""
    drives = {}

    def worker(e):
        if smt.is_and(e):
            for c in e.children():
                worker(c)
        elif smt.is_quantifier(e) and e.is_exists():
            vs = [smt.Const(e.var_name(i), e.var_sort(i)) for i in range(e.num_vars())]
            worker(smt.substitute_vars(e.body(), *reversed([spread(v) for v in vs])))
        else:
            assert smt.is_eq(e), f"not an equation: {e}"
            for wire, value in zip(leaves(e.arg(0)), leaves(e.arg(1))):
                assert smt.is_const(wire) and wire not in drives, (
                    f"{wire} can not be driven by {value}"
                )
                drives[wire] = value

    e = m.rel(*[spread(v) for v in m.args])
    while kd.utils.defined_decls(e):
        e = rw.unfold(e)
    worker(e)
    return drives


def solved(m: Module) -> dict[smt.ExprRef, smt.ExprRef]:
    """Each output and next state, from the inputs and the state"""
    drives = equations(m)
    known = {v: v for a in [*m.ins, m.now] for v in leaves(spread(a))}

    def worker(wire, above):
        assert wire not in above, f"{wire} depends on itself"
        assert wire in known or wire in drives, f"nothing drives {wire}"
        if wire not in known:
            used = [
                v for v in kd.utils.consts(drives[wire]) if not kd.utils.is_value(v)
            ]
            known[wire] = smt.substitute(
                drives[wire], *[(v, worker(v, above | {wire})) for v in used]
            )
        return known[wire]

    return {v: worker(v, set()) for a in [*m.outs, m.next] for v in leaves(spread(a))}


# ---- printing ----

INFIX = {
    "bvand": "&", "bvor": "|", "bvxor": "^", "bvadd": "+", "bvsub": "-", "bvshl": "<<", "bvlshr": ">>",
    "bvule": "<=", "bvult": "<", "bvuge": ">=", "bvugt": ">", "=": "==", "distinct": "!=",
    "and": "&&", "or": "||",
}  # fmt: skip


def declare(v):
    return str(v) if smt.is_bool(v) else f"[{v.size() - 1}:0] {v}"


def verilog(m: Module) -> str:
    drives, lines, done = equations(m), [], {}

    def name(e, text):
        wire = smt.Const(f"t{len(lines)}", e.sort())
        lines.append(f"  wire {declare(wire)} = {text};")
        return str(wire)

    def worker(e):
        if e not in done:
            done[e] = expr(e)
        return done[e]

    def expr(e):
        if smt.is_true(e) or smt.is_false(e):
            return "1'b1" if smt.is_true(e) else "1'b0"
        if smt.is_bv_value(e):
            return f"{e.size()}'d{e.as_long()}"
        if smt.is_const(e):
            return str(e)
        op, args = e.decl().name(), [worker(c) for c in e.children()]
        if op == "if":
            return f"({args[0]} ? {args[1]} : {args[2]})"
        if op == "not":
            return f"!{args[0]}"
        if op == "concat":
            return "{" + ", ".join(args) + "}"
        if op == "extract":  # Verilog can only slice a name
            base = args[0] if args[0].isidentifier() else name(e.arg(0), args[0])
            return base + "[{}:{}]".format(*e.params())
        return "(" + f" {INFIX[op]} ".join(args) + ")"

    ins, outs, now, after = [
        [l for v in vs for l in leaves(spread(v))]
        for vs in (m.ins, m.outs, [m.now], [m.next])
    ]
    ports = [
        "input clk",
        *[f"input {declare(v)}" for v in ins],
        *[f"output {declare(v)}" for v in outs],
    ]
    registers = [
        f"  reg {declare(v)} = {expr(x)};" for v, x in zip(now, leaves(m.start))
    ]
    hidden = [f"  wire {declare(v)};" for v in drives if v not in {*outs, *after}]
    updates = [f"    {v} <= {worker(drives[n])};" for v, n in zip(now, after)]
    for v, e in drives.items():
        if v not in {*after}:
            lines.append(f"  assign {v} = {worker(e)};")
    body = [
        *registers,
        *hidden,
        *lines,
        "  always @(posedge clk) begin",
        *updates,
        "  end",
    ]
    return "\n".join(
        [f"module {m.rel.name()}({', '.join(ports)});", *body, "endmodule\n"]
    )


# ---- proofs ----


def one_answer(m: Module) -> kd.Proof:
    """The relation gives exactly one output and next state, for every input and state."""
    flat = [spread(a) for a in m.args]
    values = smt.And([v == e for v, e in solved(m).items()])
    return kd.prove(
        smt.ForAll([l for a in flat for l in leaves(a)], m.rel(*flat) == values),
        unfold=4,
        timeout=5000,
    )


@dataclass
class Meaning:
    """What a tool says that a Verilog module does. A frame is the value of every wire during one clock."""

    frame: smt.SortRef
    initial: smt.FuncDeclRef
    step: smt.FuncDeclRef
    wires: dict[str, smt.FuncDeclRef]


def by_yosys(name: str, file: Path, wires: list[str]) -> Meaning:
    # Yosys drops a register that nobody reads
    file.write_text(file.read_text().replace("  reg ", "  (* keep *) reg "))
    seen = yosys.VerilogModuleRel.from_file(name, wires, file)
    return Meaning(seen.state_sort, seen.initial, seen.step, seen.wires)


def by_ebmc(name: str, file: Path, wires: list[str]) -> Meaning:
    import cbmcpy

    from kdrag.contrib.cbmc import ebmc

    seen = ebmc.reflect(cbmcpy.get_transition_system([str(file)], top=name))
    signals = {w: seen.signals[f"{name}.{w}"] for w in wires}
    return Meaning(seen.Frame, seen.init, seen.step, signals)


def read_back(m: Module, reader=by_yosys) -> kd.Proof:
    """Each clock of the printed Verilog, as `reader` understands it, is the relation, and it starts in `start`."""
    names = [l for a in m.args[:-1] for l in leaves(spread(a))]
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "m.v"
        file.write_text(verilog(m))
        seen = reader(m.rel.name(), file, [str(v) for v in names])
    a, b = smt.Consts("a b", seen.frame)

    def at(frame, v):
        x = seen.wires[str(v)](frame)
        return (
            smt.If(x, smt.BitVecVal(1, 1), smt.BitVecVal(0, 1))
            if smt.is_bool(x) and not smt.is_bool(v)
            else x
        )

    now, after = leaves(spread(m.now)), leaves(spread(m.next))
    values = [(v, at(a, v)) for v in names] + [
        (n, at(b, v)) for v, n in zip(now, after)
    ]
    flat = [smt.substitute(spread(x), *values) for x in m.args]
    steps = smt.And([smt.substitute(v == e, *values) for v, e in solved(m).items()])
    starts = smt.And([at(a, v) == e for v, e in zip(now, leaves(m.start))])

    def claim(step):
        return smt.ForAll(
            [a, b],
            smt.And(
                smt.Implies(seen.step(a, b), step), smt.Implies(seen.initial(a), starts)
            ),
        )

    defined = [w for w in seen.wires.values() if w.kind() != smt.Z3_OP_DT_ACCESSOR]
    wires = kd.prove(
        claim(steps),
        unfold=[seen.step, seen.initial, *defined],
        timeout=10000,
    )
    answer = one_answer(m)
    return follows(claim(m.rel(*flat)), lambda x, y: [
        wires(x, y), answer(*[smt.substitute(e, (a, x), (b, y)) for _, e in values])])  # fmt: skip
