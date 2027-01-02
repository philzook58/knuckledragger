"""
A module is a function from a state and inputs to outputs and the next state.

`verilog` prints it. Each call of a function becomes wires with the name of that function.
`reflect_yosys` and `reflect_ebmc` take the text back into the logic, and `implements` proves that it is the module.
"""

import tempfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import kdrag as kd
import kdrag.rewrite as rw
from kdrag import smt
from kdrag.contrib import yosys
from kdrag.contrib.reflect2 import Reflected
from kdrag.definitions import defns


@dataclass
class Module:
    step: Reflected
    """(state, *inputs) -> (outputs, next state)"""
    start: object
    """The state at power on, as a Python value"""

    @property
    def name(self):
        return short(self.step.decl)

    @property
    def params(self):
        """The state and the inputs"""
        thm = self.step.defn.thm
        return [
            smt.Const(thm.var_name(i), thm.var_sort(i)) for i in range(thm.num_vars())
        ]

    @property
    def outs(self):
        """The accessors of the outputs"""
        Out = self.step.decl.range().accessor(0, 0).range()
        return [Out.accessor(0, i) for i in range(Out.constructor(0).arity())]


def follows(thm, facts):
    """Prove `ForAll(xs, ...)` from `facts(*xs)`, which says about which state each fact is needed."""
    l = kd.Lemma(thm)
    l.auto(by=facts(*l.fixes()), timeout=5000)
    return l.qed()


def in_parts(thm, unfold, facts=lambda *xs: [], solver=None, names=None):
    """Like `follows`, but ask about each part of the goal alone. That is faster, and big designs need it.

    With `names` for the parts, the error is the name of the wrong one and not the whole goal."""
    l = kd.Lemma(thm)
    by = facts(*l.fixes())
    for decls in unfold:
        l.unfold(*decls)
    l.intros()
    done = 0
    while not l.top_goal().is_empty():
        if smt.is_and(l.top_goal().goal):
            l.split()
            continue
        try:
            l.auto(by=by, timeout=10000, solver=solver)
        except ValueError:
            if names is None:
                raise
            raise ValueError(f"Wrong, or too hard for z3: {names[done]}") from None
        done += 1
    return l.qed()


# ---- structs become one wire for each field ----


def short(decl):
    return decl.name().split(".")[-1]


def is_struct(sort):
    return isinstance(sort, smt.DatatypeSortRef) and sort.num_constructors() == 1


def build(sort, name, wire):
    """A value of `sort`, where `wire(name_field, sort)` gives each field"""
    if not is_struct(sort):
        return wire(name, sort)
    accessors = [sort.accessor(0, i) for i in range(sort.constructor(0).arity())]
    return sort.constructor(0)(
        *[build(f.range(), f"{name}_{f.name()}", wire) for f in accessors]
    )


def leaves(e):
    return [l for c in e.children() for l in leaves(c)] if is_struct(e.sort()) else [e]


def choose(c, x, y):
    if x.eq(y):
        return x
    if is_struct(x.sort()):
        return x.decl()(*[choose(c, a, b) for a, b in zip(x.children(), y.children())])
    return smt.If(c, x, y)


# ---- a function as a list of wires ----


def flatten(e, call):
    """`e`, where each struct is a constructor. `call(f, args, worker)` says what to do with a defined function"""
    seen = {}

    def worker(e):
        if e not in seen:
            seen[e] = value(e)
        return seen[e]

    def value(e):
        if smt.is_const(e):
            return build(e.sort(), str(e), smt.Const) if is_struct(e.sort()) else e
        f, args = e.decl(), [worker(c) for c in e.children()]
        if f in defns:
            return call(f, args, worker)
        if f.kind() == smt.Z3_OP_DT_ACCESSOR:
            [x] = args
            return next(
                c for i, c in enumerate(x.children()) if x.sort().accessor(0, i) == f
            )
        return choose(*args) if smt.is_if(e) else f(*args)

    return worker(e)


def netlist(m: Module):
    """The wires with what drives them, the outputs, and the next state. Each struct is a constructor."""
    wires = []
    used = Counter(signals(m))  # a wire may not have the name of a port

    def name_wires(name, e):
        if is_struct(e.sort()):
            accessors = [e.sort().accessor(0, i) for i in range(e.num_args())]
            return e.decl()(
                *[
                    name_wires(f"{name}_{f.name()}", c)
                    for f, c in zip(accessors, e.children())
                ]
            )
        if smt.is_const(e):
            return e  # it has a name already
        wires.append((smt.Const(name, e.sort()), e))
        return wires[-1][0]

    def call(f, args, worker):
        used[short(f)] += 1
        name = short(f) + (str(used[short(f)]) if used[short(f)] > 1 else "")
        return name_wires(name, worker(body(f, args)))

    outs, after = flatten(body(m.step.decl, m.params), call).children()
    return wires, outs, after


def body(f, args):
    return rw.unfold(f(*args), decls=[f])


# ---- printing ----

INFIX = {
    "bvand": "&", "bvor": "|", "bvxor": "^", "bvadd": "+", "bvsub": "-", "bvshl": "<<", "bvlshr": ">>",
    "bvule": "<=", "bvult": "<", "bvuge": ">=", "bvugt": ">", "=": "==", "distinct": "!=",
    "and": "&&", "or": "||",
}  # fmt: skip
SIGNED = {"bvashr": ">>>", "bvsle": "<=", "bvslt": "<", "bvsge": ">=", "bvsgt": ">"}


def declare(v):
    return str(v) if smt.is_bool(v) else f"[{v.size() - 1}:0] {v}"


def verilog(m: Module) -> str:
    wires, outs, after = netlist(m)
    lines, done, uses = [], {}, Counter()

    def count(e):
        uses[e] += 1
        if uses[e] == 1:
            for c in e.children():
                count(c)

    for e in [e for _, e in wires] + leaves(outs) + leaves(after):
        count(e)

    def worker(e):
        if e not in done:
            done[e] = text(e)
            if uses[e] > 1 and not smt.is_const(e):
                done[e] = name(e, done[e])
        return done[e]

    def name(e, value):
        wire = smt.Const(f"t{len(lines)}", e.sort())
        lines.append(f"  wire {declare(wire)} = {value};")
        return str(wire)

    def text(e):
        if smt.is_true(e) or smt.is_false(e):
            return "1'b1" if smt.is_true(e) else "1'b0"
        if smt.is_bv_value(e):
            return f"{e.size()}'d{e.as_long()}"
        if smt.is_const(e):
            return str(e)
        op, args = e.decl().name(), [worker(c) for c in e.children()]
        if op == "if":
            return f"({args[0]} ? {args[1]} : {args[2]})"
        if op in ("not", "bvnot"):
            return ("!" if op == "not" else "~") + args[0]
        if op == "concat":
            return "{" + ", ".join(args) + "}"
        if op == "zero_extend":
            return f"{{{e.params()[0]}'d0, {args[0]}}}"
        if op == "extract":  # Verilog can only slice a name
            base = args[0] if args[0].isidentifier() else name(e.arg(0), args[0])
            return base + "[{}:{}]".format(*e.params())
        if op in SIGNED:
            # next to something unsigned, Verilog takes the operands of `>>>` as unsigned too
            return f"$unsigned($signed({args[0]}) {SIGNED[op]} $signed({args[1]}))"
        return "(" + f" {INFIX[op]} ".join(args) + ")"

    for w, e in wires:
        lines.append(f"  wire {declare(w)} = {worker(e)};")
    now, *ins = [leaves(build(v.sort(), str(v), smt.Const)) for v in m.params]
    out_names = [
        smt.Const(outs.sort().accessor(0, i).name(), e.sort())
        for i, e in enumerate(outs.children())
    ]
    assigns = [f"  assign {v} = {worker(e)};" for v, e in zip(out_names, leaves(outs))]
    updates = [
        f"    {v} <= {worker(e)};" for v, e in zip(now, leaves(after)) if not v.eq(e)
    ]
    start = leaves(start_of(m))
    ports = [
        "input clk",
        *[f"input {declare(v)}" for vs in ins for v in vs],
        *[f"output {declare(v)}" for v in out_names],
    ]
    registers = [f"  reg {declare(v)} = {text(x)};" for v, x in zip(now, start)]
    lines = [
        *registers,
        *lines,
        *assigns,
        "  always @(posedge clk) begin",
        *updates,
        "  end",
    ]
    return "\n".join([f"module {m.name}({', '.join(ports)});", *lines, "endmodule\n"])


def start_of(m):
    return smt.simplify(m.step.term(m.start, *m.params[1:]).arg(0))


# ---- reading it back ----


@dataclass
class Model:
    """A Verilog module in the logic. A frame is the value of every wire during one clock."""

    frame: smt.SortRef
    initial: smt.FuncDeclRef
    """frame -> Bool"""
    step: smt.FuncDeclRef
    """frame, next frame -> Bool"""
    wires: dict[str, smt.FuncDeclRef]


def signals(m: Module) -> list[str]:
    """Registers, inputs and outputs, by their names in the Verilog"""
    held = [l for v in m.params for l in leaves(build(v.sort(), str(v), smt.Const))]
    return [str(l) for l in held] + [f.name() for f in m.outs]


def reflect_yosys(m: Module, text: str) -> Model:
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "m.v"
        # Yosys drops a register that nobody reads
        file.write_text(text.replace("  reg ", "  (* keep *) reg "))
        seen = yosys.VerilogModuleRel.from_file(m.name, signals(m), file)
    return Model(seen.state_sort, seen.initial, seen.step, seen.wires)


def reflect_ebmc(m: Module, text: str) -> Model:
    import cbmcpy

    from kdrag.contrib.cbmc import ebmc

    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "m.v"
        file.write_text(text)
        seen = ebmc.reflect(cbmcpy.get_transition_system([str(file)], top=m.name))
    wires = {w: seen.signals[f"{m.name}.{w}"] for w in signals(m)}
    return Model(seen.Frame, seen.init, seen.step, wires)


def has_struct(f):
    return any(map(is_struct, [f.range(), *[f.domain(i) for i in range(f.arity())]]))


def by_fields(f, known) -> kd.Proof:
    """`f(fields) == its value`, where each struct is a constructor. Functions on plain words stay closed"""
    if f in known:
        return known[f]
    xs = [build(f.domain(i), f"x{i}", smt.Const) for i in range(f.arity())]
    fields, inner = [l for x in xs for l in leaves(x)], []

    def call(g, args, worker):
        if not has_struct(g):
            return g(*args)
        args = [l for x in args for l in leaves(x)]
        inner.append((by_fields(g, known), args))
        return smt.substitute_body(inner[-1][0].thm, *args).arg(1)

    def facts(*ys):
        def at(e):
            return smt.substitute(e, *zip(fields, ys))

        return [f.defn(*map(at, xs)), *[pf(*map(at, args)) for pf, args in inner]]

    value = flatten(body(f, xs), call)
    known[f] = follows(smt.ForAll(fields, smt.Eq(f(*xs), value)), facts)
    return known[f]


def bits():
    """A solver for words and nothing else"""
    return smt.Then("simplify", "propagate-values", "solve-eqs", "ackermannize_bv", "bit-blast", "sat").solver()  # fmt: skip


def implements(model: Model, m: Module) -> kd.Proof:
    """Each clock of `model` is `m.step`, and it starts in `m.start`."""
    a, b = smt.Consts("a b", model.frame)

    def at(frame, v):
        """The value of the input or state `v` in that clock"""
        return build(v.sort(), str(v), lambda name, sort: model.wires[name](frame))

    def same(xs, ys):
        return smt.And([x == y for x, y in zip(leaves(xs), leaves(ys))])

    state = m.params[0]
    Result = m.step.decl.range()
    out = Result.accessor(0, 0).range()(*[model.wires[f.name()](a) for f in m.outs])
    seen = Result.constructor(0)(out, at(b, state))
    registers = [str(l) for l in leaves(build(state.sort(), str(state), smt.Const))]
    outs = [f.name() for f in m.outs]

    opened = by_fields(m.step.decl, {})

    def does(a):
        """|= m.step(what it has in `a`) == (outputs, next state), where each struct is a constructor"""
        return opened(*[l for v in m.params for l in leaves(at(a, v))])

    step = in_parts(
        smt.ForAll([a, b], model.step(a, b), same(does(a).thm.arg(1), seen)),
        [[]] * 6, solver=bits, names=outs + registers)  # fmt: skip
    starts = in_parts(
        smt.ForAll([a], model.initial(a), same(at(a, state), start_of(m))),
        [[]] * 6,
        names=registers,
    )
    return follows(
        smt.ForAll([a, b], smt.And(
            smt.Implies(model.step(a, b), does(a).thm.arg(0) == seen),
            smt.Implies(model.initial(a), at(a, state) == start_of(m)))),
        lambda a, b: [does(a), step(a, b), starts(a)],
    )  # fmt: skip
