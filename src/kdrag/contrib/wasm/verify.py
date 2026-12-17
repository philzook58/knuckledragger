"""
Partial correctness of Wasm functions, with invariants on `loop` instructions.

`correct_within(n, c, post)`: if `c` halts within `n` steps, it finished
normally (no trap, uncaught exception or escaping branch) and `post` holds of
the final configuration. `prove_func` proves it for every `n` from a call.

Symbolic execution unfolds `step`, forks where an `If` is undecided and stops
at `loop` instructions, where the loop's invariant must hold of the locals.
Every backward jump in Wasm is a `br` to a loop label, which steps back to
that `loop` instruction, so these are all the cut points. Strong induction on
`n` closes the loops, since a path between loop heads takes at least a step.

Execution runs first on terms alone, recording the definition applications
each step unfolds; proofs follow once the statements are known, from those
instances renamed to the constants that `herb` provides.
"""

from dataclasses import dataclass, field
from typing import Callable, Mapping

import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.int import induct_nat_strong

from . import eval as ev
from .runtime import Machine
from .syntax import (
    Admin,
    Admins,
    Code,
    Config,
    Frame,
    FuncInst,
    Instr,
    Instrs,
    Int,
    Stack,
    Val,
    WasmStore,
    admins,
    stack,
)

ExprRef = smt.ExprRef
BoolRef = smt.BoolRef
Post = smt.ArraySort(Config, smt.BoolSort())
Sub = list[tuple[ExprRef, ExprRef]]

_n = smt.Int("n")
_c = smt.Const("c", Config)
_post = smt.Const("post", Post)

halted = kd.define("wasm.halted", [_c], ev._halted(_c))
finished = kd.define("wasm.finished", [_c], Admins.is_End(Code.admins(Config.code(_c))))
correct_within = kd.define(
    "wasm.correct_within",
    [_n, _c, _post],
    smt.Implies(
        smt.And(_n >= 0, halted(ev.run(_n, _c))),
        smt.And(finished(ev.run(_n, _c)), _post[ev.run(_n, _c)]),
    ),
)

correct_step = kd.prove(
    smt.ForAll(
        [_n, _c, _post],
        smt.Not(halted(_c)),
        correct_within(_n - 1, ev.step(_c), _post),
        correct_within(_n, _c, _post),
    ),
    by=[correct_within.defn, halted.defn, finished.defn, ev.run.defn],
)
"""A configuration that has not halted is correct if its successor is, one step sooner."""

correct_finished = kd.prove(
    smt.ForAll([_n, _c, _post], finished(_c), _post[_c], correct_within(_n, _c, _post)),
    by=[correct_within.defn, halted.defn, finished.defn, ev.run.defn],
)

correct_neg = kd.prove(
    smt.ForAll([_n, _c, _post], _n < 0, correct_within(_n, _c, _post)),
    by=[correct_within.defn],
)


# Symbolic execution, on terms


def _applications(t: ExprRef, decls: list[smt.FuncDeclRef]) -> list[ExprRef]:
    """The applications of `decls` in `t`."""
    out, seen, todo = [], set(), [t]
    while todo:
        e = todo.pop()
        if e.get_id() in seen or not smt.is_app(e):
            continue
        seen.add(e.get_id())
        if e.decl() in decls:
            out.append(e)
        todo.extend(e.children())
    return out


def _sym_step(c: ExprRef) -> tuple[ExprRef, list[ExprRef]]:
    """`c'` with `step(c) == c'`, and the applications unfolded to get there."""
    t, used = ev.step(c), []
    for _ in range(200):
        decls = [d for d in kd.utils.defined_decls(t) if d.name().startswith("wasm.")]
        if not decls:
            return smt.simplify(_lift_ite(t)), used
        used += _applications(t, decls)
        t = smt.simplify(kd.rewrite.unfold(t, decls))
    raise ValueError(f"step does not unfold to a configuration: {t}")


def _lift_ite(t: ExprRef) -> ExprRef:
    """Move `If`s of datatype sort to the top, so a step that forks is an `If` of configurations."""
    cache: dict[int, tuple[ExprRef, ExprRef]] = {}  # keeps keys alive: z3 reuses ids

    def worker(t: ExprRef) -> ExprRef:
        if t.get_id() in cache:
            return cache[t.get_id()][1]
        out = t
        if smt.is_app(t) and t.num_args() > 0:
            args = [worker(a) for a in t.children()]
            out = smt.If(*args) if smt.is_if(t) else t.decl()(*args)
            if not smt.is_if(t):
                for i, a in enumerate(args):
                    if smt.is_if(a) and isinstance(a.sort(), smt.DatatypeSortRef):
                        cond, yes, no = a.children()
                        out = smt.If(
                            cond,
                            worker(t.decl()(*args[:i], yes, *args[i + 1 :])),
                            worker(t.decl()(*args[:i], no, *args[i + 1 :])),
                        )
                        break
        cache[t.get_id()] = (t, out)
        return out

    return worker(t)


def _branches(t: ExprRef, conds: list[BoolRef]) -> list[tuple[list[BoolRef], ExprRef]]:
    """The leaves of an `If` tree, with the conditions leading to each."""
    if smt.is_if(t):
        cond, yes, no = t.children()
        return _branches(yes, conds + [cond]) + _branches(no, conds + [smt.Not(cond)])
    return [(conds, t)]


def _focus(c: ExprRef) -> tuple[ExprRef | None, ExprRef]:
    """The admin that `step` reduces next, if any, and the frame it runs in."""
    frame, code = c.arg(1), c.arg(2)
    while True:
        es = code.arg(1)
        if es.decl() != Admins.Then:
            return None, frame
        head = es.arg(0)
        if head.decl() in (Admin.Label, Admin.Handler):
            code = head.arg(2)
        elif head.decl() == Admin.Activation:
            frame, code = head.arg(1), head.arg(2)
        else:
            return head, frame


def _instr_list(xs: ExprRef) -> list[ExprRef]:
    out = []
    while xs.decl() == Instrs.Seq:
        out.append(xs.arg(0))
        xs = xs.arg(1)
    return out


def _nested(i: ExprRef) -> list[ExprRef]:
    """The instruction lists inside an instruction."""
    return [i.arg(k) for k in range(i.num_args()) if i.arg(k).sort() == Instrs]


def loops(body: ExprRef) -> list[ExprRef]:
    """The `loop` instructions in an instruction list, in program order."""
    out = []
    for i in _instr_list(body):
        if i.decl() == Instr.Loop:
            out.append(i)
        for xs in _nested(i):
            out += loops(xs)
    return out


def _written(body: ExprRef) -> set[int]:
    """Indices of the locals that `local.set` or `local.tee` may write."""
    out = set()
    for i in _instr_list(body):
        if i.decl() in (Instr.LocalSet, Instr.LocalTee):
            out.add(i.arg(0).as_long())
        for xs in _nested(i):
            out |= _written(xs)
    return out


def _locals(frame: ExprRef) -> tuple[dict[int, ExprRef], ExprRef]:
    """The stored locals of a frame, and the array below them."""
    a = smt.simplify(Frame.locals(frame))
    values: dict[int, ExprRef] = {}
    while smt.is_store(a):
        values.setdefault(a.arg(1).as_long(), a.arg(2))
        a = a.arg(0)
    return values, a


def _free_consts(t: ExprRef) -> set[int]:
    """Ids of the uninterpreted constants in `t`."""
    out, seen, todo = set(), set(), [t]
    while todo:
        e = todo.pop()
        if e.get_id() in seen:
            continue
        seen.add(e.get_id())
        if smt.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            out.add(e.get_id())
        elif smt.is_app(e):
            todo.extend(e.children())
        elif isinstance(e, smt.QuantifierRef):
            todo.append(e.body())
    return out


def _solver(pc: list[BoolRef]) -> smt.Solver:
    s = smt.Solver()
    s.set("timeout", 2000)
    s.add(*pc)
    return s


_NUMERIC = [Val.I32, Val.I64, Val.F32, Val.F64]


@dataclass
class Cut:
    """A loop head: the configurations `template` over `vars` where `invariant` holds."""

    loop: ExprRef
    indices: list[int]  # of the locals that `vars` stand for
    vars: list[ExprRef]
    template: ExprRef
    invariant: BoolRef

    def values(self, c: ExprRef) -> list[ExprRef]:
        """The values of `vars` in the configuration `c` at this loop head."""
        stored, _ = _locals(_focus(c)[1])
        out = []
        for i, v in zip(self.indices, self.vars):
            x = stored[i]
            if x.decl() not in _NUMERIC or x.arg(0).sort() != v.sort():
                raise ValueError(f"{v} changed type at the loop head: {x}")
            out.append(x.arg(0))
        return out

    def statement(self, m: ExprRef, post: ExprRef) -> smt.QuantifierRef:
        """At fuel `m`, the loop head is correct wherever the invariant holds."""
        return smt.ForAll(
            self.vars,
            smt.Implies(self.invariant, correct_within(m, self.template, post)),
        )


@dataclass
class Path:
    """
    A run from `start`: `steps` holds `(c_i, c_(i+1), applications)`; the
    last step ends in `end`, or in an `If` of the starts of `forks`.
    """

    start: ExprRef
    steps: list[tuple[ExprRef, ExprRef, list[ExprRef]]] = field(default_factory=list)
    end: ExprRef | None = None
    kind: str = ""  # "finished", "cut" or "fork"
    cut: int = -1
    forks: list[tuple[list[BoolRef], "Path"]] = field(default_factory=list)


class _Explorer:
    """Symbolic execution of one call, collecting loop heads as it meets them."""

    def __init__(
        self,
        invariants: Mapping[int, Callable[..., BoolRef]],
        loop_list: list[ExprRef],
        fixed: list[ExprRef],
    ):
        self.invariants = invariants
        self.loop_list = loop_list
        self.fixed = {
            x.get_id() for x in fixed
        }  # constants any configuration may mention
        self.cuts: list[Cut] = []

    def cut_at(self, c: ExprRef) -> int | None:
        """The cut whose loop `c` is about to enter, made on first arrival."""
        head, frame = _focus(c)
        if (
            head is None
            or head.decl() != Admin.Plain
            or head.arg(0).decl() != Instr.Loop
        ):
            return None
        loop = head.arg(0)
        for k, cut in enumerate(self.cuts):
            if cut.loop.eq(loop):
                return k
        index = next((k for k, x in enumerate(self.loop_list) if x.eq(loop)), None)
        if index is None:
            raise ValueError(f"a loop outside the function, in a callee: {loop}")
        if index not in self.invariants:
            raise ValueError(f"no invariant for loop {index}: {loop}")
        stored, base = _locals(frame)
        written = _written(loop.arg(2))  # the body
        indices, vars, unchanged, new = [], [], [], base
        for i in sorted(stored):
            x = stored[i]
            if x.decl() in _NUMERIC:
                v = smt.Const(f"loop{index}_local{i}", x.arg(0).sort())
                indices.append(i)
                vars.append(v)
                if i not in written and _free_consts(x.arg(0)) <= self.fixed:
                    unchanged.append(v == x.arg(0))  # the loop keeps it
                x = x.decl()(v)
            new = smt.Store(new, i, x)
        template = smt.simplify(smt.substitute(c, (frame.arg(1), new)))
        assert {v.get_id() for v in vars} <= _free_consts(template)
        if not _free_consts(template) <= self.fixed | {v.get_id() for v in vars}:
            raise ValueError(
                f"the configuration at loop {index} depends on more than its locals"
            )
        invariant = smt.And(self.invariants[index](*vars), *unchanged)
        self.cuts.append(Cut(loop, indices, vars, template, invariant))
        return len(self.cuts) - 1

    def explore(
        self, c: ExprRef, pc: list[BoolRef], at_cut: bool = False, budget: int = 20_000
    ) -> Path:
        """The execution tree from `c` under `pc`, stopping at loop heads (past the first, if `at_cut`)."""
        path = Path(c)
        for _ in range(budget):
            if not at_cut:
                k = self.cut_at(c)
                if k is not None:
                    path.end, path.kind, path.cut = c, "cut", k
                    return path
            at_cut = False
            if smt.is_true(smt.simplify(ev._halted(c))):
                es = smt.simplify(Code.admins(Config.code(c)))
                if not smt.is_true(smt.simplify(Admins.is_End(es))):
                    s = _solver(pc)
                    model = s.model() if s.check() == smt.sat else None
                    raise ValueError(
                        f"a path halts with {es.arg(0)}\nunder {smt.And(pc)}\nmodel {model}"
                    )
                path.end, path.kind = c, "finished"
                return path
            c1, used = _sym_step(c)
            path.steps.append((c, c1, used))
            if smt.is_if(c1):
                path.kind = "fork"
                for cs, x in _branches(c1, []):
                    if _solver(pc + cs).check() != smt.unsat:
                        path.forks.append((cs, self.explore(x, pc + cs, budget=budget)))
                return path
            c = c1
        raise ValueError("neither a loop head nor the end within the step budget")


# Proofs


class _Prover:
    """Proofs of `Implies(And(hyps + pc), correct_within(m, c, post))` along renamed paths."""

    def __init__(
        self,
        post: ExprRef,
        cuts: list[Cut],
        source: Callable[[ExprRef], kd.Proof] | None,
        hyps: list[BoolRef],
    ):
        self.post = post
        self.cuts = cuts
        self.source = source  # fuel m |-> a proof giving the cut statements at m
        self.hyps = hyps

    def goal(self, pc: list[BoolRef], m: ExprRef, c: ExprRef) -> BoolRef:
        return smt.Implies(smt.And(*self.hyps, *pc), correct_within(m, c, self.post))

    def path(self, p: Path, sub: Sub, pc: list[BoolRef], m: ExprRef) -> kd.Proof:
        def rn(t):
            return smt.substitute(t, *sub) if sub else t

        fuel = [m]
        for _ in p.steps:
            fuel.append(fuel[-1] - 1)
        if p.kind == "finished":
            end = rn(p.end)
            try:
                later = [
                    kd.prove(
                        self.goal(pc, fuel[-1], end),
                        by=[
                            correct_finished(fuel[-1], end, self.post),
                            finished.defn(end),
                        ],
                    )
                ]
            except kd.kernel.LemmaError as e:
                results = smt.simplify(Code.values(Config.code(end)))
                raise ValueError(
                    f"cannot show the postcondition for results {results}\nunder {pc}"
                ) from e
        elif p.kind == "cut":
            later = [self.cut(p.cut, rn(p.end), pc, fuel[-1])]
        else:
            later = [
                self.path(q, sub, pc + [rn(x) for x in cs], fuel[-1])
                for cs, q in p.forks
            ]
        for (c, c1, used), f in reversed(list(zip(p.steps, fuel))):
            c, c1 = rn(c), rn(c1)
            instances = [
                kd.kernel.instan(list(map(rn, a.children())), a.decl().defn)
                for a in used
            ]
            stepped = kd.prove(smt.Eq(ev.step(c), c1), by=instances)
            later = [
                kd.prove(
                    self.goal(pc, f, c),
                    by=[correct_step(f, c, self.post), halted.defn(c), stepped, *later],
                )
            ]
        return later[0]

    def cut(self, k: int, c: ExprRef, pc: list[BoolRef], m: ExprRef) -> kd.Proof:
        """At a loop head: the invariant holds, so the cut statement applies."""
        cut = self.cuts[k]
        assert self.source is not None, "a loop head with no cut statements"
        values = cut.values(c)
        target = smt.substitute(cut.template, *zip(cut.vars, values))
        same = kd.prove(smt.Eq(c, target), timeout=5000)
        inst = kd.kernel.specialize(values, cut.statement(m, self.post))
        try:
            return kd.prove(
                self.goal(pc, m, c),
                by=[self.source(m), inst, same, correct_neg(m, c, self.post)],
            )
        except kd.kernel.LemmaError as e:
            invariant = smt.substitute(cut.invariant, *zip(cut.vars, values))
            raise ValueError(
                f"cannot show the invariant of loop head {k} again: {invariant}\nunder {pc}"
            ) from e


def _induction(cuts: list[Cut], trees: list[Path], post: ExprRef) -> kd.Proof:
    """`|= ForAll([m], m >= 0, statements at m)`, by strong induction on the fuel."""

    def statements(m: ExprRef) -> BoolRef:
        return smt.And([cut.statement(m, post) for cut in cuts])

    m = smt.Int("m")
    goal = smt.ForAll([m], m >= 0, statements(m))
    (m0,), herb_m = kd.kernel.herb(goal)
    induct = induct_nat_strong(m0, statements)
    step_thm = induct.thm.arg(0).arg(0)  # the step, with the axiom's own binder names
    (n0,), herb = kd.kernel.herb(step_thm)
    ih = (
        smt.substitute_body(step_thm, n0).arg(1).arg(0)
    )  # n0 >= 0 -> ih -> statements(n0)
    prover = _Prover(post, cuts, lambda mm: kd.kernel.specialize([mm], ih), [ih])
    parts = []
    for cut, tree in zip(cuts, trees):
        statement = cut.statement(n0, post)
        vs, herb_k = kd.kernel.herb(statement)
        sub = list(zip(cut.vars, vs))
        pf = prover.path(tree, sub, [smt.substitute(cut.invariant, *sub)], n0)
        parts.append(kd.prove(smt.Implies(ih, statement), by=[herb_k, pf]))
    step = kd.prove(step_thm, by=[herb, *parts])
    return kd.prove(goal, by=[herb_m, step, induct])


def _consts_in(ts: list[ExprRef]) -> list[ExprRef]:
    out: dict[int, ExprRef] = {}
    for t in ts:
        for x in kd.utils.consts(t):
            if x.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                out.setdefault(x.get_id(), x)
    return list(out.values())


def prove_func(
    m: Machine,
    func: int,
    args: list[ExprRef],
    post: Callable[..., BoolRef],
    pre: BoolRef = smt.BoolVal(True),
    invariants: dict[int, Callable[..., BoolRef]] = {},
) -> kd.Proof:
    """
    `|= ForAll(xs + [n], pre -> correct_within(n, call, post))`, where `call`
    invokes the function at address `func` on `args`, `Val`s over the
    constants `xs`, in the machine's store. `post` gets the result `Val`s;
    `invariants[k]` gets the numeric locals at the `k`-th loop of the function,
    as payloads.
    """
    params = _consts_in(args)
    f = smt.simplify(WasmStore.funcs(m.store)[func])
    n_results = smt.simplify(FuncInst.func_results(f)).as_long()
    call = Config(
        m.store,
        Frame(-1, smt.K(Int, Val.NullRef)),
        Code.Code(stack(*reversed(args)), admins(Admin.Invoke(func))),
    )
    final = smt.Const("final", Config)
    results, s = [], Code.values(Config.code(final))
    for _ in range(n_results):
        results.append(Stack.top(s))
        s = Stack.rest(s)
    post_lam = smt.Lambda([final], post(*reversed(results)))
    fuel = smt.Int("fuel")
    theorem = smt.ForAll(
        [*params, fuel], smt.Implies(pre, correct_within(fuel, call, post_lam))
    )

    # Fresh constants for the parameters and the fuel; templates may mention the parameters.
    hs, herb = kd.kernel.herb(theorem)
    sub = list(zip([*params, fuel], hs))
    pre_h, call_h, post_h = (smt.substitute(t, *sub) for t in (pre, call, post_lam))
    renamed = {
        k: (lambda inv: lambda *vs: smt.substitute(inv(*vs), *sub))(inv)
        for k, inv in invariants.items()
    }
    explorer = _Explorer(renamed, loops(smt.simplify(FuncInst.func_body(f))), hs[:-1])
    entry = explorer.explore(call_h, [pre_h])
    trees: list[Path] = []
    while len(trees) < len(explorer.cuts):  # a loop's body may hold inner loops
        cut = explorer.cuts[len(trees)]
        trees.append(explorer.explore(cut.template, [cut.invariant], at_cut=True))
    cuts = explorer.cuts

    if cuts:
        every = _induction(cuts, trees, post_h)
        source = lambda mm: kd.kernel.instan([mm], every)  # noqa: E731
    else:
        source = None
    entry_pf = _Prover(post_h, cuts, source, []).path(entry, [], [pre_h], hs[-1])
    return kd.prove(theorem, by=[herb, entry_pf])
