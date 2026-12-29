r"""Prove invariants of finite TLA+ models read by EBMC.

``cbmcpy.get_tla_transition_system`` (``kdrag-cbmc`` 0.3.0 or later) translates a
TLA+ module and its TLC configuration without Java. :func:`reflect` turns the
result into definitions. Here is the hour clock of *Specifying Systems*:

>>> import pathlib, tempfile
>>> import kdrag as kd
>>> from kdrag import smt
>>> spec = pathlib.Path(tempfile.mkdtemp()) / "HourClock.tla"
>>> _ = spec.write_text(r'''
... ---- MODULE HourClock ----
... EXTENDS Naturals
... VARIABLE hr
... HCini == hr \in (1 .. 12)
... HCnxt == hr' = IF hr = 12 THEN 1 ELSE hr + 1
... HC == HCini /\ [][HCnxt]_hr
... THEOREM HC => []HCini
... ====
... ''')
>>> _ = spec.with_suffix(".cfg").write_text("SPECIFICATION HC INVARIANT HCini")
>>> clock = load(spec)
>>> clock.variables
{'hr': hr}
>>> always = clock.prove_invariants()
>>> always.thm
ForAll([trace, i],
       Implies(And(HourClock...behavior(trace), i >= 0),
               HourClock...safe(trace[i])))

``safe`` says that the state satisfies every property of the configuration, so
this is ``HC => []HCini``. It unfolds to what the module says about ``hr``:

>>> s = smt.Const("s", clock.State)
>>> hr = clock.value(s, "hr")
>>> _ = kd.prove(smt.ForAll([s], clock.safe(s), smt.And(1 <= hr, hr <= 12)),
...              unfold=[clock.safe])
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import count
from os import PathLike
from typing import TYPE_CHECKING, Callable, Sequence

import kdrag as kd
from kdrag import smt
from kdrag.int import induct_nat

from . import _resize
from .ebmc import _Lowering

if TYPE_CHECKING:
    import cbmcpy as cp


@dataclass(frozen=True)
class Model:
    """One finite instance of a TLA+ module: the configuration fixes the constants.

    Functions, records, tuples and sets are flattened into one variable per
    component, named as in ``pc[1]``, ``rec[tag]`` and ``seen{0}``. Integers are
    signed bitvectors just wide enough for the values EBMC computed. Strings and
    model values are numbered, and ``atoms`` has their numbers.

    A state also has the auxiliary fields ``tla_branch``, the action that the
    next step takes, and ``tla_error_seen``. EBMC sets the latter after an
    evaluation error or a step out of the types in the configuration, and
    from then on its properties say nothing. ``safe`` excludes that.
    """

    State: smt.DatatypeSortRef
    variables: dict[str, smt.FuncDeclRef]  # State -> value for each accessor
    integers: frozenset[str]  # the variables that are TLA+ integers
    atoms: dict[str, smt.ExprRef]  # numbers of the strings and model values
    init: smt.FuncDeclRef  # State -> Bool
    step: smt.FuncDeclRef  # (State, State) -> Bool, i.e. [Next]_vars
    properties: dict[str, smt.FuncDeclRef]  # State -> Bool, as given by EBMC
    safe: smt.FuncDeclRef  # State -> Bool
    behavior: smt.FuncDeclRef  # Array(Int, State) -> Bool

    def value(
        self, state: smt.ExprRef, name: str, *, bits: int | None = None
    ) -> smt.ExprRef:
        """The value of a variable, with TLA+ integers as Int.

        Sums of these are slow for z3. ``bits`` gives a sign-extended bitvector
        instead; bound the values so that the sum cannot wrap.
        """
        value = self.variables[name](state)
        if name not in self.integers:
            return value
        if bits is None:
            return smt.BV2Int(value, is_signed=True)
        if bits < value.size():
            raise ValueError(f"{name} has {value.size()} bits, more than {bits}")
        return _resize(value, bits, signed=True)

    def prove_invariants(
        self,
        strengthen: Callable[[smt.ExprRef], smt.BoolRef] | None = None,
        by: Sequence[kd.Proof] = (),
    ) -> kd.Proof:
        """Prove that every state of every behavior is ``safe``.

        If ``safe`` is not inductive, pass another fact about a state as
        ``strengthen``. The theorem then has it as a second conjunct.
        """

        def inv(state: smt.ExprRef) -> smt.BoolRef:
            if strengthen is None:
                return self.safe(state)
            return smt.And(self.safe(state), strengthen(state))

        s, t = smt.Consts("s t", self.State)
        unfold = [self.init, self.step, self.safe]
        base = kd.prove(smt.ForAll([s], self.init(s), inv(s)), by=by, unfold=unfold)
        preserve = kd.prove(
            smt.ForAll([s, t], inv(s), self.step(s, t), inv(t)), by=by, unfold=unfold
        )

        trace = smt.Const("trace", smt.ArraySort(smt.IntSort(), self.State))
        i = smt.Int("i")
        l = kd.Lemma(
            smt.ForAll([trace, i], smt.And(self.behavior(trace), i >= 0), inv(trace[i]))
        )
        trace, i = l.fixes()
        assert isinstance(trace, smt.ArrayRef)
        l.intros()
        behavior = self.behavior.defn(trace)
        n = smt.Int("n")
        keep = smt.ForAll(
            [n], n >= 0, self.behavior(trace), inv(trace[n]), inv(trace[n + 1])
        ).fun(lambda n, goal: goal.by(behavior, preserve(trace[n], trace[n + 1])))
        l.auto(
            by=[behavior, base(trace[0]), keep, induct_nat(i, lambda n: inv(trace[n]))]
        )
        return l.qed()


_namespaces = count()


def load(
    file: str | PathLike[str],
    *,
    config: str | PathLike[str] | None = None,
    int_width: int | None = None,
    strict: bool = False,
) -> Model:
    """Read a TLA+ module. ``config`` defaults to the ``.cfg`` file next to it."""
    import cbmcpy as cp

    return reflect(
        cp.get_tla_transition_system(
            str(file),
            config=None if config is None else str(config),
            int_width=int_width,
            strict=strict,
        )
    )


def reflect(system: cp.transition_systemt) -> Model:
    """Reflect the result of ``cbmcpy.get_tla_transition_system``."""
    import cbmcpy as cp

    lower = _Lowering(cp)
    table = system.symbol_table
    symbols = [table[name] for name in sorted(table)]
    for variable in system.state_variables():
        lower.signal(variable.identifier(), variable.type())
    relation = system.trans_expr
    initial = lower.term(relation.init())
    # The finite domains of the variables. EBMC assumes them in every state;
    # here they are part of ``safe`` instead, and proved.
    domains = lower.term(relation.invar())
    transition = lower.term(relation.trans(), allow_next=True)
    properties = {}
    for symbol in symbols:
        if symbol.is_property:
            if symbol.value.id() != cp.ID_G:
                raise NotImplementedError(
                    f"{symbol.pretty_name} is not an invariant; only INVARIANT "
                    "and [][A]_v properties are supported"
                )
            (body,) = symbol.value.operands()
            properties[symbol.pretty_name] = lower.term(body)

    prefix = f"{system.main_symbol.pretty_name}.{next(_namespaces)}"

    def short(name: str) -> str:
        return name if name.startswith("$choice.") else table[name].pretty_name

    State, accessors = lower.struct(f"{prefix}.State", short)
    s, t = smt.Consts("s t", State)
    trace = smt.Const("trace", smt.ArraySort(smt.IntSort(), State))
    i = smt.Int("i")
    init = kd.define(f"{prefix}.init", s, lower.at(initial, accessors, s))
    step = kd.define(f"{prefix}.step", [s, t], lower.at(transition, accessors, s, t))
    props = {
        name: kd.define(f"{prefix}.{name}", s, lower.at(body, accessors, s))
        for name, body in properties.items()
    }
    variables = {short(name): f for name, f in accessors.items() if "::var::" in name}
    no_errors = [
        smt.Not(f(s))
        for name, f in accessors.items()
        if name.endswith("::aux::error_seen")
    ]
    safe = kd.define(
        f"{prefix}.safe",
        s,
        smt.And(
            lower.at(domains, accessors, s),
            *no_errors,
            *(lower.at(body, accessors, s) for body in properties.values()),
        ),
    )
    behavior = kd.define(
        f"{prefix}.behavior",
        trace,
        smt.And(init(trace[0]), smt.ForAll([i], i >= 0, step(trace[i], trace[i + 1]))),
    )
    atoms = {
        symbol.pretty_name.strip('"'): lower.term(symbol.value)
        for symbol in symbols
        if symbol.name.startswith("tla::atom::")
    }
    integers = frozenset(
        short(v.identifier())
        for v in system.state_variables()
        if v.type().id() == cp.ID_signedbv
    )
    return Model(State, variables, integers, atoms, init, step, props, safe, behavior)
