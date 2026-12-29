from importlib import import_module
from pathlib import Path

import pytest

import kdrag as kd
import kdrag.solvers.tla as sany
from kdrag import smt
from kdrag.contrib.cbmc import tla

CLOCK = r"""
---- MODULE HourClock ----
EXTENDS Naturals
VARIABLE hr
HCini == hr \in (1 .. 12)
HCnxt == hr' = IF hr = 12 THEN 1 ELSE hr + 1
HC == HCini /\ [][HCnxt]_hr
Ticks == <>(hr = 12)
Wraps == [][hr' < hr => hr = 12]_hr
====
"""

MUTEX = r"""
---- MODULE Mutex ----
EXTENDS Naturals
CONSTANT N
VARIABLES pc, lock
Proc == 1 .. N
Init == pc = [p \in Proc |-> "idle"] /\ lock = FALSE
Enter(p) == /\ pc[p] = "idle" /\ ~lock
            /\ lock' = TRUE /\ pc' = [pc EXCEPT ![p] = "cs"]
Leave(p) == /\ pc[p] = "cs"
            /\ lock' = FALSE /\ pc' = [pc EXCEPT ![p] = "idle"]
Next == \E p \in Proc : Enter(p) \/ Leave(p)
Mutex == \A p, q \in Proc : pc[p] = "cs" /\ pc[q] = "cs" => p = q
====
"""

# https://learntla.com: both processes can check the balance before either withdraws.
WIRE = r"""
---- MODULE wire ----
EXTENDS Integers
(*--algorithm wire
  variables
    people = {"alice", "bob"},
    acc = [p \in people |-> 5],
define
    NoOverdrafts == \A p \in people: acc[p] >= 0
end define;
process Wire \in 1..2
    variables
        sender = "alice",
        receiver = "bob",
        amount \in 1..acc[sender];
begin
    CheckFunds:
        if amount <= acc[sender] then
    Withdraw:
            acc[sender] := acc[sender] - amount;
    Deposit:
            acc[receiver] := acc[receiver] + amount;
        end if;
end process;
end algorithm;*)
====
"""


def load(
    path: Path,
    name: str,
    module: str,
    config: str,
    *,
    pcal: bool = False,
    int_width: int | None = None,
) -> tla.Model:
    spec = path / f"{name}.tla"
    spec.write_text(module)
    if pcal:
        sany.pluscal_translate(str(spec))
    spec.with_suffix(".cfg").write_text(config)
    return tla.load(spec, int_width=int_width)


def test_agrees_with_sany(tmp_path: Path):
    """EBMC's transition is the action that solvers.tla reads, or a stutter."""
    clock = load(tmp_path, "HourClock", CLOCK, "SPECIFICATION HC INVARIANT HCini")
    module = sany.Module.of_file(str(tmp_path / "HourClock.tla"))
    hr = module.Var("hr", smt.IntSort())
    s, t = smt.Consts("s t", clock.State)

    def at(action: str) -> smt.ExprRef:
        return smt.substitute(
            module.action(action),
            (hr, clock.value(s, "hr")),
            (sany.prime(hr), clock.value(t, "hr")),
        )

    stutter = clock.value(t, "hr") == clock.value(s, "hr")
    goal = smt.ForAll(
        [s, t], clock.safe(s), clock.step(s, t), smt.Or(at("HCnxt"), stutter)
    )
    kd.prove(goal, unfold=[clock.safe, clock.step])
    kd.prove(smt.ForAll([s], clock.safe(s), at("HCini")), unfold=[clock.safe])


def test_wrong_clock(tmp_path: Path):
    # EBMC assumes hr <= 12 in every state. That must not hide the step to 13.
    wrong = CLOCK.replace("IF hr = 12", "IF hr = 13")
    clock = load(tmp_path, "HourClock", wrong, "SPECIFICATION HC INVARIANT HCini")
    with pytest.raises(kd.kernel.LemmaError):
        clock.prove_invariants()


def test_action_property(tmp_path: Path):
    config = "SPECIFICATION HC INVARIANT HCini PROPERTY Wraps"
    load(tmp_path, "HourClock", CLOCK, config).prove_invariants()
    wrong = CLOCK.replace("=> hr = 12", "=> hr = 11")
    with pytest.raises(kd.kernel.LemmaError):
        load(tmp_path, "HourClock", wrong, config).prove_invariants()


def test_liveness_is_refused(tmp_path: Path):
    with pytest.raises(NotImplementedError, match="Ticks is not an invariant"):
        load(tmp_path, "HourClock", CLOCK, "SPECIFICATION HC PROPERTY Ticks")


def test_mutex(tmp_path: Path):
    config = "INIT Init NEXT Next INVARIANT Mutex CONSTANT N = 3"
    mutex = load(tmp_path, "Mutex", MUTEX, config)
    assert set(mutex.variables) == {"pc[1]", "pc[2]", "pc[3]", "lock"}
    with pytest.raises(kd.kernel.LemmaError):
        mutex.prove_invariants()  # true, but not inductive

    def locked(s: smt.ExprRef) -> smt.BoolRef:
        """Whoever is in the critical section holds the lock."""
        cs = [mutex.value(s, f"pc[{p}]") == mutex.atoms["cs"] for p in (1, 2, 3)]
        return smt.Implies(smt.Or(*cs), mutex.value(s, "lock"))

    mutex.prove_invariants(locked)


def test_wire(tmp_path: Path):
    config = "SPECIFICATION Spec INVARIANT NoOverdrafts"
    wire = load(tmp_path, "wire", WIRE, config, pcal=True)
    states = [smt.Const(f"s{i}", wire.State) for i in range(5)]
    run = [wire.init(states[0]), *map(wire.step, states, states[1:])]
    solver = smt.Solver()
    solver.set("timeout", 10000)
    solver.add(*map(kd.rewrite.unfold, run))
    assert solver.check(wire.value(states[-1], "acc[alice]") < 0) == smt.sat

    # Checking and withdrawing in one step fixes it.
    fixed = WIRE.replace("    Withdraw:\n", "")
    wire = load(tmp_path, "wire", fixed, config, pcal=True, int_width=8)

    def money(s: smt.ExprRef) -> smt.BoolRef:
        """The accounts and the wires in flight add up to 10."""

        def value(name: str) -> smt.BitVecRef:
            return wire.value(s, name, bits=8)

        def in_flight(p: int) -> smt.BitVecRef:
            sent = value(f"pc[{p}]") == wire.atoms["Deposit"]
            return smt.If(sent, value(f"amount[{p}]"), 0)

        alice, bob = value("acc[alice]"), value("acc[bob]")
        return smt.And(
            alice + bob + in_flight(1) + in_flight(2) == 10,
            *(smt.And(0 <= account, account <= 10) for account in (alice, bob)),
            *(value(f"sender[{p}]") == wire.atoms["alice"] for p in (1, 2)),
            *(value(f"receiver[{p}]") == wire.atoms["bob"] for p in (1, 2)),
        )

    wire.prove_invariants(money)


@pytest.mark.parametrize("example", ["hour_clock", "gindex", "memcpy", "duplicates"])
def test_example(example: str):
    import_module(f"examples.cbmc.tla.{example}").main()
