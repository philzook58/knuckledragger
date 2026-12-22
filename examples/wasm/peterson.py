"""Peterson's mutual exclusion, by visiting every reachable state.

Each thread i, with j the other one, loops forever:

    flag[i] = True          # Flag
    turn = j                # Turn
    while flag[j]:          # ReadFlag
        if turn != j:       # ReadTurn
            break
    critical section        # Critical
    flag[i] = False

Every line is one atomic step, and the scheduler runs either thread at each step.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.modelcheck import Unsafe, model_check
from kdrag.smt import And, If, Not

PC = kd.Enum("PetersonPC", "Flag Turn ReadFlag ReadTurn Critical")
State = kd.Struct(
    "Peterson",
    ("pc0", PC),
    ("pc1", PC),
    ("flag0", smt.BoolSort()),
    ("flag1", smt.BoolSort()),
    ("turn", smt.BoolSort()),  # False: thread 0, True: thread 1
)
s = smt.Const("s", State)


def thread(i: int, first, second) -> smt.ExprRef:
    """One step of thread i from s, which begins with lines first and second."""
    pc, flag = (s.pc0, s.flag0) if i == 0 else (s.pc1, s.flag1)
    other_flag = s.flag1 if i == 0 else s.flag0
    other = smt.BoolVal(i == 0)

    def goto(pc, flag=flag, turn=s.turn):
        if i == 0:
            return State(pc, s.pc1, flag, s.flag1, turn)
        return State(s.pc0, pc, s.flag0, flag, turn)

    after = {first: second, second: PC.ReadFlag}
    return kd.cond(
        (pc == PC.Flag, goto(after[PC.Flag], flag=smt.BoolVal(True))),
        (pc == PC.Turn, goto(after[PC.Turn], turn=other)),
        (pc == PC.ReadFlag, goto(If(other_flag, PC.ReadTurn, PC.Critical))),
        (pc == PC.ReadTurn, goto(If(s.turn == other, PC.ReadFlag, PC.Critical))),
        default=goto(first, flag=smt.BoolVal(False)),
    )


mutex = kd.define(
    "peterson.mutex", [s], Not(And(s.pc0 == PC.Critical, s.pc1 == PC.Critical))
)


def start(first):
    """Neither thread wants in; turn is arbitrary."""
    no = smt.BoolVal(False)
    return [State(first, first, no, no, smt.BoolVal(turn)) for turn in (False, True)]


thread0 = kd.define("peterson.thread0", [s], thread(0, PC.Flag, PC.Turn))
thread1 = kd.define("peterson.thread1", [s], thread(1, PC.Flag, PC.Turn))

# On every trace, at every time, at most one thread is in the critical section.
mutual_exclusion = model_check(start(PC.Flag), [thread0, thread1], mutex)

# Setting turn before flag looks just as good, and is wrong.
swapped0 = kd.define("peterson.swapped0", [s], thread(0, PC.Turn, PC.Flag))
swapped1 = kd.define("peterson.swapped1", [s], thread(1, PC.Turn, PC.Flag))


def swapped_counterexample() -> str:
    try:
        model_check(start(PC.Turn), [swapped0, swapped1], mutex)
    except Unsafe as e:
        return str(e)
    raise AssertionError("the swapped version is unsafe")


if __name__ == "__main__":
    print(mutual_exclusion)
    print(swapped_counterexample())
