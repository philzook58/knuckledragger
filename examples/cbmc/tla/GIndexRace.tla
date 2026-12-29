------------------------------ MODULE GIndexRace ------------------------------
EXTENDS Naturals

CONSTANT MaxRequests
VARIABLES gIndex, requested, received, processed, pending, pc, local
vars == <<gIndex, requested, received, processed, pending, pc, local>>

\* race.c:18-30; IRQs are enabled in main and software IRQs are requested by
\* writing the CLINT MSIP bit at 0x02000000. The checked run uses two requests.
Init ==
    /\ gIndex = 0
    /\ requested = 0
    /\ received = 0
    /\ processed = 0
    /\ pending = FALSE
    /\ pc = "idle"
    /\ local = 0

\* GDB writes MSIP=1; one pending bit coalesces repeated requests.
IRQRequest ==
    /\ requested < MaxRequests
    /\ ~pending
    /\ pending' = TRUE
    /\ requested' = requested + 1
    /\ UNCHANGED <<gIndex, received, processed, pc, local>>

\* race.c:16-19, disassembly 0x80000018-0x80000044. The handler clears
\* MSIP, increments gIndex, and returns with mret before main resumes.
InterruptHandler ==
    /\ pending
    /\ pending' = FALSE
    /\ gIndex' = gIndex + 1
    /\ received' = received + 1
    /\ UNCHANGED <<requested, processed, pc, local>>

\* race.c:25-26, disassembly 0x80000064. The earlier if-test at 0x58
\* is omitted because the model has no decrements from zero and IRQs only add.
MainLoad ==
    /\ pc = "idle"
    /\ gIndex > 0
    /\ local' = gIndex
    /\ pc' = "store"
    /\ UNCHANGED <<gIndex, requested, received, processed, pending>>

\* race.c:26, disassembly 0x80000066-0x80000072. An IRQ can run between
\* the load and this stale store. Count the completed decrement operation.
MainStore ==
    /\ pc = "store"
    /\ gIndex' = local - 1
    /\ processed' = processed + 1
    /\ pc' = "idle"
    /\ UNCHANGED <<requested, received, pending, local>>

Next == IRQRequest \/ InterruptHandler \/ MainLoad \/ MainStore
Spec == Init /\ [][Next]_vars
TypeOK ==
    /\ gIndex \in 0..MaxRequests
    /\ requested \in 0..MaxRequests
    /\ received \in 0..MaxRequests
    /\ processed \in 0..MaxRequests
    /\ pending \in BOOLEAN
    /\ pc \in {"idle", "store"}
    /\ local \in 0..MaxRequests
Balance == received = processed + gIndex
=============================================================================
