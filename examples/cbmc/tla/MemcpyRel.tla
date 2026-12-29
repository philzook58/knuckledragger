------------------------------ MODULE MemcpyRel ------------------------------
EXTENDS Naturals, FiniteSets

(***************************************************************************
A finite-state TLA+ model of your memcpy-like transition system.
Addresses and values are bounded naturals (TLC-friendly abstraction).
***************************************************************************)

CONSTANTS ADDR_MAX, VAL_MAX, INIT_SRC, INIT_DST, INIT_LEN

AddrSet == 0..ADDR_MAX
ValSet  == 0..VAL_MAX

VARIABLES pc, src, dst, len, ram, src0, dst0, len0, ram0

vars == <<pc, src, dst, len, ram, src0, dst0, len0, ram0>>

Inc(a) == (a + 1) % (ADDR_MAX + 1)

WrittenSet(k, d) ==
  {(d + i) % (ADDR_MAX + 1) : i \in {j \in AddrSet : j < k}}

Copied == len0 - len

Init ==
  /\ pc = "mycpy"
  /\ src = INIT_SRC
  /\ dst = INIT_DST
  /\ len = INIT_LEN
  /\ ram = [a \in AddrSet |-> a % (VAL_MAX + 1)]
  /\ src0 = src
  /\ dst0 = dst
  /\ len0 = len
  /\ ram0 = ram

MycpyLoop ==
  /\ pc = "mycpy"
  /\ pc' = "loop"
  /\ len' = len
  /\ src' = src
  /\ dst' = dst
  /\ ram' = ram
  /\ UNCHANGED <<src0, dst0, len0, ram0>>

LoopLoop ==
  /\ pc = "loop"
  /\ len > 1
  /\ pc' = "loop"
  /\ len' = len - 1
  /\ src' = Inc(src)
  /\ dst' = Inc(dst)
  /\ ram' = [ram EXCEPT ![dst] = ram[src]]
  /\ UNCHANGED <<src0, dst0, len0, ram0>>

LoopDone ==
  /\ pc = "loop"
  /\ len = 1
  /\ pc' = "done"
  /\ len' = 0
  /\ src' = Inc(src)
  /\ dst' = Inc(dst)
  /\ ram' = [ram EXCEPT ![dst] = ram[src]]
  /\ UNCHANGED <<src0, dst0, len0, ram0>>

DoneStutter ==
  /\ pc = "done"
  /\ UNCHANGED vars

Next == MycpyLoop \/ LoopDone \/ LoopLoop \/ DoneStutter

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ pc \in {"mycpy", "loop", "done"}
  /\ src \in AddrSet
  /\ dst \in AddrSet
  /\ len \in Nat
  /\ len <= len0
  /\ ram \in [AddrSet -> ValSet]
  /\ src0 \in AddrSet
  /\ dst0 \in AddrSet
  /\ len0 \in Nat
  /\ ram0 \in [AddrSet -> ValSet]

WriteFootprintInv ==
  /\ Copied \in Nat
  /\ \A a \in AddrSet :
       ~(a \in WrittenSet(Copied, dst0)) => ram[a] = ram0[a]

CopyPrefixInv ==
  /\ Copied \in Nat
  /\ \A i \in 0..(Copied - 1) :
       ram[(dst0 + i) % (ADDR_MAX + 1)] = ram0[(src0 + i) % (ADDR_MAX + 1)]

TerminationShape == (pc = "done") => (len = 0)

=============================================================================
