---------------- MODULE GIndexAtomic ----------------
EXTENDS Naturals

VARIABLE gIndex, msgReceived, msgProcessed
vars == <<gIndex, msgReceived, msgProcessed>>
Invariant == /\ msgReceived = msgProcessed + gIndex
             /\ msgReceived >= 0
             /\ gIndex >= 0
             /\ msgProcessed >= 0
Init == /\ gIndex = 0
        /\ msgReceived = 0
        /\ msgProcessed = 0
MainStep == /\ gIndex # 0 
            /\ gIndex' = gIndex - 1
            /\ msgProcessed' = msgProcessed + 1
            /\ UNCHANGED msgReceived
IntStep == /\ gIndex' = gIndex + 1
           /\ msgReceived' = msgReceived + 1
           /\ UNCHANGED msgProcessed
Next == \/ MainStep 
        \/ IntStep
Spec == Init /\ [][Next]_vars
\* EBMC needs finitely many states, so stop after 1000 messages.
Bound == msgReceived < 1000
====================================================
