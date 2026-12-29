---- MODULE duplicates ----
EXTENDS Integers, TLC

\* From https://learntla.com. EBMC has no Sequences, so seq is a function.
CONSTANT N

(*--algorithm dup
  variable seq \in [1..N -> 1..3];
  index = 1;
  seen = {};
  is_unique = TRUE;

begin
  Iterate:
    while index <= N do
      if seq[index] \notin seen then
        seen := seen \union {seq[index]};
      else
        is_unique := FALSE;
      end if;
      index := index + 1;
    end while;
end algorithm; *)
\* BEGIN TRANSLATION
VARIABLES pc, seq, index, seen, is_unique

vars == << pc, seq, index, seen, is_unique >>

Init == (* Global variables *)
        /\ seq \in [1..N -> 1..3]
        /\ index = 1
        /\ seen = {}
        /\ is_unique = TRUE
        /\ pc = "Iterate"

Iterate == /\ pc = "Iterate"
           /\ IF index <= N
                 THEN /\ IF seq[index] \notin seen
                            THEN /\ seen' = (seen \union {seq[index]})
                                 /\ UNCHANGED is_unique
                            ELSE /\ is_unique' = FALSE
                                 /\ seen' = seen
                      /\ index' = index + 1
                      /\ pc' = "Iterate"
                 ELSE /\ pc' = "Done"
                      /\ UNCHANGED << index, seen, is_unique >>
           /\ seq' = seq

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Iterate
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION

IsCorrect == pc = "Done" =>
  (is_unique <=> \A i, j \in 1..N : i # j => seq[i] # seq[j])
====
