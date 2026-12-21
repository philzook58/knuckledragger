"""Term rewriting and equational logic following Baader and Nipkow,
*Term Rewriting and All That* (TRAAT).

Chapter 2, abstract reduction systems, is built per sort by factories:

- `ars.ars(T)`: closures, confluence and normal forms (§2.1)
- `wf.wf(T)`: termination and well-founded induction (§2.2);
  `wf.measure(T)`: finitely branching reductions and measures (§2.2–2.3)
- `lex.prod_lex(A, B)`, `lex.seq_lex(A)`: lexicographic orders (§2.4)
- `multiset.multiset(A)`: the multiset order (§2.5);
  `multiset.multiset_wf(A)`: its termination (Theorem 2.5.5)
- `orders`: executable ordering functions (§2.6)
- `confluence.confluence(T)`: Newman's lemma, strong confluence and
  commutation (§2.7)

`term` has first-order terms, substitutions and evaluation (Ch. 3). Terms
follow the Isabelle AFP entry ``First_Order_Terms``. No axioms are added: the
mutual induction principle for terms is derived in `term`.
"""
