"""Real completeness results for sets and sequences."""

from kdrag import Theorem
from kdrag.smt import Exists, ForAll
from kdrag.real import rseq, rset
from kdrag.real.rset import (
    exists_between_seq as exists_between_seq,
    exists_is_glb_of_bdd_below as exists_is_glb_of_bdd_below,
    exists_is_lub_of_bdd_above as exists_is_lub_of_bdd_above,
    nonempty_iinter_icc_of_nested as nonempty_iinter_icc_of_nested,
    x,
)


@Theorem(
    ForAll(
        rseq.a,
        rseq.is_monotone(rseq.a),
        rset.bdd_above(rseq.range_nonneg(rseq.a)),
        Exists(x, rseq.has_lim(rseq.a, x)),
    )
)
def exists_has_lim_of_monotone_of_bdd_above(l):
    a = l.fix()
    l.intros()
    values = rseq.range_nonneg(a)
    l.have(values[a[0]], by=[rseq.range_nonneg.defn(a)])
    l.have(Exists(x, values[x]), by=[])
    supremum = l.have(
        Exists(x, rset.is_lub(values, x)), by=[exists_is_lub_of_bdd_above(values)]
    )
    s, _ = l.obtain(supremum)
    l.exists(s)
    l.auto(by=[rseq.has_lim_of_monotone_of_is_lub(a, s)])
