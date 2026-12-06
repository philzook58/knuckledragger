"""Shared real-analysis primitives.

Re-export the existing definitions so analysis proofs and older clients use
the same SMT symbols.
"""

from kdrag.contrib.junk_drawer.real import (
    R as R,
    RFun as RFun,
    RSeq as RSeq,
    RSet as RSet,
    abs as abs,
    abs_mul as abs_mul,
    abs_pos as abs_pos,
    cont_at as cont_at,
    has_lim_at as has_lim_at,
    is_cont as is_cont,
    pownat as pownat,
    pownat_succ as pownat_succ,
    pownat_zero as pownat_zero,
)
