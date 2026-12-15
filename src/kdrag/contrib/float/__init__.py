"""Exploratory theory of floating-point and fixed-point arithmetic, following Flocq
(Boldo & Melquiond, *Computer Arithmetic and Formal Proofs*) in radix 2.

`bpow` powers of two and `mag`; `rnd` rounding relations; `fix` fixed-point formats;
`eft` exact additions, Fast2Sum, 2Sum, multiplication error; `prog` float programs as relations;
`cosine` the Toccata cosine; `discriminant` Kahan's discriminant; `summation`, `anysum` and `dot` Higham's bounds;
`flt` FLX/FLT formats, error bounds, and Sterbenz; `bv` two's complement bit-vectors as
integers; `fixed` bit-vector fixed-point operations proved against `fix`. See PLAN.md.
"""
