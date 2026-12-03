# Types: Type Systems (partial translation of Software Foundations PLF, Types.v)
# A typed arithmetic language with booleans and naturals, and type preservation.

from kdrag import Enum, Inductive, Lemma, inductive, prove
from kdrag.smt import BoolSort, Consts, ForAll, Function, Lambda

tm = Inductive("tm")
tm.declare("tru")
tm.declare("fls")
tm.declare("ite", ("ite_c", tm), ("ite_t", tm), ("ite_e", tm))
tm.declare("zro")
tm.declare("scc", ("scc_t", tm))
tm.declare("prd", ("prd_t", tm))
tm.declare("iszro", ("iszro_t", tm))
tm = tm.create()
tru, fls, zro = tm.tru, tm.fls, tm.zro
ite, scc, prd, iszro = tm.ite, tm.scc, tm.prd, tm.iszro
ty = Enum("ty", "TBool TNat")
TBool, TNat = ty.TBool, ty.TNat

t, t1, t2, t3, c, c1, v = Consts("t t1 t2 t3 c c1 v", tm)
T = Consts("T", ty)[0]

nvalue = Function("nvalue", tm, BoolSort())
nvalue = inductive(
    nvalue,
    nv_0=nvalue(zro),
    nv_succ=ForAll([t], nvalue(t), nvalue(scc(t))),
)

step = Function("step", tm, tm, BoolSort())
step = inductive(
    step,
    ST_IfTrue=ForAll([t1, t2], step(ite(tru, t1, t2), t1)),
    ST_IfFalse=ForAll([t1, t2], step(ite(fls, t1, t2), t2)),
    ST_If=ForAll([c, c1, t1, t2], step(c, c1), step(ite(c, t1, t2), ite(c1, t1, t2))),
    ST_Succ=ForAll([t1, t2], step(t1, t2), step(scc(t1), scc(t2))),
    ST_Pred0=step(prd(zro), zro),
    ST_PredSucc=ForAll([v], nvalue(v), step(prd(scc(v)), v)),
    ST_Pred=ForAll([t1, t2], step(t1, t2), step(prd(t1), prd(t2))),
    ST_Iszero0=step(iszro(zro), tru),
    ST_IszeroSucc=ForAll([v], nvalue(v), step(iszro(scc(v)), fls)),
    ST_Iszero=ForAll([t1, t2], step(t1, t2), step(iszro(t1), iszro(t2))),
)

has_type = Function("has_type", tm, ty, BoolSort())
has_type = inductive(
    has_type,
    T_True=has_type(tru, TBool),
    T_False=has_type(fls, TBool),
    T_If=ForAll(
        [t1, t2, t3, T],
        has_type(t1, TBool),
        has_type(t2, T),
        has_type(t3, T),
        has_type(ite(t1, t2, t3), T),
    ),
    T_0=has_type(zro, TNat),
    T_Succ=ForAll([t1], has_type(t1, TNat), has_type(scc(t1), TNat)),
    T_Pred=ForAll([t1], has_type(t1, TNat), has_type(prd(t1), TNat)),
    T_Iszero=ForAll([t1], has_type(t1, TNat), has_type(iszro(t1), TBool)),
)
rules = list(has_type.rules.values())

# Preservation, by rule induction on the typing derivation with t' generalized.
ind = has_type.induct(Lambda([t, T], ForAll([t1], step(t, t1), has_type(t1, T))))
l = Lemma(ind.thm.arg(0))  # one obligation per typing rule
l.split()
for _ in rules:
    # invert the step from each typed term, then retype the result with the rules
    l.auto(by=[step.cases, has_type.cases, *rules])
ind_cases = l.qed()
preservation = prove(
    ForAll([t, T, t1], has_type(t, T), step(t, t1), has_type(t1, T)),
    by=[ind, ind_cases],
)
print(preservation)
