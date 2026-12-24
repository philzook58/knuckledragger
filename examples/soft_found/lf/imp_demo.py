# from kdrag.all import *
from kdrag import Inductive
from kdrag.smt import Function, IntSort

aexp = Inductive("aexp")
aexp.declare("ANum", ("n", IntSort()))
aexp.declare("APlus", ("plus1", aexp), ("plus2", aexp))
aexp.declare("AMinus", ("minus1", aexp), ("minus2", aexp))
aexp.declare("AMult", ("mul1", aexp), ("mul2", aexp))
aexp = aexp.create()

bexp = Inductive("bexp")
bexp.declare("BTrue")
bexp.declare("BFalse")
bexp.declare("BEq", ("eq1", aexp), ("eq2", aexp))
bexp.declare("BNeq", ("neq1", aexp), ("neq2", aexp))
bexp.declare("BLe", ("le1", aexp), ("le2", aexp))
bexp.declare("BGt", ("gt1", aexp), ("gt2", aexp))
bexp.declare("BNot", ("not_", bexp))
bexp.declare("BAnd", ("and1", bexp), ("and2", bexp))
bexp = bexp.create()

aeval = Function("aeval", aexp, IntSort())
# aeval = kd.define("aeval", [a], )
