"""Legacy real arithmetic wrappers and abstraction for SMT matching."""

from kdrag import Theorem, define, define_const, prove
import kdrag.smt as smt
from kdrag.real import RFun
from kdrag.smt import (
    BoolSort,
    Consts,
    ForAll,
    Function,
    Lambda,
    RealVal,
    Reals,
    is_app,
    is_var,
)

x, y, z = Reals("x y z")
f, g = Consts("f g", RFun)

fsub = define(RFun.sexpr() + ".sub", [f, g], Lambda([x], f[x] - g[x]))
fmul = define(RFun.sexpr() + ".mul", [f, g], Lambda([x], f[x] * g[x]))
fdiv = define(RFun.sexpr() + ".div_", [f, g], Lambda([x], f[x] / g[x]))

poly = Function("poly", RFun, BoolSort())


# NReal = kd.NewType("NReal", R)

zero = define_const("R.zero", RealVal(0))


add = define("R.add", [x, y], x + y)

add_0 = prove(ForAll([x], add(x, 0) == x), by=[add.defn])
add_comm = prove(ForAll([x, y], add(x, y) == add(y, x)), by=[add.defn])
add_assoc = prove(
    ForAll([x, y, z], add(x, add(y, z)) == add(add(x, y), z)), by=[add.defn]
)


class Add:
    f = add
    comm = add_comm
    assoc = add_assoc
    e = RealVal(0)
    left_id = prove(ForAll([x], add(0, x) == x), by=[add.defn])
    right_id = prove(ForAll([x], add(x, 0) == x), by=[add.defn])


sub = define("sub", [x, y], x - y)
sub_0 = prove(ForAll([x], sub(x, 0) == x), by=[sub.defn])
sub_add = prove(
    ForAll([x, y, z], (add(x, y) == z) == (x == sub(z, y))), by=[sub.defn, add.defn]
)

mul = define("mul", [x, y], x * y)
mul_zero = prove(ForAll([x], mul(x, 0) == 0), by=[mul.defn])
one = define_const("one", RealVal(1))
mul_one = prove(ForAll([x], mul(x, one) == x), by=[mul.defn, one.defn])
one_mul = prove(ForAll([x], mul(one, x) == x), by=[mul.defn, one.defn])
mul_comm = prove(ForAll([x, y], mul(x, y) == mul(y, x)), by=[mul.defn])


# mul_assoc = kd.prove(
#    ForAll([x, y, z], mul(x, mul(y, z)) == mul(mul(x, y), z)), by=[mul.defn]
# )
@Theorem(ForAll([x, y, z], mul(x, mul(y, z)) == mul(mul(x, y), z)))
def mul_assoc(l):
    x, y, z = l.fixes()
    l.unfold()
    l.auto()


class Mul:
    f = mul
    comm = mul_comm
    assoc = mul_assoc
    e = RealVal(1)
    left_id = prove(ForAll([x], mul(1, x) == x), by=[mul.defn])
    right_id = prove(ForAll([x], mul(x, 1) == x), by=[mul.defn])


mul_distrib = prove(
    ForAll([x, y, z], mul(x, add(y, z)) == add(mul(x, y), mul(x, z))),
    by=[mul.defn, add.defn],
)


def abstract_arith(t: smt.ExprRef) -> smt.ExprRef:
    """
    Z3 has difficult ematching over arithmetic expressions.
    Abstracting them to uninterpreted functions can help.
    """
    if is_var(t):
        return t
    elif is_app(t):
        if t.decl() == (x + y).decl():
            return add(abstract_arith(t.arg(0)), abstract_arith(t.arg(1)))
        elif t.decl() == (x - y).decl():
            return sub(abstract_arith(t.arg(0)), abstract_arith(t.arg(1)))
        elif t.decl() == (x * y).decl():
            return mul(abstract_arith(t.arg(0)), abstract_arith(t.arg(1)))
        else:
            f = t.decl()
            return f(*[abstract_arith(c) for c in t.children()])
    else:
        raise Exception("unimplemented case in abstract_arith", t)
