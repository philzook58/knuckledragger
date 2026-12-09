"""Existence of k-th roots of nonnegative reals, by the intermediate value theorem.

`root(x, k)` is chosen with `choose_fun`; `root_spec` says it is a
nonnegative k-th root of x when x >= 0 and k >= 1. Isabelle calls it
`root k x`; mathlib uses `x ^ (1 / k : ℝ)` through `Real.rpow`.
"""

from kdrag import Theorem, define
from kdrag.smt import And, Exists, ForAll, Ints, Lambda, Or, RealVal, Reals
from kdrag.tactics import choose_fun
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real.cont import cont_at_of_is_cont, continuous_id, is_cont_mul

from .cont import cont_on, cont_within_at_of_cont_at
from .ivt import intermediate_value_of_nested_intervals

x, r, t = Reals("x r t")
n, k = Ints("n k")


@Theorem(ForAll([x, n], x >= 1, n >= 0, x <= real.pownat(x, n + 1)))
def le_pownat_succ(l):
    """For x >= 1, x <= x^(n+1)."""
    x, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_succ(x, 0), real.pownat_zero(x)])
    j = l.fix()
    l.intros()
    # x^(j+2) = x x^(j+1) >= x x >= x.
    power = real.pownat(x, j + 1)
    l.have(x * power >= x * x, by=[])
    l.auto(by=[real.pownat_succ(x, j + 1)])


@Theorem(ForAll(n, n >= 0, real.is_cont(Lambda(t, real.pownat(t, n + 1)))))
def continuous_pownat_succ(l):
    """t^(n+1) is continuous, as a product of n + 1 copies of t."""
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.have(Lambda(t, real.pownat(t, 1)) == Lambda(t, t))
    with l:
        l.ext()
        s = l.fix()
        l.auto(by=[real.pownat_succ(s, 0), real.pownat_zero(s)])
    l.auto(by=[continuous_id])
    j = l.fix()
    l.intros()
    ident, power = Lambda(t, t), Lambda(t, real.pownat(t, j + 1))
    l.have(Lambda(t, real.pownat(t, j + 2)) == ident * power)
    with l:
        l.ext()
        s = l.fix()
        l.auto(by=[real.pownat_succ(s, j + 1), real.fmul.defn(ident, power)])
    l.auto(by=[is_cont_mul(ident, power), continuous_id])


@Theorem(
    ForAll(
        [x, n],
        x >= 0,
        n >= 0,
        Exists(r, And(r >= 0, real.pownat(r, n + 1) == x)),
    )
)
def exists_pownat_root(l):
    """Every nonnegative real has a nonnegative (n+1)-th root."""
    x, n = l.fixes()
    l.intros()
    l.cases(x == 0)
    with l:
        # 0^(n+1) = 0.
        l.exists(RealVal(0))
        l.auto(by=[real.pownat_succ(0, n)])
    with l:
        # Apply the intermediate value theorem to t^(n+1) on [0, x + 1].
        f = Lambda(t, real.pownat(t, n + 1))
        top = x + 1
        interval = real.icc(0, top)
        continuous = l.have(cont_on(f, interval))
        with l:
            l.unfold(cont_on)
            point = l.fix()
            l.intro()
            l.auto(
                by=[
                    continuous_pownat_succ(n),
                    cont_at_of_is_cont(f, point),
                    cont_within_at_of_cont_at(f, interval, point),
                ]
            )
        l.have(f[0] == 0, by=[real.pownat_succ(0, n)])
        l.have(top <= f[top], by=[le_pownat_succ(top, n)])
        ordered = l.have(RealVal(0) < top, by=[])
        straddles = l.have(
            Or(And(f[0] < x, x < f[top]), And(f[top] < x, x < f[0])), by=[]
        )
        root_x, found = l.obtain(
            l.specialize(
                intermediate_value_of_nested_intervals,
                f,
                RealVal(0),
                top,
                x,
                ordered,
                continuous,
                straddles,
            )
        )
        l.exists(root_x)
        l.auto()


(_root,), _root_spec = choose_fun(
    [x, k], Exists(r, And(r >= 0, real.pownat(r, k) == x))
)
root = define("root", [x, k], _root(x, k))


@Theorem(
    ForAll(
        [x, k],
        x >= 0,
        k >= 1,
        And(root(x, k) >= 0, real.pownat(root(x, k), k) == x),
    )
)
def root_spec(l):
    """root(x, k) is a nonnegative k-th root of x."""
    x, k = l.fixes()
    l.intros()
    l.have(
        Exists(r, And(r >= 0, real.pownat(r, k) == x)),
        by=[exists_pownat_root(x, k - 1)],
    )
    l.auto(by=[_root_spec(x, k), root.defn(x, k)])
