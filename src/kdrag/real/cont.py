"""Continuity and limit lemmas for real functions.

Prove pointwise closure first, then derive global continuity and limit rules.
"""

from kdrag import Theorem, prove
from kdrag.smt import (
    And,
    Consts,
    Exists,
    ForAll,
    Lambda,
    Real,
    RealVal,
    Reals,
    Store,
)
from kdrag.real import (
    RFun,
    abs,
    abs_add,
    abs_mul,
    abs_pos,
    cont_at,
    has_lim_at,
    is_cont,
    min,
)

f, g = Consts("f g", RFun)
x, p, L, M = Reals("x p L M")

cont_at_of_is_cont = prove(
    ForAll([f, x], is_cont(f), cont_at(f, x)),
    by=[is_cont.defn],
)


@Theorem(ForAll([f, x], cont_at(f, x), has_lim_at(f, x, f[x])))
def has_lim_at_of_cont_at(l):
    f, x = l.fixes()
    l.unfold(cont_at, has_lim_at)
    continuity = l.intro()
    eps = l.fix()
    l.intro()
    # Reuse continuity's delta for the punctured neighborhood.
    continuity = l.specialize(continuity, eps)
    d, y = Reals("delta y")
    witness = l.have(
        Exists(d, d > 0, ForAll(y, abs(x - y) < d, abs(f[x] - f[y]) < eps)), by=[]
    )
    l.clear(continuity)
    delta, _ = l.obtain(witness)
    l.exists(delta)
    l.auto(by=[abs.defn])


@Theorem(ForAll([f, g, p], cont_at(f, p), cont_at(g, p), cont_at(f + g, p)))
def cont_at_add(l):
    f, g, p = l.fixes()
    l.unfold(cont_at)
    hf, hg = l.intros()
    eps = l.fix()
    l.intro()
    # Each summand gets half the error budget.
    hf = l.specialize(hf, eps / 2)
    hg = l.specialize(hg, eps / 2)
    d, y = Reals("delta y")
    witness_f = l.have(
        Exists(d, d > 0, ForAll(y, abs(p - y) < d, abs(f[p] - f[y]) < eps / 2)), by=[]
    )
    l.clear(hf)
    d1, _ = l.obtain(witness_f)
    witness_g = l.have(
        Exists(d, d > 0, ForAll(y, abs(p - y) < d, abs(g[p] - g[y]) < eps / 2)), by=[]
    )
    l.clear(hg)
    d2, _ = l.obtain(witness_g)
    # The smaller radius satisfies both continuity bounds.
    l.exists(min(d1, d2))
    l.auto(by=[abs.defn, min.defn])


@Theorem(ForAll([f, g, p], cont_at(f, p), cont_at(g, p), cont_at(f * g, p)))
def cont_at_mul(l):
    f, g, p = l.fixes()
    l.unfold(cont_at)
    hf, hg = l.intro(), l.intro()
    eps = l.fix()
    l.intro()
    # Keep both errors below one and control the product error.
    # Name the bound so its division stays out of later goals.
    e = Real("e")
    bound = l.have(
        Exists(e, e > 0, e <= 1, 2 * e * (abs(f[p]) + abs(g[p]) + 1) <= eps)
    )
    with l:
        l.exists(min(1, eps / (2 * (abs(f[p]) + abs(g[p]) + 1))))
        l.auto(by=[abs.defn, min.defn])
    eta, _ = l.obtain(bound)
    hf = l.specialize(hf, eta)
    hg = l.specialize(hg, eta)
    d, y = Reals("delta y")
    witness_f = l.have(
        Exists(d, d > 0, ForAll(y, abs(p - y) < d, abs(f[p] - f[y]) < eta)), by=[]
    )
    l.clear(hf)
    d1, _ = l.obtain(witness_f)
    witness_g = l.have(
        Exists(d, d > 0, ForAll(y, abs(p - y) < d, abs(g[p] - g[y]) < eta)), by=[]
    )
    l.clear(hg)
    d2, _ = l.obtain(witness_g)
    l.exists(min(d1, d2))
    l.split()
    l.auto(by=[min.defn])
    y = l.fix()
    l.intro()
    l.have(And(abs(p - y) < d1, abs(p - y) < d2), by=[min.defn])
    l.have(abs(f[p] - f[y]) < eta, by=[])
    l.have(abs(g[p] - g[y]) < eta, by=[])
    # Split the error as f(p)(g(p) - g(y)) + g(y)(f(p) - f(y)) and bound each term.
    a, b = f[p] * (g[p] - g[y]), g[y] * (f[p] - f[y])
    l.have(f[p] * g[p] - f[y] * g[y] == a + b, by=[])
    l.have(abs(a) <= abs(f[p]) * eta, by=[abs_mul(f[p], g[p] - g[y]), abs_pos(f[p])])
    l.have(abs(g[y]) <= abs(g[p]) + eta, by=[abs.defn])
    l.have(
        abs(b) <= (abs(g[p]) + eta) * eta,
        by=[abs_mul(g[y], f[p] - f[y]), abs_pos(g[y]), abs_pos(f[p] - f[y])],
    )
    l.auto(by=[abs_add(a, b), abs_pos(f[p]), abs_pos(g[p])])


@Theorem(ForAll([f, g], is_cont(f), is_cont(g), is_cont(f + g)))
def is_cont_add(l):
    f, g = l.fixes()
    l.unfold(is_cont)
    l.intros()
    p = l.fix()
    # Instantiate closure at this point instead of matching lambda arguments.
    l.auto(by=[cont_at_add(f, g, p)])


@Theorem(ForAll([f, g], is_cont(f), is_cont(g), is_cont(f * g)))
def is_cont_mul(l):
    f, g = l.fixes()
    l.unfold(is_cont)
    l.intros()
    p = l.fix()
    l.auto(by=[cont_at_mul(f, g, p)])


# Updating the value at p turns a punctured limit into continuity at p.
@Theorem(ForAll([f, p, L], has_lim_at(f, p, L), cont_at(Store(f, p, L), p)))
def cont_at_update_of_has_lim_at(l):
    f, p, L = l.fixes()
    l.unfold(has_lim_at, cont_at)
    limit = l.intro()
    eps = l.fix()
    l.intro()
    limit = l.specialize(limit, eps)
    d, x = Reals("delta x")
    witness = l.have(
        Exists(
            d,
            d > 0,
            ForAll(x, RealVal(0) < abs(x - p), abs(x - p) < d, abs(f[x] - L) < eps),
        ),
        by=[],
    )
    l.clear(limit)
    delta, _ = l.obtain(witness)
    l.exists(delta)
    l.auto(by=[abs.defn])


@Theorem(ForAll([f, p, L], cont_at(Store(f, p, L), p), has_lim_at(f, p, L)))
def has_lim_at_of_cont_at_update(l):
    f, p, L = l.fixes()
    l.unfold(cont_at, has_lim_at)
    continuity = l.intro()
    eps = l.fix()
    l.intro()
    continuity = l.specialize(continuity, eps)
    d, y = Reals("delta y")
    updated = Store(f, p, L)
    witness = l.have(
        Exists(d, d > 0, ForAll(y, abs(p - y) < d, abs(updated[p] - updated[y]) < eps)),
        by=[],
    )
    l.clear(continuity)
    delta, _ = l.obtain(witness)
    l.split(at=-1)  # Separate positivity from the universal error bound.
    tail = l.top_goal().ctx[-1]
    l.exists(delta)
    l.split()
    l.assumption()

    # Instantiate continuity at the point in the punctured neighborhood.
    x = l.fix()
    l.intros()
    l.specialize(tail, x)
    l.auto(
        by=[
            abs.defn(x - p),
            abs.defn(p - x),
            abs.defn(L - f[x]),
            abs.defn(f[x] - L),
        ]
    )


@Theorem(
    ForAll(
        [f, g, p, L, M],
        has_lim_at(f, p, L),
        has_lim_at(g, p, M),
        has_lim_at(f + g, p, L + M),
    )
)
def has_lim_at_add(l):
    f, g, p, L, M = l.fixes()
    l.intros()
    f1, g1 = Store(f, p, L), Store(g, p, M)
    l.have(cont_at(f1, p), by=[cont_at_update_of_has_lim_at(f, p, L)])
    l.have(cont_at(g1, p), by=[cont_at_update_of_has_lim_at(g, p, M)])
    l.have(cont_at(f1 + g1, p), by=[cont_at_add(f1, g1, p)])
    l.have(f1 + g1 == Store(f + g, p, L + M), by=[])
    l.auto(by=[has_lim_at_of_cont_at_update(f + g, p, L + M)])


@Theorem(
    ForAll(
        [f, g, p, L, M],
        has_lim_at(f, p, L),
        has_lim_at(g, p, M),
        has_lim_at(f * g, p, L * M),
    )
)
def has_lim_at_mul(l):
    f, g, p, L, M = l.fixes()
    l.intros()
    f1, g1 = Store(f, p, L), Store(g, p, M)
    l.have(cont_at(f1, p), by=[cont_at_update_of_has_lim_at(f, p, L)])
    l.have(cont_at(g1, p), by=[cont_at_update_of_has_lim_at(g, p, M)])
    l.have(cont_at(f1 * g1, p), by=[cont_at_mul(f1, g1, p)])
    l.have(f1 * g1 == Store(f * g, p, L * M), by=[])
    l.auto(by=[has_lim_at_of_cont_at_update(f * g, p, L * M)])


a, p = Reals("a p")


@Theorem(ForAll(a, is_cont(Lambda(x, a))))
def continuous_const(l):
    l.unfold(is_cont).unfold(cont_at).unfold(abs).auto()


@Theorem(is_cont(Lambda(x, x)))
def continuous_id(l):
    l.unfold(is_cont).unfold(cont_at).unfold(abs).auto()


@Theorem(ForAll(a, is_cont(Lambda(x, x + a))))
def continuous_add_const(l):
    a = l.fix()
    identity, constant = Lambda(x, x), Lambda(x, a)
    l.auto(
        by=[
            is_cont_add(identity, constant)(continuous_id, continuous_const(a)),
        ]
    )


@Theorem(is_cont(Lambda(x, x * x)))
def continuous_sq(l):
    identity = Lambda(x, x)
    l.auto(
        by=[
            is_cont_mul(identity, identity)(continuous_id, continuous_id),
        ]
    )


@Theorem(is_cont(Lambda(x, x * x * x)))
def continuous_cube(l):
    square, identity = Lambda(x, x * x), Lambda(x, x)
    l.auto(
        by=[
            is_cont_mul(square, identity)(continuous_sq, continuous_id),
        ]
    )


@Theorem(is_cont(Lambda(x, abs(x))))
def continuous_abs(l):
    l.unfold(is_cont).unfold(cont_at).unfold(abs).auto()


# Apply the bridge lemmas directly, then generalize the arbitrary parameters.
continuous_at_const = ForAll([a, p], cont_at(Lambda(x, a), p)).fun(
    lambda a, p, goal: goal.exact(cont_at_of_is_cont(Lambda(x, a), p, continuous_const(a)))
)
continuous_at_id = ForAll(p, cont_at(Lambda(x, x), p)).fun(
    lambda p, goal: goal.exact(cont_at_of_is_cont(Lambda(x, x), p, continuous_id))
)
continuous_at_add_const = ForAll([a, p], cont_at(Lambda(x, x + a), p)).fun(
    lambda a, p, goal: goal.exact(cont_at_of_is_cont(Lambda(x, x + a), p, continuous_add_const(a)))
)
continuous_at_sq = ForAll(p, cont_at(Lambda(x, x * x), p)).fun(
    lambda p, goal: goal.exact(cont_at_of_is_cont(Lambda(x, x * x), p, continuous_sq))
)
continuous_at_cube = ForAll(p, cont_at(Lambda(x, x * x * x), p)).fun(
    lambda p, goal: goal.exact(cont_at_of_is_cont(Lambda(x, x * x * x), p, continuous_cube))
)
continuous_at_abs = ForAll(p, cont_at(Lambda(x, abs(x)), p)).fun(
    lambda p, goal: goal.exact(cont_at_of_is_cont(Lambda(x, abs(x)), p, continuous_abs))
)

# A continuous function tends to its value at the point.
has_lim_at_const = ForAll([a, p], has_lim_at(Lambda(x, a), p, Lambda(x, a)[p])).fun(
    lambda a, p, goal: goal.exact(has_lim_at_of_cont_at(Lambda(x, a), p, continuous_at_const(a, p)))
)
has_lim_at_id = ForAll(p, has_lim_at(Lambda(x, x), p, Lambda(x, x)[p])).fun(
    lambda p, goal: goal.exact(has_lim_at_of_cont_at(Lambda(x, x), p, continuous_at_id(p)))
)
has_lim_at_add_const = ForAll([a, p], has_lim_at(Lambda(x, x + a), p, Lambda(x, x + a)[p])).fun(
    lambda a, p, goal: goal.exact(has_lim_at_of_cont_at(Lambda(x, x + a), p, continuous_at_add_const(a, p)))
)
has_lim_at_sq = ForAll(p, has_lim_at(Lambda(x, x * x), p, Lambda(x, x * x)[p])).fun(
    lambda p, goal: goal.exact(has_lim_at_of_cont_at(Lambda(x, x * x), p, continuous_at_sq(p)))
)
has_lim_at_cube = ForAll(p, has_lim_at(Lambda(x, x * x * x), p, Lambda(x, x * x * x)[p])).fun(
    lambda p, goal: goal.exact(has_lim_at_of_cont_at(Lambda(x, x * x * x), p, continuous_at_cube(p)))
)
has_lim_at_abs = ForAll(p, has_lim_at(Lambda(x, abs(x)), p, Lambda(x, abs(x))[p])).fun(
    lambda p, goal: goal.exact(has_lim_at_of_cont_at(Lambda(x, abs(x)), p, continuous_at_abs(p)))
)
