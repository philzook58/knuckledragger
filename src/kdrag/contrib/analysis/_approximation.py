"""Common estimates for approximation on compact sets."""

from kdrag import Theorem
from kdrag.smt import Exists, ForAll, Reals
import kdrag.real as real
from kdrag.real.cont import f as _real_f

from .compact import extreme_value_theorem, is_compact
from .cont import _has_uniform_radius, cont_on, uniform_cont_on

f, A = _real_f, real.A
x, y, t, value, u0, u1, e0, e1, eps, delta, M = Reals(
    "x y t value u0 u1 e0 e1 eps delta M"
)


@Theorem(
    ForAll(
        [t, u0, u1, value, e0, e1],
        t >= 0,
        t <= 1,
        real.abs(u0 - value) <= e0,
        real.abs(u1 - value) <= e1,
        real.abs((1 - t) * u0 + t * u1 - value) <= (1 - t) * e0 + t * e1,
    )
)
def _abs_mix_sub_le(l):
    t, u0, u1, value, e0, e1 = l.fixes()
    l.intros()
    l.auto(
        by=[
            real.abs.defn(u0 - value),
            real.abs.defn(u1 - value),
            real.abs.defn((1 - t) * u0 + t * u1 - value),
        ]
    )


@Theorem(
    ForAll(
        [f, A, eps],
        uniform_cont_on(f, A),
        eps > 0,
        Exists(
            delta,
            delta > 0,
            ForAll(
                [x, y], A[x], A[y], real.abs(x - y) < delta, real.abs(f[x] - f[y]) < eps
            ),
        ),
    )
)
def _exists_uniform_radius(l):
    _, _, eps = l.fixes()
    l.unfold(uniform_cont_on)
    l.unfold(_has_uniform_radius)
    uniform, positive = l.intros()
    l.specialize(uniform, eps, positive)
    l.assumption()


@Theorem(
    ForAll(
        [f, A],
        cont_on(f, A),
        is_compact(A),
        Exists(x, A[x]),
        Exists(M, M > 0, ForAll(x, A[x], real.abs(f[x]) <= M)),
    )
)
def _exists_abs_bound_of_cont_on_compact(l):
    f, A = l.fixes()
    continuous, compact, nonempty = l.intros()
    (lower, upper), extrema = l.obtain(
        l.specialize(extreme_value_theorem, f, A, continuous, compact, nonempty)
    )
    _, _, bounds = l.andE(extrema)
    l.exists(real.abs(f[lower]) + real.abs(f[upper]) + 1)
    l.split()
    l.auto(by=[real.abs_pos(f[lower]), real.abs_pos(f[upper])])
    t = l.fix()
    l.intro()
    l.specialize(bounds, t)
    l.auto(by=[real.abs.defn(f[t]), real.abs.defn(f[lower]), real.abs.defn(f[upper])])
