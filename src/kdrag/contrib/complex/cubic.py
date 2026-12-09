"""Cardano's construction for real cubics (Bak & Newman §1.3).

Use the book's convention x³ + p x = q for the depressed cubic.
"""

from kdrag import Complex, Theorem
from kdrag.smt import And, Const, Eq, Exists, ForAll, Lambda, Or, RealVal, Reals
from kdrag.contrib.analysis.cont import cont_on, cont_within_at_of_cont_at
from kdrag.contrib.analysis.ivt import intermediate_value_of_nested_intervals
from kdrag.contrib.complex.basic import mul, norm, norm_sq, norm_sq_mul
from kdrag.contrib.complex.polar import exists_rcis, rcis, rcis_mul
import kdrag.theories.real as real
from kdrag.theories.real.cont import cont_at_of_is_cont, continuous_cube

x, y, a, b, c, d, p, q, u, v = Reals("x y a b c d p q u v")
t = Reals("t")[0]
z = Const("z", Complex)
w = Const("w", Complex)


def cube(x):
    return x * x * x


def cardano_discriminant(p, q):
    """The radicand q² + 4p³/27 in the book's formula."""
    return q * q + 4 * cube(p / 3)


@Theorem(ForAll([x, y], cube(x) == cube(y), x == y))
def real_cube_injective(l):
    x, y = l.fixes()
    l.intro()
    l.contra()
    l.have(x * x + x * y + y * y > 0, by=[])
    l.auto()


@Theorem(ForAll([y], Exists([x], cube(x) == y)))
def exists_real_cube_root(l):
    y = l.fix()
    f = Lambda(x, cube(x))
    bound = real.abs(y) + 1
    interval = real.icc(-bound, bound)
    continuous = l.have(cont_on(f, interval))
    with l:
        l.unfold(cont_on)
        point = l.fix()
        l.intro()
        l.auto(
            by=[
                cont_at_of_is_cont(f, point, continuous_cube),
                cont_within_at_of_cont_at(f, interval, point),
            ]
        )
    l.have(bound >= 1, by=[real.abs.defn(y)])
    l.have(bound * bound >= 1, by=[])
    l.have(cube(bound) >= bound, by=[])
    l.have(cube(-bound) < y, by=[real.abs.defn(y)])
    l.have(y < cube(bound), by=[real.abs.defn(y)])
    ordered = l.have(-bound < bound, by=[])
    straddles = l.have(
        Or(And(f[-bound] < y, y < f[bound]), And(f[bound] < y, y < f[-bound])),
        by=[],
    )
    root, _ = l.obtain(
        l.specialize(
            intermediate_value_of_nested_intervals,
            f,
            -bound,
            bound,
            y,
            ordered,
            continuous,
            straddles,
        )
    )
    l.exists(root)
    l.auto()


@Theorem(ForAll([z], Exists([w], cube(w) == z)))
def exists_complex_cube_root(l):
    z = l.fix()
    angle, _ = l.obtain(l.specialize(exists_rcis, z))
    radius, _ = l.obtain(l.specialize(exists_real_cube_root, norm(z)))
    third = angle / 3
    l.exists(rcis(radius, third))
    l.rw(rcis_mul(radius, radius, third, third))
    l.rw(rcis_mul(radius * radius, radius, third + third, third))
    l.auto()


def _shift(a, b):
    return b / (3 * a)


def _depressed_p(a, b, c):
    return c / a - 3 * _shift(a, b) * _shift(a, b)


def _depressed_q(a, b, c, d):
    shift = _shift(a, b)
    return shift * (c / a) - 2 * cube(shift) - d / a


@Theorem(
    ForAll(
        [a, b, c, d, y],
        a != 0,
        Eq(
            a * cube(y - _shift(a, b))
            + b * (y - _shift(a, b)) * (y - _shift(a, b))
            + c * (y - _shift(a, b))
            + d
            == 0,
            cube(y) + _depressed_p(a, b, c) * y == _depressed_q(a, b, c, d),
        ),
    )
)
def cubic_reduction(l):
    a, b, c, d, y = l.fixes()
    l.intro()
    shift = _shift(a, b)
    l.have(3 * a * shift == b, by=[])
    l.have(a * (c / a) == c, by=[])
    l.have(a * (d / a) == d, by=[])
    l.auto()


@Theorem(ForAll([a, b, c, d], a == b, c == d, a * c == b * d))
def _mul_congr(l):
    l.fixes()
    l.intros()
    l.auto()


@Theorem(
    ForAll(
        [p, q, u, v, x],
        cardano_discriminant(p, q) >= 0,
        cube(u) == (q + real.sqrt(cardano_discriminant(p, q))) / 2,
        cube(v) == (q - real.sqrt(cardano_discriminant(p, q))) / 2,
        Eq(cube(x) + p * x == q, Or(x == u + v, And(u == v, x == -u))),
    )
)
def cardano_nonneg(l):
    """For a nonnegative radicand the two real cube roots are paired."""
    p, q, u, v, x = l.fixes()
    nonnegative, u_cube, v_cube = l.intros()
    delta = cardano_discriminant(p, q)
    root = real.sqrt(delta)
    root_square = l.have(root * root == delta, by=[real.sqrt_square(delta)])
    cube_mul = l.have(cube(u * v) == cube(u) * cube(v), by=[])
    plus, minus = (q + root) / 2, (q - root) / 2
    radicand_product = plus * minus
    product_cubes = l.specialize(
        _mul_congr, cube(u), plus, cube(v), minus, u_cube, v_cube
    )
    q_pair = l.have(q == cube(u) + cube(v), by=[])
    for fact in (nonnegative, u_cube, v_cube):
        l.clear(fact)
    product_value = l.have(radicand_product == cube(-p / 3))
    with l:
        l.clear(cube_mul)
        l.clear(product_cubes)
        l.clear(q_pair)
        l.auto()
    p_pair = l.have(p == -3 * u * v, by=[real_cube_injective(u * v, -p / 3)])
    # Only the paired products and sums are needed for the factorization.
    for fact in (root_square, cube_mul, product_cubes, product_value):
        l.clear(fact)
    l.rw(p_pair)
    l.rw(q_pair)
    # After taking out x - (u + v), the quadratic is a sum of squares.
    midpoint = (u + v) / 2
    spread = (u - v) / 2
    quadratic = (x + midpoint) * (x + midpoint) + 3 * spread * spread
    l.have(
        cube(x) - 3 * u * v * x - (cube(u) + cube(v)) == (x - (u + v)) * quadratic,
        by=[],
    )
    l.auto()


_ra, _ia = Reals("_ra _ia")
# The coordinates of z^3 as real polynomial identities; proved inside the
# complex goal the same identity timed out under some seeds.
_cube_coords = ForAll(
    [_ra, _ia],
    And(
        (_ra * _ra - _ia * _ia) * _ra - (_ra * _ia + _ia * _ra) * _ia
        == _ra * _ra * _ra - 3 * _ra * _ia * _ia,
        (_ra * _ra - _ia * _ia) * _ia + (_ra * _ia + _ia * _ra) * _ra
        == _ia * (3 * _ra * _ra - _ia * _ia),
    ),
).by()


@Theorem(ForAll([z], cube(z).re == cube(z.re) - 3 * z.re * z.im * z.im))
def cube_re(l):
    z = l.fix()
    square = z * z
    l.rw(mul.defn(square, z))
    l.rw(mul.defn(z, z))
    l.auto(by=[_cube_coords(z.re, z.im)])


@Theorem(ForAll([z], cube(z).im == z.im * (3 * z.re * z.re - z.im * z.im)))
def cube_im(l):
    z = l.fix()
    square = z * z
    l.rw(mul.defn(square, z))
    l.rw(mul.defn(z, z))
    l.auto(by=[_cube_coords(z.re, z.im)])


def _complex_radicand(p, q):
    return Complex.C(q / 2, real.sqrt(-cardano_discriminant(p, q)) / 2)


def _negative_case_roots(z):
    a, b = z.re, z.im
    offset = real.sqrt(3) * b
    return (2 * a, -a + offset, -a - offset)


def _one_of(x, roots):
    return Or(*(x == root for root in roots))


@Theorem(
    ForAll(
        [p, q, z, x],
        cardano_discriminant(p, q) < 0,
        cube(z) == _complex_radicand(p, q),
        Eq(
            cube(x) + p * x == q,
            _one_of(x, _negative_case_roots(z)),
        ),
    )
)
def cardano_neg(l):
    """When the radicand is negative, pair a cube root with its conjugate."""
    p, q, z, x = l.fixes()
    negative, z_cube = l.intros()
    delta = cardano_discriminant(p, q)
    root = real.sqrt(-delta)
    radicand = _complex_radicand(p, q)
    root_square = l.have(root * root == -delta, by=[real.sqrt_square(-delta)])
    radicand_norm = l.have(
        norm_sq(radicand) == cube(-p / 3), by=[norm_sq.defn(radicand)]
    )
    norm_cube = l.have(
        norm_sq(cube(z)) == cube(norm_sq(z)),
        by=[norm_sq_mul(z * z, z), norm_sq_mul(z, z)],
    )
    norm_cubed = l.have(cube(norm_sq(z)) == cube(-p / 3), by=[])
    norm_value = l.have(
        norm_sq(z) == -p / 3, by=[real_cube_injective(norm_sq(z), -p / 3)]
    )
    real_part = l.have(cube(z.re) - 3 * z.re * z.im * z.im == q / 2, by=[cube_re(z)])
    p_value = l.have(p == -3 * (z.re * z.re + z.im * z.im), by=[norm_sq.defn(z)])
    first, second, third = _negative_case_roots(z)
    for fact in (
        negative,
        z_cube,
        root_square,
        radicand_norm,
        norm_cube,
        norm_cubed,
        norm_value,
    ):
        l.clear(fact)
    product = (x - first) * (x - second) * (x - third)
    l.have(Eq(cube(x) + p * x == q, product == 0), by=[real.sqrt_square(RealVal(3))])
    l.clear(real_part)
    l.clear(p_value)
    l.auto()


def _pairwise_distinct(roots):
    first, second, third = roots
    return And(first != second, first != third, second != third)


@Theorem(
    ForAll(
        [p, q, z],
        cardano_discriminant(p, q) < 0,
        cube(z) == _complex_radicand(p, q),
        _pairwise_distinct(_negative_case_roots(z)),
    )
)
def cardano_neg_distinct(l):
    p, q, z = l.fixes()
    negative, root_cube = l.intros()
    delta = cardano_discriminant(p, q)
    root = real.sqrt(-delta)
    nonzero = l.have(root != 0, by=[real.sqrt_square(-delta)])
    l.have(z.im * (3 * z.re * z.re - z.im * z.im) != 0, by=[cube_im(z)])
    for fact in (negative, root_cube, nonzero):
        l.clear(fact)
    l.auto(by=[real.sqrt_square(RealVal(3))])


def _three_real_roots(p, q, roots):
    return And(
        _pairwise_distinct(roots),
        *(cube(root) + p * root == q for root in roots),
    )


@Theorem(
    ForAll(
        [p, q],
        Eq(
            cardano_discriminant(p, q) < 0,
            Exists([x, y, t], _three_real_roots(p, q, (x, y, t))),
        ),
    )
)
def three_distinct_real_roots_iff(l):
    p, q = l.fixes()
    l.split()
    delta = cardano_discriminant(p, q)
    with l:
        l.intro()
        z, _ = l.obtain(l.specialize(exists_complex_cube_root, _complex_radicand(p, q)))
        roots = _negative_case_roots(z)
        l.exists(*roots)
        l.auto(
            by=[
                cardano_neg_distinct(p, q, z),
                *(cardano_neg(p, q, z, r) for r in roots),
            ]
        )
    with l:
        (first, second, third), _ = l.obtain(l.intro())
        l.contra()
        radical = real.sqrt(delta)
        u, _ = l.obtain(l.specialize(exists_real_cube_root, (q + radical) / 2))
        v, _ = l.obtain(l.specialize(exists_real_cube_root, (q - radical) / 2))
        for root in (first, second, third):
            l.have(
                Or(root == u + v, And(u == v, root == -u)),
                by=[cardano_nonneg(p, q, u, v, root)],
            )
        l.auto()


@Theorem(ForAll([p, q], Exists([x], cube(x) + p * x == q)))
def exists_depressed_cubic_root(l):
    p, q = l.fixes()
    delta = cardano_discriminant(p, q)
    l.cases(delta >= 0)
    with l:
        root = real.sqrt(delta)
        u, _ = l.obtain(l.specialize(exists_real_cube_root, (q + root) / 2))
        v, _ = l.obtain(l.specialize(exists_real_cube_root, (q - root) / 2))
        l.exists(u + v)
        l.auto(by=[cardano_nonneg(p, q, u, v, u + v)])
    with l:
        z, _ = l.obtain(l.specialize(exists_complex_cube_root, _complex_radicand(p, q)))
        l.exists(2 * z.re)
        l.auto(by=[cardano_neg(p, q, z, 2 * z.re)])


@Theorem(
    ForAll([a, b, c, d], a != 0, Exists([x], a * cube(x) + b * x * x + c * x + d == 0))
)
def exists_real_cubic_root(l):
    a, b, c, d = l.fixes()
    l.intro()
    shift = _shift(a, b)
    p = _depressed_p(a, b, c)
    q = _depressed_q(a, b, c, d)
    y, _ = l.obtain(l.specialize(exists_depressed_cubic_root, p, q))
    l.exists(y - shift)
    l.auto(by=[cubic_reduction(a, b, c, d, y)])


@Theorem(
    ForAll(
        [x],
        Eq(
            cube(x) - 15 * x == 4,
            Or(x == 4, x == -2 + real.sqrt(3), x == -2 - real.sqrt(3)),
        ),
    )
)
def bombelli(l):
    """The roots of Bombelli's cubic, using (2 + i)³ = 2 + 11i."""
    x = l.fix()
    z = Complex.C(2, 1)
    p, q = RealVal(-15), RealVal(4)
    delta = cardano_discriminant(p, q)
    square = z * z
    l.have(cube(z) == Complex.C(2, 11), by=[mul.defn(z, z), mul.defn(square, z)])
    l.have(delta == -484, by=[])
    l.have(
        real.sqrt(-delta) == 22, by=[real.sqrt_square(-delta), real.sqrt_pos(-delta)]
    )
    l.auto(by=[cardano_neg(p, q, z, x)])
