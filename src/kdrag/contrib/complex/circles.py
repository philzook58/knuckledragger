"""Circles and lines on the Riemann sphere (Bak & Newman Proposition 1.12).

A plane section of the sphere projects to a line when the plane passes
through the north pole and to a circle otherwise; every line and circle in
the plane arises this way.
"""

from kdrag import Complex, Theorem
from kdrag.smt import And, Eq, Exists, ForAll, Reals
from kdrag.contrib.complex import topology
from kdrag.contrib.complex.basic import (
    norm,
    norm_mul_self_eq_norm_sq,
    norm_nonneg,
    norm_sq,
    sub,
)
from kdrag.contrib.complex.stereographic import (
    center,
    a,
    b,
    d,
    embed,
    embed_denominator_pos,
    north,
    normal,
    r,
    scaled_embed,
    z,
)
import kdrag.real as real
from kdrag.contrib.complex import r3


@Theorem(
    ForAll(
        [normal, d, z],
        Eq(
            r3.dot(normal, embed(z)) == d,
            (normal.z - d) * norm_sq(z) + normal.x * z.re + normal.y * z.im == d,
        ),
    )
)
def plane_section_equation(l):
    """The projected plane section satisfies equation (4) of §1.5."""
    normal, d, z = l.fixes()
    denominator = 1 + norm_sq(z)
    p = embed(z)
    raw = r3.Vec3(z.re, z.im, norm_sq(z))
    l.have(
        denominator * r3.dot(normal, p)
        == normal.x * z.re + normal.y * z.im + normal.z * norm_sq(z),
        by=[
            scaled_embed(z),
            r3.dot_smul(denominator, p, normal),
            r3.dot_smul(denominator, p, normal),
            r3.dot_comm(normal, r3.smul(denominator, p)),
            r3.dot_comm(normal, p),
            r3.dot.defn(normal, raw),
        ],
    )
    l.auto(by=[embed_denominator_pos(z)])


@Theorem(ForAll([normal, d], Eq(r3.dot(normal, north) == d, normal.z == d)))
def plane_contains_north_iff(l):
    normal, d = l.fixes()
    l.auto(by=[r3.dot.defn(normal, north)])


@Theorem(
    ForAll(
        [normal, d, z],
        r3.dot(normal, north) == d,
        Eq(r3.dot(normal, embed(z)) == d, normal.x * z.re + normal.y * z.im == d),
    )
)
def plane_section_projects_to_line(l):
    normal, d, z = l.fixes()
    l.intro()
    l.auto(
        by=[plane_contains_north_iff(normal, d), plane_section_equation(normal, d, z)]
    )


def circle_center(normal, d):
    coefficient = normal.z - d
    return Complex.C(-normal.x / (2 * coefficient), -normal.y / (2 * coefficient))


def circle_radius_sq(normal, d):
    return norm_sq(circle_center(normal, d)) + d / (normal.z - d)


kr, cr, ci, nx, ny, zr, zi, sq, X, Y, S, D, q = Reals(
    "kr cr ci nx ny zr zi sq X Y S D q"
)
# Expanding |z - c|^2 against the center equations, as a standalone real
# identity: with those equations in the proof context the same step took up
# to 0.36s on some seeds; alone it is under 1ms.
_circle_scale = ForAll(
    [kr, cr, ci, nx, ny, zr, zi, sq],
    2 * kr * cr == -nx,
    2 * kr * ci == -ny,
    kr * (sq - 2 * (zr * cr + zi * ci)) == kr * sq + nx * zr + ny * zi,
).by()

_cancel_scale = ForAll(
    [kr, X, Y, S, D], kr != 0, kr * (X - Y) == S - D, Eq(X == Y, S == D)
).by()
_fold_radius = ForAll(
    [kr, X, Y, S, D, q], kr * (X - Y) == S, kr * q == D, kr * (X - (Y + q)) == S - D
).by()


@Theorem(
    ForAll(
        [normal, d, z],
        r3.dot(normal, north) != d,
        Eq(
            r3.dot(normal, embed(z)) == d,
            norm_sq(z - circle_center(normal, d)) == circle_radius_sq(normal, d),
        ),
    )
)
def plane_section_circle_equation(l):
    normal, d, z = l.fixes()
    not_north = l.intro()
    c = circle_center(normal, d)
    k = normal.z - d
    l.have(k != 0, by=[plane_contains_north_iff(normal, d)])
    real_center = l.have(2 * k * c.re == -normal.x, by=[])
    imag_center = l.have(2 * k * c.im == -normal.y, by=[])
    offset = z - c
    expanded = l.have(
        norm_sq(offset) == norm_sq(z) + norm_sq(c) - 2 * (z.re * c.re + z.im * c.im),
        by=[norm_sq.defn(offset), norm_sq.defn(z), norm_sq.defn(c), sub.defn(z, c)],
    )
    l.rw(plane_section_equation(normal, d, z))
    source = k * norm_sq(z) + normal.x * z.re + normal.y * z.im
    scaled = l.have(
        k * (norm_sq(offset) - norm_sq(c)) == source,
        by=[_circle_scale(k, c.re, c.im, normal.x, normal.y, z.re, z.im, norm_sq(z))],
    )
    for fact in (not_north, real_center, imag_center, expanded):
        l.clear(fact)
    radius_term = l.have(k * (d / k) == d, by=[])
    l.have(
        k * (norm_sq(offset) - circle_radius_sq(normal, d)) == source - d,
        by=[_fold_radius(k, norm_sq(offset), norm_sq(c), source, d, d / k)],
    )
    l.clear(scaled)
    l.clear(radius_term)
    # With k != 0, the scaled difference vanishes exactly when the plane equation holds.
    l.auto(
        by=[_cancel_scale(k, norm_sq(offset), circle_radius_sq(normal, d), source, d)]
    )


@Theorem(
    ForAll(
        [normal, d, z],
        r3.dot(normal, north) != d,
        circle_radius_sq(normal, d) >= 0,
        Eq(
            r3.dot(normal, embed(z)) == d,
            topology.sphere(
                circle_center(normal, d), real.sqrt(circle_radius_sq(normal, d))
            )[z],
        ),
    )
)
def plane_section_projects_to_circle(l):
    normal, d, z = l.fixes()
    l.intros()
    c = circle_center(normal, d)
    radius_sq = circle_radius_sq(normal, d)
    radius = real.sqrt(radius_sq)
    l.have(
        Eq(norm_sq(z - c) == radius_sq, norm(z - c) == radius),
        by=[
            norm_mul_self_eq_norm_sq(z - c),
            norm_nonneg(z - c),
            real.sqrt_square(radius_sq),
            real.sqrt_pos(radius_sq),
        ],
    )
    l.auto(
        by=[
            plane_section_circle_equation(normal, d, z),
            topology.sphere.defn(c, radius),
            topology.dist_comm(c, z),
            topology.dist.defn(z, c),
        ]
    )


@Theorem(
    ForAll(
        [a, b, d],
        Exists(
            normal,
            And(
                r3.dot(normal, north) == d,
                ForAll(z, Eq(r3.dot(normal, embed(z)) == d, a * z.re + b * z.im == d)),
            ),
        ),
    )
)
def line_is_projected_plane_section(l):
    a, b, d = l.fixes()
    normal = r3.Vec3(a, b, d)
    l.exists(normal)
    l.split()
    l.auto(by=[plane_contains_north_iff(normal, d)])
    z = l.fix()
    l.auto(
        by=[
            plane_contains_north_iff(normal, d),
            plane_section_projects_to_line(normal, d, z),
        ]
    )


@Theorem(
    ForAll(
        [center, r],
        r >= 0,
        Exists(
            [normal, d],
            And(
                r3.dot(normal, north) != d,
                ForAll(
                    z,
                    Eq(r3.dot(normal, embed(z)) == d, topology.sphere(center, r)[z]),
                ),
            ),
        ),
    )
)
def circle_is_projected_plane_section(l):
    center, r = l.fixes()
    l.intro()
    d = r * r - norm_sq(center)
    normal = r3.Vec3(-2 * center.re, -2 * center.im, d + 1)
    l.exists(normal, d)
    l.split()
    l.auto(by=[plane_contains_north_iff(normal, d)])
    z = l.fix()
    l.have(r3.dot(normal, north) != d, by=[plane_contains_north_iff(normal, d)])
    l.have(circle_center(normal, d) == center, by=[])
    l.have(circle_radius_sq(normal, d) == r * r, by=[])
    l.have(real.sqrt(r * r) == r, by=[real.sqrt_sqr(r), real.sqr.defn(r)])
    l.auto(by=[plane_section_projects_to_circle(normal, d, z)])
