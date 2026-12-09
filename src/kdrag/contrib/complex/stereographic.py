"""Stereographic projection in the normalization of Bak & Newman §1.5."""

from kdrag import Complex, Theorem, define
from kdrag.smt import And, Consts, Eq, Exists, ForAll, If, Lambda, RealVal, Reals
from kdrag.contrib.complex import cseq, topology
from kdrag.contrib.complex.basic import (
    norm,
    norm_mul_self_eq_norm_sq,
    norm_nonneg,
    norm_sq,
    norm_sq_nonneg,
    sub,
)
from kdrag.theories.real.complex import RSphereSort as RSphere
import kdrag.theories.real as real
from kdrag.theories.real import vec3
from kdrag.theories.real.rseq import eventually, eventually_mono

z, center = Consts("z center", Complex)
p, normal = Consts("p normal", vec3.Vec3)
s = Consts("s", RSphere)[0]
a, b, d, r, eps = Reals("a b d r eps")
north = vec3.e3


# This is the sphere of radius 1/2 about (0, 0, 1/2).
on_sphere = define("stereo.on_sphere", [p], vec3.norm2(p) == p.z)
embed = define(
    "stereo.embed",
    [z],
    vec3.Vec3(
        z.re / (1 + norm_sq(z)), z.im / (1 + norm_sq(z)), norm_sq(z) / (1 + norm_sq(z))
    ),
)
project = define("stereo.project", [p], Complex.C(p.x / (1 - p.z), p.y / (1 - p.z)))

from_extended = define(
    "stereo.from_extended", [s], If(s == RSphere.Inf, north, embed(s.val))
)
to_extended = define(
    "stereo.to_extended", [p], If(p == north, RSphere.Inf, RSphere.Finite(project(p)))
)


_ox, _oy, _oz, _px, _py, _pz = Reals("_ox _oy _oz _px _py _pz")
_centered = ForAll(
    [_ox, _oy, _oz, _px, _py, _pz],
    _ox == _px,
    _oy == _py,
    _oz == _pz - RealVal("1/2"),
    _ox * _ox + _oy * _oy + _oz * _oz
    == _px * _px + _py * _py + _pz * _pz - _pz + RealVal("1/4"),
).by()


@Theorem(
    ForAll(
        p,
        Eq(
            on_sphere(p),
            vec3.norm2(p - vec3.Vec3(0, 0, RealVal("1/2"))) == RealVal("1/4"),
        ),
    )
)
def on_sphere_iff_centered_norm_sq(l):
    p = l.fix()
    center = vec3.Vec3(0, 0, RealVal("1/2"))
    offset = p - center
    # Name the offset coordinates, then expand both squared norms.
    l.have(
        And(offset.x == p.x, offset.y == p.y, offset.z == p.z - RealVal("1/2")),
        by=[vec3.sub.defn(p, center)],
    )
    l.have(
        vec3.norm2(offset)
        == offset.x * offset.x + offset.y * offset.y + offset.z * offset.z,
        by=[vec3.norm2.defn(offset), vec3.dot.defn(offset, offset)],
    )
    l.have(
        vec3.norm2(p) == p.x * p.x + p.y * p.y + p.z * p.z,
        by=[vec3.norm2.defn(p), vec3.dot.defn(p, p)],
    )
    l.auto(
        by=[
            on_sphere.defn(p),
            _centered(offset.x, offset.y, offset.z, p.x, p.y, p.z),
        ]
    )


@Theorem(on_sphere(north))
def north_on_sphere(l):
    l.auto(
        by=[on_sphere.defn(north), vec3.norm2.defn(north), vec3.dot.defn(north, north)]
    )


@Theorem(ForAll(p, on_sphere(p), Eq(p.z == 1, p == north)))
def height_eq_one_iff(l):
    p = l.fix()
    l.intro()
    l.auto(by=[on_sphere.defn(p), vec3.norm2.defn(p), vec3.dot.defn(p, p)])


@Theorem(ForAll(p, on_sphere(p), p != north, 1 - p.z > 0))
def height_gap_pos(l):
    p = l.fix()
    l.intros()
    l.auto(
        by=[
            height_eq_one_iff(p),
            on_sphere.defn(p),
            vec3.norm2.defn(p),
            vec3.dot.defn(p, p),
        ]
    )


@Theorem(ForAll(z, 1 + norm_sq(z) > 0))
def embed_denominator_pos(l):
    z = l.fix()
    l.auto(by=[norm_sq_nonneg(z)])


@Theorem(ForAll(z, 1 - embed(z).z == 1 / (1 + norm_sq(z))))
def embed_height_gap(l):
    z = l.fix()
    l.auto(by=[embed.defn(z), embed_denominator_pos(z)])


_cancel = ForAll([a, d], d > 0, d * (a / d) == a).by()
_g, _u, _v, _x, _y = Reals("_g _u _v _x _y")
_scaled_sq = ForAll(
    [_g, _u, _v, _x, _y],
    _g * _u == _x,
    _g * _v == _y,
    _g * _g * (_u * _u + _v * _v) == _x * _x + _y * _y,
).by()


@Theorem(
    ForAll(z, vec3.smul(1 + norm_sq(z), embed(z)) == vec3.Vec3(z.re, z.im, norm_sq(z)))
)
def scaled_embed(l):
    z = l.fix()
    k = 1 + norm_sq(z)
    # Cancel the common denominator in each coordinate separately.
    l.auto(
        by=[
            embed.defn(z),
            embed_denominator_pos(z),
            vec3.smul.defn(k, embed(z)),
            _cancel(z.re, k),
            _cancel(z.im, k),
            _cancel(norm_sq(z), k),
        ]
    )


@Theorem(ForAll(z, on_sphere(embed(z))))
def embed_on_sphere(l):
    z = l.fix()
    p = embed(z)
    modulus_sq = norm_sq(z)
    denominator = 1 + modulus_sq
    scaled = vec3.smul(denominator, p)
    raw = vec3.Vec3(z.re, z.im, modulus_sq)
    l.have(
        denominator * denominator * vec3.norm2(p) == vec3.norm2(scaled),
        by=[
            vec3.norm2.defn(p),
            vec3.norm2.defn(scaled),
            vec3.dot_smul(denominator, p, scaled),
            vec3.dot_smul(denominator, p, p),
            vec3.dot_comm(p, scaled),
        ],
    )
    l.have(
        vec3.norm2(scaled) == modulus_sq * denominator,
        by=[
            scaled_embed(z),
            vec3.norm2.defn(raw),
            vec3.dot.defn(raw, raw),
            norm_sq.defn(z),
        ],
    )
    l.have(
        denominator * p.z == modulus_sq, by=[embed.defn(z), embed_denominator_pos(z)]
    )
    l.auto(by=[on_sphere.defn(p), embed_denominator_pos(z)])


@Theorem(ForAll(z, embed(z) != north))
def embed_ne_north(l):
    z = l.fix()
    l.auto(by=[embed_height_gap(z), embed_denominator_pos(z)])


@Theorem(ForAll(z, project(embed(z)) == z))
def project_embed(l):
    z = l.fix()
    p = embed(z)
    l.auto(
        by=[
            project.defn(p),
            embed.defn(z),
            embed_height_gap(z),
            embed_denominator_pos(z),
        ]
    )


@Theorem(ForAll(p, on_sphere(p), p != north, norm_sq(project(p)) == p.z / (1 - p.z)))
def norm_sq_project(l):
    p = l.fix()
    l.intros()
    gap = 1 - p.z
    z = project(p)
    l.have(gap > 0, by=[height_gap_pos(p)])
    # Clear the denominators of the two coordinates, then square.
    l.have(gap * z.re == p.x, by=[project.defn(p), _cancel(p.x, gap)])
    l.have(gap * z.im == p.y, by=[project.defn(p), _cancel(p.y, gap)])
    l.have(
        gap * gap * norm_sq(z) == p.x * p.x + p.y * p.y,
        by=[norm_sq.defn(z), _scaled_sq(gap, z.re, z.im, p.x, p.y)],
    )
    l.have(
        p.x * p.x + p.y * p.y == p.z * gap,
        by=[on_sphere.defn(p), vec3.norm2.defn(p), vec3.dot.defn(p, p)],
    )
    l.auto()


@Theorem(ForAll(p, on_sphere(p), p != north, embed(project(p)) == p))
def embed_project(l):
    p = l.fix()
    l.intros()
    z = project(p)
    gap = 1 - p.z
    l.have(gap > 0, by=[height_gap_pos(p)])
    l.have(1 + norm_sq(z) == 1 / gap, by=[norm_sq_project(p)])
    l.have(norm_sq(z) == p.z / gap, by=[norm_sq_project(p)])
    l.auto(by=[embed.defn(z), project.defn(p)])


@Theorem(ForAll(s, on_sphere(from_extended(s))))
def from_extended_on_sphere(l):
    s = l.fix()
    l.auto(by=[from_extended.defn(s), north_on_sphere, embed_on_sphere(s.val)])


@Theorem(ForAll(s, to_extended(from_extended(s)) == s))
def to_extended_from_extended(l):
    s = l.fix()
    l.auto(
        by=[
            from_extended.defn(s),
            to_extended.defn(from_extended(s)),
            embed_ne_north(s.val),
            project_embed(s.val),
        ]
    )


@Theorem(ForAll(p, on_sphere(p), from_extended(to_extended(p)) == p))
def from_extended_to_extended(l):
    p = l.fix()
    l.intro()
    l.auto(
        by=[to_extended.defn(p), from_extended.defn(to_extended(p)), embed_project(p)]
    )


@Theorem(ForAll(p, on_sphere(p), vec3.dist(p, north) * vec3.dist(p, north) == 1 - p.z))
def dist_sq_to_north(l):
    p = l.fix()
    l.intro()
    offset = p - north
    l.have(
        vec3.norm2(offset) == 1 - p.z,
        by=[
            on_sphere.defn(p),
            vec3.norm2.defn(p),
            vec3.dot.defn(p, p),
            vec3.norm2.defn(offset),
            vec3.dot.defn(offset, offset),
            vec3.sub.defn(p, north),
        ],
    )
    l.auto(
        by=[
            vec3.dist.defn(p, north),
            real.sqrt_square(vec3.norm2(offset)),
            vec3.norm2_pos(offset),
        ]
    )


@Theorem(
    ForAll(
        z,
        vec3.dist(embed(z), north) * vec3.dist(embed(z), north) == 1 / (1 + norm_sq(z)),
    )
)
def dist_sq_embed_to_north(l):
    z = l.fix()
    l.auto(by=[embed_on_sphere(z), dist_sq_to_north(embed(z)), embed_height_gap(z)])


@Theorem(ForAll([z, eps], eps > 0, norm(z) > 1 / eps, vec3.dist(embed(z), north) < eps))
def dist_embed_lt_of_large_norm(l):
    z, eps = l.fixes()
    l.intros()
    distance = vec3.dist(embed(z), north)
    modulus = norm(z)
    l.have(eps * modulus > 1, by=[])
    l.have(eps * eps * (1 + modulus * modulus) > 1, by=[])
    l.have(
        distance * distance * (1 + modulus * modulus) == 1,
        by=[
            dist_sq_embed_to_north(z),
            norm_mul_self_eq_norm_sq(z),
            embed_denominator_pos(z),
        ],
    )
    l.auto()


@Theorem(ForAll([z, r], r > 0, vec3.dist(embed(z), north) < 1 / (r + 1), norm(z) > r))
def norm_gt_of_dist_embed_lt(l):
    z, r = l.fixes()
    l.intros()
    distance = vec3.dist(embed(z), north)
    offset = embed(z) - north
    modulus = norm(z)
    l.have(
        distance >= 0,
        by=[
            vec3.dist.defn(embed(z), north),
            real.sqrt_pos(vec3.norm2(offset)),
            vec3.norm2_pos(offset),
        ],
    )
    l.have(distance * (r + 1) < 1, by=[])
    l.have(
        distance * distance * (1 + modulus * modulus) == 1,
        by=[
            dist_sq_embed_to_north(z),
            norm_mul_self_eq_norm_sq(z),
            embed_denominator_pos(z),
        ],
    )
    l.contra()
    l.have(1 + modulus * modulus <= (r + 1) * (r + 1), by=[norm_nonneg(z)])
    l.auto()


tends_to_infinity = define(
    "CSeq.tends_to_infinity",
    [cseq.a],
    ForAll(r, r > 0, eventually(Lambda(cseq.n, norm(cseq.a[cseq.n]) > r))),
)


@Theorem(
    ForAll(
        cseq.a,
        Eq(
            tends_to_infinity(cseq.a),
            ForAll(
                eps,
                eps > 0,
                eventually(
                    Lambda(cseq.n, vec3.dist(embed(cseq.a[cseq.n]), north) < eps)
                ),
            ),
        ),
    )
)
def tends_to_infinity_iff_embed_tends_to_north(l):
    """Convergence to infinity is convergence of the image to the north pole."""
    a = l.fix()
    l.unfold(tends_to_infinity)
    l.split()
    with l:
        large = l.intro()
        eps = l.fix()
        l.intro()
        positive = l.have(1 / eps > 0, by=[])
        l.specialize(large, 1 / eps, positive)
        P = Lambda(cseq.n, norm(a[cseq.n]) > 1 / eps)
        Q = Lambda(cseq.n, vec3.dist(embed(a[cseq.n]), north) < eps)
        l.have(ForAll(cseq.n, P[cseq.n], Q[cseq.n]))
        with l:
            n = l.fix()
            l.intro()
            l.auto(by=[dist_embed_lt_of_large_norm(a[n], eps)])
        l.auto(by=[eventually_mono(P, Q)])
    with l:
        near = l.intro()
        r = l.fix()
        l.intro()
        positive = l.have(1 / (r + 1) > 0, by=[])
        l.specialize(near, 1 / (r + 1), positive)
        P = Lambda(cseq.n, vec3.dist(embed(a[cseq.n]), north) < 1 / (r + 1))
        Q = Lambda(cseq.n, norm(a[cseq.n]) > r)
        l.have(ForAll(cseq.n, P[cseq.n], Q[cseq.n]))
        with l:
            n = l.fix()
            l.intro()
            l.auto(by=[norm_gt_of_dist_embed_lt(a[n], r)])
        l.auto(by=[eventually_mono(P, Q)])


@Theorem(
    ForAll(
        [normal, d, z],
        Eq(
            vec3.dot(normal, embed(z)) == d,
            (normal.z - d) * norm_sq(z) + normal.x * z.re + normal.y * z.im == d,
        ),
    )
)
def plane_section_equation(l):
    """The projected plane section satisfies equation (4) of §1.5."""
    normal, d, z = l.fixes()
    denominator = 1 + norm_sq(z)
    p = embed(z)
    raw = vec3.Vec3(z.re, z.im, norm_sq(z))
    l.have(
        denominator * vec3.dot(normal, p)
        == normal.x * z.re + normal.y * z.im + normal.z * norm_sq(z),
        by=[
            scaled_embed(z),
            vec3.dot_smul(denominator, p, normal),
            vec3.dot_smul(denominator, p, normal),
            vec3.dot_comm(normal, vec3.smul(denominator, p)),
            vec3.dot_comm(normal, p),
            vec3.dot.defn(normal, raw),
        ],
    )
    l.auto(by=[embed_denominator_pos(z)])


@Theorem(ForAll([normal, d], Eq(vec3.dot(normal, north) == d, normal.z == d)))
def plane_contains_north_iff(l):
    normal, d = l.fixes()
    l.auto(by=[vec3.dot.defn(normal, north)])


@Theorem(
    ForAll(
        [normal, d, z],
        vec3.dot(normal, north) == d,
        Eq(vec3.dot(normal, embed(z)) == d, normal.x * z.re + normal.y * z.im == d),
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

_fold_radius = ForAll(
    [kr, X, Y, S, D, q], kr * (X - Y) == S, kr * q == D, kr * (X - (Y + q)) == S - D
).by()


@Theorem(
    ForAll(
        [normal, d, z],
        vec3.dot(normal, north) != d,
        Eq(
            vec3.dot(normal, embed(z)) == d,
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
    l.auto()


@Theorem(
    ForAll(
        [normal, d, z],
        vec3.dot(normal, north) != d,
        circle_radius_sq(normal, d) >= 0,
        Eq(
            vec3.dot(normal, embed(z)) == d,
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
                vec3.dot(normal, north) == d,
                ForAll(
                    z, Eq(vec3.dot(normal, embed(z)) == d, a * z.re + b * z.im == d)
                ),
            ),
        ),
    )
)
def line_is_projected_plane_section(l):
    a, b, d = l.fixes()
    normal = vec3.Vec3(a, b, d)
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
                vec3.dot(normal, north) != d,
                ForAll(
                    z,
                    Eq(vec3.dot(normal, embed(z)) == d, topology.sphere(center, r)[z]),
                ),
            ),
        ),
    )
)
def circle_is_projected_plane_section(l):
    center, r = l.fixes()
    l.intro()
    d = r * r - norm_sq(center)
    normal = vec3.Vec3(-2 * center.re, -2 * center.im, d + 1)
    l.exists(normal, d)
    l.split()
    l.auto(by=[plane_contains_north_iff(normal, d)])
    z = l.fix()
    l.have(vec3.dot(normal, north) != d, by=[plane_contains_north_iff(normal, d)])
    l.have(circle_center(normal, d) == center, by=[])
    l.have(circle_radius_sq(normal, d) == r * r, by=[])
    l.have(real.sqrt(r * r) == r, by=[real.sqrt_sqr(r), real.sqr.defn(r)])
    l.auto(by=[plane_section_projects_to_circle(normal, d, z)])
