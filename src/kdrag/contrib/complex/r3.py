"""Three-dimensional real space, as needed for the Riemann sphere."""

import kdrag as kd
from kdrag import Struct, define
import kdrag.real as real
from kdrag.smt import Consts, ForAll, Reals

Vec3 = Struct("R3", ("x", kd.R), ("y", kd.R), ("z", kd.R))
u, v = Consts("u v", Vec3)
a = Reals("a")[0]

sub = kd.notation.sub.define([u, v], Vec3(u.x - v.x, u.y - v.y, u.z - v.z))
smul = define("R3.smul", [a, u], Vec3(a * u.x, a * u.y, a * u.z))
e3 = Vec3(0, 0, 1)

dot = define("R3.dot", [u, v], u.x * v.x + u.y * v.y + u.z * v.z)
dot_comm = ForAll([u, v], dot(u, v) == dot(v, u)).by(dot.defn)
dot_smul = ForAll([a, u, v], dot(smul(a, u), v) == a * dot(u, v)).by(
    dot.defn, smul.defn
)

norm2 = define("R3.norm2", [u], dot(u, u))
norm2_pos = ForAll(u, norm2(u) >= 0).by(norm2.defn, dot.defn)
dist = define("R3.dist", [u, v], real.sqrt(norm2(u - v)))
