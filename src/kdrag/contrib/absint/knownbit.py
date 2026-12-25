"""
Known Bits Abstract Domain

https://pypy.org/posts/2024/08/toy-knownbits.html
https://arxiv.org/pdf/2105.05398 Sound, Precise, and Fast Abstract Interpretation with Tristate Numbers
"""

import kdrag as kd
import kdrag.smt as smt
import functools


def Knowns(x):
    return ~x.unknowns


def Zeros(x):
    return ~x.unknowns & ~x.ones


def Concat(a, b):
    """
    >>> a = KB1.const(1) # 1
    >>> b = KB1.const(0) # 0
    >>> Concat(a, b)
    KnownBits_2(Concat(ones(KnownBits_1.const(1)),
                       ones(KnownBits_1.const(0))),
                Concat(unknowns(KnownBits_1.const(1)),
                       unknowns(KnownBits_1.const(0))))
    """
    sa = a.ones.size()
    sb = b.ones.size()
    return KB(sa + sb).T.mk(
        smt.Concat(a.ones, b.ones), smt.Concat(a.unknowns, b.unknowns)
    )


@functools.cache
def KnownBitsSort(W):
    return kd.Struct(
        f"KnownBits_{W}",
        ("ones", smt.BitVecSort(W)),
        ("unknowns", smt.BitVecSort(W)),
    )


@functools.cache
def KnownBits(W):
    return KnownBits_(W)


class KnownBits_:
    def __init__(self, W):
        self.W = W
        KnownBits = KnownBitsSort(W)
        self.T = KnownBits
        Tname = KnownBits.sexpr() + "."
        x, y, z = smt.Consts("x y z", KnownBits)
        a, b, c = smt.Consts("a b c", smt.BitVecSort(W))

        setof = kd.define(
            Tname + "setof",
            [x],
            smt.Lambda([a], (~x.unknowns & a) == x.ones),
        )
        self.setof = setof
        self.getitem = kd.notation.getitem.register(
            KnownBits, lambda a, idx: setof(a)[idx]
        )

        kd.prove(KnownBits.mk(0, 0)[0], unfold=1)

        wf = kd.define(Tname + "wf", [x], (x.ones & x.unknowns) == 0)
        self.wf = wf

        const = kd.define(Tname + "const", [a], KnownBits.mk(a, 0))
        self.const = const
        is_const = kd.define(Tname + "is_const", [x], x.unknowns == 0)
        self.is_const = is_const

        self.set_const = kd.prove(smt.ForAll([a], const(a)[a]), unfold=1)

        self.is_const_unique = kd.prove(
            smt.ForAll(
                [x], wf(x), is_const(x), smt.Exists([a], smt.ForAll([b], x[b], a == b))
            ),
            unfold=1,
        )

        top = KnownBits.mk(0, -1)
        self.set_top = kd.prove(smt.ForAll([a], top[a]), unfold=1)

        zeros = kd.define(Tname + "zeros", [x], Zeros(x))
        self.zeros = zeros

        invert = kd.notation.invert.define([x], KnownBits.mk(Zeros(x), x.unknowns))
        self.invert = invert

        self.invert_const = kd.prove(smt.ForAll([a], ~const(a) == const(~a)), unfold=1)
        self.invert_top = kd.prove(~top == top, unfold=1)
        self.invert_invol = kd.prove(
            smt.ForAll([x], wf(x), invert(invert(x)) == x), unfold=1
        )
        self.set_invert = kd.prove(smt.ForAll([x, a], wf(x), x[a], (~x)[~a]), unfold=1)

        _ones = x.ones & y.ones
        _knowns = Zeros(x) | Zeros(y) | _ones
        self.and_ = kd.notation.and_.define([x, y], KnownBits.mk(_ones, ~_knowns))

        self.and_const = kd.prove(
            smt.ForAll([a, b], const(a) & const(b) == const(a & b)), unfold=1
        )
        # and_top = kd.prove(smt.ForAll([x], wf(x), x & top == ?), unfold=1)
        self.and_comm = kd.prove(
            smt.ForAll([x, y], wf(x), wf(y), x & y == y & x), unfold=1
        )
        self.and_assoc = kd.prove(
            smt.ForAll([x, y, z], wf(x), wf(y), wf(z), (x & y) & z == x & (y & z)),
            unfold=1,
        )
        self.set_and = kd.prove(
            smt.ForAll([x, y, a, b], wf(x), wf(y), x[a], y[b], (x & y)[a & b]), unfold=1
        )

        _ones = x.ones | y.ones
        _zeros = Zeros(x) & Zeros(y)
        _knowns = _ones | _zeros
        self.or_ = kd.notation.or_.define([x, y], KnownBits.mk(_ones, ~_knowns))

        self.or_const = kd.prove(
            smt.ForAll([a, b], const(a) | const(b) == const(a | b)), unfold=1
        )
        # or_top = kd.prove(smt.ForAll([x], wf(x), x | top == ?), unfold=1)
        self.or_comm = kd.prove(
            smt.ForAll([x, y], wf(x), wf(y), x | y == y | x), unfold=1
        )
        self.or_assoc = kd.prove(
            smt.ForAll([x, y, z], wf(x), wf(y), wf(z), (x | y) | z == x | (y | z)),
            unfold=1,
        )
        self.set_or = kd.prove(
            smt.ForAll([x, y, a, b], wf(x), wf(y), x[a], y[b], (x | y)[a | b]), unfold=1
        )


@functools.cache
def KB(W):
    return KnownBits(W)


KB1 = KB(1)


def test():
    """
    >>> True
    True
    >>> KB8 = KnownBits(8)
    >>> KB1 = KnownBits(1)
    """
