"""Continuity of the real sine function and its power-series counterpart."""

from kdrag import Theorem
from kdrag.smt import ForAll, Lambda, Real
import kdrag.contrib.analysis.real as real

from .sine import *  # noqa: F403
from .trig import sin, sin_is_cont

x, S = Real("x"), Real("S")


@Theorem(real.is_cont(Lambda(x, sin(x))))
def is_cont_sin(l):
    l.exact(sin_is_cont)


@Theorem(ForAll(x, real.cont_at(Lambda(S, sin(S)), x)))
def cont_at_sin(l):
    l.fix()
    f = Lambda(x, sin(x))
    l.auto(by=[is_cont_sin, real.is_cont.defn(f)])
