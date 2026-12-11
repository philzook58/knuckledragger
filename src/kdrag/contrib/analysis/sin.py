"""Continuity of the real sine function and its power-series counterpart."""

from kdrag import Theorem
from kdrag.smt import ForAll, Lambda, Real
import kdrag.real as real
from kdrag.contrib.junk_drawer.theories.real import axioms as real_axioms

from .sine import *  # noqa: F403

x, S = Real("x"), Real("S")


@Theorem(real.is_cont(Lambda(x, real.sin(x))))
def is_cont_sin(l):
    l.auto(by=[real_axioms.sin_diff, real_axioms.diff_cont])


@Theorem(ForAll(x, real.cont_at(Lambda(S, real.sin(S)), x)))
def cont_at_sin(l):
    l.fix()
    f = Lambda(x, real.sin(x))
    l.auto(by=[is_cont_sin, real.is_cont.defn(f)])
