"""
A generator that prints, reflected as a definition that returns requests.

`count(n)` yields a `Print` message for each of `0 .. n`. Python runs it with a handler for each effect:

>>> count.run(3, handlers={Print: lambda m: print(m.x)})
0
1
2
3
()

The definition runs in WebAssembly with the same handlers. Python answers each request:

>>> out = []
>>> count.run(3, handlers={Print: lambda m: out.append(m.x)}, wasm=True)
()
>>> out
[0, 1, 2, 3]

The definition returns a request, `Print(x, frame)` or `Ret(value)`, and `resume` continues from a frame:

>>> count.defn
|= ForAll(n, count(n) == count_loop0(n + 1, 0))
>>> count.loops[0].defn
|= ForAll([i!stop, i],
       count_loop0(i!stop, i) ==
       If(i < i!stop,
          Print(i, count_k0(i!stop, i)),
          Ret(tt)))
>>> count.resume[Print].defn
|= ForAll([k, answer],
       count_resume_Print(k, answer) ==
       count_loop0(count_k0_i!stop(k), count_k0_i(k) + 1))

`trace` is a handler in the logic: the numbers printed in at most `fuel` requests. It is also checked by
running it in WebAssembly:

>>> from kdrag.contrib.wasm import native_decide
>>> native_decide(trace(count.term(10), 12) == upto(0, 11)).reason[0]
'native_decide'
"""

from typing import NamedTuple

import kdrag as kd
from kdrag import Theorem, smt
from kdrag.contrib.reflect2 import effect, reflect
from kdrag.int import induct_nat
from kdrag.smt import Concat, Empty, ForAll, If, Unit

Int = smt.IntSort()
IntList = smt.SeqSort(Int)


@effect(kd.Unit)
class Print(NamedTuple):
    x: int


@reflect(Int, kd.Unit)
def count(n):
    for i in range(n + 1):
        yield Print(i)
    return ()


loop, resume = count.loops[0], count.resume[Print]
Request = count.range()
assert isinstance(Request, smt.DatatypeSortRef)
# `Print(x, k)` is the second constructor, after `Ret`
is_print, print_x, print_k = (
    Request.recognizer(1),
    Request.accessor(1, 0),
    Request.accessor(1, 1),
)

t, fuel = smt.Const("t", Request), smt.Int("fuel")
trace = smt.Function("trace", Request, Int, IntList)
trace = kd.define(
    "trace",
    [t, fuel],
    If(
        smt.And(fuel > 0, is_print(t)),
        Concat(Unit(print_x(t)), trace(resume(print_k(t), kd.Unit.tt), fuel - 1)),
        Empty(IntList),
    ),
)

i, n, stop = smt.Ints("i n stop")
upto = smt.Function("upto", Int, Int, IntList)
upto = kd.define(
    "upto", [i, n], If(i < n, Concat(Unit(i), upto(i + 1, n)), Empty(IntList))
)


@Theorem(
    ForAll(
        [fuel],
        fuel >= 0,
        ForAll([stop, i], stop - i < fuel, trace(loop(stop, i), fuel) == upto(i, stop)),
    )
)
def trace_loop(l):
    """With more fuel than the loop has steps left, it prints `i .. stop - 1`."""
    f = l.fix()
    l.intros()
    l.induct(f, using=induct_nat)
    # No fuel: `stop <= i`, so the loop returns at once
    l.fixes()
    l.intros()
    l.auto(by=[trace.defn, upto.defn, loop.defn])
    # One more unit of fuel: print `i`, then the loop from `i + 1`
    l.fix()
    l.intros()
    l.fixes()
    l.intros()
    l.auto(by=[trace.defn, upto.defn, loop.defn, resume.defn])


@Theorem(ForAll([n], n >= 0, trace(count(n), n + 2) == upto(0, n + 1)))
def count_prints(l):
    """
    `count(n)` prints `0 .. n` and returns. With `n + 2` requests of fuel, running out would print
    `n + 2` numbers, so it stopped at `Ret`.
    """
    _n = l.fix()
    l.intros()
    l.auto(by=[count.defn, trace_loop(_n + 2)])
