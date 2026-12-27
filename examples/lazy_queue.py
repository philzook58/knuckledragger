"""Okasaki's real-time queue, proved correct and compiled with lazy tails.

A queue is a front stream and the rear list in reverse. When the rear gets longer
than the front, ``rotate`` moves it over. That is a long computation, but the tails
are delayed, so it runs one step at a time: ``sched`` is the part of the front that
has not run yet, and every operation forces one cell of it. So every operation takes
constant time, even when an old queue is used again. (Okasaki, "Purely Functional
Data Structures", section 7.2.)

None of this shows in the proofs, where a delayed tail is as good as the tail.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import WasmFunction
from kdrag.smt import And, ForAll, If

Z = smt.IntSort()

Stream = kd.Inductive("LazyStream")
Stream.declare("nil")
Stream.declare("cons", ("head", Z), ("tail", kd.Lazy(smt.DatatypeSort("LazyStream"))))
Stream = Stream.create()

Queue = kd.Inductive("RealTimeQueue")
Queue.declare("mk", ("front", Stream), ("rear", Stream), ("sched", Stream))
Queue = Queue.create()

s, f, r, a, b = smt.Consts("s f r a b", Stream)
q = smt.Const("q", Queue)
x, k, total = smt.Ints("x k total")


def cons(x, s):
    return Stream.cons(x, kd.delay(s))


def tail(s):
    return kd.force(s.tail)


# front ++ reverse(rear) ++ a, when the rear is one longer than the front
rotate = smt.Function("rtq_rotate", Stream, Stream, Stream, Stream)
rotate = kd.define(
    "rtq_rotate",
    [f, r, a],
    If(
        f.is_nil,
        cons(r.head, a),
        cons(f.head, rotate(tail(f), tail(r), cons(r.head, a))),
    ),
)

# Run one step of the schedule. At its end the rear is one longer than the front.
_front = rotate(f, r, Stream.nil)
step = kd.define(
    "rtq_step",
    [f, r, s],
    If(s.is_nil, Queue.mk(_front, Stream.nil, _front), Queue.mk(f, r, tail(s))),
)

empty = Queue.mk(Stream.nil, Stream.nil, Stream.nil)
snoc = kd.define("rtq_snoc", [q, x], step(q.front, cons(x, q.rear), q.sched))
pop = kd.define("rtq_pop", [q], step(tail(q.front), q.rear, q.sched))


# What a queue means: the stream of its elements.

length = smt.Function("rtq_length", Stream, Z)
length = kd.define("rtq_length", [s], If(s.is_nil, 0, 1 + length(tail(s))))
append = smt.Function("rtq_append", Stream, Stream, Stream)
append = kd.define(
    "rtq_append", [s, a], If(s.is_nil, a, cons(s.head, append(tail(s), a)))
)
# reverse(r) ++ a
rev_append = smt.Function("rtq_rev_append", Stream, Stream, Stream)
rev_append = kd.define(
    "rtq_rev_append",
    [r, a],
    If(r.is_nil, a, rev_append(tail(r), cons(r.head, a))),
)
nil = Stream.nil
contents = kd.define("rtq_contents", [q], append(q.front, rev_append(q.rear, nil)))

# The schedule is as long as the front is longer than the rear.
valid = kd.define("rtq_valid", [q], length(q.sched) + length(q.rear) == length(q.front))


def by_induction(thm, by):
    """Induction on the first variable of ``thm``, then z3."""
    l = kd.Lemma(thm)
    l.induct(l.fix())
    l.auto(by=by)
    l.auto(by=by)
    return l.qed()


length_nonneg = by_induction(ForAll(s, length(s) >= 0), by=[length.defn])
append_nil = by_induction(ForAll(s, append(s, nil) == s), by=[append.defn])
append_assoc = by_induction(
    ForAll(s, ForAll([a, b], append(append(s, a), b) == append(s, append(a, b)))),
    by=[append.defn],
)
rev_append_append = by_induction(
    ForAll(
        r, ForAll([a, b], append(rev_append(r, a), b) == rev_append(r, append(a, b)))
    ),
    by=[append.defn, rev_append.defn],
)
rotate_eq = by_induction(
    ForAll(
        f,
        ForAll(
            [r, a],
            length(r) == length(f) + 1,
            rotate(f, r, a) == append(f, rev_append(r, a)),
        ),
    ),
    by=[length.defn, append.defn, rev_append.defn, rotate.defn, length_nonneg],
)


@kd.Theorem(
    ForAll(
        [f, r, s],
        length(s) + length(r) == length(f) + 1,
        And(
            valid(step(f, r, s)),
            contents(step(f, r, s)) == append(f, rev_append(r, nil)),
        ),
    )
)
def step_correct(l):
    """A step keeps the elements, and makes up for the one that was added or removed."""
    f, r, s = l.fixes()
    q = step(f, r, s)
    l.auto(
        by=[
            step.defn(f, r, s),
            contents.defn(q),
            valid.defn(q),
            length.defn(s),
            length.defn(nil),
            rev_append.defn(nil, nil),
            rotate_eq(f, r, nil),
            append_nil(rotate(f, r, nil)),
        ]
    )


empty_correct = kd.prove(
    And(valid(empty), contents(empty) == nil),
    by=[valid.defn, contents.defn, length.defn, append.defn, rev_append.defn],
)


@kd.Theorem(
    ForAll(
        [q, x],
        valid(q),
        And(
            valid(snoc(q, x)),
            contents(snoc(q, x)) == append(contents(q), cons(x, nil)),
        ),
    )
)
def snoc_correct(l):
    """snoc adds x at the end."""
    q, x = l.fixes()
    rear, last = cons(x, q.rear), cons(x, nil)
    l.auto(
        by=[
            snoc.defn(q, x),
            valid.defn(q),
            contents.defn(q),
            length.defn(rear),
            step_correct(q.front, rear, q.sched),
            # reverse(x :: rear) = reverse(rear) ++ [x]
            rev_append.defn(rear, nil),
            rev_append_append(q.rear, nil, last),
            append.defn(nil, last),
            append_assoc(q.front, rev_append(q.rear, nil), last),
        ]
    )


@kd.Theorem(
    ForAll(
        q,
        And(valid(q), contents(q) != nil),
        And(valid(pop(q)), contents(q) == cons(q.front.head, contents(pop(q)))),
    )
)
def pop_correct(l):
    """The head of the front is the first element, and pop removes it."""
    q = l.fix()
    l.auto(
        by=[
            pop.defn(q),
            valid.defn(q),
            contents.defn(q),
            length.defn(q.front),
            append.defn(q.front, rev_append(q.rear, nil)),
            step_correct(tail(q.front), q.rear, q.sched),
            # if the front is empty, so is the rear
            length.defn(q.rear),
            length_nonneg(tail(q.rear)),
            length_nonneg(q.sched),
            rev_append.defn(q.rear, nil),
        ]
    )


# Programs: fill a queue, and add up what comes out.

fill = smt.Function("rtq_fill", Z, Queue, Queue)
fill = kd.define("rtq_fill", [k, q], If(k <= 0, q, fill(k - 1, snoc(q, k))))
drain = smt.Function("rtq_drain", Z, Queue, Z, Z)
drain = kd.define(
    "rtq_drain",
    [k, q, total],
    If(k <= 0, total, drain(k - 1, pop(q), total + q.front.head)),
)
# add an element to the same queue k times
reuse = smt.Function("rtq_reuse", Z, Queue, Z, Z)
reuse = kd.define(
    "rtq_reuse",
    [k, q, total],
    If(k <= 0, total, reuse(k - 1, q, total + snoc(q, k).front.head)),
)

fill_and_drain = WasmFunction([k], drain(k, fill(k, empty), 0))
fill_and_reuse = WasmFunction([k], reuse(1000, fill(k, empty), 0))


if __name__ == "__main__":
    import time

    for n in [1, 10, 1000, 8190, 100_000]:
        assert fill_and_drain(n) == n * (n + 1) // 2
    # The next element starts a rotation when there are 2**i - 2, all of which wait
    for n in [1022, 8190, 65534]:
        start = time.perf_counter()
        assert fill_and_reuse(n) == 1000 * n
        ms = 1000 * (time.perf_counter() - start)
        print(f"fill {n} and add to that queue 1000 times: {ms:.1f} ms")
