"""
Python's `map`, `filter`, `any`, `all`, `range`, `enumerate` and `zip` as functions on z3 sequences,
with lemmas about them.

`map` and `foldl` are z3's own. `any(bs)` says that `bs` contains `True`, and `all(bs)` that it does
not contain `False`. `filter` is defined with `foldl`, and `range` by recursion. `enumerate` and `zip`
are z3's `SeqMapI`, which `contrib.wasm` does not compile yet.

>>> Int, Bool = smt.IntSort(), smt.BoolSort()
>>> x = smt.Int("x")
>>> xs, ys = smt.Consts("xs ys", smt.SeqSort(Int))
>>> pos = smt.Lambda(x, x > 0)
>>> map(pos, xs), filter(pos, xs)
(seq.map(Lambda(x, x > 0), xs), seq.filter(Lambda(x, x > 0), xs))

A lemma is a function from sorts to a proof. `T` is the sort of the elements, `U` and `V` those of
what they are mapped to, and `A` that of an accumulator. The names are those of Lean's `List` lemmas,
if it has them. Lemmas about a fixed sort, like `all_iff` and `length_range`, are just proofs.

>>> filter_append(Int)
|= ForAll([p, xs, ys],
       seq.filter(p, Concat(xs, ys)) ==
       Concat(seq.filter(p, xs), seq.filter(p, ys)))
>>> kd.prove(filter(pos, xs + ys) == filter(pos, xs) + filter(pos, ys), by=[filter_append(Int)])
|= ...

z3 simplifies `map` and `foldl` of `[]`, `[x]` and `xs + ys` by itself, and so `any`, `all` and
`enumerate`. It needs no lemma for these, but they can be used to rewrite.

>>> kd.prove(all(map(pos, xs + ys)) == smt.And(all(map(pos, xs)), all(map(pos, ys))))
|= ...

What they say about the elements does need one. If the goal has a function defined with them, `unfold` it
first. With its definition in `by` too, z3 may time out.

>>> i = smt.Int("i")
>>> in_range = smt.And(i >= 0, i < smt.Length(xs))
>>> kd.prove(smt.Implies(smt.And(all(map(pos, xs)), in_range), xs[i] > 0), by=[all_map_iff(Int)])
|= ...

One sort does not work: at z3's `RoundingMode`, z3 5.5 never finishes on a goal that compares an `xs[i]`
(issue #353). `contains_iff`, `any_map_iff`, `all_map_iff`, `nth_append`, `ext_nth` and most lemmas about
`filter` and `zip` time out there.
"""

import functools

import kdrag as kd
import kdrag.smt as smt
from kdrag.int import induct_nat

INT, BOOL = smt.IntSort(), smt.BoolSort()

map = smt.SeqMap
foldl = smt.SeqFoldLeft


def any(bs: smt.SeqRef) -> smt.BoolRef:
    """Is some element of `bs` true?"""
    return smt.Contains(bs, smt.Unit(smt.BoolVal(True)))


def all(bs: smt.SeqRef) -> smt.BoolRef:
    """Is every element of `bs` true?"""
    return smt.Not(smt.Contains(bs, smt.Unit(smt.BoolVal(False))))


@functools.cache
def filter_decl(T: smt.SortRef) -> smt.FuncDeclRef:
    """
    >>> filter_decl(smt.IntSort()).defn
    |= ForAll([p, xs],
           seq.filter(p, xs) ==
           seq.fold_left(Lambda([acc, x],
                                If(p[x], Concat(acc, Unit(x)), acc)),
                         Empty(Seq(Int)),
                         xs))
    """
    acc, xs = smt.Consts("acc xs", smt.SeqSort(T))
    x, p = smt.Const("x", T), smt.Const("p", smt.ArraySort(T, BOOL))
    step = smt.Lambda([acc, x], smt.If(p[x], acc + smt.Unit(x), acc))
    return kd.define("seq.filter", [p, xs], foldl(step, smt.Empty(xs.sort()), xs))


def filter(p: smt.ArrayRef, xs: smt.SeqRef) -> smt.SeqRef:
    """The elements of `xs` that satisfy `p`."""
    return filter_decl(xs.sort().basis())(p, xs)


_lo, _hi = smt.Ints("lo hi")
range = smt.Function("seq.range", INT, INT, smt.SeqSort(INT))
"""`range(lo, hi)` is the integers from `lo` up to but not including `hi`."""
range = kd.define(
    "seq.range",
    [_lo, _hi],
    smt.If(_lo < _hi, smt.Unit(_lo) + range(_lo + 1, _hi), smt.Empty(smt.SeqSort(INT))),
    decreases=_hi - _lo,
)


def enumerate(xs: smt.SeqRef, start=0) -> smt.SeqRef:
    """
    The pairs `(start + i, xs[i])`.

    >>> xs = smt.Const("xs", smt.SeqSort(smt.BoolSort()))
    >>> enumerate(xs).sort()
    Seq(Tuple2_Int_Bool)
    """
    i, x = smt.Int("i"), smt.Const("x", xs.sort().basis())
    return smt.SeqMapI(smt.Lambda([i, x], kd.tuple_(i, x)), start, xs)


@functools.cache
def zip_decl(T: smt.SortRef, U: smt.SortRef) -> smt.FuncDeclRef:
    """
    >>> zip_decl(smt.IntSort(), smt.BoolSort()).defn
    |= ForAll([xs, ys],
           seq.zip(xs, ys) ==
           seq.mapi(Lambda([i, x],
                           Tuple2_Int_Bool(x, Nth(ys, i))),
                    0,
                    seq.extract(xs,
                                0,
                                If(Length(xs) <= Length(ys),
                                   Length(xs),
                                   Length(ys)))))
    """
    xs, ys = smt.Const("xs", smt.SeqSort(T)), smt.Const("ys", smt.SeqSort(U))
    i, x = smt.Int("i"), smt.Const("x", T)
    m, n = smt.Length(xs), smt.Length(ys)
    pair = smt.Lambda([i, x], kd.tuple_(x, ys[i]))
    both = smt.SubSeq(xs, 0, smt.If(m <= n, m, n))
    return kd.define("seq.zip", [xs, ys], smt.SeqMapI(pair, 0, both))


def zip(xs: smt.SeqRef, ys: smt.SeqRef) -> smt.SeqRef:
    """The pairs `(xs[i], ys[i])`, as many as the shorter of the two has."""
    return zip_decl(xs.sort().basis(), ys.sort().basis())(xs, ys)


def _vars(T: smt.SortRef):
    """Two sequences, an element, and two predicates."""
    xs, ys = smt.Consts("xs ys", smt.SeqSort(T))
    p, q = smt.Consts("p q", smt.ArraySort(T, BOOL))
    return xs, ys, smt.Const("x", T), p, q


# Membership


@functools.cache
def contains_iff(T: smt.SortRef) -> kd.Proof:
    """
    >>> contains_iff(smt.IntSort())
    |= ForAll([xs, x],
           Contains(xs, Unit(x)) ==
           (Exists(i, And(i >= 0, i < Length(xs), Nth(xs, i) == x))))
    """
    xs, _, x, _, _ = _vars(T)
    i = smt.Int("i")
    exists = smt.Exists([i], i >= 0, i < smt.Length(xs), smt.Eq(xs[i], x))

    @kd.Theorem(smt.ForAll([xs, x], smt.Eq(smt.Contains(xs, smt.Unit(x)), exists)))
    def contains_iff(l):
        xs, x = l.fixes()
        # The first place where it is found is a witness
        k = smt.IndexOf(xs, smt.Unit(x), 0)
        found = smt.And(k >= 0, k < smt.Length(xs), smt.Eq(xs[k], x))
        l.have(smt.Implies(smt.Contains(xs, smt.Unit(x)), found), by=[])
        at = smt.Contains(xs, smt.Unit(xs[i]))
        l.have(smt.ForAll([i], i >= 0, i < smt.Length(xs), at), by=[])
        l.auto()

    return contains_iff


@functools.cache
def nth_append(T: smt.SortRef) -> kd.Proof:
    """
    >>> nth_append(smt.IntSort())
    |= ForAll([xs, ys, i],
           Implies(i >= 0,
                   Implies(i < Length(xs) + Length(ys),
                           Nth(Concat(xs, ys), i) ==
                           If(i < Length(xs),
                              Nth(xs, i),
                              Nth(ys, i - Length(xs))))))
    """
    xs, ys, *_ = _vars(T)
    i, n = smt.Int("i"), smt.Length(xs)
    at = smt.If(i < n, xs[i], ys[i - n])
    return kd.prove(
        smt.ForAll(
            [xs, ys, i], i >= 0, i < n + smt.Length(ys), smt.Eq((xs + ys)[i], at)
        )
    )


@functools.cache
def ext_nth(T: smt.SortRef) -> kd.Proof:
    """
    Sequences are equal if their lengths and elements are. z3 does not see this by itself.

    >>> ext_nth(smt.IntSort())
    |= ForAll([xs, ys],
           Implies(Length(xs) == Length(ys),
                   Implies(ForAll(i,
                                  Implies(i >= 0,
                                          Implies(i < Length(xs),
                                            Nth(xs, i) ==
                                            Nth(ys, i)))),
                           xs == ys)))
    """
    xs, ys, *_ = _vars(T)
    i = smt.Int("i")
    same = smt.ForAll([i], i >= 0, i < smt.Length(xs), smt.Eq(xs[i], ys[i]))

    @kd.Theorem(
        smt.ForAll([xs, ys], smt.Length(xs) == smt.Length(ys), same, smt.Eq(xs, ys))
    )
    def ext_nth(l):
        xs, ys = l.fixes()
        l.generalize(ys)
        l.induct(xs)
        l.auto()
        x, xs = l.fixes()
        ih = l.intro()
        ys = l.fix()
        l.induct(ys)
        l.auto()
        y, ys = l.fixes()
        l.clear(l.intro())
        _, same = l.intros()
        # The rests are equal, since what is at `i` in them is at `i + 1` in the whole
        length = l.have(smt.Length(xs) == smt.Length(ys), by=[])
        at = smt.Eq(xs[i], ys[i])
        rest = l.have(smt.ForAll([i], i >= 0, i < smt.Length(xs), at))
        l.clear(ih)
        j = l.fix()
        l.intros()
        l.specialize(same, j + 1)
        nth = nth_append(T)
        l.auto(by=[nth(smt.Unit(x), xs, j + 1), nth(smt.Unit(y), ys, j + 1)])
        l.specialize(ih, ys, length, rest)
        l.specialize(same, 0)
        l.auto()

    return ext_nth


_i = smt.Int("i")
_bs = smt.Const("bs", smt.SeqSort(BOOL))


@kd.Theorem(
    smt.ForAll(
        [_bs],
        smt.Eq(any(_bs), smt.Exists([_i], _i >= 0, _i < smt.Length(_bs), _bs[_i])),
    )
)
def any_iff(l):
    bs = l.fix()
    l.auto(by=[contains_iff(BOOL)(bs, smt.BoolVal(True))])


@kd.Theorem(
    smt.ForAll(
        [_bs],
        smt.Eq(all(_bs), smt.ForAll([_i], _i >= 0, _i < smt.Length(_bs), _bs[_i])),
    )
)
def all_iff(l):
    bs = l.fix()
    l.auto(by=[contains_iff(BOOL)(bs, smt.BoolVal(False))])


@functools.cache
def any_map_iff(T: smt.SortRef) -> kd.Proof:
    """
    `any_iff` for `any(p(x) for x in xs)`. z3 finds where to use this one by itself.

    >>> any_map_iff(smt.IntSort())
    |= ForAll([p, xs],
           Contains(seq.map(p, xs), Unit(True)) ==
           (Exists(i,
                   And(i >= 0, i < Length(xs), p[Nth(xs, i)]))))
    """
    xs, _, _, p, _ = _vars(T)
    exists = smt.Exists([_i], _i >= 0, _i < smt.Length(xs), p[xs[_i]])
    return smt.ForAll([p, xs], smt.Eq(any(map(p, xs)), exists)).fun(
        lambda p, xs, goal: goal.by(any_iff(map(p, xs)))
    )


@functools.cache
def all_map_iff(T: smt.SortRef) -> kd.Proof:
    """
    `all_iff` for `all(p(x) for x in xs)`. z3 finds where to use this one by itself.

    >>> all_map_iff(smt.IntSort())
    |= ForAll([p, xs],
           Not(Contains(seq.map(p, xs), Unit(False))) ==
           (ForAll(i,
                   Implies(i >= 0,
                           Implies(i < Length(xs), p[Nth(xs, i)])))))
    """
    xs, _, _, p, _ = _vars(T)
    forall = smt.ForAll([_i], _i >= 0, _i < smt.Length(xs), p[xs[_i]])
    return smt.ForAll([p, xs], smt.Eq(all(map(p, xs)), forall)).fun(
        lambda p, xs, goal: goal.by(all_iff(map(p, xs)))
    )


# `map` and `foldl`


def _funs(T: smt.SortRef, U: smt.SortRef):
    """Two functions from `T` to `U`."""
    return smt.Consts("f g", smt.ArraySort(T, U))


@functools.cache
def map_id(T: smt.SortRef) -> kd.Proof:
    """
    >>> map_id(smt.IntSort())
    |= ForAll(xs, seq.map(Lambda(x, x), xs) == xs)
    """
    xs, _, x, _, _ = _vars(T)
    return kd.prove(smt.ForAll([xs], smt.Eq(map(smt.Lambda(x, x), xs), xs)))


@functools.cache
def map_map(T: smt.SortRef, U: smt.SortRef, V: smt.SortRef) -> kd.Proof:
    """
    >>> map_map(smt.IntSort(), smt.IntSort(), smt.BoolSort())
    |= ForAll([g, f, xs],
           seq.map(g, seq.map(f, xs)) ==
           seq.map(Lambda(x, g[f[x]]), xs))
    """
    xs, _, x, _, _ = _vars(T)
    f, g = _funs(T, U)[0], _funs(U, V)[1]
    both = smt.Lambda(x, g[f[x]])
    return kd.prove(smt.ForAll([g, f, xs], smt.Eq(map(g, map(f, xs)), map(both, xs))))


@functools.cache
def map_append(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> map_append(smt.IntSort(), smt.BoolSort())
    |= ForAll([f, xs, ys],
           seq.map(f, Concat(xs, ys)) ==
           Concat(seq.map(f, xs), seq.map(f, ys)))
    """
    (xs, ys, *_), (f, _) = _vars(T), _funs(T, U)
    return kd.prove(
        smt.ForAll([f, xs, ys], smt.Eq(map(f, xs + ys), map(f, xs) + map(f, ys)))
    )


@functools.cache
def length_map(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> length_map(smt.IntSort(), smt.BoolSort())
    |= ForAll([f, xs], Length(seq.map(f, xs)) == Length(xs))
    """
    (xs, *_), (f, _) = _vars(T), _funs(T, U)
    return kd.prove(smt.ForAll([f, xs], smt.Eq(smt.Length(map(f, xs)), smt.Length(xs))))


@functools.cache
def nth_map(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> nth_map(smt.IntSort(), smt.BoolSort())
    |= ForAll([f, xs, i],
           Implies(i >= 0,
                   Implies(i < Length(xs),
                           Nth(seq.map(f, xs), i) == f[Nth(xs, i)])))
    """
    (xs, *_), (f, _), i = _vars(T), _funs(T, U), smt.Int("i")
    same = smt.Eq(map(f, xs)[i], f[xs[i]])
    return kd.prove(smt.ForAll([f, xs, i], i >= 0, i < smt.Length(xs), same))


@functools.cache
def map_congr(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> map_congr(smt.IntSort(), smt.BoolSort())
    |= ForAll([f, g, xs],
           Implies(ForAll(x,
                          Implies(Contains(xs, Unit(x)),
                                  f[x] == g[x])),
                   seq.map(f, xs) == seq.map(g, xs)))
    """
    (xs, _, x, _, _), (f, g) = _vars(T), _funs(T, U)
    same = smt.ForAll([x], smt.Contains(xs, smt.Unit(x)), smt.Eq(f[x], g[x]))

    @kd.Theorem(smt.ForAll([f, g, xs], same, smt.Eq(map(f, xs), map(g, xs))))
    def map_congr(l):
        _, _, xs = l.fixes()
        l.induct(xs)
        l.auto()
        l.fixes()
        l.auto()

    return map_congr


@functools.cache
def foldl_append(T: smt.SortRef, A: smt.SortRef) -> kd.Proof:
    """
    >>> foldl_append(smt.IntSort(), smt.IntSort())
    |= ForAll([h, a, xs, ys],
           seq.fold_left(h, a, Concat(xs, ys)) ==
           seq.fold_left(h, seq.fold_left(h, a, xs), ys))
    """
    xs, ys, *_ = _vars(T)
    h, a = smt.Const("h", smt.ArraySort(A, T, A)), smt.Const("a", A)
    both = foldl(h, foldl(h, a, xs), ys)
    return kd.prove(smt.ForAll([h, a, xs, ys], smt.Eq(foldl(h, a, xs + ys), both)))


@functools.cache
def foldl_map(T: smt.SortRef, U: smt.SortRef, A: smt.SortRef) -> kd.Proof:
    """
    >>> foldl_map(smt.IntSort(), smt.BoolSort(), smt.IntSort())
    |= ForAll([h, f, xs, a],
           seq.fold_left(h, a, seq.map(f, xs)) ==
           seq.fold_left(Lambda([a, x], Select(h, a, f[x])),
                         a,
                         xs))
    """
    (xs, _, x, _, _), (f, _) = _vars(T), _funs(T, U)
    h, a = smt.Const("h", smt.ArraySort(A, U, A)), smt.Const("a", A)
    both = foldl(smt.Lambda([a, x], h[a, f[x]]), a, xs)

    @kd.Theorem(smt.ForAll([h, f, xs, a], smt.Eq(foldl(h, a, map(f, xs)), both)))
    def foldl_map(l):
        h, f, xs, a = l.fixes()
        l.generalize(a)
        l.induct(xs)
        l.fix()
        l.auto()
        # The accumulator after the first element
        x, _ = l.fixes()
        ih = l.intro()
        a = l.fix()
        l.specialize(ih, h[a, f[x]])
        l.auto()

    return foldl_map


# `filter`


@functools.cache
def filter_nil(T: smt.SortRef) -> kd.Proof:
    """
    >>> filter_nil(smt.IntSort())
    |= ForAll(p, seq.filter(p, Empty(Seq(Int))) == Empty(Seq(Int)))
    """
    xs, _, _, p, _ = _vars(T)
    nil = smt.Empty(xs.sort())
    return kd.prove(
        smt.ForAll([p], smt.Eq(filter(p, nil), nil)), by=[filter_decl(T).defn]
    )


@functools.cache
def filter_append(T: smt.SortRef) -> kd.Proof:
    """
    >>> filter_append(smt.IntSort())
    |= ForAll([p, xs, ys],
           seq.filter(p, Concat(xs, ys)) ==
           Concat(seq.filter(p, xs), seq.filter(p, ys)))
    """
    xs, ys, _, p, _ = _vars(T)
    decl = filter_decl(T)

    @kd.Theorem(
        smt.ForAll(
            [p, xs, ys], smt.Eq(filter(p, xs + ys), filter(p, xs) + filter(p, ys))
        )
    )
    def filter_append(l):
        # By induction on `ys` as `[]`, `[y]` or `a + b`, for all `xs`. z3 can take the last element
        # off a fold, but not the first.
        _, xs, ys = l.fixes()
        l.generalize(xs)
        l.induct(ys, using=kd.notation.induct_seq)
        # Unfold, since giving z3 the definition times out for some sorts, like BitVec(8)
        l.fix()
        l.unfold(decl)
        l.auto()
        l.fix()
        l.fix()
        l.unfold(decl)
        l.auto()
        a, _ = l.fixes()
        ih_a = l.intro()
        ih_b = l.intro()
        xs = l.fix()
        l.specialize(ih_a, xs)
        l.specialize(ih_b, xs + a, keep=True)
        l.specialize(ih_b, a)
        l.auto()

    return filter_append


@functools.cache
def filter_cons(T: smt.SortRef) -> kd.Proof:
    """
    >>> filter_cons(smt.IntSort())
    |= ForAll([p, x, xs],
           seq.filter(p, Concat(Unit(x), xs)) ==
           If(p[x],
              Concat(Unit(x), seq.filter(p, xs)),
              seq.filter(p, xs)))
    """
    xs, _, x, p, _ = _vars(T)
    rest = filter(p, xs)

    @kd.Theorem(
        smt.ForAll(
            [p, x, xs],
            smt.Eq(filter(p, smt.Unit(x) + xs), smt.If(p[x], smt.Unit(x) + rest, rest)),
        )
    )
    def filter_cons(l):
        p, x, xs = l.fixes()
        l.rw(filter_append(T)(p, smt.Unit(x), xs))
        l.auto(by=[filter_decl(T).defn(p, smt.Unit(x))])

    return filter_cons


@functools.cache
def length_filter_le(T: smt.SortRef) -> kd.Proof:
    """
    >>> length_filter_le(smt.IntSort())
    |= ForAll([p, xs], Length(seq.filter(p, xs)) <= Length(xs))
    """
    xs, _, _, p, _ = _vars(T)

    @kd.Theorem(smt.ForAll([p, xs], smt.Length(filter(p, xs)) <= smt.Length(xs)))
    def length_filter_le(l):
        p, xs = l.fixes()
        l.induct(xs)
        l.auto(by=[filter_nil(T)(p)])
        x, xs = l.fixes()
        l.auto(by=[filter_cons(T)(p, x, xs)])

    return length_filter_le


@functools.cache
def contains_filter(T: smt.SortRef) -> kd.Proof:
    """
    >>> contains_filter(smt.IntSort())
    |= ForAll([p, xs, x],
           Contains(seq.filter(p, xs), Unit(x)) ==
           And(Contains(xs, Unit(x)), p[x]))
    """
    xs, _, x, p, _ = _vars(T)
    both = smt.And(smt.Contains(xs, smt.Unit(x)), p[x])

    @kd.Theorem(
        smt.ForAll([p, xs, x], smt.Eq(smt.Contains(filter(p, xs), smt.Unit(x)), both))
    )
    def contains_filter(l):
        p, xs, _ = l.fixes()
        l.induct(xs)
        l.auto(by=[filter_nil(T)(p)])
        y, xs = l.fixes()
        l.auto(by=[filter_cons(T)(p, y, xs)])

    return contains_filter


@functools.cache
def all_filter(T: smt.SortRef) -> kd.Proof:
    """
    >>> all_filter(smt.IntSort())
    |= ForAll([p, xs],
           Not(Contains(seq.map(p, seq.filter(p, xs)),
                        Unit(False))))
    """
    xs, _, _, p, _ = _vars(T)

    @kd.Theorem(smt.ForAll([p, xs], all(map(p, filter(p, xs)))))
    def all_filter(l):
        p, xs = l.fixes()
        l.induct(xs)
        l.auto(by=[filter_nil(T)(p)])
        x, xs = l.fixes()
        # Without the cases, z3 times out for some sorts
        cons = filter_cons(T)(p, x, xs)
        l.cases(p[x])
        l.auto(by=[cons])
        l.auto(by=[cons])

    return all_filter


@functools.cache
def filter_filter(T: smt.SortRef) -> kd.Proof:
    """
    >>> filter_filter(smt.IntSort())
    |= ForAll([q, p, xs],
           seq.filter(q, seq.filter(p, xs)) ==
           seq.filter(Lambda(x, And(p[x], q[x])), xs))
    """
    xs, _, x, p, q = _vars(T)

    def both(p, q):
        return smt.Lambda(x, smt.And(p[x], q[x]))

    @kd.Theorem(
        smt.ForAll([q, p, xs], smt.Eq(filter(q, filter(p, xs)), filter(both(p, q), xs)))
    )
    def filter_filter(l):
        q, p, xs = l.fixes()
        nil, cons = filter_nil(T), filter_cons(T)
        l.induct(xs)
        l.auto(by=[nil(p), nil(q), nil(both(p, q))])
        x, xs = l.fixes()
        l.auto(by=[cons(p, x, xs), cons(q, x, filter(p, xs)), cons(both(p, q), x, xs)])

    return filter_filter


@functools.cache
def filter_map(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> filter_map(smt.IntSort(), smt.IntSort())
    |= ForAll([p, f, xs],
           seq.filter(p, seq.map(f, xs)) ==
           seq.map(f, seq.filter(Lambda(x, p[f[x]]), xs)))
    """
    (xs, _, x, _, _), (f, _) = _vars(T), _funs(T, U)
    p, q = smt.Const("p", smt.ArraySort(U, BOOL)), _vars(T)[-1]
    before = smt.ForAll([x], q[x] == p[f[x]])

    # Not with the lambda for `q`: if `T` is `U`, z3 compares it to `p` and may time out
    @kd.Theorem(
        smt.ForAll(
            [p, f, q],
            before,
            smt.ForAll([xs], smt.Eq(filter(p, map(f, xs)), map(f, filter(q, xs)))),
        )
    )
    def of_before(l):
        p, f, q = l.fixes()
        before = l.intro()
        xs = l.fix()
        l.induct(xs)
        l.auto(by=[filter_nil(U)(p), filter_nil(T)(q)])
        x, xs = l.fixes()
        l.specialize(before, x)
        cons = filter_cons(U)(p, f[x], map(f, xs)), filter_cons(T)(q, x, xs)
        l.cases(q[x])
        l.auto(by=cons)
        l.auto(by=cons)

    q = smt.Lambda(x, p[f[x]])
    return kd.prove(
        smt.ForAll([p, f, xs], smt.Eq(filter(p, map(f, xs)), map(f, filter(q, xs)))),
        by=[of_before],
    )


# `range`

_n = smt.Int("n")


@kd.Theorem(
    smt.ForAll([_n], _n >= 0, smt.ForAll([_lo], smt.Length(range(_lo, _lo + _n)) == _n))
)
def _length_range(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=induct_nat)
    lo = l.fix()
    l.auto(by=[range.defn(lo, lo)])
    n = l.fix()
    l.intros()
    lo = l.fix()
    l.auto(by=[range.defn(lo, lo + n + 1)])


@kd.Theorem(
    smt.ForAll(
        [_lo, _hi], smt.Length(range(_lo, _hi)) == smt.If(_lo <= _hi, _hi - _lo, 0)
    )
)
def length_range(l):
    lo, hi = l.fixes()
    l.auto(by=[_length_range(hi - lo), range.defn(lo, hi)])


@kd.Theorem(
    smt.ForAll(
        [_i],
        _i >= 0,
        smt.ForAll([_lo, _hi], _i < _hi - _lo, range(_lo, _hi)[_i] == _lo + _i),
    )
)
def _nth_range(l):
    i = l.fix()
    l.intro()
    l.induct(i, using=induct_nat)
    lo, hi = l.fixes()
    l.auto(by=[range.defn(lo, hi)])
    # The rest of a range is a range, one shorter
    i = l.fix()
    l.intro()
    ih = l.intro()
    lo, hi = l.fixes()
    l.specialize(ih, lo + 1, hi)
    l.auto(by=[range.defn(lo, hi), length_range(lo + 1, hi)])


@kd.Theorem(
    smt.ForAll([_lo, _hi, _i], _i >= 0, _i < _hi - _lo, range(_lo, _hi)[_i] == _lo + _i)
)
def nth_range(l):
    _, _, i = l.fixes()
    l.auto(by=[_nth_range(i)])


# `enumerate`


@functools.cache
def length_enumerate(T: smt.SortRef) -> kd.Proof:
    """
    >>> length_enumerate(smt.BoolSort())
    |= ForAll([xs, n],
           Length(seq.mapi(Lambda([i, x], Tuple2_Int_Bool(i, x)),
                           n,
                           xs)) ==
           Length(xs))
    """
    xs, *_ = _vars(T)
    return kd.prove(
        smt.ForAll([xs, _n], smt.Length(enumerate(xs, _n)) == smt.Length(xs))
    )


@functools.cache
def nth_enumerate(T: smt.SortRef) -> kd.Proof:
    """
    >>> nth_enumerate(smt.BoolSort())
    |= ForAll([xs, n, i],
           Implies(i >= 0,
                   Implies(i < Length(xs),
                           Nth(seq.mapi(Lambda([i, x],
                                            Tuple2_Int_Bool(i,
                                            x)),
                                        n,
                                        xs),
                               i) ==
                           Tuple2_Int_Bool(n + i, Nth(xs, i)))))
    """
    xs, *_ = _vars(T)
    same = smt.Eq(enumerate(xs, _n)[_i], kd.tuple_(_n + _i, xs[_i]))
    return kd.prove(smt.ForAll([xs, _n, _i], _i >= 0, _i < smt.Length(xs), same))


@functools.cache
def enumerate_append(T: smt.SortRef) -> kd.Proof:
    """
    >>> enumerate_append(smt.BoolSort())
    |= ForAll([xs, ys, n],
           seq.mapi(Lambda([i, x], Tuple2_Int_Bool(i, x)),
                    n,
                    Concat(xs, ys)) ==
           Concat(seq.mapi(Lambda([i, x], Tuple2_Int_Bool(i, x)),
                           n,
                           xs),
                  seq.mapi(Lambda([i, x], Tuple2_Int_Bool(i, x)),
                           n + Length(xs),
                           ys)))
    """
    xs, ys, *_ = _vars(T)
    both = enumerate(xs, _n) + enumerate(ys, _n + smt.Length(xs))
    return kd.prove(smt.ForAll([xs, ys, _n], smt.Eq(enumerate(xs + ys, _n), both)))


@functools.cache
def map_snd_enumerate(T: smt.SortRef) -> kd.Proof:
    """
    >>> map_snd_enumerate(smt.BoolSort())
    |= ForAll([xs, n],
           seq.map(Lambda(pair, _1(pair)),
                   seq.mapi(Lambda([i, x],
                                   Tuple2_Int_Bool(i, x)),
                            n,
                            xs)) ==
           xs)
    """
    xs, *_ = _vars(T)
    pair = smt.Const("pair", kd.TupleSort(INT, T))
    elements = map(smt.Lambda(pair, pair._1), enumerate(xs, _n))

    @kd.Theorem(smt.ForAll([xs, _n], smt.Eq(elements, xs)))
    def map_snd_enumerate(l):
        xs, n = l.fixes()
        l.generalize(n)
        l.induct(xs)
        l.auto()
        # The rest starts one later
        l.fixes()
        ih = l.intro()
        n = l.fix()
        l.specialize(ih, n + 1)
        l.auto()

    return map_snd_enumerate


# `zip`


def _zip_vars(T: smt.SortRef, U: smt.SortRef):
    """Two sequences of each sort."""
    return *_vars(T)[:2], *smt.Consts("us vs", smt.SeqSort(U))


@functools.cache
def length_zip(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> length_zip(smt.IntSort(), smt.BoolSort())
    |= ForAll([xs, us],
           Length(seq.zip(xs, us)) ==
           If(Length(xs) <= Length(us), Length(xs), Length(us)))
    """
    xs, _, us, _ = _zip_vars(T, U)
    m, n = smt.Length(xs), smt.Length(us)
    return kd.prove(
        smt.ForAll([xs, us], smt.Length(zip(xs, us)) == smt.If(m <= n, m, n)),
        by=[zip_decl(T, U).defn],
    )


@functools.cache
def nth_zip(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> nth_zip(smt.IntSort(), smt.BoolSort())
    |= ForAll([xs, us, i],
           Implies(i >= 0,
                   Implies(i < Length(xs),
                           Implies(i < Length(us),
                                   Nth(seq.zip(xs, us), i) ==
                                   Tuple2_Int_Bool(Nth(xs, i),
                                            Nth(us, i))))))
    """
    xs, _, us, _ = _zip_vars(T, U)
    same = smt.Eq(zip(xs, us)[_i], kd.tuple_(xs[_i], us[_i]))

    @kd.Theorem(
        smt.ForAll(
            [xs, us, _i], _i >= 0, _i < smt.Length(xs), _i < smt.Length(us), same
        )
    )
    def nth_zip(l):
        xs, us, i = l.fixes()
        l.intros()
        l.unfold(zip_decl(T, U))
        m, n = smt.Length(xs), smt.Length(us)
        both = smt.SubSeq(xs, 0, smt.If(m <= n, m, n))
        l.have(smt.Eq(both[i], xs[i]), by=[])
        l.auto()

    return nth_zip


@functools.cache
def zip_append(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> zip_append(smt.IntSort(), smt.BoolSort())
    |= ForAll([xs, ys, us, vs],
           Implies(Length(xs) == Length(us),
                   seq.zip(Concat(xs, ys), Concat(us, vs)) ==
                   Concat(seq.zip(xs, us), seq.zip(ys, vs))))
    """
    xs, ys, us, vs = _zip_vars(T, U)
    both = zip(xs, us) + zip(ys, vs)

    @kd.Theorem(
        smt.ForAll(
            [xs, ys, us, vs],
            smt.Length(xs) == smt.Length(us),
            smt.Eq(zip(xs + ys, us + vs), both),
        )
    )
    def zip_append(l):
        xs, ys, us, vs = l.fixes()
        l.intro()
        whole, left, right = zip(xs + ys, us + vs), zip(xs, us), zip(ys, vs)
        length, nth = length_zip(T, U), nth_zip(T, U)
        lengths = [length(xs + ys, us + vs), length(xs, us), length(ys, vs)]
        pairs = whole.sort().basis()
        l.apply(ext_nth(pairs)(whole, left + right))
        l.split()
        l.auto(by=lengths)
        i = l.fix()
        l.intros()
        j = i - smt.Length(xs)
        pair = [nth(xs + ys, us + vs, i), nth(xs, us, i), nth(ys, vs, j)]
        parts = [
            nth_append(T)(xs, ys, i),
            nth_append(U)(us, vs, i),
            nth_append(pairs)(left, right, i),
        ]
        l.auto(by=lengths + pair + parts)

    return zip_append


@functools.cache
def zip_cons(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> zip_cons(smt.IntSort(), smt.BoolSort())
    |= ForAll([x, xs, u, us],
           seq.zip(Concat(Unit(x), xs), Concat(Unit(u), us)) ==
           Concat(Unit(Tuple2_Int_Bool(x, u)), seq.zip(xs, us)))
    """
    xs, _, us, _ = _zip_vars(T, U)
    x, u = smt.Const("x", T), smt.Const("u", U)
    both = smt.Unit(kd.tuple_(x, u)) + zip(xs, us)

    @kd.Theorem(
        smt.ForAll(
            [x, xs, u, us],
            smt.Eq(zip(smt.Unit(x) + xs, smt.Unit(u) + us), both),
        )
    )
    def zip_cons(l):
        x, xs, u, us = l.fixes()
        x, u = smt.Unit(x), smt.Unit(u)
        l.auto(by=[zip_append(T, U)(x, xs, u, us), zip_decl(T, U).defn(x, u)])

    return zip_cons


@functools.cache
def map_fst_zip(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> map_fst_zip(smt.IntSort(), smt.BoolSort())
    |= ForAll([xs, us],
           Implies(Length(xs) <= Length(us),
                   seq.map(Lambda(pair, _0(pair)),
                           seq.zip(xs, us)) ==
                   xs))
    """
    xs, _, us, _ = _zip_vars(T, U)
    pair = smt.Const("pair", kd.TupleSort(T, U))
    fst = smt.Lambda(pair, pair._0)
    same = smt.Eq(map(fst, zip(xs, us)), xs)

    @kd.Theorem(smt.ForAll([xs, us], smt.Length(xs) <= smt.Length(us), same))
    def map_fst_zip(l):
        xs, us = l.fixes()
        l.intro()
        l.apply(ext_nth(T)(map(fst, zip(xs, us)), xs))
        l.split()
        l.auto(by=[length_zip(T, U)(xs, us)])
        i = l.fix()
        l.auto(by=[length_zip(T, U)(xs, us), nth_zip(T, U)(xs, us, i)])

    return map_fst_zip


@functools.cache
def map_snd_zip(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """
    >>> map_snd_zip(smt.IntSort(), smt.BoolSort())
    |= ForAll([xs, us],
           Implies(Length(us) <= Length(xs),
                   seq.map(Lambda(pair, _1(pair)),
                           seq.zip(xs, us)) ==
                   us))
    """
    xs, _, us, _ = _zip_vars(T, U)
    pair = smt.Const("pair", kd.TupleSort(T, U))
    snd = smt.Lambda(pair, pair._1)
    same = smt.Eq(map(snd, zip(xs, us)), us)

    @kd.Theorem(smt.ForAll([xs, us], smt.Length(us) <= smt.Length(xs), same))
    def map_snd_zip(l):
        xs, us = l.fixes()
        l.intro()
        l.apply(ext_nth(U)(map(snd, zip(xs, us)), us))
        l.split()
        l.auto(by=[length_zip(T, U)(xs, us)])
        i = l.fix()
        l.auto(by=[length_zip(T, U)(xs, us), nth_zip(T, U)(xs, us, i)])

    return map_snd_zip
