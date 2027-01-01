"""Small functional programs: what the generated Rust looks like, and whether it copies."""

from dataclasses import dataclass, replace
from collections.abc import Callable
from typing import Annotated

from kdrag import smt
from kdrag.contrib.reflect2 import reflect, store

type U16 = Annotated[int, smt.BitVecSort(16)]

type Bytes = Callable[[U16], U16]


@dataclass(frozen=True)
class Nil:
    pass


@dataclass(frozen=True)
class Cons:
    head: int
    tail: "Lst"


type Lst = Nil | Cons


@reflect
def upto(n: int) -> Lst:
    out: Lst = Nil()
    for i in range(n):
        out = Cons((i * 7919) % 10007, out)
    return out


@reflect
def insert_sorted(xs: Lst, x: int) -> Lst:
    match xs:
        case Nil():
            return Cons(x, Nil())
        case Cons(y, ys):
            if x <= y:
                return Cons(x, xs)
            return Cons(y, insert_sorted(ys, x))


@reflect
def isort(xs: Lst) -> Lst:
    match xs:
        case Nil():
            return Nil()
        case Cons(y, ys):
            return insert_sorted(isort(ys), y)


@reflect
def total(xs: Lst, acc: int) -> int:
    match xs:
        case Nil():
            return acc
        case Cons(y, ys):
            return total(ys, acc + y)


@reflect
def list_bench(n: int) -> int:
    xs = isort(upto(n))
    return total(xs, 0) + total(xs, 1)


# Red-black trees


@dataclass(frozen=True)
class Leaf:
    pass


@dataclass(frozen=True)
class Tree:
    red: bool
    left: "RB"
    key: int
    right: "RB"


type RB = Leaf | Tree


@reflect
def balance(red: bool, l: RB, k: int, r: RB) -> RB:
    if red:
        return Tree(True, l, k, r)
    match l:
        case Tree(True, Tree(True, a, x, b), y, c):
            return Tree(True, Tree(False, a, x, b), y, Tree(False, c, k, r))
        case Tree(True, a, x, Tree(True, b, y, c)):
            return Tree(True, Tree(False, a, x, b), y, Tree(False, c, k, r))
    match r:
        case Tree(True, Tree(True, b, y, c), z, d):
            return Tree(True, Tree(False, l, k, b), y, Tree(False, c, z, d))
        case Tree(True, b, y, Tree(True, c, z, d)):
            return Tree(True, Tree(False, l, k, b), y, Tree(False, c, z, d))
    return Tree(False, l, k, r)


@reflect
def ins(t: RB, x: int) -> RB:
    match t:
        case Leaf():
            return Tree(True, Leaf(), x, Leaf())
        case Tree(red, l, k, r):
            if x < k:
                return balance(red, ins(l, x), k, r)
            if k < x:
                return balance(red, l, k, ins(r, x))
            return t


@reflect
def insert(x: int, t: RB) -> RB:
    match ins(t, x):
        case Tree(_, l, k, r):
            return Tree(False, l, k, r)
        case Leaf():
            return Leaf()


@reflect
def size(t: RB) -> int:
    match t:
        case Leaf():
            return 0
        case Tree(_, l, _, r):
            return size(l) + 1 + size(r)


@reflect
def tree_bench(n: int) -> int:
    t: RB = Leaf()
    for i in range(n):
        t = insert((i * 7919) % 1000003, t)
    return size(t)


# Sequences


@reflect
def seq_bench(n: int) -> int:
    xs: list[int] = []
    for i in range(n):
        xs = xs + [i * i % 1000]
    total = 0
    for x in xs:
        if x % 2 == 0:
            total = total + x + 1
    return total + xs[n // 2]


# An array written in a loop: bubble sort of `mem[0:n]`


@dataclass(frozen=True)
class Sort:
    mem: Bytes
    i: U16
    j: U16


@reflect
def sort_step(s: Sort) -> Sort:
    if s.j >= s.i:
        return replace(s, i=s.i - 1, j=0)
    a, b = s.mem(s.j), s.mem(s.j + 1)
    if a <= b:
        return replace(s, j=s.j + 1)
    return replace(s, mem=store(store(s.mem, s.j, b), s.j + 1, a), j=s.j + 1)


@reflect
def bubble_bench(n: int) -> U16:
    s = Sort(lambda i: 0, 0, 0)
    for i in range(1000):
        s = replace(s, mem=store(s.mem, s.i, (s.i * 7919) & 0x3FF), i=s.i + 1)
    s = replace(s, i=999)
    for i in range(n):
        if s.i > 0:
            s = sort_step(s)
    return s.mem(0) + 3 * s.mem(500) + 7 * s.mem(999)


BENCHES = {
    "list_bench": (list_bench, 1000),
    "tree_bench": (tree_bench, 100_000),
    "seq_bench": (seq_bench, 20_000),
    "bubble_bench": (bubble_bench, 500_000),
}

if __name__ == "__main__":
    from kdrag.contrib.rust import emit

    print(emit(*(f for f, _ in BENCHES.values()), runtime=False))
