# Proofs about Python loops

[`kdrag.contrib.reflect2`](../../src/kdrag/contrib/reflect2.py) turns a loop into a tail-recursive function.
[loop_rule.py](loop_rule.py) proves things about it by induction. The annotations stay outside of the code
and take the loop variables they need by name:

```python
@reflect
def fact_iter(n: int) -> int:
    acc = 1
    while n > 0:
        acc = acc * n
        n = n - 1
    return acc


fact_loop = loop_rule(
    fact_iter,
    post=lambda n, acc, result: result.acc == acc * fact(n),
    decreases=lambda n: n,
    by=lambda n: [fact.defn(n)],
)
```

`post` relates any state to what the rest of the loop returns from there. So `inv` is only for what that
needs, like `r >= 0`, and can often be left out.

- [arithmetic.py](arithmetic.py): division, factorial, Fibonacci, square root, multiplication and powers
  by halving, a nested loop, gcd with `-` and with `%`, and Collatz, which is only correct if it ends.
- [lists.py](lists.py): sum, reverse, maximum, linear and binary search, insertion sort.

z3 needs the most help with facts about every element of a list. The proofs about sorted lists say which
two elements to compare.
