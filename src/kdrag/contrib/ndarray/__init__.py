"""NumPy programs as z3 terms, with static rank and symbolic dimensions.

- ``tensor``: a ``Tensor`` is a tuple of dimension terms and one data term of
  sort ``Array(Int, ..., Int, T)``, zero outside its box. Operations are Python
  functions building lambdas, so a program fuses into one term per output.
- ``frontend``: ``NumPy()``, used like the ``numpy`` module: broadcasting,
  indexing, dtypes and ``matmul`` are elaborated into ``tensor`` operations.
- ``laws``: theorems about such programs, per rank (``a.T.T == a``,
  ``(a @ b).T == b.T @ a.T``, ...), and lemmas about the sum, argmax and
  count folds.
- ``evaluate``: compute an array by compiling its term to wasm.
- ``examples`` and ``check``: programs from the NumPy quickstart and
  broadcasting guide, run on NumPy and on this model and compared.
- ``pytorch``: ``torch.export`` graphs translated op by op into ``tensor``
  (needs ``torch``; not collected by pytest).
"""
