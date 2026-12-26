The [CBMC examples](cbmc/README.md) prove properties of reflected C programs.

The [Verilog counter](verilog/counter.py) proves that the count is `tick % 10`
at every tick using EBMC and both Yosys models. With `kdrag-cbmc` and the
Knuckledragger `yosys` extra installed, run `python -m examples.verilog.counter`.

The [reflect2 examples](reflect2/README.md) write the TD4 and Hack CPUs as Python functions.

[union_find.py](union_find.py), proved correct, and [egraph.py](egraph.py) run in
WebAssembly with their arrays and dicts written in place, by `mutable=`.

Continuity and limit lemmas live in
[real/cont.py](../src/kdrag/real/cont.py).
Run `uv run pytest tests/test_real_cont.py::test_analysis_proofs -s` for solver timings.
The test excludes base-theory imports and fails if a solver check or proof takes
0.5 seconds or longer.

Other ideas:

- <http://www.concrete-semantics.org/>
- <https://functional-algorithms-verified.org/>
- <https://math-comp.github.io/mcb/>
- <http://adam.chlipala.net/cpdt/>
- <http://adam.chlipala.net/frap/>
- Paulson Blog Posts
  - <https://lawrencecpaulson.github.io/2025/01/06/Code_Generation.html>
  - <https://lawrencecpaulson.github.io/2024/12/20/Quickstart.html>
