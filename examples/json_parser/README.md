# A JSON parser: Python, reflected, run in WebAssembly

- [lexer.py](lexer.py): from a z3 regex to a recursive scanner, with a proof that it finds the
  longest match.
- [parser.py](parser.py): the parser, ordinary recursive Python under `@reflect`.

```python
number = Scanner("number", number_regex)  # number_regex is a z3 regular expression
number.correct     # number.scan(s, i) is the end of the longest match at i, or -1
parse.defn         # the parser as a Knuckledragger definition
prove_loads('[1, {"a": null}]')
# |= parse("[1, {"a": null}]") == Ok(JArr([JNum("1"), JObj([Member("a", JNull)])]), 16)
```

(The result is abbreviated.) `prove_loads` asks Python's `json` what the answer should be and
proves it with `native_decide`: the parser runs in wasm, and `json` is not trusted.

## What is proved

| theorem | says |
|---|---|
| `Scanner.correct` | `scan(s, i)` returns -1 or the end of a match, and no match is longer |
| `parse_progress` | a successful parse ends past its start and inside the string |

`correct` is about z3's own `InRe`. The regex is differentiated in Python to get an automaton,
one recursive definition per state; z3 checks each arrow, and the rest is one induction for all
the states. So the Python that computes derivatives is not trusted.

There is no theorem yet that `parse` agrees with a grammar for JSON. What stands in for it is
testing: `tests/test_json_parser.py` compares the parser, as Python and as wasm, with Python's
`json` on valid, invalid and randomly edited documents.

## Limits

- z3 characters stop at U+2FFFF. A `\u` surrogate pair for a larger one stays two characters,
  where Python's `json` gives one.
- Strings and arrays are built by appending, which copies: time is quadratic in the length of
  one string or array. Nesting around ten thousand deep overflows the wasm stack, which traps.
- The document is compiled into the wasm module, about 50 ms each time. Strings cannot be passed
  to a `WasmFunction` yet.

## Sources

- Egolf, Lasser and Fisher, *Verbatim: A Verified Lexer Generator* (2021): longest match by
  Brzozowski derivatives.
- Lasser, Casinghino, Fisher and Roux, *A Verified LL(1) Parser Generator* (ITP 2019), which
  also uses JSON as an example.
- The derivative-based matcher that ends the IndProp chapter of *Software Foundations*.
