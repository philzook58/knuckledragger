"""examples/json_parser: the reflected parser, as Python and as wasm, against Python's json."""

import json
import random
import sys
from pathlib import Path

import pytest

import kdrag.smt as smt
from kdrag.contrib.wasm import native_decide


@pytest.fixture(scope="module")
def parser():
    sys.path.insert(0, str(Path(__file__).parent.parent / "examples" / "json_parser"))
    try:
        import parser
    finally:
        sys.path.pop(0)
    return parser


VALID = [
    "null",
    " false ",
    "-0",
    "-12.0E-3",
    "[ ]",
    "{ }",
    "[1,2 , 3]",
    '{"a":1,"a":[{}]}',
    ' [\n[[]],"é\U0001f600\x7f"]\t',
    r'"A\n\"\\\/\b\f\r\tኯ"',
    # Surrogates: a pair, a lone one, one before another escape, the last pair z3 can hold.
    r'["😀", "\ud800", "\ud800A", "𯿿"]',
]
INVALID = (
    ["", "  ", "nul", "truee", "01", "-", "1.", ".5", "1e", "+1", "NaN", "-Infinity"]
    + ["[", "[1", "[1,]", "[,1]", "[,", "{,", "[1 2]", "[1]]", "1 2", "[1\x0b]", "﻿1", "1٣"]
    + ["{", '{"a"}', '{"a":}', '{"a":1,}', "{a:1}", '{"a":1 "b":2}']
    + ['"', '"\\', '"\\x"', '"\\u12"', '"\\u004"', '"\\u{41}"', '"\n"', "'a'"]
)


def mutants(count: int) -> list[str]:
    """Documents a few edits away from the valid ones."""
    rng = random.Random(0)
    alphabet = '[]{}:,"\\ \t\n0123456789.-+eEutrfalsn/xé\x01'
    result = []
    for _ in range(count):
        doc = list(rng.choice(VALID))
        for _ in range(rng.randrange(1, 4)):
            k = rng.randrange(len(doc) + 1)
            # Replace, insert or delete.
            doc[k : k + rng.randrange(2)] = rng.choice(["", rng.choice(alphabet)])
        result.append("".join(doc))
    return result


def test_parser_agrees_with_json(parser):
    documents = VALID + INVALID + mutants(400)
    expected = [parser.json_loads(text) for text in documents]
    fail = parser.python["Fail"]
    assert [r != fail for r in expected[: len(VALID + INVALID)]] == (
        [True] * len(VALID) + [False] * len(INVALID)
    )
    goals = []
    for text, result in zip(documents, expected):
        assert parser.python["parse"](text) == result, text
        document = parser.term(smt.StringSort(), text)
        goals.append(parser.parse(document) == parser.term(parser.Result, result))
    # One module for a hundred documents: most of the time goes to compiling.
    for k in range(0, len(goals), 100):
        native_decide(smt.And(goals[k : k + 100]))


def test_prove_loads(parser):
    proof = parser.prove_loads('{"a": [1, 2.50]}')
    assert json.dumps("2.50") in str(proof.thm)  # numbers keep their text
    with pytest.raises(ValueError):
        native_decide(parser.parse(smt.StringVal("[1]")) == parser.Fail)
