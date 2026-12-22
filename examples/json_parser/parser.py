"""A JSON parser (RFC 8259) in Python, reflected into Knuckledragger and compiled to WebAssembly.

Tokens are the regexes below, scanned by `lexer.Scanner` with a proof that each scan is the
longest match. The rest is LL(1): the first character of a value decides its production, as in
Lasser, Casinghino, Fisher and Roux's verified LL(1) parsers (Vermillion).

    >>> prove_loads('[1, {"a": null}]')
    |= parse("[1, {"a": null}]") == Ok(JArr(...), 16)

`parse_progress` proves that a successful parse ends past its start, so the recursion moves
forward and the definitions terminate on every string (`kd.define` does not check this).
"""

import json
import re
import types

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import native_decide
from kdrag.reflect import namedtuple_of_constructor, reflect
from kdrag.smt import And, CharToInt, ForAll, Implies, InRe, Length, Or, SubSeq, Unit

from lexer import Scanner, nullable

# Tokens.


def one_of(chars: str) -> smt.ReRef:
    """Any one of `chars`."""
    return smt.Union(*map(smt.Re, chars))


digit = smt.Range("0", "9")
digits = smt.Plus(digit)
hexdigit = smt.Union(digit, smt.Range("a", "f"), smt.Range("A", "F"))

ws_regex = smt.Star(one_of(" \t\n\r"))

number_regex = smt.Concat(
    smt.Option(smt.Re("-")),
    smt.Union(smt.Re("0"), smt.Concat(smt.Range("1", "9"), smt.Star(digit))),
    smt.Option(smt.Concat(smt.Re("."), digits)),
    smt.Option(smt.Concat(one_of("eE"), smt.Option(one_of("+-")), digits)),
)

unescaped = smt.Union(  # all but the control characters, " and \
    smt.Range(" ", "!"), smt.Range("#", "["), smt.Range("]", chr(0x2FFFF))
)
escape = smt.Concat(
    smt.Re("\\"),
    smt.Union(
        one_of('"\\/bfnrt'),
        smt.Concat(smt.Re("u"), hexdigit, hexdigit, hexdigit, hexdigit),
    ),
)
string_regex = smt.Concat(
    smt.Re('"'), smt.Star(smt.Union(unescaped, escape)), smt.Re('"')
)

ws_scanner = Scanner("ws", ws_regex)
number_scanner = Scanner("number", number_regex)
string_scanner = Scanner("string", string_regex)
ws, number, string = ws_scanner.scan, number_scanner.scan, string_scanner.scan


# Values. A number keeps its text, since JSON leaves its precision open.

Json, Member = smt.Datatype("Json"), smt.Datatype("Member")
Json.declare("JNull")
Json.declare("JBool", ("bool", smt.BoolSort()))
Json.declare("JNum", ("text", smt.StringSort()))
Json.declare("JStr", ("str", smt.StringSort()))
Json.declare("JArr", ("elems", smt.SeqSort(smt.DatatypeSort("Json"))))
Json.declare("JObj", ("members", smt.SeqSort(smt.DatatypeSort("Member"))))
Member.declare("Member", ("key", smt.StringSort()), ("value", Json))
Json, Member = smt.CreateDatatypes(Json, Member)
JNull, JBool, JNum = Json.JNull, Json.JBool, Json.JNum
JStr, JArr, JObj = Json.JStr, Json.JArr, Json.JObj
Elems, Members = smt.SeqSort(Json), smt.SeqSort(Member)
no_text, no_elems, no_members = smt.StringVal(""), smt.Empty(Elems), smt.Empty(Members)

Result = kd.Inductive("Result")
Result.declare("Fail")
Result.declare("Ok", ("value", Json), ("end", smt.IntSort()))
Result = Result.create()
Fail, Ok = Result.Fail, Result.Ok


# Characters.


@reflect
def hex_value(c: smt.CharSort()) -> int:
    if c <= "9":
        return CharToInt(c) - 48
    elif c <= "F":
        return CharToInt(c) - 55
    else:
        return CharToInt(c) - 87


@reflect
def hex4(s: str, i: int) -> int:
    """The value of the four hex digits at `i`."""
    return (
        4096 * hex_value(s[i])
        + 256 * hex_value(s[i + 1])
        + 16 * hex_value(s[i + 2])
        + hex_value(s[i + 3])
    )


n = smt.Int("n")
from_code = kd.define("from_code", n, Unit(smt.CharFromBv(smt.Int2BV(n, 18))))


@reflect
def unescape_char(c: smt.CharSort()) -> str:
    if c == "b":
        return "\b"
    elif c == "f":
        return "\f"
    elif c == "n":
        return "\n"
    elif c == "r":
        return "\r"
    elif c == "t":
        return "\t"
    else:
        return Unit(c)


@reflect
def unescape(s: str, i: int, end: int, acc: str) -> str:
    """The text that the inside of a string token, `s[i:end]`, stands for, after `acc`."""
    if i >= end:
        return acc
    elif s[i] != "\\":
        return unescape(s, i + 1, end, acc + Unit(s[i]))
    elif s[i + 1] != "u":
        return unescape(s, i + 2, end, acc + unescape_char(s[i + 1]))
    else:
        hi = hex4(s, i + 2)
        # A surrogate pair is one character. z3's largest Char is 0x2FFFF, so pairs for
        # larger ones (from D880 on) stay two characters.
        if (
            0xD800 <= hi < 0xD880
            and i + 12 <= end
            and s[i + 6] == "\\"
            and s[i + 7] == "u"
            and 0xDC00 <= hex4(s, i + 8) <= 0xDFFF
        ):
            code = 0x10000 + 1024 * (hi - 0xD800) + (hex4(s, i + 8) - 0xDC00)
            return unescape(s, i + 12, end, acc + from_code(code))
        else:
            return unescape(s, i + 6, end, acc + from_code(hi))


# Values, by their first character. The three parsers are mutually recursive.

parse_elems = smt.Function(
    "parse_elems", smt.StringSort(), smt.IntSort(), Elems, Result
)
parse_members = smt.Function(
    "parse_members", smt.StringSort(), smt.IntSort(), Members, Result
)


@reflect
def parse_value(s: str, i: int) -> Result:
    """Parse the value that starts at `i`."""
    if i >= Length(s):
        return Fail
    elif s[i] == "[":
        j = ws(s, i + 1)
        if j < Length(s) and s[j] == "]":
            return Ok(JArr(no_elems), j + 1)
        else:
            return parse_elems(s, j, no_elems)
    elif s[i] == "{":
        j = ws(s, i + 1)
        if j < Length(s) and s[j] == "}":
            return Ok(JObj(no_members), j + 1)
        else:
            return parse_members(s, j, no_members)
    elif s[i] == '"':
        j = string(s, i)
        if j < 0:
            return Fail
        else:
            return Ok(JStr(unescape(s, i + 1, j - 1, no_text)), j)
    elif SubSeq(s, i, 4) == "null":
        return Ok(JNull, i + 4)
    elif SubSeq(s, i, 4) == "true":
        return Ok(JBool(True), i + 4)
    elif SubSeq(s, i, 5) == "false":
        return Ok(JBool(False), i + 5)
    else:
        j = number(s, i)
        if j < 0:
            return Fail
        else:
            return Ok(JNum(SubSeq(s, i, j - i)), j)


@reflect
def parse_elems(s: str, i: int, acc: Elems) -> Result:  # noqa: F811
    """Parse array elements from `i` to the closing bracket; `acc` holds the ones before."""
    match parse_value(s, i):
        case Ok(value, end):
            j = ws(s, end)
            if j >= Length(s):
                return Fail
            elif s[j] == ",":
                return parse_elems(s, ws(s, j + 1), acc + [value])
            elif s[j] == "]":
                return Ok(JArr(acc + [value]), j + 1)
            else:
                return Fail
        case _:
            return Fail


@reflect
def parse_members(s: str, i: int, acc: Members) -> Result:  # noqa: F811
    """Parse object members from `i` to the closing brace; `acc` holds the ones before."""
    end = string(s, i)
    colon = ws(s, end)
    if end < 0 or colon >= Length(s) or s[colon] != ":":
        return Fail
    else:
        key = unescape(s, i + 1, end - 1, no_text)
        match parse_value(s, ws(s, colon + 1)):
            case Ok(value, after):
                j = ws(s, after)
                if j >= Length(s):
                    return Fail
                elif s[j] == ",":
                    return parse_members(
                        s, ws(s, j + 1), acc + [Member.Member(key, value)]
                    )
                elif s[j] == "}":
                    return Ok(JObj(acc + [Member.Member(key, value)]), j + 1)
                else:
                    return Fail
            case _:
                return Fail


@reflect
def parse(s: str) -> Result:
    """Parse a whole document: one value, with whitespace around it."""
    match parse_value(s, ws(s, 0)):
        case Ok(value, end):
            if ws(s, end) == Length(s):
                return Ok(value, Length(s))
            else:
                return Fail
        case _:
            return Fail


# A successful parse ends past its start and inside the string, so the recursive calls above
# are always on a shorter rest of the string.

s, i = smt.String("s"), smt.Int("i")
elems, members = smt.Const("elems", Elems), smt.Const("members", Members)
in_range = And(0 <= i, i <= Length(s))


def token_end(scanner: Scanner, end) -> kd.Proof:
    """Where a token can end, from the longest-match theorem and whether "" is one."""
    empty = kd.prove(InRe(no_text, scanner.regex) == nullable(scanner.regex))
    return ForAll([s, i], in_range, end(scanner.scan(s, i))).fun(
        lambda s, i, goal: goal.by(scanner.correct(s, i, i), empty)
    )


def advances(end) -> smt.BoolRef:
    """A nonempty token was found, or none."""
    return Or(end == -1, And(i < end, end <= Length(s)))


ws_end = token_end(ws_scanner, lambda end: And(i <= end, end <= Length(s)))
number_end = token_end(number_scanner, advances)
string_end = token_end(string_scanner, advances)


def progress(result: smt.DatatypeRef, s, i) -> smt.BoolRef:
    """If `result`, a parse from `i`, succeeded, it ends past `i` and inside `s`."""
    return Implies(result.is_Ok, And(i < result.end, result.end <= Length(s)))


def all_progress(s, i) -> smt.BoolRef:
    """`progress` for the three parsers."""
    return And(
        progress(parse_value(s, i), s, i),
        ForAll(elems, progress(parse_elems(s, i, elems), s, i)),
        ForAll(members, progress(parse_members(s, i, members), s, i)),
    )


@kd.Theorem(
    ForAll(n, n >= 0, ForAll([s, i], in_range, Length(s) - i == n, all_progress(s, i)))
)
def parse_progress(l):
    # Strong induction on the length of the rest of the string.
    _n = l.fix()
    l.intro()
    l.induct(_n, using=kd.int.induct_nat_strong)
    _n = l.fix()
    l.intros()
    hyp = l.ctx[-1]
    _s, _i = l.fixes()
    l.intros()

    def later(k):
        """The induction hypothesis at a later position `k`."""
        return Implies(And(_i < k, k <= Length(_s)), all_progress(_s, k))

    def ends(k):
        """The tokens that may start at `k`."""
        return [ws_end(_s, k), string_end(_s, k), number_end(_s, k)]

    # A value: a token, or a bracket and then elements or members.
    after = ws(_s, _i + 1)
    l.have(later(after))
    l.specialize(hyp, Length(_s) - after, keep=True)
    l.auto()
    value = parse_value(_s, _i)
    l.have(
        progress(value, _s, _i), by=[parse_value.defn(_s, _i), *ends(_i), *ends(_i + 1)]
    )
    l.split()
    l.auto()
    # Elements: a value, a comma, and the other elements.
    _elems = l.fix()
    comma = ws(_s, value.end)
    after = ws(_s, comma + 1)
    l.have(later(after))
    l.specialize(hyp, Length(_s) - after, keep=True)
    l.auto()
    l.auto(
        by=[
            parse_elems.defn(_s, _i, _elems),
            ws_end(_s, value.end),
            ws_end(_s, comma + 1),
        ]
    )
    # Members: a string, a colon, a value, a comma, and the other members.
    _members = l.fix()
    key = string(_s, _i)
    colon = ws(_s, key)
    start = ws(_s, colon + 1)
    l.have(later(start))
    l.specialize(hyp, Length(_s) - start, keep=True)
    l.auto()
    value = parse_value(_s, start)
    comma = ws(_s, value.end)
    after = ws(_s, comma + 1)
    l.have(later(after))
    l.specialize(hyp, Length(_s) - after, keep=True)
    l.auto()
    l.auto(
        by=[parse_members.defn(_s, _i, _members), string_end(_s, _i)]
        + [ws_end(_s, k) for k in (key, colon + 1, value.end, comma + 1)]
    )


# The same functions as plain Python: `__wrapped__` run with Python's own versions of the names
# they use, and namedtuples for constructors.


def python_scanner(pattern: str):
    """`Scanner.scan` by Python's `re`."""
    compiled = re.compile(pattern)

    def scan(s: str, i: int) -> int:
        found = compiled.match(s, i) if i >= 0 else None
        return found.end() if found else -1

    return scan


def constructors(sort: smt.DatatypeSortRef) -> dict[str, object]:
    """A namedtuple class per constructor, or its instance if there are no fields."""
    result = {}
    for k in range(sort.num_constructors()):
        cls = namedtuple_of_constructor(sort, k)
        result[cls.__name__] = cls if cls._fields else cls()
    return result


python: dict[str, object] = {
    **constructors(Json),
    **constructors(Result),
    "Member": types.SimpleNamespace(**constructors(Member)),
    "Length": len,
    "SubSeq": lambda s, i, n: s[i : i + n],
    "Unit": str,
    "CharToInt": ord,
    "from_code": chr,
    "no_text": "",
    "no_elems": [],
    "no_members": [],
    "ws": python_scanner(r"[ \t\n\r]*"),
    "number": python_scanner(r"-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?"),
    "string": python_scanner(r'"([^\x00-\x1f"\\]|\\["\\/bfnrt]|\\u[0-9a-fA-F]{4})*"'),
}
for f in [
    hex_value, hex4, unescape_char, unescape,
    parse_value, parse_elems, parse_members, parse,
]:  # fmt: skip
    python[f.name()] = types.FunctionType(f.__wrapped__.__code__, python)


# Checking a parse of a concrete string.


def json_loads(text: str) -> tuple:
    """The `Result` of parsing `text` with Python's `json`, as namedtuples."""

    def value(x):
        match x:
            case None:
                return python["JNull"]
            case bool():
                return python["JBool"](x)
            case str():
                return python["JStr"](x)
            case list():
                return python["JArr"]([value(y) for y in x])
            case _:  # built by a hook below
                return x

    def members(pairs):
        return python["JObj"]([python["Member"].Member(k, value(v)) for k, v in pairs])

    def reject(constant):
        raise ValueError(f"{constant} is not JSON")

    number = python["JNum"]
    hooks = dict(parse_int=number, parse_float=number, object_pairs_hook=members)
    try:
        return python["Ok"](
            value(json.loads(text, parse_constant=reject, **hooks)), len(text)
        )
    except ValueError:
        return python["Fail"]


def term(sort: smt.SortRef, value) -> smt.ExprRef:
    """The term of `sort` for a Python value made of namedtuples, lists and scalars."""
    if sort == smt.StringSort():
        if any(ord(c) > 0x2FFFF for c in value):
            raise ValueError("z3 has no characters above 0x2FFFF")
        # StringVal reads \u0041 in its argument as an escape, so escape the backslashes.
        return smt.StringVal(value.replace("\\", "\\u{5c}"))
    if isinstance(sort, smt.SeqSortRef):
        units = [smt.Unit(term(sort.basis(), x)) for x in value]
        return smt.Concat(*units) if len(units) > 1 else (units or [smt.Empty(sort)])[0]
    if isinstance(sort, smt.DatatypeSortRef):
        for k in range(sort.num_constructors()):
            con = sort.constructor(k)
            if con.name() == type(value).__name__:
                return con(*(term(con.domain(m), x) for m, x in enumerate(value)))
    return {bool: smt.BoolVal, int: smt.IntVal}[type(value)](value)


def prove_loads(text: str) -> kd.Proof:
    """What `parse` makes of `text`: Python's `json` says what to expect, wasm checks it."""
    return native_decide(
        parse(term(smt.StringSort(), text)) == term(Result, json_loads(text))
    )
