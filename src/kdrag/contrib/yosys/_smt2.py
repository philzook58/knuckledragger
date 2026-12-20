"""Isolate declarations in the SMT-LIB emitted by Yosys."""

import re

type SExpr = str | list[SExpr]
_TOKEN = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s();|"]+')


def _commands(text: str) -> list[SExpr]:
    stack: list[list[SExpr]] = [[]]
    for match in _TOKEN.finditer(text):
        token = match[0]
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ValueError("unbalanced Yosys SMT-LIB parentheses")
            expr = stack.pop()
            stack[-1].append(expr)
        elif not token.startswith(";"):
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError("unbalanced Yosys SMT-LIB parentheses")
    return stack[0]


def _print(expr: SExpr) -> str:
    if isinstance(expr, str):
        return expr
    return "(" + " ".join(map(_print, expr)) + ")"


def _name(symbol: SExpr) -> str:
    assert isinstance(symbol, str)
    return symbol.removeprefix("|").removesuffix("|")


def namespace(text: str, prefix: str) -> str:
    """Rename persistent sorts and symbols, keeping local SMT binders scoped."""
    commands = _commands(text)
    sorts: set[str] = set()
    terms: set[tuple[str, int]] = set()

    def declare_datatype(constructors: SExpr) -> None:
        assert isinstance(constructors, list)
        for constructor in constructors:
            assert isinstance(constructor, list)
            terms.add((_name(constructor[0]), len(constructor) - 1))
            for selector in constructor[1:]:
                assert isinstance(selector, list)
                terms.add((_name(selector[0]), 1))

    for command in commands:
        match command:
            case ["declare-sort", name, _]:
                sorts.add(_name(name))
            case ["declare-const", name, _]:
                terms.add((_name(name), 0))
            case ["declare-fun", name, list(args), _]:
                terms.add((_name(name), len(args)))
            case ["declare-datatype", name, constructors]:
                sorts.add(_name(name))
                declare_datatype(constructors)
            case ["declare-datatypes", list(declarations), list(datatypes)]:
                for decl in declarations:
                    assert isinstance(decl, list)
                    sorts.add(_name(decl[0]))
                for constructors in datatypes:
                    declare_datatype(constructors)

    def fresh(symbol: SExpr) -> str:
        return f"|{prefix}.{_name(symbol)}|"

    def sort(expr: SExpr, local: set[str]) -> SExpr:
        if isinstance(expr, list):
            return [sort(part, local) for part in expr]
        name = _name(expr)
        return fresh(expr) if name in sorts and name not in local else expr

    def symbol(expr: SExpr, arity: int, local: set[str]) -> SExpr:
        if isinstance(expr, list) and len(expr) == 3 and expr[0] == "as":
            _, name, typ = expr
            return ["as", symbol(name, arity, local), sort(typ, set())]
        if isinstance(expr, str):
            name = _name(expr)
            if (name, arity) in terms and (arity != 0 or name not in local):
                return fresh(expr)
        return expr

    def bindings(params: list[SExpr], local: set[str]) -> tuple[list[SExpr], set[str]]:
        scoped = set(local)
        result: list[SExpr] = []
        for binding in params:
            assert isinstance(binding, list)
            name, typ = binding
            result.append([name, sort(typ, set())])
            scoped.add(_name(name))
        return result, scoped

    def term(expr: SExpr, local: set[str]) -> SExpr:
        match expr:
            case ["forall" | "exists" | "lambda" as op, list(params), body]:
                params, scoped = bindings(params, local)
                return [op, params, term(body, scoped)]
            case ["let", list(params), body]:
                scoped = set(local)
                result: list[SExpr] = []
                for binding in params:
                    assert isinstance(binding, list)
                    name, value = binding
                    result.append([name, term(value, local)])
                    scoped.add(_name(name))
                return ["let", result, term(body, scoped)]
            case ["as", _, _]:
                return symbol(expr, 0, local)
            case ["_", "is" | "map" as op, name]:
                if any(symbol_name == _name(name) for symbol_name, _ in terms):
                    return ["_", op, fresh(name)]
                return expr
            case ["_", *_]:
                return expr
            case ["!", body, *attributes]:
                parts: list[SExpr] = ["!", term(body, local)]
                for i, attr in enumerate(attributes):
                    if i and attributes[i - 1] == ":pattern" and isinstance(attr, list):
                        attr = [term(pattern, local) for pattern in attr]
                    parts.append(attr)
                return parts
            case [list(head), *args]:
                return [
                    symbol(head, len(args), local)
                    if head and head[0] == "as"
                    else term(head, local),
                    *(term(arg, local) for arg in args),
                ]
            case ["match", *_]:
                raise ValueError("SMT-LIB match is outside the Yosys import fragment")
            case [head, *args]:
                return [
                    symbol(head, len(args), local),
                    *(term(arg, local) for arg in args),
                ]
            case _:
                return symbol(expr, 0, local)

    def datatype(constructors: SExpr) -> SExpr:
        assert isinstance(constructors, list)
        result: list[SExpr] = []
        for constructor in constructors:
            assert isinstance(constructor, list)
            name, *selectors = constructor
            fields: list[SExpr] = [fresh(name)]
            for selector in selectors:
                assert isinstance(selector, list)
                field, typ = selector
                fields.append([fresh(field), sort(typ, set())])
            result.append(fields)
        return result

    def rewrite(command: SExpr) -> SExpr:
        match command:
            case ["declare-sort", name, arity]:
                return ["declare-sort", fresh(name), arity]
            case ["declare-const", name, typ]:
                return ["declare-const", fresh(name), sort(typ, set())]
            case ["declare-fun", name, list(args), typ]:
                return [
                    "declare-fun",
                    fresh(name),
                    [sort(arg, set()) for arg in args],
                    sort(typ, set()),
                ]
            case ["declare-datatype", name, constructors]:
                return ["declare-datatype", fresh(name), datatype(constructors)]
            case ["declare-datatypes", list(declarations), list(datatypes)]:
                renamed: list[SExpr] = []
                for decl in declarations:
                    assert isinstance(decl, list)
                    name, arity = decl
                    renamed.append([fresh(name), arity])
                return [
                    "declare-datatypes",
                    renamed,
                    [datatype(ctors) for ctors in datatypes],
                ]
            case ["define-sort", name, list(params), body]:
                return [
                    "define-sort",
                    name,
                    params,
                    sort(body, set(map(_name, params))),
                ]
            case ["define-fun", name, list(params), typ, body]:
                params, local = bindings(params, set())
                return ["define-fun", name, params, sort(typ, set()), term(body, local)]
            case ["assert", body]:
                return ["assert", term(body, set())]
            case ["set-logic" | "set-info" | "set-option", *_]:
                return command
            case _:
                raise ValueError(
                    f"unexpected command in Yosys SMT-LIB: {_print(command)}"
                )

    return "\n".join(_print(rewrite(command)) for command in commands)
