"""Run Knuckledragger terms directly or print them as standalone Python source.

``Int`` and ``Bool`` use ``int`` and ``bool``. Arrays in function position
are callables, with SMT lambda and select written as Python lambda and call.
Return-position conditionals become ``if`` statements. Real terms, division,
modulo, powers, quantifiers, and extensional array operations are outside
this fragment.

>>> from kdrag import define, smt
>>> x = smt.Int("x")
>>> magnitude = define("magnitude", x, smt.If(x < 0, -x, x))
>>> source = emit_module(magnitude)
>>> print(source, end="")
def magnitude(x: int) -> int:
    if x < 0:
        return -x
    else:
        return x
>>> namespace = {}
>>> exec(source, namespace)
>>> cast(smt.IntSort(), namespace["magnitude"](-42))
42
>>> evaluate(magnitude(smt.IntVal(-42)))
42

>>> y = smt.Int("y")
>>> exec(emit_func("shift", [x], smt.Lambda([y], x + y)), namespace)
>>> namespace["shift"](10)(3)
13
"""

import ast
from collections.abc import Callable, Mapping, Sequence
from functools import reduce
from graphlib import CycleError, TopologicalSorter
import keyword
import operator
import re
import textwrap
from typing import Any

import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.cast import cast

__all__ = ["emit_func", "emit_module", "evaluate", "roundtrip"]


_SCALARS = {z3.Z3_INT_SORT: int, z3.Z3_BOOL_SORT: bool}
_RESERVED = {t.__name__ for t in _SCALARS.values()} | {
    "Callable",
    "__debug__",
    "__builtins__",
}
_ARITHMETIC = {
    z3.Z3_OP_ADD: (ast.Add, operator.add),
    z3.Z3_OP_SUB: (ast.Sub, operator.sub),
    z3.Z3_OP_MUL: (ast.Mult, operator.mul),
}
_COMPARISONS = {
    z3.Z3_OP_EQ: (ast.Eq, operator.eq),
    z3.Z3_OP_IFF: (ast.Eq, operator.eq),
    z3.Z3_OP_DISTINCT: (ast.NotEq, operator.ne),
    z3.Z3_OP_XOR: (ast.NotEq, operator.ne),
    z3.Z3_OP_LT: (ast.Lt, operator.lt),
    z3.Z3_OP_LE: (ast.LtE, operator.le),
    z3.Z3_OP_GT: (ast.Gt, operator.gt),
    z3.Z3_OP_GE: (ast.GtE, operator.ge),
}


def _comparison(kind: int, children: Sequence[smt.ExprRef]) -> bool:
    return (
        kind in _COMPARISONS
        and len(children) == 2
        and all(child.sort().kind() in _SCALARS for child in children)
    )


def _annotation(sort: smt.SortRef) -> str:
    scalar = _SCALARS.get(sort.kind())
    if scalar is not None:
        return scalar.__name__
    if isinstance(sort, smt.ArraySortRef):
        domains = ", ".join(_annotation(domain) for domain in smt.domains(sort))
        return f"Callable[[{domains}], {_annotation(sort.range())}]"
    raise NotImplementedError(f"Unsupported Python sort: {sort}")


def _check_params(args: Sequence[smt.ExprRef], body: smt.ExprRef) -> None:
    seen = set()
    for arg in args:
        if (
            arg.ctx_ref() != body.ctx_ref()
            or not smt.is_const(arg)
            or not smt.is_uninterp(arg)
            or arg in seen
        ):
            raise ValueError(
                f"Expected a distinct parameter constant in the body's context: {arg}"
            )
        seen.add(arg)


def _fresh_name(symbol: str, used: set[str]) -> str:
    stem = re.sub(r"\W", "_", symbol, flags=re.ASCII)
    if not stem or stem[0].isdigit():
        stem = "_" + stem
    if keyword.iskeyword(stem):
        stem += "_"
    name = stem
    index = 2
    while name in used:
        name = f"{stem}_{index}"
        index += 1
    used.add(name)
    return name


def _name(name: str) -> ast.Name:
    return ast.Name(name, ast.Load())


def _arguments(args: list[ast.arg]) -> ast.arguments:
    return ast.arguments(
        posonlyargs=[], args=args, kwonlyargs=[], kw_defaults=[], defaults=[]
    )


def _apply(function: Callable | smt.ExprRef, *args: object) -> object:
    if isinstance(function, smt.ExprRef):
        sort = function.sort()
        if not isinstance(sort, smt.ArraySortRef):
            raise TypeError(f"Expected an SMT function, got {sort}")
        domains = smt.domains(sort)
        return smt.Select(
            function, *(cast(s, x) for s, x in zip(domains, args, strict=True))
        )
    return function(*args)


def _choose(
    test: bool | smt.BoolRef, yes: Callable[[], object], no: Callable[[], object]
) -> object:
    if test is True or smt.is_true(test):
        return yes()
    if test is False or smt.is_false(test):
        return no()
    left, right = yes(), no()
    if (
        callable(left)
        and callable(right)
        and not (isinstance(left, smt.ExprRef) and isinstance(right, smt.ExprRef))
    ):
        # A Python closure has no Z3 sort yet. Defer the conditional until
        # the selected function is applied or cast with its expected sort.
        return lambda *args: _choose(
            test, lambda: _apply(left, *args), lambda: _apply(right, *args)
        )
    return smt.If(test, left, right)


class _Printer:
    def __init__(
        self, functions: dict[smt.FuncDeclRef, str], used: set[str], residual: bool
    ):
        self.functions = functions
        self.used = used
        self.residual = residual
        self.uses_callable = False

    def annotation(self, sort: smt.SortRef) -> str:
        if isinstance(sort, smt.ArraySortRef):
            self.uses_callable = True
        return _annotation(sort)

    def conditional(self, test: ast.expr, yes: ast.expr, no: ast.expr) -> ast.expr:
        if self.residual:
            thunks = [ast.Lambda(_arguments([]), branch) for branch in (yes, no)]
            return ast.Call(_name("_kd_choose"), [test, *thunks], [])
        return ast.IfExp(test, yes, no)

    def expr(
        self,
        term: smt.ExprRef,
        params: dict[smt.ExprRef, str],
        bound: tuple[str, ...] = (),
    ) -> ast.expr:
        if isinstance(term, smt.QuantifierRef) and term.is_lambda():
            used = self.used | set(params.values()) | set(bound)
            names = [
                _fresh_name(term.var_name(i), used) for i in range(term.num_vars())
            ]
            body = self.expr(term.body(), params, (*reversed(names), *bound))
            return ast.Lambda(_arguments([ast.arg(name) for name in names]), body)
        if smt.is_var(term):
            index = smt.get_var_index(term)
            if index >= len(bound):
                raise ValueError(f"Unbound variable: {term}")
            return _name(bound[index])
        if term in params:
            return _name(params[term])
        if isinstance(term, smt.IntNumRef):
            return ast.Constant(term.as_long())
        if not smt.is_app(term):
            raise NotImplementedError(f"Unsupported Python expression: {term}")

        decl = term.decl()
        kind = decl.kind()
        children = term.children()
        args = [self.expr(child, params, bound) for child in children]
        if decl in self.functions:
            return ast.Call(_name(self.functions[decl]), args, [])
        if kind in (z3.Z3_OP_TRUE, z3.Z3_OP_FALSE):
            return ast.Constant(kind == z3.Z3_OP_TRUE)
        if kind == z3.Z3_OP_SELECT:
            if self.residual:
                return ast.Call(_name("_kd_apply"), args, [])
            return ast.Call(args[0], args[1:], [])
        if kind == z3.Z3_OP_ITE:
            return self.conditional(*args)
        if kind == z3.Z3_OP_UMINUS:
            return ast.UnaryOp(ast.USub(), args[0])
        if kind == z3.Z3_OP_NOT:
            if self.residual:
                return self.conditional(
                    args[0], ast.Constant(False), ast.Constant(True)
                )
            return ast.UnaryOp(ast.Not(), args[0])
        if kind == z3.Z3_OP_IMPLIES:
            if self.residual:
                return self.conditional(args[0], args[1], ast.Constant(True))
            return ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), args[0]), args[1]])
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR):
            conjunction = kind == z3.Z3_OP_AND
            if len(args) < 2:
                return args[0] if args else ast.Constant(conjunction)
            if self.residual:
                result = args[-1]
                for arg in reversed(args[:-1]):
                    yes, no = (
                        (result, ast.Constant(False))
                        if conjunction
                        else (ast.Constant(True), result)
                    )
                    result = self.conditional(arg, yes, no)
                return result
            return ast.BoolOp(ast.And() if conjunction else ast.Or(), args)
        if kind in _ARITHMETIC:
            op, _ = _ARITHMETIC[kind]
            result = args[0]
            for arg in args[1:]:
                result = ast.BinOp(result, op(), arg)
            return result
        if _comparison(kind, children):
            op, _ = _COMPARISONS[kind]
            return ast.Compare(args[0], [op()], [args[1]])
        raise NotImplementedError(f"Unsupported Python operation {decl.name()}: {term}")

    def returns(self, term: smt.ExprRef, params: dict[smt.ExprRef, str]) -> ast.stmt:
        if not self.residual and smt.is_if(term):
            test, yes, no = term.children()
            return ast.If(
                self.expr(test, params),
                [self.returns(yes, params)],
                [self.returns(no, params)],
            )
        return ast.Return(self.expr(term, params))

    def function(
        self, name: str, args: Sequence[smt.ExprRef], body: smt.ExprRef
    ) -> str:
        _check_params(args, body)
        used = self.used.copy()
        params = {
            arg: _fresh_name(arg.decl().name().split("!")[0], used) for arg in args
        }
        signature = ", ".join(
            f"{param}: {self.annotation(arg.sort())}" for arg, param in params.items()
        )
        header = f"def {name}({signature}) -> {self.annotation(body.sort())}:"
        statements = ast.unparse(self.returns(body, params))
        return f"{header}\n{textwrap.indent(statements, '    ')}"


def _emit(
    definitions: Sequence[smt.FuncDeclRef],
    entry: tuple[str, Sequence[smt.ExprRef], smt.ExprRef] | None = None,
    *,
    residual: bool = False,
) -> str:
    used = _RESERVED.copy()
    graph: TopologicalSorter[str] | None = TopologicalSorter() if residual else None
    if residual:
        used.update(("_kd_apply", "_kd_choose"))
    functions: dict[smt.FuncDeclRef, str] = {}
    bodies: list[tuple[str, Sequence[smt.ExprRef], smt.ExprRef]] = []
    if entry is not None:
        name, args, body = entry
        bodies.append((_fresh_name(name, used), args, body))

    def add(decl: smt.FuncDeclRef) -> None:
        if decl in functions:
            return
        definition = kd.kernel.defns.get(decl)
        if definition is None:
            raise ValueError(f"No Knuckledragger definition for {decl}")
        name = _fresh_name(decl.name(), used)
        functions[decl] = name
        bodies.append((name, definition.args, definition.body))

    for decl in definitions:
        add(decl)
    # Adding a definition appends its body to this worklist. Allocate every
    # global name before printing parameters so no local shadows a callee.
    for name, args, body in bodies:
        params = {arg.decl() for arg in args if smt.is_const(arg)}
        callees = sorted(
            set(kd.utils.defined_decls(body)) - params, key=lambda decl: decl.sexpr()
        )
        for decl in callees:
            add(decl)
        if graph is not None:
            graph.add(name, *(functions[decl] for decl in callees))

    if graph is not None:
        try:
            graph.prepare()
        except CycleError as exc:
            raise NotImplementedError(
                "Round-tripping recursive definitions is unsupported"
            ) from exc

    printer = _Printer(functions, used, residual)
    blocks = [printer.function(name, args, body) for name, args, body in bodies]
    if printer.uses_callable:
        blocks.insert(0, "from collections.abc import Callable")
    return "\n\n\n".join(blocks) + "\n" if blocks else ""


def emit_func(name: str, params: Sequence[smt.ExprRef], body: smt.ExprRef) -> str:
    """Print an SMT body as a function with explicit parameter constants.

    Any other free symbols must be registered Knuckledragger definitions.
    """
    return _emit((), (name, params, body))


def emit_module(*definitions: smt.FuncDeclRef | smt.ExprRef) -> str:
    """Print registered definitions and their callees as a Python module.

    Defined constants become zero-argument functions. Names are sanitized
    and disambiguated when necessary. Recursion uses ordinary Python calls.
    """
    decls = []
    for definition in definitions:
        if isinstance(definition, smt.FuncDeclRef):
            decls.append(definition)
        elif smt.is_const(definition):
            decls.append(definition.decl())
        else:
            raise ValueError(
                f"Expected a function declaration or defined constant: {definition}"
            )
    return _emit(decls)


def evaluate(
    term: smt.ExprRef, bindings: Mapping[smt.ExprRef, object] | None = None
) -> object:
    """Evaluate the printer's concrete fragment with Python values.

    Bind free constants to ``int``, ``bool``, or callables according to their
    sorts. Lambdas close over their lexical environment. Conditionals and
    boolean operators evaluate only the branches that Python would take.
    """
    env = {} if bindings is None else dict(bindings)
    _check_params(tuple(env), term)
    _annotation(term.sort())
    for param in env:
        _annotation(param.sort())

    def visit(
        expr: smt.ExprRef,
        env: dict[smt.ExprRef, object],
        bound: tuple[object, ...] = (),
    ) -> Any:
        if isinstance(expr, smt.QuantifierRef) and expr.is_lambda():
            body = expr.body()
            arity = expr.num_vars()

            def closure(*args: object) -> object:
                if len(args) != arity:
                    raise TypeError(
                        f"Lambda expects {arity} arguments, got {len(args)}"
                    )
                return visit(body, env, (*reversed(args), *bound))

            return closure
        if smt.is_var(expr):
            index = smt.get_var_index(expr)
            if index >= len(bound):
                raise ValueError(f"Unbound variable: {expr}")
            return bound[index]
        if expr in env:
            return env[expr]
        if isinstance(expr, smt.IntNumRef):
            return expr.as_long()
        if not smt.is_app(expr):
            raise NotImplementedError(f"Unsupported Python expression: {expr}")

        decl = expr.decl()
        kind = decl.kind()
        children = expr.children()
        if kind in (z3.Z3_OP_TRUE, z3.Z3_OP_FALSE):
            return kind == z3.Z3_OP_TRUE
        if kind == z3.Z3_OP_ITE:
            test, yes, no = children
            return visit(yes if visit(test, env, bound) else no, env, bound)
        if kind == z3.Z3_OP_NOT:
            return not visit(children[0], env, bound)
        if kind == z3.Z3_OP_IMPLIES:
            return not visit(children[0], env, bound) or visit(children[1], env, bound)
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR):
            conjunction = kind == z3.Z3_OP_AND
            for child in children[:-1]:
                value = visit(child, env, bound)
                if bool(value) != conjunction:
                    return value
            return visit(children[-1], env, bound) if children else conjunction

        values = (visit(child, env, bound) for child in children)
        definition = kd.kernel.defns.get(decl)
        if definition is not None:
            return visit(
                definition.body, dict(zip(definition.args, values, strict=True))
            )
        if kind == z3.Z3_OP_SELECT:
            function, *args = values
            return function(*args)
        if kind == z3.Z3_OP_UMINUS:
            return operator.neg(next(values))
        if kind in _ARITHMETIC:
            _, op = _ARITHMETIC[kind]
            return reduce(op, values)
        if _comparison(kind, children):
            _, op = _COMPARISONS[kind]
            left, right = values
            return op(left, right)
        raise NotImplementedError(f"Unsupported Python operation {decl.name()}: {expr}")

    return visit(term, env)


def roundtrip(
    term: smt.ExprRef,
    bindings: Mapping[smt.ExprRef, int | bool | smt.ExprRef] | None = None,
) -> smt.ExprRef:
    """Run generated Python and cast the result back to the sort of ``term``.

    Bind free constants to concrete values or same-sort SMT terms. Symbolic
    conditions residualize as SMT conditionals. Recursive definitions are
    unsupported because symbolic branches may unfold both arms.

    >>> roundtrip((smt.IntVal(3) + 4) * 6)
    42
    >>> x = smt.Int("x")
    >>> roundtrip(x + smt.IntVal(3) * 4, {x: x})
    x + 12
    >>> term = smt.Lambda(x, smt.If(x == 0, 1, 2))
    >>> kd.prove(smt.Eq(roundtrip(term), term))
    |= ...
    >>> p = smt.Bool("p")
    >>> term = smt.If(p, smt.Lambda(x, x), smt.Lambda(x, x + 1))
    >>> kd.prove(smt.Eq(roundtrip(term, {p: p}), term))
    |= ...
    """
    bindings = {} if bindings is None else bindings
    for param, value in bindings.items():
        sort = param.sort()
        if isinstance(value, smt.ExprRef):
            matches = value.sort().eq(sort)
        else:
            matches = type(value) is _SCALARS.get(sort.kind())
        if not matches:
            raise TypeError(
                f"Expected a value of sort {sort} for {param}, got {value!r}"
            )

    namespace: dict[str, Callable[..., object]] = {
        "_kd_apply": _apply,
        "_kd_choose": _choose,
    }
    source = _emit((), ("_kd_entry", tuple(bindings), term), residual=True)
    exec(source, namespace)
    return cast(term.sort(), namespace["_kd_entry"](*bindings.values()))
