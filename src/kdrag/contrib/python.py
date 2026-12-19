"""Print Knuckledragger terms as standalone Python source.

``Int`` and ``Bool`` use ``int`` and ``bool``. Arrays in function position
are callables, with SMT lambda and select written as Python lambda and call.
Return-position conditionals become ``if`` statements. Real terms, division,
modulo, powers, quantifiers, and extensional array operations are outside
this fragment.

>>> from kdrag import define, reflect, smt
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
>>> reflect.reify(smt.IntSort(), namespace["magnitude"](-42))
42

>>> y = smt.Int("y")
>>> exec(emit_func("shift", [x], smt.Lambda([y], x + y)), namespace)
>>> namespace["shift"](10)(3)
13
"""

import ast
from collections.abc import Sequence
import keyword
import re
import textwrap

import z3

import kdrag as kd
import kdrag.smt as smt

__all__ = ["emit_func", "emit_module"]


_SCALARS = {z3.Z3_INT_SORT: "int", z3.Z3_BOOL_SORT: "bool"}
_RESERVED = set(_SCALARS.values()) | {"Callable", "__debug__", "__builtins__"}
_ARITHMETIC = {z3.Z3_OP_ADD: ast.Add, z3.Z3_OP_SUB: ast.Sub, z3.Z3_OP_MUL: ast.Mult}
_COMPARISONS = {
    z3.Z3_OP_EQ: ast.Eq,
    z3.Z3_OP_IFF: ast.Eq,
    z3.Z3_OP_DISTINCT: ast.NotEq,
    z3.Z3_OP_XOR: ast.NotEq,
    z3.Z3_OP_LT: ast.Lt,
    z3.Z3_OP_LE: ast.LtE,
    z3.Z3_OP_GT: ast.Gt,
    z3.Z3_OP_GE: ast.GtE,
}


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


class _Printer:
    def __init__(self, functions: dict[smt.FuncDeclRef, str], used: set[str]):
        self.functions = functions
        self.used = used
        self.uses_callable = False

    def annotation(self, sort: smt.SortRef) -> str:
        scalar = _SCALARS.get(sort.kind())
        if scalar is not None:
            return scalar
        if isinstance(sort, smt.ArraySortRef):
            self.uses_callable = True
            arity = z3.Z3_get_array_arity(sort.ctx_ref(), sort.as_ast())
            domains = ", ".join(self.annotation(sort.domain_n(i)) for i in range(arity))
            return f"Callable[[{domains}], {self.annotation(sort.range())}]"
        raise NotImplementedError(f"Unsupported Python sort: {sort}")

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
            return ast.Call(args[0], args[1:], [])
        if kind == z3.Z3_OP_ITE:
            return ast.IfExp(*args)
        if kind == z3.Z3_OP_UMINUS:
            return ast.UnaryOp(ast.USub(), args[0])
        if kind == z3.Z3_OP_NOT:
            return ast.UnaryOp(ast.Not(), args[0])
        if kind == z3.Z3_OP_IMPLIES:
            return ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), args[0]), args[1]])
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR):
            if len(args) < 2:
                return args[0] if args else ast.Constant(kind == z3.Z3_OP_AND)
            return ast.BoolOp(ast.And() if kind == z3.Z3_OP_AND else ast.Or(), args)
        if kind in _ARITHMETIC:
            result = args[0]
            for arg in args[1:]:
                result = ast.BinOp(result, _ARITHMETIC[kind](), arg)
            return result
        if (
            kind in _COMPARISONS
            and len(args) == 2
            and all(child.sort().kind() in _SCALARS for child in children)
        ):
            return ast.Compare(args[0], [_COMPARISONS[kind]()], [args[1]])
        raise NotImplementedError(f"Unsupported Python operation {decl.name()}: {term}")

    def returns(self, term: smt.ExprRef, params: dict[smt.ExprRef, str]) -> ast.stmt:
        if smt.is_if(term):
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
        params: dict[smt.ExprRef, str] = {}
        used = self.used.copy()
        for arg in args:
            if (
                arg.ctx_ref() != body.ctx_ref()
                or not smt.is_const(arg)
                or not smt.is_uninterp(arg)
                or arg in params
            ):
                raise ValueError(
                    f"Expected a distinct parameter constant in the body's context: {arg}"
                )
            params[arg] = _fresh_name(arg.decl().name().split("!")[0], used)
        signature = ", ".join(
            f"{param}: {self.annotation(arg.sort())}" for arg, param in params.items()
        )
        header = f"def {name}({signature}) -> {self.annotation(body.sort())}:"
        statements = ast.unparse(self.returns(body, params))
        return f"{header}\n{textwrap.indent(statements, '    ')}"


def _emit(
    definitions: Sequence[smt.FuncDeclRef],
    entry: tuple[str, Sequence[smt.ExprRef], smt.ExprRef] | None = None,
) -> str:
    used = _RESERVED.copy()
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
    for _, args, body in bodies:
        params = {arg.decl() for arg in args if smt.is_const(arg)}
        for decl in sorted(kd.utils.defined_decls(body), key=lambda decl: decl.sexpr()):
            if decl not in params:
                add(decl)

    printer = _Printer(functions, used)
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
