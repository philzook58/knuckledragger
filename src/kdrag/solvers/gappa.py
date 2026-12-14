import kdrag.smt as smt
import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
import kdrag.solvers as solvers


"""
WIP

Gappa is a solver for rigorous bounds on real arithmetic expressions.
It includes rigorous models of floating point rounding.
https://gappa.gitlabpages.inria.fr/gappa/language.html

TODO:
define rounding operations in kdrag.real. Special printing for them. Possibly a prelude.
Nesting of logical operations may not be doing what I expect?
"""


def gappa_of_bool(e: smt.BoolRef):
    assert isinstance(e, smt.BoolRef)
    if smt.is_and(e):
        return "(" + " /\\ ".join(map(gappa_of_bool, e.children())) + ")"
    elif smt.is_or(e):
        return "(" + "\\/ ".join(map(gappa_of_bool, e.children())) + ")"
    elif smt.is_not(e):
        return f"(not {gappa_of_bool(e.arg(0))})"
    elif smt.is_implies(e):
        hyp, conc = map(gappa_of_bool, e.children())
        return f"({hyp} -> {conc})"
    elif smt.is_app(e):
        decl = e.decl()
        dname = decl.name()
        children = map(gappa_of_real, e.children())
        if dname in ("<=", "<", ">=", ">"):
            # Gappa wants the constant on the right: c <= e becomes e >= c
            lhs, rhs = children
            if isinstance(e.arg(0), smt.RatNumRef) and not isinstance(
                e.arg(1), smt.RatNumRef
            ):
                flip = {"<=": ">=", "<": ">", ">=": "<=", ">": "<"}[dname]
                return f"({rhs} {flip} {lhs})"
            # rhs of gappa ineq has to be a constant.
            # We get stronger inferences if we use that form
            if isinstance(e.arg(1), smt.RatNumRef):
                return f"({lhs} {dname} {rhs})"
            else:
                return f"({lhs} - {rhs} {dname} 0)"
        elif dname == "=":
            lhs, rhs = children
            return f"({lhs} = {rhs})"
        else:
            raise ValueError("Unsupported expression for Gappa: " + str(e))
    elif smt.is_quantifier(e):
        raise ValueError("Gappa does not support quantifiers: " + str(e))
    else:
        raise ValueError("Unsupported expression for Gappa: " + str(e))


rounding_ops: dict[str, str] = {}
"""Names of uninterpreted real functions to print as Gappa rounding operators, e.g. `float<24,-149,ne>`."""


def gappa_of_real(e: smt.ArithRef):
    assert smt.is_real(e)
    if isinstance(e, smt.RatNumRef):
        v = e.as_decimal(10)
        if "?" in v:
            raise ValueError("Gappa only supports finite decimal constants: " + str(e))
        return v
    elif smt.is_app(e):
        decl = e.decl()
        dname = decl.name()
        nargs = decl.arity()
        children = list(map(gappa_of_real, e.children()))
        if dname == "+":  # could refactor + and * into same case.
            return "(" + " + ".join(children) + ")"
        elif dname in rounding_ops:
            return f"{rounding_ops[dname]}({children[0]})"
        elif dname == "-" and nargs == 1:
            return f"(-{children[0]})"
        elif dname == "-":
            return "(" + " - ".join(children) + ")"
        elif dname == "*":
            return "(" + " * ".join(children) + ")"
        elif dname == "/":
            x, y = children
            return f"({x} / {y})"
        # elif dname == "sqrt":
        #    return f"sqrt({gappa_of_expr(e.get_arg(0))})"
        elif dname == "abs":
            return f"|{children[0]}|"
        # elif dname == "fma":
        #    x,y,z = map(gappa_of_expr, e.children())
        #    return f"fma({x},{y},{z})"
        else:
            if nargs == 0:
                return dname
            else:  # should I allow this?
                return f"{dname}({','.join(map(gappa_of_real,e.children()))})"
    else:
        raise ValueError("Unsupported expression for Gappa: " + str(e))


def gappa_bin() -> str:
    """The bundled gappa build if present, else `gappa` on the PATH."""
    local = solvers.binpath("gappa/src/gappa")
    if os.path.exists(local):
        return local
    path = shutil.which("gappa")
    if path is None:
        raise FileNotFoundError(
            "gappa not found; see https://gappa.gitlabpages.inria.fr/gappa/"
        )
    return path


def parse_dyadic(s: str) -> Fraction:
    """
    Parse Gappa's number syntax `m`, `mbe` (m * 2^e), or a decimal.

    >>> parse_dyadic("-259407338536540557b-110")
    Fraction(-259407338536540557, 1298074214633706907132624082305024)
    >>> parse_dyadic("4"), parse_dyadic("0.25")
    (Fraction(4, 1), Fraction(1, 4))
    """
    if "b" in s:
        m, e = s.split("b")
        return Fraction(int(m)) * Fraction(2) ** int(e)
    return Fraction(s)


class GappaSolver(solvers.BaseSolver):
    def _run(self, problem: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory(prefix="kdrag-gappa-") as directory:
            filename = os.path.join(directory, "problem.g")
            with open(filename, "w") as fp:
                fp.write(problem)
            return subprocess.run(
                [gappa_bin(), filename], capture_output=True, text=True
            )

    def check(self):
        self.res = self._run("{" + gappa_of_bool(smt.And(self.adds)) + "}")
        return self.res

    def bound(self, e: smt.ArithRef) -> tuple[Fraction, Fraction]:
        """Ask Gappa for an enclosure [lo, hi] of `e` under the added hypotheses."""
        self.res = self._run(
            f"{{ {gappa_of_bool(smt.And(self.adds))} -> {gappa_of_real(e)} in ? }}"
        )
        out = self.res.stdout + self.res.stderr
        m = re.search(r"in \[([^ ,{]+)(?: \{[^}]*\})?, ([^ \]{]+)", out)
        if m is None:
            raise ValueError("Gappa did not produce a bound", out)
        return parse_dyadic(m.group(1)), parse_dyadic(m.group(2))
