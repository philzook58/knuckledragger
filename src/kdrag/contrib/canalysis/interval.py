"""Propagate rational icc proofs through real arithmetic."""

from kdrag import prove
from kdrag import smt
import kdrag.real as R


def endpoints(pf):
    """Read a proof of icc(lo, hi)[term] with exact rational endpoints."""
    p = pf.thm
    if not (smt.is_select(p) and smt.is_app(p.arg(0)) and p.arg(0).decl() == R.icc):
        raise ValueError("expected an icc membership proof")
    lo, hi = p.arg(0).children()
    if not all(smt.is_rational_value(t) for t in (lo, hi)):
        raise ValueError("expected rational endpoints")
    return lo.as_fraction(), hi.as_fraction()


def bound(expr, by=()):
    """Enclose a real expression using previously proved bounds for subterms.

    Supports sums, products, differences, negation and division away from zero.
    Repeated factors use a square bound. Other repeated occurrences may lose
    precision because each argument is enclosed independently.
    """
    cache = {}
    for pf in by:
        endpoints(pf)
        cache[pf.thm.arg(1)] = pf

    def visit(t):
        if t in cache:
            return cache[t]
        if smt.is_rational_value(t):
            return prove(R.icc(t, t)[t], by=[R.icc.defn(t, t)])
        if not (
            smt.is_add(t)
            or smt.is_mul(t)
            or smt.is_sub(t)
            or smt.is_div(t)
            or (smt.is_app(t) and t.decl().kind() == smt.Z3_OP_UMINUS)
        ):
            raise ValueError(f"missing enclosure for {t}")
        facts = [visit(arg) for arg in t.children()]
        ranges = [endpoints(p) for p in facts]
        a, b = ranges[0]
        if smt.is_app(t) and t.decl().kind() == smt.Z3_OP_UMINUS:
            a, b = -b, -a
        elif smt.is_mul(t) and t.num_args() == 2 and t.arg(0).eq(t.arg(1)):
            a, b = (0 if a <= 0 <= b else min(a * a, b * b)), max(a * a, b * b)
        else:
            for c, d in ranges[1:]:
                if smt.is_add(t):
                    a, b = a + c, b + d
                elif smt.is_sub(t):
                    a, b = a - d, b - c
                else:
                    if smt.is_div(t):
                        if c <= 0 <= d:
                            raise ValueError("denominator interval contains zero")
                        c, d = 1 / d, 1 / c
                    products = (a * c, a * d, b * c, b * d)
                    a, b = min(products), max(products)
        lo, hi = smt.RealVal(str(a)), smt.RealVal(str(b))
        defs = [R.icc.defn(*p.thm.arg(0).children()) for p in facts]
        cache[t] = prove(R.icc(lo, hi)[t], by=[*facts, *defs, R.icc.defn(lo, hi)])
        return cache[t]

    return visit(expr)
