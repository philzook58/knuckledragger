"""Bridger's overlapping-halves inversion (Real Analysis, §2.2)."""

from kdrag import QForAll, prove, smt
import kdrag.real as R

from .bounds import _rational
from .interval import endpoints
from .modulus import lower_slope_on


def inverse_bounds(f, lo, hi, target, slope, *, by, evaluate, approximate):
    """Yield nested rational enclosures of every inverse in the original interval.

    Supply proofs in by of lower_slope_on(f, icc(lo, hi), slope) and
    f[lo] <= target <= f[hi]. The callbacks evaluate(q, width) and
    approximate(width) return icc proofs for f[q] and target, respectively.
    Each callback must return a rational enclosure of at most the given width.
    The conclusions are universally quantified over solutions; existence follows
    separately from continuity and the endpoint inequalities.
    """
    left, right, slope = map(_rational, (lo, hi, slope))
    if left.as_fraction() > right.as_fraction() or slope.as_fraction() <= 0:
        raise ValueError("expected ordered endpoints and a positive lower slope")
    facts = list(by)
    domain = R.icc(left, right)
    slope_proof = prove(lower_slope_on(f, domain, slope), by=facts)
    bracket = prove(smt.And(f[left] <= target, target <= f[right]), by=facts)
    root = smt.FreshReal("root")
    slope_def = lower_slope_on.defn(f, domain, slope)
    domain_def = R.icc.defn(left, right)

    def located(a, b):
        return QForAll([root], domain[root], f[root] == target, R.icc(a, b)[root])

    location = prove(located(left, right))
    while True:
        yield location
        a, b = left.as_fraction(), right.as_fraction()
        if a == b:
            continue
        mid = _rational((a + b) / 2)
        quarter = slope.as_fraction() * (b - a) / 4
        width = _rational(quarter / 2)
        value = evaluate(mid, width)
        goal = approximate(width)
        flo, fhi = endpoints(value)
        tlo, thi = endpoints(goal)
        if not (
            0 <= fhi - flo <= width.as_fraction()
            and 0 <= thi - tlo <= width.as_fraction()
        ):
            raise ValueError("oracle enclosure exceeds the requested width")
        # Strict separation selects an outer half. Overlap selects the middle half.
        if fhi < tlo:
            new_left, new_right = mid, right
        elif thi < flo:
            new_left, new_right = left, mid
        else:
            new_left = _rational((3 * a + b) / 4)
            new_right = _rational((a + 3 * b) / 4)
        value_defs = [R.icc.defn(*pf.thm.arg(0).children()) for pf in (value, goal)]
        old_left, old_right = left, right
        left, right = new_left, new_right
        bracket = prove(
            smt.And(f[left] <= target, target <= f[right]),
            by=[bracket, value, goal, *value_defs, slope_proof, slope_def, domain_def],
        )
        location = prove(
            located(left, right),
            by=[
                location,
                bracket,
                slope_proof,
                slope_def,
                domain_def,
                R.icc.defn(old_left, old_right),
                R.icc.defn(left, right),
            ],
        )
