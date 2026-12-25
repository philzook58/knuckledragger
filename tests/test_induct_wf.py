import pytest

import kdrag as kd
import kdrag.smt as smt

# The conclusion of an induction axiom is about every value of the sort, so its cases must be too,
# and not only about the well-formed values. The predicates here are false of `minus_one`, so an
# axiom that skips it proves False.
Nat = kd.NewType("NatInductWf", smt.IntSort(), pred=lambda n: n.val >= 0)
minus_one = Nat(smt.IntVal(-1))


def _is_consistent(schema: kd.Proof) -> bool:
    s = smt.Solver()
    s.set("timeout", 5000)
    s.add(schema.thm)
    return s.check() != smt.unsat


def test_inductive_covers_ill_formed_fields():
    Box = kd.Inductive("BoxInductWf")
    Box.declare("Box", ("n", Nat))
    Box = Box.create()
    x = smt.Const("x", Box)
    assert _is_consistent(Box.Box(minus_one).induct(smt.Lambda([x], x.n.val >= 0)))


@pytest.mark.parametrize(
    "induct", [kd.notation.induct_seq, kd.notation.induct_seq_list]
)
def test_seq_covers_ill_formed_elements(induct):
    def P(s):
        return smt.Or(smt.Length(s) == 0, s[0].val >= 0)

    assert _is_consistent(induct(smt.Unit(minus_one), P))
