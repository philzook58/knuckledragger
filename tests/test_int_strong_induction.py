import pytest

from kdrag import Lemma, define
from kdrag.smt import Abs, Bool, ForAll, Function, If, Int, IntSort, Real
from kdrag.int import induct_strong


def test_strong_integer_induction_handles_both_signs_and_a_two_step_call():
    n = Int("strong_n")
    f = Function("strong_two_step", IntSort(), IntSort())
    body = If(Abs(n) <= 1, 0, 1 + f(If(n > 0, n - 2, n + 2)))
    f = define(f.name(), n, body, decreases=Abs(n))
    pf = Lemma(ForAll([n], f(n) >= 0))
    n = pf.fix()
    pf.induct(n, using=induct_strong)
    k = pf.fix()
    ih = pf.intro()
    pf.cases(Abs(k) <= 1, k > 1, k < -1)
    pf.auto(by=[f.defn(k)])
    pf.specialize(ih, k - 2)
    pf.auto(by=[f.defn(k)])
    pf.specialize(ih, k + 2)
    pf.auto(by=[f.defn(k)])
    pf.qed()


@pytest.mark.parametrize("x", [Real("not_integer"), Bool("not_integer")])
def test_strong_integer_induction_rejects_other_sorts(x):
    with pytest.raises(TypeError, match="integer argument"):
        induct_strong(x, lambda _: True)
