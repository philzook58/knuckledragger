from itertools import product

import kdrag as kd
from kdrag import smt
from kdrag.contrib.python import emit_func, evaluate


def _compiled(params, term):
    namespace = {}
    exec(emit_func("run", params, term), namespace)
    return namespace["run"]


def test_evaluate_agrees_with_emitted_scalar_code():
    x, y = smt.Ints("x y")
    p, q = smt.Bools("p q")
    params = (x, y, p, q)
    terms = (
        smt.If(smt.Implies(p, q), smt.Sum(x, -y, 3), x * y - 2),
        smt.And(p, smt.Not(q), smt.Distinct(x, y)),
        smt.Or(smt.Xor(p, q), x <= y, x > 0),
        smt.And(),
        smt.Or(),
    )
    for term in terms:
        run = _compiled(params, term)
        for values in product((-2, 0, 2**80), (-1, 3), (False, True), (False, True)):
            direct = evaluate(term, dict(zip(params, values, strict=True)))
            emitted = run(*values)
            assert type(direct) is type(emitted) and direct == emitted


def test_evaluate_agrees_on_higher_order_calls_and_short_circuiting():
    x, y = smt.Ints("x y")
    p = smt.Bool("p")
    function = smt.Array("python_eval_callback", x.sort(), smt.BoolSort())
    body = smt.Lambda([x], smt.Lambda([y], smt.And(p, smt.Select(function, x - y))))

    def unexpected(_):
        raise AssertionError("The callback should be skipped")

    run = _compiled((p, function), body)
    for enabled, callback in ((False, unexpected), (True, lambda value: value == 5)):
        direct = evaluate(body, {p: enabled, function: callback})
        emitted = run(enabled, callback)
        assert direct(7)(2) is emitted(7)(2) is enabled


def test_evaluate_agrees_on_recursive_definitions():
    n = smt.Int("n")
    initial = kd.define_const("python_eval_sum_initial", smt.IntVal(2))
    sum_to = smt.Function("python_eval_sum_to", n.sort(), n.sort())
    sum_to = kd.define(
        "python_eval_sum_to", n, smt.If(n <= 0, initial, n + sum_to(n - 1))
    )
    term = sum_to(n)
    run = _compiled((n,), term)
    for value, expected in ((-1, 2), (0, 2), (5, 17)):
        assert evaluate(term, {n: value}) == run(value) == expected
