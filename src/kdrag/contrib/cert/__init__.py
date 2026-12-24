import kdrag.kernel as kernel
import kdrag.smt as smt
import kdrag as kd

"""
We aren't using bool sort as proof objects because that is semantically meaningful.
We're doing it because SMTLIB has nice support for multi-arity boolean functions.

Hmm. Should we have just been storing proofs in z3 ast all along?
Well, that costs extra z3 calls for every proof and you may not need to be serializing.
Better to hold that off for a long exporting event.
"""

export = smt.Function("kd_export", smt.BoolSort(), smt.BoolSort())

# argument 1 is thm, argument 2 is `and` or further proof objects in by
prove = smt.Function("kd_prove", smt.BoolSort(), smt.BoolSort(), smt.BoolSort())
axiom = smt.Function("kd_axiom", smt.BoolSort(), smt.BoolSort())
define = smt.Function("kd_define", smt.BoolSort(), smt.BoolSort())


def serialize_proof(proof: kernel.Proof) -> str:
    """

    >>> x = smt.Int("x")
    >>> assert "(assert (kd_export (kd_prove (= (+ x 1) (+ 1 x)) true)))" in serialize_proof(kernel.prove(x + 1 == 1 + x))
    >>> z = kd.define_const("z", smt.IntVal(42))
    >>> _ = serialize_proof(kernel.prove(z > 0, by=[z.defn]))
    """
    assert isinstance(proof, kernel.Proof)
    mapping = {}

    def worker(p):
        if p.admit:
            raise ValueError("Certificates cannot contain admitted proofs", p)
        id = p.thm.get_id()
        if id in mapping:  # memoization
            return mapping[id]
        else:
            match p.reason:
                case ["prove", *by]:
                    if len(by) == 0:
                        pf = prove(p.thm, smt.BoolVal(True))
                    else:
                        pf = prove(p.thm, smt.And([worker(b) for b in by]))
                case ["axiom", *_data]:
                    pf = axiom(p.thm)
                # TODO: should probably wrap this
                case ["definition"] | ["definition", "tail recursive"]:
                    pf = define(p.thm)
                case ["definition", "guarded", *_]:
                    raise ValueError(
                        "Certificates cannot record partial definitions", p
                    )
                case _ if (ax := _checked_definition(p)) is not None:
                    # Replaying it runs `kd.define`, which checks the recursion again
                    if ax.reason[-1] is not None:
                        raise ValueError(
                            f"Certificates cannot record what decreases: {ax.reason[-1]}",
                            p,
                        )
                    pf = define(p.thm)
                case _:
                    raise ValueError(f"Unknown proof reason: {p.reason}")
            mapping[id] = pf
            return pf

    s = smt.Solver()
    s.add(export(worker(proof)))
    return s.sexpr()
    # return worker(proof).serialize()


def _checked_definition(p: kernel.Proof) -> kernel.Proof | None:
    """
    If `p` is the equation `kd.define` proved from a guarded definition, the guarded definition.
    """
    try:
        f, _, _ = _open_definition(p.thm)
    except AssertionError:
        return None
    d, ax = kd.definitions.defns.get(f), kernel._defined.get(f)
    if (
        d is None
        or d.ax is not p
        or ax is None
        or ax.reason[:2] != ["definition", "guarded"]
    ):
        return None
    return ax


def _open_definition(
    thm: smt.ExprRef,
) -> tuple[smt.FuncDeclRef, list[smt.ExprRef], smt.ExprRef]:
    """The symbol, arguments and body of `ForAll(args, f(*args) == body)`"""
    vs = []
    if isinstance(thm, smt.QuantifierRef):
        assert thm.is_forall()
        vs, thm = kd.utils.open_binder_unhygienic(thm)
    assert smt.is_eq(thm)
    lhs, rhs = thm.children()
    assert smt.is_app(lhs) and [v.get_id() for v in lhs.children()] == [
        v.get_id() for v in vs
    ]
    return lhs.decl(), vs, rhs


def deserialize_proof(st: str) -> kernel.Proof:
    """
    Check a certificate by replaying it.

    >>> x = smt.Int("x")
    >>> f = kd.define("cert_f", [x], x + 1)
    >>> g = kd.define("cert_g", [x], f(x) + 1)
    >>> deserialize_proof(serialize_proof(kernel.prove(g(0) == 2, by=[g.defn, f.defn])))
    |= cert_g(0) == 2
    """
    s = smt.Solver()
    s.from_string(st)
    if len(s.assertions()) != 1:
        raise Exception("single assertion expected")
    fml = s.assertions()[0]
    if fml.decl() != export:
        raise Exception("export expected")
    pf = fml.arg(0)
    # pf = smt.deserialize(s)
    mapping = {}
    # A symbol must be defined before the definitions that use it
    definitions = {
        _open_definition(t.arg(0))[0]: t
        for t in kd.utils.subterms(pf)
        if smt.is_app(t) and t.decl() == define
    }

    def worker(pf):
        id = pf.get_id()
        if id in mapping:
            return mapping[id]
        else:
            decl = pf.decl()
            if decl == prove:
                thm, by = pf.children()
                if smt.is_true(by):
                    by = []
                elif smt.is_and(by):
                    by = [worker(w) for w in by.children()]
                else:  # And([p]) is p
                    by = [worker(by)]
                pf = kernel.prove(thm, by=by)
            elif decl == axiom:
                thm = pf.arg(0)
                pf = kernel.axiom(thm)
            elif decl == define:
                f, vs, body = _open_definition(pf.arg(0))
                for used in kernel._symbols(body) - {f}:
                    if used in definitions:
                        worker(definitions[used])
                thm = pf.arg(0)
                pf = kd.define(f.name(), vs, body).defn
                # A free symbol can have the name of an argument
                if not kd.utils.alpha_eq(pf.thm, thm):
                    raise ValueError("Replayed a different definition", thm, pf.thm)
            else:
                raise ValueError(f"Unknown proof object decl: {decl}")
        mapping[id] = pf
        return pf

    return worker(pf)
