import Lean
import Statements
import Proofs.Int

/-!
Prints what `tools/lean_statements.py` compares with kdrag:
- `READ name smtlib`: a statement or a definition's equation, as Lean understood it.
- `PROVED name axioms`: `name` proves `name.Statement`, according to the kernel.
- `ERROR name message`
-/

open Lean

/-- The SMT-LIB sort of a type. -/
partial def sort : Expr → Except String String
  | .const ``Int _ => return "Int"
  | .const ``Bool _ => return "Bool"
  | .const n _ => if (`kdrag).isPrefixOf n then return n.toString else throw s!"type {n}"
  | .forallE _ a b _ => return s!"(Array {← sort a} {← sort b})"
  | e => throw s!"type {e}"

/-- A term as SMT-LIB. `xs` names the variables in scope, innermost first. -/
partial def smt (xs : List String) (e : Expr) : Except String String := do
  let bind (q : String) (t b : Expr) : Except String String := do
    let x := s!"x{xs.length}"
    return s!"({q} (({x} {← sort t})) {← smt (x :: xs) b})"
  let app (f : String) (args : List Expr) : Except String String :=
    return s!"({f} {" ".intercalate (← args.mapM (smt xs))})"
  let int := Expr.const ``Int []
  -- An operator counts only at type Int. `a - b` on natural numbers is something else.
  let arith (ts : List Expr) (f : String) (args : List Expr) : Except String String :=
    if ts.all (· == int) then app f args else throw s!"{f} on another type than Int"
  match e.getAppFn, e.getAppArgs.toList with
  | .bvar i, [] => (xs[i]?).elim (throw "loose variable") pure
  | .bvar _, [a] => app "select" [e.getAppFn, a]
  | .lam _ t b _, [] => bind "lambda" t b
  | .forallE _ t b _, [] =>
    match sort t with
    | .ok _ => bind "forall" t b
    | .error _ => app "=>" [t, b.lowerLooseBVars 1 1]
  | .const ``Exists _, [_, .lam _ t b _] => bind "exists" t b
  | .const ``True _, [] | .const ``Bool.true _, [] => return "true"
  | .const ``False _, [] | .const ``Bool.false _, [] => return "false"
  | .const ``Not _, [a] => app "not" [a]
  | .const ``And _, [a, b] => app "and" [a, b]
  | .const ``Or _, [a, b] => app "or" [a, b]
  | .const ``Iff _, [a, b] => app "=" [a, b]
  | .const ``Eq _, [_, a, .const ``Bool.true _] => smt xs a
  | .const ``Eq _, [t, a, b] => let _ ← sort t; app "=" [a, b]
  | .const ``Ne _, [t, a, b] => let _ ← sort t; app "distinct" [a, b]
  | .const ``ite _, [_, c, _, a, b] => app "ite" [c, a, b]
  | .const ``Decidable.decide _, [p, _] => smt xs p
  | .const ``LE.le _, [t, _, a, b] => arith [t] "<=" [a, b]
  | .const ``LT.lt _, [t, _, a, b] => arith [t] "<" [a, b]
  | .const ``GE.ge _, [t, _, a, b] => arith [t] ">=" [a, b]
  | .const ``GT.gt _, [t, _, a, b] => arith [t] ">" [a, b]
  | .const ``HAdd.hAdd _, [t, u, v, _, a, b] => arith [t, u, v] "+" [a, b]
  | .const ``HSub.hSub _, [t, u, v, _, a, b] => arith [t, u, v] "-" [a, b]
  | .const ``HMul.hMul _, [t, u, v, _, a, b] => arith [t, u, v] "*" [a, b]
  | .const ``HDiv.hDiv _, [t, u, v, _, a, b] => arith [t, u, v] "div" [a, b]
  | .const ``HMod.hMod _, [t, u, v, _, a, b] => arith [t, u, v] "mod" [a, b]
  | .const ``Neg.neg _, [t, _, a] => arith [t] "-" [a]
  | .const ``OfNat.ofNat _, [t, .lit (.natVal n), _] =>
    if t == int then return toString n else throw s!"{n} : {t}"
  | .const n _, args =>
    if !(`kdrag).isPrefixOf n then throw s!"{n}"
    else if args.isEmpty then return n.toString
    else app n.toString args
  | f, _ => throw s!"{f}"

def say (kind : String) (name : Name) (text : String) : CoreM Unit :=
  IO.println s!"{kind} {name} {text.replace "\n" " "}"

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let read (n : Name) (e : Expr) := match smt [] e with
    | .ok s => say "READ" n s
    | .error m => say "ERROR" n s!"cannot be read back: {m}"
  let proved (n : Name) := do say "PROVED" n (" ".intercalate ((← collectAxioms n).toList.map toString))
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    for n in data.constNames do
      let some c := env.find? n | continue
      if module == `Statements then
        match n, c with
        | .str proof "Statement", .defnInfo d =>
          read n d.value
          if let some p := env.find? proof then
            -- The kernel compares what was proved with what was printed
            let checked := .thmDecl
              { name := `Checked ++ proof, levelParams := [], type := mkConst n, value := mkConst proof }
            match env.addDeclCore 0 1000 checked none with
            | .ok _ => proved proof
            | .error _ =>
              let show' (e : Expr) := return (← (Meta.ppExpr e).run').pretty (width := 1000)
              say "ERROR" proof s!"kdrag says {← show' d.value} but Lean proves {← show' p.type}"
        | .str _ "defn", .thmInfo t => read n t.type; proved n
        | _, _ => pure ()
      else if (`Proofs).isPrefixOf module then
        -- Lean itself adds theorems like `fact.induct`, below another name
        let ours := c matches .thmInfo _ && !n.isInternalDetail && !isPrivateName n && !env.contains n.getPrefix
        if ours && !env.contains (n ++ `Statement) then
          say "ERROR" n "kdrag has no such theorem. Mark a helper lemma `private`"
