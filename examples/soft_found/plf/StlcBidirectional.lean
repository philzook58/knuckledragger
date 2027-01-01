import Stlc
/-! Typing as a program: introductions are checked, and eliminations synthesize their type.
See `stlc_bidirectional.py`. -/

inductive Moded
  -- Introductions, and `ite`
  | lam (x : String) (b : Moded)
  | tru
  | fls
  | ite (c a b : Moded)
  | emb (e : Moded)
  -- Variables and eliminations
  | var (x : String)
  | app (f a : Moded)
  | ann (e : Moded) (t : Ty)

namespace Moded

/-- The type of a term: check it against `some t`, or synthesize it from `none` -/
def ty (g : Ctx) : Moded → Option Ty → Option Ty
  | var x, none => g x
  | app f a, none => match ty g f none with
    | some (.arrow s t) => if ty g a (some s) = none then none else some t
    | _ => none
  | ann e t, none => ty g e (some t)
  | lam x b, some (.arrow s t) =>
    if ty (put g x s) b (some t) = none then none else some (.arrow s t)
  | tru, some .bool | fls, some .bool => some .bool
  | ite c a b, some t =>
    if ty g c (some .bool) = none ∨ ty g a (some t) = none then none else ty g b (some t)
  | emb e, some t => if ty g e none = some t then some t else none
  | _, _ => none

def value : Moded → Bool
  | lam .. | tru | fls => true
  | ann v _ => value v
  | _ => false

/-- `e` with the closed term `s`, which synthesizes its type, for `x` -/
def subst (x : String) (s : Moded) : Moded → Moded
  | var y => if x = y then s else var y
  | lam y b => if x = y then lam y b else lam y (subst x s b)
  | app f a => app (subst x s f) (subst x s a)
  | ite c a b => ite (subst x s c) (subst x s a) (subst x s b)
  | emb e => emb (subst x s e)
  | ann e t => ann (subst x s e) t
  | e => e

/-- The term after one step, or none -/
def step : Moded → Option Moded
  | app f a =>
    if ¬ value f then (match step f with | some f' => some (app f' a) | none => none)
    else if ¬ value a then (match step a with | some a' => some (app f a') | none => none)
    else match f with
      | ann (lam x b) (.arrow s t) => some (ann (subst x (ann a s) b) t)
      | _ => none
  | ite tru a _ => some a
  | ite fls _ b => some b
  | ite c a b => match step c with | some c' => some (ite c' a b) | none => none
  | ann e t => match step e with | some e' => some (ann e' t) | none => none
  | emb (ann v t) =>
    if value v then some v
    else match step (ann v t) with | some e' => some (emb e') | none => none
  | emb e => match step e with | some e' => some (emb e') | none => none
  | _ => none

/-- A term that is checked has the type that it is checked against -/
theorem checked (e : Moded) : ∀ {g t}, ty g e (some t) ≠ none → ty g e (some t) = some t := by
  induction e <;> intro g t <;> cases t <;> grind [ty]

/-- A term keeps its type in a larger context -/
theorem weakening (e : Moded) : ∀ {g h want},
    ty g e want ≠ none → incl g h → ty h e want = ty g e want := by
  induction e with
  | lam x b ih => rintro g h (_ | _ | _) <;> grind [ty, incl_put]
  | _ => rintro g h (_ | _ | _) <;> grind [ty, incl]

theorem substitution (e : Moded) : ∀ {g x u v want}, ty empty v none = some u →
    ty (put g x u) e want ≠ none → ty g (subst x v e) want = ty (put g x u) e want := by
  induction e with
  | var y => rintro g x u v (_ | _) <;> grind [ty, subst, put, weakening, incl_empty]
  | lam y b ih => rintro g x u v (_ | _ | _) <;> grind [ty, subst, put_shadow, put_permute]
  | _ => rintro g x u v (_ | _ | _) <;> grind [ty, subst]

/-- A step keeps the type -/
theorem preservation (e : Moded) : ∀ {e' want},
    ty empty e want ≠ none → step e = some e' → ty empty e' want = ty empty e want := by
  induction e with
  | app f a hf ha =>
    rintro e' (_ | _) H h
    · simp only [step] at h
      split at h <;> split at h <;> (try split at h) <;> grind [ty, checked, substitution]
    · simp [ty] at H
  | ite c a b hc => rintro e' (_ | _) <;> cases c <;> grind [ty, step, checked]
  | emb e he => rintro e' (_ | _) <;> cases e <;> grind [ty, step, checked]
  | ann e t he => rintro e' (_ | _) <;> grind [ty, step]
  | _ => simp [step]

/-- A closed term with a type is a value or has a step -/
theorem progress (e : Moded) : ∀ {want}, ty empty e want ≠ none → value e ∨ step e ≠ none := by
  induction e with
  | ite c a b hc => rintro (_ | _) <;> cases c <;> grind [ty, step, value]
  | emb e he => rintro (_ | _) <;> cases e <;> grind [ty, step, value]
  | app f a hf ha =>
    rintro (_ | _) H
    · right; intro h; simp only [step] at h
      split at h <;> split at h <;> (try split at h) <;> try grind [ty]
      cases f with
      | ann e t => cases e <;> cases t <;> grind [ty, value]
      | _ => grind [ty, value]
    · simp [ty] at H
  | _ => rintro (_ | _) <;> grind [ty, step, value, empty]

end Moded
