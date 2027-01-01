import Stlc
/-! Typing by recursion on the term, without evidence. See `stlc_exists.py`. -/

open Term

/-- `g ⊢ e : t` -/
def has (g : Ctx) : Term → Ty → Prop
  | var x, t => g x = some t
  | abs x s b, .arrow s' t => s' = s ∧ has (put g x s) b t
  | app f a, t => ∃ s, has g f (.arrow s t) ∧ has g a s
  | .ite c a b, t => has g c .bool ∧ has g a t ∧ has g b t
  | tru, t | fls, t => t = .bool
  | _, _ => False

/-- A term keeps its type in a larger context -/
theorem weakening (e : Term) : ∀ {g h t}, has g e t → incl g h → has h e t := by
  induction e with
  | abs x s b ih =>
    intro g h t; cases t
    · simp [has]
    · exact fun ⟨hs, d⟩ H => ⟨hs, ih d (incl_put H)⟩
  | _ => grind [has, incl]

theorem substitution (e : Term) : ∀ {g x u v t},
    has empty v u → has (put g x u) e t → has g (subst x v e) t := by
  induction e with
  | var y => grind [has, subst, put, weakening, incl_empty]
  | abs y s b ih => intro g x u v t; cases t <;> grind [has, subst, put_shadow, put_permute]
  | _ => grind [has, subst]

/-- A step keeps the type -/
theorem preservation (e : Term) : ∀ {e' t}, has empty e t → step e = some e' → has empty e' t := by
  induction e with
  | app f a hf ha => cases f <;> grind [has, step, substitution]
  | ite c a b hc => cases c <;> grind [has, step]
  | _ => simp [step]

/-- A closed term with a type is a value or has a step -/
theorem progress (e : Term) : ∀ {t}, has empty e t → value e ∨ step e ≠ none := by
  induction e with
  | app f a hf ha => cases f <;> grind [has, step, value]
  | ite c a b hc => cases c <;> grind [has, step, value]
  | _ => simp [has, value, empty]
