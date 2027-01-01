import Stlc
/-! Typing as evidence, with a constructor for each rule. See `stlc_evidence.py`. -/

open Term

/-- `g ⊢ e : t` -/
inductive Has : Ctx → Term → Ty → Prop
  | var {g x t} : g x = some t → Has g (var x) t
  | abs {g x s b t} : Has (put g x s) b t → Has g (abs x s b) (.arrow s t)
  | app {g f a s t} : Has g f (.arrow s t) → Has g a s → Has g (app f a) t
  | tru {g} : Has g tru .bool
  | fls {g} : Has g fls .bool
  | ite {g c a b t} : Has g c .bool → Has g a t → Has g b t → Has g (ite c a b) t

/-- A term keeps its type in a larger context -/
theorem weakening {g h e t} (d : Has g e t) (H : incl g h) : Has h e t := by
  induction d generalizing h with
  | var hx => exact .var (by grind [incl])
  | abs _ ih => exact .abs (ih (incl_put H))
  | app _ _ hf ha => exact .app (hf H) (ha H)
  | tru => exact .tru
  | fls => exact .fls
  | ite _ _ _ hc ha hb => exact .ite (hc H) (ha H) (hb H)

theorem substitution {g x u v e t} (dv : Has empty v u) (d : Has (put g x u) e t) :
    Has g (subst x v e) t := by
  induction e generalizing g t with
  | var y =>
    cases d with | var hy => grind [subst, put, Has.var, weakening dv incl_empty]
  | abs y s b ih =>
    cases d with | abs d =>
    by_cases hxy : x = y
    · subst hxy; rw [put_shadow] at d; simpa [subst] using d.abs
    · simpa [subst, hxy] using (ih (put_permute hxy ▸ d)).abs
  | app f a hf ha => cases d with | app df da => exact .app (hf df) (ha da)
  | tru => cases d; exact .tru
  | fls => cases d; exact .fls
  | ite c a b hc ha hb => cases d with | ite dc da db => exact .ite (hc dc) (ha da) (hb db)

/-- A step keeps the type -/
theorem preservation {e e' t} (d : Has empty e t) (h : step e = some e') : Has empty e' t := by
  induction e generalizing e' t with
  | app f a hf ha =>
    cases d with | app df da =>
    simp only [step] at h
    split at h <;> split at h <;> (try split at h) <;> try grind [Has.app]
    cases df with | abs d => cases h; exact substitution da d
  | ite c a b hc =>
    cases d with | ite dc da db =>
    cases c <;> grind [step, Has.ite]
  | _ => simp [step] at h

/-- A closed term with a type is a value or has a step -/
theorem progress {e t} (d : Has empty e t) : value e ∨ step e ≠ none := by
  induction e generalizing t with
  | app f a hf ha =>
    cases d with | app df da =>
    have := hf df; have := ha da
    cases f <;> try grind [step, value]
    all_goals cases df
  | ite c a b hc =>
    cases d with | ite dc da db =>
    have := hc dc
    cases c <;> try grind [step, value]
    cases dc
  | var => cases d; simp_all [empty]
  | _ => simp [value]
