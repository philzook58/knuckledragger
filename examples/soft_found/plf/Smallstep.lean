/-! Small-step semantics of additions. See `smallstep.py`. -/

inductive Tm
  | num (n : Int)
  | plus (a b : Tm)

namespace Tm

def value : Tm → Prop
  | num _ => True
  | plus _ _ => False

def evaluate : Tm → Int
  | num n => n
  | plus a b => evaluate a + evaluate b

/-- `e ⟶ e'` -/
def step : Tm → Tm → Prop
  | plus (num m) (num n), num k => k = m + n
  | plus a b, plus a' b' => (step a a' ∧ b = b') ∨ (value a ∧ a = a' ∧ step b b')
  | _, _ => False

/-- A step keeps the value -/
theorem step_evaluate (e : Tm) : ∀ {e'}, step e e' → evaluate e = evaluate e' := by
  induction e with
  | num n => simp [step]
  | plus a b => intro e'; cases a <;> cases b <;> cases e' <;> grind [step, evaluate]

/-- A term is a value or has a step -/
theorem strong_progress (e : Tm) : value e ∨ ∃ e', step e e' := by
  induction e with
  | num n => exact .inl trivial
  | plus a b ha hb =>
    right
    match a, b, ha, hb with
    | num m, num n, _, _ => exact ⟨num (m + n), rfl⟩
    | num m, plus .., _, .inr ⟨b', h⟩ => exact ⟨plus (num m) b', .inr ⟨trivial, rfl, h⟩⟩
    | plus .., b, .inr ⟨a', h⟩, _ => exact ⟨plus a' b, .inl ⟨h, rfl⟩⟩

/-- A value has no step -/
theorem value_not_step {e e' : Tm} (h : step e e') : ¬ value e := by
  cases e <;> simp_all [step, value]

/-- There is only one step -/
theorem step_deterministic (e : Tm) : ∀ {e1 e2}, step e e1 → step e e2 → e1 = e2 := by
  induction e with
  | num n => simp [step]
  | plus a b ha hb =>
    intro e1 e2 h1 h2
    cases a <;> cases b <;> cases e1 <;> cases e2 <;> grind [step, value]

end Tm
