/-! The simply typed lambda calculus: the language of the other files. See `stlc.py`. -/

inductive Ty
  | bool
  | arrow (dom cod : Ty)
  deriving DecidableEq

inductive Term
  | var (x : String)
  | abs (x : String) (t : Ty) (b : Term)
  | app (f a : Term)
  | tru
  | fls
  | ite (c a b : Term)

namespace Term

def value : Term → Bool
  | abs .. | tru | fls => true
  | _ => false

/-- `e` with the closed term `v` for `x` -/
def subst (x : String) (v : Term) : Term → Term
  | var y => if x = y then v else var y
  | abs y t b => if x = y then abs y t b else abs y t (subst x v b)
  | app f a => app (subst x v f) (subst x v a)
  | ite c a b => ite (subst x v c) (subst x v a) (subst x v b)
  | e => e

/-- The term after one step, or none -/
def step : Term → Option Term
  | app f a =>
    if ¬ value f then (match step f with | some f' => some (app f' a) | none => none)
    else if ¬ value a then (match step a with | some a' => some (app f a') | none => none)
    else match f with
      | abs x _ b => some (subst x a b)
      | _ => none
  | ite tru a _ => some a
  | ite fls _ b => some b
  | ite c a b => match step c with | some c' => some (ite c' a b) | none => none
  | _ => none

end Term

/-! Contexts -/

abbrev Ctx := String → Option Ty

def empty : Ctx := fun _ => none

def put (g : Ctx) (x : String) (t : Ty) : Ctx := fun y => if x = y then some t else g y

def incl (g h : Ctx) : Prop := ∀ x, g x ≠ none → h x = g x

theorem incl_put {g h x t} (H : incl g h) : incl (put g x t) (put h x t) := by
  grind [incl, put]

theorem incl_empty {h} : incl empty h := by simp [incl, empty]

theorem put_shadow {g x t u} : put (put g x t) x u = put g x u := by grind [put]

theorem put_permute {g x y t u} (H : x ≠ y) : put (put g x t) y u = put (put g y u) x t := by
  grind [put]
