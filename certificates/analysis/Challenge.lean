open Classical
set_option autoImplicit false
set_option linter.unusedVariables false

namespace KDrag

attribute [local instance] Lean.Grind.Ring.intCast

theorem «compact__exists_subseq_of_is_compact»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_analysis_is_subseq_index : (Int → Int) → Prop := fun v0 => (((v0 (0 : Int)) ≥ (0 : Int)) ∧ (∀ (v1 : Int), ((v1 ≥ (0 : Int)) → ((v0 v1) < (v0 (v1 + (1 : Int)))))))
    let k2_dommap : (Int → Int) → (Int → ℝ) → (Int → ℝ) := fun v0 v1 => (fun (v2 : Int) => (v1 (v0 v2)))
    let k4_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k3_has_lim : (Int → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : Int), (∀ (v4 : Int), ((v4 > v3) → ((k4_absR ((v0 v4) - v1)) < v2))))))
    let k0_analysis_is_compact : (ℝ → Prop) → Prop := fun v0 => (∀ (v1 : (Int → ℝ)), ((∀ (v2 : Int), ((v2 ≥ (0 : Int)) → (v0 (v1 v2)))) → (∃ (v2 : (Int → Int)) (v3 : ℝ), ((k1_analysis_is_subseq_index v2) ∧ (k3_has_lim (k2_dommap v2 v1) v3) ∧ (v0 v3)))))
    (∀ (v0 : (ℝ → Prop)) (v1 : (Int → ℝ)), ((k0_analysis_is_compact v0) → ((∀ (v2 : Int), ((v2 ≥ (0 : Int)) → (v0 (v1 v2)))) → (∃ (v2 : (Int → Int)) (v3 : ℝ), ((k1_analysis_is_subseq_index v2) ∧ (k3_has_lim (k2_dommap v2 v1) v3) ∧ (v0 v3)))))) := by sorry

theorem «cont__abs_neg»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    (∀ (v0 : ℝ), ((k0_absR (-v0)) = (k0_absR v0))) := by sorry

theorem «cont__abs_pos»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    (∀ (v0 : ℝ), ((k0_absR v0) ≥ (0 : ℝ))) := by sorry

theorem «cont__abs_pos_iff»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    (∀ (v0 : ℝ), (((k0_absR v0) > (0 : ℝ)) ↔ (v0 ≠ (0 : ℝ)))) := by sorry

theorem «cont__abs_triangle»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    (∀ (v0 : ℝ) (v1 : ℝ) (v2 : ℝ), ((k0_absR (v0 - v1)) ≤ ((k0_absR (v0 - v2)) + (k0_absR (v2 - v1))))) := by sorry

theorem «cont__cont_at_comp»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_cont_at : (ℝ → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v3 > (0 : ℝ)) ∧ (∀ (v4 : ℝ), (((k1_absR (v1 - v4)) < v3) → ((k1_absR ((v0 v1) - (v0 v4))) < v2)))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → ℝ)) (v2 : ℝ), ((k0_cont_at v0 v2) → ((k0_cont_at v1 (v0 v2)) → (k0_cont_at (fun (v3 : ℝ) => (v1 (v0 v3))) v2)))) := by sorry

theorem «cont__cont_at_update_of_has_lim_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    let k2_cont_at : (ℝ → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v3 > (0 : ℝ)) ∧ (∀ (v4 : ℝ), (((k1_absR (v1 - v4)) < v3) → ((k1_absR ((v0 v1) - (v0 v4))) < v2)))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ), ((k0_has_lim_at v0 v1 v2) → (k2_cont_at (fun (i0 : ℝ) => (if (i0 = v1) then v2 else (v0 i0))) v1))) := by sorry

theorem «cont__cont_on_mono»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k2_absR (v2 - v5)) < v4) → ((k2_absR ((v0 v2) - (v0 v5))) < v3))))))))
    let k0_analysis_cont_on : (ℝ → ℝ) → (ℝ → Prop) → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v1 v2) → (k1_analysis_cont_within_at v0 v1 v2)))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : (ℝ → Prop)), ((k0_analysis_cont_on v0 v1) → ((∀ (i0 : ℝ), ((v2 i0) → (v1 i0))) → (k0_analysis_cont_on v0 v2)))) := by sorry

theorem «cont__cont_within_at_mono»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k1_absR (v2 - v5)) < v4) → ((k1_absR ((v0 v2) - (v0 v5))) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : (ℝ → Prop)) (v3 : ℝ), ((k0_analysis_cont_within_at v0 v1 v3) → ((∀ (i0 : ℝ), ((v2 i0) → (v1 i0))) → (k0_analysis_cont_within_at v0 v2 v3)))) := by sorry

theorem «cont__cont_within_at_of_cont_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_cont_at : (ℝ → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v3 > (0 : ℝ)) ∧ (∀ (v4 : ℝ), (((k1_absR (v1 - v4)) < v3) → ((k1_absR ((v0 v1) - (v0 v4))) < v2)))))))
    let k2_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k1_absR (v2 - v5)) < v4) → ((k1_absR ((v0 v2) - (v0 v5))) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ), ((k0_cont_at v0 v2) → (k2_analysis_cont_within_at v0 v1 v2))) := by sorry

theorem «cont__exists_cont_within_at_radius»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k1_absR (v2 - v5)) < v4) → ((k1_absR ((v0 v2) - (v0 v5))) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ) (v3 : ℝ), ((k0_analysis_cont_within_at v0 v1 v2) → ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k1_absR (v2 - v5)) < v4) → ((k1_absR ((v0 v2) - (v0 v5))) < v3))))))))) := by sorry

theorem «cont__exists_limit_radius»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ) (v3 : ℝ), ((k0_has_lim_at v0 v1 v2) → (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))) := by sorry

theorem «cont__exists_pair_radius_of_cont_within_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k1_absR (v2 - v5)) < v4) → ((k1_absR ((v0 v2) - (v0 v5))) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ) (v3 : ℝ), ((k0_analysis_cont_within_at v0 v1 v2) → ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ) (v6 : ℝ), ((v1 v5) → ((v1 v6) → (((k1_absR (v5 - v2)) < v4) → (((k1_absR (v5 - v6)) < v4) → ((k1_absR ((v0 v5) - (v0 v6))) < v3))))))))))) := by sorry

theorem «cont__has_lim_at_congr»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → ℝ)) (v2 : ℝ) (v3 : ℝ), ((∀ (v4 : ℝ), ((v4 ≠ v2) → ((v0 v4) = (v1 v4)))) → ((k0_has_lim_at v0 v2 v3) → (k0_has_lim_at v1 v2 v3)))) := by sorry

theorem «cont__has_lim_at_const»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    (∀ (v0 : ℝ) (v1 : ℝ), (k0_has_lim_at (fun (v2 : ℝ) => v0) v1 v0)) := by sorry

theorem «cont__has_lim_at_id»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    (∀ (v0 : ℝ), (k0_has_lim_at (fun (v1 : ℝ) => v1) v0 v0)) := by sorry

theorem «cont__has_lim_at_of_cont_at_update»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_cont_at : (ℝ → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v3 > (0 : ℝ)) ∧ (∀ (v4 : ℝ), (((k1_absR (v1 - v4)) < v3) → ((k1_absR ((v0 v1) - (v0 v4))) < v2)))))))
    let k2_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ), ((k0_cont_at (fun (i0 : ℝ) => (if (i0 = v1) then v2 else (v0 i0))) v1) → (k2_has_lim_at v0 v1 v2))) := by sorry

theorem «cont__has_lim_at_unique»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ) (v3 : ℝ), ((k0_has_lim_at v0 v1 v2) → ((k0_has_lim_at v0 v1 v3) → (v2 = v3)))) := by sorry

theorem «cont__lim_def»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    let k3_choice : (ℝ → ℝ) → ℝ → ℝ := fun v0 v1 => Classical.epsilon (fun v2 => (k0_has_lim_at v0 v1 v2))
    let k2_analysis_lim : (ℝ → ℝ) → ℝ → ℝ := fun v0 v1 => (k3_choice v0 v1)
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ), ((k0_has_lim_at v0 v1 v2) → ((k2_analysis_lim v0 v1) = v2))) := by sorry

theorem «contraction__cont_at_of_is_cont»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_cont_at : (ℝ → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v3 > (0 : ℝ)) ∧ (∀ (v4 : ℝ), (((k2_absR (v1 - v4)) < v3) → ((k2_absR ((v0 v1) - (v0 v4))) < v2)))))))
    let k0_is_cont : (ℝ → ℝ) → Prop := fun v0 => (∀ (v1 : ℝ), (k1_cont_at v0 v1))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ), ((k0_is_cont v0) → (k1_cont_at v0 v1))) := by sorry

theorem «darboux_integral__is_partition_of_is_tagged_partition»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_is_tagged_partition : (Int → ℝ) → (Int → ℝ) → Int → ℝ → ℝ → Prop := fun v0 v1 v2 v3 v4 => ((v2 ≥ (0 : Int)) ∧ ((v0 (0 : Int)) = v3) ∧ ((v0 v2) = v4) ∧ (∀ (v5 : Int), ((v5 ≥ (0 : Int)) → ((v5 < v2) → (((v0 v5) ≤ (v1 v5)) ∧ ((v1 v5) ≤ (v0 (v5 + (1 : Int)))))))))
    let k1_analysis_is_partition : (Int → ℝ) → Int → ℝ → ℝ → Prop := fun v0 v1 v2 v3 => ((v1 ≥ (0 : Int)) ∧ ((v0 (0 : Int)) = v2) ∧ ((v0 v1) = v3) ∧ (∀ (v4 : Int), ((v4 ≥ (0 : Int)) → ((v4 < v1) → ((v0 v4) ≤ (v0 (v4 + (1 : Int))))))))
    (∀ (v0 : (Int → ℝ)) (v1 : (Int → ℝ)) (v2 : Int) (v3 : ℝ) (v4 : ℝ), ((k0_is_tagged_partition v0 v1 v2 v3 v4) → (k1_analysis_is_partition v0 v2 v3 v4))) := by sorry

theorem «deriv__cont_at_slope_of_has_deriv_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k2_absR (v5 - v1))) → (((k2_absR (v5 - v1)) < v4) → ((k2_absR ((v0 v5) - v2)) < v3))))))))
    let k0_has_deriv_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (k1_has_lim_at (fun (v3 : ℝ) => (if (v3 - v2) = (0 : ℝ) then (realDivZero ((v0 v3) - (v0 v2))) else (((v0 v3) - (v0 v2)) / (v3 - v2)))) v2 v1)
    let k3_cont_at : (ℝ → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v3 > (0 : ℝ)) ∧ (∀ (v4 : ℝ), (((k2_absR (v1 - v4)) < v3) → ((k2_absR ((v0 v1) - (v0 v4))) < v2)))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ), ((k0_has_deriv_at v0 v2 v1) → (k3_cont_at (fun (i0 : ℝ) => (if (i0 = v1) then v2 else ((fun (v3 : ℝ) => (if (v3 - v1) = (0 : ℝ) then (realDivZero ((v0 v3) - (v0 v1))) else (((v0 v3) - (v0 v1)) / (v3 - v1)))) i0))) v1))) := by sorry

theorem «deriv__has_deriv_at_const»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k2_absR (v5 - v1))) → (((k2_absR (v5 - v1)) < v4) → ((k2_absR ((v0 v5) - v2)) < v3))))))))
    let k0_has_deriv_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (k1_has_lim_at (fun (v3 : ℝ) => (if (v3 - v2) = (0 : ℝ) then (realDivZero ((v0 v3) - (v0 v2))) else (((v0 v3) - (v0 v2)) / (v3 - v2)))) v2 v1)
    (∀ (v0 : ℝ) (v1 : ℝ), (k0_has_deriv_at (fun (v2 : ℝ) => v0) (0 : ℝ) v1)) := by sorry

theorem «deriv__has_deriv_at_id»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k2_absR (v5 - v1))) → (((k2_absR (v5 - v1)) < v4) → ((k2_absR ((v0 v5) - v2)) < v3))))))))
    let k0_has_deriv_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (k1_has_lim_at (fun (v3 : ℝ) => (if (v3 - v2) = (0 : ℝ) then (realDivZero ((v0 v3) - (v0 v2))) else (((v0 v3) - (v0 v2)) / (v3 - v2)))) v2 v1)
    (∀ (v0 : ℝ), (k0_has_deriv_at (fun (v1 : ℝ) => v1) (1 : ℝ) v0)) := by sorry

theorem «deriv__has_deriv_at_unique»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k2_absR (v5 - v1))) → (((k2_absR (v5 - v1)) < v4) → ((k2_absR ((v0 v5) - v2)) < v3))))))))
    let k0_has_deriv_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (k1_has_lim_at (fun (v3 : ℝ) => (if (v3 - v2) = (0 : ℝ) then (realDivZero ((v0 v3) - (v0 v2))) else (((v0 v3) - (v0 v2)) / (v3 - v2)))) v2 v1)
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ) (v3 : ℝ), ((k0_has_deriv_at v0 v2 v1) → ((k0_has_deriv_at v0 v3 v1) → (v2 = v3)))) := by sorry

theorem «deriv__has_lim_at_of_cont_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_cont_at : (ℝ → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v3 > (0 : ℝ)) ∧ (∀ (v4 : ℝ), (((k1_absR (v1 - v4)) < v3) → ((k1_absR ((v0 v1) - (v0 v4))) < v2)))))))
    let k2_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k1_absR (v5 - v1))) → (((k1_absR (v5 - v1)) < v4) → ((k1_absR ((v0 v5) - v2)) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ), ((k0_cont_at v0 v1) → (k2_has_lim_at v0 v1 (v0 v1)))) := by sorry

theorem «deriv__quot_comp_eq»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → ℝ)) (v2 : ℝ) (v3 : ℝ) (v4 : ℝ) (v5 : ℝ), ((v5 ≠ v2) → (((fun (v6 : ℝ) => (if (v6 - v2) = (0 : ℝ) then (realDivZero (((fun (v7 : ℝ) => (v1 (v0 v7))) v6) - ((fun (v7 : ℝ) => (v1 (v0 v7))) v2))) else ((((fun (v7 : ℝ) => (v1 (v0 v7))) v6) - ((fun (v7 : ℝ) => (v1 (v0 v7))) v2)) / (v6 - v2)))) v5) = (((fun (i0 : ℝ) => (if (i0 = (v0 v2)) then v4 else ((fun (v6 : ℝ) => (if (v6 - (v0 v2)) = (0 : ℝ) then (realDivZero ((v1 v6) - (v1 (v0 v2)))) else (((v1 v6) - (v1 (v0 v2))) / (v6 - (v0 v2))))) i0))) (v0 v5)) * ((fun (i0 : ℝ) => (if (i0 = v2) then v3 else ((fun (v6 : ℝ) => (if (v6 - v2) = (0 : ℝ) then (realDivZero ((v0 v6) - (v0 v2))) else (((v0 v6) - (v0 v2)) / (v6 - v2)))) i0))) v5))))) := by sorry

theorem «deriv__sub_eq_slope_mul»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ) (v3 : ℝ), (((v0 v3) - (v0 v1)) = (((fun (i0 : ℝ) => (if (i0 = v1) then v2 else ((fun (v4 : ℝ) => (if (v4 - v1) = (0 : ℝ) then (realDivZero ((v0 v4) - (v0 v1))) else (((v0 v4) - (v0 v1)) / (v4 - v1)))) i0))) v3) * (v3 - v1)))) := by sorry

theorem «differentiable__deriv_at_eq»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k2_absR (v5 - v1))) → (((k2_absR (v5 - v1)) < v4) → ((k2_absR ((v0 v5) - v2)) < v3))))))))
    let k0_has_deriv_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (k1_has_lim_at (fun (v3 : ℝ) => (if (v3 - v2) = (0 : ℝ) then (realDivZero ((v0 v3) - (v0 v2))) else (((v0 v3) - (v0 v2)) / (v3 - v2)))) v2 v1)
    let k4_choice : (ℝ → ℝ) → ℝ → ℝ := fun v0 v1 => Classical.epsilon (fun v2 => (k0_has_deriv_at v0 v2 v1))
    let k3_analysis_deriv : (ℝ → ℝ) → (ℝ → ℝ) := fun v0 => (fun (v1 : ℝ) => (k4_choice v0 v1))
    (∀ (v0 : (ℝ → ℝ)) (v1 : ℝ) (v2 : ℝ), ((k0_has_deriv_at v0 v2 v1) → (((k3_analysis_deriv v0) v1) = v2))) := by sorry

theorem «funseries__cont_on_const»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k2_absR (v2 - v5)) < v4) → ((k2_absR ((v0 v2) - (v0 v5))) < v3))))))))
    let k0_analysis_cont_on : (ℝ → ℝ) → (ℝ → Prop) → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v1 v2) → (k1_analysis_cont_within_at v0 v1 v2)))
    (∀ (v0 : ℝ) (v1 : (ℝ → Prop)), (k0_analysis_cont_on (fun (v2 : ℝ) => v0) v1)) := by sorry

theorem «integral__is_fine_mono»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_is_fine : (ℝ → ℝ) → (Int → ℝ) → (Int → ℝ) → Int → Prop := fun v0 v1 v2 v3 => (∀ (v4 : Int), ((v4 ≥ (0 : Int)) → ((v4 < v3) → ((((v2 v4) - (v0 (v2 v4))) < (v1 v4)) ∧ ((v1 (v4 + (1 : Int))) < ((v2 v4) + (v0 (v2 v4))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → ℝ)) (v2 : (Int → ℝ)) (v3 : (Int → ℝ)) (v4 : Int), ((∀ (v5 : ℝ), ((v0 v5) ≤ (v1 v5))) → ((k0_is_fine v0 v2 v3 v4) → (k0_is_fine v1 v2 v3 v4)))) := by sorry

theorem «integral__le_of_is_lub_of_is_ub»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_RSet_is_ub : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v0 v2) → (v2 ≤ v1)))
    let k0_RSet_is_lub : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => ((k1_RSet_is_ub v0 v1) ∧ (∀ (v2 : ℝ), ((k1_RSet_is_ub v0 v2) → (v1 ≤ v2))))
    (∀ (v0 : (ℝ → Prop)) (v1 : ℝ) (v2 : ℝ), ((k0_RSet_is_lub v0 v1) → ((k1_RSet_is_ub v0 v2) → (v1 ≤ v2)))) := by sorry

theorem «lebesgue_criterion__oscillation_set_subset_discontinuity_set»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_analysis_alpha_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → ℝ → Prop := fun v0 v1 v2 v3 => (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ) (v6 : ℝ), ((v1 v5) → ((v1 v6) → (((k2_absR (v2 - v5)) < v4) → (((k2_absR (v2 - v6)) < v4) → ((k2_absR ((v0 v5) - (v0 v6))) < v3))))))))
    let k0_analysis_oscillation_set : (ℝ → ℝ) → (ℝ → Prop) → ℝ → (ℝ → Prop) := fun v0 v1 v2 => (fun (v3 : ℝ) => ((v1 v3) ∧ (¬ (k1_analysis_alpha_cont_within_at v0 v1 v3 v2))))
    let k4_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k2_absR (v2 - v5)) < v4) → ((k2_absR ((v0 v2) - (v0 v5))) < v3))))))))
    let k3_analysis_discontinuity_set : (ℝ → ℝ) → (ℝ → Prop) → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => ((v1 v2) ∧ (¬ (k4_analysis_cont_within_at v0 v1 v2))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ), ((v2 > (0 : ℝ)) → (∀ (i0 : ℝ), (((k0_analysis_oscillation_set v0 v1 v2) i0) → ((k3_analysis_discontinuity_set v0 v1) i0))))) := by sorry

theorem «lhopital__div_div_cancel»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    (∀ (v0 : ℝ) (v1 : ℝ) (v2 : ℝ), ((v2 ≠ (0 : ℝ)) → ((v1 ≠ (0 : ℝ)) → ((if (if v2 = (0 : ℝ) then (realDivZero v1) else (v1 / v2)) = (0 : ℝ) then (realDivZero (if v2 = (0 : ℝ) then (realDivZero v0) else (v0 / v2))) else ((if v2 = (0 : ℝ) then (realDivZero v0) else (v0 / v2)) / (if v2 = (0 : ℝ) then (realDivZero v1) else (v1 / v2)))) = (if v1 = (0 : ℝ) then (realDivZero v0) else (v0 / v1)))))) := by sorry

theorem «mvt__icc_subset_icc_iff»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_RSet_icc : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => ((v0 ≤ v2) ∧ (v2 ≤ v1)))
    (∀ (v0 : ℝ) (v1 : ℝ) (v2 : ℝ) (v3 : ℝ), ((v0 ≤ v1) → ((∀ (i0 : ℝ), (((k0_RSet_icc v0 v1) i0) → ((k0_RSet_icc v2 v3) i0))) ↔ ((v2 ≤ v0) ∧ (v1 ≤ v3))))) := by sorry

theorem «oscillation__alpha_cont_within_at_mono»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_analysis_alpha_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → ℝ → Prop := fun v0 v1 v2 v3 => (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ) (v6 : ℝ), ((v1 v5) → ((v1 v6) → (((k1_absR (v2 - v5)) < v4) → (((k1_absR (v2 - v6)) < v4) → ((k1_absR ((v0 v5) - (v0 v6))) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ) (v3 : ℝ) (v4 : ℝ), ((v3 ≤ v4) → ((k0_analysis_alpha_cont_within_at v0 v1 v2 v3) → (k0_analysis_alpha_cont_within_at v0 v1 v2 v4)))) := by sorry

theorem «oscillation__alpha_cont_within_at_of_cont_within_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k1_absR (v2 - v5)) < v4) → ((k1_absR ((v0 v2) - (v0 v5))) < v3))))))))
    let k2_analysis_alpha_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → ℝ → Prop := fun v0 v1 v2 v3 => (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ) (v6 : ℝ), ((v1 v5) → ((v1 v6) → (((k1_absR (v2 - v5)) < v4) → (((k1_absR (v2 - v6)) < v4) → ((k1_absR ((v0 v5) - (v0 v6))) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ) (v3 : ℝ), ((k0_analysis_cont_within_at v0 v1 v2) → ((v3 > (0 : ℝ)) → (k2_analysis_alpha_cont_within_at v0 v1 v2 v3)))) := by sorry

theorem «oscillation__cont_within_at_of_forall_alpha_cont_within_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_analysis_alpha_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → ℝ → Prop := fun v0 v1 v2 v3 => (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ) (v6 : ℝ), ((v1 v5) → ((v1 v6) → (((k1_absR (v2 - v5)) < v4) → (((k1_absR (v2 - v6)) < v4) → ((k1_absR ((v0 v5) - (v0 v6))) < v3))))))))
    let k2_analysis_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), ((v1 v5) → (((k1_absR (v2 - v5)) < v4) → ((k1_absR ((v0 v2) - (v0 v5))) < v3))))))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ), ((v1 v2) → ((∀ (v3 : ℝ), ((v3 > (0 : ℝ)) → (k0_analysis_alpha_cont_within_at v0 v1 v2 v3))) → (k2_analysis_cont_within_at v0 v1 v2)))) := by sorry

theorem «oscillation__oscillation_set_antitone»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_analysis_alpha_cont_within_at : (ℝ → ℝ) → (ℝ → Prop) → ℝ → ℝ → Prop := fun v0 v1 v2 v3 => (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ) (v6 : ℝ), ((v1 v5) → ((v1 v6) → (((k2_absR (v2 - v5)) < v4) → (((k2_absR (v2 - v6)) < v4) → ((k2_absR ((v0 v5) - (v0 v6))) < v3))))))))
    let k0_analysis_oscillation_set : (ℝ → ℝ) → (ℝ → Prop) → ℝ → (ℝ → Prop) := fun v0 v1 v2 => (fun (v3 : ℝ) => ((v1 v3) ∧ (¬ (k1_analysis_alpha_cont_within_at v0 v1 v3 v2))))
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ) (v3 : ℝ), ((v2 ≤ v3) → (∀ (i0 : ℝ), (((k0_analysis_oscillation_set v0 v1 v3) i0) → ((k0_analysis_oscillation_set v0 v1 v2) i0))))) := by sorry

theorem «power_series_derivative__deriv_coefficients_at»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_analysis_deriv_coefficients : (Int → ℝ) → (Int → ℝ) := fun v0 => (fun (v1 : Int) => ((((v1 + (1 : Int)) : Int) : ℝ) * (v0 (v1 + (1 : Int)))))
    (∀ (v0 : (Int → ℝ)) (v1 : Int), (((k0_analysis_deriv_coefficients v0) v1) = ((((v1 + (1 : Int)) : Int) : ℝ) * (v0 (v1 + (1 : Int)))))) := by sorry

theorem «rseq__div_decomp»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    (∀ (v0 : ℝ) (v1 : ℝ) (v2 : ℝ) (v3 : ℝ), (((v1 ≠ (0 : ℝ)) ∧ (v3 ≠ (0 : ℝ))) → (((if v1 = (0 : ℝ) then (realDivZero v0) else (v0 / v1)) + ((-1 : ℝ) * (if v3 = (0 : ℝ) then (realDivZero v2) else (v2 / v3)))) = ((if v1 = (0 : ℝ) then (realDivZero (v0 - v2)) else ((v0 - v2) / v1)) + (v2 * (if (v1 * v3) = (0 : ℝ) then (realDivZero (v3 - v1)) else ((v3 - v1) / (v1 * v3)))))))) := by sorry

theorem «rseq__eventually_and» :
    let k0_eventually : (Int → Prop) → Prop := fun v0 => (∃ (v1 : Int), (∀ (v2 : Int), ((v2 > v1) → (v0 v2))))
    (∀ (v0 : (Int → Prop)) (v1 : (Int → Prop)), ((k0_eventually v0) → ((k0_eventually v1) → (k0_eventually (fun (v2 : Int) => ((v0 v2) ∧ (v1 v2))))))) := by sorry

theorem «rseq__eventually_mono» :
    let k0_eventually : (Int → Prop) → Prop := fun v0 => (∃ (v1 : Int), (∀ (v2 : Int), ((v2 > v1) → (v0 v2))))
    (∀ (v0 : (Int → Prop)) (v1 : (Int → Prop)), ((k0_eventually v0) → ((∀ (v2 : Int), ((v0 v2) → (v1 v2))) → (k0_eventually v1)))) := by sorry

theorem «rseq__eventually_near»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim : (Int → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : Int), (∀ (v4 : Int), ((v4 > v3) → ((k1_absR ((v0 v4) - v1)) < v2))))))
    let k2_eventually : (Int → Prop) → Prop := fun v0 => (∃ (v1 : Int), (∀ (v2 : Int), ((v2 > v1) → (v0 v2))))
    (∀ (v0 : (Int → ℝ)) (v1 : ℝ) (v2 : ℝ), ((k0_has_lim v0 v1) → ((v2 > (0 : ℝ)) → (k2_eventually (fun (v3 : Int) => ((k1_absR ((v0 v3) - v1)) < v2)))))) := by sorry

theorem «rseq__has_lim_add»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim : (Int → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : Int), (∀ (v4 : Int), ((v4 > v3) → ((k1_absR ((v0 v4) - v1)) < v2))))))
    let k2__Array_Int_Real__add : (Int → ℝ) → (Int → ℝ) → (Int → ℝ) := fun v0 v1 => (fun (v2 : Int) => ((v0 v2) + (v1 v2)))
    (∀ (v0 : (Int → ℝ)) (v1 : (Int → ℝ)) (v2 : ℝ) (v3 : ℝ), ((k0_has_lim v0 v2) → ((k0_has_lim v1 v3) → (k0_has_lim (k2__Array_Int_Real__add v0 v1) (v2 + v3))))) := by sorry

theorem «rseq__has_lim_iff»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_has_lim : (Int → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : Int), (∀ (v4 : Int), ((v4 > v3) → ((k1_absR ((v0 v4) - v1)) < v2))))))
    let k2_eventually : (Int → Prop) → Prop := fun v0 => (∃ (v1 : Int), (∀ (v2 : Int), ((v2 > v1) → (v0 v2))))
    (∀ (v0 : (Int → ℝ)) (v1 : ℝ), ((k0_has_lim v0 v1) ↔ (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (k2_eventually (fun (v3 : Int) => ((k1_absR ((v0 v3) - v1)) < v2))))))) := by sorry

theorem «rseq__lim_defn»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k1_has_lim : (Int → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : Int), (∀ (v4 : Int), ((v4 > v3) → ((k2_absR ((v0 v4) - v1)) < v2))))))
    let k0_is_conv : (Int → ℝ) → Prop := fun v0 => (∃ (v1 : ℝ), (k1_has_lim v0 v1))
    let k4_choice : (Int → ℝ) → ℝ := fun v0 => Classical.epsilon (fun v1 => (k1_has_lim v0 v1))
    let k3_lim : (Int → ℝ) → ℝ := fun v0 => (k4_choice v0)
    (∀ (v0 : (Int → ℝ)), ((k0_is_conv v0) → (k1_has_lim v0 (k3_lim v0)))) := by sorry

theorem «series__abs_ext»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k0_rseq_abs : (Int → ℝ) → (Int → ℝ) := fun v0 => (fun (i0 : Int) => (k1_absR (v0 i0)))
    (∀ (v0 : (Int → ℝ)) (v1 : Int), (((k0_rseq_abs v0) v1) = (k1_absR (v0 v1)))) := by sorry

theorem «taylor__has_deriv_at_of_has_derivatives_through»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ]
    (realDivZero : ℝ → ℝ) :
    let k3_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k2_has_lim_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (∀ (v3 : ℝ), (((0 : ℝ) < v3) → (∃ (v4 : ℝ), ((v4 > (0 : ℝ)) ∧ (∀ (v5 : ℝ), (((0 : ℝ) < (k3_absR (v5 - v1))) → (((k3_absR (v5 - v1)) < v4) → ((k3_absR ((v0 v5) - v2)) < v3))))))))
    let k1_has_deriv_at : (ℝ → ℝ) → ℝ → ℝ → Prop := fun v0 v1 v2 => (k2_has_lim_at (fun (v3 : ℝ) => (if (v3 - v2) = (0 : ℝ) then (realDivZero ((v0 v3) - (v0 v2))) else (((v0 v3) - (v0 v2)) / (v3 - v2)))) v2 v1)
    let k0_analysis_has_derivatives_through : (Int → (ℝ → ℝ)) → (ℝ → Prop) → Int → Prop := fun v0 v1 v2 => (∀ (v3 : Int) (v4 : ℝ), ((v3 ≥ (0 : Int)) → ((v3 < v2) → ((v1 v4) → (k1_has_deriv_at (v0 v3) ((v0 (v3 + (1 : Int))) v4) v4)))))
    (∀ (v0 : (Int → (ℝ → ℝ))) (v1 : (ℝ → Prop)) (v2 : Int) (v3 : Int) (v4 : ℝ), ((k0_analysis_has_derivatives_through v0 v1 v2) → ((v3 ≥ (0 : Int)) → ((v3 < v2) → ((v1 v4) → (k1_has_deriv_at (v0 v3) ((v0 (v3 + (1 : Int))) v4) v4)))))) := by sorry

theorem «topology__eventually_mem_of_is_open»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_RSet_ball : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => (((v0 - v1) < v2) ∧ (v2 < (v0 + v1))))
    let k0_RSet_is_open : (ℝ → Prop) → Prop := fun v0 => (∀ (v1 : ℝ), ((v0 v1) → (∃ (v2 : ℝ), ((v2 > (0 : ℝ)) ∧ (∀ (i0 : ℝ), (((k1_RSet_ball v1 v2) i0) → (v0 i0)))))))
    let k3_absR : ℝ → ℝ := fun v0 => (if (v0 ≥ (0 : ℝ)) then v0 else (-v0))
    let k2_has_lim : (Int → ℝ) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : Int), (∀ (v4 : Int), ((v4 > v3) → ((k3_absR ((v0 v4) - v1)) < v2))))))
    let k4_eventually : (Int → Prop) → Prop := fun v0 => (∃ (v1 : Int), (∀ (v2 : Int), ((v2 > v1) → (v0 v2))))
    (∀ (v0 : (ℝ → Prop)) (v1 : (Int → ℝ)) (v2 : ℝ), ((k0_RSet_is_open v0) → ((v0 v2) → ((k2_has_lim v1 v2) → (k4_eventually (fun (v3 : Int) => (v0 (v1 v3)))))))) := by sorry

theorem «topology__is_closed_icc»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k0_RSet_icc : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => ((v0 ≤ v2) ∧ (v2 ≤ v1)))
    let k3_RSet_ball : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => (((v0 - v1) < v2) ∧ (v2 < (v0 + v1))))
    let k2_RSet_is_open : (ℝ → Prop) → Prop := fun v0 => (∀ (v1 : ℝ), ((v0 v1) → (∃ (v2 : ℝ), ((v2 > (0 : ℝ)) ∧ (∀ (i0 : ℝ), (((k3_RSet_ball v1 v2) i0) → (v0 i0)))))))
    let k1_RSet_is_closed : (ℝ → Prop) → Prop := fun v0 => (k2_RSet_is_open (fun (i0 : ℝ) => (¬ (v0 i0))))
    (∀ (v0 : ℝ) (v1 : ℝ), (k1_RSet_is_closed (k0_RSet_icc v0 v1))) := by sorry

theorem «topology__mem_closure_of_is_lub»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k1_RSet_is_ub : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v0 v2) → (v2 ≤ v1)))
    let k0_RSet_is_lub : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => ((k1_RSet_is_ub v0 v1) ∧ (∀ (v2 : ℝ), ((k1_RSet_is_ub v0 v2) → (v1 ≤ v2))))
    let k3_RSet_ball : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => (((v0 - v1) < v2) ∧ (v2 < (v0 + v1))))
    let k2_RSet_closure : (ℝ → Prop) → (ℝ → Prop) := fun v0 => (fun (v1 : ℝ) => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v0 v3) ∧ ((k3_RSet_ball v1 v2) v3))))))
    (∀ (v0 : (ℝ → Prop)) (v1 : ℝ), ((k0_RSet_is_lub v0 v1) → ((k2_RSet_closure v0) v1))) := by sorry

theorem «topology__mem_image_of_mem»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    (∀ (v0 : (ℝ → ℝ)) (v1 : (ℝ → Prop)) (v2 : ℝ), ((v1 v2) → ((fun (v3 : ℝ) => (∃ (v4 : ℝ), ((v1 v4) ∧ (v3 = (v0 v4))))) (v0 v2)))) := by sorry

theorem «topology__mem_of_is_glb_of_is_closed»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_RSet_ball : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => (((v0 - v1) < v2) ∧ (v2 < (v0 + v1))))
    let k1_RSet_is_open : (ℝ → Prop) → Prop := fun v0 => (∀ (v1 : ℝ), ((v0 v1) → (∃ (v2 : ℝ), ((v2 > (0 : ℝ)) ∧ (∀ (i0 : ℝ), (((k2_RSet_ball v1 v2) i0) → (v0 i0)))))))
    let k0_RSet_is_closed : (ℝ → Prop) → Prop := fun v0 => (k1_RSet_is_open (fun (i0 : ℝ) => (¬ (v0 i0))))
    let k4_RSet_is_lb : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v0 v2) → (v1 ≤ v2)))
    let k3_RSet_is_glb : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => ((k4_RSet_is_lb v0 v1) ∧ (∀ (v2 : ℝ), ((k4_RSet_is_lb v0 v2) → (v2 ≤ v1))))
    (∀ (v0 : (ℝ → Prop)) (v1 : ℝ), ((k0_RSet_is_closed v0) → ((k3_RSet_is_glb v0 v1) → (v0 v1)))) := by sorry

theorem «topology__mem_of_is_lub_of_is_closed»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_RSet_ball : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => (((v0 - v1) < v2) ∧ (v2 < (v0 + v1))))
    let k1_RSet_is_open : (ℝ → Prop) → Prop := fun v0 => (∀ (v1 : ℝ), ((v0 v1) → (∃ (v2 : ℝ), ((v2 > (0 : ℝ)) ∧ (∀ (i0 : ℝ), (((k2_RSet_ball v1 v2) i0) → (v0 i0)))))))
    let k0_RSet_is_closed : (ℝ → Prop) → Prop := fun v0 => (k1_RSet_is_open (fun (i0 : ℝ) => (¬ (v0 i0))))
    let k4_RSet_is_ub : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => (∀ (v2 : ℝ), ((v0 v2) → (v2 ≤ v1)))
    let k3_RSet_is_lub : (ℝ → Prop) → ℝ → Prop := fun v0 v1 => ((k4_RSet_is_ub v0 v1) ∧ (∀ (v2 : ℝ), ((k4_RSet_is_ub v0 v2) → (v1 ≤ v2))))
    (∀ (v0 : (ℝ → Prop)) (v1 : ℝ), ((k0_RSet_is_closed v0) → ((k3_RSet_is_lub v0 v1) → (v0 v1)))) := by sorry

theorem «topology__mem_of_mem_closure»
    (ℝ : Type) [Lean.Grind.Field ℝ] [LE ℝ] [LT ℝ] [Std.IsLinearOrder ℝ] [Std.LawfulOrderLT ℝ] [Lean.Grind.OrderedRing ℝ] [Nonempty ℝ] :
    let k2_RSet_ball : ℝ → ℝ → (ℝ → Prop) := fun v0 v1 => (fun (v2 : ℝ) => (((v0 - v1) < v2) ∧ (v2 < (v0 + v1))))
    let k1_RSet_is_open : (ℝ → Prop) → Prop := fun v0 => (∀ (v1 : ℝ), ((v0 v1) → (∃ (v2 : ℝ), ((v2 > (0 : ℝ)) ∧ (∀ (i0 : ℝ), (((k2_RSet_ball v1 v2) i0) → (v0 i0)))))))
    let k0_RSet_is_closed : (ℝ → Prop) → Prop := fun v0 => (k1_RSet_is_open (fun (i0 : ℝ) => (¬ (v0 i0))))
    let k3_RSet_closure : (ℝ → Prop) → (ℝ → Prop) := fun v0 => (fun (v1 : ℝ) => (∀ (v2 : ℝ), ((v2 > (0 : ℝ)) → (∃ (v3 : ℝ), ((v0 v3) ∧ ((k2_RSet_ball v1 v2) v3))))))
    (∀ (v0 : (ℝ → Prop)) (v1 : ℝ), ((k0_RSet_is_closed v0) → (((k3_RSet_closure v0) v1) → (v0 v1)))) := by sorry

end KDrag
