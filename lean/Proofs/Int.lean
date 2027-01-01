import Statements

/-!
Lean proofs of the theorems in `src/kdrag/int.py`.
The statements are written out for the reader. `Check.lean` compares them with the printed ones.
-/

namespace kdrag.int

/-! Induction -/

theorem induct_nat_ax (P : Int → Bool) (h0 : P 0) (h : ∀ n : Int, n ≥ 0 → P n → P (n + 1))
    (x : Int) (hx : x ≥ 0) : P x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  induction n with
  | zero => exact h0
  | succ n ih => exact h n (by omega) (ih (by omega))

theorem induct2_pair (P : Int → Bool) (t : Int) (ht : t ≥ 0) (h0 : P 0) (h1 : P 1)
    (h : ∀ t : Int, t ≥ 0 → P t → P (t + 1) → P (t + 2)) : P t ∧ P (t + 1) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    have ⟨a, b⟩ := ih (by omega)
    exact ⟨b, by simpa [Int.add_assoc] using h n (by omega) a b⟩

theorem induct2 (P : Int → Bool) (t : Int) (ht : t ≥ 0) (h0 : P 0) (h1 : P 1)
    (h : ∀ t : Int, t ≥ 0 → P t → P (t + 1) → P (t + 2)) : P t :=
  (induct2_pair P t ht h0 h1 h).1

/-! Arithmetic -/

theorem add_comm (n m : Int) : n + m = m + n := by omega
theorem add_assoc (n m k : Int) : n + (m + k) = n + m + k := by omega
theorem add_zero (n : Int) : n + 0 = n := by omega
theorem add_inv (n : Int) : n + -n = 0 := by omega
theorem add_monotone (n m k : Int) (h : n ≤ m) : n + k ≤ m + k := by omega
theorem mul_comm (n m : Int) : n * m = m * n := by grind
theorem mul_assoc (n m k : Int) : n * (m * k) = n * m * k := by grind
theorem mul_one (n : Int) : n * 1 = n := by omega
theorem mul_zero (n : Int) : n * 0 = 0 := by omega
theorem mul_monotone (n m k : Int) (h : n ≤ m) (hk : k ≥ 0) : n * k ≤ m * k :=
  Int.mul_le_mul_of_nonneg_right h hk
theorem le_refl (n : Int) : n ≤ n := by omega
theorem le_trans (n m k : Int) (h : n ≤ m) (h' : m ≤ k) : n ≤ k := by omega
theorem lt_trans (n m k : Int) (h : n < m) (h' : m < k) : n < k := by omega
theorem lt_total (n m : Int) : n < m ∨ n = m ∨ m < n := by omega
theorem distrib_left (n m k : Int) : n * (m + k) = n * m + n * k := by grind
theorem distrib_right (n m k : Int) : (m + k) * n = m * n + k * n := by grind

/-! Choice -/

theorem choose_ax (P : Int → Bool) : (∃ n, P n) ↔ P (choose P) := by
  constructor
  · intro h
    simpa [choose, h] using h.choose_spec
  · exact fun h => ⟨_, h⟩

/-! Primes, divisibility and factorial -/

theorem prime_gt_1 (n : Int) (h : prime n) : n > 1 := by
  simp only [prime, decide_eq_true_eq] at h
  exact h.1

theorem prime_nat (n : Int) (h : prime n) : n ≥ 0 := by
  have := prime_gt_1 n h
  omega

theorem dvd_imp_le (k n : Int) (h : dvd k n) (hn : n > 0) : k ≤ n := by
  simp only [dvd, decide_eq_true_eq] at h
  obtain ⟨p, rfl⟩ := h
  exact Int.le_of_dvd hn ⟨p, rfl⟩

theorem fact_ge_1 (n : Int) : fact n ≥ 1 := by
  induction n using fact.induct with
  | case1 n h => rw [fact, ite_eq_left h]; omega
  | case2 n h ih =>
    rw [fact, ite_eq_right h]
    exact Int.mul_le_mul (show 1 ≤ n by omega) ih (by omega) (by omega)

theorem dvd_fact (m n : Int) (hm : m ≥ 1) (h : m ≤ n) : dvd m (fact n) := by
  induction n using fact.induct with
  | case1 n hn => omega
  | case2 n hn ih =>
    rw [fact, ite_eq_right hn]
    simp only [dvd, decide_eq_true_eq] at ih ⊢
    by_cases e : m = n
    · exact ⟨fact (n - 1), by rw [e]⟩
    · obtain ⟨p, hp⟩ := ih (by omega)
      exact ⟨n * p, by grind⟩

/-! Bijections -/

theorem to_nat_pos (n : Int) : to_nat n ≥ 0 := by unfold to_nat; omega
theorem from_to_nat (n : Int) : from_nat (to_nat n) = n := by unfold from_nat to_nat; omega
theorem to_from_nat (n : Int) (h : n ≥ 0) : to_nat (from_nat n) = n := by
  unfold to_nat from_nat; omega

theorem natpair_pos (n m : Int) (hn : n ≥ 0) (hm : m ≥ 0) : natpair n m ≥ 0 := by
  have : (n + m) * (n + m + 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  unfold natpair; omega

theorem natpair_succ (n m : Int) : natpair n m + 1 = natpair (n - 1) (m + 1) := by
  unfold natpair
  rw [show n - 1 + (m + 1) = n + m by omega]
  omega

theorem natpair_zero_m (m : Int) : natpair 0 m + 1 = natpair (m + 1) 0 := by
  unfold natpair
  rw [show (m + 1 + 0) * (m + 1 + 0 + 1) = (0 + m) * (0 + m + 1) + 2 * (m + 1) by grind]
  omega

theorem natpair_unpair (k : Int) (hk : k ≥ 0) :
    natpair (natpair_to_tuple k)._0 (natpair_to_tuple k)._1 = k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  induction n with
  | zero => simp [natpair_to_tuple, natpair]
  | succ n ih =>
    have ih := ih (by omega)
    rw [natpair_to_tuple, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Int.natCast_add, Int.cast_ofNat_Int, Int.add_sub_cancel]
    split
    · next h => rw [h] at ih; grind [natpair_zero_m]
    · grind [natpair_succ]

end kdrag.int
