module

public import SelectiveNormality.Thinning

/-! # Root-weighted streams and summable losses -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {j : ℕ} {Y D : ℝ}

/-- Discrepancy of a union of root classes, sorted independently. The rank offsets
need not agree, and each class may contribute a different number of terms. -/
theorem root_class_error (hj : 0<j) (hy : 0<Y) (C : Finset ℕ) (r n : ℕ → ℕ)
    (q : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ)
    (hq : ∀ c∈C, Monotone (q c)) (hl : ∀ c∈C, Y≤q c 0)
    (hr : ∀ c∈C, 0≤ρ c ∧ ρ c≤D) :
    |∑ c∈C, ∑ i∈range (n c), ρ c / q c i *
      ((if j ∣ r c+i+1 then (1:ℝ) else 0)-1/j)| ≤ (#C*D/Y)*((j-1:ℝ)/j) := by
  have ht (c : ℕ) (hc : c∈C) (i : ℕ) : 0<q c i :=
    hy.trans_le ((hl c hc).trans (hq c hc (Nat.zero_le i)))
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _c ∈ C, D/Y*((j-1:ℝ)/j) := by
        apply sum_le_sum
        intro c hc
        have h := (hr c hc).1
        have h1 : (1:ℝ)≤j := by exact_mod_cast hj
        refine (rank_error hj (r c) (n c) (fun i => ρ c/q c i)
          (fun i => div_nonneg h (ht c hc i).le) ?_).trans ?_
        · intro a b hab
          exact div_le_div_of_nonneg_left h (ht c hc a) (hq c hc hab)
        · exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (hr c hc).2 (ht c hc 0).le).trans
            (div_le_div_of_nonneg_left (h.trans (hr c hc).2) hy (hl c hc))) (div_nonneg (by linarith) (by positivity))
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The second threshold alone gives the absolute summable majorant, with one bit to spare. -/
theorem class_budget (hj : 0<j) (hy : 0<Y) (hd : 0≤D) (C : ℕ)
    (h : 2^(j+2)*C*D ≤ Y) :
    (C*D/Y)*((j-1:ℝ)/j) ≤ (1/2:ℝ)^(j+2) := by
  refine (mul_le_of_le_one_right (by positivity : 0≤(C:ℝ)*D/Y)
    (show (j-1:ℝ)/j ≤ 1 by rw [div_le_iff₀ (by positivity : (0:ℝ)<j)];linarith)).trans ?_
  rw [div_pow,one_pow,div_le_div_iff₀ hy (by positivity)]
  linarith

/-- Summable for any degree and class growth satisfying the single product threshold. -/
theorem class_summable (C : ℕ → ℕ) (D Y : ℕ → ℝ)
    (hy : ∀ j, 0<Y j) (hd : ∀ j, 0≤D j) (h : ∀ j, 2^(j+2)*C j*D j ≤ Y j) :
    Summable (fun j => (C j*D j/Y j)*((j-1:ℝ)/j)) := by
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num))
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · simp
    have h1 : (1:ℝ)≤j := by exact_mod_cast hj
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (hd j)) (hy j).le)
      (div_nonneg (by linarith) (by positivity))
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · simp
    exact (class_budget hj (hy j) (hd j) _ (h j)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- A one-sided density estimate holds without a lower threshold on the number of primes. -/
theorem retained_count (C : Finset ℕ) (n : ℕ → ℕ) :
    j*(∑ c∈C, #( (range (n c)).filter fun i => j∣i+1)) ≤ ∑ c∈C, n c := by
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  have he (m : ℕ) : #((range m).filter fun i => j∣i+1)=m/j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [range_add_one,Nat.succ_div,filter_insert]
      split <;> simp_all
  rw [he]
  exact Nat.mul_div_le _ _

end
end SelectiveNormality
end
