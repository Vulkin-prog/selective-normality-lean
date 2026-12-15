module

public import SelectiveNormality.Growing

/-! # Sharp interval discrepancy without the prefix doubling loss -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {j : ℕ}

/-- One rank step, with the discrepancy carried as a remainder. -/
theorem rank_step (hj : 0<j) (r i : ℕ) :
    (if j ∣ r+i+1 then (1:ℝ) else 0) - 1/j =
      (((r%j:ℕ):ℝ)-((r+(i+1))%j:ℕ))/j-(((r%j:ℕ):ℝ)-((r+i)%j:ℕ))/j := by
  have hx : (j:ℝ)*↑((r+i)/j)+↑((r+i)%j)=↑(r+i) := by exact_mod_cast Nat.div_add_mod (r+i) j
  have hy : (j:ℝ)*↑((r+i+1)/j)+↑((r+i+1)%j)=↑(r+i+1) :=
    by exact_mod_cast Nat.div_add_mod (r+i+1) j
  rw [Nat.succ_div] at hy
  rw [← add_assoc]
  split <;> rename_i h <;> simp [h] at hy <;> push_cast at hx <;> field_simp <;> linarith

/-- Partial summation for nonnegative decreasing weights with the best possible constant. -/
theorem weighted_prefix (w f : ℕ → ℝ) (hw : ∀ i, 0≤w i) (ha : Antitone w)
    (hf : f 0=0) {D : ℝ} (hb : ∀ i, |f i|≤D) (n : ℕ) :
    |∑ i∈range n, w i*(f (i+1)-f i)| ≤ w 0*D := by
  have aux (k : ℕ) :
      |(∑ i∈range k, w i*(f (i+1)-f i))-w k*f k| ≤ (w 0-w k)*D := by
    induction k with
    | zero => simp [hf]
    | succ k ih =>
      rw [sum_range_succ,show ∀ a : ℝ, a+w k*(f (k+1)-f k)-w (k+1)*f (k+1) =
        a-w k*f k+(w k-w (k+1))*f (k+1) by intro a; ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (ha (Nat.le_succ k)))]
      linarith [mul_le_mul_of_nonneg_left (hb (k+1)) (sub_nonneg.mpr (ha (Nat.le_succ k)))]
  rw [← sub_add_cancel (∑ i∈range n, w i*(f (i+1)-f i)) (w n*f n)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (hw n)]
  linarith [aux n,mul_le_mul_of_nonneg_left (hb n) (hw n)]

/-- Offset r permits any subinterval of the block, with no factor of two. -/
theorem rank_error (hj : 0<j) (r n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    |∑ i∈range n, w i*((if j ∣ r+i+1 then (1:ℝ) else 0)-1/j)| ≤ w 0*((j-1:ℝ)/j) := by
  let f (i : ℕ) := (((r%j:ℕ):ℝ)-((r+i)%j:ℕ))/j
  simp_rw [rank_step hj r]
  refine weighted_prefix w f hw ha (by simp [f]) ?_ n
  intro i
  unfold f
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<j)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (by positivity)
  have h (k : ℕ) : (↑(k%j):ℝ)+1≤j := by exact_mod_cast Nat.mod_lt k hj
  constructor <;> linarith [h r,h (r+i),Nat.cast_nonneg (α:=ℝ) (r%j),
    Nat.cast_nonneg (α:=ℝ) ((r+i)%j)]

/-- Sharpness for constant weights on the first j-1 ranks. -/
theorem rank_sharp (hj : 0<j) :
    |∑ i∈range (j-1), ((if j ∣ i+1 then (1:ℝ) else 0)-1/j)| = (j-1:ℝ)/j := by
  have h (i : ℕ) (hi : i∈range (j-1)) : (if j ∣ i+1 then (1:ℝ) else 0)-1/j = -(1/j) := by
    have he := mem_range.mp hi
    rw [ite_eq_right (show ¬ j∣i+1 from fun h => by have := Nat.le_of_dvd (by omega) h; omega)]
    ring
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,mul_neg,abs_neg,
    abs_of_nonneg (by positivity),Nat.cast_sub hj,Nat.cast_one]
  ring

end
end SelectiveNormality
end
