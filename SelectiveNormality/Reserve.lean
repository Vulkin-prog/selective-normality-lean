module

public import SelectiveNormality.Missing

/-! # The harmonic sum of unused divisors -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {d : ℤ} {p N : ℕ}

theorem lower_order (hp : p.Prime) (N : ℕ) : N/p≤N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b:=Nat.log p N+2) (by omega)]
  simpa using single_le_sum (f:=fun i => N/p^i) (fun _ _ => Nat.zero_le _)
    (show 1∈Ico 1 (Nat.log p N+2) by simp)

theorem floor_cut (N i p : ℕ) :
    p ≤ ⌊(N:ℝ)/((i+1:ℕ):ℝ)⌋₊ ↔ p*(i+1)≤N := by
  rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
  norm_cast

theorem unused_identity (d : ℤ) (N i : ℕ) :
    unusedTheta d (N/((i+1:ℕ):ℝ)) =
    ∑ p∈missing d N, if p*(i+1)≤N then log p else 0 := by
  rw [unusedTheta,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [missing,mem_filter,Nat.mem_primesLE,floor_cut]
  have : p≤p*(i+1) := by nlinarith
  grind

theorem harmonic_floor (hp : p.Prime) (N : ℕ) :
    (∑ i∈range N, if p*(i+1)≤N then log p else 0)=(↑(N/p):ℝ)*log p := by
  have h : (range N).filter (fun i => p*(i+1)≤N) = range (N/p) := by
    ext i
    simp only [mem_filter,mem_range]
    rw [mul_comm,← Nat.le_div_iff_mul_le hp.pos]
    have := Nat.div_le_self N p
    omega
  rw [← sum_filter,h,sum_const,card_range,nsmul_eq_mul]

theorem unpaid (d : ℤ) (N : ℕ) :
    (∑ i ∈ range N,unusedTheta d ((N:ℝ)/((i+1:ℕ):ℝ))) ≤ reserve d N := by
  simp_rw [unused_identity]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have hp' := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  rw [harmonic_floor hp']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lower_order hp' N) (log_natCast_nonneg _)

/-- At least half the logarithmic mass of a factorial is asymptotically unavailable. -/
theorem reserve_lower (hd : d∈original) {α : ℝ} (ha : 0≤α) (ha' : α<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ, 0<N → α*N*log N-N*C ≤ reserve d N := by
  obtain ⟨C,hc,h⟩ := unused_lower hd ha ha'
  refine ⟨C,hc,fun N hn => ?_⟩
  have hlog : log N≤(harmonic N:ℝ) :=
    le_trans (log_le_log (by positivity) (show (N:ℝ)≤↑(N+1:ℕ) by norm_cast;omega))
      (log_add_one_le_harmonic N)
  calc
    _ ≤ α*N*(harmonic N:ℝ)-N*C := by gcongr
    _ = ∑ i∈range N, (α*((N:ℝ)/((i+1:ℕ):ℝ))-C) := by
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,harmonic]
      push_cast
      simp_rw [div_eq_mul_inv,← mul_assoc]
      rw [mul_sum]
    _ ≤ reserve d N := le_trans (sum_le_sum fun i _ => h _ (by positivity)) (unpaid d N)

end
end SelectiveNormality
end
