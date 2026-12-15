module

public import SelectiveNormality.Peak
public import Mathlib.Data.Nat.Prime.Factorial

/-! # A finite lower bound with an explicit prime count error -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {d : ℤ} {N K n : ℕ}

/-- Any prime list containing all factors gives the same logarithmic identity. -/
theorem log_on (hn : 0<n) (P : Finset ℕ) (hp : ∀ p∈P,Nat.Prime p)
    (h : n.primeFactors⊆P) :
    log n = ∑ p∈P,(n.factorization p:ℝ)*log p := by
  have he := congrArg (fun m : ℕ => log (m:ℝ)) (Nat.prod_primeFactors_pow_factorization hn.ne')
  rw [Nat.cast_prod,log_prod (fun p h => Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Nat.pos_of_mem_primeFactors h).ne'))] at he
  simp only [Nat.cast_pow,log_pow] at he
  refine he.trans (sum_subset h ?_)
  intro p ht hx
  have hx' : ¬p∣n := fun hd => hx ((Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hp _ ht,hd⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd hx']

theorem factorial_on (h : N≤K) :
    (∑ p∈K.primesLE,(N.factorial.factorization p:ℝ)*log p)= log N.factorial := by
  symm
  refine log_on (Nat.factorial_pos _) _ (fun _ hp => (Nat.mem_primesLE.mp hp).2) ?_
  intro p hp
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨((Nat.Prime.dvd_factorial hp').mp hd).trans h,hp'⟩

theorem lower_value (hd : d∈original) (N : ℕ) :
    2*log N.factorial ≤ ∑ i∈range N,log (value d i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := (value_bounds hd (Nat.lt_succ_self n)).1
    have h' := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h)
    rw [Nat.cast_pow,log_pow] at h'
    rw [sum_range_succ,Nat.factorial_succ,Nat.cast_mul,
      log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero _)]
    norm_num only [Nat.cast_ofNat] at h'
    linarith

theorem upper_value (hd : d∈original) (K N : ℕ) :
    (∑ i∈range N,log (value d i)) ≤
      (∑ p∈K.primesLE, ∑ i∈range N, ((value d i).factorization p:ℝ)*log p) +
      #(giants d N K 0)*log (high N) := by
  rw [sum_comm (s:=K.primesLE)]
  have h : (giants d N K 0)⊆range N := filter_subset _ _
  have he : (#(giants d N K 0):ℝ)*log (high N) =
      ∑ i∈range N,if i∈giants d N K 0 then log (high N) else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr h,sum_const,nsmul_eq_mul]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := value_pos hd i
  split
  · exact le_add_of_nonneg_of_le
      (sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))
      (log_le_log (by positivity) (by exact_mod_cast (value_bounds hd (mem_range.mp hi)).2))
  · rename_i hn
    rw [add_zero]
    refine (log_on hh _ (fun _ hp => (Nat.mem_primesLE.mp hp).2) ?_).le
    intro p hp
    refine Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primeFactors hp⟩
    exact le_of_not_gt fun hx => hn (mem_filter.mpr ⟨hi,Nat.zero_le _,p,hp,hx⟩)

theorem small_contribution (hd : d∈original) (hn : 0<N) (h : N≤K) :
    (∑ p∈K.primesLE, ∑ i∈range N, ((value d i).factorization p:ℝ)*log p) +
    2*reserve d N ≤ 2*log N.factorial+2*#K.primesLE*log (high N) := by
  have hsub : missing d N⊆K.primesLE := by
    intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hl.trans h,hp'⟩
  have ha : reserve d N = ∑ p∈K.primesLE,
      if p∈missing d N then (N.factorial.factorization p:ℝ)*log p else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hsub];rfl
  rw [ha,mul_sum,← sum_add_distrib,← factorial_on h,mul_sum]
  have he : 2*(#K.primesLE:ℝ)*log (high N) = ∑ _p∈K.primesLE, 2*log (high N) := by
    rw [sum_const,nsmul_eq_mul];ring
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  · rename_i hmis
    have hz (i : ℕ) : (value d i).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdv
      have hi := value_pos hd i
      unfold value trace at hdv hi
      exact (mem_filter.mp hmis).2 (splits (by omega : 0<((↑(i+2):ℤ)^2-d)) hdv)
    simp_rw [hz,Nat.cast_zero,zero_mul,sum_const_zero,zero_add]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (log_natCast_nonneg _))
  · rw [mul_zero,add_zero,← mul_assoc]
    exact peak hd hn (Nat.mem_primesLE.mp hp).2

/-- No limiting estimates enter this bound. The factorial on both sides cancels exactly. -/
theorem balance (hd : d∈original) (hn : 0<N) (h : N≤K) :
    2*reserve d N ≤ ((#(giants d N K 0):ℝ)+2*#K.primesLE)*log (high N) := by
  linarith [lower_value hd N, upper_value hd K N, small_contribution hd hn h]

end
end SelectiveNormality
end
