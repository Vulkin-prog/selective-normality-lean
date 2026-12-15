module

public import SelectiveNormality.HalfTail

/-! # Truncating a mask outside the reservoir -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {A C D : Set ℕ} {d : ℤ} {N T : ℕ} {f : ℕ → ℤ}

theorem no_touch {B : Set ℕ} (hs : B⊆A) (n : ℕ) (h : ∀ p∈A, p∣n → p∈B) :
    mask B f n=mask A f n := by
  unfold mask flip
  congr 1
  refine prod_subset (fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,hs (mem_filter.mp hp).2⟩) ?_
  intro q hq hn
  obtain ⟨hm,ha⟩ := mem_filter.mp hq
  have ht : ¬q∣n := fun he => hn (mem_filter.mpr ⟨hm,h q ha he⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd ht,pow_zero]

theorem sign_bound (hf : Signs f) (n : ℕ) : |(f n:ℝ)|≤1 := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h,hf.1]
  rcases hf.2.1 n h with he|he <;> simp [he]

theorem mean_change {g : ℕ → ℤ} (hf : Signs f) (hg : Signs g)
    (I : Finset ℕ) (h : ∀ i<N, i∉I → f (value d i)=g (value d i)) :
    |avg d f N-avg d g N|≤2*#I/N := by
  unfold avg
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i∈range N, if i∈I then (2:ℝ) else 0 := by
      apply sum_le_sum
      intro i hi
      split
      · exact (abs_sub _ _).trans (by linarith [sign_bound hf (value d i),sign_bound hg (value d i)])
      · rw [h i (mem_range.mp hi) ‹i∉I›]; simp
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (card_le_card fun _ hx => (mem_filter.mp hx).2)) (by norm_num)

theorem truncate (hd : d∈original) (hf : Signs f) (hc : Harmless C) (ha : A⊆D∪C)
    {δ : ℝ} (hed : 0<δ) :
    ∃ B : Set ℕ, FiniteOutside D B ∧
      ∀ᶠ N : ℕ in atTop, |avg d (mask B f) N-avg d (mask A f) N| ≤ δ := by
  obtain ⟨T,hT⟩ := hc.2.1 (δ/8) (by positivity)
  let B : Set ℕ := {p | p∈A ∧ (p∈D ∨ p≤T)}
  refine ⟨B,⟨T,fun _ h hh => h.2.resolve_right hh.not_ge⟩,?_⟩
  filter_upwards [hc.2.2 (δ/8) (by positivity),eventually_gt_atTop 0] with N hn hn'
  let P := (hits C (high N)).filter fun p => T<p
  let I := P.biUnion (touched d N)
  have hp (p : ℕ) (h : p∈P) : p∈C ∧ T<p :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hv : (#P:ℝ)≤δ/8*N := le_trans (Nat.cast_le.mpr (card_filter_le _ _)) hn
  have hu := union_cost hd N P (fun p h => hc.1 p (hp p h).1)
  have hm : 2*(#I:ℝ)/N≤δ := by
    rw [div_le_iff₀ (by positivity)]
    unfold I
    linarith [mul_le_mul_of_nonneg_left (hT P hp) (Nat.cast_nonneg (α:=ℝ) N)]
  refine (mean_change (mask_signs B hf) (mask_signs A hf) I ?_).trans hm
  intro i hi he
  apply no_touch (B:=B) (A:=A) (fun _ h => h.1)
  intro p hp' hh
  refine ⟨hp',or_iff_not_imp_left.mpr fun h => le_of_not_gt fun hb => he ?_⟩
  have hu' : p≤high N := (Nat.le_of_dvd (value_pos hd i) hh).trans (value_bounds hd hi).2
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu'⟩,
    (ha hp').resolve_left h⟩,hb⟩,mem_filter.mpr ⟨mem_range.mpr hi,hh⟩⟩

end
end SelectiveNormality
end
