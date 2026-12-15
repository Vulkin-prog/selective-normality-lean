module

public import SelectiveNormality.ResidueField

/-! # Parity of polynomial valuations without any assumption on cancellation at poles -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Polynomial
variable {d : ℤ} {A B : ℚ[X]}

/-- A zero of a norm at the translated divisor forces both coordinates to vanish. -/
theorem common_factor (t : ℚ) (hd : d∈triple)
    (h : divisor t ∣ A^2-C (d:ℚ)*B^2) : divisor t ∣ A ∧ divisor t ∣ B := by
  have : Fact (¬IsSquare (-3:ℚ)) := ⟨negative⟩
  rw [at_zero] at h
  rw [at_zero,at_zero]
  simp only [map_sub,map_pow,map_mul,map_intCast,sub_eq_zero] at h
  by_cases hb : aeval (point t) B=0
  · rw [hb,zero_pow (by decide : 2≠0),mul_zero] at h
    exact ⟨by by_contra hn;exact (pow_ne_zero 2 hn) h,hb⟩
  · apply False.elim
    apply stays_nonsquare hd
    refine ⟨aeval (point t) A / aeval (point t) B,?_⟩
    rw [← sq,div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]

theorem ord_mul (t : ℚ) (hA : A≠0) (hB : B≠0) :
    multiplicity (divisor t) (A*B) =
    multiplicity (divisor t) A + multiplicity (divisor t) B := by
  exact multiplicity_mul (divisor_prime t) (FiniteMultiplicity.of_prime_left
    (divisor_prime t) (mul_ne_zero hA hB))

theorem ord_self (t : ℚ) : multiplicity (divisor t) (divisor t)=1 :=
  multiplicity_self (FiniteMultiplicity.of_prime_left (divisor_prime t) (divisor_prime t).ne_zero)

theorem square_order (t : ℚ) (A : ℚ[X]) : Even (multiplicity (divisor t) (A^2)) := by
  by_cases ha : A=0
  · simp [ha]
  rw [sq,ord_mul t ha ha]
  exact ⟨_,rfl⟩

/-- The parity statement also holds for a zero polynomial under the natural-number convention. -/
theorem norm_order (t : ℚ) (hd : d∈triple) (A B : ℚ[X]) :
    Even (multiplicity (divisor t) (A^2-C (d:ℚ)*B^2)) := by
  generalize hh : (A^2-C (d:ℚ)*B^2).natDegree=k
  induction k using Nat.strong_induction_on generalizing A B with
  | ind k ih =>
    by_cases hz : A^2-C (d:ℚ)*B^2=0
    · rw [hz,multiplicity_zero_right];exact Even.zero
    by_cases hdv : divisor t ∣ A^2-C (d:ℚ)*B^2
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := common_factor t hd hdv
      have hs : (divisor t*a)^2-C (d:ℚ)*(divisor t*b)^2=
          divisor t^2*(a^2-C (d:ℚ)*b^2) := by ring
      rw [hs] at hz hh ⊢
      have h1 := pow_ne_zero 2 (divisor_prime t).ne_zero
      have h2 := right_ne_zero_of_mul hz
      rw [natDegree_mul h1 h2,natDegree_pow,divisor_degree] at hh
      rw [ord_mul t h1 h2]
      exact (square_order t _).add (ih _ (by omega : (a^2-C (d:ℚ)*b^2).natDegree<k) a b rfl)
    · rw [multiplicity_eq_zero_of_not_dvd hdv]
      exact Even.zero

/-- A nonempty product of distinct rational shifts has order exactly one at each member. -/
theorem single_order (S : Finset ℚ) {t : ℚ} (ht : t∈S) :
    multiplicity (divisor t) (∏ s ∈ S, divisor s)=1 := by
  have h : ¬ divisor t ∣ ∏ s ∈ S.erase t,divisor s := by
    rw [(divisor_prime t).dvd_finsetProd_iff]
    exact fun ⟨s,hs,hd⟩ => separate (mem_erase.mp hs).1 hd
  have hn : (∏ s ∈ S.erase t,divisor s)≠0 := prod_ne_zero_iff.mpr fun s _ =>
    (divisor_prime s).ne_zero
  rw [← mul_prod_erase S divisor ht,ord_mul t (divisor_prime t).ne_zero hn,ord_self,
    multiplicity_eq_zero_of_not_dvd h,add_zero]

end
end SelectiveNormality
end
