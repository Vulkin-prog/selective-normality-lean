module

public import SelectiveNormality.Model

/-! # Exclusive classes modulo eight and the collective class modulo twenty-four -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {d : ℤ} {p : ℕ}

theorem small_from_original (hd : d∈original) : d.natAbs ≤ 2 ∧ ¬IsSquare d := by
  simp only [original,mem_insert,mem_singleton] at hd
  refine ⟨by omega,?_⟩
  rintro ⟨x,hx⟩
  have hx₁ : x≤ -2 ∨ x= -1 ∨ x=0 ∨ x=1 ∨ 2≤x := by omega
  rcases hx₁ with g|g|g|g|g <;> rcases hd with h|h|h <;> nlinarith

theorem small_from_triple (hd : d∈triple) : d.natAbs ≤ 3 ∧ ¬IsSquare d := by
  simp only [triple,mem_insert,mem_singleton] at hd
  refine ⟨by omega,?_⟩
  rintro ⟨x,hx⟩
  have hx₁ : x≤ -2 ∨ x= -1 ∨ x=0 ∨ x=1 ∨ 2≤x := by omega
  rcases hx₁ with g|g|g|g|g <;> rcases hd with h|h|h <;> nlinarith

/-- The protected pair determines exactly one exclusive class. -/
theorem exclusive_iff (hp : p.Prime) (hd : d∈original) :
    Inert (original.erase d) p ↔ p%8=exclusive d := by
  by_cases h2 : p=2
  · subst p
    simp only [original,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> simp [Inert,original,exclusive,erase_insert_of_ne]
    decide
  have : Fact p.Prime := ⟨hp⟩
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr h2
  simp only [original,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl <;>
    simp [Inert, original, exclusive,erase_insert_of_ne,ZMod.exists_sq_eq_neg_one_iff,
      ZMod.exists_sq_eq_neg_two_iff h2,ZMod.exists_sq_eq_two_iff h2] <;> omega

/-- All three original traces together determine every sign. -/
theorem original_rigid (hp : p.Prime) : ¬Inert original p := by
  intro h
  have h' (d : ℤ) (hd : d ∈ original) := (exclusive_iff hp hd).mp
    (fun e he => h e (mem_of_mem_erase he))
  have a := h' (-1) (by simp [original])
  have b := h' 2 (by simp [original])
  simp [exclusive] at a b
  omega

theorem three_square (hp : p.Prime) (h : p%4=1) :
    IsSquare (3 : ZMod p) ↔ p%3≠2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.cast_ofNat, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q:=3) h (by decide)]
  rw [← ZMod.natCast_mod p 3]
  have := Nat.mod_lt p (by decide : 0<3)
  have hn : ¬IsSquare (2 : ZMod 3) := by
    rw [show (2:ZMod 3) = -1 by decide, ZMod.exists_sq_eq_neg_one_iff]
    decide
  interval_cases p%3 <;> simp [hn]

/-- Quadratic reciprocity detects the common inert class without character tables. -/
theorem triple_iff (hp : p.Prime) : Inert triple p ↔ fifth p := by
  by_cases h2 : p=2
  · subst p
    simp [Inert,triple,fifth]
    decide
  have : Fact p.Prime := ⟨hp⟩
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr h2
  simp [Inert,triple,fifth,ZMod.exists_sq_eq_neg_two_iff h2,ZMod.exists_sq_eq_two_iff h2]
  by_cases h : p%4=1
  · rw [three_square hp h]
    omega
  · omega

/-- Every free prime of the collective example is inert for the fourth form. -/
theorem fourth_inert (hp : p.Prime) (hf : fifth p) : ¬ IsSquare ((-3 : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hf' := (triple_iff hp).mpr hf 3 (by simp [triple])
  unfold fifth at hf
  have hs : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  intro h
  apply hf'
  simpa using hs.mul h

end
end SelectiveNormality
end
