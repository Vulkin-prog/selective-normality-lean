module

public import SelectiveNormality.Exact
public import Mathlib.Data.Nat.Squarefree

/-! # Cancelling repeated readings before counting the certificate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {m n p c : ℕ} {l : Label} {C : Finset Label}

/-- Toggle one observation, keeping a genuine set of distinct labels. -/
def toggle (l : Label) (C : Finset Label) := if l∈C then C.erase l else insert l C

theorem square_cancel (hc : 0<c) (h : IsSquare (c^2*n)) : IsSquare n := by
  by_cases hn : n=0
  · exact hn.symm ▸ IsSquare.zero
  rw [Nat.isSquare_iff_even_factorization] at h ⊢
  intro p hp
  exact (allowed_mul (by positivity) (Nat.pos_of_ne_zero hn)
    (allowed_square (fun _ => True) c)).mp (fun q hq _ => h q hq) p hp trivial

theorem toggle_le (l : Label) (C : Finset Label) : #(toggle l C) ≤ #C+1 := by
  unfold toggle
  split
  · exact card_erase_le.trans (by omega)
  · exact card_insert_le _ _

theorem toggle_mem (l : Label) (C : Finset Label) {a : Label} (h : a∈toggle l C) :
    a=l ∨ a∈C := by
  unfold toggle at h
  split at h
  · exact .inr (mem_of_mem_erase h)
  · exact mem_insert.mp h

/-- A reading of pc replaces the current prime p by c in a single step. -/
theorem toggle_valid (hl : Valid l) (hv : reading l=p*c) (hc : 0<c) (h : Cert (c*n) C) :
    Cert (p*n) (toggle l C) := by
  constructor
  · intro a ha
    rcases toggle_mem l C ha with rfl|h'
    · exact hl
    · exact h.1 a h'
  · have hsq := h.2
    unfold readings at hsq
    unfold toggle readings
    split
    · rename_i hj
      apply square_cancel hc
      rw [← mul_prod_erase C reading hj,hv] at hsq
      convert hsq using 1
      ring
    · rename_i hj
      rw [prod_insert hj,hv]
      convert (IsSquare.sq p).mul hsq using 1
      ring

/-- No protected label can contribute a prime in the common inert class. -/
theorem clean (h : Valid l) (hp : p.Prime) (hd : p ∣ reading l) : ¬ fifth p := by
  exact fun hf => avoids h.2.1 h.2.2 hd ((triple_iff hp).mpr hf)

/-- Necessity, with no upper bound on height or number of labels. -/
theorem necessary (hm : 0<m) (h : Cert m C) : Allowed fifth m := by
  have ha : Allowed fifth (readings C) := by
    refine allowed_of_avoids fun p hp hd => ?_
    obtain ⟨l,hl,hl'⟩ := (hp.prime.dvd_finsetProd_iff reading).mp hd
    exact clean (h.1 l hl) hp hl'
  have hr : 0 < readings C := prod_pos (fun l hl => (h.1 l hl).2.2)
  apply (allowed_mul hr hm ha).mp
  rw [mul_comm]
  exact fun p hp _ => Nat.isSquare_iff_even_factorization.mp h.2 p hp

theorem square_reduce {d : ℕ} (h : Cert m C) : Cert (d^2*m) C := by
  exact ⟨h.1, by rw [mul_assoc];exact (IsSquare.sq d).mul h.2⟩

theorem shrink (h : Short m C) (hm : m≤n) : Short n C := by
  refine ⟨h.1.trans (by omega),fun l hl => (h.2 l hl).trans ?_⟩
  omega

/-- Length and height estimates for a nontrivial step. -/
theorem short_toggle (h : Short m C) (hm : 4*m≤n)
    (hh : 2*l.1<n) : Short n (toggle l C) := by
  constructor
  · calc
      _ ≤ (4:ℕ)^(#C+1) := Nat.pow_le_pow_right (by decide) (toggle_le l C)
      _ ≤ 2*n := by rw [pow_succ]; have := h.1;omega
  · intro a ha
    rcases toggle_mem l C ha with rfl|ht
    · omega
    · exact (shrink h (by omega : m≤n)).2 a ht

end
end SelectiveNormality
end
