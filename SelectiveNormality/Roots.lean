module

public import SelectiveNormality.Obstruction

/-! # Robustness from a tail sum and a counting error -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Indices in the trace prefix touched by one prime. -/
def touched (d : ℤ) (N p : ℕ) := (range N).filter fun i => p∣value d i

/-- Small tails in reciprocal weight, and sublinear counts at the height of the trace. -/
def Harmless (C : Set ℕ) :=
  (∀ p∈C, p.Prime) ∧
  (∀ δ : ℝ, 0<δ → ∃ T : ℕ, ∀ I : Finset ℕ, (∀ p∈I, p∈C ∧ T<p) → harmonicMass I ≤ δ) ∧
  ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop, (#(hits C (high N)):ℝ) ≤ δ*N

variable {d : ℤ} {N p i : ℕ}

theorem residue_root (hd : d∈original) (h : p∣value d i) :
    ((i:ZMod p)+2)^2=(d:ZMod p) := by
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hh : ((value d i:ℤ):ZMod p)=0 := by simpa
  rw [value_eq hd] at hh
  push_cast at hh
  exact sub_eq_zero.mp hh

theorem root_count (hd : d∈original) (N : ℕ) (hp : p.Prime) :
    #(touched d N p) ≤ (N/p+1)*2 := by
  let : Fact p.Prime := ⟨hp⟩
  rcases (touched d N p).eq_empty_or_nonempty with h|⟨k,hk⟩
  · simp [h]
  let z := (k:ZMod p)+2
  let I : Finset (ZMod p) := {z,-z}
  have hc : #I ≤ 2 := (card_insert_le _ _).trans (by simp)
  refine le_trans ?_ (Nat.mul_le_mul_left (N/p+1) hc)
  rw [← card_range (N/p+1),←card_product]
  apply card_le_card_of_injOn (fun i : ℕ => (i/p,(i:ZMod p)+2))
  · intro i hi
    obtain ⟨hm,ht⟩ := mem_filter.mp hi
    have he : ((i:ZMod p)+2)^2=z^2 := (residue_root hd ht).trans
      (residue_root hd (mem_filter.mp hk).2).symm
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hm).le)),by
      simpa [I] using sq_eq_sq_iff_eq_or_eq_neg.mp he⟩
  intro i _ j _ he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have hm : i%p=j%p := (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel hb)
  exact (Nat.div_add_mod i p).symm.trans (by rw [ha,hm,Nat.div_add_mod])

theorem union_cost (hd : d∈original) (N : ℕ) (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) :
    (#(P.biUnion (touched d N)):ℝ) ≤ 2*N*harmonicMass P+2*#P := by
  have ht : (#(P.biUnion (touched d N)):ℝ)≤∑ p∈P,(#(touched d N p):ℝ) :=
    by exact_mod_cast card_biUnion_le
  refine ht.trans ?_
  rw [harmonicMass,mul_sum,show 2*(#P:ℝ)=∑ _∈P,(2:ℝ) by simp [mul_comm],← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hp' := (hp p h).pos
  have hx : (↑(N/p):ℝ)*p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
  have hl : (#(touched d N p):ℝ)≤(↑(N/p)+1:ℝ)*2 := by exact_mod_cast root_count hd N (hp p h)
  apply hl.trans
  field_simp
  linarith

end
end SelectiveNormality
end
