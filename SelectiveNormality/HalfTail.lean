module

public import SelectiveNormality.Tail

/-! # The original summability criterion implies the counting hypothesis -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Reciprocal square-root weight extended by zero to the complement. -/
def halfCost (C : Set ℕ) (p : ℕ) : ℝ := if p∈C then 1/√(p:ℝ) else 0

variable {C : Set ℕ}

theorem sqrt_high {N : ℕ} (hn : 0<N) : √(high N:ℝ) ≤ 3*N := by
  rw [sqrt_le_iff]
  have hx : (1:ℝ)≤N := by exact_mod_cast hn
  unfold high
  push_cast
  exact ⟨by positivity,by nlinarith⟩

/-- The class from Corollary 8.4 is included without any regularity hypothesis. -/
theorem half_implies_small (h : Summable (halfCost C)) : SmallAux C := by
  have hp (p : ℕ) : 0≤halfCost C p := by unfold halfCost; split <;> positivity
  intro δ hd
  obtain ⟨I,hI⟩ := (h.hasSum.eventually (lt_mem_nhds
    (show (∑' p,halfCost C p)-δ/6 < ∑' p,halfCost C p by linarith))).exists
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*#I/δ))] with N hn hc
  let H := hits C (high N)
  let F := H \ I
  have ht := h.sum_le_tsum (F ∪ I) (fun p _ => hp p)
  have he : Disjoint F I := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  rw [sum_union he] at ht
  change (∑' p,halfCost C p)-δ/6 < ∑ p∈I,halfCost C p at hI
  have hf : (∑ p∈F,halfCost C p) ≤ δ/6 := by linarith
  have hl (p : ℕ) (h : p∈F) : 1/(3*(N:ℝ)) ≤ halfCost C p := by
    obtain ⟨h1,h2⟩ := mem_filter.mp (mem_sdiff.mp h).1
    obtain ⟨ha,hb⟩ := mem_Ioc.mp h1
    rw [halfCost,ite_eq_left h2]
    exact one_div_le_one_div_of_le (by positivity)
      ((sqrt_le_sqrt (Nat.cast_le.mpr hb)).trans (sqrt_high hn))
  have hh := (sum_le_sum hl).trans hf
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hh
  have hx := (div_le_iff₀ hd).mp hc
  have hy : (#H:ℝ)≤(#F:ℝ)+#I := by exact_mod_cast
    (card_le_card_sdiff_add_card : #H≤#(H \ I)+#I)
  change (#H:ℝ)≤δ*N
  linarith

end
end SelectiveNormality
end
