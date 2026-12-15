module

public import SelectiveNormality.Dyadic

/-! # Divergence and finite computability of the sparse parent -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {a p : ℕ}

/-- Finite membership test by bit length. -/
theorem sparse_test (a p : ℕ) :
    p∈sparse a ↔ p∈(range (Nat.log 2 p+1)).biUnion (part a) := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) (shell_info (part_shell _ _ hn)).1.le)),hn⟩
  exact fun ⟨n,_,hn⟩ => ⟨n,hn⟩

theorem shell_floor (ha : a.Coprime 8) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ 32*8*n*thinning n*(harmonicMass (part a n)+(1/2:ℝ)^n) := by
  have ht := (shell_limit ha).eventually (lt_mem_nhds
    (show (1:ℝ)/8 < (↑(8:ℕ).totient:ℝ)⁻¹ by norm_num [show Nat.totient 8=4 by decide]))
  filter_upwards [ht,eventually_ge_atTop 1] with n hn he
  have hh := (le_of_lt hn).trans (shell_comparison _ _ _)
  have hp : (1:ℝ)≤n := by exact_mod_cast he
  have hc : 2*((n:ℝ)+1)*log 2 ≤ 4*n :=
    by linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))) (by positivity : 0≤(n:ℝ)+1)]
  have hd : 0≤primeWeight 8 a n := sum_nonneg fun _ _ => by positivity
  have hy := hh.trans ((mul_le_mul_of_nonneg_right hc hd).trans
    (mul_le_mul_of_nonneg_left (part_compare a n) (by positivity)))
  have hz : 0≤harmonicMass (part a n) := sum_nonneg fun _ _ => by positivity
  linarith [show 0≤(n:ℝ)*thinning n*(harmonicMass (part a n)+(1/2:ℝ)^n) by positivity]

/-- Any reduced class modulo eight supplies a divergent, explicitly thinned parent. -/
theorem sparse_rich (ha : a.Coprime 8) : Rich (sparse a) := by
  apply (rich_iff _).mpr
  by_contra! hx
  obtain ⟨b,hb⟩ := hx
  have ht : Summable (fun n => harmonicMass (part a n)) := by
    apply summable_of_sum_range_le (c:=b)
    · intro n
      exact sum_nonneg fun _ _ => by positivity
    intro n
    unfold harmonicMass
    rw [←sum_biUnion (part_disjoint a _)]
    refine hb _ ?_
    intro p hp
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp hp
    exact ⟨(shell_info (part_shell _ _ hm)).2.2.1,m,hm⟩
  apply thin_series
  apply ((ht.add (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num))).mul_left (32*8)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [shell_floor ha,eventually_gt_atTop 0] with n h hn
  have hh : 0<thinning n := Nat.succ_pos _
  simp only [Real.norm_eq_abs,abs_of_pos (by positivity : 0<1/((n:ℝ)*thinning n))]
  rw [div_le_iff₀ (by positivity)]
  linarith

end
end SelectiveNormality
end
