module

public import SelectiveNormality.Plans

/-! # Covering an entire finite cube of prime signs -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {d : ℤ} {r : ℝ}

/-- A scale selected before the input always suffices for an individual test. -/
theorem one_test (hd : d∈original) (j T : ℕ) (A : Finset ℕ) (a : ℝ) (hr : 0<r) :
    ∃ U G, Plan T U r G ∧ ∀ f, Signs f → Test d j U A a (G f) := by
  let τ := max 4 (1/r)
  have ht : 4≤τ := le_max_left _ _
  have ht' : 0<τ := by linarith
  obtain ⟨N,hg,hn,hj⟩ := ((private_supply hd ht'.le 0
    (by positivity : (0:ℝ)<1/(j+1:ℝ))).and
    ((eventually_gt_atTop (T+1)).and (eventually_gt_atTop j))).exists
  let Y := τ*N
  let I := giants d N ⌊Y⌋₊ 0
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hy : 2*(N:ℝ)+2≤Y := by
    unfold Y
    have hh : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    nlinarith
  have hp (i : ℕ) : ∃ q : ℕ, i∈I → q∈(value d i).primeFactors ∧ Y<q := by
    by_cases h : i∈I
    · obtain ⟨_,_,q,hq,hb⟩ := mem_filter.mp h
      exact ⟨q,fun _ => ⟨hq,(Nat.floor_lt (by unfold Y;positivity)).mp hb⟩⟩
    exact ⟨0,fun hc => (h hc).elim⟩
  choose p hp using hp
  have hi : I ⊆ range N := filter_subset _ _
  have hpriv (i : ℕ) (h : i∈I) := one_pivot hd (mem_range.mp (hi h))
    (Nat.prime_of_mem_primeFactors (hp i h).1)
    (by exact_mod_cast hy.trans_lt (hp i h).2) (Nat.dvd_of_mem_primeFactors (hp i h).1)
  have piv : Pivots d N I p Y := by
    refine ⟨hi,fun i h => ⟨(hp i h).1,?_,(hp i h).2⟩,fun i h k hk h' =>
      ((hpriv k hk).2.2 i h h').symm⟩
    rw [(hpriv i h).1]
    exact odd_one
  have hy' : 0<Y := by linarith
  have hc : (N:ℝ)/Y≤r := by
    have hh := (div_le_iff₀ hr).mp (le_max_right (4:ℝ) (1/r))
    change (1:ℝ)≤τ*r at hh
    rw [div_le_iff₀ hy']
    unfold Y
    nlinarith
  have hb : 2*(T:ℝ)≤Y := by
    have : (T:ℝ)<N := by exact_mod_cast (show T<N by omega)
    linarith
  refine ⟨T+high N,_,plan_shot hd piv hb hy' hc (by omega) (by omega) A a,
    fun f hf => ⟨N,hj,by omega,?_⟩⟩
  exact ((le_div_iff₀ hn').mpr hg).trans (repel piv hf A a)

/-- One preassigned list of tests works for every source. -/
theorem finite_calendar (j T : ℕ) (C : Finset (ℤ × Finset ℕ × ℝ))
    (hd : ∀ z∈C, z.1∈original) (hr : 0<r) :
    ∃ U G, Plan T U r G ∧ ∀ f, Signs f → ∀ z∈C, Test z.1 j U z.2.1 z.2.2 (G f) := by
  induction C using Finset.induction_on generalizing r with
  | empty =>
    exact ⟨T,id,⟨le_rfl,fun f h => ⟨h,budget_refl f hr.le,fun _ _ => rfl⟩,
      fun _ _ _ _ => rfl,fun _ _ _ _ h => h⟩,by simp⟩
  | @insert z S _ ih =>
    have hs : ∀ t∈S, t.1∈original := fun t ht => hd t (mem_insert_of_mem ht)
    obtain ⟨U,G,hg,h1⟩ := ih hs (half_pos hr)
    obtain ⟨V,H,hh,h2⟩ := one_test (hd z (mem_insert_self _ _)) j U z.2.1 z.2.2 (half_pos hr)
    have hc := chain_plans hg hh
    rw [add_halves] at hc
    refine ⟨V,H ∘ G,hc,fun f hf t ht => ?_⟩
    have hgf := (hg.2.1 f hf).1
    rcases mem_insert.mp ht with rfl|ht
    · exact h2 _ hgf
    exact persist (hs t ht) (h1 f hf t ht) hh.1 (hh.2.1 _ hgf).2.2

end
end SelectiveNormality
end
