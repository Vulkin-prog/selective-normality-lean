module

public import SelectiveNormality.Private

/-! # Growing thresholds and moving initial segments -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {d : ℤ}

/-- The half-density conclusion survives every sublinear prime-counting loss. -/
theorem sparse_cutoffs (hd : d∈original) (K R : ℕ → ℕ)
    (hk : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (#(K n).primesLE:ℝ) ≤ δ*n)
    (hr : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ δ*n)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n (K n) (R n)):ℝ) := by
  let δ := min (ε/3) (1/4)
  have ht : 0<δ := by unfold δ; positivity
  have hb : δ≤1/4 := min_le_right _ _
  filter_upwards [private_uniform hd (by linarith : 0≤1/2-δ) (by linarith),
    hk δ ht,hr δ ht] with n h hu hv
  have hx := h (K n) (R n)
  have hy : (#((K n).primesLE \ (2*n+2).primesLE):ℝ) ≤ #((K n).primesLE) :=
    by exact_mod_cast card_le_card sdiff_subset
  have hz := mul_le_mul_of_nonneg_right (min_le_left (ε/3) (1/4:ℝ)) (Nat.cast_nonneg (α:=ℝ) n)
  change δ*n ≤ ε/3*n at hz
  linarith

/-- In particular one may take any cutoff o(n log n). No monotonicity is required. -/
theorem growing (hd : d∈original) (K R : ℕ → ℕ)
    (hk : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (K n:ℝ) ≤ δ*n*log n)
    (hr : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ δ*n)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n (K n) (R n)):ℝ) := by
  refine sparse_cutoffs hd K R ?_ hr he
  intro δ ht
  have hu : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp few_primes
  filter_upwards [hk (δ/2) (by positivity),hu.eventually (eventually_ge_atTop (2/δ)),
    eventually_ge_atTop M,eventually_gt_atTop 0] with n h hl hm hn
  let L := max (K n) n
  have hL : n≤L := le_max_right _ _
  have hc : (#(K n).primesLE:ℝ) ≤ #L.primesLE := by
    norm_cast
    apply card_le_card
    intro p hp
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨ha.trans (le_max_left _ _),hb⟩
  have hh := log_le_log (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr hL)
  refine hc.trans (le_of_mul_le_mul_right ?_ (show 0<log n from lt_of_lt_of_le (by positivity) hl))
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ((hM L (hm.trans hL)).trans ?_)
  have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hl) (Nat.cast_nonneg (α:=ℝ) n)
  unfold L
  rw [Nat.cast_max]
  rcases le_total (K n:ℝ) n with h'|h'
  · rw [max_eq_right h'];linarith
  · rw [max_eq_left h'];linarith

/-- Lemma 8.3, for any nonnegative real multiplier and any fixed discarded prefix. -/
theorem private_supply (hd : d∈original) {τ : ℝ} (ht : 0≤τ) (R : ℕ)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n ⌊τ*n⌋₊ R):ℝ) := by
  refine growing hd (fun n => ⌊τ*n⌋₊) (fun _ => R) ?_ ?_ he
  · intro δ hh
    have hu : Tendsto (fun n : ℕ => log n) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hu.eventually (eventually_ge_atTop (τ/δ))] with n h
    exact (Nat.floor_le (by positivity : 0≤τ*n)).trans
      (by linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hh).mp h) (Nat.cast_nonneg (α:=ℝ) n)])
  · intro δ hh
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop ((R:ℝ)/δ))] with n h
    rw [mul_comm]
    exact (div_le_iff₀ hh).mp h

end
end SelectiveNormality
end
