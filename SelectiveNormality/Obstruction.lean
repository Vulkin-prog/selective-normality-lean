module

public import SelectiveNormality.Count
public import SelectiveNormality.Exact

/-! # The uniform three-trace obstruction inside a sparse exclusive class -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


theorem small_prefix :
    ∀ᶠ x : ℕ in atTop, (x.sqrt:ℝ)*log (log x)*log x ≤ x := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_gt_atTop 1] with x h hx
  have hb : (1:ℝ)<x := by exact_mod_cast hx
  have hl := log_pos hb
  simp only [Function.comp_apply,one_mul,add_zero] at h
  have hp := (div_lt_iff₀ (by positivity : (0:ℝ)<x)).mp h
  rw [one_mul] at hp
  have hs : (x.sqrt:ℝ)*x.sqrt ≤ x := by exact_mod_cast Nat.sqrt_le x
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hl) (by positivity : 0≤x.sqrt*log x)
  nlinarith [sq_nonneg ((x.sqrt:ℝ)-(log x)^2), show 0≤x.sqrt*log x by positivity]

/-- A complete shell may be counted at a partial endpoint. -/
theorem sparse_bound :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ, ∀ S : Set ℕ, S ⊆ sparse a →
      (#(hits S x):ℝ)*log x*log (log x)≤13*x := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp few_primes
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [small_prefix,eventually_gt_atTop 1,eventually_ge_atTop K,
    ht.eventually (eventually_ge_atTop 1)] with x h hx hk he
  intro a S hs
  have hl := log_nonneg he
  have ho := log_pos (show (1:ℝ)<x by exact_mod_cast hx)
  have hp := hK (2*x) (by omega)
  have hh : log x≤log (↑(2*x:ℕ)) :=
    log_le_log (by positivity) (by exact_mod_cast (show x≤2*x by omega))
  have hu := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) #(2*x).primesLE)).trans hp
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  have hv := mul_le_mul_of_nonneg_right (active_count hx a) ho.le
  have hw : (#(hits S x):ℝ)≤x.sqrt+(#((active x).biUnion (part a)):ℝ) :=
    by exact_mod_cast cover_hits hs x
  linarith [mul_le_mul_of_nonneg_right hw (mul_nonneg ho.le hl)]

/-- The reservoir lies in the specified exclusive class, while every trace has
oscillation at least one. The protected pair refers to masks on D alone. -/
theorem obstruction {d₀ : ℤ} (hd : d₀∈original) (B : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ D : Set ℕ, Rich D ∧ (∀ p∈D, p.Prime ∧ p%8=exclusive d₀ ∧ 2*B<p) ∧
      (∀ᶠ x : ℕ in atTop, (#(hits D x):ℝ)*log x*log (log x)≤13*x) ∧
      ∃ F : Program, LocalMap F ∧ ∀ f, Signs f →
        Signs (F f) ∧ Summable (charge f (F f)) ∧ (∑' p,charge f (F f) p)<ε ∧
        (∀ n≤B, F f n=f n) ∧ (∀ p∈D, F f p=f p) ∧
        ∀ d∈original, ∀ A, FiniteOutside D A → 1≤width (avg d (mask A (F f))) := by
  have ha : (exclusive d₀).Coprime 8 ∧ exclusive d₀ < 8 := by
    simp only [original,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> decide
  obtain ⟨D,hm,hp,F,hl,hf⟩ := doubled (sparse_rich ha.1) B he
  refine ⟨D,hm,fun p h => ?_,?_,F,hl,fun f h => ?_⟩
  · obtain ⟨h1,⟨n,hn⟩,h2⟩ := hp p h
    have heq := (shell_info (part_shell _ _ hn)).2.2.2
    unfold Nat.ModEq at heq
    rw [Nat.mod_eq_of_lt ha.2] at heq
    exact ⟨h1,heq,h2⟩
  · filter_upwards [sparse_bound] with x hx
    exact hx (exclusive d₀) D (fun _ hp' => (hp _ hp').2.1)
  obtain ⟨h1,h2,h3⟩ := hf f h
  exact ⟨h1,(full_cost h2).1,(full_cost h2).2.trans_lt (half_lt_self he),h3⟩

end
end SelectiveNormality
end
