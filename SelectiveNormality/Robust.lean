module

public import SelectiveNormality.Perturb

/-! # Oscillation one under all auxiliary sets of sub-square-root counting function -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


theorem width_transfer {v w : ℕ → ℝ}
    (hv : ∀ n, |v n|≤1) (hw : ∀ n, |w n|≤1) {δ : ℝ}
    (h : ∀ᶠ n in atTop, |v n-w n|≤δ) :
    width v ≤ width w+2*δ := by
  have h1 (u : ℕ → ℝ) (hu : ∀ n, |u n|≤1) : IsBoundedUnder (·≤·) atTop u :=
    isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall fun n => (abs_le.mp (hu n)).2)
  have h2 (u : ℕ → ℝ) (hu : ∀ n, |u n|≤1) : IsBoundedUnder (·≥·) atTop u :=
    isBoundedUnder_of_eventually_ge (a:= -1) (Eventually.of_forall fun n => (abs_le.mp (hu n)).1)
  have hu : limsup v atTop≤limsup w atTop+δ := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    apply limsup_le_of_le (h2 v hv).isCoboundedUnder_le
    filter_upwards [h,eventually_lt_of_limsup_lt (by linarith : limsup w atTop<r-δ)
      (h1 w hw)] with n hn he
    linarith [(abs_le.mp hn).2]
  have hl : liminf w atTop-δ≤liminf v atTop := by
    apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    apply le_liminf_of_le (h1 v hv).isCoboundedUnder_ge
    filter_upwards [h,eventually_lt_of_lt_liminf (by linarith : r+δ<liminf w atTop)
      (h2 w hw)] with n hn he
    linarith [(abs_le.mp hn).1]
  unfold width
  linarith

/-- Corollary 8.4 with twice the oscillation and a counting hypothesis in place of
the square-root summability condition. A single mask represents the symmetric difference. -/
theorem robust {d : ℤ} {D C A : Set ℕ} {f : ℕ → ℤ}
    (hd : d∈original) (hf : Signs f)
    (h : ∀ B, FiniteOutside D B → 1≤width (avg d (mask B f)))
    (hp : ∀ p∈C, p.Prime) (hc : SmallAux C) (ha : A⊆D∪C) :
    1≤width (avg d (mask A f)) := by
  by_contra! he
  let δ := (1-width (avg d (mask A f)))/4
  obtain ⟨B,hb,ht⟩ := truncate hd hf (harmless_of_small hp hc) ha
    (by unfold δ;linarith : 0<δ)
  have hh := (h B hb).trans (width_transfer (avg_bounded hd (mask_signs B hf))
    (avg_bounded hd (mask_signs A hf)) ht)
  unfold δ at hh
  linarith

/-- The sign quotient of two masks is a completely multiplicative sign. -/
theorem quotient {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) : Signs (fun n => f n*g n) := by
  refine ⟨by simp [hf.1],fun n hn => ?_,fun a b => ?_⟩
  · rcases hf.2.1 n hn with h|h <;> rcases hg.2.1 n hn with k|k <;> simp [h,k]
  dsimp only
  rw [hf.2.2,hg.2.2]; ring

/-- Source prefix and all nonzero rational norms of the protected pair survive. -/
theorem protected_masks {d : ℤ} {A : Set ℕ} {f : ℕ → ℤ} {B : ℕ}
    (hd : d∈original) (hf : Signs f) (ha : ∀ p∈A, B<p ∧ p%8=exclusive d) :
    (∀ n≤B, mask A f n=f n) ∧ ∀ e∈original, e≠d → ∀ a b : ℚ,
      a^2-(e:ℚ)*b^2≠0 → signAt (mask A f) (a^2-e*b^2)=signAt f (a^2-e*b^2) := by
  refine ⟨fun n hn => flip_small hf (fun p hp => hn.trans_lt (ha p (mem_filter.mp hp).2).1),?_⟩
  have hu := quotient (mask_signs A hf) hf
  have hx := (pair_fibre (B:=B) hu hd).mpr (by
    intro p hp hn
    have ht : mask A f p=f p := by
      unfold mask
      apply flip_away
      intro q hq hdiv
      have hq' := (mem_filter.mp hq).2
      rcases (Nat.dvd_prime hp).mp hdiv with h|h
      · subst q
        have hh := (ha 1 hq').2
        unfold exclusive at hh
        split at hh <;> first | omega | split at hh <;> omega
      · subst q
        exact hn (ha p hq')
    rcases hf.2.1 p hp.pos with he|he <;> simp [ht,he])
  intro e he hne a b hab
  have hh := pair_norm hu hd hx he hne a b hab
  have heq : ∀ z : ℚ, signAt (fun n => mask A f n*f n) z=signAt (mask A f) z*signAt f z := by
    intro z;unfold signAt;ring
  rw [heq] at hh
  have he' : ∀ x y : ℤ, x*y=1 → x=y := by
    intro x y h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h'|h' <;> subst x <;> linarith
  exact he' _ _ hh

end
end SelectiveNormality
end
