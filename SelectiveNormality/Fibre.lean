module

public import SelectiveNormality.Centre
public import SelectiveNormality.Norm
public import SelectiveNormality.Residues

/-! # The exact fibre from a centred root and a protected prefix -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {e : ℤ} {p r n k B : ℕ} {D : Finset ℤ} {u : ℕ → ℤ}

/-- A prime dividing a positive trace value has a square root of its discriminand. -/
theorem splits {t : ℤ} (ht : 0<t^2-e) (hd : p∣(t^2-e).toNat) :
    IsSquare (e : ZMod p) := by
  have h : (p:ℤ)∣t^2-e := by
    have hh := Int.natCast_dvd_natCast.mpr hd
    rwa [Int.toNat_of_nonneg ht.le] at hh
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,sub_eq_zero] at h
  exact ⟨(t:ZMod p),by rw [← h,sq]⟩

theorem avoids (he : e∈D) (ht : 0<trace e r) (hd : p∣trace e r) : ¬ Inert D p := by
  unfold trace at ht hd
  exact fun h => h e he (splits (by omega : 0<(r:ℤ)^2-e) hd)

theorem trace_one (h : Protect D B u) (he : e∈D) (ht : 0<trace e r) : u (trace e r)=1 := by
  unfold trace at *
  exact h.2 e he r (by omega)

theorem fixed_by_factors (hu : Signs u) (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣n → u p=1) : u n=1 := by
  exact fixed hu (U:=fun p => u p ≠ 1) (fun _ _ hh => not_not.mp hh) hn
    (allowed_of_avoids fun p hp hd => not_not.mpr (h p hp hd))

/-- The reverse implication for any polynomial family of this form, with no size restriction. -/
theorem protects (hu : Signs u) (h : On (fun p => B<p ∧ Inert D p) u) : Protect D B u := by
  constructor
  · intro n hn hB
    exact fixed_by_factors hu hn fun p hp hd => h p hp fun g =>
      g.1.not_ge ((Nat.le_of_dvd hn hd).trans hB)
  · intro e he t ht
    exact fixed_by_factors hu (by omega) fun p hp hd => h p hp fun g =>
      g.2 e he (splits ht hd)

/-- Descent may start from individually recovered small prime signs. -/
theorem descend (hu : Signs u) (h : Protect D B u) (hk : 2≤k)
    (hd : ∀ e∈D, e.natAbs≤k ∧ ¬IsSquare e)
    (h0 : ∀ p : ℕ, p.Prime → p≤k → ¬Inert D p → u p=1) :
    On (fun p => B<p ∧ Inert D p) u := by
  intro p hp hg
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hpb : p≤B
    · exact h.1 p hp.pos hpb
    have hi : ¬Inert D p := fun hh => hg ⟨by omega,hh⟩
    by_cases hpk : p≤k
    · exact h0 p hp hpk hi
    unfold Inert at hi
    push Not at hi
    obtain ⟨e,he,hs⟩ := hi
    obtain ⟨r,c,_,_,hc,hcp,hval⟩ :=
      centre hp (by omega) ((hd e he).1.trans_lt (by omega)) (hd e he).2 hs
    have ht : 0<trace e r := hval ▸ Nat.mul_pos hp.pos hc
    have hsign : u c=1 := by
      refine fixed_by_factors hu hc fun q hq hqc => ih q ?_ hq ?_
      · have := Nat.le_of_dvd hc hqc
        omega
      · exact fun hfree => avoids he ht (hval.symm ▸ dvd_mul_of_dvd_right hqc p) hfree.2
    have hs' := trace_one h he ht
    rwa [hval, hu.2.2, hsign,mul_one] at hs'

/-- The general fibre needs only a prefix through two and the largest absolute discriminand. -/
theorem general_fibre (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) :
    Protect D B u ↔ On (fun p => B<p ∧ Inert D p) u := by
  refine ⟨fun h => descend hu h hB hd ?_,protects hu⟩
  exact fun p hp hpB _ => h.1 p hp.pos hpB

/-- Rational norms are fixed throughout the exact fibre. -/
theorem general_norm (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (he : e∈D) : NormFixed e u := by
  exact norms hu ((general_fibre hu hB hd).mp h) fun _ _ hi => hi.2 e he

end
end SelectiveNormality
end
