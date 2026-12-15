module

public import SelectiveNormality.Parity

/-! # Centred roots with a shorter descent and no ramification assumption -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {p : ℕ} {e : ℤ}

/-- A root at an odd prime gives a positive reading with small cofactor. -/
theorem centre (hp : p.Prime) (ho : 3≤p) (he : e.natAbs<p)
    (hne : ¬IsSquare e) (hs : IsSquare (e : ZMod p)) :
    ∃ r c : ℕ, 0<r ∧ 2*r<p ∧ 0<c ∧ 2*c<p ∧ trace e r=p*c := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := hs
  let r := x.valMinAbs.natAbs
  have hmod : (p:ℤ) ∣ (r:ℤ)^2-e := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    unfold r
    rw [ZMod.natCast_natAbs_valMinAbs,hx]
    split <;> ring
  have hpos : 0<r := by
    by_contra! h
    have h0 : r=0 := by omega
    have hd : (p:ℤ)∣e := by simpa [h0] using hmod
    have hda : p ∣ e.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hn : e ≠ 0 := by rintro rfl;exact hne IsSquare.zero
    exact he.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hda)
  have hr : 2*r<p := by
    have h := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have : r≤p/2 := ZMod.natAbs_valMinAbs_le x
    omega
  obtain ⟨c,hc⟩ := hmod
  have hc0 : 0<c := by
    rcases lt_trichotomy c 0 with h|h|h
    · have : (p:ℤ)*c ≤ -(p:ℤ) := by nlinarith
      have := sq_nonneg (r:ℤ)
      omega
    · rw [h,mul_zero,sub_eq_zero] at hc
      exact (hne ⟨r,by rw [← hc,sq]⟩).elim
    · exact h
  have hbound : 2*c<(p:ℤ) := by
    have hu : (2*(r:ℤ))^2 ≤ ((p:ℤ)-1)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by omega) 2
    have : -(p:ℤ)<e := by omega
    by_contra! h
    nlinarith
  refine ⟨r,c.toNat,hpos,hr,by omega,by omega,?_⟩
  apply (Nat.cast_injective (R:=ℤ))
  rw [trace,hc,Int.toNat_of_nonneg (by positivity),Nat.cast_mul,Int.toNat_of_nonneg hc0.le]

/-- For the collective triple the cofactor is strictly less than a quarter. -/
theorem quarter (hp : p.Prime) (ho : 5≤p) (h : e ∈ triple)
    (hs : IsSquare (e : ZMod p)) :
    ∃ r c : ℕ, 0<r ∧ 2*r<p ∧ 0<c ∧ 4*c<p ∧ trace e r=p*c := by
  simp only [triple,mem_insert,mem_singleton] at h
  have hne : ¬IsSquare e := by
    rintro ⟨x,hx⟩
    have hx₀ := sq_nonneg x
    have hx₁ : x≤ -2 ∨ x= -1 ∨ x=0 ∨ x=1 ∨ 2≤x := by omega
    rcases hx₁ with g|g|g|g|g <;> rcases h with h|h|h <;> nlinarith
  obtain ⟨r,c,hr,hrp,hc,_,he⟩ := centre hp (by omega) (by omega) hne hs
  have hc' : (r:ℤ)^2-e = (p:ℤ)*c := by unfold trace at he; exact_mod_cast (show (r:ℤ)^2-e = ((p*c:ℕ):ℤ) by have := Nat.mul_pos hp.pos hc; omega)
  have hu : (2*(r:ℤ))^2 ≤ ((p:ℤ)-1)^2 := pow_le_pow_left₀ (by positivity) (by omega) 2
  refine ⟨r,c,hr,hrp,hc,?_,he⟩
  by_contra! hh
  have ho' : (5:ℤ)≤p := by omega
  have hd : -2≤e := by omega
  have hhh : (p:ℤ)≤4*c := by omega
  nlinarith

end
end SelectiveNormality
end
