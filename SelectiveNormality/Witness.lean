module

public import SelectiveNormality.Descent

/-! # Original bounds, positive square roots and certificates for every rational specialisation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {m : ℕ} {C : Finset Label}

/-- New bound in integer logarithms. -/
theorem base_four (hm : 0<m) (h : Short m C) : #C ≤ Nat.log 4 (2*m) := by
  exact (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr h.1

theorem original_size (hm : 0<m) (h : Short m C) : #C ≤ Nat.log 2 m := by
  apply (Nat.le_log_iff_pow_le (by decide) hm.ne').mpr
  have hh : (2^#C)^2 ≤ 2*m := by rw [← pow_mul,mul_comm,pow_mul]; exact h.1
  nlinarith

/-- The computable square root is positive. -/
theorem root_positive (hm : 0<m) (h : Cert m C) :
    0<(m*readings C).sqrt ∧ m*readings C=(m*readings C).sqrt^2 := by
  have hr : 0<readings C := prod_pos fun l hl => (h.1 l hl).2.2
  refine ⟨Nat.sqrt_pos.mpr (Nat.mul_pos hm hr),?_⟩
  obtain ⟨s,hs⟩ := h.2
  rw [sq]
  exact ((Nat.exists_mul_self _).mp ⟨s,hs.symm⟩).symm

/-- The full numerical conclusion of Theorem 9.2. -/
theorem descent_certificate (hm : 0<m) (ha : Allowed fifth m) :
    let C := solve m
    (∀ l∈C, Valid l ∧ l.1≤max 2 ((m-1)/2)) ∧
    #C ≤ Nat.log 2 m ∧ #C ≤ Nat.log 4 (2*m) ∧
    ∃ z : ℕ, 0<z ∧ m*readings C=z^2 := by
  obtain ⟨h,hs⟩ := certificate hm ha
  exact ⟨fun l hl => ⟨h.1 l hl,hs.2 l hl⟩,original_size hm hs,base_four hm hs,
    _,root_positive hm h⟩

/-- The factor two in the bound with base four is necessary, already at the input two. -/
theorem sharp_two (h : Cert 2 C) : 2*2≤4^(#C) := by
  have hc : C.Nonempty := by
    by_contra! he
    have hx : IsSquare (2:ℕ) := by simpa [he,readings] using h.2
    obtain ⟨a,ha⟩ := hx
    by_cases he : a≤1 <;> nlinarith
  exact Nat.pow_le_pow_right (n:=4) (by decide) (card_pos.mpr hc : 1≤#C)

/-- A positive integral specialisation of the extra norm always has a certificate. -/
theorem fourth_certificate (x y : ℤ) (h : 0<x^2+3*y^2) :
    let m := (x^2+3*y^2).toNat
    Cert m (solve m) ∧ Short m (solve m) := by
  apply certificate (by omega)
  intro p hp hf
  have hh := norm_parity hp (fourth_inert hp hf) x y
  rw [show x^2-(-3:ℤ)*y^2=x^2+3*y^2 by ring] at hh
  have eq : (x^2+3*y^2).natAbs = (x^2+3*y^2).toNat := by omega
  rwa [eq] at hh

/-- Every rational specialisation has a representation by positive trace readings
and a rational square, with distinct observations and a bound on their number. -/
theorem numerical (t : ℚ) : ∃ (C : Finset Label) (z : ℚ), 0<z ∧
    (∀ l∈C, Valid l) ∧
    #C ≤ Nat.log 4 (2*(t.num^2+3*(t.den:ℤ)^2).toNat) ∧
    t^2+3 = z^2 * ∏ l ∈ C, (reading l:ℚ) := by
  have hd := t.den_pos
  let m := (t.num^2+3*(t.den:ℤ)^2).toNat
  have h0 : 0<t.num^2+3*(t.den:ℤ)^2 := by
    have hh : 0<(t.den:ℤ) := by omega
    positivity
  have hm : 0<m := by unfold m;omega
  obtain ⟨h,hs⟩ := fourth_certificate t.num t.den h0
  let C := solve m
  let z := (m*readings C).sqrt
  obtain ⟨hz,he⟩ : 0<z ∧ m*readings C=z^2 := root_positive hm h
  have hc : 0<readings C := prod_pos fun l hl => (h.1 l hl).2.2
  refine ⟨C,(z:ℚ)/(t.den*readings C),by positivity,h.1,base_four hm hs,?_⟩
  have ht : (m:ℚ) = t.num^2+3*(t.den:ℚ)^2 := by
    have hmi : (m:ℤ)=t.num^2+3*(t.den:ℤ)^2 := Int.toNat_of_nonneg h0.le
    exact_mod_cast hmi
  have hden : (t.den:ℚ)≠0 := by positivity
  have hread : (readings C:ℚ)≠0 := by positivity
  have hq : (z:ℚ)^2=(m:ℚ)*readings C := by exact_mod_cast he.symm
  have hr : ∏ l ∈ C, (reading l:ℚ) = (readings C:ℚ) := by simp [readings]
  conv_lhs => rw [← t.num_div_den]
  rw [hr,div_pow,div_pow,hq,ht]
  field_simp

end
end SelectiveNormality
end
