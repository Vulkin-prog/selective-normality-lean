module

public import SelectiveNormality.Parity

/-! # Prime parity for integer pairs, and extension to absolute rational norms -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {p : ℕ} {e : ℤ} {u : ℕ → ℤ} {U : ℕ → Prop}

/-- Direct integer descent, including zero coordinates and negative norms. -/
theorem norm_parity (hp : p.Prime) (he : ¬ IsSquare (e : ZMod p)) (x y : ℤ) :
    Even ((x^2-e*y^2).natAbs.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  generalize h : (x^2-e*y^2).natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hd : p∣n
    · by_cases hn : n=0
      · simp [hn]
      have hxy : (p:ℤ)∣x^2-e*y^2 := by
        rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,h]
        exact hd
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := legendreSym.prime_dvd_of_eq_neg_one
        ((legendreSym.eq_neg_one_iff p).mpr he) hxy
      rw [show ((p:ℤ)*a)^2-e*(p*b)^2 = (p:ℤ)^2*(a^2-e*b^2) by ring,
        Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
      have hn' : (a^2-e*b^2).natAbs ≠ 0 := by intro h0; apply hn; rw [← h,h0,mul_zero]
      have hlt : (a^2-e*b^2).natAbs<n := by
        have hp' := one_lt_pow₀ hp.one_lt (show (2:ℕ)≠0 by decide)
        rw [← h]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn') hp'
      rw [← h,Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hn',Finsupp.add_apply]
      exact (allowed_square (fun _ => True) p p hp trivial).add (ih _ hlt a b rfl)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Even.zero

/-- Signs on the cleared numerator already determine the absolute rational sign. -/
theorem scaled (hu : Signs u) (z : ℚ) {l : ℕ} (hl : 0<l) {x : ℤ}
    (hx : z*l^2=x) : signAt u z=u x.natAbs := by
  have h : z.num*(l:ℤ)^2=x*z.den := by
    have hz := (div_eq_iff (by exact_mod_cast z.den_ne_zero :
        (z.den:ℚ) ≠ 0)).mp z.num_div_den
    have h' : (z.num:ℚ)*l^2=x*z.den := by rw [hz,← hx];ring
    exact_mod_cast h'
  have h' := congrArg (fun a : ℤ => u a.natAbs) h
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    Int.natAbs_natCast,hu.2.2,hu.2.2,sign_square hu hl,mul_one] at h'
  rw [signAt,h',mul_assoc,← hu.2.2,← sq,sign_square hu z.den_pos,mul_one]

/-- Clear both coordinates by a common positive denominator. -/
theorem clear_norm (e : ℤ) (a b : ℚ) :
    ∃ (l : ℕ) (x y : ℤ), 0<l ∧ (a^2-e*b^2)*l^2 = ↑(x^2-e*y^2) := by
  refine ⟨a.den*b.den,a.num*b.den,b.num*a.den,Nat.mul_pos a.den_pos b.den_pos,?_⟩
  have ha := (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp a.num_div_den
  have hb := (div_eq_iff (by exact_mod_cast b.den_ne_zero : (b.den:ℚ) ≠ 0)).mp b.num_div_den
  push_cast
  rw [ha,hb]
  ring

/-- Inert primes are invisible on the whole nonzero rational norm group. -/
theorem norms (hu : Signs u) (hz : On U u)
    (he : ∀ p : ℕ, p.Prime → U p → ¬IsSquare (e : ZMod p)) : NormFixed e u := by
  intro a b h
  obtain ⟨l,x,y,hl,hxy⟩ := clear_norm e a b
  have hx : x^2-e*y^2 ≠ 0 := by
    intro h₀
    rw [h₀,Int.cast_zero] at hxy
    exact (mul_ne_zero h (pow_ne_zero 2 (by positivity : (l:ℚ)≠0))) hxy
  rw [scaled hu _ hl hxy]
  exact fixed hu hz (Int.natAbs_pos.mpr hx) fun p hp hU => norm_parity hp (he p hp hU) x y

end
end SelectiveNormality
end
