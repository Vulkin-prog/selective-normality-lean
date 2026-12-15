module

public import SelectiveNormality.Factor
public import SelectiveNormality.Exact

/-! # A two-way norm test and the need for the squarefree condition in the converse -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Polynomial
variable {d : ℚ} {P A B : ℚ[X]}

/-- No irreducible factor of a squarefree norm divides its second coordinate. -/
theorem coordinate_unit (hs : Squarefree P) (he : P=A^2-C d*B^2) : IsCoprime B P := by
  refine isCoprime_of_prime_dvd (fun h => hs.ne_zero h.2) ?_
  intro q hq hB hP
  have hA : q∣A := by
    apply hq.dvd_of_dvd_pow (n:=2)
    rw [he] at hP
    exact (dvd_sub_left (dvd_mul_of_dvd_right (dvd_pow hB (by decide : (2:ℕ)≠0)) _)).mp hP
  apply hq.not_isUnit
  apply hs
  rw [he,← sq]
  exact dvd_sub (pow_dvd_pow_of_dvd hA 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) _)

/-- A monic squarefree polynomial is such a norm exactly when the quotient ring contains the root. -/
theorem factor_iff (hP : P.Monic) (hs : Squarefree P) (hd : ¬ IsSquare d) :
    (∃ A B : ℚ[X], P=A^2-C d*B^2) ↔ IsSquare (AdjoinRoot.of P d) := by
  constructor
  · rintro ⟨A,B,he⟩
    obtain ⟨a,b,h⟩ := (coordinate_unit hs he).map (AdjoinRoot.mk P)
    rw [AdjoinRoot.mk_self,mul_zero,add_zero] at h
    have h0 := congrArg (AdjoinRoot.mk P) he
    rw [AdjoinRoot.mk_self,map_sub,map_pow,map_mul,map_pow,AdjoinRoot.mk_C] at h0
    refine ⟨a*AdjoinRoot.mk P A,?_⟩
    rw [← sq,mul_pow,sub_eq_zero.mp h0.symm]
    calc
      _ = AdjoinRoot.of P d * (a * AdjoinRoot.mk P B)^2 := by rw [h,one_pow,mul_one]
      _ = _ := by ring
  · intro h
    obtain ⟨_,A,B,he,_⟩ := norm_factor hP hd h
    exact ⟨A,B,he⟩

/-- A repeated factor cannot be omitted from the discussion of the converse. -/
theorem repeated_example (hd : ¬ IsSquare d) :
    (∃ A B : ℚ[X], X^2=A^2-C d*B^2) ∧ ¬ IsSquare (AdjoinRoot.of (X^2) d) := by
  refine ⟨⟨X,0,by simp⟩,?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨A,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.mk_C,← map_mul,AdjoinRoot.mk_eq_mk] at hz
  obtain ⟨B,hB⟩ := hz
  have h := congrArg (eval (0:ℚ)) hB
  simp only [eval_sub,eval_C,eval_mul,eval_pow,eval_X,zero_pow (by decide : 2≠0),zero_mul] at h
  exact hd ⟨_,sub_eq_zero.mp h⟩

/-- The frozen implication of the algebraic dichotomy, over rational specialisations. -/
theorem pair_frozen {u : ℕ → ℤ} {d₀ e : ℤ} {k : ℕ} (hu : Signs u) (hd : d₀∈original)
    (hf : Protect (original.erase d₀) k u) (he : e∈original) (hne : e≠d₀)
    (hP : P.Monic) (hz : IsSquare (AdjoinRoot.of P (e:ℚ))) (t : ℚ) (ht : P.eval t≠0) :
    signAt u (P.eval t)=1 := by
  exact frozen (pair_norm hu hd hf he hne) hP (small_from_original he).2 hz t ht

end
end SelectiveNormality
end
