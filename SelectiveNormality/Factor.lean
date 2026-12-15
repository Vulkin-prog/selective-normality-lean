module

public import SelectiveNormality.HalfDegree

/-! # A rational norm factorization from a square in the quotient ring -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Polynomial
variable {d : ℚ} {P A B : ℚ[X]} {n : ℕ}

theorem degree_norm (d : ℚ) (ha : A.natDegree≤n) (hb : B.natDegree≤n) :
    (A^2-C d*B^2).natDegree≤n+n := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans ?_))
  · rw [natDegree_pow];omega
  · rw [natDegree_pow];omega

theorem degree_top (d : ℚ) (ha : A.natDegree≤n) (hb : B.natDegree≤n) :
    (A^2-C d*B^2).coeff (n+n) = (A.coeff n)^2-d*(B.coeff n)^2 := by
  simp only [coeff_sub,coeff_C_mul,sq,coeff_mul_add_eq_of_natDegree_le ha ha,
    coeff_mul_add_eq_of_natDegree_le hb hb]

/-- At the dimension bound the polynomial multiple can only be scalar. -/
theorem exact_multiple (hP : P.Monic) (hd : ¬ IsSquare d)
    (z : AdjoinRoot P) (hz : z^2=AdjoinRoot.of P d) :
    let n := P.natDegree / 2
    P.natDegree=n+n ∧ ∃ A B : ℚ[X], ∃ r : ℚ, r≠0 ∧ A.natDegree≤n ∧ B.natDegree≤n ∧
      A^2-C d*B^2=P*C r ∧ (A.coeff n)^2-d*(B.coeff n)^2=r := by
  let n := P.natDegree / 2
  obtain ⟨A,B,hne,ha,hb,hrel⟩ := approximate hP.ne_zero z
  have hdiv : P∣A^2-C d*B^2 := by
    rw [← AdjoinRoot.mk_eq_zero,map_sub,map_mul,map_pow,map_pow,AdjoinRoot.mk_C,hrel,
      mul_pow,hz,sub_self]
  have hn := anisotropic hd hne
  have hmax := degree_norm d ha hb
  obtain ⟨Q,hQ⟩ := hdiv
  rw [hQ] at hn hmax
  have hq := right_ne_zero_of_mul hn
  rw [natDegree_mul hP.ne_zero hq] at hmax
  obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp (show Q.natDegree=0 by omega)
  have hdeg : P.natDegree=n+n := by unfold n;omega
  refine ⟨hdeg,A,B,r,fun hr => hq (by simp [hr]),ha,hb,hQ,?_⟩
  change A.coeff n ^ 2 - d * B.coeff n ^ 2 = r
  rw [← degree_top d ha hb,hQ,← hdeg,coeff_mul_C,hP.coeff_natDegree,one_mul]

/-- Divide a norm by the norm of its leading coefficient, preserving both degree bounds. -/
theorem normalize {r : ℚ} (hr : r≠0) (ha : A.natDegree≤n) (hb : B.natDegree≤n)
    (hq : A^2-C d*B^2=P*C r) (ht : (A.coeff n)^2-d*(B.coeff n)^2=r) :
    ∃ U V : ℚ[X], P=U^2-C d*V^2 ∧ U.natDegree≤n ∧ V.natDegree≤n ∧
      U.coeff n=1 ∧ V.coeff n=0 := by
  let a := A.coeff n
  let b := B.coeff n
  refine ⟨(C a*A-C (d*b)*B)*C r⁻¹,(C a*B-C b*A)*C r⁻¹,?_,?_,?_,?_,?_⟩
  · have ht' : C a^2-C d*C b^2=C r := by
      simpa only [map_sub,map_pow,map_mul] using congrArg (C : ℚ→+*ℚ[X]) ht
    have hi : C r * C r⁻¹ = (1:ℚ[X]) := by rw [← map_mul,mul_inv_cancel₀ hr,map_one]
    rw [map_mul]
    calc
      _ = P*(C r*C r⁻¹)^2 := by rw [hi,one_pow,mul_one]
      _ = ((C a)^2-C d*(C b)^2)*(A^2-C d*B^2)*(C r⁻¹)^2 := by rw [ht',hq];ring
      _ = _ := by ring
  · exact (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans ha) ((natDegree_C_mul_le _ _).trans hb)))
  · exact (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hb) ((natDegree_C_mul_le _ _).trans ha)))
  · rw [coeff_mul_C,coeff_sub,coeff_C_mul,coeff_C_mul]
    convert mul_inv_cancel₀ hr using 2
    unfold a b
    rw [← ht]
    ring
  · rw [coeff_mul_C,coeff_sub,coeff_C_mul,coeff_C_mul]
    unfold a b
    ring

/-- Proposition 2.2 under a square root in the quotient. Reducible and repeated
factors are allowed. The leading coordinates are normalized to (1,0). -/
theorem norm_factor (hP : P.Monic) (hd : ¬ IsSquare d)
    (hz : IsSquare (AdjoinRoot.of P d)) :
    let n := P.natDegree / 2
    P.natDegree=n+n ∧ ∃ U V : ℚ[X], P=U^2-C d*V^2 ∧ U.natDegree≤n ∧ V.natDegree≤n ∧
      U.coeff n=1 ∧ V.coeff n=0 := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨hn,A,B,r,hr,ha,hb,hq,ht⟩ := exact_multiple hP hd z (by rw [sq,← hz])
  exact ⟨hn,normalize hr ha hb hq ht⟩

/-- Preservation at every rational specialisation, with both signs of the value allowed. -/
theorem frozen {u : ℕ → ℤ} {e : ℤ} (hu : NormFixed e u) (hP : P.Monic)
    (he : ¬IsSquare e) (hz : IsSquare (AdjoinRoot.of P (e:ℚ))) (t : ℚ)
    (ht : P.eval t≠0) : signAt u (P.eval t)=1 := by
  obtain ⟨_,A,B,h,_,_,_,_⟩ := norm_factor hP (mt Rat.isSquare_intCast_iff.mp he) hz
  rw [h,eval_sub,eval_pow,eval_mul,eval_C,eval_pow] at ht ⊢
  exact hu _ _ ht

end
end SelectiveNormality
end
