module

public import SelectiveNormality.Norm
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Half-degree approximations in any rational polynomial quotient -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Polynomial Module

theorem sub_degree {n : ℕ} {P : ℚ[X]} (h : P∈degreeLT ℚ (n+1)) : P.natDegree≤n := by
  by_cases hz : P=0
  · simp [hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp h))

/-- The quotient need not be a field. Two short coefficient vectors have
more variables than there are equations in a residue class modulo P. -/
theorem approximate {P : ℚ[X]} (hP : P≠0) (z : AdjoinRoot P) :
    ∃ A B : ℚ[X], (A≠0 ∨ B≠0) ∧ A.natDegree ≤ P.natDegree / 2 ∧
      B.natDegree ≤ P.natDegree / 2 ∧ AdjoinRoot.mk P A = z * AdjoinRoot.mk P B := by
  let n := P.natDegree / 2 + 1
  let V := degreeLT ℚ n
  let T : (V × V) →ₗ[ℚ] AdjoinRoot P :=
    { toFun := fun v => AdjoinRoot.mk P v.1 - z * AdjoinRoot.mk P v.2
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
        ring
      map_smul' := by
        intro a v
        change AdjoinRoot.mkₐ P (a • (v.1:ℚ[X])) - z * AdjoinRoot.mkₐ P (a • (v.2:ℚ[X])) =
          a • (AdjoinRoot.mkₐ P v.1 - z * AdjoinRoot.mkₐ P v.2)
        rw [map_smul,map_smul,smul_sub,mul_smul_comm] }
  have hker : T.ker ≠ ⊥ := by
    have : Module.Finite ℚ (AdjoinRoot P) := .of_basis (AdjoinRoot.powerBasisAux hP)
    have : Module.Finite ℚ V := .of_basis (degreeLT.basis ℚ n)
    intro ht
    have hk := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp ht)
    rw [Module.finrank_prod,Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hP),
      Fintype.card_fin] at hk
    have hv : finrank ℚ V = n := by
      exact (Module.finrank_eq_card_basis (degreeLT.basis ℚ n)).trans (Fintype.card_fin n)
    rw [hv] at hk
    unfold n at hk
    omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨v.1,v.2,?_,sub_degree v.1.property,sub_degree v.2.property,?_⟩
  · by_contra! h
    exact hne (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · exact sub_eq_zero.mp (show AdjoinRoot.mk P v.1-z*AdjoinRoot.mk P v.2=0 from hv)

/-- The norm is anisotropic already over the rational function field. -/
theorem anisotropic {d : ℚ} (hd : ¬ IsSquare d) {A B : ℚ[X]}
    (hne : A≠0 ∨ B≠0) : A^2-C d*B^2≠0 := by
  intro hz
  have h (t : ℚ) : A.eval t=0 ∧ B.eval t=0 := by
    have h1 := congrArg (eval t) hz
    simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_zero,sub_eq_zero] at h1
    by_cases hB : B.eval t=0
    · rw [hB,zero_pow (by decide : 2≠0),mul_zero] at h1
      exact ⟨by by_contra ha;exact (pow_ne_zero 2 ha) h1,hB⟩
    · exact (hd ⟨A.eval t / B.eval t,by rw [← sq,div_pow,h1,mul_div_cancel_right₀ _
        (pow_ne_zero 2 hB)]⟩).elim
  exact hne.elim (fun ha => ha (Polynomial.funext fun t => (h t).1.trans eval_zero.symm))
    (fun hb => hb (Polynomial.funext fun t => (h t).2.trans eval_zero.symm))

end
end SelectiveNormality
end
