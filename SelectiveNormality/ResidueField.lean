module

public import SelectiveNormality.Exact
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Rational translates of the obstruction and their quadratic residue field -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Polynomial

/-- The quadratic residue field in the functional argument. -/
abbrev Residue := QuadraticAlgebra ℚ (-3) 0

/-- Translate by any rational amount. -/
def divisor (t : ℚ) : ℚ[X] := (X+C t)^2+C 3

/-- A chosen zero of the translated polynomial. -/
def point (t : ℚ) : Residue := QuadraticAlgebra.omega - algebraMap ℚ Residue t

/-- Embedding of the polynomial ring in the rational function field. -/
abbrev embed := algebraMap ℚ[X] (RatFunc ℚ)

/-- A rational function with square denominator and even numerator order at the given divisor. -/
def EvenAt (t : ℚ) (x : RatFunc ℚ) :=
  ∃ a b : ℚ[X], b ≠ 0 ∧ x * (embed b)^2 = embed a ∧ Even (multiplicity (divisor t) a)

theorem negative : ¬ IsSquare (-3:ℚ) := by
  rintro ⟨x,h⟩
  nlinarith [sq_nonneg x]

/-- None of the three discriminands becomes a square in the residue field. -/
theorem stays_nonsquare {d : ℤ} (hd : d∈triple) : ¬IsSquare (d:Residue) := by
  rintro ⟨z,hz⟩
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at hre him
  have h : z.re=0 ∨ z.im=0 := by
    apply mul_eq_zero.mp
    linarith
  rcases h with h|h
  · rw [h] at hre
    simp only [triple,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> norm_num at hre
    · have hh : IsSquare (6:ℚ) := ⟨3*z.im,by nlinarith⟩
      have hs : IsSquare (6:ℕ) := Rat.isSquare_ofNat_iff.mp hh
      obtain ⟨a,ha⟩ := hs
      by_cases hu : a≤2 <;> nlinarith
    · nlinarith [sq_nonneg z.im]
    · nlinarith [sq_nonneg z.im]
  · rw [h] at hre
    exact (small_from_triple hd).2 (Rat.isSquare_intCast_iff.mp ⟨z.re,by simpa using hre⟩)

theorem divisor_degree (t : ℚ) : (divisor t).natDegree=2 := by
  simp [divisor,natDegree_add_C,natDegree_pow]

theorem divisor_monic (t : ℚ) : (divisor t).Monic := by
  refine ((monic_X_add_C t).pow 2).add_of_left (degree_lt_degree ?_)
  simp [natDegree_pow]

theorem divisor_prime (t : ℚ) : Prime (divisor t) := by
  have ht := divisor_degree t
  apply Irreducible.prime
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega : 2≤(divisor t).natDegree)
    (by omega)]
  apply Multiset.eq_zero_of_forall_notMem
  intro a ha
  have h := isRoot_of_mem_roots ha
  simp [IsRoot.def,divisor] at h
  nlinarith [sq_nonneg (a+t)]

theorem point_root (t : ℚ) : aeval (point t) (divisor t)=0 := by
  simp only [divisor,map_add,map_pow,aeval_X,aeval_C,point,sub_add_cancel]
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp [Algebra.smul_def]

/-- Evaluation at the chosen zero detects polynomial divisibility. -/
theorem at_zero (t : ℚ) (A : ℚ[X]) :
    divisor t ∣ A ↔ aeval (point t) A=0 := by
  rw [minpoly.eq_of_irreducible_of_monic (divisor_prime t).irreducible (point_root t)
    (divisor_monic t)]
  exact minpoly.dvd_iff

/-- Distinct rational translates determine separate valuations. -/
theorem separate {s t : ℚ} (h : s≠t) : ¬ divisor t ∣ divisor s := by
  rw [at_zero]
  intro he
  simp only [divisor,map_add,map_mul,aeval_X,aeval_C,point,sq] at he
  have hi := congrArg QuadraticAlgebra.im he
  simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_eq, -QuadraticAlgebra.C_eq_algebraMap] at hi
  change -t+s+(-t+s)+0=0 at hi
  exact h (by linarith)

end
end SelectiveNormality
end
