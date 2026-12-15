module

public import SelectiveNormality.Orders
public import SelectiveNormality.Witness

/-! # Every rational translate gives an independent class despite numerical solvability -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Polynomial
variable {t : ℚ} {u v : RatFunc ℚ}

theorem even_product (hu : EvenAt t u) (hv : EvenAt t v) : EvenAt t (u*v) := by
  obtain ⟨a,b,hb,h1,h2⟩ := hu
  obtain ⟨x,y,hy,h3,h4⟩ := hv
  refine ⟨a*x,b*y,mul_ne_zero hb hy,?_,?_⟩
  · rw [map_mul,map_mul,← h1,← h3]
    ring
  · by_cases h : a*x=0
    · simp [h]
    rw [ord_mul t (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    exact h2.add h4

theorem even_constant (t c : ℚ) : EvenAt t (RatFunc.C c) := by
  refine ⟨C c,1,one_ne_zero,by simp [embed],?_⟩
  by_cases hc : c=0
  · simp [hc]
  have h : ¬ divisor t ∣ C c := by
    intro hv
    have hh := natDegree_le_of_dvd hv (C_ne_zero.mpr hc)
    rw [divisor_degree,natDegree_C] at hh
    omega
  rw [multiplicity_eq_zero_of_not_dvd h]
  exact Even.zero

theorem numerator (u : RatFunc ℚ) : embed u.num=u*embed u.denom := by
  exact (div_eq_iff (RatFunc.algebraMap_ne_zero u.denom_ne_zero)).mp u.num_div_denom

theorem even_square (t : ℚ) (u : RatFunc ℚ) : EvenAt t (u^2) := by
  exact ⟨u.num^2,u.denom,u.denom_ne_zero,by rw [map_pow,numerator,mul_pow],square_order t _⟩

/-- Clearing the two denominators works at poles too. -/
theorem even_norm (t : ℚ) {d : ℤ} (hd : d∈triple) (u v : RatFunc ℚ) :
    EvenAt t (u^2-(d:RatFunc ℚ)*v^2) := by
  refine ⟨(u.num*v.denom)^2 - C (d:ℚ) * (v.num*u.denom)^2, u.denom*v.denom,
    mul_ne_zero u.denom_ne_zero v.denom_ne_zero,?_,norm_order t hd _ _⟩
  simp only [map_sub,map_pow,map_mul,map_intCast,numerator]
  ring

theorem excludes (S : Finset ℚ) (ht : t∈S) :
    ¬ EvenAt t (∏ s∈S,embed (divisor s)) := by
  rintro ⟨a,b,hb,h1,h2⟩
  have hh : (∏ s∈S,divisor s)*b^2=a := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul,map_pow,map_prod]
    exact h1
  have hn : (∏ s∈S,divisor s)≠0 := prod_ne_zero_iff.mpr fun s _ => (divisor_prime s).ne_zero
  rw [← hh,ord_mul t hn (pow_ne_zero 2 hb),single_order S ht,Nat.even_add] at h2
  obtain ⟨x,hx⟩ := h2.mpr (square_order t b)
  omega

/-- No nonempty product of distinct rational shifts is a scaled square times
a finite product of the three kinds of quadratic norms in the function field. -/
theorem independent (S : Finset ℚ) (hS : S.Nonempty)
    {ι : Type} (I : Finset ι) (d : ι → ℤ) (hd : ∀ i∈I, d i ∈ triple)
    (A B : ι → RatFunc ℚ) (c : ℚ) (w : RatFunc ℚ) :
    (∏ s∈S,embed (divisor s)) ≠
      RatFunc.C c*w^2*∏ i∈I, ((A i)^2-(d i:RatFunc ℚ)*(B i)^2) := by
  obtain ⟨t,ht⟩ := hS
  intro he
  apply excludes S ht
  rw [he]
  apply even_product (even_product (even_constant _ _) (even_square _ _))
  clear he
  induction I using Finset.induction_on with
  | empty => simpa using even_constant t 1
  | @insert i I hi ih =>
    rw [prod_insert hi]
    exact even_product (even_norm t (hd _ (mem_insert_self i I)) _ _)
      (ih (fun j hj => hd j (mem_insert_of_mem hj)))

/-- The concrete obstruction of Theorem 9.3, including arbitrary rational scalars. -/
theorem functional {ι : Type} (I : Finset ι) (d : ι → ℤ) (hd : ∀ i∈I, d i∈triple)
    (A B : ι → RatFunc ℚ) (c : ℚ) (w : RatFunc ℚ) :
    (RatFunc.X : RatFunc ℚ)^2+3 ≠
      RatFunc.C c*w^2*∏ i∈I, ((A i)^2-(d i:RatFunc ℚ)*(B i)^2) := by
  simpa [divisor,embed] using independent {0} (singleton_nonempty _) I d hd A B c w

end
end SelectiveNormality
end
