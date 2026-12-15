module

public import SelectiveNormality.Balance

/-! # Two complementary progressions supply half of the prime logarithm -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Chebyshev
variable {d : ℤ} {p : ℕ}

/-- First reduced class of inert primes. -/
def lowerClass (d : ℤ) := if d = -2 then (5:ℕ) else 3

/-- Second reduced class of inert primes. -/
def upperClass (d : ℤ) := if d = 2 then (5:ℕ) else 7

/-- Primes from one reduced class, with a real upper limit. -/
def classPrimes (r : ℕ) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ p ≡ r [MOD 8]

/-- The Chebyshev weight of inert primes. -/
def unusedTheta (d : ℤ) (x : ℝ) := ∑ p∈missing d ⌊x⌋₊, log p

theorem both_inert (hd : d∈original) (hp : p.Prime) :
    (p ≡ lowerClass d [MOD 8] ∨ p ≡ upperClass d [MOD 8]) →
    ¬IsSquare (d:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h2 : p≠2 := by
    unfold lowerClass upperClass Nat.ModEq at h
    split at h <;> split at h <;> omega
  simp only [original,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl <;>
    simp [lowerClass,upperClass,Nat.ModEq,ZMod.exists_sq_eq_neg_one_iff,
      ZMod.exists_sq_eq_neg_two_iff h2,ZMod.exists_sq_eq_two_iff h2] at h ⊢ <;> omega

theorem two_classes (hd : d∈original) (x : ℝ) :
    (∑ p∈classPrimes (lowerClass d) x, log p) +
    (∑ p∈classPrimes (upperClass d) x, log p) ≤ unusedTheta d x := by
  have he : ¬ lowerClass d % 8 = upperClass d % 8 := by
    simp only [original,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> decide
  have hdis : Disjoint (classPrimes (lowerClass d) x) (classPrimes (upperClass d) x) := by
    refine disjoint_left.mpr fun p hl hu => he ?_
    exact Eq.trans (mem_filter.mp hl).2.2.symm (mem_filter.mp hu).2.2
  rw [← sum_union hdis]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => log_natCast_nonneg _)
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨ht,hp',hcon⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp ht).2,hp'⟩,both_inert hd hp' (.inl hcon)⟩
  · obtain ⟨ht,hp',hcon⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp ht).2,hp'⟩,both_inert hd hp' (.inr hcon)⟩

/-- A single fixed modulus suffices. The bounded initial segment is charged linearly
when summing over divisors later. -/
theorem unused_lower (hd : d∈original) {α : ℝ} (ha : 0≤α) (ha' : α<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 0≤x → α*x-C ≤ unusedTheta d x := by
  have hc : (lowerClass d).Coprime 8 ∧ (upperClass d).Coprime 8 := by
    simp only [original,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> decide
  have hl := (tendsto_sum_log_prime_modEq_div_atTop hc.1).add
    (tendsto_sum_log_prime_modEq_div_atTop hc.2)
  have he : (8:ℕ).totient=4 := by decide
  rw [he] at hl
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hl.eventually
    (Ioi_mem_nhds (show α < (↑(4:ℕ):ℝ)⁻¹+(↑(4:ℕ):ℝ)⁻¹ by norm_num;linarith)))
  refine ⟨α*max 1 M,by positivity,fun x _ => ?_⟩
  by_cases h : x≤max 1 M
  · exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h ha))
      (sum_nonneg (fun p _ => log_natCast_nonneg _))
  · have h' := hM x (by have := le_max_right (1:ℝ) M;linarith)
    change α < (∑ p∈classPrimes (lowerClass d) x,log p)/x +
      (∑ p∈classPrimes (upperClass d) x,log p)/x at h'
    have hx : 0<x := by have := le_max_left (1:ℝ) M;linarith
    rw [← add_div,lt_div_iff₀ hx] at h'
    exact (sub_le_self _ (by positivity)).trans (h'.le.trans (two_classes hd x))

end
end SelectiveNormality
end
