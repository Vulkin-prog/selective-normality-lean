module

/- Adapted from sparse-prime-surgery-lean, SparseSurgery/Surgery.lean, by Brice Pouly.
   Apache-2.0, commit d0a39b93dac453718c332e159e683f47decd93b4. See docs/reuse.json. -/

public import SelectiveNormality.Blocks

/-! # Private repair, charged only at the sites that are wrong -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Harmonic mass of a finite set. -/
def harmonicMass (F : Finset ℕ) := ∑ n ∈ F, 1/(n:ℝ)

/-- Change a finite set of prime signs. -/
def flip (E : Finset ℕ) (f : ℕ → ℤ) (n : ℕ) := f n * ∏ p ∈ E, (-1:ℤ)^n.factorization p

/-- The mass of changed primes among those tested. -/
def price (f g : ℕ → ℤ) (P : Finset ℕ) :=
  harmonicMass (P.filter fun p => p.Prime ∧ f p ≠ g p)

/-- A finite prime budget, equivalently a uniform bound on all finite expenditures. -/
def Budget (f g : ℕ → ℤ) (r : ℝ) := ∀ P, price f g P ≤ r

/-- Observable mismatches in a target pattern. -/
def errors {ι : Type} (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ) (f : ℕ → ℤ) :=
  I.filter fun i => f (x i) ≠ w i

/-- Individual contribution to the distance. -/
def charge (f g : ℕ → ℤ) (p : ℕ) : ℝ :=
  if p.Prime ∧ f p ≠ g p then 1/(p:ℝ) else 0

variable {f g : ℕ → ℤ} {E : Finset ℕ} {p n : ℕ} {Y : ℝ}

theorem flip_signs (hf : Signs f) (E : Finset ℕ) : Signs (flip E f) := by
  refine ⟨by simp [flip,hf.1],?_,?_⟩
  · intro n hn
    have he : (∏ p ∈ E, (-1:ℤ)^n.factorization p) = 1 ∨
        (∏ p ∈ E, (-1:ℤ)^n.factorization p) = -1 := by
      rw [prod_pow_eq_pow_sum]
      rcases Nat.even_or_odd (∑ p ∈ E, n.factorization p) with h|h
      · exact Or.inl h.neg_one_pow
      exact Or.inr h.neg_one_pow
    unfold flip
    rcases hf.2.1 n hn with h|h <;> rcases he with he|he <;> simp [h,he]
  intro a b
  by_cases ha : a=0
  · simp [ha,flip,hf.1]
  by_cases hb : b=0
  · simp [hb,flip,hf.1]
  simp only [flip,hf.2.2,Nat.factorization_mul ha hb,Finsupp.add_apply,pow_add,prod_mul_distrib]
  ring

theorem flip_away (h : ∀ p ∈ E, ¬p∣n) : flip E f n = f n := by
  unfold flip
  rw [prod_eq_one fun p hp => by rw [Nat.factorization_eq_zero_of_not_dvd (h p hp),pow_zero],
    mul_one]

theorem flip_small (hf : Signs f) (h : ∀ p ∈ E, n<p) : flip E f n = f n := by
  by_cases hn : n=0
  · simp [flip,hn,hf.1]
  exact flip_away fun p hp ht => (h p hp).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ht)

theorem flip_price (f : ℕ → ℤ) (E : Finset ℕ) :
    Budget f (flip E f) (harmonicMass E) := by
  intro P
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨_,hq,hd⟩ := mem_filter.mp hp
    by_contra h
    apply hd
    unfold flip
    rw [prod_eq_one, mul_one]
    intro q hq'
    have hn : p≠q := by rintro rfl; contradiction
    simp [hq.factorization,Ne.symm hn]
  intros;positivity

/-- Flipping the image of the errors repairs the pattern. -/
theorem repair_image {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ)
    (p : ι → ℕ) (hw : ∀ i ∈ I, w i=1 ∨ w i= -1)
    (hp : ∀ i ∈ I, p i ∈ (x i).primeFactors ∧ Odd ((x i).factorization (p i)) ∧ Y<p i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, p j ∣ x i → j=i) :
    ∀ i ∈ I, flip ((errors I x w f).image p) f (x i) = w i := by
  let E := (errors I x w f).image p
  change ∀ i ∈ I, flip E f (x i) = w i
  intro i hi
  by_cases ht : f (x i)=w i
  · rw [flip_away,ht]
    intro q hq hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    exact hn ((hsep i hi j hj hh).symm ▸ ht)
  have hq := hp i hi
  have hm : p i ∈ E := mem_image_of_mem p (mem_filter.mpr ⟨hi,ht⟩)
  unfold flip
  rw [prod_eq_single_of_mem (p i) hm,hq.2.1.neg_one_pow]
  · have hn := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq.1).2.2
    rcases hf.2.1 _ hn with a|a <;> rcases hw i hi with b|b <;> simp [a,b] at ht ⊢
  intro q h hne
  have hnd : ¬q∣x i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact fun ht => hne (congrArg p (hsep i hi j (mem_filter.mp hj).1 ht))
  rw [Nat.factorization_eq_zero_of_not_dvd hnd,pow_zero]

end
end SelectiveNormality
end
