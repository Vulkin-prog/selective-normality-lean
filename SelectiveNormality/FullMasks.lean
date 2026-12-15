module

public import SelectiveNormality.Replay

/-! # Simultaneous validity for every infinite mask -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Arbitrary, possibly noncomputable prime perturbations. Only prime indices have an effect. -/
def mask (A : Set ℕ) (f : ℕ → ℤ) (n : ℕ) :=
  flip ((range (n+1)).filter (·∈A)) f n

/-- Oscillation on the full sequence of sizes. -/
def width (v : ℕ → ℝ) := limsup v atTop - liminf v atTop

/-- Off the exposed set, the mask can make any finite number of extra changes. -/
def FiniteOutside (D A : Set ℕ) :=
  ∃ m : ℕ, ∀ p∈A, m<p → p∈D

variable {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ}
  {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program}
  {p : ℕ} {f : ℕ → ℤ}

variable {d : ℤ} {A : Set ℕ}

theorem restrict_mask (f : ℕ → ℤ) (A : Set ℕ) (I : Finset ℕ)
    {n : ℕ} (hi : ∀ p∈A, p≤n → p∈I) :
    mask A f n=flip (I.filter (·∈A)) f n := by
  unfold mask flip
  congr 1
  apply prod_subset
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hi q h2 (Nat.le_of_lt_succ (mem_range.mp h1)),h2⟩
  intro q hq hn
  have ht : n<q := lt_of_not_ge fun h =>
    hn (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),(mem_filter.mp hq).2⟩)
  by_cases h : n=0
  · simp [h]
  rw [Nat.factorization_eq_zero_of_not_dvd
    (fun he => ht.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) he)),pow_zero]

theorem mask_signs (A : Set ℕ) (hf : Signs f) : Signs (mask A f) := by
  have hu (n m : ℕ) (h : n≤m) : mask A f n = flip ((range (m+1)).filter (·∈A)) f n :=
    restrict_mask f A _ (fun _ _ hx => mem_range.mpr (by omega))
  refine ⟨by rw [hu 0 0 le_rfl,(flip_signs hf _).1],fun n hn => ?_,?_⟩
  · rw [hu n n le_rfl]
    exact (flip_signs hf _).2.1 n hn
  intro a b
  let k := a+b+a*b
  rw [hu (a*b) k (by unfold k;omega),hu a k (by unfold k;omega),hu b k (by unfold k;omega),
    (flip_signs hf _).2.2]

theorem avg_bounded (hd : d∈original) (hf : Signs f) (N : ℕ) : |avg d f N|≤1 := by
  by_cases h : N=0
  · simp [avg,h]
  unfold avg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),div_le_iff₀ (by positivity),one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (i : ℕ) (_hi : i∈range N) : |(f (value d i):ℝ)|=(1:ℝ) := by
    rcases hf.2.1 _ (value_pos hd i) with he|he <;> simp [he]
  rw [sum_congr rfl he]
  simp

/-- Every centre reached by the schedule is repelled on arbitrarily late prefixes,
even when the final mask is selected after seeing the entire output. -/
theorem forever (h : Calendar S B ε a X E L G) (hf : Signs f) (hd : d∈original)
    (ha : FiniteOutside (exposed E) A) (i : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ N : ℕ, j<N ∧
      1/2-1/((j:ℝ)+1) ≤ |avg d (mask A (result G f)) N-a i| := by
  obtain ⟨m,hm⟩ := ha
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop i] with j hj hi
  let I := E (j+1) ∪ range (j+1)
  obtain ⟨N,hn,hu,hx⟩ := replay_tests h hf hd j (I.filter (·∈A)) (filter_subset _ _) hi
  have he : avg d (mask A (result G f)) N=avg d (flip (I.filter (·∈A)) (result G f)) N := by
    unfold avg
    congr 1
    apply sum_congr rfl
    intro k hk
    congr 1
    apply restrict_mask
    intro q hq hq'
    apply mem_union.mpr
    rcases le_or_gt q j with ht|ht
    · exact Or.inr (mem_range.mpr (Nat.lt_succ_of_le ht))
    exact Or.inl (not_new h (hm q hq (hj.trans_lt ht))
      (hq'.trans ((value_bounds hd (mem_range.mp hk)).2.trans hu)))
  exact ⟨N,hn,by rw [he]; exact hx⟩

end
end SelectiveNormality
end
