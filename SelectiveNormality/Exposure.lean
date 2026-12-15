module

public import SelectiveNormality.Calendar

/-! # Divergence, agreement on the free set and finite exposure -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ}
  {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program}
  {p : ℕ} {f : ℕ → ℤ}

theorem not_new (h : Calendar S B ε a X E L G) (hp : p∈exposed E)
    {j : ℕ} (hb : p≤2*X j) : p∈E j := by
  obtain ⟨k,hk⟩ := hp
  rcases le_total k j with he|he
  · exact face h he hk
  induction k, he using Nat.le_induction with
  | base => exact hk
  | succ k hk' ih =>
    apply ih
    by_contra hn
    have hl := ((h.2.2 k).2.2.2.1 p hk hn).2.2
    have := (rising h).monotone hk'
    omega

/-- Any exposed prime belongs to the prescribed reservoir, above the protected prefix. -/
theorem eligible (h : Calendar S B ε a X E L G) (hp : p∈exposed E) :
    p.Prime ∧ p∈S ∧ 2*B<p := by
  obtain ⟨k,hk⟩ := hp
  induction k with
  | zero => simp [h.2.1] at hk
  | succ k ih =>
    by_cases ht : p∈E k
    · exact ih ht
    obtain ⟨h1,h2,h3⟩ := (h.2.2 k).2.2.2.1 p hk ht
    have := (rising h).monotone (Nat.zero_le k)
    rw [h.1] at this
    exact ⟨h1,h2,by omega⟩

/-- An exposed prime is never spent, including at times preceding its exposure. -/
theorem protected_prime (h : Calendar S B ε a X E L G)
    (hp : p∈exposed E) (j : ℕ) (hf : Signs f) : G j f p=f p := by
  have t := h.2.2 j
  have u := t.2.2.2.2.2.1
  rcases le_or_gt p (2*X (j+1)) with he|he
  · exact (u.2.1 f hf).2.2 p (t.2.1 p (not_new h hp he))
  exact u.2.2.1 f p (eligible h hp).1 he

theorem free_mass (h : Calendar S B ε a X E L G) (j : ℕ) :
    (j:ℝ)≤harmonicMass (E j) := by
  induction j with
  | zero => simp [h.2.1,harmonicMass]
  | succ j ih =>
    push_cast
    exact (add_le_add_left ih 1).trans (h.2.2 j).2.2.2.2.1

theorem unbounded (h : Calendar S B ε a X E L G) (x : ℝ) :
    ∃ F : Finset ℕ, (∀ q∈F, q∈exposed E) ∧ x<harmonicMass F := by
  obtain ⟨j,hj⟩ := exists_nat_gt x
  exact ⟨E j,fun _ hp => ⟨j,hp⟩,hj.trans_le (free_mass h j)⟩

/-- Extracting blocks without imposing any growth condition on their endpoints. -/
theorem rich_iff (S : Set ℕ) :
    Rich S ↔ ∀ x : ℝ, ∃ F : Finset ℕ, (∀ q∈F, q.Prime ∧ q∈S) ∧ x<harmonicMass F := by
  constructor
  · intro hs x
    obtain ⟨X,E,L,G,h⟩ := schedule hs 0 (by norm_num : (0:ℝ)<1) (fun _ => 0)
    obtain ⟨F,hf,hm⟩ := unbounded h x
    exact ⟨F,fun q hq => ⟨(eligible h (hf q hq)).1,(eligible h (hf q hq)).2.1⟩,hm⟩
  intro hx t
  let I := range (t+1)
  obtain ⟨F,hf,hm⟩ := hx (harmonicMass I+1)
  refine ⟨F \ I,fun q hq => ?_,?_⟩
  · obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    exact ⟨(hf q h1).1,(hf q h1).2,by unfold I at h2; simp at h2;omega⟩
  have hh : harmonicMass F≤harmonicMass (F \ I)+harmonicMass I := by
    unfold harmonicMass
    rw [← sum_union (show Disjoint (F \ I) I from
      disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      by_cases h : x ∈ I <;> simp [hx,h]
    intros; positivity

  linarith

end
end SelectiveNormality
end
