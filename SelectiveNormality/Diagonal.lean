module

/- Adapted from sparse-prime-surgery-lean, SparseSurgery/Diagonal.lean, by Brice Pouly.
   Apache-2.0, commit d0a39b93dac453718c332e159e683f47decd93b4. See docs/reuse.json. -/

public import SelectiveNormality.Blocks
public import SelectiveNormality.Cost

/-! # One output preserving all the chosen finite tests -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
public section


variable {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} {f : ℕ → ℤ} {ε : ℝ}

theorem fixed_at (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) {m k n : ℕ} (hm : m≤k)
    (hn : n≤2*X m) : u k n=u m n := by
  induction k, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (ha k n (by have := hx.monotone hk;omega)).trans ih

theorem diagonal_eq (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) (i n : ℕ) (hn : n ≤ 2*X i) :
    u n n=u i n := by
  rcases le_total i n with h|h
  · exact fixed_at hx ha h hn
  exact (fixed_at hx ha h (by have : n ≤ X n := hx.id_le n;omega)).symm

theorem diagonal_signs (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) (hu : ∀ i, Signs (u i)) :
    Signs (fun n => u n n) := by
  refine ⟨(hu 0).1,fun n hn => (hu n).2.1 _ hn,?_⟩
  intro a b
  let i := a+b+a*b
  have hi : i ≤ X i := hx.id_le i
  dsimp only
  unfold i at hi
  rw [diagonal_eq hx ha i (a*b) (by unfold i;omega),
    diagonal_eq hx ha i a (by unfold i;omega),diagonal_eq hx ha i b (by unfold i;omega),
    (hu i).2.2]

theorem diagonal_cost (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n)
    (he : 0<ε) (hb : ∀ i, Budget (u i) (u (i+1)) (ε/2^(i+2))) :
    Budget (u 0) (fun n => u n n) (ε/2) := by
  have h (k) : Budget (u 0) (u k) (ε/2-ε/2^(k+1)) := by
    induction k with
    | zero => exact budget_refl _ (by norm_num)
    | succ i ih =>
      rw [show ε/2-ε/2^(i.succ+1)=ε/2-ε/2^(i+1)+ε/2^(i+2) by
        simp only [Nat.succ_eq_add_one,pow_add];ring]
      exact triangle ih (hb i)
  intro P
  obtain ⟨k,hk⟩ := P.exists_nat_subset_range
  rw [price_eq]
  have heq : (∑ p ∈ P, charge (u 0) (fun n => u n n) p) =
      price (u 0) (u k) P := by
    rw [price_eq]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.mp (hk hp)
    unfold charge
    dsimp only
    simp only [diagonal_eq hx ha k p (by have : k ≤ X k := hx.id_le k;omega)]
  rw [heq]
  exact (h k P).trans (sub_le_self _ (by positivity))

end
end SelectiveNormality
end
