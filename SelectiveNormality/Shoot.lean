module

public import SelectiveNormality.Diagonal

/-! # Forcing a mean away from a prescribed centre -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Mean along the target trace, with exactly the N arguments from 2 through N+1. -/
def avg (d : ℤ) (f : ℕ → ℤ) (N : ℕ) := (∑ i∈range N,(f (value d i):ℝ))/N

/-- The finite mask needed to force an exposed sign on every available pivot. -/
def shot (I : Finset ℕ) (p : ℕ → ℕ) (d : ℤ) (s : ℤ)
    (A : Finset ℕ) (f : ℕ → ℤ) :=
  (errors I (value d) (fun _ => s) (flip A f)).image p

/-- Prefer the plus branch when it suffices to avoid the forbidden interval. -/
def shoot (I : Finset ℕ) (p : ℕ → ℕ) (d : ℤ) (A : Finset ℕ) (N : ℕ)
    (a : ℝ) (f : ℕ → ℤ) :=
  let s : ℤ := if a+(#I:ℝ)/N ≤ avg d (flip A (flip (shot I p d 1 A f) f)) N then 1 else -1
  flip (shot I p d s A f) f

/-- The finite data needed for independent sign prescriptions. -/
def Pivots (d : ℤ) (N : ℕ) (I : Finset ℕ) (p : ℕ → ℕ) (Y : ℝ) :=
  I ⊆ range N ∧
  (∀ i∈I, p i∈(value d i).primeFactors ∧ Odd ((value d i).factorization (p i)) ∧ Y<p i) ∧
  (∀ i<N, ∀ j∈I, p j ∣ value d i → j=i)

variable {d : ℤ} {N : ℕ} {f g : ℕ → ℤ} {p : ℕ → ℕ} {Y : ℝ} {I : Finset ℕ}

theorem flips_commute (A E : Finset ℕ) (f : ℕ → ℤ) :
    flip A (flip E f)=flip E (flip A f) := by
  ext n
  simp only [flip]
  ring

theorem landing (hp : Pivots d N I p Y) (hf : Signs f) (A : Finset ℕ)
    {s : ℤ} (hs : s=1 ∨ s= -1) {i : ℕ} (hi : i<N) :
    flip A (flip (shot I p d s A f) f) (value d i) =
      if i∈I then s else flip A f (value d i) := by
  rw [flips_commute]
  split
  · exact repair_image (flip_signs hf A) I (value d) (fun _ => s) p (fun _ _ => hs)
      hp.2.1 (fun k hk => hp.2.2 k (mem_range.mp (hp.1 hk))) i ‹i∈I›
  · apply flip_away
    intro q hq hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have h := (mem_filter.mp hj).1
    exact ‹i∉I› (hp.2.2 i hi j h hh ▸ h)

/-- The two attainable means differ by twice the exact proportion of pivots. -/
theorem separation (hp : Pivots d N I p Y) (hf : Signs f) (A : Finset ℕ) :
    avg d (flip A (flip (shot I p d 1 A f) f)) N -
      avg d (flip A (flip (shot I p d (-1) A f) f)) N = 2*((#I:ℝ)/N) := by
  unfold avg
  rw [←sub_div,←sum_sub_distrib]
  have h : (range N).filter (·∈I)=I := by rw [filter_mem_eq_inter,inter_eq_right.mpr hp.1]
  rw [show 2*((#I:ℝ)/N)=(∑ _i∈range N with _i∈I, (2:ℝ))/N by
    rw [h,sum_const,nsmul_eq_mul];ring,sum_filter]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [landing hp hf A (Or.inl rfl) (mem_range.mp hi),landing hp hf A (Or.inr rfl) (mem_range.mp hi)]
  split <;> norm_num

/-- A deterministic choice repels an arbitrary real centre. -/
theorem repel (hp : Pivots d N I p Y) (hf : Signs f) (A : Finset ℕ) (a : ℝ) :
    (#I:ℝ)/N ≤ |avg d (flip A (shoot I p d A N a f)) N-a| := by
  have h := separation hp hf A
  unfold shoot
  dsimp only
  split
  · exact le_trans (by linarith : _ ≤ avg d (flip A (flip (shot I p d 1 A f) f)) N-a)
      (le_abs_self _)
  · exact le_trans (by linarith : _ ≤ -(avg d (flip A (flip (shot I p d (-1) A f) f)) N-a))
      (neg_le_abs _)

end
end SelectiveNormality
end
