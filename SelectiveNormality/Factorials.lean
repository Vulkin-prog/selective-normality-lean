module

public import SelectiveNormality.Fibre
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-! # A two-factorial bound for quadratic differences -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {p i k N : ℕ}

/-- Quadratic observations indexed from zero, corresponding to n=2 through N+1. -/
def value (d : ℤ) (i : ℕ) := trace d (i+2)

/-- The uniform envelope for the first N positive observations. -/
def high (N : ℕ) := (N+1)^2+2

/-- Sites with a prime beyond the cutoff, after discarding the first R indices. -/
def giants (d : ℤ) (N K R : ℕ) :=
  (range N).filter fun i => R ≤ i ∧ ∃ p ∈ (value d i).primeFactors, K<p

/-- Primes in the complementary splitting classes. -/
def missing (d : ℤ) (K : ℕ) := K.primesLE.filter fun p => ¬ IsSquare (d:ZMod p)

/-- Logarithmic mass from primes which cannot divide a trace value. -/
def reserve (d : ℤ) (N : ℕ) :=
  ∑ p ∈ missing d N, (N.factorial.factorization p:ℝ)*log p

/-- Integer distance between two indices. -/
def gap (i k : ℕ) := k-i+(i-k)

theorem ord_dvd {a b : ℕ} (hp : p.Prime) (hb : 0<b) (h : a∣b) :
    a.factorization p≤b.factorization p := by
  exact (hp.pow_dvd_iff_le_factorization hb.ne').mp
    (dvd_trans (Nat.ordProj_dvd a p) h)

theorem factorial_sum (p n : ℕ) :
    ∑ i ∈ range n, (i+1).factorization p = n.factorial.factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.factorization_mul (by omega)
      (Nat.factorial_ne_zero _),Finsupp.add_apply,add_comm]

theorem gap_sum (hp : p.Prime) (hk : k<N) :
    (∑ i ∈ range N, (gap i k).factorization p) ≤ N.factorial.factorization p := by
  have hleft : (∑ i ∈ range k,(gap i k).factorization p) = k.factorial.factorization p := by
    rw [← factorial_sum,← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show gap (k-1-i) k=i+1 by unfold gap;omega]
  have hright : (∑ i ∈ range (N-k), (gap (k+i) k).factorization p) ≤
      (N-k).factorial.factorization p := by
    have e (i) : gap (k+i) k=i := by unfold gap;omega
    simp_rw [e]
    apply le_trans (sum_le_sum_of_subset (range_mono (Nat.le_succ (N-k))))
    rw [sum_range_succ',factorial_sum]
    simp
  have h := ord_dvd hp (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial hk.le)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at h
  have he := sum_range_add (fun i => (gap i k).factorization p) k (N-k)
  rw [Nat.add_sub_of_le hk.le,hleft] at he
  rw [he]
  omega

/-- The positive sums with one fixed index form a rising factorial. -/
theorem shift_sum (p n a : ℕ) :
    (∑ i ∈ range n, (a+i+1).factorization p) =
      n.factorial.factorization p + ((a+n).choose n).factorization p := by
  have h := sum_range_add (fun i => (i+1).factorization p) a n
  rw [factorial_sum,factorial_sum] at h
  have hc := Nat.choose_pos (show n≤a+n by omega)
  have hf : (a+n).factorial.factorization p =
      (((a+n).choose n * a.factorial) * n.factorial).factorization p :=
    by rw [Nat.add_choose_mul_factorial_mul_factorial]
  rw [Nat.factorization_mul (Nat.mul_pos hc (Nat.factorial_pos _)).ne' (Nat.factorial_ne_zero _),
    Nat.factorization_mul hc.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply,Finsupp.add_apply] at hf
  omega

end
end SelectiveNormality
end
