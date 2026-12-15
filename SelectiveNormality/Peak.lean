module

public import SelectiveNormality.Factorials

/-! # Bounding total valuation by comparison with a maximizer -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {N p i k a : ℕ} {d : ℤ}

theorem value_eq (hd : d∈original) (i : ℕ) :
    (value d i : ℤ)=((i:ℤ)+2)^2-d := by
  have hh := (small_from_original hd).1
  rw [value,trace,Int.toNat_of_nonneg]
  · push_cast; rfl
  · push_cast;have hu : d≤2 := by omega
    nlinarith [Int.natCast_nonneg i]

theorem value_bounds (hd : d∈original) (hi : i<N) :
    (i+1)^2 ≤ value d i ∧ value d i ≤ high N := by
  have hh := (small_from_original hd).1
  have hl : -2≤d := by omega
  have hu : d≤2 := by omega
  unfold high
  zify
  rw [value_eq hd]
  have ht : ((i:ℤ)+2)^2≤((N:ℤ)+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by omega) 2
  constructor <;> nlinarith

theorem value_pos (hd : d∈original) (i : ℕ) : 0<value d i :=
  lt_of_lt_of_le (by positivity) (value_bounds hd (Nat.lt_succ_self i)).1

/-- All common divisors divide a product of one distance and one sum. -/
theorem common_divides (hd : d∈original) (hi : a∣value d i) (hk : a∣value d k) :
    a ∣ gap i k * (k+3+i+1) := by
  have he : (a:ℤ) ∣ (value d i:ℤ)-(value d k:ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hi) (Int.natCast_dvd_natCast.mpr hk)
  rw [value_eq hd,value_eq hd] at he
  rw [← Int.natCast_dvd_natCast]
  rcases le_total k i with h|h
  · rw [show gap i k=i-k by unfold gap;omega]
    push_cast [h]
    convert he using 1
    ring
  · rw [show gap i k=k-i by unfold gap;omega]
    push_cast [h]
    convert dvd_neg.mpr he using 1
    ring

theorem weighted_power (hp : p.Prime) {m n : ℕ} (h : p^m≤n) :
    (m:ℝ)*log p ≤ log n := by
  have := hp.pos
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

/-- There are only two logarithmic boundary charges per prime, for every p including two. -/
theorem peak (hd : d∈original) (hn : 0<N) (hp : p.Prime) :
    ∑ i ∈ range N, ((value d i).factorization p:ℝ)*log p ≤
      2*(N.factorial.factorization p:ℝ)*log p+2*log (high N) := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range N) (fun i => (value d i).factorization p)
    (nonempty_range_iff.mpr hn.ne')
  have h (i : ℕ) (hi : i∈range N) :
      (value d i).factorization p ≤ (gap i k).factorization p +
        (k+3+i+1).factorization p + if i=k then (value d k).factorization p else 0 := by
    by_cases he : i=k
    · simp [he]
    have hg : 0<gap i k := by unfold gap;omega
    have hv := common_divides hd (Nat.ordProj_dvd (value d i) p)
      ((hp.pow_dvd_iff_le_factorization (value_pos hd k).ne').mpr (hmax i hi))
    have hle := (hp.pow_dvd_iff_le_factorization (by positivity :
      gap i k * (k+3+i+1) ≠ 0)).mp hv
    rw [Nat.factorization_mul hg.ne' (by omega),Finsupp.add_apply] at hle
    simpa [he] using hle
  have hv := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left hk,shift_sum p N (k+3)] at hv
  have hkn := mem_range.mp hk
  have hb := gap_sum hp hkn
  have hc : (∑ i ∈ range N,(value d i).factorization p) ≤
      2*N.factorial.factorization p + ((k+3+N).choose N).factorization p +
        (value d k).factorization p := by omega
  have hm := weighted_power hp ((Nat.ordProj_le p (value_pos hd k).ne').trans
    (value_bounds hd hkn).2)
  have hbig : k+3+N≤high N := by unfold high;nlinarith
  have hh := weighted_power hp ((Nat.pow_factorization_choose_le (p:=p) (k:=N)
    (show 0<k+3+N by omega)).trans hbig)
  rw [← sum_mul]
  have hd' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
    (log_natCast_nonneg p)
  push_cast at hd'
  linarith

end
end SelectiveNormality
end
