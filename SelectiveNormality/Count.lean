module

public import SelectiveNormality.Parent

/-! # The required upper count on every prefix -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Count a positive integer prefix without a rounding convention at the upper endpoint. -/
def hits (S : Set ℕ) (x : ℕ) := (Ioc 0 x).filter (·∈S)

/-- Shells reaching beyond the square-root split and beginning below x. -/
def active (x : ℕ) := (range (Nat.log 2 x+1)).filter fun n => x<(2^(n+1))^2

variable {x n a : ℕ} {S : Set ℕ}

theorem active_log (hx : 1<x) (hn : n∈active x) :
    log (log x) ≤ 3*thinning n := by
  have hb : (1:ℝ)<x := by exact_mod_cast hx
  have hu : (x:ℝ)≤((2:ℝ)^(n+1))^2 := by exact_mod_cast (mem_filter.mp hn).2.le
  have hm := log_le_log (by positivity) hu
  rw [log_pow,log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hm
  have ht : (n:ℝ)+1 ≤ (2:ℝ)^thinning n :=
    by exact_mod_cast Nat.lt_pow_succ_log_self (show 1<2 by decide) n
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl : log x ≤ (2:ℝ)^(thinning n+1) := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤(n:ℝ)+1)]
  refine (log_le_log (log_pos hb) hl).trans ?_
  rw [log_pow,Nat.cast_add,Nat.cast_one]
  have hi : (1:ℝ)≤thinning n := by exact_mod_cast (show 1≤thinning n from Nat.succ_pos _)
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤(thinning n:ℝ)+1)]

theorem active_primes (hx : 1<x) (a : ℕ) :
    (active x).biUnion (shell 8 a) ⊆ (2*x).primesLE := by
  intro p hp
  obtain ⟨n,hn,hm⟩ := mem_biUnion.mp hp
  have he := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)
  have hl := (Nat.pow_le_pow_right (show 0<2 by decide) he).trans
    (Nat.pow_log_le_self _ (show x≠0 by omega))
  obtain ⟨_,hb,hp,_⟩ := shell_info hm
  rw [pow_succ] at hb
  exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩

theorem active_count (hx : 1<x) (a : ℕ) :
    (#((active x).biUnion (part a)):ℝ)*log (log x) ≤ 3*#(2*x).primesLE := by
  have hc : (#((active x).biUnion (shell 8 a)):ℝ)≤#(2*x).primesLE :=
    by exact_mod_cast card_le_card (active_primes hx a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤3))
  rw [card_biUnion (part_disjoint a _),card_biUnion (shell_disjoint a _),
    Nat.cast_sum,Nat.cast_sum,sum_mul,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hi : thinning n*#(part a n)≤#(shell 8 a n) := by rw [part_size];exact Nat.mul_div_le _ _
  have he : (thinning n:ℝ)*#(part a n)≤#(shell 8 a n) := by exact_mod_cast hi
  linarith [mul_le_mul_of_nonneg_left (active_log hx hn) (Nat.cast_nonneg (α:=ℝ) #(part a n))]

theorem cover_hits (hS : S ⊆ sparse a) (x : ℕ) :
    #(hits S x) ≤ x.sqrt + #((active x).biUnion (part a)) := by
  have hs : hits S x ⊆ Ioc 0 x.sqrt ∪ (active x).biUnion (part a) := by
    intro p hp
    obtain ⟨hh,h⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hh
    obtain ⟨n,hn⟩ := hS h
    obtain ⟨hl,hu,_⟩ := shell_info (part_shell _ _ hn)
    rcases le_or_gt (p*p) x with hb|hb
    · exact mem_union_left _ (mem_Ioc.mpr ⟨h1,Nat.le_sqrt.mpr hb⟩)
    refine mem_union_right _ (mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (hl.le.trans h2))),?_⟩,hn⟩)
    rw [sq]
    exact hb.trans_le (Nat.mul_le_mul hu hu)
  exact (card_le_card hs).trans (by simpa using card_union_le (Ioc 0 x.sqrt) ((active x).biUnion (part a)))

end
end SelectiveNormality
end
