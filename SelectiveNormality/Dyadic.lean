module

public import SelectiveNormality.Double

/-! # A sparse parent reservoir from integer dyadic shells -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Thinning factor on the nth shell. -/
def thinning (n : ℕ) := Nat.log 2 n+1

/-- Keep the first floor of the shell size divided by the thinning factor. -/
def part (a n : ℕ) :=
  (((shell 8 a n).sort (·≤·)).take (#(shell 8 a n)/thinning n)).toFinset

/-- A particular parent, independent of the input, the tolerance and the prefix. -/
def sparse (a : ℕ) : Set ℕ := {p | ∃ n, p∈part a n}

variable {a p n : ℕ}

theorem part_size (a n : ℕ) : #(part a n)=#(shell 8 a n)/thinning n := by
  unfold part
  rw [List.toFinset_card_of_nodup,List.length_take,length_sort,min_eq_left (Nat.div_le_self _ _)]
  exact (sort_nodup _ _).sublist (List.take_sublist _ _)

theorem part_shell (a n : ℕ) : part a n ⊆ shell 8 a n := by
  intro p hp
  exact (mem_sort (·≤·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))

theorem shell_info (h : p∈shell 8 a n) :
    2^n<p ∧ p≤2^(n+1) ∧ p.Prime ∧ p ≡ a [MOD 8] := by
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  exact ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2,hp⟩

theorem shell_disjoint (a : ℕ) (I : Finset ℕ) :
    (I:Set ℕ).PairwiseDisjoint (shell 8 a) := by
  intro m _ n _ he
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨h1,h2,_⟩ := shell_info hp
  obtain ⟨h3,h4,_⟩ := shell_info hq
  rcases lt_or_gt_of_ne he with h|h
  · exact h3.not_ge (h2.trans (Nat.pow_le_pow_right (by decide) h))
  exact h1.not_ge (h4.trans (Nat.pow_le_pow_right (by decide) h))

theorem part_disjoint (a : ℕ) (I : Finset ℕ) : (I:Set ℕ).PairwiseDisjoint (part a) :=
  fun _ hm _ hn he => (shell_disjoint a I hm hn he).mono (part_shell _ _) (part_shell _ _)

/-- Condensation leaves exactly the shifted harmonic series. -/
theorem thin_series :
    ¬Summable (fun n : ℕ => 1 / ((n:ℝ)*thinning n)) := by
  intro h
  have ht := (summable_condensed_iff_of_nonneg (f:=fun n : ℕ => 1/((n:ℝ)*thinning n))
    (fun n => by positivity) (by
      intro m n hm hn
      have hx : 0<thinning m := Nat.succ_pos _
      have hy : thinning m≤thinning n := Nat.succ_le_succ (Nat.log_mono_right hn)
      exact one_div_le_one_div_of_le (by positivity) (by gcongr))).mpr h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine ht.congr fun k => ?_
  simp only [thinning,Nat.log_pow (show 1<2 by decide),Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_one]
  field_simp

/-- Rounding the cardinality down costs at most one extra reciprocal per shell. -/
theorem part_compare (a n : ℕ) :
    primeWeight 8 a n ≤ 2*thinning n*(harmonicMass (part a n)+(1/2:ℝ)^n) := by
  have hu : primeWeight 8 a n ≤ #(shell 8 a n)*(1/2:ℝ)^n := by
    unfold primeWeight
    calc
      _ ≤ ∑ _ ∈ shell 8 a n, (1/2:ℝ)^n := by
        refine sum_le_sum fun p hp => ?_
        rw [div_pow,one_pow]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (shell_info hp).1.le)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hl : #(part a n)*(1/2:ℝ)^n ≤ 2*harmonicMass (part a n) := by
    rw [harmonicMass,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have h := shell_info (part_shell a n hp)
    have ht : 0<(p:ℝ) := by exact_mod_cast h.2.2.1.pos
    have hb : (p:ℝ)≤(2:ℝ)^(n+1) := by exact_mod_cast h.2.1
    rw [pow_succ] at hb
    rw [div_pow,one_pow]
    field_simp
    linarith
  have hb : (#(shell 8 a n):ℝ)≤thinning n*((#(part a n):ℝ)+1) := by
    have hm := Nat.mod_lt (#(shell 8 a n)) (show 0<thinning n from Nat.succ_pos _)
    have hh := Nat.div_add_mod (#(shell 8 a n)) (thinning n)
    rw [part_size]
    norm_cast
    rw [mul_add,mul_one]
    omega
  refine hu.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (thinning n)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (thinning n)) (by positivity : (0:ℝ)≤(1/2:ℝ)^n)]

end
end SelectiveNormality
end
