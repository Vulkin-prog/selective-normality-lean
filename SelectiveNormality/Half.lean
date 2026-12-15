module

public import SelectiveNormality.Reserve

/-! # A half-density bound with simultaneous finite cutoff and prefix costs -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {N R K : ℕ} {d : ℤ}

theorem log_high (hn : 0<N) : log (high N) ≤ 2*log N+log 6 := by
  have h : (high N:ℝ)≤(N:ℝ)^2*6 := by
    exact_mod_cast (show high N≤N^2*6 by unfold high;nlinarith)
  have hh : 0<high N := by unfold high;omega
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by norm_num),log_pow] at he
  norm_num at he
  exact he

theorem prefix_loss (d : ℤ) (N K R : ℕ) :
    #(giants d N K 0) ≤ #(giants d N K R)+R := by
  have hs : giants d N K 0 ⊆ giants d N K R ∪ range R := by
    intro i hi
    obtain ⟨hn,_,hp⟩ := mem_filter.mp hi
    exact mem_union.mpr ((le_or_gt R i).imp (fun h => mem_filter.mpr ⟨hn,h,hp⟩)
      (fun h => mem_range.mpr h))
  exact (card_le_card hs).trans (by simpa using card_union_le (giants d N K R) (range R))

theorem log_solve {A V L n C α β : ℝ} (hn : 0≤n) (hA : 0≤A)
    (hl : 0<L) (hv : V≤2*L+log 6) (hb : β≤1)
    (h : 2*(α*n*L-n*C)≤A*V) (hx : 2*C+log 6≤2*(α-β)*L) :
    β*n≤A := by
  by_cases har : n≤A
  · exact (mul_le_of_le_one_left hn hb).trans har
  have h1 := h.trans (mul_le_mul_of_nonneg_left hv hA)
  have h2 := mul_le_mul_of_nonneg_right hx hn
  have h3 := mul_le_mul_of_nonneg_right (le_of_not_ge har) (log_nonneg (by norm_num : (1:ℝ)≤6))
  apply le_of_mul_le_mul_right _ hl
  linarith

/-- Uniformity in both the cutoff and the discarded prefix, before prime-counting estimates. -/
theorem with_error (hd : d∈original) {β : ℝ} (hb : 0≤β) (hb' : β<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ K R : ℕ, N≤K →
      β*N ≤ (#(giants d N K R):ℝ)+R+2*#K.primesLE := by
  let α := (β+1/2)/2
  have ha : β<α := by unfold α;linarith
  obtain ⟨C,_,h⟩ := reserve_lower hd (hb.trans ha.le) (show α<1/2 by unfold α;linarith)
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((2*C+log 6)/(2*(α-β)))),
    ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hN hL hn
  intro K R hK
  have hc := (div_le_iff₀ (by linarith : 0<2*(α-β))).mp hN
  have hA := (mul_le_mul_of_nonneg_left (h N hn) (by norm_num : (0:ℝ)≤2)).trans
    (balance hd hn hK)
  refine (log_solve (Nat.cast_nonneg _) (by positivity) hL (log_high hn)
    (by linarith : β≤1) hA (by linarith)).trans ?_
  gcongr
  exact_mod_cast prefix_loss d N K R

/-- Prime number theorem at the trivial modulus, in a form without notation for prime counting. -/
theorem few_primes :
    ∀ᶠ n : ℕ in atTop, (#n.primesLE:ℝ)*log n ≤ 2*n := by
  have ht := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (Nat.coprime_one_right 1)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (Iio_mem_nhds
      (show (↑((1:ℕ).totient):ℝ)⁻¹<2 by norm_num)),eventually_gt_atTop 0] with n h hn
  have he : (Ioc 0 ⌊(n:ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 1])=n.primesLE := by
    ext p
    simp only [Nat.floor_natCast,mem_filter,mem_Ioc,Nat.mem_primesLE,Nat.modEq_one,and_true]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  simp only [Function.comp_apply,he] at h
  exact ((div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp h).le

end
end SelectiveNormality
end
