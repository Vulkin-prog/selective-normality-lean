module

public import SelectiveNormality.Half

/-! # One private prime per quadratic value and one loss per removed prime -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {N K i j p q R : ℕ} {d : ℤ}

theorem quadratic_private (hd : d∈original) (hi : i<N) (hj : j<N)
    (hp : p.Prime) (hb : 2*N+2<p) (h1 : p∣value d i) (h2 : p∣value d j) : i=j := by
  rcases hp.dvd_mul.mp (common_divides hd h1 h2) with h|h
  · by_contra hne
    have := Nat.le_of_dvd (by unfold gap;omega : 0<gap i j) h
    unfold gap at this; omega
  · have := Nat.le_of_dvd (by omega : 0<j+3+i+1) h
    omega

theorem high_lt (hi : i<N) (hp : 2*N+2<p) (hq : 2*N+2<q) : high N<p*q := by
  unfold high
  have h : 0<N := by omega
  nlinarith [Nat.mul_le_mul hp.le hq.le]

/-- All three assertions about private prime factors in Lemma 8.3 hold already above 2N+2. -/
theorem one_pivot (hd : d∈original) (hi : i<N) (hp : p.Prime)
    (hb : 2*N+2<p) (hv : p∣value d i) :
    (value d i).factorization p=1 ∧
    (∀ q : ℕ, q.Prime → 2*N+2<q → q∣value d i → q=p) ∧
    (∀ j<N, p∣value d j → j=i) := by
  have hh := value_pos hd i
  have hu := (value_bounds hd hi).2
  refine ⟨?_,?_,fun j hj hj' => quadratic_private hd hj hi hp hb hj' hv⟩
  · have hl := hp.factorization_pos_of_dvd hh.ne' hv
    by_contra he
    have h2 := (hp.pow_dvd_iff_le_factorization hh.ne').mpr
      (show 2≤(value d i).factorization p by omega)
    rw [sq] at h2
    exact (high_lt hi hb hb).not_ge ((Nat.le_of_dvd hh h2).trans hu)
  · intro q hq hqb hqv
    by_contra hne
    have h2 := ((Nat.coprime_primes hq hp).mpr hne).mul_dvd_of_dvd_of_dvd hqv hv
    exact (high_lt hi hqb hb).not_ge ((Nat.le_of_dvd hh h2).trans hu)

/-- A higher threshold can cost at most one site per newly excluded prime.
The old threshold need only be at least 2N+2. -/
theorem discarded (hd : d∈original) {L : ℕ} (hl : 2*N+2≤L) (K R : ℕ) :
    #(giants d N L R \ giants d N K R) ≤ #(K.primesLE \ L.primesLE) := by
  let D := giants d N L R \ giants d N K R
  have h (i : D) : ∃ p ∈ K.primesLE \ L.primesLE, p.Prime ∧ L<p ∧ p∣value d i := by
    obtain ⟨hi,hno⟩ := mem_sdiff.mp i.property
    obtain ⟨hin,hri,p,hp,hb⟩ := mem_filter.mp hi
    have hpk : p≤K := le_of_not_gt fun hgt =>
      hno (mem_filter.mpr ⟨hin,hri,p,hp,hgt⟩)
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨p,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpk,hpp⟩,
      fun he => hb.not_ge (Nat.mem_primesLE.mp he).1⟩,hpp,hb,Nat.dvd_of_mem_primeFactors hp⟩
  choose f hf hp hb hv using h
  have hi (i : D) : i.val<N := mem_range.mp (mem_filter.mp (mem_sdiff.mp i.property).1).1
  apply card_le_card_of_injective (f:=fun i : D => (⟨f i,hf i⟩ : ↥(K.primesLE \ L.primesLE)))
  intro i j he
  have heq : f i=f j := congrArg Subtype.val he
  exact Subtype.ext (quadratic_private hd (hi i) (hi j) (hp i) (hl.trans_lt (hb i))
    (hv i) (heq ▸ hv j))

/-- The estimate is uniform over arbitrary deleted prefixes and thresholds. -/
theorem private_uniform (hd : d∈original) {β : ℝ} (hb : 0≤β) (hb' : β<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ K R : ℕ, β*N ≤ (#(giants d N K R):ℝ)+R+
      #(K.primesLE \ (2*N+2).primesLE) := by
  let α := (β+1/2)/2
  have ha : β<α := by unfold α;linarith
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp few_primes
  filter_upwards [with_error hd (hb.trans ha.le) (show α<1/2 by unfold α;linarith),
    ht.eventually (eventually_ge_atTop (16/(α-β))),eventually_ge_atTop M,
    eventually_ge_atTop 1] with N h he hm hn
  intro K R
  let L := 2*N+2
  have hL : N≤L := by unfold L;omega
  have hcount : 2*(#L.primesLE:ℝ) ≤ (α-β)*N := by
    have hx := hM L (hm.trans hL)
    have hy := log_le_log (by positivity : (0:ℝ)<N) (Nat.cast_le.mpr hL)
    have hz : (L:ℝ)≤4*N := by exact_mod_cast (show L≤4*N by unfold L;omega)
    have hr : 0<α-β := by linarith
    have ht' : 16/(α-β) ≤ log L := le_trans he hy
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<16/(α-β) by positivity)
    have hc := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) #L.primesLE)
    rw [mul_comm (α-β) (N:ℝ),mul_assoc (N:ℝ),mul_div_cancel₀ _ hr.ne']
    linarith
  have hg := h L R hL
  have hu : #(giants d N L R) ≤ #(K.primesLE \ L.primesLE) + #(giants d N K R) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (discarded hd (le_refl L) K R) _)
  have hu' : (#(giants d N L R):ℝ) ≤ (#(K.primesLE \ L.primesLE):ℝ) + #(giants d N K R) :=
    by exact_mod_cast hu
  change β*N ≤ (#(giants d N K R):ℝ)+R+#(K.primesLE \ L.primesLE)
  linarith

end
end SelectiveNormality
end
