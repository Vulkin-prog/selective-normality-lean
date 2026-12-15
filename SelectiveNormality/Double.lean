module

public import SelectiveNormality.FullMasks

/-! # Unit oscillation by enumerating rational centres -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- The range can be tested by countably many forbidden intervals. -/
theorem centres (v : ℕ → ℝ) (hb : ∀ n, |v n|≤1)
    (h : ∀ q : ℚ, ∀ᶠ j : ℕ in atTop, ∃ N : ℕ, j<N ∧
      1/2-1/((j:ℝ)+1) ≤ |v N-q|) :
    1≤width v := by
  have h1 := isBoundedUnder_of_eventually_le (u:=v) (f:=atTop)
    (Eventually.of_forall fun n => (abs_le.mp (hb n)).2)
  have h2 := isBoundedUnder_of_eventually_ge (u:=v) (f:=atTop)
    (Eventually.of_forall fun n => (abs_le.mp (hb n)).1)
  by_contra! hs
  unfold width at hs
  obtain ⟨q,hq,hl⟩ := exists_rat_btwn (show limsup v atTop-1/2<liminf v atTop+1/2 by linarith)
  obtain ⟨x,hx,hx'⟩ := exists_between hq
  obtain ⟨y,hy,hy'⟩ := exists_between hl
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_lt_of_limsup_lt
    (by linarith : limsup v atTop < x+1/2) h1).and
    (eventually_lt_of_lt_liminf (by linarith : y-1/2<liminf v atTop) h2))
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  obtain ⟨j,⟨N,hn,he⟩,hj,hx'',hy''⟩ := ((h q).and ((eventually_ge_atTop M).and
    ((ht.eventually (Iio_mem_nhds (sub_pos.mpr hx'))).and
      (ht.eventually (Iio_mem_nhds (sub_pos.mpr hy)))))).exists
  obtain ⟨hu,hd⟩ := hM N (hj.trans hn.le)
  apply he.not_gt
  change 1/((j:ℝ)+1) < (q:ℝ)-x at hx''
  change 1/((j:ℝ)+1) < y-(q:ℝ) at hy''
  rw [abs_lt]
  constructor <;> linarith

/-- One free reservoir and one continuous transformation work simultaneously for all
three target traces. Compared with Theorem 8.1 the guaranteed oscillation is doubled. -/
theorem doubled {S : Set ℕ} (hs : Rich S) (B : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ D : Set ℕ, Rich D ∧ (∀ p∈D, p.Prime ∧ p∈S ∧ 2*B<p) ∧
      ∃ F : Program, LocalMap F ∧ ∀ f, Signs f →
        Signs (F f) ∧ Budget f (F f) (ε/2) ∧ (∀ n≤B, F f n=f n) ∧
        (∀ p∈D, F f p=f p) ∧
        ∀ d∈original, ∀ A, FiniteOutside D A → 1≤width (avg d (mask A (F f))) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat ℚ
  obtain ⟨X,E,L,G,h⟩ := schedule hs B he (fun i => a i)
  refine ⟨exposed E,?_,fun _ => eligible h,result G,?_,fun f hf => ?_⟩
  · apply (rich_iff _).mpr
    intro x
    obtain ⟨P,hp,ht⟩ := unbounded h x
    exact ⟨P,fun q hq => ⟨(eligible h (hp q hq)).1,hp q hq⟩,ht⟩
  · exact fun N => ⟨2*X N,fun _ g => oracle_use h N g⟩
  obtain ⟨hu,hv,hw,hg⟩ := nearby h he hf
  refine ⟨hu,hv,hw,hg,fun d hd A hA => centres _ (avg_bounded hd (mask_signs A hu)) ?_⟩
  intro q
  obtain ⟨i,rfl⟩ := ha q
  exact forever h hf hd hA i

end
end SelectiveNormality
end
