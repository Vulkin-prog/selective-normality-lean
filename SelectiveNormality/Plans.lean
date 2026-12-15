module

public import SelectiveNormality.Shoot

/-! # Local source maps with uniform budgets -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- A source transformation on the whole space of sign oracles. -/
abbrev Program := (ℕ → ℤ) → ℕ → ℤ

/-- Sparse replacement above a protected input, with a uniform bound on oracle use. -/
def Plan (T U : ℕ) (r : ℝ) (G : Program) :=
  T≤U ∧
  (∀ f, Signs f → Signs (G f) ∧ Budget f (G f) r ∧ ∀ n≤2*T, G f n=f n) ∧
  (∀ f, ∀ p : ℕ, p.Prime → 2*U<p → G f p=f p) ∧
  ∀ m, U≤m → ∀ f g, (∀ n≤2*m, f n=g n) → ∀ n≤2*m, G f n=G g n

/-- A persistent finite witness at the requested precision. -/
def Test (d : ℤ) (j U : ℕ) (A : Finset ℕ) (a : ℝ) (f : ℕ → ℤ) :=
  ∃ N : ℕ, j<N ∧ high N ≤ 2*U ∧ 1/2-1/((j:ℝ)+1) ≤ |avg d (flip A f) N-a|

/-- Each tail can supply a finite block of reciprocal mass at least one. -/
def Rich (S : Set ℕ) :=
  ∀ T : ℕ, ∃ F : Finset ℕ, (∀ p∈F, p.Prime ∧ p∈S ∧ T<p) ∧ 1≤harmonicMass F

/-- An instruction may expose more prime signs, then uses only primes above them. -/
def Stage (S : Set ℕ) (ε : ℝ) (a : ℕ → ℝ) (j X : ℕ) (E : Finset ℕ)
    (U : ℕ) (D : Finset ℕ) (L : ℕ) (G : Program) :=
  X<L ∧ (∀ p∈D, p≤2*L) ∧ E ⊆ D ∧
  (∀ p ∈ D, p∉E → p.Prime ∧ p∈S ∧ 2*X<p) ∧
  harmonicMass E+1≤harmonicMass D ∧ Plan L U (ε/2^(j+2)) G ∧
  ∀ f, Signs f → ∀ d∈original, ∀ A ⊆ D ∪ range (j+1), ∀ i≤j, Test d j U A (a i) (G f)

/-- The stages include the transformations themselves, uniformly in the source. -/
def Calendar (S : Set ℕ) (B : ℕ) (ε : ℝ) (a : ℕ → ℝ)
    (X : ℕ → ℕ) (E : ℕ → Finset ℕ) (L : ℕ → ℕ) (G : ℕ → Program) :=
  X 0=B ∧ E 0=∅ ∧ ∀ j, Stage S ε a j (X j) (E j) (X (j+1)) (E (j+1)) (L j) (G j)

/-- Free primes entering at any time. -/
def exposed (E : ℕ → Finset ℕ) : Set ℕ := {p | ∃ j, p∈E j}

variable {d : ℤ} {N T U V j : ℕ} {f g : ℕ → ℤ} {p : ℕ → ℕ}
  {Y r s a : ℝ} {I A : Finset ℕ} {G H : Program}

theorem avg_congr (hd : d∈original) (h : high N ≤ 2*U)
    (hf : ∀ n≤2*U, f n=g n) (A : Finset ℕ) :
    avg d (flip A f) N=avg d (flip A g) N := by
  unfold avg
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [flip,flip,hf _ ((value_bounds hd (mem_range.mp hi)).2.trans h)]

theorem persist (hd : d∈original) (ht : Test d j U A a f) (h : U≤V)
    (hg : ∀ n≤2*U, g n=f n) : Test d j V A a g := by
  obtain ⟨N,hn,hu,hx⟩ := ht
  exact ⟨N,hn,by omega,by rw [avg_congr hd hu hg]; exact hx⟩

theorem chain_plans (hg : Plan T U r G) (hh : Plan U V s H) :
    Plan T V (r+s) (H ∘ G) := by
  refine ⟨hg.1.trans hh.1,fun f hf => ?_,fun f p hp h =>
    (hh.2.2.1 _ _ hp h).trans (hg.2.2.1 f _ hp (by have := hh.1;omega)),fun m hm f g h =>
    hh.2.2.2 m hm _ _ (hg.2.2.2 m (hh.1.trans hm) f g h)⟩
  obtain ⟨hu,hc,hg'⟩ := hg.2.1 f hf
  obtain ⟨hv,hb,hh'⟩ := hh.2.1 (G f) hu
  exact ⟨hv,triangle hc hb,fun n hn => (hh' n (hn.trans (Nat.mul_le_mul_left 2 hg.1))).trans
    (hg' n hn)⟩

theorem shot_local (hd : d∈original) (hi : I ⊆ range N)
    (h : high N ≤ 2*U) (hf : ∀ n≤2*U, f n=g n) (s : ℤ) :
    shot I p d s A f=shot I p d s A g := by
  unfold shot errors
  congr 1
  apply filter_congr
  intro i hm
  rw [flip,flip,hf _ ((value_bounds hd (mem_range.mp (hi hm))).2.trans h)]

/-- A single shot is a plan whose radius, prefix and price do not depend on the input. -/
theorem plan_shot (hd : d∈original) (hp : Pivots d N I p Y)
    (hy : (2:ℝ)*T≤Y) (hy' : 0<Y) (hr : N/Y≤r) (hu : T≤U) (hu' : high N≤2*U)
    (A : Finset ℕ) (a : ℝ) :
    Plan T U r (shoot I p d A N a) := by
  refine ⟨hu,fun f hf => ?_,?_,fun m hm f g he => ?_⟩
  · have aux (s : ℤ) :
        Signs (flip (shot I p d s A f) f) ∧ Budget f (flip (shot I p d s A f) f) r ∧
        ∀ n≤2*T, flip (shot I p d s A f) f n=f n := by
      let E := shot I p d s A f
      have hl : ∀ q∈E, Y<q := by
        intro q hq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        exact (hp.2.1 i (mem_filter.mp hi).1).2.2
      have hc : #E≤N := card_image_le.trans ((card_filter_le _ _).trans
        ((card_le_card hp.1).trans (card_range N).le))
      refine ⟨flip_signs hf E,fun P => (flip_price f E P).trans
        ((cost_above hy' hl).trans ((div_le_div_of_nonneg_right
          (Nat.cast_le.mpr hc) hy'.le).trans hr)),fun n hn => flip_small hf ?_⟩
      intro q hq
      have hx : (2:ℝ)*T<q := hy.trans_lt (hl q hq)
      exact hn.trans_lt (by exact_mod_cast hx)
    exact aux _
  · intro f q hq hb
    unfold shoot
    apply flip_away
    intro b hmem hdiv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    have he := (mem_filter.mp hi).1
    have hx := (hp.2.1 i he).1
    have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hx) hq).mp hdiv
    have hv := (Nat.le_of_dvd (value_pos hd i) (Nat.dvd_of_mem_primeFactors hx)).trans
      (value_bounds hd (mem_range.mp (hp.1 he))).2
    omega
  have hl : high N≤2*m := by omega
  have hx (s : ℤ) : ∀ n≤2*m, flip (shot I p d s A f) f n=flip (shot I p d s A g) g n := by
    intro n hn
    rw [shot_local hd hp.1 hl he,flip,flip,he n hn]
  unfold shoot
  rw [avg_congr hd hl (hx 1) A]
  exact hx _

end
end SelectiveNormality
end
