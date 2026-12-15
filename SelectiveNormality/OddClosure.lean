module

public import SelectiveNormality.Converse

/-! # Odd products of protected classes and the absence of consistency assumptions -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


open Polynomial
variable {u : ℕ → ℤ} {D S : Finset ℤ} {p B : ℕ}

/-- The Legendre symbol on every subfamily of the protected discriminands. -/
theorem symbol_product (hp : p.Prime) (hf : Inert D p) (hs : S⊆D) :
    let _ : Fact p.Prime := ⟨hp⟩
    legendreSym p (∏ d∈S,d)=(-1:ℤ)^(#S) := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have hl := (legendreSym.eq_neg_one_iff p).mpr (hf _ (hs (mem_insert_self e S)))
    rw [prod_insert he,legendreSym.mul,hl,ih (fun _ h => hs (mem_insert_of_mem h)),
      card_insert_of_notMem he,pow_succ']

theorem odd_inert (hp : p.Prime) (hf : Inert D p) (hs : S⊆D) (ho : Odd (#S)) :
    ¬IsSquare ((↑(∏ d∈S,d):ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  exact (legendreSym.eq_neg_one_iff p).mp ((symbol_product hp hf hs).trans ho.neg_one_pow)

/-- An odd relation forces the entire quotient to be trivial. -/
theorem inconsistent (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) (he : IsSquare ((↑(∏ d∈S,d)):ℚ))
    {n : ℕ} (hn : 0<n) : u n=1 := by
  obtain ⟨a,ha⟩ := Rat.isSquare_intCast_iff.mp he
  refine fixed_by_factors hu hn fun p hp _ => (general_fibre hu hB hd).mp h p hp ?_
  intro hh
  apply odd_inert hp hh.2 hs ho
  exact ⟨(a:ZMod p),by rw [ha,Int.cast_mul]⟩

/-- Every odd subproduct is protected, whether or not the classes are independent. -/
theorem odd_norm (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) :
    NormFixed (∏ d∈S,d) u := by
  exact norms hu ((general_fibre hu hB hd).mp h) fun _ hp hf => odd_inert hp hf.2 hs ho

/-- Proposition 10.2 for every rational representative of the indicated square class. -/
theorem whole_class (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) {d : ℚ} (r : ℚ) (hr : d=(↑(∏ e∈S,e):ℚ)*r^2)
    (a b : ℚ) (ha : a^2-d*b^2≠0) : signAt u (a^2-d*b^2)=1 := by
  rw [hr,mul_assoc,← mul_pow] at ha ⊢
  exact odd_norm hu hB hd h hs ho a (r*b) ha

/-- Frozen specialisations for a monic polynomial with a protected square in its quotient. -/
theorem general_frozen (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) {d : ℚ} (r : ℚ) (hr : d=(↑(∏ e∈S,e):ℚ)*r^2)
    (hne : ¬IsSquare d) {P : ℚ[X]} (hP : P.Monic) (hz : IsSquare (AdjoinRoot.of P d))
    (t : ℚ) (ht : P.eval t≠0) : signAt u (P.eval t)=1 := by
  obtain ⟨_,A,B,he,_⟩ := norm_factor hP hne hz
  rw [he,eval_sub,eval_pow,eval_mul,eval_C,eval_pow] at ht ⊢
  exact whole_class hu hB hd h hs ho r hr _ _ ht

end
end SelectiveNormality
end
