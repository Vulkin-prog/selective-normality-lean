module

public import SelectiveNormality

/-! # Proofs of the advertised statements -/

open Polynomial Finset Real Filter Module
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section

/-- Triviality on positive integers of even order at every free prime. -/
theorem Results.fixed {U : ℕ → Prop} {m : ℕ} {u : ℕ → ℤ} (hu : Signs u) (hz : On U u) (hm : 0<m) (ha : Allowed U m) : u m=1 :=
  SelectiveNormality.fixed hu hz hm ha

/-- A root at an odd prime gives a positive reading with small cofactor. -/
theorem Results.centre {p : ℕ} {e : ℤ} (hp : p.Prime) (ho : 3≤p) (he : e.natAbs<p)
    (hne : ¬IsSquare e) (hs : IsSquare (e : ZMod p)) :
    ∃ r c : ℕ, 0<r ∧ 2*r<p ∧ 0<c ∧ 2*c<p ∧ trace e r=p*c :=
  SelectiveNormality.centre hp ho he hne hs

/-- For the collective triple the cofactor is strictly less than a quarter. -/
theorem Results.quarter {p : ℕ} {e : ℤ} (hp : p.Prime) (ho : 5≤p) (h : e ∈ triple)
    (hs : IsSquare (e : ZMod p)) :
    ∃ r c : ℕ, 0<r ∧ 2*r<p ∧ 0<c ∧ 4*c<p ∧ trace e r=p*c :=
  SelectiveNormality.quarter hp ho h hs

/-- The protected pair determines exactly one exclusive class. -/
theorem Results.exclusive_iff {d : ℤ} {p : ℕ} (hp : p.Prime) (hd : d∈original) :
    Inert (original.erase d) p ↔ p%8=exclusive d :=
  SelectiveNormality.exclusive_iff hp hd

/-- Quadratic reciprocity detects the common inert class without character tables. -/
theorem Results.triple_iff {p : ℕ} (hp : p.Prime) : Inert triple p ↔ fifth p :=
  SelectiveNormality.triple_iff hp

/-- Every free prime of the collective example is inert for the fourth form. -/
theorem Results.fourth_inert {p : ℕ} (hp : p.Prime) (hf : fifth p) : ¬ IsSquare ((-3 : ℤ) : ZMod p) :=
  SelectiveNormality.fourth_inert hp hf

/-- The general fibre needs only a prefix through two and the largest absolute discriminand. -/
theorem Results.general_fibre {B : ℕ} {D : Finset ℤ} {u : ℕ → ℤ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) :
    Protect D B u ↔ On (fun p => B<p ∧ Inert D p) u :=
  SelectiveNormality.general_fibre hu hB hd

/-- Rational norms are fixed throughout the exact fibre. -/
theorem Results.general_norm {e : ℤ} {B : ℕ} {D : Finset ℤ} {u : ℕ → ℤ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (he : e∈D) : NormFixed e u :=
  SelectiveNormality.general_norm hu hB hd h he

/-- Exact equivalence, allowing a prefix of length zero. -/
theorem Results.pair_fibre {u : ℕ → ℤ} {B : ℕ} {d : ℤ} (hu : Signs u) (hd : d∈original) :
    Protect (original.erase d) B u ↔ On (fun p => B<p ∧ p%8=exclusive d) u :=
  SelectiveNormality.pair_fibre hu hd

/-- Every nonzero norm of either protected field has fixed sign. -/
theorem Results.pair_norm {u : ℕ → ℤ} {B : ℕ} {d e : ℤ} (hu : Signs u) (hd : d∈original) (h : Protect (original.erase d) B u)
    (he : e∈original) (hne : e≠d) : NormFixed e u :=
  SelectiveNormality.pair_norm hu hd h he hne

/-- All three original traces, even without a prefix, determine every positive value. -/
theorem Results.original_unique {u : ℕ → ℤ} {B : ℕ} (hu : Signs u) (h : Protect original B u) {n : ℕ} (hn : 0<n) :
    u n=1 :=
  SelectiveNormality.original_unique hu h hn

/-- A prefix is unnecessary in the collective example. -/
theorem Results.collective {u : ℕ → ℤ} (hu : Signs u) :
    Protect triple 0 u ↔ On fifth u :=
  SelectiveNormality.collective hu

/-- The same sign quotient also fixes the fourth norm, including rational coordinates. -/
theorem Results.fourth_norm {u : ℕ → ℤ} (hu : Signs u) (h : Protect triple 0 u) : NormFixed (-3) u :=
  SelectiveNormality.fourth_norm hu h

/-- The quotient need not be a field. Two short coefficient vectors have
more variables than there are equations in a residue class modulo P. -/
theorem Results.approximate  {P : ℚ[X]} (hP : P≠0) (z : AdjoinRoot P) :
    ∃ A B : ℚ[X], (A≠0 ∨ B≠0) ∧ A.natDegree ≤ P.natDegree / 2 ∧
      B.natDegree ≤ P.natDegree / 2 ∧ AdjoinRoot.mk P A = z * AdjoinRoot.mk P B :=
  SelectiveNormality.approximate hP z

/-- The norm is anisotropic already over the rational function field. -/
theorem Results.anisotropic  {d : ℚ} (hd : ¬ IsSquare d) {A B : ℚ[X]}
    (hne : A≠0 ∨ B≠0) : A^2-C d*B^2≠0 :=
  SelectiveNormality.anisotropic hd hne

/-- At the dimension bound the polynomial multiple can only be scalar. -/
theorem Results.exact_multiple {d : ℚ} {P : ℚ[X]} (hP : P.Monic) (hd : ¬ IsSquare d)
    (z : AdjoinRoot P) (hz : z^2=AdjoinRoot.of P d) :
    let n := P.natDegree / 2
    P.natDegree=n+n ∧ ∃ A B : ℚ[X], ∃ r : ℚ, r≠0 ∧ A.natDegree≤n ∧ B.natDegree≤n ∧
      A^2-C d*B^2=P*C r ∧ (A.coeff n)^2-d*(B.coeff n)^2=r :=
  SelectiveNormality.exact_multiple hP hd z hz

/-- Divide a norm by the norm of its leading coefficient, preserving both degree bounds. -/
theorem Results.normalize {d : ℚ} {P A B : ℚ[X]} {n : ℕ} {r : ℚ} (hr : r≠0) (ha : A.natDegree≤n) (hb : B.natDegree≤n)
    (hq : A^2-C d*B^2=P*C r) (ht : (A.coeff n)^2-d*(B.coeff n)^2=r) :
    ∃ U V : ℚ[X], P=U^2-C d*V^2 ∧ U.natDegree≤n ∧ V.natDegree≤n ∧
      U.coeff n=1 ∧ V.coeff n=0 :=
  SelectiveNormality.normalize hr ha hb hq ht

/-- Proposition 2.2 under a square root in the quotient. Reducible and repeated
factors are allowed. The leading coordinates are normalized to (1,0). -/
theorem Results.norm_factor {d : ℚ} {P : ℚ[X]} (hP : P.Monic) (hd : ¬ IsSquare d)
    (hz : IsSquare (AdjoinRoot.of P d)) :
    let n := P.natDegree / 2
    P.natDegree=n+n ∧ ∃ U V : ℚ[X], P=U^2-C d*V^2 ∧ U.natDegree≤n ∧ V.natDegree≤n ∧
      U.coeff n=1 ∧ V.coeff n=0 :=
  SelectiveNormality.norm_factor hP hd hz

/-- A monic squarefree polynomial is such a norm exactly when the quotient ring contains the root. -/
theorem Results.factor_iff {d : ℚ} {P : ℚ[X]} (hP : P.Monic) (hs : Squarefree P) (hd : ¬ IsSquare d) :
    (∃ A B : ℚ[X], P=A^2-C d*B^2) ↔ IsSquare (AdjoinRoot.of P d) :=
  SelectiveNormality.factor_iff hP hs hd

/-- A repeated factor cannot be omitted from the discussion of the converse. -/
theorem Results.repeated_example {d : ℚ} (hd : ¬ IsSquare d) :
    (∃ A B : ℚ[X], X^2=A^2-C d*B^2) ∧ ¬ IsSquare (AdjoinRoot.of (X^2) d) :=
  SelectiveNormality.repeated_example hd

/-- The frozen implication of the algebraic dichotomy, over rational specialisations. -/
theorem Results.pair_frozen {P : ℚ[X]} {u : ℕ → ℤ} {d₀ e : ℤ} {k : ℕ} (hu : Signs u) (hd : d₀∈original)
    (hf : Protect (original.erase d₀) k u) (he : e∈original) (hne : e≠d₀)
    (hP : P.Monic) (hz : IsSquare (AdjoinRoot.of P (e:ℚ))) (t : ℚ) (ht : P.eval t≠0) :
    signAt u (P.eval t)=1 :=
  SelectiveNormality.pair_frozen hu hd hf he hne hP hz t ht

/-- The normalized abelian identity as a real-valued fixed-point average. -/
theorem Results.fixed_points {G : Type} [Group G] [Fintype G] {B : Type} [CommGroup B] (φ : G →* B) (H : Subgroup G) (c : B) :
    (∑ g : G with φ g=c, (fixedCount H g:ℝ)) / Nat.card G =
      if c∈H.map φ then 1/(Nat.card (H.map φ):ℝ) else 0 :=
  SelectiveNormality.fixed_points φ H c

/-- Lemma 2.3 does not need surjectivity, and centrality inside the image suffices. -/
theorem Results.central_count {G A : Type} [Group G] [Group A] [Fintype G] (φ : G →* A) (H : Subgroup G) {c : A}
    (hc : ∀ g : G, Commute (φ g) c) :
    (∑ g : G with φ g=c, fixedCount H g) * Nat.card (H.map φ) =
      if c∈H.map φ then Nat.card G else 0 :=
  SelectiveNormality.central_count φ H hc

/-- Every odd product is inert where the entire family is inert. -/
theorem Results.odd_inert {D S : Finset ℤ} {p : ℕ} (hp : p.Prime) (hf : Inert D p) (hs : S⊆D) (ho : Odd (#S)) :
    ¬IsSquare ((↑(∏ d∈S,d):ZMod p)) :=
  SelectiveNormality.odd_inert hp hf hs ho

/-- An odd relation forces the entire quotient to be trivial. -/
theorem Results.inconsistent {u : ℕ → ℤ} {D S : Finset ℤ} {B : ℕ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) (he : IsSquare ((↑(∏ d∈S,d)):ℚ))
    {n : ℕ} (hn : 0<n) : u n=1 :=
  SelectiveNormality.inconsistent hu hB hd h hs ho he hn

/-- Proposition 10.2 for every rational representative of the indicated square class. -/
theorem Results.whole_class {u : ℕ → ℤ} {D S : Finset ℤ} {B : ℕ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) {d : ℚ} (r : ℚ) (hr : d=(↑(∏ e∈S,e):ℚ)*r^2)
    (a b : ℚ) (ha : a^2-d*b^2≠0) : signAt u (a^2-d*b^2)=1 :=
  SelectiveNormality.whole_class hu hB hd h hs ho r hr a b ha

/-- Frozen specialisations for a monic polynomial with a protected square in its quotient. -/
theorem Results.general_frozen {u : ℕ → ℤ} {D S : Finset ℤ} {B : ℕ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) {d : ℚ} (r : ℚ) (hr : d=(↑(∏ e∈S,e):ℚ)*r^2)
    (hne : ¬IsSquare d) {P : ℚ[X]} (hP : P.Monic) (hz : IsSquare (AdjoinRoot.of P d))
    (t : ℚ) (ht : P.eval t≠0) : signAt u (P.eval t)=1 :=
  SelectiveNormality.general_frozen hu hB hd h hs ho r hr hne hP hz t ht

/-- Necessity, with no upper bound on height or number of labels. -/
theorem Results.necessary {m : ℕ} {C : Finset Label} (hm : 0<m) (h : Cert m C) : Allowed fifth m :=
  SelectiveNormality.necessary hm h

/-- A square can be removed at zero cost in observations. -/
theorem Results.square_reduce {m : ℕ} {C : Finset Label} {d : ℕ} (h : Cert m C) : Cert (d^2*m) C :=
  SelectiveNormality.square_reduce h

/-- One centred relation reduces the integer by a factor greater than four. -/
theorem Results.shrink {m n : ℕ} {C : Finset Label} (h : Short m C) (hm : m≤n) : Short n C :=
  SelectiveNormality.shrink h hm

/-- Length and height estimates for a nontrivial step. -/
theorem Results.short_toggle {m n : ℕ} {l : Label} {C : Finset Label} (h : Short m C) (hm : 4*m≤n)
    (hh : 2*l.1<n) : Short n (toggle l C) :=
  SelectiveNormality.short_toggle h hm hh

/-- Searching through half a residue system always succeeds at an eligible large prime. -/
theorem Results.pick_some {p : ℕ} (hp : p.Prime) (ho : 5≤p) (hn : ¬fifth p) : ∃ l, pick p=some l :=
  SelectiveNormality.pick_some hp ho hn

/-- The returned observation satisfies all four reduction conditions. -/
theorem Results.picked {p : ℕ} {l : Label} (h : pick p=some l) :
    Valid l ∧ 2*l.1<p ∧ p∣reading l ∧ 4*(reading l/p)<p :=
  SelectiveNormality.picked h

/-- The verifier checks positivity, both bounds and the exact square identity. -/
theorem Results.check_spec  (m : ℕ) (C : Finset Label) :
    check m C = true ↔ 0<m ∧ Cert m C ∧ Short m C :=
  SelectiveNormality.check_spec m C

/-- Each recursive call reduces the integer by a factor of at least four. -/
theorem Results.solve_steps  (k m : ℕ) (hm : 0<m) (hk : m<4^k) (ha : Allowed fifth m) :
    let C := advance^[k] (fun _ => ∅) m
    Cert m C ∧ Short m C :=
  SelectiveNormality.solve_steps k m hm hk ha

/-- Strengthened Theorem 9.2, with distinct labels and an executable witness. -/
theorem Results.certificate {m : ℕ} (hm : 0<m) (ha : Allowed fifth m) :
    Cert m (solve m) ∧ Short m (solve m) :=
  SelectiveNormality.certificate hm ha

/-- Correct acceptance criterion, also at the excluded input zero. -/
theorem Results.verified  (m : ℕ) : check m (solve m)=true ↔ 0<m ∧ Allowed fifth m :=
  SelectiveNormality.verified m

/-- Even allowing unlimited height and length does not change the domain. -/
theorem Results.domain_iff {m : ℕ} (hm : 0<m) : (∃ C, Cert m C) ↔ Allowed fifth m :=
  SelectiveNormality.domain_iff hm

/-- The full numerical conclusion of Theorem 9.2. -/
theorem Results.descent_certificate {m : ℕ} (hm : 0<m) (ha : Allowed fifth m) :
    let C := solve m
    (∀ l∈C, Valid l ∧ l.1≤max 2 ((m-1)/2)) ∧
    #C ≤ Nat.log 2 m ∧ #C ≤ Nat.log 4 (2*m) ∧
    ∃ z : ℕ, 0<z ∧ m*readings C=z^2 :=
  SelectiveNormality.descent_certificate hm ha

/-- The factor two in the bound with base four is necessary, already at the input two. -/
theorem Results.sharp_two {C : Finset Label} (h : Cert 2 C) : 2*2≤4^(#C) :=
  SelectiveNormality.sharp_two h

/-- A positive integral specialisation of the extra norm always has a certificate. -/
theorem Results.fourth_certificate  (x y : ℤ) (h : 0<x^2+3*y^2) :
    let m := (x^2+3*y^2).toNat
    Cert m (solve m) ∧ Short m (solve m) :=
  SelectiveNormality.fourth_certificate x y h

/-- Every rational specialisation has a representation by positive trace readings
and a rational square, with distinct observations and a bound on their number. -/
theorem Results.numerical  (t : ℚ) : ∃ (C : Finset Label) (z : ℚ), 0<z ∧
    (∀ l∈C, Valid l) ∧
    #C ≤ Nat.log 4 (2*(t.num^2+3*(t.den:ℤ)^2).toNat) ∧
    t^2+3 = z^2 * ∏ l ∈ C, (reading l:ℚ) :=
  SelectiveNormality.numerical t

/-- None of the three discriminands becomes a square in the residue field. -/
theorem Results.stays_nonsquare  {d : ℤ} (hd : d∈triple) : ¬IsSquare (d:Residue) :=
  SelectiveNormality.stays_nonsquare hd

/-- Each translated fourth quadratic is prime over the rationals. -/
theorem Results.divisor_prime  (t : ℚ) : Prime (divisor t) :=
  SelectiveNormality.divisor_prime t

/-- Distinct rational translates determine separate valuations. -/
theorem Results.separate  {s t : ℚ} (h : s≠t) : ¬ divisor t ∣ divisor s :=
  SelectiveNormality.separate h

/-- The parity statement also holds for a zero polynomial under the natural-number convention. -/
theorem Results.norm_order {d : ℤ} (t : ℚ) (hd : d∈triple) (A B : ℚ[X]) :
    Even (multiplicity (divisor t) (A^2-C (d:ℚ)*B^2)) :=
  SelectiveNormality.norm_order t hd A B

/-- Clearing the two denominators works at poles too. -/
theorem Results.even_norm  (t : ℚ) {d : ℤ} (hd : d∈triple) (u v : RatFunc ℚ) :
    EvenAt t (u^2-(d:RatFunc ℚ)*v^2) :=
  SelectiveNormality.even_norm t hd u v

/-- No nonempty product of distinct rational shifts is a scaled square times
a finite product of the three kinds of quadratic norms in the function field. -/
theorem Results.independent  (S : Finset ℚ) (hS : S.Nonempty)
    {ι : Type} (I : Finset ι) (d : ι → ℤ) (hd : ∀ i∈I, d i ∈ triple)
    (A B : ι → RatFunc ℚ) (c : ℚ) (w : RatFunc ℚ) :
    (∏ s∈S,embed (divisor s)) ≠
      RatFunc.C c*w^2*∏ i∈I, ((A i)^2-(d i:RatFunc ℚ)*(B i)^2) :=
  SelectiveNormality.independent S hS I d hd A B c w

/-- The concrete obstruction of Theorem 9.3, including arbitrary rational scalars. -/
theorem Results.functional  {ι : Type} (I : Finset ι) (d : ι → ℤ) (hd : ∀ i∈I, d i∈triple)
    (A B : ι → RatFunc ℚ) (c : ℚ) (w : RatFunc ℚ) :
    (RatFunc.X : RatFunc ℚ)^2+3 ≠
      RatFunc.C c*w^2*∏ i∈I, ((A i)^2-(d i:RatFunc ℚ)*(B i)^2) :=
  SelectiveNormality.functional I d hd A B c w

/-- The gap factors are controlled by the factorial of the length. -/
theorem Results.gap_sum {p k N : ℕ} (hp : p.Prime) (hk : k<N) :
    (∑ i ∈ range N, (gap i k).factorization p) ≤ N.factorial.factorization p :=
  SelectiveNormality.gap_sum hp hk

/-- The positive sums with one fixed index form a rising factorial. -/
theorem Results.shift_sum  (p n a : ℕ) :
    (∑ i ∈ range n, (a+i+1).factorization p) =
      n.factorial.factorization p + ((a+n).choose n).factorization p :=
  SelectiveNormality.shift_sum p n a

/-- All common divisors divide a product of one distance and one sum. -/
theorem Results.common_divides {i k a : ℕ} {d : ℤ} (hd : d∈original) (hi : a∣value d i) (hk : a∣value d k) :
    a ∣ gap i k * (k+3+i+1) :=
  SelectiveNormality.common_divides hd hi hk

/-- There are only two logarithmic boundary charges per prime, for every p including two. -/
theorem Results.peak {N p : ℕ} {d : ℤ} (hd : d∈original) (hn : 0<N) (hp : p.Prime) :
    ∑ i ∈ range N, ((value d i).factorization p:ℝ)*log p ≤
      2*(N.factorial.factorization p:ℝ)*log p+2*log (high N) :=
  SelectiveNormality.peak hd hn hp

/-- Bound the logarithmic weight of primes below the cutoff. -/
theorem Results.small_contribution {d : ℤ} {N K : ℕ} (hd : d∈original) (hn : 0<N) (h : N≤K) :
    (∑ p∈K.primesLE, ∑ i∈range N, ((value d i).factorization p:ℝ)*log p) +
    2*reserve d N ≤ 2*log N.factorial+2*#K.primesLE*log (high N) :=
  SelectiveNormality.small_contribution hd hn h

/-- No limiting estimates enter this bound. The factorial on both sides cancels exactly. -/
theorem Results.balance {d : ℤ} {N K : ℕ} (hd : d∈original) (hn : 0<N) (h : N≤K) :
    2*reserve d N ≤ ((#(giants d N K 0):ℝ)+2*#K.primesLE)*log (high N) :=
  SelectiveNormality.balance hd hn h

/-- The two inert progressions are disjoint and both reduced. -/
theorem Results.two_classes {d : ℤ} (hd : d∈original) (x : ℝ) :
    (∑ p∈classPrimes (lowerClass d) x, log p) +
    (∑ p∈classPrimes (upperClass d) x, log p) ≤ unusedTheta d x :=
  SelectiveNormality.two_classes hd x

/-- A single fixed modulus suffices. The bounded initial segment is charged linearly
when summing over divisors later. -/
theorem Results.unused_lower {d : ℤ} (hd : d∈original) {α : ℝ} (ha : 0≤α) (ha' : α<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 0≤x → α*x-C ≤ unusedTheta d x :=
  SelectiveNormality.unused_lower hd ha ha'

/-- A lower bound for the factorial weight omitted at inert primes. -/
theorem Results.unpaid  (d : ℤ) (N : ℕ) :
    (∑ i ∈ range N,unusedTheta d ((N:ℝ)/((i+1:ℕ):ℝ))) ≤ reserve d N :=
  SelectiveNormality.unpaid d N

/-- At least half the logarithmic mass of a factorial is asymptotically unavailable. -/
theorem Results.reserve_lower {d : ℤ} (hd : d∈original) {α : ℝ} (ha : 0≤α) (ha' : α<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ, 0<N → α*N*log N-N*C ≤ reserve d N :=
  SelectiveNormality.reserve_lower hd ha ha'

/-- Uniformity in both the cutoff and the discarded prefix, before prime-counting estimates. -/
theorem Results.with_error {d : ℤ} (hd : d∈original) {β : ℝ} (hb : 0≤β) (hb' : β<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ K R : ℕ, N≤K →
      β*N ≤ (#(giants d N K R):ℝ)+R+2*#K.primesLE :=
  SelectiveNormality.with_error hd hb hb'

/-- All three assertions about private prime factors in Lemma 8.3 hold already above 2N+2. -/
theorem Results.one_pivot {N i p : ℕ} {d : ℤ} (hd : d∈original) (hi : i<N) (hp : p.Prime)
    (hb : 2*N+2<p) (hv : p∣value d i) :
    (value d i).factorization p=1 ∧
    (∀ q : ℕ, q.Prime → 2*N+2<q → q∣value d i → q=p) ∧
    (∀ j<N, p∣value d j → j=i) :=
  SelectiveNormality.one_pivot hd hi hp hb hv

/-- A higher threshold can cost at most one site per newly excluded prime.
The old threshold need only be at least 2N+2. -/
theorem Results.discarded {N : ℕ} {d : ℤ} (hd : d∈original) {L : ℕ} (hl : 2*N+2≤L) (K R : ℕ) :
    #(giants d N L R \ giants d N K R) ≤ #(K.primesLE \ L.primesLE) :=
  SelectiveNormality.discarded hd hl K R

/-- The estimate is uniform over arbitrary deleted prefixes and thresholds. -/
theorem Results.private_uniform {d : ℤ} (hd : d∈original) {β : ℝ} (hb : 0≤β) (hb' : β<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ K R : ℕ, β*N ≤ (#(giants d N K R):ℝ)+R+
      #(K.primesLE \ (2*N+2).primesLE) :=
  SelectiveNormality.private_uniform hd hb hb'

/-- The half-density conclusion survives every sublinear prime-counting loss. -/
theorem Results.sparse_cutoffs {d : ℤ} (hd : d∈original) (K R : ℕ → ℕ)
    (hk : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (#(K n).primesLE:ℝ) ≤ δ*n)
    (hr : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ δ*n)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n (K n) (R n)):ℝ) :=
  SelectiveNormality.sparse_cutoffs hd K R hk hr he

/-- In particular one may take any cutoff o(n log n). No monotonicity is required. -/
theorem Results.growing {d : ℤ} (hd : d∈original) (K R : ℕ → ℕ)
    (hk : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (K n:ℝ) ≤ δ*n*log n)
    (hr : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ δ*n)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n (K n) (R n)):ℝ) :=
  SelectiveNormality.growing hd K R hk hr he

/-- Lemma 8.3, for any nonnegative real multiplier and any fixed discarded prefix. -/
theorem Results.private_supply {d : ℤ} (hd : d∈original) {τ : ℝ} (ht : 0≤τ) (R : ℕ)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n ⌊τ*n⌋₊ R):ℝ) :=
  SelectiveNormality.private_supply hd ht R he

/-- Partial summation for nonnegative decreasing weights with the best possible constant. -/
theorem Results.weighted_prefix  (w f : ℕ → ℝ) (hw : ∀ i, 0≤w i) (ha : Antitone w)
    (hf : f 0=0) {D : ℝ} (hb : ∀ i, |f i|≤D) (n : ℕ) :
    |∑ i∈range n, w i*(f (i+1)-f i)| ≤ w 0*D :=
  SelectiveNormality.weighted_prefix w f hw ha hf hb n

/-- Offset r permits any subinterval of the block, with no factor of two. -/
theorem Results.rank_error {j : ℕ} (hj : 0<j) (r n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    |∑ i∈range n, w i*((if j ∣ r+i+1 then (1:ℝ) else 0)-1/j)| ≤ w 0*((j-1:ℝ)/j) :=
  SelectiveNormality.rank_error hj r n w hw ha

/-- Sharpness for constant weights on the first j-1 ranks. -/
theorem Results.rank_sharp {j : ℕ} (hj : 0<j) :
    |∑ i∈range (j-1), ((if j ∣ i+1 then (1:ℝ) else 0)-1/j)| = (j-1:ℝ)/j :=
  SelectiveNormality.rank_sharp hj

/-- Discrepancy of a union of root classes, sorted independently. The rank offsets
need not agree, and each class may contribute a different number of terms. -/
theorem Results.root_class_error {j : ℕ} {Y D : ℝ} (hj : 0<j) (hy : 0<Y) (C : Finset ℕ) (r n : ℕ → ℕ)
    (q : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ)
    (hq : ∀ c∈C, Monotone (q c)) (hl : ∀ c∈C, Y≤q c 0)
    (hr : ∀ c∈C, 0≤ρ c ∧ ρ c≤D) :
    |∑ c∈C, ∑ i∈range (n c), ρ c / q c i *
      ((if j ∣ r c+i+1 then (1:ℝ) else 0)-1/j)| ≤ (#C*D/Y)*((j-1:ℝ)/j) :=
  SelectiveNormality.root_class_error hj hy C r n q ρ hq hl hr

/-- The second threshold alone gives the absolute summable majorant, with one bit to spare. -/
theorem Results.class_budget {j : ℕ} {Y D : ℝ} (hj : 0<j) (hy : 0<Y) (hd : 0≤D) (C : ℕ)
    (h : 2^(j+2)*C*D ≤ Y) :
    (C*D/Y)*((j-1:ℝ)/j) ≤ (1/2:ℝ)^(j+2) :=
  SelectiveNormality.class_budget hj hy hd C h

/-- Summable for any degree and class growth satisfying the single product threshold. -/
theorem Results.class_summable  (C : ℕ → ℕ) (D Y : ℕ → ℝ)
    (hy : ∀ j, 0<Y j) (hd : ∀ j, 0≤D j) (h : ∀ j, 2^(j+2)*C j*D j ≤ Y j) :
    Summable (fun j => (C j*D j/Y j)*((j-1:ℝ)/j)) :=
  SelectiveNormality.class_summable C D Y hy hd h

/-- A one-sided density estimate holds without a lower threshold on the number of primes. -/
theorem Results.retained_count {j : ℕ} (C : Finset ℕ) (n : ℕ → ℕ) :
    j*(∑ c∈C, #( (range (n c)).filter fun i => j∣i+1)) ≤ ∑ c∈C, n c :=
  SelectiveNormality.retained_count C n

/-- Flipping the image of the errors repairs the pattern. -/
theorem Results.repair_image {f : ℕ → ℤ} {Y : ℝ} {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ)
    (p : ι → ℕ) (hw : ∀ i ∈ I, w i=1 ∨ w i= -1)
    (hp : ∀ i ∈ I, p i ∈ (x i).primeFactors ∧ Odd ((x i).factorization (p i)) ∧ Y<p i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, p j ∣ x i → j=i) :
    ∀ i ∈ I, flip ((errors I x w f).image p) f (x i) = w i :=
  SelectiveNormality.repair_image hf I x w p hw hp hsep

/-- A bound on all finite expenditures controls the full series. -/
theorem Results.full_cost {f g : ℕ → ℤ} {r : ℝ} (h : Budget f g r) :
    Summable (charge f g) ∧ (∑' p, charge f g p) ≤ r :=
  SelectiveNormality.full_cost h

/-- Stabilized values define completely multiplicative signs. -/
theorem Results.diagonal_signs {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) (hu : ∀ i, Signs (u i)) :
    Signs (fun n => u n n) :=
  SelectiveNormality.diagonal_signs hx ha hu

/-- Geometric stage budgets suffice for the limiting cost. -/
theorem Results.diagonal_cost {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} {ε : ℝ} (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n)
    (he : 0<ε) (hb : ∀ i, Budget (u i) (u (i+1)) (ε/2^(i+2))) :
    Budget (u 0) (fun n => u n n) (ε/2) :=
  SelectiveNormality.diagonal_cost hx ha he hb

/-- The log-weight in one dyadic shell via the fixed-modulus prime number theorem. -/
theorem Results.shell_limit {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun n : ℕ => (∑ p ∈ shell q a n, Real.log p)/(2:ℝ)^n) atTop
      (𝓝 ((q.totient:ℝ)⁻¹)) :=
  SelectiveNormality.shell_limit ha

/-- No bound can hold on all finite sets of the indicated primes. -/
theorem Results.unbounded_prime_mass {q a : ℕ} [NeZero q] (ha : a.Coprime q) (b : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≡ a [MOD q]) ∧ b < ∑ p ∈ S, 1/(p:ℝ) :=
  SelectiveNormality.unbounded_prime_mass ha b

/-- The two attainable means differ by twice the exact proportion of pivots. -/
theorem Results.separation {d : ℤ} {N : ℕ} {f : ℕ → ℤ} {p : ℕ → ℕ} {Y : ℝ} {I : Finset ℕ} (hp : Pivots d N I p Y) (hf : Signs f) (A : Finset ℕ) :
    avg d (flip A (flip (shot I p d 1 A f) f)) N -
      avg d (flip A (flip (shot I p d (-1) A f) f)) N = 2*((#I:ℝ)/N) :=
  SelectiveNormality.separation hp hf A

/-- A deterministic choice repels an arbitrary real centre. -/
theorem Results.repel {d : ℤ} {N : ℕ} {f : ℕ → ℤ} {p : ℕ → ℕ} {Y : ℝ} {I : Finset ℕ} (hp : Pivots d N I p Y) (hf : Signs f) (A : Finset ℕ) (a : ℝ) :
    (#I:ℝ)/N ≤ |avg d (flip A (shoot I p d A N a f)) N-a| :=
  SelectiveNormality.repel hp hf A a

/-- Uniform plans compose and their costs add. -/
theorem Results.chain_plans {T U V : ℕ} {r s : ℝ} {G H : Program} (hg : Plan T U r G) (hh : Plan U V s H) :
    Plan T V (r+s) (H ∘ G) :=
  SelectiveNormality.chain_plans hg hh

/-- A single shot is a plan whose radius, prefix and price do not depend on the input. -/
theorem Results.plan_shot {d : ℤ} {N T U : ℕ} {p : ℕ → ℕ} {Y r : ℝ} {I : Finset ℕ} (hd : d∈original) (hp : Pivots d N I p Y)
    (hy : (2:ℝ)*T≤Y) (hy' : 0<Y) (hr : N/Y≤r) (hu : T≤U) (hu' : high N≤2*U)
    (A : Finset ℕ) (a : ℝ) :
    Plan T U r (shoot I p d A N a) :=
  SelectiveNormality.plan_shot hd hp hy hy' hr hu hu' A a

/-- A scale selected before the input always suffices for an individual test. -/
theorem Results.one_test {d : ℤ} {r : ℝ} (hd : d∈original) (j T : ℕ) (A : Finset ℕ) (a : ℝ) (hr : 0<r) :
    ∃ U G, Plan T U r G ∧ ∀ f, Signs f → Test d j U A a (G f) :=
  SelectiveNormality.one_test hd j T A a hr

/-- One preassigned list of tests works for every source. -/
theorem Results.finite_calendar {r : ℝ} (j T : ℕ) (C : Finset (ℤ × Finset ℕ × ℝ))
    (hd : ∀ z∈C, z.1∈original) (hr : 0<r) :
    ∃ U G, Plan T U r G ∧ ∀ f, Signs f → ∀ z∈C, Test z.1 j U z.2.1 z.2.2 (G f) :=
  SelectiveNormality.finite_calendar j T C hd hr

/-- A block and a continuation plan exist independently of the source. -/
theorem Results.new_stage {S : Set ℕ} {ε : ℝ} (hs : Rich S) (he : 0<ε) (a : ℕ → ℝ) (j X : ℕ) (E : Finset ℕ) :
    ∃ U D L G, Stage S ε a j X E U D L G :=
  SelectiveNormality.new_stage hs he a j X E

/-- One calendar suffices for every input, every target trace and every exposed mask. -/
theorem Results.schedule {S : Set ℕ} {ε : ℝ} (hs : Rich S) (B : ℕ) (he : 0<ε) (a : ℕ → ℝ) :
    ∃ X E L G, Calendar S B ε a X E L G :=
  SelectiveNormality.schedule hs B he a

/-- No prime in a protected prefix can be first exposed later. -/
theorem Results.not_new {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} (h : Calendar S B ε a X E L G) (hp : p∈exposed E)
    {j : ℕ} (hb : p≤2*X j) : p∈E j :=
  SelectiveNormality.not_new h hp hb

/-- Any exposed prime belongs to the prescribed reservoir, above the protected prefix. -/
theorem Results.eligible {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} (h : Calendar S B ε a X E L G) (hp : p∈exposed E) :
    p.Prime ∧ p∈S ∧ 2*B<p :=
  SelectiveNormality.eligible h hp

/-- An exposed prime is never spent, including at times preceding its exposure. -/
theorem Results.protected_prime {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G)
    (hp : p∈exposed E) (j : ℕ) (hf : Signs f) : G j f p=f p :=
  SelectiveNormality.protected_prime h hp j hf

/-- After j stages the reciprocal mass is at least j. -/
theorem Results.free_mass {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} (h : Calendar S B ε a X E L G) (j : ℕ) :
    (j:ℝ)≤harmonicMass (E j) :=
  SelectiveNormality.free_mass h j

/-- Extracting blocks without imposing any growth condition on their endpoints. -/
theorem Results.rich_iff  (S : Set ℕ) :
    Rich S ↔ ∀ x : ℝ, ∃ F : Finset ℕ, (∀ q∈F, q.Prime ∧ q∈S) ∧ x<harmonicMass F :=
  SelectiveNormality.rich_iff S

/-- Agreement with the input on the entire free reservoir. -/
theorem Results.result_free {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (hf : Signs f)
    (hp : p∈exposed E) : result G f p=f p :=
  SelectiveNormality.result_free h hf hp

/-- Algebraic and metric requirements of Theorem 8.1, for a general parent reservoir. -/
theorem Results.nearby {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (he : 0<ε) (hf : Signs f) :
    Signs (result G f) ∧ Budget f (result G f) (ε/2) ∧
    (∀ n≤B, result G f n=f n) ∧ ∀ q∈exposed E, result G f q=f q :=
  SelectiveNormality.nearby h he hf

/-- Uniform continuity, with modulus 2 X(N) for the first N values. -/
theorem Results.oracle_use {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (N : ℕ)
    (g : ℕ → ℤ) (hf : Signs f) (hg : Signs g)
    (he : ∀ n≤2*X N, f n=g n) : ∀ n≤N, result G f n=result G g n :=
  SelectiveNormality.oracle_use h N g hf hg he

/-- Earlier tests remain valid for the limiting source. -/
theorem Results.replay_tests {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (hf : Signs f)
    {d : ℤ} (hd : d∈original) (j : ℕ) (A : Finset ℕ) (ha : A ⊆ E (j+1) ∪ range (j+1))
    {i : ℕ} (hi : i≤j) :
    Test d j (X (j+1)) A (a i) (result G f) :=
  SelectiveNormality.replay_tests h hf hd j A ha hi

/-- Arbitrary masks preserve the sign convention and complete multiplicativity. -/
theorem Results.mask_signs {f : ℕ → ℤ} (A : Set ℕ) (hf : Signs f) : Signs (mask A f) :=
  SelectiveNormality.mask_signs A hf

/-- Every centre reached by the schedule is repelled on arbitrarily late prefixes,
even when the final mask is selected after seeing the entire output. -/
theorem Results.forever {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} {d : ℤ} {A : Set ℕ} (h : Calendar S B ε a X E L G) (hf : Signs f) (hd : d∈original)
    (ha : FiniteOutside (exposed E) A) (i : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ N : ℕ, j<N ∧
      1/2-1/((j:ℝ)+1) ≤ |avg d (mask A (result G f)) N-a i| :=
  SelectiveNormality.forever h hf hd ha i

/-- The range can be tested by countably many forbidden intervals. -/
theorem Results.centres  (v : ℕ → ℝ) (hb : ∀ n, |v n|≤1)
    (h : ∀ q : ℚ, ∀ᶠ j : ℕ in atTop, ∃ N : ℕ, j<N ∧
      1/2-1/((j:ℝ)+1) ≤ |v N-q|) :
    1≤width v :=
  SelectiveNormality.centres v hb h

/-- One free reservoir and one continuous transformation work simultaneously for all
three target traces. Compared with Theorem 8.1 the guaranteed oscillation is doubled. -/
theorem Results.doubled  {S : Set ℕ} (hs : Rich S) (B : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ D : Set ℕ, Rich D ∧ (∀ p∈D, p.Prime ∧ p∈S ∧ 2*B<p) ∧
      ∃ F : Program, LocalMap F ∧ ∀ f, Signs f →
        Signs (F f) ∧ Budget f (F f) (ε/2) ∧ (∀ n≤B, F f n=f n) ∧
        (∀ p∈D, F f p=f p) ∧
        ∀ d∈original, ∀ A, FiniteOutside D A → 1≤width (avg d (mask A (F f))) :=
  SelectiveNormality.doubled hs B he

/-- Condensation leaves exactly the shifted harmonic series. -/
theorem Results.thin_series  :
    ¬Summable (fun n : ℕ => 1 / ((n:ℝ)*thinning n)) :=
  SelectiveNormality.thin_series

/-- Rounding the cardinality down costs at most one extra reciprocal per shell. -/
theorem Results.part_compare  (a n : ℕ) :
    primeWeight 8 a n ≤ 2*thinning n*(harmonicMass (part a n)+(1/2:ℝ)^n) :=
  SelectiveNormality.part_compare a n

/-- Finite membership test by bit length. -/
theorem Results.sparse_test  (a p : ℕ) :
    p∈sparse a ↔ p∈(range (Nat.log 2 p+1)).biUnion (part a) :=
  SelectiveNormality.sparse_test a p

/-- Any reduced class modulo eight supplies a divergent, explicitly thinned parent. -/
theorem Results.sparse_rich {a : ℕ} (ha : a.Coprime 8) : Rich (sparse a) :=
  SelectiveNormality.sparse_rich ha

/-- A cardinality estimate summed over all shells meeting the upper range. -/
theorem Results.active_count {x : ℕ} (hx : 1<x) (a : ℕ) :
    (#((active x).biUnion (part a)):ℝ)*log (log x) ≤ 3*#(2*x).primesLE :=
  SelectiveNormality.active_count hx a

/-- A complete shell may be counted at a partial endpoint. -/
theorem Results.sparse_bound  :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ, ∀ S : Set ℕ, S ⊆ sparse a →
      (#(hits S x):ℝ)*log x*log (log x)≤13*x :=
  SelectiveNormality.sparse_bound

/-- The reservoir lies in the specified exclusive class, while every trace has
oscillation at least one. The protected pair refers to masks on D alone. -/
theorem Results.obstruction  {d₀ : ℤ} (hd : d₀∈original) (B : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ D : Set ℕ, Rich D ∧ (∀ p∈D, p.Prime ∧ p%8=exclusive d₀ ∧ 2*B<p) ∧
      (∀ᶠ x : ℕ in atTop, (#(hits D x):ℝ)*log x*log (log x)≤13*x) ∧
      ∃ F : Program, LocalMap F ∧ ∀ f, Signs f →
        Signs (F f) ∧ Summable (charge f (F f)) ∧ (∑' p,charge f (F f) p)<ε ∧
        (∀ n≤B, F f n=f n) ∧ (∀ p∈D, F f p=f p) ∧
        ∀ d∈original, ∀ A, FiniteOutside D A → 1≤width (avg d (mask A (F f))) :=
  SelectiveNormality.obstruction hd B he

/-- Two possible residues per block of p consecutive arguments. -/
theorem Results.root_count {d : ℤ} {p : ℕ} (hd : d∈original) (N : ℕ) (hp : p.Prime) :
    #(touched d N p) ≤ (N/p+1)*2 :=
  SelectiveNormality.root_count hd N hp

/-- A deterministic upper bound for the total number of affected origins. -/
theorem Results.union_cost {d : ℤ} (hd : d∈original) (N : ℕ) (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) :
    (#(P.biUnion (touched d N)):ℝ) ≤ 2*N*harmonicMass P+2*#P :=
  SelectiveNormality.union_cost hd N P hp

/-- Removing the largest element telescopes at its rank, uniformly over every finite test. -/
theorem Results.count_tail {C : Set ℕ} {M : ℕ} (hm : 0<M) (hc : ∀ N≥M, #(hits C (high N))≤N)
    (I : Finset ℕ) (h : ∀ p∈I, p∈C ∧ high M<p) :
    harmonicMass I+4/((M:ℝ)+#I)≤4/M :=
  SelectiveNormality.count_tail hm hc I h

/-- The strictly weaker counting hypothesis implies both tail bounds. -/
theorem Results.harmless_of_small {C : Set ℕ} (hp : ∀ p∈C, p.Prime) (hc : SmallAux C) : Harmless C :=
  SelectiveNormality.harmless_of_small hp hc

/-- The class from Corollary 8.4 is included without any regularity hypothesis. -/
theorem Results.half_implies_small {C : Set ℕ} (h : Summable (halfCost C)) : SmallAux C :=
  SelectiveNormality.half_implies_small h

/-- The affected proportion controls a change of mean. -/
theorem Results.mean_change {d : ℤ} {N : ℕ} {f : ℕ → ℤ} {g : ℕ → ℤ} (hf : Signs f) (hg : Signs g)
    (I : Finset ℕ) (h : ∀ i<N, i∉I → f (value d i)=g (value d i)) :
    |avg d f N-avg d g N|≤2*#I/N :=
  SelectiveNormality.mean_change hf hg I h

/-- Arbitrarily small eventual error after freezing all but a finite auxiliary set. -/
theorem Results.truncate {A C D : Set ℕ} {d : ℤ} {f : ℕ → ℤ} (hd : d∈original) (hf : Signs f) (hc : Harmless C) (ha : A⊆D∪C)
    {δ : ℝ} (hed : 0<δ) :
    ∃ B : Set ℕ, FiniteOutside D B ∧
      ∀ᶠ N : ℕ in atTop, |avg d (mask B f) N-avg d (mask A f) N| ≤ δ :=
  SelectiveNormality.truncate hd hf hc ha hed

/-- Oscillation is Lipschitz for the eventual uniform distance. -/
theorem Results.width_transfer  {v w : ℕ → ℝ}
    (hv : ∀ n, |v n|≤1) (hw : ∀ n, |w n|≤1) {δ : ℝ}
    (h : ∀ᶠ n in atTop, |v n-w n|≤δ) :
    width v ≤ width w+2*δ :=
  SelectiveNormality.width_transfer hv hw h

/-- Corollary 8.4 with twice the oscillation and a counting hypothesis in place of
the square-root summability condition. A single mask represents the symmetric difference. -/
theorem Results.robust  {d : ℤ} {D C A : Set ℕ} {f : ℕ → ℤ}
    (hd : d∈original) (hf : Signs f)
    (h : ∀ B, FiniteOutside D B → 1≤width (avg d (mask B f)))
    (hp : ∀ p∈C, p.Prime) (hc : SmallAux C) (ha : A⊆D∪C) :
    1≤width (avg d (mask A f)) :=
  SelectiveNormality.robust hd hf h hp hc ha

/-- The sign quotient of two masks is a completely multiplicative sign. -/
theorem Results.quotient  {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) : Signs (fun n => f n*g n) :=
  SelectiveNormality.quotient hf hg

/-- Source prefix and all nonzero rational norms of the protected pair survive. -/
theorem Results.protected_masks  {d : ℤ} {A : Set ℕ} {f : ℕ → ℤ} {B : ℕ}
    (hd : d∈original) (hf : Signs f) (ha : ∀ p∈A, B<p ∧ p%8=exclusive d) :
    (∀ n≤B, mask A f n=f n) ∧ ∀ e∈original, e≠d → ∀ a b : ℚ,
      a^2-(e:ℚ)*b^2≠0 → signAt (mask A f) (a^2-e*b^2)=signAt f (a^2-e*b^2) :=
  SelectiveNormality.protected_masks hd hf ha

end
end SelectiveNormality
end
