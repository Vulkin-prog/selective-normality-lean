module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Selective normality, quadratic norms and simultaneous oscillation

The independent statement file uses Mathlib only.
-/

open Polynomial Finset Real Filter Module
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section

/-- Completely multiplicative signs on the positive integers. -/
def Signs (u : ℕ → ℤ) := u 0 = 0 ∧ (∀ n, 0<n → u n = 1 ∨ u n = -1) ∧
  ∀ a b, u (a*b) = u a * u b

/-- Extension to nonzero rationals using the absolute value. -/
def signAt (u : ℕ → ℤ) (z : ℚ) := u z.num.natAbs * u z.den

/-- A quadratic trace at a nonnegative argument. Only positive values are used. -/
def trace (e : ℤ) (r : ℕ) := ((r:ℤ)^2-e).toNat

/-- Primes inert for every protected quadratic. Primality is imposed separately. -/
def Inert (D : Finset ℤ) (p : ℕ) := ∀ e ∈ D, ¬ IsSquare (e : ZMod p)

/-- Positive trace values at integer arguments, together with a prefix of integers. -/
def Protect (D : Finset ℤ) (B : ℕ) (u : ℕ → ℤ) :=
  (∀ n, 0<n → n≤B → u n = 1) ∧
  ∀ e ∈ D, ∀ n : ℤ, 0<n^2-e → u (n^2-e).toNat = 1

/-- A sign quotient trivial at every prime outside a designated set. -/
def On (U : ℕ → Prop) (u : ℕ → ℤ) := ∀ p : ℕ, p.Prime → ¬ U p → u p=1

/-- A nonzero rational quadratic norm has trivial absolute sign. -/
def NormFixed (e : ℤ) (u : ℕ → ℤ) :=
  ∀ a b : ℚ, a^2-(e:ℚ)*b^2 ≠ 0 → signAt u (a^2-e*b^2)=1

/-- Even valuation at every prime where the sign is free. -/
def Allowed (U : ℕ → Prop) (m : ℕ) := ∀ p : ℕ, p.Prime → U p → Even (m.factorization p)

/-- The three discriminands of the selective completion problem. -/
def original : Finset ℤ := {-1,-2,2}

/-- The three discriminands of the collective example in Section 9. -/
def triple : Finset ℤ := {-2,2,3}

/-- The exclusive class of one member of the original triple. -/
def exclusive (d : ℤ) := if d = -1 then (5:ℕ) else if d = -2 then 3 else 7

/-- The common inert class for the collective example. -/
def fifth (p : ℕ) := p % 24 = 5

/-- Quadratic observations paired with their positive index. -/
abbrev Label := ℕ × ℤ

/-- The integer read at a label. -/
def reading (l : Label) := trace l.2 l.1

/-- A positive observation from the collective example. -/
def Valid (l : Label) := 0<l.1 ∧ l.2∈triple ∧ 0<reading l

/-- The product indexed by a finite set has no repeated label. -/
def readings (C : Finset Label) := ∏ l ∈ C, reading l

/-- A certificate witnesses a square without any sign oracle. -/
def Cert (m : ℕ) (C : Finset Label) :=
  (∀ l ∈ C, Valid l) ∧ IsSquare (m * readings C)

/-- A stronger reading bound with multiplier four, and a separate height bound. -/
def Short (m : ℕ) (C : Finset Label) :=
  4^(#C) ≤ 2*m ∧ ∀ l ∈ C, l.1 ≤ max 2 ((m-1)/2)

/-- Toggle one observation, keeping a genuine set of distinct labels. -/
def toggle (l : Label) (C : Finset Label) := if l∈C then C.erase l else insert l C

/-- End the descent at a divisor of six, using one observation even for six. -/
def lastRead (m : ℕ) : Finset Label :=
  if m=2 then {(2,2)} else if m=3 then {(1,-2)} else if m=6 then {(2,-2)} else ∅

/-- Find the first square prime factor. -/
def repeated (m : ℕ) := m.primeFactorsList.find? fun p => decide (p^2 ∣ m)

/-- The smallest prime factor at least five, if any. -/
def nextPrime (m : ℕ) := m.primeFactorsList.find? fun p => decide (5≤p)

/-- Candidate labels in order of increasing argument. -/
def pool (p : ℕ) : List Label :=
  (List.range (p/2+1)).flatMap fun r => [(r,-2),(r,2),(r,3)]

/-- A usable short reduction. The divisibility test precedes the recursive call. -/
def useful (p : ℕ) (l : Label) : Bool :=
  decide (0<l.1 ∧ 2*l.1<p ∧ 0<reading l ∧ p∣reading l ∧ 4*(reading l/p)<p)

/-- Select one label rather than enumerating possible certificates. -/
def pick (p : ℕ) := (pool p).find? (useful p)

/-- A square costs no reading. A large factor costs at most one reading. -/
def advance (prev : ℕ → Finset Label) (m : ℕ) : Finset Label :=
  if (repeated m).isSome then prev (m/(repeated m |>.getD 1)^2)
  else if (nextPrime m).isSome then
    let p := (nextPrime m).getD 1
    let l := (pick p).getD (0,0)
    toggle l (prev ((reading l/p)*(m/p)))
  else lastRead m

/-- The iteration bound is logarithmic. A failed candidate can be checked with `check`. -/
def solve (m : ℕ) := advance^[Nat.log 4 m+1] (fun _ => ∅) m

/-- Integer-only verification, including height and reading count. -/
def check (m : ℕ) (C : Finset Label) : Bool :=
  decide (0<m ∧ 4^(#C)≤2*m ∧
    (∀ l∈C, 0<l.1 ∧ l.2∈triple ∧ 0<reading l ∧ l.1≤max 2 ((m-1)/2)) ∧
    (m*readings C).sqrt*(m*readings C).sqrt=m*readings C)

/-- The quadratic residue field in the functional argument. -/
abbrev Residue := QuadraticAlgebra ℚ (-3) 0

/-- Translate by any rational amount. -/
def divisor (t : ℚ) : ℚ[X] := (X+C t)^2+C 3

/-- A chosen zero of the translated polynomial. -/
def point (t : ℚ) : Residue := QuadraticAlgebra.omega - algebraMap ℚ Residue t

/-- Embedding of the polynomial ring in the rational function field. -/
abbrev embed := algebraMap ℚ[X] (RatFunc ℚ)

/-- A rational function with square denominator and even numerator order at the given divisor. -/
def EvenAt (t : ℚ) (x : RatFunc ℚ) :=
  ∃ a b : ℚ[X], b ≠ 0 ∧ x * (embed b)^2 = embed a ∧ Even (multiplicity (divisor t) a)

/-- Left coset action fixed-point count. -/
def fixedCount {G : Type} [Group G] [Fintype G] (H : Subgroup G) (g : G) : ℕ :=
  #{x : G ⧸ H | g • x=x}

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

/-- First reduced class of inert primes. -/
def lowerClass (d : ℤ) := if d = -2 then (5:ℕ) else 3

/-- Second reduced class of inert primes. -/
def upperClass (d : ℤ) := if d = 2 then (5:ℕ) else 7

/-- Primes from one reduced class, with a real upper limit. -/
def classPrimes (r : ℕ) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ p ≡ r [MOD 8]

/-- The Chebyshev weight of inert primes. -/
def unusedTheta (d : ℤ) (x : ℝ) := ∑ p∈missing d ⌊x⌋₊, log p

/-- Harmonic mass of a finite set. -/
def harmonicMass (F : Finset ℕ) := ∑ n ∈ F, 1/(n:ℝ)

/-- Change a finite set of prime signs. -/
def flip (E : Finset ℕ) (f : ℕ → ℤ) (n : ℕ) := f n * ∏ p ∈ E, (-1:ℤ)^n.factorization p

/-- The mass of changed primes among those tested. -/
def price (f g : ℕ → ℤ) (P : Finset ℕ) :=
  harmonicMass (P.filter fun p => p.Prime ∧ f p ≠ g p)

/-- A finite prime budget, equivalently a uniform bound on all finite expenditures. -/
def Budget (f g : ℕ → ℤ) (r : ℝ) := ∀ P, price f g P ≤ r

/-- Observable mismatches in a target pattern. -/
def errors {ι : Type} (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ) (f : ℕ → ℤ) :=
  I.filter fun i => f (x i) ≠ w i

/-- Individual contribution to the distance. -/
def charge (f g : ℕ → ℤ) (p : ℕ) : ℝ :=
  if p.Prime ∧ f p ≠ g p then 1/(p:ℝ) else 0

/-- Dyadic shell with a prescribed prime residue class. -/
def shell (q a n : ℕ) :=
  {p ∈ Ioc (2^n) (2^(n+1)) | Nat.Prime p ∧ p ≡ a [MOD q]}

/-- Harmonic mass in one shell. -/
def primeWeight (q a n : ℕ) := ∑ p ∈ shell q a n, 1/(p:ℝ)

/-- Mean along the target trace, with exactly the N arguments from 2 through N+1. -/
def avg (d : ℤ) (f : ℕ → ℤ) (N : ℕ) := (∑ i∈range N,(f (value d i):ℝ))/N

/-- The finite mask needed to force an exposed sign on every available pivot. -/
def shot (I : Finset ℕ) (p : ℕ → ℕ) (d : ℤ) (s : ℤ)
    (A : Finset ℕ) (f : ℕ → ℤ) :=
  (errors I (value d) (fun _ => s) (flip A f)).image p

/-- Prefer the plus branch when it suffices to avoid the forbidden interval. -/
def shoot (I : Finset ℕ) (p : ℕ → ℕ) (d : ℤ) (A : Finset ℕ) (N : ℕ)
    (a : ℝ) (f : ℕ → ℤ) :=
  let s : ℤ := if a+(#I:ℝ)/N ≤ avg d (flip A (flip (shot I p d 1 A f) f)) N then 1 else -1
  flip (shot I p d s A f) f

/-- The finite data needed for independent sign prescriptions. -/
def Pivots (d : ℤ) (N : ℕ) (I : Finset ℕ) (p : ℕ → ℕ) (Y : ℝ) :=
  I ⊆ range N ∧
  (∀ i∈I, p i∈(value d i).primeFactors ∧ Odd ((value d i).factorization (p i)) ∧ Y<p i) ∧
  (∀ i<N, ∀ j∈I, p j ∣ value d i → j=i)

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

/-- Successive application to the source, before taking the diagonal. -/
def run (G : ℕ → Program) (f : ℕ → ℤ) : ℕ → ℕ → ℤ := Nat.rec f G

/-- The value at n can be read after at most n stages. -/
def result (G : ℕ → Program) : Program := fun f n => run G f n n

/-- A uniform finite modulus for every output prefix on sign oracles. -/
def LocalMap (F : Program) :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ f g, Signs f → Signs g → (∀ n≤M, f n=g n) → ∀ n≤N, F f n=F g n

/-- Arbitrary, possibly noncomputable prime perturbations. Only prime indices have an effect. -/
def mask (A : Set ℕ) (f : ℕ → ℤ) (n : ℕ) :=
  flip ((range (n+1)).filter (·∈A)) f n

/-- Oscillation on the full sequence of sizes. -/
def width (v : ℕ → ℝ) := limsup v atTop - liminf v atTop

/-- Off the exposed set, the mask can make any finite number of extra changes. -/
def FiniteOutside (D A : Set ℕ) :=
  ∃ m : ℕ, ∀ p∈A, m<p → p∈D

/-- Thinning factor on the nth shell. -/
def thinning (n : ℕ) := Nat.log 2 n+1

/-- Keep the first floor of the shell size divided by the thinning factor. -/
def part (a n : ℕ) :=
  (((shell 8 a n).sort (·≤·)).take (#(shell 8 a n)/thinning n)).toFinset

/-- A particular parent, independent of the input, the tolerance and the prefix. -/
def sparse (a : ℕ) : Set ℕ := {p | ∃ n, p∈part a n}

/-- Count a positive integer prefix without a rounding convention at the upper endpoint. -/
def hits (S : Set ℕ) (x : ℕ) := (Ioc 0 x).filter (·∈S)

/-- Shells reaching beyond the square-root split and beginning below x. -/
def active (x : ℕ) := (range (Nat.log 2 x+1)).filter fun n => x<(2^(n+1))^2

/-- Indices in the trace prefix touched by one prime. -/
def touched (d : ℤ) (N p : ℕ) := (range N).filter fun i => p∣value d i

/-- Small tails in reciprocal weight, and sublinear counts at the height of the trace. -/
def Harmless (C : Set ℕ) :=
  (∀ p∈C, p.Prime) ∧
  (∀ δ : ℝ, 0<δ → ∃ T : ℕ, ∀ I : Finset ℕ, (∀ p∈I, p∈C ∧ T<p) → harmonicMass I ≤ δ) ∧
  ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop, (#(hits C (high N)):ℝ) ≤ δ*N

/-- Little-oh of square root, evaluated at the exact trace heights. -/
def SmallAux (C : Set ℕ) :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop, (#(hits C (high N)):ℝ) ≤ δ*N

/-- Reciprocal square-root weight extended by zero to the complement. -/
def halfCost (C : Set ℕ) (p : ℕ) : ℝ := if p∈C then 1/√(p:ℝ) else 0

/-- Triviality on positive integers of even order at every free prime. -/
theorem Results.fixed {U : ℕ → Prop} {m : ℕ} {u : ℕ → ℤ} (hu : Signs u) (hz : On U u) (hm : 0<m) (ha : Allowed U m) : u m=1 := by sorry

/-- A root at an odd prime gives a positive reading with small cofactor. -/
theorem Results.centre {p : ℕ} {e : ℤ} (hp : p.Prime) (ho : 3≤p) (he : e.natAbs<p)
    (hne : ¬IsSquare e) (hs : IsSquare (e : ZMod p)) :
    ∃ r c : ℕ, 0<r ∧ 2*r<p ∧ 0<c ∧ 2*c<p ∧ trace e r=p*c := by sorry

/-- For the collective triple the cofactor is strictly less than a quarter. -/
theorem Results.quarter {p : ℕ} {e : ℤ} (hp : p.Prime) (ho : 5≤p) (h : e ∈ triple)
    (hs : IsSquare (e : ZMod p)) :
    ∃ r c : ℕ, 0<r ∧ 2*r<p ∧ 0<c ∧ 4*c<p ∧ trace e r=p*c := by sorry

/-- The protected pair determines exactly one exclusive class. -/
theorem Results.exclusive_iff {d : ℤ} {p : ℕ} (hp : p.Prime) (hd : d∈original) :
    Inert (original.erase d) p ↔ p%8=exclusive d := by sorry

/-- Quadratic reciprocity detects the common inert class without character tables. -/
theorem Results.triple_iff {p : ℕ} (hp : p.Prime) : Inert triple p ↔ fifth p := by sorry

/-- Every free prime of the collective example is inert for the fourth form. -/
theorem Results.fourth_inert {p : ℕ} (hp : p.Prime) (hf : fifth p) : ¬ IsSquare ((-3 : ℤ) : ZMod p) := by sorry

/-- The general fibre needs only a prefix through two and the largest absolute discriminand. -/
theorem Results.general_fibre {B : ℕ} {D : Finset ℤ} {u : ℕ → ℤ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) :
    Protect D B u ↔ On (fun p => B<p ∧ Inert D p) u := by sorry

/-- Rational norms are fixed throughout the exact fibre. -/
theorem Results.general_norm {e : ℤ} {B : ℕ} {D : Finset ℤ} {u : ℕ → ℤ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (he : e∈D) : NormFixed e u := by sorry

/-- Exact equivalence, allowing a prefix of length zero. -/
theorem Results.pair_fibre {u : ℕ → ℤ} {B : ℕ} {d : ℤ} (hu : Signs u) (hd : d∈original) :
    Protect (original.erase d) B u ↔ On (fun p => B<p ∧ p%8=exclusive d) u := by sorry

/-- Every nonzero norm of either protected field has fixed sign. -/
theorem Results.pair_norm {u : ℕ → ℤ} {B : ℕ} {d e : ℤ} (hu : Signs u) (hd : d∈original) (h : Protect (original.erase d) B u)
    (he : e∈original) (hne : e≠d) : NormFixed e u := by sorry

/-- All three original traces, even without a prefix, determine every positive value. -/
theorem Results.original_unique {u : ℕ → ℤ} {B : ℕ} (hu : Signs u) (h : Protect original B u) {n : ℕ} (hn : 0<n) :
    u n=1 := by sorry

/-- A prefix is unnecessary in the collective example. -/
theorem Results.collective {u : ℕ → ℤ} (hu : Signs u) :
    Protect triple 0 u ↔ On fifth u := by sorry

/-- The same sign quotient also fixes the fourth norm, including rational coordinates. -/
theorem Results.fourth_norm {u : ℕ → ℤ} (hu : Signs u) (h : Protect triple 0 u) : NormFixed (-3) u := by sorry

/-- The quotient need not be a field. Two short coefficient vectors have
more variables than there are equations in a residue class modulo P. -/
theorem Results.approximate  {P : ℚ[X]} (hP : P≠0) (z : AdjoinRoot P) :
    ∃ A B : ℚ[X], (A≠0 ∨ B≠0) ∧ A.natDegree ≤ P.natDegree / 2 ∧
      B.natDegree ≤ P.natDegree / 2 ∧ AdjoinRoot.mk P A = z * AdjoinRoot.mk P B := by sorry

/-- The norm is anisotropic already over the rational function field. -/
theorem Results.anisotropic  {d : ℚ} (hd : ¬ IsSquare d) {A B : ℚ[X]}
    (hne : A≠0 ∨ B≠0) : A^2-C d*B^2≠0 := by sorry

/-- At the dimension bound the polynomial multiple can only be scalar. -/
theorem Results.exact_multiple {d : ℚ} {P : ℚ[X]} (hP : P.Monic) (hd : ¬ IsSquare d)
    (z : AdjoinRoot P) (hz : z^2=AdjoinRoot.of P d) :
    let n := P.natDegree / 2
    P.natDegree=n+n ∧ ∃ A B : ℚ[X], ∃ r : ℚ, r≠0 ∧ A.natDegree≤n ∧ B.natDegree≤n ∧
      A^2-C d*B^2=P*C r ∧ (A.coeff n)^2-d*(B.coeff n)^2=r := by sorry

/-- Divide a norm by the norm of its leading coefficient, preserving both degree bounds. -/
theorem Results.normalize {d : ℚ} {P A B : ℚ[X]} {n : ℕ} {r : ℚ} (hr : r≠0) (ha : A.natDegree≤n) (hb : B.natDegree≤n)
    (hq : A^2-C d*B^2=P*C r) (ht : (A.coeff n)^2-d*(B.coeff n)^2=r) :
    ∃ U V : ℚ[X], P=U^2-C d*V^2 ∧ U.natDegree≤n ∧ V.natDegree≤n ∧
      U.coeff n=1 ∧ V.coeff n=0 := by sorry

/-- Proposition 2.2 under a square root in the quotient. Reducible and repeated
factors are allowed. The leading coordinates are normalized to (1,0). -/
theorem Results.norm_factor {d : ℚ} {P : ℚ[X]} (hP : P.Monic) (hd : ¬ IsSquare d)
    (hz : IsSquare (AdjoinRoot.of P d)) :
    let n := P.natDegree / 2
    P.natDegree=n+n ∧ ∃ U V : ℚ[X], P=U^2-C d*V^2 ∧ U.natDegree≤n ∧ V.natDegree≤n ∧
      U.coeff n=1 ∧ V.coeff n=0 := by sorry

/-- A monic squarefree polynomial is such a norm exactly when the quotient ring contains the root. -/
theorem Results.factor_iff {d : ℚ} {P : ℚ[X]} (hP : P.Monic) (hs : Squarefree P) (hd : ¬ IsSquare d) :
    (∃ A B : ℚ[X], P=A^2-C d*B^2) ↔ IsSquare (AdjoinRoot.of P d) := by sorry

/-- A repeated factor cannot be omitted from the discussion of the converse. -/
theorem Results.repeated_example {d : ℚ} (hd : ¬ IsSquare d) :
    (∃ A B : ℚ[X], X^2=A^2-C d*B^2) ∧ ¬ IsSquare (AdjoinRoot.of (X^2) d) := by sorry

/-- The frozen implication of the algebraic dichotomy, over rational specialisations. -/
theorem Results.pair_frozen {P : ℚ[X]} {u : ℕ → ℤ} {d₀ e : ℤ} {k : ℕ} (hu : Signs u) (hd : d₀∈original)
    (hf : Protect (original.erase d₀) k u) (he : e∈original) (hne : e≠d₀)
    (hP : P.Monic) (hz : IsSquare (AdjoinRoot.of P (e:ℚ))) (t : ℚ) (ht : P.eval t≠0) :
    signAt u (P.eval t)=1 := by sorry

/-- The normalized abelian identity as a real-valued fixed-point average. -/
theorem Results.fixed_points {G : Type} [Group G] [Fintype G] {B : Type} [CommGroup B] (φ : G →* B) (H : Subgroup G) (c : B) :
    (∑ g : G with φ g=c, (fixedCount H g:ℝ)) / Nat.card G =
      if c∈H.map φ then 1/(Nat.card (H.map φ):ℝ) else 0 := by sorry

/-- Lemma 2.3 does not need surjectivity, and centrality inside the image suffices. -/
theorem Results.central_count {G A : Type} [Group G] [Group A] [Fintype G] (φ : G →* A) (H : Subgroup G) {c : A}
    (hc : ∀ g : G, Commute (φ g) c) :
    (∑ g : G with φ g=c, fixedCount H g) * Nat.card (H.map φ) =
      if c∈H.map φ then Nat.card G else 0 := by sorry

/-- Every odd product is inert where the entire family is inert. -/
theorem Results.odd_inert {D S : Finset ℤ} {p : ℕ} (hp : p.Prime) (hf : Inert D p) (hs : S⊆D) (ho : Odd (#S)) :
    ¬IsSquare ((↑(∏ d∈S,d):ZMod p)) := by sorry

/-- An odd relation forces the entire quotient to be trivial. -/
theorem Results.inconsistent {u : ℕ → ℤ} {D S : Finset ℤ} {B : ℕ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) (he : IsSquare ((↑(∏ d∈S,d)):ℚ))
    {n : ℕ} (hn : 0<n) : u n=1 := by sorry

/-- Proposition 10.2 for every rational representative of the indicated square class. -/
theorem Results.whole_class {u : ℕ → ℤ} {D S : Finset ℤ} {B : ℕ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) {d : ℚ} (r : ℚ) (hr : d=(↑(∏ e∈S,e):ℚ)*r^2)
    (a b : ℚ) (ha : a^2-d*b^2≠0) : signAt u (a^2-d*b^2)=1 := by sorry

/-- Frozen specialisations for a monic polynomial with a protected square in its quotient. -/
theorem Results.general_frozen {u : ℕ → ℤ} {D S : Finset ℤ} {B : ℕ} (hu : Signs u) (hB : 2≤B)
    (hd : ∀ e∈D, e.natAbs≤B ∧ ¬IsSquare e) (h : Protect D B u)
    (hs : S⊆D) (ho : Odd (#S)) {d : ℚ} (r : ℚ) (hr : d=(↑(∏ e∈S,e):ℚ)*r^2)
    (hne : ¬IsSquare d) {P : ℚ[X]} (hP : P.Monic) (hz : IsSquare (AdjoinRoot.of P d))
    (t : ℚ) (ht : P.eval t≠0) : signAt u (P.eval t)=1 := by sorry

/-- Necessity, with no upper bound on height or number of labels. -/
theorem Results.necessary {m : ℕ} {C : Finset Label} (hm : 0<m) (h : Cert m C) : Allowed fifth m := by sorry

/-- A square can be removed at zero cost in observations. -/
theorem Results.square_reduce {m : ℕ} {C : Finset Label} {d : ℕ} (h : Cert m C) : Cert (d^2*m) C := by sorry

/-- One centred relation reduces the integer by a factor greater than four. -/
theorem Results.shrink {m n : ℕ} {C : Finset Label} (h : Short m C) (hm : m≤n) : Short n C := by sorry

/-- Length and height estimates for a nontrivial step. -/
theorem Results.short_toggle {m n : ℕ} {l : Label} {C : Finset Label} (h : Short m C) (hm : 4*m≤n)
    (hh : 2*l.1<n) : Short n (toggle l C) := by sorry

/-- Searching through half a residue system always succeeds at an eligible large prime. -/
theorem Results.pick_some {p : ℕ} (hp : p.Prime) (ho : 5≤p) (hn : ¬fifth p) : ∃ l, pick p=some l := by sorry

/-- The returned observation satisfies all four reduction conditions. -/
theorem Results.picked {p : ℕ} {l : Label} (h : pick p=some l) :
    Valid l ∧ 2*l.1<p ∧ p∣reading l ∧ 4*(reading l/p)<p := by sorry

/-- The verifier checks positivity, both bounds and the exact square identity. -/
theorem Results.check_spec  (m : ℕ) (C : Finset Label) :
    check m C = true ↔ 0<m ∧ Cert m C ∧ Short m C := by sorry

/-- Each recursive call reduces the integer by a factor of at least four. -/
theorem Results.solve_steps  (k m : ℕ) (hm : 0<m) (hk : m<4^k) (ha : Allowed fifth m) :
    let C := advance^[k] (fun _ => ∅) m
    Cert m C ∧ Short m C := by sorry

/-- Strengthened Theorem 9.2, with distinct labels and an executable witness. -/
theorem Results.certificate {m : ℕ} (hm : 0<m) (ha : Allowed fifth m) :
    Cert m (solve m) ∧ Short m (solve m) := by sorry

/-- Correct acceptance criterion, also at the excluded input zero. -/
theorem Results.verified  (m : ℕ) : check m (solve m)=true ↔ 0<m ∧ Allowed fifth m := by sorry

/-- Even allowing unlimited height and length does not change the domain. -/
theorem Results.domain_iff {m : ℕ} (hm : 0<m) : (∃ C, Cert m C) ↔ Allowed fifth m := by sorry

/-- The full numerical conclusion of Theorem 9.2. -/
theorem Results.descent_certificate {m : ℕ} (hm : 0<m) (ha : Allowed fifth m) :
    let C := solve m
    (∀ l∈C, Valid l ∧ l.1≤max 2 ((m-1)/2)) ∧
    #C ≤ Nat.log 2 m ∧ #C ≤ Nat.log 4 (2*m) ∧
    ∃ z : ℕ, 0<z ∧ m*readings C=z^2 := by sorry

/-- The factor two in the bound with base four is necessary, already at the input two. -/
theorem Results.sharp_two {C : Finset Label} (h : Cert 2 C) : 2*2≤4^(#C) := by sorry

/-- A positive integral specialisation of the extra norm always has a certificate. -/
theorem Results.fourth_certificate  (x y : ℤ) (h : 0<x^2+3*y^2) :
    let m := (x^2+3*y^2).toNat
    Cert m (solve m) ∧ Short m (solve m) := by sorry

/-- Every rational specialisation has a representation by positive trace readings
and a rational square, with distinct observations and a bound on their number. -/
theorem Results.numerical  (t : ℚ) : ∃ (C : Finset Label) (z : ℚ), 0<z ∧
    (∀ l∈C, Valid l) ∧
    #C ≤ Nat.log 4 (2*(t.num^2+3*(t.den:ℤ)^2).toNat) ∧
    t^2+3 = z^2 * ∏ l ∈ C, (reading l:ℚ) := by sorry

/-- None of the three discriminands becomes a square in the residue field. -/
theorem Results.stays_nonsquare  {d : ℤ} (hd : d∈triple) : ¬IsSquare (d:Residue) := by sorry

/-- Each translated fourth quadratic is prime over the rationals. -/
theorem Results.divisor_prime  (t : ℚ) : Prime (divisor t) := by sorry

/-- Distinct rational translates determine separate valuations. -/
theorem Results.separate  {s t : ℚ} (h : s≠t) : ¬ divisor t ∣ divisor s := by sorry

/-- The parity statement also holds for a zero polynomial under the natural-number convention. -/
theorem Results.norm_order {d : ℤ} (t : ℚ) (hd : d∈triple) (A B : ℚ[X]) :
    Even (multiplicity (divisor t) (A^2-C (d:ℚ)*B^2)) := by sorry

/-- Clearing the two denominators works at poles too. -/
theorem Results.even_norm  (t : ℚ) {d : ℤ} (hd : d∈triple) (u v : RatFunc ℚ) :
    EvenAt t (u^2-(d:RatFunc ℚ)*v^2) := by sorry

/-- No nonempty product of distinct rational shifts is a scaled square times
a finite product of the three kinds of quadratic norms in the function field. -/
theorem Results.independent  (S : Finset ℚ) (hS : S.Nonempty)
    {ι : Type} (I : Finset ι) (d : ι → ℤ) (hd : ∀ i∈I, d i ∈ triple)
    (A B : ι → RatFunc ℚ) (c : ℚ) (w : RatFunc ℚ) :
    (∏ s∈S,embed (divisor s)) ≠
      RatFunc.C c*w^2*∏ i∈I, ((A i)^2-(d i:RatFunc ℚ)*(B i)^2) := by sorry

/-- The concrete obstruction of Theorem 9.3, including arbitrary rational scalars. -/
theorem Results.functional  {ι : Type} (I : Finset ι) (d : ι → ℤ) (hd : ∀ i∈I, d i∈triple)
    (A B : ι → RatFunc ℚ) (c : ℚ) (w : RatFunc ℚ) :
    (RatFunc.X : RatFunc ℚ)^2+3 ≠
      RatFunc.C c*w^2*∏ i∈I, ((A i)^2-(d i:RatFunc ℚ)*(B i)^2) := by sorry

/-- The gap factors are controlled by the factorial of the length. -/
theorem Results.gap_sum {p k N : ℕ} (hp : p.Prime) (hk : k<N) :
    (∑ i ∈ range N, (gap i k).factorization p) ≤ N.factorial.factorization p := by sorry

/-- The positive sums with one fixed index form a rising factorial. -/
theorem Results.shift_sum  (p n a : ℕ) :
    (∑ i ∈ range n, (a+i+1).factorization p) =
      n.factorial.factorization p + ((a+n).choose n).factorization p := by sorry

/-- All common divisors divide a product of one distance and one sum. -/
theorem Results.common_divides {i k a : ℕ} {d : ℤ} (hd : d∈original) (hi : a∣value d i) (hk : a∣value d k) :
    a ∣ gap i k * (k+3+i+1) := by sorry

/-- There are only two logarithmic boundary charges per prime, for every p including two. -/
theorem Results.peak {N p : ℕ} {d : ℤ} (hd : d∈original) (hn : 0<N) (hp : p.Prime) :
    ∑ i ∈ range N, ((value d i).factorization p:ℝ)*log p ≤
      2*(N.factorial.factorization p:ℝ)*log p+2*log (high N) := by sorry

/-- Bound the logarithmic weight of primes below the cutoff. -/
theorem Results.small_contribution {d : ℤ} {N K : ℕ} (hd : d∈original) (hn : 0<N) (h : N≤K) :
    (∑ p∈K.primesLE, ∑ i∈range N, ((value d i).factorization p:ℝ)*log p) +
    2*reserve d N ≤ 2*log N.factorial+2*#K.primesLE*log (high N) := by sorry

/-- No limiting estimates enter this bound. The factorial on both sides cancels exactly. -/
theorem Results.balance {d : ℤ} {N K : ℕ} (hd : d∈original) (hn : 0<N) (h : N≤K) :
    2*reserve d N ≤ ((#(giants d N K 0):ℝ)+2*#K.primesLE)*log (high N) := by sorry

/-- The two inert progressions are disjoint and both reduced. -/
theorem Results.two_classes {d : ℤ} (hd : d∈original) (x : ℝ) :
    (∑ p∈classPrimes (lowerClass d) x, log p) +
    (∑ p∈classPrimes (upperClass d) x, log p) ≤ unusedTheta d x := by sorry

/-- A single fixed modulus suffices. The bounded initial segment is charged linearly
when summing over divisors later. -/
theorem Results.unused_lower {d : ℤ} (hd : d∈original) {α : ℝ} (ha : 0≤α) (ha' : α<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 0≤x → α*x-C ≤ unusedTheta d x := by sorry

/-- A lower bound for the factorial weight omitted at inert primes. -/
theorem Results.unpaid  (d : ℤ) (N : ℕ) :
    (∑ i ∈ range N,unusedTheta d ((N:ℝ)/((i+1:ℕ):ℝ))) ≤ reserve d N := by sorry

/-- At least half the logarithmic mass of a factorial is asymptotically unavailable. -/
theorem Results.reserve_lower {d : ℤ} (hd : d∈original) {α : ℝ} (ha : 0≤α) (ha' : α<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ, 0<N → α*N*log N-N*C ≤ reserve d N := by sorry

/-- Uniformity in both the cutoff and the discarded prefix, before prime-counting estimates. -/
theorem Results.with_error {d : ℤ} (hd : d∈original) {β : ℝ} (hb : 0≤β) (hb' : β<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ K R : ℕ, N≤K →
      β*N ≤ (#(giants d N K R):ℝ)+R+2*#K.primesLE := by sorry

/-- All three assertions about private prime factors in Lemma 8.3 hold already above 2N+2. -/
theorem Results.one_pivot {N i p : ℕ} {d : ℤ} (hd : d∈original) (hi : i<N) (hp : p.Prime)
    (hb : 2*N+2<p) (hv : p∣value d i) :
    (value d i).factorization p=1 ∧
    (∀ q : ℕ, q.Prime → 2*N+2<q → q∣value d i → q=p) ∧
    (∀ j<N, p∣value d j → j=i) := by sorry

/-- A higher threshold can cost at most one site per newly excluded prime.
The old threshold need only be at least 2N+2. -/
theorem Results.discarded {N : ℕ} {d : ℤ} (hd : d∈original) {L : ℕ} (hl : 2*N+2≤L) (K R : ℕ) :
    #(giants d N L R \ giants d N K R) ≤ #(K.primesLE \ L.primesLE) := by sorry

/-- The estimate is uniform over arbitrary deleted prefixes and thresholds. -/
theorem Results.private_uniform {d : ℤ} (hd : d∈original) {β : ℝ} (hb : 0≤β) (hb' : β<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ K R : ℕ, β*N ≤ (#(giants d N K R):ℝ)+R+
      #(K.primesLE \ (2*N+2).primesLE) := by sorry

/-- The half-density conclusion survives every sublinear prime-counting loss. -/
theorem Results.sparse_cutoffs {d : ℤ} (hd : d∈original) (K R : ℕ → ℕ)
    (hk : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (#(K n).primesLE:ℝ) ≤ δ*n)
    (hr : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ δ*n)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n (K n) (R n)):ℝ) := by sorry

/-- In particular one may take any cutoff o(n log n). No monotonicity is required. -/
theorem Results.growing {d : ℤ} (hd : d∈original) (K R : ℕ → ℕ)
    (hk : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (K n:ℝ) ≤ δ*n*log n)
    (hr : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ δ*n)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n (K n) (R n)):ℝ) := by sorry

/-- Lemma 8.3, for any nonnegative real multiplier and any fixed discarded prefix. -/
theorem Results.private_supply {d : ℤ} (hd : d∈original) {τ : ℝ} (ht : 0≤τ) (R : ℕ)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/2-ε)*(n:ℝ) ≤ (#(giants d n ⌊τ*n⌋₊ R):ℝ) := by sorry

/-- Partial summation for nonnegative decreasing weights with the best possible constant. -/
theorem Results.weighted_prefix  (w f : ℕ → ℝ) (hw : ∀ i, 0≤w i) (ha : Antitone w)
    (hf : f 0=0) {D : ℝ} (hb : ∀ i, |f i|≤D) (n : ℕ) :
    |∑ i∈range n, w i*(f (i+1)-f i)| ≤ w 0*D := by sorry

/-- Offset r permits any subinterval of the block, with no factor of two. -/
theorem Results.rank_error {j : ℕ} (hj : 0<j) (r n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    |∑ i∈range n, w i*((if j ∣ r+i+1 then (1:ℝ) else 0)-1/j)| ≤ w 0*((j-1:ℝ)/j) := by sorry

/-- Sharpness for constant weights on the first j-1 ranks. -/
theorem Results.rank_sharp {j : ℕ} (hj : 0<j) :
    |∑ i∈range (j-1), ((if j ∣ i+1 then (1:ℝ) else 0)-1/j)| = (j-1:ℝ)/j := by sorry

/-- Discrepancy of a union of root classes, sorted independently. The rank offsets
need not agree, and each class may contribute a different number of terms. -/
theorem Results.root_class_error {j : ℕ} {Y D : ℝ} (hj : 0<j) (hy : 0<Y) (C : Finset ℕ) (r n : ℕ → ℕ)
    (q : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ)
    (hq : ∀ c∈C, Monotone (q c)) (hl : ∀ c∈C, Y≤q c 0)
    (hr : ∀ c∈C, 0≤ρ c ∧ ρ c≤D) :
    |∑ c∈C, ∑ i∈range (n c), ρ c / q c i *
      ((if j ∣ r c+i+1 then (1:ℝ) else 0)-1/j)| ≤ (#C*D/Y)*((j-1:ℝ)/j) := by sorry

/-- The second threshold alone gives the absolute summable majorant, with one bit to spare. -/
theorem Results.class_budget {j : ℕ} {Y D : ℝ} (hj : 0<j) (hy : 0<Y) (hd : 0≤D) (C : ℕ)
    (h : 2^(j+2)*C*D ≤ Y) :
    (C*D/Y)*((j-1:ℝ)/j) ≤ (1/2:ℝ)^(j+2) := by sorry

/-- Summable for any degree and class growth satisfying the single product threshold. -/
theorem Results.class_summable  (C : ℕ → ℕ) (D Y : ℕ → ℝ)
    (hy : ∀ j, 0<Y j) (hd : ∀ j, 0≤D j) (h : ∀ j, 2^(j+2)*C j*D j ≤ Y j) :
    Summable (fun j => (C j*D j/Y j)*((j-1:ℝ)/j)) := by sorry

/-- A one-sided density estimate holds without a lower threshold on the number of primes. -/
theorem Results.retained_count {j : ℕ} (C : Finset ℕ) (n : ℕ → ℕ) :
    j*(∑ c∈C, #( (range (n c)).filter fun i => j∣i+1)) ≤ ∑ c∈C, n c := by sorry

/-- Flipping the image of the errors repairs the pattern. -/
theorem Results.repair_image {f : ℕ → ℤ} {Y : ℝ} {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι → ℕ) (w : ι → ℤ)
    (p : ι → ℕ) (hw : ∀ i ∈ I, w i=1 ∨ w i= -1)
    (hp : ∀ i ∈ I, p i ∈ (x i).primeFactors ∧ Odd ((x i).factorization (p i)) ∧ Y<p i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, p j ∣ x i → j=i) :
    ∀ i ∈ I, flip ((errors I x w f).image p) f (x i) = w i := by sorry

/-- A bound on all finite expenditures controls the full series. -/
theorem Results.full_cost {f g : ℕ → ℤ} {r : ℝ} (h : Budget f g r) :
    Summable (charge f g) ∧ (∑' p, charge f g p) ≤ r := by sorry

/-- Stabilized values define completely multiplicative signs. -/
theorem Results.diagonal_signs {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) (hu : ∀ i, Signs (u i)) :
    Signs (fun n => u n n) := by sorry

/-- Geometric stage budgets suffice for the limiting cost. -/
theorem Results.diagonal_cost {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} {ε : ℝ} (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n)
    (he : 0<ε) (hb : ∀ i, Budget (u i) (u (i+1)) (ε/2^(i+2))) :
    Budget (u 0) (fun n => u n n) (ε/2) := by sorry

/-- The log-weight in one dyadic shell via the fixed-modulus prime number theorem. -/
theorem Results.shell_limit {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun n : ℕ => (∑ p ∈ shell q a n, Real.log p)/(2:ℝ)^n) atTop
      (𝓝 ((q.totient:ℝ)⁻¹)) := by sorry

/-- No bound can hold on all finite sets of the indicated primes. -/
theorem Results.unbounded_prime_mass {q a : ℕ} [NeZero q] (ha : a.Coprime q) (b : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≡ a [MOD q]) ∧ b < ∑ p ∈ S, 1/(p:ℝ) := by sorry

/-- The two attainable means differ by twice the exact proportion of pivots. -/
theorem Results.separation {d : ℤ} {N : ℕ} {f : ℕ → ℤ} {p : ℕ → ℕ} {Y : ℝ} {I : Finset ℕ} (hp : Pivots d N I p Y) (hf : Signs f) (A : Finset ℕ) :
    avg d (flip A (flip (shot I p d 1 A f) f)) N -
      avg d (flip A (flip (shot I p d (-1) A f) f)) N = 2*((#I:ℝ)/N) := by sorry

/-- A deterministic choice repels an arbitrary real centre. -/
theorem Results.repel {d : ℤ} {N : ℕ} {f : ℕ → ℤ} {p : ℕ → ℕ} {Y : ℝ} {I : Finset ℕ} (hp : Pivots d N I p Y) (hf : Signs f) (A : Finset ℕ) (a : ℝ) :
    (#I:ℝ)/N ≤ |avg d (flip A (shoot I p d A N a f)) N-a| := by sorry

/-- Uniform plans compose and their costs add. -/
theorem Results.chain_plans {T U V : ℕ} {r s : ℝ} {G H : Program} (hg : Plan T U r G) (hh : Plan U V s H) :
    Plan T V (r+s) (H ∘ G) := by sorry

/-- A single shot is a plan whose radius, prefix and price do not depend on the input. -/
theorem Results.plan_shot {d : ℤ} {N T U : ℕ} {p : ℕ → ℕ} {Y r : ℝ} {I : Finset ℕ} (hd : d∈original) (hp : Pivots d N I p Y)
    (hy : (2:ℝ)*T≤Y) (hy' : 0<Y) (hr : N/Y≤r) (hu : T≤U) (hu' : high N≤2*U)
    (A : Finset ℕ) (a : ℝ) :
    Plan T U r (shoot I p d A N a) := by sorry

/-- A scale selected before the input always suffices for an individual test. -/
theorem Results.one_test {d : ℤ} {r : ℝ} (hd : d∈original) (j T : ℕ) (A : Finset ℕ) (a : ℝ) (hr : 0<r) :
    ∃ U G, Plan T U r G ∧ ∀ f, Signs f → Test d j U A a (G f) := by sorry

/-- One preassigned list of tests works for every source. -/
theorem Results.finite_calendar {r : ℝ} (j T : ℕ) (C : Finset (ℤ × Finset ℕ × ℝ))
    (hd : ∀ z∈C, z.1∈original) (hr : 0<r) :
    ∃ U G, Plan T U r G ∧ ∀ f, Signs f → ∀ z∈C, Test z.1 j U z.2.1 z.2.2 (G f) := by sorry

/-- A block and a continuation plan exist independently of the source. -/
theorem Results.new_stage {S : Set ℕ} {ε : ℝ} (hs : Rich S) (he : 0<ε) (a : ℕ → ℝ) (j X : ℕ) (E : Finset ℕ) :
    ∃ U D L G, Stage S ε a j X E U D L G := by sorry

/-- One calendar suffices for every input, every target trace and every exposed mask. -/
theorem Results.schedule {S : Set ℕ} {ε : ℝ} (hs : Rich S) (B : ℕ) (he : 0<ε) (a : ℕ → ℝ) :
    ∃ X E L G, Calendar S B ε a X E L G := by sorry

/-- No prime in a protected prefix can be first exposed later. -/
theorem Results.not_new {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} (h : Calendar S B ε a X E L G) (hp : p∈exposed E)
    {j : ℕ} (hb : p≤2*X j) : p∈E j := by sorry

/-- Any exposed prime belongs to the prescribed reservoir, above the protected prefix. -/
theorem Results.eligible {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} (h : Calendar S B ε a X E L G) (hp : p∈exposed E) :
    p.Prime ∧ p∈S ∧ 2*B<p := by sorry

/-- An exposed prime is never spent, including at times preceding its exposure. -/
theorem Results.protected_prime {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G)
    (hp : p∈exposed E) (j : ℕ) (hf : Signs f) : G j f p=f p := by sorry

/-- After j stages the reciprocal mass is at least j. -/
theorem Results.free_mass {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} (h : Calendar S B ε a X E L G) (j : ℕ) :
    (j:ℝ)≤harmonicMass (E j) := by sorry

/-- Extracting blocks without imposing any growth condition on their endpoints. -/
theorem Results.rich_iff  (S : Set ℕ) :
    Rich S ↔ ∀ x : ℝ, ∃ F : Finset ℕ, (∀ q∈F, q.Prime ∧ q∈S) ∧ x<harmonicMass F := by sorry

/-- Agreement with the input on the entire free reservoir. -/
theorem Results.result_free {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {p : ℕ} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (hf : Signs f)
    (hp : p∈exposed E) : result G f p=f p := by sorry

/-- Algebraic and metric requirements of Theorem 8.1, for a general parent reservoir. -/
theorem Results.nearby {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (he : 0<ε) (hf : Signs f) :
    Signs (result G f) ∧ Budget f (result G f) (ε/2) ∧
    (∀ n≤B, result G f n=f n) ∧ ∀ q∈exposed E, result G f q=f q := by sorry

/-- Uniform continuity, with modulus 2 X(N) for the first N values. -/
theorem Results.oracle_use {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (N : ℕ)
    (g : ℕ → ℤ) (hf : Signs f) (hg : Signs g)
    (he : ∀ n≤2*X N, f n=g n) : ∀ n≤N, result G f n=result G g n := by sorry

/-- Earlier tests remain valid for the limiting source. -/
theorem Results.replay_tests {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} (h : Calendar S B ε a X E L G) (hf : Signs f)
    {d : ℤ} (hd : d∈original) (j : ℕ) (A : Finset ℕ) (ha : A ⊆ E (j+1) ∪ range (j+1))
    {i : ℕ} (hi : i≤j) :
    Test d j (X (j+1)) A (a i) (result G f) := by sorry

/-- Arbitrary masks preserve the sign convention and complete multiplicativity. -/
theorem Results.mask_signs {f : ℕ → ℤ} (A : Set ℕ) (hf : Signs f) : Signs (mask A f) := by sorry

/-- Every centre reached by the schedule is repelled on arbitrarily late prefixes,
even when the final mask is selected after seeing the entire output. -/
theorem Results.forever {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ} {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program} {f : ℕ → ℤ} {d : ℤ} {A : Set ℕ} (h : Calendar S B ε a X E L G) (hf : Signs f) (hd : d∈original)
    (ha : FiniteOutside (exposed E) A) (i : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ N : ℕ, j<N ∧
      1/2-1/((j:ℝ)+1) ≤ |avg d (mask A (result G f)) N-a i| := by sorry

/-- The range can be tested by countably many forbidden intervals. -/
theorem Results.centres  (v : ℕ → ℝ) (hb : ∀ n, |v n|≤1)
    (h : ∀ q : ℚ, ∀ᶠ j : ℕ in atTop, ∃ N : ℕ, j<N ∧
      1/2-1/((j:ℝ)+1) ≤ |v N-q|) :
    1≤width v := by sorry

/-- One free reservoir and one continuous transformation work simultaneously for all
three target traces. Compared with Theorem 8.1 the guaranteed oscillation is doubled. -/
theorem Results.doubled  {S : Set ℕ} (hs : Rich S) (B : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ D : Set ℕ, Rich D ∧ (∀ p∈D, p.Prime ∧ p∈S ∧ 2*B<p) ∧
      ∃ F : Program, LocalMap F ∧ ∀ f, Signs f →
        Signs (F f) ∧ Budget f (F f) (ε/2) ∧ (∀ n≤B, F f n=f n) ∧
        (∀ p∈D, F f p=f p) ∧
        ∀ d∈original, ∀ A, FiniteOutside D A → 1≤width (avg d (mask A (F f))) := by sorry

/-- Condensation leaves exactly the shifted harmonic series. -/
theorem Results.thin_series  :
    ¬Summable (fun n : ℕ => 1 / ((n:ℝ)*thinning n)) := by sorry

/-- Rounding the cardinality down costs at most one extra reciprocal per shell. -/
theorem Results.part_compare  (a n : ℕ) :
    primeWeight 8 a n ≤ 2*thinning n*(harmonicMass (part a n)+(1/2:ℝ)^n) := by sorry

/-- Finite membership test by bit length. -/
theorem Results.sparse_test  (a p : ℕ) :
    p∈sparse a ↔ p∈(range (Nat.log 2 p+1)).biUnion (part a) := by sorry

/-- Any reduced class modulo eight supplies a divergent, explicitly thinned parent. -/
theorem Results.sparse_rich {a : ℕ} (ha : a.Coprime 8) : Rich (sparse a) := by sorry

/-- A cardinality estimate summed over all shells meeting the upper range. -/
theorem Results.active_count {x : ℕ} (hx : 1<x) (a : ℕ) :
    (#((active x).biUnion (part a)):ℝ)*log (log x) ≤ 3*#(2*x).primesLE := by sorry

/-- A complete shell may be counted at a partial endpoint. -/
theorem Results.sparse_bound  :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ, ∀ S : Set ℕ, S ⊆ sparse a →
      (#(hits S x):ℝ)*log x*log (log x)≤13*x := by sorry

/-- The reservoir lies in the specified exclusive class, while every trace has
oscillation at least one. The protected pair refers to masks on D alone. -/
theorem Results.obstruction  {d₀ : ℤ} (hd : d₀∈original) (B : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ D : Set ℕ, Rich D ∧ (∀ p∈D, p.Prime ∧ p%8=exclusive d₀ ∧ 2*B<p) ∧
      (∀ᶠ x : ℕ in atTop, (#(hits D x):ℝ)*log x*log (log x)≤13*x) ∧
      ∃ F : Program, LocalMap F ∧ ∀ f, Signs f →
        Signs (F f) ∧ Summable (charge f (F f)) ∧ (∑' p,charge f (F f) p)<ε ∧
        (∀ n≤B, F f n=f n) ∧ (∀ p∈D, F f p=f p) ∧
        ∀ d∈original, ∀ A, FiniteOutside D A → 1≤width (avg d (mask A (F f))) := by sorry

/-- Two possible residues per block of p consecutive arguments. -/
theorem Results.root_count {d : ℤ} {p : ℕ} (hd : d∈original) (N : ℕ) (hp : p.Prime) :
    #(touched d N p) ≤ (N/p+1)*2 := by sorry

/-- A deterministic upper bound for the total number of affected origins. -/
theorem Results.union_cost {d : ℤ} (hd : d∈original) (N : ℕ) (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) :
    (#(P.biUnion (touched d N)):ℝ) ≤ 2*N*harmonicMass P+2*#P := by sorry

/-- Removing the largest element telescopes at its rank, uniformly over every finite test. -/
theorem Results.count_tail {C : Set ℕ} {M : ℕ} (hm : 0<M) (hc : ∀ N≥M, #(hits C (high N))≤N)
    (I : Finset ℕ) (h : ∀ p∈I, p∈C ∧ high M<p) :
    harmonicMass I+4/((M:ℝ)+#I)≤4/M := by sorry

/-- The strictly weaker counting hypothesis implies both tail bounds. -/
theorem Results.harmless_of_small {C : Set ℕ} (hp : ∀ p∈C, p.Prime) (hc : SmallAux C) : Harmless C := by sorry

/-- The class from Corollary 8.4 is included without any regularity hypothesis. -/
theorem Results.half_implies_small {C : Set ℕ} (h : Summable (halfCost C)) : SmallAux C := by sorry

/-- The affected proportion controls a change of mean. -/
theorem Results.mean_change {d : ℤ} {N : ℕ} {f : ℕ → ℤ} {g : ℕ → ℤ} (hf : Signs f) (hg : Signs g)
    (I : Finset ℕ) (h : ∀ i<N, i∉I → f (value d i)=g (value d i)) :
    |avg d f N-avg d g N|≤2*#I/N := by sorry

/-- Arbitrarily small eventual error after freezing all but a finite auxiliary set. -/
theorem Results.truncate {A C D : Set ℕ} {d : ℤ} {f : ℕ → ℤ} (hd : d∈original) (hf : Signs f) (hc : Harmless C) (ha : A⊆D∪C)
    {δ : ℝ} (hed : 0<δ) :
    ∃ B : Set ℕ, FiniteOutside D B ∧
      ∀ᶠ N : ℕ in atTop, |avg d (mask B f) N-avg d (mask A f) N| ≤ δ := by sorry

/-- Oscillation is Lipschitz for the eventual uniform distance. -/
theorem Results.width_transfer  {v w : ℕ → ℝ}
    (hv : ∀ n, |v n|≤1) (hw : ∀ n, |w n|≤1) {δ : ℝ}
    (h : ∀ᶠ n in atTop, |v n-w n|≤δ) :
    width v ≤ width w+2*δ := by sorry

/-- Corollary 8.4 with twice the oscillation and a counting hypothesis in place of
the square-root summability condition. A single mask represents the symmetric difference. -/
theorem Results.robust  {d : ℤ} {D C A : Set ℕ} {f : ℕ → ℤ}
    (hd : d∈original) (hf : Signs f)
    (h : ∀ B, FiniteOutside D B → 1≤width (avg d (mask B f)))
    (hp : ∀ p∈C, p.Prime) (hc : SmallAux C) (ha : A⊆D∪C) :
    1≤width (avg d (mask A f)) := by sorry

/-- The sign quotient of two masks is a completely multiplicative sign. -/
theorem Results.quotient  {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) : Signs (fun n => f n*g n) := by sorry

/-- Source prefix and all nonzero rational norms of the protected pair survive. -/
theorem Results.protected_masks  {d : ℤ} {A : Set ℕ} {f : ℕ → ℤ} {B : ℕ}
    (hd : d∈original) (hf : Signs f) (ha : ∀ p∈A, B<p ∧ p%8=exclusive d) :
    (∀ n≤B, mask A f n=f n) ∧ ∀ e∈original, e≠d → ∀ a b : ℚ,
      a^2-(e:ℚ)*b^2≠0 → signAt (mask A f) (a^2-e*b^2)=signAt f (a^2-e*b^2) := by sorry

end
end SelectiveNormality
end
