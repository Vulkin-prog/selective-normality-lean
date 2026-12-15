module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-! # Protected values, completely multiplicative signs and finite certificates -/
open Finset Real Filter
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

end
end SelectiveNormality
end
