module

public import SelectiveNormality.Toggle
public import Mathlib.Data.Nat.Sqrt

/-! # An executable search using only the factors of the current integer and single readings -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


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

variable {m p : ℕ} {l : Label}

/-- No repeated prime means that the input is squarefree. -/
theorem repeat_none (hm : 0<m) (h : repeated m = none) : Squarefree m := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  have hh : p∣m := dvd_trans (dvd_mul_right p p) hd
  have ht := List.find?_eq_none.mp h p ((Nat.mem_primeFactorsList hm.ne').mpr ⟨hp,hh⟩)
  exact ht (decide_eq_true (by rwa [sq]))

theorem next_some (h : nextPrime m = some p) : p.Prime ∧ p∣m ∧ 5≤p := by
  have hh := List.mem_of_find?_eq_some h
  have hb := List.find?_some h
  exact ⟨Nat.prime_of_mem_primeFactorsList hh,Nat.dvd_of_mem_primeFactorsList hh,
    of_decide_eq_true hb⟩

theorem terminal (hm : 0<m) (hs : Squarefree m) (h : nextPrime m = none) : m∣6 := by
  have hsub : m.primeFactors ⊆ {2,3} := by
    intro p hp
    have hq := Nat.prime_of_mem_primeFactors hp
    have hx := List.find?_eq_none.mp h p ((Nat.mem_primeFactorsList hm.ne').mpr
      ⟨hq,Nat.dvd_of_mem_primeFactors hp⟩)
    have hu : ¬5≤p := fun hh => hx (decide_eq_true hh)
    have hl := hq.two_le
    have hn : p≠4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hq)
    simp only [mem_insert,mem_singleton]
    omega
  have hd := prod_dvd_prod_of_subset _ _ (fun p => p) hsub
  rw [Nat.prod_primeFactors_of_squarefree hs] at hd
  simpa using hd

/-- Searching through half a residue system always succeeds at an eligible large prime. -/
theorem pick_some (hp : p.Prime) (ho : 5≤p) (hn : ¬fifth p) : ∃ l, pick p=some l := by
  have hn' := mt (triple_iff hp).mp hn
  unfold Inert at hn'
  push Not at hn'
  obtain ⟨e,he,hs⟩ := hn'
  obtain ⟨r,c,hr,hrp,hc,hcp,hv⟩ := quarter hp ho he hs
  have hm' : (r,e) ∈ pool p := by
    refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),?_⟩
    simpa [triple] using he
  have hu : useful p (r,e) := by
    apply decide_eq_true
    rw [show reading (r,e)=p*c from hv,Nat.mul_div_cancel_left _ hp.pos]
    exact ⟨hr,hrp,Nat.mul_pos hp.pos hc,dvd_mul_right _ _,hcp⟩
  cases h : pick p with
  | some l => exact ⟨l,rfl⟩
  | none => exact (List.find?_eq_none.mp h _ hm' hu).elim

theorem picked (h : pick p=some l) :
    Valid l ∧ 2*l.1<p ∧ p∣reading l ∧ 4*(reading l/p)<p := by
  have hb := List.find?_some h
  have hv : 0<l.1 ∧ 2*l.1<p ∧ 0<reading l ∧ p∣reading l ∧ 4*(reading l/p)<p :=
    of_decide_eq_true hb
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
  have he : l.2∈triple := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [triple]
  exact ⟨⟨hv.1,he,hv.2.2.1⟩,hv.2.1,hv.2.2.2⟩

end
end SelectiveNormality
end
