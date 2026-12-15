module

public import SelectiveNormality.Fibre

/-! # The two original fibres and the fourth norm forced by three traces -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {u : ℕ → ℤ} {B p : ℕ} {d e : ℤ}

theorem two_sign (h : Protect (original.erase d) B u) : u 2=1 := by
  by_cases hd : d = -1
  · subst d
    exact h.2 2 (by decide) 2 (by decide)
  · exact h.2 (-1) (by simp [original,Ne.symm hd]) 1 (by decide)

/-- Exact equivalence, allowing a prefix of length zero. -/
theorem pair_fibre (hu : Signs u) (hd : d∈original) :
    Protect (original.erase d) B u ↔ On (fun p => B<p ∧ p%8=exclusive d) u := by
  have h0 : Protect (original.erase d) B u ↔ On (fun p => B<p ∧ Inert (original.erase d) p) u := by
    refine ⟨fun h => descend hu h (le_refl 2)
      (fun _ he => small_from_original (mem_of_mem_erase he)) ?_,protects hu⟩
    intro p hp hle _
    have : p=2 := le_antisymm hle hp.two_le
    exact this.symm ▸ two_sign h
  rw [h0]
  exact ⟨fun h p hp hn => h p hp fun g => hn ⟨g.1,(exclusive_iff hp hd).mp g.2⟩,
    fun h p hp hn => h p hp fun g => hn ⟨g.1,(exclusive_iff hp hd).mpr g.2⟩⟩

theorem pair_norm (hu : Signs u) (hd : d∈original) (h : Protect (original.erase d) B u)
    (he : e∈original) (hne : e≠d) : NormFixed e u := by
  exact norms hu ((pair_fibre hu hd).mp h) fun p hp hi =>
    (exclusive_iff hp hd).mpr hi.2 e (mem_erase.mpr ⟨hne,he⟩)

/-- All three original traces, even without a prefix, determine every positive value. -/
theorem original_unique (hu : Signs u) (h : Protect original B u) {n : ℕ} (hn : 0<n) :
    u n=1 := by
  have hd := descend hu h (le_refl 2) (fun _ he => small_from_original he)
    (fun p hp hle _ => by
      have : p=2 := le_antisymm hle hp.two_le
      subst p
      exact h.2 2 (by decide) 2 (by decide))
  exact fixed_by_factors hu hn fun p hp _ => hd p hp fun g => original_rigid hp g.2

/-- A prefix is unnecessary in the collective example. -/
theorem collective (hu : Signs u) :
    Protect triple 0 u ↔ On fifth u := by
  constructor
  · intro h
    have ha := descend hu h (show 2≤3 by decide) (fun _ he => small_from_triple he)
      (fun p hp hle _ => by
        have := hp.two_le
        have : p=2 ∨ p=3 := by omega
        rcases this with rfl|rfl
        · exact h.2 2 (by decide) 2 (by decide)
        · exact h.2 (-2) (by decide) 1 (by decide))
    exact fun p hp hn => ha p hp fun g => hn ((triple_iff hp).mp g.2)
  · exact fun h => protects hu fun p hp hn => h p hp fun g => hn ⟨hp.pos,(triple_iff hp).mpr g⟩

/-- The same sign quotient also fixes the fourth norm, including rational coordinates. -/
theorem fourth_norm (hu : Signs u) (h : Protect triple 0 u) : NormFixed (-3) u := by
  exact norms hu ((collective hu).mp h) fun _ hp hf => fourth_inert hp hf

end
end SelectiveNormality
end
