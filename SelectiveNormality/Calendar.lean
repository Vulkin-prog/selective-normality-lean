module

public import SelectiveNormality.FiniteCalendar
public import SelectiveNormality.Harmonic

/-! # An input-independent countable schedule for all three traces -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ}
  {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program}

theorem new_stage (hs : Rich S) (he : 0<ε) (a : ℕ → ℝ) (j X : ℕ) (E : Finset ℕ) :
    ∃ U D L G, Stage S ε a j X E U D L G := by
  obtain ⟨b,hb⟩ := E.exists_nat_subset_range
  obtain ⟨F,hf,hm⟩ := hs (b+2*X)
  let D := E ∪ F
  obtain ⟨c,hc⟩ := D.exists_nat_subset_range
  let L := X+c+1
  let C := original ×ˢ (D ∪ range (j+1)).powerset ×ˢ ((range (j+1)).image a)
  obtain ⟨U,g,hg,ht⟩ := finite_calendar j L C (fun z hz => (mem_product.mp hz).1)
    (by positivity : 0<ε/2^(j+2))
  refine ⟨U,D,L,g,by unfold L;omega,fun p h => ?_,subset_union_left,?_,?_,hg,
    fun f h d hd A hA i hi => ht f h (d,A,a i) ?_⟩
  · have := mem_range.mp (hc h)
    unfold L; omega
  · intro p hp h
    obtain ⟨hp',hs',hb'⟩ := hf p ((mem_union.mp hp).resolve_left h)
    exact ⟨hp',hs',by omega⟩
  · have hd : Disjoint E F := disjoint_left.mpr fun p hp hp' => by
      have := mem_range.mp (hb hp)
      have := (hf p hp').2.2
      omega
    unfold harmonicMass D
    rw [sum_union hd]
    exact add_le_add le_rfl hm
  exact mem_product.mpr ⟨hd,mem_product.mpr ⟨mem_powerset.mpr hA,
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))⟩⟩

/-- One calendar suffices for every input, every target trace and every exposed mask. -/
theorem schedule (hs : Rich S) (B : ℕ) (he : 0<ε) (a : ℕ → ℝ) :
    ∃ X E L G, Calendar S B ε a X E L G := by
  choose U D L G h using new_stage hs he a
  let v : ℕ → ℕ × Finset ℕ := Nat.rec (B,∅)
    (fun j t => (U j t.1 t.2,D j t.1 t.2))
  exact ⟨fun j => (v j).1,fun j => (v j).2,fun j => L j (v j).1 (v j).2,
    fun j => G j (v j).1 (v j).2,rfl,rfl,fun j => h j (v j).1 (v j).2⟩

theorem rising (h : Calendar S B ε a X E L G) : StrictMono X := by
  apply strictMono_nat_of_lt_succ
  intro j
  have t := h.2.2 j
  exact t.1.trans_le t.2.2.2.2.2.1.1

theorem face (h : Calendar S B ε a X E L G) : Monotone E :=
  monotone_nat_of_le_succ fun j => (h.2.2 j).2.2.1

theorem calendar_plan (h : Calendar S B ε a X E L G) (j : ℕ) :
    Plan (X j) (X (j+1)) (ε/2^(j+2)) (G j) := by
  have s := h.2.2 j
  have p := s.2.2.2.2.2.1
  refine ⟨(rising h (Nat.lt_succ_self _)).le,fun f hf => ?_,p.2.2⟩
  obtain ⟨hg,hb,hh⟩ := p.2.1 f hf
  exact ⟨hg,hb,fun n hn => hh n (hn.trans (Nat.mul_le_mul_left _ s.1.le))⟩

end
end SelectiveNormality
end
