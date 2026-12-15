module

public import SelectiveNormality.Roots

/-! # A counting condition alone suffices -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Little-oh of square root, evaluated at the exact trace heights. -/
def SmallAux (C : Set ℕ) :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop, (#(hits C (high N)):ℝ) ≤ δ*N

variable {C : Set ℕ}

theorem telescope {x y : ℝ} (hx : 0<x) (h : (x+1)^2≤4*y) :
    1/y+4/(x+1)≤4/x := by
  have hy : 0<y := by nlinarith
  field_simp
  nlinarith

/-- Removing the largest element telescopes at its rank, uniformly over every finite test. -/
theorem count_tail {M : ℕ} (hm : 0<M) (hc : ∀ N≥M, #(hits C (high N))≤N)
    (I : Finset ℕ) (h : ∀ p∈I, p∈C ∧ high M<p) :
    harmonicMass I+4/((M:ℝ)+#I)≤4/M := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h0|hi
    · simp [h0,harmonicMass]
    let p := I.max' hi
    have hp : p∈I := I.max'_mem hi
    have he := (h p hp).2
    have hb : M≤p.sqrt := Nat.le_sqrt.mpr (by unfold high at he;nlinarith)
    have ht : #I≤p.sqrt := by
      refine (card_le_card ?_).trans (hc _ hb)
      intro q hq
      obtain ⟨h1,h2⟩ := h q hq
      have hq' : q≤p := I.le_max' q hq
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by
        unfold high; nlinarith [Nat.lt_succ_sqrt p]⟩,h1⟩
    have hs : ((M:ℝ)+#I)^2≤4*p := by
      have hh : (M+#I)^2≤4*p := by nlinarith [Nat.sqrt_le p, Nat.pow_le_pow_left (by omega : M+#I≤2*p.sqrt) 2]
      exact_mod_cast hh
    have hh := ih _ (erase_ssubset hp) (fun q hq => h q (mem_of_mem_erase hq))
    have hk : (M:ℝ)+#I = ((M:ℝ)+#(I.erase p))+1 := by
      exact_mod_cast (by rw [card_erase_of_mem hp];have := card_pos.mpr hi;omega :
        M+#I=M+#(I.erase p)+1)
    rw [hk] at hs ⊢
    have he' := telescope (by positivity) hs
    have hu : harmonicMass I=harmonicMass (I.erase p)+1/(p:ℝ) :=
      (sum_erase_add I (fun q : ℕ => 1/(q:ℝ)) hp).symm
    linarith

/-- The strictly weaker counting hypothesis implies both tail bounds. -/
theorem harmless_of_small (hp : ∀ p∈C, p.Prime) (hc : SmallAux C) : Harmless C := by
  refine ⟨hp,?_,hc⟩
  intro δ hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hc 1 one_pos)
  obtain ⟨n,hn⟩ := exists_nat_gt (4/δ)
  let L := M+n+1
  have hl : 0<L := Nat.succ_pos _
  refine ⟨high L,fun I hi => ?_⟩
  have hb : ∀ N≥L, #(hits C (high N))≤N := by
    intro N hN
    have ht := hM N (by unfold L at hN;omega)
    rw [one_mul] at ht
    exact_mod_cast ht
  have ht := count_tail hl hb I hi
  have hn' : 4/δ≤(L:ℝ) := hn.le.trans (Nat.cast_le.mpr (by unfold L; omega))
  have he := (div_le_iff₀ hd).mp hn'
  have hh : 4/(L:ℝ)≤δ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (ht.trans hh)

end
end SelectiveNormality
end
