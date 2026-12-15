module

public import SelectiveNormality.Model
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.Group

/-! # A fixed-point formula at central elements of an arbitrary image -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {G A : Type} [Group G] [Group A] [Fintype G]

/-- Left coset action fixed-point count. -/
def fixedCount {G : Type} [Group G] [Fintype G] (H : Subgroup G) (g : G) : ℕ :=
  #{x : G ⧸ H | g • x=x}

omit [Fintype G] in
theorem fixed_iff (H : Subgroup G) (x g : G) :
    g • (x : G ⧸ H) = (x : G ⧸ H) ↔ x⁻¹*g*x∈H := by
  rw [eq_comm]
  change (x : G ⧸ H) = ((g*x : G) : G ⧸ H) ↔ _
  rw [QuotientGroup.eq,mul_assoc]

omit [Fintype G] in
theorem conj_fibre (φ : G →* A) {c : A} (hc : ∀ g : G, Commute (φ g) c)
    (x g : G) (h : φ g=c) : φ (x*g*x⁻¹)=c := by
  rw [map_mul,map_mul,map_inv,h,(hc x).eq,mul_assoc,mul_inv_cancel,mul_one]

/-- Conjugation identifies the fibre over a fixed coset with a fibre inside H. -/
theorem coset_fibre (φ : G →* A) (H : Subgroup G) {c : A}
    (hc : ∀ g : G, Commute (φ g) c) (y : G ⧸ H) :
    #{g : G | φ g=c ∧ g • y=y} = #{h : H | φ h=c} := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  symm
  apply card_bij (fun h _ => x*h.val*x⁻¹)
  · intro h hh
    refine mem_filter.mpr ⟨mem_univ _,conj_fibre φ hc x _ (mem_filter.mp hh).2,
      (fixed_iff H _ _).mpr ?_⟩
    simp [mul_assoc]
  · intro h _ h' _ ha
    exact Subtype.ext (mul_left_cancel (mul_right_cancel ha))
  · intro g hg
    obtain ⟨_,he,hx⟩ := mem_filter.mp hg
    refine ⟨⟨x⁻¹*g*x,(fixed_iff H x g).mp hx⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa using conj_fibre φ hc (x⁻¹) g he
    · change x*(x⁻¹*g*x)*x⁻¹=g
      group

theorem fixed_sum (φ : G →* A) (H : Subgroup G) {c : A}
    (hc : ∀ g : G, Commute (φ g) c) :
    (∑ g : G with φ g=c, fixedCount H g) =
      Nat.card (G ⧸ H) * #{h : H | φ h=c} := by
  unfold fixedCount
  simp_rw [card_filter (fun x : G ⧸ H => _ • x=x)]
  rw [sum_comm]
  have h (y : G ⧸ H) : (∑ g : G with φ g=c, if g • y=y then 1 else 0) =
      #{h : H | φ h=c} := by
    rw [← card_filter,filter_filter,coset_fibre φ H hc]
  rw [sum_const_nat (fun x _ => h x),card_univ,Nat.card_eq_fintype_card]

theorem fibre_order (φ : G →* A) (H : Subgroup G) (c : A) :
    #{h : H | φ h=c} * Nat.card (H.map φ) = if c∈H.map φ then Nat.card H else 0 := by
  split
  · rename_i hh
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hh
    let ψ := φ.comp H.subtype
    have hk : #{h : H | φ h=φ x} = Nat.card ψ.ker := by
      rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
      exact Nat.card_congr (ψ.fiberEquivKer ⟨x,hx⟩)
    have hm : ψ.range=H.map φ := by simp [ψ,MonoidHom.range_comp]
    rw [hk,← hm,← Subgroup.index_ker,Subgroup.card_mul_index]
  · rename_i hh
    have hz : (univ.filter fun h : H => φ h=c)= (∅ : Finset H) := by
      ext h
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun he => hh (Subgroup.mem_map.mpr ⟨_,h.property,he⟩)
    rw [hz,card_empty,zero_mul]

/-- Lemma 2.3 does not need surjectivity, and centrality inside the image suffices. -/
theorem central_count (φ : G →* A) (H : Subgroup G) {c : A}
    (hc : ∀ g : G, Commute (φ g) c) :
    (∑ g : G with φ g=c, fixedCount H g) * Nat.card (H.map φ) =
      if c∈H.map φ then Nat.card G else 0 := by
  rw [fixed_sum φ H hc,mul_assoc,fibre_order,← Subgroup.index_eq_card]
  split
  · exact H.index_mul_card
  · exact mul_zero _

/-- The normalized abelian identity as a real-valued fixed-point average. -/
theorem fixed_points {B : Type} [CommGroup B] (φ : G →* B) (H : Subgroup G) (c : B) :
    (∑ g : G with φ g=c, (fixedCount H g:ℝ)) / Nat.card G =
      if c∈H.map φ then 1/(Nat.card (H.map φ):ℝ) else 0 := by
  have h := central_count φ H (c:=c) (fun _ => Commute.all _ _)
  have hg : 0<(Nat.card G:ℝ) := by exact_mod_cast Nat.card_pos (α:=G)
  have : Finite (H.map φ) := ((Set.toFinite (H : Set G)).image φ).to_subtype
  have hh : 0<(Nat.card (H.map φ):ℝ) := by exact_mod_cast Nat.card_pos (α:=H.map φ)
  rw [← Nat.cast_sum]
  split <;> rename_i hc
  · rw [ite_eq_left hc] at h
    rw [div_eq_div_iff hg.ne' hh.ne',one_mul]
    exact_mod_cast h
  · rw [ite_eq_right hc] at h
    have hz := (mul_eq_zero.mp h).resolve_right (Nat.card_pos (α:=H.map φ)).ne'
    simp [hz]

end
end SelectiveNormality
end
