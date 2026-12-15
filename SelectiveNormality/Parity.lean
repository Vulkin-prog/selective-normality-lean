module

public import SelectiveNormality.Model

/-! # Triviality on the annihilator of a free prime set -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {U : ℕ → Prop} {m n p : ℕ} {u : ℕ → ℤ}

theorem allowed_mul (hm : 0<m) (hn : 0<n) (h : Allowed U m) :
    Allowed U (m*n) ↔ Allowed U n := by
  unfold Allowed
  simp only [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply,Nat.even_add]
  exact ⟨fun ht q hq hU => (ht q hq hU).mp (h q hq hU),
    fun ht q hq hU => iff_of_true (h q hq hU) (ht q hq hU)⟩

theorem allowed_square (U : ℕ → Prop) (n : ℕ) : Allowed U (n^2) := by
  intro p _ _
  rw [Nat.factorization_pow, two_smul,Finsupp.add_apply]
  exact ⟨_,rfl⟩

theorem allowed_prime (hp : p.Prime) (hn : ¬U p) : Allowed U p := by
  intro q hq hU
  have h : ¬q∣p := fun hd => hn ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd ▸ hU)
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  exact Even.zero

theorem allowed_of_avoids (h : ∀ p : ℕ, p.Prime → p∣m → ¬U p) : Allowed U m := by
  intro p hp hu
  rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => h p hp hd hu)]
  exact Even.zero

theorem one_sign (hu : Signs u) : u 1=1 := by
  have h := hu.2.2 1 1
  rw [one_mul] at h
  rcases hu.2.1 1 one_pos with h'|h'
  · exact h'
  · simp [h'] at h

theorem sign_square (hu : Signs u) (hn : 0<n) : u (n^2)=1 := by
  rw [sq,hu.2.2]
  rcases hu.2.1 n hn with h|h <;> simp [h]

/-- Triviality on positive integers of even order at every free prime. -/
theorem fixed (hu : Signs u) (hz : On U u) (hm : 0<m) (ha : Allowed U m) : u m=1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m=1
    · exact h.symm ▸ one_sign hu
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨b,hb,hbd,hbe,hba⟩ : ∃ b : ℕ, 1<b ∧ b∣m ∧ u b = 1 ∧ Allowed U b := by
      by_cases hU : U p
      · have hv : 1≤m.factorization p :=
          (hp.pow_dvd_iff_le_factorization hm.ne').mp (by simpa using hd)
        obtain ⟨k,hk⟩ := ha p hp hU
        exact ⟨p^2,one_lt_pow₀ hp.one_lt (by decide),
          (hp.pow_dvd_iff_le_factorization hm.ne').mpr (by omega),
          sign_square hu hp.pos,allowed_square U p⟩
      · exact ⟨p,hp.one_lt,hd,hz p hp hU,allowed_prime hp hU⟩
    obtain ⟨x,rfl⟩ := hbd
    have hx : 0<x := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hlt : x<b*x := by nlinarith
    rw [hu.2.2,hbe,one_mul,ih x hlt hx ((allowed_mul (by omega) hx hba).mp ha)]

end
end SelectiveNormality
end
