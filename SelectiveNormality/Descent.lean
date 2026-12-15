module

public import SelectiveNormality.Search

/-! # Correctness and exact domain of the executable certificate procedure -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


variable {m : ℕ} {C : Finset Label}

/-- The verifier checks positivity, both bounds and the exact square identity. -/
theorem check_spec (m : ℕ) (C : Finset Label) :
    check m C = true ↔ 0<m ∧ Cert m C ∧ Short m C := by
  unfold check Cert Short Valid
  rw [decide_eq_true_eq,← Nat.exists_mul_self]
  simp only [isSquare_iff_exists_mul_self,eq_comm (a:=m*readings C)]
  grind

theorem finish_six (hm : 0<m) (hd : m∣6) : Cert m (lastRead m) ∧ Short m (lastRead m) := by
  suffices h : check m (lastRead m) = true from ((check_spec _ _).mp h).2
  have := Nat.le_of_dvd (by decide : 0<6) hd
  interval_cases m <;> revert hd <;> decide +kernel

theorem no_fifth {p : ℕ} (hm : 0<m) (hs : Squarefree m) (ha : Allowed fifth m)
    (hp : p.Prime) (hd : p∣m) : ¬fifth p := by
  intro hf
  have hv : 1≤m.factorization p :=
    (hp.pow_dvd_iff_le_factorization hm.ne').mp (by simpa using hd)
  obtain ⟨k,hk⟩ := ha p hp hf
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  rw [← sq]
  exact (hp.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)

theorem update_ok (prev : ℕ → Finset Label) (hm : 0<m) (ha : Allowed fifth m)
    (ih : ∀ n, 0<n → 4*n≤m → Allowed fifth n → Cert n (prev n) ∧ Short n (prev n)) :
    Cert m (advance prev m) ∧ Short m (advance prev m) := by
  cases he : repeated m with
  | some p =>
    have hmem := List.mem_of_find?_eq_some he
    have hp := Nat.prime_of_mem_primeFactorsList hmem
    have ht := List.find?_some he
    have hd : p^2∣m := of_decide_eq_true ht
    have hn := Nat.div_pos (Nat.le_of_dvd hm hd) (pow_pos hp.pos 2)
    have hl : 4*(m/p^2)≤m := by
      calc
        _ ≤ p^2*(m/p^2) := Nat.mul_le_mul_right _ (by nlinarith [hp.two_le])
        _ = m := Nat.mul_div_cancel' hd
    have hn' : Allowed fifth (m/p^2) :=
      (allowed_mul (pow_pos hp.pos 2) hn (allowed_square fifth p)).mp
        (by rw [Nat.mul_div_cancel' hd];exact ha)
    obtain ⟨hc,hs⟩ := ih _ hn hl hn'
    have hx := square_reduce (d:=p) hc
    rw [Nat.mul_div_cancel' hd] at hx
    simpa only [advance,he,Option.isSome_some,ite_true,Option.getD_some] using
      And.intro hx (shrink hs (show m/p^2≤m by omega))
  | none =>
    have hsf := repeat_none hm he
    cases hf : nextPrime m with
    | none =>
      simpa [advance,he,hf] using finish_six hm (terminal hm hsf hf)
    | some p =>
      obtain ⟨hp,hd,ho⟩ := next_some hf
      have hnot := no_fifth hm hsf ha hp hd
      obtain ⟨l,hl⟩ := pick_some hp ho hnot
      obtain ⟨hv,hr,hv',hc⟩ := picked hl
      let c := reading l / p
      let t := m / p
      have hvp : reading l=p*c := (Nat.mul_div_cancel' hv').symm
      have hmp : m=p*t := (Nat.mul_div_cancel' hd).symm
      have hc0 : 0<c := Nat.div_pos (Nat.le_of_dvd hv.2.2 hv') hp.pos
      have ht0 : 0<t := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
      have ht' := allowed_prime hp hnot
      have ha' := (allowed_mul hp.pos ht0 ht').mp (hmp ▸ ha)
      have hca : Allowed fifth c := (allowed_mul hp.pos hc0 ht').mp
        (hvp ▸ allowed_of_avoids (fun _ hq hqd => clean hv hq hqd))
      have hm' : 4*(c*t)≤m := by
        rw [← mul_assoc,hmp]
        exact Nat.mul_le_mul_right _ hc.le
      obtain ⟨hcert,hshort⟩ := ih _ (Nat.mul_pos hc0 ht0) hm'
        ((allowed_mul hc0 ht0 hca).mpr ha')
      have hcert' := toggle_valid hv hvp hc0 hcert
      rw [← hmp] at hcert'
      have hshort' := short_toggle hshort hm' (hr.trans_le (Nat.le_of_dvd hm hd))
      simpa [advance,he,hf,hl,c,t] using And.intro hcert' hshort'

/-- Each recursive call reduces the integer by a factor of at least four. -/
theorem solve_steps (k m : ℕ) (hm : 0<m) (hk : m<4^k) (ha : Allowed fifth m) :
    let C := advance^[k] (fun _ => ∅) m
    Cert m C ∧ Short m C := by
  induction k generalizing m with
  | zero => simp at hk;omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine update_ok _ hm ha fun n hn hl hna => ih n hn ?_ hna
    rw [pow_succ] at hk
    omega

/-- Strengthened Theorem 9.2, with distinct labels and an executable witness. -/
theorem certificate (hm : 0<m) (ha : Allowed fifth m) :
    Cert m (solve m) ∧ Short m (solve m) := by
  exact solve_steps (Nat.log 4 m+1) m hm (Nat.lt_pow_succ_log_self (by decide) m) ha

/-- Correct acceptance criterion, also at the excluded input zero. -/
theorem verified (m : ℕ) : check m (solve m)=true ↔ 0<m ∧ Allowed fifth m := by
  rw [check_spec]
  exact ⟨fun h => ⟨h.1,necessary h.1 h.2.1⟩,fun h => ⟨h.1,certificate h.1 h.2⟩⟩

/-- Even allowing unlimited height and length does not change the domain. -/
theorem domain_iff (hm : 0<m) : (∃ C, Cert m C) ↔ Allowed fifth m := by
  exact ⟨fun ⟨_,h⟩ => necessary hm h,fun ha => ⟨_,(certificate hm ha).1⟩⟩

end
end SelectiveNormality
end
