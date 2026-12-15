module

public import SelectiveNormality.Exposure

/-! # A continuous output and a single summable change of the base -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SelectiveNormality
@[expose] public section


/-- Successive application to the source, before taking the diagonal. -/
def run (G : ℕ → Program) (f : ℕ → ℤ) : ℕ → ℕ → ℤ := Nat.rec f G

/-- The value at n can be read after at most n stages. -/
def result (G : ℕ → Program) : Program := fun f n => run G f n n

/-- A uniform finite modulus for every output prefix on sign oracles. -/
def LocalMap (F : Program) :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ f g, Signs f → Signs g → (∀ n≤M, f n=g n) → ∀ n≤N, F f n=F g n

variable {S : Set ℕ} {ε : ℝ} {B : ℕ} {a : ℕ → ℝ}
  {X L : ℕ → ℕ} {E : ℕ → Finset ℕ} {G : ℕ → Program}
  {p : ℕ} {f : ℕ → ℤ}

theorem run_signs (h : Calendar S B ε a X E L G) (hf : Signs f) (j : ℕ) :
    Signs (run G f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact ((calendar_plan h j).2.1 _ ih).1

theorem run_prefix (h : Calendar S B ε a X E L G) (hf : Signs f) :
    ∀ j, ∀ n≤2*X j, run G f (j+1) n=run G f j n :=
  fun j => ((calendar_plan h j).2.1 _ (run_signs h hf j)).2.2

theorem result_at (h : Calendar S B ε a X E L G) (hf : Signs f) (i n : ℕ) (hn : n≤2*X i) :
    result G f n=run G f i n :=
  diagonal_eq (rising h) (run_prefix h hf) i n hn

theorem result_free (h : Calendar S B ε a X E L G) (hf : Signs f)
    (hp : p∈exposed E) : result G f p=f p := by
  have he (i : ℕ) : run G f i p=f p := by
    induction i with
    | zero => rfl
    | succ i ih => exact (protected_prime h hp i (run_signs h hf i)).trans ih
  exact he p

/-- Algebraic and metric requirements of Theorem 8.1, for a general parent reservoir. -/
theorem nearby (h : Calendar S B ε a X E L G) (he : 0<ε) (hf : Signs f) :
    Signs (result G f) ∧ Budget f (result G f) (ε/2) ∧
    (∀ n≤B, result G f n=f n) ∧ ∀ q∈exposed E, result G f q=f q := by
  refine ⟨diagonal_signs (u:=run G f) (rising h) (run_prefix h hf) (run_signs h hf),
    diagonal_cost (u:=run G f) (rising h) (run_prefix h hf) he ?_,
    fun n hn => result_at h hf 0 n (by rw [h.1];omega),fun _ => result_free h hf⟩
  exact fun i => ((calendar_plan h i).2.1 _ (run_signs h hf i)).2.1

/-- Uniform continuity, with modulus 2 X(N) for the first N values. -/
theorem oracle_use (h : Calendar S B ε a X E L G) (N : ℕ)
    (g : ℕ → ℤ) (hf : Signs f) (hg : Signs g)
    (he : ∀ n≤2*X N, f n=g n) : ∀ n≤N, result G f n=result G g n := by
  have aux (i : ℕ) (hi : i≤N) : ∀ n≤2*X N, run G f i n=run G g i n := by
    induction i with
    | zero => exact he
    | succ i ih =>
      exact (calendar_plan h i).2.2.2 _ ((rising h).monotone hi) _ _ (ih (by omega))
  intro n hn
  have hle : n≤2*X N := by have : N≤X N := (rising h).id_le N;omega
  rw [result_at h hf N n hle,result_at h hg N n hle,aux N le_rfl n hle]

theorem replay_tests (h : Calendar S B ε a X E L G) (hf : Signs f)
    {d : ℤ} (hd : d∈original) (j : ℕ) (A : Finset ℕ) (ha : A ⊆ E (j+1) ∪ range (j+1))
    {i : ℕ} (hi : i≤j) :
    Test d j (X (j+1)) A (a i) (result G f) :=
  persist hd ((h.2.2 j).2.2.2.2.2.2 _ (run_signs h hf j) d hd A ha i hi)
    le_rfl (result_at h hf (j+1))

end
end SelectiveNormality
end
