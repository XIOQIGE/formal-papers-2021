module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Matroid.Greedy
public import CslibFrontier.Computability.QueryComplexity.Quantum.BitQuery
public import Papers.arxiv_2111_12900.LowerBounds
public import Papers.arxiv_2111_12900.QuantumComposition

/-!
# Quantum Upper Bounds and Exact Rank Computation

This module formalizes Fact 1, Theorem 5, Theorem 7, and the upper bounds (plus combined `Θ(√n)`
tight bounds) of Theorem 9 from `arXiv:2111.12900` in the `Cslib.Quantum.run` independence-oracle
query model (`Defs.lean`):

- **Section 1 (Fact 1, `main.tex:564-569`)**:
  - `fact_computing_rank_classical`: classical `n`-query greedy rank algorithm bridging upstream
    `Cslib.Query.matroidGreedySelect`.
  - `quantumGreedyRankAlg`, `fact_computing_rank_quantum`: exact (`0`-error) `n`-query reversible
    quantum greedy rank algorithm in `Cslib.Quantum.run` via `Cslib.Quantum.bitQueryAlg`.
- **Section 2 (Central binomial bounds, `orRange_mono` & `rankThenDepSearch`)**:
  - `nat_le_two_mul_sqrt_central_choose`: `n ≤ 2 √(choose n (n / 2))` for all `n : ℕ`.
  - `orRange_mono`: monotonicity of `Cslib.Quantum.orRange` used across subset-search stages.
  - `rankThenDepSearch`: adaptive two-stage `seqComp` combinator computing `r = M.rank` in `n`
    queries and then searching `k`-element subsets for a dependent set in
    `2 * orRange (choose n (n / 2))` queries.
- **Section 3 (Theorem 5, `main.tex:578-583`)**:
  - `uniform_quantum_upper_bound`: deciding `IsUniformMatroid` with error `≤ 1/3` in
    `≤ 18 √(choose n (n / 2))` queries.
- **Section 4 (Theorem 7, `main.tex:723-728`)**:
  - `paving_quantum_upper_bound`: deciding `Matroid.IsPaving` with error `≤ 1/3` in
    `≤ 18 √(choose n (n / 2))` queries.
- **Section 5 (Theorem 9, `main.tex:850-854`)**:
  - `trivial_quantum_upper_bound`, `loopless_quantum_upper_bound`, and
    `trivial_and_loopless_quantum_theta`: `O(√n)` upper bounds (`≤ 8 √n + 8`) paired with the
    matching `Ω(√n)` lower bounds from `LowerBounds.lean`.
-/

public section

namespace Papers.arxiv_2111_12900

open Finset Cslib.Quantum Cslib.Query

/-! ### Section 1: Fact 1 — Classical and Quantum `n`-Query Rank Computation -/

section GreedyRank

/-- **Fact 1 (classical independence-oracle greedy rank)**
(`main.tex`, Section 3.2, ``):
running `Cslib.Query.matroidGreedySelect (List.finRange n)` makes exactly `n` independence queries
and returns a base of `M`, whose cardinality equals `M.rank`. -/
theorem fact_computing_rank_classical {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (oracle : {ι : Type} → IndepQuery (Fin n) ι → ι)
    (horacle : IndepQuery.ImplementsMatroid oracle M) :
    (matroidGreedySelect (List.finRange n)).countQueries oracle = n ∧
      ((matroidGreedySelect (List.finRange n)).eval oracle).card = M.rank := by
  refine ⟨by rw [countQueries_matroidGreedySelect, List.length_finRange], ?_⟩
  have hbasis' := eval_matroidGreedySelect_isBasis' horacle (List.finRange n)
  have hset : {x : Fin n | x ∈ List.finRange n} = M.E := by
    ext x
    simp [hE]
  rw [hset] at hbasis'
  have hbase : M.IsBase (((matroidGreedySelect (List.finRange n)).eval oracle : Finset (Fin n)) :
      Set (Fin n)) := Matroid.isBasis_ground_iff.mp (hbasis'.isBasis (by rfl))
  have hnc := hbase.ncard_eq_rank
  rwa [Set.ncard_coe_finset] at hnc

/-- Workspace for the reversible `n`-query quantum greedy rank algorithm: a boolean decision
history recording which elements `0, …, n - 1` were accepted into the greedy base. -/
abbrev GreedyWork (n : ℕ) := Fin n → Bool

/-- Prefix greedy set selected by history `h` among indices `< k`. -/
def greedySet (n k : ℕ) (h : GreedyWork n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.val < k ∧ h j = true

/-- At `k = 0`, `greedySet` is empty. -/
@[simp] theorem greedySet_zero (n : ℕ) (h : GreedyWork n) : greedySet n 0 h = ∅ := by
  ext j
  simp [greedySet]

/-- Updating `h` at index `k` does not change `greedySet n k.val h`. -/
theorem greedySet_update_self {n : ℕ} (k : Fin n) (h : GreedyWork n) (b : Bool) :
    greedySet n k.val (Function.update h k b) = greedySet n k.val h := by
  ext j
  simp only [greedySet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hj, hupd⟩
    have hne : j ≠ k := fun he => by subst he; exact lt_irrefl _ hj
    rw [Function.update_of_ne hne] at hupd
    exact ⟨hj, hupd⟩
  · rintro ⟨hj, htrue⟩
    have hne : j ≠ k := fun he => by subst he; exact lt_irrefl _ hj
    exact ⟨hj, by rwa [Function.update_of_ne hne]⟩

/-- Advancing `greedySet` from `k` to `k + 1` after updating entry `k` to `b`. -/
theorem greedySet_succ_update {n : ℕ} (k : Fin n) (h : GreedyWork n) (b : Bool) :
    greedySet n (k.val + 1) (Function.update h k b) =
      if b = true then insert k (greedySet n k.val h) else greedySet n k.val h := by
  ext j
  by_cases hb : b = true
  · subst hb
    simp only [greedySet, ↓reduceIte, mem_filter, mem_univ, true_and, mem_insert]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne_val : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
      rw [Function.update_of_ne hjk]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact (hjk rfl).elim
        · exact ⟨by omega, h2⟩
  · have hbf : b = false := Bool.eq_false_iff.mpr hb
    subst hbf
    simp only [greedySet, Bool.false_eq_true, ↓reduceIte, mem_filter, mem_univ, true_and]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne_val : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
      rw [Function.update_of_ne hjk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- XOR a finset `T` into an encoded subset index `i : Fin (2 ^ n)` via symmetric difference. -/
noncomputable def xorIndex (n : ℕ) (T : Finset (Fin n)) (i : Fin (2 ^ n)) : Fin (2 ^ n) :=
  finsetEquivFin n (symmDiff ((finsetEquivFin n).symm i) T)

/-- `xorIndex n T` is an involution. -/
@[simp] theorem xorIndex_involutive (n : ℕ) (T : Finset (Fin n)) (i : Fin (2 ^ n)) :
    xorIndex n T (xorIndex n T i) = i := by
  simp [xorIndex]

/-- XORing `T` into the encoding of `∅` yields the encoding of `T`. -/
@[simp] theorem xorIndex_empty (n : ℕ) (T : Finset (Fin n)) :
    xorIndex n T (finsetEquivFin n ∅) = finsetEquivFin n T := by
  simp [xorIndex, bot_eq_empty]

/-- XORing `T` into the encoding of `T` yields the encoding of `∅`. -/
@[simp] theorem xorIndex_self (n : ℕ) (T : Finset (Fin n)) :
    xorIndex n T (finsetEquivFin n T) = finsetEquivFin n ∅ := by
  simp [xorIndex, bot_eq_empty]

/-- Involutive permutation loading `insert k (greedySet n k.val h)` into the query register. -/
noncomputable def greedyPrepPerm (n : ℕ) (k : Fin n) :
    Equiv.Perm (Fin (2 ^ n) × Bool × GreedyWork n) where
  toFun := fun ⟨i, b, h⟩ => (xorIndex n (insert k (greedySet n k.val h)) i, b, h)
  invFun := fun ⟨i, b, h⟩ => (xorIndex n (insert k (greedySet n k.val h)) i, b, h)
  left_inv := fun ⟨i, b, h⟩ => by simp
  right_inv := fun ⟨i, b, h⟩ => by simp

/-- Involutive permutation uncomputing the query register and swapping the control bit into slot
`k` of the greedy history register. -/
noncomputable def greedyStorePerm (n : ℕ) (k : Fin n) :
    Equiv.Perm (Fin (2 ^ n) × Bool × GreedyWork n) where
  toFun := fun ⟨i, b, h⟩ =>
    (xorIndex n (insert k (greedySet n k.val h)) i, h k, Function.update h k b)
  invFun := fun ⟨i, b, h⟩ =>
    (xorIndex n (insert k (greedySet n k.val h)) i, h k, Function.update h k b)
  left_inv := fun ⟨i, b, h⟩ => by
    simp only [greedySet_update_self, xorIndex_involutive, Function.update_self,
      Function.update_idem, Function.update_eq_self]
  right_inv := fun ⟨i, b, h⟩ => by
    simp only [greedySet_update_self, xorIndex_involutive, Function.update_self,
      Function.update_idem, Function.update_eq_self]

/-- Step permutation schedule `π : ℕ → Equiv.Perm` for the `n`-bit-query greedy rank algorithm. -/
noncomputable def greedyStepPerm (n : ℕ) :
    ℕ → Equiv.Perm (Fin (2 ^ n) × Bool × GreedyWork n) := fun t =>
  if ht0 : t = 0 then
    if hn : 0 < n then greedyPrepPerm n ⟨0, hn⟩ else 1
  else if hlt : t < n then
    greedyPrepPerm n ⟨t, hlt⟩ * greedyStorePerm n ⟨t - 1, by omega⟩
  else if t = n then
    if hn : 0 < n then greedyStorePerm n ⟨n - 1, by omega⟩ else 1
  else 1

/-- Classical greedy decision history after `k` steps on oracle `x`. -/
noncomputable def greedyHist (n : ℕ) (x : Fin (2 ^ n) → Bool) : ℕ → GreedyWork n
  | 0 => fun _ => false
  | k + 1 =>
    if hk : k < n then
      Function.update (greedyHist n x k) ⟨k, hk⟩
        (x (finsetEquivFin n (insert ⟨k, hk⟩ (greedySet n k (greedyHist n x k)))))
    else greedyHist n x k

/-- Unvisited entries `j ≥ k` of `greedyHist n x k` remain `false`. -/
theorem greedyHist_eq_false_of_le (n : ℕ) (x : Fin (2 ^ n) → Bool) (k : ℕ) (j : Fin n)
    (hj : k ≤ j.val) : greedyHist n x k j = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := lt_of_le_of_lt (Nat.le_of_succ_le hj) j.isLt
    have hne : j ≠ ⟨k, hk⟩ := fun he => by
      have hv := congrArg Fin.val he
      dsimp at hv
      omega
    simp only [greedyHist, hk, ↓reduceDIte, Function.update_of_ne hne]
    exact ih (by omega)

/-- Entries `j < k` of `greedyHist n x m` stabilize for all `m ≥ k`. -/
theorem greedyHist_eq_of_lt (n : ℕ) (x : Fin (2 ^ n) → Bool) {k m : ℕ} (hkm : k ≤ m)
    (j : Fin n) (hj : j.val < k) : greedyHist n x m j = greedyHist n x k j := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    by_cases hm : m < n
    · have hne : j ≠ ⟨m, hm⟩ := fun he => by
        have hv := congrArg Fin.val he
        dsimp at hv
        omega
      simp only [greedyHist, hm, ↓reduceDIte, Function.update_of_ne hne, ih]
    · simp only [greedyHist, hm, ↓reduceDIte, ih]

/-- `greedySet` stabilizes once `k` reaches the prefix index. -/
theorem greedySet_greedyHist_mono (n : ℕ) (x : Fin (2 ^ n) → Bool) {k m : ℕ} (hkm : k ≤ m) :
    greedySet n k (greedyHist n x k) ⊆ greedySet n m (greedyHist n x m) := by
  intro j hj
  simp only [greedySet, mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hkm, by rw [greedyHist_eq_of_lt n x hkm j hj.1]; exact hj.2⟩

/-- Exact trace of `bitQueryPerm (greedyStepPerm n) x` on the all-false initial basis state for
`t < n`. -/
private theorem bitQueryPerm_greedyStepPerm_lt (n : ℕ) (x : Fin (2 ^ n) → Bool) (t : ℕ)
    (ht : t < n) :
    bitQueryPerm (greedyStepPerm n) x t (finsetEquivFin n ∅, false, fun _ => false) =
      (finsetEquivFin n (insert ⟨t, ht⟩ (greedySet n t (greedyHist n x t))),
        false, greedyHist n x t) := by
  induction t with
  | zero =>
    have hn : 0 < n := ht
    simp only [bitQueryPerm_zero, greedyStepPerm, ↓reduceDIte, hn, greedyPrepPerm, Equiv.coe_fn_mk,
      greedyHist, xorIndex_empty]
  | succ t ih =>
    have ht_lt : t < n := by omega
    have hstep : greedyStepPerm n (t + 1) =
        greedyPrepPerm n ⟨t + 1, ht⟩ * greedyStorePerm n ⟨t, ht_lt⟩ := by
      simp only [greedyStepPerm, Nat.succ_ne_zero, ht, ↓reduceDIte]
      have hfin : (⟨t + 1 - 1, by omega⟩ : Fin n) = ⟨t, ht_lt⟩ := Fin.ext (by simp)
      rw [hfin]
    rw [bitQueryPerm_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih ht_lt, hstep,
      Equiv.Perm.mul_apply]
    have hbf : bitFlip x (finsetEquivFin n (insert ⟨t, ht_lt⟩ (greedySet n t (greedyHist n x t))),
        false, greedyHist n x t) =
        (finsetEquivFin n (insert ⟨t, ht_lt⟩ (greedySet n t (greedyHist n x t))),
          x (finsetEquivFin n (insert ⟨t, ht_lt⟩ (greedySet n t (greedyHist n x t)))),
          greedyHist n x t) := by
      simp [bitFlip]
    rw [hbf]
    have hfalse : greedyHist n x t ⟨t, ht_lt⟩ = false :=
      greedyHist_eq_false_of_le n x t ⟨t, ht_lt⟩ (le_refl t)
    have hhist : Function.update (greedyHist n x t) ⟨t, ht_lt⟩
        (x (finsetEquivFin n (insert ⟨t, ht_lt⟩ (greedySet n t (greedyHist n x t))))) =
        greedyHist n x (t + 1) := by
      simp [greedyHist, ht_lt]
    simp only [greedyStorePerm, greedyPrepPerm, Equiv.coe_fn_mk, xorIndex_self, hfalse, hhist,
      xorIndex_empty]

/-- Exact final basis state after all `n` bit queries of `greedyStepPerm n`. -/
theorem bitQueryPerm_greedyStepPerm_eq (n : ℕ) (x : Fin (2 ^ n) → Bool) :
    bitQueryPerm (greedyStepPerm n) x n (finsetEquivFin n ∅, false, fun _ => false) =
      (finsetEquivFin n ∅, false, greedyHist n x n) := by
  cases n with
  | zero =>
    simp only [bitQueryPerm_zero, greedyStepPerm, ↓reduceDIte, lt_irrefl, Equiv.Perm.coe_one,
      id_eq, greedyHist]
  | succ m =>
    have hlt : m < m + 1 := Nat.lt_succ_self m
    have hstep : greedyStepPerm (m + 1) (m + 1) = greedyStorePerm (m + 1) ⟨m, hlt⟩ := by
      simp only [greedyStepPerm, Nat.succ_ne_zero, lt_irrefl, ↓reduceDIte, ↓reduceIte,
        Nat.succ_pos]
      have hfin : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, hlt⟩ := Fin.ext (by simp)
      rw [hfin]
    rw [bitQueryPerm_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      bitQueryPerm_greedyStepPerm_lt (m + 1) x m hlt, hstep]
    have hbf : bitFlip x (finsetEquivFin (m + 1)
          (insert ⟨m, hlt⟩ (greedySet (m + 1) m (greedyHist (m + 1) x m))),
        false, greedyHist (m + 1) x m) =
        (finsetEquivFin (m + 1) (insert ⟨m, hlt⟩ (greedySet (m + 1) m (greedyHist (m + 1) x m))),
          x (finsetEquivFin (m + 1)
            (insert ⟨m, hlt⟩ (greedySet (m + 1) m (greedyHist (m + 1) x m)))),
          greedyHist (m + 1) x m) := by
      simp [bitFlip]
    rw [hbf]
    have hfalse : greedyHist (m + 1) x m ⟨m, hlt⟩ = false :=
      greedyHist_eq_false_of_le (m + 1) x m ⟨m, hlt⟩ (le_refl m)
    have hhist : Function.update (greedyHist (m + 1) x m) ⟨m, hlt⟩
        (x (finsetEquivFin (m + 1)
          (insert ⟨m, hlt⟩ (greedySet (m + 1) m (greedyHist (m + 1) x m))))) =
        greedyHist (m + 1) x (m + 1) := by
      simp [greedyHist, hlt]
    simp only [greedyStorePerm, Equiv.coe_fn_mk, xorIndex_self, hfalse, hhist]

/-- The reversible `n`-query quantum greedy rank algorithm in `Cslib.Quantum.run`. -/
noncomputable def quantumGreedyRankAlg (n : ℕ) :
    ℕ → State (2 ^ n) (GreedyWork n) →ₗᵢ[ℂ] State (2 ^ n) (GreedyWork n) :=
  bitQueryAlg n (greedyStepPerm n) LinearIsometry.id LinearIsometry.id

/-- Initial unit state for `quantumGreedyRankAlg n`. -/
noncomputable def quantumGreedyRankInit (n : ℕ) : State (2 ^ n) (GreedyWork n) :=
  ket (finsetEquivFin n ∅, false, fun _ => false)

/-- `quantumGreedyRankInit n` is a unit vector. -/
theorem norm_quantumGreedyRankInit (n : ℕ) : ‖quantumGreedyRankInit n‖ = 1 :=
  norm_ket _

/-- Running `quantumGreedyRankAlg n` for `n` queries on `x` produces the exact computational basis
state `|∅, false, greedyHist n x n⟩`. -/
theorem run_quantumGreedyRankAlg (n : ℕ) (x : Fin (2 ^ n) → Bool) :
    run (quantumGreedyRankAlg n) (quantumGreedyRankInit n) x n =
      ket (finsetEquivFin n ∅, false, greedyHist n x n) := by
  rw [quantumGreedyRankAlg, quantumGreedyRankInit, run_bitQueryAlg, LinearIsometry.id_apply,
    LinearIsometry.id_apply, permute_ket, bitQueryPerm_greedyStepPerm_eq]

/-- On any matroid `M : Matroid (Fin n)` with `M.E = Set.univ`, the final greedy set selected by
`greedyHist n (indepOracle M) n` is a base of `M`. -/
theorem greedySet_greedyHist_isBase {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    M.IsBase ((greedySet n n (greedyHist n (indepOracle M) n) : Finset (Fin n)) : Set (Fin n)) := by
  have hind : ∀ k ≤ n,
      M.Indep ((greedySet n k (greedyHist n (indepOracle M) k) : Finset (Fin n)) :
        Set (Fin n)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkn : k < n := by omega
      have hsucc : greedyHist n (indepOracle M) (k + 1) =
          Function.update (greedyHist n (indepOracle M) k) ⟨k, hkn⟩
            (indepOracle M (finsetEquivFin n
              (insert ⟨k, hkn⟩ (greedySet n k (greedyHist n (indepOracle M) k))))) := by
        simp [greedyHist, hkn]
      rw [hsucc, show k + 1 = (⟨k, hkn⟩ : Fin n).val + 1 from rfl, greedySet_succ_update]
      split_ifs with htrue
      · exact (indepOracle_finsetEquivFin_eq_true M _).mp htrue
      · exact ih (by omega)
  have hspan : M.Spanning
      ((greedySet n n (greedyHist n (indepOracle M) n) : Finset (Fin n)) : Set (Fin n)) := by
    rw [Matroid.spanning_iff_closure_eq]
    refine Set.Subset.antisymm (M.closure_subset_ground _) ?_
    intro e _
    have he_lt : e.val < n := e.isLt
    have hsucc : greedyHist n (indepOracle M) (e.val + 1) =
        Function.update (greedyHist n (indepOracle M) e.val) e
          (indepOracle M (finsetEquivFin n
            (insert e (greedySet n e.val (greedyHist n (indepOracle M) e.val))))) := by
      simp [greedyHist, he_lt]
    have hmem_cl : e ∈ M.closure ((greedySet n (e.val + 1)
        (greedyHist n (indepOracle M) (e.val + 1)) : Finset (Fin n)) : Set (Fin n)) := by
      rw [hsucc, greedySet_succ_update]
      split_ifs with htrue
      · exact M.subset_closure _ (by simp [hE]) (by simp)
      · have hnot : ¬ M.Indep ((insert e (greedySet n e.val
            (greedyHist n (indepOracle M) e.val)) : Finset (Fin n)) : Set (Fin n)) := by
          rw [← indepOracle_finsetEquivFin_eq_true]
          exact htrue
        have hI := hind e.val (Nat.le_of_lt he_lt)
        rw [Finset.coe_insert] at hnot
        have hcl := Matroid.Indep.mem_closure_iff_of_notMem hI (by
          intro hmem
          have hlt := (Finset.mem_filter.mp hmem).2.1
          exact lt_irrefl _ hlt)
        exact hcl.mpr (Matroid.dep_iff.mpr ⟨hnot, by simp [hE]⟩)
    exact M.closure_subset_closure (Finset.coe_subset.mpr
      (greedySet_greedyHist_mono n (indepOracle M) (Nat.succ_le_of_lt he_lt))) hmem_cl
  exact (hind n (le_refl n)).isBase_of_spanning hspan

/-- The number of `true` entries in `greedyHist n (indepOracle M) n` equals `M.rank`. -/
theorem card_filter_greedyHist_eq_rank {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    (Finset.univ.filter fun j : Fin n => greedyHist n (indepOracle M) n j = true).card =
      M.rank := by
  have heq : greedySet n n (greedyHist n (indepOracle M) n) =
      Finset.univ.filter fun j : Fin n => greedyHist n (indepOracle M) n j = true := by
    ext j
    simp [greedySet]
  have hnc := (greedySet_greedyHist_isBase M hE).ncard_eq_rank
  rwa [heq, Set.ncard_coe_finset] at hnc

/-- **Fact 1 (exact `n`-query quantum rank algorithm)**
(`main.tex`, Section 3.2, ``):
`quantumGreedyRankAlg n` computes `Matroid.rank` on `Fin n` with error `0` using exactly `n`
independence-oracle queries in `Cslib.Quantum.run`. -/
theorem fact_computing_rank_quantum (n : ℕ) :
    ComputesMatroidFunc (quantumGreedyRankAlg n) (quantumGreedyRankInit n) n
      (fun p => (Finset.univ.filter fun j : Fin n => p.2.2 j = true).card)
      Matroid.rank 0 := by
  rw [computesMatroidFunc_iff]
  refine ⟨norm_quantumGreedyRankInit n, fun M hE => ?_⟩
  rw [run_quantumGreedyRankAlg, measureProb_ket]
  have hmem : (finsetEquivFin n ∅, false, greedyHist n (indepOracle M) n) ∈
      Finset.univ.filter (fun p : Fin (2 ^ n) × Bool × GreedyWork n =>
        (Finset.univ.filter fun j : Fin n => p.2.2 j = true).card = M.rank) := by
    simp [card_filter_greedyHist_eq_rank M hE]
  simp [hmem]

end GreedyRank

/-! ### Section 2: Central Binomial Bounds and Adaptive Rank-then-Search Combinator -/

section RankThenSearch

/-- Elementary inequality `n ^ 2 ≤ 4 * Nat.choose n (n / 2)` for all `n : ℕ`. -/
theorem sq_le_four_mul_central_choose (n : ℕ) : n ^ 2 ≤ 4 * Nat.choose n (n / 2) := by
  by_cases hn7 : n < 7
  · interval_cases n <;> decide
  · have hn : 7 ≤ n := Nat.le_of_not_lt hn7
    clear hn7
    have hpow : n ^ 2 * (n + 1) ≤ 4 * 2 ^ n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have hstep : (k + 1) ^ 2 * (k + 2) ≤ 2 * (k ^ 2 * (k + 1)) := by
          have : 3 * k + 2 ≤ k ^ 2 := by nlinarith
          nlinarith
        calc
          (k + 1) ^ 2 * (k + 2) ≤ 2 * (k ^ 2 * (k + 1)) := hstep
          _ ≤ 2 * (4 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (k + 1) := by ring
    have hsum : 2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
      rw [← Nat.sum_range_choose n]
      calc
        ∑ k ∈ Finset.range (n + 1), Nat.choose n k
            ≤ ∑ _k ∈ Finset.range (n + 1), Nat.choose n (n / 2) :=
          Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
        _ = (n + 1) * Nat.choose n (n / 2) := by simp
    have hmul : n ^ 2 * (n + 1) ≤ (4 * Nat.choose n (n / 2)) * (n + 1) := by
      calc
        n ^ 2 * (n + 1) ≤ 4 * 2 ^ n := hpow
        _ ≤ 4 * ((n + 1) * Nat.choose n (n / 2)) := Nat.mul_le_mul_left 4 hsum
        _ = (4 * Nat.choose n (n / 2)) * (n + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos n)

/-- For every `n : ℕ`, `n ≤ 2 * √(choose n (n / 2))`. -/
theorem nat_le_two_mul_sqrt_central_choose (n : ℕ) :
    (n : ℝ) ≤ 2 * Real.sqrt (Nat.choose n (n / 2)) := by
  have hsq : (n : ℝ) ^ 2 ≤ (2 * Real.sqrt (Nat.choose n (n / 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnat : (n : ℝ) ^ 2 ≤ 4 * (Nat.choose n (n / 2) : ℝ) := by
      exact_mod_cast sq_le_four_mul_central_choose n
    linarith
  nlinarith [sq_nonneg ((n : ℝ) - 2 * Real.sqrt (Nat.choose n (n / 2))),
    Real.sqrt_nonneg (Nat.choose n (n / 2))]

/-- Monotonicity of `Cslib.Quantum.orRange`. -/
theorem orRange_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : orRange M₁ ≤ orRange M₂ :=
  Nat.mul_le_mul_left 4 (Nat.succ_le_succ (Nat.sqrt_le_sqrt h))

/-- Embedding of `Fin (Nat.choose n k)` into `Fin (2 ^ n)` enumerating all `k`-element subsets of
`Fin n`. -/
noncomputable def rSetsEmb (n k : ℕ) : Fin (Nat.choose n k) ↪ Fin (2 ^ n) :=
  let S := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hcard : S.card = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  { toFun := fun j => finsetEquivFin n (S.equivFin.symm (Fin.cast hcard.symm j)).1
    inj' := fun j₁ j₂ he => by
      have h1 := (finsetEquivFin n).injective he
      have h2 := S.equivFin.symm.injective (Subtype.ext h1)
      exact Fin.cast_injective hcard.symm h2 }

/-- A bit string `!(indepOracle M (rSetsEmb n k j))` is `true` for some `j` iff there exists a
dependent `k`-element subset of `Fin n`. -/
theorem exists_neg_indepOracle_rSetsEmb_iff {n k : ℕ} (M : Matroid (Fin n)) :
    (∃ j : Fin (Nat.choose n k), (!(indepOracle M (rSetsEmb n k j))) = true) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ¬ M.Indep (S : Set (Fin n)) := by
  set P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hcard : P.card = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨j, hj⟩
    set sub := P.equivFin.symm (Fin.cast hcard.symm j)
    refine ⟨sub.1, (Finset.mem_powersetCard.mp sub.2).2, ?_⟩
    rw [← indepOracle_finsetEquivFin_eq_true]
    intro ht
    change (!(indepOracle M (finsetEquivFin n sub.1))) = true at hj
    rw [ht] at hj
    exact Bool.noConfusion hj
  · rintro ⟨S, hScard, hnot⟩
    have hSP : S ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    refine ⟨Fin.cast hcard (P.equivFin ⟨S, hSP⟩), ?_⟩
    have hval : (P.equivFin.symm (Fin.cast hcard.symm (Fin.cast hcard (P.equivFin ⟨S, hSP⟩)))).1 =
        S := by
      simp
    change (!(indepOracle M (finsetEquivFin n _))) = true
    rw [hval, Bool.not_eq_true', Bool.eq_false_iff]
    intro ht
    exact hnot ((indepOracle_finsetEquivFin_eq_true M S).mp ht)

/-- Unified workspace for the adaptive two-stage rank-then-dependent-set-search algorithm. -/
abbrev RankSearchWork (n : ℕ) :=
  GreedyWork n ⊕ ((k : Fin (n + 1)) × OrSearchWork (Nat.choose n k.val) × Bool) ⊕ (Unit × Bool)

/-- Embedding of the greedy-rank workspace into `RankSearchWork n`. -/
def embGreedyWork (n : ℕ) : GreedyWork n ↪ RankSearchWork n :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- Embedding of the parked `orSearch` workspace for size `k ≤ n` into `RankSearchWork n`. -/
def embSearchWork (n : ℕ) (k : Fin (n + 1)) :
    (OrSearchWork (Nat.choose n k.val) × Bool) ↪ RankSearchWork n :=
  ⟨fun w => Sum.inr (Sum.inl ⟨k, w⟩), fun _ _ h => by
    have h1 := Sum.inr.inj h
    have h2 := Sum.inl.inj h1
    exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2⟩

/-- Embedding of the trivial-accept workspace `Unit × Bool` into `RankSearchWork n`. -/
def embTrivialWork (n : ℕ) : (Unit × Bool) ↪ RankSearchWork n :=
  ⟨fun b => Sum.inr (Sum.inr b), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

/-- Extract the computed rank from a Stage 1 `QueryBasis` outcome in `RankSearchWork n`. -/
def decodeStage1Rank {n : ℕ} (q₁ : QueryBasis (2 ^ n) (RankSearchWork n)) : ℕ :=
  match q₁.work with
  | Sum.inl h => (Finset.univ.filter fun j : Fin n => h j = true).card
  | Sum.inr _ => 0

/-- Output decoder for `rankThenDepSearch`: returns `true` if either the trivial-accept branch ran
or the parked negated `orSearch` found no dependent subset. -/
def rankThenDepSearchOut {n : ℕ}
    (p : Fin (2 ^ n) × Bool × (RankSearchWork n × QueryBasis (2 ^ n) (RankSearchWork n))) :
    Bool :=
  match p.2.2.1 with
  | Sum.inl _ => false
  | Sum.inr (Sum.inl ⟨_, w, c⟩) => !(c || w.2.ctrl)
  | Sum.inr (Sum.inr _) => true

/-- Adaptive two-stage quantum query algorithm that first computes `r = M.rank` in `n` queries and
then, if `targetSize r = some k` (with `k ≤ n`), searches all `k`-subsets for a dependent set
(returning `true` iff none is found), or returns `true` immediately if `targetSize r = none`.
Total queries: `n + 2 * orRange (Nat.choose n (n / 2))`. -/
noncomputable def rankThenDepSearch (n : ℕ) (targetSize : ℕ → Option ℕ) :
    ℕ → State (2 ^ n) (RankSearchWork n × QueryBasis (2 ^ n) (RankSearchWork n)) →ₗᵢ[ℂ]
      State (2 ^ n) (RankSearchWork n × QueryBasis (2 ^ n) (RankSearchWork n)) := by
  classical
  let q₀ : QueryBasis (2 ^ n) (RankSearchWork n) :=
    ⟨finsetEquivFin n ∅, false, Sum.inl (fun _ => false)⟩
  let U₁ := liftWorkAlg (embGreedyWork n) (quantumGreedyRankAlg n)
  let U₂ : QueryBasis (2 ^ n) (RankSearchWork n) → ℕ →
      State (2 ^ n) (RankSearchWork n) →ₗᵢ[ℂ] State (2 ^ n) (RankSearchWork n) := fun q₁ =>
    match targetSize (decodeStage1Rank q₁) with
    | none => liftWorkAlg (embTrivialWork n) (parkAny 0 (fun _ => LinearIsometry.id))
    | some k =>
      if hk : k ≤ n then
        liftWorkAlg (embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩)
          (parkAny (orRange (Nat.choose n k) + orRange (Nat.choose n k))
            (negOracleAlg (embedAlg (rSetsEmb n k) (orSearch (Nat.choose n k)))))
      else liftWorkAlg (embTrivialWork n) (parkAny 0 (fun _ => LinearIsometry.id))
  let ψ₂ : QueryBasis (2 ^ n) (RankSearchWork n) → State (2 ^ n) (RankSearchWork n) := fun q₁ =>
    match targetSize (decodeStage1Rank q₁) with
    | none => liftWorkState (embTrivialWork n) (parkAnyInit (ket (finsetEquivFin n ∅, false, ())))
    | some k =>
      if hk : k ≤ n then
        liftWorkState (embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩)
          (parkAnyInit (embedState (rSetsEmb n k) (orSearchInit (Nat.choose n k))))
      else liftWorkState (embTrivialWork n) (parkAnyInit (ket (finsetEquivFin n ∅, false, ())))
  exact seqComp n U₁ U₂ ψ₂ q₀

/-- Initial unit state for `rankThenDepSearch n`. -/
noncomputable def rankThenDepSearchInit (n : ℕ) :
    State (2 ^ n) (RankSearchWork n × QueryBasis (2 ^ n) (RankSearchWork n)) := by
  classical
  exact seqCompInit (liftWorkState (embGreedyWork n) (quantumGreedyRankInit n))
    ⟨finsetEquivFin n ∅, false, Sum.inl (fun _ => false)⟩

/-- Specification of `rankThenDepSearch`: decides the property
`∀ k, targetSize M.rank = some k → ∀ S : Finset (Fin n), S.card = k → M.Indep S` with error at
most `1/3` using `n + 2 * orRange (Nat.choose n (n / 2))` queries. -/
theorem rankThenDepSearch_spec (n : ℕ) (targetSize : ℕ → Option ℕ)
    (htarget : ∀ r ≤ n, ∀ k, targetSize r = some k → k ≤ n) :
    DecidesMatroidProp (rankThenDepSearch n targetSize) (rankThenDepSearchInit n)
      (n + (orRange (Nat.choose n (n / 2)) + orRange (Nat.choose n (n / 2))))
      rankThenDepSearchOut
      (fun M => ∀ k, targetSize M.rank = some k →
        ∀ S : Finset (Fin n), S.card = k → M.Indep (S : Set (Fin n))) (1 / 3) := by
  classical
  let q₀ : QueryBasis (2 ^ n) (RankSearchWork n) :=
    ⟨finsetEquivFin n ∅, false, Sum.inl (fun _ => false)⟩
  let U₁ := liftWorkAlg (embGreedyWork n) (quantumGreedyRankAlg n)
  let ψ₁ := liftWorkState (embGreedyWork n) (quantumGreedyRankInit n)
  let U₂ : QueryBasis (2 ^ n) (RankSearchWork n) → ℕ →
      State (2 ^ n) (RankSearchWork n) →ₗᵢ[ℂ] State (2 ^ n) (RankSearchWork n) := fun q₁ =>
    match targetSize (decodeStage1Rank q₁) with
    | none => liftWorkAlg (embTrivialWork n) (parkAny 0 (fun _ => LinearIsometry.id))
    | some k =>
      if hk : k ≤ n then
        liftWorkAlg (embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩)
          (parkAny (orRange (Nat.choose n k) + orRange (Nat.choose n k))
            (negOracleAlg (embedAlg (rSetsEmb n k) (orSearch (Nat.choose n k)))))
      else liftWorkAlg (embTrivialWork n) (parkAny 0 (fun _ => LinearIsometry.id))
  let ψ₂ : QueryBasis (2 ^ n) (RankSearchWork n) → State (2 ^ n) (RankSearchWork n) := fun q₁ =>
    match targetSize (decodeStage1Rank q₁) with
    | none => liftWorkState (embTrivialWork n) (parkAnyInit (ket (finsetEquivFin n ∅, false, ())))
    | some k =>
      if hk : k ≤ n then
        liftWorkState (embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩)
          (parkAnyInit (embedState (rSetsEmb n k) (orSearchInit (Nat.choose n k))))
      else liftWorkState (embTrivialWork n) (parkAnyInit (ket (finsetEquivFin n ∅, false, ())))
  have hψ₂_norm : ∀ q₁, ‖ψ₂ q₁‖ = 1 := by
    intro q₁
    dsimp only [ψ₂]
    cases h : targetSize (decodeStage1Rank q₁) with
    | none =>
      dsimp only
      rw [LinearIsometry.norm_map, norm_parkAnyInit, norm_ket]
    | some k =>
      dsimp only
      split_ifs with hk
      · have hpos : 0 < Nat.choose n k := Nat.choose_pos hk
        rw [LinearIsometry.norm_map, norm_parkAnyInit, LinearIsometry.norm_map,
          (orSearch_spec hpos).1]
      · rw [LinearIsometry.norm_map, norm_parkAnyInit, norm_ket]
  set T₂ := orRange (Nat.choose n (n / 2)) + orRange (Nat.choose n (n / 2))
  rw [decidesMatroidProp_iff]
  refine ⟨by
    rw [rankThenDepSearchInit, norm_seqCompInit, LinearIsometry.norm_map,
      norm_quantumGreedyRankInit], ?_⟩
  intro M hE
  set hM := greedyHist n (indepOracle M) n
  set q₁star : QueryBasis (2 ^ n) (RankSearchWork n) :=
    ⟨finsetEquivFin n ∅, false, Sum.inl hM⟩
  have hrun1 : run U₁ ψ₁ (indepOracle M) n = ket (QueryBasis.equiv q₁star) := by
    rw [run_liftWorkAlg, run_quantumGreedyRankAlg]
    ext ⟨i, b, w⟩
    cases w with
    | inl h =>
      change (liftWorkState (embGreedyWork n) (ket (finsetEquivFin n ∅, false, hM))).ofLp
        (i, b, embGreedyWork n h) = (ket (QueryBasis.equiv q₁star)).ofLp (i, b, Sum.inl h)
      rw [liftWorkState_apply_image, ket_apply, ket_apply]
      have hiff : (i, b, h) = (finsetEquivFin n ∅, false, hM) ↔
          (i, b, (Sum.inl h : RankSearchWork n)) = QueryBasis.equiv q₁star := by
        simp [q₁star]
      by_cases hc : (i, b, h) = (finsetEquivFin n ∅, false, hM)
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mpr h'))]
    | inr w =>
      rw [liftWorkState_apply_not_mem_range (embGreedyWork n) _ _ _
        (fun _ => by simp [embGreedyWork])]
      simp [ket_apply, q₁star]
  have hrank_q1 : decodeStage1Rank q₁star = M.rank :=
    card_filter_greedyHist_eq_rank M hE
  have hrank_le : M.rank ≤ n := by
    rw [← card_filter_greedyHist_eq_rank M hE]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hprob_eq : ∀ b : Bool,
      measureProb (run (rankThenDepSearch n targetSize) (rankThenDepSearchInit n) (indepOracle M)
          (n + T₂))
        (Finset.univ.filter fun p => rankThenDepSearchOut p = b) =
      measureProb (run (U₂ q₁star) (ψ₂ q₁star) (indepOracle M) T₂)
        (Finset.univ.filter fun p : Fin (2 ^ n) × Bool × RankSearchWork n =>
          rankThenDepSearchOut (p.1, p.2.1, p.2.2, q₁star) = b) := by
    intro b
    change measureProb (run (seqComp n U₁ U₂ ψ₂ q₀) (seqCompInit ψ₁ q₀) (indepOracle M) (n + T₂))
      (Finset.univ.filter fun p => rankThenDepSearchOut p = b) = _
    rw [measureProb_run_seqComp n T₂ U₁ U₂ ψ₁ ψ₂ hψ₂_norm q₀ (indepOracle M)]
    rw [Finset.sum_eq_single q₁star]
    · simp only [hrun1, ket_apply, ↓reduceIte, norm_one, one_pow, one_mul, mem_filter, mem_univ,
        true_and]
    · intro q₁ _ hq₁
      have hne : QueryBasis.equiv q₁ ≠ QueryBasis.equiv q₁star := fun h =>
        hq₁ (QueryBasis.equiv.injective h)
      simp only [hrun1, ket_apply, ite_eq_right hne, norm_zero, zero_pow two_ne_zero, zero_mul]
    · intro hm; exact (hm (mem_univ _)).elim
  cases hts : targetSize M.rank with
  | none =>
    have hPtrue : ∀ k, (none : Option ℕ) = some k →
        ∀ S : Finset (Fin n), S.card = k → M.Indep (S : Set (Fin n)) := by
      intro k hk; simp at hk
    refine ⟨fun _ => ?_, fun hnot => (hnot hPtrue).elim⟩
    rw [hprob_eq true]
    have hU₂ : U₂ q₁star =
        liftWorkAlg (embTrivialWork n) (parkAny 0 (fun _ => LinearIsometry.id)) := by
      simp [U₂, hrank_q1, hts]
    have hψ₂ : ψ₂ q₁star = liftWorkState (embTrivialWork n)
        (parkAnyInit (ket (finsetEquivFin n ∅, false, ()))) := by
      simp [ψ₂, hrank_q1, hts]
    rw [hU₂, hψ₂, run_liftWorkAlg, measureProb_liftWorkState]
    have hfilt : (Finset.univ.filter fun p : Fin (2 ^ n) × Bool × (Unit × Bool) =>
        rankThenDepSearchOut ((p.1, p.2.1, embTrivialWork n p.2.2).1,
          (p.1, p.2.1, embTrivialWork n p.2.2).2.1,
          (p.1, p.2.1, embTrivialWork n p.2.2).2.2, q₁star) = true) = Finset.univ := by
      ext ⟨i, c, w⟩
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rfl
    rw [hfilt, measureProb_univ, norm_run, norm_parkAnyInit, norm_ket, one_pow]
    norm_num
  | some k =>
    have hk : k ≤ n := htarget M.rank hrank_le k hts
    have hpos : 0 < Nat.choose n k := Nat.choose_pos hk
    have hT_le : orRange (Nat.choose n k) + orRange (Nat.choose n k) ≤ T₂ :=
      Nat.add_le_add (orRange_mono (Nat.choose_le_middle k n))
        (orRange_mono (Nat.choose_le_middle k n))
    have hU₂ : U₂ q₁star = liftWorkAlg (embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩)
        (parkAny (orRange (Nat.choose n k) + orRange (Nat.choose n k))
          (negOracleAlg (embedAlg (rSetsEmb n k) (orSearch (Nat.choose n k))))) := by
      simp [U₂, hrank_q1, hts, hk]
    have hψ₂ : ψ₂ q₁star = liftWorkState (embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩)
        (parkAnyInit (embedState (rSetsEmb n k) (orSearchInit (Nat.choose n k)))) := by
      simp [ψ₂, hrank_q1, hts, hk]
    have hstage2 : ∀ b : Bool,
        measureProb (run (U₂ q₁star) (ψ₂ q₁star) (indepOracle M) T₂)
          (Finset.univ.filter fun p : Fin (2 ^ n) × Bool × RankSearchWork n =>
            rankThenDepSearchOut (p.1, p.2.1, p.2.2, q₁star) = b) =
        measureProb (run (orSearch (Nat.choose n k)) (orSearchInit (Nat.choose n k))
            ((fun i => !(indepOracle M i)) ∘ rSetsEmb n k)
            (orRange (Nat.choose n k) + orRange (Nat.choose n k)))
          (Finset.univ.filter fun p : Fin (Nat.choose n k) × Bool × OrSearchWork (Nat.choose n k) =>
            (!(p.2.1 || p.2.2.2.ctrl)) = b) := by
      intro b
      rw [hU₂, hψ₂, run_liftWorkAlg, measureProb_liftWorkState]
      have hfilt : (Finset.univ.filter fun p :
          Fin (2 ^ n) × Bool × (OrSearchWork (Nat.choose n k) × Bool) =>
          rankThenDepSearchOut ((p.1, p.2.1, embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩ p.2.2).1,
            (p.1, p.2.1, embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩ p.2.2).2.1,
            (p.1, p.2.1, embSearchWork n ⟨k, Nat.lt_succ_of_le hk⟩ p.2.2).2.2, q₁star) = b) =
          Finset.univ.filter (fun p :
            Fin (2 ^ n) × Bool × (OrSearchWork (Nat.choose n k) × Bool) =>
            (fun q : Fin (2 ^ n) × Bool × OrSearchWork (Nat.choose n k) =>
              (!(q.2.1 || q.2.2.2.ctrl)) = b) (p.1, p.2.2.2, p.2.2.1)) := by
        ext ⟨i, c, w, b'⟩
        simp only [mem_filter, mem_univ, true_and]
        rfl
      have hp := measureProb_run_parkAny hT_le
        (negOracleAlg (embedAlg (rSetsEmb n k) (orSearch (Nat.choose n k))))
        (embedState (rSetsEmb n k) (orSearchInit (Nat.choose n k)))
        (indepOracle M)
        (fun q : Fin (2 ^ n) × Bool × OrSearchWork (Nat.choose n k) =>
          (!(q.2.1 || q.2.2.2.ctrl)) = b)
      rw [hfilt]
      refine Eq.trans (by convert hp) ?_
      rw [run_negOracleAlg, run_embedAlg, measureProb_embedState]
    set xk : Fin (Nat.choose n k) → Bool := (fun i => !(indepOracle M i)) ∘ rSetsEmb n k
    set ψF := run (orSearch (Nat.choose n k)) (orSearchInit (Nat.choose n k)) xk
      (orRange (Nat.choose n k) + orRange (Nat.choose n k))
    have hnormF : ‖ψF‖ = 1 := by rw [norm_run, (orSearch_spec hpos).1]
    have hspec := (orSearch_spec hpos).2.2 xk
    rw [Cslib.threshold_one_right] at hspec
    have hfilt_false : (Finset.univ.filter fun p :
        Fin (Nat.choose n k) × Bool × OrSearchWork (Nat.choose n k) =>
        (!(p.2.1 || p.2.2.2.ctrl)) = false) = orAccept (Nat.choose n k) := by
      ext ⟨j, b, w, q⟩
      cases b <;> cases q.ctrl <;> simp [orAccept]
    have hfilt_true : (Finset.univ.filter fun p :
        Fin (Nat.choose n k) × Bool × OrSearchWork (Nat.choose n k) =>
        (!(p.2.1 || p.2.2.2.ctrl)) = true) = (orAccept (Nat.choose n k))ᶜ := by
      ext ⟨j, b, w, q⟩
      cases b <;> cases q.ctrl <;> simp [orAccept]
    constructor
    · intro hAllIndep
      rw [hprob_eq true, hstage2 true, hfilt_true, measureProb_compl, hnormF, one_pow]
      have hno : ¬ ∃ j : Fin (Nat.choose n k), xk j = true := by
        intro hex
        obtain ⟨S, hScard, hnot⟩ := (exists_neg_indepOracle_rSetsEmb_iff M).mp hex
        exact hnot (hAllIndep k rfl S hScard)
      simp only [hno, decide_false, Cslib.BitString.bitVal_false] at hspec
      rw [abs_le] at hspec
      linarith
    · intro hNotAll
      rw [hprob_eq false, hstage2 false, hfilt_false]
      have hex : ∃ j : Fin (Nat.choose n k), xk j = true := by
        change ∃ j : Fin (Nat.choose n k), (!(indepOracle M (rSetsEmb n k j))) = true
        rw [exists_neg_indepOracle_rSetsEmb_iff]
        by_contra hnone
        push Not at hnone
        apply hNotAll
        intro k' hk' S hScard
        obtain rfl := Option.some.inj hk'
        exact hnone S hScard
      simp only [hex, decide_true, Cslib.BitString.bitVal_true] at hspec
      rw [abs_le] at hspec
      linarith

/-- Total query count of `rankThenDepSearch` is bounded above by `18 * √(choose n (n / 2))`. -/
theorem rankThenDepSearch_queries_le (n : ℕ) :
    ((n + (orRange (Nat.choose n (n / 2)) + orRange (Nat.choose n (n / 2))) : ℕ) : ℝ) ≤
      18 * Real.sqrt (Nat.choose n (n / 2)) := by
  have hpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
  have h1 : (1 : ℝ) ≤ Real.sqrt (Nat.choose n (n / 2)) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : 1 ≤ Nat.choose n (n / 2) := hpos
    exact_mod_cast this
  have h2 := (orSearch_spec hpos).2.1
  have hn := nat_le_two_mul_sqrt_central_choose n
  push_cast at h2 ⊢
  linarith

end RankThenSearch

/-! ### Section 3: Theorem 5 — Quantum Algorithm for Deciding Uniform Matroids -/

section Theorem5

/-- **Theorem 5 (Uniform matroid decision quantum upper bound)**
(`main.tex`, Section 3.2, ``):
for every `n : ℕ`, there exists a quantum query algorithm deciding `IsUniformMatroid` on `Fin n`
with bounded error `≤ 1/3` using at most `18 √(choose n (n / 2))` independence-oracle queries. -/
theorem uniform_quantum_upper_bound (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W) (ψ₀ : State (2 ^ n) W) (T : ℕ)
      (out : Fin (2 ^ n) × Bool × W → Bool),
      (T : ℝ) ≤ 18 * Real.sqrt (Nat.choose n (n / 2)) ∧
      DecidesMatroidProp U ψ₀ T out IsUniformMatroid (1 / 3) := by
  refine ⟨RankSearchWork n × QueryBasis (2 ^ n) (RankSearchWork n), inferInstance,
    rankThenDepSearch n some, rankThenDepSearchInit n,
    n + (orRange (Nat.choose n (n / 2)) + orRange (Nat.choose n (n / 2))),
    rankThenDepSearchOut, rankThenDepSearch_queries_le n, ?_⟩
  have hspec := rankThenDepSearch_spec n some (fun r hr k hk => by
    obtain rfl := Option.some.inj hk; exact hr)
  obtain ⟨hψ, hM⟩ := decidesMatroidProp_iff.mp hspec
  refine decidesMatroidProp_iff.mpr ⟨hψ, fun M hE => ?_⟩
  have hiff : IsUniformMatroid M ↔
      ∀ k, some M.rank = some k → ∀ S : Finset (Fin n), S.card = k → M.Indep (S : Set (Fin n)) := by
    rw [isUniformMatroid_iff_forall_rank_indep]
    constructor
    · intro h k hk S hScard
      obtain rfl := Option.some.inj hk
      exact h (S : Set (Fin n)) (by simp [hE]) (by rw [Set.ncard_coe_finset, hScard])
    · intro h I _ hIcard
      set If := Set.Finite.toFinset (Set.toFinite I)
      have hIf_eq : (If : Set (Fin n)) = I := Set.Finite.coe_toFinset _
      rw [← hIf_eq, Set.ncard_coe_finset] at hIcard
      rw [← hIf_eq]
      exact h M.rank rfl If hIcard
  simpa only [hiff] using hM M hE

end Theorem5

/-! ### Section 4: Theorem 7 — Quantum Algorithm for Deciding Paving Matroids -/

section Theorem7

/-- **Theorem 7 (Paving matroid decision quantum upper bound)**
(`main.tex`, Section 3.4, ``):
for every `n : ℕ`, there exists a quantum query algorithm deciding `Matroid.IsPaving` on `Fin n`
with bounded error `≤ 1/3` using at most `18 √(choose n (n / 2))` independence-oracle queries. -/
theorem paving_quantum_upper_bound (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W) (ψ₀ : State (2 ^ n) W) (T : ℕ)
      (out : Fin (2 ^ n) × Bool × W → Bool),
      (T : ℝ) ≤ 18 * Real.sqrt (Nat.choose n (n / 2)) ∧
      DecidesMatroidProp U ψ₀ T out Matroid.IsPaving (1 / 3) := by
  let target : ℕ → Option ℕ := fun r => if r ≤ 1 then none else some (r - 1)
  refine ⟨RankSearchWork n × QueryBasis (2 ^ n) (RankSearchWork n), inferInstance,
    rankThenDepSearch n target, rankThenDepSearchInit n,
    n + (orRange (Nat.choose n (n / 2)) + orRange (Nat.choose n (n / 2))),
    rankThenDepSearchOut, rankThenDepSearch_queries_le n, ?_⟩
  have hspec := rankThenDepSearch_spec n target (fun r hr k hk => by
    dsimp only [target] at hk
    by_cases hr1 : r ≤ 1
    · simp [hr1] at hk
    · simp only [hr1, ↓reduceIte, Option.some.injEq] at hk
      omega)
  obtain ⟨hψ, hM⟩ := decidesMatroidProp_iff.mp hspec
  refine decidesMatroidProp_iff.mpr ⟨hψ, fun M hE => ?_⟩
  have hiff : M.IsPaving ↔
      ∀ k, target M.rank = some k →
        ∀ S : Finset (Fin n), S.card = k → M.Indep (S : Set (Fin n)) := by
    by_cases hr1 : M.rank ≤ 1
    · simp only [target, hr1, ↓reduceIte, reduceCtorEq, false_implies, forall_const, iff_true]
      exact isPaving_of_rank_le_one hr1
    · have hr2 : 2 ≤ M.rank := by omega
      simp only [target, hr1, ↓reduceIte, Option.some.injEq, forall_eq']
      exact isPaving_iff_forall_card_rank_sub_one_indep hE hr2
  simpa only [hiff] using hM M hE

end Theorem7

/-! ### Section 5: Theorem 9 — `Θ(√n)` Tight Quantum Bounds for Trivial and Loopless Matroids -/

section Theorem9UpperBounds

/-- The finset of `n` oracle indices encoding singleton subsets `{e}` (`e : Fin n`). -/
noncomputable def singletonOracleSet (n : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.image fun e : Fin n => finsetEquivFin n {e}

/-- `singletonOracleSet n` has cardinality `n`. -/
theorem card_singletonOracleSet (n : ℕ) : (singletonOracleSet n).card = n := by
  rw [singletonOracleSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro e₁ e₂ h
  exact Finset.singleton_injective ((finsetEquivFin n).injective h)

/-- **Theorem 9 (Trivial matroid decision quantum upper bound)**
(`main.tex`, Section 3.5, ``):
for every `n : ℕ`, there exists a quantum query algorithm deciding `IsTrivialMatroid` on `Fin n`
with error `≤ 1/3` using at most `8 √n + 8` independence-oracle queries. -/
theorem trivial_quantum_upper_bound (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W) (ψ₀ : State (2 ^ n) W) (T : ℕ)
      (out : Fin (2 ^ n) × Bool × W → Bool),
      (T : ℝ) ≤ 8 * Real.sqrt n + 8 ∧
      DecidesMatroidProp U ψ₀ T out IsTrivialMatroid (1 / 3) := by
  obtain ⟨W, _, U, ψ₀, T, out, hT, hcomp⟩ :=
    grover_subset_search (N := 2 ^ n) (Nat.two_pow_pos n) (singletonOracleSet n)
  rw [card_singletonOracleSet] at hT
  refine ⟨W, inferInstance, U, ψ₀, T, fun p => !(out p), hT, ?_⟩
  rw [decidesMatroidProp_iff]
  refine ⟨hcomp.norm_init, fun M hE => ?_⟩
  have hiff : IsTrivialMatroid M ↔
      ¬ ∃ i ∈ singletonOracleSet n, indepOracle M i = true := by
    rw [isTrivialMatroid_iff_forall_singleton_not_indep]
    simp only [singletonOracleSet, mem_image, mem_univ, true_and, exists_exists_eq_and,
      indepOracle_finsetEquivFin_eq_true, Finset.coe_singleton, hE, Set.mem_univ, forall_const,
      not_exists]
  have hprob := hcomp.prob_ge (a := indepOracle M) trivial
  simp only [id_eq] at hprob
  constructor
  · intro htriv
    have hno : ¬ ∃ i ∈ singletonOracleSet n, indepOracle M i = true := hiff.mp htriv
    have hdec : decide (∃ i ∈ singletonOracleSet n, indepOracle M i = true) = false :=
      decide_eq_false hno
    rw [hdec] at hprob
    convert hprob using 2
    ext p; simp
  · intro hnot
    have hex : ∃ i ∈ singletonOracleSet n, indepOracle M i = true := by
      by_contra hno; exact hnot (hiff.mpr hno)
    have hdec : decide (∃ i ∈ singletonOracleSet n, indepOracle M i = true) = true :=
      decide_eq_true hex
    rw [hdec] at hprob
    convert hprob using 2
    ext p; simp

/-- **Theorem 9 (Loopless matroid decision quantum upper bound)**
(`main.tex`, Section 3.5, ``):
for every `n : ℕ`, there exists a quantum query algorithm deciding `Matroid.Loopless` on `Fin n`
with error `≤ 1/3` using at most `8 √n + 8` independence-oracle queries. -/
theorem loopless_quantum_upper_bound (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W) (ψ₀ : State (2 ^ n) W) (T : ℕ)
      (out : Fin (2 ^ n) × Bool × W → Bool),
      (T : ℝ) ≤ 8 * Real.sqrt n + 8 ∧
      DecidesMatroidProp U ψ₀ T out Matroid.Loopless (1 / 3) := by
  obtain ⟨W, _, U, ψ₀, T, out, hT, hcomp⟩ :=
    grover_subset_search (N := 2 ^ n) (Nat.two_pow_pos n) (singletonOracleSet n)
  rw [card_singletonOracleSet] at hT
  refine ⟨W, inferInstance, negOracleAlg U, ψ₀, T, fun p => !(out p), hT, ?_⟩
  rw [decidesMatroidProp_iff]
  refine ⟨hcomp.norm_init, fun M hE => ?_⟩
  have hiff : M.Loopless ↔
      ¬ ∃ i ∈ singletonOracleSet n, (!(indepOracle M i)) = true := by
    rw [loopless_iff_forall_singleton_indep]
    constructor
    · intro hall ⟨i, hi, hneg⟩
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
      have hind : M.Indep (({e} : Finset (Fin n)) : Set (Fin n)) := by
        simpa using hall e (by simp [hE])
      rw [← indepOracle_finsetEquivFin_eq_true] at hind
      rw [hind] at hneg
      exact Bool.noConfusion hneg
    · intro hno e _
      by_contra hnot
      apply hno
      refine ⟨finsetEquivFin n {e}, Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩, ?_⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro ht
      exact hnot (by simpa using (indepOracle_finsetEquivFin_eq_true M {e}).mp ht)
  have hprob := hcomp.prob_ge (a := fun i => !(indepOracle M i)) trivial
  simp only [id_eq] at hprob
  rw [← run_negOracleAlg] at hprob
  constructor
  · intro hloop
    have hno : ¬ ∃ i ∈ singletonOracleSet n, (!(indepOracle M i)) = true := hiff.mp hloop
    have hdec : decide (∃ i ∈ singletonOracleSet n, (!(indepOracle M i)) = true) = false :=
      decide_eq_false hno
    rw [hdec] at hprob
    convert hprob using 2
    ext p; simp
  · intro hnot
    have hex : ∃ i ∈ singletonOracleSet n, (!(indepOracle M i)) = true := by
      by_contra hno; exact hnot (hiff.mpr hno)
    have hdec : decide (∃ i ∈ singletonOracleSet n, (!(indepOracle M i)) = true) = true :=
      decide_eq_true hex
    rw [hdec] at hprob
    convert hprob using 2
    ext p; simp

/-- **Theorem 9 (Combined `Θ(√n)` tight quantum query complexity for trivial and loopless)**
(`main.tex`, Section 3.5, ``):
for `n ≥ 1`, both `IsTrivialMatroid` and `Matroid.Loopless` admit `O(√n)` bounded-error quantum
algorithms (`≤ 8 √n + 8` queries at `ε = 1/3`) and require `Ω(√n)` queries for any bounded-error
quantum algorithm (`ε ≤ 1/2`). -/
theorem trivial_and_loopless_quantum_theta.{u} {n : ℕ} (hn : 1 ≤ n) :
    (∃ (W : Type) (_ : Fintype W)
        (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W) (ψ₀ : State (2 ^ n) W) (T : ℕ)
        (out : Fin (2 ^ n) × Bool × W → Bool),
        (T : ℝ) ≤ 8 * Real.sqrt n + 8 ∧
        DecidesMatroidProp U ψ₀ T out IsTrivialMatroid (1 / 3)) ∧
    (∀ (W : Type u) [Fintype W] (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W)
        (ψ₀ : State (2 ^ n) W) (T : ℕ) (out : Fin (2 ^ n) × Bool × W → Bool) (ε : ℝ),
        DecidesMatroidProp U ψ₀ T out IsTrivialMatroid ε → 2 * ε ≤ 1 →
        (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt n ≤ 2 * T) ∧
    (∃ (W : Type) (_ : Fintype W)
        (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W) (ψ₀ : State (2 ^ n) W) (T : ℕ)
        (out : Fin (2 ^ n) × Bool × W → Bool),
        (T : ℝ) ≤ 8 * Real.sqrt n + 8 ∧
        DecidesMatroidProp U ψ₀ T out Matroid.Loopless (1 / 3)) ∧
    (∀ (W : Type u) [Fintype W] (U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W)
        (ψ₀ : State (2 ^ n) W) (T : ℕ) (out : Fin (2 ^ n) × Bool × W → Bool) (ε : ℝ),
        DecidesMatroidProp U ψ₀ T out Matroid.Loopless ε → 2 * ε ≤ 1 →
        (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt n ≤ 2 * T) :=
  ⟨trivial_quantum_upper_bound n,
    fun _ _ _ _ _ _ _ hcomp hε => trivial_quantum_lower_bound hn hcomp hε,
    loopless_quantum_upper_bound n,
    fun _ _ _ _ _ _ _ hcomp hε => loopless_quantum_lower_bound hn hcomp hε⟩

end Theorem9UpperBounds

end Papers.arxiv_2111_12900
