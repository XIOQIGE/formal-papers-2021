module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Martinelli, Max
   Ruts Martinez, John Lygeros, "Parallel and Flexible Dynamic Programming via the Randomized
   Mini-Batch Operator", arXiv:2110.02901, https://arxiv.org/abs/2110.02901. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02901.MDPBackground

/-!
# The Randomized Mini-Batch Operator

Formalization of Section 3.1 of Gargiani, Martinelli, Ruts Martinez, and Lygeros, "Parallel and
Flexible Dynamic Programming via the Randomized Mini-Batch Operator" (`arXiv:2110.02901`): the
updated-state index set $\mathcal{M}_m(i)$, the optimal and policy mini-batch operators $B_m$
and $B_{\mu, m}$, their exact specializations to the Bellman operators ($m \ge n$) and
Gauss-Seidel operators ($m = 1$), and their permuted / re-randomized variants along state
permutations $\sigma \in S_n$.

## Main declarations

- `Papers.arxiv_2110_02901.updatedSet`: the set $\mathcal{M}_m(i)$ of states belonging to
  batches already updated prior to processing state `i` with batch size `m`, with membership
  characterizations (`mem_updatedSet_iff`, `mem_updatedSet_oneBased_iff`), Gauss-Seidel inclusion
  (`updatedSet_subset_gaussSeidelSet`), boundary cases (`updatedSet_zero`, `updatedSet_one`,
  `updatedSet_of_le`, `updatedSet_self`), divisibility monotonicity (`updatedSet_subset_of_dvd`),
  and exact global inclusion characterization (`updatedSet_subset_updatedSet_iff`).
- `Papers.arxiv_2110_02901.miniBatchOp`, `Papers.arxiv_2110_02901.policyMiniBatchOp`: the
  optimal mini-batch operator $B_m$ and policy mini-batch operator $B_{\mu, m}$, together with
  unique recursion characterizations (`eq_miniBatchOp_of_forall`, `eq_policyMiniBatchOp_of_forall`)
  and singleton-action reduction (`policyMiniBatchOp_eq_miniBatchOp_singleton`).
- `Papers.arxiv_2110_02901.miniBatchOp_self`, `Papers.arxiv_2110_02901.policyMiniBatchOp_self`,
  `Papers.arxiv_2110_02901.miniBatchOp_one`, `Papers.arxiv_2110_02901.policyMiniBatchOp_one`:
  exact operator and iterate identities $B_n = T$, $B_{\mu, n} = T_\mu$, $B_1 = F$, and
  $B_{\mu, 1} = F_\mu$.
- `Papers.arxiv_2110_02901.permMiniBatchOp`, `Papers.arxiv_2110_02901.permPolicyMiniBatchOp`,
  `Papers.arxiv_2110_02901.reindexedMiniBatchSeq`: permuted mini-batch operators processing
  states in order $\sigma(0), \dots, \sigma(n - 1)$ and iterated sequences along permutation
  schedules $\sigma : \mathbb{N} \to S_n$.

## Source correspondence

Corresponds to Section 3.1 of `mini_batch_operator.tex`:
- Updated-state index set $\mathcal{M}_m(i)$: `updatedSet`, `mem_updatedSet_oneBased_iff`,
  `updatedSet_subset_gaussSeidelSet`, `updatedSet_one`, `updatedSet_of_le`, `updatedSet_self`,
  `updatedSet_subset_of_dvd`, `updatedSet_subset_updatedSet_iff`.
- Mini-batch operators $B_m$ and $B_{\mu, m}$: `miniBatchOp`, `policyMiniBatchOp`,
  `miniBatchOp_apply`, `policyMiniBatchOp_apply`, `eq_miniBatchOp_of_forall`,
  `eq_policyMiniBatchOp_of_forall`, `policyMiniBatchOp_eq_miniBatchOp_singleton`.
- Specializations to Bellman and Gauss-Seidel operators: `miniBatchOp_of_le`, `miniBatchOp_self`,
  `iterate_miniBatchOp_self`, `policyMiniBatchOp_of_le`, `policyMiniBatchOp_self`,
  `iterate_policyMiniBatchOp_self`, `miniBatchOp_one`, `iterate_miniBatchOp_one`,
  `policyMiniBatchOp_one`, `iterate_policyMiniBatchOp_one`.
- Permuted and randomized state orderings: `permUpdatedSet`, `permMiniBatchOp`,
  `permPolicyMiniBatchOp`, `permMiniBatchOp_one`, `permMiniBatchOp_self`,
  `reindexedMiniBatchSeq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2110_02901

private lemma fin_strong_induction {n : ℕ} {P : Fin n → Prop}
    (h : ∀ i : Fin n, (∀ j : Fin n, j < i → P j) → P i) (i : Fin n) : P i := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih => exact h ⟨k, hk⟩ fun ⟨j, hj⟩ hjk ↦ ih j hjk hj

/-! ### Updated-State Index Set $\mathcal{M}_m(i)$ -/

section UpdatedSet

/-- Set $\mathcal{M}_m(i)$ of states belonging to batches already updated when processing state
`i` with batch size `m`, defined in 0-indexed coordinates by `j.val < m * (i.val / m)`. -/
def updatedSet (n m : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ j.val < m * (i.val / m))

/-- Definitional unfolding of `updatedSet`. -/
lemma updatedSet_def (n m : ℕ) (i : Fin n) :
    updatedSet n m i = Finset.univ.filter (fun j : Fin n ↦ j.val < m * (i.val / m)) := (rfl)

/-- Membership characterization for `updatedSet`:
`j ∈ updatedSet n m i ↔ j.val < m * (i.val / m)`. -/
@[simp, grind =]
lemma mem_updatedSet_iff (n m : ℕ) (i j : Fin n) :
    j ∈ updatedSet n m i ↔ j.val < m * (i.val / m) := by
  simp [updatedSet]

/-- One-based membership characterization for `updatedSet`:
`j ∈ updatedSet n m i ↔ j.val + 1 ≤ m * ((i.val + 1 - 1) / m)`. -/
lemma mem_updatedSet_oneBased_iff (n m : ℕ) (i j : Fin n) :
    j ∈ updatedSet n m i ↔ j.val + 1 ≤ m * ((i.val + 1 - 1) / m) := by
  rw [mem_updatedSet_iff, Nat.add_sub_cancel, Nat.succ_le_iff]

/-- Every state `j ∈ updatedSet n m i` strictly precedes `i`: `j < i`. -/
lemma mem_updatedSet_lt {n m : ℕ} {i j : Fin n} (hj : j ∈ updatedSet n m i) : j < i :=
  Fin.lt_def.mpr ((mem_updatedSet_iff n m i j).mp hj |>.trans_le (Nat.mul_div_le i.val m))

/-- For any batch size `m`, `updatedSet n m i` is contained in the Gauss-Seidel updated-state
set `gaussSeidelSet n i`. -/
theorem updatedSet_subset_gaussSeidelSet (n m : ℕ) (i : Fin n) :
    updatedSet n m i ⊆ gaussSeidelSet n i := fun _ hj ↦
  (mem_gaussSeidelSet_iff n i _).mpr (mem_updatedSet_lt hj)

/-- At the initial state `0 : Fin n`, no prior states have been updated:
`updatedSet n m 0 = ∅`. -/
@[simp, grind =]
lemma updatedSet_zero (n m : ℕ) [NeZero n] :
    updatedSet n m 0 = ∅ := by
  ext j
  simp [Nat.zero_div]

/-- For degenerate batch size `0`, no states have been updated: `updatedSet n 0 i = ∅`. -/
@[simp, grind =]
lemma updatedSet_batch_zero (n : ℕ) (i : Fin n) :
    updatedSet n 0 i = ∅ := by
  ext j
  simp

/-- For batch size `m = 1`, `updatedSet n 1 i` equals `gaussSeidelSet n i`. -/
@[simp, grind =]
lemma updatedSet_one (n : ℕ) (i : Fin n) :
    updatedSet n 1 i = gaussSeidelSet n i := by
  ext j
  rw [mem_updatedSet_iff, mem_gaussSeidelSet_iff, one_mul, Nat.div_one, Fin.lt_def]

/-- Whenever `n ≤ m`, all states lie in a single batch and `updatedSet n m i = ∅`. -/
@[simp, grind =]
lemma updatedSet_of_le (n m : ℕ) (hnm : n ≤ m) (i : Fin n) :
    updatedSet n m i = ∅ := by
  ext j
  simp [Nat.div_eq_of_lt (i.isLt.trans_le hnm)]

/-- For full batch size `m = n`, `updatedSet n n i = ∅`. -/
@[grind =]
lemma updatedSet_self (n : ℕ) (i : Fin n) :
    updatedSet n n i = ∅ :=
  updatedSet_of_le n n le_rfl i

/-- Divisibility monotonicity of `updatedSet`: if `m' ∣ m`, then
`updatedSet n m i ⊆ updatedSet n m' i`. -/
theorem updatedSet_subset_of_dvd (n : ℕ) {m m' : ℕ} (hdvd : m' ∣ m) (i : Fin n) :
    updatedSet n m i ⊆ updatedSet n m' i := by
  rcases hdvd with ⟨k, rfl⟩
  intro j hj
  rw [mem_updatedSet_iff] at hj ⊢
  refine hj.trans_le ?_
  rw [mul_assoc, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_le_mul_left m' (Nat.mul_div_le (i.val / m') k)

/-- Global updated-set inclusion characterization: for positive batch sizes `1 ≤ m'` and
`1 ≤ m`, `updatedSet n m i ⊆ updatedSet n m' i` holds for all `i : Fin n` if and only if
`m' ∣ m` or `n ≤ m`. -/
theorem updatedSet_subset_updatedSet_iff (n m m' : ℕ) (hm' : 1 ≤ m') (hm : 1 ≤ m) :
    (∀ i : Fin n, updatedSet n m i ⊆ updatedSet n m' i) ↔ (m' ∣ m ∨ n ≤ m) := by
  constructor
  · intro h
    rw [or_iff_not_imp_right]
    intro hnm
    have hmn : m < n := Nat.lt_of_not_le hnm
    let i₀ : Fin n := ⟨m, hmn⟩
    let j₀ : Fin n := ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmn⟩
    have hj₀ : j₀ ∈ updatedSet n m i₀ := by
      rw [mem_updatedSet_iff]
      dsimp [i₀, j₀]
      rw [Nat.div_self hm, mul_one]
      exact Nat.sub_lt hm zero_lt_one
    have hj₀' : j₀ ∈ updatedSet n m' i₀ := h i₀ hj₀
    rw [mem_updatedSet_iff] at hj₀'
    dsimp [i₀, j₀] at hj₀'
    have hmod_lt : m % m' < m' := Nat.mod_lt m hm'
    have hdiv_mod : m' * (m / m') + m % m' = m := Nat.div_add_mod m m'
    have hmod_zero : m % m' = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hmod_zero
  · rintro (hdvd | hnm) i
    · exact updatedSet_subset_of_dvd n hdvd i
    · rw [updatedSet_of_le n m hnm i]
      exact Finset.empty_subset _

end UpdatedSet

/-! ### Optimal and Policy Mini-Batch Operators $B_m$ and $B_{\mu, m}$ -/

section MiniBatchOperators

private def miniBatchAux {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J : Fin n → ℝ) (i : Fin n) : ℝ :=
  (admissible i).inf' (hU i) fun u ↦
    g i u +
      α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * J j +
      α * ∑ j ∈ (updatedSet n m i).attach,
        (P i u j.1).toReal * miniBatchAux P admissible hU g α m J j.1
termination_by i.val
decreasing_by
  exact mem_updatedSet_lt j.2

/-- Optimal mini-batch operator $B_m$ updating states in batches of size `m` while incorporating
interim updated values for $j \in \mathcal{M}_m(i)$. -/
def miniBatchOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ miniBatchAux P admissible hU g α m J i

/-- Pointwise evaluation of `miniBatchOp` at state `i`. -/
@[grind =]
theorem miniBatchOp_apply {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J : Fin n → ℝ) (i : Fin n) :
    miniBatchOp P admissible hU g α m J i =
      (admissible i).inf' (hU i) fun u ↦
        g i u +
          α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * J j +
          α * ∑ j ∈ updatedSet n m i,
            (P i u j).toReal * miniBatchOp P admissible hU g α m J j := by
  change miniBatchAux P admissible hU g α m J i = _
  rw [miniBatchAux]
  congr 1; ext u; congr 2
  exact Finset.sum_attach (updatedSet n m i)
    fun j ↦ (P i u j).toReal * miniBatchAux P admissible hU g α m J j

/-- Definitional unfolding of `miniBatchOp`. -/
theorem miniBatchOp_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J : Fin n → ℝ) :
    miniBatchOp P admissible hU g α m J =
      fun i ↦ (admissible i).inf' (hU i) fun u ↦
        g i u +
          α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * J j +
          α * ∑ j ∈ updatedSet n m i,
            (P i u j).toReal * miniBatchOp P admissible hU g α m J j :=
  funext (miniBatchOp_apply P admissible hU g α m J)

/-- Unique characterization of `miniBatchOp`: any vector `K` satisfying the mini-batch
optimality recursion at every state `i` equals `miniBatchOp P admissible hU g α m J`. -/
theorem eq_miniBatchOp_of_forall {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J K : Fin n → ℝ)
    (hK : ∀ i : Fin n, K i = (admissible i).inf' (hU i) fun u ↦
      g i u +
        α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * J j +
        α * ∑ j ∈ updatedSet n m i, (P i u j).toReal * K j) :
    K = miniBatchOp P admissible hU g α m J := by
  ext i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [hK i, miniBatchOp_apply]
    congr 1; ext u; congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j (mem_updatedSet_lt hj)]

/-- At state `0`, `miniBatchOp` agrees with `bellmanOp`. -/
@[simp, grind =]
lemma miniBatchOp_zero {n : ℕ} [NeZero n] {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J : Fin n → ℝ) :
    miniBatchOp P admissible hU g α m J 0 = bellmanOp P admissible hU g α J 0 := by
  rw [miniBatchOp_apply, bellmanOp_apply]
  simp

/-- For degenerate batch size `0`, `miniBatchOp` agrees with `bellmanOp`. -/
@[simp, grind =]
lemma miniBatchOp_batch_zero {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    miniBatchOp P admissible hU g α 0 J = bellmanOp P admissible hU g α J := by
  symm
  refine eq_miniBatchOp_of_forall P admissible hU g α 0 J _ fun i ↦ ?_
  rw [bellmanOp_apply]
  simp

private def policyMiniBatchAux {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (J : Fin n → ℝ) (i : Fin n) : ℝ :=
  g i (μ.act i) +
    α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i (μ.act i) j).toReal * J j +
    α * ∑ j ∈ (updatedSet n m i).attach,
      (P i (μ.act i) j.1).toReal * policyMiniBatchAux P g α μ m J j.1
termination_by i.val
decreasing_by
  exact mem_updatedSet_lt j.2

/-- Policy mini-batch operator $B_{\mu, m}$ updating states in batches of size `m` under
stationary admissible policy $\mu$ while incorporating interim updated values for
$j \in \mathcal{M}_m(i)$. -/
def policyMiniBatchOp {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ policyMiniBatchAux P g α μ m J i

/-- Pointwise evaluation of `policyMiniBatchOp` at state `i`. -/
@[grind =]
theorem policyMiniBatchOp_apply {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (J : Fin n → ℝ) (i : Fin n) :
    policyMiniBatchOp P g α μ m J i =
      g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ updatedSet n m i,
          (P i (μ.act i) j).toReal * policyMiniBatchOp P g α μ m J j := by
  change policyMiniBatchAux P g α μ m J i = _
  rw [policyMiniBatchAux]
  congr 2
  exact Finset.sum_attach (updatedSet n m i)
    fun j ↦ (P i (μ.act i) j).toReal * policyMiniBatchAux P g α μ m J j

/-- Definitional unfolding of `policyMiniBatchOp`. -/
theorem policyMiniBatchOp_def {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (J : Fin n → ℝ) :
    policyMiniBatchOp P g α μ m J =
      fun i ↦ g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ updatedSet n m i,
          (P i (μ.act i) j).toReal * policyMiniBatchOp P g α μ m J j :=
  funext (policyMiniBatchOp_apply P g α μ m J)

/-- Unique characterization of `policyMiniBatchOp`: any vector `K` satisfying the policy
mini-batch recursion at every state `i` equals `policyMiniBatchOp P g α μ m J`. -/
theorem eq_policyMiniBatchOp_of_forall {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (J K : Fin n → ℝ)
    (hK : ∀ i : Fin n, K i =
      g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ updatedSet n m i, (P i (μ.act i) j).toReal * K j) :
    K = policyMiniBatchOp P g α μ m J := by
  ext i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [hK i, policyMiniBatchOp_apply]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j (mem_updatedSet_lt hj)]

/-- At state `0`, `policyMiniBatchOp` agrees with `policyBellmanOp`. -/
@[simp, grind =]
lemma policyMiniBatchOp_zero {n : ℕ} [NeZero n] {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (J : Fin n → ℝ) :
    policyMiniBatchOp P g α μ m J 0 = policyBellmanOp P g α μ J 0 := by
  rw [policyMiniBatchOp_apply, policyBellmanOp_apply]
  simp

/-- For degenerate batch size `0`, `policyMiniBatchOp` agrees with `policyBellmanOp`. -/
@[simp, grind =]
lemma policyMiniBatchOp_batch_zero {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    policyMiniBatchOp P g α μ 0 J = policyBellmanOp P g α μ J := by
  symm
  refine eq_policyMiniBatchOp_of_forall P g α μ 0 J _ fun i ↦ ?_
  rw [policyBellmanOp_apply]
  simp

/-- Reduction of `policyMiniBatchOp` to `miniBatchOp` with singleton admissible action sets
`{μ.act i}`. -/
theorem policyMiniBatchOp_eq_miniBatchOp_singleton {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (m : ℕ) (J : Fin n → ℝ) :
    policyMiniBatchOp P g α μ m J =
      miniBatchOp P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _) g α m J := by
  refine eq_miniBatchOp_of_forall P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
    g α m J (policyMiniBatchOp P g α μ m J) fun i ↦ ?_
  rw [Finset.inf'_singleton, policyMiniBatchOp_apply]

end MiniBatchOperators

/-! ### Exact Specializations to Bellman and Gauss-Seidel Operators -/

section Specializations

/-- Whenever `n ≤ m`, `miniBatchOp` coincides with `bellmanOp`. -/
theorem miniBatchOp_of_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (hnm : n ≤ m) (J : Fin n → ℝ) :
    miniBatchOp P admissible hU g α m J = bellmanOp P admissible hU g α J := by
  symm
  refine eq_miniBatchOp_of_forall P admissible hU g α m J _ fun i ↦ ?_
  rw [bellmanOp_apply]
  simp [updatedSet_of_le n m hnm i]

/-- At full batch size `m = n`, `miniBatchOp` recovers the optimal Bellman operator:
$B_n J = T J$. -/
@[simp, grind =]
theorem miniBatchOp_self {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    miniBatchOp P admissible hU g α n J = bellmanOp P admissible hU g α J :=
  miniBatchOp_of_le P admissible hU g α n le_rfl J

/-- Whenever `n ≤ m`, the `k`-fold iterate of `miniBatchOp` coincides with the `k`-fold iterate
of `bellmanOp`. -/
theorem iterate_miniBatchOp_of_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (hnm : n ≤ m) (k : ℕ) (J : Fin n → ℝ) :
    (miniBatchOp P admissible hU g α m)^[k] J = (bellmanOp P admissible hU g α)^[k] J := by
  have hfun : miniBatchOp P admissible hU g α m = bellmanOp P admissible hU g α :=
    funext (miniBatchOp_of_le P admissible hU g α m hnm)
  rw [hfun]

/-- At full batch size `m = n`, the `k`-fold iterate of `miniBatchOp` equals $T^k J$. -/
@[simp, grind =]
theorem iterate_miniBatchOp_self {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (k : ℕ) (J : Fin n → ℝ) :
    (miniBatchOp P admissible hU g α n)^[k] J = (bellmanOp P admissible hU g α)^[k] J :=
  iterate_miniBatchOp_of_le P admissible hU g α n le_rfl k J

/-- Whenever `n ≤ m`, `policyMiniBatchOp` coincides with `policyBellmanOp`. -/
theorem policyMiniBatchOp_of_le {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (hnm : n ≤ m) (J : Fin n → ℝ) :
    policyMiniBatchOp P g α μ m J = policyBellmanOp P g α μ J := by
  symm
  refine eq_policyMiniBatchOp_of_forall P g α μ m J _ fun i ↦ ?_
  rw [policyBellmanOp_apply]
  simp [updatedSet_of_le n m hnm i]

/-- At full batch size `m = n`, `policyMiniBatchOp` recovers the policy Bellman operator:
$B_{\mu, n} J = T_\mu J$. -/
@[simp, grind =]
theorem policyMiniBatchOp_self {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    policyMiniBatchOp P g α μ n J = policyBellmanOp P g α μ J :=
  policyMiniBatchOp_of_le P g α μ n le_rfl J

/-- Whenever `n ≤ m`, the `k`-fold iterate of `policyMiniBatchOp` coincides with the `k`-fold
iterate of `policyBellmanOp`. -/
theorem iterate_policyMiniBatchOp_of_le {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (hnm : n ≤ m) (k : ℕ) (J : Fin n → ℝ) :
    (policyMiniBatchOp P g α μ m)^[k] J = (policyBellmanOp P g α μ)^[k] J := by
  have hfun : policyMiniBatchOp P g α μ m = policyBellmanOp P g α μ :=
    funext (policyMiniBatchOp_of_le P g α μ m hnm)
  rw [hfun]

/-- At full batch size `m = n`, the `k`-fold iterate of `policyMiniBatchOp` equals
$T_\mu^k J$. -/
@[simp, grind =]
theorem iterate_policyMiniBatchOp_self {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (k : ℕ) (J : Fin n → ℝ) :
    (policyMiniBatchOp P g α μ n)^[k] J = (policyBellmanOp P g α μ)^[k] J :=
  iterate_policyMiniBatchOp_of_le P g α μ n le_rfl k J

/-- At batch size `m = 1`, `miniBatchOp` recovers the optimal Gauss-Seidel operator:
$B_1 J = F J$. -/
@[simp, grind =]
theorem miniBatchOp_one {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    miniBatchOp P admissible hU g α 1 J = gaussSeidelOp P admissible hU g α J := by
  symm
  refine eq_miniBatchOp_of_forall P admissible hU g α 1 J _ fun i ↦ ?_
  rw [gaussSeidelOp_apply]
  simp [updatedSet_one]

/-- At batch size `m = 1`, the `k`-fold iterate of `miniBatchOp` equals $F^k J$. -/
@[simp, grind =]
theorem iterate_miniBatchOp_one {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (k : ℕ) (J : Fin n → ℝ) :
    (miniBatchOp P admissible hU g α 1)^[k] J = (gaussSeidelOp P admissible hU g α)^[k] J := by
  have hfun : miniBatchOp P admissible hU g α 1 = gaussSeidelOp P admissible hU g α :=
    funext (miniBatchOp_one P admissible hU g α)
  rw [hfun]

/-- At batch size `m = 1`, `policyMiniBatchOp` recovers the policy Gauss-Seidel operator:
$B_{\mu, 1} J = F_\mu J$. -/
@[simp, grind =]
theorem policyMiniBatchOp_one {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    policyMiniBatchOp P g α μ 1 J = policyGaussSeidelOp P g α μ J := by
  symm
  refine eq_policyMiniBatchOp_of_forall P g α μ 1 J _ fun i ↦ ?_
  rw [policyGaussSeidelOp_apply]
  simp [updatedSet_one]

/-- At batch size `m = 1`, the `k`-fold iterate of `policyMiniBatchOp` equals $F_\mu^k J$. -/
@[simp, grind =]
theorem iterate_policyMiniBatchOp_one {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (k : ℕ) (J : Fin n → ℝ) :
    (policyMiniBatchOp P g α μ 1)^[k] J = (policyGaussSeidelOp P g α μ)^[k] J := by
  have hfun : policyMiniBatchOp P g α μ 1 = policyGaussSeidelOp P g α μ :=
    funext (policyMiniBatchOp_one P g α μ)
  rw [hfun]

end Specializations

/-! ### Permuted and Randomized State-Ordering Mini-Batch Operators -/

section PermutedOperators

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply]
  refine (tsum_congr fun a ↦ ?_).trans (tsum_ite_eq (e.symm b) p)
  by_cases h : a = e.symm b
  · subst h; simp
  · have h' : b ≠ e a := fun hbe ↦ h ((Equiv.symm_apply_eq e).mpr hbe).symm
    simp [h, h']

private lemma pmf_map_perm_symm_apply {n : ℕ} (p : PMF (Fin n)) (σ : Equiv.Perm (Fin n))
    (l : Fin n) : p.map σ.symm l = p (σ l) := by
  rw [pmf_map_equiv_apply, Equiv.symm_symm]

/-- Set of states already updated when processing state `i` under state permutation `σ`, i.e.
when states are processed in the order `σ 0, σ 1, ..., σ (n - 1)`. -/
def permUpdatedSet (n m : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (updatedSet n m (σ.symm i)).map σ.toEmbedding

/-- Definitional unfolding of `permUpdatedSet`. -/
lemma permUpdatedSet_def (n m : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permUpdatedSet n m σ i = (updatedSet n m (σ.symm i)).map σ.toEmbedding := (rfl)

/-- Membership characterization for `permUpdatedSet`. -/
@[simp, grind =]
lemma mem_permUpdatedSet_iff (n m : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ permUpdatedSet n m σ i ↔ σ.symm j ∈ updatedSet n m (σ.symm i) := by
  rw [permUpdatedSet_def, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨l, hl, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hl
  · intro hj
    exact ⟨σ.symm j, hj, Equiv.apply_symm_apply σ j⟩

/-- At the identity permutation `σ = 1`, `permUpdatedSet` reduces to `updatedSet`. -/
@[simp, grind =]
lemma permUpdatedSet_one (n m : ℕ) (i : Fin n) :
    permUpdatedSet n m (1 : Equiv.Perm (Fin n)) i = updatedSet n m i := by
  ext j
  rw [mem_permUpdatedSet_iff]
  rfl

/-- Whenever `n ≤ m`, `permUpdatedSet n m σ i = ∅`. -/
@[simp, grind =]
lemma permUpdatedSet_of_le (n m : ℕ) (hnm : n ≤ m) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permUpdatedSet n m σ i = ∅ := by
  simp [permUpdatedSet_def, updatedSet_of_le n m hnm]

/-- At full batch size `m = n`, `permUpdatedSet n n σ i = ∅`. -/
@[grind =]
lemma permUpdatedSet_self (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permUpdatedSet n n σ i = ∅ :=
  permUpdatedSet_of_le n n le_rfl σ i

/-- Optimal mini-batch operator $B_m^\sigma$ processing states in the order
$\sigma(0), \sigma(1), \dots, \sigma(n - 1)$, defined by conjugating $(P, \mathcal{U}, g)$ by
$\sigma$. -/
def permMiniBatchOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ miniBatchOp (fun k u ↦ (P (σ k) u).map σ.symm)
    (fun k ↦ admissible (σ k)) (fun k ↦ hU (σ k))
    (fun k u ↦ g (σ k) u) α m (J ∘ σ) (σ.symm i)

/-- Definitional unfolding of `permMiniBatchOp`. -/
lemma permMiniBatchOp_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) :
    permMiniBatchOp P admissible hU g α m σ J =
      fun i ↦ miniBatchOp (fun k u ↦ (P (σ k) u).map σ.symm)
        (fun k ↦ admissible (σ k)) (fun k ↦ hU (σ k))
        (fun k u ↦ g (σ k) u) α m (J ∘ σ) (σ.symm i) := (rfl)

/-- Pointwise evaluation of `permMiniBatchOp` at state `i`. -/
@[grind =]
lemma permMiniBatchOp_apply {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) (i : Fin n) :
    permMiniBatchOp P admissible hU g α m σ J i =
      miniBatchOp (fun k u ↦ (P (σ k) u).map σ.symm)
        (fun k ↦ admissible (σ k)) (fun k ↦ hU (σ k))
        (fun k u ↦ g (σ k) u) α m (J ∘ σ) (σ.symm i) := (rfl)

/-- Explicit sum recursion for `permMiniBatchOp` in original state coordinates using
`permUpdatedSet`. -/
theorem permMiniBatchOp_eq_sum {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) (i : Fin n) :
    permMiniBatchOp P admissible hU g α m σ J i =
      (admissible i).inf' (hU i) fun u ↦
        g i u +
          α * ∑ j ∈ Finset.univ \ permUpdatedSet n m σ i, (P i u j).toReal * J j +
          α * ∑ j ∈ permUpdatedSet n m σ i,
            (P i u j).toReal * permMiniBatchOp P admissible hU g α m σ J j := by
  obtain ⟨k, rfl⟩ := σ.surjective i
  rw [permMiniBatchOp_apply, Equiv.symm_apply_apply, miniBatchOp_apply]
  congr 1; ext u
  have hsdiff :
      Finset.univ \ permUpdatedSet n m σ (σ k) =
        (Finset.univ \ updatedSet n m k).map σ.toEmbedding := by
    rw [permUpdatedSet_def, Equiv.symm_apply_apply]
    have huniv : (Finset.univ : Finset (Fin n)) = Finset.univ.map σ.toEmbedding := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
      exact σ.surjective j
    conv_lhs => rw [huniv]
    exact (Finset.map_sdiff Finset.univ (updatedSet n m k)).symm
  have h1 :
      ∑ j ∈ Finset.univ \ permUpdatedSet n m σ (σ k), (P (σ k) u j).toReal * J j =
        ∑ l ∈ Finset.univ \ updatedSet n m k,
          ((P (σ k) u).map σ.symm l).toReal * (J ∘ σ) l := by
    rw [hsdiff, Finset.sum_map]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Equiv.coe_toEmbedding, pmf_map_perm_symm_apply, Function.comp_apply]
  have h2 :
      ∑ j ∈ permUpdatedSet n m σ (σ k),
          (P (σ k) u j).toReal * permMiniBatchOp P admissible hU g α m σ J j =
        ∑ l ∈ updatedSet n m k,
          ((P (σ k) u).map σ.symm l).toReal *
            miniBatchOp (fun k' u' ↦ (P (σ k') u').map σ.symm)
              (fun k' ↦ admissible (σ k')) (fun k' ↦ hU (σ k'))
              (fun k' u' ↦ g (σ k') u') α m (J ∘ σ) l := by
    rw [permUpdatedSet_def, Equiv.symm_apply_apply, Finset.sum_map]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Equiv.coe_toEmbedding, pmf_map_perm_symm_apply, permMiniBatchOp_apply,
      Equiv.symm_apply_apply]
  rw [h1, h2]

/-- Unique characterization of `permMiniBatchOp`: any vector `K` satisfying the permuted
mini-batch recursion at every state `i` equals `permMiniBatchOp P admissible hU g α m σ J`. -/
theorem eq_permMiniBatchOp_of_forall {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : Equiv.Perm (Fin n)) (J K : Fin n → ℝ)
    (hK : ∀ i : Fin n, K i = (admissible i).inf' (hU i) fun u ↦
      g i u +
        α * ∑ j ∈ Finset.univ \ permUpdatedSet n m σ i, (P i u j).toReal * J j +
        α * ∑ j ∈ permUpdatedSet n m σ i, (P i u j).toReal * K j) :
    K = permMiniBatchOp P admissible hU g α m σ J := by
  ext i
  obtain ⟨k, rfl⟩ := σ.surjective i
  induction k using fin_strong_induction with
  | h k ih =>
    rw [hK (σ k), permMiniBatchOp_eq_sum]
    congr 1; ext u; congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_permUpdatedSet_iff, Equiv.symm_apply_apply] at hj
    have hjk := ih (σ.symm j) (mem_updatedSet_lt hj)
    rw [Equiv.apply_symm_apply] at hjk
    rw [hjk]

/-- At the identity permutation `σ = 1`, `permMiniBatchOp` reduces to `miniBatchOp`. -/
@[simp, grind =]
theorem permMiniBatchOp_one {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J : Fin n → ℝ) :
    permMiniBatchOp P admissible hU g α m 1 J = miniBatchOp P admissible hU g α m J := by
  refine eq_miniBatchOp_of_forall P admissible hU g α m J _ fun i ↦ ?_
  rw [permMiniBatchOp_eq_sum]
  simp

/-- Whenever `n ≤ m`, `permMiniBatchOp` agrees with `bellmanOp` for every permutation `σ`. -/
theorem permMiniBatchOp_of_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (hnm : n ≤ m) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) :
    permMiniBatchOp P admissible hU g α m σ J = bellmanOp P admissible hU g α J := by
  ext i
  obtain ⟨k, rfl⟩ := σ.surjective i
  rw [permMiniBatchOp_apply, Equiv.symm_apply_apply,
    miniBatchOp_of_le _ _ _ _ _ m hnm, bellmanOp_apply, bellmanOp_apply]
  congr 1; ext u
  have hsum :
      ∑ l : Fin n, ((P (σ k) u).map σ.symm l).toReal * (J ∘ σ) l =
        ∑ j : Fin n, (P (σ k) u j).toReal * J j := by
    have hcongr :
        ∑ l : Fin n, ((P (σ k) u).map σ.symm l).toReal * (J ∘ σ) l =
          ∑ l : Fin n, (P (σ k) u (σ l)).toReal * J (σ l) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [pmf_map_perm_symm_apply, Function.comp_apply]
    exact hcongr.trans (Equiv.sum_comp σ fun j ↦ (P (σ k) u j).toReal * J j)
  rw [hsum]

/-- At full batch size `m = n`, `permMiniBatchOp` equals `bellmanOp` for every state
permutation `σ`. -/
@[simp, grind =]
theorem permMiniBatchOp_self {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (σ : Equiv.Perm (Fin n)) (J : Fin n → ℝ) :
    permMiniBatchOp P admissible hU g α n σ J = bellmanOp P admissible hU g α J :=
  permMiniBatchOp_of_le P admissible hU g α n le_rfl σ J

/-- Policy mini-batch operator $B_{\mu, m}^\sigma$ processing states in the order
$\sigma(0), \sigma(1), \dots, \sigma(n - 1)$, defined by conjugating $(P, \mu, g)$ by $\sigma$. -/
def permPolicyMiniBatchOp {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ policyMiniBatchOp (fun k u ↦ (P (σ k) u).map σ.symm)
    (fun k u ↦ g (σ k) u) α
    (AdmissiblePolicy.mkOfMem (fun k ↦ μ.act (σ k)) (fun k ↦ μ.mem (σ k)))
    m (J ∘ σ) (σ.symm i)

/-- Definitional unfolding of `permPolicyMiniBatchOp`. -/
lemma permPolicyMiniBatchOp_def {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) :
    permPolicyMiniBatchOp P g α μ m σ J =
      fun i ↦ policyMiniBatchOp (fun k u ↦ (P (σ k) u).map σ.symm)
        (fun k u ↦ g (σ k) u) α
        (AdmissiblePolicy.mkOfMem (fun k ↦ μ.act (σ k)) (fun k ↦ μ.mem (σ k)))
        m (J ∘ σ) (σ.symm i) := (rfl)

/-- Pointwise evaluation of `permPolicyMiniBatchOp` at state `i`. -/
@[grind =]
lemma permPolicyMiniBatchOp_apply {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) (i : Fin n) :
    permPolicyMiniBatchOp P g α μ m σ J i =
      policyMiniBatchOp (fun k u ↦ (P (σ k) u).map σ.symm)
        (fun k u ↦ g (σ k) u) α
        (AdmissiblePolicy.mkOfMem (fun k ↦ μ.act (σ k)) (fun k ↦ μ.mem (σ k)))
        m (J ∘ σ) (σ.symm i) := (rfl)

/-- Reduction of `permPolicyMiniBatchOp` to `permMiniBatchOp` with singleton admissible action
sets `{μ.act i}`. -/
theorem permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) :
    permPolicyMiniBatchOp P g α μ m σ J =
      permMiniBatchOp P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
        g α m σ J := by
  ext i
  rw [permPolicyMiniBatchOp_apply, permMiniBatchOp_apply,
    policyMiniBatchOp_eq_miniBatchOp_singleton]
  simp only [AdmissiblePolicy.act_mkOfMem]

/-- Explicit sum recursion for `permPolicyMiniBatchOp` in original state coordinates using
`permUpdatedSet`. -/
theorem permPolicyMiniBatchOp_eq_sum {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J : Fin n → ℝ) (i : Fin n) :
    permPolicyMiniBatchOp P g α μ m σ J i =
      g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ permUpdatedSet n m σ i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ permUpdatedSet n m σ i,
          (P i (μ.act i) j).toReal * permPolicyMiniBatchOp P g α μ m σ J j := by
  simp_rw [permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton]
  rw [permMiniBatchOp_eq_sum, Finset.inf'_singleton]

/-- Unique characterization of `permPolicyMiniBatchOp`: any vector `K` satisfying the permuted
policy mini-batch recursion at every state `i` equals `permPolicyMiniBatchOp P g α μ m σ J`. -/
theorem eq_permPolicyMiniBatchOp_of_forall {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (J K : Fin n → ℝ)
    (hK : ∀ i : Fin n, K i =
      g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ permUpdatedSet n m σ i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ permUpdatedSet n m σ i, (P i (μ.act i) j).toReal * K j) :
    K = permPolicyMiniBatchOp P g α μ m σ J := by
  rw [permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton]
  refine eq_permMiniBatchOp_of_forall P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g α m σ J K fun i ↦ ?_
  rw [Finset.inf'_singleton]
  exact hK i

/-- At the identity permutation `σ = 1`, `permPolicyMiniBatchOp` reduces to
`policyMiniBatchOp`. -/
@[simp, grind =]
theorem permPolicyMiniBatchOp_one {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (J : Fin n → ℝ) :
    permPolicyMiniBatchOp P g α μ m 1 J = policyMiniBatchOp P g α μ m J := by
  rw [permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton, permMiniBatchOp_one,
    policyMiniBatchOp_eq_miniBatchOp_singleton]

/-- Whenever `n ≤ m`, `permPolicyMiniBatchOp` agrees with `policyBellmanOp` for every
permutation `σ`. -/
theorem permPolicyMiniBatchOp_of_le {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (hnm : n ≤ m)
    (σ : Equiv.Perm (Fin n)) (J : Fin n → ℝ) :
    permPolicyMiniBatchOp P g α μ m σ J = policyBellmanOp P g α μ J := by
  rw [permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton,
    permMiniBatchOp_of_le _ _ _ _ _ m hnm σ]
  ext i
  rw [bellmanOp_apply, Finset.inf'_singleton, policyBellmanOp_apply]

/-- At full batch size `m = n`, `permPolicyMiniBatchOp` equals `policyBellmanOp` for every
state permutation `σ`. -/
@[simp, grind =]
theorem permPolicyMiniBatchOp_self {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (σ : Equiv.Perm (Fin n)) (J : Fin n → ℝ) :
    permPolicyMiniBatchOp P g α μ n σ J = policyBellmanOp P g α μ J :=
  permPolicyMiniBatchOp_of_le P g α μ n le_rfl σ J

/-- Iterated mini-batch value sequence along a schedule of state permutations
`σ : ℕ → Equiv.Perm (Fin n)`, starting at `J₀` and applying `permMiniBatchOp ... (σ k)` at
step `k`. -/
def reindexedMiniBatchSeq {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => J₀
  | k + 1 =>
    permMiniBatchOp P admissible hU g α m (σ k)
      (reindexedMiniBatchSeq P admissible hU g α m σ J₀ k)

/-- Initial iterate `k = 0` of `reindexedMiniBatchSeq` equals `J₀`. -/
@[simp, grind =]
lemma reindexedMiniBatchSeq_zero {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) :
    reindexedMiniBatchSeq P admissible hU g α m σ J₀ 0 = J₀ := (rfl)

/-- Recursive step `k + 1` of `reindexedMiniBatchSeq`. -/
@[simp, grind =]
lemma reindexedMiniBatchSeq_succ {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedMiniBatchSeq P admissible hU g α m σ J₀ (k + 1) =
      permMiniBatchOp P admissible hU g α m (σ k)
        (reindexedMiniBatchSeq P admissible hU g α m σ J₀ k) := (rfl)

/-- Along a constant permutation schedule `fun _ ↦ τ`, `reindexedMiniBatchSeq` equals the
`k`-fold iterate `(permMiniBatchOp P admissible hU g α m τ)^[k] J₀`. -/
theorem reindexedMiniBatchSeq_const {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (τ : Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedMiniBatchSeq P admissible hU g α m (fun _ ↦ τ) J₀ k =
      (permMiniBatchOp P admissible hU g α m τ)^[k] J₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [reindexedMiniBatchSeq_succ, ih, Function.iterate_succ_apply']

/-- Along the constant identity permutation schedule `fun _ ↦ 1`, `reindexedMiniBatchSeq`
recovers `(miniBatchOp P admissible hU g α m)^[k] J₀`. -/
@[simp, grind =]
theorem reindexedMiniBatchSeq_one {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedMiniBatchSeq P admissible hU g α m (fun _ ↦ 1) J₀ k =
      (miniBatchOp P admissible hU g α m)^[k] J₀ := by
  rw [reindexedMiniBatchSeq_const]
  have hfun : permMiniBatchOp P admissible hU g α m 1 = miniBatchOp P admissible hU g α m :=
    funext (permMiniBatchOp_one P admissible hU g α m)
  rw [hfun]

/-- Whenever `n ≤ m`, `reindexedMiniBatchSeq` agrees with Bellman value iteration
`(bellmanOp P admissible hU g α)^[k] J₀` for every permutation schedule `σ`. -/
theorem reindexedMiniBatchSeq_of_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (hnm : n ≤ m)
    (σ : ℕ → Equiv.Perm (Fin n)) (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedMiniBatchSeq P admissible hU g α m σ J₀ k =
      (bellmanOp P admissible hU g α)^[k] J₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reindexedMiniBatchSeq_succ, ih,
      permMiniBatchOp_of_le P admissible hU g α m hnm (σ k),
      Function.iterate_succ_apply']

/-- At full batch size `m = n`, `reindexedMiniBatchSeq` agrees with Bellman value iteration
`(bellmanOp P admissible hU g α)^[k] J₀` for every permutation schedule `σ`. -/
@[simp, grind =]
theorem reindexedMiniBatchSeq_self {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedMiniBatchSeq P admissible hU g α n σ J₀ k =
      (bellmanOp P admissible hU g α)^[k] J₀ :=
  reindexedMiniBatchSeq_of_le P admissible hU g α n le_rfl σ J₀ k

/-- Iterated policy mini-batch value sequence along a schedule of state permutations
`σ : ℕ → Equiv.Perm (Fin n)` under stationary admissible policy `μ`. -/
def reindexedPolicyMiniBatchSeq {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => J₀
  | k + 1 =>
    permPolicyMiniBatchOp P g α μ m (σ k)
      (reindexedPolicyMiniBatchSeq P g α μ m σ J₀ k)

/-- Initial iterate `k = 0` of `reindexedPolicyMiniBatchSeq` equals `J₀`. -/
@[simp, grind =]
lemma reindexedPolicyMiniBatchSeq_zero {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) :
    reindexedPolicyMiniBatchSeq P g α μ m σ J₀ 0 = J₀ := (rfl)

/-- Recursive step `k + 1` of `reindexedPolicyMiniBatchSeq`. -/
@[simp, grind =]
lemma reindexedPolicyMiniBatchSeq_succ {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedPolicyMiniBatchSeq P g α μ m σ J₀ (k + 1) =
      permPolicyMiniBatchOp P g α μ m (σ k)
        (reindexedPolicyMiniBatchSeq P g α μ m σ J₀ k) := (rfl)

/-- At full batch size `m = n`, `reindexedPolicyMiniBatchSeq` agrees with policy Bellman
iteration `(policyBellmanOp P g α μ)^[k] J₀` for every permutation schedule `σ`. -/
@[simp, grind =]
theorem reindexedPolicyMiniBatchSeq_self {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedPolicyMiniBatchSeq P g α μ n σ J₀ k =
      (policyBellmanOp P g α μ)^[k] J₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reindexedPolicyMiniBatchSeq_succ, ih, permPolicyMiniBatchOp_self,
      Function.iterate_succ_apply']

end PermutedOperators

/-! ### Four-State Benchmark Witness -/

section FinFourWitness

/-- Non-degenerate four-state witness with batch size `m = 2`: on a four-state deterministic MDP
constructed via `mkTransitionPMF`, `miniBatchOp` with batch size `2` updates `{0, 1}` in the
first batch and `{2, 3}` in parallel in the second batch, strictly separating `bellmanOp` (`m = 4`),
`miniBatchOp` (`m = 2`), and `gaussSeidelOp` (`m = 1`) at state `3`. -/
theorem exists_bellmanOp_lt_miniBatchOp_lt_gaussSeidelOp_fin_four :
    ∃ (P : Fin 4 → Unit → PMF (Fin 4)) (admissible : Fin 4 → Finset Unit)
      (hU : ∀ i : Fin 4, (admissible i).Nonempty) (g : Fin 4 → Unit → ℝ)
      (J : Fin 4 → ℝ),
      bellmanOp P admissible hU g (1 / 2) J 3 <
        miniBatchOp P admissible hU g (1 / 2) 2 J 3 ∧
      miniBatchOp P admissible hU g (1 / 2) 2 J 3 <
        gaussSeidelOp P admissible hU g (1 / 2) J 3 := by
  let next : Fin 4 → Fin 4
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 1
  let p : Fin 4 → Unit → Fin 4 → ℝ := fun i _ j ↦ if j = next i then 1 else 0
  have hp0 : ∀ i u j, 0 ≤ p i u j := fun i _ j ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp1 : ∀ i u, ∑ j : Fin 4, p i u j = 1 := fun i _ ↦ by
    fin_cases i <;> simp [p, next]
  let P := mkTransitionPMF p hp0 hp1
  have hP : ∀ i u j, (P i u j).toReal = p i u j :=
    fun i u j ↦ toReal_mkTransitionPMF_apply p hp0 hp1 i u j
  let admissible : Fin 4 → Finset Unit := fun _ ↦ {()}
  have hU : ∀ i : Fin 4, (admissible i).Nonempty := fun _ ↦ Finset.singleton_nonempty ()
  let g : Fin 4 → Unit → ℝ := fun _ _ ↦ 1
  let J : Fin 4 → ℝ := 0
  have hT3 : bellmanOp P admissible hU g (1 / 2) J 3 = 1 := by
    rw [bellmanOp_apply, Finset.inf'_singleton]
    simp [hP, p, next, g, J]
  have hB0 : miniBatchOp P admissible hU g (1 / 2) 2 J 0 = 1 := by
    rw [miniBatchOp_apply, Finset.inf'_singleton]
    simp [hP, p, next, g, J, updatedSet]
  have hB1 : miniBatchOp P admissible hU g (1 / 2) 2 J 1 = 1 := by
    rw [miniBatchOp_apply, Finset.inf'_singleton]
    simp [hP, p, next, g, J, updatedSet]
  have hB3 : miniBatchOp P admissible hU g (1 / 2) 2 J 3 = 3 / 2 := by
    rw [miniBatchOp_apply, Finset.inf'_singleton]
    simp only [hP, p, next, g, J, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum :
        ∑ j ∈ updatedSet 4 2 3,
          (if j = (1 : Fin 4) then (1 : ℝ) else 0) *
            miniBatchOp P admissible hU g (1 / 2) 2 J j =
          miniBatchOp P admissible hU g (1 / 2) 2 J 1 := by
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hnot
        exfalso
        exact hnot (by simp)
    rw [hsum, hB1]
    norm_num
  have hF0 : gaussSeidelOp P admissible hU g (1 / 2) J 0 = 1 := by
    rw [gaussSeidelOp_zero, bellmanOp_apply, Finset.inf'_singleton]
    simp [hP, p, next, g, J]
  have hF1 : gaussSeidelOp P admissible hU g (1 / 2) J 1 = 3 / 2 := by
    rw [gaussSeidelOp_apply, Finset.inf'_singleton]
    simp only [hP, p, next, g, J, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum :
        ∑ j ∈ gaussSeidelSet 4 1,
          (if j = (0 : Fin 4) then (1 : ℝ) else 0) *
            gaussSeidelOp P admissible hU g (1 / 2) J j =
          gaussSeidelOp P admissible hU g (1 / 2) J 0 := by
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hnot
        exfalso
        exact hnot (by simp [mem_gaussSeidelSet_iff])
    rw [hsum, hF0]
    norm_num
  have hF3 : gaussSeidelOp P admissible hU g (1 / 2) J 3 = 7 / 4 := by
    rw [gaussSeidelOp_apply, Finset.inf'_singleton]
    simp only [hP, p, next, g, J, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum :
        ∑ j ∈ gaussSeidelSet 4 3,
          (if j = (1 : Fin 4) then (1 : ℝ) else 0) *
            gaussSeidelOp P admissible hU g (1 / 2) J j =
          gaussSeidelOp P admissible hU g (1 / 2) J 1 := by
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hnot
        exfalso
        exact hnot (by simp [mem_gaussSeidelSet_iff])
    rw [hsum, hF1]
    norm_num
  refine ⟨P, admissible, hU, g, J, ?_, ?_⟩
  · rw [hT3, hB3]
    norm_num
  · rw [hB3, hF3]
    norm_num

end FinFourWitness

end Papers.arxiv_2110_02901

end
end
