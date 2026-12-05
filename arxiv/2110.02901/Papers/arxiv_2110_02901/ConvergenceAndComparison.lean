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

public import Papers.arxiv_2110_02901.MiniBatchOperator

/-!
# Convergence and Batch-Size Comparison of the Randomized Mini-Batch Operator

Formalization of Sections 3.2.1 and 3.2.2 of Gargiani, Martinelli, Ruts Martinez, and Lygeros,
"Parallel and Flexible Dynamic Programming via the Randomized Mini-Batch Operator"
(`arXiv:2110.02901`): monotonicity, repaired shift inequalities with counterexamples to exact
shift invariance, $\alpha$-contractivity in supremum norm, unique fixed-point characterization,
value-iteration and re-randomized permutation convergence, repaired batch-size comparison with
counterexample, and comparison with the Bellman and Gauss-Seidel operators.

## Main declarations

- `Papers.arxiv_2110_02901.miniBatchOp_mono`,
  `Papers.arxiv_2110_02901.iterate_miniBatchOp_mono`,
  `Papers.arxiv_2110_02901.policyMiniBatchOp_mono`,
  `Papers.arxiv_2110_02901.permMiniBatchOp_mono`,
  `Papers.arxiv_2110_02901.reindexedMiniBatchSeq_mono`: monotonicity of the optimal, policy,
  permuted, and re-randomized mini-batch operators and their iterates.
- `Papers.arxiv_2110_02901.miniBatchOp_add_const_le`,
  `Papers.arxiv_2110_02901.iterate_miniBatchOp_add_const_le`,
  `Papers.arxiv_2110_02901.sub_const_le_iterate_miniBatchOp`,
  `Papers.arxiv_2110_02901.add_const_pow_le_miniBatchOp`,
  `Papers.arxiv_2110_02901.miniBatchOp_add_const_of_lt`,
  `Papers.arxiv_2110_02901.iterate_miniBatchOp_of_le_add_const`: one-sided constant-shift
  bounds, exponential lower bounds, and partial-batch shift equalities, with policy-operator
  counterparts and counterexamples `exists_miniBatchOp_add_const_ne` and
  `exists_policyMiniBatchOp_add_const_ne`.
- `Papers.arxiv_2110_02901.norm_miniBatchOp_sub_le`,
  `Papers.arxiv_2110_02901.norm_iterate_miniBatchOp_sub_le`,
  `Papers.arxiv_2110_02901.max_abs_iterate_miniBatchOp_sub_le`,
  `Papers.arxiv_2110_02901.contractingWith_miniBatchOp`,
  `Papers.arxiv_2110_02901.norm_reindexedMiniBatchSeq_sub_le`: $\alpha$-Lipschitz and
  $\alpha$-contraction properties in supremum norm.
- `Papers.arxiv_2110_02901.miniBatchOp_optCost`,
  `Papers.arxiv_2110_02901.eq_optCost_of_miniBatchOp_eq`,
  `Papers.arxiv_2110_02901.existsUnique_fixedPt_miniBatchOp`,
  `Papers.arxiv_2110_02901.policyMiniBatchOp_policyCost`,
  `Papers.arxiv_2110_02901.existsUnique_fixedPt_policyMiniBatchOp`: fixed-point existence and
  uniqueness at $J^*$ and $J_\mu$.
- `Papers.arxiv_2110_02901.tendsto_iterate_miniBatchOp_optCost`,
  `Papers.arxiv_2110_02901.tendsto_iterate_policyMiniBatchOp_policyCost`,
  `Papers.arxiv_2110_02901.tendsto_reindexedMiniBatchSeq_optCost`,
  `Papers.arxiv_2110_02901.tendsto_reindexedPolicyMiniBatchSeq_policyCost`: geometric
  convergence of fixed-order and re-randomized mini-batch iteration to $J^*$ and $J_\mu$.
- `Papers.arxiv_2110_02901.iterate_miniBatchOp_le_of_dvd`,
  `Papers.arxiv_2110_02901.iterate_policyMiniBatchOp_le_of_dvd`,
  `Papers.arxiv_2110_02901.exists_miniBatchOp_comparison_counterexample`,
  `Papers.arxiv_2110_02901.iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp`,
  `Papers.arxiv_2110_02901.iterate_policyBellmanOp_le_miniBatchOp_le_gaussSeidelOp`: repaired
  divisibility-based batch-size monotonicity, non-divisible counterexample, and Bellman vs.
  mini-batch vs. Gauss-Seidel comparison.

## Source correspondence

Corresponds to Section 3.2 of `mini_batch_operator.tex`:
- Lemma 3.1: `miniBatchOp_mono`, `iterate_miniBatchOp_mono`,
  `policyMiniBatchOp_mono`, `iterate_policyMiniBatchOp_mono`, `permMiniBatchOp_mono`,
  `permPolicyMiniBatchOp_mono`, `reindexedMiniBatchSeq_mono`, `reindexedPolicyMiniBatchSeq_mono`.
- Lemma 3.2: `miniBatchOp_add_const_le`,
  `iterate_miniBatchOp_add_const_le`, `sub_const_le_miniBatchOp`,
  `sub_const_le_iterate_miniBatchOp`, `add_const_pow_le_miniBatchOp`,
  `miniBatchOp_add_const_of_lt`, `iterate_miniBatchOp_of_le_add_const`, policy-operator
  counterparts, and counterexamples `exists_miniBatchOp_add_const_ne`,
  `exists_policyMiniBatchOp_add_const_ne`.
- Proposition 3.3: `norm_miniBatchOp_sub_le`,
  `norm_iterate_miniBatchOp_sub_le`, `max_abs_iterate_miniBatchOp_sub_le`,
  `contractingWith_miniBatchOp`, `norm_policyMiniBatchOp_sub_le`,
  `norm_iterate_policyMiniBatchOp_sub_le`, `max_abs_iterate_policyMiniBatchOp_sub_le`,
  `contractingWith_policyMiniBatchOp`, `norm_permMiniBatchOp_sub_le`,
  `contractingWith_permMiniBatchOp`, `norm_reindexedMiniBatchSeq_sub_le`,
  `norm_reindexedPolicyMiniBatchSeq_sub_le`.
- Lemma 3.4: `miniBatchOp_optCost`,
  `eq_optCost_of_miniBatchOp_eq`, `existsUnique_fixedPt_miniBatchOp`,
  `policyMiniBatchOp_policyCost`, `eq_policyCost_of_policyMiniBatchOp_eq`,
  `existsUnique_fixedPt_policyMiniBatchOp`, `permMiniBatchOp_optCost`,
  `permPolicyMiniBatchOp_policyCost`.
- Proposition 3.5: `norm_iterate_miniBatchOp_sub_optCost_le`,
  `tendsto_iterate_miniBatchOp_optCost`, `tendsto_iterate_miniBatchOp_optCost_apply`,
  `norm_iterate_policyMiniBatchOp_sub_policyCost_le`,
  `tendsto_iterate_policyMiniBatchOp_policyCost`,
  `tendsto_iterate_policyMiniBatchOp_policyCost_apply`, `tendsto_reindexedMiniBatchSeq_optCost`,
  `tendsto_reindexedPolicyMiniBatchSeq_policyCost`.
- Theorem 3.6: `bellmanOp_le_optCost_of_le_bellmanOp`,
  `iterate_miniBatchOp_le_of_dvd`, `iterate_miniBatchOp_le_of_dvd_of_le_optCost`,
  `iterate_policyMiniBatchOp_le_of_dvd`, `exists_miniBatchOp_comparison_counterexample`.
- Corollary 3.7:
  `iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp`,
  `iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp_of_le_optCost`,
  `iterate_policyBellmanOp_le_miniBatchOp_le_gaussSeidelOp`.

## Formalization Notes

- **Lemma 3.2**: The paper states exact shift equivariance
  $(B^k(J + r e))(i) = (B^k J)(i) + \alpha^k r$ (and $(B_\mu^k(J + r e))(i) = (B_\mu^k J)(i) +
  \alpha^k r$) for all $r \in \mathbb{R}$ and $1 \le m \le n$. When $1 \le m < n$, interim
  updated states $j \in \mathcal{M}_m(i)$ carry shift $\alpha r$ rather than $r$, contributing
  $\alpha^2 r$ instead of $\alpha r$. Counterexamples on a two-state deterministic MDP with
  $m = 1$, $\alpha = 1/2$, $g = 0$, $J = 0$, $r = 1$ give $(B_1(J + e))(1) = 1/4 \ne 1/2$
  (`exists_miniBatchOp_add_const_ne`, `exists_policyMiniBatchOp_add_const_ne`). For
  $0 \le \alpha \le 1$ and $r \ge 0$, the upper bound $B_m^k(J + r e) \le B_m^k J + \alpha^k r e$,
  symmetric lower bound $B_m^k J - \alpha^k r e \le B_m^k(J - r e)$, and exponential lower bound
  $(B_m J)(i) + \alpha^{i+1} r \le (B_m(J + r e))(i)$ hold and suffice for contractivity.
- **Theorem 3.6**: The paper states $(B_m^k J)(i) \le
  (B_{m'}^k J)(i) \le J^*(i)$ for all $1 \le m' \le m \le n$ when $J \le T J \le J^*$, claiming
  $\mathcal{M}_m(i) \subseteq \mathcal{M}_{m'}(i)$ for all $i$. In fact,
  $\mathcal{M}_m(i) \subseteq \mathcal{M}_{m'}(i)$ holds for all $i$ if and only if $m' \mid m$
  or $m \ge n$. On a four-state deterministic MDP with $n = 4$, $m' = 2$, $m = 3$, $\alpha = 1/2$,
  $g = 0$, $J = -1$, and transitions $0 \mapsto 0, 1 \mapsto 1, 2 \mapsto 3, 3 \mapsto 2$, we
  have $J \le T J \le J^*$ and $(B_2 J)(3) = -1/2 < -1/4 = (B_3 J)(3)$
  (`exists_miniBatchOp_comparison_counterexample`). Requiring $m' \mid m \lor m = n$ restores
  the comparison (`iterate_miniBatchOp_le_of_dvd`, `iterate_policyMiniBatchOp_le_of_dvd`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter

namespace Papers.arxiv_2110_02901

/-! ### Private Helpers -/

private lemma fin_strong_induction {n : ℕ} {P : Fin n → Prop}
    (h : ∀ i : Fin n, (∀ j : Fin n, j < i → P j) → P i) (i : Fin n) : P i := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih => exact h ⟨k, hk⟩ fun ⟨j, hj⟩ hjk ↦ ih j hjk hj

private lemma inf'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    (s.inf' hs fun u ↦ f u + c) = s.inf' hs f + c := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun u hu ↦ by linarith [Finset.inf'_le f hu])
  exact sub_le_iff_le_add.mp (Finset.le_inf' hs _ fun u hu ↦
    sub_le_iff_le_add.mpr (Finset.inf'_le (fun v ↦ f v + c) hu))

private lemma sum_sdiff_pmf_const {n : ℕ} (p : PMF (Fin n)) (M : Finset (Fin n)) (α c : ℝ) :
    α * ∑ j ∈ Finset.univ \ M, (p j).toReal * c + α * ∑ j ∈ M, (p j).toReal * c = α * c := by
  have hsum : ∑ j : Fin n, (p j).toReal * c =
      ∑ j ∈ Finset.univ \ M, (p j).toReal * c + ∑ j ∈ M, (p j).toReal * c :=
    (Finset.sum_sdiff (Finset.subset_univ M)).symm
  rw [← mul_add, ← hsum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma policyBellmanOp_eq_bellmanOp_singleton {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) :
    policyBellmanOp P g α μ =
      bellmanOp P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _) g α := by
  ext J i
  rw [policyBellmanOp_apply, bellmanOp_apply, Finset.inf'_singleton]

private lemma policyMiniBatchOp_eq_fun_singleton {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (m : ℕ) :
    policyMiniBatchOp P g α μ m =
      miniBatchOp P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _) g α m :=
  funext (policyMiniBatchOp_eq_miniBatchOp_singleton P g α μ m)

private lemma policyGaussSeidelOp_eq_bellman_singleton {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) :
    policyGaussSeidelOp P g α μ =
      gaussSeidelOp P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _) g α := by
  ext J
  rw [← policyMiniBatchOp_one, ← miniBatchOp_one, policyMiniBatchOp_eq_miniBatchOp_singleton]

private lemma policyCost_eq_optCost_singleton {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) :
    policyCost P g hα₀ hα₁ μ =
      optCost P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ := by
  refine eq_optCost_of_bellmanOp_eq P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ ?_
  rw [← policyBellmanOp_eq_bellmanOp_singleton, policyBellmanOp_policyCost]

private lemma reindexedPolicyMiniBatchSeq_eq_singleton {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J₀ : Fin n → ℝ) (k : ℕ) :
    reindexedPolicyMiniBatchSeq P g α μ m σ J₀ k =
      reindexedMiniBatchSeq P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
        g α m σ J₀ k := by
  induction k with
  | zero => rw [reindexedPolicyMiniBatchSeq_zero, reindexedMiniBatchSeq_zero]
  | succ k ih =>
    rw [reindexedPolicyMiniBatchSeq_succ, reindexedMiniBatchSeq_succ, ih,
      permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton]

private def detTransitionPMF {n : ℕ} (next : Fin n → Fin n) : Fin n → Unit → PMF (Fin n) :=
  mkTransitionPMF (fun i _ j ↦ if j = next i then 1 else 0)
    (fun _ _ _ ↦ by split_ifs <;> norm_num)
    (fun i _ ↦ by simp)

private lemma toReal_detTransitionPMF_apply {n : ℕ} (next : Fin n → Fin n) (i : Fin n)
    (u : Unit) (j : Fin n) :
    (detTransitionPMF next i u j).toReal = if j = next i then 1 else 0 :=
  toReal_mkTransitionPMF_apply _ _ _ i u j

private lemma sum_detTransitionPMF_mul {n : ℕ} (next : Fin n → Fin n) (s : Finset (Fin n))
    (i : Fin n) (u : Unit) (f : Fin n → ℝ) :
    ∑ j ∈ s, (detTransitionPMF next i u j).toReal * f j =
      if next i ∈ s then f (next i) else 0 := by
  simp_rw [toReal_detTransitionPMF_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']

private lemma miniBatchOp_det_zero_cost {n : ℕ} (next : Fin n → Fin n)
    (hU : ∀ _ : Fin n, ({()} : Finset Unit).Nonempty) (α : ℝ) (m : ℕ)
    (J : Fin n → ℝ) (i : Fin n) :
    miniBatchOp (detTransitionPMF next) (fun _ ↦ {()}) hU 0 α m J i =
      α * (if next i ∈ updatedSet n m i then
        miniBatchOp (detTransitionPMF next) (fun _ ↦ {()}) hU 0 α m J (next i)
      else J (next i)) := by
  rw [miniBatchOp_apply, Finset.inf'_singleton]
  simp only [Pi.zero_apply, zero_add, sum_detTransitionPMF_mul, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  split_ifs <;> ring

private lemma miniBatchOp_det_zero_cost_of_not_mem {n : ℕ} (next : Fin n → Fin n)
    (hU : ∀ _ : Fin n, ({()} : Finset Unit).Nonempty) (α : ℝ) (m : ℕ)
    (J : Fin n → ℝ) {i : Fin n} (hi : next i ∉ updatedSet n m i) :
    miniBatchOp (detTransitionPMF next) (fun _ ↦ {()}) hU 0 α m J i = α * J (next i) := by
  rw [miniBatchOp_det_zero_cost]
  split_ifs
  rfl

private lemma miniBatchOp_det_zero_cost_of_mem {n : ℕ} (next : Fin n → Fin n)
    (hU : ∀ _ : Fin n, ({()} : Finset Unit).Nonempty) (α : ℝ) (m : ℕ)
    (J : Fin n → ℝ) {i : Fin n} (hi : next i ∈ updatedSet n m i) :
    miniBatchOp (detTransitionPMF next) (fun _ ↦ {()}) hU 0 α m J i =
      α * miniBatchOp (detTransitionPMF next) (fun _ ↦ {()}) hU 0 α m J (next i) := by
  rw [miniBatchOp_det_zero_cost]
  split_ifs
  rfl

/-! ### Monotonicity of the Mini-Batch Operators -/

section Monotonicity

/-- Monotonicity of `miniBatchOp` for `0 ≤ α`: if `J ≤ J'`, then
`miniBatchOp P admissible hU g α m J ≤ miniBatchOp P admissible hU g α m J'`. -/
theorem miniBatchOp_mono {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (m : ℕ) :
    Monotone (miniBatchOp P admissible hU g α m) := by
  intro J J' hJ i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [miniBatchOp_apply, miniBatchOp_apply]
    refine Finset.le_inf' (hU i) _ fun u hu ↦ (Finset.inf'_le _ hu).trans ?_
    gcongr with j _ j hj
    · exact hJ j
    · exact ih j (mem_updatedSet_lt hj)

/-- Monotonicity of iterates of `miniBatchOp` for `0 ≤ α`. -/
theorem iterate_miniBatchOp_mono {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (m : ℕ) {J J' : Fin n → ℝ}
    (hJ : J ≤ J') (k : ℕ) :
    (miniBatchOp P admissible hU g α m)^[k] J ≤
      (miniBatchOp P admissible hU g α m)^[k] J' :=
  (miniBatchOp_mono P admissible hU g hα₀ m).iterate k hJ

/-- Monotonicity of `policyMiniBatchOp` for `0 ≤ α`. -/
theorem policyMiniBatchOp_mono {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) :
    Monotone (policyMiniBatchOp P g α μ m) := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact miniBatchOp_mono P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _) g hα₀ m

/-- Monotonicity of iterates of `policyMiniBatchOp` for `0 ≤ α`. -/
theorem iterate_policyMiniBatchOp_mono {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) {J J' : Fin n → ℝ}
    (hJ : J ≤ J') (k : ℕ) :
    (policyMiniBatchOp P g α μ m)^[k] J ≤ (policyMiniBatchOp P g α μ m)^[k] J' :=
  (policyMiniBatchOp_mono P g hα₀ μ m).iterate k hJ

/-- Monotonicity of permuted `permMiniBatchOp` for `0 ≤ α`. -/
theorem permMiniBatchOp_mono {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    Monotone (permMiniBatchOp P admissible hU g α m σ) := by
  intro J J' hJ i
  rw [permMiniBatchOp_apply, permMiniBatchOp_apply]
  exact miniBatchOp_mono _ _ _ _ hα₀ m (fun k ↦ hJ (σ k)) (σ.symm i)

/-- Monotonicity of permuted `permPolicyMiniBatchOp` for `0 ≤ α`. -/
theorem permPolicyMiniBatchOp_mono {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    Monotone (permPolicyMiniBatchOp P g α μ m σ) := by
  intro J J' hJ
  rw [permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton,
    permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton]
  exact permMiniBatchOp_mono P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
    g hα₀ m σ hJ

/-- Monotonicity of re-randomized `reindexedMiniBatchSeq` for `0 ≤ α`. -/
theorem reindexedMiniBatchSeq_mono {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    {J J' : Fin n → ℝ} (hJ : J ≤ J') (k : ℕ) :
    reindexedMiniBatchSeq P admissible hU g α m σ J k ≤
      reindexedMiniBatchSeq P admissible hU g α m σ J' k := by
  induction k with
  | zero =>
    rw [reindexedMiniBatchSeq_zero, reindexedMiniBatchSeq_zero]
    exact hJ
  | succ k ih =>
    rw [reindexedMiniBatchSeq_succ, reindexedMiniBatchSeq_succ]
    exact permMiniBatchOp_mono P admissible hU g hα₀ m (σ k) ih

/-- Monotonicity of re-randomized `reindexedPolicyMiniBatchSeq` for `0 ≤ α`. -/
theorem reindexedPolicyMiniBatchSeq_mono {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (σ : ℕ → Equiv.Perm (Fin n)) {J J' : Fin n → ℝ} (hJ : J ≤ J') (k : ℕ) :
    reindexedPolicyMiniBatchSeq P g α μ m σ J k ≤
      reindexedPolicyMiniBatchSeq P g α μ m σ J' k := by
  induction k with
  | zero =>
    rw [reindexedPolicyMiniBatchSeq_zero, reindexedPolicyMiniBatchSeq_zero]
    exact hJ
  | succ k ih =>
    rw [reindexedPolicyMiniBatchSeq_succ, reindexedPolicyMiniBatchSeq_succ]
    exact permPolicyMiniBatchOp_mono P g hα₀ μ m (σ k) ih

end Monotonicity

/-! ### Repaired Constant-Shift Bounds and Counterexamples -/

section ShiftBounds

/-- One-sided constant-shift upper bound for `miniBatchOp`: for `0 ≤ α ≤ 1` and `0 ≤ r`,
$B_m(J + r\,\mathbf{1}) \le B_m J + \alpha r\,\mathbf{1}$. -/
theorem miniBatchOp_add_const_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    miniBatchOp P admissible hU g α m (J + Function.const (Fin n) r) ≤
      miniBatchOp P admissible hU g α m J + Function.const (Fin n) (α * r) := by
  intro i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [Pi.add_apply, Function.const_apply, miniBatchOp_apply, miniBatchOp_apply,
      ← inf'_add_const]
    refine Finset.le_inf' (hU i) _ fun u hu ↦ (Finset.inf'_le _ hu).trans ?_
    have har : α * r ≤ r := mul_le_of_le_one_left hr hα₁
    calc
      g i u + α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * (J j + r) +
          α * ∑ j ∈ updatedSet n m i,
            (P i u j).toReal * miniBatchOp P admissible hU g α m
              (J + Function.const (Fin n) r) j
        ≤ g i u + α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * (J j + r) +
            α * ∑ j ∈ updatedSet n m i,
              (P i u j).toReal * (miniBatchOp P admissible hU g α m J j + r) := by
          gcongr with j hj
          have hj' := ih j (mem_updatedSet_lt hj)
          rw [Pi.add_apply, Function.const_apply] at hj'
          linarith
      _ = g i u + α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * J j +
            α * ∑ j ∈ updatedSet n m i,
              (P i u j).toReal * miniBatchOp P admissible hU g α m J j + α * r := by
          rw [← sum_sdiff_pmf_const (P i u) (updatedSet n m i) α r]
          simp only [mul_add, Finset.sum_add_distrib]
          ring

/-- Iterated one-sided constant-shift upper bound for `miniBatchOp`:
$B_m^k(J + r\,\mathbf{1}) \le B_m^k J + \alpha^k r\,\mathbf{1}$. -/
theorem iterate_miniBatchOp_add_const_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (miniBatchOp P admissible hU g α m)^[k] (J + Function.const (Fin n) r) ≤
      (miniBatchOp P admissible hU g α m)^[k] J + Function.const (Fin n) (α ^ k * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (miniBatchOp_mono P admissible hU g hα₀ m ih).trans ?_
    refine (miniBatchOp_add_const_le P admissible hU g hα₀ hα₁ m _
      (mul_nonneg (pow_nonneg hα₀ k) hr)).trans_eq ?_
    ext i
    simp only [Pi.add_apply, Function.const_apply, pow_succ']
    ring

/-- Symmetric one-sided downward-shift bound for `miniBatchOp`:
$B_m J - \alpha r\,\mathbf{1} \le B_m(J - r\,\mathbf{1})$. -/
theorem sub_const_le_miniBatchOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    miniBatchOp P admissible hU g α m J - Function.const (Fin n) (α * r) ≤
      miniBatchOp P admissible hU g α m (J - Function.const (Fin n) r) := by
  have h := miniBatchOp_add_const_le P admissible hU g hα₀ hα₁ m
    (J - Function.const (Fin n) r) hr
  rw [sub_add_cancel] at h
  exact sub_le_iff_le_add.mpr h

/-- Iterated downward-shift bound for `miniBatchOp`:
$B_m^k J - \alpha^k r\,\mathbf{1} \le B_m^k(J - r\,\mathbf{1})$. -/
theorem sub_const_le_iterate_miniBatchOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (miniBatchOp P admissible hU g α m)^[k] J - Function.const (Fin n) (α ^ k * r) ≤
      (miniBatchOp P admissible hU g α m)^[k] (J - Function.const (Fin n) r) := by
  have h := iterate_miniBatchOp_add_const_le P admissible hU g hα₀ hα₁ m
    (J - Function.const (Fin n) r) hr k
  rw [sub_add_cancel] at h
  exact sub_le_iff_le_add.mpr h

/-- Exponential coordinatewise lower bound for upward shifts under `miniBatchOp`:
$(B_m J)(i) + \alpha^{i + 1} r \le (B_m(J + r\,\mathbf{1}))(i)$ for `0 ≤ α ≤ 1` and `0 ≤ r`. -/
theorem add_const_pow_le_miniBatchOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (i : Fin n) :
    miniBatchOp P admissible hU g α m J i + α ^ (i.val + 1) * r ≤
      miniBatchOp P admissible hU g α m (J + Function.const (Fin n) r) i := by
  induction i using fin_strong_induction with
  | h i ih =>
    rw [miniBatchOp_apply, miniBatchOp_apply, ← inf'_add_const]
    refine Finset.le_inf' (hU i) _ fun u hu ↦ (Finset.inf'_le _ hu).trans ?_
    calc
      g i u + α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * J j +
          α * ∑ j ∈ updatedSet n m i,
            (P i u j).toReal * miniBatchOp P admissible hU g α m J j +
          α ^ (i.val + 1) * r
        = g i u + α * ∑ j ∈ Finset.univ \ updatedSet n m i,
            (P i u j).toReal * (J j + α ^ i.val * r) +
          α * ∑ j ∈ updatedSet n m i,
            (P i u j).toReal * (miniBatchOp P admissible hU g α m J j + α ^ i.val * r) := by
          have hpow : α ^ (i.val + 1) * r = α * (α ^ i.val * r) := by rw [pow_succ']; ring
          rw [hpow, ← sum_sdiff_pmf_const (P i u) (updatedSet n m i) α (α ^ i.val * r)]
          simp only [mul_add, Finset.sum_add_distrib]
          ring
      _ ≤ g i u + α * ∑ j ∈ Finset.univ \ updatedSet n m i, (P i u j).toReal * (J j + r) +
            α * ∑ j ∈ updatedSet n m i,
              (P i u j).toReal * miniBatchOp P admissible hU g α m
                (J + Function.const (Fin n) r) j := by
          gcongr with j _ j hj
          · exact mul_le_of_le_one_left hr (pow_le_one₀ hα₀ hα₁)
          · have hlt : j < i := mem_updatedSet_lt hj
            have hle : α ^ i.val * r ≤ α ^ (j.val + 1) * r :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα₀ hα₁ hlt) hr
            linarith [ih j hlt]

/-- Exact shift equivariance on the first batch `i.val < m`:
$(B_m(J + r\,\mathbf{1}))(i) = (B_m J)(i) + \alpha r$. -/
theorem miniBatchOp_add_const_of_lt {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m : ℕ) (J : Fin n → ℝ) (r : ℝ)
    {i : Fin n} (hi : i.val < m) :
    miniBatchOp P admissible hU g α m (J + Function.const (Fin n) r) i =
      miniBatchOp P admissible hU g α m J i + α * r := by
  have hempty : updatedSet n m i = ∅ := by
    ext j
    simp [mem_updatedSet_iff, Nat.div_eq_of_lt hi]
  rw [miniBatchOp_apply, miniBatchOp_apply, hempty, Finset.sdiff_empty, ← inf'_add_const]
  congr 1; ext u
  have hsum : ∑ j : Fin n, (P i u j).toReal * (J j + r) =
      (∑ j : Fin n, (P i u j).toReal * J j) + r := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp only [Pi.add_apply, Function.const_apply, Finset.sum_empty, mul_zero, add_zero, hsum]
  ring

/-- Exact iterated shift equivariance when `n ≤ m` (full-batch / Bellman regime):
$B_m^k(J + r\,\mathbf{1}) = B_m^k J + \alpha^k r\,\mathbf{1}$. -/
theorem iterate_miniBatchOp_of_le_add_const {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    (α : ℝ) (m : ℕ) (hnm : n ≤ m) (J : Fin n → ℝ) (r : ℝ) (k : ℕ) :
    (miniBatchOp P admissible hU g α m)^[k] (J + Function.const (Fin n) r) =
      (miniBatchOp P admissible hU g α m)^[k] J + Function.const (Fin n) (α ^ k * r) := by
  rw [iterate_miniBatchOp_of_le P admissible hU g α m hnm,
    iterate_miniBatchOp_of_le P admissible hU g α m hnm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, bellmanOp_add_const]
    ext i
    simp only [Pi.add_apply, Function.const_apply, pow_succ']
    ring

/-- One-sided constant-shift upper bound for `policyMiniBatchOp`. -/
theorem policyMiniBatchOp_add_const_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    policyMiniBatchOp P g α μ m (J + Function.const (Fin n) r) ≤
      policyMiniBatchOp P g α μ m J + Function.const (Fin n) (α * r) := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact miniBatchOp_add_const_le P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
    g hα₀ hα₁ m J hr

/-- Iterated one-sided constant-shift upper bound for `policyMiniBatchOp`. -/
theorem iterate_policyMiniBatchOp_add_const_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (policyMiniBatchOp P g α μ m)^[k] (J + Function.const (Fin n) r) ≤
      (policyMiniBatchOp P g α μ m)^[k] J + Function.const (Fin n) (α ^ k * r) := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact iterate_miniBatchOp_add_const_le P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m J hr k

/-- Symmetric one-sided downward-shift bound for `policyMiniBatchOp`. -/
theorem sub_const_le_policyMiniBatchOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    policyMiniBatchOp P g α μ m J - Function.const (Fin n) (α * r) ≤
      policyMiniBatchOp P g α μ m (J - Function.const (Fin n) r) := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact sub_const_le_miniBatchOp P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
    g hα₀ hα₁ m J hr

/-- Iterated downward-shift bound for `policyMiniBatchOp`. -/
theorem sub_const_le_iterate_policyMiniBatchOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (policyMiniBatchOp P g α μ m)^[k] J - Function.const (Fin n) (α ^ k * r) ≤
      (policyMiniBatchOp P g α μ m)^[k] (J - Function.const (Fin n) r) := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact sub_const_le_iterate_miniBatchOp P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m J hr k

/-- Exponential coordinatewise lower bound for upward shifts under `policyMiniBatchOp`. -/
theorem add_const_pow_le_policyMiniBatchOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (i : Fin n) :
    policyMiniBatchOp P g α μ m J i + α ^ (i.val + 1) * r ≤
      policyMiniBatchOp P g α μ m (J + Function.const (Fin n) r) i := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact add_const_pow_le_miniBatchOp P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m J hr i

/-- Exact iterated shift equivariance for `policyMiniBatchOp` when `n ≤ m`. -/
theorem iterate_policyMiniBatchOp_of_le_add_const {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (m : ℕ) (hnm : n ≤ m)
    (J : Fin n → ℝ) (r : ℝ) (k : ℕ) :
    (policyMiniBatchOp P g α μ m)^[k] (J + Function.const (Fin n) r) =
      (policyMiniBatchOp P g α μ m)^[k] J + Function.const (Fin n) (α ^ k * r) := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact iterate_miniBatchOp_of_le_add_const P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g α m hnm J r k

private lemma shift_counterexample_eval :
    let P := detTransitionPMF (fun _ : Fin 2 ↦ (0 : Fin 2))
    let admissible : Fin 2 → Finset Unit := fun _ ↦ {()}
    let hU : ∀ _ : Fin 2, ({()} : Finset Unit).Nonempty := fun _ ↦ Finset.singleton_nonempty ()
    (miniBatchOp P admissible hU 0 (1 / 2) 1)^[1] (0 + Function.const (Fin 2) 1) 1 ≠
      (miniBatchOp P admissible hU 0 (1 / 2) 1)^[1] 0 1 + (1 / 2 : ℝ) ^ 1 * 1 := by
  intro P admissible hU
  have hB0_one : miniBatchOp P admissible hU 0 (1 / 2) 1 (0 + Function.const (Fin 2) 1) 0 =
      1 / 2 := by
    rw [miniBatchOp_det_zero_cost_of_not_mem _ _ _ _ _ (by simp)]
    simp
  have hB1_one : miniBatchOp P admissible hU 0 (1 / 2) 1 (0 + Function.const (Fin 2) 1) 1 =
      1 / 4 := by
    rw [miniBatchOp_det_zero_cost_of_mem _ _ _ _ _ (by simp), hB0_one]
    norm_num
  have hB0_zero : miniBatchOp P admissible hU 0 (1 / 2) 1 0 0 = 0 := by
    rw [miniBatchOp_det_zero_cost_of_not_mem _ _ _ _ _ (by simp)]
    simp
  have hB1_zero : miniBatchOp P admissible hU 0 (1 / 2) 1 0 1 = 0 := by
    rw [miniBatchOp_det_zero_cost_of_mem _ _ _ _ _ (by simp), hB0_zero]
    simp
  simp only [Function.iterate_one]
  rw [hB1_one, hB1_zero]
  norm_num

/-- Counterexample showing exact shift equivariance fails for `miniBatchOp` when `1 ≤ m < n`:
on a two-state deterministic MDP with `m = 1` and `α = 1 / 2`, shifting `J = 0` by `1` gives
`1 / 4 ≠ 1 / 2` at state `1`. -/
theorem exists_miniBatchOp_add_const_ne :
    ∃ (P : Fin 2 → Unit → PMF (Fin 2)) (admissible : Fin 2 → Finset Unit)
      (hU : ∀ i : Fin 2, (admissible i).Nonempty) (g : Fin 2 → Unit → ℝ)
      (J : Fin 2 → ℝ),
      (miniBatchOp P admissible hU g (1 / 2) 1)^[1] (J + Function.const (Fin 2) 1) 1 ≠
        (miniBatchOp P admissible hU g (1 / 2) 1)^[1] J 1 + (1 / 2 : ℝ) ^ 1 * 1 :=
  ⟨detTransitionPMF (fun _ : Fin 2 ↦ 0), fun _ ↦ {()},
    fun _ ↦ Finset.singleton_nonempty (), 0, 0, shift_counterexample_eval⟩

/-- Counterexample showing exact shift equivariance fails for `policyMiniBatchOp` when
`1 ≤ m < n`: on a two-state deterministic MDP with `m = 1` and `α = 1 / 2`, shifting `J = 0` by
`1` gives `1 / 4 ≠ 1 / 2` at state `1`. -/
theorem exists_policyMiniBatchOp_add_const_ne :
    ∃ (P : Fin 2 → Unit → PMF (Fin 2)) (admissible : Fin 2 → Finset Unit)
      (g : Fin 2 → Unit → ℝ) (μ : AdmissiblePolicy 2 admissible) (J : Fin 2 → ℝ),
      (policyMiniBatchOp P g (1 / 2) μ 1)^[1] (J + Function.const (Fin 2) 1) 1 ≠
        (policyMiniBatchOp P g (1 / 2) μ 1)^[1] J 1 + (1 / 2 : ℝ) ^ 1 * 1 := by
  refine ⟨detTransitionPMF (fun _ : Fin 2 ↦ 0), fun _ ↦ {()}, 0,
    AdmissiblePolicy.mkOfMem (fun _ ↦ ()) (fun _ ↦ Finset.mem_singleton_self ()), 0, ?_⟩
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact shift_counterexample_eval

end ShiftBounds

/-! ### Supremum-Norm $\alpha$-Contractivity -/

section Contractivity

private lemma norm_op_sub_le_of_mono_add_const_le {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {α : ℝ} (hα₀ : 0 ≤ α) (hmono : Monotone T)
    (hshift : ∀ (J : Fin n → ℝ) {r : ℝ}, 0 ≤ r →
      T (J + Function.const (Fin n) r) ≤ T J + Function.const (Fin n) (α * r))
    (J J' : Fin n → ℝ) : ‖T J - T J'‖ ≤ α * ‖J - J'‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hα₀ (norm_nonneg (J - J')))).mpr fun i ↦ ?_
  have h1 : J ≤ J' + Function.const (Fin n) ‖J - J'‖ := fun j ↦ by
    have hn : ‖(J - J') j‖ ≤ ‖J - J'‖ := norm_le_pi_norm (J - J') j
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (J j - J' j)]
  have h2 : J' ≤ J + Function.const (Fin n) ‖J - J'‖ := fun j ↦ by
    have hn : ‖(J - J') j‖ ≤ ‖J - J'‖ := norm_le_pi_norm (J - J') j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (J' j - J j)]
  have hup := (hmono h1 i).trans (hshift J' (norm_nonneg (J - J')) i)
  have hlo := (hmono h2 i).trans (hshift J (norm_nonneg (J - J')) i)
  rw [Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma norm_iterate_sub_le_of_lip {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} {α : ℝ}
    (hα₀ : 0 ≤ α) (hlip : ∀ J J' : Fin n → ℝ, ‖T J - T J'‖ ≤ α * ‖J - J'‖)
    (J J' : Fin n → ℝ) (k : ℕ) :
    ‖T^[k] J - T^[k] J'‖ ≤ α ^ k * ‖J - J'‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      ‖T (T^[k] J) - T (T^[k] J')‖ ≤ α * ‖T^[k] J - T^[k] J'‖ := hlip _ _
      _ ≤ α * (α ^ k * ‖J - J'‖) := mul_le_mul_of_nonneg_left ih hα₀
      _ = α ^ (k + 1) * ‖J - J'‖ := by ring

private lemma contractingWith_of_norm_sub_le {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hnorm : ∀ J J' : Fin n → ℝ, ‖T J - T J'‖ ≤ α * ‖J - J'‖) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.mpr hα₁, LipschitzWith.of_dist_le_mul fun J J' ↦ ?_⟩
  change dist (T J) (T J') ≤ α * dist J J'
  simpa only [dist_eq_norm] using hnorm J J'

private lemma pi_norm_eq_sup'_abs {n : ℕ} [NeZero n] (X : Fin n → ℝ) :
    ‖X‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i|) := by
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i|) :=
      (abs_nonneg (X 0)).trans (Finset.le_sup' (fun i ↦ |X i|) (Finset.mem_univ 0))
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |X j|) (Finset.mem_univ i)
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm X i

/-- Supremum-norm $\alpha$-Lipschitz bound $\|B_m J - B_m J'\|_\infty \le \alpha \|J - J'\|_\infty$
for `0 ≤ α ≤ 1`. -/
theorem norm_miniBatchOp_sub_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (J J' : Fin n → ℝ) :
    ‖miniBatchOp P admissible hU g α m J - miniBatchOp P admissible hU g α m J'‖ ≤
      α * ‖J - J'‖ :=
  norm_op_sub_le_of_mono_add_const_le hα₀
    (miniBatchOp_mono P admissible hU g hα₀ m)
    (miniBatchOp_add_const_le P admissible hU g hα₀ hα₁ m) J J'

/-- Iterated supremum-norm $\alpha$-Lipschitz bound
$\|B_m^k J - B_m^k J'\|_\infty \le \alpha^k \|J - J'\|_\infty$ for `0 ≤ α ≤ 1`. -/
theorem norm_iterate_miniBatchOp_sub_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (J J' : Fin n → ℝ) (k : ℕ) :
    ‖(miniBatchOp P admissible hU g α m)^[k] J -
        (miniBatchOp P admissible hU g α m)^[k] J'‖ ≤
      α ^ k * ‖J - J'‖ :=
  norm_iterate_sub_le_of_lip hα₀ (norm_miniBatchOp_sub_le P admissible hU g hα₀ hα₁ m) J J' k

/-- Coordinatewise maximum-norm $\alpha$-Lipschitz bound for iterates of `miniBatchOp`:
$\max_i |(B_m^k J)(i) - (B_m^k J')(i)| \le \alpha^k \max_i |J(i) - J'(i)|$. -/
theorem max_abs_iterate_miniBatchOp_sub_le {n : ℕ} [NeZero n] {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ) (J J' : Fin n → ℝ) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |(miniBatchOp P admissible hU g α m)^[k] J i -
          (miniBatchOp P admissible hU g α m)^[k] J' i|) ≤
      α ^ k * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |J i - J' i|) := by
  simpa only [← Pi.sub_apply, ← pi_norm_eq_sup'_abs] using
    norm_iterate_miniBatchOp_sub_le P admissible hU g hα₀ hα₁ m J J' k

/-- For `0 ≤ α < 1`, `miniBatchOp P admissible hU g α m` is an $\alpha$-contraction on
`Fin n → ℝ`. -/
theorem contractingWith_miniBatchOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (miniBatchOp P admissible hU g α m) :=
  contractingWith_of_norm_sub_le hα₀ hα₁
    (norm_miniBatchOp_sub_le P admissible hU g hα₀ hα₁.le m)

/-- Supremum-norm $\alpha$-Lipschitz bound
$\|B_{\mu, m} J - B_{\mu, m} J'\|_\infty \le \alpha \|J - J'\|_\infty$ for `0 ≤ α ≤ 1`. -/
theorem norm_policyMiniBatchOp_sub_le {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ) (J J' : Fin n → ℝ) :
    ‖policyMiniBatchOp P g α μ m J - policyMiniBatchOp P g α μ m J'‖ ≤ α * ‖J - J'‖ := by
  rw [policyMiniBatchOp_eq_fun_singleton]
  exact norm_miniBatchOp_sub_le P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
    g hα₀ hα₁ m J J'

/-- Iterated supremum-norm $\alpha$-Lipschitz bound
$\|B_{\mu, m}^k J - B_{\mu, m}^k J'\|_\infty \le \alpha^k \|J - J'\|_\infty$ for
`0 ≤ α ≤ 1`. -/
theorem norm_iterate_policyMiniBatchOp_sub_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J J' : Fin n → ℝ) (k : ℕ) :
    ‖(policyMiniBatchOp P g α μ m)^[k] J - (policyMiniBatchOp P g α μ m)^[k] J'‖ ≤
      α ^ k * ‖J - J'‖ :=
  norm_iterate_sub_le_of_lip hα₀ (norm_policyMiniBatchOp_sub_le P g hα₀ hα₁ μ m) J J' k

/-- Coordinatewise maximum-norm $\alpha$-Lipschitz bound for iterates of `policyMiniBatchOp`:
$\max_i |(B_{\mu, m}^k J)(i) - (B_{\mu, m}^k J')(i)| \le \alpha^k \max_i |J(i) - J'(i)|$. -/
theorem max_abs_iterate_policyMiniBatchOp_sub_le {n : ℕ} [NeZero n] {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J J' : Fin n → ℝ) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |(policyMiniBatchOp P g α μ m)^[k] J i -
          (policyMiniBatchOp P g α μ m)^[k] J' i|) ≤
      α ^ k * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |J i - J' i|) := by
  simpa only [← Pi.sub_apply, ← pi_norm_eq_sup'_abs] using
    norm_iterate_policyMiniBatchOp_sub_le P g hα₀ hα₁ μ m J J' k

/-- For `0 ≤ α < 1`, `policyMiniBatchOp P g α μ m` is an $\alpha$-contraction on
`Fin n → ℝ`. -/
theorem contractingWith_policyMiniBatchOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (policyMiniBatchOp P g α μ m) :=
  contractingWith_of_norm_sub_le hα₀ hα₁ (norm_policyMiniBatchOp_sub_le P g hα₀ hα₁.le μ m)

private lemma permMiniBatchOp_add_const_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) (J : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    permMiniBatchOp P admissible hU g α m σ (J + Function.const (Fin n) r) ≤
      permMiniBatchOp P admissible hU g α m σ J + Function.const (Fin n) (α * r) := by
  intro i
  rw [Pi.add_apply, Function.const_apply, permMiniBatchOp_apply, permMiniBatchOp_apply]
  exact miniBatchOp_add_const_le _ _ _ _ hα₀ hα₁ m (J ∘ σ) hr (σ.symm i)

/-- Supremum-norm $\alpha$-Lipschitz bound
$\|B_m^\sigma J - B_m^\sigma J'\|_\infty \le \alpha \|J - J'\|_\infty$ for `0 ≤ α ≤ 1`. -/
theorem norm_permMiniBatchOp_sub_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) (J J' : Fin n → ℝ) :
    ‖permMiniBatchOp P admissible hU g α m σ J -
        permMiniBatchOp P admissible hU g α m σ J'‖ ≤
      α * ‖J - J'‖ :=
  norm_op_sub_le_of_mono_add_const_le hα₀
    (permMiniBatchOp_mono P admissible hU g hα₀ m σ)
    (permMiniBatchOp_add_const_le P admissible hU g hα₀ hα₁ m σ) J J'

/-- For `0 ≤ α < 1`, `permMiniBatchOp P admissible hU g α m σ` is an $\alpha$-contraction on
`Fin n → ℝ`. -/
theorem contractingWith_permMiniBatchOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (permMiniBatchOp P admissible hU g α m σ) :=
  contractingWith_of_norm_sub_le hα₀ hα₁
    (norm_permMiniBatchOp_sub_le P admissible hU g hα₀ hα₁.le m σ)

/-- Supremum-norm contraction bound along arbitrary re-randomized permutation schedules
$\sigma : \mathbb{N} \to S_n$ for `reindexedMiniBatchSeq`. -/
theorem norm_reindexedMiniBatchSeq_sub_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : ℕ)
    (σ : ℕ → Equiv.Perm (Fin n)) (J J' : Fin n → ℝ) (k : ℕ) :
    ‖reindexedMiniBatchSeq P admissible hU g α m σ J k -
        reindexedMiniBatchSeq P admissible hU g α m σ J' k‖ ≤
      α ^ k * ‖J - J'‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [reindexedMiniBatchSeq_succ, reindexedMiniBatchSeq_succ]
    calc
      ‖permMiniBatchOp P admissible hU g α m (σ k)
            (reindexedMiniBatchSeq P admissible hU g α m σ J k) -
          permMiniBatchOp P admissible hU g α m (σ k)
            (reindexedMiniBatchSeq P admissible hU g α m σ J' k)‖
        ≤ α * ‖reindexedMiniBatchSeq P admissible hU g α m σ J k -
            reindexedMiniBatchSeq P admissible hU g α m σ J' k‖ :=
          norm_permMiniBatchOp_sub_le P admissible hU g hα₀ hα₁ m (σ k) _ _
      _ ≤ α * (α ^ k * ‖J - J'‖) := mul_le_mul_of_nonneg_left ih hα₀
      _ = α ^ (k + 1) * ‖J - J'‖ := by ring

/-- Supremum-norm contraction bound along arbitrary re-randomized permutation schedules
$\sigma : \mathbb{N} \to S_n$ for `reindexedPolicyMiniBatchSeq`. -/
theorem norm_reindexedPolicyMiniBatchSeq_sub_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (σ : ℕ → Equiv.Perm (Fin n)) (J J' : Fin n → ℝ) (k : ℕ) :
    ‖reindexedPolicyMiniBatchSeq P g α μ m σ J k -
        reindexedPolicyMiniBatchSeq P g α μ m σ J' k‖ ≤
      α ^ k * ‖J - J'‖ := by
  simp_rw [reindexedPolicyMiniBatchSeq_eq_singleton]
  exact norm_reindexedMiniBatchSeq_sub_le P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m σ J J' k

end Contractivity

/-! ### Existence and Uniqueness of Fixed Points -/

section FixedPoints

/-- Fixed-point equation $B_m J^* = J^*$ for `miniBatchOp`. -/
@[simp, grind =]
theorem miniBatchOp_optCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) :
    miniBatchOp P admissible hU g α m (optCost P admissible hU g hα₀ hα₁) =
      optCost P admissible hU g hα₀ hα₁ := by
  symm
  refine eq_miniBatchOp_of_forall P admissible hU g α m _ _ fun i ↦ ?_
  have hsum : ∀ u : U,
      g i u +
        α * ∑ j ∈ Finset.univ \ updatedSet n m i,
          (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j +
        α * ∑ j ∈ updatedSet n m i,
          (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j =
      g i u + α * ∑ j : Fin n, (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j := by
    intro u
    rw [add_assoc, ← mul_add, Finset.sum_sdiff (Finset.subset_univ (updatedSet n m i))]
  simp_rw [hsum]
  rw [← bellmanOp_apply]
  exact (bellmanOp_optCost_apply P admissible hU g hα₀ hα₁ i).symm

/-- Uniqueness of fixed point for `miniBatchOp`: any fixed point of `miniBatchOp` equals
`optCost P admissible hU g hα₀ hα₁`. -/
theorem eq_optCost_of_miniBatchOp_eq {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ)
    {J : Fin n → ℝ} (hJ : miniBatchOp P admissible hU g α m J = J) :
    J = optCost P admissible hU g hα₀ hα₁ := by
  have h1 := (contractingWith_miniBatchOp P admissible hU g hα₀ hα₁ m).fixedPoint_unique hJ
  have h2 := (contractingWith_miniBatchOp P admissible hU g hα₀ hα₁ m).fixedPoint_unique
    (miniBatchOp_optCost P admissible hU g hα₀ hα₁ m)
  exact h1.trans h2.symm

/-- Existence and uniqueness of the fixed point of `miniBatchOp`: `optCost` is the unique
fixed point of `miniBatchOp P admissible hU g α m`. -/
theorem existsUnique_fixedPt_miniBatchOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) :
    ∃! J : Fin n → ℝ, miniBatchOp P admissible hU g α m J = J :=
  ⟨optCost P admissible hU g hα₀ hα₁, miniBatchOp_optCost P admissible hU g hα₀ hα₁ m,
    fun _ hJ ↦ eq_optCost_of_miniBatchOp_eq P admissible hU g hα₀ hα₁ m hJ⟩

/-- Fixed-point equation $B_{\mu, m} J_\mu = J_\mu$ for `policyMiniBatchOp`. -/
@[simp, grind =]
theorem policyMiniBatchOp_policyCost {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ) :
    policyMiniBatchOp P g α μ m (policyCost P g hα₀ hα₁ μ) =
      policyCost P g hα₀ hα₁ μ := by
  rw [policyMiniBatchOp_eq_fun_singleton, policyCost_eq_optCost_singleton]
  exact miniBatchOp_optCost P (fun i ↦ {μ.act i}) (fun _ ↦ Finset.singleton_nonempty _)
    g hα₀ hα₁ m

/-- Uniqueness of fixed point for `policyMiniBatchOp`: any fixed point of `policyMiniBatchOp`
equals `policyCost P g hα₀ hα₁ μ`. -/
theorem eq_policyCost_of_policyMiniBatchOp_eq {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    {J : Fin n → ℝ} (hJ : policyMiniBatchOp P g α μ m J = J) :
    J = policyCost P g hα₀ hα₁ μ := by
  rw [policyMiniBatchOp_eq_fun_singleton] at hJ
  rw [policyCost_eq_optCost_singleton]
  exact eq_optCost_of_miniBatchOp_eq P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m hJ

/-- Existence and uniqueness of the fixed point of `policyMiniBatchOp`: `policyCost` is the
unique fixed point of `policyMiniBatchOp P g α μ m`. -/
theorem existsUnique_fixedPt_policyMiniBatchOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ) :
    ∃! J : Fin n → ℝ, policyMiniBatchOp P g α μ m J = J :=
  ⟨policyCost P g hα₀ hα₁ μ, policyMiniBatchOp_policyCost P g hα₀ hα₁ μ m,
    fun _ hJ ↦ eq_policyCost_of_policyMiniBatchOp_eq P g hα₀ hα₁ μ m hJ⟩

/-- Fixed-point equation $B_m^\sigma J^* = J^*$ for `permMiniBatchOp`. -/
@[simp, grind =]
theorem permMiniBatchOp_optCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    permMiniBatchOp P admissible hU g α m σ (optCost P admissible hU g hα₀ hα₁) =
      optCost P admissible hU g hα₀ hα₁ := by
  symm
  refine eq_permMiniBatchOp_of_forall P admissible hU g α m σ _ _ fun i ↦ ?_
  have hsum : ∀ u : U,
      g i u +
        α * ∑ j ∈ Finset.univ \ permUpdatedSet n m σ i,
          (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j +
        α * ∑ j ∈ permUpdatedSet n m σ i,
          (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j =
      g i u + α * ∑ j : Fin n, (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j := by
    intro u
    rw [add_assoc, ← mul_add, Finset.sum_sdiff (Finset.subset_univ (permUpdatedSet n m σ i))]
  simp_rw [hsum]
  rw [← bellmanOp_apply]
  exact (bellmanOp_optCost_apply P admissible hU g hα₀ hα₁ i).symm

/-- Fixed-point equation $B_{\mu, m}^\sigma J_\mu = J_\mu$ for `permPolicyMiniBatchOp`. -/
@[simp, grind =]
theorem permPolicyMiniBatchOp_policyCost {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    permPolicyMiniBatchOp P g α μ m σ (policyCost P g hα₀ hα₁ μ) =
      policyCost P g hα₀ hα₁ μ := by
  rw [permPolicyMiniBatchOp_eq_permMiniBatchOp_singleton, policyCost_eq_optCost_singleton]
  exact permMiniBatchOp_optCost P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m σ

end FixedPoints

/-! ### Convergence of Mini-Batch Dynamic Programming -/

section Convergence

private lemma tendsto_of_norm_sub_le_pow {n : ℕ} {u : ℕ → Fin n → ℝ} {L : Fin n → ℝ}
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (C : ℝ) (hC : ∀ k : ℕ, ‖u k - L‖ ≤ α ^ k * C) :
    Tendsto u atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg (u k - L)) hC ?_
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const C

/-- Geometric convergence rate bound $\|B_m^k J - J^*\|_\infty \le \alpha^k \|J - J^*\|_\infty$
for `0 ≤ α < 1`. -/
theorem norm_iterate_miniBatchOp_sub_optCost_le {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) (J : Fin n → ℝ) (k : ℕ) :
    ‖(miniBatchOp P admissible hU g α m)^[k] J - optCost P admissible hU g hα₀ hα₁‖ ≤
      α ^ k * ‖J - optCost P admissible hU g hα₀ hα₁‖ := by
  have hfix : (miniBatchOp P admissible hU g α m)^[k] (optCost P admissible hU g hα₀ hα₁) =
      optCost P admissible hU g hα₀ hα₁ :=
    Function.IsFixedPt.iterate (miniBatchOp_optCost P admissible hU g hα₀ hα₁ m) k
  conv_lhs => rw [← hfix]
  exact norm_iterate_miniBatchOp_sub_le P admissible hU g hα₀ hα₁.le m J _ k

/-- Convergence of mini-batch value iteration $\lim_{k \to \infty} B_m^k J = J^*$ for
`0 ≤ α < 1`. -/
theorem tendsto_iterate_miniBatchOp_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (miniBatchOp P admissible hU g α m)^[k] J) atTop
      (𝓝 (optCost P admissible hU g hα₀ hα₁)) :=
  tendsto_of_norm_sub_le_pow hα₀ hα₁ _
    (norm_iterate_miniBatchOp_sub_optCost_le P admissible hU g hα₀ hα₁ m J)

/-- Pointwise convergence of mini-batch value iteration
$\lim_{k \to \infty} (B_m^k J)(i) = J^*(i)$ for `0 ≤ α < 1`. -/
theorem tendsto_iterate_miniBatchOp_optCost_apply {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) (J : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun k : ℕ ↦ (miniBatchOp P admissible hU g α m)^[k] J i) atTop
      (𝓝 (optCost P admissible hU g hα₀ hα₁ i)) :=
  (continuous_apply i).tendsto _ |>.comp
    (tendsto_iterate_miniBatchOp_optCost P admissible hU g hα₀ hα₁ m J)

/-- Geometric convergence rate bound
$\|B_{\mu, m}^k J - J_\mu\|_\infty \le \alpha^k \|J - J_\mu\|_\infty$ for `0 ≤ α < 1`. -/
theorem norm_iterate_policyMiniBatchOp_sub_policyCost_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) (k : ℕ) :
    ‖(policyMiniBatchOp P g α μ m)^[k] J - policyCost P g hα₀ hα₁ μ‖ ≤
      α ^ k * ‖J - policyCost P g hα₀ hα₁ μ‖ := by
  rw [policyMiniBatchOp_eq_fun_singleton, policyCost_eq_optCost_singleton]
  exact norm_iterate_miniBatchOp_sub_optCost_le P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m J k

/-- Convergence of policy mini-batch iteration $\lim_{k \to \infty} B_{\mu, m}^k J = J_\mu$
for `0 ≤ α < 1`. -/
theorem tendsto_iterate_policyMiniBatchOp_policyCost {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (policyMiniBatchOp P g α μ m)^[k] J) atTop
      (𝓝 (policyCost P g hα₀ hα₁ μ)) :=
  tendsto_of_norm_sub_le_pow hα₀ hα₁ _
    (norm_iterate_policyMiniBatchOp_sub_policyCost_le P g hα₀ hα₁ μ m J)

/-- Pointwise convergence of policy mini-batch iteration
$\lim_{k \to \infty} (B_{\mu, m}^k J)(i) = J_\mu(i)$ for `0 ≤ α < 1`. -/
theorem tendsto_iterate_policyMiniBatchOp_policyCost_apply {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (J : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun k : ℕ ↦ (policyMiniBatchOp P g α μ m)^[k] J i) atTop
      (𝓝 (policyCost P g hα₀ hα₁ μ i)) :=
  (continuous_apply i).tendsto _ |>.comp
    (tendsto_iterate_policyMiniBatchOp_policyCost P g hα₀ hα₁ μ m J)

private lemma reindexedMiniBatchSeq_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (k : ℕ) :
    reindexedMiniBatchSeq P admissible hU g α m σ
        (optCost P admissible hU g hα₀ hα₁) k =
      optCost P admissible hU g hα₀ hα₁ := by
  induction k with
  | zero => rw [reindexedMiniBatchSeq_zero]
  | succ k ih =>
    rw [reindexedMiniBatchSeq_succ, ih, permMiniBatchOp_optCost]

/-- Convergence of re-randomized mini-batch value iteration along any permutation schedule
$\sigma : \mathbb{N} \to S_n$ to $J^*$. -/
theorem tendsto_reindexedMiniBatchSeq_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ reindexedMiniBatchSeq P admissible hU g α m σ J k) atTop
      (𝓝 (optCost P admissible hU g hα₀ hα₁)) := by
  refine tendsto_of_norm_sub_le_pow hα₀ hα₁
    ‖J - optCost P admissible hU g hα₀ hα₁‖ fun k ↦ ?_
  conv_lhs => rw [← reindexedMiniBatchSeq_optCost P admissible hU g hα₀ hα₁ m σ k]
  exact norm_reindexedMiniBatchSeq_sub_le P admissible hU g hα₀ hα₁.le m σ J _ k

/-- Convergence of re-randomized policy mini-batch iteration along any permutation schedule
$\sigma : \mathbb{N} \to S_n$ to $J_\mu$. -/
theorem tendsto_reindexedPolicyMiniBatchSeq_policyCost {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (m : ℕ)
    (σ : ℕ → Equiv.Perm (Fin n)) (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ reindexedPolicyMiniBatchSeq P g α μ m σ J k) atTop
      (𝓝 (policyCost P g hα₀ hα₁ μ)) := by
  simp_rw [reindexedPolicyMiniBatchSeq_eq_singleton, policyCost_eq_optCost_singleton]
  exact tendsto_reindexedMiniBatchSeq_optCost P (fun i ↦ {μ.act i})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m σ J

end Convergence

/-! ### Batch-Size Comparison and Comparison with Bellman and Gauss-Seidel -/

section Comparison

private lemma le_optCost_of_le_bellmanOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {J : Fin n → ℝ}
    (hJ : ∀ i : Fin n, J i ≤ bellmanOp P admissible hU g α J i) :
    J ≤ optCost P admissible hU g hα₀ hα₁ := by
  have hiter : ∀ k : ℕ, J ≤ (bellmanOp P admissible hU g α)^[k] J := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fun i ↦ (hJ i).trans (bellmanOp_mono P admissible hU g hα₀ ih i)
  intro i
  exact ge_of_tendsto'
    (tendsto_iterate_bellmanOp_optCost_apply P admissible hU g hα₀ hα₁ J i)
    fun k ↦ hiter k i

/-- If `J ≤ bellmanOp P admissible hU g α J` coordinatewise and `0 ≤ α < 1`, then
`bellmanOp P admissible hU g α J ≤ optCost P admissible hU g hα₀ hα₁` coordinatewise. -/
theorem bellmanOp_le_optCost_of_le_bellmanOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {J : Fin n → ℝ}
    (hJ : ∀ i : Fin n, J i ≤ bellmanOp P admissible hU g α J i) :
    ∀ i : Fin n,
      bellmanOp P admissible hU g α J i ≤ optCost P admissible hU g hα₀ hα₁ i :=
  fun i ↦ (bellmanOp_mono P admissible hU g hα₀
    (le_optCost_of_le_bellmanOp P admissible hU g hα₀ hα₁ hJ) i).trans_eq
      (bellmanOp_optCost_apply P admissible hU g hα₀ hα₁ i)

private lemma bellmanOp_le_miniBatchOp_of_le_bellmanOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (m : ℕ) {J : Fin n → ℝ}
    (hJ : J ≤ bellmanOp P admissible hU g α J) :
    bellmanOp P admissible hU g α J ≤ miniBatchOp P admissible hU g α m J := by
  intro i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [bellmanOp_apply, miniBatchOp_apply]
    refine Finset.le_inf' (hU i) _ fun u hu ↦ (Finset.inf'_le _ hu).trans ?_
    rw [← Finset.sum_sdiff (Finset.subset_univ (updatedSet n m i)), mul_add, ← add_assoc]
    gcongr with j hj
    exact (hJ j).trans (ih j (mem_updatedSet_lt hj))

private lemma miniBatchOp_le_bellmanOp_of_le_bellmanOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (m : ℕ) {J : Fin n → ℝ}
    (hJ : J ≤ bellmanOp P admissible hU g α J) :
    miniBatchOp P admissible hU g α m J ≤
      bellmanOp P admissible hU g α (miniBatchOp P admissible hU g α m J) := by
  have hJ_le_B : J ≤ miniBatchOp P admissible hU g α m J :=
    fun j ↦ (hJ j).trans (bellmanOp_le_miniBatchOp_of_le_bellmanOp P admissible hU g hα₀ m hJ j)
  intro i
  rw [bellmanOp_apply]
  obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_inf' (hU i) fun u ↦
    g i u + α * ∑ j : Fin n, (P i u j).toReal * miniBatchOp P admissible hU g α m J j
  rw [hu_eq, miniBatchOp_apply]
  refine (Finset.inf'_le _ hu).trans ?_
  rw [← Finset.sum_sdiff (Finset.subset_univ (updatedSet n m i)), mul_add, ← add_assoc]
  gcongr with j _
  exact hJ_le_B j

private lemma sum_sdiff_add_updated {n : ℕ} (p : PMF (Fin n)) (M : Finset (Fin n))
    (α : ℝ) (J K : Fin n → ℝ) :
    α * ∑ j ∈ Finset.univ \ M, (p j).toReal * J j +
        α * ∑ j ∈ M, (p j).toReal * K j =
      α * ∑ j : Fin n, (p j).toReal * J j +
        α * ∑ j ∈ M, (p j).toReal * (K j - J j) := by
  have hsplit : ∑ j ∈ M, (p j).toReal * K j =
      ∑ j ∈ M, (p j).toReal * J j + ∑ j ∈ M, (p j).toReal * (K j - J j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, mul_add, ← add_assoc, ← mul_add, Finset.sum_sdiff (Finset.subset_univ M)]

private lemma miniBatchOp_le_of_subset {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) {m m' : ℕ}
    (hsub : ∀ i : Fin n, updatedSet n m i ⊆ updatedSet n m' i)
    {J : Fin n → ℝ} (hJ : J ≤ bellmanOp P admissible hU g α J) :
    miniBatchOp P admissible hU g α m J ≤ miniBatchOp P admissible hU g α m' J := by
  have hJ_le_Bm' : J ≤ miniBatchOp P admissible hU g α m' J :=
    fun j ↦ (hJ j).trans (bellmanOp_le_miniBatchOp_of_le_bellmanOp P admissible hU g hα₀ m' hJ j)
  intro i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [miniBatchOp_apply, miniBatchOp_apply]
    refine Finset.le_inf' (hU i) _ fun u hu ↦ (Finset.inf'_le _ hu).trans ?_
    rw [add_assoc, sum_sdiff_add_updated, add_assoc, sum_sdiff_add_updated]
    calc
      g i u + (α * ∑ j : Fin n, (P i u j).toReal * J j +
          α * ∑ j ∈ updatedSet n m i,
            (P i u j).toReal * (miniBatchOp P admissible hU g α m J j - J j))
        ≤ g i u + (α * ∑ j : Fin n, (P i u j).toReal * J j +
            α * ∑ j ∈ updatedSet n m i,
              (P i u j).toReal * (miniBatchOp P admissible hU g α m' J j - J j)) := by
          gcongr with j hj
          exact ih j (mem_updatedSet_lt hj)
      _ ≤ g i u + (α * ∑ j : Fin n, (P i u j).toReal * J j +
            α * ∑ j ∈ updatedSet n m' i,
              (P i u j).toReal * (miniBatchOp P admissible hU g α m' J j - J j)) := by
          gcongr
          · intro j _ _
            exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hJ_le_Bm' j))
          · exact fun j hj ↦ hsub i hj

private lemma iterate_miniBatchOp_le_of_subset {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) {hα₁ : α < 1} {m m' : ℕ}
    (hsub : ∀ i : Fin n, updatedSet n m i ⊆ updatedSet n m' i)
    {J : Fin n → ℝ} (hJ₁ : J ≤ bellmanOp P admissible hU g α J)
    (hJ_opt : J ≤ optCost P admissible hU g hα₀ hα₁) (k : ℕ) (i : Fin n) :
    (miniBatchOp P admissible hU g α m)^[k] J i ≤
        (miniBatchOp P admissible hU g α m')^[k] J i ∧
      (miniBatchOp P admissible hU g α m')^[k] J i ≤
        optCost P admissible hU g hα₀ hα₁ i := by
  have hk_bell : ∀ t : ℕ,
      (miniBatchOp P admissible hU g α m')^[t] J ≤
        bellmanOp P admissible hU g α ((miniBatchOp P admissible hU g α m')^[t] J) := by
    intro t
    induction t with
    | zero => exact hJ₁
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact miniBatchOp_le_bellmanOp_of_le_bellmanOp P admissible hU g hα₀ m' ih
  have hk_le : ∀ t : ℕ,
      (miniBatchOp P admissible hU g α m)^[t] J ≤
        (miniBatchOp P admissible hU g α m')^[t] J := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (miniBatchOp_mono P admissible hU g hα₀ m ih).trans
        (miniBatchOp_le_of_subset P admissible hU g hα₀ hsub (hk_bell t))
  have hfix : (miniBatchOp P admissible hU g α m')^[k] (optCost P admissible hU g hα₀ hα₁) =
      optCost P admissible hU g hα₀ hα₁ :=
    Function.IsFixedPt.iterate (miniBatchOp_optCost P admissible hU g hα₀ hα₁ m') k
  exact ⟨hk_le k i,
    (iterate_miniBatchOp_mono P admissible hU g hα₀ m' hJ_opt k i).trans_eq (congr_fun hfix i)⟩

private lemma updatedSet_subset_of_batch_le {n m m' : ℕ} (hm' : 1 ≤ m')
    (hm'm : m' ≤ m) (hmn : m ≤ n) (hdvd : m' ∣ m ∨ m = n) :
    ∀ i : Fin n, updatedSet n m i ⊆ updatedSet n m' i :=
  (updatedSet_subset_updatedSet_iff n m m' hm' (hm'.trans hm'm)).mpr
    (Or.imp_right (fun (h : m = n) ↦ h ▸ hmn) hdvd)

/-- Repaired batch-size comparison for `miniBatchOp`: for `0 ≤ α < 1`, `1 ≤ m' ≤ m ≤ n` with
`m' ∣ m ∨ m = n`, and `J ≤ T J` coordinatewise,
$(B_m^k J)(i) \le (B_{m'}^k J)(i) \le J^*(i)$ for all $k \in \mathbb{N}$ and $i \in \mathcal{S}$. -/
theorem iterate_miniBatchOp_le_of_dvd {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m' m : ℕ)
    (hm' : 1 ≤ m') (hm'm : m' ≤ m) (hmn : m ≤ n) (hdvd : m' ∣ m ∨ m = n)
    (J : Fin n → ℝ) (hJ : ∀ i : Fin n, J i ≤ bellmanOp P admissible hU g α J i)
    (k : ℕ) (i : Fin n) :
    (miniBatchOp P admissible hU g α m)^[k] J i ≤
        (miniBatchOp P admissible hU g α m')^[k] J i ∧
      (miniBatchOp P admissible hU g α m')^[k] J i ≤
        optCost P admissible hU g hα₀ hα₁ i :=
  iterate_miniBatchOp_le_of_subset P admissible hU g hα₀
    (updatedSet_subset_of_batch_le hm' hm'm hmn hdvd) hJ
    (le_optCost_of_le_bellmanOp P admissible hU g hα₀ hα₁ hJ) k i

/-- Repaired batch-size comparison for `miniBatchOp` taking both `J ≤ T J` and `T J ≤ J*`
explicitly. -/
theorem iterate_miniBatchOp_le_of_dvd_of_le_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m' m : ℕ)
    (hm' : 1 ≤ m') (hm'm : m' ≤ m) (hmn : m ≤ n) (hdvd : m' ∣ m ∨ m = n)
    (J : Fin n → ℝ)
    (hJ₁ : ∀ i : Fin n, J i ≤ bellmanOp P admissible hU g α J i)
    (hJ₂ : ∀ i : Fin n,
      bellmanOp P admissible hU g α J i ≤ optCost P admissible hU g hα₀ hα₁ i)
    (k : ℕ) (i : Fin n) :
    (miniBatchOp P admissible hU g α m)^[k] J i ≤
        (miniBatchOp P admissible hU g α m')^[k] J i ∧
      (miniBatchOp P admissible hU g α m')^[k] J i ≤
        optCost P admissible hU g hα₀ hα₁ i :=
  iterate_miniBatchOp_le_of_subset P admissible hU g hα₀
    (updatedSet_subset_of_batch_le hm' hm'm hmn hdvd) hJ₁
    (fun j ↦ (hJ₁ j).trans (hJ₂ j)) k i

/-- Repaired batch-size comparison for `policyMiniBatchOp`: for `0 ≤ α < 1`, `1 ≤ m' ≤ m ≤ n`
with `m' ∣ m ∨ m = n`, and `J ≤ T_μ J` coordinatewise,
$(B_{\mu, m}^k J)(i) \le (B_{\mu, m'}^k J)(i) \le J_\mu(i)$. -/
theorem iterate_policyMiniBatchOp_le_of_dvd {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible)
    (m' m : ℕ) (hm' : 1 ≤ m') (hm'm : m' ≤ m) (hmn : m ≤ n) (hdvd : m' ∣ m ∨ m = n)
    (J : Fin n → ℝ) (hJ : ∀ i : Fin n, J i ≤ policyBellmanOp P g α μ J i)
    (k : ℕ) (i : Fin n) :
    (policyMiniBatchOp P g α μ m)^[k] J i ≤ (policyMiniBatchOp P g α μ m')^[k] J i ∧
      (policyMiniBatchOp P g α μ m')^[k] J i ≤ policyCost P g hα₀ hα₁ μ i := by
  rw [policyMiniBatchOp_eq_fun_singleton, policyMiniBatchOp_eq_fun_singleton,
    policyCost_eq_optCost_singleton]
  rw [policyBellmanOp_eq_bellmanOp_singleton] at hJ
  exact iterate_miniBatchOp_le_of_dvd P (fun j ↦ {μ.act j})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m' m hm' hm'm hmn hdvd J hJ k i

/-- Counterexample showing batch-size monotonicity fails without `m' ∣ m ∨ m = n`: on a
four-state deterministic MDP (`n = 4`, `m' = 2`, `m = 3`, `α = 1 / 2`, `g = 0`, `J = -1`,
transitions `0 ↦ 0, 1 ↦ 1, 2 ↦ 3, 3 ↦ 2`), we have `J ≤ T J ≤ J*` everywhere, yet
`(B_2 J)(3) = -1 / 2 < -1 / 4 = (B_3 J)(3)`. -/
theorem exists_miniBatchOp_comparison_counterexample :
    ∃ (P : Fin 4 → Unit → PMF (Fin 4)) (admissible : Fin 4 → Finset Unit)
      (hU : ∀ i : Fin 4, (admissible i).Nonempty) (g : Fin 4 → Unit → ℝ)
      (hα₀ : (0 : ℝ) ≤ 1 / 2) (hα₁ : (1 / 2 : ℝ) < 1) (J : Fin 4 → ℝ),
      (1 ≤ 2 ∧ 2 ≤ 3 ∧ 3 ≤ 4) ∧
      (∀ i : Fin 4,
        J i ≤ bellmanOp P admissible hU g (1 / 2) J i ∧
        bellmanOp P admissible hU g (1 / 2) J i ≤
          optCost P admissible hU g hα₀ hα₁ i) ∧
      (miniBatchOp P admissible hU g (1 / 2) 2)^[1] J 3 <
        (miniBatchOp P admissible hU g (1 / 2) 3)^[1] J 3 := by
  let next : Fin 4 → Fin 4
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  let P := detTransitionPMF next
  let admissible : Fin 4 → Finset Unit := fun _ ↦ {()}
  have hU : ∀ i : Fin 4, (admissible i).Nonempty := fun _ ↦ Finset.singleton_nonempty ()
  have hα₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let J : Fin 4 → ℝ := fun _ ↦ -1
  have hbell_zero : bellmanOp P admissible hU 0 (1 / 2) 0 = 0 := by
    ext i
    rw [bellmanOp_apply, Finset.inf'_singleton]
    simp
  have hopt : optCost P admissible hU 0 hα₀ hα₁ = 0 :=
    (eq_optCost_of_bellmanOp_eq P admissible hU 0 hα₀ hα₁ hbell_zero).symm
  have hbell_J : ∀ i : Fin 4, bellmanOp P admissible hU 0 (1 / 2) J i = -1 / 2 := by
    intro i
    rw [bellmanOp_apply, Finset.inf'_singleton]
    simp [J]
    norm_num
  have hB2_3 : miniBatchOp P admissible hU 0 (1 / 2) 2 J 3 = -1 / 2 := by
    rw [miniBatchOp_det_zero_cost_of_not_mem _ _ _ _ _ (by simp [next])]
    norm_num [J]
  have hB3_2 : miniBatchOp P admissible hU 0 (1 / 2) 3 J 2 = -1 / 2 := by
    rw [miniBatchOp_det_zero_cost_of_not_mem _ _ _ _ _ (by simp [next])]
    norm_num [J]
  have hB3_3 : miniBatchOp P admissible hU 0 (1 / 2) 3 J 3 = -1 / 4 := by
    rw [miniBatchOp_det_zero_cost_of_mem _ _ _ _ _ (by simp [next])]
    change (1 / 2 : ℝ) * miniBatchOp P admissible hU 0 (1 / 2) 3 J 2 = -1 / 4
    rw [hB3_2]
    norm_num
  refine ⟨P, admissible, hU, 0, hα₀, hα₁, J, ⟨by omega, by omega, by omega⟩, fun i ↦ ?_, ?_⟩
  · rw [hbell_J i, hopt, Pi.zero_apply]
    exact ⟨by norm_num [J], by norm_num⟩
  · simp only [Function.iterate_one]
    rw [hB2_3, hB3_3]
    norm_num

/-- Comparison of Bellman, mini-batch, and Gauss-Seidel value iteration: for `0 ≤ α < 1`,
`1 ≤ m ≤ n`, and `J ≤ T J` coordinatewise,
$(T^k J)(i) \le (B_m^k J)(i) \le (F^k J)(i) \le J^*(i)$ for all $k \in \mathbb{N}$ and
$i \in \mathcal{S}$. -/
theorem iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) (hm₁ : 1 ≤ m) (hmn : m ≤ n)
    (J : Fin n → ℝ) (hJ : ∀ i : Fin n, J i ≤ bellmanOp P admissible hU g α J i)
    (k : ℕ) (i : Fin n) :
    (bellmanOp P admissible hU g α)^[k] J i ≤
        (miniBatchOp P admissible hU g α m)^[k] J i ∧
      (miniBatchOp P admissible hU g α m)^[k] J i ≤
        (gaussSeidelOp P admissible hU g α)^[k] J i ∧
      (gaussSeidelOp P admissible hU g α)^[k] J i ≤
        optCost P admissible hU g hα₀ hα₁ i := by
  have h1 := (iterate_miniBatchOp_le_of_dvd P admissible hU g hα₀ hα₁ m n
    hm₁ hmn le_rfl (Or.inr rfl) J hJ k i).1
  have h23 := iterate_miniBatchOp_le_of_dvd P admissible hU g hα₀ hα₁ 1 m
    le_rfl hm₁ hmn (Or.inl (one_dvd m)) J hJ k i
  rw [iterate_miniBatchOp_self] at h1
  rw [iterate_miniBatchOp_one] at h23
  exact ⟨h1, h23⟩

/-- Comparison of Bellman, mini-batch, and Gauss-Seidel value iteration taking both
`J ≤ T J` and `T J ≤ J*` explicitly. -/
theorem iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp_of_le_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m : ℕ) (hm₁ : 1 ≤ m) (hmn : m ≤ n)
    (J : Fin n → ℝ)
    (hJ₁ : ∀ i : Fin n, J i ≤ bellmanOp P admissible hU g α J i)
    (hJ₂ : ∀ i : Fin n,
      bellmanOp P admissible hU g α J i ≤ optCost P admissible hU g hα₀ hα₁ i)
    (k : ℕ) (i : Fin n) :
    (bellmanOp P admissible hU g α)^[k] J i ≤
        (miniBatchOp P admissible hU g α m)^[k] J i ∧
      (miniBatchOp P admissible hU g α m)^[k] J i ≤
        (gaussSeidelOp P admissible hU g α)^[k] J i ∧
      (gaussSeidelOp P admissible hU g α)^[k] J i ≤
        optCost P admissible hU g hα₀ hα₁ i := by
  have h1 := (iterate_miniBatchOp_le_of_dvd_of_le_optCost P admissible hU g hα₀ hα₁ m n
    hm₁ hmn le_rfl (Or.inr rfl) J hJ₁ hJ₂ k i).1
  have h23 := iterate_miniBatchOp_le_of_dvd_of_le_optCost P admissible hU g hα₀ hα₁ 1 m
    le_rfl hm₁ hmn (Or.inl (one_dvd m)) J hJ₁ hJ₂ k i
  rw [iterate_miniBatchOp_self] at h1
  rw [iterate_miniBatchOp_one] at h23
  exact ⟨h1, h23⟩

/-- Comparison of policy Bellman, policy mini-batch, and policy Gauss-Seidel iteration: for
`0 ≤ α < 1`, `1 ≤ m ≤ n`, and `J ≤ T_μ J` coordinatewise,
$(T_\mu^k J)(i) \le (B_{\mu, m}^k J)(i) \le (F_\mu^k J)(i) \le J_\mu(i)$ for all
$k \in \mathbb{N}$ and $i \in \mathcal{S}$. -/
theorem iterate_policyBellmanOp_le_miniBatchOp_le_gaussSeidelOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible)
    (m : ℕ) (hm₁ : 1 ≤ m) (hmn : m ≤ n) (J : Fin n → ℝ)
    (hJ : ∀ i : Fin n, J i ≤ policyBellmanOp P g α μ J i) (k : ℕ) (i : Fin n) :
    (policyBellmanOp P g α μ)^[k] J i ≤ (policyMiniBatchOp P g α μ m)^[k] J i ∧
      (policyMiniBatchOp P g α μ m)^[k] J i ≤ (policyGaussSeidelOp P g α μ)^[k] J i ∧
      (policyGaussSeidelOp P g α μ)^[k] J i ≤ policyCost P g hα₀ hα₁ μ i := by
  rw [policyBellmanOp_eq_bellmanOp_singleton, policyMiniBatchOp_eq_fun_singleton,
    policyGaussSeidelOp_eq_bellman_singleton, policyCost_eq_optCost_singleton]
  rw [policyBellmanOp_eq_bellmanOp_singleton] at hJ
  exact iterate_bellmanOp_le_miniBatchOp_le_gaussSeidelOp P (fun j ↦ {μ.act j})
    (fun _ ↦ Finset.singleton_nonempty _) g hα₀ hα₁ m hm₁ hmn J hJ k i

end Comparison

end Papers.arxiv_2110_02901

end
end
