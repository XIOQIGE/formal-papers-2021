module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. Maran, "A note on the article 'On Exploiting Spectral Properties for Solving MDP with Large
State Space'", arXiv:2107.08488 (v1), https://arxiv.org/abs/2107.08488. Original paper copyright
(c) 2021 D. Maran, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import «Papers».arxiv_2107_08488.SpectralRadius

import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Convergence, MDP Value Recovery, and Asymptotic Rate of Transform-Domain Value Iteration

Formalization of Section 3 of D. Maran, *"A note on the article 'On Exploiting Spectral Properties
for Solving MDP with Large State Space'"* (`arXiv:2107.08488v1`).

## Main declarations

- **Resolvent convergence and Maran's absolute series bound**:
  `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_perronRoot_lt_one`,
  `Papers.arxiv_2107_08488.spectralValueIter_abs_summable_of_perronRoot_le_one`,
  `Papers.arxiv_2107_08488.spectralValueIter_norm_sum_le_of_perronRoot_le_one`.
- **Special-case convergence theorems for Algorithm (2)**:
  1. `P`-invariant subspace (`P * U = U * (Uᵀ * P * U)`):
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_invariant`,
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_invariant_eq`,
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_mdp_of_invariant_eq`.
  2. `ℓ²`-contractive transitions (`Matrix.l2OpNorm P ≤ 1`, including doubly stochastic and
     symmetric row-stochastic transition matrices):
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_l2OpNorm_le_one`,
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_l2OpNorm_le_one_eq`,
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_doublyStochastic`,
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_rowStochastic_isSymm`,
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_mdp_of_isSymm`.
  3. Square orthogonal transform domain (`U ∈ Matrix.orthogonalGroup ι ℝ`):
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_orthogonalGroup`,
     `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_orthogonalGroup_eq`.
- **Lifted MDP policy value recovery (`BellmanDuality` / `MarkovDecisionProcess`)**:
  `Papers.arxiv_2107_08488.lift_spectralValueIter_limit_eq_mdpPolicyValue`,
  `Papers.arxiv_2107_08488.lift_spectralValueIter_tendsto_mdpPolicyValue`.
- **Special-case asymptotic speed of convergence**:
  `Papers.arxiv_2107_08488.asymptotic_rate_eq_of_orthogonalGroup`,
  `Papers.arxiv_2107_08488.asymptotic_rate_eq_of_invariant_stationary`.
- **Non-degenerate `3 × 3` non-symmetric `MarkovDecisionProcess` witness (`K = 2 < 3 = n`,
  `α = 19/20`)**:
  `Papers.arxiv_2107_08488.witnessMdpP`, `Papers.arxiv_2107_08488.witnessMdpU`,
  `Papers.arxiv_2107_08488.witnessMdpCost`, `Papers.arxiv_2107_08488.witnessMdp`,
  `Papers.arxiv_2107_08488.witnessMdp_spec`.

## Source correspondence

- Section 3 (`main.tex`, lines 162, 180–183): `Matrix.perronRoot_eq_one_of_mem_rowStochastic`,
  `Papers.arxiv_2107_08488.linftyOpNorm_stateMatrix`.
- Section 3, Proposition 3.1 proof machinery (`main.tex`, lines 184–196):
  `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_perronRoot_lt_one`,
  `Papers.arxiv_2107_08488.spectralValueIter_abs_summable_of_perronRoot_le_one`,
  `Papers.arxiv_2107_08488.spectralValueIter_norm_sum_le_of_perronRoot_le_one`.
- Section 3, Proposition 3.1 special-case sufficient regimes:
  `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_invariant`,
  `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_l2OpNorm_le_one`,
  `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_doublyStochastic`,
  `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_rowStochastic_isSymm`,
  `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_orthogonalGroup` (the general unrestricted
  statement fails for `K < n` or `α < 0`; see `Papers/arxiv_2107_08488/Errata.lean` and
  `README.md#formalization-notes`).
- Section 3, special-case asymptotic rate equalities (`main.tex`, line 204):
  `Papers.arxiv_2107_08488.asymptotic_rate_eq_of_orthogonalGroup`,
  `Papers.arxiv_2107_08488.asymptotic_rate_eq_of_invariant_stationary` (the general unrestricted
  rate equality also fails for `K < n`; see `Papers/arxiv_2107_08488/Errata.lean`).
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2107_08488

/-! ### 1. General Convergence and Maran's Absolute Series Bound -/

section GeneralConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Whenever `|α| * Matrix.perronRoot (Uᵀ * P * U) < 1`, the transform-domain value iteration
converges to the fixed point `(1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c)` as `k → ∞`. -/
theorem spectralValueIter_tendsto_of_perronRoot_lt_one [DecidableEq κ]
    (P : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (c : ι → ℝ) {α : ℝ}
    (hα : |α| * Matrix.perronRoot (Uᵀ * P * U) < 1) :
    Tendsto (spectralValueIter P U c α) atTop
      (𝓝 ((1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c))) := by
  have hperr : Matrix.perronRoot (α • (Uᵀ * P * U)) < 1 := by
    simpa [perronRoot_smul] using hα
  have hcont : Continuous (fun M : Matrix κ κ ℝ ↦ M *ᵥ (Uᵀ *ᵥ c)) := by fun_prop
  have hlim := (hcont.tendsto _).comp (tendsto_sum_pow_of_perronRoot_lt_one hperr)
  exact hlim.congr fun k ↦ (spectralValueIter_eq_sum P U c α k).symm

/-- **Maran's geometric norm bound (Proposition 3.1 proof)**: if `Matrix.perronRoot A ≤ 1`,
`0 ≤ α`, and `α < 1`, there exists `M > 0` such that
`‖WithLp.toLp 2 ((α ^ i • (A ^ i)) *ᵥ b)‖ ≤ (M * ‖WithLp.toLp 2 b‖) * (Real.sqrt α) ^ i`
for every `i : ℕ`. -/
private lemma exists_sqrt_pow_bound_of_perronRoot_le_one [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : Matrix.perronRoot A ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ M > 0, ∀ (i : ℕ) (b : κ → ℝ),
      ‖WithLp.toLp 2 ((α ^ i • (A ^ i)) *ᵥ b)‖ ≤ (M * ‖WithLp.toLp 2 b‖) * (Real.sqrt α) ^ i := by
  let _ : NormedAddCommGroup (Matrix κ κ ℝ) := Matrix.instL2OpNormedAddCommGroup
  let _ : MetricSpace (Matrix κ κ ℝ) := inferInstance
  have hsqrt_nonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hsqrt_lt_one : Real.sqrt α < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hα1)
  have hsqrt_perr : Matrix.perronRoot (Real.sqrt α • A) < 1 := by
    rw [perronRoot_smul, abs_of_nonneg hsqrt_nonneg]
    exact (mul_le_of_le_one_right hsqrt_nonneg hA).trans_lt hsqrt_lt_one
  have htend : Tendsto (fun i : ℕ ↦ (Real.sqrt α • A) ^ i) atTop (𝓝 0) :=
    (perronRoot_lt_one_iff_tendsto_pow_zero (Real.sqrt α • A)).mp hsqrt_perr
  obtain ⟨M₀, hM₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall 0).mp (Metric.isBounded_range_of_tendsto _ htend)
  refine ⟨max M₀ 1, by positivity, fun i b ↦ ?_⟩
  have hMi : Matrix.l2OpNorm ((Real.sqrt α • A) ^ i) ≤ max M₀ 1 := by
    have hmem : (Real.sqrt α • A) ^ i ∈ Metric.closedBall (0 : Matrix κ κ ℝ) M₀ :=
      hM₀ ⟨i, rfl⟩
    rw [mem_closedBall_zero_iff] at hmem
    change @norm (Matrix κ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
      ((Real.sqrt α • A) ^ i) ≤ M₀ at hmem
    have heq : Matrix.l2OpNorm ((Real.sqrt α • A) ^ i) =
        @norm (Matrix κ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
          ((Real.sqrt α • A) ^ i) := by
      rw [Matrix.l2OpNorm_def, Matrix.l2_opNorm_def]
    exact heq ▸ hmem.trans (le_max_left M₀ 1)
  have hnorm_mat :
      Matrix.l2OpNorm (α ^ i • (A ^ i)) =
        (Real.sqrt α) ^ i * Matrix.l2OpNorm ((Real.sqrt α • A) ^ i) := by
    have hαeq : α ^ i = (Real.sqrt α) ^ i * (Real.sqrt α) ^ i := by
      rw [← mul_pow, Real.mul_self_sqrt hα0]
    rw [Matrix.l2OpNorm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα0 i), hαeq, mul_assoc,
      smul_pow, Matrix.l2OpNorm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hsqrt_nonneg i)]
  have hvec : ‖WithLp.toLp 2 ((α ^ i • (A ^ i)) *ᵥ b)‖ ≤
      Matrix.l2OpNorm (α ^ i • (A ^ i)) * ‖WithLp.toLp 2 b‖ :=
    l2OpNorm_mulVec (α ^ i • (A ^ i)) b
  calc ‖WithLp.toLp 2 ((α ^ i • (A ^ i)) *ᵥ b)‖
      ≤ ((Real.sqrt α) ^ i * Matrix.l2OpNorm ((Real.sqrt α • A) ^ i)) * ‖WithLp.toLp 2 b‖ := by
        rwa [← hnorm_mat]
    _ ≤ ((Real.sqrt α) ^ i * max M₀ 1) * ‖WithLp.toLp 2 b‖ := by
        gcongr
    _ = (max M₀ 1 * ‖WithLp.toLp 2 b‖) * (Real.sqrt α) ^ i := by ring

/-- **Absolute series summability (Proposition 3.1 proof)**: whenever
`Matrix.perronRoot (Uᵀ * P * U) ≤ 1` and `0 ≤ α < 1`, the Euclidean norms of the series terms
`α ^ i • (((Uᵀ * P * U) ^ i) *ᵥ (Uᵀ *ᵥ c))` are summable over `ℕ`. -/
theorem spectralValueIter_abs_summable_of_perronRoot_le_one [DecidableEq κ]
    (P : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (c : ι → ℝ) {α : ℝ}
    (hperr : Matrix.perronRoot (Uᵀ * P * U) ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun i : ℕ ↦
      ‖WithLp.toLp 2 (α ^ i • (((Uᵀ * P * U) ^ i) *ᵥ (Uᵀ *ᵥ c)))‖) := by
  obtain ⟨M, _, hbound⟩ := exists_sqrt_pow_bound_of_perronRoot_le_one hperr hα0 hα1
  have hgeom : Summable (fun i : ℕ ↦ (M * ‖WithLp.toLp 2 (Uᵀ *ᵥ c)‖) * (Real.sqrt α) ^ i) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg α)
      ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using hα1))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hgeom
  rw [← Matrix.smul_mulVec]
  exact hbound i (Uᵀ *ᵥ c)

/-- **Uniform partial-sum norm bound (Proposition 3.1 proof)**: when `U` has orthonormal columns,
`Matrix.perronRoot (Uᵀ * P * U) ≤ 1`, and `0 ≤ α < 1`, there exists `M > 0` such that for all
`k : ℕ`,
`∑ i ∈ Finset.range k, ‖WithLp.toLp 2 (α ^ i • (((Uᵀ * P * U) ^ i) *ᵥ (Uᵀ *ᵥ c)))‖` is at
most `(M / (1 - Real.sqrt α)) * ‖WithLp.toLp 2 c‖`. -/
theorem spectralValueIter_norm_sum_le_of_perronRoot_le_one [DecidableEq κ]
    (P : Matrix ι ι ℝ) {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols) (c : ι → ℝ) {α : ℝ}
    (hperr : Matrix.perronRoot (Uᵀ * P * U) ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ M > 0, ∀ k : ℕ,
      (∑ i ∈ Finset.range k, ‖WithLp.toLp 2 (α ^ i • (((Uᵀ * P * U) ^ i) *ᵥ (Uᵀ *ᵥ c)))‖) ≤
        (M / (1 - Real.sqrt α)) * ‖WithLp.toLp 2 c‖ := by
  classical
  obtain ⟨M, hM, hbound⟩ := exists_sqrt_pow_bound_of_perronRoot_le_one hperr hα0 hα1
  refine ⟨M, hM, fun k ↦ ?_⟩
  have hUtc : ‖WithLp.toLp 2 (Uᵀ *ᵥ c)‖ ≤ ‖WithLp.toLp 2 c‖ := by
    calc ‖WithLp.toLp 2 (Uᵀ *ᵥ c)‖
        ≤ Matrix.l2OpNorm Uᵀ * ‖WithLp.toLp 2 c‖ := l2OpNorm_mulVec Uᵀ c
      _ ≤ 1 * ‖WithLp.toLp 2 c‖ :=
          mul_le_mul_of_nonneg_right (isOrthonormalCols_l2OpNorm_transpose_le_one hU)
            (norm_nonneg _)
      _ = ‖WithLp.toLp 2 c‖ := one_mul _
  have hsqrt_nonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hsqrt_lt_one : Real.sqrt α < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hα1)
  have h1_sub : 0 < 1 - Real.sqrt α := sub_pos.mpr hsqrt_lt_one
  have hsum_le : ∑ i ∈ Finset.range k, (Real.sqrt α) ^ i ≤ 1 / (1 - Real.sqrt α) := by
    rw [le_div_iff₀ h1_sub]
    have hmul := geom_sum_mul_neg (Real.sqrt α) k
    linarith [pow_nonneg hsqrt_nonneg k]
  calc ∑ i ∈ Finset.range k, ‖WithLp.toLp 2 (α ^ i • (((Uᵀ * P * U) ^ i) *ᵥ (Uᵀ *ᵥ c)))‖
      ≤ ∑ i ∈ Finset.range k, (M * ‖WithLp.toLp 2 (Uᵀ *ᵥ c)‖) * (Real.sqrt α) ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Matrix.smul_mulVec]
        exact hbound i (Uᵀ *ᵥ c)
    _ = (M * ‖WithLp.toLp 2 (Uᵀ *ᵥ c)‖) * ∑ i ∈ Finset.range k, (Real.sqrt α) ^ i := by
        rw [← Finset.mul_sum]
    _ ≤ (M * ‖WithLp.toLp 2 c‖) * (1 / (1 - Real.sqrt α)) := by
        have hMc : 0 ≤ M * ‖WithLp.toLp 2 (Uᵀ *ᵥ c)‖ := mul_nonneg hM.le (norm_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hUtc hM.le) hsum_le
          (Finset.sum_nonneg fun i _ ↦ pow_nonneg hsqrt_nonneg i) (mul_nonneg hM.le (norm_nonneg _))
    _ = (M / (1 - Real.sqrt α)) * ‖WithLp.toLp 2 c‖ := by ring

end GeneralConvergence

/-! ### 2. Special-Case Convergence Regimes for Algorithm (2) -/

section SpecialCaseConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Special case of Proposition 3.1 (invariant-subspace case, explicit limit)**: if `P` is a
row-stochastic matrix on a nonempty finite state space `ι`, `U : Matrix ι κ ℝ` has orthonormal
columns spanning a `P`-invariant subspace (`P * U = U * (Uᵀ * P * U)`), `c : ι → ℝ`, and `|α| < 1`,
then `spectralValueIter P U c α k` converges to `(1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c)`. -/
theorem spectralValueIter_tendsto_of_invariant_eq [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) {U : Matrix ι κ ℝ}
    (hU : U.IsOrthonormalCols) (hinv : P * U = U * (Uᵀ * P * U)) (c : ι → ℝ)
    {α : ℝ} (hα : |α| < 1) :
    Tendsto (spectralValueIter P U c α) atTop
      (𝓝 ((1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c))) := by
  have hperr : Matrix.perronRoot (Uᵀ * P * U) ≤ 1 :=
    (perronRoot_compression_le_of_invariant hU hinv).trans_eq
      (Matrix.perronRoot_eq_one_of_mem_rowStochastic hP)
  have hmul : |α| * Matrix.perronRoot (Uᵀ * P * U) < 1 :=
    (mul_le_of_le_one_right (abs_nonneg α) hperr).trans_lt hα
  exact spectralValueIter_tendsto_of_perronRoot_lt_one P U c hmul

/-- **Special case of Proposition 3.1 (invariant-subspace case)**: if `P` is a row-stochastic
matrix on a nonempty finite state space `ι`, `U : Matrix ι κ ℝ` has orthonormal columns spanning a
`P`-invariant subspace (`P * U = U * (Uᵀ * P * U)`), `c : ι → ℝ`, `0 ≤ α`, and `α < 1`, then
Algorithm (2) converges. -/
theorem spectralValueIter_tendsto_of_invariant [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) {U : Matrix ι κ ℝ}
    (hU : U.IsOrthonormalCols) (hinv : P * U = U * (Uᵀ * P * U)) (c : ι → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ V : κ → ℝ, Tendsto (spectralValueIter P U c α) atTop (𝓝 V) :=
  ⟨_, spectralValueIter_tendsto_of_invariant_eq hP hU hinv c (abs_lt.mpr ⟨by linarith, hα1⟩)⟩

/-- **Special case of Proposition 3.1 (`ℓ²`-contractive transition case, explicit limit)**: if
`Matrix.l2OpNorm P ≤ 1`, `U : Matrix ι κ ℝ` has orthonormal columns, `c : ι → ℝ`, and `|α| < 1`,
then `spectralValueIter P U c α k` converges to `(1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c)`. -/
theorem spectralValueIter_tendsto_of_l2OpNorm_le_one_eq [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} (hP : Matrix.l2OpNorm P ≤ 1) {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols)
    (c : ι → ℝ) {α : ℝ} (hα : |α| < 1) :
    Tendsto (spectralValueIter P U c α) atTop
      (𝓝 ((1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c))) := by
  have hperr : Matrix.perronRoot (Uᵀ * P * U) ≤ 1 :=
    (perronRoot_compression_le_l2OpNorm P hU).trans hP
  have hmul : |α| * Matrix.perronRoot (Uᵀ * P * U) < 1 :=
    (mul_le_of_le_one_right (abs_nonneg α) hperr).trans_lt hα
  exact spectralValueIter_tendsto_of_perronRoot_lt_one P U c hmul

/-- **Special case of Proposition 3.1 (`ℓ²`-contractive transition case)**: if
`Matrix.l2OpNorm P ≤ 1`, `U : Matrix ι κ ℝ` has orthonormal columns, `c : ι → ℝ`, `0 ≤ α`, and
`α < 1`, then Algorithm (2) converges. -/
theorem spectralValueIter_tendsto_of_l2OpNorm_le_one [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} (hP : Matrix.l2OpNorm P ≤ 1) {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols)
    (c : ι → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ V : κ → ℝ, Tendsto (spectralValueIter P U c α) atTop (𝓝 V) :=
  ⟨_, spectralValueIter_tendsto_of_l2OpNorm_le_one_eq hP hU c (abs_lt.mpr ⟨by linarith, hα1⟩)⟩

/-- **Special case of Proposition 3.1 (doubly stochastic case)**: if `P ∈ doublyStochastic ℝ ι`,
`U : Matrix ι κ ℝ` has orthonormal columns, `c : ι → ℝ`, `0 ≤ α`, and `α < 1`, then Algorithm (2)
converges to `(1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c)`. -/
theorem spectralValueIter_tendsto_of_doublyStochastic [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) {U : Matrix ι κ ℝ}
    (hU : U.IsOrthonormalCols) (c : ι → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (spectralValueIter P U c α) atTop
      (𝓝 ((1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c))) :=
  spectralValueIter_tendsto_of_l2OpNorm_le_one_eq
    (l2OpNorm_le_one_of_doublyStochastic hP) hU c (abs_lt.mpr ⟨by linarith, hα1⟩)

/-- **Special case of Proposition 3.1 (symmetric row-stochastic case)**: if
`P ∈ Matrix.rowStochastic ℝ ι` on a nonempty finite state space `ι` is symmetric (`P.IsSymm`),
`U : Matrix ι κ ℝ` has orthonormal columns, `c : ι → ℝ`, `0 ≤ α`, and `α < 1`, then Algorithm (2)
converges to `(1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c)`. -/
theorem spectralValueIter_tendsto_of_rowStochastic_isSymm [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) (hSymm : P.IsSymm)
    {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols) (c : ι → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (spectralValueIter P U c α) atTop
      (𝓝 ((1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c))) := by
  have hl2 : Matrix.l2OpNorm P ≤ 1 :=
    (l2OpNorm_le_linftyOpNorm_of_isSymm hSymm).trans_eq (linftyOpNorm_eq_one_of_rowStochastic hP)
  exact spectralValueIter_tendsto_of_l2OpNorm_le_one_eq hl2 hU c (abs_lt.mpr ⟨by linarith, hα1⟩)

/-- **Special case of Proposition 3.1 (square orthogonal case, explicit limit)**: if
`P ∈ Matrix.rowStochastic ℝ ι` on a nonempty finite state space `ι`,
`U ∈ Matrix.orthogonalGroup ι ℝ` is square orthogonal, `c : ι → ℝ`, and `|α| < 1`, then
`spectralValueIter P U c α k` converges to `(1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c)`. -/
theorem spectralValueIter_tendsto_of_orthogonalGroup_eq [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (c : ι → ℝ) {α : ℝ} (hα : |α| < 1) :
    Tendsto (spectralValueIter P U c α) atTop
      (𝓝 ((1 - α • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c))) := by
  have hperr : Matrix.perronRoot (Uᵀ * P * U) = 1 :=
    (perronRoot_orthogonalGroup_conj P hU).trans
      (Matrix.perronRoot_eq_one_of_mem_rowStochastic hP)
  have hmul : |α| * Matrix.perronRoot (Uᵀ * P * U) < 1 := by simpa [hperr] using hα
  exact spectralValueIter_tendsto_of_perronRoot_lt_one P U c hmul

/-- **Special case of Proposition 3.1 (square orthogonal case)**: if `P ∈ Matrix.rowStochastic ℝ ι`
on a nonempty finite state space `ι`, `U ∈ Matrix.orthogonalGroup ι ℝ` is square orthogonal,
`c : ι → ℝ`, `0 ≤ α`, and `α < 1`, then Algorithm (2) converges. -/
theorem spectralValueIter_tendsto_of_orthogonalGroup [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (c : ι → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ V : ι → ℝ, Tendsto (spectralValueIter P U c α) atTop (𝓝 V) :=
  ⟨_, spectralValueIter_tendsto_of_orthogonalGroup_eq hP hU c (abs_lt.mpr ⟨by linarith, hα1⟩)⟩

end SpecialCaseConvergence

/-! ### 3. `MarkovDecisionProcess` Convergence and Exact Policy-Value Recovery -/

section MDPConvergence

variable {S A κ : Type*} [Fintype S] [Fintype A] [Fintype κ]

/-- Convergence of Algorithm (2) on a `ProbabilityTheory.MarkovDecisionProcess` when
`U` has orthonormal columns spanning a `stateMatrix M.kernel μ`-invariant subspace. -/
theorem spectralValueIter_tendsto_mdp_of_invariant_eq [DecidableEq κ] [Nonempty S]
    (M : MarkovDecisionProcess S A) (μ : MarkovDecisionProcess.Policy S A) (c : S → A → ℝ)
    {U : Matrix S κ ℝ} (hU : U.IsOrthonormalCols)
    (hinv : MarkovDecisionProcess.stateMatrix M.kernel μ * U =
      U * (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U)) :
    Tendsto
      (spectralValueIter (MarkovDecisionProcess.stateMatrix M.kernel μ) U
        (MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) M.discount)
      atTop
      (𝓝 ((1 - M.discount • (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U))⁻¹ *ᵥ
        (Uᵀ *ᵥ MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ))) := by
  classical
  exact spectralValueIter_tendsto_of_invariant_eq (stateMatrix_mem_rowStochastic M.kernel μ) hU
    hinv _ (abs_lt.mpr ⟨by linarith [M.discount_nonneg], M.discount_lt_one⟩)

/-- Convergence of Algorithm (2) on a `ProbabilityTheory.MarkovDecisionProcess` when
`stateMatrix M.kernel μ` is symmetric (`IsSymm`) and `U` has orthonormal columns. -/
theorem spectralValueIter_tendsto_mdp_of_isSymm [DecidableEq κ] [Nonempty S]
    (M : MarkovDecisionProcess S A) (μ : MarkovDecisionProcess.Policy S A) (c : S → A → ℝ)
    (hSymm : (MarkovDecisionProcess.stateMatrix M.kernel μ).IsSymm)
    {U : Matrix S κ ℝ} (hU : U.IsOrthonormalCols) :
    Tendsto
      (spectralValueIter (MarkovDecisionProcess.stateMatrix M.kernel μ) U
        (MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) M.discount)
      atTop
      (𝓝 ((1 - M.discount • (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U))⁻¹ *ᵥ
        (Uᵀ *ᵥ MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ))) := by
  classical
  exact spectralValueIter_tendsto_of_rowStochastic_isSymm
    (stateMatrix_mem_rowStochastic M.kernel μ) hSymm hU _ M.discount_nonneg M.discount_lt_one

/-- Exact MDP policy-value recovery: if `U` has orthonormal columns spanning a
`stateMatrix M.kernel μ`-invariant subspace containing `c_μ` (`U *ᵥ (Uᵀ *ᵥ c_μ) = c_μ`), then
lifting the Algorithm (2) fixed point back to state space via `U *ᵥ ·` yields the exact
infinite-horizon discounted policy value `mdpPolicyValue` from `BellmanDuality` (and
`-MarkovDecisionProcess.valueFn`). -/
theorem lift_spectralValueIter_limit_eq_mdpPolicyValue [DecidableEq κ] [Nonempty S]
    (M : MarkovDecisionProcess S A) (μ : MarkovDecisionProcess.Policy S A) (c : S → A → ℝ)
    {U : Matrix S κ ℝ} (hU : U.IsOrthonormalCols)
    (hinv : MarkovDecisionProcess.stateMatrix M.kernel μ * U =
      U * (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U))
    (hcU : U *ᵥ (Uᵀ *ᵥ MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) =
      MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) :
    U *ᵥ ((1 - M.discount • (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U))⁻¹ *ᵥ
        (Uᵀ *ᵥ MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ)) =
      mdpPolicyValue (MarkovDecisionProcess.pmfTransitionKernel M.kernel) c M.discount
        (deterministicPolicyMatrix μ) := by
  classical
  let P := MarkovDecisionProcess.stateMatrix M.kernel μ
  let cμ := MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ
  let A := Uᵀ * P * U
  let w := (1 - M.discount • A)⁻¹ *ᵥ (Uᵀ *ᵥ cμ)
  have hperr : Matrix.perronRoot (M.discount • A) < 1 := by
    rw [perronRoot_smul, abs_of_nonneg M.discount_nonneg]
    have hA : Matrix.perronRoot A ≤ 1 :=
      (perronRoot_compression_le_of_invariant hU hinv).trans_eq
        (Matrix.perronRoot_eq_one_of_mem_rowStochastic (stateMatrix_mem_rowStochastic M.kernel μ))
    exact (mul_le_of_le_one_right M.discount_nonneg hA).trans_lt M.discount_lt_one
  have hunit : IsUnit (1 - M.discount • A) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hperr
  have hdet : IsUnit (1 - M.discount • A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul_inv : (1 - M.discount • A) * (1 - M.discount • A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hw_eq : w = Uᵀ *ᵥ cμ + M.discount • (A *ᵥ w) := by
    have h1 : (1 - M.discount • A) *ᵥ w = Uᵀ *ᵥ cμ := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
    exact eq_add_of_sub_eq h1
  have hinv_pa : P * U = U * A := hinv
  have hfp :
      mdpPolicyBellmanOp (MarkovDecisionProcess.pmfTransitionKernel M.kernel) c M.discount
          (deterministicPolicyMatrix μ) (U *ᵥ w) =
        U *ᵥ w := by
    have hlift : U *ᵥ w = cμ + M.discount • (P *ᵥ (U *ᵥ w)) := by
      calc U *ᵥ w
          = U *ᵥ (Uᵀ *ᵥ cμ + M.discount • (A *ᵥ w)) := by conv_lhs => rw [hw_eq]
        _ = U *ᵥ (Uᵀ *ᵥ cμ) + M.discount • (U *ᵥ (A *ᵥ w)) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = cμ + M.discount • ((U * A) *ᵥ w) := by rw [hcU, Matrix.mulVec_mulVec]
        _ = cμ + M.discount • ((P * U) *ᵥ w) := by rw [hinv_pa]
        _ = cμ + M.discount • (P *ᵥ (U *ᵥ w)) := by rw [← Matrix.mulVec_mulVec]
    ext s
    have hs := congr_fun hlift s
    rw [mdpPolicyBellmanOp_apply, ← policyReward_eq_mdpPolicyCost,
      ← stateMatrix_eq_mdpPolicyTransitionMatrix]
    simpa only [cμ, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      using hs.symm
  exact eq_mdpPolicyValue_of_fixedPt
    (MarkovDecisionProcess.isMDPTransitionKernel_pmfTransitionKernel M.kernel)
    c M.discount_nonneg M.discount_lt_one (isStochasticMatrix_deterministicPolicyMatrix μ) hfp

/-- The lifted Algorithm (2) iterates `U *ᵥ spectralValueIter ... k` converge to the exact
infinite-horizon discounted policy cost `mdpPolicyValue` under `P_μ`-invariance and
`U *ᵥ (Uᵀ *ᵥ c_μ) = c_μ`. -/
theorem lift_spectralValueIter_tendsto_mdpPolicyValue [DecidableEq κ] [Nonempty S]
    (M : MarkovDecisionProcess S A) (μ : MarkovDecisionProcess.Policy S A) (c : S → A → ℝ)
    {U : Matrix S κ ℝ} (hU : U.IsOrthonormalCols)
    (hinv : MarkovDecisionProcess.stateMatrix M.kernel μ * U =
      U * (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U))
    (hcU : U *ᵥ (Uᵀ *ᵥ MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) =
      MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) :
    Tendsto
      (fun k : ℕ ↦
        U *ᵥ spectralValueIter (MarkovDecisionProcess.stateMatrix M.kernel μ) U
          (MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) M.discount k)
      atTop
      (𝓝 (mdpPolicyValue (MarkovDecisionProcess.pmfTransitionKernel M.kernel) c M.discount
        (deterministicPolicyMatrix μ))) := by
  classical
  have hcont : Continuous (fun w : κ → ℝ ↦ U *ᵥ w) := by fun_prop
  have htend := (hcont.tendsto _).comp
    (spectralValueIter_tendsto_mdp_of_invariant_eq M μ c hU hinv)
  simpa only [Function.comp_def, lift_spectralValueIter_limit_eq_mdpPolicyValue M μ c hU hinv hcU]
    using htend

end MDPConvergence

/-! ### 4. Special-Case Asymptotic Speed of Convergence (Section 3 Concluding Claim) -/

section AsymptoticRate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Special-case asymptotic convergence rate equality (square orthogonal transform)**: for
`U ∈ Matrix.orthogonalGroup ι ℝ` and `α : ℝ`, the asymptotic contraction rates of `α • (Uᵀ * P * U)`
and `α • P` both equal `|α| * Matrix.perronRoot P`. -/
theorem asymptotic_rate_eq_of_orthogonalGroup [DecidableEq ι]
    (P : Matrix ι ι ℝ) {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (α : ℝ) :
    Tendsto (fun k : ℕ ↦ (Matrix.l2OpNorm ((α • (Uᵀ * P * U)) ^ k)) ^ (1 / (k : ℝ))) atTop
        (𝓝 (|α| * Matrix.perronRoot P)) ∧
      Tendsto (fun k : ℕ ↦ (Matrix.l2OpNorm ((α • P) ^ k)) ^ (1 / (k : ℝ))) atTop
        (𝓝 (|α| * Matrix.perronRoot P)) := by
  have h1 : Matrix.perronRoot (α • (Uᵀ * P * U)) = |α| * Matrix.perronRoot P := by
    rw [perronRoot_smul, perronRoot_orthogonalGroup_conj P hU]
  have h2 : Matrix.perronRoot (α • P) = |α| * Matrix.perronRoot P := perronRoot_smul α P
  exact ⟨h1 ▸ tendsto_l2OpNorm_pow_one_div (α • (Uᵀ * P * U)),
    h2 ▸ tendsto_l2OpNorm_pow_one_div (α • P)⟩

/-- **Special-case asymptotic convergence rate equality (row-stochastic `P` with invariant
subspace containing the stationary all-ones vector)**: if `P ∈ Matrix.rowStochastic ℝ ι`
(`[Nonempty ι]`), `U : Matrix ι κ ℝ` has orthonormal columns, `P * U = U * (Uᵀ * P * U)`, and
`fun _ ↦ (1 : ℝ)` lies in the range of `U *ᵥ ·`, then `Matrix.perronRoot (Uᵀ * P * U) = 1 =
Matrix.perronRoot P`, and both `‖(α • (Uᵀ * P * U)) ^ k‖₂ ^ (1 / k)` and `‖(α • P) ^ k‖₂ ^ (1 / k)`
converge to `|α|`. -/
theorem asymptotic_rate_eq_of_invariant_stationary [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) {U : Matrix ι κ ℝ}
    (hU : U.IsOrthonormalCols) (hinv : P * U = U * (Uᵀ * P * U))
    (hstat : ∃ w : κ → ℝ, w ≠ 0 ∧ U *ᵥ w = fun _ ↦ 1) (α : ℝ) :
    Matrix.perronRoot (Uᵀ * P * U) = 1 ∧ Matrix.perronRoot P = 1 ∧
      Tendsto (fun k : ℕ ↦ (Matrix.l2OpNorm ((α • (Uᵀ * P * U)) ^ k)) ^ (1 / (k : ℝ))) atTop
        (𝓝 |α|) ∧
      Tendsto (fun k : ℕ ↦ (Matrix.l2OpNorm ((α • P) ^ k)) ^ (1 / (k : ℝ))) atTop (𝓝 |α|) := by
  obtain ⟨w, hw_ne, hw_eq⟩ := hstat
  have hP1 : Matrix.perronRoot P = 1 := Matrix.perronRoot_eq_one_of_mem_rowStochastic hP
  let wc : κ → ℂ := fun j ↦ (w j : ℂ)
  have hwc_ne : wc ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
    exact Function.ne_iff.mpr ⟨j₀, Complex.ofReal_ne_zero.mpr hj₀⟩
  have hUwc : U.map Complex.ofReal *ᵥ wc = fun _ ↦ 1 := by
    ext i
    have hi := congr_fun hw_eq i
    have hsum : (∑ j : κ, U i j * w j : ℝ) = 1 := by simpa [mulVec, dotProduct] using hi
    have hsumC : (∑ j : κ, (U i j : ℂ) * (w j : ℂ)) = ((∑ j : κ, U i j * w j : ℝ) : ℂ) := by
      simp
    simpa [mulVec, dotProduct, wc, hsum] using hsumC
  have hPwc : P.map Complex.ofReal *ᵥ (U.map Complex.ofReal *ᵥ wc) =
      (1 : ℂ) • (U.map Complex.ofReal *ᵥ wc) := by
    rw [hUwc]
    ext i
    have hrow : ∑ j : ι, P i j = 1 := Matrix.sum_row_of_mem_rowStochastic hP i
    have hrowC : (∑ j : ι, (P i j : ℂ)) = ((∑ j : ι, P i j : ℝ) : ℂ) := by simp
    simp [mulVec, dotProduct, hrowC, hrow]
  have hU1 : Matrix.perronRoot (Uᵀ * P * U) = 1 := by
    have heq := perronRoot_compression_eq_of_invariant_dominant hU hinv
      ⟨1, wc, hwc_ne, hPwc, by simp [hP1]⟩
    exact heq.trans hP1
  have h1 : Matrix.perronRoot (α • (Uᵀ * P * U)) = |α| := by
    rw [perronRoot_smul, hU1, mul_one]
  have h2 : Matrix.perronRoot (α • P) = |α| := by
    rw [perronRoot_smul, hP1, mul_one]
  exact ⟨hU1, hP1,
    h1 ▸ tendsto_l2OpNorm_pow_one_div (α • (Uᵀ * P * U)),
    h2 ▸ tendsto_l2OpNorm_pow_one_div (α • P)⟩

end AsymptoticRate

/-! ### 5. Non-Degenerate Intended-Domain MDP Witness (`n = 3`, `K = 2`, Non-Symmetric) -/

section Witness

/-- Non-symmetric `3 × 3` row-stochastic MDP transition matrix with transient states `0, 1` and
absorbing state `2`. -/
@[expose] noncomputable def witnessMdpP : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 5 / 8 | 0, 1 => 1 / 8 | 0, 2 => 1 / 4
    | 1, 0 => 1 / 8 | 1, 1 => 5 / 8 | 1, 2 => 1 / 4
    | 2, 0 => 0     | 2, 1 => 0     | 2, 2 => 1

/-- Definitional expansion of `witnessMdpP`. -/
theorem witnessMdpP_def :
    witnessMdpP = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 5 / 8 | 0, 1 => 1 / 8 | 0, 2 => 1 / 4
      | 1, 0 => 1 / 8 | 1, 1 => 5 / 8 | 1, 2 => 1 / 4
      | 2, 0 => 0     | 2, 1 => 0     | 2, 2 => 1 := rfl

@[simp, grind =]
theorem witnessMdpP_apply (i j : Fin 3) :
    witnessMdpP i j = match i, j with
      | 0, 0 => 5 / 8 | 0, 1 => 1 / 8 | 0, 2 => 1 / 4
      | 1, 0 => 1 / 8 | 1, 1 => 5 / 8 | 1, 2 => 1 / 4
      | 2, 0 => 0     | 2, 1 => 0     | 2, 2 => 1 := rfl

private lemma witnessMdpP_nonneg (i j : Fin 3) : 0 ≤ witnessMdpP i j := by
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witnessMdpP_rowSum (i : Fin 3) : ∑ j : Fin 3, witnessMdpP i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Rectangular `3 × 2` orthonormal projection matrix spanning the `witnessMdpP`-invariant
subspace generated by `(1, 1, 1)ᵀ / √3` and `(1, -1, 0)ᵀ / √2`. -/
@[expose] noncomputable def witnessMdpU : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (Real.sqrt 3)⁻¹ else match i with
    | 0 => (Real.sqrt 2)⁻¹
    | 1 => -(Real.sqrt 2)⁻¹
    | 2 => 0

/-- Definitional expansion of `witnessMdpU`. -/
theorem witnessMdpU_def :
    witnessMdpU = Matrix.of fun i j ↦ if j = 0 then (Real.sqrt 3)⁻¹ else match i with
      | 0 => (Real.sqrt 2)⁻¹
      | 1 => -(Real.sqrt 2)⁻¹
      | 2 => 0 := rfl

@[simp, grind =]
theorem witnessMdpU_apply (i : Fin 3) (j : Fin 2) :
    witnessMdpU i j = if j = 0 then (Real.sqrt 3)⁻¹ else match i with
      | 0 => (Real.sqrt 2)⁻¹
      | 1 => -(Real.sqrt 2)⁻¹
      | 2 => 0 := rfl

/-- Expected state-cost vector on the `3`-state witness MDP. -/
@[expose] def witnessMdpCost : Fin 3 → ℝ := ![1, 2, 0]

/-- Definitional expansion of `witnessMdpCost`. -/
theorem witnessMdpCost_def :
    witnessMdpCost = (![1, 2, 0] : Fin 3 → ℝ) := rfl

/-- Genuine `ProbabilityTheory.MarkovDecisionProcess (Fin 3) Unit` realizing `witnessMdpP` at
discount factor `19 / 20 ∈ [0.95, 1)` with cost vector `witnessMdpCost`. -/
@[expose] noncomputable def witnessMdp : MarkovDecisionProcess (Fin 3) Unit :=
  { kernel := fun p ↦ PMF.ofFintype (fun j ↦ ENNReal.ofReal (witnessMdpP p.1 j)) (by
      rcases p with ⟨i, _⟩
      have hnn : ∀ j : Fin 3, 0 ≤ witnessMdpP i j := fun j ↦ by
        fin_cases i <;> fin_cases j <;> simp <;> norm_num
      have hsum : ∑ j : Fin 3, witnessMdpP i j = 1 := by
        fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j), hsum, ENNReal.ofReal_one])
    reward := fun p ↦ -(witnessMdpCost p.1)
    discount := 19 / 20
    discount_nonneg := by norm_num
    discount_lt_one := by norm_num }

@[simp]
theorem witnessMdp_stateMatrix (μ : MarkovDecisionProcess.Policy (Fin 3) Unit) :
    MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ = witnessMdpP := by
  ext i j
  rw [MarkovDecisionProcess.stateMatrix_apply]
  dsimp only [witnessMdp]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (witnessMdpP_nonneg i j)]

@[simp]
theorem witnessMdp_discount : witnessMdp.discount = 19 / 20 := rfl

@[simp]
theorem witnessMdp_policyCost (μ : MarkovDecisionProcess.Policy (Fin 3) Unit) :
    MarkovDecisionProcess.policyReward (fun p ↦ -witnessMdp.reward p) μ = witnessMdpCost := by
  ext i
  change -( -(witnessMdpCost i) ) = witnessMdpCost i
  ring

/-- Joint non-vacuity and separation witness on a genuine non-symmetric `3`-state
`ProbabilityTheory.MarkovDecisionProcess` compressed to a `2`-dimensional spectral subspace at
discount factor `α = 19 / 20 ∈ [0.95, 1)`:
- `stateMatrix witnessMdp.kernel μ = witnessMdpP` is row-stochastic (`‖P‖_∞ = 1`),
  non-symmetric, and has `1 < Matrix.l2OpNorm P`;
- `witnessMdpU` has orthonormal columns (`Uᵀ * U = 1`) and spans a `witnessMdpP`-invariant
  subspace containing the stationary all-ones eigenvector;
- `Matrix.perronRoot (Uᵀ * P * U) = Matrix.perronRoot P = 1`;
- Algorithm (2) converges to `(1 - (19 / 20 : ℝ) • (Uᵀ * P * U))⁻¹ *ᵥ (Uᵀ *ᵥ c)` and both
  asymptotic contraction rates equal `19 / 20`. -/
theorem witnessMdp_spec (μ : MarkovDecisionProcess.Policy (Fin 3) Unit) :
    MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
    ¬ (MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ).IsSymm ∧
    1 < Matrix.l2OpNorm (MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ) ∧
    witnessMdpU.IsOrthonormalCols ∧
    MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ * witnessMdpU =
      witnessMdpU *
        (witnessMdpUᵀ * MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ * witnessMdpU) ∧
    Matrix.perronRoot
        (witnessMdpUᵀ * MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ * witnessMdpU) =
      1 ∧
    Matrix.perronRoot (MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ) = 1 ∧
    Tendsto
      (spectralValueIter (MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ) witnessMdpU
        (MarkovDecisionProcess.policyReward (fun p ↦ -witnessMdp.reward p) μ)
        witnessMdp.discount)
      atTop
      (𝓝 ((1 - witnessMdp.discount • (witnessMdpUᵀ *
          MarkovDecisionProcess.stateMatrix witnessMdp.kernel μ * witnessMdpU))⁻¹ *ᵥ
        (witnessMdpUᵀ *ᵥ
          MarkovDecisionProcess.policyReward (fun p ↦ -witnessMdp.reward p) μ))) := by
  rw [witnessMdp_stateMatrix, witnessMdp_policyCost, witnessMdp_discount]
  have hsto : witnessMdpP ∈ Matrix.rowStochastic ℝ (Fin 3) := by
    refine Matrix.mem_rowStochastic.mpr ⟨witnessMdpP_nonneg, ?_⟩
    ext i
    simpa [mulVec, dotProduct] using witnessMdpP_rowSum i
  have hnsymm : ¬ witnessMdpP.IsSymm := by
    intro hsymm
    have h02 : witnessMdpPᵀ 0 2 = witnessMdpP 0 2 := congr_fun (congr_fun hsymm.eq 0) 2
    simp at h02
  have hl2 : 1 < Matrix.l2OpNorm witnessMdpP := by
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    have he2 : ‖WithLp.toLp 2 e2‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [e2]
    have hPe2 : (9 / 8 : ℝ) ≤ ‖WithLp.toLp 2 (witnessMdpP *ᵥ e2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [mulVec, dotProduct, Fin.sum_univ_three, e2]
      norm_num
    have hle : ‖WithLp.toLp 2 (witnessMdpP *ᵥ e2)‖ ≤ Matrix.l2OpNorm witnessMdpP := by
      simpa [he2] using l2OpNorm_mulVec witnessMdpP e2
    have hsq : (1 : ℝ) < Matrix.l2OpNorm witnessMdpP ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (witnessMdpP *ᵥ e2)),
        Matrix.l2OpNorm_nonneg witnessMdpP]
    exact lt_of_pow_lt_pow_left₀ 2 (Matrix.l2OpNorm_nonneg witnessMdpP) (by simpa using hsq)
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h21 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
  have h22 : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  have hU : witnessMdpU.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h3, h2, h21]
  have hPU : witnessMdpP * witnessMdpU =
      Matrix.of fun i j ↦ if j = 0 then (Real.sqrt 3)⁻¹ else match i with
        | 0 => (Real.sqrt 2)⁻¹ * (1 / 2)
        | 1 => -(Real.sqrt 2)⁻¹ * (1 / 2)
        | 2 => 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hUtPU : witnessMdpUᵀ * witnessMdpP * witnessMdpU =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else 1 / 2) else 0 := by
    rw [Matrix.mul_assoc, hPU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ← mul_assoc, h3, h2, h22]
  have hinv : witnessMdpP * witnessMdpU =
      witnessMdpU * (witnessMdpUᵀ * witnessMdpP * witnessMdpU) := by
    rw [hPU, hUtPU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hstat : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ witnessMdpU *ᵥ w = fun _ ↦ 1 := by
    refine ⟨fun j ↦ if j = 0 then Real.sqrt 3 else 0, ?_, ?_⟩
    · intro h0
      have h00 := congr_fun h0 0
      simp at h00
    · ext i
      fin_cases i <;> simp [mulVec, dotProduct]
  obtain ⟨hU1, hP1, _, _⟩ :=
    asymptotic_rate_eq_of_invariant_stationary hsto hU hinv hstat (19 / 20)
  have hconv := spectralValueIter_tendsto_of_invariant_eq hsto hU hinv witnessMdpCost (α := 19 / 20)
    (by norm_num)
  exact ⟨hsto, hnsymm, hl2, hU, hinv, hU1, hP1, hconv⟩

end Witness

end Papers.arxiv_2107_08488
