module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan
   Liu, Hongying Liu, "Learned Interpretable Residual Extragradient ISTA for Sparse Coding",
   arXiv:2106.11970 (v1), https://arxiv.org/abs/2106.11970. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11970.ThresholdSchedule

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear Convergence Analysis for ELISTA (`Theorem 1`)

Proves the one-step $\ell_1$ contraction bounds, small-sparsity / small-coherence uniform
contraction threshold, main linear convergence theorem (`Theorem 1`,
`ELISTA_ICMLworkshop.tex:392`, `Eq. (8)`), schedule-existence specialization, and
strict-inequality refinement for Extragradient-Based LISTA (`ELISTA`) of
Kong–Sun–Shang–Liu–Liu (`arXiv:2106.11970v1`) under standard Lean axioms. This module uses a
non-`@[expose]` `public section` with explicit `_def` unfolding lemmas.

## Main declarations

* `Papers.arxiv_2106_11970.elistaHalfStepRate`,
  `Papers.arxiv_2106_11970.elistaFullStepRate`: explicit half-step and full-step $\ell_1$
  contraction factors for an ELISTA layer with false-positive budgets $k_1, k_2$.
* `Papers.arxiv_2106_11970.elistaMidStep_l1_error_le`,
  `Papers.arxiv_2106_11970.elistaStep_l1_error_le`: one-half-step and one-full-step $\ell_1$
  error contraction inequalities under unit-diagonal quasi-inverse weights and off-diagonal
  coherence bounds.
* `Papers.arxiv_2106_11970.elistaFullStepRate_lt_one_of_small_coherence`: uniform contraction
  bound $\rho \le (1 + \eta_0) / 2 < 1$ when $|1 - \alpha_2(1 - \alpha_1)| \le \eta_0 < 1$ and
  $s \cdot \mu$ is sufficiently small.
* `Papers.arxiv_2106_11970.elista_linear_convergence`: main linear convergence theorem
  (`Theorem 1`, `ELISTA_ICMLworkshop.tex:392`) establishing a trajectory-wide rate sequence
  `cSeq` and uniform negative rate bound $c_{\max} \le \log((1 + \eta_0)/2) < 0$ such that
  $c_i^* \le c_{\max} < 0$ for all $i \in \mathbb{N}$ and, for every depth $t \ge 1$, there exist
  uniform false-positive bounds $0 < k_t, k_{t+\frac{1}{2}} < s$ across all
  $x^* \in \mathcal{X}(B, s)$ with $c = \max_{0 \le i < t} c_i^* \le c_{\max} < 0$ and
  $\|x^t - x^*\|_2 \le s B \exp\bigl(\sum_{i=0}^{t-1} c_i^*\bigr) \le s B \exp(c t)
  \le s B \exp(c_{\max} t)$ under `IsElistaThresholdSchedule` and
  `Matrix.generalizedMutualCoherence`.
* `Papers.arxiv_2106_11970.elista_linear_convergence_exists_schedule`: existential specialization
  constructing trajectory-wide `θ₁, θ₂, k₁, k₂, cSeq, cMax` via `exists_elistaThresholdSchedule`
  for any `2 ≤ s`, yielding linear convergence simultaneously for all `t ≥ 1`.
* `Papers.arxiv_2106_11970.elista_linear_convergence_tied`: tied-weight specialization for a
  layer-invariant optimal quasi-inverse weight matrix $W \in \mathcal{W}(A)$, yielding a single
  schedule and uniform negative rate bound for all `t ≥ 1`.
* `Papers.arxiv_2106_11970.elista_linear_convergence_of_unit_cols`: unit-column dictionary
  specialization obtaining $W \in \mathcal{W}(A)$ via `Matrix.nonempty_optimalCoherenceWeights`
  together with a trajectory-wide schedule and uniform negative rate bound for all `t ≥ 1`.
* `Papers.arxiv_2106_11970.elista_exp_sum_lt_exp_mul`: strict-inequality refinement
  `< s B \exp(c t)` when $0 < B$, $1 \le s$, and $c_i^* < c$ for some $i < t$.
* `Papers.arxiv_2106_11970.elista_linear_convergence_tendsto_zero`: genuine geometric $\ell_2$
  convergence `‖x^t - x^*‖_2 → 0` as `t → ∞` deduced from `elista_linear_convergence`.

## Source correspondence

Corresponds to `ELISTA_ICMLworkshop.tex` (`arXiv:2106.11970v1`):
* `Assumption 1` & `Eq. (7)`: `elistaMidStep_l1_error_le`, `elistaStep_l1_error_le`.
* `Theorem 1`, `Eq. (7)` & `Eq. (8)`: `elistaFullStepRate_lt_one_of_small_coherence`,
  `elista_linear_convergence`, `elista_linear_convergence_exists_schedule`,
  `elista_linear_convergence_tied`, `elista_linear_convergence_of_unit_cols`,
  `elista_exp_sum_lt_exp_mul`, `elista_linear_convergence_tendsto_zero`.
* See `README.md` (`## Formalization Notes`) for the diagonal contraction condition and
  non-strict vs. strict inequality refinement in `Eq. (8)` (`ELISTA_ICMLworkshop.tex:410`).
-/

public section

noncomputable section

open Matrix Optimization

namespace Papers.arxiv_2106_11970

/-! ### 1. Contraction rate definitions and one-step $\ell_1$ bounds -/

section OneStepContraction

/-- Half-step $\ell_1$ error contraction factor $\rho_1(\alpha_1, \omega_1, \mu, s, k_1) =
|1 - \alpha_1| + (s + k_1) |\alpha_1| \mu (1 + \omega_1)$. -/
@[nolint defsWithUnderscore]
def elistaHalfStepRate (α₁ ω₁ μ : ℝ) (s k₁ : ℕ) : ℝ :=
  |1 - α₁| + ((s + k₁ : ℕ) : ℝ) * |α₁| * μ * (1 + ω₁)

/-- Definitional unfolding of `elistaHalfStepRate`. -/
lemma elistaHalfStepRate_def (α₁ ω₁ μ : ℝ) (s k₁ : ℕ) :
    elistaHalfStepRate α₁ ω₁ μ s k₁ =
      |1 - α₁| + ((s + k₁ : ℕ) : ℝ) * |α₁| * μ * (1 + ω₁) := by rfl

/-- `elistaHalfStepRate` is nonnegative whenever `0 ≤ ω₁` and `0 ≤ μ`. -/
lemma elistaHalfStepRate_nonneg (α₁ : ℝ) {ω₁ μ : ℝ} (hω₁ : 0 ≤ ω₁) (hμ : 0 ≤ μ) (s k₁ : ℕ) :
    0 ≤ elistaHalfStepRate α₁ ω₁ μ s k₁ := by
  rw [elistaHalfStepRate_def]
  have h1 : 0 ≤ ((s + k₁ : ℕ) : ℝ) * |α₁| * μ * (1 + ω₁) := by positivity
  linarith [abs_nonneg (1 - α₁)]

/-- Full-step $\ell_1$ error contraction factor for an ELISTA layer:
$\rho(\alpha_1, \alpha_2, \omega_1, \omega_2, \mu, s, k_1, k_2) =
|1 - \alpha_2(1 - \alpha_1)| + (s + k_2)|\alpha_2|\mu\bigl(|\alpha_1|(1 + \omega_1) +
(1 + \omega_2)\rho_1\bigr)$. -/
@[nolint defsWithUnderscore]
def elistaFullStepRate (α₁ α₂ ω₁ ω₂ μ : ℝ) (s k₁ k₂ : ℕ) : ℝ :=
  |1 - α₂ * (1 - α₁)| +
    ((s + k₂ : ℕ) : ℝ) * |α₂| * μ *
      (|α₁| * (1 + ω₁) + (1 + ω₂) * elistaHalfStepRate α₁ ω₁ μ s k₁)

/-- Definitional unfolding of `elistaFullStepRate`. -/
lemma elistaFullStepRate_def (α₁ α₂ ω₁ ω₂ μ : ℝ) (s k₁ k₂ : ℕ) :
    elistaFullStepRate α₁ α₂ ω₁ ω₂ μ s k₁ k₂ =
      |1 - α₂ * (1 - α₁)| +
        ((s + k₂ : ℕ) : ℝ) * |α₂| * μ *
          (|α₁| * (1 + ω₁) + (1 + ω₂) * elistaHalfStepRate α₁ ω₁ μ s k₁) := by rfl

/-- `elistaFullStepRate` is nonnegative whenever `0 ≤ ω₁`, `0 ≤ ω₂`, and `0 ≤ μ`. -/
lemma elistaFullStepRate_nonneg (α₁ α₂ : ℝ) {ω₁ ω₂ μ : ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hμ : 0 ≤ μ) (s k₁ k₂ : ℕ) :
    0 ≤ elistaFullStepRate α₁ α₂ ω₁ ω₂ μ s k₁ k₂ := by
  rw [elistaFullStepRate_def]
  have hρ₁ : 0 ≤ elistaHalfStepRate α₁ ω₁ μ s k₁ := elistaHalfStepRate_nonneg α₁ hω₁ hμ s k₁
  have h2 : 0 ≤ ((s + k₂ : ℕ) : ℝ) * |α₂| * μ *
      (|α₁| * (1 + ω₁) + (1 + ω₂) * elistaHalfStepRate α₁ ω₁ μ s k₁) := by positivity
  linarith [abs_nonneg (1 - α₂ * (1 - α₁))]

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma sum_abs_eq_filter_union (y xStar : n → ℝ)
    [DecidablePred fun i : n ↦ y i ≠ 0 ∨ xStar i ≠ 0] :
    ∑ i : n, |y i - xStar i| =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ y i ≠ 0 ∨ xStar i ≠ 0), |y i - xStar i| := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : ¬ (y i ≠ 0 ∨ xStar i ≠ 0) :=
    fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  push Not at hnot
  simp [hnot.1, hnot.2]

/-- One-half-step $\ell_1$ contraction estimate for `elistaMidStep`:
under unit-diagonal quasi-inverse `W`, coherence bound `(W * A).offDiagMax ≤ μ`, false-positive
bound `falsePositiveCard xMid xStar ≤ k₁`, and threshold `0 ≤ θ₁ ≤ α₁ * ω₁ * μ * E`, we have
$\|x^{t+\frac{1}{2}} - x^*\|_1 \le \rho_1(\alpha_1, \omega_1, \mu, s, k_1) E$. -/
theorem elistaMidStep_l1_error_le {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) {μ : ℝ} (hμ : 0 ≤ μ) (hoff : (W * A).offDiagMax ≤ μ)
    {α₁ ω₁ E B : ℝ} (hα₁ : 0 ≤ α₁) (hω₁ : 0 ≤ ω₁) (hE : 0 ≤ E)
    {s k₁ : ℕ} {xStar x : n → ℝ} (hxStar : xStar ∈ boundedSparseSet B s)
    (hx : ∑ i : n, |x i - xStar i| ≤ E)
    {θ₁ : ℝ} (hθ₁_nonneg : 0 ≤ θ₁) (hθ₁_le : θ₁ ≤ α₁ * ω₁ * μ * E)
    (hfp₁ : falsePositiveCard
      (elistaMidStep A W α₁ θ₁ (noiselessObservation A xStar) x) xStar ≤ k₁) :
    ∑ i : n, |elistaMidStep A W α₁ θ₁ (noiselessObservation A xStar) x i - xStar i| ≤
      elistaHalfStepRate α₁ ω₁ μ s k₁ * E := by
  classical
  let xMid : n → ℝ := elistaMidStep A W α₁ θ₁ (noiselessObservation A xStar) x
  let u : n → ℝ := x - (α₁ • W).mulVec (A.mulVec x - noiselessObservation A xStar)
  let S₁ : Finset n := Finset.univ.filter fun i : n ↦ xMid i ≠ 0 ∨ xStar i ≠ 0
  have hS₁_card : (S₁.card : ℝ) ≤ ((s + k₁ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_support_union_le hxStar hfp₁)
  have hu_sub : ∀ i : n, u i - xStar i =
      (x i - xStar i) - α₁ * ((W * A).mulVec (x - xStar) i) := by
    intro i
    dsimp only [u]
    rw [noiselessObservation_def, Pi.sub_apply, ← Matrix.mulVec_sub, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  have hcoord : ∀ i ∈ S₁, |xMid i - xStar i| ≤
      θ₁ + |(x i - xStar i) - α₁ * ((W * A).mulVec (x - xStar) i)| := by
    intro i _
    have h1 := abs_add_le (xMid i - u i) (u i - xStar i)
    rw [sub_add_sub_cancel, hu_sub i] at h1
    have h2 : |xMid i - u i| ≤ θ₁ := by
      simpa [xMid, elistaMidStep_def, u] using abs_scalarSoftThreshold_apply_sub_le hθ₁_nonneg u i
    linarith
  rw [sum_abs_eq_filter_union xMid xStar]
  calc
    ∑ i ∈ S₁, |xMid i - xStar i|
      ≤ ∑ i ∈ S₁, (θ₁ + |(x i - xStar i) - α₁ * ((W * A).mulVec (x - xStar) i)|) :=
        Finset.sum_le_sum hcoord
    _ = (S₁.card : ℝ) * θ₁ +
          ∑ i ∈ S₁, |(x i - xStar i) - α₁ * ((W * A).mulVec (x - xStar) i)| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S₁.card : ℝ) * θ₁ +
          (|1 - α₁| + |α₁| * μ * (S₁.card : ℝ)) * ∑ j : n, |x j - xStar j| := by
        gcongr
        exact Matrix.sum_abs_sub_smul_mulVec_le hdiag hμ hoff α₁ (x - xStar) S₁
    _ ≤ ((s + k₁ : ℕ) : ℝ) * (α₁ * ω₁ * μ * E) +
          (|1 - α₁| + |α₁| * μ * ((s + k₁ : ℕ) : ℝ)) * E := by
        have hterm1 : (S₁.card : ℝ) * θ₁ ≤ ((s + k₁ : ℕ) : ℝ) * (α₁ * ω₁ * μ * E) :=
          (mul_le_mul_of_nonneg_left hθ₁_le (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hS₁_card
              (mul_nonneg (mul_nonneg (mul_nonneg hα₁ hω₁) hμ) hE))
        have hcoeff_nn : 0 ≤ |1 - α₁| + |α₁| * μ * (S₁.card : ℝ) := by positivity
        have hterm2 : (|1 - α₁| + |α₁| * μ * (S₁.card : ℝ)) * ∑ j : n, |x j - xStar j| ≤
            (|1 - α₁| + |α₁| * μ * ((s + k₁ : ℕ) : ℝ)) * E :=
          (mul_le_mul_of_nonneg_left hx hcoeff_nn).trans (by gcongr)
        exact add_le_add hterm1 hterm2
    _ = elistaHalfStepRate α₁ ω₁ μ s k₁ * E := by
        rw [elistaHalfStepRate_def, abs_of_nonneg hα₁]
        ring

private lemma mulVec_sub_eq_diag_add_erase [DecidableEq n] {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) (z xStar : n → ℝ) (i : n) :
    (W * A).mulVec (z - xStar) i =
      (z i - xStar i) + ∑ j ∈ Finset.univ.erase i, (W * A) i j * (z j - xStar j) := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    hdiag i, one_mul]
  simp only [Pi.sub_apply]

private lemma fullStep_preActivation_sub_eq [DecidableEq n] {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) (α₁ α₂ : ℝ) (xStar x xMid : n → ℝ) (i : n) :
    let u : n → ℝ := x - (α₁ • W).mulVec (A.mulVec x - noiselessObservation A xStar)
    let v : n → ℝ := x - (α₂ • W).mulVec (A.mulVec xMid - noiselessObservation A xStar)
    v i - xStar i =
      (1 - α₂ * (1 - α₁)) * (x i - xStar i) - α₂ * (xMid i - u i) +
        α₂ * α₁ * ∑ j ∈ Finset.univ.erase i, (W * A) i j * (x j - xStar j) -
        α₂ * ∑ j ∈ Finset.univ.erase i, (W * A) i j * (xMid j - xStar j) := by
  intro u v
  have hu : u i - xStar i = (1 - α₁) * (x i - xStar i) -
      α₁ * ∑ j ∈ Finset.univ.erase i, (W * A) i j * (x j - xStar j) := by
    dsimp only [u]
    rw [noiselessObservation_def, Pi.sub_apply, ← Matrix.mulVec_sub, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_sub_eq_diag_add_erase hdiag]
    ring
  have hv : v i - xStar i = (x i - xStar i) - α₂ * (xMid i - xStar i) -
      α₂ * ∑ j ∈ Finset.univ.erase i, (W * A) i j * (xMid j - xStar j) := by
    dsimp only [v]
    rw [noiselessObservation_def, Pi.sub_apply, ← Matrix.mulVec_sub, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_sub_eq_diag_add_erase hdiag]
    ring
  have hmid_split : xMid i - xStar i = (xMid i - u i) + (u i - xStar i) := by ring
  rw [hv, hmid_split, hu]
  ring

private lemma abs_erase_sum_mulVec_le [DecidableEq n] (M : Matrix n n ℝ) {μ : ℝ}
    (hoff : M.offDiagMax ≤ μ) (z : n → ℝ) (i : n) :
    |∑ j ∈ Finset.univ.erase i, M i j * z j| ≤ μ * ∑ j ∈ Finset.univ.erase i, |z j| := by
  calc
    |∑ j ∈ Finset.univ.erase i, M i j * z j|
      ≤ ∑ j ∈ Finset.univ.erase i, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, μ * |z j| := by
        gcongr with j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_apply_le_offDiagMax M (Finset.ne_of_mem_erase hj).symm).trans hoff)
          (abs_nonneg _)
    _ = μ * ∑ j ∈ Finset.univ.erase i, |z j| := by rw [← Finset.mul_sum]

private lemma sum_erase_abs_sub_le [DecidableEq n] (S : Finset n) {y xStar : n → ℝ} {E : ℝ}
    (hy : ∑ j : n, |y j - xStar j| ≤ E) :
    ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |y j - xStar j| ≤ (S.card : ℝ) * E := by
  calc
    ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |y j - xStar j|
      ≤ ∑ _i ∈ S, ∑ j : n, |y j - xStar j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset i Finset.univ) fun _ _ _ ↦ abs_nonneg _
    _ = (S.card : ℝ) * ∑ j : n, |y j - xStar j| := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * E := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)

private theorem elistaStep_l1_error_le_of_theta {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) {μ : ℝ} (hμ : 0 ≤ μ) (hoff : (W * A).offDiagMax ≤ μ)
    {α₁ α₂ E E_mid B : ℝ} {s k₂ : ℕ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {xStar x : n → ℝ} (hxStar : xStar ∈ boundedSparseSet B s)
    (hx : ∑ i : n, |x i - xStar i| ≤ E)
    {θ₁ θ₂ : ℝ} (hθ₁_nonneg : 0 ≤ θ₁) (hθ₂_nonneg : 0 ≤ θ₂)
    (hxMid : ∑ i : n,
      |elistaMidStep A W α₁ θ₁ (noiselessObservation A xStar) x i - xStar i| ≤ E_mid)
    (hfp₂ : falsePositiveCard
      (elistaStep A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x) xStar ≤ k₂) :
    ∑ i : n, |elistaStep A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x i - xStar i| ≤
      ((s + k₂ : ℕ) : ℝ) * (θ₂ + α₂ * θ₁) + |1 - α₂ * (1 - α₁)| * E +
        ((s + k₂ : ℕ) : ℝ) * α₂ * α₁ * μ * E + ((s + k₂ : ℕ) : ℝ) * α₂ * μ * E_mid := by
  classical
  let xMid : n → ℝ := elistaMidStep A W α₁ θ₁ (noiselessObservation A xStar) x
  let xNext : n → ℝ := elistaStep A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x
  let u : n → ℝ := x - (α₁ • W).mulVec (A.mulVec x - noiselessObservation A xStar)
  let v : n → ℝ := x - (α₂ • W).mulVec (A.mulVec xMid - noiselessObservation A xStar)
  let S₂ : Finset n := Finset.univ.filter fun i : n ↦ xNext i ≠ 0 ∨ xStar i ≠ 0
  have hS₂_card : (S₂.card : ℝ) ≤ ((s + k₂ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_support_union_le hxStar hfp₂)
  have hcoord : ∀ i ∈ S₂, |xNext i - xStar i| ≤
      θ₂ + α₂ * θ₁ + |1 - α₂ * (1 - α₁)| * |x i - xStar i| +
        α₂ * α₁ * μ * ∑ j ∈ Finset.univ.erase i, |x j - xStar j| +
        α₂ * μ * ∑ j ∈ Finset.univ.erase i, |xMid j - xStar j| := by
    intro i _
    have hst2 : |xNext i - v i| ≤ θ₂ := by
      simpa [xNext, elistaStep_def, xMid, v] using
        abs_scalarSoftThreshold_apply_sub_le hθ₂_nonneg v i
    have hst1 : |xMid i - u i| ≤ θ₁ := by
      simpa [xMid, elistaMidStep_def, u] using
        abs_scalarSoftThreshold_apply_sub_le hθ₁_nonneg u i
    have htri1 := abs_add_le (xNext i - v i) (v i - xStar i)
    rw [sub_add_sub_cancel, fullStep_preActivation_sub_eq hdiag α₁ α₂ xStar x xMid i] at htri1
    set a := (1 - α₂ * (1 - α₁)) * (x i - xStar i)
    set b := α₂ * (xMid i - u i)
    set c := α₂ * α₁ * ∑ j ∈ Finset.univ.erase i, (W * A) i j * (x j - xStar j)
    set d := α₂ * ∑ j ∈ Finset.univ.erase i, (W * A) i j * (xMid j - xStar j)
    have ha : |a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
      linarith [abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
    have ha_eq : |a| = |1 - α₂ * (1 - α₁)| * |x i - xStar i| := abs_mul _ _
    have hb_le : |b| ≤ α₂ * θ₁ := by
      rw [abs_mul, abs_of_nonneg hα₂]
      exact mul_le_mul_of_nonneg_left hst1 hα₂
    have hc_le : |c| ≤ α₂ * α₁ * μ * ∑ j ∈ Finset.univ.erase i, |x j - xStar j| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα₂, abs_of_nonneg hα₁]
      simpa [Pi.sub_apply, mul_assoc] using
        mul_le_mul_of_nonneg_left (abs_erase_sum_mulVec_le (W * A) hoff (x - xStar) i)
          (mul_nonneg hα₂ hα₁)
    have hd_le : |d| ≤ α₂ * μ * ∑ j ∈ Finset.univ.erase i, |xMid j - xStar j| := by
      rw [abs_mul, abs_of_nonneg hα₂]
      simpa [Pi.sub_apply, mul_assoc] using
        mul_le_mul_of_nonneg_left (abs_erase_sum_mulVec_le (W * A) hoff (xMid - xStar) i) hα₂
    linarith [ha_eq]
  rw [sum_abs_eq_filter_union xNext xStar]
  have hdiag_S₂ : ∑ i ∈ S₂, |x i - xStar i| ≤ E :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₂)
      fun _ _ _ ↦ abs_nonneg _).trans hx
  have hoff_x := (sum_erase_abs_sub_le S₂ hx).trans
    (mul_le_mul_of_nonneg_right hS₂_card ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hx))
  have hoff_mid := (sum_erase_abs_sub_le S₂ hxMid).trans
    (mul_le_mul_of_nonneg_right hS₂_card ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hxMid))
  have hθ_nn : 0 ≤ θ₂ + α₂ * θ₁ := by positivity
  calc
    ∑ i ∈ S₂, |xNext i - xStar i|
      ≤ ∑ i ∈ S₂, (θ₂ + α₂ * θ₁ + |1 - α₂ * (1 - α₁)| * |x i - xStar i| +
          α₂ * α₁ * μ * ∑ j ∈ Finset.univ.erase i, |x j - xStar j| +
          α₂ * μ * ∑ j ∈ Finset.univ.erase i, |xMid j - xStar j|) :=
        Finset.sum_le_sum hcoord
    _ = (S₂.card : ℝ) * (θ₂ + α₂ * θ₁) +
          |1 - α₂ * (1 - α₁)| * ∑ i ∈ S₂, |x i - xStar i| +
          α₂ * α₁ * μ * ∑ i ∈ S₂, ∑ j ∈ Finset.univ.erase i, |x j - xStar j| +
          α₂ * μ * ∑ i ∈ S₂, ∑ j ∈ Finset.univ.erase i, |xMid j - xStar j| := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ ((s + k₂ : ℕ) : ℝ) * (θ₂ + α₂ * θ₁) + |1 - α₂ * (1 - α₁)| * E +
          ((s + k₂ : ℕ) : ℝ) * α₂ * α₁ * μ * E + ((s + k₂ : ℕ) : ℝ) * α₂ * μ * E_mid := by
        have ht1 := mul_le_mul_of_nonneg_right hS₂_card hθ_nn
        have ht2 := mul_le_mul_of_nonneg_left hdiag_S₂ (abs_nonneg (1 - α₂ * (1 - α₁)))
        have ht3 := mul_le_mul_of_nonneg_left hoff_x (by positivity : 0 ≤ α₂ * α₁ * μ)
        have ht4 := mul_le_mul_of_nonneg_left hoff_mid (by positivity : 0 ≤ α₂ * μ)
        linarith

/-- One-full-step $\ell_1$ contraction estimate for `elistaStep`:
under unit-diagonal quasi-inverse `W`, coherence bound `(W * A).offDiagMax ≤ μ`, false-positive
budgets `k₁, k₂`, and thresholds `θ₁ = α₁ * ω₁ * μ * E`, `θ₂ = α₂ * ω₂ * μ * E_mid` with
`0 ≤ E_mid ≤ elistaHalfStepRate α₁ ω₁ μ s k₁ * E`, we have
$\|x^{t+1} - x^*\|_1 \le \rho(\alpha_1, \alpha_2, \omega_1, \omega_2, \mu, s, k_1, k_2) E$. -/
theorem elistaStep_l1_error_le {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) {μ : ℝ} (hμ : 0 ≤ μ) (hoff : (W * A).offDiagMax ≤ μ)
    {α₁ α₂ ω₁ ω₂ E E_mid B : ℝ} {s k₁ k₂ : ℕ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (hE : 0 ≤ E) (hE_mid0 : 0 ≤ E_mid)
    (hE_mid : E_mid ≤ elistaHalfStepRate α₁ ω₁ μ s k₁ * E)
    {xStar x : n → ℝ} (hxStar : xStar ∈ boundedSparseSet B s)
    (hx : ∑ i : n, |x i - xStar i| ≤ E)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ = α₁ * ω₁ * μ * E) (hθ₂ : θ₂ = α₂ * ω₂ * μ * E_mid)
    (hfp₁ : falsePositiveCard
      (elistaMidStep A W α₁ θ₁ (noiselessObservation A xStar) x) xStar ≤ k₁)
    (hfp₂ : falsePositiveCard
      (elistaStep A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x) xStar ≤ k₂) :
    ∑ i : n, |elistaStep A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x i - xStar i| ≤
      elistaFullStepRate α₁ α₂ ω₁ ω₂ μ s k₁ k₂ * E := by
  let ρ₁ : ℝ := elistaHalfStepRate α₁ ω₁ μ s k₁
  have hθ₁_nonneg : 0 ≤ θ₁ := by rw [hθ₁]; positivity
  have hθ₂_nonneg : 0 ≤ θ₂ := by rw [hθ₂]; positivity
  have hxMid_l1 := elistaMidStep_l1_error_le hdiag hμ hoff hα₁ hω₁ hE hxStar hx
    hθ₁_nonneg hθ₁.le hfp₁
  have hbase := elistaStep_l1_error_le_of_theta hdiag hμ hoff hα₁ hα₂ hxStar hx
    hθ₁_nonneg hθ₂_nonneg hxMid_l1 hfp₂
  have hθ₂_le : θ₂ ≤ α₂ * ω₂ * μ * (ρ₁ * E) := by
    rw [hθ₂]; exact mul_le_mul_of_nonneg_left hE_mid (by positivity)
  have hρ₁_nonneg : 0 ≤ ρ₁ := elistaHalfStepRate_nonneg α₁ hω₁ hμ s k₁
  have ht1 : ((s + k₂ : ℕ) : ℝ) * (θ₂ + α₂ * θ₁) ≤
      ((s + k₂ : ℕ) : ℝ) * (α₂ * ω₂ * μ * (ρ₁ * E) + α₂ * (α₁ * ω₁ * μ * E)) := by
    gcongr; rw [hθ₁]
  have ht4 : ((s + k₂ : ℕ) : ℝ) * α₂ * μ * E_mid ≤
      ((s + k₂ : ℕ) : ℝ) * α₂ * μ * (ρ₁ * E) := by gcongr
  rw [elistaFullStepRate_def, abs_of_nonneg hα₁, abs_of_nonneg hα₂]
  linarith

private theorem elistaStep_l1_error_le_of_schedule_bounds {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) {μ : ℝ} (hμ : 0 ≤ μ) (hoff : (W * A).offDiagMax ≤ μ)
    {α₁ α₂ E E_mid B : ℝ} {s k₁ k₂ : ℕ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hE_mid : E_mid ≤ elistaHalfStepRate α₁ 1 μ s k₁ * E)
    {xStar x : n → ℝ} (hxStar : xStar ∈ boundedSparseSet B s)
    (hx : ∑ i : n, |x i - xStar i| ≤ E)
    {θ₁ θ₂ : ℝ} (hθ₁_nonneg : 0 ≤ θ₁) (hθ₁_le : θ₁ ≤ α₁ * μ * E)
    (hθ₂_nonneg : 0 ≤ θ₂) (hθ₂_le : θ₂ ≤ α₂ * μ * (α₁ * E + E_mid))
    (hxMid : ∑ i : n,
      |elistaMidStep A W α₁ θ₁ (noiselessObservation A xStar) x i - xStar i| ≤ E_mid)
    (hfp₂ : falsePositiveCard
      (elistaStep A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x) xStar ≤ k₂) :
    ∑ i : n, |elistaStep A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x i - xStar i| ≤
      (|1 - α₂ * (1 - α₁)| +
        ((s + k₂ : ℕ) : ℝ) * α₂ * μ *
          (3 * α₁ + 2 * elistaHalfStepRate α₁ 1 μ s k₁)) * E := by
  have hbase := elistaStep_l1_error_le_of_theta hdiag hμ hoff hα₁ hα₂ hxStar hx
    hθ₁_nonneg hθ₂_nonneg hxMid hfp₂
  have hθ_sum : θ₂ + α₂ * θ₁ ≤ α₂ * μ * (2 * α₁ * E + E_mid) := by
    linarith [mul_le_mul_of_nonneg_left hθ₁_le hα₂]
  have ht1 := mul_le_mul_of_nonneg_left hθ_sum (Nat.cast_nonneg (s + k₂))
  have ht2 := mul_le_mul_of_nonneg_left hE_mid
    (by positivity : 0 ≤ ((s + k₂ : ℕ) : ℝ) * α₂ * μ * 2)
  linarith

end OneStepContraction

/-! ### 2. Small-coherence contraction and `Theorem 1` (`ELISTA_ICMLworkshop.tex:392`) -/

section LinearConvergence

/-- Explicit small-sparsity / small-coherence contraction bound: whenever
`|1 - α₂ * (1 - α₁)| ≤ η₀ < 1`, `0 ≤ α₁ ≤ M₁`, `0 ≤ α₂ ≤ M₂`, `0 ≤ ω₁ ≤ 1`, `0 ≤ ω₂ ≤ 1`,
`k₁ ≤ s`, `k₂ ≤ s`, and `2 * (s : ℝ) * μ` is below the explicit threshold, the full-step rate
`elistaFullStepRate` is bounded by `(1 + η₀) / 2 < 1`. -/
theorem elistaFullStepRate_lt_one_of_small_coherence
    {α₁ α₂ ω₁ ω₂ μ M₁ M₂ η₀ : ℝ} {s k₁ k₂ : ℕ}
    (hα₁0 : 0 ≤ α₁) (hα₁M : α₁ ≤ M₁)
    (hα₂0 : 0 ≤ α₂) (hα₂M : α₂ ≤ M₂)
    (hω₁0 : 0 ≤ ω₁) (hω₁1 : ω₁ ≤ 1)
    (hω₂0 : 0 ≤ ω₂) (hω₂1 : ω₂ ≤ 1)
    (hμ : 0 ≤ μ) (hk₁ : k₁ ≤ s) (hk₂ : k₂ ≤ s)
    (hdiag : |1 - α₂ * (1 - α₁)| ≤ η₀)
    (hsmall₁ : ((2 * s : ℕ) : ℝ) * μ * (2 * M₁) ≤ 1)
    (hsmall₂ : ((2 * s : ℕ) : ℝ) * μ * (M₂ * (4 + 4 * M₁)) ≤ (1 - η₀) / 2) :
    elistaFullStepRate α₁ α₂ ω₁ ω₂ μ s k₁ k₂ ≤ (1 + η₀) / 2 := by
  have hM₁ : 0 ≤ M₁ := hα₁0.trans hα₁M
  have hM₂ : 0 ≤ M₂ := hα₂0.trans hα₂M
  have hsk₁ : ((s + k₁ : ℕ) : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by
    exact_mod_cast (by omega : s + k₁ ≤ 2 * s)
  have hsk₂ : ((s + k₂ : ℕ) : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by
    exact_mod_cast (by omega : s + k₂ ≤ 2 * s)
  have h1α₁ : |1 - α₁| ≤ 1 + M₁ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hρ₁ : elistaHalfStepRate α₁ ω₁ μ s k₁ ≤ 2 + M₁ := by
    rw [elistaHalfStepRate_def, abs_of_nonneg hα₁0]
    have hterm : ((s + k₁ : ℕ) : ℝ) * α₁ * μ * (1 + ω₁) ≤ 1 := by
      calc
        ((s + k₁ : ℕ) : ℝ) * α₁ * μ * (1 + ω₁)
          ≤ ((2 * s : ℕ) : ℝ) * M₁ * μ * 2 := by gcongr; linarith
        _ = ((2 * s : ℕ) : ℝ) * μ * (2 * M₁) := by ring
        _ ≤ 1 := hsmall₁
    linarith
  rw [elistaFullStepRate_def, abs_of_nonneg hα₁0, abs_of_nonneg hα₂0]
  have hρ₁_nonneg : 0 ≤ elistaHalfStepRate α₁ ω₁ μ s k₁ :=
    elistaHalfStepRate_nonneg α₁ hω₁0 hμ s k₁
  have htail : ((s + k₂ : ℕ) : ℝ) * α₂ * μ *
      (α₁ * (1 + ω₁) + (1 + ω₂) * elistaHalfStepRate α₁ ω₁ μ s k₁) ≤ (1 - η₀) / 2 := by
    calc
      ((s + k₂ : ℕ) : ℝ) * α₂ * μ *
          (α₁ * (1 + ω₁) + (1 + ω₂) * elistaHalfStepRate α₁ ω₁ μ s k₁)
        ≤ ((2 * s : ℕ) : ℝ) * M₂ * μ * (M₁ * 2 + 2 * (2 + M₁)) := by
          gcongr <;> linarith
      _ = ((2 * s : ℕ) : ℝ) * μ * (M₂ * (4 + 4 * M₁)) := by ring
      _ ≤ (1 - η₀) / 2 := hsmall₂
  linarith

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma eq_of_l1Norm_sub_le_zero {y xStar : n → ℝ}
    (h : ∑ j : n, |y j - xStar j| ≤ 0) : y = xStar := by
  have hsum0 : ∑ j : n, |y j - xStar j| = 0 :=
    le_antisymm h (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  ext j
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum0 j (Finset.mem_univ j)))

private lemma falsePositiveCard_le_of_zero_imp {y z xStar : n → ℝ}
    (h : ∀ i : n, xStar i = 0 → y i = 0 → z i = 0) :
    falsePositiveCard z xStar ≤ falsePositiveCard y xStar := by
  classical
  rw [falsePositiveCard_def, falsePositiveCard_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rcases (Finset.mem_filter.mp hi).2 with ⟨hzi, hxs0⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hyi ↦ hzi (h i hxs0 hyi), hxs0⟩

private lemma falsePositiveCard_self (xStar : n → ℝ) :
    falsePositiveCard xStar xStar = 0 := by
  classical
  rw [falsePositiveCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨h1, h2⟩
  exact h1 h2

private lemma mulVec_eq_self_of_generalizedMutualCoherence_eq_zero
    {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hW : W ∈ A.optimalCoherenceWeights)
    (hμ0 : A.generalizedMutualCoherence = 0) (v : n → ℝ) (i : n) :
    (W * A).mulVec v i = v i := by
  classical
  have hbound := Matrix.abs_sub_smul_mulVec_apply_le hW.1 (le_of_eq hW.2) 1 v i
  rw [hμ0] at hbound
  simp only [sub_self, abs_zero, zero_mul, zero_add, abs_one, one_mul, mul_zero] at hbound
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hbound)).symm

private lemma elistaMidSeq_apply_of_mu_zero {A : Matrix m n ℝ} {W : ℕ → Matrix n m ℝ}
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} {r : ℕ} (hW : W r ∈ A.optimalCoherenceWeights)
    (hμ0 : A.generalizedMutualCoherence = 0) (hθ₁ : θ₁ r = 0) (xStar : n → ℝ) (i : n) :
    let x := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r
    elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r i =
      x i - α₁ r * (x i - xStar i) := by
  intro x
  rw [elistaMidSeq_eq_softThreshold_preAct, hθ₁, scalarSoftThreshold_zero_left,
    elistaMidPreAct_def]
  change x i - ((α₁ r • W r).mulVec (A.mulVec x - noiselessObservation A xStar)) i =
    x i - α₁ r * (x i - xStar i)
  rw [noiselessObservation_def, ← Matrix.mulVec_sub, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_eq_self_of_generalizedMutualCoherence_eq_zero hW hμ0, Pi.sub_apply]

private lemma elistaMidSeq_fp_le {A : Matrix m n ℝ} {W : ℕ → Matrix n m ℝ}
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {s : ℕ} {k₁ : ℕ → ℕ} {r : ℕ}
    (hW : W r ∈ A.optimalCoherenceWeights) (hα₁ : 0 < α₁ r)
    (hθ₁_eq : θ₁ r =
      α₁ r * glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s 0 r (k₁ r) *
        A.generalizedMutualCoherence *
        supErrorL1 B s (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r))
    (hbdd_x : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r j - xStar j| ≤ M)
    (hfp_x : ∀ xStar ∈ boundedSparseSet B s,
      falsePositiveCard
        (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r) xStar ≤ k₁ r) :
    0 ≤ θ₁ r ∧
      θ₁ r ≤ α₁ r * 1 * A.generalizedMutualCoherence *
        supErrorL1 B s (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r) ∧
      ∀ xStar ∈ boundedSparseSet B s,
        falsePositiveCard
          (elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r) xStar ≤ k₁ r := by
  let μ : ℝ := A.generalizedMutualCoherence
  let E_r : ℝ :=
    supErrorL1 B s (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r)
  let scale₁ : ℝ := glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s 0 r (k₁ r)
  have hμ : 0 ≤ μ := Matrix.generalizedMutualCoherence_nonneg A
  have hEr : 0 ≤ E_r := supErrorL1_nonneg B s _
  have hscale₁_nn : 0 ≤ scale₁ := glistaHalfStepScaling_nonneg A W α₁ α₂ θ₁ θ₂ B s 0 r (k₁ r)
  have hscale₁_le : scale₁ ≤ 1 :=
    glistaHalfStepScaling_le_one_of_fp_le hW hα₁.le le_rfl hbdd_x hfp_x
  have hθ₁_nn : 0 ≤ θ₁ r := by rw [hθ₁_eq]; positivity
  have hθ₁_le : θ₁ r ≤ α₁ r * 1 * μ * E_r := by
    calc
      θ₁ r = α₁ r * scale₁ * μ * E_r := hθ₁_eq
      _ ≤ α₁ r * 1 * μ * E_r := by gcongr
  refine ⟨hθ₁_nn, hθ₁_le, fun xStar hxStar ↦ ?_⟩
  let denom₁ : ℝ := α₁ r * μ * E_r
  rcases lt_or_eq_of_le (by positivity : 0 ≤ denom₁) with hpos | hzero
  · rw [elistaMidSeq_eq_softThreshold_preAct, falsePositiveCard_scalarSoftThreshold_le_iff hθ₁_nn]
    have hbdd_pre := exists_bound_offSupportOrderStat_elistaMidPreAct hB (k := k₁ r) hbdd_x
    have hle := offSupportOrderStat_le_mul_glistaScalingFactor hpos hbdd_pre hxStar
    rwa [← glistaHalfStepScaling_def, ← hθ₁_eq] at hle
  · have hθ₁_zero : θ₁ r = 0 := by
      rw [hθ₁_eq]
      calc α₁ r * scale₁ * μ * E_r = scale₁ * denom₁ := by ring
        _ = 0 := by rw [← hzero, mul_zero]
    rcases (mul_eq_zero.mp hzero.symm).imp_left
        (fun h1 ↦ (mul_eq_zero.mp h1).resolve_left hα₁.ne') with hμ0 | hEr0
    · refine (falsePositiveCard_le_of_zero_imp fun i hxs0 hxi0 ↦ ?_).trans (hfp_x xStar hxStar)
      rw [elistaMidSeq_apply_of_mu_zero hW hμ0 hθ₁_zero xStar i, hxi0, hxs0]
      ring
    · have hx_eq : elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r = xStar :=
        eq_of_l1Norm_sub_le_zero ((l1Norm_sub_le_supErrorL1 hbdd_x hxStar).trans hEr0.le)
      have hmid_eq : elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r = xStar := by
        rw [elistaMidSeq_eq_softThreshold_preAct, hθ₁_zero, scalarSoftThreshold_zero_left,
          elistaMidPreAct_def]
        dsimp only
        rw [hx_eq, noiselessObservation_def, sub_self, Matrix.mulVec_zero, sub_zero]
      rw [hmid_eq, falsePositiveCard_self]
      exact Nat.zero_le _

private lemma elistaSeq_succ_fp_le {A : Matrix m n ℝ} {W : ℕ → Matrix n m ℝ}
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {s : ℕ} {k₁ k₂ : ℕ → ℕ} {r : ℕ}
    (hW : W r ∈ A.optimalCoherenceWeights) (hα₁ : 0 < α₁ r) (hα₂ : 0 < α₂ r)
    (hθ₁_nn : 0 ≤ θ₁ r)
    (hθ₁_eq : θ₁ r =
      α₁ r * glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s 0 r (k₁ r) *
        A.generalizedMutualCoherence *
        supErrorL1 B s (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r))
    (hθ₂_eq : θ₂ r =
      α₂ r * glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s 0 r (k₂ r) *
        A.generalizedMutualCoherence *
        supErrorL1 B s (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r))
    (hbdd_x : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r j - xStar j| ≤ M)
    (hbdd_mid : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r j - xStar j| ≤ M)
    (hfp_x : ∀ xStar ∈ boundedSparseSet B s,
      falsePositiveCard
        (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r) xStar ≤ k₂ r) :
    0 ≤ θ₂ r ∧
      θ₂ r ≤ α₂ r * A.generalizedMutualCoherence *
        (α₁ r * supErrorL1 B s
            (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r) +
          supErrorL1 B s
            (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r)) ∧
      ∀ xStar ∈ boundedSparseSet B s,
        falsePositiveCard
          (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 (r + 1)) xStar ≤ k₂ r := by
  let μ : ℝ := A.generalizedMutualCoherence
  let E_r : ℝ :=
    supErrorL1 B s (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r)
  let E_mid : ℝ :=
    supErrorL1 B s (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r)
  let scale₂ : ℝ := glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s 0 r (k₂ r)
  have hμ : 0 ≤ μ := Matrix.generalizedMutualCoherence_nonneg A
  have hEmid : 0 ≤ E_mid := supErrorL1_nonneg B s _
  have hscale₂_nn : 0 ≤ scale₂ := glistaFullStepScaling_nonneg A W α₁ α₂ θ₁ θ₂ B s 0 r (k₂ r)
  have hθ₂_nn : 0 ≤ θ₂ r := by rw [hθ₂_eq]; positivity
  have hθ₂_le : θ₂ r ≤ α₂ r * μ * (α₁ r * E_r + E_mid) := by
    rw [hθ₂_eq]
    exact elistaFullStep_threshold_le_of_fp_le hW hα₁.le hα₂.le hθ₁_nn hbdd_x hbdd_mid hfp_x
  refine ⟨hθ₂_nn, hθ₂_le, fun xStar hxStar ↦ ?_⟩
  let denom₂ : ℝ := α₂ r * μ * E_mid
  rcases lt_or_eq_of_le (by positivity : 0 ≤ denom₂) with hpos | hzero
  · rw [elistaSeq_succ_eq_softThreshold_preAct,
      falsePositiveCard_scalarSoftThreshold_le_iff hθ₂_nn]
    have hbdd_pre := exists_bound_offSupportOrderStat_elistaFullPreAct hB (k :=
      k₂ r) hbdd_x hbdd_mid
    have hle := offSupportOrderStat_le_mul_glistaScalingFactor hpos hbdd_pre hxStar
    rwa [← glistaFullStepScaling_def, ← hθ₂_eq] at hle
  · have hθ₂_zero : θ₂ r = 0 := by
      rw [hθ₂_eq]
      calc α₂ r * scale₂ * μ * E_mid = scale₂ * denom₂ := by ring
        _ = 0 := by rw [← hzero, mul_zero]
    rcases (mul_eq_zero.mp hzero.symm).imp_left
        (fun h1 ↦ (mul_eq_zero.mp h1).resolve_left hα₂.ne') with hμ0 | hEmid0
    · have hθ₁_zero : θ₁ r = 0 := by dsimp only [μ] at hμ0; rw [hθ₁_eq, hμ0]; ring
      let x : n → ℝ := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r
      let xMid : n → ℝ := elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r
      refine (falsePositiveCard_le_of_zero_imp fun i hxs0 hxi0 ↦ ?_).trans (hfp_x xStar hxStar)
      have hmid_i : xMid i = 0 := by
        dsimp [xMid]
        rw [elistaMidSeq_apply_of_mu_zero hW hμ0 hθ₁_zero xStar i, hxi0, hxs0]
        ring
      rw [elistaSeq_succ_eq_softThreshold_preAct, hθ₂_zero, scalarSoftThreshold_zero_left,
        elistaFullPreAct_def]
      change x i - ((α₂ r • W r).mulVec (A.mulVec xMid - noiselessObservation A xStar)) i = 0
      rw [noiselessObservation_def, ← Matrix.mulVec_sub, Matrix.smul_mulVec,
        Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
        mulVec_eq_self_of_generalizedMutualCoherence_eq_zero hW hμ0, Pi.sub_apply]
      dsimp only [x]
      rw [hxi0, hmid_i, hxs0]
      ring
    · have hmid_eq : elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r = xStar :=
        eq_of_l1Norm_sub_le_zero ((l1Norm_sub_le_supErrorL1 hbdd_mid hxStar).trans hEmid0.le)
      have hnext_eq : elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 (r + 1) =
          elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r := by
        rw [elistaSeq_succ_eq_softThreshold_preAct, hθ₂_zero, scalarSoftThreshold_zero_left,
          elistaFullPreAct_def]
        dsimp only
        rw [hmid_eq, noiselessObservation_def, sub_self, Matrix.mulVec_zero, sub_zero]
      rw [hnext_eq]
      exact hfp_x xStar hxStar

private lemma elista_rhoStep_le {α₁ α₂ μ η₀ : ℝ} {s k₁ k₂ : ℕ}
    (hs : 1 ≤ s)
    (hα₁0 : 0 < α₁) (hα₁_lt : α₁ < 2 / (1 + (2 * (s : ℝ) - 1) * μ))
    (hα₂0 : 0 < α₂) (hα₂_lt : α₂ < 2 / (1 + (2 * (s : ℝ) - 1) * μ))
    (hμ : 0 ≤ μ) (hk₁ : k₁ < s) (hk₂ : k₂ < s)
    (hη₀_nonneg : 0 ≤ η₀) (hdiag : |1 - α₂ * (1 - α₁)| ≤ η₀)
    (hsmall : (s : ℝ) * μ ≤ (1 - η₀) / 80) :
    |1 - α₂ * (1 - α₁)| +
      ((s + k₂ : ℕ) : ℝ) * α₂ * μ * (3 * α₁ + 2 * elistaHalfStepRate α₁ 1 μ s k₁) ≤
      (1 + η₀) / 2 := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h2s1_nn : 0 ≤ 2 * (s : ℝ) - 1 := by linarith
  have h2_div : 2 / (1 + (2 * (s : ℝ) - 1) * μ) ≤ 2 :=
    div_le_self (by norm_num) (by linarith [mul_nonneg h2s1_nn hμ])
  have hα₁2 : α₁ ≤ 2 := hα₁_lt.le.trans h2_div
  have hα₂2 : α₂ ≤ 2 := hα₂_lt.le.trans h2_div
  have hsμ_80 : (s : ℝ) * μ ≤ 1 / 80 := hsmall.trans (by linarith)
  have hsk₁ : ((s + k₁ : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
    exact_mod_cast (by omega : s + k₁ ≤ 2 * s)
  have hsk₂ : ((s + k₂ : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
    exact_mod_cast (by omega : s + k₂ ≤ 2 * s)
  have h1α₁ : |1 - α₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hρ₁_le : elistaHalfStepRate α₁ 1 μ s k₁ ≤ 2 := by
    rw [elistaHalfStepRate_def, abs_of_nonneg hα₁0.le]
    have htwo : (1 + 1 : ℝ) = 2 := by norm_num
    rw [htwo]
    have hmul : ((s + k₁ : ℕ) : ℝ) * α₁ * μ * 2 ≤ (2 * (s : ℝ)) * 2 * μ * 2 := by gcongr
    linarith
  have hρ₁_nn : 0 ≤ elistaHalfStepRate α₁ 1 μ s k₁ :=
    elistaHalfStepRate_nonneg α₁ zero_le_one hμ s k₁
  have hmid_le : 3 * α₁ + 2 * elistaHalfStepRate α₁ 1 μ s k₁ ≤ 10 := by linarith
  have hmid_nn : 0 ≤ 3 * α₁ + 2 * elistaHalfStepRate α₁ 1 μ s k₁ := by positivity
  have htail : ((s + k₂ : ℕ) : ℝ) * α₂ * μ *
      (3 * α₁ + 2 * elistaHalfStepRate α₁ 1 μ s k₁) ≤ (1 - η₀) / 2 := by
    have h1 : ((s + k₂ : ℕ) : ℝ) * α₂ * μ *
        (3 * α₁ + 2 * elistaHalfStepRate α₁ 1 μ s k₁) ≤ (2 * (s : ℝ)) * 2 * μ * 10 := by gcongr
    linarith
  linarith

/-- **Theorem 1 (`ELISTA_ICMLworkshop.tex:392`, Linear Convergence for ELISTA, `Eq. (8)`)**:
Let $W^t \in \mathcal{W}(A)$ be optimal quasi-inverse weights (`Matrix.optimalCoherenceWeights`),
let $(\theta_1^t, \theta_2^t)$ follow the non-circular ELISTA threshold schedule
(`IsElistaThresholdSchedule`) with monotone false-positive budgets $k_2^t \le k_1^{t+1}, k_2^{t+1}$,
and let step sizes $\alpha_1^t, \alpha_2^t \in (0, \frac{2}{1 + (2s-1)\tilde{\mu}(A)})$ satisfy
$|1 - \alpha_2^t(1 - \alpha_1^t)| \le \eta_0 < 1$ and
$s \cdot \tilde{\mu}(A) \le (1 - \eta_0) / 80$.
Then starting from $x^0 = 0$ with $0 \le B$, there exist a trajectory-wide rate sequence
$c_i^*$ ($i \in \mathbb{N}$) and a uniform negative rate bound
$c_{\max} \le \log((1 + \eta_0)/2) < 0$ with $c_i^* \le c_{\max} < 0$ for all
$i \in \mathbb{N}$ such that for every depth $t \ge 1$:
1. There exist uniform false-positive bounds $0 < k_t, k_{t+\frac{1}{2}} < s$ holding
   simultaneously for all $x^* \in \mathcal{X}(B, s)$;
2. With $c = \max_{0 \le i < t} c_i^* \le c_{\max} < 0$, every $x^* \in \mathcal{X}(B, s)$ satisfies
   $$\|x^t - x^*\|_2 \le s B \exp\Bigl(\sum_{i=0}^{t-1} c_i^*\Bigr) \le s B \exp(c t)
   \le s B \exp(c_{\max} t).$$ -/
theorem elista_linear_convergence
    {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} (hW : ∀ t : ℕ, W t ∈ A.optimalCoherenceWeights)
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} {k₁ k₂ : ℕ → ℕ} {B η₀ : ℝ} {s : ℕ}
    (hB : 0 ≤ B)
    (hsched : IsElistaThresholdSchedule A W α₁ α₂ θ₁ θ₂ k₁ k₂ B s 0)
    (hk_mono : ∀ t : ℕ, k₂ t ≤ k₁ (t + 1) ∧ k₂ t ≤ k₂ (t + 1))
    (hα_range : ∀ t : ℕ,
      0 < α₁ t ∧ α₁ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence) ∧
      0 < α₂ t ∧ α₂ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence))
    (hη₀_lt : η₀ < 1)
    (hcontr_diag : ∀ t : ℕ, |1 - α₂ t * (1 - α₁ t)| ≤ η₀)
    (hsmall : (s : ℝ) * A.generalizedMutualCoherence ≤ (1 - η₀) / 80) :
    ∃ (cSeq : ℕ → ℝ) (cMax : ℝ),
      cMax < 0 ∧
      cMax ≤ Real.log ((1 + η₀) / 2) ∧
      (∀ i : ℕ, cSeq i ≤ cMax) ∧
      ∀ (t : ℕ) (ht : 1 ≤ t),
        (∃ kt ktMid : ℕ, 0 < kt ∧ kt < s ∧ 0 < ktMid ∧ ktMid < s ∧
          ∀ xStar ∈ boundedSparseSet B s,
            falsePositiveCard
              (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t) xStar ≤ kt ∧
            falsePositiveCard
              (elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t)
              xStar ≤ ktMid) ∧
        let c := (Finset.range t).sup' ⟨0, Finset.mem_range.mpr ht⟩ cSeq
        c ≤ cMax ∧ c < 0 ∧
        ∀ xStar ∈ boundedSparseSet B s,
          Real.sqrt (∑ j : n,
              (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t j -
                xStar j) ^ 2) ≤ (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ∧
          (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ≤
            (s : ℝ) * B * Real.exp (c * (t : ℝ)) ∧
          (s : ℝ) * B * Real.exp (c * (t : ℝ)) ≤ (s : ℝ) * B * Real.exp (cMax * (t : ℝ)) := by
  rw [isElistaThresholdSchedule_def] at hsched
  have hs1 : 1 ≤ s := by
    have h0 := (hsched.1 0).1
    have h1 := (hsched.1 0).2.1
    omega
  have hη₀_nonneg : 0 ≤ η₀ := (abs_nonneg _).trans (hcontr_diag 0)
  let μ : ℝ := A.generalizedMutualCoherence
  have hμ : 0 ≤ μ := Matrix.generalizedMutualCoherence_nonneg A
  let η : ℝ := (1 + η₀) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_lt : η < 1 := by dsimp [η]; linarith
  let ρStep : ℕ → ℝ := fun r ↦
    |1 - α₂ r * (1 - α₁ r)| +
      ((s + k₂ r : ℕ) : ℝ) * α₂ r * μ *
        (3 * α₁ r + 2 * elistaHalfStepRate (α₁ r) 1 μ s (k₁ r))
  let ρEff : ℕ → ℝ := fun r ↦ max (ρStep r) (η / 2)
  have hρEff_pos : ∀ r : ℕ, 0 < ρEff r := fun r ↦
    lt_of_lt_of_le (by dsimp [η]; linarith) (le_max_right _ _)
  have hρEff_le : ∀ r : ℕ, ρEff r ≤ η := by
    intro r
    refine max_le ?_ (by dsimp [η]; linarith)
    rcases hα_range r with ⟨hα₁0, hα₁_lt, hα₂0, hα₂_lt⟩
    exact elista_rhoStep_le hs1 hα₁0 hα₁_lt hα₂0 hα₂_lt hμ
      (hsched.1 r).2.1 (hsched.1 r).2.2.2 hη₀_nonneg (hcontr_diag r) hsmall
  have hind : ∀ r : ℕ,
      (∀ xStar ∈ boundedSparseSet B s,
        ∑ j : n, |elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r j - xStar j| ≤
          (s : ℝ) * B * ∏ i ∈ Finset.range r, ρEff i) ∧
      (∀ xStar ∈ boundedSparseSet B s,
        falsePositiveCard (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r) xStar ≤
          if r = 0 then 0 else k₂ (r - 1)) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun xStar hxStar ↦ ?_, fun xStar _ ↦ ?_⟩
      · simp only [Finset.range_zero, Finset.prod_empty, mul_one, elistaSeq_zero, Pi.zero_apply,
          zero_sub, abs_neg]
        exact l1Norm_le_of_mem_boundedSparseSet hB hxStar
      · simp
    | succ r ih =>
      rcases ih with ⟨ih_l1, ih_fp⟩
      let M_r : ℝ := (s : ℝ) * B * ∏ i ∈ Finset.range r, ρEff i
      have hMr_nn : 0 ≤ M_r :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ (hρEff_pos i).le)
      let E_r : ℝ :=
        supErrorL1 B s (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r)
      have hEr_nn : 0 ≤ E_r := supErrorL1_nonneg B s _
      have hEr_le : E_r ≤ M_r := supErrorL1_le hMr_nn ih_l1
      have hfp_prev_k₁ : ∀ xStar ∈ boundedSparseSet B s,
          falsePositiveCard
            (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r) xStar ≤ k₁ r :=
        fun xStar hxStar ↦ (ih_fp xStar hxStar).trans
          (by cases r with | zero => simp | succ r' => exact (hk_mono r').1)
      have hfp_prev_k₂ : ∀ xStar ∈ boundedSparseSet B s,
          falsePositiveCard
            (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r) xStar ≤ k₂ r :=
        fun xStar hxStar ↦ (ih_fp xStar hxStar).trans
          (by cases r with | zero => simp | succ r' => exact (hk_mono r').2)
      rcases elistaMidSeq_fp_le hB (hW r) (hα_range r).1 (hsched.2 r).1 ⟨M_r, ih_l1⟩
        hfp_prev_k₁ with ⟨hθ₁_nn, hθ₁_le, hfp_mid⟩
      let E_mid : ℝ :=
        supErrorL1 B s (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 r)
      have hmid_l1 : ∀ xStar ∈ boundedSparseSet B s,
          ∑ j : n,
            |elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r j - xStar j| ≤
            elistaHalfStepRate (α₁ r) 1 μ s (k₁ r) * E_r := by
        intro xStar hxStar
        have hfp_m := hfp_mid xStar hxStar
        rw [elistaMidSeq_def] at hfp_m ⊢
        exact elistaMidStep_l1_error_le (hW r).1 hμ (le_of_eq (hW r).2)
          (hα_range r).1.le zero_le_one hEr_nn hxStar
          (l1Norm_sub_le_supErrorL1 ⟨M_r, ih_l1⟩ hxStar) hθ₁_nn hθ₁_le hfp_m
      have hEmid_le : E_mid ≤ elistaHalfStepRate (α₁ r) 1 μ s (k₁ r) * E_r :=
        supErrorL1_le
          (mul_nonneg (elistaHalfStepRate_nonneg _ zero_le_one hμ s (k₁ r)) hEr_nn) hmid_l1
      rcases elistaSeq_succ_fp_le hB (hW r) (hα_range r).1 (hα_range r).2.2.1 hθ₁_nn
        (hsched.2 r).1 (hsched.2 r).2 ⟨M_r, ih_l1⟩ ⟨_, hmid_l1⟩ hfp_prev_k₂ with
        ⟨hθ₂_nn, hθ₂_le, hfp_next⟩
      refine ⟨fun xStar hxStar ↦ ?_, fun xStar hxStar ↦ ?_⟩
      · have hxMid_le := l1Norm_sub_le_supErrorL1 ⟨_, hmid_l1⟩ hxStar
        have hfp2 := hfp_next xStar hxStar
        rw [elistaMidSeq_def] at hxMid_le
        rw [elistaSeq_succ] at hfp2 ⊢
        have hstep := elistaStep_l1_error_le_of_schedule_bounds (hW r).1 hμ (le_of_eq (hW r).2)
          (hα_range r).1.le (hα_range r).2.2.1.le hEmid_le hxStar
          (l1Norm_sub_le_supErrorL1 ⟨M_r, ih_l1⟩ hxStar) hθ₁_nn
          (by simpa only [mul_one] using hθ₁_le) hθ₂_nn hθ₂_le hxMid_le hfp2
        have hrate_le : ρStep r ≤ ρEff r := le_max_left _ _
        calc
          ∑ j : n,
              |elistaStep A (W r) (α₁ r) (α₂ r) (θ₁ r) (θ₂ r) (noiselessObservation A xStar)
                (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 r) j - xStar j|
            ≤ ρStep r * E_r := hstep
          _ ≤ ρEff r * M_r := mul_le_mul hrate_le hEr_le hEr_nn (hρEff_pos r).le
          _ = (s : ℝ) * B * ∏ i ∈ Finset.range (r + 1), ρEff i := by
              dsimp [M_r]; rw [Finset.prod_range_succ]; ring
      · simpa using hfp_next xStar hxStar
  let cSeq : ℕ → ℝ := fun i ↦ Real.log (ρEff i)
  let cMax : ℝ := Real.log η
  have hcMax_neg : cMax < 0 := Real.log_neg hη_pos hη_lt
  have hcSeq_le : ∀ i : ℕ, cSeq i ≤ cMax := fun i ↦
    Real.log_le_log (hρEff_pos i) (hρEff_le i)
  refine ⟨cSeq, cMax, hcMax_neg, le_rfl, hcSeq_le, fun t ht ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨t₀, rfl⟩
    have hfp_prev : ∀ z ∈ boundedSparseSet B s,
        falsePositiveCard
          (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) 0 (t₀ + 1)) z ≤ k₁ (t₀ + 1) :=
      fun z hz ↦ (by simpa using (hind (t₀ + 1)).2 z hz :
        falsePositiveCard _ z ≤ k₂ t₀).trans (hk_mono t₀).1
    have hfp_mid := (elistaMidSeq_fp_le hB (hW (t₀ + 1)) (hα_range (t₀ + 1)).1
      (hsched.2 (t₀ + 1)).1 ⟨_, (hind (t₀ + 1)).1⟩ hfp_prev).2.2
    refine ⟨k₂ t₀, k₁ (t₀ + 1), (hsched.1 t₀).2.2.1, (hsched.1 t₀).2.2.2,
      (hsched.1 (t₀ + 1)).1, (hsched.1 (t₀ + 1)).2.1, fun xStar hxStar ↦ ?_⟩
    exact ⟨by simpa using (hind (t₀ + 1)).2 xStar hxStar, hfp_mid xStar hxStar⟩
  · have hne : (Finset.range t).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    let c : ℝ := (Finset.range t).sup' hne cSeq
    have hc_le : c ≤ cMax := Finset.sup'_le hne cSeq fun i _ ↦ hcSeq_le i
    have hc_neg : c < 0 := hc_le.trans_lt hcMax_neg
    refine ⟨hc_le, hc_neg, fun xStar hxStar ↦ ?_⟩
    have hexp_prod : Real.exp (∑ i ∈ Finset.range t, cSeq i) = ∏ i ∈ Finset.range t, ρEff i := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hρEff_pos i)
    have hl2 : Real.sqrt (∑ j : n,
        (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) ≤
        (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) := by
      rw [hexp_prod]
      exact (l2Norm_le_l1Norm _).trans ((hind t).1 xStar hxStar)
    have hsum_le : ∑ i ∈ Finset.range t, cSeq i ≤ c * (t : ℝ) := by
      calc
        ∑ i ∈ Finset.range t, cSeq i
          ≤ ∑ _i ∈ Finset.range t, c := Finset.sum_le_sum fun i hi ↦ Finset.le_sup' cSeq hi
        _ = (t : ℝ) * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = c * (t : ℝ) := by ring
    have hc_mul_le : c * (t : ℝ) ≤ cMax * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg t)
    refine ⟨hl2, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (by positivity),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc_mul_le) (by positivity)⟩

/-- Constructive schedule-existence specialization of `elista_linear_convergence`:
for any sparsity `2 ≤ s`, amplitude bound `0 ≤ B`, optimal quasi-inverse weights `W t ∈ W(A)`,
and step sizes `α₁ t, α₂ t` satisfying the small-coherence and diagonal contraction conditions,
there exist trajectory-wide threshold sequences `θ₁, θ₂`, false-positive budgets `k₁, k₂` forming
an `IsElistaThresholdSchedule`, a rate sequence `cSeq`, and a uniform negative rate bound
`cMax ≤ Real.log ((1 + η₀) / 2) < 0` yielding uniform false-positive bounds and genuine geometric
$\ell_2$ convergence simultaneously for all depths `t ≥ 1`. -/
theorem elista_linear_convergence_exists_schedule
    {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} (hW : ∀ t : ℕ, W t ∈ A.optimalCoherenceWeights)
    {α₁ α₂ : ℕ → ℝ} {B η₀ : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hB : 0 ≤ B)
    (hα_range : ∀ t : ℕ,
      0 < α₁ t ∧ α₁ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence) ∧
      0 < α₂ t ∧ α₂ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence))
    (hη₀_lt : η₀ < 1)
    (hcontr_diag : ∀ t : ℕ, |1 - α₂ t * (1 - α₁ t)| ≤ η₀)
    (hsmall : (s : ℝ) * A.generalizedMutualCoherence ≤ (1 - η₀) / 80) :
    ∃ (θ₁ θ₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ) (cSeq : ℕ → ℝ) (cMax : ℝ),
      IsElistaThresholdSchedule A W α₁ α₂ θ₁ θ₂ k₁ k₂ B s 0 ∧
      cMax < 0 ∧
      cMax ≤ Real.log ((1 + η₀) / 2) ∧
      (∀ i : ℕ, cSeq i ≤ cMax) ∧
      ∀ (t : ℕ) (ht : 1 ≤ t),
        (∃ kt ktMid : ℕ, 0 < kt ∧ kt < s ∧ 0 < ktMid ∧ ktMid < s ∧
          ∀ xStar ∈ boundedSparseSet B s,
            falsePositiveCard
              (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t) xStar ≤ kt ∧
            falsePositiveCard
              (elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t)
              xStar ≤ ktMid) ∧
        let c := (Finset.range t).sup' ⟨0, Finset.mem_range.mpr ht⟩ cSeq
        c ≤ cMax ∧ c < 0 ∧
        ∀ xStar ∈ boundedSparseSet B s,
          Real.sqrt (∑ j : n,
              (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t j -
                xStar j) ^ 2) ≤ (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ∧
          (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ≤
            (s : ℝ) * B * Real.exp (c * (t : ℝ)) ∧
          (s : ℝ) * B * Real.exp (c * (t : ℝ)) ≤ (s : ℝ) * B * Real.exp (cMax * (t : ℝ)) := by
  let k₁ : ℕ → ℕ := fun _ ↦ 1
  let k₂ : ℕ → ℕ := fun _ ↦ 1
  have hk : ∀ r : ℕ, 0 < k₁ r ∧ k₁ r < s ∧ 0 < k₂ r ∧ k₂ r < s :=
    fun _ ↦ ⟨Nat.one_pos, hs, Nat.one_pos, hs⟩
  obtain ⟨θ₁, θ₂, hsched⟩ := exists_elistaThresholdSchedule A W α₁ α₂ k₁ k₂ B s 0 hk
  have hk_mono : ∀ r : ℕ, k₂ r ≤ k₁ (r + 1) ∧ k₂ r ≤ k₂ (r + 1) :=
    fun _ ↦ ⟨le_rfl, le_rfl⟩
  obtain ⟨cSeq, cMax, hcMax0, hcMax_log, hcSeq, hconv⟩ := elista_linear_convergence hW hB hsched
    hk_mono hα_range hη₀_lt hcontr_diag hsmall
  exact ⟨θ₁, θ₂, k₁, k₂, cSeq, cMax, hsched, hcMax0, hcMax_log, hcSeq, hconv⟩

/-- Tied-weight specialization of `elista_linear_convergence_exists_schedule`:
for a single layer-invariant optimal quasi-inverse weight matrix $W \in \mathcal{W}(A)$,
sparsity `2 ≤ s`, amplitude bound `0 ≤ B`, and step sizes `α₁ t, α₂ t` satisfying the
small-coherence and diagonal contraction conditions, there exist trajectory-wide threshold sequences
`θ₁, θ₂`, false-positive budgets `k₁, k₂` forming an `IsElistaThresholdSchedule` for the tied
weight sequence `fun _ ↦ W`, a rate sequence `cSeq`, and a uniform negative rate bound
`cMax ≤ Real.log ((1 + η₀) / 2) < 0` yielding uniform false-positive bounds and genuine geometric
$\ell_2$ convergence simultaneously for all depths `t ≥ 1`. -/
theorem elista_linear_convergence_tied
    {A : Matrix m n ℝ}
    {W : Matrix n m ℝ} (hW : W ∈ A.optimalCoherenceWeights)
    {α₁ α₂ : ℕ → ℝ} {B η₀ : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hB : 0 ≤ B)
    (hα_range : ∀ t : ℕ,
      0 < α₁ t ∧ α₁ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence) ∧
      0 < α₂ t ∧ α₂ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence))
    (hη₀_lt : η₀ < 1)
    (hcontr_diag : ∀ t : ℕ, |1 - α₂ t * (1 - α₁ t)| ≤ η₀)
    (hsmall : (s : ℝ) * A.generalizedMutualCoherence ≤ (1 - η₀) / 80) :
    ∃ (θ₁ θ₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ) (cSeq : ℕ → ℝ) (cMax : ℝ),
      IsElistaThresholdSchedule A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ k₁ k₂ B s 0 ∧
      cMax < 0 ∧
      cMax ≤ Real.log ((1 + η₀) / 2) ∧
      (∀ i : ℕ, cSeq i ≤ cMax) ∧
      ∀ (t : ℕ) (ht : 1 ≤ t),
        (∃ kt ktMid : ℕ, 0 < kt ∧ kt < s ∧ 0 < ktMid ∧ ktMid < s ∧
          ∀ xStar ∈ boundedSparseSet B s,
            falsePositiveCard
              (elistaSeq A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t)
              xStar ≤ kt ∧
            falsePositiveCard
              (elistaMidSeq A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t)
              xStar ≤ ktMid) ∧
        let c := (Finset.range t).sup' ⟨0, Finset.mem_range.mpr ht⟩ cSeq
        c ≤ cMax ∧ c < 0 ∧
        ∀ xStar ∈ boundedSparseSet B s,
          Real.sqrt (∑ j : n,
              (elistaSeq A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t j -
                xStar j) ^ 2) ≤ (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ∧
          (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ≤
            (s : ℝ) * B * Real.exp (c * (t : ℝ)) ∧
          (s : ℝ) * B * Real.exp (c * (t : ℝ)) ≤ (s : ℝ) * B * Real.exp (cMax * (t : ℝ)) :=
  elista_linear_convergence_exists_schedule (fun _ ↦ hW) hs hB hα_range hη₀_lt hcontr_diag hsmall

/-- Unit-column dictionary specialization of `elista_linear_convergence_tied`:
whenever every column of `A` has unit Euclidean norm, the optimal coherence weight set
$\mathcal{W}(A)$ is nonempty (`Matrix.nonempty_optimalCoherenceWeights`), so there exist a tied
optimal weight matrix `W ∈ A.optimalCoherenceWeights`, trajectory-wide threshold sequences
`θ₁, θ₂`, false-positive budgets `k₁, k₂` forming an `IsElistaThresholdSchedule`, a rate sequence
`cSeq`, and a uniform negative rate bound `cMax ≤ Real.log ((1 + η₀) / 2) < 0` yielding uniform
false-positive bounds and genuine geometric $\ell_2$ convergence simultaneously for all depths
`t ≥ 1`. -/
theorem elista_linear_convergence_of_unit_cols
    {A : Matrix m n ℝ}
    (hcol : ∀ j : n, ‖A.colEuclidean j‖ = 1)
    {α₁ α₂ : ℕ → ℝ} {B η₀ : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hB : 0 ≤ B)
    (hα_range : ∀ t : ℕ,
      0 < α₁ t ∧ α₁ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence) ∧
      0 < α₂ t ∧ α₂ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence))
    (hη₀_lt : η₀ < 1)
    (hcontr_diag : ∀ t : ℕ, |1 - α₂ t * (1 - α₁ t)| ≤ η₀)
    (hsmall : (s : ℝ) * A.generalizedMutualCoherence ≤ (1 - η₀) / 80) :
    ∃ (W : Matrix n m ℝ) (θ₁ θ₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ) (cSeq : ℕ → ℝ) (cMax : ℝ),
      W ∈ A.optimalCoherenceWeights ∧
      IsElistaThresholdSchedule A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ k₁ k₂ B s 0 ∧
      cMax < 0 ∧
      cMax ≤ Real.log ((1 + η₀) / 2) ∧
      (∀ i : ℕ, cSeq i ≤ cMax) ∧
      ∀ (t : ℕ) (ht : 1 ≤ t),
        (∃ kt ktMid : ℕ, 0 < kt ∧ kt < s ∧ 0 < ktMid ∧ ktMid < s ∧
          ∀ xStar ∈ boundedSparseSet B s,
            falsePositiveCard
              (elistaSeq A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t)
              xStar ≤ kt ∧
            falsePositiveCard
              (elistaMidSeq A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t)
              xStar ≤ ktMid) ∧
        let c := (Finset.range t).sup' ⟨0, Finset.mem_range.mpr ht⟩ cSeq
        c ≤ cMax ∧ c < 0 ∧
        ∀ xStar ∈ boundedSparseSet B s,
          Real.sqrt (∑ j : n,
              (elistaSeq A (fun _ ↦ W) α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t j -
                xStar j) ^ 2) ≤ (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ∧
          (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) ≤
            (s : ℝ) * B * Real.exp (c * (t : ℝ)) ∧
          (s : ℝ) * B * Real.exp (c * (t : ℝ)) ≤ (s : ℝ) * B * Real.exp (cMax * (t : ℝ)) := by
  obtain ⟨W, hW⟩ := Matrix.nonempty_optimalCoherenceWeights hcol
  obtain ⟨θ₁, θ₂, k₁, k₂, cSeq, cMax, hrest⟩ :=
    elista_linear_convergence_tied hW hs hB hα_range hη₀_lt hcontr_diag hsmall
  exact ⟨W, θ₁, θ₂, k₁, k₂, cSeq, cMax, hW, hrest⟩

/-- Strict-inequality refinement of `elista_linear_convergence` (`ELISTA_ICMLworkshop.tex:392`):
when $0 < B$, $1 \le s$, and there exists $i < t$ with $c_i^* < c$, the second inequality in
`Eq. (8)` is strict:
$s B \exp\bigl(\sum_{i=0}^{t-1} c_i^*\bigr) < s B \exp(c t)$. -/
theorem elista_exp_sum_lt_exp_mul {B c : ℝ} {cSeq : ℕ → ℝ} {t : ℕ}
    (hB : 0 < B) {s : ℕ} (hs : 1 ≤ s)
    (hc_le : ∀ i ∈ Finset.range t, cSeq i ≤ c)
    (hstrict : ∃ i ∈ Finset.range t, cSeq i < c) :
    (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range t, cSeq i) <
      (s : ℝ) * B * Real.exp (c * (t : ℝ)) := by
  have hsum_lt : ∑ i ∈ Finset.range t, cSeq i < c * (t : ℝ) := by
    calc
      ∑ i ∈ Finset.range t, cSeq i < ∑ _i ∈ Finset.range t, c :=
        Finset.sum_lt_sum hc_le hstrict
      _ = c * (t : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsB : 0 < (s : ℝ) * B := mul_pos (Nat.cast_pos.mpr hs) hB
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hsum_lt) hsB

/-- Genuine $\ell_2$ convergence (`‖x^t - x^*‖_2 → 0` as `t → ∞`) deduced directly from
`elista_linear_convergence` via the uniform negative rate bound `cMax < 0`. -/
theorem elista_linear_convergence_tendsto_zero
    {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} (hW : ∀ t : ℕ, W t ∈ A.optimalCoherenceWeights)
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} {k₁ k₂ : ℕ → ℕ} {B η₀ : ℝ} {s : ℕ}
    (hB : 0 ≤ B)
    (hsched : IsElistaThresholdSchedule A W α₁ α₂ θ₁ θ₂ k₁ k₂ B s 0)
    (hk_mono : ∀ t : ℕ, k₂ t ≤ k₁ (t + 1) ∧ k₂ t ≤ k₂ (t + 1))
    (hα_range : ∀ t : ℕ,
      0 < α₁ t ∧ α₁ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence) ∧
      0 < α₂ t ∧ α₂ t < 2 / (1 + (2 * (s : ℝ) - 1) * A.generalizedMutualCoherence))
    (hη₀_lt : η₀ < 1)
    (hcontr_diag : ∀ t : ℕ, |1 - α₂ t * (1 - α₁ t)| ≤ η₀)
    (hsmall : (s : ℝ) * A.generalizedMutualCoherence ≤ (1 - η₀) / 80)
    {xStar : n → ℝ} (hxStar : xStar ∈ boundedSparseSet B s) :
    Filter.Tendsto
      (fun t : ℕ ↦ Real.sqrt (∑ j : n,
        (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2))
      Filter.atTop (nhds 0) := by
  obtain ⟨cSeq, cMax, hcMax_neg, _, _, hconv⟩ :=
    elista_linear_convergence hW hB hsched hk_mono hα_range hη₀_lt hcontr_diag hsmall
  have hbound : ∀ᶠ t : ℕ in Filter.atTop,
      Real.sqrt (∑ j : n,
        (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) ≤
        (s : ℝ) * B * Real.exp (cMax * (t : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    rcases (hconv t ht).2.2.2 xStar hxStar with ⟨h1, h2, h3⟩
    exact h1.trans (h2.trans h3)
  have htend_exp : Filter.Tendsto (fun t : ℕ ↦ (s : ℝ) * B * Real.exp (cMax * (t : ℝ)))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℕ ↦ cMax * (t : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hcMax_neg tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hmul).const_mul ((s : ℝ) * B)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
    (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hbound

end LinearConvergence

end Papers.arxiv_2106_11970
