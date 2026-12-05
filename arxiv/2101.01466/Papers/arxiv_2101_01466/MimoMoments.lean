module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01466.MimoDefs

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Post-Attack Stationary Moments, Block-Stein Dominance, and Diagonalizable Cross-Covariance

Lean 4 formalization of **Lemma 1** (`\label{lemma:sigma_gammas}` and Appendix C
`\label{apdx:sigma_sq_gamma_attack}`), **Lag Cross-Covariance Transpose Note** (divergence between
the true lag-one cross-covariance
$E_{xz}(-1) = \sum_{i=0}^\infty \mathcal{A}^i K E_{zz}(0) (A_a^\top)^{i+1}$ and
the literal series $\sum_{i=0}^\infty \mathcal{A}^i K A_a^{i+1} E_{zz}(0)$ on asymmetric MIMO
attacks), **Remark 6** (Lyapunov uniqueness), the **Block-Stein Loewner dominance**
$\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top \succeq Q_a$, and **Corollary 1.2**
(`\label{cor:Exzm1}` and Appendix D `\label{apdx:kld_corr}`) of `arXiv:2101.01466v1`, proved under
standard Lean axioms.

## Main declarations

- **Sylvester & Lyapunov Structure**:
  - `attackStateObsCrossCov_eq_rectSteinSeries`, `attackStateObsCrossCov_eq_zeroCov_mul_transpose`,
    `paperAttackStateObsCrossCov_eq_rectSteinSeries`, `attackStateObsZeroCov_fixedPoint`,
    `attackStateObsCrossCov_fixedPoint`, `eq_attackStateObsCrossCov_of_fixedPoint`.
  - `attackStateObsCrossCov_eq_paper_of_comm`, `attackStateCovZ_eq_paper_of_comm`,
    `attackInnovCov_eq_paper_of_comm`: exact coincidence when $A_a E_{zz}(0) = E_{zz}(0) A_a^\top$.
  - `attackStateCovZ_lyapunov`, `eq_attackStateCovZ_of_lyapunov`, `isSymm_attackStateCovZ`,
    `attackStateCovE_lyapunov`, `eq_attackStateCovE_of_lyapunov`, `isSymm_attackStateCovE`,
    `posSemidef_attackStateCovE`, `isSymm_attackInnovCov`.
- **Block-Stein Loewner Dominance**:
  - `posSemidef_attackInnovCov_sub_Qa`:
    $(\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top - Q_a).\mathrm{PosSemidef}$.
  - `posDef_attackInnovCov_sub_watermark`, `posDef_attackInnovCov`.
- **Stochastic Lemma 1 & Appendix C**:
  - `vecCrossCov_stationary_attackState_obs`, `vecCov_stationary_attackState`,
    `vecCov_stationary_attackInnov`.
- **Lag Cross-Covariance Counterexample**:
  - `exists_lemma1_crossCov_counterexample`: controllable, observable `Fin 2` MIMO LQG plant with
    stabilizing DARE solutions and nilpotent asymmetric `Aa` where
    `attackStateObsCrossCov ≠ paperAttackStateObsCrossCov` and
    `attackInnovCov ≠ paperAttackInnovCov`.
- **Corollary 1.2 & Appendix D**:
  - `paperAttackStateObsCrossCov_eq_of_diagonalizable`,
    `attackStateObsCrossCov_eq_of_diagonalizable`,
    `attackStateObsCrossCov_eq_paper_diag_of_comm`.

## Formalization notes

- **Lag Cross-Covariance Transpose (`\label{eqn:Exz1_original}`, `\label{eqn:Ezz_k0}`)**:
  Appendix C writes $E_{zz}(-k_0) = \mathbb{E}[z_{k-k_0} z_k^\top] = A_a^{k_0} E_{zz}(0)$, the
  transpose of the true lag-$k_0$ cross-covariance
  $\mathbb{E}[z_{k-k_0} z_k^\top] = E_{zz}(0) (A_a^\top)^{k_0}$
  (`vecCrossCov_attackObsSeq_add_right`). Both series coincide whenever
  $A_a E_{zz}(0) = E_{zz}(0) A_a^\top$, and diverge on asymmetric MIMO attacks
  (`exists_lemma1_crossCov_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section PrivateMatrixHelpers

private lemma isSymm_mul_transpose_same {m n : Type*} [Fintype m]
    {Q : Matrix m m ℝ} (hQ : Q.IsSymm) (G : Matrix n m ℝ) : (G * Q * Gᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hQ.eq, Matrix.mul_assoc]

private lemma posSemidef_mul_transpose_same {m n : Type*} [Fintype m]
    {Q : Matrix m m ℝ} (hQ : Q.PosSemidef) (G : Matrix n m ℝ) : (G * Q * Gᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hQ.conjTranspose_mul_mul_same Gᵀ

private lemma isSchurStable_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, |d i| < 1) : (Matrix.diagonal d).IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.diagonal_pow, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.diagonal_apply_eq] using tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hd i)
  · simp [Matrix.diagonal_apply_ne _ hij]

end PrivateMatrixHelpers

/-! ### Section 1: Sylvester & Lyapunov Properties of Stationary Attack Covariances -/

section WatermarkStateLyapunov
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm]

/-- Discrete-time Lyapunov equation for $\Sigma_{x^F e}$: when `calA` is Schur stable,
`attackStateCovE` solves
$\mathcal{A} \Sigma_{x^F e} \mathcal{A}^\top - \Sigma_{x^F e} +
(I - K C) B \Sigma_e B^\top (I - K C)^\top = 0$. -/
theorem attackStateCovE_lyapunov {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (Se : Matrix np np ℝ) :
    let Sxe := attackStateCovE calA B C K Se
    calA * Sxe * calAᵀ - Sxe + (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ = 0 := by
  dsimp only
  set Qe := (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ
  have hstein := hcalA.transpose.steinLinearMap_steinSeries Qe
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, ← attackStateCovE_def] at hstein
  have h0 : calA * attackStateCovE calA B C K Se * calAᵀ - attackStateCovE calA B C K Se + Qe =
      -(attackStateCovE calA B C K Se - calA * attackStateCovE calA B C K Se * calAᵀ - Qe) := by
    abel
  rw [h0, hstein, sub_self, neg_zero]

/-- Uniqueness for $\Sigma_{x^F e}$: under `calA.IsSchurStable`, `attackStateCovE` is the unique
matrix solving the watermark-driven Lyapunov equation. -/
theorem eq_attackStateCovE_of_lyapunov {calA : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix nm nx ℝ} {K : Matrix nx nm ℝ} {Se : Matrix np np ℝ} {X : Matrix nx nx ℝ}
    (hcalA : calA.IsSchurStable)
    (hX : calA * X * calAᵀ - X + (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ = 0) :
    X = attackStateCovE calA B C K Se := by
  rw [attackStateCovE_def]
  refine hcalA.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  have h1 : X - calA * X * calAᵀ - (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ =
      -(calA * X * calAᵀ - X + (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ) := by abel
  exact sub_eq_zero.mp (by rw [h1, hX, neg_zero])

/-- Symmetry of `attackStateCovE` when `calA` is Schur stable and `Se` is symmetric. -/
theorem isSymm_attackStateCovE {calA : Matrix nx nx ℝ} {Se : Matrix np np ℝ}
    (hcalA : calA.IsSchurStable) (hSe : Se.IsSymm)
    (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) :
    (attackStateCovE calA B C K Se).IsSymm := by
  rw [attackStateCovE_def]
  refine hcalA.transpose.isSymm_steinSeries ?_
  convert isSymm_mul_transpose_same hSe ((1 - K * C) * B) using 1
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Positive semidefiniteness of `attackStateCovE` when `calA` is Schur stable and
`Se.PosSemidef`. -/
theorem posSemidef_attackStateCovE {calA : Matrix nx nx ℝ} {Se : Matrix np np ℝ}
    (hcalA : calA.IsSchurStable) (hSe : Se.PosSemidef)
    (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) :
    (attackStateCovE calA B C K Se).PosSemidef := by
  rw [attackStateCovE_def]
  refine hcalA.transpose.posSemidef_steinSeries ?_
  convert posSemidef_mul_transpose_same hSe ((1 - K * C) * B) using 1
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end WatermarkStateLyapunov

section SylvesterAndLyapunov
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm] [DecidableEq nm]

/-- `attackStateObsCrossCov` equals `Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0 * Aaᵀ)`. -/
theorem attackStateObsCrossCov_eq_rectSteinSeries
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) :
    attackStateObsCrossCov calA K Aa Ezz0 = Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0 * Aaᵀ) := by
  rw [attackStateObsCrossCov_def, tsum_pow_mul_mul_pow_succ]

/-- When `calA` and `Aa` are Schur stable, `attackStateObsCrossCov` factors on the right as
`attackStateObsZeroCov calA K Aa Ezz0 * Aaᵀ`. -/
theorem attackStateObsCrossCov_eq_zeroCov_mul_transpose
    {calA : Matrix nx nx ℝ} {Aa : Matrix nm nm ℝ}
    (hcalA : calA.IsSchurStable) (hAa : Aa.IsSchurStable)
    (K : Matrix nx nm ℝ) (Ezz0 : Matrix nm nm ℝ) :
    attackStateObsCrossCov calA K Aa Ezz0 = attackStateObsZeroCov calA K Aa Ezz0 * Aaᵀ := by
  have hfac := tsum_pow_mul_pow_succ_mul hcalA hAa.transpose (K * Ezz0) (1 : Matrix nm nm ℝ)
  simp only [Matrix.mul_one] at hfac
  rw [attackStateObsCrossCov_def, attackStateObsZeroCov_def, ← hfac]
  exact tsum_congr fun i ↦ by simp only [Matrix.mul_assoc]

/-- When `calA` and `Aa` are Schur stable, `paperAttackStateObsCrossCov` equals
`Matrix.rectSteinSeries calA Aa K * Aa * Ezz0`. -/
theorem paperAttackStateObsCrossCov_eq_rectSteinSeries
    {calA : Matrix nx nx ℝ} {Aa : Matrix nm nm ℝ}
    (hcalA : calA.IsSchurStable) (hAa : Aa.IsSchurStable)
    (K : Matrix nx nm ℝ) (Ezz0 : Matrix nm nm ℝ) :
    paperAttackStateObsCrossCov calA K Aa Ezz0 = Matrix.rectSteinSeries calA Aa K * Aa * Ezz0 := by
  rw [paperAttackStateObsCrossCov_def, tsum_pow_mul_pow_succ_mul hcalA hAa K Ezz0]

/-- Sylvester equation $\mathcal{A} E_{xz}(0) A_a^\top - E_{xz}(0) + K E_{zz}(0) = 0$ for
`attackStateObsZeroCov`. -/
theorem attackStateObsZeroCov_fixedPoint
    {calA : Matrix nx nx ℝ} {Aa : Matrix nm nm ℝ}
    (hcalA : calA.IsSchurStable) (hAa : Aa.IsSchurStable)
    (K : Matrix nx nm ℝ) (Ezz0 : Matrix nm nm ℝ) :
    calA * attackStateObsZeroCov calA K Aa Ezz0 * Aaᵀ -
      attackStateObsZeroCov calA K Aa Ezz0 + K * Ezz0 = 0 := by
  rw [attackStateObsZeroCov_def]
  have hstein := hcalA.steinSubMap_rectSteinSeries hAa.transpose (K * Ezz0)
  rw [Matrix.steinSubMap_apply] at hstein
  calc calA * Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0) * Aaᵀ -
        Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0) + K * Ezz0
      = -(Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0) -
          calA * Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0) * Aaᵀ - K * Ezz0) := by abel
    _ = 0 := by rw [hstein]; abel

/-- Sylvester equation $\mathcal{A} E_{xz}(-1) A_a^\top - E_{xz}(-1) + K E_{zz}(0) A_a^\top = 0$
for `attackStateObsCrossCov`. -/
theorem attackStateObsCrossCov_fixedPoint
    {calA : Matrix nx nx ℝ} {Aa : Matrix nm nm ℝ}
    (hcalA : calA.IsSchurStable) (hAa : Aa.IsSchurStable)
    (K : Matrix nx nm ℝ) (Ezz0 : Matrix nm nm ℝ) :
    calA * attackStateObsCrossCov calA K Aa Ezz0 * Aaᵀ -
      attackStateObsCrossCov calA K Aa Ezz0 + K * Ezz0 * Aaᵀ = 0 := by
  rw [attackStateObsCrossCov_eq_rectSteinSeries]
  have hstein := hcalA.steinSubMap_rectSteinSeries hAa.transpose (K * Ezz0 * Aaᵀ)
  rw [Matrix.steinSubMap_apply] at hstein
  calc calA * Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0 * Aaᵀ) * Aaᵀ -
        Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0 * Aaᵀ) + K * Ezz0 * Aaᵀ
      = -(Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0 * Aaᵀ) -
          calA * Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0 * Aaᵀ) * Aaᵀ -
          K * Ezz0 * Aaᵀ) := by abel
    _ = 0 := by rw [hstein]; abel

/-- Uniqueness of `attackStateObsCrossCov` as solution to
$\mathcal{A} X A_a^\top - X + K E_{zz}(0) A_a^\top = 0$ when `calA` and `Aa` are Schur stable. -/
theorem eq_attackStateObsCrossCov_of_fixedPoint
    {calA : Matrix nx nx ℝ} {K : Matrix nx nm ℝ} {Aa Ezz0 : Matrix nm nm ℝ} {X : Matrix nx nm ℝ}
    (hcalA : calA.IsSchurStable) (hAa : Aa.IsSchurStable)
    (hX : calA * X * Aaᵀ - X + K * Ezz0 * Aaᵀ = 0) :
    X = attackStateObsCrossCov calA K Aa Ezz0 := by
  rw [attackStateObsCrossCov_eq_rectSteinSeries]
  refine hcalA.eq_rectSteinSeries_of_steinSubMap_eq hAa.transpose ?_
  rw [Matrix.steinSubMap_apply]
  calc X - calA * X * Aaᵀ
      = K * Ezz0 * Aaᵀ - (calA * X * Aaᵀ - X + K * Ezz0 * Aaᵀ) := by abel
    _ = K * Ezz0 * Aaᵀ := by rw [hX, sub_zero]

/-- Coincidence condition: whenever `Aa * Ezz0 = Ezz0 * Aaᵀ`, `attackStateObsCrossCov` and
`paperAttackStateObsCrossCov` are termwise and globally equal. -/
theorem attackStateObsCrossCov_eq_paper_of_comm
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) {Aa Ezz0 : Matrix nm nm ℝ}
    (hcomm : Aa * Ezz0 = Ezz0 * Aaᵀ) :
    attackStateObsCrossCov calA K Aa Ezz0 = paperAttackStateObsCrossCov calA K Aa Ezz0 := by
  rw [attackStateObsCrossCov_def, paperAttackStateObsCrossCov_def]
  refine tsum_congr fun i ↦ ?_
  rw [Matrix.mul_assoc ((calA ^ i) * K), Matrix.mul_assoc ((calA ^ i) * K),
    comm_pow_transpose_of_mul_eq hcomm (i + 1)]

/-- Coincidence of `attackStateCovZ` and `paperAttackStateCovZ` when `Aa * Ezz0 = Ezz0 * Aaᵀ`. -/
theorem attackStateCovZ_eq_paper_of_comm
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) {Aa Ezz0 : Matrix nm nm ℝ}
    (hcomm : Aa * Ezz0 = Ezz0 * Aaᵀ) :
    attackStateCovZ calA K Aa Ezz0 = paperAttackStateCovZ calA K Aa Ezz0 := by
  rw [attackStateCovZ_def, paperAttackStateCovZ_def,
    attackStateObsCrossCov_eq_paper_of_comm calA K hcomm]

/-- Coincidence of `attackInnovCov` and `paperAttackInnovCov` when `Aa * Ezz0 = Ezz0 * Aaᵀ`. -/
theorem attackInnovCov_eq_paper_of_comm
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    {Aa Ezz0 : Matrix nm nm ℝ} (Se : Matrix np np ℝ) (hcomm : Aa * Ezz0 = Ezz0 * Aaᵀ) :
    attackInnovCov A B C K L Aa Ezz0 Se = paperAttackInnovCov A B C K L Aa Ezz0 Se := by
  rw [attackInnovCov_def, paperAttackInnovCov_def]
  dsimp only
  rw [attackStateObsCrossCov_eq_paper_of_comm _ K hcomm,
    attackStateCovZ_eq_paper_of_comm _ K hcomm]

/-- Discrete-time Lyapunov equation for $\Sigma_{x^F z}$: when `calA` is Schur stable,
`attackStateCovZ` solves
$\mathcal{A} \Sigma_{x^F z} \mathcal{A}^\top - \Sigma_{x^F z} + K E_{zz}(0) K^\top +
\mathcal{A} E_{xz}(-1) K^\top + (\mathcal{A} E_{xz}(-1) K^\top)^\top = 0$. -/
theorem attackStateCovZ_lyapunov {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) :
    let Exz := attackStateObsCrossCov calA K Aa Ezz0
    let Sxz := attackStateCovZ calA K Aa Ezz0
    calA * Sxz * calAᵀ - Sxz + K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ = 0 := by
  dsimp only
  set Exz := attackStateObsCrossCov calA K Aa Ezz0
  set Qz := K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ
  have hstein := hcalA.transpose.steinLinearMap_steinSeries Qz
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hstein
  have hdef : attackStateCovZ calA K Aa Ezz0 = Matrix.steinSeries calAᵀ Qz := by
    rw [attackStateCovZ_def]
  rw [hdef]
  have h0 : calA * Matrix.steinSeries calAᵀ Qz * calAᵀ - Matrix.steinSeries calAᵀ Qz +
      K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ =
      -(Matrix.steinSeries calAᵀ Qz - calA * Matrix.steinSeries calAᵀ Qz * calAᵀ - Qz) := by
    dsimp only [Qz]; abel
  rw [h0, hstein, sub_self, neg_zero]

/-- Uniqueness for $\Sigma_{x^F z}$: under `calA.IsSchurStable`, `attackStateCovZ` is the unique
matrix solving the fake-observation-driven Lyapunov equation. -/
theorem eq_attackStateCovZ_of_lyapunov {calA : Matrix nx nx ℝ} {K : Matrix nx nm ℝ}
    {Aa Ezz0 : Matrix nm nm ℝ} {X : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (hX : calA * X * calAᵀ - X + K * Ezz0 * Kᵀ +
      calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ +
      (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ = 0) :
    X = attackStateCovZ calA K Aa Ezz0 := by
  rw [attackStateCovZ_def]
  refine hcalA.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  have h1 : X - calA * X * calAᵀ -
      (K * Ezz0 * Kᵀ + calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ +
        (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ) =
      -(calA * X * calAᵀ - X + K * Ezz0 * Kᵀ +
        calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ +
        (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ) := by abel
  exact sub_eq_zero.mp (by rw [h1, hX, neg_zero])

/-- Symmetry of `attackStateCovZ` when `calA` is Schur stable and `Ezz0` is symmetric. -/
theorem isSymm_attackStateCovZ {calA : Matrix nx nx ℝ} {Ezz0 : Matrix nm nm ℝ}
    (hcalA : calA.IsSchurStable) (hEzz0 : Ezz0.IsSymm)
    (K : Matrix nx nm ℝ) (Aa : Matrix nm nm ℝ) :
    (attackStateCovZ calA K Aa Ezz0).IsSymm := by
  rw [attackStateCovZ_def]
  refine hcalA.transpose.isSymm_steinSeries ?_
  have h2 : (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ +
      (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  rw [add_assoc]
  exact (isSymm_mul_transpose_same hEzz0 K).add h2

/-- Symmetry of `attackInnovCov` when `attackFilterMatrix` is Schur stable and `Ezz0`, `Se` are
symmetric. -/
theorem isSymm_attackInnovCov {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix nm nx ℝ}
    {K : Matrix nx nm ℝ} {L : Matrix np nx ℝ} {Aa Ezz0 : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hEzz0 : Ezz0.IsSymm) (hSe : Se.IsSymm) :
    (attackInnovCov A B C K L Aa Ezz0 Se).IsSymm := by
  let calA := attackFilterMatrix A B C K L
  let Exz := attackStateObsCrossCov calA K Aa Ezz0
  let F := C * (A + B * L)
  have hSxz := isSymm_attackStateCovZ hcalA hEzz0 K Aa
  have hSxe := isSymm_attackStateCovE hcalA hSe B C K
  have hcross : (-(F * Exz) - (F * Exz)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_transpose]; abel
  have hCB : (C * B * Se * Bᵀ * Cᵀ).IsSymm := by
    convert isSymm_mul_transpose_same hSe (C * B) using 1
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have heq : attackInnovCov A B C K L Aa Ezz0 Se =
      Ezz0 + (-(F * Exz) - (F * Exz)ᵀ) + C * B * Se * Bᵀ * Cᵀ +
        F * attackStateCovZ calA K Aa Ezz0 * Fᵀ + F * attackStateCovE calA B C K Se * Fᵀ := by
    rw [attackInnovCov_def]; dsimp only; abel
  rw [heq]
  exact (((hEzz0.add hcross).add hCB).add (isSymm_mul_transpose_same hSxz F)).add
    (isSymm_mul_transpose_same hSxe F)

end SylvesterAndLyapunov

/-! ### Section 2: Block-Stein Loewner Dominance -/

section BlockSteinDominance

private lemma isSchurStable_fromBlocks_zero₂₁ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {F : Matrix n₁ n₁ ℝ} {G : Matrix n₂ n₂ ℝ}
    (hF : F.IsSchurStable) (hG : G.IsSchurStable) (M : Matrix n₁ n₂ ℝ) :
    (Matrix.fromBlocks F M 0 G).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not] at hμ
  have hblk : algebraMap ℂ _ μ - (Matrix.fromBlocks F M 0 G).map Complex.ofRealHom =
      Matrix.fromBlocks (algebraMap ℂ _ μ - F.map Complex.ofRealHom)
        (-(M.map Complex.ofRealHom)) 0 (algebraMap ℂ _ μ - G.map Complex.ofRealHom) := by
    ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, mul_eq_zero] at hμ
  rcases hμ with hF0 | hG0
  · exact Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hF μ
      (by rwa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        Classical.not_not])
  · exact Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hG μ
      (by rwa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        Classical.not_not])

private lemma posSemidef_fromBlocks_zero_bottomRight {n₁ n₂ : Type*} [Finite n₂]
    {Q : Matrix n₂ n₂ ℝ} (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix n₁ n₁ ℝ) 0 0 Q).PosSemidef := by
  classical
  let _ : Fintype n₂ := Fintype.ofFinite n₂
  let J : Matrix n₂ (n₁ ⊕ n₂) ℝ :=
    Matrix.of fun i s ↦ Sum.casesOn s (fun _ ↦ 0) (fun j ↦ if i = j then 1 else 0)
  convert posSemidef_mul_transpose_same hQ Jᵀ using 1
  ext (i | i) (j | j) <;> simp [J, Matrix.mul_apply]

private lemma posSemidef_bottomRight_of_fromBlocks {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {M₁₁ : Matrix n₁ n₁ ℝ} {M₁₂ : Matrix n₁ n₂ ℝ} {M₂₁ : Matrix n₂ n₁ ℝ}
    {M₂₂ : Matrix n₂ n₂ ℝ} (hM : (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosSemidef) :
    M₂₂.PosSemidef := by
  classical
  let _ : Fintype n₁ := Fintype.ofFinite n₁
  let _ : Fintype n₂ := Fintype.ofFinite n₂
  let J : Matrix n₂ (n₁ ⊕ n₂) ℝ :=
    Matrix.of fun i s ↦ Sum.casesOn s (fun _ ↦ 0) (fun j ↦ if i = j then 1 else 0)
  convert posSemidef_mul_transpose_same hM J using 1
  ext i j
  simp [J, Matrix.mul_apply, Fintype.sum_sum_type]

variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm] [DecidableEq nm]

/-- **Block-Stein Loewner dominance**: when `attackFilterMatrix A B C K L` and `Aa` are Schur
stable, `Qa.PosSemidef`, `Se.PosSemidef`, and `Ezz0 = attackObsCov Aa Qa`, the Schur complement
$\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top$ dominates $Q_a$ in Loewner order. -/
theorem posSemidef_attackInnovCov_sub_Qa
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix nm nx ℝ}
    {K : Matrix nx nm ℝ} {L : Matrix np nx ℝ} {Aa Qa : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hAa : Aa.IsSchurStable)
    (hQa : Qa.PosSemidef) (hSe : Se.PosSemidef) :
    let Ezz0 := attackObsCov Aa Qa
    (attackInnovCov A B C K L Aa Ezz0 Se - C * B * Se * Bᵀ * Cᵀ - Qa).PosSemidef := by
  intro Ezz0
  set calA := attackFilterMatrix A B C K L
  set Exz0 := attackStateObsZeroCov calA K Aa Ezz0
  set Exz := attackStateObsCrossCov calA K Aa Ezz0
  set Sxz := attackStateCovZ calA K Aa Ezz0
  set Sxe := attackStateCovE calA B C K Se
  set F := C * (A + B * L)
  have hEzz0_symm : Ezz0.IsSymm := isSymm_attackObsCov hAa hQa.isHermitian.isSymm
  have hQa_symm : Qa.IsSymm := hQa.isHermitian.isSymm
  have hEzz0_lyap : Aa * Ezz0 * Aaᵀ + Qa = Ezz0 := attackObsCov_lyapunov hAa Qa
  have hExz_eq : Exz = Exz0 * Aaᵀ :=
    attackStateObsCrossCov_eq_zeroCov_mul_transpose hcalA hAa K Ezz0
  have hExz0_fp : calA * Exz0 * Aaᵀ + K * Ezz0 = Exz0 := by
    have hfp := attackStateObsZeroCov_fixedPoint hcalA hAa K Ezz0
    exact sub_eq_zero.mp (by rw [show calA * Exz0 * Aaᵀ + K * Ezz0 - Exz0 =
      calA * Exz0 * Aaᵀ - Exz0 + K * Ezz0 by abel, hfp])
  have hSxz_lyap :
      calA * Sxz * calAᵀ + K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ = Sxz := by
    have hly := attackStateCovZ_lyapunov hcalA K Aa Ezz0
    change calA * Sxz * calAᵀ - Sxz + K * Ezz0 * Kᵀ + calA * Exz * Kᵀ +
      (calA * Exz * Kᵀ)ᵀ = 0 at hly
    exact sub_eq_zero.mp (by rw [show (calA * Sxz * calAᵀ + K * Ezz0 * Kᵀ + calA * Exz * Kᵀ +
        (calA * Exz * Kᵀ)ᵀ) - Sxz =
      calA * Sxz * calAᵀ - Sxz + K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ by abel,
      hly])
  let Faug : Matrix (nx ⊕ nm) (nx ⊕ nm) ℝ := Matrix.fromBlocks calA (K * Aa) 0 Aa
  let M_blk : Matrix (nx ⊕ nm) (nx ⊕ nm) ℝ := Matrix.fromBlocks Sxz Exz0 Exz0ᵀ Ezz0
  let B_pad : Matrix (nx ⊕ nm) (nx ⊕ nm) ℝ := Matrix.fromBlocks 0 K 0 1
  let Q_pad : Matrix (nx ⊕ nm) (nx ⊕ nm) ℝ := Matrix.fromBlocks 0 0 0 Qa
  let Qaug : Matrix (nx ⊕ nm) (nx ⊕ nm) ℝ := B_pad * Q_pad * B_padᵀ
  have hFaug : Faug.IsSchurStable := isSchurStable_fromBlocks_zero₂₁ hcalA hAa (K * Aa)
  have hQaug_psd : Qaug.PosSemidef :=
    posSemidef_mul_transpose_same (posSemidef_fromBlocks_zero_bottomRight (n₁ := nx) hQa) B_pad
  have hQaug_eq : Qaug = Matrix.fromBlocks (K * Qa * Kᵀ) (K * Qa) (Qa * Kᵀ) Qa := by
    simp only [Qaug, B_pad, Q_pad, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hblk_stein : Matrix.steinLinearMap Faugᵀ M_blk = Qaug := by
    have hsub_blk : ∀ (A₁ B₁ : Matrix nx nx ℝ) (A₂ B₂ : Matrix nx nm ℝ)
        (A₃ B₃ : Matrix nm nx ℝ) (A₄ B₄ : Matrix nm nm ℝ),
        Matrix.fromBlocks A₁ A₂ A₃ A₄ - Matrix.fromBlocks B₁ B₂ B₃ B₄ =
          Matrix.fromBlocks (A₁ - B₁) (A₂ - B₂) (A₃ - B₃) (A₄ - B₄) := by
      intros; ext (i | i) (j | j) <;> rfl
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, hQaug_eq]
    dsimp only [Faug, M_blk]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      hsub_blk]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.transpose_zero,
      Matrix.transpose_mul]
    have hb22 : Ezz0 - Aa * Ezz0 * Aaᵀ = Qa := by
      rw [eq_sub_of_add_eq hEzz0_lyap]; abel
    have hb11 : Sxz - ((calA * Sxz + K * Aa * Exz0ᵀ) * calAᵀ +
        (calA * Exz0 + K * Aa * Ezz0) * (Aaᵀ * Kᵀ)) = K * Qa * Kᵀ := by
      have hsub_qa : K * (Ezz0 - Aa * Ezz0 * Aaᵀ) * Kᵀ = K * Qa * Kᵀ := by rw [hb22]
      have htr_exz : K * Aa * Exz0ᵀ * calAᵀ = (calA * Exz * Kᵀ)ᵀ := by
        rw [hExz_eq]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← hsub_qa]
      nth_rw 1 [← hSxz_lyap]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [show K * (Aa * (Exz0ᵀ * calAᵀ)) = K * Aa * Exz0ᵀ * calAᵀ by simp only [Matrix.mul_assoc],
        htr_exz,
        show calA * (Exz0 * (Aaᵀ * Kᵀ)) = calA * (Exz * Kᵀ) by
          rw [hExz_eq]; simp only [Matrix.mul_assoc],
        show (calA * Exz * Kᵀ)ᵀ = (calA * (Exz * Kᵀ))ᵀ by rw [Matrix.mul_assoc]]
      abel
    have hb12 : Exz0 - (calA * Exz0 + K * Aa * Ezz0) * Aaᵀ = K * Qa := by
      have hqa : K * (Ezz0 - Aa * Ezz0 * Aaᵀ) = K * Qa := by rw [hb22]
      rw [← hqa]
      nth_rw 1 [← hExz0_fp]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have hb21 : Exz0ᵀ - (Aa * Exz0ᵀ * calAᵀ + Aa * Ezz0 * (Aaᵀ * Kᵀ)) = Qa * Kᵀ := by
      have htr := congrArg Matrix.transpose hb12
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_add,
        Matrix.transpose_transpose, Matrix.mul_add, hEzz0_symm.eq, hQa_symm.eq,
        Matrix.mul_assoc] at htr
      simpa only [Matrix.mul_assoc] using htr
    rw [hb11, hb12, hb21, hb22]
  have hM_blk_psd : M_blk.PosSemidef := by
    rw [hFaug.transpose.eq_steinSeries_of_steinLinearMap_eq hblk_stein]
    exact hFaug.transpose.posSemidef_steinSeries hQaug_psd
  let C_pad : Matrix (nx ⊕ nm) (nx ⊕ nm) ℝ := Matrix.fromBlocks 0 0 (-F) Aa
  have hC_psd : (C_pad * M_blk * C_padᵀ).PosSemidef :=
    posSemidef_mul_transpose_same hM_blk_psd C_pad
  have hC_br : (F * Sxz * Fᵀ - F * Exz - (F * Exz)ᵀ + (Ezz0 - Qa)).PosSemidef := by
    have hC_eq : C_pad * M_blk * C_padᵀ =
        Matrix.fromBlocks 0 0 0 (F * Sxz * Fᵀ - F * Exz - (F * Exz)ᵀ + (Ezz0 - Qa)) := by
      dsimp only [C_pad, M_blk]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.transpose_zero,
        Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_zero]
      congr 1
      have hexz1 : F * Exz0 * Aaᵀ = F * Exz := by rw [hExz_eq, Matrix.mul_assoc]
      have hexz2 : Aa * Exz0ᵀ * Fᵀ = (F * Exz)ᵀ := by
        rw [hExz_eq]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hezz : Aa * Ezz0 * Aaᵀ = Ezz0 - Qa := eq_sub_of_add_eq hEzz0_lyap
      simp only [Matrix.add_mul, Matrix.neg_mul]
      rw [hexz1, hexz2, hezz]; abel
    exact posSemidef_bottomRight_of_fromBlocks (hC_eq ▸ hC_psd)
  have hFSxe_psd : (F * Sxe * Fᵀ).PosSemidef :=
    posSemidef_mul_transpose_same (posSemidef_attackStateCovE hcalA hSe B C K) F
  have hsum_eq : attackInnovCov A B C K L Aa Ezz0 Se - C * B * Se * Bᵀ * Cᵀ - Qa =
      (F * Sxz * Fᵀ - F * Exz - (F * Exz)ᵀ + (Ezz0 - Qa)) + F * Sxe * Fᵀ := by
    rw [attackInnovCov_def]; dsimp only; abel
  rw [hsum_eq]
  exact hC_br.add hFSxe_psd

/-- Strict positive definiteness of $\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top$ when
`Qa.PosDef`, `Se.PosSemidef`, and `calA`, `Aa` are Schur stable. -/
theorem posDef_attackInnovCov_sub_watermark
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix nm nx ℝ}
    {K : Matrix nx nm ℝ} {L : Matrix np nx ℝ} {Aa Qa : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hAa : Aa.IsSchurStable)
    (hQa : Qa.PosDef) (hSe : Se.PosSemidef) :
    (attackInnovCov A B C K L Aa (attackObsCov Aa Qa) Se - C * B * Se * Bᵀ * Cᵀ).PosDef :=
  Matrix.posDef_of_posDef_of_posSemidef_sub hQa
    (posSemidef_attackInnovCov_sub_Qa hcalA hAa hQa.posSemidef hSe)

/-- Strict positive definiteness of `attackInnovCov` when `Qa.PosDef`, `Se.PosSemidef`, and `calA`,
`Aa` are Schur stable. -/
theorem posDef_attackInnovCov
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix nm nx ℝ}
    {K : Matrix nx nm ℝ} {L : Matrix np nx ℝ} {Aa Qa : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hAa : Aa.IsSchurStable)
    (hQa : Qa.PosDef) (hSe : Se.PosSemidef) :
    (attackInnovCov A B C K L Aa (attackObsCov Aa Qa) Se).PosDef := by
  have hsub := posDef_attackInnovCov_sub_watermark hcalA hAa hQa hSe
  have hCB : (C * B * Se * Bᵀ * Cᵀ).PosSemidef := by
    convert posSemidef_mul_transpose_same hSe (C * B) using 1
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  refine Matrix.posDef_of_posDef_of_posSemidef_sub hsub ?_
  rwa [show attackInnovCov A B C K L Aa (attackObsCov Aa Qa) Se -
    (attackInnovCov A B C K L Aa (attackObsCov Aa Qa) Se - C * B * Se * Bᵀ * Cᵀ) =
    C * B * Se * Bᵀ * Cᵀ by abel]

end BlockSteinDominance

/-! ### Section 3: Stationary Post-Attack Moment Identities (`\label{lemma:sigma_gammas}`) -/

section StochasticLemma1
variable {Ω nx np nm : Type*} [MeasurableSpace Ω]
  [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm] [DecidableEq nm]

private lemma vecCrossCov_add_left_m {ι κ : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X₁ X₂ : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (h₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 μ)
    (h₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecCrossCov μ (fun ω ↦ X₁ ω + X₂ ω) Y = vecCrossCov μ X₁ Y + vecCrossCov μ X₂ Y := by
  ext i j
  change cov[(fun ω ↦ X₁ ω i) + (fun ω ↦ X₂ ω i), fun ω ↦ Y ω j; μ] =
    vecCrossCov μ X₁ Y i j + vecCrossCov μ X₂ Y i j
  rw [covariance_add_left (h₁ i) (h₂ i) (hY j), vecCrossCov_apply, vecCrossCov_apply]

private lemma vecCrossCov_mulVec_left_m {ι ι' κ : Type*} [Fintype ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] (M : Matrix ι' ι ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecCrossCov μ (fun ω ↦ M *ᵥ X ω) Y = M * vecCrossCov μ X Y := by
  ext i' j
  change cov[fun ω ↦ ∑ i, M i' i * X ω i, fun ω ↦ Y ω j; μ] = (M * vecCrossCov μ X Y) i' j
  rw [covariance_fun_sum_left (fun i ↦ (hX i).const_mul (M i' i)) (hY j), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [covariance_const_mul_left, vecCrossCov_apply]

private lemma vecCov_add_general {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ) :
    vecCov μ (fun ω ↦ X ω + Y ω) =
      vecCov μ X + vecCrossCov μ X Y + (vecCrossCov μ X Y)ᵀ + vecCov μ Y := by
  ext i j
  change cov[(fun ω ↦ X ω i) + (fun ω ↦ Y ω i), (fun ω ↦ X ω j) + (fun ω ↦ Y ω j); μ] =
    vecCov μ X i j + vecCrossCov μ X Y i j + (vecCrossCov μ X Y)ᵀ i j + vecCov μ Y i j
  rw [covariance_add_left (hX i) (hY i) ((hX j).add (hY j)),
    covariance_add_right (hX i) (hX j) (hY j),
    covariance_add_right (hY i) (hX j) (hY j),
    vecCrossCov_transpose, vecCov_apply, vecCov_apply, vecCrossCov_apply, vecCrossCov_apply]
  ring

private lemma vecCov_sub_general {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ) :
    vecCov μ (fun ω ↦ X ω - Y ω) =
      vecCov μ X - vecCrossCov μ X Y - (vecCrossCov μ X Y)ᵀ + vecCov μ Y := by
  ext i j
  change cov[(fun ω ↦ X ω i) - (fun ω ↦ Y ω i), (fun ω ↦ X ω j) - (fun ω ↦ Y ω j); μ] =
    vecCov μ X i j - vecCrossCov μ X Y i j - (vecCrossCov μ X Y)ᵀ i j + vecCov μ Y i j
  rw [covariance_sub_left (hX i) (hY i) ((hX j).sub (hY j)),
    covariance_sub_right (hX i) (hX j) (hY j),
    covariance_sub_right (hY i) (hX j) (hY j),
    vecCrossCov_transpose, vecCov_apply, vecCov_apply, vecCrossCov_apply, vecCrossCov_apply]
  ring

private lemma abs_covariance_le_half_add_cov {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ (cov[X, X; μ] + cov[Y, Y; μ]) / 2 := by
  let mX := ∫ ω, X ω ∂μ; let mY := ∫ ω, Y ω ∂μ
  have hXc : MemLp (fun ω ↦ X ω - mX) 2 μ := hX.sub (memLp_const mX)
  have hYc : MemLp (fun ω ↦ Y ω - mY) 2 μ := hY.sub (memLp_const mY)
  have hsqX : Integrable (fun ω ↦ (X ω - mX) ^ 2) μ :=
    (hXc.integrable_mul hXc).congr (Eventually.of_forall fun ω ↦ (sq (X ω - mX)).symm)
  have hsqY : Integrable (fun ω ↦ (Y ω - mY) ^ 2) μ :=
    (hYc.integrable_mul hYc).congr (Eventually.of_forall fun ω ↦ (sq (Y ω - mY)).symm)
  have hprod : Integrable (fun ω ↦ |(X ω - mX) * (Y ω - mY)|) μ :=
    by simpa only [Pi.mul_apply, Real.norm_eq_abs] using (hXc.integrable_mul hYc).norm
  have hcov : cov[X, Y; μ] = ∫ ω, (X ω - mX) * (Y ω - mY) ∂μ := rfl
  have hcovX : cov[X, X; μ] = ∫ ω, (X ω - mX) ^ 2 ∂μ := by
    rw [covariance_self hX.aemeasurable, variance_eq_integral hX.aemeasurable]
  have hcovY : cov[Y, Y; μ] = ∫ ω, (Y ω - mY) ^ 2 ∂μ := by
    rw [covariance_self hY.aemeasurable, variance_eq_integral hY.aemeasurable]
  calc |cov[X, Y; μ]|
      ≤ ∫ ω, |(X ω - mX) * (Y ω - mY)| ∂μ := by rw [hcov]; exact abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((X ω - mX) ^ 2 + (Y ω - mY) ^ 2) / 2 ∂μ :=
        integral_mono hprod ((hsqX.add hsqY).div_const 2) fun ω ↦ by
          rw [abs_mul]
          nlinarith [sq_abs (X ω - mX), sq_abs (Y ω - mY), sq_nonneg (|X ω - mX| - |Y ω - mY|)]
    _ = (cov[X, X; μ] + cov[Y, Y; μ]) / 2 := by
        rw [integral_div, integral_add hsqX hsqY, hcovX, hcovY]

section StationaryProcessMoments
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix nm nx ℝ}
  {K : Matrix nx nm ℝ} {L : Matrix np nx ℝ} {Aa Qa : Matrix nm nm ℝ}
  (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hAa : Aa.IsSchurStable)
  {z₀ : Ω → nm → ℝ} {wa : ℕ → Ω → nm → ℝ} {e : ℕ → Ω → np → ℝ} {xhatF : ℕ → Ω → nx → ℝ}
  (hz₀ : ∀ i, MemLp (fun ω ↦ z₀ ω i) 2 μ) (hwa : ∀ k i, MemLp (fun ω ↦ wa k ω i) 2 μ)
  (he : ∀ k i, MemLp (fun ω ↦ e k ω i) 2 μ) (hxhat : ∀ k i, MemLp (fun ω ↦ xhatF k ω i) 2 μ)
  (hz₀_cov : vecCov μ z₀ = attackObsCov Aa Qa) (hwa_cov : ∀ k, vecCov μ (wa k) = Qa)
  (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
  (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂))
  (hze_uncorr : ∀ m k, IsVecUncorrelated μ
    (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) m) (e k))
  (hxhat_rec : ∀ k ω, xhatF (k + 1) ω =
    K *ᵥ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) (k + 1) +
      attackFilterMatrix A B C K L *ᵥ xhatF k ω + ((1 - K * C) * B) *ᵥ e k ω)
  (hxz_stat : ∀ k d,
    vecCrossCov μ (xhatF (k + 1))
        (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) (k + 1 + d)) =
      vecCrossCov μ (xhatF k)
        (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) (k + d)))
include hcalA hAa hz₀ hwa he hxhat hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr hze_uncorr hxhat_rec
  hxz_stat

/-- **Appendix C stationary cross-covariance theorem (`\label{eqn:Exz_k0}`–`\label{eqn:Exz_1}`)**:
for any stationary $L^2(\mu)$ post-attack trajectory `(xhatF, z, e)` satisfying
$\hat{x}^F_{k+1|k+1} = K z_{k+1} + \mathcal{A} \hat{x}^F_{k|k} + (I - K C) B e_k$, lag-stationarity
gives `vecCrossCov μ (xhatF k) (z (k + 1)) = attackStateObsCrossCov calA K Aa Ezz0`. -/
theorem vecCrossCov_stationary_attackState_obs (k : ℕ) :
    vecCrossCov μ (xhatF k) (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) (k + 1)) =
      attackStateObsCrossCov (attackFilterMatrix A B C K L) K Aa (attackObsCov Aa Qa) := by
  set z : ℕ → Ω → nm → ℝ := fun m ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) m
  set calA := attackFilterMatrix A B C K L
  set Ezz0 := attackObsCov Aa Qa
  have hz_lp : ∀ m i, MemLp (fun ω ↦ z m ω i) 2 μ := fun m i ↦ memLp_attackObsSeq Aa hz₀ hwa m i
  have hstat0 : ∀ m d, vecCrossCov μ (xhatF m) (z (m + d)) = vecCrossCov μ (xhatF 0) (z d) := by
    intro m; induction m with
    | zero => intro d; simp
    | succ m ih => intro d; rw [hxz_stat m d, ih d]
  let Exz_lag : ℕ → Matrix nx nm ℝ := fun d ↦ vecCrossCov μ (xhatF 0) (z d)
  have hstep : ∀ d : ℕ, Exz_lag d = K * Ezz0 * (Aaᵀ ^ d) + calA * Exz_lag (d + 1) := fun d ↦ by
    have hrec_fn : xhatF 1 = fun ω ↦
        (K *ᵥ z 1 ω + calA *ᵥ xhatF 0 ω) + ((1 - K * C) * B) *ᵥ e 0 ω := by
      ext ω i; simpa [z, calA] using congrFun (hxhat_rec 0 ω) i
    have hKz := memLp_mulVec K (hz_lp 1)
    have hAx := memLp_mulVec calA (hxhat 0)
    have hsum_lp : ∀ i, MemLp (fun ω ↦ (K *ᵥ z 1 ω + calA *ᵥ xhatF 0 ω) i) 2 μ :=
      fun i ↦ (hKz i).add (hAx i)
    have hBe := memLp_mulVec ((1 - K * C) * B) (he 0)
    have huncorr_Be : IsVecUncorrelated μ (fun ω ↦ ((1 - K * C) * B) *ᵥ e 0 ω) (z (1 + d)) :=
      isVecUncorrelated_mulVec_left (he 0) (hz_lp (1 + d)) (hze_uncorr (1 + d) 0).symm _
    calc Exz_lag d
        = vecCrossCov μ (xhatF 1) (z (1 + d)) := (hstat0 1 d).symm
      _ = vecCrossCov μ (fun ω ↦ K *ᵥ z 1 ω) (z (1 + d)) +
            vecCrossCov μ (fun ω ↦ calA *ᵥ xhatF 0 ω) (z (1 + d)) +
            vecCrossCov μ (fun ω ↦ ((1 - K * C) * B) *ᵥ e 0 ω) (z (1 + d)) := by
          rw [hrec_fn, vecCrossCov_add_left_m hsum_lp hBe (hz_lp (1 + d)),
            vecCrossCov_add_left_m hKz hAx (hz_lp (1 + d))]
      _ = K * Ezz0 * (Aaᵀ ^ d) + calA * Exz_lag (d + 1) := by
          rw [vecCrossCov_mulVec_left_m K (hz_lp 1) (hz_lp (1 + d)),
            vecCrossCov_mulVec_left_m calA (hxhat 0) (hz_lp (1 + d)),
            vecCrossCov_eq_zero_of_isVecUncorrelated huncorr_Be, add_zero,
            vecCrossCov_attackObsSeq_add_right hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr
              1 d, Matrix.mul_assoc, show 1 + d = d + 1 by omega]
  have hunroll : ∀ N : ℕ, Exz_lag 1 =
      (∑ i ∈ Finset.range N, (calA ^ i) * K * Ezz0 * (Aaᵀ ^ (i + 1))) +
        (calA ^ N) * Exz_lag (N + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, hstep (N + 1), Matrix.mul_add, Finset.sum_range_succ, ← add_assoc]
      congr 1; · simp only [Matrix.mul_assoc]
      · rw [← Matrix.mul_assoc, ← pow_succ]
  have hdiagX_nn : ∀ a : nx, 0 ≤ vecCov μ (xhatF 0) a a := fun a ↦ by
    rw [vecCov_apply, covariance_self (hxhat 0 a).aemeasurable]; exact variance_nonneg _ _
  have hdiagZ_nn : ∀ b : nm, 0 ≤ Ezz0 b b := fun b ↦ by
    have hzb := congrFun (congrFun hz₀_cov b) b
    rw [← hzb, vecCov_apply, covariance_self (hz₀ b).aemeasurable]; exact variance_nonneg _ _
  let B_entry : ℝ := (∑ a : nx, vecCov μ (xhatF 0) a a) + (∑ b : nm, Ezz0 b b)
  have hentry_bdd : ∀ (d : ℕ) (i : nx) (j : nm), |Exz_lag d i j| ≤ B_entry := fun d i j ↦ by
    have ham := abs_covariance_le_half_add_cov (hxhat 0 i) (hz_lp d j)
    have hzd := congrFun (congrFun
      (vecCov_attackObsSeq hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr d) j) j
    rw [vecCov_apply] at hzd
    have hsumX := Finset.single_le_sum (fun a _ ↦ hdiagX_nn a) (Finset.mem_univ i)
    have hsumZ := Finset.single_le_sum (fun b _ ↦ hdiagZ_nn b) (Finset.mem_univ j)
    have h1 := hdiagX_nn i; have h2 := hdiagZ_nn j
    dsimp only [Exz_lag]; rw [vecCrossCov_apply]; rw [vecCov_apply] at hsumX h1
    linarith
  have hrem_zero : Tendsto (fun N : ℕ ↦ (calA ^ N) * Exz_lag (N + 1)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have hcalA0 := Matrix.isSchurStable_iff.mp hcalA
    suffices Tendsto (fun N : ℕ ↦ ∑ a : nx, (calA ^ N) i a * Exz_lag (N + 1) a j)
        atTop (𝓝 (∑ _a : nx, (0 : ℝ))) by simpa using this
    refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
    have ha0 : Tendsto (fun N : ℕ ↦ |(calA ^ N) i a|) atTop (𝓝 0) := by
      simpa using (((tendsto_pi_nhds.mp hcalA0 i) |> tendsto_pi_nhds.mp <| a)).abs
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using ha0.mul_const B_entry)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hentry_bdd (N + 1) a j) (abs_nonneg _)
  have hsum_lim := (hasSum_pow_mul_mul_pow_succ hcalA hAa.transpose K Ezz0).tendsto_sum_nat
  rw [← attackStateObsCrossCov_eq_rectSteinSeries] at hsum_lim
  rw [hstat0 k 1]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hunroll)
    (by simpa using hsum_lim.add hrem_zero)

/-- **Appendix C stationary filtered-state covariance
(`\label{eqn:ExFxF}`–`\label{eqn:ExFxF_apn}`)**: for a stationary post-attack trajectory,
`vecCov μ (xhatF k) = attackStateCovZ + attackStateCovE`. -/
theorem vecCov_stationary_attackState {Se : Matrix np np ℝ}
    (he_cov : ∀ k, vecCov μ (e k) = Se)
    (hxhat_e_uncorr : ∀ k, IsVecUncorrelated μ (xhatF k) (e k))
    (hxhat_cov_stat : ∀ k, vecCov μ (xhatF (k + 1)) = vecCov μ (xhatF k)) (k : ℕ) :
    let calA := attackFilterMatrix A B C K L
    let Ezz0 := attackObsCov Aa Qa
    vecCov μ (xhatF k) = attackStateCovZ calA K Aa Ezz0 + attackStateCovE calA B C K Se := by
  intro calA Ezz0
  set z : ℕ → Ω → nm → ℝ := fun m ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) m
  have hz_lp : ∀ m i, MemLp (fun ω ↦ z m ω i) 2 μ := fun m i ↦ memLp_attackObsSeq Aa hz₀ hwa m i
  have hExz := vecCrossCov_stationary_attackState_obs hcalA hAa hz₀ hwa he hxhat hz₀_cov hwa_cov
    hz₀_uncorr hwa_uncorr hze_uncorr hxhat_rec hxz_stat k
  have hrec_fn : xhatF (k + 1) = fun ω ↦
      (K *ᵥ z (k + 1) ω + calA *ᵥ xhatF k ω) + ((1 - K * C) * B) *ᵥ e k ω := by
    ext ω i; exact congrFun (hxhat_rec k ω) i
  have hKz_lp := memLp_mulVec K (hz_lp (k + 1))
  have hAx_lp := memLp_mulVec calA (hxhat k)
  have hsum_lp : ∀ i, MemLp (fun ω ↦ (K *ᵥ z (k + 1) ω + calA *ᵥ xhatF k ω) i) 2 μ :=
    fun i ↦ (hKz_lp i).add (hAx_lp i)
  have hBe_lp := memLp_mulVec ((1 - K * C) * B) (he k)
  have huncorr_sum : IsVecUncorrelated μ (fun ω ↦ K *ᵥ z (k + 1) ω + calA *ᵥ xhatF k ω)
      (fun ω ↦ ((1 - K * C) * B) *ᵥ e k ω) :=
    isVecUncorrelated_mulVec_right hsum_lp (he k)
      (isVecUncorrelated_add_left hKz_lp hAx_lp (he k)
        (isVecUncorrelated_mulVec_left (hz_lp (k + 1)) (he k) (hze_uncorr (k + 1) k) K)
        (isVecUncorrelated_mulVec_left (hxhat k) (he k) (hxhat_e_uncorr k) calA))
      ((1 - K * C) * B)
  have hcross_Kz_Ax :
      vecCrossCov μ (fun ω ↦ K *ᵥ z (k + 1) ω) (fun ω ↦ calA *ᵥ xhatF k ω) =
        (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ := by
    rw [← vecCrossCov_transpose, vecCrossCov_mulVec_left_m calA (hxhat k) hKz_lp,
      ← vecCrossCov_transpose μ (fun ω ↦ K *ᵥ z (k + 1) ω) (xhatF k),
      vecCrossCov_mulVec_left_m K (hz_lp (k + 1)) (hxhat k),
      ← vecCrossCov_transpose μ (xhatF k) (z (k + 1)), hExz]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]; rfl
  have hcov_step : vecCov μ (xhatF k) =
      K * Ezz0 * Kᵀ + calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ +
        (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ +
        calA * vecCov μ (xhatF k) * calAᵀ + (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ := by
    calc vecCov μ (xhatF k)
        = vecCov μ (xhatF (k + 1)) := (hxhat_cov_stat k).symm
      _ = vecCov μ (fun ω ↦ K *ᵥ z (k + 1) ω + calA *ᵥ xhatF k ω) +
            vecCov μ (fun ω ↦ ((1 - K * C) * B) *ᵥ e k ω) := by
          rw [hrec_fn, vecCov_add_of_isVecUncorrelated hsum_lp hBe_lp huncorr_sum]
      _ = K * Ezz0 * Kᵀ + calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ +
            (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ +
            calA * vecCov μ (xhatF k) * calAᵀ + (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ := by
          rw [vecCov_add_general hKz_lp hAx_lp, vecCov_mulVec K (hz_lp (k + 1)),
            vecCov_attackObsSeq hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr (k + 1),
            vecCov_mulVec calA (hxhat k), vecCov_mulVec ((1 - K * C) * B) (he k), he_cov k,
            hcross_Kz_Ax, Matrix.transpose_transpose]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]; abel
  let Mz_rhs := K * Ezz0 * Kᵀ + calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ +
    (calA * attackStateObsCrossCov calA K Aa Ezz0 * Kᵀ)ᵀ
  let Me_rhs := (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ
  have hstein_eq : Matrix.steinLinearMap calAᵀ (vecCov μ (xhatF k)) = Mz_rhs + Me_rhs := by
    dsimp only [Mz_rhs, Me_rhs]
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    nth_rw 1 [hcov_step]; abel
  have h1 : Matrix.rectSteinSeries calA calAᵀ Mz_rhs = calAᵀ.steinSeries Mz_rhs := by
    simpa only [Matrix.transpose_transpose] using rectSteinSeries_transpose_left calAᵀ Mz_rhs
  have h2 : Matrix.rectSteinSeries calA calAᵀ Me_rhs = calAᵀ.steinSeries Me_rhs := by
    simpa only [Matrix.transpose_transpose] using rectSteinSeries_transpose_left calAᵀ Me_rhs
  rw [hcalA.transpose.eq_steinSeries_of_steinLinearMap_eq hstein_eq,
    ← rectSteinSeries_transpose_left calAᵀ (Mz_rhs + Me_rhs), Matrix.transpose_transpose,
    rectSteinSeries_add_middle hcalA hcalA.transpose Mz_rhs Me_rhs, h1, h2,
    ← attackStateCovZ_def, ← attackStateCovE_def]

/-- **Stationary post-attack innovation covariance**: the stationary covariance of the post-attack
innovation $\widetilde{\gamma}_{k+1} = z_{k+1} - C(A + B L)\hat{x}^F_{k|k} - C B e_k$ equals
`attackInnovCov A B C K L Aa (attackObsCov Aa Qa) Se`. -/
theorem vecCov_stationary_attackInnov {Se : Matrix np np ℝ}
    (he_cov : ∀ k, vecCov μ (e k) = Se)
    (hxhat_e_uncorr : ∀ k, IsVecUncorrelated μ (xhatF k) (e k))
    (hxhat_cov_stat : ∀ k, vecCov μ (xhatF (k + 1)) = vecCov μ (xhatF k)) (k : ℕ) :
    vecCov μ (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) (k + 1) -
        (C * (A + B * L)) *ᵥ xhatF k ω - (C * B) *ᵥ e k ω) =
      attackInnovCov A B C K L Aa (attackObsCov Aa Qa) Se := by
  set z : ℕ → Ω → nm → ℝ := fun m ω ↦ attackObsSeq Aa (z₀ ω) (fun j ↦ wa j ω) m
  set calA := attackFilterMatrix A B C K L
  set Ezz0 := attackObsCov Aa Qa
  set F := C * (A + B * L)
  have hz_lp : ∀ m i, MemLp (fun ω ↦ z m ω i) 2 μ := fun m i ↦ memLp_attackObsSeq Aa hz₀ hwa m i
  have hExz := vecCrossCov_stationary_attackState_obs hcalA hAa hz₀ hwa he hxhat hz₀_cov hwa_cov
    hz₀_uncorr hwa_uncorr hze_uncorr hxhat_rec hxz_stat k
  have hExx : vecCov μ (xhatF k) =
      attackStateCovZ calA K Aa Ezz0 + attackStateCovE calA B C K Se :=
    vecCov_stationary_attackState hcalA hAa hz₀ hwa he hxhat hz₀_cov hwa_cov hz₀_uncorr
      hwa_uncorr hze_uncorr hxhat_rec hxz_stat he_cov hxhat_e_uncorr hxhat_cov_stat k
  have hFx_lp := memLp_mulVec F (hxhat k)
  have hdiff_lp : ∀ i, MemLp (fun ω ↦ (z (k + 1) ω - F *ᵥ xhatF k ω) i) 2 μ :=
    fun i ↦ (hz_lp (k + 1) i).sub (hFx_lp i)
  have hneg_lp : ∀ i, MemLp (fun ω ↦ (-((C * B) *ᵥ e k ω)) i) 2 μ :=
    fun i ↦ (memLp_mulVec (C * B) (he k) i).neg
  have huncorr_diff : IsVecUncorrelated μ (fun ω ↦ z (k + 1) ω - F *ᵥ xhatF k ω)
      (fun ω ↦ -((C * B) *ᵥ e k ω)) :=
    isVecUncorrelated_neg_right (isVecUncorrelated_mulVec_right hdiff_lp (he k)
      (isVecUncorrelated_sub_left (hz_lp (k + 1)) hFx_lp (he k) (hze_uncorr (k + 1) k)
        (isVecUncorrelated_mulVec_left (hxhat k) (he k) (hxhat_e_uncorr k) F)) (C * B))
  have hsub_add : (fun ω ↦ z (k + 1) ω - F *ᵥ xhatF k ω - (C * B) *ᵥ e k ω) =
      fun ω ↦ (z (k + 1) ω - F *ᵥ xhatF k ω) + (-((C * B) *ᵥ e k ω)) := by
    ext ω i; simp [sub_eq_add_neg]
  have hcross_z_Fx : vecCrossCov μ (z (k + 1)) (fun ω ↦ F *ᵥ xhatF k ω) =
      (F * attackStateObsCrossCov calA K Aa Ezz0)ᵀ := by
    rw [← vecCrossCov_transpose, vecCrossCov_mulVec_left_m F (hxhat k) (hz_lp (k + 1)), hExz]
  have hneg_cov : vecCov μ (fun ω ↦ -((C * B) *ᵥ e k ω)) = C * B * Se * Bᵀ * Cᵀ := by
    have hneg_eq : (fun ω ↦ -((C * B) *ᵥ e k ω)) = fun ω ↦ (-(C * B)) *ᵥ e k ω := by
      ext ω i; simp [Matrix.neg_mulVec]
    rw [hneg_eq, vecCov_mulVec (-(C * B)) (he k), he_cov k]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]
  rw [hsub_add, vecCov_add_of_isVecUncorrelated hdiff_lp hneg_lp huncorr_diff,
    vecCov_sub_general (hz_lp (k + 1)) hFx_lp,
    vecCov_attackObsSeq hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr (k + 1),
    vecCov_mulVec F (hxhat k), hExx, hcross_z_Fx, Matrix.transpose_transpose, hneg_cov,
    attackInnovCov_def]
  dsimp only [calA, Ezz0, F]
  simp only [Matrix.mul_add, Matrix.add_mul]; abel

end StationaryProcessMoments
end StochasticLemma1

/-! ### Section 4: Lag Cross-Covariance Counterexample on Controllable Observable `Fin 2` System -/

section LagCrossCovCounterexample

private lemma posDef_diagonal_fin2 {d : Fin 2 → ℝ} (h0 : 0 < d 0) (h1 : 0 < d 1) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  rcases hne with hx0 | hx1
  · nlinarith [mul_self_pos.mpr hx0, sq_nonneg (x 1)]
  · nlinarith [mul_self_pos.mpr hx1, sq_nonneg (x 0)]

private lemma inv_diagonal_fin2 {d : Fin 2 → ℝ} (h0 : d 0 ≠ 0) (h1 : d 1 ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h0, h1])

/-- **Lag cross-covariance counterexample**: there exists a controllable, observable `Fin 2` MIMO
LQG system with positive definite diagonal weights `Q, R, W, U, Qa, Se`, stabilizing filter and
regulator DARE solutions `P` and `S`, Schur-stable `calA` and `Aa`, and stationary
`Ezz0 = attackObsCov Aa Qa` for which BOTH `attackStateObsCrossCov ≠ paperAttackStateObsCrossCov`
AND `attackInnovCov ≠ paperAttackInnovCov`. -/
theorem exists_lemma1_crossCov_counterexample :
    ∃ (A B C Q R W U P S Aa Qa Se : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧ Qa.PosDef ∧ Se.PosDef ∧
      IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let Ezz0 := attackObsCov Aa Qa
      calA.IsSchurStable ∧ Aa.IsSchurStable ∧
      attackStateObsCrossCov calA K Aa Ezz0 ≠ paperAttackStateObsCrossCov calA K Aa Ezz0 ∧
      attackInnovCov A B C K L Aa Ezz0 Se ≠ paperAttackInnovCov A B C K L Aa Ezz0 Se := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 3, 1]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Aa : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![0, 0]]
  have h1_pos : I₂.PosDef := by
    simpa only [I₂, ← Matrix.diagonal_one] using posDef_diagonal_fin2 one_pos one_pos
  have hQ_pos : Q.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)
  have hP_pos : P.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)
  have hAT : Aᵀ = A := Matrix.isSymm_diagonal _
  have hctrl : Matrix.IsControllable A I₂ :=
    Matrix.isControllable_iff_exists_posDef_controllabilityGramian.mpr
      ⟨1, by simpa [Matrix.controllabilityGramian_succ, Matrix.controllabilityGramian_zero, I₂]
        using h1_pos⟩
  have hobs : Matrix.IsObservable A I₂ := by
    rw [Matrix.isObservable_iff_isControllable_transpose, hAT]; exact hctrl
  have h1_plus_P_inv : (I₂ + P)⁻¹ = Matrix.diagonal ![1 / 3, 1 / 2] := by
    have hsum : I₂ + P = Matrix.diagonal ![3, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [I₂, P, Matrix.diagonal] <;> norm_num
    rw [hsum, inv_diagonal_fin2 (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hP_plus_1_inv : (P + I₂)⁻¹ = Matrix.diagonal ![1 / 3, 1 / 2] := by
    rw [add_comm]; exact h1_plus_P_inv
  have hK_eq : kalmanFilterGain I₂ I₂ P = Matrix.diagonal ![2 / 3, 1 / 2] := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, kalmanInnovCov_def]
    simp only [I₂, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    change P * (P + I₂)⁻¹ = _
    rw [hP_plus_1_inv]; simp only [P, Matrix.diagonal_mul_diagonal]
    ext i j; (fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]); norm_num
  have hL_eq : watermarkLqrGain A I₂ I₂ P = Matrix.diagonal ![-2 / 3, 0] := by
    rw [watermarkLqrGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
    simp only [I₂, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    change -((I₂ + P)⁻¹ * (P * A)) = _
    rw [h1_plus_P_inv]; simp only [P, A, Matrix.diagonal_mul_diagonal]
    ext i j; (fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]); norm_num
  have hricc : Matrix.riccatiStep A I₂ Q I₂ P = P := by
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
    simp only [I₂, hAT, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    change Q + A * P * A - A * P * (I₂ + P)⁻¹ * (P * A) = P
    rw [h1_plus_P_inv]; simp only [A, P, Matrix.diagonal_mul_diagonal]
    ext i j; (fin_cases i <;> fin_cases j <;> simp [Q, Matrix.diagonal]); norm_num
  have hS_dare : Matrix.IsStabilizingDARE A I₂ Q I₂ P := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨hP_pos.posSemidef, hricc, ?_⟩
    rw [← add_mul_watermarkLqrGain, hL_eq]
    have heq : A + I₂ * Matrix.diagonal ![-2 / 3, 0] = Matrix.diagonal ![1 / 3, 0] := by
      ext i j; (fin_cases i <;> fin_cases j <;> simp [A, I₂, Matrix.diagonal]); norm_num
    rw [heq]; exact isSchurStable_diagonal_real (fun i ↦ by fin_cases i <;> norm_num)
  have hP_dare : IsStabilizingFilterDARE A I₂ Q I₂ P := by
    rw [isStabilizingFilterDARE_iff_isStabilizingDARE_transpose h1_pos.isHermitian.isSymm, hAT]
    simpa only [I₂, Matrix.transpose_one] using hS_dare
  set K := kalmanFilterGain I₂ I₂ P
  set L := watermarkLqrGain A I₂ I₂ P
  set calA := attackFilterMatrix A I₂ I₂ K L
  set Ezz0 := attackObsCov Aa I₂
  have hcalA_schur : calA.IsSchurStable := by
    have hcalA_eq : calA = Matrix.diagonal ![1 / 9, 0] := by
      rw [show calA = attackFilterMatrix A I₂ I₂ K L from rfl, attackFilterMatrix_def, hK_eq, hL_eq]
      ext i j
      (fin_cases i <;> fin_cases j <;>
        simp [A, I₂, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two])
      norm_num
    rw [hcalA_eq]; exact isSchurStable_diagonal_real (fun i ↦ by fin_cases i <;> norm_num)
  have hAa_sq : Aa ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Aa]
  have hAa_schur : Aa.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hAa_sq⟩
  have hAa_pow_ge2 : ∀ k ≥ 2, Aa ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hAa_sq, Matrix.zero_mul]
  have hEzz0_eq : Ezz0 = Matrix.diagonal ![5 / 4, 1] := by
    rw [show Ezz0 = attackObsCov Aa I₂ from rfl, attackObsCov_def, Matrix.steinSeries_def,
      tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        rw [Matrix.transpose_transpose,
          hAa_pow_ge2 k (by simp only [Finset.mem_range, not_lt] at hk; exact hk),
          Matrix.zero_mul, Matrix.zero_mul]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.transpose_transpose,
      pow_zero, pow_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Aa, I₂, Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply]; norm_num)
  have hExz_true : attackStateObsCrossCov calA K Aa Ezz0 = Matrix.of ![![0, 0], ![1 / 4, 0]] := by
    rw [attackStateObsCrossCov_def, tsum_eq_single 0 fun i hi ↦ by
      rw [← Matrix.transpose_pow, hAa_pow_ge2 (i + 1) (by omega), Matrix.transpose_zero,
        Matrix.mul_zero]]
    simp only [pow_zero, Matrix.one_mul, hK_eq, hEzz0_eq]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Aa, Matrix.diagonal]); norm_num
  have hExz_paper : paperAttackStateObsCrossCov calA K Aa Ezz0 =
      Matrix.of ![![0, 1 / 3], ![0, 0]] := by
    rw [paperAttackStateObsCrossCov_def, tsum_eq_single 0 fun i hi ↦ by
      rw [hAa_pow_ge2 (i + 1) (by omega), Matrix.mul_zero, Matrix.zero_mul]]
    simp only [pow_zero, Matrix.one_mul, hK_eq, hEzz0_eq]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Aa, Matrix.diagonal]); norm_num
  have hcross_ne : attackStateObsCrossCov calA K Aa Ezz0 ≠
      paperAttackStateObsCrossCov calA K Aa Ezz0 := by
    intro heq; have h01 := congrFun (congrFun heq 0) 1
    rw [hExz_true, hExz_paper] at h01; norm_num at h01
  have hinnov_ne : attackInnovCov A I₂ I₂ K L Aa Ezz0 I₂ ≠
      paperAttackInnovCov A I₂ I₂ K L Aa Ezz0 I₂ := by
    have hF_eq : I₂ * (A + I₂ * L) = Matrix.diagonal ![1 / 3, 0] := by
      rw [hL_eq]; ext i j; (fin_cases i <;> fin_cases j <;> simp [A, I₂, Matrix.diagonal]); norm_num
    have hFXF_01 : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
        (Matrix.diagonal ![(1 / 3 : ℝ), 0] * X * (Matrix.diagonal ![(1 / 3 : ℝ), 0])ᵀ) 0 1 = 0 :=
      fun X ↦ by simp [Matrix.mul_apply, Matrix.diagonal]
    intro heq; have h01 := congrFun (congrFun heq 0) 1
    rw [attackInnovCov_def, paperAttackInnovCov_def] at h01
    dsimp only at h01
    change (Ezz0 - (I₂ * (A + I₂ * L)) * attackStateObsCrossCov calA K Aa Ezz0 -
        ((I₂ * (A + I₂ * L)) * attackStateObsCrossCov calA K Aa Ezz0)ᵀ +
        I₂ * I₂ * I₂ * I₂ᵀ * I₂ᵀ +
        (I₂ * (A + I₂ * L)) * attackStateCovZ calA K Aa Ezz0 * (I₂ * (A + I₂ * L))ᵀ +
        (I₂ * (A + I₂ * L)) * attackStateCovE calA I₂ I₂ K I₂ * (I₂ * (A + I₂ * L))ᵀ) 0 1 =
      (Ezz0 - (I₂ * (A + I₂ * L)) * paperAttackStateObsCrossCov calA K Aa Ezz0 -
        ((I₂ * (A + I₂ * L)) * paperAttackStateObsCrossCov calA K Aa Ezz0)ᵀ +
        I₂ * I₂ * I₂ * I₂ᵀ * I₂ᵀ +
        (I₂ * (A + I₂ * L)) * paperAttackStateCovZ calA K Aa Ezz0 * (I₂ * (A + I₂ * L))ᵀ +
        (I₂ * (A + I₂ * L)) * attackStateCovE calA I₂ I₂ K I₂ * (I₂ * (A + I₂ * L))ᵀ) 0 1 at h01
    rw [hF_eq, hExz_true, hExz_paper, hEzz0_eq] at h01
    simp only [Matrix.add_apply, Matrix.sub_apply, hFXF_01, add_zero] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, I₂] at h01
  exact ⟨A, I₂, I₂, Q, I₂, Q, I₂, P, P, Aa, I₂, I₂, hctrl, hobs, hQ_pos, h1_pos, hQ_pos,
    h1_pos, h1_pos, h1_pos, hP_dare, hS_dare, hcalA_schur, hAa_schur, hcross_ne, hinnov_ne⟩

end LagCrossCovCounterexample

/-! ### Section 5: Diagonalizable Lag-One Cross-Covariance Closed Form (`\label{cor:Exzm1}`) -/

section Corollary1p2
variable {nx nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype nm] [DecidableEq nm]

/-- Diagonalizable closed form for `paperAttackStateObsCrossCov`: when `calA` and `Aa` admit
Schur-stable diagonalizations `calA = U_calA * diagonal μ_calA * U_calA⁻¹` and
`Aa = Ua * diagonal μ_a * Ua⁻¹`, `paperAttackStateObsCrossCov` evaluates to
`U_calA * sylvesterDiagCore (U_calA⁻¹ * K * Ua) μ_calA μ_a * Ua⁻¹ * Aa * Ezz0`. -/
theorem paperAttackStateObsCrossCov_eq_of_diagonalizable
    {calA U_calA : Matrix nx nx ℝ} {Aa Ua Ezz0 : Matrix nm nm ℝ} (K : Matrix nx nm ℝ)
    {μ_calA : nx → ℝ} {μ_a : nm → ℝ}
    (hU_calA : IsUnit U_calA.det) (hUa : IsUnit Ua.det)
    (hcalA_diag : calA = U_calA * Matrix.diagonal μ_calA * U_calA⁻¹)
    (hAa_diag : Aa = Ua * Matrix.diagonal μ_a * Ua⁻¹)
    (hμ_calA : ∀ i, |μ_calA i| < 1) (hμ_a : ∀ j, |μ_a j| < 1) :
    paperAttackStateObsCrossCov calA K Aa Ezz0 =
      U_calA * sylvesterDiagCore (U_calA⁻¹ * K * Ua) μ_calA μ_a * Ua⁻¹ * Aa * Ezz0 := by
  obtain ⟨hcalA, hAa, hsylv⟩ :=
    rectSteinSeries_eq_of_diagonalizable K hU_calA hUa hcalA_diag hAa_diag hμ_calA hμ_a
  rw [paperAttackStateObsCrossCov_eq_rectSteinSeries hcalA hAa K Ezz0, hsylv]

/-- Repaired diagonalizable closed form for `attackStateObsCrossCov`: under the exact same
diagonalizations of `calA` and `Aa` (`Aaᵀ = (Ua⁻¹)ᵀ * diagonal μ_a * Uaᵀ`),
`attackStateObsCrossCov` evaluates to
`U_calA * sylvesterDiagCore (U_calA⁻¹ * K * Ezz0 * Aaᵀ * (Ua⁻¹)ᵀ) μ_calA μ_a * Uaᵀ`. -/
theorem attackStateObsCrossCov_eq_of_diagonalizable
    {calA U_calA : Matrix nx nx ℝ} {Aa Ua Ezz0 : Matrix nm nm ℝ} (K : Matrix nx nm ℝ)
    {μ_calA : nx → ℝ} {μ_a : nm → ℝ}
    (hU_calA : IsUnit U_calA.det) (hUa : IsUnit Ua.det)
    (hcalA_diag : calA = U_calA * Matrix.diagonal μ_calA * U_calA⁻¹)
    (hAa_diag : Aa = Ua * Matrix.diagonal μ_a * Ua⁻¹)
    (hμ_calA : ∀ i, |μ_calA i| < 1) (hμ_a : ∀ j, |μ_a j| < 1) :
    attackStateObsCrossCov calA K Aa Ezz0 =
      U_calA * sylvesterDiagCore (U_calA⁻¹ * K * Ezz0 * Aaᵀ * (Ua⁻¹)ᵀ) μ_calA μ_a * Uaᵀ := by
  let Va : Matrix nm nm ℝ := (Ua⁻¹)ᵀ
  have hmul : Va * Uaᵀ = 1 := by
    dsimp [Va]
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Ua hUa, Matrix.transpose_one]
  have hVa_det : IsUnit Va.det := by
    have hdet1 : Va.det * Uaᵀ.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact IsUnit.of_mul_eq_one Uaᵀ.det hdet1
  have hVa_inv : Va⁻¹ = Uaᵀ := Matrix.inv_eq_right_inv hmul
  have hAaT_diag : Aaᵀ = Va * Matrix.diagonal μ_a * Va⁻¹ := by
    rw [hAa_diag, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hVa_inv]
    simp only [Va, Matrix.mul_assoc]
  obtain ⟨_, _, hsylv⟩ := rectSteinSeries_eq_of_diagonalizable (K * Ezz0 * Aaᵀ)
    hU_calA hVa_det hcalA_diag hAaT_diag hμ_calA hμ_a
  rw [attackStateObsCrossCov_eq_rectSteinSeries, hsylv, hVa_inv]
  simp only [Va, Matrix.mul_assoc]

/-- Whenever `Aa * Ezz0 = Ezz0 * Aaᵀ`, the true cross-covariance `attackStateObsCrossCov`
coincides with the diagonalizable closed form
`U_calA * sylvesterDiagCore (U_calA⁻¹ * K * Ua) μ_calA μ_a * Ua⁻¹ * Aa * Ezz0`. -/
theorem attackStateObsCrossCov_eq_paper_diag_of_comm
    {calA U_calA : Matrix nx nx ℝ} {Aa Ua Ezz0 : Matrix nm nm ℝ} (K : Matrix nx nm ℝ)
    {μ_calA : nx → ℝ} {μ_a : nm → ℝ}
    (hU_calA : IsUnit U_calA.det) (hUa : IsUnit Ua.det)
    (hcalA_diag : calA = U_calA * Matrix.diagonal μ_calA * U_calA⁻¹)
    (hAa_diag : Aa = Ua * Matrix.diagonal μ_a * Ua⁻¹)
    (hμ_calA : ∀ i, |μ_calA i| < 1) (hμ_a : ∀ j, |μ_a j| < 1)
    (hcomm : Aa * Ezz0 = Ezz0 * Aaᵀ) :
    attackStateObsCrossCov calA K Aa Ezz0 =
      U_calA * sylvesterDiagCore (U_calA⁻¹ * K * Ua) μ_calA μ_a * Ua⁻¹ * Aa * Ezz0 := by
  rw [attackStateObsCrossCov_eq_paper_of_comm calA K hcomm]
  exact paperAttackStateObsCrossCov_eq_of_diagonalizable K hU_calA hUa hcalA_diag hAa_diag
    hμ_calA hμ_a

end Corollary1p2

end Papers.arxiv_2101_01466
