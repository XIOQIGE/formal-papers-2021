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

public import Papers.arxiv_2101_01466.MimoKld
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.PosDef

/-!
# Innovation-Only Conditioning and Benchmark Neyman–Pearson Detector

Lean 4 formalization of the innovation-only conditional Kullback–Leibler divergence formulas and
Gaussian conditioning gain, together with the stationary Lyapunov watermark covariance, quadratic
test statistic, log-likelihood ratio affine equivalence, stopping time, and average detection delay
of the benchmark Neyman–Pearson detector from `arXiv:2101.01466v1`, proved under standard Lean
axioms.

## Main declarations

- **Innovation-Only Conditional KLD & Conditioning Gain**:
  `onlyInnoGramG`, `posSemidef_onlyInnoGramG`, `onlyInnoLagCov`, `onlyInnoCrossMean`,
  `onlyInnoCrossMean_of_le_two`, `onlyInnoCondCov`, `posSemidef_onlyInnoCondCov_sub`,
  `posDef_onlyInnoCondCov`, `onlyInnoKLDFormula`, `optCusumExpectedKLD_add_posSemidef_le`,
  `optCusumExpectedKLD_onlyInnoCondCov_le`, `onlyInnoKLDFormula_le_optCusumExpectedKLD_of_le_two`,
  `integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq`,
  `integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq_onlyInnoKLDFormula_of_le_two`,
  `exists_remark8_onlyInnoKLDFormula_gt_optCusumExpectedKLD_counterexample`.
- **Benchmark Neyman–Pearson Detector**:
  `npWatermarkLyapunov`, `npWatermarkLyapunov_lyapunov`, `eq_npWatermarkLyapunov_of_lyapunov`,
  `posSemidef_npWatermarkLyapunov`, `npWatermarkCov`, `posSemidef_npWatermarkCov`,
  `posDef_add_npWatermarkCov`, `npMeanSeries`, `npStatistic`,
  `log_div_multivariateGaussianPDFReal_eq_npStatistic`, `npStatistic_eq_two_mul_log_div_pdf_add`,
  `npStatistic_ge_iff_log_div_pdf_ge`, `npStoppingTime`, `npStoppingTime_eq_hittingAfter`,
  `isStoppingTime_npStoppingTime`, `npAvgDetectionDelayENNReal`, `npAvgDetectionDelay`,
  `npAvgDetectionDelay_eq_avgRunLength`, `npAvgDetectionDelay_eq_integral`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{eqn:th_kld_only_inno}`: `onlyInnoGramG`, `posSemidef_onlyInnoGramG`, `onlyInnoLagCov`,
  `onlyInnoCrossMean`, `onlyInnoCrossMean_of_le_two`, `onlyInnoCondCov`,
  `posSemidef_onlyInnoCondCov_sub`, `posDef_onlyInnoCondCov`, `onlyInnoKLDFormula`,
  `optCusumExpectedKLD_add_posSemidef_le`, `optCusumExpectedKLD_onlyInnoCondCov_le`,
  `onlyInnoKLDFormula_le_optCusumExpectedKLD_of_le_two`,
  `integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq`,
  `integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq_onlyInnoKLDFormula_of_le_two`,
  `exists_remark8_onlyInnoKLDFormula_gt_optCusumExpectedKLD_counterexample`.
- `\label{eqn:g_np}`, `\label{eqn:ADD_NP}`: `npWatermarkLyapunov`, `npWatermarkLyapunov_lyapunov`,
  `eq_npWatermarkLyapunov_of_lyapunov`, `posSemidef_npWatermarkLyapunov`, `npWatermarkCov`,
  `posSemidef_npWatermarkCov`, `posDef_add_npWatermarkCov`, `npMeanSeries`, `npStatistic`,
  `log_div_multivariateGaussianPDFReal_eq_npStatistic`, `npStatistic_eq_two_mul_log_div_pdf_add`,
  `npStatistic_ge_iff_log_div_pdf_ge`, `npStoppingTime`, `npAvgDetectionDelay`,
  `npAvgDetectionDelay_eq_integral`.

## Formalization notes

- **Remark 10 (Eq. (56), `physical_watermarking_vector_case.tex:577-603`)**:
  Remark 10 claims that conditioning only on past innovations yields expected KL divergence
  `onlyInnoKLDFormula` (Eq. (56)) strictly/weakly below the joint-history
  optimal CUSUM expected KL divergence `optCusumExpectedKLD Sγ Sγ_tilde Qa`
  (Theorem 2). While the true conditional Gaussian variance `onlyInnoCondCov` satisfies
  `onlyInnoCondCov ≥ Qa` and hence always decreases the true expected KL divergence
  (`optCusumExpectedKLD_onlyInnoCondCov_le`, and hence `onlyInnoKLDFormula ≤ optCusumExpectedKLD`
  at `k ≤ 2` where `onlyInnoCrossMean` vanishes,
  `onlyInnoKLDFormula_le_optCusumExpectedKLD_of_le_two`), the printed `- Eμ - Eμᵀ` cross-moment
  correction in Eq. (56) (`onlyInnoCrossMean`) can be negative definite for
  `k ≥ 3` because `onlyInnoLagCov` carries a minus sign, inflating `-tr(Σ_γ⁻¹ (Eμ + Eμᵀ))` enough
  to exceed `optCusumExpectedKLD Sγ Sγ_tilde Qa` as well as the true expected KL divergence of
  conditioning on past innovations alone
  (`integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq`).
  This discrepancy is proved on a controllable, observable `Fin 2` LQG system with stabilizing DARE
  solutions at `k = 3` in `exists_remark8_onlyInnoKLDFormula_gt_optCusumExpectedKLD_counterexample`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2101_01466

/-! ### 1. Innovation-Only Conditioning and Gaussian Conditioning Gain -/

section OnlyInnovationConditioning

section GramianDef
variable {nx np : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- Finite-horizon closed-loop watermark Gramian
$G_k = \sum_{i=2}^{k-1} (A + B L)^{i-1} B \Sigma_e B^\top ((A + B L)^{i-1})^\top$ in the
innovation-only conditional covariance expansion. -/
def onlyInnoGramG (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (L : Matrix np nx ℝ)
    (Se : Matrix np np ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  ∑ i ∈ Finset.Icc 2 (k - 1),
    ((A + B * L) ^ (i - 1)) * B * Se * Bᵀ * (((A + B * L) ^ (i - 1))ᵀ)

/-- Definitional unfolding of `onlyInnoGramG`. -/
theorem onlyInnoGramG_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (L : Matrix np nx ℝ)
    (Se : Matrix np np ℝ) (k : ℕ) :
    onlyInnoGramG A B L Se k =
      ∑ i ∈ Finset.Icc 2 (k - 1),
        ((A + B * L) ^ (i - 1)) * B * Se * Bᵀ * (((A + B * L) ^ (i - 1))ᵀ) := by rfl

/-- Positive semidefiniteness of `onlyInnoGramG A B L Se k` when `Se` is positive semidefinite. -/
theorem posSemidef_onlyInnoGramG (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (L : Matrix np nx ℝ)
    {Se : Matrix np np ℝ} (hSe : Se.PosSemidef) (k : ℕ) :
    (onlyInnoGramG A B L Se k).PosSemidef := by
  rw [onlyInnoGramG_def]
  refine Matrix.posSemidef_sum _ fun i _ ↦ ?_
  have hfac : ((A + B * L) ^ (i - 1)) * B * Se * Bᵀ * (((A + B * L) ^ (i - 1))ᵀ) =
      (((A + B * L) ^ (i - 1)) * B) * Se * (((A + B * L) ^ (i - 1)) * B)ᴴ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  exact hfac ▸ hSe.mul_mul_conjTranspose_same _

end GramianDef

section LagAndCondCov
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm]

/-- Lag-$j$ innovation–watermark cross-covariance matrix
$E_{\gamma e}(j) = -C(A + B L)\mathcal{A}^{j-2}(I - K C) B \Sigma_e$ for $j > 1$, and $0$ for
$j \le 1$. -/
def onlyInnoLagCov (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Se : Matrix np np ℝ) (j : ℕ) : Matrix nm np ℝ :=
  if 1 < j then
    -(C * (A + B * L) * (attackFilterMatrix A B C K L ^ (j - 2)) * (1 - K * C) * B * Se)
  else
    0

/-- Definitional unfolding of `onlyInnoLagCov`. -/
theorem onlyInnoLagCov_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Se : Matrix np np ℝ) (j : ℕ) :
    onlyInnoLagCov A B C K L Se j =
      if 1 < j then
        -(C * (A + B * L) * (attackFilterMatrix A B C K L ^ (j - 2)) * (1 - K * C) * B * Se)
      else
        0 := by rfl

@[simp, grind =]
lemma onlyInnoLagCov_of_le_one (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Se : Matrix np np ℝ) {j : ℕ} (hj : j ≤ 1) :
    onlyInnoLagCov A B C K L Se j = 0 := by
  simp [onlyInnoLagCov_def, Nat.not_lt.mpr hj]

@[simp, grind =]
lemma onlyInnoLagCov_of_gt_one (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Se : Matrix np np ℝ) {j : ℕ} (hj : 1 < j) :
    onlyInnoLagCov A B C K L Se j =
      -(C * (A + B * L) * (attackFilterMatrix A B C K L ^ (j - 2)) * (1 - K * C) * B * Se) := by
  simp [onlyInnoLagCov_def, hj]

/-- Cross-moment correction matrix $E_\mu$ for the innovation-only conditional CUSUM detector at
epoch $k$. -/
def onlyInnoCrossMean (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ)
    (Se : Matrix np np ℝ) (k : ℕ) : Matrix nm nm ℝ :=
  let D := Aa * C - C * (A + B * L)
  D * (∑ j ∈ Finset.Icc 1 (k - 1), ∑ i ∈ Finset.Icc 2 (j + 1),
      ((A + B * L) ^ (i - 1)) * K * onlyInnoLagCov A B C K L Se (j + 1 - i) *
        Bᵀ * (((A + B * L) ^ (j - 1))ᵀ)) * Dᵀ +
    (Aa - C * (A + B * L) * K) * (∑ j ∈ Finset.Icc 1 (k - 1),
      onlyInnoLagCov A B C K L Se j * Bᵀ * (((A + B * L) ^ (j - 1))ᵀ)) * Dᵀ

/-- Definitional unfolding of `onlyInnoCrossMean`. -/
theorem onlyInnoCrossMean_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ)
    (Se : Matrix np np ℝ) (k : ℕ) :
    onlyInnoCrossMean A B C K L Aa Se k =
      let D := Aa * C - C * (A + B * L)
      D * (∑ j ∈ Finset.Icc 1 (k - 1), ∑ i ∈ Finset.Icc 2 (j + 1),
          ((A + B * L) ^ (i - 1)) * K * onlyInnoLagCov A B C K L Se (j + 1 - i) *
            Bᵀ * (((A + B * L) ^ (j - 1))ᵀ)) * Dᵀ +
        (Aa - C * (A + B * L) * K) * (∑ j ∈ Finset.Icc 1 (k - 1),
          onlyInnoLagCov A B C K L Se j * Bᵀ * (((A + B * L) ^ (j - 1))ᵀ)) * Dᵀ := by rfl

/-- For initial epochs `k ≤ 2`, the lag cross-moment correction `onlyInnoCrossMean` vanishes. -/
theorem onlyInnoCrossMean_of_le_two (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ)
    (Se : Matrix np np ℝ) {k : ℕ} (hk : k ≤ 2) :
    onlyInnoCrossMean A B C K L Aa Se k = 0 := by
  rw [onlyInnoCrossMean_def]
  dsimp only
  have h1 : ∑ j ∈ Finset.Icc 1 (k - 1), ∑ i ∈ Finset.Icc 2 (j + 1),
      ((A + B * L) ^ (i - 1)) * K * onlyInnoLagCov A B C K L Se (j + 1 - i) *
        Bᵀ * (((A + B * L) ^ (j - 1))ᵀ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    have hj_le : j ≤ 1 := (Finset.mem_Icc.mp hj).2.trans (by omega)
    have hi_ge : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [onlyInnoLagCov_of_le_one A B C K L Se (by omega)]
    simp
  have h2 : ∑ j ∈ Finset.Icc 1 (k - 1),
      onlyInnoLagCov A B C K L Se j * Bᵀ * (((A + B * L) ^ (j - 1))ᵀ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ 1 := (Finset.mem_Icc.mp hj).2.trans (by omega)
    rw [onlyInnoLagCov_of_le_one A B C K L Se hj_le]
    simp
  rw [h1, h2]
  simp

/-- Innovation-only conditional covariance matrix
$\Sigma_{\widetilde{\gamma}_k \mid \{\bar{\gamma}\}_1^{k-1}} = Q_a + (A_a C - C(A + B L)) G_k
(A_a C - C(A + B L))^\top + C B \Sigma_e B^\top C^\top$. -/
def onlyInnoCondCov (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (L : Matrix np nx ℝ) (Aa Qa : Matrix nm nm ℝ) (Se : Matrix np np ℝ) (k : ℕ) :
    Matrix nm nm ℝ :=
  let D := Aa * C - C * (A + B * L)
  Qa + D * onlyInnoGramG A B L Se k * Dᵀ + C * B * Se * Bᵀ * Cᵀ

/-- Definitional unfolding of `onlyInnoCondCov`. -/
theorem onlyInnoCondCov_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (L : Matrix np nx ℝ) (Aa Qa : Matrix nm nm ℝ) (Se : Matrix np np ℝ) (k : ℕ) :
    onlyInnoCondCov A B C L Aa Qa Se k =
      let D := Aa * C - C * (A + B * L)
      Qa + D * onlyInnoGramG A B L Se k * Dᵀ + C * B * Se * Bᵀ * Cᵀ := by rfl

end LagAndCondCov

section CondCovOrder
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm]

/-- Loewner dominance `onlyInnoCondCov A B C L Aa Qa Se k - Qa ≥ 0` whenever `Se.PosSemidef`. -/
theorem posSemidef_onlyInnoCondCov_sub (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ) (Aa Qa : Matrix nm nm ℝ)
    {Se : Matrix np np ℝ} (hSe : Se.PosSemidef) (k : ℕ) :
    (onlyInnoCondCov A B C L Aa Qa Se k - Qa).PosSemidef := by
  let D := Aa * C - C * (A + B * L)
  have h1 : (D * onlyInnoGramG A B L Se k * Dᵀ).PosSemidef :=
    (posSemidef_onlyInnoGramG A B L hSe k).mul_mul_conjTranspose_same D
  have h2 : (C * B * Se * Bᵀ * Cᵀ).PosSemidef := by
    have hfac : C * B * Se * Bᵀ * Cᵀ = (C * B) * Se * (C * B)ᴴ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
    exact hfac ▸ hSe.mul_mul_conjTranspose_same (C * B)
  have hsub : onlyInnoCondCov A B C L Aa Qa Se k - Qa =
      D * onlyInnoGramG A B L Se k * Dᵀ + C * B * Se * Bᵀ * Cᵀ := by
    rw [onlyInnoCondCov_def]; dsimp only; abel
  exact hsub ▸ h1.add h2

/-- Positive definiteness of `onlyInnoCondCov` when `Qa.PosDef` and `Se.PosSemidef`. -/
theorem posDef_onlyInnoCondCov (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ) {Qa : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hQa : Qa.PosDef) (hSe : Se.PosSemidef) (k : ℕ) :
    (onlyInnoCondCov A B C L Aa Qa Se k).PosDef :=
  Matrix.posDef_of_posDef_of_posSemidef_sub hQa
    (posSemidef_onlyInnoCondCov_sub A B C L Aa Qa hSe k)

end CondCovOrder

section ConditioningGain
variable {nx np nm : Type*} [Fintype nm] [DecidableEq nm]

/-- **Gaussian conditioning gain theorem**: for any innovation-only conditional covariance
`S_innov_cond = Qa + ΔS` with `Qa.PosDef`, `Sγ.PosDef`, and `ΔS.PosSemidef`, further conditioning
on the watermark history increases `optCusumExpectedKLD` by the exact nonnegative log-determinant
gain `2⁻¹ * Real.log ((Qa + ΔS).det / Qa.det) ≥ 0`. -/
theorem optCusumExpectedKLD_add_posSemidef_le (Sγ_tilde : Matrix nm nm ℝ)
    {Sγ Qa ΔS : Matrix nm nm ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (hΔS : ΔS.PosSemidef) :
    optCusumExpectedKLD Sγ Sγ_tilde Qa - optCusumExpectedKLD Sγ Sγ_tilde (Qa + ΔS) =
        2⁻¹ * Real.log ((Qa + ΔS).det / Qa.det) ∧
      0 ≤ 2⁻¹ * Real.log ((Qa + ΔS).det / Qa.det) ∧
      optCusumExpectedKLD Sγ Sγ_tilde (Qa + ΔS) ≤ optCusumExpectedKLD Sγ Sγ_tilde Qa := by
  have hScond : (Qa + ΔS).PosDef := hQa.add_posSemidef hΔS
  have hsub : (Qa + ΔS - Qa).PosSemidef := by simpa using hΔS
  have hdiff := optCusumExpectedKLD_sub_optCusumExpectedKLD Sγ Sγ_tilde
    hSγ.det_pos.ne' hQa.det_pos.ne' hScond.det_pos.ne'
  have hlog_nn : 0 ≤ Real.log ((Qa + ΔS).det / Qa.det) :=
    Real.log_nonneg ((one_le_div hQa.det_pos).mpr (det_le_det_of_sub_posSemidef hQa hsub))
  have hgain_nn : 0 ≤ 2⁻¹ * Real.log ((Qa + ΔS).det / Qa.det) := by positivity
  exact ⟨hdiff, hgain_nn, by linarith⟩

section FullPlantGain
variable [Fintype nx] [DecidableEq nx] [Fintype np]

/-- Closed-form innovation-only expected KL functional
$\frac{1}{2}\{\mathrm{tr}(\Sigma_\gamma^{-1}(\Sigma_{\widetilde{\gamma}} - E_\mu - E_\mu^\top)) -
m - \log(|\Sigma_{\widetilde{\gamma}_k \mid \{\bar{\gamma}\}_1^{k-1}}| / |\Sigma_\gamma|)\}$. -/
noncomputable def onlyInnoKLDFormula (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    (Aa Qa : Matrix nm nm ℝ) (Se : Matrix np np ℝ) (Sγ Sγ_tilde : Matrix nm nm ℝ) (k : ℕ) : ℝ :=
  let Eμ := onlyInnoCrossMean A B C K L Aa Se k
  let Scond := onlyInnoCondCov A B C L Aa Qa Se k
  2⁻¹ * ((Sγ⁻¹ * (Sγ_tilde - Eμ - Eμᵀ)).trace - (Fintype.card nm : ℝ) -
    Real.log (Scond.det / Sγ.det))

/-- Definitional unfolding of `onlyInnoKLDFormula`. -/
theorem onlyInnoKLDFormula_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    (Aa Qa : Matrix nm nm ℝ) (Se : Matrix np np ℝ) (Sγ Sγ_tilde : Matrix nm nm ℝ) (k : ℕ) :
    onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde k =
      let Eμ := onlyInnoCrossMean A B C K L Aa Se k
      let Scond := onlyInnoCondCov A B C L Aa Qa Se k
      2⁻¹ * ((Sγ⁻¹ * (Sγ_tilde - Eμ - Eμᵀ)).trace - (Fintype.card nm : ℝ) -
        Real.log (Scond.det / Sγ.det)) := by rfl

/-- Conditioning on the watermark sequence dominates innovation-only variance
`onlyInnoCondCov`: `optCusumExpectedKLD Sγ Sγ_tilde (onlyInnoCondCov ...) ≤
optCusumExpectedKLD Sγ Sγ_tilde Qa` whenever `Qa.PosDef`, `Sγ.PosDef`, and `Se.PosSemidef`. -/
theorem optCusumExpectedKLD_onlyInnoCondCov_le (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ)
    {Qa Sγ : Matrix nm nm ℝ} (Sγ_tilde : Matrix nm nm ℝ) {Se : Matrix np np ℝ}
    (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (hSe : Se.PosSemidef) (k : ℕ) :
    optCusumExpectedKLD Sγ Sγ_tilde (onlyInnoCondCov A B C L Aa Qa Se k) ≤
      optCusumExpectedKLD Sγ Sγ_tilde Qa := by
  let ΔS := onlyInnoCondCov A B C L Aa Qa Se k - Qa
  have hΔS : ΔS.PosSemidef := posSemidef_onlyInnoCondCov_sub A B C L Aa Qa hSe k
  have heq : Qa + ΔS = onlyInnoCondCov A B C L Aa Qa Se k := add_sub_cancel _ _
  exact heq ▸ (optCusumExpectedKLD_add_posSemidef_le Sγ_tilde hQa hSγ hΔS).2.2

/-- For initial epochs `k ≤ 2`, `onlyInnoKLDFormula` reduces to `optCusumExpectedKLD` at
`onlyInnoCondCov` and is bounded above by `optCusumExpectedKLD Sγ Sγ_tilde Qa`. -/
theorem onlyInnoKLDFormula_le_optCusumExpectedKLD_of_le_two (A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    (Aa : Matrix nm nm ℝ) {Qa Sγ : Matrix nm nm ℝ} (Sγ_tilde : Matrix nm nm ℝ)
    {Se : Matrix np np ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (hSe : Se.PosSemidef)
    {k : ℕ} (hk : k ≤ 2) :
    onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde k ≤
      optCusumExpectedKLD Sγ Sγ_tilde Qa := by
  have heq : onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde k =
      optCusumExpectedKLD Sγ Sγ_tilde (onlyInnoCondCov A B C L Aa Qa Se k) := by
    rw [onlyInnoKLDFormula_def, optCusumExpectedKLD_def]
    dsimp only
    rw [onlyInnoCrossMean_of_le_two A B C K L Aa Se hk]
    simp
  rw [heq]
  exact optCusumExpectedKLD_onlyInnoCondCov_le A B C L Aa Sγ_tilde hQa hSγ hSe k

/-- Probabilistic KL divergence connection for innovation-only conditioning: whenever `Qa.PosDef`,
`Sγ.PosDef`, `Se.PosSemidef`, and a square-integrable conditional mean `μ_inno : Ω → nm → ℝ` on
a probability space satisfies `onlyInnoCondCov A B C L Aa Qa Se k + vecSecondMoment μ μ_inno =
Sγ_tilde`, the expected Gaussian KL divergence equals `optCusumExpectedKLD Sγ Sγ_tilde
(onlyInnoCondCov A B C L Aa Qa Se k)`. -/
theorem integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ)
    (Aa : Matrix nm nm ℝ) {Qa Sγ : Matrix nm nm ℝ} (Sγ_tilde : Matrix nm nm ℝ)
    {Se : Matrix np np ℝ} (k : ℕ) (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (hSe : Se.PosSemidef)
    {μ_inno : Ω → nm → ℝ} (hμ_lp : ∀ i, MemLp (fun ω ↦ μ_inno ω i) 2 μ)
    (hcov : onlyInnoCondCov A B C L Aa Qa Se k + vecSecondMoment μ μ_inno = Sγ_tilde) :
    ∫ ω, (klDiv (multivariateGaussian (WithLp.toLp 2 (μ_inno ω))
          (onlyInnoCondCov A B C L Aa Qa Se k))
        (multivariateGaussian 0 Sγ)).toReal ∂μ =
      optCusumExpectedKLD Sγ Sγ_tilde (onlyInnoCondCov A B C L Aa Qa Se k) :=
  integral_toReal_klDiv_multivariateGaussian_eq_optCusumExpectedKLD
    (posDef_onlyInnoCondCov A B C L Aa hQa hSe k) hSγ hμ_lp hcov

/-- At initial epochs `k ≤ 2`, the expected innovation-only Gaussian KL divergence coincides with
`onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde k`. -/
theorem integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq_onlyInnoKLDFormula_of_le_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (K : Matrix nx nm ℝ)
    (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ) {Qa Sγ : Matrix nm nm ℝ}
    (Sγ_tilde : Matrix nm nm ℝ) {Se : Matrix np np ℝ} {k : ℕ}
    (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (hSe : Se.PosSemidef) (hk : k ≤ 2)
    {μ_inno : Ω → nm → ℝ} (hμ_lp : ∀ i, MemLp (fun ω ↦ μ_inno ω i) 2 μ)
    (hcov : onlyInnoCondCov A B C L Aa Qa Se k + vecSecondMoment μ μ_inno = Sγ_tilde) :
    ∫ ω, (klDiv (multivariateGaussian (WithLp.toLp 2 (μ_inno ω))
          (onlyInnoCondCov A B C L Aa Qa Se k))
        (multivariateGaussian 0 Sγ)).toReal ∂μ =
      onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde k := by
  rw [integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq A B C L Aa Sγ_tilde k hQa hSγ
      hSe hμ_lp hcov,
    onlyInnoKLDFormula_def, optCusumExpectedKLD_def]
  dsimp only
  rw [onlyInnoCrossMean_of_le_two A B C K L Aa Se hk]
  simp

end FullPlantGain

end ConditioningGain

section Remark8Counterexample

private lemma posDef_smul_one_fin2 {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma inv_smul_one_fin2 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul])

/-- **Remark 10 (Eq. (56)) counterexample at `k = 3`**: there exists a
controllable, observable `Fin 2` MIMO LQG plant with `C * B ≠ 0`, positive definite weights
`Q, R, W, U, Qa, Se`, stabilizing filter and regulator DARE solutions `P` and `S`, and Schur-stable
`calA` and `Aa` for which `onlyInnoKLDFormula ... 3 > optCusumExpectedKLD Sγ Sγ_tilde Qa`
strictly. -/
theorem exists_remark8_onlyInnoKLDFormula_gt_optCusumExpectedKLD_counterexample :
    ∃ (A B C Q R W U P S Aa Qa Se : Matrix (Fin 2) (Fin 2) ℝ),
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let Ezz0 := attackObsCov Aa Qa
      let Sγ := kalmanInnovCov C R P
      let Sγ_tilde := attackInnovCov A B C K L Aa Ezz0 Se
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧ C * B ≠ 0 ∧
        Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧ Qa.PosDef ∧ Se.PosDef ∧
        IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
        calA.IsSchurStable ∧ Aa.IsSchurStable ∧
        optCusumExpectedKLD Sγ Sγ_tilde Qa <
          onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde 3 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • I₂
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (7 / 800 : ℝ) • I₂
  let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • I₂
  let W : Matrix (Fin 2) (Fin 2) ℝ := (7 / 8 : ℝ) • I₂
  let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • I₂
  let Qa : Matrix (Fin 2) (Fin 2) ℝ := (100 : ℝ) • I₂
  have hI₂_pd : I₂.PosDef := Matrix.PosDef.one
  have hQ_pd : Q.PosDef := posDef_smul_one_fin2 (by norm_num)
  have hR_pd : R.PosDef := posDef_smul_one_fin2 (by norm_num)
  have hW_pd : W.PosDef := posDef_smul_one_fin2 (by norm_num)
  have hP_pd : P.PosDef := posDef_smul_one_fin2 (by norm_num)
  have hQa_pd : Qa.PosDef := posDef_smul_one_fin2 (by norm_num)
  have hI₂_ne : I₂ * I₂ ≠ 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0; simp [I₂] at h00
  have hctrl : Matrix.IsControllable A I₂ :=
    Matrix.isControllable_iff_forall_exists_control_zero.mpr fun x ↦
      ⟨1, fun _ ↦ x, by simp [I₂, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]⟩
  have hobs : Matrix.IsObservable A I₂ :=
    Matrix.isObservable_iff_forall_eq_zero.mpr fun x hx ↦ by
      have h0 := hx 0; simpa [I₂] using h0
  have hSγ_eq : kalmanInnovCov I₂ R P = (1 / 50 : ℝ) • I₂ := by
    rw [kalmanInnovCov_def]
    simp only [I₂, R, P, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, ← add_smul]
    norm_num
  have hSγ_inv : (kalmanInnovCov I₂ R P)⁻¹ = (50 : ℝ) • I₂ := by
    rw [hSγ_eq, inv_smul_one_fin2 (by norm_num)]
    norm_num
  have hK_eq : kalmanFilterGain I₂ R P = (1 / 2 : ℝ) • I₂ := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hSγ_inv]
    simp only [I₂, P, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    norm_num
  have hH_inv : (Matrix.lqrControlHessian I₂ I₂ I₂)⁻¹ = (1 / 2 : ℝ) • I₂ := by
    rw [Matrix.lqrControlHessian_def]
    have h2 : I₂ + I₂ᵀ * I₂ * I₂ = (2 : ℝ) • I₂ := by
      simp only [I₂, Matrix.transpose_one, Matrix.mul_one, ← two_smul ℝ]
    rw [h2, inv_smul_one_fin2 (by norm_num)]
    norm_num
  have hL_eq : watermarkLqrGain A I₂ I₂ I₂ = -(1 / 4 : ℝ) • I₂ := by
    rw [watermarkLqrGain_def, Matrix.lqrGain_def, hH_inv]
    simp only [A, I₂, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul, ← neg_smul]
    norm_num
  have hABL_eq : A + I₂ * watermarkLqrGain A I₂ I₂ I₂ = (1 / 4 : ℝ) • I₂ := by
    rw [hL_eq]
    simp only [A, I₂, Matrix.one_mul, ← add_smul]
    norm_num
  have hS_dare : Matrix.IsStabilizingDARE A I₂ W I₂ I₂ := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨hI₂_pd.posSemidef, ?_, ?_⟩
    · rw [Matrix.riccatiStep_def, hH_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, W, I₂] <;> norm_num
    · rw [← add_mul_watermarkLqrGain, hABL_eq]
      exact Matrix.isSchurStable_smul_one (by norm_num)
  have hP_dare : IsStabilizingFilterDARE A I₂ Q R P := by
    rw [isStabilizingFilterDARE_iff]
    refine ⟨hP_pd.posSemidef, ?_, ?_⟩
    · rw [kalmanCovarianceStep_def, ← kalmanInnovCov_def I₂ R P, hSγ_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Q, P, I₂] <;> norm_num
    · rw [hK_eq]
      have hcl : A * (1 - (1 / 2 : ℝ) • I₂ * I₂) = (1 / 4 : ℝ) • I₂ := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [A, I₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hcl]
      exact Matrix.isSchurStable_smul_one (by norm_num)
  set K := kalmanFilterGain I₂ R P
  set L := watermarkLqrGain A I₂ I₂ I₂
  set calA := attackFilterMatrix A I₂ I₂ K L
  set Ezz0 := attackObsCov (0 : Matrix (Fin 2) (Fin 2) ℝ) Qa
  set Sγ := kalmanInnovCov I₂ R P
  set Sγ_tilde := attackInnovCov A I₂ I₂ K L 0 Ezz0 I₂
  have hcalA_eq : calA = (1 / 8 : ℝ) • I₂ := by
    rw [show calA = attackFilterMatrix A I₂ I₂ K L from rfl, attackFilterMatrix_def, hK_eq,
      show A + I₂ * L = (1 / 4 : ℝ) • I₂ from hABL_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [I₂, Matrix.mul_apply] <;> norm_num
  have hcalA_schur : calA.IsSchurStable := by
    rw [hcalA_eq]
    exact Matrix.isSchurStable_smul_one (by norm_num)
  have hAa_schur : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable := Matrix.isSchurStable_zero
  have hG3_eq : onlyInnoGramG A I₂ L I₂ 3 = (1 / 16 : ℝ) • I₂ := by
    rw [onlyInnoGramG_def]
    have hIcc : Finset.Icc 2 (3 - 1) = ({2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_singleton]
    have hpow1 : (A + I₂ * L) ^ (2 - 1) = (1 / 4 : ℝ) • I₂ := by
      simpa using hABL_eq
    rw [hpow1]
    simp only [I₂, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul,
      smul_smul]
    norm_num
  have hScond_eq : onlyInnoCondCov A I₂ I₂ L 0 Qa I₂ 3 = (25857 / 256 : ℝ) • I₂ := by
    rw [onlyInnoCondCov_def]
    dsimp only
    rw [hG3_eq, hABL_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I₂, Qa] <;> norm_num
  have hEμ3_eq : onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3 = -(1 / 1024 : ℝ) • I₂ := by
    rw [onlyInnoCrossMean_def]
    dsimp only
    have hIcc2 : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
    have hIcc_j1 : Finset.Icc 2 (1 + 1) = ({2} : Finset ℕ) := by decide
    have hIcc_j2 : Finset.Icc 2 (2 + 1) = ({2, 3} : Finset ℕ) := by decide
    have hlag0 : onlyInnoLagCov A I₂ I₂ K L I₂ 0 = 0 :=
      onlyInnoLagCov_of_le_one A I₂ I₂ K L I₂ (by omega)
    have hlag1 : onlyInnoLagCov A I₂ I₂ K L I₂ 1 = 0 :=
      onlyInnoLagCov_of_le_one A I₂ I₂ K L I₂ le_rfl
    have hlag2 : onlyInnoLagCov A I₂ I₂ K L I₂ 2 = -(1 / 8 : ℝ) • I₂ := by
      rw [onlyInnoLagCov_of_gt_one A I₂ I₂ K L I₂ (by omega)]
      simp only [Nat.sub_self, pow_zero, Matrix.mul_one, hABL_eq, hK_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [I₂] <;> norm_num
    have hD : (0 : Matrix (Fin 2) (Fin 2) ℝ) * I₂ - I₂ * (A + I₂ * L) =
        -(1 / 4 : ℝ) • I₂ := by
      rw [hABL_eq]; simp [I₂]
    have hD' : (0 : Matrix (Fin 2) (Fin 2) ℝ) - I₂ * (A + I₂ * L) * K =
        -(1 / 8 : ℝ) • I₂ := by
      rw [hABL_eq, hK_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [I₂] <;> norm_num
    rw [hIcc2]
    have hsum1 :
        (∑ j ∈ ({1, 2} : Finset ℕ), ∑ i ∈ Finset.Icc 2 (j + 1),
            ((A + I₂ * L) ^ (i - 1)) * K * onlyInnoLagCov A I₂ I₂ K L I₂ (j + 1 - i) *
              I₂ᵀ * (((A + I₂ * L) ^ (j - 1))ᵀ)) = 0 := by
      rw [Finset.sum_pair (by decide), hIcc_j1, hIcc_j2, Finset.sum_singleton,
        Finset.sum_pair (by decide), hlag0, hlag1]
      simp
    have hsum2 :
        (∑ j ∈ ({1, 2} : Finset ℕ),
            onlyInnoLagCov A I₂ I₂ K L I₂ j * I₂ᵀ * (((A + I₂ * L) ^ (j - 1))ᵀ)) =
          -(1 / 32 : ℝ) • I₂ := by
      rw [Finset.sum_pair (by decide), hlag1, Matrix.zero_mul, Matrix.zero_mul, zero_add, hlag2,
        show (2 - 1 : ℕ) = 1 from rfl, pow_one, hABL_eq]
      simp only [I₂, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul,
        smul_smul]
      norm_num
    rw [hsum1, hsum2, hD, hD']
    simp only [I₂, Matrix.mul_zero, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    norm_num
  have htr_diff :
      (Sγ⁻¹ * (Sγ_tilde - onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3 -
          (onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3)ᵀ)).trace -
        (Sγ⁻¹ * Sγ_tilde).trace = 25 / 128 := by
    have hsub :
        Sγ⁻¹ * (Sγ_tilde - onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3 -
            (onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3)ᵀ) - Sγ⁻¹ * Sγ_tilde =
          (25 / 256 : ℝ) • I₂ := by
      rw [← Matrix.mul_sub, show Sγ_tilde - onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3 -
          (onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3)ᵀ - Sγ_tilde =
          -(onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3 +
            (onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3)ᵀ) by abel,
        hEμ3_eq, show Sγ⁻¹ = (50 : ℝ) • I₂ from hSγ_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [I₂] <;> norm_num
    rw [← Matrix.trace_sub, hsub, Matrix.trace_smul, show I₂.trace = 2 by simp [I₂]]
    norm_num
  have hlog_eq :
      Real.log ((onlyInnoCondCov A I₂ I₂ L 0 Qa I₂ 3).det / Sγ.det) -
          Real.log (Qa.det / Sγ.det) =
        2 * Real.log (25857 / 25600 : ℝ) := by
    have hSγ_det : Sγ.det = (1 / 50 : ℝ) ^ 2 := by
      rw [show Sγ = (1 / 50 : ℝ) • I₂ from hSγ_eq, Matrix.det_smul, show I₂.det = 1 by simp [I₂],
        Fintype.card_fin, mul_one]
    have hQa_det : Qa.det = (100 : ℝ) ^ 2 := by
      rw [show Qa = (100 : ℝ) • I₂ from rfl, Matrix.det_smul, show I₂.det = 1 by simp [I₂],
        Fintype.card_fin, mul_one]
    have hScond_det : (onlyInnoCondCov A I₂ I₂ L 0 Qa I₂ 3).det = (25857 / 256 : ℝ) ^ 2 := by
      rw [hScond_eq, Matrix.det_smul, show I₂.det = 1 by simp [I₂], Fintype.card_fin, mul_one]
    have hdiv1 : (onlyInnoCondCov A I₂ I₂ L 0 Qa I₂ 3).det / Sγ.det =
        ((25857 / 256 : ℝ) * 50) ^ 2 := by
      rw [hScond_det, hSγ_det]; ring
    have hdiv2 : Qa.det / Sγ.det = ((100 : ℝ) * 50) ^ 2 := by
      rw [hQa_det, hSγ_det]; ring
    rw [hdiv1, hdiv2, ← Real.log_div (by positivity) (by positivity)]
    have hratio : ((25857 / 256 : ℝ) * 50) ^ 2 / ((100 : ℝ) * 50) ^ 2 =
        (25857 / 25600 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hratio, Real.log_pow]
    norm_num
  have hlog_ub : Real.log (25857 / 25600 : ℝ) ≤ 257 / 25600 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25857 / 25600)
    linarith
  have hdiff_pos : 0 < onlyInnoKLDFormula A I₂ I₂ K L 0 Qa I₂ Sγ Sγ_tilde 3 -
      optCusumExpectedKLD Sγ Sγ_tilde Qa := by
    rw [onlyInnoKLDFormula_def, optCusumExpectedKLD_def]
    dsimp only
    have halg :
        2⁻¹ * ((Sγ⁻¹ * (Sγ_tilde - onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3 -
              (onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3)ᵀ)).trace -
            (Fintype.card (Fin 2) : ℝ) -
            Real.log ((onlyInnoCondCov A I₂ I₂ L 0 Qa I₂ 3).det / Sγ.det)) -
          2⁻¹ * ((Sγ⁻¹ * Sγ_tilde).trace - (Fintype.card (Fin 2) : ℝ) -
            Real.log (Qa.det / Sγ.det)) =
        2⁻¹ * (((Sγ⁻¹ * (Sγ_tilde - onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3 -
              (onlyInnoCrossMean A I₂ I₂ K L 0 I₂ 3)ᵀ)).trace - (Sγ⁻¹ * Sγ_tilde).trace) -
          (Real.log ((onlyInnoCondCov A I₂ I₂ L 0 Qa I₂ 3).det / Sγ.det) -
            Real.log (Qa.det / Sγ.det))) := by ring
    rw [halg, htr_diff, hlog_eq]
    linarith
  exact ⟨A, I₂, I₂, Q, R, W, I₂, P, I₂, 0, Qa, I₂, hctrl, hobs, hI₂_ne, hQ_pd, hR_pd, hW_pd,
    hI₂_pd, hQa_pd, hI₂_pd, hP_dare, hS_dare, hcalA_schur, hAa_schur, by linarith⟩

end Remark8Counterexample

end OnlyInnovationConditioning

/-! ### 2. Benchmark Optimal Neyman–Pearson Detector -/

section OptimalNPDetector

section NPLyapunov
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- Stationary watermark-state Lyapunov covariance $\mathcal{L}_f = \sum_{j=0}^\infty \mathcal{A}^j
(B \Sigma_e B^\top) (\mathcal{A}^\top)^j$ of the benchmark Neyman–Pearson detector. -/
noncomputable def npWatermarkLyapunov (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (Se : Matrix np np ℝ) : Matrix nx nx ℝ :=
  Matrix.steinSeries calAᵀ (B * Se * Bᵀ)

/-- Definitional unfolding of `npWatermarkLyapunov`. -/
theorem npWatermarkLyapunov_def (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (Se : Matrix np np ℝ) :
    npWatermarkLyapunov calA B Se = Matrix.steinSeries calAᵀ (B * Se * Bᵀ) := by rfl

/-- Discrete-time Lyapunov equation $\mathcal{A} \mathcal{L}_f \mathcal{A}^\top + B \Sigma_e B^\top
= \mathcal{L}_f$ for `npWatermarkLyapunov` when `calA` is Schur stable. -/
theorem npWatermarkLyapunov_lyapunov {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (B : Matrix nx np ℝ) (Se : Matrix np np ℝ) :
    calA * npWatermarkLyapunov calA B Se * calAᵀ + B * Se * Bᵀ =
      npWatermarkLyapunov calA B Se := by
  have hstein := hcalA.transpose.steinLinearMap_steinSeries (B * Se * Bᵀ)
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, ← npWatermarkLyapunov_def]
    at hstein
  have heq := sub_eq_iff_eq_add.mp hstein
  rwa [add_comm, eq_comm] at heq

/-- Uniqueness of the solution to $\mathcal{A} \mathcal{L}_f \mathcal{A}^\top + B \Sigma_e B^\top =
\mathcal{L}_f$ when `calA` is Schur stable. -/
theorem eq_npWatermarkLyapunov_of_lyapunov {calA Lf : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {Se : Matrix np np ℝ} (hcalA : calA.IsSchurStable)
    (hLf : calA * Lf * calAᵀ + B * Se * Bᵀ = Lf) :
    Lf = npWatermarkLyapunov calA B Se := by
  rw [npWatermarkLyapunov_def]
  refine hcalA.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  exact sub_eq_of_eq_add' hLf.symm

/-- Positive semidefiniteness of `npWatermarkLyapunov calA B Se` under `calA.IsSchurStable` and
`Se.PosSemidef`. -/
theorem posSemidef_npWatermarkLyapunov {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (B : Matrix nx np ℝ) {Se : Matrix np np ℝ} (hSe : Se.PosSemidef) :
    (npWatermarkLyapunov calA B Se).PosSemidef := by
  rw [npWatermarkLyapunov_def]
  exact hcalA.transpose.posSemidef_steinSeries (hSe.mul_mul_conjTranspose_same B)

/-- Output-projected stationary watermark covariance $\Sigma_f = C \mathcal{L}_f C^\top$ for the
benchmark Neyman–Pearson detector. -/
noncomputable def npWatermarkCov (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (Se : Matrix np np ℝ) : Matrix nm nm ℝ :=
  C * npWatermarkLyapunov calA B Se * Cᵀ

/-- Definitional unfolding of `npWatermarkCov`. -/
theorem npWatermarkCov_def (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (Se : Matrix np np ℝ) :
    npWatermarkCov calA B C Se = C * npWatermarkLyapunov calA B Se * Cᵀ := by rfl

/-- Positive semidefiniteness of `npWatermarkCov calA B C Se` under `calA.IsSchurStable` and
`Se.PosSemidef`. -/
theorem posSemidef_npWatermarkCov {calA : Matrix nx nx ℝ}
    (hcalA : calA.IsSchurStable) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    {Se : Matrix np np ℝ} (hSe : Se.PosSemidef) :
    (npWatermarkCov calA B C Se).PosSemidef :=
  (posSemidef_npWatermarkLyapunov hcalA B hSe).mul_mul_conjTranspose_same C

/-- Positive definiteness of $\Sigma_\gamma + \Sigma_f$ when `Sγ.PosDef`, `calA.IsSchurStable`,
and `Se.PosSemidef`. -/
theorem posDef_add_npWatermarkCov {Sγ : Matrix nm nm ℝ} {calA : Matrix nx nx ℝ}
    (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) {Se : Matrix np np ℝ}
    (hSγ : Sγ.PosDef) (hcalA : calA.IsSchurStable) (hSe : Se.PosSemidef) :
    (Sγ + npWatermarkCov calA B C Se).PosDef :=
  hSγ.add_posSemidef (posSemidef_npWatermarkCov hcalA B C hSe)

/-- Infinite-past watermark mean shift $\mu_{\mathrm{NP},k} = -C \sum_{j=0}^\infty \mathcal{A}^j B
e_{k-j}$ parameterized by the lag-indexed watermark sequence `e_lag j = e_{k-j}`. -/
noncomputable def npMeanSeries (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (e_lag : ℕ → np → ℝ) : nm → ℝ :=
  -(C *ᵥ ∑' j : ℕ, (calA ^ j) *ᵥ (B *ᵥ e_lag j))

/-- Definitional unfolding of `npMeanSeries`. -/
theorem npMeanSeries_def (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix nm nx ℝ) (e_lag : ℕ → np → ℝ) :
    npMeanSeries calA B C e_lag = -(C *ᵥ ∑' j : ℕ, (calA ^ j) *ᵥ (B *ᵥ e_lag j)) := by rfl

end NPLyapunov

section NPStatistic
variable {nm : Type*} [Fintype nm] [DecidableEq nm]

/-- Single-epoch quadratic Neyman–Pearson test statistic
$g_{\mathrm{NP}}(\gamma) = \gamma^\top \Sigma_\gamma^{-1} \gamma - (\gamma - \mu_{\mathrm{NP}})^\top
(\Sigma_\gamma + \Sigma_f)^{-1} (\gamma - \mu_{\mathrm{NP}})$. -/
noncomputable def npStatistic (Sγ Sf : Matrix nm nm ℝ) (μ_NP γ : nm → ℝ) : ℝ :=
  γ ⬝ᵥ (Sγ⁻¹ *ᵥ γ) - (γ - μ_NP) ⬝ᵥ ((Sγ + Sf)⁻¹ *ᵥ (γ - μ_NP))

/-- Definitional unfolding of `npStatistic`. -/
theorem npStatistic_def (Sγ Sf : Matrix nm nm ℝ) (μ_NP γ : nm → ℝ) :
    npStatistic Sγ Sf μ_NP γ =
      γ ⬝ᵥ (Sγ⁻¹ *ᵥ γ) - (γ - μ_NP) ⬝ᵥ ((Sγ + Sf)⁻¹ *ᵥ (γ - μ_NP)) := by rfl

private lemma inner_sub_toEuclideanLin_eq_dotProduct (B : Matrix nm nm ℝ) (x m : nm → ℝ) :
    ⟪WithLp.toLp 2 x - WithLp.toLp 2 m,
      B.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 m)⟫ =
      (x - m) ⬝ᵥ (B *ᵥ (x - m)) := by
  have hsub : WithLp.toLp 2 x - WithLp.toLp 2 m = WithLp.toLp 2 (x - m) := rfl
  rw [hsub, EuclideanSpace.inner_eq_star_dotProduct]
  change star (B *ᵥ (x - m)) ⬝ᵥ (x - m) = (x - m) ⬝ᵥ (B *ᵥ (x - m))
  rw [star_trivial, dotProduct_comm]

/-- **Exact Gaussian log-likelihood ratio representation of `npStatistic`**: for positive-definite
`Sγ` and `Sγ + Sf`, the log-density ratio between $\mathcal{N}(\mu_{\mathrm{NP}}, \Sigma_\gamma +
\Sigma_f)$ and $\mathcal{N}(0, \Sigma_\gamma)$ equals
$\frac{1}{2}(\log(|\Sigma_\gamma| / |\Sigma_\gamma + \Sigma_f|) + g_{\mathrm{NP}}(\gamma))$. -/
theorem log_div_multivariateGaussianPDFReal_eq_npStatistic {Sγ Sf : Matrix nm nm ℝ}
    (hSγ : Sγ.PosDef) (hSγf : (Sγ + Sf).PosDef) (μ_NP γ : nm → ℝ) :
    Real.log (multivariateGaussianPDFReal (WithLp.toLp 2 μ_NP) (Sγ + Sf) (WithLp.toLp 2 γ) /
        multivariateGaussianPDFReal 0 Sγ (WithLp.toLp 2 γ)) =
      2⁻¹ * (Real.log (Sγ.det / (Sγ + Sf).det) + npStatistic Sγ Sf μ_NP γ) := by
  have hp₁ : 0 < multivariateGaussianPDFReal (WithLp.toLp 2 μ_NP) (Sγ + Sf) (WithLp.toLp 2 γ) :=
    multivariateGaussianPDFReal_pos hSγf.det_pos _ _
  have hp₂ : 0 < multivariateGaussianPDFReal 0 Sγ (WithLp.toLp 2 γ) :=
    multivariateGaussianPDFReal_pos hSγ.det_pos _ _
  have hdet₁ : 0 < (Sγ + Sf).det := hSγf.det_pos
  have hdet₂ : 0 < Sγ.det := hSγ.det_pos
  have h0 : (0 : EuclideanSpace ℝ nm) = WithLp.toLp 2 (0 : nm → ℝ) := rfl
  rw [Real.log_div hp₁.ne' hp₂.ne', multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₁ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₂ _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hdet₁, Real.log_rpow hdet₂,
    Real.log_div hdet₂.ne' hdet₁.ne', h0,
    inner_sub_toEuclideanLin_eq_dotProduct (Sγ + Sf)⁻¹ γ μ_NP,
    inner_sub_toEuclideanLin_eq_dotProduct Sγ⁻¹ γ 0, sub_zero, npStatistic_def]
  ring

/-- Affine inversion expressing `npStatistic Sγ Sf μ_NP γ` in terms of the Gaussian log-density
ratio and the constant log-determinant offset `log (|Sγ + Sf| / |Sγ|)`. -/
theorem npStatistic_eq_two_mul_log_div_pdf_add {Sγ Sf : Matrix nm nm ℝ}
    (hSγ : Sγ.PosDef) (hSγf : (Sγ + Sf).PosDef) (μ_NP γ : nm → ℝ) :
    npStatistic Sγ Sf μ_NP γ =
      2 * Real.log (multivariateGaussianPDFReal (WithLp.toLp 2 μ_NP) (Sγ + Sf) (WithLp.toLp 2 γ) /
          multivariateGaussianPDFReal 0 Sγ (WithLp.toLp 2 γ)) +
        Real.log ((Sγ + Sf).det / Sγ.det) := by
  have hlog : Real.log ((Sγ + Sf).det / Sγ.det) = -Real.log (Sγ.det / (Sγ + Sf).det) := by
    rw [Real.log_div hSγf.det_pos.ne' hSγ.det_pos.ne',
      Real.log_div hSγ.det_pos.ne' hSγf.det_pos.ne']
    ring
  rw [log_div_multivariateGaussianPDFReal_eq_npStatistic hSγ hSγf μ_NP γ, hlog]
  ring

/-- Threshold-crossing equivalence between `η ≤ npStatistic Sγ Sf μ_NP γ` and the shifted
Gaussian log-likelihood ratio threshold `(η - log (|Sγ + Sf| / |Sγ|)) / 2`. -/
theorem npStatistic_ge_iff_log_div_pdf_ge {Sγ Sf : Matrix nm nm ℝ}
    (hSγ : Sγ.PosDef) (hSγf : (Sγ + Sf).PosDef) (μ_NP γ : nm → ℝ) (η : ℝ) :
    η ≤ npStatistic Sγ Sf μ_NP γ ↔
      (η - Real.log ((Sγ + Sf).det / Sγ.det)) / 2 ≤
        Real.log (multivariateGaussianPDFReal (WithLp.toLp 2 μ_NP) (Sγ + Sf) (WithLp.toLp 2 γ) /
          multivariateGaussianPDFReal 0 Sγ (WithLp.toLp 2 γ)) := by
  rw [npStatistic_eq_two_mul_log_div_pdf_add hSγ hSγf μ_NP γ]
  constructor <;> intro h <;> linarith

end NPStatistic

section NPStoppingTimeAndDelay
variable {Ω : Type*}

/-- First threshold-crossing time $\tau_{\mathrm{NP}}(\eta)(\omega) = \inf \{k \in \mathbb{N} \mid
g_{\mathrm{NP},k}(\omega) \ge \eta\}$ in `WithTop ℕ`. -/
noncomputable def npStoppingTime (g_NP : ℕ → Ω → ℝ) (η : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | η ≤ g_NP k ω})

/-- Definitional unfolding of `npStoppingTime`. -/
theorem npStoppingTime_def (g_NP : ℕ → Ω → ℝ) (η : ℝ) (ω : Ω) :
    npStoppingTime g_NP η ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | η ≤ g_NP k ω}) := by rfl

/-- `npStoppingTime g_NP η` coincides with `MeasureTheory.hittingAfter g_NP (Set.Ici η) 0`. -/
theorem npStoppingTime_eq_hittingAfter (g_NP : ℕ → Ω → ℝ) (η : ℝ) :
    npStoppingTime g_NP η = hittingAfter g_NP (Set.Ici η) 0 := by
  classical
  have hcast : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.cast_succ, ih]; rfl
  ext ω
  rw [npStoppingTime_def, hittingAfter_def]
  simp only [Nat.zero_le, true_and, mem_Ici]
  split_ifs with h
  · refine le_antisymm (hcast _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact hcast k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {k : ℕ | η ≤ g_NP k ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ h ⟨k, hk⟩
    simp [hemp]

/-- `npStoppingTime g_NP η` is an `ℱ`-stopping time whenever `g_NP` is adapted to `ℱ`. -/
theorem isStoppingTime_npStoppingTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {g_NP : ℕ → Ω → ℝ} (hg : Adapted ℱ g_NP) (η : ℝ) :
    IsStoppingTime ℱ (npStoppingTime g_NP η) :=
  npStoppingTime_eq_hittingAfter g_NP η ▸ hg.isStoppingTime_hittingAfter measurableSet_Ici

section MeasurableNP
variable [MeasurableSpace Ω]

/-- Extended-nonnegative benchmark Neyman–Pearson average detection delay
$\mathbb{E}[\inf \{k \in \mathbb{N} \mid g_{\mathrm{NP},k} \ge \eta\}]$. -/
noncomputable def npAvgDetectionDelayENNReal (P : Measure Ω) (g_NP : ℕ → Ω → ℝ) (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (npStoppingTime g_NP η ω) ∂P

/-- Definitional unfolding of `npAvgDetectionDelayENNReal`. -/
theorem npAvgDetectionDelayENNReal_def (P : Measure Ω) (g_NP : ℕ → Ω → ℝ) (η : ℝ) :
    npAvgDetectionDelayENNReal P g_NP η =
      ∫⁻ ω, ENat.toENNReal (npStoppingTime g_NP η ω) ∂P := by rfl

/-- Real-valued benchmark Neyman–Pearson average detection delay
$\mathrm{ADD}_{\mathrm{NP}} = \mathbb{E}[\inf \{k \in \mathbb{N} \mid g_{\mathrm{NP},k} \ge
\eta\}]$. -/
noncomputable def npAvgDetectionDelay (P : Measure Ω) (g_NP : ℕ → Ω → ℝ) (η : ℝ) : ℝ :=
  (npAvgDetectionDelayENNReal P g_NP η).toReal

/-- Definitional unfolding of `npAvgDetectionDelay`. -/
theorem npAvgDetectionDelay_def (P : Measure Ω) (g_NP : ℕ → Ω → ℝ) (η : ℝ) :
    npAvgDetectionDelay P g_NP η = (npAvgDetectionDelayENNReal P g_NP η).toReal := by rfl

/-- `npAvgDetectionDelay P g_NP η` coincides with `avgRunLength P (npStoppingTime g_NP η)`. -/
theorem npAvgDetectionDelay_eq_avgRunLength (P : Measure Ω) (g_NP : ℕ → Ω → ℝ) (η : ℝ) :
    npAvgDetectionDelay P g_NP η = avgRunLength P (npStoppingTime g_NP η) := by
  rw [npAvgDetectionDelay_def, npAvgDetectionDelayENNReal_def, avgRunLength_def,
    avgRunLengthENNReal_def]

/-- Bochner integral representation of `npAvgDetectionDelay` when `npStoppingTime g_NP η` is
`P`-a.e. finite and integrable. -/
theorem npAvgDetectionDelay_eq_integral {P : Measure Ω} {g_NP : ℕ → Ω → ℝ} {η : ℝ}
    (hfin : ∀ᵐ ω ∂P, npStoppingTime g_NP η ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (((npStoppingTime g_NP η ω).untopA : ℕ) : ℝ)) P) :
    npAvgDetectionDelay P g_NP η = ∫ ω, (((npStoppingTime g_NP η ω).untopA : ℕ) : ℝ) ∂P := by
  rw [npAvgDetectionDelay_eq_avgRunLength]
  exact avgRunLength_eq_integral hfin hint

end MeasurableNP

end NPStoppingTimeAndDelay

end OptimalNPDetector

end Papers.arxiv_2101_01466

end
