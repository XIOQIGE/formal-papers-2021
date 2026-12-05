module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01566.ChannelModel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Karush–Kuhn–Tucker (KKT) Optimality Conditions and Gaussian Degradation

This module formalizes the auxiliary log-ratio expectation $g(y)$, the KKT relative-entropy
difference potential $\Xi(x)$, Gaussian convolution degradation, the output density KL divergence
`wiretapOutputKL` together with its equivalence to `InformationTheory.klDiv` on pushed-forward
Gaussian channels, the data-processing inequality under Gaussian degradation, and the necessary and
sufficient KKT optimality conditions (Lemma 1) from Section II of Barletta and
Dytso, *Scalar Gaussian Wiretap Channel: Properties of the Support Size of the
Secrecy-Capacity-Achieving Distribution* (`arXiv:2109.01566v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_01566.auxFunctionG`, `Papers.arxiv_2109_01566.kktFunctionXi`,
  `Papers.arxiv_2109_01566.wiretapOutputKL`: auxiliary log-ratio expectation $g(y)$, KKT
  potential $\Xi(x)$, and output density Kullback–Leibler divergence
  $\mathsf{D}(f_{Y; Q, \sigma} \| f_{Y; P, \sigma})$.
- `Papers.arxiv_2109_01566.toReal_klDiv_comp_scalarGaussianKernel_eq_wiretapOutputKL`:
  canonical equivalence between `InformationTheory.klDiv` on output laws and `wiretapOutputKL`.
- `Papers.arxiv_2109_01566.gaussianPDF_eq_integral_gaussianReal_sub`,
  `Papers.arxiv_2109_01566.wiretapOutputPDF_eq_integral_gaussianReal_sub`,
  `Papers.arxiv_2109_01566.wiretapOutputKL_le_of_lt`: Gaussian degradation identities and
  data-processing inequality.
- `Papers.arxiv_2109_01566.kktFunctionXi_eq_expectation_auxFunctionG`,
  `Papers.arxiv_2109_01566.support_subset_kkt_zero_set`,
  `Papers.arxiv_2109_01566.isSecrecyCapacityAchieving_iff_kkt`,
  `Papers.arxiv_2109_01566.isSecrecyCapacityAchieving_iff_constrained_and_kkt`: conditional
  expectation representation of $\Xi(x)$, support inclusion, and KKT optimality theorem.

## Source correspondence

- `arxiv.tex`, Section II, Lemma 1 (`\label{lem:KKT}`,
  lines 272–300) and Section III-A, eq. `\label{eq:InclusiongInequality}` (line 433):
  `auxFunctionG` (eq. `\label{eq:functiong}`), `kktFunctionXi`,
  `kktFunctionXi_eq_expectation_auxFunctionG` (eq. `\label{eq:Writing_KKT_as_statistics}`),
  `support_subset_kkt_zero_set` (eq. `\label{eq:InclusiongInequality}`), and
  `isSecrecyCapacityAchieving_iff_kkt` / `isSecrecyCapacityAchieving_iff_constrained_and_kkt`
  (Lemma 1).

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2109_01566

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

section KKTConditions

/-- Auxiliary log-ratio expectation function
$g(y) = \mathbb{E}[\log(f_{Y_2^\star}(y + N) / f_{Y_1^\star}(y))]$ with
$N \sim \mathcal{N}(0, \sigma_2^2 - \sigma_1^2)$. -/
@[expose] noncomputable def auxFunctionG (P_X : Measure ℝ) (σ₁ σ₂ y : ℝ) : ℝ :=
  ∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n) / wiretapOutputPDF P_X σ₁ y)
    ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)

/-- Definitional unfolding of `auxFunctionG`. -/
lemma auxFunctionG_def (P_X : Measure ℝ) (σ₁ σ₂ y : ℝ) : auxFunctionG P_X σ₁ σ₂ y =
      ∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n) / wiretapOutputPDF P_X σ₁ y)
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) := rfl

/-- Decomposition $g(y) = \mathbb{E}[\log f_{Y_2^\star}(y + N)] - \log f_{Y_1^\star}(y)$ under
finite second moment (`MemLp id 2 P_X`) and $\sigma_1, \sigma_2 > 0$. -/
theorem auxFunctionG_eq_integral_sub_log (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (y : ℝ) :
    auxFunctionG P_X σ₁ σ₂ y = (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n))
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) -
      Real.log (wiretapOutputPDF P_X σ₁ y) := by
  rw [auxFunctionG_def,
    show (fun n ↦ Real.log (wiretapOutputPDF P_X σ₂ (y + n) / wiretapOutputPDF P_X σ₁ y)) =
      fun n ↦ Real.log (wiretapOutputPDF P_X σ₂ (y + n)) -
        Real.log (wiretapOutputPDF P_X σ₁ y) by
      ext n
      exact Real.log_div (wiretapOutputPDF_pos P_X hσ₂ (y + n)).ne'
        (wiretapOutputPDF_pos P_X hσ₁ y).ne',
    integral_sub (integrable_log_wiretapOutputPDF_add_gaussianReal P_X hX hσ₂ _ y)
      (integrable_const _), integral_const, probReal_univ, one_smul]

/-- KKT marginal relative-entropy difference potential
$\Xi(x) = \mathsf{D}(f_{Y_1|X}(\cdot|x) \| f_{Y_1^\star}) -
\mathsf{D}(f_{Y_2|X}(\cdot|x) \| f_{Y_2^\star})$. -/
@[expose] noncomputable def kktFunctionXi (P_X : Measure ℝ) (σ₁ σ₂ x : ℝ) : ℝ :=
  condOutputKL P_X σ₁ x - condOutputKL P_X σ₂ x

/-- Definitional unfolding of `kktFunctionXi`. -/
lemma kktFunctionXi_def (P_X : Measure ℝ) (σ₁ σ₂ x : ℝ) :
    kktFunctionXi P_X σ₁ σ₂ x = condOutputKL P_X σ₁ x - condOutputKL P_X σ₂ x := rfl

/-- Continuity of $x \mapsto \Xi(x)$ for any probability measure $P_X$ with finite second moment
(`MemLp id 2 P_X`) and $\sigma_1, \sigma_2 > 0$. -/
theorem continuous_kktFunctionXi (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Continuous (kktFunctionXi P_X σ₁ σ₂) :=
  (continuous_condOutputKL P_X hX hσ₁).sub (continuous_condOutputKL P_X hX hσ₂)

/-- Integrability of `kktFunctionXi P_X σ₁ σ₂` with respect to $Q$ when $Q, P_X$ have finite
second moments and $\sigma_1, \sigma_2 > 0$. -/
theorem integrable_kktFunctionXi (Q P_X : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P_X] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P_X) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) : Integrable (kktFunctionXi P_X σ₁ σ₂) Q :=
  (integrable_condOutputKL Q P_X hQ hP hσ₁).sub (integrable_condOutputKL Q P_X hQ hP hσ₂)

/-- The expectation of $\Xi_{P_X}(x)$ under $P_X$ equals `secrecyRate P_X σ₁ σ₂`. -/
theorem integral_kktFunctionXi_self (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∫ x, kktFunctionXi P_X σ₁ σ₂ x ∂P_X = secrecyRate P_X σ₁ σ₂ := by
  simp_rw [kktFunctionXi_def]
  exact integral_sub (integrable_condOutputKL P_X P_X hX hX hσ₁)
    (integrable_condOutputKL P_X P_X hX hX hσ₂)

/-- Gaussian convolution degradation identity for $0 < \sigma_1 < \sigma_2$:
$\phi_{\sigma_2}(y - x) =
\int \phi_{\sigma_1}(y - x - n)\,\mathrm{d}\mathcal{N}(0, \sigma_2^2 - \sigma_1^2)(n)$. -/
theorem gaussianPDF_eq_integral_gaussianReal_sub {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (x y : ℝ) : gaussianPDF σ₂ (y - x) = ∫ n, gaussianPDF σ₁ (y - x - n)
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  set z := y - x
  have h_sm : ∫ n, gaussianPDF σ₁ (z - n)
      ∂(gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) =
      gaussianSmoothedPDF (gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) (σ₁ ^ 2) z := by
    simp_rw [gaussianSmoothedPDF_def, gaussianPDFReal_eq_gaussianPDF_sub]
  have h_ratio : 1 + (σ₂ ^ 2 - σ₁ ^ 2) * (σ₁ ^ 2)⁻¹ = σ₂ ^ 2 / σ₁ ^ 2 := by
    field_simp [hσ₁.ne']; ring
  have ht : 0 < 1 + ((σ₂ ^ 2 - σ₁ ^ 2).toNNReal : ℝ) * (σ₁ ^ 2)⁻¹ := by
    rw [Real.coe_toNNReal _ hdiff.le, h_ratio]; positivity
  rw [h_sm, gaussianSmoothedPDF_eq_mul_tiltedPartitionZ _ (sq_pos_of_pos hσ₁) z,
    tiltedPartitionZ_gaussianReal _ ht (z / σ₁ ^ 2), Real.coe_toNNReal _ hdiff.le,
    ← gaussianPDF_def, gaussianPDF_of_pos hσ₁ z, gaussianPDF_of_pos hσ₂ z, h_ratio]
  have h_sqrt : (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ *
      (Real.sqrt (σ₂ ^ 2 / σ₁ ^ 2))⁻¹ = (Real.sqrt (2 * Real.pi * σ₂ ^ 2))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]; congr 2; field_simp [hσ₁.ne']
  have h_exp : Real.exp (-z ^ 2 / (2 * σ₁ ^ 2)) *
      Real.exp ((σ₂ ^ 2 - σ₁ ^ 2) * (z / σ₁ ^ 2) ^ 2 / (2 * (σ₂ ^ 2 / σ₁ ^ 2))) =
      Real.exp (-z ^ 2 / (2 * σ₂ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hσ₁.ne', hσ₂.ne']; ring
  rw [mul_mul_mul_comm, h_sqrt, h_exp]

/-- Marginal wiretap output density degradation identity for $0 < \sigma_1 < \sigma_2$:
$f_{Y_2}(y) = \int f_{Y_1}(y - n)\,\mathrm{d}\mathcal{N}(0, \sigma_2^2 - \sigma_1^2)(n)$. -/
theorem wiretapOutputPDF_eq_integral_gaussianReal_sub (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) : wiretapOutputPDF P_X σ₂ y =
      ∫ n, wiretapOutputPDF P_X σ₁ (y - n)
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) := by
  set ν := gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  simp_rw [wiretapOutputPDF_eq_integral, show (fun x ↦ gaussianPDF σ₂ (y - x)) =
      fun x ↦ ∫ n, gaussianPDF σ₁ (y - x - n) ∂ν from
      funext fun x ↦ gaussianPDF_eq_integral_gaussianReal_sub hσ₁ hσ₁₂ x y]
  have hm : Measurable (Function.uncurry fun x n : ℝ ↦ gaussianPDF σ₁ (y - x - n)) := by
    simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
  have hprod : Integrable (Function.uncurry fun x n : ℝ ↦ gaussianPDF σ₁ (y - x - n))
      (P_X.prod ν) :=
    Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹
      (ae_of_all _ fun p ↦ by
        change ‖gaussianPDF σ₁ (y - p.1 - p.2)‖ ≤ _
        rw [Real.norm_of_nonneg (gaussianPDF_nonneg _ _)]
        exact gaussianPDF_le_inv_sqrt hσ₁ _)
  rw [integral_integral_swap hprod]
  exact integral_congr_ae (ae_of_all _ fun n ↦
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [sub_right_comm]))

private lemma integrable_prod_gaussianReal_gaussianPDF_mul_log (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) (x : ℝ) : Integrable (Function.uncurry fun n y ↦
      gaussianPDF σ₁ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ (y + n)))
      ((gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal).prod volume) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂; set ν := gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  set C := smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1
  have hC : 0 ≤ C := smoothedLogDomConst_add_one_nonneg P_X hX hσ₂
  have hm : Measurable (Function.uncurry fun n y ↦
      gaussianPDF σ₁ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ (y + n))) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF σ₁ (p.2 - x)) := by
      simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ Real.log (wiretapOutputPDF P_X σ₂ (p.2 + p.1))) :=
      ((continuous_wiretapOutputPDF P_X hσ₂).log fun u ↦
        (wiretapOutputPDF_pos P_X hσ₂ u).ne').measurable.comp (measurable_snd.add measurable_fst)
    exact hm1.mul hm2
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all ν fun n ↦ integrable_gaussianPDF_mul_log_wiretapOutputPDF_shift P_X hX hσ₁ hσ₂ x n,
      ?_⟩
  set M := ∫ y, (1 + y ^ 2) * gaussianPDF σ₁ (y - x)
  have hdom_n : Integrable (fun n : ℝ ↦ C * (2 + 2 * n ^ 2) * M) ν :=
    (((integrable_const (2 : ℝ)).add
      ((memLp_id_gaussianReal 2).integrable_sq.const_mul 2)).const_mul C).mul_const M
  refine hdom_n.mono' hm.norm.aestronglyMeasurable.integral_prod_right' (ae_of_all ν fun n ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine (integral_mono
    (integrable_gaussianPDF_mul_log_wiretapOutputPDF_shift P_X hX hσ₁ hσ₂ x n).norm
    ((integrable_one_add_sq_mul_gaussianPDF_sub hσ₁ x).const_mul (C * (2 + 2 * n ^ 2)))
    fun y ↦ ?_).trans_eq (integral_const_mul _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _)]
  have hquad : 1 + (y + n) ^ 2 ≤ (2 + 2 * n ^ 2) * (1 + y ^ 2) := by
    nlinarith [sq_nonneg (y - n), sq_nonneg (n * y)]
  exact (mul_le_mul_of_nonneg_left
    ((abs_log_wiretapOutputPDF_le P_X hX hσ₂ (y + n)).trans (mul_le_mul_of_nonneg_left hquad hC))
    (gaussianPDF_nonneg _ _)).trans_eq (by ring)

/-- Conditional expectation representation of $\Xi(x)$ in terms of `auxFunctionG`:
$\Xi(x) = \int g(y) \phi_{\sigma_1}(y - x)\,\mathrm{d}y + \log(\sigma_2 / \sigma_1)$. -/
theorem kktFunctionXi_eq_expectation_auxFunctionG (P_X : Measure ℝ) {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (x : ℝ) :
    kktFunctionXi P_X σ₁ σ₂ x =
      (∫ y, auxFunctionG P_X σ₁ σ₂ y * gaussianPDF σ₁ (y - x)) + Real.log (σ₂ / σ₁) := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  set ν := gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  have h2πe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have h_const : -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ₁ ^ 2) -
      (-(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ₂ ^ 2)) = Real.log (σ₂ / σ₁) := by
    rw [Real.log_mul h2πe.ne' (sq_pos_of_pos hσ₁).ne',
      Real.log_mul h2πe.ne' (sq_pos_of_pos hσ₂).ne',
      Real.log_pow, Real.log_pow, Real.log_div hσ₂.ne' hσ₁.ne']; push_cast; ring
  have h_prod_shift := integrable_prod_gaussianReal_gaussianPDF_mul_log P_X hX hσ₁ hσ₁₂ x
  have h_prod_sub : Integrable (Function.uncurry fun n y ↦
      gaussianPDF σ₁ (y - x - n) * Real.log (wiretapOutputPDF P_X σ₂ y)) (ν.prod volume) := by
    have hm : Measurable (Function.uncurry fun n y ↦
        gaussianPDF σ₁ (y - x - n) * Real.log (wiretapOutputPDF P_X σ₂ y)) := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF σ₁ (p.2 - x - p.1)) := by
        simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ Real.log (wiretapOutputPDF P_X σ₂ p.2)) :=
        ((continuous_wiretapOutputPDF P_X hσ₂).log fun u ↦
          (wiretapOutputPDF_pos P_X hσ₂ u).ne').measurable.comp measurable_snd
      exact hm1.mul hm2
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all ν fun n ↦ ?_, ?_⟩
    · exact ((integrable_gaussianPDF_mul_log_wiretapOutputPDF_shift P_X hX hσ₁ hσ₂ x n)
        |>.comp_sub_right n).congr (ae_of_all _ fun y ↦ by
          change gaussianPDF σ₁ (y - n - x) * Real.log (wiretapOutputPDF P_X σ₂ (y - n + n)) =
            gaussianPDF σ₁ (y - x - n) * Real.log (wiretapOutputPDF P_X σ₂ y)
          rw [sub_add_cancel, sub_right_comm])
    · refine h_prod_shift.norm.integral_prod_left.congr (ae_of_all ν fun n ↦ ?_)
      dsimp only
      exact (integral_congr_ae (ae_of_all _ fun y ↦ by
        change ‖gaussianPDF σ₁ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ (y + n))‖ =
          ‖gaussianPDF σ₁ (y + n - x - n) * Real.log (wiretapOutputPDF P_X σ₂ (y + n))‖
        rw [show y + n - x - n = y - x by ring])).trans (integral_add_right_eq_self (fun y : ℝ ↦
          ‖gaussianPDF σ₁ (y - x - n) * Real.log (wiretapOutputPDF P_X σ₂ y)‖) n)
  have h_conv_int : ∫ y, gaussianPDF σ₂ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ y) =
      ∫ y, (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν) * gaussianPDF σ₁ (y - x) := by
    calc ∫ y, gaussianPDF σ₂ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ y)
        = ∫ y, (∫ n, gaussianPDF σ₁ (y - x - n) * Real.log (wiretapOutputPDF P_X σ₂ y) ∂ν) :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only
            rw [gaussianPDF_eq_integral_gaussianReal_sub hσ₁ hσ₁₂ x y, ← integral_mul_const])
      _ = ∫ n, (∫ y, gaussianPDF σ₁ (y - x - n) *
            Real.log (wiretapOutputPDF P_X σ₂ y)) ∂ν := (integral_integral_swap h_prod_sub).symm
      _ = ∫ n, (∫ y, gaussianPDF σ₁ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ (y + n))) ∂ν :=
          integral_congr_ae (ae_of_all ν fun n ↦ by
            dsimp only
            exact (integral_add_right_eq_self (fun y : ℝ ↦
              gaussianPDF σ₁ (y - x - n) * Real.log (wiretapOutputPDF P_X σ₂ y)) n).symm.trans
              (integral_congr_ae (ae_of_all _ fun y ↦ by
                dsimp only; rw [show y + n - x - n = y - x by ring])))
      _ = ∫ y, (∫ n, gaussianPDF σ₁ (y - x) *
            Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν) := integral_integral_swap h_prod_shift
      _ = ∫ y, (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν) * gaussianPDF σ₁ (y - x) :=
          integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [integral_const_mul, mul_comm])
  have h_int_g2 : Integrable (fun y ↦
      (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν) * gaussianPDF σ₁ (y - x)) volume :=
    h_prod_shift.swap.integral_prod_left.congr (ae_of_all _ fun y ↦ by
      dsimp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair]
      rw [integral_const_mul, mul_comm])
  have h_int_g1 : Integrable (fun y ↦
      Real.log (wiretapOutputPDF P_X σ₁ y) * gaussianPDF σ₁ (y - x)) volume :=
    (integrable_gaussianPDF_mul_log_wiretapOutputPDF P_X hX hσ₁ x).congr
      (ae_of_all _ fun y ↦ mul_comm _ _)
  rw [kktFunctionXi_def, condOutputKL_eq_neg_half_log_sub_integral P_X hX hσ₁ x,
    condOutputKL_eq_neg_half_log_sub_integral P_X hX hσ₂ x, h_conv_int,
    show (∫ y, gaussianPDF σ₁ (y - x) * Real.log (wiretapOutputPDF P_X σ₁ y)) =
      ∫ y, Real.log (wiretapOutputPDF P_X σ₁ y) * gaussianPDF σ₁ (y - x) from
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
    show -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ₁ ^ 2) -
        (∫ y, Real.log (wiretapOutputPDF P_X σ₁ y) * gaussianPDF σ₁ (y - x)) -
        (-(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ₂ ^ 2) -
          ∫ y, (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν) *
            gaussianPDF σ₁ (y - x)) =
      ((∫ y, (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν) * gaussianPDF σ₁ (y - x)) -
        ∫ y, Real.log (wiretapOutputPDF P_X σ₁ y) * gaussianPDF σ₁ (y - x)) +
      (-(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ₁ ^ 2) -
        (-(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ₂ ^ 2))) by ring,
    h_const, ← integral_sub h_int_g2 h_int_g1]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [auxFunctionG_eq_integral_sub_log P_X hX hσ₁ hσ₂ y, sub_mul])

/-- Support inclusion inside the KKT zero set `{x ∈ [-A, A] | Ξ(x) - C = 0}`. -/
theorem support_subset_kkt_zero_set {P_X : Measure ℝ} {σ₁ σ₂ A C : ℝ}
    (hP : IsAmplitudeConstrained P_X A)
    (h_supp : ∀ x ∈ P_X.support, kktFunctionXi P_X σ₁ σ₂ x = C) :
    P_X.support ⊆ {x ∈ Set.Icc (-A) A | kktFunctionXi P_X σ₁ σ₂ x - C = 0} :=
  fun x hx ↦ ⟨hP.2 hx, sub_eq_zero.mpr (h_supp x hx)⟩

/-- Density-level relative entropy $\mathsf{D}(f_{Y; Q, \sigma} \| f_{Y; P, \sigma})$ between
wiretap output densities induced by $Q$ and $P$ at noise parameter $\sigma$. -/
@[expose] noncomputable def wiretapOutputKL (Q P : Measure ℝ) (σ : ℝ) : ℝ :=
  ∫ y, wiretapOutputPDF Q σ y * Real.log (wiretapOutputPDF Q σ y / wiretapOutputPDF P σ y)

/-- Definitional unfolding of `wiretapOutputKL`. -/
lemma wiretapOutputKL_def (Q P : Measure ℝ) (σ : ℝ) : wiretapOutputKL Q P σ =
      ∫ y, wiretapOutputPDF Q σ y *
        Real.log (wiretapOutputPDF Q σ y / wiretapOutputPDF P σ y) := rfl

private lemma integrable_wiretapOutputPDF_mul_log (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y ↦ wiretapOutputPDF Q σ y * Real.log (wiretapOutputPDF P σ y)) volume := by
  set C := smoothedLogDomConst P (σ ^ 2) (σ ^ 2) + 1
  have hcont : Continuous (fun y ↦ wiretapOutputPDF Q σ y * Real.log (wiretapOutputPDF P σ y)) :=
    (continuous_wiretapOutputPDF Q hσ).mul
      ((continuous_wiretapOutputPDF P hσ).log fun y ↦ (wiretapOutputPDF_pos P hσ y).ne')
  refine ((integrable_one_add_sq_mul_gaussianSmoothedPDF Q hQ (sq_pos_of_pos hσ)).const_mul
    C).mono' hcont.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wiretapOutputPDF_pos Q hσ y).le]
  exact (mul_le_mul_of_nonneg_left (abs_log_wiretapOutputPDF_le P hP hσ y)
    (wiretapOutputPDF_pos Q hσ y).le).trans_eq (by rw [wiretapOutputPDF_def]; ring)

private lemma integrable_wiretapOutputKL_integrand (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y ↦
      wiretapOutputPDF Q σ y * Real.log (wiretapOutputPDF Q σ y / wiretapOutputPDF P σ y))
      volume := by
  refine ((integrable_wiretapOutputPDF_mul_log Q Q hQ hQ hσ).sub
    (integrable_wiretapOutputPDF_mul_log Q P hQ hP hσ)).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [Real.log_div (wiretapOutputPDF_pos Q hσ y).ne' (wiretapOutputPDF_pos P hσ y).ne', mul_sub]

/-- Canonical equivalence between `InformationTheory.klDiv` on output laws
`scalarGaussianKernel σ ∘ₘ Q` and `scalarGaussianKernel σ ∘ₘ P` and `wiretapOutputKL Q P σ`. -/
theorem toReal_klDiv_comp_scalarGaussianKernel_eq_wiretapOutputKL (Q P : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.klDiv (scalarGaussianKernel σ ∘ₘ Q) (scalarGaussianKernel σ ∘ₘ P) ≠ ∞ ∧
      (InformationTheory.klDiv (scalarGaussianKernel σ ∘ₘ Q)
          (scalarGaussianKernel σ ∘ₘ P)).toReal = wiretapOutputKL Q P σ := by
  have hkl := toReal_klDiv_withDensity_of_pos
    (continuous_wiretapOutputPDF Q hσ).measurable (continuous_wiretapOutputPDF P hσ).measurable
    (wiretapOutputPDF_pos Q hσ) (wiretapOutputPDF_pos P hσ)
    (integrable_wiretapOutputPDF Q hσ) (integrable_wiretapOutputPDF P hσ)
    (integral_wiretapOutputPDF_eq_one Q hσ) (integral_wiretapOutputPDF_eq_one P hσ)
    (integrable_wiretapOutputKL_integrand Q P hQ hP hσ)
  rw [comp_scalarGaussianKernel_eq_withDensity Q hσ,
    comp_scalarGaussianKernel_eq_withDensity P hσ, wiretapOutputKL_def]
  exact ⟨InformationTheory.klDiv_ne_top hkl.1 hkl.2.1, hkl.2.2⟩

/-- Decomposition $\int \mathsf{D}(f_{Y|X}(\cdot|x) \| f_{Y; P})\,\mathrm{d}Q(x) = I(Q; Y) +
\mathsf{D}(f_{Y; Q} \| f_{Y; P})$ for probability measures $Q, P$ with finite second moments. -/
theorem integral_condOutputKL_eq_channelMutualInfoGaussian_add (Q P : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, condOutputKL P σ x ∂Q = channelMutualInfoGaussian Q σ + wiretapOutputKL Q P σ := by
  have h_int : Integrable
      (fun x ↦ ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P σ y)) Q :=
    (integrable_prod_gaussianPDF_mul_log_wiretapOutputPDF Q P hQ hP hσ).integral_prod_left
  rw [show (fun x ↦ condOutputKL P σ x) = fun x ↦
      -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) -
        ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P σ y) from
      funext (condOutputKL_eq_neg_half_log_sub_integral P hP hσ),
    integral_sub (integrable_const _) h_int, integral_const, probReal_univ, one_smul,
    integral_integral_gaussianPDF_mul_log_wiretapOutputPDF Q P hQ hP hσ,
    channelMutualInfoGaussian_eq_neg_negentropy_sub Q hQ hσ, wiretapOutputKL_def,
    gaussianSmoothedNegentropy_def, show (fun y ↦ wiretapOutputPDF Q σ y *
        Real.log (wiretapOutputPDF Q σ y / wiretapOutputPDF P σ y)) =
      fun y ↦ wiretapOutputPDF Q σ y * Real.log (wiretapOutputPDF Q σ y) -
        wiretapOutputPDF Q σ y * Real.log (wiretapOutputPDF P σ y) by
      ext y
      rw [Real.log_div (wiretapOutputPDF_pos Q hσ y).ne' (wiretapOutputPDF_pos P hσ y).ne',
        mul_sub],
    integral_sub (integrable_wiretapOutputPDF_mul_log Q Q hQ hQ hσ)
      (integrable_wiretapOutputPDF_mul_log Q P hQ hP hσ)]
  simp_rw [wiretapOutputPDF_def]; ring

private lemma log_ratio_pointwise_bound {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A)
    (hB : 0 < B) : a * Real.log (A / B) + (a - (A / B) * b) ≤ a * Real.log (a / b) := by
  have ht : 0 < (b * A) / (a * B) := by positivity
  have h2 : Real.log (A / B) - Real.log (a / b) ≤ (b * A) / (a * B) - 1 := by
    have hlog : Real.log ((b * A) / (a * B)) = Real.log (A / B) - Real.log (a / b) := by
      rw [show (b * A) / (a * B) = (A / B) / (a / b) by field_simp [ha.ne', hb.ne', hB.ne'],
        Real.log_div (div_pos hA hB).ne' (div_pos ha hb).ne']
    linarith [Real.log_le_sub_one_of_pos ht]
  have h3 := mul_le_mul_of_nonneg_left h2 ha.le
  rw [mul_sub, mul_sub, mul_one,
    show a * (b * A / (a * B)) = (A / B) * b by field_simp [ha.ne', hB.ne']] at h3
  linarith

private lemma wiretapOutputKL_eq_integral_sub_add (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ : ℝ} (hσ : 0 < σ) :
    wiretapOutputKL Q P σ = ∫ u, ((wiretapOutputPDF Q σ u *
          Real.log (wiretapOutputPDF Q σ u / wiretapOutputPDF P σ u) -
          wiretapOutputPDF Q σ u) + wiretapOutputPDF P σ u) := by
  have hk := integrable_wiretapOutputKL_integrand Q P hQ hP hσ
  have hq := integrable_wiretapOutputPDF Q hσ; have hp := integrable_wiretapOutputPDF P hσ
  have h1 := integral_add (f := fun u ↦ wiretapOutputPDF Q σ u *
    Real.log (wiretapOutputPDF Q σ u / wiretapOutputPDF P σ u) - wiretapOutputPDF Q σ u)
    (g := wiretapOutputPDF P σ) (hk.sub hq) hp
  have h2 := integral_sub (f := fun u ↦ wiretapOutputPDF Q σ u *
    Real.log (wiretapOutputPDF Q σ u / wiretapOutputPDF P σ u)) (g := wiretapOutputPDF Q σ) hk hq
  rw [h1, h2, integral_wiretapOutputPDF_eq_one Q hσ, integral_wiretapOutputPDF_eq_one P hσ,
    wiretapOutputKL_def]; ring

private lemma wiretapOutputKL_integrand_nonneg (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) (u : ℝ) : 0 ≤ (wiretapOutputPDF Q σ u *
      Real.log (wiretapOutputPDF Q σ u / wiretapOutputPDF P σ u) -
      wiretapOutputPDF Q σ u) + wiretapOutputPDF P σ u := by
  have h := log_ratio_pointwise_bound (wiretapOutputPDF_pos Q hσ u) (wiretapOutputPDF_pos P hσ u)
    zero_lt_one zero_lt_one
  rw [div_one, Real.log_one, mul_zero, zero_add, one_mul] at h; linarith

/-- Nonnegativity $\mathsf{D}(f_{Y; Q, \sigma} \| f_{Y; P, \sigma}) \ge 0$ of
`wiretapOutputKL`. -/
theorem wiretapOutputKL_nonneg (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ wiretapOutputKL Q P σ := by
  rw [wiretapOutputKL_eq_integral_sub_add Q P hQ hP hσ]
  exact integral_nonneg (wiretapOutputKL_integrand_nonneg Q P hσ)

/-- Data-processing inequality for output density relative entropy under Gaussian degradation ($0 <
\sigma_1 < \sigma_2$): $\mathsf{D}(f_{Y_2; Q} \| f_{Y_2; P}) \le \mathsf{D}(f_{Y_1; Q} \| f_{Y_1;
P})$. -/
theorem wiretapOutputKL_le_of_lt (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) : wiretapOutputKL Q P σ₂ ≤ wiretapOutputKL Q P σ₁ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂; set ν := gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  set k₁ : ℝ → ℝ := fun u ↦
    wiretapOutputPDF Q σ₁ u * Real.log (wiretapOutputPDF Q σ₁ u / wiretapOutputPDF P σ₁ u)
  have hk₁_int : Integrable k₁ volume := integrable_wiretapOutputKL_integrand Q P hQ hP hσ₁
  set g₁ : ℝ → ℝ := fun u ↦ (k₁ u - wiretapOutputPDF Q σ₁ u) + wiretapOutputPDF P σ₁ u
  have hg₁_int : Integrable g₁ volume :=
    (hk₁_int.sub (integrable_wiretapOutputPDF Q hσ₁)).add (integrable_wiretapOutputPDF P hσ₁)
  have hm : Measurable (Function.uncurry fun n y : ℝ ↦ g₁ (y - n)) := by
    have hc : Continuous g₁ := (((continuous_wiretapOutputPDF Q hσ₁).mul
        (((continuous_wiretapOutputPDF Q hσ₁).div (continuous_wiretapOutputPDF P hσ₁)
          fun u ↦ (wiretapOutputPDF_pos P hσ₁ u).ne').log fun u ↦
          (div_pos (wiretapOutputPDF_pos Q hσ₁ u) (wiretapOutputPDF_pos P hσ₁ u)).ne')).sub
        (continuous_wiretapOutputPDF Q hσ₁)).add (continuous_wiretapOutputPDF P hσ₁)
    exact hc.measurable.comp (measurable_snd.sub measurable_fst)
  have hprod : Integrable (Function.uncurry fun n y ↦ g₁ (y - n)) (ν.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all ν fun n ↦ hg₁_int.comp_sub_right n, ?_⟩
    refine (integrable_const (∫ u, ‖g₁ u‖)).congr (ae_of_all ν fun n ↦ ?_)
    dsimp only; exact (integral_sub_right_eq_self (fun u ↦ ‖g₁ u‖) n).symm
  have h_ae_int : ∀ᵐ y ∂volume, Integrable (fun n ↦ g₁ (y - n)) ν :=
    ((integrable_prod_iff (hm.comp measurable_swap).aestronglyMeasurable).mp hprod.swap).1
  have h_pt : ∀ᵐ y ∂volume,
      (wiretapOutputPDF Q σ₂ y * Real.log (wiretapOutputPDF Q σ₂ y / wiretapOutputPDF P σ₂ y) -
        wiretapOutputPDF Q σ₂ y) + wiretapOutputPDF P σ₂ y ≤
      ∫ n, g₁ (y - n) ∂ν := h_ae_int.mono fun y h_int_g ↦ by
    have hQ_conv := wiretapOutputPDF_eq_integral_gaussianReal_sub Q hσ₁ hσ₁₂ y
    have hP_conv := wiretapOutputPDF_eq_integral_gaussianReal_sub P hσ₁ hσ₁₂ y
    have hQ_int : Integrable (fun n ↦ wiretapOutputPDF Q σ₁ (y - n)) ν :=
      Integrable.of_bound ((continuous_wiretapOutputPDF Q hσ₁).comp
        (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable
        (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ (ae_of_all ν fun n ↦ by
          rw [Real.norm_of_nonneg (wiretapOutputPDF_pos Q hσ₁ _).le]
          exact wiretapOutputPDF_le Q hσ₁ _)
    have hP_int : Integrable (fun n ↦ wiretapOutputPDF P σ₁ (y - n)) ν :=
      Integrable.of_bound ((continuous_wiretapOutputPDF P hσ₁).comp
        (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable
        (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ (ae_of_all ν fun n ↦ by
          rw [Real.norm_of_nonneg (wiretapOutputPDF_pos P hσ₁ _).le]
          exact wiretapOutputPDF_le P hσ₁ _)
    set A := wiretapOutputPDF Q σ₂ y; set B := wiretapOutputPDF P σ₂ y
    have hA : 0 < A := wiretapOutputPDF_pos Q hσ₂ y
    have hB : 0 < B := wiretapOutputPDF_pos P hσ₂ y
    have h_lhs_int : Integrable (fun n ↦ wiretapOutputPDF Q σ₁ (y - n) * Real.log (A / B) +
          (1 - A / B) * wiretapOutputPDF P σ₁ (y - n)) ν :=
      (hQ_int.mul_const _).add (hP_int.const_mul _)
    have h_mono := integral_mono h_lhs_int h_int_g fun n ↦ by
      have h := log_ratio_pointwise_bound (wiretapOutputPDF_pos Q hσ₁ (y - n))
        (wiretapOutputPDF_pos P hσ₁ (y - n)) hA hB
      change wiretapOutputPDF Q σ₁ (y - n) * Real.log (A / B) +
          (1 - A / B) * wiretapOutputPDF P σ₁ (y - n) ≤
        (wiretapOutputPDF Q σ₁ (y - n) *
          Real.log (wiretapOutputPDF Q σ₁ (y - n) / wiretapOutputPDF P σ₁ (y - n)) -
          wiretapOutputPDF Q σ₁ (y - n)) + wiretapOutputPDF P σ₁ (y - n)
      linarith
    have h_eval : ∫ n, (wiretapOutputPDF Q σ₁ (y - n) * Real.log (A / B) +
          (1 - A / B) * wiretapOutputPDF P σ₁ (y - n)) ∂ν =
        (A * Real.log (A / B) - A) + B := by
      rw [integral_add (hQ_int.mul_const _) (hP_int.const_mul _),
        integral_mul_const, integral_const_mul, ← hQ_conv, ← hP_conv,
        sub_mul, one_mul, div_mul_cancel₀ _ hB.ne']; ring
    rwa [h_eval] at h_mono
  have hg₂_int : Integrable (fun y ↦
      (wiretapOutputPDF Q σ₂ y * Real.log (wiretapOutputPDF Q σ₂ y / wiretapOutputPDF P σ₂ y) -
        wiretapOutputPDF Q σ₂ y) + wiretapOutputPDF P σ₂ y) volume :=
    ((integrable_wiretapOutputKL_integrand Q P hQ hP hσ₂).sub
      (integrable_wiretapOutputPDF Q hσ₂)).add (integrable_wiretapOutputPDF P hσ₂)
  rw [wiretapOutputKL_eq_integral_sub_add Q P hQ hP hσ₂,
    wiretapOutputKL_eq_integral_sub_add Q P hQ hP hσ₁]
  refine (integral_mono_ae hg₂_int hprod.swap.integral_prod_left h_pt).trans_eq ?_
  calc ∫ y, (∫ n, g₁ (y - n) ∂ν) = ∫ n, (∫ y, g₁ (y - n)) ∂ν := (integral_integral_swap hprod).symm
    _ = ∫ n, (∫ u, g₁ u) ∂ν :=
        integral_congr_ae (ae_of_all ν fun n ↦ integral_sub_right_eq_self g₁ n)
    _ = ∫ u, g₁ u := by rw [integral_const, probReal_univ, one_smul]

/-- Variational identity relating $\int \Xi_{P^\star}(x)\,\mathrm{d}Q(x)$ to `secrecyRate Q σ₁ σ₂`
and the output density KL divergence difference. -/
theorem integral_kktFunctionXi_eq_secrecyRate_add (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) : ∫ x, kktFunctionXi P σ₁ σ₂ x ∂Q =
      secrecyRate Q σ₁ σ₂ + (wiretapOutputKL Q P σ₁ - wiretapOutputKL Q P σ₂) := by
  simp_rw [kktFunctionXi_def]
  rw [integral_sub (integrable_condOutputKL Q P hQ hP hσ₁)
    (integrable_condOutputKL Q P hQ hP hσ₂),
    integral_condOutputKL_eq_channelMutualInfoGaussian_add Q P hQ hP hσ₁,
    integral_condOutputKL_eq_channelMutualInfoGaussian_add Q P hQ hP hσ₂, secrecyRate_def]; ring

/-- Upper bound $R_s(Q) \le \int \Xi_{P^\star}(x)\,\mathrm{d}Q(x)$ for $0 < \sigma_1 < \sigma_2$.
-/
theorem secrecyRate_le_integral_kktFunctionXi (Q P : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) : secrecyRate Q σ₁ σ₂ ≤ ∫ x, kktFunctionXi P σ₁ σ₂ x ∂Q := by
  rw [integral_kktFunctionXi_eq_secrecyRate_add Q P hQ hP hσ₁ (hσ₁.trans hσ₁₂)]
  linarith [wiretapOutputKL_le_of_lt Q P hQ hP hσ₁ hσ₁₂]

/-- Sufficiency of the KKT conditions for `IsSecrecyCapacityAchieving`. -/
theorem isSecrecyCapacityAchieving_of_kkt {P_X : Measure ℝ} {σ₁ σ₂ A C : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (h_supp : ∀ x ∈ P_X.support, kktFunctionXi P_X σ₁ σ₂ x = C)
    (h_le : ∀ x ∈ Set.Icc (-A) A, kktFunctionXi P_X σ₁ σ₂ x ≤ C) :
    IsSecrecyCapacityAchieving P_X σ₁ σ₂ A ∧ C = secrecyRate P_X σ₁ σ₂ := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hC_eq : secrecyRate P_X σ₁ σ₂ = C := by
    rw [← integral_kktFunctionXi_self P_X hX hσ₁ hσ₂,
      integral_congr_ae (Filter.eventually_of_mem Measure.support_mem_ae h_supp),
      integral_const, probReal_univ, one_smul]
  refine ⟨⟨hP, fun Q hQ ↦ ?_⟩, hC_eq.symm⟩
  have := hQ.1
  refine (secrecyRate_le_integral_kktFunctionXi Q P_X hQ.memLp_id_two hX hσ₁ hσ₁₂).trans ?_
  rw [hC_eq]
  refine (integral_mono_ae (integrable_kktFunctionXi Q P_X hQ.memLp_id_two hX hσ₁ hσ₂)
    (integrable_const C) (hQ.ae_mem_Icc.mono h_le)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private lemma mix_log_ratio_bounds {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 ≤ (v - u) * Real.log (((1 - t) * u + t * v) / u) ∧
      ((1 - t) * u + t * v) * Real.log (((1 - t) * u + t * v) / u) - t * (v - u) ≤
        t * ((v - u) * Real.log (((1 - t) * u + t * v) / u)) ∧
      (v - u) * Real.log (((1 - t) * u + t * v) / u) ≤
        (v - u) * Real.log (((1 - 1 / 2) * u + (1 / 2) * v) / u) := by
  set w := (1 - t) * u + t * v; set w₂ := (1 - 1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v
  have hw : 0 < w := (by dsimp [w]; nlinarith); have hw₂ : 0 < w₂ := by dsimp [w₂]; nlinarith
  have hw_sub : w - u = t * (v - u) := by dsimp [w]; ring
  have h1 := log_ratio_pointwise_bound hu hw zero_lt_one zero_lt_one
  rw [div_one, Real.log_one, mul_zero, zero_add, one_mul, ← inv_div, Real.log_inv] at h1
  have h_mid : w * Real.log (w / u) - t * (v - u) ≤ t * ((v - u) * Real.log (w / u)) := by
    have : w * Real.log (w / u) - t * ((v - u) * Real.log (w / u)) = u * Real.log (w / u) := by
      rw [← mul_assoc, ← hw_sub]; ring
    linarith
  have h_nn : 0 ≤ (v - u) * Real.log (w / u) := by
    have h2 := log_ratio_pointwise_bound hw hu zero_lt_one zero_lt_one
    rw [div_one, Real.log_one, mul_zero, zero_add, one_mul] at h2
    exact nonneg_of_mul_nonneg_right (by linarith) ht0
  refine ⟨h_nn, h_mid, ?_⟩
  rcases le_total u v with huv | hvu
  · have hww : w ≤ w₂ := by dsimp [w, w₂]; nlinarith
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hw hu) (div_le_div_of_nonneg_right hww hu.le)) (sub_nonneg.mpr huv)
  · have hww : w₂ ≤ w := by dsimp [w, w₂]; nlinarith
    exact mul_le_mul_of_nonpos_left
      (Real.log_le_log (div_pos hw₂ hu) (div_le_div_of_nonneg_right hww hu.le)) (sub_nonpos.mpr hvu)

/-- Necessity of the KKT conditions for `IsSecrecyCapacityAchieving`. -/
theorem kkt_of_isSecrecyCapacityAchieving {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (h : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    (∀ x ∈ P_X.support, kktFunctionXi P_X σ₁ σ₂ x = secrecyCapacity σ₁ σ₂ A) ∧
      (∀ x ∈ Set.Icc (-A) A, kktFunctionXi P_X σ₁ σ₂ x ≤ secrecyCapacity σ₁ σ₂ A) := by
  have hP := h.1; have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have h_le : ∀ x₀ ∈ Set.Icc (-A) A, kktFunctionXi P_X σ₁ σ₂ x₀ ≤ secrecyRate P_X σ₁ σ₂ := by
    intro x₀ hx₀
    have hδ : IsAmplitudeConstrained (Measure.dirac x₀) A := isAmplitudeConstrained_dirac hx₀
    let P_t : ℝ → Measure ℝ := fun t ↦
      ENNReal.ofReal (1 - t) • P_X + ENNReal.ofReal t • Measure.dirac x₀
    set u : ℝ → ℝ := wiretapOutputPDF P_X σ₁
    set v : ℝ → ℝ := wiretapOutputPDF (Measure.dirac x₀) σ₁; set F : ℝ → ℝ → ℝ := fun t y ↦
      (v y - u y) * Real.log (((1 - t) * u y + t * v y) / u y)
    have hP_half : IsAmplitudeConstrained (P_t (1 / 2)) A :=
      isAmplitudeConstrained_smul_add_smul hP hδ (by norm_num) (by norm_num)
    have : IsProbabilityMeasure (P_t (1 / 2)) := hP_half.1
    have h_dom_int : Integrable (F (1 / 2)) volume := by
      have h_eq : F (1 / 2) = fun y ↦ (wiretapOutputPDF (Measure.dirac x₀) σ₁ y *
            Real.log (wiretapOutputPDF (P_t (1 / 2)) σ₁ y) -
            wiretapOutputPDF (Measure.dirac x₀) σ₁ y * Real.log (wiretapOutputPDF P_X σ₁ y)) -
          (wiretapOutputPDF P_X σ₁ y * Real.log (wiretapOutputPDF (P_t (1 / 2)) σ₁ y) -
            wiretapOutputPDF P_X σ₁ y *
            Real.log (wiretapOutputPDF P_X σ₁ y)) := by
        ext y; dsimp only [F, u, v, P_t]
        have hw_eq := wiretapOutputPDF_smul_add_smul P_X (Measure.dirac x₀)
          (a := 1 - 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) hσ₁ y
        have hw_pos : 0 < wiretapOutputPDF (P_t (1 / 2)) σ₁ y :=
          wiretapOutputPDF_pos (P_t (1 / 2)) hσ₁ y
        dsimp only [P_t] at hw_pos
        rw [← hw_eq, Real.log_div hw_pos.ne' (wiretapOutputPDF_pos P_X hσ₁ y).ne']; ring
      rw [h_eq]; exact ((integrable_wiretapOutputPDF_mul_log (Measure.dirac x₀) (P_t (1 / 2))
          hδ.memLp_id_two hP_half.memLp_id_two hσ₁).sub
        (integrable_wiretapOutputPDF_mul_log (Measure.dirac x₀) P_X hδ.memLp_id_two hX hσ₁)).sub
        ((integrable_wiretapOutputPDF_mul_log P_X (P_t (1 / 2)) hX hP_half.memLp_id_two hσ₁).sub
        (integrable_wiretapOutputPDF_mul_log P_X P_X hX hX hσ₁))
    have hF_meas : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), AEStronglyMeasurable (F t) volume := by
      intro t ht; have hcont : Continuous (F t) := by
        dsimp only [F, u, v]; have hcu := continuous_wiretapOutputPDF P_X hσ₁
        have hcv := continuous_wiretapOutputPDF (Measure.dirac x₀) hσ₁
        have hcw : Continuous (fun y ↦ (1 - t) * u y + t * v y) :=
          (continuous_const.mul hcu).add (continuous_const.mul hcv)
        refine (hcv.sub hcu).mul
          ((hcw.div hcu fun y ↦ (wiretapOutputPDF_pos P_X hσ₁ y).ne').log fun y ↦ ?_)
        refine (div_pos ?_ (wiretapOutputPDF_pos P_X hσ₁ y)).ne'
        have hu_pos := wiretapOutputPDF_pos P_X hσ₁ y
        have hv_pos := wiretapOutputPDF_pos (Measure.dirac x₀) hσ₁ y
        dsimp only [u, v]; nlinarith [ht.1, ht.2]
      exact hcont.measurable.aestronglyMeasurable
    have h_step : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        kktFunctionXi P_X σ₁ σ₂ x₀ - secrecyRate P_X σ₁ σ₂ ≤ ∫ y, F t y := by
      intro t ht; have ht0 : 0 < t := ht.1; have ht1 : t ≤ 1 / 2 := ht.2.le
      have hPt : IsAmplitudeConstrained (P_t t) A :=
        isAmplitudeConstrained_smul_add_smul hP hδ ht0.le (ht1.trans (by norm_num))
      have : IsProbabilityMeasure (P_t t) := hPt.1
      have h_xi_int := integrable_kktFunctionXi P_X P_X hX hX hσ₁ hσ₂
      have h_xi_dirac := integrable_kktFunctionXi (Measure.dirac x₀) P_X hδ.memLp_id_two hX hσ₁ hσ₂
      have h_int_Pt : ∫ x, kktFunctionXi P_X σ₁ σ₂ x ∂(P_t t) =
          (1 - t) * secrecyRate P_X σ₁ σ₂ + t * kktFunctionXi P_X σ₁ σ₂ x₀ := by
        dsimp only [P_t]
        rw [integral_add_measure (h_xi_int.smul_measure ENNReal.ofReal_ne_top)
            (h_xi_dirac.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0.le,
          smul_eq_mul, smul_eq_mul, integral_kktFunctionXi_self P_X hX hσ₁ hσ₂, integral_dirac]
      have h_var := integral_kktFunctionXi_eq_secrecyRate_add (P_t t) P_X
        hPt.memLp_id_two hX hσ₁ hσ₂
      have h_opt := h.2 (P_t t) hPt
      have h_kl2_nn := wiretapOutputKL_nonneg (P_t t) P_X hPt.memLp_id_two hX hσ₂
      have h_kl_bound : t * (kktFunctionXi P_X σ₁ σ₂ x₀ - secrecyRate P_X σ₁ σ₂) ≤
          wiretapOutputKL (P_t t) P_X σ₁ := by linarith
      have h_F_int : Integrable (F t) volume :=
        h_dom_int.mono' (hF_meas t ht) (ae_of_all _ fun y ↦ by
          have hb := mix_log_ratio_bounds (wiretapOutputPDF_pos P_X hσ₁ y)
            (wiretapOutputPDF_pos (Measure.dirac x₀) hσ₁ y) ht0 ht1
          rw [Real.norm_of_nonneg hb.1]; exact hb.2.2)
      have h_kl1_le : wiretapOutputKL (P_t t) P_X σ₁ ≤ t * ∫ y, F t y := by
        have hk_int := integrable_wiretapOutputKL_integrand (P_t t) P_X hPt.memLp_id_two hX hσ₁
        have hq_int := integrable_wiretapOutputPDF (P_t t) hσ₁
        have hp_int := integrable_wiretapOutputPDF P_X hσ₁
        rw [wiretapOutputKL_eq_integral_sub_add (P_t t) P_X hPt.memLp_id_two hX hσ₁,
          ← integral_const_mul]
        refine integral_mono ((hk_int.sub hq_int).add hp_int) (h_F_int.const_mul t) fun y ↦ ?_
        have hw_eq := wiretapOutputPDF_smul_add_smul P_X (Measure.dirac x₀)
          (a := 1 - t) (b := t) (by linarith) ht0.le hσ₁ y
        change (wiretapOutputPDF (P_t t) σ₁ y * Real.log (wiretapOutputPDF (P_t t) σ₁ y / u y) -
            wiretapOutputPDF (P_t t) σ₁ y) + u y ≤ t * F t y
        dsimp only [P_t, u, v] at hw_eq ⊢; rw [hw_eq]
        have hb := (mix_log_ratio_bounds (wiretapOutputPDF_pos P_X hσ₁ y)
          (wiretapOutputPDF_pos (Measure.dirac x₀) hσ₁ y) ht0 ht1).2.1
        dsimp only [F, u, v] at hb ⊢; linarith
      exact le_of_mul_le_mul_left (h_kl_bound.trans h_kl1_le) ht0
    have h_tendsto : Tendsto (fun t ↦ ∫ y, F t y)
        (nhdsWithin 0 (Set.Ioo 0 (1 / 2))) (nhds (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (F (1 / 2))
        (eventually_nhdsWithin_of_forall hF_meas)
        (eventually_nhdsWithin_of_forall fun t ht ↦ ae_of_all _ fun y ↦ ?_)
        h_dom_int (ae_of_all _ fun y ↦ ?_)
      · have hb := mix_log_ratio_bounds (wiretapOutputPDF_pos P_X hσ₁ y)
          (wiretapOutputPDF_pos (Measure.dirac x₀) hσ₁ y) ht.1 ht.2.le
        rw [Real.norm_of_nonneg hb.1]; exact hb.2.2
      · have hu_pos : 0 < u y := wiretapOutputPDF_pos P_X hσ₁ y
        have hcont : ContinuousAt (fun t : ℝ ↦ F t y) 0 := by
          dsimp only [F]
          exact continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by simp [hu_pos.ne']))
        have hF0 : F 0 y = 0 := by dsimp only [F]; simp [div_self hu_pos.ne']
        have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 (1 / 2)))
        rwa [hF0] at hlim
    simp only [integral_zero] at h_tendsto
    have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 / 2))).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
      exact ⟨le_rfl, by norm_num⟩
    linarith [ge_of_tendsto h_tendsto (eventually_nhdsWithin_of_forall h_step)]
  have h_supp : ∀ x ∈ P_X.support, kktFunctionXi P_X σ₁ σ₂ x = secrecyRate P_X σ₁ σ₂ := by
    have h_ae_nn : ∀ᵐ x ∂P_X, 0 ≤ secrecyRate P_X σ₁ σ₂ - kktFunctionXi P_X σ₁ σ₂ x :=
      hP.ae_mem_Icc.mono fun x hx ↦ sub_nonneg.mpr (h_le x hx)
    have h_int_sub : Integrable (fun x ↦ secrecyRate P_X σ₁ σ₂ - kktFunctionXi P_X σ₁ σ₂ x) P_X :=
      (integrable_const _).sub (integrable_kktFunctionXi P_X P_X hX hX hσ₁ hσ₂)
    have h_int_zero : ∫ x, (secrecyRate P_X σ₁ σ₂ - kktFunctionXi P_X σ₁ σ₂ x) ∂P_X = 0 := by
      rw [integral_sub (integrable_const _) (integrable_kktFunctionXi P_X P_X hX hX hσ₁ hσ₂),
        integral_const, probReal_univ, one_smul, integral_kktFunctionXi_self P_X hX hσ₁ hσ₂,
        sub_self]
    have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_ae_nn h_int_sub).mp h_int_zero
    have h_closed : IsClosed {x : ℝ | kktFunctionXi P_X σ₁ σ₂ x = secrecyRate P_X σ₁ σ₂} :=
      isClosed_eq (continuous_kktFunctionXi P_X hX hσ₁ hσ₂) continuous_const
    have h_mem_ae : {x : ℝ | kktFunctionXi P_X σ₁ σ₂ x = secrecyRate P_X σ₁ σ₂} ∈ ae P_X :=
      h_ae_zero.mono fun x hx ↦ (sub_eq_zero.mp hx).symm
    exact fun x hx ↦ Measure.support_subset_of_isClosed h_closed h_mem_ae hx
  rw [← h.secrecyRate_eq_secrecyCapacity]; exact ⟨h_supp, h_le⟩

/-- **KKT Optimality Theorem for the Scalar Gaussian Wiretap Channel**: for
$0 < \sigma_1 < \sigma_2$, an amplitude-constrained input distribution $P_X$ achieves secrecy
capacity if and only if $\Xi(x) = C_s(\sigma_1, \sigma_2, A)$ for all $x \in \mathsf{supp}(P_X)$
and $\Xi(x) \le C_s(\sigma_1, \sigma_2, A)$ for all $x \in [-A, A]$. -/
theorem isSecrecyCapacityAchieving_iff_kkt {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    IsSecrecyCapacityAchieving P_X σ₁ σ₂ A ↔
      (∀ x ∈ P_X.support, kktFunctionXi P_X σ₁ σ₂ x = secrecyCapacity σ₁ σ₂ A) ∧
        (∀ x ∈ Set.Icc (-A) A, kktFunctionXi P_X σ₁ σ₂ x ≤ secrecyCapacity σ₁ σ₂ A) :=
  ⟨fun h ↦ kkt_of_isSecrecyCapacityAchieving h hσ₁ hσ₁₂,
    fun ⟨h_supp, h_le⟩ ↦ (isSecrecyCapacityAchieving_of_kkt hP hσ₁ hσ₁₂ h_supp h_le).1⟩

/-- Full **Lemma 1** equivalence including the amplitude constraint on the
right-hand side: for $0 < \sigma_1 < \sigma_2$, $P_X$ is secrecy-capacity-achieving if and only
if $|X| \le A$ (`IsAmplitudeConstrained P_X A`) and the KKT support and global upper-bound
conditions hold. -/
theorem isSecrecyCapacityAchieving_iff_constrained_and_kkt (P_X : Measure ℝ) {σ₁ σ₂ A : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    IsSecrecyCapacityAchieving P_X σ₁ σ₂ A ↔
      IsAmplitudeConstrained P_X A ∧
        (∀ x ∈ P_X.support, kktFunctionXi P_X σ₁ σ₂ x = secrecyCapacity σ₁ σ₂ A) ∧
        (∀ x ∈ Set.Icc (-A) A, kktFunctionXi P_X σ₁ σ₂ x ≤ secrecyCapacity σ₁ σ₂ A) :=
  ⟨fun h ↦ ⟨h.1, kkt_of_isSecrecyCapacityAchieving h hσ₁ hσ₁₂⟩,
    fun ⟨hP, h_supp, h_le⟩ ↦ (isSecrecyCapacityAchieving_of_kkt hP hσ₁ hσ₁₂ h_supp h_le).1⟩

end KKTConditions

end Papers.arxiv_2109_01566
