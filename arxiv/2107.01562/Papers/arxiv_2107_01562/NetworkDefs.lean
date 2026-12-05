module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Random Fully Connected Neural Networks and Recursive NNGP Kernels

Canonical activation and weight-distribution hypotheses, recursive parameter spaces, product and
hybrid laws, fully connected pre-activations, conditional covariance matrices, recursive NNGP
covariance kernels, and infinite-width filter infrastructure for random neural networks.

## Main declarations

- **Activation hypothesis**: `Papers.«arxiv-2107.01562».IsPolyBoundedAbsCont`, `.continuous`,
  `.measurable`, `.exists_nat_lipschitz_poly_bound`, `.exists_nat_poly_bound`, `.of_lipschitzWith`,
  `Papers.«arxiv-2107.01562».isPolyBoundedAbsCont_id`,
  `Papers.«arxiv-2107.01562».isPolyBoundedAbsCont_relu`,
  `Papers.«arxiv-2107.01562».not_isPolyBoundedAbsCont_step`.
- **Weight distribution hypothesis**: `Papers.«arxiv-2107.01562».IsCenteredUnitVarAllMoments`,
  `.isProbabilityMeasure`, `.integrable_id`, `.integrable_pow`, `.integrable_abs_pow`,
  `.variance_id_eq_one`, `Papers.«arxiv-2107.01562».isCenteredUnitVarAllMoments_gaussianReal`,
  `Papers.«arxiv-2107.01562».isCenteredUnitVarAllMoments_rademacher`,
  `Papers.«arxiv-2107.01562».not_isCenteredUnitVarAllMoments_dirac_one`.
- **Parameter spaces and measures**: `Papers.«arxiv-2107.01562».LayerParams`,
  `Papers.«arxiv-2107.01562».layerMeasure`, `Papers.«arxiv-2107.01562».NetParams`,
  `Papers.«arxiv-2107.01562».netMeasure`, `Papers.«arxiv-2107.01562».hybridNetMeasure`.
- **Pre-activations, deep linear identity, continuity, and row symmetry**:
  `Papers.«arxiv-2107.01562».preAct`, `Papers.«arxiv-2107.01562».fcLayerEval`,
  `Papers.«arxiv-2107.01562».scaledWeightMatrix`, `Papers.«arxiv-2107.01562».scaledWeightProd`,
  `Papers.«arxiv-2107.01562».HasZeroBias`, `Papers.«arxiv-2107.01562».preAct_id_zero_bias`,
  `Papers.«arxiv-2107.01562».continuous_preAct`, `Papers.«arxiv-2107.01562».measurable_preAct`,
  `Papers.«arxiv-2107.01562».preActCont`, `Papers.«arxiv-2107.01562».measurable_preActCont`,
  `Papers.«arxiv-2107.01562».permLayerParams`, `Papers.«arxiv-2107.01562».permNetParams`,
  `Papers.«arxiv-2107.01562».measurePreserving_permNetParams`,
  `Papers.«arxiv-2107.01562».measurePreserving_permNetParams_hybrid`,
  `Papers.«arxiv-2107.01562».identDistrib_preAct_row`,
  `Papers.«arxiv-2107.01562».identDistrib_preAct_row_pair`,
  `Papers.«arxiv-2107.01562».identDistrib_preAct_row_hybrid`,
  `Papers.«arxiv-2107.01562».identDistrib_preAct_row_pair_hybrid`.
- **Conditional covariance matrix**: `Papers.«arxiv-2107.01562».condCovMatrix`,
  `Papers.«arxiv-2107.01562».condCovMatrix_posSemidef`,
  `Papers.«arxiv-2107.01562».measurable_condCovMatrix`.
- **Recursive NNGP covariance kernel**: `Papers.«arxiv-2107.01562».kernelMatrix2`,
  `Papers.«arxiv-2107.01562».nngpKernel`, `Papers.«arxiv-2107.01562».nngpKernelMatrix`,
  `Papers.«arxiv-2107.01562».nngpKernel_symm`, `Papers.«arxiv-2107.01562».nngpKernel_nonneg_diag`,
  `Papers.«arxiv-2107.01562».nngpKernelMatrix_posSemidef`,
  `Papers.«arxiv-2107.01562».nngpKernel_succ_eq_integral_multivariateGaussian`.
- **Multi-index architecture and widths filter**: `Papers.«arxiv-2107.01562».fullWidths`,
  `Papers.«arxiv-2107.01562».widthsFilter`, `Papers.«arxiv-2107.01562».eventually_pos_widthsFilter`,
  `Papers.«arxiv-2107.01562».tendsto_widthsFilter_iff_seq`,
  `Papers.«arxiv-2107.01562».tendsto_widthsFilter_init`,
  `Papers.«arxiv-2107.01562».tendsto_widthsFilter_last`.

## Source correspondence

Formalizes the definitions and structural lemmas from Boris Hanin,
*Random Neural Networks in the Infinite Width Limit as Gaussian Processes*
(`NN_GP.tex`):

- Definition `D:FC`: `LayerParams`, `NetParams`, `fcLayerEval`, `preAct`,
  `preAct_zero_eq_fcLayerEval`, `preAct_succ_eq_fcLayerEval`.
- Equation `E:deep-linear`: `scaledWeightProd`, `HasZeroBias`, `preAct_id_zero_bias`.
- Equation `E:sigma-prop`: `IsPolyBoundedAbsCont`.
- Equations `E:z-def`, `E:W-def`, `E:mu-W-def`, `E:b-def`: `IsCenteredUnitVarAllMoments`,
  `layerMeasure`, `netMeasure`, `hybridNetMeasure`, `preAct`.
- Equations `E:K-initial`, `E:K-rec`: `kernelMatrix2`, `nngpKernel`, `nngpKernelMatrix`,
  `nngpKernelMatrix_posSemidef`, `nngpKernel_succ_eq_integral_multivariateGaussian`.
- Equation `E:sigma-def`: `condCovMatrix`, `condCovMatrix_posSemidef`, `measurable_condCovMatrix`.
- Section `S:main-result` and Theorem `T:NNGP`: `preActCont`, `fullWidths`, `widthsFilter`.

## Formalization notes

Minor typographical slips in `NN_GP.tex` do not affect the
mathematics:
- Equation `E:sigma-prop` writes `\forall x \in \mathbb{R}` outside the $L^\infty(\mathbb{R})$
  norm; we formalize the intended essential-supremum bound.
- Section `S:main-result` writes `x_\alpha \in \mathbb{R}^{n_\ell}` for `\mathbb{R}^{n_0}`.
- Section `S:proof` cites `E:sigma-def` instead of `E:sigma-prop` for the activation hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2107_01562

/-! ### Activation hypothesis -/

/-- A real activation `σ : ℝ → ℝ` is locally absolutely continuous with polynomially bounded
derivative in $L^\infty(\mathbb{R})$: `σ` is absolutely continuous on every compact interval and
there exists `k > 0` such that `x ↦ deriv σ x / (1 + |x| ^ k)` has finite $L^\infty$ seminorm. -/
def IsPolyBoundedAbsCont (σ : ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, AbsolutelyContinuousOnInterval σ a b) ∧
    ∃ k : ℝ, 0 < k ∧ eLpNorm (fun x ↦ deriv σ x / (1 + |x| ^ k)) ⊤ volume < ⊤

theorem isPolyBoundedAbsCont_def (σ : ℝ → ℝ) :
    IsPolyBoundedAbsCont σ = ((∀ a b : ℝ, AbsolutelyContinuousOnInterval σ a b) ∧
      ∃ k : ℝ, 0 < k ∧ eLpNorm (fun x ↦ deriv σ x / (1 + |x| ^ k)) ⊤ volume < ⊤) := rfl

@[simp, grind =]
theorem isPolyBoundedAbsCont_iff (σ : ℝ → ℝ) :
    IsPolyBoundedAbsCont σ ↔ (∀ a b : ℝ, AbsolutelyContinuousOnInterval σ a b) ∧
      ∃ k : ℝ, 0 < k ∧ eLpNorm (fun x ↦ deriv σ x / (1 + |x| ^ k)) ⊤ volume < ⊤ := Iff.rfl

/-- An activation satisfying `IsPolyBoundedAbsCont` is continuous on `ℝ`. -/
theorem IsPolyBoundedAbsCont.continuous {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ) :
    Continuous σ := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (hσ.1 (x - 1) (x + 1)).continuousOn.continuousAt ?_
  rw [Set.uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)

/-- An activation satisfying `IsPolyBoundedAbsCont` is Borel measurable on `ℝ`. -/
theorem IsPolyBoundedAbsCont.measurable {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ) :
    Measurable σ := hσ.continuous.measurable

/-- Any `IsPolyBoundedAbsCont` activation satisfies a local Lipschitz estimate with natural-number
polynomial growth. -/
theorem IsPolyBoundedAbsCont.exists_nat_lipschitz_poly_bound {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ u v : ℝ, |σ u - σ v| ≤ C * (1 + |u| ^ k + |v| ^ k) * |u - v| := by
  obtain ⟨hAC, k₀, hk₀, hnorm⟩ := hσ
  set g : ℝ → ℝ := fun x ↦ deriv σ x / (1 + |x| ^ k₀)
  have hess_lt : eLpNormEssSup g volume < ⊤ :=
    (eLpNormEssSup_le_eLpNorm_top (f := g) (μ := volume)).trans_lt hnorm
  set M : ℝ := (eLpNormEssSup g volume).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hderiv_ae : ∀ᵐ x ∂volume, |deriv σ x| ≤ M * (1 + |x| ^ k₀) := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with x hx
    have h1 : ‖g x‖ ≤ M := by
      simpa [M, eNorm_eq_nnNorm] using ENNReal.toReal_mono hess_lt.ne hx
    have hden : 0 < 1 + |x| ^ k₀ := by positivity
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden] at h1
  set k : ℕ := Nat.ceil k₀
  refine ⟨2 * M, k, by positivity, fun u v ↦ ?_⟩
  rw [← (hAC v u).integral_deriv_eq_sub, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [hderiv_ae] with x hx hmem
  have hx_abs : |x| ≤ max |u| |v| := by
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hmem) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le]
    · exact ⟨le_trans (neg_le_neg (le_max_right _ _)) (le_trans (neg_abs_le v) h1),
        le_trans h2 (le_trans (le_abs_self u) (le_max_left _ _))⟩
    · exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le u) h1),
        le_trans h2 (le_trans (le_abs_self v) (le_max_right _ _))⟩
  have hx_pow_k : |x| ^ k ≤ |u| ^ k + |v| ^ k := by
    calc |x| ^ k ≤ (max |u| |v|) ^ k := pow_le_pow_left₀ (abs_nonneg x) hx_abs k
      _ = max (|u| ^ k) (|v| ^ k) := by
        rcases le_total |u| |v| with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg u) h k)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (abs_nonneg v) h k)]
      _ ≤ |u| ^ k + |v| ^ k := max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (by positivity))
  have hx_rpow : 1 + |x| ^ k₀ ≤ 2 * (1 + |x| ^ k) := by
    have hxk : 0 ≤ |x| ^ k := by positivity
    rcases le_total |x| 1 with h1 | h1
    · linarith [Real.rpow_le_one (abs_nonneg x) h1 hk₀.le]
    · have h2 := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil k₀)
      rw [Real.rpow_natCast] at h2
      linarith
  rw [Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hx_rpow hM, hx, hx_pow_k, hM]

/-- Any `IsPolyBoundedAbsCont` activation is polynomially bounded with a natural-number exponent. -/
theorem IsPolyBoundedAbsCont.exists_nat_poly_bound {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ u : ℝ, |σ u| ≤ C * (1 + |u| ^ k) := by
  obtain ⟨C₁, k₁, hC₁, hlip⟩ := hσ.exists_nat_lipschitz_poly_bound
  refine ⟨|σ 0| + 3 * C₁, k₁ + 1, by positivity, fun u ↦ ?_⟩
  have h0 : |σ u - σ 0| ≤ C₁ * (1 + |u| ^ k₁ + (0 : ℝ) ^ k₁) * |u| := by simpa using hlip u 0
  have h0_pow : (0 : ℝ) ^ k₁ ≤ 1 := by cases k₁ <;> simp
  have hdiff : |σ u - σ 0| ≤ C₁ * (2 + |u| ^ k₁) * |u| :=
    h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hC₁) (abs_nonneg u))
  have hu_le : |u| ≤ 1 + |u| ^ (k₁ + 1) := by
    rcases le_total |u| 1 with h1 | h1
    · linarith [pow_nonneg (abs_nonneg u) (k₁ + 1)]
    · simpa using le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ h1 (Nat.succ_pos k₁))
  have htri : |σ u| ≤ |σ 0| + |σ u - σ 0| := by
    calc |σ u| = |σ 0 + (σ u - σ 0)| := by ring_nf
      _ ≤ |σ 0| + |σ u - σ 0| := abs_add_le _ _
  have hpow : |u| ^ k₁ * |u| = |u| ^ (k₁ + 1) := (pow_succ |u| k₁).symm
  nlinarith [htri, hdiff, hu_le, hpow, pow_nonneg (abs_nonneg u) (k₁ + 1), abs_nonneg (σ 0)]

/-- Every globally Lipschitz function `σ : ℝ → ℝ` satisfies `IsPolyBoundedAbsCont`. -/
theorem IsPolyBoundedAbsCont.of_lipschitzWith {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    IsPolyBoundedAbsCont σ := by
  refine ⟨fun a b ↦ (hσ.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval,
    1, zero_lt_one, ?_⟩
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ deriv σ x / (1 + |x| ^ (1 : ℝ))) volume :=
    ((measurable_deriv σ).div (by fun_prop)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_lt_top_of_ae_bound (C := (K : ℝ)) (.of_forall fun x ↦ ?_)
  have hden_ge : 1 ≤ 1 + |x| ^ (1 : ℝ) := by simp [abs_nonneg x]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden_ge)]
  calc |deriv σ x| / (1 + |x| ^ (1 : ℝ)) ≤ |deriv σ x| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge
    _ = ‖deriv σ x‖ := by simp [Real.norm_eq_abs]
    _ ≤ (K : ℝ) := norm_deriv_le_of_lipschitz hσ

/-- The identity activation `id : ℝ → ℝ` satisfies `IsPolyBoundedAbsCont`. -/
theorem isPolyBoundedAbsCont_id : IsPolyBoundedAbsCont (id : ℝ → ℝ) :=
  IsPolyBoundedAbsCont.of_lipschitzWith LipschitzWith.id

/-- The ReLU activation `x ↦ max x 0` satisfies `IsPolyBoundedAbsCont`. -/
theorem isPolyBoundedAbsCont_relu : IsPolyBoundedAbsCont (fun x : ℝ ↦ max x 0) := by
  refine IsPolyBoundedAbsCont.of_lipschitzWith (K := 1) fun x y ↦ ?_
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_abs x y 0)

/-- The Heaviside step function `Set.indicator (Set.Ici 0) 1` does not satisfy
`IsPolyBoundedAbsCont` because it is discontinuous at `0`. -/
theorem not_isPolyBoundedAbsCont_step :
    ¬ IsPolyBoundedAbsCont (Set.indicator (Set.Ici (0 : ℝ)) (1 : ℝ → ℝ)) := by
  intro h
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by simpa using h1.neg
  have hcomp := h.continuous.continuousAt.tendsto.comp htend
  have hval : (fun n : ℕ ↦ Set.indicator (Set.Ici (0 : ℝ)) (1 : ℝ → ℝ) (-((n : ℝ) + 1)⁻¹)) =
      fun _ ↦ (0 : ℝ) := by
    ext n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simp [Set.indicator_of_notMem (Set.notMem_Ici.mpr (neg_lt_zero.mpr (inv_pos.mpr hpos)))]
  rw [Function.comp_def, hval] at hcomp
  have h01 : (0 : ℝ) = 1 := by
    have h0 : Set.indicator (Set.Ici (0 : ℝ)) (1 : ℝ → ℝ) 0 = 1 := by simp
    rw [h0] at hcomp
    exact tendsto_nhds_unique tendsto_const_nhds hcomp
  norm_num at h01

/-! ### Weight distribution hypothesis -/

/-- A probability measure `μ` on `ℝ` has mean `0`, variance `1`, and finite moments of all
natural-number orders. -/
def IsCenteredUnitVarAllMoments (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∫ x, x ∂μ = 0) ∧ (∫ x, x ^ 2 ∂μ = 1) ∧ ∀ p : ℕ, MemLp id p μ

theorem isCenteredUnitVarAllMoments_def (μ : Measure ℝ) :
    IsCenteredUnitVarAllMoments μ = (IsProbabilityMeasure μ ∧ (∫ x, x ∂μ = 0) ∧
      (∫ x, x ^ 2 ∂μ = 1) ∧ ∀ p : ℕ, MemLp id p μ) := rfl

@[simp, grind =]
theorem isCenteredUnitVarAllMoments_iff (μ : Measure ℝ) :
    IsCenteredUnitVarAllMoments μ ↔ IsProbabilityMeasure μ ∧ (∫ x, x ∂μ = 0) ∧
      (∫ x, x ^ 2 ∂μ = 1) ∧ ∀ p : ℕ, MemLp id p μ := Iff.rfl

/-- Extract the probability-measure property from `IsCenteredUnitVarAllMoments`. -/
theorem IsCenteredUnitVarAllMoments.isProbabilityMeasure {μ : Measure ℝ}
    (hμ : IsCenteredUnitVarAllMoments μ) : IsProbabilityMeasure μ := hμ.1

/-- `id : ℝ → ℝ` is integrable under a centered unit-variance all-moments measure. -/
theorem IsCenteredUnitVarAllMoments.integrable_id {μ : Measure ℝ}
    (hμ : IsCenteredUnitVarAllMoments μ) : Integrable (id : ℝ → ℝ) μ := by
  have := hμ.isProbabilityMeasure; exact (hμ.2.2.2 1).integrable (by simp)

/-- Every natural power `x ↦ x ^ p` is integrable under a centered unit-variance all-moments
measure. -/
theorem IsCenteredUnitVarAllMoments.integrable_pow {μ : Measure ℝ}
    (hμ : IsCenteredUnitVarAllMoments μ) (p : ℕ) : Integrable (fun x : ℝ ↦ x ^ p) μ := by
  have := hμ.isProbabilityMeasure
  cases p with
  | zero => simp
  | succ m =>
    have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ (m + 1)) μ := by
      simpa using (hμ.2.2.2 (m + 1)).integrable_norm_pow'
    rw [← integrable_norm_iff (continuous_pow (m + 1)).aestronglyMeasurable]
    simpa only [norm_pow] using hnorm

/-- Every absolute power `x ↦ |x| ^ p` is integrable under `IsCenteredUnitVarAllMoments`. -/
theorem IsCenteredUnitVarAllMoments.integrable_abs_pow {μ : Measure ℝ}
    (hμ : IsCenteredUnitVarAllMoments μ) (p : ℕ) : Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
  simpa only [Real.norm_eq_abs, abs_pow] using (hμ.integrable_pow p).norm

/-- A measure satisfying `IsCenteredUnitVarAllMoments` has `Var[id; μ] = 1`. -/
theorem IsCenteredUnitVarAllMoments.variance_id_eq_one {μ : Measure ℝ}
    (hμ : IsCenteredUnitVarAllMoments μ) : variance (id : ℝ → ℝ) μ = 1 := by
  have := hμ.isProbabilityMeasure
  rw [variance_eq_sub (hμ.2.2.2 2)]
  simp only [Pi.pow_apply, id_eq, hμ.2.1, hμ.2.2.1]; norm_num

/-- The standard real Gaussian distribution `gaussianReal 0 1` satisfies
`IsCenteredUnitVarAllMoments`. -/
theorem isCenteredUnitVarAllMoments_gaussianReal :
    IsCenteredUnitVarAllMoments (gaussianReal 0 1) := by
  refine ⟨inferInstance, by simp, ?_, fun p ↦ memLp_id_gaussianReal' (p : ℝ≥0∞) (by simp)⟩
  have hvar : variance (id : ℝ → ℝ) (gaussianReal 0 1) = 1 := by simp [variance_id_gaussianReal]
  rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by simp))] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
  linarith

/-- The symmetric Rademacher distribution `(1/2) δ₁ + (1/2) δ₋₁` satisfies
`IsCenteredUnitVarAllMoments`. -/
theorem isCenteredUnitVarAllMoments_rademacher :
    IsCenteredUnitVarAllMoments
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := by
  set μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hint_fn : ∀ f : ℝ → ℝ, Measurable f →
      ∫ x, f x ∂μ = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := fun f hf ↦ by
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
    simp [smul_eq_mul]
  refine ⟨hprob, ?_, ?_, fun p ↦ ?_⟩
  · rw [hint_fn (fun x ↦ x) measurable_id]; norm_num
  · rw [hint_fn (fun x ↦ x ^ 2) (measurable_id.pow_const 2)]; norm_num
  · refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    have hae : ∀ᵐ x ∂μ, x = 1 ∨ x = -1 := by rw [ae_iff]; simp [μ]
    filter_upwards [hae] with x hx
    rcases hx with rfl | rfl <;> simp

/-- The Dirac mass at `1` does not satisfy `IsCenteredUnitVarAllMoments` because its mean is
`1 ≠ 0`. -/
theorem not_isCenteredUnitVarAllMoments_dirac_one :
    ¬ IsCenteredUnitVarAllMoments (Measure.dirac (1 : ℝ)) := by
  intro h
  have hmean := h.2.1
  rw [integral_dirac' (f := fun x : ℝ ↦ x) 1 stronglyMeasurable_id] at hmean
  norm_num at hmean

/-! ### Network architecture, canonical parameter space, and product measures -/

/-- Parameter space for a single fully connected layer mapping `ℝ^m` to `ℝ^k`:
an unscaled weight matrix `Fin k → Fin m → ℝ` paired with a bias vector `Fin k → ℝ`. -/
abbrev LayerParams (m k : ℕ) : Type := (Fin k → Fin m → ℝ) × (Fin k → ℝ)

/-- Product probability law on `LayerParams m k` with i.i.d. weights drawn from `μ` and independent
i.i.d. centered Gaussian biases of variance `C_b`. -/
noncomputable def layerMeasure (μ : Measure ℝ) (C_b : ℝ≥0) (m k : ℕ) : Measure (LayerParams m k) :=
  (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ μ).prod
    (Measure.pi fun _ : Fin k ↦ gaussianReal 0 C_b)

theorem layerMeasure_def (μ : Measure ℝ) (C_b : ℝ≥0) (m k : ℕ) :
    layerMeasure μ C_b m k =
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ μ).prod
        (Measure.pi fun _ : Fin k ↦ gaussianReal 0 C_b) := rfl

/-- `layerMeasure μ C_b m k` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureLayerMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C_b : ℝ≥0) (m k : ℕ) : IsProbabilityMeasure (layerMeasure μ C_b m k) := by
  rw [layerMeasure_def]; infer_instance

/-- Recursive parameter space for a fully connected neural network with `d` hidden layers
(`d + 1` affine layers in total) and layer widths `n : Fin (d + 2) → ℕ`. -/
def NetParams : ∀ {d : ℕ}, (Fin (d + 2) → ℕ) → Type
  | 0, n => LayerParams (n 0) (n 1)
  | d + 1, n =>
      NetParams (Fin.init n) × LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))

/-- Canonical product measurable space on `NetParams n`. -/
instance instMeasurableSpaceNetParams :
    ∀ {d : ℕ} {n : Fin (d + 2) → ℕ}, MeasurableSpace (NetParams n)
  | 0, _ => inferInstanceAs (MeasurableSpace (LayerParams _ _))
  | _ + 1, _ => @Prod.instMeasurableSpace _ _ instMeasurableSpaceNetParams
      (inferInstanceAs (MeasurableSpace (LayerParams _ _)))

/-- Canonical product topology on `NetParams n`. -/
instance instTopologicalSpaceNetParams :
    ∀ {d : ℕ} {n : Fin (d + 2) → ℕ}, TopologicalSpace (NetParams n)
  | 0, _ => inferInstanceAs (TopologicalSpace (LayerParams _ _))
  | _ + 1, _ => @instTopologicalSpaceProd _ _ instTopologicalSpaceNetParams
      (inferInstanceAs (TopologicalSpace (LayerParams _ _)))

/-- `NetParams n` is second-countable in its canonical product topology. -/
instance instSecondCountableTopologyNetParams :
    ∀ {d : ℕ} {n : Fin (d + 2) → ℕ}, SecondCountableTopology (NetParams n)
  | 0, _ => inferInstanceAs (SecondCountableTopology (LayerParams _ _))
  | _ + 1, n => by
      have := instSecondCountableTopologyNetParams (n := Fin.init n)
      exact inferInstanceAs (SecondCountableTopology (NetParams (Fin.init n) × LayerParams _ _))

/-- The measurable space on `NetParams n` coincides with the Borel sigma-algebra of its product
topology. -/
instance instBorelSpaceNetParams :
    ∀ {d : ℕ} {n : Fin (d + 2) → ℕ}, BorelSpace (NetParams n)
  | 0, _ => inferInstanceAs (BorelSpace (LayerParams _ _))
  | _ + 1, n => by
      have := instSecondCountableTopologyNetParams (n := Fin.init n)
      have := instBorelSpaceNetParams (n := Fin.init n)
      exact inferInstanceAs (BorelSpace (NetParams (Fin.init n) × LayerParams _ _))

section NetMeasures

variable (μ₁ μDeep : Measure ℝ) (C_b : ℝ≥0)

/-- Product law on `NetParams n` where layer `1` has weight law `μ₁`, layers `≥ 2` have weight
law `μDeep`, and all biases are i.i.d. `gaussianReal 0 C_b`. -/
noncomputable def netMeasure : ∀ {d : ℕ} (n : Fin (d + 2) → ℕ), Measure (NetParams n)
  | 0, n => layerMeasure μ₁ C_b (n 0) (n 1)
  | d + 1, n => (netMeasure (Fin.init n)).prod
      (layerMeasure μDeep C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))))

@[simp, grind =]
theorem netMeasure_zero (n : Fin 2 → ℕ) :
    netMeasure μ₁ μDeep C_b n = layerMeasure μ₁ C_b (n 0) (n 1) := rfl

@[simp, grind =]
theorem netMeasure_succ {d : ℕ} (n : Fin (d + 3) → ℕ) :
    netMeasure μ₁ μDeep C_b n = (netMeasure μ₁ μDeep C_b (Fin.init n)).prod
      (layerMeasure μDeep C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))) := rfl

/-- `netMeasure μ₁ μDeep C_b n` is a probability measure whenever `μ₁` and `μDeep` are. -/
instance instIsProbabilityMeasureNetMeasure [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μDeep] :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ), IsProbabilityMeasure (netMeasure μ₁ μDeep C_b n)
  | 0, n => instIsProbabilityMeasureLayerMeasure μ₁ C_b (n 0) (n 1)
  | _ + 1, n => by
    have := instIsProbabilityMeasureNetMeasure (Fin.init n)
    exact Measure.prod.instIsProbabilityMeasure _ _

end NetMeasures

/-- Hybrid product law on `NetParams n` (with at least two layers) where layer `1` uses `μ₁`,
intermediate layers use `μDeep`, and the final layer uses `μLast`. -/
noncomputable def hybridNetMeasure (μ₁ μDeep μLast : Measure ℝ) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 3) → ℕ) : Measure (NetParams n) :=
  (netMeasure μ₁ μDeep C_b (Fin.init n)).prod
    (layerMeasure μLast C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))))

theorem hybridNetMeasure_def (μ₁ μDeep μLast : Measure ℝ) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 3) → ℕ) :
    hybridNetMeasure μ₁ μDeep μLast C_b n = (netMeasure μ₁ μDeep C_b (Fin.init n)).prod
      (layerMeasure μLast C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))) := rfl

/-- When the last-layer weight law agrees with `μDeep`, `hybridNetMeasure` reduces to
`netMeasure`. -/
theorem hybridNetMeasure_eq_netMeasure (μ₁ μDeep : Measure ℝ) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 3) → ℕ) :
    hybridNetMeasure μ₁ μDeep μDeep C_b n = netMeasure μ₁ μDeep C_b n := rfl

/-- `hybridNetMeasure` is a probability measure whenever `μ₁`, `μDeep`, and `μLast` are. -/
instance instIsProbabilityMeasureHybridNetMeasure (μ₁ μDeep μLast : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] [IsProbabilityMeasure μLast]
    (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ) :
    IsProbabilityMeasure (hybridNetMeasure μ₁ μDeep μLast C_b n) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-! ### Pre-activations and fully connected network realization -/

section PreAct

variable (σ : ℝ → ℝ) (C_W : ℝ)

/-- Recursive pre-activation vector `z^{(d+1)}(x) ∈ ℝ^{n_{d+1}}` of a fully connected neural
network with activation `σ`, weight variance parameter `C_W`, widths `n`, and parameters `θ`. -/
noncomputable def preAct :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ),
      NetParams n → EuclideanSpace ℝ (Fin (n 0)) → EuclideanSpace ℝ (Fin (n (Fin.last (d + 1))))
  | 0, n, θ, x =>
      WithLp.toLp 2 fun i ↦
        θ.2 i + Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * x j
  | d + 1, n, θ, x =>
      WithLp.toLp 2 fun i ↦
        θ.2.2 i + Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
          ∑ j : Fin (n (Fin.last (d + 1)).castSucc),
            θ.2.1 i j * σ (preAct (Fin.init n) θ.1 x j)

@[simp, grind =]
theorem preAct_zero_apply (n : Fin 2 → ℕ) (θ : NetParams n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (i : Fin (n (Fin.last 1))) :
    preAct σ C_W n θ x i =
      θ.2 i + Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * x j := rfl

@[simp, grind =]
theorem preAct_succ_apply {d : ℕ} (n : Fin (d + 3) → ℕ) (θ : NetParams n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (i : Fin (n (Fin.last (d + 2)))) :
    preAct σ C_W n θ x i =
      θ.2.2 i + Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
        ∑ j : Fin (n (Fin.last (d + 1)).castSucc),
          θ.2.1 i j * σ (preAct σ C_W (Fin.init n) θ.1 x j) := rfl

end PreAct

/-- Affine layer evaluation `v ↦ W *ᵥ v + b` on Euclidean space. -/
def fcLayerEval {m k : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (W.mulVec v.ofLp + b)

theorem fcLayerEval_def {m k : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    fcLayerEval W b v = WithLp.toLp 2 (W.mulVec v.ofLp + b) := rfl

@[simp, grind =]
theorem fcLayerEval_apply {m k : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin k) :
    fcLayerEval W b v i = (∑ j : Fin m, W i j * v j) + b i := rfl

/-- Scaled weight matrix `W_{ij} = (C_W / m)^{1/2} * Ŵ_{ij}` for a layer with fan-in `m`. -/
noncomputable def scaledWeightMatrix (C_W : ℝ) {m k : ℕ} (W : Fin k → Fin m → ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (C_W / (m : ℝ)) * W i j

theorem scaledWeightMatrix_def (C_W : ℝ) {m k : ℕ} (W : Fin k → Fin m → ℝ) :
    scaledWeightMatrix C_W W = Matrix.of fun i j ↦ Real.sqrt (C_W / (m : ℝ)) * W i j := rfl

@[simp, grind =]
theorem scaledWeightMatrix_apply (C_W : ℝ) {m k : ℕ} (W : Fin k → Fin m → ℝ)
    (i : Fin k) (j : Fin m) :
    scaledWeightMatrix C_W W i j = Real.sqrt (C_W / (m : ℝ)) * W i j := rfl

/-- Layer-1 pre-activations match the affine layer evaluation `W^{(1)} x + b^{(1)}`. -/
theorem preAct_zero_eq_fcLayerEval (σ : ℝ → ℝ) (C_W : ℝ) (n : Fin 2 → ℕ)
    (θ : NetParams n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    preAct σ C_W n θ x = fcLayerEval (scaledWeightMatrix C_W θ.1) θ.2 x := by
  ext i
  simp only [preAct_zero_apply, fcLayerEval_apply, scaledWeightMatrix_apply, mul_assoc,
    ← Finset.mul_sum, add_comm]

/-- Layer-`(d + 2)` pre-activations match `W^{(d+2)} σ(z^{(d+1)}) + b^{(d+2)}`. -/
theorem preAct_succ_eq_fcLayerEval (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 3) → ℕ)
    (θ : NetParams n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    preAct σ C_W n θ x =
      fcLayerEval (scaledWeightMatrix C_W θ.2.1) θ.2.2
        (WithLp.toLp 2 fun j ↦ σ (preAct σ C_W (Fin.init n) θ.1 x j)) := by
  ext i
  simp only [preAct_succ_apply, fcLayerEval_apply, scaledWeightMatrix_apply, mul_assoc,
    ← Finset.mul_sum, add_comm]

/-- Product `W^{(d+1)} ⋯ W^{(1)}` of the scaled weight matrices of a network. -/
noncomputable def scaledWeightProd (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ),
      NetParams n → Matrix (Fin (n (Fin.last (d + 1)))) (Fin (n 0)) ℝ
  | 0, _, θ => scaledWeightMatrix C_W θ.1
  | d + 1, n, θ =>
      @HMul.hMul
        (Matrix (Fin (n (Fin.last (d + 2)))) (Fin (n (Fin.last (d + 1)).castSucc)) ℝ)
        (Matrix (Fin (n (Fin.last (d + 1)).castSucc)) (Fin (n 0)) ℝ)
        (Matrix (Fin (n (Fin.last (d + 2)))) (Fin (n 0)) ℝ) _
        (scaledWeightMatrix C_W θ.2.1) (scaledWeightProd C_W (Fin.init n) θ.1)

@[simp, grind =]
theorem scaledWeightProd_zero (C_W : ℝ) (n : Fin 2 → ℕ) (θ : NetParams n) :
    scaledWeightProd C_W n θ = scaledWeightMatrix C_W θ.1 := rfl

@[simp, grind =]
theorem scaledWeightProd_succ (C_W : ℝ) {d : ℕ} (n : Fin (d + 3) → ℕ) (θ : NetParams n) :
    scaledWeightProd C_W n θ =
      @HMul.hMul
        (Matrix (Fin (n (Fin.last (d + 2)))) (Fin (n (Fin.last (d + 1)).castSucc)) ℝ)
        (Matrix (Fin (n (Fin.last (d + 1)).castSucc)) (Fin (n 0)) ℝ)
        (Matrix (Fin (n (Fin.last (d + 2)))) (Fin (n 0)) ℝ) _
        (scaledWeightMatrix C_W θ.2.1) (scaledWeightProd C_W (Fin.init n) θ.1) := rfl

/-- Predicate stating that every bias vector across all layers of `θ` is zero. -/
def HasZeroBias : ∀ {d : ℕ} {n : Fin (d + 2) → ℕ}, NetParams n → Prop
  | 0, _, θ => θ.2 = 0
  | _ + 1, _, θ => HasZeroBias θ.1 ∧ θ.2.2 = 0

@[simp, grind =]
theorem hasZeroBias_zero_iff {n : Fin 2 → ℕ} (θ : NetParams n) : HasZeroBias θ ↔ θ.2 = 0 := Iff.rfl

@[simp, grind =]
theorem hasZeroBias_succ_iff {d : ℕ} {n : Fin (d + 3) → ℕ} (θ : NetParams n) :
    HasZeroBias θ ↔ HasZeroBias θ.1 ∧ θ.2.2 = 0 := Iff.rfl

/-- Positive witness for `HasZeroBias` on a nontrivial single-layer architecture. -/
theorem hasZeroBias_zero_witness : HasZeroBias (d := 0) (n := fun _ : Fin 2 ↦ 1) (0, 0) := rfl

/-- Negative witness for `HasZeroBias` on a nontrivial single-layer architecture. -/
theorem not_hasZeroBias_one_witness :
    ¬ HasZeroBias (d := 0) (n := fun _ : Fin 2 ↦ 1) (0, fun _ ↦ 1) := by
  intro h; have h0 := congr_fun h 0; norm_num at h0

/-- Deep linear network identity: when `σ = id` and all biases vanish, `preAct` is given by the
product of the scaled layer weight matrices applied to the input vector. -/
theorem preAct_id_zero_bias (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n), HasZeroBias θ →
      ∀ x : EuclideanSpace ℝ (Fin (n 0)),
        preAct id C_W n θ x = WithLp.toLp 2 ((scaledWeightProd C_W n θ).mulVec x.ofLp)
  | 0, n, θ, hθ, x => by
    rw [preAct_zero_eq_fcLayerEval, fcLayerEval_def, hθ, add_zero, scaledWeightProd_zero]
  | d + 1, n, θ, hθ, x => by
    let prev : Matrix (Fin (n (Fin.last (d + 1)).castSucc)) (Fin (n 0)) ℝ :=
      scaledWeightProd C_W (Fin.init n) θ.1
    have hih := preAct_id_zero_bias C_W (Fin.init n) θ.1 hθ.1 x
    have hvec : (fun j ↦ preAct id C_W (Fin.init n) θ.1 x j) = prev.mulVec x.ofLp := by
      ext j; exact congr_arg (fun v : EuclideanSpace ℝ _ ↦ v j) hih
    ext i
    simp only [preAct_succ_apply, hθ.2, Pi.zero_apply, zero_add, id_eq, hvec,
      scaledWeightProd_succ]
    change Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
        ∑ j, θ.2.1 i j * prev.mulVec x.ofLp j =
      (scaledWeightMatrix C_W θ.2.1 * prev).mulVec x.ofLp i
    rw [← Matrix.mulVec_mulVec]
    simp [scaledWeightMatrix_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]

/-- Joint continuity of `preAct` in the network parameters and input vector when `σ` is
continuous. -/
theorem continuous_preAct_uncurry {σ : ℝ → ℝ} (hσ : Continuous σ) (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ),
      Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦ preAct σ C_W n p.1 p.2)
  | 0, n => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hb : Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦ p.1.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    have hw : ∀ j, Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦ p.1.1 i j) :=
      fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp continuous_fst))
    exact hb.add (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (hw j).mul ((PiLp.continuous_apply 2 _ j).comp continuous_snd)))
  | _ + 1, n => by
    have hih := continuous_preAct_uncurry hσ C_W (Fin.init n)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hb : Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦ p.1.2.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hw : ∀ j, Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦ p.1.2.1 i j) :=
      fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    have hprev : Continuous (fun p : NetParams n × EuclideanSpace ℝ (Fin (n 0)) ↦
        preAct σ C_W (Fin.init n) p.1.1 p.2) :=
      hih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact hb.add (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (hw j).mul (hσ.comp ((PiLp.continuous_apply 2 _ j).comp hprev))))

/-- For fixed network parameters `θ`, `x ↦ preAct σ C_W n θ x` is continuous whenever `σ` is. -/
theorem continuous_preAct {σ : ℝ → ℝ} (hσ : Continuous σ) (C_W : ℝ) {d : ℕ}
    (n : Fin (d + 2) → ℕ) (θ : NetParams n) : Continuous (preAct σ C_W n θ) :=
  (continuous_preAct_uncurry hσ C_W n).comp (continuous_const.prodMk continuous_id)

/-- Each coordinate of `preAct σ C_W n · x` is measurable in the network parameters `θ`. -/
theorem measurable_preAct_apply {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (x : EuclideanSpace ℝ (Fin (n 0)))
      (i : Fin (n (Fin.last (d + 1)))),
      Measurable (fun θ : NetParams n ↦ preAct σ C_W n θ x i)
  | 0, n, x, i => by
    have hb : Measurable (fun θ : NetParams n ↦ θ.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hw : ∀ j : Fin (n 0), Measurable (fun θ : NetParams n ↦ θ.1 i j) := fun j ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    exact hb.add (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (hw j).mul measurable_const))
  | _ + 1, n, x, i => by
    have hb : Measurable (fun θ : NetParams n ↦ θ.2.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    have hw : ∀ j, Measurable (fun θ : NetParams n ↦ θ.2.1 i j) := fun j ↦
      (measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    exact hb.add (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (hw j).mul (hσ.comp ((measurable_preAct_apply hσ C_W (Fin.init n) x j).comp measurable_fst))))

/-- The pre-activation vector `θ ↦ preAct σ C_W n θ x` is measurable in `θ`. -/
theorem measurable_preAct {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) {d : ℕ}
    (n : Fin (d + 2) → ℕ) (x : EuclideanSpace ℝ (Fin (n 0))) :
    Measurable (fun θ : NetParams n ↦ preAct σ C_W n θ x) := by
  have heq : (fun θ : NetParams n ↦ preAct σ C_W n θ x) =
      (WithLp.toLp 2) ∘ (fun θ i ↦ preAct σ C_W n θ x i) := rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun i ↦ measurable_preAct_apply hσ C_W n x i)

section PreActCont

variable (σ : ℝ → ℝ) (hσ : Continuous σ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 2) → ℕ)
  (T : Set (EuclideanSpace ℝ (Fin (n 0))))

/-- The network realization restricted to a subset `T ⊆ ℝ^{n₀}` viewed as a continuous map
`C(T, ℝ^{n_{d+1}})`. -/
noncomputable def preActCont (θ : NetParams n) :
    C(T, EuclideanSpace ℝ (Fin (n (Fin.last (d + 1))))) :=
  ⟨fun x ↦ preAct σ C_W n θ x.1, (continuous_preAct hσ C_W n θ).comp continuous_subtype_val⟩

theorem preActCont_def (θ : NetParams n) :
    preActCont σ hσ C_W n T θ =
      ⟨fun x ↦ preAct σ C_W n θ x.1, (continuous_preAct hσ C_W n θ).comp continuous_subtype_val⟩ :=
  rfl

@[simp, grind =]
theorem preActCont_apply (θ : NetParams n) (x : T) :
    preActCont σ hσ C_W n T θ x = preAct σ C_W n θ x.1 := rfl

/-- `θ ↦ preActCont` is continuous into `C(T, ℝ^{n_{d+1}})` with the compact-open topology. -/
theorem continuous_preActCont : Continuous (preActCont σ hσ C_W n T) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    (continuous_preAct_uncurry hσ C_W n).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- `θ ↦ preActCont` is Borel measurable into `C(T, ℝ^{n_{d+1}})`. -/
theorem measurable_preActCont : Measurable (preActCont σ hσ C_W n T) :=
  (continuous_preActCont σ hσ C_W n T).measurable

end PreActCont

/-! ### Row symmetry and exchangeability -/

/-- Permute the `k` output rows (both weights and biases) of a single layer along `e`. -/
def permLayerParams {m k : ℕ} (e : Fin k ≃ Fin k) (p : LayerParams m k) : LayerParams m k :=
  (fun i ↦ p.1 (e i), fun i ↦ p.2 (e i))

theorem permLayerParams_def {m k : ℕ} (e : Fin k ≃ Fin k) (p : LayerParams m k) :
    permLayerParams e p = (fun i ↦ p.1 (e i), fun i ↦ p.2 (e i)) := rfl

@[simp, grind =]
theorem permLayerParams_fst {m k : ℕ} (e : Fin k ≃ Fin k) (p : LayerParams m k) (i : Fin k) :
    (permLayerParams e p).1 i = p.1 (e i) := rfl

@[simp, grind =]
theorem permLayerParams_snd {m k : ℕ} (e : Fin k ≃ Fin k) (p : LayerParams m k) (i : Fin k) :
    (permLayerParams e p).2 i = p.2 (e i) := rfl

/-- Permute the output rows of the last layer of a network parameter tuple along `e`. -/
def permNetParams :
    ∀ {d : ℕ} {n : Fin (d + 2) → ℕ},
      (Fin (n (Fin.last (d + 1))) ≃ Fin (n (Fin.last (d + 1)))) → NetParams n → NetParams n
  | 0, _, e, θ => permLayerParams e θ
  | _ + 1, _, e, θ => (θ.1, permLayerParams e θ.2)

@[simp, grind =]
theorem permNetParams_zero {n : Fin 2 → ℕ} (e : Fin (n (Fin.last 1)) ≃ Fin (n (Fin.last 1)))
    (θ : NetParams n) : permNetParams e θ = permLayerParams e θ := rfl

@[simp, grind =]
theorem permNetParams_succ {d : ℕ} {n : Fin (d + 3) → ℕ}
    (e : Fin (n (Fin.last (d + 2))) ≃ Fin (n (Fin.last (d + 2)))) (θ : NetParams n) :
    permNetParams e θ = (θ.1, permLayerParams e θ.2) := rfl

/-- Permuting the output rows of the last layer permutes the corresponding pre-activation
coordinates. -/
@[simp, grind =]
theorem preAct_permNetParams (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 2) → ℕ)
    (e : Fin (n (Fin.last (d + 1))) ≃ Fin (n (Fin.last (d + 1)))) (θ : NetParams n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (i : Fin (n (Fin.last (d + 1)))) :
    preAct σ C_W n (permNetParams e θ) x i = preAct σ C_W n θ x (e i) := by cases d <;> rfl

/-- Row permutations of `LayerParams m k` preserve `layerMeasure μ C_b m k`. -/
theorem measurePreserving_permLayerParams (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C_b : ℝ≥0) {m k : ℕ} (e : Fin k ≃ Fin k) :
    MeasurePreserving (permLayerParams (m := m) e)
      (layerMeasure μ C_b m k) (layerMeasure μ C_b m k) := by
  have hw := measurePreserving_piCongrLeft (fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ μ) e.symm
  have hb := measurePreserving_piCongrLeft (fun _ : Fin k ↦ gaussianReal 0 C_b) e.symm
  have h1 : ∀ (f : Fin k → Fin m → ℝ) (i : Fin k),
      (Equiv.piCongrLeft (fun _ : Fin k ↦ Fin m → ℝ) e.symm) f i = f (e i) := fun f i ↦ by
    simpa using Equiv.piCongrLeft_apply_apply (P := fun _ : Fin k ↦ Fin m → ℝ) (e := e.symm) f (e i)
  have h2 : ∀ (f : Fin k → ℝ) (i : Fin k),
      (Equiv.piCongrLeft (fun _ : Fin k ↦ ℝ) e.symm) f i = f (e i) := fun f i ↦ by
    simpa using Equiv.piCongrLeft_apply_apply (P := fun _ : Fin k ↦ ℝ) (e := e.symm) f (e i)
  have heq : Prod.map (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ Fin m → ℝ) e.symm)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) e.symm) = permLayerParams (m := m) e := by
    ext p i j
    · exact congr_fun (h1 p.1 i) j
    · exact h2 p.2 i
  rw [layerMeasure_def, ← heq]
  exact hw.prod hb

/-- Permuting output rows of the last layer preserves `netMeasure`. -/
theorem measurePreserving_permNetParams (μ₁ μDeep : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 2) → ℕ)
    (e : Fin (n (Fin.last (d + 1))) ≃ Fin (n (Fin.last (d + 1)))) :
    MeasurePreserving (permNetParams e)
      (netMeasure μ₁ μDeep C_b n) (netMeasure μ₁ μDeep C_b n) := by
  cases d with
  | zero => exact measurePreserving_permLayerParams μ₁ C_b e
  | succ d =>
    exact (MeasurePreserving.id (netMeasure μ₁ μDeep C_b (Fin.init n))).prod
      (measurePreserving_permLayerParams μDeep C_b e)

/-- Permuting output rows of the last layer preserves `hybridNetMeasure`. -/
theorem measurePreserving_permNetParams_hybrid (μ₁ μDeep μLast : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] [IsProbabilityMeasure μLast]
    (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ)
    (e : Fin (n (Fin.last (d + 2))) ≃ Fin (n (Fin.last (d + 2)))) :
    MeasurePreserving (permNetParams e)
      (hybridNetMeasure μ₁ μDeep μLast C_b n) (hybridNetMeasure μ₁ μDeep μLast C_b n) :=
  (MeasurePreserving.id (netMeasure μ₁ μDeep C_b (Fin.init n))).prod
    (measurePreserving_permLayerParams μLast C_b e)

private theorem identDistrib_preAct_row_of_permInv {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    {d : ℕ} (n : Fin (d + 2) → ℕ) {ν : Measure (NetParams n)}
    (hν : ∀ e : Fin (n (Fin.last (d + 1))) ≃ Fin (n (Fin.last (d + 1))),
      MeasurePreserving (permNetParams e) ν ν)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin (n 0))) (i j : Fin (n (Fin.last (d + 1)))) :
    IdentDistrib
      (fun θ : NetParams n ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i : EuclideanSpace ℝ ι))
      (fun θ : NetParams n ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j : EuclideanSpace ℝ ι))
      ν ν := by
  let row (k : Fin (n (Fin.last (d + 1)))) (θ : NetParams n) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) k
  have hmeas : ∀ k, Measurable (row k) := fun k ↦ (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun α ↦ measurable_preAct_apply hσ C_W n (x α) k)
  let e := Equiv.swap i j
  have hcomp : row j = row i ∘ permNetParams e := by ext θ α; simp [row, e]
  refine ⟨(hmeas i).aemeasurable, (hmeas j).aemeasurable, ?_⟩
  change ν.map (row i) = ν.map (row j)
  rw [hcomp, ← Measure.map_map (hmeas i) (hν e).measurable, (hν e).map_eq]

private theorem identDistrib_preAct_row_pair_of_permInv {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    {d : ℕ} (n : Fin (d + 2) → ℕ) {ν : Measure (NetParams n)}
    (hν : ∀ e : Fin (n (Fin.last (d + 1))) ≃ Fin (n (Fin.last (d + 1))),
      MeasurePreserving (permNetParams e) ν ν)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    {i₁ i₂ j₁ j₂ : Fin (n (Fin.last (d + 1)))} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    IdentDistrib
      (fun θ : NetParams n ↦
        ((WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i₁ : EuclideanSpace ℝ ι),
         (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i₂ : EuclideanSpace ℝ ι)))
      (fun θ : NetParams n ↦
        ((WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j₁ : EuclideanSpace ℝ ι),
         (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j₂ : EuclideanSpace ℝ ι)))
      ν ν := by
  let row (k : Fin (n (Fin.last (d + 1)))) (θ : NetParams n) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) k
  have hmeas : ∀ k, Measurable (row k) := fun k ↦ (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun α ↦ measurable_preAct_apply hσ C_W n (x α) k)
  let e₁ := Equiv.swap i₁ j₁
  let e := e₁.trans (Equiv.swap (e₁ i₂) j₂)
  have he₁ : e i₁ = j₁ := by
    have hne : e₁ i₂ ≠ j₁ := fun h ↦ hi (e₁.injective (by simp [e₁, h]))
    simp [e, e₁, Equiv.swap_apply_of_ne_of_ne hne.symm hj]
  have he₂ : e i₂ = j₂ := by simp [e]
  have hcomp : (fun θ ↦ (row j₁ θ, row j₂ θ)) =
      (fun θ ↦ (row i₁ θ, row i₂ θ)) ∘ permNetParams e := by ext θ α <;> simp [row, he₁, he₂]
  refine ⟨((hmeas i₁).prodMk (hmeas i₂)).aemeasurable,
    ((hmeas j₁).prodMk (hmeas j₂)).aemeasurable, ?_⟩
  change ν.map (fun θ ↦ (row i₁ θ, row i₂ θ)) = ν.map (fun θ ↦ (row j₁ θ, row j₂ θ))
  rw [hcomp, ← Measure.map_map ((hmeas i₁).prodMk (hmeas i₂)) (hν e).measurable, (hν e).map_eq]

/-- Under `netMeasure`, any two output rows of `preAct` across a family of inputs are identically
distributed. -/
theorem identDistrib_preAct_row {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) (μ₁ μDeep : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0) {d : ℕ}
    (n : Fin (d + 2) → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    (i j : Fin (n (Fin.last (d + 1)))) :
    IdentDistrib
      (fun θ : NetParams n ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i : EuclideanSpace ℝ ι))
      (fun θ : NetParams n ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j : EuclideanSpace ℝ ι))
      (netMeasure μ₁ μDeep C_b n) (netMeasure μ₁ μDeep C_b n) :=
  identDistrib_preAct_row_of_permInv hσ C_W n (measurePreserving_permNetParams μ₁ μDeep C_b n) x i j

/-- Under `netMeasure`, any two distinct pairs of output rows of `preAct` across a family of
inputs have the same joint distribution. -/
theorem identDistrib_preAct_row_pair {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    (μ₁ μDeep : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 2) → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    {i₁ i₂ j₁ j₂ : Fin (n (Fin.last (d + 1)))} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    IdentDistrib
      (fun θ : NetParams n ↦
        ((WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i₁ : EuclideanSpace ℝ ι),
         (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i₂ : EuclideanSpace ℝ ι)))
      (fun θ : NetParams n ↦
        ((WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j₁ : EuclideanSpace ℝ ι),
         (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j₂ : EuclideanSpace ℝ ι)))
      (netMeasure μ₁ μDeep C_b n) (netMeasure μ₁ μDeep C_b n) :=
  identDistrib_preAct_row_pair_of_permInv hσ C_W n
    (measurePreserving_permNetParams μ₁ μDeep C_b n) x hi hj

/-- Under `hybridNetMeasure`, any two output rows of `preAct` across a family of inputs are
identically distributed. -/
theorem identDistrib_preAct_row_hybrid {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    (μ₁ μDeep μLast : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep]
    [IsProbabilityMeasure μLast] (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) (i j : Fin (n (Fin.last (d + 2)))) :
    IdentDistrib
      (fun θ : NetParams n ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i : EuclideanSpace ℝ ι))
      (fun θ : NetParams n ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j : EuclideanSpace ℝ ι))
      (hybridNetMeasure μ₁ μDeep μLast C_b n) (hybridNetMeasure μ₁ μDeep μLast C_b n) :=
  identDistrib_preAct_row_of_permInv hσ C_W n
    (measurePreserving_permNetParams_hybrid μ₁ μDeep μLast C_b n) x i j

/-- Under `hybridNetMeasure`, any two distinct pairs of output rows of `preAct` across a family of
inputs have the same joint distribution. -/
theorem identDistrib_preAct_row_pair_hybrid {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    (μ₁ μDeep μLast : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep]
    [IsProbabilityMeasure μLast] (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    {i₁ i₂ j₁ j₂ : Fin (n (Fin.last (d + 2)))} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    IdentDistrib
      (fun θ : NetParams n ↦
        ((WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i₁ : EuclideanSpace ℝ ι),
         (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i₂ : EuclideanSpace ℝ ι)))
      (fun θ : NetParams n ↦
        ((WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j₁ : EuclideanSpace ℝ ι),
         (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) j₂ : EuclideanSpace ℝ ι)))
      (hybridNetMeasure μ₁ μDeep μLast C_b n) (hybridNetMeasure μ₁ μDeep μLast C_b n) :=
  identDistrib_preAct_row_pair_of_permInv hσ C_W n
    (measurePreserving_permNetParams_hybrid μ₁ μDeep μLast C_b n) x hi hj

/-! ### Positive-semidefinite Gram helpers and conditional covariance matrix -/

private theorem posSemidef_add_mul_sum {ι κ : Type*} [Fintype κ] {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (f : ι → κ → ℝ) :
    (Matrix.of fun α β ↦ c₁ + c₂ * ∑ j : κ, f α j * f β j).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext α β; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · simp only [Finsupp.sum, star_trivial, Matrix.of_apply]
    have hq :
        (∑ α ∈ v.support, ∑ β ∈ v.support, v α * (c₁ + c₂ * ∑ j : κ, f α j * f β j) * v β) =
          c₁ * (∑ α ∈ v.support, v α) ^ 2 +
            c₂ * ∑ j : κ, (∑ α ∈ v.support, v α * f α j) ^ 2 := by
      have h1 : c₁ * (∑ α ∈ v.support, v α) ^ 2 =
          ∑ α ∈ v.support, ∑ β ∈ v.support, c₁ * (v α * v β) := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have h2 : c₂ * ∑ j : κ, (∑ α ∈ v.support, v α * f α j) ^ 2 =
          ∑ α ∈ v.support, ∑ β ∈ v.support, ∑ j : κ, c₂ * ((v α * f α j) * (v β * f β j)) := by
        calc c₂ * ∑ j : κ, (∑ α ∈ v.support, v α * f α j) ^ 2
            = ∑ j : κ, ∑ α ∈ v.support, ∑ β ∈ v.support, c₂ * ((v α * f α j) * (v β * f β j)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ α ∈ v.support, ∑ j : κ, ∑ β ∈ v.support, c₂ * ((v α * f α j) * (v β * f β j)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq]
    exact add_nonneg (mul_nonneg hc₁ (sq_nonneg _))
      (mul_nonneg hc₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem posSemidef_add_mul_integral {ι Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {f : ι → Ω → ℝ}
    (hf : ∀ α β : ι, Integrable (fun ω ↦ f α ω * f β ω) ν) :
    (Matrix.of fun α β ↦ c₁ + c₂ * ∫ ω, f α ω * f β ω ∂ν).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext α β; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    congr 2; exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  · simp only [Finsupp.sum, star_trivial, Matrix.of_apply]
    have hint : ∀ α β : ι, Integrable (fun ω ↦ (v α * f α ω) * (v β * f β ω)) ν := fun α β ↦
      ((hf α β).const_mul (v α * v β)).congr (.of_forall fun ω ↦ by ring)
    have hq :
        (∑ α ∈ v.support, ∑ β ∈ v.support, v α * (c₁ + c₂ * ∫ ω, f α ω * f β ω ∂ν) * v β) =
          c₁ * (∑ α ∈ v.support, v α) ^ 2 +
            c₂ * ∫ ω, (∑ α ∈ v.support, v α * f α ω) ^ 2 ∂ν := by
      have hterm : ∀ α β : ι,
          v α * (c₁ + c₂ * ∫ ω, f α ω * f β ω ∂ν) * v β =
            c₁ * (v α * v β) + c₂ * ∫ ω, (v α * f α ω) * (v β * f β ω) ∂ν := fun α β ↦ by
        have hmul : (∫ ω, (v α * f α ω) * (v β * f β ω) ∂ν) =
            (v α * v β) * ∫ ω, f α ω * f β ω ∂ν := by
          rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦ by ring)
        rw [hmul]; ring
      have h1 : c₁ * (∑ α ∈ v.support, v α) ^ 2 =
          ∑ α ∈ v.support, ∑ β ∈ v.support, c₁ * (v α * v β) := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have h2 : ∫ ω, (∑ α ∈ v.support, v α * f α ω) ^ 2 ∂ν =
          ∑ α ∈ v.support, ∑ β ∈ v.support, ∫ ω, (v α * f α ω) * (v β * f β ω) ∂ν := by
        calc ∫ ω, (∑ α ∈ v.support, v α * f α ω) ^ 2 ∂ν
            = ∫ ω, ∑ α ∈ v.support, ∑ β ∈ v.support, (v α * f α ω) * (v β * f β ω) ∂ν :=
              integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [sq, Finset.sum_mul_sum])
          _ = ∑ α ∈ v.support, ∫ ω, ∑ β ∈ v.support, (v α * f α ω) * (v β * f β ω) ∂ν :=
              integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint α β
          _ = _ := Finset.sum_congr rfl fun α _ ↦ integral_finsetSum _ fun β _ ↦ hint α β
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [h1, h2, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hq]
    exact add_nonneg (mul_nonneg hc₁ (sq_nonneg _))
      (mul_nonneg hc₂ (integral_nonneg fun _ ↦ sq_nonneg _))

section CondCov

variable (σ : ℝ → ℝ) (C_W : ℝ) (C_b : ℝ≥0)

/-- Random conditional covariance matrix
`Σ_{αβ} = C_b + (C_W / n_{d+1}) ∑_j σ(z_{j;α}) σ(z_{j;β})` associated with layer `d + 1`
pre-activations on an input family `x`. -/
noncomputable def condCovMatrix {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ (C_b : ℝ) + (C_W / (n (Fin.last (d + 1)) : ℝ)) *
    ∑ j : Fin (n (Fin.last (d + 1))), σ (preAct σ C_W n θ (x α) j) * σ (preAct σ C_W n θ (x β) j)

theorem condCovMatrix_def {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) :
    condCovMatrix σ C_W C_b n θ x =
      Matrix.of fun α β ↦ (C_b : ℝ) + (C_W / (n (Fin.last (d + 1)) : ℝ)) *
        ∑ j : Fin (n (Fin.last (d + 1))),
          σ (preAct σ C_W n θ (x α) j) * σ (preAct σ C_W n θ (x β) j) := rfl

@[simp, grind =]
theorem condCovMatrix_apply {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) (α β : ι) :
    condCovMatrix σ C_W C_b n θ x α β = (C_b : ℝ) + (C_W / (n (Fin.last (d + 1)) : ℝ)) *
      ∑ j : Fin (n (Fin.last (d + 1))),
        σ (preAct σ C_W n θ (x α) j) * σ (preAct σ C_W n θ (x β) j) := rfl

end CondCov

/-- The conditional covariance matrix `condCovMatrix σ C_W C_b n θ x` is positive semidefinite
whenever `0 ≤ C_W`. -/
theorem condCovMatrix_posSemidef (σ : ℝ → ℝ) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 2) → ℕ) (θ : NetParams n) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) : (condCovMatrix σ C_W C_b n θ x).PosSemidef :=
  posSemidef_add_mul_sum C_b.coe_nonneg (div_nonneg hCW (Nat.cast_nonneg _))
    (fun α j ↦ σ (preAct σ C_W n θ (x α) j))

/-- The conditional covariance matrix depends measurably on the network parameters `θ`. -/
theorem measurable_condCovMatrix {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 2) → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin (n 0))) :
    Measurable (fun θ : NetParams n ↦ condCovMatrix σ C_W C_b n θ x) := by
  rw [Matrix.measurable_iff]
  intro α β
  change Measurable fun θ : NetParams n ↦
    (C_b : ℝ) + (C_W / (n (Fin.last (d + 1)) : ℝ)) *
      ∑ j : Fin (n (Fin.last (d + 1))),
        σ (preAct σ C_W n θ (x α) j) * σ (preAct σ C_W n θ (x β) j)
  exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
    (hσ.comp (measurable_preAct_apply hσ C_W n (x α) j)).mul
      (hσ.comp (measurable_preAct_apply hσ C_W n (x β) j))))

/-! ### Recursive NNGP covariance kernel -/

/-- The `2 × 2` Gram matrix of a kernel `K : α → α → ℝ` evaluated on a pair `(x, y)`. -/
def kernelMatrix2 {α : Type*} (K : α → α → ℝ) (x y : α) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then K x x else K x y) else (if j = 0 then K y x else K y y)

theorem kernelMatrix2_def {α : Type*} (K : α → α → ℝ) (x y : α) :
    kernelMatrix2 K x y = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then K x x else K x y) else (if j = 0 then K y x else K y y) := rfl

@[simp, grind =]
theorem kernelMatrix2_apply {α : Type*} (K : α → α → ℝ) (x y : α) (i j : Fin 2) :
    kernelMatrix2 K x y i j =
      if i = 0 then (if j = 0 then K x x else K x y) else (if j = 0 then K y x else K y y) := rfl

/-- `kernelMatrix2 K (x α) (x β)` is the `2 × 2` principal submatrix of the Gram matrix of `K` on
`x` along `i ↦ if i = 0 then α else β`. -/
theorem kernelMatrix2_eq_submatrix {α ι : Type*} (K : α → α → ℝ) (x : ι → α) (a b : ι) :
    kernelMatrix2 K (x a) (x b) =
      (Matrix.of fun u v ↦ K (x u) (x v)).submatrix
        (fun i : Fin 2 ↦ if i = 0 then a else b) (fun i : Fin 2 ↦ if i = 0 then a else b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

section NNGPKernel

variable (σ : ℝ → ℝ) (μ : Measure ℝ) (C_W : ℝ) (C_b : ℝ≥0) (n₀ : ℕ)

/-- Recursive NNGP covariance kernel `K^{(d + 2)}` for a fully connected neural network with
activation `σ`, layer-1 weight law `μ`, variance parameters `C_W`, `C_b`, and input dimension `n₀`.
Index `d = 0` corresponds to `K^{(2)}` (depth `L = 1`) and `d + 1` corresponds to `K^{(d + 3)}`. -/
noncomputable def nngpKernel : ℕ → EuclideanSpace ℝ (Fin n₀) → EuclideanSpace ℝ (Fin n₀) → ℝ
  | 0, x, y => (C_b : ℝ) + C_W * ∫ θ : LayerParams n₀ 1,
      σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ x (0 : Fin 1)) *
        σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ y (0 : Fin 1))
      ∂layerMeasure μ C_b n₀ 1
  | d + 1, x, y => (C_b : ℝ) + C_W * ∫ z : EuclideanSpace ℝ (Fin 2), σ (z 0) * σ (z 1)
      ∂multivariateGaussian 0 (kernelMatrix2 (nngpKernel d) x y)

theorem nngpKernel_zero_eq (x y : EuclideanSpace ℝ (Fin n₀)) :
    nngpKernel σ μ C_W C_b n₀ 0 x y = (C_b : ℝ) + C_W * ∫ θ : LayerParams n₀ 1,
      σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ x (0 : Fin 1)) *
        σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ y (0 : Fin 1))
      ∂layerMeasure μ C_b n₀ 1 := rfl

theorem nngpKernel_succ_eq (d : ℕ) (x y : EuclideanSpace ℝ (Fin n₀)) :
    nngpKernel σ μ C_W C_b n₀ (d + 1) x y =
      (C_b : ℝ) + C_W * ∫ z : EuclideanSpace ℝ (Fin 2), σ (z 0) * σ (z 1)
        ∂multivariateGaussian 0 (kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) x y) := rfl

/-- Gram matrix of `nngpKernel σ μ C_W C_b n₀ d` on an input family `x`. -/
noncomputable def nngpKernelMatrix (d : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n₀)) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ nngpKernel σ μ C_W C_b n₀ d (x α) (x β)

theorem nngpKernelMatrix_def (d : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    nngpKernelMatrix σ μ C_W C_b n₀ d x =
      Matrix.of fun α β ↦ nngpKernel σ μ C_W C_b n₀ d (x α) (x β) := rfl

@[simp, grind =]
theorem nngpKernelMatrix_apply (d : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    nngpKernelMatrix σ μ C_W C_b n₀ d x α β = nngpKernel σ μ C_W C_b n₀ d (x α) (x β) := rfl

/-- Symmetry of the recursive NNGP covariance kernel: `K^{(d+2)}(x, y) = K^{(d+2)}(y, x)`. -/
theorem nngpKernel_symm :
    ∀ (d : ℕ) (x y : EuclideanSpace ℝ (Fin n₀)),
      nngpKernel σ μ C_W C_b n₀ d x y = nngpKernel σ μ C_W C_b n₀ d y x
  | 0, x, y => by
    simp only [nngpKernel_zero_eq]; congr 2
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  | d + 1, x, y => by
    simp only [nngpKernel_succ_eq]; congr 2
    let Sxy := kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) x y
    let Syx := kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) y x
    have hsub : Syx = Sxy.submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sxy, Syx]
    have hsub' : Sxy = Syx.submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sxy, Syx]
    by_cases hpsd : Sxy.PosSemidef
    · let swapEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (Equiv.swap (0 : Fin 2) 1 i)
          invFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (Equiv.swap (0 : Fin 2) 1 i)
          left_inv := fun z ↦ by ext i; fin_cases i <;> simp
          right_inv := fun z ↦ by ext i; fin_cases i <;> simp
          measurable_toFun := (WithLp.measurable_toLp 2 _).comp
            (Measurable.of_eval fun i ↦ (PiLp.continuous_apply 2 _ _).measurable)
          measurable_invFun := (WithLp.measurable_toLp 2 _).comp
            (Measurable.of_eval fun i ↦ (PiLp.continuous_apply 2 _ _).measurable) }
      have hzero : (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext i; rfl
      have hmap : (multivariateGaussian 0 Sxy).map swapEquiv = multivariateGaussian 0 Syx := by
        simpa [swapEquiv, hsub, hzero] using
          TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) hpsd
            (Equiv.swap (0 : Fin 2) 1)
      rw [← hmap, integral_map_equiv]
      exact integral_congr_ae (.of_forall fun z ↦ by simp [swapEquiv, mul_comm])
    · have hpsd' : ¬ Syx.PosSemidef := fun h ↦ hpsd (hsub' ▸ h.submatrix _)
      rw [multivariateGaussian_of_not_posSemidef 0 hpsd,
        multivariateGaussian_of_not_posSemidef 0 hpsd']

end NNGPKernel

/-- Diagonal entries of the recursive NNGP covariance kernel are nonnegative when `0 ≤ C_W`. -/
theorem nngpKernel_nonneg_diag (σ : ℝ → ℝ) (μ : Measure ℝ) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (C_b : ℝ≥0) (n₀ : ℕ) :
    ∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin n₀)), 0 ≤ nngpKernel σ μ C_W C_b n₀ d x x
  | 0, x => by
    rw [nngpKernel_zero_eq]
    exact add_nonneg C_b.coe_nonneg (mul_nonneg hCW (integral_nonneg fun _ ↦ mul_self_nonneg _))
  | d + 1, x => by
    rw [nngpKernel_succ_eq]
    refine add_nonneg C_b.coe_nonneg (mul_nonneg hCW ?_)
    set a : ℝ := nngpKernel σ μ C_W C_b n₀ d x x
    have ha : 0 ≤ a := nngpKernel_nonneg_diag σ μ hCW C_b n₀ d x
    let M₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
    have hM₁ : M₁.PosSemidef := by
      simpa [M₁] using posSemidef_add_mul_sum (ι := Fin 1) (κ := Fin 1) le_rfl ha (fun _ _ ↦ 1)
    have hsub : M₁.submatrix (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ : Fin 2 ↦ (0 : Fin 1)) =
        kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) x x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, a]
    have hzero : (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext i; rfl
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) M₁).map
          (fun w ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ w 0) =
        multivariateGaussian 0 (kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) x x) := by
      simpa [hsub, hzero] using TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 1)) hM₁ (fun _ : Fin 2 ↦ (0 : Fin 1))
    have hae_eq : ∀ᵐ z ∂multivariateGaussian 0 (kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) x x),
        z 0 = z 1 := by
      rw [← hmap]
      have hmeas_g : AEMeasurable (fun w : EuclideanSpace ℝ (Fin 1) ↦
          (WithLp.toLp 2 fun _ : Fin 2 ↦ w 0 : EuclideanSpace ℝ (Fin 2)))
          (multivariateGaussian 0 M₁) := ((WithLp.measurable_toLp 2 _).comp
        (Measurable.of_eval fun _ ↦ (PiLp.continuous_apply 2 _ 0).measurable)).aemeasurable
      rw [ae_map_iff hmeas_g (isClosed_eq (PiLp.continuous_apply 2 _ 0)
        (PiLp.continuous_apply 2 _ 1)).measurableSet]
      exact .of_forall fun _ ↦ rfl
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_eq] with z hz; rw [hz]; exact mul_self_nonneg _

private theorem memLp_poly_comp_of_memLp_all {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ) {f : Ω → ℝ}
    (hf : ∀ p : ℕ, MemLp f p ν) : MemLp (fun ω ↦ σ (f ω)) 2 ν := by
  obtain ⟨C, k, hC, hbound⟩ := hσ.exists_nat_poly_bound
  have hmeas : AEStronglyMeasurable (fun ω ↦ σ (f ω)) ν :=
    (hσ.measurable.comp_aemeasurable (hf 1).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hpow : MemLp (fun ω ↦ |f ω| ^ k) 2 ν := by
    have h2k : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * k)) ν := by
      cases k with
      | zero => simp
      | succ m => simpa only [Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_natCast] using
          (hf (2 * (m + 1))).integrable_norm_pow'
    have hmeas_p : AEStronglyMeasurable (fun ω ↦ |f ω| ^ k) ν :=
      ((continuous_abs.pow k).measurable.comp_aemeasurable
        (hf 1).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas_p]
    refine h2k.congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm]
  refine (((memLp_const (1 : ℝ)).add hpow).const_mul C).mono' hmeas (.of_forall fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using hbound (f ω)

/-- Under `layerMeasure μ C_b n₀ 1`, products `σ(z_{1;x}^{(1)}) * σ(z_{1;y}^{(1)})` are integrable
whenever `σ` is `IsPolyBoundedAbsCont` and `μ` is `IsCenteredUnitVarAllMoments`. -/
theorem integrable_sigma_mul_sigma_layerMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ) (C_W : ℝ) (C_b : ℝ≥0) (n₀ : ℕ)
    (x y : EuclideanSpace ℝ (Fin n₀)) :
    Integrable (fun θ : LayerParams n₀ 1 ↦
      σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ x (0 : Fin 1)) *
        σ (preAct σ C_W (fun i : Fin 2 ↦ if i = 0 then n₀ else 1) θ y (0 : Fin 1)))
      (layerMeasure μ C_b n₀ 1) := by
  have := hμ.isProbabilityMeasure
  let n : Fin 2 → ℕ := fun i ↦ if i = 0 then n₀ else 1
  have hmemLp_pre : ∀ (u : EuclideanSpace ℝ (Fin n₀)) (p : ℕ),
      MemLp (fun θ : LayerParams n₀ 1 ↦ preAct σ C_W n θ u (0 : Fin 1)) p
        (layerMeasure μ C_b n₀ 1) := fun u p ↦ by
    have hbias : MemLp (fun θ : LayerParams n₀ 1 ↦ θ.2 0) p (layerMeasure μ C_b n₀ 1) :=
      (memLp_id_gaussianReal' (p : ℝ≥0∞) (by simp)).comp_measurePreserving <|
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 C_b) 0).comp
          MeasureTheory.measurePreserving_snd
    have hweight : ∀ j : Fin n₀,
        MemLp (fun θ : LayerParams n₀ 1 ↦ θ.1 0 j) p (layerMeasure μ C_b n₀ 1) := fun j ↦
      (hμ.2.2.2 p).comp_measurePreserving <|
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n₀ ↦ μ) j).comp <|
          (MeasureTheory.measurePreserving_eval
            (fun _ : Fin 1 ↦ Measure.pi fun _ : Fin n₀ ↦ μ) 0).comp
            MeasureTheory.measurePreserving_fst
    have hsum : MemLp (fun θ : LayerParams n₀ 1 ↦ ∑ j : Fin n₀, θ.1 0 j * u j) p
        (layerMeasure μ C_b n₀ 1) := memLp_finsetSum _ fun j _ ↦ (hweight j).mul_const (u j)
    exact hbias.add (hsum.const_mul (Real.sqrt (C_W / (n₀ : ℝ))))
  exact (memLp_poly_comp_of_memLp_all hσ (hmemLp_pre x)).integrable_mul
    (memLp_poly_comp_of_memLp_all hσ (hmemLp_pre y))

/-- Under any centered multivariate Gaussian measure `multivariateGaussian 0 S`, products
`σ (z α) * σ (z β)` are integrable whenever `σ` is `IsPolyBoundedAbsCont`. -/
theorem integrable_sigma_mul_sigma_multivariateGaussian {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (α β : ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ σ (z α) * σ (z β)) (multivariateGaussian 0 S) := by
  have hmemLp_coord : ∀ (i : ι) (p : ℕ),
      MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) p (multivariateGaussian 0 S) := fun i p ↦ by
    by_cases hS : S.PosSemidef
    · exact (memLp_id_gaussianReal' (p : ℝ≥0∞) (by simp)).comp_measurePreserving
        (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i))
    · rw [multivariateGaussian_of_not_posSemidef 0 hS]
      exact MemLp.of_bound (PiLp.continuous_apply 2 _ i).aestronglyMeasurable 0 (by simp)
  exact (memLp_poly_comp_of_memLp_all hσ (hmemLp_coord α)).integrable_mul
    (memLp_poly_comp_of_memLp_all hσ (hmemLp_coord β))

private theorem nngpKernel_succ_eq_integral_multivariateGaussian_of_posSemidef
    {σ : ℝ → ℝ} (hσ : Measurable σ) (μ : Measure ℝ) (C_W : ℝ) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (hS : (nngpKernelMatrix σ μ C_W C_b n₀ d x).PosSemidef) (α β : ι) :
    nngpKernel σ μ C_W C_b n₀ (d + 1) (x α) (x β) =
      (C_b : ℝ) +
        C_W * ∫ z : EuclideanSpace ℝ ι, σ (z α) * σ (z β)
          ∂multivariateGaussian 0 (nngpKernelMatrix σ μ C_W C_b n₀ d x) := by
  rw [nngpKernel_succ_eq]; congr 2
  let pairMap : Fin 2 → ι := fun i ↦ if i = 0 then α else β
  have hsub : (nngpKernelMatrix σ μ C_W C_b n₀ d x).submatrix pairMap pairMap =
      kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) (x α) (x β) :=
    (kernelMatrix2_eq_submatrix (nngpKernel σ μ C_W C_b n₀ d) x α β).symm
  have hzero : (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext i; rfl
  have hmap :
      (multivariateGaussian 0 (nngpKernelMatrix σ μ C_W C_b n₀ d x)).map
        (fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i : Fin 2 ↦ z (pairMap i)) =
      multivariateGaussian 0 (kernelMatrix2 (nngpKernel σ μ C_W C_b n₀ d) (x α) (x β)) := by
    simpa [hsub, hzero] using
      TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS pairMap
  rw [← hmap, integral_map]
  · exact integral_congr_ae (.of_forall fun z ↦ by simp [pairMap])
  · exact ((WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
      (Measurable.of_eval fun i : Fin 2 ↦
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (pairMap i)).measurable)).aemeasurable
  · exact ((hσ.comp (PiLp.continuous_apply 2 _ 0).measurable).mul
      (hσ.comp (PiLp.continuous_apply 2 _ 1).measurable)).aestronglyMeasurable

/-- The Gram matrix `nngpKernelMatrix σ μ C_W C_b n₀ d x` is positive semidefinite for every
depth `d` and input family `x`, provided `σ` is `IsPolyBoundedAbsCont`, `μ` is
`IsCenteredUnitVarAllMoments`, and `0 ≤ C_W`. -/
theorem nngpKernelMatrix_posSemidef {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (C_b : ℝ≥0) (n₀ : ℕ) :
    ∀ (d : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)),
      (nngpKernelMatrix σ μ C_W C_b n₀ d x).PosSemidef
  | 0, _, x =>
    posSemidef_add_mul_integral C_b.coe_nonneg hCW fun α β ↦
      integrable_sigma_mul_sigma_layerMeasure hσ hμ C_W C_b n₀ (x α) (x β)
  | d + 1, _, x => by
    classical
    refine ⟨?_, fun v ↦ ?_⟩
    · ext α β
      simp only [Matrix.conjTranspose_apply, star_trivial, nngpKernelMatrix_apply]
      exact nngpKernel_symm σ μ C_W C_b n₀ (d + 1) (x β) (x α)
    · let s := v.support
      let y : s → EuclideanSpace ℝ (Fin n₀) := fun a ↦ x a.1
      let S := nngpKernelMatrix σ μ C_W C_b n₀ d y
      have hS : S.PosSemidef := nngpKernelMatrix_posSemidef hσ hμ hCW C_b n₀ d y
      have hMs : (nngpKernelMatrix σ μ C_W C_b n₀ (d + 1) y).PosSemidef := by
        have hM := posSemidef_add_mul_integral C_b.coe_nonneg hCW
          (integrable_sigma_mul_sigma_multivariateGaussian hσ S)
        convert hM using 1
        ext a b
        exact nngpKernel_succ_eq_integral_multivariateGaussian_of_posSemidef
          hσ.measurable μ C_W C_b n₀ d y hS a b
      let vs : s →₀ ℝ := Finsupp.equivFunOnFinite.symm fun a : s ↦ v a.1
      have hvs_supp : vs.support = Finset.univ := by
        ext a
        simpa [vs] using Finsupp.mem_support_iff.mp a.2
      have hsum_eq :
          (v.sum fun α vα ↦ v.sum fun β vβ ↦
            star vα * nngpKernelMatrix σ μ C_W C_b n₀ (d + 1) x α β * vβ) =
          vs.sum fun a va ↦ vs.sum fun b vb ↦
            star va * nngpKernelMatrix σ μ C_W C_b n₀ (d + 1) y a b * vb := by
        simp only [Finsupp.sum, hvs_supp, star_trivial, nngpKernelMatrix_apply]
        have hvs_val : ∀ a : s, vs a = v a.1 := fun _ ↦ rfl
        simp_rw [hvs_val]
        rw [← Finset.sum_attach s]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_attach s]
        rfl
      rw [hsum_eq]
      exact hMs.2 vs

/-- Joint Gaussian representation of the recursive NNGP covariance kernel:
`K^{(d+3)}(x_α, x_β) = C_b + C_W * 𝔼[σ(z_α) σ(z_β)]` where `z ~ 𝒩(0, K^{(d+2)}(x))`. -/
theorem nngpKernel_succ_eq_integral_multivariateGaussian
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    nngpKernel σ μ C_W C_b n₀ (d + 1) (x α) (x β) =
      (C_b : ℝ) +
        C_W * ∫ z : EuclideanSpace ℝ ι, σ (z α) * σ (z β)
          ∂multivariateGaussian 0 (nngpKernelMatrix σ μ C_W C_b n₀ d x) :=
  nngpKernel_succ_eq_integral_multivariateGaussian_of_posSemidef
    hσ.measurable μ C_W C_b n₀ d x
    (nngpKernelMatrix_posSemidef hσ hμ hCW C_b n₀ d x) α β

/-! ### Multi-index architecture and widths filter -/

section Widths

variable (n₀ nOut : ℕ)

/-- Assemble input dimension `n₀`, hidden layer widths `w : Fin L → ℕ`, and output dimension
`nOut` into the full layer-width tuple `Fin (L + 2) → ℕ`. -/
def fullWidths {L : ℕ} (w : Fin L → ℕ) : Fin (L + 2) → ℕ :=
  Fin.snoc (Fin.cons n₀ w) nOut

theorem fullWidths_def {L : ℕ} (w : Fin L → ℕ) :
    fullWidths n₀ nOut w = Fin.snoc (Fin.cons n₀ w) nOut := rfl

@[simp, grind =]
theorem fullWidths_zero {L : ℕ} (w : Fin L → ℕ) : fullWidths n₀ nOut w 0 = n₀ := by
  have h0 : (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc := rfl
  rw [fullWidths_def, h0, Fin.snoc_castSucc, Fin.cons_zero]

@[simp, grind =]
theorem fullWidths_last {L : ℕ} (w : Fin L → ℕ) :
    fullWidths n₀ nOut w (Fin.last (L + 1)) = nOut := by
  rw [fullWidths_def, Fin.snoc_last]

@[simp, grind =]
theorem fullWidths_castSucc_succ {L : ℕ} (w : Fin L → ℕ) (j : Fin L) :
    fullWidths n₀ nOut w j.castSucc.succ = w j := by
  rw [← Fin.castSucc_succ, fullWidths_def, Fin.snoc_castSucc, Fin.cons_succ]

theorem fullWidths_succ_castSucc {L : ℕ} (w : Fin L → ℕ) (j : Fin L) :
    fullWidths n₀ nOut w j.succ.castSucc = w j := by
  rw [Fin.castSucc_succ, fullWidths_castSucc_succ]

@[simp, grind =]
theorem init_fullWidths_succ {L : ℕ} (w : Fin (L + 1) → ℕ) :
    Fin.init (fullWidths n₀ nOut w) = fullWidths n₀ (w (Fin.last L)) (Fin.init w) := by
  ext i; rw [Fin.init_def]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · dsimp only
    have hl : (Fin.last (L + 1)).castSucc = (Fin.last L).succ.castSucc := by ext; simp
    rw [hl, fullWidths_succ_castSucc, fullWidths_last]
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · change fullWidths n₀ nOut w 0 = fullWidths n₀ (w (Fin.last L)) (Fin.init w) 0; simp
    · dsimp only
      have hk : k.succ.castSucc.castSucc = k.castSucc.succ.castSucc := by ext; simp
      rw [hk, fullWidths_succ_castSucc, fullWidths_succ_castSucc]; rfl

end Widths

/-- Product `atTop` filter on hidden-layer width tuples `Fin L → ℕ`, corresponding to sending all
`L` hidden layer widths simultaneously to infinity. -/
def widthsFilter (L : ℕ) : Filter (Fin L → ℕ) := Filter.pi fun _ : Fin L ↦ Filter.atTop

theorem widthsFilter_def (L : ℕ) : widthsFilter L = Filter.pi fun _ : Fin L ↦ Filter.atTop := rfl

/-- `widthsFilter L` is nontrivial (`NeBot`). -/
instance instNeBotWidthsFilter (L : ℕ) : Filter.NeBot (widthsFilter L) := by
  rw [widthsFilter_def]; exact Filter.pi_neBot.mpr fun _ ↦ inferInstance

/-- `widthsFilter L` is countably generated. -/
instance instIsCountablyGeneratedWidthsFilter (L : ℕ) :
    Filter.IsCountablyGenerated (widthsFilter L) := by
  rw [widthsFilter_def]; infer_instance

/-- Eventually along `widthsFilter L`, every hidden layer width is strictly positive. -/
theorem eventually_pos_widthsFilter (L : ℕ) : ∀ᶠ w in widthsFilter L, ∀ i : Fin L, 0 < w i := by
  rw [widthsFilter_def, Filter.eventually_all]
  exact fun i ↦ (Filter.tendsto_eval_pi (fun _ : Fin L ↦ (Filter.atTop : Filter ℕ)) i).eventually
    (Filter.eventually_gt_atTop 0)

/-- Sequential characterization of convergence along `widthsFilter L`. -/
theorem tendsto_widthsFilter_iff_seq {α : Type*} {L : ℕ} {f : (Fin L → ℕ) → α} {l : Filter α} :
    Tendsto f (widthsFilter L) l ↔
      ∀ (w : ℕ → Fin L → ℕ), (∀ i : Fin L, Tendsto (fun m ↦ w m i) atTop atTop) →
        Tendsto (fun m ↦ f (w m)) atTop l := by
  rw [Filter.tendsto_iff_seq_tendsto]
  refine ⟨fun h w hw ↦ h w ?_, fun h w hw ↦ h w ?_⟩
  · rw [widthsFilter_def, Filter.tendsto_pi]; exact hw
  · rw [widthsFilter_def, Filter.tendsto_pi] at hw; exact hw

/-- Dropping the last hidden-layer width maps `widthsFilter (L + 1)` to `widthsFilter L`. -/
theorem tendsto_widthsFilter_init (L : ℕ) :
    Tendsto (Fin.init : (Fin (L + 1) → ℕ) → Fin L → ℕ) (widthsFilter (L + 1)) (widthsFilter L) := by
  rw [widthsFilter_def, widthsFilter_def, Filter.tendsto_pi]
  exact fun i ↦ Filter.tendsto_eval_pi (fun _ : Fin (L + 1) ↦ (Filter.atTop : Filter ℕ)) i.castSucc

/-- Projecting to the last hidden-layer width maps `widthsFilter (L + 1)` to `atTop`. -/
theorem tendsto_widthsFilter_last (L : ℕ) :
    Tendsto (fun w : Fin (L + 1) → ℕ ↦ w (Fin.last L)) (widthsFilter (L + 1)) atTop := by
  rw [widthsFilter_def]
  exact Filter.tendsto_eval_pi (fun _ : Fin (L + 1) ↦ (Filter.atTop : Filter ℕ)) (Fin.last L)

end Papers.arxiv_2107_01562
