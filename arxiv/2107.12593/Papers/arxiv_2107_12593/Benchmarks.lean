module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Zheng Zhang, "PoBO: A
   Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs",
   arXiv:2107.12593v2, https://arxiv.org/abs/2107.12593. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12593.PoBOFramework
public import Papers.arxiv_2107_12593.UncertaintyModel

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Synthetic Function Benchmark and Moment-Bounding Infeasibility

This module formalizes the synthetic function benchmark and moment-bounding infeasibility analysis
from Section 5.1 (`numerical_result.tex`, Eq. (16), and Table I) of He and Zhang (*PoBO*,
`arXiv:2107.12593v2`):

1. **Synthetic Function (§5.1, `eq:syn_func`)**: explicit objective `synObjPoly` and quadratic
   constraints `synConstrPoly`, exact compact domain minimum
   `yieldMetricMin (synConstrPoly i) 1 synDesignBox (⋃ k, euclideanBox (synLowers k) (synUppers k))`
   equal to `-(12 / 5)` (scaling factor `5 / 12`), a degree-10 nonconvex polynomial kinship
   function `synPolyKinship10` strictly tighter than `(X + 1)^10`, and a concrete feasible PoBO
   design `x = (1 / 25, 0)` at `ε = 1 / 100` verified end-to-end with Tchakaloff cubature.
2. **Moment-Bounding Infeasibility at `ε = 1 / 100` (Table 1 `N/A`)**: unconditional proof via
   component-symmetry and total-variance lower bounds on `synUncertaintyMeasure` that
   `IsMomentBoundingFeasible` has an empty feasible set across all `x : EuclideanSpace ℝ (Fin 2)`
   at `ε = 1 / 100`.

## Main declarations

- `Papers.arxiv_2107_12593.synObjPoly`, `Papers.arxiv_2107_12593.synConstrPoly`,
  `Papers.arxiv_2107_12593.yieldMetricMin_synConstrPoly_eq`,
  `Papers.arxiv_2107_12593.synPolyKinship10`,
  `Papers.arxiv_2107_12593.isPolyKinship_synPolyKinship10`,
  `Papers.arxiv_2107_12593.not_convexOn_synPolyKinship10`,
  `Papers.arxiv_2107_12593.polyKinshipObj_synPolyKinship10_lt_pow_ten`,
  `Papers.arxiv_2107_12593.exists_pobo_feasible_synBenchmark_eps_one_hundredth`,
  `Papers.arxiv_2107_12593.not_isMomentBoundingFeasible_synBenchmark_eps_one_hundredth`.

## Source correspondence

- `numerical_result.tex`:
  - §5.1 / Eq. (16) / Table I: `synObjPoly`, `synConstrPoly`,
    `yieldMetricMin_synConstrPoly_eq`, `synPolyKinship10`,
    `exists_pobo_feasible_synBenchmark_eps_one_hundredth`,
    `not_isMomentBoundingFeasible_synBenchmark_eps_one_hundredth`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2107_12593

/-! ### Symmetry and mixture-variance helpers for truncated Gaussian mixtures -/

section TruncNormalMoments

private lemma neg_mem_euclideanBox_iff {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (-x) ∈ euclideanBox a b ↔ x ∈ euclideanBox (fun i ↦ -b i) (fun i ↦ -a i) := by
  simp only [mem_euclideanBox_iff, PiLp.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨neg_le.mp h.2, le_neg.mp h.1⟩,
    fun h ↦ ⟨le_neg.mp h.2, neg_le.mp h.1⟩⟩

private lemma neg_preimage_euclideanBox {d : ℕ} (a b : Fin d → ℝ) :
    Neg.neg ⁻¹' euclideanBox a b = euclideanBox (fun i ↦ -b i) (fun i ↦ -a i) := by
  ext x; exact neg_mem_euclideanBox_iff a b x

private lemma add_preimage_euclideanBox {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (a b : Fin d → ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ m + x) ⁻¹' euclideanBox a b =
      euclideanBox (fun i ↦ a i - m i) (fun i ↦ b i - m i) := by
  ext x; simp only [Set.mem_preimage, mem_euclideanBox_iff, PiLp.add_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

private lemma multivariateGaussianPDF_zero_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDF 0 S (-x) =
      TauCeti.Probability.multivariateGaussianPDF 0 S x := by
  simp only [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, map_neg, inner_neg_left,
    inner_neg_right, neg_neg]

private lemma multivariateGaussianPDF_add_left {d : ℕ} (m x : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.Probability.multivariateGaussianPDF m S (m + x) =
      TauCeti.Probability.multivariateGaussianPDF 0 S x := by
  simp only [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, add_sub_cancel_left]

private lemma multivariateGaussian_map_neg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S).map Neg.neg =
      multivariateGaussian 0 S := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    withDensity_apply _ (measurableSet_preimage measurable_neg hs),
    withDensity_apply _ hs]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map Neg.neg = volume :=
    Measure.map_neg_eq_self volume
  conv_rhs => rw [← hvol, setLIntegral_map hs
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S) measurable_neg]
  refine setLIntegral_congr_fun (measurableSet_preimage measurable_neg hs) ?_
  exact fun x _ ↦ (multivariateGaussianPDF_zero_neg S x).symm

private lemma multivariateGaussian_map_add {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (multivariateGaussian 0 S).map (fun x ↦ m + x) = multivariateGaussian m S := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add m) hs,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    withDensity_apply _ (measurableSet_preimage (measurable_const_add m) hs),
    withDensity_apply _ hs]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ m + x) = volume :=
    map_add_left_eq_self volume m
  conv_rhs => rw [← hvol, setLIntegral_map hs
    (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
    (measurable_const_add m)]
  refine setLIntegral_congr_fun (measurableSet_preimage (measurable_const_add m) hs) ?_
  exact fun x _ ↦ (multivariateGaussianPDF_add_left m x S).symm

private lemma truncMultiNormal_map_neg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (a b : Fin d → ℝ) :
    (truncMultiNormal (0 : EuclideanSpace ℝ (Fin d)) S a b).map Neg.neg =
      truncMultiNormal 0 S (fun i ↦ -b i) (fun i ↦ -a i) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, truncMultiNormal_apply, truncMultiNormal_apply]
  have hden : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S (euclideanBox a b) =
      multivariateGaussian 0 S (euclideanBox (fun i ↦ -b i) (fun i ↦ -a i)) := by
    conv_rhs => rw [← multivariateGaussian_map_neg hS,
      Measure.map_apply measurable_neg (measurableSet_euclideanBox _ _), neg_preimage_euclideanBox]
    simp
  have hnum : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
      (euclideanBox a b ∩ (Neg.neg ⁻¹' s)) =
      multivariateGaussian 0 S (euclideanBox (fun i ↦ -b i) (fun i ↦ -a i) ∩ s) := by
    conv_rhs => rw [← multivariateGaussian_map_neg hS, Measure.map_apply measurable_neg
      ((measurableSet_euclideanBox _ _).inter hs), Set.preimage_inter, neg_preimage_euclideanBox]
    simp
  rw [hden, hnum]

private lemma truncMultiNormal_map_add {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (a b : Fin d → ℝ) :
    (truncMultiNormal 0 S (fun i ↦ a i - m i) (fun i ↦ b i - m i)).map (fun x ↦ m + x) =
      truncMultiNormal m S a b := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add m) hs, truncMultiNormal_apply, truncMultiNormal_apply,
    ← multivariateGaussian_map_add m hS]
  rw [Measure.map_apply (measurable_const_add m) (measurableSet_euclideanBox a b),
    Measure.map_apply (measurable_const_add m) ((measurableSet_euclideanBox a b).inter hs),
    Set.preimage_inter, add_preimage_euclideanBox]

private lemma truncMultiNormal_map_neg_mean {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (a b : Fin d → ℝ) :
    (truncMultiNormal μ S a b).map Neg.neg =
      truncMultiNormal (-μ) S (fun i ↦ -b i) (fun i ↦ -a i) := by
  rw [← truncMultiNormal_map_add μ hS a b, Measure.map_map measurable_neg (measurable_const_add μ)]
  have hcomp : (Neg.neg ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ μ + x) =
      (fun x ↦ -μ + x) ∘ Neg.neg := by
    ext x; simp [Function.comp_apply]; abel
  rw [hcomp, ← Measure.map_map (measurable_const_add (-μ)) measurable_neg,
    truncMultiNormal_map_neg hS]
  have ha : (fun i ↦ -(b i - μ i)) = fun i ↦ (-b i) - (-μ) i := by
    ext i; simp; ring
  have hb : (fun i ↦ -(a i - μ i)) = fun i ↦ (-a i) - (-μ) i := by
    ext i; simp; ring
  rw [ha, hb, truncMultiNormal_map_add (-μ) hS (fun i ↦ -b i) (fun i ↦ -a i)]

private lemma integral_coord_eq_zero_of_symm {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hneg : ν.map Neg.neg = ν) (i : Fin d)
    (hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i) ν) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ξ i ∂ν = 0 := by
  have h1 : ∫ ξ : EuclideanSpace ℝ (Fin d), (-ξ) i ∂ν =
      ∫ ξ : EuclideanSpace ℝ (Fin d), ξ i ∂(ν.map Neg.neg) := by
    refine (integral_map (μ := ν) (f := fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i)
      measurable_neg.aemeasurable ?_).symm
    rw [hneg]
    exact hint.aestronglyMeasurable
  rw [hneg] at h1
  have h2 : ∫ ξ : EuclideanSpace ℝ (Fin d), (-ξ) i ∂ν =
      -∫ ξ : EuclideanSpace ℝ (Fin d), ξ i ∂ν :=
    integral_neg (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i)
  linarith

private lemma integral_coord_truncMultiNormal_of_symm_box {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (r : Fin d → ℝ) (hr : ∀ j, 0 < r j) (i : Fin d) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ξ i
      ∂(truncMultiNormal μ S (fun j ↦ μ j - r j) (fun j ↦ μ j + r j)) = μ i := by
  let ν₀ := truncMultiNormal (0 : EuclideanSpace ℝ (Fin d)) S (fun j ↦ -r j) r
  have hprob₀ : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_truncMultiNormal 0 hS fun j ↦ by linarith [hr j]
  have ha : (fun j ↦ (μ j - r j) - μ j) = fun j ↦ -r j := by ext j; ring
  have hb : (fun j ↦ (μ j + r j) - μ j) = r := by ext j; ring
  have hmap : ν₀.map (fun x ↦ μ + x) =
      truncMultiNormal μ S (fun j ↦ μ j - r j) (fun j ↦ μ j + r j) := by
    have h := truncMultiNormal_map_add μ hS (fun j ↦ μ j - r j) (fun j ↦ μ j + r j)
    rwa [ha, hb] at h
  have hneg : ν₀.map Neg.neg = ν₀ := by
    simpa [ν₀] using truncMultiNormal_map_neg hS (fun j ↦ -r j) r
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i) := by fun_prop
  have hint0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i) ν₀ :=
    integrable_truncMultiNormal 0 S _ _ hcont
  have hzero : ∫ ξ : EuclideanSpace ℝ (Fin d), ξ i ∂ν₀ = 0 :=
    integral_coord_eq_zero_of_symm hneg i hint0
  rw [← hmap, integral_map (measurable_const_add μ).aemeasurable hcont.aestronglyMeasurable]
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (μ + x) i) = fun x ↦ μ i + x i := by
    ext x; simp
  rw [heq, integral_add (integrable_const _) hint0, integral_const, probReal_univ, one_smul,
    hzero, add_zero]

/-- Total-variance lower bound on a symmetric two-component mixture `½ ν₀ + ½ ν₁`:
`Var(f; ½ ν₀ + ½ ν₁) ≥ ((∫ f dν₀ - ∫ f dν₁) / 2)^2`. -/
private lemma variance_half_mixture_ge {Ω : Type*} [MeasurableSpace Ω] (ν₀ ν₁ : Measure Ω)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] {f : Ω → ℝ}
    (hf₀ : MemLp f 2 ν₀) (hf₁ : MemLp f 2 ν₁) :
    ((∫ ω, f ω ∂ν₀ - ∫ ω, f ω ∂ν₁) / 2) ^ 2 ≤
      variance f ((1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁) := by
  let μ : Measure Ω := (1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hint₀ : Integrable f ν₀ := memLp_one_iff_integrable.mp (hf₀.mono_exponent one_le_two)
  have hint₁ : Integrable f ν₁ := memLp_one_iff_integrable.mp (hf₁.mono_exponent one_le_two)
  have hsq₀ : Integrable (fun ω ↦ f ω ^ 2) ν₀ :=
    (memLp_two_iff_integrable_sq hf₀.aestronglyMeasurable).mp hf₀
  have hsq₁ : Integrable (fun ω ↦ f ω ^ 2) ν₁ :=
    (memLp_two_iff_integrable_sq hf₁.aestronglyMeasurable).mp hf₁
  have hintμ : Integrable f μ :=
    (hint₀.smul_measure (by norm_num)).add_measure (hint₁.smul_measure (by norm_num))
  have hsqμ : Integrable (fun ω ↦ f ω ^ 2) μ :=
    (hsq₀.smul_measure (by norm_num)).add_measure (hsq₁.smul_measure (by norm_num))
  have hfμ : MemLp f 2 μ := (memLp_two_iff_integrable_sq hintμ.aestronglyMeasurable).mpr hsqμ
  have hm : ∫ ω, f ω ∂μ = ((∫ ω, f ω ∂ν₀) + ∫ ω, f ω ∂ν₁) / 2 := by
    dsimp only [μ]
    rw [integral_add_measure (hint₀.smul_measure (by norm_num))
      (hint₁.smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure, hhalf,
      smul_eq_mul, smul_eq_mul]
    ring
  have hcomp : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], MemLp f 2 ν → Integrable f ν →
      ((∫ ω, f ω ∂ν) - ∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂ν := by
    intro ν _ hfν hintν
    let mν := ∫ ω, f ω ∂ν
    let mμ := ∫ ω, f ω ∂μ
    have hint_diff : Integrable (fun ω ↦ f ω - mν) ν := hintν.sub (integrable_const _)
    have hint_sq : Integrable (fun ω ↦ (f ω - mν) ^ 2) ν :=
      (memLp_two_iff_integrable_sq (hfν.sub (memLp_const mν)).aestronglyMeasurable).mp
        (hfν.sub (memLp_const mν))
    have h1 : ∫ ω, (f ω - mμ) ^ 2 ∂ν =
        ∫ ω, ((f ω - mν) ^ 2 + 2 * (mν - mμ) * (f ω - mν) + (mν - mμ) ^ 2) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [mν, mμ]; ring
    rw [h1,
      integral_add (f := fun ω ↦ (f ω - mν) ^ 2 + 2 * (mν - mμ) * (f ω - mν))
        (g := fun _ ↦ (mν - mμ) ^ 2)
        (hint_sq.add (hint_diff.const_mul _)) (integrable_const _),
      integral_add (f := fun ω ↦ (f ω - mν) ^ 2)
        (g := fun ω ↦ 2 * (mν - mμ) * (f ω - mν))
        hint_sq (hint_diff.const_mul _),
      integral_const_mul (2 * (mν - mμ)) (fun ω ↦ f ω - mν),
      integral_sub hintν (integrable_const mν)]
    simp only [integral_const, probReal_univ, one_smul]
    have hzero : mν - mν = 0 := sub_self _
    have hnonneg : 0 ≤ ∫ ω, (f ω - mν) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [mν, mμ] at hzero ⊢
    linarith
  rw [variance_eq_integral hfμ.aemeasurable]
  have hsq_int₀ : Integrable (fun ω ↦ (f ω - ∫ ω', f ω' ∂μ) ^ 2) ν₀ :=
    (memLp_two_iff_integrable_sq (hf₀.sub (memLp_const _)).aestronglyMeasurable).mp
      (hf₀.sub (memLp_const _))
  have hsq_int₁ : Integrable (fun ω ↦ (f ω - ∫ ω', f ω' ∂μ) ^ 2) ν₁ :=
    (memLp_two_iff_integrable_sq (hf₁.sub (memLp_const _)).aestronglyMeasurable).mp
      (hf₁.sub (memLp_const _))
  have havg : ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ =
      (1 / 2 : ℝ) * (∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂ν₀) +
        (1 / 2 : ℝ) * (∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂ν₁) := by
    dsimp only [μ]
    rw [integral_add_measure (hsq_int₀.smul_measure (by norm_num))
      (hsq_int₁.smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure, hhalf,
      smul_eq_mul, smul_eq_mul]
  have hc₀ := hcomp ν₀ hf₀ hint₀
  have hc₁ := hcomp ν₁ hf₁ hint₁
  rw [havg]
  have hid₂ : ((∫ ω, f ω ∂ν₀ - ∫ ω, f ω ∂ν₁) / 2) ^ 2 =
      (1 / 2 : ℝ) * ((∫ ω, f ω ∂ν₀) - ∫ ω, f ω ∂μ) ^ 2 +
        (1 / 2 : ℝ) * ((∫ ω, f ω ∂ν₁) - ∫ ω, f ω ∂μ) ^ 2 := by
    rw [hm]; ring
  linarith

end TruncNormalMoments

/-! ### Benchmark 1: Synthetic Function (§5.1) -/

section SyntheticFunction

/-- Objective polynomial `3(x₀ + ξ₀) - (x₁ + ξ₁)` in `eq:syn_func`. -/
noncomputable def synObjPoly : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  MvPolynomial.C 3 * (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0)) -
    (MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 1))

/-- Constraint polynomials `y₀ = (x₀ + ξ₀)^2 + (x₁ + ξ₁)` and
`y₁ = (x₀ + ξ₀)^2 - (x₁ + ξ₁)` in `eq:syn_func`. -/
noncomputable def synConstrPoly (i : Fin 2) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  match i with
  | 0 => (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0)) ^ 2 +
      (MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 1))
  | 1 => (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0)) ^ 2 -
      (MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 1))

/-- Pointwise evaluation formula for `synObjPoly`. -/
@[simp]
theorem surrogateEval_synObjPoly (x ξ : EuclideanSpace ℝ (Fin 2)) :
    surrogateEval synObjPoly x ξ = 3 * (x 0 + ξ 0) - (x 1 + ξ 1) := by
  simp [synObjPoly]

/-- Pointwise evaluation formula for `synConstrPoly`. -/
@[simp]
theorem surrogateEval_synConstrPoly (i : Fin 2) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    surrogateEval (synConstrPoly i) x ξ =
      if i = 0 then (x 0 + ξ 0) ^ 2 + (x 1 + ξ 1) else (x 0 + ξ 0) ^ 2 - (x 1 + ξ 1) := by
  fin_cases i <;> simp [synConstrPoly]

private lemma totalDegree_neg_le {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [← neg_one_mul, ← MvPolynomial.C_1, ← map_neg]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

/-- Total degree of `synObjPoly` is at most `1`. -/
theorem totalDegree_synObjPoly_le : synObjPoly.totalDegree ≤ 1 := by
  rw [synObjPoly, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  · exact (totalDegree_neg_le _).trans ((MvPolynomial.totalDegree_add _ _).trans (by simp))

/-- Each constraint polynomial `synConstrPoly i` has total degree at most `2`. -/
theorem totalDegree_synConstrPoly_le (i : Fin 2) : (synConstrPoly i).totalDegree ≤ 2 := by
  have h1 : (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0) :
      MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (by simp)
  have h2 : (MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 1) :
      MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (by simp)
  fin_cases i
  · dsimp only [synConstrPoly]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (h2.trans (by omega)))
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  · dsimp only [synConstrPoly]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
    · exact (totalDegree_neg_le _).trans (by omega)

private lemma synBox_snd_mem_Icc {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)) :
    -(2 / 5 : ℝ) ≤ ξ 1 ∧ ξ 1 ≤ 2 / 5 := by
  rw [Set.mem_iUnion] at hξ
  rcases hξ with ⟨k, hk⟩
  have h1 := hk 1
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, synLowers_zero, synLower₁_one, synUppers_zero,
      synUpper₁_one, Set.mem_Icc] at h1
    exact ⟨h1.1, by linarith⟩
  · simp only [Fin.mk_one, Fin.isValue, synLowers_one, synLower₂_one, synUppers_one,
      synUpper₂_one, Set.mem_Icc] at h1
    exact ⟨by linarith, h1.2⟩

private lemma synBox_fst_mem_Icc' {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)) :
    -(2 / 5 : ℝ) ≤ ξ 0 ∧ ξ 0 ≤ 2 / 5 := by
  rw [Set.mem_iUnion] at hξ
  rcases hξ with ⟨k, hk⟩
  have h0 := hk 0
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, synLowers_zero, synLower₁_zero, synUppers_zero,
      synUpper₁_zero, Set.mem_Icc] at h0
    exact ⟨by linarith, h0.2⟩
  · simp only [Fin.mk_one, Fin.isValue, synLowers_one, synLower₂_zero, synUppers_one,
      synUpper₂_zero, Set.mem_Icc] at h0
    exact ⟨h0.1, by linarith⟩

/-- Exact compact box minimum of `yieldMetric (synConstrPoly i) 1` over
`synDesignBox × (⋃ k, euclideanBox (synLowers k) (synUppers k))` is `-(12 / 5)` for both
`i = 0, 1`, giving the exact PoBO scaling factor `5 / 12`. -/
theorem yieldMetricMin_synConstrPoly_eq (i : Fin 2) :
    yieldMetricMin (synConstrPoly i) 1 synDesignBox
      (⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)) = -(12 / 5 : ℝ) := by
  have hX_comp := isCompact_synDesignBox_and_nonempty.1
  have hX_ne := isCompact_synDesignBox_and_nonempty.2
  have hΞ_comp : IsCompact (⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)) :=
    isCompact_iUnion_euclideanBox synLowers synUppers
  have hΞ_ne : (⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 0], Set.mem_iUnion.mpr ⟨0, fun j ↦ ?_⟩⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, synLowers_zero, synLower₁_zero, synUppers_zero,
        synUpper₁_zero, Set.mem_Icc]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, synLowers_zero, synLower₁_one, synUppers_zero,
        synUpper₁_one, Set.mem_Icc]
      norm_num
  apply le_antisymm
  · fin_cases i
    · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
      let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(2 / 5)]
      have hx₀ : x₀ ∈ synDesignBox := by
        intro j; fin_cases j <;> simp [x₀]
      have hξ₀ : ξ₀ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k) := by
        refine Set.mem_iUnion.mpr ⟨0, fun j ↦ ?_⟩
        fin_cases j <;> simp [ξ₀, synLower₁_zero, synUpper₁_zero, synLower₁_one, synUpper₁_one] <;>
          norm_num
      have hmin := yieldMetricMin_le (synConstrPoly 0) 1 hX_comp hΞ_comp hx₀ hξ₀
      have hval : yieldMetric (synConstrPoly 0) 1 x₀ ξ₀ = -(12 / 5 : ℝ) := by
        simp only [yieldMetric_def, surrogateEval_synConstrPoly, ↓reduceIte, x₀, ξ₀,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      exact hmin.trans_eq hval
    · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2 / 5]
      have hx₀ : x₀ ∈ synDesignBox := by
        intro j; fin_cases j <;> simp [x₀]
      have hξ₀ : ξ₀ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k) := by
        refine Set.mem_iUnion.mpr ⟨1, fun j ↦ ?_⟩
        fin_cases j <;> simp [ξ₀, synLower₂_zero, synUpper₂_zero, synLower₂_one, synUpper₂_one] <;>
          norm_num
      have hmin := yieldMetricMin_le (synConstrPoly 1) 1 hX_comp hΞ_comp hx₀ hξ₀
      have hval : yieldMetric (synConstrPoly 1) 1 x₀ ξ₀ = -(12 / 5 : ℝ) := by
        simp only [yieldMetric_def, surrogateEval_synConstrPoly, Fin.one_eq_zero_iff,
          Nat.succ_ne_self, ↓reduceIte, x₀, ξ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        norm_num
      exact hmin.trans_eq hval
  · rw [le_yieldMetricMin_iff _ _ hX_comp hΞ_comp hX_ne hΞ_ne]
    intro x hx ξ hξ
    have hx1 := (mem_synDesignBox_iff.mp hx) 1
    have hξ1 := synBox_snd_mem_Icc hξ
    rw [yieldMetric_def, surrogateEval_synConstrPoly]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      nlinarith [sq_nonneg (x 0 + ξ 0)]
    · simp only [Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
      nlinarith [sq_nonneg (x 0 + ξ 0)]

/-- Unnormalized degree-10 half-line integral polynomial `P(t)` satisfying
`P'(t) = t * ((t - 1/10)(t - 3/10)(t - 1/2)(t - 3/4))^2` and `P(0) = 0`. -/
noncomputable def synKinshipAux : ℝ[X] :=
  C (81 / 1280000) * X ^ 2 - C (9 / 6400) * X ^ 3 + C (8883 / 640000) * X ^ 4 -
    C (753 / 10000) * X ^ 5 + C (58411 / 240000) * X ^ 6 - C (6723 / 14000) * X ^ 7 +
    C (1813 / 3200) * X ^ 8 - C (11 / 30) * X ^ 9 + C (1 / 10) * X ^ 10

/-- Degree-10 nonconvex polynomial kinship function `P(z + 1) / P(1)` used to bound the synthetic
benchmark at `ε = 1 / 100`. -/
noncomputable def synPolyKinship10 : ℝ[X] :=
  C (1792000 / 533 : ℝ) * synKinshipAux.comp (X + 1)

private lemma synKinshipAux_natDegree : synKinshipAux.natDegree ≤ 10 := by
  dsimp [synKinshipAux]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
          ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))
          ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))))
          ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))))
        ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))))
      ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))))
      ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))))
    ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))))
    ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num))))
    ((natDegree_C_mul_X_pow_le _ _).trans (by norm_num)))

private lemma synKinshipAux_deriv :
    synKinshipAux.derivative =
      X * ((X - C (1 / 10)) * (X - C (3 / 10)) * (X - C (1 / 2)) * (X - C (3 / 4))) ^ 2 := by
  dsimp [synKinshipAux]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, Nat.cast_ofNat]
  apply Polynomial.funext; intro t; simp; ring

private lemma synKinshipAux_eval (t : ℝ) :
    synKinshipAux.eval t =
      (81 / 1280000 : ℝ) * t ^ 2 - (9 / 6400) * t ^ 3 + (8883 / 640000) * t ^ 4 -
        (753 / 10000) * t ^ 5 + (58411 / 240000) * t ^ 6 - (6723 / 14000) * t ^ 7 +
        (1813 / 3200) * t ^ 8 - (11 / 30) * t ^ 9 + (1 / 10) * t ^ 10 := by
  simp [synKinshipAux]

private lemma synKinshipAux_eval_zero : synKinshipAux.eval 0 = 0 := by
  rw [synKinshipAux_eval]; norm_num

private lemma synKinshipAux_eval_one : synKinshipAux.eval 1 = (533 / 1792000 : ℝ) := by
  rw [synKinshipAux_eval]; norm_num

private lemma synPolyKinship10_eval (z : ℝ) :
    synPolyKinship10.eval z = (1792000 / 533 : ℝ) * synKinshipAux.eval (z + 1) := by
  rw [synPolyKinship10, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- `synPolyKinship10` is a valid degree-10 polynomial kinship function. -/
theorem isPolyKinship_synPolyKinship10 : IsPolyKinship 10 synPolyKinship10 := by
  rw [isPolyKinship_iff]
  have hdeg : synPolyKinship10.natDegree ≤ 10 := by
    rw [synPolyKinship10]
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    have hX1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by simp
    nlinarith [synKinshipAux_natDegree]
  have h0 : synPolyKinship10.eval 0 = 1 := by
    rw [synPolyKinship10_eval, zero_add, synKinshipAux_eval_one]
    norm_num
  have hneg1 : synPolyKinship10.eval (-1) = 0 := by
    rw [synPolyKinship10_eval, neg_add_cancel, synKinshipAux_eval_zero, mul_zero]
  have hderiv : ∀ z ≥ (-1 : ℝ), 0 ≤ synPolyKinship10.derivative.eval z := by
    intro z hz
    have hd : synPolyKinship10.derivative =
        C (1792000 / 533 : ℝ) * (synKinshipAux.derivative.comp (X + 1)) := by
      rw [synPolyKinship10, Polynomial.derivative_C_mul, Polynomial.derivative_comp]
      simp [Polynomial.derivative_X, Polynomial.derivative_one]
    rw [hd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, synKinshipAux_deriv]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))
  exact ⟨hdeg, h0, hneg1, hderiv⟩

/-- `synPolyKinship10` is nonconvex on `[-1, ∞)`, strictly violating midpoint convexity at
`-1` and `-4/5`. -/
theorem not_convexOn_synPolyKinship10 :
    ¬ ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ synPolyKinship10.eval z) := by
  intro hconv
  have hmid := hconv.2 (by norm_num : (-1 : ℝ) ∈ Set.Ici (-1))
    (by norm_num : (-(4 / 5) : ℝ) ∈ Set.Ici (-1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hpt : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (-(4 / 5) : ℝ) = -(9 / 10) := by norm_num
  dsimp only at hmid
  rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
  simp only [synPolyKinship10_eval, synKinshipAux_eval] at hmid
  norm_num at hmid

/-- `synPolyKinship10` achieves `polyKinshipObj synPolyKinship10 = 56623 / 1319175 < 1 / 11`,
strictly tighter than the convex baseline `(X + 1)^10`. -/
theorem polyKinshipObj_synPolyKinship10_lt_pow_ten :
    polyKinshipObj synPolyKinship10 = 56623 / 1319175 ∧
      polyKinshipObj synPolyKinship10 < polyKinshipObj ((X + 1 : ℝ[X]) ^ 10) := by
  have hobj : polyKinshipObj synPolyKinship10 = 56623 / 1319175 := by
    rw [polyKinshipObj_def]
    have hsub : (fun z : ℝ ↦ synPolyKinship10.eval z) =
        fun z ↦ (1792000 / 533 : ℝ) * synKinshipAux.eval (z + 1) :=
      funext synPolyKinship10_eval
    rw [hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ synKinshipAux.eval t) 1]
    simp only [neg_add_cancel, zero_add]
    have heval : (fun t : ℝ ↦ synKinshipAux.eval t) =
        fun t ↦ (81 / 1280000 : ℝ) * t ^ 2 - (9 / 6400) * t ^ 3 + (8883 / 640000) * t ^ 4 -
          (753 / 10000) * t ^ 5 + (58411 / 240000) * t ^ 6 - (6723 / 14000) * t ^ 7 +
          (1813 / 3200) * t ^ 8 - (11 / 30) * t ^ 9 + (1 / 10) * t ^ 10 :=
      funext synKinshipAux_eval
    rw [heval]
    have hint : ∀ (c : ℝ) (k : ℕ), IntervalIntegrable (fun t : ℝ ↦ c * t ^ k) volume 0 1 :=
      fun c k ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    have hi2 := hint (81 / 1280000) 2; have hi3 := hint (9 / 6400) 3
    have hi4 := hint (8883 / 640000) 4; have hi5 := hint (753 / 10000) 5
    have hi6 := hint (58411 / 240000) 6; have hi7 := hint (6723 / 14000) 7
    have hi8 := hint (1813 / 3200) 8; have hi9 := hint (11 / 30) 9
    have hi10 := hint (1 / 10) 10
    rw [intervalIntegral.integral_add ((((((((hi2.sub hi3).add hi4).sub hi5).add hi6).sub
        hi7).add hi8).sub hi9)) hi10,
      intervalIntegral.integral_sub (((((((hi2.sub hi3).add hi4).sub hi5).add hi6).sub
        hi7).add hi8)) hi9,
      intervalIntegral.integral_add ((((((hi2.sub hi3).add hi4).sub hi5).add hi6).sub
        hi7)) hi8,
      intervalIntegral.integral_sub (((((hi2.sub hi3).add hi4).sub hi5).add hi6)) hi7,
      intervalIntegral.integral_add ((((hi2.sub hi3).add hi4).sub hi5)) hi6,
      intervalIntegral.integral_sub (((hi2.sub hi3).add hi4)) hi5,
      intervalIntegral.integral_add (hi2.sub hi3) hi4,
      intervalIntegral.integral_sub hi2 hi3]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  refine ⟨hobj, ?_⟩
  rw [hobj, polyKinshipObj_X_add_one_pow]
  norm_num

private lemma synPolyKinship10_eval_le_of_le_neg_one_sixth {z : ℝ} (hz1 : -1 ≤ z)
    (hz2 : z ≤ -(1 / 6 : ℝ)) :
    synPolyKinship10.eval z ≤ (120265 / 12282192 : ℝ) := by
  have hmono := isPolyKinship_synPolyKinship10.isKinshipFunction.monotoneOn hz1
    (by norm_num : -(1 / 6 : ℝ) ∈ Set.Ici (-1)) hz2
  have hval : synPolyKinship10.eval (-(1 / 6)) = (120265 / 12282192 : ℝ) := by
    rw [synPolyKinship10_eval, synKinshipAux_eval]
    norm_num
  linarith

private lemma synUncertaintyMeasure_map_neg :
    synUncertaintyMeasure.map Neg.neg = synUncertaintyMeasure := by
  rw [synUncertaintyMeasure_def, truncNormalMixture_eq_sum, Fin.sum_univ_two]
  have ha1 : (fun i ↦ -synUppers 0 i) = synLowers 1 := by
    ext i; fin_cases i <;> simp
  have hb1 : (fun i ↦ -synLowers 0 i) = synUppers 1 := by
    ext i; fin_cases i <;> simp
  have ha0 : (fun i ↦ -synUppers 1 i) = synLowers 0 := by
    ext i; fin_cases i <;> simp
  have hb0 : (fun i ↦ -synLowers 1 i) = synUppers 0 := by
    ext i; fin_cases i <;> simp
  have hneg0 : AEMeasurable (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (truncMultiNormal (synMeans 0) (synCovs 0) (synLowers 0) (synUppers 0)) :=
    measurable_neg.aemeasurable
  have hneg1 : AEMeasurable (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (truncMultiNormal (synMeans 1) (synCovs 1) (synLowers 1) (synUppers 1)) :=
    measurable_neg.aemeasurable
  rw [Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul]
  · simp only [halfTwoSimplex_weights, synMeans_zero, synMeans_one, synCovs_apply]
    rw [truncMultiNormal_map_neg_mean synMean₁ posDef_synCov,
      truncMultiNormal_map_neg_mean synMean₂ posDef_synCov,
      ha1, hb1, ha0, hb0,
      show -synMean₂ = synMean₁ from by ext i; simp,
      show -synMean₁ = synMean₂ from by ext i; simp, add_comm]
  · exact hneg1
  · exact hneg0

/-- **Synthetic Benchmark PoBO Feasibility at `ε = 1 / 100` (§5.1, Table 1)**: with the exact
scaling `υmin = -(12 / 5)` and order-10 nonconvex kinship `synPolyKinship10`, there exist a positive
exact degree-20 Tchakaloff cubature rule on `synUncertaintyMeasure` and a design `x = (1 / 25, 0)`
satisfying `IsPoBOCubatureFeasible`, `IsPoBORiskFeasible`, and `IsChanceConstrainedFeasible` with
strictly positive expected objective `3 / 25`. -/
theorem exists_pobo_feasible_synBenchmark_eps_one_hundredth :
    ∃ (M : ℕ) (nodes : Fin M → EuclideanSpace ℝ (Fin 2)) (weights : Fin M → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      1 ≤ M ∧ M ≤ (20 + 2).choose 2 ∧
      (∀ l : Fin M, nodes l ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)) ∧
      (∀ l : Fin M, 0 < weights l) ∧ ∑ l : Fin M, weights l = 1 ∧
      IsPolyExactCubature synUncertaintyMeasure 20 nodes weights ∧
      IsPoBOCubatureFeasible synDesignBox synConstrPoly (fun _ ↦ 1)
        (fun i ↦ yieldMetricMin (synConstrPoly i) 1 synDesignBox
          (⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)))
        synPolyKinship10 nodes weights (fun _ ↦ 1 / 100) x ∧
      IsPoBORiskFeasible synUncertaintyMeasure synDesignBox synConstrPoly (fun _ ↦ 1)
        (fun i ↦ yieldMetricMin (synConstrPoly i) 1 synDesignBox
          (⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)))
        synPolyKinship10 (fun _ ↦ 1 / 100) x ∧
      IsChanceConstrainedFeasible synUncertaintyMeasure synDesignBox
        (fun i x' ξ ↦ surrogateEval (synConstrPoly i) x' ξ) (fun _ ↦ 1) (fun _ ↦ 1 / 100) x ∧
      chanceConstrainedObj synUncertaintyMeasure (surrogateEval synObjPoly) x = 3 / 25 := by
  have : IsProbabilityMeasure synUncertaintyMeasure := isProbabilityMeasure_synUncertaintyMeasure
  have : IsProbabilityMeasure
      (truncNormalMixture halfTwoSimplex synMeans synCovs synLowers synUppers) :=
    isProbabilityMeasure_synUncertaintyMeasure
  obtain ⟨M, nodes, weights, hM1, hM2, hnodes, hw_pos, hw_sum, hquad⟩ :=
    exists_pos_isPolyExactCubature_truncNormalMixture halfTwoSimplex synMeans synCovs
      synLowers synUppers (fun k _ ↦ ⟨posDef_synCov, synLower_lt_synUpper k⟩) 20
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 25, 0]
  have hx_mem : x ∈ synDesignBox := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, x]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, x]; norm_num
  let υmin : Fin 2 → ℝ := fun i ↦ yieldMetricMin (synConstrPoly i) 1 synDesignBox
    (⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k))
  have hυmin_eq : ∀ i : Fin 2, υmin i = -(12 / 5 : ℝ) := yieldMetricMin_synConstrPoly_eq
  have hκ := isPolyKinship_synPolyKinship10
  have hbound : ∀ i : Fin 2, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k),
      -1 ≤ scaledYieldEval (υmin i) (synConstrPoly i) 1 x ξ ∧
        scaledYieldEval (υmin i) (synConstrPoly i) 1 x ξ ≤ -(1 / 6 : ℝ) := by
    intro i ξ hξ
    have hξ0 := synBox_fst_mem_Icc' hξ
    have hξ1 := synBox_snd_mem_Icc hξ
    have hx0 : x 0 = 1 / 25 := rfl
    have hx1 : x 1 = 0 := rfl
    have hy_ub : surrogateEval (synConstrPoly i) x ξ ≤ 3 / 5 := by
      rw [surrogateEval_synConstrPoly, hx0, hx1]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        nlinarith [abs_le.mpr hξ0, abs_le.mpr hξ1]
      · simp only [Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
        nlinarith [abs_le.mpr hξ0, abs_le.mpr hξ1]
    have hmin_neg : υmin i < 0 := by rw [hυmin_eq i]; norm_num
    refine ⟨neg_one_le_scaledYieldEval_on_box (synConstrPoly i) 1
      isCompact_synDesignBox_and_nonempty.1 (isCompact_iUnion_euclideanBox synLowers synUppers)
      hmin_neg hx_mem hξ, ?_⟩
    rw [scaledYieldEval_def, hυmin_eq i]
    linarith
  have hrisk : IsPoBORiskFeasible synUncertaintyMeasure synDesignBox synConstrPoly (fun _ ↦ 1) υmin
      synPolyKinship10 (fun _ ↦ 1 / 100) x := by
    refine ⟨hx_mem, fun i ↦ ?_⟩
    rw [riskIntegral_def]
    have hae : ∀ᵐ ξ ∂synUncertaintyMeasure,
        synPolyKinship10.eval (scaledYieldEval (υmin i) (synConstrPoly i) 1 x ξ) ≤
          (120265 / 12282192 : ℝ) := by
      filter_upwards [ae_mem_iUnion_euclideanBox_truncNormalMixture halfTwoSimplex synMeans
        synCovs synLowers synUppers] with ξ hξ
      exact synPolyKinship10_eval_le_of_le_neg_one_sixth (hbound i ξ hξ).1 (hbound i ξ hξ).2
    have hint_k : Integrable (fun ξ ↦
        synPolyKinship10.eval (scaledYieldEval (υmin i) (synConstrPoly i) 1 x ξ))
        synUncertaintyMeasure := by
      have hpoly := (totalDegree_riskIntegrandPoly_le_of_isPolyKinship hκ (υmin i)
        (totalDegree_synConstrPoly_le i) 1 x).trans (by norm_num : 10 * 2 ≤ 20)
      simpa only [eval_riskIntegrandPoly, ← synUncertaintyMeasure_def] using hquad.integrable hpoly
    calc ∫ ξ, synPolyKinship10.eval (scaledYieldEval (υmin i) (synConstrPoly i) 1 x ξ)
          ∂synUncertaintyMeasure
        ≤ ∫ _ : EuclideanSpace ℝ (Fin 2), (120265 / 12282192 : ℝ) ∂synUncertaintyMeasure :=
          integral_mono_ae hint_k (integrable_const _) hae
      _ = (120265 / 12282192 : ℝ) := by simp
      _ ≤ 1 / 100 := by norm_num
  have hcub : IsPoBOCubatureFeasible synDesignBox synConstrPoly (fun _ ↦ 1) υmin
      synPolyKinship10 nodes weights (fun _ ↦ 1 / 100) x :=
    (isPoBOCubatureFeasible_iff_isPoBORiskFeasible totalDegree_synConstrPoly_le hκ hquad
      (by norm_num : 10 * 2 ≤ 20) _ x).mpr hrisk
  have hcc : IsChanceConstrainedFeasible synUncertaintyMeasure synDesignBox
      (fun i x' ξ ↦ surrogateEval (synConstrPoly i) x' ξ) (fun _ ↦ 1) (fun _ ↦ 1 / 100) x :=
    isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_yieldMetricMin
      isCompact_synDesignBox_and_nonempty.1 (isCompact_iUnion_euclideanBox synLowers synUppers)
      (ae_mem_iUnion_euclideanBox_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers
        synUppers)
      totalDegree_synConstrPoly_le
      (fun i ↦ by have h := hυmin_eq i; dsimp only [υmin] at h; rw [h]; norm_num) hκ
      (by simpa only [show 2 * ((10 * 2 + 1) / 2) = 20 by norm_num] using hquad) hcub
  have hint0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) synUncertaintyMeasure :=
    (integrable_surrogateEval_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers
      synUppers (MvPolynomial.X (Sum.inr 0)) x).congr
      (Filter.Eventually.of_forall fun ξ ↦ surrogateEval_X_inr (0 : Fin 2) x ξ)
  have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) synUncertaintyMeasure :=
    (integrable_surrogateEval_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers
      synUppers (MvPolynomial.X (Sum.inr 1)) x).congr
      (Filter.Eventually.of_forall fun ξ ↦ surrogateEval_X_inr (1 : Fin 2) x ξ)
  have hcoord0 : ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ∂synUncertaintyMeasure = 0 :=
    integral_coord_eq_zero_of_symm synUncertaintyMeasure_map_neg 0 hint0
  have hcoord1 : ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 1 ∂synUncertaintyMeasure = 0 :=
    integral_coord_eq_zero_of_symm synUncertaintyMeasure_map_neg 1 hint1
  have hobj_eq : chanceConstrainedObj synUncertaintyMeasure (surrogateEval synObjPoly) x =
      3 / 25 := by
    rw [chanceConstrainedObj_def]
    have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ surrogateEval synObjPoly x ξ) =
        fun ξ ↦ (3 / 25 : ℝ) + (3 * ξ 0 - ξ 1) := by
      ext ξ
      simp only [surrogateEval_synObjPoly, show x 0 = 1 / 25 from rfl, show x 1 = 0 from rfl]
      ring
    rw [heq,
      integral_add (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (3 / 25 : ℝ))
        (g := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 3 * ξ 0 - ξ 1)
        (integrable_const _) ((hint0.const_mul 3).sub hint1),
      integral_sub (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 3 * ξ 0)
        (g := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) (hint0.const_mul 3) hint1,
      integral_const_mul, hcoord0, hcoord1, integral_const, probReal_univ, one_smul,
      mul_zero, sub_zero, add_zero]
  exact ⟨M, nodes, weights, x, hM1, hM2, hnodes, hw_pos, hw_sum, hquad, hcub, hrisk, hcc, hobj_eq⟩

/-- **Moment-Bounding Infeasibility at `ε = 1 / 100` (§5.1, Table 1 `N/A`)**: across the entire
space `EuclideanSpace ℝ (Fin 2)` (and in particular on `synDesignBox`), no design satisfies the
Chebyshev–Cantelli moment constraints `IsMomentBoundingFeasible` for `synConstrPoly` at
`ε = 1 / 100`. -/
theorem not_isMomentBoundingFeasible_synBenchmark_eps_one_hundredth
    (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsMomentBoundingFeasible synUncertaintyMeasure synDesignBox
      (fun i x' ξ ↦ surrogateEval (synConstrPoly i) x' ξ) (fun _ ↦ 1) (fun _ ↦ 1 / 100) x := by
  have : IsProbabilityMeasure synUncertaintyMeasure := isProbabilityMeasure_synUncertaintyMeasure
  intro hmb
  have h0 := hmb.2 0
  have h1 := hmb.2 1
  simp only [cantelliReliabilityIndex_def] at h0 h1
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    truncMultiNormal synMean₁ synCov synLower₁ synUpper₁
  let ν₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    truncMultiNormal synMean₂ synCov synLower₂ synUpper₂
  have hprob₀ : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_truncMultiNormal synMean₁ posDef_synCov (synLower_lt_synUpper 0)
  have hprob₁ : IsProbabilityMeasure ν₁ :=
    isProbabilityMeasure_truncMultiNormal synMean₂ posDef_synCov (synLower_lt_synUpper 1)
  have hmix : synUncertaintyMeasure = (1 / 2 : ℝ≥0∞) • ν₀ + (1 / 2 : ℝ≥0∞) • ν₁ := by
    rw [synUncertaintyMeasure_def, truncNormalMixture_eq_sum, Fin.sum_univ_two]
    simp only [halfTwoSimplex_weights, synMeans_zero, synMeans_one, synCovs_apply,
      synLowers_zero, synLowers_one, synUppers_zero, synUppers_one]
    norm_num
    rfl
  have ha₁_symm : synLower₁ = fun j ↦ synMean₁ j - (3 / 10 : ℝ) := by
    ext j; fin_cases j <;> simp <;> norm_num
  have hb₁_symm : synUpper₁ = fun j ↦ synMean₁ j + (3 / 10 : ℝ) := by
    ext j; fin_cases j <;> simp <;> norm_num
  have hν₀_c0 : ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ∂ν₀ = 1 / 10 := by
    have h := integral_coord_truncMultiNormal_of_symm_box synMean₁ posDef_synCov
      (fun _ ↦ 3 / 10) (fun _ ↦ by norm_num) 0
    rw [← ha₁_symm, ← hb₁_symm] at h
    simpa [ν₀] using h
  have hν₀_c1 : ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 1 ∂ν₀ = -(1 / 10) := by
    have h := integral_coord_truncMultiNormal_of_symm_box synMean₁ posDef_synCov
      (fun _ ↦ 3 / 10) (fun _ ↦ by norm_num) 1
    rw [← ha₁_symm, ← hb₁_symm] at h
    simpa [ν₀] using h
  have hν₁_map : ν₀.map Neg.neg = ν₁ := by
    have ha : (fun i ↦ -synUpper₁ i) = synLower₂ := by
      ext i; fin_cases i <;> simp
    have hb : (fun i ↦ -synLower₁ i) = synUpper₂ := by
      ext i; fin_cases i <;> simp
    dsimp only [ν₀, ν₁]
    rw [truncMultiNormal_map_neg_mean synMean₁ posDef_synCov, ha, hb,
      show -synMean₁ = synMean₂ from by ext i; fin_cases i <;> simp]
  have hcont0 : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) := by fun_prop
  have hcont1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) := by fun_prop
  have hcont_sq : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2) := by fun_prop
  have hint_diff : ∀ (i : Fin 2),
      ∫ ξ : EuclideanSpace ℝ (Fin 2), surrogateEval (synConstrPoly i) x ξ ∂ν₀ -
        ∫ ξ : EuclideanSpace ℝ (Fin 2), surrogateEval (synConstrPoly i) x ξ ∂ν₁ =
        if i = 0 then (4 / 10 : ℝ) * x 0 - 2 / 10 else (4 / 10 : ℝ) * x 0 + 2 / 10 := by
    rw [Fin.forall_fin_two]
    have hc0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) ν₀ :=
      integrable_truncMultiNormal _ _ _ _ hcont0
    have hc1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) ν₀ :=
      integrable_truncMultiNormal _ _ _ _ hcont1
    constructor
    · have hint_g : Integrable (fun ξ ↦ surrogateEval (synConstrPoly 0) x ξ) ν₀ :=
        integrable_truncMultiNormal _ _ _ _ (continuous_surrogateEval_right _ x)
      have hint_g_neg : Integrable (fun ξ ↦ surrogateEval (synConstrPoly 0) x (-ξ)) ν₀ :=
        integrable_truncMultiNormal _ _ _ _
          ((continuous_surrogateEval_right _ x).comp continuous_neg)
      have hmap : ∫ ξ : EuclideanSpace ℝ (Fin 2), surrogateEval (synConstrPoly 0) x ξ ∂ν₁ =
          ∫ ξ : EuclideanSpace ℝ (Fin 2), surrogateEval (synConstrPoly 0) x (-ξ) ∂ν₀ := by
        rw [← hν₁_map, integral_map measurable_neg.aemeasurable
          ((continuous_surrogateEval_right _ x).aestronglyMeasurable)]
      rw [hmap, ← integral_sub hint_g hint_g_neg]
      have hsub : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          surrogateEval (synConstrPoly 0) x ξ - surrogateEval (synConstrPoly 0) x (-ξ)) =
          fun ξ ↦ (4 * x 0) * ξ 0 + 2 * ξ 1 := by
        ext ξ; simp only [surrogateEval_synConstrPoly, ↓reduceIte, PiLp.neg_apply]; ring
      rw [hsub, integral_add (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (4 * x 0) * ξ 0)
        (g := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 2 * ξ 1)
        (hc0.const_mul _) (hc1.const_mul _), integral_const_mul,
        integral_const_mul, hν₀_c0, hν₀_c1]
      simp only [↓reduceIte]
      ring
    · have hint_g : Integrable (fun ξ ↦ surrogateEval (synConstrPoly 1) x ξ) ν₀ :=
        integrable_truncMultiNormal _ _ _ _ (continuous_surrogateEval_right _ x)
      have hint_g_neg : Integrable (fun ξ ↦ surrogateEval (synConstrPoly 1) x (-ξ)) ν₀ :=
        integrable_truncMultiNormal _ _ _ _
          ((continuous_surrogateEval_right _ x).comp continuous_neg)
      have hmap : ∫ ξ : EuclideanSpace ℝ (Fin 2), surrogateEval (synConstrPoly 1) x ξ ∂ν₁ =
          ∫ ξ : EuclideanSpace ℝ (Fin 2), surrogateEval (synConstrPoly 1) x (-ξ) ∂ν₀ := by
        rw [← hν₁_map, integral_map measurable_neg.aemeasurable
          ((continuous_surrogateEval_right _ x).aestronglyMeasurable)]
      rw [hmap, ← integral_sub hint_g hint_g_neg]
      have hsub : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          surrogateEval (synConstrPoly 1) x ξ - surrogateEval (synConstrPoly 1) x (-ξ)) =
          fun ξ ↦ (4 * x 0) * ξ 0 - 2 * ξ 1 := by
        ext ξ
        simp only [surrogateEval_synConstrPoly, Fin.one_eq_zero_iff,
          Nat.succ_ne_self, ↓reduceIte, PiLp.neg_apply]
        ring
      rw [hsub, integral_sub (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (4 * x 0) * ξ 0)
        (g := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 2 * ξ 1)
        (hc0.const_mul _) (hc1.const_mul _), integral_const_mul,
        integral_const_mul, hν₀_c0, hν₀_c1]
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
      ring
  have hvar0 : ((2 / 10 : ℝ) * x 0 - 1 / 10) ^ 2 ≤
      variance (fun ξ ↦ surrogateEval (synConstrPoly 0) x ξ) synUncertaintyMeasure := by
    have hv := variance_half_mixture_ge ν₀ ν₁
      (f := fun ξ ↦ surrogateEval (synConstrPoly 0) x ξ)
      (memLp_truncMultiNormal _ _ _ _ (continuous_surrogateEval_right _ x) 2)
      (memLp_truncMultiNormal _ _ _ _ (continuous_surrogateEval_right _ x) 2)
    rw [← hmix, hint_diff 0] at hv
    simp only [Fin.isValue, ↓reduceIte] at hv
    convert hv using 2; ring
  have hvar1 : ((2 / 10 : ℝ) * x 0 + 1 / 10) ^ 2 ≤
      variance (fun ξ ↦ surrogateEval (synConstrPoly 1) x ξ) synUncertaintyMeasure := by
    have hv := variance_half_mixture_ge ν₀ ν₁
      (f := fun ξ ↦ surrogateEval (synConstrPoly 1) x ξ)
      (memLp_truncMultiNormal _ _ _ _ (continuous_surrogateEval_right _ x) 2)
      (memLp_truncMultiNormal _ _ _ _ (continuous_surrogateEval_right _ x) 2)
    rw [← hmix, hint_diff 1] at hv
    simp only [Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte] at hv
    convert hv using 2; ring
  have hsqrt0 : |(2 / 10 : ℝ) * x 0 - 1 / 10| ≤
      Real.sqrt (variance (fun ξ ↦ surrogateEval (synConstrPoly 0) x ξ) synUncertaintyMeasure) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hvar0
  have hsqrt1 : |(2 / 10 : ℝ) * x 0 + 1 / 10| ≤
      Real.sqrt (variance (fun ξ ↦ surrogateEval (synConstrPoly 1) x ξ) synUncertaintyMeasure) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hvar1
  have habs_sum : (1 / 5 : ℝ) ≤
      |(2 / 10 : ℝ) * x 0 - 1 / 10| + |(2 / 10 : ℝ) * x 0 + 1 / 10| := by
    have htri := abs_add_le (1 / 10 - (2 / 10 : ℝ) * x 0) ((2 / 10 : ℝ) * x 0 + 1 / 10)
    rw [abs_sub_comm] at htri
    have hsum : 1 / 10 - (2 / 10 : ℝ) * x 0 + ((2 / 10 : ℝ) * x 0 + 1 / 10) = 1 / 5 := by ring
    rw [hsum, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at htri
    exact htri
  have hsq_ν₀ : (1 / 100 : ℝ) ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ^ 2 ∂ν₀ := by
    have hnonneg : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2), (ξ 0 - 1 / 10) ^ 2 ∂ν₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hc0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) ν₀ :=
      integrable_truncMultiNormal _ _ _ _ hcont0
    have hcsq : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2) ν₀ :=
      integrable_truncMultiNormal _ _ _ _ hcont_sq
    have hid : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0 - 1 / 10) ^ 2) =
        fun ξ ↦ ξ 0 ^ 2 - (2 / 10 : ℝ) * ξ 0 + 1 / 100 := by
      ext ξ; ring
    rw [hid,
      integral_add (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2 - (2 / 10 : ℝ) * ξ 0)
        (g := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 100 : ℝ))
        (hcsq.sub (hc0.const_mul _)) (integrable_const _),
      integral_sub (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2)
        (g := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (2 / 10 : ℝ) * ξ 0)
        hcsq (hc0.const_mul _),
      integral_const_mul, hν₀_c0, integral_const, probReal_univ, one_smul] at hnonneg
    linarith
  have hsq_ν₁ : (1 / 100 : ℝ) ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ^ 2 ∂ν₁ := by
    rw [← hν₁_map, integral_map measurable_neg.aemeasurable hcont_sq.aestronglyMeasurable]
    have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (-ξ) 0 ^ 2) = fun ξ ↦ ξ 0 ^ 2 := by
      ext ξ; simp
    rw [heq]; exact hsq_ν₀
  have hsq_μ : (1 / 100 : ℝ) ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ^ 2 ∂synUncertaintyMeasure := by
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    have hcsq₀ : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2) ν₀ :=
      integrable_truncMultiNormal _ _ _ _ hcont_sq
    have hcsq₁ : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2) ν₁ :=
      integrable_truncMultiNormal _ _ _ _ hcont_sq
    rw [hmix, integral_add_measure (hcsq₀.smul_measure (by norm_num))
      (hcsq₁.smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure, hhalf,
      smul_eq_mul, smul_eq_mul]
    linarith
  have he_sum : (1 / 50 : ℝ) ≤
      (∫ ξ : EuclideanSpace ℝ (Fin 2), surrogateEval (synConstrPoly 0) x ξ ∂synUncertaintyMeasure) +
        ∫ ξ : EuclideanSpace ℝ (Fin 2),
          surrogateEval (synConstrPoly 1) x ξ ∂synUncertaintyMeasure := by
    have hi0 : Integrable (fun ξ ↦ surrogateEval (synConstrPoly 0) x ξ) synUncertaintyMeasure :=
      integrable_surrogateEval_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers
        synUppers (synConstrPoly 0) x
    have hi1 : Integrable (fun ξ ↦ surrogateEval (synConstrPoly 1) x ξ) synUncertaintyMeasure :=
      integrable_surrogateEval_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers
        synUppers (synConstrPoly 1) x
    have hc0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) synUncertaintyMeasure :=
      (integrable_surrogateEval_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers
        synUppers (MvPolynomial.X (Sum.inr 0)) x).congr
        (Filter.Eventually.of_forall fun ξ ↦ surrogateEval_X_inr (0 : Fin 2) x ξ)
    have hcsq : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2) synUncertaintyMeasure :=
      (integrable_surrogateEval_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers
        synUppers (MvPolynomial.X (Sum.inr 0) ^ 2) x).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp)
    have hcoord0 : ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ∂synUncertaintyMeasure = 0 :=
      integral_coord_eq_zero_of_symm synUncertaintyMeasure_map_neg 0 hc0
    rw [← integral_add hi0 hi1]
    have hid : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        surrogateEval (synConstrPoly 0) x ξ + surrogateEval (synConstrPoly 1) x ξ) =
        fun ξ ↦ 2 * x 0 ^ 2 + (4 * x 0) * ξ 0 + 2 * ξ 0 ^ 2 := by
      ext ξ
      simp only [surrogateEval_synConstrPoly, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      ring
    rw [hid,
      integral_add (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 ^ 2 + (4 * x 0) * ξ 0)
        (g := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 2 * ξ 0 ^ 2)
        ((integrable_const _).add (hc0.const_mul _)) (hcsq.const_mul _),
      integral_add (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 ^ 2)
        (g := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (4 * x 0) * ξ 0)
        (integrable_const _) (hc0.const_mul _),
      integral_const_mul (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) (4 * x 0),
      integral_const_mul (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 ^ 2) 2,
      hcoord0, integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg (x 0)]
  have hgamma : (99 / 10 : ℝ) < Real.sqrt ((1 - 1 / 100) / (1 / 100)) := by
    rw [show ((1 - (1 / 100 : ℝ)) / (1 / 100)) = 99 by norm_num]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_nonneg : 0 ≤
      Real.sqrt (variance (fun ξ ↦ surrogateEval (synConstrPoly 0) x ξ) synUncertaintyMeasure) +
        Real.sqrt (variance (fun ξ ↦ surrogateEval (synConstrPoly 1) x ξ) synUncertaintyMeasure) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hmul_gt : (99 / 10 : ℝ) * (1 / 5) <
      Real.sqrt ((1 - 1 / 100) / (1 / 100)) *
        (Real.sqrt (variance (fun ξ ↦ surrogateEval (synConstrPoly 0) x ξ) synUncertaintyMeasure) +
          Real.sqrt
            (variance (fun ξ ↦ surrogateEval (synConstrPoly 1) x ξ) synUncertaintyMeasure)) := by
    nlinarith
  nlinarith

end SyntheticFunction

end Papers.arxiv_2107_12593
