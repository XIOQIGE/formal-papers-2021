module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2102_13083.Defs
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import PaperLib.Analysis.Wave.SphericalMean
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Superharmonicity and Spherical Means for Baranchik Shrinkage

This module formalizes the potential-theoretic prerequisites from the appendix and preliminary
sections of Hobbad, Marchand, and Ouassou (`arXiv:2102.13083`) on a finite-dimensional real inner
product space `E`:

1. **Laplacian and superharmonicity of the radial shrinkage kernel** (``):
   for `x ↦ s (‖x‖ ^ 2) / ‖x‖ ^ 2`, its exact Laplacian on `E \ {0}`, nonpositivity when
   `dim_ℝ E ≥ 4` and `s` is concave on `[0, ∞)` with `s 0 ≥ 0`, and the regularized `C²`
   approximation `x ↦ s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)` (`ε > 0`) on all of `E`, together with
   smooth right-shift bump mollification `exists_smooth_baranchik_approx`.
2. **Superharmonic mean-value monotonicity and sphere-to-ball inequality** (``):
   for smooth functions with nonpositive Laplacian and more generally for continuous superharmonic
   functions (satisfying the spherical mean inequality `𝔼[g(x + rU)] ≤ g(x)`), spherical averages
   are antitone in the radius and bounded above by the uniform ball average; singular integrability
   of `‖x‖⁻²` on spheres (`dim_ℝ E ≥ 4`) and balls (`dim_ℝ E ≥ 3`), together with smooth
   mollification, yields the corresponding monotonicity and sphere-to-ball inequality for
   `radialShrinkageKernel s` without requiring `C²` regularity of `s`.

## Main declarations

* `Papers.arxiv_2102_13083.radialShrinkageKernel`,
  `Papers.arxiv_2102_13083.radialShrinkageKernel_def`,
  `Papers.arxiv_2102_13083.radialShrinkageKernel_zero`,
  `Papers.arxiv_2102_13083.radialShrinkageKernel_neg`,
  `Papers.arxiv_2102_13083.radialShrinkageKernel_nonneg`,
  `Papers.arxiv_2102_13083.radialShrinkageKernel_le_inv_norm_sq`,
  `Papers.arxiv_2102_13083.measurable_radialShrinkageKernel`,
  `Papers.arxiv_2102_13083.tendsto_radialShrinkageKernel_add`,
  `Papers.arxiv_2102_13083.exists_smooth_baranchik_approx`
* `Papers.arxiv_2102_13083.laplacian_radialShrinkageKernel`,
  `Papers.arxiv_2102_13083.not_laplacian_radialShrinkageKernel_printed`,
  `Papers.arxiv_2102_13083.isBaranchikWeight_const_half`,
  `Papers.arxiv_2102_13083.not_laplacian_radialShrinkageKernel_printed_baranchik`,
  `Papers.arxiv_2102_13083.laplacian_radialShrinkageKernel_nonpos`,
  `Papers.arxiv_2102_13083.contDiff_radialShrinkageKernel_add`,
  `Papers.arxiv_2102_13083.laplacian_radialShrinkageKernel_add`,
  `Papers.arxiv_2102_13083.laplacian_radialShrinkageKernel_add_nonpos`
* `Papers.arxiv_2102_13083.integrable_uniformBallMeasure_of_continuous`,
  `Papers.arxiv_2102_13083.sphereAverage_antitoneOn_of_laplacian_nonpos`,
  `Papers.arxiv_2102_13083.sphereAverage_le_ballAverage_of_laplacian_nonpos`,
  `Papers.arxiv_2102_13083.sphereAverage_antitoneOn_of_superharmonic`,
  `Papers.arxiv_2102_13083.sphereAverage_le_ballAverage_of_superharmonic`
* `Papers.arxiv_2102_13083.integrable_inv_norm_sq_uniformSphereMeasure`,
  `Papers.arxiv_2102_13083.integrable_inv_norm_sq_uniformBallMeasure`,
  `Papers.arxiv_2102_13083.integrable_radialShrinkageKernel_uniformSphereMeasure`,
  `Papers.arxiv_2102_13083.integrable_radialShrinkageKernel_uniformBallMeasure`,
  `Papers.arxiv_2102_13083.tendsto_ballAverage_radialShrinkageKernel_add`,
  `Papers.arxiv_2102_13083.tendsto_sphereAverage_radialShrinkageKernel`,
  `Papers.arxiv_2102_13083.tendsto_ballAverage_radialShrinkageKernel`,
  `Papers.arxiv_2102_13083.sphereAverage_radialShrinkageKernel_antitoneOn`,
  `Papers.arxiv_2102_13083.sphereAverage_radialShrinkageKernel_le_ballAverage`

## Source correspondence

* `manuscrit.tex`: `` and ``.

## Formalization notes

* In `` of the source manuscript, the displayed Laplacian formula writes
  `- s(\|x\|)^2` in place of `- s(\|x\|^2)`; the correct numerator term is
  `\|x\|^2 s'(\|x\|^2) - s(\|x\|^2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Radial shrinkage kernel and Lemma A.1 -/

section RadialKernel

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial shrinkage kernel `x ↦ s (‖x‖ ^ 2) / ‖x‖ ^ 2` associated with a Baranchik profile
`s : ℝ → ℝ`. At `x = 0` it evaluates to `0` by totalized division. -/
def radialShrinkageKernel (s : ℝ → ℝ) (x : E) : ℝ :=
  s (‖x‖ ^ 2) / ‖x‖ ^ 2

/-- Unfolding identity for `radialShrinkageKernel`. -/
theorem radialShrinkageKernel_def (s : ℝ → ℝ) (x : E) :
    radialShrinkageKernel s x = s (‖x‖ ^ 2) / ‖x‖ ^ 2 := by
  rw [radialShrinkageKernel]

@[simp, grind =]
theorem radialShrinkageKernel_zero (s : ℝ → ℝ) :
    radialShrinkageKernel s (0 : E) = 0 := by
  simp [radialShrinkageKernel_def]

@[simp, grind =]
theorem radialShrinkageKernel_neg (s : ℝ → ℝ) (x : E) :
    radialShrinkageKernel s (-x) = radialShrinkageKernel s x := by
  simp [radialShrinkageKernel_def]

/-- If `s` is nonnegative on `[0, ∞)`, then `radialShrinkageKernel s` is everywhere
nonnegative. -/
theorem radialShrinkageKernel_nonneg {s : ℝ → ℝ} (hs : ∀ t ≥ 0, 0 ≤ s t) (x : E) :
    0 ≤ radialShrinkageKernel s x := by
  rw [radialShrinkageKernel_def]
  exact div_nonneg (hs (‖x‖ ^ 2) (sq_nonneg _)) (sq_nonneg _)

/-- If `s t ≤ 1` for all `t ≥ 0`, then `radialShrinkageKernel s x ≤ (‖x‖ ^ 2)⁻¹` everywhere on
`E`. -/
theorem radialShrinkageKernel_le_inv_norm_sq {s : ℝ → ℝ} (hs : ∀ t ≥ 0, s t ≤ 1) (x : E) :
    radialShrinkageKernel s x ≤ (‖x‖ ^ 2)⁻¹ := by
  rw [radialShrinkageKernel_def, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) (hs (‖x‖ ^ 2) (sq_nonneg _))

/-- If `s` is continuous on `(0, ∞)`, then `radialShrinkageKernel s` is Borel measurable on `E`. -/
theorem measurable_radialShrinkageKernel [MeasurableSpace E] [BorelSpace E] {s : ℝ → ℝ}
    (hs : ContinuousOn s (Ioi 0)) :
    Measurable (radialShrinkageKernel s : E → ℝ) := by
  have hcont : ContinuousOn (radialShrinkageKernel s : E → ℝ) ({(0 : E)}ᶜ) := by
    intro x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx))
    have hsq_cont : Continuous (fun y : E ↦ ‖y‖ ^ 2) := continuous_norm.pow 2
    have hcs : ContinuousAt (fun y : E ↦ s (‖y‖ ^ 2)) x :=
      (hs.continuousAt (isOpen_Ioi.mem_nhds hsq)).comp_of_eq hsq_cont.continuousAt rfl
    exact (hcs.div hsq_cont.continuousAt
      hsq.ne').continuousWithinAt.congr (fun y _ ↦ radialShrinkageKernel_def s y)
      (radialShrinkageKernel_def s x)
  exact measurable_of_continuousOn_compl_singleton (0 : E) hcont

/-- Pointwise convergence of regularized kernel values `s (‖x‖ ^ 2 + ε_n) / (‖x‖ ^ 2 + ε_n)` to
`radialShrinkageKernel s x` at every nonzero `x`. -/
theorem tendsto_radialShrinkageKernel_add {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Ioi 0))
    {x : E} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ ↦ s (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) / (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 (radialShrinkageKernel s x)) := by
  have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have harg : Tendsto (fun n : ℕ ↦ ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add hinv
  rw [radialShrinkageKernel_def]
  exact ((hs_cont.continuousAt (isOpen_Ioi.mem_nhds hsq)).tendsto.comp harg).div harg hsq.ne'

/-- Pointwise domination of regularized kernel values by `(‖x‖ ^ 2)⁻¹` away from zero. -/
private lemma norm_radialShrinkageKernel_add_le {s : ℝ → ℝ}
    (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    ‖s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hpos : 0 < ‖x‖ ^ 2 + ε := by linarith
  obtain ⟨hs0, hs1⟩ := hs_bounds (‖x‖ ^ 2 + ε) hpos.le
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 hpos.le), div_eq_mul_inv]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) hs1).trans
    (inv_anti₀ hsq (by linarith))

end RadialKernel

/-- The constant half weight `fun _ ↦ (1 / 2 : ℝ)` satisfies `IsBaranchikWeight`. -/
theorem isBaranchikWeight_const_half : IsBaranchikWeight (fun _ : ℝ ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    ⟨1, zero_lt_one, by norm_num⟩, monotoneOn_const,
    ⟨convex_Ici 0, fun _ _ _ _ a c _ _ hac ↦ by simp only [smul_eq_mul]; nlinarith⟩⟩

/-- Right-shift bump mollification approximating any bounded function `s : ℝ → ℝ` continuous on
`(0, ∞)` by `C²` functions `s_seq n` on `ℝ` preserving `[0, 1]` bounds, monotonicity on `[0, ∞)`,
and concavity on `[0, ∞)`. -/
theorem exists_smooth_baranchik_approx {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Ioi 0))
    (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) :
    ∃ s_seq : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 2 (s_seq n)) ∧
      (∀ n t, 0 ≤ t → 0 ≤ s_seq n t ∧ s_seq n t ≤ 1) ∧
      (MonotoneOn s (Ici 0) → ∀ n, MonotoneOn (s_seq n) (Ici 0)) ∧
      (ConcaveOn ℝ (Ici 0) s → ∀ n, ConcaveOn ℝ (Ici 0) (s_seq n)) ∧
      (∀ t > 0, Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s t))) := by
  classical
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).piecewise s (fun _ ↦ 0)
  have hf_meas : Measurable f :=
    hs_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hf_loc : LocallyIntegrable f volume := by
    refine (locallyIntegrable_const (1 : ℝ)).mono hf_meas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [f]
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [Set.piecewise_eq_of_mem _ _ _ hu, Real.norm_of_nonneg (hs_bounds u hu.le).1]
      simpa using (hs_bounds u hu.le).2
    · rw [Set.piecewise_eq_of_notMem _ _ _ hu, norm_zero]
      exact norm_nonneg (1 : ℝ)
  let b : ∀ n : ℕ, ContDiffBump (-(1 / (2 * ((n : ℝ) + 1)))) := fun n ↦
    { rIn := 1 / (4 * ((n : ℝ) + 1))
      rOut := 1 / (2 * ((n : ℝ) + 1))
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        linarith }
  let g : ℕ → ℝ → ℝ := fun n ↦ (b n).normed volume
  let s_seq : ℕ → ℝ → ℝ := fun n ↦ convolution (g n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hg_supp_neg : ∀ n u, u ∈ Function.support (g n) → u < 0 := by
    intro n u hu
    rw [ContDiffBump.support_normed_eq, mem_ball, Real.dist_eq, abs_lt] at hu
    linarith [hu.2]
  have hg_supp_ball : ∀ n, Function.support (g n) ⊆ ball (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
    intro n u hu
    rw [ContDiffBump.support_normed_eq, mem_ball, Real.dist_eq, abs_lt] at hu
    have hrOut : (b n).rOut = 1 / (2 * ((n : ℝ) + 1)) := rfl
    rw [hrOut] at hu
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have h1 : -(1 / ((n : ℝ) + 1)) < u := by
      have : -(1 / (2 * ((n : ℝ) + 1))) - 1 / (2 * ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) := by
        field_simp [hn]; ring
      linarith [hu.1]
    have h2 : u < 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [hu.2]
    exact ⟨h1, h2⟩
  have hconv_ex : ∀ n, ConvolutionExists (g n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    fun n ↦ (b n).hasCompactSupport_normed.convolutionExists_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (b n).continuous_normed hf_loc
  have hs_eval : ∀ n t, s_seq n t = ∫ u, g n u * f (t - u) := fun n t ↦ by
    simp [s_seq, convolution_lsmul, smul_eq_mul]
  refine ⟨s_seq, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (b n).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (b n).contDiff_normed hf_loc
  · intro n t ht
    have hint : Integrable (fun u ↦ g n u * f (t - u)) volume := by
      simpa [smul_eq_mul] using (hconv_ex n t).integrable
    have hlow : ∀ u, 0 ≤ g n u * f (t - u) := fun u ↦ by
      by_cases hu : u ∈ Function.support (g n)
      · have htu : 0 < t - u := sub_pos.mpr (lt_of_lt_of_le (hg_supp_neg n u hu) ht)
        have hf0 : 0 ≤ f (t - u) := by
          dsimp only [f]; rw [Set.piecewise_eq_of_mem _ _ _ htu]
          exact (hs_bounds _ htu.le).1
        exact mul_nonneg ((b n).nonneg_normed u) hf0
      · rw [Function.notMem_support.mp hu, zero_mul]
    have hhigh : ∀ u, g n u * f (t - u) ≤ g n u := fun u ↦ by
      by_cases hu : u ∈ Function.support (g n)
      · have htu : 0 < t - u := sub_pos.mpr (lt_of_lt_of_le (hg_supp_neg n u hu) ht)
        have hf1 : f (t - u) ≤ 1 := by
          dsimp only [f]; rw [Set.piecewise_eq_of_mem _ _ _ htu]
          exact (hs_bounds _ htu.le).2
        exact mul_le_of_le_one_right ((b n).nonneg_normed u) hf1
      · rw [Function.notMem_support.mp hu, zero_mul]
    rw [hs_eval]
    refine ⟨integral_nonneg hlow, ?_⟩
    calc ∫ u, g n u * f (t - u) ≤ ∫ u, g n u :=
          integral_mono hint (b n).integrable_normed hhigh
      _ = 1 := (b n).integral_normed
  · intro hs_mono n t₁ ht₁ t₂ ht₂ hle
    have hint1 : Integrable (fun u ↦ g n u * f (t₁ - u)) volume := by
      simpa [smul_eq_mul] using (hconv_ex n t₁).integrable
    have hint2 : Integrable (fun u ↦ g n u * f (t₂ - u)) volume := by
      simpa [smul_eq_mul] using (hconv_ex n t₂).integrable
    rw [hs_eval, hs_eval]
    refine integral_mono hint1 hint2 fun u ↦ ?_
    by_cases hu : u ∈ Function.support (g n)
    · have hu_neg : u < 0 := hg_supp_neg n u hu
      have htu1 : 0 < t₁ - u := sub_pos.mpr (lt_of_lt_of_le hu_neg (mem_Ici.mp ht₁))
      have htu2 : 0 < t₂ - u := sub_pos.mpr (lt_of_lt_of_le hu_neg (mem_Ici.mp ht₂))
      have hf_mono : f (t₁ - u) ≤ f (t₂ - u) := by
        dsimp only [f]
        rw [Set.piecewise_eq_of_mem _ _ _ htu1, Set.piecewise_eq_of_mem _ _ _ htu2]
        exact hs_mono htu1.le htu2.le (sub_le_sub_right hle u)
      exact mul_le_mul_of_nonneg_left hf_mono ((b n).nonneg_normed u)
    · rw [Function.notMem_support.mp hu, zero_mul, zero_mul]
  · intro hs_conc n
    refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a c ha hc hac ↦ ?_⟩
    have ht12 : a • t₁ + c • t₂ ∈ Ici (0 : ℝ) := (convex_Ici (0 : ℝ)) ht₁ ht₂ ha hc hac
    have hint1 : Integrable (fun u ↦ g n u * f (t₁ - u)) volume := by
      simpa [smul_eq_mul] using (hconv_ex n t₁).integrable
    have hint2 : Integrable (fun u ↦ g n u * f (t₂ - u)) volume := by
      simpa [smul_eq_mul] using (hconv_ex n t₂).integrable
    have hint12 : Integrable (fun u ↦ g n u * f ((a • t₁ + c • t₂) - u)) volume := by
      simpa [smul_eq_mul] using (hconv_ex n (a • t₁ + c • t₂)).integrable
    simp only [hs_eval, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint1.const_mul a) (hint2.const_mul c)]
    refine integral_mono ((hint1.const_mul a).add (hint2.const_mul c)) hint12 fun u ↦ ?_
    by_cases hu : u ∈ Function.support (g n)
    · have hu_neg : u < 0 := hg_supp_neg n u hu
      have htu1 : 0 < t₁ - u := sub_pos.mpr (lt_of_lt_of_le hu_neg (mem_Ici.mp ht₁))
      have htu2 : 0 < t₂ - u := sub_pos.mpr (lt_of_lt_of_le hu_neg (mem_Ici.mp ht₂))
      have htu12 : 0 < (a • t₁ + c • t₂) - u :=
        sub_pos.mpr (lt_of_lt_of_le hu_neg (mem_Ici.mp ht12))
      have hcomb : a • (t₁ - u) + c • (t₂ - u) = (a • t₁ + c • t₂) - u := by
        simp only [smul_eq_mul]
        calc a * (t₁ - u) + c * (t₂ - u)
            = (a * t₁ + c * t₂) - (a + c) * u := by ring
          _ = (a * t₁ + c * t₂) - u := by rw [hac, one_mul]
      have hconc_pt := hs_conc.2 (mem_Ici.mpr htu1.le) (mem_Ici.mpr htu2.le) ha hc hac
      rw [hcomb] at hconc_pt
      dsimp only [f]
      rw [Set.piecewise_eq_of_mem _ _ _ htu1, Set.piecewise_eq_of_mem _ _ _ htu2,
        Set.piecewise_eq_of_mem _ _ _ htu12]
      simp only [smul_eq_mul] at hconc_pt
      have hmul := mul_le_mul_of_nonneg_left hconc_pt ((b n).nonneg_normed (μ := volume) u)
      linarith
    · rw [Function.notMem_support.mp hu]; ring_nf; rfl
  · intro t ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_t : ContinuousAt s t := hs_cont.continuousAt (isOpen_Ioi.mem_nhds ht)
    obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_lt : 1 / ((n : ℝ) + 1) < δ :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt
        hN
    have hint1 : Integrable (fun u ↦ g n u * f (t - u)) volume := by
      simpa [smul_eq_mul] using (hconv_ex n t).integrable
    have hint2 : Integrable (fun u ↦ g n u * s t) volume :=
      (b n).integrable_normed.mul_const (s t)
    have hint_diff : Integrable (fun u ↦ g n u * (f (t - u) - s t)) volume :=
      (hint1.sub hint2).congr (ae_of_all _ fun u ↦ (mul_sub (g n u) (f (t - u)) (s t)).symm)
    have hsub : s_seq n t - s t = ∫ u, g n u * (f (t - u) - s t) := by
      have h1 : s_seq n t = ∫ u, g n u * f (t - u) := hs_eval n t
      have h2 : s t = ∫ u, g n u * s t := by
        rw [integral_mul_const, (b n).integral_normed, one_mul]
      calc s_seq n t - s t
          = (∫ u, g n u * f (t - u)) - ∫ u, g n u * s t := by rw [h1]; nth_rw 1 [h2]
        _ = ∫ u, (g n u * f (t - u) - g n u * s t) := (integral_sub hint1 hint2).symm
        _ = ∫ u, g n u * (f (t - u) - s t) := by simp_rw [mul_sub]
    have hnorm_le : ∀ u, ‖g n u * (f (t - u) - s t)‖ ≤ g n u * (ε / 2) := fun u ↦ by
      by_cases hu : u ∈ Function.support (g n)
      · have htu : 0 < t - u := sub_pos.mpr (lt_trans (hg_supp_neg n u hu) ht)
        have hub : u ∈ ball (0 : ℝ) (1 / ((n : ℝ) + 1)) := hg_supp_ball n hu
        rw [mem_ball_zero_iff] at hub
        have hdist : dist (t - u) t < δ := by
          simpa [Real.dist_eq, sub_sub_cancel_left, norm_neg] using hub.trans hn_lt
        have hst : dist (s (t - u)) (s t) < ε / 2 := hδs hdist
        dsimp only [f]
        rw [Set.piecewise_eq_of_mem _ _ _ htu, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg ((b n).nonneg_normed u)]
        rw [Real.dist_eq] at hst
        exact mul_le_mul_of_nonneg_left hst.le ((b n).nonneg_normed u)
      · rw [Function.notMem_support.mp hu, zero_mul, norm_zero, zero_mul]
    rw [Real.dist_eq, ← Real.norm_eq_abs, hsub]
    calc ‖∫ u, g n u * (f (t - u) - s t)‖
        ≤ ∫ u, ‖g n u * (f (t - u) - s t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, g n u * (ε / 2) :=
          integral_mono hint_diff.norm ((b n).integrable_normed.mul_const (ε / 2)) hnorm_le
      _ = ε / 2 := by rw [integral_mul_const, (b n).integral_normed, one_mul]
      _ < ε := half_lt_self hε

section LaplacianLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Regularized kernel `x ↦ s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)` is `C²` on all of `E` for any
`ε > 0` whenever `s` is `C²` on `(0, ∞)`. -/
theorem contDiff_radialShrinkageKernel_add {s : ℝ → ℝ} (hs_cd : ContDiffOn ℝ 2 s (Ioi 0))
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (fun x : E ↦ s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  have hpos : 0 < ‖x‖ ^ 2 + ε := by positivity
  have hq : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ 2 + ε) x :=
    ((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt
  exact ((hs_cd.contDiffAt (isOpen_Ioi.mem_nhds hpos)).comp x hq).div hq hpos.ne'

/-- First and second derivatives of `t ↦ s t / t` at a point `u ≠ 0` where `s` is `C²`. -/
private lemma deriv_div_id_and_second {s : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0)
    (hs : ContDiffAt ℝ 2 s u) :
    deriv (fun t ↦ s t / t) u = (u * deriv s u - s u) / u ^ 2 ∧
      deriv (deriv (fun t ↦ s t / t)) u =
        (u ^ 2 * deriv (deriv s) u - 2 * u * deriv s u + 2 * s u) / u ^ 3 := by
  have hF1_ev : deriv (fun t ↦ s t / t) =ᶠ[𝓝 u] fun t ↦ (t * deriv s t - s t) / t ^ 2 := by
    filter_upwards [hs.eventually (by simp), isOpen_ne.mem_nhds hu] with t hst ht0
    have hd : HasDerivAt (fun y ↦ s y / y) ((deriv s t * t - s t * 1) / t ^ 2) t :=
      (hst.differentiableAt (by simp)).hasDerivAt.fun_div (hasDerivAt_id t) ht0
    rw [hd.deriv]; ring
  have hF1 : deriv (fun t ↦ s t / t) u = (u * deriv s u - s u) / u ^ 2 := hF1_ev.eq_of_nhds
  have hs1 : ContDiffAt ℝ 1 (deriv s) u := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp u
      (hs.fderiv_right (m := 1) (by norm_num))
    have hfun : (⇑(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ s) = deriv s :=
      funext fun _ ↦ fderiv_apply_one_eq_deriv
    rwa [hfun] at h
  have hnum : HasDerivAt (fun t ↦ t * deriv s t - s t) (u * deriv (deriv s) u) u := by
    have hsub := ((hasDerivAt_id u).mul (hs1.differentiableAt one_ne_zero).hasDerivAt).sub
      (hs.differentiableAt (by simp)).hasDerivAt
    refine hsub.congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hquot : HasDerivAt (fun t ↦ (t * deriv s t - s t) / t ^ 2)
      ((u * deriv (deriv s) u * u ^ 2 - (u * deriv s u - s u) * (2 * u)) / (u ^ 2) ^ 2) u :=
    hnum.fun_div (by simpa using hasDerivAt_pow 2 u) (pow_ne_zero 2 hu)
  have hF2 : deriv (deriv (fun t ↦ s t / t)) u =
      (u ^ 2 * deriv (deriv s) u - 2 * u * deriv s u + 2 * s u) / u ^ 3 := by
    rw [hF1_ev.deriv_eq, hquot.deriv]
    field_simp [hu]; ring
  exact ⟨hF1, hF2⟩

/-- Unified Laplacian computation for `y ↦ s (‖y‖ ^ 2 + c) / (‖y‖ ^ 2 + c)` when
`0 < ‖x‖ ^ 2 + c`. -/
private lemma laplacian_div_norm_sq_add_const {s : ℝ → ℝ} {c : ℝ} {x : E}
    (hx : 0 < ‖x‖ ^ 2 + c) (hs : ContDiffAt ℝ 2 s (‖x‖ ^ 2 + c)) :
    Δ (fun y : E ↦ s (‖y‖ ^ 2 + c) / (‖y‖ ^ 2 + c)) x =
      (2 / (‖x‖ ^ 2 + c) ^ 3) *
        (2 * ‖x‖ ^ 2 * (‖x‖ ^ 2 + c) ^ 2 * deriv (deriv s) (‖x‖ ^ 2 + c) +
          (((Module.finrank ℝ E : ℝ) - 4) * (‖x‖ ^ 2 + c) + 4 * c) *
            ((‖x‖ ^ 2 + c) * deriv s (‖x‖ ^ 2 + c) - s (‖x‖ ^ 2 + c))) := by
  set F : ℝ → ℝ := fun t ↦ s t / t
  set q : E → ℝ := fun y ↦ ‖y‖ ^ 2 + c
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).add contDiff_const
  have hF : ContDiffAt ℝ 2 F (q x) := hs.div contDiffAt_id hx.ne'
  rw [show (fun y : E ↦ s (‖y‖ ^ 2 + c) / (‖y‖ ^ 2 + c)) = F ∘ q from rfl,
    hF.laplacian_comp hq.contDiffAt]
  have hq_fderiv : fderiv ℝ q x = (2 : ℝ) • innerSL ℝ x := by
    have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const c
    rw [hd.fderiv]; ext v; simp [two_smul]
  have hgrad : ∇ q x = (2 : ℝ) • x := by
    apply ext_inner_right ℝ; intro y
    rw [inner_gradient_left, hq_fderiv, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul]
  have hgnorm : ‖∇ q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  have hq_lap : Δ q x = 2 * (Module.finrank ℝ E : ℝ) := by
    have hq_eq : q = (fun y : E ↦ ‖y‖ ^ 2) + fun _ : E ↦ c := rfl
    rw [hq_eq, (contDiff_norm_sq ℝ).contDiffAt.laplacian_add contDiffAt_const,
      TauCeti.laplacian_norm_sq]
    simp
  obtain ⟨hF1, hF2⟩ := deriv_div_id_and_second hx.ne' hs
  rw [hgnorm, hq_lap, hF1, hF2]
  have hqne : q x ≠ 0 := hx.ne'
  have hqdef : q x = ‖x‖ ^ 2 + c := rfl
  change (q x ^ 2 * deriv (deriv s) (q x) - 2 * q x * deriv s (q x) + 2 * s (q x)) / q x ^ 3 *
      (4 * ‖x‖ ^ 2) +
    (q x * deriv s (q x) - s (q x)) / q x ^ 2 * (2 * (Module.finrank ℝ E : ℝ)) = _
  rw [← hqdef]; field_simp [hqne]; rw [hqdef]; ring

/-- **Exact Laplacian formula for `radialShrinkageKernel`** (``): at every
`x ≠ 0` where `s` is `C²` at `‖x‖ ^ 2`,
`Δ (radialShrinkageKernel s) x = (2 / ‖x‖ ^ 4) * (2 * ‖x‖ ^ 4 * s''(‖x‖ ^ 2) +
(dim_ℝ E - 4) * (‖x‖ ^ 2 * s'(‖x‖ ^ 2) - s(‖x‖ ^ 2)))`. -/
theorem laplacian_radialShrinkageKernel {s : ℝ → ℝ} {x : E} (hx : x ≠ 0)
    (hs : ContDiffAt ℝ 2 s (‖x‖ ^ 2)) :
    Δ (radialShrinkageKernel s : E → ℝ) x =
      (2 / ‖x‖ ^ 4) * (2 * ‖x‖ ^ 4 * deriv (deriv s) (‖x‖ ^ 2) +
        ((Module.finrank ℝ E : ℝ) - 4) * (‖x‖ ^ 2 * deriv s (‖x‖ ^ 2) - s (‖x‖ ^ 2))) := by
  have hxpos : 0 < ‖x‖ ^ 2 + 0 := by positivity
  have hfun : (radialShrinkageKernel s : E → ℝ) = fun y ↦ s (‖y‖ ^ 2 + 0) / (‖y‖ ^ 2 + 0) := by
    ext y; simp [radialShrinkageKernel_def]
  rw [hfun, laplacian_div_norm_sq_add_const hxpos (by simpa using hs)]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [add_zero, mul_zero]
  field_simp [hxn]

/-- **Counterexample to the printed Lemma A.1 (``, line 558 of `manuscrit.tex`)**:
for `dim_ℝ E = 5`, constant $s(t) = 2$, and $\|x\| = 1$, the true Laplacian
$\Delta(s(\|x\|^2)/\|x\|^2)(x) = -4$ differs from the printed expression
$\frac{2}{\|x\|^4}[2\|x\|^4 s''(\|x\|^2) + (5 - 4)(\|x\|^2 s'(\|x\|^2) - s(\|x\|)^2)] = -8$
because $-s(\|x\|)^2 = -4 \ne -2 = -s(\|x\|^2)$. -/
theorem not_laplacian_radialShrinkageKernel_printed (hd : Module.finrank ℝ E = 5)
    {x : E} (hx1 : ‖x‖ = 1) :
    Δ (radialShrinkageKernel (fun _ : ℝ ↦ (2 : ℝ)) : E → ℝ) x ≠
      (2 / ‖x‖ ^ 4) * (2 * ‖x‖ ^ 4 * deriv (deriv (fun _ : ℝ ↦ (2 : ℝ))) (‖x‖ ^ 2) +
        ((Module.finrank ℝ E : ℝ) - 4) *
          (‖x‖ ^ 2 * deriv (fun _ : ℝ ↦ (2 : ℝ)) (‖x‖ ^ 2) -
            ((fun _ : ℝ ↦ (2 : ℝ)) ‖x‖) ^ 2)) := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx1])
  rw [laplacian_radialShrinkageKernel hx contDiffAt_const, hd, hx1]
  simp only [deriv_const', deriv_const, one_pow, div_one, mul_zero, zero_add]
  norm_num

/-- **Counterexample to the printed Lemma A.1 (``, line 558 of `manuscrit.tex`)
for a valid Baranchik weight**: for `dim_ℝ E = 5`, constant Baranchik weight
$s(t) = 1 / 2$ (`isBaranchikWeight_const_half`), and $\|x\| = 1$, the true Laplacian
$\Delta(s(\|x\|^2)/\|x\|^2)(x) = -1$ differs from the printed expression
$\frac{2}{\|x\|^4}[2\|x\|^4 s''(\|x\|^2) + (5 - 4)(\|x\|^2 s'(\|x\|^2) - s(\|x\|)^2)] = -1 / 2$
because $-s(\|x\|)^2 = -1 / 4 \ne -1 / 2 = -s(\|x\|^2)$. -/
theorem not_laplacian_radialShrinkageKernel_printed_baranchik (hd : Module.finrank ℝ E = 5)
    {x : E} (hx1 : ‖x‖ = 1) :
    Δ (radialShrinkageKernel (fun _ : ℝ ↦ (1 / 2 : ℝ)) : E → ℝ) x ≠
      (2 / ‖x‖ ^ 4) *
        (2 * ‖x‖ ^ 4 * deriv (deriv (fun _ : ℝ ↦ (1 / 2 : ℝ))) (‖x‖ ^ 2) +
          ((Module.finrank ℝ E : ℝ) - 4) *
            (‖x‖ ^ 2 * deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) (‖x‖ ^ 2) -
              ((fun _ : ℝ ↦ (1 / 2 : ℝ)) ‖x‖) ^ 2)) := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx1])
  rw [laplacian_radialShrinkageKernel hx contDiffAt_const, hd, hx1]
  simp only [deriv_const', deriv_const, one_pow, div_one, mul_zero, zero_add]
  norm_num

/-- For a function `s` concave on `[0, ∞)` and `C²` on `(0, ∞)` with `0 ≤ s 0`, at every
`t > 0` we have `deriv (deriv s) t ≤ 0` and `t * deriv s t - s t ≤ 0`. -/
private lemma concaveOn_second_deriv_nonpos_and_tangent_le {s : ℝ → ℝ}
    (hs_cd : ContDiffOn ℝ 2 s (Ioi 0)) (hs_conc : ConcaveOn ℝ (Ici 0) s) (hs0 : 0 ≤ s 0)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv s) t ≤ 0 ∧ t * deriv s t - s t ≤ 0 := by
  have hdiff : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ s u := fun u hu ↦
    (hs_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by simp)
  have hanti : AntitoneOn (deriv s) (Ioi 0) :=
    (hs_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv hdiff
  have hd2 : deriv (deriv s) t ≤ 0 := by
    rw [← derivWithin_of_isOpen isOpen_Ioi ht]
    exact hanti.derivWithin_nonpos
  have hslope : deriv s t ≤ slope s 0 t :=
    hs_conc.deriv_le_slope (mem_Ici.mpr le_rfl) (le_of_lt ht) ht (hdiff t ht)
  rw [slope_def_field, sub_zero] at hslope
  have hmul := (le_div_iff₀ ht).mp hslope
  rw [mul_comm] at hmul
  exact ⟨hd2, by linarith⟩

/-- **Superharmonicity of `radialShrinkageKernel` on `E \ {0}` (``)**: for
`dim_ℝ E ≥ 4`, `s` of class `C²` on `(0, ∞)` and concave on `[0, ∞)` with `0 ≤ s 0`, the
Laplacian of `radialShrinkageKernel s` is nonpositive at every `x ≠ 0`. -/
theorem laplacian_radialShrinkageKernel_nonpos (hd : 4 ≤ Module.finrank ℝ E) {s : ℝ → ℝ}
    (hs_cd : ContDiffOn ℝ 2 s (Ioi 0)) (hs_conc : ConcaveOn ℝ (Ici 0) s) (hs0 : 0 ≤ s 0)
    {x : E} (hx : x ≠ 0) :
    Δ (radialShrinkageKernel s : E → ℝ) x ≤ 0 := by
  have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [laplacian_radialShrinkageKernel hx (hs_cd.contDiffAt (isOpen_Ioi.mem_nhds hsq))]
  obtain ⟨hd2, htan⟩ := concaveOn_second_deriv_nonpos_and_tangent_le hs_cd hs_conc hs0 hsq
  have hd4 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 4 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd2)
      (mul_nonpos_of_nonneg_of_nonpos hd4 htan))

/-- Exact Laplacian formula for the regularized kernel `x ↦ s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)` at
every `x : E` when `ε > 0`. -/
theorem laplacian_radialShrinkageKernel_add {s : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {x : E}
    (hs : ContDiffAt ℝ 2 s (‖x‖ ^ 2 + ε)) :
    Δ (fun y : E ↦ s (‖y‖ ^ 2 + ε) / (‖y‖ ^ 2 + ε)) x =
      (2 / (‖x‖ ^ 2 + ε) ^ 3) *
        (2 * ‖x‖ ^ 2 * (‖x‖ ^ 2 + ε) ^ 2 * deriv (deriv s) (‖x‖ ^ 2 + ε) +
          (((Module.finrank ℝ E : ℝ) - 4) * (‖x‖ ^ 2 + ε) + 4 * ε) *
            ((‖x‖ ^ 2 + ε) * deriv s (‖x‖ ^ 2 + ε) - s (‖x‖ ^ 2 + ε))) :=
  laplacian_div_norm_sq_add_const (by positivity) hs

/-- For `dim_ℝ E ≥ 4`, `s` of class `C²` on `(0, ∞)` and concave on `[0, ∞)` with `0 ≤ s 0`,
and `ε > 0`, the regularized kernel `x ↦ s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)` has nonpositive
Laplacian everywhere on `E`. -/
theorem laplacian_radialShrinkageKernel_add_nonpos (hd : 4 ≤ Module.finrank ℝ E) {s : ℝ → ℝ}
    (hs_cd : ContDiffOn ℝ 2 s (Ioi 0)) (hs_conc : ConcaveOn ℝ (Ici 0) s) (hs0 : 0 ≤ s 0)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    Δ (fun y : E ↦ s (‖y‖ ^ 2 + ε) / (‖y‖ ^ 2 + ε)) x ≤ 0 := by
  have hpos : 0 < ‖x‖ ^ 2 + ε := by positivity
  rw [laplacian_radialShrinkageKernel_add hε (hs_cd.contDiffAt (isOpen_Ioi.mem_nhds hpos))]
  obtain ⟨hd2, htan⟩ := concaveOn_second_deriv_nonpos_and_tangent_le hs_cd hs_conc hs0 hpos
  have hd4 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 4 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  have hcoeff : 0 ≤ ((Module.finrank ℝ E : ℝ) - 4) * (‖x‖ ^ 2 + ε) + 4 * ε := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd2)
      (mul_nonpos_of_nonneg_of_nonpos hcoeff htan))

end LaplacianLemmas

/-! ### Superharmonic mean-value monotonicity and Lemma A.4 -/

section SuperharmonicMeanValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Relate `uniformSphereMeasure E` integration to `TauCeti.sphericalMean`. -/
private lemma integral_uniformSphereMeasure_eq_sphericalMean (g : E → ℝ) (θ : E)
    (r : ℝ) :
    ∫ u : sphere (0 : E) 1, g (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E =
      TauCeti.sphericalMean g r θ := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    TauCeti.sphericalMean_eq_integral, ENNReal.toReal_inv, Measure.real]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Integral of `s ^ (dim_ℝ E - 1)` over `(0, r)` equals `r ^ dim_ℝ E / dim_ℝ E`. -/
private lemma integral_Ioo_pow_finrank_sub_one [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioo (0 : ℝ) r, s ^ (Module.finrank ℝ E - 1) =
      r ^ Module.finrank ℝ E / Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.sub_add_cancel hd, hd_cast]

/-- Every continuous function is integrable on `uniformBallMeasure θ r`. -/
theorem integrable_uniformBallMeasure_of_continuous {g : E → ℝ} (hg : Continuous g)
    (θ : E) (r : ℝ) : Integrable g (TauCeti.Probability.uniformBallMeasure θ r) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall θ r).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_mem_Icc (-C) C hg.aemeasurable
    ((TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure θ r).mono fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_le] using hC x hx)

/-- Polar-coordinate integral formula for `uniformBallMeasure θ r` in terms of
`uniformSphereMeasure` averages over radii `s ∈ (0, r)`. -/
private lemma integral_uniformBallMeasure_eq_integral_Ioo [Nontrivial E] {h : E → ℝ} {θ : E}
    {r : ℝ} (hr : 0 < r) (hh : Integrable h (TauCeti.Probability.uniformBallMeasure θ r)) :
    ∫ x, h x ∂TauCeti.Probability.uniformBallMeasure θ r =
      ((Module.finrank ℝ E : ℝ) / r ^ Module.finrank ℝ E) *
        ∫ s in Ioo (0 : ℝ) r, s ^ (Module.finrank ℝ E - 1) *
          ∫ u : sphere (0 : E) 1, h (θ + s • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hvol_eq : (volume : Measure E).real (ball (0 : E) r) =
      (r ^ d / d) * (volume : Measure E).toSphere.real univ := by
    rw [← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ, integral_Ioo_pow_finrank_sub_one hr]
  have hh_map : Integrable h ((TauCeti.Probability.uniformBallMeasure (0 : E) r).map (θ + ·)) := by
    rwa [← TauCeti.Probability.uniformBallMeasure_eq_map_const_add θ r]
  have hshift : Integrable (fun y ↦ h (θ + y)) (TauCeti.Probability.uniformBallMeasure 0 r) :=
    (integrable_map_measure hh_map.1 (by fun_prop)).mp hh_map
  have hball_int : IntegrableOn (fun y ↦ h (θ + y)) (ball (0 : E) r) volume := by
    rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero hr.ne', ProbabilityTheory.cond,
      integrable_smul_measure (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)
        (ENNReal.inv_ne_top.mpr (measure_ball_pos volume 0 hr).ne')] at hshift
    exact hshift
  rw [TauCeti.Probability.uniformBallMeasure_eq_map_const_add θ r,
    integral_map (by fun_prop) hh_map.1, TauCeti.Probability.uniformBallMeasure_of_ne_zero hr.ne',
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hball_int]
  have hsph_pos : (volume : Measure E).toSphere.real univ ≠ 0 := by
    have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_ne_zero
  have hinner : ∀ s ∈ Ioo (0 : ℝ) r,
      s ^ (d - 1) • ∫ u : sphere (0 : E) 1, h (θ + s • (u : E)) ∂(volume : Measure E).toSphere =
        (volume : Measure E).toSphere.real univ * (s ^ (d - 1) *
          ∫ u : sphere (0 : E) 1, h (θ + s • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E) := by
    intro s _
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      Measure.real, smul_eq_mul, smul_eq_mul]
    rw [Measure.real] at hsph_pos
    field_simp [hsph_pos]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul, ← Measure.real, hvol_eq]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_ne : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
  field_simp [hsph_pos, hd_ne, hr_ne]

/-- **Monotonicity of spherical means for superharmonic functions**: if `g` is `C²` with
`Δ g ≤ 0` everywhere on a nontrivial space `E`, then
`r ↦ ∫ u, g (θ + r • u) ∂uniformSphereMeasure E` is antitone on `[0, ∞)`. -/
theorem sphereAverage_antitoneOn_of_laplacian_nonpos [Nontrivial E] {g : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hΔ : ∀ x, Δ g x ≤ 0) (θ : E) :
    AntitoneOn
      (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, g (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E) (Ici 0) := by
  set d := Module.finrank ℝ E
  set M : ℝ → ℝ := fun r ↦ TauCeti.sphericalMean g r θ
  have hM : ContDiff ℝ 2 M :=
    (TauCeti.contDiff_sphericalMean hg).comp (contDiff_id.prodMk (contDiff_const (c := θ)))
  set G : ℝ → ℝ := fun s ↦ s ^ (d - 1) * deriv M s
  have hG_deriv : ∀ s, HasDerivAt G (s ^ (d - 1) * TauCeti.sphericalMean (Δ g) s θ) s :=
    fun s ↦ by simpa [G, M, smul_eq_mul] using TauCeti.hasDerivAt_pow_mul_deriv_sphericalMean hg θ s
  have hG_anti : AntitoneOn G (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ fun s hs ↦ ?_
    · exact ((continuous_pow (d - 1)).mul (hM.continuous_deriv (by norm_num))).continuousOn
    · exact fun s _ ↦ (hG_deriv s).differentiableAt.differentiableWithinAt
    · rw [(hG_deriv s).deriv]
      have hs0 : 0 ≤ s := (interior_Ici (a := (0 : ℝ)) ▸ hs).le
      have hsph_le : TauCeti.sphericalMean (Δ g) s θ ≤ 0 := by
        rw [TauCeti.sphericalMean_eq_integral, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_nonpos fun u ↦ hΔ _)
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs0 _) hsph_le
  have hG0 : G 0 = 0 := by
    rcases eq_or_ne (d - 1) 0 with hd0 | hd0
    · have hM0 : deriv M 0 = 0 :=
        TauCeti.deriv_sphericalMean_zero (hM.differentiable (by norm_num) 0)
      simp [G, hd0, hM0]
    · simp [G, zero_pow hd0]
  have hM_anti : AntitoneOn M (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hM.continuous.continuousOn
      (hM.differentiable (by norm_num)).differentiableOn fun r hr ↦ ?_
    have hr_pos : 0 < r := by simpa [interior_Ici] using hr
    have hGr : G r ≤ 0 := hG0 ▸ hG_anti (mem_Ici.mpr le_rfl) hr_pos.le hr_pos.le
    exact nonpos_of_mul_nonpos_right hGr (pow_pos hr_pos (d - 1))
  intro r₁ hr₁ r₂ hr₂ hrle
  dsimp only
  rw [integral_uniformSphereMeasure_eq_sphericalMean,
    integral_uniformSphereMeasure_eq_sphericalMean]
  exact hM_anti hr₁ hr₂ hrle

/-- **Superharmonic sphere-to-ball inequality** (``): for `g` of class `C²` with
`Δ g ≤ 0` on a nontrivial space `E` and `r > 0`, the average of `g` over the sphere of radius `r`
about `θ` is at most the average of `g` over the ball of radius `r` about `θ`. -/
theorem sphereAverage_le_ballAverage_of_laplacian_nonpos [Nontrivial E] {g : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hΔ : ∀ x, Δ g x ≤ 0) (θ : E) {r : ℝ} (hr : 0 < r) :
    ∫ u : sphere (0 : E) 1, g (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E ≤
      ∫ x, g x ∂TauCeti.Probability.uniformBallMeasure θ r := by
  set d := Module.finrank ℝ E
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [integral_uniformBallMeasure_eq_integral_Ioo hr
    (integrable_uniformBallMeasure_of_continuous hg.continuous θ r)]
  set M : ℝ → ℝ := fun s ↦
    ∫ u : sphere (0 : E) 1, g (θ + s • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E
  have hM_anti := sphereAverage_antitoneOn_of_laplacian_nonpos hg hΔ θ
  have hM_cont : Continuous M := by
    have heq_sm : M = fun s ↦ TauCeti.sphericalMean g s θ :=
      funext fun s ↦ integral_uniformSphereMeasure_eq_sphericalMean g θ s
    rw [heq_sm]
    exact ((TauCeti.contDiff_sphericalMean hg).comp
      (contDiff_id.prodMk (contDiff_const (c := θ)))).continuous
  have hi1 : IntegrableOn (fun s : ℝ ↦ s ^ (d - 1) * M r) (Ioo 0 r) :=
    ((continuous_pow (d - 1)).mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun s : ℝ ↦ s ^ (d - 1) * M s) (Ioo 0 r) :=
    ((continuous_pow (d - 1)).mul hM_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono : ∫ s in Ioo (0 : ℝ) r, s ^ (d - 1) * M r ≤
      ∫ s in Ioo (0 : ℝ) r, s ^ (d - 1) * M s :=
    setIntegral_mono_on hi1 hi2 measurableSet_Ioo fun s hs ↦
      mul_le_mul_of_nonneg_left (hM_anti hs.1.le hr.le hs.2.le) (pow_nonneg hs.1.le _)
  rw [integral_mul_const, integral_Ioo_pow_finrank_sub_one hr] at hmono
  calc M r = ((d : ℝ) / r ^ d) * ((r ^ d / d) * M r) := by
        field_simp [hd.ne', pow_ne_zero d hr.ne']
    _ ≤ ((d : ℝ) / r ^ d) * ∫ s in Ioo (0 : ℝ) r, s ^ (d - 1) * M s :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- A `C³` function satisfying the spherical mean inequality `𝔼[f(x + rU)] ≤ f(x)` for all
`x` and `r > 0` has nonpositive Laplacian everywhere. -/
private lemma laplacian_nonpos_of_contDiff_sphericalMean_le [Nontrivial E] {f : E → ℝ}
    (hf : ContDiff ℝ (3 : ℕ∞) f)
    (hsup : ∀ (x : E) {r : ℝ}, 0 < r →
      ∫ u : sphere (0 : E) 1, f (x + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E ≤ f x)
    (x : E) : Δ f x ≤ 0 := by
  by_contra! hpos
  have hf2 : ContDiff ℝ (2 : ℕ∞) f := hf.of_le (by norm_num)
  have hΔ_cd : ContDiff ℝ (0 : ℕ∞) (Δ f) := hf.laplacian (m := (0 : ℕ∞)) (by norm_num)
  set L : ℝ → ℝ := fun s ↦ TauCeti.sphericalMean (Δ f) s x
  have hL_cont : Continuous L :=
    ((TauCeti.contDiff_sphericalMean hΔ_cd).comp
      (contDiff_id.prodMk (contDiff_const (c := x)))).continuous
  have hL0 : L 0 = Δ f x := TauCeti.sphericalMean_zero_radius (Δ f) x
  obtain ⟨δ₀, hδ₀, hδ₀L⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hL_cont.tendsto 0).eventually (isOpen_Ioi.mem_nhds (hL0.symm ▸ hpos)))
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  set M : ℝ → ℝ := fun s ↦ TauCeti.sphericalMean f s x
  have hM : ContDiff ℝ (2 : ℕ∞) M :=
    (TauCeti.contDiff_sphericalMean hf2).comp (contDiff_id.prodMk (contDiff_const (c := x)))
  set d := Module.finrank ℝ E
  set G : ℝ → ℝ := fun s ↦ s ^ (d - 1) * deriv M s
  have hG_deriv : ∀ s, HasDerivAt G (s ^ (d - 1) * L s) s := fun s ↦ by
    simpa [G, M, L, smul_eq_mul] using TauCeti.hasDerivAt_pow_mul_deriv_sphericalMean hf2 x s
  have hG_mono : StrictMonoOn G (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) ?_ fun s hs ↦ ?_
    · exact ((continuous_pow (d - 1)).mul (hM.continuous_deriv (by norm_num))).continuousOn
    · rw [(hG_deriv s).deriv]
      rw [interior_Icc] at hs
      have hdist : dist s 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [hs.2, show δ = δ₀ / 2 from rfl]
      exact mul_pos (pow_pos hs.1 _) (hδ₀L s hdist)
  have hG0 : G 0 = 0 := by
    rcases eq_or_ne (d - 1) 0 with hd0 | hd0
    · have hM0 : deriv M 0 = 0 :=
        TauCeti.deriv_sphericalMean_zero (hM.differentiable (by norm_num) 0)
      simp [G, hd0, hM0]
    · simp [G, zero_pow hd0]
  have hM_mono : StrictMonoOn M (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) hM.continuous.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hGs : 0 < G s := hG0 ▸ hG_mono ⟨le_rfl, hδ.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
    exact pos_of_mul_pos_right hGs (pow_nonneg hs.1.le _)
  have hlt : f x < ∫ u : sphere (0 : E) 1, f (x + δ • (u : E))
      ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [integral_uniformSphereMeasure_eq_sphericalMean, ← TauCeti.sphericalMean_zero_radius f x]
    exact hM_mono ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ
  exact (hlt.trans_le (hsup x hδ)).false

/-- Smooth bump mollification of a continuous superharmonic function `g : E → ℝ`: produces `C²`
approximants `g_seq n` with `Δ (g_seq n) ≤ 0`, pointwise convergence `g_seq n y → g y`, and a
uniform bound on any closed ball `closedBall θ r` (`0 ≤ r`). -/
private lemma superharmonic_mollifier [Nontrivial E] {g : E → ℝ} (hg : Continuous g)
    (hsup : ∀ (x : E) {r : ℝ}, 0 < r →
      ∫ u : sphere (0 : E) 1, g (x + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E ≤ g x) :
    ∃ g_seq : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ 2 (g_seq n)) ∧
      (∀ n x, Δ (g_seq n) x ≤ 0) ∧
      (∀ y, Tendsto (fun n ↦ g_seq n y) atTop (𝓝 (g y))) ∧
      (∀ (θ : E) {r : ℝ}, 0 ≤ r → ∃ C : ℝ, ∀ n y, y ∈ closedBall θ r → ‖g_seq n y‖ ≤ C) := by
  let b : ℕ → ContDiffBump (0 : E) := fun n ↦
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [one_div_lt_one_div (by positivity) hn]
        linarith }
  let ρ : ℕ → E → ℝ := fun n ↦ (b n).normed (volume : Measure E)
  let g_seq : ℕ → E → ℝ := fun n ↦
    convolution (ρ n) g (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure E)
  have hg_cd3 : ∀ n, ContDiff ℝ (3 : ℕ∞) (g_seq n) := fun n ↦
    (b n).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (n := (3 : ℕ∞))
      (b n).contDiff_normed hg.locallyIntegrable
  refine ⟨g_seq, fun n ↦ (hg_cd3 n).of_le (by norm_num), fun n x ↦ ?_, fun y ↦ ?_, ?_⟩
  · refine laplacian_nonpos_of_contDiff_sphericalMean_le (hg_cd3 n) (fun z r hr ↦ ?_) x
    let F : sphere (0 : E) 1 → E → ℝ := fun u y ↦ ρ n y * g ((z + r • (u : E)) - y)
    have hF_cont : Continuous (Function.uncurry F) :=
      ((b n).continuous_normed.comp continuous_snd).mul
        (hg.comp ((continuous_const.add (continuous_const.smul continuous_subtype_val)).comp
          continuous_fst |>.sub continuous_snd))
    have hF_supp : HasCompactSupport (Function.uncurry F) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ.prod (isCompact_closedBall (0 : E) (b n).rOut)) fun p hp ↦ ?_
      refine ⟨mem_univ _, ?_⟩
      have hnz : ρ n p.2 ≠ 0 := fun h0 ↦ hp (by simp [F, Function.uncurry, h0])
      exact ball_subset_closedBall
        ((b n).support_normed_eq (μ := (volume : Measure E)) ▸ Function.mem_support.mpr hnz)
    have hF_int : Integrable (Function.uncurry F)
        ((TauCeti.Probability.uniformSphereMeasure E).prod (volume : Measure E)) :=
      hF_cont.integrable_of_hasCompactSupport hF_supp
    have hswap := integral_integral_swap hF_int
    have hLHS : ∫ u : sphere (0 : E) 1, g_seq n (z + r • (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E =
        ∫ u : sphere (0 : E) 1, ∫ y : E, F u y ∂volume
          ∂TauCeti.Probability.uniformSphereMeasure E := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp [g_seq, F, convolution_lsmul, smul_eq_mul]
    have hRHS : g_seq n z = ∫ y : E, ρ n y * g (z - y) ∂volume := by
      simp [g_seq, convolution_lsmul, smul_eq_mul]
    have hmono_pt : ∀ y : E,
        (∫ u : sphere (0 : E) 1, F u y
          ∂TauCeti.Probability.uniformSphereMeasure E) ≤ ρ n y * g (z - y) := by
      intro y
      have heq : (fun u : sphere (0 : E) 1 ↦ F u y) =
          fun u : sphere (0 : E) 1 ↦ ρ n y * g ((z - y) + r • (u : E)) := by
        funext u; simp [F, show (z + r • (u : E)) - y = (z - y) + r • (u : E) by abel]
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hsup (z - y) hr) ((b n).nonneg_normed y)
    have hint_rhs : Integrable (fun y : E ↦ ρ n y * g (z - y)) volume :=
      ((b n).continuous_normed.mul
        (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (b n).hasCompactSupport_normed.mul_right
    rw [hLHS, hswap, hRHS]
    exact integral_mono hF_int.integral_prod_right hint_rhs hmono_pt
  · have hrOut : Tendsto (fun n : ℕ ↦ (b n).rOut) atTop (𝓝 0) := by
      simpa [b, one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut hg y
  · intro θ r hr
    obtain ⟨C, hC⟩ := (isCompact_closedBall θ (r + 1)).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max C 0, fun n y hy ↦ ?_⟩
    have hconv : g_seq n y = ∫ z : E, ρ n z * g (y - z) ∂volume := by
      simp [g_seq, convolution_lsmul, smul_eq_mul]
    have hint_y : Integrable (fun z : E ↦ ρ n z * g (y - z)) volume :=
      ((b n).continuous_normed.mul
        (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (b n).hasCompactSupport_normed.mul_right
    have hbound : ∀ z : E, ‖ρ n z * g (y - z)‖ ≤ ρ n z * max C 0 := fun z ↦ by
      by_cases hz : z ∈ Function.support (ρ n)
      · rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at hz
        have hbn : (b n).rOut ≤ 1 := by
          dsimp only [b]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)
        have hmem : y - z ∈ closedBall θ (r + 1) := by
          rw [mem_closedBall, dist_eq_norm] at hy ⊢
          calc ‖(y - z) - θ‖ = ‖(y - θ) - z‖ := by abel_nf
            _ ≤ ‖y - θ‖ + ‖z‖ := norm_sub_le _ _
            _ ≤ r + 1 := add_le_add hy (hz.le.trans hbn)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b n).nonneg_normed z)]
        exact mul_le_mul_of_nonneg_left ((hC _ hmem).trans (le_max_left _ _))
          ((b n).nonneg_normed z)
      · rw [Function.notMem_support.mp hz, zero_mul, norm_zero, zero_mul]
    rw [hconv]
    calc ‖∫ z : E, ρ n z * g (y - z) ∂volume‖
        ≤ ∫ z : E, ‖ρ n z * g (y - z)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ z : E, ρ n z * max C 0 ∂volume :=
          integral_mono hint_y.norm ((b n).integrable_normed.mul_const _) hbound
      _ = max C 0 := by rw [integral_mul_const, (b n).integral_normed, one_mul]

/-- Dominated convergence helper for spherical averages of bounded mollifiers. -/
private lemma tendsto_sphereAverage_of_bound {g_seq : ℕ → E → ℝ} {g : E → ℝ}
    (hg_cont : ∀ n, Continuous (g_seq n)) (hg_lim : ∀ y,
      Tendsto (fun n ↦ g_seq n y) atTop (𝓝 (g y)))
    (θ : E) {r : ℝ} (hr : 0 ≤ r) {C : ℝ}
    (hC : ∀ n y, y ∈ closedBall θ r → ‖g_seq n y‖ ≤ C) :
    Tendsto
      (fun n : ℕ ↦ ∫ u : sphere (0 : E) 1, g_seq n (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E)
      atTop
      (𝓝 (∫ u : sphere (0 : E) 1, g (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) ?_ (integrable_const C) ?_ ?_
  · exact fun n ↦ ((hg_cont n).comp
      (continuous_const.add (continuous_const.smul continuous_subtype_val))).aestronglyMeasurable
  · exact fun n ↦ ae_of_all _ fun u ↦ hC n _ (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr])
  · exact ae_of_all _ fun u ↦ hg_lim _

/-- **Monotonicity of spherical means for continuous superharmonic functions**: if `g : E → ℝ` is
continuous and satisfies `𝔼[g(x + rU)] ≤ g(x)` for all `x` and `r > 0` on a nontrivial space `E`,
then `r ↦ ∫ u, g (θ + r • u) ∂uniformSphereMeasure E` is antitone on `[0, ∞)`. -/
theorem sphereAverage_antitoneOn_of_superharmonic [Nontrivial E] {g : E → ℝ} (hg : Continuous g)
    (hsup : ∀ (x : E) {r : ℝ}, 0 < r →
      ∫ u : sphere (0 : E) 1, g (x + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E ≤ g x)
    (θ : E) :
    AntitoneOn
      (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, g (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E) (Ici 0) := by
  obtain ⟨g_seq, hg_cd, hg_Δ, hg_lim, hg_bd⟩ := superharmonic_mollifier hg hsup
  intro r₁ hr₁ r₂ hr₂ hrle
  obtain ⟨C₁, hC₁⟩ := hg_bd θ hr₁
  obtain ⟨C₂, hC₂⟩ := hg_bd θ hr₂
  dsimp only
  refine le_of_tendsto_of_tendsto
    (tendsto_sphereAverage_of_bound (fun n ↦ (hg_cd n).continuous) hg_lim θ hr₂ hC₂)
    (tendsto_sphereAverage_of_bound (fun n ↦ (hg_cd n).continuous) hg_lim θ hr₁ hC₁)
    (Filter.Eventually.of_forall fun n ↦
      sphereAverage_antitoneOn_of_laplacian_nonpos (hg_cd n) (hg_Δ n) θ hr₁ hr₂ hrle)

/-- **Superharmonic sphere-to-ball inequality** (``): for a continuous superharmonic
function `g : E → ℝ` satisfying `𝔼[g(x + rU)] ≤ g(x)` for all `x` and `r > 0` on a nontrivial
space `E`, and for any `θ : E` and `r > 0`, the average of `g` over the sphere of radius `r` about
`θ` is at most the average of `g` over the ball of radius `r` about `θ`. -/
theorem sphereAverage_le_ballAverage_of_superharmonic [Nontrivial E] {g : E → ℝ} (hg : Continuous g)
    (hsup : ∀ (x : E) {r : ℝ}, 0 < r →
      ∫ u : sphere (0 : E) 1, g (x + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E ≤ g x)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    ∫ u : sphere (0 : E) 1, g (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E ≤
      ∫ x, g x ∂TauCeti.Probability.uniformBallMeasure θ r := by
  obtain ⟨g_seq, hg_cd, hg_Δ, hg_lim, hg_bd⟩ := superharmonic_mollifier hg hsup
  obtain ⟨C, hC⟩ := hg_bd θ hr.le
  have hs_sph := tendsto_sphereAverage_of_bound (fun n ↦ (hg_cd n).continuous) hg_lim θ hr.le hC
  have hs_ball : Tendsto
      (fun n : ℕ ↦ ∫ x, g_seq n x ∂TauCeti.Probability.uniformBallMeasure θ r)
      atTop (𝓝 (∫ x, g x ∂TauCeti.Probability.uniformBallMeasure θ r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) ?_ (integrable_const C) ?_ ?_
    · exact fun n ↦ (hg_cd n).continuous.aestronglyMeasurable
    · exact fun n ↦ (TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure θ r).mono fun x hx ↦
        hC n x hx
    · exact ae_of_all _ fun x ↦ hg_lim x
  exact le_of_tendsto_of_tendsto hs_sph hs_ball (Filter.Eventually.of_forall fun n ↦
    sphereAverage_le_ballAverage_of_laplacian_nonpos (hg_cd n) (hg_Δ n) θ hr)

/-- Every singleton on the unit sphere has `uniformSphereMeasure` zero when `dim_ℝ E ≥ 2`. -/
private lemma uniformSphereMeasure_singleton_eq_zero (hd : 2 ≤ Module.finrank ℝ E)
    (u₀ : sphere (0 : E) 1) :
    TauCeti.Probability.uniformSphereMeasure E {u₀} = 0 := by
  have hsub : ({u₀} : Set (sphere (0 : E) 1)) ⊆
      (fun u : sphere (0 : E) 1 ↦ ⟪(u₀ : E), (u : E)⟫_ℝ) ⁻¹' {1} := by
    intro u hu
    rw [mem_singleton_iff] at hu
    rw [hu]
    simp [norm_eq_of_mem_sphere u₀]
  have hm : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪(u₀ : E), (u : E)⟫_ℝ) := by fun_prop
  have hle : TauCeti.Probability.uniformSphereMeasure E {u₀} ≤
      ((TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪(u₀ : E), (u : E)⟫_ℝ)) {1} := by
    rw [Measure.map_apply hm (measurableSet_singleton 1)]
    exact measure_mono hsub
  rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd (u₀ : E),
    norm_eq_of_mem_sphere u₀] at hle
  have hm2 : Measurable (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) := by fun_prop
  rw [Measure.map_apply hm2 (measurableSet_singleton 1)] at hle
  have hpre : (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) ⁻¹' {1} = {1} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, one_mul]
    constructor <;> intro hx <;> linarith
  rw [hpre] at hle
  have hzero : betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
      (((Module.finrank ℝ E : ℝ) - 1) / 2) {1} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure
      (((Module.finrank ℝ E : ℝ) - 1) / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)] with x hx
    intro h1
    rw [mem_singleton_iff] at h1
    exact (by simp : (1 : ℝ) ∉ Ioo (0 : ℝ) 1) (h1 ▸ hx)
  rw [hzero] at hle
  exact le_antisymm hle bot_le

/-- On a sphere of positive radius in dimension `dim_ℝ E ≥ 2`, `θ + r • u ≠ 0` holds almost
surely with respect to `uniformSphereMeasure E`. -/
private lemma ae_add_smul_ne_zero_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ u : sphere (0 : E) 1 ∂TauCeti.Probability.uniformSphereMeasure E, θ + r • (u : E) ≠ 0 := by
  by_cases hmem : (-r⁻¹) • θ ∈ sphere (0 : E) 1
  · let u₀ : sphere (0 : E) 1 := ⟨(-r⁻¹) • θ, hmem⟩
    have hcompl : {u : sphere (0 : E) 1 | θ + r • (u : E) = 0} ⊆ {u₀} := by
      intro u hu
      rw [mem_ofPred_eq] at hu
      apply Subtype.ext
      calc (u : E) = r⁻¹ • (r • (u : E)) := by rw [inv_smul_smul₀ hr.ne']
        _ = (-r⁻¹) • θ := by rw [eq_neg_of_add_eq_zero_right hu, smul_neg, neg_smul]
    exact ae_iff.mpr (by
      simpa [Classical.not_not] using
        measure_mono_null hcompl (uniformSphereMeasure_singleton_eq_zero hd u₀))
  · refine ae_of_all _ fun u hu ↦ hmem ?_
    have hu_eq : (-r⁻¹) • θ = (u : E) := by
      calc (-r⁻¹) • θ = r⁻¹ • (-θ) := by rw [smul_neg, neg_smul]
        _ = r⁻¹ • (r • (u : E)) := by rw [eq_neg_of_add_eq_zero_right hu]
        _ = (u : E) := inv_smul_smul₀ hr.ne' _
    rw [hu_eq]; exact u.2

/-- **Spherical integrability of the inverse squared norm**: when `dim_ℝ E ≥ 4`, for every
center `θ : E` and radius `r > 0`, `u ↦ (‖θ + r • u‖ ^ 2)⁻¹` is integrable with respect to
`uniformSphereMeasure E`. -/
theorem integrable_inv_norm_sq_uniformSphereMeasure (hd : 4 ≤ Module.finrank ℝ E)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E) 1 ↦ (‖θ + r • (u : E)‖ ^ 2)⁻¹)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  by_cases hnr : ‖θ‖ = r
  · have hd2 : 2 ≤ Module.finrank ℝ E := by omega
    have heq : (fun u : sphere (0 : E) 1 ↦ (‖θ + r • (u : E)‖ ^ 2)⁻¹) =
        (fun t : ℝ ↦ (2 * r * (r + t))⁻¹) ∘
          (fun u : sphere (0 : E) 1 ↦ ⟪θ, (u : E)⟫_ℝ) := by
      funext u
      simp only [Function.comp_apply]
      have hsq : ‖θ + r • (u : E)‖ ^ 2 = 2 * r * (r + ⟪θ, (u : E)⟫_ℝ) := by
        rw [norm_add_sq_real, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg hr.le, hnr, inner_smul_right]
        ring
      rw [hsq]
    have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ (2 * r * (r + t))⁻¹)
        ((TauCeti.Probability.uniformSphereMeasure E).map
          (fun u : sphere (0 : E) 1 ↦ ⟪θ, (u : E)⟫_ℝ)) :=
      (by fun_prop : Measurable fun t : ℝ ↦ (2 * r * (r + t))⁻¹).aestronglyMeasurable
    have hg_meas : AEMeasurable (fun u : sphere (0 : E) 1 ↦ ⟪θ, (u : E)⟫_ℝ)
        (TauCeti.Probability.uniformSphereMeasure E) := by fun_prop
    rw [heq]
    change Integrable ((fun t : ℝ ↦ (2 * r * (r + t))⁻¹) ∘
      fun u : sphere (0 : E) 1 ↦ ⟪θ, (u : E)⟫_ℝ) (TauCeti.Probability.uniformSphereMeasure E)
    refine (integrable_map_measure hf_meas hg_meas).mp ?_
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd2 θ, hnr]
    set a : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 2
    have ha : 0 < a := by
      have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
      dsimp [a]; linarith
    have hm_aff : AEMeasurable (fun x : ℝ ↦ r * (-1 + 2 * x)) (betaMeasure a a) := by fun_prop
    have hf_meas2 : AEStronglyMeasurable (fun t : ℝ ↦ (2 * r * (r + t))⁻¹)
        ((betaMeasure a a).map (fun x : ℝ ↦ r * (-1 + 2 * x))) :=
      (by fun_prop : Measurable fun t : ℝ ↦ (2 * r * (r + t))⁻¹).aestronglyMeasurable
    refine (integrable_map_measure hf_meas2 hm_aff).mpr ?_
    have hcomp : ((fun t : ℝ ↦ (2 * r * (r + t))⁻¹) ∘ fun x : ℝ ↦ r * (-1 + 2 * x)) =
        fun x : ℝ ↦ (4 * r ^ 2)⁻¹ * (x ^ (-1 : ℝ) * (1 - x) ^ (0 : ℝ)) := by
      funext x
      simp only [Function.comp_apply]
      rw [Real.rpow_neg_one, Real.rpow_zero, mul_one,
        show 2 * r * (r + r * (-1 + 2 * x)) = (4 * r ^ 2) * x by ring, mul_inv]
    rw [hcomp]
    refine Integrable.const_mul ?_ (4 * r ^ 2)⁻¹
    rw [TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha ha]
    have hd3 : (3 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 3 < Module.finrank ℝ E)
    dsimp [a]; constructor <;> linarith
  · set δ : ℝ := |‖θ‖ - r|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hnr)
    have hbound : ∀ u : sphere (0 : E) 1, ‖(‖θ + r • (u : E)‖ ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ := by
      intro u
      have hru : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have hlow : δ ≤ ‖θ + r • (u : E)‖ := by
        have ht1 : ‖θ‖ - r ≤ ‖θ + r • (u : E)‖ := by
          have hs := norm_sub_norm_le θ (-r • (u : E))
          rw [neg_smul, norm_neg, hru, show θ - -(r • (u : E)) = θ + r • (u : E) by simp] at hs
          exact hs
        have ht2 : -(‖θ‖ - r) ≤ ‖θ + r • (u : E)‖ := by
          have hs := norm_sub_norm_le (r • (u : E)) (-θ)
          rw [hru, norm_neg, show r • (u : E) - -θ = θ + r • (u : E) by
            rw [sub_neg_eq_add, add_comm]] at hs
          linarith
        exact abs_le.mpr ⟨by linarith, ht1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hlow 2)
    refine Integrable.of_bound ?_ (δ ^ 2)⁻¹ (ae_of_all _ hbound)
    exact ((by fun_prop : Measurable fun u : sphere (0 : E) 1 ↦
      (‖θ + r • (u : E)‖ ^ 2)⁻¹).aestronglyMeasurable)

/-- **Ball integrability of the inverse squared norm**: when `dim_ℝ E ≥ 3`, for every
center `θ : E` and radius `r > 0`, `x ↦ (‖x‖ ^ 2)⁻¹` is integrable with respect to
`uniformBallMeasure θ r`. -/
theorem integrable_inv_norm_sq_uniformBallMeasure (hd : 3 ≤ Module.finrank ℝ E)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (TauCeti.Probability.uniformBallMeasure θ r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hs : -(Module.finrank ℝ E : ℝ) < -2 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  have hint := TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := (volume : Measure E))
    hs (R := ‖θ‖ + r)
  have hsub : ball θ r ⊆ ball (0 : E) (‖θ‖ + r) := fun x hx ↦ by
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - θ) + θ‖ := by abel_nf
      _ ≤ ‖x - θ‖ + ‖θ‖ := norm_add_le _ _
      _ < r + ‖θ‖ := by linarith
      _ = ‖θ‖ + r := add_comm _ _
  have hball : IntegrableOn (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (ball θ r) volume := by
    refine (hint.mono_set hsub).congr_fun (fun x _ ↦ ?_) measurableSet_ball
    rw [← Real.rpow_two, ← Real.rpow_neg (norm_nonneg x)]
  rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero hr.ne', ProbabilityTheory.cond]
  exact hball.smul_measure (ENNReal.inv_ne_top.mpr (measure_ball_pos volume θ hr).ne')

/-- Integrability of `radialShrinkageKernel s` on a sphere of positive radius in dimension
`dim_ℝ E ≥ 4`. -/
theorem integrable_radialShrinkageKernel_uniformSphereMeasure (hd : 4 ≤ Module.finrank ℝ E)
    {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Ioi 0)) (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E) 1 ↦ radialShrinkageKernel s (θ + r • (u : E)))
      (TauCeti.Probability.uniformSphereMeasure E) := by
  refine (integrable_inv_norm_sq_uniformSphereMeasure hd θ hr).mono' ?_ (ae_of_all _ fun u ↦ ?_)
  · exact ((measurable_radialShrinkageKernel hs_cont).comp
      (by fun_prop : Measurable fun u : sphere (0 : E) 1 ↦ θ + r • (u : E))).aestronglyMeasurable
  · rw [Real.norm_eq_abs,
      abs_of_nonneg (radialShrinkageKernel_nonneg (fun t ht ↦ (hs_bounds t ht).1) _)]
    exact radialShrinkageKernel_le_inv_norm_sq (fun t ht ↦ (hs_bounds t ht).2) _

/-- Integrability of `radialShrinkageKernel s` on a ball of positive radius in dimension
`dim_ℝ E ≥ 3`. -/
theorem integrable_radialShrinkageKernel_uniformBallMeasure (hd : 3 ≤ Module.finrank ℝ E)
    {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Ioi 0)) (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1)
    (θ : E) {r : ℝ} (hr : 0 < r) :
    Integrable (radialShrinkageKernel s : E → ℝ) (TauCeti.Probability.uniformBallMeasure θ r) := by
  refine (integrable_inv_norm_sq_uniformBallMeasure hd θ hr).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (measurable_radialShrinkageKernel hs_cont).aestronglyMeasurable
  · rw [Real.norm_eq_abs,
      abs_of_nonneg (radialShrinkageKernel_nonneg (fun t ht ↦ (hs_bounds t ht).1) _)]
    exact radialShrinkageKernel_le_inv_norm_sq (fun t ht ↦ (hs_bounds t ht).2) _

/-- Dominated convergence of spherical averages of the regularized kernel as `ε_n → 0⁺`. -/
private lemma tendsto_sphereAverage_radialShrinkageKernel_add (hd : 4 ≤ Module.finrank ℝ E)
    {s : ℝ → ℝ} (hs_cd : ContDiffOn ℝ 2 s (Ioi 0))
    (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) (θ : E) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ∫ u : sphere (0 : E) 1,
        s (‖θ + r • (u : E)‖ ^ 2 + ((n : ℝ) + 1)⁻¹) /
          (‖θ + r • (u : E)‖ ^ 2 + ((n : ℝ) + 1)⁻¹)
        ∂TauCeti.Probability.uniformSphereMeasure E)
      atTop
      (𝓝 (∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E)) := by
  have hd2 : 2 ≤ Module.finrank ℝ E := by omega
  refine tendsto_integral_of_dominated_convergence
    (fun u : sphere (0 : E) 1 ↦ (‖θ + r • (u : E)‖ ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · intro n
    have hcont : Continuous (fun x : E ↦
        s (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) / (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) :=
      (contDiff_radialShrinkageKernel_add hs_cd
        (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))).continuous
    exact (hcont.comp (continuous_const.add (continuous_const.smul
      continuous_subtype_val))).aestronglyMeasurable
  · exact integrable_inv_norm_sq_uniformSphereMeasure hd θ hr
  · intro n
    filter_upwards [ae_add_smul_ne_zero_uniformSphereMeasure hd2 θ hr] with u hu
    exact norm_radialShrinkageKernel_add_le hs_bounds
      (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hu
  · filter_upwards [ae_add_smul_ne_zero_uniformSphereMeasure hd2 θ hr] with u hu
    exact tendsto_radialShrinkageKernel_add hs_cd.continuousOn hu

/-- Dominated convergence of ball averages of the regularized kernel as `ε_n → 0⁺`. -/
theorem tendsto_ballAverage_radialShrinkageKernel_add (hd : 3 ≤ Module.finrank ℝ E)
    {s : ℝ → ℝ} (hs_cd : ContDiffOn ℝ 2 s (Ioi 0))
    (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) (θ : E) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ∫ x : E,
        s (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) / (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)
        ∂TauCeti.Probability.uniformBallMeasure θ r)
      atTop
      (𝓝 (∫ x : E, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hae_ne : ∀ᵐ x : E ∂TauCeti.Probability.uniformBallMeasure θ r, x ≠ 0 := by
    have h0 : TauCeti.Probability.uniformBallMeasure θ r {0} = 0 :=
      (TauCeti.Probability.uniformBallMeasure_absolutelyContinuous hr.ne') (measure_singleton 0)
    exact ae_iff.mpr (by simpa [Classical.not_not] using h0)
  refine tendsto_integral_of_dominated_convergence (fun x : E ↦ (‖x‖ ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · intro n
    have hcont : Continuous (fun x : E ↦
        s (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) / (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) :=
      (contDiff_radialShrinkageKernel_add hs_cd
        (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))).continuous
    exact hcont.aestronglyMeasurable
  · exact integrable_inv_norm_sq_uniformBallMeasure hd θ hr
  · intro n
    filter_upwards [hae_ne] with x hx
    exact norm_radialShrinkageKernel_add_le hs_bounds
      (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hx
  · filter_upwards [hae_ne] with x hx
    exact tendsto_radialShrinkageKernel_add hs_cd.continuousOn hx

/-- Dominated convergence of spherical averages along a bounded approximating sequence
`s_seq n → s` on `(0, ∞)`. -/
theorem tendsto_sphereAverage_radialShrinkageKernel (hd : 4 ≤ Module.finrank ℝ E)
    {s_seq : ℕ → ℝ → ℝ} {s : ℝ → ℝ} (hs_cont_seq : ∀ n, ContinuousOn (s_seq n) (Ioi 0))
    (hs_bounds_seq : ∀ n t, 0 ≤ t → 0 ≤ s_seq n t ∧ s_seq n t ≤ 1)
    (hs_lim : ∀ t > 0, Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s t))) (θ : E) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ∫ u : sphere (0 : E) 1,
        radialShrinkageKernel (s_seq n) (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E)
      atTop
      (𝓝 (∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E)) := by
  have hd2 : 2 ≤ Module.finrank ℝ E := by omega
  refine tendsto_integral_of_dominated_convergence
    (fun u : sphere (0 : E) 1 ↦ (‖θ + r • (u : E)‖ ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · intro n
    exact ((measurable_radialShrinkageKernel (hs_cont_seq n)).comp
      (by fun_prop : Measurable fun u : sphere (0 : E) 1 ↦ θ + r • (u : E))).aestronglyMeasurable
  · exact integrable_inv_norm_sq_uniformSphereMeasure hd θ hr
  · intro n
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_of_nonneg (radialShrinkageKernel_nonneg (hs_bounds_seq n · · |>.1) _)]
    exact radialShrinkageKernel_le_inv_norm_sq (hs_bounds_seq n · · |>.2) _
  · filter_upwards [ae_add_smul_ne_zero_uniformSphereMeasure hd2 θ hr] with u hu
    have hsq : 0 < ‖θ + r • (u : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    simpa only [radialShrinkageKernel_def] using (hs_lim _ hsq).div_const _

/-- Dominated convergence of ball averages along a bounded approximating sequence `s_seq n → s`
on `(0, ∞)`. -/
theorem tendsto_ballAverage_radialShrinkageKernel (hd : 3 ≤ Module.finrank ℝ E)
    {s_seq : ℕ → ℝ → ℝ} {s : ℝ → ℝ} (hs_cont_seq : ∀ n, ContinuousOn (s_seq n) (Ioi 0))
    (hs_bounds_seq : ∀ n t, 0 ≤ t → 0 ≤ s_seq n t ∧ s_seq n t ≤ 1)
    (hs_lim : ∀ t > 0, Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s t))) (θ : E) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ∫ x : E,
        radialShrinkageKernel (s_seq n) x ∂TauCeti.Probability.uniformBallMeasure θ r)
      atTop
      (𝓝 (∫ x : E, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hae_ne : ∀ᵐ x : E ∂TauCeti.Probability.uniformBallMeasure θ r, x ≠ 0 := by
    have h0 : TauCeti.Probability.uniformBallMeasure θ r {0} = 0 :=
      (TauCeti.Probability.uniformBallMeasure_absolutelyContinuous hr.ne') (measure_singleton 0)
    exact ae_iff.mpr (by simpa [Classical.not_not] using h0)
  refine tendsto_integral_of_dominated_convergence (fun x : E ↦ (‖x‖ ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · intro n
    exact (measurable_radialShrinkageKernel (hs_cont_seq n)).aestronglyMeasurable
  · exact integrable_inv_norm_sq_uniformBallMeasure hd θ hr
  · intro n
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (radialShrinkageKernel_nonneg (hs_bounds_seq n · · |>.1) _)]
    exact radialShrinkageKernel_le_inv_norm_sq (hs_bounds_seq n · · |>.2) _
  · filter_upwards [hae_ne] with x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    simpa only [radialShrinkageKernel_def] using (hs_lim _ hsq).div_const _

/-- `C²` version of spherical mean monotonicity for `radialShrinkageKernel`. -/
private lemma sphereAverage_radialShrinkageKernel_antitoneOn_of_contDiff
    (hd : 4 ≤ Module.finrank ℝ E) {s : ℝ → ℝ} (hs_cd : ContDiffOn ℝ 2 s (Ioi 0))
    (hs_conc : ConcaveOn ℝ (Ici 0) s) (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) (θ : E) :
    AntitoneOn
      (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E) (Ioi 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  intro r₁ hr₁ r₂ hr₂ hrle
  have hr₁' : (0 : ℝ) < r₁ := mem_Ioi.mp hr₁
  have hr₂' : (0 : ℝ) < r₂ := mem_Ioi.mp hr₂
  have h1 := tendsto_sphereAverage_radialShrinkageKernel_add hd hs_cd hs_bounds θ hr₁'
  have h2 := tendsto_sphereAverage_radialShrinkageKernel_add hd hs_cd hs_bounds θ hr₂'
  dsimp only
  refine le_of_tendsto_of_tendsto h2 h1 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hanti := sphereAverage_antitoneOn_of_laplacian_nonpos
    (contDiff_radialShrinkageKernel_add hs_cd hε)
    (laplacian_radialShrinkageKernel_add_nonpos hd hs_cd hs_conc (hs_bounds 0 le_rfl).1 hε) θ
  exact hanti hr₁'.le hr₂'.le hrle

/-- `C²` version of the sphere-to-ball inequality for `radialShrinkageKernel`. -/
private lemma sphereAverage_radialShrinkageKernel_le_ballAverage_of_contDiff
    (hd : 4 ≤ Module.finrank ℝ E) {s : ℝ → ℝ} (hs_cd : ContDiffOn ℝ 2 s (Ioi 0))
    (hs_conc : ConcaveOn ℝ (Ici 0) s) (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) (θ : E)
    {r : ℝ} (hr : 0 < r) :
    ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      ∫ x, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hs_sph := tendsto_sphereAverage_radialShrinkageKernel_add hd hs_cd hs_bounds θ hr
  have hs_ball := tendsto_ballAverage_radialShrinkageKernel_add (by omega) hs_cd hs_bounds θ hr
  refine le_of_tendsto_of_tendsto hs_sph hs_ball (Filter.Eventually.of_forall fun n ↦ ?_)
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  exact sphereAverage_le_ballAverage_of_laplacian_nonpos
    (contDiff_radialShrinkageKernel_add hs_cd hε)
    (laplacian_radialShrinkageKernel_add_nonpos hd hs_cd hs_conc (hs_bounds 0 le_rfl).1 hε) θ hr

/-- **Spherical mean monotonicity for `radialShrinkageKernel`**: in dimension `dim_ℝ E ≥ 4`, when
`s` is concave on `[0, ∞)` and `0 ≤ s t ≤ 1` on `[0, ∞)`, the spherical average of
`radialShrinkageKernel s` around `θ` is antitone on `(0, ∞)`. -/
theorem sphereAverage_radialShrinkageKernel_antitoneOn (hd : 4 ≤ Module.finrank ℝ E)
    {s : ℝ → ℝ} (hs_conc : ConcaveOn ℝ (Ici 0) s)
    (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) (θ : E) :
    AntitoneOn
      (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E) (Ioi 0) := by
  have hs_cont : ContinuousOn s (Ioi 0) :=
    (hs_conc.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).continuousOn isOpen_Ioi
  obtain ⟨s_seq, hs_cd, hs_b, _, hs_c, hs_lim⟩ :=
    exists_smooth_baranchik_approx hs_cont hs_bounds
  intro r₁ hr₁ r₂ hr₂ hrle
  have hr₁' : (0 : ℝ) < r₁ := mem_Ioi.mp hr₁
  have hr₂' : (0 : ℝ) < r₂ := mem_Ioi.mp hr₂
  have h1 := tendsto_sphereAverage_radialShrinkageKernel hd
    (fun n ↦ (hs_cd n).continuous.continuousOn) hs_b hs_lim θ hr₁'
  have h2 := tendsto_sphereAverage_radialShrinkageKernel hd
    (fun n ↦ (hs_cd n).continuous.continuousOn) hs_b hs_lim θ hr₂'
  dsimp only
  refine le_of_tendsto_of_tendsto h2 h1 (Filter.Eventually.of_forall fun n ↦ ?_)
  exact sphereAverage_radialShrinkageKernel_antitoneOn_of_contDiff hd (hs_cd n).contDiffOn
    (hs_c hs_conc n) (hs_b n) θ hr₁ hr₂ hrle

/-- **Sphere-to-ball inequality for `radialShrinkageKernel`** (``): in dimension
`dim_ℝ E ≥ 4`, when `s` is concave on `[0, ∞)` and `0 ≤ s t ≤ 1` on `[0, ∞)`, the spherical
average of `radialShrinkageKernel s` at radius `r > 0` around `θ` is at most its uniform ball
average over `ball θ r`. -/
theorem sphereAverage_radialShrinkageKernel_le_ballAverage (hd : 4 ≤ Module.finrank ℝ E)
    {s : ℝ → ℝ} (hs_conc : ConcaveOn ℝ (Ici 0) s)
    (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) (θ : E) {r : ℝ} (hr : 0 < r) :
    ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      ∫ x, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r := by
  have hs_cont : ContinuousOn s (Ioi 0) :=
    (hs_conc.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).continuousOn isOpen_Ioi
  obtain ⟨s_seq, hs_cd, hs_b, _, hs_c, hs_lim⟩ :=
    exists_smooth_baranchik_approx hs_cont hs_bounds
  have hs_sph := tendsto_sphereAverage_radialShrinkageKernel hd
    (fun n ↦ (hs_cd n).continuous.continuousOn) hs_b hs_lim θ hr
  have hs_ball := tendsto_ballAverage_radialShrinkageKernel (by omega)
    (fun n ↦ (hs_cd n).continuous.continuousOn) hs_b hs_lim θ hr
  refine le_of_tendsto_of_tendsto hs_sph hs_ball (Filter.Eventually.of_forall fun n ↦ ?_)
  exact sphereAverage_radialShrinkageKernel_le_ballAverage_of_contDiff hd (hs_cd n).contDiffOn
    (hs_c hs_conc n) (hs_b n) θ hr

end SuperharmonicMeanValue

end Papers.arxiv_2102_13083
