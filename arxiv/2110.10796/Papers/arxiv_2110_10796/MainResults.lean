module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.Probability.Cdf.LatticeOscillation
public import PaperLib.Probability.GaussianConvolution.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_10796.Counting
public import Papers.arxiv_2110_10796.DensityDecay
public import Papers.arxiv_2110_10796.MomentSeries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.arxiv_2110_10796.AlmostPeriodicity
import Papers.arxiv_2110_10796.CharFunction
import Papers.arxiv_2110_10796.PowerMoments

/-!
# Limiting Value Distribution and Integral Moments for Cygan–Korányi Balls (Theorems 1 & 2)

Proves Section 6 (``–``, lines 1771–1950) and the main results stated
in Section 1.2 (`Theorem 1`, ``–``, lines 215–235; moment remark,
lines 239–247; and `Theorem 2`, ``–``, lines 252–270) of
`arXiv:2110.10796v1`:

1. **Gaussian-smoothed Fourier and Parseval identity (``–``)**:
   for every continuous compactly supported test function $\mathcal{F} \in C_c(\mathbb{R})$,
   its Gaussian convolution $\mathcal{F}_P = \mathrm{gaussianConv}\,\mathcal{F}(\cdot, P)$ ($P > 0$)
   is globally Lipschitz and admits an integrable Gaussian-damped Fourier representation. Combining
   Proposition 2 (`AlmostPeriodicity`), Proposition 3 (`CharFunction`, `DensityDecay`), Parseval's
   identity, and uniform convergence $\mathcal{F}_P \to \mathcal{F}$ as $P \downarrow 0$ establishes
   dyadic weak convergence on $C_c(\mathbb{R})$ (and in particular $C_c^\infty(\mathbb{R})$).
2. **Polynomial-growth extension (``–``) and probability density**:
   uniform dyadic power-moment bounds from Proposition 4 (`PowerMoments`) extend convergence to all
   continuous functions of polynomial growth, yielding $\mathcal{P}_1(\alpha) \ge 0$ and
   $\int_{\mathbb{R}} \mathcal{P}_1(\alpha)\,d\alpha = 1$.
3. **Piecewise-continuous upgrade (``) and Theorem 1**:
   Steklov moving-average smoothing with continuous collars around the finitely many local jump
   points sandwiches every compactly supported piecewise-continuous function pointwise between
   continuous functions with arbitrarily small $\mathcal{P}_1$-integral gap, establishing
   `` for all `ProbabilityTheory.IsPiecewiseContinuous` functions satisfying
   `ProbabilityTheory.HasPolyGrowth`.
4. **Closed-form moments and odd-moment negativity (``–``, Theorem 2)**:
   specializing Theorem 1 to $\mathcal{F}(\alpha) = \alpha^j$ (``) and matching the
   limit with Proposition 4 (``) identifies $\int_{\mathbb{R}} \alpha^j
   \mathcal{P}_1(\alpha)\,d\alpha = \mathrm{momentSeriesValue}(j)$, with vanishing first moment and
   strict negativity for all odd $j \ge 3$.

## Main declarations

* `Papers.arxiv_2110_10796.intervalIntegrable_comp_normalizedCyganError`:
  interval integrability of $\mathcal{F} \circ \widehat{\mathcal{E}}_1$ on $[a, b]$ ($0 < a \le b$)
  for piecewise-continuous $\mathcal{F}$.
* `Papers.arxiv_2110_10796.tendsto_dyadicAvg_comp_of_continuous_hasCompactSupport`,
  `Papers.arxiv_2110_10796.tendsto_dyadicAvg_comp_of_contDiff_hasCompactSupport`,
  `Papers.arxiv_2110_10796.tendsto_dyadicAvg_comp_of_continuous_hasPolyGrowth`:
  dyadic value-distribution convergence on $C_c(\mathbb{R})$, $C_c^\infty(\mathbb{R})$, and
  continuous functions of polynomial growth (``–``).
* `Papers.arxiv_2110_10796.limitingDensity_nonneg`,
  `Papers.arxiv_2110_10796.integral_limitingDensity_eq_one`:
  nonnegativity and unit total mass of $\mathcal{P}_1$.
* `Papers.arxiv_2110_10796.tendsto_dyadicAvg_comp_normalizedCyganError`,
  `Papers.arxiv_2110_10796.exists_limitingDensity_distribution`:
  **Theorem 1** (``, ``).
* `Papers.arxiv_2110_10796.tendsto_dyadicAvg_pow_eq_integral_limitingDensity`:
  Remark after Theorem 1 (`main.tex:239–247`, ``).
* `Papers.arxiv_2110_10796.integral_pow_mul_limitingDensity_eq_momentSeriesValue`,
  `Papers.arxiv_2110_10796.integral_mul_limitingDensity_eq_zero`,
  `Papers.arxiv_2110_10796.integral_pow_mul_limitingDensity_lt_zero_of_odd`:
  **Theorem 2** (``, ``, ``, ``).

## Source correspondence

Formalizes Section 1.2 (`Theorem 1`, `Remark`, `Theorem 2`, ``–``,
lines 212–270) and Section 6 (``–``, lines 1771–1950) of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff FourierTransform NNReal Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Measurability and Integrability of $\mathcal{F} \circ \widehat{\mathcal{E}}_1$ -/

private lemma exists_abs_normalizedCyganError_le_on_Icc {a b : ℝ} (ha : 0 < a) :
    ∃ M ≥ 0, ∀ x ∈ Set.Icc a b, |normalizedCyganError x| ≤ M := by
  let M : ℝ := ((cyganKoranyiCount 1 (max a b) : ℝ) +
    volume.real (cyganKoranyiUnitBall 1) * (max a b) ^ 4) / a ^ 2
  refine ⟨M, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hxm : x ≤ max a b := hx.2.trans (le_max_right a b)
  have hcount : (cyganKoranyiCount 1 x : ℝ) ≤ cyganKoranyiCount 1 (max a b) :=
    Nat.cast_le.mpr (cyganKoranyiCount_mono 1 hxm)
  have hx4 : x ^ (2 * 1 + 2) ≤ (max a b) ^ 4 := by
    simpa using pow_le_pow_left₀ hx_pos.le hxm 4
  have hx2 : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha.le hx.1 2
  have herr : |cyganKoranyiError 1 x| ≤
      (cyganKoranyiCount 1 (max a b) : ℝ) +
        volume.real (cyganKoranyiUnitBall 1) * (max a b) ^ 4 := by
    rw [cyganKoranyiError_def]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg hx_pos.le _))]
    exact add_le_add hcount (mul_le_mul_of_nonneg_left hx4 measureReal_nonneg)
  rw [normalizedCyganError_def, abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
  exact div_le_div₀ (by positivity) herr (sq_pos_of_pos ha) hx2

/-- For every piecewise-continuous function $\mathcal{F} : \mathbb{R} \to \mathbb{R}$ and every
compact positive interval $[a, b]$ ($0 < a \le b$), the composition
$x \mapsto \mathcal{F}(\widehat{\mathcal{E}}_1(x))$ is interval-integrable on $[a, b]$. -/
theorem intervalIntegrable_comp_normalizedCyganError {F : ℝ → ℝ} (hF : IsPiecewiseContinuous F)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ F (normalizedCyganError x)) volume a b := by
  obtain ⟨M, _, hM⟩ := exists_abs_normalizedCyganError_le_on_Icc (a := a) (b := b) ha
  obtain ⟨B, hB⟩ := (hF (-M) M).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hF.measurable.comp measurable_normalizedCyganError).aestronglyMeasurable (max B 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  have hxM : normalizedCyganError x ∈ Set.Icc (-M) M :=
    abs_le.mp (hM x (Set.Ioc_subset_Icc_self hx))
  exact (hB ⟨normalizedCyganError x, hxM, rfl⟩).trans (le_max_left B 0)

/-! ### 2. Gaussian Smoothing, Fourier Identity, and $C_c(\mathbb{R})$ Convergence -/

private lemma exists_bound_and_integrable_of_compactSupport {F : ℝ → ℝ} (hF : Continuous F)
    (hsupp : HasCompactSupport F) :
    (∃ B > 0, ∀ y : ℝ, |F y| ≤ B) ∧ Integrable F volume := by
  obtain ⟨R, hR_pos, hR⟩ := hsupp.isBounded.exists_pos_norm_le
  have hzero : ∀ y : ℝ, R < |y| → F y = 0 := fun y hy ↦ by
    by_contra hne
    have hmem : y ∈ tsupport F := subset_tsupport F (Function.mem_support.mpr hne)
    exact not_le.mpr hy (by simpa [Real.norm_eq_abs] using hR y hmem)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R)
    hF.continuousOn
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd : ∀ y : ℝ, |F y| ≤ B := fun y ↦ by
    by_cases hy : |y| ≤ R
    · have hy0 : |F y| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ y (abs_le.mp hy)
      exact hy0.trans (le_max_left _ _)
    · rw [hzero y (not_le.mp hy), abs_zero]; exact hB_pos.le
  have hint_ind : Integrable ((Set.Icc (-R) R).indicator fun _ : ℝ ↦ B) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine ⟨⟨B, hB_pos, hbd⟩,
    hint_ind.mono' hF.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)⟩
  rw [Real.norm_eq_abs]
  by_cases hy : |y| ≤ R
  · rw [Set.indicator_of_mem (abs_le.mp hy)]; exact hbd y
  · rw [hzero y (not_le.mp hy), abs_zero, Set.indicator_of_notMem (fun h ↦ hy (abs_le.mpr h))]

private lemma exists_lipschitz_gaussianConv {F : ℝ → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ y : ℝ, |F y| ≤ B) {P : ℝ} (hP : 0 < P) :
    ∃ L > 0, ∀ w y : ℝ, |gaussianConv F w P - gaussianConv F y P| ≤ L * |w - y| := by
  have hg : HasPolyGrowth F := hasPolyGrowth_of_bdd hB
  have hB0 : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  let M₁ : ℝ := ∫ z : ℝ, |z| ^ (1 : ℝ) ∂gaussianReal 0 1
  have hM₁_int : Integrable (fun z : ℝ ↦ |z| ^ (1 : ℝ)) (gaussianReal 0 1) :=
    integrable_abs_rpow_gaussianReal 0 1 zero_le_one
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ by positivity
  let L : ℝ := (Real.sqrt P)⁻¹ * B * M₁ + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hderiv_bd : ∀ u : ℝ,
      |deriv (fun m ↦ gaussianConv F m P) u| ≤ L := fun u ↦ by
    rw [deriv_gaussianConv_mean hF hg hP u, abs_mul, abs_of_pos (by positivity)]
    have hint_zF : Integrable (fun z : ℝ ↦ z * F (u + Real.sqrt P * z)) (gaussianReal 0 1) :=
      hg.integrable_mul_comp_affine_gaussianReal hF u (Real.sqrt P)
    have hpt : ∀ z : ℝ, ‖z * F (u + Real.sqrt P * z)‖ ≤ B * |z| ^ (1 : ℝ) := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg z)
    have hint_le : |∫ z : ℝ, z * F (u + Real.sqrt P * z) ∂gaussianReal 0 1| ≤ B * M₁ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact (integral_mono hint_zF.norm (hM₁_int.const_mul B) hpt).trans_eq
        (integral_const_mul B _)
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ (Real.sqrt P)⁻¹)
    dsimp only [L]
    linarith
  have hseg : ∀ {a b : ℝ}, a ≤ b → |gaussianConv F b P - gaussianConv F a P| ≤ L * (b - a) :=
    fun {a b} hab ↦ by
      have hf_cont : ContinuousOn (fun m ↦ gaussianConv F m P) (Set.Icc a b) :=
        fun u _ ↦ (hasDerivAt_gaussianConv_mean hF hg hP u).continuousAt.continuousWithinAt
      have hf_der : ∀ u ∈ Set.Ico a b, HasDerivWithinAt (fun m ↦ gaussianConv F m P)
          (deriv (fun m ↦ gaussianConv F m P) u) (Set.Ici u) u := fun u _ ↦ by
        have hd := hasDerivAt_gaussianConv_mean hF hg hP u
        rw [hd.deriv]
        exact hd.hasDerivWithinAt
      have h := norm_image_sub_le_of_norm_deriv_right_le_segment hf_cont hf_der
        (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hderiv_bd u) b ⟨hab, le_rfl⟩
      rwa [Real.norm_eq_abs] at h
  refine ⟨L, hL_pos, fun w y ↦ ?_⟩
  rcases le_total y w with hyw | hwy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyw)]; exact hseg hyw
  · rw [abs_sub_comm, abs_sub_comm w y, abs_of_nonneg (sub_nonneg.mpr hwy)]; exact hseg hwy

private noncomputable def dampedFourier (F : ℝ → ℝ) (P α : ℝ) : ℂ :=
  𝓕 (fun u : ℝ ↦ (F u : ℂ)) α *
    Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2)

private lemma continuous_and_integrable_dampedFourier {F : ℝ → ℝ} (hF_int : Integrable F volume)
    {P : ℝ} (hP : 0 < P) :
    Continuous (dampedFourier F P) ∧ Integrable (dampedFourier F P) volume := by
  have hF_c : Integrable (fun u : ℝ ↦ (F u : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hF_int
  have hF_lp : MemLp (fun u : ℝ ↦ (F u : ℂ)) 1 volume := memLp_one_iff_integrable.mpr hF_c
  have hcont_four : Continuous (𝓕 fun u : ℝ ↦ (F u : ℂ)) := by
    rw [← Real.fourierTransform_toLp hF_lp]
    exact (Real.Lp.fourierTransform hF_lp.toLp).continuous
  have hcont : Continuous (dampedFourier F P) :=
    hcont_four.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
  let C₀ : ℝ := ∫ u : ℝ, ‖(F u : ℂ)‖
  have hgauss : Integrable (fun α : ℝ ↦ C₀ * Real.exp (-(2 * Real.pi ^ 2 * P) * α ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi ^ 2 * P)).const_mul C₀
  refine ⟨hcont, hgauss.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun α ↦ ?_)⟩
  dsimp only [dampedFourier]
  rw [norm_mul]
  have hfour_le : ‖𝓕 (fun u : ℝ ↦ (F u : ℂ)) α‖ ≤ C₀ :=
    Real.norm_fourier_le_integral_norm (fun u : ℝ ↦ (F u : ℂ)) α
  have hexp_eq : ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2)‖ =
      Real.exp (-(2 * Real.pi ^ 2 * P) * α ^ 2) := by
    rw [show -2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2 =
      ((-(2 * Real.pi ^ 2 * P) * α ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_right hfour_le (Real.exp_pos _).le

private lemma complex_integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  Complex.ofRealLI.integral_comp_comm f

private lemma integral_exp_gaussian_eq_pdf {P : ℝ} (hP : 0 < P) (y u : ℝ) :
    ∫ α : ℝ, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((y - u : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2) =
      (gaussianPDFReal y (⟨P, hP.le⟩ : ℝ≥0) u : ℂ) := by
  let b : ℂ := ((2 * Real.pi ^ 2 * P : ℝ) : ℂ)
  let t : ℂ := ((2 * Real.pi * (y - u) : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp [b]; positivity
  have hcongr : (fun α : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((y - u : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2)) =
      fun α : ℝ ↦ Complex.exp (Complex.I * t * (α : ℂ)) * Complex.exp (-b * (α : ℂ) ^ 2) := by
    ext α; dsimp only [b, t]; congr 1 <;> (congr 1; push_cast; ring)
  rw [integral_congr_ae (Eventually.of_forall (congrFun hcongr)), fourierIntegral_gaussian hb t]
  have hdiv : (Real.pi : ℂ) / b = (((2 * Real.pi * P)⁻¹ : ℝ) : ℂ) := by
    dsimp only [b]; push_cast; field_simp [Real.pi_ne_zero, hP.ne']
  have hcpow : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = (((Real.sqrt (2 * Real.pi * P))⁻¹ : ℝ) : ℂ) := by
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ (2 * Real.pi * P)⁻¹),
      ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have harg : -t ^ 2 / (4 * b) = ((-(u - y) ^ 2 / (2 * P) : ℝ) : ℂ) := by
    dsimp only [b, t]; push_cast; field_simp [Real.pi_ne_zero, hP.ne']; ring
  rw [hcpow, harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1

private lemma gaussianConv_eq_integral_dampedFourier {F : ℝ → ℝ} (hF : Continuous F)
    (hF_int : Integrable F volume) {P : ℝ} (hP : 0 < P) (y : ℝ) :
    (gaussianConv F y P : ℂ) =
      ∫ α : ℝ, dampedFourier F P α *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ)) := by
  let H : ℝ → ℝ → ℂ := fun α u ↦ (F u : ℂ) *
    (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((y - u : ℝ) : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2))
  have hH_cont : Continuous (Function.uncurry H) := by
    refine (Complex.continuous_ofReal.comp (hF.comp continuous_snd)).mul ?_
    refine (Complex.continuous_exp.comp ?_).mul (Complex.continuous_exp.comp ?_)
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd))
    · exact continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).pow 2)
  have hgauss : Integrable (fun α : ℝ ↦ Real.exp (-(2 * Real.pi ^ 2 * P) * α ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi ^ 2 * P)
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine (hgauss.mul_prod hF_int.norm).mono' hH_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H]
    rw [norm_mul, norm_mul, Complex.norm_real]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * ((y - p.2 : ℝ) : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (p.1 : ℂ) * ((y - p.2 : ℝ) : ℂ) =
        ((2 * Real.pi * p.1 * (y - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp2 : ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (p.1 : ℂ) ^ 2)‖ =
        Real.exp (-(2 * Real.pi ^ 2 * P) * p.1 ^ 2) := by
      rw [show -2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (p.1 : ℂ) ^ 2 =
        ((-(2 * Real.pi ^ 2 * P) * p.1 ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hexp1, hexp2, one_mul, mul_comm]
  have hlhs : ∀ α : ℝ, dampedFourier F P α *
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ)) = ∫ u : ℝ, H α u := fun α ↦ by
    dsimp only [dampedFourier]
    rw [Real.fourier_real_eq_integral_exp_smul, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [H, smul_eq_mul]
    have hexp : Complex.exp (((-2 * Real.pi * u * α : ℝ) : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((y - u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (((-2 * Real.pi * u * α : ℝ) : ℂ) * Complex.I) * (F u : ℂ) *
          (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ)))
        = (F u : ℂ) * ((Complex.exp (((-2 * Real.pi * u * α : ℝ) : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ))) *
            Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (P : ℂ) * (α : ℂ) ^ 2)) := by ring
      _ = H α u := by dsimp only [H]; rw [hexp]
  have hrhs : ∫ u : ℝ, ∫ α : ℝ, H α u = (gaussianConv F y P : ℂ) := by
    have hinner : ∀ u : ℝ, ∫ α : ℝ, H α u =
        ((F u * gaussianPDFReal y (⟨P, hP.le⟩ : ℝ≥0) u : ℝ) : ℂ) := fun u ↦ by
      dsimp only [H]
      rw [integral_const_mul, integral_exp_gaussian_eq_pdf hP y u, Complex.ofReal_mul]
    rw [integral_congr_ae (Eventually.of_forall hinner), complex_integral_ofReal,
      ← gaussianConv_eq_integral_gaussianPDFReal hP F y hF]
  rw [← hrhs, ← integral_integral_swap hH_int]
  exact integral_congr_ae (Eventually.of_forall fun α ↦ (hlhs α).symm)

private lemma norm_finiteApproxCharFun_ofReal_le_one (α : ℝ) (M : ℕ) {X : ℝ} (hX : 0 < X) :
    ‖finiteApproxCharFun (α : ℂ) M X‖ ≤ 1 := by
  rw [finiteApproxCharFun_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX.le]
  have hint_le : ‖∫ x in X..(2 * X),
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℂ))‖ ≤
      1 * |2 * X - X| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    rw [← Complex.ofReal_sum, show 2 * Real.pi * Complex.I * (α : ℂ) *
      ((∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℝ) : ℂ) =
      ((2 * Real.pi * α *
        ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℝ) : ℂ) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [abs_of_nonneg (by linarith), one_mul, show 2 * X - X = X by ring] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (inv_mul_cancel₀ hX.ne')

private lemma dyadicAvg_gaussianConv_almostPeriodic_eq {F : ℝ → ℝ} (hF : Continuous F)
    (hF_int : Integrable F volume) {P : ℝ} (hP : 0 < P) (M : ℕ) {X : ℝ} (hX : 0 < X) :
    (((1 / X) * ∫ x in X..(2 * X),
        gaussianConv F
          (∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)) P : ℝ) : ℂ) =
      ∫ α : ℝ, dampedFourier F P α * finiteApproxCharFun (α : ℂ) M X := by
  obtain ⟨hg_cont, hg_int⟩ := continuous_and_integrable_dampedFourier hF_int hP
  let A : ℝ → ℝ := fun x ↦
    ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)
  have hA_cont : Continuous A :=
    continuous_finsetSum _ fun m _ ↦
      (continuous_almostPeriodicComponent m).comp (continuous_const.mul continuous_id)
  let G : ℝ → ℝ → ℂ := fun x α ↦
    dampedFourier F P α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (A x : ℂ))
  have hG_cont : Continuous (Function.uncurry G) :=
    (hg_cont.comp continuous_snd).mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (hA_cont.comp continuous_fst))))
  have h_one : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.uIoc X (2 * X))) := by
    rw [Set.uIoc_of_le (by linarith)]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Set.uIoc X (2 * X))).prod volume) := by
    refine (h_one.mul_prod hg_int.norm).mono' hG_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, G]
    rw [norm_mul, one_mul, show 2 * Real.pi * Complex.I * (p.2 : ℂ) * (A p.1 : ℂ) =
      ((2 * Real.pi * p.2 * A p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_congr fun x _ ↦
      gaussianConv_eq_integral_dampedFourier hF hF_int hP (A x),
    intervalIntegral_integral_swap hG_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
  dsimp only [G, A]
  rw [intervalIntegral.integral_const_mul, finiteApproxCharFun_def]
  push_cast
  ring

private lemma integral_dampedFourier_mul_limitingCharFun_eq {F : ℝ → ℝ} (hF : Continuous F)
    (hF_int : Integrable F volume) {P : ℝ} (hP : 0 < P) :
    ∫ α : ℝ, dampedFourier F P α * limitingCharFun (α : ℂ) =
      (((∫ y : ℝ, gaussianConv F y P * limitingDensity y) : ℝ) : ℂ) := by
  obtain ⟨hg_cont, hg_int⟩ := continuous_and_integrable_dampedFourier hF_int hP
  let K : ℝ → ℝ → ℂ := fun α y ↦
    (dampedFourier F P α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (y : ℂ))) *
      (limitingDensity y : ℂ)
  have hK_cont : Continuous (Function.uncurry K) :=
    ((hg_cont.comp continuous_fst).mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp continuous_snd)))).mul
      (Complex.continuous_ofReal.comp (contDiff_limitingDensity.continuous.comp continuous_snd))
  have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine (hg_int.norm.mul_prod integrable_limitingDensity.norm).mono'
      hK_cont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, K]
    rw [norm_mul, norm_mul, show 2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ) =
      ((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have hlhs : ∀ α : ℝ, dampedFourier F P α * limitingCharFun (α : ℂ) = ∫ y : ℝ, K α y := fun α ↦ by
    rw [limitingCharFun_eq_fourierInv_limitingDensity α, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [K, smul_eq_mul]
    rw [← mul_assoc]
    congr 1; congr 1; congr 1
    push_cast; ring
  rw [integral_congr_ae (Eventually.of_forall hlhs), integral_integral_swap hK_int,
    ← complex_integral_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [K]
  rw [integral_mul_const, ← gaussianConv_eq_integral_dampedFourier hF hF_int hP y,
    Complex.ofReal_mul]

private lemma tendsto_dyadicAvg_gaussianConv {F : ℝ → ℝ} (hF : Continuous F)
    (hsupp : HasCompactSupport F) {P : ℝ} (hP : 0 < P) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P)
      atTop (𝓝 (∫ α : ℝ, gaussianConv F α P * limitingDensity α)) := by
  obtain ⟨⟨B, hB_pos, hB⟩, hF_int⟩ := exists_bound_and_integrable_of_compactSupport hF hsupp
  obtain ⟨L, hL_pos, hLip⟩ := exists_lipschitz_gaussianConv hF hB hP
  obtain ⟨hg_cont, hg_int⟩ := continuous_and_integrable_dampedFourier hF_int hP
  let A : ℕ → ℝ → ℝ := fun M x ↦
    ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)
  have hX_lim : ∀ M : ℕ, 1 ≤ M →
      Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), gaussianConv F (A M x) P) atTop
        (𝓝 (∫ α : ℝ, dampedFourier F P α * partialCharFun (α : ℂ) M).re) := fun M hM ↦ by
    have hc_lim : Tendsto
        (fun X : ℝ ↦ ∫ α : ℝ, dampedFourier F P α * finiteApproxCharFun (α : ℂ) M X) atTop
        (𝓝 (∫ α : ℝ, dampedFourier F P α * partialCharFun (α : ℂ) M)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun α : ℝ ↦ ‖dampedFourier F P α‖)
        ?_ ?_ hg_int.norm ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
        let G : ℝ → ℝ → ℂ := fun x α ↦
          dampedFourier F P α * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (A M x : ℂ))
        have hA_cont : Continuous (A M) :=
          continuous_finsetSum _ fun m _ ↦
            (continuous_almostPeriodicComponent m).comp (continuous_const.mul continuous_id)
        have hG_cont : Continuous (Function.uncurry G) :=
          (hg_cont.comp continuous_snd).mul (Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
              (Complex.continuous_ofReal.comp (hA_cont.comp continuous_fst))))
        have h_one : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioc X (2 * X))) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hG_int : Integrable (Function.uncurry G)
            ((volume.restrict (Set.Ioc X (2 * X))).prod volume) :=
          (h_one.mul_prod hg_int.norm).mono' hG_cont.aestronglyMeasurable
            (Eventually.of_forall fun p ↦ by
              dsimp only [Function.uncurry, G]
              rw [norm_mul, one_mul, show 2 * Real.pi * Complex.I * (p.2 : ℂ) * (A M p.1 : ℂ) =
                ((2 * Real.pi * p.2 * A M p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one])
        have hmeas_int := hG_int.integral_prod_right.aestronglyMeasurable.const_mul ((X : ℂ)⁻¹)
        refine hmeas_int.congr (Eventually.of_forall fun α ↦ ?_)
        dsimp only [Function.uncurry, G]
        rw [← intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
          intervalIntegral.integral_const_mul, finiteApproxCharFun_def]
        dsimp only [A]; push_cast; ring
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
        exact Eventually.of_forall fun α ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_finiteApproxCharFun_ofReal_le_one α M hX)
      · exact Eventually.of_forall fun α ↦
          (tendsto_finiteApproxCharFun (α : ℂ) hM).const_mul (dampedFourier F P α)
    have hre := (Complex.continuous_re.tendsto _).comp hc_lim
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    dsimp only [Function.comp_def]
    rw [← dyadicAvg_gaussianConv_almostPeriodic_eq hF hF_int hP M hX, Complex.ofReal_re]
  have hM_lim : Tendsto
      (fun M : ℕ ↦ (∫ α : ℝ, dampedFourier F P α * partialCharFun (α : ℂ) M).re) atTop
      (𝓝 (∫ α : ℝ, gaussianConv F α P * limitingDensity α)) := by
    have hc_M : Tendsto (fun M : ℕ ↦ ∫ α : ℝ, dampedFourier F P α * partialCharFun (α : ℂ) M)
        atTop (𝓝 (∫ α : ℝ, dampedFourier F P α * limitingCharFun (α : ℂ))) := by
      refine tendsto_integral_of_dominated_convergence (fun α : ℝ ↦ ‖dampedFourier F P α‖)
        (fun M ↦ ?_) hg_int.norm (fun M ↦ Eventually.of_forall fun α ↦ ?_)
        (Eventually.of_forall fun α ↦ ?_)
      · have hpart_cont : Continuous (fun α : ℝ ↦ partialCharFun (α : ℂ) M) := by
          rw [show (fun α : ℝ ↦ partialCharFun (α : ℂ) M) =
            fun α : ℝ ↦ ∏ m ∈ Finset.Icc 1 M, componentCharFun m (α : ℂ) from
            funext fun α ↦ partialCharFun_def (α : ℂ) M]
          exact continuous_finsetProd _ fun m _ ↦
            (differentiable_componentCharFun m).continuous.comp Complex.continuous_ofReal
        exact (hg_cont.mul hpart_cont).aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_partialCharFun_ofReal_le_one α M)
      · have hpt := (tendstoUniformlyOn_partialCharFun (K := {(α : ℂ)})
          isCompact_singleton).tendsto_at (Set.mem_singleton (α : ℂ))
        exact hpt.const_mul (dampedFourier F P α)
    rw [integral_dampedFourier_mul_limitingCharFun_eq hF hF_int hP] at hc_M
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hc_M
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hap := Metric.tendsto_nhds.mp tendsto_limsup_dyadicAvg_sub_almostPeriodic
    (ε / (4 * L)) (by positivity)
  have hm := Metric.tendsto_nhds.mp hM_lim (ε / 3) (by positivity)
  obtain ⟨M, ⟨hM1, hM_ap⟩, hM_lim'⟩ := ((eventually_ge_atTop 1).and hap |>.and hm).exists
  rw [Real.dist_eq, sub_zero] at hM_ap
  have hls_lt : limsup (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X),
      |normalizedCyganError x - A M x|) atTop < ε / (3 * L) := by
    have hle := (le_abs_self _).trans hM_ap.le
    have hlt : ε / (4 * L) < ε / (3 * L) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hev_err : ∀ᶠ X : ℝ in atTop,
      (1 / X) * ∫ x in X..(2 * X), |normalizedCyganError x - A M x| < ε / (3 * L) :=
    eventually_lt_of_limsup_lt hls_lt (isBoundedUnder_dyadicAvg_sub_almostPeriodic M)
  have hev_X := Metric.tendsto_nhds.mp (hX_lim M hM1) (ε / 3) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_err, hev_X] with X hX he_X hX_M
  have hg_cont : Continuous (fun y : ℝ ↦ gaussianConv F y P) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianConv_mean hF (hasPolyGrowth_of_bdd hB) hP y).continuousAt
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ gaussianConv F (normalizedCyganError x) P)
      volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError
      (IsPiecewiseContinuous.of_continuous hg_cont) hX (by linarith)
  have hA_cont : Continuous (A M) :=
    continuous_finsetSum _ fun m _ ↦
      (continuous_almostPeriodicComponent m).comp (continuous_const.mul continuous_id)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ gaussianConv F (A M x) P) volume X (2 * X) :=
    (hg_cont.comp hA_cont).intervalIntegrable X (2 * X)
  have hint_diff : IntervalIntegrable (fun x : ℝ ↦ |normalizedCyganError x - A M x|)
      volume X (2 * X) := by
    have hE : IntervalIntegrable normalizedCyganError volume X (2 * X) := by
      simpa using intervalIntegrable_pow_normalizedCyganError hX (by linarith) 1
    simpa [Real.norm_eq_abs] using (hE.sub (hA_cont.intervalIntegrable X (2 * X))).norm
  have hlip_avg : |((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P) -
      ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (A M x) P)| ≤
      L * ((1 / X) * ∫ x in X..(2 * X), |normalizedCyganError x - A M x|) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, abs_mul, abs_of_pos (by positivity)]
    have h1 : |∫ x in X..(2 * X), (gaussianConv F (normalizedCyganError x) P -
        gaussianConv F (A M x) P)| ≤
        ∫ x in X..(2 * X), |gaussianConv F (normalizedCyganError x) P -
          gaussianConv F (A M x) P| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun x ↦ gaussianConv F (normalizedCyganError x) P - gaussianConv F (A M x) P)
        (by linarith : X ≤ 2 * X)
    have h2 := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X)
      (by simpa [Real.norm_eq_abs] using (hint1.sub hint2).norm) (hint_diff.const_mul L)
      fun x _ ↦ hLip (normalizedCyganError x) (A M x)
    rw [intervalIntegral.integral_const_mul] at h2
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq (by ring)
  have hlip_lt : |((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P) -
      ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (A M x) P)| < ε / 3 := by
    have := mul_lt_mul_of_pos_left he_X hL_pos
    have hcancel : L * (ε / (3 * L)) = ε / 3 := by field_simp [hL_pos.ne']
    linarith
  rw [Real.dist_eq] at hX_M hM_lim' ⊢
  have htri : |((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P) -
      (∫ α : ℝ, gaussianConv F α P * limitingDensity α)| ≤
      |((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P) -
        ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (A M x) P)| +
      |((1 / X) * ∫ x in X..(2 * X), gaussianConv F (A M x) P) -
        (∫ α : ℝ, dampedFourier F P α * partialCharFun (α : ℂ) M).re| +
      |(∫ α : ℝ, dampedFourier F P α * partialCharFun (α : ℂ) M).re -
        (∫ α : ℝ, gaussianConv F α P * limitingDensity α)| := by
    have t1 := abs_sub_le
      ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P)
      ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (A M x) P)
      (∫ α : ℝ, gaussianConv F α P * limitingDensity α)
    have t2 := abs_sub_le
      ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (A M x) P)
      (∫ α : ℝ, dampedFourier F P α * partialCharFun (α : ℂ) M).re
      (∫ α : ℝ, gaussianConv F α P * limitingDensity α)
    linarith
  linarith

private lemma exists_pos_gaussianConv_unif_approx {F : ℝ → ℝ} (hF : Continuous F)
    (hsupp : HasCompactSupport F) {η : ℝ} (hη : 0 < η) :
    ∃ P > 0, ∀ y : ℝ, |gaussianConv F y P - F y| ≤ η := by
  obtain ⟨⟨B, hB_pos, hB⟩, _⟩ := exists_bound_and_integrable_of_compactSupport hF hsupp
  have hg : HasPolyGrowth F := hasPolyGrowth_of_bdd hB
  have huc : UniformContinuous F := hsupp.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (half_pos hη)
  let M₂ : ℝ := ∫ z : ℝ, |z| ^ (2 : ℝ) ∂gaussianReal 0 1
  have hM₂_int : Integrable (fun z : ℝ ↦ |z| ^ (2 : ℝ)) (gaussianReal 0 1) :=
    integrable_abs_rpow_gaussianReal 0 1 zero_le_two
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ by positivity
  let P : ℝ := δ ^ 2 * η / (4 * B * (M₂ + 1))
  have hP_pos : 0 < P := by dsimp [P]; positivity
  refine ⟨P, hP_pos, fun y ↦ ?_⟩
  have hint_phi : Integrable (fun z : ℝ ↦ F (y + Real.sqrt P * z)) (gaussianReal 0 1) :=
    hg.integrable_comp_affine_gaussianReal hF y (Real.sqrt P)
  have hsub : gaussianConv F y P - F y =
      ∫ z : ℝ, (F (y + Real.sqrt P * z) - F y) ∂gaussianReal 0 1 := by
    rw [gaussianConv_def, integral_sub hint_phi (integrable_const _)]
    simp
  rw [hsub, ← Real.norm_eq_abs]
  have hpt : ∀ z : ℝ, ‖F (y + Real.sqrt P * z) - F y‖ ≤
      η / 2 + (2 * B * P / δ ^ 2) * |z| ^ (2 : ℝ) := fun z ↦ by
    rw [Real.norm_eq_abs]
    by_cases hlt : |Real.sqrt P * z| < δ
    · have hclose : |F (y + Real.sqrt P * z) - F y| < η / 2 := by
        simpa [Real.dist_eq] using
          hδ (a := y + Real.sqrt P * z) (b := y) (by simpa [Real.dist_eq] using hlt)
      have hnn : 0 ≤ (2 * B * P / δ ^ 2) * |z| ^ (2 : ℝ) := by positivity
      linarith
    · push Not at hlt
      have hratio : 1 ≤ P * |z| ^ (2 : ℝ) / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos), Real.rpow_two, sq_abs]
        have hsq : δ ^ 2 ≤ (Real.sqrt P * z) ^ 2 := by
          rw [← sq_abs (Real.sqrt P * z)]; exact sq_le_sq' (by linarith) hlt
        rwa [mul_pow, Real.sq_sqrt hP_pos.le] at hsq
      have h2B : |F (y + Real.sqrt P * z) - F y| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [hB (y + Real.sqrt P * z), hB y])
      calc |F (y + Real.sqrt P * z) - F y|
          ≤ (2 * B) * 1 := by linarith
        _ ≤ (2 * B) * (P * |z| ^ (2 : ℝ) / δ ^ 2) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (2 * B * P / δ ^ 2) * |z| ^ (2 : ℝ) := by ring
        _ ≤ η / 2 + (2 * B * P / δ ^ 2) * |z| ^ (2 : ℝ) := by linarith
  have hdom : Integrable (fun z : ℝ ↦ η / 2 + (2 * B * P / δ ^ 2) * |z| ^ (2 : ℝ))
      (gaussianReal 0 1) :=
    (integrable_const (η / 2)).add (hM₂_int.const_mul _)
  have hint_bd : ‖∫ z : ℝ, (F (y + Real.sqrt P * z) - F y) ∂gaussianReal 0 1‖ ≤
      η / 2 + (2 * B * P / δ ^ 2) * M₂ := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hint_phi.sub (integrable_const _)).norm hdom hpt).trans_eq ?_)
    rw [integral_add (integrable_const _) (hM₂_int.const_mul _), integral_const, integral_const_mul]
    simp [M₂]
  have htail : (2 * B * P / δ ^ 2) * M₂ ≤ η / 2 := by
    have h1 : (2 * B * P / δ ^ 2) * M₂ ≤ (2 * B * P / δ ^ 2) * (M₂ + 1) := by gcongr; linarith
    have h2 : (2 * B * P / δ ^ 2) * (M₂ + 1) = η / 2 := by
      dsimp only [P]
      have hMne : M₂ + 1 ≠ 0 := by positivity
      field_simp [hδ_pos.ne', hB_pos.ne', hMne]
      ring
    linarith
  linarith

/-- Dyadic value-distribution convergence for every continuous compactly supported test function
$\mathcal{F} \in C_c(\mathbb{R})$:
$$\lim_{X \to \infty} \frac{1}{X} \int_X^{2X} \mathcal{F}(\widehat{\mathcal{E}}_1(x))\,dx
  = \int_{\mathbb{R}} \mathcal{F}(\alpha)\,\mathcal{P}_1(\alpha)\,d\alpha.$$ -/
theorem tendsto_dyadicAvg_comp_of_continuous_hasCompactSupport {F : ℝ → ℝ} (hF : Continuous F)
    (hsupp : HasCompactSupport F) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
      atTop (𝓝 (∫ α : ℝ, F α * limitingDensity α)) := by
  obtain ⟨⟨B, _, hB⟩, _⟩ := exists_bound_and_integrable_of_compactSupport hF hsupp
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M_P : ℝ := ∫ α : ℝ, |limitingDensity α|
  have hMP_nn : 0 ≤ M_P := integral_nonneg fun _ ↦ abs_nonneg _
  let η : ℝ := ε / (4 * (M_P + 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨P, hP_pos, hunif⟩ := exists_pos_gaussianConv_unif_approx hF hsupp hη_pos
  have hev_P := Metric.tendsto_nhds.mp (tendsto_dyadicAvg_gaussianConv hF hsupp hP_pos)
    (ε / 3) (by positivity)
  have hg_cont : Continuous (fun y : ℝ ↦ gaussianConv F y P) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianConv_mean hF (hasPolyGrowth_of_bdd hB) hP_pos y).continuousAt
  have hg_bdd : HasPolyGrowth (fun y : ℝ ↦ gaussianConv F y P) :=
    hasPolyGrowth_of_bdd (M := B + η) fun y ↦ by
      have := hunif y; have := hB y
      linarith [abs_sub_abs_le_abs_sub (gaussianConv F y P) (F y)]
  have hint_gP : Integrable (fun α : ℝ ↦ gaussianConv F α P * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hg_cont.aestronglyMeasurable hg_bdd
  have hint_FP : Integrable (fun α : ℝ ↦ F α * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hF.aestronglyMeasurable (hasPolyGrowth_of_bdd hB)
  have hint_diff_P : |(∫ α : ℝ, gaussianConv F α P * limitingDensity α) -
      (∫ α : ℝ, F α * limitingDensity α)| < ε / 3 := by
    rw [← integral_sub hint_gP hint_FP, ← Real.norm_eq_abs]
    have hle : ‖∫ α : ℝ, (gaussianConv F α P * limitingDensity α - F α * limitingDensity α)‖ ≤
        η * M_P := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hint_gP.sub hint_FP).norm
        (integrable_limitingDensity.norm.const_mul η) fun α ↦ ?_).trans_eq
        (integral_const_mul η _)
      rw [Real.norm_eq_abs, Pi.sub_apply, ← sub_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hunif α) (abs_nonneg _)
    have hlt : η * M_P < ε / 3 := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hle.trans_lt hlt
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_P] with X hX hXP
  have hint_FX : IntervalIntegrable (fun x : ℝ ↦ F (normalizedCyganError x)) volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError (IsPiecewiseContinuous.of_continuous hF)
      hX (by linarith)
  have hint_gX : IntervalIntegrable (fun x : ℝ ↦ gaussianConv F (normalizedCyganError x) P)
      volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError (IsPiecewiseContinuous.of_continuous hg_cont)
      hX (by linarith)
  have havg_diff : |((1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x)) -
      ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P)| < ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_FX hint_gX, abs_mul,
      abs_of_pos (by positivity)]
    have hbd_int : |∫ x in X..(2 * X),
        (F (normalizedCyganError x) - gaussianConv F (normalizedCyganError x) P)| ≤ η * X := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := X) (b := 2 * X) (C := η)
        fun x _ ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hunif (normalizedCyganError x)
      rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * X - X),
        show 2 * X - X = X by ring] at h
    have hle : (1 / X) * |∫ x in X..(2 * X),
        (F (normalizedCyganError x) - gaussianConv F (normalizedCyganError x) P)| ≤ η :=
      (mul_le_mul_of_nonneg_left hbd_int (by positivity)).trans_eq
        (by field_simp [hX.ne'])
    have hη_lt : η < ε / 3 := by
      dsimp only [η]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hε.le hMP_nn]
    exact hle.trans_lt hη_lt
  rw [Real.dist_eq] at hXP ⊢
  have htri := abs_sub_le
    ((1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
    ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P)
    (∫ α : ℝ, F α * limitingDensity α)
  have htri2 := abs_sub_le
    ((1 / X) * ∫ x in X..(2 * X), gaussianConv F (normalizedCyganError x) P)
    (∫ α : ℝ, gaussianConv F α P * limitingDensity α)
    (∫ α : ℝ, F α * limitingDensity α)
  linarith

/-- Dyadic value-distribution convergence for every smooth compactly supported test function
$\mathcal{F} \in C_c^\infty(\mathbb{R})$. -/
theorem tendsto_dyadicAvg_comp_of_contDiff_hasCompactSupport {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : HasCompactSupport F) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
      atTop (𝓝 (∫ α : ℝ, F α * limitingDensity α)) :=
  tendsto_dyadicAvg_comp_of_continuous_hasCompactSupport hF.continuous hsupp

/-! ### 3. Polynomial-Growth Cutoff, Continuous Test Functions, and Probability Density -/

private noncomputable def compactCutoff (R y : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |y|))

private lemma continuous_compactCutoff (R : ℝ) : Continuous (compactCutoff R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma compactCutoff_bounds (R y : ℝ) :
    0 ≤ compactCutoff R y ∧ compactCutoff R y ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma compactCutoff_eq_one {R y : ℝ} (hy : |y| ≤ R) : compactCutoff R y = 1 := by
  dsimp only [compactCutoff]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma compactCutoff_eq_zero {R y : ℝ} (hy : R + 1 ≤ |y|) : compactCutoff R y = 0 := by
  dsimp only [compactCutoff]
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma hasCompactSupport_mul_compactCutoff (F : ℝ → ℝ) (R : ℝ) :
    HasCompactSupport (fun y : ℝ ↦ F y * compactCutoff R y) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-(R + 1)) (R + 1))
    isCompact_Icc fun y hy ↦ ?_
  rw [Function.mem_support] at hy
  by_contra hnot
  have hgt : R + 1 < |y| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
  exact hy (by rw [compactCutoff_eq_zero hgt.le, mul_zero])

private lemma abs_sub_mul_compactCutoff_le {F : ℝ → ℝ} {c q : ℝ} (hc : 0 < c)
    (hF : ∀ y : ℝ, |F y| ≤ c * (1 + |y| ^ q)) {R : ℝ} (hR : 1 ≤ R) (y : ℝ) :
    |F y - F y * compactCutoff R y| ≤ (2 * c / R) * |y| ^ (⌈q⌉₊ + 1) := by
  obtain ⟨h0, h1⟩ := compactCutoff_bounds R y
  by_cases hy : |y| ≤ R
  · rw [compactCutoff_eq_one hy, mul_one, sub_self, abs_zero]
    positivity
  · push Not at hy
    have hy1 : 1 < |y| := lt_of_le_of_lt hR hy
    have hrpow : |y| ^ q ≤ |y| ^ ⌈q⌉₊ :=
      (Real.rpow_le_rpow_of_exponent_le hy1.le (Nat.le_ceil q)).trans_eq (Real.rpow_natCast _ _)
    have h1_le : (1 : ℝ) ≤ |y| ^ ⌈q⌉₊ := one_le_pow₀ hy1.le
    have hRy : 1 ≤ |y| / R := (one_le_div (by positivity)).mpr hy.le
    have hdiff : |F y - F y * compactCutoff R y| ≤ |F y| := by
      rw [show F y - F y * compactCutoff R y = F y * (1 - compactCutoff R y) by ring,
        abs_mul, abs_of_nonneg (a := 1 - compactCutoff R y) (by linarith)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    calc |F y - F y * compactCutoff R y|
        ≤ c * (1 + |y| ^ q) := hdiff.trans (hF y)
      _ ≤ c * (2 * |y| ^ ⌈q⌉₊) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ ≤ (2 * c * |y| ^ ⌈q⌉₊) * (|y| / R) := by
          have : c * (2 * |y| ^ ⌈q⌉₊) = (2 * c * |y| ^ ⌈q⌉₊) * 1 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hRy (by positivity)
      _ = (2 * c / R) * |y| ^ (⌈q⌉₊ + 1) := by rw [pow_succ]; ring

private lemma polyGrowth_cutoff_approx {F : ℝ → ℝ} (hF_pc : IsPiecewiseContinuous F)
    (hpoly : HasPolyGrowth F)
    (h_trunc : ∀ R : ℝ, 1 ≤ R →
      Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X),
          F (normalizedCyganError x) * compactCutoff R (normalizedCyganError x))
        atTop (𝓝 (∫ α : ℝ, (F α * compactCutoff R α) * limitingDensity α))) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
      atTop (𝓝 (∫ α : ℝ, F α * limitingDensity α)) := by
  obtain ⟨c, hc, q, hq, hbd⟩ := hpoly
  let k : ℕ := ⌈q⌉₊ + 1
  obtain ⟨C_mom, hC_mom, hmom⟩ := exists_dyadicAvg_abs_pow_normalizedCyganError_le k
  let M_k : ℝ := ∫ α : ℝ, |α| ^ k * |limitingDensity α|
  have hMk_int : Integrable (fun α : ℝ ↦ |α| ^ k * |limitingDensity α|) volume := by
    simpa [Real.norm_eq_abs, abs_mul, abs_pow] using (integrable_pow_mul_limitingDensity k).norm
  have hMk_nn : 0 ≤ M_k := integral_nonneg fun _ ↦ by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := max 1 (6 * c * (C_mom + M_k + 1) / ε)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let F_R : ℝ → ℝ := fun y ↦ F y * compactCutoff R y
  have hFR_pc : IsPiecewiseContinuous F_R := by
    intro a b
    obtain ⟨⟨M_ab, hM_ab⟩, s, hcont_s⟩ := hF_pc a b
    refine ⟨⟨max M_ab 0, ?_⟩, s, hcont_s.mul (continuous_compactCutoff R).continuousOn⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [F_R]
    rw [abs_mul, abs_of_nonneg (compactCutoff_bounds R y).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (compactCutoff_bounds R y).2).trans
      ((hM_ab ⟨y, hy, rfl⟩).trans (le_max_left _ _))
  have hFR_poly : HasPolyGrowth F_R := by
    refine ⟨c, hc, q, hq, fun y ↦ ?_⟩
    dsimp only [F_R]
    rw [abs_mul, abs_of_nonneg (compactCutoff_bounds R y).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (compactCutoff_bounds R y).2).trans (hbd y)
  have hint_FP : Integrable (fun α : ℝ ↦ F α * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hF_pc.aestronglyMeasurable ⟨c, hc, q, hq, hbd⟩
  have hint_FRP : Integrable (fun α : ℝ ↦ F_R α * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hFR_pc.aestronglyMeasurable hFR_poly
  have htail_P :
      |(∫ α : ℝ, F_R α * limitingDensity α) - (∫ α : ℝ, F α * limitingDensity α)| < ε / 3 := by
    rw [abs_sub_comm, ← integral_sub hint_FP hint_FRP, ← Real.norm_eq_abs]
    have hle : ‖∫ α : ℝ, (F α * limitingDensity α - F_R α * limitingDensity α)‖ ≤
        (2 * c / R) * M_k := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hint_FP.sub hint_FRP).norm (hMk_int.const_mul (2 * c / R))
        fun α ↦ ?_).trans_eq (integral_const_mul _ _)
      rw [Real.norm_eq_abs, Pi.sub_apply, ← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_sub_mul_compactCutoff_le hc hbd hR1 α)
        (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
    have hlt : (2 * c / R) * M_k < ε / 3 := by
      have hR_gt : 6 * c * (C_mom + M_k + 1) / ε ≤ R := le_max_right _ _
      have h1 : 2 * c * M_k < (ε / 3) * R := by
        have h2 : (6 * c * (C_mom + M_k + 1) / ε) * (ε / 3) = 2 * c * (C_mom + M_k + 1) := by
          field_simp [hε.ne']; ring
        have h3 := mul_le_mul_of_nonneg_right hR_gt (by positivity : 0 ≤ ε / 3)
        nlinarith [hC_mom, hc]
      rwa [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
    exact hle.trans_lt hlt
  have hev_R := Metric.tendsto_nhds.mp (h_trunc R hR1) (ε / 3) (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hev_R] with X hX2 hXR
  have hX_pos : 0 < X := by linarith
  have hint_FX : IntervalIntegrable (fun x : ℝ ↦ F (normalizedCyganError x)) volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError hF_pc hX_pos (by linarith)
  have hint_FRX : IntervalIntegrable (fun x : ℝ ↦ F_R (normalizedCyganError x)) volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError hFR_pc hX_pos (by linarith)
  have hint_pow :
      IntervalIntegrable (fun x : ℝ ↦ |normalizedCyganError x| ^ k) volume X (2 * X) := by
    simpa [abs_pow] using (intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) k).norm
  have htail_X : |((1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x)) -
      ((1 / X) * ∫ x in X..(2 * X), F_R (normalizedCyganError x))| < ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_FX hint_FRX, abs_mul,
      abs_of_pos (by positivity)]
    have h1 : |∫ x in X..(2 * X), (F (normalizedCyganError x) - F_R (normalizedCyganError x))| ≤
        ∫ x in X..(2 * X), |F (normalizedCyganError x) - F_R (normalizedCyganError x)| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun x ↦ F (normalizedCyganError x) - F_R (normalizedCyganError x))
        (by linarith : X ≤ 2 * X)
    have h2 := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X)
      (by simpa [Real.norm_eq_abs] using (hint_FX.sub hint_FRX).norm)
      (hint_pow.const_mul (2 * c / R))
      fun x _ ↦ abs_sub_mul_compactCutoff_le hc hbd hR1 (normalizedCyganError x)
    rw [intervalIntegral.integral_const_mul] at h2
    have hle : (1 / X) * |∫ x in X..(2 * X),
        (F (normalizedCyganError x) - F_R (normalizedCyganError x))| ≤ (2 * c / R) * C_mom := by
      calc (1 / X) * |∫ x in X..(2 * X), _|
          ≤ (2 * c / R) * ((1 / X) * ∫ x in X..(2 * X), |normalizedCyganError x| ^ k) :=
            (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq (by ring)
        _ ≤ (2 * c / R) * C_mom :=
            mul_le_mul_of_nonneg_left (hmom X hX2) (by positivity)
    have hlt : (2 * c / R) * C_mom < ε / 3 := by
      have hR_gt : 6 * c * (C_mom + M_k + 1) / ε ≤ R := le_max_right _ _
      have hmul : 2 * c * C_mom < (ε / 3) * R := by
        have h2' : (6 * c * (C_mom + M_k + 1) / ε) * (ε / 3) = 2 * c * (C_mom + M_k + 1) := by
          field_simp [hε.ne']; ring
        have h3 := mul_le_mul_of_nonneg_right hR_gt (by positivity : 0 ≤ ε / 3)
        nlinarith [hMk_nn, hc]
      rwa [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
    exact hle.trans_lt hlt
  rw [Real.dist_eq] at hXR ⊢
  have htri := abs_sub_le
    ((1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
    ((1 / X) * ∫ x in X..(2 * X), F_R (normalizedCyganError x))
    (∫ α : ℝ, F α * limitingDensity α)
  have htri2 := abs_sub_le
    ((1 / X) * ∫ x in X..(2 * X), F_R (normalizedCyganError x))
    (∫ α : ℝ, F_R α * limitingDensity α)
    (∫ α : ℝ, F α * limitingDensity α)
  linarith

/-- Dyadic value-distribution convergence for every continuous function
$\mathcal{F} : \mathbb{R} \to \mathbb{R}$ of polynomial growth:
$$\lim_{X \to \infty} \frac{1}{X} \int_X^{2X} \mathcal{F}(\widehat{\mathcal{E}}_1(x))\,dx
  = \int_{\mathbb{R}} \mathcal{F}(\alpha)\,\mathcal{P}_1(\alpha)\,d\alpha.$$ -/
theorem tendsto_dyadicAvg_comp_of_continuous_hasPolyGrowth {F : ℝ → ℝ} (hF : Continuous F)
    (hpoly : HasPolyGrowth F) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
      atTop (𝓝 (∫ α : ℝ, F α * limitingDensity α)) :=
  polyGrowth_cutoff_approx (IsPiecewiseContinuous.of_continuous hF) hpoly fun R _ ↦
    tendsto_dyadicAvg_comp_of_continuous_hasCompactSupport
      (hF.mul (continuous_compactCutoff R)) (hasCompactSupport_mul_compactCutoff F R)

/-- Nonnegativity of the limiting density: $\mathcal{P}_1(\alpha) \ge 0$ for every
$\alpha \in \mathbb{R}$. -/
theorem limitingDensity_nonneg (α₀ : ℝ) : 0 ≤ limitingDensity α₀ := by
  by_contra hneg
  push Not at hneg
  have hcont : Continuous limitingDensity := contDiff_limitingDensity.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (-(limitingDensity α₀) / 2) (by linarith)
  let F : ℝ → ℝ := fun y ↦ max 0 (1 - |y - α₀| / δ)
  have hF_cont : Continuous F :=
    continuous_const.max (continuous_const.sub
      ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const δ))
  have hF_nn : ∀ y : ℝ, 0 ≤ F y := fun _ ↦ le_max_left _ _
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (α₀ - δ) (α₀ + δ))
      isCompact_Icc fun y hy ↦ ?_
    rw [Function.mem_support] at hy
    by_contra hnot
    have hgt : δ < |y - α₀| := not_le.mp fun hle ↦ hnot
      ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
    have : 1 - |y - α₀| / δ < 0 := sub_neg.mpr ((one_lt_div hδ_pos).mpr hgt)
    exact hy (max_eq_left this.le)
  have hlim := tendsto_dyadicAvg_comp_of_continuous_hasCompactSupport hF_cont hF_supp
  have hlim_nn : 0 ≤ ∫ α : ℝ, F α * limitingDensity α := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hF_nn _)
  let G : ℝ → ℝ := fun α ↦ F α * (limitingDensity α₀ / 2)
  have hG_supp : HasCompactSupport G := hF_supp.mul_right
  have ⟨_, hG_int⟩ := exists_bound_and_integrable_of_compactSupport
    (F := G) (hF_cont.mul continuous_const) hG_supp
  have hFP_int : Integrable (fun α : ℝ ↦ F α * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hF_cont.aestronglyMeasurable
      (hasPolyGrowth_of_bdd (M := 1) fun y ↦ by
        rw [abs_of_nonneg (hF_nn y)]
        exact max_le zero_le_one (sub_le_self 1 (by positivity)))
  have hpt_le : ∀ α : ℝ, F α * limitingDensity α ≤ G α := fun α ↦ by
    by_cases hα : |α - α₀| < δ
    · have hc := hδ (by simpa [Real.dist_eq] using hα)
      rw [Real.dist_eq] at hc
      have hP_le : limitingDensity α ≤ limitingDensity α₀ / 2 := by linarith [(abs_lt.mp hc).2]
      exact mul_le_mul_of_nonneg_left hP_le (hF_nn α)
    · push Not at hα
      have hF0 : F α = 0 :=
        max_eq_left (sub_nonpos.mpr ((one_le_div hδ_pos).mpr hα))
      simp [G, hF0]
  have hint_le : ∫ α : ℝ, F α * limitingDensity α ≤ (limitingDensity α₀ / 2) * ∫ α : ℝ, F α := by
    refine (integral_mono hFP_int hG_int hpt_le).trans_eq ?_
    dsimp only [G]
    rw [integral_mul_const, mul_comm]
  have ⟨_, hF_int⟩ := exists_bound_and_integrable_of_compactSupport hF_cont hF_supp
  have hint_F_pos : 0 < ∫ α : ℝ, F α := by
    let I : Set ℝ := Set.Icc (α₀ - δ / 2) (α₀ + δ / 2)
    have hI_sub : ∀ α ∈ I, 1 / 2 ≤ F α := fun α hα ↦ by
      have habs : |α - α₀| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hdiv : |α - α₀| / δ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hδ_pos zero_lt_two]; linarith
      exact le_trans (by linarith) (le_max_right 0 (1 - |α - α₀| / δ))
    have hset : ∫ α in I, (1 / 2 : ℝ) ≤ ∫ α in I, F α :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hF_int.integrableOn measurableSet_Icc hI_sub
    have hset_le : ∫ α in I, F α ≤ ∫ α : ℝ, F α :=
      setIntegral_le_integral hF_int (Eventually.of_forall hF_nn)
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hset
    have : 0 < (α₀ + δ / 2 - (α₀ - δ / 2)) * (1 / 2) := by ring_nf; positivity
    linarith
  have : (limitingDensity α₀ / 2) * ∫ α : ℝ, F α < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hint_F_pos
  linarith

/-- Total mass identity for the limiting probability density:
$$\int_{\mathbb{R}} \mathcal{P}_1(\alpha)\,d\alpha = 1.$$ -/
theorem integral_limitingDensity_eq_one : ∫ α : ℝ, limitingDensity α = 1 := by
  have hlim := tendsto_dyadicAvg_comp_of_continuous_hasPolyGrowth
    (F := fun _ : ℝ ↦ (1 : ℝ)) continuous_const (hasPolyGrowth_const 1)
  simp only [one_mul] at hlim
  have hconst : Tendsto (fun X : ℝ ↦ (1 / X) * ∫ _ in X..(2 * X), (1 : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hX.ne']; ring
  exact tendsto_nhds_unique hlim hconst

/-! ### 4. Steklov Sandwiching for Piecewise-Continuous Functions and Theorem 1 -/

private lemma limitingDensity_le_const :
    ∃ M > 0, ∀ α : ℝ, limitingDensity α ≤ M := by
  let M : ℝ := (∫ σ : ℝ, ‖limitingCharFun (σ : ℂ)‖) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∫ σ : ℝ, ‖limitingCharFun (σ : ℂ)‖ := integral_nonneg fun _ ↦ norm_nonneg _
    dsimp [M]; positivity
  refine ⟨M, hM_pos, fun α ↦ ?_⟩
  rw [limitingDensity_def]
  have h1 : (𝓕 (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) α).re ≤
      ‖𝓕 (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) α‖ := Complex.re_le_norm _
  have h2 := Real.norm_fourier_le_integral_norm (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) α
  dsimp [M]; linarith

private lemma exists_continuous_sandwich_of_piecewiseContinuous_compact {G : ℝ → ℝ}
    (hG_pc : IsPiecewiseContinuous G) {R : ℝ}
    (hG_zero : ∀ y : ℝ, R + 1 < |y| → G y = 0) {η : ℝ} (hη : 0 < η) :
    ∃ g_lo g_hi : ℝ → ℝ, Continuous g_lo ∧ Continuous g_hi ∧
      HasPolyGrowth g_lo ∧ HasPolyGrowth g_hi ∧
      (∀ y : ℝ, g_lo y ≤ G y ∧ G y ≤ g_hi y) ∧
      ∫ α : ℝ, (g_hi α - g_lo α) * limitingDensity α ≤ η := by
  obtain ⟨⟨B₀, hB₀⟩, S, hG_contS⟩ := hG_pc (-(R + 3)) (R + 3)
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_bd : ∀ y : ℝ, |G y| ≤ B := fun y ↦ by
    by_cases hy : |y| ≤ R + 3
    · exact (hB₀ ⟨y, abs_le.mp hy, rfl⟩).trans (le_max_left _ _)
    · rw [hG_zero y (by linarith [not_le.mp hy]), abs_zero]; exact hB_pos.le
  obtain ⟨M_P, hMP_pos, hMP⟩ := limitingDensity_le_const
  let r : ℝ := min (1 / 2) (η / (16 * B * ((S.card : ℝ) + 1) * M_P))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  let U : Set ℝ := ⋃ s ∈ S, Set.Ioo (s - r / 4) (s + r / 4)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  let K : Set ℝ := Set.Icc (-(R + 5 / 2)) (R + 5 / 2) \ U
  have hK_comp : IsCompact K := isCompact_Icc.diff hU_open
  have hK_sub : K ⊆ Set.Icc (-(R + 3)) (R + 3) \ ↑S := fun y ⟨hy_Icc, hy_notU⟩ ↦
    ⟨⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩, fun hyS ↦
      hy_notU (Set.mem_biUnion hyS ⟨by linarith, by linarith⟩)⟩
  have huc : UniformContinuousOn G K :=
    hK_comp.uniformContinuousOn_of_continuous (hG_contS.mono hK_sub)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 4) (by positivity)
  let δ : ℝ := min (min (δ₁ / 2) (r / 4)) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) (by positivity)) (by norm_num)
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    (half_lt_self hδ₁_pos)
  have hδ_r4 : δ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_14 : δ ≤ 1 / 4 := min_le_right _ _
  have hG_int : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hG_pc.aestronglyMeasurable B
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hG_bd y)
  let Φ : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, G u
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro z ε₀ hε₀
    refine ⟨ε₀ / (B + 1), by positivity, fun w hw ↦ ?_⟩
    rw [Real.dist_eq] at hw ⊢
    dsimp only [Φ]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hG_int 0 z) (hG_int z w)
    have hsub : (∫ u in (0 : ℝ)..w, G u) - ∫ u in (0 : ℝ)..z, G u = ∫ u in z..w, G u := by
      linarith
    rw [hsub]
    have hbd_zw := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := w) (C := B)
      fun u _ ↦ by rw [Real.norm_eq_abs]; exact hG_bd u
    rw [Real.norm_eq_abs] at hbd_zw
    have h1 : B * |w - z| < (B + 1) * (ε₀ / (B + 1)) :=
      mul_lt_mul'' (by linarith) hw hB_pos.le (abs_nonneg _)
    have h2 : (B + 1) * (ε₀ / (B + 1)) = ε₀ := mul_div_cancel₀ ε₀ (by positivity)
    linarith
  let h : ℝ → ℝ := fun y ↦ (2 * δ)⁻¹ * ∫ u in (y - δ)..(y + δ), G u
  have hh_eq : h = fun y ↦ (2 * δ)⁻¹ * (Φ (y + δ) - Φ (y - δ)) := funext fun y ↦ by
    dsimp only [h, Φ]
    congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hG_int 0 (y - δ))
      (hG_int (y - δ) (y + δ))
    linarith
  have hh_cont : Continuous h := by
    rw [hh_eq]
    exact continuous_const.mul
      ((hΦ_cont.comp (continuous_id.add continuous_const)).sub
        (hΦ_cont.comp (continuous_id.sub continuous_const)))
  have hh_bd : ∀ y : ℝ, |h y| ≤ B := fun y ↦ by
    dsimp only [h]
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := y - δ) (b := y + δ)
      (C := B) fun u _ ↦ by rw [Real.norm_eq_abs]; exact hG_bd u
    rw [Real.norm_eq_abs, show y + δ - (y - δ) = 2 * δ by ring,
      abs_of_pos (a := 2 * δ) (by positivity)] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (by field_simp [hδ_pos.ne'])
  let bump : ℝ → ℝ → ℝ := fun s y ↦ max 0 (min 1 (2 - 2 * |y - s| / r))
  let collar : ℝ → ℝ := fun y ↦ ∑ s ∈ S, bump s y
  have hcollar_cont : Continuous collar :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.max (continuous_const.min
      (continuous_const.sub (((continuous_const.mul
        (continuous_abs.comp (continuous_id.sub continuous_const))).div_const r))))
  have hbump_nn : ∀ s y : ℝ, 0 ≤ bump s y ∧ bump s y ≤ 1 := fun _ _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcollar_bd : ∀ y : ℝ, 0 ≤ collar y ∧ collar y ≤ S.card := fun y ↦
    ⟨Finset.sum_nonneg fun s _ ↦ (hbump_nn s y).1,
      (Finset.sum_le_sum fun s _ ↦ (hbump_nn s y).2).trans_eq (by simp)⟩
  have hh_diff : ∀ y : ℝ, |h y - G y| ≤ η / 4 + 2 * B * collar y := fun y ↦ by
    have hcol_nn : 0 ≤ 2 * B * collar y := mul_nonneg (by positivity) (hcollar_bd y).1
    by_cases hnear : ∃ s ∈ S, |y - s| < r / 2
    · obtain ⟨s₀, hs₀, hlt⟩ := hnear
      have hb1 : bump s₀ y = 1 := by
        dsimp only [bump]
        have : 2 * |y - s₀| / r < 1 := (div_lt_one hr_pos).mpr (by linarith)
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hcol_ge1 : 1 ≤ collar y :=
        hb1 ▸ Finset.single_le_sum (fun s _ ↦ (hbump_nn s y).1) hs₀
      have h2B : |h y - G y| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hh_bd y, hG_bd y])
      have : 2 * B ≤ 2 * B * collar y := le_mul_of_one_le_right (by positivity) hcol_ge1
      linarith
    · push Not at hnear
      by_cases hyR : |y| ≤ R + 2
      · have hyK : y ∈ K := by
          refine ⟨⟨by linarith [(abs_le.mp hyR).1], by linarith [(abs_le.mp hyR).2]⟩, fun hyU ↦ ?_⟩
          obtain ⟨s, hs, hmem⟩ := Set.mem_iUnion₂.mp hyU
          have habs : |y - s| < r / 4 := abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          linarith [hnear s hs]
        have hconst_int : (2 * δ)⁻¹ * ∫ _ in (y - δ)..(y + δ), G y = G y := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show y + δ - (y - δ) = 2 * δ by ring, inv_mul_cancel_left₀ (by positivity)]
        have hsub : h y - G y = (2 * δ)⁻¹ * ∫ u in (y - δ)..(y + δ), (G u - G y) := by
          calc h y - G y
              = (2 * δ)⁻¹ * (∫ u in (y - δ)..(y + δ), G u) -
                  (2 * δ)⁻¹ * (∫ _ in (y - δ)..(y + δ), G y) := by rw [hconst_int]
            _ = (2 * δ)⁻¹ * ((∫ u in (y - δ)..(y + δ), G u) -
                  (∫ _ in (y - δ)..(y + δ), G y)) := by ring
            _ = (2 * δ)⁻¹ * ∫ u in (y - δ)..(y + δ), (G u - G y) := by
                  rw [intervalIntegral.integral_sub (hG_int (y - δ) (y + δ))
                    intervalIntegrable_const]
        rw [hsub, abs_mul, abs_of_pos (by positivity)]
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := y - δ) (b := y + δ) (C := η / 4) fun u hu ↦ by
            rw [Set.uIoc_of_le (by linarith)] at hu
            have huy : |u - y| ≤ δ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have huK : u ∈ K := by
              refine ⟨⟨by linarith [(abs_le.mp hyR).1, hu.1],
                by linarith [(abs_le.mp hyR).2, hu.2]⟩, fun huU ↦ ?_⟩
              obtain ⟨s, hs, hmem⟩ := Set.mem_iUnion₂.mp huU
              have hus : |u - s| < r / 4 :=
                abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              have htri : |y - s| ≤ |y - u| + |u - s| := by
                simpa using abs_add_le (y - u) (u - s)
              rw [abs_sub_comm] at huy
              linarith [hnear s hs]
            rw [Real.norm_eq_abs]
            have hlt_u : |G u - G y| < η / 4 := by
              simpa only [Real.dist_eq] using
                hδ₁ u huK y hyK (by rw [Real.dist_eq]; exact lt_of_le_of_lt huy hδ_lt_δ₁)
            exact hlt_u.le
        rw [Real.norm_eq_abs, show y + δ - (y - δ) = 2 * δ by ring,
          abs_of_pos (a := 2 * δ) (by positivity)] at hint_le
        have hle : (2 * δ)⁻¹ * |∫ u in (y - δ)..(y + δ), (G u - G y)| ≤ η / 4 :=
          (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
            (by field_simp [hδ_pos.ne'])
        linarith
      · push Not at hyR
        have hGy0 : G y = 0 := hG_zero y (by linarith)
        have hhy0 : h y = 0 := by
          dsimp only [h]
          have hint0 : ∫ u in (y - δ)..(y + δ), G u = 0 := by
            have hcongr : Set.EqOn G (fun _ ↦ 0) (Set.uIcc (y - δ) (y + δ)) := fun u hu ↦ by
              rw [Set.uIcc_of_le (by linarith)] at hu
              refine hG_zero u ?_
              rcases le_or_gt (R + 2) y with hy_pos | hy_neg
              · exact lt_of_lt_of_le (by linarith : R + 1 < y - δ) (hu.1.trans (le_abs_self u))
              · have hy_lt : y < -(R + 2) := by
                  rcases le_or_gt 0 y with hy0 | hy0
                  · rw [abs_of_nonneg hy0] at hyR; linarith
                  · rw [abs_of_neg hy0] at hyR; linarith
                exact lt_of_lt_of_le (by linarith : R + 1 < -(y + δ))
                  ((neg_le_neg hu.2).trans (neg_le_abs u))
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
          rw [hint0, mul_zero]
        rw [hhy0, hGy0, sub_self, abs_zero]
        linarith
  let g_lo : ℝ → ℝ := fun y ↦ h y - (η / 4 + 2 * B * collar y)
  let g_hi : ℝ → ℝ := fun y ↦ h y + (η / 4 + 2 * B * collar y)
  have hg_lo_cont : Continuous g_lo :=
    hh_cont.sub (continuous_const.add (continuous_const.mul hcollar_cont))
  have hg_hi_cont : Continuous g_hi :=
    hh_cont.add (continuous_const.add (continuous_const.mul hcollar_cont))
  let M_all : ℝ := B + η / 4 + 2 * B * (S.card : ℝ)
  have hg_lo_poly : HasPolyGrowth g_lo := hasPolyGrowth_of_bdd (M := M_all) fun y ↦ by
    dsimp only [g_lo, M_all]
    have hcol_nn : 0 ≤ η / 4 + 2 * B * collar y := by
      have := (hcollar_bd y).1
      positivity
    have hcol_ub : 2 * B * collar y ≤ 2 * B * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left (hcollar_bd y).2 (by positivity)
    have h1 := abs_sub (h y) (η / 4 + 2 * B * collar y)
    rw [abs_of_nonneg hcol_nn] at h1
    linarith [hh_bd y]
  have hg_hi_poly : HasPolyGrowth g_hi := hasPolyGrowth_of_bdd (M := M_all) fun y ↦ by
    dsimp only [g_hi, M_all]
    have hcol_nn : 0 ≤ η / 4 + 2 * B * collar y := by
      have := (hcollar_bd y).1
      positivity
    have hcol_ub : 2 * B * collar y ≤ 2 * B * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left (hcollar_bd y).2 (by positivity)
    have h1 := abs_add_le (h y) (η / 4 + 2 * B * collar y)
    rw [abs_of_nonneg hcol_nn] at h1
    linarith [hh_bd y]
  refine ⟨g_lo, g_hi, hg_lo_cont, hg_hi_cont, hg_lo_poly, hg_hi_poly, fun y ↦ ?_, ?_⟩
  · have hd := abs_sub_le_iff.mp (hh_diff y)
    exact ⟨by dsimp [g_lo]; linarith, by dsimp [g_hi]; linarith⟩
  · have hdiff_eq : (fun α : ℝ ↦ (g_hi α - g_lo α) * limitingDensity α) =
        fun α : ℝ ↦ (η / 2) * limitingDensity α +
          (4 * B) * ∑ s ∈ S, bump s α * limitingDensity α := by
      ext α; dsimp only [g_lo, g_hi, collar]; rw [← Finset.sum_mul]; ring
    have hbump_int : ∀ s : ℝ, Integrable (fun α : ℝ ↦ bump s α * limitingDensity α) volume :=
      fun s ↦ integrable_polyGrowth_mul_limitingDensity
        (continuous_const.max (continuous_const.min (continuous_const.sub
          (((continuous_const.mul (continuous_abs.comp
            (continuous_id.sub continuous_const))).div_const r))))).aestronglyMeasurable
        (hasPolyGrowth_of_bdd (M := 1) fun y ↦ by
          rw [abs_of_nonneg (hbump_nn s y).1]; exact (hbump_nn s y).2)
    have hbump_le : ∀ s : ℝ, ∫ α : ℝ, bump s α * limitingDensity α ≤ 2 * r * M_P := fun s ↦ by
      let ind : ℝ → ℝ := (Set.Icc (s - r) (s + r)).indicator fun _ ↦ M_P
      have hind_int : Integrable ind volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hpt : ∀ α : ℝ, bump s α * limitingDensity α ≤ ind α := fun α ↦ by
        dsimp only [ind]
        by_cases hα : α ∈ Set.Icc (s - r) (s + r)
        · rw [Set.indicator_of_mem hα]
          exact (mul_le_mul (hbump_nn s α).2 (hMP α)
            (limitingDensity_nonneg α) zero_le_one).trans_eq (one_mul M_P)
        · rw [Set.indicator_of_notMem hα]
          have hgt : r < |α - s| := not_le.mp fun hle ↦ hα
            ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
          have hb0 : bump s α = 0 := by
            dsimp only [bump]
            have : 2 < 2 * |α - s| / r := (lt_div_iff₀ hr_pos).mpr (by linarith)
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [hb0, zero_mul]
      refine (integral_mono (hbump_int s) hind_int hpt).trans_eq ?_
      dsimp only [ind]
      rw [integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    rw [hdiff_eq, integral_add (integrable_limitingDensity.const_mul (η / 2))
        ((integrable_finsetSum S fun s _ ↦ hbump_int s).const_mul (4 * B)),
      integral_const_mul, integral_limitingDensity_eq_one, mul_one, integral_const_mul,
      integral_finsetSum S fun s _ ↦ hbump_int s]
    have hsum_le : ∑ s ∈ S, ∫ α : ℝ, bump s α * limitingDensity α ≤
        (S.card : ℝ) * (2 * r * M_P) :=
      (Finset.sum_le_sum fun s _ ↦ hbump_le s).trans_eq (by simp [nsmul_eq_mul])
    have hr_bound : (4 * B) * ((S.card : ℝ) * (2 * r * M_P)) ≤ η / 2 := by
      have hr_le : r ≤ η / (16 * B * ((S.card : ℝ) + 1) * M_P) := min_le_right _ _
      have h1 : 8 * B * (S.card : ℝ) * M_P * r ≤
          8 * B * ((S.card : ℝ) + 1) * M_P * (η / (16 * B * ((S.card : ℝ) + 1) * M_P)) := by
        refine mul_le_mul ?_ hr_le hr_pos.le (by positivity)
        have : (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by linarith
        gcongr
      have h2 : 8 * B * ((S.card : ℝ) + 1) * M_P *
          (η / (16 * B * ((S.card : ℝ) + 1) * M_P)) = η / 2 := by
        have hS1 : (S.card : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hB_pos.ne', hS1, hMP_pos.ne']; norm_num
      linarith
    linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 4 * B)]

/-- Limiting value distribution for the normalized Cygan–Korányi error term: for every
piecewise-continuous function $\mathcal{F} : \mathbb{R} \to \mathbb{R}$ of polynomial growth,
$$\lim_{X \to \infty} \frac{1}{X} \int_X^{2X} \mathcal{F}(\widehat{\mathcal{E}}_1(x))\,dx
  = \int_{\mathbb{R}} \mathcal{F}(\alpha)\,\mathcal{P}_1(\alpha)\,d\alpha.$$ -/
theorem tendsto_dyadicAvg_comp_normalizedCyganError {F : ℝ → ℝ} (hF : IsPiecewiseContinuous F)
    (hpoly : HasPolyGrowth F) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
      atTop (𝓝 (∫ α : ℝ, F α * limitingDensity α)) := by
  refine polyGrowth_cutoff_approx hF hpoly fun R _ ↦ ?_
  let G : ℝ → ℝ := fun y ↦ F y * compactCutoff R y
  have hG_pc : IsPiecewiseContinuous G := by
    intro a b
    obtain ⟨⟨M_ab, hM_ab⟩, s, hcont_s⟩ := hF a b
    refine ⟨⟨max M_ab 0, ?_⟩, s, hcont_s.mul (continuous_compactCutoff R).continuousOn⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg (compactCutoff_bounds R y).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (compactCutoff_bounds R y).2).trans
      ((hM_ab ⟨y, hy, rfl⟩).trans (le_max_left _ _))
  have hG_zero : ∀ y : ℝ, R + 1 < |y| → G y = 0 := fun y hy ↦ by
    dsimp only [G]; rw [compactCutoff_eq_zero hy.le, mul_zero]
  have hG_poly : HasPolyGrowth G := by
    obtain ⟨c, hc, q, hq, hbd⟩ := hpoly
    exact ⟨c, hc, q, hq, fun y ↦ by
      dsimp only [G]; rw [abs_mul, abs_of_nonneg (compactCutoff_bounds R y).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (compactCutoff_bounds R y).2).trans (hbd y)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g_lo, g_hi, hlo_c, hhi_c, hlo_p, hhi_p, hsand, hgap⟩ :=
    exists_continuous_sandwich_of_piecewiseContinuous_compact hG_pc hG_zero
      (η := ε / 3) (by positivity)
  have hint_lo : Integrable (fun α : ℝ ↦ g_lo α * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hlo_c.aestronglyMeasurable hlo_p
  have hint_hi : Integrable (fun α : ℝ ↦ g_hi α * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hhi_c.aestronglyMeasurable hhi_p
  have hint_G : Integrable (fun α : ℝ ↦ G α * limitingDensity α) volume :=
    integrable_polyGrowth_mul_limitingDensity hG_pc.aestronglyMeasurable hG_poly
  have hI_lo_le : ∫ α : ℝ, g_lo α * limitingDensity α ≤ ∫ α : ℝ, G α * limitingDensity α :=
    integral_mono hint_lo hint_G fun α ↦
      mul_le_mul_of_nonneg_right (hsand α).1 (limitingDensity_nonneg α)
  have hI_le_hi : ∫ α : ℝ, G α * limitingDensity α ≤ ∫ α : ℝ, g_hi α * limitingDensity α :=
    integral_mono hint_G hint_hi fun α ↦
      mul_le_mul_of_nonneg_right (hsand α).2 (limitingDensity_nonneg α)
  have hI_gap : (∫ α : ℝ, g_hi α * limitingDensity α) -
      (∫ α : ℝ, g_lo α * limitingDensity α) ≤ ε / 3 := by
    rw [← integral_sub hint_hi hint_lo]
    simpa [sub_mul] using hgap
  have hev_lo := Metric.tendsto_nhds.mp
    (tendsto_dyadicAvg_comp_of_continuous_hasPolyGrowth hlo_c hlo_p) (ε / 3) (by positivity)
  have hev_hi := Metric.tendsto_nhds.mp
    (tendsto_dyadicAvg_comp_of_continuous_hasPolyGrowth hhi_c hhi_p) (ε / 3) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_lo, hev_hi] with X hX hX_lo hX_hi
  have hint_GX : IntervalIntegrable (fun x : ℝ ↦ G (normalizedCyganError x)) volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError hG_pc hX (by linarith)
  have hint_loX : IntervalIntegrable (fun x : ℝ ↦ g_lo (normalizedCyganError x)) volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError (IsPiecewiseContinuous.of_continuous hlo_c)
      hX (by linarith)
  have hint_hiX : IntervalIntegrable (fun x : ℝ ↦ g_hi (normalizedCyganError x)) volume X (2 * X) :=
    intervalIntegrable_comp_normalizedCyganError (IsPiecewiseContinuous.of_continuous hhi_c)
      hX (by linarith)
  have havg_lo : (1 / X) * ∫ x in X..(2 * X), g_lo (normalizedCyganError x) ≤
      (1 / X) * ∫ x in X..(2 * X), G (normalizedCyganError x) :=
    mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on (by linarith) hint_loX hint_GX
        fun x _ ↦ (hsand (normalizedCyganError x)).1) (by positivity)
  have havg_hi : (1 / X) * ∫ x in X..(2 * X), G (normalizedCyganError x) ≤
      (1 / X) * ∫ x in X..(2 * X), g_hi (normalizedCyganError x) :=
    mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on (by linarith) hint_GX hint_hiX
        fun x _ ↦ (hsand (normalizedCyganError x)).2) (by positivity)
  rw [Real.dist_eq] at hX_lo hX_hi ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hX_lo).1], by linarith [(abs_lt.mp hX_hi).2]⟩

/-- Existence and super-exponential derivative decay of the limiting probability density for the
normalized Cygan–Korányi error term $\widehat{\mathcal{E}}_1(x) = \mathcal{E}_1(x) / x^2$. -/
theorem exists_limitingDensity_distribution :
    ∃ (P : ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ ContDiff ℝ ∞ P ∧
      (∀ α : ℝ, 0 ≤ P α) ∧ (∫ α : ℝ, P α = 1) ∧
      (∀ F : ℝ → ℝ, IsPiecewiseContinuous F → HasPolyGrowth F →
        Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), F (normalizedCyganError x))
          atTop (𝓝 (∫ α : ℝ, F α * P α))) ∧
      (∀ j : ℕ, ∃ X₀ > 0, ∀ α : ℝ, X₀ ≤ |α| →
        |iteratedDeriv j P α| ≤ Real.exp (-(Real.pi / 2) * |α| * Real.exp (ρ * |α|))) :=
  ⟨limitingDensity, limitingDensityRho, limitingDensityRho_pos, contDiff_limitingDensity,
    limitingDensity_nonneg, integral_limitingDensity_eq_one,
    fun _ hF hpoly ↦ tendsto_dyadicAvg_comp_normalizedCyganError hF hpoly,
    exists_iteratedDeriv_limitingDensity_decay⟩

/-! ### 5. Integral Moments and Odd-Moment Negativity (Theorem 2) -/

/-- Convergence of the dyadic $j$-th power moment of $\widehat{\mathcal{E}}_1(x)$ to the $j$-th
integral moment of the limiting probability density $\mathcal{P}_1(\alpha)$ for every
$j \in \mathbb{N}$:
$$\lim_{X \to \infty} \frac{1}{X} \int_X^{2X} \widehat{\mathcal{E}}_1(x)^j\,dx
  = \int_{\mathbb{R}} \alpha^j\,\mathcal{P}_1(\alpha)\,d\alpha.$$ -/
theorem tendsto_dyadicAvg_pow_eq_integral_limitingDensity (j : ℕ) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ j)
      atTop (𝓝 (∫ α : ℝ, α ^ j * limitingDensity α)) :=
  tendsto_dyadicAvg_comp_normalizedCyganError
    (IsPiecewiseContinuous.of_continuous (continuous_pow j)) (hasPolyGrowth_pow j)

/-- Closed-form series evaluation of the $j$-th integral moment of $\mathcal{P}_1(\alpha)$ for
every integer $j \ge 1$:
$$\int_{\mathbb{R}} \alpha^j\,\mathcal{P}_1(\alpha)\,d\alpha = \mathrm{momentSeriesValue}(j).$$ -/
theorem integral_pow_mul_limitingDensity_eq_momentSeriesValue (j : ℕ) (hj : 1 ≤ j) :
    ∫ α : ℝ, α ^ j * limitingDensity α = momentSeriesValue j :=
  tendsto_nhds_unique
    (tendsto_dyadicAvg_pow_eq_integral_limitingDensity j)
    (tendsto_dyadicAvg_pow_normalizedCyganError j hj)

/-- Vanishing of the first integral moment of $\mathcal{P}_1(\alpha)$:
$$\int_{\mathbb{R}} \alpha\,\mathcal{P}_1(\alpha)\,d\alpha = 0.$$ -/
theorem integral_mul_limitingDensity_eq_zero :
    ∫ α : ℝ, α * limitingDensity α = 0 := by
  simpa only [pow_one, momentSeriesValue_one] using
    integral_pow_mul_limitingDensity_eq_momentSeriesValue 1 le_rfl

/-- Strict negativity of every odd integral moment of $\mathcal{P}_1(\alpha)$ of order $j \ge 3$:
$$\int_{\mathbb{R}} \alpha^j\,\mathcal{P}_1(\alpha)\,d\alpha < 0.$$ -/
theorem integral_pow_mul_limitingDensity_lt_zero_of_odd {j : ℕ} (hj : 3 ≤ j) (hodd : Odd j) :
    ∫ α : ℝ, α ^ j * limitingDensity α < 0 := by
  rw [integral_pow_mul_limitingDensity_eq_momentSeriesValue j (by omega)]
  exact momentSeriesValue_lt_zero_of_odd hj hodd

end Papers.arxiv_2110_10796
