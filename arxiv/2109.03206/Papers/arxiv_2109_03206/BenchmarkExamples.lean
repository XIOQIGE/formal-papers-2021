module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Breda, Simone De Reggi, Francesca
   Scarabel, Rossana Vermiglio, and Jianhong Wu, "Bivariate collocation for computing R_0 in
   epidemic models with two structures", arXiv:2109.03206v1 (2021-09-07),
   https://arxiv.org/abs/2109.03206. Original paper copyright (c) 2021 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03206.BivariateLagrange
public import Papers.arxiv_2109_03206.TwoStructurePDE

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytical Benchmark Examples for Two-Structure Epidemic PDEs

This module formalizes the three closed-form analytical benchmark instances of the general
two-structure hyperbolic epidemic model from Section 4.2 (Table 1) of Dimitri Breda, Simone De
Reggi, Francesca Scarabel, Rossana Vermiglio, and Jianhong Wu, *Bivariate collocation for computing
$R_0$ in epidemic models with two structures* (`arXiv:2109.03206v1`).

The three benchmark instances are constructed with separable eigenfunctions $\phi(x, y) = f(x)g(y)$
exhibiting a strict hierarchy of smoothness across their rectangular structuring domains:

1. **Benchmark Example 1** on $[0, 1] \times [\pi / 6, \pi / 4]$: real-analytic eigenfunction
   $\phi(x, y) = e^x \sin y$ (`ContDiff ℝ ⊤`), nontrivial nonlocal boundary kernels $\alpha, \beta$
   satisfying corner compatibility identically, mortality identity
   $(M\phi)(x, y) = e^x \cos y \sin y$, and exact basic reproduction number
   $R_0 = 1 / C = (e - 1)(\sqrt{3} - \sqrt{2}) / 2 \in (0.273, 0.274)$.
2. **Benchmark Example 2** on $[0, 1] \times [0, 1]$: power-law eigenfunction
   $\phi(x, y) = x^{5/2} y^{8/3}$ of finite regularity $C^2 \setminus C^3$
   (`ContDiffOn ℝ 2` but `¬ ContDiffOn ℝ 3`), homogeneous boundary kernels, mortality fixed-point
   identity $M\phi = \phi$, exact basic reproduction number $R_0 = 6 / 77$, and uniqueness of the
   generalized eigenpair among mortality fixed points with nonzero integral.
3. **Benchmark Example 3** on $[0, 1] \times [0, 2]$: mixed exponential-power eigenfunction
   $\phi(x, y) = e^{-x} y^{7/2}$ of strictly higher finite regularity $C^3 \setminus C^4$
   (`ContDiffOn ℝ 3` but `¬ ContDiffOn ℝ 4`), nontrivial left-edge boundary renewal kernel $\beta$
   satisfying corner compatibility identically at $(0, 0)$, mortality fixed-point identity
   $M\phi = \phi$, exact basic reproduction number
   $R_0 = 1 / C = 2^{11/2}(e - 1) / (9e) \in (3.178, 3.179)$, and uniqueness of the generalized
   eigenpair among mortality fixed points with nonzero integral.

Each separable benchmark eigenfunction also connects directly to `bivarInterpolate` on
Chebyshev extremal tensor grids via tensor-product factorization.

## Main declarations

* **Example 1**: `example1A`, `example1C`, `example1Mu`,
  `example1Kernel`, `example1ConstC`, `example1Alpha`,
  `example1Beta`, `example1R0`, `example1Eigenfun`,
  `example1ConstC_pos`, `example1R0_pos`, `example1R0_eq`,
  `example1R0_bounds`, `example1Eigenfun_pos`,
  `contDiff_example1Eigenfun`, `integral_example1Eigenfun`,
  `example1_corner_compat`, `inTwoStructDomain_example1Eigenfun`,
  `twoStructMortalityOp_example1Eigenfun`, `twoStructBirthOp_example1Kernel`,
  `twoStructBirthOp_example1Eigenfun_eq_r0_mul_mortality`,
  `bivarInterpolate_example1Eigenfun`, `bivar_interp_error_example1Eigenfun`.
* **Example 2**: `example2A`, `example2C`, `example2Mu`,
  `example2Kernel`, `example2R0`, `example2Eigenfun`,
  `example2R0_pos`, `example2Eigenfun_nonneg`, `example2Eigenfun_pos`,
  `contDiffOn_two_example2Eigenfun`, `not_contDiffOn_three_rpow_eight_thirds`,
  `not_contDiffOn_three_example2Eigenfun`, `inTwoStructDomain_example2Eigenfun`,
  `twoStructMortalityOp_example2Eigenfun`, `integral_example2Eigenfun`,
  `twoStructBirthOp_example2Kernel`, `twoStructBirthOp_example2Eigenfun`,
  `twoStructBirthOp_example2Eigenfun_eq_r0_mul_mortality`,
  `example2_unique_eigenpair_of_mortality_fixedPoint`,
  `bivarInterpolate_example2Eigenfun`.
* **Example 3**: `example3C`, `example3Kernel`, `example3ConstC`,
  `example3Beta`, `example3R0`, `example3Eigenfun`,
  `example3ConstC_pos`, `example3R0_pos`, `example3R0_eq`,
  `example3R0_bounds`, `example3Eigenfun_nonneg`, `example3Eigenfun_pos`,
  `contDiffOn_three_example3Eigenfun`, `not_contDiffOn_four_rpow_seven_halves`,
  `not_contDiffOn_four_example3Eigenfun`, `integral_example3Eigenfun`,
  `example3_corner_compat`, `inTwoStructDomain_example3Eigenfun`,
  `twoStructMortalityOp_example3Eigenfun`, `twoStructBirthOp_example3Kernel`,
  `twoStructBirthOp_example3Eigenfun_eq_r0_mul_mortality`,
  `example3_unique_eigenpair_of_mortality_fixedPoint`,
  `bivarInterpolate_example3Eigenfun`.

## Source correspondence

Corresponds to Section 4.2 (`\label{s_tests}`, Table 1 `\label{t1}`, lines 326–397) of
`R02_CAMWA.tex` (`arXiv:2109.03206v1`):
* Table 1 column 2 and Example 1 (lines 338–362): `example1A` through
  `bivar_interp_error_example1Eigenfun`.
* Table 1 column 3 and Example 2 (lines 338–384): `example2A` through
  `bivarInterpolate_example2Eigenfun`.
* Table 1 column 4 and Example 3 (lines 338–390): `example3C` through
  `bivarInterpolate_example3Eigenfun`.
-/

public section

namespace Papers.arxiv_2109_03206

/-! ### Private analytical helpers for separable integrals, fractional powers, and rank-1 kernels -/

private lemma doubleIntegral_const_mul (x₀ xBar y₀ yBar c : ℝ) (φ : ℝ × ℝ → ℝ) :
    (∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, c * φ (ξ, σ)) =
      c * ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, φ (ξ, σ) := by
  simp_rw [intervalIntegral.integral_const_mul]

private lemma doubleIntegral_mul (x₀ xBar y₀ yBar : ℝ) (f g : ℝ → ℝ) :
    (∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, f ξ * g σ) =
      (∫ ξ in x₀..xBar, f ξ) * ∫ σ in y₀..yBar, g σ := by
  have hInner : ∀ ξ : ℝ,
      (∫ σ in y₀..yBar, f ξ * g σ) = f ξ * ∫ σ in y₀..yBar, g σ := fun ξ ↦
    intervalIntegral.integral_const_mul (f ξ) g
  simp_rw [hInner, mul_comm _ (∫ σ in y₀..yBar, g σ), intervalIntegral.integral_const_mul]

private lemma twoStructBirthOp_const_kernel (x₀ xBar y₀ yBar : ℝ) (f φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    twoStructBirthOp x₀ xBar y₀ yBar (fun x y _ _ ↦ f (x, y)) φ z =
      f z * ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, φ (ξ, σ) := by
  rw [twoStructBirthOp_apply, doubleIntegral_const_mul]

private lemma mul_rpow_sub_one {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    t * t ^ (p - 1) = t ^ p := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · calc t * t ^ (p - 1) = t ^ (1 + (p - 1)) :=
          (Real.rpow_one_add' ht_pos.le (by linarith)).symm
      _ = t ^ p := by ring_nf

private lemma not_contDiffOn_rpow_Icc {b p : ℝ} {k : ℕ} (hb : 0 < b) (hpk : p < k)
    (hp_ne : (descPochhammer ℝ k).eval p ≠ 0) :
    ¬ ContDiffOn ℝ k (fun y : ℝ ↦ y ^ p) (Set.Icc 0 b) := by
  intro hC
  have hs : UniqueDiffOn ℝ (Set.Icc 0 b) := uniqueDiffOn_Icc hb
  have hcont : ContinuousOn (iteratedDerivWithin k (fun y : ℝ ↦ y ^ p) (Set.Icc 0 b))
      (Set.Icc 0 b) :=
    hC.continuousOn_iteratedDerivWithin le_rfl hs
  let L : ℝ := iteratedDerivWithin k (fun y : ℝ ↦ y ^ p) (Set.Icc 0 b) 0
  have hlim_within : Filter.Tendsto
      (iteratedDerivWithin k (fun y : ℝ ↦ y ^ p) (Set.Icc 0 b))
      (nhdsWithin 0 (Set.Icc 0 b)) (nhds L) :=
    hcont 0 (Set.left_mem_Icc.mpr hb.le)
  have hle : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 (Set.Icc 0 b) :=
    le_inf nhdsWithin_le_nhds
      (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hb) Set.Ioo_subset_Icc_self))
  have hlim_gt : Filter.Tendsto
      (fun y : ℝ ↦ (descPochhammer ℝ k).eval p * y ^ (p - k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    refine (hlim_within.mono_left hle).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv hs (Real.contDiffAt_rpow_const_of_ne hy.1.ne')
        (Set.Ioo_subset_Icc_self hy),
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  have hlim_rpow : Filter.Tendsto (fun y : ℝ ↦ y ^ (p - k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((descPochhammer ℝ k).eval p)⁻¹ * L)) := by
    refine (hlim_gt.const_mul ((descPochhammer ℝ k).eval p)⁻¹).congr fun y ↦ ?_
    exact inv_mul_cancel_left₀ hp_ne (y ^ (p - k))
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hpk)) _ hlim_rpow

private lemma unique_eigenpair_of_mortality_fixedPoint {x₀ xBar y₀ yBar r₀ r : ℝ}
    {M : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {φ₀ φ : ℝ × ℝ → ℝ} {z₀ : ℝ × ℝ}
    (hx : x₀ ≤ xBar) (hy : y₀ ≤ yBar) (hz₀ : z₀ ∈ rectDomain x₀ xBar y₀ yBar)
    (hφ₀_ne : φ₀ z₀ ≠ 0)
    (hInt₀ : (∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, φ₀ (ξ, σ)) = r₀)
    (hM : ∀ z ∈ rectDomain x₀ xBar y₀ yBar, M φ z = φ z)
    (hInt : (∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, φ (ξ, σ)) ≠ 0)
    (hEig : ∀ z ∈ rectDomain x₀ xBar y₀ yBar,
      twoStructBirthOp x₀ xBar y₀ yBar (fun x y _ _ ↦ φ₀ (x, y)) φ z = r * M φ z) :
    r = r₀ ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ rectDomain x₀ xBar y₀ yBar, φ z = (c • φ₀) z := by
  set I : ℝ := ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, φ (ξ, σ)
  have hrel : ∀ z ∈ rectDomain x₀ xBar y₀ yBar, φ₀ z * I = r * φ z := fun z hz ↦ by
    have hb := hEig z hz
    rw [twoStructBirthOp_const_kernel, hM z hz] at hb
    exact hb
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h0 := hrel z₀ hz₀
    rw [hr0, zero_mul] at h0
    exact mul_ne_zero hφ₀_ne hInt h0
  let c : ℝ := I / r
  have hc_ne : c ≠ 0 := div_ne_zero hInt hr_ne
  have hφ_eq : ∀ z ∈ rectDomain x₀ xBar y₀ yBar, φ z = c * φ₀ z := fun z hz ↦ by
    have h := hrel z hz
    dsimp only [c]
    field_simp [hr_ne]
    linarith
  have hI_eq : I = c * r₀ := by
    calc I = ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, φ (ξ, σ) := rfl
      _ = ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, c * φ₀ (ξ, σ) := by
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [Set.uIcc_of_le hx] at hξ
          refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
          rw [Set.uIcc_of_le hy] at hσ
          exact hφ_eq (ξ, σ) (mem_rectDomain_iff.mpr ⟨hξ, hσ⟩)
      _ = c * ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, φ₀ (ξ, σ) := doubleIntegral_const_mul _ _ _ _ _ _
      _ = c * r₀ := by rw [hInt₀]
  have hr_eq : r = r₀ := by
    have hmul : I * r = I * r₀ := by
      calc I * r = (I / r * r₀) * r := by rw [← hI_eq]
        _ = I * r₀ := by field_simp [hr_ne]
    exact mul_left_cancel₀ hInt hmul
  exact ⟨hr_eq, c, hc_ne, fun z hz ↦ by simp [Pi.smul_apply, smul_eq_mul, hφ_eq z hz]⟩

/-! ### Benchmark Example 1: Real-Analytic Eigenfunction on $[0, 1] \times [\pi/6, \pi/4]$ -/

/-- First-variable drift coefficient $a(x, y) = (\cos y) / 3$ for Benchmark Example 1. -/
noncomputable def example1A (_ y : ℝ) : ℝ := Real.cos y / 3
/-- Definitional expansion of `example1A`. -/
theorem example1A_def : example1A = fun _ y ↦ Real.cos y / 3 := by rfl
@[simp, grind =] theorem example1A_apply (x y : ℝ) : example1A x y = Real.cos y / 3 := by rfl

/-- Second-variable drift coefficient $c(x, y) = (\sin y) / 3$ for Benchmark Example 1. -/
noncomputable def example1C (_ y : ℝ) : ℝ := Real.sin y / 3
/-- Definitional expansion of `example1C`. -/
theorem example1C_def : example1C = fun _ y ↦ Real.sin y / 3 := by rfl
@[simp, grind =] theorem example1C_apply (x y : ℝ) : example1C x y = Real.sin y / 3 := by rfl

/-- Mortality rate $\mu(x, y) = (\cos y) / 3$ for Benchmark Example 1. -/
noncomputable def example1Mu (_ y : ℝ) : ℝ := Real.cos y / 3
/-- Definitional expansion of `example1Mu`. -/
theorem example1Mu_def : example1Mu = fun _ y ↦ Real.cos y / 3 := by rfl
@[simp, grind =] theorem example1Mu_apply (x y : ℝ) : example1Mu x y = Real.cos y / 3 := by rfl

/-- Birth kernel $K(x, y, \xi, \sigma) = e^x \cos y \sin y$ for Benchmark Example 1. -/
noncomputable def example1Kernel (x y _ _ : ℝ) : ℝ := Real.exp x * Real.cos y * Real.sin y
/-- Definitional expansion of `example1Kernel`. -/
theorem example1Kernel_def :
    example1Kernel = fun x y _ _ ↦ Real.exp x * Real.cos y * Real.sin y := by rfl
@[simp, grind =]
theorem example1Kernel_apply (x y ξ σ : ℝ) :
    example1Kernel x y ξ σ = Real.exp x * Real.cos y * Real.sin y := by rfl

/-- Boundary normalization constant $C = \frac{2}{(e - 1)(\sqrt{3} - \sqrt{2})}$ for Benchmark
Example 1. -/
noncomputable def example1ConstC : ℝ := 2 / ((Real.exp 1 - 1) * (Real.sqrt 3 - Real.sqrt 2))
/-- Definitional expansion of `example1ConstC`. -/
theorem example1ConstC_def :
    example1ConstC = 2 / ((Real.exp 1 - 1) * (Real.sqrt 3 - Real.sqrt 2)) := by rfl

/-- Bottom-edge boundary kernel $\alpha(x, \xi, \sigma) = C e^x / 2$ for Benchmark Example 1. -/
noncomputable def example1Alpha (x _ _ : ℝ) : ℝ := example1ConstC * Real.exp x / 2
/-- Definitional expansion of `example1Alpha`. -/
theorem example1Alpha_def : example1Alpha = fun x _ _ ↦ example1ConstC * Real.exp x / 2 := by rfl
@[simp, grind =]
theorem example1Alpha_apply (x ξ σ : ℝ) :
    example1Alpha x ξ σ = example1ConstC * Real.exp x / 2 := by rfl

/-- Left-edge boundary kernel $\beta(y, \xi, \sigma) = C \sin y$ for Benchmark Example 1. -/
noncomputable def example1Beta (y _ _ : ℝ) : ℝ := example1ConstC * Real.sin y
/-- Definitional expansion of `example1Beta`. -/
theorem example1Beta_def : example1Beta = fun y _ _ ↦ example1ConstC * Real.sin y := by rfl
@[simp, grind =]
theorem example1Beta_apply (y ξ σ : ℝ) : example1Beta y ξ σ = example1ConstC * Real.sin y := by rfl

/-- Exact basic reproduction number $R_0 = 1 / C$ for Benchmark Example 1. -/
noncomputable def example1R0 : ℝ := 1 / example1ConstC
/-- Definitional expansion of `example1R0`. -/
theorem example1R0_def : example1R0 = 1 / example1ConstC := by rfl

/-- Exact generalized eigenfunction $\phi(x, y) = e^x \sin y$ for Benchmark Example 1. -/
noncomputable def example1Eigenfun (z : ℝ × ℝ) : ℝ := Real.exp z.1 * Real.sin z.2
/-- Definitional expansion of `example1Eigenfun`. -/
theorem example1Eigenfun_def : example1Eigenfun = fun z ↦ Real.exp z.1 * Real.sin z.2 := by rfl
@[simp, grind =]
theorem example1Eigenfun_apply (z : ℝ × ℝ) :
    example1Eigenfun z = Real.exp z.1 * Real.sin z.2 := by rfl

/-- The normalization constant `example1ConstC` is strictly positive. -/
theorem example1ConstC_pos : 0 < example1ConstC := by
  rw [example1ConstC_def]
  have hexp : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hsqrt : 0 < Real.sqrt 3 - Real.sqrt 2 :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  positivity

/-- The basic reproduction number `example1R0` is strictly positive. -/
theorem example1R0_pos : 0 < example1R0 := by
  rw [example1R0_def]; exact one_div_pos.mpr example1ConstC_pos

/-- Closed-form expression $R_0 = (e - 1)(\sqrt{3} - \sqrt{2}) / 2$ for Benchmark Example 1. -/
theorem example1R0_eq :
    example1R0 = (Real.exp 1 - 1) * (Real.sqrt 3 - Real.sqrt 2) / 2 := by
  rw [example1R0_def, example1ConstC_def, one_div_div]

/-- Tight rational enclosure $0.273 < R_0 < 0.274$ for Benchmark Example 1 (confirming in
particular that $R_0 < 1$). -/
theorem example1R0_bounds : 273 / 1000 < example1R0 ∧ example1R0 < 274 / 1000 := by
  rw [example1R0_eq]
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hs3_lo : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (173206 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_lo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (141422 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- Strict positivity of `example1Eigenfun` on the closed rectangular domain
$[0, 1] \times [\pi / 6, \pi / 4]$. -/
theorem example1Eigenfun_pos :
    ∀ z ∈ rectDomain 0 1 (Real.pi / 6) (Real.pi / 4), 0 < example1Eigenfun z := by
  intro z hz
  rw [mem_rectDomain_iff] at hz
  rw [example1Eigenfun_apply]
  have hy_pos : 0 < z.2 := lt_of_lt_of_le (by positivity) hz.2.1
  have hy_lt : z.2 < Real.pi := lt_of_le_of_lt hz.2.2 (by linarith [Real.pi_pos])
  exact mul_pos (Real.exp_pos z.1) (Real.sin_pos_of_pos_of_lt_pi hy_pos hy_lt)

/-- Real-analytic ($C^\omega$, hence $C^\infty$) regularity of `example1Eigenfun` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_example1Eigenfun : ContDiff ℝ ⊤ example1Eigenfun := by
  rw [example1Eigenfun_def]
  exact (Real.contDiff_exp.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)

/-- Double integral identity
$\int_0^1 \int_{\pi/6}^{\pi/4} e^\xi \sin\sigma\,\mathrm{d}\sigma\,\mathrm{d}\xi = R_0$ for
Benchmark Example 1. -/
theorem integral_example1Eigenfun :
    (∫ ξ in (0 : ℝ)..1, ∫ σ in (Real.pi / 6)..(Real.pi / 4), example1Eigenfun (ξ, σ)) =
      example1R0 := by
  simp_rw [example1Eigenfun_apply]
  rw [doubleIntegral_mul, integral_exp, Real.exp_zero, integral_sin, Real.cos_pi_div_six,
    Real.cos_pi_div_four, example1R0_eq]
  ring

/-- Corner compatibility holds identically at $(x_0, y_0) = (0, \pi / 6)$ in Benchmark Example 1
for every density $\phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem example1_corner_compat (φ : ℝ × ℝ → ℝ) :
    twoStructBoundaryY 0 1 (Real.pi / 6) (Real.pi / 4) example1Alpha φ 0 =
      twoStructBoundaryX 0 1 (Real.pi / 6) (Real.pi / 4) example1Beta φ (Real.pi / 6) := by
  rw [twoStructBoundaryY_apply, twoStructBoundaryX_apply]
  have hker : ∀ ξ σ : ℝ, example1Alpha 0 ξ σ = example1Beta (Real.pi / 6) ξ σ := fun _ _ ↦ by
    rw [example1Alpha_apply, example1Beta_apply, Real.exp_zero, Real.sin_pi_div_six]; ring
  simp_rw [hker]

private lemma hasDerivAt_example1Eigenfun_fst (z : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 : ℝ) * example1Eigenfun (x, z.2))
      (Real.exp z.1 * Real.sin z.2) z.1 := by
  have h : (fun x : ℝ ↦ (1 : ℝ) * example1Eigenfun (x, z.2)) =
      fun x : ℝ ↦ Real.exp x * Real.sin z.2 := by ext x; simp
  rw [h]; exact (Real.hasDerivAt_exp z.1).mul_const (Real.sin z.2)

private lemma hasDerivAt_example1Eigenfun_snd (z : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 : ℝ) * example1Eigenfun (z.1, y))
      (Real.exp z.1 * Real.cos z.2) z.2 := by
  have h : (fun y : ℝ ↦ (1 : ℝ) * example1Eigenfun (z.1, y)) =
      fun y : ℝ ↦ Real.exp z.1 * Real.sin y := by ext y; simp
  rw [h]; exact (Real.hasDerivAt_sin z.2).const_mul (Real.exp z.1)

/-- Membership of `example1Eigenfun` in the two-structure operator domain $\mathcal{D}(M)$ on
$[0, 1] \times [\pi / 6, \pi / 4]$. -/
theorem inTwoStructDomain_example1Eigenfun :
    InTwoStructDomain 0 1 (Real.pi / 6) (Real.pi / 4) example1A (fun _ _ ↦ 1) example1C
      (fun _ _ ↦ 1) example1Alpha example1Beta example1Eigenfun := by
  rw [inTwoStructDomain_iff]
  have hcpt := isCompact_rectDomain 0 1 (Real.pi / 6) (Real.pi / 4)
  have hInt : MeasureTheory.IntegrableOn example1Eigenfun
      (rectDomain 0 1 (Real.pi / 6) (Real.pi / 4)) MeasureTheory.volume :=
    contDiff_example1Eigenfun.continuous.continuousOn.integrableOn_compact hcpt
  have hdrift_eq : (fun z : ℝ × ℝ ↦
      example1A z.1 z.2 * deriv (fun x : ℝ ↦ (1 : ℝ) * example1Eigenfun (x, z.2)) z.1 +
        example1C z.1 z.2 * deriv (fun y : ℝ ↦ (1 : ℝ) * example1Eigenfun (z.1, y)) z.2) =
      fun z : ℝ × ℝ ↦ 2 / 3 * Real.exp z.1 * Real.cos z.2 * Real.sin z.2 := by
    ext z
    rw [(hasDerivAt_example1Eigenfun_fst z).deriv, (hasDerivAt_example1Eigenfun_snd z).deriv,
      example1A_apply, example1C_apply]; ring
  have hdrift_cont : Continuous
      (fun z : ℝ × ℝ ↦ 2 / 3 * Real.exp z.1 * Real.cos z.2 * Real.sin z.2) := by fun_prop
  have hc_ne : example1ConstC ≠ 0 := example1ConstC_pos.ne'
  refine ⟨hInt, fun z _ ↦ ⟨(hasDerivAt_example1Eigenfun_fst z).differentiableAt,
      (hasDerivAt_example1Eigenfun_snd z).differentiableAt⟩,
    ?_, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
  · rw [hdrift_eq]; exact hdrift_cont.continuousOn.integrableOn_compact hcpt
  · simp only [twoStructBoundaryY_apply, example1Alpha_apply]
    rw [doubleIntegral_const_mul, integral_example1Eigenfun, example1R0_def, example1Eigenfun_apply,
      Real.sin_pi_div_six]; field_simp [hc_ne]
  · simp only [twoStructBoundaryX_apply, example1Beta_apply]
    rw [doubleIntegral_const_mul, integral_example1Eigenfun, example1R0_def, example1Eigenfun_apply,
      Real.exp_zero]; field_simp [hc_ne]

/-- Exact action of the mortality/transport operator $M$ on `example1Eigenfun`:
$(M\phi)(x, y) = e^x \cos y \sin y$ for every $(x, y) \in \mathbb{R} \times \mathbb{R}$. -/
theorem twoStructMortalityOp_example1Eigenfun (z : ℝ × ℝ) :
    twoStructMortalityOp example1A (fun _ _ ↦ 1) example1C (fun _ _ ↦ 1) example1Mu
        example1Eigenfun z = Real.exp z.1 * Real.cos z.2 * Real.sin z.2 := by
  rw [twoStructMortalityOp_apply, (hasDerivAt_example1Eigenfun_fst z).deriv,
    (hasDerivAt_example1Eigenfun_snd z).deriv, example1A_apply, example1C_apply, example1Mu_apply,
    example1Eigenfun_apply]; ring

/-- Rank-one action of the Benchmark Example 1 birth operator on any density $\phi$:
$(B\phi)(x, y) = e^x \cos y \sin y \int_0^1 \int_{\pi/6}^{\pi/4} \phi(\xi, \sigma)\,
\mathrm{d}\sigma\,\mathrm{d}\xi$. -/
theorem twoStructBirthOp_example1Kernel (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    twoStructBirthOp 0 1 (Real.pi / 6) (Real.pi / 4) example1Kernel φ z =
      Real.exp z.1 * Real.cos z.2 * Real.sin z.2 *
        ∫ ξ in (0 : ℝ)..1, ∫ σ in (Real.pi / 6)..(Real.pi / 4), φ (ξ, σ) := by
  simpa only [example1Kernel_def] using
    twoStructBirthOp_const_kernel 0 1 (Real.pi / 6) (Real.pi / 4)
      (fun w ↦ Real.exp w.1 * Real.cos w.2 * Real.sin w.2) φ z

/-- Generalized eigenvalue identity $B\phi = R_0 M\phi$ for Benchmark Example 1. -/
theorem twoStructBirthOp_example1Eigenfun_eq_r0_mul_mortality (z : ℝ × ℝ) :
    twoStructBirthOp 0 1 (Real.pi / 6) (Real.pi / 4) example1Kernel example1Eigenfun z =
      example1R0 * twoStructMortalityOp example1A (fun _ _ ↦ 1) example1C (fun _ _ ↦ 1) example1Mu
        example1Eigenfun z := by
  rw [twoStructBirthOp_example1Kernel, integral_example1Eigenfun,
    twoStructMortalityOp_example1Eigenfun, mul_comm]

/-- Separable tensor-product factorization of the bivariate Lagrange interpolant of
`example1Eigenfun` on Chebyshev extremal nodes on $[0, 1] \times [\pi / 6, \pi / 4]$. -/
theorem bivarInterpolate_example1Eigenfun (n m : ℕ) (z : ℝ × ℝ) :
    bivarInterpolate (chebyshevExtremalNodes 0 1 n)
        (chebyshevExtremalNodes (Real.pi / 6) (Real.pi / 4) m)
        (fun ij ↦ example1Eigenfun (chebyshevExtremalNodes 0 1 n ij.1,
          chebyshevExtremalNodes (Real.pi / 6) (Real.pi / 4) m ij.2)) z =
      Lagrange.nodalReconstruct (chebyshevExtremalNodes 0 1 n)
          (Real.exp ∘ chebyshevExtremalNodes 0 1 n) z.1 *
        Lagrange.nodalReconstruct (chebyshevExtremalNodes (Real.pi / 6) (Real.pi / 4) m)
          (Real.sin ∘ chebyshevExtremalNodes (Real.pi / 6) (Real.pi / 4) m) z.2 := by
  simpa only [example1Eigenfun_apply] using
    bivarInterpolate_separable (chebyshevExtremalNodes 0 1 n)
      (chebyshevExtremalNodes (Real.pi / 6) (Real.pi / 4) m) Real.exp Real.sin z.1 z.2

/-- Exact univariate error decomposition for Chebyshev extremal interpolation of `example1Eigenfun`
on $[0, 1] \times [\pi / 6, \pi / 4]$. -/
theorem bivar_interp_error_example1Eigenfun (n m : ℕ) (z : ℝ × ℝ) :
    let xNodes := chebyshevExtremalNodes 0 1 n
    let yNodes := chebyshevExtremalNodes (Real.pi / 6) (Real.pi / 4) m
    example1Eigenfun z -
        bivarInterpolate xNodes yNodes (fun ij ↦ example1Eigenfun (xNodes ij.1, yNodes ij.2)) z =
      univarInterpError xNodes Real.exp z.1 * Real.sin z.2 +
        Real.exp z.1 * univarInterpError yNodes Real.sin z.2 -
        univarInterpError xNodes Real.exp z.1 * univarInterpError yNodes Real.sin z.2 := by
  intro xNodes yNodes
  simpa only [example1Eigenfun_apply] using
    bivar_separable_interp_error_eq xNodes yNodes Real.exp Real.sin z.1 z.2

/-! ### Benchmark Example 2: $C^2 \setminus C^3$ Eigenfunction on $[0, 1] \times [0, 1]$ -/

/-- First-variable drift coefficient $a(x, y) = 2x / 15$ for Benchmark Example 2. -/
noncomputable def example2A (x _ : ℝ) : ℝ := 2 * x / 15
/-- Definitional expansion of `example2A`. -/
theorem example2A_def : example2A = fun x _ ↦ 2 * x / 15 := by rfl
@[simp, grind =] theorem example2A_apply (x y : ℝ) : example2A x y = 2 * x / 15 := by rfl

/-- Second-variable drift coefficient $c(x, y) = y / 8$ for Benchmark Example 2. -/
noncomputable def example2C (_ y : ℝ) : ℝ := y / 8
/-- Definitional expansion of `example2C`. -/
theorem example2C_def : example2C = fun _ y ↦ y / 8 := by rfl
@[simp, grind =] theorem example2C_apply (x y : ℝ) : example2C x y = y / 8 := by rfl

/-- Constant mortality rate $\mu(x, y) = 1 / 3$ for Benchmark Example 2. -/
noncomputable def example2Mu (_ _ : ℝ) : ℝ := 1 / 3
/-- Definitional expansion of `example2Mu`. -/
theorem example2Mu_def : example2Mu = fun _ _ ↦ 1 / 3 := by rfl
@[simp, grind =] theorem example2Mu_apply (x y : ℝ) : example2Mu x y = 1 / 3 := by rfl

/-- Birth kernel $K(x, y, \xi, \sigma) = x^{5/2} y^{8/3}$ for Benchmark Example 2. -/
noncomputable def example2Kernel (x y _ _ : ℝ) : ℝ := x ^ (5 / 2 : ℝ) * y ^ (8 / 3 : ℝ)
/-- Definitional expansion of `example2Kernel`. -/
theorem example2Kernel_def :
    example2Kernel = fun x y _ _ ↦ x ^ (5 / 2 : ℝ) * y ^ (8 / 3 : ℝ) := by rfl
@[simp, grind =]
theorem example2Kernel_apply (x y ξ σ : ℝ) :
    example2Kernel x y ξ σ = x ^ (5 / 2 : ℝ) * y ^ (8 / 3 : ℝ) := by rfl

/-- Exact basic reproduction number $R_0 = 6 / 77$ for Benchmark Example 2. -/
noncomputable def example2R0 : ℝ := 6 / 77
/-- Definitional expansion of `example2R0`. -/
theorem example2R0_def : example2R0 = 6 / 77 := by rfl

/-- Exact generalized eigenfunction $\phi(x, y) = x^{5/2} y^{8/3}$ for Benchmark Example 2. -/
noncomputable def example2Eigenfun (z : ℝ × ℝ) : ℝ := z.1 ^ (5 / 2 : ℝ) * z.2 ^ (8 / 3 : ℝ)
/-- Definitional expansion of `example2Eigenfun`. -/
theorem example2Eigenfun_def :
    example2Eigenfun = fun z ↦ z.1 ^ (5 / 2 : ℝ) * z.2 ^ (8 / 3 : ℝ) := by rfl
@[simp, grind =]
theorem example2Eigenfun_apply (z : ℝ × ℝ) :
    example2Eigenfun z = z.1 ^ (5 / 2 : ℝ) * z.2 ^ (8 / 3 : ℝ) := by rfl

/-- Strict positivity of `example2R0 = 6 / 77`. -/
theorem example2R0_pos : 0 < example2R0 := by rw [example2R0_def]; norm_num

/-- Nonnegativity of `example2Eigenfun` on $[0, 1] \times [0, 1]$. -/
theorem example2Eigenfun_nonneg :
    ∀ z ∈ rectDomain 0 1 0 1, 0 ≤ example2Eigenfun z := by
  intro z hz
  rw [mem_rectDomain_iff] at hz
  rw [example2Eigenfun_apply]
  exact mul_nonneg (Real.rpow_nonneg hz.1.1 _) (Real.rpow_nonneg hz.2.1 _)

/-- Strict positivity of `example2Eigenfun` on the open interior $(0, 1) \times (0, 1)$. -/
theorem example2Eigenfun_pos :
    ∀ z ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 0 < example2Eigenfun z := by
  intro z hz
  rw [example2Eigenfun_apply]
  exact mul_pos (Real.rpow_pos_of_pos hz.1.1 _) (Real.rpow_pos_of_pos hz.2.1 _)

/-- $C^2$ smoothness of `example2Eigenfun` on $[0, 1] \times [0, 1]$ (`2 ≤ 5 / 2` and
`2 ≤ 8 / 3`). -/
theorem contDiffOn_two_example2Eigenfun :
    ContDiffOn ℝ 2 example2Eigenfun (rectDomain 0 1 0 1) := by
  rw [example2Eigenfun_def]
  have h1 : ContDiff ℝ (2 : ℕ) (fun z : ℝ × ℝ ↦ z.1 ^ (5 / 2 : ℝ)) :=
    contDiff_fst.rpow_const_of_le (by norm_num)
  have h2 : ContDiff ℝ (2 : ℕ) (fun z : ℝ × ℝ ↦ z.2 ^ (8 / 3 : ℝ)) :=
    contDiff_snd.rpow_const_of_le (by norm_num)
  exact (h1.mul h2).contDiffOn

/-- Lack of $C^3$ smoothness of $y \mapsto y^{8/3}$ on $[0, 1]$ due to the $y^{-1/3}$ singularity
of the third derivative as $y \to 0^+$. -/
theorem not_contDiffOn_three_rpow_eight_thirds :
    ¬ ContDiffOn ℝ 3 (fun y : ℝ ↦ y ^ (8 / 3 : ℝ)) (Set.Icc 0 1) := by
  refine not_contDiffOn_rpow_Icc (k := 3) zero_lt_one (by norm_num) ?_
  simp [descPochhammer_succ_right]
  norm_num

/-- Sharp smoothness bound for Benchmark Example 2: `example2Eigenfun` is not $C^3$ on
$[0, 1] \times [0, 1]$. -/
theorem not_contDiffOn_three_example2Eigenfun :
    ¬ ContDiffOn ℝ 3 example2Eigenfun (rectDomain 0 1 0 1) := by
  intro hC3
  have hincl : ContDiffOn ℝ 3 (fun y : ℝ ↦ ((1 : ℝ), y)) (Set.Icc 0 1) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hmaps : Set.MapsTo (fun y : ℝ ↦ ((1 : ℝ), y)) (Set.Icc 0 1) (rectDomain 0 1 0 1) :=
    fun _ hy ↦ mem_rectDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, hy⟩
  have hcomp : ContDiffOn ℝ 3 (fun y : ℝ ↦ y ^ (8 / 3 : ℝ)) (Set.Icc 0 1) := by
    refine (hC3.comp hincl hmaps).congr fun y _ ↦ ?_
    simp [Function.comp_apply, example2Eigenfun_apply]
  exact not_contDiffOn_three_rpow_eight_thirds hcomp

private lemma hasDerivAt_example2Eigenfun_fst (z : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 : ℝ) * example2Eigenfun (x, z.2))
      ((5 / 2 : ℝ) * z.1 ^ (5 / 2 - 1 : ℝ) * z.2 ^ (8 / 3 : ℝ)) z.1 := by
  have h : (fun x : ℝ ↦ (1 : ℝ) * example2Eigenfun (x, z.2)) =
      fun x : ℝ ↦ x ^ (5 / 2 : ℝ) * z.2 ^ (8 / 3 : ℝ) := by ext x; simp
  rw [h]; exact (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).mul_const _

private lemma hasDerivAt_example2Eigenfun_snd (z : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 : ℝ) * example2Eigenfun (z.1, y))
      (z.1 ^ (5 / 2 : ℝ) * ((8 / 3 : ℝ) * z.2 ^ (8 / 3 - 1 : ℝ))) z.2 := by
  have h : (fun y : ℝ ↦ (1 : ℝ) * example2Eigenfun (z.1, y)) =
      fun y : ℝ ↦ z.1 ^ (5 / 2 : ℝ) * y ^ (8 / 3 : ℝ) := by ext y; simp
  rw [h]; exact (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).const_mul _

private lemma example2_drift_eq_on {z : ℝ × ℝ} (hz : z ∈ rectDomain 0 1 0 1) :
    example2A z.1 z.2 * deriv (fun x : ℝ ↦ (1 : ℝ) * example2Eigenfun (x, z.2)) z.1 +
        example2C z.1 z.2 * deriv (fun y : ℝ ↦ (1 : ℝ) * example2Eigenfun (z.1, y)) z.2 =
      (2 / 3 : ℝ) * example2Eigenfun z := by
  rw [mem_rectDomain_iff] at hz
  rw [(hasDerivAt_example2Eigenfun_fst z).deriv, (hasDerivAt_example2Eigenfun_snd z).deriv,
    example2A_apply, example2C_apply, example2Eigenfun_apply]
  have hx := mul_rpow_sub_one (p := 5 / 2) hz.1.1 (by norm_num)
  have hy := mul_rpow_sub_one (p := 8 / 3) hz.2.1 (by norm_num)
  calc 2 * z.1 / 15 * (5 / 2 * z.1 ^ (5 / 2 - 1 : ℝ) * z.2 ^ (8 / 3 : ℝ)) +
          z.2 / 8 * (z.1 ^ (5 / 2 : ℝ) * (8 / 3 * z.2 ^ (8 / 3 - 1 : ℝ)))
      = (1 / 3 : ℝ) * (z.1 * z.1 ^ (5 / 2 - 1 : ℝ)) * z.2 ^ (8 / 3 : ℝ) +
          (1 / 3 : ℝ) * z.1 ^ (5 / 2 : ℝ) * (z.2 * z.2 ^ (8 / 3 - 1 : ℝ)) := by ring
    _ = (2 / 3 : ℝ) * (z.1 ^ (5 / 2 : ℝ) * z.2 ^ (8 / 3 : ℝ)) := by rw [hx, hy]; ring

/-- Membership of `example2Eigenfun` in the two-structure operator domain $\mathcal{D}(M)$ on
$[0, 1] \times [0, 1]$ with homogeneous boundary kernels $\alpha = 0$ and $\beta = 0$. -/
theorem inTwoStructDomain_example2Eigenfun :
    InTwoStructDomain 0 1 0 1 example2A (fun _ _ ↦ 1) example2C (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) example2Eigenfun := by
  rw [inTwoStructDomain_iff]
  have hcpt := isCompact_rectDomain 0 1 0 1
  have hcont : ContinuousOn example2Eigenfun (rectDomain 0 1 0 1) :=
    contDiffOn_two_example2Eigenfun.continuousOn
  have hInt : MeasureTheory.IntegrableOn example2Eigenfun (rectDomain 0 1 0 1)
      MeasureTheory.volume := hcont.integrableOn_compact hcpt
  have hdriftInt : MeasureTheory.IntegrableOn
      (fun z ↦ example2A z.1 z.2 * deriv (fun x ↦ (1 : ℝ) * example2Eigenfun (x, z.2)) z.1 +
        example2C z.1 z.2 * deriv (fun y ↦ (1 : ℝ) * example2Eigenfun (z.1, y)) z.2)
      (rectDomain 0 1 0 1) MeasureTheory.volume :=
    ((continuousOn_const.mul hcont).integrableOn_compact hcpt).congr_fun
      (fun _ hz ↦ (example2_drift_eq_on hz).symm) (measurableSet_rectDomain 0 1 0 1)
  refine ⟨hInt, fun z _ ↦ ⟨(hasDerivAt_example2Eigenfun_fst z).differentiableAt,
      (hasDerivAt_example2Eigenfun_snd z).differentiableAt⟩,
    hdriftInt, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
  · simp [example2Eigenfun_apply, twoStructBoundaryY_apply, Real.zero_rpow (by norm_num : _ ≠ 0)]
  · simp [example2Eigenfun_apply, twoStructBoundaryX_apply, Real.zero_rpow (by norm_num : _ ≠ 0)]

/-- Exact mortality fixed-point identity $M\phi = \phi$ on $[0, 1] \times [0, 1]$ for Benchmark
Example 2. -/
theorem twoStructMortalityOp_example2Eigenfun :
    ∀ z ∈ rectDomain 0 1 0 1,
      twoStructMortalityOp example2A (fun _ _ ↦ 1) example2C (fun _ _ ↦ 1) example2Mu
        example2Eigenfun z = example2Eigenfun z := fun z hz ↦ by
  rw [twoStructMortalityOp_apply, example2_drift_eq_on hz, example2Mu_apply]; ring

/-- Double integral identity
$\int_0^1 \int_0^1 \xi^{5/2} \sigma^{8/3}\,\mathrm{d}\sigma\,\mathrm{d}\xi = 6 / 77 = R_0$ for
Benchmark Example 2. -/
theorem integral_example2Eigenfun :
    (∫ ξ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..1, example2Eigenfun (ξ, σ)) = example2R0 := by
  simp_rw [example2Eigenfun_apply]
  rw [doubleIntegral_mul, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), example2R0_def]
  norm_num

/-- Rank-one action of the Benchmark Example 2 birth operator on any density $\phi$:
$(B\phi)(x, y) = \phi_2(x, y) \int_0^1 \int_0^1 \phi(\xi, \sigma)\,\mathrm{d}\sigma\,\mathrm{d}\xi$.
-/
theorem twoStructBirthOp_example2Kernel (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    twoStructBirthOp 0 1 0 1 example2Kernel φ z =
      example2Eigenfun z * ∫ ξ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..1, φ (ξ, σ) := by
  simpa only [example2Kernel_def, example2Eigenfun_def] using
    twoStructBirthOp_const_kernel 0 1 0 1 example2Eigenfun φ z

/-- Self-reproducing integral formula
$(B\phi)(x, y) = \phi(x, y) \int_0^1 \int_0^1 \phi(\xi, \sigma)\,\mathrm{d}\sigma\,\mathrm{d}\xi$
for `example2Eigenfun`. -/
theorem twoStructBirthOp_example2Eigenfun (z : ℝ × ℝ) :
    twoStructBirthOp 0 1 0 1 example2Kernel example2Eigenfun z =
      example2Eigenfun z * ∫ ξ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..1, example2Eigenfun (ξ, σ) :=
  twoStructBirthOp_example2Kernel example2Eigenfun z

/-- Generalized eigenvalue identity $B\phi = R_0 M\phi$ on $[0, 1] \times [0, 1]$ for Benchmark
Example 2. -/
theorem twoStructBirthOp_example2Eigenfun_eq_r0_mul_mortality :
    ∀ z ∈ rectDomain 0 1 0 1,
      twoStructBirthOp 0 1 0 1 example2Kernel example2Eigenfun z =
        example2R0 * twoStructMortalityOp example2A (fun _ _ ↦ 1) example2C (fun _ _ ↦ 1) example2Mu
          example2Eigenfun z := fun z hz ↦ by
  rw [twoStructBirthOp_example2Eigenfun, integral_example2Eigenfun,
    twoStructMortalityOp_example2Eigenfun z hz, mul_comm]

/-- Uniqueness of the generalized eigenpair among mortality fixed points in Benchmark Example 2:
if $\phi$ satisfies $M\phi = \phi$ on $[0, 1] \times [0, 1]$ with nonzero integral and
$B\phi = r M\phi$ on $[0, 1] \times [0, 1]$, then $r = 6 / 77$ and $\phi$ is a nonzero scalar
multiple of `example2Eigenfun` on $[0, 1] \times [0, 1]$. -/
theorem example2_unique_eigenpair_of_mortality_fixedPoint {φ : ℝ × ℝ → ℝ} {r : ℝ}
    (hM : ∀ z ∈ rectDomain 0 1 0 1,
      twoStructMortalityOp example2A (fun _ _ ↦ 1) example2C (fun _ _ ↦ 1) example2Mu φ z = φ z)
    (hInt : (∫ ξ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..1, φ (ξ, σ)) ≠ 0)
    (hEig : ∀ z ∈ rectDomain 0 1 0 1,
      twoStructBirthOp 0 1 0 1 example2Kernel φ z =
        r * twoStructMortalityOp example2A (fun _ _ ↦ 1) example2C (fun _ _ ↦ 1) example2Mu φ z) :
    r = example2R0 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ rectDomain 0 1 0 1, φ z = (c • example2Eigenfun) z := by
  have hz₀ : ((1 : ℝ), (1 : ℝ)) ∈ rectDomain 0 1 0 1 :=
    mem_rectDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hne : example2Eigenfun (1, 1) ≠ 0 := by simp [example2Eigenfun_apply]
  exact unique_eigenpair_of_mortality_fixedPoint zero_le_one zero_le_one hz₀ hne
    integral_example2Eigenfun hM hInt hEig

/-- Separable tensor-product factorization of the bivariate Lagrange interpolant of
`example2Eigenfun` on Chebyshev extremal nodes on $[0, 1] \times [0, 1]$. -/
theorem bivarInterpolate_example2Eigenfun (n m : ℕ) (z : ℝ × ℝ) :
    bivarInterpolate (chebyshevExtremalNodes 0 1 n) (chebyshevExtremalNodes 0 1 m)
        (fun ij ↦ example2Eigenfun
          (chebyshevExtremalNodes 0 1 n ij.1, chebyshevExtremalNodes 0 1 m ij.2)) z =
      Lagrange.nodalReconstruct (chebyshevExtremalNodes 0 1 n)
          ((fun x : ℝ ↦ x ^ (5 / 2 : ℝ)) ∘ chebyshevExtremalNodes 0 1 n) z.1 *
        Lagrange.nodalReconstruct (chebyshevExtremalNodes 0 1 m)
          ((fun y : ℝ ↦ y ^ (8 / 3 : ℝ)) ∘ chebyshevExtremalNodes 0 1 m) z.2 := by
  simpa only [example2Eigenfun_apply] using
    bivarInterpolate_separable (chebyshevExtremalNodes 0 1 n) (chebyshevExtremalNodes 0 1 m)
      (fun x : ℝ ↦ x ^ (5 / 2 : ℝ)) (fun y : ℝ ↦ y ^ (8 / 3 : ℝ)) z.1 z.2

/-! ### Benchmark Example 3: $C^3 \setminus C^4$ Eigenfunction on $[0, 1] \times [0, 2]$ -/

/-- Second-variable drift coefficient $c(x, y) = 2y / 7$ for Benchmark Example 3. -/
noncomputable def example3C (_ y : ℝ) : ℝ := 2 * y / 7
/-- Definitional expansion of `example3C`. -/
theorem example3C_def : example3C = fun _ y ↦ 2 * y / 7 := by rfl
@[simp, grind =] theorem example3C_apply (x y : ℝ) : example3C x y = 2 * y / 7 := by rfl

/-- Birth kernel $K(x, y, \xi, \sigma) = e^{-x} y^{7/2}$ for Benchmark Example 3. -/
noncomputable def example3Kernel (x y _ _ : ℝ) : ℝ := Real.exp (-x) * y ^ (7 / 2 : ℝ)
/-- Definitional expansion of `example3Kernel`. -/
theorem example3Kernel_def :
    example3Kernel = fun x y _ _ ↦ Real.exp (-x) * y ^ (7 / 2 : ℝ) := by rfl
@[simp, grind =]
theorem example3Kernel_apply (x y ξ σ : ℝ) :
    example3Kernel x y ξ σ = Real.exp (-x) * y ^ (7 / 2 : ℝ) := by rfl

/-- Boundary normalization constant $C = \frac{9e}{2^{11/2}(e - 1)}$ for Benchmark Example 3. -/
noncomputable def example3ConstC : ℝ :=
  9 * Real.exp 1 / ((2 : ℝ) ^ (11 / 2 : ℝ) * (Real.exp 1 - 1))
/-- Definitional expansion of `example3ConstC`. -/
theorem example3ConstC_def :
    example3ConstC = 9 * Real.exp 1 / ((2 : ℝ) ^ (11 / 2 : ℝ) * (Real.exp 1 - 1)) := by rfl

/-- Left-edge boundary kernel $\beta(y, \xi, \sigma) = C y^{7/2}$ for Benchmark Example 3. -/
noncomputable def example3Beta (y _ _ : ℝ) : ℝ := example3ConstC * y ^ (7 / 2 : ℝ)
/-- Definitional expansion of `example3Beta`. -/
theorem example3Beta_def : example3Beta = fun y _ _ ↦ example3ConstC * y ^ (7 / 2 : ℝ) := by rfl
@[simp, grind =]
theorem example3Beta_apply (y ξ σ : ℝ) :
    example3Beta y ξ σ = example3ConstC * y ^ (7 / 2 : ℝ) := by rfl

/-- Exact basic reproduction number $R_0 = 1 / C$ for Benchmark Example 3. -/
noncomputable def example3R0 : ℝ := 1 / example3ConstC
/-- Definitional expansion of `example3R0`. -/
theorem example3R0_def : example3R0 = 1 / example3ConstC := by rfl

/-- Exact generalized eigenfunction $\phi(x, y) = e^{-x} y^{7/2}$ for Benchmark Example 3. -/
noncomputable def example3Eigenfun (z : ℝ × ℝ) : ℝ := Real.exp (-z.1) * z.2 ^ (7 / 2 : ℝ)
/-- Definitional expansion of `example3Eigenfun`. -/
theorem example3Eigenfun_def :
    example3Eigenfun = fun z ↦ Real.exp (-z.1) * z.2 ^ (7 / 2 : ℝ) := by rfl
@[simp, grind =]
theorem example3Eigenfun_apply (z : ℝ × ℝ) :
    example3Eigenfun z = Real.exp (-z.1) * z.2 ^ (7 / 2 : ℝ) := by rfl

/-- The normalization constant `example3ConstC` is strictly positive. -/
theorem example3ConstC_pos : 0 < example3ConstC := by
  rw [example3ConstC_def]
  have hexp : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  positivity

/-- The basic reproduction number `example3R0` is strictly positive. -/
theorem example3R0_pos : 0 < example3R0 := by
  rw [example3R0_def]; exact one_div_pos.mpr example3ConstC_pos

/-- Closed-form expression $R_0 = 2^{11/2}(e - 1) / (9e)$ for Benchmark Example 3. -/
theorem example3R0_eq :
    example3R0 = (2 : ℝ) ^ (11 / 2 : ℝ) * (Real.exp 1 - 1) / (9 * Real.exp 1) := by
  rw [example3R0_def, example3ConstC_def, one_div_div]

/-- Tight rational enclosure $3.178 < R_0 < 3.179$ for Benchmark Example 3 (confirming in
particular that $R_0 > 1$). -/
theorem example3R0_bounds : 3178 / 1000 < example3R0 ∧ example3R0 < 3179 / 1000 := by
  rw [example3R0_eq]
  have hpow : (2 : ℝ) ^ (11 / 2 : ℝ) = 32 * Real.sqrt 2 := by
    have hsplit : (11 / 2 : ℝ) = (5 : ℕ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    norm_num
  rw [hpow]
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hs2_lo : (1414213 / 1000000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1414214 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : 0 < 9 * Real.exp 1 := by positivity
  rw [lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos]
  constructor <;> nlinarith

/-- Nonnegativity of `example3Eigenfun` on $[0, 1] \times [0, 2]$. -/
theorem example3Eigenfun_nonneg :
    ∀ z ∈ rectDomain 0 1 0 2, 0 ≤ example3Eigenfun z := by
  intro z hz
  rw [mem_rectDomain_iff] at hz
  rw [example3Eigenfun_apply]
  exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hz.2.1 _)

/-- Strict positivity of `example3Eigenfun` on $[0, 1] \times (0, 2]$. -/
theorem example3Eigenfun_pos :
    ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 2, 0 < example3Eigenfun z := by
  intro z hz
  rw [example3Eigenfun_apply]
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hz.2.1 _)

/-- $C^3$ smoothness of `example3Eigenfun` on $[0, 1] \times [0, 2]$ (`3 ≤ 7 / 2`). -/
theorem contDiffOn_three_example3Eigenfun :
    ContDiffOn ℝ 3 example3Eigenfun (rectDomain 0 1 0 2) := by
  rw [example3Eigenfun_def]
  have h1 : ContDiff ℝ (3 : ℕ) (fun z : ℝ × ℝ ↦ Real.exp (-z.1)) :=
    Real.contDiff_exp.comp contDiff_fst.neg
  have h2 : ContDiff ℝ (3 : ℕ) (fun z : ℝ × ℝ ↦ z.2 ^ (7 / 2 : ℝ)) :=
    contDiff_snd.rpow_const_of_le (by norm_num)
  exact (h1.mul h2).contDiffOn

/-- Lack of $C^4$ smoothness of $y \mapsto y^{7/2}$ on $[0, 2]$ due to the $y^{-1/2}$ singularity
of the fourth derivative as $y \to 0^+$. -/
theorem not_contDiffOn_four_rpow_seven_halves :
    ¬ ContDiffOn ℝ 4 (fun y : ℝ ↦ y ^ (7 / 2 : ℝ)) (Set.Icc 0 2) := by
  refine not_contDiffOn_rpow_Icc (k := 4) zero_lt_two (by norm_num) ?_
  simp [descPochhammer_succ_right]
  norm_num

/-- Sharp smoothness bound for Benchmark Example 3: `example3Eigenfun` is not $C^4$ on
$[0, 1] \times [0, 2]$ (hence has strictly higher finite regularity $C^3 \setminus C^4$ than
Benchmark Example 2's $C^2 \setminus C^3$). -/
theorem not_contDiffOn_four_example3Eigenfun :
    ¬ ContDiffOn ℝ 4 example3Eigenfun (rectDomain 0 1 0 2) := by
  intro hC4
  have hincl : ContDiffOn ℝ 4 (fun y : ℝ ↦ ((0 : ℝ), y)) (Set.Icc 0 2) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hmaps : Set.MapsTo (fun y : ℝ ↦ ((0 : ℝ), y)) (Set.Icc 0 2) (rectDomain 0 1 0 2) :=
    fun _ hy ↦ mem_rectDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, hy⟩
  have hcomp : ContDiffOn ℝ 4 (fun y : ℝ ↦ y ^ (7 / 2 : ℝ)) (Set.Icc 0 2) := by
    refine (hC4.comp hincl hmaps).congr fun y _ ↦ ?_
    simp [Function.comp_apply, example3Eigenfun_apply]
  exact not_contDiffOn_four_rpow_seven_halves hcomp

private lemma integral_exp_neg_zero_one :
    (∫ ξ in (0 : ℝ)..1, Real.exp (-ξ)) = (Real.exp 1 - 1) / Real.exp 1 := by
  rw [intervalIntegral.integral_comp_neg, integral_exp, neg_zero, Real.exp_zero, Real.exp_neg]
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [he_ne]

/-- Double integral identity
$\int_0^1 \int_0^2 e^{-\xi} \sigma^{7/2}\,\mathrm{d}\sigma\,\mathrm{d}\xi = R_0$ for Benchmark
Example 3. -/
theorem integral_example3Eigenfun :
    (∫ ξ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..2, example3Eigenfun (ξ, σ)) = example3R0 := by
  simp_rw [example3Eigenfun_apply]
  rw [doubleIntegral_mul, integral_exp_neg_zero_one, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), sub_zero, show (7 / 2 + 1 : ℝ) = 9 / 2 by norm_num, example3R0_eq]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (9 / 2 : ℝ) = (2 : ℝ) ^ (11 / 2 : ℝ) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (9 / 2 : ℝ) = (2 : ℝ) ^ (1 + 9 / 2 : ℝ) :=
          (Real.rpow_one_add' zero_le_two (by norm_num)).symm
      _ = (2 : ℝ) ^ (11 / 2 : ℝ) := by norm_num
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  calc (Real.exp 1 - 1) / Real.exp 1 * ((2 : ℝ) ^ (9 / 2 : ℝ) / (9 / 2))
      = ((2 : ℝ) * (2 : ℝ) ^ (9 / 2 : ℝ)) * (Real.exp 1 - 1) / (9 * Real.exp 1) := by
          field_simp [he_ne]
    _ = (2 : ℝ) ^ (11 / 2 : ℝ) * (Real.exp 1 - 1) / (9 * Real.exp 1) := by rw [h2]

/-- Corner compatibility holds identically at $(x_0, y_0) = (0, 0)$ in Benchmark Example 3 for
every density $\phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ since $0^{7/2} = 0$. -/
theorem example3_corner_compat (φ : ℝ × ℝ → ℝ) :
    twoStructBoundaryY 0 1 0 2 (fun _ _ _ ↦ 0) φ 0 =
      twoStructBoundaryX 0 1 0 2 example3Beta φ 0 := by
  simp [twoStructBoundaryY_apply, twoStructBoundaryX_apply, example3Beta_apply,
    Real.zero_rpow (by norm_num : _ ≠ 0)]

private lemma hasDerivAt_example3Eigenfun_fst (z : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 : ℝ) * example3Eigenfun (x, z.2))
      (-Real.exp (-z.1) * z.2 ^ (7 / 2 : ℝ)) z.1 := by
  have h : (fun x : ℝ ↦ (1 : ℝ) * example3Eigenfun (x, z.2)) =
      fun x : ℝ ↦ Real.exp (-x) * z.2 ^ (7 / 2 : ℝ) := by ext x; simp
  rw [h]
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z.1)) z.1 := by
    simpa using (hasDerivAt_id z.1).neg.exp
  exact hexp.mul_const _

private lemma hasDerivAt_example3Eigenfun_snd (z : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 : ℝ) * example3Eigenfun (z.1, y))
      (Real.exp (-z.1) * ((7 / 2 : ℝ) * z.2 ^ (7 / 2 - 1 : ℝ))) z.2 := by
  have h : (fun y : ℝ ↦ (1 : ℝ) * example3Eigenfun (z.1, y)) =
      fun y : ℝ ↦ Real.exp (-z.1) * y ^ (7 / 2 : ℝ) := by ext y; simp
  rw [h]; exact (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).const_mul _

private lemma example3_drift_eq_zero_on {z : ℝ × ℝ} (hz : z ∈ rectDomain 0 1 0 2) :
    (1 : ℝ) * deriv (fun x : ℝ ↦ (1 : ℝ) * example3Eigenfun (x, z.2)) z.1 +
        example3C z.1 z.2 * deriv (fun y : ℝ ↦ (1 : ℝ) * example3Eigenfun (z.1, y)) z.2 = 0 := by
  rw [mem_rectDomain_iff] at hz
  rw [(hasDerivAt_example3Eigenfun_fst z).deriv, (hasDerivAt_example3Eigenfun_snd z).deriv,
    example3C_apply]
  have hy := mul_rpow_sub_one (p := 7 / 2) hz.2.1 (by norm_num)
  calc 1 * (-Real.exp (-z.1) * z.2 ^ (7 / 2 : ℝ)) +
          2 * z.2 / 7 * (Real.exp (-z.1) * (7 / 2 * z.2 ^ (7 / 2 - 1 : ℝ)))
      = -Real.exp (-z.1) * z.2 ^ (7 / 2 : ℝ) +
          Real.exp (-z.1) * (z.2 * z.2 ^ (7 / 2 - 1 : ℝ)) := by ring
    _ = 0 := by rw [hy]; ring

/-- Membership of `example3Eigenfun` in the two-structure operator domain $\mathcal{D}(M)$ on
$[0, 1] \times [0, 2]$ with $\alpha = 0$ and $\beta(y, \xi, \sigma) = C y^{7/2}$. -/
theorem inTwoStructDomain_example3Eigenfun :
    InTwoStructDomain 0 1 0 2 (fun _ _ ↦ 1) (fun _ _ ↦ 1) example3C (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 0) example3Beta example3Eigenfun := by
  rw [inTwoStructDomain_iff]
  have hcpt := isCompact_rectDomain 0 1 0 2
  have hInt : MeasureTheory.IntegrableOn example3Eigenfun (rectDomain 0 1 0 2)
      MeasureTheory.volume :=
    contDiffOn_three_example3Eigenfun.continuousOn.integrableOn_compact hcpt
  have hdriftInt : MeasureTheory.IntegrableOn
      (fun z ↦ (1 : ℝ) * deriv (fun x ↦ (1 : ℝ) * example3Eigenfun (x, z.2)) z.1 +
        example3C z.1 z.2 * deriv (fun y ↦ (1 : ℝ) * example3Eigenfun (z.1, y)) z.2)
      (rectDomain 0 1 0 2) MeasureTheory.volume :=
    MeasureTheory.integrableOn_zero.congr_fun
      (fun _ hz ↦ (example3_drift_eq_zero_on hz).symm) (measurableSet_rectDomain 0 1 0 2)
  have hc_ne : example3ConstC ≠ 0 := example3ConstC_pos.ne'
  refine ⟨hInt, fun z _ ↦ ⟨(hasDerivAt_example3Eigenfun_fst z).differentiableAt,
      (hasDerivAt_example3Eigenfun_snd z).differentiableAt⟩,
    hdriftInt, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
  · simp [example3Eigenfun_apply, twoStructBoundaryY_apply, Real.zero_rpow (by norm_num : _ ≠ 0)]
  · simp only [twoStructBoundaryX_apply, example3Beta_apply]
    rw [doubleIntegral_const_mul, integral_example3Eigenfun, example3R0_def,
      example3Eigenfun_apply, neg_zero, Real.exp_zero, one_mul]; field_simp [hc_ne]

/-- Exact mortality fixed-point identity $M\phi = \phi$ on $[0, 1] \times [0, 2]$ for Benchmark
Example 3. -/
theorem twoStructMortalityOp_example3Eigenfun :
    ∀ z ∈ rectDomain 0 1 0 2,
      twoStructMortalityOp (fun _ _ ↦ 1) (fun _ _ ↦ 1) example3C (fun _ _ ↦ 1) (fun _ _ ↦ 1)
        example3Eigenfun z = example3Eigenfun z := fun z hz ↦ by
  rw [twoStructMortalityOp_apply, example3_drift_eq_zero_on hz, zero_add, one_mul]

/-- Rank-one action of the Benchmark Example 3 birth operator on any density $\phi$:
$(B\phi)(x, y) = \phi_3(x, y) \int_0^1 \int_0^2 \phi(\xi, \sigma)\,\mathrm{d}\sigma\,\mathrm{d}\xi$.
-/
theorem twoStructBirthOp_example3Kernel (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    twoStructBirthOp 0 1 0 2 example3Kernel φ z =
      example3Eigenfun z * ∫ ξ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..2, φ (ξ, σ) := by
  simpa only [example3Kernel_def, example3Eigenfun_def] using
    twoStructBirthOp_const_kernel 0 1 0 2 example3Eigenfun φ z

/-- Generalized eigenvalue identity $B\phi = R_0 M\phi$ on $[0, 1] \times [0, 2]$ for Benchmark
Example 3. -/
theorem twoStructBirthOp_example3Eigenfun_eq_r0_mul_mortality :
    ∀ z ∈ rectDomain 0 1 0 2,
      twoStructBirthOp 0 1 0 2 example3Kernel example3Eigenfun z =
        example3R0 * twoStructMortalityOp (fun _ _ ↦ 1) (fun _ _ ↦ 1) example3C (fun _ _ ↦ 1)
          (fun _ _ ↦ 1) example3Eigenfun z := fun z hz ↦ by
  rw [twoStructBirthOp_example3Kernel, integral_example3Eigenfun,
    twoStructMortalityOp_example3Eigenfun z hz, mul_comm]

/-- Uniqueness of the generalized eigenpair among mortality fixed points in Benchmark Example 3:
if $\phi$ satisfies $M\phi = \phi$ on $[0, 1] \times [0, 2]$ with nonzero integral and
$B\phi = r M\phi$ on $[0, 1] \times [0, 2]$, then $r = R_0$ and $\phi$ is a nonzero scalar multiple
of `example3Eigenfun` on $[0, 1] \times [0, 2]$. -/
theorem example3_unique_eigenpair_of_mortality_fixedPoint {φ : ℝ × ℝ → ℝ} {r : ℝ}
    (hM : ∀ z ∈ rectDomain 0 1 0 2,
      twoStructMortalityOp (fun _ _ ↦ 1) (fun _ _ ↦ 1) example3C (fun _ _ ↦ 1) (fun _ _ ↦ 1) φ z =
        φ z)
    (hInt : (∫ ξ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..2, φ (ξ, σ)) ≠ 0)
    (hEig : ∀ z ∈ rectDomain 0 1 0 2,
      twoStructBirthOp 0 1 0 2 example3Kernel φ z =
        r * twoStructMortalityOp (fun _ _ ↦ 1) (fun _ _ ↦ 1) example3C (fun _ _ ↦ 1)
          (fun _ _ ↦ 1) φ z) :
    r = example3R0 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ rectDomain 0 1 0 2, φ z = (c • example3Eigenfun) z := by
  have hz₀ : ((0 : ℝ), (1 : ℝ)) ∈ rectDomain 0 1 0 2 :=
    mem_rectDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, by norm_num⟩⟩
  have hne : example3Eigenfun (0, 1) ≠ 0 := by simp [example3Eigenfun_apply]
  exact unique_eigenpair_of_mortality_fixedPoint zero_le_one zero_le_two hz₀ hne
    integral_example3Eigenfun hM hInt hEig

/-- Separable tensor-product factorization of the bivariate Lagrange interpolant of
`example3Eigenfun` on Chebyshev extremal nodes on $[0, 1] \times [0, 2]$. -/
theorem bivarInterpolate_example3Eigenfun (n m : ℕ) (z : ℝ × ℝ) :
    bivarInterpolate (chebyshevExtremalNodes 0 1 n) (chebyshevExtremalNodes 0 2 m)
        (fun ij ↦ example3Eigenfun
          (chebyshevExtremalNodes 0 1 n ij.1, chebyshevExtremalNodes 0 2 m ij.2)) z =
      Lagrange.nodalReconstruct (chebyshevExtremalNodes 0 1 n)
          ((fun x : ℝ ↦ Real.exp (-x)) ∘ chebyshevExtremalNodes 0 1 n) z.1 *
        Lagrange.nodalReconstruct (chebyshevExtremalNodes 0 2 m)
          ((fun y : ℝ ↦ y ^ (7 / 2 : ℝ)) ∘ chebyshevExtremalNodes 0 2 m) z.2 := by
  simpa only [example3Eigenfun_apply] using
    bivarInterpolate_separable (chebyshevExtremalNodes 0 1 n) (chebyshevExtremalNodes 0 2 m)
      (fun x : ℝ ↦ Real.exp (-x)) (fun y : ℝ ↦ y ^ (7 / 2 : ℝ)) z.1 z.2

end Papers.arxiv_2109_03206

end
