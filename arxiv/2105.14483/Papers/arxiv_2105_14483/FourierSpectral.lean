module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez, Sabrina Francesca
   Pellegrino, "Computation of Eigenvalues for Nonlocal Models by Spectral Methods",
   arXiv:2105.14483v2, https://arxiv.org/abs/2105.14483. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spectral Approximation by Fourier Trigonometric Polynomials

Formalization of Section 3 (Fourier multipliers) and Subsection 3.2 (spectral approximation by
Fourier trigonometric polynomials, anti-diagonal Galerkin matrices, and positive semidefiniteness)
of Lopez and Pellegrino (arXiv:2105.14483v2) under standard Lean axioms. Discrete Fourier
quadrature and eigenvalue convergence are formalized in `FourierSpectralConvergence.lean`.

## Main declarations

- **Continuous Fourier multipliers and periodic operator**:
  `horizonMass`, `fourierCosineMoment`, `peridynamicFourierMultiplier`,
  `tendsto_peridynamicFourierMultiplier_atTop`, `periodicPeridynamicOp`,
  `periodicPeridynamicOpReal`, `circlePeridynamicOp`, `fourierMode`,
  `neg_periodicPeridynamicOp_fourierMode`, `neg_periodicPeridynamicOpReal_cos`,
  `neg_periodicPeridynamicOpReal_sin`, `cos_sin_linearIndependent_Icc`.
- **Fourier Galerkin matrix system and anti-diagonal diagonalization**:
  `FourierModeIdx`, `fourierTrigSeries`, `IsHermitianCoeffs`,
  `forall_im_fourierTrigSeries_eq_zero_iff`, `fourierMassMatrix`, `fourierStiffnessMatrix`,
  `inv_fourierMassMatrix_mul_fourierStiffnessMatrix`,
  `posSemidef_inv_fourierMassMatrix_mul_fourierStiffnessMatrix`,
  `not_posDef_inv_fourierMassMatrix_mul_fourierStiffnessMatrix`,
  `nonperiodicStiffnessEntry`, `smoothQuarticKernel`, `nonperiodicStiffnessEntry_one_neg_one_ne`.

## Source correspondence

From `Computation_of_eigenvalues_Lopez-Pellegrino_V2.tex`
(`arXiv:2105.14483v2`, Section 3 & Subsection 3.2 `\label{sec:Fourier}`, lines 441–446 and
786–880):
- `\eqref{eq:Fouriermultip}` (lines 441–446): `horizonMass`, `fourierCosineMoment`,
  `peridynamicFourierMultiplier`, `tendsto_peridynamicFourierMultiplier_atTop`,
  `neg_periodicPeridynamicOp_fourierMode`.
- `\eqref{eq:trig}` and `\eqref{eq:Ftransftrig}` (lines 791–803): `fourierMode`,
  `fourierTrigSeries`, `IsHermitianCoeffs`, `forall_im_fourierTrigSeries_eq_zero_iff`.
- Anti-diagonal matrices $A, M$ and $M^{-1} A$ (lines 832–868): `fourierMassMatrix`,
  `fourierStiffnessMatrix`, `inv_fourierMassMatrix_mul_fourierStiffnessMatrix`,
  `posSemidef_inv_fourierMassMatrix_mul_fourierStiffnessMatrix`,
  `not_posDef_inv_fourierMassMatrix_mul_fourierStiffnessMatrix`,
  `cos_sin_linearIndependent_Icc`.

## Formalization notes

- **Periodic vs. non-periodic domain in lines 833–836**: the anti-diagonal formula
  $a_{hk} = 2\pi(\beta - \gamma_h)\delta_{h,-k}$ holds for the periodic wrap-around operator on
  $\mathbb{R} / 2\pi\mathbb{Z}$ with $\gamma_h = \int_{-\delta}^{\delta} C(y)\cos(hy)\,dy$, not
  for the literal truncated domain $\Omega \cap B_\delta(x)$ on $[0, 2\pi]$ or the half-range
  integral $\Omega \cap B_\delta(0)$ written in line 834
  (`nonperiodicStiffnessEntry_one_neg_one_ne`).
- **Zero mode in line 855**: `M⁻¹ * A` is diagonal positive semidefinite rather than strictly
  positive definite because the constant mode $h = 0$ has eigenvalue $\lambda_0 = 0$
  (`not_posDef_inv_fourierMassMatrix_mul_fourierStiffnessMatrix`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2105_14483

open Complex Filter MeasureTheory Set intervalIntegral
open scoped BigOperators ComplexConjugate ComplexOrder FourierTransform Real Topology

/-! ### 1. Continuous Fourier Multipliers and Periodic Peridynamic Operator -/

section ContinuousMultipliers

/-- Horizon mass $\beta = \int_{-\delta}^{\delta} C(y)\,dy$ of a micromodulus kernel `C` with
horizon `δ`. -/
def horizonMass (δ : ℝ) (C : ℝ → ℝ) : ℝ :=
  ∫ y in (-δ)..δ, C y

/-- Definitional unfolding of `horizonMass`. -/
theorem horizonMass_def (δ : ℝ) (C : ℝ → ℝ) :
    horizonMass δ C = ∫ y in (-δ)..δ, C y := rfl

/-- Cosine Fourier moment $\gamma_\nu = \int_{-\delta}^{\delta} C(y) \cos(\nu y)\,dy$ of a
micromodulus kernel `C` at frequency `ν`. -/
def fourierCosineMoment (δ : ℝ) (C : ℝ → ℝ) (ν : ℝ) : ℝ :=
  ∫ y in (-δ)..δ, C y * Real.cos (ν * y)

/-- Definitional unfolding of `fourierCosineMoment`. -/
theorem fourierCosineMoment_def (δ : ℝ) (C : ℝ → ℝ) (ν : ℝ) :
    fourierCosineMoment δ C ν = ∫ y in (-δ)..δ, C y * Real.cos (ν * y) := rfl

/-- Exact Fourier multiplier $\lambda(\nu) = \int_{-\delta}^{\delta} C(y)(1 - \cos(\nu y))\,dy$
of the periodic linear peridynamic operator. -/
def peridynamicFourierMultiplier (δ : ℝ) (C : ℝ → ℝ) (ν : ℝ) : ℝ :=
  ∫ y in (-δ)..δ, C y * (1 - Real.cos (ν * y))

/-- Definitional unfolding of `peridynamicFourierMultiplier`. -/
theorem peridynamicFourierMultiplier_def (δ : ℝ) (C : ℝ → ℝ) (ν : ℝ) :
    peridynamicFourierMultiplier δ C ν = ∫ y in (-δ)..δ, C y * (1 - Real.cos (ν * y)) := rfl

@[simp, grind =]
theorem fourierCosineMoment_zero (δ : ℝ) (C : ℝ → ℝ) :
    fourierCosineMoment δ C 0 = horizonMass δ C := by
  simp [fourierCosineMoment_def, horizonMass_def]

@[simp, grind =]
theorem fourierCosineMoment_neg (δ : ℝ) (C : ℝ → ℝ) (ν : ℝ) :
    fourierCosineMoment δ C (-ν) = fourierCosineMoment δ C ν := by
  simp only [fourierCosineMoment_def, neg_mul, Real.cos_neg]

@[simp, grind =]
theorem peridynamicFourierMultiplier_zero (δ : ℝ) (C : ℝ → ℝ) :
    peridynamicFourierMultiplier δ C 0 = 0 := by
  simp [peridynamicFourierMultiplier_def]

@[simp, grind =]
theorem peridynamicFourierMultiplier_neg (δ : ℝ) (C : ℝ → ℝ) (ν : ℝ) :
    peridynamicFourierMultiplier δ C (-ν) = peridynamicFourierMultiplier δ C ν := by
  simp only [peridynamicFourierMultiplier_def, neg_mul, Real.cos_neg]

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun y : ℝ ↦ (f y : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

/-- When `C` is interval-integrable on `[-δ, δ]`, the Fourier multiplier decomposes as
`horizonMass δ C - fourierCosineMoment δ C ν`. -/
theorem peridynamicFourierMultiplier_eq_sub {δ : ℝ} {C : ℝ → ℝ}
    (hC : IntervalIntegrable C volume (-δ) δ) (ν : ℝ) :
    peridynamicFourierMultiplier δ C ν = horizonMass δ C - fourierCosineMoment δ C ν := by
  have hcos : IntervalIntegrable (fun y : ℝ ↦ C y * Real.cos (ν * y)) volume (-δ) δ :=
    hC.mul_continuousOn
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  rw [peridynamicFourierMultiplier_def, horizonMass_def, fourierCosineMoment_def]
  simp_rw [mul_sub, mul_one]
  exact intervalIntegral.integral_sub hC hcos

/-- For an even kernel, `horizonMass δ C` equals twice the half-horizon integral over `[0, δ]`. -/
theorem horizonMass_eq_two_mul_of_even {δ : ℝ} (hδ : 0 ≤ δ) {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) :
    horizonMass δ C = 2 * ∫ y in (0 : ℝ)..δ, C y := by
  have h0d : IntervalIntegrable C volume 0 δ :=
    hC.mono_set (Set.uIcc_subset_uIcc (by simp [hδ]) (by simp))
  have hn0 : IntervalIntegrable C volume (-δ) 0 :=
    hC.mono_set (Set.uIcc_subset_uIcc (by simp) (by simp [hδ]))
  have hleft : ∫ y in (-δ)..0, C y = ∫ y in (0 : ℝ)..δ, C y := by
    have hcomp := intervalIntegral.integral_comp_neg C (a := (0 : ℝ)) (b := δ)
    simpa [hEven.eq] using hcomp.symm
  rw [horizonMass_def, ← intervalIntegral.integral_add_adjacent_intervals hn0 h0d, hleft]
  ring

/-- Nonnegativity of `horizonMass` for a nonnegative kernel on `[-δ, δ]` (`0 ≤ δ`). -/
theorem horizonMass_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {C : ℝ → ℝ}
    (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y) : 0 ≤ horizonMass δ C :=
  intervalIntegral.integral_nonneg (by linarith) hnonneg

/-- Strict positivity of `horizonMass` for a continuous nonnegative kernel on `[-δ, δ]` (`0 < δ`)
with at least one strictly positive value. -/
theorem horizonMass_pos {δ : ℝ} (hδ : 0 < δ) {C : ℝ → ℝ}
    (hcont : ContinuousOn C (Set.Icc (-δ) δ)) (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y)
    (hpos : ∃ y₀ ∈ Set.Icc (-δ) δ, 0 < C y₀) : 0 < horizonMass δ C :=
  intervalIntegral.integral_pos (by linarith) hcont
    (fun y hy ↦ hnonneg y (Ioc_subset_Icc_self hy)) hpos

/-- Nonnegativity of `peridynamicFourierMultiplier` for a nonnegative kernel on `[-δ, δ]`. -/
theorem peridynamicFourierMultiplier_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {C : ℝ → ℝ}
    (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y) (ν : ℝ) :
    0 ≤ peridynamicFourierMultiplier δ C ν :=
  intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
    mul_nonneg (hnonneg y hy) (sub_nonneg.2 (Real.cos_le_one _))

/-- Absolute bound `|fourierCosineMoment δ C ν| ≤ horizonMass δ C` for a nonnegative
interval-integrable kernel. -/
theorem abs_fourierCosineMoment_le {δ : ℝ} (hδ : 0 ≤ δ) {C : ℝ → ℝ}
    (hC : IntervalIntegrable C volume (-δ) δ) (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y)
    (ν : ℝ) :
    |fourierCosineMoment δ C ν| ≤ horizonMass δ C := by
  have hcos : IntervalIntegrable (fun y : ℝ ↦ C y * Real.cos (ν * y)) volume (-δ) δ :=
    hC.mul_continuousOn
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have h1 : |fourierCosineMoment δ C ν| ≤ ∫ y in (-δ)..δ, |C y * Real.cos (ν * y)| := by
    rw [fourierCosineMoment_def]
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun y : ℝ ↦ C y * Real.cos (ν * y)) (by linarith)
  refine h1.trans (intervalIntegral.integral_mono_on (by linarith)
    (IntervalIntegrable.abs hcos) hC fun y hy ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hnonneg y hy)]
  exact mul_le_of_le_one_right (hnonneg y hy) (Real.abs_cos_le_one _)

/-- Upper bound `peridynamicFourierMultiplier δ C ν ≤ 2 * horizonMass δ C` for a nonnegative
interval-integrable kernel. -/
theorem peridynamicFourierMultiplier_le_two_mul_horizonMass {δ : ℝ} (hδ : 0 ≤ δ) {C : ℝ → ℝ}
    (hC : IntervalIntegrable C volume (-δ) δ) (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y)
    (ν : ℝ) :
    peridynamicFourierMultiplier δ C ν ≤ 2 * horizonMass δ C := by
  rw [peridynamicFourierMultiplier_eq_sub hC]
  linarith [(abs_le.mp (abs_fourierCosineMoment_le hδ hC hnonneg ν)).1]

private lemma integral_one_add_sign_cos_pos {δ : ℝ} (hδ : 0 < δ) {C : ℝ → ℝ}
    (hcont : ContinuousOn C (Set.Icc (-δ) δ)) (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y)
    (hpos : ∃ y₀ ∈ Set.Ioo (-δ) δ, 0 < C y₀) {ν : ℝ} (hν : ν ≠ 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    0 < ∫ y in (-δ)..δ, C y * (1 + s * Real.cos (ν * y)) := by
  obtain ⟨y₀, hy₀_mem, hy₀_pos⟩ := hpos
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ Set.Ioo (-δ) δ ∧ 0 < C y :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hy₀_mem)
      ((hcont.continuousAt (Icc_mem_nhds hy₀_mem.1 hy₀_mem.2)).eventually (lt_mem_nhds hy₀_pos))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min (r / 2) (Real.pi / (2 * |ν|))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt : t < r := (min_le_left _ _).trans_lt (by linarith)
  have hvt_pos : 0 < |ν| * t := mul_pos (abs_pos.mpr hν) ht_pos
  have hvt_le : |ν| * t ≤ Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans_eq
      (by field_simp [abs_ne_zero.mpr hν])
  have hs_abs : ∀ c : ℝ, |c| ≤ 1 → 0 ≤ 1 + s * c := fun c hc ↦ by
    rcases hs with rfl | rfl <;> linarith [(abs_le.mp hc).1, (abs_le.mp hc).2]
  have hgcont : ContinuousOn (fun y : ℝ ↦ C y * (1 + s * Real.cos (ν * y))) (Set.Icc (-δ) δ) :=
    hcont.mul (Continuous.continuousOn (by fun_prop))
  have hgnonneg : ∀ y ∈ Set.Ioc (-δ) δ, 0 ≤ C y * (1 + s * Real.cos (ν * y)) := fun y hy ↦
    mul_nonneg (hnonneg y (Ioc_subset_Icc_self hy)) (hs_abs _ (Real.abs_cos_le_one _))
  refine intervalIntegral.integral_pos (by linarith) hgcont hgnonneg ?_
  by_cases h0 : 0 < 1 + s * Real.cos (ν * y₀)
  · exact ⟨y₀, Ioo_subset_Icc_self hy₀_mem, mul_pos hy₀_pos h0⟩
  · have hcos_eq : s * Real.cos (ν * y₀) = -1 := by
      linarith [hs_abs _ (Real.abs_cos_le_one (ν * y₀))]
    have hcos_sq : Real.cos (ν * y₀) ^ 2 = 1 := by rcases hs with rfl | rfl <;> nlinarith
    have hsin0 : Real.sin (ν * y₀) = 0 := by
      have hsq := Real.sin_sq_add_cos_sq (ν * y₀)
      rw [hcos_sq] at hsq; nlinarith
    obtain ⟨hy1_mem, hy1_pos⟩ := hr (y := y₀ + t)
      (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt)
    have hanti : Real.cos (|ν| * t) < 1 := by
      simpa only [Real.cos_zero] using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hvt_pos.le, hvt_le.trans (by linarith [Real.pi_pos])⟩ hvt_pos
    have hcos_shift : s * Real.cos (ν * (y₀ + t)) = -Real.cos (|ν| * t) := by
      rw [mul_add, Real.cos_add, hsin0, zero_mul, sub_zero, ← mul_assoc, hcos_eq, neg_one_mul,
        ← Real.cos_abs (ν * t), abs_mul, abs_of_pos ht_pos]
    exact ⟨y₀ + t, Ioo_subset_Icc_self hy1_mem, mul_pos hy1_pos (by linarith)⟩

/-- Strict positivity of `peridynamicFourierMultiplier δ C ν` at any nonzero frequency `ν ≠ 0`
when `C` is continuous and nonnegative on `[-δ, δ]` (`0 < δ`) and strictly positive somewhere in
`(-δ, δ)`. -/
theorem peridynamicFourierMultiplier_pos {δ : ℝ} (hδ : 0 < δ) {C : ℝ → ℝ}
    (hcont : ContinuousOn C (Set.Icc (-δ) δ)) (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y)
    (hpos : ∃ y₀ ∈ Set.Ioo (-δ) δ, 0 < C y₀) {ν : ℝ} (hν : ν ≠ 0) :
    0 < peridynamicFourierMultiplier δ C ν := by
  simpa only [peridynamicFourierMultiplier_def, neg_one_mul, ← sub_eq_add_neg] using
    integral_one_add_sign_cos_pos hδ hcont hnonneg hpos hν (Or.inr rfl)

/-- Strict upper bound `peridynamicFourierMultiplier δ C ν < 2 * horizonMass δ C` for a
continuous nonnegative kernel on `[-δ, δ]` (`0 < δ`) strictly positive somewhere in `(-δ, δ)`. -/
theorem peridynamicFourierMultiplier_lt_two_mul_horizonMass {δ : ℝ} (hδ : 0 < δ) {C : ℝ → ℝ}
    (hcont : ContinuousOn C (Set.Icc (-δ) δ)) (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y)
    (hpos : ∃ y₀ ∈ Set.Ioo (-δ) δ, 0 < C y₀) (ν : ℝ) :
    peridynamicFourierMultiplier δ C ν < 2 * horizonMass δ C := by
  have hC : IntervalIntegrable C volume (-δ) δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hcont.integrableOn_Icc
  by_cases hν : ν = 0
  · subst hν
    obtain ⟨y₀, hy₀_mem, hy₀_pos⟩ := hpos
    rw [peridynamicFourierMultiplier_zero]
    linarith [horizonMass_pos hδ hcont hnonneg ⟨y₀, Ioo_subset_Icc_self hy₀_mem, hy₀_pos⟩]
  · have hpos_int := integral_one_add_sign_cos_pos hδ hcont hnonneg hpos hν (Or.inl rfl)
    have hcos : IntervalIntegrable (fun y : ℝ ↦ C y * Real.cos (ν * y)) volume (-δ) δ :=
      hC.mul_continuousOn
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
    have hsum : ∫ y in (-δ)..δ, C y * (1 + 1 * Real.cos (ν * y)) =
        horizonMass δ C + fourierCosineMoment δ C ν := by
      simp_rw [one_mul, mul_add, mul_one]
      exact intervalIntegral.integral_add hC hcos
    rw [peridynamicFourierMultiplier_eq_sub hC]
    linarith

/-- **Riemann–Lebesgue decay of cosine moments**: for `0 ≤ δ` and `C` interval-integrable on
`[-δ, δ]`, `fourierCosineMoment δ C ν → 0` as `ν → ∞`. -/
theorem tendsto_fourierCosineMoment_atTop {δ : ℝ} (hδ : 0 ≤ δ) {C : ℝ → ℝ}
    (hC : IntervalIntegrable C volume (-δ) δ) :
    Tendsto (fourierCosineMoment δ C) atTop (𝓝 0) := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (-δ) δ) (fun y : ℝ ↦ (C y : ℂ))
  have hf_int : Integrable f volume := by
    have hC' : IntegrableOn (fun y : ℝ ↦ (C y : ℂ)) (Set.Ioc (-δ) δ) volume := by
      have hC_comp := intervalIntegrable_ofReal hC
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hC_comp
    exact (integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mp
      (hC'.congr_fun (fun y hy ↦ (Set.indicator_of_mem hy (fun t : ℝ ↦ (C t : ℂ))).symm)
        measurableSet_Ioc)
  have hfreq : Tendsto (fun ν : ℝ ↦ -(ν / (2 * Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))).mono_right
      atBot_le_cocompact
  have hre : Tendsto (fun ν : ℝ ↦ (∫ y : ℝ, 𝐞 (-(y * (-(ν / (2 * Real.pi))))) • f y).re)
      atTop (𝓝 0) := by
    have hcomp := (Complex.continuous_re.tendsto 0).comp
      ((Real.tendsto_integral_exp_smul_cocompact f).comp hfreq)
    exact hcomp.congr fun ν ↦ by simp only [Function.comp_apply, mul_neg, neg_neg]
  refine hre.congr fun ν ↦ ?_
  have hmeas : Integrable (fun y : ℝ ↦ 𝐞 (-(y * (-(ν / (2 * Real.pi))))) • f y) volume := by
    refine hf_int.bdd_mul (c := 1) (Continuous.aestronglyMeasurable ?_)
      (ae_of_all _ fun y ↦ ?_)
    · simp only [Real.fourierChar_apply]; fun_prop
    · simp [Circle.norm_coe]
  rw [show (∫ y : ℝ, 𝐞 (-(y * (-(ν / (2 * Real.pi))))) • f y).re =
      ∫ y : ℝ, (𝐞 (-(y * (-(ν / (2 * Real.pi))))) • f y).re from
    (integral_re hmeas).symm]
  have hind : (fun y : ℝ ↦ (𝐞 (-(y * (-(ν / (2 * Real.pi))))) • f y).re) =
      Set.indicator (Set.Ioc (-δ) δ) (fun y : ℝ ↦ C y * Real.cos (ν * y)) := by
    ext y
    by_cases hy : y ∈ Set.Ioc (-δ) δ
    · simp only [f, Set.indicator_of_mem hy, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      have harg : (2 * Real.pi * -(y * -(ν / (2 * Real.pi))) : ℝ) = ν * y := by
        field_simp [Real.pi_ne_zero]
      rw [harg, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, sub_zero, zero_mul, add_zero, mul_comm]
    · simp [f, Set.indicator_of_notMem hy]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), fourierCosineMoment_def]

/-- **High-frequency asymptotics of the peridynamic Fourier multiplier**: for `0 ≤ δ` and `C`
interval-integrable on `[-δ, δ]`, `peridynamicFourierMultiplier δ C ν → horizonMass δ C` as
`ν → ∞`. -/
theorem tendsto_peridynamicFourierMultiplier_atTop {δ : ℝ} (hδ : 0 ≤ δ) {C : ℝ → ℝ}
    (hC : IntervalIntegrable C volume (-δ) δ) :
    Tendsto (peridynamicFourierMultiplier δ C) atTop (𝓝 (horizonMass δ C)) := by
  have heq : peridynamicFourierMultiplier δ C = fun ν ↦ horizonMass δ C -
      fourierCosineMoment δ C ν := funext (peridynamicFourierMultiplier_eq_sub hC)
  rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_fourierCosineMoment_atTop hδ hC)

/-- Continuous-kernel specialization of `tendsto_peridynamicFourierMultiplier_atTop`. -/
theorem tendsto_peridynamicFourierMultiplier_atTop_of_continuousOn {δ : ℝ} (hδ : 0 ≤ δ)
    {C : ℝ → ℝ} (hcont : ContinuousOn C (Set.Icc (-δ) δ)) :
    Tendsto (peridynamicFourierMultiplier δ C) atTop (𝓝 (horizonMass δ C)) :=
  tendsto_peridynamicFourierMultiplier_atTop hδ
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hcont.integrableOn_Icc)

/-- Complex-valued translation-invariant periodic peridynamic operator
$\mathcal{L} w(x) = \int_{-\delta}^{\delta} C(y)(w(x + y) - w(x))\,dy$. -/
def periodicPeridynamicOp (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (-δ)..δ, (C y : ℂ) * (w (x + y) - w x)

/-- Definitional unfolding of `periodicPeridynamicOp`. -/
theorem periodicPeridynamicOp_def (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) :
    periodicPeridynamicOp δ C w x = ∫ y in (-δ)..δ, (C y : ℂ) * (w (x + y) - w x) := rfl

/-- Real-valued translation-invariant periodic peridynamic operator
$\mathcal{L} w(x) = \int_{-\delta}^{\delta} C(y)(w(x + y) - w(x))\,dy$. -/
def periodicPeridynamicOpReal (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-δ)..δ, C y * (w (x + y) - w x)

/-- Definitional unfolding of `periodicPeridynamicOpReal`. -/
theorem periodicPeridynamicOpReal_def (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) :
    periodicPeridynamicOpReal δ C w x = ∫ y in (-δ)..δ, C y * (w (x + y) - w x) := rfl

/-- Coercing a real-valued function to `ℂ` intertwines `periodicPeridynamicOpReal` and
`periodicPeridynamicOp`. -/
theorem periodicPeridynamicOp_ofReal (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) :
    periodicPeridynamicOp δ C (fun t ↦ (w t : ℂ)) x = (periodicPeridynamicOpReal δ C w x : ℂ) := by
  rw [periodicPeridynamicOp_def, periodicPeridynamicOpReal_def]
  simp_rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
  exact intervalIntegral.integral_ofReal

/-- Periodic peridynamic operator acting directly on functions on `AddCircle (2 * Real.pi)`. -/
def circlePeridynamicOp (δ : ℝ) (C : ℝ → ℝ) (w : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∫ y in (-δ)..δ, (C y : ℂ) * (w (x + (y : AddCircle (2 * Real.pi))) - w x)

/-- Definitional unfolding of `circlePeridynamicOp`. -/
theorem circlePeridynamicOp_def (δ : ℝ) (C : ℝ → ℝ) (w : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) :
    circlePeridynamicOp δ C w x =
      ∫ y in (-δ)..δ, (C y : ℂ) * (w (x + (y : AddCircle (2 * Real.pi))) - w x) := rfl

/-- Evaluating `circlePeridynamicOp` at a real representative `x : AddCircle (2 * Real.pi)` equals
`periodicPeridynamicOp` on the lifted `2π`-periodic function. -/
theorem circlePeridynamicOp_coe (δ : ℝ) (C : ℝ → ℝ) (w : AddCircle (2 * Real.pi) → ℂ) (x : ℝ) :
    circlePeridynamicOp δ C w (x : AddCircle (2 * Real.pi)) =
      periodicPeridynamicOp δ C (fun t : ℝ ↦ w (t : AddCircle (2 * Real.pi))) x := by
  simp only [circlePeridynamicOp_def, periodicPeridynamicOp_def, AddCircle.coe_add]

/-- Trigonometric Fourier basis mode $\psi_k(x) = e^{i k x}$ on $\mathbb{R}$. -/
def fourierMode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `fourierMode`. -/
theorem fourierMode_def (k : ℤ) (x : ℝ) :
    fourierMode k x = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := rfl

@[simp, grind =]
theorem fourierMode_zero (x : ℝ) : fourierMode 0 x = 1 := by simp [fourierMode_def]

@[simp, grind =]
theorem fourierMode_eval_zero (k : ℤ) : fourierMode k 0 = 1 := by simp [fourierMode_def]

@[simp, grind =]
theorem fourierMode_eval_two_pi (k : ℤ) : fourierMode k (2 * Real.pi) = 1 := by
  rw [fourierMode_def]
  have h : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Periodicity of `fourierMode k` with period `2 * π`. -/
theorem fourierMode_periodic (k : ℤ) : Function.Periodic (fourierMode k) (2 * Real.pi) := by
  intro x
  rw [fourierMode_def, fourierMode_def, Complex.ofReal_add]
  have h : Complex.I * (k : ℂ) * ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (k : ℂ) * (x : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `fourierMode k x` coincides with Mathlib's `AddCircle.fourier` of period `2 * π`. -/
theorem fourierMode_eq_fourier_coe (k : ℤ) (x : ℝ) :
    fourierMode k x = _root_.fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi)) := by
  rw [fourierMode_def, _root_.fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp

@[simp]
theorem fourierMode_neg (k : ℤ) (x : ℝ) : fourierMode (-k) x = star (fourierMode k x) := by
  rw [fourierMode_eq_fourier_coe, fourierMode_eq_fourier_coe, _root_.fourier_neg]
  rfl

@[simp]
theorem fourierMode_add (h k : ℤ) (x : ℝ) :
    fourierMode (h + k) x = fourierMode h x * fourierMode k x := by
  rw [fourierMode_def, fourierMode_def, fourierMode_def, ← Complex.exp_add]
  congr 1; push_cast; ring

@[simp]
theorem norm_fourierMode (k : ℤ) (x : ℝ) : ‖fourierMode k x‖ = 1 := by
  rw [fourierMode_eq_fourier_coe, _root_.fourier_apply, Circle.norm_coe]

private lemma fourierMode_eq_cos_add_sin (k : ℤ) (t : ℝ) :
    fourierMode k t = (Real.cos ((k : ℝ) * t) : ℂ) + Complex.I * (Real.sin ((k : ℝ) * t) : ℂ) := by
  rw [fourierMode_def]
  have harg : Complex.I * (k : ℂ) * (t : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma integral_mul_sin_eq_zero_of_even {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (ν : ℝ) : ∫ y in (-δ)..δ, C y * Real.sin (ν * y) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ C y * Real.sin (ν * y))
    (a := -δ) (b := δ)
  have hodd : (fun y : ℝ ↦ C (-y) * Real.sin (ν * -y)) =
      fun y : ℝ ↦ -(C y * Real.sin (ν * y)) := by
    ext y; rw [hEven y, mul_neg, Real.sin_neg]; ring
  rw [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp
  linarith

/-- **Fourier eigenfunction identity**: for any even kernel `C` interval-integrable on `[-δ, δ]`,
`fourierMode k` is an exact eigenfunction of `-periodicPeridynamicOp δ C` with eigenvalue
`peridynamicFourierMultiplier δ C k`. -/
theorem neg_periodicPeridynamicOp_fourierMode {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) (k : ℤ) (x : ℝ) :
    -periodicPeridynamicOp δ C (fourierMode k) x =
      (peridynamicFourierMultiplier δ C (k : ℝ) : ℂ) * fourierMode k x := by
  have hint_cos : IntervalIntegrable (fun y : ℝ ↦ C y * (1 - Real.cos ((k : ℝ) * y)))
      volume (-δ) δ :=
    hC.mul_continuousOn ((continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn)
  have hint_sin : IntervalIntegrable (fun y : ℝ ↦ C y * Real.sin ((k : ℝ) * y)) volume (-δ) δ :=
    hC.mul_continuousOn
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
  have hrewrite : (fun y : ℝ ↦ -((C y : ℂ) * (fourierMode k (x + y) - fourierMode k x))) =
      fun y : ℝ ↦ fourierMode k x * (((C y * (1 - Real.cos ((k : ℝ) * y)) : ℝ) : ℂ) -
        Complex.I * ((C y * Real.sin ((k : ℝ) * y) : ℝ) : ℂ)) := by
    ext y
    have hdiff : fourierMode k (x + y) - fourierMode k x =
        fourierMode k x * (fourierMode k y - 1) := by
      rw [fourierMode_def, fourierMode_def, fourierMode_def, Complex.ofReal_add]
      have harg : Complex.I * (k : ℂ) * ((x : ℂ) + (y : ℂ)) =
          Complex.I * (k : ℂ) * (x : ℂ) + Complex.I * (k : ℂ) * (y : ℂ) := by ring
      rw [harg, Complex.exp_add]; ring
    rw [hdiff, fourierMode_eq_cos_add_sin k y]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [periodicPeridynamicOp_def, ← intervalIntegral.integral_neg]
  simp_rw [hrewrite, intervalIntegral.integral_const_mul]
  have hsub : ∫ y in (-δ)..δ, (((C y * (1 - Real.cos ((k : ℝ) * y)) : ℝ) : ℂ) -
      Complex.I * ((C y * Real.sin ((k : ℝ) * y) : ℝ) : ℂ)) =
      ((∫ y in (-δ)..δ, C y * (1 - Real.cos ((k : ℝ) * y)) : ℝ) : ℂ) -
        Complex.I * ((∫ y in (-δ)..δ, C y * Real.sin ((k : ℝ) * y) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_ofReal hint_cos)
      ((intervalIntegrable_ofReal hint_sin).const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  rw [hsub, integral_mul_sin_eq_zero_of_even hEven (k : ℝ), Complex.ofReal_zero, mul_zero,
    sub_zero, mul_comm, peridynamicFourierMultiplier_def]

/-- Circle-domain eigenfunction equation for `AddCircle.fourier k` under
`-circlePeridynamicOp δ C`. -/
theorem neg_circlePeridynamicOp_fourier {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    -circlePeridynamicOp δ C (fun z ↦ _root_.fourier (T := 2 * Real.pi) k z) x =
      (peridynamicFourierMultiplier δ C (k : ℝ) : ℂ) *
        _root_.fourier (T := 2 * Real.pi) k x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [circlePeridynamicOp_coe, ← fourierMode_eq_fourier_coe]
    have hfun : (fun t : ℝ ↦ _root_.fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi))) =
        fourierMode k := funext fun t ↦ (fourierMode_eq_fourier_coe k t).symm
    rw [hfun]
    exact neg_periodicPeridynamicOp_fourierMode hEven hC k x

private lemma intervalIntegrable_peridynamic_fourierMode {δ : ℝ} {C : ℝ → ℝ}
    (hC : IntervalIntegrable C volume (-δ) δ) (k : ℤ) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ (C y : ℂ) * (fourierMode k (x + y) - fourierMode k x))
      volume (-δ) δ := by
  refine (intervalIntegrable_ofReal hC).mul_continuousOn ?_
  have hc : Continuous (fun y : ℝ ↦ fourierMode k (x + y) - fourierMode k x) := by
    simp only [fourierMode_def]; fun_prop
  exact hc.continuousOn

/-- Real cosine eigenfunction equation: `x ↦ cos (k x)` is an eigenfunction of
`-periodicPeridynamicOpReal δ C` with eigenvalue `peridynamicFourierMultiplier δ C k`. -/
theorem neg_periodicPeridynamicOpReal_cos {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) (k : ℤ) (x : ℝ) :
    -periodicPeridynamicOpReal δ C (fun t : ℝ ↦ Real.cos ((k : ℝ) * t)) x =
      peridynamicFourierMultiplier δ C (k : ℝ) * Real.cos ((k : ℝ) * x) := by
  have hre := congrArg Complex.re (neg_periodicPeridynamicOp_fourierMode hEven hC k x)
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_peridynamic_fourierMode hC k x)
  change -(Complex.reCLM (∫ y in (-δ)..δ,
    (C y : ℂ) * (fourierMode k (x + y) - fourierMode k x))) = _ at hre
  rw [← hcomm] at hre
  have h1 : (fun y : ℝ ↦
      Complex.reCLM ((C y : ℂ) * (fourierMode k (x + y) - fourierMode k x))) =
      fun y : ℝ ↦ C y * (Real.cos ((k : ℝ) * (x + y)) - Real.cos ((k : ℝ) * x)) := by
    ext y
    simp only [fourierMode_eq_cos_add_sin, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.add_re, Complex.I_re,
      Complex.I_im, mul_zero, add_zero]
  rw [h1] at hre
  rw [periodicPeridynamicOpReal_def, hre, fourierMode_eq_cos_add_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, add_zero]

/-- Real sine eigenfunction equation: `x ↦ sin (k x)` is an eigenfunction of
`-periodicPeridynamicOpReal δ C` with the same eigenvalue `peridynamicFourierMultiplier δ C k`. -/
theorem neg_periodicPeridynamicOpReal_sin {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) (k : ℤ) (x : ℝ) :
    -periodicPeridynamicOpReal δ C (fun t : ℝ ↦ Real.sin ((k : ℝ) * t)) x =
      peridynamicFourierMultiplier δ C (k : ℝ) * Real.sin ((k : ℝ) * x) := by
  have him := congrArg Complex.im (neg_periodicPeridynamicOp_fourierMode hEven hC k x)
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm
    (intervalIntegrable_peridynamic_fourierMode hC k x)
  change -(Complex.imCLM (∫ y in (-δ)..δ,
    (C y : ℂ) * (fourierMode k (x + y) - fourierMode k x))) = _ at him
  rw [← hcomm] at him
  have h1 : (fun y : ℝ ↦
      Complex.imCLM ((C y : ℂ) * (fourierMode k (x + y) - fourierMode k x))) =
      fun y : ℝ ↦ C y * (Real.sin ((k : ℝ) * (x + y)) - Real.sin ((k : ℝ) * x)) := by
    ext y
    simp only [fourierMode_eq_cos_add_sin, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, Complex.add_im, Complex.I_re,
      Complex.I_im, one_mul, zero_add]
  rw [h1] at him
  rw [periodicPeridynamicOpReal_def, him, fourierMode_eq_cos_add_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, Complex.I_re, Complex.I_im, one_mul, zero_add]

/-- Linear independence over `ℝ` of `cos (k x)` and `sin (k x)` restricted to `[0, 2π]` for any
nonzero integer frequency `k ≠ 0`, establishing geometric multiplicity `≥ 2`. -/
theorem cos_sin_linearIndependent_Icc {k : ℤ} (hk : k ≠ 0) :
    LinearIndependent ℝ ![
      fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ Real.cos ((k : ℝ) * x.1),
      fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ Real.sin ((k : ℝ) * x.1)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : c 0 = 0 := by
    simpa using congrFun hc ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩
  have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hpi2 : Real.pi / (2 * |(k : ℝ)|) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by positivity, by
      calc Real.pi / (2 * |(k : ℝ)|) ≤ Real.pi / 2 :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
        _ ≤ 2 * Real.pi := by linarith [Real.pi_pos]⟩
  have h1 : c 1 * Real.sin ((k : ℝ) * (Real.pi / (2 * |(k : ℝ)|))) = 0 := by
    simpa [Fin.sum_univ_two, hzero, smul_eq_mul] using
      congrFun hc ⟨Real.pi / (2 * |(k : ℝ)|), hpi2⟩
  have hsin_ne : Real.sin ((k : ℝ) * (Real.pi / (2 * |(k : ℝ)|))) ≠ 0 := by
    rcases lt_or_gt_of_ne (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0) with hk_neg | hk_pos
    · rw [show (k : ℝ) * (Real.pi / (2 * |(k : ℝ)|)) = -(Real.pi / 2) by
        rw [abs_of_neg hk_neg]; field_simp [hk_neg.ne]]
      simp
    · rw [show (k : ℝ) * (Real.pi / (2 * |(k : ℝ)|)) = Real.pi / 2 by
        rw [abs_of_pos hk_pos]; field_simp [hk_pos.ne']]
      simp
  intro i; fin_cases i
  · exact hzero
  · exact (mul_eq_zero.mp h1).resolve_right hsin_ne

/-- Complex linear independence of `fourier k` and `fourier (-k)` on `AddCircle (2 * π)` for any
nonzero integer `k ≠ 0`, establishing multiplicity `≥ 2` in the periodic complex eigenspace. -/
theorem fourier_pair_linearIndependent {k : ℤ} (hk : k ≠ 0) :
    LinearIndependent ℂ ![
      fun z : AddCircle (2 * Real.pi) ↦ _root_.fourier (T := 2 * Real.pi) k z,
      fun z : AddCircle (2 * Real.pi) ↦ _root_.fourier (T := 2 * Real.pi) (-k) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0' : c 0 + c 1 = 0 := by
    have h0 := congrFun hc (0 : AddCircle (2 * Real.pi))
    simpa [Fin.sum_univ_two, smul_eq_mul, _root_.fourier_eval_zero] using h0
  have hfk : _root_.fourier (T := 2 * Real.pi) k
      ((Real.pi / (2 * (k : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) = Complex.I := by
    rw [← fourierMode_eq_fourier_coe, fourierMode_def]
    have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [show Complex.I * (k : ℂ) * ((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; field_simp [hk_ne],
      Complex.exp_pi_div_two_mul_I]
  have hfnegk : _root_.fourier (T := 2 * Real.pi) (-k)
      ((Real.pi / (2 * (k : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) = -Complex.I := by
    rw [_root_.fourier_neg, hfk]; simp
  have hhalf' : c 0 * Complex.I + c 1 * (-Complex.I) = 0 := by
    have hhalf := congrFun hc ((Real.pi / (2 * (k : ℝ)) : ℝ) : AddCircle (2 * Real.pi))
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hhalf
    simpa [hfk, hfnegk] using hhalf
  have hc0 : c 0 = 0 := by
    have hmul : (2 : ℂ) * Complex.I * c 0 = 0 := by linear_combination hhalf' + Complex.I * h0'
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hc1 : c 1 = 0 := by linear_combination h0' - hc0
  intro i; fin_cases i <;> assumption

end ContinuousMultipliers

/-! ### 2. Fourier Galerkin Matrix System, Anti-Diagonal Structure, and Truncation Discrepancy -/

section GalerkinSystem

/-- Symmetric mode index set `{-m, ..., 0, ..., m}` for even truncation `N = 2 * m`. -/
abbrev FourierModeIdx (m : ℕ) := Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- Cardinality of `FourierModeIdx m` equals `2 * m + 1`. -/
theorem card_fourierModeIdx (m : ℕ) : Fintype.card (FourierModeIdx m) = 2 * m + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]; omega

/-- Zero mode `0 ∈ FourierModeIdx m`. -/
def zeroModeIdx (m : ℕ) : FourierModeIdx m :=
  ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

@[simp]
theorem zeroModeIdx_val (m : ℕ) : (zeroModeIdx m).1 = 0 := rfl

/-- Anti-diagonal reflection `h ↦ -h` on `FourierModeIdx m`. -/
def antiDiagNeg {m : ℕ} (h : FourierModeIdx m) : FourierModeIdx m :=
  ⟨-h.1, by have hm := Finset.mem_Icc.mp h.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

@[simp] theorem antiDiagNeg_val {m : ℕ} (h : FourierModeIdx m) : (antiDiagNeg h).1 = -h.1 := rfl
@[simp] theorem antiDiagNeg_antiDiagNeg {m : ℕ} (h : FourierModeIdx m) :
    antiDiagNeg (antiDiagNeg h) = h := by ext; simp

/-- Finite Fourier trigonometric polynomial $w_N(x) = \sum_{|h| \le m} \tilde{w}_h e^{i h x}$. -/
def fourierTrigSeries (m : ℕ) (wTilde : FourierModeIdx m → ℂ) (x : ℝ) : ℂ :=
  ∑ h : FourierModeIdx m, wTilde h * fourierMode h.1 x

/-- Definitional unfolding of `fourierTrigSeries`. -/
theorem fourierTrigSeries_def (m : ℕ) (wTilde : FourierModeIdx m → ℂ) (x : ℝ) :
    fourierTrigSeries m wTilde x = ∑ h : FourierModeIdx m, wTilde h * fourierMode h.1 x := rfl

/-- Periodicity of `fourierTrigSeries m wTilde` with period `2 * π`. -/
theorem fourierTrigSeries_periodic (m : ℕ) (wTilde : FourierModeIdx m → ℂ) :
    Function.Periodic (fourierTrigSeries m wTilde) (2 * Real.pi) := fun x ↦ by
  simp only [fourierTrigSeries_def]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [fourierMode_periodic h.1 x]

/-- Conjugate symmetry $\tilde{w}_{-h} = \overline{\tilde{w}_h}$ characterizing real-valued
trigonometric polynomials. -/
def IsHermitianCoeffs {m : ℕ} (wTilde : FourierModeIdx m → ℂ) : Prop :=
  ∀ h : FourierModeIdx m, wTilde (antiDiagNeg h) = star (wTilde h)

private lemma integral_fourierMode_mul (h k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), fourierMode h x * fourierMode k x =
      if h = -k then (2 * Real.pi : ℂ) else 0 := by
  simp_rw [← fourierMode_add]
  split_ifs with hhk
  · simp [show h + k = 0 by omega]
  · have hneC : Complex.I * ((h + k : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (by omega))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ fourierMode (h + k) t / (Complex.I * ((h + k : ℤ) : ℂ)))
          (fourierMode (h + k) x) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((h + k : ℤ) : ℂ) * (t : ℂ))
          (Complex.I * ((h + k : ℤ) : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * ((h + k : ℤ) : ℂ))
      convert hlin.cexp.div_const (Complex.I * ((h + k : ℤ) : ℂ)) using 1
      · simp [fourierMode_def]
      · simp only [fourierMode_def, Int.cast_add]
        exact (mul_div_cancel_right₀ (Complex.exp (Complex.I * ((h : ℂ) + (k : ℂ)) * (x : ℂ)))
          (by simpa [Int.cast_add] using hneC)).symm
    have hint : IntervalIntegrable (fun x : ℝ ↦ fourierMode (h + k) x) volume 0 (2 * Real.pi) :=
      ((by simp only [fourierMode_def]; fun_prop : Continuous fun x : ℝ ↦ fourierMode (h + k) x)
        ).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      fourierMode_eval_two_pi, fourierMode_eval_zero, sub_self]

/-- A finite Fourier trigonometric series is real-valued everywhere on `ℝ` if and only if its
coefficient vector satisfies conjugate symmetry `IsHermitianCoeffs`. -/
theorem forall_im_fourierTrigSeries_eq_zero_iff {m : ℕ} (wTilde : FourierModeIdx m → ℂ) :
    (∀ x : ℝ, (fourierTrigSeries m wTilde x).im = 0) ↔ IsHermitianCoeffs wTilde := by
  constructor
  · intro him h
    have hconj : ∀ x : ℝ, fourierTrigSeries m wTilde x = star (fourierTrigSeries m wTilde x) :=
      fun x ↦ Complex.ext rfl (by simp [him x])
    have hint : ∫ x in (0 : ℝ)..(2 * Real.pi),
        fourierTrigSeries m wTilde x * fourierMode (-h.1) x =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          star (fourierTrigSeries m wTilde x) * fourierMode (-h.1) x :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [← hconj x]
    have hcont : ∀ a : ℤ, Continuous (fun x : ℝ ↦ fourierMode a x) := fun a ↦ by
      simp only [fourierMode_def]; fun_prop
    have hlhs : ∫ x in (0 : ℝ)..(2 * Real.pi),
        fourierTrigSeries m wTilde x * fourierMode (-h.1) x = (2 * Real.pi : ℂ) * wTilde h := by
      have hrew : (fun x : ℝ ↦ fourierTrigSeries m wTilde x * fourierMode (-h.1) x) =
          fun x : ℝ ↦ ∑ j : FourierModeIdx m,
            wTilde j * (fourierMode j.1 x * fourierMode (-h.1) x) := by
        ext x; simp [fourierTrigSeries_def, Finset.sum_mul, mul_assoc]
      rw [hrew, intervalIntegral.integral_finsetSum (fun j _ ↦
        (((hcont j.1).mul (hcont (-h.1))).const_mul _).intervalIntegrable _ _)]
      simp_rw [intervalIntegral.integral_const_mul, integral_fourierMode_mul]
      have heq : ∀ j : FourierModeIdx m,
          wTilde j * (if j.1 = - -h.1 then (2 * Real.pi : ℂ) else 0) =
            if j = h then (2 * Real.pi : ℂ) * wTilde h else 0 := fun j ↦ by
        by_cases hj : j = h
        · subst hj; simp [mul_comm]
        · have hne : j.1 ≠ - -h.1 := fun heq ↦ hj (Subtype.ext (by omega))
          rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne heq)),
            ite_eq_right_iff.mpr (fun heq ↦ False.elim (hj heq)), mul_zero]
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hrhs : ∫ x in (0 : ℝ)..(2 * Real.pi),
        star (fourierTrigSeries m wTilde x) * fourierMode (-h.1) x =
        (2 * Real.pi : ℂ) * star (wTilde (antiDiagNeg h)) := by
      have hrew : (fun x : ℝ ↦ star (fourierTrigSeries m wTilde x) * fourierMode (-h.1) x) =
          fun x : ℝ ↦ ∑ j : FourierModeIdx m,
            star (wTilde j) * (fourierMode (-j.1) x * fourierMode (-h.1) x) := by
        ext x; simp [fourierTrigSeries_def, star_sum, star_mul', Finset.sum_mul, mul_assoc]
      rw [hrew, intervalIntegral.integral_finsetSum (fun j _ ↦
        (((hcont (-j.1)).mul (hcont (-h.1))).const_mul _).intervalIntegrable _ _)]
      simp_rw [intervalIntegral.integral_const_mul, integral_fourierMode_mul]
      have heq : ∀ j : FourierModeIdx m,
          star (wTilde j) * (if -j.1 = - -h.1 then (2 * Real.pi : ℂ) else 0) =
            if j = antiDiagNeg h then
              (2 * Real.pi : ℂ) * star (wTilde (antiDiagNeg h))
            else 0 := fun j ↦ by
        by_cases hj : j = antiDiagNeg h
        · subst hj; simp [mul_comm]
        · have hne : -j.1 ≠ - -h.1 := fun heq ↦ hj (Subtype.ext (by simp at heq ⊢; omega))
          rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne heq)),
            ite_eq_right_iff.mpr (fun heq ↦ False.elim (hj heq)), mul_zero]
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlhs, hrhs] at hint
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    simpa [star_star] using congrArg star (mul_left_cancel₀ h2pi hint).symm
  · intro hh x
    have hstar : star (fourierTrigSeries m wTilde x) = fourierTrigSeries m wTilde x := by
      simp only [fourierTrigSeries_def, star_sum, star_mul', ← fourierMode_neg]
      refine Fintype.sum_equiv ⟨antiDiagNeg, antiDiagNeg, antiDiagNeg_antiDiagNeg,
        antiDiagNeg_antiDiagNeg⟩ _ _ fun h ↦ by simp [hh h]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

/-- Unconjugated Fourier mass matrix $M_{hk} = \int_0^{2\pi} \psi_h(x) \psi_k(x)\,dx$. -/
def fourierMassMatrix (m : ℕ) : Matrix (FourierModeIdx m) (FourierModeIdx m) ℂ :=
  Matrix.of fun h k ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), fourierMode h.1 x * fourierMode k.1 x

/-- Definitional unfolding of `fourierMassMatrix`. -/
theorem fourierMassMatrix_def (m : ℕ) (h k : FourierModeIdx m) :
    fourierMassMatrix m h k =
      ∫ x in (0 : ℝ)..(2 * Real.pi), fourierMode h.1 x * fourierMode k.1 x := rfl

/-- Closed-form anti-diagonal formula $M_{hk} = 2\pi \delta_{h, -k}$. -/
@[simp]
theorem fourierMassMatrix_apply (m : ℕ) (h k : FourierModeIdx m) :
    fourierMassMatrix m h k = if h.1 = -k.1 then (2 * Real.pi : ℂ) else 0 := by
  rw [fourierMassMatrix_def, integral_fourierMode_mul]

/-- Symmetry of the Fourier mass matrix `Mᵀ = M`. -/
theorem fourierMassMatrix_transpose (m : ℕ) :
    Matrix.transpose (fourierMassMatrix m) = fourierMassMatrix m := by
  ext h k; simp only [Matrix.transpose_apply, fourierMassMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Explicit inverse matrix of `fourierMassMatrix m`. -/
def fourierMassMatrixInv (m : ℕ) : Matrix (FourierModeIdx m) (FourierModeIdx m) ℂ :=
  Matrix.of fun h k ↦ if h.1 = -k.1 then (2 * Real.pi : ℂ)⁻¹ else 0

@[simp]
theorem fourierMassMatrixInv_apply (m : ℕ) (h k : FourierModeIdx m) :
    fourierMassMatrixInv m h k = if h.1 = -k.1 then (2 * Real.pi : ℂ)⁻¹ else 0 := rfl

theorem fourierMassMatrix_mul_fourierMassMatrixInv (m : ℕ) :
    fourierMassMatrix m * fourierMassMatrixInv m = 1 := by
  ext h k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hterm : ∀ j : FourierModeIdx m,
      fourierMassMatrix m h j * fourierMassMatrixInv m j k =
        if j = antiDiagNeg h then if h = k then 1 else 0 else 0 := fun j ↦ by
    rw [fourierMassMatrix_apply, fourierMassMatrixInv_apply]
    by_cases hj : j = antiDiagNeg h
    · subst hj
      simp only [antiDiagNeg_val, neg_neg, ite_true]
      by_cases hhk : h = k
      · subst hhk; simp only [ite_true]; exact mul_inv_cancel₀ h2pi
      · simp [hhk, show -h.1 ≠ -k.1 from fun heq ↦ hhk (Subtype.ext (by omega))]
    · simp [hj, show h.1 ≠ -j.1 from fun heq ↦ hj (Subtype.ext (by simp [heq]))]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Invertibility and explicit inverse formula for `fourierMassMatrix m`. -/
theorem fourierMassMatrix_inv (m : ℕ) :
    (fourierMassMatrix m)⁻¹ = fourierMassMatrixInv m :=
  Matrix.inv_eq_right_inv (fourierMassMatrix_mul_fourierMassMatrixInv m)

theorem fourierMassMatrixInv_mul_fourierMassMatrix (m : ℕ) :
    fourierMassMatrixInv m * fourierMassMatrix m = 1 := by
  ext h k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hterm : ∀ j : FourierModeIdx m,
      fourierMassMatrixInv m h j * fourierMassMatrix m j k =
        if j = antiDiagNeg h then if h = k then 1 else 0 else 0 := fun j ↦ by
    rw [fourierMassMatrixInv_apply, fourierMassMatrix_apply]
    by_cases hj : j = antiDiagNeg h
    · subst hj
      simp only [antiDiagNeg_val, neg_neg, ite_true]
      by_cases hhk : h = k
      · subst hhk; simp only [ite_true]; exact inv_mul_cancel₀ h2pi
      · simp [hhk, show -h.1 ≠ -k.1 from fun heq ↦ hhk (Subtype.ext (by omega))]
    · simp [hj, show h.1 ≠ -j.1 from fun heq ↦ hj (Subtype.ext (by simp [heq]))]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Fourier stiffness matrix $A_{hk} = \int_0^{2\pi} \psi_k(x) (-\mathcal{L}\psi_h(x))\,dx$ for
the periodic peridynamic operator. -/
def fourierStiffnessMatrix (δ : ℝ) (C : ℝ → ℝ) (m : ℕ) :
    Matrix (FourierModeIdx m) (FourierModeIdx m) ℂ :=
  Matrix.of fun h k ↦ ∫ x in (0 : ℝ)..(2 * Real.pi),
    fourierMode k.1 x * (-periodicPeridynamicOp δ C (fourierMode h.1) x)

/-- Definitional unfolding of `fourierStiffnessMatrix`. -/
theorem fourierStiffnessMatrix_def (δ : ℝ) (C : ℝ → ℝ) (m : ℕ) (h k : FourierModeIdx m) :
    fourierStiffnessMatrix δ C m h k =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        fourierMode k.1 x * (-periodicPeridynamicOp δ C (fourierMode h.1) x) := rfl

/-- Closed-form anti-diagonal formula $A_{hk} = 2\pi (\beta - \gamma_h) \delta_{h,-k}$ for an
even kernel `C` interval-integrable on `[-δ, δ]`. -/
theorem fourierStiffnessMatrix_apply {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) (m : ℕ) (h k : FourierModeIdx m) :
    fourierStiffnessMatrix δ C m h k =
      if h.1 = -k.1 then
        (2 * Real.pi * (horizonMass δ C - fourierCosineMoment δ C (h.1 : ℝ)) : ℂ)
      else 0 := by
  rw [fourierStiffnessMatrix_def]
  have heig : ∀ x : ℝ, fourierMode k.1 x * (-periodicPeridynamicOp δ C (fourierMode h.1) x) =
      (peridynamicFourierMultiplier δ C (h.1 : ℝ) : ℂ) *
        (fourierMode h.1 x * fourierMode k.1 x) := fun x ↦ by
    rw [neg_periodicPeridynamicOp_fourierMode hEven hC h.1 x]; ring
  simp_rw [heig, intervalIntegral.integral_const_mul, integral_fourierMode_mul,
    peridynamicFourierMultiplier_eq_sub hC]
  split_ifs
  · push_cast; ring
  · simp

/-- Symmetry of the Fourier stiffness matrix `Aᵀ = A`. -/
theorem fourierStiffnessMatrix_transpose {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) (m : ℕ) :
    Matrix.transpose (fourierStiffnessMatrix δ C m) = fourierStiffnessMatrix δ C m := by
  ext h k
  simp only [Matrix.transpose_apply, fourierStiffnessMatrix_apply hEven hC]
  split_ifs with h1 h2
  · rw [show (k.1 : ℝ) = -(h.1 : ℝ) by exact_mod_cast h1, fourierCosineMoment_neg]
  · omega
  · omega
  · rfl

/-- **Exact diagonalization**: `M⁻¹ * A` is diagonal with `(h, h)` entry equal to the exact
Fourier multiplier `peridynamicFourierMultiplier δ C h`. -/
theorem inv_fourierMassMatrix_mul_fourierStiffnessMatrix {δ : ℝ} {C : ℝ → ℝ}
    (hEven : Function.Even C) (hC : IntervalIntegrable C volume (-δ) δ) (m : ℕ) :
    (fourierMassMatrix m)⁻¹ * fourierStiffnessMatrix δ C m =
      Matrix.diagonal (fun h : FourierModeIdx m ↦
        (peridynamicFourierMultiplier δ C (h.1 : ℝ) : ℂ)) := by
  rw [fourierMassMatrix_inv]
  ext h k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hterm : ∀ j : FourierModeIdx m,
      fourierMassMatrixInv m h j * fourierStiffnessMatrix δ C m j k =
        if j = antiDiagNeg h then
          if h = k then (peridynamicFourierMultiplier δ C (h.1 : ℝ) : ℂ) else 0
        else 0 := fun j ↦ by
    rw [fourierMassMatrixInv_apply, fourierStiffnessMatrix_apply hEven hC]
    by_cases hj : j = antiDiagNeg h
    · subst hj
      simp only [antiDiagNeg_val, neg_neg, ite_true]
      by_cases hhk : h = k
      · subst hhk
        simp only [ite_true]
        rw [peridynamicFourierMultiplier_eq_sub hC, Int.cast_neg, fourierCosineMoment_neg]
        push_cast; field_simp [h2pi]
      · simp [hhk, show -h.1 ≠ -k.1 from fun heq ↦ hhk (Subtype.ext (by omega))]
    · simp [hj, show h.1 ≠ -j.1 from fun heq ↦ hj (Subtype.ext (by simp [heq]))]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Generalized eigenvalue equivalence `A *ᵥ w̃ = λ • (M *ᵥ w̃)` iff every mode satisfies
`λ(h) * w̃ h = λ * w̃ h`. -/
theorem galerkin_eigen_iff {δ : ℝ} {C : ℝ → ℝ} (hEven : Function.Even C)
    (hC : IntervalIntegrable C volume (-δ) δ) (m : ℕ) (wTilde : FourierModeIdx m → ℂ)
    (lam : ℂ) :
    Matrix.mulVec (fourierStiffnessMatrix δ C m) wTilde =
        lam • Matrix.mulVec (fourierMassMatrix m) wTilde ↔
      ∀ h : FourierModeIdx m,
        (peridynamicFourierMultiplier δ C (h.1 : ℝ) : ℂ) * wTilde h = lam * wTilde h := by
  have hdiag := congrArg (fun M ↦ Matrix.mulVec M wTilde)
    (inv_fourierMassMatrix_mul_fourierStiffnessMatrix hEven hC m)
  rw [← Matrix.mulVec_mulVec] at hdiag
  constructor
  · intro hgen
    have hmul := congrArg (Matrix.mulVec (fourierMassMatrixInv m)) hgen
    rw [← fourierMassMatrix_inv, hdiag, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      fourierMassMatrix_inv, fourierMassMatrixInv_mul_fourierMassMatrix, Matrix.one_mulVec] at hmul
    intro h; simpa [Matrix.mulVec_diagonal] using congrFun hmul h
  · intro hcomp
    have heq : Matrix.mulVec (Matrix.diagonal fun h : FourierModeIdx m ↦
        (peridynamicFourierMultiplier δ C (h.1 : ℝ) : ℂ)) wTilde = lam • wTilde := by
      ext h; simpa [Matrix.mulVec_diagonal] using hcomp h
    rw [← hdiag] at heq
    have hmul := congrArg (Matrix.mulVec (fourierMassMatrix m)) heq
    have hm1 : fourierMassMatrix m * (fourierMassMatrix m)⁻¹ = 1 := by
      rw [fourierMassMatrix_inv]; exact fourierMassMatrix_mul_fourierMassMatrixInv m
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm1, Matrix.one_mul,
      Matrix.mulVec_smul] at hmul
    exact hmul

/-- Positive semidefiniteness of `M⁻¹ * A` when `0 ≤ δ`, `C` is even, nonnegative on `[-δ, δ]`,
and interval-integrable on `[-δ, δ]`. -/
theorem posSemidef_inv_fourierMassMatrix_mul_fourierStiffnessMatrix {δ : ℝ} (hδ : 0 ≤ δ)
    {C : ℝ → ℝ} (hEven : Function.Even C) (hC : IntervalIntegrable C volume (-δ) δ)
    (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y) (m : ℕ) :
    ((fourierMassMatrix m)⁻¹ * fourierStiffnessMatrix δ C m).PosSemidef := by
  rw [inv_fourierMassMatrix_mul_fourierStiffnessMatrix hEven hC m, Matrix.posSemidef_diagonal_iff]
  exact fun h ↦ Complex.zero_le_real.mpr (peridynamicFourierMultiplier_nonneg hδ hnonneg _)

/-- Failure of strict positive definiteness of `M⁻¹ * A` on the full mode space because the
constant mode `h = 0` has eigenvalue `0`. -/
theorem not_posDef_inv_fourierMassMatrix_mul_fourierStiffnessMatrix {δ : ℝ} {C : ℝ → ℝ}
    (hEven : Function.Even C) (hC : IntervalIntegrable C volume (-δ) δ) (m : ℕ) :
    ¬ ((fourierMassMatrix m)⁻¹ * fourierStiffnessMatrix δ C m).PosDef := by
  rw [inv_fourierMassMatrix_mul_fourierStiffnessMatrix hEven hC m, Matrix.posDef_diagonal_iff]
  intro hpos
  have h0 := hpos (zeroModeIdx m)
  simp [peridynamicFourierMultiplier_zero] at h0

/-- Strict positive definiteness of `M⁻¹ * A` restricted to the zero-mean subspace
`{h : FourierModeIdx m // h.1 ≠ 0}` when `0 < δ`, `C` is even, continuous, nonnegative on
`[-δ, δ]`, and strictly positive somewhere in `(-δ, δ)`. -/
theorem posDef_zeroMean_inv_fourierMassMatrix_mul_fourierStiffnessMatrix {δ : ℝ} (hδ : 0 < δ)
    {C : ℝ → ℝ} (hEven : Function.Even C) (hcont : ContinuousOn C (Set.Icc (-δ) δ))
    (hnonneg : ∀ y ∈ Set.Icc (-δ) δ, 0 ≤ C y) (hpos : ∃ y₀ ∈ Set.Ioo (-δ) δ, 0 < C y₀)
    (m : ℕ) :
    (((fourierMassMatrix m)⁻¹ * fourierStiffnessMatrix δ C m).submatrix
      (Subtype.val : {h : FourierModeIdx m // h.1 ≠ 0} → FourierModeIdx m) Subtype.val).PosDef := by
  have hC : IntervalIntegrable C volume (-δ) δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hcont.integrableOn_Icc
  rw [inv_fourierMassMatrix_mul_fourierStiffnessMatrix hEven hC m]
  have hsub : (Matrix.diagonal fun h : FourierModeIdx m ↦
      (peridynamicFourierMultiplier δ C (h.1 : ℝ) : ℂ)).submatrix
      (Subtype.val : {h : FourierModeIdx m // h.1 ≠ 0} → FourierModeIdx m) Subtype.val =
      Matrix.diagonal fun h : {h : FourierModeIdx m // h.1 ≠ 0} ↦
        (peridynamicFourierMultiplier δ C (h.1.1 : ℝ) : ℂ) := by
    ext h k
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Subtype.coe_inj]
  rw [hsub, Matrix.posDef_diagonal_iff]
  exact fun h ↦ Complex.zero_lt_real.mpr
    (peridynamicFourierMultiplier_pos hδ hcont hnonneg hpos (Int.cast_ne_zero.mpr h.2))

/-- Non-periodic Galerkin stiffness entry computed with literal truncation `[0, 2π] ∩ B_δ(x)`
instead of periodic wrap-around. -/
def nonperiodicStiffnessEntry (δ : ℝ) (C : ℝ → ℝ) (h k : ℤ) : ℂ :=
  -∫ x in (0 : ℝ)..(2 * Real.pi), fourierMode k x *
    ∫ x' in (max 0 (x - δ))..(min (2 * Real.pi) (x + δ)),
      (C (x - x') : ℂ) * (fourierMode h x' - fourierMode h x)

/-- Smooth compactly supported even nonnegative quartic micromodulus with horizon `δ = 1`. -/
def smoothQuarticKernel (y : ℝ) : ℝ :=
  if |y| ≤ 1 then (1 - y ^ 2) ^ 2 else 0

theorem smoothQuarticKernel_even : Function.Even smoothQuarticKernel := fun y ↦ by
  simp [smoothQuarticKernel, abs_neg]

theorem smoothQuarticKernel_nonneg (y : ℝ) : 0 ≤ smoothQuarticKernel y := by
  unfold smoothQuarticKernel; split_ifs <;> positivity

theorem smoothQuarticKernel_support {y : ℝ} (hy : 1 < |y|) : smoothQuarticKernel y = 0 := by
  simp [smoothQuarticKernel, not_le.mpr hy]

private lemma continuous_cutoff_unit {g : ℝ → ℝ} (hg : Continuous g) (hg1 : g 1 = 0)
    (hgm1 : g (-1) = 0) : Continuous (fun y : ℝ ↦ if |y| ≤ 1 then g y else 0) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  rcases lt_trichotomy |y| 1 with hy | hy | hy
  · have hev : (fun t : ℝ ↦ if |t| ≤ 1 then g t else 0) =ᶠ[𝓝 y] g := by
      filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with t ht
      simp [ht.le]
    exact hg.continuousAt.congr hev.symm
  · have hgy0 : g y = 0 := by rcases abs_eq (zero_le_one' ℝ) |>.mp hy with rfl | rfl <;> assumption
    have hval : (if |y| ≤ 1 then g y else 0) = 0 := by simp [hy.le, hgy0]
    rw [ContinuousAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ ‖g t - 0‖) (𝓝 y) (𝓝 0) := by
      simpa [hgy0] using ((hg.continuousAt (x := y)).tendsto.sub_const 0).norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hnorm
    split_ifs
    · exact le_rfl
    · simp
  · have hev : (fun t : ℝ ↦ if |t| ≤ 1 then g t else 0) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(continuous_abs.tendsto y).eventually (lt_mem_nhds hy)] with t ht
      simp [not_le.mpr ht]
    exact continuousAt_const.congr hev.symm

theorem contDiff_one_smoothQuarticKernel : ContDiff ℝ 1 smoothQuarticKernel := by
  have hp : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) (-4 * y * (1 - y ^ 2)) y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1; ring
    convert h1.pow 2 using 1; ring
  have hd : ∀ y : ℝ, HasDerivAt smoothQuarticKernel
      (if |y| ≤ 1 then -4 * y * (1 - y ^ 2) else 0) y := fun y ↦ by
    rcases lt_trichotomy |y| 1 with hy | hy | hy
    · have hev : smoothQuarticKernel =ᶠ[𝓝 y] fun t ↦ (1 - t ^ 2) ^ 2 := by
        filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with t ht
        simp [smoothQuarticKernel, ht.le]
      simpa [hy.le] using (hp y).congr_of_eventuallyEq hev
    · have hy_sq : y ^ 2 = 1 := by rw [← sq_abs, hy, one_pow]
      have hval : smoothQuarticKernel y = 0 := by simp [smoothQuarticKernel, hy.le, hy_sq]
      rw [show (if |y| ≤ 1 then -4 * y * (1 - y ^ 2) else 0) = 0 by simp [hy.le, hy_sq],
        hasDerivAt_iff_isLittleO_nhds_zero]
      have hpo := hasDerivAt_iff_isLittleO_nhds_zero.mp (by
        convert hp y using 1; rw [hy_sq]; ring : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) 0 y)
      rw [Asymptotics.isLittleO_iff] at hpo ⊢
      intro c hc
      filter_upwards [hpo hc] with h hh
      refine le_trans ?_ hh
      rw [hval, show (1 - y ^ 2) ^ 2 = 0 by rw [hy_sq]; ring]
      simp only [smul_zero, sub_zero, Real.norm_eq_abs]; unfold smoothQuarticKernel
      split_ifs
      · exact le_rfl
      · simpa only [abs_zero] using abs_nonneg ((1 - (y + h) ^ 2) ^ 2)
    · have hev : smoothQuarticKernel =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(continuous_abs.tendsto y).eventually (lt_mem_nhds hy)] with t ht
        simp [smoothQuarticKernel, not_le.mpr ht]
      simpa [not_le.mpr hy] using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hd y).differentiableAt, ?_⟩
  rw [show deriv smoothQuarticKernel = fun y : ℝ ↦ if |y| ≤ 1 then -4 * y * (1 - y ^ 2) else 0
    from funext fun y ↦ (hd y).deriv]
  exact continuous_cutoff_unit (by fun_prop) (by norm_num) (by norm_num)

theorem continuous_smoothQuarticKernel : Continuous smoothQuarticKernel :=
  contDiff_one_smoothQuarticKernel.continuous

/-- Boundary-truncation counterexample for `nonperiodicStiffnessEntry`: for the smooth positive
even quartic kernel with `δ = 1`, the `(1, -1)` non-periodic stiffness entry is strictly smaller
in real part than both the periodic anti-diagonal entry `2π(β - γ_1)` and the literal half-range
expression `2π(β - ∫_0^1 C(y) cos(y) dy)`. -/
theorem nonperiodicStiffnessEntry_one_neg_one_ne :
    (nonperiodicStiffnessEntry 1 smoothQuarticKernel 1 (-1)).re <
        2 * Real.pi * peridynamicFourierMultiplier 1 smoothQuarticKernel 1 ∧
      2 * Real.pi * peridynamicFourierMultiplier 1 smoothQuarticKernel 1 <
        2 * Real.pi *
          (horizonMass 1 smoothQuarticKernel -
            ∫ x' in (0 : ℝ)..1, smoothQuarticKernel x' * Real.cos x') := by
  let g : ℝ → ℝ := fun y ↦ smoothQuarticKernel y * (1 - Real.cos y)
  have hg_cont : Continuous g :=
    continuous_smoothQuarticKernel.mul (continuous_const.sub Real.continuous_cos)
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦
    mul_nonneg (smoothQuarticKernel_nonneg y) (sub_nonneg.2 (Real.cos_le_one y))
  let F : ℝ → ℂ := fun y ↦ (smoothQuarticKernel y : ℂ) * (1 - fourierMode 1 y)
  have hF_cont : Continuous F :=
    (Complex.continuous_ofReal.comp continuous_smoothQuarticKernel).mul
      (by simp only [fourierMode_def]; fun_prop)
  have hF_re : ∀ y : ℝ, (F y).re = g y := fun y ↦ by
    have hfm : fourierMode 1 y = (Real.cos y : ℂ) + Complex.I * (Real.sin y : ℂ) := by
      simpa [one_mul] using fourierMode_eq_cos_add_sin 1 y
    simp only [F, g, hfm, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  let innerC : ℝ → ℂ := fun x ↦
    ∫ y in (max 0 (x - 1) - x)..(min (2 * Real.pi) (x + 1) - x), F y
  have hinnerC_eq : ∀ x : ℝ, -(fourierMode (-1) x *
      ∫ x' in (max 0 (x - 1))..(min (2 * Real.pi) (x + 1)),
        (smoothQuarticKernel (x - x') : ℂ) * (fourierMode 1 x' - fourierMode 1 x)) = innerC x := by
    intro x
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    have hintegrand : ∫ x' in (max 0 (x - 1))..(min (2 * Real.pi) (x + 1)),
        -(fourierMode (-1) x * ((smoothQuarticKernel (x - x') : ℂ) *
          (fourierMode 1 x' - fourierMode 1 x))) =
        ∫ x' in (max 0 (x - 1))..(min (2 * Real.pi) (x + 1)), F (x' - x) := by
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      dsimp [F]
      have hsk : smoothQuarticKernel (x - x') = smoothQuarticKernel (x' - x) := by
        rw [← smoothQuarticKernel_even (x' - x), neg_sub]
      have hm1 : fourierMode (-1) x * fourierMode 1 x' = fourierMode 1 (x' - x) := by
        rw [fourierMode_def, fourierMode_def, fourierMode_def, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hm2 : fourierMode (-1) x * fourierMode 1 x = 1 := by rw [← fourierMode_add]; simp
      rw [hsk]; linear_combination (smoothQuarticKernel (x' - x) : ℂ) * (hm2 - hm1)
    rw [hintegrand]
    exact intervalIntegral.integral_comp_sub_right F x
  have hinnerC_cont : Continuous innerC := by
    let G : ℝ → ℂ := fun t ↦ ∫ y in (0 : ℝ)..t, F y
    have hG_cont : Continuous G :=
      intervalIntegral.continuous_primitive (fun a b ↦ hF_cont.intervalIntegrable a b) 0
    have hdiff : innerC = fun x ↦ G (min (2 * Real.pi) (x + 1) - x) - G (max 0 (x - 1) - x) := by
      ext x
      exact (intervalIntegral.integral_interval_sub_left
        (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)).symm
    rw [hdiff]
    exact (hG_cont.comp ((continuous_const.min (continuous_id.add continuous_const)).sub
      continuous_id)).sub (hG_cont.comp ((continuous_const.max (continuous_id.sub
        continuous_const)).sub continuous_id))
  let innerR : ℝ → ℝ := fun x ↦
    ∫ y in (max 0 (x - 1) - x)..(min (2 * Real.pi) (x + 1) - x), g y
  have hinnerR_eq : ∀ x : ℝ, (innerC x).re = innerR x := fun x ↦ by
    change Complex.reCLM (∫ y in (max 0 (x - 1) - x)..(min (2 * Real.pi) (x + 1) - x), F y) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hF_cont.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ ↦ hF_re y
  have hinnerR_cont : Continuous innerR :=
    (Complex.continuous_re.comp hinnerC_cont).congr hinnerR_eq
  have hre_outer : (nonperiodicStiffnessEntry 1 smoothQuarticKernel 1 (-1)).re =
      ∫ x in (0 : ℝ)..(2 * Real.pi), innerR x := by
    have hrew : nonperiodicStiffnessEntry 1 smoothQuarticKernel 1 (-1) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), innerC x := by
      rw [nonperiodicStiffnessEntry, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ hinnerC_eq x
    change Complex.reCLM (nonperiodicStiffnessEntry 1 smoothQuarticKernel 1 (-1)) = _
    rw [hrew, ← Complex.reCLM.intervalIntegral_comp_comm (hinnerC_cont.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ ↦ hinnerR_eq x
  have hper_eq : peridynamicFourierMultiplier 1 smoothQuarticKernel 1 = ∫ y in (-1 : ℝ)..1, g y :=
    intervalIntegral.integral_congr fun y _ ↦ by simp [g]
  let c0 : ℝ := ∫ y in (-1 : ℝ)..(-1 / 4 : ℝ), g y
  have hc0_pos : 0 < c0 := by
    refine intervalIntegral.integral_pos (by norm_num) hg_cont.continuousOn
      (fun y _ ↦ hg_nonneg y) ⟨-1 / 2, by norm_num, mul_pos ?_ ?_⟩
    · simp [smoothQuarticKernel]; norm_num
    · rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.cos_neg]
      have hsub : Real.cos (1 / 2) < 1 := by
        simpa only [Real.cos_zero] using Real.strictAntiOn_cos
          (left_mem_Icc.mpr Real.pi_pos.le)
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by norm_num)
      linarith
  have hle_per : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      innerR x ≤ peridynamicFourierMultiplier 1 smoothQuarticKernel 1 := fun x hx ↦ by
    rw [hper_eq]
    have hlo : -1 ≤ max 0 (x - 1) - x := by
      have : -1 ≤ x - 1 - x := by ring_nf; linarith
      linarith [le_max_right (0 : ℝ) (x - 1)]
    have hhi : min (2 * Real.pi) (x + 1) - x ≤ 1 := by
      linarith [min_le_right (2 * Real.pi) (x + 1)]
    have hab : max 0 (x - 1) - x ≤ min (2 * Real.pi) (x + 1) - x := by
      have : max 0 (x - 1) ≤ min (2 * Real.pi) (x + 1) :=
        max_le (le_min Real.two_pi_pos.le (by linarith [hx.1]))
          (le_min (by linarith [hx.2]) (by linarith))
      linarith
    exact intervalIntegral.integral_mono_interval hlo hab hhi
      (Filter.Eventually.of_forall hg_nonneg) (hg_cont.intervalIntegrable _ _)
  have hle_left : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4 : ℝ),
      innerR x ≤ peridynamicFourierMultiplier 1 smoothQuarticKernel 1 - c0 := fun x hx ↦ by
    have hmax : max 0 (x - 1) - x = -x := by rw [max_eq_left (by linarith [hx.2])]; ring
    have hmin : min (2 * Real.pi) (x + 1) - x = 1 := by
      rw [min_eq_right (by linarith [hx.2, Real.pi_gt_three])]; ring
    have hsplit1 : peridynamicFourierMultiplier 1 smoothQuarticKernel 1 =
        (∫ y in (-1 : ℝ)..(-x), g y) + innerR x := by
      rw [hper_eq, show innerR x = ∫ y in (-x)..1, g y by dsimp [innerR]; rw [hmax, hmin]]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hsplit2 : c0 ≤ ∫ y in (-1 : ℝ)..(-x), g y :=
      intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by linarith [hx.2])
        (Filter.Eventually.of_forall hg_nonneg) (hg_cont.intervalIntegrable _ _)
    linarith
  have hint1 : ∫ x in (0 : ℝ)..(1 / 4 : ℝ), innerR x ≤
      (1 / 4 : ℝ) * (peridynamicFourierMultiplier 1 smoothQuarticKernel 1 - c0) := by
    calc ∫ x in (0 : ℝ)..(1 / 4 : ℝ), innerR x
        ≤ ∫ _x in (0 : ℝ)..(1 / 4 : ℝ),
            (peridynamicFourierMultiplier 1 smoothQuarticKernel 1 - c0) :=
          intervalIntegral.integral_mono_on (by norm_num) (hinnerR_cont.intervalIntegrable _ _)
            intervalIntegrable_const hle_left
      _ = (1 / 4 : ℝ) * (peridynamicFourierMultiplier 1 smoothQuarticKernel 1 - c0) := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hint2 : ∫ x in (1 / 4 : ℝ)..(2 * Real.pi), innerR x ≤
      (2 * Real.pi - 1 / 4) * peridynamicFourierMultiplier 1 smoothQuarticKernel 1 := by
    calc ∫ x in (1 / 4 : ℝ)..(2 * Real.pi), innerR x
        ≤ ∫ _x in (1 / 4 : ℝ)..(2 * Real.pi),
            peridynamicFourierMultiplier 1 smoothQuarticKernel 1 :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_gt_three])
            (hinnerR_cont.intervalIntegrable _ _) intervalIntegrable_const
            (fun x hx ↦ hle_per x ⟨by linarith [hx.1], hx.2⟩)
      _ = (2 * Real.pi - 1 / 4) * peridynamicFourierMultiplier 1 smoothQuarticKernel 1 := by simp
  refine ⟨?_, ?_⟩
  · rw [hre_outer, ← intervalIntegral.integral_add_adjacent_intervals
      (hinnerR_cont.intervalIntegrable 0 (1 / 4))
      (hinnerR_cont.intervalIntegrable (1 / 4) (2 * Real.pi))]
    nlinarith
  · rw [peridynamicFourierMultiplier_eq_sub (continuous_smoothQuarticKernel.intervalIntegrable _ _),
      fourierCosineMoment_def]
    have hsplit_cos : ∫ y in (-1 : ℝ)..1, smoothQuarticKernel y * Real.cos (1 * y) =
        (∫ y in (-1 : ℝ)..0, smoothQuarticKernel y * Real.cos y) +
          ∫ y in (0 : ℝ)..1, smoothQuarticKernel y * Real.cos y := by
      simp_rw [one_mul]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_smoothQuarticKernel.mul Real.continuous_cos).intervalIntegrable _ _)
        ((continuous_smoothQuarticKernel.mul Real.continuous_cos).intervalIntegrable _ _)).symm
    have hneg_pos : 0 < ∫ y in (-1 : ℝ)..0, smoothQuarticKernel y * Real.cos y := by
      refine intervalIntegral.integral_pos (by norm_num)
        (continuous_smoothQuarticKernel.mul Real.continuous_cos).continuousOn
        (fun y hy ↦ mul_nonneg (smoothQuarticKernel_nonneg y) (by
          rw [← Real.cos_neg]
          exact Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hy.2, Real.pi_pos], by linarith [hy.1, Real.pi_gt_three]⟩))
        ⟨-1 / 2, by norm_num, mul_pos (by simp [smoothQuarticKernel]; norm_num) (by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.cos_neg]
          exact Real.cos_pos_of_mem_Ioo (x := 1 / 2)
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩)⟩
    have hcos_lt : ∫ y in (0 : ℝ)..1, smoothQuarticKernel y * Real.cos y <
        ∫ y in (-1 : ℝ)..1, smoothQuarticKernel y * Real.cos (1 * y) := by
      linarith
    have hdiff_lt : horizonMass 1 smoothQuarticKernel -
        ∫ y in (-1 : ℝ)..1, smoothQuarticKernel y * Real.cos (1 * y) <
        horizonMass 1 smoothQuarticKernel -
          ∫ x' in (0 : ℝ)..1, smoothQuarticKernel x' * Real.cos x' := by linarith
    exact mul_lt_mul_of_pos_left hdiff_lt Real.two_pi_pos

end GalerkinSystem

end Papers.arxiv_2105_14483
