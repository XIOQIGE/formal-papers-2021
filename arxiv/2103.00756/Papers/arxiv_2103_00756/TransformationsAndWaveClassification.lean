module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_00756.ContinuumModelAndWaveS1

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetry Transformations and Classification of Travelling Waves S2, S3, and S4

This module formalizes under standard Lean axioms the variable transformations $T_1$ and $T_2$
(together with the travelling-wave reduction $\tilde{T}_2$), the explicit speeds and profiles of
the travelling wave solutions S2, S3, and S4, their derivations from S1 via $T_1$ and $T_2$, and
the cell-impenetrability positivity criteria for S2 and S4 from Nizhum Rahman, Robert Marangell,
and Dietmar Oelz, *Classification and stability analysis of polarising and depolarising travelling
wave solutions for a model of collective cell migration* (`arXiv:2103.00756v1`).

## Main declarations

- **Transformation $T_1$**: `transformT1Coord`, `transformT1RecipDensity`,
  `isTravellingWaveODESolutionOn_transformT1`.
- **Transformation $T_2$ and $\tilde{T}_2$**: `transformT2Density`, `transformT2Polarity`,
  `continuumVelocity_transformT2`, `isContinuumPDESolutionOn_transformT2`, `transformT2WaveSpeed`,
  `transformT2WaveDensity`, `transformT2WavePolarity`, `isContinuumPDESolutionOn_transformT2Wave`.
- **Waves S2, S3, and S4**: `speedS2`, `densityS2`, `polarityS2`, `densityS2_transformT1Coord_S1`,
  `polarityS2_transformT1Coord_S1`, `contDiff_one_polarityS2`, `isContinuumPDESolutionOn_S2`,
  `speedS3`, `densityS3`, `polarityS3`, `densityS3_eq_transformT2WaveDensity_S1`,
  `polarityS3_eq_transformT2WavePolarity_S1`, `isContinuumPDESolutionOn_S3`, `speedS4`,
  `densityS4`, `polarityS4`, `densityS4_eq_transformT2WaveDensity_S2`,
  `polarityS4_eq_transformT2WavePolarity_S2`, `isContinuumPDESolutionOn_S4`,
  `all_four_waves_physical_half_four`.
- **Impenetrability criteria**: `forall_densityS2_pos_iff`, `forall_densityS4_pos_iff`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 3 (``, `lines 159–249`): transformations $T_1$
  (`lines 166–171`), $T_2$ and $\tilde{T}_2$ (`lines 173–184`, `246–247`), and waves S2–S4.
- Appendix C (``, `lines 208, 238, 879–890`): physical speed conditions
  $s_2 > 1$ (`forall_densityS2_pos_iff`) and $s_4 < 0$ (`forall_densityS4_pos_iff`).

## Formalization Notes

None in Section 3 or Appendix C.
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace Papers.arxiv_2103_00756

/-! ### 1. Transformation $T_1$ on travelling wave ODE solutions -/

/-- Transformed moving-frame coordinate $\bar{z}(z) = \int_0^z (1 - 2 R(u))\,du$ of $T_1$. -/
noncomputable def transformT1Coord (R : ℝ → ℝ) (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, (1 - 2 * R u)

/-- Definitional unfolding of `transformT1Coord`. -/
theorem transformT1Coord_def (R : ℝ → ℝ) (z : ℝ) :
    transformT1Coord R z = ∫ u in (0 : ℝ)..z, (1 - 2 * R u) := by rfl

@[simp, grind =] theorem transformT1Coord_zero (R : ℝ → ℝ) : transformT1Coord R 0 = 0 := by
  rw [transformT1Coord_def, intervalIntegral.integral_same]

/-- Reciprocal-density map $\bar{y} = 1 / (2 - 1 / y)$ solving $1 / y + 1 / \bar{y} = 2$. -/
noncomputable def transformT1RecipDensity (y : ℝ) : ℝ := 1 / (2 - 1 / y)

/-- Definitional unfolding of `transformT1RecipDensity`. -/
theorem transformT1RecipDensity_def (y : ℝ) : transformT1RecipDensity y = 1 / (2 - 1 / y) := by rfl

/-- If $y > 1 / 2$, then $1 / (2 - 1 / y) > 1 / 2$. -/
theorem half_lt_transformT1RecipDensity {y : ℝ} (hy : 1 / 2 < y) :
    1 / 2 < transformT1RecipDensity y := by
  have hy0 : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans hy
  have h1y_lt : 1 / y < 2 := (div_lt_iff₀ hy0).mpr (by linarith)
  have h1y_pos : 0 < 1 / y := one_div_pos.mpr hy0
  rw [transformT1RecipDensity_def]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- If $1 / 2 < y < 1$, then $1 / (2 - 1 / y) > 1$. -/
theorem one_lt_transformT1RecipDensity {y : ℝ} (hy : 1 / 2 < y) (hy1 : y < 1) :
    1 < transformT1RecipDensity y := by
  have hy0 : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans hy
  have h1y_lt : 1 / y < 2 := (div_lt_iff₀ hy0).mpr (by linarith)
  have h1y_gt : 1 < 1 / y := (one_lt_div hy0).mpr hy1
  rw [transformT1RecipDensity_def, one_lt_div (by linarith)]; linarith

/-- Defining harmonic relation $1 / y + 1 / \bar{y} = 2$ for $y > 1 / 2$. -/
theorem one_div_add_one_div_transformT1RecipDensity {y : ℝ} (hy : 1 / 2 < y) :
    1 / y + 1 / transformT1RecipDensity y = 2 := by
  have hy_ne : y ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans hy).ne'
  have h2y : 2 * y - 1 ≠ 0 := by linarith
  rw [transformT1RecipDensity_def]; field_simp; ring

/-- `transformT1RecipDensity` is an involution on $(1 / 2, \infty)$. -/
theorem transformT1RecipDensity_involutive {y : ℝ} (hy : 1 / 2 < y) :
    transformT1RecipDensity (transformT1RecipDensity y) = y := by
  have hy_ne : y ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans hy).ne'
  have h2y : 2 * y - 1 ≠ 0 := by linarith
  rw [transformT1RecipDensity_def, transformT1RecipDensity_def]; field_simp; ring

/-- Derivative $(d / dy)(1 / (2 - 1 / y)) = -(\bar{y} / y)^2$ on $(1 / 2, \infty)$. -/
theorem hasDerivAt_transformT1RecipDensity {y : ℝ} (hy : 1 / 2 < y) :
    HasDerivAt transformT1RecipDensity (-(transformT1RecipDensity y) ^ 2 / y ^ 2) y := by
  have hy0 : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans hy
  have hy_ne : y ≠ 0 := hy0.ne'
  have h1y_lt : 1 / y < 2 := (div_lt_iff₀ hy0).mpr (by linarith)
  have hden_ne : 2 - 1 / y ≠ 0 := by linarith
  have h2y_ne : 2 * y - 1 ≠ 0 := by linarith
  have hsub : HasDerivAt (fun u ↦ 2 - 1 / u) (1 / y ^ 2) y := by
    convert (hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_inv hy_ne) using 1
    · ext u; simp [one_div]
    · ring
  convert hsub.inv hden_ne using 1
  · ext u; simp [transformT1RecipDensity_def, one_div]
  · rw [transformT1RecipDensity_def]; field_simp

/-- Fundamental theorem of calculus: $(\mathrm{transformT1Coord}\ R)'(z) = 1 - 2 R(z)$ when $R$
is continuous. -/
theorem hasDerivAt_transformT1Coord {R : ℝ → ℝ} (hR : Continuous R) (z : ℝ) :
    HasDerivAt (transformT1Coord R) (1 - 2 * R z) z := by
  have hg : Continuous (fun u ↦ 1 - 2 * R u) := continuous_const.sub (continuous_const.mul hR)
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 z)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

/-- When $R$ is continuous and $R(z) > 1 / 2$ everywhere, `transformT1Coord R` is strictly
decreasing. -/
theorem strictAnti_transformT1Coord {R : ℝ → ℝ} (hR : Continuous R) (hgt : ∀ z, 1 / 2 < R z) :
    StrictAnti (transformT1Coord R) := by
  refine strictAnti_of_deriv_neg fun z ↦ ?_
  rw [(hasDerivAt_transformT1Coord hR z).deriv]; linarith [hgt z]

private theorem hasDerivAt_invFun_transformT1Coord {R : ℝ → ℝ} (hR : Continuous R)
    (hgt : ∀ z, 1 / 2 < R z) (z : ℝ) :
    (∀ᶠ w in 𝓝 (transformT1Coord R z),
      transformT1Coord R (Function.invFun (transformT1Coord R) w) = w) ∧
    HasDerivAt (Function.invFun (transformT1Coord R)) (1 / (1 - 2 * R z))
      (transformT1Coord R z) := by
  set φ := transformT1Coord R
  set ψ := Function.invFun φ
  have hanti : StrictAnti φ := strictAnti_transformT1Coord hR hgt
  have hcont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_transformT1Coord hR u).continuousAt
  have hleft : Function.LeftInverse ψ φ := Function.leftInverse_invFun hanti.injective
  have hrange_sub : ∀ a b : ℝ, a < b → Set.Ioo (φ b) (φ a) ⊆ Set.range φ := fun a b hab w hw ↦ by
    obtain ⟨u, _, rfl⟩ := intermediate_value_Ioo' hab.le hcont.continuousOn hw
    exact ⟨u, rfl⟩
  have hev : ∀ᶠ w in 𝓝 (φ z), φ (ψ w) = w := by
    filter_upwards [Ioo_mem_nhds (hanti (show z < z + 1 by linarith))
      (hanti (show z - 1 < z by linarith))] with w hw
    exact Function.invFun_eq (hrange_sub (z - 1) (z + 1) (by linarith) hw)
  have hψ_cont : ContinuousAt ψ (φ z) := by
    rw [ContinuousAt, hleft z, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhds (hanti (show z < z + 1 by linarith)) (hanti ha)] with w hw
      have hφw := Function.invFun_eq (hrange_sub a (z + 1) (ha.trans (by linarith)) hw)
      by_contra! hle
      exact not_lt_of_ge (hφw ▸ hanti.antitone hle) hw.2
    · filter_upwards [Ioo_mem_nhds (hanti hb) (hanti (show z - 1 < z by linarith))] with w hw
      have hφw := Function.invFun_eq
        (hrange_sub (z - 1) b ((by linarith : z - 1 < z).trans hb) hw)
      by_contra! hle
      exact not_lt_of_ge (hφw ▸ hanti.antitone hle) hw.1
  have hφ' : HasDerivAt φ (1 - 2 * R (ψ (φ z))) (ψ (φ z)) :=
    hasDerivAt_transformT1Coord hR (ψ (φ z))
  have hne : 1 - 2 * R (ψ (φ z)) ≠ 0 := by linarith [hgt (ψ (φ z))]
  refine ⟨hev, ?_⟩
  convert hφ'.of_local_left_inverse hψ_cont hne hev using 1
  rw [hleft z, one_div]

/-- General $T_1$ invariance of the travelling wave ODE system: if $R$ is continuous with $R(z) >
1 / 2$ everywhere, $\kappa \ne 0$, $s \ne 0$, and $(\bar{R}, \bar{A})$ satisfy
$\bar{R}(\bar{z}(z)) = 1 / (2 - 1 / R(z))$ and $\bar{A}(\bar{z}(z)) = A(z)$, then $T_1$ maps any
travelling wave ODE solution on $S$ at speed $s$ to a solution on $\bar{z}(S)$ at speed $-s$. -/
theorem isTravellingWaveODESolutionOn_transformT1 {α κ s : ℝ} {S : Set ℝ} {R A Rbar Abar : ℝ → ℝ}
    (hR_cont : Continuous R) (hR_gt : ∀ z, 1 / 2 < R z)
    (hRbar : ∀ z, Rbar (transformT1Coord R z) = transformT1RecipDensity (R z))
    (hAbar : ∀ z, Abar (transformT1Coord R z) = A z)
    (hκ : κ ≠ 0) (hs : s ≠ 0) (hsol : IsTravellingWaveODESolutionOn α κ s S R A) :
    IsTravellingWaveODESolutionOn α κ (-s) (transformT1Coord R '' S) Rbar Abar := by
  rw [isTravellingWaveODESolutionOn_iff] at hsol ⊢
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hRpos, hR', hA'⟩ := hsol z hz
  obtain ⟨hev_inv, hψ'⟩ := hasDerivAt_invFun_transformT1Coord hR_cont hR_gt z
  set φ := transformT1Coord R
  set ψ := Function.invFun φ
  have hleft : ψ (φ z) = z :=
    Function.leftInverse_invFun (strictAnti_transformT1Coord hR_cont hR_gt).injective z
  have hRz_gt : 1 / 2 < R z := hR_gt z
  have hRbar_pos : 0 < Rbar (φ z) := by
    rw [hRbar z]
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_transformT1RecipDensity hRz_gt)
  have hRz_ne : R z ≠ 0 := hRpos.ne'
  have h2Rz : 2 * R z - 1 ≠ 0 := by linarith
  have h1m2Rz : 1 - 2 * R z ≠ 0 := by linarith
  refine ⟨hRbar_pos, ?_, ?_⟩
  · have hevR : Rbar =ᶠ[𝓝 (φ z)] fun w ↦ transformT1RecipDensity (R (ψ w)) := by
      filter_upwards [hev_inv] with w hw; simpa [hw] using hRbar (ψ w)
    have hcomp₁ : HasDerivAt (fun u ↦ transformT1RecipDensity (R u))
        (-(transformT1RecipDensity (R z)) ^ 2 / (R z) ^ 2 *
          travWaveDensityRHS α κ s (R z) (A z)) (ψ (φ z)) := by
      rw [hleft]
      exact (hasDerivAt_transformT1RecipDensity hRz_gt).comp z hR'
    have hcomp₂ : HasDerivAt (fun w ↦ transformT1RecipDensity (R (ψ w)))
        (travWaveDensityRHS α κ (-s) (Rbar (φ z)) (Abar (φ z))) (φ z) := by
      convert hcomp₁.comp (φ z) hψ' using 1
      · rfl
      · rw [hRbar z, hAbar z, travWaveDensityRHS_def, travWaveDensityRHS_def,
          transformT1RecipDensity_def]
        field_simp; ring
    exact hcomp₂.congr_of_eventuallyEq hevR
  · have hevA : Abar =ᶠ[𝓝 (φ z)] fun w ↦ A (ψ w) := by
      filter_upwards [hev_inv] with w hw; simpa [hw] using hAbar (ψ w)
    have hA'z : HasDerivAt A (travWavePolarityRHS s (R z) (A z)) (ψ (φ z)) := by rwa [hleft]
    have hcompA : HasDerivAt (fun w ↦ A (ψ w))
        (travWavePolarityRHS (-s) (Rbar (φ z)) (Abar (φ z))) (φ z) := by
      convert hA'z.comp (φ z) hψ' using 1
      · rfl
      · rw [hRbar z, hAbar z, travWavePolarityRHS_def, travWavePolarityRHS_def,
          transformT1RecipDensity_def]
        field_simp; ring
    exact hcompA.congr_of_eventuallyEq hevA

/-! ### 2. Transformation $T_2$ and $\tilde{T}_2$ on continuum PDE solutions -/

/-- Transformed space-time density field $\bar{\rho}(x, t) = \rho(t - x, t)$ under $T_2$. -/
def transformT2Density (ρ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ρ (t - x) t

/-- Definitional unfolding of `transformT2Density`. -/
theorem transformT2Density_def (ρ : ℝ → ℝ → ℝ) (x t : ℝ) :
    transformT2Density ρ x t = ρ (t - x) t := by rfl

/-- Transformed space-time polarity field $\bar{a}(x, t) = 1 - a(t - x, t)$ under $T_2$. -/
def transformT2Polarity (a : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := 1 - a (t - x) t

/-- Definitional unfolding of `transformT2Polarity`. -/
theorem transformT2Polarity_def (a : ℝ → ℝ → ℝ) (x t : ℝ) :
    transformT2Polarity a x t = 1 - a (t - x) t := by rfl

@[simp, grind =] theorem transformT2Density_involutive (ρ : ℝ → ℝ → ℝ) :
    transformT2Density (transformT2Density ρ) = ρ := by ext x t; simp [transformT2Density_def]

@[simp, grind =] theorem transformT2Polarity_involutive (a : ℝ → ℝ → ℝ) :
    transformT2Polarity (transformT2Polarity a) = a := by ext x t; simp [transformT2Polarity_def]

/-- Perturbation linearity of `transformT2Density`. -/
theorem transformT2Density_add (ρ δρ : ℝ → ℝ → ℝ) :
    transformT2Density (ρ + δρ) = transformT2Density ρ + transformT2Density δρ := by
  ext x t; simp [transformT2Density_def]

/-- Perturbation correspondence for `transformT2Polarity`. -/
theorem transformT2Polarity_add (a δa : ℝ → ℝ → ℝ) :
    transformT2Polarity (a + δa) = transformT2Polarity a - transformT2Density δa := by
  ext x t; simp [transformT2Polarity_def, transformT2Density_def]; ring

/-- Velocity reversal under $T_2$: whenever $a(t - x, t) \ne \alpha$ and $y \mapsto \rho(y, t)$
is differentiable at $t - x$, $\bar{v}(x, t) = 1 - v(t - x, t)$. -/
theorem continuumVelocity_transformT2 {α κ : ℝ} {ρ a : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ y t) (t - x)) (hne : a (t - x) t ≠ α) :
    continuumVelocity (1 - α) κ (transformT2Density ρ) (transformT2Polarity a) x t =
      1 - continuumVelocity α κ ρ a (t - x) t := by
  have hrefl : HasDerivAt (fun y ↦ t - y) (-1) x := by
    convert (hasDerivAt_const x t).sub (hasDerivAt_id x) using 1; · rfl
    · ring
  have hd : HasDerivAt (fun y ↦ transformT2Density ρ y t)
      (-deriv (fun y ↦ ρ y t) (t - x)) x := by
    convert hρx.hasDerivAt.comp x hrefl using 1; · rfl
    · ring
  rw [continuumVelocity_def, continuumVelocity_def, transformT2Density_def,
    transformT2Polarity_def, activeMotility_one_sub_of_ne hne, hd.deriv]; ring

private theorem hasDerivAt_diag_sub_of_differentiableAt {f : ℝ → ℝ → ℝ} {x t fx ft : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t - x, t))
    (hfx : HasDerivAt (fun y ↦ f y t) fx (t - x))
    (hft : HasDerivAt (fun s ↦ f (t - x) s) ft t) :
    HasDerivAt (fun s ↦ f (s - x) s) (fx + ft) t := by
  let L := fderiv ℝ (Function.uncurry f) (t - x, t)
  have hL : HasFDerivAt (Function.uncurry f) L (t - x, t) := hf.hasFDerivAt
  have hx' : HasDerivAt (fun y ↦ f y t) (L (1, 0)) (t - x) := by
    simpa [Function.comp_def] using
      hL.comp_hasDerivAt_of_eq (t - x)
        ((hasDerivAt_id' (t - x)).prodMk (hasDerivAt_const (t - x) t)) rfl
  have ht' : HasDerivAt (fun s ↦ f (t - x) s) (L (0, 1)) t := by
    simpa [Function.comp_def] using
      hL.comp_hasDerivAt_of_eq t ((hasDerivAt_const t (t - x)).prodMk (hasDerivAt_id' t)) rfl
  have hdiag : HasDerivAt (fun s ↦ f (s - x) s) (L (1, 1)) t := by
    simpa [Function.comp_def] using
      hL.comp_hasDerivAt_of_eq t (((hasDerivAt_id' t).sub_const x).prodMk (hasDerivAt_id' t)) rfl
  have hsum : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> norm_num
  convert hdiag using 1
  rw [hsum, map_add, hx'.unique hfx, ht'.unique hft]

/-- General $T_2$ invariance of the 1D continuum PDE system: if $(\rho, a)$ is a jointly
differentiable classical solution on an open region $U \subseteq \mathbb{R} \times \mathbb{R}$
avoiding the switching threshold $a = \alpha$, then $(\bar{\rho}, \bar{a})$ solves the continuum
PDE system at threshold $1 - \alpha$ on $\{(x, t) \mid (t - x, t) \in U\}$. -/
theorem isContinuumPDESolutionOn_transformT2 {α κ : ℝ} {U : Set (ℝ × ℝ)} {ρ a : ℝ → ℝ → ℝ}
    (hU : IsOpen U)
    (hρ_diff : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry ρ) p)
    (ha_diff : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry a) p)
    (hne : ∀ x t, (x, t) ∈ U → a x t ≠ α)
    (hsol : IsContinuumPDESolutionOn α κ U ρ a) :
    IsContinuumPDESolutionOn (1 - α) κ {p : ℝ × ℝ | (p.2 - p.1, p.2) ∈ U}
      (transformT2Density ρ) (transformT2Polarity a) := by
  rw [isContinuumPDESolutionOn_iff] at hsol ⊢
  intro x t hxt
  change (t - x, t) ∈ U at hxt
  obtain ⟨hρpos, hρx, hJx, hax, hρt, hat⟩ := hsol (t - x) t hxt
  have hrefl : HasDerivAt (fun y ↦ t - y) (-1) x := by
    convert (hasDerivAt_const x t).sub (hasDerivAt_id x) using 1; · rfl
    · ring
  have hρ'x : HasDerivAt (fun y ↦ transformT2Density ρ y t)
      (-deriv (fun y ↦ ρ y t) (t - x)) x := by
    convert hρx.hasDerivAt.comp x hrefl using 1; · rfl
    · ring
  have ha'x : HasDerivAt (fun y ↦ transformT2Polarity a y t)
      (deriv (fun y ↦ a y t) (t - x)) x := by
    have h1 : HasDerivAt (fun z ↦ 1 - a z t) (-deriv (fun y ↦ a y t) (t - x)) (t - x) := by
      convert (hasDerivAt_const (t - x) (1 : ℝ)).sub hax.hasDerivAt using 1; ring
    convert h1.comp x hrefl using 1; · rfl
    · ring
  have hev_flux : (fun y ↦ transformT2Density ρ y t *
      continuumVelocity (1 - α) κ (transformT2Density ρ) (transformT2Polarity a) y t) =ᶠ[𝓝 x]
      (fun y ↦ ρ (t - y) t - ρ (t - y) t * continuumVelocity α κ ρ a (t - y) t) := by
    have hcont : Continuous (fun y : ℝ ↦ (t - y, t)) :=
      (continuous_const.sub continuous_id).prodMk continuous_const
    filter_upwards [(hU.preimage hcont).mem_nhds hxt] with y hy
    have hyU : (t - y, t) ∈ U := hy
    rw [continuumVelocity_transformT2 (hsol (t - y) t hyU).2.1 (hne (t - y) t hyU),
      transformT2Density_def]; ring
  have hflux' : HasDerivAt (fun y ↦ transformT2Density ρ y t *
      continuumVelocity (1 - α) κ (transformT2Density ρ) (transformT2Polarity a) y t)
      (-deriv (fun y ↦ ρ y t) (t - x) +
        deriv (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) (t - x)) x := by
    have hcomp : HasDerivAt
        (fun y ↦ ρ (t - y) t - ρ (t - y) t * continuumVelocity α κ ρ a (t - y) t)
        (-deriv (fun y ↦ ρ y t) (t - x) +
          deriv (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) (t - x)) x := by
      convert (hρx.hasDerivAt.sub hJx.hasDerivAt).comp x hrefl using 1; · rfl
      · ring
    exact hcomp.congr_of_eventuallyEq hev_flux
  have hρ't := hasDerivAt_diag_sub_of_differentiableAt (hρ_diff (t - x, t) hxt) hρx.hasDerivAt hρt
  have ha_diag := hasDerivAt_diag_sub_of_differentiableAt (ha_diff (t - x, t) hxt)
    hax.hasDerivAt hat
  have ha't : HasDerivAt (fun s ↦ transformT2Polarity a x s)
      (-(1 - continuumVelocity α κ ρ a (t - x) t) * deriv (fun y ↦ a y t) (t - x) -
        (1 - a (t - x) t) + (1 - continuumVelocity α κ ρ a (t - x) t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ha_diag using 1; · rfl
    · ring
  refine ⟨hρpos, hρ'x.differentiableAt, hflux'.differentiableAt, ha'x.differentiableAt, ?_, ?_⟩
  · rw [hflux'.deriv]; convert hρ't using 1; · rfl
    · ring
  · rw [continuumVelocity_transformT2 hρx (hne (t - x) t hxt), ha'x.deriv, transformT2Polarity_def]
    exact ha't

/-- Travelling-wave density profile transformation $\tilde{T}_2(R)(z) = R(-z)$. -/
def transformT2WaveDensity (R : ℝ → ℝ) (z : ℝ) : ℝ := R (-z)

/-- Definitional unfolding of `transformT2WaveDensity`. -/
theorem transformT2WaveDensity_def (R : ℝ → ℝ) (z : ℝ) : transformT2WaveDensity R z = R (-z) := by
  rfl

/-- Travelling-wave polarity profile transformation $\tilde{T}_2(A)(z) = 1 - A(-z)$. -/
def transformT2WavePolarity (A : ℝ → ℝ) (z : ℝ) : ℝ := 1 - A (-z)

/-- Definitional unfolding of `transformT2WavePolarity`. -/
theorem transformT2WavePolarity_def (A : ℝ → ℝ) (z : ℝ) :
    transformT2WavePolarity A z = 1 - A (-z) := by rfl

/-- Travelling-wave speed transformation $\tilde{T}_2(s) = 1 - s$. -/
def transformT2WaveSpeed (s : ℝ) : ℝ := 1 - s

/-- Definitional unfolding of `transformT2WaveSpeed`. -/
theorem transformT2WaveSpeed_def (s : ℝ) : transformT2WaveSpeed s = 1 - s := by rfl

/-- Compatibility of $T_2$ and $\tilde{T}_2$ on travelling wave density ansatzes. -/
theorem transformT2Density_travellingWave (R : ℝ → ℝ) (s x t : ℝ) :
    transformT2Density (fun y τ ↦ R (y - s * τ)) x t =
      transformT2WaveDensity R (x - transformT2WaveSpeed s * t) := by
  rw [transformT2Density_def, transformT2WaveDensity_def, transformT2WaveSpeed_def]
  exact congrArg R (by ring)

/-- Compatibility of $T_2$ and $\tilde{T}_2$ on travelling wave polarity ansatzes. -/
theorem transformT2Polarity_travellingWave (A : ℝ → ℝ) (s x t : ℝ) :
    transformT2Polarity (fun y τ ↦ A (y - s * τ)) x t =
      transformT2WavePolarity A (x - transformT2WaveSpeed s * t) := by
  rw [transformT2Polarity_def, transformT2WavePolarity_def, transformT2WaveSpeed_def]
  exact congrArg (fun u ↦ 1 - A u) (by ring)

/-- Travelling-wave corollary of `isContinuumPDESolutionOn_transformT2`: if $(R, A)$ solves the
travelling wave ODE system on an open set $S$ with $\kappa \ne 0$, $s \ne 0$, and $A(z) \ne
\alpha$ on $S$, then $(\tilde{T}_2 R, \tilde{T}_2 A)$ at speed $1 - s$ solves the continuum PDE
system at threshold $1 - \alpha$ on $\{(x, t) \mid -(x - (1 - s) t) \in S\}$. -/
theorem isContinuumPDESolutionOn_transformT2Wave {α κ s : ℝ} {S : Set ℝ} {R A : ℝ → ℝ}
    (hS : IsOpen S) (hκ : κ ≠ 0) (hs : s ≠ 0) (hne : ∀ z ∈ S, A z ≠ α)
    (hsol : IsTravellingWaveODESolutionOn α κ s S R A) :
    IsContinuumPDESolutionOn (1 - α) κ
      {p : ℝ × ℝ | -(p.1 - transformT2WaveSpeed s * p.2) ∈ S}
      (fun x t ↦ transformT2WaveDensity R (x - transformT2WaveSpeed s * t))
      (fun x t ↦ transformT2WavePolarity A (x - transformT2WaveSpeed s * t)) := by
  have hlin : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1 - s * p.2) :=
    differentiable_fst.sub (differentiable_snd.const_mul s)
  have hU : IsOpen {p : ℝ × ℝ | p.1 - s * p.2 ∈ S} := hS.preimage hlin.continuous
  have hρ_diff : ∀ p ∈ {p : ℝ × ℝ | p.1 - s * p.2 ∈ S},
      DifferentiableAt ℝ (Function.uncurry fun x t ↦ R (x - s * t)) p := fun p hp ↦
    ((isTravellingWaveODESolutionOn_iff.mp hsol _ hp).2.1.differentiableAt).comp p (hlin p)
  have ha_diff : ∀ p ∈ {p : ℝ × ℝ | p.1 - s * p.2 ∈ S},
      DifferentiableAt ℝ (Function.uncurry fun x t ↦ A (x - s * t)) p := fun p hp ↦
    ((isTravellingWaveODESolutionOn_iff.mp hsol _ hp).2.2.differentiableAt).comp p (hlin p)
  have h_pde := isContinuumPDESolutionOn_transformT2 hU hρ_diff ha_diff
    (fun _ _ hxt ↦ hne _ hxt) (isContinuumPDESolutionOn_of_travellingWave hS hκ hs hsol)
  have hρ_eq : transformT2Density (fun x t ↦ R (x - s * t)) =
      fun x t ↦ transformT2WaveDensity R (x - transformT2WaveSpeed s * t) := by
    ext x t; exact transformT2Density_travellingWave R s x t
  have ha_eq : transformT2Polarity (fun x t ↦ A (x - s * t)) =
      fun x t ↦ transformT2WavePolarity A (x - transformT2WaveSpeed s * t) := by
    ext x t; exact transformT2Polarity_travellingWave A s x t
  rw [hρ_eq, ha_eq] at h_pde
  refine isContinuumPDESolutionOn_mono (fun p hp ↦ ?_) h_pde
  change -(p.1 - transformT2WaveSpeed s * p.2) ∈ S at hp
  change (p.2 - p.1) - s * p.2 ∈ S
  have heq : (p.2 - p.1) - s * p.2 = -(p.1 - transformT2WaveSpeed s * p.2) := by
    rw [transformT2WaveSpeed_def]; ring
  rwa [heq]

/-! ### 3. Travelling Wave S2 (Polarisation Wave Caused by Colliding Cell Sheet) -/

/-- Wave speed $s_2 = \sqrt{\kappa (1 / \alpha - 1)}$ of the colliding-sheet polarisation wave. -/
noncomputable def speedS2 (α κ : ℝ) : ℝ := Real.sqrt (κ * (1 / α - 1))

/-- Definitional unfolding of `speedS2`. -/
theorem speedS2_def (α κ : ℝ) : speedS2 α κ = Real.sqrt (κ * (1 / α - 1)) := by rfl

/-- Exact speed reflection $s_2 = -s_1$. -/
theorem speedS2_eq_neg_speedS1 (α κ : ℝ) : speedS2 α κ = -speedS1 α κ := by
  rw [speedS2_def, speedS1_def, neg_neg]

/-- Integration constant $N = h(s_2 / (s_2 - 1))$ of the S2 density profile. -/
noncomputable def collidingConstS2 (α κ : ℝ) : ℝ :=
  collidingAux (speedS2 α κ / (speedS2 α κ - 1))

/-- Definitional unfolding of `collidingConstS2`. -/
theorem collidingConstS2_def (α κ : ℝ) :
    collidingConstS2 α κ = collidingAux (speedS2 α κ / (speedS2 α κ - 1)) := by rfl

/-- Density profile $R_2(z)$ of the polarisation wave S2 caused by a colliding cell sheet. -/
noncomputable def densityS2 (α κ z : ℝ) : ℝ :=
  if 0 ≤ z then collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ)
  else speedS2 α κ / (speedS2 α κ - 1)

/-- Definitional unfolding of `densityS2`. -/
theorem densityS2_def (α κ z : ℝ) :
    densityS2 α κ z = if 0 ≤ z then collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ)
      else speedS2 α κ / (speedS2 α κ - 1) := by rfl

/-- Polarity profile $A_2(z)$ of the polarisation wave S2 caused by a colliding cell sheet. -/
noncomputable def polarityS2 (α κ z : ℝ) : ℝ :=
  if 0 ≤ z then
    speedS2 α κ * α * (1 - 1 / collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ))
  else 1 + (α - 1) * Real.exp (z / (speedS2 α κ - 1))

/-- Definitional unfolding of `polarityS2`. -/
theorem polarityS2_def (α κ z : ℝ) :
    polarityS2 α κ z = if 0 ≤ z then
        speedS2 α κ * α * (1 - 1 / collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ))
      else 1 + (α - 1) * Real.exp (z / (speedS2 α κ - 1)) := by rfl

@[simp, grind =] theorem densityS2_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    densityS2 α κ z = collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ) := by
  rw [densityS2_def]; split_ifs; rfl

@[simp, grind =] theorem densityS2_of_lt {α κ z : ℝ} (hz : z < 0) :
    densityS2 α κ z = speedS2 α κ / (speedS2 α κ - 1) := by
  rw [densityS2_def]; split_ifs with hge; · linarith
  · rfl

@[simp, grind =] theorem polarityS2_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    polarityS2 α κ z = speedS2 α κ * α *
      (1 - 1 / collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ)) := by
  rw [polarityS2_def]; split_ifs; rfl

@[simp, grind =] theorem polarityS2_of_lt {α κ z : ℝ} (hz : z < 0) :
    polarityS2 α κ z = 1 + (α - 1) * Real.exp (z / (speedS2 α κ - 1)) := by
  rw [polarityS2_def]; split_ifs with hge; · linarith
  · rfl

section WaveS2Properties

variable {α κ : ℝ}

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $s_2 > 0$. -/
theorem speedS2_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) : 0 < speedS2 α κ := by
  rw [speedS2_eq_neg_speedS1]; linarith [speedS1_neg hα₀ hα₁ hκ]

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $s_2^2 = \kappa (1 / \alpha - 1)$. -/
theorem speedS2_sq (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    (speedS2 α κ) ^ 2 = κ * (1 / α - 1) := by
  rw [speedS2_eq_neg_speedS1, neg_sq, speedS1_sq hα₀ hα₁ hκ]

/-- When $s_2 > 1$, $s_2 / (s_2 - 1) > 1$. -/
theorem one_lt_speedS2_div_sub_one (hs₂ : 1 < speedS2 α κ) :
    1 < speedS2 α κ / (speedS2 α κ - 1) := (one_lt_div (by linarith)).mpr (by linarith)

/-- When $s_2 > 1$, $N = h(s_2 / (s_2 - 1)) < 0$. -/
theorem collidingConstS2_neg (hs₂ : 1 < speedS2 α κ) : collidingConstS2 α κ < 0 :=
  collidingAux_neg (one_lt_speedS2_div_sub_one hs₂)

/-- At $z = 0$, $R_2(0) = s_2 / (s_2 - 1)$ when $s_2 > 1$. -/
theorem densityS2_zero (hs₂ : 1 < speedS2 α κ) :
    densityS2 α κ 0 = speedS2 α κ / (speedS2 α κ - 1) := by
  rw [densityS2_of_nonneg le_rfl, zero_mul, zero_div, sub_zero, collidingConstS2_def,
    collidingAuxInv_collidingAux (one_lt_speedS2_div_sub_one hs₂)]

/-- At $z = 0$, $A_2(0) = \alpha$ when $s_2 > 1$. -/
theorem polarityS2_zero (hs₂ : 1 < speedS2 α κ) : polarityS2 α κ 0 = α := by
  have hs_ne : speedS2 α κ ≠ 0 := by linarith
  have hs1_ne : speedS2 α κ - 1 ≠ 0 := by linarith
  rw [polarityS2_of_nonneg le_rfl, ← densityS2_of_nonneg le_rfl, densityS2_zero hs₂]
  field_simp; ring

/-- When $0 < \kappa$ and $s_2 > 1$, $1 < R_2(z)$ for all $z \in \mathbb{R}$. -/
theorem one_lt_densityS2 (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (z : ℝ) :
    1 < densityS2 α κ z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [densityS2_of_nonneg hz]
    have hnonneg : 0 ≤ z * speedS2 α κ / κ := div_nonneg (mul_nonneg hz (by linarith)) hκ.le
    exact one_lt_collidingAuxInv (by linarith [collidingConstS2_neg hs₂])
  · rw [densityS2_of_lt hz]; exact one_lt_speedS2_div_sub_one hs₂

/-- When $0 < \kappa$ and $s_2 > 1$, $R_2(z) > 0$ for all $z \in \mathbb{R}$. -/
theorem densityS2_pos (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (z : ℝ) :
    0 < densityS2 α κ z := zero_lt_one.trans (one_lt_densityS2 hκ hs₂ z)

/-- When $0 < \kappa$ and $s_2 > 1$, $R_2$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_densityS2 (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    Continuous (densityS2 α κ) := by
  set f : ℝ → ℝ := fun z ↦ collidingAuxInv (collidingConstS2 α κ - z * speedS2 α κ / κ)
  set g : ℝ → ℝ := fun _ ↦ speedS2 α κ / (speedS2 α κ - 1)
  have hg : Continuous g := continuous_const
  have hf : ContinuousOn f (Set.Ici 0) := by
    refine continuousOn_collidingAuxInv.comp
      (continuous_const.sub ((continuous_id.mul continuous_const).div_const κ)).continuousOn ?_
    intro z (hz : 0 ≤ z)
    have hnonneg : 0 ≤ z * speedS2 α κ / κ := div_nonneg (mul_nonneg hz (by linarith)) hκ.le
    change collidingConstS2 α κ - z * speedS2 α κ / κ < 0
    linarith [collidingConstS2_neg hs₂]
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · refine hg.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hz] with u hu; exact (densityS2_of_lt hu).symm
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨hg.continuousWithinAt.congr (fun u (hu : u ≤ 0) ↦ ?_) (densityS2_zero hs₂),
      (hf 0 le_rfl).congr (fun _ hu ↦ densityS2_of_nonneg hu) (densityS2_of_nonneg le_rfl)⟩
    rcases lt_or_eq_of_le hu with hlt | rfl
    · exact densityS2_of_lt hlt
    · exact densityS2_zero hs₂
  · refine ((hf z hz.le).continuousAt (Ici_mem_nhds hz)).congr ?_
    filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u); exact (densityS2_of_nonneg hu.le).symm

/-! #### Exact $T_1$ Bridge $T_1(\mathrm{S1}) = \mathrm{S2}$ and $C^1$ Regularity -/

/-- When $s_2 > 1$, $R_1(z) > 1 / 2$ for every $z \in \mathbb{R}$. -/
theorem half_lt_densityS1_of_one_lt_speedS2 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (z : ℝ) :
    1 / 2 < densityS1 α κ z := by
  have hle := (densityS1_mem_Icc hα₀ hα₁ hκ z).1
  have hs_eq : speedS1 α κ = -speedS2 α κ := by rw [speedS2_eq_neg_speedS1, neg_neg]
  have hgt : 1 / 2 < speedS1 α κ / (speedS1 α κ - 1) := by
    rw [hs_eq, show -speedS2 α κ / (-speedS2 α κ - 1) = speedS2 α κ / (speedS2 α κ + 1) by
      have : -speedS2 α κ - 1 ≠ 0 := by linarith
      have : speedS2 α κ + 1 ≠ 0 := by linarith
      field_simp; ring]
    exact (div_lt_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact hgt.trans_le hle

/-- Global bijectivity of $\bar{z}(z) = \int_0^z (1 - 2 R_1(u))\,du$ onto $\mathbb{R}$ when $s_2
> 1$. -/
theorem bijOn_transformT1Coord_densityS1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    Set.BijOn (transformT1Coord (densityS1 α κ)) Set.univ Set.univ := by
  set φ := transformT1Coord (densityS1 α κ)
  have hcontR := continuous_densityS1 hα₀ hα₁ hκ
  have hanti := strictAnti_transformT1Coord hcontR
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂)
  have hcontφ : Continuous φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_transformT1Coord hcontR z).continuousAt
  refine ⟨Set.mapsTo_univ _ _, hanti.injective.injOn, fun w _ ↦ ?_⟩
  let c : ℝ := 1 - 2 * (speedS1 α κ / (speedS1 α κ - 1))
  have hc_neg : c < 0 := by
    have := half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ 0
    rw [densityS1_zero] at this; dsimp [c]; linarith
  have hdiff_anti : Antitone (fun z ↦ φ z - c * z) := by
    have hd : ∀ z, HasDerivAt (fun u ↦ φ u - c * u) ((1 - 2 * densityS1 α κ z) - c) z := fun z ↦ by
      convert (hasDerivAt_transformT1Coord hcontR z).sub ((hasDerivAt_id' z).const_mul c) using 1
      ring
    refine antitone_of_deriv_nonpos (fun z ↦ (hd z).differentiableAt) fun z ↦ ?_
    rw [(hd z).deriv]; dsimp [c]; linarith [(densityS1_mem_Icc hα₀ hα₁ hκ z).1]
  have h0 : φ 0 - c * 0 = 0 := by simp [φ]
  let a : ℝ := min 0 (w / c)
  have ha_neg : a ≤ 0 := min_le_left _ _
  have hwa : w ≤ φ a := by
    have hac : c * (w / c) ≤ c * a := mul_le_mul_of_nonpos_left (min_le_right _ _) hc_neg.le
    have hcancel : c * (w / c) = w := mul_div_cancel₀ w hc_neg.ne
    have hge : 0 ≤ φ a - c * a := h0 ▸ hdiff_anti ha_neg
    linarith
  let b : ℝ := max 0 (w / c)
  have hb_pos : 0 ≤ b := le_max_left _ _
  have hwb : φ b ≤ w := by
    have hbc : c * b ≤ c * (w / c) := mul_le_mul_of_nonpos_left (le_max_right _ _) hc_neg.le
    have hcancel : c * (w / c) = w := mul_div_cancel₀ w hc_neg.ne
    have hle : φ b - c * b ≤ 0 := h0 ▸ hdiff_anti hb_pos
    linarith
  obtain ⟨z, _, hzw⟩ := intermediate_value_Icc' (ha_neg.trans hb_pos) hcontφ.continuousOn ⟨hwb, hwa⟩
  exact ⟨z, trivial, hzw⟩

private theorem s1_recip_zero_eq_s2_div (hs₂ : 1 < speedS2 α κ) :
    transformT1RecipDensity (speedS1 α κ / (speedS1 α κ - 1)) =
      speedS2 α κ / (speedS2 α κ - 1) := by
  have hs_rel : speedS1 α κ = -speedS2 α κ := by rw [speedS2_eq_neg_speedS1, neg_neg]
  have : -speedS2 α κ - 1 ≠ 0 := by linarith
  have : speedS2 α κ ≠ 0 := by linarith
  have : speedS2 α κ - 1 ≠ 0 := by linarith
  rw [hs_rel, transformT1RecipDensity_def]
  have hrec : 1 / (-speedS2 α κ / (-speedS2 α κ - 1)) = (speedS2 α κ + 1) / speedS2 α κ := by
    field_simp; ring
  have hsub : 2 - (speedS2 α κ + 1) / speedS2 α κ = (speedS2 α κ - 1) / speedS2 α κ := by
    field_simp; ring
  rw [hrec, hsub, one_div_div]

private theorem transformT1Coord_densityS1_of_nonpos (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) {z : ℝ} (hz : z ≤ 0) :
    collidingAux (transformT1RecipDensity (densityS1 α κ z)) =
      collidingConstS2 α κ - transformT1Coord (densityS1 α κ) z * speedS2 α κ / κ := by
  set y : ℝ → ℝ := fun u ↦ departingAuxInv (departingConstS1 α κ - u * speedS1 α κ / κ)
  have hy_eq : ∀ u ≤ 0, densityS1 α κ u = y u := fun u hu ↦ by
    rcases lt_or_eq_of_le hu with hlt | rfl
    · exact densityS1_of_lt hlt
    · have hmem := speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ
      simp [y, departingConstS1_def, departingAuxInv_departingAux hmem.1 hmem.2]
  have hy_gt : ∀ u ≤ 0, 1 / 2 < y u := fun u hu ↦ by
    rw [← hy_eq u hu]; exact half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ u
  set Φ : ℝ → ℝ := fun u ↦ -κ / speedS2 α κ * collidingAux (transformT1RecipDensity (y u))
  have hs₂_ne : speedS2 α κ ≠ 0 := by linarith
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hs_rel : speedS1 α κ = -speedS2 α κ := by rw [speedS2_eq_neg_speedS1, neg_neg]
  have hΦ_deriv : ∀ u ∈ Set.uIcc 0 z, HasDerivAt Φ (1 - 2 * y u) u := by
    intro u hu
    rw [Set.uIcc_of_ge hz] at hu
    have hyu_gt : 1 / 2 < y u := hy_gt u hu.2
    have hyu_lt : y u < 1 := departingAuxInv_lt_one _
    have hyu_ne : y u ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans hyu_gt).ne'
    have h1my : 1 - y u ≠ 0 := sub_ne_zero.mpr hyu_lt.ne'
    have h2yu : 2 * y u - 1 ≠ 0 := by linarith
    have hybar_gt : 1 < transformT1RecipDensity (y u) :=
      one_lt_transformT1RecipDensity hyu_gt hyu_lt
    have hinner : HasDerivAt (fun v ↦ departingConstS1 α κ - v * speedS1 α κ / κ)
        (-speedS1 α κ / κ) u := by
      have hmul : HasDerivAt (fun v ↦ v * speedS1 α κ / κ) (speedS1 α κ / κ) u := by
        simpa using ((hasDerivAt_id u).mul_const (speedS1 α κ)).div_const κ
      convert (hasDerivAt_const u (departingConstS1 α κ)).sub hmul using 1; ring
    have hy' : HasDerivAt y (speedS1 α κ / κ * (y u) ^ 2 * (1 - y u)) u := by
      convert (hasDerivAt_departingAuxInv _).comp u hinner using 1
      · rfl
      · dsimp [y]; ring
    have hrec' := (hasDerivAt_transformT1RecipDensity hyu_gt).comp u hy'
    have hcol' := ((hasDerivAt_collidingAux hybar_gt).comp u hrec').const_mul (-κ / speedS2 α κ)
    convert hcol' using 1
    · rfl
    · have hybar_sub : transformT1RecipDensity (y u) - 1 = (1 - y u) / (2 * y u - 1) := by
        rw [transformT1RecipDensity_def]; field_simp; ring
      rw [hybar_sub, transformT1RecipDensity_def, hs_rel]; field_simp; ring
  have hy_cont : Continuous (fun u ↦ 1 - 2 * y u) :=
    continuous_const.sub (continuous_const.mul (continuous_departingAuxInv.comp
      (continuous_const.sub ((continuous_id.mul continuous_const).div_const κ))))
  have hint_eq : transformT1Coord (densityS1 α κ) z = ∫ u in (0 : ℝ)..z, (1 - 2 * y u) := by
    rw [transformT1Coord_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_ge hz] at hu; rw [hy_eq u hu.2]
  have hftc : transformT1Coord (densityS1 α κ) z = Φ z - Φ 0 := by
    rw [hint_eq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hy_cont.intervalIntegrable 0 z)
  have hΦ0 : collidingAux (transformT1RecipDensity (y 0)) = collidingConstS2 α κ := by
    rw [← hy_eq 0 le_rfl, densityS1_zero, s1_recip_zero_eq_s2_div hs₂, collidingConstS2_def]
  rw [hy_eq z hz]; dsimp [Φ] at hftc; rw [hΦ0] at hftc
  have hmul := congrArg (fun v ↦ v * (speedS2 α κ / κ)) hftc
  calc
    collidingAux (transformT1RecipDensity (y z))
      = collidingConstS2 α κ -
          (-κ / speedS2 α κ * collidingAux (transformT1RecipDensity (y z)) -
            -κ / speedS2 α κ * collidingConstS2 α κ) * (speedS2 α κ / κ) := by field_simp; ring
    _ = collidingConstS2 α κ - transformT1Coord (densityS1 α κ) z * speedS2 α κ / κ := by
          rw [← hmul]; ring

private theorem transformT1Coord_densityS1_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    transformT1Coord (densityS1 α κ) z =
      (1 - 2 * (speedS1 α κ / (speedS1 α κ - 1))) * z := by
  rw [transformT1Coord_def]
  have hcongr : ∫ u in (0 : ℝ)..z, (1 - 2 * densityS1 α κ u) =
      ∫ _ in (0 : ℝ)..z, (1 - 2 * (speedS1 α κ / (speedS1 α κ - 1))) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hz] at hu; rw [densityS1_of_nonneg hu.1]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Exact $T_1$ density bridge $T_1(\mathrm{S1}) = \mathrm{S2}$: for all $z \in \mathbb{R}$,
$R_2(\bar{z}(z)) = 1 / (2 - 1 / R_1(z))$. -/
theorem densityS2_transformT1Coord_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (z : ℝ) :
    densityS2 α κ (transformT1Coord (densityS1 α κ) z) =
      transformT1RecipDensity (densityS1 α κ z) := by
  have hanti := strictAnti_transformT1Coord (continuous_densityS1 hα₀ hα₁ hκ)
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂)
  rcases le_or_gt z 0 with hz | hz
  · have hφ_nonneg : 0 ≤ transformT1Coord (densityS1 α κ) z := by
      simpa [transformT1Coord_zero] using hanti.antitone hz
    rw [densityS2_of_nonneg hφ_nonneg,
      ← transformT1Coord_densityS1_of_nonpos hα₀ hα₁ hκ hs₂ hz]
    have hrec_gt : 1 < transformT1RecipDensity (densityS1 α κ z) := by
      rcases lt_or_eq_of_le hz with hlt | rfl
      · refine one_lt_transformT1RecipDensity
          (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ z) ?_
        rw [densityS1_of_lt hlt]; exact departingAuxInv_lt_one _
      · rw [densityS1_zero, s1_recip_zero_eq_s2_div hs₂]
        exact one_lt_speedS2_div_sub_one hs₂
    exact collidingAuxInv_collidingAux hrec_gt
  · have hφ_neg : transformT1Coord (densityS1 α κ) z < 0 := by
      simpa [transformT1Coord_zero] using hanti hz
    rw [densityS2_of_lt hφ_neg, densityS1_of_nonneg hz.le, s1_recip_zero_eq_s2_div hs₂]

/-- Exact $T_1$ polarity bridge $T_1(\mathrm{S1}) = \mathrm{S2}$: for all $z \in \mathbb{R}$,
$A_2(\bar{z}(z)) = A_1(z)$. -/
theorem polarityS2_transformT1Coord_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (z : ℝ) :
    polarityS2 α κ (transformT1Coord (densityS1 α κ) z) = polarityS1 α κ z := by
  have hanti := strictAnti_transformT1Coord (continuous_densityS1 hα₀ hα₁ hκ)
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂)
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hφ_pos : 0 < transformT1Coord (densityS1 α κ) z := by
      simpa [transformT1Coord_zero] using hanti hz
    rw [polarityS2_of_nonneg hφ_pos.le, ← densityS2_of_nonneg hφ_pos.le,
      densityS2_transformT1Coord_S1 hα₀ hα₁ hκ hs₂ z, polarityS1_of_lt hz,
      ← densityS1_of_lt hz, speedS2_eq_neg_speedS1]
    have h1 := one_div_add_one_div_transformT1RecipDensity
      (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ z)
    have hsub : 1 - 1 / transformT1RecipDensity (densityS1 α κ z) =
        -(1 - 1 / densityS1 α κ z) := by linarith
    rw [hsub]; ring
  · rw [transformT1Coord_zero, polarityS2_zero hs₂, polarityS1_zero]
  · have hφ_neg : transformT1Coord (densityS1 α κ) z < 0 := by
      simpa [transformT1Coord_zero] using hanti hz
    rw [polarityS2_of_lt hφ_neg, polarityS1_of_nonneg hz.le,
      transformT1Coord_densityS1_of_nonneg hz.le]
    congr 2; congr 1
    rw [show speedS1 α κ = -speedS2 α κ by rw [speedS2_eq_neg_speedS1, neg_neg]]
    have : -speedS2 α κ - 1 ≠ 0 := by linarith
    have : speedS2 α κ - 1 ≠ 0 := by linarith
    field_simp; ring

private theorem polarityS2_eq_polarityS1_comp_invFun (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    polarityS2 α κ = fun w ↦
      polarityS1 α κ (Function.invFun (transformT1Coord (densityS1 α κ)) w) := by
  ext w
  obtain ⟨z, -, rfl⟩ := (bijOn_transformT1Coord_densityS1 hα₀ hα₁ hκ hs₂).surjOn (Set.mem_univ w)
  have hanti := strictAnti_transformT1Coord (continuous_densityS1 hα₀ hα₁ hκ)
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂)
  rw [Function.leftInverse_invFun hanti.injective z,
    polarityS2_transformT1Coord_S1 hα₀ hα₁ hκ hs₂ z]

private theorem hasDerivAt_invFun_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (w : ℝ) :
    HasDerivAt (Function.invFun (transformT1Coord (densityS1 α κ)))
      (1 / (1 - 2 * densityS1 α κ (Function.invFun (transformT1Coord (densityS1 α κ)) w))) w := by
  obtain ⟨z, -, rfl⟩ := (bijOn_transformT1Coord_densityS1 hα₀ hα₁ hκ hs₂).surjOn (Set.mem_univ w)
  have hanti := strictAnti_transformT1Coord (continuous_densityS1 hα₀ hα₁ hκ)
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂)
  rw [Function.leftInverse_invFun hanti.injective z]
  exact (hasDerivAt_invFun_transformT1Coord (continuous_densityS1 hα₀ hα₁ hκ)
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂) z).2

/-- When $\alpha \in (0, 1)$, $\kappa > 0$, and $s_2 > 1$, $A_2$ is globally $C^1$ on
$\mathbb{R}$. -/
theorem contDiff_one_polarityS2 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    ContDiff ℝ 1 (polarityS2 α κ) := by
  rw [polarityS2_eq_polarityS1_comp_invFun hα₀ hα₁ hκ hs₂]
  refine (contDiff_one_polarityS1 hα₀ hα₁ hκ).comp ?_
  rw [contDiff_one_iff_deriv]
  set ψ := Function.invFun (transformT1Coord (densityS1 α κ))
  have hψ' := hasDerivAt_invFun_S1 hα₀ hα₁ hκ hs₂
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun w ↦ (hψ' w).continuousAt
  refine ⟨fun w ↦ (hψ' w).differentiableAt, ?_⟩
  rw [show deriv ψ = fun w ↦ 1 / (1 - 2 * densityS1 α κ (ψ w)) from funext fun w ↦ (hψ' w).deriv]
  refine continuous_const.div
    (continuous_const.sub (continuous_const.mul
      ((continuous_densityS1 hα₀ hα₁ hκ).comp hψ_cont))) fun w ↦ ?_
  linarith [half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ (ψ w)]

/-- At $z = 0$, $A_2'(0) = (\alpha - 1) / (s_2 - 1)$. -/
theorem deriv_polarityS2_zero (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    deriv (polarityS2 α κ) 0 = (α - 1) / (speedS2 α κ - 1) := by
  set ψ := Function.invFun (transformT1Coord (densityS1 α κ))
  have hanti := strictAnti_transformT1Coord (continuous_densityS1 hα₀ hα₁ hκ)
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂)
  have hψ0 : ψ 0 = 0 := by
    simpa [transformT1Coord_zero] using Function.leftInverse_invFun hanti.injective 0
  have hA1' := ((contDiff_one_polarityS1 hα₀ hα₁ hκ).differentiable one_ne_zero (ψ 0)).hasDerivAt
  have hcomp : HasDerivAt (polarityS2 α κ)
      (deriv (polarityS1 α κ) (ψ 0) * (1 / (1 - 2 * densityS1 α κ (ψ 0)))) 0 := by
    rw [polarityS2_eq_polarityS1_comp_invFun hα₀ hα₁ hκ hs₂]
    exact hA1'.comp 0 (hasDerivAt_invFun_S1 hα₀ hα₁ hκ hs₂ 0)
  rw [hcomp.deriv, hψ0, deriv_polarityS1_zero hα₀ hα₁ hκ, densityS1_zero,
    show speedS1 α κ = -speedS2 α κ by rw [speedS2_eq_neg_speedS1, neg_neg]]
  have : -speedS2 α κ - 1 ≠ 0 := by linarith
  have : speedS2 α κ - 1 ≠ 0 := by linarith
  have hden : 1 - 2 * (-speedS2 α κ / (-speedS2 α κ - 1)) =
      (speedS2 α κ - 1) / (-speedS2 α κ - 1) := by field_simp; ring
  rw [hden]; field_simp

/-- When $\alpha \in (0, 1)$, $\kappa > 0$, and $s_2 > 1$, $A_2'(z) < 0$ for every $z \in
\mathbb{R}$. -/
theorem deriv_polarityS2_neg (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (z : ℝ) :
    deriv (polarityS2 α κ) z < 0 := by
  set ψ := Function.invFun (transformT1Coord (densityS1 α κ))
  have hA1' := ((contDiff_one_polarityS1 hα₀ hα₁ hκ).differentiable one_ne_zero (ψ z)).hasDerivAt
  have hcomp : HasDerivAt (polarityS2 α κ)
      (deriv (polarityS1 α κ) (ψ z) * (1 / (1 - 2 * densityS1 α κ (ψ z)))) z := by
    rw [polarityS2_eq_polarityS1_comp_invFun hα₀ hα₁ hκ hs₂]
    exact hA1'.comp z (hasDerivAt_invFun_S1 hα₀ hα₁ hκ hs₂ z)
  rw [hcomp.deriv]
  have hneg : 1 - 2 * densityS1 α κ (ψ z) < 0 := by
    linarith [half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ (ψ z)]
  exact mul_neg_of_pos_of_neg (deriv_polarityS1_pos hα₀ hα₁ hκ (ψ z))
    (div_neg_of_pos_of_neg one_pos hneg)

/-- When $\alpha \in (0, 1)$, $\kappa > 0$, and $s_2 > 1$, $A_2$ is strictly decreasing. -/
theorem strictAnti_polarityS2 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    StrictAnti (polarityS2 α κ) := strictAnti_of_deriv_neg (deriv_polarityS2_neg hα₀ hα₁ hκ hs₂)

/-- Threshold crossing characterization for S2: $A_2(z) \le \alpha \iff 0 \le z$. -/
theorem polarityS2_le_alpha_iff (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) {z : ℝ} :
    polarityS2 α κ z ≤ α ↔ 0 ≤ z := by
  nth_rw 2 [← polarityS2_zero hs₂]
  exact (strictAnti_polarityS2 hα₀ hα₁ hκ hs₂).le_iff_ge

/-- Upstream migrating-density limit of S2: $R_2(z) \to s_2 / (s_2 - 1)$ as $z \to -\infty$. -/
theorem tendsto_densityS2_atBot :
    Tendsto (densityS2 α κ) atBot (𝓝 (speedS2 α κ / (speedS2 α κ - 1))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz; exact (densityS2_of_lt hz).symm

/-- Upstream migrating-polarity limit of S2: $A_2(z) \to 1$ as $z \to -\infty$ when $s_2 > 1$. -/
theorem tendsto_polarityS2_atBot (hs₂ : 1 < speedS2 α κ) :
    Tendsto (polarityS2 α κ) atBot (𝓝 1) := by
  have hlin : Tendsto (fun z ↦ z * (1 / (speedS2 α κ - 1))) atBot atBot :=
    tendsto_id.atBot_mul_const (one_div_pos.mpr (by linarith))
  have hexp : Tendsto (fun z ↦ 1 + (α - 1) * Real.exp (z / (speedS2 α κ - 1))) atBot (𝓝 1) := by
    have h0 : Tendsto (fun z ↦ (α - 1) * Real.exp (z / (speedS2 α κ - 1))) atBot (𝓝 0) := by
      simpa [div_eq_mul_inv] using (Real.tendsto_exp_atBot.comp hlin).const_mul (α - 1)
    simpa using h0.const_add 1
  refine hexp.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz; exact (polarityS2_of_lt hz).symm

/-- Downstream rest-density limit of S2: $R_2(z) \to 1$ as $z \to +\infty$. -/
theorem tendsto_densityS2_atTop (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    Tendsto (densityS2 α κ) atTop (𝓝 1) := by
  have harg : Tendsto (fun z ↦ collidingConstS2 α κ - z * speedS2 α κ / κ) atTop atBot := by
    have h1 : Tendsto (fun z ↦ z * (speedS2 α κ / κ)) atTop atTop :=
      tendsto_id.atTop_mul_const (div_pos (by linarith) hκ)
    refine (tendsto_atBot_add_const_left atTop (collidingConstS2 α κ)
      (tendsto_neg_atTop_atBot.comp h1)).congr fun z ↦ by simp only [Function.comp_apply]; ring
  refine (tendsto_collidingAuxInv_atBot.comp harg).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz; exact (densityS2_of_nonneg hz).symm

/-- Downstream rest-polarity limit of S2: $A_2(z) \to 0$ as $z \to +\infty$. -/
theorem tendsto_polarityS2_atTop (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    Tendsto (polarityS2 α κ) atTop (𝓝 0) := by
  have hR := tendsto_densityS2_atTop (α := α) hκ hs₂
  have hinv : Tendsto (fun z ↦ 1 / densityS2 α κ z) atTop (𝓝 1) := by
    simpa [one_div] using hR.inv₀ one_ne_zero
  have hsub : Tendsto (fun z ↦ 1 - 1 / densityS2 α κ z) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlim : Tendsto (fun z ↦ speedS2 α κ * α * (1 - 1 / densityS2 α κ z)) atTop (𝓝 0) := by
    simpa using hsub.const_mul (speedS2 α κ * α)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  rw [polarityS2_of_nonneg hz, densityS2_of_nonneg hz]

/-- Away from $z = 0$, $(R_2, A_2)$ solves the travelling wave ODE system at speed $s_2$, deduced
directly from S1 via $T_1$ invariance. -/
theorem isTravellingWaveODESolutionOn_ne_zero_S2 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    IsTravellingWaveODESolutionOn α κ (speedS2 α κ) {z : ℝ | z ≠ 0} (densityS2 α κ)
      (polarityS2 α κ) := by
  have hT1 := isTravellingWaveODESolutionOn_transformT1 (continuous_densityS1 hα₀ hα₁ hκ)
    (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂)
    (densityS2_transformT1Coord_S1 hα₀ hα₁ hκ hs₂)
    (polarityS2_transformT1Coord_S1 hα₀ hα₁ hκ hs₂)
    hκ.ne' (speedS1_neg hα₀ hα₁ hκ).ne (isTravellingWaveODESolutionOn_ne_zero_S1 hα₀ hα₁ hκ)
  rw [← speedS2_eq_neg_speedS1] at hT1
  refine isTravellingWaveODESolutionOn_mono (fun w (hw : w ≠ 0) ↦ ?_) hT1
  obtain ⟨z, -, rfl⟩ := (bijOn_transformT1Coord_densityS1 hα₀ hα₁ hκ hs₂).surjOn (Set.mem_univ w)
  exact ⟨z, fun hz0 ↦ hw (by rw [hz0, transformT1Coord_zero]), rfl⟩

/-- On $(0, \infty)$, $(R_2, A_2)$ solves the travelling wave ODE system at speed $s_2$. -/
theorem isTravellingWaveODESolutionOn_Ioi_S2 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    IsTravellingWaveODESolutionOn α κ (speedS2 α κ) (Set.Ioi 0) (densityS2 α κ)
      (polarityS2 α κ) :=
  isTravellingWaveODESolutionOn_mono (fun _ hw ↦ hw.ne')
    (isTravellingWaveODESolutionOn_ne_zero_S2 hα₀ hα₁ hκ hs₂)

/-- On $(-\infty, 0)$, $(R_2, A_2)$ solves the travelling wave ODE system at speed $s_2$. -/
theorem isTravellingWaveODESolutionOn_Iio_S2 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    IsTravellingWaveODESolutionOn α κ (speedS2 α κ) (Set.Iio 0) (densityS2 α κ)
      (polarityS2 α κ) :=
  isTravellingWaveODESolutionOn_mono (fun _ hw ↦ hw.ne)
    (isTravellingWaveODESolutionOn_ne_zero_S2 hα₀ hα₁ hκ hs₂)

/-- Away from $x - s_2 t = 0$, the S2 travelling wave solves the 1D continuum PDE system when
$s_2 > 1$. -/
theorem isContinuumPDESolutionOn_S2 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    IsContinuumPDESolutionOn α κ {p : ℝ × ℝ | p.1 - speedS2 α κ * p.2 ≠ 0}
      (fun x t ↦ densityS2 α κ (x - speedS2 α κ * t))
      (fun x t ↦ polarityS2 α κ (x - speedS2 α κ * t)) :=
  isContinuumPDESolutionOn_of_travellingWave isOpen_ne hκ.ne' (by linarith)
    (isTravellingWaveODESolutionOn_ne_zero_S2 hα₀ hα₁ hκ hs₂)

end WaveS2Properties

/-! ### 4. Travelling Wave S3 (Depolarisation Wave Due to Departing Cell Sheet) -/

/-- Wave speed $s_3 = 1 + \sqrt{\kappa (1 / (1 - \alpha) - 1)}$ of the departing-sheet
depolarisation wave S3. -/
noncomputable def speedS3 (α κ : ℝ) : ℝ := 1 + Real.sqrt (κ * (1 / (1 - α) - 1))

/-- Definitional unfolding of `speedS3`. -/
theorem speedS3_def (α κ : ℝ) : speedS3 α κ = 1 + Real.sqrt (κ * (1 / (1 - α) - 1)) := by rfl

/-- Integration constant $M = g((s_3 - 1) / s_3)$ of the S3 density profile. -/
noncomputable def departingConstS3 (α κ : ℝ) : ℝ :=
  departingAux ((speedS3 α κ - 1) / speedS3 α κ)

/-- Definitional unfolding of `departingConstS3`. -/
theorem departingConstS3_def (α κ : ℝ) :
    departingConstS3 α κ = departingAux ((speedS3 α κ - 1) / speedS3 α κ) := by rfl

/-- Density profile $R_3(z)$ of the depolarisation wave S3 due to a departing cell sheet. -/
noncomputable def densityS3 (α κ z : ℝ) : ℝ :=
  if 0 ≤ z then departingAuxInv (departingConstS3 α κ + (1 - speedS3 α κ) * z / κ)
  else (speedS3 α κ - 1) / speedS3 α κ

/-- Definitional unfolding of `densityS3`. -/
theorem densityS3_def (α κ z : ℝ) :
    densityS3 α κ z = if 0 ≤ z then
        departingAuxInv (departingConstS3 α κ + (1 - speedS3 α κ) * z / κ)
      else (speedS3 α κ - 1) / speedS3 α κ := by rfl

/-- Polarity profile $A_3(z)$ of the depolarisation wave S3 due to a departing cell sheet. -/
noncomputable def polarityS3 (α κ z : ℝ) : ℝ :=
  if 0 ≤ z then
    1 + (1 - speedS3 α κ) * (1 - α) *
      (1 / departingAuxInv (departingConstS3 α κ + (1 - speedS3 α κ) * z / κ) - 1)
  else α * Real.exp (z / speedS3 α κ)

/-- Definitional unfolding of `polarityS3`. -/
theorem polarityS3_def (α κ z : ℝ) :
    polarityS3 α κ z = if 0 ≤ z then
        1 + (1 - speedS3 α κ) * (1 - α) *
          (1 / departingAuxInv (departingConstS3 α κ + (1 - speedS3 α κ) * z / κ) - 1)
      else α * Real.exp (z / speedS3 α κ) := by rfl

@[simp, grind =] theorem densityS3_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    densityS3 α κ z = departingAuxInv (departingConstS3 α κ + (1 - speedS3 α κ) * z / κ) := by
  rw [densityS3_def]; split_ifs; rfl

@[simp, grind =] theorem densityS3_of_lt {α κ z : ℝ} (hz : z < 0) :
    densityS3 α κ z = (speedS3 α κ - 1) / speedS3 α κ := by
  rw [densityS3_def]; split_ifs with hge; · linarith
  · rfl

@[simp, grind =] theorem polarityS3_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    polarityS3 α κ z = 1 + (1 - speedS3 α κ) * (1 - α) *
      (1 / departingAuxInv (departingConstS3 α κ + (1 - speedS3 α κ) * z / κ) - 1) := by
  rw [polarityS3_def]; split_ifs; rfl

@[simp, grind =] theorem polarityS3_of_lt {α κ z : ℝ} (hz : z < 0) :
    polarityS3 α κ z = α * Real.exp (z / speedS3 α κ) := by
  rw [polarityS3_def]; split_ifs with hge; · linarith
  · rfl

section WaveS3Properties

variable {α κ : ℝ}

/-- Exact $\tilde{T}_2$ speed identity $s_3(\alpha, \kappa) = 1 - s_1(1 - \alpha, \kappa)$. -/
theorem speedS3_eq_transformT2WaveSpeed_S1 (α κ : ℝ) :
    speedS3 α κ = transformT2WaveSpeed (speedS1 (1 - α) κ) := by
  rw [speedS3_def, transformT2WaveSpeed_def, speedS1_def]; ring

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $s_3 > 1$. -/
theorem one_lt_speedS3 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) : 1 < speedS3 α κ := by
  rw [speedS3_eq_transformT2WaveSpeed_S1, transformT2WaveSpeed_def]
  linarith [speedS1_neg (sub_pos.mpr hα₁) (by linarith) hκ]

private theorem speedS3_ratio_and_const (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    speedS1 (1 - α) κ = 1 - speedS3 α κ ∧
    (speedS3 α κ - 1) / speedS3 α κ = speedS1 (1 - α) κ / (speedS1 (1 - α) κ - 1) ∧
    departingConstS3 α κ = departingConstS1 (1 - α) κ := by
  have hs₃ : 1 < speedS3 α κ := one_lt_speedS3 hα₀ hα₁ hκ
  have hs₃_ne : speedS3 α κ ≠ 0 := by linarith
  have hs1' : speedS1 (1 - α) κ = 1 - speedS3 α κ := by
    rw [speedS3_eq_transformT2WaveSpeed_S1, transformT2WaveSpeed_def]; ring
  have hratio : (speedS3 α κ - 1) / speedS3 α κ =
      speedS1 (1 - α) κ / (speedS1 (1 - α) κ - 1) := by
    rw [hs1']; have : 1 - speedS3 α κ - 1 ≠ 0 := by linarith
    field_simp; ring
  exact ⟨hs1', hratio, by rw [departingConstS3_def, departingConstS1_def, hratio]⟩

/-- Exact $\tilde{T}_2$ density identity $R_3(\alpha, \kappa) = \tilde{T}_2(R_1(1 - \alpha,
\kappa))$. -/
theorem densityS3_eq_transformT2WaveDensity_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    densityS3 α κ = transformT2WaveDensity (densityS1 (1 - α) κ) := by
  obtain ⟨hs1', hratio, hM⟩ := speedS3_ratio_and_const hα₀ hα₁ hκ
  ext z; rw [transformT2WaveDensity_def]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [densityS3_of_lt hz, densityS1_of_nonneg (by linarith), hratio]
  · have hmem := speedS1_div_sub_one_mem_Ioo (sub_pos.mpr hα₁) (by linarith) hκ
    simp [hM, departingConstS1_def, departingAuxInv_departingAux hmem.1 hmem.2]
  · rw [densityS3_of_nonneg hz.le, densityS1_of_lt (by linarith), hM, hs1']
    exact congrArg departingAuxInv (by ring)

/-- Exact $\tilde{T}_2$ polarity identity $A_3(\alpha, \kappa) = \tilde{T}_2(A_1(1 - \alpha,
\kappa))$. -/
theorem polarityS3_eq_transformT2WavePolarity_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    polarityS3 α κ = transformT2WavePolarity (polarityS1 (1 - α) κ) := by
  have hs₃ : 1 < speedS3 α κ := one_lt_speedS3 hα₀ hα₁ hκ
  have hs₃_ne : speedS3 α κ ≠ 0 := by linarith
  obtain ⟨hs1', hratio, hM⟩ := speedS3_ratio_and_const hα₀ hα₁ hκ
  ext z; rw [transformT2WavePolarity_def]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [polarityS3_of_lt hz, polarityS1_of_nonneg (by linarith), hs1']
    have hdiv : -z / (1 - speedS3 α κ - 1) = z / speedS3 α κ := by
      have : 1 - speedS3 α κ - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hdiv]; ring
  · have hmem := speedS1_div_sub_one_mem_Ioo (sub_pos.mpr hα₁) (by linarith) hκ
    rw [polarityS3_of_nonneg le_rfl, neg_zero, polarityS1_zero, mul_zero, zero_div, add_zero, hM,
      departingConstS1_def, departingAuxInv_departingAux hmem.1 hmem.2, ← hratio]
    have : speedS3 α κ - 1 ≠ 0 := by linarith
    field_simp; ring
  · rw [polarityS3_of_nonneg hz.le, polarityS1_of_lt (by linarith), hM, hs1']
    rw [show departingConstS1 (1 - α) κ + (1 - speedS3 α κ) * z / κ =
      departingConstS1 (1 - α) κ - -z * (1 - speedS3 α κ) / κ by ring]; ring

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $R_3(z) > 0$ for all $z \in \mathbb{R}$. -/
theorem densityS3_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (z : ℝ) :
    0 < densityS3 α κ z := by
  rw [densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ, transformT2WaveDensity_def]
  exact densityS1_pos (sub_pos.mpr hα₁) (by linarith) hκ (-z)

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $R_3$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_densityS3 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Continuous (densityS3 α κ) := by
  rw [densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ]
  exact (continuous_densityS1 (sub_pos.mpr hα₁) (by linarith) hκ).comp continuous_neg

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $A_3$ is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_polarityS3 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    ContDiff ℝ 1 (polarityS3 α κ) := by
  rw [polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ]
  exact contDiff_const.sub
    ((contDiff_one_polarityS1 (sub_pos.mpr hα₁) (by linarith) hκ).comp contDiff_neg)

/-- At $z = 0$, $A_3(0) = \alpha$. -/
theorem polarityS3_zero (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    polarityS3 α κ 0 = α := by
  rw [polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ, transformT2WavePolarity_def, neg_zero,
    polarityS1_zero]; ring

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $A_3$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_polarityS3 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    StrictMono (polarityS3 α κ) := by
  rw [polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ]
  intro z₁ z₂ hz
  rw [transformT2WavePolarity_def, transformT2WavePolarity_def]
  linarith [strictMono_polarityS1 (sub_pos.mpr hα₁) (by linarith) hκ (neg_lt_neg hz)]

/-- Upstream depolarised-density limit of S3: $R_3(z) \to (s_3 - 1) / s_3$ as $z \to -\infty$. -/
theorem tendsto_densityS3_atBot :
    Tendsto (densityS3 α κ) atBot (𝓝 ((speedS3 α κ - 1) / speedS3 α κ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz; exact (densityS3_of_lt hz).symm

/-- Upstream depolarised-polarity limit of S3: $A_3(z) \to 0$ as $z \to -\infty$. -/
theorem tendsto_polarityS3_atBot (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (polarityS3 α κ) atBot (𝓝 0) := by
  rw [polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ]
  have h1 := (tendsto_polarityS1_atTop (sub_pos.mpr hα₁) (by linarith) hκ).comp
    tendsto_neg_atBot_atTop
  have hsub : Tendsto (fun z ↦ 1 - polarityS1 (1 - α) κ (-z)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  exact hsub.congr fun z ↦ (transformT2WavePolarity_def _ z).symm

/-- Downstream polarised-density limit of S3: $R_3(z) \to 1$ as $z \to +\infty$. -/
theorem tendsto_densityS3_atTop (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (densityS3 α κ) atTop (𝓝 1) := by
  rw [densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ]
  exact (tendsto_densityS1_atBot (sub_pos.mpr hα₁) (by linarith) hκ).comp tendsto_neg_atTop_atBot

/-- Downstream polarised-polarity limit of S3: $A_3(z) \to 1$ as $z \to +\infty$. -/
theorem tendsto_polarityS3_atTop (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (polarityS3 α κ) atTop (𝓝 1) := by
  rw [polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ]
  have h0 := (tendsto_polarityS1_atBot (sub_pos.mpr hα₁) (by linarith) hκ).comp
    tendsto_neg_atTop_atBot
  have hsub : Tendsto (fun z ↦ 1 - polarityS1 (1 - α) κ (-z)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact hsub.congr fun z ↦ (transformT2WavePolarity_def _ z).symm

/-- Away from $x - s_3 t = 0$, the S3 travelling wave solves the 1D continuum PDE system. -/
theorem isContinuumPDESolutionOn_S3 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    IsContinuumPDESolutionOn α κ {p : ℝ × ℝ | p.1 - speedS3 α κ * p.2 ≠ 0}
      (fun x t ↦ densityS3 α κ (x - speedS3 α κ * t))
      (fun x t ↦ polarityS3 α κ (x - speedS3 α κ * t)) := by
  have hα'₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hα'₁ : 1 - α < 1 := by linarith
  have hne : ∀ z ∈ ({u : ℝ | u ≠ 0} : Set ℝ), polarityS1 (1 - α) κ z ≠ 1 - α := by
    intro z hz heq
    have h0 : polarityS1 (1 - α) κ z = polarityS1 (1 - α) κ 0 := by rwa [polarityS1_zero]
    exact hz ((strictMono_polarityS1 hα'₀ hα'₁ hκ).injective h0)
  have hT2 := isContinuumPDESolutionOn_transformT2Wave isOpen_ne hκ.ne'
    (speedS1_neg hα'₀ hα'₁ hκ).ne hne (isTravellingWaveODESolutionOn_ne_zero_S1 hα'₀ hα'₁ hκ)
  rw [sub_sub_cancel, ← speedS3_eq_transformT2WaveSpeed_S1,
    ← densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ,
    ← polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ] at hT2
  exact isContinuumPDESolutionOn_mono (fun p hp ↦ neg_ne_zero.mpr hp) hT2

end WaveS3Properties

/-! ### 5. Travelling Wave S4 (Depolarisation Wave Caused by Colliding Cell Sheet) -/

/-- Wave speed $s_4 = 1 - \sqrt{\kappa (1 / (1 - \alpha) - 1)}$ of the colliding-sheet
depolarisation wave S4. -/
noncomputable def speedS4 (α κ : ℝ) : ℝ := 1 - Real.sqrt (κ * (1 / (1 - α) - 1))

/-- Definitional unfolding of `speedS4`. -/
theorem speedS4_def (α κ : ℝ) : speedS4 α κ = 1 - Real.sqrt (κ * (1 / (1 - α) - 1)) := by rfl

/-- Integration constant $N = h((s_4 - 1) / s_4)$ of the S4 density profile. -/
noncomputable def collidingConstS4 (α κ : ℝ) : ℝ :=
  collidingAux ((speedS4 α κ - 1) / speedS4 α κ)

/-- Definitional unfolding of `collidingConstS4`. -/
theorem collidingConstS4_def (α κ : ℝ) :
    collidingConstS4 α κ = collidingAux ((speedS4 α κ - 1) / speedS4 α κ) := by rfl

/-- Density profile $R_4(z)$ of the depolarisation wave S4 caused by a colliding cell sheet. -/
noncomputable def densityS4 (α κ z : ℝ) : ℝ :=
  if z < 0 then collidingAuxInv (collidingConstS4 α κ + (1 - speedS4 α κ) * z / κ)
  else (speedS4 α κ - 1) / speedS4 α κ

/-- Definitional unfolding of `densityS4`. -/
theorem densityS4_def (α κ z : ℝ) :
    densityS4 α κ z = if z < 0 then
        collidingAuxInv (collidingConstS4 α κ + (1 - speedS4 α κ) * z / κ)
      else (speedS4 α κ - 1) / speedS4 α κ := by rfl

/-- Polarity profile $A_4(z)$ of the depolarisation wave S4 caused by a colliding cell sheet. -/
noncomputable def polarityS4 (α κ z : ℝ) : ℝ :=
  if z < 0 then
    1 + (1 - speedS4 α κ) * (1 - α) *
      (1 / collidingAuxInv (collidingConstS4 α κ + (1 - speedS4 α κ) * z / κ) - 1)
  else α * Real.exp (z / speedS4 α κ)

/-- Definitional unfolding of `polarityS4`. -/
theorem polarityS4_def (α κ z : ℝ) :
    polarityS4 α κ z = if z < 0 then
        1 + (1 - speedS4 α κ) * (1 - α) *
          (1 / collidingAuxInv (collidingConstS4 α κ + (1 - speedS4 α κ) * z / κ) - 1)
      else α * Real.exp (z / speedS4 α κ) := by rfl

@[simp, grind =] theorem densityS4_of_lt {α κ z : ℝ} (hz : z < 0) :
    densityS4 α κ z = collidingAuxInv (collidingConstS4 α κ + (1 - speedS4 α κ) * z / κ) := by
  rw [densityS4_def]; split_ifs; rfl

@[simp, grind =] theorem densityS4_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    densityS4 α κ z = (speedS4 α κ - 1) / speedS4 α κ := by
  rw [densityS4_def]; split_ifs with hlt; · linarith
  · rfl

@[simp, grind =] theorem polarityS4_of_lt {α κ z : ℝ} (hz : z < 0) :
    polarityS4 α κ z = 1 + (1 - speedS4 α κ) * (1 - α) *
      (1 / collidingAuxInv (collidingConstS4 α κ + (1 - speedS4 α κ) * z / κ) - 1) := by
  rw [polarityS4_def]; split_ifs; rfl

@[simp, grind =] theorem polarityS4_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    polarityS4 α κ z = α * Real.exp (z / speedS4 α κ) := by
  rw [polarityS4_def]; split_ifs with hlt; · linarith
  · rfl

section WaveS4Properties

variable {α κ : ℝ}

/-- Exact $\tilde{T}_2$ speed identity $s_4(\alpha, \kappa) = 1 - s_2(1 - \alpha, \kappa)$. -/
theorem speedS4_eq_transformT2WaveSpeed_S2 (α κ : ℝ) :
    speedS4 α κ = transformT2WaveSpeed (speedS2 (1 - α) κ) := by
  rw [speedS4_def, transformT2WaveSpeed_def, speedS2_def]

/-- Equivalence of physical speed conditions: $s_4(\alpha, \kappa) < 0 \iff 1 < s_2(1 - \alpha,
\kappa)$. -/
theorem speedS4_neg_iff : speedS4 α κ < 0 ↔ 1 < speedS2 (1 - α) κ := by
  rw [speedS4_eq_transformT2WaveSpeed_S2, transformT2WaveSpeed_def, sub_neg]

private theorem speedS4_ratio_and_const (hs₄ : speedS4 α κ < 0) :
    1 < speedS2 (1 - α) κ ∧ speedS2 (1 - α) κ = 1 - speedS4 α κ ∧
    (speedS4 α κ - 1) / speedS4 α κ = speedS2 (1 - α) κ / (speedS2 (1 - α) κ - 1) ∧
    collidingConstS4 α κ = collidingConstS2 (1 - α) κ := by
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  have hs₄_ne : speedS4 α κ ≠ 0 := hs₄.ne
  have hs2_eq : speedS2 (1 - α) κ = 1 - speedS4 α κ := by
    rw [speedS4_eq_transformT2WaveSpeed_S2, transformT2WaveSpeed_def]; ring
  have hratio : (speedS4 α κ - 1) / speedS4 α κ =
      speedS2 (1 - α) κ / (speedS2 (1 - α) κ - 1) := by
    rw [hs2_eq]; have : 1 - speedS4 α κ - 1 ≠ 0 := by linarith
    field_simp; ring
  exact ⟨hs₂', hs2_eq, hratio, by rw [collidingConstS4_def, collidingConstS2_def, hratio]⟩

/-- Exact $\tilde{T}_2$ density identity $R_4(\alpha, \kappa) = \tilde{T}_2(R_2(1 - \alpha,
\kappa))$ when $s_4 < 0$. -/
theorem densityS4_eq_transformT2WaveDensity_S2 (hs₄ : speedS4 α κ < 0) :
    densityS4 α κ = transformT2WaveDensity (densityS2 (1 - α) κ) := by
  obtain ⟨hs₂', hs2_eq, hratio, hN⟩ := speedS4_ratio_and_const hs₄
  ext z; rw [transformT2WaveDensity_def]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [densityS4_of_lt hz, densityS2_of_nonneg (by linarith), hN, hs2_eq]
    exact congrArg collidingAuxInv (by ring)
  · rw [densityS4_of_nonneg le_rfl, neg_zero, densityS2_zero hs₂', hratio]
  · rw [densityS4_of_nonneg hz.le, densityS2_of_lt (by linarith), hratio]

/-- Exact $\tilde{T}_2$ polarity identity $A_4(\alpha, \kappa) = \tilde{T}_2(A_2(1 - \alpha,
\kappa))$ when $s_4 < 0$. -/
theorem polarityS4_eq_transformT2WavePolarity_S2 (hs₄ : speedS4 α κ < 0) :
    polarityS4 α κ = transformT2WavePolarity (polarityS2 (1 - α) κ) := by
  have hs₄_ne : speedS4 α κ ≠ 0 := hs₄.ne
  obtain ⟨hs₂', hs2_eq, _, hN⟩ := speedS4_ratio_and_const hs₄
  ext z; rw [transformT2WavePolarity_def]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [polarityS4_of_lt hz, polarityS2_of_nonneg (by linarith), hN, hs2_eq]
    rw [show collidingConstS2 (1 - α) κ + (1 - speedS4 α κ) * z / κ =
      collidingConstS2 (1 - α) κ - -z * (1 - speedS4 α κ) / κ by ring]; ring
  · rw [polarityS4_of_nonneg le_rfl, neg_zero, polarityS2_zero hs₂', zero_div, Real.exp_zero]; ring
  · rw [polarityS4_of_nonneg hz.le, polarityS2_of_lt (by linarith), hs2_eq]
    have hdiv : -z / (1 - speedS4 α κ - 1) = z / speedS4 α κ := by
      have : 1 - speedS4 α κ - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hdiv]; ring

/-- When $0 < \kappa$ and $s_4 < 0$, $1 < R_4(z)$ for all $z \in \mathbb{R}$. -/
theorem one_lt_densityS4 (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0) (z : ℝ) :
    1 < densityS4 α κ z := by
  rw [densityS4_eq_transformT2WaveDensity_S2 hs₄, transformT2WaveDensity_def]
  exact one_lt_densityS2 hκ (speedS4_neg_iff.mp hs₄) (-z)

/-- When $0 < \kappa$ and $s_4 < 0$, $R_4(z) > 0$ for all $z \in \mathbb{R}$. -/
theorem densityS4_pos (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0) (z : ℝ) :
    0 < densityS4 α κ z := zero_lt_one.trans (one_lt_densityS4 hκ hs₄ z)

/-- When $0 < \kappa$ and $s_4 < 0$, $R_4$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_densityS4 (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0) :
    Continuous (densityS4 α κ) := by
  rw [densityS4_eq_transformT2WaveDensity_S2 hs₄]
  exact (continuous_densityS2 hκ (speedS4_neg_iff.mp hs₄)).comp continuous_neg

/-- When $\alpha \in (0, 1)$, $\kappa > 0$, and $s_4 < 0$, $A_4$ is globally $C^1$ on
$\mathbb{R}$. -/
theorem contDiff_one_polarityS4 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) :
    ContDiff ℝ 1 (polarityS4 α κ) := by
  rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄]
  exact contDiff_const.sub ((contDiff_one_polarityS2 (sub_pos.mpr hα₁) (by linarith) hκ
    (speedS4_neg_iff.mp hs₄)).comp contDiff_neg)

/-- At $z = 0$, $A_4(0) = \alpha$ when $s_4 < 0$. -/
theorem polarityS4_zero (hs₄ : speedS4 α κ < 0) : polarityS4 α κ 0 = α := by
  rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄, transformT2WavePolarity_def, neg_zero,
    polarityS2_zero (speedS4_neg_iff.mp hs₄)]; ring

/-- When $\alpha \in (0, 1)$, $\kappa > 0$, and $s_4 < 0$, $A_4$ is strictly decreasing. -/
theorem strictAnti_polarityS4 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) :
    StrictAnti (polarityS4 α κ) := by
  rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄]
  intro z₁ z₂ hz
  rw [transformT2WavePolarity_def, transformT2WavePolarity_def]
  linarith [strictAnti_polarityS2 (sub_pos.mpr hα₁) (by linarith) hκ (speedS4_neg_iff.mp hs₄)
    (neg_lt_neg hz)]

/-- Upstream polarised-density limit of S4: $R_4(z) \to 1$ as $z \to -\infty$ when $s_4 < 0$. -/
theorem tendsto_densityS4_atBot (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0) :
    Tendsto (densityS4 α κ) atBot (𝓝 1) := by
  rw [densityS4_eq_transformT2WaveDensity_S2 hs₄]
  exact (tendsto_densityS2_atTop hκ (speedS4_neg_iff.mp hs₄)).comp tendsto_neg_atBot_atTop

/-- Upstream polarised-polarity limit of S4: $A_4(z) \to 1$ as $z \to -\infty$ when $s_4 < 0$. -/
theorem tendsto_polarityS4_atBot (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0) :
    Tendsto (polarityS4 α κ) atBot (𝓝 1) := by
  rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄]
  have h0 := (tendsto_polarityS2_atTop (α := 1 - α) hκ (speedS4_neg_iff.mp hs₄)).comp
    tendsto_neg_atBot_atTop
  have hsub : Tendsto (fun z ↦ 1 - polarityS2 (1 - α) κ (-z)) atBot (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact hsub.congr fun z ↦ (transformT2WavePolarity_def _ z).symm

/-- Downstream depolarised-density limit of S4: $R_4(z) \to (s_4 - 1) / s_4$ as $z \to +\infty$. -/
theorem tendsto_densityS4_atTop :
    Tendsto (densityS4 α κ) atTop (𝓝 ((speedS4 α κ - 1) / speedS4 α κ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz; exact (densityS4_of_nonneg hz).symm

/-- Downstream depolarised-polarity limit of S4: $A_4(z) \to 0$ as $z \to +\infty$ when $s_4 <
0$. -/
theorem tendsto_polarityS4_atTop (hs₄ : speedS4 α κ < 0) :
    Tendsto (polarityS4 α κ) atTop (𝓝 0) := by
  rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄]
  have h1 := (tendsto_polarityS2_atBot (α := 1 - α) (speedS4_neg_iff.mp hs₄)).comp
    tendsto_neg_atTop_atBot
  have hsub : Tendsto (fun z ↦ 1 - polarityS2 (1 - α) κ (-z)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  exact hsub.congr fun z ↦ (transformT2WavePolarity_def _ z).symm

/-- Away from $x - s_4 t = 0$, the S4 travelling wave solves the 1D continuum PDE system when
$s_4 < 0$. -/
theorem isContinuumPDESolutionOn_S4 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) :
    IsContinuumPDESolutionOn α κ {p : ℝ × ℝ | p.1 - speedS4 α κ * p.2 ≠ 0}
      (fun x t ↦ densityS4 α κ (x - speedS4 α κ * t))
      (fun x t ↦ polarityS4 α κ (x - speedS4 α κ * t)) := by
  have hα'₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hα'₁ : 1 - α < 1 := by linarith
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  have hne : ∀ z ∈ ({u : ℝ | u ≠ 0} : Set ℝ), polarityS2 (1 - α) κ z ≠ 1 - α := by
    intro z hz heq
    have h0 : polarityS2 (1 - α) κ z = polarityS2 (1 - α) κ 0 := by rwa [polarityS2_zero hs₂']
    exact hz ((strictAnti_polarityS2 hα'₀ hα'₁ hκ hs₂').injective h0)
  have hT2 := isContinuumPDESolutionOn_transformT2Wave isOpen_ne hκ.ne' (by linarith) hne
    (isTravellingWaveODESolutionOn_ne_zero_S2 hα'₀ hα'₁ hκ hs₂')
  rw [sub_sub_cancel, ← speedS4_eq_transformT2WaveSpeed_S2,
    ← densityS4_eq_transformT2WaveDensity_S2 hs₄,
    ← polarityS4_eq_transformT2WavePolarity_S2 hs₄] at hT2
  exact isContinuumPDESolutionOn_mono (fun p hp ↦ neg_ne_zero.mpr hp) hT2

end WaveS4Properties

/-! ### 6. Appendix C: Cell Impenetrability Criteria and Four-Wave Inhabitation -/

section Impenetrability

variable {α κ : ℝ}

/-- Unphysicality of S2 for $s_2 \le 1$: on $(-\infty, 0)$, $R_2(z) = s_2 / (s_2 - 1) \le 0$. -/
theorem densityS2_nonpos_of_le_one (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : speedS2 α κ ≤ 1) {z : ℝ} (hz : z < 0) :
    densityS2 α κ z ≤ 0 := by
  rw [densityS2_of_lt hz]
  rcases lt_or_eq_of_le hs₂ with hlt | heq
  · exact (div_neg_of_pos_of_neg (speedS2_pos hα₀ hα₁ hκ) (by linarith)).le
  · rw [heq, sub_self, div_zero]

/-- Strict negativity $R_2(z) < 0$ on $(-\infty, 0)$ when $s_2 < 1$. -/
theorem densityS2_neg_of_lt_one (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : speedS2 α κ < 1) {z : ℝ} (hz : z < 0) :
    densityS2 α κ z < 0 := by
  rw [densityS2_of_lt hz]
  exact div_neg_of_pos_of_neg (speedS2_pos hα₀ hα₁ hκ) (by linarith)

/-- Exact S2 impenetrability criterion: for $\alpha \in (0, 1)$ and $\kappa > 0$, $R_2(z) > 0$
for all $z \in \mathbb{R}$ if and only if $s_2 > 1$. -/
theorem forall_densityS2_pos_iff (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    (∀ z : ℝ, 0 < densityS2 α κ z) ↔ 1 < speedS2 α κ := by
  refine ⟨fun h ↦ ?_, densityS2_pos hκ⟩
  by_contra! hle
  linarith [h (-1), densityS2_nonpos_of_le_one hα₀ hα₁ hκ hle (by norm_num : (-1 : ℝ) < 0)]

/-- Unphysicality of S4 for $s_4 \ge 0$: on $[0, \infty)$, $R_4(z) = (s_4 - 1) / s_4 \le 0$. -/
theorem densityS4_nonpos_of_nonneg (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : 0 ≤ speedS4 α κ) {z : ℝ} (hz : 0 ≤ z) :
    densityS4 α κ z ≤ 0 := by
  rw [densityS4_of_nonneg hz]
  have hs₄_lt : speedS4 α κ < 1 := by
    rw [speedS4_eq_transformT2WaveSpeed_S2, transformT2WaveSpeed_def]
    linarith [speedS2_pos (sub_pos.mpr hα₁) (by linarith) hκ]
  rcases eq_or_lt_of_le hs₄ with heq | hpos
  · rw [← heq, div_zero]
  · exact (div_neg_of_neg_of_pos (by linarith) hpos).le

/-- Strict negativity $R_4(z) < 0$ on $[0, \infty)$ when $s_4 > 0$. -/
theorem densityS4_neg_of_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : 0 < speedS4 α κ) {z : ℝ} (hz : 0 ≤ z) :
    densityS4 α κ z < 0 := by
  rw [densityS4_of_nonneg hz]
  have hs₄_lt : speedS4 α κ < 1 := by
    rw [speedS4_eq_transformT2WaveSpeed_S2, transformT2WaveSpeed_def]
    linarith [speedS2_pos (sub_pos.mpr hα₁) (by linarith) hκ]
  exact div_neg_of_neg_of_pos (by linarith) hs₄

/-- Exact S4 impenetrability criterion: for $\alpha \in (0, 1)$ and $\kappa > 0$, $R_4(z) > 0$
for all $z \in \mathbb{R}$ if and only if $s_4 < 0$. -/
theorem forall_densityS4_pos_iff (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    (∀ z : ℝ, 0 < densityS4 α κ z) ↔ speedS4 α κ < 0 := by
  refine ⟨fun h ↦ ?_, densityS4_pos hκ⟩
  by_contra! hge
  linarith [h 0, densityS4_nonpos_of_nonneg hα₀ hα₁ hκ hge le_rfl]

end Impenetrability

/-- Joint intended-domain inhabitation at $\alpha = 1 / 2 \in (0, 1)$ and $\kappa = 4 > 0$: all
four travelling waves S1, S2, S3, and S4 simultaneously satisfy strict density positivity ($s_1 =
-2 < 0$, $s_2 = 2 > 1$, $s_3 = 3 > 1$, $s_4 = -1 < 0$) and solve the 1D continuum PDE system away
from their moving threshold interfaces. -/
theorem all_four_waves_physical_half_four :
    speedS1 (1 / 2) 4 = -2 ∧ speedS2 (1 / 2) 4 = 2 ∧
    speedS3 (1 / 2) 4 = 3 ∧ speedS4 (1 / 2) 4 = -1 ∧
    (∀ z, 0 < densityS1 (1 / 2) 4 z) ∧ (∀ z, 0 < densityS2 (1 / 2) 4 z) ∧
    (∀ z, 0 < densityS3 (1 / 2) 4 z) ∧ (∀ z, 0 < densityS4 (1 / 2) 4 z) ∧
    IsContinuumPDESolutionOn (1 / 2) 4 {p : ℝ × ℝ | p.1 - speedS1 (1 / 2) 4 * p.2 ≠ 0}
      (fun x t ↦ densityS1 (1 / 2) 4 (x - speedS1 (1 / 2) 4 * t))
      (fun x t ↦ polarityS1 (1 / 2) 4 (x - speedS1 (1 / 2) 4 * t)) ∧
    IsContinuumPDESolutionOn (1 / 2) 4 {p : ℝ × ℝ | p.1 - speedS2 (1 / 2) 4 * p.2 ≠ 0}
      (fun x t ↦ densityS2 (1 / 2) 4 (x - speedS2 (1 / 2) 4 * t))
      (fun x t ↦ polarityS2 (1 / 2) 4 (x - speedS2 (1 / 2) 4 * t)) ∧
    IsContinuumPDESolutionOn (1 / 2) 4 {p : ℝ × ℝ | p.1 - speedS3 (1 / 2) 4 * p.2 ≠ 0}
      (fun x t ↦ densityS3 (1 / 2) 4 (x - speedS3 (1 / 2) 4 * t))
      (fun x t ↦ polarityS3 (1 / 2) 4 (x - speedS3 (1 / 2) 4 * t)) ∧
    IsContinuumPDESolutionOn (1 / 2) 4 {p : ℝ × ℝ | p.1 - speedS4 (1 / 2) 4 * p.2 ≠ 0}
      (fun x t ↦ densityS4 (1 / 2) 4 (x - speedS4 (1 / 2) 4 * t))
      (fun x t ↦ polarityS4 (1 / 2) 4 (x - speedS4 (1 / 2) 4 * t)) := by
  have hsqrt : Real.sqrt (4 * (1 / (1 / 2 : ℝ) - 1)) = 2 := by
    rw [show (4 : ℝ) * (1 / (1 / 2 : ℝ) - 1) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt' : Real.sqrt (4 * (1 / (1 - (1 / 2 : ℝ)) - 1)) = 2 := by
    rw [show (4 : ℝ) * (1 / (1 - (1 / 2 : ℝ)) - 1) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs1 : speedS1 (1 / 2) 4 = -2 := by rw [speedS1_def, hsqrt]
  have hs2 : speedS2 (1 / 2) 4 = 2 := by rw [speedS2_def, hsqrt]
  have hs3 : speedS3 (1 / 2) 4 = 3 := by rw [speedS3_def, hsqrt']; norm_num
  have hs4 : speedS4 (1 / 2) 4 = -1 := by rw [speedS4_def, hsqrt']; norm_num
  have hs2_gt : 1 < speedS2 (1 / 2) 4 := by linarith
  have hs4_lt : speedS4 (1 / 2) 4 < 0 := by linarith
  exact ⟨hs1, hs2, hs3, hs4, densityS1_pos (by norm_num) (by norm_num) (by norm_num),
    densityS2_pos (by norm_num) hs2_gt, densityS3_pos (by norm_num) (by norm_num) (by norm_num),
    densityS4_pos (by norm_num) hs4_lt,
    isContinuumPDESolutionOn_S1 (by norm_num) (by norm_num) (by norm_num),
    isContinuumPDESolutionOn_S2 (by norm_num) (by norm_num) (by norm_num) hs2_gt,
    isContinuumPDESolutionOn_S3 (by norm_num) (by norm_num) (by norm_num),
    isContinuumPDESolutionOn_S4 (by norm_num) (by norm_num) (by norm_num) hs4_lt⟩

end Papers.arxiv_2103_00756

end
