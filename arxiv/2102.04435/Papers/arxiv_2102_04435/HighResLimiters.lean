module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ling Zou, "Understand Slope Limiter - Graphically", arXiv:2102.04435,
https://arxiv.org/abs/2102.04435 (source dated 2021-02-08). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Papers.arxiv_2102_04435.FiniteVolumeREA
public import Papers.arxiv_2102_04435.UniformTVD

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# High-Resolution TVD Region, REA Stability, and Classical Slope Limiters

Lean 4 formalization (with standard axioms) of Harten TVD and discrete maximum principle
stability for the uniform piecewise-linear REA scheme, together with Subsection 3.2 of Ling Zou,
*Understand Slope Limiter - Graphically* (`arXiv:2102.04435`,
`slope-limiter-arxiv.tex`, lines 433--615), directly on canonical
`ℝ` and `ℤ → ℝ` carriers in `Papers.arxiv_2102_04435`:

1. **REA TVD stability, discrete maximum principle, and affine exactness**:
   `hasBoundedDiscreteTV_uniformREAStep_of_isUniformTVD`,
   `discreteTotalVariation_uniformREAStep_le`, `uniformREAStep_mem_Icc_of_isUniformTVD`, and
   `uniformREAStep_limitedSlopeUniform_affine`.
2. **High-resolution TVD region and two-smallest-slopes rule (Subsection 3.2, Eq. (20))**:
   `uniformHighResLower`, `uniformHighResUpper`, piecewise evaluation
   `uniformHighResUpper_eq_piecewise`, ordering `uniformHighResLower_le_upper`, exact
   order-statistic characterization `uniformHighRes_eq_two_smallest`, physical-slope specialization
   `limitedSlopeUniform_mem_two_smallest`, predicate `IsUniformHighResTVD`, TVD inclusion
   `IsUniformHighResTVD.isUniformTVD`, boundary and linearity exactness (`apply_zero`, `apply_one`,
   `apply_half`), REA stability/affine corollaries (`rea_tvd`, `rea_mem_Icc`, `rea_affine`), and
   Sweby second-order TVD equivalence `swebyHighRes_iff_uniformHighRes`.
3. **Symmetry and classical high-resolution TVD limiters (Eqs. (21)--(27), lines 529--603)**:
   `IsSymmetricLimiter`, symmetry helper `isUniformHighResTVD_of_symmetric_Icc_half`, all six
   named limiters (`superbeeLimiter`, `minmodLimiter`, `mcLimiter`, `vanLeerLimiter`,
   `vanAlbadaLimiter`, `sinLimiter`), MUSCL/minmod bridge (`limitedSlopeUniform_minmodLimiter_eq`,
   `musclLeftPlus_eq_limitedSlopeUniform_minmod`, `musclRightMinus_eq_limitedSlopeUniform_minmod`),
   and strict-inclusion/asymmetry separation witnesses (`asymHighResLimiter`,
   `not_isSymmetricLimiter_asymHighResLimiter`, `not_isUniformHighResTVD_zero`).

## Main declarations

- `Papers.arxiv_2102_04435`: `hasBoundedDiscreteTV_uniformREAStep_of_isUniformTVD`,
  `discreteTotalVariation_uniformREAStep_le`, `uniformREAStep_mem_Icc_of_isUniformTVD`,
  `uniformREAStep_limitedSlopeUniform_affine`, `uniformHighResLower`, `uniformHighResLower_def`,
  `uniformHighResUpper`, `uniformHighResUpper_def`, `uniformHighResLower_eq_piecewise`,
  `uniformHighResUpper_eq_piecewise`, `uniformHighResLower_le_upper`,
  `uniformHighRes_eq_two_smallest`, `limitedSlopeUniform_mem_two_smallest`,
  `IsUniformHighResTVD`, `isUniformHighResTVD_def`, `isUniformHighResTVD_iff`,
  `IsUniformHighResTVD.isUniformTVD`, `IsUniformHighResTVD.apply_half`,
  `IsUniformHighResTVD.apply_zero`, `IsUniformHighResTVD.apply_one`,
  `IsUniformHighResTVD.apply_nonneg`, `IsUniformHighResTVD.rea_tvd`,
  `IsUniformHighResTVD.rea_mem_Icc`, `IsUniformHighResTVD.rea_affine`,
  `swebyHighRes_iff_uniformHighRes`, `IsSymmetricLimiter`, `isSymmetricLimiter_def`,
  `isSymmetricLimiter_iff`, `isUniformHighResTVD_of_symmetric_Icc_half`, `superbeeLimiter`,
  `superbeeLimiter_def`, `superbeeLimiter_eq_of_mem_Icc`, `superbeeLimiter_eq_zero_of_notMem_Icc`,
  `superbeeLimiter_eq_uniformHighResUpper`, `isSymmetricLimiter_superbeeLimiter`,
  `isUniformHighResTVD_superbeeLimiter`, `minmodLimiter`, `minmodLimiter_def`,
  `minmodLimiter_eq_of_mem_Icc`, `minmodLimiter_eq_zero_of_notMem_Icc`,
  `minmodLimiter_eq_uniformHighResLower`, `isSymmetricLimiter_minmodLimiter`,
  `isUniformHighResTVD_minmodLimiter`, `limitedSlopeUniform_minmodLimiter_eq`,
  `musclLeftPlus_eq_limitedSlopeUniform_minmod`, `musclRightMinus_eq_limitedSlopeUniform_minmod`,
  `mcLimiter`, `mcLimiter_def`, `mcLimiter_eq_of_mem_Icc`, `mcLimiter_eq_zero_of_notMem_Icc`,
  `isSymmetricLimiter_mcLimiter`, `isUniformHighResTVD_mcLimiter`, `vanLeerLimiter`,
  `vanLeerLimiter_def`, `vanLeerLimiter_eq_of_mem_Icc`, `vanLeerLimiter_eq_zero_of_notMem_Icc`,
  `isSymmetricLimiter_vanLeerLimiter`, `isUniformHighResTVD_vanLeerLimiter`, `vanAlbadaLimiter`,
  `vanAlbadaLimiter_def`, `vanAlbadaLimiter_eq_of_mem_Icc`,
  `vanAlbadaLimiter_eq_zero_of_notMem_Icc`, `isSymmetricLimiter_vanAlbadaLimiter`,
  `isUniformHighResTVD_vanAlbadaLimiter`, `sinLimiter`, `sinLimiter_def`,
  `sinLimiter_eq_of_mem_Icc`, `sinLimiter_eq_zero_of_notMem_Icc`, `isSymmetricLimiter_sinLimiter`,
  `isUniformHighResTVD_sinLimiter`, `asymHighResLimiter`, `asymHighResLimiter_def`,
  `isUniformHighResTVD_asymHighResLimiter`, `not_isSymmetricLimiter_asymHighResLimiter`,
  `not_isUniformHighResTVD_zero`.

## Source correspondence

- `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, Subsection 3.2,
  lines 433--615):
  - Harten TVD and discrete maximum principle for piecewise-linear REA with TVD limiters:
    `hasBoundedDiscreteTV_uniformREAStep_of_isUniformTVD`,
    `discreteTotalVariation_uniformREAStep_le`, `uniformREAStep_mem_Icc_of_isUniformTVD`.
  - Boxed two-smallest-slopes rule & Figs. 7--8 (lines 441--526): `uniformHighResLower`,
    `uniformHighResUpper`, `uniformHighResUpper_eq_piecewise`, `uniformHighRes_eq_two_smallest`,
    `limitedSlopeUniform_mem_two_smallest`, `IsUniformHighResTVD`,
    `IsUniformHighResTVD.isUniformTVD`, `swebyHighRes_iff_uniformHighRes`.
  - Eq. (20) (lines 495--500): `IsUniformHighResTVD.apply_half`,
    `uniformREAStep_limitedSlopeUniform_affine`, `IsUniformHighResTVD.rea_affine`.
  - Symmetry, Eq. (21), & Fig. 9 (lines 529--561): `IsSymmetricLimiter`,
    `isUniformHighResTVD_of_symmetric_Icc_half`, `asymHighResLimiter`,
    `not_isSymmetricLimiter_asymHighResLimiter`.
  - Eqs. (22)--(27) & Fig. 10 (lines 564--613): `superbeeLimiter`, `minmodLimiter`, `mcLimiter`,
    `vanLeerLimiter`, `vanAlbadaLimiter`, `sinLimiter`, and the MUSCL/minmod bridge
    `limitedSlopeUniform_minmodLimiter_eq`, `musclLeftPlus_eq_limitedSlopeUniform_minmod`,
    `musclRightMinus_eq_limitedSlopeUniform_minmod`.

## Formalization Notes

None. For rigorous formalization, the single-cell REA TVD and maximum-principle bounds take the
explicit positive-advection CFL assumptions `0 < dx`, `0 ≤ a * dt`, `a * dt ≤ dx`; the Sweby
equivalence supplies `0 < r` for the ratio coordinate `f = r / (1 + r)`; and all six classical
limiters are explicitly extended by `0` outside `[0, 1]` in accordance with TVD rule 1.
-/

@[expose] public section

namespace Papers.arxiv_2102_04435

open NumericalAnalysis.FiniteVolume

/-! ### TVD Stability, Discrete Maximum Principle, and Affine Exactness of REA -/

section REATVDStability

private lemma uniformREAStep_harten_coeffs {dx dt a : ℝ} (hdx : 0 < dx) (h0 : 0 ≤ a * dt)
    (h1 : a * dt ≤ dx) {φ : ℝ → ℝ} (hφ : IsUniformTVD φ) (U : ℤ → ℝ) :
    ∃ D : ℤ → ℝ,
      (∀ j : ℤ, uniformREAStep dx dt a U (limitedSlopeUniform dx φ U) j =
        U j + (0 : ℝ) * (U (j + 1) - U j) - D (j - 1) * (U j - U (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ D j) ∧ (∀ j : ℤ, D j ≤ 1) := by
  let ν : ℝ := a * dt / dx
  let s : ℤ → ℝ := limitedSlopeUniform dx φ U
  let D : ℤ → ℝ := fun j ↦
    if U (j + 1) = U j then ν
    else ν * (1 + ((1 - ν) / 2) * ((s (j + 1) * dx - s j * dx) / (U (j + 1) - U j)))
  have hν0 : 0 ≤ ν := div_nonneg h0 hdx.le
  have hν1 : ν ≤ 1 := (div_le_one hdx).mpr h1
  have hD_bounds : ∀ k : ℤ, 0 ≤ D k ∧ D k ≤ 1 := by
    intro k
    dsimp only [D]
    split_ifs with heq
    · exact ⟨hν0, hν1⟩
    · have hΔ : U (k + 1) - U k ≠ 0 := sub_ne_zero.mpr heq
      obtain ⟨α, hα, hα_eq⟩ := (limitedSlopeUniform_factor_bounds hdx hφ U (k + 1)).1
      obtain ⟨β, hβ, hβ_eq⟩ := (limitedSlopeUniform_factor_bounds hdx hφ U k).2
      rw [diffMinus_def, add_sub_cancel_right] at hα_eq
      rw [diffPlus_def] at hβ_eq
      have hq : (s (k + 1) * dx - s k * dx) / (U (k + 1) - U k) = α - β := by
        rw [hα_eq, hβ_eq]
        field_simp [hΔ]
      rw [hq]
      rw [Set.mem_Icc] at hα hβ
      have hfac0 : 0 ≤ 1 + ((1 - ν) / 2) * (α - β) := by nlinarith
      have hfac_ub : 1 + ((1 - ν) / 2) * (α - β) ≤ 2 - ν := by nlinarith
      refine ⟨mul_nonneg hν0 hfac0, ?_⟩
      calc ν * (1 + ((1 - ν) / 2) * (α - β))
          ≤ ν * (2 - ν) := mul_le_mul_of_nonneg_left hfac_ub hν0
        _ = 1 - (1 - ν) ^ 2 := by ring
        _ ≤ 1 := by linarith [sq_nonneg (1 - ν)]
  refine ⟨D, ?_, fun k ↦ (hD_bounds k).1, fun k ↦ (hD_bounds k).2⟩
  intro j
  rw [uniformREAStep_eq hdx h0 h1 U s j]
  by_cases h : U j = U (j - 1)
  · have hmul_j : diffMinus U j * diffPlus U j ≤ 0 := by
      rw [diffMinus_def, h, sub_self, zero_mul]
    have hmul_jm1 : diffMinus U (j - 1) * diffPlus U (j - 1) ≤ 0 := by
      rw [diffPlus_def, sub_add_cancel, h, sub_self, mul_zero]
    have hsj : s j = 0 := limitedSlopeUniform_eq_zero_of_mul_nonpos dx φ hmul_j
    have hsjm1 : s (j - 1) = 0 := limitedSlopeUniform_eq_zero_of_mul_nonpos dx φ hmul_jm1
    rw [hsj, hsjm1, h, sub_self]
    ring
  · have hΔ : U j - U (j - 1) ≠ 0 := sub_ne_zero.mpr h
    have hD : D (j - 1) =
        ν * (1 + ((1 - ν) / 2) * ((s j * dx - s (j - 1) * dx) / (U j - U (j - 1)))) := by
      dsimp only [D]
      rw [sub_add_cancel]
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h
    rw [hD]
    dsimp only [ν]
    field_simp [hdx.ne', hΔ]
    ring

/-- Bounded-variation preservation for the uniform piecewise-linear REA scheme with any
uniform-TVD slope limiter in the positive-advection CFL regime $0 \le a\,\Delta t \le \Delta x$.
-/
theorem hasBoundedDiscreteTV_uniformREAStep_of_isUniformTVD {dx dt a : ℝ} (hdx : 0 < dx)
    (h0 : 0 ≤ a * dt) (h1 : a * dt ≤ dx) {φ : ℝ → ℝ} (hφ : IsUniformTVD φ) {U : ℤ → ℝ}
    (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (uniformREAStep dx dt a U (limitedSlopeUniform dx φ U)) := by
  obtain ⟨D, h_inc, hD0, hD1⟩ := uniformREAStep_harten_coeffs hdx h0 h1 hφ U
  exact hasBoundedDiscreteTV_of_hartenIncremental hU h_inc (fun _ ↦ le_rfl) hD0
    (fun j ↦ by simpa only [zero_add] using hD1 j)

/-- Harten TVD theorem for the uniform piecewise-linear REA scheme with any uniform-TVD slope
limiter in the positive-advection CFL regime $\Delta x > 0$, $0 \le a\,\Delta t \le \Delta x$:
$\mathrm{TV}(U^{n+1}) \le \mathrm{TV}(U^n)$. -/
theorem discreteTotalVariation_uniformREAStep_le {dx dt a : ℝ} (hdx : 0 < dx)
    (h0 : 0 ≤ a * dt) (h1 : a * dt ≤ dx) {φ : ℝ → ℝ} (hφ : IsUniformTVD φ) {U : ℤ → ℝ}
    (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation (uniformREAStep dx dt a U (limitedSlopeUniform dx φ U)) ≤
      discreteTotalVariation U := by
  obtain ⟨D, h_inc, hD0, hD1⟩ := uniformREAStep_harten_coeffs hdx h0 h1 hφ U
  exact discreteTotalVariation_le_of_hartenIncremental hU h_inc (fun _ ↦ le_rfl) hD0
    (fun j ↦ by simpa only [zero_add] using hD1 j)

/-- Discrete maximum principle for the uniform piecewise-linear REA scheme with any uniform-TVD
slope limiter: if $m \le U_k \le M$ for all $k \in \mathbb{Z}$, then the updated cell averages
stay within $[m, M]$. -/
theorem uniformREAStep_mem_Icc_of_isUniformTVD {dx dt a m M : ℝ} (hdx : 0 < dx)
    (h0 : 0 ≤ a * dt) (h1 : a * dt ≤ dx) {φ : ℝ → ℝ} (hφ : IsUniformTVD φ) {U : ℤ → ℝ}
    (hU : ∀ k, m ≤ U k ∧ U k ≤ M) (i : ℤ) :
    m ≤ uniformREAStep dx dt a U (limitedSlopeUniform dx φ U) i ∧
      uniformREAStep dx dt a U (limitedSlopeUniform dx φ U) i ≤ M := by
  obtain ⟨D, h_inc, hD0, hD1⟩ := uniformREAStep_harten_coeffs hdx h0 h1 hφ U
  exact mem_Icc_of_hartenIncremental h_inc (fun _ ↦ le_rfl) hD0
    (fun j ↦ by simpa only [zero_add] using hD1 (j - 1)) hU i

/-- Affine exactness of the limited REA scheme: if $\Delta x \neq 0$ and $\phi(1/2) = 1$, then
for any affine cell-average profile $U_j = m x_j + c$, `uniformREAStep` with
`limitedSlopeUniform dx φ U` reproduces the exact advected cell average $m(x_i - a\,\Delta t) + c$.
-/
theorem uniformREAStep_limitedSlopeUniform_affine {dx : ℝ} (hdx : dx ≠ 0) {φ : ℝ → ℝ}
    (hhalf : φ (1 / 2) = 1) (dt a : ℝ) {m c : ℝ} {U : ℤ → ℝ}
    (hU : ∀ j, U j = m * cellCenter dx j + c) (i : ℤ) :
    uniformREAStep dx dt a U (limitedSlopeUniform dx φ U) i =
      m * (cellCenter dx i - a * dt) + c := by
  have hs : ∀ j, limitedSlopeUniform dx φ U j = m := by
    intro j
    have hfun : U = fun k ↦ m * cellCenter dx k + c := funext hU
    rw [hfun]
    exact limitedSlopeUniform_affine_of_apply_half hdx hhalf m c j
  exact uniformREAStep_affine hdx dt a hU hs i

end REATVDStability

/-! ### High-Resolution TVD Region and Two-Smallest-Slopes Characterization -/

section HighResTVDRegion

/-- Lower boundary of the uniform-mesh high-resolution TVD region in the $(\phi, f)$ plane:
$\min(\phi_-(f), \phi_+(f)) = \min(2f, 2(1 - f))$. -/
def uniformHighResLower (f : ℝ) : ℝ :=
  min (phiMinus f) (phiPlus f)

/-- Upper boundary of the uniform-mesh high-resolution TVD region in the $(\phi, f)$ plane:
$\max(\min(\phi_{\mathrm{left}}(f), \phi_+(f)), \min(\phi_-(f), \phi_{\mathrm{right}}(f)))$. -/
def uniformHighResUpper (f : ℝ) : ℝ :=
  max (min (phiLeftUniform f) (phiPlus f)) (min (phiMinus f) (phiRightUniform f))

theorem uniformHighResLower_def (f : ℝ) :
    uniformHighResLower f = min (phiMinus f) (phiPlus f) := rfl

theorem uniformHighResUpper_def (f : ℝ) :
    uniformHighResUpper f =
      max (min (phiLeftUniform f) (phiPlus f)) (min (phiMinus f) (phiRightUniform f)) := rfl

/-- Piecewise evaluation of `uniformHighResLower` split at $f = 1/2$. -/
theorem uniformHighResLower_eq_piecewise (f : ℝ) :
    uniformHighResLower f = if f ≤ 1 / 2 then 2 * f else 2 * (1 - f) := by
  rw [uniformHighResLower_def, phiMinus_def, phiPlus_def]
  split_ifs with h
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

/-- Piecewise evaluation of `uniformHighResUpper` on $[0, 1]$ across the four intervals
$[0, 1/3]$, $(1/3, 1/2]$, $(1/2, 2/3]$, and $(2/3, 1]$. -/
theorem uniformHighResUpper_eq_piecewise {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    uniformHighResUpper f =
      if f ≤ 1 / 3 then 4 * f
      else if f ≤ 1 / 2 then 2 * (1 - f)
      else if f ≤ 2 / 3 then 2 * f
      else 4 * (1 - f) := by
  rw [Set.mem_Icc] at hf
  rw [uniformHighResUpper_def, phiLeftUniform_def, phiPlus_def, phiMinus_def, phiRightUniform_def]
  split_ifs with h13 h12 h23
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    exact max_eq_left (by linarith)
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    exact max_eq_left (by linarith)
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    exact max_eq_right (by linarith)
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    exact max_eq_right (by linarith)

/-- Ordering between the lower and upper boundaries of the high-resolution TVD region on
$f \in [0, 1]$. -/
theorem uniformHighResLower_le_upper {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    uniformHighResLower f ≤ uniformHighResUpper f := by
  rw [Set.mem_Icc] at hf
  rw [uniformHighResLower_eq_piecewise f, uniformHighResUpper_eq_piecewise hf]
  split_ifs <;> linarith

/-- Exact order-statistic characterization of the uniform-mesh high-resolution TVD bounds: for any
$f \in [0, 1]$, among the four non-dimensional slopes
`[phiMinus f, phiLeftUniform f, phiPlus f, phiRightUniform f]`, `uniformHighResLower f` is the
minimum and `uniformHighResUpper f` is the second smallest (witnessed by a sorted permutation). -/
theorem uniformHighRes_eq_two_smallest {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    let slopes := [phiMinus f, phiLeftUniform f, phiPlus f, phiRightUniform f]
    (uniformHighResLower f ∈ slopes ∧ ∀ s ∈ slopes, uniformHighResLower f ≤ s) ∧
      (uniformHighResUpper f ∈ slopes ∧
        ∃ s₃ s₄ : ℝ,
          uniformHighResLower f ≤ uniformHighResUpper f ∧
          uniformHighResUpper f ≤ s₃ ∧
          s₃ ≤ s₄ ∧
          slopes.Perm [uniformHighResLower f, uniformHighResUpper f, s₃, s₄]) := by
  intro slopes
  rw [Set.mem_Icc] at hf
  have hlo := uniformHighResLower_eq_piecewise f
  have hhi := uniformHighResUpper_eq_piecewise hf
  have hsort : ∃ s₃ s₄ : ℝ,
      uniformHighResLower f ≤ uniformHighResUpper f ∧
      uniformHighResUpper f ≤ s₃ ∧
      s₃ ≤ s₄ ∧
      slopes.Perm [uniformHighResLower f, uniformHighResUpper f, s₃, s₄] := by
    dsimp only [slopes]
    rw [phiMinus_def, phiLeftUniform_def, phiPlus_def, phiRightUniform_def, hlo, hhi]
    rcases le_or_gt f (1 / 3) with h13 | h13
    · have h12 : f ≤ 1 / 2 := by linarith
      simp only [h13, ↓reduceIte, h12]
      exact ⟨2 * (1 - f), 4 * (1 - f), by linarith, by linarith, by linarith, List.Perm.refl _⟩
    · rcases le_or_gt f (1 / 2) with h12 | h12
      · simp only [not_le.mpr h13, ↓reduceIte, h12]
        refine ⟨4 * f, 4 * (1 - f), by linarith, by linarith, by linarith, ?_⟩
        exact (List.Perm.swap (2 * (1 - f)) (4 * f) [4 * (1 - f)]).cons (2 * f)
      · rcases le_or_gt f (2 / 3) with h23 | h23
        · have h13' : ¬ f ≤ 1 / 3 := by linarith
          simp only [h13', ↓reduceIte, not_le.mpr h12, h23]
          refine ⟨4 * (1 - f), 4 * f, by linarith, by linarith, by linarith, ?_⟩
          refine List.Perm.trans
            (List.perm_append_comm (l₁ := [2 * f, 4 * f]) (l₂ := [2 * (1 - f), 4 * (1 - f)])) ?_
          exact (List.Perm.swap (2 * f) (4 * (1 - f)) [4 * f]).cons (2 * (1 - f))
        · have h13' : ¬ f ≤ 1 / 3 := by linarith
          have h12' : ¬ f ≤ 1 / 2 := by linarith
          simp only [h13', ↓reduceIte, h12', not_le.mpr h23]
          refine ⟨2 * f, 4 * f, by linarith, by linarith, by linarith, ?_⟩
          exact List.perm_append_comm (l₁ := [2 * f, 4 * f]) (l₂ := [2 * (1 - f), 4 * (1 - f)])
  obtain ⟨s₃, s₄, h12, h23, h34, hperm⟩ := hsort
  refine ⟨⟨?_, ?_⟩, ⟨?_, s₃, s₄, h12, h23, h34, hperm⟩⟩
  · exact hperm.mem_iff.mpr List.mem_cons_self
  · intro s hs
    have hs' : s ∈ [uniformHighResLower f, uniformHighResUpper f, s₃, s₄] :=
      hperm.mem_iff.mp hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl <;> linarith
  · exact hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Uniform-mesh high-resolution TVD region predicate in the $(\phi, f)$ plane: for $f \in [0, 1]$,
$\phi(f)$ lies between the lower boundary `uniformHighResLower f` and the upper boundary
`uniformHighResUpper f`; and $\phi(f) = 0$ outside $[0, 1]$. -/
def IsUniformHighResTVD (φ : ℝ → ℝ) : Prop :=
  (∀ f ∈ Set.Icc (0 : ℝ) 1, uniformHighResLower f ≤ φ f ∧ φ f ≤ uniformHighResUpper f) ∧
    (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0)

theorem isUniformHighResTVD_def (φ : ℝ → ℝ) :
    IsUniformHighResTVD φ ↔
      (∀ f ∈ Set.Icc (0 : ℝ) 1, uniformHighResLower f ≤ φ f ∧ φ f ≤ uniformHighResUpper f) ∧
        (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isUniformHighResTVD_iff (φ : ℝ → ℝ) :
    IsUniformHighResTVD φ ↔
      (∀ f ∈ Set.Icc (0 : ℝ) 1, uniformHighResLower f ≤ φ f ∧ φ f ≤ uniformHighResUpper f) ∧
        (∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0) :=
  Iff.rfl

/-- Physical-slope two-smallest-slopes rule on monotonically increasing data: for $\Delta x > 0$,
monotonically increasing neighbor cell averages $U_{i-1} \le U_i \le U_{i+1}$ with
$\Delta_t \neq 0$, and any high-resolution TVD limiter $\phi$, the limited slope
`limitedSlopeUniform dx φ U i` lies between the two smallest of the four bounding slopes
`[slopeMinus dx U i, 2 * slopeMinus dx U i, slopePlus dx U i, 2 * slopePlus dx U i]`. -/
theorem limitedSlopeUniform_mem_two_smallest {dx : ℝ} (hdx : 0 < dx) {φ : ℝ → ℝ}
    (hφ : IsUniformHighResTVD φ) {U : ℤ → ℝ} {i : ℤ}
    (hmono : U (i - 1) ≤ U i ∧ U i ≤ U (i + 1)) (hdt : diffTotal U i ≠ 0) :
    let physSlopes :=
      [slopeMinus dx U i, 2 * slopeMinus dx U i, slopePlus dx U i, 2 * slopePlus dx U i]
    ∃ s₁ s₂ s₃ s₄ : ℝ,
      s₁ ≤ s₂ ∧ s₂ ≤ s₃ ∧ s₃ ≤ s₄ ∧
      physSlopes.Perm [s₁, s₂, s₃, s₄] ∧
      s₁ ≤ limitedSlopeUniform dx φ U i ∧ limitedSlopeUniform dx φ U i ≤ s₂ := by
  intro physSlopes
  have hf : locIndicator U i ∈ Set.Icc (0 : ℝ) 1 :=
    locIndicator_mem_Icc_of_mono (Or.inl hmono) hdt
  have hdt_pos : 0 < diffTotal U i := by
    have ht : 0 ≤ diffTotal U i := by rw [diffTotal_eq_sub]; linarith
    exact lt_of_le_of_ne ht hdt.symm
  have href_pos : 0 < refSlope dx U i := by
    rw [refSlope_eq_diffTotal_div hdx.ne']
    exact div_pos hdt_pos (by linarith)
  have hs_eq : limitedSlopeUniform dx φ U i = φ (locIndicator U i) * refSlope dx U i := by
    rw [limitedSlopeUniform_def]
    split_ifs with hmul
    · have hdm0 : 0 ≤ diffMinus U i := by rw [diffMinus_def]; linarith
      have hdp0 : 0 ≤ diffPlus U i := by rw [diffPlus_def]; linarith
      have hprod0 : diffMinus U i * diffPlus U i = 0 :=
        le_antisymm hmul (mul_nonneg hdm0 hdp0)
      rcases mul_eq_zero.mp hprod0 with hdm | hdp
      · have hloc0 : locIndicator U i = 0 := by rw [locIndicator_def, hdm, zero_div]
        have hlo : uniformHighResLower 0 ≤ φ 0 ∧ φ 0 ≤ uniformHighResUpper 0 :=
          hφ.1 0 ⟨le_rfl, zero_le_one⟩
        have hlo0 : uniformHighResLower 0 = 0 := by
          rw [uniformHighResLower_def, phiMinus_def, phiPlus_def]; norm_num
        have hhi0 : uniformHighResUpper 0 = 0 := by
          rw [uniformHighResUpper_def, phiLeftUniform_def, phiPlus_def, phiMinus_def,
            phiRightUniform_def]
          norm_num
        rw [hloc0, show φ 0 = 0 by linarith, zero_mul]
      · have hloc1 : locIndicator U i = 1 := by
          have h1sub : 1 - locIndicator U i = 0 := by
            rw [one_sub_locIndicator hdt, hdp, zero_div]
          linarith
        have hlo : uniformHighResLower 1 ≤ φ 1 ∧ φ 1 ≤ uniformHighResUpper 1 :=
          hφ.1 1 ⟨zero_le_one, le_rfl⟩
        have hlo1 : uniformHighResLower 1 = 0 := by
          rw [uniformHighResLower_def, phiMinus_def, phiPlus_def]; norm_num
        have hhi1 : uniformHighResUpper 1 = 0 := by
          rw [uniformHighResUpper_def, phiLeftUniform_def, phiPlus_def, phiMinus_def,
            phiRightUniform_def]
          norm_num
        rw [hloc1, show φ 1 = 0 by linarith, zero_mul]
    · rfl
  obtain ⟨_, _, s₃, s₄, h12, h23, h34, hperm⟩ := uniformHighRes_eq_two_smallest hf
  have hmap := hperm.map (· * refSlope dx U i)
  have hm_eq : phiMinus (locIndicator U i) * refSlope dx U i = slopeMinus dx U i := by
    rw [← slopeMinus_div_refSlope hdx.ne' hdt, div_mul_cancel₀ _ href_pos.ne']
  have hl_eq : phiLeftUniform (locIndicator U i) * refSlope dx U i = 2 * slopeMinus dx U i := by
    rw [← two_mul_slopeMinus_div_refSlope hdx.ne' hdt, div_mul_cancel₀ _ href_pos.ne']
  have hp_eq : phiPlus (locIndicator U i) * refSlope dx U i = slopePlus dx U i := by
    rw [← slopePlus_div_refSlope hdx.ne' hdt, div_mul_cancel₀ _ href_pos.ne']
  have hr_eq : phiRightUniform (locIndicator U i) * refSlope dx U i = 2 * slopePlus dx U i := by
    rw [← two_mul_slopePlus_div_refSlope hdx.ne' hdt, div_mul_cancel₀ _ href_pos.ne']
  simp only [List.map_cons, List.map_nil, hm_eq, hl_eq, hp_eq, hr_eq] at hmap
  obtain ⟨hφlo, hφhi⟩ := hφ.1 (locIndicator U i) hf
  refine ⟨uniformHighResLower (locIndicator U i) * refSlope dx U i,
    uniformHighResUpper (locIndicator U i) * refSlope dx U i,
    s₃ * refSlope dx U i, s₄ * refSlope dx U i,
    mul_le_mul_of_nonneg_right h12 href_pos.le,
    mul_le_mul_of_nonneg_right h23 href_pos.le,
    mul_le_mul_of_nonneg_right h34 href_pos.le, hmap, ?_, ?_⟩
  · rw [hs_eq]
    exact mul_le_mul_of_nonneg_right hφlo href_pos.le
  · rw [hs_eq]
    exact mul_le_mul_of_nonneg_right hφhi href_pos.le

namespace IsUniformHighResTVD

/-- Every uniform high-resolution TVD limiter is a uniform TVD limiter. -/
theorem isUniformTVD {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) : IsUniformTVD φ := by
  rw [isUniformTVD_def]
  refine ⟨fun f hf ↦ ?_, hφ.2⟩
  obtain ⟨hlo, hhi⟩ := hφ.1 f hf
  rw [Set.mem_Icc] at hf
  have h0 : 0 ≤ uniformHighResLower f := by
    rw [uniformHighResLower_def, phiMinus_def, phiPlus_def]
    exact le_min (by linarith) (by linarith)
  have hubL : uniformHighResUpper f ≤ 4 * f := by
    rw [uniformHighResUpper_def, phiLeftUniform_def, phiPlus_def, phiMinus_def,
      phiRightUniform_def]
    exact max_le (min_le_left _ _) ((min_le_left _ _).trans (by linarith))
  have hubR : uniformHighResUpper f ≤ 4 * (1 - f) := by
    rw [uniformHighResUpper_def, phiLeftUniform_def, phiPlus_def, phiMinus_def,
      phiRightUniform_def]
    exact max_le ((min_le_right _ _).trans (by linarith)) (min_le_right _ _)
  exact ⟨h0.trans hlo, hhi.trans (le_min hubL hubR)⟩

/-- Linearity exactness (Eq. (20)): any high-resolution TVD limiter satisfies $\phi(1/2) = 1$. -/
theorem apply_half {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) : φ (1 / 2) = 1 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨hlo, hhi⟩ := hφ.1 (1 / 2) hhalf
  have hlo1 : uniformHighResLower (1 / 2) = 1 := by
    rw [uniformHighResLower_eq_piecewise (1 / 2)]
    norm_num
  have hhi1 : uniformHighResUpper (1 / 2) = 1 := by
    rw [uniformHighResUpper_eq_piecewise hhalf]
    norm_num
  linarith

/-- Any high-resolution TVD limiter vanishes at $f = 0$. -/
theorem apply_zero {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) : φ 0 = 0 :=
  hφ.isUniformTVD.apply_zero

/-- Any high-resolution TVD limiter vanishes at $f = 1$. -/
theorem apply_one {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) : φ 1 = 0 :=
  hφ.isUniformTVD.apply_one

/-- Any high-resolution TVD limiter is everywhere nonnegative. -/
theorem apply_nonneg {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) (f : ℝ) : 0 ≤ φ f :=
  hφ.isUniformTVD.apply_nonneg f

/-- TVD stability of the uniform piecewise-linear REA scheme for any high-resolution TVD slope
limiter in the positive-advection CFL regime $\Delta x > 0$, $0 \le a\,\Delta t \le \Delta x$. -/
theorem rea_tvd {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) {dx dt a : ℝ} (hdx : 0 < dx)
    (h0 : 0 ≤ a * dt) (h1 : a * dt ≤ dx) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (uniformREAStep dx dt a U (limitedSlopeUniform dx φ U)) ∧
      discreteTotalVariation (uniformREAStep dx dt a U (limitedSlopeUniform dx φ U)) ≤
        discreteTotalVariation U :=
  ⟨hasBoundedDiscreteTV_uniformREAStep_of_isUniformTVD hdx h0 h1 hφ.isUniformTVD hU,
    discreteTotalVariation_uniformREAStep_le hdx h0 h1 hφ.isUniformTVD hU⟩

/-- Discrete maximum principle of the uniform piecewise-linear REA scheme for any high-resolution
TVD slope limiter. -/
theorem rea_mem_Icc {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) {dx dt a m M : ℝ} (hdx : 0 < dx)
    (h0 : 0 ≤ a * dt) (h1 : a * dt ≤ dx) {U : ℤ → ℝ} (hU : ∀ k, m ≤ U k ∧ U k ≤ M)
    (i : ℤ) :
    m ≤ uniformREAStep dx dt a U (limitedSlopeUniform dx φ U) i ∧
      uniformREAStep dx dt a U (limitedSlopeUniform dx φ U) i ≤ M :=
  uniformREAStep_mem_Icc_of_isUniformTVD hdx h0 h1 hφ.isUniformTVD hU i

/-- Affine exactness of the uniform piecewise-linear REA scheme for any high-resolution TVD
slope limiter and $\Delta x \neq 0$. -/
theorem rea_affine {φ : ℝ → ℝ} (hφ : IsUniformHighResTVD φ) {dx : ℝ} (hdx : dx ≠ 0)
    (dt a : ℝ) {m c : ℝ} {U : ℤ → ℝ} (hU : ∀ j, U j = m * cellCenter dx j + c) (i : ℤ) :
    uniformREAStep dx dt a U (limitedSlopeUniform dx φ U) i =
      m * (cellCenter dx i - a * dt) + c :=
  uniformREAStep_limitedSlopeUniform_affine hdx hφ.apply_half dt a hU i

end IsUniformHighResTVD

/-- Equivalence between Zou's uniform-mesh high-resolution $(\phi, f)$ region and Sweby's
second-order $(\psi, r)$ TVD region for $r > 0$, $f = r / (1 + r)$, and
$\phi(f) = 2 (1 - f) \psi(r)$. -/
theorem swebyHighRes_iff_uniformHighRes {r : ℝ} (hr : 0 < r) (φ ψ : ℝ → ℝ) :
    let f := r / (1 + r)
    φ f = 2 * (1 - f) * ψ r →
      ((uniformHighResLower f ≤ φ f ∧ φ f ≤ uniformHighResUpper f) ↔
        (min r 1 ≤ ψ r ∧ ψ r ≤ max (min (2 * r) 1) (min r 2))) := by
  intro f hφ
  have h1r : 0 < 1 + r := by linarith
  have h1f : 1 - f = 1 / (1 + r) := by
    dsimp only [f]
    field_simp [h1r.ne']
    ring
  have hc_pos : 0 < 2 * (1 - f) := by
    rw [h1f]
    positivity
  have hf_eq : f = (1 - f) * r := by
    rw [h1f]
    dsimp only [f]
    field_simp [h1r.ne']
  have h2f : phiMinus f = 2 * (1 - f) * r := by
    rw [phiMinus_def]
    nth_rw 1 [hf_eq]
    ring
  have h21f : phiPlus f = 2 * (1 - f) * 1 := by
    rw [phiPlus_def]
    ring
  have h4f : phiLeftUniform f = 2 * (1 - f) * (2 * r) := by
    rw [phiLeftUniform_def]
    nth_rw 1 [hf_eq]
    ring
  have h41f : phiRightUniform f = 2 * (1 - f) * 2 := by
    rw [phiRightUniform_def]
    ring
  have hlo : uniformHighResLower f = 2 * (1 - f) * min r 1 := by
    rw [uniformHighResLower_def, h2f, h21f, ← mul_min_of_nonneg _ _ hc_pos.le]
  have hhi : uniformHighResUpper f = 2 * (1 - f) * max (min (2 * r) 1) (min r 2) := by
    rw [uniformHighResUpper_def, h4f, h21f, h2f, h41f, ← mul_min_of_nonneg _ _ hc_pos.le,
      ← mul_min_of_nonneg _ _ hc_pos.le, ← mul_max_of_nonneg _ _ hc_pos.le]
  rw [hφ, hlo, hhi, mul_le_mul_iff_right₀ hc_pos, mul_le_mul_iff_right₀ hc_pos]

end HighResTVDRegion

/-! ### Symmetry and Classical High-Resolution TVD Slope Limiters -/

section SymmetryAndClassicalLimiters

/-- Symmetry condition about $f = 1/2$ (Eq. (21)): $\phi(1 - f) = \phi(f)$ for all
$f \in [0, 1]$. -/
def IsSymmetricLimiter (φ : ℝ → ℝ) : Prop :=
  ∀ f ∈ Set.Icc (0 : ℝ) 1, φ (1 - f) = φ f

theorem isSymmetricLimiter_def (φ : ℝ → ℝ) :
    IsSymmetricLimiter φ ↔ ∀ f ∈ Set.Icc (0 : ℝ) 1, φ (1 - f) = φ f := Iff.rfl

@[simp, grind =]
theorem isSymmetricLimiter_iff (φ : ℝ → ℝ) :
    IsSymmetricLimiter φ ↔ ∀ f ∈ Set.Icc (0 : ℝ) 1, φ (1 - f) = φ f := Iff.rfl

/-- Symmetry reduction to the left half-interval $[0, 1/2]$: a symmetric limiter vanishing
outside $[0, 1]$ belongs to `IsUniformHighResTVD` if and only if it satisfies
$2f \le \phi(f) \le \min(4f, 2(1 - f))$ on $f \in [0, 1/2]$. -/
theorem isUniformHighResTVD_of_symmetric_Icc_half {φ : ℝ → ℝ} (hsym : IsSymmetricLimiter φ)
    (hout : ∀ f ∉ Set.Icc (0 : ℝ) 1, φ f = 0)
    (hhalf : ∀ f ∈ Set.Icc (0 : ℝ) (1 / 2), 2 * f ≤ φ f ∧ φ f ≤ min (4 * f) (2 * (1 - f))) :
    IsUniformHighResTVD φ := by
  rw [isUniformHighResTVD_def]
  refine ⟨fun f hf ↦ ?_, hout⟩
  rw [Set.mem_Icc] at hf
  rcases le_or_gt f (1 / 2) with hle | hgt
  · have hmem : f ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hf.1, hle⟩
    obtain ⟨hlo, hhi⟩ := hhalf f hmem
    have hlo_eq : uniformHighResLower f = 2 * f := by
      rw [uniformHighResLower_eq_piecewise f, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hhi_le : min (4 * f) (2 * (1 - f)) ≤ uniformHighResUpper f := by
      rw [uniformHighResUpper_def, phiLeftUniform_def, phiPlus_def]
      exact le_max_left _ _
    exact ⟨hlo_eq ▸ hlo, hhi.trans hhi_le⟩
  · have hmem : 1 - f ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    obtain ⟨hlo, hhi⟩ := hhalf (1 - f) hmem
    rw [hsym f hf] at hlo hhi
    have hlo_eq : uniformHighResLower f = 2 * (1 - f) := by
      rw [uniformHighResLower_eq_piecewise f,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    have hhi_le : min (4 * (1 - f)) (2 * (1 - (1 - f))) ≤ uniformHighResUpper f := by
      rw [show 2 * (1 - (1 - f)) = 2 * f by ring, min_comm]
      rw [uniformHighResUpper_def, phiMinus_def, phiRightUniform_def]
      exact le_max_right _ _
    exact ⟨hlo_eq ▸ hlo, hhi.trans hhi_le⟩

/-- **Superbee** slope limiter (Eq. (22)), matching the upper boundary of the uniform-mesh
high-resolution TVD region on $[0, 1]$ and $0$ outside $[0, 1]$. -/
noncomputable def superbeeLimiter (f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then
    if f ≤ 1 / 3 then 4 * f
    else if f ≤ 1 / 2 then 2 * (1 - f)
    else if f ≤ 2 / 3 then 2 * f
    else 4 * (1 - f)
  else 0

theorem superbeeLimiter_def (f : ℝ) :
    superbeeLimiter f =
      if f ∈ Set.Icc (0 : ℝ) 1 then
        if f ≤ 1 / 3 then 4 * f
        else if f ≤ 1 / 2 then 2 * (1 - f)
        else if f ≤ 2 / 3 then 2 * f
        else 4 * (1 - f)
      else 0 := rfl

theorem superbeeLimiter_eq_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    superbeeLimiter f =
      if f ≤ 1 / 3 then 4 * f
      else if f ≤ 1 / 2 then 2 * (1 - f)
      else if f ≤ 2 / 3 then 2 * f
      else 4 * (1 - f) := by
  rw [superbeeLimiter_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem superbeeLimiter_eq_zero_of_notMem_Icc {f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    superbeeLimiter f = 0 := by
  rw [superbeeLimiter_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- On $[0, 1]$, `superbeeLimiter` coincides with the high-resolution TVD upper boundary
`uniformHighResUpper`. -/
theorem superbeeLimiter_eq_uniformHighResUpper {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    superbeeLimiter f = uniformHighResUpper f := by
  rw [superbeeLimiter_eq_of_mem_Icc hf, uniformHighResUpper_eq_piecewise hf]

/-- `superbeeLimiter` is symmetric about $f = 1/2$. -/
theorem isSymmetricLimiter_superbeeLimiter : IsSymmetricLimiter superbeeLimiter := by
  rw [isSymmetricLimiter_def]
  intro f hf
  have h1f : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
  rw [superbeeLimiter_eq_of_mem_Icc h1f, superbeeLimiter_eq_of_mem_Icc hf]
  split_ifs <;> linarith

/-- `superbeeLimiter` lies in the high-resolution TVD region. -/
theorem isUniformHighResTVD_superbeeLimiter : IsUniformHighResTVD superbeeLimiter := by
  rw [isUniformHighResTVD_def]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ superbeeLimiter_eq_zero_of_notMem_Icc hf⟩
  rw [superbeeLimiter_eq_uniformHighResUpper hf]
  exact ⟨uniformHighResLower_le_upper hf, le_rfl⟩

/-- **Minmod** slope limiter (Eq. (23)), matching the lower boundary
$\min(2f, 2(1 - f))$ of the uniform-mesh high-resolution TVD region on $[0, 1]$ and $0$ outside
$[0, 1]$. -/
noncomputable def minmodLimiter (f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then min (2 * f) (2 * (1 - f)) else 0

theorem minmodLimiter_def (f : ℝ) :
    minmodLimiter f = if f ∈ Set.Icc (0 : ℝ) 1 then min (2 * f) (2 * (1 - f)) else 0 := rfl

theorem minmodLimiter_eq_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    minmodLimiter f = min (2 * f) (2 * (1 - f)) := by
  rw [minmodLimiter_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem minmodLimiter_eq_zero_of_notMem_Icc {f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    minmodLimiter f = 0 := by
  rw [minmodLimiter_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- On $[0, 1]$, `minmodLimiter` coincides with the high-resolution TVD lower boundary
`uniformHighResLower`. -/
theorem minmodLimiter_eq_uniformHighResLower {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    minmodLimiter f = uniformHighResLower f := by
  rw [minmodLimiter_eq_of_mem_Icc hf, uniformHighResLower_def, phiMinus_def, phiPlus_def]

/-- `minmodLimiter` is symmetric about $f = 1/2$. -/
theorem isSymmetricLimiter_minmodLimiter : IsSymmetricLimiter minmodLimiter := by
  rw [isSymmetricLimiter_def]
  intro f hf
  have h1f : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
  rw [minmodLimiter_eq_of_mem_Icc h1f, minmodLimiter_eq_of_mem_Icc hf, min_comm]
  ring_nf

/-- `minmodLimiter` lies in the high-resolution TVD region. -/
theorem isUniformHighResTVD_minmodLimiter : IsUniformHighResTVD minmodLimiter := by
  rw [isUniformHighResTVD_def]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ minmodLimiter_eq_zero_of_notMem_Icc hf⟩
  rw [minmodLimiter_eq_uniformHighResLower hf]
  exact ⟨le_rfl, uniformHighResLower_le_upper hf⟩

/-- Exact equivalence between `limitedSlopeUniform` with `minmodLimiter` and the canonical
`minmodSlope` from `PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter` for $\Delta x > 0$.
-/
theorem limitedSlopeUniform_minmodLimiter_eq {dx : ℝ} (hdx : 0 < dx) (U : ℤ → ℝ) (i : ℤ) :
    limitedSlopeUniform dx minmodLimiter U i = minmodSlope dx (U (i - 1)) (U i) (U (i + 1)) := by
  by_cases hmul : diffMinus U i * diffPlus U i ≤ 0
  · rw [limitedSlopeUniform_eq_zero_of_mul_nonpos dx minmodLimiter hmul]
    rw [diffMinus_def, diffPlus_def] at hmul
    exact (minmodSlope_eq_zero_of_extremum dx hmul).symm
  · have hmul_pos : 0 < diffMinus U i * diffPlus U i := lt_of_not_ge hmul
    obtain ⟨hdt, hf_oo⟩ := (diffMinus_mul_diffPlus_pos_iff U i).mp hmul_pos
    have hf_cc : locIndicator U i ∈ Set.Icc (0 : ℝ) 1 := ⟨hf_oo.1.le, hf_oo.2.le⟩
    have hL : limitedSlopeUniform dx minmodLimiter U i =
        min (2 * locIndicator U i) (2 * (1 - locIndicator U i)) * refSlope dx U i := by
      rw [limitedSlopeUniform_def, ite_eq_right_iff.mpr fun h ↦ absurd h hmul,
        minmodLimiter_eq_of_mem_Icc hf_cc]
    have h2f : 2 * locIndicator U i = slopeMinus dx U i / refSlope dx U i := by
      rw [← phiMinus_def, slopeMinus_div_refSlope hdx.ne' hdt]
    have h21f : 2 * (1 - locIndicator U i) = slopePlus dx U i / refSlope dx U i := by
      rw [← phiPlus_def, slopePlus_div_refSlope hdx.ne' hdt]
    rw [hL, h2f, h21f, minmodSlope_def, slopeMinus_def, slopePlus_def, diffMinus_def, diffPlus_def]
    rcases mul_pos_iff.mp hmul_pos with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · have hdt_pos : 0 < diffTotal U i := by rw [diffTotal_def]; linarith
      have href_pos : 0 < refSlope dx U i := by
        rw [refSlope_eq_diffTotal_div hdx.ne']
        exact div_pos hdt_pos (by linarith)
      have hm_div : 0 < (U i - U (i - 1)) / dx := div_pos (by rw [← diffMinus_def]; exact hm) hdx
      have hp_div : 0 < (U (i + 1) - U i) / dx := div_pos (by rw [← diffPlus_def]; exact hp) hdx
      rw [min_mul_of_nonneg _ _ href_pos.le, div_mul_cancel₀ _ href_pos.ne',
        div_mul_cancel₀ _ href_pos.ne', minmod_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm_div, hp_div⟩ h]
    · have hdt_neg : diffTotal U i < 0 := by rw [diffTotal_def]; linarith
      have href_neg : refSlope dx U i < 0 := by
        rw [refSlope_eq_diffTotal_div hdx.ne']
        exact div_neg_of_neg_of_pos hdt_neg (by linarith)
      have hm_div : (U i - U (i - 1)) / dx < 0 :=
        div_neg_of_neg_of_pos (by rw [← diffMinus_def]; exact hm) hdx
      have hp_div : (U (i + 1) - U i) / dx < 0 :=
        div_neg_of_neg_of_pos (by rw [← diffPlus_def]; exact hp) hdx
      have hnot : ¬ (0 < (U i - U (i - 1)) / dx ∧ 0 < (U (i + 1) - U i) / dx) := fun h ↦
        not_lt_of_gt hm_div h.1
      have hmin_neg :
          min ((U i - U (i - 1)) / dx / refSlope dx U i)
            ((U (i + 1) - U i) / dx / refSlope dx U i) * refSlope dx U i =
            max ((U i - U (i - 1)) / dx) ((U (i + 1) - U i) / dx) := by
        rcases le_total ((U i - U (i - 1)) / dx / refSlope dx U i)
            ((U (i + 1) - U i) / dx / refSlope dx U i) with hle | hle
        · rw [min_eq_left hle, div_mul_cancel₀ _ href_neg.ne,
            max_eq_left (by simpa [div_mul_cancel₀ _ href_neg.ne] using
              mul_le_mul_of_nonpos_right hle href_neg.le)]
        · rw [min_eq_right hle, div_mul_cancel₀ _ href_neg.ne,
            max_eq_right (by simpa [div_mul_cancel₀ _ href_neg.ne] using
              mul_le_mul_of_nonpos_right hle href_neg.le)]
      rw [hmin_neg, minmod_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm_div, hp_div⟩ h]

/-- Left-edge MUSCL reconstruction `musclLeftPlus` equals the left-edge value of the uniform
piecewise linear reconstruction with `minmodLimiter` for $\Delta x > 0$. -/
theorem musclLeftPlus_eq_limitedSlopeUniform_minmod {dx : ℝ} (hdx : 0 < dx) (U : ℤ → ℝ) (i : ℤ) :
    musclLeftPlus (U (i - 1)) (U i) (U (i + 1)) =
      U i - (dx / 2) * limitedSlopeUniform dx minmodLimiter U i := by
  rw [musclLeftPlus_eq_of_minmodSlope hdx, limitedSlopeUniform_minmodLimiter_eq hdx]

/-- Right-edge MUSCL reconstruction `musclRightMinus` equals the right-edge value of the uniform
piecewise linear reconstruction with `minmodLimiter` for $\Delta x > 0$. -/
theorem musclRightMinus_eq_limitedSlopeUniform_minmod {dx : ℝ} (hdx : 0 < dx) (U : ℤ → ℝ)
    (i : ℤ) :
    musclRightMinus (U (i - 1)) (U i) (U (i + 1)) =
      U i + (dx / 2) * limitedSlopeUniform dx minmodLimiter U i := by
  rw [musclRightMinus_eq_of_minmodSlope hdx, limitedSlopeUniform_minmodLimiter_eq hdx]

/-- **Barth–Jespersen / MC** (monotonized central) slope limiter (Eq. (24)):
$\min(1, 4f, 4(1 - f))$ on $[0, 1]$ and $0$ outside $[0, 1]$. -/
noncomputable def mcLimiter (f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then min 1 (min (4 * f) (4 * (1 - f))) else 0

theorem mcLimiter_def (f : ℝ) :
    mcLimiter f = if f ∈ Set.Icc (0 : ℝ) 1 then min 1 (min (4 * f) (4 * (1 - f))) else 0 := rfl

theorem mcLimiter_eq_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    mcLimiter f = min 1 (min (4 * f) (4 * (1 - f))) := by
  rw [mcLimiter_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem mcLimiter_eq_zero_of_notMem_Icc {f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    mcLimiter f = 0 := by
  rw [mcLimiter_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- `mcLimiter` is symmetric about $f = 1/2$. -/
theorem isSymmetricLimiter_mcLimiter : IsSymmetricLimiter mcLimiter := by
  rw [isSymmetricLimiter_def]
  intro f hf
  have h1f : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
  rw [mcLimiter_eq_of_mem_Icc h1f, mcLimiter_eq_of_mem_Icc hf, min_comm (4 * (1 - f))]
  ring_nf

/-- `mcLimiter` lies in the high-resolution TVD region. -/
theorem isUniformHighResTVD_mcLimiter : IsUniformHighResTVD mcLimiter := by
  refine isUniformHighResTVD_of_symmetric_Icc_half isSymmetricLimiter_mcLimiter
    (fun f hf ↦ mcLimiter_eq_zero_of_notMem_Icc hf) fun f hf ↦ ?_
  rw [Set.mem_Icc] at hf
  have hf01 : f ∈ Set.Icc (0 : ℝ) 1 := ⟨hf.1, by linarith⟩
  rw [mcLimiter_eq_of_mem_Icc hf01]
  refine ⟨le_min (by linarith) (le_min (by linarith) (by linarith)), le_min ?_ ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (by linarith)

/-- **van Leer** slope limiter (Eq. (25)): $4 f (1 - f)$ on $[0, 1]$ and $0$ outside $[0, 1]$. -/
noncomputable def vanLeerLimiter (f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then 4 * f * (1 - f) else 0

theorem vanLeerLimiter_def (f : ℝ) :
    vanLeerLimiter f = if f ∈ Set.Icc (0 : ℝ) 1 then 4 * f * (1 - f) else 0 := rfl

theorem vanLeerLimiter_eq_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    vanLeerLimiter f = 4 * f * (1 - f) := by
  rw [vanLeerLimiter_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem vanLeerLimiter_eq_zero_of_notMem_Icc {f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    vanLeerLimiter f = 0 := by
  rw [vanLeerLimiter_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- `vanLeerLimiter` is symmetric about $f = 1/2$. -/
theorem isSymmetricLimiter_vanLeerLimiter : IsSymmetricLimiter vanLeerLimiter := by
  rw [isSymmetricLimiter_def]
  intro f hf
  have h1f : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
  rw [vanLeerLimiter_eq_of_mem_Icc h1f, vanLeerLimiter_eq_of_mem_Icc hf]
  ring

/-- `vanLeerLimiter` lies in the high-resolution TVD region. -/
theorem isUniformHighResTVD_vanLeerLimiter : IsUniformHighResTVD vanLeerLimiter := by
  refine isUniformHighResTVD_of_symmetric_Icc_half isSymmetricLimiter_vanLeerLimiter
    (fun f hf ↦ vanLeerLimiter_eq_zero_of_notMem_Icc hf) fun f hf ↦ ?_
  rw [Set.mem_Icc] at hf
  have hf01 : f ∈ Set.Icc (0 : ℝ) 1 := ⟨hf.1, by linarith⟩
  rw [vanLeerLimiter_eq_of_mem_Icc hf01]
  exact ⟨by nlinarith, le_min (by nlinarith) (by nlinarith)⟩

/-- **van Albada** slope limiter (Eq. (26)): $\frac{2 f (1 - f)}{f^2 + (1 - f)^2}$ on $[0, 1]$
and $0$ outside $[0, 1]$. -/
noncomputable def vanAlbadaLimiter (f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then 2 * f * (1 - f) / (f ^ 2 + (1 - f) ^ 2) else 0

theorem vanAlbadaLimiter_def (f : ℝ) :
    vanAlbadaLimiter f =
      if f ∈ Set.Icc (0 : ℝ) 1 then 2 * f * (1 - f) / (f ^ 2 + (1 - f) ^ 2) else 0 := rfl

theorem vanAlbadaLimiter_eq_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    vanAlbadaLimiter f = 2 * f * (1 - f) / (f ^ 2 + (1 - f) ^ 2) := by
  rw [vanAlbadaLimiter_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem vanAlbadaLimiter_eq_zero_of_notMem_Icc {f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    vanAlbadaLimiter f = 0 := by
  rw [vanAlbadaLimiter_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- `vanAlbadaLimiter` is symmetric about $f = 1/2$. -/
theorem isSymmetricLimiter_vanAlbadaLimiter : IsSymmetricLimiter vanAlbadaLimiter := by
  rw [isSymmetricLimiter_def]
  intro f hf
  have h1f : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
  rw [vanAlbadaLimiter_eq_of_mem_Icc h1f, vanAlbadaLimiter_eq_of_mem_Icc hf]
  ring_nf

/-- `vanAlbadaLimiter` lies in the high-resolution TVD region. -/
theorem isUniformHighResTVD_vanAlbadaLimiter : IsUniformHighResTVD vanAlbadaLimiter := by
  refine isUniformHighResTVD_of_symmetric_Icc_half isSymmetricLimiter_vanAlbadaLimiter
    (fun f hf ↦ vanAlbadaLimiter_eq_zero_of_notMem_Icc hf) fun f hf ↦ ?_
  rw [Set.mem_Icc] at hf
  have hf01 : f ∈ Set.Icc (0 : ℝ) 1 := ⟨hf.1, by linarith⟩
  have hden : 0 < f ^ 2 + (1 - f) ^ 2 := by nlinarith
  rw [vanAlbadaLimiter_eq_of_mem_Icc hf01]
  refine ⟨(le_div_iff₀ hden).mpr ?_, le_min ((div_le_iff₀ hden).mpr ?_) ((div_le_iff₀ hden).mpr ?_)⟩
  · have hdiff : 2 * f * (1 - f) - 2 * f * (f ^ 2 + (1 - f) ^ 2) = 2 * f ^ 2 * (1 - 2 * f) := by
      ring
    have hpos : 0 ≤ 2 * f ^ 2 * (1 - 2 * f) := mul_nonneg (by positivity) (by linarith)
    linarith
  · have hdiff : 4 * f * (f ^ 2 + (1 - f) ^ 2) - 2 * f * (1 - f) =
        2 * f * (2 * f ^ 2 + (1 - f) * (1 - 2 * f)) := by ring
    have hpos : 0 ≤ 2 * f * (2 * f ^ 2 + (1 - f) * (1 - 2 * f)) := by
      refine mul_nonneg (by linarith) ?_
      have h1 : 0 ≤ (1 - f) * (1 - 2 * f) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg f]
    linarith
  · have hdiff : 2 * (1 - f) * (f ^ 2 + (1 - f) ^ 2) - 2 * f * (1 - f) =
        2 * (1 - f) ^ 2 * (1 - 2 * f) := by ring
    have hpos : 0 ≤ 2 * (1 - f) ^ 2 * (1 - 2 * f) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

/-- **sin** slope limiter (Eq. (27), Berger et al. / Zou): $\sin(\pi f)$ on $[0, 1]$ and $0$
outside $[0, 1]$. -/
noncomputable def sinLimiter (f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then Real.sin (Real.pi * f) else 0

theorem sinLimiter_def (f : ℝ) :
    sinLimiter f = if f ∈ Set.Icc (0 : ℝ) 1 then Real.sin (Real.pi * f) else 0 := rfl

theorem sinLimiter_eq_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    sinLimiter f = Real.sin (Real.pi * f) := by
  rw [sinLimiter_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem sinLimiter_eq_zero_of_notMem_Icc {f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    sinLimiter f = 0 := by
  rw [sinLimiter_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- `sinLimiter` is symmetric about $f = 1/2$. -/
theorem isSymmetricLimiter_sinLimiter : IsSymmetricLimiter sinLimiter := by
  rw [isSymmetricLimiter_def]
  intro f hf
  have h1f : 1 - f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
  rw [sinLimiter_eq_of_mem_Icc h1f, sinLimiter_eq_of_mem_Icc hf,
    show Real.pi * (1 - f) = Real.pi - Real.pi * f by ring, Real.sin_pi_sub]

/-- `sinLimiter` lies in the high-resolution TVD region. -/
theorem isUniformHighResTVD_sinLimiter : IsUniformHighResTVD sinLimiter := by
  refine isUniformHighResTVD_of_symmetric_Icc_half isSymmetricLimiter_sinLimiter
    (fun f hf ↦ sinLimiter_eq_zero_of_notMem_Icc hf) fun f hf ↦ ?_
  rw [Set.mem_Icc] at hf
  have hf01 : f ∈ Set.Icc (0 : ℝ) 1 := ⟨hf.1, by linarith⟩
  rw [sinLimiter_eq_of_mem_Icc hf01]
  refine ⟨?_, le_min ?_ ?_⟩
  · have hsin := Real.le_sin_mul (x := 2 * f) (by linarith) (by linarith)
    simpa [show Real.pi / 2 * (2 * f) = Real.pi * f by ring] using hsin
  · calc Real.sin (Real.pi * f) ≤ Real.pi * f := Real.sin_le (mul_nonneg Real.pi_pos.le hf.1)
      _ ≤ 4 * f := mul_le_mul_of_nonneg_right Real.pi_le_four hf.1
  · exact (Real.sin_le_one (Real.pi * f)).trans (by linarith)

/-- Asymmetric high-resolution TVD witness combining `minmodLimiter` on $[0, 1/2]$ and
`superbeeLimiter` on $(1/2, 1]$. -/
noncomputable def asymHighResLimiter (f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then
    if f ≤ 1 / 2 then minmodLimiter f else superbeeLimiter f
  else 0

theorem asymHighResLimiter_def (f : ℝ) :
    asymHighResLimiter f =
      if f ∈ Set.Icc (0 : ℝ) 1 then
        if f ≤ 1 / 2 then minmodLimiter f else superbeeLimiter f
      else 0 := rfl

/-- `asymHighResLimiter` belongs to `IsUniformHighResTVD`. -/
theorem isUniformHighResTVD_asymHighResLimiter : IsUniformHighResTVD asymHighResLimiter := by
  rw [isUniformHighResTVD_def]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · rw [asymHighResLimiter_def, ite_eq_left_iff.mpr fun h ↦ absurd hf h]
    split_ifs
    · exact isUniformHighResTVD_minmodLimiter.1 f hf
    · exact isUniformHighResTVD_superbeeLimiter.1 f hf
  · rw [asymHighResLimiter_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

/-- Separation witness: symmetry is not required for membership in `IsUniformHighResTVD`, since
`asymHighResLimiter` is high-resolution TVD yet fails `IsSymmetricLimiter`. -/
theorem not_isSymmetricLimiter_asymHighResLimiter : ¬ IsSymmetricLimiter asymHighResLimiter := by
  intro hsym
  have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hsym_eq := hsym (1 / 4) hmem
  have h14 : asymHighResLimiter (1 / 4) = 1 / 2 := by
    rw [asymHighResLimiter_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) h,
      minmodLimiter_eq_of_mem_Icc hmem]
    norm_num
  have hmem34 : (1 - 1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h34 : asymHighResLimiter (1 - 1 / 4) = 1 := by
    rw [asymHighResLimiter_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem34 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      superbeeLimiter_eq_of_mem_Icc hmem34]
    split_ifs <;> linarith
  linarith

/-- Strict-subset separation witness: the identically zero limiter (donor-cell upwind) satisfies
`IsUniformTVD` (by `isUniformTVD_zero`) yet fails `IsUniformHighResTVD`. -/
theorem not_isUniformHighResTVD_zero : ¬ IsUniformHighResTVD (fun _ ↦ 0) := by
  intro h
  have hhalf := h.apply_half
  norm_num at hhalf

end SymmetryAndClassicalLimiters

end Papers.arxiv_2102_04435
