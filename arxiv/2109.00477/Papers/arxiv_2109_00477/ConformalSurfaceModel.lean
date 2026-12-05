module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_00477.EndPeriodicZTransform
public import Papers.arxiv_2109_00477.SpacetimeCurvature
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Locally Embedded Conformal Surface Spacetime and Solution Uniqueness

Formalization of the locally embedded conformal surface building-block spacetime, its Barriola--
Vilenkin global monopole geometry, intrinsic curvature and Einstein-conservation field equations,
solution uniqueness, and minimal weak energy condition under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_00477.conformalSurface_laurent_zTransform`,
  `Papers.arxiv_2109_00477.conformalSurface_laurent_zTransform_floor`,
  `Papers.arxiv_2109_00477.conformalSurface_laurent_centered_zTransform`
* `Papers.arxiv_2109_00477.conformalSurfDomain`, `Papers.arxiv_2109_00477.conformalSurfSlab`,
  `Papers.arxiv_2109_00477.conformalSurfMetricOn`,
  `Papers.arxiv_2109_00477.conformalSurfMetric`,
  `Papers.arxiv_2109_00477.isLorentzianMetric_conformalSurfMetric`
* `Papers.arxiv_2109_00477.barriolaVilenkinMetric`,
  `Papers.arxiv_2109_00477.barriolaVilenkinMap`,
  `Papers.arxiv_2109_00477.barriolaVilenkin_pullback_eq`,
  `Papers.arxiv_2109_00477.unrootedSurfaceAnsatz_pullback_eq`
* `Papers.arxiv_2109_00477.conformalSurf_scalarCurvature`,
  `Papers.arxiv_2109_00477.conformalSurf_scalarCurvature_minkowski`,
  `Papers.arxiv_2109_00477.conformalSurf_scalarCurvature_tendsto_atTop`,
  `Papers.arxiv_2109_00477.conformalSurf_scalarCurvature_tendsto_zero`,
  `Papers.arxiv_2109_00477.conformalSurf_scalarCurvature_abs_tendsto_nhdsGT_zero`,
  `Papers.arxiv_2109_00477.conformalSurfOn_divBilin_eq`,
  `Papers.arxiv_2109_00477.conformalSurfOn_einsteinOp_22`,
  `Papers.arxiv_2109_00477.conformalSurfOn_einstein_iff`
* `Papers.arxiv_2109_00477.conformalSurf_solution_uniqueness`,
  `Papers.arxiv_2109_00477.conformalSurf_isothermal_solves_einstein_and_conservation`,
  `Papers.arxiv_2109_00477.conformalSurf_isothermal_wec_iff`

## Source correspondence and errata

Corresponds to Sections 7–8 (``, ``, L338–402,
including `` and ``) of
`MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`).
* L350–353: Laurent expansion around `z₀` requires contour center `C(z₀, s)` and kernel
  `(z - z₀)^(-n-1)` (`conformalSurface_laurent_centered_zTransform`).
* L361–364 (``): un-rooted `t̄ = g_n ∫ f`, `r̄ = f g_n r` leaves an extra
  `f g_n` factor and `dr dt` cross terms; exact Barriola--Vilenkin pullback uses `t̄ = √(f g_n) t`,
  `r̄ = √(f g_n) r` (`barriolaVilenkin_pullback_eq`, `unrootedSurfaceAnsatz_pullback_eq`).
* L376: `R → (f f'' - (f')^2) / (g_n f^3)` as `r → ∞`
  (`conformalSurf_scalarCurvature_tendsto_atTop`) and `|R| → +∞` as `r → 0⁺` when `g_n f(t) ≠ 1`
  (`conformalSurf_scalarCurvature_abs_tendsto_nhdsGT_zero`).
* L386: `2 b` in the `T_2` equation is a carry-over typo for `2 g_n`, and the `(0, 1)` equation adds
  `f'(t) = 0` (`conformalSurfOn_einstein_iff`).
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle Complex CovariantDerivative Filter LinearMap Manifold MeasureTheory Metric Module Set
  TopologicalSpace
open scoped ContDiff Interval Manifold Matrix NNReal Real Topology

noncomputable section

/-! ### 1. Separable Laurent Z-Transformation on Conformal Building Blocks -/

/-- Contour Z-transformation of a separable conformal factor `f(t) g(z)` whose analytic radial
factor `zTransform c z` has bilateral geometric decay on `r₁ < ‖z‖ < r₂`: on any circle `|z| = s`
with `s ∈ (r₁, r₂)`, extracting the `n`-th Laurent mode yields `(f t : ℂ) * c n`. -/
theorem conformalSurface_laurent_zTransform {c : ℤ → ℂ} {r₁ r₂ s : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s) (hs₂ : s < r₂) (f : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    ((f t : ℂ) / (2 * Real.pi * I)) *
        (∮ z in C(0, s), zTransform c z * z ^ (-n - 1)) =
      (f t : ℂ) * c n := by
  have hinv := zTransform_inversion hr₁ hpos hneg hs₁ hs₂ n
  have hcongr : (∮ z in C(0, s), zTransform c z * z ^ (-n - 1)) =
      ∮ z in C(0, s), z ^ (-n - 1) • zTransform c z :=
    circleIntegral.integral_congr (hr₁.trans_lt hs₁).le fun z _ ↦ by
      simp [smul_eq_mul, mul_comm]
  rw [hcongr, div_eq_mul_inv, mul_assoc]
  simpa only [smul_eq_mul] using congrArg ((f t : ℂ) * ·) hinv

/-- Specialization of `conformalSurface_laurent_zTransform` to block index `n = ⌊t⌋` and real
Laurent coefficients `gCoeff : ℤ → ℝ`. -/
theorem conformalSurface_laurent_zTransform_floor {gCoeff : ℤ → ℝ} {r₁ r₂ s : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, |gCoeff k| ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, |gCoeff (-k)| ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s) (hs₂ : s < r₂) (f : ℝ → ℝ) (t : ℝ) :
    ((f t : ℂ) / (2 * Real.pi * I)) *
        (∮ z in C(0, s), zTransform (fun j ↦ (gCoeff j : ℂ)) z * z ^ (-⌊t⌋ - 1)) =
      ((f t * gCoeff ⌊t⌋ : ℝ) : ℂ) := by
  have hp : ∃ C₁ : ℝ, ∀ k : ℕ, ‖(gCoeff k : ℂ)‖ ≤ C₁ / r₂ ^ k := by
    simpa [Complex.norm_real] using hpos
  have hn : ∃ C₂ : ℝ, ∀ k : ℕ, ‖(gCoeff (-k) : ℂ)‖ ≤ C₂ * r₁ ^ k := by
    simpa [Complex.norm_real] using hneg
  simpa [Complex.ofReal_mul] using
    conformalSurface_laurent_zTransform hr₁ hp hn hs₁ hs₂ f t ⌊t⌋

/-- General `z₀`-centered Cauchy contour Z-transformation: for a Laurent series
`g(z) = ∑_{j ∈ ℤ} c_j (z - z₀)^j` (`zTransform c (z - z₀)`) with bilateral geometric decay on the
shifted annulus `r₁ < ‖z - z₀‖ < r₂`, integrating around `C(z₀, s)` (`s ∈ (r₁, r₂)`) against
`(z - z₀)^(-n - 1)` extracts `(f t : ℂ) * c n`. -/
theorem conformalSurface_laurent_centered_zTransform {c : ℤ → ℂ} {r₁ r₂ s : ℝ} (z₀ : ℂ)
    (hr₁ : 0 ≤ r₁) (hpos : ∃ C₁ : ℝ, ∀ k : ℕ, ‖c k‖ ≤ C₁ / r₂ ^ k)
    (hneg : ∃ C₂ : ℝ, ∀ k : ℕ, ‖c (-k)‖ ≤ C₂ * r₁ ^ k)
    (hs₁ : r₁ < s) (hs₂ : s < r₂) (f : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    ((f t : ℂ) / (2 * Real.pi * I)) *
        (∮ z in C(z₀, s), zTransform c (z - z₀) * (z - z₀) ^ (-n - 1)) =
      (f t : ℂ) * c n := by
  have hshift : (∮ z in C(z₀, s), zTransform c (z - z₀) * (z - z₀) ^ (-n - 1)) =
      ∮ w in C(0, s), zTransform c w * w ^ (-n - 1) := by
    simp only [circleIntegral, circleMap]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [add_sub_cancel_left]
  rw [hshift]
  exact conformalSurface_laurent_zTransform hr₁ hpos hneg hs₁ hs₂ f t n

/-! ### 2. Conformal Surface Lorentzian Metric on Canonical Coordinate Domains -/

/-- Canonical spherical coordinate chart domain `{x : Fin 4 → ℝ | 0 < x 1 ∧ x 2 ∈ (0, π)}`
representing `(t, r, θ, φ) ∈ ℝ × (0, ∞) × (0, π) × ℝ`. -/
@[expose] def conformalSurfDomain : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}
  is_open' := (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_Ioo.preimage (continuous_apply 2))

/-- Open time-slab spherical domain `(t₀, t₁) × (0, ∞) × (0, π) × ℝ`. -/
@[expose] def conformalSurfSlab (t₀ t₁ : ℝ) : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 0 ∈ Set.Ioo t₀ t₁ ∧ 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}
  is_open' := (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_Ioo.preimage (continuous_apply 2)))

/-- Membership characterization for `conformalSurfSlab`. -/
lemma mem_conformalSurfSlab_iff {t₀ t₁ : ℝ} {x : Fin 4 → ℝ} :
    x ∈ conformalSurfSlab t₀ t₁ ↔ x 0 ∈ Set.Ioo t₀ t₁ ∧ 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi :=
  Iff.rfl

/-- Diagonal metric coefficients `![-(f(t) g_n), f(t) g_n, r^2, r^2 sin^2 θ]` of the locally
embedded conformal surface metric `ds^2 = f(t) g_n (-dt^2 + dr^2) + r^2 dΩ^2`. -/
@[expose] def conformalSurfDiag (f : ℝ → ℝ) (gn : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(f (x 0) * gn), f (x 0) * gn, (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- `4 × 4` diagonal Gram matrix of the conformal surface metric at `x : Fin 4 → ℝ`. -/
@[expose] def conformalSurfMat (f : ℝ → ℝ) (gn : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (conformalSurfDiag f gn x)

/-- Zeroth diagonal entry `g_{00} = -f(t) g_n` of `conformalSurfDiag`. -/
@[simp] theorem conformalSurfDiag_zero (f : ℝ → ℝ) (gn : ℝ) (x : Fin 4 → ℝ) :
    conformalSurfDiag f gn x 0 = -(f (x 0) * gn) := rfl

/-- First diagonal entry `g_{11} = f(t) g_n` of `conformalSurfDiag`. -/
@[simp] theorem conformalSurfDiag_one (f : ℝ → ℝ) (gn : ℝ) (x : Fin 4 → ℝ) :
    conformalSurfDiag f gn x 1 = f (x 0) * gn := rfl

/-- Second diagonal entry `g_{22} = r²` of `conformalSurfDiag`. -/
@[simp] theorem conformalSurfDiag_two (f : ℝ → ℝ) (gn : ℝ) (x : Fin 4 → ℝ) :
    conformalSurfDiag f gn x 2 = (x 1) ^ 2 := rfl

/-- Third diagonal entry `g_{33} = r² sin² θ` of `conformalSurfDiag`. -/
@[simp] theorem conformalSurfDiag_three (f : ℝ → ℝ) (gn : ℝ) (x : Fin 4 → ℝ) :
    conformalSurfDiag f gn x 3 = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

/-- Entry formula for `conformalSurfMat`. -/
theorem conformalSurfMat_apply (f : ℝ → ℝ) (gn : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    conformalSurfMat f gn x i j = if i = j then conformalSurfDiag f gn x i else 0 :=
  Matrix.diagonal_apply (conformalSurfDiag f gn x) i j

/-- Smoothness of the `i`-th coordinate projection on `Fin 4 → ℝ`. -/
lemma contDiff_coord4 (i : Fin 4) : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff

private lemma contDiffOn_conformalSurfDiag (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ) (gn : ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ conformalSurfDiag f gn x i) U := by
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) U := (contDiff_coord4 1).contDiffOn
  have hx2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2) U := (contDiff_coord4 2).contDiffOn
  fin_cases i
  · exact (hf.mul contDiffOn_const).neg
  · exact hf.mul contDiffOn_const
  · exact hx1.pow 2
  · exact (hx1.pow 2).mul ((Real.contDiff_sin.contDiffOn.comp hx2 fun _ _ ↦ mem_univ _).pow 2)

private lemma conformalSurfDiag_ne_zero (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn : ℝ) (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) :
    ∀ x ∈ U, ∀ i : Fin 4, conformalSurfDiag f gn x i ≠ 0 := by
  intro x hx i
  have hr_pos := hr x hx; have hsin_pos := Real.sin_pos_of_mem_Ioo (hθ x hx)
  fin_cases i
  · exact (neg_lt_zero.mpr (hpos x hx)).ne
  · exact (hpos x hx).ne'
  · exact pow_ne_zero 2 hr_pos.ne'
  · exact mul_ne_zero (pow_ne_zero 2 hr_pos.ne') (pow_ne_zero 2 hsin_pos.ne')

/-- Conformal surface smooth nondegenerate metric on any open spherical domain `U`. -/
def conformalSurfMetricOn (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn : ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  coordMetric U (conformalSurfMat f gn)
    (fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [conformalSurfMat, Matrix.diagonal_apply_eq] using
          contDiffOn_conformalSurfDiag U f gn hf i
      · simpa [conformalSurfMat, Matrix.diagonal_apply_ne _ hij] using
          contDiffOn_const (c := (0 : ℝ)))
    (fun x _ ↦ by rw [conformalSurfMat]; exact Matrix.isSymm_diagonal _)
    (fun x hx ↦ by
      rw [conformalSurfMat, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        conformalSurfDiag_ne_zero U hr hθ f gn hpos x hx i)

/-- Conformal surface smooth nondegenerate metric on `conformalSurfDomain`. -/
def conformalSurfMetric (f : ℝ → ℝ) (gn : ℝ) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ t : ℝ, 0 < f t * gn) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ))
      (M := conformalSurfDomain) :=
  conformalSurfMetricOn conformalSurfDomain (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) f gn
    (hf.comp (contDiff_coord4 0)).contDiffOn (fun x _ ↦ hpos (x 0))

/-- Coordinate frame evaluation of `conformalSurfMetric`. -/
theorem conformalSurfMetric_coordFrameVec (f : ℝ → ℝ) (gn : ℝ) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ t : ℝ, 0 < f t * gn) (x : conformalSurfDomain) (i j : Fin 4) :
    conformalSurfMetric f gn hf hpos x (coordFrameVec conformalSurfDomain x i)
        (coordFrameVec conformalSurfDomain x j) = conformalSurfMat f gn x.1 i j :=
  coordMetric_coordFrameVec _ _ _ _ _ x i j

/-- Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`) of `conformalSurfMetricOn`. -/
theorem isLorentzianMetric_conformalSurfMetricOn (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn : ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) :
    TauCeti.Manifold.IsLorentzianMetric 3 (conformalSurfMetricOn U hr hθ f gn hf hpos) := by
  have hlor := isLorentzianMetric_coordDiagMetric U (conformalSurfDiag f gn)
    (contDiffOn_conformalSurfDiag U f gn hf) (fun x hx ↦ neg_lt_zero.mpr (hpos x hx))
    (fun x hx ↦ hpos x hx) (fun x hx ↦ sq_pos_of_pos (hr x hx))
    (fun x hx ↦ mul_pos (sq_pos_of_pos (hr x hx))
      (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo (hθ x hx))))
  dsimp only at hlor
  have heq : conformalSurfMetricOn U hr hθ f gn hf hpos = coordDiagMetric U
      (conformalSurfDiag f gn) (contDiffOn_conformalSurfDiag U f gn hf)
      (conformalSurfDiag_ne_zero U hr hθ f gn hpos) := by
    ext x u v; rw [conformalSurfMetricOn, coordDiagMetric_apply, coordMetric_apply]
    simp [conformalSurfMat, Fin.sum_univ_four]; ring
  exact heq ▸ hlor

/-- Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`) of `conformalSurfMetric`. -/
theorem isLorentzianMetric_conformalSurfMetric (f : ℝ → ℝ) (gn : ℝ) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ t : ℝ, 0 < f t * gn) :
    TauCeti.Manifold.IsLorentzianMetric 3 (conformalSurfMetric f gn hf hpos) :=
  isLorentzianMetric_conformalSurfMetricOn conformalSurfDomain (fun _ hx ↦ hx.1)
    (fun _ hx ↦ hx.2) f gn (hf.comp (contDiff_coord4 0)).contDiffOn (fun x _ ↦ hpos (x 0))

/-! ### 3. Barriola--Vilenkin Global Monopole Pullback Equivalence -/

/-- Diagonal coefficients `![-1, 1, (1 - Δ) r^2, (1 - Δ) r^2 sin^2 θ]` of the Barriola--Vilenkin
global monopole metric with solid-angle deficit parameter `Δ`. -/
def barriolaVilenkinDiag (Δ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-1, 1, (1 - Δ) * (x 1) ^ 2, (1 - Δ) * (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- Smooth Barriola--Vilenkin monopole metric on `conformalSurfDomain` (`0 < 1 - Δ`). -/
def barriolaVilenkinMetric (Δ : ℝ) (hΔ : 0 < 1 - Δ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ))
      (M := conformalSurfDomain) :=
  coordDiagMetric conformalSurfDomain (barriolaVilenkinDiag Δ)
    (fun i ↦ by
      have hx1 := (contDiff_coord4 1).contDiffOn (s := conformalSurfDomain)
      have hx2 := (contDiff_coord4 2).contDiffOn (s := conformalSurfDomain)
      fin_cases i
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact contDiffOn_const.mul (hx1.pow 2)
      · exact (contDiffOn_const.mul (hx1.pow 2)).mul
          ((Real.contDiff_sin.contDiffOn.comp hx2 fun _ _ ↦ mem_univ _).pow 2))
    (fun x hx i ↦ by
      fin_cases i
      · simp [barriolaVilenkinDiag]
      · simp [barriolaVilenkinDiag]
      · exact (mul_pos hΔ (sq_pos_of_pos hx.1)).ne'
      · exact (mul_pos (mul_pos hΔ (sq_pos_of_pos hx.1))
          (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hx.2))).ne')

private abbrev coordProj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

/-- Linear rescaling `(t, r, θ, φ) ↦ (√c · t, √c · r, θ, φ)` on `Fin 4 → ℝ`. -/
def barriolaVilenkinLinearMap (c : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi
    ![Real.sqrt c • coordProj4 0, Real.sqrt c • coordProj4 1, coordProj4 2, coordProj4 3]

/-- Explicit coordinate diffeomorphism `(t, r, θ, φ) ↦ (√c · t, √c · r, θ, φ)` preserving
`conformalSurfDomain` for `0 < c`. -/
def barriolaVilenkinMap (c : ℝ) (hc : 0 < c) (x : conformalSurfDomain) : conformalSurfDomain :=
  ⟨barriolaVilenkinLinearMap c x.1, by
    refine ⟨?_, by simpa [barriolaVilenkinLinearMap] using x.2.2⟩
    simp only [barriolaVilenkinLinearMap, ContinuousLinearMap.pi_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact mul_pos (Real.sqrt_pos_of_pos hc) x.2.1⟩

/-- Smoothness and invertibility of `barriolaVilenkinMap c hc` on `conformalSurfDomain`. -/
theorem contMDiff_barriolaVilenkinMap {c : ℝ} (hc : 0 < c) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (barriolaVilenkinMap c hc) ∧
      Function.LeftInverse (barriolaVilenkinMap c⁻¹ (inv_pos.mpr hc))
        (barriolaVilenkinMap c hc) ∧
      Function.RightInverse (barriolaVilenkinMap c⁻¹ (inv_pos.mpr hc))
        (barriolaVilenkinMap c hc) := by
  have hsmooth (a : ℝ) (ha : 0 < a) :
      ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (barriolaVilenkinMap a ha) := by
    rw [← ContMDiff.subtypeVal_comp_iff conformalSurfDomain]
    exact (barriolaVilenkinLinearMap a).contDiff.contMDiff.comp
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := conformalSurfDomain))
  have hinv (a : ℝ) (ha : 0 < a) (x : conformalSurfDomain) :
      barriolaVilenkinMap a⁻¹ (inv_pos.mpr ha) (barriolaVilenkinMap a ha x) = x := by
    ext i
    have hsq : (Real.sqrt a)⁻¹ * Real.sqrt a = 1 := inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr ha)
    fin_cases i <;> simp [barriolaVilenkinMap, barriolaVilenkinLinearMap, Real.sqrt_inv,
      ← mul_assoc, hsq]
  exact ⟨hsmooth c hc, hinv c hc, fun x ↦ by simpa [inv_inv] using hinv c⁻¹ (inv_pos.mpr hc) x⟩

/-- Intrinsic pullback of `barriolaVilenkinMetric Δ` with `1 - Δ = (f₀ * gn)⁻¹` along the tangent
map `mfderiv` of `barriolaVilenkinMap (f₀ * gn)` equals `conformalSurfMetric (fun _ ↦ f₀) gn`. -/
theorem barriolaVilenkin_pullback_eq {f₀ gn Δ : ℝ} (hpos : 0 < f₀ * gn)
    (hΔ_eq : 1 - Δ = (f₀ * gn)⁻¹) (x : conformalSurfDomain)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    let hΔ : 0 < 1 - Δ := hΔ_eq ▸ inv_pos.mpr hpos
    let Φ := barriolaVilenkinMap (f₀ * gn) hpos
    barriolaVilenkinMetric Δ hΔ (Φ x)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x u)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x v) =
      conformalSurfMetric (fun _ ↦ f₀) gn contDiff_const (fun _ ↦ hpos) x u v := by
  intro hΔ Φ
  let L := barriolaVilenkinLinearMap (f₀ * gn)
  have heval (w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) (Φ x)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x w) : Fin 4 → ℝ) =
        L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w) := by
    have h1 := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (I' := 𝓘(ℝ, Fin 4 → ℝ))
      (f := Φ) (A := (L : (Fin 4 → ℝ) → Fin 4 → ℝ)) (x := x) rfl w
    rw [h1, L.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
  dsimp only [barriolaVilenkinMetric, conformalSurfMetric, conformalSurfMetricOn]
  rw [coordDiagMetric_apply, coordMetric_apply, heval u, heval v]
  set u' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u
  set v' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v
  have hL (w : Fin 4 → ℝ) (i : Fin 4) :
      barriolaVilenkinLinearMap (f₀ * gn) w i =
        ![Real.sqrt (f₀ * gn) * w 0, Real.sqrt (f₀ * gn) * w 1, w 2, w 3] i := by
    fin_cases i <;> simp [barriolaVilenkinLinearMap]
  have hsq : Real.sqrt (f₀ * gn) * Real.sqrt (f₀ * gn) = f₀ * gn := Real.mul_self_sqrt hpos.le
  have h2 : (f₀ * gn)⁻¹ * (Real.sqrt (f₀ * gn) * x.1 1) ^ 2 = x.1 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  simp only [Fin.sum_univ_four, barriolaVilenkinDiag, conformalSurfMat, conformalSurfDiag, Φ, L,
    barriolaVilenkinMap, hΔ_eq, hL, Matrix.diagonal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, reduceIte]
  rw [h2]; norm_num; linear_combination (-u' 0 * v' 0 + u' 1 * v' 1) * hsq

/-- Exact pullback of `-dt̄^2 + dr̄^2 + (r̄ / (f(t) g_n))^2 dΩ^2` under the un-square-rooted
ansatz `dt̄ = f(t) g_n dt`, `r̄ = f(t) g_n r` (`dr̄ = f'(t) g_n r dt + f(t) g_n dr`), exhibiting
both the extra `f(t) g_n` factor when `f' = 0` and the `dt dr` cross term when `f' ≠ 0`. -/
theorem unrootedSurfaceAnsatz_pullback_eq {f : ℝ → ℝ} {gn t r θ : ℝ} (hfg : f t * gn ≠ 0)
    (u v : Fin 4 → ℝ) :
    let dtBar : (Fin 4 → ℝ) → ℝ := fun w ↦ f t * gn * w 0;
    let drBar : (Fin 4 → ℝ) → ℝ := fun w ↦ deriv f t * gn * r * w 0 + f t * gn * w 1;
    let rBar : ℝ := f t * gn * r;
    -(dtBar u * dtBar v) + drBar u * drBar v +
        (rBar / (f t * gn)) ^ 2 * (u 2 * v 2 + Real.sin θ ^ 2 * u 3 * v 3) =
      (f t * gn) * (-(f t * gn) * u 0 * v 0 + (f t * gn) * u 1 * v 1) +
        (deriv f t * gn * r) ^ 2 * u 0 * v 0 +
        (deriv f t * f t * gn ^ 2 * r) * (u 0 * v 1 + u 1 * v 0) +
        r ^ 2 * u 2 * v 2 + r ^ 2 * Real.sin θ ^ 2 * u 3 * v 3 := by
  intro dtBar drBar rBar
  have hr : rBar / (f t * gn) = r := mul_div_cancel_left₀ r hfg
  dsimp only [dtBar, drBar]; rw [hr]; ring

/-! ### 4. Intrinsic Scalar Curvature, Conservation Law, and Einstein Equations -/

/-- Coordinate Gram matrix `diag(-F, F, r^2, r^2 sin^2 θ)` of the conformal surface metric. -/
@[expose] def surfJetG (F r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-F, F, r ^ 2, r ^ 2 * Real.sin θ ^ 2]

/-- Entry formula for `surfJetG`. -/
theorem surfJetG_apply (F r θ : ℝ) (a b : Fin 4) :
    surfJetG F r θ a b =
      if a = b then ![-F, F, r ^ 2, r ^ 2 * Real.sin θ ^ 2] a else 0 :=
  Matrix.diagonal_apply _ a b

/-- Inverse coordinate Gram matrix `diag(-F⁻¹, F⁻¹, r⁻², (r^2 sin^2 θ)⁻¹)`. -/
@[expose] def surfJetInvG (F r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-F⁻¹, F⁻¹, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-- Entry formula for `surfJetInvG`. -/
theorem surfJetInvG_apply (F r θ : ℝ) (a b : Fin 4) :
    surfJetInvG F r θ a b =
      if a = b then ![-F⁻¹, F⁻¹, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹] a else 0 :=
  Matrix.diagonal_apply _ a b

private lemma inv_surfJetG {F r θ : ℝ} (hF : F ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    (surfJetG F r θ)⁻¹ = surfJetInvG F r θ := by
  refine Matrix.inv_eq_right_inv (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [surfJetG, surfJetInvG] <;> field_simp [hF, hr, hs]

private def surfJetD1 (dF r θ : ℝ) (k i j : Fin 4) : ℝ :=
  if k = 0 ∧ i = 0 ∧ j = 0 then -dF
  else if k = 0 ∧ i = 1 ∧ j = 1 then dF
  else if k = 1 ∧ i = 2 ∧ j = 2 then 2 * r
  else if k = 1 ∧ i = 3 ∧ j = 3 then 2 * r * Real.sin θ ^ 2
  else if k = 2 ∧ i = 3 ∧ j = 3 then 2 * r ^ 2 * Real.sin θ * Real.cos θ
  else 0

private def surfJetD2 (ddF r θ : ℝ) (m k i j : Fin 4) : ℝ :=
  if m = 0 ∧ k = 0 ∧ i = 0 ∧ j = 0 then -ddF
  else if m = 0 ∧ k = 0 ∧ i = 1 ∧ j = 1 then ddF
  else if m = 1 ∧ k = 1 ∧ i = 2 ∧ j = 2 then 2
  else if m = 1 ∧ k = 1 ∧ i = 3 ∧ j = 3 then 2 * Real.sin θ ^ 2
  else if ((m = 2 ∧ k = 1) ∨ (m = 1 ∧ k = 2)) ∧ i = 3 ∧ j = 3 then 4 * r * Real.sin θ * Real.cos θ
  else if m = 2 ∧ k = 2 ∧ i = 3 ∧ j = 3 then 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
  else 0

private lemma fderiv_comp_coord {k : Fin 4} {g : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (x k)) (m : Fin 4) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ g (y k)) x (Pi.single m 1) =
      if m = k then deriv g (x k) else 0 := by
  have hfd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g (y k)) (deriv g (x k) • coordProj4 k) x := by
    simpa [Function.comp_def] using hg.hasDerivAt.comp_hasFDerivAt x (coordProj4 k).hasFDerivAt
  rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]

private lemma fderiv_coord_mul {i j : Fin 4} {g h : ℝ → ℝ} {g' h' : ℝ} {x : Fin 4 → ℝ}
    (hg : HasDerivAt g g' (x i)) (hh : HasDerivAt h h' (x j)) (m : Fin 4) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ g (y i) * h (y j)) x (Pi.single m 1) =
      (if m = i then g' * h (x j) else 0) + (if m = j then g (x i) * h' else 0) := by
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g (y i)) (g' • coordProj4 i) x := by
    simpa [Function.comp_def] using hg.comp_hasFDerivAt x (coordProj4 i).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ h (y j)) (h' • coordProj4 j) x := by
    simpa [Function.comp_def] using hh.comp_hasFDerivAt x (coordProj4 j).hasFDerivAt
  have hm := DFunLike.congr_fun (h1.mul h2).fderiv (Pi.single m 1)
  change fderiv ℝ ((fun y : Fin 4 → ℝ ↦ g (y i)) * fun y ↦ h (y j)) x (Pi.single m 1) = _
  rw [hm]; simp [Pi.single_apply, eq_comm, add_comm, mul_comm]

private lemma matJetD1_conformalSurfMat {f : ℝ → ℝ} {gn : ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    matJetD1 (conformalSurfMat f gn) x = surfJetD1 (deriv f (x 0) * gn) (x 1) (x 2) := by
  ext k i j; rw [matJetD1_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag : (fun y : Fin 4 → ℝ ↦ conformalSurfMat f gn y i i) =
        fun y ↦ conformalSurfDiag f gn y i := by ext y; simp [conformalSurfMat]
    rw [hdiag]; fin_cases i
    · have hg : DifferentiableAt ℝ (fun t ↦ -(f t * gn)) (x 0) := (hf.mul_const gn).neg
      have hd : deriv (fun t ↦ -(f t * gn)) (x 0) = -(deriv f (x 0) * gn) :=
        (hf.hasDerivAt.mul_const gn).neg.deriv
      change fderiv ℝ (fun y : Fin 4 → ℝ ↦ -(f (y 0) * gn)) x (Pi.single k 1) = _
      rw [fderiv_comp_coord hg k, hd]; fin_cases k <;> simp [surfJetD1]
    · have hg : DifferentiableAt ℝ (fun t ↦ f t * gn) (x 0) := hf.mul_const gn
      change fderiv ℝ (fun y : Fin 4 → ℝ ↦ f (y 0) * gn) x (Pi.single k 1) = _
      rw [fderiv_comp_coord hg k, (hf.hasDerivAt.mul_const gn).deriv]
      fin_cases k <;> simp [surfJetD1]
    · have hg : DifferentiableAt ℝ (fun r : ℝ ↦ r ^ 2) (x 1) := differentiableAt_id.pow 2
      change fderiv ℝ (fun y : Fin 4 → ℝ ↦ (y 1) ^ 2) x (Pi.single k 1) = _
      rw [fderiv_comp_coord hg k, show deriv (fun r : ℝ ↦ r ^ 2) (x 1) = 2 * x 1 by simp]
      fin_cases k <;> simp [surfJetD1]
    · have hs1 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 2)
          (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
        convert (Real.hasDerivAt_sin (x 2)).pow 2 using 1; ring
      change fderiv ℝ (fun y : Fin 4 → ℝ ↦ (y 1) ^ 2 * Real.sin (y 2) ^ 2) x (Pi.single k 1) = _
      rw [fderiv_coord_mul (hasDerivAt_pow 2 (x 1)) hs1 k]; fin_cases k <;> simp [surfJetD1]; ring
  · have hzero : (fun y : Fin 4 → ℝ ↦ conformalSurfMat f gn y i j) = 0 := by
      ext y; simp [conformalSurfMat, Matrix.diagonal_apply_ne _ hij]
    rw [hzero, fderiv_zero]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp [surfJetD1]

private lemma contDiff_update4 (x : Fin 4 → ℝ) (k : Fin 4) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Function.update x k s) :=
  contDiff_pi.mpr fun i ↦ by
    by_cases hik : i = k
    · subst hik
      exact (funext fun s ↦ Function.update_self i s x :
        (fun s : ℝ ↦ Function.update x i s i) = id) ▸ contDiff_id
    · exact (funext fun s ↦ Function.update_of_ne hik s x :
        (fun s : ℝ ↦ Function.update x k s i) = fun _ ↦ x i) ▸ contDiff_const

private lemma contDiffAt_slice0 {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ f (y 0)) U) (x : U) :
    ContDiffAt ℝ ∞ f (x.1 0) := by
  have hx0 : Function.update x.1 0 (x.1 0) = x.1 := Function.update_eq_self 0 x.1
  have hmem : Function.update x.1 0 (x.1 0) ∈ (U : Set (Fin 4 → ℝ)) := hx0.symm ▸ x.2
  have hcomp := (hf.contDiffAt (U.isOpen.mem_nhds hmem)).comp (x.1 0)
    (contDiff_update4 x.1 0).contDiffAt
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)

private lemma matJetD2_conformalSurfMat {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ} {gn : ℝ} {x : U}
    (hf : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ f (y 0)) U) :
    matJetD2 (conformalSurfMat f gn) x.1 =
      surfJetD2 (deriv (deriv f) (x.1 0) * gn) (x.1 1) (x.1 2) := by
  have hf_at : ContDiffAt ℝ ∞ f (x.1 0) := contDiffAt_slice0 hf x
  have hdf_diff : DifferentiableAt ℝ (deriv f) (x.1 0) :=
    (hf_at.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  have hf_at1 : ContDiffAt ℝ (1 : ℕ) f (x.1 0) := hf_at.of_le (by simp)
  have hev_f : ∀ᶠ t in 𝓝 (x.1 0), DifferentiableAt ℝ f t :=
    (hf_at1.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt one_ne_zero
  have hev_d1 : ∀ᶠ y in 𝓝 x.1,
      matJetD1 (conformalSurfMat f gn) y = surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) :=
    ((continuous_apply 0).continuousAt.eventually hev_f).mono fun y hy ↦
      matJetD1_conformalSurfMat hy
  ext m k i j
  rw [matJetD2_apply]
  have hev_kij : (fun y ↦ fderiv ℝ (fun y' ↦ conformalSurfMat f gn y' i j) y (Pi.single k 1)) =ᶠ[
      𝓝 x.1] fun y ↦ surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) k i j :=
    hev_d1.mono fun y hy ↦ by
      simpa [matJetD1_apply] using congrFun (congrFun (congrFun hy k) i) j
  rw [hev_kij.fderiv_eq]
  by_cases hc0 : k = 0 ∧ i = 0 ∧ j = 0
  · rcases hc0 with ⟨rfl, rfl, rfl⟩
    have hg : DifferentiableAt ℝ (fun t ↦ -(deriv f t * gn)) (x.1 0) :=
      (hdf_diff.mul_const gn).neg
    have hd : deriv (fun t ↦ -(deriv f t * gn)) (x.1 0) = -(deriv (deriv f) (x.1 0) * gn) :=
      (hdf_diff.hasDerivAt.mul_const gn).neg.deriv
    have heq_fn : (fun y : Fin 4 → ℝ ↦ surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) 0 0 0) =
        fun y ↦ -(deriv f (y 0) * gn) := by ext y; simp [surfJetD1]
    rw [heq_fn, fderiv_comp_coord hg m, hd]; fin_cases m <;> simp [surfJetD2]
  by_cases hc1 : k = 0 ∧ i = 1 ∧ j = 1
  · rcases hc1 with ⟨rfl, rfl, rfl⟩
    have hg : DifferentiableAt ℝ (fun t ↦ deriv f t * gn) (x.1 0) := hdf_diff.mul_const gn
    have heq_fn : (fun y : Fin 4 → ℝ ↦ surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) 0 1 1) =
        fun y ↦ deriv f (y 0) * gn := by ext y; simp [surfJetD1]
    rw [heq_fn, fderiv_comp_coord hg m, (hdf_diff.hasDerivAt.mul_const gn).deriv]
    fin_cases m <;> simp [surfJetD2]
  by_cases hc2 : k = 1 ∧ i = 2 ∧ j = 2
  · rcases hc2 with ⟨rfl, rfl, rfl⟩
    have hg : DifferentiableAt ℝ (fun r : ℝ ↦ 2 * r) (x.1 1) := differentiableAt_id.const_mul 2
    have hd : deriv (fun r : ℝ ↦ 2 * r) (x.1 1) = 2 := by simp
    have heq_fn : (fun y : Fin 4 → ℝ ↦ surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) 1 2 2) =
        fun y ↦ 2 * y 1 := by ext y; simp [surfJetD1]
    rw [heq_fn, fderiv_comp_coord hg m, hd]; fin_cases m <;> simp [surfJetD2]
  by_cases hc3 : k = 1 ∧ i = 3 ∧ j = 3
  · rcases hc3 with ⟨rfl, rfl, rfl⟩
    have hr1 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 (x.1 1) := by
      simpa using (hasDerivAt_id (x.1 1)).const_mul 2
    have hs1 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 2)
        (2 * Real.sin (x.1 2) * Real.cos (x.1 2)) (x.1 2) := by
      convert (Real.hasDerivAt_sin (x.1 2)).pow 2 using 1; ring
    have heq_fn : (fun y : Fin 4 → ℝ ↦ surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) 1 3 3) =
        fun y ↦ (2 * y 1) * Real.sin (y 2) ^ 2 := by ext y; simp [surfJetD1]
    rw [heq_fn, fderiv_coord_mul hr1 hs1 m]; fin_cases m <;> simp [surfJetD2]; ring
  by_cases hc4 : k = 2 ∧ i = 3 ∧ j = 3
  · rcases hc4 with ⟨rfl, rfl, rfl⟩
    have hr1 : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (4 * x.1 1) (x.1 1) := by
      convert (hasDerivAt_pow 2 (x.1 1)).const_mul 2 using 1; ring
    have hs1 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ * Real.cos θ)
        (Real.cos (x.1 2) ^ 2 - Real.sin (x.1 2) ^ 2) (x.1 2) := by
      convert (Real.hasDerivAt_sin (x.1 2)).mul (Real.hasDerivAt_cos (x.1 2)) using 1; ring
    have heq_fn : (fun y : Fin 4 → ℝ ↦ surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) 2 3 3) =
        fun y ↦ (2 * (y 1) ^ 2) * (Real.sin (y 2) * Real.cos (y 2)) := by
      ext y; simp [surfJetD1]; ring
    rw [heq_fn, fderiv_coord_mul hr1 hs1 m]; fin_cases m <;> simp [surfJetD2]; ring
  have hz : (fun y : Fin 4 → ℝ ↦ surfJetD1 (deriv f (y 0) * gn) (y 1) (y 2) k i j) = 0 := by
    ext y; simp [surfJetD1, hc0, hc1, hc2, hc3, hc4]
  rw [hz, fderiv_zero]
  fin_cases m <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp at hc0 hc1 hc2 hc3 hc4 ⊢ <;> simp [surfJetD2]

private def surfGamma (F dF r θ : ℝ) (i j k : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 0) ∨
      (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 1) then dF / (2 * F)
  else if i = 2 ∧ j = 2 ∧ k = 1 then -r / F
  else if i = 3 ∧ j = 3 ∧ k = 1 then -r * Real.sin θ ^ 2 / F
  else if (i = 1 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 2) ∨
      (i = 1 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 1 ∧ k = 3) then 1 / r
  else if i = 3 ∧ j = 3 ∧ k = 2 then -Real.sin θ * Real.cos θ
  else if (i = 2 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 2 ∧ k = 3) then Real.cos θ / Real.sin θ
  else 0

private lemma christoffelOfJet_surfJet {F dF r θ : ℝ} (hF : F ≠ 0) (hr : r ≠ 0)
    (hs : Real.sin θ ≠ 0) (i j k : Fin 4) :
    TauCeti.Manifold.christoffelOfJet (surfJetG F r θ) (surfJetD1 dF r θ) i j k =
      surfGamma F dF r θ i j k := by
  rw [TauCeti.Manifold.christoffelOfJet_def, inv_surfJetG hF hr hs]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, surfJetInvG, surfJetD1, surfGamma]
  all_goals field_simp [hF, hr, hs]

private def surfChristoffelDeriv (F dF ddF r θ : ℝ) (m i j k : Fin 4) : ℝ :=
  if m = 0 ∧ ((i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 0) ∨
      (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 1)) then
    (F * ddF - dF ^ 2) / (2 * F ^ 2)
  else if m = 0 ∧ i = 2 ∧ j = 2 ∧ k = 1 then r * dF / F ^ 2
  else if m = 0 ∧ i = 3 ∧ j = 3 ∧ k = 1 then r * dF * Real.sin θ ^ 2 / F ^ 2
  else if m = 1 ∧ i = 2 ∧ j = 2 ∧ k = 1 then -1 / F
  else if m = 1 ∧ i = 3 ∧ j = 3 ∧ k = 1 then -(Real.sin θ ^ 2) / F
  else if m = 1 ∧ ((i = 1 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 2) ∨
      (i = 1 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 1 ∧ k = 3)) then -1 / r ^ 2
  else if m = 2 ∧ i = 3 ∧ j = 3 ∧ k = 1 then -2 * r * Real.sin θ * Real.cos θ / F
  else if m = 2 ∧ i = 3 ∧ j = 3 ∧ k = 2 then Real.sin θ ^ 2 - Real.cos θ ^ 2
  else if m = 2 ∧ ((i = 2 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 2 ∧ k = 3)) then -1 / Real.sin θ ^ 2
  else 0

private lemma christoffelDerivOfJet_surfJet {F dF ddF r θ : ℝ} (hF : F ≠ 0) (hr : r ≠ 0)
    (hs : Real.sin θ ≠ 0) (m i j k : Fin 4) :
    TauCeti.Manifold.christoffelDerivOfJet (surfJetG F r θ) (surfJetD1 dF r θ)
        (surfJetD2 ddF r θ) m i j k = surfChristoffelDeriv F dF ddF r θ m i j k := by
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [TauCeti.Manifold.christoffelDerivOfJet_def, inv_surfJetG hF hr hs]
  simp_rw [christoffelOfJet_surfJet hF hr hs]
  fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, surfJetInvG, surfJetD1, surfJetD2, surfGamma, surfChristoffelDeriv,
      hr, hs]
  all_goals field_simp [hF, hr, hs]
  all_goals try simp only [hcs]
  all_goals ring

private def surfRicci (F dF ddF r θ : ℝ) (j k : Fin 4) : ℝ :=
  if j = 0 ∧ k = 0 then -(F * ddF - dF ^ 2) / (2 * F ^ 2)
  else if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then dF / (r * F)
  else if j = 1 ∧ k = 1 then (F * ddF - dF ^ 2) / (2 * F ^ 2)
  else if j = 2 ∧ k = 2 then 1 - 1 / F
  else if j = 3 ∧ k = 3 then Real.sin θ ^ 2 * (1 - 1 / F)
  else 0

private lemma ricciOfJet_surfJet {F dF ddF r θ : ℝ} (hF : F ≠ 0) (hr : r ≠ 0)
    (hs : Real.sin θ ≠ 0) (j k : Fin 4) :
    (∑ i : Fin 4, TauCeti.Manifold.riemannOfJet (surfJetG F r θ) (surfJetD1 dF r θ)
        (surfJetD2 ddF r θ) i j k i) = surfRicci F dF ddF r θ j k := by
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  simp only [TauCeti.Manifold.riemannOfJet_def, christoffelDerivOfJet_surfJet hF hr hs,
    christoffelOfJet_surfJet hF hr hs]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, surfChristoffelDeriv, surfGamma, surfRicci]
  all_goals field_simp [hF, hr, hs]
  all_goals try simp only [hcs]
  all_goals ring

private lemma scalarCurvatureOfJet_surfJet {f d1f d2f gn r θ : ℝ} (hf : f ≠ 0) (hgn : gn ≠ 0)
    (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    TauCeti.Manifold.scalarCurvatureOfJet (surfJetG (f * gn) r θ) (surfJetD1 (d1f * gn) r θ)
        (surfJetD2 (d2f * gn) r θ) =
      (2 * gn * f ^ 3 - r ^ 2 * d1f ^ 2 + r ^ 2 * f * d2f - 2 * f ^ 2) /
        (gn * r ^ 2 * f ^ 3) := by
  have hF : f * gn ≠ 0 := mul_ne_zero hf hgn
  rw [TauCeti.Manifold.scalarCurvatureOfJet_def]
  simp_rw [ricciOfJet_surfJet hF hr hs, inv_surfJetG hF hr hs]
  simp [Fin.sum_univ_four, surfJetInvG, surfRicci]; field_simp [hf, hgn, hr, hs]; ring

/-- Intrinsic scalar curvature of `conformalSurfMetricOn` on any open spherical domain `U`. -/
theorem conformalSurfOn_scalarCurvature (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn : ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) (x : U) :
    let g := conformalSurfMetricOn U hr hθ f gn hf hpos
    @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
        _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) U _ _ _ _ g g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x =
      (2 * gn * f (x.1 0) ^ 3 - (x.1 1) ^ 2 * deriv f (x.1 0) ^ 2 +
          (x.1 1) ^ 2 * f (x.1 0) * deriv (deriv f) (x.1 0) - 2 * f (x.1 0) ^ 2) /
        (gn * (x.1 1) ^ 2 * f (x.1 0) ^ 3) := by
  intro g
  have hfg_pos : 0 < f (x.1 0) * gn := hpos x.1 x.2
  have hf_diff : DifferentiableAt ℝ f (x.1 0) :=
    (contDiffAt_slice0 hf x).differentiableAt (by simp)
  have hmat : conformalSurfMat f gn x.1 = surfJetG (f (x.1 0) * gn) (x.1 1) (x.1 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conformalSurfMat, conformalSurfDiag, surfJetG]
  dsimp only [g, conformalSurfMetricOn]
  rw [scalarCurvature_coordMetric_eq, hmat, matJetD1_conformalSurfMat hf_diff,
    matJetD2_conformalSurfMat hf, scalarCurvatureOfJet_surfJet (left_ne_zero_of_mul hfg_pos.ne')
      (right_ne_zero_of_mul hfg_pos.ne') (hr x.1 x.2).ne'
      (Real.sin_pos_of_mem_Ioo (hθ x.1 x.2)).ne']

/-- Intrinsic scalar curvature of `conformalSurfMetric` on `conformalSurfDomain`. -/
theorem conformalSurf_scalarCurvature (f : ℝ → ℝ) (gn : ℝ) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ t : ℝ, 0 < f t * gn) (x : conformalSurfDomain) :
    let g := conformalSurfMetric f gn hf hpos
    @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
        _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) conformalSurfDomain _ _ _ _ g g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x =
      (2 * gn * f (x.1 0) ^ 3 - (x.1 1) ^ 2 * deriv f (x.1 0) ^ 2 +
          (x.1 1) ^ 2 * f (x.1 0) * deriv (deriv f) (x.1 0) - 2 * f (x.1 0) ^ 2) /
        (gn * (x.1 1) ^ 2 * f (x.1 0) ^ 3) :=
  conformalSurfOn_scalarCurvature conformalSurfDomain (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) f gn
    (hf.comp (contDiff_coord4 0)).contDiffOn (fun y _ ↦ hpos (y 0)) x

/-- When `f ≡ gn⁻¹` (`gn ≠ 0`), the conformal surface metric reduces to flat Minkowski spacetime
in spherical coordinates and its intrinsic scalar curvature vanishes identically. -/
theorem conformalSurf_scalarCurvature_minkowski {gn : ℝ} (hgn : gn ≠ 0)
    (x : conformalSurfDomain) :
    let hpos : ∀ _ : ℝ, 0 < gn⁻¹ * gn := fun _ ↦ by rw [inv_mul_cancel₀ hgn]; exact zero_lt_one
    let g := conformalSurfMetric (fun _ ↦ gn⁻¹) gn contDiff_const hpos
    @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
        _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) conformalSurfDomain _ _ _ _ g g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x =
      0 := by
  intro hpos g
  have hr_ne : x.1 1 ≠ 0 := x.2.1.ne'
  have hd1 : deriv (fun _ : ℝ ↦ gn⁻¹) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  rw [conformalSurf_scalarCurvature]; simp only [hd1, deriv_const]; field_simp [hgn, hr_ne]; ring

/-- Radial `r → ∞` asymptotic limit of the conformal surface scalar curvature at fixed time `t`:
`R(t, r) → (f(t) f''(t) - f'(t)^2) / (g_n f(t)^3)`. -/
theorem conformalSurf_scalarCurvature_tendsto_atTop {f : ℝ → ℝ} {gn t : ℝ}
    (hf : f t ≠ 0) (hgn : gn ≠ 0) :
    Tendsto (fun r : ℝ ↦
        (2 * gn * f t ^ 3 - r ^ 2 * deriv f t ^ 2 +
            r ^ 2 * f t * deriv (deriv f) t - 2 * f t ^ 2) /
          (gn * r ^ 2 * f t ^ 3))
      atTop (𝓝 ((f t * deriv (deriv f) t - deriv f t ^ 2) / (gn * f t ^ 3))) := by
  have hlim : Tendsto (fun r : ℝ ↦
      (f t * deriv (deriv f) t - deriv f t ^ 2) / (gn * f t ^ 3) +
        (2 * (gn * f t - 1) / (gn * f t)) * (r ^ 2)⁻¹)
      atTop (𝓝 ((f t * deriv (deriv f) t - deriv f t ^ 2) / (gn * f t ^ 3))) := by
    have hpow : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
    simpa using tendsto_const_nhds.add (hpow.const_mul (2 * (gn * f t - 1) / (gn * f t)))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  field_simp [hf, hgn, hr.ne']; ring

/-- When `f'(t) = 0` and `f''(t) = 0` (in particular for any constant `f`), the conformal surface
scalar curvature vanishes as `r → ∞`. -/
theorem conformalSurf_scalarCurvature_tendsto_zero {f : ℝ → ℝ} {gn t : ℝ}
    (hf : f t ≠ 0) (hgn : gn ≠ 0) (hd1 : deriv f t = 0) (hd2 : deriv (deriv f) t = 0) :
    Tendsto (fun r : ℝ ↦
        (2 * gn * f t ^ 3 - r ^ 2 * deriv f t ^ 2 +
            r ^ 2 * f t * deriv (deriv f) t - 2 * f t ^ 2) /
          (gn * r ^ 2 * f t ^ 3))
      atTop (𝓝 0) := by
  simpa [hd1, hd2] using conformalSurf_scalarCurvature_tendsto_atTop (f := f) (t := t) hf hgn

/-- Radial `r → 0⁺` curvature singularity: whenever `g_n f(t) ≠ 1` (i.e. away from the flat
Minkowski value `f(t) = g_n⁻¹`), `|R(t, r)| → +∞` as `r → 0⁺`. -/
theorem conformalSurf_scalarCurvature_abs_tendsto_nhdsGT_zero {f : ℝ → ℝ} {gn t : ℝ}
    (hf : f t ≠ 0) (hgn : gn ≠ 0) (hnot1 : gn * f t ≠ 1) :
    Tendsto (fun r : ℝ ↦
        |(2 * gn * f t ^ 3 - r ^ 2 * deriv f t ^ 2 +
            r ^ 2 * f t * deriv (deriv f) t - 2 * f t ^ 2) /
          (gn * r ^ 2 * f t ^ 3)|)
      (𝓝[>] 0) atTop := by
  let A : ℝ := (f t * deriv (deriv f) t - deriv f t ^ 2) / (gn * f t ^ 3)
  let B : ℝ := 2 * (gn * f t - 1) / (gn * f t)
  have hB : 0 < |B| := abs_pos.mpr <| div_ne_zero
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hnot1)) (mul_ne_zero hgn hf)
  have hinv : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ sq_pos_of_pos hr⟩
    exact tendsto_inv_nhdsGT_zero.comp hsq
  have hlin : Tendsto (fun r : ℝ ↦ |B| * (r ^ 2)⁻¹ - |A|) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop hB hinv).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hsplit : (2 * gn * f t ^ 3 - r ^ 2 * deriv f t ^ 2 +
        r ^ 2 * f t * deriv (deriv f) t - 2 * f t ^ 2) / (gn * r ^ 2 * f t ^ 3) =
      B * (r ^ 2)⁻¹ + A := by
    dsimp only [A, B]; field_simp [hf, hgn, hr.ne']; ring
  rw [hsplit]
  have hpos : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg r)
  have htri := abs_sub_abs_le_abs_sub (B * (r ^ 2)⁻¹) (-A)
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg hpos] at htri
  exact htri

private def einsteinMixedSurfJet (f d1f d2f gn r : ℝ) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then (1 - gn * f) / (gn * f * r ^ 2)
  else if i = 0 ∧ j = 1 then -d1f / (r * gn * f ^ 2)
  else if i = 1 ∧ j = 0 then d1f / (r * gn * f ^ 2)
  else if i = 1 ∧ j = 1 then (1 - gn * f) / (gn * f * r ^ 2)
  else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then (d1f ^ 2 - f * d2f) / (2 * gn * f ^ 3)
  else 0

private lemma einsteinMixedOfJet_surfJet {f d1f d2f gn r θ : ℝ} (hf : f ≠ 0) (hgn : gn ≠ 0)
    (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (i j : Fin 4) :
    einsteinMixedOfJet (surfJetG (f * gn) r θ) (surfJetD1 (d1f * gn) r θ)
        (surfJetD2 (d2f * gn) r θ) i j =
      einsteinMixedSurfJet f d1f d2f gn r i j := by
  have hF : f * gn ≠ 0 := mul_ne_zero hf hgn
  rw [einsteinMixedOfJet_apply, scalarCurvatureOfJet_surfJet hf hgn hr hs]
  simp_rw [ricciOfJet_surfJet hF hr hs, inv_surfJetG hF hr hs]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, surfJetInvG, surfRicci, einsteinMixedSurfJet]
  all_goals field_simp [hf, hgn, hr, hs]
  all_goals ring

/-- Diagonal `(0, 2)` stress-energy tensor components `T_{μν} = g_{μα} T^α_ν` associated to
`T^μ_ν = diag(-T₀(t, r), T₁(t, r), T₂(t, r), T₂(t, r))`. -/
def surfStressDiag (f : ℝ → ℝ) (gn : ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![f (x 0) * gn * T0 (x 0) (x 1), f (x 0) * gn * T1 (x 0) (x 1),
    (x 1) ^ 2 * T2 (x 0) (x 1), (x 1) ^ 2 * Real.sin (x 2) ^ 2 * T2 (x 0) (x 1)]

/-- `4 × 4` diagonal matrix of the lowered stress-energy tensor `T_{μν}`. -/
def surfStressMat (f : ℝ → ℝ) (gn : ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (surfStressDiag f gn T0 T1 T2 x)

private lemma contDiffOn_surfStressMat (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ) (gn : ℝ)
    (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hT0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T0 (x 0) (x 1)) U)
    (hT1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T1 (x 0) (x 1)) U)
    (hT2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T2 (x 0) (x 1)) U)
    (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ surfStressMat f gn T0 T1 T2 x i j) U := by
  by_cases hij : i = j
  · subst hij
    have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) U := (contDiff_coord4 1).contDiffOn
    have hx2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2) U := (contDiff_coord4 2).contDiffOn
    have hdiag : (fun x : Fin 4 → ℝ ↦ surfStressMat f gn T0 T1 T2 x i i) =
        fun x ↦ surfStressDiag f gn T0 T1 T2 x i := by ext x; simp [surfStressMat]
    rw [hdiag]; fin_cases i
    · exact (hf.mul contDiffOn_const).mul hT0
    · exact (hf.mul contDiffOn_const).mul hT1
    · exact (hx1.pow 2).mul hT2
    · exact ((hx1.pow 2).mul
        ((Real.contDiff_sin.contDiffOn.comp hx2 fun _ _ ↦ mem_univ _).pow 2)).mul hT2
  · simpa [surfStressMat, Matrix.diagonal_apply_ne _ hij] using contDiffOn_const (c := (0 : ℝ))

/-- Smooth `(0, 2)` stress-energy tensor field `T_{μν}` on `U`. -/
def surfStressBilinOn (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ) (gn : ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hT0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T0 (x 0) (x 1)) U)
    (hT1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T1 (x 0) (x 1)) U)
    (hT2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T2 (x 0) (x 1)) U) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ);
      ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      fun x : U ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ⟯ :=
  coordBilin4 U (surfStressMat f gn T0 T1 T2)
    (contDiffOn_surfStressMat U f gn T0 T1 T2 hf hT0 hT1 hT2)

/-- Mixed `(1, 1)` stress-energy operator `T^μ_ν = diag(-T₀, T₁, T₂, T₂)` on `T_x U`. -/
def surfStressOp (T0 T1 T2 : ℝ → ℝ → ℝ) (U : Opens (Fin 4 → ℝ)) (x : U) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (coordBasis U x).constr ℝ fun j ↦
    (![-T0 (x.1 0) (x.1 1), T1 (x.1 0) (x.1 1), T2 (x.1 0) (x.1 1), T2 (x.1 0) (x.1 1)] j) •
      coordBasis U x j

/-- Coordinate-basis matrix entries of `surfStressOp T0 T1 T2 U x` in `(∂_t, ∂_r, ∂_θ, ∂_φ)`. -/
theorem coordBasis_repr_surfStressOp (T0 T1 T2 : ℝ → ℝ → ℝ) (U : Opens (Fin 4 → ℝ))
    (x : U) (i j : Fin 4) :
    (coordBasis U x).repr (surfStressOp T0 T1 T2 U x (coordFrameVec U x j)) i =
      if i = j then
        ![-T0 (x.1 0) (x.1 1), T1 (x.1 0) (x.1 1), T2 (x.1 0) (x.1 1), T2 (x.1 0) (x.1 1)] j
      else 0 := by
  rw [← coordBasis_apply U x j, surfStressOp, Module.Basis.constr_basis, map_smul,
    Finsupp.coe_smul, Pi.smul_apply, (coordBasis U x).repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma matJetD1_surfStressMat_off {f : ℝ → ℝ} {gn : ℝ} {T0 T1 T2 : ℝ → ℝ → ℝ}
    {x : Fin 4 → ℝ} {l i k : Fin 4} (hik : i ≠ k) :
    matJetD1 (surfStressMat f gn T0 T1 T2) x l i k = 0 := by
  rw [matJetD1_apply]
  have hzero : (fun y : Fin 4 → ℝ ↦ surfStressMat f gn T0 T1 T2 y i k) = 0 := by
    ext y; simp [surfStressMat, Matrix.diagonal_apply_ne _ hik]
  simp [hzero]

private lemma differentiableAt_slice_update {U : Opens (Fin 4 → ℝ)} {G : (Fin 4 → ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (x : U) (k : Fin 4) :
    DifferentiableAt ℝ (fun s : ℝ ↦ G (Function.update x.1 k s)) (x.1 k) := by
  have hxk : Function.update x.1 k (x.1 k) = x.1 := Function.update_eq_self k x.1
  exact ((hG.contDiffAt (hxk.symm ▸ U.isOpen.mem_nhds x.2)).comp (x.1 k)
    (contDiff_update4 x.1 k).contDiffAt).differentiableAt (by simp)

private lemma fderiv_single_eq_deriv_update {E : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (k : Fin 4)
    (hE : DifferentiableAt ℝ E x) :
    fderiv ℝ E x (Pi.single k 1) = deriv (fun s : ℝ ↦ E (Function.update x k s)) (x k) := by
  have hins : HasDerivAt (fun s ↦ Function.update x k s) (Pi.single k 1) (x k) := by
    rw [hasDerivAt_pi]; intro i
    by_cases hik : i = k
    · subst hik
      simpa [Pi.single_eq_same] using (hasDerivAt_id (x i)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ Function.update_self i s x)
    · simpa [hik, Pi.single_eq_of_ne hik] using hasDerivAt_const (x k) (x i)
  have hxk : Function.update x k (x k) = x := Function.update_eq_self k x
  have hE' : HasFDerivAt E (fderiv ℝ E x) (Function.update x k (x k)) := hxk.symm ▸ hE.hasFDerivAt
  simpa [Function.comp_def] using (hE'.comp_hasDerivAt (x k) hins).deriv.symm

private lemma matJetD1_surfStressMat_diag {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ} {gn : ℝ}
    {T0 T1 T2 : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ f (y 0)) U)
    (hT0 : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ T0 (y 0) (y 1)) U)
    (hT1 : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ T1 (y 0) (y 1)) U)
    (hT2 : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ T2 (y 0) (y 1)) U)
    (x : U) (k : Fin 4) :
    matJetD1 (surfStressMat f gn T0 T1 T2) x.1 k k k =
      ![(deriv f (x.1 0) * T0 (x.1 0) (x.1 1) +
            f (x.1 0) * deriv (fun s ↦ T0 s (x.1 1)) (x.1 0)) * gn,
        f (x.1 0) * gn * deriv (fun s ↦ T1 (x.1 0) s) (x.1 1), 0, 0] k := by
  rw [matJetD1_apply]
  have hdiff_mat := contDiffOn_surfStressMat U f gn T0 T1 T2 hf hT0 hT1 hT2 k k
  have hdiff_at : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ surfStressMat f gn T0 T1 T2 y k k) x.1 :=
    (hdiff_mat.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  rw [fderiv_single_eq_deriv_update k hdiff_at]
  have hdiag : (fun s : ℝ ↦ surfStressMat f gn T0 T1 T2 (Function.update x.1 k s) k k) =
      fun s ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 k s) k := by
    ext s; simp [surfStressMat]
  rw [hdiag]; fin_cases k
  · have hline_eq : (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 0 s) 0) =
        fun s ↦ (f s * gn) * T0 s (x.1 1) := by ext s; simp [surfStressDiag]
    have hf_diff : DifferentiableAt ℝ f (x.1 0) :=
      (contDiffAt_slice0 hf x).differentiableAt (by simp)
    have hT0_diff : DifferentiableAt ℝ (fun s ↦ T0 s (x.1 1)) (x.1 0) := by
      simpa using differentiableAt_slice_update hT0 x 0
    have hd : HasDerivAt (fun s ↦ (f s * gn) * T0 s (x.1 1))
        ((deriv f (x.1 0) * gn) * T0 (x.1 0) (x.1 1) +
          (f (x.1 0) * gn) * deriv (fun s ↦ T0 s (x.1 1)) (x.1 0)) (x.1 0) :=
      (hf_diff.hasDerivAt.mul_const gn).mul hT0_diff.hasDerivAt
    change deriv (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 0 s) 0) (x.1 0) = _
    rw [hline_eq, hd.deriv]; simp; ring
  · have hline_eq : (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 1 s) 1) =
        fun s ↦ (f (x.1 0) * gn) * T1 (x.1 0) s := by ext s; simp [surfStressDiag]
    have hT1_diff : DifferentiableAt ℝ (fun s ↦ T1 (x.1 0) s) (x.1 1) := by
      simpa using differentiableAt_slice_update hT1 x 1
    change deriv (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 1 s) 1) (x.1 1) = _
    rw [hline_eq, (hT1_diff.hasDerivAt.const_mul (f (x.1 0) * gn)).deriv]; simp
  · have hline_eq : (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 2 s) 2) =
        fun _ ↦ (x.1 1) ^ 2 * T2 (x.1 0) (x.1 1) := by ext s; simp [surfStressDiag]
    change deriv (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 2 s) 2) (x.1 2) = _
    rw [hline_eq, deriv_const]; simp
  · have hline_eq : (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 3 s) 3) =
        fun _ ↦ (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2 * T2 (x.1 0) (x.1 1) := by
      ext s; simp [surfStressDiag]
    change deriv (fun s : ℝ ↦ surfStressDiag f gn T0 T1 T2 (Function.update x.1 3 s) 3) (x.1 3) = _
    rw [hline_eq, deriv_const]; simp

/-- **Covariant conservation law**: exact components of `g.divBilin` for `surfStressBilinOn`
against `conformalSurfMetricOn`: `k = 0` gives `-(2 f(t) ∂_t T₀ + (T₀ + T₁) f'(t)) / (2 f(t))`,
`k = 1` gives `(r ∂_r T₁ + 2 T₁ - 2 T₂) / r`, and `k = 2, 3` give `0`. -/
theorem conformalSurfOn_divBilin_eq (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn : ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hT0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T0 (x 0) (x 1)) U)
    (hT1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T1 (x 0) (x 1)) U)
    (hT2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T2 (x 0) (x 1)) U)
    (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) (x : U) (k : Fin 4) :
    let g := conformalSurfMetricOn U hr hθ f gn hf hpos
    let T := surfStressBilinOn U f gn T0 T1 T2 hf hT0 hT1 hT2
    g.divBilin g.leviCivitaConnection T x (coordFrameVec U x k) =
      ![-(2 * f (x.1 0) * deriv (fun s ↦ T0 s (x.1 1)) (x.1 0) +
            (T0 (x.1 0) (x.1 1) + T1 (x.1 0) (x.1 1)) * deriv f (x.1 0)) /
          (2 * f (x.1 0)),
        (x.1 1 * deriv (fun s ↦ T1 (x.1 0) s) (x.1 1) +
            2 * T1 (x.1 0) (x.1 1) - 2 * T2 (x.1 0) (x.1 1)) / (x.1 1),
        0, 0] k := by
  intro g T
  have hfg_pos : 0 < f (x.1 0) * gn := hpos x.1 x.2
  have hf_ne : f (x.1 0) ≠ 0 := left_ne_zero_of_mul hfg_pos.ne'
  have hgn_ne : gn ≠ 0 := right_ne_zero_of_mul hfg_pos.ne'
  have hF_ne : f (x.1 0) * gn ≠ 0 := hfg_pos.ne'
  have hr_ne : x.1 1 ≠ 0 := (hr x.1 x.2).ne'
  have hs_ne : Real.sin (x.1 2) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hθ x.1 x.2)).ne'
  have hf_diff : DifferentiableAt ℝ f (x.1 0) :=
    (contDiffAt_slice0 hf x).differentiableAt (by simp)
  have hmat : conformalSurfMat f gn x.1 = surfJetG (f (x.1 0) * gn) (x.1 1) (x.1 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conformalSurfMat, conformalSurfDiag, surfJetG]
  dsimp only [g, T, conformalSurfMetricOn, surfStressBilinOn]
  rw [divBilin_coordMetric_eq, coordDivOfJet_apply, hmat, inv_surfJetG hF_ne hr_ne hs_ne,
    matJetD1_conformalSurfMat hf_diff]
  simp_rw [christoffelOfJet_surfJet hF_ne hr_ne hs_ne]
  let body (l i : Fin 4) : ℝ :=
    matJetD1 (surfStressMat f gn T0 T1 T2) x.1 l i k -
      (∑ m : Fin 4, surfGamma (f (x.1 0) * gn) (deriv f (x.1 0) * gn) (x.1 1) (x.1 2) l i m *
        surfStressMat f gn T0 T1 T2 x.1 m k) -
      (∑ m : Fin 4, surfGamma (f (x.1 0) * gn) (deriv f (x.1 0) * gn) (x.1 1) (x.1 2) l k m *
        surfStressMat f gn T0 T1 T2 x.1 i m)
  have hsum : (∑ i : Fin 4, ∑ l : Fin 4,
      surfJetInvG (f (x.1 0) * gn) (x.1 1) (x.1 2) i l * body l i) =
      ∑ i : Fin 4, surfJetInvG (f (x.1 0) * gn) (x.1 1) (x.1 2) i i * body i i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
      (fun l _ hli ↦ by rw [surfJetInvG, Matrix.diagonal_apply_ne _ hli.symm, zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
  rw [hsum, Fin.sum_univ_four]; dsimp only [body]
  have hd (i : Fin 4) := matJetD1_surfStressMat_diag (gn := gn) hf hT0 hT1 hT2 x i
  have hdoff (i m : Fin 4) (him : i ≠ m) :
      matJetD1 (surfStressMat f gn T0 T1 T2) x.1 i i m = 0 := matJetD1_surfStressMat_off him
  fin_cases k
  · simp only [Fin.zero_eta, hd 0, hdoff 1 0 (by decide), hdoff 2 0 (by decide),
      hdoff 3 0 (by decide)]
    simp [Fin.sum_univ_four, surfJetInvG, surfGamma, surfStressMat, surfStressDiag]
    field_simp [hf_ne, hgn_ne, hr_ne, hs_ne]; ring
  · simp only [Fin.mk_one, hdoff 0 1 (by decide), hd 1, hdoff 2 1 (by decide),
      hdoff 3 1 (by decide)]
    simp [Fin.sum_univ_four, surfJetInvG, surfGamma, surfStressMat, surfStressDiag]
    field_simp [hf_ne, hgn_ne, hr_ne, hs_ne]; ring
  · simp only [Fin.reduceFinMk, hdoff 0 2 (by decide), hdoff 1 2 (by decide), hd 2,
      hdoff 3 2 (by decide)]
    simp [Fin.sum_univ_four, surfJetInvG, surfGamma, surfStressMat, surfStressDiag, hr_ne, hs_ne]
    field_simp [hs_ne]; ring
  · simp only [Fin.reduceFinMk, hdoff 0 3 (by decide), hdoff 1 3 (by decide),
      hdoff 2 3 (by decide), hd 3]
    simp [Fin.sum_univ_four, surfJetInvG, surfGamma, surfStressMat, surfStressDiag]

private lemma conformalSurfOn_einsteinOp_comp (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn : ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) (x : U) (i j : Fin 4) :
    let g := conformalSurfMetricOn U hr hθ f gn hf hpos
    let t := x.1 0
    (coordBasis U x).repr (einsteinOp g x (coordFrameVec U x j)) i =
      einsteinMixedSurfJet (f t) (deriv f t) (deriv (deriv f) t) gn (x.1 1) i j := by
  intro g t
  have hfg_pos : 0 < f t * gn := hpos x.1 x.2
  have hf_ne : f t ≠ 0 := left_ne_zero_of_mul hfg_pos.ne'
  have hgn_ne : gn ≠ 0 := right_ne_zero_of_mul hfg_pos.ne'
  have hr_ne : x.1 1 ≠ 0 := (hr x.1 x.2).ne'
  have hs_ne : Real.sin (x.1 2) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hθ x.1 x.2)).ne'
  have hf_diff : DifferentiableAt ℝ f t := (contDiffAt_slice0 hf x).differentiableAt (by simp)
  have hmat : conformalSurfMat f gn x.1 = surfJetG (f t * gn) (x.1 1) (x.1 2) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [conformalSurfMat, conformalSurfDiag, surfJetG, t]
  dsimp only [g, conformalSurfMetricOn]
  rw [einsteinOp_coordMetric_eq, hmat, matJetD1_conformalSurfMat hf_diff,
    matJetD2_conformalSurfMat hf, einsteinMixedOfJet_surfJet hf_ne hgn_ne hr_ne hs_ne]

/-- The `(2, 2)` mixed Einstein component `(einsteinOp g)^2_2` equals
`((f'(t))^2 - f(t) f''(t)) / (2 g_n f(t)^3)` even when `f'(t) ≠ 0`. -/
theorem conformalSurfOn_einsteinOp_22 (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn : ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) (x : U) :
    let g := conformalSurfMetricOn U hr hθ f gn hf hpos
    let t := x.1 0
    (coordBasis U x).repr (einsteinOp g x (coordFrameVec U x 2)) 2 =
      (deriv f t ^ 2 - f t * deriv (deriv f) t) / (2 * gn * f t ^ 3) := by
  simpa [einsteinMixedSurfJet] using conformalSurfOn_einsteinOp_comp U hr hθ f gn hf hpos x 2 2

/-- **Mixed Einstein field equations**: `einsteinOp g x = κ • surfStressOp T0 T1 T2 U x` holds if
and only if the three diagonal Einstein equations (with `b → g_n` corrected in the `T₂` equation)
and the off-diagonal `(0, 1)` constraint `f'(t) = 0` hold. -/
theorem conformalSurfOn_einstein_iff (U : Opens (Fin 4 → ℝ))
    (hr : ∀ x ∈ U, 0 < x 1) (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (f : ℝ → ℝ) (gn κ : ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U)
    (hpos : ∀ x ∈ U, 0 < f (x 0) * gn) (x : U) :
    let g := conformalSurfMetricOn U hr hθ f gn hf hpos
    let t := x.1 0
    let r := x.1 1
    einsteinOp g x = κ • surfStressOp T0 T1 T2 U x ↔
      (-gn * κ * T0 t r * f t + gn * f t / r ^ 2 - 1 / r ^ 2 = 0) ∧
      (-gn * κ * T1 t r * f t - gn * f t / r ^ 2 + 1 / r ^ 2 = 0) ∧
      (-κ * r ^ 2 * T2 t r + r ^ 2 * deriv f t ^ 2 / (2 * gn * f t ^ 3) -
        r ^ 2 * deriv (deriv f) t / (2 * gn * f t ^ 2) = 0) ∧
      deriv f t = 0 := by
  intro g t r
  have hfg_pos : 0 < f t * gn := hpos x.1 x.2
  have hf_ne : f t ≠ 0 := left_ne_zero_of_mul hfg_pos.ne'
  have hgn_ne : gn ≠ 0 := right_ne_zero_of_mul hfg_pos.ne'
  have hr_ne : r ≠ 0 := (hr x.1 x.2).ne'
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  have hcomp (i j : Fin 4) :
      (coordBasis U x).repr (einsteinOp g x (coordFrameVec U x j)) i =
        einsteinMixedSurfJet (f t) (deriv f t) (deriv (deriv f) t) gn r i j :=
    conformalSurfOn_einsteinOp_comp U hr hθ f gn hf hpos x i j
  have hlin_iff : einsteinOp g x = κ • surfStressOp T0 T1 T2 U x ↔
      ∀ i j : Fin 4,
        einsteinMixedSurfJet (f t) (deriv f t) (deriv (deriv f) t) gn r i j =
          κ * (if i = j then ![-T0 t r, T1 t r, T2 t r, T2 t r] j else 0) := by
    constructor
    · intro heq i j
      have h1 := congrArg (fun L ↦ (coordBasis U x).repr (L (coordFrameVec U x j)) i) heq
      rw [hcomp, LinearMap.smul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        coordBasis_repr_surfStressOp, smul_eq_mul] at h1
      exact h1
    · intro hall
      refine (coordBasis U x).ext fun j ↦ ?_
      rw [coordBasis_apply]
      refine (coordBasis U x).repr.injective (Finsupp.ext fun i ↦ ?_)
      rw [hcomp, LinearMap.smul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        coordBasis_repr_surfStressOp, smul_eq_mul]
      exact hall i j
  rw [hlin_iff]
  constructor
  · intro hall
    have h00 := hall 0 0; have h11 := hall 1 1; have h22 := hall 2 2; have h10 := hall 1 0
    have hd1 : deriv f t = 0 := by
      simp [einsteinMixedSurfJet] at h10
      exact h10.resolve_right (by simp [hr_ne, hgn_ne, hf_ne])
    simp [einsteinMixedSurfJet] at h00 h11 h22
    refine ⟨?_, ?_, ?_, hd1⟩
    · field_simp [hf_ne, hgn_ne, hr_ne] at h00 ⊢; ring_nf at h00 ⊢; linarith
    · field_simp [hf_ne, hgn_ne, hr_ne] at h11 ⊢; ring_nf at h11 ⊢; linarith
    · field_simp [hf_ne, hgn_ne, hr_ne] at h22 ⊢
      linear_combination r ^ 2 * h22
  · rintro ⟨he0, he1, he2, hd1⟩ i j
    have he2_eq : -(f t * deriv (deriv f) t) / (2 * gn * f t ^ 3) = κ * T2 t r := by
      rw [hd1] at he2
      field_simp [hf_ne, hgn_ne, hr_ne] at he2 ⊢
      have hmul : r ^ 2 * (-(deriv (deriv f) t) - κ * T2 t r * gn * f t ^ 2 * 2) = 0 := by
        have hfac : f t * (r ^ 2 * (-(deriv (deriv f) t) - κ * T2 t r * gn * f t ^ 2 * 2)) = 0 := by
          linear_combination he2
        exact (mul_eq_zero.mp hfac).resolve_left hf_ne
      linarith [(mul_eq_zero.mp hmul).resolve_left hr2_ne]
    fin_cases i <;> fin_cases j <;> simp [einsteinMixedSurfJet, hd1]
    · field_simp [hf_ne, hgn_ne, hr_ne] at he0 ⊢; ring_nf at he0 ⊢; linarith
    · field_simp [hf_ne, hgn_ne, hr_ne] at he1 ⊢; ring_nf at he1 ⊢; linarith
    · simpa [zero_sub] using he2_eq
    · simpa [zero_sub] using he2_eq

/-! ### 5. Uniqueness of Static Isothermal Solution and Minimal Weak Energy Condition -/

/-- **Uniqueness theorem**: on any open time slab `(t₀, t₁) × (0, ∞) × (0, π) × ℝ` (`κ ≠ 0`),
every smooth solution `(f, T₀, T₁, T₂)` to the Einstein equations `einsteinOp g = κ • surfStressOp`
and covariant conservation `g.divBilin T = 0` must have `T₁ = -T₀`, `T₀(t, r) = K / r^2` with
`K` constant in time (`κ * K ≠ 1`), `f(t) = (g_n (1 - κ K))⁻¹` constant in time, and `T₂ = 0`. -/
theorem conformalSurf_solution_uniqueness {t₀ t₁ gn κ : ℝ} (hκ : κ ≠ 0)
    {f : ℝ → ℝ} {T0 T1 T2 : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) (conformalSurfSlab t₀ t₁))
    (hT0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T0 (x 0) (x 1)) (conformalSurfSlab t₀ t₁))
    (hT1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T1 (x 0) (x 1)) (conformalSurfSlab t₀ t₁))
    (hT2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ T2 (x 0) (x 1)) (conformalSurfSlab t₀ t₁))
    (hpos : ∀ x ∈ conformalSurfSlab t₀ t₁, 0 < f (x 0) * gn)
    (heinst : ∀ x : conformalSurfSlab t₀ t₁,
      einsteinOp (conformalSurfMetricOn (conformalSurfSlab t₀ t₁)
        (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.1)
        (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.2) f gn hf hpos) x =
        κ • surfStressOp T0 T1 T2 (conformalSurfSlab t₀ t₁) x)
    (hcons : ∀ x : conformalSurfSlab t₀ t₁,
      (conformalSurfMetricOn (conformalSurfSlab t₀ t₁)
        (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.1)
        (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.2) f gn hf hpos).divBilin
        (conformalSurfMetricOn (conformalSurfSlab t₀ t₁)
          (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.1)
          (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.2) f gn hf hpos).leviCivitaConnection
        (surfStressBilinOn (conformalSurfSlab t₀ t₁) f gn T0 T1 T2 hf hT0 hT1 hT2) x = 0) :
    ∃ K : ℝ, κ * K ≠ 1 ∧
      (∀ t ∈ Set.Ioo t₀ t₁, f t = (gn * (1 - κ * K))⁻¹) ∧
      (∀ t ∈ Set.Ioo t₀ t₁, ∀ r : ℝ, 0 < r →
        T0 t r = K / r ^ 2 ∧ T1 t r = -K / r ^ 2 ∧ T2 t r = 0) := by
  let U := conformalSurfSlab t₀ t₁
  have hrU : ∀ x ∈ U, 0 < x 1 := fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.1
  have hθU : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi := fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.2
  let pt (t r : ℝ) (ht : t ∈ Set.Ioo t₀ t₁) (hr : 0 < r) : U :=
    ⟨![t, r, Real.pi / 2, 0], mem_conformalSurfSlab_iff.mpr
      ⟨ht, hr, Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩⟩
  let Kfn : ℝ → ℝ := fun t ↦ (gn * f t - 1) / (gn * κ * f t)
  have hpoint {t r : ℝ} (ht : t ∈ Set.Ioo t₀ t₁) (hr : 0 < r) :
      T0 t r = Kfn t / r ^ 2 ∧ T1 t r = -Kfn t / r ^ 2 ∧
        κ * Kfn t ≠ 1 ∧ f t = (gn * (1 - κ * Kfn t))⁻¹ ∧ deriv f t = 0 := by
    let x := pt t r ht hr
    have hfg_pos : 0 < f t * gn := by simpa [x, pt] using hpos x.1 x.2
    have hf_ne : f t ≠ 0 := left_ne_zero_of_mul hfg_pos.ne'
    have hgn_ne : gn ≠ 0 := right_ne_zero_of_mul hfg_pos.ne'
    obtain ⟨he0, he1, _, hd1⟩ :=
      (conformalSurfOn_einstein_iff U hrU hθU f gn κ T0 T1 T2 hf hpos x).mp (heinst x)
    simp only [x, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at he0 he1 hd1
    have hT0_eq : T0 t r = Kfn t / r ^ 2 := by
      dsimp only [Kfn]; field_simp [hf_ne, hgn_ne, hκ, hr.ne'] at he0 ⊢; ring_nf at he0 ⊢; linarith
    have hT1_eq : T1 t r = -Kfn t / r ^ 2 := by
      have hmul : (-gn * κ * f t) * (T0 t r + T1 t r) = 0 := by linarith
      have h10 : T1 t r = -T0 t r := by
        have hnz : -gn * κ * f t ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hgn_ne) hκ) hf_ne
        linarith [(mul_eq_zero.mp hmul).resolve_left hnz]
      rw [h10, hT0_eq]; ring
    have h1m : 1 - κ * Kfn t = (gn * f t)⁻¹ := by
      dsimp only [Kfn]; field_simp [hf_ne, hgn_ne, hκ]; ring
    have hκK : κ * Kfn t ≠ 1 := fun h1 ↦
      inv_ne_zero (mul_ne_zero hgn_ne hf_ne) (h1m ▸ sub_eq_zero.mpr h1.symm)
    refine ⟨hT0_eq, hT1_eq, hκK, ?_, hd1⟩
    rw [h1m]; field_simp [hgn_ne, hf_ne]
  have hderivK : ∀ t ∈ Set.Ioo t₀ t₁, deriv Kfn t = 0 := by
    intro t ht
    let x := pt t 1 ht zero_lt_one
    have hfg_pos : 0 < f t * gn := by simpa [x, pt] using hpos x.1 x.2
    have hf_ne : f t ≠ 0 := left_ne_zero_of_mul hfg_pos.ne'
    have hc0 := congrArg (fun α ↦ α (coordFrameVec U x 0)) (hcons x)
    rw [conformalSurfOn_divBilin_eq U hrU hθU f gn T0 T1 T2 hf hT0 hT1 hT2 hpos x 0,
      LinearMap.zero_apply] at hc0
    simp only [x, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
    have hd1 := (hpoint ht zero_lt_one).2.2.2.2
    have hev : (fun s ↦ T0 s 1) =ᶠ[𝓝 t] Kfn := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; simpa using (hpoint hs zero_lt_one).1
    rw [hev.deriv_eq, hd1, mul_zero, add_zero, neg_div, neg_eq_zero, div_eq_zero_iff] at hc0
    have h2f : 2 * f t ≠ 0 := mul_ne_zero two_ne_zero hf_ne
    exact (mul_eq_zero.mp (hc0.resolve_right h2f)).resolve_left h2f
  have hK_const : ∀ t₁' ∈ Set.Ioo t₀ t₁, ∀ t₂' ∈ Set.Ioo t₀ t₁, Kfn t₁' = Kfn t₂' := by
    intro t₁' ht₁' t₂' ht₂'
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun t ht ↦ ?_)
      (fun t ht ↦ hderivK t ht) ht₁' ht₂'
    have hf_diff : DifferentiableAt ℝ f t := by
      simpa [pt] using (contDiffAt_slice0 hf (pt t 1 ht zero_lt_one)).differentiableAt (by simp)
    have hfg_pos : 0 < f t * gn := by
      simpa [pt] using hpos (pt t 1 ht zero_lt_one).1 (pt t 1 ht zero_lt_one).2
    have hden : gn * κ * f t ≠ 0 := mul_ne_zero
      (mul_ne_zero (right_ne_zero_of_mul hfg_pos.ne') hκ) (left_ne_zero_of_mul hfg_pos.ne')
    exact (((hf_diff.const_mul gn).sub_const 1).div
      (hf_diff.const_mul (gn * κ)) hden).differentiableWithinAt
  by_cases hne : (Set.Ioo t₀ t₁).Nonempty
  · obtain ⟨t_ref, ht_ref⟩ := hne
    refine ⟨Kfn t_ref, (hpoint ht_ref zero_lt_one).2.2.1,
      fun t ht ↦ hK_const t ht t_ref ht_ref ▸ (hpoint ht zero_lt_one).2.2.2.1, ?_⟩
    intro t ht r hr
    obtain ⟨h0, h1, _, _, _⟩ := hpoint ht hr
    rw [hK_const t ht t_ref ht_ref] at h0 h1
    refine ⟨h0, h1, ?_⟩
    let x := pt t r ht hr
    have hc1 := congrArg (fun α ↦ α (coordFrameVec U x 1)) (hcons x)
    rw [conformalSurfOn_divBilin_eq U hrU hθU f gn T0 T1 T2 hf hT0 hT1 hT2 hpos x 1,
      LinearMap.zero_apply] at hc1
    simp only [x, pt, Matrix.cons_val_one, Matrix.cons_val_zero] at hc1
    have hev1 : (fun s ↦ T1 t s) =ᶠ[𝓝 r] fun s ↦ -Kfn t_ref * (s ^ 2)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      have hs1 := (hpoint ht hs).2.1
      rw [hK_const t ht t_ref ht_ref, div_eq_mul_inv] at hs1; exact hs1
    have hd : HasDerivAt (fun s : ℝ ↦ -Kfn t_ref * (s ^ 2)⁻¹)
        (-Kfn t_ref * (-(2 * r) / r ^ 4)) r := by
      convert ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul (-Kfn t_ref) using 1
      ring
    rw [hev1.deriv_eq, hd.deriv, h1] at hc1
    field_simp [hr.ne'] at hc1
    have hmul : (-2 * r ^ 2) * T2 t r = 0 := by linear_combination hc1
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr.ne'))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, by norm_num, fun t ht ↦ by simp [hne] at ht, fun t ht ↦ by simp [hne] at ht⟩

/-- Smoothness of `y ↦ c / (y 1)^2` on `conformalSurfDomain` (where `y 1 > 0`). -/
lemma contDiffOn_div_r_sq (c : ℝ) :
    ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ c / (y 1) ^ 2) conformalSurfDomain :=
  contDiffOn_const.div ((contDiff_coord4 1).contDiffOn.pow 2) fun _ hy ↦ pow_ne_zero 2 hy.1.ne'

/-- **Existence / verification of static singular isothermal sphere solution**: for constant
`f(t) = (g_n (1 - κ K))⁻¹` (`0 < f * g_n`) and `T₀ = K / r^2`, `T₁ = -K / r^2`, `T₂ = 0`, both the
full mixed Einstein equations and covariant conservation hold on `conformalSurfDomain`. -/
theorem conformalSurf_isothermal_solves_einstein_and_conservation {gn κ K : ℝ}
    (hpos : 0 < (gn * (1 - κ * K))⁻¹ * gn) (x : conformalSurfDomain) :
    let f : ℝ → ℝ := fun _ ↦ (gn * (1 - κ * K))⁻¹;
    let T0 : ℝ → ℝ → ℝ := fun _ r ↦ K / r ^ 2;
    let T1 : ℝ → ℝ → ℝ := fun _ r ↦ -K / r ^ 2;
    let T2 : ℝ → ℝ → ℝ := fun _ _ ↦ 0;
    let g := conformalSurfMetric f gn contDiff_const (fun _ ↦ hpos);
    let T := surfStressBilinOn conformalSurfDomain f gn T0 T1 T2
      ((contDiff_const : ContDiff ℝ ∞ f).comp (contDiff_coord4 0)).contDiffOn
      (contDiffOn_div_r_sq K) (contDiffOn_div_r_sq (-K)) contDiffOn_const;
    einsteinOp g x = κ • surfStressOp T0 T1 T2 conformalSurfDomain x ∧
      g.divBilin g.leviCivitaConnection T x = 0 := by
  intro f T0 T1 T2 g T
  have hgn_ne : gn ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h1m_ne : 1 - κ * K ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hr_ne : x.1 1 ≠ 0 := x.2.1.ne'
  refine ⟨?_, ?_⟩
  · dsimp only [g, conformalSurfMetric]
    have he := conformalSurfOn_einstein_iff conformalSurfDomain (fun _ hx ↦ hx.1)
      (fun _ hx ↦ hx.2) f gn κ T0 T1 T2
      ((contDiff_const : ContDiff ℝ ∞ f).comp (contDiff_coord4 0)).contDiffOn (fun _ _ ↦ hpos) x
    dsimp only at he; rw [he]
    have hd2 : deriv (deriv f) (x.1 0) = 0 := by
      have hd1 : deriv f = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hd1, deriv_const]
    rw [hd2]; simp only [f, T0, T1, T2, deriv_const]
    refine ⟨by field_simp [hgn_ne, h1m_ne, hr_ne]; ring,
      by field_simp [hgn_ne, h1m_ne, hr_ne]; ring, by ring, trivial⟩
  · ext v
    have hv : v = ∑ k : Fin 4, (coordBasis conformalSurfDomain x).repr v k •
        coordFrameVec conformalSurfDomain x k := by
      simpa only [coordBasis_apply] using ((coordBasis conformalSurfDomain x).sum_repr v).symm
    rw [hv, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    refine mul_eq_zero.mpr (Or.inr ?_)
    have hdiv := conformalSurfOn_divBilin_eq conformalSurfDomain (fun _ hx ↦ hx.1)
      (fun _ hx ↦ hx.2) f gn T0 T1 T2
      ((contDiff_const : ContDiff ℝ ∞ f).comp (contDiff_coord4 0)).contDiffOn
      (contDiffOn_div_r_sq K) (contDiffOn_div_r_sq (-K))
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ T2 (y 0) (y 1)) conformalSurfDomain)
      (fun _ _ ↦ hpos) x k
    dsimp only at hdiv; dsimp only [g, T, conformalSurfMetric]; rw [hdiv]
    have hd1_r : deriv (fun s : ℝ ↦ -K / s ^ 2) (x.1 1) = 2 * K / (x.1 1) ^ 3 := by
      have hev1 : (fun s : ℝ ↦ -K / s ^ 2) =ᶠ[𝓝 (x.1 1)] fun s ↦ -K * (s ^ 2)⁻¹ :=
        Eventually.of_forall fun s ↦ div_eq_mul_inv _ _
      have hd : HasDerivAt (fun s : ℝ ↦ -K * (s ^ 2)⁻¹) (2 * K / (x.1 1) ^ 3) (x.1 1) := by
        convert ((hasDerivAt_pow 2 (x.1 1)).inv (pow_ne_zero 2 hr_ne)).const_mul (-K) using 1
        field_simp [hr_ne]; ring
      rw [hev1.deriv_eq, hd.deriv]
    fin_cases k <;> simp [f, T0, T1, T2, deriv_const, hd1_r, hr_ne]
    field_simp [hr_ne]; ring

/-- **Minimal Weak Energy Condition**: the static isothermal solution satisfies the intrinsic
`WeakEnergyCondition` on `conformalSurfDomain` if and only if `0 ≤ K` (and minimally so, since
`T₀ + T₁ = 0`). -/
theorem conformalSurf_isothermal_wec_iff {gn κ K : ℝ} (hpos : 0 < (gn * (1 - κ * K))⁻¹ * gn) :
    let f : ℝ → ℝ := fun _ ↦ (gn * (1 - κ * K))⁻¹;
    let T0 : ℝ → ℝ → ℝ := fun _ r ↦ K / r ^ 2;
    let T1 : ℝ → ℝ → ℝ := fun _ r ↦ -K / r ^ 2;
    let T2 : ℝ → ℝ → ℝ := fun _ _ ↦ 0;
    let g := conformalSurfMetric f gn contDiff_const (fun _ ↦ hpos);
    let T := surfStressBilinOn conformalSurfDomain f gn T0 T1 T2
      ((contDiff_const : ContDiff ℝ ∞ f).comp (contDiff_coord4 0)).contDiffOn
      (contDiffOn_div_r_sq K) (contDiffOn_div_r_sq (-K)) contDiffOn_const;
    WeakEnergyCondition g (fun x ↦ T x) ↔ 0 ≤ K := by
  intro f T0 T1 T2 g T
  have hpoint (x : conformalSurfDomain) :
      (∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x, g x v v < 0 → 0 ≤ T x v v) ↔ 0 ≤ K := by
    let e : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x
    have ha₀ : 0 < f (x.1 0) * gn := hpos
    have ha₂ : 0 < (x.1 1) ^ 2 := sq_pos_of_pos x.2.1
    have ha₃ : 0 < (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2 :=
      mul_pos ha₂ (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo x.2.2))
    have hT_eval (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
        T x v v = (f (x.1 0) * gn) * T0 (x.1 0) (x.1 1) * (e v 0) ^ 2 +
          (f (x.1 0) * gn) * T1 (x.1 0) (x.1 1) * (e v 1) ^ 2 +
          (x.1 1) ^ 2 * T2 (x.1 0) (x.1 1) * (e v 2) ^ 2 +
          ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2) * T2 (x.1 0) (x.1 1) * (e v 3) ^ 2 := by
      dsimp only [T, surfStressBilinOn]; rw [coordBilin4_apply]
      change (∑ i : Fin 4, ∑ j : Fin 4, e v i * surfStressMat f gn T0 T1 T2 x.1 i j * e v j) = _
      simp [surfStressMat, surfStressDiag, Fin.sum_univ_four]; ring
    have hg_eval (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
        g x v v = -(f (x.1 0) * gn) * (e v 0) ^ 2 + (f (x.1 0) * gn) * (e v 1) ^ 2 +
          (x.1 1) ^ 2 * (e v 2) ^ 2 + ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2) * (e v 3) ^ 2 := by
      dsimp only [g, conformalSurfMetric, conformalSurfMetricOn]; rw [coordMetric_apply]
      change (∑ i : Fin 4, ∑ j : Fin 4, e v i * conformalSurfMat f gn x.1 i j * e v j) = _
      simp [conformalSurfMat, conformalSurfDiag, Fin.sum_univ_four]; ring
    have heq_iff : (∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x, g x v v < 0 → 0 ≤ T x v v) ↔
        ∀ w : Fin 4 → ℝ,
          -(f (x.1 0) * gn) * w 0 ^ 2 + (f (x.1 0) * gn) * w 1 ^ 2 +
            (x.1 1) ^ 2 * w 2 ^ 2 + ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2) * w 3 ^ 2 < 0 →
          0 ≤ (f (x.1 0) * gn) * T0 (x.1 0) (x.1 1) * w 0 ^ 2 +
            (f (x.1 0) * gn) * T1 (x.1 0) (x.1 1) * w 1 ^ 2 +
            (x.1 1) ^ 2 * T2 (x.1 0) (x.1 1) * w 2 ^ 2 +
            ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2) * T2 (x.1 0) (x.1 1) * w 3 ^ 2 :=
      ⟨fun h w hw ↦ by
        have h1 := h (e.symm w) (by rw [hg_eval, e.apply_symm_apply]; exact hw)
        rwa [hT_eval, e.apply_symm_apply] at h1,
       fun h v hv ↦ by rw [hT_eval]; exact h (e v) (by rwa [hg_eval] at hv)⟩
    rw [heq_iff, weakEnergyCondition_diag_iff ha₀ ha₀ ha₂ ha₃]
    simp only [T0, T1, T2, add_zero]
    have hsum0 : K / (x.1 1) ^ 2 + -K / (x.1 1) ^ 2 = 0 := by ring
    rw [hsum0]
    exact ⟨fun hK ↦ (div_nonneg_iff.mp hK.1).resolve_right (fun ⟨_, hle⟩ ↦ not_lt.mpr hle ha₂) |>.1,
      fun hK ↦ ⟨div_nonneg hK ha₂.le, le_rfl, div_nonneg hK ha₂.le, div_nonneg hK ha₂.le⟩⟩
  rw [weakEnergyCondition_def]
  refine ⟨fun hwec ↦ (hpoint ⟨![0, 1, Real.pi / 2, 0],
      ⟨zero_lt_one, Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩⟩).mp (hwec _),
    fun hK x ↦ (hpoint x).mpr hK⟩

end

end Papers.arxiv_2109_00477
