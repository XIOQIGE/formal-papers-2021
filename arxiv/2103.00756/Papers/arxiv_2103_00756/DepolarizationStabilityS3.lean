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

public import Papers.arxiv_2103_00756.EvansStabilityS1
public import Papers.arxiv_2103_00756.LinearizedOperator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Unified PDE–Evans Eigenproblem Equivalence and $T_2$ Spectral-Stability Transfer to Wave S3

This module formalizes under standard Lean axioms the unified moving-frame linearised PDE
eigenmode predicate across the active-motility interface $z = 0$, its two-way equivalence with the
piecewise Evans ODE eigenproblem for wave S1, its two-way invariance under the reflection-polarity
conjugation $T_2$, and the resulting translational zero mode, two-way Evans point-spectrum
characterizations, and $C_2$ Argument Principle spectral-stability theorem for the depolarisation
wave S3 from Nizhum Rahman, Robert Marangell, and Dietmar Oelz (`arXiv:2103.00756v1`).

## Main declarations

- **Linearised PDE eigenmode predicate**: `pdeEigenmodeStateVec`, `pdeEigenmodeStateVec_def`,
  `IsLinearizedPDEEigenmode`, `isLinearizedPDEEigenmode_def`.
- **Two-way PDE–ODE equivalence for wave S1**:
  `isSmoothHalfLineEigenmodeS1_of_isLinearizedPDEEigenmode`,
  `isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS1`,
  `evansFunctionS1_eq_zero_iff_exists_memLp_pdeEigenmode`,
  `evansFunctionS1_eq_zero_iff_exists_bdd_pdeEigenmode`.
- **General two-way $T_2$ invariance**: `pdeEigenmodeStateVec_transformT2`,
  `norm_transformT2StateVec`, `isLinearizedPDEEigenmode_transformT2_iff`.
- **Depolarisation wave S3 velocity, zero mode, point spectrum, and $C_2$ stability**:
  `velocityS3`, `velocityS3_def`, `velocityS3_eq_speedS3_add_div`,
  `velocityS3_eq_continuumVelocity`, `isLinearizedPDEEigenmode_S3_iff_S1`,
  `isSmoothHalfLineEigenmodeS1_translationalModeS1`, `isLinearizedPDEEigenmode_S3_zero`,
  `exists_memLp_pdeEigenmode_S3_iff_evansFunctionS1_eq_zero`,
  `exists_bdd_pdeEigenmode_S3_iff_evansFunctionS1_eq_zero`, `waveS3_contourC2_no_pdeEigenmode`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 3 (``, `lines 209–223, 246–247`) and Section 6 (`line 677`):
  wave S3 moving-frame velocity and $T_2$ spectral-stability transfer between S1 and S3.
- Section 5 (``, `lines 292–330, 618–665`) and Appendix A
  (``, `lines 687–726`): two-way equivalence between `\eqref{equ_linearised}` with
  interface jump across $z = 0$ and `\eqref{final_A}` with `evansFunctionS1`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix Real

namespace Papers.arxiv_2103_00756

/-! ### 1. Unified Moving-Frame Linearised PDE Eigenmode Predicate -/

/-- Three-component perturbation state vector $y(z) = (\delta\rho(z), \delta v(z), \delta a(z))^T$
associated with $(\delta\rho, \delta a)$ away from the threshold interface ($m' = 0$). -/
noncomputable def pdeEigenmodeStateVec (κ : ℝ) (R : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![δρ z, linearizedVelocity κ R (fun _ ↦ 0) δρ δa z, δa z]

/-- Definitional unfolding of `pdeEigenmodeStateVec`. -/
theorem pdeEigenmodeStateVec_def (κ : ℝ) (R : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    pdeEigenmodeStateVec κ R δρ δa z =
      ![δρ z, linearizedVelocity κ R (fun _ ↦ 0) δρ δa z, δa z] := by rfl

/-- Zeroth component of `pdeEigenmodeStateVec`. -/
@[simp, grind =]
theorem pdeEigenmodeStateVec_zero (κ : ℝ) (R : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    pdeEigenmodeStateVec κ R δρ δa z 0 = δρ z := by rfl

/-- First component of `pdeEigenmodeStateVec`. -/
@[simp, grind =]
theorem pdeEigenmodeStateVec_one (κ : ℝ) (R : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    pdeEigenmodeStateVec κ R δρ δa z 1 = linearizedVelocity κ R (fun _ ↦ 0) δρ δa z := by rfl

/-- Second component of `pdeEigenmodeStateVec`. -/
@[simp, grind =]
theorem pdeEigenmodeStateVec_two (κ : ℝ) (R : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    pdeEigenmodeStateVec κ R δρ δa z 2 = δa z := by rfl

/-- Unified moving-frame linearised PDE eigenmode predicate at spectral parameter $\zeta \in
\mathbb{C}$ around a background $(s, \kappa, R, A, V)$ with threshold crossing at $z = 0$,
combining off-interface differentiability, $\mathcal{L}(\delta\rho, \delta a) = (\zeta \delta\rho,
\zeta \delta a)$ on $z \ne 0$, and distributional motility jump plus mass-flux continuity across
$z = 0$. -/
def IsLinearizedPDEEigenmode (s κ : ℝ) (R A V : ℝ → ℝ) (ζ : ℂ) (δρ δa : ℝ → ℂ) : Prop :=
  (∀ z ≠ 0, DifferentiableAt ℝ δρ z ∧ DifferentiableAt ℝ δa z ∧
    DifferentiableAt ℝ (linearizedVelocity κ R (fun _ ↦ 0) δρ δa) z) ∧
  (∀ z ≠ 0, linearizedOperatorL s κ R A V (fun _ ↦ 0) δρ δa z = (ζ * δρ z, ζ * δa z)) ∧
  ∃ y_minus y_plus : Fin 3 → ℂ,
    Tendsto (pdeEigenmodeStateVec κ R δρ δa) (𝓝[<] 0) (𝓝 y_minus) ∧
    Tendsto (pdeEigenmodeStateVec κ R δρ δa) (𝓝[>] 0) (𝓝 y_plus) ∧
    y_minus 2 = y_plus 2 ∧
    y_plus 0 - y_minus 0 = (((R 0) ^ 3 / (κ * |deriv A 0|) : ℝ) : ℂ) * y_plus 2 ∧
    ((V 0 - s : ℝ) : ℂ) * (y_plus 0 - y_minus 0) + ((R 0 : ℝ) : ℂ) * (y_plus 1 - y_minus 1) = 0

/-- Definitional unfolding of `IsLinearizedPDEEigenmode`. -/
theorem isLinearizedPDEEigenmode_def (s κ : ℝ) (R A V : ℝ → ℝ) (ζ : ℂ) (δρ δa : ℝ → ℂ) :
    IsLinearizedPDEEigenmode s κ R A V ζ δρ δa ↔
      (∀ z ≠ 0, DifferentiableAt ℝ δρ z ∧ DifferentiableAt ℝ δa z ∧
        DifferentiableAt ℝ (linearizedVelocity κ R (fun _ ↦ 0) δρ δa) z) ∧
      (∀ z ≠ 0, linearizedOperatorL s κ R A V (fun _ ↦ 0) δρ δa z = (ζ * δρ z, ζ * δa z)) ∧
      ∃ y_minus y_plus : Fin 3 → ℂ,
        Tendsto (pdeEigenmodeStateVec κ R δρ δa) (𝓝[<] 0) (𝓝 y_minus) ∧
        Tendsto (pdeEigenmodeStateVec κ R δρ δa) (𝓝[>] 0) (𝓝 y_plus) ∧
        y_minus 2 = y_plus 2 ∧
        y_plus 0 - y_minus 0 = (((R 0) ^ 3 / (κ * |deriv A 0|) : ℝ) : ℂ) * y_plus 2 ∧
        ((V 0 - s : ℝ) : ℂ) * (y_plus 0 - y_minus 0) +
          ((R 0 : ℝ) : ℂ) * (y_plus 1 - y_minus 1) = 0 :=
  Iff.rfl

private theorem linearizedVelocity_eq_of_eqOn_ne_zero {κ : ℝ} {R : ℝ → ℝ}
    {δρ₁ δa₁ δρ₂ δa₂ : ℝ → ℂ} (hρ : ∀ z ≠ 0, δρ₁ z = δρ₂ z) {z : ℝ} (hz : z ≠ 0) :
    linearizedVelocity κ R (fun _ ↦ 0) δρ₁ δa₁ z =
      linearizedVelocity κ R (fun _ ↦ 0) δρ₂ δa₂ z := by
  have hev : (fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹ * δρ₁ u) =ᶠ[𝓝 z]
      fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹ * δρ₂ u := by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu; rw [hρ u hu]
  rw [linearizedVelocity_def, linearizedVelocity_def, hev.deriv_eq]; simp

private theorem pdeEigenmodeStateVec_eq_of_eqOn_ne_zero {κ : ℝ} {R : ℝ → ℝ}
    {δρ₁ δa₁ δρ₂ δa₂ : ℝ → ℂ} (hρ : ∀ z ≠ 0, δρ₁ z = δρ₂ z) (ha : ∀ z ≠ 0, δa₁ z = δa₂ z)
    {z : ℝ} (hz : z ≠ 0) :
    pdeEigenmodeStateVec κ R δρ₁ δa₁ z = pdeEigenmodeStateVec κ R δρ₂ δa₂ z := by
  ext i; fin_cases i
  · exact hρ z hz
  · exact linearizedVelocity_eq_of_eqOn_ne_zero hρ hz
  · exact ha z hz

private theorem isLinearizedPDEEigenmode_congr_ne_zero {s κ : ℝ} {R A V : ℝ → ℝ} {ζ : ℂ}
    {δρ₁ δa₁ δρ₂ δa₂ : ℝ → ℂ} (hρ : ∀ z ≠ 0, δρ₁ z = δρ₂ z) (ha : ∀ z ≠ 0, δa₁ z = δa₂ z)
    (h : IsLinearizedPDEEigenmode s κ R A V ζ δρ₁ δa₁) :
    IsLinearizedPDEEigenmode s κ R A V ζ δρ₂ δa₂ := by
  rcases h with ⟨hdiff, heig, y_minus, y_plus, hlim_neg, hlim_pos, ha_cont, hj0, hj1⟩
  have hev_ρ : ∀ z ≠ 0, δρ₂ =ᶠ[𝓝 z] δρ₁ := fun _ hz ↦ by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact (hρ u hu).symm
  have hev_a : ∀ z ≠ 0, δa₂ =ᶠ[𝓝 z] δa₁ := fun _ hz ↦ by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact (ha u hu).symm
  refine ⟨fun z hz ↦ ⟨(hdiff z hz).1.congr_of_eventuallyEq (hev_ρ z hz),
      (hdiff z hz).2.1.congr_of_eventuallyEq (hev_a z hz),
      (hdiff z hz).2.2.congr_of_eventuallyEq ?_⟩,
    fun z hz ↦ ?_, y_minus, y_plus, ?_, ?_, ha_cont, hj0, hj1⟩
  · filter_upwards [isOpen_ne.mem_nhds hz] with u hu
    exact (linearizedVelocity_eq_of_eqOn_ne_zero hρ hu).symm
  · have hev_flux : (fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ₂ u +
        ((R u : ℝ) : ℂ) * linearizedVelocity κ R (fun _ ↦ 0) δρ₂ δa₂ u) =ᶠ[𝓝 z]
        fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ₁ u +
          ((R u : ℝ) : ℂ) * linearizedVelocity κ R (fun _ ↦ 0) δρ₁ δa₁ u := by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu
      rw [hρ u hu, linearizedVelocity_eq_of_eqOn_ne_zero hρ hu]
    rw [linearizedOperatorL_def, (hev_ρ z hz).deriv_eq, hev_flux.deriv_eq, (hev_a z hz).deriv_eq,
      ← linearizedVelocity_eq_of_eqOn_ne_zero hρ hz, ← ha z hz, ← hρ z hz,
      ← linearizedOperatorL_def, heig z hz]
  · refine hlim_neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
    exact pdeEigenmodeStateVec_eq_of_eqOn_ne_zero hρ ha hu.ne
  · refine hlim_pos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact pdeEigenmodeStateVec_eq_of_eqOn_ne_zero hρ ha hu.ne'

/-! ### 2. Exact Two-Way PDE-to-ODE Equivalence for Polarisation Wave S1 -/

private theorem differentiableAt_densityS1_of_ne_zero {α κ z : ℝ} (hκ : 0 < κ) (hz : z ≠ 0) :
    DifferentiableAt ℝ (densityS1 α κ) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact (hasDerivAt_densityS1_of_lt hκ hlt).differentiableAt
  · exact (hasDerivAt_densityS1_of_gt hgt).differentiableAt

private theorem evansMatrix_S1_of_lt {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hz : z < 0) (ζ : ℂ) :
    evansMatrix (speedS1 α κ) κ (densityS1 α κ z) (deriv (densityS1 α κ) z)
      (deriv (polarityS1 α κ) z) 0 ζ = evansGeneratorS1Neg α κ ζ z := by
  rw [← densityS1Neg_eq_densityS1_of_le_zero hα₀ hα₁ hκ hz.le,
    ← deriv_densityS1Neg_eq_of_lt_zero hα₀ hα₁ hκ hz,
    ← deriv_polarityS1Neg_eq_of_lt_zero hα₀ hα₁ hκ hz,
    (hasDerivAt_densityS1Neg hκ z).deriv, (hasDerivAt_polarityS1Neg hα₀ hα₁ hκ z).deriv,
    evansMatrix_def, evansGeneratorS1Neg_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> push_cast <;> ring

private theorem evansMatrix_S1_of_gt {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hz : 0 < z) (ζ : ℂ) :
    evansMatrix (speedS1 α κ) κ (densityS1 α κ z) (deriv (densityS1 α κ) z)
      (deriv (polarityS1 α κ) z) 0 ζ = constDensityMatrix α (speedS1 α κ) κ ζ z := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  rw [densityS1_of_nonneg hz.le, (hasDerivAt_densityS1_of_gt hz).deriv,
    (hasDerivAt_polarityS1_of_gt hz).deriv]
  exact evansMatrix_constDensity hs.ne (by linarith) α κ ζ z

private theorem interfaceJump_S1_iff {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (y_minus y_plus : Fin 3 → ℂ) :
    (y_minus 2 = y_plus 2 ∧
      y_plus 0 - y_minus 0 =
        (((densityS1 α κ 0) ^ 3 / (κ * |deriv (polarityS1 α κ) 0|) : ℝ) : ℂ) * y_plus 2 ∧
      ((waveVelocity (speedS1 α κ) (densityS1 α κ) 0 - speedS1 α κ : ℝ) : ℂ) *
          (y_plus 0 - y_minus 0) +
        ((densityS1 α κ 0 : ℝ) : ℂ) * (y_plus 1 - y_minus 1) = 0) ↔
    (y_minus 2 = y_plus 2 ∧
      y_plus - y_minus =
        jumpVector (speedS1 α κ) κ (densityS1 α κ 0) (deriv (polarityS1 α κ) 0) (y_plus 2)) := by
  let s := speedS1 α κ
  let R₀ := densityS1 α κ 0
  let A'₀ := deriv (polarityS1 α κ) 0
  have hR₀_pos : 0 < R₀ := densityS1_pos hα₀ hα₁ hκ 0
  have hA'₀_pos : 0 < A'₀ := deriv_polarityS1_pos hα₀ hα₁ hκ 0
  have hR₀c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hA'₀c : ((|A'₀| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hA'₀_pos.ne').ne'
  have hV_sub : waveVelocity s (densityS1 α κ) 0 - s = -s / R₀ := by
    rw [waveVelocity_def]; change s * (1 - 1 / R₀) - s = -s / R₀
    field_simp [hR₀_pos.ne']; ring
  change (y_minus 2 = y_plus 2 ∧
      y_plus 0 - y_minus 0 = ((R₀ ^ 3 / (κ * |A'₀|) : ℝ) : ℂ) * y_plus 2 ∧
      ((waveVelocity s (densityS1 α κ) 0 - s : ℝ) : ℂ) * (y_plus 0 - y_minus 0) +
        (R₀ : ℂ) * (y_plus 1 - y_minus 1) = 0) ↔
    (y_minus 2 = y_plus 2 ∧ y_plus - y_minus = jumpVector s κ R₀ A'₀ (y_plus 2))
  rw [hV_sub]
  constructor
  · rintro ⟨h2, hj0, hflux⟩
    refine ⟨h2, ?_⟩
    ext i; rw [Pi.sub_apply, jumpVector_def]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      rw [hj0]; push_cast; field_simp [hκc, hA'₀c]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        smul_eq_mul]
      rw [hj0] at hflux; push_cast at hflux ⊢
      field_simp [hR₀c, hκc, hA'₀c] at hflux
      have hflux' : -((s : ℂ) * (R₀ : ℂ) * y_plus 2) +
          (κ : ℂ) * ((|A'₀| : ℝ) : ℂ) * (y_plus 1 - y_minus 1) = 0 :=
        (mul_eq_zero.mp (by linear_combination hflux)).resolve_left hR₀c
      field_simp [hκc, hA'₀c]
      linear_combination hflux'
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul, mul_zero]
      exact sub_eq_zero.mpr h2.symm
  · rintro ⟨h2, hjump⟩
    have hj0 := congrFun hjump 0
    have hj1 := congrFun hjump 1
    rw [Pi.sub_apply, jumpVector_def] at hj0 hj1
    simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at hj0 hj1
    refine ⟨h2, ?_, ?_⟩
    · rw [hj0]; push_cast; field_simp [hκc, hA'₀c]
    · rw [hj0, hj1]; push_cast; field_simp [hR₀c, hκc, hA'₀c]; ring

/-- **PDE-to-ODE Eigenmode Reduction for Wave S1**: for $\alpha \in (0, 1)$ and $\kappa > 0$, every
moving-frame linearised PDE eigenmode $(\delta\rho, \delta a)$ of wave S1 lifts via
`pdeEigenmodeStateVec` to a smooth half-line Evans ODE eigenmode satisfying
`IsSmoothHalfLineEigenmodeS1`. -/
theorem isSmoothHalfLineEigenmodeS1_of_isLinearizedPDEEigenmode {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {ζ : ℂ} {δρ δa : ℝ → ℂ}
    (hpde : IsLinearizedPDEEigenmode (speedS1 α κ) κ (densityS1 α κ) (polarityS1 α κ)
      (waveVelocity (speedS1 α κ) (densityS1 α κ)) ζ δρ δa) :
    IsSmoothHalfLineEigenmodeS1 α κ ζ (pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa) := by
  rcases hpde with ⟨hdiff, heig, y_minus, y_plus, hlim_neg, hlim_pos, h2, hj0, hflux⟩
  have hs : speedS1 α κ ≠ 0 := (speedS1_neg hα₀ hα₁ hκ).ne
  have hy_ode := hasDerivAt_evansMatrix_of_linearizedEigenmode (U := {z : ℝ | z ≠ 0}) isOpen_ne
    hs hκ.ne' (fun z _ ↦ (densityS1_pos hα₀ hα₁ hκ z).ne') (fun _ _ ↦ rfl)
    (fun _ hz ↦ differentiableAt_densityS1_of_ne_zero hκ hz)
    (fun z hz ↦ (hdiff z hz).1) (fun z hz ↦ (hdiff z hz).2.1) (fun z hz ↦ (hdiff z hz).2.2) heig
  have hy_eq : (fun z ↦ ![δρ z, linearizedVelocity κ (densityS1 α κ) (fun _ ↦ 0) δρ δa z, δa z]) =
      pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa := funext fun z ↦
    (pdeEigenmodeStateVec_def κ (densityS1 α κ) δρ δa z).symm
  rw [hy_eq] at hy_ode
  rw [isSmoothHalfLineEigenmodeS1_def]
  obtain ⟨h2', hjump⟩ := (interfaceJump_S1_iff hα₀ hα₁ hκ y_minus y_plus).mp ⟨h2, hj0, hflux⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, y_minus, y_plus, hlim_neg, hlim_pos, h2', hjump⟩
  · rw [← evansMatrix_S1_of_lt hα₀ hα₁ hκ hz ζ]; exact hy_ode z hz.ne
  · rw [← evansMatrix_S1_of_gt hα₀ hα₁ hκ hz ζ]; exact hy_ode z hz.ne'

/-- **ODE-to-PDE Eigenmode Equivalence for Wave S1**: for $\alpha \in (0, 1)$ and $\kappa > 0$,
every smooth half-line Evans ODE eigenmode $y$ satisfying `IsSmoothHalfLineEigenmodeS1 α κ ζ y`
projects to a moving-frame linearised PDE eigenmode $(y_0, y_2)$ whose lifted state vector
`pdeEigenmodeStateVec` agrees identically with $y$ for all $z \ne 0$. -/
theorem isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS1 {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {ζ : ℂ} {y : ℝ → Fin 3 → ℂ}
    (hode : IsSmoothHalfLineEigenmodeS1 α κ ζ y) :
    IsLinearizedPDEEigenmode (speedS1 α κ) κ (densityS1 α κ) (polarityS1 α κ)
      (waveVelocity (speedS1 α κ) (densityS1 α κ)) ζ (fun z ↦ y z 0) (fun z ↦ y z 2) ∧
    ∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) (fun u ↦ y u 0) (fun u ↦ y u 2) z = y z := by
  rw [isSmoothHalfLineEigenmodeS1_def] at hode
  rcases hode with ⟨hy_neg, hy_pos, y_minus, y_plus, hlim_neg, hlim_pos, h2, hjump⟩
  have hs : speedS1 α κ ≠ 0 := (speedS1_neg hα₀ hα₁ hκ).ne
  have hy_all : ∀ z ∈ ({u : ℝ | u ≠ 0} : Set ℝ), HasDerivAt y
      (evansMatrix (speedS1 α κ) κ (densityS1 α κ z) (deriv (densityS1 α κ) z)
        (deriv (polarityS1 α κ) z) 0 ζ *ᵥ y z) z := by
    intro z (hz : z ≠ 0)
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [evansMatrix_S1_of_lt hα₀ hα₁ hκ hlt ζ]; exact hy_neg z hlt
    · rw [evansMatrix_S1_of_gt hα₀ hα₁ hκ hgt ζ]; exact hy_pos z hgt
  have hpde := linearizedEigenmode_of_hasDerivAt_evansMatrix (A := polarityS1 α κ)
    (mDeriv := fun _ ↦ 0) isOpen_ne hs hκ.ne' (fun z _ ↦ (densityS1_pos hα₀ hα₁ hκ z).ne')
    (fun _ _ ↦ rfl) (fun _ hz ↦ differentiableAt_densityS1_of_ne_zero hκ hz) hy_all
  have hstate : ∀ z ≠ 0,
      pdeEigenmodeStateVec κ (densityS1 α κ) (fun u ↦ y u 0) (fun u ↦ y u 2) z = y z := by
    intro z hz; ext i; fin_cases i
    · rfl
    · simpa using (hpde z hz).1
    · rfl
  refine ⟨?_, hstate⟩
  obtain ⟨_, hj0, hflux⟩ := (interfaceJump_S1_iff hα₀ hα₁ hκ y_minus y_plus).mpr ⟨h2, hjump⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ (hpde z hz).2, y_minus, y_plus, ?_, ?_, h2, hj0, hflux⟩
  · have hcoord := differentiableAt_pi.mp (hy_all z hz).differentiableAt
    have hev_v : linearizedVelocity κ (densityS1 α κ) (fun _ ↦ 0)
        (fun u ↦ y u 0) (fun u ↦ y u 2) =ᶠ[𝓝 z] fun u ↦ y u 1 := by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact (hpde u hu).1
    exact ⟨hcoord 0, hcoord 2, (hcoord 1).congr_of_eventuallyEq hev_v⟩
  · refine hlim_neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact (hstate u hu.ne).symm
  · refine hlim_pos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact (hstate u hu.ne').symm

/-- **Two-way $L^2(\mathbb{R})$ PDE point-spectrum characterization of `evansFunctionS1`**: for
$\alpha \in (0, 1)$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, `evansFunctionS1 α κ ζ = 0` holds
if and only if wave S1 admits a nontrivial linearised PDE eigenmode $(\delta\rho, \delta a)$ whose
state vector `pdeEigenmodeStateVec` lies in $L^2(\mathbb{R}, \mathbb{C}^3)$. -/
theorem evansFunctionS1_eq_zero_iff_exists_memLp_pdeEigenmode {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS1 α κ ζ = 0 ↔
      ∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS1 α κ) κ (densityS1 α κ) (polarityS1 α κ)
          (waveVelocity (speedS1 α κ) (densityS1 α κ)) ζ δρ δa ∧
        MemLp (pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa) 2 volume ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa z ≠ 0 := by
  rw [evansFunctionS1_eq_zero_iff_exists_memLp_eigenmode hα₀ hα₁ hκ hζ]
  constructor
  · rintro ⟨y, hode, hLp, z₀, hz₀, hyz₀⟩
    obtain ⟨hpde, hstate⟩ := isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS1 hα₀ hα₁ hκ hode
    have hae : y =ᵐ[volume] pdeEigenmodeStateVec κ (densityS1 α κ)
        (fun u ↦ y u 0) (fun u ↦ y u 2) := by
      have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne_ae] with z hz; exact (hstate z hz).symm
    exact ⟨fun z ↦ y z 0, fun z ↦ y z 2, hpde, hLp.ae_eq hae, z₀, hz₀, by rwa [hstate z₀ hz₀]⟩
  · rintro ⟨δρ, δa, hpde, hLp, z₀, hz₀, hyz₀⟩
    exact ⟨pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa,
      isSmoothHalfLineEigenmodeS1_of_isLinearizedPDEEigenmode hα₀ hα₁ hκ hpde, hLp,
      z₀, hz₀, hyz₀⟩

/-- **Two-way bounded PDE point-spectrum characterization of `evansFunctionS1`**: for $\alpha \in
(0, 1)$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, `evansFunctionS1 α κ ζ = 0` holds if and only
if wave S1 admits a nontrivial linearised PDE eigenmode $(\delta\rho, \delta a)$ whose state vector
`pdeEigenmodeStateVec` is uniformly bounded on $\{z \in \mathbb{R} \mid z \ne 0\}$. -/
theorem evansFunctionS1_eq_zero_iff_exists_bdd_pdeEigenmode {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS1 α κ ζ = 0 ↔
      ∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS1 α κ) κ (densityS1 α κ) (polarityS1 α κ)
          (waveVelocity (speedS1 α κ) (densityS1 α κ)) ζ δρ δa ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa z‖ ≤ B) ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa z ≠ 0 := by
  rw [evansFunctionS1_eq_zero_iff_exists_bdd_eigenmode hα₀ hα₁ hκ hζ]
  constructor
  · rintro ⟨y, hode, ⟨B, hB⟩, z₀, hz₀, hyz₀⟩
    obtain ⟨hpde, hstate⟩ := isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS1 hα₀ hα₁ hκ hode
    exact ⟨fun z ↦ y z 0, fun z ↦ y z 2, hpde,
      ⟨B, fun z hz ↦ by rw [hstate z hz]; exact hB z hz⟩,
      z₀, hz₀, by rwa [hstate z₀ hz₀]⟩
  · rintro ⟨δρ, δa, hpde, hbdd, z₀, hz₀, hyz₀⟩
    exact ⟨pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa,
      isSmoothHalfLineEigenmodeS1_of_isLinearizedPDEEigenmode hα₀ hα₁ hκ hpde, hbdd,
      z₀, hz₀, hyz₀⟩

/-! ### 3. General Two-Way $T_2$ Invariance of `IsLinearizedPDEEigenmode` -/

/-- Exact $T_2$ state-vector conjugation: lifting $(T_2 \delta\rho, T_2 \delta a)$ over the
reflected density background $\tilde{T}_2 R$ yields `transformT2StateVec` of
`pdeEigenmodeStateVec`. -/
theorem pdeEigenmodeStateVec_transformT2 (κ : ℝ) (R : ℝ → ℝ) (δρ δa : ℝ → ℂ) :
    pdeEigenmodeStateVec κ (transformT2WaveDensity R)
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) =
      transformT2StateVec (pdeEigenmodeStateVec κ R δρ δa) := by
  ext w i
  rw [pdeEigenmodeStateVec_def, transformT2StateVec_def, pdeEigenmodeStateVec_def]
  fin_cases i
  · simp [transformT2PerturbDensity_def]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact linearizedVelocity_transformT2 κ R (fun _ ↦ 0) δρ δa w
  · simp [transformT2PerturbPolarity_def]

/-- Isometric reflection of `transformT2StateVec`:
$\|(\mathcal{J} y)(w)\| = \|y(-w)\|$ for every $y : \mathbb{R} \to \mathrm{Fin}\ 3 \to \mathbb{C}$
and $w \in \mathbb{R}$. -/
@[simp, grind =]
theorem norm_transformT2StateVec (y : ℝ → Fin 3 → ℂ) (w : ℝ) :
    ‖transformT2StateVec y w‖ = ‖y (-w)‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; rw [transformT2StateVec_def]
    fin_cases i <;> simpa using norm_le_pi_norm (y (-w)) _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; fin_cases i
    · simpa [transformT2StateVec_def] using norm_le_pi_norm (transformT2StateVec y w) 0
    · simpa [transformT2StateVec_def] using norm_le_pi_norm (transformT2StateVec y w) 1
    · simpa [transformT2StateVec_def] using norm_le_pi_norm (transformT2StateVec y w) 2

private theorem tendsto_neg_nhdsLT_zero : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ (hw : _ < 0) ↦ neg_pos.mpr hw⟩

private theorem tendsto_neg_nhdsGT_zero : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ (hw : 0 < _) ↦ neg_neg_of_pos hw⟩

private theorem isLinearizedPDEEigenmode_transformT2 {s κ : ℝ} {R A V : ℝ → ℝ} {ζ : ℂ}
    {δρ δa : ℝ → ℂ} (hR : ∀ z ≠ 0, DifferentiableAt ℝ R z)
    (hV : ∀ z ≠ 0, DifferentiableAt ℝ V z)
    (hpde : IsLinearizedPDEEigenmode s κ R A V ζ δρ δa) :
    IsLinearizedPDEEigenmode (transformT2WaveSpeed s) κ (transformT2WaveDensity R)
      (transformT2WavePolarity A) (fun u ↦ 1 - V (-u)) ζ
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) := by
  rcases hpde with ⟨hdiff, heig, y_minus, y_plus, hlim_neg, hlim_pos, ha_cont, hj0, hflux⟩
  let J : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun v ↦ ![v 0, -v 1, -v 2]
  have hJ_cont : Continuous J := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg
    · exact (continuous_apply 2).neg
  have hstate_J : pdeEigenmodeStateVec κ (transformT2WaveDensity R)
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) =
      fun w ↦ J (pdeEigenmodeStateVec κ R δρ δa (-w)) := by
    rw [pdeEigenmodeStateVec_transformT2]; ext w i; rw [transformT2StateVec_def]
  have hd_A0 : deriv (transformT2WavePolarity A) 0 = deriv A 0 := by
    rw [funext (transformT2WavePolarity_def A), deriv_const_sub, deriv_comp_neg, neg_neg, neg_zero]
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, J y_plus, J y_minus, ?_, ?_, ?_, ?_, ?_⟩
  · have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
    obtain ⟨hdρ, hda, hdv⟩ := hdiff (-w) hnw
    refine ⟨?_, ?_, ?_⟩
    · rw [funext (transformT2PerturbDensity_def δρ)]; exact hdρ.comp w differentiableAt_id.neg
    · rw [funext (transformT2PerturbPolarity_def δa)]
      exact (hda.comp w differentiableAt_id.neg).neg
    · rw [funext (linearizedVelocity_transformT2 κ R (fun _ ↦ 0) δρ δa)]
      exact (hdv.comp w differentiableAt_id.neg).neg
  · have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = fun u ↦ (fun _ : ℝ ↦ (0 : ℝ)) (-u) from rfl,
      linearizedOperatorL_transformT2 (hR (-w) hnw) (hV (-w) hnw)
        (hdiff (-w) hnw).1 (hdiff (-w) hnw).2.2,
      heig (-w) hnw, transformT2PerturbDensity_def, transformT2PerturbPolarity_def]
    exact Prod.ext rfl (by ring)
  · rw [hstate_J]; exact (hJ_cont.tendsto y_plus).comp (hlim_pos.comp tendsto_neg_nhdsLT_zero)
  · rw [hstate_J]; exact (hJ_cont.tendsto y_minus).comp (hlim_neg.comp tendsto_neg_nhdsGT_zero)
  · dsimp [J]; rw [ha_cont]
  · dsimp [J]; rw [transformT2WaveDensity_def, neg_zero, hd_A0, ha_cont]; linear_combination -hj0
  · dsimp [J]; rw [transformT2WaveDensity_def, transformT2WaveSpeed_def, neg_zero]
    push_cast at hflux ⊢; linear_combination hflux

/-- **General Two-Way $T_2$ Invariance of `IsLinearizedPDEEigenmode`**: for any travelling-wave
background $(s, \kappa, R, A, V)$ whose density $R$ and velocity $V$ are differentiable away from
$z = 0$, $(T_2 \delta\rho, T_2 \delta a)$ is a moving-frame linearised PDE eigenmode of the
$T_2$-transformed background $(1 - s, \kappa, R(- \cdot), 1 - A(- \cdot), 1 - V(- \cdot))$ at
eigenvalue $\zeta$ if and only if $(\delta\rho, \delta a)$ is a moving-frame linearised PDE
eigenmode of $(s, \kappa, R, A, V)$ at eigenvalue $\zeta$. -/
theorem isLinearizedPDEEigenmode_transformT2_iff {s κ : ℝ} {R A V : ℝ → ℝ}
    (hR : ∀ z ≠ 0, DifferentiableAt ℝ R z) (hV : ∀ z ≠ 0, DifferentiableAt ℝ V z)
    (ζ : ℂ) (δρ δa : ℝ → ℂ) :
    IsLinearizedPDEEigenmode (transformT2WaveSpeed s) κ (transformT2WaveDensity R)
      (transformT2WavePolarity A) (fun u ↦ 1 - V (-u)) ζ
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) ↔
    IsLinearizedPDEEigenmode s κ R A V ζ δρ δa := by
  refine ⟨fun hbar ↦ ?_, isLinearizedPDEEigenmode_transformT2 hR hV⟩
  have hR_bar : ∀ z ≠ 0, DifferentiableAt ℝ (transformT2WaveDensity R) z := fun z hz ↦ by
    rw [funext (transformT2WaveDensity_def R)]
    exact (hR (-z) (neg_ne_zero.mpr hz)).comp z differentiableAt_id.neg
  have hV_bar : ∀ z ≠ 0, DifferentiableAt ℝ (fun u ↦ 1 - V (-u)) z := fun z hz ↦
    (differentiableAt_const 1).sub ((hV (-z) (neg_ne_zero.mpr hz)).comp z differentiableAt_id.neg)
  have h2 := isLinearizedPDEEigenmode_transformT2 hR_bar hV_bar hbar
  have hs_inv : transformT2WaveSpeed (transformT2WaveSpeed s) = s := by
    rw [transformT2WaveSpeed_def, transformT2WaveSpeed_def]; ring
  have hR_inv : transformT2WaveDensity (transformT2WaveDensity R) = R :=
    funext fun _ ↦ by simp [transformT2WaveDensity_def]
  have hA_inv : transformT2WavePolarity (transformT2WavePolarity A) = A :=
    funext fun _ ↦ by simp [transformT2WavePolarity_def]
  have hV_inv : (fun u ↦ 1 - (1 - V (- -u))) = V := funext fun _ ↦ by ring_nf
  rwa [hs_inv, hR_inv, hA_inv, hV_inv, transformT2PerturbDensity_involutive,
    transformT2PerturbPolarity_involutive] at h2

/-! ### 4. Depolarisation Wave S3 Velocity, Zero Mode, Point Spectrum, and Spectral Stability -/

/-- Moving-frame velocity profile $V_3(z) = 1 - V_{1, 1 - \alpha}(-z)$ of the departing-sheet
depolarisation wave S3. -/
noncomputable def velocityS3 (α κ z : ℝ) : ℝ :=
  1 - waveVelocity (speedS1 (1 - α) κ) (densityS1 (1 - α) κ) (-z)

/-- Definitional unfolding of `velocityS3`. -/
theorem velocityS3_def (α κ z : ℝ) :
    velocityS3 α κ z = 1 - waveVelocity (speedS1 (1 - α) κ) (densityS1 (1 - α) κ) (-z) := by rfl

/-- Explicit mass-conservation formula $V_3(z) = s_3 + (1 - s_3) / R_3(z)$ for $\alpha \in (0, 1)$
and $\kappa > 0$. -/
theorem velocityS3_eq_speedS3_add_div {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (z : ℝ) :
    velocityS3 α κ z = speedS3 α κ + (1 - speedS3 α κ) / densityS3 α κ z := by
  have hs1' : speedS1 (1 - α) κ = 1 - speedS3 α κ := by
    rw [speedS3_eq_transformT2WaveSpeed_S1, transformT2WaveSpeed_def]; ring
  have hR3 : densityS1 (1 - α) κ (-z) = densityS3 α κ z := by
    rw [densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ, transformT2WaveDensity_def]
  rw [velocityS3_def, waveVelocity_def, hs1', hR3]; ring

/-- Away from the threshold interface $z = 0$, `velocityS3` agrees identically with the physical
continuum cell velocity `continuumVelocity` of the travelling wave S3 evaluated at $t = 0$. -/
theorem velocityS3_eq_continuumVelocity {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hz : z ≠ 0) :
    velocityS3 α κ z = continuumVelocity α κ
      (fun x t ↦ densityS3 α κ (x - speedS3 α κ * t))
      (fun x t ↦ polarityS3 α κ (x - speedS3 α κ * t)) z 0 := by
  have hα'₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hα'₁ : 1 - α < 1 := by linarith
  let ρ₁ : ℝ → ℝ → ℝ := fun y τ ↦ densityS1 (1 - α) κ (y - speedS1 (1 - α) κ * τ)
  let a₁ : ℝ → ℝ → ℝ := fun y τ ↦ polarityS1 (1 - α) κ (y - speedS1 (1 - α) κ * τ)
  have hρ_eq : (fun x t ↦ densityS3 α κ (x - speedS3 α κ * t)) = transformT2Density ρ₁ := by
    ext x t
    rw [densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ, speedS3_eq_transformT2WaveSpeed_S1]
    exact (transformT2Density_travellingWave (densityS1 (1 - α) κ) (speedS1 (1 - α) κ) x t).symm
  have ha_eq : (fun x t ↦ polarityS3 α κ (x - speedS3 α κ * t)) = transformT2Polarity a₁ := by
    ext x t
    rw [polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ, speedS3_eq_transformT2WaveSpeed_S1]
    exact (transformT2Polarity_travellingWave (polarityS1 (1 - α) κ) (speedS1 (1 - α) κ) x t).symm
  have hnz : (0 : ℝ) - z ≠ 0 := by simpa using neg_ne_zero.mpr hz
  have hρ₁_diff : DifferentiableAt ℝ (fun y ↦ ρ₁ y 0) (0 - z) := by
    simpa [ρ₁] using differentiableAt_densityS1_of_ne_zero hκ hnz
  have ha₁_ne : a₁ (0 - z) 0 ≠ 1 - α := by
    dsimp [a₁]; rw [mul_zero, sub_zero, zero_sub]
    intro heq
    exact neg_ne_zero.mpr hz
      ((strictMono_polarityS1 hα'₀ hα'₁ hκ).injective (by rwa [polarityS1_zero]))
  have hsol₁ := isTravellingWaveODESolutionOn_ne_zero_S1 hα'₀ hα'₁ hκ
  rw [hρ_eq, ha_eq]
  nth_rw 2 [← sub_sub_cancel 1 α]
  rw [continuumVelocity_transformT2 hρ₁_diff ha₁_ne]
  have hcw := continuumVelocity_travellingWave (A := polarityS1 (1 - α) κ) hκ.ne' hsol₁
    (x := -z) (t := 0) (by simpa using neg_ne_zero.mpr hz)
  dsimp only [ρ₁, a₁]
  rw [zero_sub, hcw, mul_zero, sub_zero, velocityS3_def]

/-- **Exact Two-Way $T_2$ Eigenmode Equivalence ($\mathrm{S3} \leftrightarrow \mathrm{S1}$)**:
for $\alpha \in (0, 1)$ and $\kappa > 0$, $(\delta\rho, \delta a)$ is a moving-frame linearised
PDE eigenmode of the depolarisation wave S3 at $(\alpha, \kappa)$ if and only if
$(T_2 \delta\rho, T_2 \delta a)$ is a moving-frame linearised PDE eigenmode of the polarisation
wave S1 at $(1 - \alpha, \kappa)$ with the same spectral parameter $\zeta \in \mathbb{C}$. -/
theorem isLinearizedPDEEigenmode_S3_iff_S1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (ζ : ℂ) (δρ δa : ℝ → ℂ) :
    IsLinearizedPDEEigenmode (speedS3 α κ) κ (densityS3 α κ) (polarityS3 α κ) (velocityS3 α κ)
      ζ δρ δa ↔
    IsLinearizedPDEEigenmode (speedS1 (1 - α) κ) κ (densityS1 (1 - α) κ) (polarityS1 (1 - α) κ)
      (waveVelocity (speedS1 (1 - α) κ) (densityS1 (1 - α) κ)) ζ
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) := by
  have hR₁ : ∀ z ≠ 0, DifferentiableAt ℝ (densityS1 (1 - α) κ) z :=
    fun _ hz ↦ differentiableAt_densityS1_of_ne_zero hκ hz
  have hV₁ : ∀ z ≠ 0,
      DifferentiableAt ℝ (waveVelocity (speedS1 (1 - α) κ) (densityS1 (1 - α) κ)) z :=
    fun z hz ↦ (hasDerivAt_waveVelocity
      (densityS1_pos (sub_pos.mpr hα₁) (by linarith) hκ z).ne' (hR₁ z hz).hasDerivAt
      |>.differentiableAt)
  have hiff := isLinearizedPDEEigenmode_transformT2_iff (s := speedS1 (1 - α) κ) (κ := κ)
    (A := polarityS1 (1 - α) κ) hR₁ hV₁ ζ
    (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa)
  rwa [← speedS3_eq_transformT2WaveSpeed_S1, ← densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ,
    ← polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ, ← funext (velocityS3_def α κ),
    transformT2PerturbDensity_involutive, transformT2PerturbPolarity_involutive] at hiff

private theorem pdeEigenmodeStateVec_S3_eq {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (δρ δa : ℝ → ℂ) :
    pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa =
      transformT2StateVec (pdeEigenmodeStateVec κ (densityS1 (1 - α) κ)
        (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa)) := by
  nth_rw 1 [densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ,
    ← transformT2PerturbDensity_involutive δρ, ← transformT2PerturbPolarity_involutive δa]
  rw [pdeEigenmodeStateVec_transformT2]

/-- `translationalModeS1 α κ` satisfies `IsSmoothHalfLineEigenmodeS1 α κ 0` for all $\alpha \in
(0, 1)$ and $\kappa > 0$. -/
theorem isSmoothHalfLineEigenmodeS1_translationalModeS1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) :
    IsSmoothHalfLineEigenmodeS1 α κ 0 (translationalModeS1 α κ) := by
  obtain ⟨hleft, hright, hjump⟩ := translationalModeS1_jump hα₀ hα₁ hκ
  rw [isSmoothHalfLineEigenmodeS1_def]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ hasDerivAt_translationalModeS1_pos hα₀ hα₁ hκ hz,
    translationalModeS1Neg α κ 0, translationalModeS1 α κ 0, hleft, hright, ?_, hjump⟩
  · have hev : translationalModeS1 α κ =ᶠ[𝓝 z] translationalModeS1Neg α κ := by
      filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0)
      rw [translationalModeS1_def, ite_eq_left hu]
    have h_eq : translationalModeS1 α κ z = translationalModeS1Neg α κ z := by
      rw [translationalModeS1_def, ite_eq_left hz]
    have hd := hasDerivAt_translationalModeS1Neg hα₀ hα₁ hκ z
    rw [← h_eq] at hd
    exact hd.congr_of_eventuallyEq hev
  · have h2 := congrFun hjump 2
    rw [Pi.sub_apply, jumpVector_def] at h2
    simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      smul_eq_mul, mul_zero] at h2
    exact (sub_eq_zero.mp h2).symm

/-- **Spatial Translational Zero Mode of Wave S3 ($\zeta = 0$)**: for $\alpha \in (0, 1)$ and
$\kappa > 0$, the spatial profile derivative $(R_3', A_3')$ obtained by applying $T_2$ to
`-translationalModeS1 (1 - α) κ` is a nontrivial $L^2(\mathbb{R})$ moving-frame linearised PDE
eigenmode of S3 at $\zeta = 0$ whose lifted state vector equals
$(R_3'(z), V_3'(z), A_3'(z))^T = -\mathcal{J}(y_{0, \mathrm{S1}}(1 - \alpha, \kappa))(z)$ for all
$z \ne 0$. -/
theorem isLinearizedPDEEigenmode_S3_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    let δρ₃ : ℝ → ℂ := fun z ↦ ((deriv (densityS3 α κ) z : ℝ) : ℂ)
    let δa₃ : ℝ → ℂ := fun z ↦ ((deriv (polarityS3 α κ) z : ℝ) : ℂ)
    IsLinearizedPDEEigenmode (speedS3 α κ) κ (densityS3 α κ) (polarityS3 α κ) (velocityS3 α κ)
      0 δρ₃ δa₃ ∧
    MemLp (pdeEigenmodeStateVec κ (densityS3 α κ) δρ₃ δa₃) 2 volume ∧
    (∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ₃ δa₃ z =
      -transformT2StateVec (translationalModeS1 (1 - α) κ) z) ∧
    (∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ₃ δa₃ z =
      ![((deriv (densityS3 α κ) z : ℝ) : ℂ),
        ((deriv (velocityS3 α κ) z : ℝ) : ℂ),
        ((deriv (polarityS3 α κ) z : ℝ) : ℂ)]) ∧
    ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ₃ δa₃ z ≠ 0 := by
  intro δρ₃ δa₃
  have hα'₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hα'₁ : 1 - α < 1 := by linarith
  let Y₁ : ℝ → Fin 3 → ℂ := -translationalModeS1 (1 - α) κ
  have hode_neg : IsSmoothHalfLineEigenmodeS1 (1 - α) κ 0 Y₁ := by
    have h0 := isSmoothHalfLineEigenmodeS1_translationalModeS1 hα'₀ hα'₁ hκ
    rw [isSmoothHalfLineEigenmodeS1_def] at h0 ⊢
    rcases h0 with ⟨hn, hp, ym, yp, hln, hlp, h2, hj⟩
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, -ym, -yp, hln.neg, hlp.neg, by simp [h2], ?_⟩
    · exact (hn z hz).neg.congr_deriv (by simp [Y₁, Matrix.mulVec_neg])
    · exact (hp z hz).neg.congr_deriv (by simp [Y₁, Matrix.mulVec_neg])
    · ext i
      have hi := congrFun hj i
      rw [Pi.sub_apply, jumpVector_def] at hi ⊢
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [neg_div]; linear_combination -hi
  obtain ⟨hpde_Y₁, hstate_Y₁⟩ :=
    isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS1 hα'₀ hα'₁ hκ hode_neg
  let δρ_t2 := transformT2PerturbDensity (fun u ↦ Y₁ u 0)
  let δa_t2 := transformT2PerturbPolarity (fun u ↦ Y₁ u 2)
  have hpde_t2 : IsLinearizedPDEEigenmode (speedS3 α κ) κ (densityS3 α κ) (polarityS3 α κ)
      (velocityS3 α κ) 0 δρ_t2 δa_t2 := by
    rw [isLinearizedPDEEigenmode_S3_iff_S1 hα₀ hα₁ hκ]
    simpa [δρ_t2, δa_t2] using hpde_Y₁
  have hρ_eq : ∀ z ≠ 0, δρ_t2 z = δρ₃ z := by
    intro z hz; dsimp [δρ_t2, δρ₃, Y₁]
    rw [transformT2PerturbDensity_def, densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ,
      funext (transformT2WaveDensity_def (densityS1 (1 - α) κ)), deriv_comp_neg]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hnz : 0 < -z := neg_pos.mpr hlt
      rw [translationalModeS1_def, ite_eq_right (not_lt.mpr hnz.le),
        (hasDerivAt_densityS1_of_gt hnz).deriv]; simp
    · have hnz : -z < 0 := neg_neg_of_pos hgt
      rw [translationalModeS1_def, ite_eq_left hnz, translationalModeS1Neg_def,
        deriv_densityS1Neg_eq_of_lt_zero hα'₀ hα'₁ hκ hnz]; simp
  have ha_eq : ∀ z ≠ 0, δa_t2 z = δa₃ z := by
    intro z hz; dsimp [δa_t2, δa₃, Y₁]
    rw [transformT2PerturbPolarity_def, neg_neg,
      polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ,
      funext (transformT2WavePolarity_def (polarityS1 (1 - α) κ)),
      deriv_const_sub, deriv_comp_neg, neg_neg]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hnz : 0 < -z := neg_pos.mpr hlt
      rw [translationalModeS1_def, ite_eq_right (not_lt.mpr hnz.le),
        (hasDerivAt_polarityS1_of_gt hnz).deriv]; simp
    · have hnz : -z < 0 := neg_neg_of_pos hgt
      rw [translationalModeS1_def, ite_eq_left hnz, translationalModeS1Neg_def,
        deriv_polarityS1Neg_eq_of_lt_zero hα'₀ hα'₁ hκ hnz]; simp
  have hpde₃ := isLinearizedPDEEigenmode_congr_ne_zero hρ_eq ha_eq hpde_t2
  have hY₁_t2 : transformT2StateVec Y₁ = -transformT2StateVec (translationalModeS1 (1 - α) κ) := by
    ext z i; rw [transformT2StateVec_def, Pi.neg_apply, transformT2StateVec_def]
    fin_cases i <;> simp [Y₁]
  have hstate_eq_t2 : ∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ₃ δa₃ z =
      transformT2StateVec Y₁ z := by
    intro z hz
    rw [← pdeEigenmodeStateVec_eq_of_eqOn_ne_zero hρ_eq ha_eq hz,
      densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ]
    have hc := congrFun (pdeEigenmodeStateVec_transformT2 κ (densityS1 (1 - α) κ)
      (fun u ↦ Y₁ u 0) (fun u ↦ Y₁ u 2)) z
    dsimp only [δρ_t2, δa_t2]
    rw [hc, transformT2StateVec_def, transformT2StateVec_def, hstate_Y₁ (-z) (neg_ne_zero.mpr hz)]
  have hvec_deriv : ∀ z ≠ 0, transformT2StateVec Y₁ z =
      ![((deriv (densityS3 α κ) z : ℝ) : ℂ),
        ((deriv (velocityS3 α κ) z : ℝ) : ℂ),
        ((deriv (polarityS3 α κ) z : ℝ) : ℂ)] := by
    intro z hz; ext i; fin_cases i
    · rw [transformT2StateVec_def]
      have h := hρ_eq z hz; dsimp only [δρ_t2] at h
      rwa [transformT2PerturbDensity_def] at h
    · rw [transformT2StateVec_def]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Y₁,
        Pi.neg_apply, neg_neg]
      rw [funext (velocityS3_def α κ), deriv_const_sub, deriv_comp_neg, neg_neg]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hnz : 0 < -z := neg_pos.mpr hlt
        have hdV : HasDerivAt (waveVelocity (speedS1 (1 - α) κ) (densityS1 (1 - α) κ)) 0 (-z) := by
          simpa using hasDerivAt_waveVelocity (s := speedS1 (1 - α) κ)
            (densityS1_pos hα'₀ hα'₁ hκ (-z)).ne' (hasDerivAt_densityS1_of_gt hnz)
        rw [translationalModeS1_def, ite_eq_right (not_lt.mpr hnz.le), hdV.deriv]; simp
      · have hnz : -z < 0 := neg_neg_of_pos hgt
        have hdV := hasDerivAt_waveVelocity (s := speedS1 (1 - α) κ)
          (densityS1_pos hα'₀ hα'₁ hκ (-z)).ne' (hasDerivAt_densityS1_of_lt hκ hnz)
        rw [translationalModeS1_def, ite_eq_left hnz, translationalModeS1Neg_def, hdV.deriv,
          ← (hasDerivAt_densityS1_of_lt hκ hnz).deriv,
          deriv_densityS1Neg_eq_of_lt_zero hα'₀ hα'₁ hκ hnz,
          densityS1Neg_eq_densityS1_of_le_zero hα'₀ hα'₁ hκ hnz.le]; simp
    · rw [transformT2StateVec_def]
      have h := ha_eq z hz; dsimp only [δa_t2] at h
      rwa [transformT2PerturbPolarity_def] at h
  have hLp₃ : MemLp (pdeEigenmodeStateVec κ (densityS3 α κ) δρ₃ δa₃) 2 volume := by
    have hLp_Y₁ : MemLp (transformT2StateVec Y₁) 2 volume :=
      memLp_two_transformT2StateVec_iff.mpr (memLp_two_translationalModeS1 hα'₀ hα'₁ hκ).neg
    have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
    refine hLp_Y₁.ae_eq ?_
    filter_upwards [hne_ae] with z hz; exact (hstate_eq_t2 z hz).symm
  have hne₃ : ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ₃ δa₃ z ≠ 0 := by
    refine ⟨-1, by norm_num, fun h0 ↦ ?_⟩
    have h2 := congrFun ((hstate_eq_t2 (-1) (by norm_num)).symm.trans h0) 2
    rw [hvec_deriv (-1) (by norm_num)] at h2
    simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.zero_apply, Complex.ofReal_eq_zero] at h2
    rw [polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ,
      funext (transformT2WavePolarity_def (polarityS1 (1 - α) κ)),
      deriv_const_sub, deriv_comp_neg, neg_neg] at h2
    exact (deriv_polarityS1_pos hα'₀ hα'₁ hκ (- -1)).ne' h2
  exact ⟨hpde₃, hLp₃, fun z hz ↦ by rw [hstate_eq_t2 z hz, hY₁_t2]; rfl,
    fun z hz ↦ (hstate_eq_t2 z hz).trans (hvec_deriv z hz), hne₃⟩

/-- **Two-way $L^2(\mathbb{R})$ PDE point-spectrum characterization for Wave S3**: for
$\alpha \in (0, 1)$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, wave S3 at $(\alpha, \kappa)$
admits a nontrivial $L^2(\mathbb{R})$ linearised PDE eigenmode at $\zeta$ if and only if
`evansFunctionS1 (1 - α) κ ζ = 0`. -/
theorem exists_memLp_pdeEigenmode_S3_iff_evansFunctionS1_eq_zero {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS3 α κ) κ (densityS3 α κ) (polarityS3 α κ)
        (velocityS3 α κ) ζ δρ δa ∧
      MemLp (pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa) 2 volume ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa z ≠ 0) ↔
    evansFunctionS1 (1 - α) κ ζ = 0 := by
  rw [evansFunctionS1_eq_zero_iff_exists_memLp_pdeEigenmode (sub_pos.mpr hα₁) (by linarith) hκ hζ]
  constructor
  · rintro ⟨δρ, δa, hpde, hLp, z₀, hz₀, hyz₀⟩
    rw [pdeEigenmodeStateVec_S3_eq hα₀ hα₁ hκ δρ δa] at hLp hyz₀
    refine ⟨transformT2PerturbDensity δρ, transformT2PerturbPolarity δa,
      (isLinearizedPDEEigenmode_S3_iff_S1 hα₀ hα₁ hκ ζ δρ δa).mp hpde,
      memLp_two_transformT2StateVec_iff.mp hLp, -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    rwa [← norm_ne_zero_iff, ← norm_transformT2StateVec, norm_ne_zero_iff]
  · rintro ⟨δρ₁, δa₁, hpde₁, hLp₁, z₀, hz₀, hyz₀⟩
    let δρ := transformT2PerturbDensity δρ₁
    let δa := transformT2PerturbPolarity δa₁
    refine ⟨δρ, δa, ?_, ?_, -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    · rw [isLinearizedPDEEigenmode_S3_iff_S1 hα₀ hα₁ hκ]; simpa [δρ, δa] using hpde₁
    · rw [pdeEigenmodeStateVec_S3_eq hα₀ hα₁ hκ δρ δa]
      simpa [δρ, δa] using memLp_two_transformT2StateVec_iff.mpr hLp₁
    · rw [pdeEigenmodeStateVec_S3_eq hα₀ hα₁ hκ δρ δa, ← norm_ne_zero_iff,
        norm_transformT2StateVec, neg_neg, norm_ne_zero_iff]
      simpa [δρ, δa] using hyz₀

/-- **Two-way bounded PDE point-spectrum characterization for Wave S3**: for $\alpha \in (0, 1)$,
$\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, wave S3 at $(\alpha, \kappa)$ admits a nontrivial
bounded linearised PDE eigenmode at $\zeta$ if and only if `evansFunctionS1 (1 - α) κ ζ = 0`. -/
theorem exists_bdd_pdeEigenmode_S3_iff_evansFunctionS1_eq_zero {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS3 α κ) κ (densityS3 α κ) (polarityS3 α κ)
        (velocityS3 α κ) ζ δρ δa ∧
      (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa z‖ ≤ B) ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa z ≠ 0) ↔
    evansFunctionS1 (1 - α) κ ζ = 0 := by
  rw [evansFunctionS1_eq_zero_iff_exists_bdd_pdeEigenmode (sub_pos.mpr hα₁) (by linarith) hκ hζ]
  constructor
  · rintro ⟨δρ, δa, hpde, ⟨B, hB⟩, z₀, hz₀, hyz₀⟩
    rw [pdeEigenmodeStateVec_S3_eq hα₀ hα₁ hκ δρ δa] at hB hyz₀
    refine ⟨transformT2PerturbDensity δρ, transformT2PerturbPolarity δa,
      (isLinearizedPDEEigenmode_S3_iff_S1 hα₀ hα₁ hκ ζ δρ δa).mp hpde, ⟨B, fun z hz ↦ ?_⟩,
      -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    · have hb := hB (-z) (neg_ne_zero.mpr hz)
      rwa [norm_transformT2StateVec, neg_neg] at hb
    · rwa [← norm_ne_zero_iff, ← norm_transformT2StateVec, norm_ne_zero_iff]
  · rintro ⟨δρ₁, δa₁, hpde₁, ⟨B, hB₁⟩, z₀, hz₀, hyz₀⟩
    let δρ := transformT2PerturbDensity δρ₁
    let δa := transformT2PerturbPolarity δa₁
    refine ⟨δρ, δa, ?_, ⟨B, fun z hz ↦ ?_⟩, -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    · rw [isLinearizedPDEEigenmode_S3_iff_S1 hα₀ hα₁ hκ]; simpa [δρ, δa] using hpde₁
    · rw [pdeEigenmodeStateVec_S3_eq hα₀ hα₁ hκ δρ δa, norm_transformT2StateVec]
      simpa [δρ, δa] using hB₁ (-z) (neg_ne_zero.mpr hz)
    · rw [pdeEigenmodeStateVec_S3_eq hα₀ hα₁ hκ δρ δa, ← norm_ne_zero_iff,
        norm_transformT2StateVec, neg_neg, norm_ne_zero_iff]
      simpa [δρ, δa] using hyz₀

/-- **$C_2$ Argument Principle Spectral-Stability Theorem for Depolarisation Wave S3**:
let $\alpha \in (0, 1)$, $\kappa > 0$, and $0 < r_i < r_o$. Suppose `evansFunctionS1 (1 - α) κ`
avoids $0$ along `contourC2 r_i r_o` and its logarithmic-derivative contour integral along
`contourC2 r_i r_o` equals $0$. Then for every $\zeta \in \mathrm{openHalfAnnulusC2}(r_i, r_o)$:
1. `evansFunctionS1 (1 - α) κ ζ ≠ 0`;
2. Wave S3 at $(\alpha, \kappa)$ admits **no** nontrivial $L^2(\mathbb{R})$ linearised PDE
   eigenmode at $\zeta$;
3. Wave S3 at $(\alpha, \kappa)$ admits **no** nontrivial bounded linearised PDE eigenmode at
   $\zeta$. -/
theorem waveS3_contourC2_no_pdeEigenmode {α κ r_i r_o : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hri : 0 < r_i) (hio : r_i < r_o)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i)),
      evansFunctionS1 (1 - α) κ (contourC2 r_i r_o t) ≠ 0)
    (harg : ∫ t in (0 : ℝ)..(2 * Real.pi + 2 * (r_o - r_i)),
      deriv (contourC2 r_i r_o) t •
        logDeriv (evansFunctionS1 (1 - α) κ) (contourC2 r_i r_o t) = 0) :
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS1 (1 - α) κ ζ ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS3 α κ) κ (densityS3 α κ) (polarityS3 α κ)
          (velocityS3 α κ) ζ δρ δa ∧
        MemLp (pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa) 2 volume ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa z ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS3 α κ) κ (densityS3 α κ) (polarityS3 α κ)
          (velocityS3 α κ) ζ δρ δa ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa z‖ ≤ B) ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS3 α κ) δρ δa z ≠ 0) := by
  have hno_zeros := (evansFunctionS1_contourC2_no_eigenmode (sub_pos.mpr hα₁) (by linarith) hκ hri
    hio havoid harg).1
  refine ⟨hno_zeros, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_⟩
  · have hre : 0 < ζ.re := (mem_openHalfAnnulusC2_iff.mp hζ).1
    exact (exists_memLp_pdeEigenmode_S3_iff_evansFunctionS1_eq_zero hα₀ hα₁ hκ hre).mp hex
  · have hre : 0 < ζ.re := (mem_openHalfAnnulusC2_iff.mp hζ).1
    exact (exists_bdd_pdeEigenmode_S3_iff_evansFunctionS1_eq_zero hα₀ hα₁ hκ hre).mp hex

end Papers.arxiv_2103_00756

end
