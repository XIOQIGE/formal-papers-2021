module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.ODE.Inhomogeneous

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Mass-Spring-Damper Co-Simulation Test Case with Direct Feedthrough

Formalization of Sections 5.1–5.2 of Y. Eguillon, B. Lacabanne, and D. Tromeur-Dervout,
*IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc* (`arXiv:2101.04485`),
analyzing a two-subsystem mechanical co-simulation benchmark with bilateral direct feedthrough,
its monolithic elimination, and the spectral radius threshold of its fixed-point Jacobian. See
`Papers/arxiv-2101.04485/BenchmarkBridge.lean` for Section 5.3 parameter regimes and the bridge to
`Papers.«arxiv-2101.04485».ExplicitSystem`, `IsExtendedStep`, and `HasFDerivAt`.

## Main declarations

- **Predefined smooth force (Eq. (29))**:
  `Papers.«arxiv-2101.04485».predefinedForce`, `predefinedForce_def`, `predefinedForceExt`,
  `predefinedForceExt_def`, `predefinedForce_eq_ext`, `predefinedForce_zero`,
  `predefinedForce_eq_zero_of_ge_two`, `predefinedForce_pos_of_mem_Ico`,
  `predefinedForce_mem_Icc`, `predefinedForce_antitoneOn`, `contDiff_predefinedForceExt`,
  `contDiffOn_predefinedForce`, `contDiffOn_predefinedForce_Icc`.
- **Parameters, coupled ODEs, and monolithic elimination (Table 1, Eqs. (30)–(32))**:
  `Papers.«arxiv-2101.04485».TestCaseParams`, `defaultParams`,
  `sys1A`–`sys2D` (`sys1A_def`, `sys1B_def`, `*_apply_*`),
  `coupled_stateSpace_iff_newton_constitutive`, `algebraicLoop_unique_iff`, `monolithicMatrix`,
  `monolithicMatrix_def`, `monolithic_elimination_eq`, `existsUnique_monolithic_solution`,
  `existsUnique_monolithic_solution_predefinedForce`, `existsUnique_sys1_solution`,
  `existsUnique_sys2_solution`.
- **Fixed-point Jacobian spectrum, spectral radius, and convergence threshold (Eqs. (33)–(35))**:
  `Papers.«arxiv-2101.04485».feedthroughBlock`,
  `feedthroughBlock_def`, `fixedPointJacobian`, `fixedPointJacobian_def`,
  `charpoly_feedthroughBlock`, `charpoly_fixedPointJacobian`,
  `det_one_sub_smul_fixedPointJacobian`, `charpoly_fixedPointJacobian_complex`,
  `rootMultiplicity_*_fixedPointJacobian`, `spectrum_fixedPointJacobian`,
  `spectralRadius_fixedPointJacobian*`, `one_le_spectralRadius_fixedPointJacobian_iff`,
  `isUnit_one_sub_fixedPointJacobian`, `forall_tendsto_fixedPoint_iterate_iff`.

## Source correspondence

- Section 5 / Section 5.1:
  - Table 1: `Papers.«arxiv-2101.04485».TestCaseParams`,
    `Papers.«arxiv-2101.04485».defaultParams`.
  - Eq. (29): `Papers.«arxiv-2101.04485».predefinedForce`,
    `Papers.«arxiv-2101.04485».predefinedForceExt`, `predefinedForce_eq_ext`,
    `predefinedForce_zero`, `predefinedForce_eq_zero_of_ge_two`,
    `predefinedForce_pos_of_mem_Ico`, `predefinedForce_mem_Icc`, `predefinedForce_antitoneOn`,
    `contDiff_predefinedForceExt`, `contDiffOn_predefinedForce`, `contDiffOn_predefinedForce_Icc`.
- Section 5.2:
  - Eqs. (30)–(32):
    `Papers.«arxiv-2101.04485».sys1A`–`sys2D`, `coupled_stateSpace_iff_newton_constitutive`,
    `algebraicLoop_unique_iff`, `monolithicMatrix`, `monolithic_elimination_eq`,
    `existsUnique_monolithic_solution`, `existsUnique_monolithic_solution_predefinedForce`,
    `existsUnique_sys1_solution`, `existsUnique_sys2_solution`.
  - Eq. (33): `Papers.«arxiv-2101.04485».feedthroughBlock`,
    `fixedPointJacobian`, `charpoly_feedthroughBlock`, `charpoly_fixedPointJacobian`,
    `det_one_sub_smul_fixedPointJacobian`.
  - Eq. (34): `Papers.«arxiv-2101.04485».charpoly_fixedPointJacobian_complex`,
    `rootMultiplicity_zero_fixedPointJacobian`, `rootMultiplicity_I_mul_fixedPointJacobian`,
    `rootMultiplicity_neg_I_mul_fixedPointJacobian`, `spectrum_fixedPointJacobian`.
  - Eq. (35): `Papers.«arxiv-2101.04485».spectralRadius_fixedPointJacobian`,
    `spectralRadius_fixedPointJacobian_lt_one_iff`, `one_le_spectralRadius_fixedPointJacobian_iff`,
    `isUnit_one_sub_fixedPointJacobian`, `forall_tendsto_fixedPoint_iterate_iff`.

## Formalization notes

In `arXiv:2101.04485v1` (Eq. (33), lines 1074–1097), the
displayed matrix `Papers.«arxiv-2101.04485».fixedPointJacobian p L` is the exact Jacobian of the
instantaneous / $\delta t \to 0$ frozen-state feedthrough map
`Papers.«arxiv-2101.04485».testCaseInstantZeta`
(`Papers.«arxiv-2101.04485».hasFDerivAt_testCaseFixedPoint_outCoords`), whereas for finite-step
$\Psi_\tau$ on any replay step of length $h > 0$, ODE integration in $(S_2)$ yields nonzero $x_C$
sensitivities $\partial x_C / \partial f_C = h / (2 D_D)$ and
$\partial x_C / \partial \dot{f}_C = -h^2 / (12 D_D)$; see
`Papers/arxiv-2101.04485/FiniteStep.lean` and `Papers/arxiv-2101.04485/README.md`.
-/

namespace Papers.arxiv_2101_04485

open Filter Matrix Polynomial
open scoped ENNReal Topology ContDiff

public section

/-! ### 1. Predefined smooth force $f_L$ -/

/-- The predefined external force $f_L(t)$ acting on the mass in subsystem $(S_1)$, given by
`5 / exp (-1) * exp (((t / 2) ^ 2 - 1)⁻¹)` for `t < 2` and `0` for `2 ≤ t`. -/
noncomputable def predefinedForce (t : ℝ) : ℝ :=
  if t < 2 then (5 / Real.exp (-1)) * Real.exp (((t / 2) ^ 2 - 1)⁻¹) else 0

/-- Definitional expansion of `Papers.«arxiv-2101.04485».predefinedForce`. -/
theorem predefinedForce_def (t : ℝ) :
    predefinedForce t =
      if t < 2 then (5 / Real.exp (-1)) * Real.exp (((t / 2) ^ 2 - 1)⁻¹) else 0 := by
  rfl

/-- Globally smooth bump extension of `predefinedForce` to all of `ℝ` via `expNegInvGlue`. -/
noncomputable def predefinedForceExt (t : ℝ) : ℝ :=
  5 * Real.exp 1 * expNegInvGlue (1 - (t / 2) ^ 2)

/-- Definitional expansion of `Papers.«arxiv-2101.04485».predefinedForceExt`. -/
theorem predefinedForceExt_def (t : ℝ) :
    predefinedForceExt t = 5 * Real.exp 1 * expNegInvGlue (1 - (t / 2) ^ 2) := by
  rfl

/-- On `(-2, ∞)` (and in particular on `[0, ∞)` and `[0, 10]`), `predefinedForce` agrees with its
globally smooth extension `predefinedForceExt`. -/
theorem predefinedForce_eq_ext {t : ℝ} (ht : -2 < t) :
    predefinedForce t = predefinedForceExt t := by
  rw [predefinedForce_def, predefinedForceExt_def]
  by_cases h2 : t < 2
  · have hpos : 0 < 1 - (t / 2) ^ 2 := by nlinarith
    have hexp : 5 / Real.exp (-1) = 5 * Real.exp 1 := by
      rw [Real.exp_neg, div_inv_eq_mul]
    have harg : ((t / 2) ^ 2 - 1)⁻¹ = -(1 - (t / 2) ^ 2)⁻¹ := by
      rw [← inv_neg, neg_sub]
    simp only [h2, ↓reduceIte, expNegInvGlue, not_le.mpr hpos, hexp, harg]
  · have hnonpos : 1 - (t / 2) ^ 2 ≤ 0 := by nlinarith
    simp only [h2, ↓reduceIte, expNegInvGlue.zero_of_nonpos hnonpos, mul_zero]

/-- At initial time `t = 0`, the predefined force equals `5`. -/
@[simp, grind =]
theorem predefinedForce_zero : predefinedForce 0 = 5 := by
  rw [predefinedForce_def]
  simp [Real.exp_neg]

/-- For `t ≥ 2`, the predefined force vanishes identically. -/
theorem predefinedForce_eq_zero_of_ge_two {t : ℝ} (ht : 2 ≤ t) :
    predefinedForce t = 0 := by
  rw [predefinedForce_def, ite_eq_right_iff]
  intro hlt
  exact (not_lt.mpr ht hlt).elim

/-- For `0 ≤ t < 2`, the predefined force is strictly positive. -/
theorem predefinedForce_pos_of_mem_Ico {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    0 < predefinedForce t := by
  rw [predefinedForce_eq_ext (by linarith), predefinedForceExt_def]
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos 1))
    (expNegInvGlue.pos_of_pos (by nlinarith))

/-- On `[0, ∞)`, `predefinedForce` is antitone (nonincreasing). -/
theorem predefinedForce_antitoneOn : AntitoneOn predefinedForce (Set.Ici 0) := by
  intro s hs t ht hst
  rw [Set.mem_Ici] at hs ht
  rw [predefinedForce_eq_ext (by linarith), predefinedForce_eq_ext (by linarith),
    predefinedForceExt_def, predefinedForceExt_def]
  refine mul_le_mul_of_nonneg_left (expNegInvGlue.monotone ?_)
    (mul_nonneg (by norm_num) (Real.exp_pos 1).le)
  nlinarith

/-- For every `t ≥ 0`, `predefinedForce t` lies in `[0, 5]`. -/
theorem predefinedForce_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    predefinedForce t ∈ Set.Icc (0 : ℝ) 5 := by
  refine ⟨?_, ?_⟩
  · rw [predefinedForce_eq_ext (by linarith), predefinedForceExt_def]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) (expNegInvGlue.nonneg _)
  · simpa [predefinedForce_zero] using
      predefinedForce_antitoneOn (Set.self_mem_Ici) ht ht

/-- The global extension `predefinedForceExt` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_predefinedForceExt : ContDiff ℝ ∞ predefinedForceExt := by
  unfold predefinedForceExt
  refine contDiff_const.mul (expNegInvGlue.contDiff.comp ?_)
  exact contDiff_const.sub ((contDiff_id.div_const 2).pow 2)

/-- `predefinedForce` is infinitely differentiable (`C^∞`) on `(-2, ∞)`. -/
theorem contDiffOn_predefinedForce : ContDiffOn ℝ ∞ predefinedForce (Set.Ioi (-2)) := by
  refine contDiff_predefinedForceExt.contDiffOn.congr fun t ht ↦ ?_
  exact predefinedForce_eq_ext ht

/-- `predefinedForce` is infinitely differentiable (`C^∞`) on the simulation interval `[0, 10]`. -/
theorem contDiffOn_predefinedForce_Icc : ContDiffOn ℝ ∞ predefinedForce (Set.Icc 0 10) :=
  contDiffOn_predefinedForce.mono fun _ ht ↦ by
    rw [Set.mem_Ioi]; linarith [ht.1]

/-! ### 2. Test-case parameters, coupled ODEs, and monolithic elimination -/

/-- Physical parameters `(M_L, K_{SD}, D_{SD}, D_D)` of the mass-spring-damper co-simulation
test case, all strictly positive. -/
@[ext]
structure TestCaseParams where
  /-- Mass $M_L$ of the body in subsystem $(S_1)$. -/
  mL : ℝ
  /-- Spring stiffness $K_{SD}$ of the spring in subsystem $(S_1)$. -/
  kSD : ℝ
  /-- Damping coefficient $D_{SD}$ of the damper in subsystem $(S_1)$. -/
  dSD : ℝ
  /-- Damping coefficient $D_D$ of the reaction damper in subsystem $(S_2)$. -/
  dD : ℝ
  /-- Strict positivity of the body mass $M_L > 0$. -/
  mL_pos : 0 < mL
  /-- Strict positivity of the spring stiffness $K_{SD} > 0$. -/
  kSD_pos : 0 < kSD
  /-- Strict positivity of the internal damping $D_{SD} > 0$. -/
  dSD_pos : 0 < dSD
  /-- Strict positivity of the reaction damping $D_D > 0$. -/
  dD_pos : 0 < dD

/-- Standard test-case parameters with `M_L = 1`, `K_{SD} = 1`, `D_{SD} = 1`, and variable
reaction damper rating `D_D > 0`. -/
@[expose] def defaultParams (dD : ℝ) (hdD : 0 < dD) : TestCaseParams where
  mL := 1
  kSD := 1
  dSD := 1
  dD := dD
  mL_pos := zero_lt_one
  kSD_pos := zero_lt_one
  dSD_pos := zero_lt_one
  dD_pos := hdD

@[simp, grind =] theorem defaultParams_mL (dD : ℝ) (hdD : 0 < dD) :
    (defaultParams dD hdD).mL = 1 := by rfl
@[simp, grind =] theorem defaultParams_kSD (dD : ℝ) (hdD : 0 < dD) :
    (defaultParams dD hdD).kSD = 1 := by rfl
@[simp, grind =] theorem defaultParams_dSD (dD : ℝ) (hdD : 0 < dD) :
    (defaultParams dD hdD).dSD = 1 := by rfl
@[simp, grind =] theorem defaultParams_dD (dD : ℝ) (hdD : 0 < dD) :
    (defaultParams dD hdD).dD = dD := by rfl

/-- State matrix $A_1 \in \mathbb{R}^{2 \times 2}$ of subsystem $(S_1)$ acting on `(v_L, x_L)`. -/
noncomputable def sys1A (p : TestCaseParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -p.dSD / p.mL
    | 0, 1 => -p.kSD / p.mL
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional expansion of `Papers.«arxiv-2101.04485».sys1A`. -/
theorem sys1A_def (p : TestCaseParams) :
    sys1A p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -p.dSD / p.mL
        | 0, 1 => -p.kSD / p.mL
        | 1, 0 => 1
        | 1, 1 => 0 := by
  rfl

@[simp, grind =] theorem sys1A_apply_zero_zero (p : TestCaseParams) :
    sys1A p 0 0 = -p.dSD / p.mL := by rfl
@[simp, grind =] theorem sys1A_apply_zero_one (p : TestCaseParams) :
    sys1A p 0 1 = -p.kSD / p.mL := by rfl
@[simp, grind =] theorem sys1A_apply_one_zero (p : TestCaseParams) :
    sys1A p 1 0 = 1 := by rfl
@[simp, grind =] theorem sys1A_apply_one_one (p : TestCaseParams) :
    sys1A p 1 1 = 0 := by rfl

/-- Input matrix $B_1 \in \mathbb{R}^{2 \times 2}$ of subsystem $(S_1)$ acting on `(v_C, x_C)`. -/
noncomputable def sys1B (p : TestCaseParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.dSD / p.mL
    | 0, 1 => p.kSD / p.mL
    | 1, 0 => 0
    | 1, 1 => 0

/-- Definitional expansion of `Papers.«arxiv-2101.04485».sys1B`. -/
theorem sys1B_def (p : TestCaseParams) :
    sys1B p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => p.dSD / p.mL
        | 0, 1 => p.kSD / p.mL
        | 1, 0 => 0
        | 1, 1 => 0 := by
  rfl

@[simp, grind =] theorem sys1B_apply_zero_zero (p : TestCaseParams) :
    sys1B p 0 0 = p.dSD / p.mL := by rfl
@[simp, grind =] theorem sys1B_apply_zero_one (p : TestCaseParams) :
    sys1B p 0 1 = p.kSD / p.mL := by rfl
@[simp, grind =] theorem sys1B_apply_one_zero (p : TestCaseParams) :
    sys1B p 1 0 = 0 := by rfl
@[simp, grind =] theorem sys1B_apply_one_one (p : TestCaseParams) :
    sys1B p 1 1 = 0 := by rfl

/-- Output state matrix $C_1 \in \mathbb{R}^{1 \times 2}$ of subsystem $(S_1)$ for `f_C`. -/
@[expose] def sys1C (p : TestCaseParams) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ match j with
    | 0 => p.dSD
    | 1 => p.kSD

/-- Definitional expansion of `Papers.«arxiv-2101.04485».sys1C`. -/
theorem sys1C_def (p : TestCaseParams) :
    sys1C p = Matrix.of fun _ j ↦ match j with
      | 0 => p.dSD
      | 1 => p.kSD := by
  rfl

@[simp, grind =] theorem sys1C_apply_zero (p : TestCaseParams) (i : Fin 1) :
    sys1C p i 0 = p.dSD := by rfl
@[simp, grind =] theorem sys1C_apply_one (p : TestCaseParams) (i : Fin 1) :
    sys1C p i 1 = p.kSD := by rfl

/-- Direct-feedthrough matrix $D_1 \in \mathbb{R}^{1 \times 2}$ of subsystem $(S_1)$ for `f_C`. -/
@[expose] def sys1D (p : TestCaseParams) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ match j with
    | 0 => -p.dSD
    | 1 => -p.kSD

/-- Definitional expansion of `Papers.«arxiv-2101.04485».sys1D`. -/
theorem sys1D_def (p : TestCaseParams) :
    sys1D p = Matrix.of fun _ j ↦ match j with
      | 0 => -p.dSD
      | 1 => -p.kSD := by
  rfl

@[simp, grind =] theorem sys1D_apply_zero (p : TestCaseParams) (i : Fin 1) :
    sys1D p i 0 = -p.dSD := by rfl
@[simp, grind =] theorem sys1D_apply_one (p : TestCaseParams) (i : Fin 1) :
    sys1D p i 1 = -p.kSD := by rfl

/-- State matrix $A_2 = (0) \in \mathbb{R}^{1 \times 1}$ of subsystem $(S_2)$ acting on `x_D`. -/
@[expose] def sys2A (_p : TestCaseParams) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 0

/-- Input matrix $B_2 = (1 / D_D) \in \mathbb{R}^{1 \times 1}$ of subsystem $(S_2)$ acting on
`f_C`. -/
@[expose] noncomputable def sys2B (p : TestCaseParams) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / p.dD

/-- Output state matrix $C_2 = (0, 1)^T \in \mathbb{R}^{2 \times 1}$ of subsystem $(S_2)$ for
`(v_C, x_C)`. -/
@[expose] def sys2C (_p : TestCaseParams) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with
    | 0 => 0
    | 1 => 1

/-- Direct-feedthrough matrix $D_2 = (1 / D_D, 0)^T \in \mathbb{R}^{2 \times 1}$ of subsystem
$(S_2)$ for `(v_C, x_C)`. -/
@[expose] noncomputable def sys2D (p : TestCaseParams) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with
    | 0 => 1 / p.dD
    | 1 => 0

@[simp, grind =] theorem sys2A_apply (p : TestCaseParams) (i j : Fin 1) : sys2A p i j = 0 := by rfl
@[simp, grind =] theorem sys2B_apply (p : TestCaseParams) (i j : Fin 1) :
    sys2B p i j = 1 / p.dD := by rfl
@[simp, grind =] theorem sys2C_apply_zero (p : TestCaseParams) (j : Fin 1) :
    sys2C p 0 j = 0 := by rfl
@[simp, grind =] theorem sys2C_apply_one (p : TestCaseParams) (j : Fin 1) :
    sys2C p 1 j = 1 := by rfl
@[simp, grind =] theorem sys2D_apply_zero (p : TestCaseParams) (j : Fin 1) :
    sys2D p 0 j = 1 / p.dD := by rfl
@[simp, grind =] theorem sys2D_apply_one (p : TestCaseParams) (j : Fin 1) :
    sys2D p 1 j = 0 := by rfl

/-- Algebraic equivalence between the coupled state-space representation `(S₁)` and `(S₂)` and
Newton's second law together with the spring-damper constitutive laws. -/
theorem coupled_stateSpace_iff_newton_constitutive (p : TestCaseParams)
    (vL xL xD dvL dxL dxD fL fC vC xC : ℝ) :
    ((![dvL, dxL] : Fin 2 → ℝ) =
        sys1A p *ᵥ ![vL, xL] + sys1B p *ᵥ ![vC, xC] + ![fL / p.mL, 0] ∧
      (![fC] : Fin 1 → ℝ) = sys1C p *ᵥ ![vL, xL] + sys1D p *ᵥ ![vC, xC] ∧
      (![dxD] : Fin 1 → ℝ) = sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC] ∧
      (![vC, xC] : Fin 2 → ℝ) = sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) ↔
    (let fSD := p.kSD * (xC - xL) + p.dSD * (vC - vL);
      dvL = (fL + fSD) * p.mL⁻¹ ∧
      dxL = vL ∧
      fC = -fSD ∧
      dxD = vC ∧
      vC = fC / p.dD ∧
      xC = xD) := by
  have hmL : p.mL ≠ 0 := p.mL_pos.ne'
  have hdD : p.dD ≠ 0 := p.dD_pos.ne'
  simp only [funext_iff, Fin.forall_fin_two, Fin.forall_fin_one, Pi.add_apply, mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, sys1A, sys1B, sys1C, sys1D, sys2A, sys2B, sys2C, sys2D,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨hdv, hdx⟩, hfC, hdxD, ⟨hvC, hxC⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdv]; field_simp [hmL]; ring
    · linarith
    · linarith
    · rw [hdxD, hvC]
    · rw [hvC]; ring
    · linarith
  · rintro ⟨hdv, hdx, hfC, hdxD, hvC, hxC⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
    · rw [hdv]; field_simp [hmL]; ring
    · linarith
    · linarith
    · rw [hdxD, hvC]; field_simp [hdD]; ring
    · rw [hvC]; ring
    · linarith

/-- Unique solution of the direct-feedthrough algebraic coupling loop between `(S₁)` and `(S₂)`
for any given states `(v_L, x_L, x_D)`. -/
theorem algebraicLoop_unique_iff (p : TestCaseParams) (vL xL xD fC vC xC : ℝ) :
    ((![fC] : Fin 1 → ℝ) = sys1C p *ᵥ ![vL, xL] + sys1D p *ᵥ ![vC, xC] ∧
      (![vC, xC] : Fin 2 → ℝ) = sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) ↔
    (fC = (p.dD / (p.dD + p.dSD)) * (p.dSD * vL + p.kSD * (xL - xD)) ∧
      vC = (1 / (p.dD + p.dSD)) * (p.dSD * vL + p.kSD * (xL - xD)) ∧
      xC = xD) := by
  have hdD : p.dD ≠ 0 := p.dD_pos.ne'
  have hsum : p.dD + p.dSD ≠ 0 := (add_pos p.dD_pos p.dSD_pos).ne'
  simp only [funext_iff, Fin.forall_fin_two, Fin.forall_fin_one, Pi.add_apply, mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, sys1C, sys1D, sys2C, sys2D, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨hfC, hvC, hxC⟩
    have hxC' : xC = xD := by linarith
    have hvC' : vC = fC / p.dD := by rw [hvC]; ring
    have hfC_eq : fC = (p.dD / (p.dD + p.dSD)) * (p.dSD * vL + p.kSD * (xL - xD)) := by
      rw [hxC', hvC'] at hfC
      have h1 : fC * (p.dD + p.dSD) = p.dD * (p.dSD * vL + p.kSD * (xL - xD)) := by
        have h2 := congr_arg (p.dD * ·) hfC
        field_simp [hdD] at h2
        linarith
      field_simp [hsum]
      linarith
    refine ⟨hfC_eq, ?_, hxC'⟩
    rw [hvC', hfC_eq]
    field_simp [hdD, hsum]
  · rintro ⟨hfC, hvC, hxC⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hfC, hvC, hxC]; field_simp [hsum]; ring
    · rw [hfC, hvC]; field_simp [hdD, hsum]; ring
    · linarith

/-- The $3 \times 3$ monolithic system matrix $A_{\mathrm{mono}}$ obtained by eliminating the
direct-feedthrough coupling variables `(f_C, v_C, x_C)` for state vector `(v_L, x_L, x_D)`. -/
noncomputable def monolithicMatrix (p : TestCaseParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(p.dD * p.dSD) / (p.mL * (p.dD + p.dSD))
    | 0, 1 => -(p.dD * p.kSD) / (p.mL * (p.dD + p.dSD))
    | 0, 2 => (p.dD * p.kSD) / (p.mL * (p.dD + p.dSD))
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, 2 => 0
    | 2, 0 => p.dSD / (p.dD + p.dSD)
    | 2, 1 => p.kSD / (p.dD + p.dSD)
    | 2, 2 => -p.kSD / (p.dD + p.dSD)

/-- Definitional expansion of `Papers.«arxiv-2101.04485».monolithicMatrix`. -/
theorem monolithicMatrix_def (p : TestCaseParams) :
    monolithicMatrix p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -(p.dD * p.dSD) / (p.mL * (p.dD + p.dSD))
        | 0, 1 => -(p.dD * p.kSD) / (p.mL * (p.dD + p.dSD))
        | 0, 2 => (p.dD * p.kSD) / (p.mL * (p.dD + p.dSD))
        | 1, 0 => 1
        | 1, 1 => 0
        | 1, 2 => 0
        | 2, 0 => p.dSD / (p.dD + p.dSD)
        | 2, 1 => p.kSD / (p.dD + p.dSD)
        | 2, 2 => -p.kSD / (p.dD + p.dSD) := by
  rfl

/-- Eliminating the coupling variables `(f_C, v_C, x_C)` from the coupled state-space system yields
the linear monolithic dynamics `z' = monolithicMatrix p *ᵥ z + (f_L / M_L, 0, 0)`. -/
theorem monolithic_elimination_eq (p : TestCaseParams)
    (vL xL xD dvL dxL dxD fL fC vC xC : ℝ)
    (h1 : (![dvL, dxL] : Fin 2 → ℝ) =
      sys1A p *ᵥ ![vL, xL] + sys1B p *ᵥ ![vC, xC] + ![fL / p.mL, 0])
    (h2 : (![fC] : Fin 1 → ℝ) = sys1C p *ᵥ ![vL, xL] + sys1D p *ᵥ ![vC, xC])
    (h3 : (![dxD] : Fin 1 → ℝ) = sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC])
    (h4 : (![vC, xC] : Fin 2 → ℝ) = sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) :
    (![dvL, dxL, dxD] : Fin 3 → ℝ) =
      monolithicMatrix p *ᵥ ![vL, xL, xD] + ![fL / p.mL, 0, 0] := by
  obtain ⟨hfC, hvC, hxC⟩ := (algebraicLoop_unique_iff p vL xL xD fC vC xC).mp ⟨h2, h4⟩
  have hmL : p.mL ≠ 0 := p.mL_pos.ne'
  have hdD : p.dD ≠ 0 := p.dD_pos.ne'
  have hsum : p.dD + p.dSD ≠ 0 := (add_pos p.dD_pos p.dSD_pos).ne'
  have hdvL := congr_fun h1 0
  have hdxL := congr_fun h1 1
  have hdxD := congr_fun h3 0
  simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    sys1A, sys1B, sys2A, sys2B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hdvL hdxL hdxD
  ext i
  fin_cases i
  · simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have h00 : monolithicMatrix p 0 0 = -(p.dD * p.dSD) / (p.mL * (p.dD + p.dSD)) := by rfl
    have h01 : monolithicMatrix p 0 1 = -(p.dD * p.kSD) / (p.mL * (p.dD + p.dSD)) := by rfl
    have h02 : monolithicMatrix p 0 2 = (p.dD * p.kSD) / (p.mL * (p.dD + p.dSD)) := by rfl
    change dvL = monolithicMatrix p 0 0 * vL + monolithicMatrix p 0 1 * xL +
      monolithicMatrix p 0 2 * xD + fL / p.mL
    rw [h00, h01, h02, hdvL, hvC, hxC]
    field_simp [hmL, hsum]
    ring
  · simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have h10 : monolithicMatrix p 1 0 = 1 := by rfl
    have h11 : monolithicMatrix p 1 1 = 0 := by rfl
    have h12 : monolithicMatrix p 1 2 = 0 := by rfl
    change dxL = monolithicMatrix p 1 0 * vL + monolithicMatrix p 1 1 * xL +
      monolithicMatrix p 1 2 * xD + 0
    rw [h10, h11, h12]
    linarith
  · simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have h20 : monolithicMatrix p 2 0 = p.dSD / (p.dD + p.dSD) := by rfl
    have h21 : monolithicMatrix p 2 1 = p.kSD / (p.dD + p.dSD) := by rfl
    have h22 : monolithicMatrix p 2 2 = -p.kSD / (p.dD + p.dSD) := by rfl
    change dxD = monolithicMatrix p 2 0 * vL + monolithicMatrix p 2 1 * xL +
      monolithicMatrix p 2 2 * xD + 0
    rw [h20, h21, h22, hdxD, hfC]
    field_simp [hdD, hsum]
    ring

/-- Global well-posedness of the monolithic test-case ODE: for any parameter set `p` and continuous
external force `f`, there exists a unique global trajectory `z : ℝ → Fin 3 → ℝ` starting at
`z 0 = 0` that satisfies `z'(t) = monolithicMatrix p *ᵥ z t + (f t / M_L, 0, 0)`. -/
theorem existsUnique_monolithic_solution (p : TestCaseParams) {f : ℝ → ℝ} (hf : Continuous f) :
    ∃! z : ℝ → Fin 3 → ℝ, z 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt z (monolithicMatrix p *ᵥ z t + ![f t / p.mL, 0, 0]) t := by
  let B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (monolithicMatrix p).mulVecLin.toContinuousLinearMap
  have hB : ∀ x : Fin 3 → ℝ, B x = monolithicMatrix p *ᵥ x := fun _ ↦ rfl
  let g : ℝ → Fin 3 → ℝ := fun t ↦ ![f t / p.mL, 0, 0]
  have hg : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hf.div_const p.mL
    · exact continuous_const
    · exact continuous_const
  simpa only [hB, g] using ContinuousLinearMap.existsUnique_hasDerivAt_add B hg 0 0

/-- Global well-posedness of the monolithic test-case ODE driven by the globally smooth predefined
force `predefinedForceExt` (which coincides with `predefinedForce` on `[0, 10]`). -/
theorem existsUnique_monolithic_solution_predefinedForce (p : TestCaseParams) :
    ∃! z : ℝ → Fin 3 → ℝ, z 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt z
        (monolithicMatrix p *ᵥ z t + ![predefinedForceExt t / p.mL, 0, 0]) t :=
  existsUnique_monolithic_solution p contDiff_predefinedForceExt.continuous

/-- Global well-posedness of subsystem `(S₁)`: for any continuous external force `fL`, continuous
input trajectory `u₁ : ℝ → Fin 2 → ℝ`, initial time `t₀`, and initial state `x₀`, subsystem `(S₁)`
admits a unique global ODE solution. -/
theorem existsUnique_sys1_solution (p : TestCaseParams) {fL : ℝ → ℝ} (hfL : Continuous fL)
    {u₁ : ℝ → Fin 2 → ℝ} (hu₁ : Continuous u₁) (x₀ : Fin 2 → ℝ) (t₀ : ℝ) :
    ∃! x : ℝ → Fin 2 → ℝ, x t₀ = x₀ ∧
      ∀ t : ℝ, HasDerivAt x
        (sys1A p *ᵥ x t + sys1B p *ᵥ u₁ t + ![fL t / p.mL, 0]) t := by
  let B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (sys1A p).mulVecLin.toContinuousLinearMap
  let B₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (sys1B p).mulVecLin.toContinuousLinearMap
  let g : ℝ → Fin 2 → ℝ := fun t ↦ B₁ (u₁ t) + ![fL t / p.mL, 0]
  have hg : Continuous g := by
    refine (B₁.continuous.comp hu₁).add (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact hfL.div_const p.mL
    · exact continuous_const
  have hB : ∀ x : Fin 2 → ℝ, B x = sys1A p *ᵥ x := fun _ ↦ rfl
  have hg_eq : ∀ t : ℝ, g t = sys1B p *ᵥ u₁ t + ![fL t / p.mL, 0] := fun _ ↦ rfl
  simpa only [hB, hg_eq, add_assoc] using
    ContinuousLinearMap.existsUnique_hasDerivAt_add B hg x₀ t₀

/-- Global well-posedness of subsystem `(S₂)`: for any continuous coupling force trajectory
`u₂ : ℝ → Fin 1 → ℝ`, initial time `t₀`, and initial state `x₀`, subsystem `(S₂)` admits a unique
global ODE solution. -/
theorem existsUnique_sys2_solution (p : TestCaseParams) {u₂ : ℝ → Fin 1 → ℝ}
    (hu₂ : Continuous u₂) (x₀ : Fin 1 → ℝ) (t₀ : ℝ) :
    ∃! x : ℝ → Fin 1 → ℝ, x t₀ = x₀ ∧
      ∀ t : ℝ, HasDerivAt x (sys2A p *ᵥ x t + sys2B p *ᵥ u₂ t) t := by
  let B : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := (sys2A p).mulVecLin.toContinuousLinearMap
  let B₂ : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := (sys2B p).mulVecLin.toContinuousLinearMap
  have hg : Continuous (fun t ↦ B₂ (u₂ t)) := B₂.continuous.comp hu₂
  have hB : ∀ x : Fin 1 → ℝ, B x = sys2A p *ᵥ x := fun _ ↦ rfl
  have hB₂ : ∀ t : ℝ, B₂ (u₂ t) = sys2B p *ᵥ u₂ t := fun _ ↦ rfl
  simpa only [hB, hB₂] using ContinuousLinearMap.existsUnique_hasDerivAt_add B hg x₀ t₀

/-! ### 3. Fixed-point Jacobian $J_{\Psi_\tau}$, eigenvalues, and spectral radius -/

/-- The $3 \times 3$ diagonal direct-feedthrough block of the fixed-point Jacobian $J_{\Psi_\tau}$
in coordinates `(f_C, v_C, x_C)`. -/
noncomputable def feedthroughBlock (p : TestCaseParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -p.dSD
    | 0, 2 => -p.kSD
    | 1, 0 => 1 / p.dD
    | _, _ => 0

/-- Definitional expansion of `Papers.«arxiv-2101.04485».feedthroughBlock`. -/
theorem feedthroughBlock_def (p : TestCaseParams) :
    feedthroughBlock p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => -p.dSD
        | 0, 2 => -p.kSD
        | 1, 0 => 1 / p.dD
        | _, _ => 0 := by
  rfl

@[simp, grind =] theorem feedthroughBlock_apply_zero_zero (p : TestCaseParams) :
    feedthroughBlock p 0 0 = 0 := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_zero_one (p : TestCaseParams) :
    feedthroughBlock p 0 1 = -p.dSD := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_zero_two (p : TestCaseParams) :
    feedthroughBlock p 0 2 = -p.kSD := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_one_zero (p : TestCaseParams) :
    feedthroughBlock p 1 0 = 1 / p.dD := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_one_one (p : TestCaseParams) :
    feedthroughBlock p 1 1 = 0 := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_one_two (p : TestCaseParams) :
    feedthroughBlock p 1 2 = 0 := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_two_zero (p : TestCaseParams) :
    feedthroughBlock p 2 0 = 0 := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_two_one (p : TestCaseParams) :
    feedthroughBlock p 2 1 = 0 := by rfl
@[simp, grind =] theorem feedthroughBlock_apply_two_two (p : TestCaseParams) :
    feedthroughBlock p 2 2 = 0 := by rfl

/-- The $6 \times 6$ block-lower-triangular Jacobian $J_{\Psi_\tau}$ of the extended fixed-point
callback $\Psi_\tau$ in coordinates `(f_C, v_C, x_C, \dot{f}_C, \dot{v}_C, \dot{x}_C)`, with
arbitrary lower-left derivative-retrieval block `L`. -/
noncomputable def fixedPointJacobian (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (feedthroughBlock p) 0 L (feedthroughBlock p)

/-- Definitional expansion of `Papers.«arxiv-2101.04485».fixedPointJacobian`. -/
theorem fixedPointJacobian_def (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    fixedPointJacobian p L =
      Matrix.fromBlocks (feedthroughBlock p) 0 L (feedthroughBlock p) := by
  rfl

@[simp, grind =] theorem fixedPointJacobian_apply_inl_inl (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    fixedPointJacobian p L (Sum.inl i) (Sum.inl j) = feedthroughBlock p i j := by rfl

@[simp, grind =] theorem fixedPointJacobian_apply_inl_inr (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    fixedPointJacobian p L (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem fixedPointJacobian_apply_inr_inl (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    fixedPointJacobian p L (Sum.inr i) (Sum.inl j) = L i j := by rfl

@[simp, grind =] theorem fixedPointJacobian_apply_inr_inr (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    fixedPointJacobian p L (Sum.inr i) (Sum.inr j) = feedthroughBlock p i j := by rfl

/-- Characteristic polynomial of the $3 \times 3$ direct-feedthrough block:
`χ(t) = t * (t ^ 2 + D_{SD} / D_D)`. -/
theorem charpoly_feedthroughBlock (p : TestCaseParams) :
    (feedthroughBlock p).charpoly = X * (X ^ 2 + C (p.dSD / p.dD)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.isValue,
    Fin.reduceEq, not_false_eq_true, feedthroughBlock, Matrix.of_apply, map_zero, map_neg,
    sub_zero, neg_neg, mul_zero, add_zero, neg_zero]
  rw [show (-C (1 / p.dD) : ℝ[X]) = C (-(1 / p.dD)) from C_neg.symm,
    show C p.dSD * C (-(1 / p.dD)) = C (-(p.dSD / p.dD)) by rw [← C_mul]; ring_nf, C_neg]
  ring

/-- Characteristic polynomial of the $6 \times 6$ fixed-point Jacobian $J_{\Psi_\tau}$:
`χ(t) = t ^ 2 * (t ^ 2 + D_{SD} / D_D) ^ 2`, independent of the lower-left block `L`. -/
theorem charpoly_fixedPointJacobian (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    (fixedPointJacobian p L).charpoly = X ^ 2 * (X ^ 2 + C (p.dSD / p.dD)) ^ 2 := by
  rw [fixedPointJacobian, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_feedthroughBlock]
  ring

/-- Determinant of the pencil `I_6 - t • J_{Ψ_τ}`:
`det (I_6 - t • J_{Ψ_τ}) = (1 + t ^ 2 * (D_{SD} / D_D)) ^ 2`, independent of `L`. -/
theorem det_one_sub_smul_fixedPointJacobian (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) :
    (1 - t • fixedPointJacobian p L).det = (1 + t ^ 2 * (p.dSD / p.dD)) ^ 2 := by
  have hblocks :
      1 - t • fixedPointJacobian p L =
        Matrix.fromBlocks (1 - t • feedthroughBlock p) 0 (-(t • L))
          (1 - t • feedthroughBlock p) := by
    ext (i | i) (j | j) <;> simp [fixedPointJacobian, Matrix.one_apply]
  have hdet3 : (1 - t • feedthroughBlock p).det = 1 + t ^ 2 * (p.dSD / p.dD) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, feedthroughBlock,
      Matrix.of_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, sub_zero,
      zero_sub]
    ring
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, hdet3]
  ring

/-- Complex factorization of the characteristic polynomial of `J_{Ψ_τ}`:
`χ(z) = z ^ 2 * (z - i ω) ^ 2 * (z + i ω) ^ 2` where `ω = √(D_{SD} / D_D)`. -/
theorem charpoly_fixedPointJacobian_complex (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    let freq : ℂ := ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)
    ((fixedPointJacobian p L).map Complex.ofReal).charpoly =
      X ^ 2 * (X - C (Complex.I * freq)) ^ 2 * (X + C (Complex.I * freq)) ^ 2 := by
  dsimp only
  set freq : ℂ := ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)
  have hfreq_sq : freq ^ 2 = ((p.dSD / p.dD : ℝ) : ℂ) := by
    dsimp only [freq]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg p.dSD_pos.le p.dD_pos.le)]
  have hI_sq : (Complex.I * freq) ^ 2 = -((p.dSD / p.dD : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, hfreq_sq, neg_one_mul]
  have hmap : ((fixedPointJacobian p L).map Complex.ofReal).charpoly =
      (fixedPointJacobian p L).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (fixedPointJacobian p L) Complex.ofRealHom
  have hcoe : ∀ r : ℝ, Complex.ofRealHom r = (r : ℂ) := fun _ ↦ rfl
  rw [hmap, charpoly_fixedPointJacobian]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, hcoe]
  have hquad :
      (X - C (Complex.I * freq)) * (X + C (Complex.I * freq)) =
        X ^ 2 + C ((p.dSD / p.dD : ℝ) : ℂ) := by
    calc
      (X - C (Complex.I * freq)) * (X + C (Complex.I * freq)) =
          X ^ 2 - (C (Complex.I * freq)) ^ 2 := by ring
      _ = X ^ 2 - C ((Complex.I * freq) ^ 2) := by rw [← map_pow]
      _ = X ^ 2 + C ((p.dSD / p.dD : ℝ) : ℂ) := by rw [hI_sq, map_neg, sub_neg_eq_add]
  calc
    X ^ 2 * (X ^ 2 + C ((p.dSD / p.dD : ℝ) : ℂ)) ^ 2 =
        X ^ 2 * ((X - C (Complex.I * freq)) * (X + C (Complex.I * freq))) ^ 2 := by rw [hquad]
    _ = X ^ 2 * (X - C (Complex.I * freq)) ^ 2 * (X + C (Complex.I * freq)) ^ 2 := by ring

private lemma freq_ne_zero (p : TestCaseParams) :
    ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos p.dSD_pos p.dD_pos)).ne'

private lemma I_mul_freq_ne_zero (p : TestCaseParams) :
    Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (freq_ne_zero p)

private lemma rootMultiplicity_fixedPointJacobian_eq (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) :
    let α : ℂ := Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)
    ((fixedPointJacobian p L).map Complex.ofReal).charpoly.rootMultiplicity z =
      2 * (if z = 0 then 1 else 0) +
        2 * (if z = α then 1 else 0) +
        2 * (if z = -α then 1 else 0) := by
  dsimp only
  set α : ℂ := Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)
  have hne : ((fixedPointJacobian p L).map Complex.ofReal).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_fixedPointJacobian_complex p L] at hne ⊢
  rw [Polynomial.rootMultiplicity_mul hne,
    Polynomial.rootMultiplicity_mul (left_ne_zero_of_mul hne)]
  have h1 : (X ^ 2 : ℂ[X]).rootMultiplicity z = 2 * (if z = 0 then 1 else 0) := by
    have hX2 : (X - C (0 : ℂ)) * (X - C 0) ≠ 0 := by
      simp [Polynomial.X_ne_zero]
    rw [show (X : ℂ[X]) ^ 2 = (X - C 0) * (X - C 0) by simp [sq],
      Polynomial.rootMultiplicity_mul hX2, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hz : z = 0 <;> simp [hz]
  have h2 : ((X - C α) ^ 2 : ℂ[X]).rootMultiplicity z = 2 * (if z = α then 1 else 0) := by
    have hne2 : (X - C α : ℂ[X]) * (X - C α) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero α) (Polynomial.X_sub_C_ne_zero α)
    rw [sq, Polynomial.rootMultiplicity_mul hne2, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hz : z = α <;> simp [hz]
  have h3 : ((X + C α) ^ 2 : ℂ[X]).rootMultiplicity z = 2 * (if z = -α then 1 else 0) := by
    rw [show (X + C α : ℂ[X]) = X - C (-α) by simp [sub_neg_eq_add]]
    have hne3 : (X - C (-α) : ℂ[X]) * (X - C (-α)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero (-α)) (Polynomial.X_sub_C_ne_zero (-α))
    rw [sq, Polynomial.rootMultiplicity_mul hne3, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hz : z = -α <;> simp [hz]
  rw [h1, h2, h3]

/-- The eigenvalue `0` of `J_{Ψ_τ}` has algebraic multiplicity `2`. -/
theorem rootMultiplicity_zero_fixedPointJacobian (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    ((fixedPointJacobian p L).map Complex.ofReal).charpoly.rootMultiplicity 0 = 2 := by
  have hα : Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ) ≠ 0 := I_mul_freq_ne_zero p
  rw [rootMultiplicity_fixedPointJacobian_eq]
  simp [hα, Ne.symm hα]

/-- The eigenvalue `+i √(D_{SD} / D_D)` of `J_{Ψ_τ}` has algebraic multiplicity `2`. -/
theorem rootMultiplicity_I_mul_fixedPointJacobian (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    ((fixedPointJacobian p L).map Complex.ofReal).charpoly.rootMultiplicity
      (Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)) = 2 := by
  set α : ℂ := Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)
  have hα : α ≠ 0 := I_mul_freq_ne_zero p
  have h2α : α ≠ -α := fun h ↦
    hα ((mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * α = 0)).resolve_left two_ne_zero)
  rw [rootMultiplicity_fixedPointJacobian_eq]
  simp [α, hα, h2α]

/-- The eigenvalue `-i √(D_{SD} / D_D)` of `J_{Ψ_τ}` has algebraic multiplicity `2`. -/
theorem rootMultiplicity_neg_I_mul_fixedPointJacobian (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    ((fixedPointJacobian p L).map Complex.ofReal).charpoly.rootMultiplicity
      (-(Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ))) = 2 := by
  set α : ℂ := Complex.I * ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)
  have hα : α ≠ 0 := I_mul_freq_ne_zero p
  have h2α : -α ≠ α := fun h ↦
    hα ((mul_eq_zero.mp (by linear_combination -h : (2 : ℂ) * α = 0)).resolve_left two_ne_zero)
  rw [rootMultiplicity_fixedPointJacobian_eq]
  simp [α, hα, h2α]

/-- The complex spectrum of `J_{Ψ_τ}` is `{0, +i √(D_{SD} / D_D), -i √(D_{SD} / D_D)}`. -/
theorem spectrum_fixedPointJacobian (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    let freq : ℂ := ((Real.sqrt (p.dSD / p.dD) : ℝ) : ℂ)
    spectrum ℂ ((fixedPointJacobian p L).map Complex.ofReal) =
      {0, Complex.I * freq, -(Complex.I * freq)} := by
  dsimp only
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_fixedPointJacobian_complex p L]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero,
    add_eq_zero_iff_eq_neg, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

/-- The spectral radius of `J_{Ψ_τ}` equals `√(D_{SD} / D_D)`. -/
theorem spectralRadius_fixedPointJacobian (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    spectralRadius ℂ ((fixedPointJacobian p L).map Complex.ofReal) =
      ENNReal.ofReal (Real.sqrt (p.dSD / p.dD)) := by
  set r : ℝ := Real.sqrt (p.dSD / p.dD)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  set α : ℂ := Complex.I * (r : ℂ)
  have hnormα : (‖α‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    congr 1
    simp [α, abs_of_nonneg hr]
  have hnormNegα : (‖-α‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [nnNorm_neg, hnormα]
  rw [spectralRadius_eq_of_unital, spectrum_fixedPointJacobian p L]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ?_
    rcases hz with rfl | rfl | rfl
    · simp
    · exact hnormα.le
    · exact hnormNegα.le
  · rw [← hnormα]
    exact le_iSup₂
      (f := fun k (_ : k ∈ ({0, α, -α} : Set ℂ)) ↦ (‖k‖₊ : ℝ≥0∞))
      α (by simp)

/-- Spectral-radius contraction threshold: `ρ(J_{Ψ_τ}) < 1` if and only if `D_{SD} < D_D`. -/
theorem spectralRadius_fixedPointJacobian_lt_one_iff (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    spectralRadius ℂ ((fixedPointJacobian p L).map Complex.ofReal) < 1 ↔ p.dSD < p.dD := by
  rw [spectralRadius_fixedPointJacobian p L, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.sqrt_lt' zero_lt_one, one_pow,
    div_lt_one p.dD_pos]

/-- Non-contraction threshold: `1 ≤ ρ(J_{Ψ_τ})` if and only if `D_D ≤ D_{SD}`. -/
theorem one_le_spectralRadius_fixedPointJacobian_iff (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    1 ≤ spectralRadius ℂ ((fixedPointJacobian p L).map Complex.ofReal) ↔ p.dD ≤ p.dSD := by
  rw [← not_lt, spectralRadius_fixedPointJacobian_lt_one_iff, not_lt]

/-- For every choice of positive parameters `p` and derivative-retrieval block `L`, the Jacobian
`I_6 - J_{Ψ_τ}` of the JFM residual callback `γ_τ = I - Ψ_τ` is nonsingular (even in the
non-contractant regime `D_D ≤ D_{SD}` where `ρ(J_{Ψ_τ}) ≥ 1`). -/
theorem isUnit_one_sub_fixedPointJacobian (p : TestCaseParams) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    IsUnit (1 - fixedPointJacobian p L) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet := det_one_sub_smul_fixedPointJacobian p L 1
  rw [one_smul, one_pow, one_mul] at hdet
  rw [hdet]
  have hpos : 0 < 1 + p.dSD / p.dD := add_pos zero_lt_one (div_pos p.dSD_pos p.dD_pos)
  exact pow_ne_zero 2 hpos.ne'

/-- Global convergence characterization for the linearized classical IFOSMONDI fixed-point
iteration: `z ↦ J_{Ψ_τ} z + b` converges to the unique fixed point `(I_6 - J_{Ψ_τ})⁻¹ b` for all
right-hand sides `b` and initial iterates `z₀` if and only if `D_{SD} < D_D`. -/
theorem forall_tendsto_fixedPoint_iterate_iff (p : TestCaseParams)
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ b z₀ : Fin 3 ⊕ Fin 3 → ℝ,
      Tendsto (fun k : ℕ ↦ (fun z ↦ fixedPointJacobian p L *ᵥ z + b)^[k] z₀) atTop
        (nhds ((1 - fixedPointJacobian p L)⁻¹ *ᵥ b))) ↔
      p.dSD < p.dD := by
  have hsplit : (1 - fixedPointJacobian p L).IsMatrixSplitting 1 (fixedPointJacobian p L) :=
    Matrix.isMatrixSplitting_iff.mpr ⟨isUnit_one, rfl⟩
  have hA : IsUnit (1 - fixedPointJacobian p L) := isUnit_one_sub_fixedPointJacobian p L
  have hstep : ∀ b : Fin 3 ⊕ Fin 3 → ℝ,
      Matrix.splittingStep (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
        (fixedPointJacobian p L) b = fun z ↦ fixedPointJacobian p L *ᵥ z + b := by
    intro b; ext z i
    simp [Matrix.splittingStep_def]
  have hconv := Matrix.forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    hsplit hA
  simp_rw [hstep, Matrix.splittingIterMatrix_one_left] at hconv
  exact hconv.trans (spectralRadius_fixedPointJacobian_lt_one_iff p L)

end

end Papers.arxiv_2101_04485
