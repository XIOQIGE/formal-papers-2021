module

public import Papers.arxiv_2101_04485.Callback
public import Papers.arxiv_2101_04485.TestCase

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases

/-!
# Benchmark Parameter Regimes and IFOSMONDI-JFM Framework Bridge

Formalization of Section 5.3 parameter regimes and the bridge instantiating the general
IFOSMONDI-JFM co-simulation formalism (`Papers.«arxiv-2101.04485».ExplicitSystem`,
`IsExtendedStep`, `jfmCallback`, `fixedPointCallback`, and exact Fréchet derivative `HasFDerivAt`)
for the mass-spring-damper test case of Y. Eguillon, B. Lacabanne, and D. Tromeur-Dervout,
*IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc* (`arXiv:2101.04485`).

## Main declarations

- **Concrete numerical parameter regimes (Section 5.3)**:
  `Papers.«arxiv-2101.04485».spectralRadius_defaultParams_four`,
  `spectralRadius_defaultParams_one`, `spectralRadius_defaultParams_noncontractant`,
  `spectralRadius_defaultParams_extreme`.
- **Bridge to the general IFOSMONDI-JFM framework**: `Papers.«arxiv-2101.04485».testCaseInDims`,
  `testCaseOutDims`, `testCasePhiMatrix`, `testCasePhiMatrix_def`,
  `isConnectionMatrix_testCasePhiMatrix`, `sys1ExplicitSystem`, `sys2ExplicitSystem`,
  `sys1ExtendedStep`, `sys2ExtendedStep`, `isExtendedStep_sys1`, `isExtendedStep_sys2`,
  `testCaseInstantZeta`, `jfmCallback_testCaseInstantZeta_eq_zero_iff`, `analyticDerivBlock`,
  `analyticDerivBlock_def`, `testCaseOutToInEquiv`, `toTestCaseIn`, `fromTestCaseIn`,
  `hasFDerivAt_testCaseFixedPoint_outCoords`.

## Source correspondence

- Section 5.3: `Papers.«arxiv-2101.04485».spectralRadius_defaultParams_four`,
  `spectralRadius_defaultParams_one`, `spectralRadius_defaultParams_noncontractant`,
  `spectralRadius_defaultParams_extreme`.
- Section 5.2:
  - Eqs. (30)–(32):
    `Papers.«arxiv-2101.04485».sys1ExplicitSystem`, `sys2ExplicitSystem`, `sys1ExtendedStep`,
    `sys2ExtendedStep`, `isExtendedStep_sys1`, `isExtendedStep_sys2`,
    `jfmCallback_testCaseInstantZeta_eq_zero_iff`.
  - Eq. (33): `Papers.«arxiv-2101.04485».analyticDerivBlock`,
    `hasFDerivAt_testCaseFixedPoint_outCoords`.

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

/-! ### 1. Concrete numerical parameter regimes from Section 5.3 -/

/-- Contractant regime (`D_D = 4`): `ρ(J_{Ψ_τ}) = 1 / 2 < 1`. -/
theorem spectralRadius_defaultParams_four (L : Matrix (Fin 3) (Fin 3) ℝ) :
    spectralRadius ℂ ((fixedPointJacobian (defaultParams 4 (by norm_num)) L).map Complex.ofReal) =
      ENNReal.ofReal (1 / 2) ∧
    spectralRadius ℂ ((fixedPointJacobian (defaultParams 4 (by norm_num)) L).map Complex.ofReal) <
      1 := by
  rw [spectralRadius_fixedPointJacobian]
  have hsqrt : Real.sqrt ((defaultParams 4 (by norm_num)).dSD /
      (defaultParams 4 (by norm_num)).dD) = 1 / 2 := by
    rw [defaultParams_dSD, defaultParams_dD,
      show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  refine ⟨rfl, ?_⟩
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  norm_num

/-- Critical regime (`D_D = 1`): `ρ(J_{Ψ_τ}) = 1`. -/
theorem spectralRadius_defaultParams_one (L : Matrix (Fin 3) (Fin 3) ℝ) :
    spectralRadius ℂ ((fixedPointJacobian (defaultParams 1 zero_lt_one) L).map Complex.ofReal) =
      1 := by
  rw [spectralRadius_fixedPointJacobian, defaultParams_dSD, defaultParams_dD, div_one,
    Real.sqrt_one, ENNReal.ofReal_one]

/-- Non-contractant regime (`D_D = 0.64 = 16 / 25`): `ρ(J_{Ψ_τ}) = 5 / 4 > 1`. -/
theorem spectralRadius_defaultParams_noncontractant (L : Matrix (Fin 3) (Fin 3) ℝ) :
    spectralRadius ℂ
        ((fixedPointJacobian (defaultParams (16 / 25) (by norm_num)) L).map Complex.ofReal) =
      ENNReal.ofReal (5 / 4) ∧
    1 < spectralRadius ℂ
        ((fixedPointJacobian (defaultParams (16 / 25) (by norm_num)) L).map Complex.ofReal) := by
  rw [spectralRadius_fixedPointJacobian]
  have hsqrt : Real.sqrt ((defaultParams (16 / 25) (by norm_num)).dSD /
      (defaultParams (16 / 25) (by norm_num)).dD) = 5 / 4 := by
    rw [defaultParams_dSD, defaultParams_dD,
      show (1 : ℝ) / (16 / 25) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  refine ⟨rfl, ?_⟩
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- Extreme non-contractant regime (`D_D = 0.01 = 1 / 100`): `ρ(J_{Ψ_τ}) = 10 > 1`. -/
theorem spectralRadius_defaultParams_extreme (L : Matrix (Fin 3) (Fin 3) ℝ) :
    spectralRadius ℂ
        ((fixedPointJacobian (defaultParams (1 / 100) (by norm_num)) L).map Complex.ofReal) =
      ENNReal.ofReal 10 ∧
    1 < spectralRadius ℂ
        ((fixedPointJacobian (defaultParams (1 / 100) (by norm_num)) L).map Complex.ofReal) := by
  rw [spectralRadius_fixedPointJacobian]
  have hsqrt : Real.sqrt ((defaultParams (1 / 100) (by norm_num)).dSD /
      (defaultParams (1 / 100) (by norm_num)).dD) = 10 := by
    rw [defaultParams_dSD, defaultParams_dD,
      show (1 : ℝ) / (1 / 100) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  refine ⟨rfl, ?_⟩
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-! ### 2. Instantiation of `ExplicitSystem`, extended step functions, and `HasFDerivAt` bridge -/

/-- The input dimensions `[2, 1]` of the two test-case subsystems: `(S₁)` takes `(v_C, x_C)` and
`(S₂)` takes `(f_C)`. -/
@[expose] def testCaseInDims : Fin 2 → ℕ := ![2, 1]

@[simp, grind =] theorem testCaseInDims_zero : testCaseInDims 0 = 2 := by rfl
@[simp, grind =] theorem testCaseInDims_one : testCaseInDims 1 = 1 := by rfl

/-- The output dimensions `[1, 2]` of the two test-case subsystems: `(S₁)` outputs `(f_C)` and
`(S₂)` outputs `(v_C, x_C)`. -/
@[expose] def testCaseOutDims : Fin 2 → ℕ := ![1, 2]

theorem testCaseOutDims_zero : testCaseOutDims 0 = 1 := by rfl
theorem testCaseOutDims_one : testCaseOutDims 1 = 2 := by rfl

@[simp, grind =] theorem totalDim_testCaseInDims : totalDim testCaseInDims = 3 := by
  rw [totalDim_def]; simp [testCaseInDims_zero, testCaseInDims_one]

@[simp, grind =] theorem totalDim_testCaseOutDims : totalDim testCaseOutDims = 3 := by
  rw [totalDim_def]; simp [testCaseOutDims_zero, testCaseOutDims_one]

/-- Connection matrix
`Φ : Matrix (Fin (totalDim testCaseOutDims)) (Fin (totalDim testCaseInDims)) ℝ`
routing `(S₁, S₂)` outputs `(f_C, v_C, x_C)` to inputs `(v_C, x_C, f_C)`. -/
def testCasePhiMatrix :
    Matrix (Fin (totalDim testCaseOutDims)) (Fin (totalDim testCaseInDims)) ℝ :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1)
    then 1 else 0

/-- Definitional expansion of `Papers.«arxiv-2101.04485».testCasePhiMatrix`. -/
theorem testCasePhiMatrix_def :
    testCasePhiMatrix =
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1)
        then 1 else 0 := by
  rfl

@[simp, grind =]
theorem testCasePhiMatrix_apply (i : Fin (totalDim testCaseOutDims))
    (j : Fin (totalDim testCaseInDims)) :
    testCasePhiMatrix i j =
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1)
      then 1 else 0 := by
  rfl

/-- `testCasePhiMatrix` satisfies `IsConnectionMatrix`. -/
theorem isConnectionMatrix_testCasePhiMatrix : IsConnectionMatrix testCasePhiMatrix := by
  rw [isConnectionMatrix_def]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro j
    fin_cases j
    · refine ⟨⟨1, by simp⟩, by simp, ?_⟩
      intro i hi
      fin_cases i <;> simp at hi ⊢
    · refine ⟨⟨2, by simp⟩, by simp, ?_⟩
      intro i hi
      fin_cases i <;> simp at hi ⊢
    · refine ⟨⟨0, by simp⟩, by simp, ?_⟩
      intro i hi
      fin_cases i <;> simp at hi ⊢

/-- Each output of `testCasePhiMatrix` connects to a unique input. -/
theorem testCasePhiMatrix_existsUnique_row (i : Fin (totalDim testCaseOutDims)) :
    ∃! j : Fin (totalDim testCaseInDims), testCasePhiMatrix i j = 1 := by
  fin_cases i
  · refine ⟨⟨2, by simp⟩, by simp, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj ⊢
  · refine ⟨⟨0, by simp⟩, by simp, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj ⊢
  · refine ⟨⟨1, by simp⟩, by simp, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj ⊢

/-- Subsystem `(S₁)` as a `Papers.«arxiv-2101.04485».ExplicitSystem 2 2 1` parametrized by
physical parameters `p` and external force `fL`. -/
noncomputable def sys1ExplicitSystem (p : TestCaseParams) (fL : ℝ → ℝ) :
    ExplicitSystem 2 2 1 where
  rhs t x u := sys1A p *ᵥ x + sys1B p *ᵥ u + ![fL t / p.mL, 0]
  out _t x u := sys1C p *ᵥ x + sys1D p *ᵥ u

/-- Subsystem `(S₂)` as a `Papers.«arxiv-2101.04485».ExplicitSystem 1 1 2` parametrized by
physical parameters `p`. -/
noncomputable def sys2ExplicitSystem (p : TestCaseParams) :
    ExplicitSystem 1 1 2 where
  rhs _t x u := sys2A p *ᵥ x + sys2B p *ᵥ u
  out _t x u := sys2C p *ᵥ x + sys2D p *ᵥ u

theorem sys2ExplicitSystem_def (p : TestCaseParams) :
    sys2ExplicitSystem p =
      { rhs := fun _t x u ↦ sys2A p *ᵥ x + sys2B p *ᵥ u
        out := fun _t x u ↦ sys2C p *ᵥ x + sys2D p *ᵥ u } := by
  rfl

/-- Chosen global state trajectory solving `(S₁)` from `x₀` at `τ.tStart` under smooth input `u₁`
and continuous external force `fL`. -/
noncomputable def sys1Traj (p : TestCaseParams) (fL : ℝ → ℝ) (hfL : Continuous fL)
    (tInit tEnd : ℝ) (τ : MacroStep tInit tEnd) (u₁ : ℝ → Fin 2 → ℝ) (hu₁ : ContDiff ℝ ⊤ u₁)
    (x₀ : Fin 2 → ℝ) : ℝ → Fin 2 → ℝ :=
  Classical.choose (existsUnique_sys1_solution p hfL hu₁.continuous x₀ τ.tStart).exists

private lemma sys1Traj_spec (p : TestCaseParams) (fL : ℝ → ℝ) (hfL : Continuous fL)
    (tInit tEnd : ℝ) (τ : MacroStep tInit tEnd) (u₁ : ℝ → Fin 2 → ℝ) (hu₁ : ContDiff ℝ ⊤ u₁)
    (x₀ : Fin 2 → ℝ) :
    sys1Traj p fL hfL tInit tEnd τ u₁ hu₁ x₀ τ.tStart = x₀ ∧
      ∀ t : ℝ, HasDerivAt (sys1Traj p fL hfL tInit tEnd τ u₁ hu₁ x₀)
        (sys1A p *ᵥ sys1Traj p fL hfL tInit tEnd τ u₁ hu₁ x₀ t + sys1B p *ᵥ u₁ t +
          ![fL t / p.mL, 0]) t :=
  Classical.choose_spec (existsUnique_sys1_solution p hfL hu₁.continuous x₀ τ.tStart).exists

/-- Chosen global state trajectory solving `(S₂)` from `x₀` at `τ.tStart` under smooth input
`u₂`. -/
noncomputable def sys2Traj (p : TestCaseParams) (tInit tEnd : ℝ) (τ : MacroStep tInit tEnd)
    (u₂ : ℝ → Fin 1 → ℝ) (hu₂ : ContDiff ℝ ⊤ u₂) (x₀ : Fin 1 → ℝ) : ℝ → Fin 1 → ℝ :=
  Classical.choose (existsUnique_sys2_solution p hu₂.continuous x₀ τ.tStart).exists

/-- `sys2Traj` satisfies the initial condition at `τ.tStart` and the `(S₂)` ODE globally on `ℝ`. -/
theorem sys2Traj_spec (p : TestCaseParams) (tInit tEnd : ℝ) (τ : MacroStep tInit tEnd)
    (u₂ : ℝ → Fin 1 → ℝ) (hu₂ : ContDiff ℝ ⊤ u₂) (x₀ : Fin 1 → ℝ) :
    sys2Traj p tInit tEnd τ u₂ hu₂ x₀ τ.tStart = x₀ ∧
      ∀ t : ℝ, HasDerivAt (sys2Traj p tInit tEnd τ u₂ hu₂ x₀)
        (sys2A p *ᵥ sys2Traj p tInit tEnd τ u₂ hu₂ x₀ t + sys2B p *ᵥ u₂ t) t :=
  Classical.choose_spec (existsUnique_sys2_solution p hu₂.continuous x₀ τ.tStart).exists

/-- Exact extended step function $\hat{\hat{S}}_1$ for subsystem `(S₁)`, returning `(y₁, dy₁, x₁)`
at `τ.tStop` via exact ODE integration and differentiation of `sys1C x + sys1D u`. For non-smooth
inputs outside the hypothesis of `IsExtendedStep`, returns `0`. -/
noncomputable def sys1ExtendedStep (p : TestCaseParams) (fL : ℝ → ℝ) (hfL : Continuous fL)
    (tInit tEnd : ℝ) (τ : MacroStep tInit tEnd) (u₁ : ℝ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) :
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (Fin 2 → ℝ) :=
  @dite _ (ContDiff ℝ ⊤ u₁) (Classical.propDecidable _)
    (fun hu₁ ↦
      let x := sys1Traj p fL hfL tInit tEnd τ u₁ hu₁ x₀
      let t := τ.tStop
      let dx := sys1A p *ᵥ x t + sys1B p *ᵥ u₁ t + ![fL t / p.mL, 0]
      let du := fderiv ℝ u₁ t 1
      let y := sys1C p *ᵥ x t + sys1D p *ᵥ u₁ t
      let dy := sys1C p *ᵥ dx + sys1D p *ᵥ du
      ((y, dy), x t))
    (fun _ ↦ ((0, 0), x₀))

/-- Exact extended step function $\hat{\hat{S}}_2$ for subsystem `(S₂)`, returning `(y₂, dy₂, x₂)`
at `τ.tStop` via exact ODE integration and differentiation of `sys2C x + sys2D u`. For non-smooth
inputs outside the hypothesis of `IsExtendedStep`, returns `0`. -/
noncomputable def sys2ExtendedStep (p : TestCaseParams) (tInit tEnd : ℝ)
    (τ : MacroStep tInit tEnd) (u₂ : ℝ → Fin 1 → ℝ) (x₀ : Fin 1 → ℝ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin 1 → ℝ) :=
  @dite _ (ContDiff ℝ ⊤ u₂) (Classical.propDecidable _)
    (fun hu₂ ↦
      let x := sys2Traj p tInit tEnd τ u₂ hu₂ x₀
      let t := τ.tStop
      let dx := sys2A p *ᵥ x t + sys2B p *ᵥ u₂ t
      let du := fderiv ℝ u₂ t 1
      let y := sys2C p *ᵥ x t + sys2D p *ᵥ u₂ t
      let dy := sys2C p *ᵥ dx + sys2D p *ᵥ du
      ((y, dy), x t))
    (fun _ ↦ ((0, 0), x₀))

/-- Helper: differentiating `t ↦ A *ᵥ x t + B *ᵥ u t` at `t` when `x` and `u` are
differentiable. -/
private lemma hasDerivAt_mat_add_mat {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin k → ℝ}
    {dx : Fin n → ℝ} {du : Fin k → ℝ} {t : ℝ}
    (hx : HasDerivAt x dx t) (hu : HasDerivAt u du t) :
    HasDerivAt (fun s ↦ A *ᵥ x s + B *ᵥ u s) (A *ᵥ dx + B *ᵥ du) t :=
  (A.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx).add
    (B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu)

/-- The exact solver `sys1ExtendedStep` satisfies `IsExtendedStep` for `(sys1ExplicitSystem p fL)`
on `[tInit, tEnd]` (including the paper's simulation horizon `[0, 10]` with
`predefinedForceExt`). -/
theorem isExtendedStep_sys1 (p : TestCaseParams) (fL : ℝ → ℝ) (hfL : Continuous fL)
    (tInit tEnd : ℝ) :
    (sys1ExplicitSystem p fL).IsExtendedStep tInit tEnd (sys1ExtendedStep p fL hfL tInit tEnd) := by
  rw [ExplicitSystem.isExtendedStep_def]
  intro τ u hu x₀
  refine ⟨sys1Traj p fL hfL tInit tEnd τ u hu x₀,
    (sys1Traj_spec p fL hfL tInit tEnd τ u hu x₀).1, ?_, ?_, ?_, ?_⟩
  · rw [ExplicitSystem.isSolution_def]
    intro t _
    exact ⟨(sys1Traj_spec p fL hfL tInit tEnd τ u hu x₀).2 t, rfl⟩
  · have hx := (sys1Traj_spec p fL hfL tInit tEnd τ u hu x₀).2 τ.tStop
    have hdu : HasDerivAt u (fderiv ℝ u τ.tStop 1) τ.tStop :=
      ((hu.differentiable (by simp)).differentiableAt).hasDerivAt
    have hd := hasDerivAt_mat_add_mat (sys1C p) (sys1D p) hx hdu
    simpa [sys1ExplicitSystem, sys1ExtendedStep, hu] using hd
  · simp [sys1ExplicitSystem, sys1ExtendedStep, hu]
  · simp [sys1ExtendedStep, hu]

/-- The exact solver `sys2ExtendedStep` satisfies `IsExtendedStep` for `sys2ExplicitSystem p` on
`[tInit, tEnd]` (including `[0, 10]`). -/
theorem isExtendedStep_sys2 (p : TestCaseParams) (tInit tEnd : ℝ) :
    (sys2ExplicitSystem p).IsExtendedStep tInit tEnd (sys2ExtendedStep p tInit tEnd) := by
  rw [ExplicitSystem.isExtendedStep_def]
  intro τ u hu x₀
  refine ⟨sys2Traj p tInit tEnd τ u hu x₀,
    (sys2Traj_spec p tInit tEnd τ u hu x₀).1, ?_, ?_, ?_, ?_⟩
  · rw [ExplicitSystem.isSolution_def]
    intro t _
    exact ⟨(sys2Traj_spec p tInit tEnd τ u hu x₀).2 t, rfl⟩
  · have hx := (sys2Traj_spec p tInit tEnd τ u hu x₀).2 τ.tStop
    have hdu : HasDerivAt u (fderiv ℝ u τ.tStop 1) τ.tStop :=
      ((hu.differentiable (by simp)).differentiableAt).hasDerivAt
    have hd := hasDerivAt_mat_add_mat (sys2C p) (sys2D p) hx hdu
    simpa [sys2ExplicitSystem, sys2ExtendedStep, hu] using hd
  · simp [sys2ExplicitSystem, sys2ExtendedStep, hu]
  · simp [sys2ExtendedStep, hu]

/-- Instantaneous (fixed-state) extended output evaluation `ζ` for the two test-case subsystems at
frozen states `(x₁, x₂)` and external force value `fLVal` at the end of a macro-step: given
`(u_k, du_k)`, returns `(y_k, dy_k)` matching Eq. (32) and its time derivative. -/
noncomputable def testCaseInstantZeta (p : TestCaseParams) (fLVal : ℝ)
    (x₁ : Fin 2 → ℝ) (x₂ : Fin 1 → ℝ) :
    ∀ k : Fin 2, (Fin (testCaseInDims k) → ℝ) → (Fin (testCaseInDims k) → ℝ) →
      (Fin (testCaseOutDims k) → ℝ) × (Fin (testCaseOutDims k) → ℝ)
  | 0 => fun u₁ du₁ ↦
      let dx₁ := sys1A p *ᵥ x₁ + sys1B p *ᵥ u₁ + ![fLVal / p.mL, 0]
      (sys1C p *ᵥ x₁ + sys1D p *ᵥ u₁, sys1C p *ᵥ dx₁ + sys1D p *ᵥ du₁)
  | 1 => fun u₂ du₂ ↦
      let dx₂ := sys2A p *ᵥ x₂ + sys2B p *ᵥ u₂
      (sys2C p *ᵥ x₂ + sys2D p *ᵥ u₂, sys2C p *ᵥ dx₂ + sys2D p *ᵥ du₂)

/-- Exact extended step function $\hat{\hat{S}}_1$ evaluated on a smooth input `hu₁`. -/
theorem sys1ExtendedStep_of_contDiff (p : TestCaseParams) (fL : ℝ → ℝ) (hfL : Continuous fL)
    (tInit tEnd : ℝ) (τ : MacroStep tInit tEnd) {u₁ : ℝ → Fin 2 → ℝ}
    (hu₁ : ContDiff ℝ ⊤ u₁) (x₀ : Fin 2 → ℝ) :
    let x := sys1Traj p fL hfL tInit tEnd τ u₁ hu₁ x₀
    let dx := sys1A p *ᵥ x τ.tStop + sys1B p *ᵥ u₁ τ.tStop + ![fL τ.tStop / p.mL, 0]
    sys1ExtendedStep p fL hfL tInit tEnd τ u₁ x₀ =
      ((sys1C p *ᵥ x τ.tStop + sys1D p *ᵥ u₁ τ.tStop,
        sys1C p *ᵥ dx + sys1D p *ᵥ (fderiv ℝ u₁ τ.tStop 1)), x τ.tStop) := by
  simp [sys1ExtendedStep, hu₁]

/-- Exact extended step function $\hat{\hat{S}}_2$ evaluated on a smooth input `hu₂`. -/
theorem sys2ExtendedStep_of_contDiff (p : TestCaseParams) (tInit tEnd : ℝ)
    (τ : MacroStep tInit tEnd) {u₂ : ℝ → Fin 1 → ℝ} (hu₂ : ContDiff ℝ ⊤ u₂)
    (x₀ : Fin 1 → ℝ) :
    let x := sys2Traj p tInit tEnd τ u₂ hu₂ x₀
    let dx := sys2A p *ᵥ x τ.tStop + sys2B p *ᵥ u₂ τ.tStop
    sys2ExtendedStep p tInit tEnd τ u₂ x₀ =
      ((sys2C p *ᵥ x τ.tStop + sys2D p *ᵥ u₂ τ.tStop,
        sys2C p *ᵥ dx + sys2D p *ᵥ (fderiv ℝ u₂ τ.tStop 1)), x τ.tStop) := by
  simp [sys2ExtendedStep, hu₂]

/-- Unfolding lemma for `testCaseInstantZeta` on subsystem `0`. -/
theorem testCaseInstantZeta_zero (p : TestCaseParams) (fLVal : ℝ)
    (x₁ : Fin 2 → ℝ) (x₂ : Fin 1 → ℝ) (u₁ du₁ : Fin 2 → ℝ) :
    testCaseInstantZeta p fLVal x₁ x₂ 0 u₁ du₁ =
      (sys1C p *ᵥ x₁ + sys1D p *ᵥ u₁,
       sys1C p *ᵥ (sys1A p *ᵥ x₁ + sys1B p *ᵥ u₁ + ![fLVal / p.mL, 0]) + sys1D p *ᵥ du₁) := by
  rfl

/-- Unfolding lemma for `testCaseInstantZeta` on subsystem `1`. -/
theorem testCaseInstantZeta_one (p : TestCaseParams) (fLVal : ℝ)
    (x₁ : Fin 2 → ℝ) (x₂ : Fin 1 → ℝ) (u₂ du₂ : Fin 1 → ℝ) :
    testCaseInstantZeta p fLVal x₁ x₂ 1 u₂ du₂ =
      (sys2C p *ᵥ x₂ + sys2D p *ᵥ u₂,
       sys2C p *ᵥ (sys2A p *ᵥ x₂ + sys2B p *ᵥ u₂) + sys2D p *ᵥ du₂) := by
  rfl

/-- Cast a 3-vector `(v_C, x_C, f_C)` to `Fin (totalDim testCaseInDims) → ℝ`. -/
@[expose] def toTestCaseIn (v : Fin 3 → ℝ) : Fin (totalDim testCaseInDims) → ℝ :=
  fun j ↦ v (j.cast totalDim_testCaseInDims)

/-- Cast a global input vector `Fin (totalDim testCaseInDims) → ℝ` to `Fin 3 → ℝ`. -/
@[expose] def fromTestCaseIn (u : Fin (totalDim testCaseInDims) → ℝ) : Fin 3 → ℝ :=
  fun j ↦ u (j.cast totalDim_testCaseInDims.symm)

@[simp, grind =] theorem toTestCaseIn_apply (v : Fin 3 → ℝ) (j : Fin (totalDim testCaseInDims)) :
    toTestCaseIn v j = v (j.cast totalDim_testCaseInDims) := by rfl

@[simp, grind =] theorem fromTestCaseIn_apply (u : Fin (totalDim testCaseInDims) → ℝ) (j : Fin 3) :
    fromTestCaseIn u j = u (j.cast totalDim_testCaseInDims.symm) := by rfl

@[simp] theorem fromTestCaseIn_toTestCaseIn (v : Fin 3 → ℝ) :
    fromTestCaseIn (toTestCaseIn v) = v := by
  ext j; rfl

@[simp] theorem toTestCaseIn_fromTestCaseIn (u : Fin (totalDim testCaseInDims) → ℝ) :
    toTestCaseIn (fromTestCaseIn u) = u := by
  ext j; rfl

/-- At frozen states `(x₁, x₂) = (![vL, xL], ![xD])`, zeros of the JFM residual callback
`jfmCallback testCasePhiMatrix (testCaseInstantZeta p fLVal x₁ x₂)` correspond to inputs
`(u, du)` satisfying the exact algebraic coupling loop `algebraicLoop_unique_iff` for both values
and time derivatives. -/
theorem jfmCallback_testCaseInstantZeta_eq_zero_iff (p : TestCaseParams) (fLVal : ℝ)
    (vL xL xD : ℝ) (vC xC fC dvC dxC dfC : ℝ) :
    jfmCallback testCasePhiMatrix
        (testCaseInstantZeta p fLVal ![vL, xL] ![xD])
        (toTestCaseIn ![vC, xC, fC], toTestCaseIn ![dvC, dxC, dfC]) = 0 ↔
      (fC = (p.dD / (p.dD + p.dSD)) * (p.dSD * vL + p.kSD * (xL - xD)) ∧
        vC = (1 / (p.dD + p.dSD)) * (p.dSD * vL + p.kSD * (xL - xD)) ∧
        xC = xD ∧
        (![dfC] : Fin 1 → ℝ) =
          sys1C p *ᵥ (sys1A p *ᵥ ![vL, xL] + sys1B p *ᵥ ![vC, xC] + ![fLVal / p.mL, 0]) +
            sys1D p *ᵥ ![dvC, dxC] ∧
        (![dvC, dxC] : Fin 2 → ℝ) =
          sys2C p *ᵥ (sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC]) + sys2D p *ᵥ ![dfC]) := by
  have hoff_in : blockOffset testCaseInDims 1 = 2 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, blockOffset_succ]
    simp [blockOffset_zero, testCaseInDims]
  have hr0 : restrictVec testCaseInDims 0 (toTestCaseIn ![vC, xC, fC]) = ![vC, xC] := by
    ext j; fin_cases j <;> (simp [toTestCaseIn, blockOffset_zero]; rfl)
  have hr1 : restrictVec testCaseInDims 1 (toTestCaseIn ![vC, xC, fC]) = ![fC] := by
    ext j; fin_cases j; simp [toTestCaseIn, hoff_in]; rfl
  have hdr0 : restrictVec testCaseInDims 0 (toTestCaseIn ![dvC, dxC, dfC]) = ![dvC, dxC] := by
    ext j; fin_cases j <;> (simp [toTestCaseIn, blockOffset_zero]; rfl)
  have hdr1 : restrictVec testCaseInDims 1 (toTestCaseIn ![dvC, dxC, dfC]) = ![dfC] := by
    ext j; fin_cases j; simp [toTestCaseIn, hoff_in]; rfl
  have hoff : blockOffset testCaseOutDims 1 = 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, blockOffset_succ]
    simp [blockOffset_zero, testCaseOutDims]
  have hb0 : (⟨0, by simp⟩ : Fin (totalDim testCaseOutDims)) =
      blockEquiv testCaseOutDims ⟨0, ⟨0, by simp [testCaseOutDims]⟩⟩ :=
    Fin.ext (by simp [blockOffset_zero])
  have hb1 : (⟨1, by simp⟩ : Fin (totalDim testCaseOutDims)) =
      blockEquiv testCaseOutDims ⟨1, ⟨0, by simp [testCaseOutDims]⟩⟩ := by
    apply Fin.ext
    rw [blockEquiv_apply_val, hoff]
    rfl
  have hb2 : (⟨2, by simp⟩ : Fin (totalDim testCaseOutDims)) =
      blockEquiv testCaseOutDims ⟨1, ⟨1, by simp [testCaseOutDims]⟩⟩ := by
    apply Fin.ext
    rw [blockEquiv_apply_val, hoff]
    rfl
  have hval_out :
      concatVec testCaseOutDims
          (fun k ↦ (testCaseInstantZeta p fLVal ![vL, xL] ![xD] k
            (restrictVec testCaseInDims k (toTestCaseIn ![vC, xC, fC]))
            (restrictVec testCaseInDims k (toTestCaseIn ![dvC, dxC, dfC]))).1) =
        fun m : Fin (totalDim testCaseOutDims) ↦
          (![(sys1C p *ᵥ ![vL, xL] + sys1D p *ᵥ ![vC, xC]) 0,
            (sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) 0,
            (sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) 1] : Fin 3 → ℝ)
            (m.cast totalDim_testCaseOutDims) := by
    ext m
    fin_cases m
    · rw [show (⟨0, _⟩ : Fin (totalDim testCaseOutDims)) = ⟨0, by simp⟩ from rfl]
      nth_rw 1 [hb0]
      rw [concatVec_apply_blockEquiv]
      dsimp only [testCaseInstantZeta]; rw [hr0]; rfl
    · rw [show (⟨1, _⟩ : Fin (totalDim testCaseOutDims)) = ⟨1, by simp⟩ from rfl]
      nth_rw 1 [hb1]
      rw [concatVec_apply_blockEquiv]
      dsimp only [testCaseInstantZeta]; rw [hr1]; rfl
    · rw [show (⟨2, _⟩ : Fin (totalDim testCaseOutDims)) = ⟨2, by simp⟩ from rfl]
      nth_rw 1 [hb2]
      rw [concatVec_apply_blockEquiv]
      dsimp only [testCaseInstantZeta]; rw [hr1]; rfl
  have hder_out :
      concatVec testCaseOutDims
          (fun k ↦ (testCaseInstantZeta p fLVal ![vL, xL] ![xD] k
            (restrictVec testCaseInDims k (toTestCaseIn ![vC, xC, fC]))
            (restrictVec testCaseInDims k (toTestCaseIn ![dvC, dxC, dfC]))).2) =
        fun m : Fin (totalDim testCaseOutDims) ↦
          (![(sys1C p *ᵥ (sys1A p *ᵥ ![vL, xL] + sys1B p *ᵥ ![vC, xC] + ![fLVal / p.mL, 0]) +
              sys1D p *ᵥ ![dvC, dxC]) 0,
            (sys2C p *ᵥ (sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC]) + sys2D p *ᵥ ![dfC]) 0,
            (sys2C p *ᵥ (sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC]) + sys2D p *ᵥ ![dfC]) 1] :
            Fin 3 → ℝ) (m.cast totalDim_testCaseOutDims) := by
    ext m
    fin_cases m
    · rw [show (⟨0, _⟩ : Fin (totalDim testCaseOutDims)) = ⟨0, by simp⟩ from rfl]
      nth_rw 1 [hb0]
      rw [concatVec_apply_blockEquiv]
      dsimp only [testCaseInstantZeta]; rw [hr0, hdr0]; rfl
    · rw [show (⟨1, _⟩ : Fin (totalDim testCaseOutDims)) = ⟨1, by simp⟩ from rfl]
      nth_rw 1 [hb1]
      rw [concatVec_apply_blockEquiv]
      dsimp only [testCaseInstantZeta]; rw [hr1, hdr1]; rfl
    · rw [show (⟨2, _⟩ : Fin (totalDim testCaseOutDims)) = ⟨2, by simp⟩ from rfl]
      nth_rw 1 [hb2]
      rw [concatVec_apply_blockEquiv]
      dsimp only [testCaseInstantZeta]; rw [hr1, hdr1]; rfl
  have hdisp : ∀ (y0 y1 y2 : ℝ),
      dispatch testCasePhiMatrix
          (fun m : Fin (totalDim testCaseOutDims) ↦
            (![y0, y1, y2] : Fin 3 → ℝ) (m.cast totalDim_testCaseOutDims)) =
        toTestCaseIn ![y1, y2, y0] := by
    intro y0 y1 y2
    ext j
    rw [dispatch_def, Matrix.mulVec, dotProduct]
    fin_cases j
    · rw [Finset.sum_eq_single ⟨1, by simp⟩]
      · simp [testCasePhiMatrix, toTestCaseIn]
      · intro b _ hne
        fin_cases b <;> first | exact absurd rfl hne | simp [testCasePhiMatrix]
      · simp
    · rw [Finset.sum_eq_single ⟨2, by simp⟩]
      · simp [testCasePhiMatrix, toTestCaseIn]
      · intro b _ hne
        fin_cases b <;> first | exact absurd rfl hne | simp [testCasePhiMatrix]
      · simp
    · rw [Finset.sum_eq_single ⟨0, by simp⟩]
      · simp [testCasePhiMatrix, toTestCaseIn]; rfl
      · intro b _ hne
        fin_cases b <;> first | exact absurd rfl hne | simp [testCasePhiMatrix]
      · simp
  rw [jfmCallback_eq_zero_iff_couplingCondition, couplingCondition_iff_eq_dispatch,
    couplingCondition_iff_eq_dispatch, hval_out, hder_out, hdisp, hdisp]
  have h1 := algebraicLoop_unique_iff p vL xL xD fC vC xC
  have hiff1 :
      (toTestCaseIn ![vC, xC, fC] =
          toTestCaseIn
            ![(sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) 0,
              (sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) 1,
              (sys1C p *ᵥ ![vL, xL] + sys1D p *ᵥ ![vC, xC]) 0]) ↔
        ((![fC] : Fin 1 → ℝ) = sys1C p *ᵥ ![vL, xL] + sys1D p *ᵥ ![vC, xC] ∧
          (![vC, xC] : Fin 2 → ℝ) = sys2C p *ᵥ ![xD] + sys2D p *ᵥ ![fC]) := by
    have hinj : ∀ a b : Fin 3 → ℝ, toTestCaseIn a = toTestCaseIn b ↔ a = b := fun a b ↦
      ⟨fun h ↦ by simpa using congrArg fromTestCaseIn h, fun h ↦ by rw [h]⟩
    rw [hinj]
    simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, and_true]
    tauto
  have hiff2 :
      (toTestCaseIn ![dvC, dxC, dfC] =
          toTestCaseIn
            ![(sys2C p *ᵥ (sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC]) + sys2D p *ᵥ ![dfC]) 0,
              (sys2C p *ᵥ (sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC]) + sys2D p *ᵥ ![dfC]) 1,
              (sys1C p *ᵥ (sys1A p *ᵥ ![vL, xL] + sys1B p *ᵥ ![vC, xC] + ![fLVal / p.mL, 0]) +
                sys1D p *ᵥ ![dvC, dxC]) 0]) ↔
        ((![dfC] : Fin 1 → ℝ) =
          sys1C p *ᵥ (sys1A p *ᵥ ![vL, xL] + sys1B p *ᵥ ![vC, xC] + ![fLVal / p.mL, 0]) +
            sys1D p *ᵥ ![dvC, dxC] ∧
        (![dvC, dxC] : Fin 2 → ℝ) =
          sys2C p *ᵥ (sys2A p *ᵥ ![xD] + sys2B p *ᵥ ![fC]) + sys2D p *ᵥ ![dfC]) := by
    have hinj : ∀ a b : Fin 3 → ℝ, toTestCaseIn a = toTestCaseIn b ↔ a = b := fun a b ↦
      ⟨fun h ↦ by simpa using congrArg fromTestCaseIn h, fun h ↦ by rw [h]⟩
    rw [hinj]
    simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, and_true]
    tauto
  rw [hiff1, h1, hiff2]
  tauto

/-- The lower-left $3 \times 3$ block `L = ∂(dy_C)/∂(y_C)` of `fixedPointJacobian` arising from the
analytic time differentiation of the coupled test-case output equations (Eq. (32))
with frozen states `(x₁, x₂)`: `C₁ B₁` in row `0` and `C₂ B₂` in rows `1, 2`. -/
noncomputable def analyticDerivBlock (p : TestCaseParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => (p.dSD ^ 2) / p.mL
    | 0, 2 => (p.dSD * p.kSD) / p.mL
    | 2, 0 => 1 / p.dD
    | _, _ => 0

/-- Definitional expansion of `Papers.«arxiv-2101.04485».analyticDerivBlock`. -/
theorem analyticDerivBlock_def (p : TestCaseParams) :
    analyticDerivBlock p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => (p.dSD ^ 2) / p.mL
        | 0, 2 => (p.dSD * p.kSD) / p.mL
        | 2, 0 => 1 / p.dD
        | _, _ => 0 := by
  rfl

@[simp, grind =] theorem analyticDerivBlock_apply_zero_zero (p : TestCaseParams) :
    analyticDerivBlock p 0 0 = 0 := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_zero_one (p : TestCaseParams) :
    analyticDerivBlock p 0 1 = (p.dSD ^ 2) / p.mL := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_zero_two (p : TestCaseParams) :
    analyticDerivBlock p 0 2 = (p.dSD * p.kSD) / p.mL := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_one_zero (p : TestCaseParams) :
    analyticDerivBlock p 1 0 = 0 := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_one_one (p : TestCaseParams) :
    analyticDerivBlock p 1 1 = 0 := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_one_two (p : TestCaseParams) :
    analyticDerivBlock p 1 2 = 0 := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_two_zero (p : TestCaseParams) :
    analyticDerivBlock p 2 0 = 1 / p.dD := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_two_one (p : TestCaseParams) :
    analyticDerivBlock p 2 1 = 0 := by rfl
@[simp, grind =] theorem analyticDerivBlock_apply_two_two (p : TestCaseParams) :
    analyticDerivBlock p 2 2 = 0 := by rfl

/-- Permutation equivalence between output variable ordering `(f_C, v_C, x_C)` (used in
Eq. (33)) and global input ordering `(v_C, x_C, f_C)`. -/
@[expose] def testCaseOutToInEquiv : Fin 3 ≃ Fin 3 where
  toFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
  invFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl

@[simp, grind =] theorem testCaseOutToInEquiv_apply_zero : testCaseOutToInEquiv 0 = 2 := by rfl
@[simp, grind =] theorem testCaseOutToInEquiv_apply_one : testCaseOutToInEquiv 1 = 0 := by rfl
@[simp, grind =] theorem testCaseOutToInEquiv_apply_two : testCaseOutToInEquiv 2 = 1 := by rfl
@[simp, grind =] theorem testCaseOutToInEquiv_symm_apply_zero :
    testCaseOutToInEquiv.symm 0 = 1 := by rfl
@[simp, grind =] theorem testCaseOutToInEquiv_symm_apply_one :
    testCaseOutToInEquiv.symm 1 = 2 := by rfl
@[simp, grind =] theorem testCaseOutToInEquiv_symm_apply_two :
    testCaseOutToInEquiv.symm 2 = 0 := by rfl

/-- In the output-variable coordinates `(f_C, v_C, x_C, df_C, dv_C, dx_C)` of
Eq. (33) (obtained from global input coordinates via
`testCasePhiMatrix`), the instantaneous fixed-point callback
`fixedPointCallback testCasePhiMatrix (testCaseInstantZeta p fLVal x₁ x₂)` has exact Fréchet
derivative `fixedPointJacobian p (analyticDerivBlock p)`. -/
theorem hasFDerivAt_testCaseFixedPoint_outCoords (p : TestCaseParams) (fLVal : ℝ)
    (x₁ : Fin 2 → ℝ) (x₂ : Fin 1 → ℝ) (w₀ : Fin 3 ⊕ Fin 3 → ℝ) :
    let toIn : (Fin 3 ⊕ Fin 3 → ℝ) →
        (Fin (totalDim testCaseInDims) → ℝ) × (Fin (totalDim testCaseInDims) → ℝ) := fun w ↦
      (toTestCaseIn (fun j ↦ w (Sum.inl (testCaseOutToInEquiv.symm j))),
       toTestCaseIn (fun j ↦ w (Sum.inr (testCaseOutToInEquiv.symm j))))
    let fromIn :
        (Fin (totalDim testCaseInDims) → ℝ) × (Fin (totalDim testCaseInDims) → ℝ) →
        (Fin 3 ⊕ Fin 3 → ℝ) := fun pIn ↦
      Sum.elim (fun i ↦ fromTestCaseIn pIn.1 (testCaseOutToInEquiv i))
               (fun i ↦ fromTestCaseIn pIn.2 (testCaseOutToInEquiv i))
    let F : (Fin 3 ⊕ Fin 3 → ℝ) → (Fin 3 ⊕ Fin 3 → ℝ) := fun w ↦
      fromIn (fixedPointCallback testCasePhiMatrix
        (testCaseInstantZeta p fLVal x₁ x₂) (toIn w))
    HasFDerivAt F
      (fixedPointJacobian p (analyticDerivBlock p)).mulVecLin.toContinuousLinearMap w₀ := by
  dsimp only
  let toIn : (Fin 3 ⊕ Fin 3 → ℝ) →
      (Fin (totalDim testCaseInDims) → ℝ) × (Fin (totalDim testCaseInDims) → ℝ) := fun w ↦
    (toTestCaseIn (fun j ↦ w (Sum.inl (testCaseOutToInEquiv.symm j))),
     toTestCaseIn (fun j ↦ w (Sum.inr (testCaseOutToInEquiv.symm j))))
  let fromIn :
      (Fin (totalDim testCaseInDims) → ℝ) × (Fin (totalDim testCaseInDims) → ℝ) →
      (Fin 3 ⊕ Fin 3 → ℝ) := fun pIn ↦
    Sum.elim (fun i ↦ fromTestCaseIn pIn.1 (testCaseOutToInEquiv i))
             (fun i ↦ fromTestCaseIn pIn.2 (testCaseOutToInEquiv i))
  let F : (Fin 3 ⊕ Fin 3 → ℝ) → (Fin 3 ⊕ Fin 3 → ℝ) := fun w ↦
    fromIn (fixedPointCallback testCasePhiMatrix
      (testCaseInstantZeta p fLVal x₁ x₂) (toIn w))
  let c : Fin 3 ⊕ Fin 3 → ℝ := F 0
  have hdecomp : ∀ w : Fin 3 ⊕ Fin 3 → ℝ,
      F w = fixedPointJacobian p (analyticDerivBlock p) *ᵥ w + c := by
    intro w
    have hoff_in : blockOffset testCaseInDims 1 = 2 := by
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, blockOffset_succ]
      simp [blockOffset_zero, testCaseInDims]
    have hin : ∀ (z : Fin 3 ⊕ Fin 3 → ℝ),
        let u := toIn z
        (restrictVec testCaseInDims 0 u.1 = ![z (Sum.inl 1), z (Sum.inl 2)] ∧
         restrictVec testCaseInDims 1 u.1 = ![z (Sum.inl 0)] ∧
         restrictVec testCaseInDims 0 u.2 = ![z (Sum.inr 1), z (Sum.inr 2)] ∧
         restrictVec testCaseInDims 1 u.2 = ![z (Sum.inr 0)]) := by
      intro z
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;>
        (simp [toIn, toTestCaseIn, testCaseOutToInEquiv, blockOffset_zero, hoff_in]; rfl)
    have hF_val : ∀ (z : Fin 3 ⊕ Fin 3 → ℝ),
        F z (Sum.inl 0) = p.dSD * x₁ 0 + p.kSD * x₁ 1 - p.dSD * z (Sum.inl 1) -
          p.kSD * z (Sum.inl 2) ∧
        F z (Sum.inl 1) = (1 / p.dD) * z (Sum.inl 0) ∧
        F z (Sum.inl 2) = x₂ 0 ∧
        F z (Sum.inr 0) =
          p.dSD * (-(p.dSD / p.mL) * x₁ 0 - (p.kSD / p.mL) * x₁ 1 +
            (p.dSD / p.mL) * z (Sum.inl 1) + (p.kSD / p.mL) * z (Sum.inl 2) +
            fLVal / p.mL) + p.kSD * x₁ 0 -
          p.dSD * z (Sum.inr 1) - p.kSD * z (Sum.inr 2) ∧
        F z (Sum.inr 1) = (1 / p.dD) * z (Sum.inr 0) ∧
        F z (Sum.inr 2) = (1 / p.dD) * z (Sum.inl 0) := by
      intro z
      obtain ⟨hr0, hr1, hdr0, hdr1⟩ := hin z
      have hcb := fixedPointCallback_eq testCasePhiMatrix
        (testCaseInstantZeta p fLVal x₁ x₂) (toIn z)
      have hoff : blockOffset testCaseOutDims 1 = 1 := by
        rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, blockOffset_succ]
        simp [blockOffset_zero, testCaseOutDims]
      have hdisp_fst : ∀ (y : ∀ k : Fin 2, Fin (testCaseOutDims k) → ℝ),
          dispatch testCasePhiMatrix (concatVec testCaseOutDims y) ⟨0, by simp⟩ =
            y 1 ⟨0, by simp [testCaseOutDims]⟩ ∧
          dispatch testCasePhiMatrix (concatVec testCaseOutDims y) ⟨1, by simp⟩ =
            y 1 ⟨1, by simp [testCaseOutDims]⟩ ∧
          dispatch testCasePhiMatrix (concatVec testCaseOutDims y) ⟨2, by simp⟩ =
            y 0 ⟨0, by simp [testCaseOutDims]⟩ := by
        intro y
        have h0 : concatVec testCaseOutDims y ⟨0, by simp⟩ =
            y 0 ⟨0, by simp [testCaseOutDims]⟩ := by
          have hb : (⟨0, by simp⟩ : Fin (totalDim testCaseOutDims)) =
              blockEquiv testCaseOutDims ⟨0, ⟨0, by simp [testCaseOutDims]⟩⟩ :=
            Fin.ext (by simp [blockOffset_zero])
          rw [hb, concatVec_apply_blockEquiv]
        have h1 : concatVec testCaseOutDims y ⟨1, by simp⟩ =
            y 1 ⟨0, by simp [testCaseOutDims]⟩ := by
          have hb : (⟨1, by simp⟩ : Fin (totalDim testCaseOutDims)) =
              blockEquiv testCaseOutDims ⟨1, ⟨0, by simp [testCaseOutDims]⟩⟩ := by
            apply Fin.ext
            rw [blockEquiv_apply_val, hoff]
            rfl
          rw [hb, concatVec_apply_blockEquiv]
        have h2 : concatVec testCaseOutDims y ⟨2, by simp⟩ =
            y 1 ⟨1, by simp [testCaseOutDims]⟩ := by
          have hb : (⟨2, by simp⟩ : Fin (totalDim testCaseOutDims)) =
              blockEquiv testCaseOutDims ⟨1, ⟨1, by simp [testCaseOutDims]⟩⟩ := by
            apply Fin.ext
            rw [blockEquiv_apply_val, hoff]
            rfl
          rw [hb, concatVec_apply_blockEquiv]
        refine ⟨?_, ?_, ?_⟩
        · rw [dispatch_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, by simp⟩]
          · simp [testCasePhiMatrix, h1]
          · intro b _ hne
            fin_cases b <;> first | exact absurd rfl hne | simp [testCasePhiMatrix]
          · simp
        · rw [dispatch_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨2, by simp⟩]
          · simp [testCasePhiMatrix, h2]
          · intro b _ hne
            fin_cases b <;> first | exact absurd rfl hne | simp [testCasePhiMatrix]
          · simp
        · rw [dispatch_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, by simp⟩]
          · simp [testCasePhiMatrix, h0]
          · intro b _ hne
            fin_cases b <;> first | exact absurd rfl hne | simp [testCasePhiMatrix]
          · simp
      have hfst0 := congr_fun (congr_arg Prod.fst hcb) ⟨2, by simp⟩
      have hfst1 := congr_fun (congr_arg Prod.fst hcb) ⟨0, by simp⟩
      have hfst2 := congr_fun (congr_arg Prod.fst hcb) ⟨1, by simp⟩
      have hsnd0 := congr_fun (congr_arg Prod.snd hcb) ⟨2, by simp⟩
      have hsnd1 := congr_fun (congr_arg Prod.snd hcb) ⟨0, by simp⟩
      have hsnd2 := congr_fun (congr_arg Prod.snd hcb) ⟨1, by simp⟩
      dsimp only at hfst0 hfst1 hfst2 hsnd0 hsnd1 hsnd2
      rw [(hdisp_fst _).2.2] at hfst0
      rw [(hdisp_fst _).1] at hfst1
      rw [(hdisp_fst _).2.1] at hfst2
      rw [(hdisp_fst _).2.2] at hsnd0
      rw [(hdisp_fst _).1] at hsnd1
      rw [(hdisp_fst _).2.1] at hsnd2
      have hinl0 : F z (Sum.inl 0) =
          (fixedPointCallback testCasePhiMatrix
            (testCaseInstantZeta p fLVal x₁ x₂) (toIn z)).1 ⟨2, by simp⟩ := rfl
      have hinl1 : F z (Sum.inl 1) =
          (fixedPointCallback testCasePhiMatrix
            (testCaseInstantZeta p fLVal x₁ x₂) (toIn z)).1 ⟨0, by simp⟩ := rfl
      have hinl2 : F z (Sum.inl 2) =
          (fixedPointCallback testCasePhiMatrix
            (testCaseInstantZeta p fLVal x₁ x₂) (toIn z)).1 ⟨1, by simp⟩ := rfl
      have hinr0 : F z (Sum.inr 0) =
          (fixedPointCallback testCasePhiMatrix
            (testCaseInstantZeta p fLVal x₁ x₂) (toIn z)).2 ⟨2, by simp⟩ := rfl
      have hinr1 : F z (Sum.inr 1) =
          (fixedPointCallback testCasePhiMatrix
            (testCaseInstantZeta p fLVal x₁ x₂) (toIn z)).2 ⟨0, by simp⟩ := rfl
      have hinr2 : F z (Sum.inr 2) =
          (fixedPointCallback testCasePhiMatrix
            (testCaseInstantZeta p fLVal x₁ x₂) (toIn z)).2 ⟨1, by simp⟩ := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hinl0, hfst0]; dsimp only [testCaseInstantZeta]; rw [hr0]
        change (sys1C p *ᵥ x₁ + sys1D p *ᵥ ![z (Sum.inl 1), z (Sum.inl 2)]) 0 = _
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sys1C_def,
          sys1D_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      · rw [hinl1, hfst1]; dsimp only [testCaseInstantZeta]; rw [hr1]
        change (sys2C p *ᵥ x₂ + sys2D p *ᵥ ![z (Sum.inl 0)]) 0 = _
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, sys2C_apply_zero,
          sys2D_apply_zero, Matrix.cons_val_fin_one, Fin.isValue]; ring
      · rw [hinl2, hfst2]; dsimp only [testCaseInstantZeta]; rw [hr1]
        change (sys2C p *ᵥ x₂ + sys2D p *ᵥ ![z (Sum.inl 0)]) 1 = _
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, sys2C_apply_one,
          sys2D_apply_one, Matrix.cons_val_fin_one, Fin.isValue]; ring
      · rw [hinr0, hsnd0]; dsimp only [testCaseInstantZeta]; rw [hr0, hdr0]
        change (sys1C p *ᵥ (sys1A p *ᵥ x₁ + sys1B p *ᵥ ![z (Sum.inl 1), z (Sum.inl 2)] +
          ![fLVal / p.mL, 0]) + sys1D p *ᵥ ![z (Sum.inr 1), z (Sum.inr 2)]) 0 = _
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sys1A_def,
          sys1B_def, sys1C_def, sys1D_def, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]; ring
      · rw [hinr1, hsnd1]; dsimp only [testCaseInstantZeta]; rw [hr1, hdr1]
        change (sys2C p *ᵥ (sys2A p *ᵥ x₂ + sys2B p *ᵥ ![z (Sum.inl 0)]) +
          sys2D p *ᵥ ![z (Sum.inr 0)]) 0 = _
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, sys2A_apply,
          sys2B_apply, sys2C_apply_zero, sys2D_apply_zero, Matrix.cons_val_fin_one, Fin.isValue]
        ring
      · rw [hinr2, hsnd2]; dsimp only [testCaseInstantZeta]; rw [hr1, hdr1]
        change (sys2C p *ᵥ (sys2A p *ᵥ x₂ + sys2B p *ᵥ ![z (Sum.inl 0)]) +
          sys2D p *ᵥ ![z (Sum.inr 0)]) 1 = _
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, sys2A_apply,
          sys2B_apply, sys2C_apply_one, sys2D_apply_one, Matrix.cons_val_fin_one, Fin.isValue]
        ring
    obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := hF_val w
    obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := hF_val 0
    change F w = fixedPointJacobian p (analyticDerivBlock p) *ᵥ w + F 0
    ext idx
    rcases idx with i | i
    · fin_cases i
      · change F w (Sum.inl 0) =
            (fixedPointJacobian p (analyticDerivBlock p) *ᵥ w) (Sum.inl 0) + F 0 (Sum.inl 0)
        rw [hw0, hc0]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          fixedPointJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, feedthroughBlock_def, Matrix.of_apply, Pi.zero_apply, Fin.isValue]
        ring
      · change F w (Sum.inl 1) =
            (fixedPointJacobian p (analyticDerivBlock p) *ᵥ w) (Sum.inl 1) + F 0 (Sum.inl 1)
        rw [hw1, hc1]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          fixedPointJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, feedthroughBlock_def, Matrix.of_apply, Pi.zero_apply, Fin.isValue]
        ring
      · change F w (Sum.inl 2) =
            (fixedPointJacobian p (analyticDerivBlock p) *ᵥ w) (Sum.inl 2) + F 0 (Sum.inl 2)
        rw [hw2, hc2]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          fixedPointJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, feedthroughBlock_def, Matrix.of_apply, Fin.isValue]
        ring
    · fin_cases i
      · change F w (Sum.inr 0) =
            (fixedPointJacobian p (analyticDerivBlock p) *ᵥ w) (Sum.inr 0) + F 0 (Sum.inr 0)
        rw [hw3, hc3]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          fixedPointJacobian_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          feedthroughBlock_def, analyticDerivBlock_def, Matrix.of_apply, Pi.zero_apply,
          Fin.isValue]
        ring
      · change F w (Sum.inr 1) =
            (fixedPointJacobian p (analyticDerivBlock p) *ᵥ w) (Sum.inr 1) + F 0 (Sum.inr 1)
        rw [hw4, hc4]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          fixedPointJacobian_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          feedthroughBlock_def, analyticDerivBlock_def, Matrix.of_apply, Pi.zero_apply,
          Fin.isValue]
        ring
      · change F w (Sum.inr 2) =
            (fixedPointJacobian p (analyticDerivBlock p) *ᵥ w) (Sum.inr 2) + F 0 (Sum.inr 2)
        rw [hw5, hc5]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          fixedPointJacobian_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          feedthroughBlock_def, analyticDerivBlock_def, Matrix.of_apply, Pi.zero_apply,
          Fin.isValue]
        ring
  let L := (fixedPointJacobian p (analyticDerivBlock p)).mulVecLin.toContinuousLinearMap
  have hlin : HasFDerivAt (fun w : Fin 3 ⊕ Fin 3 → ℝ ↦ L w + c) L w₀ :=
    L.hasFDerivAt.add_const c
  exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall hdecomp)

end

end Papers.arxiv_2101_04485
