module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Hadjimichael, David I. Ketcheson,
   Lajos Lóczi, "Positivity preservation of implicit discretizations of the advection equation",
   arXiv:2105.07403 (v1), https://arxiv.org/abs/2105.07403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Discretizations of the Periodic Advection Equation and Discrete Fourier Analysis

This module formalizes the foundational PDE, ODE, and discrete Fourier analysis definitions and
characterizations from Sections 1 and 2 of Yiannis Hadjimichael, David I. Ketcheson, and Lajos
Lóczi, *Positivity preservation of implicit discretizations of the advection equation*
(`arXiv:2105.07403v1`), under standard Lean axioms.

## Main declarations

- **Continuous periodic advection equation**: `advectionSol`, `advectionSol_zero_eq_one`,
  `advectionSol_nonneg`, `advectionSol_nonneg_of_Ico`, `advectionSol_eq_of_periodic`,
  `advectionSol_init_of_periodic`, `advectionSol_pde_of_periodic`.
- **Semi-discrete and fully discrete positivity preservation**: `cflNumber`, `semiDiscreteSol`,
  `hasDerivAt_semiDiscreteSol_apply`, `IsSemiDiscretePosPreserving`,
  `isSemiDiscretePosPreserving_iff_isMetzler`, `IsFullyDiscretePosPreserving`,
  `isFullyDiscretePosPreserving_iff_isEntrywiseNonneg`.
- **Upwind and second-order centered spatial discretizations**: `upwindFirstRow`, `upwindMatrix`,
  `upwindMatrix_isMetzler`, `isSemiDiscretePosPreserving_upwindMatrix`,
  `isEntrywiseNonneg_one_add_smul_upwindMatrix_iff`, `centeredDiff2FirstRow`,
  `centeredDiff2Matrix`, `transpose_centeredDiff2Matrix`, `not_isMetzler_centeredDiff2Matrix`,
  `not_isSemiDiscretePosPreserving_centeredDiff2Matrix`,
  `not_isEntrywiseNonneg_one_add_smul_centeredDiff2Matrix`.
- **θ-method discretization and skew-symmetric invertibility**: `thetaStabilityFun`,
  `thetaStepMatrix`, `centeredThetaMatrix`, `isUnit_one_sub_smul_of_transpose_eq_neg`,
  `one_sub_smul_mul_thetaStepMatrix`, `thetaStepMatrix_mul_one_sub_smul`,
  `thetaStep_eq_iff_mulVec_thetaStepMatrix`.
- **Unitary discrete Fourier analysis for circulant discretizations**: `fourierAngle`,
  `dftUnitary`, `rowCirculantEigenvalues`, `rowCirculant_map_ofReal_eq_dftUnitary_conj`,
  `thetaStepMatrix_map_ofReal_eq_dftUnitary_conj`, `thetaStepMatrix_eq_rowCirculant`,
  `exists_rowCirculant_thetaStepMatrix`, `isEntrywiseNonneg_thetaStepMatrix_iff_firstRow`,
  `thetaStepMatrix_firstRow_ofReal`, `thetaStepMatrix_firstRow_eq_sum_trig`,
  `rowCirculantEigenvalues_centeredDiff2FirstRow`,
  `centeredThetaMatrix_map_ofReal_eq_dftUnitary_conj`,
  `centeredThetaMatrix_eq_rowCirculant`, `isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow`,
  `centeredThetaMatrix_firstRow_ofReal`, `centeredThetaMatrix_firstRow_eq_sum_trig`.

## Source correspondence

- Section 1 (`positivity.tex`, lines 228–376):
  - ``, ``: `advectionSol`, `advectionSol_zero_eq_one`,
    `advectionSol_nonneg`, `advectionSol_nonneg_of_Ico`, `advectionSol_eq_of_periodic`,
    `advectionSol_init_of_periodic`, `advectionSol_pde_of_periodic`.
  - ``, Remark 3: `semiDiscreteSol`, `hasDerivAt_semiDiscreteSol_apply`,
    `IsSemiDiscretePosPreserving`, `isSemiDiscretePosPreserving_iff_isMetzler`,
    `IsFullyDiscretePosPreserving`.
  - ``: `upwindFirstRow`, `upwindMatrix`, `upwindMatrix_isMetzler`,
    `isSemiDiscretePosPreserving_upwindMatrix`, `isEntrywiseNonneg_one_add_smul_upwindMatrix_iff`.
  - ``: `centeredDiff2FirstRow`, `centeredDiff2Matrix`,
    `not_isMetzler_centeredDiff2Matrix`, `not_isSemiDiscretePosPreserving_centeredDiff2Matrix`,
    `not_isEntrywiseNonneg_one_add_smul_centeredDiff2Matrix`.
  - ``: `thetaStepMatrix`, `thetaStep_eq_iff_mulVec_thetaStepMatrix`.
- Section 2 (``, `positivity.tex`, lines 406–488, 524–564, 783–785):
  - ``, ``, ``: `fourierAngle`, `dftUnitary`,
    `rowCirculantEigenvalues`, `rowCirculant_map_ofReal_eq_dftUnitary_conj`.
  - ``, ``, ``, ``, ``:
    `cflNumber`, `thetaStabilityFun`, `isFullyDiscretePosPreserving_iff_isEntrywiseNonneg`,
    `thetaStepMatrix_map_ofReal_eq_dftUnitary_conj`, `thetaStepMatrix_eq_rowCirculant`,
    `isEntrywiseNonneg_thetaStepMatrix_iff_firstRow`, `thetaStepMatrix_firstRow_ofReal`,
    `thetaStepMatrix_firstRow_eq_sum_trig`.
  - ``, ``: `centeredThetaMatrix`,
    `rowCirculantEigenvalues_centeredDiff2FirstRow`, `centeredThetaMatrix_firstRow_ofReal`,
    `centeredThetaMatrix_firstRow_eq_sum_trig`,
    `isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2105_07403

/-! ### 1. Continuous periodic advection equation -/

/-- Exact fractional-part solution `U(x, t) = U₀({x + a t})` of the one-dimensional periodic
advection equation with transport speed `a` and initial profile `U₀`. -/
noncomputable def advectionSol (a : ℝ) (U₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  U₀ (Int.fract (x + a * t))

/-- Definitional expansion of `advectionSol`. -/
theorem advectionSol_def (a : ℝ) (U₀ : ℝ → ℝ) (x t : ℝ) :
    advectionSol a U₀ x t = U₀ (Int.fract (x + a * t)) := by rfl

/-- Pointwise evaluation of `advectionSol`. -/
@[simp, grind =]
theorem advectionSol_apply (a : ℝ) (U₀ : ℝ → ℝ) (x t : ℝ) :
    advectionSol a U₀ x t = U₀ (Int.fract (x + a * t)) := by rfl

/-- Periodic boundary condition `U(0, t) = U(1, t)` satisfied by `advectionSol`. -/
theorem advectionSol_zero_eq_one (a : ℝ) (U₀ : ℝ → ℝ) (t : ℝ) :
    advectionSol a U₀ 0 t = advectionSol a U₀ 1 t := by
  rw [advectionSol_apply, advectionSol_apply, zero_add, add_comm (1 : ℝ) (a * t),
    Int.fract_add_one]

/-- Positivity preservation of `advectionSol` on `[0, 1)`: if `U₀ ≥ 0` on `[0, 1)`, then
`U(x, t) ≥ 0` for all `x, t ∈ ℝ`. -/
theorem advectionSol_nonneg_of_Ico {a : ℝ} {U₀ : ℝ → ℝ}
    (hU₀ : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ U₀ x) (x t : ℝ) :
    0 ≤ advectionSol a U₀ x t := by
  rw [advectionSol_apply]
  exact hU₀ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Positivity preservation of `advectionSol` for initial profiles non-negative on `[0, 1]`. -/
theorem advectionSol_nonneg {a : ℝ} {U₀ : ℝ → ℝ}
    (hU₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ U₀ x) (x t : ℝ) :
    0 ≤ advectionSol a U₀ x t :=
  advectionSol_nonneg_of_Ico (fun y hy ↦ hU₀ y ⟨hy.1, hy.2.le⟩) x t

/-- When `U₀` is `1`-periodic on `ℝ`, `advectionSol a U₀ x t` coincides with `U₀ (x + a * t)`. -/
theorem advectionSol_eq_of_periodic {U₀ : ℝ → ℝ} (hper : Function.Periodic U₀ 1) (a x t : ℝ) :
    advectionSol a U₀ x t = U₀ (x + a * t) := by
  rw [advectionSol_apply, Int.fract]
  simpa [sub_eq_add_neg] using hper.int_mul (-⌊x + a * t⌋) (x + a * t)

/-- Initial condition `U(x, 0) = U₀(x)` for any `1`-periodic initial profile `U₀`. -/
theorem advectionSol_init_of_periodic {U₀ : ℝ → ℝ} (hper : Function.Periodic U₀ 1) (a x : ℝ) :
    advectionSol a U₀ x 0 = U₀ x := by
  rw [advectionSol_eq_of_periodic hper, mul_zero, add_zero]

/-- Classical PDE verification `∂_t U(x, t) = a ∂_x U(x, t)` for any `1`-periodic differentiable
initial profile `U₀`. -/
theorem advectionSol_pde_of_periodic {U₀ : ℝ → ℝ} (hper : Function.Periodic U₀ 1)
    (hdiff : Differentiable ℝ U₀) (a x t : ℝ) :
    deriv (fun s ↦ advectionSol a U₀ x s) t = a * deriv (fun y ↦ advectionSol a U₀ y t) x := by
  have ht_eq : (fun s ↦ advectionSol a U₀ x s) = fun s ↦ U₀ (x + a * s) :=
    funext fun s ↦ advectionSol_eq_of_periodic hper a x s
  have hx_eq : (fun y ↦ advectionSol a U₀ y t) = fun y ↦ U₀ (y + a * t) :=
    funext fun y ↦ advectionSol_eq_of_periodic hper a y t
  rw [ht_eq, hx_eq]
  have hdt : HasDerivAt (fun s : ℝ ↦ x + a * s) a t := by
    simpa [zero_add, mul_one] using ((hasDerivAt_id t).const_mul a).const_add x
  have hdx : HasDerivAt (fun y : ℝ ↦ y + a * t) 1 x := by
    simpa using (hasDerivAt_id x).add_const (a * t)
  have hUt : HasDerivAt (fun s ↦ U₀ (x + a * s)) (deriv U₀ (x + a * t) * a) t :=
    (hdiff (x + a * t)).hasDerivAt.comp t hdt
  have hUx : HasDerivAt (fun y ↦ U₀ (y + a * t)) (deriv U₀ (x + a * t) * 1) x :=
    (hdiff (x + a * t)).hasDerivAt.comp x hdx
  rw [hUt.deriv, hUx.deriv]
  ring

/-! ### 2. Semi-discrete and fully discrete positivity preservation -/

/-- The Courant–Friedrichs–Lewy (CFL) number `ν = a (Δt / Δx)`. -/
noncomputable def cflNumber (a Δt Δx : ℝ) : ℝ := a * (Δt / Δx)

/-- Definitional expansion of `cflNumber`. -/
theorem cflNumber_def (a Δt Δx : ℝ) : cflNumber a Δt Δx = a * (Δt / Δx) := by rfl

/-- Evaluation of `cflNumber`. -/
@[simp, grind =]
theorem cflNumber_apply (a Δt Δx : ℝ) : cflNumber a Δt Δx = a * (Δt / Δx) := by rfl

/-- Strict positivity of the CFL number when `a > 0`, `Δt > 0`, and `Δx > 0`. -/
theorem cflNumber_pos {a Δt Δx : ℝ} (ha : 0 < a) (hΔt : 0 < Δt) (hΔx : 0 < Δx) :
    0 < cflNumber a Δt Δx := by
  rw [cflNumber_apply]
  exact mul_pos ha (div_pos hΔt hΔx)

/-- Exact matrix-exponential solution `u(t) = exp((t (a / Δx)) L) u₀` of the linear semi-discrete
ODE system `u'(t) = (a / Δx) L u(t)` with initial vector `u₀`. -/
noncomputable def semiDiscreteSol {m : ℕ} (a Δx : ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  NormedSpace.exp ((t * (a / Δx)) • L) *ᵥ u₀

/-- Definitional expansion of `semiDiscreteSol`. -/
theorem semiDiscreteSol_def {m : ℕ} (a Δx : ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → ℝ) (t : ℝ) :
    semiDiscreteSol a Δx L u₀ t = NormedSpace.exp ((t * (a / Δx)) • L) *ᵥ u₀ := by rfl

/-- Componentwise evaluation of `semiDiscreteSol`. -/
@[simp, grind =]
theorem semiDiscreteSol_apply {m : ℕ} (a Δx : ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    semiDiscreteSol a Δx L u₀ t i = (NormedSpace.exp ((t * (a / Δx)) • L) *ᵥ u₀) i := by rfl

/-- Initial condition `u(0) = u₀` for `semiDiscreteSol`. -/
@[simp]
theorem semiDiscreteSol_zero {m : ℕ} (a Δx : ℝ) (L : Matrix (Fin m) (Fin m) ℝ) (u₀ : Fin m → ℝ) :
    semiDiscreteSol a Δx L u₀ 0 = u₀ := by
  rw [semiDiscreteSol_def, zero_mul, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Componentwise ODE verification `u'(t) = (a / Δx) L u(t)` for `semiDiscreteSol`. -/
theorem hasDerivAt_semiDiscreteSol_apply {m : ℕ} (a Δx : ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    HasDerivAt (fun s ↦ semiDiscreteSol a Δx L u₀ s i)
      (((a / Δx) • (L *ᵥ semiDiscreteSol a Δx L u₀ t)) i) t := by
  set c : ℝ := a / Δx
  have hfun : (fun s ↦ semiDiscreteSol a Δx L u₀ s i) =
      fun s ↦ ∑ j : Fin m, NormedSpace.exp (s • (c • L)) i j * u₀ j := by
    funext s
    rw [semiDiscreteSol_apply, Matrix.mulVec, dotProduct, mul_smul]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin m, NormedSpace.exp (s • (c • L)) i j * u₀ j)
      (∑ j : Fin m, ((NormedSpace.exp (t • (c • L)) * (c • L)) i j) * u₀ j) t :=
    HasDerivAt.fun_sum fun j _ ↦
      (Matrix.hasDerivAt_exp_smul_const_apply (c • L) t i j).mul_const (u₀ j)
  have hcomm : NormedSpace.exp (t • (c • L)) * (c • L) =
      (c • L) * NormedSpace.exp (t • (c • L)) :=
    ((Commute.refl (c • L)).smul_left t).exp_left.eq
  have hrhs : (∑ j : Fin m, ((NormedSpace.exp (t • (c • L)) * (c • L)) i j) * u₀ j) =
      ((c • (L *ᵥ semiDiscreteSol a Δx L u₀ t)) i) := by
    change ((NormedSpace.exp (t • (c • L)) * (c • L)) *ᵥ u₀) i = _
    rw [hcomm, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← mul_smul, ← semiDiscreteSol_def]
  rwa [← hfun, hrhs] at hsum

/-- A linear spatial semi-discretization `u'(t) = (a / Δx) L u(t)` is **positivity preserving** if
for every componentwise non-negative initial vector `u₀`, the solution `u(t)` remains componentwise
non-negative for all `t > 0`. -/
def IsSemiDiscretePosPreserving {m : ℕ} (a Δx : ℝ) (L : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ u₀ : Fin m → ℝ, (∀ i, 0 ≤ u₀ i) → ∀ t : ℝ, 0 < t → ∀ i, 0 ≤ semiDiscreteSol a Δx L u₀ t i

/-- Definitional expansion of `IsSemiDiscretePosPreserving`. -/
theorem isSemiDiscretePosPreserving_def {m : ℕ} (a Δx : ℝ) (L : Matrix (Fin m) (Fin m) ℝ) :
    IsSemiDiscretePosPreserving a Δx L ↔
      ∀ u₀ : Fin m → ℝ, (∀ i, 0 ≤ u₀ i) →
        ∀ t : ℝ, 0 < t → ∀ i, 0 ≤ semiDiscreteSol a Δx L u₀ t i := by rfl

/-- Characterization of `IsSemiDiscretePosPreserving` via componentwise non-negativity. -/
@[simp, grind =]
theorem isSemiDiscretePosPreserving_iff {m : ℕ} {a Δx : ℝ} {L : Matrix (Fin m) (Fin m) ℝ} :
    IsSemiDiscretePosPreserving a Δx L ↔
      ∀ u₀ : Fin m → ℝ, (∀ i, 0 ≤ u₀ i) →
        ∀ t : ℝ, 0 < t → ∀ i, 0 ≤ semiDiscreteSol a Δx L u₀ t i := by rfl

/-- **Hundsdorfer–Verwer characterization of semi-discrete positivity preservation**: when `a > 0`
and `Δx > 0`, the semi-discrete system `u'(t) = (a / Δx) L u(t)` is positivity preserving if and
only if `L` is a Metzler matrix (`∀ i j, i ≠ j → 0 ≤ L i j`). -/
theorem isSemiDiscretePosPreserving_iff_isMetzler {m : ℕ} {a Δx : ℝ}
    (ha : 0 < a) (hΔx : 0 < Δx) (L : Matrix (Fin m) (Fin m) ℝ) :
    IsSemiDiscretePosPreserving a Δx L ↔ L.IsMetzler := by
  have hc : 0 < a / Δx := div_pos ha hΔx
  rw [isSemiDiscretePosPreserving_iff, Matrix.isMetzler_iff_forall_exp_mulVec_nonneg]
  refine ⟨fun h s hs u₀ hu₀ i ↦ ?_, fun h u₀ hu₀ t ht i ↦ ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simpa [zero_smul, NormedSpace.exp_zero] using hu₀ i
    · have hsol := h u₀ hu₀ (s / (a / Δx)) (div_pos hs_pos hc) i
      rwa [semiDiscreteSol_apply, div_mul_cancel₀ s hc.ne'] at hsol
  · rw [semiDiscreteSol_apply]
    exact h (t * (a / Δx)) (mul_pos ht hc).le u₀ hu₀ i

/-- A fully discrete one-step iteration `u^{n+1} = M u^n` is **positivity preserving** if for every
componentwise non-negative initial vector `u⁰`, all iterates `u^n = M^n u⁰` (`n ≥ 1`) remain
componentwise non-negative. -/
def IsFullyDiscretePosPreserving {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ u₀ : Fin m → ℝ, (∀ i, 0 ≤ u₀ i) → ∀ n : ℕ, 1 ≤ n → ∀ i, 0 ≤ ((M ^ n) *ᵥ u₀) i

/-- Definitional expansion of `IsFullyDiscretePosPreserving`. -/
theorem isFullyDiscretePosPreserving_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    IsFullyDiscretePosPreserving M ↔
      ∀ u₀ : Fin m → ℝ, (∀ i, 0 ≤ u₀ i) → ∀ n : ℕ, 1 ≤ n → ∀ i, 0 ≤ ((M ^ n) *ᵥ u₀) i := by rfl

/-- Characterization of `IsFullyDiscretePosPreserving` on positive step counts `n ≥ 1`. -/
@[simp, grind =]
theorem isFullyDiscretePosPreserving_iff {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} :
    IsFullyDiscretePosPreserving M ↔
      ∀ u₀ : Fin m → ℝ, (∀ i, 0 ≤ u₀ i) → ∀ n : ℕ, 1 ≤ n → ∀ i, 0 ≤ ((M ^ n) *ᵥ u₀) i := by rfl

/-- **Equivalence of fully discrete positivity preservation and entrywise non-negativity**:
the iteration `u^{n+1} = M u^n` is positivity preserving if and only if `M` is entrywise
non-negative (`M ≥ 0`). -/
theorem isFullyDiscretePosPreserving_iff_isEntrywiseNonneg {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) :
    IsFullyDiscretePosPreserving M ↔ M.IsEntrywiseNonneg := by
  rw [isFullyDiscretePosPreserving_iff, Matrix.isEntrywiseNonneg_iff_forall_mulVec_nonneg]
  refine ⟨fun h x hx i ↦ ?_, fun h u₀ hu₀ n _ i ↦ ?_⟩
  · simpa [pow_one] using h x hx 1 le_rfl i
  · exact ((Matrix.isEntrywiseNonneg_iff_forall_mulVec_nonneg M).mpr h |>.pow n).mulVec_nonneg hu₀ i

/-! ### 3. Upwind and second-order centered spatial matrices -/

/-- First row `(-1, 1, 0, …, 0)` of the first-order periodic upwind spatial discretization matrix
of size `m × m` (handling `m = 1` by wrap-around `1 - 1 = 0`). -/
def upwindFirstRow (m : ℕ) : Fin m → ℝ :=
  fun j ↦ (if (j : ℕ) = 1 then (1 : ℝ) else 0) - (if (j : ℕ) = 0 then 1 else 0)

/-- Definitional expansion of `upwindFirstRow`. -/
theorem upwindFirstRow_def (m : ℕ) :
    upwindFirstRow m =
      fun j : Fin m ↦ (if (j : ℕ) = 1 then (1 : ℝ) else 0) - (if (j : ℕ) = 0 then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `upwindFirstRow`. -/
@[simp, grind =]
theorem upwindFirstRow_apply (m : ℕ) (j : Fin m) :
    upwindFirstRow m j =
      (if (j : ℕ) = 1 then (1 : ℝ) else 0) - (if (j : ℕ) = 0 then 1 else 0) := by rfl

/-- First-order periodic upwind spatial discretization matrix
`L = rowCirculant (upwindFirstRow m)`. -/
def upwindMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.rowCirculant (upwindFirstRow m)

/-- Definitional expansion of `upwindMatrix`. -/
theorem upwindMatrix_def (m : ℕ) : upwindMatrix m = Matrix.rowCirculant (upwindFirstRow m) := by
  rfl

/-- Entrywise evaluation of `upwindMatrix`. -/
@[simp, grind =]
theorem upwindMatrix_apply (m : ℕ) (i j : Fin m) :
    upwindMatrix m i j =
      (if ((j - i : Fin m) : ℕ) = 1 then (1 : ℝ) else 0) -
        (if ((j - i : Fin m) : ℕ) = 0 then 1 else 0) := by
  rw [upwindMatrix_def, Matrix.rowCirculant_apply, upwindFirstRow_apply]

/-- The periodic upwind spatial matrix `upwindMatrix m` is Metzler for every `m : ℕ`. -/
theorem upwindMatrix_isMetzler (m : ℕ) : (upwindMatrix m).IsMetzler := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Matrix.isMetzler_iff]
    exact fun i ↦ Fin.elim0 i
  · have : NeZero m := ⟨hm_pos.ne'⟩
    rw [Matrix.isMetzler_iff]
    intro i j hij
    have hsub_ne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    have hval_ne : ((j - i : Fin m) : ℕ) ≠ 0 := fun h0 ↦ hsub_ne (Fin.ext h0)
    rw [upwindMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hval_ne, sub_zero]
    split_ifs <;> norm_num

/-- Positivity preservation of the exact semi-discrete upwind system for `a > 0` and `Δx > 0`. -/
theorem isSemiDiscretePosPreserving_upwindMatrix {m : ℕ} {a Δx : ℝ}
    (ha : 0 < a) (hΔx : 0 < Δx) :
    IsSemiDiscretePosPreserving a Δx (upwindMatrix m) :=
  (isSemiDiscretePosPreserving_iff_isMetzler ha hΔx (upwindMatrix m)).mpr (upwindMatrix_isMetzler m)

/-- Forward-Euler positivity preservation for the periodic upwind scheme (`m ≥ 2`, `ν > 0`):
`I + ν L ≥ 0` if and only if the CFL condition `ν ≤ 1` holds. -/
theorem isEntrywiseNonneg_one_add_smul_upwindMatrix_iff {m : ℕ} (hm : 2 ≤ m) {ν : ℝ}
    (hν : 0 < ν) :
    (1 + ν • upwindMatrix m).IsEntrywiseNonneg ↔ ν ≤ 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [Matrix.isEntrywiseNonneg_iff]
  constructor
  · intro h
    have h00 := h 0 0
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      upwindMatrix_apply, sub_self, Fin.val_zero] at h00
    norm_num at h00
    linarith [hν, h00, hm]
  · intro hν1 i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        upwindMatrix_apply, sub_self, Fin.val_zero]
      norm_num
      linarith
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply,
        smul_eq_mul]
      exact mul_nonneg hν.le ((upwindMatrix_isMetzler m).offDiag hij)

/-- First row `(0, 1/2, 0, …, 0, -1/2)` of the second-order periodic centered-difference spatial
discretization matrix (defined symmetrically so skew-symmetry holds unconditionally for all `m`). -/
noncomputable def centeredDiff2FirstRow (m : ℕ) : Fin m → ℝ :=
  fun j ↦ (if (j : ℕ) = 1 then (1 / 2 : ℝ) else 0) -
    (if (j : ℕ) + 1 = m ∧ 0 < (j : ℕ) then (1 / 2 : ℝ) else 0)

/-- Definitional expansion of `centeredDiff2FirstRow`. -/
theorem centeredDiff2FirstRow_def (m : ℕ) :
    centeredDiff2FirstRow m =
      fun j : Fin m ↦ (if (j : ℕ) = 1 then (1 / 2 : ℝ) else 0) -
        (if (j : ℕ) + 1 = m ∧ 0 < (j : ℕ) then (1 / 2 : ℝ) else 0) := by rfl

/-- Entrywise evaluation of `centeredDiff2FirstRow`. -/
@[simp, grind =]
theorem centeredDiff2FirstRow_apply (m : ℕ) (j : Fin m) :
    centeredDiff2FirstRow m j =
      (if (j : ℕ) = 1 then (1 / 2 : ℝ) else 0) -
        (if (j : ℕ) + 1 = m ∧ 0 < (j : ℕ) then (1 / 2 : ℝ) else 0) := by rfl

/-- Simplified `if-else` formula for `centeredDiff2FirstRow m j` when `m ≥ 3`. -/
theorem centeredDiff2FirstRow_eq_of_three_le {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    centeredDiff2FirstRow m j =
      if (j : ℕ) = 1 then (1 / 2 : ℝ) else if (j : ℕ) + 1 = m then (-1 / 2 : ℝ) else 0 := by
  rw [centeredDiff2FirstRow_apply]
  by_cases hj1 : (j : ℕ) = 1
  · have hjm : ¬ ((j : ℕ) + 1 = m) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjm,
      ite_eq_left_iff.mpr fun h ↦ absurd hj1 h]
    ring
  · by_cases hjm : (j : ℕ) + 1 = m
    · have hjpos : 0 < (j : ℕ) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hjm, hjpos⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_left_iff.mpr fun h ↦ absurd hjm h]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_right_iff.mpr fun h ↦ absurd h hjm]
      ring

/-- Second-order periodic centered-difference spatial discretization matrix
`L = rowCirculant (centeredDiff2FirstRow m)`. -/
noncomputable def centeredDiff2Matrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.rowCirculant (centeredDiff2FirstRow m)

/-- Definitional expansion of `centeredDiff2Matrix`. -/
theorem centeredDiff2Matrix_def (m : ℕ) :
    centeredDiff2Matrix m = Matrix.rowCirculant (centeredDiff2FirstRow m) := by rfl

/-- Entrywise evaluation of `centeredDiff2Matrix`. -/
@[simp, grind =]
theorem centeredDiff2Matrix_apply (m : ℕ) (i j : Fin m) :
    centeredDiff2Matrix m i j = centeredDiff2FirstRow m (j - i) := by
  rw [centeredDiff2Matrix_def, Matrix.rowCirculant_apply]

/-- Superdiagonal entry `L_{0, 1} = 1 / 2` of `centeredDiff2Matrix m` for `m ≥ 3`. -/
theorem centeredDiff2Matrix_zero_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    centeredDiff2Matrix m 0 ⟨1, by omega⟩ = 1 / 2 := by
  rw [centeredDiff2Matrix_apply, sub_zero, centeredDiff2FirstRow_eq_of_three_le hm]
  simp

/-- Top-right corner entry `L_{0, m - 1} = -1 / 2` of `centeredDiff2Matrix m` for `m ≥ 3`. -/
theorem centeredDiff2Matrix_zero_last {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    centeredDiff2Matrix m 0 ⟨m - 1, by omega⟩ = -1 / 2 := by
  rw [centeredDiff2Matrix_apply, sub_zero, centeredDiff2FirstRow_eq_of_three_le hm]
  have hne1 : m - 1 ≠ 1 := by omega
  have hlast : m - 1 + 1 = m := by omega
  simp [hne1, hlast]

/-- Bottom-left corner entry `L_{m - 1, 0} = 1 / 2` of `centeredDiff2Matrix m` for `m ≥ 3`. -/
theorem centeredDiff2Matrix_last_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    centeredDiff2Matrix m ⟨m - 1, by omega⟩ 0 = 1 / 2 := by
  rw [centeredDiff2Matrix_apply, zero_sub]
  have hneg : (-⟨m - 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_neg', show m - (m - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  rw [hneg, centeredDiff2FirstRow_eq_of_three_le hm]
  simp

/-- General interior subdiagonal entry `L_{i, i - 1} = -1 / 2` of `centeredDiff2Matrix m`
for `m ≥ 3` and `1 ≤ i < m`. -/
theorem centeredDiff2Matrix_subdiag {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (hi : 1 ≤ (i : ℕ)) :
    centeredDiff2Matrix m i ⟨(i : ℕ) - 1, by omega⟩ = -1 / 2 := by
  rw [centeredDiff2Matrix_apply, centeredDiff2FirstRow_eq_of_three_le hm]
  have hdiff : ((⟨(i : ℕ) - 1, by omega⟩ - i : Fin m) : ℕ) = m - 1 := by
    rw [Fin.val_sub, show m - (i : ℕ) + ((i : ℕ) - 1) = m - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hne1 : m - 1 ≠ 1 := by omega
  have hlast : m - 1 + 1 = m := by omega
  simp [hdiff, hne1, hlast]

/-- General interior superdiagonal entry `L_{i, i + 1} = 1 / 2` of `centeredDiff2Matrix m`
for `m ≥ 3` and `i + 1 < m`. -/
theorem centeredDiff2Matrix_superdiag {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (hi : (i : ℕ) + 1 < m) :
    centeredDiff2Matrix m i ⟨(i : ℕ) + 1, hi⟩ = 1 / 2 := by
  rw [centeredDiff2Matrix_apply, centeredDiff2FirstRow_eq_of_three_le hm]
  have hdiff : ((⟨(i : ℕ) + 1, hi⟩ - i : Fin m) : ℕ) = 1 := by
    rw [Fin.val_sub, show m - (i : ℕ) + ((i : ℕ) + 1) = 1 + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [hdiff]

/-- Unconditional skew-symmetry `Lᵀ = -L` of `centeredDiff2Matrix m` for every `m : ℕ`. -/
theorem transpose_centeredDiff2Matrix (m : ℕ) :
    (centeredDiff2Matrix m)ᵀ = -centeredDiff2Matrix m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · ext i; exact Fin.elim0 i
  · have : NeZero m := ⟨hm_pos.ne'⟩
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, centeredDiff2Matrix_apply]
    rw [(neg_sub i j).symm]
    set k : Fin m := i - j
    rw [centeredDiff2FirstRow_apply, centeredDiff2FirstRow_apply]
    by_cases hk0 : (k : ℕ) = 0
    · have hk_zero : k = 0 := Fin.ext hk0
      rw [hk_zero, neg_zero, Fin.val_zero]
      norm_num
    · have hneg_val : ((-k : Fin m) : ℕ) = m - (k : ℕ) := by
        rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      rw [hneg_val]
      have hk_lt : (k : ℕ) < m := k.isLt
      have h1 : (m - (k : ℕ) = 1) ↔ ((k : ℕ) + 1 = m ∧ 0 < (k : ℕ)) := by omega
      have h2 : (m - (k : ℕ) + 1 = m ∧ 0 < m - (k : ℕ)) ↔ ((k : ℕ) = 1) := by omega
      simp only [h1, h2]
      ring

/-- For `m ≥ 3`, `centeredDiff2Matrix m` is not a Metzler matrix (`L_{0, m - 1} = -1 / 2 < 0`). -/
theorem not_isMetzler_centeredDiff2Matrix {m : ℕ} (hm : 3 ≤ m) :
    ¬ (centeredDiff2Matrix m).IsMetzler := by
  have : NeZero m := ⟨by omega⟩
  rw [Matrix.isMetzler_iff]
  intro hM
  have hne : (0 : Fin m) ≠ ⟨m - 1, by omega⟩ := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hge := hM 0 ⟨m - 1, by omega⟩ hne
  rw [centeredDiff2Matrix_zero_last hm] at hge
  linarith

/-- For `m ≥ 3`, `a > 0`, and `Δx > 0`, the second-order centered spatial semi-discretization is
not positivity preserving. -/
theorem not_isSemiDiscretePosPreserving_centeredDiff2Matrix {m : ℕ} (hm : 3 ≤ m)
    {a Δx : ℝ} (ha : 0 < a) (hΔx : 0 < Δx) :
    ¬ IsSemiDiscretePosPreserving a Δx (centeredDiff2Matrix m) := by
  rw [isSemiDiscretePosPreserving_iff_isMetzler ha hΔx]
  exact not_isMetzler_centeredDiff2Matrix hm

/-- Forward-Euler discretization coupled with `centeredDiff2Matrix m` (`m ≥ 3`) is never entrywise
non-negative for any step ratio `ν > 0`. -/
theorem not_isEntrywiseNonneg_one_add_smul_centeredDiff2Matrix {m : ℕ} (hm : 3 ≤ m)
    {ν : ℝ} (hν : 0 < ν) :
    ¬ (1 + ν • centeredDiff2Matrix m).IsEntrywiseNonneg := by
  have : NeZero m := ⟨by omega⟩
  rw [Matrix.isEntrywiseNonneg_iff]
  intro h
  have hne : (0 : Fin m) ≠ ⟨m - 1, by omega⟩ := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hentry := h 0 ⟨m - 1, by omega⟩
  simp only [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.smul_apply,
    smul_eq_mul, centeredDiff2Matrix_zero_last hm] at hentry
  linarith

/-! ### 4. θ-method time discretization and skew-symmetric invertibility -/

/-- Rational stability function `R(z) = (1 + (1 - θ) z) / (1 - θ z)` of the one-step `θ`-method. -/
noncomputable def thetaStabilityFun (θ : ℝ) (z : ℂ) : ℂ :=
  (1 + (1 - (θ : ℂ)) * z) / (1 - (θ : ℂ) * z)

/-- Definitional expansion of `thetaStabilityFun`. -/
theorem thetaStabilityFun_def (θ : ℝ) (z : ℂ) :
    thetaStabilityFun θ z = (1 + (1 - (θ : ℂ)) * z) / (1 - (θ : ℂ) * z) := by rfl

/-- Evaluation of `thetaStabilityFun`. -/
@[simp, grind =]
theorem thetaStabilityFun_apply (θ : ℝ) (z : ℂ) :
    thetaStabilityFun θ z = (1 + (1 - (θ : ℂ)) * z) / (1 - (θ : ℂ) * z) := by rfl

/-- Full one-step transition matrix `M = (I - θ ν L)⁻¹ (I + (1 - θ) ν L)` obtained by coupling a
spatial discretization matrix `L` with the `θ`-method at CFL number `ν`. -/
noncomputable def thetaStepMatrix {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (θ ν : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - (θ * ν) • L)⁻¹ * (1 + ((1 - θ) * ν) • L)

/-- Definitional expansion of `thetaStepMatrix`. -/
theorem thetaStepMatrix_def {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (θ ν : ℝ) :
    thetaStepMatrix L θ ν = (1 - (θ * ν) • L)⁻¹ * (1 + ((1 - θ) * ν) • L) := by rfl

/-- Entrywise evaluation of `thetaStepMatrix`. -/
@[simp, grind =]
theorem thetaStepMatrix_apply {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (θ ν : ℝ) (i j : Fin m) :
    thetaStepMatrix L θ ν i j = ((1 - (θ * ν) • L)⁻¹ * (1 + ((1 - θ) * ν) • L)) i j := by rfl

/-- For `θ = 0` (explicit forward Euler), `thetaStepMatrix L 0 ν` reduces to `1 + ν • L`. -/
@[simp]
theorem thetaStepMatrix_theta_zero {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) :
    thetaStepMatrix L 0 ν = 1 + ν • L := by
  rw [thetaStepMatrix_def]; simp

/-- At zero CFL number `ν = 0`, `thetaStepMatrix L θ 0` is the identity matrix. -/
@[simp]
theorem thetaStepMatrix_nu_zero {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    thetaStepMatrix L θ 0 = 1 := by
  rw [thetaStepMatrix_def]; simp

/-- Full discretization matrix `M(m, θ, ν)` for the second-order centered spatial discretization
coupled with the `θ`-method in time. -/
noncomputable def centeredThetaMatrix (m : ℕ) (θ ν : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  thetaStepMatrix (centeredDiff2Matrix m) θ ν

/-- Definitional expansion of `centeredThetaMatrix`. -/
theorem centeredThetaMatrix_def (m : ℕ) (θ ν : ℝ) :
    centeredThetaMatrix m θ ν = thetaStepMatrix (centeredDiff2Matrix m) θ ν := by rfl

/-- Entrywise evaluation of `centeredThetaMatrix`. -/
@[simp, grind =]
theorem centeredThetaMatrix_apply (m : ℕ) (θ ν : ℝ) (i j : Fin m) :
    centeredThetaMatrix m θ ν i j =
      ((1 - (θ * ν) • centeredDiff2Matrix m)⁻¹ *
        (1 + ((1 - θ) * ν) • centeredDiff2Matrix m)) i j := by
  rw [centeredThetaMatrix_def, thetaStepMatrix_apply]

/-- Forward-Euler specialization `M(m, 0, ν) = I + ν L` for `centeredThetaMatrix`. -/
@[simp]
theorem centeredThetaMatrix_theta_zero (m : ℕ) (ν : ℝ) :
    centeredThetaMatrix m 0 ν = 1 + ν • centeredDiff2Matrix m := by
  rw [centeredThetaMatrix_def, thetaStepMatrix_theta_zero]

/-- Zero-CFL specialization `M(m, θ, 0) = I` for `centeredThetaMatrix`. -/
@[simp]
theorem centeredThetaMatrix_nu_zero (m : ℕ) (θ : ℝ) :
    centeredThetaMatrix m θ 0 = 1 := by
  rw [centeredThetaMatrix_def, thetaStepMatrix_nu_zero]

private lemma dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg {m : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} (hskew : Lᵀ = -L) (v : Fin m → ℝ) :
    dotProduct v (L *ᵥ v) = 0 := by
  have h1 : dotProduct v (L *ᵥ v) = -dotProduct v (L *ᵥ v) := by
    calc
      dotProduct v (L *ᵥ v) = dotProduct (v ᵥ* L) v := Matrix.dotProduct_mulVec v L v
      _ = dotProduct (Lᵀ *ᵥ v) v := by rw [Matrix.mulVec_transpose]
      _ = -dotProduct v (L *ᵥ v) := by
        rw [hskew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- **Unconditional real skew-symmetric shifted invertibility**: if `Lᵀ = -L`, then `I - c L` is
invertible over `ℝ` for every scalar `c : ℝ`. -/
theorem isUnit_one_sub_smul_of_transpose_eq_neg {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hskew : Lᵀ = -L) (c : ℝ) :
    IsUnit (1 - c • L) := by
  set A : Matrix (Fin m) (Fin m) ℝ := 1 - c • L
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hdot : dotProduct v (A *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have hexp : dotProduct v (A *ᵥ v) = dotProduct v v := by
      simp only [A, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg hskew v,
        mul_zero, sub_zero]
    rw [hexp] at hdot
    ext i
    by_contra hvi
    have hpos : 0 < v i * v i := mul_self_pos.mpr hvi
    have hle : v i * v i ≤ ∑ k : Fin m, v k * v k :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ i)
    change ∑ k : Fin m, v k * v k = 0 at hdot
    linarith
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofBijective A.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show Matrix.toLin' B = e.symm.toLinearMap from
      Matrix.toLin'_toMatrix' _]
    exact LinearMap.ext e.apply_symm_apply
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  have hdet_mul : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  rw [hdet, zero_mul] at hdet_mul
  exact zero_ne_one hdet_mul

/-- Left-resolved matrix equation `(I - θ ν L) M = I + (1 - θ) ν L` for skew-symmetric `L`. -/
theorem one_sub_smul_mul_thetaStepMatrix {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hskew : Lᵀ = -L) (θ ν : ℝ) :
    (1 - (θ * ν) • L) * thetaStepMatrix L θ ν = 1 + ((1 - θ) * ν) • L := by
  have hunit : IsUnit (1 - (θ * ν) • L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_transpose_eq_neg hskew (θ * ν))
  rw [thetaStepMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

/-- Right-resolved matrix equation `M (I - θ ν L) = I + (1 - θ) ν L` for skew-symmetric `L`. -/
theorem thetaStepMatrix_mul_one_sub_smul {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hskew : Lᵀ = -L) (θ ν : ℝ) :
    thetaStepMatrix L θ ν * (1 - (θ * ν) • L) = 1 + ((1 - θ) * ν) • L := by
  have hunit : IsUnit (1 - (θ * ν) • L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_transpose_eq_neg hskew (θ * ν))
  have hcomm : (1 + ((1 - θ) * ν) • L) * (1 - (θ * ν) • L) =
      (1 - (θ * ν) • L) * (1 + ((1 - θ) * ν) • L) :=
    ((Commute.one_left _).add_left
      ((Commute.one_right (((1 - θ) * ν) • L)).sub_right
        (((Commute.refl L).smul_left ((1 - θ) * ν)).smul_right (θ * ν)))).eq
  rw [thetaStepMatrix_def, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- Equivalence between the implicit `θ`-method step
`u^{n+1} = u^n + ν ((1 - θ) L u^n + θ L u^{n+1})` and the explicit linear iteration
`u^{n+1} = M u^n` for any skew-symmetric spatial matrix `L`. -/
theorem thetaStep_eq_iff_mulVec_thetaStepMatrix {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hskew : Lᵀ = -L) (θ ν : ℝ) (u u_next : Fin m → ℝ) :
    u_next = u + ν • ((1 - θ) • (L *ᵥ u) + θ • (L *ᵥ u_next)) ↔
      u_next = thetaStepMatrix L θ ν *ᵥ u := by
  have hunit : IsUnit (1 - (θ * ν) • L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_transpose_eq_neg hskew (θ * ν))
  have hrewrite :
      (u_next = u + ν • ((1 - θ) • (L *ᵥ u) + θ • (L *ᵥ u_next))) ↔
        (1 - (θ * ν) • L) *ᵥ u_next = (1 + ((1 - θ) * ν) • L) *ᵥ u := by
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    · have hi := congrFun h i
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
  rw [hrewrite]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul := congrArg ((1 - (θ * ν) • L)⁻¹ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, thetaStepMatrix_def] using hmul
  · rintro rfl
    rw [Matrix.mulVec_mulVec, one_sub_smul_mul_thetaStepMatrix hskew]

/-! ### 5. Unitary discrete Fourier analysis for row-circulant matrices -/

/-- Evenly spaced discrete Fourier angle `ξ_ℓ = 2 π ℓ / m` (`0 ≤ ℓ < m`, corresponding to
`2 π (ℓ - 1) / m` in `1`-based indexing). -/
noncomputable def fourierAngle (m : ℕ) (ℓ : Fin m) : ℝ := 2 * Real.pi * (ℓ : ℝ) / (m : ℝ)

/-- Definitional expansion of `fourierAngle`. -/
theorem fourierAngle_def (m : ℕ) (ℓ : Fin m) :
    fourierAngle m ℓ = 2 * Real.pi * (ℓ : ℝ) / (m : ℝ) := by rfl

/-- Evaluation of `fourierAngle`. -/
@[simp, grind =]
theorem fourierAngle_apply (m : ℕ) (ℓ : Fin m) :
    fourierAngle m ℓ = 2 * Real.pi * (ℓ : ℝ) / (m : ℝ) := by rfl

/-- At `ℓ = 0`, the discrete Fourier angle vanishes (`ξ_1 = 0`). -/
theorem fourierAngle_zero (m : ℕ) [NeZero m] : fourierAngle m 0 = 0 := by
  simp [fourierAngle_apply]

/-- Each `exp(i ξ_ℓ)` is an `m`-th root of unity: `exp(i ξ_ℓ)^m = 1`. -/
theorem exp_I_mul_fourierAngle_pow (m : ℕ) [NeZero m] (ℓ : Fin m) :
    Complex.exp (Complex.I * fourierAngle m ℓ) ^ m = 1 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [← Complex.exp_nat_mul, fourierAngle_apply]
  push_cast
  have hexp_eq :
      (m : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) * (ℓ : ℂ) / (m : ℂ))) =
        ((ℓ : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
  rw [hexp_eq, Complex.exp_nat_mul_two_pi_mul_I]

/-- Unitary matrix `𝓕 = posDFTMatrix m` of normalized discrete Fourier eigenvectors, with entries
`f_{j, ℓ} = (1 / √m) exp(i j ξ_ℓ)`. -/
noncomputable def dftUnitary (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := Matrix.posDFTMatrix m

/-- Definitional expansion of `dftUnitary`. -/
theorem dftUnitary_def (m : ℕ) : dftUnitary m = Matrix.posDFTMatrix m := by rfl

/-- Entrywise formula `f_{j, ℓ} = (√m)⁻¹ exp(i j ξ_ℓ)` for `dftUnitary`. -/
@[simp, grind =]
theorem dftUnitary_apply (m : ℕ) (j ℓ : Fin m) :
    dftUnitary m j ℓ =
      (Real.sqrt m : ℂ)⁻¹ * Complex.exp (Complex.I * (j : ℂ) * fourierAngle m ℓ) := by
  rw [dftUnitary_def, Matrix.posDFTMatrix_apply, fourierAngle_apply]
  congr 2; push_cast; ring

/-- `dftUnitary m` belongs to the `m × m` complex unitary group for `m ≠ 0`. -/
theorem dftUnitary_mem_unitaryGroup (m : ℕ) [NeZero m] :
    dftUnitary m ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [dftUnitary_def]; exact Matrix.posDFTMatrix_mem_unitaryGroup m

/-- Orthonormality of columns `(dftUnitary m)ᴴ * dftUnitary m = 1`. -/
@[simp]
theorem dftUnitary_conjTranspose_mul_self (m : ℕ) [NeZero m] :
    (dftUnitary m)ᴴ * dftUnitary m = 1 := by
  rw [dftUnitary_def]; exact Matrix.posDFTMatrix_conjTranspose_mul_self m

/-- Orthonormality of rows `dftUnitary m * (dftUnitary m)ᴴ = 1`. -/
@[simp]
theorem dftUnitary_mul_conjTranspose_self (m : ℕ) [NeZero m] :
    dftUnitary m * (dftUnitary m)ᴴ = 1 := by
  rw [dftUnitary_def]; exact Matrix.posDFTMatrix_mul_conjTranspose_self m

/-- Eigenvalues `λ_ℓ = ∑_{r=0}^{m-1} c_r exp(i r ξ_ℓ)` of the real row-circulant matrix
`Matrix.rowCirculant c` in the basis of `dftUnitary m`. -/
noncomputable def rowCirculantEigenvalues {m : ℕ} (c : Fin m → ℝ) (ℓ : Fin m) : ℂ :=
  ∑ r : Fin m, (c r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)

/-- Definitional expansion of `rowCirculantEigenvalues`. -/
theorem rowCirculantEigenvalues_def {m : ℕ} (c : Fin m → ℝ) (ℓ : Fin m) :
    rowCirculantEigenvalues c ℓ =
      ∑ r : Fin m, (c r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ) := by rfl

/-- Evaluation of `rowCirculantEigenvalues`. -/
@[simp, grind =]
theorem rowCirculantEigenvalues_apply {m : ℕ} (c : Fin m → ℝ) (ℓ : Fin m) :
    rowCirculantEigenvalues c ℓ =
      ∑ r : Fin m, (c r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ) := by rfl

/-- **Unitary Fourier eigendecomposition of real row-circulant matrices**:
`L = 𝓕 Λ 𝓕*` where `Λ = diagonal (rowCirculantEigenvalues c)`. -/
theorem rowCirculant_map_ofReal_eq_dftUnitary_conj {m : ℕ} [NeZero m] (c : Fin m → ℝ) :
    (Matrix.rowCirculant c).map Complex.ofReal =
      dftUnitary m * Matrix.diagonal (rowCirculantEigenvalues c) * (dftUnitary m)ᴴ := by
  have hmul :
      (Matrix.rowCirculant c).map Complex.ofReal * dftUnitary m =
        dftUnitary m * Matrix.diagonal (rowCirculantEigenvalues c) := by
    ext j ℓ
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.map_rowCirculant]
    set ζ : ℂ := Complex.exp (Complex.I * fourierAngle m ℓ)
    have hζ_pow : ζ ^ m = 1 := exp_I_mul_fourierAngle_pow m ℓ
    have hpow_eq : ∀ k : Fin m,
        Complex.exp (Complex.I * (k : ℂ) * fourierAngle m ℓ) = ζ ^ (k : ℕ) := fun k ↦ by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have heig := congrFun
      (Matrix.rowCirculant_mulVec_pow hζ_pow (fun r : Fin m ↦ (c r : ℂ))) j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Matrix.eval_circulantPoly] at heig
    simp_rw [show ∀ k : Fin m, dftUnitary m k ℓ = (Real.sqrt m : ℂ)⁻¹ * ζ ^ (k : ℕ) from
      fun k ↦ by rw [dftUnitary_apply, hpow_eq k]]
    have hsum :
        (∑ k : Fin m,
            Matrix.rowCirculant (fun r ↦ (c r : ℂ)) j k * ((Real.sqrt m : ℂ)⁻¹ * ζ ^ (k : ℕ))) =
          (Real.sqrt m : ℂ)⁻¹ *
            ∑ k : Fin m, Matrix.rowCirculant (fun r ↦ (c r : ℂ)) j k * ζ ^ (k : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, heig, show (∑ r : Fin m, (c r : ℂ) * ζ ^ (r : ℕ)) = rowCirculantEigenvalues c ℓ from
      (rowCirculantEigenvalues_apply c ℓ).symm ▸
        Finset.sum_congr rfl fun r _ ↦ by rw [hpow_eq r]]
    ring
  calc
    (Matrix.rowCirculant c).map Complex.ofReal
      = ((Matrix.rowCirculant c).map Complex.ofReal * dftUnitary m) * (dftUnitary m)ᴴ := by
        rw [Matrix.mul_assoc, dftUnitary_mul_conjTranspose_self, Matrix.mul_one]
    _ = dftUnitary m * Matrix.diagonal (rowCirculantEigenvalues c) * (dftUnitary m)ᴴ := by
        rw [hmul]

/-- **Spectral representation of `thetaStepMatrix` (`M = 𝓕 R(ν Λ) 𝓕*`)**: for any skew-symmetric
row-circulant real matrix `L = rowCirculant c` with purely imaginary eigenvalues `λ_ℓ = i ψ_ℓ`,
`thetaStepMatrix L θ ν` is unitarily diagonalized by `dftUnitary m` with eigenvalues
`thetaStabilityFun θ (ν (i ψ_ℓ))`. -/
theorem thetaStepMatrix_map_ofReal_eq_dftUnitary_conj {m : ℕ} [NeZero m] {c : Fin m → ℝ}
    (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c) {ψ : Fin m → ℝ}
    (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ)) (θ ν : ℝ) :
    (thetaStepMatrix (Matrix.rowCirculant c) θ ν).map Complex.ofReal =
      dftUnitary m *
        Matrix.diagonal (fun ℓ ↦ thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))) *
        (dftUnitary m)ᴴ := by
  set L : Matrix (Fin m) (Fin m) ℝ := Matrix.rowCirculant c
  set F : Matrix (Fin m) (Fin m) ℂ := dftUnitary m
  have hF_mul : Fᴴ * F = 1 := dftUnitary_conjTranspose_mul_self m
  have hmul_F : F * Fᴴ = 1 := dftUnitary_mul_conjTranspose_self m
  have h1_eq : (1 : Matrix (Fin m) (Fin m) ℂ) = F * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Fᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hmul_F]
  have hL_map : L.map Complex.ofReal = F * Matrix.diagonal (rowCirculantEigenvalues c) * Fᴴ :=
    rowCirculant_map_ofReal_eq_dftUnitary_conj c
  have hsmul_map : ∀ α : ℝ,
      ((α • L).map Complex.ofReal) =
        F * Matrix.diagonal (fun ℓ ↦ (α : ℂ) * rowCirculantEigenvalues c ℓ) * Fᴴ := fun α ↦ by
    have hmap : (α • L).map Complex.ofReal = (α : ℂ) • L.map Complex.ofReal := by
      ext i j; simp [Complex.ofReal_mul]
    have hdiag : (α : ℂ) • Matrix.diagonal (rowCirculantEigenvalues c) =
        Matrix.diagonal (fun ℓ ↦ (α : ℂ) * rowCirculantEigenvalues c ℓ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    simp only [hmap, hL_map, ← hdiag, Matrix.smul_mul, Matrix.mul_smul]
  have hA_map :
      ((1 - (θ * ν) • L).map Complex.ofReal) =
        F * Matrix.diagonal (fun ℓ ↦ 1 - (θ : ℂ) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))) * Fᴴ := by
    have hsub : (1 - (θ * ν) • L).map Complex.ofReal =
        (1 : Matrix (Fin m) (Fin m) ℂ) - ((θ * ν) • L).map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdiag_sub :
        Matrix.diagonal (fun _ : Fin m ↦ (1 : ℂ)) -
            Matrix.diagonal (fun ℓ ↦ ((θ * ν : ℝ) : ℂ) * rowCirculantEigenvalues c ℓ) =
          Matrix.diagonal (fun ℓ ↦ 1 - (θ : ℂ) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.ofReal_mul,
          heig i]; ring
      · simp [hij]
    rw [hsub, h1_eq, hsmul_map (θ * ν), ← Matrix.sub_mul, ← Matrix.mul_sub, hdiag_sub]
  have hB_map :
      ((1 + ((1 - θ) * ν) • L).map Complex.ofReal) =
        F * Matrix.diagonal
          (fun ℓ ↦ 1 + (1 - (θ : ℂ)) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))) * Fᴴ := by
    have hadd : (1 + ((1 - θ) * ν) • L).map Complex.ofReal =
        (1 : Matrix (Fin m) (Fin m) ℂ) + (((1 - θ) * ν) • L).map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdiag_add :
        Matrix.diagonal (fun _ : Fin m ↦ (1 : ℂ)) +
            Matrix.diagonal (fun ℓ ↦ (((1 - θ) * ν : ℝ) : ℂ) * rowCirculantEigenvalues c ℓ) =
          Matrix.diagonal
            (fun ℓ ↦ 1 + (1 - (θ : ℂ)) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_one, heig i]; ring
      · simp [hij]
    rw [hadd, h1_eq, hsmul_map ((1 - θ) * ν), ← Matrix.add_mul, ← Matrix.mul_add, hdiag_add]
  have hdenom_ne : ∀ ℓ : Fin m, 1 - (θ : ℂ) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ))) ≠ 0 := by
    intro ℓ h0
    have hre := congrArg Complex.re h0
    rw [show 1 - (θ : ℂ) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ))) =
        (1 : ℂ) + ((-(θ * ν * ψ ℓ) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hre
    simp at hre
  have hprod_cplx :
      (1 - (θ * ν) • L).map Complex.ofReal * (thetaStepMatrix L θ ν).map Complex.ofReal =
        (1 + ((1 - θ) * ν) • L).map Complex.ofReal := by
    ext i j
    simpa [Matrix.mul_apply] using
      congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ (M i j : ℂ))
        (one_sub_smul_mul_thetaStepMatrix hskew θ ν)
  rw [hA_map, hB_map] at hprod_cplx
  set dA : Fin m → ℂ := fun ℓ ↦ 1 - (θ : ℂ) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))
  set dB : Fin m → ℂ := fun ℓ ↦ 1 + (1 - (θ : ℂ)) * ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))
  set dR : Fin m → ℂ := fun ℓ ↦ thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ)))
  have hdA_inv : Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹) * Matrix.diagonal dA = 1 := by
    rw [Matrix.diagonal_mul_diagonal, show (fun ℓ ↦ (dA ℓ)⁻¹ * dA ℓ) = fun _ ↦ (1 : ℂ) from
      funext fun ℓ ↦ inv_mul_cancel₀ (hdenom_ne ℓ), Matrix.diagonal_one]
  have hdB_eq : Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹) * Matrix.diagonal dB = Matrix.diagonal dR := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext ℓ; simp only [dA, dB, dR, thetaStabilityFun_apply, div_eq_inv_mul]
  let Ainv : Matrix (Fin m) (Fin m) ℂ := F * Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹) * Fᴴ
  have hleft : Ainv * (F * Matrix.diagonal dA * Fᴴ) = 1 := by
    calc
      (F * Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹) * Fᴴ) * (F * Matrix.diagonal dA * Fᴴ)
        = (F * Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹)) * (Fᴴ * F) * Matrix.diagonal dA * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = F * (Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹) * Matrix.diagonal dA) * Fᴴ := by
          rw [hF_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdA_inv, Matrix.mul_one, hmul_F]
  have hright : Ainv * (F * Matrix.diagonal dB * Fᴴ) = F * Matrix.diagonal dR * Fᴴ := by
    calc
      (F * Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹) * Fᴴ) * (F * Matrix.diagonal dB * Fᴴ)
        = (F * Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹)) * (Fᴴ * F) * Matrix.diagonal dB * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = F * (Matrix.diagonal (fun ℓ ↦ (dA ℓ)⁻¹) * Matrix.diagonal dB) * Fᴴ := by
          rw [hF_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = F * Matrix.diagonal dR * Fᴴ := by rw [hdB_eq]
  simpa only [← Matrix.mul_assoc, hleft, Matrix.one_mul, hright] using
    congrArg (Ainv * ·) hprod_cplx

private lemma exp_sub_fin_fourierAngle {m : ℕ} [NeZero m] (i j ℓ : Fin m) :
    Complex.exp (Complex.I * ((i : ℂ) - (j : ℂ)) * fourierAngle m ℓ) =
      Complex.exp (-Complex.I * ((j - i : Fin m) : ℂ) * fourierAngle m ℓ) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hsub_val : ((j - i : Fin m) : ℕ) = (j : ℕ) - (i : ℕ) := by
      rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = ((j : ℕ) - (i : ℕ)) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    rw [hsub_val, Nat.cast_sub hij]; congr 1; ring
  · push Not at hij
    have hsub_val : ((j - i : Fin m) : ℕ) = m + (j : ℕ) - (i : ℕ) := by
      rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = m + (j : ℕ) - (i : ℕ) by omega,
        Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    rw [hsub_val, Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add]
    have hangle :
        -Complex.I * ((m : ℂ) + (j : ℂ) - (i : ℂ)) * fourierAngle m ℓ =
          Complex.I * ((i : ℂ) - (j : ℂ)) * fourierAngle m ℓ +
            ((-((ℓ : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [fourierAngle_apply]; push_cast; field_simp [hm_ne]; ring
    rw [hangle, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma dftUnitary_conj_diagonal_apply {m : ℕ} [NeZero m] (d : Fin m → ℂ) (i j : Fin m) :
    (dftUnitary m * Matrix.diagonal d * (dftUnitary m)ᴴ) i j =
      (1 / (m : ℂ)) *
        ∑ ℓ : Fin m, d ℓ * Complex.exp (-Complex.I * ((j - i : Fin m) : ℂ) * fourierAngle m ℓ) := by
  have hsqrt_sq : (Real.sqrt m : ℂ) * (Real.sqrt m : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  rw [Matrix.mul_apply]
  have hterm : ∀ ℓ : Fin m,
      (dftUnitary m * Matrix.diagonal d) i ℓ * (dftUnitary m)ᴴ ℓ j =
        (1 / (m : ℂ)) *
          (d ℓ * Complex.exp (-Complex.I * ((j - i : Fin m) : ℂ) * fourierAngle m ℓ)) := by
    intro ℓ
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, dftUnitary_apply, dftUnitary_apply,
      RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (Complex.I * (j : ℂ) * (fourierAngle m ℓ : ℂ)) =
          -(Complex.I * (j : ℂ) * (fourierAngle m ℓ : ℂ)) := by
      rw [show (j : ℂ) = (((j : ℕ) : ℝ) : ℂ) by simp]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    have hexp_mul :
        Complex.exp (Complex.I * (i : ℂ) * fourierAngle m ℓ) *
            Complex.exp (-(Complex.I * (j : ℂ) * fourierAngle m ℓ)) =
          Complex.exp (-Complex.I * ((j - i : Fin m) : ℂ) * fourierAngle m ℓ) := by
      rw [← Complex.exp_add, show Complex.I * (i : ℂ) * fourierAngle m ℓ +
        -(Complex.I * (j : ℂ) * fourierAngle m ℓ) =
        Complex.I * ((i : ℂ) - (j : ℂ)) * fourierAngle m ℓ by ring, exp_sub_fin_fourierAngle]
    rw [hconj]
    calc
      (Real.sqrt m : ℂ)⁻¹ * Complex.exp (Complex.I * (i : ℂ) * fourierAngle m ℓ) * d ℓ *
          ((Real.sqrt m : ℂ)⁻¹ * Complex.exp (-(Complex.I * (j : ℂ) * fourierAngle m ℓ)))
        = ((Real.sqrt m : ℂ)⁻¹ * (Real.sqrt m : ℂ)⁻¹) *
            (d ℓ * (Complex.exp (Complex.I * (i : ℂ) * fourierAngle m ℓ) *
              Complex.exp (-(Complex.I * (j : ℂ) * fourierAngle m ℓ)))) := by ring
      _ = (1 / (m : ℂ)) *
            (d ℓ * Complex.exp (-Complex.I * ((j - i : Fin m) : ℂ) * fourierAngle m ℓ)) := by
            rw [← mul_inv, hsqrt_sq, one_div, hexp_mul]
  simp_rw [hterm, ← Finset.mul_sum]

/-- **Row-circulant preservation of `thetaStepMatrix`**: when `L = rowCirculant c` is skew-symmetric
and has purely imaginary eigenvalues `i ψ_ℓ`, the full discretization matrix `thetaStepMatrix L θ ν`
is row-circulant, generated by its own first row `fun j ↦ thetaStepMatrix L θ ν 0 j`. -/
theorem thetaStepMatrix_eq_rowCirculant {m : ℕ} [NeZero m] {c : Fin m → ℝ}
    (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c) {ψ : Fin m → ℝ}
    (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ)) (θ ν : ℝ) :
    thetaStepMatrix (Matrix.rowCirculant c) θ ν =
      Matrix.rowCirculant (fun j ↦ thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j) := by
  ext i j
  rw [Matrix.rowCirculant_apply]
  apply Complex.ofReal_injective
  have hspec := thetaStepMatrix_map_ofReal_eq_dftUnitary_conj hskew heig θ ν
  have hij := congrFun (congrFun hspec i) j
  have h0 := congrFun (congrFun hspec 0) (j - i)
  simp only [Matrix.map_apply] at hij h0
  rw [dftUnitary_conj_diagonal_apply] at hij h0
  rw [sub_zero] at h0
  exact hij.trans h0.symm

/-- Existential row-circulant form of `thetaStepMatrix_eq_rowCirculant`. -/
theorem exists_rowCirculant_thetaStepMatrix {m : ℕ} [NeZero m] {c : Fin m → ℝ}
    (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c) {ψ : Fin m → ℝ}
    (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ)) (θ ν : ℝ) :
    ∃ r : Fin m → ℝ, thetaStepMatrix (Matrix.rowCirculant c) θ ν = Matrix.rowCirculant r :=
  ⟨fun j ↦ thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j,
    thetaStepMatrix_eq_rowCirculant hskew heig θ ν⟩

/-- **First-row characterization of entrywise non-negativity**: for skew-symmetric row-circulant `L`
with purely imaginary eigenvalues, `thetaStepMatrix L θ ν` is entrywise non-negative if and only if
every entry of its first row is non-negative. -/
theorem isEntrywiseNonneg_thetaStepMatrix_iff_firstRow {m : ℕ} [NeZero m] {c : Fin m → ℝ}
    (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c) {ψ : Fin m → ℝ}
    (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ)) (θ ν : ℝ) :
    (thetaStepMatrix (Matrix.rowCirculant c) θ ν).IsEntrywiseNonneg ↔
      ∀ j : Fin m, 0 ≤ thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j := by
  rw [Matrix.isEntrywiseNonneg_iff]
  refine ⟨fun h j ↦ h 0 j, fun h i j ↦ ?_⟩
  rw [thetaStepMatrix_eq_rowCirculant hskew heig θ ν, Matrix.rowCirculant_apply]
  exact h (j - i)

/-- **Complex Fourier formula for the first row of `thetaStepMatrix`**
(`M_{1, j} = (1 / m) ∑_ℓ R(ν λ_ℓ) exp(-i j ξ_ℓ)` in `0`-based indexing). -/
theorem thetaStepMatrix_firstRow_ofReal {m : ℕ} [NeZero m] {c : Fin m → ℝ}
    (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c) {ψ : Fin m → ℝ}
    (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (θ ν : ℝ) (j : Fin m) :
    ((thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j : ℝ) : ℂ) =
      (1 / (m : ℂ)) *
        ∑ ℓ : Fin m,
          thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ))) *
            Complex.exp (-Complex.I * (j : ℂ) * fourierAngle m ℓ) := by
  have hspec := congrFun (congrFun
    (thetaStepMatrix_map_ofReal_eq_dftUnitary_conj hskew heig θ ν) 0) j
  simp only [Matrix.map_apply] at hspec
  rw [hspec, dftUnitary_conj_diagonal_apply, sub_zero]

private lemma re_thetaStabilityFun_mul_exp_neg (θ ν p α : ℝ) :
    (thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (p : ℂ))) *
        Complex.exp (-Complex.I * (α : ℂ))).re =
      ((1 - θ * (1 - θ) * ν ^ 2 * p ^ 2) * Real.cos α + ν * p * Real.sin α) /
        (1 + θ ^ 2 * ν ^ 2 * p ^ 2) := by
  set d : ℝ := 1 + θ ^ 2 * ν ^ 2 * p ^ 2
  have hd_pos : 0 < d := by positivity
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hdenom_ne : 1 - (θ : ℂ) * ((ν : ℂ) * (Complex.I * (p : ℂ))) ≠ 0 := fun h0 ↦ hd_ne <| by
    calc
      (d : ℂ) = (1 - (θ : ℂ) * ((ν : ℂ) * (Complex.I * (p : ℂ)))) *
          (1 + (θ : ℂ) * ((ν : ℂ) * (Complex.I * (p : ℂ)))) := by
        simp only [d]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      _ = 0 := by rw [h0, zero_mul]
  have hstab :
      thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (p : ℂ))) =
        (((1 - θ * (1 - θ) * ν ^ 2 * p ^ 2 : ℝ) : ℂ) +
          ((ν * p : ℝ) : ℂ) * Complex.I) / (d : ℂ) := by
    rw [thetaStabilityFun_apply, div_eq_div_iff hdenom_ne hd_ne]
    simp only [d]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hexp :
      Complex.exp (-Complex.I * (α : ℂ)) =
        (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  set rPart : ℝ := ((1 - θ * (1 - θ) * ν ^ 2 * p ^ 2) * Real.cos α + ν * p * Real.sin α) / d
  set iPart : ℝ := (ν * p * Real.cos α - (1 - θ * (1 - θ) * ν ^ 2 * p ^ 2) * Real.sin α) / d
  have hprod :
      ((((1 - θ * (1 - θ) * ν ^ 2 * p ^ 2 : ℝ) : ℂ) + ((ν * p : ℝ) : ℂ) * Complex.I) / (d : ℂ)) *
          ((Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I) =
        (rPart : ℂ) + (iPart : ℂ) * Complex.I := by
    simp only [rPart, iPart]; push_cast; field_simp [hd_ne]; ring_nf; rw [Complex.I_sq]; ring
  rw [hstab, hexp, hprod]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, rPart]

/-- **Real trigonometric formula for the first row of `thetaStepMatrix`**: unifies the trigonometric
entry representations across centered finite-difference and spectral spatial discretizations. -/
theorem thetaStepMatrix_firstRow_eq_sum_trig {m : ℕ} [NeZero m] {c : Fin m → ℝ}
    (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c) {ψ : Fin m → ℝ}
    (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (θ ν : ℝ) (j : Fin m) :
    thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j =
      (1 / (m : ℝ)) *
        ∑ ℓ : Fin m,
          (((1 - θ * (1 - θ) * ν ^ 2 * (ψ ℓ) ^ 2) * Real.cos ((j : ℝ) * fourierAngle m ℓ) +
              ν * ψ ℓ * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
            (1 + θ ^ 2 * ν ^ 2 * (ψ ℓ) ^ 2)) := by
  have hcplx := congrArg Complex.re (thetaStepMatrix_firstRow_ofReal hskew heig θ ν j)
  rw [Complex.ofReal_re] at hcplx
  have hre_div :
      ((1 / (m : ℂ)) *
          ∑ ℓ : Fin m,
            thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ))) *
              Complex.exp (-Complex.I * (j : ℂ) * fourierAngle m ℓ)).re =
        (1 / (m : ℝ)) *
          ∑ ℓ : Fin m,
            (thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (ψ ℓ : ℂ))) *
              Complex.exp (-Complex.I * ((((j : ℝ) * fourierAngle m ℓ) : ℝ) : ℂ))).re := by
    rw [show (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
      Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show (j : ℂ) = (((j : ℕ) : ℝ) : ℂ) by simp, Complex.ofReal_mul]
    congr 3; ring
  rw [hcplx, hre_div]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact re_thetaStabilityFun_mul_exp_neg θ ν (ψ ℓ) ((j : ℝ) * fourierAngle m ℓ)

/-- **Eigenvalues of the second-order centered difference matrix** (`λ_ℓ = i sin(ξ_ℓ)` for
`m ≥ 3`). -/
theorem rowCirculantEigenvalues_centeredDiff2FirstRow {m : ℕ} (hm : 3 ≤ m) (ℓ : Fin m) :
    rowCirculantEigenvalues (centeredDiff2FirstRow m) ℓ =
      Complex.I * (Real.sin (fourierAngle m ℓ) : ℂ) := by
  have : NeZero m := ⟨by omega⟩
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [rowCirculantEigenvalues_apply]
  set i1 : Fin m := ⟨1, by omega⟩
  set im1 : Fin m := ⟨m - 1, by omega⟩
  have hi1_ne_im1 : i1 ≠ im1 := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [i1, im1] at hv; omega
  set term : Fin m → ℂ := fun r ↦
    (centeredDiff2FirstRow m r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)
  have hsum : (∑ r : Fin m, term r) = term i1 + term im1 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i1, im1} : Finset (Fin m)))]
    · exact Finset.sum_pair hi1_ne_im1
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hr1 : (r : ℕ) ≠ 1 := fun h ↦ hr.1 (Fin.ext h)
      have hrm1 : (r : ℕ) + 1 ≠ m := fun h ↦ hr.2 (Fin.ext (by dsimp [im1]; omega))
      dsimp only [term]
      rw [centeredDiff2FirstRow_eq_of_three_le hm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrm1, Complex.ofReal_zero, zero_mul]
  change ∑ r : Fin m, term r = _
  rw [hsum]; dsimp only [term]
  have hc_i1 : centeredDiff2FirstRow m i1 = 1 / 2 := by
    rw [centeredDiff2FirstRow_eq_of_three_le hm]; simp [i1]
  have hc_im1 : centeredDiff2FirstRow m im1 = -1 / 2 := by
    rw [centeredDiff2FirstRow_eq_of_three_le hm]
    simp [show (im1 : ℕ) ≠ 1 by dsimp [im1]; omega, show (im1 : ℕ) + 1 = m by dsimp [im1]; omega]
  have hexp_i1 :
      Complex.exp (Complex.I * (i1 : ℂ) * fourierAngle m ℓ) =
        Complex.exp ((fourierAngle m ℓ : ℂ) * Complex.I) := by
    congr 1; simp [i1, mul_comm]
  have hexp_im1 :
      Complex.exp (Complex.I * (im1 : ℂ) * fourierAngle m ℓ) =
        Complex.exp ((-fourierAngle m ℓ : ℂ) * Complex.I) := by
    have harg :
        Complex.I * (im1 : ℂ) * fourierAngle m ℓ =
          ((-fourierAngle m ℓ : ℂ) * Complex.I) +
            ((ℓ : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show (im1 : ℂ) = (m : ℂ) - 1 by dsimp [im1]; rw [Nat.cast_sub (by omega), Nat.cast_one],
        fourierAngle_apply]
      push_cast; field_simp [hm_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hc_i1, hc_im1, hexp_i1, hexp_im1,
    show (-fourierAngle m ℓ : ℂ) = ((-fourierAngle m ℓ : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- **Spectral representation of `centeredThetaMatrix`** (`m ≥ 3`). -/
theorem centeredThetaMatrix_map_ofReal_eq_dftUnitary_conj {m : ℕ} (hm : 3 ≤ m) (θ ν : ℝ) :
    (centeredThetaMatrix m θ ν).map Complex.ofReal =
      dftUnitary m *
        Matrix.diagonal (fun ℓ ↦
          thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (Real.sin (fourierAngle m ℓ) : ℂ)))) *
        (dftUnitary m)ᴴ := by
  have : NeZero m := ⟨by omega⟩
  rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact thetaStepMatrix_map_ofReal_eq_dftUnitary_conj
    (by simpa [centeredDiff2Matrix_def] using transpose_centeredDiff2Matrix m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm) θ ν

/-- **Row-circulant preservation of `centeredThetaMatrix`** for `m ≥ 3`. -/
theorem centeredThetaMatrix_eq_rowCirculant {m : ℕ} [NeZero m] (hm : 3 ≤ m) (θ ν : ℝ) :
    centeredThetaMatrix m θ ν =
      Matrix.rowCirculant (fun j ↦ centeredThetaMatrix m θ ν 0 j) := by
  rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact thetaStepMatrix_eq_rowCirculant
    (by simpa [centeredDiff2Matrix_def] using transpose_centeredDiff2Matrix m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm) θ ν

/-- **First-row characterization of entrywise non-negativity for `centeredThetaMatrix`**
(`m ≥ 3`). -/
theorem isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (θ ν : ℝ) :
    (centeredThetaMatrix m θ ν).IsEntrywiseNonneg ↔
      ∀ j : Fin m, 0 ≤ centeredThetaMatrix m θ ν 0 j := by
  rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact isEntrywiseNonneg_thetaStepMatrix_iff_firstRow
    (by simpa [centeredDiff2Matrix_def] using transpose_centeredDiff2Matrix m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm) θ ν

/-- **Complex Fourier formula for the first row of `centeredThetaMatrix`** (`m ≥ 3`). -/
theorem centeredThetaMatrix_firstRow_ofReal {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (θ ν : ℝ) (j : Fin m) :
    ((centeredThetaMatrix m θ ν 0 j : ℝ) : ℂ) =
      (1 / (m : ℂ)) *
        ∑ ℓ : Fin m,
          thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (Real.sin (fourierAngle m ℓ) : ℂ))) *
            Complex.exp (-Complex.I * (j : ℂ) * fourierAngle m ℓ) := by
  rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact thetaStepMatrix_firstRow_ofReal
    (by simpa [centeredDiff2Matrix_def] using transpose_centeredDiff2Matrix m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm) θ ν j

/-- **Real trigonometric formula for the first row of `centeredThetaMatrix`** (`m ≥ 3`), expressing
each first-row entry in terms of `cos (j ξ_ℓ)` and `sin (j ξ_ℓ)`. -/
theorem centeredThetaMatrix_firstRow_eq_sum_trig {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (θ ν : ℝ) (j : Fin m) :
    centeredThetaMatrix m θ ν 0 j =
      (1 / (m : ℝ)) *
        ∑ ℓ : Fin m,
          (((1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) *
              Real.cos ((j : ℝ) * fourierAngle m ℓ) +
              ν * Real.sin (fourierAngle m ℓ) * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
            (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)) := by
  rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact thetaStepMatrix_firstRow_eq_sum_trig
    (by simpa [centeredDiff2Matrix_def] using transpose_centeredDiff2Matrix m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm) θ ν j

end Papers.arxiv_2105_07403
