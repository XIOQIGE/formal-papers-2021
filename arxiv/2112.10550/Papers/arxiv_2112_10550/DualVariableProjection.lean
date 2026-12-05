module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabrio Rizzuti, Tristan van Leeuwen,
   "WaRIance: wavefield reconstruction inversion with stochastic variable projection",
   arXiv:2112.10550, https://arxiv.org/abs/2112.10550. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2112_10550.Basic

/-!
# Fenchel–Legendre Dualization and Variable-Projection Gradient for WaRIance

Formalizes the Fenchel–Legendre dual saddle-point formulation and the variable-projection
gradient of the augmented WRI Lagrangian from Section 4 of Rizzuti and van Leeuwen (2021),
*WaRIance: wavefield reconstruction inversion with stochastic variable projection*
(`arXiv:2112.10550`).

## Main declarations

* **Fenchel–Legendre dual objective and WRI saddle-point Lagrangian**: `dualObjective`,
  `dualObjective_def`, `dualObjective_eq_of_isUnit`, `wriLagrangian`, `wriLagrangian_def`,
  multi-source matrix extensions `matDualObjective`, `matDualObjective_def`,
  `matDualObjective_eq_sum`, `matWriLagrangian`, `matWriLagrangian_def`,
  `matWriLagrangian_eq_sum`, and optimal dual multipliers `optimalMultiplier`,
  `optimalMultiplier_def`, `wriOptimalMultiplier`, `wriOptimalMultiplier_def`.
* **Quadratic completion of squares and saddle-point optimality**: `dualObjective_eq_sub`,
  `dualObjective_le`, `dualObjective_eq_iff`, `dualObjective_optimalMultiplier`,
  `iSup_dualObjective`, `wriLagrangian_le`, `wriLagrangian_eq_iff`,
  `wriLagrangian_optimalMultiplier`, and `iSup_wriLagrangian`.
* **Variable-projection Fréchet derivatives and Lagrangian gradient**: `forwardActionDeriv`,
  `forwardActionDeriv_def`, `forwardOpFDeriv`, `forwardOpFDeriv_apply`, `hasFDerivAt_forwardOp`,
  `forwardActionFDeriv`, `forwardActionFDeriv_apply`, `hasFDerivAt_forwardAction`,
  `augmentedSource`, `augmentedSource_def`, `augmentedSource_factor`, `wriLagrangianFDeriv`,
  `wriLagrangianFDeriv_apply`, `hasFDerivAt_wriLagrangian`, `hasGradientAt_wriLagrangian`,
  and `hasGradientAt_wriLagrangian_real`.

## Source correspondence

Corresponds to `rizzuti_WaRIance.tex`, Section 4:
* Fenchel–Legendre dualization `(1/2) ‖r‖_Σ^2 = sup_y ⟨y, r⟩ - (1/2) ‖y‖_{Σ⁻¹}^2`:
  `dualObjective`, `dualObjective_eq_sub`, `dualObjective_le`, `dualObjective_eq_iff`,
  `dualObjective_optimalMultiplier`, `iSup_dualObjective`.
* `\label{eq:WRIlagr}`: `wriLagrangian`, `matWriLagrangian`, `wriOptimalMultiplier`,
  `wriLagrangian_le`, `wriLagrangian_optimalMultiplier`, `iSup_wriLagrangian`.
* Optimal multiplier `Σ̃_d(m) y = r(m)`, Jacobian `J(m, q̃)[δm] = -R A(m)⁻¹ (DA(m)[δm]) A(m)⁻¹ q̃`,
  and gradient `∇_m L(m, y) = -J(m, q + Σ_q F(m)* y)* y`: `toEuclideanLin_optimalMultiplier`,
  `perturbedCov_toEuclideanLin_wriOptimalMultiplier`, `forwardActionDeriv`,
  `hasFDerivAt_forwardOp`, `hasFDerivAt_forwardAction`, `augmentedSource`,
  `hasFDerivAt_wriLagrangian`, `hasGradientAt_wriLagrangian`, `hasGradientAt_wriLagrangian_real`.
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2112_10550

/-! ### 1. Fenchel–Legendre dual objective and WRI saddle-point Lagrangian -/

section Dualization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Fenchel–Legendre dual objective `y ↦ Re ⟪y, r⟫ - (1 / 2) ‖y‖_{S⁻¹}^2` of the weighted
quadratic misfit `(1 / 2) ‖r‖_S^2`. -/
noncomputable def dualObjective {nd : Type*} [Fintype nd] [DecidableEq nd]
    (S : Matrix nd nd 𝕜) (r y : EuclideanSpace 𝕜 nd) : ℝ :=
  RCLike.re ⟪y, r⟫_𝕜 - (1 / 2 : ℝ) * weightedNormSq S⁻¹ y

/-- Definitional unfolding of `dualObjective`. -/
theorem dualObjective_def {nd : Type*} [Fintype nd] [DecidableEq nd]
    (S : Matrix nd nd 𝕜) (r y : EuclideanSpace 𝕜 nd) :
    dualObjective S r y = RCLike.re ⟪y, r⟫_𝕜 - (1 / 2 : ℝ) * weightedNormSq S⁻¹ y := by
  rw [dualObjective]

/-- Evaluation of `dualObjective` as `Re ⟪y, r⟫ - (1 / 2) Re ⟪y, S y⟫` when `S` is invertible. -/
theorem dualObjective_eq_of_isUnit {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : IsUnit S) (r y : EuclideanSpace 𝕜 nd) :
    dualObjective S r y =
      RCLike.re ⟪y, r⟫_𝕜 - (1 / 2 : ℝ) * RCLike.re ⟪y, S.toEuclideanLin y⟫_𝕜 := by
  rw [dualObjective_def, weightedNormSq_inv_eq hS]

/-- Single-source WRI saddle-point Lagrangian `L(m, y) = ⟨y, r(m)⟩ - (1 / 2) ‖y‖_{Σ̃_d(m)⁻¹}^2`. -/
noncomputable def wriLagrangian {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) : ℝ :=
  dualObjective (perturbedCov Sd R A Sq) (dataResidual d R A q) y

/-- Definitional unfolding of `wriLagrangian`. -/
theorem wriLagrangian_def {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) :
    wriLagrangian Sd R A Sq d q y =
      dualObjective (perturbedCov Sd R A Sq) (dataResidual d R A q) y := by
  rw [wriLagrangian]

/-- Multi-source matrix Fenchel–Legendre dual objective
`Y ↦ Re tr(Yᴴ R) - (1 / 2) ‖Y‖_{S⁻¹, F}^2` across `ns` sources. -/
noncomputable def matDualObjective {nd ns : Type*} [Fintype nd] [DecidableEq nd] [Fintype ns]
    (S : Matrix nd nd 𝕜) (r y : Matrix nd ns 𝕜) : ℝ :=
  RCLike.re (yᴴ * r).trace - (1 / 2 : ℝ) * matWeightedNormSq S⁻¹ y

/-- Definitional unfolding of `matDualObjective`. -/
theorem matDualObjective_def {nd ns : Type*} [Fintype nd] [DecidableEq nd] [Fintype ns]
    (S : Matrix nd nd 𝕜) (r y : Matrix nd ns 𝕜) :
    matDualObjective S r y = RCLike.re (yᴴ * r).trace - (1 / 2 : ℝ) * matWeightedNormSq S⁻¹ y := by
  rw [matDualObjective]

/-- Multi-source `matDualObjective` decomposes as the sum of single-source `dualObjective`
values over source columns. -/
theorem matDualObjective_eq_sum {nd ns : Type*} [Fintype nd] [DecidableEq nd] [Fintype ns]
    (S : Matrix nd nd 𝕜) (r y : Matrix nd ns 𝕜) :
    matDualObjective S r y =
      ∑ s : ns, dualObjective S
        (WithLp.toLp 2 (fun i ↦ r i s)) (WithLp.toLp 2 (fun i ↦ y i s)) := by
  rw [matDualObjective_def, matWeightedNormSq_def, Matrix.trace, map_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [dualObjective_def, EuclideanSpace.inner_toLp_toLp]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Pi.star_apply, sub_left_inj]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Multi-source matrix WRI saddle-point Lagrangian across `ns` sources. -/
noncomputable def matWriLagrangian {nd nu ns : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu] [Fintype ns]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : Matrix nd ns 𝕜) (q : Matrix nu ns 𝕜)
    (y : Matrix nd ns 𝕜) : ℝ :=
  matDualObjective (perturbedCov Sd R A Sq) (matDataResidual d R A q) y

/-- Definitional unfolding of `matWriLagrangian`. -/
theorem matWriLagrangian_def {nd nu ns : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu] [Fintype ns]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : Matrix nd ns 𝕜) (q : Matrix nu ns 𝕜)
    (y : Matrix nd ns 𝕜) :
    matWriLagrangian Sd R A Sq d q y =
      matDualObjective (perturbedCov Sd R A Sq) (matDataResidual d R A q) y := by
  rw [matWriLagrangian]

/-- Multi-source `matWriLagrangian` decomposes as the sum of single-source `wriLagrangian`
values over source columns. -/
theorem matWriLagrangian_eq_sum {nd nu ns : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu] [Fintype ns]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : Matrix nd ns 𝕜) (q : Matrix nu ns 𝕜)
    (y : Matrix nd ns 𝕜) :
    matWriLagrangian Sd R A Sq d q y =
      ∑ s : ns, wriLagrangian Sd R A Sq
        (WithLp.toLp 2 (fun i ↦ d i s))
        (WithLp.toLp 2 (fun j ↦ q j s))
        (WithLp.toLp 2 (fun i ↦ y i s)) := by
  rw [matWriLagrangian_def, matDualObjective_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [wriLagrangian_def, matDataResidual_col]

/-- Optimal dual slack variable `y*(S, r) = S⁻¹ r` maximizing `dualObjective S r y`. -/
noncomputable def optimalMultiplier {nd : Type*} [Fintype nd] [DecidableEq nd]
    (S : Matrix nd nd 𝕜) (r : EuclideanSpace 𝕜 nd) : EuclideanSpace 𝕜 nd :=
  S⁻¹.toEuclideanLin r

/-- Definitional unfolding of `optimalMultiplier`. -/
theorem optimalMultiplier_def {nd : Type*} [Fintype nd] [DecidableEq nd]
    (S : Matrix nd nd 𝕜) (r : EuclideanSpace 𝕜 nd) :
    optimalMultiplier S r = S⁻¹.toEuclideanLin r := by
  rw [optimalMultiplier]

/-- Applying `S` to `optimalMultiplier S r` recovers `r` when `IsUnit S`. -/
theorem toEuclideanLin_optimalMultiplier {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : IsUnit S) (r : EuclideanSpace 𝕜 nd) :
    S.toEuclideanLin (optimalMultiplier S r) = r := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [optimalMultiplier_def, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv S hdet, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Applying `optimalMultiplier S` to `S y` recovers `y` when `IsUnit S`. -/
theorem optimalMultiplier_toEuclideanLin {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : IsUnit S) (y : EuclideanSpace 𝕜 nd) :
    optimalMultiplier S (S.toEuclideanLin y) = y := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [optimalMultiplier_def, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul S hdet, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Optimal WRI slack multiplier `y*(m) = Σ̃_d(m)⁻¹ r(m)` solving `Σ̃_d(m) y = r(m)`. -/
noncomputable def wriOptimalMultiplier {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) :
    EuclideanSpace 𝕜 nd :=
  optimalMultiplier (perturbedCov Sd R A Sq) (dataResidual d R A q)

/-- Definitional unfolding of `wriOptimalMultiplier`. -/
theorem wriOptimalMultiplier_def {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) :
    wriOptimalMultiplier Sd R A Sq d q =
      optimalMultiplier (perturbedCov Sd R A Sq) (dataResidual d R A q) := by
  rw [wriOptimalMultiplier]

/-- The optimal WRI multiplier satisfies the linear system `Σ̃_d(m) y*(m) = r(m)`. -/
theorem perturbedCov_toEuclideanLin_wriOptimalMultiplier {nd nu : Type*} [Fintype nd]
    [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    (perturbedCov Sd R A Sq).toEuclideanLin (wriOptimalMultiplier Sd R A Sq d q) =
      dataResidual d R A q :=
  toEuclideanLin_optimalMultiplier (perturbedCov_isUnit Sd R A Sq hSd hSq) _

/-- **Exact quadratic completion of squares** for `dualObjective`: for Hermitian invertible `S`,
`Re ⟪y, r⟫ - (1 / 2) ‖y‖_{S⁻¹}^2 = (1 / 2) ‖r‖_S^2 - (1 / 2) ‖r - S y‖_S^2`. -/
theorem dualObjective_eq_sub {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : S.IsHermitian) (hSu : IsUnit S)
    (r y : EuclideanSpace 𝕜 nd) :
    dualObjective S r y =
      (1 / 2 : ℝ) * weightedNormSq S r -
        (1 / 2 : ℝ) * weightedNormSq S (r - S.toEuclideanLin y) := by
  have hcross : weightedInner S r (S.toEuclideanLin y) = RCLike.re ⟪y, r⟫_𝕜 := by
    rw [weightedInner_inv_cancel_right hSu r y, ← inner_conj_symm, RCLike.conj_re]
  have hquad : weightedNormSq S (S.toEuclideanLin y) = weightedNormSq S⁻¹ y := by
    rw [weightedNormSq_eq_weightedInner, weightedInner_inv_cancel_right hSu,
      ← inner_conj_symm, RCLike.conj_re, ← weightedNormSq_inv_eq hSu]
  rw [dualObjective_def, weightedNormSq_sub_eq hS r (S.toEuclideanLin y), hcross, hquad]
  ring

/-- Upper bound `dualObjective S r y ≤ (1 / 2) ‖r‖_S^2` for positive definite `S`. -/
theorem dualObjective_le {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : S.PosDef) (r y : EuclideanSpace 𝕜 nd) :
    dualObjective S r y ≤ (1 / 2 : ℝ) * weightedNormSq S r := by
  rw [dualObjective_eq_sub hS.isHermitian hS.isUnit r y]
  have hnonneg : 0 ≤ weightedNormSq S (r - S.toEuclideanLin y) :=
    weightedNormSq_nonneg hS.posSemidef _
  linarith

/-- Equality characterization for `dualObjective`: for positive definite `S`,
`dualObjective S r y = (1 / 2) ‖r‖_S^2` if and only if `S y = r`. -/
theorem dualObjective_eq_iff {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : S.PosDef) (r y : EuclideanSpace 𝕜 nd) :
    dualObjective S r y = (1 / 2 : ℝ) * weightedNormSq S r ↔ S.toEuclideanLin y = r := by
  rw [dualObjective_eq_sub hS.isHermitian hS.isUnit r y]
  constructor
  · intro heq
    have hzero : weightedNormSq S (r - S.toEuclideanLin y) = 0 := by linarith
    have hsub : r - S.toEuclideanLin y = 0 := (weightedNormSq_eq_zero_iff hS).mp hzero
    exact (sub_eq_zero.mp hsub).symm
  · intro hy
    rw [hy, sub_self, weightedNormSq_zero]
    ring

/-- The optimal multiplier `S⁻¹ r` attains `(1 / 2) ‖r‖_S^2` in `dualObjective`. -/
theorem dualObjective_optimalMultiplier {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : S.IsHermitian) (hSu : IsUnit S)
    (r : EuclideanSpace 𝕜 nd) :
    dualObjective S r (optimalMultiplier S r) = (1 / 2 : ℝ) * weightedNormSq S r := by
  rw [dualObjective_eq_sub hS hSu r (optimalMultiplier S r),
    toEuclideanLin_optimalMultiplier hSu r, sub_self, weightedNormSq_zero]
  ring

/-- **Fenchel–Legendre duality identity**: for positive definite `S`,
`⨆ y, (Re ⟪y, r⟫ - (1 / 2) ‖y‖_{S⁻¹}^2) = (1 / 2) ‖r‖_S^2`. -/
theorem iSup_dualObjective {nd : Type*} [Fintype nd] [DecidableEq nd]
    {S : Matrix nd nd 𝕜} (hS : S.PosDef) (r : EuclideanSpace 𝕜 nd) :
    ⨆ y, dualObjective S r y = (1 / 2 : ℝ) * weightedNormSq S r := by
  refine le_antisymm (ciSup_le fun y ↦ dualObjective_le hS r y) ?_
  have hbda : BddAbove (Set.range fun y ↦ dualObjective S r y) :=
    ⟨(1 / 2 : ℝ) * weightedNormSq S r, Set.forall_mem_range.mpr fun y ↦ dualObjective_le hS r y⟩
  exact le_ciSup_of_le hbda (optimalMultiplier S r)
    (dualObjective_optimalMultiplier hS.isHermitian hS.isUnit r).ge

/-- Saddle-point upper bound `wriLagrangian Sd R A Sq d q y ≤ (1 / 2) ‖r(m)‖_{Σ̃_d(m)}^2`. -/
theorem wriLagrangian_le {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    wriLagrangian Sd R A Sq d q y ≤
      (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq) (dataResidual d R A q) :=
  dualObjective_le (perturbedCov_posDef Sd R A Sq hSd hSq) (dataResidual d R A q) y

/-- Optimality condition for the WRI Lagrangian: `wriLagrangian Sd R A Sq d q y` attains its
maximum `(1 / 2) ‖r(m)‖_{Σ̃_d(m)}^2` if and only if `Σ̃_d(m) y = r(m)`. -/
theorem wriLagrangian_eq_iff {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    wriLagrangian Sd R A Sq d q y =
      (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq) (dataResidual d R A q) ↔
      (perturbedCov Sd R A Sq).toEuclideanLin y = dataResidual d R A q :=
  dualObjective_eq_iff (perturbedCov_posDef Sd R A Sq hSd hSq) (dataResidual d R A q) y

/-- Attainment of the WRI objective `(1 / 2) ‖r(m)‖_{Σ̃_d(m)}^2` by `wriOptimalMultiplier`. -/
theorem wriLagrangian_optimalMultiplier {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    wriLagrangian Sd R A Sq d q (wriOptimalMultiplier Sd R A Sq d q) =
      (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq) (dataResidual d R A q) :=
  let hS := perturbedCov_posDef Sd R A Sq hSd hSq
  dualObjective_optimalMultiplier hS.isHermitian hS.isUnit (dataResidual d R A q)

/-- **Saddle-point dual supremum identity**:
`⨆ y, L(m, y) = (1 / 2) ‖r(m)‖_{Σ̃_d(m)}^2`. -/
theorem iSup_wriLagrangian {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    ⨆ y, wriLagrangian Sd R A Sq d q y =
      (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq) (dataResidual d R A q) :=
  iSup_dualObjective (perturbedCov_posDef Sd R A Sq hSd hSq) (dataResidual d R A q)

end Dualization

/-! ### 2. Variable-projection Fréchet derivative and Lagrangian gradient -/

section VariableProjection

open scoped Matrix.Norms.Operator

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma continuous_matrix_entry {m n : Type*} [Finite m] [Finite n] (i : m) (j : n) :
    Continuous (fun M : Matrix m n 𝕜 ↦ M i j) := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  refine Metric.continuous_iff.mpr fun M ε hε ↦ ⟨ε, hε, fun N hN ↦ ?_⟩
  rw [dist_eq_norm] at hN ⊢
  exact lt_of_le_of_lt (Matrix.norm_apply_le_linfty_opNorm (N - M) i j) hN

private noncomputable def leftMulCLM {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (R : Matrix l m 𝕜) : Matrix m n 𝕜 →L[ℝ] Matrix l n 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ R * B
      map_add' := fun B₁ B₂ ↦ Matrix.mul_add R B₁ B₂
      map_smul' := fun c B ↦ Matrix.mul_smul R c B }
    ‖R‖
    (fun B ↦ Matrix.linfty_opNorm_mul R B)

private noncomputable def rightMulCLM {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (C : Matrix m n 𝕜) : Matrix l m 𝕜 →L[ℝ] Matrix l n 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B * C
      map_add' := fun B₁ B₂ ↦ Matrix.add_mul B₁ B₂ C
      map_smul' := fun c B ↦ Matrix.smul_mul c B C }
    ‖C‖
    (fun B ↦ by simpa [mul_comm] using Matrix.linfty_opNorm_mul B C)

private lemma continuous_toEuclideanLin_apply {nd nu : Type*}
    [Finite nd] [Fintype nu] [DecidableEq nu]
    (qtilde : EuclideanSpace 𝕜 nu) :
    Continuous (fun M : Matrix nd nu 𝕜 ↦ M.toEuclideanLin qtilde) := by
  cases nonempty_fintype nd
  have hcoord (i : nd) :
      Continuous (fun M : Matrix nd nu 𝕜 ↦ ∑ j : nu, M i j * qtilde.ofLp j) := by
    refine Finset.induction_on Finset.univ continuous_const fun j s hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    exact ((continuous_matrix_entry i j).mul continuous_const).add ih
  have hfun : (fun M : Matrix nd nu 𝕜 ↦ M.toEuclideanLin qtilde) =
      fun M ↦ WithLp.toLp 2 (fun i ↦ ∑ j : nu, M i j * qtilde.ofLp j) := by
    ext M i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : nd ↦ 𝕜)).comp (continuous_pi hcoord)

private noncomputable def evalToEuclideanLin {nd nu : Type*}
    [Fintype nd] [Fintype nu] [DecidableEq nu]
    (qtilde : EuclideanSpace 𝕜 nu) :
    Matrix nd nu 𝕜 →L[ℝ] EuclideanSpace 𝕜 nd where
  toFun M := M.toEuclideanLin qtilde
  map_add' M₁ M₂ := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  map_smul' c M := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
      RCLike.real_smul_eq_coe_mul]
  cont := continuous_toEuclideanLin_apply qtilde

private lemma continuous_conjTranspose_matrix {nd nu : Type*} [Finite nd] [Finite nu] :
    Continuous (Matrix.conjTranspose : Matrix nd nu 𝕜 → Matrix nu nd 𝕜) := by
  cases nonempty_fintype nd
  cases nonempty_fintype nu
  change @Continuous (Matrix nd nu 𝕜) (Matrix nu nd 𝕜)
    (Matrix.linftyOpTopologicalSpace nd nu 𝕜) (Matrix.linftyOpTopologicalSpace nu nd 𝕜)
    Matrix.conjTranspose
  rw [Matrix.linftyOpTopologicalSpace_eq, Matrix.linftyOpTopologicalSpace_eq]
  exact continuous_pi fun j ↦ continuous_pi fun i ↦
    continuous_star.comp (continuous_matrix_entry i j)

private noncomputable def evalConjTransposeToEuclideanLin {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu]
    (y : EuclideanSpace 𝕜 nd) :
    Matrix nd nu 𝕜 →L[ℝ] EuclideanSpace 𝕜 nu where
  toFun M := Mᴴ.toEuclideanLin y
  map_add' M₁ M₂ := by
    ext j
    simp [Matrix.conjTranspose_add, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  map_smul' c M := by
    have hsmul : (c • M)ᴴ = c • Mᴴ := by
      ext j i
      simp [RCLike.real_smul_eq_coe_mul]
    ext j
    simp [hsmul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
      RCLike.real_smul_eq_coe_mul]
  cont := (continuous_toEuclideanLin_apply y).comp continuous_conjTranspose_matrix

/-- Directional Jacobian action `J(m, q̃)[δm] = -R A(m)⁻¹ (DA(m)[δm]) A(m)⁻¹ q̃` of the
forward operator `m ↦ F(m) q̃`. -/
noncomputable def forwardActionDeriv {nd nu : Type*}
    [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (dA : Matrix nu nu 𝕜)
    (qtilde : EuclideanSpace 𝕜 nu) : EuclideanSpace 𝕜 nd :=
  -((forwardOp R A * dA * A⁻¹).toEuclideanLin qtilde)

/-- Definitional unfolding of `forwardActionDeriv`. -/
theorem forwardActionDeriv_def {nd nu : Type*}
    [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (dA : Matrix nu nu 𝕜)
    (qtilde : EuclideanSpace 𝕜 nu) :
    forwardActionDeriv R A dA qtilde = -((forwardOp R A * dA * A⁻¹).toEuclideanLin qtilde) := by
  rw [forwardActionDeriv]

/-- Additivity of `forwardActionDeriv` in the source argument `q̃`. -/
theorem forwardActionDeriv_add_right {nd nu : Type*}
    [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (dA : Matrix nu nu 𝕜)
    (q₁ q₂ : EuclideanSpace 𝕜 nu) :
    forwardActionDeriv R A dA (q₁ + q₂) =
      forwardActionDeriv R A dA q₁ + forwardActionDeriv R A dA q₂ := by
  simp only [forwardActionDeriv_def, map_add, neg_add]

/-- Continuous `ℝ`-linear Fréchet derivative `dm ↦ -(F(m₀) * dA dm * A(m₀)⁻¹)` of `m ↦ F(m)`. -/
noncomputable def forwardOpFDeriv {nd nu : Type*} [Fintype nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) (A₀ : Matrix nu nu 𝕜) (dA : E →L[ℝ] Matrix nu nu 𝕜) :
    E →L[ℝ] Matrix nd nu 𝕜 :=
  -((rightMulCLM A₀⁻¹).comp ((leftMulCLM (forwardOp R A₀)).comp dA))

/-- Evaluation of `forwardOpFDeriv` at a direction `dm`. -/
@[simp]
theorem forwardOpFDeriv_apply {nd nu : Type*} [Fintype nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) (A₀ : Matrix nu nu 𝕜) (dA : E →L[ℝ] Matrix nu nu 𝕜) (dm : E) :
    forwardOpFDeriv R A₀ dA dm = -(forwardOp R A₀ * dA dm * A₀⁻¹) := by
  simp only [forwardOpFDeriv, neg_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- **Fréchet derivative of the forward modeling operator** `m ↦ F(m) = R A(m)⁻¹`: at any `m₀`
where `IsUnit (A m₀)`, `DF(m₀)[δm] = -F(m₀) (DA(m₀)[δm]) A(m₀)⁻¹`. -/
theorem hasFDerivAt_forwardOp {nd nu : Type*} [Fintype nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) {A : E → Matrix nu nu 𝕜} {dA : E →L[ℝ] Matrix nu nu 𝕜} {m₀ : E}
    (hAf : HasFDerivAt A dA m₀) (hA : IsUnit (A m₀)) :
    HasFDerivAt (fun m ↦ forwardOp R (A m)) (forwardOpFDeriv R (A m₀) dA) m₀ := by
  have hinv : HasFDerivAt (Inv.inv : Matrix nu nu 𝕜 → Matrix nu nu 𝕜)
      ((-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix nu nu 𝕜) (A m₀)⁻¹ (A m₀)⁻¹).restrictScalars ℝ)
      (A m₀) :=
    (Matrix.hasFDerivAt_inv_of_isUnit hA).restrictScalars ℝ
  have hcomp := (leftMulCLM R).hasFDerivAt.comp m₀ (hinv.comp m₀ hAf)
  have hfun : (⇑(leftMulCLM R) ∘ Inv.inv ∘ A) = (fun m ↦ forwardOp R (A m)) := by
    ext m i j
    rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext dm : 1
  simp only [forwardOpFDeriv_apply]
  change R * (-((A m₀)⁻¹ * dA dm * (A m₀)⁻¹)) = -(forwardOp R (A m₀) * dA dm * (A m₀)⁻¹)
  simp only [forwardOp_def, Matrix.mul_neg, Matrix.mul_assoc]

/-- Continuous `ℝ`-linear Jacobian operator `J(m₀, q̃) : E →L[ℝ] EuclideanSpace 𝕜 nd` sending
`dm ↦ forwardActionDeriv R A₀ (dA dm) q̃`. -/
noncomputable def forwardActionFDeriv {nd nu : Type*}
    [Fintype nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) (A₀ : Matrix nu nu 𝕜) (dA : E →L[ℝ] Matrix nu nu 𝕜)
    (qtilde : EuclideanSpace 𝕜 nu) :
    E →L[ℝ] EuclideanSpace 𝕜 nd :=
  (evalToEuclideanLin qtilde).comp (forwardOpFDeriv R A₀ dA)

/-- Evaluation of `forwardActionFDeriv` at a direction `dm`. -/
@[simp]
theorem forwardActionFDeriv_apply {nd nu : Type*}
    [Fintype nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) (A₀ : Matrix nu nu 𝕜) (dA : E →L[ℝ] Matrix nu nu 𝕜)
    (qtilde : EuclideanSpace 𝕜 nu) (dm : E) :
    forwardActionFDeriv R A₀ dA qtilde dm = forwardActionDeriv R A₀ (dA dm) qtilde := by
  simp only [forwardActionFDeriv, evalToEuclideanLin, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, forwardOpFDeriv_apply,
    forwardActionDeriv_def, map_neg]

/-- **Variable-projection Jacobian**: for any fixed `q̃`, `m ↦ F(m) q̃` has Fréchet derivative
`dm ↦ forwardActionDeriv R (A m₀) (dA dm) q̃` at `m₀`. -/
theorem hasFDerivAt_forwardAction {nd nu : Type*}
    [Fintype nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) {A : E → Matrix nu nu 𝕜} {dA : E →L[ℝ] Matrix nu nu 𝕜}
    (qtilde : EuclideanSpace 𝕜 nu) {m₀ : E}
    (hAf : HasFDerivAt A dA m₀) (hA : IsUnit (A m₀)) :
    HasFDerivAt (fun m ↦ (forwardOp R (A m)).toEuclideanLin qtilde)
      (forwardActionFDeriv R (A m₀) dA qtilde) m₀ := by
  have h := (evalToEuclideanLin qtilde).hasFDerivAt.comp m₀ (hasFDerivAt_forwardOp R hAf hA)
  exact h

/-- Augmented source term `q̃ = q + Σ_q F(m)ᴴ y` appearing in the WRI Lagrangian gradient. -/
noncomputable def augmentedSource {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (Sq : Matrix nu nu 𝕜)
    (q : EuclideanSpace 𝕜 nu) (y : EuclideanSpace 𝕜 nd) : EuclideanSpace 𝕜 nu :=
  q + Sq.toEuclideanLin ((forwardOp R A)ᴴ.toEuclideanLin y)

/-- Definitional unfolding of `augmentedSource`. -/
theorem augmentedSource_def {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (Sq : Matrix nu nu 𝕜)
    (q : EuclideanSpace 𝕜 nu) (y : EuclideanSpace 𝕜 nd) :
    augmentedSource R A Sq q y =
      q + Sq.toEuclideanLin ((forwardOp R A)ᴴ.toEuclideanLin y) := by
  rw [augmentedSource]

/-- Factored form of `augmentedSource` when `Sq = Z * Zᴴ` (Algorithm 1, line 5):
`augmentedSource R A (Z * Zᴴ) q y = q + Z (F(m) Z)ᴴ y`. -/
theorem augmentedSource_factor {nd nu k : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype k] [DecidableEq k] (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (Z : Matrix nu k 𝕜)
    (q : EuclideanSpace 𝕜 nu) (y : EuclideanSpace 𝕜 nd) :
    augmentedSource R A (Z * Zᴴ) q y =
      q + Z.toEuclideanLin ((forwardOp R A * Z)ᴴ.toEuclideanLin y) := by
  simp only [augmentedSource_def, Matrix.conjTranspose_mul, Matrix.toEuclideanLin,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Continuous `ℝ`-linear Fréchet derivative `dm ↦ -Re ⟪y, J(m₀, q + Σ_q F(m₀)ᴴ y)[dm]⟫` of
`m ↦ wriLagrangian Sd R (A m) Sq d q y`. -/
noncomputable def wriLagrangianFDeriv {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) (A₀ : Matrix nu nu 𝕜) (dA : E →L[ℝ] Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (q : EuclideanSpace 𝕜 nu) (y : EuclideanSpace 𝕜 nd) :
    E →L[ℝ] ℝ :=
  -(RCLike.reCLM.comp
    (((innerSL 𝕜 y).restrictScalars ℝ).comp
      (forwardActionFDeriv R A₀ dA (augmentedSource R A₀ Sq q y))))

/-- Evaluation of `wriLagrangianFDeriv` at a direction `dm`. -/
@[simp]
theorem wriLagrangianFDeriv_apply {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix nd nu 𝕜) (A₀ : Matrix nu nu 𝕜) (dA : E →L[ℝ] Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (q : EuclideanSpace 𝕜 nu) (y : EuclideanSpace 𝕜 nd) (dm : E) :
    wriLagrangianFDeriv R A₀ dA Sq q y dm =
      -RCLike.re ⟪y, forwardActionDeriv R A₀ (dA dm) (augmentedSource R A₀ Sq q y)⟫_𝕜 := by
  simp only [wriLagrangianFDeriv, neg_apply, ContinuousLinearMap.comp_apply,
    RCLike.reCLM_apply, forwardActionFDeriv_apply]
  change -RCLike.re (innerSL 𝕜 y
    (forwardActionDeriv R A₀ (dA dm) (augmentedSource R A₀ Sq q y))) = _
  rw [innerSL_apply_apply]

private lemma wriLagrangian_expand {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu)
    (y : EuclideanSpace 𝕜 nd) (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    wriLagrangian Sd R A Sq d q y =
      RCLike.re ⟪y, d⟫_𝕜 - (1 / 2 : ℝ) * RCLike.re ⟪y, Sd.toEuclideanLin y⟫_𝕜 -
        RCLike.re ⟪y, (forwardOp R A).toEuclideanLin q⟫_𝕜 -
        (1 / 2 : ℝ) *
          RCLike.re ⟪(forwardOp R A)ᴴ.toEuclideanLin y,
            Sq.toEuclideanLin ((forwardOp R A)ᴴ.toEuclideanLin y)⟫_𝕜 := by
  have hunit : IsUnit (perturbedCov Sd R A Sq) := perturbedCov_isUnit Sd R A Sq hSd hSq
  rw [wriLagrangian_def, dualObjective_eq_of_isUnit hunit, dataResidual_def, inner_sub_right,
    map_sub, perturbedCov_def]
  have hadd : (Sd + forwardOp R A * Sq * (forwardOp R A)ᴴ).toEuclideanLin y =
      Sd.toEuclideanLin y + (forwardOp R A * Sq * (forwardOp R A)ᴴ).toEuclideanLin y := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hcong : ⟪y, (forwardOp R A * Sq * (forwardOp R A)ᴴ).toEuclideanLin y⟫_𝕜 =
      ⟪(forwardOp R A)ᴴ.toEuclideanLin y,
        Sq.toEuclideanLin ((forwardOp R A)ᴴ.toEuclideanLin y)⟫_𝕜 := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin (forwardOp R A)ᴴ Sq y
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  rw [hadd, inner_add_right, map_add, hcong]
  ring

/-- **Fréchet derivative of the WRI saddle-point Lagrangian** with respect to `m` at fixed `y`:
`DL(m₀, y)[δm] = -Re ⟪y, J(m₀, q + Σ_q F(m₀)ᴴ y)[δm]⟫`. -/
theorem hasFDerivAt_wriLagrangian {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) {A : E → Matrix nu nu 𝕜}
    {dA : E →L[ℝ] Matrix nu nu 𝕜} (Sq : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) (y : EuclideanSpace 𝕜 nd)
    {m₀ : E} (hSd : Sd.PosDef) (hSq : Sq.PosSemidef)
    (hAf : HasFDerivAt A dA m₀) (hA : IsUnit (A m₀)) :
    HasFDerivAt (fun m ↦ wriLagrangian Sd R (A m) Sq d q y)
      (wriLagrangianFDeriv R (A m₀) dA Sq q y) m₀ := by
  have hF := hasFDerivAt_forwardOp R hAf hA
  have hFq := hasFDerivAt_forwardAction R q hAf hA
  have hlin1 : HasFDerivAt (fun m ↦ RCLike.re ⟪y, (forwardOp R (A m)).toEuclideanLin q⟫_𝕜)
      (RCLike.reCLM.comp
        (((innerSL 𝕜 y).restrictScalars ℝ).comp (forwardActionFDeriv R (A m₀) dA q))) m₀ :=
    (RCLike.reCLM.comp ((innerSL 𝕜 y).restrictScalars ℝ)).hasFDerivAt.comp m₀ hFq
  set u : E → EuclideanSpace 𝕜 nu := fun m ↦ (forwardOp R (A m))ᴴ.toEuclideanLin y
  set du : E →L[ℝ] EuclideanSpace 𝕜 nu :=
    (evalConjTransposeToEuclideanLin y).comp (forwardOpFDeriv R (A m₀) dA)
  have hu : HasFDerivAt u du m₀ := by
    have h := (evalConjTransposeToEuclideanLin y).hasFDerivAt.comp m₀ hF
    exact h
  have hSqu : HasFDerivAt (fun m ↦ Sq.toEuclideanLin (u m))
      (((Matrix.toEuclideanCLM (𝕜 := 𝕜) Sq).restrictScalars ℝ).comp du) m₀ :=
    ((Matrix.toEuclideanCLM (𝕜 := 𝕜) Sq).restrictScalars ℝ).hasFDerivAt.comp m₀ hu
  have hquad_inner : HasFDerivAt (fun m ↦ RCLike.re ⟪u m, Sq.toEuclideanLin (u m)⟫_𝕜)
      (RCLike.reCLM.comp
        ((fderivInnerCLM 𝕜 (u m₀, Sq.toEuclideanLin (u m₀))).comp
          (du.prod (((Matrix.toEuclideanCLM (𝕜 := 𝕜) Sq).restrictScalars ℝ).comp du)))) m₀ :=
    RCLike.reCLM.hasFDerivAt.comp m₀ (hu.inner 𝕜 hSqu)
  have hconst : HasFDerivAt
      (fun _ : E ↦ RCLike.re ⟪y, d⟫_𝕜 - (1 / 2 : ℝ) * RCLike.re ⟪y, Sd.toEuclideanLin y⟫_𝕜)
      (0 : E →L[ℝ] ℝ) m₀ :=
    hasFDerivAt_const _ m₀
  have hcomb := (hconst.sub hlin1).sub (hquad_inner.const_smul (1 / 2 : ℝ))
  have hfun :
      ((fun _ : E ↦ RCLike.re ⟪y, d⟫_𝕜 - (1 / 2 : ℝ) * RCLike.re ⟪y, Sd.toEuclideanLin y⟫_𝕜) -
        (fun m ↦ RCLike.re ⟪y, (forwardOp R (A m)).toEuclideanLin q⟫_𝕜) -
        (1 / 2 : ℝ) • (fun m ↦ RCLike.re ⟪u m, Sq.toEuclideanLin (u m)⟫_𝕜)) =
      (fun m ↦ wriLagrangian Sd R (A m) Sq d q y) := by
    ext m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (wriLagrangian_expand Sd R (A m) Sq d q y hSd hSq).symm
  rw [hfun] at hcomb
  refine hcomb.congr_fderiv ?_
  ext dm
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, RCLike.reCLM_apply, fderivInnerCLM_apply,
    wriLagrangianFDeriv_apply, map_add, smul_eq_mul, zero_sub]
  have hterm1 : (innerSL 𝕜 y) (forwardActionFDeriv R (A m₀) dA q dm) =
      ⟪y, forwardActionDeriv R (A m₀) (dA dm) q⟫_𝕜 := by
    rw [forwardActionFDeriv_apply, innerSL_apply_apply]
  have hSq_symm : RCLike.re ⟪u m₀, Sq.toEuclideanLin (du dm)⟫_𝕜 =
      RCLike.re ⟪Sq.toEuclideanLin (u m₀), du dm⟫_𝕜 := by
    have hadj : ⟪u m₀, Sq.toEuclideanLin (du dm)⟫_𝕜 = ⟪Sq.toEuclideanLin (u m₀), du dm⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hSq.isHermitian.eq]
    rw [hadj]
  have hadj_dF : RCLike.re ⟪Sq.toEuclideanLin (u m₀), du dm⟫_𝕜 =
      RCLike.re ⟪y, forwardActionDeriv R (A m₀) (dA dm) (Sq.toEuclideanLin (u m₀))⟫_𝕜 := by
    have h1 : ⟪Sq.toEuclideanLin (u m₀), (forwardOpFDeriv R (A m₀) dA dm)ᴴ.toEuclideanLin y⟫_𝕜 =
        ⟪(forwardOpFDeriv R (A m₀) dA dm).toEuclideanLin (Sq.toEuclideanLin (u m₀)), y⟫_𝕜 := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hdu : du dm = (forwardOpFDeriv R (A m₀) dA dm)ᴴ.toEuclideanLin y := rfl
    rw [hdu, h1, ← inner_conj_symm, RCLike.conj_re, forwardOpFDeriv_apply, forwardActionDeriv_def,
      map_neg, LinearMap.neg_apply]
  have hsymm2 : RCLike.re ⟪du dm, Sq.toEuclideanLin (u m₀)⟫_𝕜 =
      RCLike.re ⟪Sq.toEuclideanLin (u m₀), du dm⟫_𝕜 := by
    rw [← inner_conj_symm, RCLike.conj_re]
  change -RCLike.re ((innerSL 𝕜 y) (forwardActionFDeriv R (A m₀) dA q dm)) -
      (1 / 2 : ℝ) *
        (RCLike.re ⟪u m₀, Sq.toEuclideanLin (du dm)⟫_𝕜 +
          RCLike.re ⟪du dm, Sq.toEuclideanLin (u m₀)⟫_𝕜) =
    -RCLike.re ⟪y, forwardActionDeriv R (A m₀) (dA dm) (augmentedSource R (A m₀) Sq q y)⟫_𝕜
  rw [hterm1, hSq_symm, hsymm2, hadj_dF, augmentedSource_def, forwardActionDeriv_add_right,
    inner_add_right, map_add]
  dsimp only [u]
  ring

/-- **Hilbert-space Riesz gradient of the WRI Lagrangian** over any `RCLike 𝕜` field:
`∇_m L(m₀, y) = (toDual ℝ E).symm (wriLagrangianFDeriv R (A m₀) dA Sq q y)`. -/
theorem hasGradientAt_wriLagrangian {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) {A : E → Matrix nu nu 𝕜}
    {dA : E →L[ℝ] Matrix nu nu 𝕜} (Sq : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) (y : EuclideanSpace 𝕜 nd)
    {m₀ : E} (hSd : Sd.PosDef) (hSq : Sq.PosSemidef)
    (hAf : HasFDerivAt A dA m₀) (hA : IsUnit (A m₀)) :
    HasGradientAt (fun m ↦ wriLagrangian Sd R (A m) Sq d q y)
      ((InnerProductSpace.toDual ℝ E).symm
        (wriLagrangianFDeriv R (A m₀) dA Sq q y)) m₀ :=
  hasFDerivAt_iff_hasGradientAt.mp
    (hasFDerivAt_wriLagrangian Sd R Sq d q y hSd hSq hAf hA)

/-- **Adjoint gradient formula for the WRI Lagrangian** over `ℝ`:
`∇_m L(m₀, y) = -J(m₀, q + Σ_q F(m₀)ᴴ y)* y`, where
`J = forwardActionFDeriv R (A m₀) dA (augmentedSource R (A m₀) Sq q y)`. -/
theorem hasGradientAt_wriLagrangian_real {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Sd : Matrix nd nd ℝ) (R : Matrix nd nu ℝ) {A : E → Matrix nu nu ℝ}
    {dA : E →L[ℝ] Matrix nu nu ℝ} (Sq : Matrix nu nu ℝ)
    (d : EuclideanSpace ℝ nd) (q : EuclideanSpace ℝ nu) (y : EuclideanSpace ℝ nd)
    {m₀ : E} (hSd : Sd.PosDef) (hSq : Sq.PosSemidef)
    (hAf : HasFDerivAt A dA m₀) (hA : IsUnit (A m₀)) :
    HasGradientAt (fun m ↦ wriLagrangian Sd R (A m) Sq d q y)
      (-(forwardActionFDeriv R (A m₀) dA (augmentedSource R (A m₀) Sq q y)).adjoint y) m₀ := by
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hf := hasFDerivAt_wriLagrangian Sd R Sq d q y hSd hSq hAf hA
  have hdual : InnerProductSpace.toDual ℝ E
      (-(forwardActionFDeriv R (A m₀) dA (augmentedSource R (A m₀) Sq q y)).adjoint y) =
      wriLagrangianFDeriv R (A m₀) dA Sq q y := by
    ext dm
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, wriLagrangianFDeriv_apply,
      forwardActionFDeriv_apply, RCLike.re_to_real]
  rwa [hdual]

end VariableProjection

end Papers.arxiv_2112_10550
