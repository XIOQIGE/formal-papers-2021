module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.ModelAndParams
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Least-Squares Objective, Subspace Gauss-Newton Model, and Lagrange Poisedness

Formalization of the nonlinear least-squares objective, smoothness assumptions, subspace
Gauss-Newton quadratic model, and linear Lagrange poisedness from Section 3 (``)
of Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares
Optimization* (`arXiv:2102.12016`), together with self-contained proofs of the Cartis and Roberts
(2019) least-squares gradient-Lipschitz bounds.

## Main declarations

- **Least-squares objective and smoothness**: `lsObjective`, `lsObjective_def`,
  `lsObjective_nonneg`, `lsObjective_eq_sum_sq`, `hasGradientAt_lsObjective`,
  `gradient_lsObjective_eq_adjoint`, `gradient_lsObjective`,
  `lsObjective_lipschitzOnWith_of_convex`, `IsSmoothResidual`, `isSmoothResidual_def`,
  `isSmoothResidual_iff`, `lsObjective_isSmoothObjective`,
  `lsObjective_isSmoothObjective_of_convex_superset`, `IsSmoothResidual.exists_bounds`,
  `IsSmoothResidual.to_isSmoothObjective`.
- **Subspace Gauss-Newton model**: `subspaceStepMatrix`, `residualDiffVec`,
  `gnSubspaceJacobian`, `mul_gnSubspaceJacobian_transpose`, `gnSubspaceJacobian_interp`,
  `gnSubspaceJacobian_eq_of_interp`, `gnInterpModel`, `gnReducedModel`,
  `gnReducedModel_eval_eq`, `gnReducedModel_hessHat_isSymm`, `norm_gnReducedModel_hessHat_eq`,
  `norm_gnReducedModel_hessHat_le`, `gnReducedModel_gradHat_add_hessHat`.
- **Lagrange polynomials and poisedness**: `lagrangePolySucc`, `lagrangePolyZero`,
  `lagrangePolyZero_add_sum_lagrangePolySucc`, `lagrangePolySucc_node`,
  `sum_lagrangePolySucc_smul_eq`, `affine_interp_eq_sum_lagrange`,
  `gnSubspaceJacobian_apply_eq_sum_lagrange`, `r_add_gnSubspaceJacobian_eq_sum_lagrange`,
  `IsLambdaPoised`, `one_le_of_isLambdaPoised`, `IsPoisedInBall`.

## Source correspondence

`dfbgn.tex` (``, lines 973–1085):
`` (`lsObjective`), ``–`` and
`` (`subspaceStepMatrix`, `residualDiffVec`, `gnSubspaceJacobian`,
`gnReducedModel`), `` (`gnSubspaceJacobian_interp`),
`` (`lagrangePolySucc`, `lagrangePolyZero`, `IsLambdaPoised`,
`IsPoisedInBall`), and `` (`IsSmoothResidual`,
`IsSmoothResidual.to_isSmoothObjective`).

## Formalization Notes

Under `` (`dfbgn.tex` lines 1075–1077, 1093), `extendedLevelSet` need
not be convex, so `‖∇ f x - ∇ f y‖` on `extendedLevelSet` uses an ambient ball bound `JBall`
(`IsSmoothResidual.to_isSmoothObjective`) rather than `JMax ^ 2 + rMax * LJ`, which holds on any
convex domain (`lsObjective_lipschitzOnWith_of_convex`,
`lsObjective_isSmoothObjective_of_convex_superset`).
-/

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator
namespace Papers.arxiv_2102_12016

/-! ### 1. Least-Squares Objective, Gradient, and Smoothness Bound -/
section LeastSquaresObjective
@[expose] public section
section LSDefs
variable {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
/-- Nonlinear least-squares objective `f x = (1 / 2) * ‖r x‖ ^ 2` (`eq_ls_definition`). -/
noncomputable def lsObjective (x : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2 : ℝ) * ‖r x‖ ^ 2
theorem lsObjective_def (x : EuclideanSpace ℝ (Fin n)) :
    lsObjective r x = (1 / 2 : ℝ) * ‖r x‖ ^ 2 := rfl
@[simp] theorem lsObjective_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lsObjective r x := by
  rw [lsObjective_def]; positivity
/-- Coordinate sum formula `lsObjective r x = (1 / 2) * ∑ i, (r x i) ^ 2`. -/
theorem lsObjective_eq_sum_sq (x : EuclideanSpace ℝ (Fin n)) :
    lsObjective r x = (1 / 2 : ℝ) * ∑ i : Fin m, (r x i) ^ 2 := by
  rw [lsObjective_def, EuclideanSpace.norm_sq_eq]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
end LSDefs

/-- `HasGradientAt` formula for `lsObjective r`: if `HasFDerivAt r J x`, then
`HasGradientAt (lsObjective r) (J.adjoint (r x)) x`. -/
theorem hasGradientAt_lsObjective {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hr : HasFDerivAt r J x) :
    HasGradientAt (lsObjective r) (J.adjoint (r x)) x := by
  have heq : lsObjective r = fun y ↦ (1 / 2 : ℝ) * ‖r y‖ ^ 2 := rfl
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  refine (hr.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [ContinuousLinearMap.adjoint_inner_left]; ring

/-- `gradient (lsObjective r) x = (fderiv ℝ r x).adjoint (r x)` when `r` is differentiable
at `x`. -/
theorem gradient_lsObjective_eq_adjoint {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hr : DifferentiableAt ℝ r x) :
    gradient (lsObjective r) x = (fderiv ℝ r x).adjoint (r x) :=
  (hasGradientAt_lsObjective hr.hasFDerivAt).gradient

/-- Matrix representation of `gradient (lsObjective r) x = Jmatᵀ (r x)` when `Jmat` represents
`fderiv ℝ r x`. -/
theorem gradient_lsObjective {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hr : HasFDerivAt r J x)
    (Jmat : Matrix (Fin m) (Fin n) ℝ)
    (hJmat : Jmat.toEuclideanLin = (J : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m))) :
    gradient (lsObjective r) x = Jmat.transpose.toEuclideanLin (r x) := by
  rw [(hasGradientAt_lsObjective hr).gradient]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_toEuclideanLin_eq_transpose]
  change ⟪r x, J v⟫_ℝ = ⟪r x, Jmat.toEuclideanLin v⟫_ℝ; rw [hJmat]; rfl
end
private lemma lipschitzOnWith_lsObjective_aux {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hr_diff : Differentiable ℝ r)
    {rMax JMax JLip LJ L : ℝ} (hJMax : 0 ≤ JMax) (hLJ : 0 ≤ LJ) (hL : 0 ≤ L)
    (hprod : JMax * JLip + rMax * LJ ≤ L)
    (hr_bdd : ∀ z ∈ S, ‖r z‖ ≤ rMax) (hJ_bdd : ∀ z ∈ S, ‖fderiv ℝ r z‖ ≤ JMax)
    (hr_lip : ∀ x ∈ S, ∀ y ∈ S, ‖r x - r y‖ ≤ JLip * ‖x - y‖)
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) S) :
    LipschitzOnWith (Real.toNNReal L) (gradient (lsObjective r)) S := by
  rw [lipschitzOnWith_iff_norm_sub_le]; intro x hx y hy
  rw [Real.coe_toNNReal _ hL, gradient_lsObjective_eq_adjoint (hr_diff x),
    gradient_lsObjective_eq_adjoint (hr_diff y)]
  have hsplit : (fderiv ℝ r x).adjoint (r x) - (fderiv ℝ r y).adjoint (r y) =
      (fderiv ℝ r x).adjoint (r x - r y) + (fderiv ℝ r x - fderiv ℝ r y).adjoint (r y) := by
    simp only [map_sub, sub_apply]; abel
  have hJxy : ‖fderiv ℝ r x - fderiv ℝ r y‖ ≤ LJ * ‖x - y‖ := by
    have hd := hJ_lip.dist_le_mul x hx y hy
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLJ] at hd
  have h1 : ‖(fderiv ℝ r x).adjoint (r x - r y)‖ ≤ JMax * (JLip * ‖x - y‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (hJ_bdd x hx) (hr_lip x hx y hy) (norm_nonneg _) hJMax
  have h2 : ‖(fderiv ℝ r x - fderiv ℝ r y).adjoint (r y)‖ ≤ (LJ * ‖x - y‖) * rMax :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hJxy (hr_bdd y hy) (norm_nonneg _) (mul_nonneg hLJ (norm_nonneg _))
  rw [hsplit]
  exact (norm_add_le _ _).trans ((by linarith : _ ≤ (JMax * JLip + rMax * LJ) * ‖x - y‖).trans
    (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)))

/-- Lipschitz constant of `gradient (lsObjective r)` on any convex set `Ω` where `‖r‖ ≤ rMax`,
`‖fderiv ℝ r‖ ≤ JMax`, and `fderiv ℝ r` is `LJ`-Lipschitz (Cartis–Roberts 2019 smoothness bound). -/
public theorem lsObjective_lipschitzOnWith_of_convex {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω) (hr_diff : Differentiable ℝ r)
    {rMax JMax LJ : ℝ} (hrMax : 0 ≤ rMax) (hJMax : 0 ≤ JMax) (hLJ : 0 ≤ LJ)
    (hr_bdd : ∀ z ∈ Ω, ‖r z‖ ≤ rMax) (hJ_bdd : ∀ z ∈ Ω, ‖fderiv ℝ r z‖ ≤ JMax)
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) Ω) :
    LipschitzOnWith (Real.toNNReal (JMax ^ 2 + rMax * LJ)) (gradient (lsObjective r)) Ω :=
  lipschitzOnWith_lsObjective_aux hr_diff hJMax hLJ
    (add_nonneg (sq_nonneg JMax) (mul_nonneg hrMax hLJ)) (by rw [sq]) hr_bdd hJ_bdd
    (fun x hx y hy ↦ hΩ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hr_diff z) hJ_bdd hy hx)
    hJ_lip
@[expose] public section

/-- Residual smoothness assumption (`ass_ls_smoothness`, `dfbgn.tex` lines 1075–1077):
the extended level set of `lsObjective r` is bounded, `r` is `C¹`, and `fderiv ℝ r` is
`LJ`-Lipschitz on the extended level set. -/
def IsSmoothResidual {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax LJ : ℝ) : Prop :=
  0 ≤ Δmax ∧ Bornology.IsBounded (extendedLevelSet (lsObjective r) x₀ Δmax) ∧
    ContDiff ℝ 1 r ∧ 0 ≤ LJ ∧
    LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) (extendedLevelSet (lsObjective r) x₀ Δmax)
theorem isSmoothResidual_def {n m : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax LJ : ℝ) : IsSmoothResidual r x₀ Δmax LJ =
      (0 ≤ Δmax ∧ Bornology.IsBounded (extendedLevelSet (lsObjective r) x₀ Δmax) ∧
        ContDiff ℝ 1 r ∧ 0 ≤ LJ ∧ LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r)
          (extendedLevelSet (lsObjective r) x₀ Δmax)) := rfl
@[simp, grind =] theorem isSmoothResidual_iff {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax LJ : ℝ) : IsSmoothResidual r x₀ Δmax LJ ↔
      0 ≤ Δmax ∧ Bornology.IsBounded (extendedLevelSet (lsObjective r) x₀ Δmax) ∧
        ContDiff ℝ 1 r ∧ 0 ≤ LJ ∧ LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r)
          (extendedLevelSet (lsObjective r) x₀ Δmax) := Iff.rfl
private lemma contDiff_lsObjective {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hr : ContDiff ℝ 1 r) :
    ContDiff ℝ 1 (lsObjective r) :=
  contDiff_const.mul (hr.norm_sq ℝ)

/-- `IsSmoothObjective` for `lsObjective r` with Cartis–Roberts (2019) Lipschitz constant
`JMax ^ 2 + rMax * LJ`, when `r` is `JMax`-Lipschitz and `r`, `fderiv ℝ r` are bounded on
`extendedLevelSet`. -/
theorem lsObjective_isSmoothObjective {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Δmax rMax JMax LJ : ℝ}
    (hr_c1 : ContDiff ℝ 1 r) (hJMax : 0 ≤ JMax) (hLJ : 0 ≤ LJ) (hLpos : 0 < JMax ^ 2 + rMax * LJ)
    (hr_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ Δmax, ‖r z‖ ≤ rMax)
    (hJ_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ Δmax, ‖fderiv ℝ r z‖ ≤ JMax)
    (hr_lip : LipschitzOnWith (Real.toNNReal JMax) r (extendedLevelSet (lsObjective r) x₀ Δmax))
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r)
      (extendedLevelSet (lsObjective r) x₀ Δmax)) :
    IsSmoothObjective (lsObjective r) x₀ Δmax 0 (JMax ^ 2 + rMax * LJ) := by
  have hr_diff : Differentiable ℝ r := hr_c1.differentiable one_ne_zero
  refine ⟨fun x ↦ lsObjective_nonneg r x, (contDiff_lsObjective hr_c1).differentiable one_ne_zero,
    contDiff_lsObjective hr_c1, hLpos, lipschitzOnWith_lsObjective_aux hr_diff hJMax hLJ hLpos.le
      (by rw [sq]) hr_bdd hJ_bdd (fun x hx y hy ↦ ?_) hJ_lip⟩
  have hd := hr_lip.dist_le_mul x hx y hy
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hJMax] at hd

/-- When `‖fderiv ℝ r z‖ ≤ JMax` holds on a convex superset `Ω ⊇ extendedLevelSet`,
`lsObjective r` satisfies `IsSmoothObjective` with explicit Lipschitz constant
`JMax ^ 2 + rMax * LJ`. -/
theorem lsObjective_isSmoothObjective_of_convex_superset {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Δmax rMax JMax LJ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    (hsub : extendedLevelSet (lsObjective r) x₀ Δmax ⊆ Ω)
    (hr_c1 : ContDiff ℝ 1 r) (hJMax : 0 ≤ JMax) (hLJ : 0 ≤ LJ) (hLpos : 0 < JMax ^ 2 + rMax * LJ)
    (hr_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ Δmax, ‖r z‖ ≤ rMax)
    (hJ_bdd : ∀ z ∈ Ω, ‖fderiv ℝ r z‖ ≤ JMax)
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r)
      (extendedLevelSet (lsObjective r) x₀ Δmax)) :
    IsSmoothObjective (lsObjective r) x₀ Δmax 0 (JMax ^ 2 + rMax * LJ) := by
  have hr_diff : Differentiable ℝ r := hr_c1.differentiable one_ne_zero
  have hr_lip_Ω : LipschitzOnWith (Real.toNNReal JMax) r Ω := by
    rw [lipschitzOnWith_iff_norm_sub_le]; intro x hx y hy; rw [Real.coe_toNNReal _ hJMax]
    exact hΩ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hr_diff z) hJ_bdd hy hx
  exact lsObjective_isSmoothObjective hr_c1 hJMax hLJ hLpos hr_bdd
    (fun z hz ↦ hJ_bdd z (hsub hz)) (hr_lip_Ω.mono hsub) hJ_lip
private lemma exists_norm_bound_on_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {g : E → F} (hg : Continuous g) : ∃ M ≥ 0, ∀ z ∈ K, ‖g z‖ ≤ M := by
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hne hg.norm.continuousOn
  exact ⟨‖g z₀‖, norm_nonneg _, fun z hz ↦ hz₀ hz⟩

/-- Under `IsSmoothResidual`, compactness of `closure (extendedLevelSet ...)` yields uniform
bounds `rMax ≥ 0` and `JMax ≥ 0` for `r` and `fderiv ℝ r` on `extendedLevelSet`. -/
theorem IsSmoothResidual.exists_bounds {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Δmax LJ : ℝ} (hs : IsSmoothResidual r x₀ Δmax LJ) :
    ∃ rMax ≥ 0, ∃ JMax ≥ 0,
      ∀ z ∈ extendedLevelSet (lsObjective r) x₀ Δmax, ‖r z‖ ≤ rMax ∧ ‖fderiv ℝ r z‖ ≤ JMax := by
  have hcomp := hs.2.1.isCompact_closure
  have hne : (closure (extendedLevelSet (lsObjective r) x₀ Δmax)).Nonempty :=
    ⟨x₀, subset_closure (self_mem_extendedLevelSet (lsObjective r) x₀ hs.1)⟩
  obtain ⟨rMax, hrMax, hr_bdd⟩ := exists_norm_bound_on_compact hcomp hne hs.2.2.1.continuous
  obtain ⟨JMax, hJMax, hJ_bdd⟩ :=
    exists_norm_bound_on_compact hcomp hne (hs.2.2.1.continuous_fderiv one_ne_zero)
  exact ⟨rMax, hrMax, JMax, hJMax, fun z hz ↦
    ⟨hr_bdd z (subset_closure hz), hJ_bdd z (subset_closure hz)⟩⟩

/-- From `ass_ls_smoothness` (`IsSmoothResidual`), `lsObjective r` satisfies `IsSmoothObjective`
with `f_low = 0` (`dfbgn.tex` line 1093). -/
theorem IsSmoothResidual.to_isSmoothObjective {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Δmax LJ : ℝ} (hs : IsSmoothResidual r x₀ Δmax LJ) :
    ∃ Lgrad > 0, IsSmoothObjective (lsObjective r) x₀ Δmax 0 Lgrad := by
  obtain ⟨rMax, _, JMax, hJMax, h_bdd⟩ := hs.exists_bounds
  obtain ⟨R, hR⟩ := hs.2.1.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R₀ := max R 0
  have hsub := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨JBall, _, hJ_ball⟩ := exists_norm_bound_on_compact (isCompact_closedBall 0 R₀)
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩ (hs.2.2.1.continuous_fderiv one_ne_zero)
  have hr_diff : Differentiable ℝ r := hs.2.2.1.differentiable one_ne_zero
  let Lgrad := max (JMax * JBall + rMax * LJ) 1
  have hLpos : 0 < Lgrad := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨Lgrad, hLpos, fun x ↦ lsObjective_nonneg r x,
    (contDiff_lsObjective hs.2.2.1).differentiable one_ne_zero, contDiff_lsObjective hs.2.2.1,
    hLpos, lipschitzOnWith_lsObjective_aux hr_diff hJMax hs.2.2.2.1 hLpos.le (le_max_left _ _)
      (fun z hz ↦ (h_bdd z hz).1) (fun z hz ↦ (h_bdd z hz).2)
      (fun x hx y hy ↦ (convex_closedBall (0 : EuclideanSpace ℝ (Fin n))
        R₀).norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hr_diff z) hJ_ball (hsub hy) (hsub hx))
      hs.2.2.2.2⟩
end
end LeastSquaresObjective

/-! ### 2. Subspace Gauss-Newton Model (`eq_r_model`, `eq_gn_interp_system`, `eq_f_model`) -/
section SubspaceGaussNewtonModel
@[expose] public section
section MatrixOps
variable {m n p : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n))
  (sHat : Fin p → EuclideanSpace ℝ (Fin p))

/-- Reduced step matrix `Ŵ_k ∈ ℝ^{p × p}` whose `t`-th row is `sHat tᵀ` (`eq_gn_interp_system`). -/
def subspaceStepMatrix (sHat : Fin p → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun t j ↦ sHat t j
theorem subspaceStepMatrix_def :
    subspaceStepMatrix sHat = Matrix.of fun t j ↦ sHat t j := rfl
@[simp, grind =] theorem subspaceStepMatrix_apply (t j : Fin p) :
    subspaceStepMatrix sHat t j = sHat t j := rfl
@[simp, grind =] theorem subspaceStepMatrix_row (t : Fin p) :
    (subspaceStepMatrix sHat).row t = (sHat t).ofLp := rfl

/-- Residual difference RHS matrix `B ∈ ℝ^{p × m}` with `t`-th row `(r (x + Q (sHat t)) - r x)ᵀ`
(`eq_gn_interp_system`). -/
noncomputable def residualDiffVec : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun t j ↦ (r (x + Q.toEuclideanLin (sHat t)) - r x) j
theorem residualDiffVec_def : residualDiffVec r Q x sHat =
    Matrix.of fun t j ↦ (r (x + Q.toEuclideanLin (sHat t)) - r x) j := rfl
@[simp, grind =] theorem residualDiffVec_apply (t : Fin p) (j : Fin m) :
    residualDiffVec r Q x sHat t j = (r (x + Q.toEuclideanLin (sHat t)) - r x) j := rfl
@[simp, grind =] theorem residualDiffVec_row (t : Fin p) :
    (residualDiffVec r Q x sHat).row t = (r (x + Q.toEuclideanLin (sHat t)) - r x).ofLp := rfl

/-- Approximate subspace Jacobian `Ĵ_k ∈ ℝ^{m × p}` solving `Ŵ_k Ĵ_kᵀ = B`, defined as
`(Ŵ_k⁻¹ * B)ᵀ` (`eq_gn_interp_system`). -/
noncomputable def gnSubspaceJacobian : Matrix (Fin m) (Fin p) ℝ :=
  ((subspaceStepMatrix sHat)⁻¹ * residualDiffVec r Q x sHat)ᵀ
theorem gnSubspaceJacobian_def : gnSubspaceJacobian r Q x sHat =
    ((subspaceStepMatrix sHat)⁻¹ * residualDiffVec r Q x sHat)ᵀ := rfl
@[simp, grind =] theorem gnSubspaceJacobian_transpose : (gnSubspaceJacobian r Q x sHat)ᵀ =
    (subspaceStepMatrix sHat)⁻¹ * residualDiffVec r Q x sHat := by
  simp [gnSubspaceJacobian_def]

/-- When `IsUnit (subspaceStepMatrix sHat)`, `gnSubspaceJacobian` solves the interpolation
system `Ŵ_k Ĵ_kᵀ = B` (`eq_gn_interp_system`). -/
theorem mul_gnSubspaceJacobian_transpose (hW : IsUnit (subspaceStepMatrix sHat)) :
    subspaceStepMatrix sHat * (gnSubspaceJacobian r Q x sHat)ᵀ = residualDiffVec r Q x sHat := by
  have hdet : IsUnit (subspaceStepMatrix sHat).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  rw [gnSubspaceJacobian_transpose, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul]
private lemma subspaceStepMatrix_mul_transpose_apply
    (M : Matrix (Fin m) (Fin p) ℝ) (t : Fin p) (j : Fin m) :
    (subspaceStepMatrix sHat * Mᵀ) t j = M.toEuclideanLin (sHat t) j := by
  simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    mul_comm]

/-- Subspace linear-model interpolation (`eq_interp_conditions`): when `subspaceStepMatrix sHat`
is invertible, `r x + Ĵ_k sHat_t = r (x + Q sHat_t)` for all `t`. -/
theorem gnSubspaceJacobian_interp (hW : IsUnit (subspaceStepMatrix sHat)) (t : Fin p) :
    r x + (gnSubspaceJacobian r Q x sHat).toEuclideanLin (sHat t) =
      r (x + Q.toEuclideanLin (sHat t)) := by
  have hmul := mul_gnSubspaceJacobian_transpose r Q x sHat hW
  ext j; have hij := congrFun (congrFun hmul t) j
  rw [subspaceStepMatrix_mul_transpose_apply, residualDiffVec_apply] at hij
  simp only [PiLp.add_apply, PiLp.sub_apply] at hij ⊢; linarith

/-- Uniqueness of the interpolating subspace Jacobian when `IsUnit (subspaceStepMatrix sHat)`. -/
theorem gnSubspaceJacobian_eq_of_interp (hW : IsUnit (subspaceStepMatrix sHat))
    {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : ∀ t : Fin p, r x + M.toEuclideanLin (sHat t) = r (x + Q.toEuclideanLin (sHat t))) :
    M = gnSubspaceJacobian r Q x sHat := by
  have hWM : subspaceStepMatrix sHat * Mᵀ = residualDiffVec r Q x sHat := by
    ext t j; rw [subspaceStepMatrix_mul_transpose_apply, residualDiffVec_apply]
    have ht := congrFun (congrArg WithLp.ofLp (hM t)) j
    simp only [PiLp.add_apply, PiLp.sub_apply] at ht ⊢; linarith
  have hdet : IsUnit (subspaceStepMatrix sHat).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hT : Mᵀ = (gnSubspaceJacobian r Q x sHat)ᵀ := by
    rw [gnSubspaceJacobian_transpose, ← hWM, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [← Matrix.transpose_transpose M, ← Matrix.transpose_transpose (gnSubspaceJacobian r Q x sHat),
    hT]

/-- Interpolating Gauss-Newton reduced quadratic model formed from `(r, Q, x, sHat)`. -/
noncomputable def gnInterpModel : ReducedQuadModel p :=
  ⟨lsObjective r x, (gnSubspaceJacobian r Q x sHat).transpose.toEuclideanLin (r x),
    (gnSubspaceJacobian r Q x sHat).transpose * gnSubspaceJacobian r Q x sHat⟩
end MatrixOps
section GNReducedModel
variable {m n p : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (x : EuclideanSpace ℝ (Fin n)) (JHat : Matrix (Fin m) (Fin p) ℝ)

/-- Gauss-Newton reduced quadratic model `mHat(s) = (1/2) * ‖r x + Ĵ s‖²` (`eq_f_model`). -/
noncomputable def gnReducedModel : ReducedQuadModel p :=
  ⟨lsObjective r x, JHat.transpose.toEuclideanLin (r x), JHat.transpose * JHat⟩
theorem gnReducedModel_def : gnReducedModel r x JHat =
    ⟨lsObjective r x, JHat.transpose.toEuclideanLin (r x), JHat.transpose * JHat⟩ := rfl
@[simp, grind =] theorem gnReducedModel_constVal :
    (gnReducedModel r x JHat).constVal = lsObjective r x := rfl
@[simp, grind =] theorem gnReducedModel_gradHat :
    (gnReducedModel r x JHat).gradHat = JHat.transpose.toEuclideanLin (r x) := rfl
@[simp, grind =] theorem gnReducedModel_hessHat :
    (gnReducedModel r x JHat).hessHat = JHat.transpose * JHat := rfl
theorem gnInterpModel_def {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (sHat : Fin p → EuclideanSpace ℝ (Fin p)) :
    gnInterpModel r Q x sHat = gnReducedModel r x (gnSubspaceJacobian r Q x sHat) := rfl

/-- Exact Gauss-Newton quadratic identity (`eq_f_model`):
`(gnReducedModel r x JHat).eval s = (1 / 2) * ‖r x + JHat s‖²`. -/
theorem gnReducedModel_eval_eq (s : EuclideanSpace ℝ (Fin p)) :
    (gnReducedModel r x JHat).eval s = (1 / 2 : ℝ) * ‖r x + JHat.toEuclideanLin s‖ ^ 2 := by
  rw [ReducedQuadModel.eval_def, gnReducedModel_constVal, gnReducedModel_gradHat,
    gnReducedModel_hessHat, lsObjective_def, norm_add_sq_real]
  have h1 : ⟪JHat.transpose.toEuclideanLin (r x), s⟫_ℝ = ⟪r x, JHat.toEuclideanLin s⟫_ℝ :=
    (inner_toEuclideanLin_eq_transpose JHat (r x) s).symm
  have h2 : ⟪s, (JHat.transpose * JHat).toEuclideanLin s⟫_ℝ =
      ⟪JHat.toEuclideanLin s, JHat.toEuclideanLin s⟫_ℝ := by
    have hmul : (JHat.transpose * JHat).toEuclideanLin s =
        JHat.transpose.toEuclideanLin (JHat.toEuclideanLin s) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul]; exact (inner_toEuclideanLin_eq_transpose JHat.transpose s _).trans (by simp)
  rw [h1, h2, real_inner_self_eq_norm_sq]; ring

/-- The Gauss-Newton reduced Hessian `Ĵᵀ * Ĵ` is symmetric. -/
theorem gnReducedModel_hessHat_isSymm : (gnReducedModel r x JHat).hessHat.IsSymm := by
  rw [gnReducedModel_hessHat, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact operator 2-norm formula `‖(gnReducedModel r x JHat).hessHat‖ = ‖JHat‖ ^ 2`. -/
theorem norm_gnReducedModel_hessHat_eq : ‖(gnReducedModel r x JHat).hessHat‖ = ‖JHat‖ ^ 2 := by
  rw [gnReducedModel_hessHat, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- Operator 2-norm bound `‖(gnReducedModel r x JHat).hessHat‖ ≤ ‖JHat‖ ^ 2`. -/
theorem norm_gnReducedModel_hessHat_le : ‖(gnReducedModel r x JHat).hessHat‖ ≤ ‖JHat‖ ^ 2 :=
  (norm_gnReducedModel_hessHat_eq r x JHat).le

/-- Gradient expression for `gnReducedModel`:
`mHat.gradHat + mHat.hessHat s = JHatᵀ (r x + JHat s)`. -/
theorem gnReducedModel_gradHat_add_hessHat (s : EuclideanSpace ℝ (Fin p)) :
    (gnReducedModel r x JHat).gradHat + (gnReducedModel r x JHat).hessHat.toEuclideanLin s =
      JHat.transpose.toEuclideanLin (r x + JHat.toEuclideanLin s) := by
  rw [gnReducedModel_gradHat, gnReducedModel_hessHat, map_add]; congr 1
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
end GNReducedModel
end
end SubspaceGaussNewtonModel

/-! ### 3. Lagrange Polynomials and `Λ`-Poisedness (`def_lambda_poised`) -/
section LagrangePoisedness
@[expose] public section
section LagrangeDefs
variable {p : ℕ} (sHat : Fin p → EuclideanSpace ℝ (Fin p))

/-- Nonzero-node linear Lagrange polynomial `ℓ̂_t(s) = ⟪s, Ŵ⁻¹.col t⟫` (`t : Fin p`). -/
noncomputable def lagrangePolySucc (t : Fin p) (s : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪s, WithLp.toLp 2 ((subspaceStepMatrix sHat)⁻¹.col t)⟫_ℝ
theorem lagrangePolySucc_def (t : Fin p) (s : EuclideanSpace ℝ (Fin p)) :
    lagrangePolySucc sHat t s = ⟪s, WithLp.toLp 2 ((subspaceStepMatrix sHat)⁻¹.col t)⟫_ℝ := rfl
@[simp, grind =] theorem lagrangePolySucc_zero (t : Fin p) : lagrangePolySucc sHat t 0 = 0 := by
  simp [lagrangePolySucc_def]

/-- Center-node linear Lagrange polynomial `ℓ̂_0(s) = 1 - ∑ t, ℓ̂_t(s)`. -/
noncomputable def lagrangePolyZero (s : EuclideanSpace ℝ (Fin p)) : ℝ :=
  1 - ∑ t : Fin p, lagrangePolySucc sHat t s
theorem lagrangePolyZero_def (s : EuclideanSpace ℝ (Fin p)) :
    lagrangePolyZero sHat s = 1 - ∑ t : Fin p, lagrangePolySucc sHat t s := rfl
@[simp, grind =] theorem lagrangePolyZero_zero : lagrangePolyZero sHat 0 = 1 := by
  simp [lagrangePolyZero_def]
/-- Partition of unity `ℓ̂_0(s) + ∑ t, ℓ̂_t(s) = 1`. -/
theorem lagrangePolyZero_add_sum_lagrangePolySucc (s : EuclideanSpace ℝ (Fin p)) :
    lagrangePolyZero sHat s + ∑ t : Fin p, lagrangePolySucc sHat t s = 1 := by
  rw [lagrangePolyZero_def]; ring

/-- Kronecker delta property at interpolation nodes: `ℓ̂_t(sHat t') = δ_{t, t'}`. -/
theorem lagrangePolySucc_node (hW : IsUnit (subspaceStepMatrix sHat)) (t t' : Fin p) :
    lagrangePolySucc sHat t (sHat t') = if t' = t then 1 else 0 := by
  have hdet : IsUnit (subspaceStepMatrix sHat).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  rw [lagrangePolySucc_def, PiLp.inner_apply]
  have hmul : (subspaceStepMatrix sHat * (subspaceStepMatrix sHat)⁻¹) t' t =
      if t' = t then 1 else 0 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
  rw [← hmul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, subspaceStepMatrix_apply, Matrix.col_apply]; ring
@[simp] theorem lagrangePolySucc_self (hW : IsUnit (subspaceStepMatrix sHat)) (t : Fin p) :
    lagrangePolySucc sHat t (sHat t) = 1 := by simp [lagrangePolySucc_node sHat hW t t]
theorem lagrangePolySucc_ne (hW : IsUnit (subspaceStepMatrix sHat)) {t t' : Fin p}
    (hne : t' ≠ t) : lagrangePolySucc sHat t (sHat t') = 0 := by
  simp [lagrangePolySucc_node sHat hW t t', hne]
@[simp] theorem lagrangePolyZero_node (hW : IsUnit (subspaceStepMatrix sHat)) (t' : Fin p) :
    lagrangePolyZero sHat (sHat t') = 0 := by
  rw [lagrangePolyZero_def]; simp_rw [lagrangePolySucc_node sHat hW _ t']; simp

/-- Linear reproduction identity: `∑ t, ℓ̂_t(s) • sHat t = s` whenever `subspaceStepMatrix sHat`
is invertible. -/
theorem sum_lagrangePolySucc_smul_eq (hW : IsUnit (subspaceStepMatrix sHat))
    (s : EuclideanSpace ℝ (Fin p)) : ∑ t : Fin p, lagrangePolySucc sHat t s • sHat t = s := by
  have hdet : IsUnit (subspaceStepMatrix sHat).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hinv := Matrix.nonsing_inv_mul (subspaceStepMatrix sHat) hdet
  ext j; change (∑ t : Fin p, lagrangePolySucc sHat t s • sHat t).ofLp j = s.ofLp j
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    lagrangePolySucc_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.col_apply]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  calc ∑ i : Fin p, ∑ t : Fin p, (subspaceStepMatrix sHat)⁻¹ i t * s i * sHat t j
      = ∑ i : Fin p, s i * ∑ t : Fin p,
          (subspaceStepMatrix sHat)⁻¹ i t * subspaceStepMatrix sHat t j :=
        Finset.sum_congr rfl fun i _ ↦ (by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [subspaceStepMatrix_apply]; ring)
    _ = ∑ i : Fin p, s i * (1 : Matrix (Fin p) (Fin p) ℝ) i j :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Matrix.mul_apply, hinv]
    _ = s j := by simp [Matrix.one_apply]

/-- Affine interpolation identity: for any affine map `s ↦ y₀ + L s`,
`y₀ + L s = ℓ̂_0(s) • y₀ + ∑ t, ℓ̂_t(s) • (y₀ + L (sHat t))`. -/
theorem affine_interp_eq_sum_lagrange {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hW : IsUnit (subspaceStepMatrix sHat)) (y₀ : V) (L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V)
    (s : EuclideanSpace ℝ (Fin p)) : y₀ + L s = lagrangePolyZero sHat s • y₀ +
      ∑ t : Fin p, lagrangePolySucc sHat t s • (y₀ + L (sHat t)) := by
  have hsum : ∑ t : Fin p, lagrangePolySucc sHat t s • (y₀ + L (sHat t)) =
      (∑ t : Fin p, lagrangePolySucc sHat t s) • y₀ +
        L (∑ t : Fin p, lagrangePolySucc sHat t s • sHat t) := by
    simp_rw [smul_add, Finset.sum_add_distrib, Finset.sum_smul, map_sum, map_smul]
  rw [hsum, sum_lagrangePolySucc_smul_eq sHat hW, ← add_assoc, ← add_smul,
    lagrangePolyZero_add_sum_lagrangePolySucc, one_smul]
end LagrangeDefs

/-- Expansion of `gnSubspaceJacobian` action in the Lagrange basis:
`Ĵ_k s = ∑ t, ℓ̂_t(s) • (r (x + Q (sHat t)) - r x)`. -/
theorem gnSubspaceJacobian_apply_eq_sum_lagrange {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {sHat : Fin p → EuclideanSpace ℝ (Fin p)}
    (hW : IsUnit (subspaceStepMatrix sHat)) (s : EuclideanSpace ℝ (Fin p)) :
    (gnSubspaceJacobian r Q x sHat).toEuclideanLin s =
      ∑ t : Fin p, lagrangePolySucc sHat t s • (r (x + Q.toEuclideanLin (sHat t)) - r x) := by
  conv_lhs => rw [← sum_lagrangePolySucc_smul_eq sHat hW s]
  rw [map_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul, ← gnSubspaceJacobian_interp r Q x sHat hW t, add_sub_cancel_left]

/-- Lagrange expansion of the linear residual model:
`r x + Ĵ_k s = ℓ̂_0(s) • r x + ∑ t, ℓ̂_t(s) • r (x + Q (sHat t))`. -/
theorem r_add_gnSubspaceJacobian_eq_sum_lagrange {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {sHat : Fin p → EuclideanSpace ℝ (Fin p)}
    (hW : IsUnit (subspaceStepMatrix sHat)) (s : EuclideanSpace ℝ (Fin p)) :
    r x + (gnSubspaceJacobian r Q x sHat).toEuclideanLin s =
      lagrangePolyZero sHat s • r x +
        ∑ t : Fin p, lagrangePolySucc sHat t s • r (x + Q.toEuclideanLin (sHat t)) := by
  have h := affine_interp_eq_sum_lagrange sHat hW (r x)
    (gnSubspaceJacobian r Q x sHat).toEuclideanLin s
  refine h.trans ?_; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [gnSubspaceJacobian_interp r Q x sHat hW t]

/-- `Λ`-poisedness (`def_lambda_poised`) on the `p`-ball of radius `Δ`: `subspaceStepMatrix sHat`
is invertible and all Lagrange polynomials satisfy `|ℓ̂_t(s)| ≤ Λ` on `{‖s‖ ≤ Δ}`. -/
def IsLambdaPoised {p : ℕ} (sHat : Fin p → EuclideanSpace ℝ (Fin p)) (Δ Λ : ℝ) : Prop :=
  IsUnit (subspaceStepMatrix sHat) ∧ ∀ s : EuclideanSpace ℝ (Fin p), ‖s‖ ≤ Δ →
    |lagrangePolyZero sHat s| ≤ Λ ∧ ∀ t : Fin p, |lagrangePolySucc sHat t s| ≤ Λ
theorem isLambdaPoised_def {p : ℕ} (sHat : Fin p → EuclideanSpace ℝ (Fin p)) (Δ Λ : ℝ) :
    IsLambdaPoised sHat Δ Λ = (IsUnit (subspaceStepMatrix sHat) ∧
      ∀ s : EuclideanSpace ℝ (Fin p), ‖s‖ ≤ Δ →
        |lagrangePolyZero sHat s| ≤ Λ ∧ ∀ t : Fin p, |lagrangePolySucc sHat t s| ≤ Λ) := rfl
@[simp, grind =] theorem isLambdaPoised_iff {p : ℕ} (sHat : Fin p → EuclideanSpace ℝ (Fin p))
    (Δ Λ : ℝ) : IsLambdaPoised sHat Δ Λ ↔ IsUnit (subspaceStepMatrix sHat) ∧
      ∀ s : EuclideanSpace ℝ (Fin p), ‖s‖ ≤ Δ →
        |lagrangePolyZero sHat s| ≤ Λ ∧ ∀ t : Fin p, |lagrangePolySucc sHat t s| ≤ Λ := Iff.rfl
theorem IsLambdaPoised.isUnit {p : ℕ} {sHat : Fin p → EuclideanSpace ℝ (Fin p)} {Δ Λ : ℝ}
    (h : IsLambdaPoised sHat Δ Λ) : IsUnit (subspaceStepMatrix sHat) := h.1
theorem IsLambdaPoised.abs_zero_le {p : ℕ} {sHat : Fin p → EuclideanSpace ℝ (Fin p)} {Δ Λ : ℝ}
    (h : IsLambdaPoised sHat Δ Λ) {s : EuclideanSpace ℝ (Fin p)} (hs : ‖s‖ ≤ Δ) :
    |lagrangePolyZero sHat s| ≤ Λ := (h.2 s hs).1
theorem IsLambdaPoised.abs_succ_le {p : ℕ} {sHat : Fin p → EuclideanSpace ℝ (Fin p)} {Δ Λ : ℝ}
    (h : IsLambdaPoised sHat Δ Λ) {s : EuclideanSpace ℝ (Fin p)} (hs : ‖s‖ ≤ Δ) (t : Fin p) :
    |lagrangePolySucc sHat t s| ≤ Λ := (h.2 s hs).2 t
/-- Since `ℓ̂_0(0) = 1`, `Λ`-poisedness with `0 ≤ Δ` forces `1 ≤ Λ` (`dfbgn.tex` line 1019). -/
theorem one_le_of_isLambdaPoised {p : ℕ} {sHat : Fin p → EuclideanSpace ℝ (Fin p)} {Δ Λ : ℝ}
    (hΔ : 0 ≤ Δ) (h : IsLambdaPoised sHat Δ Λ) : 1 ≤ Λ := by
  simpa using h.abs_zero_le (s := 0) (by simpa using hΔ)

/-- Combined geometric condition (``, ``):
all interpolation points `x + Q (sHat t)` lie in `B(x, Δ) ∩ Y_k` and `sHat` is `Λ`-poised in
`B(0, Δ)`. -/
def IsPoisedInBall {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (sHat : Fin p → EuclideanSpace ℝ (Fin p)) (Δ Λ : ℝ) : Prop :=
  (∀ t : Fin p, ‖Q.toEuclideanLin (sHat t)‖ ≤ Δ) ∧ IsLambdaPoised sHat Δ Λ
theorem isPoisedInBall_def {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (sHat : Fin p → EuclideanSpace ℝ (Fin p)) (Δ Λ : ℝ) : IsPoisedInBall Q sHat Δ Λ =
      ((∀ t : Fin p, ‖Q.toEuclideanLin (sHat t)‖ ≤ Δ) ∧ IsLambdaPoised sHat Δ Λ) := rfl
@[simp, grind =] theorem isPoisedInBall_iff {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (sHat : Fin p → EuclideanSpace ℝ (Fin p)) (Δ Λ : ℝ) : IsPoisedInBall Q sHat Δ Λ ↔
      (∀ t : Fin p, ‖Q.toEuclideanLin (sHat t)‖ ≤ Δ) ∧ IsLambdaPoised sHat Δ Λ := Iff.rfl
end
end LagrangePoisedness

end Papers.arxiv_2102_12016
