module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Olaf Steinbach, Huidong
   Yang, "Robust discretization and solvers for elliptic optimal control problems with energy
   regularization", arXiv:2102.03515, https://arxiv.org/abs/2102.03515. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03515.OptimalControl
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Analysis.ConvexPolyhedronSobolev.BoxRegularity
import Mathlib.Basic.Real.Basic

/-!
# Conforming Galerkin Discretization and Robust Error Estimates

This module formalizes Section 2 (`\section{Discretization}`, lines 241–451) of Langer,
Steinbach, and Yang (`arXiv:2102.03515v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Given a conforming finite element subspace `V_h ⊆ H¹₀(Ω)` (`[CompleteSpace V_h]`), the discrete
optimal state `u_{ρ h} ∈ V_h` solves the Galerkin variational problem
`ρ ∫_Ω ∇u_{ρ h} · ∇v_h + ∫_Ω u_{ρ h} v_h = ∫_Ω uBar v_h` for all `v_h ∈ V_h`
(`\eqref{eqn:distvarform}`). Using Galerkin orthogonality, Céa's energy estimate, the continuous
`H²` regularity and regularization bounds from Section 1, global convex-domain `H²` Dirichlet
coercivity, and global `P₁` nodal Lagrange interpolation error estimates on
`V_h = FiniteElement.p1DirichletSubmodule hmesh` (`S_h^1(Ω_h) ∩ H¹₀(Ω)`), we prove **Theorem 1**
(``) unconditionally on any bounded open convex domain `Ω ⊆ ℝ³`: the coupled
`(ρ, h)` error estimates in `L²(Ω)` (`\eqref{eqn:error}`) and `H¹(Ω)` (`\eqref{eqn:error H1}`),
the optimal scaling `ρ = h²` (`O(h²)` in `L²` and `O(h)` in `H¹`), and the uniform specialization
to orthogonal polyhedral boxes via global Miranda–Talenti–Grisvard `H²` regularity. We also wire
the interior Courant `P₁` nodal hat basis `FiniteElement.p1DirichletNodalHat` directly to the
symmetric positive definite linear system `(ρ K + M) u = f` (`\eqref{eq:linsys}`), and provide an
unconditional non-vacuity witness on the 3D reference tetrahedron.

## Main declarations

* `Papers.arxiv_2102_03515.discreteState`,
  `Papers.arxiv_2102_03515.isGalerkinReactionDiffusion_discreteState`,
  `Papers.arxiv_2102_03515.eq_discreteState_of_isGalerkinReactionDiffusion`, and
  `Papers.arxiv_2102_03515.reactionDiffusionForm_discreteState_eq_continuousState`: the discrete
  Galerkin optimal state `u_{ρ h} ∈ V_h`, its variational characterization, uniqueness, and
  coincidence with `u_ρ` as an `a_ρ`-linear functional on `V_h`.
* `Papers.arxiv_2102_03515.galerkin_orthogonality`,
  `Papers.arxiv_2102_03515.cea_energy_estimate`, and
  `Papers.arxiv_2102_03515.discrete_energy_error_le`: Galerkin orthogonality, Céa's energy
  best-approximation estimate, and the interpolation energy error bound.
* `Papers.arxiv_2102_03515.theorem_one_error_estimates`,
  `Papers.arxiv_2102_03515.theorem_one_optimal_choice`, and
  `Papers.arxiv_2102_03515.theorem_one_polyhedronBox`: unconditional **Theorem 1**
  (``) in `L²(Ω)` and `H¹(Ω)`, its optimal scaling `ρ = h²`, and its uniform
  specialization to orthogonal polyhedral boxes `Ω = ∏_m (a_m, b_m) ⊂ ℝ³`.
* `Papers.arxiv_2102_03515.feStiffnessMatrix`, `Papers.arxiv_2102_03515.feMassMatrix`,
  `Papers.arxiv_2102_03515.feLoadVector`, `Papers.arxiv_2102_03515.feLinearCombination`,
  `Papers.arxiv_2102_03515.isGalerkinSolution_span_iff_matrix_eq`, and
  `Papers.arxiv_2102_03515.p1Dirichlet_linearSystem_equiv`: symmetry and positive
  semidefiniteness/definiteness of `K`, `M`, and `ρ • K + M`, equivalence of the discrete
  variational problem on `span{φ_i}` with `(ρ K + M) u = f`, and wiring of the conforming `P₁`
  Courant nodal hat basis `FiniteElement.p1DirichletNodalHat`.
* `Papers.arxiv_2102_03515.theorem_one_refSimplex3_nonvacuity_witness`: unconditional non-vacuity
  witness for Theorem 1 on the 3D reference tetrahedron `refSimplex 3`.

## Source correspondence

* `\eqref{eqn:distvarform}`, lines 253–259: `discreteState`, `discreteState_mem`,
  `isGalerkinReactionDiffusion_discreteState`, `eq_discreteState_of_isGalerkinReactionDiffusion`,
  `reactionDiffusionForm_discreteState_eq_continuousState`.
* Lines 303–338: `galerkin_orthogonality`, `cea_energy_estimate`.
* `\eqref{eqn:diserror}`, lines 342–349: `discrete_energy_error_le`.
* ``, `\eqref{eqn:error}`, `\eqref{eqn:error H1}`, lines 273–297 & 354–424:
  `theorem_one_error_estimates`, `theorem_one_optimal_choice`, `theorem_one_polyhedronBox`,
  `theorem_one_refSimplex3_nonvacuity_witness`.
* `\eqref{eq:linsys}`, lines 427–448: `feStiffnessMatrix`, `feMassMatrix`, `feLoadVector`,
  `feLinearCombination`, `isSymm_feStiffnessMatrix`, `posSemidef_feStiffnessMatrix`,
  `isSymm_feMassMatrix`, `posSemidef_feMassMatrix`, `posDef_feMassMatrix_of_linearIndependent`,
  `isGalerkinSolution_span_iff_matrix_eq`, `p1Dirichlet_linearSystem_equiv`.

## Formalization Notes

* None in Section 2 (`\section{Discretization}`, lines 241–451).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03515

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix

section InnerHelpers

variable {α E : Type*} [MeasurableSpace α] {ν : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_lp_add_left (f₁ f₂ g : Lp E 2 ν) :
    ∫ x, ⟪(f₁ + f₂) x, g x⟫_ℝ ∂ν =
      (∫ x, ⟪f₁ x, g x⟫_ℝ ∂ν) + ∫ x, ⟪f₂ x, g x⟫_ℝ ∂ν := by
  rw [← integral_add (L2.integrable_inner f₁ g) (L2.integrable_inner f₂ g)]
  refine integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun x hx => ?_)
  simp only [hx, Pi.add_apply, inner_add_left]

private lemma integral_lp_sub_left (f₁ f₂ g : Lp E 2 ν) :
    ∫ x, ⟪(f₁ - f₂) x, g x⟫_ℝ ∂ν =
      (∫ x, ⟪f₁ x, g x⟫_ℝ ∂ν) - ∫ x, ⟪f₂ x, g x⟫_ℝ ∂ν := by
  rw [← integral_sub (L2.integrable_inner f₁ g) (L2.integrable_inner f₂ g)]
  refine integral_congr_ae ((Lp.coeFn_sub f₁ f₂).mono fun x hx => ?_)
  simp only [hx, Pi.sub_apply, inner_sub_left]

private lemma integral_lp_sub_right (f g₁ g₂ : Lp E 2 ν) :
    ∫ x, ⟪f x, (g₁ - g₂) x⟫_ℝ ∂ν =
      (∫ x, ⟪f x, g₁ x⟫_ℝ ∂ν) - ∫ x, ⟪f x, g₂ x⟫_ℝ ∂ν := by
  rw [← integral_sub (L2.integrable_inner f g₁) (L2.integrable_inner f g₂)]
  refine integral_congr_ae ((Lp.coeFn_sub g₁ g₂).mono fun x hx => ?_)
  simp only [hx, Pi.sub_apply, inner_sub_right]

private lemma integral_lp_add_right (f g₁ g₂ : Lp E 2 ν) :
    ∫ x, ⟪f x, (g₁ + g₂) x⟫_ℝ ∂ν =
      (∫ x, ⟪f x, g₁ x⟫_ℝ ∂ν) + ∫ x, ⟪f x, g₂ x⟫_ℝ ∂ν := by
  rw [← integral_add (L2.integrable_inner f g₁) (L2.integrable_inner f g₂)]
  refine integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun x hx => ?_)
  simp only [hx, Pi.add_apply, inner_add_right]

private lemma integral_lp_smul_left (c : ℝ) (f g : Lp E 2 ν) :
    ∫ x, ⟪(c • f) x, g x⟫_ℝ ∂ν = c * ∫ x, ⟪f x, g x⟫_ℝ ∂ν := by
  rw [← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun x hx => ?_)
  simp only [hx, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]

private lemma integral_lp_smul_right (c : ℝ) (f g : Lp E 2 ν) :
    ∫ x, ⟪f x, (c • g) x⟫_ℝ ∂ν = c * ∫ x, ⟪f x, g x⟫_ℝ ∂ν := by
  rw [← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae ((Lp.coeFn_smul c g).mono fun x hx => ?_)
  simp only [hx, Pi.smul_apply, smul_eq_mul, inner_smul_right]

private lemma integral_lp_norm_sq (f : Lp E 2 ν) :
    ‖f‖ ^ 2 = ∫ x, ⟪f x, f x⟫_ℝ ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]

end InnerHelpers

section GeneralMeasure

variable {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ (Fin 3))}

/-! ### Conforming Galerkin Discretization (`\eqref{eqn:distvarform}`) -/

section GalerkinProj

/-- The discrete Galerkin optimal state `u_{ρ h} ∈ V_h` solving `\eqref{eqn:distvarform}` on a
complete conforming subspace `V_h ⊆ H¹₀(Ω)`. -/
def discreteState {ρ : ℝ} (hρ : 0 < ρ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    TauCeti.W1p0 mu Omega 2 :=
  ((isCoercive_reactionDiffusionForm (mu := mu) (Omega := Omega) hρ).galerkinSolution
    V_h (TauCeti.PDE.dirichletForcing uBar) : TauCeti.W1p0 mu Omega 2)

/-- The discrete Galerkin optimal state belongs to the trial subspace `V_h`. -/
theorem discreteState_mem {ρ : ℝ} (hρ : 0 < ρ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    discreteState hρ V_h uBar ∈ V_h :=
  ((isCoercive_reactionDiffusionForm (mu := mu) (Omega := Omega) hρ).galerkinSolution
    V_h (TauCeti.PDE.dirichletForcing uBar)).2

/-- `discreteState hρ V_h uBar` satisfies the discrete Galerkin variational equation
`\eqref{eqn:distvarform}` for all test functions `v_h ∈ V_h`. -/
theorem isGalerkinReactionDiffusion_discreteState {ρ : ℝ} (hρ : 0 < ρ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∀ v_h ∈ V_h,
      reactionDiffusionForm ρ (discreteState hρ V_h uBar) v_h =
        TauCeti.PDE.dirichletForcing uBar v_h := by
  intro v_h hv_h
  exact (isCoercive_reactionDiffusionForm (mu := mu) (Omega := Omega) hρ).apply_galerkinSolution_eq
    V_h (TauCeti.PDE.dirichletForcing uBar) hv_h

/-- Uniqueness of the discrete Galerkin optimal state in `V_h`. -/
theorem eq_discreteState_of_isGalerkinReactionDiffusion {ρ : ℝ} (hρ : 0 < ρ)
    {V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)} [CompleteSpace V_h]
    {uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    {u_h : TauCeti.W1p0 mu Omega 2} (hu_mem : u_h ∈ V_h)
    (hu : ∀ v_h ∈ V_h,
      reactionDiffusionForm ρ u_h v_h = TauCeti.PDE.dirichletForcing uBar v_h) :
    u_h = discreteState hρ V_h uBar :=
  congrArg Subtype.val
    ((isCoercive_reactionDiffusionForm (mu := mu) (Omega := Omega) hρ).eq_galerkinSolution
      V_h (u_W := ⟨u_h, hu_mem⟩) hu)

attribute [irreducible] discreteState

/-- On the conforming subspace `V_h`, the discrete Galerkin state `u_{ρ h}` and the continuous
optimal state `u_ρ` induce the same `a_ρ`-linear functional (`\eqref{eqn:distvarform}` vs
`\eqref{eq:varform}`). -/
theorem reactionDiffusionForm_discreteState_eq_continuousState {ρ : ℝ} (hρ : 0 < ρ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    reactionDiffusionForm ρ (discreteState hρ V_h uBar) v_h =
      reactionDiffusionForm ρ (continuousState hρ uBar) v_h := by
  rw [isGalerkinReactionDiffusion_discreteState hρ V_h uBar v_h hv_h,
    isWeakReactionDiffusion_apply (isWeakReactionDiffusion_continuousState hρ uBar) v_h]

end GalerkinProj

/-! ### Galerkin Orthogonality and Céa's Energy Estimate -/

private theorem reactionDiffusionForm_sub_apply (ρ : ℝ) (u₁ u₂ v : TauCeti.W1p0 mu Omega 2) :
    reactionDiffusionForm ρ (u₁ - u₂) v =
      ρ * ⟪TauCeti.W1p.gradient ((u₁ : TauCeti.W1p mu Omega 2) -
            (u₂ : TauCeti.W1p mu Omega 2)),
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ +
        ⟪TauCeti.W1p.value ((u₁ : TauCeti.W1p mu Omega 2) -
            (u₂ : TauCeti.W1p mu Omega 2)),
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ := by
  rw [reactionDiffusionForm_apply, Submodule.coe_sub]

/-- **Galerkin orthogonality**: the discretization error `u_ρ - u_{ρ h}` is `a_ρ`-orthogonal to
every test function `v_h ∈ V_h`. -/
theorem galerkin_orthogonality {ρ : ℝ} (hρ : 0 < ρ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    ρ * ⟪TauCeti.W1p.gradient ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2)),
        TauCeti.W1p.gradient (v_h : TauCeti.W1p mu Omega 2)⟫_ℝ +
      ⟪TauCeti.W1p.value ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2)),
        TauCeti.W1p.value (v_h : TauCeti.W1p mu Omega 2)⟫_ℝ = 0 := by
  rw [← reactionDiffusionForm_sub_apply,
    DFunLike.congr_fun (map_sub (reactionDiffusionForm ρ)
      (continuousState hρ uBar) (discreteState hρ V_h uBar)) v_h,
    sub_apply,
    isWeakReactionDiffusion_apply (isWeakReactionDiffusion_continuousState hρ uBar) v_h,
    isGalerkinReactionDiffusion_discreteState hρ V_h uBar v_h hv_h,
    sub_self]

private lemma cea_alg {ρ eg ev wg wv : ℝ} (hρ : 0 ≤ ρ)
    (hsq : ρ * eg ^ 2 + ev ^ 2 ≤ ρ * (eg * wg) + ev * wv) :
    ρ * eg ^ 2 + ev ^ 2 ≤ ρ * wg ^ 2 + wv ^ 2 := by
  have h1 : 0 ≤ ρ * (eg - wg) ^ 2 := mul_nonneg hρ (sq_nonneg _)
  have h2 : 0 ≤ (ev - wv) ^ 2 := sq_nonneg _
  nlinarith [show ρ * (eg - wg) ^ 2 = ρ * eg ^ 2 - 2 * (ρ * (eg * wg)) + ρ * wg ^ 2 by ring,
    show (ev - wv) ^ 2 = ev ^ 2 - 2 * (ev * wv) + wv ^ 2 by ring]

private lemma cea_abstract_inner {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (eg wg dg : E₁) (ev wv dv : E₂)
    (heg : eg = wg - dg) (hev : ev = wv - dv)
    (horth : ρ * ⟪eg, dg⟫_ℝ + ⟪ev, dv⟫_ℝ = 0) :
    ρ * ‖eg‖ ^ 2 + ‖ev‖ ^ 2 ≤ ρ * ‖wg‖ ^ 2 + ‖wv‖ ^ 2 := by
  have h1 : ‖eg‖ ^ 2 = ⟪eg, wg⟫_ℝ - ⟪eg, dg⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, heg, inner_sub_right (𝕜 := ℝ)]
  have h2 : ‖ev‖ ^ 2 = ⟪ev, wv⟫_ℝ - ⟪ev, dv⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hev, inner_sub_right (𝕜 := ℝ)]
  have hform_eq : ρ * ‖eg‖ ^ 2 + ‖ev‖ ^ 2 = ρ * ⟪eg, wg⟫_ℝ + ⟪ev, wv⟫_ℝ := by
    rw [h1, h2]
    linarith
  have hform_le : ρ * ⟪eg, wg⟫_ℝ + ⟪ev, wv⟫_ℝ ≤ ρ * (‖eg‖ * ‖wg‖) + ‖ev‖ * ‖wv‖ :=
    add_le_add
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hρ)
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  exact cea_alg hρ (hform_eq.trans_le hform_le)

private lemma w1p_value_sub_eq (x y : TauCeti.W1p mu Omega 2) :
    TauCeti.W1p.value (x - y) = TauCeti.W1p.value x - TauCeti.W1p.value y :=
  Lp.ext_iff.mpr ((TauCeti.W1p.value_sub_ae x y).trans
    (Lp.coeFn_sub (TauCeti.W1p.value x) (TauCeti.W1p.value y)).symm)

private lemma cea_energy_step {ρ : ℝ} (hρ : 0 ≤ ρ)
    (u u_h v_h : TauCeti.W1p0 mu Omega 2)
    (horth :
      ρ * ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p mu Omega 2) - (u_h : TauCeti.W1p mu Omega 2)),
          TauCeti.W1p.gradient ((u_h - v_h : TauCeti.W1p0 mu Omega 2) :
            TauCeti.W1p mu Omega 2)⟫_ℝ +
        ⟪TauCeti.W1p.value ((u : TauCeti.W1p mu Omega 2) - (u_h : TauCeti.W1p mu Omega 2)),
          TauCeti.W1p.value ((u_h - v_h : TauCeti.W1p0 mu Omega 2) :
            TauCeti.W1p mu Omega 2)⟫_ℝ = 0) :
    ρ * ‖TauCeti.W1p.gradient ((u : TauCeti.W1p mu Omega 2) -
          (u_h : TauCeti.W1p mu Omega 2))‖ ^ 2 +
      ‖TauCeti.W1p.value ((u : TauCeti.W1p mu Omega 2) -
          (u_h : TauCeti.W1p mu Omega 2))‖ ^ 2 ≤
    ρ * ‖TauCeti.W1p.gradient ((u : TauCeti.W1p mu Omega 2) -
          (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 +
      ‖TauCeti.W1p.value ((u : TauCeti.W1p mu Omega 2) -
          (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 := by
  have he_eq : (u : TauCeti.W1p mu Omega 2) - (u_h : TauCeti.W1p mu Omega 2) =
      ((u : TauCeti.W1p mu Omega 2) - (v_h : TauCeti.W1p mu Omega 2)) -
        ((u_h - v_h : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) := by
    rw [Submodule.coe_sub]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  have hgrad :
      TauCeti.W1p.gradient ((u : TauCeti.W1p mu Omega 2) - (u_h : TauCeti.W1p mu Omega 2)) =
      TauCeti.W1p.gradient ((u : TauCeti.W1p mu Omega 2) - (v_h : TauCeti.W1p mu Omega 2)) -
        TauCeti.W1p.gradient ((u_h - v_h : TauCeti.W1p0 mu Omega 2) :
          TauCeti.W1p mu Omega 2) := by
    rw [he_eq, TauCeti.W1p.gradient_sub]
  have hval :
      TauCeti.W1p.value ((u : TauCeti.W1p mu Omega 2) - (u_h : TauCeti.W1p mu Omega 2)) =
      TauCeti.W1p.value ((u : TauCeti.W1p mu Omega 2) - (v_h : TauCeti.W1p mu Omega 2)) -
        TauCeti.W1p.value ((u_h - v_h : TauCeti.W1p0 mu Omega 2) :
          TauCeti.W1p mu Omega 2) := by
    rw [he_eq, w1p_value_sub_eq]
  exact cea_abstract_inner hρ _ _ _ _ _ _ hgrad hval horth

/-- **Céa's energy estimate**: `u_{ρ h}` minimizes the parameter-dependent energy norm
`ρ ‖∇(u_ρ - v_h)‖² + ‖u_ρ - v_h‖²` over all `v_h ∈ V_h`. -/
theorem cea_energy_estimate {ρ : ℝ} (hρ : 0 < ρ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    ρ * ‖TauCeti.W1p.gradient ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2))‖ ^ 2 +
      ‖TauCeti.W1p.value ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2))‖ ^ 2 ≤
    ρ * ‖TauCeti.W1p.gradient ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 +
      ‖TauCeti.W1p.value ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 := by
  have hz_mem : discreteState hρ V_h uBar - v_h ∈ V_h := by
    rw [sub_eq_add_neg]
    exact V_h.add_mem (discreteState_mem hρ V_h uBar) (V_h.neg_mem hv_h)
  exact cea_energy_step hρ.le (continuousState hρ uBar) (discreteState hρ V_h uBar) v_h
    (galerkin_orthogonality hρ V_h uBar hz_mem)

/-- **Discretization energy error estimate** (`\eqref{eqn:diserror}`): inserting an interpolant
`v_h ∈ V_h` with `O(h)` gradient and `O(h²)` value bounds yields
`ρ ‖∇(u_ρ - u_{ρ h})‖² + ‖u_ρ - u_{ρ h}‖² ≤ (c₁ ρ + c₂ h²) h² H2_sq`. -/
theorem discrete_energy_error_le {ρ h c₁ c₂ H2_sq : ℝ} (hρ : 0 < ρ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h)
    (hgrad_interp :
      ‖TauCeti.W1p.gradient ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
        (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 ≤ c₁ * h ^ 2 * H2_sq)
    (hval_interp :
      ‖TauCeti.W1p.value ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
        (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 ≤ c₂ * h ^ 4 * H2_sq) :
    ρ * ‖TauCeti.W1p.gradient ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2))‖ ^ 2 +
      ‖TauCeti.W1p.value ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2))‖ ^ 2 ≤
    (c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * H2_sq := by
  have hcea := cea_energy_estimate hρ V_h uBar hv_h
  have h1 := mul_le_mul_of_nonneg_left hgrad_interp hρ.le
  calc ρ * ‖TauCeti.W1p.gradient ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
            (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2))‖ ^ 2 +
        ‖TauCeti.W1p.value ((continuousState hρ uBar : TauCeti.W1p mu Omega 2) -
            (discreteState hρ V_h uBar : TauCeti.W1p mu Omega 2))‖ ^ 2
      ≤ ρ * (c₁ * h ^ 2 * H2_sq) + c₂ * h ^ 4 * H2_sq := by linarith
    _ = (c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * H2_sq := by ring

/-! ### Theorem 1 (``) and Optimal Choice `ρ = h²` -/

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y - z‖ ^ 2) := by
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
  have hsq : ‖x - z‖ ^ 2 ≤ (‖x - y‖ + ‖y - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]

private lemma thm1_l2_alg {ρ h c₁ c₂ c₃ u2 eg2 ev2 reg2 : ℝ} (hρ : 0 < ρ)
    (heg2 : 0 ≤ eg2)
    (henergy : ρ * eg2 + ev2 ≤ (c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * (9 * c₃ * u2))
    (hreg : reg2 ≤ 9 * ρ ^ 2 * u2) :
    2 * (ev2 + reg2) ≤
      (18 * c₂ * c₃ * h ^ 4 + 18 * c₁ * c₃ * ρ * h ^ 2 + 18 * ρ ^ 2) * u2 := by
  have hnonneg : 0 ≤ ρ * eg2 := mul_nonneg hρ.le heg2
  calc 2 * (ev2 + reg2)
      ≤ 2 * ((c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * (9 * c₃ * u2) + 9 * ρ ^ 2 * u2) := by linarith
    _ = (18 * c₂ * c₃ * h ^ 4 + 18 * c₁ * c₃ * ρ * h ^ 2 + 18 * ρ ^ 2) * u2 := by ring

private lemma thm1_h1_alg {ρ h c₁ c₂ c₃ u2 eg2 ev2 reg2 : ℝ} (hρ : 0 < ρ)
    (hev2 : 0 ≤ ev2)
    (henergy : ρ * eg2 + ev2 ≤ (c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * (9 * c₃ * u2))
    (hreg : reg2 ≤ 9 * ρ * u2) :
    2 * (eg2 + reg2) ≤
      (18 * c₂ * c₃ * h ^ 4 * ρ⁻¹ + 18 * c₁ * c₃ * h ^ 2 + 18 * ρ) * u2 := by
  have hrho_le : ρ * eg2 ≤ (c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * (9 * c₃ * u2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hrho_le (inv_nonneg.mpr hρ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul, mul_comm] at hmul
  calc 2 * (eg2 + reg2)
      ≤ 2 * ((c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * (9 * c₃ * u2) * ρ⁻¹ + 9 * ρ * u2) := by linarith
    _ = (18 * c₂ * c₃ * h ^ 4 * ρ⁻¹ + 18 * c₁ * c₃ * h ^ 2 + 18 * ρ) * u2 := by
        field_simp [hρ.ne']
        ring

private lemma theorem_one_error_estimates_aux {ρ h c₁ c₂ c₃ : ℝ} (hρ : 0 < ρ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2)
    (W_ρ : TauCeti.Wkp mu Omega 2 2)
    (hcoer_H2 : ‖TauCeti.Wkp.iteratedGradient 1 W_ρ‖ ^ 2 ≤
      c₃ * (1 / ρ ^ 2) *
        ‖TauCeti.Wkp.value 2 uBar -
          TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2)‖ ^ 2)
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h)
    (hgrad_interp :
      ‖TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) - (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 ≤
        c₁ * h ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 W_ρ‖ ^ 2)
    (hval_interp :
      ‖TauCeti.W1p.value ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) - (v_h : TauCeti.W1p mu Omega 2))‖ ^ 2 ≤
        c₂ * h ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 W_ρ‖ ^ 2) :
    ‖TauCeti.W1p.value (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2) - TauCeti.Wkp.value 2 uBar‖ ^ 2 ≤
      (18 * c₂ * c₃ * h ^ 4 + 18 * c₁ * c₃ * ρ * h ^ 2 + 18 * ρ ^ 2) * ‖uBar‖ ^ 2 ∧
    ‖TauCeti.W1p.gradient ((discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2) - TauCeti.Wkp.firstOrder 1 uBar)‖ ^ 2 ≤
      (18 * c₂ * c₃ * h ^ 4 * ρ⁻¹ + 18 * c₁ * c₃ * h ^ 2 + 18 * ρ) * ‖uBar‖ ^ 2 := by
  have hreg_l2 : ‖TauCeti.Wkp.value 2 uBar -
      TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2)‖ ^ 2 ≤
      9 * ρ ^ 2 * ‖uBar‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_continuousState_le_wkp hρ uBar huBar0) 2).trans_eq (by ring)
  have hreg_h1 : ‖TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2) -
      TauCeti.Wkp.firstOrder 1 uBar)‖ ^ 2 ≤ 9 * ρ * ‖uBar‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_sub_continuousState_le_wkp hρ uBar huBar0) 2
    have hsq : (3 * Real.sqrt ρ * ‖uBar‖) ^ 2 = 9 * ρ * ‖uBar‖ ^ 2 := by
      calc (3 * Real.sqrt ρ * ‖uBar‖) ^ 2
          = 9 * (Real.sqrt ρ) ^ 2 * ‖uBar‖ ^ 2 := by ring
        _ = 9 * ρ * ‖uBar‖ ^ 2 := by rw [Real.sq_sqrt hρ.le]
    exact h1.trans_eq hsq
  have hhess_le : ‖TauCeti.Wkp.iteratedGradient 1 W_ρ‖ ^ 2 ≤ 9 * c₃ * ‖uBar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hreg_l2
      (mul_nonneg hc₃ (by positivity : 0 ≤ 1 / ρ ^ 2))
    have hcancel : c₃ * (1 / ρ ^ 2) * (9 * ρ ^ 2 * ‖uBar‖ ^ 2) = 9 * c₃ * ‖uBar‖ ^ 2 := by
      field_simp [hρ.ne']
    exact hcoer_H2.trans (hmul.trans_eq hcancel)
  have henergy_le :
      ρ * ‖TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p mu Omega 2) -
            (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p mu Omega 2))‖ ^ 2 +
        ‖TauCeti.W1p.value ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p mu Omega 2) -
            (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p mu Omega 2))‖ ^ 2 ≤
      (c₁ * ρ + c₂ * h ^ 2) * h ^ 2 * (9 * c₃ * ‖uBar‖ ^ 2) :=
    (discrete_energy_error_le hρ V_h (TauCeti.Wkp.value 2 uBar) hv_h
      hgrad_interp hval_interp).trans
      (mul_le_mul_of_nonneg_left hhess_le (by positivity))
  refine ⟨?_, ?_⟩
  · have htri := norm_sub_sq_le_two_mul_add
      (TauCeti.W1p.value (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2))
      (TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2))
      (TauCeti.Wkp.value 2 uBar)
    have hrev1 : ‖TauCeti.W1p.value (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) -
        TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2)‖ ^ 2 =
        ‖TauCeti.W1p.value ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2))‖ ^ 2 := by
      rw [← TauCeti.W1p.valueL_apply (u := _ - _), map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, norm_sub_rev]
    have hrev2 : ‖TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) -
        TauCeti.Wkp.value 2 uBar‖ ^ 2 =
        ‖TauCeti.Wkp.value 2 uBar -
          TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2)‖ ^ 2 := by
      rw [norm_sub_rev]
    rw [hrev1, hrev2] at htri
    exact htri.trans (thm1_l2_alg hρ (sq_nonneg _) henergy_le hreg_l2)
  · have htri := norm_sub_sq_le_two_mul_add
      (TauCeti.W1p.gradient (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2))
      (TauCeti.W1p.gradient (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
        TauCeti.W1p mu Omega 2))
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar))
    have hgs1 : TauCeti.W1p.gradient ((discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) -
        TauCeti.Wkp.firstOrder 1 uBar) =
        TauCeti.W1p.gradient (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2) -
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) :=
      TauCeti.W1p.gradient_sub _ _
    have hgs2 : ‖TauCeti.W1p.gradient (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) -
        TauCeti.W1p.gradient (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2)‖ ^ 2 =
        ‖TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2) -
          (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2))‖ ^ 2 := by
      rw [TauCeti.W1p.gradient_sub, norm_sub_rev]
    have hgs3 : TauCeti.W1p.gradient (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) -
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) =
        TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2) -
          TauCeti.Wkp.firstOrder 1 uBar) :=
      (TauCeti.W1p.gradient_sub _ _).symm
    rw [← hgs1, hgs2, hgs3] at htri
    exact htri.trans (thm1_h1_alg hρ (sq_nonneg _) henergy_le hreg_h1)

private lemma norm_le_sqrt_mul_of_sq_le {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsq : x ^ 2 ≤ A * B ^ 2) :
    x ≤ Real.sqrt A * B := by
  have hrhs : 0 ≤ Real.sqrt A * B := mul_nonneg (Real.sqrt_nonneg A) hB
  nlinarith [Real.sq_sqrt hA, show (Real.sqrt A * B) ^ 2 = Real.sqrt A ^ 2 * B ^ 2 by ring]

end GeneralMeasure

section TheoremOne


private lemma l2_inner_smul_sub {Omega : Opens (EuclideanSpace ℝ (Fin 3))} (c : ℝ)
    (u w z : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    ⟪c • (u - w), z⟫_ℝ = c * (⟪u, z⟫_ℝ - ⟪w, z⟫_ℝ) := by
  rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left]

private lemma isWeakSolutionDirichlet_continuousState
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {ρ : ℝ} (hρ : 0 < ρ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ => 1) 0 0
      (ρ⁻¹ • (u₀ - TauCeti.W1p.value (continuousState hρ u₀ :
        TauCeti.W1p volume Omega 2)))
      (continuousState hρ u₀) := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]
  intro v
  have hvar := isWeakReactionDiffusion_apply (isWeakReactionDiffusion_continuousState hρ u₀) v
  rw [reactionDiffusionForm_apply, TauCeti.PDE.dirichletForcing_apply] at hvar
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
  refine Eq.trans ?_
    (TauCeti.PDE.dirichletForcing_apply_eq_setIntegral (mu := volume) (Omega := Omega) _ v)
  rw [TauCeti.PDE.dirichletForcing_apply (mu := volume) (Omega := Omega) _ v,
    l2_inner_smul_sub, eq_inv_mul_iff_mul_eq₀ hρ.ne']
  linarith

private lemma p1_interp_of_wkp_lift
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {σ Q C_interp : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2)
    (hW : TauCeti.Wkp.lowerOrder 1 W = (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2))
    (hEst : ∀ (W' : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2),
      TauCeti.Wkp.lowerOrder 1 W' ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 →
      ∃ v_h ∈ FiniteElement.p1DirichletSubmodule hmesh,
        ‖TauCeti.Wkp.value 2 W' -
            TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
          C_interp * (FiniteElement.simplexMeshDiam mesh) ^ 4 *
            ‖TauCeti.Wkp.iteratedGradient 1 W'‖ ^ 2 ∧
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W') -
            TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
          C_interp * (FiniteElement.simplexMeshDiam mesh) ^ 2 *
            ‖TauCeti.Wkp.iteratedGradient 1 W'‖ ^ 2) :
    ∃ v_h ∈ FiniteElement.p1DirichletSubmodule hmesh,
      ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
          (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2))‖ ^ 2 ≤
        C_interp * (FiniteElement.simplexMeshDiam mesh) ^ 2 *
          ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ∧
      ‖TauCeti.W1p.value ((u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
          (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2))‖ ^ 2 ≤
        C_interp * (FiniteElement.simplexMeshDiam mesh) ^ 4 *
          ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 := by
  have hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 := by
    rw [hW]
    exact u.2
  obtain ⟨v_h, hv_mem, hval, hgrad⟩ := hEst W hW0
  have h1 : TauCeti.Wkp.firstOrder 1 W = (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :=
    (TauCeti.Wkp.firstOrder_one W).trans hW
  have h2 : TauCeti.Wkp.value 2 W =
      TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :=
    (TauCeti.Wkp.value_firstOrder 1 W).symm.trans (congrArg TauCeti.W1p.value h1)
  refine ⟨v_h, hv_mem, ?_, ?_⟩
  · have hgrad' :
        ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
            (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2))‖ ^ 2 =
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
            TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 := by
      congr 2
      exact (TauCeti.W1p.gradient_sub _ _).trans
        (congrArg (· - _) (congrArg TauCeti.W1p.gradient h1.symm))
    exact hgrad'.trans_le hgrad
  · have hval' :
        ‖TauCeti.W1p.value ((u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
            (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2))‖ ^ 2 =
          ‖TauCeti.Wkp.value 2 W -
            TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 := by
      congr 2
      exact (w1p_value_sub_eq _ _).trans (congrArg (· - _) h2.symm)
    exact hval'.trans_le hval

private lemma exists_wkp_lift_of_hcoer
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {c₃ ρ : ℝ} (hρ : 0 < ρ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (hcoer : ∀ (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
        (u : TauCeti.W1p0 volume Omega 2),
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u →
      ∃ W : TauCeti.Wkp volume Omega 2 2,
        TauCeti.Wkp.lowerOrder 1 W = (u : TauCeti.W1p volume Omega 2) ∧
        ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ≤ c₃ * ‖f‖ ^ 2) :
    ∃ W_ρ : TauCeti.Wkp volume Omega 2 2,
      TauCeti.Wkp.lowerOrder 1 W_ρ =
        (continuousState hρ u₀ : TauCeti.W1p volume Omega 2) ∧
      ‖TauCeti.Wkp.iteratedGradient 1 W_ρ‖ ^ 2 ≤
        c₃ * (1 / ρ ^ 2) *
          ‖u₀ - TauCeti.W1p.value (continuousState hρ u₀ : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
  let f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ρ⁻¹ • (u₀ - TauCeti.W1p.value (continuousState hρ u₀ : TauCeti.W1p volume Omega 2))
  have hsol := isWeakSolutionDirichlet_continuousState (Omega := Omega) hρ u₀
  obtain ⟨W_ρ, hW_ρ, hhess⟩ := hcoer f (continuousState hρ u₀) hsol
  refine ⟨W_ρ, hW_ρ, ?_⟩
  have hfnorm : ‖f‖ ^ 2 = (1 / ρ ^ 2) *
      ‖u₀ - TauCeti.W1p.value (continuousState hρ u₀ : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
    ring
  rw [mul_assoc, ← hfnorm]
  exact hhess

/-- **Theorem 1** (``, `\eqref{eqn:error}` and `\eqref{eqn:error H1}`): on any
bounded open convex domain `Ω ⊆ ℝ³` and any `(σ, Q)`-conforming shape-regular face-to-face
simplicial mesh with conforming `P₁` Dirichlet finite element space
`V_h = FiniteElement.p1DirichletSubmodule hmesh` (`S_h^1(Ω_h) ∩ H¹₀(Ω)`), for every target
`uBar ∈ H¹₀(Ω) ∩ H²(Ω)` and every `ρ > 0`, the discrete optimal state `u_{ρ h} ∈ V_h` satisfies
the coupled `(ρ, h)` error estimates in `L²(Ω)` and `H¹(Ω)` unconditionally. -/
theorem theorem_one_error_estimates {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (σ : ℝ) :
    ∃ C₀ C₁ C₂ C₃ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {Q : ℝ}
        (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q),
        FiniteElement.IsFaceToFaceMesh mesh →
        ∀ {ρ : ℝ} (hρ : 0 < ρ) (uBar : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2),
        TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ⟩ 2 →
        let h := FiniteElement.simplexMeshDiam mesh
        let V_h := FiniteElement.p1DirichletSubmodule hmesh
        ‖TauCeti.W1p.value (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) - TauCeti.Wkp.value 2 uBar‖ ^ 2 ≤
          (C₀ * h ^ 4 + C₁ * ρ * h ^ 2 + C₂ * ρ ^ 2) * ‖uBar‖ ^ 2 ∧
        ‖TauCeti.W1p.gradient ((discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) - TauCeti.Wkp.firstOrder 1 uBar)‖ ^ 2 ≤
          (C₀ * h ^ 4 * ρ⁻¹ + C₁ * h ^ 2 + C₃ * ρ) * ‖uBar‖ ^ 2 := by
  obtain ⟨c₃, hc₃_pos, hcoer⟩ :=
    FiniteElement.exists_wkp_two_hessian_le_of_convex (Ω := ⟨Ω, hΩ⟩) hbdd hconv
  obtain ⟨C_interp, hC_pos, hinterp⟩ := FiniteElement.exists_p1_lagrangeInterp_error_bounds_convex σ
  refine ⟨18 * C_interp * c₃, 18 * C_interp * c₃, 18, 18,
    by positivity, by positivity, by norm_num, by norm_num, ?_⟩
  intro mesh Q hmesh hface ρ hρ uBar huBar0
  obtain ⟨W_ρ, hW_ρ, hcoer_H2⟩ :=
    exists_wkp_lift_of_hcoer (Omega := ⟨Ω, hΩ⟩) hρ (TauCeti.Wkp.value 2 uBar) hcoer
  obtain ⟨v_h, hv_mem, hgrad_interp, hval_interp⟩ :=
    p1_interp_of_wkp_lift hmesh (continuousState hρ (TauCeti.Wkp.value 2 uBar)) W_ρ hW_ρ
      (hinterp hmesh hface hconv)
  exact theorem_one_error_estimates_aux hρ hC_pos.le hC_pos.le hc₃_pos.le
    (FiniteElement.p1DirichletSubmodule hmesh) uBar huBar0 W_ρ hcoer_H2 hv_mem
    hgrad_interp hval_interp

/-- **Optimal regularization choice `ρ = h²`** in Theorem 1: on any bounded open convex domain
`Ω ⊆ ℝ³`, choosing `ρ = h²` (`h = simplexMeshDiam mesh > 0` unconditionally from `hmesh`) yields
`‖u_{ρ h} - uBar‖_{L²(Ω)} ≤ c h² ‖uBar‖_{H²(Ω)}` and
`‖∇(u_{ρ h} - uBar)‖_{L²(Ω)} ≤ c_tilde h ‖uBar‖_{H²(Ω)}` for all conforming `P₁` meshes and
`uBar ∈ H¹₀(Ω) ∩ H²(Ω)`. -/
theorem theorem_one_optimal_choice {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (σ : ℝ) :
    ∃ c c_tilde : ℝ, 0 < c ∧ 0 < c_tilde ∧
      ∀ {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {Q : ℝ}
        (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q),
        FiniteElement.IsFaceToFaceMesh mesh →
        ∀ (uBar : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2),
        TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ⟩ 2 →
        let h := FiniteElement.simplexMeshDiam mesh
        let V_h := FiniteElement.p1DirichletSubmodule hmesh
        ‖TauCeti.W1p.value (discreteState (sq_pos_of_pos hmesh.simplexMeshDiam_pos) V_h
            (TauCeti.Wkp.value 2 uBar) : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) -
          TauCeti.Wkp.value 2 uBar‖ ≤
          c * h ^ 2 * ‖uBar‖ ∧
        ‖TauCeti.W1p.gradient ((discreteState (sq_pos_of_pos hmesh.simplexMeshDiam_pos) V_h
            (TauCeti.Wkp.value 2 uBar) : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) -
          TauCeti.Wkp.firstOrder 1 uBar)‖ ≤
          c_tilde * h * ‖uBar‖ := by
  obtain ⟨C₀, C₁, C₂, C₃, hC₀, hC₁, hC₂, hC₃, hEst⟩ :=
    theorem_one_error_estimates hΩ hbdd hconv σ
  refine ⟨Real.sqrt (C₀ + C₁ + C₂), Real.sqrt (C₀ + C₁ + C₃),
    Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro mesh Q hmesh hface uBar huBar0
  have hh : 0 < FiniteElement.simplexMeshDiam mesh := hmesh.simplexMeshDiam_pos
  obtain ⟨hl2, hh1⟩ := hEst hmesh hface (sq_pos_of_pos hh) uBar huBar0
  refine ⟨?_, ?_⟩
  · have hl2' :
        ‖TauCeti.W1p.value (discreteState (sq_pos_of_pos hh)
            (FiniteElement.p1DirichletSubmodule hmesh) (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) - TauCeti.Wkp.value 2 uBar‖ ^ 2 ≤
        (C₀ + C₁ + C₂) * (FiniteElement.simplexMeshDiam mesh ^ 2 * ‖uBar‖) ^ 2 :=
      hl2.trans_eq (by ring)
    exact (norm_le_sqrt_mul_of_sq_le (by positivity) (by positivity) hl2').trans_eq (by ring)
  · have hh1' :
        ‖TauCeti.W1p.gradient ((discreteState (sq_pos_of_pos hh)
            (FiniteElement.p1DirichletSubmodule hmesh) (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) - TauCeti.Wkp.firstOrder 1 uBar)‖ ^ 2 ≤
        (C₀ + C₁ + C₃) * (FiniteElement.simplexMeshDiam mesh * ‖uBar‖) ^ 2 :=
      hh1.trans_eq (by field_simp [hh.ne'])
    exact (norm_le_sqrt_mul_of_sq_le (by positivity) (by positivity) hh1').trans_eq (by ring)

end TheoremOne

/-! ### Unconditional Specialization of Theorem 1 to Orthogonal Polyhedral Boxes -/

section PolyhedronBox


private lemma convex_polyhedronBox (a b : Fin 3 → ℝ) :
    Convex ℝ (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin 3))) := by
  have heq : (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin 3))) =
      ⋂ m : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) m) ⁻¹' Set.Ioo (a m) (b m) := by
    ext x
    simp
  rw [heq]
  exact convex_iInter fun m =>
    (convex_Ioo (a m) (b m)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap

private lemma exists_wkp_lift_continuousState_polyhedronBox
    {a b : Fin 3 → ℝ} (hab : ∀ m : Fin 3, a m < b m) {ρ : ℝ} (hρ : 0 < ρ)
    (u₀ : Lp ℝ 2 (volume.restrict
      (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃ W_ρ : TauCeti.Wkp volume (TauCeti.polyhedronBox a b) 2 2,
      TauCeti.Wkp.lowerOrder 1 W_ρ =
        (continuousState hρ u₀ : TauCeti.W1p volume (TauCeti.polyhedronBox a b) 2) ∧
      ‖TauCeti.Wkp.iteratedGradient 1 W_ρ‖ ^ 2 ≤
        1 * (1 / ρ ^ 2) *
          ‖u₀ - TauCeti.W1p.value (continuousState hρ u₀ :
            TauCeti.W1p volume (TauCeti.polyhedronBox a b) 2)‖ ^ 2 := by
  have hsol := isWeakSolutionDirichlet_continuousState (Omega := TauCeti.polyhedronBox a b) hρ u₀
  obtain ⟨W_ρ, hW_ρ, -⟩ :=
    TauCeti.PDE.existsUnique_wkp_two_of_isWeakSolutionDirichlet_polyhedronBox hab hsol
  obtain ⟨-, -, hhess_le⟩ :=
    TauCeti.PDE.neg_trace_iteratedGradient_ae_eq_and_setIntegral_sq_polyhedronBox hab hsol
      W_ρ hW_ρ
  refine ⟨W_ρ, hW_ρ, ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hhess_le 2
  have hfnorm : ‖ρ⁻¹ • (u₀ - TauCeti.W1p.value (continuousState hρ u₀ :
        TauCeti.W1p volume (TauCeti.polyhedronBox a b) 2))‖ ^ 2 =
      1 * (1 / ρ ^ 2) *
        ‖u₀ - TauCeti.W1p.value (continuousState hρ u₀ :
          TauCeti.W1p volume (TauCeti.polyhedronBox a b) 2)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
    ring
  exact hsq.trans_eq hfnorm

/-- **Uniform unconditional specialization of Theorem 1 to orthogonal polyhedral boxes**: for any
shape-regularity constant `σ`, there exist constants `C₀, C₁ > 0` depending only on `σ` (uniform
over all boxes `Ω = ∏_{m=1}^3 (a_m, b_m) ⊂ ℝ³` with `a_m < b_m`) such that with `C₂ = C₃ = 18`
every conforming face-to-face `P₁` finite element space `V_h = FiniteElement.p1DirichletSubmodule`
satisfies the Theorem 1 bounds unconditionally via global Miranda–Talenti–Grisvard regularity
(`c₃ = 1`). -/
theorem theorem_one_polyhedronBox (σ : ℝ) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      let C₂ : ℝ := 18
      let C₃ : ℝ := 18
      ∀ {a b : Fin 3 → ℝ}, (∀ m : Fin 3, a m < b m) →
        ∀ {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {Q : ℝ}
          (hmesh : FiniteElement.IsConformingMesh
            (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin 3))) mesh σ Q),
          FiniteElement.IsFaceToFaceMesh mesh →
          ∀ {ρ : ℝ} (hρ : 0 < ρ)
            (uBar : TauCeti.Wkp volume (TauCeti.polyhedronBox a b) 2 2),
          TauCeti.Wkp.lowerOrder 1 uBar ∈
            TauCeti.w1p0Submodule volume (TauCeti.polyhedronBox a b) 2 →
          let h := FiniteElement.simplexMeshDiam mesh
          let V_h := FiniteElement.p1DirichletSubmodule hmesh
          ‖TauCeti.W1p.value (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p volume (TauCeti.polyhedronBox a b) 2) -
            TauCeti.Wkp.value 2 uBar‖ ^ 2 ≤
            (C₀ * h ^ 4 + C₁ * ρ * h ^ 2 + C₂ * ρ ^ 2) * ‖uBar‖ ^ 2 ∧
          ‖TauCeti.W1p.gradient ((discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p volume (TauCeti.polyhedronBox a b) 2) -
            TauCeti.Wkp.firstOrder 1 uBar)‖ ^ 2 ≤
            (C₀ * h ^ 4 * ρ⁻¹ + C₁ * h ^ 2 + C₃ * ρ) * ‖uBar‖ ^ 2 := by
  obtain ⟨C_interp, hC_pos, hinterp⟩ := FiniteElement.exists_p1_lagrangeInterp_error_bounds_convex σ
  refine ⟨18 * C_interp, 18 * C_interp, by positivity, by positivity, ?_⟩
  dsimp only
  intro a b hab mesh Q hmesh hface ρ hρ uBar huBar0
  obtain ⟨W_ρ, hW_ρ, hcoer_H2⟩ :=
    exists_wkp_lift_continuousState_polyhedronBox hab hρ (TauCeti.Wkp.value 2 uBar)
  obtain ⟨v_h, hv_mem, hgrad_interp, hval_interp⟩ :=
    p1_interp_of_wkp_lift hmesh (continuousState hρ (TauCeti.Wkp.value 2 uBar)) W_ρ hW_ρ
      (hinterp hmesh hface (convex_polyhedronBox a b))
  obtain ⟨hl2, hh1⟩ := theorem_one_error_estimates_aux hρ hC_pos.le hC_pos.le zero_le_one
    (FiniteElement.p1DirichletSubmodule hmesh) uBar huBar0 W_ρ hcoer_H2 hv_mem
    hgrad_interp hval_interp
  exact ⟨hl2.trans_eq (by ring), hh1.trans_eq (by ring)⟩

end PolyhedronBox

/-! ### Finite Element Stiffness/Mass Matrices and Linear System (`\eqref{eq:linsys}`) -/

section LinearSystem

variable {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ (Fin 3))}

/-- The finite element stiffness matrix `K_{ij} = ∫_Ω ∇φ_j · ∇φ_i` (line 439 of
`arXiv:2102.03515`). -/
@[expose] def feStiffnessMatrix {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => dirichletInner (φ j) (φ i)

@[simp]
theorem feStiffnessMatrix_apply {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) (i j : Fin N) :
    feStiffnessMatrix φ i j = dirichletInner (φ j) (φ i) :=
  rfl

/-- The finite element mass matrix `M_{ij} = ∫_Ω φ_j φ_i` (line 440 of `arXiv:2102.03515`). -/
@[expose] def feMassMatrix {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    ⟪TauCeti.W1p.value (φ j : TauCeti.W1p mu Omega 2),
      TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ

@[simp]
theorem feMassMatrix_apply {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) (i j : Fin N) :
    feMassMatrix φ i j =
      ⟪TauCeti.W1p.value (φ j : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ :=
  rfl

/-- The finite element load vector `f_i = ∫_Ω uBar φ_i` (line 441 of `arXiv:2102.03515`). -/
@[expose] def feLoadVector {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    Fin N → ℝ :=
  fun i => TauCeti.PDE.dirichletForcing uBar (φ i)

@[simp]
theorem feLoadVector_apply {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) (i : Fin N) :
    feLoadVector φ uBar i = TauCeti.PDE.dirichletForcing uBar (φ i) :=
  rfl

/-- Finite element expansion `∑_{j=1}^{N_h} u_j φ_j ∈ V_h` (line 447 of `arXiv:2102.03515`). -/
def feLinearCombination {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (coeff : Fin N → ℝ) : TauCeti.W1p0 mu Omega 2 :=
  ⟨∑ j : Fin N, coeff j • (φ j : TauCeti.W1p mu Omega 2),
    (TauCeti.w1p0Submodule mu Omega 2).toSubmodule.sum_mem fun j _ =>
      (TauCeti.w1p0Submodule mu Omega 2).toSubmodule.smul_mem (coeff j) (φ j).2⟩

private lemma coe_feLinearCombination {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (coeff : Fin N → ℝ) :
    (feLinearCombination φ coeff : TauCeti.W1p mu Omega 2) =
      ∑ j : Fin N, coeff j • (φ j : TauCeti.W1p mu Omega 2) :=
  rfl

private lemma feLinearCombination_eq_sum {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (coeff : Fin N → ℝ) :
    feLinearCombination φ coeff = ∑ j : Fin N, coeff j • φ j := by
  apply Subtype.ext
  rw [coe_feLinearCombination, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => (Submodule.coe_smul (coeff j) (φ j)).symm

attribute [irreducible] feLinearCombination

theorem feLinearCombination_mem_span {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (coeff : Fin N → ℝ) :
    feLinearCombination φ coeff ∈ Submodule.span ℝ (Set.range φ) := by
  rw [feLinearCombination_eq_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The Dirichlet inner product `(u, v) ↦ ∫_Ω ∇u · ∇v` packaged as an `ℝ`-bilinear map on
`H¹₀(Ω)`. -/
@[expose] def dirichletBilin (mu : Measure (EuclideanSpace ℝ (Fin 3))) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dirichletInner dirichletInner_add_left dirichletInner_smul_left
    (fun u v₁ v₂ => by
      rw [dirichletInner_comm, dirichletInner_add_left, dirichletInner_comm v₁,
        dirichletInner_comm v₂])
    (fun c u v => by
      rw [dirichletInner_comm, dirichletInner_smul_left, dirichletInner_comm, smul_eq_mul])

/-- The `L²(Ω)` value embedding `u ↦ u|_Ω` packaged as an `ℝ`-linear map from `H¹₀(Ω)` to
`L²(Ω)`. -/
@[expose] def valueLin (mu : Measure (EuclideanSpace ℝ (Fin 3))) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.W1p0 mu Omega 2 →ₗ[ℝ]
      Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) where
  toFun u := TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)
  map_add' u v := by
    rw [Submodule.coe_add, ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply]
  map_smul' c u := by
    rw [Submodule.coe_smul, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
      RingHom.id_apply]

/-- Identification of `feStiffnessMatrix` with `Matrix.galerkinStiffness`. -/
theorem feStiffnessMatrix_eq_galerkinStiffness {N : ℕ}
    (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    feStiffnessMatrix φ = Matrix.galerkinStiffness (dirichletBilin mu Omega) φ :=
  rfl

/-- Identification of `feMassMatrix` with `Matrix.gramMass`. -/
theorem feMassMatrix_eq_gramMass {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    feMassMatrix φ = Matrix.gramMass (valueLin mu Omega) φ :=
  rfl

/-- The finite element stiffness matrix `K` is symmetric. -/
theorem isSymm_feStiffnessMatrix {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    (feStiffnessMatrix φ).IsSymm := by
  rw [feStiffnessMatrix_eq_galerkinStiffness]
  exact Matrix.isSymm_galerkinStiffness φ dirichletInner_comm

/-- The finite element stiffness matrix `K` is positive semidefinite. -/
theorem posSemidef_feStiffnessMatrix {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    (feStiffnessMatrix φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_feStiffnessMatrix φ)) fun c => ?_
  rw [star_trivial, feStiffnessMatrix_eq_galerkinStiffness,
    Matrix.dotProduct_mulVec_galerkinStiffness]
  change 0 ≤ dirichletInner (∑ i, c i • φ i) (∑ i, c i • φ i)
  rw [← dirichletNorm_sq_eq_dirichletInner]
  exact sq_nonneg _

/-- The finite element mass matrix `M` is symmetric. -/
theorem isSymm_feMassMatrix {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    (feMassMatrix φ).IsSymm := by
  rw [feMassMatrix_eq_gramMass]
  exact Matrix.isSymm_gramMass (valueLin mu Omega) φ

/-- The finite element mass matrix `M` is positive semidefinite. -/
theorem posSemidef_feMassMatrix {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2) :
    (feMassMatrix φ).PosSemidef := by
  rw [feMassMatrix_eq_gramMass]
  exact Matrix.posSemidef_gramMass (valueLin mu Omega) φ

/-- When the basis values `(φ_j)` are linearly independent in `L²(Ω)`, the finite element mass
matrix `M` is symmetric positive definite. -/
theorem posDef_feMassMatrix_of_linearIndependent {N : ℕ}
    (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (hli : LinearIndependent ℝ (fun j => TauCeti.W1p.value (φ j : TauCeti.W1p mu Omega 2))) :
    (feMassMatrix φ).PosDef := by
  have heq : feMassMatrix φ =
      Matrix.gramMass LinearMap.id (fun j => TauCeti.W1p.value (φ j : TauCeti.W1p mu Omega 2)) :=
    rfl
  rw [heq]
  exact Matrix.posDef_gramMass hli fun _ _ h => Subtype.ext h

attribute [irreducible] feStiffnessMatrix feMassMatrix feLoadVector

private lemma grad_feLinearCombination {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (coeff : Fin N → ℝ) :
    TauCeti.W1p.gradient ((feLinearCombination φ coeff : TauCeti.W1p0 mu Omega 2) :
        TauCeti.W1p mu Omega 2) =
      ∑ j : Fin N, coeff j • TauCeti.W1p.gradient (φ j : TauCeti.W1p mu Omega 2) := by
  rw [feLinearCombination_eq_sum, Submodule.coe_sum, ← TauCeti.W1p.gradientL_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TauCeti.W1p.gradientL_apply, Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
    TauCeti.W1p.gradientL_apply]

private lemma val_feLinearCombination {N : ℕ} (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (coeff : Fin N → ℝ) :
    TauCeti.W1p.value ((feLinearCombination φ coeff : TauCeti.W1p0 mu Omega 2) :
        TauCeti.W1p mu Omega 2) =
      ∑ j : Fin N, coeff j • TauCeti.W1p.value (φ j : TauCeti.W1p mu Omega 2) := by
  rw [feLinearCombination_eq_sum, Submodule.coe_sum, ← TauCeti.W1p.valueL_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TauCeti.W1p.valueL_apply, Submodule.coe_smul, ← TauCeti.W1p.valueL_apply, map_smul,
    TauCeti.W1p.valueL_apply]

omit [mu.IsAddHaarMeasure] in
private lemma inner_lp_grad_sum_right {N : ℕ}
    (w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (c : Fin N → ℝ)
    (v : Fin N → Lp (EuclideanSpace ℝ (Fin 3)) 2
      (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    ⟪w, ∑ i : Fin N, c i • v i⟫_ℝ = ∑ i : Fin N, c i * ⟪w, v i⟫_ℝ := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]

omit [mu.IsAddHaarMeasure] in
private lemma inner_lp_val_sum_right {N : ℕ}
    (w : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (c : Fin N → ℝ)
    (v : Fin N → Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    ⟪w, ∑ i : Fin N, c i • v i⟫_ℝ = ∑ i : Fin N, c i * ⟪w, v i⟫_ℝ := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]

private lemma sum_inner_combination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (c : Fin N → ℝ) (v : Fin N → E) (w : E) :
    ⟪∑ i : Fin N, c i • v i, w⟫_ℝ = ∑ i : Fin N, c i * ⟪v i, w⟫_ℝ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, RCLike.conj_to_real]

private theorem mulVec_systemMatrix_apply {N : ℕ} (ρ : ℝ)
    (φ : Fin N → TauCeti.W1p0 mu Omega 2) (coeff : Fin N → ℝ) (i : Fin N) :
    ((ρ • feStiffnessMatrix φ + feMassMatrix φ) *ᵥ coeff) i =
      ρ * ⟪TauCeti.W1p.gradient ((feLinearCombination φ coeff : TauCeti.W1p0 mu Omega 2) :
              TauCeti.W1p mu Omega 2),
            TauCeti.W1p.gradient (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ +
        ⟪TauCeti.W1p.value ((feLinearCombination φ coeff : TauCeti.W1p0 mu Omega 2) :
              TauCeti.W1p mu Omega 2),
            TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ := by
  rw [grad_feLinearCombination, val_feLinearCombination, sum_inner_combination,
    sum_inner_combination, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, feStiffnessMatrix_apply,
    feMassMatrix_apply, dirichletInner_def]
  ring

/-- **Matrix-vector equivalence (`\eqref{eq:linsys}`)**: `u_{ρ h} = ∑_j u_j φ_j` satisfies the
discrete Galerkin variational problem `\eqref{eqn:distvarform}` for all
`v_h ∈ span{φ_1, …, φ_{N_h}}` if and only if `(ρ K + M) u = f`. -/
theorem isGalerkinSolution_span_iff_matrix_eq {N : ℕ} (ρ : ℝ)
    (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (coeff : Fin N → ℝ) :
    (∀ v_h ∈ Submodule.span ℝ (Set.range φ),
      reactionDiffusionForm ρ (feLinearCombination φ coeff) v_h =
        TauCeti.PDE.dirichletForcing uBar v_h) ↔
    (ρ • feStiffnessMatrix φ + feMassMatrix φ) *ᵥ coeff = feLoadVector φ uBar := by
  simp only [reactionDiffusionForm_apply, TauCeti.PDE.dirichletForcing_apply]
  constructor
  · intro hspan
    ext i
    rw [mulVec_systemMatrix_apply, feLoadVector_apply, TauCeti.PDE.dirichletForcing_apply]
    exact hspan (φ i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hmat v_h hv_h
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_h
    obtain ⟨c, rfl⟩ := hv_h
    have hgrad : TauCeti.W1p.gradient ((∑ i : Fin N, c i • φ i : TauCeti.W1p0 mu Omega 2) :
        TauCeti.W1p mu Omega 2) =
        ∑ i : Fin N, c i • TauCeti.W1p.gradient (φ i : TauCeti.W1p mu Omega 2) := by
      rw [Submodule.coe_sum, ← TauCeti.W1p.gradientL_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TauCeti.W1p.gradientL_apply, Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
        TauCeti.W1p.gradientL_apply]
    have hval : TauCeti.W1p.value ((∑ i : Fin N, c i • φ i : TauCeti.W1p0 mu Omega 2) :
        TauCeti.W1p mu Omega 2) =
        ∑ i : Fin N, c i • TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2) := by
      rw [Submodule.coe_sum, ← TauCeti.W1p.valueL_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TauCeti.W1p.valueL_apply, Submodule.coe_smul, ← TauCeti.W1p.valueL_apply, map_smul,
        TauCeti.W1p.valueL_apply]
    have hgrad_inner (w : Lp (EuclideanSpace ℝ (Fin 3)) 2
        (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
        ⟪w, TauCeti.W1p.gradient ((∑ i : Fin N, c i • φ i : TauCeti.W1p0 mu Omega 2) :
          TauCeti.W1p mu Omega 2)⟫_ℝ =
        ∑ i : Fin N, c i * ⟪w, TauCeti.W1p.gradient (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ := by
      rw [hgrad, inner_lp_grad_sum_right]
    have hval_inner (w : Lp ℝ 2
        (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
        ⟪w, TauCeti.W1p.value ((∑ i : Fin N, c i • φ i : TauCeti.W1p0 mu Omega 2) :
          TauCeti.W1p mu Omega 2)⟫_ℝ =
        ∑ i : Fin N, c i * ⟪w, TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ := by
      rw [hval, inner_lp_val_sum_right]
    refine (congrArg₂ (· + ·) (congrArg (ρ * ·) (hgrad_inner _)) (hval_inner _)).trans
      (Eq.trans ?_ (hval_inner uBar).symm)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_eq := congrFun hmat i
    rw [mulVec_systemMatrix_apply, feLoadVector_apply, TauCeti.PDE.dirichletForcing_apply] at hi_eq
    calc ρ * (c i * ⟪TauCeti.W1p.gradient ((feLinearCombination φ coeff :
              TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2),
            TauCeti.W1p.gradient (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ) +
          c i * ⟪TauCeti.W1p.value ((feLinearCombination φ coeff :
              TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2),
            TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ
        = c i * (ρ * ⟪TauCeti.W1p.gradient ((feLinearCombination φ coeff :
              TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2),
            TauCeti.W1p.gradient (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ +
          ⟪TauCeti.W1p.value ((feLinearCombination φ coeff :
              TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2),
            TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ) := by ring
      _ = c i * ⟪uBar, TauCeti.W1p.value (φ i : TauCeti.W1p mu Omega 2)⟫_ℝ := by rw [hi_eq]

end LinearSystem

section P1NodalLinearSystem


private lemma linearSystem_equiv_of_span_eq
    {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {N : ℕ}
    (φ : Fin N → TauCeti.W1p0 mu Omega 2)
    {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (hli : LinearIndependent ℝ (fun j =>
      TauCeti.W1p.value (φ j : TauCeti.W1p mu Omega 2)))
    (hspan : Submodule.span ℝ (Set.range φ) = V_h) :
    let K := feStiffnessMatrix φ
    let M := feMassMatrix φ
    let f := feLoadVector φ uBar
    K.PosSemidef ∧ M.PosDef ∧ (ρ • K + M).PosDef ∧
      (∀ c : Fin N → ℝ,
        (feLinearCombination φ c = discreteState hρ V_h uBar ↔
          (ρ • K + M) *ᵥ c = f)) ∧
      ∃! c : Fin N → ℝ,
        feLinearCombination φ c = discreteState hρ V_h uBar ∧
        (ρ • K + M) *ᵥ c = f := by
  intro K M f
  have hK : K.PosSemidef := posSemidef_feStiffnessMatrix φ
  have hM : M.PosDef := posDef_feMassMatrix_of_linearIndependent φ hli
  have hsys : (ρ • K + M).PosDef := Matrix.PosDef.posSemidef_add (hK.smul hρ.le) hM
  have hequiv : ∀ c : Fin N → ℝ,
      (feLinearCombination φ c = discreteState hρ V_h uBar ↔ (ρ • K + M) *ᵥ c = f) := by
    intro c
    constructor
    · intro hc
      refine (isGalerkinSolution_span_iff_matrix_eq ρ φ uBar c).mp fun v_h hv_h => ?_
      rw [hspan] at hv_h
      exact hc.symm ▸ isGalerkinReactionDiffusion_discreteState hρ V_h uBar v_h hv_h
    · intro hmat
      have hgal := (isGalerkinSolution_span_iff_matrix_eq ρ φ uBar c).mpr hmat
      exact eq_discreteState_of_isGalerkinReactionDiffusion hρ
        (hspan ▸ feLinearCombination_mem_span φ c)
        (fun v_h hv_h => hgal v_h (hspan.symm ▸ hv_h))
  refine ⟨hK, hM, hsys, hequiv, ?_⟩
  have hmem_span : discreteState hρ V_h uBar ∈ Submodule.span ℝ (Set.range φ) :=
    hspan.symm ▸ discreteState_mem hρ V_h uBar
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  obtain ⟨c₀, hc₀_sum⟩ := hmem_span
  have hc₀ : feLinearCombination φ c₀ = discreteState hρ V_h uBar := by
    rw [feLinearCombination_eq_sum]
    exact hc₀_sum
  refine ⟨c₀, ⟨hc₀, (hequiv c₀).mp hc₀⟩, fun c₁ ⟨_, hmat₁⟩ => ?_⟩
  by_contra hne
  have hdot := hsys.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hmul : (ρ • K + M) *ᵥ (c₁ - c₀) = 0 := by
    rw [Matrix.mulVec_sub, hmat₁, (hequiv c₀).mp hc₀, sub_self]
  simp [hmul] at hdot

/-- Wiring the conforming `P₁` interior Courant nodal hat basis `FiniteElement.p1DirichletNodalHat`
to the finite element linear system `\eqref{eq:linsys}`: on any `(σ, Q)`-conforming simplicial
complex mesh and for any `ρ > 0`, the stiffness matrix `K` is positive semidefinite, the mass
matrix `M` and system matrix `ρ • K + M` are symmetric positive definite, `feLinearCombination φ c`
equals `discreteState hρ (p1DirichletSubmodule hmesh) uBar` if and only if `(ρ • K + M) *ᵥ c = f`,
and a unique coefficient vector `c` realizes `discreteState`. -/
theorem p1Dirichlet_linearSystem_equiv
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (htri : FiniteElement.IsTriangulationSimplicialComplex Ω mesh)
    {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (volume.restrict Ω)) :
    let φ : Fin (Fintype.card (FiniteElement.interiorVertices Ω mesh)) →
        TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 :=
      fun i => FiniteElement.p1DirichletNodalHat hmesh htri
        ((Fintype.equivFin (FiniteElement.interiorVertices Ω mesh)).symm i)
    let K := feStiffnessMatrix φ
    let M := feMassMatrix φ
    let f := feLoadVector φ uBar
    let V_h := FiniteElement.p1DirichletSubmodule hmesh
    K.PosSemidef ∧ M.PosDef ∧ (ρ • K + M).PosDef ∧
      (∀ c : Fin (Fintype.card (FiniteElement.interiorVertices Ω mesh)) → ℝ,
        (feLinearCombination φ c = discreteState hρ V_h uBar ↔ (ρ • K + M) *ᵥ c = f)) ∧
      ∃! c : Fin (Fintype.card (FiniteElement.interiorVertices Ω mesh)) → ℝ,
        feLinearCombination φ c = discreteState hρ V_h uBar ∧ (ρ • K + M) *ᵥ c = f := by
  let e := (Fintype.equivFin (FiniteElement.interiorVertices Ω mesh)).symm
  let φ : Fin (Fintype.card (FiniteElement.interiorVertices Ω mesh)) →
      TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 :=
    fun i => FiniteElement.p1DirichletNodalHat hmesh htri (e i)
  have hli : LinearIndependent ℝ (fun j =>
      TauCeti.W1p.value (φ j : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) :=
    (FiniteElement.linearIndependent_value_p1DirichletNodalHat hmesh htri).comp e e.injective
  have hspan : Submodule.span ℝ (Set.range φ) = FiniteElement.p1DirichletSubmodule hmesh := by
    have hrange : Set.range φ = Set.range (FiniteElement.p1DirichletNodalHat hmesh htri) :=
      e.surjective.range_comp _
    rw [hrange, FiniteElement.span_p1DirichletNodalHat_eq hmesh htri]
  exact linearSystem_equiv_of_span_eq φ hρ uBar (FiniteElement.p1DirichletSubmodule hmesh) hli hspan

end P1NodalLinearSystem

/-! ### Unconditional Non-Vacuity Witness on the 3D Reference Tetrahedron -/

section TheoremOneWitness


private lemma theorem_one_witness_of_mesh
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hface : FiniteElement.IsFaceToFaceMesh mesh)
    (hconv : Convex ℝ Ω)
    (uBar : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    let V_h := FiniteElement.p1DirichletSubmodule hmesh
    (∃ C₀ C₁ C₂ C₃ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {ρ : ℝ} (hρ : 0 < ρ),
        ‖TauCeti.W1p.value (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) - TauCeti.Wkp.value 2 uBar‖ ^ 2 ≤
          (C₀ * (FiniteElement.simplexMeshDiam mesh) ^ 4 +
            C₁ * ρ * (FiniteElement.simplexMeshDiam mesh) ^ 2 + C₂ * ρ ^ 2) *
            ‖uBar‖ ^ 2 ∧
        ‖TauCeti.W1p.gradient ((discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) - TauCeti.Wkp.firstOrder 1 uBar)‖ ^ 2 ≤
          (C₀ * (FiniteElement.simplexMeshDiam mesh) ^ 4 * ρ⁻¹ +
            C₁ * (FiniteElement.simplexMeshDiam mesh) ^ 2 + C₃ * ρ) *
            ‖uBar‖ ^ 2) ∧
    (∃ c c_tilde : ℝ, 0 < c ∧ 0 < c_tilde ∧
      ‖TauCeti.W1p.value (discreteState (sq_pos_of_pos hmesh.simplexMeshDiam_pos) V_h
          (TauCeti.Wkp.value 2 uBar) : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        TauCeti.Wkp.value 2 uBar‖ ≤
        c * (FiniteElement.simplexMeshDiam mesh) ^ 2 * ‖uBar‖ ∧
      ‖TauCeti.W1p.gradient ((discreteState (sq_pos_of_pos hmesh.simplexMeshDiam_pos) V_h
          (TauCeti.Wkp.value 2 uBar) : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
        TauCeti.Wkp.firstOrder 1 uBar)‖ ≤
        c_tilde * FiniteElement.simplexMeshDiam mesh * ‖uBar‖) := by
  constructor
  · obtain ⟨C₀, C₁, C₂, C₃, hC₀, hC₁, hC₂, hC₃, hEst⟩ :=
      theorem_one_error_estimates hmesh.isOpen hmesh.isBounded hconv σ
    exact ⟨C₀, C₁, C₂, C₃, hC₀, hC₁, hC₂, hC₃, fun hρ => hEst hmesh hface hρ uBar huBar0⟩
  · obtain ⟨c, c_tilde, hc, hc_tilde, hOpt⟩ :=
      theorem_one_optimal_choice hmesh.isOpen hmesh.isBounded hconv σ
    exact ⟨c, c_tilde, hc, hc_tilde, hOpt hmesh hface uBar huBar0⟩

/-- **Unconditional Theorem 1 non-vacuity witness** on the 3D reference tetrahedron
`Ω = interior (refSimplex 3).closedInterior`: jointly inhabits a bounded open convex 3D domain,
a conforming face-to-face simplicial mesh with `0 < simplexMeshDiam mesh`, a nonzero target
`uBar ∈ H¹₀(Ω) ∩ H²(Ω)`, and the instantiated unconditional `theorem_one_error_estimates` and
`theorem_one_optimal_choice` bounds. -/
theorem theorem_one_refSimplex3_nonvacuity_witness :
    let T := FiniteElement.refSimplex 3
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := interior T.closedInterior
    let mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) := {T}
    let hmesh := FiniteElement.isConformingMesh_singleton T
    let V_h := FiniteElement.p1DirichletSubmodule hmesh
    IsOpen Ω ∧
    Bornology.IsBounded Ω ∧
    Convex ℝ Ω ∧
    FiniteElement.IsFaceToFaceMesh mesh ∧
    0 < FiniteElement.simplexMeshDiam mesh ∧
    ∃ uBar : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2,
      uBar ≠ 0 ∧
      TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 ∧
      (∃ C₀ C₁ C₂ C₃ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
        ∀ {ρ : ℝ} (hρ : 0 < ρ),
          ‖TauCeti.W1p.value (discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) - TauCeti.Wkp.value 2 uBar‖ ^ 2 ≤
            (C₀ * (FiniteElement.simplexMeshDiam mesh) ^ 4 +
              C₁ * ρ * (FiniteElement.simplexMeshDiam mesh) ^ 2 +
              C₂ * ρ ^ 2) * ‖uBar‖ ^ 2 ∧
          ‖TauCeti.W1p.gradient ((discreteState hρ V_h (TauCeti.Wkp.value 2 uBar) :
              TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) - TauCeti.Wkp.firstOrder 1 uBar)‖ ^ 2 ≤
            (C₀ * (FiniteElement.simplexMeshDiam mesh) ^ 4 * ρ⁻¹ +
              C₁ * (FiniteElement.simplexMeshDiam mesh) ^ 2 +
              C₃ * ρ) * ‖uBar‖ ^ 2) ∧
      (∃ c c_tilde : ℝ, 0 < c ∧ 0 < c_tilde ∧
        ‖TauCeti.W1p.value (discreteState (sq_pos_of_pos hmesh.simplexMeshDiam_pos) V_h
            (TauCeti.Wkp.value 2 uBar) : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
          TauCeti.Wkp.value 2 uBar‖ ≤
          c * (FiniteElement.simplexMeshDiam mesh) ^ 2 * ‖uBar‖ ∧
        ‖TauCeti.W1p.gradient ((discreteState (sq_pos_of_pos hmesh.simplexMeshDiam_pos) V_h
            (TauCeti.Wkp.value 2 uBar) : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) -
          TauCeti.Wkp.firstOrder 1 uBar)‖ ≤
          c_tilde * FiniteElement.simplexMeshDiam mesh * ‖uBar‖) := by
  intro T Ω mesh hmesh V_h
  obtain ⟨hface, hconv, uBar, huBar_ne, huBar0⟩ := FiniteElement.refSimplex3_wkp_two_witness
  exact ⟨hmesh.isOpen, hmesh.isBounded, hconv, hface, hmesh.simplexMeshDiam_pos,
    uBar, huBar_ne, huBar0, theorem_one_witness_of_mesh hmesh hface hconv uBar huBar0⟩

end TheoremOneWitness

end Papers.arxiv_2102_03515
