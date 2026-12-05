module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Papers.arxiv_2101_00152.ContinuousFlow
public import Papers.arxiv_2101_00152.SemiDiscreteIEQ
public import Papers.arxiv_2101_00152.Tableaus

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Linearized Energy-Quadratized Runge–Kutta DG (LEQRK-DG) Scheme

This module formalizes the $s$-stage linearized energy-quadratized Runge–Kutta discontinuous
Galerkin (LEQRK-DG) time discretization, its $L^\infty(\Omega)$ auxiliary multiplier bounds, its
exact pre-projection Burrage–Butcher energy identity, unconditional discrete energy stability,
and sharp repaired unique solvability for positive-weight algebraically stable Runge–Kutta
tableaus in Lean under standard Lean axioms for Hailiang Liu and Peimeng Yin, *Energy
stable Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows*
(`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.memLp_top_dgSubmodule`,
  `Papers.arxiv_2101_00152.memLp_top_comp_dgSubmodule`,
  `Papers.arxiv_2101_00152.memLp_top_ieqAuxFactor_dgSubmodule`: $L^\infty(\Omega)$ regularity of
  broken polynomials, continuous compositions, and IEQ auxiliary multipliers on `dgSubmodule`.
* `Papers.arxiv_2101_00152.LEQRKDGStageStep`, `Papers.arxiv_2101_00152.IsLEQRKDGStep`,
  `Papers.arxiv_2101_00152.discreteEnergy`, `Papers.arxiv_2101_00152.discreteEnergy_def`:
  $s$-stage LEQRK-DG step iterate, stage/projection equations, and discrete modified energy.
* `Papers.arxiv_2101_00152.modifiedEnergy_preProj_sub_discreteEnergy`,
  `Papers.arxiv_2101_00152.discreteEnergy_le_of_isLEQRKDGStep`,
  `Papers.arxiv_2101_00152.discreteEnergy_le_of_isLEQRKDGStep_dgSubmodule`: exact
  Burrage–Butcher pre-projection energy identity and unconditional energy stability.
* `Papers.arxiv_2101_00152.leqrkStageOp`, `Papers.arxiv_2101_00152.stageStepOfStages`,
  `Papers.arxiv_2101_00152.existsUnique_isLEQRKDGStep`,
  `Papers.arxiv_2101_00152.leqrkDGStep`,
  `Papers.arxiv_2101_00152.existsUnique_isLEQRKDGStep_dgSubmodule`,
  `Papers.arxiv_2101_00152.bijective_zeroHStageOp`: unique solvability for algebraically stable
  Runge–Kutta methods with strictly positive weights $b_i > 0$, canonical solver `leqrkDGStep`,
  and invertibility of the homogeneous ($H = 0$) stage operator.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 3.1, Scheme 3.1, equations `(3.5)`--`(3.7)`: `LEQRKDGStageStep`,
  `IsLEQRKDGStep`.
* Section 3.1, Theorem 3.1 (equation `(3.10)`): `modifiedEnergy_preProj_sub_discreteEnergy`,
  `discreteEnergy_le_of_isLEQRKDGStep`, `discreteEnergy_le_of_isLEQRKDGStep_dgSubmodule`,
  `existsUnique_isLEQRKDGStep`, `leqrkDGStep`, `existsUnique_isLEQRKDGStep_dgSubmodule`.

## Formalization notes

See `Papers/arxiv_2101_00152/LEQRKSchemeRemarks.lean` and `Papers/arxiv_2101_00152/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d


/-! ### 1. $L^\infty(\Omega)$ Multiplication by `ieqAuxFactor` on `dgSubmodule` -/

section LInfOnDGSubmodule

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Every discrete DG function $v \in V_h$ belongs to $L^\infty(\Omega)$. -/
theorem memLp_top_dgSubmodule (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (v : dgSubmodule hmesh k) :
    MemLp ((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) := by
  have hcell : ∀ T : mesh, ∃ M ≥ 0, ∀ x ∈ T.1.closedInterior,
      |(dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x| ≤ M := fun T ↦ by
    have hcont : Continuous (dgCellPoly hmesh T.2 v : Euc[d] → ℝ) :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (dgCellPoly hmesh T.2 v).2).1.continuous
    obtain ⟨M, hM⟩ :=
      (FiniteElement.isCompact_closedInterior T.1).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
    exact (by simpa [Real.norm_eq_abs] using hM x hx :
      |(dgCellPoly hmesh T.2 v : Euc[d] → ℝ) x| ≤ M).trans (le_max_left _ _)
  choose M_vec hM_nn hM_le using hcell
  let M : ℝ := ∑ T : mesh, M_vec T
  have hae_cell : ∀ T : mesh,
      ∀ᵐ x ∂(volume.restrict T.1.closedInterior),
        ‖((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x‖ ≤ M := fun T ↦ by
    filter_upwards [ae_eq_dgCellPoly hmesh T.2 v,
      ae_restrict_mem (FiniteElement.isClosed_closedInterior T.1).measurableSet] with x hxv hxT
    rw [hxv, Real.norm_eq_abs]
    exact (hM_le T x hxT).trans
      (Finset.single_le_sum (fun S _ ↦ hM_nn S) (Finset.mem_univ T))
  have hae_union :
      ∀ᵐ x ∂(volume.restrict (⋃ T : mesh, T.1.closedInterior)),
        ‖((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x‖ ≤ M :=
    (ae_restrict_iUnion_iff (fun T : mesh ↦ T.1.closedInterior) _).mpr hae_cell
  have hunion_eq : (⋃ T : mesh, T.1.closedInterior) = closure Ω := by
    rw [← hmesh.iUnion_closedInterior]
    ext x
    simp
  rw [hunion_eq] at hae_union
  have hae_dom :
      ∀ᵐ x ∂(volume.restrict Ω),
        ‖((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x‖ ≤ M := by
    simpa only [Filter.Eventually, ae_iff,
      Measure.restrict_congr_set hmesh.ae_eq_closure] using hae_union
  exact memLp_top_of_bound (Lp.aestronglyMeasurable (v : Lp ℝ 2 (volume.restrict Ω))) M hae_dom

/-- Any continuous scalar composition $x \mapsto F(v(x))$ of $v \in V_h$ belongs to
$L^\infty(\Omega)$. -/
theorem memLp_top_comp_dgSubmodule (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {F : ℝ → ℝ} (hF : Continuous F) (v : dgSubmodule hmesh k) :
    MemLp (fun x ↦ F ((v : Lp ℝ 2 (volume.restrict Ω)) x)) (∞ : ℝ≥0∞) (volume.restrict Ω) := by
  have hv_top := memLp_top_dgSubmodule hmesh k v
  have hbound : IsBoundedUnder (· ≤ ·) (ae (volume.restrict Ω))
      fun x ↦ ‖((v : Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ) x‖₊ := by
    rw [← eLpNormEssSup_lt_top_iff_isBoundedUnder,
      ← eLpNorm_exponent_top hv_top.aestronglyMeasurable]
    exact hv_top.eLpNorm_lt_top
  obtain ⟨K, hK⟩ := hbound
  obtain ⟨M, hM⟩ :=
    (Metric.isBounded_Icc (-(K : ℝ)) (K : ℝ)).isCompact_closure.exists_bound_of_continuousOn
      hF.continuousOn
  have haes : AEStronglyMeasurable
      (fun x ↦ F ((v : Lp ℝ 2 (volume.restrict Ω)) x)) (volume.restrict Ω) :=
    hF.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (v : Lp ℝ 2 (volume.restrict Ω)))
  refine memLp_top_of_bound haes M ?_
  filter_upwards [hK] with x hx
  have hx_mem : ((v : Lp ℝ 2 (volume.restrict Ω)) x) ∈ closure (Set.Icc (-(K : ℝ)) (K : ℝ)) :=
    subset_closure (abs_le.mp (by simpa [Real.norm_eq_abs, ← NNReal.coe_le_coe] using hx))
  exact hM _ hx_mem

/-- Continuity of `ieqAuxFactor Phi C₀` whenever `Phi ∈ C^1` and `∀ w, 0 < Phi w + C₀`. -/
theorem continuous_ieqAuxFactor {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi)
    (hpos : ∀ w : ℝ, 0 < Phi w + C₀) : Continuous (ieqAuxFactor Phi C₀) := by
  change Continuous (fun w ↦ deriv Phi w / Real.sqrt (Phi w + C₀))
  refine (hPhi.continuous_deriv le_rfl).div
    ((hPhi.continuous.add continuous_const).sqrt) fun w ↦ (Real.sqrt_pos.mpr (hpos w)).ne'

/-- Automatic $L^\infty(\Omega)$ membership of `x ↦ ieqAuxFactor Phi C₀ (v x)` for any
`v : dgSubmodule hmesh k` when `Phi ∈ C^1` and `∀ w, 0 < Phi w + C₀`. -/
theorem memLp_top_ieqAuxFactor_dgSubmodule (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi) (hpos : ∀ w : ℝ, 0 < Phi w + C₀)
    (v : dgSubmodule hmesh k) :
    MemLp (fun x ↦ ieqAuxFactor Phi C₀ ((v : Lp ℝ 2 (volume.restrict Ω)) x))
      (∞ : ℝ≥0∞) (volume.restrict Ω) :=
  memLp_top_comp_dgSubmodule hmesh k (continuous_ieqAuxFactor hPhi hpos) v

end LInfOnDGSubmodule

/-! ### 2. Scheme 3.1: $s$-Stage LEQRK-DG Equations and Discrete Energy -/

section LEQRKDGDef

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Stage and next-step vectors for one step `(u_n, U_{nh}) ↦ (uNext, qNext, auxNext)` of the
$s$-stage LEQRK-DG scheme: stage increments `ξ`, stage quantities `qTilde`, `uTilde`, `l`,
`auxTilde`, next-step discrete fields `uNext`, `qNext`, pre-projection auxiliary `auxRawNext`,
and projected auxiliary `auxNext`. -/
@[ext]
structure LEQRKDGStageStep (Vh : Submodule ℝ (Lp ℝ 2 μ)) (s : ℕ) where
  /-- Stage velocity/increment vectors $\xi_{ih} \in V_h$. -/
  ξ : Fin s → Vh
  /-- Stage chemical potentials $\tilde{q}_{ih} \in V_h$. -/
  qTilde : Fin s → Vh
  /-- Intermediate DG states $\tilde{u}_{ih} \in V_h$. -/
  uTilde : Fin s → Vh
  /-- Auxiliary stage increments $l_i \in L^2(\mu)$. -/
  l : Fin s → Lp ℝ 2 μ
  /-- Intermediate auxiliary states $\tilde{U}_i \in L^2(\mu)$. -/
  auxTilde : Fin s → Lp ℝ 2 μ
  /-- Updated DG solution $u_h^{n+1} \in V_h$. -/
  uNext : Vh
  /-- Updated discrete Laplacian $q_h^{n+1} \in V_h$. -/
  qNext : Vh
  /-- Pre-projection auxiliary variable $U^{n+1} \in L^2(\mu)$. -/
  auxRawNext : Lp ℝ 2 μ
  /-- Projected auxiliary variable $U_h^{n+1} \in V_h$. -/
  auxNext : Vh

/-- Predicate characterizing a solution `step : LEQRKDGStageStep Vh s` of the $s$-stage LEQRK-DG
scheme with Butcher tableau `T`, bilinear form `G`, step size `τ`, stage multipliers `H_star`
satisfying `hH : ∀ i, MemLp (H_star i) ∞ μ`, and current states `u_n, U_nh : Vh`. -/
def IsLEQRKDGStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (step : LEQRKDGStageStep Vh s) : Prop :=
  let : Vh.HasOrthogonalProjection :=
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    inferInstance
  step.uNext = u_n + τ • ∑ i : Fin s, T.weights i • step.ξ i ∧
    step.qNext = dgDiscreteOp G step.uNext ∧
    step.auxRawNext = (U_nh : Lp ℝ 2 μ) + τ • ∑ i : Fin s, T.weights i • step.l i ∧
    step.auxNext = Vh.orthogonalProjectionOnto step.auxRawNext ∧
    (∀ i : Fin s, ∀ φ : Vh,
      ⟪(step.ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
        -G (step.qTilde i) φ - ⟪lpSmulTop (hH i) (step.auxTilde i), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
    (∀ i : Fin s, ∀ ψ : Vh,
      ⟪(step.qTilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (step.uTilde i) ψ) ∧
    (∀ i : Fin s, step.l i = (1 / 2 : ℝ) • lpSmulTop (hH i) (step.ξ i : Lp ℝ 2 μ)) ∧
    (∀ i : Fin s, step.uTilde i = u_n + τ • ∑ j : Fin s, T.matrix i j • step.ξ j) ∧
    (∀ i : Fin s, step.auxTilde i =
      (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • step.l j)

theorem isLEQRKDGStep_def {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (step : LEQRKDGStageStep Vh s) :
    IsLEQRKDGStep T G τ hH u_n U_nh step =
      let : Vh.HasOrthogonalProjection :=
        let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
        inferInstance
      (step.uNext = u_n + τ • ∑ i : Fin s, T.weights i • step.ξ i ∧
        step.qNext = dgDiscreteOp G step.uNext ∧
        step.auxRawNext = (U_nh : Lp ℝ 2 μ) + τ • ∑ i : Fin s, T.weights i • step.l i ∧
        step.auxNext = Vh.orthogonalProjectionOnto step.auxRawNext ∧
        (∀ i : Fin s, ∀ φ : Vh,
          ⟪(step.ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
            -G (step.qTilde i) φ - ⟪lpSmulTop (hH i) (step.auxTilde i), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
        (∀ i : Fin s, ∀ ψ : Vh,
          ⟪(step.qTilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (step.uTilde i) ψ) ∧
        (∀ i : Fin s, step.l i = (1 / 2 : ℝ) • lpSmulTop (hH i) (step.ξ i : Lp ℝ 2 μ)) ∧
        (∀ i : Fin s, step.uTilde i = u_n + τ • ∑ j : Fin s, T.matrix i j • step.ξ j) ∧
        (∀ i : Fin s, step.auxTilde i =
          (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • step.l j)) :=
  rfl

@[simp, grind =]
theorem isLEQRKDGStep_iff {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    {T : ButcherTableau s} {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {τ : ℝ}
    {H_star : Fin s → α → ℝ} {hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ}
    {u_n U_nh : Vh} {step : LEQRKDGStageStep Vh s} :
    IsLEQRKDGStep T G τ hH u_n U_nh step ↔
      let : Vh.HasOrthogonalProjection :=
        let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
        inferInstance
      step.uNext = u_n + τ • ∑ i : Fin s, T.weights i • step.ξ i ∧
        step.qNext = dgDiscreteOp G step.uNext ∧
        step.auxRawNext = (U_nh : Lp ℝ 2 μ) + τ • ∑ i : Fin s, T.weights i • step.l i ∧
        step.auxNext = Vh.orthogonalProjectionOnto step.auxRawNext ∧
        (∀ i : Fin s, ∀ φ : Vh,
          ⟪(step.ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
            -G (step.qTilde i) φ - ⟪lpSmulTop (hH i) (step.auxTilde i), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
        (∀ i : Fin s, ∀ ψ : Vh,
          ⟪(step.qTilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (step.uTilde i) ψ) ∧
        (∀ i : Fin s, step.l i = (1 / 2 : ℝ) • lpSmulTop (hH i) (step.ξ i : Lp ℝ 2 μ)) ∧
        (∀ i : Fin s, step.uTilde i = u_n + τ • ∑ j : Fin s, T.matrix i j • step.ξ j) ∧
        (∀ i : Fin s, step.auxTilde i =
          (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • step.l j) :=
  Iff.rfl

/-- Discrete modified quadratic step energy $E_h^n = E(q_h^n, U_h^n) =
\frac{1}{2}\|q_h^n\|_{L^2}^2 + \|U_h^n\|_{L^2}^2$. -/
def discreteEnergy {Vh : Submodule ℝ (Lp ℝ 2 μ)} (q_h U_h : Vh) : ℝ :=
  modifiedEnergy (q_h : Lp ℝ 2 μ) (U_h : Lp ℝ 2 μ)

theorem discreteEnergy_def {Vh : Submodule ℝ (Lp ℝ 2 μ)} (q_h U_h : Vh) :
    discreteEnergy q_h U_h = modifiedEnergy (q_h : Lp ℝ 2 μ) (U_h : Lp ℝ 2 μ) :=
  rfl

theorem discreteEnergy_nonneg {Vh : Submodule ℝ (Lp ℝ 2 μ)} (q_h U_h : Vh) :
    0 ≤ discreteEnergy q_h U_h :=
  modifiedEnergy_nonneg _ _

theorem discreteEnergy_eq_zero_iff {Vh : Submodule ℝ (Lp ℝ 2 μ)} {q_h U_h : Vh} :
    discreteEnergy q_h U_h = 0 ↔ q_h = 0 ∧ U_h = 0 := by
  rw [discreteEnergy_def, modifiedEnergy_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖(q_h : Lp ℝ 2 μ)‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖(U_h : Lp ℝ 2 μ)‖ ^ 2 := sq_nonneg _
  constructor
  · intro h0
    have hq0 : (1 / 2 : ℝ) * ‖(q_h : Lp ℝ 2 μ)‖ ^ 2 = 0 := by linarith
    have hU0 : ‖(U_h : Lp ℝ 2 μ)‖ ^ 2 = 0 := by linarith
    have hq' : (q_h : Lp ℝ 2 μ) = 0 := by
      rw [mul_eq_zero] at hq0
      rcases hq0 with h | h
      · norm_num at h
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hU' : (U_h : Lp ℝ 2 μ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hU0)
    exact ⟨Subtype.ext hq', Subtype.ext hU'⟩
  · rintro ⟨rfl, rfl⟩
    simp

end LEQRKDGDef

/-! ### 3. Unconditional Energy Stability and Burrage–Butcher Energy Identity -/

section EnergyStability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma coe_sum_fin {Vh : Submodule ℝ (Lp ℝ 2 μ)} {s : ℕ} (c : Fin s → ℝ) (v : Fin s → Vh) :
    ((∑ i : Fin s, c i • v i : Vh) : Lp ℝ 2 μ) = ∑ i : Fin s, c i • (v i : Lp ℝ 2 μ) := by
  simp only [Submodule.coe_sum, SetLike.val_smul]

private lemma norm_sq_sub_eq_rk_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℕ} (w : Fin s → ℝ) (τ : ℝ) (x₀ x₁ : E) (v : Fin s → E)
    (hx : x₁ - x₀ = τ • ∑ i : Fin s, w i • v i) :
    ‖x₁‖ ^ 2 - ‖x₀‖ ^ 2 =
      2 * τ * ∑ i : Fin s, w i * ⟪x₁, v i⟫_ℝ -
        τ ^ 2 * ∑ i : Fin s, ∑ j : Fin s, w i * w j * ⟪v i, v j⟫_ℝ := by
  have hsq_id : ‖x₁‖ ^ 2 - ‖x₀‖ ^ 2 = 2 * ⟪x₁, x₁ - x₀⟫_ℝ - ‖x₁ - x₀‖ ^ 2 := by
    have hn : ‖x₀‖ ^ 2 = ‖x₁ - (x₁ - x₀)‖ ^ 2 := by congr 1; abel_nf
    rw [hn, norm_sub_sq_real]; ring
  have hterm1 : 2 * ⟪x₁, x₁ - x₀⟫_ℝ = 2 * τ * ∑ i : Fin s, w i * ⟪x₁, v i⟫_ℝ := by
    rw [hx, real_inner_smul_right, inner_sum]
    simp_rw [real_inner_smul_right]; ring
  have hterm2 : ‖x₁ - x₀‖ ^ 2 = τ ^ 2 * ∑ i : Fin s, ∑ j : Fin s, w i * w j * ⟪v i, v j⟫_ℝ := by
    rw [hx, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hsq_id, hterm1, hterm2]

private lemma weighted_rk_diff_inner_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℕ} (T : ButcherTableau s) (τ : ℝ) (y : E) (yTilde z : Fin s → E)
    (hdiff : ∀ i : Fin s, y - yTilde i =
      τ • (∑ j : Fin s, T.weights j • z j - ∑ j : Fin s, T.matrix i j • z j)) :
    ∑ i : Fin s, T.weights i * ⟪y, z i⟫_ℝ =
      ∑ i : Fin s, T.weights i * ⟪yTilde i, z i⟫_ℝ +
        τ * (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.weights j * ⟪z i, z j⟫_ℝ -
          ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * ⟪z i, z j⟫_ℝ) := by
  have hterm : ∀ i : Fin s,
      T.weights i * ⟪y - yTilde i, z i⟫_ℝ =
        τ * (∑ j : Fin s, T.weights i * T.weights j * ⟪z i, z j⟫_ℝ -
          ∑ j : Fin s, T.weights i * T.matrix i j * ⟪z i, z j⟫_ℝ) := fun i ↦ by
    rw [hdiff i, real_inner_smul_left, inner_sub_left, sum_inner, sum_inner]
    simp_rw [real_inner_smul_left, real_inner_comm _ (z i), ← mul_assoc]
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross : ∑ i : Fin s, T.weights i * ⟪y, z i⟫_ℝ -
      ∑ i : Fin s, T.weights i * ⟪yTilde i, z i⟫_ℝ =
      ∑ i : Fin s, T.weights i * ⟪y - yTilde i, z i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_left]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib] at hcross
  linarith

/-- **Exact pre-projection Burrage–Butcher energy identity** for one step of the LEQRK-DG scheme:
$E(q_h^{n+1}, U^{n+1}) - E(q_h^n, U_h^n) = -\tau \sum_i b_i \|\xi_{ih}\|^2
- \frac{\tau^2}{2} \sum_{i,j} M_{ij} \langle L_h \xi_{ih}, L_h \xi_{jh} \rangle
- \tau^2 \sum_{i,j} M_{ij} \langle l_i, l_j \rangle$. -/
theorem modifiedEnergy_preProj_sub_discreteEnergy
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (hG_symm : ∀ w v : Vh, G w v = G v w) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    {u_n q_n U_nh : Vh} (hq_n : q_n = dgDiscreteOp G u_n)
    {step : LEQRKDGStageStep Vh s} (hstep : IsLEQRKDGStep T G τ hH u_n U_nh step) :
    modifiedEnergy (step.qNext : Lp ℝ 2 μ) step.auxRawNext - discreteEnergy q_n U_nh =
      -τ * (∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2) -
      (τ ^ 2 / 2 : ℝ) * (∑ i : Fin s, ∑ j : Fin s,
        T.burrageButcherMatrix i j *
          ⟪(dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ),
            (dgDiscreteOp G (step.ξ j) : Lp ℝ 2 μ)⟫_ℝ) -
      τ ^ 2 * (∑ i : Fin s, ∑ j : Fin s,
        T.burrageButcherMatrix i j * ⟪step.l i, step.l j⟫_ℝ) := by
  obtain ⟨hu_next, hq_next, hU_raw, _, h37a, h37b, h37c, h38a, h38b⟩ := hstep
  have hq_tilde : ∀ i : Fin s, step.qTilde i = dgDiscreteOp G (step.uTilde i) := fun i ↦
    (eq_dgDiscreteOp_iff G).mpr (h37b i)
  have hq_diff_u : (step.qNext : Lp ℝ 2 μ) - (q_n : Lp ℝ 2 μ) =
      τ • ∑ i : Fin s, T.weights i • (dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ) := by
    have hv : step.qNext - q_n = τ • ∑ i : Fin s, T.weights i • dgDiscreteOp G (step.ξ i) := by
      rw [hq_next, hq_n, hu_next, map_add, map_smul, map_sum]
      simp_rw [map_smul, add_sub_cancel_left]
    rw [← Submodule.coe_sub, hv, SetLike.val_smul, coe_sum_fin]
  have hq_sub : ∀ i : Fin s, (step.qNext : Lp ℝ 2 μ) - (step.qTilde i : Lp ℝ 2 μ) =
      τ • (∑ j : Fin s, T.weights j • (dgDiscreteOp G (step.ξ j) : Lp ℝ 2 μ) -
        ∑ j : Fin s, T.matrix i j • (dgDiscreteOp G (step.ξ j) : Lp ℝ 2 μ)) := fun i ↦ by
    have hv : step.qNext - step.qTilde i =
        τ • (∑ j : Fin s, T.weights j • dgDiscreteOp G (step.ξ j) -
          ∑ j : Fin s, T.matrix i j • dgDiscreteOp G (step.ξ j)) := by
      rw [hq_next, hq_tilde i, hu_next, h38a i, map_add, map_add, map_smul, map_smul, map_sum,
        map_sum]
      simp_rw [map_smul, smul_sub]; abel_nf
    rw [← Submodule.coe_sub, hv, SetLike.val_smul, Submodule.coe_sub, coe_sum_fin, coe_sum_fin]
  have hU_sub : ∀ i : Fin s, step.auxRawNext - step.auxTilde i =
      τ • (∑ j : Fin s, T.weights j • step.l j - ∑ j : Fin s, T.matrix i j • step.l j) := fun i ↦ by
    rw [hU_raw, h38b i, smul_sub]; abel_nf
  have hG_stage : ∀ i : Fin s,
      ⟪(step.qTilde i : Lp ℝ 2 μ), (dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ)⟫_ℝ =
        -‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2 - 2 * ⟪step.auxTilde i, step.l i⟫_ℝ := fun i ↦ by
    rw [real_inner_comm, inner_dgDiscreteOp_left, hG_symm]
    have hphi := h37a i (step.ξ i)
    rw [real_inner_self_eq_norm_sq] at hphi
    have hUl : ⟪lpSmulTop (hH i) (step.auxTilde i), (step.ξ i : Lp ℝ 2 μ)⟫_ℝ =
        2 * ⟪step.auxTilde i, step.l i⟫_ℝ := by
      rw [h37c i, inner_smul_right, inner_lpSmulTop_comm]; ring
    linarith
  have h_q_norm := norm_sq_sub_eq_rk_sum T.weights τ (q_n : Lp ℝ 2 μ) (step.qNext : Lp ℝ 2 μ)
    (fun i ↦ (dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ)) hq_diff_u
  have h_U_norm := norm_sq_sub_eq_rk_sum T.weights τ (U_nh : Lp ℝ 2 μ) step.auxRawNext step.l
    (by rw [hU_raw]; abel)
  have hq_rel := weighted_rk_diff_inner_sum T τ (step.qNext : Lp ℝ 2 μ)
    (fun i ↦ (step.qTilde i : Lp ℝ 2 μ))
    (fun i ↦ (dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ)) hq_sub
  have hU_rel := weighted_rk_diff_inner_sum T τ step.auxRawNext step.auxTilde step.l hU_sub
  have hq_tilde_sum :
      ∑ i : Fin s, T.weights i *
          ⟪(step.qTilde i : Lp ℝ 2 μ), (dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ)⟫_ℝ =
        -(∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2) -
          2 * ∑ i : Fin s, T.weights i * ⟪step.auxTilde i, step.l i⟫_ℝ := by
    have hpt : ∀ i : Fin s,
        T.weights i * ⟪(step.qTilde i : Lp ℝ 2 μ), (dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ)⟫_ℝ =
          -(T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2) -
            2 * (T.weights i * ⟪step.auxTilde i, step.l i⟫_ℝ) := fun i ↦ by
      rw [hG_stage i]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h_bb_L :
      ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j *
          ⟪(dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ),
            (dgDiscreteOp G (step.ξ j) : Lp ℝ 2 μ)⟫_ℝ =
        2 * (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j *
          ⟪(dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ),
            (dgDiscreteOp G (step.ξ j) : Lp ℝ 2 μ)⟫_ℝ) -
        ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.weights j *
          ⟪(dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ),
            (dgDiscreteOp G (step.ξ j) : Lp ℝ 2 μ)⟫_ℝ :=
    sum_burrageButcherMatrix_bilinear T fun _ _ ↦ real_inner_comm _ _
  have h_bb_l :
      ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j * ⟪step.l i, step.l j⟫_ℝ =
        2 * (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * ⟪step.l i, step.l j⟫_ℝ) -
        ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.weights j * ⟪step.l i, step.l j⟫_ℝ :=
    sum_burrageButcherMatrix_bilinear T fun _ _ ↦ real_inner_comm _ _
  have hE_split :
      modifiedEnergy (step.qNext : Lp ℝ 2 μ) step.auxRawNext - discreteEnergy q_n U_nh =
        (1 / 2 : ℝ) * (‖(step.qNext : Lp ℝ 2 μ)‖ ^ 2 - ‖(q_n : Lp ℝ 2 μ)‖ ^ 2) +
          (‖step.auxRawNext‖ ^ 2 - ‖(U_nh : Lp ℝ 2 μ)‖ ^ 2) := by
    rw [modifiedEnergy_def, discreteEnergy_def, modifiedEnergy_def]; ring
  rw [hE_split, h_q_norm, h_U_norm, hq_rel, hU_rel, hq_tilde_sum, h_bb_L, h_bb_l]
  ring

/-- **Unconditional discrete energy stability**: for any algebraically stable Butcher tableau
`T` (`b_i ≥ 0` and Burrage–Butcher matrix `M` positive semidefinite), symmetric bilinear form `G`,
and `0 ≤ τ`, every solution step of the LEQRK-DG scheme satisfies
$E_h^{n+1} \le E_h^n - \tau \sum_{i=1}^s b_i \|\xi_{ih}\|_{L^2}^2 \le E_h^n$. -/
theorem discreteEnergy_le_of_isLEQRKDGStep
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    {T : ButcherTableau s} (hT : T.IsAlgebraicallyStable)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {H_star : Fin s → α → ℝ} {hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ}
    {u_n q_n U_nh : Vh} (hq_n : q_n = dgDiscreteOp G u_n)
    {step : LEQRKDGStageStep Vh s} (hstep : IsLEQRKDGStep T G τ hH u_n U_nh step) :
    discreteEnergy step.qNext step.auxNext ≤
        discreteEnergy q_n U_nh -
          τ * ∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2 ∧
      discreteEnergy step.qNext step.auxNext ≤ discreteEnergy q_n U_nh := by
  have hproj_le : discreteEnergy step.qNext step.auxNext ≤
      modifiedEnergy (step.qNext : Lp ℝ 2 μ) step.auxRawNext := by
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    have hU_eq : step.auxNext = Vh.orthogonalProjectionOnto step.auxRawNext := hstep.2.2.2.1
    rw [discreteEnergy_def, hU_eq]
    exact modifiedEnergy_orthogonalProjectionOnto_le _ _
  have hid := modifiedEnergy_preProj_sub_discreteEnergy T G hG_symm τ hH hq_n hstep
  have hM1 : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j *
      ⟪(dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ), (dgDiscreteOp G (step.ξ j) : Lp ℝ 2 μ)⟫_ℝ :=
    sum_burrageButcherMatrix_inner_nonneg hT fun i ↦ (dgDiscreteOp G (step.ξ i) : Lp ℝ 2 μ)
  have hM2 : 0 ≤ ∑ i : Fin s, ∑ j : Fin s,
      T.burrageButcherMatrix i j * ⟪step.l i, step.l j⟫_ℝ :=
    sum_burrageButcherMatrix_inner_nonneg hT step.l
  have hb_sum : 0 ≤ ∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hT.1 i) (sq_nonneg _)
  have h1 : discreteEnergy step.qNext step.auxNext ≤
      discreteEnergy q_n U_nh - τ * ∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2 := by
    have hsq1 : 0 ≤ (τ ^ 2 / 2 : ℝ) := by positivity
    have hsq2 : 0 ≤ τ ^ 2 := sq_nonneg τ
    nlinarith
  exact ⟨h1, h1.trans (sub_le_self _ (mul_nonneg hτ hb_sum))⟩

/-- Concrete specialization of unconditional discrete energy stability to `dgSubmodule hmesh k`
and `dgBilinearForm hmesh k a θ bdryPartner` with `ieqAuxFactor Phi C₀`: bilinear symmetry and
$L^\infty(\Omega)$ regularity of `H(u_{ih}^{n,*})` are discharged automatically. -/
theorem discreteEnergy_le_of_isLEQRKDGStep_dgSubmodule
    {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi) (hpos : ∀ w : ℝ, 0 < Phi w + C₀)
    {s : ℕ} {T : ButcherTableau s} (hT : T.IsAlgebraicallyStable)
    {τ : ℝ} (hτ : 0 ≤ τ) (u_star : Fin s → dgSubmodule hmesh k)
    {u_n q_n U_nh : dgSubmodule hmesh k}
    (hq_n : q_n = meshDiscreteOp hmesh k a θ bdryPartner u_n)
    {step : LEQRKDGStageStep (dgSubmodule hmesh k) s}
    (hstep : IsLEQRKDGStep T (dgBilinearForm hmesh k a θ bdryPartner) τ
      (fun i ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh k hPhi hpos (u_star i))
      u_n U_nh step) :
    discreteEnergy step.qNext step.auxNext ≤
        discreteEnergy q_n U_nh -
          τ * ∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 ∧
      discreteEnergy step.qNext step.auxNext ≤ discreteEnergy q_n U_nh :=
  discreteEnergy_le_of_isLEQRKDGStep hT (dgBilinearForm hmesh k a θ bdryPartner)
    (dgBilinearForm_symm hmesh k a θ bdryPartner) hτ hq_n hstep

end EnergyStability

/-! ### 4. Sharp Repaired Unique Solvability and Canonical Step Solver -/

section UniqueSolvability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The reduced stage linear operator `ξ ↦ (i ↦ ξ_i + L_h(L_h(τ ∑_j a_{ij} ξ_j)) +
τ / 2 • Π(H_i * ∑_j a_{ij} H_j ξ_j))` on `Fin s → Vh`. -/
def leqrkStageOp {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ) :
    (Fin s → Vh) →ₗ[ℝ] (Fin s → Vh) :=
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let P : Lp ℝ 2 μ →L[ℝ] Vh := Vh.orthogonalProjectionOnto
  let L : Vh →ₗ[ℝ] Vh := dgDiscreteOp G
  { toFun := fun ξ i ↦
      ξ i + τ • ∑ j : Fin s, T.matrix i j •
        (L (L (ξ j)) + (1 / 2 : ℝ) • P (lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ))))
    map_add' := fun ξ η ↦ by
      funext i
      dsimp only [Pi.add_apply]
      have hterm : ∀ j : Fin s,
          T.matrix i j •
            (L (L (ξ j + η j)) + (1 / 2 : ℝ) •
              P (lpSmulTop (hH i) (lpSmulTop (hH j) ((ξ j + η j : Vh) : Lp ℝ 2 μ)))) =
          T.matrix i j •
            (L (L (ξ j)) + (1 / 2 : ℝ) •
              P (lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ)))) +
          T.matrix i j •
            (L (L (η j)) + (1 / 2 : ℝ) •
              P (lpSmulTop (hH i) (lpSmulTop (hH j) (η j : Lp ℝ 2 μ)))) := fun j ↦ by
        rw [Submodule.coe_add, map_add, map_add, map_add, map_add, map_add, smul_add, smul_add,
          smul_add]
        module
      simp_rw [hterm, Finset.sum_add_distrib, smul_add]
      abel
    map_smul' := fun c ξ ↦ by
      funext i
      dsimp only [Pi.smul_apply, RingHom.id_apply]
      have hterm : ∀ j : Fin s,
          T.matrix i j •
            (L (L (c • ξ j)) + (1 / 2 : ℝ) •
              P (lpSmulTop (hH i) (lpSmulTop (hH j) ((c • ξ j : Vh) : Lp ℝ 2 μ)))) =
          c • (T.matrix i j •
            (L (L (ξ j)) + (1 / 2 : ℝ) •
              P (lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ))))) := fun j ↦ by
        rw [SetLike.val_smul, map_smul, map_smul, map_smul, map_smul, map_smul, smul_comm _ c,
          ← smul_add, smul_comm _ c]
      simp_rw [hterm, ← Finset.smul_sum, smul_comm τ c, smul_add] }

@[simp, grind =]
theorem leqrkStageOp_apply {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (ξ : Fin s → Vh) (i : Fin s) :
    leqrkStageOp T G τ hH ξ i =
      let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
      ξ i + τ • ∑ j : Fin s, T.matrix i j •
        (dgDiscreteOp G (dgDiscreteOp G (ξ j)) + (1 / 2 : ℝ) •
          Vh.orthogonalProjectionOnto (lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ)))) :=
  rfl

/-- Construct the full `LEQRKDGStageStep` determined by a stage vector `ξ : Fin s → Vh`. -/
def stageStepOfStages {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (ξ : Fin s → Vh) : LEQRKDGStageStep Vh s :=
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let uTilde : Fin s → Vh := fun i ↦ u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j
  let qTilde : Fin s → Vh := fun i ↦ dgDiscreteOp G (uTilde i)
  let l : Fin s → Lp ℝ 2 μ := fun i ↦ (1 / 2 : ℝ) • lpSmulTop (hH i) (ξ i : Lp ℝ 2 μ)
  let auxTilde : Fin s → Lp ℝ 2 μ := fun i ↦
    (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • l j
  let uNext : Vh := u_n + τ • ∑ i : Fin s, T.weights i • ξ i
  let qNext : Vh := dgDiscreteOp G uNext
  let auxRawNext : Lp ℝ 2 μ := (U_nh : Lp ℝ 2 μ) + τ • ∑ i : Fin s, T.weights i • l i
  let auxNext : Vh := Vh.orthogonalProjectionOnto auxRawNext
  { ξ := ξ
    qTilde := qTilde
    uTilde := uTilde
    l := l
    auxTilde := auxTilde
    uNext := uNext
    qNext := qNext
    auxRawNext := auxRawNext
    auxNext := auxNext }

@[simp, grind =]
theorem stageStepOfStages_ξ {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (ξ : Fin s → Vh) :
    (stageStepOfStages T G τ hH u_n U_nh ξ).ξ = ξ := rfl

theorem leqrkStageOp_apply_sub_rhs_iff {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    {s : ℕ} (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (ξ : Fin s → Vh) :
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    let rhs : Fin s → Vh := fun i ↦
      -(dgDiscreteOp G (dgDiscreteOp G u_n) +
        Vh.orthogonalProjectionOnto (lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ)))
    IsLEQRKDGStep T G τ hH u_n U_nh (stageStepOfStages T G τ hH u_n U_nh ξ) ↔
      leqrkStageOp T G τ hH ξ = rhs := by
  intro _ rhs
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let P : Lp ℝ 2 μ →L[ℝ] Vh := Vh.orthogonalProjectionOnto
  let L : Vh →ₗ[ℝ] Vh := dgDiscreteOp G
  have hproj_inner : ∀ (u : Lp ℝ 2 μ) (φ : Vh),
      ⟪(P u : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = ⟪u, (φ : Lp ℝ 2 μ)⟫_ℝ := fun u φ ↦ by
    have hp : ⟪u - Vh.starProjection u, (φ : Lp ℝ 2 μ)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero u _ φ.2
    rw [inner_sub_left, sub_eq_zero] at hp
    simpa [P] using hp.symm
  have heq_rhs : ∀ i : Fin s,
      (∀ φ : Vh,
        ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G ((stageStepOfStages T G τ hH u_n U_nh ξ).qTilde i) φ -
            ⟪lpSmulTop (hH i) ((stageStepOfStages T G τ hH u_n U_nh ξ).auxTilde i),
              (φ : Lp ℝ 2 μ)⟫_ℝ) ↔
      leqrkStageOp T G τ hH ξ i = rhs i := fun i ↦ by
    have hL2 : ∀ v φ : Vh, G (L v) φ = ⟪(L (L v) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ := fun v φ ↦ by
      rw [inner_dgDiscreteOp_left]
    have hq_exp : (stageStepOfStages T G τ hH u_n U_nh ξ).qTilde i =
        L u_n + τ • ∑ j : Fin s, T.matrix i j • L (ξ j) := by
      dsimp only [stageStepOfStages, L]
      rw [map_add, map_smul, map_sum]
      simp_rw [map_smul]
    have hU_exp : lpSmulTop (hH i) ((stageStepOfStages T G τ hH u_n U_nh ξ).auxTilde i) =
        lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ) +
          τ • ∑ j : Fin s, T.matrix i j •
            ((1 / 2 : ℝ) • lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ))) := by
      dsimp only [stageStepOfStages]
      rw [map_add, map_smul, map_sum]
      simp_rw [map_smul]
    have hinner : ∀ φ : Vh,
        ⟪(leqrkStageOp T G τ hH ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ -
            ⟪(rhs i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
            G ((stageStepOfStages T G τ hH u_n U_nh ξ).qTilde i) φ +
            ⟪lpSmulTop (hH i) ((stageStepOfStages T G τ hH u_n U_nh ξ).auxTilde i),
              (φ : Lp ℝ 2 μ)⟫_ℝ := fun φ ↦ by
      dsimp only [leqrkStageOp, LinearMap.coe_mk, AddHom.coe_mk, rhs]
      rw [hq_exp, hU_exp, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
        LinearMap.sum_apply, hL2 u_n φ]
      simp only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_sum, Submodule.coe_neg,
        inner_add_left, inner_neg_left, real_inner_smul_left, map_smul, LinearMap.smul_apply,
        hL2, inner_dgDiscreteOp_left, smul_eq_mul]
      have hLHS_sum :
          ⟪∑ j : Fin s, T.matrix i j •
            ((L (L (ξ j)) : Lp ℝ 2 μ) + (1 / 2 : ℝ) •
              (P (lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ))) : Lp ℝ 2 μ)),
              (φ : Lp ℝ 2 μ)⟫_ℝ =
          ∑ j : Fin s, (T.matrix i j * ⟪(L (L (ξ j)) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
            T.matrix i j * ((1 / 2 : ℝ) *
              ⟪lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ)), (φ : Lp ℝ 2 μ)⟫_ℝ)) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hproj_inner]
        ring
      have hRHS_sum :
          ⟪∑ j : Fin s, T.matrix i j •
            ((1 / 2 : ℝ) • lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ))),
              (φ : Lp ℝ 2 μ)⟫_ℝ =
          ∑ j : Fin s, T.matrix i j * ((1 / 2 : ℝ) *
            ⟪lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ)), (φ : Lp ℝ 2 μ)⟫_ℝ) := by
        rw [sum_inner]
        refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin s)) = Finset.univ) fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_left]
      have hU_proj : ⟪(Vh.orthogonalProjectionOnto (lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ)) :
            Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          ⟪lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ := hproj_inner _ φ
      change ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ + τ *
            ⟪∑ j : Fin s, T.matrix i j •
              ((L (L (ξ j)) : Lp ℝ 2 μ) + (1 / 2 : ℝ) •
                (P (lpSmulTop (hH i) (lpSmulTop (hH j) (ξ j : Lp ℝ 2 μ))) : Lp ℝ 2 μ)),
              (φ : Lp ℝ 2 μ)⟫_ℝ -
          -(G (L u_n) φ +
            ⟪(Vh.orthogonalProjectionOnto (lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ)) : Lp ℝ 2 μ),
              (φ : Lp ℝ 2 μ)⟫_ℝ) = _
      rw [hL2 u_n φ, hLHS_sum, hRHS_sum, hU_proj, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [← Finset.mul_sum]
      ring
    constructor
    · intro hφ
      apply ext_inner_right ℝ
      intro φ
      change ⟪(leqrkStageOp T G τ hH ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
        ⟪(rhs i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ
      have h0 := hinner φ
      linarith [hφ φ]
    · intro heq φ
      have h0 := hinner φ
      have hcongr : ⟪(leqrkStageOp T G τ hH ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          ⟪(rhs i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ := by rw [heq]
      linarith
  constructor
  · intro hstep
    funext i
    exact (heq_rhs i).mp (hstep.2.2.2.2.1 i)
  · intro heq
    refine ⟨rfl, rfl, rfl, rfl, fun i ↦ (heq_rhs i).mpr (congrFun heq i), fun i ψ ↦ ?_,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    dsimp only [stageStepOfStages]
    rw [inner_dgDiscreteOp_left]

theorem eq_stageStepOfStages_of_isLEQRKDGStep
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    {T : ButcherTableau s} {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {τ : ℝ}
    {H_star : Fin s → α → ℝ} {hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ}
    {u_n U_nh : Vh} {step : LEQRKDGStageStep Vh s}
    (hstep : IsLEQRKDGStep T G τ hH u_n U_nh step) :
    step = stageStepOfStages T G τ hH u_n U_nh step.ξ := by
  obtain ⟨hu_next, hq_next, hU_raw, hU_next, _, h37b, h37c, h38a, h38b⟩ := hstep
  have hqt : step.qTilde = (stageStepOfStages T G τ hH u_n U_nh step.ξ).qTilde := by
    ext1 i
    exact (eq_dgDiscreteOp_iff G).mpr (fun ψ ↦ by
      rw [h37b i ψ, h38a i])
  have hl : step.l = (stageStepOfStages T G τ hH u_n U_nh step.ξ).l := by
    ext1 i; exact h37c i
  have hut : step.uTilde = (stageStepOfStages T G τ hH u_n U_nh step.ξ).uTilde := by
    ext1 i; exact h38a i
  have hUt : step.auxTilde = (stageStepOfStages T G τ hH u_n U_nh step.ξ).auxTilde := by
    ext1 i; rw [h38b i, hl]; rfl
  have hqn : step.qNext = (stageStepOfStages T G τ hH u_n U_nh step.ξ).qNext := by
    rw [hq_next, hu_next]; rfl
  have hUr : step.auxRawNext = (stageStepOfStages T G τ hH u_n U_nh step.ξ).auxRawNext := by
    rw [hU_raw, hl]; rfl
  have hUn : step.auxNext = (stageStepOfStages T G τ hH u_n U_nh step.ξ).auxNext := by
    rw [hU_next, hUr]; rfl
  rcases step with ⟨ξ', qt', ut', l', Ut', un', qn', Ur', Un'⟩
  dsimp only at hqt hl hut hUt hu_next hqn hUr hUn
  subst hqt hl hut hUt hu_next hqn hUr hUn
  rfl

theorem injective_leqrkStageOp {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ) :
    Function.Injective (leqrkStageOp T G τ hH) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  let step := stageStepOfStages T G τ hH (0 : Vh) (0 : Vh) ξ
  have hstep : IsLEQRKDGStep T G τ hH (0 : Vh) (0 : Vh) step := by
    refine (leqrkStageOp_apply_sub_rhs_iff T G τ hH 0 0 ξ).mpr ?_
    rw [hξ]
    ext i
    simp
  have hq0 : (0 : Vh) = dgDiscreteOp G (0 : Vh) := by simp
  have hstab := (discreteEnergy_le_of_isLEQRKDGStep hT G hG_symm hτ.le hq0 hstep).1
  have hE0 : discreteEnergy (0 : Vh) (0 : Vh) = 0 := by simp [discreteEnergy_eq_zero_iff]
  have hEnn : 0 ≤ discreteEnergy step.qNext step.auxNext := discreteEnergy_nonneg _ _
  have hb_sum : ∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2 ≤ 0 := by
    have hmul : τ * ∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2 ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul hτ
  have hsum_eq0 : ∑ i : Fin s, T.weights i * ‖(step.ξ i : Lp ℝ 2 μ)‖ ^ 2 = 0 :=
    le_antisymm hb_sum (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hT.1 i) (sq_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hT.1 i) (sq_nonneg _)] at hsum_eq0
  ext1 i
  have hi := hsum_eq0 i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with hbi | hnorm
  · exact ((hb i).ne' hbi).elim
  · have hcoe : (ξ i : Lp ℝ 2 μ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact Subtype.ext hcoe

/-- **Bijectivity of `leqrkStageOp`** for any algebraically stable Butcher tableau with strictly
positive weights $b_i > 0$ and $\tau > 0$. -/
theorem bijective_leqrkStageOp {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ) :
    Function.Bijective (leqrkStageOp T G τ hH) :=
  have hinj := injective_leqrkStageOp T hT hb G hG_symm hτ hH
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Bonus lemma for prediction/correction**: invertibility of the homogeneous ($H = 0$) stage
linear operator $\xi \mapsto (i \mapsto \xi_i + \tau \sum_j a_{ij} L_h^2 \xi_j)$ on `Fin s → Vh`
whenever `T` is algebraically stable with $b_i > 0$ and $\tau > 0$. -/
theorem bijective_zeroHStageOp {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ) :
    Function.Bijective (fun ξ : Fin s → Vh ↦ fun i ↦
      ξ i + τ • ∑ j : Fin s, T.matrix i j • dgDiscreteOp G (dgDiscreteOp G (ξ j))) := by
  have hH0 : ∀ i : Fin s, MemLp (fun _ : α ↦ (0 : ℝ)) (∞ : ℝ≥0∞) μ := fun _ ↦
    memLp_top_of_bound aestronglyMeasurable_zero 0 (.of_forall fun _ ↦ by simp)
  have hbij := bijective_leqrkStageOp T hT hb G hG_symm hτ hH0
  have heq : (leqrkStageOp T G τ hH0 : (Fin s → Vh) → (Fin s → Vh)) =
    fun ξ i ↦ ξ i + τ • ∑ j : Fin s, T.matrix i j • dgDiscreteOp G (dgDiscreteOp G (ξ j)) := by
    funext ξ i
    have hsmul0 : ∀ f : Lp ℝ 2 μ, lpSmulTop (hH0 i) f = 0 := fun f ↦ Lp.ext <| by
      filter_upwards [coeFn_lpSmulTop_ae (hH0 i) f,
        Lp.coeFn_zero ℝ 2 μ] with x hx hz
      rw [hx, hz, zero_mul]; rfl
    simp only [leqrkStageOp_apply, hsmul0, map_zero, smul_zero, add_zero]
  simpa only [heq] using hbij

/-- **Unique solvability of the LEQRK-DG scheme**: for any algebraically stable Butcher tableau `T`
with strictly positive weights `∀ i, 0 < T.weights i`, symmetric bilinear form `G`, and `0 < τ`,
the LEQRK-DG step equations admit a **unique** solution `step : LEQRKDGStageStep Vh s` for
arbitrary `u_n, U_nh : Vh` and `H_star` (`∀ i, MemLp (H_star i) ∞ μ`). -/
theorem existsUnique_isLEQRKDGStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) :
    ∃! step : LEQRKDGStageStep Vh s, IsLEQRKDGStep T G τ hH u_n U_nh step := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let rhs : Fin s → Vh := fun i ↦
    -(dgDiscreteOp G (dgDiscreteOp G u_n) +
      Vh.orthogonalProjectionOnto (lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ)))
  obtain ⟨ξ, hξ, hξ_uniq⟩ := (bijective_leqrkStageOp T hT hb G hG_symm hτ hH).existsUnique rhs
  refine ⟨stageStepOfStages T G τ hH u_n U_nh ξ, ?_, fun step' hstep' ↦ ?_⟩
  · exact (leqrkStageOp_apply_sub_rhs_iff T G τ hH u_n U_nh ξ).mpr hξ
  · have hdata : step' = stageStepOfStages T G τ hH u_n U_nh step'.ξ :=
      eq_stageStepOfStages_of_isLEQRKDGStep hstep'
    have hξ' : leqrkStageOp T G τ hH step'.ξ = rhs :=
      (leqrkStageOp_apply_sub_rhs_iff T G τ hH u_n U_nh step'.ξ).mp (hdata ▸ hstep')
    rw [hdata, hξ_uniq step'.ξ hξ']

/-- Canonical unique LEQRK-DG step operator when `T` is algebraically stable with positive weights
and `0 < τ`. -/
def leqrkDGStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) : LEQRKDGStageStep Vh s :=
  (existsUnique_isLEQRKDGStep T hT hb G hG_symm hτ hH u_n U_nh).choose

theorem isLEQRKDGStep_leqrkDGStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) :
    IsLEQRKDGStep T G τ hH u_n U_nh (leqrkDGStep T hT hb G hG_symm hτ hH u_n U_nh) :=
  (existsUnique_isLEQRKDGStep T hT hb G hG_symm hτ hH u_n U_nh).choose_spec.1

theorem eq_leqrkDGStep_of_isLEQRKDGStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    {s : ℕ} (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    {u_n U_nh : Vh} {step : LEQRKDGStageStep Vh s}
    (hstep : IsLEQRKDGStep T G τ hH u_n U_nh step) :
    step = leqrkDGStep T hT hb G hG_symm hτ hH u_n U_nh :=
  (existsUnique_isLEQRKDGStep T hT hb G hG_symm hτ hH u_n U_nh).choose_spec.2 step hstep

/-- Concrete specialization of unique solvability on `dgSubmodule hmesh k` with
`dgBilinearForm hmesh k a θ bdryPartner` and `ieqAuxFactor Phi C₀`. -/
theorem existsUnique_isLEQRKDGStep_dgSubmodule
    {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi) (hpos : ∀ w : ℝ, 0 < Phi w + C₀)
    {s : ℕ} (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i) {τ : ℝ} (hτ : 0 < τ)
    (u_star : Fin s → dgSubmodule hmesh k) (u_n U_nh : dgSubmodule hmesh k) :
    ∃! step : LEQRKDGStageStep (dgSubmodule hmesh k) s,
      IsLEQRKDGStep T (dgBilinearForm hmesh k a θ bdryPartner) τ
        (fun i ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh k hPhi hpos (u_star i))
        u_n U_nh step :=
  existsUnique_isLEQRKDGStep T hT hb (dgBilinearForm hmesh k a θ bdryPartner)
    (dgBilinearForm_symm hmesh k a θ bdryPartner) hτ
    (fun i ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh k hPhi hpos (u_star i)) u_n U_nh

end UniqueSolvability


end Papers.arxiv_2101_00152

end
