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

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Continuous Elliptic Optimal Control with Energy Regularization

This module formalizes the continuous distributed elliptic optimal control problem with energy
regularization from Section 1 (`\section{Introduction}`, lines 103–235) of Langer, Steinbach,
and Yang (`arXiv:2102.03515`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

On a 3D open domain `Ω ⊆ ℝ³`, given a desired target state `uBar ∈ L²(Ω)` and a regularization
parameter `ρ > 0`, one minimizes the energy-regularized tracking functional
`J(u, z) = (1/2) ‖u - uBar‖_{L²(Ω)}² + (ρ/2) ‖z‖_{H⁻¹(Ω)}²` over `(u, z) ∈ H¹₀(Ω) × H⁻¹(Ω)`
subject to `-Δu = z` in `Ω`, `u = 0` on `∂Ω`. Eliminating `z = -Δu` via the isometric identity
`‖-Δu‖_{H⁻¹(Ω)} = ‖∇u‖_{L²(Ω)}` and solving the first-order optimality system reduces the
problem to the singularly perturbed reaction-diffusion variational problem
`ρ ∫_Ω ∇u · ∇v + ∫_Ω u v = ∫_Ω uBar v` for all `v ∈ H¹₀(Ω)`.

## Main declarations

* `Papers.arxiv_2102_03515.dirichletInner`, `Papers.arxiv_2102_03515.dirichletNorm`:
  the `H¹₀(Ω)` Dirichlet inner product and seminorm/norm, equivalent to the Sobolev graph norm
  on bounded domains via Poincaré's inequality.
* `Papers.arxiv_2102_03515.hMinusOneNorm`: the dual norm on `H⁻¹(Ω) = (H¹₀(Ω))*` induced by
  `dirichletNorm`.
* `Papers.arxiv_2102_03515.weakNegLaplacian` and
  `Papers.arxiv_2102_03515.hMinusOneNorm_weakNegLaplacian_eq`: the weak operator
  `-Δ : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)` and the identity `‖-Δu‖_{H⁻¹(Ω)} = ‖∇u‖_{L²(Ω)}`.
* `Papers.arxiv_2102_03515.costFunctional`, `Papers.arxiv_2102_03515.reducedCostFunctional`,
  and `Papers.arxiv_2102_03515.costFunctional_eq_reducedCostFunctional_of_state`: the full and
  reduced objective functionals and their agreement on the state constraint manifold.
* `Papers.arxiv_2102_03515.reactionDiffusionForm`,
  `Papers.arxiv_2102_03515.isCoercive_reactionDiffusionForm`, and
  `Papers.arxiv_2102_03515.continuousState`: the reaction-diffusion bilinear form `a_ρ`,
  its coercivity with constant `min ρ 1 > 0`, and its Lax–Milgram solution `u_ρ`.
* `Papers.arxiv_2102_03515.optimalitySystem_iff_isWeakReactionDiffusion` and
  `Papers.arxiv_2102_03515.continuousState_isUniqueGlobalMinimizer`: equivalence of the KKT
  system with the reaction-diffusion equation and unique global optimality of `u_ρ`.
* `Papers.arxiv_2102_03515.regularization_energy_identity`,
  `Papers.arxiv_2102_03515.norm_sub_continuousState_le`, and
  `Papers.arxiv_2102_03515.norm_gradient_sub_continuousState_le`: Green's first identity and
  the `L²` and `H¹` regularization error estimates for `uBar ∈ H¹₀(Ω) ∩ H²(Ω)`.

## Source correspondence

* `\eqref{eq:optcon}`, lines 108–112: `costFunctional`.
* `\eqref{eq:state}`, lines 115–118 & line 125: `weakNegLaplacian`,
  `hMinusOneNorm_weakNegLaplacian_eq`, `costFunctional_eq_reducedCostFunctional_of_state`.
* `\eqref{eq:adjoint}`, `\eqref{eq:grad}`, `\eqref{eq:sigular}`, lines 129–149:
  `optimalitySystem_iff_isWeakReactionDiffusion`,
  `weakNegLaplacian_eq_inv_smul_dirichletForcing_of_isWeakReactionDiffusion`.
* `\eqref{eq:varform}`, lines 153–157: `reactionDiffusionForm`, `IsWeakReactionDiffusion`,
  `continuousState`.
* `\eqref{eq:errest}` & `\eqref{eq:errest H1}` (`s = 2`), lines 164–173:
  `norm_sub_continuousState_le`, `norm_gradient_sub_continuousState_le`.

## Formalization Notes

* None in Section 1 (`\section{Introduction}`, lines 103–235).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03515

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

section GeneralMeasure

variable {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ (Fin 3))}

/-- The `H¹₀(Ω)` Dirichlet inner product `⟪∇u, ∇v⟫_{L²(Ω)}`. -/
def dirichletInner (u v : TauCeti.W1p0 mu Omega 2) : ℝ :=
  ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
    TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ

/-- Definitional expansion of `dirichletInner`. -/
theorem dirichletInner_def (u v : TauCeti.W1p0 mu Omega 2) :
    dirichletInner u v =
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ := by
  rw [dirichletInner]

/-- The `H¹₀(Ω)` energy seminorm/norm `‖∇u‖_{L²(Ω)}`. -/
def dirichletNorm (u : TauCeti.W1p0 mu Omega 2) : ℝ :=
  ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖

theorem dirichletInner_comm (u v : TauCeti.W1p0 mu Omega 2) :
    dirichletInner u v = dirichletInner v u :=
  real_inner_comm _ _

theorem dirichletInner_add_left (u₁ u₂ v : TauCeti.W1p0 mu Omega 2) :
    dirichletInner (u₁ + u₂) v = dirichletInner u₁ v + dirichletInner u₂ v := by
  simp only [dirichletInner, Submodule.coe_add, TauCeti.W1p.gradient_add, inner_add_left]

theorem dirichletInner_smul_left (c : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    dirichletInner (c • u) v = c * dirichletInner u v := by
  have hgrad : TauCeti.W1p.gradient ((c • u : TauCeti.W1p0 mu Omega 2) :
      TauCeti.W1p mu Omega 2) =
      c • TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) := by
    rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  simp only [dirichletInner, hgrad, inner_smul_left, RCLike.conj_to_real]

theorem dirichletNorm_nonneg (u : TauCeti.W1p0 mu Omega 2) : 0 ≤ dirichletNorm u :=
  norm_nonneg _

theorem dirichletNorm_sq_eq_dirichletInner (u : TauCeti.W1p0 mu Omega 2) :
    dirichletNorm u ^ 2 = dirichletInner u u :=
  (real_inner_self_eq_norm_sq _).symm

theorem dirichletNorm_smul (c : ℝ) (u : TauCeti.W1p0 mu Omega 2) :
    dirichletNorm (c • u) = |c| * dirichletNorm u := by
  have hgrad : TauCeti.W1p.gradient ((c • u : TauCeti.W1p0 mu Omega 2) :
      TauCeti.W1p mu Omega 2) =
      c • TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) := by
    rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  rw [dirichletNorm, hgrad, norm_smul, Real.norm_eq_abs, dirichletNorm]

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup in
theorem dirichletNorm_le_norm (u : TauCeti.W1p0 mu Omega 2) :
    dirichletNorm u ≤ ‖u‖ :=
  TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p mu Omega 2)

/-- The `H⁻¹(Ω)` dual norm on `StrongDual ℝ (W1p0 mu Omega 2)` with respect to the
`H¹₀(Ω)` Dirichlet norm `dirichletNorm v = ‖∇v‖_{L²(Ω)}`. -/
def hMinusOneNorm (z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) : ℝ :=
  sSup {r : ℝ | ∃ v : TauCeti.W1p0 mu Omega 2, dirichletNorm v ≤ 1 ∧ r = |z v|}

private theorem dirichletNorm_zero (mu : Measure (EuclideanSpace ℝ (Fin 3)))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ (Fin 3))) :
    dirichletNorm (0 : TauCeti.W1p0 mu Omega 2) = 0 := by
  simp [dirichletNorm, ← TauCeti.W1p.gradientL_apply]

theorem hMinusOneNorm_nonneg (z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) :
    0 ≤ hMinusOneNorm z := by
  by_cases hbdd : BddAbove
      {r : ℝ | ∃ v : TauCeti.W1p0 mu Omega 2, dirichletNorm v ≤ 1 ∧ r = |z v|}
  · exact le_csSup_of_le hbdd ⟨0, by simp [dirichletNorm_zero], by simp⟩ le_rfl
  · rw [hMinusOneNorm, Real.sSup_of_not_bddAbove hbdd]

theorem hMinusOneNorm_bddAbove_of_bound {z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)}
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ v : TauCeti.W1p0 mu Omega 2, |z v| ≤ M * dirichletNorm v) :
    BddAbove {r : ℝ | ∃ v : TauCeti.W1p0 mu Omega 2, dirichletNorm v ≤ 1 ∧ r = |z v|} := by
  refine ⟨M, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  exact (hbound v).trans (mul_le_of_le_one_right hM hv)

theorem hMinusOneNorm_le_of_bound {z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)}
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ v : TauCeti.W1p0 mu Omega 2, |z v| ≤ M * dirichletNorm v) :
    hMinusOneNorm z ≤ M := by
  refine csSup_le ⟨0, ⟨0, by simp [dirichletNorm_zero], by simp⟩⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  exact (hbound v).trans (mul_le_of_le_one_right hM hv)

section CoerciveOperators

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private def laplacianFormL0 (mu : Measure (EuclideanSpace ℝ (Fin 3))) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] TauCeti.W1p0 mu Omega 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0
    (memLp_top_const (TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0))

private theorem laplacianFormL0_apply (u v : TauCeti.W1p0 mu Omega 2) :
    laplacianFormL0 mu Omega u v = dirichletInner u v := by
  rw [laplacianFormL0, TauCeti.PDE.energyFormH1L0_apply]
  change TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
    (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) = dirichletInner u v
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, dirichletInner, real_inner_comm]

/-- The weak negative Dirichlet Laplacian `-Δ : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)`, sending `u` to the
functional `v ↦ ∫_Ω ⟪∇u, ∇v⟫_ℝ` (`\eqref{eq:state}`). -/
def weakNegLaplacian :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  laplacianFormL0 mu Omega

@[simp]
theorem weakNegLaplacian_apply (u v : TauCeti.W1p0 mu Omega 2) :
    weakNegLaplacian u v = dirichletInner u v :=
  laplacianFormL0_apply u v

theorem weakNegLaplacian_comm (u v : TauCeti.W1p0 mu Omega 2) :
    weakNegLaplacian u v = weakNegLaplacian v u := by
  rw [weakNegLaplacian_apply, weakNegLaplacian_apply, dirichletInner_comm]

theorem weakNegLaplacian_smul_left (c : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    weakNegLaplacian (c • u) v = c * weakNegLaplacian u v := by
  rw [weakNegLaplacian_apply, weakNegLaplacian_apply, dirichletInner_smul_left]

theorem weakNegLaplacian_eq_iff (u : TauCeti.W1p0 mu Omega 2)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) :
    weakNegLaplacian u = ℓ ↔ ∀ v : TauCeti.W1p0 mu Omega 2, dirichletInner u v = ℓ v := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [weakNegLaplacian_apply]

attribute [irreducible] weakNegLaplacian

theorem weakNegLaplacian_apply_eq_setIntegral (u v : TauCeti.W1p0 mu Omega 2) :
    weakNegLaplacian u v =
      ∫ x in Omega, ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [weakNegLaplacian_apply, dirichletInner, L2.inner_def (E := EuclideanSpace ℝ (Fin 3))]

/-- Isometric identity `‖-Δu‖_{H⁻¹(Ω)} = ‖∇u‖_{L²(Ω)}` (line 125 of `arXiv:2102.03515`). -/
theorem hMinusOneNorm_weakNegLaplacian_eq (u : TauCeti.W1p0 mu Omega 2) :
    hMinusOneNorm (weakNegLaplacian u) =
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ := by
  change hMinusOneNorm (weakNegLaplacian u) = dirichletNorm u
  have hbound : ∀ v : TauCeti.W1p0 mu Omega 2,
      |weakNegLaplacian u v| ≤ dirichletNorm u * dirichletNorm v := fun v => by
    rw [weakNegLaplacian_apply, dirichletInner]
    exact abs_real_inner_le_norm _ _
  refine le_antisymm (hMinusOneNorm_le_of_bound (dirichletNorm_nonneg u) hbound) ?_
  rcases eq_or_lt_of_le (dirichletNorm_nonneg u) with hu0 | hupos
  · rw [← hu0]
    exact hMinusOneNorm_nonneg _
  · have hinv : 0 < (dirichletNorm u)⁻¹ := inv_pos.mpr hupos
    let w : TauCeti.W1p0 mu Omega 2 := (dirichletNorm u)⁻¹ • u
    have hw : dirichletNorm w ≤ 1 := by
      rw [dirichletNorm_smul, abs_of_pos hinv, inv_mul_cancel₀ hupos.ne']
    have hval : |weakNegLaplacian u w| = dirichletNorm u := by
      rw [weakNegLaplacian_comm u w, weakNegLaplacian_smul_left, weakNegLaplacian_apply,
        ← dirichletNorm_sq_eq_dirichletInner, sq, ← mul_assoc, inv_mul_cancel₀ hupos.ne', one_mul,
        abs_of_pos hupos]
    have hmem : dirichletNorm u ∈
        {r : ℝ | ∃ v : TauCeti.W1p0 mu Omega 2,
          dirichletNorm v ≤ 1 ∧ r = |weakNegLaplacian u v|} :=
      ⟨w, hw, hval.symm⟩
    exact le_csSup_of_le (hMinusOneNorm_bddAbove_of_bound (dirichletNorm_nonneg u) hbound)
      hmem le_rfl

/-- The energy-regularized tracking cost functional
`J(u, z) = (1/2) ‖u - uBar‖_{L²(Ω)}² + (ρ/2) ‖z‖_{H⁻¹(Ω)}²` (`\eqref{eq:optcon}`). -/
def costFunctional (ρ : ℝ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : TauCeti.W1p0 mu Omega 2) (z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) - uBar‖ ^ 2 +
    (ρ / 2) * hMinusOneNorm z ^ 2

theorem costFunctional_eq_setIntegral (ρ : ℝ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : TauCeti.W1p0 mu Omega 2) (z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) :
    costFunctional ρ uBar u z =
      (1 / 2 : ℝ) *
        (∫ x in Omega, (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x - uBar x) ^ 2 ∂mu) +
      (ρ / 2) * hMinusOneNorm z ^ 2 := by
  have hnorm_sq : ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) - uBar‖ ^ 2 =
      ∫ x in Omega, (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x - uBar x) ^ 2 ∂mu := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def (E := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)) uBar] with x hx
    rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [costFunctional, hnorm_sq]

/-- The reduced objective functional obtained by substituting `z = -Δu` via
`‖-Δu‖_{H⁻¹(Ω)} = ‖∇u‖_{L²(Ω)}`. -/
def reducedCostFunctional (ρ : ℝ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : TauCeti.W1p0 mu Omega 2) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) - uBar‖ ^ 2 +
    (ρ / 2) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ ^ 2

/-- Along the state equation `-Δu = z` (`\eqref{eq:state}`), the full cost functional coincides
with the reduced cost functional. -/
theorem costFunctional_eq_reducedCostFunctional_of_state (ρ : ℝ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    {u : TauCeti.W1p0 mu Omega 2}
    {z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)} (hz : weakNegLaplacian u = z) :
    costFunctional ρ uBar u z = reducedCostFunctional ρ uBar u := by
  rw [costFunctional, reducedCostFunctional, ← hz, hMinusOneNorm_weakNegLaplacian_eq]

/-- The reaction-diffusion bilinear form
`a_ρ(u, v) = ρ ∫_Ω ∇u · ∇v + ∫_Ω u v` on `H¹₀(Ω)` (`\eqref{eq:varform}`). -/
def reactionDiffusionForm (ρ : ℝ) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] TauCeti.W1p0 mu Omega 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0
    (memLp_top_const (TauCeti.PDE.energyIntegrand (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 1))

@[simp]
theorem reactionDiffusionForm_apply (ρ : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    reactionDiffusionForm ρ u v =
      ρ * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ +
      ⟪TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ := by
  rw [reactionDiffusionForm, TauCeti.PDE.energyFormH1L0_apply, TauCeti.PDE.energyFormH1_def,
    L2.inner_def (E := EuclideanSpace ℝ (Fin 3)), TauCeti.W1p.inner_value_eq_setIntegral,
    ← integral_const_mul,
    ← integral_add
      ((L2.integrable_inner (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2))
        (TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2))).const_mul ρ)
      (by
        simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
          L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))
            (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, TauCeti.PDE.jetField_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, inner_zero_left,
    zero_mul, add_zero, one_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)

attribute [irreducible] reactionDiffusionForm

theorem reactionDiffusionForm_apply_eq_setIntegral (ρ : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    reactionDiffusionForm ρ u v =
      ρ * (∫ x in Omega, ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
      ∫ x in Omega, TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  rw [reactionDiffusionForm_apply, L2.inner_def (E := EuclideanSpace ℝ (Fin 3)),
    TauCeti.W1p.inner_value_eq_setIntegral]

theorem reactionDiffusionForm_comm (ρ : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    reactionDiffusionForm ρ u v = reactionDiffusionForm ρ v u := by
  simp only [reactionDiffusionForm_apply, real_inner_comm]

theorem norm_reactionDiffusionForm_apply_le (ρ : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    ‖reactionDiffusionForm ρ u v‖ ≤ (|ρ| + 1) * ‖u‖ * ‖v‖ := by
  rw [reactionDiffusionForm_apply, Real.norm_eq_abs]
  have h1 : |ρ * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ| ≤ |ρ| * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    calc |ρ| * |⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ|
        ≤ |ρ| * (‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ *
            ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg ρ)
      _ ≤ |ρ| * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (TauCeti.W1p.norm_gradient_le _) (TauCeti.W1p.norm_gradient_le _)
              (norm_nonneg _) (norm_nonneg u))
            (abs_nonneg ρ)
      _ = |ρ| * ‖u‖ * ‖v‖ := by ring
  have h2 : |⟪TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2),
      TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (TauCeti.W1p.norm_value_le _) (TauCeti.W1p.norm_value_le _)
        (norm_nonneg _) (norm_nonneg u))
  calc |ρ * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ +
        ⟪TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ|
      ≤ |ρ * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ| +
        |⟪TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ| := abs_add_le _ _
    _ ≤ |ρ| * ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add h1 h2
    _ = (|ρ| + 1) * ‖u‖ * ‖v‖ := by ring

/-- For every `ρ > 0`, `reactionDiffusionForm ρ` is coercive on `H¹₀(Ω)` with coercivity constant
`min ρ 1 > 0` with respect to the full `H¹(Ω)` graph norm. -/
theorem isCoercive_reactionDiffusionForm {ρ : ℝ} (hρ : 0 < ρ) :
    IsCoercive (reactionDiffusionForm (mu := mu) (Omega := Omega) ρ) := by
  refine ⟨min ρ 1, lt_min hρ zero_lt_one, fun u => ?_⟩
  rw [reactionDiffusionForm_apply,
    real_inner_self_eq_norm_sq (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)),
    real_inner_self_eq_norm_sq (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))]
  have hnorm : ‖u‖ ^ 2 =
      ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : TauCeti.W1p mu Omega 2)
  set nv := ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)‖ ^ 2
  set ng := ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ ^ 2
  calc min ρ 1 * ‖u‖ * ‖u‖
      = min ρ 1 * ‖u‖ ^ 2 := by ring
    _ = min ρ 1 * ng + min ρ 1 * nv := by rw [hnorm]; ring
    _ ≤ ρ * ng + 1 * nv :=
        add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left ρ 1) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right ρ 1) (sq_nonneg _))
    _ = ρ * ng + nv := by ring

/-- Weak variational formulation `\eqref{eq:varform}`: `u ∈ H¹₀(Ω)` solves `-ρ Δu + u = uBar`
weakly when `a_ρ(u, v) = ∫_Ω uBar v` for all `v ∈ H¹₀(Ω)`. -/
def IsWeakReactionDiffusion (ρ : ℝ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : TauCeti.W1p0 mu Omega 2) : Prop :=
  ∀ v : TauCeti.W1p0 mu Omega 2,
    reactionDiffusionForm ρ u v = TauCeti.PDE.dirichletForcing uBar v

/-- Evaluation of `IsWeakReactionDiffusion` at a test function `v ∈ H¹₀(Ω)`. -/
theorem isWeakReactionDiffusion_apply {ρ : ℝ}
    {uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsWeakReactionDiffusion ρ uBar u)
    (v : TauCeti.W1p0 mu Omega 2) :
    reactionDiffusionForm ρ u v = TauCeti.PDE.dirichletForcing uBar v := by
  rw [IsWeakReactionDiffusion] at hu
  exact hu v

/-- The unique continuous optimal state `u_ρ ∈ H¹₀(Ω)` solving `\eqref{eq:varform}`. -/
def continuousState {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    TauCeti.W1p0 mu Omega 2 :=
  (isCoercive_reactionDiffusionForm hρ).solutionOfFunctional (TauCeti.PDE.dirichletForcing uBar)

/-- The continuous optimal adjoint state `p_ρ = -ρ u_ρ ∈ H¹₀(Ω)` (`\eqref{eq:grad}`). -/
def continuousAdjoint {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    TauCeti.W1p0 mu Omega 2 :=
  (-ρ) • continuousState hρ uBar

/-- Definitional expansion of `continuousAdjoint`. -/
theorem continuousAdjoint_def {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    continuousAdjoint hρ uBar = (-ρ) • continuousState hρ uBar := by
  rfl

/-- The continuous optimal control `z_ρ = -Δu_ρ ∈ H⁻¹(Ω)` (`\eqref{eq:state}`). -/
def continuousControl {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  weakNegLaplacian (continuousState hρ uBar)

/-- Definitional expansion of `continuousControl`. -/
theorem continuousControl_def {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    continuousControl hρ uBar = weakNegLaplacian (continuousState hρ uBar) := by
  rfl

theorem isWeakReactionDiffusion_continuousState {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    IsWeakReactionDiffusion ρ uBar (continuousState hρ uBar) := fun v =>
  (isCoercive_reactionDiffusionForm hρ).apply_solutionOfFunctional_eq
    (TauCeti.PDE.dirichletForcing uBar) v

theorem eq_continuousState_of_isWeakReactionDiffusion {ρ : ℝ} (hρ : 0 < ρ)
    {uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    {u : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakReactionDiffusion ρ uBar u) :
    u = continuousState hρ uBar :=
  (isCoercive_reactionDiffusionForm hρ).eq_solutionOfFunctional hu

attribute [irreducible] continuousState

private lemma eq_of_neg_mul_eq_sub {ρ g u' f : ℝ} (h : -ρ * g = u' - f) : ρ * g + u' = f := by
  linarith

private lemma neg_mul_eq_sub_of_eq {ρ g u' f : ℝ} (h : ρ * g + u' = f) : -ρ * g = u' - f := by
  linarith

/-- Equivalence between the first-order optimality system (`\eqref{eq:state}`,
`\eqref{eq:adjoint}`, `\eqref{eq:grad}`) and the singularly perturbed reaction-diffusion
variational equation (`\eqref{eq:varform}`). -/
theorem optimalitySystem_iff_isWeakReactionDiffusion (ρ : ℝ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (u p : TauCeti.W1p0 mu Omega 2)
    (z : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) :
    (weakNegLaplacian u = z ∧
      weakNegLaplacian p =
        TauCeti.PDE.dirichletForcing
          (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) - uBar) ∧
      p + ρ • u = 0) ↔
    (IsWeakReactionDiffusion ρ uBar u ∧
      p = (-ρ) • u ∧
      z = weakNegLaplacian u) := by
  have hp_iff : p + ρ • u = 0 ↔ p = (-ρ) • u := by
    rw [add_eq_zero_iff_eq_neg, neg_smul]
  constructor
  · rintro ⟨hz, hadj, hgrad⟩
    have hp : p = (-ρ) • u := hp_iff.mp hgrad
    refine ⟨fun v => ?_, hp, hz.symm⟩
    have hadjv := (weakNegLaplacian_eq_iff p _).mp hadj v
    rw [hp, dirichletInner_smul_left, TauCeti.PDE.dirichletForcing_apply, inner_sub_left] at hadjv
    rw [reactionDiffusionForm_apply, TauCeti.PDE.dirichletForcing_apply]
    exact eq_of_neg_mul_eq_sub hadjv
  · rintro ⟨hu, hp, hz⟩
    refine ⟨hz.symm, (weakNegLaplacian_eq_iff p _).mpr fun v => ?_, hp_iff.mpr hp⟩
    have huv := hu v
    rw [reactionDiffusionForm_apply, TauCeti.PDE.dirichletForcing_apply] at huv
    rw [hp, dirichletInner_smul_left, TauCeti.PDE.dirichletForcing_apply, inner_sub_left]
    exact neg_mul_eq_sub_of_eq huv

end CoerciveOperators

/-- Control identity `z_ρ = -Δu_ρ = ρ⁻¹ (uBar - u_ρ)` (line 148 of `arXiv:2102.03515`). -/
theorem weakNegLaplacian_eq_inv_smul_dirichletForcing_of_isWeakReactionDiffusion
    {ρ : ℝ} (hρ : ρ ≠ 0)
    {uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsWeakReactionDiffusion ρ uBar u) :
    weakNegLaplacian u =
      ρ⁻¹ • TauCeti.PDE.dirichletForcing
        (uBar - TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)) := by
  have halg : ∀ g u' f : ℝ, ρ * g + u' = f → f - u' = ρ * g := fun g u' f h => by linarith
  refine ContinuousLinearMap.ext fun v => ?_
  have huv := hu v
  rw [reactionDiffusionForm_apply, TauCeti.PDE.dirichletForcing_apply] at huv
  rw [smul_apply, weakNegLaplacian_apply (u := u) (v := v), dirichletInner,
    TauCeti.PDE.dirichletForcing_apply, inner_sub_left, smul_eq_mul]
  symm
  rw [inv_mul_eq_iff_eq_mul₀ hρ]
  exact halg _ _ _ huv

/-- Exact quadratic expansion of `reducedCostFunctional` around any `u ∈ H¹₀(Ω)`. -/
theorem reducedCostFunctional_sub_eq (ρ : ℝ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (u w : TauCeti.W1p0 mu Omega 2) :
    reducedCostFunctional ρ uBar (u + w) - reducedCostFunctional ρ uBar u =
      (reactionDiffusionForm ρ u w - TauCeti.PDE.dirichletForcing uBar w) +
        ((1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2)‖ ^ 2 +
          (ρ / 2) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)‖ ^ 2) := by
  have hval_add : TauCeti.W1p.value ((u + w : TauCeti.W1p0 mu Omega 2) :
      TauCeti.W1p mu Omega 2) - uBar =
      (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) - uBar) +
        TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) := by
    rw [Submodule.coe_add, ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply]
    abel
  have hgrad_add : TauCeti.W1p.gradient ((u + w : TauCeti.W1p0 mu Omega 2) :
      TauCeti.W1p mu Omega 2) =
      TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) +
        TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2) := by
    rw [Submodule.coe_add, TauCeti.W1p.gradient_add]
  have halg : ∀ a1 a2 b1 b2 i1 i2 i3 : ℝ,
      (1 / 2 : ℝ) * (a1 ^ 2 + 2 * (i1 - i2) + a2 ^ 2) +
        (ρ / 2) * (b1 ^ 2 + 2 * i3 + b2 ^ 2) -
        ((1 / 2 : ℝ) * a1 ^ 2 + (ρ / 2) * b1 ^ 2) =
      ((ρ * i3 + i1) - i2) + ((1 / 2 : ℝ) * a2 ^ 2 + (ρ / 2) * b2 ^ 2) :=
    fun _ _ _ _ _ _ _ => by ring
  simp only [reducedCostFunctional, hval_add, hgrad_add,
    norm_add_sq_real (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) - uBar)
      (TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2)),
    norm_add_sq_real (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2))
      (TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)),
    reactionDiffusionForm_apply, TauCeti.PDE.dirichletForcing_apply, inner_sub_left]
  exact halg _ _ _ _ _ _ _

private lemma quad_sum_eq_zero_components {ρ a b : ℝ} (hρ : 0 < ρ)
    (hab : (1 / 2 : ℝ) * a ^ 2 + (ρ / 2) * b ^ 2 = 0) :
    a ^ 2 = 0 ∧ b ^ 2 = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- Any weak solution `u ∈ H¹₀(Ω)` of `\eqref{eq:varform}` is the unique global minimizer of
`reducedCostFunctional ρ uBar` on `H¹₀(Ω)`. -/
theorem isUniqueGlobalMinimizer_of_isWeakReactionDiffusion {ρ : ℝ} (hρ : 0 < ρ)
    {uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsWeakReactionDiffusion ρ uBar u)
    (v : TauCeti.W1p0 mu Omega 2) :
    reducedCostFunctional ρ uBar u ≤ reducedCostFunctional ρ uBar v ∧
      (reducedCostFunctional ρ uBar v = reducedCostFunctional ρ uBar u ↔ v = u) := by
  obtain ⟨w, hw_coe, huw⟩ : ∃ w : TauCeti.W1p0 mu Omega 2,
      (w : TauCeti.W1p mu Omega 2) = (v : TauCeti.W1p mu Omega 2) - (u : TauCeti.W1p mu Omega 2) ∧
      u + w = v :=
    ⟨⟨(v : TauCeti.W1p mu Omega 2) - (u : TauCeti.W1p mu Omega 2),
      (TauCeti.w1p0Submodule mu Omega 2).sub_mem v.2 u.2⟩, rfl,
      Subtype.ext (add_sub_cancel (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2))⟩
  have hexp := reducedCostFunctional_sub_eq ρ uBar u w
  rw [huw, hu w, sub_self, zero_add] at hexp
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2)‖ ^ 2 +
          (ρ / 2) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    positivity
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero, hexp]
  refine ⟨fun h => ?_, fun h => by
    have hw0 : (w : TauCeti.W1p mu Omega 2) = 0 :=
      hw_coe.trans (sub_eq_zero.mpr (congrArg Subtype.val h))
    simp only [hw0, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]⟩
  obtain ⟨hval0, hgrad0⟩ := quad_sum_eq_zero_components hρ h
  have hw0 : (w : TauCeti.W1p mu Omega 2) = 0 := by
    apply TauCeti.W1p.ext
    · rw [← TauCeti.W1p.valueL_apply (u := 0), map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hval0)
    · rw [← TauCeti.W1p.gradientL_apply (u := 0), map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgrad0)
  exact Subtype.ext (sub_eq_zero.mp (hw_coe.symm.trans hw0))

/-- `continuousState hρ uBar` is the unique global minimizer of `reducedCostFunctional ρ uBar`
on `H¹₀(Ω)`. -/
theorem continuousState_isUniqueGlobalMinimizer {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (v : TauCeti.W1p0 mu Omega 2) :
    reducedCostFunctional ρ uBar (continuousState hρ uBar) ≤
        reducedCostFunctional ρ uBar v ∧
      (reducedCostFunctional ρ uBar v =
          reducedCostFunctional ρ uBar (continuousState hρ uBar) ↔
        v = continuousState hρ uBar) :=
  isUniqueGlobalMinimizer_of_isWeakReactionDiffusion hρ
    (isWeakReactionDiffusion_continuousState hρ uBar) v

/-- The weak Laplacian `Δ uBar ∈ L²(Ω)` of a second-order Sobolev function `uBar ∈ H²(Ω)`,
defined as the trace of its weak Hessian `Wkp.iteratedGradient 1 uBar`. -/
def weakLaplacian (uBar : TauCeti.Wkp mu Omega 2 2) :
    Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3))).compLpL 2
    (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (TauCeti.Wkp.iteratedGradient 1 uBar)

theorem weakLaplacian_apply_ae (uBar : TauCeti.Wkp mu Omega 2 2) :
    weakLaplacian uBar =ᵐ[mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (TauCeti.Wkp.iteratedGradient 1 uBar x) := by
  filter_upwards [(TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3))).coeFn_compLpL
    (TauCeti.Wkp.iteratedGradient 1 uBar)] with x hx
  simpa only [weakLaplacian, TauCeti.traceCLM_apply] using hx

theorem norm_weakLaplacian_le (uBar : TauCeti.Wkp mu Omega 2 2) :
    ‖weakLaplacian uBar‖ ≤ 3 * ‖uBar‖ := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  have htr : ∀ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ‖TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3)) T‖ ≤ 3 * ‖T‖ := fun T => by
    rw [TauCeti.traceCLM_apply, Real.norm_eq_abs, LinearMap.trace_eq_sum_inner _ b]
    calc |∑ i, ⟪b i, T (b i)⟫_ℝ|
        ≤ ∑ i, |⟪b i, T (b i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))), ‖T‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc |⟪b i, T (b i)⟫_ℝ| ≤ ‖b i‖ * ‖T (b i)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖b i‖ * (‖T‖ * ‖b i‖) :=
                mul_le_mul_of_nonneg_left (T.le_opNorm (b i)) (norm_nonneg _)
            _ = ‖T‖ := by rw [b.orthonormal.1 i]; ring
      _ = 3 * ‖T‖ := by simp
  have hae : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))),
      ‖weakLaplacian uBar x‖ ≤ 3 * ‖TauCeti.Wkp.iteratedGradient 1 uBar x‖ := by
    filter_upwards [weakLaplacian_apply_ae uBar] with x hx
    rw [hx, ← TauCeti.traceCLM_apply]
    exact htr _
  have hlp : ‖weakLaplacian uBar‖ ≤ 3 * ‖TauCeti.Wkp.iteratedGradient 1 uBar‖ := by
    have hsmul : ‖(3 : ℝ) • TauCeti.Wkp.iteratedGradient 1 uBar‖ =
        3 * ‖TauCeti.Wkp.iteratedGradient 1 uBar‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [← hsmul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hae, Lp.coeFn_smul (3 : ℝ) (TauCeti.Wkp.iteratedGradient 1 uBar)] with x hx hsm
    rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    exact hx
  exact hlp.trans (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_iteratedGradient_le 1 uBar)
    (by norm_num))

/-- Green's first identity for `uBar ∈ H²(Ω)` and `v ∈ H¹₀(Ω)`:
`∫_Ω ⟪∇uBar, ∇v⟫_ℝ = -∫_Ω ΔuBar * v`. -/
theorem setIntegral_inner_gradient_eq_neg_setIntegral_laplacian_mul
    (uBar : TauCeti.Wkp mu Omega 2 2) (v : TauCeti.W1p0 mu Omega 2) :
    ∫ x in Omega, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
      -∫ x in Omega, weakLaplacian uBar x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  have hinner_eq : ∀ w : TauCeti.W1p mu Omega 2,
      (∫ x in Omega, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) x,
          TauCeti.W1p.gradient w x⟫_ℝ ∂mu) =
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar), TauCeti.W1p.gradient w⟫_ℝ :=
    fun w => by
      rw [L2.inner_def (E := EuclideanSpace ℝ (Fin 3))]
  have hval_eq : ∀ w : TauCeti.W1p mu Omega 2,
      (∫ x in Omega, weakLaplacian uBar x * TauCeti.W1p.value w x ∂mu) =
        ⟪weakLaplacian uBar, TauCeti.W1p.value w⟫_ℝ := fun w => by
    rw [L2.inner_def (E := ℝ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ => by
      simp [RCLike.inner_apply, mul_comm])
  rw [hinner_eq (v : TauCeti.W1p mu Omega 2), hval_eq (v : TauCeti.W1p mu Omega 2)]
  have hgrad_cont :
      Continuous fun w : TauCeti.W1p mu Omega 2 => TauCeti.W1p.gradient w :=
    (TauCeti.W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).continuous.congr
      (TauCeti.W1p.gradientL_apply (mu := mu) (Omega := Omega) (p := 2))
  have hval_cont :
      Continuous fun w : TauCeti.W1p mu Omega 2 => TauCeti.W1p.value w :=
    (TauCeti.W1p.valueL (mu := mu) (Omega := Omega) (p := 2)).continuous.congr
      (TauCeti.W1p.valueL_apply (mu := mu) (Omega := Omega) (p := 2))
  have hclosed : IsClosed {w : TauCeti.W1p mu Omega 2 |
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar), TauCeti.W1p.gradient w⟫_ℝ =
        -⟪weakLaplacian uBar, TauCeti.W1p.value w⟫_ℝ} :=
    isClosed_eq
      ((innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar))).continuous.comp
        hgrad_cont)
      (((innerSL ℝ (weakLaplacian uBar)).continuous.comp hval_cont).neg)
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ => ?_) v.2
  rw [Set.mem_ofPred_eq, ← hinner_eq, ← hval_eq]
  have hdiv :=
    (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0
      uBar).integral_inner_gradient_eq_neg_integral_smul_trace φ
  rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one] at hdiv
  have hset_l :
      (∫ x in Omega, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) x⟫_ℝ ∂mu) =
        ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) x⟫_ℝ ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [TauCeti.gradient_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), inner_zero_left]
  have hsupp_l : ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x,
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) x,
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x⟫_ℝ ∂mu := by
    rw [← hset_l]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, real_inner_comm]
  have hset_r :
      (∫ x in Omega, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x •
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
            (TauCeti.Wkp.iteratedGradient 1 uBar x) ∂mu) =
        ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x •
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
            (TauCeti.Wkp.iteratedGradient 1 uBar x) ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), zero_smul]
  have hsupp_r : ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x •
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (TauCeti.Wkp.iteratedGradient 1 uBar x) ∂mu =
      ∫ x in Omega, weakLaplacian uBar x *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x ∂mu := by
    rw [← hset_r]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ,
      weakLaplacian_apply_ae uBar] with x hx1 hx2
    rw [hx1, hx2, smul_eq_mul, mul_comm]
  rw [← hsupp_l, ← hsupp_r, hdiv]

/-- Exact energy error identity for any weak solution `uρ ∈ H¹₀(Ω)` of `\eqref{eq:varform}`
with `uBar ∈ H¹₀(Ω) ∩ H²(Ω)`:
`‖uBar - uρ‖_{L²(Ω)}² + ρ ‖∇(uBar - uρ)‖_{L²(Ω)}² = -ρ ∫_Ω ΔuBar * (uBar - uρ)`. -/
theorem regularization_energy_identity_of_isWeakReactionDiffusion (ρ : ℝ)
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2)
    {uρ : TauCeti.W1p0 mu Omega 2}
    (huρ : IsWeakReactionDiffusion ρ (TauCeti.Wkp.value 2 uBar) uρ) :
    ‖TauCeti.Wkp.value 2 uBar - TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)‖ ^ 2 +
      ρ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar -
        (uρ : TauCeti.W1p mu Omega 2))‖ ^ 2 =
    -ρ * ∫ x in Omega, weakLaplacian uBar x *
      (TauCeti.Wkp.value 2 uBar x - TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu := by
  have huBar0' : TauCeti.Wkp.firstOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2 := by
    rwa [TauCeti.Wkp.firstOrder_one]
  have hval_uBar0 : TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 uBar) =
      TauCeti.Wkp.value 2 uBar := TauCeti.Wkp.value_firstOrder 1 uBar
  obtain ⟨err, hval_err, hgrad_err⟩ : ∃ err : TauCeti.W1p0 mu Omega 2,
      TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2) =
        TauCeti.Wkp.value 2 uBar - TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) ∧
      TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2) =
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar) -
          TauCeti.W1p.gradient (uρ : TauCeti.W1p mu Omega 2) := by
    refine ⟨⟨TauCeti.Wkp.firstOrder 1 uBar - (uρ : TauCeti.W1p mu Omega 2),
      (TauCeti.w1p0Submodule mu Omega 2).sub_mem huBar0' uρ.2⟩, ?_,
      TauCeti.W1p.gradient_sub (TauCeti.Wkp.firstOrder 1 uBar) (uρ : TauCeti.W1p mu Omega 2)⟩
    change TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 uBar - (uρ : TauCeti.W1p mu Omega 2)) = _
    rw [← TauCeti.W1p.valueL_apply, map_sub,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hval_uBar0]
  have hvar := huρ err
  rw [reactionDiffusionForm_apply, TauCeti.PDE.dirichletForcing_apply] at hvar
  have halg : ∀ g u' f : ℝ, ρ * g + u' = f → f - u' = ρ * g := fun g u' f h => by linarith
  have hval_sq : ‖TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2)‖ ^ 2 =
      ρ * ⟪TauCeti.W1p.gradient (uρ : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,
      congrArg (fun x => ⟪TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2), x⟫_ℝ) hval_err,
      inner_sub_right,
      real_inner_comm (TauCeti.Wkp.value 2 uBar) (TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2)),
      real_inner_comm (TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2))
        (TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2))]
    exact halg _ _ _ hvar
  have hgreen := setIntegral_inner_gradient_eq_neg_setIntegral_laplacian_mul uBar err
  have hgreen' : ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar),
      TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ =
      -∫ x in Omega, weakLaplacian uBar x *
        TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2) x ∂mu := by
    rw [L2.inner_def (E := EuclideanSpace ℝ (Fin 3))]
    exact hgreen
  have hint_eq : (∫ x in Omega, weakLaplacian uBar x *
      TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2) x ∂mu) =
      ∫ x in Omega, weakLaplacian uBar x *
        (TauCeti.Wkp.value 2 uBar x -
          TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 uBar)
      (TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2))] with x hx
    rw [hval_err, hx, Pi.sub_apply]
  calc ‖TauCeti.Wkp.value 2 uBar -
          TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        ρ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar -
          (uρ : TauCeti.W1p mu Omega 2))‖ ^ 2
      = ‖TauCeti.W1p.value (err : TauCeti.W1p mu Omega 2)‖ ^ 2 +
          ρ * ‖TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
        rw [hval_err, hgrad_err, TauCeti.W1p.gradient_sub]
    _ = ρ * (⟪TauCeti.W1p.gradient (uρ : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ +
        ⟪TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ) := by
        rw [hval_sq, ← real_inner_self_eq_norm_sq]; ring
    _ = ρ * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar),
          TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ := by
        have hsum : ⟪TauCeti.W1p.gradient (uρ : TauCeti.W1p mu Omega 2),
              TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ +
            ⟪TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2),
              TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ =
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar),
              TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ := by
          rw [← inner_add_left,
            congrArg (fun x => ⟪TauCeti.W1p.gradient (uρ : TauCeti.W1p mu Omega 2) + x,
              TauCeti.W1p.gradient (err : TauCeti.W1p mu Omega 2)⟫_ℝ) hgrad_err,
            add_sub_cancel]
        rw [hsum]
    _ = -ρ * ∫ x in Omega, weakLaplacian uBar x *
          (TauCeti.Wkp.value 2 uBar x -
            TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu := by
        conv_lhs => rw [hgreen', hint_eq]
        ring

/-- Exact energy error identity for `uBar ∈ H¹₀(Ω) ∩ H²(Ω)`:
`‖uBar - u_ρ‖_{L²(Ω)}² + ρ ‖∇(uBar - u_ρ)‖_{L²(Ω)}² = -ρ ∫_Ω ΔuBar * (uBar - u_ρ)`. -/
theorem regularization_energy_identity {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2) :
    ‖TauCeti.Wkp.value 2 uBar -
        TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2)‖ ^ 2 +
      ρ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar -
        (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2))‖ ^ 2 =
    -ρ * ∫ x in Omega, weakLaplacian uBar x *
      (TauCeti.Wkp.value 2 uBar x -
        TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) x) ∂mu :=
  regularization_energy_identity_of_isWeakReactionDiffusion ρ uBar huBar0
    (isWeakReactionDiffusion_continuousState hρ _)

private theorem neg_setIntegral_laplacian_mul_le
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (v : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    -(∫ x in Omega, weakLaplacian uBar x * (TauCeti.Wkp.value 2 uBar x - v x) ∂mu) ≤
      ‖weakLaplacian uBar‖ * ‖TauCeti.Wkp.value 2 uBar - v‖ := by
  have hinner : -(∫ x in Omega, weakLaplacian uBar x *
      (TauCeti.Wkp.value 2 uBar x - v x) ∂mu) =
      ⟪weakLaplacian uBar, v - TauCeti.Wkp.value 2 uBar⟫_ℝ := by
    rw [L2.inner_def (E := ℝ), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v (TauCeti.Wkp.value 2 uBar)] with x hx
    rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_sub_rev]

/-- `L²` regularization error estimate `\eqref{eq:errest}` at `s = 2`:
`‖uBar - u_ρ‖_{L²(Ω)} ≤ ρ ‖ΔuBar‖_{L²(Ω)}`. -/
theorem norm_sub_continuousState_le {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2) :
    ‖TauCeti.Wkp.value 2 uBar -
        TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2)‖ ≤
      ρ * ‖weakLaplacian uBar‖ := by
  have hid := regularization_energy_identity hρ uBar huBar0
  set uρ := continuousState hρ (TauCeti.Wkp.value 2 uBar)
  have hrhs : -ρ * ∫ x in Omega, weakLaplacian uBar x *
      (TauCeti.Wkp.value 2 uBar x -
        TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu ≤
      ρ * ‖weakLaplacian uBar‖ *
        ‖TauCeti.Wkp.value 2 uBar - TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)‖ := by
    have hprod : -ρ * ∫ x in Omega, weakLaplacian uBar x *
        (TauCeti.Wkp.value 2 uBar x -
          TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu =
        ρ * -(∫ x in Omega, weakLaplacian uBar x *
          (TauCeti.Wkp.value 2 uBar x -
            TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu) := by ring
    rw [hprod, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (neg_setIntegral_laplacian_mul_le uBar (TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)))
      hρ.le
  set e0 := ‖TauCeti.Wkp.value 2 uBar -
    TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)‖
  set e1 := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar -
    (uρ : TauCeti.W1p mu Omega 2))‖
  have hquad : e0 ^ 2 ≤ ρ * ‖weakLaplacian uBar‖ * e0 := by
    have hge : 0 ≤ ρ * e1 ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
    linarith [show e0 ^ 2 + ρ * e1 ^ 2 = _ from hid]
  rcases eq_or_lt_of_le (norm_nonneg (TauCeti.Wkp.value 2 uBar -
      TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2))) with he0 | he0
  · change 0 = e0 at he0
    rw [← he0]
    exact mul_nonneg hρ.le (norm_nonneg _)
  · change 0 < e0 at he0
    nlinarith

theorem norm_sub_continuousState_le_wkp {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2) :
    ‖TauCeti.Wkp.value 2 uBar -
        TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2)‖ ≤
      3 * ρ * ‖uBar‖ := by
  calc ‖TauCeti.Wkp.value 2 uBar -
          TauCeti.W1p.value (continuousState hρ (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2)‖
      ≤ ρ * ‖weakLaplacian uBar‖ := norm_sub_continuousState_le hρ uBar huBar0
    _ ≤ ρ * (3 * ‖uBar‖) := mul_le_mul_of_nonneg_left (norm_weakLaplacian_le uBar) hρ.le
    _ = 3 * ρ * ‖uBar‖ := by ring

/-- `H¹` seminorm regularization error estimate `\eqref{eq:errest H1}` at `s = 2`:
`‖∇(u_ρ - uBar)‖_{L²(Ω)} ≤ √ρ ‖ΔuBar‖_{L²(Ω)}`. -/
theorem norm_gradient_sub_continuousState_le {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2) :
    ‖TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) -
        TauCeti.Wkp.firstOrder 1 uBar)‖ ≤
      Real.sqrt ρ * ‖weakLaplacian uBar‖ := by
  have hid := regularization_energy_identity hρ uBar huBar0
  have he0_le := norm_sub_continuousState_le hρ uBar huBar0
  set uρ := continuousState hρ (TauCeti.Wkp.value 2 uBar)
  have hrhs : -ρ * ∫ x in Omega, weakLaplacian uBar x *
      (TauCeti.Wkp.value 2 uBar x -
        TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu ≤
      ρ * ‖weakLaplacian uBar‖ *
        ‖TauCeti.Wkp.value 2 uBar - TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)‖ := by
    have hprod : -ρ * ∫ x in Omega, weakLaplacian uBar x *
        (TauCeti.Wkp.value 2 uBar x -
          TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu =
        ρ * -(∫ x in Omega, weakLaplacian uBar x *
          (TauCeti.Wkp.value 2 uBar x -
            TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2) x) ∂mu) := by ring
    rw [hprod, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (neg_setIntegral_laplacian_mul_le uBar (TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)))
      hρ.le
  set e0 := ‖TauCeti.Wkp.value 2 uBar -
    TauCeti.W1p.value (uρ : TauCeti.W1p mu Omega 2)‖
  set e1 := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uBar -
    (uρ : TauCeti.W1p mu Omega 2))‖
  have hstep1 : ρ * e1 ^ 2 ≤ ρ * ‖weakLaplacian uBar‖ * (ρ * ‖weakLaplacian uBar‖) := by
    have hle1 : ρ * e1 ^ 2 ≤ ρ * ‖weakLaplacian uBar‖ * e0 := by
      linarith [sq_nonneg e0, show e0 ^ 2 + ρ * e1 ^ 2 = _ from hid]
    exact hle1.trans (mul_le_mul_of_nonneg_left he0_le (mul_nonneg hρ.le (norm_nonneg _)))
  have hstep2 : ρ * e1 ^ 2 ≤ ρ * (Real.sqrt ρ * ‖weakLaplacian uBar‖) ^ 2 := by
    have hsq : (Real.sqrt ρ * ‖weakLaplacian uBar‖) ^ 2 = ρ * ‖weakLaplacian uBar‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hρ.le]
    rw [hsq]
    linarith [show ρ * ‖weakLaplacian uBar‖ * (ρ * ‖weakLaplacian uBar‖) =
      ρ * (ρ * ‖weakLaplacian uBar‖ ^ 2) by ring]
  have he1_sq : e1 ^ 2 ≤ (Real.sqrt ρ * ‖weakLaplacian uBar‖) ^ 2 :=
    le_of_mul_le_mul_left hstep2 hρ
  have hrev : ‖TauCeti.W1p.gradient ((uρ : TauCeti.W1p mu Omega 2) -
      TauCeti.Wkp.firstOrder 1 uBar)‖ = e1 := by
    rw [TauCeti.W1p.gradient_sub, norm_sub_rev, ← TauCeti.W1p.gradient_sub]
  rw [hrev]
  by_contra hlt
  push Not at hlt
  have hsq_lt : (Real.sqrt ρ * ‖weakLaplacian uBar‖) ^ 2 < e1 ^ 2 := by
    simpa only [sq] using
      mul_self_lt_mul_self (mul_nonneg (Real.sqrt_nonneg ρ) (norm_nonneg (weakLaplacian uBar))) hlt
  exact not_lt_of_ge he1_sq hsq_lt

theorem norm_gradient_sub_continuousState_le_wkp {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : TauCeti.Wkp mu Omega 2 2)
    (huBar0 : TauCeti.Wkp.lowerOrder 1 uBar ∈ TauCeti.w1p0Submodule mu Omega 2) :
    ‖TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
          TauCeti.W1p mu Omega 2) -
        TauCeti.Wkp.firstOrder 1 uBar)‖ ≤
      3 * Real.sqrt ρ * ‖uBar‖ := by
  calc ‖TauCeti.W1p.gradient ((continuousState hρ (TauCeti.Wkp.value 2 uBar) :
            TauCeti.W1p mu Omega 2) -
          TauCeti.Wkp.firstOrder 1 uBar)‖
      ≤ Real.sqrt ρ * ‖weakLaplacian uBar‖ :=
        norm_gradient_sub_continuousState_le hρ uBar huBar0
    _ ≤ Real.sqrt ρ * (3 * ‖uBar‖) :=
        mul_le_mul_of_nonneg_left (norm_weakLaplacian_le uBar) (Real.sqrt_nonneg ρ)
    _ = 3 * Real.sqrt ρ * ‖uBar‖ := by ring

end GeneralMeasure

section BoundedVolume

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

variable {Omega : Opens (EuclideanSpace ℝ (Fin 3))}

/-- On a bounded open set `Ω ⊆ ℝ³`, Poincaré's inequality bounds the full `H¹(Ω)` graph norm of
any `u ∈ H¹₀(Ω)` by a constant multiple of `dirichletNorm u = ‖∇u‖_{L²(Ω)}`. -/
theorem exists_norm_le_mul_dirichletNorm
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p0 volume Omega 2, ‖u‖ ≤ C * dirichletNorm u := by
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  refine ⟨Real.sqrt ((2 * R) ^ 2 + 1), Real.sqrt_pos.mpr (by positivity), fun u => ?_⟩
  have hpoinc : ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ≤ 2 * R * dirichletNorm u :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.2
  have hval_sq : ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
      (2 * R) ^ 2 * dirichletNorm u ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)),
      dirichletNorm_nonneg u]
  have hu_coe : ‖u‖ = ‖(u : TauCeti.W1p volume Omega 2)‖ := rfl
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt ((2 * R) ^ 2 + 1) * dirichletNorm u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hu_coe,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    change ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ^ 2 + dirichletNorm u ^ 2 ≤ _
    nlinarith
  nlinarith [norm_nonneg u,
    mul_nonneg (Real.sqrt_nonneg ((2 * R) ^ 2 + 1)) (dirichletNorm_nonneg u)]

theorem dirichletNorm_eq_zero_iff
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (u : TauCeti.W1p0 volume Omega 2) :
    dirichletNorm u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [dirichletNorm, ← TauCeti.W1p.gradientL_apply, h]⟩
  obtain ⟨C, _, hC⟩ := exists_norm_le_mul_dirichletNorm hOmega
  have hle : ‖u‖ ≤ 0 := by simpa [h] using hC u
  exact norm_le_zero_iff.mp hle

theorem hMinusOneNorm_bddAbove_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (z : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) :
    BddAbove {r : ℝ | ∃ v : TauCeti.W1p0 volume Omega 2, dirichletNorm v ≤ 1 ∧ r = |z v|} := by
  obtain ⟨C, hC, hpoinc⟩ := exists_norm_le_mul_dirichletNorm hOmega
  refine hMinusOneNorm_bddAbove_of_bound (mul_nonneg (norm_nonneg z) hC.le) fun v => ?_
  calc |z v| = ‖z v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖z‖ * ‖v‖ := z.le_opNorm v
    _ ≤ ‖z‖ * (C * dirichletNorm v) := mul_le_mul_of_nonneg_left (hpoinc v) (norm_nonneg z)
    _ = (‖z‖ * C) * dirichletNorm v := by ring

theorem abs_apply_le_hMinusOneNorm_mul_dirichletNorm
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (z : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) (v : TauCeti.W1p0 volume Omega 2) :
    |z v| ≤ hMinusOneNorm z * dirichletNorm v := by
  rcases eq_or_lt_of_le (dirichletNorm_nonneg v) with hv0 | hvpos
  · have hv : v = 0 := (dirichletNorm_eq_zero_iff hOmega v).mp hv0.symm
    simp [hv, dirichletNorm_zero]
  · have hinv : 0 < (dirichletNorm v)⁻¹ := inv_pos.mpr hvpos
    let w : TauCeti.W1p0 volume Omega 2 := (dirichletNorm v)⁻¹ • v
    have hw : dirichletNorm w ≤ 1 := by
      rw [dirichletNorm_smul, abs_of_pos hinv, inv_mul_cancel₀ hvpos.ne']
    have hzw : |z w| = (dirichletNorm v)⁻¹ * |z v| := by
      simp only [w, map_smul, smul_eq_mul, abs_mul, abs_of_pos hinv]
    have hmem : (dirichletNorm v)⁻¹ * |z v| ∈
        {r : ℝ | ∃ v' : TauCeti.W1p0 volume Omega 2, dirichletNorm v' ≤ 1 ∧ r = |z v'|} :=
      ⟨w, hw, hzw.symm⟩
    have hle : (dirichletNorm v)⁻¹ * |z v| ≤ hMinusOneNorm z :=
      le_csSup_of_le (hMinusOneNorm_bddAbove_of_isBounded hOmega z) hmem le_rfl
    rw [inv_mul_le_iff₀ hvpos, mul_comm] at hle
    exact hle

end BoundedVolume

end Papers.arxiv_2102_03515
