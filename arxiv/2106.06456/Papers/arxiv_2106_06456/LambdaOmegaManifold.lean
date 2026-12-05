module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Souma Mazumdar, Premashis Kumar, and Gautam
Gangopadhyay, "Limit Cycle Analysis of 3-D Nonlinear systems", arXiv:2106.06456 (v1),
https://arxiv.org/abs/2106.06456. Original paper copyright (c) 2021 Souma Mazumdar, Premashis
Kumar, and Gautam Gangopadhyay, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Flow.LimitCycle.Polar
public import PaperLib.Dynamics.Flow.LimitCycle.QuadraticManifold

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Limit Cycle Manifold Analysis of 3-D Coupled $\lambda\text{--}\omega$ Systems

This module formalizes Section 3 (up to Subsection 3.1, Equations (18)–(42)) of Souma Mazumdar,
Premashis Kumar, and Gautam Gangopadhyay, *Limit Cycle Analysis of 3-D Nonlinear systems*,
`arXiv:2106.06456v1`:

1. **Planar $\lambda\text{--}\omega$ normal form and uncoupled limit-cycle radius**: radial growth
   sign transitions around $R_0 = \sqrt{\gamma}$, Cartesian radial-product identities, orbital
   radial differential equation, and global forward convergence to the circular limit cycle of
   radius `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius`.
2. **Three-dimensional coupled $\lambda\text{--}\omega$ system and quadratic limit-cycle manifold**:
   semilinear planar-plus-stable vector field `Papers.arxiv_2106_06456.coupledLambdaOmegaField`,
   block-diagonal matrix form `Papers.arxiv_2106_06456.coupledLambdaOmegaMatrix`, quadratic graph
   invariance residual `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual`, cubic-order tangency
   characterization, closed-form quadratic jet coefficients
   `Papers.arxiv_2106_06456.coupledCoeffA0`, `Papers.arxiv_2106_06456.coupledCoeffA1`, and
   `Papers.arxiv_2106_06456.coupledCoeffA2` over `Papers.arxiv_2106_06456.coupledDenom`, and the
   canonical quadratic manifold `Papers.arxiv_2106_06456.limitCycleManifoldGraph`.
3. **Reduced planar dynamics, polar kinematics, and modified limit-cycle radius**: reduced planar
   vector field `Papers.arxiv_2106_06456.reducedLimitCycleField`, genuine polar radial and angular
   velocities `Papers.arxiv_2106_06456.reducedRadialVel` and
   `Papers.arxiv_2106_06456.reducedAngularVel`, double-angle and fourth-harmonic identities,
   quarter-turn antiphase cancellation, cubic radial balance equivalences, modified limit-cycle
   radius `Papers.arxiv_2106_06456.modifiedLimitCycleRadius`, strict orbital radius increment
   $R_0 < R'_0$ for $\gamma > 0$ and $\lambda > 0$, and the fast-relaxation decoupling limit
   $\lambda \to +\infty$.

## Main declarations

- `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius`,
  `Papers.arxiv_2106_06456.fst_mul_stuartLandauField_fst`,
  `Papers.arxiv_2106_06456.snd_mul_stuartLandauField_snd`,
  `Papers.arxiv_2106_06456.uncoupled_stuartLandau_limitCycle`: uncoupled planar Stuart--Landau
  limit-cycle radius $R_0 = \sqrt{\gamma}$, Cartesian radial identities, and global limit-cycle
  attraction.
- `Papers.arxiv_2106_06456.coupledLambdaOmegaLinearCLM`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaField`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaMatrix`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaField_eq_mulVec_add`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual_isBigO_cube_iff`: coupled 3-D
  $\lambda\text{--}\omega$ vector field, matrix representation, quadratic-graph invariance residual,
  and cubic-order tangency characterization.
- `Papers.arxiv_2106_06456.coupledDenom`, `Papers.arxiv_2106_06456.coupledCoeffA0`,
  `Papers.arxiv_2106_06456.coupledCoeffA1`, `Papers.arxiv_2106_06456.coupledCoeffA2`,
  `Papers.arxiv_2106_06456.coupledJet_eq_iff_coeffs`,
  `Papers.arxiv_2106_06456.not_exists_coupledJet_of_sub_e0_zero_zero_one`,
  `Papers.arxiv_2106_06456.limitCycleManifoldGraph`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual_limitCycleManifold_isBigO_cube`: Sylvester
  denominator $(\lambda + 2\gamma)^2 + 4$, closed-form quadratic jet solution, printed numerator
  discrepancy witness, and unconditional cubic-order tangency of the canonical manifold.
- `Papers.arxiv_2106_06456.reducedLimitCycleField`, `Papers.arxiv_2106_06456.reducedRadialVel`,
  `Papers.arxiv_2106_06456.reducedAngularVel`,
  `Papers.arxiv_2106_06456.hasDerivAt_polarCoord_reducedLimitCycleField_iff`,
  `Papers.arxiv_2106_06456.reducedRadialVel_eq_two_theta`,
  `Papers.arxiv_2106_06456.reducedRadialVel_eq_four_theta`,
  `Papers.arxiv_2106_06456.reducedRadialVel_pi_div_four_ne_two_mul_coupledDenom`,
  `Papers.arxiv_2106_06456.reducedAngularVel_eq_trig_sq`,
  `Papers.arxiv_2106_06456.reducedAngularVel_eq_two_theta`: reduced planar vector field on the
  limit-cycle manifold and exact polar velocity reductions.
- `Papers.arxiv_2106_06456.reducedRadialVel_eq_quadHarmonic`,
  `Papers.arxiv_2106_06456.reducedRadialVel_add_pi_div_four`,
  `Papers.arxiv_2106_06456.reducedRadialVel_add_self_add_pi_div_four`,
  `Papers.arxiv_2106_06456.cubicRadialBalance_iff`,
  `Papers.arxiv_2106_06456.modifiedLimitCycleRadius`,
  `Papers.arxiv_2106_06456.cubicRadialBalance_pos_iff_eq_modifiedLimitCycleRadius`,
  `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_lt_modifiedLimitCycleRadius`,
  `Papers.arxiv_2106_06456.tendsto_coupledDenom_atTop`,
  `Papers.arxiv_2106_06456.tendsto_modifiedLimitCycleRadius_atTop`: fourth-harmonic antiphase
  structure, cubic radial balance equivalences, modified radius $R'_0$, strict radius increment
  under stable coupling, and decoupling limit as $\lambda \to +\infty$.

## Source correspondence

Section 3 (lines 242–431, Equations (18)–(42)) of `arXiv:2106.06456v1`:
- Equations (18)–(22): `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius`,
  `Papers.arxiv_2106_06456.stuartLandauGrowth_pos_iff`,
  `Papers.arxiv_2106_06456.stuartLandauGrowth_neg_iff`,
  `Papers.arxiv_2106_06456.fst_mul_stuartLandauField_fst`,
  `Papers.arxiv_2106_06456.snd_mul_stuartLandauField_snd`,
  `Papers.arxiv_2106_06456.fst_mul_stuartLandauField_fst_add_snd_mul_stuartLandauField_snd`,
  `Papers.arxiv_2106_06456.hasDerivAt_sqrt_of_stuartLandauField`,
  `Papers.arxiv_2106_06456.uncoupled_stuartLandau_limitCycle`.
- Equations (23)–(34) (``, ``,
  ``): `Papers.arxiv_2106_06456.coupledLambdaOmegaLinearCLM`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaField`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaMatrix`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaField_eq_mulVec_add`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual`,
  `Papers.arxiv_2106_06456.hasDerivAt_graph_sub_eq_coupledLambdaOmegaResidual`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual_isBigO_cube_iff`,
  `Papers.arxiv_2106_06456.coupledDenom`, `Papers.arxiv_2106_06456.coupledCoeffA0`,
  `Papers.arxiv_2106_06456.coupledCoeffA1`, `Papers.arxiv_2106_06456.coupledCoeffA2`,
  `Papers.arxiv_2106_06456.coupledJet_eq_iff_coeffs`,
  `Papers.arxiv_2106_06456.coupledJet_eq_iff_coeffs_of_pos`,
  `Papers.arxiv_2106_06456.limitCycleManifoldGraph`,
  `Papers.arxiv_2106_06456.limitCycleManifoldGraph_eq_quadraticForm2D`,
  `Papers.arxiv_2106_06456.limitCycleManifoldGraph_eq_quadraticForm2D_coupledCoeff`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual_limitCycleManifold_isBigO_cube`,
  `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual_canonical_isBigO_cube`.
- Equations (35)–(38) (``): `Papers.arxiv_2106_06456.reducedLimitCycleField`,
  `Papers.arxiv_2106_06456.reducedLimitCycleField_polarCoord`,
  `Papers.arxiv_2106_06456.reducedRadialVel`, `Papers.arxiv_2106_06456.reducedAngularVel`,
  `Papers.arxiv_2106_06456.hasDerivAt_polarCoord_reducedLimitCycleField_iff`,
  `Papers.arxiv_2106_06456.reducedRadialVel_eq_two_theta`,
  `Papers.arxiv_2106_06456.reducedRadialVel_eq_four_theta`,
  `Papers.arxiv_2106_06456.reducedAngularVel_eq_trig_sq`,
  `Papers.arxiv_2106_06456.reducedAngularVel_eq_two_theta`.
- Equations (39)–(42) (``, ``, ``):
  `Papers.arxiv_2106_06456.reducedRadialVel_eq_quadHarmonic`,
  `Papers.arxiv_2106_06456.periodic_reducedRadialVel`,
  `Papers.arxiv_2106_06456.reducedRadialVel_add_pi_div_four`,
  `Papers.arxiv_2106_06456.reducedRadialVel_add_self_add_pi_div_four`,
  `Papers.arxiv_2106_06456.phaseAverage_reducedRadialVel`,
  `Papers.arxiv_2106_06456.sSup_range_reducedRadialVel`,
  `Papers.arxiv_2106_06456.sInf_range_reducedRadialVel`,
  `Papers.arxiv_2106_06456.cubicRadialBalance_iff`,
  `Papers.arxiv_2106_06456.modifiedLimitCycleRadius`,
  `Papers.arxiv_2106_06456.four_mul_coupledDenom_sub_pos`,
  `Papers.arxiv_2106_06456.one_sub_radius_shift_pos`,
  `Papers.arxiv_2106_06456.one_sub_radius_shift_lt_one`,
  `Papers.arxiv_2106_06456.cubicRadialBalance_pos_iff_eq_modifiedLimitCycleRadius`,
  `Papers.arxiv_2106_06456.existsUnique_pos_cubicRadialBalance`,
  `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_lt_modifiedLimitCycleRadius`,
  `Papers.arxiv_2106_06456.tendsto_coupledDenom_atTop`,
  `Papers.arxiv_2106_06456.tendsto_limitCycleManifoldGraph_atTop`,
  `Papers.arxiv_2106_06456.tendsto_modifiedLimitCycleRadius_atTop`.

## Formalization Notes

Two localized typographical discrepancies in Section 3 of `arXiv:2106.06456v1` are repaired and
accompanied by concrete counterexamples on $\gamma = 1 > 0$, $\lambda = 1 > 0$:
1. **Equation (32a), line 351
   (`Papers.arxiv_2106_06456.not_exists_coupledJet_of_sub_e0_zero_zero_one`)**: the final term in
   the numerator of $a_0$ is printed as $-e_0$ instead of $-e_3$. Substituting
   $e_0 = e_1 = 0, e_3 = 1$ in Equation (33) (line 359) confirms the intended $-e_3$ numerator,
   formalized in `Papers.arxiv_2106_06456.coupledCoeffA0`.
2. **Equation (37), line 389
   (`Papers.arxiv_2106_06456.reducedRadialVel_pi_div_four_ne_two_mul_coupledDenom`)**: the second
   line of the $\dot{R}$ reduction includes an extra factor of $2$ in the denominator after
   converting from $2\theta$ to $4\theta$. Equation (39) (``, line 409) omits this
   extra factor, matching `Papers.arxiv_2106_06456.reducedRadialVel_eq_four_theta`.
-/

@[expose] public section

namespace Papers.arxiv_2106_06456

open Asymptotics Dynamics PaperLib.Dynamics Filter MeasureTheory Set Topology

/-! ### 1. Planar $\lambda\text{--}\omega$ System and Uncoupled Limit-Cycle Radius -/

section UncoupledPlanarSystem

/-- Uncoupled planar Stuart--Landau limit-cycle radius $R_0 = \sqrt{\gamma}$ (totalized to $0$ for
$\gamma \le 0$). -/
noncomputable def uncoupledLimitCycleRadius (γ : ℝ) : ℝ := Real.sqrt γ

/-- Definitional unfolding of `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius`. -/
theorem uncoupledLimitCycleRadius_def (γ : ℝ) : uncoupledLimitCycleRadius γ = Real.sqrt γ := rfl

/-- `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius` is always nonnegative. -/
theorem uncoupledLimitCycleRadius_nonneg (γ : ℝ) : 0 ≤ uncoupledLimitCycleRadius γ :=
  Real.sqrt_nonneg γ

/-- For $\gamma > 0$, the uncoupled limit-cycle radius $R_0 = \sqrt{\gamma}$ is strictly
positive. -/
theorem uncoupledLimitCycleRadius_pos {γ : ℝ} (hγ : 0 < γ) : 0 < uncoupledLimitCycleRadius γ :=
  Real.sqrt_pos.mpr hγ

/-- For $\gamma \ge 0$, the squared uncoupled limit-cycle radius equals $\gamma$. -/
theorem sq_uncoupledLimitCycleRadius {γ : ℝ} (hγ : 0 ≤ γ) :
    uncoupledLimitCycleRadius γ ^ 2 = γ :=
  Real.sq_sqrt hγ

/-- For $r \ge 0$, the Stuart--Landau radial growth factor $\gamma - r^2$ is strictly positive if
and only if $r < R_0$. -/
theorem stuartLandauGrowth_pos_iff {γ r : ℝ} (hr : 0 ≤ r) :
    0 < γ - r ^ 2 ↔ r < uncoupledLimitCycleRadius γ := by
  rw [uncoupledLimitCycleRadius_def, sub_pos]
  exact ⟨(Real.lt_sqrt hr).mpr, fun h ↦
    (Real.sqrt_lt_sqrt_iff (sq_nonneg r)).mp (by rwa [Real.sqrt_sq hr])⟩

/-- For $\gamma \ge 0$ and $r \ge 0$, the Stuart--Landau radial growth factor $\gamma - r^2$ is
strictly negative if and only if $R_0 < r$. -/
theorem stuartLandauGrowth_neg_iff {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    γ - r ^ 2 < 0 ↔ uncoupledLimitCycleRadius γ < r := by
  rw [uncoupledLimitCycleRadius_def, sub_neg, ← Real.sqrt_lt_sqrt_iff hγ, Real.sqrt_sq hr]

/-- Horizontal Cartesian radial-product identity $x \dot{x} = (\gamma - (x^2 + y^2)) x^2 - x y$
for `Dynamics.stuartLandauField`. -/
theorem fst_mul_stuartLandauField_fst (γ : ℝ) (p : ℝ × ℝ) :
    p.1 * (stuartLandauField γ p).1 = (γ - (p.1 ^ 2 + p.2 ^ 2)) * p.1 ^ 2 - p.1 * p.2 := by
  rw [stuartLandauField_fst]
  ring

/-- Vertical Cartesian radial-product identity $y \dot{y} = x y + (\gamma - (x^2 + y^2)) y^2$
for `Dynamics.stuartLandauField`. -/
theorem snd_mul_stuartLandauField_snd (γ : ℝ) (p : ℝ × ℝ) :
    p.2 * (stuartLandauField γ p).2 = p.1 * p.2 + (γ - (p.1 ^ 2 + p.2 ^ 2)) * p.2 ^ 2 := by
  rw [stuartLandauField_snd]
  ring

/-- Sum of the horizontal and vertical Cartesian radial products for `Dynamics.stuartLandauField`,
canceling the rotational $-x y + x y$ terms to yield $(\gamma - r^2) r^2$. -/
theorem fst_mul_stuartLandauField_fst_add_snd_mul_stuartLandauField_snd (γ : ℝ) (p : ℝ × ℝ) :
    p.1 * (stuartLandauField γ p).1 + p.2 * (stuartLandauField γ p).2 =
      (γ - (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) := by
  rw [fst_mul_stuartLandauField_fst, snd_mul_stuartLandauField_snd]
  ring

/-- Along any planar trajectory $u$ tangent to `stuartLandauField γ` at $t$ away from the origin
($u(t) \ne 0$), the Euclidean radius $r(s) = \sqrt{u_1(s)^2 + u_2(s)^2}$ satisfies
$\dot{r}(t) = (\gamma - r(t)^2) r(t)$. -/
theorem hasDerivAt_sqrt_of_stuartLandauField {γ : ℝ} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hu : HasDerivAt u (stuartLandauField γ (u t)) t) (hu0 : u t ≠ 0) :
    HasDerivAt (fun s ↦ Real.sqrt ((u s).1 ^ 2 + (u s).2 ^ 2))
      ((γ - Real.sqrt ((u t).1 ^ 2 + (u t).2 ^ 2) ^ 2) *
        Real.sqrt ((u t).1 ^ 2 + (u t).2 ^ 2)) t := by
  rw [stuartLandauField_def] at hu
  exact hasDerivAt_sqrt_fst_sq_add_snd_sq_of_lambdaOmegaField hu hu0

/-- **Uncoupled planar Stuart--Landau limit cycle ($\gamma > 0$).** For $\gamma > 0$:
1. $R_0 = \sqrt{\gamma}$ is the unique positive radial equilibrium of $(\gamma - r^2) r = 0$;
2. For every initial phase $\theta_0$, $t \mapsto (R_0 \cos(t + \theta_0), R_0 \sin(t + \theta_0))$
   is a global $2\pi$-periodic integral curve of `stuartLandauField γ`;
3. For every positive initial radius $r_0 > 0$, the explicit radial trajectory
   `stuartLandauRadius γ r₀` starts at $r_0$, solves $\dot{r} = (\gamma - r^2) r$ on $[0, \infty)$,
   and converges to $R_0$ as $t \to +\infty$. -/
theorem uncoupled_stuartLandau_limitCycle {γ : ℝ} (hγ : 0 < γ) :
    ((∃! r : ℝ, 0 < r ∧ (γ - r ^ 2) * r = 0) ∧
      ∀ r : ℝ, 0 < r → ((γ - r ^ 2) * r = 0 ↔ r = uncoupledLimitCycleRadius γ)) ∧
    (∀ θ₀ : ℝ,
      IsIntegralCurve (fun t ↦ polarCoord (uncoupledLimitCycleRadius γ) (t + θ₀))
        (fun _ ↦ stuartLandauField γ) ∧
      Function.Periodic (fun t ↦ polarCoord (uncoupledLimitCycleRadius γ) (t + θ₀))
        (2 * Real.pi)) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      stuartLandauRadius γ r₀ 0 = r₀ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (stuartLandauRadius γ r₀)
        ((γ - stuartLandauRadius γ r₀ t ^ 2) * stuartLandauRadius γ r₀ t) t) ∧
      Tendsto (stuartLandauRadius γ r₀) atTop (𝓝 (uncoupledLimitCycleRadius γ))) := by
  refine ⟨⟨existsUnique_pos_sub_sq_mul_eq_zero hγ, fun r hr ↦ ?_⟩, fun θ₀ ↦ ⟨?_, ?_⟩,
    fun r₀ hr₀ ↦ ⟨stuartLandauRadius_zero hγ hr₀, fun t ht ↦
      hasDerivAt_stuartLandauRadius hγ hr₀ ht, ?_⟩⟩
  · rw [uncoupledLimitCycleRadius_def]
    exact sub_sq_mul_eq_zero_iff_eq_sqrt hγ hr
  · rw [uncoupledLimitCycleRadius_def]
    exact isIntegralCurve_polarCoord_stuartLandauField hγ.le θ₀
  · simpa only [one_mul, abs_one, div_one] using
      periodic_polarCoord_mul_add (uncoupledLimitCycleRadius γ) one_ne_zero θ₀
  · rw [uncoupledLimitCycleRadius_def]
    exact tendsto_stuartLandauRadius_atTop hγ r₀

end UncoupledPlanarSystem

/-! ### 2. 3-D Coupled $\lambda\text{--}\omega$ System and Quadratic Limit-Cycle Manifold -/

section CoupledManifold

/-- Planar linear block operator $(x, y) \mapsto (\gamma x - y, x + \gamma y)$ of the coupled
$\lambda\text{--}\omega$ system at the origin. -/
def coupledLambdaOmegaLinearCLM (γ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  planarProdCLM γ (-1) 1 γ

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledLambdaOmegaLinearCLM`. -/
theorem coupledLambdaOmegaLinearCLM_def (γ : ℝ) :
    coupledLambdaOmegaLinearCLM γ = planarProdCLM γ (-1) 1 γ := rfl

@[simp, grind =]
theorem coupledLambdaOmegaLinearCLM_apply (γ : ℝ) (p : ℝ × ℝ) :
    coupledLambdaOmegaLinearCLM γ p = (γ * p.1 - p.2, p.1 + γ * p.2) := by
  rw [coupledLambdaOmegaLinearCLM_def, planarProdCLM_apply]
  ext <;> [ring; ring]

/-- Three-dimensional coupled $\lambda\text{--}\omega$ vector field on $(\mathbb{R} \times
\mathbb{R}) \times \mathbb{R}$ with planar Stuart--Landau core, stable linear rate $-\lambda$, and
nonlinear couplings $f_1, f_2, f_3$. -/
def coupledLambdaOmegaField (γ lam : ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) :
    (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
  coupledVectorField (coupledLambdaOmegaLinearCLM γ) (stableScalarCLM lam)
    (fun z ↦ (f₁ z - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
      f₂ z - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2))) f₃

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledLambdaOmegaField`. -/
theorem coupledLambdaOmegaField_def (γ lam : ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) :
    coupledLambdaOmegaField γ lam f₁ f₂ f₃ =
      coupledVectorField (coupledLambdaOmegaLinearCLM γ) (stableScalarCLM lam)
        (fun z ↦ (f₁ z - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
          f₂ z - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2))) f₃ := rfl

@[simp, grind =]
theorem coupledLambdaOmegaField_apply (γ lam : ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) :
    coupledLambdaOmegaField γ lam f₁ f₂ f₃ z =
      (((γ - (z.1.1 ^ 2 + z.1.2 ^ 2)) * z.1.1 - z.1.2 + f₁ z,
        z.1.1 + (γ - (z.1.1 ^ 2 + z.1.2 ^ 2)) * z.1.2 + f₂ z),
       -lam * z.2 + f₃ z) := by
  rw [coupledLambdaOmegaField_def, coupledVectorField_apply, coupledLambdaOmegaLinearCLM_apply,
    stableScalarCLM_apply]
  ext <;> [dsimp; dsimp; rfl] <;> ring

/-- Block-diagonal $3 \times 3$ linear matrix
$\begin{bmatrix} \gamma & -1 & 0 \\ 1 & \gamma & 0 \\ 0 & 0 & -\lambda \end{bmatrix}$
of the 3-D coupled $\lambda\text{--}\omega$ system at the origin. -/
def coupledLambdaOmegaMatrix (γ lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => γ
    | ⟨0, _⟩, ⟨1, _⟩ => -1
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => γ
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨2, _⟩ => -lam

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledLambdaOmegaMatrix`. -/
theorem coupledLambdaOmegaMatrix_def (γ lam : ℝ) :
    coupledLambdaOmegaMatrix γ lam =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => γ
        | ⟨0, _⟩, ⟨1, _⟩ => -1
        | ⟨0, _⟩, ⟨2, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 1
        | ⟨1, _⟩, ⟨1, _⟩ => γ
        | ⟨1, _⟩, ⟨2, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ => 0
        | ⟨2, _⟩, ⟨1, _⟩ => 0
        | ⟨2, _⟩, ⟨2, _⟩ => -lam := rfl

/-- Block-diagonal $3 \times 3$ matrix-vector decomposition of
`Papers.arxiv_2106_06456.coupledLambdaOmegaField` into its linear part
`coupledLambdaOmegaMatrix γ lam` plus cubic-and-coupling nonlinearities. -/
theorem coupledLambdaOmegaField_eq_mulVec_add (γ lam : ℝ)
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
    ![(coupledLambdaOmegaField γ lam f₁ f₂ f₃ z).1.1,
      (coupledLambdaOmegaField γ lam f₁ f₂ f₃ z).1.2,
      (coupledLambdaOmegaField γ lam f₁ f₂ f₃ z).2] =
      (coupledLambdaOmegaMatrix γ lam).mulVec ![z.1.1, z.1.2, z.2] +
        ![f₁ z - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
          f₂ z - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2),
          f₃ z] := by
  ext i
  fin_cases i <;>
    { rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      dsimp [coupledLambdaOmegaMatrix]
      rw [coupledLambdaOmegaField_apply]
      ring }

/-- Graph invariance residual $\dot{z} - \frac{\partial h}{\partial x} \dot{x} -
\frac{\partial h}{\partial y} \dot{y}$ of `Papers.arxiv_2106_06456.coupledLambdaOmegaField`
along the homogeneous planar quadratic graph $z = h(x, y) = a_0 x^2 + a_1 x y + a_2 y^2$. -/
def coupledLambdaOmegaResidual (γ lam : ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ)
    (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -invarianceDefect (coupledLambdaOmegaLinearCLM γ) (stableScalarCLM lam)
    (fun z ↦ (f₁ z - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
      f₂ z - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2)))
    f₃ (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledLambdaOmegaResidual`. -/
theorem coupledLambdaOmegaResidual_def (γ lam : ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ)
    (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    coupledLambdaOmegaResidual γ lam f₁ f₂ f₃ a₀ a₁ a₂ p =
      -invarianceDefect (coupledLambdaOmegaLinearCLM γ) (stableScalarCLM lam)
        (fun z ↦ (f₁ z - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
          f₂ z - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2)))
        f₃ (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p := rfl

@[simp, grind =]
theorem coupledLambdaOmegaResidual_apply (γ lam : ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ)
    (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    coupledLambdaOmegaResidual γ lam f₁ f₂ f₃ a₀ a₁ a₂ p =
      -lam * (a₀ * p.1 ^ 2 + a₁ * p.1 * p.2 + a₂ * p.2 ^ 2) +
        f₃ (p, quadraticForm2D a₀ a₁ a₂ p) -
        (2 * a₀ * p.1 + a₁ * p.2) *
          ((γ - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - p.2 + f₁ (p, quadraticForm2D a₀ a₁ a₂ p)) -
        (a₁ * p.1 + 2 * a₂ * p.2) *
          (p.1 + (γ - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + f₂ (p, quadraticForm2D a₀ a₁ a₂ p)) := by
  rw [coupledLambdaOmegaResidual_def, invarianceDefect_apply, coupledLambdaOmegaLinearCLM_apply,
    stableScalarCLM_apply]
  simp only [Prod.mk_add_mk, quadraticForm2DFDeriv_apply, quadraticForm2D_apply]
  ring

/-- Along any planar curve $u$ whose tangent vector at $t$ equals the horizontal component of
`coupledLambdaOmegaField` on the graph $z = h(x, y) = a_0 x^2 + a_1 x y + a_2 y^2$, the vertical
velocity minus the chain-rule time derivative of $h(u(s))$ equals
`coupledLambdaOmegaResidual`. -/
theorem hasDerivAt_graph_sub_eq_coupledLambdaOmegaResidual {γ lam : ℝ}
    {f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ} {a₀ a₁ a₂ : ℝ} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hu : HasDerivAt u
      (coupledLambdaOmegaField γ lam f₁ f₂ f₃ (u t, quadraticForm2D a₀ a₁ a₂ (u t))).1 t) :
    ∃ z' : ℝ, HasDerivAt (fun s ↦ quadraticForm2D a₀ a₁ a₂ (u s)) z' t ∧
      (coupledLambdaOmegaField γ lam f₁ f₂ f₃ (u t, quadraticForm2D a₀ a₁ a₂ (u t))).2 - z' =
        coupledLambdaOmegaResidual γ lam f₁ f₂ f₃ a₀ a₁ a₂ (u t) := by
  refine ⟨quadraticForm2DFDeriv a₀ a₁ a₂ (u t)
    (coupledLambdaOmegaField γ lam f₁ f₂ f₃ (u t, quadraticForm2D a₀ a₁ a₂ (u t))).1,
    (hasFDerivAt_quadraticForm2D a₀ a₁ a₂ (u t)).comp_hasDerivAt t hu, ?_⟩
  simp only [coupledLambdaOmegaField_apply, quadraticForm2DFDeriv_apply,
    coupledLambdaOmegaResidual_apply, quadraticForm2D_apply]
  ring

private lemma isBigO_prodMk_sq {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : g₁ =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2))
    (hg₂ : g₂ =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2)) :
    (fun p ↦ (g₁ p, g₂ p)) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
  obtain ⟨C₁, _, hb₁⟩ := isBigO_iff'.mp hg₁
  obtain ⟨C₂, _, hb₂⟩ := isBigO_iff'.mp hg₂
  refine IsBigO.of_bound (max C₁ C₂) ?_
  filter_upwards [hb₁, hb₂] with p hp₁ hp₂
  rw [Prod.norm_mk]
  exact max_le
    (hp₁.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg _)))
    (hp₂.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg _)))

/-- **Cubic-order tangency characterization for trivariate quadratic couplings.** For arbitrary
trivariate quadratic couplings $f_1, f_2, f_3$, the invariance residual
`coupledLambdaOmegaResidual` along $z = a_0 x^2 + a_1 x y + a_2 y^2$ is $\mathcal{O}(\|p\|^3)$ as
$p \to 0$ if and only if the three quadratic invariance conditions hold. -/
theorem coupledLambdaOmegaResidual_isBigO_cube_iff
    (γ lam c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂ : ℝ) :
    coupledLambdaOmegaResidual γ lam
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
        (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
        (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅) a₀ a₁ a₂ =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ↔
      (-lam * a₀ + e₀ - 2 * a₀ * γ - a₁ = 0 ∧
        -lam * a₂ + e₁ + a₁ - 2 * a₂ * γ = 0 ∧
        -lam * a₁ + e₃ + 2 * a₀ - 2 * a₁ * γ - 2 * a₂ = 0) := by
  have hfc_quad :
      (fun p : ℝ × ℝ ↦
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ (p, quadraticForm2D a₀ a₁ a₂ p),
          quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅ (p, quadraticForm2D a₀ a₁ a₂ p))) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) :=
    isBigO_prodMk_sq
      (isBigO_quadraticCoupling3D_comp_graph_sq c₀ c₁ c₂ c₃ c₄ c₅ a₀ a₁ a₂)
      (isBigO_quadraticCoupling3D_comp_graph_sq d₀ d₁ d₂ d₃ d₄ d₅ a₀ a₁ a₂)
  have hfc :
      (fun p : ℝ × ℝ ↦
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ (p, quadraticForm2D a₀ a₁ a₂ p) -
          p.1 * (p.1 ^ 2 + p.2 ^ 2),
         quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅ (p, quadraticForm2D a₀ a₁ a₂ p) -
          p.2 * (p.1 ^ 2 + p.2 ^ 2))) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
    refine (hfc_quad.add isBigO_cubicRadial_sq).congr' (Eventually.of_forall fun p ↦ ?_)
      EventuallyEq.rfl
    ext <;> [simp [sub_eq_add_neg]; simp [sub_eq_add_neg]]
  have hfh := quadraticCoupling3D_sub_xy_isBigO_cube e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂
  have hneg :
      coupledLambdaOmegaResidual γ lam
          (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
          (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
          (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅) a₀ a₁ a₂ =
        fun p ↦ -invarianceDefect (planarProdCLM γ (-1) 1 γ) (stableScalarCLM lam)
          (fun z ↦ (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ z - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
            quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅ z - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2)))
          (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅)
          (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p := by
    funext p
    rw [coupledLambdaOmegaResidual_def, coupledLambdaOmegaLinearCLM_def]
  rw [hneg, isBigO_neg_left, invarianceDefect_isBigO_cube_iff γ (-1) 1 γ lam hfc hfh,
    quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply]
  constructor
  · rintro ⟨hx2, hxy, hy2⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Quadratic limit-cycle manifold denominator
$\lambda(\lambda + 2\gamma) + 2\gamma(\lambda + 2\gamma) + 4$. -/
def coupledDenom (γ lam : ℝ) : ℝ :=
  lam * (lam + 2 * γ) + 2 * γ * (lam + 2 * γ) + 4

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledDenom`. -/
theorem coupledDenom_def (γ lam : ℝ) :
    coupledDenom γ lam = lam * (lam + 2 * γ) + 2 * γ * (lam + 2 * γ) + 4 := rfl

/-- Sum-of-squares identity $\mathrm{coupledDenom}(\gamma, \lambda) = (\lambda + 2\gamma)^2 + 4$. -/
theorem coupledDenom_eq_sq_add_four (γ lam : ℝ) :
    coupledDenom γ lam = (lam + 2 * γ) ^ 2 + 4 := by
  rw [coupledDenom_def]
  ring

/-- Uniform lower bound $4 \le \mathrm{coupledDenom}(\gamma, \lambda)$ for all real parameters
$\gamma, \lambda \in \mathbb{R}$. -/
theorem four_le_coupledDenom (γ lam : ℝ) : 4 ≤ coupledDenom γ lam := by
  rw [coupledDenom_eq_sq_add_four]
  linarith [sq_nonneg (lam + 2 * γ)]

/-- Strict positivity $0 < \mathrm{coupledDenom}(\gamma, \lambda)$ for all $\gamma, \lambda \in
\mathbb{R}$. -/
theorem coupledDenom_pos (γ lam : ℝ) : 0 < coupledDenom γ lam :=
  lt_of_lt_of_le (by norm_num) (four_le_coupledDenom γ lam)

/-- Nonvanishing $\mathrm{coupledDenom}(\gamma, \lambda) \ne 0$ for all $\gamma, \lambda \in
\mathbb{R}$. -/
theorem coupledDenom_ne_zero (γ lam : ℝ) : coupledDenom γ lam ≠ 0 :=
  (coupledDenom_pos γ lam).ne'

/-- Factorization of the $3 \times 3$ Sylvester determinant `quadSylvesterDet` for the coupled
$\lambda\text{--}\omega$ linear block as $(\lambda + 2\gamma) \cdot \mathrm{coupledDenom}(\gamma,
\lambda)$. -/
theorem quadSylvesterDet_coupledLambdaOmega (γ lam : ℝ) :
    quadSylvesterDet γ (-1) 1 γ lam = (lam + 2 * γ) * coupledDenom γ lam := by
  rw [quadSylvesterDet_apply, coupledDenom_def]
  ring

/-- Closed-form quadratic manifold $x^2$-coefficient $a_0$ with $-e_3$ numerator term matching the
$x y$-coupling forcing. -/
noncomputable def coupledCoeffA0 (γ lam e₀ e₁ e₃ : ℝ) : ℝ :=
  (e₀ * (lam + 2 * γ) + 2 * (e₀ + e₁) / (lam + 2 * γ) - e₃) / coupledDenom γ lam

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledCoeffA0`. -/
theorem coupledCoeffA0_def (γ lam e₀ e₁ e₃ : ℝ) :
    coupledCoeffA0 γ lam e₀ e₁ e₃ =
      (e₀ * (lam + 2 * γ) + 2 * (e₀ + e₁) / (lam + 2 * γ) - e₃) / coupledDenom γ lam := rfl

/-- Closed-form quadratic manifold $x y$-coefficient $a_1$. -/
noncomputable def coupledCoeffA1 (γ lam e₀ e₁ e₃ : ℝ) : ℝ :=
  e₀ - (e₀ * (lam + 2 * γ) ^ 2 + 2 * (e₀ + e₁) - e₃ * (lam + 2 * γ)) / coupledDenom γ lam

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledCoeffA1`. -/
theorem coupledCoeffA1_def (γ lam e₀ e₁ e₃ : ℝ) :
    coupledCoeffA1 γ lam e₀ e₁ e₃ =
      e₀ - (e₀ * (lam + 2 * γ) ^ 2 + 2 * (e₀ + e₁) - e₃ * (lam + 2 * γ)) / coupledDenom γ lam :=
  rfl

/-- Closed-form quadratic manifold $y^2$-coefficient $a_2$. -/
noncomputable def coupledCoeffA2 (γ lam e₀ e₁ e₃ : ℝ) : ℝ :=
  (e₀ + e₁) / (lam + 2 * γ) -
    (e₀ * (lam + 2 * γ) ^ 2 + 2 * (e₀ + e₁) - e₃ * (lam + 2 * γ)) /
      ((lam + 2 * γ) * coupledDenom γ lam)

/-- Definitional unfolding of `Papers.arxiv_2106_06456.coupledCoeffA2`. -/
theorem coupledCoeffA2_def (γ lam e₀ e₁ e₃ : ℝ) :
    coupledCoeffA2 γ lam e₀ e₁ e₃ =
      (e₀ + e₁) / (lam + 2 * γ) -
        (e₀ * (lam + 2 * γ) ^ 2 + 2 * (e₀ + e₁) - e₃ * (lam + 2 * γ)) /
          ((lam + 2 * γ) * coupledDenom γ lam) := rfl

/-- **Unique closed-form solution of the coupled $\lambda\text{--}\omega$ quadratic jet system.**
Whenever $\lambda + 2\gamma \ne 0$, the quadratic jet linear system for $(a_0, a_1, a_2)$ is
uniquely solved by `coupledCoeffA0`, `coupledCoeffA1`, and `coupledCoeffA2`. -/
theorem coupledJet_eq_iff_coeffs {γ lam : ℝ} (hσ : lam + 2 * γ ≠ 0)
    (e₀ e₁ e₃ a₀ a₁ a₂ : ℝ) :
    (-lam * a₀ + e₀ - 2 * a₀ * γ - a₁ = 0 ∧
      -lam * a₂ + e₁ + a₁ - 2 * a₂ * γ = 0 ∧
      -lam * a₁ + e₃ + 2 * a₀ - 2 * a₁ * γ - 2 * a₂ = 0) ↔
      (a₀ = coupledCoeffA0 γ lam e₀ e₁ e₃ ∧
        a₁ = coupledCoeffA1 γ lam e₀ e₁ e₃ ∧
        a₂ = coupledCoeffA2 γ lam e₀ e₁ e₃) := by
  have hD : coupledDenom γ lam ≠ 0 := coupledDenom_ne_zero γ lam
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have ha₀ : ((lam + 2 * γ) * coupledDenom γ lam) * a₀ =
        e₀ * (lam + 2 * γ) ^ 2 + 2 * (e₀ + e₁) - e₃ * (lam + 2 * γ) := by
      rw [coupledDenom_eq_sq_add_four]
      linear_combination -((lam + 2 * γ) ^ 2 + 2) * h₁ - 2 * h₂ + (lam + 2 * γ) * h₃
    have ha₁ : coupledDenom γ lam * a₁ =
        e₀ * coupledDenom γ lam -
          (e₀ * (lam + 2 * γ) ^ 2 + 2 * (e₀ + e₁) - e₃ * (lam + 2 * γ)) := by
      rw [coupledDenom_eq_sq_add_four]
      linear_combination -2 * h₁ + 2 * h₂ - (lam + 2 * γ) * h₃
    have ha₂ : ((lam + 2 * γ) * coupledDenom γ lam) * a₂ =
        (e₀ + e₁) * coupledDenom γ lam -
          (e₀ * (lam + 2 * γ) ^ 2 + 2 * (e₀ + e₁) - e₃ * (lam + 2 * γ)) := by
      rw [coupledDenom_eq_sq_add_four]
      linear_combination -2 * h₁ - ((lam + 2 * γ) ^ 2 + 2) * h₂ - (lam + 2 * γ) * h₃
    refine ⟨?_, ?_, ?_⟩
    · rw [coupledCoeffA0_def]
      field_simp [hσ, hD]
      linarith [ha₀]
    · rw [coupledCoeffA1_def]
      field_simp [hD]
      linarith [ha₁]
    · rw [coupledCoeffA2_def]
      field_simp [hσ, hD]
      linarith [ha₂]
  · rintro ⟨rfl, rfl, rfl⟩
    rw [coupledCoeffA0_def, coupledCoeffA1_def, coupledCoeffA2_def]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hσ, hD]; rw [coupledDenom_eq_sq_add_four]; ring
    · field_simp [hσ, hD]; rw [coupledDenom_eq_sq_add_four]; ring
    · field_simp [hσ, hD]; rw [coupledDenom_eq_sq_add_four]; ring

/-- Positive-parameter specialization of `Papers.arxiv_2106_06456.coupledJet_eq_iff_coeffs` for
$\gamma > 0$ and $\lambda > 0$. -/
theorem coupledJet_eq_iff_coeffs_of_pos {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (e₀ e₁ e₃ a₀ a₁ a₂ : ℝ) :
    (-lam * a₀ + e₀ - 2 * a₀ * γ - a₁ = 0 ∧
      -lam * a₂ + e₁ + a₁ - 2 * a₂ * γ = 0 ∧
      -lam * a₁ + e₃ + 2 * a₀ - 2 * a₁ * γ - 2 * a₂ = 0) ↔
      (a₀ = coupledCoeffA0 γ lam e₀ e₁ e₃ ∧
        a₁ = coupledCoeffA1 γ lam e₀ e₁ e₃ ∧
        a₂ = coupledCoeffA2 γ lam e₀ e₁ e₃) :=
  coupledJet_eq_iff_coeffs (add_pos hlam (mul_pos zero_lt_two hγ)).ne' e₀ e₁ e₃ a₀ a₁ a₂

/-- At $\gamma = 1$, $\lambda = 1$, and $(e_0, e_1, e_3) = (0, 0, 1)$, replacing $-e_3$ by $-e_0$
in the numerator of $a_0$ yields $a_0 = 0$, for which no $(a_1, a_2)$ satisfies the quadratic jet
linear system, whereas `coupledCoeffA0 1 1 0 0 1 = -1 / 13` together with `coupledCoeffA1` and
`coupledCoeffA2` satisfies the quadratic jet linear system. -/
theorem not_exists_coupledJet_of_sub_e0_zero_zero_one :
    ((0 : ℝ) * (1 + 2 * 1) + 2 * (0 + 0) / (1 + 2 * 1) - 0) / coupledDenom 1 1 = 0 ∧
    (¬ ∃ a₁ a₂ : ℝ,
      -(1 : ℝ) * 0 + 0 - 2 * 0 * 1 - a₁ = 0 ∧
      -(1 : ℝ) * a₂ + 0 + a₁ - 2 * a₂ * 1 = 0 ∧
      -(1 : ℝ) * a₁ + 1 + 2 * 0 - 2 * a₁ * 1 - 2 * a₂ = 0) ∧
    coupledCoeffA0 1 1 0 0 1 = -1 / 13 ∧
    coupledCoeffA1 1 1 0 0 1 = 3 / 13 ∧
    coupledCoeffA2 1 1 0 0 1 = 1 / 13 ∧
    (-(1 : ℝ) * coupledCoeffA0 1 1 0 0 1 + 0 - 2 * coupledCoeffA0 1 1 0 0 1 * 1 -
        coupledCoeffA1 1 1 0 0 1 = 0 ∧
      -(1 : ℝ) * coupledCoeffA2 1 1 0 0 1 + 0 + coupledCoeffA1 1 1 0 0 1 -
        2 * coupledCoeffA2 1 1 0 0 1 * 1 = 0 ∧
      -(1 : ℝ) * coupledCoeffA1 1 1 0 0 1 + 1 + 2 * coupledCoeffA0 1 1 0 0 1 -
        2 * coupledCoeffA1 1 1 0 0 1 * 1 - 2 * coupledCoeffA2 1 1 0 0 1 = 0) := by
  refine ⟨by rw [coupledDenom_def]; norm_num, ?_,
    by rw [coupledCoeffA0_def, coupledDenom_def]; norm_num,
    by rw [coupledCoeffA1_def, coupledDenom_def]; norm_num,
    by rw [coupledCoeffA2_def, coupledDenom_def]; norm_num, ?_⟩
  · rintro ⟨a₁, a₂, h₁, h₂, h₃⟩
    linarith
  · exact (coupledJet_eq_iff_coeffs_of_pos zero_lt_one zero_lt_one 0 0 1 _ _ _).mpr ⟨rfl, rfl, rfl⟩

/-- Canonical quadratic limit-cycle manifold graph
$z = -\frac{x^2}{D} + \frac{(\lambda + 2\gamma) x y}{D} + \frac{y^2}{D}$ obtained at
$e_0 = e_1 = 0, e_3 = 1$, where $D = \mathrm{coupledDenom}(\gamma, \lambda)$. -/
noncomputable def limitCycleManifoldGraph (γ lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  -p.1 ^ 2 / coupledDenom γ lam + (lam + 2 * γ) * p.1 * p.2 / coupledDenom γ lam +
    p.2 ^ 2 / coupledDenom γ lam

/-- Definitional unfolding of `Papers.arxiv_2106_06456.limitCycleManifoldGraph`. -/
theorem limitCycleManifoldGraph_def (γ lam : ℝ) (p : ℝ × ℝ) :
    limitCycleManifoldGraph γ lam p =
      -p.1 ^ 2 / coupledDenom γ lam + (lam + 2 * γ) * p.1 * p.2 / coupledDenom γ lam +
        p.2 ^ 2 / coupledDenom γ lam := rfl

@[simp, grind =]
theorem limitCycleManifoldGraph_apply (γ lam : ℝ) (p : ℝ × ℝ) :
    limitCycleManifoldGraph γ lam p =
      -p.1 ^ 2 / coupledDenom γ lam + (lam + 2 * γ) * p.1 * p.2 / coupledDenom γ lam +
        p.2 ^ 2 / coupledDenom γ lam := rfl

/-- Identification of `Papers.arxiv_2106_06456.limitCycleManifoldGraph` with
`Dynamics.quadraticForm2D` at $(a_0, a_1, a_2) = (-1 / D, (\lambda + 2\gamma) / D, 1 / D)$. -/
theorem limitCycleManifoldGraph_eq_quadraticForm2D (γ lam : ℝ) :
    limitCycleManifoldGraph γ lam =
      quadraticForm2D (-1 / coupledDenom γ lam) ((lam + 2 * γ) / coupledDenom γ lam)
        (1 / coupledDenom γ lam) := by
  ext p
  rw [limitCycleManifoldGraph_apply, quadraticForm2D_apply]
  ring

/-- Evaluation of `Papers.arxiv_2106_06456.coupledCoeffA0` at $e_0 = 0, e_1 = 0, e_3 = 1$. -/
theorem coupledCoeffA0_zero_zero_one (γ lam : ℝ) :
    coupledCoeffA0 γ lam 0 0 1 = -1 / coupledDenom γ lam := by
  rw [coupledCoeffA0_def]
  ring

/-- Evaluation of `Papers.arxiv_2106_06456.coupledCoeffA1` at $e_0 = 0, e_1 = 0, e_3 = 1$. -/
theorem coupledCoeffA1_zero_zero_one (γ lam : ℝ) :
    coupledCoeffA1 γ lam 0 0 1 = (lam + 2 * γ) / coupledDenom γ lam := by
  rw [coupledCoeffA1_def]
  ring

/-- Evaluation of `Papers.arxiv_2106_06456.coupledCoeffA2` at $e_0 = 0, e_1 = 0, e_3 = 1$ when
$\lambda + 2\gamma \ne 0$. -/
theorem coupledCoeffA2_zero_zero_one {γ lam : ℝ} (hσ : lam + 2 * γ ≠ 0) :
    coupledCoeffA2 γ lam 0 0 1 = 1 / coupledDenom γ lam := by
  rw [coupledCoeffA2_def]
  field_simp [hσ, coupledDenom_ne_zero γ lam]
  ring

/-- Specialization of `Dynamics.quadraticForm2D` at `coupledCoeffA0/A1/A2` with
$e_0 = 0, e_1 = 0, e_3 = 1$ when $\lambda + 2\gamma \ne 0$. -/
theorem limitCycleManifoldGraph_eq_quadraticForm2D_coupledCoeff {γ lam : ℝ}
    (hσ : lam + 2 * γ ≠ 0) :
    limitCycleManifoldGraph γ lam =
      quadraticForm2D (coupledCoeffA0 γ lam 0 0 1) (coupledCoeffA1 γ lam 0 0 1)
        (coupledCoeffA2 γ lam 0 0 1) := by
  rw [limitCycleManifoldGraph_eq_quadraticForm2D, coupledCoeffA0_zero_zero_one,
    coupledCoeffA1_zero_zero_one, coupledCoeffA2_zero_zero_one hσ]

/-- **Unconditional cubic-order tangency of `limitCycleManifoldGraph`.** For all real parameters
$\gamma, \lambda \in \mathbb{R}$ (including $\lambda + 2\gamma = 0$) and arbitrary quadratic
planar couplings $f_1, f_2$ and vertical coupling $f_3$ with $x^2, y^2, x y$-coefficients
$e_0 = 0, e_1 = 0, e_3 = 1$, the invariance residual along `limitCycleManifoldGraph γ lam` is
$\mathcal{O}(\|p\|^3)$ at the origin. -/
theorem coupledLambdaOmegaResidual_limitCycleManifold_isBigO_cube
    (γ lam c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₂ e₄ e₅ : ℝ) :
    coupledLambdaOmegaResidual γ lam
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
        (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
        (quadraticCoupling3D 0 0 e₂ 1 e₄ e₅)
        (-1 / coupledDenom γ lam) ((lam + 2 * γ) / coupledDenom γ lam)
        (1 / coupledDenom γ lam) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
  rw [coupledLambdaOmegaResidual_isBigO_cube_iff]
  have hD : coupledDenom γ lam ≠ 0 := coupledDenom_ne_zero γ lam
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hD]; ring
  · field_simp [hD]; ring
  · field_simp [hD]; rw [coupledDenom_eq_sq_add_four]; ring

/-- Unconditional $\mathcal{O}(\|p\|^3)$ tangency of `limitCycleManifoldGraph γ lam` for the
concrete bilinear couplings $f_1(x, y, z) = y z$, $f_2(x, y, z) = x z$, $f_3(x, y, z) = x y$. -/
theorem coupledLambdaOmegaResidual_canonical_isBigO_cube (γ lam : ℝ) :
    coupledLambdaOmegaResidual γ lam
        (fun z ↦ z.1.2 * z.2) (fun z ↦ z.1.1 * z.2) (fun z ↦ z.1.1 * z.1.2)
        (-1 / coupledDenom γ lam) ((lam + 2 * γ) / coupledDenom γ lam)
        (1 / coupledDenom γ lam) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
  have hf₁ : (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2 * z.2) = quadraticCoupling3D 0 0 0 0 1 0 := by
    ext z; simp [quadraticCoupling3D_apply]
  have hf₂ : (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 * z.2) = quadraticCoupling3D 0 0 0 0 0 1 := by
    ext z; simp [quadraticCoupling3D_apply, mul_comm]
  have hf₃ : (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 * z.1.2) = quadraticCoupling3D 0 0 0 1 0 0 := by
    ext z; simp [quadraticCoupling3D_apply]
  rw [hf₁, hf₂, hf₃]
  exact coupledLambdaOmegaResidual_limitCycleManifold_isBigO_cube γ lam
    0 0 0 0 1 0 0 0 0 0 0 1 0 0 0

end CoupledManifold

/-! ### 3. Reduced Dynamics, Polar Equations, and Modified Limit-Cycle Radius -/

section ReducedPolarAndRadius

/-- Reduced planar vector field on $\mathbb{R} \times \mathbb{R}$ obtained by restricting the
coupled 3-D $\lambda\text{--}\omega$ system with bilinear couplings $f_1(x, y, z) = y z$ and
$f_2(x, y, z) = x z$ to `Papers.arxiv_2106_06456.limitCycleManifoldGraph`. -/
noncomputable def reducedLimitCycleField (γ lam : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  reducedVectorField (coupledLambdaOmegaLinearCLM γ)
    (fun z ↦ (z.1.2 * z.2 - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
      z.1.1 * z.2 - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2)))
    (limitCycleManifoldGraph γ lam)

/-- Definitional unfolding of `Papers.arxiv_2106_06456.reducedLimitCycleField`. -/
theorem reducedLimitCycleField_def (γ lam : ℝ) :
    reducedLimitCycleField γ lam =
      reducedVectorField (coupledLambdaOmegaLinearCLM γ)
        (fun z ↦ (z.1.2 * z.2 - z.1.1 * (z.1.1 ^ 2 + z.1.2 ^ 2),
          z.1.1 * z.2 - z.1.2 * (z.1.1 ^ 2 + z.1.2 ^ 2)))
        (limitCycleManifoldGraph γ lam) := rfl

@[simp, grind =]
theorem reducedLimitCycleField_apply (γ lam : ℝ) (p : ℝ × ℝ) :
    reducedLimitCycleField γ lam p =
      ((γ - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - p.2 +
        p.2 * (-p.1 ^ 2 / coupledDenom γ lam +
          (lam + 2 * γ) * p.1 * p.2 / coupledDenom γ lam +
          p.2 ^ 2 / coupledDenom γ lam),
       p.1 + (γ - (p.1 ^ 2 + p.2 ^ 2)) * p.2 +
        p.1 * (-p.1 ^ 2 / coupledDenom γ lam +
          (lam + 2 * γ) * p.1 * p.2 / coupledDenom γ lam +
          p.2 ^ 2 / coupledDenom γ lam)) := by
  rw [reducedLimitCycleField_def, reducedVectorField_apply, coupledLambdaOmegaLinearCLM_apply,
    limitCycleManifoldGraph_apply]
  ext <;> dsimp <;> ring

/-- Cartesian evaluation of `Papers.arxiv_2106_06456.reducedLimitCycleField` at polar coordinates
$p = (R \cos\theta, R \sin\theta)$. -/
theorem reducedLimitCycleField_polarCoord (γ lam R θ : ℝ) :
    reducedLimitCycleField γ lam (polarCoord R θ) =
      ((γ - R ^ 2) * R * Real.cos θ - R * Real.sin θ +
        R * Real.sin θ * (-R ^ 2 * Real.cos θ ^ 2 / coupledDenom γ lam +
          (lam + 2 * γ) * R ^ 2 * Real.cos θ * Real.sin θ / coupledDenom γ lam +
          R ^ 2 * Real.sin θ ^ 2 / coupledDenom γ lam),
       R * Real.cos θ + (γ - R ^ 2) * R * Real.sin θ +
        R * Real.cos θ * (-R ^ 2 * Real.cos θ ^ 2 / coupledDenom γ lam +
          (lam + 2 * γ) * R ^ 2 * Real.sin θ * Real.cos θ / coupledDenom γ lam +
          R ^ 2 * Real.sin θ ^ 2 / coupledDenom γ lam)) := by
  rw [reducedLimitCycleField_apply, polarCoord_fst, polarCoord_snd]
  have hr2 : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hr2]
  ext <;> [ring; ring]

/-- Polar radial velocity $\dot{R}(\theta)$ of `Papers.arxiv_2106_06456.reducedLimitCycleField` at
`(polarCoord R θ)`, defined genuinely via `Dynamics.polarRadialVel`. -/
noncomputable def reducedRadialVel (γ lam R θ : ℝ) : ℝ :=
  polarRadialVel θ (reducedLimitCycleField γ lam (polarCoord R θ))

/-- Definitional unfolding of `Papers.arxiv_2106_06456.reducedRadialVel`. -/
theorem reducedRadialVel_def (γ lam R θ : ℝ) :
    reducedRadialVel γ lam R θ =
      polarRadialVel θ (reducedLimitCycleField γ lam (polarCoord R θ)) := rfl

/-- Polar angular velocity $\dot{\theta}(\theta)$ of
`Papers.arxiv_2106_06456.reducedLimitCycleField` at `(polarCoord R θ)`, defined genuinely via
`Dynamics.polarAngularVel`. -/
noncomputable def reducedAngularVel (γ lam R θ : ℝ) : ℝ :=
  polarAngularVel R θ (reducedLimitCycleField γ lam (polarCoord R θ))

/-- Definitional unfolding of `Papers.arxiv_2106_06456.reducedAngularVel`. -/
theorem reducedAngularVel_def (γ lam R θ : ℝ) :
    reducedAngularVel γ lam R θ =
      polarAngularVel R θ (reducedLimitCycleField γ lam (polarCoord R θ)) := rfl

/-- **Polar ODE equivalence for `Papers.arxiv_2106_06456.reducedLimitCycleField` away from the
origin.** When $R(t) \ne 0$, a polar curve $s \mapsto (R(s) \cos\theta(s), R(s) \sin\theta(s))$ with
derivatives $(R', \theta')$ at $t$ is tangent to `reducedLimitCycleField γ lam` if and only if
$R' = \mathrm{reducedRadialVel}(\gamma, \lambda, R(t), \theta(t))$ and
$\theta' = \mathrm{reducedAngularVel}(\gamma, \lambda, R(t), \theta(t))$. -/
theorem hasDerivAt_polarCoord_reducedLimitCycleField_iff {γ lam : ℝ} {R θ : ℝ → ℝ}
    {R' θ' t : ℝ} (hR' : HasDerivAt R R' t) (hθ' : HasDerivAt θ θ' t) (hR0 : R t ≠ 0) :
    HasDerivAt (fun s ↦ polarCoord (R s) (θ s))
        (reducedLimitCycleField γ lam (polarCoord (R t) (θ t))) t ↔
      R' = reducedRadialVel γ lam (R t) (θ t) ∧
        θ' = reducedAngularVel γ lam (R t) (θ t) := by
  rw [reducedRadialVel_def, reducedAngularVel_def]
  exact hasDerivAt_polarCoord_iff hR' hθ' hR0

private lemma limitCycleManifoldGraph_polarCoord_two_theta (γ lam R θ : ℝ) :
    -R ^ 2 * Real.cos θ ^ 2 / coupledDenom γ lam +
        (lam + 2 * γ) * R ^ 2 * Real.cos θ * Real.sin θ / coupledDenom γ lam +
        R ^ 2 * Real.sin θ ^ 2 / coupledDenom γ lam =
      (-R ^ 2 * Real.cos (2 * θ) + (lam + 2 * γ) * (R ^ 2 * Real.sin (2 * θ) / 2)) /
        coupledDenom γ lam := by
  rw [Real.cos_two_mul', Real.sin_two_mul]
  ring

/-- Double-angle reduction of `Papers.arxiv_2106_06456.reducedRadialVel` in terms of
$\sin(2\theta)$ and $\cos(2\theta)$. -/
theorem reducedRadialVel_eq_two_theta (γ lam R θ : ℝ) :
    reducedRadialVel γ lam R θ =
      (γ - R ^ 2) * R +
        R * Real.sin (2 * θ) *
          ((-R ^ 2 * Real.cos (2 * θ) + (lam + 2 * γ) * (R ^ 2 * Real.sin (2 * θ) / 2)) /
            coupledDenom γ lam) := by
  rw [reducedRadialVel_def, polarRadialVel_apply, reducedLimitCycleField_polarCoord]
  have hz := limitCycleManifoldGraph_polarCoord_two_theta γ lam R θ
  have hz' :
      -R ^ 2 * Real.cos θ ^ 2 / coupledDenom γ lam +
          (lam + 2 * γ) * R ^ 2 * Real.sin θ * Real.cos θ / coupledDenom γ lam +
          R ^ 2 * Real.sin θ ^ 2 / coupledDenom γ lam =
        (-R ^ 2 * Real.cos (2 * θ) + (lam + 2 * γ) * (R ^ 2 * Real.sin (2 * θ) / 2)) /
          coupledDenom γ lam := by
    rw [← hz]; ring
  rw [hz, hz']
  set z := (-R ^ 2 * Real.cos (2 * θ) + (lam + 2 * γ) * (R ^ 2 * Real.sin (2 * θ) / 2)) /
    coupledDenom γ lam
  linear_combination (γ - R ^ 2) * R * Real.cos_sq_add_sin_sq θ - R * z * Real.sin_two_mul θ

/-- Fourth-harmonic reduction of `Papers.arxiv_2106_06456.reducedRadialVel` in terms of
$\sin(4\theta)$ and $\cos(4\theta)$ over `Papers.arxiv_2106_06456.coupledDenom`. -/
theorem reducedRadialVel_eq_four_theta (γ lam R θ : ℝ) :
    reducedRadialVel γ lam R θ =
      γ * R - R ^ 3 +
        R ^ 3 *
          ((-Real.sin (4 * θ) / 2 - (lam + 2 * γ) / 4 * Real.cos (4 * θ) + (lam + 2 * γ) / 4) /
            coupledDenom γ lam) := by
  have hsin4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
  have hcos4 : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq (2 * θ)
  rw [reducedRadialVel_eq_two_theta, hsin4, hcos4]
  ring

/-- At $\gamma = 1$, $\lambda = 1$, $R = 1$, and $\theta = \pi / 4$, the polar radial velocity
evaluates to `reducedRadialVel 1 1 1 (π / 4) = 3 / 26`, whereas dividing the fourth-harmonic
coupling term by `2 * coupledDenom 1 1` yields `3 / 52 ≠ 3 / 26`. -/
theorem reducedRadialVel_pi_div_four_ne_two_mul_coupledDenom :
    reducedRadialVel 1 1 1 (Real.pi / 4) = 3 / 26 ∧
    ((1 : ℝ) - 1 ^ 2) * 1 +
        1 ^ 3 *
          ((-Real.sin (4 * (Real.pi / 4)) / 2 -
              (1 + 2 * 1) / 4 * Real.cos (4 * (Real.pi / 4)) + (1 + 2 * 1) / 4) /
            (2 * coupledDenom 1 1)) = 3 / 52 ∧
    reducedRadialVel 1 1 1 (Real.pi / 4) ≠
      ((1 : ℝ) - 1 ^ 2) * 1 +
        1 ^ 3 *
          ((-Real.sin (4 * (Real.pi / 4)) / 2 -
              (1 + 2 * 1) / 4 * Real.cos (4 * (Real.pi / 4)) + (1 + 2 * 1) / 4) /
            (2 * coupledDenom 1 1)) := by
  have harg : 4 * (Real.pi / 4) = Real.pi := by ring
  have hvel : reducedRadialVel 1 1 1 (Real.pi / 4) = 3 / 26 := by
    rw [reducedRadialVel_eq_four_theta, harg, Real.sin_pi, Real.cos_pi, coupledDenom_def]
    norm_num
  have hprint :
      ((1 : ℝ) - 1 ^ 2) * 1 +
          1 ^ 3 *
            ((-Real.sin (4 * (Real.pi / 4)) / 2 -
                (1 + 2 * 1) / 4 * Real.cos (4 * (Real.pi / 4)) + (1 + 2 * 1) / 4) /
              (2 * coupledDenom 1 1)) = 3 / 52 := by
    rw [harg, Real.sin_pi, Real.cos_pi, coupledDenom_def]
    norm_num
  refine ⟨hvel, hprint, ?_⟩
  rw [hvel, hprint]
  norm_num

/-- Trigonometric-square formula for `Papers.arxiv_2106_06456.reducedAngularVel` away from the
origin ($R \ne 0$). -/
theorem reducedAngularVel_eq_trig_sq (γ lam : ℝ) {R : ℝ} (hR : R ≠ 0) (θ : ℝ) :
    reducedAngularVel γ lam R θ =
      1 + R ^ 2 * Real.cos (2 * θ) *
        ((-Real.cos θ ^ 2 + Real.sin θ * Real.cos θ * (lam + 2 * γ) + Real.sin θ ^ 2) /
          coupledDenom γ lam) := by
  rw [reducedAngularVel_def, polarAngularVel_apply, reducedLimitCycleField_polarCoord,
    div_eq_iff hR, Real.cos_two_mul']
  linear_combination R * Real.cos_sq_add_sin_sq θ

/-- Double-angle formula for `Papers.arxiv_2106_06456.reducedAngularVel` in terms of
$\cos(2\theta)$ and $\sin(2\theta)$ away from the origin ($R \ne 0$). -/
theorem reducedAngularVel_eq_two_theta (γ lam : ℝ) {R : ℝ} (hR : R ≠ 0) (θ : ℝ) :
    reducedAngularVel γ lam R θ =
      1 + R ^ 2 * Real.cos (2 * θ) *
        ((-Real.cos (2 * θ) + Real.sin (2 * θ) / 2 * (lam + 2 * γ)) /
          coupledDenom γ lam) := by
  rw [reducedAngularVel_eq_trig_sq γ lam hR θ, Real.cos_two_mul', Real.sin_two_mul]
  ring

/-- Identification of `Papers.arxiv_2106_06456.reducedRadialVel` with the fourth-harmonic phase
observable `Dynamics.quadHarmonic`. -/
theorem reducedRadialVel_eq_quadHarmonic (γ lam R : ℝ) :
    reducedRadialVel γ lam R =
      quadHarmonic
        (γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam))
        (-R ^ 3 / (2 * coupledDenom γ lam))
        (-R ^ 3 * (lam + 2 * γ) / (4 * coupledDenom γ lam)) := by
  funext θ
  rw [reducedRadialVel_eq_four_theta, quadHarmonic_apply]
  ring

/-- Quarter-period angular symmetry: `reducedRadialVel γ lam R` is periodic in $\theta$ with period
$\pi / 2$. -/
theorem periodic_reducedRadialVel (γ lam R : ℝ) :
    Function.Periodic (reducedRadialVel γ lam R) (Real.pi / 2) := by
  rw [reducedRadialVel_eq_quadHarmonic]
  exact periodic_quadHarmonic _ _ _

/-- Quarter-turn antiphase evaluation of `Papers.arxiv_2106_06456.reducedRadialVel` at
$\theta + \pi / 4$, reversing the signs of the $\sin(4\theta)$ and $\cos(4\theta)$ harmonic terms.
-/
theorem reducedRadialVel_add_pi_div_four (γ lam R θ : ℝ) :
    reducedRadialVel γ lam R (θ + Real.pi / 4) =
      γ * R - R ^ 3 +
        R ^ 3 *
          ((Real.sin (4 * θ) / 2 + (lam + 2 * γ) / 4 * Real.cos (4 * θ) + (lam + 2 * γ) / 4) /
            coupledDenom γ lam) := by
  have h := congrFun (reducedRadialVel_eq_quadHarmonic γ lam R) (θ + Real.pi / 4)
  rw [h, quadHarmonic_add_pi_div_four]
  ring

/-- Pairwise cancellation of the oscillatory fourth-harmonic terms between $\theta$ and
$\theta + \pi / 4$ in `Papers.arxiv_2106_06456.reducedRadialVel`. -/
theorem reducedRadialVel_add_self_add_pi_div_four (γ lam R θ : ℝ) :
    reducedRadialVel γ lam R θ + reducedRadialVel γ lam R (θ + Real.pi / 4) =
      2 * (γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam)) := by
  have h := reducedRadialVel_eq_quadHarmonic γ lam R
  calc
    reducedRadialVel γ lam R θ + reducedRadialVel γ lam R (θ + Real.pi / 4)
        = quadHarmonic
            (γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam))
            (-R ^ 3 / (2 * coupledDenom γ lam))
            (-R ^ 3 * (lam + 2 * γ) / (4 * coupledDenom γ lam)) θ +
          quadHarmonic
            (γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam))
            (-R ^ 3 / (2 * coupledDenom γ lam))
            (-R ^ 3 * (lam + 2 * γ) / (4 * coupledDenom γ lam)) (θ + Real.pi / 4) := by
          rw [← h]
    _ = 2 * (γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam)) :=
        quadHarmonic_add_self_add_pi_div_four _ _ _ θ

/-- Phase average of `Papers.arxiv_2106_06456.reducedRadialVel` over $[0, 2\pi]$. -/
theorem phaseAverage_reducedRadialVel (γ lam R : ℝ) :
    phaseAverage (reducedRadialVel γ lam R) =
      γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) := by
  rw [reducedRadialVel_eq_quadHarmonic, phaseAverage_quadHarmonic]

/-- Global maximum of `reducedRadialVel γ lam R` over $\theta \in \mathbb{R}$. -/
theorem sSup_range_reducedRadialVel (γ lam R : ℝ) :
    sSup (range (reducedRadialVel γ lam R)) =
      γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) +
        Real.sqrt ((-R ^ 3 / (2 * coupledDenom γ lam)) ^ 2 +
          (-R ^ 3 * (lam + 2 * γ) / (4 * coupledDenom γ lam)) ^ 2) := by
  rw [reducedRadialVel_eq_quadHarmonic, sSup_range_quadHarmonic]

/-- Global minimum of `reducedRadialVel γ lam R` over $\theta \in \mathbb{R}$. -/
theorem sInf_range_reducedRadialVel (γ lam R : ℝ) :
    sInf (range (reducedRadialVel γ lam R)) =
      γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) -
        Real.sqrt ((-R ^ 3 / (2 * coupledDenom γ lam)) ^ 2 +
          (-R ^ 3 * (lam + 2 * γ) / (4 * coupledDenom γ lam)) ^ 2) := by
  rw [reducedRadialVel_eq_quadHarmonic, sInf_range_quadHarmonic]

/-- **Equivalence characterizations of the cubic radial balance condition.** The mean radial drift
$\gamma R - R^3 + R^3 \frac{(\lambda + 2\gamma)/4}{D}$ vanishes if and only if:
1. Quarter-turn antiphase velocities cancel identically for all $\theta \in \mathbb{R}$;
2. The global minimum radial velocity equals the negative of the global maximum radial velocity;
3. The $[0, 2\pi]$ phase average of `reducedRadialVel γ lam R` vanishes. -/
theorem cubicRadialBalance_iff (γ lam R : ℝ) :
    ((γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) = 0) ↔
      (∀ θ, reducedRadialVel γ lam R θ + reducedRadialVel γ lam R (θ + Real.pi / 4) = 0)) ∧
    ((γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) = 0) ↔
      sInf (range (reducedRadialVel γ lam R)) = -sSup (range (reducedRadialVel γ lam R))) ∧
    ((γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) = 0) ↔
      phaseAverage (reducedRadialVel γ lam R) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hc θ
      rw [reducedRadialVel_add_self_add_pi_div_four, hc, mul_zero]
    · intro hall
      have h0 := hall 0
      rw [reducedRadialVel_add_self_add_pi_div_four] at h0
      linarith
  · rw [reducedRadialVel_eq_quadHarmonic, sInf_range_quadHarmonic_eq_neg_sSup_iff]
  · rw [phaseAverage_reducedRadialVel]

/-- Modified limit-cycle radius
$R'_0 = \sqrt{\frac{\gamma}{1 - \frac{\lambda + 2\gamma}{4 D}}}$ on the 3-D quadratic limit-cycle
manifold, where $D = \mathrm{coupledDenom}(\gamma, \lambda)$. -/
noncomputable def modifiedLimitCycleRadius (γ lam : ℝ) : ℝ :=
  Real.sqrt (γ / (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam)))

/-- Definitional unfolding of `Papers.arxiv_2106_06456.modifiedLimitCycleRadius`. -/
theorem modifiedLimitCycleRadius_def (γ lam : ℝ) :
    modifiedLimitCycleRadius γ lam =
      Real.sqrt (γ / (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam))) := rfl

/-- Universal positivity $0 < 4 \, \mathrm{coupledDenom}(\gamma, \lambda) - (\lambda + 2\gamma)$
for all real parameters $\gamma, \lambda \in \mathbb{R}$. -/
theorem four_mul_coupledDenom_sub_pos (γ lam : ℝ) :
    0 < 4 * coupledDenom γ lam - (lam + 2 * γ) := by
  rw [coupledDenom_eq_sq_add_four]
  nlinarith [sq_nonneg (2 * (lam + 2 * γ) - 1 / 4)]

/-- Universal positivity of the denominator $1 - \frac{\lambda + 2\gamma}{4 D} > 0$ inside
`Papers.arxiv_2106_06456.modifiedLimitCycleRadius` for all $\gamma, \lambda \in \mathbb{R}$. -/
theorem one_sub_radius_shift_pos (γ lam : ℝ) :
    0 < 1 - (lam + 2 * γ) / (4 * coupledDenom γ lam) := by
  have h4D : 0 < 4 * coupledDenom γ lam := mul_pos (by norm_num) (coupledDenom_pos γ lam)
  have hrew : 1 - (lam + 2 * γ) / (4 * coupledDenom γ lam) =
      (4 * coupledDenom γ lam - (lam + 2 * γ)) / (4 * coupledDenom γ lam) := by
    field_simp [coupledDenom_ne_zero γ lam]
  rw [hrew]
  exact div_pos (four_mul_coupledDenom_sub_pos γ lam) h4D

/-- Whenever $\lambda + 2\gamma > 0$, the denominator factor
$1 - \frac{\lambda + 2\gamma}{4 D}$ is strictly less than $1$. -/
theorem one_sub_radius_shift_lt_one {γ lam : ℝ} (hσ : 0 < lam + 2 * γ) :
    1 - (lam + 2 * γ) / (4 * coupledDenom γ lam) < 1 := by
  have hpos : 0 < (lam + 2 * γ) / (4 * coupledDenom γ lam) :=
    div_pos hσ (mul_pos (by norm_num) (coupledDenom_pos γ lam))
  linarith

/-- `Papers.arxiv_2106_06456.modifiedLimitCycleRadius` is always nonnegative. -/
theorem modifiedLimitCycleRadius_nonneg (γ lam : ℝ) :
    0 ≤ modifiedLimitCycleRadius γ lam :=
  Real.sqrt_nonneg _

/-- For $\gamma > 0$, `modifiedLimitCycleRadius γ lam` is strictly positive for all
$\lambda \in \mathbb{R}$. -/
theorem modifiedLimitCycleRadius_pos {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    0 < modifiedLimitCycleRadius γ lam :=
  Real.sqrt_pos.mpr (div_pos hγ (one_sub_radius_shift_pos γ lam))

/-- For $\gamma \ge 0$, the square of `modifiedLimitCycleRadius γ lam` equals
$\frac{\gamma}{1 - (\lambda + 2\gamma) / (4 D)}$. -/
theorem sq_modifiedLimitCycleRadius {γ : ℝ} (hγ : 0 ≤ γ) (lam : ℝ) :
    modifiedLimitCycleRadius γ lam ^ 2 =
      γ / (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam)) :=
  Real.sq_sqrt (div_nonneg hγ (one_sub_radius_shift_pos γ lam).le)

/-- **Positive root characterization of the cubic radial balance condition.** For $\gamma > 0$ and
$R > 0$, the cubic radial balance condition holds if and only if
$R = \mathrm{modifiedLimitCycleRadius}(\gamma, \lambda)$. -/
theorem cubicRadialBalance_pos_iff_eq_modifiedLimitCycleRadius {γ lam R : ℝ}
    (hγ : 0 < γ) (hR : 0 < R) :
    γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) = 0 ↔
      R = modifiedLimitCycleRadius γ lam := by
  have hden : 0 < 1 - (lam + 2 * γ) / (4 * coupledDenom γ lam) :=
    one_sub_radius_shift_pos γ lam
  have hfac : γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) =
      R * (γ - R ^ 2 * (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam))) := by
    ring
  rw [hfac, mul_eq_zero, or_iff_right hR.ne', sub_eq_zero]
  constructor
  · intro hsq
    have hR2 : R ^ 2 = γ / (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam)) :=
      ((eq_div_iff hden.ne').mpr hsq.symm)
    rw [modifiedLimitCycleRadius_def, ← hR2, Real.sqrt_sq hR.le]
  · rintro rfl
    rw [sq_modifiedLimitCycleRadius hγ.le lam, div_mul_cancel₀ _ hden.ne']

/-- For $\gamma > 0$, `modifiedLimitCycleRadius γ lam` is the unique positive root $R > 0$ of the
cubic radial balance condition. -/
theorem existsUnique_pos_cubicRadialBalance {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    ∃! R : ℝ, 0 < R ∧
      γ * R - R ^ 3 + R ^ 3 * (((lam + 2 * γ) / 4) / coupledDenom γ lam) = 0 := by
  refine ⟨modifiedLimitCycleRadius γ lam,
    ⟨modifiedLimitCycleRadius_pos hγ lam,
      (cubicRadialBalance_pos_iff_eq_modifiedLimitCycleRadius hγ
        (modifiedLimitCycleRadius_pos hγ lam)).mpr rfl⟩,
    fun R ⟨hR, hbal⟩ ↦ (cubicRadialBalance_pos_iff_eq_modifiedLimitCycleRadius hγ hR).mp hbal⟩

/-- **Strict limit-cycle radius increment under stable 3-D coupling.** For all $\gamma > 0$ and
$\lambda > 0$, the modified limit-cycle radius $R'_0$ strictly exceeds the uncoupled limit-cycle
radius $R_0 = \sqrt{\gamma}$. -/
theorem uncoupledLimitCycleRadius_lt_modifiedLimitCycleRadius {γ lam : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) :
    uncoupledLimitCycleRadius γ < modifiedLimitCycleRadius γ lam := by
  have hσ : 0 < lam + 2 * γ := add_pos hlam (mul_pos zero_lt_two hγ)
  have hden_pos : 0 < 1 - (lam + 2 * γ) / (4 * coupledDenom γ lam) :=
    one_sub_radius_shift_pos γ lam
  have hden_lt : 1 - (lam + 2 * γ) / (4 * coupledDenom γ lam) < 1 :=
    one_sub_radius_shift_lt_one hσ
  have hdiv_gt : γ < γ / (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam)) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  rw [uncoupledLimitCycleRadius_def, modifiedLimitCycleRadius_def]
  exact Real.sqrt_lt_sqrt hγ.le hdiv_gt

/-- **Fast-relaxation divergence of `coupledDenom`:** for every $\gamma \in \mathbb{R}$,
$\mathrm{coupledDenom}(\gamma, \lambda) \to +\infty$ as $\lambda \to +\infty$. -/
theorem tendsto_coupledDenom_atTop (γ : ℝ) :
    Tendsto (coupledDenom γ) atTop atTop := by
  have hlin : Tendsto (fun lam : ℝ ↦ lam + 2 * γ) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun lam : ℝ ↦ (lam + 2 * γ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  have hadd : Tendsto (fun lam : ℝ ↦ (lam + 2 * γ) ^ 2 + 4) atTop atTop :=
    hsq.atTop_add tendsto_const_nhds
  exact hadd.congr (fun lam ↦ (coupledDenom_eq_sq_add_four γ lam).symm)

private lemma tendsto_shift_div_coupledDenom_atTop (γ : ℝ) :
    Tendsto (fun lam : ℝ ↦ (lam + 2 * γ) / coupledDenom γ lam) atTop (𝓝 0) := by
  have hlin : Tendsto (fun lam : ℝ ↦ lam + 2 * γ) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hupper : Tendsto (fun lam : ℝ ↦ 1 / (lam + 2 * γ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hlin.eventually_gt_atTop 0] with lam hpos
    exact div_nonneg hpos.le (coupledDenom_pos γ lam).le
  · filter_upwards [hlin.eventually_gt_atTop 0] with lam hpos
    rw [coupledDenom_eq_sq_add_four, div_le_div_iff₀ ((coupledDenom_eq_sq_add_four γ lam) ▸
      coupledDenom_pos γ lam) hpos]
    nlinarith

/-- **Pointwise flattening of `limitCycleManifoldGraph` in the fast-relaxation limit:** for every
$\gamma \in \mathbb{R}$ and $p \in \mathbb{R} \times \mathbb{R}$,
$\mathrm{limitCycleManifoldGraph}(\gamma, \lambda, p) \to 0$ as $\lambda \to +\infty$. -/
theorem tendsto_limitCycleManifoldGraph_atTop (γ : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun lam : ℝ ↦ limitCycleManifoldGraph γ lam p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ ↦ -p.1 ^ 2 / coupledDenom γ lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_coupledDenom_atTop γ)
  have h2 : Tendsto (fun lam : ℝ ↦ (p.1 * p.2) * ((lam + 2 * γ) / coupledDenom γ lam))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_shift_div_coupledDenom_atTop γ).const_mul (p.1 * p.2)
  have h3 : Tendsto (fun lam : ℝ ↦ p.2 ^ 2 / coupledDenom γ lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_coupledDenom_atTop γ)
  have hsum : Tendsto (fun lam : ℝ ↦
      -p.1 ^ 2 / coupledDenom γ lam + (p.1 * p.2) * ((lam + 2 * γ) / coupledDenom γ lam) +
        p.2 ^ 2 / coupledDenom γ lam) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine hsum.congr fun lam ↦ ?_
  rw [limitCycleManifoldGraph_apply]
  ring

/-- **Fast-relaxation decoupling limit of the modified limit-cycle radius:** as $\lambda \to
+\infty$, `modifiedLimitCycleRadius γ lam` converges to `uncoupledLimitCycleRadius γ` for every
$\gamma \in \mathbb{R}$. -/
theorem tendsto_modifiedLimitCycleRadius_atTop (γ : ℝ) :
    Tendsto (modifiedLimitCycleRadius γ) atTop (𝓝 (uncoupledLimitCycleRadius γ)) := by
  have hshift : Tendsto (fun lam : ℝ ↦ (lam + 2 * γ) / (4 * coupledDenom γ lam)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun lam : ℝ ↦ (1 / 4 : ℝ) * ((lam + 2 * γ) / coupledDenom γ lam))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_shift_div_coupledDenom_atTop γ).const_mul (1 / 4 : ℝ)
    exact hmul.congr fun lam ↦ by ring
  have hden : Tendsto (fun lam : ℝ ↦ 1 - (lam + 2 * γ) / (4 * coupledDenom γ lam))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hshift
  have hdiv : Tendsto (fun lam : ℝ ↦ γ / (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam)))
      atTop (𝓝 γ) := by
    simpa only [Pi.div_def, div_one] using tendsto_const_nhds.div hden one_ne_zero
  rw [uncoupledLimitCycleRadius_def]
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv).congr fun _ ↦ rfl

end ReducedPolarAndRadius

end Papers.arxiv_2106_06456
