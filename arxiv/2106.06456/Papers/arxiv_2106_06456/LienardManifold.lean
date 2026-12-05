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

public import PaperLib.Dynamics.Flow.LimitCycle.Lienard
public import PaperLib.Dynamics.Flow.LimitCycle.QuadraticManifold

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Liénard Origin Dichotomy and Three-Dimensional Quadratic Limit-Cycle Manifold

Formalization of Section 2 (*Lienard Equation and its Limits*, lines 103–135, Eqs. (1)–(3)) and
Subsection 2.1 (*Limit Cycle Manifold*, lines 136–241, Eqs. (4)–(17)) of Souma Mazumdar, Premashis
Kumar, and Gautam Gangopadhyay, *Limit Cycle Analysis of 3-D Nonlinear systems*
(`arXiv:2106.06456v1`).

## Main declarations

- **Section 2 — Liénard phase-plane equivalence, Burton–Graef condition, and origin dichotomy**:
  - `Papers.arxiv_2106_06456.lienard_planar_iff_secondOrder`,
    `Papers.arxiv_2106_06456.shiftedLienardField_snd_eq_neg_sub_mul`,
    `Papers.arxiv_2106_06456.shiftedLienard_planar_iff_secondOrder`: equivalence between
    first-order planar trajectories `(x, y)` and global solutions of the second-order Liénard
    equation for unit linear restoring force (Eqs. (1)–(3)).
  - `Papers.arxiv_2106_06456.pos_of_isBurtonGraefLienard_shifted`,
    `Papers.arxiv_2106_06456.isBurtonGraefLienard_shifted_quad_iff`: relation between the
    six-condition Burton–Graef limit-cycle criterion and positive origin damping shift `0 < k`.
  - `Papers.arxiv_2106_06456.shiftedLienard_center_vs_limitCycle_criterion`: complete origin
    dichotomy between the conservative harmonic center at `k = 0, F = 0` (energy conservation,
    `2π`-periodic orbits, purely imaginary eigenvalues, Lyapunov stability) and the unstable
    limit-cycle regime `0 < k` (strictly negative origin damping `-k < 0`, positive-real-part
    eigenvalues, Lyapunov instability).
- **Subsection 2.1 — Coupled 3-D Liénard system and quadratic invariance residual**:
  - `Papers.arxiv_2106_06456.coupledLienardField`,
    `Papers.arxiv_2106_06456.coupledLienardField_zero_couplings_apply`,
    `Papers.arxiv_2106_06456.coupledLienardField_zero_couplings_eq_shiftedLienardField`: coupled
    planar-plus-stable three-dimensional Liénard vector field on `(ℝ × ℝ) × ℝ` (Eqs. (4)–(5)).
  - `Papers.arxiv_2106_06456.coupledLienardMatrix`,
    `Papers.arxiv_2106_06456.coupledLienardField_eq_mulVec_add`,
    `Papers.arxiv_2106_06456.hasFDerivAt_coupledLienardField_zero`,
    `Papers.arxiv_2106_06456.charpoly_coupledLienardMatrix_eval_eq_zero_iff`: `3 × 3`
    block-diagonal linear matrix representation, origin Fréchet derivative, and characteristic roots
    (Eq. (5)).
  - `Papers.arxiv_2106_06456.lienardInvarianceResidual`,
    `Papers.arxiv_2106_06456.hasDerivAt_sub_quadraticForm2D`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_eq_zero_of_hasDerivAt_mem_centerGraph`:
    graph tangency residual along `z = a₀ x^2 + a₁ x y + a₂ y^2` (Eqs. (6)–(8)), together with
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_zero_damping` at `F = 0` (Eq. (9),
    ``) and trivariate quadratic expansions
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_zero_damping_quadraticCoupling3D`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_zero_damping_quadraticCoupling3D_expanded`
    (Eq. (10) and Eqs. (11)–(12)).
  - `Papers.arxiv_2106_06456.lienardInvarianceResidual_sub_zero_damping_isBigO_cube`,
    `Papers.arxiv_2106_06456.not_isBigO_cube_omitted_y_factor_lienard`: cubic-order `O(‖p‖ ^ 3)`
    equivalence of the full (repaired Eq. (8)) and `F = 0` (Eq. (9)) invariance residuals when
    `F(0, 0) = 0` and `F` is differentiable at `(0, 0)`, contrasted with the Burton–Graef-admissible
    counterexample `F(x, y) = x^2 + x` showing quadratic failure when the factor `y` on `F(x, y)` is
    omitted as in Eqs. (5) and (8).
- **Subsection 2.1 — Quadratic manifold linear system, closed-form solution, and `k → 0⁺` limit**:
  - `Papers.arxiv_2106_06456.lienardInvarianceResidual_isBigO_cube_iff`: exact equivalence between
    cubic-order tangency `O(‖p‖ ^ 3)` and the `3 × 3` linear system for `(a₀, a₁, a₂)` (Eq. (13)).
  - `Papers.arxiv_2106_06456.lienardManifoldDenom`, `Papers.arxiv_2106_06456.lienardCoeffA0`,
    `Papers.arxiv_2106_06456.lienardCoeffA1`, `Papers.arxiv_2106_06456.lienardCoeffA2`,
    `Papers.arxiv_2106_06456.lam_add_two_mul_pos`,
    `Papers.arxiv_2106_06456.lienardManifoldDenom_pos`,
    `Papers.arxiv_2106_06456.mul_lienardManifoldDenom`,
    `Papers.arxiv_2106_06456.lienardJet_eq_iff_coeffs`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_isBigO_cube_iff_coeffs`: closed-form
    denominator, positivity, Sylvester factorization, and unique solution equivalence for `0 < lam`
    and `0 ≤ k` (Eq. (14)).
  - `Papers.arxiv_2106_06456.lienardCoeffA0_special`,
    `Papers.arxiv_2106_06456.lienardCoeffA1_special`,
    `Papers.arxiv_2106_06456.lienardCoeffA2_special`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_mk`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_specialGraph_isBigO_cube`,
    `Papers.arxiv_2106_06456.isBigO_cube_repaired_lienard_special`: canonical
    `e₀ = e₁ = 0, e₃ = 1` limit-cycle manifold graph and its cubic-order tangency (Eqs. (15)–(16),
    ``).
  - `Papers.arxiv_2106_06456.lienardManifoldDenom_zero_left`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_zero_left_raw`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_zero_left`,
    `Papers.arxiv_2106_06456.tendsto_lienardManifoldSpecialGraph_nhdsWithin_zero`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_ne_zero_left`: center-manifold
    specialization at `k = 0` (Eq. (17)), right-continuous limit as `k → 0⁺`, and strict separation
    for `0 < k`.

## Source correspondence

`Limit_Cycle_Analysis_of_3-D_Nonlinear_Systems.tex`
(`arXiv:2106.06456v1`):
- Section 2 (`lines 103–135`, Eqs. (1)–(3)):
  - Eqs. (1)–(2) (`lines 106–127`): `Papers.arxiv_2106_06456.lienard_planar_iff_secondOrder`.
  - Burton–Graef conditions (`lines 111–120`):
    `Papers.arxiv_2106_06456.pos_of_isBurtonGraefLienard_shifted`,
    `Papers.arxiv_2106_06456.isBurtonGraefLienard_shifted_quad_iff`.
  - Eq. (3) (`lines 128–134`): `Papers.arxiv_2106_06456.shiftedLienardField_snd_eq_neg_sub_mul`,
    `Papers.arxiv_2106_06456.shiftedLienard_planar_iff_secondOrder`.
  - Origin center vs. limit-cycle criterion (`line 135`):
    `Papers.arxiv_2106_06456.shiftedLienard_center_vs_limitCycle_criterion`.
- Subsection 2.1 (`lines 136–241`, Eqs. (4)–(17)):
  - Eq. (4) (`lines 138–145`): `Papers.arxiv_2106_06456.coupledLienardField`,
    `Papers.arxiv_2106_06456.coupledLienardField_zero_couplings_apply`,
    `Papers.arxiv_2106_06456.coupledLienardField_zero_couplings_eq_shiftedLienardField`.
  - Eq. (5) (`lines 146–159`): `Papers.arxiv_2106_06456.coupledLienardMatrix`,
    `Papers.arxiv_2106_06456.coupledLienardField_eq_mulVec_add`,
    `Papers.arxiv_2106_06456.hasFDerivAt_coupledLienardField_zero`,
    `Papers.arxiv_2106_06456.charpoly_coupledLienardMatrix_eval_eq_zero_iff`.
  - Eq. (6) (``, `lines 160–164`), Eq. (7) (`lines 165–170`), and Eq. (8)
    (`lines 171–176`): `Papers.arxiv_2106_06456.lienardInvarianceResidual`,
    `Papers.arxiv_2106_06456.hasDerivAt_sub_quadraticForm2D`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_eq_zero_of_hasDerivAt_mem_centerGraph`.
  - Eq. (9) (``, `lines 177–182`):
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_zero_damping`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_sub_zero_damping_isBigO_cube`,
    `Papers.arxiv_2106_06456.not_isBigO_cube_omitted_y_factor_lienard`.
  - Eq. (10) (`lines 183–190`) and Eqs. (11)–(12) (`lines 191–202`):
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_zero_damping_quadraticCoupling3D`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_zero_damping_quadraticCoupling3D_expanded`.
  - Eq. (13) (`lines 203–210`):
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_isBigO_cube_iff`.
  - Eq. (14) (`lines 211–219`): `Papers.arxiv_2106_06456.lienardManifoldDenom`,
    `Papers.arxiv_2106_06456.lienardCoeffA0`, `Papers.arxiv_2106_06456.lienardCoeffA1`,
    `Papers.arxiv_2106_06456.lienardCoeffA2`, `Papers.arxiv_2106_06456.lam_add_two_mul_pos`,
    `Papers.arxiv_2106_06456.lienardManifoldDenom_pos`,
    `Papers.arxiv_2106_06456.mul_lienardManifoldDenom`,
    `Papers.arxiv_2106_06456.lienardJet_eq_iff_coeffs`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_isBigO_cube_iff_coeffs`.
  - Eq. (15) (`lines 220–227`) and Eq. (16) (``, `lines 228–234`):
    `Papers.arxiv_2106_06456.lienardCoeffA0_special`,
    `Papers.arxiv_2106_06456.lienardCoeffA1_special`,
    `Papers.arxiv_2106_06456.lienardCoeffA2_special`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_mk`,
    `Papers.arxiv_2106_06456.lienardInvarianceResidual_specialGraph_isBigO_cube`,
    `Papers.arxiv_2106_06456.isBigO_cube_repaired_lienard_special`.
  - Eq. (17) and `k > 0` vs. `k = 0` (`lines 235–241`):
    `Papers.arxiv_2106_06456.lienardManifoldDenom_zero_left`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_zero_left_raw`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_zero_left`,
    `Papers.arxiv_2106_06456.tendsto_lienardManifoldSpecialGraph_nhdsWithin_zero`,
    `Papers.arxiv_2106_06456.lienardManifoldSpecialGraph_ne_zero_left`.

## Formalization Notes

In `arXiv:2106.06456v1`, Eq. (4) (`line 141`) writes the planar Liénard velocity equation with the
factor `y` as `\dot{y} = k y - x - F(x, y) y`, whereas Eqs. (5) and (8) (`lines 155, 174`) omit the
factor `y` and print `-F(x, y)`. With the Liénard damping `-F(x, y) y` from Eq. (4), any `F`
differentiable at `(0, 0)` with `F(0, 0) = 0` contributes only `O(‖p‖ ^ 3)` to the quadratic graph
invariance residual
(`Papers.arxiv_2106_06456.lienardInvarianceResidual_sub_zero_damping_isBigO_cube`), justifying Eq.
(9) (``) and the quadratic coefficient system in Eq. (13). Without the factor
`y`, even on Burton–Graef-admissible damping such as `F(x, y) = x^2 + x` at `k = 1, lam = 1` (where
`(x^2 + x) - 1` satisfies all six Burton–Graef conditions and `F(0, 0) = 0`), the linear part of
`F(x, y)` shifts the `x^2` and `x y` coefficients at quadratic order, so the closed-form
coefficients of Eqs. (14)–(15) do not yield an `O(‖p‖ ^ 3)` residual
(`Papers.arxiv_2106_06456.not_isBigO_cube_omitted_y_factor_lienard`), whereas retaining
`-F(x, y) y` restores `O(‖p‖ ^ 3)` tangency
(`Papers.arxiv_2106_06456.isBigO_cube_repaired_lienard_special`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2106_06456

open Asymptotics Dynamics PaperLib.Dynamics Filter Matrix MeasureTheory Set Topology

/-! ### 1. Planar Liénard Phase-Plane Equivalence and Origin Dichotomy -/

section PlanarLienardAndDichotomy

/-- **Planar first-order equivalence for unit-restoring Liénard dynamics**: a planar curve
`t ↦ (x t, y t)` is a global integral curve of `lienardField F id` if and only if `x' = y`
everywhere on `ℝ` and `x` satisfies `IsLienardSecondOrderSol F id x`. -/
theorem lienard_planar_iff_secondOrder (F : ℝ × ℝ → ℝ) (x y : ℝ → ℝ) :
    (∀ t, HasDerivAt (fun s ↦ (x s, y s)) (lienardField F id (x t, y t)) t) ↔
      (∀ t, HasDerivAt x (y t) t) ∧ IsLienardSecondOrderSol F id x := by
  change IsIntegralCurve (fun s ↦ (x s, y s)) (fun _ ↦ lienardField F id) ↔ _
  rw [isIntegralCurve_prod_lienardField_iff, isLienardSecondOrderSol_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, y, hx, hy⟩, fun ⟨hx, v, hxv, hv⟩ ↦ ⟨hx, ?_⟩⟩
  have hyv : y = v := funext fun t ↦ (hx t).unique (hxv t)
  rwa [hyv]

/-- Factored damping identity `(shiftedLienardField k F (x, y)).2 = -(F (x, y) - k) * y - x` for
the vertical component of `shiftedLienardField k F`. -/
theorem shiftedLienardField_snd_eq_neg_sub_mul (k : ℝ) (F : ℝ × ℝ → ℝ) (x y : ℝ) :
    (shiftedLienardField k F (x, y)).2 = -(F (x, y) - k) * y - x := by
  rw [shiftedLienardField_apply]
  ring

/-- **Planar first-order equivalence for the shifted Liénard system**: a planar curve
`t ↦ (x t, y t)` solves `(x, y)' = shiftedLienardField k F (x, y)` on `ℝ` if and only if
`x' = y` everywhere on `ℝ` and `x` satisfies `IsLienardSecondOrderSol (fun p ↦ F p - k) id x`. -/
theorem shiftedLienard_planar_iff_secondOrder (k : ℝ) (F : ℝ × ℝ → ℝ) (x y : ℝ → ℝ) :
    (∀ t, HasDerivAt (fun s ↦ (x s, y s)) (shiftedLienardField k F (x t, y t)) t) ↔
      (∀ t, HasDerivAt x (y t) t) ∧ IsLienardSecondOrderSol (fun p ↦ F p - k) id x := by
  rw [shiftedLienardField_def]
  exact lienard_planar_iff_secondOrder (fun p ↦ F p - k) x y

/-- When `F (0, 0) = 0`, satisfaction of the six-condition Burton–Graef limit-cycle criterion by
the shifted damping `p ↦ F p - k` forces `0 < k` via the negative origin-damping condition. -/
theorem pos_of_isBurtonGraefLienard_shifted {k : ℝ} {F : ℝ × ℝ → ℝ} (hF0 : F (0, 0) = 0)
    (hBG : IsBurtonGraefLienard (fun p ↦ F p - k) id) : 0 < k := by
  have hneg : F (0, 0) - k < 0 := hBG.damping_zero_neg
  linarith

/-- For canonical quadratic nonlinear damping `F(x, y) = k * x ^ 2` (which satisfies
`F (0, 0) = 0`), the shifted Liénard damping `p ↦ k * p.1 ^ 2 - k` with restoring force `id`
satisfies all six Burton–Graef limit-cycle conditions if and only if `0 < k`. -/
theorem isBurtonGraefLienard_shifted_quad_iff {k : ℝ} :
    IsBurtonGraefLienard (fun p ↦ k * p.1 ^ 2 - k) id ↔ 0 < k := by
  have heq : (fun p : ℝ × ℝ ↦ k * p.1 ^ 2 - k) = vanDerPolDamping k := by
    funext p
    rw [vanDerPolDamping_apply]
    ring
  rw [heq]
  exact isBurtonGraefLienard_vanDerPol_iff

/-- **Center vs. limit-cycle origin dichotomy for `shiftedLienardField`**: for `F : ℝ × ℝ → ℝ`
that is `C¹` at `(0, 0)` with `F (0, 0) = 0`,
1. in the conservative limit `k = 0` and `F = 0`, `shiftedLienardField 0 (fun _ ↦ 0)` conserves
   `x^2 + y^2` along every global trajectory, foliates `ℝ × ℝ` by `2π`-periodic harmonic integral
   curves `harmonicCenterOrbit p₀`, has purely imaginary linearization eigenvalues (`μ.re = 0`), and
   is Lyapunov stable at `(0, 0)`;
2. for every `0 < k`, the total origin damping `(fun p ↦ F p - k) (0, 0) = -k < 0` is strictly
   negative, every complex eigenvalue of `lienardLinearMatrix k` has strictly positive real part,
   and `(0, 0)` is Lyapunov unstable for `shiftedLienardField k F`. -/
theorem shiftedLienard_center_vs_limitCycle_criterion {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 1 F (0, 0)) (hF0 : F (0, 0) = 0) :
    ((∀ u : ℝ → ℝ × ℝ,
        (∀ t, HasDerivAt u (shiftedLienardField 0 (fun _ ↦ 0) (u t)) t) →
        ∀ t, (u t).1 ^ 2 + (u t).2 ^ 2 = (u 0).1 ^ 2 + (u 0).2 ^ 2) ∧
      (∀ p₀ : ℝ × ℝ,
        harmonicCenterOrbit p₀ 0 = p₀ ∧
        Function.Periodic (harmonicCenterOrbit p₀) (2 * Real.pi) ∧
        IsIntegralCurve (harmonicCenterOrbit p₀)
          (fun _ ↦ shiftedLienardField 0 (fun _ ↦ 0))) ∧
      (∀ μ : ℂ, ((lienardLinearMatrix 0).map Complex.ofReal).charpoly.eval μ = 0 →
        μ.re = 0) ∧
      ODE.IsLyapunovStable (shiftedLienardField 0 (fun _ ↦ 0)) (0, 0)) ∧
    (∀ {k : ℝ}, 0 < k →
      (fun p ↦ F p - k) (0, 0) = -k ∧
      (fun p ↦ F p - k) (0, 0) < 0 ∧
      (∀ μ : ℂ, ((lienardLinearMatrix k).map Complex.ofReal).charpoly.eval μ = 0 →
        0 < μ.re) ∧
      ¬ ODE.IsLyapunovStable (shiftedLienardField k F) (0, 0)) :=
  ⟨⟨fun _ hu ↦ sum_sq_eq_of_hasDerivAt_shiftedLienardField_zero hu,
    fun p₀ ↦ ⟨harmonicCenterOrbit_zero p₀, periodic_harmonicCenterOrbit p₀,
      isIntegralCurve_harmonicCenterOrbit p₀⟩,
    fun _ hμ ↦ re_eq_zero_of_charpoly_lienardLinearMatrix_zero hμ,
    isLyapunovStable_shiftedLienardField_zero⟩,
   fun {k} hk ↦ ⟨by simp [hF0],
    shiftedLienard_damping_zero_neg hF0 hk,
    forall_re_pos_charpoly_lienardLinearMatrix.mpr hk,
    not_isLyapunovStable_shiftedLienardField_of_contDiffAt hk hF0 hF⟩⟩

end PlanarLienardAndDichotomy

/-! ### 2. Coupled 3-D Liénard System and Invariance Residual -/

section CoupledLienardAndResidual

/-- Three-dimensional coupled Liénard vector field on `(ℝ × ℝ) × ℝ`, coupling the planar Liénard
dynamics with nonlinear damping `-F(x, y) * y` and couplings `f₁, f₂` to a scalar stable third
direction with linear rate `-lam` and nonlinear coupling `f₃`. -/
def coupledLienardField (k lam : ℝ) (F : ℝ × ℝ → ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) :
    (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
  coupledVectorField (lienardLinearCLM k) (stableScalarCLM lam)
    (fun z ↦ (f₁ z, f₂ z - F z.1 * z.1.2)) f₃

theorem coupledLienardField_def (k lam : ℝ) (F : ℝ × ℝ → ℝ) (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) :
    coupledLienardField k lam F f₁ f₂ f₃ =
      coupledVectorField (lienardLinearCLM k) (stableScalarCLM lam)
        (fun z ↦ (f₁ z, f₂ z - F z.1 * z.1.2)) f₃ := rfl

@[simp, grind =]
theorem coupledLienardField_apply (k lam : ℝ) (F : ℝ × ℝ → ℝ)
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
    coupledLienardField k lam F f₁ f₂ f₃ z =
      ((z.1.2 + f₁ z, -z.1.1 + k * z.1.2 + f₂ z - F z.1 * z.1.2), -lam * z.2 + f₃ z) := by
  rw [coupledLienardField_def, coupledVectorField_apply, lienardLinearCLM_apply,
    stableScalarCLM_apply]
  ext <;> [simp; (simp; ring); rfl]

/-- Uncoupled planar-direction specialization (`f₁ = 0, f₂ = 0`) of `coupledLienardField`, giving
components `((y, k * y - x - F (x, y) * y), -lam * z + f₃ ((x, y), z))`. -/
theorem coupledLienardField_zero_couplings_apply (k lam : ℝ) (F : ℝ × ℝ → ℝ)
    (f₃ : (ℝ × ℝ) × ℝ → ℝ) (x y z : ℝ) :
    coupledLienardField k lam F 0 0 f₃ ((x, y), z) =
      ((y, k * y - x - F (x, y) * y), -lam * z + f₃ ((x, y), z)) := by
  rw [coupledLienardField_apply]
  ext <;> [simp; (simp; ring); rfl]

/-- When `f₁ = 0` and `f₂ = 0`, the planar component of `coupledLienardField` coincides with
`shiftedLienardField k F`. -/
theorem coupledLienardField_zero_couplings_eq_shiftedLienardField (k lam : ℝ) (F : ℝ × ℝ → ℝ)
    (f₃ : (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × ℝ) (z : ℝ) :
    coupledLienardField k lam F 0 0 f₃ (p, z) =
      (shiftedLienardField k F p, -lam * z + f₃ (p, z)) := by
  rw [coupledLienardField_apply, shiftedLienardField_apply]
  ext <;> [simp; (simp; ring); rfl]

/-- Block-diagonal `3 × 3` linear matrix `[[0, 1, 0], [-1, k, 0], [0, 0, -lam]]` of the coupled
three-dimensional Liénard system. -/
def coupledLienardMatrix (k lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => -1
    | ⟨1, _⟩, ⟨1, _⟩ => k
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨2, _⟩ => -lam

theorem coupledLienardMatrix_def (k lam : ℝ) :
    coupledLienardMatrix k lam =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 0
        | ⟨0, _⟩, ⟨1, _⟩ => 1
        | ⟨0, _⟩, ⟨2, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => -1
        | ⟨1, _⟩, ⟨1, _⟩ => k
        | ⟨1, _⟩, ⟨2, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ => 0
        | ⟨2, _⟩, ⟨1, _⟩ => 0
        | ⟨2, _⟩, ⟨2, _⟩ => -lam := rfl

@[simp, grind =]
theorem coupledLienardMatrix_zero_zero (k lam : ℝ) : coupledLienardMatrix k lam 0 0 = 0 := rfl

@[simp, grind =]
theorem coupledLienardMatrix_zero_one (k lam : ℝ) : coupledLienardMatrix k lam 0 1 = 1 := rfl

@[simp, grind =]
theorem coupledLienardMatrix_zero_two (k lam : ℝ) : coupledLienardMatrix k lam 0 2 = 0 := rfl

@[simp, grind =]
theorem coupledLienardMatrix_one_zero (k lam : ℝ) : coupledLienardMatrix k lam 1 0 = -1 := rfl

@[simp, grind =]
theorem coupledLienardMatrix_one_one (k lam : ℝ) : coupledLienardMatrix k lam 1 1 = k := rfl

@[simp, grind =]
theorem coupledLienardMatrix_one_two (k lam : ℝ) : coupledLienardMatrix k lam 1 2 = 0 := rfl

@[simp, grind =]
theorem coupledLienardMatrix_two_zero (k lam : ℝ) : coupledLienardMatrix k lam 2 0 = 0 := rfl

@[simp, grind =]
theorem coupledLienardMatrix_two_one (k lam : ℝ) : coupledLienardMatrix k lam 2 1 = 0 := rfl

@[simp, grind =]
theorem coupledLienardMatrix_two_two (k lam : ℝ) : coupledLienardMatrix k lam 2 2 = -lam := rfl

/-- **Matrix-vector decomposition of `coupledLienardField`**: in three-dimensional column
coordinates `![x, y, z]`, `coupledLienardField` decomposes into `coupledLienardMatrix k lam` acting
on `![x, y, z]` plus the nonlinear coupling vector `![f₁ z, f₂ z - F z.1 * z.1.2, f₃ z]`. -/
theorem coupledLienardField_eq_mulVec_add (k lam : ℝ) (F : ℝ × ℝ → ℝ)
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
    ![(coupledLienardField k lam F f₁ f₂ f₃ z).1.1,
      (coupledLienardField k lam F f₁ f₂ f₃ z).1.2,
      (coupledLienardField k lam F f₁ f₂ f₃ z).2] =
      (coupledLienardMatrix k lam).mulVec ![z.1.1, z.1.2, z.2] +
        ![f₁ z, f₂ z - F z.1 * z.1.2, f₃ z] := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, coupledLienardField_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply,
      coupledLienardMatrix_zero_zero, coupledLienardMatrix_zero_one, coupledLienardMatrix_zero_two,
      coupledLienardMatrix_one_zero, coupledLienardMatrix_one_one, coupledLienardMatrix_one_two,
      coupledLienardMatrix_two_zero, coupledLienardMatrix_two_one, coupledLienardMatrix_two_two] <;>
    ring

/-- **Block-diagonal spectral splitting of `coupledLienardMatrix`**: the complex characteristic
roots of `coupledLienardMatrix k lam` are the planar characteristic roots of `lienardLinearMatrix k`
together with the stable-direction eigenvalue `-lam`. -/
theorem charpoly_coupledLienardMatrix_eval_eq_zero_iff {k lam : ℝ} {μ : ℂ} :
    ((coupledLienardMatrix k lam).map Complex.ofReal).charpoly.eval μ = 0 ↔
      ((lienardLinearMatrix k).map Complex.ofReal).charpoly.eval μ = 0 ∨
        μ = (-lam : ℝ) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, ODE.isPlanarCharRoot_iff_charpoly,
    ODE.isPlanarCharRoot_iff]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    Matrix.map_apply, Polynomial.eval_X, Polynomial.eval_C, sub_zero, zero_sub,
    coupledLienardMatrix_zero_zero, coupledLienardMatrix_zero_one, coupledLienardMatrix_zero_two,
    coupledLienardMatrix_one_zero, coupledLienardMatrix_one_one, coupledLienardMatrix_one_two,
    coupledLienardMatrix_two_zero, coupledLienardMatrix_two_one, coupledLienardMatrix_two_two,
    lienardLinearMatrix_zero_zero, lienardLinearMatrix_zero_one, lienardLinearMatrix_one_zero,
    lienardLinearMatrix_one_one, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, neg_zero]
  have hfac :
      μ * (μ - (k : ℂ)) * (μ - -(lam : ℂ)) - μ * 0 * 0 -
        -(1 : ℂ) * -(-(1 : ℂ)) * (μ - -(lam : ℂ)) + -(1 : ℂ) * 0 * 0 +
        0 * -(-(1 : ℂ)) * 0 - 0 * (μ - (k : ℂ)) * 0 =
      (μ ^ 2 - (0 + (k : ℂ)) * μ + (0 * (k : ℂ) - 1 * (-1))) * (μ + (lam : ℂ)) := by ring
  rw [hfac, mul_eq_zero]
  exact or_congr_right add_eq_zero_iff_eq_neg

/-- **Origin linearization of `coupledLienardField`**: when `F (0, 0) = 0`, `F` is continuous at
`(0, 0)`, and `f₁, f₂, f₃` have zero Fréchet derivative at `0`, the Fréchet derivative of
`coupledLienardField k lam F f₁ f₂ f₃` at `0` is
`(lienardLinearCLM k).prodMap (stableScalarCLM lam)`. -/
theorem hasFDerivAt_coupledLienardField_zero (k lam : ℝ) {F : ℝ × ℝ → ℝ}
    {f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ} (hF0 : F (0, 0) = 0) (hFc : ContinuousAt F (0, 0))
    (hf₁ : HasFDerivAt f₁ (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) 0)
    (hf₂ : HasFDerivAt f₂ (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) 0)
    (hf₃ : HasFDerivAt f₃ (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) 0) :
    HasFDerivAt (coupledLienardField k lam F f₁ f₂ f₃)
      ((lienardLinearCLM k).prodMap (stableScalarCLM lam)) 0 := by
  have hdamp : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ ↦ F z.1 * z.1.2)
      (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    have hFc0 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦ F z.1) 0 :=
      (show ContinuousAt F (0 : (ℝ × ℝ) × ℝ).1 by rwa [Prod.fst_zero, ← Prod.mk_zero_zero]).comp
        continuous_fst.continuousAt
    filter_upwards [Metric.tendsto_nhds.mp hFc0 c hc] with z hz
    have hFz : |F z.1| ≤ c := by
      simpa only [Real.dist_eq, Prod.fst_zero, ← Prod.mk_zero_zero, hF0, sub_zero] using hz.le
    have hy1 : |z.1.2| ≤ ‖z.1‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z.1
    have hy : |z.1.2| ≤ ‖z‖ := hy1.trans (norm_fst_le z)
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, zero_apply,
      Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hFz hy (abs_nonneg _) hc.le
  have hfc : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ ↦ (f₁ z, f₂ z - F z.1 * z.1.2))
      (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    have hsub : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ ↦ f₂ z - F z.1 * z.1.2)
        (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) 0 := by simpa only [sub_zero] using hf₂.fun_sub hdamp
    have hzero_prod : (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).prod (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) = 0 :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    exact hzero_prod ▸ hf₁.prodMk hsub
  rw [coupledLienardField_def]
  exact hasFDerivAt_coupledVectorField_zero (lienardLinearCLM k) (stableScalarCLM lam) hfc hf₃

/-- Graph-tangency invariance residual
`\dot{z} - (\partial h / \partial x) \dot{x} - (\partial h / \partial y) \dot{y}` of
`coupledLienardField` along the homogeneous planar quadratic graph
`z = quadraticForm2D a₀ a₁ a₂ p`. -/
def lienardInvarianceResidual (k lam : ℝ) (F : ℝ × ℝ → ℝ)
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -invarianceDefect (lienardLinearCLM k) (stableScalarCLM lam)
    (fun z ↦ (f₁ z, f₂ z - F z.1 * z.1.2)) f₃
    (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p

theorem lienardInvarianceResidual_def (k lam : ℝ) (F : ℝ × ℝ → ℝ)
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    lienardInvarianceResidual k lam F f₁ f₂ f₃ a₀ a₁ a₂ p =
      -invarianceDefect (lienardLinearCLM k) (stableScalarCLM lam)
        (fun z ↦ (f₁ z, f₂ z - F z.1 * z.1.2)) f₃
        (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p := rfl

/-- Explicit coordinate expansion of `lienardInvarianceResidual` along
`h = quadraticForm2D a₀ a₁ a₂` with nonlinear Liénard damping `-F p * p.2`. -/
@[simp, grind =]
theorem lienardInvarianceResidual_apply (k lam : ℝ) (F : ℝ × ℝ → ℝ)
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    lienardInvarianceResidual k lam F f₁ f₂ f₃ a₀ a₁ a₂ p =
      -lam * quadraticForm2D a₀ a₁ a₂ p + f₃ (p, quadraticForm2D a₀ a₁ a₂ p) -
        (2 * a₀ * p.1 + a₁ * p.2) * (p.2 + f₁ (p, quadraticForm2D a₀ a₁ a₂ p)) -
        (2 * a₂ * p.2 + a₁ * p.1) *
          (-p.1 + k * p.2 - F p * p.2 + f₂ (p, quadraticForm2D a₀ a₁ a₂ p)) := by
  rw [lienardInvarianceResidual_def, invarianceDefect_apply]
  simp only [lienardLinearCLM_apply, stableScalarCLM_apply, quadraticForm2DFDeriv_apply,
    Prod.fst_add, Prod.snd_add]
  ring

/-- **Time-derivative chain rule for `z - h(x, y)`**: along any differentiable curve
`t ↦ (x t, y t, z t)`, the vertical graph defect `z - quadraticForm2D a₀ a₁ a₂ (x, y)` has
derivative `z' - (2 * a₀ * x + a₁ * y) * x' - (2 * a₂ * y + a₁ * x) * y'`. -/
theorem hasDerivAt_sub_quadraticForm2D (a₀ a₁ a₂ : ℝ) {x y z : ℝ → ℝ} {x' y' z' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ z s - quadraticForm2D a₀ a₁ a₂ (x s, y s))
      (z' - (2 * a₀ * x t + a₁ * y t) * x' - (2 * a₂ * y t + a₁ * x t) * y') t := by
  have hq :=
    (hasFDerivAt_quadraticForm2D a₀ a₁ a₂ (x t, y t)).comp_hasDerivAt t (hx.prodMk hy)
  exact (hz.fun_sub hq).congr_deriv (by rw [quadraticForm2DFDeriv_apply]; ring)

/-- **Pointwise tangency necessity**: any trajectory `u` of `coupledLienardField` remaining locally
in `centerGraph (quadraticForm2D a₀ a₁ a₂)` near `t₀` satisfies `lienardInvarianceResidual = 0` at
`(u t₀).1`. -/
theorem lienardInvarianceResidual_eq_zero_of_hasDerivAt_mem_centerGraph
    {k lam : ℝ} {F : ℝ × ℝ → ℝ} {f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ} {a₀ a₁ a₂ t₀ : ℝ}
    {u : ℝ → (ℝ × ℝ) × ℝ}
    (hu : HasDerivAt u (coupledLienardField k lam F f₁ f₂ f₃ (u t₀)) t₀)
    (hgraph : ∀ᶠ t in 𝓝 t₀, u t ∈ centerGraph (quadraticForm2D a₀ a₁ a₂)) :
    lienardInvarianceResidual k lam F f₁ f₂ f₃ a₀ a₁ a₂ (u t₀).1 = 0 := by
  rw [coupledLienardField_def] at hu
  rw [lienardInvarianceResidual_def, neg_eq_zero]
  exact invarianceDefect_eq_zero_of_hasDerivAt_mem_centerGraph hu hgraph
    (hasFDerivAt_quadraticForm2D a₀ a₁ a₂ (u t₀).1)

/-- Specialization of `lienardInvarianceResidual` at zero planar nonlinear damping `F = 0`. -/
theorem lienardInvarianceResidual_zero_damping (k lam : ℝ)
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    lienardInvarianceResidual k lam (fun _ ↦ 0) f₁ f₂ f₃ a₀ a₁ a₂ p =
      -lam * quadraticForm2D a₀ a₁ a₂ p + f₃ (p, quadraticForm2D a₀ a₁ a₂ p) -
        (2 * a₀ * p.1 + a₁ * p.2) * (p.2 + f₁ (p, quadraticForm2D a₀ a₁ a₂ p)) -
        (2 * a₂ * p.2 + a₁ * p.1) *
          (-p.1 + k * p.2 + f₂ (p, quadraticForm2D a₀ a₁ a₂ p)) := by
  rw [lienardInvarianceResidual_apply]
  ring

/-- Substitution of trivariate quadratic couplings `quadraticCoupling3D` into the `F = 0`
invariance residual along `z = quadraticForm2D a₀ a₁ a₂ (x, y)`. -/
theorem lienardInvarianceResidual_zero_damping_quadraticCoupling3D (k lam : ℝ)
    (c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂ x y : ℝ) :
    lienardInvarianceResidual k lam (fun _ ↦ 0)
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
        (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
        (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅) a₀ a₁ a₂ (x, y) =
      let z := quadraticForm2D a₀ a₁ a₂ (x, y);
      -lam * z +
        (e₀ * x ^ 2 + e₁ * y ^ 2 + e₂ * z ^ 2 + e₃ * x * y + e₄ * y * z + e₅ * z * x) -
        (2 * a₀ * x + a₁ * y) *
          (y + c₀ * x ^ 2 + c₁ * y ^ 2 + c₂ * z ^ 2 + c₃ * x * y + c₄ * y * z + c₅ * z * x) -
        (2 * a₂ * y + a₁ * x) *
          (-x + k * y + d₀ * x ^ 2 + d₁ * y ^ 2 + d₂ * z ^ 2 + d₃ * x * y +
            d₄ * y * z + d₅ * z * x) := by
  dsimp only
  rw [lienardInvarianceResidual_zero_damping]
  simp only [quadraticCoupling3D_apply]
  ring

/-- Fully expanded bivariate polynomial invariance residual in `(x, y)` obtained by substituting
`z = a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2` throughout the `F = 0` quadratic-coupling residual. -/
theorem lienardInvarianceResidual_zero_damping_quadraticCoupling3D_expanded (k lam : ℝ)
    (c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂ x y : ℝ) :
    lienardInvarianceResidual k lam (fun _ ↦ 0)
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
        (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
        (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅) a₀ a₁ a₂ (x, y) =
      -lam * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2) +
        (e₀ * x ^ 2 + e₁ * y ^ 2 + e₂ * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2) ^ 2 +
          e₃ * x * y + e₄ * y * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2) +
          e₅ * x * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2)) -
        (2 * a₀ * x + a₁ * y) *
          (y + c₀ * x ^ 2 + c₁ * y ^ 2 + c₂ * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2) ^ 2 +
            c₃ * x * y + c₄ * y * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2) +
            c₅ * x * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2)) -
        (2 * a₂ * y + a₁ * x) *
          (-x + k * y + d₀ * x ^ 2 + d₁ * y ^ 2 +
            d₂ * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2) ^ 2 + d₃ * x * y +
            d₄ * y * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2) +
            d₅ * x * (a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2)) := by
  rw [lienardInvarianceResidual_zero_damping_quadraticCoupling3D]
  dsimp only
  rw [quadraticForm2D_apply]
  ring

/-- **Cubic-order insensitivity of `lienardInvarianceResidual` to differentiable origin-vanishing
damping**: whenever `F (0, 0) = 0` and `F` is differentiable at `(0, 0)`, dropping `F` from
`lienardInvarianceResidual` changes the residual by at most `O(‖p‖ ^ 3)` near the origin. -/
theorem lienardInvarianceResidual_sub_zero_damping_isBigO_cube (k lam : ℝ) {F : ℝ × ℝ → ℝ}
    (hF0 : F (0, 0) = 0) (hFd : DifferentiableAt ℝ F (0, 0))
    (f₁ f₂ f₃ : (ℝ × ℝ) × ℝ → ℝ) (a₀ a₁ a₂ : ℝ) :
    (fun p ↦ lienardInvarianceResidual k lam F f₁ f₂ f₃ a₀ a₁ a₂ p -
      lienardInvarianceResidual k lam (fun _ ↦ 0) f₁ f₂ f₃ a₀ a₁ a₂ p) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp (isBigO_norm_of_differentiableAt_zero hF0 hFd)
  refine IsBigO.of_bound ((2 * |a₂| + |a₁|) * C) ?_
  filter_upwards [hbound] with p hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg p)] at hp
  have hx : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  have hlin : |2 * a₂ * p.2 + a₁ * p.1| ≤ (2 * |a₂| + |a₁|) * ‖p‖ := by
    calc
      |2 * a₂ * p.2 + a₁ * p.1| ≤ |2 * a₂ * p.2| + |a₁ * p.1| := abs_add_le _ _
      _ = 2 * |a₂| * |p.2| + |a₁| * |p.1| := by
          rw [mul_assoc 2 a₂ p.2, abs_mul 2, abs_of_pos zero_lt_two, abs_mul a₂, abs_mul a₁,
            mul_assoc]
      _ ≤ (2 * |a₂| + |a₁|) * ‖p‖ := by nlinarith [abs_nonneg a₁, abs_nonneg a₂]
  have hdamp : |F p * p.2| ≤ C * ‖p‖ ^ 2 := by
    rw [abs_mul, sq, ← mul_assoc]
    exact mul_le_mul hp hy (abs_nonneg _) (mul_nonneg hC.le (norm_nonneg p))
  have hdiff : lienardInvarianceResidual k lam F f₁ f₂ f₃ a₀ a₁ a₂ p -
      lienardInvarianceResidual k lam (fun _ ↦ 0) f₁ f₂ f₃ a₀ a₁ a₂ p =
      (2 * a₂ * p.2 + a₁ * p.1) * (F p * p.2) := by
    rw [lienardInvarianceResidual_apply, lienardInvarianceResidual_apply]
    ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg p) 3)]
  calc
    |2 * a₂ * p.2 + a₁ * p.1| * |F p * p.2|
        ≤ ((2 * |a₂| + |a₁|) * ‖p‖) * (C * ‖p‖ ^ 2) :=
        mul_le_mul hlin hdamp (abs_nonneg _) (by positivity)
    _ = (2 * |a₂| + |a₁|) * C * ‖p‖ ^ 3 := by ring

end CoupledLienardAndResidual

/-! ### 3. Quadratic Manifold Jet System and Closed-Form Solution -/

section QuadraticManifoldSolution

private lemma lienardLinearCLM_eq_planarProdCLM (k : ℝ) :
    lienardLinearCLM k = planarProdCLM 0 1 (-1) k :=
  ContinuousLinearMap.ext fun p ↦ by simp

/-- **Cubic-order tangency characterization**: for any `k lam : ℝ`, `F` differentiable at `(0, 0)`
with `F (0, 0) = 0`, and trivariate quadratic couplings `f₁, f₂, f₃`, the invariance residual
`lienardInvarianceResidual` is `O(‖p‖ ^ 3)` near `0` if and only if `(a₀, a₁, a₂)` solves the
`3 × 3` algebraic jet system `-lam * a₀ + e₀ + a₁ = 0`, `-lam * a₂ + e₁ - a₁ - 2 * a₂ * k = 0`, and
`-lam * a₁ + e₃ - 2 * a₀ + 2 * a₂ - a₁ * k = 0`. -/
theorem lienardInvarianceResidual_isBigO_cube_iff (k lam : ℝ) {F : ℝ × ℝ → ℝ}
    (hF0 : F (0, 0) = 0) (hFd : DifferentiableAt ℝ F (0, 0))
    (c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂ : ℝ) :
    lienardInvarianceResidual k lam F
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
        (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
        (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅) a₀ a₁ a₂ =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ↔
      (-lam * a₀ + e₀ + a₁ = 0 ∧
        -lam * a₂ + e₁ - a₁ - 2 * a₂ * k = 0 ∧
        -lam * a₁ + e₃ - 2 * a₀ + 2 * a₂ - a₁ * k = 0) := by
  have hfc_quad :
      (fun p : ℝ × ℝ ↦
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ (p, quadraticForm2D a₀ a₁ a₂ p),
          quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅ (p, quadraticForm2D a₀ a₁ a₂ p))) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) :=
    (isBigO_quadraticCoupling3D_comp_graph_sq c₀ c₁ c₂ c₃ c₄ c₅ a₀ a₁ a₂).prod_left
      (isBigO_quadraticCoupling3D_comp_graph_sq d₀ d₁ d₂ d₃ d₄ d₅ a₀ a₁ a₂)
  have hdamp :
      (fun p : ℝ × ℝ ↦ ((0 : ℝ), -F p * p.2)) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) :=
    isBigO_lienardNonlinearDamping_sq (isBigO_norm_of_differentiableAt_zero hF0 hFd)
  have hfc :
      (fun p : ℝ × ℝ ↦
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ (p, quadraticForm2D a₀ a₁ a₂ p),
          quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅ (p, quadraticForm2D a₀ a₁ a₂ p) -
            F p * p.2)) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) :=
    (hfc_quad.add hdamp).congr' (Eventually.of_forall fun p ↦ by
      ext <;> [simp; (simp; ring)]) EventuallyEq.rfl
  have hfh := quadraticCoupling3D_sub_xy_isBigO_cube e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂
  have hneg :
      lienardInvarianceResidual k lam F
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
        (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
        (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅) a₀ a₁ a₂ =
      fun p ↦ -invarianceDefect (planarProdCLM 0 1 (-1) k) (stableScalarCLM lam)
        (fun z ↦ (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ z,
          quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅ z - F z.1 * z.1.2))
        (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅)
        (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p := by
    funext p
    rw [← lienardLinearCLM_eq_planarProdCLM, lienardInvarianceResidual_def]
  rw [hneg, isBigO_neg_left, invarianceDefect_isBigO_cube_iff 0 1 (-1) k lam hfc hfh]
  simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Rational denominator `lam ^ 2 + 2 + 2 * lam / (lam + 2 * k) + lam * k` of the closed-form
quadratic manifold coefficients for the coupled Liénard system. -/
noncomputable def lienardManifoldDenom (k lam : ℝ) : ℝ :=
  lam ^ 2 + 2 + 2 * lam / (lam + 2 * k) + lam * k

theorem lienardManifoldDenom_def (k lam : ℝ) :
    lienardManifoldDenom k lam = lam ^ 2 + 2 + 2 * lam / (lam + 2 * k) + lam * k := rfl

/-- Closed-form `x ^ 2` coefficient `a₀` of the coupled Liénard quadratic invariant manifold. -/
noncomputable def lienardCoeffA0 (k lam e₀ e₁ e₃ : ℝ) : ℝ :=
  (lam * e₀ + e₃ + 2 * (e₀ + e₁) / (lam + 2 * k) + e₀ * k) / lienardManifoldDenom k lam

theorem lienardCoeffA0_def (k lam e₀ e₁ e₃ : ℝ) :
    lienardCoeffA0 k lam e₀ e₁ e₃ =
      (lam * e₀ + e₃ + 2 * (e₀ + e₁) / (lam + 2 * k) + e₀ * k) / lienardManifoldDenom k lam :=
  rfl

/-- Closed-form `x * y` coefficient `a₁` of the coupled Liénard quadratic invariant manifold. -/
noncomputable def lienardCoeffA1 (k lam e₀ e₁ e₃ : ℝ) : ℝ :=
  (lam * e₃ + 2 * lam * e₁ / (lam + 2 * k) - 2 * e₀) / lienardManifoldDenom k lam

theorem lienardCoeffA1_def (k lam e₀ e₁ e₃ : ℝ) :
    lienardCoeffA1 k lam e₀ e₁ e₃ =
      (lam * e₃ + 2 * lam * e₁ / (lam + 2 * k) - 2 * e₀) / lienardManifoldDenom k lam := rfl

/-- Closed-form `y ^ 2` coefficient `a₂` of the coupled Liénard quadratic invariant manifold. -/
noncomputable def lienardCoeffA2 (k lam e₀ e₁ e₃ : ℝ) : ℝ :=
  (lam ^ 2 * e₁ + 2 * (e₀ + e₁) + lam * k * e₁ - lam * e₃) /
    ((lam + 2 * k) * lienardManifoldDenom k lam)

theorem lienardCoeffA2_def (k lam e₀ e₁ e₃ : ℝ) :
    lienardCoeffA2 k lam e₀ e₁ e₃ =
      (lam ^ 2 * e₁ + 2 * (e₀ + e₁) + lam * k * e₁ - lam * e₃) /
        ((lam + 2 * k) * lienardManifoldDenom k lam) := rfl

/-- Strict positivity of `lam + 2 * k` when `0 < lam` and `0 ≤ k`. -/
theorem lam_add_two_mul_pos {k lam : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) :
    0 < lam + 2 * k := by linarith

/-- Strict positivity of `lienardManifoldDenom k lam` when `0 < lam` and `0 ≤ k`. -/
theorem lienardManifoldDenom_pos {k lam : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) :
    0 < lienardManifoldDenom k lam := by
  have hden : 0 < lam + 2 * k := lam_add_two_mul_pos hlam hk
  rw [lienardManifoldDenom_def]
  positivity

/-- Clearing `lam + 2 * k` from `lienardManifoldDenom k lam` recovers the cubic Sylvester
polynomial `(lam + k) * (lam ^ 2 + 2 * k * lam + 4)` whenever `lam + 2 * k ≠ 0`. -/
theorem mul_lienardManifoldDenom_of_ne_zero {k lam : ℝ} (h : lam + 2 * k ≠ 0) :
    (lam + 2 * k) * lienardManifoldDenom k lam =
      (lam + k) * (lam ^ 2 + 2 * k * lam + 4) := by
  rw [lienardManifoldDenom_def]
  field_simp [h]
  ring

/-- Polynomial factorization `(lam + 2 * k) * lienardManifoldDenom k lam =
(lam + k) * (lam ^ 2 + 2 * k * lam + 4)` in the standing regime `0 < lam` and `0 ≤ k`, matching
`quadSylvesterDet 0 1 (-1) k lam`. -/
theorem mul_lienardManifoldDenom {k lam : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) :
    (lam + 2 * k) * lienardManifoldDenom k lam =
      (lam + k) * (lam ^ 2 + 2 * k * lam + 4) :=
  mul_lienardManifoldDenom_of_ne_zero (lam_add_two_mul_pos hlam hk).ne'

/-- **Unique solution characterization for the coupled Liénard quadratic jet system**: for
`0 < lam` and `0 ≤ k`, a triple `(a₀, a₁, a₂)` satisfies the `3 × 3` algebraic jet system if and
only if it equals `(lienardCoeffA0 k lam e₀ e₁ e₃, lienardCoeffA1 k lam e₀ e₁ e₃,
lienardCoeffA2 k lam e₀ e₁ e₃)`. -/
theorem lienardJet_eq_iff_coeffs {k lam : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (e₀ e₁ e₃ a₀ a₁ a₂ : ℝ) :
    (-lam * a₀ + e₀ + a₁ = 0 ∧
      -lam * a₂ + e₁ - a₁ - 2 * a₂ * k = 0 ∧
      -lam * a₁ + e₃ - 2 * a₀ + 2 * a₂ - a₁ * k = 0) ↔
    (a₀ = lienardCoeffA0 k lam e₀ e₁ e₃ ∧
      a₁ = lienardCoeffA1 k lam e₀ e₁ e₃ ∧
      a₂ = lienardCoeffA2 k lam e₀ e₁ e₃) := by
  set s : ℝ := lam + 2 * k with hs_def
  set D : ℝ := lienardManifoldDenom k lam with hD_def
  have hs_pos : 0 < s := lam_add_two_mul_pos hlam hk
  have hD_pos : 0 < D := lienardManifoldDenom_pos hlam hk
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hsD_ne : s * D ≠ 0 := mul_ne_zero hs_ne hD_ne
  have hsD_eq : s * D = (lam + k) * (lam ^ 2 + 2 * k * lam + 4) :=
    mul_lienardManifoldDenom hlam hk
  have hA0 : lienardCoeffA0 k lam e₀ e₁ e₃ =
      ((lam * s + k * s + 2) * e₀ + 2 * e₁ + s * e₃) / (s * D) := by
    rw [lienardCoeffA0_def, ← hs_def, ← hD_def]
    field_simp [hs_ne, hD_ne]
    ring
  have hA1 : lienardCoeffA1 k lam e₀ e₁ e₃ =
      (-2 * s * e₀ + 2 * lam * e₁ + lam * s * e₃) / (s * D) := by
    rw [lienardCoeffA1_def, ← hs_def, ← hD_def]
    field_simp [hs_ne, hD_ne]
    ring
  have hA2 : lienardCoeffA2 k lam e₀ e₁ e₃ =
      (2 * e₀ + (lam ^ 2 + lam * k + 2) * e₁ - lam * e₃) / (s * D) := by
    rw [lienardCoeffA2_def, ← hs_def, ← hD_def]
    field_simp [hsD_ne]
    ring
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hA0, eq_div_iff hsD_ne, hsD_eq, hs_def]
      linear_combination -((lam + k) * (lam + 2 * k) + 2) * h₁ - 2 * h₂ - (lam + 2 * k) * h₃
    · rw [hA1, eq_div_iff hsD_ne, hsD_eq, hs_def]
      linear_combination 2 * (lam + 2 * k) * h₁ - 2 * lam * h₂ - lam * (lam + 2 * k) * h₃
    · rw [hA2, eq_div_iff hsD_ne, hsD_eq]
      linear_combination -2 * h₁ - (lam * (lam + k) + 2) * h₂ + lam * h₃
  · rintro ⟨rfl, rfl, rfl⟩
    rw [hA0, hA1, hA2]
    have hsD_lin : (lam + 2 * k) * D = (lam + k) * (lam ^ 2 + 2 * k * lam + 4) := by
      rwa [← hs_def]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hsD_ne]; rw [hs_def]; linear_combination e₀ * hsD_lin
    · field_simp [hsD_ne]; rw [hs_def]; linear_combination e₁ * hsD_lin
    · field_simp [hsD_ne]; rw [hs_def]; linear_combination e₃ * hsD_lin

/-- Direct `O(‖p‖ ^ 3)` tangency characterization in terms of the closed-form coefficients
`(lienardCoeffA0, lienardCoeffA1, lienardCoeffA2)` when `0 < lam` and `0 ≤ k`. -/
theorem lienardInvarianceResidual_isBigO_cube_iff_coeffs {k lam : ℝ}
    (hlam : 0 < lam) (hk : 0 ≤ k) {F : ℝ × ℝ → ℝ}
    (hF0 : F (0, 0) = 0) (hFd : DifferentiableAt ℝ F (0, 0))
    (c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂ : ℝ) :
    lienardInvarianceResidual k lam F
        (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
        (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
        (quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅) a₀ a₁ a₂ =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ↔
      (a₀ = lienardCoeffA0 k lam e₀ e₁ e₃ ∧
        a₁ = lienardCoeffA1 k lam e₀ e₁ e₃ ∧
        a₂ = lienardCoeffA2 k lam e₀ e₁ e₃) :=
  (lienardInvarianceResidual_isBigO_cube_iff k lam hF0 hFd
    c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂).trans
    (lienardJet_eq_iff_coeffs hlam hk e₀ e₁ e₃ a₀ a₁ a₂)

/-- Specialization of `lienardCoeffA0` at `e₀ = 0, e₁ = 0, e₃ = 1`. -/
theorem lienardCoeffA0_special (k lam : ℝ) :
    lienardCoeffA0 k lam 0 0 1 = 1 / lienardManifoldDenom k lam := by
  rw [lienardCoeffA0_def]
  simp

/-- Specialization of `lienardCoeffA1` at `e₀ = 0, e₁ = 0, e₃ = 1`. -/
theorem lienardCoeffA1_special (k lam : ℝ) :
    lienardCoeffA1 k lam 0 0 1 = lam / lienardManifoldDenom k lam := by
  rw [lienardCoeffA1_def]
  simp

/-- Specialization of `lienardCoeffA2` at `e₀ = 0, e₁ = 0, e₃ = 1`. -/
theorem lienardCoeffA2_special (k lam : ℝ) :
    lienardCoeffA2 k lam 0 0 1 =
      -lam / ((lam + 2 * k) * lienardManifoldDenom k lam) := by
  rw [lienardCoeffA2_def]
  simp

private lemma intervalIntegral_id_zero_right (b : ℝ) :
    (∫ x in (0 : ℝ)..b, (id x : ℝ)) = b ^ 2 / 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (id x) x := fun x _ ↦
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by rw [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 b)]
  ring

private lemma isBurtonGraefLienard_sq_add_sub_one :
    IsBurtonGraefLienard (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.1) - 1) id := by
  rw [isBurtonGraefLienard_iff]
  have htop : Tendsto (fun b : ℝ ↦ b ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  refine ⟨fun x hx ↦ mul_self_pos.mpr (abs_pos.mp hx),
    by simpa only [intervalIntegral_id_zero_right] using htop,
    by simpa only [intervalIntegral_id_zero_right] using
      (htop.comp tendsto_neg_atBot_atTop).congr fun b ↦ by dsimp; ring,
    by dsimp; norm_num, 2, by norm_num, fun x _ hx ↦ ?_, 2, by norm_num, fun x _ _ ↦ ?_,
    fun _ _ _ ↦ ⟨6, by norm_num, ?_⟩⟩
  · dsimp only
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      nlinarith
    · rw [abs_of_nonpos hx0] at hx
      nlinarith
  · dsimp only
    nlinarith [sq_nonneg (x + 1 / 2)]
  · dsimp only
    have hd : ∀ x ∈ uIcc (2 : ℝ) 6,
        HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3 + u ^ 2 / 2 - u) ((x ^ 2 + x) - 1) x := fun x _ ↦ by
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (x ^ 2) x :=
        ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact ((h3.add h2).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 + x) - 1) volume 2 6 :=
      (((continuous_pow 2).add continuous_id).sub continuous_const).intervalIntegrable 2 6
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num

/-- **Burton–Graef-admissible counterexample to omitting the velocity factor `y` on
`-F(x, y) * y`**: at `k = 1 > 0`, `lam = 1 > 0`, smooth damping `F(x, y) = x ^ 2 + x`, `f₁ = 0`,
`f₂ = 0`, `f₃(x, y, z) = x * y` (`e₀ = 0, e₁ = 0, e₃ = 1`), and
`(a₀, a₁, a₂) = (lienardCoeffA0 1 1 0 0 1, lienardCoeffA1 1 1 0 0 1, lienardCoeffA2 1 1 0 0 1)`,
the shifted damping `p ↦ (p.1 ^ 2 + p.1) - 1` satisfies all six Burton–Graef limit-cycle conditions
with `F(0, 0) = 0`, yet replacing `-F z.1 * z.1.2` by `-F z.1` produces an invariance defect that
fails to be `O(‖p‖ ^ 3)` near `(0, 0)`. -/
theorem not_isBigO_cube_omitted_y_factor_lienard :
    IsBurtonGraefLienard (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.1) - 1) id ∧
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.1) (0, 0) = 0 ∧
      ¬ ((fun p : ℝ × ℝ ↦
          invarianceDefect (lienardLinearCLM 1) (stableScalarCLM 1)
            (fun z : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), -(z.1.1 ^ 2 + z.1.1)))
            (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 * z.1.2)
            (quadraticForm2D (lienardCoeffA0 1 1 0 0 1) (lienardCoeffA1 1 1 0 0 1)
              (lienardCoeffA2 1 1 0 0 1))
            (quadraticForm2DFDeriv (lienardCoeffA0 1 1 0 0 1) (lienardCoeffA1 1 1 0 0 1)
              (lienardCoeffA2 1 1 0 0 1) p) p) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3)) := by
  refine ⟨isBurtonGraefLienard_sq_add_sub_one, by norm_num, fun hbig ↦ ?_⟩
  have hD : lienardManifoldDenom 1 1 = 14 / 3 := by
    rw [lienardManifoldDenom_def]; norm_num
  have ha0 : lienardCoeffA0 1 1 0 0 1 = 3 / 14 := by
    rw [lienardCoeffA0_special, hD]; norm_num
  have ha1 : lienardCoeffA1 1 1 0 0 1 = 3 / 14 := by
    rw [lienardCoeffA1_special, hD]; norm_num
  have ha2 : lienardCoeffA2 1 1 0 0 1 = -1 / 14 := by
    rw [lienardCoeffA2_special, hD]; norm_num
  have hcub :
      (fun p : ℝ × ℝ ↦ -p.1 ^ 2 * ((3 / 14 : ℝ) * p.1 - (1 / 7 : ℝ) * p.2)) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun p ↦ ?_)
    have hx : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
    have hy : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
    have hx2 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
    have hlin : |(3 / 14 : ℝ) * p.1 - (1 / 7 : ℝ) * p.2| ≤ ‖p‖ := by
      have htri := abs_sub ((3 / 14 : ℝ) * p.1) ((1 / 7 : ℝ) * p.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 14), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 7)] at htri
      linarith [norm_nonneg p]
    rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg p.1),
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg p) 3), one_mul,
      show ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ by ring]
    exact mul_le_mul hx2 hlin (abs_nonneg _) (sq_nonneg ‖p‖)
  have hquad : quadraticForm2D (-3 / 14) (1 / 7) 0 =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
    refine (hbig.sub hcub).congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [ha0, ha1, ha2, invarianceDefect_apply]
    simp only [lienardLinearCLM_apply, stableScalarCLM_apply, quadraticForm2DFDeriv_apply,
      quadraticForm2D_apply, Prod.fst_add, Prod.snd_add]
    ring
  rw [quadraticForm2D_isBigO_cube_iff] at hquad
  norm_num at hquad

/-- On the exact same Burton–Graef-admissible parameters `k = 1`, `lam = 1`,
`F(x, y) = x ^ 2 + x`, `f₁ = 0`, `f₂ = 0`, and `f₃(x, y, z) = x * y` as
`not_isBigO_cube_omitted_y_factor_lienard`, retaining the velocity factor `y` in `-F(x, y) * y`
restores cubic-order tangency `O(‖p‖ ^ 3)`. -/
theorem isBigO_cube_repaired_lienard_special :
    lienardInvarianceResidual 1 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.1) 0 0
      (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 * z.1.2)
      (lienardCoeffA0 1 1 0 0 1) (lienardCoeffA1 1 1 0 0 1) (lienardCoeffA2 1 1 0 0 1) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
  have h0 : (0 : (ℝ × ℝ) × ℝ → ℝ) = quadraticCoupling3D 0 0 0 0 0 0 := by
    funext z; simp
  have hf3 : (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 * z.1.2) = quadraticCoupling3D 0 0 0 1 0 0 := by
    funext z; simp
  rw [h0, hf3]
  exact (lienardInvarianceResidual_isBigO_cube_iff_coeffs zero_lt_one zero_le_one (by norm_num)
    ((differentiableAt_fst.pow 2).add differentiableAt_fst)
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 _ _ _).mpr ⟨rfl, rfl, rfl⟩

/-- For `0 < lam` and `0 ≤ k`, the canonical coefficients `(lienardCoeffA0 k lam 0 0 1,
lienardCoeffA1 k lam 0 0 1, lienardCoeffA2 k lam 0 0 1)` satisfy cubic-order graph tangency
`O(‖p‖ ^ 3)` for every `F` differentiable at `(0, 0)` with `F(0, 0) = 0` and every quadratic
coupling with `e₀ = 0, e₁ = 0, e₃ = 1`. -/
theorem lienardInvarianceResidual_specialGraph_isBigO_cube {k lam : ℝ}
    (hlam : 0 < lam) (hk : 0 ≤ k) {F : ℝ × ℝ → ℝ}
    (hF0 : F (0, 0) = 0) (hFd : DifferentiableAt ℝ F (0, 0))
    (c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ e₂ e₄ e₅ : ℝ) :
    lienardInvarianceResidual k lam F
      (quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅)
      (quadraticCoupling3D d₀ d₁ d₂ d₃ d₄ d₅)
      (quadraticCoupling3D 0 0 e₂ 1 e₄ e₅)
      (lienardCoeffA0 k lam 0 0 1) (lienardCoeffA1 k lam 0 0 1)
      (lienardCoeffA2 k lam 0 0 1) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) :=
  (lienardInvarianceResidual_isBigO_cube_iff_coeffs hlam hk hF0 hFd
    c₀ c₁ c₂ c₃ c₄ c₅ d₀ d₁ d₂ d₃ d₄ d₅ 0 0 e₂ 1 e₄ e₅ _ _ _).mpr ⟨rfl, rfl, rfl⟩

/-- Canonical quadratic manifold graph `z = a₀ x^2 + a₁ x y + a₂ y^2` for `e₀ = 0, e₁ = 0, e₃ = 1`.
-/
noncomputable def lienardManifoldSpecialGraph (k lam : ℝ) : ℝ × ℝ → ℝ :=
  quadraticForm2D (lienardCoeffA0 k lam 0 0 1) (lienardCoeffA1 k lam 0 0 1)
    (lienardCoeffA2 k lam 0 0 1)

theorem lienardManifoldSpecialGraph_def (k lam : ℝ) :
    lienardManifoldSpecialGraph k lam =
      quadraticForm2D (lienardCoeffA0 k lam 0 0 1) (lienardCoeffA1 k lam 0 0 1)
        (lienardCoeffA2 k lam 0 0 1) := rfl

@[simp, grind =]
theorem lienardManifoldSpecialGraph_apply (k lam : ℝ) (p : ℝ × ℝ) :
    lienardManifoldSpecialGraph k lam p =
      p.1 ^ 2 / lienardManifoldDenom k lam +
        lam * p.1 * p.2 / lienardManifoldDenom k lam -
        lam * p.2 ^ 2 / ((lam + 2 * k) * lienardManifoldDenom k lam) := by
  rw [lienardManifoldSpecialGraph_def, quadraticForm2D_apply, lienardCoeffA0_special,
    lienardCoeffA1_special, lienardCoeffA2_special]
  ring

/-- Closed-form expression for `lienardManifoldSpecialGraph k lam (x, y)` in Cartesian coordinates.
-/
theorem lienardManifoldSpecialGraph_mk (k lam x y : ℝ) :
    lienardManifoldSpecialGraph k lam (x, y) =
      x ^ 2 / lienardManifoldDenom k lam +
        lam * x * y / lienardManifoldDenom k lam -
        lam * y ^ 2 / ((lam + 2 * k) * lienardManifoldDenom k lam) :=
  lienardManifoldSpecialGraph_apply k lam (x, y)

/-- At `k = 0` and `lam ≠ 0`, `lienardManifoldDenom 0 lam` simplifies to `lam ^ 2 + 4`. -/
theorem lienardManifoldDenom_zero_left {lam : ℝ} (hlam : lam ≠ 0) :
    lienardManifoldDenom 0 lam = lam ^ 2 + 4 := by
  rw [lienardManifoldDenom_def]
  field_simp [hlam]
  ring

/-- Center-manifold graph identity at `k = 0` (`lam ≠ 0`) in uncancelled rational form
`x ^ 2 / (lam ^ 2 + 4) + lam * x * y / (lam ^ 2 + 4) - lam * y ^ 2 / (lam * (lam ^ 2 + 4))`. -/
theorem lienardManifoldSpecialGraph_zero_left_raw {lam : ℝ} (hlam : lam ≠ 0) (x y : ℝ) :
    lienardManifoldSpecialGraph 0 lam (x, y) =
      x ^ 2 / (lam ^ 2 + 4) + lam * x * y / (lam ^ 2 + 4) -
        lam * y ^ 2 / (lam * (lam ^ 2 + 4)) := by
  rw [lienardManifoldSpecialGraph_mk, lienardManifoldDenom_zero_left hlam, mul_zero, add_zero]

/-- Center-manifold graph identity at `k = 0` (`lam ≠ 0`) with the common factor `lam` cancelled in
the `y ^ 2` term. -/
theorem lienardManifoldSpecialGraph_zero_left {lam : ℝ} (hlam : lam ≠ 0) (x y : ℝ) :
    lienardManifoldSpecialGraph 0 lam (x, y) =
      x ^ 2 / (lam ^ 2 + 4) + lam * x * y / (lam ^ 2 + 4) - y ^ 2 / (lam ^ 2 + 4) := by
  rw [lienardManifoldSpecialGraph_zero_left_raw hlam]
  have hd : lam ^ 2 + 4 ≠ 0 := by positivity
  field_simp [hlam, hd]

/-- **Right-continuous degeneration of the limit-cycle manifold to the center manifold as
`k → 0⁺`**: for every `0 < lam` and `p : ℝ × ℝ`, `lienardManifoldSpecialGraph k lam p` converges to
`lienardManifoldSpecialGraph 0 lam p` along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem tendsto_lienardManifoldSpecialGraph_nhdsWithin_zero {lam : ℝ} (hlam : 0 < lam)
    (p : ℝ × ℝ) :
    Tendsto (fun k ↦ lienardManifoldSpecialGraph k lam p)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (lienardManifoldSpecialGraph 0 lam p)) := by
  have hs0 : lam + 2 * (0 : ℝ) ≠ 0 := by linarith
  have hD0 : lienardManifoldDenom 0 lam ≠ 0 := (lienardManifoldDenom_pos hlam le_rfl).ne'
  have hsD0 : (lam + 2 * (0 : ℝ)) * lienardManifoldDenom 0 lam ≠ 0 := mul_ne_zero hs0 hD0
  have hcs : ContinuousAt (fun k : ℝ ↦ lam + 2 * k) 0 :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hcD : ContinuousAt (fun k : ℝ ↦ lienardManifoldDenom k lam) 0 := by
    change ContinuousAt (fun k : ℝ ↦ lam ^ 2 + 2 + 2 * lam / (lam + 2 * k) + lam * k) 0
    exact ((continuousAt_const.add (continuousAt_const.div hcs hs0)).add
      (continuousAt_const.mul continuousAt_id))
  have hc_graph : ContinuousAt (fun k : ℝ ↦ lienardManifoldSpecialGraph k lam p) 0 := by
    have hrew : (fun k : ℝ ↦ lienardManifoldSpecialGraph k lam p) =
        fun k : ℝ ↦ p.1 ^ 2 / lienardManifoldDenom k lam +
          lam * p.1 * p.2 / lienardManifoldDenom k lam -
          lam * p.2 ^ 2 / ((lam + 2 * k) * lienardManifoldDenom k lam) :=
      funext fun k ↦ lienardManifoldSpecialGraph_apply k lam p
    rw [hrew]
    exact ((continuousAt_const.div hcD hD0).add (continuousAt_const.div hcD hD0)).sub
      (continuousAt_const.div (hcs.mul hcD) hsD0)
  exact tendsto_nhdsWithin_of_tendsto_nhds hc_graph.tendsto

/-- **Strict separation between the limit-cycle manifold (`0 < k`) and the center manifold
(`k = 0`)**: whenever `0 < k` and `0 < lam`, `lienardManifoldSpecialGraph k lam` is strictly
distinct as a function on `ℝ × ℝ` from `lienardManifoldSpecialGraph 0 lam`. -/
theorem lienardManifoldSpecialGraph_ne_zero_left {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    lienardManifoldSpecialGraph k lam ≠ lienardManifoldSpecialGraph 0 lam := by
  intro heq
  have hval := congrFun heq (0, 1)
  rw [lienardManifoldSpecialGraph_mk, lienardManifoldSpecialGraph_zero_left_raw hlam.ne'] at hval
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    add_zero, one_pow, mul_one, zero_sub, neg_inj] at hval
  have hsD_pos : 0 < (lam + 2 * k) * lienardManifoldDenom k lam :=
    mul_pos (lam_add_two_mul_pos hlam hk.le) (lienardManifoldDenom_pos hlam hk.le)
  have h0_pos : 0 < lam * (lam ^ 2 + 4) := by positivity
  have hdenom_eq : (lam + 2 * k) * lienardManifoldDenom k lam = lam * (lam ^ 2 + 4) := by
    have hcross : lam * (lam * (lam ^ 2 + 4)) =
        lam * ((lam + 2 * k) * lienardManifoldDenom k lam) :=
      (div_eq_div_iff hsD_pos.ne' h0_pos.ne').mp hval
    exact mul_left_cancel₀ hlam.ne' hcross.symm
  rw [mul_lienardManifoldDenom hlam hk.le] at hdenom_eq
  have hdiff : (lam + k) * (lam ^ 2 + 2 * k * lam + 4) - lam * (lam ^ 2 + 4) =
      k * (3 * lam ^ 2 + 2 * k * lam + 4) := by ring
  have hpos : 0 < k * (3 * lam ^ 2 + 2 * k * lam + 4) := by positivity
  linarith

end QuadraticManifoldSolution

end Papers.arxiv_2106_06456

end
