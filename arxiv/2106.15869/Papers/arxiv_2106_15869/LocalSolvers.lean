module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Huang, "Improved Fast Iterative
   Algorithm for Eikonal Equation for GPU Computing", arXiv:2106.15869,
   https://arxiv.org/abs/2106.15869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Eikonal.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.Eikonal.Continuous
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Eikonal Reduction and Closed-Form Godunov Local Solvers

This module formalizes Section 1 and Section 3.1.1 of Yuhao Huang's *Improved Fast Iterative
Algorithm for Eikonal Equation for GPU Computing* (`arXiv:2106.15869`):

1. **Continuous interface normal flow and stationary Eikonal equation (Eqs. 1–3, Fig. 1)**:
   orthogonal splitting $\mathbf{v} = \mathbf{v}^\perp + \mathbf{v}^\parallel$ and the
   crossing-time derivation $t = \varphi(\mathbf{x}(t))$ along
   $\dot{\mathbf{x}}(t) = F(\mathbf{x}(t), t)\mathbf{n}$ yielding
   $\mathbf{n} = \widehat{\nabla \varphi}$, $F \|\nabla \varphi\| = 1$, $F > 0$, and
   $\|\nabla \varphi\| = 1 / F$.
2. **Discrete 2D and 3D Godunov upwind equations (Eqs. 4, 5, 6)**:
   equivalence of the 2D and 3D upwind difference equations with
   `NumericalAnalysis.godunovUpwindSum`.
3. **Exact closed-form 2D anisotropic, 2D isotropic, and 3D isotropic local solvers**:
   piecewise quadratic formulas (`godunovLocal2DAnisotropic`, `godunovLocal2DIsotropic`,
   `godunovLocal3DIsotropic`) and proofs that they coincide identically with
   `NumericalAnalysis.godunovLocal` in dimensions $2$ and $3$.
4. **Verbatim source Algorithms 1.1, 1.2, and 1.3 and rational counterexamples**:
   explicit formalization of the literal pseudocode thresholds in `paper1.tex` together with
   compiling counterexamples demonstrating upwind-causality failure on intermediate neighbor gaps.

## Main declarations

- `Papers.arxiv_2106_15869.interfaceFlowEikonal`,
  `Papers.arxiv_2106_15869.interfaceFlowEikonal_of_eventuallyEq`.
- `Papers.arxiv_2106_15869.godunovResidual2D`,
  `Papers.arxiv_2106_15869.godunovResidual2D_iff_upwindSum`,
  `Papers.arxiv_2106_15869.godunovResidual3D`,
  `Papers.arxiv_2106_15869.godunovResidual3D_iff_upwindSum`.
- `Papers.arxiv_2106_15869.godunovLocal2DAnisotropic`,
  `Papers.arxiv_2106_15869.godunovLocal2DAnisotropic_eq_godunovLocal`,
  `Papers.arxiv_2106_15869.godunovLocal2DIsotropic`,
  `Papers.arxiv_2106_15869.godunovLocal2DIsotropic_eq_godunovLocal`.
- `Papers.arxiv_2106_15869.sortThree`,
  `Papers.arxiv_2106_15869.godunovLocal3DIsotropicSorted`,
  `Papers.arxiv_2106_15869.godunovLocal3DIsotropic`,
  `Papers.arxiv_2106_15869.godunovLocal3DIsotropic_eq_godunovLocal`.
- `Papers.arxiv_2106_15869.paperAlgorithm1_1`,
  `Papers.arxiv_2106_15869.paperAlgorithm1_1_counterexample`,
  `Papers.arxiv_2106_15869.paperAlgorithm1_2`,
  `Papers.arxiv_2106_15869.paperAlgorithm1_2_counterexample`,
  `Papers.arxiv_2106_15869.paperAlgorithm1_3`,
  `Papers.arxiv_2106_15869.paperAlgorithm1_3_counterexample`.

## Source correspondence

- `paper1.tex` (`arXiv:2106.15869`):
  - Section 1, Fig. 1 (``), Eqs. (1)–(3): `interfaceFlowEikonal`,
    `interfaceFlowEikonal_of_eventuallyEq`.
  - Section 1, Eq. (4) & Section 3.1.1, Eq. (5): `godunovResidual2D`,
    `godunovResidual2D_iff_upwindSum`.
  - Section 3.1.1, Eq. (6): `godunovResidual3D`, `godunovResidual3D_iff_upwindSum`.
  - Section 3.1.1, Algorithm 1.1 & Algorithm 1.2: `godunovLocal2DAnisotropic`,
    `godunovLocal2DAnisotropic_eq_godunovLocal`, `godunovLocal2DIsotropic`,
    `godunovLocal2DIsotropic_eq_godunovLocal`, `paperAlgorithm1_1`,
    `paperAlgorithm1_1_counterexample`, `paperAlgorithm1_2`, `paperAlgorithm1_2_counterexample`.
  - Section 3.1.1, Algorithm 1.3: `sortThree`, `godunovLocal3DIsotropicSorted`,
    `godunovLocal3DIsotropic`, `godunovLocal3DIsotropic_eq_godunovLocal`, `paperAlgorithm1_3`,
    `paperAlgorithm1_3_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3.1.1 Algorithms 1.1, 1.2, and 1.3 discriminant
thresholds vs. upwind causality in Equations (4) and (6), witnessed by
`paperAlgorithm1_1_counterexample`, `paperAlgorithm1_2_counterexample`, and
`paperAlgorithm1_3_counterexample`).
-/

public section

noncomputable section

open PaperLib.NumericalAnalysis Topology

namespace Papers.arxiv_2106_15869

/-! ### 1. Continuous Interface Flow and Stationary Eikonal Equation (Eqs. 1–3) -/

section ContinuousEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Section 1 crossing-time derivation (Eqs. 1–3): along an interface trajectory satisfying
$\dot{x}(t) = F(x(t), t) \, \widehat{\nabla \varphi}(x(t))$ and
$\frac{d}{dt}(\varphi \circ x)(t) = 1$, the velocity splits orthogonally along
$n = \widehat{\nabla \varphi}(x(t))$ with $\|n\| = 1$, $F(x(t), t) > 0$,
$F(x(t), t) \|\nabla \varphi(x(t))\| = 1$, and
$\|\nabla \varphi(x(t))\| = 1 / F(x(t), t)$. -/
theorem interfaceFlowEikonal {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hcross : HasDerivAt (φ ∘ x) 1 t) (v : E) :
    let n := unitGradNormal φ (x t)
    normalVel n v + tangentialVel n v = v ∧
      ‖n‖ = 1 ∧
      0 < F (x t) t ∧
      F (x t) t * ‖gradient φ (x t)‖ = 1 ∧
      ‖gradient φ (x t)‖ = 1 / F (x t) t := by
  dsimp only
  exact ⟨normalVel_add_tangentialVel _ v,
    norm_unitGradNormal_eq_one_of_crossingTime hφ hx hcross,
    speed_pos_of_crossingTime hφ hx hcross,
    mul_norm_gradient_eq_one_of_crossingTime hφ hx hcross,
    norm_gradient_eq_inv_of_crossingTime hφ hx hcross⟩

/-- Crossing-time derivation from the local arrival-time identity $\varphi(x(s)) = s$ near $t$. -/
theorem interfaceFlowEikonal_of_eventuallyEq {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hev : ∀ᶠ s in 𝓝 t, φ (x s) = s) (v : E) :
    let n := unitGradNormal φ (x t)
    normalVel n v + tangentialVel n v = v ∧
      ‖n‖ = 1 ∧
      0 < F (x t) t ∧
      F (x t) t * ‖gradient φ (x t)‖ = 1 ∧
      ‖gradient φ (x t)‖ = 1 / F (x t) t :=
  interfaceFlowEikonal hφ hx ((hasDerivAt_id t).congr_of_eventuallyEq hev) v

end ContinuousEikonal

/-! ### 2. Discrete 2D and 3D Godunov Upwind Equations (Eqs. 4, 5, 6) -/

section DiscreteEquations

/-- Two-dimensional first-order Godunov upwind Eikonal equation (Eqs. 4 and 5) at a grid node
with axial spacings $\Delta x, \Delta y$, axial neighbor minima $a_x, a_y \in \mathbb{R}$, speed
$f$, and candidate value $t$. -/
def godunovResidual2D (Δx Δy ax ay f t : ℝ) : Prop :=
  (max (t - ax) 0 / Δx) ^ 2 + (max (t - ay) 0 / Δy) ^ 2 = (1 / f) ^ 2

/-- Equivalence between `godunovResidual2D` and `NumericalAnalysis.godunovUpwindSum` on `Fin 2`. -/
theorem godunovResidual2D_iff_upwindSum (Δx Δy ax ay f t : ℝ) :
    godunovResidual2D Δx Δy ax ay f t ↔
      godunovUpwindSum ![Δx, Δy] ![(ax : WithTop ℝ), (ay : WithTop ℝ)] t = (1 / f) ^ 2 := by
  simp [godunovResidual2D, godunovUpwindSum_def, Fin.sum_univ_two]

/-- Three-dimensional first-order Godunov upwind Eikonal equation (Eq. 6) at a grid node with
axial spacings $\Delta x, \Delta y, \Delta z$, axial neighbor minima $a_x, a_y, a_z \in \mathbb{R}$,
speed $f$, and candidate value $t$. -/
def godunovResidual3D (Δx Δy Δz ax ay az f t : ℝ) : Prop :=
  (max (t - ax) 0 / Δx) ^ 2 + (max (t - ay) 0 / Δy) ^ 2 + (max (t - az) 0 / Δz) ^ 2 =
    (1 / f) ^ 2

/-- Equivalence between `godunovResidual3D` and `NumericalAnalysis.godunovUpwindSum` on `Fin 3`. -/
theorem godunovResidual3D_iff_upwindSum (Δx Δy Δz ax ay az f t : ℝ) :
    godunovResidual3D Δx Δy Δz ax ay az f t ↔
      godunovUpwindSum ![Δx, Δy, Δz]
        ![(ax : WithTop ℝ), (ay : WithTop ℝ), (az : WithTop ℝ)] t = (1 / f) ^ 2 := by
  simp [godunovResidual3D, godunovUpwindSum_def, Fin.sum_univ_three]

end DiscreteEquations

/-! ### 3. Closed-Form 2D Anisotropic and Isotropic Godunov Local Solvers -/

section LocalSolver2D

/-- Exact closed-form two-dimensional anisotropic Godunov upwind local solver on `WithTop ℝ`,
using the upwind causality thresholds $\Delta x / f$ and $\Delta y / f$ to select between
one-sided axial updates and the two-axis quadratic root. -/
def godunovLocal2DAnisotropic (Δx Δy : ℝ) (ax ay : WithTop ℝ) (f : ℝ) : WithTop ℝ :=
  if 0 < Δx ∧ 0 < Δy ∧ 0 < f then
    match ax, ay with
    | ⊤, ⊤ => ⊤
    | (rx : ℝ), ⊤ => ((rx + Δx / f : ℝ) : WithTop ℝ)
    | ⊤, (ry : ℝ) => ((ry + Δy / f : ℝ) : WithTop ℝ)
    | (rx : ℝ), (ry : ℝ) =>
      if Δx / f ≤ ry - rx then
        ((rx + Δx / f : ℝ) : WithTop ℝ)
      else if Δy / f ≤ rx - ry then
        ((ry + Δy / f : ℝ) : WithTop ℝ)
      else
        (((rx * Δy ^ 2 + ry * Δx ^ 2 +
            Δx * Δy * Real.sqrt ((Δx ^ 2 + Δy ^ 2) / f ^ 2 - (rx - ry) ^ 2)) /
          (Δx ^ 2 + Δy ^ 2) : ℝ) : WithTop ℝ)
  else ⊤

private lemma two_axis_anisotropic_root_eq {Δx Δy rx ry f : ℝ}
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hf : 0 < f)
    (hxy : ry - rx < Δx / f) (hyx : rx - ry < Δy / f) :
    godunovLocal ![Δx, Δy] ![(rx : WithTop ℝ), (ry : WithTop ℝ)] f =
      (((rx * Δy ^ 2 + ry * Δx ^ 2 +
          Δx * Δy * Real.sqrt ((Δx ^ 2 + Δy ^ 2) / f ^ 2 - (rx - ry) ^ 2)) /
        (Δx ^ 2 + Δy ^ 2) : ℝ) : WithTop ℝ) := by
  have hΔ : ∀ ν : Fin 2, 0 < (![Δx, Δy] : Fin 2 → ℝ) ν := fun ν ↦ by
    fin_cases ν <;> assumption
  rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, withTopPosDiff_coe]
  set D : ℝ := Δx ^ 2 + Δy ^ 2
  have hD : 0 < D := by positivity
  set disc : ℝ := D / f ^ 2 - (rx - ry) ^ 2
  have hbound : (rx - ry) ^ 2 < D / f ^ 2 := by
    rcases le_or_gt 0 (rx - ry) with hnn | hneg
    · have hsq : (rx - ry) ^ 2 < (Δy / f) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg hnn, abs_of_pos (div_pos hΔy hf)]; exact hyx)
      have hle : (Δy / f) ^ 2 < D / f ^ 2 := by
        rw [div_pow, div_lt_div_iff_of_pos_right (sq_pos_of_pos hf)]
        dsimp [D]; nlinarith [sq_pos_of_pos hΔx]
      linarith
    · have hpos : 0 < ry - rx := sub_pos.mpr (sub_neg.mp hneg)
      have hsq : (ry - rx) ^ 2 < (Δx / f) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hpos, abs_of_pos (div_pos hΔx hf)]; exact hxy)
      have hle : (Δx / f) ^ 2 < D / f ^ 2 := by
        rw [div_pow, div_lt_div_iff_of_pos_right (sq_pos_of_pos hf)]
        dsimp [D]; nlinarith [sq_pos_of_pos hΔy]
      have heqsq : (rx - ry) ^ 2 = (ry - rx) ^ 2 := by ring
      linarith
  have hdisc : 0 < disc := sub_pos.mpr hbound
  set t : ℝ := (rx * Δy ^ 2 + ry * Δx ^ 2 + Δx * Δy * Real.sqrt disc) / D
  have htx_diff : t - rx = (Δx * ((ry - rx) * Δx + Δy * Real.sqrt disc)) / D := by
    dsimp [t, D]; field_simp [hD.ne']; ring
  have hty_diff : t - ry = (Δy * ((rx - ry) * Δy + Δx * Real.sqrt disc)) / D := by
    dsimp [t, D]; field_simp [hD.ne']; ring
  have htx_nonneg : 0 ≤ t - rx := by
    rw [htx_diff]
    refine div_nonneg (mul_nonneg hΔx.le ?_) hD.le
    rcases le_or_gt 0 (ry - rx) with hnn | hneg
    · positivity
    · have hpos : 0 < rx - ry := sub_pos.mpr (sub_neg.mp hneg)
      have hsq1 : (rx - ry) ^ 2 < (Δy / f) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hpos, abs_of_pos (div_pos hΔy hf)]; exact hyx)
      have hsq2 : ((rx - ry) * Δx) ^ 2 < (Δy * Real.sqrt disc) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hdisc.le]
        have hident : Δy ^ 2 * disc - (rx - ry) ^ 2 * Δx ^ 2 =
            D * ((Δy / f) ^ 2 - (rx - ry) ^ 2) := by
          dsimp [disc, D]; field_simp [hf.ne']; ring
        nlinarith
      have habs : |(rx - ry) * Δx| < |Δy * Real.sqrt disc| := sq_lt_sq.mp hsq2
      rw [abs_of_pos (mul_pos hpos hΔx), abs_of_pos (mul_pos hΔy (Real.sqrt_pos.mpr hdisc))] at habs
      linarith
  have hty_nonneg : 0 ≤ t - ry := by
    rw [hty_diff]
    refine div_nonneg (mul_nonneg hΔy.le ?_) hD.le
    rcases le_or_gt 0 (rx - ry) with hnn | hneg
    · positivity
    · have hpos : 0 < ry - rx := sub_pos.mpr (sub_neg.mp hneg)
      have hsq1 : (ry - rx) ^ 2 < (Δx / f) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hpos, abs_of_pos (div_pos hΔx hf)]; exact hxy)
      have hsq2 : ((ry - rx) * Δy) ^ 2 < (Δx * Real.sqrt disc) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hdisc.le]
        have hident : Δx ^ 2 * disc - (ry - rx) ^ 2 * Δy ^ 2 =
            D * ((Δx / f) ^ 2 - (ry - rx) ^ 2) := by
          dsimp [disc, D]; field_simp [hf.ne']; ring
        nlinarith
      have habs : |(ry - rx) * Δy| < |Δx * Real.sqrt disc| := sq_lt_sq.mp hsq2
      rw [abs_of_pos (mul_pos hpos hΔy), abs_of_pos (mul_pos hΔx (Real.sqrt_pos.mpr hdisc))] at habs
      linarith
  rw [max_eq_left htx_nonneg, max_eq_left hty_nonneg, htx_diff, hty_diff]
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc.le
  have h1 : Δx * ((ry - rx) * Δx + Δy * Real.sqrt disc) / D / Δx =
      ((ry - rx) * Δx + Δy * Real.sqrt disc) / D := by field_simp [hΔx.ne', hD.ne']
  have h2 : Δy * ((rx - ry) * Δy + Δx * Real.sqrt disc) / D / Δy =
      ((rx - ry) * Δy + Δx * Real.sqrt disc) / D := by field_simp [hΔy.ne', hD.ne']
  rw [h1, h2]
  have hnum : ((ry - rx) * Δx + Δy * Real.sqrt disc) ^ 2 +
      ((rx - ry) * Δy + Δx * Real.sqrt disc) ^ 2 = D ^ 2 * (1 / f) ^ 2 := by
    calc
      ((ry - rx) * Δx + Δy * Real.sqrt disc) ^ 2 +
          ((rx - ry) * Δy + Δx * Real.sqrt disc) ^ 2
        = ((rx - ry) ^ 2 + Real.sqrt disc ^ 2) * (Δx ^ 2 + Δy ^ 2) := by ring
      _ = ((rx - ry) ^ 2 + disc) * D := by rw [hsq]
      _ = D ^ 2 * (1 / f) ^ 2 := by dsimp [disc, D]; field_simp [hf.ne']; ring
  rw [div_pow, div_pow, ← add_div, hnum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hD.ne')]

/-- Exact equivalence between `godunovLocal2DAnisotropic` and `NumericalAnalysis.godunovLocal`
for all grid spacings, neighbor values, and propagation speeds. -/
theorem godunovLocal2DAnisotropic_eq_godunovLocal (Δx Δy : ℝ) (ax ay : WithTop ℝ) (f : ℝ) :
    godunovLocal2DAnisotropic Δx Δy ax ay f = godunovLocal ![Δx, Δy] ![ax, ay] f := by
  by_cases hc : 0 < Δx ∧ 0 < Δy ∧ 0 < f
  · rcases hc with ⟨hΔx, hΔy, hf⟩
    have hΔ : ∀ ν : Fin 2, 0 < (![Δx, Δy] : Fin 2 → ℝ) ν := fun ν ↦ by
      fin_cases ν <;> assumption
    rw [godunovLocal2DAnisotropic.eq_def,
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hΔx, hΔy, hf⟩ hn)]
    cases ax with
    | top =>
      cases ay with
      | top =>
        symm
        rw [godunovLocal_eq_top_iff hΔ hf]
        intro ν; fin_cases ν <;> rfl
      | coe ry =>
        symm
        rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, withTopPosDiff_top,
          withTopPosDiff_coe, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add]
        have hsub : ry + Δy / f - ry = Δy / f := by ring
        rw [hsub, max_eq_left (div_pos hΔy hf).le, div_right_comm, div_self hΔy.ne']
    | coe rx =>
      cases ay with
      | top =>
        symm
        rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, withTopPosDiff_top,
          withTopPosDiff_coe, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        have hsub : rx + Δx / f - rx = Δx / f := by ring
        rw [hsub, max_eq_left (div_pos hΔx hf).le, div_right_comm, div_self hΔx.ne']
      | coe ry =>
        dsimp only
        split_ifs with h1 h2
        · symm
          rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, withTopPosDiff_coe]
          have hsub : rx + Δx / f - rx = Δx / f := by ring
          rw [hsub, max_eq_left (div_pos hΔx hf).le,
            max_eq_right (by linarith : rx + Δx / f - ry ≤ 0), zero_div,
            zero_pow (by norm_num : 2 ≠ 0), add_zero,
            div_right_comm, div_self hΔx.ne']
        · symm
          rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, withTopPosDiff_coe]
          have hsub : ry + Δy / f - ry = Δy / f := by ring
          rw [hsub, max_eq_right (by linarith : ry + Δy / f - rx ≤ 0),
            max_eq_left (div_pos hΔy hf).le, zero_div,
            zero_pow (by norm_num : 2 ≠ 0), zero_add,
            div_right_comm, div_self hΔy.ne']
        · push Not at h1 h2
          exact (two_axis_anisotropic_root_eq hΔx hΔy hf h1 h2).symm
  · rw [godunovLocal2DAnisotropic.eq_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc)]
    push Not at hc
    by_cases hΔx : 0 < Δx
    · by_cases hΔy : 0 < Δy
      · exact (godunovLocal_eq_top_of_nonpos_speed _ _ (hc hΔx hΔy)).symm
      · refine (godunovLocal_eq_top_of_not_pos_step (fun h ↦ hΔy (h 1)) _ _).symm
    · refine (godunovLocal_eq_top_of_not_pos_step (fun h ↦ hΔx (h 0)) _ _).symm

/-- Exact closed-form two-dimensional isotropic square-mesh Godunov local solver
($\Delta x = \Delta y = \delta$), specializing `godunovLocal2DAnisotropic` with upwind threshold
$|a_x - a_y| \ge \delta / f$. -/
def godunovLocal2DIsotropic (δ : ℝ) (ax ay : WithTop ℝ) (f : ℝ) : WithTop ℝ :=
  godunovLocal2DAnisotropic δ δ ax ay f

/-- Exact equivalence between `godunovLocal2DIsotropic` and `NumericalAnalysis.godunovLocal`
on a square mesh $\Delta = (\delta, \delta)$. -/
theorem godunovLocal2DIsotropic_eq_godunovLocal (δ : ℝ) (ax ay : WithTop ℝ) (f : ℝ) :
    godunovLocal2DIsotropic δ ax ay f = godunovLocal ![δ, δ] ![ax, ay] f :=
  godunovLocal2DAnisotropic_eq_godunovLocal δ δ ax ay f

/-- Closed-form evaluation of `godunovLocal2DIsotropic` on finite neighbor values `rx, ry : ℝ`. -/
theorem godunovLocal2DIsotropic_coe_coe {δ rx ry f : ℝ} (hδ : 0 < δ) (hf : 0 < f) :
    godunovLocal2DIsotropic δ (rx : WithTop ℝ) (ry : WithTop ℝ) f =
      if δ / f ≤ |rx - ry| then
        ((min rx ry + δ / f : ℝ) : WithTop ℝ)
      else
        (((rx + ry + Real.sqrt (2 * δ ^ 2 / f ^ 2 - (rx - ry) ^ 2)) / 2 : ℝ) : WithTop ℝ) := by
  rw [godunovLocal2DIsotropic, godunovLocal2DAnisotropic.eq_def,
    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hδ, hδ, hf⟩ hn)]
  dsimp only
  rcases le_or_gt (δ / f) (ry - rx) with h1 | h1
  · have habs : δ / f ≤ |rx - ry| := le_trans h1 (by
      rw [abs_sub_comm]; exact le_abs_self _)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd habs hn),
      min_eq_left (by linarith [div_pos hδ hf])]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_le.mpr h1))]
    rcases le_or_gt (δ / f) (rx - ry) with h2 | h2
    · have habs : δ / f ≤ |rx - ry| := le_trans h2 (le_abs_self _)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd habs hn),
        min_eq_right (by linarith [div_pos hδ hf])]
    · have habs : ¬ (δ / f ≤ |rx - ry|) := not_le.mpr (abs_lt.mpr ⟨by linarith, h2⟩)
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_le.mpr h2)),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp habs)]
      have hδ2 : δ ^ 2 + δ ^ 2 = 2 * δ ^ 2 := by ring
      congr 1; rw [hδ2]; field_simp [hδ.ne']

end LocalSolver2D

/-! ### 4. Closed-Form 3D Isotropic Cubic-Mesh Godunov Local Solver -/

section LocalSolver3D

/-- Sorting network for three real numbers into nondecreasing order `(a₁, a₂, a₃)`. -/
def sortThree (a b c : ℝ) : ℝ × ℝ × ℝ :=
  let x₁ := min a b
  let y₁ := max a b
  let a₁ := min x₁ c
  let z₁ := max x₁ c
  (a₁, min y₁ z₁, max y₁ z₁)

/-- `sortThree a b c` returns a sorted triple `a₁ ≤ a₂ ≤ a₃`. -/
theorem sortThree_sorted (a b c : ℝ) :
    (sortThree a b c).1 ≤ (sortThree a b c).2.1 ∧
      (sortThree a b c).2.1 ≤ (sortThree a b c).2.2 := by
  rcases le_total a b with hab | hba <;>
    rcases le_total a c with hac | hca <;>
    rcases le_total b c with hbc | hcb <;>
    simp only [sortThree, min_eq_left, min_eq_right, max_eq_left, max_eq_right, and_self, *]

/-- `sortThree a b c` is realized by a coordinate permutation `σ : Fin 3 ≃ Fin 3` of
`![a, b, c]`. -/
theorem exists_equiv_sortThree (a b c : ℝ) :
    ∃ σ : Fin 3 ≃ Fin 3,
      ![(sortThree a b c).1, (sortThree a b c).2.1, (sortThree a b c).2.2] = ![a, b, c] ∘ σ := by
  rcases le_total a b with hab | hba
  · rcases le_total a c with hac | hca
    · rcases le_total b c with hbc | hcb
      · refine ⟨Equiv.refl (Fin 3), ?_⟩
        ext i; fin_cases i <;> simp [sortThree, hab, hac, hbc]
      · refine ⟨Equiv.swap 1 2, ?_⟩
        ext i; fin_cases i <;> simp [sortThree, hab, hac, hcb, Equiv.swap_apply_of_ne_of_ne]
    · refine ⟨⟨![2, 0, 1], ![1, 2, 0],
          fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [sortThree, hab, hca]
  · rcases le_total b c with hbc | hcb
    · rcases le_total a c with hac | hca
      · refine ⟨Equiv.swap 0 1, ?_⟩
        ext i; fin_cases i <;> simp [sortThree, hba, hbc, hac, Equiv.swap_apply_of_ne_of_ne]
      · refine ⟨⟨![1, 2, 0], ![2, 0, 1],
            fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [sortThree, hba, hbc, hca]
    · refine ⟨Equiv.swap 0 2, ?_⟩
      ext i; fin_cases i <;> simp [sortThree, hba, hcb, Equiv.swap_apply_of_ne_of_ne]

/-- Exact closed-form three-dimensional isotropic cubic-mesh Godunov local update for sorted
neighbor minima $a_1 \le a_2 \le a_3$, using the exact three-axis upwind causality condition
$(a_3 - a_1)^2 + (a_3 - a_2)^2 < (\delta / f)^2$ and two-axis condition $a_2 - a_1 < \delta / f$. -/
def godunovLocal3DIsotropicSorted (δ a₁ a₂ a₃ f : ℝ) : ℝ :=
  if (a₃ - a₁) ^ 2 + (a₃ - a₂) ^ 2 < (δ / f) ^ 2 then
    (1 / 6 : ℝ) * (2 * (a₁ + a₂ + a₃) +
      Real.sqrt (4 * (a₁ + a₂ + a₃) ^ 2 - 12 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 - δ ^ 2 / f ^ 2)))
  else if a₂ - a₁ < δ / f then
    (1 / 2 : ℝ) * (a₁ + a₂ + Real.sqrt (2 * δ ^ 2 / f ^ 2 - (a₁ - a₂) ^ 2))
  else
    a₁ + δ / f

private lemma godunovLocal3DIsotropicSorted_eq_godunovLocal {δ a₁ a₂ a₃ f : ℝ}
    (hδ : 0 < δ) (hf : 0 < f) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) :
    ((godunovLocal3DIsotropicSorted δ a₁ a₂ a₃ f : ℝ) : WithTop ℝ) =
      godunovLocal ![δ, δ, δ]
        ![(a₁ : WithTop ℝ), (a₂ : WithTop ℝ), (a₃ : WithTop ℝ)] f := by
  have hΔ : ∀ ν : Fin 3, 0 < (![δ, δ, δ] : Fin 3 → ℝ) ν := fun ν ↦ by
    fin_cases ν <;> exact hδ
  rw [godunovLocal3DIsotropicSorted]
  split_ifs with h3 h2
  · symm
    rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      withTopPosDiff_coe]
    set S₁ : ℝ := a₁ + a₂ + a₃
    set S₂ : ℝ := a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2
    set D₃ : ℝ := 4 * S₁ ^ 2 - 12 * (S₂ - δ ^ 2 / f ^ 2)
    have hD₃_ident : D₃ - (6 * a₃ - 2 * S₁) ^ 2 =
        12 * ((δ / f) ^ 2 - (a₃ - a₁) ^ 2 - (a₃ - a₂) ^ 2) := by
      dsimp [D₃, S₁, S₂]; field_simp [hf.ne']; ring
    have hD₃_pos : 0 < D₃ := by
      have hdiff_pos : 0 < 12 * ((δ / f) ^ 2 - (a₃ - a₁) ^ 2 - (a₃ - a₂) ^ 2) := by linarith
      nlinarith [sq_nonneg (6 * a₃ - 2 * S₁)]
    have hsqrt_gt : 6 * a₃ - 2 * S₁ < Real.sqrt D₃ := by
      have hsq : (6 * a₃ - 2 * S₁) ^ 2 < Real.sqrt D₃ ^ 2 := by
        rw [Real.sq_sqrt hD₃_pos.le]; linarith
      have habs : |6 * a₃ - 2 * S₁| < |Real.sqrt D₃| := sq_lt_sq.mp hsq
      rw [abs_of_pos (Real.sqrt_pos.mpr hD₃_pos)] at habs
      exact lt_of_le_of_lt (le_abs_self _) habs
    set t : ℝ := (1 / 6 : ℝ) * (2 * S₁ + Real.sqrt D₃)
    have ht3 : a₃ ≤ t := by dsimp [t]; linarith
    have ht2 : a₂ ≤ t := le_trans h23 ht3
    have ht1 : a₁ ≤ t := le_trans h12 ht2
    rw [max_eq_left (sub_nonneg.mpr ht1), max_eq_left (sub_nonneg.mpr ht2),
      max_eq_left (sub_nonneg.mpr ht3)]
    have hsq : Real.sqrt D₃ ^ 2 = D₃ := Real.sq_sqrt hD₃_pos.le
    calc
      ((t - a₁) / δ) ^ 2 + ((t - a₂) / δ) ^ 2 + ((t - a₃) / δ) ^ 2
        = ((t - a₁) ^ 2 + (t - a₂) ^ 2 + (t - a₃) ^ 2) / δ ^ 2 := by ring
      _ = (3 * t ^ 2 - 2 * S₁ * t + S₂) / δ ^ 2 := by dsimp [S₁, S₂]; ring
      _ = (12 * S₁ ^ 2 + 12 * S₁ * Real.sqrt D₃ + 3 * Real.sqrt D₃ ^ 2 -
            24 * S₁ ^ 2 - 12 * S₁ * Real.sqrt D₃ + 36 * S₂) / (36 * δ ^ 2) := by
          dsimp [t]; ring
      _ = (1 / f) ^ 2 := by
          rw [hsq]; dsimp [D₃]; field_simp [hδ.ne', hf.ne']; ring
  · symm
    rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      withTopPosDiff_coe]
    set disc₂ : ℝ := 2 * δ ^ 2 / f ^ 2 - (a₁ - a₂) ^ 2
    have hsq12 : (a₁ - a₂) ^ 2 < (δ / f) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12), abs_of_pos (div_pos hδ hf)]; exact h2)
    have hdisc₂ : 0 < disc₂ := by
      dsimp [disc₂]; rw [div_pow] at hsq12
      have hpos : 0 < δ ^ 2 / f ^ 2 := by positivity
      have hmul : 2 * δ ^ 2 / f ^ 2 = 2 * (δ ^ 2 / f ^ 2) := by ring
      linarith
    set t : ℝ := (1 / 2 : ℝ) * (a₁ + a₂ + Real.sqrt disc₂)
    have hsqrt_gt : a₂ - a₁ < Real.sqrt disc₂ := by
      have hsq : (a₂ - a₁) ^ 2 < Real.sqrt disc₂ ^ 2 := by
        rw [Real.sq_sqrt hdisc₂.le]
        dsimp [disc₂]
        rw [div_pow] at hsq12
        have heq : (a₂ - a₁) ^ 2 = (a₁ - a₂) ^ 2 := by ring
        have hmul : 2 * δ ^ 2 / f ^ 2 = 2 * (δ ^ 2 / f ^ 2) := by ring
        linarith
      have habs : |a₂ - a₁| < |Real.sqrt disc₂| := sq_lt_sq.mp hsq
      rw [abs_of_nonneg (sub_nonneg.mpr h12), abs_of_pos (Real.sqrt_pos.mpr hdisc₂)] at habs
      exact habs
    have ht2 : a₂ ≤ t := by dsimp [t]; linarith
    have ht1 : a₁ ≤ t := le_trans h12 ht2
    have ht3 : t ≤ a₃ := by
      push Not at h3
      have hdiff3 : a₃ - a₁ + (a₃ - a₂) = 2 * a₃ - (a₁ + a₂) := by ring
      have hnn3 : 0 ≤ 2 * a₃ - (a₁ + a₂) := by linarith
      have hsq3 : Real.sqrt disc₂ ^ 2 ≤ (2 * a₃ - (a₁ + a₂)) ^ 2 := by
        rw [Real.sq_sqrt hdisc₂.le]
        have hident : (2 * a₃ - (a₁ + a₂)) ^ 2 - disc₂ =
            2 * ((a₃ - a₁) ^ 2 + (a₃ - a₂) ^ 2 - (δ / f) ^ 2) := by
          dsimp [disc₂]; field_simp [hf.ne']; ring
        nlinarith
      have habs3 : |Real.sqrt disc₂| ≤ |2 * a₃ - (a₁ + a₂)| := sq_le_sq.mp hsq3
      rw [abs_of_pos (Real.sqrt_pos.mpr hdisc₂), abs_of_nonneg hnn3] at habs3
      dsimp [t]; linarith
    rw [max_eq_left (sub_nonneg.mpr ht1), max_eq_left (sub_nonneg.mpr ht2),
      max_eq_right (sub_nonpos.mpr ht3), zero_div,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hsq : Real.sqrt disc₂ ^ 2 = disc₂ := Real.sq_sqrt hdisc₂.le
    calc
      ((t - a₁) / δ) ^ 2 + ((t - a₂) / δ) ^ 2
        = ((a₂ - a₁ + Real.sqrt disc₂) ^ 2 + (a₁ - a₂ + Real.sqrt disc₂) ^ 2) / (4 * δ ^ 2) := by
            dsimp [t]; ring
      _ = (2 * (a₁ - a₂) ^ 2 + 2 * Real.sqrt disc₂ ^ 2) / (4 * δ ^ 2) := by ring
      _ = (1 / f) ^ 2 := by rw [hsq]; dsimp [disc₂]; field_simp [hδ.ne', hf.ne']; ring
  · symm
    push Not at h2
    rw [godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      withTopPosDiff_coe]
    have ht1 : a₁ ≤ a₁ + δ / f := le_add_of_nonneg_right (div_pos hδ hf).le
    have ht2 : a₁ + δ / f ≤ a₂ := by linarith
    have ht3 : a₁ + δ / f ≤ a₃ := le_trans ht2 h23
    rw [max_eq_left (sub_nonneg.mpr ht1), max_eq_right (sub_nonpos.mpr ht2),
      max_eq_right (sub_nonpos.mpr ht3), zero_div,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, add_zero]
    have hsub : a₁ + δ / f - a₁ = δ / f := by ring
    rw [hsub, div_right_comm, div_self hδ.ne']

/-- Exact closed-form three-dimensional isotropic cubic-mesh Godunov local solver on
`(WithTop ℝ)³`. -/
def godunovLocal3DIsotropic (δ : ℝ) (ax ay az : WithTop ℝ) (f : ℝ) : WithTop ℝ :=
  if 0 < δ ∧ 0 < f then
    match ax, ay, az with
    | ⊤, ⊤, ⊤ => ⊤
    | (rx : ℝ), ⊤, ⊤ => ((rx + δ / f : ℝ) : WithTop ℝ)
    | ⊤, (ry : ℝ), ⊤ => ((ry + δ / f : ℝ) : WithTop ℝ)
    | ⊤, ⊤, (rz : ℝ) => ((rz + δ / f : ℝ) : WithTop ℝ)
    | (rx : ℝ), (ry : ℝ), ⊤ => godunovLocal2DIsotropic δ (rx : WithTop ℝ) (ry : WithTop ℝ) f
    | (rx : ℝ), ⊤, (rz : ℝ) => godunovLocal2DIsotropic δ (rx : WithTop ℝ) (rz : WithTop ℝ) f
    | ⊤, (ry : ℝ), (rz : ℝ) => godunovLocal2DIsotropic δ (ry : WithTop ℝ) (rz : WithTop ℝ) f
    | (rx : ℝ), (ry : ℝ), (rz : ℝ) =>
      let s := sortThree rx ry rz
      ((godunovLocal3DIsotropicSorted δ s.1 s.2.1 s.2.2 f : ℝ) : WithTop ℝ)
  else ⊤

private lemma godunovLocal3D_drop_top (δ : ℝ) (m : Fin 3 → WithTop ℝ) (i : Fin 3) (f : ℝ)
    (hi : m i = ⊤) :
    godunovLocal ![δ, δ, δ] m f =
      godunovLocal ![δ, δ]
        ![m (Fin.succAbove i 0), m (Fin.succAbove i 1)] f := by
  by_cases hδ : 0 < δ
  · by_cases hf : 0 < f
    · have hΔ3 : ∀ ν : Fin 3, 0 < (![δ, δ, δ] : Fin 3 → ℝ) ν := fun ν ↦ by
        fin_cases ν <;> exact hδ
      have hΔ2 : ∀ ν : Fin 2, 0 < (![δ, δ] : Fin 2 → ℝ) ν := fun ν ↦ by
        fin_cases ν <;> exact hδ
      cases h2 : godunovLocal ![δ, δ] ![m (Fin.succAbove i 0), m (Fin.succAbove i 1)] f with
      | top =>
        have hall2 := (godunovLocal_eq_top_iff hΔ2 hf).mp h2
        rw [godunovLocal_eq_top_iff hΔ3 hf]
        intro ν
        by_cases hν : ν = i
        · exact hν ▸ hi
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hν
          have hj := hall2 j
          fin_cases j <;> simpa using hj
      | coe t =>
        rw [godunovLocal_eq_coe_iff_sum hΔ3 hf]
        have hsum2 := (godunovLocal_eq_coe_iff_sum hΔ2 hf).mp h2
        rw [godunovUpwindSum_def, Fin.sum_univ_three]
        rw [godunovUpwindSum_def, Fin.sum_univ_two] at hsum2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hsum2 ⊢
        fin_cases i
        · simp only [Fin.zero_eta] at hi
          rw [hi, withTopPosDiff_top, zero_div, zero_pow (by norm_num : 2 ≠ 0), zero_add]
          have hs : (withTopPosDiff (m 1) t / δ) ^ 2 +
              (withTopPosDiff (m 2) t / δ) ^ 2 = (1 / f) ^ 2 := hsum2
          linarith
        · simp only [Fin.mk_one] at hi
          rw [hi, withTopPosDiff_top, zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          have hs : (withTopPosDiff (m 0) t / δ) ^ 2 +
              (withTopPosDiff (m 2) t / δ) ^ 2 = (1 / f) ^ 2 := hsum2
          linarith
        · simp only [Fin.reduceFinMk] at hi
          rw [hi, withTopPosDiff_top, zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          have hs : (withTopPosDiff (m 0) t / δ) ^ 2 +
              (withTopPosDiff (m 1) t / δ) ^ 2 = (1 / f) ^ 2 := hsum2
          linarith
    · push Not at hf
      rw [godunovLocal_eq_top_of_nonpos_speed _ _ hf, godunovLocal_eq_top_of_nonpos_speed _ _ hf]
  · rw [godunovLocal_eq_top_of_not_pos_step (fun h ↦ hδ (h 0)) _ _,
      godunovLocal_eq_top_of_not_pos_step (fun h ↦ hδ (h 0)) _ _]

/-- Exact equivalence between `godunovLocal3DIsotropic` and `NumericalAnalysis.godunovLocal`
on a cubic mesh $\Delta = (\delta, \delta, \delta)$. -/
theorem godunovLocal3DIsotropic_eq_godunovLocal (δ : ℝ) (ax ay az : WithTop ℝ) (f : ℝ) :
    godunovLocal3DIsotropic δ ax ay az f = godunovLocal ![δ, δ, δ] ![ax, ay, az] f := by
  by_cases hc : 0 < δ ∧ 0 < f
  · rcases hc with ⟨hδ, hf⟩
    rw [godunovLocal3DIsotropic.eq_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hδ, hf⟩ hn)]
    have hc2 : 0 < δ ∧ 0 < δ ∧ 0 < f := ⟨hδ, hδ, hf⟩
    cases ax with
    | top =>
      rw [godunovLocal3D_drop_top δ ![⊤, ay, az] 0 f rfl]
      have hvec :
          ![![⊤, ay, az] (Fin.succAbove 0 0), ![⊤, ay, az] (Fin.succAbove 0 1)] = ![ay, az] := by
        ext i; fin_cases i <;> rfl
      rw [hvec, ← godunovLocal2DIsotropic_eq_godunovLocal δ ay az f]
      cases ay <;> cases az <;>
        simp only [godunovLocal2DIsotropic, godunovLocal2DAnisotropic.eq_def,
          ite_eq_left_iff.mpr (fun hn ↦ absurd hc2 hn)]
    | coe rx =>
      cases ay with
      | top =>
        rw [godunovLocal3D_drop_top δ ![(rx : WithTop ℝ), ⊤, az] 1 f rfl]
        have hvec :
            ![![(rx : WithTop ℝ), ⊤, az] (Fin.succAbove 1 0),
              ![(rx : WithTop ℝ), ⊤, az] (Fin.succAbove 1 1)] = ![(rx : WithTop ℝ), az] := by
          ext i; fin_cases i <;> rfl
        rw [hvec, ← godunovLocal2DIsotropic_eq_godunovLocal δ (rx : WithTop ℝ) az f]
        cases az <;>
          simp only [godunovLocal2DIsotropic, godunovLocal2DAnisotropic.eq_def,
            ite_eq_left_iff.mpr (fun hn ↦ absurd hc2 hn)]
      | coe ry =>
        cases az with
        | top =>
          rw [godunovLocal3D_drop_top δ ![(rx : WithTop ℝ), (ry : WithTop ℝ), ⊤] 2 f rfl]
          have hvec :
              ![![(rx : WithTop ℝ), (ry : WithTop ℝ), ⊤] (Fin.succAbove 2 0),
                ![(rx : WithTop ℝ), (ry : WithTop ℝ), ⊤] (Fin.succAbove 2 1)] =
                ![(rx : WithTop ℝ), (ry : WithTop ℝ)] := by
            ext i; fin_cases i <;> rfl
          rw [hvec, ← godunovLocal2DIsotropic_eq_godunovLocal δ (rx : WithTop ℝ) (ry : WithTop ℝ) f]
        | coe rz =>
          dsimp only
          obtain ⟨h12, h23⟩ := sortThree_sorted rx ry rz
          obtain ⟨σ, hσ⟩ := exists_equiv_sortThree rx ry rz
          rw [godunovLocal3DIsotropicSorted_eq_godunovLocal hδ hf h12 h23]
          have hm :
              ![((sortThree rx ry rz).1 : WithTop ℝ), ((sortThree rx ry rz).2.1 : WithTop ℝ),
                ((sortThree rx ry rz).2.2 : WithTop ℝ)] =
              ![(rx : WithTop ℝ), (ry : WithTop ℝ), (rz : WithTop ℝ)] ∘ σ := by
            ext i
            have hi := congrFun hσ i
            have hcast : ∀ (x y z : ℝ) (j : Fin 3),
                ![(x : WithTop ℝ), (y : WithTop ℝ), (z : WithTop ℝ)] j =
                  ((![x, y, z] j : ℝ) : WithTop ℝ) := by
              intro x y z j
              rcases j with ⟨_ | _ | _ | j, hj⟩ <;> first | rfl | omega
            rw [hcast, Function.comp_apply, hcast, hi]
            rfl
          have hΔσ : (![δ, δ, δ] : Fin 3 → ℝ) ∘ σ = ![δ, δ, δ] := by
            ext i
            dsimp only [Function.comp_apply]
            rcases i with ⟨_ | _ | _ | i, hi_lt⟩ <;>
              rcases σ _ with ⟨_ | _ | _ | k, hk⟩ <;>
              first | rfl | omega
          conv_lhs => rw [hm, ← hΔσ]
          exact godunovLocal_comp_equiv σ
  · rw [godunovLocal3DIsotropic.eq_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc)]
    push Not at hc
    by_cases hδ : 0 < δ
    · exact (godunovLocal_eq_top_of_nonpos_speed _ _ (hc hδ)).symm
    · exact (godunovLocal_eq_top_of_not_pos_step (fun h ↦ hδ (h 0)) _ _).symm

end LocalSolver3D

/-! ### 5. Literal Source Algorithms 1.1, 1.2, 1.3 and Rational Counterexamples -/

section SourceAlgorithmsCounterexamples

/-- Literal formula of Algorithm 1.1 in `paper1.tex` (Section 3.1.1), using the threshold
$\sqrt{2}\,\delta / f$ in place of $\delta / f$. -/
def paperAlgorithm1_1 (δ ax ay f : ℝ) : ℝ :=
  if Real.sqrt 2 * δ / f < |ax - ay| then
    min ax ay + δ / f
  else
    (1 / 2 : ℝ) * (ax + ay + Real.sqrt (2 * δ ^ 2 / f ^ 2 - (ax - ay) ^ 2))

/-- Exact rational counterexample to Algorithm 1.1 (`paper1.tex`, Section 3.1.1): at
$\delta = 1$, $a_x = 0$, $a_y = 7/5$, and $f = 1$, `paperAlgorithm1_1` returns $4/5 < a_y$,
whereas the causal Godunov root of Equation (4) is $1$ and $4/5$ fails `godunovResidual2D`. -/
theorem paperAlgorithm1_1_counterexample :
    paperAlgorithm1_1 1 0 (7 / 5) 1 = 4 / 5 ∧
      godunovLocal ![1, 1] ![(0 : WithTop ℝ), ((7 / 5 : ℝ) : WithTop ℝ)] 1 =
        ((1 : ℝ) : WithTop ℝ) ∧
      ¬ godunovResidual2D 1 1 0 (7 / 5) 1 (4 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [paperAlgorithm1_1]
    have hlt : |0 - (7 / 5 : ℝ)| < Real.sqrt 2 * 1 / 1 := by
      have habs : |0 - (7 / 5 : ℝ)| = 7 / 5 := by norm_num
      rw [habs, mul_one, div_one]
      have hsq : ((7 / 5 : ℝ)) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have habs2 : |(7 / 5 : ℝ)| < |Real.sqrt 2| := sq_lt_sq.mp hsq
      rwa [abs_of_pos (by norm_num), abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at habs2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le))]
    have hdisc : 2 * (1 : ℝ) ^ 2 / 1 ^ 2 - (0 - 7 / 5) ^ 2 = (1 / 5 : ℝ) ^ 2 := by norm_num
    rw [hdisc, Real.sqrt_sq (by norm_num)]
    norm_num
  · have hΔ : ∀ ν : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) ν := fun ν ↦ by fin_cases ν <;> norm_num
    rw [godunovLocal_eq_coe_iff_sum hΔ zero_lt_one, godunovUpwindSum_def, Fin.sum_univ_two]
    norm_num
  · rw [godunovResidual2D]; norm_num

/-- Literal formula of Algorithm 1.2 in `paper1.tex` (Section 3.1.1), using the threshold
$\sqrt{(\Delta x^2 + \Delta y^2)/f^2}$ in both one-sided branches. -/
def paperAlgorithm1_2 (Δx Δy ax ay f : ℝ) : ℝ :=
  if Real.sqrt ((Δx ^ 2 + Δy ^ 2) / f ^ 2) < ax - ay then
    ay + Δy / f
  else if ax - ay < -Real.sqrt ((Δx ^ 2 + Δy ^ 2) / f ^ 2) then
    ax + Δx / f
  else
    (1 / (Δx ^ 2 + Δy ^ 2)) * (ax * Δy ^ 2 + ay * Δx ^ 2 +
      Δx * Δy * Real.sqrt ((Δx ^ 2 + Δy ^ 2) / f ^ 2 - (ax - ay) ^ 2))

/-- Exact rational counterexample to Algorithm 1.2 (`paper1.tex`, Section 3.1.1): on the unit
square mesh $\Delta x = \Delta y = 1$ with $a_x = 0$, $a_y = 7/5$, and $f = 1$,
`paperAlgorithm1_2` returns $4/5$ and fails `godunovResidual2D`. -/
theorem paperAlgorithm1_2_counterexample :
    paperAlgorithm1_2 1 1 0 (7 / 5) 1 = 4 / 5 ∧
      ¬ godunovResidual2D 1 1 0 (7 / 5) 1 (4 / 5) := by
  refine ⟨?_, paperAlgorithm1_1_counterexample.2.2⟩
  rw [paperAlgorithm1_2]
  have hsqrt : Real.sqrt (((1 : ℝ) ^ 2 + 1 ^ 2) / 1 ^ 2) = Real.sqrt 2 := by norm_num
  rw [hsqrt]
  have hlt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have hsq : ((7 / 5 : ℝ)) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have habs2 : |(7 / 5 : ℝ)| < |Real.sqrt 2| := sq_lt_sq.mp hsq
    rwa [abs_of_pos (by norm_num), abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at habs2
  rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  have hdisc : ((1 : ℝ) ^ 2 + 1 ^ 2) / 1 ^ 2 - (0 - 7 / 5) ^ 2 = (1 / 5 : ℝ) ^ 2 := by norm_num
  rw [hdisc, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Literal formula of Algorithm 1.3 in `paper1.tex` (Section 3.1.1) for sorted
$a_1 \le a_2 \le a_3$, using $|a_1 - a_3| < \delta$ and $|a_1 - a_2| < \delta$. -/
def paperAlgorithm1_3 (δ a₁ a₂ a₃ f : ℝ) : ℝ :=
  if |a₁ - a₃| < δ then
    (1 / 6 : ℝ) * (2 * (a₁ + a₂ + a₃) +
      Real.sqrt (4 * (a₁ + a₂ + a₃) ^ 2 - 12 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 - δ ^ 2 / f ^ 2)))
  else if |a₁ - a₂| < δ then
    (1 / 2 : ℝ) * (a₁ + a₂ + Real.sqrt (2 * δ ^ 2 / f ^ 2 - (a₁ - a₂) ^ 2))
  else
    a₁ + δ / f

/-- Exact counterexample to Algorithm 1.3 (`paper1.tex`, Section 3.1.1): at $\delta = 1$,
$a_1 = 0$, $a_2 = 0$, $a_3 = 4/5$, and $f = 1$, `paperAlgorithm1_3` enters the three-axis branch
and returns $(4 + \sqrt{43}) / 15 < 4 / 5 = a_3$, violating causality and failing
`godunovResidual3D`. -/
theorem paperAlgorithm1_3_counterexample :
    paperAlgorithm1_3 1 0 0 (4 / 5) 1 = (4 + Real.sqrt 43) / 15 ∧
      paperAlgorithm1_3 1 0 0 (4 / 5) 1 < 4 / 5 ∧
      ¬ godunovResidual3D 1 1 1 0 0 (4 / 5) 1 (paperAlgorithm1_3 1 0 0 (4 / 5) 1) := by
  have heval : paperAlgorithm1_3 1 0 0 (4 / 5) 1 = (4 + Real.sqrt 43) / 15 := by
    rw [paperAlgorithm1_3, ite_eq_left_iff.mpr (by norm_num)]
    have hdisc : 4 * (0 + 0 + (4 / 5 : ℝ)) ^ 2 -
        12 * (0 ^ 2 + 0 ^ 2 + (4 / 5) ^ 2 - 1 ^ 2 / 1 ^ 2) = 43 * (2 / 5 : ℝ) ^ 2 := by
      norm_num
    rw [hdisc, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hlt : paperAlgorithm1_3 1 0 0 (4 / 5) 1 < 4 / 5 := by
    rw [heval]
    have h43 : Real.sqrt 43 < 8 := by
      have hsq : Real.sqrt 43 ^ 2 < (8 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have habs : |Real.sqrt 43| < |(8 : ℝ)| := sq_lt_sq.mp hsq
      rwa [abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), abs_of_pos (by norm_num)] at habs
    linarith
  refine ⟨heval, hlt, ?_⟩
  intro heq
  rw [godunovResidual3D, max_eq_right (by linarith : paperAlgorithm1_3 1 0 0 (4 / 5) 1 - 4 / 5 ≤ 0),
    zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero, heval] at heq
  have hpos : 0 ≤ (4 + Real.sqrt 43) / 15 := by positivity
  rw [max_eq_left (by linarith), sub_zero, div_one, div_one, one_pow] at heq
  have hsq : Real.sqrt 43 ^ 2 = 43 := Real.sq_sqrt (by norm_num)
  have hpoly : 2 * ((4 + Real.sqrt 43) / 15) ^ 2 - 1 = 0 := by linarith
  have hlin : 16 * Real.sqrt 43 - 107 = 0 := by
    have hexp : 225 * (2 * ((4 + Real.sqrt 43) / 15) ^ 2 - 1) =
        2 * Real.sqrt 43 ^ 2 + 16 * Real.sqrt 43 - 193 := by ring
    rw [hpoly, hsq] at hexp
    linarith
  have h43_lt : Real.sqrt 43 < 107 / 16 := by
    have hsq6 : Real.sqrt 43 ^ 2 < (107 / 16 : ℝ) ^ 2 := by rw [hsq]; norm_num
    have habs : |Real.sqrt 43| < |(107 / 16 : ℝ)| := sq_lt_sq.mp hsq6
    rwa [abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), abs_of_pos (by norm_num)] at habs
  linarith

end SourceAlgorithmsCounterexamples

end Papers.arxiv_2106_15869

end
end
