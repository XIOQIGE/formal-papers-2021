module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ConvexTikhonov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polyak Heavy Ball with Friction for Smooth Strongly Convex Functions

Formalization of Theorem `\label{strong-conv-thm}` from Attouch, Balhag, Chbani, and Riahi
(`arXiv:2108.00203v1`, lines 258–268 of `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`) on an arbitrary
real Hilbert space `[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` without
finite-dimensionality assumptions:

1. **Heavy ball ODE predicate**: `Papers.arxiv_2108_00203.IsHeavyBallSol` formalizes `C²` solution
   trajectories `x : [t₀, +∞) → H` of `x''(t) + 2 √μ x'(t) + ∇f(x(t)) = 0` via
   `HasDerivWithinAt` on `Set.Ici t₀`, together with `isHeavyBallSol_def`, `isHeavyBallSol_iff`,
   and trajectory accessor lemmas.
2. **Lyapunov energy functional**: `Papers.arxiv_2108_00203.heavyBallEnergy` defines
   `E(t) = f(x(t)) - f(xStar) + (1 / 2) * ‖√μ • (x(t) - xStar) + x'(t)‖ ^ 2`, with
   `heavyBallEnergy_def`, `heavyBallEnergy_apply`, `sub_le_heavyBallEnergy`,
   `sub_le_heavyBallEnergy_of_isMinOn`, `abs_sub_le_heavyBallEnergy_of_isMinOn`, and
   `heavyBallEnergy_nonneg_of_isMinOn`.
3. **Exponential Lyapunov decay**: `Papers.arxiv_2108_00203.heavyBallEnergy_exp_le` establishes
   `E'(t) + √μ E(t) ≤ -(√μ / 2) ‖x'(t)‖ ^ 2 ≤ 0` and integrates via `exp(√μ t)` to
   `E(t) ≤ exp(-√μ (t - t₀)) E(t₀)` for all `t ≥ t₀`, yielding the pointwise objective bound
   `sub_le_exp_mul_heavyBallEnergy_of_isMinOn`.
4. **Asymptotic rates and strong convergence**:
`Papers.arxiv_2108_00203.heavyBall_isBigO_exp_neg_sqrt`
   recovers the unique global minimizer `xStar` from
   `ConvexTikhonov.strongConvexOn_existsUnique_isMinOn_of_continuous` and proves both
   `f(x(t)) - sInf (Set.range f) =O[atTop] exp(-√μ t)` and
   `∃ xStar, IsMinOn f Set.univ xStar ∧ f(x(t)) - f(xStar) =O[atTop] exp(-√μ t)`.
   Corollaries `Papers.arxiv_2108_00203.heavyBall_norm_sub_sq_isBigO_of_isMinOn` and
   `Papers.arxiv_2108_00203.heavyBall_tendsto_isMinOn` derive exponential strong convergence
   `‖x(t) - xStar‖² =O[atTop] exp(-√μ t)`, `x(t) - xStar =O[atTop] exp(-(√μ / 2) t)`, and
   `x(t) → xStar` via `ConvexTikhonov.strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn_univ`.
5. **Non-vacuity witnesses**: `Papers.arxiv_2108_00203.isHeavyBallSol_criticalDamping` and
   `Papers.arxiv_2108_00203.exists_nontrivial_heavyBallSol_witness` construct the explicit
   critical
   damping trajectory `x(t) = xStar + exp(-√μ t) • u₀` (`u₀ ≠ 0`) for the quadratic objective
   `f(x) = (μ / 2) * ‖x - xStar‖ ^ 2` on any `[Nontrivial H]` Hilbert space.

## Main declarations

* `Papers.arxiv_2108_00203.IsHeavyBallSol`, `Papers.arxiv_2108_00203.isHeavyBallSol_def`,
  `Papers.arxiv_2108_00203.isHeavyBallSol_iff`,
  `Papers.arxiv_2108_00203.IsHeavyBallSol.hasDerivWithinAt`,
  `Papers.arxiv_2108_00203.IsHeavyBallSol.hasDerivWithinAt'`,
  `Papers.arxiv_2108_00203.IsHeavyBallSol.ode_eq`.
* `Papers.arxiv_2108_00203.heavyBallEnergy`, `Papers.arxiv_2108_00203.heavyBallEnergy_def`,
  `Papers.arxiv_2108_00203.heavyBallEnergy_apply`,
  `Papers.arxiv_2108_00203.sub_le_heavyBallEnergy`,
  `Papers.arxiv_2108_00203.sub_le_heavyBallEnergy_of_isMinOn`,
  `Papers.arxiv_2108_00203.abs_sub_le_heavyBallEnergy_of_isMinOn`,
  `Papers.arxiv_2108_00203.heavyBallEnergy_nonneg_of_isMinOn`.
* `Papers.arxiv_2108_00203.heavyBallEnergy_exp_le`,
  `Papers.arxiv_2108_00203.sub_le_exp_mul_heavyBallEnergy_of_isMinOn`.
* `Papers.arxiv_2108_00203.heavyBall_isBigO_exp_neg_sqrt`,
  `Papers.arxiv_2108_00203.heavyBall_norm_sub_sq_isBigO_of_isMinOn`,
  `Papers.arxiv_2108_00203.heavyBall_tendsto_isMinOn`.
* `Papers.arxiv_2108_00203.strongConvexOn_half_mul_norm_sub_sq`,
  `Papers.arxiv_2108_00203.contDiff_half_mul_norm_sub_sq`,
  `Papers.arxiv_2108_00203.gradient_half_mul_norm_sub_sq`,
  `Papers.arxiv_2108_00203.isMinOn_half_mul_norm_sub_sq`,
  `Papers.arxiv_2108_00203.isHeavyBallSol_criticalDamping`,
  `Papers.arxiv_2108_00203.heavyBallSol_quadratic_witness`,
  `Papers.arxiv_2108_00203.exists_nontrivial_heavyBallSol_witness`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`, lines 258–268:
  - `\label{dyn-sc-a}`: `Papers.arxiv_2108_00203.IsHeavyBallSol`.
  - `\label{strong-conv-thm}`: `Papers.arxiv_2108_00203.heavyBallEnergy_exp_le`,
    `Papers.arxiv_2108_00203.heavyBall_isBigO_exp_neg_sqrt`,
    `Papers.arxiv_2108_00203.heavyBall_norm_sub_sq_isBigO_of_isMinOn`,
    `Papers.arxiv_2108_00203.heavyBall_tendsto_isMinOn`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_00203

/-! ### Heavy ball ODE solution predicate -/

section HeavyBallSol

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A trajectory `x : ℝ → H` with velocity `x'` and acceleration `x''` solves the critically
damped heavy ball ODE `x''(t) + 2 √μ x'(t) + ∇f(x(t)) = 0` on `[t₀, +∞)`. -/
@[expose] def IsHeavyBallSol (f : H → ℝ) (μ : ℝ) (x x' x'' : ℝ → H) (t₀ : ℝ) : Prop :=
  (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
    (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
    ∀ t ≥ t₀, x'' t + (2 * Real.sqrt μ) • x' t + gradient f (x t) = 0

/-- Defining formula for `Papers.arxiv_2108_00203.IsHeavyBallSol`. -/
theorem isHeavyBallSol_def (f : H → ℝ) (μ : ℝ) (x x' x'' : ℝ → H) (t₀ : ℝ) :
    IsHeavyBallSol f μ x x' x'' t₀ =
      ((∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
        ∀ t ≥ t₀, x'' t + (2 * Real.sqrt μ) • x' t + gradient f (x t) = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2108_00203.IsHeavyBallSol`. -/
@[simp, grind =]
theorem isHeavyBallSol_iff {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ} :
    IsHeavyBallSol f μ x x' x'' t₀ ↔
      (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
        ∀ t ≥ t₀, x'' t + (2 * Real.sqrt μ) • x' t + gradient f (x t) = 0 :=
  Iff.rfl

namespace IsHeavyBallSol

/-- First-order differentiability of `x` within `[t₀, +∞)` along a heavy ball solution. -/
theorem hasDerivWithinAt {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsHeavyBallSol f μ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x (x' t) (Set.Ici t₀) t :=
  (isHeavyBallSol_iff.1 h).1 t ht

/-- Second-order differentiability of `x'` within `[t₀, +∞)` along a heavy ball solution. -/
theorem hasDerivWithinAt' {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsHeavyBallSol f μ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t :=
  (isHeavyBallSol_iff.1 h).2.1 t ht

/-- Pointwise differential equation satisfied along `[t₀, +∞)` by a heavy ball solution. -/
theorem ode_eq {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsHeavyBallSol f μ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    x'' t + (2 * Real.sqrt μ) • x' t + gradient f (x t) = 0 :=
  (isHeavyBallSol_iff.1 h).2.2 t ht

end IsHeavyBallSol

end HeavyBallSol

/-! ### Lyapunov energy functional -/

section HeavyBallEnergy

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The Lyapunov energy functional
`E(t) = f(x(t)) - f(xStar) + (1 / 2) * ‖√μ • (x(t) - xStar) + x'(t)‖ ^ 2`
associated with the critically damped heavy ball system. -/
@[expose] def heavyBallEnergy (f : H → ℝ) (μ : ℝ) (x x' : ℝ → H) (xStar : H) (t : ℝ) : ℝ :=
  f (x t) - f xStar + (1 / 2 : ℝ) * ‖Real.sqrt μ • (x t - xStar) + x' t‖ ^ 2

/-- Function-level defining formula for `Papers.arxiv_2108_00203.heavyBallEnergy`. -/
theorem heavyBallEnergy_def (f : H → ℝ) (μ : ℝ) (x x' : ℝ → H) (xStar : H) :
    heavyBallEnergy f μ x x' xStar =
      fun t ↦ f (x t) - f xStar + (1 / 2 : ℝ) * ‖Real.sqrt μ • (x t - xStar) + x' t‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.heavyBallEnergy`. -/
@[simp, grind =]
theorem heavyBallEnergy_apply (f : H → ℝ) (μ : ℝ) (x x' : ℝ → H) (xStar : H) (t : ℝ) :
    heavyBallEnergy f μ x x' xStar t =
      f (x t) - f xStar + (1 / 2 : ℝ) * ‖Real.sqrt μ • (x t - xStar) + x' t‖ ^ 2 :=
  rfl

/-- The objective value gap `f (x t) - f xStar` is bounded above by `heavyBallEnergy`. -/
theorem sub_le_heavyBallEnergy (f : H → ℝ) (μ : ℝ) (x x' : ℝ → H) (xStar : H) (t : ℝ) :
    f (x t) - f xStar ≤ heavyBallEnergy f μ x x' xStar t := by
  rw [heavyBallEnergy_apply]
  linarith [sq_nonneg ‖Real.sqrt μ • (x t - xStar) + x' t‖]

/-- At any global minimizer `xStar` of `f`, the suboptimality gap `f (x t) - f xStar` is
nonnegative and bounded above by `heavyBallEnergy f μ x x' xStar t`. -/
theorem sub_le_heavyBallEnergy_of_isMinOn {f : H → ℝ} {μ : ℝ} {x x' : ℝ → H} {xStar : H}
    (hmin : IsMinOn f Set.univ xStar) (t : ℝ) :
    0 ≤ f (x t) - f xStar ∧ f (x t) - f xStar ≤ heavyBallEnergy f μ x x' xStar t :=
  ⟨sub_nonneg.2 (hmin (Set.mem_univ _)), sub_le_heavyBallEnergy f μ x x' xStar t⟩

/-- At any global minimizer `xStar` of `f`, `|f (x t) - f xStar|` is bounded above by
`heavyBallEnergy f μ x x' xStar t`. -/
theorem abs_sub_le_heavyBallEnergy_of_isMinOn {f : H → ℝ} {μ : ℝ} {x x' : ℝ → H} {xStar : H}
    (hmin : IsMinOn f Set.univ xStar) (t : ℝ) :
    |f (x t) - f xStar| ≤ heavyBallEnergy f μ x x' xStar t := by
  have ⟨hnn, hle⟩ := sub_le_heavyBallEnergy_of_isMinOn (μ := μ) (x := x) (x' := x') hmin t
  rwa [abs_of_nonneg hnn]

/-- At any global minimizer `xStar` of `f`, `heavyBallEnergy f μ x x' xStar t` is nonnegative. -/
theorem heavyBallEnergy_nonneg_of_isMinOn {f : H → ℝ} {μ : ℝ} {x x' : ℝ → H} {xStar : H}
    (hmin : IsMinOn f Set.univ xStar) (t : ℝ) :
    0 ≤ heavyBallEnergy f μ x x' xStar t :=
  (sub_le_heavyBallEnergy_of_isMinOn (μ := μ) (x := x) (x' := x') hmin t).1.trans
    (sub_le_heavyBallEnergy_of_isMinOn (μ := μ) (x := x) (x' := x') hmin t).2

end HeavyBallEnergy

/-! ### Exact pointwise Lyapunov estimate -/

section LyapunovEstimate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp

private lemma hasDerivWithinAt_heavyBallEnergy {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hμ : 0 < μ) (hf1 : ContDiff ℝ 1 f) (hsol : IsHeavyBallSol f μ x x' x'' t₀) (xStar : H)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (heavyBallEnergy f μ x x' xStar)
      (-Real.sqrt μ * ⟪gradient f (x t), x t - xStar⟫ - μ * ⟪x t - xStar, x' t⟫ -
        Real.sqrt μ * ‖x' t‖ ^ 2)
      (Set.Ici t₀) t := by
  have hx := hsol.hasDerivWithinAt ht
  have hx' := hsol.hasDerivWithinAt' ht
  have hode := hsol.ode_eq ht
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f (x t))) (x t) :=
    (hf1.differentiable_one (x t)).hasGradientAt.hasFDerivAt
  have hfx : HasDerivWithinAt (fun s ↦ f (x s) - f xStar) ⟪gradient f (x t), x' t⟫ (Set.Ici t₀)
      t := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hfd.comp_hasDerivWithinAt t hx).sub_const (f xStar)
  let v : ℝ → H := fun s ↦ Real.sqrt μ • (x s - xStar) + x' s
  have hv : HasDerivWithinAt v (Real.sqrt μ • x' t + x'' t) (Set.Ici t₀) t :=
    ((hx.sub_const xStar).const_smul (Real.sqrt μ)).add hx'
  have hv2 : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      ⟪v t, Real.sqrt μ • x' t + x'' t⟫ (Set.Ici t₀) t := by
    convert hv.norm_sq.const_mul (1 / 2 : ℝ) using 1
    ring
  have hv_eq : Real.sqrt μ • x' t + x'' t = -(Real.sqrt μ • x' t + gradient f (x t)) := by
    calc Real.sqrt μ • x' t + x'' t
        = (x'' t + (2 * Real.sqrt μ) • x' t + gradient f (x t)) -
            (Real.sqrt μ • x' t + gradient f (x t)) := by module
      _ = -(Real.sqrt μ • x' t + gradient f (x t)) := by rw [hode, zero_sub]
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  have hcomm : ⟪x' t, gradient f (x t)⟫ = ⟪gradient f (x t), x' t⟫ := real_inner_comm _ _
  have hcomm2 : ⟪x t - xStar, gradient f (x t)⟫ = ⟪gradient f (x t), x t - xStar⟫ :=
    real_inner_comm _ _
  have halg : ⟪gradient f (x t), x' t⟫ + ⟪v t, Real.sqrt μ • x' t + x'' t⟫ =
      -Real.sqrt μ * ⟪gradient f (x t), x t - xStar⟫ - μ * ⟪x t - xStar, x' t⟫ -
        Real.sqrt μ * ‖x' t‖ ^ 2 := by
    rw [hv_eq]
    simp only [v, inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hcomm, hcomm2]
    rw [← mul_assoc (Real.sqrt μ) (Real.sqrt μ), hsq]
    ring
  simpa only [heavyBallEnergy_def, halg] using hfx.fun_add hv2

private lemma heavyBallEnergy_deriv_add_le {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f) (x x' : ℝ → H) (xStar : H)
    (t : ℝ) :
    (-Real.sqrt μ * ⟪gradient f (x t), x t - xStar⟫ - μ * ⟪x t - xStar, x' t⟫ -
        Real.sqrt μ * ‖x' t‖ ^ 2) +
      Real.sqrt μ * heavyBallEnergy f μ x x' xStar t ≤ 0 := by
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f (x t))) (x t) := by
    simpa only [toDual_eq_innerSL] using
      (hf1.differentiable_one (x t)).hasGradientAt.hasFDerivAt
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt hfd xStar
  have hrev : xStar - x t = -(x t - xStar) := by abel
  rw [hrev, inner_neg_right, norm_neg] at hsc
  have hgrad_le : -⟪gradient f (x t), x t - xStar⟫ ≤
      -(f (x t) - f xStar) - μ / 2 * ‖x t - xStar‖ ^ 2 := by
    linarith
  have hmul_le : -Real.sqrt μ * ⟪gradient f (x t), x t - xStar⟫ ≤
      Real.sqrt μ * (-(f (x t) - f xStar) - μ / 2 * ‖x t - xStar‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hgrad_le (Real.sqrt_nonneg μ)
    linarith
  have hnorm_exp : ‖Real.sqrt μ • (x t - xStar) + x' t‖ ^ 2 =
      μ * ‖x t - xStar‖ ^ 2 + 2 * Real.sqrt μ * ⟪x t - xStar, x' t⟫ + ‖x' t‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg μ),
      real_inner_smul_left, mul_pow, Real.sq_sqrt hμ.le]
    ring
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  rw [heavyBallEnergy_apply, hnorm_exp]
  have hid : Real.sqrt μ * (f (x t) - f xStar + (1 / 2 : ℝ) *
        (μ * ‖x t - xStar‖ ^ 2 + 2 * Real.sqrt μ * ⟪x t - xStar, x' t⟫ + ‖x' t‖ ^ 2)) =
      Real.sqrt μ * (f (x t) - f xStar) + Real.sqrt μ * (μ / 2 * ‖x t - xStar‖ ^ 2) +
        (Real.sqrt μ * Real.sqrt μ) * ⟪x t - xStar, x' t⟫ + Real.sqrt μ / 2 * ‖x' t‖ ^ 2 := by
    ring
  rw [hid, hsq]
  have hnonneg : 0 ≤ Real.sqrt μ / 2 * ‖x' t‖ ^ 2 := by positivity
  nlinarith

/-- **Pointwise exponential Lyapunov decay** for the heavy ball dynamic on an arbitrary real
Hilbert space: for any `0 < μ`, `μ`-strongly convex `C¹` objective `f`, heavy ball trajectory
`IsHeavyBallSol f μ x x' x'' t₀`, and arbitrary reference point `xStar : H`,
`heavyBallEnergy f μ x x' xStar t ≤ exp (-√μ * (t - t₀)) * heavyBallEnergy f μ x x' xStar t₀`
for all `t ≥ t₀`. -/
theorem heavyBallEnergy_exp_le {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    (hsol : IsHeavyBallSol f μ x x' x'' t₀) (xStar : H) {t : ℝ} (ht : t₀ ≤ t) :
    heavyBallEnergy f μ x x' xStar t ≤
      Real.exp (-Real.sqrt μ * (t - t₀)) * heavyBallEnergy f μ x x' xStar t₀ := by
  let E : ℝ → ℝ := heavyBallEnergy f μ x x' xStar
  let G : ℝ → ℝ := fun s ↦ Real.exp (Real.sqrt μ * s) * E s
  let E' : ℝ → ℝ := fun s ↦
    -Real.sqrt μ * ⟪gradient f (x s), x s - xStar⟫ - μ * ⟪x s - xStar, x' s⟫ -
      Real.sqrt μ * ‖x' s‖ ^ 2
  have hG_deriv : ∀ s ∈ Set.Ici t₀,
      HasDerivWithinAt G (Real.exp (Real.sqrt μ * s) * (E' s + Real.sqrt μ * E s))
        (Set.Ici t₀) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (Real.sqrt μ * u))
        (Real.exp (Real.sqrt μ * s) * Real.sqrt μ) (Set.Ici t₀) s := by
      simpa [mul_one] using
        (((hasDerivAt_id s).const_mul (Real.sqrt μ)).exp).hasDerivWithinAt
    have hE := hasDerivWithinAt_heavyBallEnergy hμ hf1 hsol xStar hs
    exact (hexp.mul hE).congr_deriv (by ring)
  have hG_cont : ContinuousOn G (Set.Ici t₀) := fun s hs ↦ (hG_deriv s hs).continuousWithinAt
  have hG_anti : AntitoneOn G (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ Real.exp (Real.sqrt μ * s) * (E' s + Real.sqrt μ * E s))
      (convex_Ici t₀) hG_cont ?_ ?_
    · exact fun s hs ↦ (hG_deriv s (interior_subset hs)).mono interior_subset
    · intro s _
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (heavyBallEnergy_deriv_add_le hμ hf hf1 x x' xStar s)
  have hle : G t ≤ G t₀ := hG_anti Set.self_mem_Ici ht ht
  have hexp_pos : 0 < Real.exp (-Real.sqrt μ * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hexp_pos.le
  have hlhs : Real.exp (-Real.sqrt μ * t) * G t = E t := by
    simp only [G]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-Real.sqrt μ * t) * G t₀ =
      Real.exp (-Real.sqrt μ * (t - t₀)) * E t₀ := by
    simp only [G]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rwa [hlhs, hrhs] at hmul

/-- At any global minimizer `xStar` of `f`, the suboptimality gap along a heavy ball trajectory is
nonnegative and bounded by `exp (-√μ * (t - t₀)) * heavyBallEnergy f μ x x' xStar t₀` for all
`t ≥ t₀`. -/
theorem sub_le_exp_mul_heavyBallEnergy_of_isMinOn {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H}
    {t₀ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    (hsol : IsHeavyBallSol f μ x x' x'' t₀) {xStar : H} (hmin : IsMinOn f Set.univ xStar)
    {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ f (x t) - f xStar ∧
      f (x t) - f xStar ≤
        Real.exp (-Real.sqrt μ * (t - t₀)) * heavyBallEnergy f μ x x' xStar t₀ := by
  have ⟨hnn, hsub⟩ := sub_le_heavyBallEnergy_of_isMinOn (μ := μ) (x := x) (x' := x') hmin t
  exact ⟨hnn, hsub.trans (heavyBallEnergy_exp_le hμ hf hf1 hsol xStar ht)⟩

end LyapunovEstimate

/-! ### Main exponential convergence theorem and strong trajectory convergence -/

private lemma sInf_range_eq_of_isMinOn {H : Type*} {f : H → ℝ} {xStar : H}
    (hmin : IsMinOn f Set.univ xStar) : sInf (Set.range f) = f xStar := by
  refine IsLeast.csInf_eq ⟨Set.mem_range_self xStar, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hmin (Set.mem_univ y)

section StrongConvThm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Exponential convergence of objective values along heavy ball trajectories**: if `0 < μ`,
`f : H → ℝ` is `μ`-strongly convex and `C¹` on a real Hilbert space `H`, and `x` solves
`x''(t) + 2 √μ x'(t) + ∇f(x(t)) = 0` on `[t₀, +∞)`, then `f` attains a unique global minimizer
`xStar` with `sInf (Set.range f) = f xStar` and `f(x(t)) - min f = O(exp (-√μ * t))` as
`t → +∞`. -/
theorem heavyBall_isBigO_exp_neg_sqrt {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    (hsol : IsHeavyBallSol f μ x x' x'' t₀) :
    (fun t ↦ f (x t) - sInf (Set.range f)) =O[Filter.atTop]
        (fun t ↦ Real.exp (-Real.sqrt μ * t)) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        (fun t ↦ f (x t) - f xStar) =O[Filter.atTop]
          (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
  obtain ⟨xStar, hmin, -⟩ :=
    ConvexTikhonov.strongConvexOn_existsUnique_isMinOn_of_continuous hμ hf hf1.continuous
  have hsInf : sInf (Set.range f) = f xStar := sInf_range_eq_of_isMinOn hmin
  have hbigO : (fun t ↦ f (x t) - f xStar) =O[Filter.atTop]
      (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
    refine Asymptotics.IsBigO.of_bound
        (Real.exp (Real.sqrt μ * t₀) * heavyBallEnergy f μ x x' xStar t₀) ?_
    rw [Filter.eventually_atTop]
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have ⟨hnn, hsub⟩ := sub_le_exp_mul_heavyBallEnergy_of_isMinOn hμ hf hf1 hsol hmin ht
    have hexp_split : Real.exp (-Real.sqrt μ * (t - t₀)) =
        Real.exp (Real.sqrt μ * t₀) * Real.exp (-Real.sqrt μ * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc f (x t) - f xStar
        ≤ Real.exp (-Real.sqrt μ * (t - t₀)) * heavyBallEnergy f μ x x' xStar t₀ := hsub
      _ = (Real.exp (Real.sqrt μ * t₀) * heavyBallEnergy f μ x x' xStar t₀) *
            Real.exp (-Real.sqrt μ * t) := by rw [hexp_split]; ring
  refine ⟨?_, xStar, hmin, hbigO⟩
  simpa only [hsInf] using hbigO

/-- **Exponential strong convergence in norm** at a global minimizer `xStar` along a heavy ball
trajectory on a real Hilbert space: `‖x(t) - xStar‖ ^ 2 = O(exp (-√μ * t))`,
`x(t) - xStar = O(exp (-(√μ / 2) * t))`, and `x(t) → xStar` as `t → +∞`. -/
theorem heavyBall_norm_sub_sq_isBigO_of_isMinOn {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    (hsol : IsHeavyBallSol f μ x x' x'' t₀) {xStar : H} (hmin : IsMinOn f Set.univ xStar) :
    (fun t ↦ ‖x t - xStar‖ ^ 2) =O[Filter.atTop] (fun t ↦ Real.exp (-Real.sqrt μ * t)) ∧
      (fun t ↦ x t - xStar) =O[Filter.atTop] (fun t ↦ Real.exp (-(Real.sqrt μ / 2) * t)) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
  let C : ℝ := 2 / μ * (Real.exp (Real.sqrt μ * t₀) * heavyBallEnergy f μ x x' xStar t₀)
  have hE0_nn : 0 ≤ heavyBallEnergy f μ x x' xStar t₀ :=
    heavyBallEnergy_nonneg_of_isMinOn hmin t₀
  have hC_nn : 0 ≤ C := by positivity
  have hsq_pt : ∀ t ≥ t₀, ‖x t - xStar‖ ^ 2 ≤ C * Real.exp (-Real.sqrt μ * t) := by
    intro t ht
    have hquad :=
      ConvexTikhonov.strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn_univ hf hmin (x t)
    have hsub := (sub_le_exp_mul_heavyBallEnergy_of_isMinOn hμ hf hf1 hsol hmin ht).2
    have hexp_split : Real.exp (-Real.sqrt μ * (t - t₀)) =
        Real.exp (Real.sqrt μ * t₀) * Real.exp (-Real.sqrt μ * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hmul := mul_le_mul_of_nonneg_left (hquad.trans hsub) (by positivity : 0 ≤ 2 / μ)
    have h2mu : 2 / μ * (μ / 2 * ‖x t - xStar‖ ^ 2) = ‖x t - xStar‖ ^ 2 := by
      field_simp [hμ.ne']
    rw [h2mu, hexp_split] at hmul
    calc ‖x t - xStar‖ ^ 2
        ≤ 2 / μ * (Real.exp (Real.sqrt μ * t₀) * Real.exp (-Real.sqrt μ * t) *
            heavyBallEnergy f μ x x' xStar t₀) := hmul
      _ = C * Real.exp (-Real.sqrt μ * t) := by simp only [C]; ring
  have hsq_bigO : (fun t ↦ ‖x t - xStar‖ ^ 2) =O[Filter.atTop]
      (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    rw [Filter.eventually_atTop]
    refine ⟨t₀, fun t ht ↦ ?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hsq_pt t ht
  have hnorm_pt : ∀ t ≥ t₀,
      ‖x t - xStar‖ ≤ Real.sqrt C * Real.exp (-(Real.sqrt μ / 2) * t) := by
    intro t ht
    have hsq_rt := Real.sqrt_le_sqrt (hsq_pt t ht)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC_nn, ← Real.exp_half] at hsq_rt
    rwa [show -Real.sqrt μ * t / 2 = -(Real.sqrt μ / 2) * t by ring] at hsq_rt
  have hnorm_bigO : (fun t ↦ x t - xStar) =O[Filter.atTop]
      (fun t ↦ Real.exp (-(Real.sqrt μ / 2) * t)) := by
    refine Asymptotics.IsBigO.of_bound (Real.sqrt C) ?_
    rw [Filter.eventually_atTop]
    refine ⟨t₀, fun t ht ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hnorm_pt t ht
  have htend : Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hexp_lim : Filter.Tendsto (fun t ↦ Real.sqrt C * Real.exp (-(Real.sqrt μ / 2) * t))
        Filter.atTop (𝓝 0) := by
      have hneg : -(Real.sqrt μ / 2) < 0 := neg_lt_zero.mpr (half_pos (Real.sqrt_pos.2 hμ))
      have harg : Filter.Tendsto (fun t ↦ -(Real.sqrt μ / 2) * t) Filter.atTop Filter.atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg hneg
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp harg).const_mul (Real.sqrt C)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim
    rw [Filter.eventually_atTop]
    exact ⟨t₀, hnorm_pt⟩
  exact ⟨hsq_bigO, hnorm_bigO, htend⟩

/-- **Existence of global minimizer with exponential strong convergence** along any heavy ball
trajectory for a `μ`-strongly convex `C¹` objective (`0 < μ`) on a real Hilbert space. -/
theorem heavyBall_tendsto_isMinOn {f : H → ℝ} {μ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    (hsol : IsHeavyBallSol f μ x x' x'' t₀) :
    ∃ xStar : H, IsMinOn f Set.univ xStar ∧
      (fun t ↦ ‖x t - xStar‖ ^ 2) =O[Filter.atTop] (fun t ↦ Real.exp (-Real.sqrt μ * t)) ∧
      (fun t ↦ x t - xStar) =O[Filter.atTop] (fun t ↦ Real.exp (-(Real.sqrt μ / 2) * t)) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
  obtain ⟨xStar, hmin, -⟩ :=
    ConvexTikhonov.strongConvexOn_existsUnique_isMinOn_of_continuous hμ hf hf1.continuous
  exact ⟨xStar, hmin, heavyBall_norm_sub_sq_isBigO_of_isMinOn hμ hf hf1 hsol hmin⟩

end StrongConvThm

/-! ### Active non-vacuity witness on nontrivial Hilbert spaces -/

section NonVacuityWitness

/-- For `0 ≤ μ`, `xStar` globally minimizes `x ↦ (μ / 2) * ‖x - xStar‖ ^ 2`. -/
theorem isMinOn_half_mul_norm_sub_sq {H : Type*} [NormedAddCommGroup H] {μ : ℝ} (hμ : 0 ≤ μ)
    (xStar : H) : IsMinOn (fun x : H ↦ μ / 2 * ‖x - xStar‖ ^ 2) Set.univ xStar := by
  intro y _
  dsimp only
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  exact mul_nonneg (by positivity) (sq_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The shifted quadratic potential `x ↦ (μ / 2) * ‖x - xStar‖ ^ 2` is `μ`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_half_mul_norm_sub_sq (μ : ℝ) (xStar : H) :
    StrongConvexOn Set.univ μ (fun x : H ↦ μ / 2 * ‖x - xStar‖ ^ 2) := by
  have hbase := TauCeti.strongConvexOn_half_mul_norm_sq (E := H) μ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hbase.2 (Set.mem_univ (x - xStar)) (Set.mem_univ (y - xStar)) ha hb hab
  have hcomb : a • (x - xStar) + b • (y - xStar) = (a • x + b • y) - xStar := by
    calc a • (x - xStar) + b • (y - xStar)
        = (a • x + b • y) - (a + b) • xStar := by module
      _ = (a • x + b • y) - xStar := by rw [hab, one_smul]
  have hdiff : (x - xStar) - (y - xStar) = x - y := by abel
  simpa only [hcomb, hdiff] using h

/-- The shifted quadratic potential `x ↦ (μ / 2) * ‖x - xStar‖ ^ 2` is of class `C¹`. -/
theorem contDiff_half_mul_norm_sub_sq (μ : ℝ) (xStar : H) :
    ContDiff ℝ 1 (fun x : H ↦ μ / 2 * ‖x - xStar‖ ^ 2) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

variable [CompleteSpace H]

/-- Gradient formula for the shifted quadratic potential `x ↦ (μ / 2) * ‖x - xStar‖ ^ 2`. -/
theorem gradient_half_mul_norm_sub_sq (μ : ℝ) (xStar x : H) :
    gradient (fun y : H ↦ μ / 2 * ‖y - xStar‖ ^ 2) x = μ • (x - xStar) := by
  have hshift : HasFDerivAt (fun y : H ↦ y - xStar) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const xStar
  have hsq : HasFDerivAt (fun y : H ↦ μ / 2 * ‖y - xStar‖ ^ 2)
      ((μ / 2) • ((2 • innerSL ℝ (x - xStar)).comp (ContinuousLinearMap.id ℝ H))) x :=
    ((hasStrictFDerivAt_norm_sq (x - xStar)).hasFDerivAt.comp x hshift).const_mul (μ / 2)
  have hfd : HasFDerivAt (fun y : H ↦ μ / 2 * ‖y - xStar‖ ^ 2) (innerSL ℝ (μ • (x - xStar))) x := by
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left]
    ring
  have hg : HasGradientAt (fun y : H ↦ μ / 2 * ‖y - xStar‖ ^ 2) (μ • (x - xStar)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    exact hfd
  exact hg.gradient

/-- The explicit critical-damping trajectory `x(t) = xStar + exp (-√μ * t) • u₀` solves the
heavy ball ODE for `f(x) = (μ / 2) * ‖x - xStar‖ ^ 2` on `[t₀, +∞)`. -/
theorem isHeavyBallSol_criticalDamping {μ : ℝ} (hμ : 0 < μ) (xStar u₀ : H) (t₀ : ℝ) :
    IsHeavyBallSol (fun x : H ↦ μ / 2 * ‖x - xStar‖ ^ 2) μ
      (fun t ↦ xStar + Real.exp (-Real.sqrt μ * t) • u₀)
      (fun t ↦ (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) • u₀)
      (fun t ↦ (μ * Real.exp (-Real.sqrt μ * t)) • u₀) t₀ := by
  refine isHeavyBallSol_iff.2 ⟨?_, ?_, ?_⟩
  · intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ -Real.sqrt μ * s) (-Real.sqrt μ) t := by
      simpa using (hasDerivAt_id t).const_mul (-Real.sqrt μ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.sqrt μ * s))
        (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) t := by
      simpa [mul_comm] using harg.exp
    exact ((hexp.smul_const u₀).const_add xStar).hasDerivWithinAt
  · intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ -Real.sqrt μ * s) (-Real.sqrt μ) t := by
      simpa using (hasDerivAt_id t).const_mul (-Real.sqrt μ)
    have hexp0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.sqrt μ * s))
        (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) t := by
      simpa [mul_comm] using harg.exp
    have hexp : HasDerivAt (fun s : ℝ ↦ -Real.sqrt μ * Real.exp (-Real.sqrt μ * s))
        ((-Real.sqrt μ) * (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t))) t :=
      hexp0.const_mul (-Real.sqrt μ)
    have hcoeff : -Real.sqrt μ * (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) =
        μ * Real.exp (-Real.sqrt μ * t) := by
      calc -Real.sqrt μ * (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t))
          = (Real.sqrt μ * Real.sqrt μ) * Real.exp (-Real.sqrt μ * t) := by ring
        _ = μ * Real.exp (-Real.sqrt μ * t) := by rw [Real.mul_self_sqrt hμ.le]
    rw [hcoeff] at hexp
    exact (hexp.smul_const u₀).hasDerivWithinAt
  · intro t _
    rw [gradient_half_mul_norm_sub_sq, add_sub_cancel_left]
    have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    calc (μ * Real.exp (-Real.sqrt μ * t)) • u₀ +
          (2 * Real.sqrt μ) • ((-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) • u₀) +
          μ • (Real.exp (-Real.sqrt μ * t) • u₀)
        = ((2 * μ - 2 * (Real.sqrt μ * Real.sqrt μ)) * Real.exp (-Real.sqrt μ * t)) • u₀ := by
          module
      _ = 0 := by rw [hsq, sub_self, zero_mul, zero_smul]

/-- Explicit dynamic critical-damping witness for any nonzero initial offset `u₀ ≠ 0`:
`f(x) = (μ / 2) * ‖x - xStar‖ ^ 2` and `x(t) = xStar + exp (-√μ * t) • u₀` satisfy all
hypotheses of `heavyBall_isBigO_exp_neg_sqrt` with a genuinely non-stationary trajectory
(`x t₀ ≠ xStar`, `x' t₀ ≠ 0`, `f xStar < f (x t₀)`). -/
theorem heavyBallSol_quadratic_witness {μ : ℝ} (hμ : 0 < μ) (xStar : H) {u₀ : H}
    (hu₀ : u₀ ≠ 0) (t₀ : ℝ) :
    let f : H → ℝ := fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2
    let x : ℝ → H := fun t ↦ xStar + Real.exp (-Real.sqrt μ * t) • u₀
    let x' : ℝ → H := fun t ↦ (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) • u₀
    let x'' : ℝ → H := fun t ↦ (μ * Real.exp (-Real.sqrt μ * t)) • u₀
    StrongConvexOn Set.univ μ f ∧ ContDiff ℝ 1 f ∧ IsHeavyBallSol f μ x x' x'' t₀ ∧
      IsMinOn f Set.univ xStar ∧ x t₀ ≠ xStar ∧ x' t₀ ≠ 0 ∧ f xStar < f (x t₀) ∧
      (fun t ↦ f (x t) - sInf (Set.range f)) =O[Filter.atTop]
        (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
  have hsc := strongConvexOn_half_mul_norm_sub_sq μ xStar
  have hc1 := contDiff_half_mul_norm_sub_sq μ xStar
  have hsol := isHeavyBallSol_criticalDamping hμ xStar u₀ t₀
  refine ⟨hsc, hc1, hsol, isMinOn_half_mul_norm_sub_sq hμ.le xStar, ?_, ?_, ?_,
    (heavyBall_isBigO_exp_neg_sqrt hμ hsc hc1 hsol).1⟩
  · intro heq
    dsimp only at heq
    have hzero : Real.exp (-Real.sqrt μ * t₀) • u₀ = 0 := by
      calc Real.exp (-Real.sqrt μ * t₀) • u₀
          = (xStar + Real.exp (-Real.sqrt μ * t₀) • u₀) - xStar := by abel
        _ = 0 := by rw [heq, sub_self]
    exact hu₀ ((smul_eq_zero.1 hzero).resolve_left (Real.exp_pos _).ne')
  · apply smul_ne_zero _ hu₀
    exact mul_ne_zero (neg_ne_zero.2 (Real.sqrt_pos.2 hμ).ne') (Real.exp_pos _).ne'
  · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_sub_cancel_left]
    have hnorm : 0 < ‖Real.exp (-Real.sqrt μ * t₀) • u₀‖ :=
      norm_pos_iff.2 (smul_ne_zero (Real.exp_pos _).ne' hu₀)
    positivity

/-- **Active non-vacuity witness on any nontrivial real Hilbert space**: for every `μ > 0`,
`xStar : H`, and `t₀ : ℝ`, there exists `u₀ ≠ 0` such that the quadratic potential
`f(x) = (μ / 2) * ‖x - xStar‖ ^ 2` and critical-damping trajectory
`x(t) = xStar + exp (-√μ * t) • u₀` jointly satisfy all hypotheses of
`heavyBall_isBigO_exp_neg_sqrt` with non-stationary initial state (`x t₀ ≠ xStar`, `x' t₀ ≠ 0`,
`f xStar < f (x t₀)`) and explicit exponential convergence. -/
theorem exists_nontrivial_heavyBallSol_witness [Nontrivial H] {μ : ℝ} (hμ : 0 < μ) (xStar : H)
    (t₀ : ℝ) :
    ∃ u₀ : H, u₀ ≠ 0 ∧
      let f : H → ℝ := fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2
      let x : ℝ → H := fun t ↦ xStar + Real.exp (-Real.sqrt μ * t) • u₀
      let x' : ℝ → H := fun t ↦ (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) • u₀
      let x'' : ℝ → H := fun t ↦ (μ * Real.exp (-Real.sqrt μ * t)) • u₀
      StrongConvexOn Set.univ μ f ∧ ContDiff ℝ 1 f ∧ IsHeavyBallSol f μ x x' x'' t₀ ∧
        IsMinOn f Set.univ xStar ∧ x t₀ ≠ xStar ∧ x' t₀ ≠ 0 ∧ f xStar < f (x t₀) ∧
        (fun t ↦ f (x t) - sInf (Set.range f)) =O[Filter.atTop]
          (fun t ↦ Real.exp (-Real.sqrt μ * t)) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  exact ⟨u₀, hu₀, heavyBallSol_quadratic_witness hμ xStar hu₀ t₀⟩

end NonVacuityWitness

end Papers.arxiv_2108_00203

end
