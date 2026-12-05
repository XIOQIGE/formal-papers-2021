module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maikel W. M. C. Bertens, Ellen M. T. Vugts,
   Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman, "Numerical
   Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics",
   arXiv:2104.11659 (v1), https://arxiv.org/abs/2104.11659, DOI:
   https://doi.org/10.1007/s42985-022-00181-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Papers.arxiv_2104_11659.MongeAmpereODE
public import Papers.arxiv_2104_11659.SplinesAndQuadrature

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Module

/-!
# Characteristic Numerical Schemes, Dynamic Step Size, and Global Convergence

Formalizes Sections 4.1–4.4 and the abstract discrete-Grönwall global convergence theorem of
Section 5.1 of Bertens et al. (`arXiv:2104.11659v1`); the coupled ODE–spline pairing table and
linear-spline order-reduction theorem live in `Papers.arxiv_2104_11659.ConvergenceRates` and
`Papers.arxiv_2104_11659.OrderReduction`.

## Main declarations

- `Papers.arxiv_2104_11659.yGridSpacing`, `Papers.arxiv_2104_11659.equidistantYGrid`,
  `Papers.arxiv_2104_11659.GridPointState`, `Papers.arxiv_2104_11659.normalizedGridLineError`:
  equidistant $y$-grid $y_j = y_{\min} + j h_y$, embeddings into $\mathbf{v}^\alpha,
  \mathbf{v}^\beta \in \mathbb{R}^6$, and normalized grid-line error $E[a]$.
- `Papers.arxiv_2104_11659.hmaForwardEulerAlpha`, `Papers.arxiv_2104_11659.hmaForwardEulerBeta`,
  `Papers.arxiv_2104_11659.approach1GridReconstruct`,
  `Papers.arxiv_2104_11659.approach2GridScalar`,
  `Papers.arxiv_2104_11659.approach1_error_le_max_family_error`,
  `Papers.arxiv_2104_11659.approach1_eq_approach2_of_spline_mem`: Forward Euler propagation along
  both characteristic families via `forwardEulerStep`, B-spline interpolation by family averaging
  (Approach 1) vs combined-node interpolation (Approach 2), uniform error preservation, and exact
  agreement on functions in the B-spline space.
- `Papers.arxiv_2104_11659.modifiedEulerTableau`, `Papers.arxiv_2104_11659.modifiedEulerStep`,
  `Papers.arxiv_2104_11659.hmaModifiedEulerStepAlpha`,
  `Papers.arxiv_2104_11659.hmaModifiedEulerStepBeta`,
  `Papers.arxiv_2104_11659.hmaClassicRK4StepAlpha`,
  `Papers.arxiv_2104_11659.hmaClassicRK4StepBeta`,
  `Papers.arxiv_2104_11659.hmaClassicRK4Alpha_eq_rk4Step`,
  `Papers.arxiv_2104_11659.hmaClassicRK4Beta_eq_rk4Step`: explicit 2-stage Modified Euler Butcher
  tableau (order 2, not order 3), cross-characteristic midpoint slope interpolation, 4-stage Classic
  RK4 with three intermediate cross-characteristic slope interpolations, and exact equivalence to
  `rk4Step`.
- `Papers.arxiv_2104_11659.invAbsCapOne`, `Papers.arxiv_2104_11659.adaptiveStepX`,
  `Papers.arxiv_2104_11659.adaptiveStepX_eq_of_ne_zero`,
  `Papers.arxiv_2104_11659.adaptiveStepX_pos_and_lt`,
  `Papers.arxiv_2104_11659.adaptiveStepX_displacement_and_enclosure`,
  `Papers.arxiv_2104_11659.adaptiveStepX_ge_of_slope_bound`: adaptive step size
  $(h_x)_i = \gamma h_y \min_j \{1, |1/a_{i,j}|, |1/b_{i,j}|\}$, strict bound $h_x < h_y$ for
  $0 < \gamma < 1$, adjacent-cell CFL enclosure $|\tilde{y}^{\alpha,\beta}_{i+1}(j) - y_j| \le
  \gamma h_y$, and lower bound $h_x \ge c h_y$ under bounded slopes.
- `Papers.arxiv_2104_11659.norm_forwardEuler_local_error_le`,
  `Papers.arxiv_2104_11659.norm_modifiedEuler_local_error_le`,
  `Papers.arxiv_2104_11659.coupled_ode_spline_global_error_le`: $\mathcal{O}(h_x^2)$ and
  $\mathcal{O}(h_x^3)$ Banach-space local truncation bounds and discrete Grönwall global
  convergence of order $\min(q_{\mathrm{ODE}}, k_{\mathrm{spl}} - 1)$.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Section 4 (`ms.tex:1295–1319`): `yGridSpacing`, `equidistantYGrid`,
  `equidistantYGrid_properties`, `GridPointState`.
- Section 4.1 (`ms.tex:1320–1636`), `\label{sec:interpolationOnFullGridLine}`:
  `hmaForwardEulerAlpha`, `hmaForwardEulerBeta`, `hmaForwardEulerAlpha_components`,
  `hmaForwardEulerBeta_components`, `approach1Average`, `approach1GridReconstruct`,
  `approach2GridScalar`, `approach1_error_le_max_family_error`,
  `approach1_eq_approach2_of_spline_mem`, `norm_forwardEuler_local_error_le`.
- Section 4.2 (`ms.tex:1637–1660`),
  `\label{eqn:modifiedEulerFullStep}`: `modifiedEulerTableau`,
  `modifiedEulerTableau_order_and_structure`, `modifiedEulerStep`, `modifiedEulerStep_eq_stageOut`,
  `hmaModifiedEulerPredictorAlpha`, `hmaModifiedEulerPredictorBeta`,
  `hmaModifiedEulerStepAlpha`, `hmaModifiedEulerStepBeta`,
  `hmaModifiedEulerAlpha_eq_modifiedEulerStep`, `norm_modifiedEuler_local_error_le`.
- Section 4.3 (`ms.tex:1661–1713`), `\label{sec:RungeKuttaMethod}`:
  `hmaClassicRK4StepAlpha`, `hmaClassicRK4StepBeta`, `hmaClassicRK4Alpha_eq_rk4Step`,
  `hmaClassicRK4Beta_eq_rk4Step`.
- Section 4.4 (`ms.tex:1723–1744`), `\label{eqn:h_xAdaptive}`:
  `charLateralDisplacement`, `invAbsCapOne`, `adaptiveStepX`, `adaptiveStepX_eq_of_ne_zero`,
  `adaptiveStepX_pos_and_lt`, `adaptiveStepX_displacement_and_enclosure`,
  `adaptiveStepX_ge_of_slope_bound`.
- Section 5.1 (`ms.tex:2071–2166`),
  `\label{sec:RK4}`: `normalizedGridLineError`, `normalizedGridLineError_bounds`,
  `coupled_ode_spline_global_error_le`.
-/

public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2104_11659

/-! ### 1. Equidistant $y$-Grid, Grid-Line State, and Normalized Error Metric -/

/-- Uniform $y$-grid spacing $h_y = (y_{\max} - y_{\min}) / (N_y - 1)$. -/
noncomputable def yGridSpacing (ymin ymax : ℝ) (Ny : ℕ) : ℝ :=
  (ymax - ymin) / ((Ny : ℝ) - 1)

@[simp, grind =]
lemma yGridSpacing_apply (ymin ymax : ℝ) (Ny : ℕ) :
    yGridSpacing ymin ymax Ny = (ymax - ymin) / ((Ny : ℝ) - 1) := by rfl

/-- Equidistant $y$-grid points $y_j = y_{\min} + j h_y$ for $N_y = n + 2 \ge 2$ indexed on
`Fin (n + 2)` ($0$-indexed counterpart of $j = 1, \dots, N_y$). -/
noncomputable def equidistantYGrid (ymin ymax : ℝ) (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  ymin + (j : ℝ) * yGridSpacing ymin ymax (n + 2)

@[simp, grind =]
lemma equidistantYGrid_apply (ymin ymax : ℝ) (n : ℕ) (j : Fin (n + 2)) :
    equidistantYGrid ymin ymax n j = ymin + (j : ℝ) * yGridSpacing ymin ymax (n + 2) := by rfl

/-- Basic geometric properties of `yGridSpacing` and `equidistantYGrid`: positive spacing, exact
endpoint hits $y_0 = y_{\min}$ and $y_{n+1} = y_{\max}$, uniform adjacent step $h_y$, and strict
monotonicity. -/
theorem equidistantYGrid_properties {ymin ymax : ℝ} (h : ymin < ymax) (n : ℕ) :
    0 < yGridSpacing ymin ymax (n + 2) ∧
      equidistantYGrid ymin ymax n 0 = ymin ∧
      equidistantYGrid ymin ymax n (Fin.last (n + 1)) = ymax ∧
      (∀ j : Fin (n + 1),
        equidistantYGrid ymin ymax n j.succ - equidistantYGrid ymin ymax n j.castSucc =
          yGridSpacing ymin ymax (n + 2)) ∧
      StrictMono (equidistantYGrid ymin ymax n) := by
  have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hpos : 0 < yGridSpacing ymin ymax (n + 2) := by
    rw [yGridSpacing_apply]
    exact div_pos (sub_pos.mpr h) hden
  refine ⟨hpos, by simp, ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [equidistantYGrid_apply, yGridSpacing_apply, Fin.val_last]
    have hne : ((n + 2 : ℕ) : ℝ) - 1 ≠ 0 := ne_of_gt hden
    have heq : ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [heq, mul_div_cancel₀ _ hne]
    ring
  · rw [equidistantYGrid_apply, equidistantYGrid_apply, Fin.val_succ, Fin.val_castSucc]
    push_cast; ring
  · rw [equidistantYGrid_apply, equidistantYGrid_apply]
    have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith [mul_lt_mul_of_pos_right hijR hpos]

/-- Discrete solution tuple $(u, p, q, a, b)$ stored at a grid node $(x_i, y_j)$. -/
@[ext]
structure GridPointState where
  /-- Approximated solution value $u_{i,j}$. -/
  u : ℝ
  /-- Approximated $x$-derivative $p_{i,j}$. -/
  p : ℝ
  /-- Approximated $y$-derivative $q_{i,j}$. -/
  q : ℝ
  /-- Approximated $\alpha$-characteristic slope $a_{i,j}$. -/
  a : ℝ
  /-- Approximated $\beta$-characteristic slope $b_{i,j}$. -/
  b : ℝ

/-- Embed a `GridPointState` at $(x, y)$ into $\mathbf{v}^\alpha = (x, y, u, p, q, b)$. -/
def GridPointState.toAlphaState (x y : ℝ) (g : GridPointState) : CharState :=
  ![x, y, g.u, g.p, g.q, g.b]

@[simp, grind =]
lemma GridPointState.toAlphaState_apply (x y : ℝ) (g : GridPointState) :
    g.toAlphaState x y = ![x, y, g.u, g.p, g.q, g.b] := by rfl

/-- Embed a `GridPointState` at $(x, y)$ into $\mathbf{v}^\beta = (x, y, u, p, q, a)$. -/
def GridPointState.toBetaState (x y : ℝ) (g : GridPointState) : CharState :=
  ![x, y, g.u, g.p, g.q, g.a]

@[simp, grind =]
lemma GridPointState.toBetaState_apply (x y : ℝ) (g : GridPointState) :
    g.toBetaState x y = ![x, y, g.u, g.p, g.q, g.a] := by rfl

/-- Normalized maximum grid-line error
$E[a] = \max_{j = 1, \dots, N_y} \frac{1}{N_y} |a(x_{N_x}, y_j) - a_{N_x, j}|$ (`ms.tex:2077`). -/
noncomputable def normalizedGridLineError {m : ℕ} (exact approx : Fin (m + 1) → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |exact j - approx j|) / (m + 1 : ℝ)

@[simp, grind =]
lemma normalizedGridLineError_apply {m : ℕ} (exact approx : Fin (m + 1) → ℝ) :
    normalizedGridLineError exact approx =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |exact j - approx j|) / (m + 1 : ℝ) := by rfl

/-- Non-negativity and pointwise bound for `normalizedGridLineError`. -/
theorem normalizedGridLineError_bounds {m : ℕ} (exact approx : Fin (m + 1) → ℝ)
    {ε : ℝ} (hpt : ∀ j, |exact j - approx j| ≤ ε) :
    0 ≤ normalizedGridLineError exact approx ∧
      normalizedGridLineError exact approx ≤ ε / (m + 1 : ℝ) := by
  rw [normalizedGridLineError_apply]
  have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |exact j - approx j| :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |exact j - approx j|) (Finset.mem_univ (0 : Fin (m + 1))))
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |exact j - approx j|) ≤ ε :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hpt j
  exact ⟨div_nonneg hsup_nonneg hpos.le, div_le_div_of_nonneg_right hsup_le hpos.le⟩

/-! ### 2. Section 4.1: Forward Euler Characteristic Scheme and Approaches 1 vs 2 -/

/-- One Forward Euler step along an $\alpha$-characteristic:
$\widetilde{\mathbf{v}}^\alpha_{i+1}(j) = \mathbf{v}^\alpha_{i,j} + h_x
\mathbf{g}^\alpha(\mathbf{v}^\alpha_{i,j}, a_{i,j})$, defined via `forwardEulerStep`. -/
noncomputable def hmaForwardEulerAlpha (f : ℝ × ℝ → ℝ) (hx : ℝ) (vα : CharState) (a : ℝ) :
    CharState :=
  forwardEulerStep (fun w ↦ hmaRhsAlpha f w a) hx vα

@[simp, grind =]
lemma hmaForwardEulerAlpha_apply (f : ℝ × ℝ → ℝ) (hx : ℝ) (vα : CharState) (a : ℝ) :
    hmaForwardEulerAlpha f hx vα a = vα + hx • hmaRhsAlpha f vα a := by rfl

/-- One Forward Euler step along a $\beta$-characteristic:
$\widetilde{\mathbf{v}}^\beta_{i+1}(j) = \mathbf{v}^\beta_{i,j} + h_x
\mathbf{g}^\beta(\mathbf{v}^\beta_{i,j}, b_{i,j})$, defined via `forwardEulerStep`. -/
noncomputable def hmaForwardEulerBeta (f : ℝ × ℝ → ℝ) (hx : ℝ) (vβ : CharState) (b : ℝ) :
    CharState :=
  forwardEulerStep (fun w ↦ hmaRhsBeta f w b) hx vβ

@[simp, grind =]
lemma hmaForwardEulerBeta_apply (f : ℝ × ℝ → ℝ) (hx : ℝ) (vβ : CharState) (b : ℝ) :
    hmaForwardEulerBeta f hx vβ b = vβ + hx • hmaRhsBeta f vβ b := by rfl

/-- Componentwise equations of `hmaForwardEulerAlpha` departing from `(x, y)` with `g :
GridPointState`, proving $x_{i+1} = x_i + h_x$, $\tilde{y}^\alpha_{i+1}(j) = y_j + h_x a_{i,j}$,
and the discrete $\alpha$-updates for $(u, p, q, b)$. -/
theorem hmaForwardEulerAlpha_components (f : ℝ × ℝ → ℝ) (hx x y : ℝ) (g : GridPointState) :
    let v := hmaForwardEulerAlpha f hx (g.toAlphaState x y) g.a
    v 0 = x + hx ∧
      v 1 = y + hx * g.a ∧
      v 2 = g.u + hx * (g.p + g.a * g.q) ∧
      v 3 = g.p - hx * g.a * f (x, y) ∧
      v 4 = g.q + hx * f (x, y) ∧
      v 5 = g.b + hx * ((g.b - g.a) / (2 * f (x, y)) *
        (partialX f (x, y) + g.b * partialY f (x, y))) := by
  intro v
  dsimp only [v]
  rw [hmaForwardEulerAlpha_apply, GridPointState.toAlphaState_apply, hmaRhsAlpha_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp
  · simp

/-- Componentwise equations of `hmaForwardEulerBeta` departing from `(x, y)` with `g :
GridPointState`, proving $x_{i+1} = x_i + h_x$, $\tilde{y}^\beta_{i+1}(j) = y_j + h_x b_{i,j}$,
and the discrete $\beta$-updates for $(u, p, q, a)$. -/
theorem hmaForwardEulerBeta_components (f : ℝ × ℝ → ℝ) (hx x y : ℝ) (g : GridPointState) :
    let v := hmaForwardEulerBeta f hx (g.toBetaState x y) g.b
    v 0 = x + hx ∧
      v 1 = y + hx * g.b ∧
      v 2 = g.u + hx * (g.p + g.b * g.q) ∧
      v 3 = g.p + hx * g.b * f (x, y) ∧
      v 4 = g.q - hx * f (x, y) ∧
      v 5 = g.a + hx * ((g.a - g.b) / (2 * f (x, y)) *
        (partialX f (x, y) + g.a * partialY f (x, y))) := by
  intro v
  dsimp only [v]
  rw [hmaForwardEulerBeta_apply, GridPointState.toBetaState_apply, hmaRhsBeta_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp

/-- Symmetric family-averaging formula $u_{i+1, j} = (u_{i+1, j}^\alpha + u_{i+1, j}^\beta) / 2$ of
Approach 1 (`ms.tex:1452`). -/
noncomputable def approach1Average (valAlpha valBeta : ℝ) : ℝ :=
  (valAlpha + valBeta) / 2

@[simp, grind =]
lemma approach1Average_apply (valAlpha valBeta : ℝ) :
    approach1Average valAlpha valBeta = (valAlpha + valBeta) / 2 := by rfl

/-- Approach 1 grid-point reconstruction from arrived characteristic states
`vAlpha, vBeta : Fin (s + 1) → CharState` using separate clamped B-spline collocation on the
arrived $\alpha$-nodes `vAlpha · 1` and $\beta$-nodes `vBeta · 1`, averaging $(u, p, q)$ and
reading $b$ from $\alpha$ and $a$ from $\beta$ (`ms.tex:1447–1485`). -/
noncomputable def approach1GridReconstruct {p s : ℕ}
    (uα uβ : Fin (s + p + 2) → ℝ) (vAlpha vBeta : Fin (s + 1) → CharState) (yEval : ℝ) :
    GridPointState :=
  let yα : Fin (s + 1) → ℝ := fun k ↦ vAlpha k 1
  let yβ : Fin (s + 1) → ℝ := fun k ↦ vBeta k 1
  let uValα := collocationSplineVec uα yα (fun k ↦ vAlpha k 2) yEval
  let uValβ := collocationSplineVec uβ yβ (fun k ↦ vBeta k 2) yEval
  let pValα := collocationSplineVec uα yα (fun k ↦ vAlpha k 3) yEval
  let pValβ := collocationSplineVec uβ yβ (fun k ↦ vBeta k 3) yEval
  let qValα := collocationSplineVec uα yα (fun k ↦ vAlpha k 4) yEval
  let qValβ := collocationSplineVec uβ yβ (fun k ↦ vBeta k 4) yEval
  let bNext := collocationSplineVec uα yα (fun k ↦ vAlpha k 5) yEval
  let aNext := collocationSplineVec uβ yβ (fun k ↦ vBeta k 5) yEval
  ⟨approach1Average uValα uValβ, approach1Average pValα pValβ, approach1Average qValα qValβ,
    aNext, bNext⟩

/-- Approach 2 scalar reconstruction by clamped B-spline collocation over a combined
`(2 * s + 2)`-point characteristic arrival set (`ms.tex:1465–1470`). -/
noncomputable def approach2GridScalar {p s : ℕ}
    (uComb : Fin ((2 * s + 1) + p + 2) → ℝ)
    (tComb valsComb : Fin (2 * s + 1 + 1) → ℝ) (yEval : ℝ) : ℝ :=
  collocationSplineVec uComb tComb valsComb yEval

/-- Averaging error bound for Approach 1: if $|u^\alpha - u| \le \varepsilon_\alpha$ and
$|u^\beta - u| \le \varepsilon_\beta$, then $|(u^\alpha + u^\beta)/2 - u| \le
(\varepsilon_\alpha + \varepsilon_\beta) / 2 \le \max(\varepsilon_\alpha, \varepsilon_\beta)$. -/
theorem approach1_error_le_max_family_error {uα uβ u εα εβ : ℝ}
    (hα : |uα - u| ≤ εα) (hβ : |uβ - u| ≤ εβ) :
    |approach1Average uα uβ - u| ≤ (εα + εβ) / 2 ∧
      (εα + εβ) / 2 ≤ max εα εβ := by
  rw [approach1Average_apply]
  have hsplit : (uα + uβ) / 2 - u = ((uα - u) + (uβ - u)) / 2 := by ring
  have h1 : |(uα + uβ) / 2 - u| ≤ (εα + εβ) / 2 := by
    rw [hsplit, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hα hβ)) (by positivity)
  exact ⟨h1, by linarith [le_max_left εα εβ, le_max_right εα εβ]⟩

private lemma collocationSpline_eq_of_mem {p m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    {t : Fin (m + 1) → ℝ} (ht : StrictMono t) {U : ℝ → ℝ}
    (hU : U ∈ BSpline.finClampedSplineSpace (clampedAvgKnots p t)) :
    collocationSpline (clampedAvgKnots p t) t U = U := by
  let u := clampedAvgKnots p t
  obtain ⟨_, ⟨w, _, huniq⟩, hmem, hinterp⟩ := existsUnique_collocationSpline hp
    (isClampedFinKnot_clampedAvgKnots hp hpm ht)
    (hasInteriorMultLe_clampedAvgKnots hp ht) ht rfl rfl
    (clampedAvgKnots_schoenbergWhitney hp ht) U
  rw [BSpline.mem_finClampedSplineSpace_iff] at hU hmem
  obtain ⟨c, hc⟩ := hU
  obtain ⟨c', hc'⟩ := hmem
  have hcw : c = w := huniq c <| funext fun j ↦ by
    rw [hc]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hc'w : c' = w := huniq c' <| funext fun j ↦ by
    rw [← hinterp j, hc']
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hc', hc, hc'w, hcw]

/-- Exact equivalence of Approach 1 and Approach 2 with `clampedAvgKnots` on any target profile
$U : \mathbb{R} \to \mathbb{R}$ belonging to the single-family and combined clamped B-spline
spaces: both reconstruct $U(y_{\mathrm{eval}})$ identically. -/
theorem approach1_eq_approach2_of_spline_mem {p s : ℕ} (hp : 1 ≤ p) (hps : p ≤ s)
    {tα tβ : Fin (s + 1) → ℝ} {tComb : Fin (2 * s + 1 + 1) → ℝ} {U : ℝ → ℝ}
    (htα : StrictMono tα) (htβ : StrictMono tβ) (htComb : StrictMono tComb)
    (hUα : U ∈ BSpline.finClampedSplineSpace (clampedAvgKnots p tα))
    (hUβ : U ∈ BSpline.finClampedSplineSpace (clampedAvgKnots p tβ))
    (hUc : U ∈ BSpline.finClampedSplineSpace (clampedAvgKnots p tComb))
    (yEval : ℝ) :
    let uα := clampedAvgKnots p tα
    let uβ := clampedAvgKnots p tβ
    let uComb := clampedAvgKnots p tComb
    approach1Average
        (collocationSplineVec uα tα (fun i ↦ U (tα i)) yEval)
        (collocationSplineVec uβ tβ (fun i ↦ U (tβ i)) yEval) = U yEval ∧
      approach2GridScalar uComb tComb (fun i ↦ U (tComb i)) yEval = U yEval := by
  intro uα uβ uComb
  have hps2 : p ≤ 2 * s + 1 := by omega
  have hvalα := congr_fun (collocationSpline_eq_of_mem hp hps htα hUα) yEval
  have hvalβ := congr_fun (collocationSpline_eq_of_mem hp hps htβ hUβ) yEval
  have hvalc := congr_fun (collocationSpline_eq_of_mem hp hps2 htComb hUc) yEval
  simp only [approach2GridScalar, collocationSplineVec_comp, uα, uβ, uComb, hvalα, hvalβ, hvalc,
    approach1Average_apply, and_true]
  ring

/-! ### 3. Sections 4.2 & 4.3: Modified Euler and Classic 4-Stage Runge–Kutta Schemes -/

/-- Explicit 2-stage Modified Euler (explicit midpoint) `ButcherTableau 2` with
$A = \begin{pmatrix} 0 & 0 \\ 1/2 & 0 \end{pmatrix}$, $b = (0, 1)$, $c = (0, 1/2)$. -/
noncomputable def modifiedEulerTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
  nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2

/-- `modifiedEulerTableau` is explicit, node-consistent, and satisfies all order-2 Butcher
conditions while violating the order-3 Butcher conditions. -/
theorem modifiedEulerTableau_order_and_structure :
    modifiedEulerTableau.IsExplicit ∧
      modifiedEulerTableau.IsNodeConsistent ∧
      modifiedEulerTableau.IsOrderTwo ∧
      ¬ modifiedEulerTableau.IsOrderThree := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ButcherTableau.isExplicit_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [modifiedEulerTableau]
  · rw [ButcherTableau.isNodeConsistent_iff]
    intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num [modifiedEulerTableau]
  · rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
    simp only [Fin.sum_univ_two]
    norm_num [modifiedEulerTableau]
  · rw [ButcherTableau.isOrderThree_iff]
    simp only [Fin.sum_univ_two]
    norm_num [modifiedEulerTableau]

/-- Autonomous explicit Modified Euler one-step map $y_0 + h F(y_0 + \frac{h}{2} F(y_0))$. -/
noncomputable def modifiedEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (h : ℝ) (y₀ : E) : E :=
  y₀ + h • F (y₀ + (h / 2) • F y₀)

@[simp, grind =]
lemma modifiedEulerStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (h : ℝ) (y₀ : E) :
    modifiedEulerStep F h y₀ = y₀ + h • F (y₀ + (h / 2) • F y₀) := by rfl

/-- Stage-solution and readout equivalence between `modifiedEulerStep` and
`modifiedEulerTableau`. -/
theorem modifiedEulerStep_eq_stageOut {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (h : ℝ) (y₀ : E) :
    let Y : Fin 2 → E := ![y₀, y₀ + (h / 2) • F y₀]
    modifiedEulerTableau.IsStageSolution F h y₀ Y ∧
      modifiedEulerStep F h y₀ = modifiedEulerTableau.stageOut F h y₀ Y := by
  intro Y
  refine ⟨?_, ?_⟩
  · rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    rw [Fin.sum_univ_two]
    fin_cases i
    · simp [Y, modifiedEulerTableau]
    · simp only [Fin.mk_one, Fin.isValue, Y, modifiedEulerTableau, Matrix.of_apply, Fin.val_one,
        Fin.val_zero, zero_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
      rw [mul_one_div]
  · rw [modifiedEulerStep_apply, ButcherTableau.stageOut_apply, Fin.sum_univ_two]
    simp [Y, modifiedEulerTableau]

/-- Half-step Modified Euler predictor $\widetilde{\mathbf{v}}^\alpha_{i+1/2}(j) =
\mathbf{v}^\alpha_{i,j} + \frac{h_x}{2} \mathbf{g}^\alpha(\mathbf{v}^\alpha_{i,j}, a_{i,j})$
(`ms.tex:1644`). -/
noncomputable def hmaModifiedEulerPredictorAlpha (f : ℝ × ℝ → ℝ) (hx : ℝ)
    (vα : CharState) (a : ℝ) : CharState :=
  forwardEulerStep (fun w ↦ hmaRhsAlpha f w a) (hx / 2) vα

/-- Half-step Modified Euler predictor $\widetilde{\mathbf{v}}^\beta_{i+1/2}(j) =
\mathbf{v}^\beta_{i,j} + \frac{h_x}{2} \mathbf{g}^\beta(\mathbf{v}^\beta_{i,j}, b_{i,j})$
(`ms.tex:1644`). -/
noncomputable def hmaModifiedEulerPredictorBeta (f : ℝ × ℝ → ℝ) (hx : ℝ)
    (vβ : CharState) (b : ℝ) : CharState :=
  forwardEulerStep (fun w ↦ hmaRhsBeta f w b) (hx / 2) vβ

/-- Full Modified Euler $\alpha$-step using the cross-interpolated midpoint slope $a_{i+1/2, j}$
(`ms.tex:1655`). -/
noncomputable def hmaModifiedEulerStepAlpha (f : ℝ × ℝ → ℝ) (hx : ℝ)
    (vα : CharState) (a aMid : ℝ) : CharState :=
  vα + hx • hmaRhsAlpha f (hmaModifiedEulerPredictorAlpha f hx vα a) aMid

/-- Full Modified Euler $\beta$-step using the cross-interpolated midpoint slope $b_{i+1/2, j}$
(`ms.tex:1656`). -/
noncomputable def hmaModifiedEulerStepBeta (f : ℝ × ℝ → ℝ) (hx : ℝ)
    (vβ : CharState) (b bMid : ℝ) : CharState :=
  vβ + hx • hmaRhsBeta f (hmaModifiedEulerPredictorBeta f hx vβ b) bMid

/-- When the cross-characteristic slope is supplied by a state-dependent slope field $A(x, y)$,
`hmaModifiedEulerStepAlpha` coincides with `modifiedEulerStep`. -/
theorem hmaModifiedEulerAlpha_eq_modifiedEulerStep (f : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (hx : ℝ) (vα : CharState) :
    let F : CharState → CharState := fun w ↦ hmaRhsAlpha f w (A (w 0, w 1))
    let vHalf := hmaModifiedEulerPredictorAlpha f hx vα (A (vα 0, vα 1))
    hmaModifiedEulerStepAlpha f hx vα (A (vα 0, vα 1)) (A (vHalf 0, vHalf 1)) =
      modifiedEulerStep F hx vα := by
  rfl

/-- Classic 4-stage Runge–Kutta $\alpha$-characteristic step with three cross-interpolated slopes
`aTildeHalf`, `aHatHalf`, and `aHatFull` (`ms.tex:1667–1697`). -/
noncomputable def hmaClassicRK4StepAlpha (f : ℝ × ℝ → ℝ) (hx : ℝ) (vα : CharState)
    (a aTildeHalf aHatHalf aHatFull : ℝ) : CharState :=
  let k1 := hmaRhsAlpha f vα a
  let vTildeHalf := vα + (hx / 2) • k1
  let k2 := hmaRhsAlpha f vTildeHalf aTildeHalf
  let vHatHalf := vα + (hx / 2) • k2
  let k3 := hmaRhsAlpha f vHatHalf aHatHalf
  let vHatFull := vα + hx • k3
  let k4 := hmaRhsAlpha f vHatFull aHatFull
  vα + (hx / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4)

/-- Classic 4-stage Runge–Kutta $\beta$-characteristic step with three cross-interpolated slopes
`bTildeHalf`, `bHatHalf`, and `bHatFull` (`ms.tex:1667–1709`). -/
noncomputable def hmaClassicRK4StepBeta (f : ℝ × ℝ → ℝ) (hx : ℝ) (vβ : CharState)
    (b bTildeHalf bHatHalf bHatFull : ℝ) : CharState :=
  let k1 := hmaRhsBeta f vβ b
  let vTildeHalf := vβ + (hx / 2) • k1
  let k2 := hmaRhsBeta f vTildeHalf bTildeHalf
  let vHatHalf := vβ + (hx / 2) • k2
  let k3 := hmaRhsBeta f vHatHalf bHatHalf
  let vHatFull := vβ + hx • k3
  let k4 := hmaRhsBeta f vHatFull bHatFull
  vβ + (hx / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4)

/-- Exact equivalence between `hmaClassicRK4StepAlpha` and `PaperLib`'s `rk4Step` when the
cross-characteristic slope is evaluated from a planar slope field $A(x, y)$. -/
theorem hmaClassicRK4Alpha_eq_rk4Step (f : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (hx x₀ : ℝ) (vα : CharState) :
    let F : CharState → CharState := fun w ↦ hmaRhsAlpha f w (A (w 0, w 1))
    let v1 := vα + (hx / 2) • F vα
    let v2 := vα + (hx / 2) • F v1
    let v3 := vα + hx • F v2
    hmaClassicRK4StepAlpha f hx vα (A (vα 0, vα 1)) (A (v1 0, v1 1))
        (A (v2 0, v2 1)) (A (v3 0, v3 1)) =
      rk4Step (fun _ ↦ F) hx x₀ vα := by
  intro F v1 v2 v3
  rw [rk4Step_eq_add_div_six_smul]
  rfl

/-- Exact equivalence between `hmaClassicRK4StepBeta` and `PaperLib`'s `rk4Step` when the
cross-characteristic slope is evaluated from a planar slope field $B(x, y)$. -/
theorem hmaClassicRK4Beta_eq_rk4Step (f : ℝ × ℝ → ℝ) (B : ℝ × ℝ → ℝ)
    (hx x₀ : ℝ) (vβ : CharState) :
    let F : CharState → CharState := fun w ↦ hmaRhsBeta f w (B (w 0, w 1))
    let v1 := vβ + (hx / 2) • F vβ
    let v2 := vβ + (hx / 2) • F v1
    let v3 := vβ + hx • F v2
    hmaClassicRK4StepBeta f hx vβ (B (vβ 0, vβ 1)) (B (v1 0, v1 1))
        (B (v2 0, v2 1)) (B (v3 0, v3 1)) =
      rk4Step (fun _ ↦ F) hx x₀ vβ := by
  intro F v1 v2 v3
  rw [rk4Step_eq_add_div_six_smul]
  rfl

/-! ### 4. Section 4.4: Dynamic Step Size Control and CFL Adjacent-Cell Enclosure -/

/-- Lateral characteristic displacement $\Delta y = |s| h_x$ over step $h_x \ge 0$ (`ms.tex:1731`).
-/
noncomputable def charLateralDisplacement (slope hx : ℝ) : ℝ :=
  |slope| * hx

@[simp, grind =]
lemma charLateralDisplacement_apply (slope hx : ℝ) :
    charLateralDisplacement slope hx = |slope| * hx := by rfl

/-- For non-negative step $h_x \ge 0$, the absolute lateral shift $|(y + h_x \cdot \mathrm{slope}) -
y|$ equals `charLateralDisplacement slope hx`. -/
theorem charLateralDisplacement_eq_abs_sub {y slope hx : ℝ} (hhx : 0 ≤ hx) :
    |y + hx * slope - y| = charLateralDisplacement slope hx := by
  have h1 : y + hx * slope - y = slope * hx := by ring
  rw [h1, abs_mul, abs_of_nonneg hhx, charLateralDisplacement]

/-- Slope-cap factor $\min(1, |1/s|)$ interpreted in $[0, \infty]$ so that a horizontal
characteristic ($s = 0$, where $\Delta y = 0 \le h_y$ for every $h_x$) evaluates to $1$ rather than
collapsing the step size via totalized division by zero. -/
noncomputable def invAbsCapOne (s : ℝ) : ℝ :=
  if s = 0 then 1 else min 1 |1 / s|

@[simp, grind =]
lemma invAbsCapOne_zero : invAbsCapOne 0 = 1 := by simp [invAbsCapOne]

@[simp, grind =]
lemma invAbsCapOne_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    invAbsCapOne s = min 1 |1 / s| := by simp [invAbsCapOne, hs]

private lemma invAbsCapOne_bounds (s : ℝ) :
    0 < invAbsCapOne s ∧ invAbsCapOne s ≤ 1 ∧ |s| * invAbsCapOne s ≤ 1 := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [invAbsCapOne_of_ne_zero hs]
    have hpos : 0 < |1 / s| := abs_pos.mpr (one_div_ne_zero hs)
    refine ⟨lt_min zero_lt_one hpos, min_le_left 1 _, ?_⟩
    calc
      |s| * min 1 |1 / s| ≤ |s| * |1 / s| :=
        mul_le_mul_of_nonneg_left (min_le_right 1 _) (abs_nonneg s)
      _ = 1 := by rw [one_div, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hs)]

/-- Adaptive step size $(h_x)_i = \gamma h_y \min_{j} \{1, |1 / a_{i,j}|, |1 / b_{i,j}|\}$
(`ms.tex:1741`). -/
noncomputable def adaptiveStepX {N : ℕ} (γ hy : ℝ) (a b : Fin (N + 1) → ℝ) : ℝ :=
  γ * hy * Finset.univ.inf' Finset.univ_nonempty
    fun j ↦ min (invAbsCapOne (a j)) (invAbsCapOne (b j))

/-- When all characteristic slopes on grid line $i$ are nonzero, `adaptiveStepX` coincides verbatim
with $\gamma h_y \min_j \{1, |1/a_j|, |1/b_j|\}$ (`ms.tex:1741`). -/
theorem adaptiveStepX_eq_of_ne_zero {N : ℕ} (γ hy : ℝ) {a b : Fin (N + 1) → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) :
    adaptiveStepX γ hy a b =
      γ * hy * Finset.univ.inf' Finset.univ_nonempty
        fun j ↦ min 1 (min |1 / a j| |1 / b j|) := by
  unfold adaptiveStepX
  congr 1
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [invAbsCapOne_of_ne_zero (ha j), invAbsCapOne_of_ne_zero (hb j)]
  simp [min_assoc, min_left_comm]

/-- Positivity and upper bounds of `adaptiveStepX`, including strict inequality $h_x < h_y$ for
$0 \le \gamma < 1$ (such as the paper's default $\gamma = 0.95 = 19/20$, `ms.tex:1743`). -/
theorem adaptiveStepX_pos_and_lt {N : ℕ} {γ hy : ℝ} (a b : Fin (N + 1) → ℝ)
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hhy : 0 < hy) :
    0 < adaptiveStepX γ hy a b ∧
      adaptiveStepX γ hy a b ≤ γ * hy ∧
      adaptiveStepX γ hy a b < hy := by
  let m := Finset.univ.inf' Finset.univ_nonempty
    fun j ↦ min (invAbsCapOne (a j)) (invAbsCapOne (b j))
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
      lt_min (invAbsCapOne_bounds (a j)).1 (invAbsCapOne_bounds (b j)).1
  have hm_le : m ≤ 1 :=
    (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (N + 1)))).trans
      ((min_le_left _ _).trans (invAbsCapOne_bounds (a 0)).2.1)
  have hle : adaptiveStepX γ hy a b ≤ γ * hy :=
    mul_le_of_le_one_right (mul_pos hγ_pos hhy).le hm_le
  exact ⟨by change 0 < γ * hy * m; positivity, hle, by nlinarith⟩

/-- **Characteristic CFL displacement and adjacent-cell enclosure** (`ms.tex:138, 1731–1743`):
for $0 \le \gamma \le 1$ and $0 \le h_y$, every Forward Euler characteristic departing from
$(x_i, y_j)$ with step $h_x = \text{adaptiveStepX}(\gamma, h_y, a, b)$ moves by at most
$\gamma h_y \le h_y$ in $y$, so $\tilde{y}^{\alpha,\beta}_{i+1}(j) \in [y_j - h_y, y_j + h_y]$. -/
theorem adaptiveStepX_displacement_and_enclosure {N : ℕ} {γ hy : ℝ}
    (y a b : Fin (N + 1) → ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hhy : 0 ≤ hy) (j : Fin (N + 1)) :
    let hx := adaptiveStepX γ hy a b
    |a j| * hx ≤ γ * hy ∧
      |b j| * hx ≤ γ * hy ∧
      y j + hx * a j ∈ Set.Icc (y j - hy) (y j + hy) ∧
      y j + hx * b j ∈ Set.Icc (y j - hy) (y j + hy) := by
  intro hx
  have hinf_a : Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ min (invAbsCapOne (a k)) (invAbsCapOne (b k))) ≤ invAbsCapOne (a j) :=
    (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _)
  have hinf_b : Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ min (invAbsCapOne (a k)) (invAbsCapOne (b k))) ≤ invAbsCapOne (b j) :=
    (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _)
  have ha_le : |a j| * hx ≤ γ * hy := by
    calc
      |a j| * hx = γ * hy * (|a j| * Finset.univ.inf' Finset.univ_nonempty
          fun k ↦ min (invAbsCapOne (a k)) (invAbsCapOne (b k))) := by
        dsimp only [hx, adaptiveStepX]; ring
      _ ≤ γ * hy * (|a j| * invAbsCapOne (a j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinf_a (abs_nonneg _))
          (mul_nonneg hγ0 hhy)
      _ ≤ γ * hy * 1 :=
        mul_le_mul_of_nonneg_left (invAbsCapOne_bounds (a j)).2.2 (mul_nonneg hγ0 hhy)
      _ = γ * hy := mul_one _
  have hb_le : |b j| * hx ≤ γ * hy := by
    calc
      |b j| * hx = γ * hy * (|b j| * Finset.univ.inf' Finset.univ_nonempty
          fun k ↦ min (invAbsCapOne (a k)) (invAbsCapOne (b k))) := by
        dsimp only [hx, adaptiveStepX]; ring
      _ ≤ γ * hy * (|b j| * invAbsCapOne (b j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinf_b (abs_nonneg _))
          (mul_nonneg hγ0 hhy)
      _ ≤ γ * hy * 1 :=
        mul_le_mul_of_nonneg_left (invAbsCapOne_bounds (b j)).2.2 (mul_nonneg hγ0 hhy)
      _ = γ * hy := mul_one _
  have hhx_nonneg : 0 ≤ hx := by
    dsimp only [hx, adaptiveStepX]
    have hm_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
        fun k ↦ min (invAbsCapOne (a k)) (invAbsCapOne (b k)) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
        lt_min (invAbsCapOne_bounds (a k)).1 (invAbsCapOne_bounds (b k)).1
    exact mul_nonneg (mul_nonneg hγ0 hhy) hm_pos.le
  have hγhy : γ * hy ≤ hy := mul_le_of_le_one_left hhy hγ1
  have ha_abs : |hx * a j| ≤ hy := by
    rw [abs_mul, abs_of_nonneg hhx_nonneg, mul_comm]; exact ha_le.trans hγhy
  have hb_abs : |hx * b j| ≤ hy := by
    rw [abs_mul, abs_of_nonneg hhx_nonneg, mul_comm]; exact hb_le.trans hγhy
  refine ⟨ha_le, hb_le, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [(abs_le.mp ha_abs).1]
  · linarith [(abs_le.mp ha_abs).2]
  · linarith [(abs_le.mp hb_abs).1]
  · linarith [(abs_le.mp hb_abs).2]

/-- Uniform slope bound $|a_j|, |b_j| \le M$ implies $h_x \ge \gamma \min(1, 1/M) h_y$,
confirming $h_x = \Theta(h_y)$ (`ms.tex:2080`). -/
theorem adaptiveStepX_ge_of_slope_bound {N : ℕ} {γ hy M : ℝ}
    {a b : Fin (N + 1) → ℝ} (hγ : 0 ≤ γ) (hhy : 0 ≤ hy)
    (ha : ∀ j, |a j| ≤ M) (hb : ∀ j, |b j| ≤ M) :
    γ * min 1 (1 / M) * hy ≤ adaptiveStepX γ hy a b := by
  have hcap : ∀ s : ℝ, |s| ≤ M → min 1 (1 / M) ≤ invAbsCapOne s := fun s hs ↦ by
    by_cases hs0 : s = 0
    · simp [hs0]
    · rw [invAbsCapOne_of_ne_zero hs0]
      refine min_le_min le_rfl ?_
      rw [abs_div, abs_one]
      exact one_div_le_one_div_of_le (abs_pos.mpr hs0) hs
  have hinf : min 1 (1 / M) ≤ Finset.univ.inf' Finset.univ_nonempty
      fun j ↦ min (invAbsCapOne (a j)) (invAbsCapOne (b j)) := by
    rw [Finset.le_inf'_iff]
    exact fun j _ ↦ le_min (hcap (a j) (ha j)) (hcap (b j) (hb j))
  calc
    γ * min 1 (1 / M) * hy = γ * hy * min 1 (1 / M) := by ring
    _ ≤ γ * hy * Finset.univ.inf' Finset.univ_nonempty
          fun j ↦ min (invAbsCapOne (a j)) (invAbsCapOne (b j)) :=
      mul_le_mul_of_nonneg_left hinf (mul_nonneg hγ hhy)

/-! ### 5. Local Truncation Orders, Discrete Grönwall Global Convergence, and Order Reduction -/

private lemma norm_le_of_deriv_right_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

/-- **Second-order local truncation error of Forward Euler** (`ms.tex:1634, 2082`): along any
Banach-space $C^2$ solution $y : \mathbb{R} \to E$ of $y'(t) = F(y(t))$ on $[0, h]$ ($h > 0$) with
$\|y''(t)\| \le M_2$, $\|y(0) + h F(y(0)) - y(h)\| \le \frac{M_2}{2} h^2$. -/
theorem norm_forwardEuler_local_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {y : ℝ → E} {h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 h))
    (hy_ode0 : HasDerivWithinAt y (F (y 0)) (Set.Icc 0 h) 0)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖forwardEulerStep F h (y 0) - y h‖ ≤ M₂ / 2 * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h)
  let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  have hM₂_nonneg : 0 ≤ M₂ :=
    le_trans (norm_nonneg _) (hM₂ 0 ⟨le_rfl, hh.le⟩)
  have hy1_zero : y1 0 = F (y 0) := by
    dsimp only [y1]
    rw [iteratedDerivWithin_one]
    exact hy_ode0.derivWithin (uniqueDiffOn_Icc hh 0 ⟨le_rfl, hh.le⟩)
  let G : ℝ → E := fun s ↦ y s + (h - s) • y1 s - (y 0 + h • y1 0)
  have hG : ∀ s ∈ Set.Icc 0 h, HasDerivWithinAt G ((h - s) • y2 s) (Set.Icc 0 h) s :=
    fun s hs ↦ by
      have h0 : HasDerivWithinAt y (y1 s) (Set.Icc 0 h) s := by
        have hd := (hy.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num)
          (uniqueDiffOn_Icc hh) s hs).hasDerivWithinAt
        rwa [← iteratedDerivWithin_succ, iteratedDerivWithin_zero] at hd
      have h1 : HasDerivWithinAt y1 (y2 s) (Set.Icc 0 h) s := by
        have hd := (hy.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
          (uniqueDiffOn_Icc hh) s hs).hasDerivWithinAt
        rwa [← iteratedDerivWithin_succ] at hd
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ h - u) (-1) (Set.Icc 0 h) s :=
        (hasDerivWithinAt_id s (Set.Icc 0 h)).const_sub h
      exact ((h0.add (hlin.smul h1)).sub_const (y 0 + h • y1 0)).congr_deriv (by module)
  have hres := norm_le_of_deriv_right_le hh.le (by simp [G]) (by simp) hG
    (B := fun s ↦ M₂ * (h * s - s ^ 2 / 2))
    (B' := fun s ↦ M₂ * (h - s))
    (fun s ↦ ((((hasDerivAt_id s).const_mul h).sub
      (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))).const_mul M₂).congr_deriv
      (by ring))
    (fun s hs ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM₂ s (Set.Ico_subset_Icc_self hs)) (by linarith [hs.2]))
  have heq : forwardEulerStep F h (y 0) - y h = -G h := by
    simp [G, forwardEulerStep_apply, hy1_zero]
  rw [heq, norm_neg]
  exact hres.trans_eq (by ring)

/-- **Third-order local truncation error of explicit Modified Euler** (`ms.tex:1640, 2134`): along
any Banach-space $C^3$ solution $y : \mathbb{R} \to E$ of $y'(t) = F(y(t))$ on $[0, h]$ ($h > 0$)
with $L$-Lipschitz $F$, $\|y''\| \le M_2$, and $\|y'''\| \le M_3$,
$\|\text{modifiedEulerStep}(F, h, y(0)) - y(h)\| \le \left(\frac{L M_2}{8} + \frac{M_3}{24}\right)
h^3$. -/
theorem norm_modifiedEuler_local_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {y : ℝ → E} {L h M₂ M₃ : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (F (y t)) (Set.Icc 0 h) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 y (Set.Icc 0 h) t‖ ≤ M₃) :
    ‖modifiedEulerStep F h (y 0) - y h‖ ≤ (L * M₂ / 8 + M₃ / 24) * h ^ 3 := by
  have hsub_half : Set.Icc 0 (h / 2) ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right (by linarith)
  have hh2 : 0 < h / 2 := by positivity
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h)
  let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  let y3 := iteratedDerivWithin 3 y (Set.Icc 0 h)
  have hy1_zero : y1 0 = F (y 0) := by
    dsimp only [y1]; rw [iteratedDerivWithin_one]
    exact (hy_ode 0 ⟨le_rfl, hh.le⟩).derivWithin (uniqueDiffOn_Icc hh 0 ⟨le_rfl, hh.le⟩)
  have hmid_mem : h / 2 ∈ Set.Icc 0 h := ⟨by linarith, by linarith⟩
  have hy1_mid : y1 (h / 2) = F (y (h / 2)) := by
    dsimp only [y1]; rw [iteratedDerivWithin_one]
    exact (hy_ode (h / 2) hmid_mem).derivWithin (uniqueDiffOn_Icc hh (h / 2) hmid_mem)
  have hiter : ∀ k : ℕ, (k : WithTop ℕ∞) < 3 → ∀ t ∈ Set.Icc 0 h,
      HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc 0 h))
        (iteratedDerivWithin (k + 1) y (Set.Icc 0 h) t) (Set.Icc 0 h) t := fun k hk t ht ↦ by
    rw [iteratedDerivWithin_succ]
    exact (hy.differentiableOn_iteratedDerivWithin hk (uniqueDiffOn_Icc hh) t ht).hasDerivWithinAt
  -- Half-step Forward Euler remainder on `[0, h / 2]`:
  have hfe_half : ‖forwardEulerStep F (h / 2) (y 0) - y (h / 2)‖ ≤ M₂ / 2 * (h / 2) ^ 2 := by
    let Gh : ℝ → E := fun s ↦ y s + (h / 2 - s) • y1 s - (y 0 + (h / 2) • y1 0)
    have hGh : ∀ s ∈ Set.Icc 0 (h / 2),
        HasDerivWithinAt Gh ((h / 2 - s) • y2 s) (Set.Icc 0 (h / 2)) s := fun s hs ↦ by
      have h0 : HasDerivWithinAt y (y1 s) (Set.Icc 0 (h / 2)) s := by
        have hd := (hiter 0 (by norm_num) s (hsub_half hs)).mono hsub_half
        rwa [iteratedDerivWithin_zero] at hd
      have h1 : HasDerivWithinAt y1 (y2 s) (Set.Icc 0 (h / 2)) s :=
        (hiter 1 (by norm_num) s (hsub_half hs)).mono hsub_half
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ h / 2 - u) (-1) (Set.Icc 0 (h / 2)) s :=
        (hasDerivWithinAt_id s (Set.Icc 0 (h / 2))).const_sub (h / 2)
      exact ((h0.add (hlin.smul h1)).sub_const (y 0 + (h / 2) • y1 0)).congr_deriv (by module)
    have hres := norm_le_of_deriv_right_le hh2.le (by simp [Gh]) (by simp) hGh
      (B := fun s ↦ M₂ * (h / 2 * s - s ^ 2 / 2))
      (B' := fun s ↦ M₂ * (h / 2 - s))
      (fun s ↦ ((((hasDerivAt_id s).const_mul (h / 2)).sub
        (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))).const_mul M₂).congr_deriv
        (by ring))
      (fun s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hM₂ s (hsub_half (Set.Ico_subset_Icc_self hs))) (by linarith [hs.2]))
    have heq : forwardEulerStep F (h / 2) (y 0) - y (h / 2) = -Gh (h / 2) := by
      simp [Gh, forwardEulerStep_apply, hy1_zero]
    rw [heq, norm_neg]
    exact hres.trans_eq (by ring)
  -- Symmetric midpoint cubic remainder on `[0, h / 2]`:
  have hm : Set.MapsTo (fun s : ℝ ↦ h - s) (Set.Icc 0 (h / 2)) (Set.Icc 0 h) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hiter_sub : ∀ k : ℕ, (k : WithTop ℕ∞) < 3 → ∀ u ∈ Set.Icc 0 (h / 2),
      HasDerivWithinAt (fun s ↦ iteratedDerivWithin k y (Set.Icc 0 h) (h - s))
        ((-1 : ℝ) • iteratedDerivWithin (k + 1) y (Set.Icc 0 h) (h - u))
        (Set.Icc 0 (h / 2)) u := fun k hk u hu ↦
    (hiter k hk (h - u) (hm hu)).scomp u ((hasDerivWithinAt_id u _).const_sub h) hm
  let Ppos : ℝ → E := fun u ↦ y (h - u) + u • y1 (h - u) + (u ^ 2 / 2) • y2 (h - u)
  let Pneg : ℝ → E := fun u ↦ y u - u • y1 u + (u ^ 2 / 2) • y2 u
  let G : ℝ → E := fun u ↦ Ppos u - Pneg u - (y h - y 0)
  have hcubic : ‖y 0 + h • F (y (h / 2)) - y h‖ ≤ M₃ / 24 * h ^ 3 := by
    have hres := norm_le_of_deriv_right_le
      (G := G) (G' := fun u ↦ -((u ^ 2 / 2) • y3 (h - u)) - (u ^ 2 / 2) • y3 u)
      (B := fun u ↦ M₃ * u ^ 3 / 3) (B' := fun u ↦ M₃ * u ^ 2)
      hh2.le (by simp [G, Ppos, Pneg]) (by norm_num)
      (fun u hu ↦ by
        have hquad : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 2) u (Set.Icc 0 (h / 2)) u :=
          (((hasDerivAt_pow 2 u).div_const 2).hasDerivWithinAt).congr_deriv (by ring)
        have hy0p : HasDerivWithinAt (fun s ↦ y (h - s)) ((-1 : ℝ) • y1 (h - u))
            (Set.Icc 0 (h / 2)) u := by
          have hd := hiter_sub 0 (by norm_num) u hu
          rwa [iteratedDerivWithin_zero] at hd
        have hy1p := hiter_sub 1 (by norm_num) u hu
        have hy2p := hiter_sub 2 (by norm_num) u hu
        have hPpos : HasDerivWithinAt Ppos (-((u ^ 2 / 2) • y3 (h - u))) (Set.Icc 0 (h / 2)) u :=
          ((hy0p.add ((hasDerivWithinAt_id u _).smul hy1p)).add (hquad.smul hy2p)).congr_deriv
            (by dsimp only [y1, y2, y3, id]; module)
        have hy0n : HasDerivWithinAt y (y1 u) (Set.Icc 0 (h / 2)) u := by
          have hd := (hiter 0 (by norm_num) u (hsub_half hu)).mono hsub_half
          rwa [iteratedDerivWithin_zero] at hd
        have hy1n := (hiter 1 (by norm_num) u (hsub_half hu)).mono hsub_half
        have hy2n := (hiter 2 (by norm_num) u (hsub_half hu)).mono hsub_half
        have hPneg : HasDerivWithinAt Pneg ((u ^ 2 / 2) • y3 u) (Set.Icc 0 (h / 2)) u :=
          ((hy0n.sub ((hasDerivWithinAt_id u _).smul hy1n)).add (hquad.smul hy2n)).congr_deriv
            (by dsimp only [y1, y2, y3, id]; module)
        exact (hPpos.sub hPneg).sub_const (y h - y 0))
      (fun u ↦ (((hasDerivAt_pow 3 u).const_mul M₃).div_const 3).congr_deriv (by ring))
      (fun u hu ↦ by
        have hu2 : 0 ≤ u ^ 2 / 2 := by positivity
        calc
          ‖-((u ^ 2 / 2) • y3 (h - u)) - (u ^ 2 / 2) • y3 u‖
              ≤ (u ^ 2 / 2) * ‖y3 (h - u)‖ + (u ^ 2 / 2) * ‖y3 u‖ := by
                refine (norm_sub_le _ _).trans_eq ?_
                rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu2]
          _ ≤ (u ^ 2 / 2) * M₃ + (u ^ 2 / 2) * M₃ := add_le_add
            (mul_le_mul_of_nonneg_left (hM₃ _ (hm (Set.Ico_subset_Icc_self hu))) hu2)
            (mul_le_mul_of_nonneg_left (hM₃ _ (hsub_half (Set.Ico_subset_Icc_self hu))) hu2)
          _ = M₃ * u ^ 2 := by ring)
    have hhalf : h - h / 2 = h / 2 := by ring
    have heq : y 0 + h • F (y (h / 2)) - y h = G (h / 2) := by
      rw [← hy1_mid]
      simp only [G, Ppos, Pneg, hhalf]
      module
    rw [heq]
    exact hres.trans_eq (by ring)
  have hsplit : modifiedEulerStep F h (y 0) - y h =
      h • (F (forwardEulerStep F (h / 2) (y 0)) - F (y (h / 2))) +
        (y 0 + h • F (y (h / 2)) - y h) := by
    rw [modifiedEulerStep_apply, forwardEulerStep_apply, smul_sub]
    abel
  have hnorm := hsplit ▸ norm_add_le
    (h • (F (forwardEulerStep F (h / 2) (y 0)) - F (y (h / 2))))
    (y 0 + h • F (y (h / 2)) - y h)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hnorm
  have h1 := mul_le_mul_of_nonneg_left
    ((hF _ _).trans (mul_le_mul_of_nonneg_left hfe_half hL)) hh.le
  linarith [show h * (L * (M₂ / 2 * (h / 2) ^ 2)) + M₃ / 24 * h ^ 3 =
    (L * M₂ / 8 + M₃ / 24) * h ^ 3 by ring]

/-- **Coupled Characteristic-ODE + Spline Interpolation Global Convergence Theorem**
(`ms.tex:1634–1636, 1659, 1712, 2080–2085, 2121–2166`):
if a grid-line transition operator $\Phi_{h_x} : E \to E$ is $(1 + h_x \Lambda)$-Lipschitz, has
per-step defect bounded by $C_{\mathrm{ODE}} h_x^{q_{\mathrm{ODE}} + 1} + C_{\mathrm{spl}}
h_y^{k_{\mathrm{spl}}}$ ($k_{\mathrm{spl}} \ge 1$), and steps with $c_{\min} h_y \le h_x \le h_y \le
1$ ($c_{\min} > 0$), then after $n$ steps discrete Grönwall gives global convergence of order
$\min(q_{\mathrm{ODE}}, k_{\mathrm{spl}} - 1)$ in $h_y$:
$$\|\Phi_{h_x}^n(Y_0) - Y(n h_x)\| \le e^{\Lambda n h_x} \|Y_0 - Y(0)\| +
  \left(C_{\mathrm{ODE}} + \frac{C_{\mathrm{spl}}}{c_{\min}}\right) \psi_\Lambda(n h_x)
  h_y^{\min(q_{\mathrm{ODE}}, k_{\mathrm{spl}} - 1)}.$$ -/
theorem coupled_ode_spline_global_error_le {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ → E → E} {Y : ℝ → E} {hx hy cmin Λ CODE Cspl : ℝ}
    {qODE kspl n : ℕ} (Y₀ : E)
    (hkspl : 1 ≤ kspl) (hcmin : 0 < cmin) (hhx_lo : cmin * hy ≤ hx)
    (hhx_hi : hx ≤ hy) (hhy_pos : 0 < hy) (hhy_le : hy ≤ 1)
    (hΛ : 0 ≤ Λ) (hCODE : 0 ≤ CODE) (hCspl : 0 ≤ Cspl)
    (hstab : ∀ u v : E, ‖Φ hx u - Φ hx v‖ ≤ (1 + hx * Λ) * ‖u - v‖)
    (hloc : ∀ m < n,
      ‖Φ hx (Y (m * hx)) - Y (((m : ℝ) + 1) * hx)‖ ≤
        CODE * hx ^ (qODE + 1) + Cspl * hy ^ kspl) :
    let r := min qODE (kspl - 1)
    ‖(Φ hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (CODE + Cspl / cmin) * gronwallEnvelope Λ (n * hx) * hy ^ r := by
  intro r
  have hhx_pos : 0 < hx := lt_of_lt_of_le (mul_pos hcmin hhy_pos) hhx_lo
  have hstep_err : ∀ m < n,
      ‖Φ hx (Y (m * hx)) - Y (((m : ℝ) + 1) * hx)‖ ≤
        (CODE + Cspl / cmin) * hy ^ r * hx := fun m hm ↦ by
    have hr_q : r ≤ qODE := Nat.min_le_left _ _
    have hr_k : r ≤ kspl - 1 := Nat.min_le_right _ _
    have hpow_ode : hx ^ (qODE + 1) ≤ hy ^ r * hx := by
      rw [pow_succ]
      refine mul_le_mul_of_nonneg_right ?_ hhx_pos.le
      calc
        hx ^ qODE ≤ hy ^ qODE := pow_le_pow_left₀ hhx_pos.le hhx_hi qODE
        _ ≤ hy ^ r := pow_le_pow_of_le_one hhy_pos.le hhy_le hr_q
    have hpow_spl : hy ^ kspl ≤ hy ^ r * (hx / cmin) := by
      have hk_eq : kspl = (kspl - 1) + 1 := (Nat.sub_add_cancel hkspl).symm
      rw [hk_eq, pow_succ]
      have h1 : hy ^ (kspl - 1) ≤ hy ^ r := pow_le_pow_of_le_one hhy_pos.le hhy_le hr_k
      have h2 : hy ≤ hx / cmin := (le_div_iff₀ hcmin).mpr (by linarith)
      exact mul_le_mul h1 h2 hhy_pos.le (pow_nonneg hhy_pos.le r)
    calc
      ‖Φ hx (Y (m * hx)) - Y (((m : ℝ) + 1) * hx)‖
          ≤ CODE * hx ^ (qODE + 1) + Cspl * hy ^ kspl := hloc m hm
      _ ≤ CODE * (hy ^ r * hx) + Cspl * (hy ^ r * (hx / cmin)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_ode hCODE)
          (mul_le_mul_of_nonneg_left hpow_spl hCspl)
      _ = (CODE + Cspl / cmin) * hy ^ r * hx := by ring
  let δ := (CODE + Cspl / cmin) * hy ^ r
  have hδ : 0 ≤ δ := mul_nonneg (add_nonneg hCODE (div_nonneg hCspl hcmin.le))
    (pow_nonneg hhy_pos.le r)
  have hgeom : ‖(Φ hx)^[n] Y₀ - Y (n * hx)‖ ≤
      (1 + hx * Λ) ^ n * ‖Y₀ - Y 0‖ + δ * hx * ∑ j ∈ Finset.range n, (1 + hx * Λ) ^ j := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm_ih := ih (fun k hk ↦ hloc k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hstep_err k (Nat.lt_succ_of_lt hk))
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      have hsplit : Φ hx ((Φ hx)^[m] Y₀) - Y (((m : ℝ) + 1) * hx) =
          (Φ hx ((Φ hx)^[m] Y₀) - Φ hx (Y (m * hx))) +
            (Φ hx (Y (m * hx)) - Y (((m : ℝ) + 1) * hx)) := by abel
      calc
        ‖Φ hx ((Φ hx)^[m] Y₀) - Y (((m : ℝ) + 1) * hx)‖
            ≤ ‖Φ hx ((Φ hx)^[m] Y₀) - Φ hx (Y (m * hx))‖ +
                ‖Φ hx (Y (m * hx)) - Y (((m : ℝ) + 1) * hx)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ (1 + hx * Λ) * ‖(Φ hx)^[m] Y₀ - Y (m * hx)‖ + δ * hx :=
          add_le_add (hstab _ _) (hstep_err m (Nat.lt_succ_self m))
        _ ≤ (1 + hx * Λ) * ((1 + hx * Λ) ^ m * ‖Y₀ - Y 0‖ +
              δ * hx * ∑ j ∈ Finset.range m, (1 + hx * Λ) ^ j) + δ * hx :=
          add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
        _ = (1 + hx * Λ) ^ (m + 1) * ‖Y₀ - Y 0‖ +
              δ * hx * ∑ j ∈ Finset.range (m + 1), (1 + hx * Λ) ^ j := by
          rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring
  have hpow : (1 + hx * Λ) ^ n ≤ Real.exp (Λ * (n * hx)) := calc
    (1 + hx * Λ) ^ n ≤ (Real.exp (hx * Λ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (hx * Λ)]) n
    _ = Real.exp (Λ * (n * hx)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hsum_env : hx * (∑ j ∈ Finset.range n, (1 + hx * Λ) ^ j) ≤
      gronwallEnvelope Λ (n * hx) := by
    rcases hΛ.eq_or_lt with rfl | hΛ_pos
    · simp [mul_comm]
    · rw [geom_sum_eq (by nlinarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hident : hx * (((1 + hx * Λ) ^ n - 1) / (1 + hx * Λ - 1)) =
          ((1 + hx * Λ) ^ n - 1) / Λ := by
        have := hhx_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le
  calc
    ‖(Φ hx)^[n] Y₀ - Y (n * hx)‖
        ≤ (1 + hx * Λ) ^ n * ‖Y₀ - Y 0‖ +
            δ * (hx * ∑ j ∈ Finset.range n, (1 + hx * Λ) ^ j) :=
          hgeom.trans_eq (by ring)
    _ ≤ Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ + δ * gronwallEnvelope Λ (n * hx) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hsum_env hδ)
    _ = Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
          (CODE + Cspl / cmin) * gronwallEnvelope Λ (n * hx) * hy ^ r := by
      dsimp only [δ]; ring

end Papers.arxiv_2104_11659

end
