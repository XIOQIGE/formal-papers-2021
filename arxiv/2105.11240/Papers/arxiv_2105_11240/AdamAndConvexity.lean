module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saeed Bajalan, Nastaran Bajalan, "Novel ANN method for solving ordinary and fractional
Black-Scholes equation", arXiv:2105.11240 (v1), https://arxiv.org/abs/2105.11240
(DOI: 10.1155/2021/5511396). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2105_11240.NeuralNetworkAndMapping

import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Finance.BlackScholes.Extension
import TauCeti.Probability.Finance.BlackScholes.Greeks
import TauCeti.Probability.Finance.Comparison
import TauCeti.Probability.Finance.LogSpot

/-!
# Least-Squares PINN Objective, Adam Optimization, and Option Convexity

Formalizes Section 3.5 (lines 361–466) of Bajalan and Bajalan
(`arXiv:2105.11240v1`):

1. **Nonlinear least-squares and PINN collocation objectives**: defines the nonlinear
   least-squares objective $\varUpsilon(x) = \frac{1}{2} \sum_{i=1}^m (\varLambda_i(x))^2 =
   \frac{1}{2} \|\varLambda(x)\|^2$ (`leastSquaresObjective`, Eq. 16) and the
   PDE/boundary residual objective (`optionPinnObjective`, Eqs. 17–18), bridges
   them to `EuclideanSpace` norms and `NeuralNetwork.pinnLoss`, proves exact-solution global
   minimality (`IsMinOn`), and instantiates them on European call and put solutions.
2. **Gradient descent and Adam optimization**: defines the gradient descent update
   (`gradientDescentStep`, line 394), bridges the `autograd` Adam implementation
   (lines 413–426) to `Optimization.AdamParams`, `Optimization.adamDefaultParams`,
   `Optimization.AdamState`, `Optimization.adamStep`, and `Optimization.adamRollout`, and gives a
   compiling counterexample (`exists_paperEq451Step_ne_adamStep`) showing that
   the misprinted denominator $\sqrt{\hat{v} + \epsilon}$ in display Eq. (24) differs strictly
   from the true Kingma–Ba / `autograd` update $\sqrt{\hat{v}} + \epsilon$.
3. **Convexity, concavity, and volatility monotonicity (Theorem 3.2, Ekström–Tysk 2009)**:
   proves the log-spot second-derivative parabolic transport identity
   (`pde_logSpot_secondDeriv_transport`), concavity and convexity preservation on
   $[0, \infty) \times [0, T]$ for local-volatility Black–Scholes PDE solutions, volatility
   antitonicity for concave payoffs and volatility monotonicity for convex payoffs, non-smooth
   payoff convexity/concavity via `TauCeti.BlackScholes.riskNeutralPrice`, and explicit
   European call and put instantiations with non-degenerate PDE witnesses.

## Main declarations

- `leastSquaresObjective`, `leastSquaresObjective_eq_half_sq_norm`,
  `optionPinnObjective`, `optionPinnObjective_eq_pinnLoss`,
  `isMinOn_optionPinnObjective_of_exact`: least-squares and PINN loss functionals.
- `Papers.arxiv_2105_11240.gradientDescentStep`, `Papers.arxiv_2105_11240.paperAdamDefaultParams`,
  `Papers.arxiv_2105_11240.paperAutogradAdamStep`, `Papers.arxiv_2105_11240.paperEq451Step`,
  `exists_paperEq451Step_ne_adamStep`: gradient descent, Adam bridge, and Eq. (24)
  counterexample.
- `Papers.arxiv_2105_11240.pde_logSpot_secondDeriv_transport`,
  `Papers.arxiv_2105_11240.blackScholes_concaveOn_of_terminal_concave`,
  `Papers.arxiv_2105_11240.blackScholes_convexOn_of_terminal_convex`,
  `Papers.arxiv_2105_11240.blackScholes_volatility_antitone_of_concave`,
  `Papers.arxiv_2105_11240.blackScholes_volatility_monotone_of_convex`,
  `riskNeutralPrice_concaveOn`, `riskNeutralPrice_convexOn`,
  `Papers.arxiv_2105_11240.callValue_convexOn_Ici`, `Papers.arxiv_2105_11240.putValue_convexOn_Ici`,
  `Papers.arxiv_2105_11240.callValue_volatility_monotone`,
  `Papers.arxiv_2105_11240.putValue_volatility_monotone`: Theorem 3.2 in full PDE and risk-neutral
  formulations.

## Source correspondence

- Compiled source `elsarticle-template.tex`, Section 3.5 (lines 361–466):
  - Eq. (16) (lines 368–373): `leastSquaresObjective`,
    `leastSquaresObjective_eq_half_sq_norm`, `isMinOn_leastSquaresObjective_of_zero`.
  - Eqs. (17)–(18) (lines 377–390): `optionPinnObjective`, `optionPinnObjective_eq_pinnLoss`,
    `optionPinnObjective_eq_zero_iff`, `isMinOn_optionPinnObjective_of_exact`,
    `optionPinnObjective_callValue_eq_zero`, `optionPinnObjective_putValue_eq_zero`.
  - Line 394: `gradientDescentStep`.
  - Eqs. (19)–(24) (lines 413–453): `paperAdamDefaultParams`, `paperAutogradAdamStep`,
    `paperAutogradAdamStep_eq_adamStep`, `paperEq451Step`, `exists_paperEq451Step_ne_adamStep`.
  - Theorem 3.2 (Ekström & Tysk 2009, lines 456–465): `pde_logSpot_secondDeriv_transport`,
    `blackScholes_concaveOn_of_terminal_concave`, `blackScholes_convexOn_of_terminal_convex`,
    `blackScholes_volatility_antitone_of_concave`,
    `blackScholes_volatility_monotone_of_convex`, `riskNeutralPrice_concaveOn`,
    `riskNeutralPrice_convexOn`, `callValue_convexOn_Ici`, `putValue_convexOn_Ici`,
    `callValue_volatility_monotone`, `putValue_volatility_monotone`.

## Formalization Notes

- **Eq. (24) (line 451)**: the display formula writes the denominator of the Adam parameter
  update as $\sqrt{\hat{v} + \epsilon}$ (placing $+\epsilon$ inside the square root), whereas
  both the paper's `autograd` implementation on line 424
  (`x = x - step_size*mhat/(np.sqrt(vhat) + eps)`) and Kingma–Ba (2015) place $+\epsilon$ outside
  the square root as $\sqrt{\hat{v}} + \epsilon$. Formalized via `Optimization.adamStep` and
  refuted in literal form by `exists_paperEq451Step_ne_adamStep`.
-/

@[expose] public section

open Filter MeasureTheory NeuralNetwork Optimization ProbabilityTheory Real Set
open TauCeti.BlackScholes TauCeti.Finance TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2105_11240

/-! ### Nonlinear Least-Squares and PINN Collocation Objectives -/

section Objectives

/-- Nonlinear least-squares objective functional (Eq. 16, line 368):
$\varUpsilon(x) = \frac{1}{2} \sum_{i=1}^m (\varLambda_i(x))^2$. -/
noncomputable def leastSquaresObjective {X ι : Type*} [Fintype ι] (Λ : X → ι → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, (Λ x i) ^ 2

/-- Definitional unfolding of `leastSquaresObjective`. -/
theorem leastSquaresObjective_def {X ι : Type*} [Fintype ι] (Λ : X → ι → ℝ) (x : X) :
    leastSquaresObjective Λ x = (1 / 2 : ℝ) * ∑ i : ι, (Λ x i) ^ 2 := rfl

/-- `leastSquaresObjective` is always nonnegative. -/
theorem leastSquaresObjective_nonneg {X ι : Type*} [Fintype ι] (Λ : X → ι → ℝ) (x : X) :
    0 ≤ leastSquaresObjective Λ x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Norm identity in Eq. (16) (line 368):
$\varUpsilon(x) = \frac{1}{2} \|\varLambda(x)\|_2^2$ on `EuclideanSpace ℝ ι`. -/
theorem leastSquaresObjective_eq_half_sq_norm {X ι : Type*} [Fintype ι]
    (Λ : X → ι → ℝ) (x : X) :
    leastSquaresObjective Λ x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (Λ x)‖ ^ 2 := by
  rw [leastSquaresObjective_def, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `leastSquaresObjective` vanishes if and only if every residual component vanishes. -/
theorem leastSquaresObjective_eq_zero_iff {X ι : Type*} [Fintype ι]
    (Λ : X → ι → ℝ) (x : X) :
    leastSquaresObjective Λ x = 0 ↔ ∀ i : ι, Λ x i = 0 := by
  rw [leastSquaresObjective_def, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Global optimality of exact solutions for `leastSquaresObjective` (line 372):
if $\varLambda(x^*) = 0$, then $x^*$ minimizes $\varUpsilon$ over all of $X$. -/
theorem isMinOn_leastSquaresObjective_of_zero {X ι : Type*} [Fintype ι]
    (Λ : X → ι → ℝ) {xStar : X} (hx : ∀ i : ι, Λ xStar i = 0) :
    IsMinOn (leastSquaresObjective Λ) Set.univ xStar := by
  intro x _
  rw [(leastSquaresObjective_eq_zero_iff Λ xStar).mpr hx]
  exact leastSquaresObjective_nonneg Λ x

/-- Squared-residual PINN objective for Black–Scholes boundary-value problems (Eqs. 17–18):
sums the interior PDE residuals $D U(S_j, t_i) - f(S_j, t_i)$ and the lower/upper boundary
residuals $U(a, t_i) - M_a(t_i)$ and $U(b, t_i) - M_b(t_i)$ across all collocation nodes. -/
noncomputable def optionPinnObjective {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (M_a M_b : ℝ → ℝ) (a b : ℝ) (S : ι_s → ℝ) (t : ι_t → ℝ)
    (U : ℝ → ℝ → ℝ) : ℝ :=
  (∑ p : ι_s × ι_t, (D U (S p.1) (t p.2) - f (S p.1) (t p.2)) ^ 2) +
    (∑ i : ι_t, (U a (t i) - M_a (t i)) ^ 2) +
    (∑ i : ι_t, (U b (t i) - M_b (t i)) ^ 2)

/-- Definitional unfolding of `optionPinnObjective`. -/
theorem optionPinnObjective_def {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (M_a M_b : ℝ → ℝ) (a b : ℝ) (S : ι_s → ℝ) (t : ι_t → ℝ)
    (U : ℝ → ℝ → ℝ) :
    optionPinnObjective D f M_a M_b a b S t U =
      (∑ p : ι_s × ι_t, (D U (S p.1) (t p.2) - f (S p.1) (t p.2)) ^ 2) +
        (∑ i : ι_t, (U a (t i) - M_a (t i)) ^ 2) +
        (∑ i : ι_t, (U b (t i) - M_b (t i)) ^ 2) := rfl

/-- `optionPinnObjective` is always nonnegative. -/
theorem optionPinnObjective_nonneg {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (M_a M_b : ℝ → ℝ) (a b : ℝ) (S : ι_s → ℝ) (t : ι_t → ℝ)
    (U : ℝ → ℝ → ℝ) :
    0 ≤ optionPinnObjective D f M_a M_b a b S t U :=
  add_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact equivalence between `optionPinnObjective` and `NeuralNetwork.pinnLoss` weighted by
collocation and boundary grid cardinalities. -/
theorem optionPinnObjective_eq_pinnLoss {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    [Nonempty ι_s] [Nonempty ι_t]
    (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (M_a M_b : ℝ → ℝ) (a b : ℝ) (S : ι_s → ℝ) (t : ι_t → ℝ)
    (U : ℝ → ℝ → ℝ) :
    optionPinnObjective D f M_a M_b a b S t U =
      pinnLoss
        (Fintype.card (ι_s × ι_t) : ℝ)
        (Fintype.card ι_t : ℝ)
        (fun u p ↦ D (Function.curry u) p.1 p.2)
        (Function.uncurry f)
        (fun (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
          (WithLp.toLp 2 ![u (a, p.2), u (b, p.2)] : EuclideanSpace ℝ (Fin 2)))
        (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![M_a p.2, M_b p.2] : EuclideanSpace ℝ (Fin 2)))
        (fun p : ι_s × ι_t ↦ (S p.1, t p.2))
        (fun i : ι_t ↦ (a, t i))
        (Function.uncurry U) := by
  have hp_pos : (Fintype.card (ι_s × ι_t) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb_pos : (Fintype.card ι_t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [optionPinnObjective_def, pinnLoss_def, physicsLoss_def, boundaryLoss_def]
  simp only [physicsResidual_apply, Function.uncurry_apply_pair, Function.curry_uncurry,
    Real.norm_eq_abs, sq_abs, mul_div_cancel₀ _ hp_pos, mul_div_cancel₀ _ hb_pos]
  have hbd : (∑ i : ι_t,
      ‖(WithLp.toLp 2 ![U a (t i), U b (t i)] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![M_a (t i), M_b (t i)]‖ ^ 2) =
      (∑ i : ι_t, (U a (t i) - M_a (t i)) ^ 2) +
        (∑ i : ι_t, (U b (t i) - M_b (t i)) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hbd]
  ring

/-- On nonempty spatial and temporal collocation grids, `optionPinnObjective` vanishes if and only
if the PDE residual and both spatial boundary conditions vanish at all collocation nodes. -/
theorem optionPinnObjective_eq_zero_iff {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    [Nonempty ι_s] [Nonempty ι_t]
    (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (M_a M_b : ℝ → ℝ) (a b : ℝ) (S : ι_s → ℝ) (t : ι_t → ℝ)
    (U : ℝ → ℝ → ℝ) :
    optionPinnObjective D f M_a M_b a b S t U = 0 ↔
      (∀ j i, D U (S j) (t i) = f (S j) (t i)) ∧
        (∀ i, U a (t i) = M_a (t i)) ∧
        (∀ i, U b (t i) = M_b (t i)) := by
  rw [optionPinnObjective_eq_pinnLoss,
    pinnLoss_eq_zero_iff (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr Fintype.card_pos)]
  simp only [Function.uncurry_apply_pair, Function.curry_uncurry, Prod.forall, PiLp.ext_iff,
    Fin.forall_fin_two, forall_and]
  simp

/-- Any exact PDE and boundary solution is a global minimizer (`IsMinOn`) of
`optionPinnObjective` (Eq. 18). -/
theorem isMinOn_optionPinnObjective_of_exact {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    (D : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (M_a M_b : ℝ → ℝ) (a b : ℝ) (S : ι_s → ℝ) (t : ι_t → ℝ)
    {U : ℝ → ℝ → ℝ}
    (hpde : ∀ j i, D U (S j) (t i) = f (S j) (t i))
    (ha : ∀ i, U a (t i) = M_a (t i))
    (hb : ∀ i, U b (t i) = M_b (t i)) :
    IsMinOn (optionPinnObjective D f M_a M_b a b S t) Set.univ U := by
  intro V _
  have hzero : optionPinnObjective D f M_a M_b a b S t U = 0 := by
    rw [optionPinnObjective_def]
    simp [hpde, ha, hb]
  rw [hzero]
  exact optionPinnObjective_nonneg D f M_a M_b a b S t V

/-- The extended European call price `U(S, t) = callValue S r σ K (T - t)` satisfies
`blackScholesOperator σ r U S t = 0` for all $S > 0$ and $t < T$. -/
theorem blackScholesOperator_callValue_eq_zero {S r σ K T t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : σ ≠ 0) (ht : t < T) :
    blackScholesOperator σ r (fun x τ ↦ callValue x r σ K (T - τ)) S t = 0 := by
  have hspot : (fun x ↦ callValue x r σ K (T - t)) =ᶠ[𝓝 S]
      fun x ↦ callPrice x r σ K (T - t) := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    exact callValue_of_pos hx (sub_pos.mpr ht)
  have htime : (fun τ ↦ callValue S r σ K (T - τ)) =ᶠ[𝓝 t]
      fun τ ↦ callPrice S r σ K (T - τ) := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    exact callValue_of_pos hS (sub_pos.mpr hτ)
  rw [blackScholesOperator_def, htime.deriv_eq, (Filter.EventuallyEq.deriv hspot).deriv_eq,
    hspot.deriv_eq, callValue_of_pos hS (sub_pos.mpr ht)]
  exact blackScholesOperator_callPrice_eq_zero hS hK hσ ht

/-- The extended European put price `U(S, t) = putValue S r σ K (T - t)` satisfies
`blackScholesOperator σ r U S t = 0` for all $S > 0$ and $t < T$. -/
theorem blackScholesOperator_putValue_eq_zero {S r σ K T t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : σ ≠ 0) (ht : t < T) :
    blackScholesOperator σ r (fun x τ ↦ putValue x r σ K (T - τ)) S t = 0 := by
  have hspot : (fun x ↦ putValue x r σ K (T - t)) =ᶠ[𝓝 S]
      fun x ↦ putPrice x r σ K (T - t) := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    exact putValue_of_pos hx (sub_pos.mpr ht)
  have htime : (fun τ ↦ putValue S r σ K (T - τ)) =ᶠ[𝓝 t]
      fun τ ↦ putPrice S r σ K (T - τ) := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    exact putValue_of_pos hS (sub_pos.mpr hτ)
  rw [blackScholesOperator_def, htime.deriv_eq, (Filter.EventuallyEq.deriv hspot).deriv_eq,
    hspot.deriv_eq, putValue_of_pos hS (sub_pos.mpr ht)]
  exact blackScholesOperator_putPrice_eq_zero hS hK hσ ht

/-- Instantiation on the European call price `U(S, t) = callValue S r σ K (T - t)`: on any
positive interior spatial grid and pre-expiry temporal grid, `optionPinnObjective` vanishes and is
globally minimized. -/
theorem optionPinnObjective_callValue_eq_zero {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    {r σ K b T : ℝ} (hK : 0 < K) (hσ : σ ≠ 0)
    {S : ι_s → ℝ} (hS : ∀ j, 0 < S j)
    {t : ι_t → ℝ} (ht : ∀ i, t i < T) :
    optionPinnObjective (blackScholesOperator σ r) (fun _ _ ↦ 0)
      (fun _ ↦ 0) (fun τ ↦ callValue b r σ K (T - τ))
      0 b S t (fun s τ ↦ callValue s r σ K (T - τ)) = 0 := by
  rw [optionPinnObjective_def]
  simp only [sub_zero, callValue_spot_zero hK.le, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [blackScholesOperator_callValue_eq_zero (hS p.1) hK hσ (ht p.2), sq_eq_zero_iff]

/-- Global minimality of the European call price for `optionPinnObjective`. -/
theorem isMinOn_optionPinnObjective_callValue {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    {r σ K b T : ℝ} (hK : 0 < K) (hσ : σ ≠ 0)
    {S : ι_s → ℝ} (hS : ∀ j, 0 < S j)
    {t : ι_t → ℝ} (ht : ∀ i, t i < T) :
    IsMinOn
      (optionPinnObjective (blackScholesOperator σ r) (fun _ _ ↦ 0)
        (fun _ ↦ 0) (fun τ ↦ callValue b r σ K (T - τ)) 0 b S t)
      Set.univ (fun s τ ↦ callValue s r σ K (T - τ)) :=
  isMinOn_optionPinnObjective_of_exact _ _ _ _ 0 b S t
    (fun j i ↦ blackScholesOperator_callValue_eq_zero (hS j) hK hσ (ht i))
    (fun _ ↦ callValue_spot_zero hK.le r σ _)
    (fun _ ↦ rfl)

/-- Instantiation on the European put price `U(S, t) = putValue S r σ K (T - t)`: on any
positive interior spatial grid and pre-expiry temporal grid, `optionPinnObjective` vanishes and is
globally minimized. -/
theorem optionPinnObjective_putValue_eq_zero {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    {r σ K b T : ℝ} (hK : 0 < K) (hσ : σ ≠ 0)
    {S : ι_s → ℝ} (hS : ∀ j, 0 < S j)
    {t : ι_t → ℝ} (ht : ∀ i, t i < T) :
    optionPinnObjective (blackScholesOperator σ r) (fun _ _ ↦ 0)
      (fun τ ↦ K * Real.exp (-r * (T - τ))) (fun τ ↦ putValue b r σ K (T - τ))
      0 b S t (fun s τ ↦ putValue s r σ K (T - τ)) = 0 := by
  rw [optionPinnObjective_def]
  simp only [sub_zero, putValue_spot_zero hK.le, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [blackScholesOperator_putValue_eq_zero (hS p.1) hK hσ (ht p.2), sq_eq_zero_iff]

/-- Global minimality of the European put price for `optionPinnObjective`. -/
theorem isMinOn_optionPinnObjective_putValue {ι_s ι_t : Type*} [Fintype ι_s] [Fintype ι_t]
    {r σ K b T : ℝ} (hK : 0 < K) (hσ : σ ≠ 0)
    {S : ι_s → ℝ} (hS : ∀ j, 0 < S j)
    {t : ι_t → ℝ} (ht : ∀ i, t i < T) :
    IsMinOn
      (optionPinnObjective (blackScholesOperator σ r) (fun _ _ ↦ 0)
        (fun τ ↦ K * Real.exp (-r * (T - τ))) (fun τ ↦ putValue b r σ K (T - τ)) 0 b S t)
      Set.univ (fun s τ ↦ putValue s r σ K (T - τ)) :=
  isMinOn_optionPinnObjective_of_exact _ _ _ _ 0 b S t
    (fun j i ↦ blackScholesOperator_putValue_eq_zero (hS j) hK hσ (ht i))
    (fun _ ↦ putValue_spot_zero hK.le r σ _)
    (fun _ ↦ rfl)

end Objectives

/-! ### Gradient Descent and Adaptive Moment Estimation (Adam) -/

section AdamOptimizer

/-- Gradient descent parameter update rule (line 394): $W_{\mathrm{new}} = W - \eta G$. -/
def gradientDescentStep {ι : Type*} (η : ℝ) (w g : ι → ℝ) : ι → ℝ :=
  fun i ↦ w i - η * g i

/-- Definitional unfolding of `gradientDescentStep`. -/
theorem gradientDescentStep_def {ι : Type*} (η : ℝ) (w g : ι → ℝ) :
    gradientDescentStep η w g = fun i ↦ w i - η * g i := rfl

/-- Coordinatewise evaluation of `gradientDescentStep`. -/
@[simp, grind =]
theorem gradientDescentStep_apply {ι : Type*} (η : ℝ) (w g : ι → ℝ) (i : ι) :
    gradientDescentStep η w g i = w i - η * g i := rfl

/-- Default hyperparameters from the `autograd` Adam listing (line 414:
`step_size = 0.001`, `b1 = 0.9`, `b2 = 0.999`, `eps = 10 ** -8`). -/
noncomputable def paperAdamDefaultParams : AdamParams where
  lr := 0.001
  beta1 := 0.9
  beta2 := 0.999
  eps := (10 : ℝ) ^ (-8 : ℤ)

/-- `paperAdamDefaultParams` coincides identically with `Optimization.adamDefaultParams`. -/
theorem paperAdamDefaultParams_eq_adamDefaultParams :
    paperAdamDefaultParams = adamDefaultParams := by
  ext <;> simp [paperAdamDefaultParams] <;> norm_num

/-- `paperAdamDefaultParams` satisfies Kingma–Ba hyperparameter admissibility. -/
theorem paperAdamDefaultParams_isAdmissible :
    paperAdamDefaultParams.IsAdmissible := by
  rw [paperAdamDefaultParams_eq_adamDefaultParams]
  exact adamDefaultParams_isAdmissible

/-- Single step of the `autograd` Adam algorithm (lines 413–426, Eqs. 19–23):
$m_i = \beta_1 m_{i-1} + (1 - \beta_1) g_i$, $v_i = \beta_2 v_{i-1} + (1 - \beta_2) g_i^2$,
$\hat{m}_i = m_i / (1 - \beta_1^i)$, $\hat{v}_i = v_i / (1 - \beta_2^i)$,
$w_i = w_{i-1} - \eta \hat{m}_i / (\sqrt{\hat{v}_i} + \epsilon)$. -/
noncomputable def paperAutogradAdamStep {ι : Type*} (cfg : AdamParams)
    (st : AdamState ι) (g : ι → ℝ) : AdamState ι :=
  adamStep cfg st g

/-- Definitional agreement between `paperAutogradAdamStep` and `Optimization.adamStep`. -/
@[simp, grind =]
theorem paperAutogradAdamStep_eq_adamStep {ι : Type*} (cfg : AdamParams)
    (st : AdamState ι) (g : ι → ℝ) :
    paperAutogradAdamStep cfg st g = adamStep cfg st g := rfl

/-- Literal update rule printed in display Eq. (24) (line 451):
$w = w - \eta \frac{\hat{m}}{\sqrt{\hat{v} + \epsilon}}$, which places $+\epsilon$ inside the
square root rather than outside as in line 424 and Kingma–Ba (2015). -/
noncomputable def paperEq451Step {ι : Type*} (cfg : AdamParams)
    (st : AdamState ι) (g : ι → ℝ) : AdamState ι :=
  let t := st.step + 1
  let m : ι → ℝ := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i
  let v : ι → ℝ := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2
  let mHat : ι → ℝ := fun i ↦ m i / (1 - cfg.beta1 ^ t)
  let vHat : ι → ℝ := fun i ↦ v i / (1 - cfg.beta2 ^ t)
  { step := t
    params := fun i ↦ st.params i - cfg.lr * (mHat i / Real.sqrt (vHat i + cfg.eps))
    firstMoment := m
    secondMoment := v }

/-- Definitional unfolding of `paperEq451Step`. -/
theorem paperEq451Step_def {ι : Type*} (cfg : AdamParams)
    (st : AdamState ι) (g : ι → ℝ) :
    paperEq451Step cfg st g =
      { step := st.step + 1
        params := fun i ↦ st.params i - cfg.lr *
          (((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
              (1 - cfg.beta1 ^ (st.step + 1))) /
            Real.sqrt ((cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2) /
              (1 - cfg.beta2 ^ (st.step + 1)) + cfg.eps))
        firstMoment := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i
        secondMoment := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 } :=
  rfl

/-- Compiling counterexample to literal Eq. (24): starting from `example2LayerParams20` with
unit gradient `g = 1` under the paper's default hyperparameters `paperAdamDefaultParams`, the
literal Eq. (24) step differs strictly from the true `autograd` / Kingma–Ba Adam update. -/
theorem exists_paperEq451Step_ne_adamStep :
    ∃ (st : AdamState (Fin 20)) (g : Fin 20 → ℝ) (i : Fin 20),
      (paperEq451Step paperAdamDefaultParams st g).params i ≠
        (adamStep paperAdamDefaultParams st g).params i := by
  refine ⟨AdamState.init example2LayerParams20.inputWeight, fun _ ↦ 1, 0, ?_⟩
  rw [paperEq451Step_def, adamStep_def]
  simp only [AdamState.init_step, AdamState.init_firstMoment, AdamState.init_secondMoment,
    AdamState.init_params, Pi.zero_apply, mul_zero, zero_add, pow_one, one_pow, mul_one]
  have hβ1 : 1 - paperAdamDefaultParams.beta1 ≠ 0 := by
    simp [paperAdamDefaultParams]; norm_num
  have hβ2 : 1 - paperAdamDefaultParams.beta2 ≠ 0 := by
    simp [paperAdamDefaultParams]; norm_num
  rw [div_self hβ1, div_self hβ2, Real.sqrt_one]
  have hε : 0 < paperAdamDefaultParams.eps := paperAdamDefaultParams_isAdmissible.eps_pos
  have hlr : 0 < paperAdamDefaultParams.lr := paperAdamDefaultParams_isAdmissible.lr_pos
  have hsq : 1 + paperAdamDefaultParams.eps < (1 + paperAdamDefaultParams.eps) ^ 2 := by
    nlinarith
  have hlt : Real.sqrt (1 + paperAdamDefaultParams.eps) < 1 + paperAdamDefaultParams.eps := by
    calc Real.sqrt (1 + paperAdamDefaultParams.eps)
        < Real.sqrt ((1 + paperAdamDefaultParams.eps) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 1 + paperAdamDefaultParams.eps := Real.sqrt_sq (by linarith)
  have hden : 0 < Real.sqrt (1 + paperAdamDefaultParams.eps) :=
    Real.sqrt_pos.mpr (by linarith)
  have hfrac : paperAdamDefaultParams.lr * (1 / (1 + paperAdamDefaultParams.eps)) <
      paperAdamDefaultParams.lr * (1 / Real.sqrt (1 + paperAdamDefaultParams.eps)) :=
    mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hden hlt) hlr
  linarith

end AdamOptimizer

/-! ### Convexity, Concavity, and Volatility Monotonicity (Theorem 3.2) -/

section ConvexityAndVolatility

private lemma hasDerivAt_prod_fst (y t : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (y', t)) ((1 : ℝ), (0 : ℝ)) y :=
  (hasDerivAt_id y).prodMk (hasDerivAt_const y t)

private lemma hasDerivAt_prod_snd (y t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ (y, t')) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t y).prodMk (hasDerivAt_id t)

private lemma deriv_fst_eq_fderiv {G : ℝ × ℝ → ℝ} {y t : ℝ}
    (hG : DifferentiableAt ℝ G (y, t)) :
    deriv (fun y' ↦ G (y', t)) y = fderiv ℝ G (y, t) (1, 0) :=
  (hG.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prod_fst y t)).deriv

private lemma deriv_snd_eq_fderiv {G : ℝ × ℝ → ℝ} {y t : ℝ}
    (hG : DifferentiableAt ℝ G (y, t)) :
    deriv (fun t' ↦ G (y, t')) t = fderiv ℝ G (y, t) (0, 1) :=
  (hG.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_snd y t)).deriv

/-- Symmetry of mixed second partial derivatives for $C^2$ functions on $\mathbb{R} \times
\mathbb{R}$: $\partial_t \partial_y g(y, t) = \partial_y \partial_t g(y, t)$. -/
theorem deriv_deriv_swap {g : ℝ → ℝ → ℝ} {y t : ℝ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (y, t)) :
    deriv (fun t' ↦ deriv (fun y' ↦ g y' t') y) t =
      deriv (fun y' ↦ deriv (fun t' ↦ g y' t') t) y := by
  let G := Function.uncurry g
  obtain ⟨U, hU, hG_on⟩ := hg.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hyt⟩
  have hG_diff : ∀ p ∈ V, DifferentiableAt ℝ G p := fun p hp ↦
    ((hG_on.mono hVU) p hp).contDiffAt (hV_open.mem_nhds hp) |>.differentiableAt two_ne_zero
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ G) (y, t) :=
    hg.fderiv_right_succ.differentiableAt one_ne_zero
  have h_ty : HasDerivAt (fun t' ↦ fderiv ℝ G (y, t') (1, 0))
      (fderiv ℝ (fderiv ℝ G) (y, t) (0, 1) (1, 0)) t := by
    have hcomp : HasDerivAt (fun t' ↦ fderiv ℝ G (y, t'))
        (fderiv ℝ (fderiv ℝ G) (y, t) (0, 1)) t :=
      hfderiv_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_snd y t)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hcomp
  have h_yt : HasDerivAt (fun y' ↦ fderiv ℝ G (y', t) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (y, t) (1, 0) (0, 1)) y := by
    have hcomp : HasDerivAt (fun y' ↦ fderiv ℝ G (y', t))
        (fderiv ℝ (fderiv ℝ G) (y, t) (1, 0)) y :=
      hfderiv_diff.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prod_fst y t)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt y hcomp
  have hev_t : (fun t' ↦ deriv (fun y' ↦ g y' t') y) =ᶠ[𝓝 t]
      fun t' ↦ fderiv ℝ G (y, t') (1, 0) := by
    filter_upwards [(hasDerivAt_prod_snd y t).continuousAt.preimage_mem_nhds
      (hV_open.mem_nhds hyt)] with t' ht'
    exact deriv_fst_eq_fderiv (hG_diff (y, t') ht')
  have hev_y : (fun y' ↦ deriv (fun t' ↦ g y' t') t) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ G (y', t) (0, 1) := by
    filter_upwards [(hasDerivAt_prod_fst y t).continuousAt.preimage_mem_nhds
      (hV_open.mem_nhds hyt)] with y' hy'
    exact deriv_snd_eq_fderiv (hG_diff (y', t) hy')
  rw [hev_t.deriv_eq, h_ty.deriv, hev_y.deriv_eq, h_yt.deriv]
  exact hg.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

/-- Symmetry of mixed third partial derivatives for $C^3$ functions on $\mathbb{R} \times
\mathbb{R}$: $\partial_t \partial_{yy} g(y, t) = \partial_{yy} \partial_t g(y, t)$. -/
theorem deriv_deriv_deriv_swap {g : ℝ → ℝ → ℝ} {y t : ℝ}
    (hg : ContDiffAt ℝ 3 (Function.uncurry g) (y, t)) :
    deriv (fun t' ↦ deriv (deriv fun y' ↦ g y' t') y) t =
      deriv (deriv fun y' ↦ deriv (fun t' ↦ g y' t') t) y := by
  let G := Function.uncurry g
  obtain ⟨U, hU, hG_on⟩ := hg.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hyt⟩
  have hV_nhds : V ∈ 𝓝 (y, t) := hV_open.mem_nhds hyt
  have hG_cd3 : ∀ p ∈ V, ContDiffAt ℝ 3 G p := fun p hp ↦
    (hG_on.mono hVU) p hp |>.contDiffAt (hV_open.mem_nhds hp)
  have hG_diff : ∀ p ∈ V, DifferentiableAt ℝ G p := fun p hp ↦
    (hG_cd3 p hp).differentiableAt (by norm_num)
  let g₁ : ℝ → ℝ → ℝ := fun y' t' ↦ fderiv ℝ G (y', t') (1, 0)
  have hg₁_cd2 : ContDiffAt ℝ 2 (Function.uncurry g₁) (y, t) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.of_le le_top).comp
      (y, t) hg.fderiv_right_succ
  have hev_inner : (fun t' ↦ deriv (deriv fun y' ↦ g y' t') y) =ᶠ[𝓝 t]
      fun t' ↦ deriv (fun y' ↦ g₁ y' t') y := by
    filter_upwards [(hasDerivAt_prod_snd y t).continuousAt.preimage_mem_nhds hV_nhds] with t' ht'
    have hev_y' : (fun y' ↦ deriv (fun y'' ↦ g y'' t') y') =ᶠ[𝓝 y] fun y' ↦ g₁ y' t' := by
      filter_upwards [(hasDerivAt_prod_fst y t').continuousAt.preimage_mem_nhds
        (hV_open.mem_nhds ht')] with y' hy'
      exact deriv_fst_eq_fderiv (hG_diff (y', t') hy')
    exact hev_y'.deriv_eq
  have hev_outer : (fun y' ↦ deriv (fun t' ↦ g₁ y' t') t) =ᶠ[𝓝 y]
      fun y' ↦ deriv (fun t' ↦ deriv (fun y'' ↦ g y'' t') y') t := by
    filter_upwards [(hasDerivAt_prod_fst y t).continuousAt.preimage_mem_nhds hV_nhds] with y' hy'
    have hev_t' : (fun t' ↦ g₁ y' t') =ᶠ[𝓝 t] fun t' ↦ deriv (fun y'' ↦ g y'' t') y' := by
      filter_upwards [(hasDerivAt_prod_snd y' t).continuousAt.preimage_mem_nhds
        (hV_open.mem_nhds hy')] with t' ht'
      exact (deriv_fst_eq_fderiv (hG_diff (y', t') ht')).symm
    exact hev_t'.deriv_eq
  have hev_swap : (fun y' ↦ deriv (fun t' ↦ deriv (fun y'' ↦ g y'' t') y') t) =ᶠ[𝓝 y]
      fun y' ↦ deriv (fun y'' ↦ deriv (fun t' ↦ g y'' t') t) y' := by
    filter_upwards [(hasDerivAt_prod_fst y t).continuousAt.preimage_mem_nhds hV_nhds] with y' hy'
    exact deriv_deriv_swap ((hG_cd3 (y', t) hy').of_le (by norm_num))
  rw [hev_inner.deriv_eq, deriv_deriv_swap hg₁_cd2, hev_outer.deriv_eq, hev_swap.deriv_eq]

/-- Log-spot second derivative identity: for any $f : \mathbb{R} \to \mathbb{R}$ twice
differentiable near $\exp y$,
$\mathrm{e}^{2y} f''(\mathrm{e}^y) = (f \circ \exp)''(y) - (f \circ \exp)'(y)$. -/
theorem exp_two_mul_deriv_deriv_eq {f : ℝ → ℝ} {y : ℝ}
    (hf : ∀ᶠ x in 𝓝 (Real.exp y), DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) (Real.exp y)) :
    Real.exp (2 * y) * deriv (deriv f) (Real.exp y) =
      deriv (deriv fun y' ↦ f (Real.exp y')) y - deriv (fun y' ↦ f (Real.exp y')) y := by
  have h1 : HasDerivAt (fun y' ↦ f (Real.exp y')) (deriv f (Real.exp y) * Real.exp y) y :=
    hf.self_of_nhds.hasDerivAt.comp y (Real.hasDerivAt_exp y)
  rw [TauCeti.deriv_deriv_comp_exp hf', h1.deriv,
    show (2 : ℝ) * y = ((2 : ℕ) : ℝ) * y by norm_num, Real.exp_nat_mul]
  ring

private lemma contDiffAt_slice_fst {F : ℝ × ℝ → ℝ} {k : WithTop ℕ∞} {y t : ℝ}
    (hF : ContDiffAt ℝ k F (y, t)) : ContDiffAt ℝ k (fun y' ↦ F (y', t)) y :=
  hF.comp y (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_slice_snd {F : ℝ × ℝ → ℝ} {k : WithTop ℕ∞} {y t : ℝ}
    (hF : ContDiffAt ℝ k F (y, t)) : ContDiffAt ℝ k (fun t' ↦ F (y, t')) t :=
  hF.comp t (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_deriv_slice_fst {g : ℝ → ℝ → ℝ} {k : ℕ} {y t : ℝ}
    (hg : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry g) (y, t)) :
    ContDiffAt ℝ k (Function.uncurry fun y' t' ↦ deriv (fun y'' ↦ g y'' t') y') (y, t) := by
  let G := Function.uncurry g
  obtain ⟨U, hU, hG_on⟩ := hg.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hyt⟩
  have hcd : ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ fderiv ℝ G p ((1 : ℝ), (0 : ℝ))) (y, t) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.of_le le_top).comp
      (y, t) hg.fderiv_right_succ
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [hV_open.mem_nhds hyt] with p hp
  have hdiff : DifferentiableAt ℝ G p :=
    ((hG_on.mono hVU) p hp).contDiffAt (hV_open.mem_nhds hp) |>.differentiableAt (by simp)
  exact deriv_fst_eq_fderiv hdiff

private lemma contDiffAt_deriv_deriv_slice_fst {g : ℝ → ℝ → ℝ} {k : ℕ} {y t : ℝ}
    (hg : ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry g) (y, t)) :
    ContDiffAt ℝ k
      (Function.uncurry fun y' t' ↦ deriv (deriv fun y'' ↦ g y'' t') y') (y, t) :=
  contDiffAt_deriv_slice_fst (k := k) (contDiffAt_deriv_slice_fst (k := k + 1) hg)

private lemma deriv_nonpos_of_antitoneOn_Ioi {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) : deriv f x ≤ 0 := by
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  exact hf.derivWithin_nonpos
private lemma deriv_nonneg_of_monotoneOn_Ioi {f : ℝ → ℝ} (hf : MonotoneOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) : 0 ≤ deriv f x := by
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  exact hf.derivWithin_nonneg
private lemma contDiffAt_u_comp_exp {u : ℝ → ℝ → ℝ} {y t : ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (Real.exp y, t)) :
    ContDiffAt ℝ 4 (Function.uncurry fun y' t' ↦ u (Real.exp y') t') (y, t) :=
  hu.comp (y, t) ((contDiff_exp.contDiffAt.comp (y, t) contDiffAt_fst).prodMk contDiffAt_snd)
private lemma zRev_eq_diff_deriv (u : ℝ → ℝ → ℝ) {t y : ℝ}
    (hu : ∀ᶠ x in 𝓝 (Real.exp y), ContDiffAt ℝ 2 (fun x' ↦ u x' t) x) :
    Real.exp (2 * y) * deriv (deriv fun x ↦ u x t) (Real.exp y) =
      deriv (deriv fun y' ↦ u (Real.exp y') t) y - deriv (fun y' ↦ u (Real.exp y') t) y :=
  exp_two_mul_deriv_deriv_eq (hu.mono fun _ hx ↦ hx.differentiableAt two_ne_zero)
    hu.self_of_nhds.differentiableAt_deriv_two

private lemma contDiffAt_spot_of_log_mem {u : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)} {t' x : ℝ}
    (hV_cd : ∀ p ∈ V, ContDiffAt ℝ 4 (Function.uncurry fun y' τ ↦ u (Real.exp y') τ) p)
    (hx : 0 < x) (hxV : (Real.log x, t') ∈ V) :
    ContDiffAt ℝ 2 (fun x' ↦ u x' t') x := by
  have hslice : ContDiffAt ℝ 2 (fun y' ↦ u (Real.exp y') t') (Real.log x) :=
    contDiffAt_slice_fst ((hV_cd (Real.log x, t') hxV).of_le (by norm_num))
  refine (hslice.comp x (Real.contDiffAt_log.mpr hx.ne')).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with x' hx'
  simp [Real.exp_log hx']

private lemma le_of_Ioi_of_continuousOn {f g : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 T))
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Icc 0 T))
    (hIoi : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc 0 T → f s t ≤ g s t) :
    ∀ ⦃s⦄, 0 ≤ s → ∀ ⦃t⦄, t ∈ Icc 0 T → f s t ≤ g s t := by
  intro s hs t ht
  rcases hs.eq_or_lt with rfl | hs0
  · have hne : (𝓝[Ioi 0] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
    have tend : ∀ {h : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Icc 0 T) →
        Tendsto (fun x ↦ h x t) (𝓝[Ioi 0] 0) (𝓝 (h 0 t)) := fun {h} hh ↦
      ((hh.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, ht⟩) (0 : ℝ) le_rfl).mono Ioi_subset_Ici_self |>.tendsto
    exact le_of_tendsto_of_tendsto (tend hf) (tend hg) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hIoi hx ht)
  · exact hIoi hs0 ht

/-- **Log-spot second-derivative parabolic transport identity**:
if $u(s, t)$ is $C^4$ near $(\mathrm{e}^y, t)$ and solves the local-volatility Black–Scholes PDE
$u_t + \frac{1}{2} \alpha(s, t)^2 s^2 u_{ss} + r(t)(s u_s - u) = 0$ on $(0, \infty)$ at time $t$,
then $z(y, t) := \mathrm{e}^{2y} u_{ss}(\mathrm{e}^y, t)$ solves the parabolic PDE
$$z_t + A(y, t) z_{yy} + B(y, t) z_y + C(y, t) z = 0$$
where $A(y, t) = \frac{1}{2} \alpha(\mathrm{e}^y, t)^2$,
$B(y, t) = 2 A_y(y, t) + r(t) - A(y, t)$, and
$C(y, t) = A_{yy}(y, t) - A_y(y, t) - r(t)$. -/
theorem pde_logSpot_secondDeriv_transport
    {u α : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {y t : ℝ}
    (hu : ∀ s, 0 < s → ContDiffAt ℝ 4 (Function.uncurry u) (s, t))
    (hα : ContDiffAt ℝ 2 (fun x ↦ α x t) (Real.exp y))
    (hpde : ∀ s, 0 < s →
      deriv (fun τ ↦ u s τ) t + α s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u x t) s +
        r t * (s * deriv (fun x ↦ u x t) s - u s t) = 0) :
    let z : ℝ → ℝ → ℝ :=
      fun y' t' ↦ Real.exp (2 * y') * deriv (deriv fun x ↦ u x t') (Real.exp y')
    let A : ℝ → ℝ := fun y' ↦ α (Real.exp y') t ^ 2 / 2
    deriv (fun t' ↦ z y t') t +
        A y * deriv (deriv fun y' ↦ z y' t) y +
        (2 * deriv A y + r t - A y) * deriv (fun y' ↦ z y' t) y +
        (deriv (deriv A) y - deriv A y - r t) * z y t = 0 := by
  intro z A
  let uTilde : ℝ → ℝ → ℝ := fun y' t' ↦ u (Real.exp y') t'
  let zTilde : ℝ → ℝ → ℝ := fun y' t' ↦
    deriv (deriv fun y'' ↦ uTilde y'' t') y' - deriv (fun y'' ↦ uTilde y'' t') y'
  have huTilde : ∀ y', ContDiffAt ℝ 4 (Function.uncurry uTilde) (y', t) := fun y' ↦
    contDiffAt_u_comp_exp (hu (Real.exp y') (Real.exp_pos y'))
  obtain ⟨U, hU, hU_on⟩ := (huTilde y).contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hyt⟩
  have hV_cd : ∀ p ∈ V, ContDiffAt ℝ 4 (Function.uncurry uTilde) p := fun p hp ↦
    (hU_on.mono hVU) p hp |>.contDiffAt (hV_open.mem_nhds hp)
  have hzt_eq : (fun t' ↦ z y t') =ᶠ[𝓝 t] fun t' ↦ zTilde y t' := by
    filter_upwards [(hasDerivAt_prod_snd y t).continuousAt.preimage_mem_nhds
      (hV_open.mem_nhds hyt)] with t' ht'
    refine zRev_eq_diff_deriv u ?_
    have hcont : ContinuousAt (fun x' ↦ (Real.log x', t')) (Real.exp y) :=
      (Real.continuousAt_log (Real.exp_pos y).ne').prodMk continuousAt_const
    have hmem : (Real.log (Real.exp y), t') ∈ V := by simpa [Real.log_exp] using ht'
    filter_upwards [Ioi_mem_nhds (Real.exp_pos y),
      hcont.preimage_mem_nhds (hV_open.mem_nhds hmem)] with x hx hxV
    exact contDiffAt_spot_of_log_mem hV_cd hx hxV
  have hzy_eq : ∀ y', z y' t = zTilde y' t := fun y' ↦ by
    refine zRev_eq_diff_deriv u ?_
    filter_upwards [Ioi_mem_nhds (Real.exp_pos y')] with x hx
    exact contDiffAt_slice_fst ((hu x hx).of_le (by norm_num))
  have hz₁_cd : ContDiffAt ℝ 2
      (Function.uncurry fun y' t' ↦ deriv (deriv fun y'' ↦ uTilde y'' t') y') (y, t) :=
    contDiffAt_deriv_deriv_slice_fst (k := 2) (huTilde y)
  have hz₂_cd : ContDiffAt ℝ 3
      (Function.uncurry fun y' t' ↦ deriv (fun y'' ↦ uTilde y'' t') y') (y, t) :=
    contDiffAt_deriv_slice_fst (k := 3) (huTilde y)
  have hzt_deriv : deriv (fun t' ↦ z y t') t =
      deriv (deriv fun y' ↦ deriv (fun t' ↦ uTilde y' t') t) y -
        deriv (fun y' ↦ deriv (fun t' ↦ uTilde y' t') t) y := by
    rw [hzt_eq.deriv_eq]
    have hd1 : DifferentiableAt ℝ (fun t' ↦ deriv (deriv fun y'' ↦ uTilde y'' t') y) t :=
      (contDiffAt_slice_snd hz₁_cd).differentiableAt two_ne_zero
    have hd2 : DifferentiableAt ℝ (fun t' ↦ deriv (fun y'' ↦ uTilde y'' t') y) t :=
      (contDiffAt_slice_snd hz₂_cd).differentiableAt (by norm_num)
    dsimp only [zTilde]
    rw [deriv_fun_sub hd1 hd2,
      deriv_deriv_deriv_swap ((huTilde y).of_le (by norm_num)),
      deriv_deriv_swap ((huTilde y).of_le (by norm_num))]
  let P₀ : ℝ → ℝ := fun y' ↦
    deriv (fun t' ↦ uTilde y' t') t + A y' * zTilde y' t +
      r t * (deriv (fun y'' ↦ uTilde y'' t) y' - uTilde y' t)
  have hP₀_zero : P₀ = 0 := by
    ext y'
    have hux : ∀ x, 0 < x → ContDiffAt ℝ 2 (fun x' ↦ u x' t) x := fun x hx ↦
      contDiffAt_slice_fst ((hu x hx).of_le (by norm_num))
    have hp := pde_comp_exp (α (Real.exp y') t) (r t)
      ((hux (Real.exp y') (Real.exp_pos y')).differentiableAt_deriv_two)
    have hz_id : Real.exp y' ^ 2 * deriv (deriv fun x ↦ u x t) (Real.exp y') = zTilde y' t := by
      rw [← hzy_eq y']
      dsimp only [z]
      rw [show (2 : ℝ) * y' = ((2 : ℕ) : ℝ) * y' by norm_num, Real.exp_nat_mul]
    dsimp only [P₀]
    rw [← hz_id]
    calc deriv (fun t' ↦ uTilde y' t') t +
            A y' * (Real.exp y' ^ 2 * deriv (deriv fun x ↦ u x t) (Real.exp y')) +
            r t * (deriv (fun y'' ↦ uTilde y'' t) y' - uTilde y' t)
        = deriv (fun t' ↦ u (Real.exp y') t') t +
            α (Real.exp y') t ^ 2 / 2 * deriv (deriv fun y'' ↦ u (Real.exp y'') t) y' +
            (r t - α (Real.exp y') t ^ 2 / 2) * deriv (fun y'' ↦ u (Real.exp y'') t) y' -
            r t * u (Real.exp y') t := by
          rw [hz_id]
          dsimp only [A, zTilde, uTilde]
          ring
      _ = deriv (fun t' ↦ u (Real.exp y') t') t +
            α (Real.exp y') t ^ 2 * Real.exp y' ^ 2 / 2 *
              deriv (deriv fun x ↦ u x t) (Real.exp y') +
            r t * (Real.exp y' * deriv (fun x ↦ u x t) (Real.exp y') - u (Real.exp y') t) := hp
      _ = 0 := hpde (Real.exp y') (Real.exp_pos y')
  have hA_cd : ContDiffAt ℝ 2 A y :=
    ((hα.comp y contDiff_exp.contDiffAt).pow 2).div_const 2
  have hz_cd : ContDiffAt ℝ 2 (fun y' ↦ zTilde y' t) y :=
    (contDiffAt_slice_fst hz₁_cd).sub (contDiffAt_slice_fst (hz₂_cd.of_le (by norm_num)))
  have hut_cd : ContDiffAt ℝ 3 (fun y' ↦ deriv (fun t' ↦ uTilde y' t') t) y := by
    let G := Function.uncurry uTilde
    have hcd : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ fderiv ℝ G p ((0 : ℝ), (1 : ℝ))) (y, t) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.of_le le_top).comp
        (y, t) (huTilde y).fderiv_right_succ
    refine (contDiffAt_slice_fst hcd).congr_of_eventuallyEq ?_
    filter_upwards [(hasDerivAt_prod_fst y t).continuousAt.preimage_mem_nhds
      (hV_open.mem_nhds hyt)] with y' hy'
    exact deriv_snd_eq_fderiv ((hV_cd (y', t) hy').differentiableAt (by norm_num))
  have hru_cd : ContDiffAt ℝ 3
      (fun y' ↦ r t * (deriv (fun y'' ↦ uTilde y'' t) y' - uTilde y' t)) y :=
    contDiffAt_const.mul
      ((contDiffAt_slice_fst hz₂_cd).sub ((contDiffAt_slice_fst (huTilde y)).of_le (by norm_num)))
  have hAz_cd : ContDiffAt ℝ 2 (fun y' ↦ A y' * zTilde y' t) y := hA_cd.mul hz_cd
  have hP₀_d1 : deriv P₀ y = 0 := by rw [hP₀_zero]; simp
  have hP₀_d1_eq : deriv P₀ y =
      deriv (fun y' ↦ deriv (fun t' ↦ uTilde y' t') t) y +
        (deriv A y * zTilde y t + A y * deriv (fun y' ↦ zTilde y' t) y) +
        r t * zTilde y t := by
    have h1 := hut_cd.differentiableAt (by norm_num)
    have h2 := hAz_cd.differentiableAt two_ne_zero
    have h3 := hru_cd.differentiableAt (by norm_num)
    have hprod : deriv (fun y' ↦ A y' * zTilde y' t) y =
        deriv A y * zTilde y t + A y * deriv (fun y' ↦ zTilde y' t) y :=
      deriv_fun_mul (hA_cd.differentiableAt two_ne_zero) (hz_cd.differentiableAt two_ne_zero)
    have hru1 : deriv (fun y' ↦ r t * (deriv (fun y'' ↦ uTilde y'' t) y' - uTilde y' t)) y =
        r t * zTilde y t := by
      have hd_u' := (contDiffAt_slice_fst hz₂_cd).differentiableAt (by norm_num)
      have hd_u := (contDiffAt_slice_fst (huTilde y)).differentiableAt (by norm_num)
      exact ((hd_u'.hasDerivAt.sub hd_u.hasDerivAt).const_mul (r t)).deriv
    rw [← hprod, ← hru1, deriv_fun_add (h1.fun_add h2) h3, deriv_fun_add h1 h2]
  have hP₀_d2 : deriv (deriv P₀) y = 0 := by rw [hP₀_zero]; simp
  have hP₀_d2_eq : deriv (deriv P₀) y =
      deriv (deriv fun y' ↦ deriv (fun t' ↦ uTilde y' t') t) y +
        (deriv (deriv A) y * zTilde y t + 2 * deriv A y * deriv (fun y' ↦ zTilde y' t) y +
          A y * deriv (deriv fun y' ↦ zTilde y' t) y) +
        r t * deriv (fun y' ↦ zTilde y' t) y := by
    have h1' := (hut_cd.of_le (by norm_num)).differentiableAt_deriv_two
    have h2' := hAz_cd.differentiableAt_deriv_two
    have h3' := (hru_cd.of_le (by norm_num)).differentiableAt_deriv_two
    have hev_d1 : deriv P₀ =ᶠ[𝓝 y]
        fun y' ↦ deriv (fun y'' ↦ deriv (fun t' ↦ uTilde y'' t') t) y' +
          deriv (fun y'' ↦ A y'' * zTilde y'' t) y' +
          deriv (fun y'' ↦ r t * (deriv (fun y''' ↦ uTilde y''' t) y'' - uTilde y'' t)) y' := by
      filter_upwards [hut_cd.eventually_differentiableAt (by norm_num),
        hAz_cd.eventually_differentiableAt (by norm_num),
        hru_cd.eventually_differentiableAt (by norm_num)] with y' hy1 hy2 hy3
      rw [deriv_fun_add (hy1.fun_add hy2) hy3, deriv_fun_add hy1 hy2]
    have hev_Az : deriv (fun y' ↦ A y' * zTilde y' t) =ᶠ[𝓝 y]
        fun y' ↦ deriv A y' * zTilde y' t + A y' * deriv (fun y'' ↦ zTilde y'' t) y' := by
      filter_upwards [hA_cd.eventually_differentiableAt (by norm_num),
        hz_cd.eventually_differentiableAt (by norm_num)] with y' hyA hyz
      exact deriv_fun_mul hyA hyz
    have hAz_d2 : deriv (deriv fun y' ↦ A y' * zTilde y' t) y =
        deriv (deriv A) y * zTilde y t + 2 * deriv A y * deriv (fun y' ↦ zTilde y' t) y +
          A y * deriv (deriv fun y' ↦ zTilde y' t) y := by
      have hdA := hA_cd.differentiableAt two_ne_zero
      have hdA' := hA_cd.differentiableAt_deriv_two
      have hdz := hz_cd.differentiableAt two_ne_zero
      have hdz' := hz_cd.differentiableAt_deriv_two
      rw [hev_Az.deriv_eq, deriv_fun_add (hdA'.fun_mul hdz) (hdA.fun_mul hdz'),
        deriv_fun_mul hdA' hdz, deriv_fun_mul hdA hdz']
      ring
    have hev_ru : deriv (fun y' ↦ r t * (deriv (fun y'' ↦ uTilde y'' t) y' - uTilde y' t)) =ᶠ[𝓝 y]
        fun y' ↦ r t * zTilde y' t := by
      filter_upwards [(contDiffAt_slice_fst hz₂_cd).eventually_differentiableAt (by norm_num),
        (contDiffAt_slice_fst (huTilde y)).eventually_differentiableAt (by norm_num)]
        with y' hy2 hy1
      exact ((hy2.hasDerivAt.sub hy1.hasDerivAt).const_mul (r t)).deriv
    have hru_d2 :
        deriv (deriv fun y' ↦ r t * (deriv (fun y'' ↦ uTilde y'' t) y' - uTilde y' t)) y =
          r t * deriv (fun y' ↦ zTilde y' t) y := by
      rw [hev_ru.deriv_eq, ((hz_cd.differentiableAt two_ne_zero).hasDerivAt.const_mul (r t)).deriv]
    rw [hev_d1.deriv_eq, deriv_fun_add (h1'.fun_add h2') h3', deriv_fun_add h1' h2', hAz_d2, hru_d2]
  have hz_fun_eq : (fun y' ↦ z y' t) = fun y' ↦ zTilde y' t := funext hzy_eq
  rw [hz_fun_eq, hzy_eq y, hzt_deriv]
  linear_combination (hP₀_d2_eq.symm.trans hP₀_d2) - (hP₀_d1_eq.symm.trans hP₀_d1)

/-- Concavity preservation for classical local-volatility Black–Scholes PDE solutions (Theorem 3.2,
first part): if $u(s, t)$ solves the Black–Scholes PDE with local volatility $\alpha(s, t)$ on
$(0, \infty) \times (0, T)$, $u(\cdot, T) = g$ is concave on $[0, \infty)$ and differentiable on
$(0, \infty)$, and $\mathrm{e}^{2y} u_{ss}(\mathrm{e}^y, T - \tau)$ is bounded above on
$[0, T] \times \mathbb{R}$, then $s \mapsto u(s, t)$ is concave on $[0, \infty)$ for every
$t \in [0, T]$. -/
theorem blackScholes_concaveOn_of_terminal_concave
    {u α : ℝ → ℝ → ℝ} {r g : ℝ → ℝ} {T Λ M₁ M₂ R : ℝ}
    (hT : 0 ≤ T)
    (hα_bdd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α s t ^ 2 ≤ Λ)
    (hAy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (fun y' ↦ α (Real.exp y') t ^ 2 / 2) y| ≤ M₁)
    (hAyy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (deriv fun y' ↦ α (Real.exp y') t ^ 2 / 2) y| ≤ M₂)
    (hr : ∀ ⦃t⦄, t ∈ Ioo 0 T → |r t| ≤ R)
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 T))
    (huss_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv fun x ↦ u x p.2) p.1) (Ioi 0 ×ˢ Icc 0 T))
    (hu_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 4 (Function.uncurry u) (s, t))
    (hα_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ α x t) s)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u s τ) t + α s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u x t) s +
        r t * (s * deriv (fun x ↦ u x t) s - u s t) = 0)
    (hterminal : ∀ ⦃s⦄, 0 ≤ s → u s T = g s)
    (hg_conc : ConcaveOn ℝ (Ici 0) g)
    (hg_diff : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g s)
    (hz_bdd : BddAbove (Function.uncurry
      (fun τ y ↦ Real.exp (2 * y) * deriv (deriv fun x ↦ u x (T - τ)) (Real.exp y)) ''
        Icc 0 T ×ˢ univ)) :
    ∀ t ∈ Icc 0 T, ConcaveOn ℝ (Ici 0) (fun s ↦ u s t) := by
  let zRev : ℝ → ℝ → ℝ := fun τ y ↦
    Real.exp (2 * y) * deriv (deriv fun x ↦ u x (T - τ)) (Real.exp y)
  let a : ℝ → ℝ → ℝ := fun τ y ↦ α (Real.exp y) (T - τ) ^ 2 / 2
  let b : ℝ → ℝ → ℝ := fun τ y ↦ 2 * deriv (a τ) y + r (T - τ) - a τ y
  let c : ℝ → ℝ → ℝ := fun τ y ↦ deriv (deriv (a τ)) y - deriv (a τ) y - r (T - τ)
  have hz_nonpos : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, zRev τ y ≤ 0 := by
    refine TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := a) (b := b) (c := c) (u := zRev) (v := fun _ _ ↦ 0)
      (Lam := |Λ| / 2) (β := 2 * |M₁| + |R| + |Λ| / 2) (γ := |M₂| + |M₁| + |R|)
      (fun τ _ y ↦ by positivity)
      (fun τ hτ y ↦ by
        have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have h1 := (hα_bdd (Real.exp_pos y) ht).trans (le_abs_self Λ)
        dsimp only [a]
        nlinarith [abs_nonneg Λ, sq_nonneg y])
      (fun τ hτ y ↦ by
        have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have h1 := (hAy_bdd (y := y) ht).trans (le_abs_self M₁)
        have h2 := (hr ht).trans (le_abs_self R)
        have h3 := (hα_bdd (Real.exp_pos y) ht).trans (le_abs_self Λ)
        have ha_nonneg : 0 ≤ a τ y := by dsimp only [a]; positivity
        have htri1 := abs_add_le (2 * deriv (a τ) y + r (T - τ)) (-a τ y)
        have htri2 := abs_add_le (2 * deriv (a τ) y) (r (T - τ))
        rw [abs_neg, abs_of_nonneg ha_nonneg] at htri1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
        have hle : |b τ y| ≤ 2 * |M₁| + |R| + |Λ| / 2 := by
          have hb_eq : b τ y = 2 * deriv (a τ) y + r (T - τ) + -a τ y := sub_eq_add_neg _ _
          dsimp only [a] at h3 ha_nonneg htri1 htri2 ⊢
          rw [hb_eq]
          linarith
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * |M₁| + |R| + |Λ| / 2)
          (abs_nonneg y)])
      (fun τ hτ y ↦ by
        have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have h1 := (le_abs_self _).trans ((hAyy_bdd (y := y) ht).trans (le_abs_self M₂))
        have h2 := (neg_le_abs _).trans ((hAy_bdd (y := y) ht).trans (le_abs_self M₁))
        have h3 := (neg_le_abs _).trans ((hr ht).trans (le_abs_self R))
        dsimp only [c, a] at *
        linarith)
      (by
        refine ContinuousOn.mul (by fun_prop) ?_
        refine huss_cont.comp (f := fun p : ℝ × ℝ ↦ (Real.exp p.2, T - p.1)) (by fun_prop)
          fun p hp ↦ ⟨Real.exp_pos p.2, by linarith [hp.1.2], by linarith [hp.1.1]⟩)
      continuousOn_const
      (by simpa [Pi.sub_def] using hz_bdd)
      (fun τ hτ y ↦ by
        have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have huT := contDiffAt_u_comp_exp (hu_cd (Real.exp_pos y) ht)
        have h2 := contDiffAt_slice_fst (contDiffAt_deriv_deriv_slice_fst (k := 2) huT)
        have h1 :=
          contDiffAt_slice_fst (contDiffAt_deriv_slice_fst (k := 2) (huT.of_le (by norm_num)))
        refine (h2.sub h1).congr_of_eventuallyEq ?_
        filter_upwards with y'
        dsimp only [zRev, Pi.sub_apply, Function.uncurry_apply_pair]
        refine zRev_eq_diff_deriv u ?_
        filter_upwards [Ioi_mem_nhds (Real.exp_pos y')] with x hx
        exact contDiffAt_slice_fst ((hu_cd hx ht).of_le (by norm_num)))
      (fun _ _ _ ↦ contDiffAt_const)
      (fun τ hτ y ↦ by
        have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have huT := contDiffAt_u_comp_exp (hu_cd (Real.exp_pos y) ht)
        have hsub_cd : ContDiffAt ℝ 2 (fun τ' : ℝ ↦ T - τ') τ := contDiffAt_const.sub contDiffAt_id
        have hz1 : DifferentiableAt ℝ
            (fun τ' ↦ deriv (deriv fun y'' ↦ u (Real.exp y'') (T - τ')) y) τ :=
          ((contDiffAt_slice_snd (contDiffAt_deriv_deriv_slice_fst (k := 2) huT)).comp τ
            hsub_cd).differentiableAt two_ne_zero
        have hz2 : DifferentiableAt ℝ
            (fun τ' ↦ deriv (fun y'' ↦ u (Real.exp y'') (T - τ')) y) τ :=
          (((contDiffAt_slice_snd (contDiffAt_deriv_slice_fst (k := 3) huT)).of_le
            (by norm_num)).comp τ hsub_cd).differentiableAt (by norm_num)
        refine (hz1.sub hz2).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with τ' hτ'
        have ht' : T - τ' ∈ Ioo 0 T := ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
        dsimp only [zRev, Pi.sub_apply, Function.uncurry_apply_pair]
        refine zRev_eq_diff_deriv u ?_
        filter_upwards [Ioi_mem_nhds (Real.exp_pos y)] with x hx
        exact contDiffAt_slice_fst ((hu_cd hx ht').of_le (by norm_num)))
      (fun _ _ _ ↦ differentiableAt_const _)
      (fun τ hτ y ↦ by
        have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have htrans := pde_logSpot_secondDeriv_transport
          (fun s hs ↦ hu_cd hs ht) (hα_cd (Real.exp_pos y) ht)
          (fun s hs ↦ hpde hs ht) (y := y)
        dsimp only at htrans
        have htime : deriv (fun s ↦ zRev s y) τ =
            -deriv (fun t' ↦ Real.exp (2 * y) * deriv (deriv fun x ↦ u x t') (Real.exp y))
              (T - τ) :=
          deriv_comp_const_sub
            (fun t' ↦ Real.exp (2 * y) * deriv (deriv fun x ↦ u x t') (Real.exp y)) T τ
        simp only [deriv_const', mul_zero, add_zero, sub_zero]
        dsimp only [zRev, b, c, a] at *
        linarith)
      (fun y ↦ by
        simp only [zRev, sub_zero]
        have hev : (fun x ↦ u x T) =ᶠ[𝓝 (Real.exp y)] g := by
          filter_upwards [Ioi_mem_nhds (Real.exp_pos y)] with x hx
          exact hterminal hx.le
        rw [(Filter.EventuallyEq.deriv hev).deriv_eq]
        have hanti : AntitoneOn (deriv g) (Ioi 0) :=
          (hg_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv hg_diff
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (deriv_nonpos_of_antitoneOn_Ioi hanti (Real.exp_pos y)))
  have hconc_Ioo : ∀ t ∈ Ioo 0 T, ConcaveOn ℝ (Ici 0) (fun s ↦ u s t) := by
    intro t ht
    have hcont_t : ContinuousOn (fun s ↦ u s t) (Ici 0) :=
      hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, ht.1.le, ht.2.le⟩
    have hux : ∀ s ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 (fun x ↦ u x t) s := fun s hs ↦
      contDiffAt_slice_fst ((hu_cd hs ht).of_le (by norm_num))
    refine concaveOn_of_deriv2_nonpos (convex_Ici 0) hcont_t ?_ ?_ ?_
    · rw [interior_Ici]
      exact fun s hs ↦ (hux s hs).differentiableAt two_ne_zero |>.differentiableWithinAt
    · rw [interior_Ici]
      exact fun s hs ↦ (hux s hs).differentiableAt_deriv_two.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hle := hz_nonpos (τ := T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (Real.log s)
      dsimp only [zRev] at hle
      rw [show (2 : ℝ) * Real.log s = ((2 : ℕ) : ℝ) * Real.log s by norm_num, Real.exp_nat_mul,
        Real.exp_log hs, sub_sub_cancel] at hle
      dsimp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
      nlinarith [sq_pos_of_pos hs]
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rcases hT.eq_or_lt with rfl | hTpos
    · exact hg_conc.congr fun s hs ↦ (hterminal hs).symm
    · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hxy : a • x + b • y ∈ Ici 0 := convex_Ici 0 hx hy ha hb hab
      have hne : (𝓝[Ioo 0 T] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hTpos.ne]; exact ⟨le_rfl, hTpos.le⟩)
      have htend : ∀ s ∈ Ici (0 : ℝ),
          Tendsto (fun τ ↦ u s τ) (𝓝[Ioo 0 T] 0) (𝓝 (u s 0)) := fun s hs ↦
        (((hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hs, hτ⟩) 0 ⟨le_rfl, hTpos.le⟩).mono Ioo_subset_Icc_self).tendsto
      exact le_of_tendsto_of_tendsto (((htend x hx).const_smul a).add ((htend y hy).const_smul b))
        (htend _ hxy) (by
          filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact (hconc_Ioo τ hτ).2 hx hy ha hb hab)
  · rcases ht.2.eq_or_lt with rfl | htT
    · exact hg_conc.congr fun s hs ↦ (hterminal hs).symm
    · exact hconc_Ioo t ⟨ht0, htT⟩

/-- Convexity preservation for classical local-volatility Black–Scholes PDE solutions (Theorem 3.2,
second part): if $u(s, t)$ solves the Black–Scholes PDE with local volatility $\alpha(s, t)$ on
$(0, \infty) \times (0, T)$, $u(\cdot, T) = g$ is convex on $[0, \infty)$ and differentiable on
$(0, \infty)$, and $\mathrm{e}^{2y} u_{ss}(\mathrm{e}^y, T - \tau)$ is bounded below on
$[0, T] \times \mathbb{R}$, then $s \mapsto u(s, t)$ is convex on $[0, \infty)$ for every
$t \in [0, T]$. -/
theorem blackScholes_convexOn_of_terminal_convex
    {u α : ℝ → ℝ → ℝ} {r g : ℝ → ℝ} {T Λ M₁ M₂ R : ℝ}
    (hT : 0 ≤ T)
    (hα_bdd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α s t ^ 2 ≤ Λ)
    (hAy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (fun y' ↦ α (Real.exp y') t ^ 2 / 2) y| ≤ M₁)
    (hAyy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (deriv fun y' ↦ α (Real.exp y') t ^ 2 / 2) y| ≤ M₂)
    (hr : ∀ ⦃t⦄, t ∈ Ioo 0 T → |r t| ≤ R)
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 T))
    (huss_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv fun x ↦ u x p.2) p.1) (Ioi 0 ×ˢ Icc 0 T))
    (hu_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 4 (Function.uncurry u) (s, t))
    (hα_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ α x t) s)
    (hpde : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u s τ) t + α s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u x t) s +
        r t * (s * deriv (fun x ↦ u x t) s - u s t) = 0)
    (hterminal : ∀ ⦃s⦄, 0 ≤ s → u s T = g s)
    (hg_conv : ConvexOn ℝ (Ici 0) g)
    (hg_diff : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g s)
    (hz_bdd : BddBelow (Function.uncurry
      (fun τ y ↦ Real.exp (2 * y) * deriv (deriv fun x ↦ u x (T - τ)) (Real.exp y)) ''
        Icc 0 T ×ˢ univ)) :
    ∀ t ∈ Icc 0 T, ConvexOn ℝ (Ici 0) (fun s ↦ u s t) := by
  let v : ℝ → ℝ → ℝ := fun s t ↦ -u s t
  have hv_conc : ∀ t ∈ Icc 0 T, ConcaveOn ℝ (Ici 0) (fun s ↦ v s t) := by
    refine blackScholes_concaveOn_of_terminal_concave (u := v) (α := α) (r := r) (g := -g)
      hT hα_bdd hAy_bdd hAyy_bdd hr hu_cont.neg ?_ (fun s hs t ht ↦ (hu_cd hs ht).neg) hα_cd ?_
      (fun s hs ↦ by simp [v, hterminal hs]) hg_conv.neg (fun s hs ↦ (hg_diff s hs).neg) ?_
    · refine huss_cont.neg.congr fun p _ ↦ ?_
      dsimp only [v, Pi.neg_apply]
      simp only [deriv.fun_neg', deriv.fun_neg]
    · intro s hs t ht
      dsimp only [v]
      simp only [deriv.fun_neg', deriv.fun_neg]
      linear_combination -hpde hs ht
    · obtain ⟨m, hm⟩ := hz_bdd
      refine ⟨-m, ?_⟩
      rintro _ ⟨⟨τ, y⟩, hp, rfl⟩
      simp only [Function.uncurry_apply_pair, v, deriv.fun_neg', deriv.fun_neg, mul_neg]
      exact neg_le_neg (hm ⟨(τ, y), hp, rfl⟩)
  intro t ht
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := (hv_conc t ht).2 hx hy ha hb hab
  simp only [v, smul_eq_mul] at h2 ⊢
  linarith

/-- Volatility comparison principle for concave option prices (Theorem 3.2, first part):
if $u_1$ and $u_2$ solve the local-volatility Black–Scholes PDE on $[0, \infty) \times [0, T]$ with
volatilities $\alpha_1(s, t)^2 \le \alpha_2(s, t)^2$, share the same terminal payoff at $t = T$,
satisfy linear spot growth $u_2(s, t) - u_1(s, t) \le A(1 + s)$, and $u_2(\cdot, t)$ is concave on
$(0, \infty)$ for $t \in (0, T)$, then $u_1(s, t) \ge u_2(s, t)$ for all
$(s, t) \in [0, \infty) \times [0, T]$. -/
theorem blackScholes_volatility_antitone_of_concaveOn
    {u₁ u₂ α₁ α₂ : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {T Λ R A : ℝ}
    (hα₁_bdd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ^ 2 ≤ Λ)
    (hα_le : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ^ 2 ≤ α₂ s t ^ 2)
    (hr : ∀ ⦃t⦄, t ∈ Ioo 0 T → |r t| ≤ R)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Ici 0 ×ˢ Icc 0 T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Ici 0 ×ˢ Icc 0 T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₂ s t - u₁ s t ≤ A * (1 + s))
    (hu₁_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ u₁ x t) s)
    (hu₂_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ u₂ x t) s)
    (hu₁_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₁ s τ) t)
    (hu₂_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₂ s τ) t)
    (hpde₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₁ s τ) t + α₁ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₁ x t) s +
        r t * (s * deriv (fun x ↦ u₁ x t) s - u₁ s t) = 0)
    (hpde₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₂ s τ) t + α₂ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₂ x t) s +
        r t * (s * deriv (fun x ↦ u₂ x t) s - u₂ s t) = 0)
    (hterminal : ∀ ⦃s⦄, 0 < s → u₁ s T = u₂ s T)
    (hu₂_conc : ∀ t ∈ Ioo 0 T, ConcaveOn ℝ (Ioi 0) (fun s ↦ u₂ s t)) :
    ∀ ⦃s⦄, 0 ≤ s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₂ s t ≤ u₁ s t := by
  refine le_of_Ioi_of_continuousOn hu₂_cont hu₁_cont ?_
  refine TauCeti.Finance.le_of_pde_le_of_terminal_le hα₁_bdd hr
    (hu₂_cont.mono (prod_mono Ioi_subset_Ici_self Subset.rfl))
    (hu₁_cont.mono (prod_mono Ioi_subset_Ici_self Subset.rfl))
    hgrowth hu₂_cd hu₁_cd hu₂_diff hu₁_diff (fun s hs t ht ↦ ?_)
    (fun s hs ↦ (hterminal hs).ge)
  have hanti : AntitoneOn (deriv fun x ↦ u₂ x t) (Ioi 0) :=
    (hu₂_conc t ht).antitoneOn_deriv fun x hx ↦ (hu₂_cd hx ht).differentiableAt two_ne_zero
  have huss : deriv (deriv fun x ↦ u₂ x t) s ≤ 0 := deriv_nonpos_of_antitoneOn_Ioi hanti hs
  have hdiff_sq : 0 ≤ (α₂ s t ^ 2 - α₁ s t ^ 2) * (s ^ 2 / 2 * -deriv (deriv fun x ↦ u₂ x t) s) :=
    mul_nonneg (sub_nonneg.mpr (hα_le hs ht)) (mul_nonneg (by positivity) (neg_nonneg.mpr huss))
  linear_combination (hpde₁ hs ht) - (hpde₂ hs ht) + hdiff_sq

/-- Volatility comparison principle for convex option prices (Theorem 3.2, second part):
if $u_1$ and $u_2$ solve the local-volatility Black–Scholes PDE on $[0, \infty) \times [0, T]$ with
volatilities $\alpha_1(s, t)^2 \le \alpha_2(s, t)^2$, share the same terminal payoff at $t = T$,
satisfy linear spot growth $u_1(s, t) - u_2(s, t) \le A(1 + s)$, and $u_2(\cdot, t)$ is convex on
$(0, \infty)$ for $t \in (0, T)$, then $u_1(s, t) \le u_2(s, t)$ for all
$(s, t) \in [0, \infty) \times [0, T]$. -/
theorem blackScholes_volatility_monotone_of_convexOn
    {u₁ u₂ α₁ α₂ : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {T Λ R A : ℝ}
    (hα₁_bdd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ^ 2 ≤ Λ)
    (hα_le : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ^ 2 ≤ α₂ s t ^ 2)
    (hr : ∀ ⦃t⦄, t ∈ Ioo 0 T → |r t| ≤ R)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Ici 0 ×ˢ Icc 0 T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Ici 0 ×ˢ Icc 0 T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₁ s t - u₂ s t ≤ A * (1 + s))
    (hu₁_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ u₁ x t) s)
    (hu₂_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ u₂ x t) s)
    (hu₁_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₁ s τ) t)
    (hu₂_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₂ s τ) t)
    (hpde₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₁ s τ) t + α₁ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₁ x t) s +
        r t * (s * deriv (fun x ↦ u₁ x t) s - u₁ s t) = 0)
    (hpde₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₂ s τ) t + α₂ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₂ x t) s +
        r t * (s * deriv (fun x ↦ u₂ x t) s - u₂ s t) = 0)
    (hterminal : ∀ ⦃s⦄, 0 < s → u₁ s T = u₂ s T)
    (hu₂_conv : ∀ t ∈ Ioo 0 T, ConvexOn ℝ (Ioi 0) (fun s ↦ u₂ s t)) :
    ∀ ⦃s⦄, 0 ≤ s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₁ s t ≤ u₂ s t := by
  refine le_of_Ioi_of_continuousOn hu₁_cont hu₂_cont ?_
  refine TauCeti.Finance.le_of_pde_le_of_terminal_le hα₁_bdd hr
    (hu₁_cont.mono (prod_mono Ioi_subset_Ici_self Subset.rfl))
    (hu₂_cont.mono (prod_mono Ioi_subset_Ici_self Subset.rfl))
    hgrowth hu₁_cd hu₂_cd hu₁_diff hu₂_diff (fun s hs t ht ↦ ?_)
    (fun s hs ↦ (hterminal hs).le)
  have hmono : MonotoneOn (deriv fun x ↦ u₂ x t) (Ioi 0) :=
    (hu₂_conv t ht).monotoneOn_deriv fun x hx ↦ (hu₂_cd hx ht).differentiableAt two_ne_zero
  have huss : 0 ≤ deriv (deriv fun x ↦ u₂ x t) s := deriv_nonneg_of_monotoneOn_Ioi hmono hs
  have hdiff_sq : 0 ≤ (α₂ s t ^ 2 - α₁ s t ^ 2) * (s ^ 2 / 2 * deriv (deriv fun x ↦ u₂ x t) s) :=
    mul_nonneg (sub_nonneg.mpr (hα_le hs ht)) (mul_nonneg (by positivity) huss)
  linear_combination (hpde₂ hs ht) - (hpde₁ hs ht) + hdiff_sq

private lemma sq_le_sq_of_nonneg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  nlinarith

/-- Full PDE version of Theorem 3.2 (concave case): if $u_1, u_2$ solve the local-volatility
Black–Scholes PDE with volatilities $0 \le \alpha_1(s, t) \le \alpha_2(s, t)$ and common concave
terminal payoff $g$ on $[0, \infty)$, then $u_2(\cdot, t)$ is concave on $[0, \infty)$ for all
$t \in [0, T]$ and $u_1(s, t) \ge u_2(s, t)$ for all $(s, t) \in [0, \infty) \times [0, T]$. -/
theorem blackScholes_volatility_antitone_of_concave
    {u₁ u₂ α₁ α₂ : ℝ → ℝ → ℝ} {r g : ℝ → ℝ} {T Λ M₁ M₂ R A : ℝ}
    (hT : 0 ≤ T)
    (hα₁_nonneg : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → 0 ≤ α₁ s t)
    (hα_le : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ≤ α₂ s t)
    (hα₂_bdd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₂ s t ^ 2 ≤ Λ)
    (hAy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (fun y' ↦ α₂ (Real.exp y') t ^ 2 / 2) y| ≤ M₁)
    (hAyy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (deriv fun y' ↦ α₂ (Real.exp y') t ^ 2 / 2) y| ≤ M₂)
    (hr : ∀ ⦃t⦄, t ∈ Ioo 0 T → |r t| ≤ R)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Ici 0 ×ˢ Icc 0 T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Ici 0 ×ˢ Icc 0 T))
    (hu₂ss_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv fun x ↦ u₂ x p.2) p.1) (Ioi 0 ×ˢ Icc 0 T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₂ s t - u₁ s t ≤ A * (1 + s))
    (hu₁_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ u₁ x t) s)
    (hu₂_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 4 (Function.uncurry u₂) (s, t))
    (hα₂_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ α₂ x t) s)
    (hu₁_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₁ s τ) t)
    (hu₂_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₂ s τ) t)
    (hpde₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₁ s τ) t + α₁ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₁ x t) s +
        r t * (s * deriv (fun x ↦ u₁ x t) s - u₁ s t) = 0)
    (hpde₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₂ s τ) t + α₂ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₂ x t) s +
        r t * (s * deriv (fun x ↦ u₂ x t) s - u₂ s t) = 0)
    (hterminal₁ : ∀ ⦃s⦄, 0 ≤ s → u₁ s T = g s)
    (hterminal₂ : ∀ ⦃s⦄, 0 ≤ s → u₂ s T = g s)
    (hg_conc : ConcaveOn ℝ (Ici 0) g)
    (hg_diff : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g s)
    (hz₂_bdd : BddAbove (Function.uncurry
      (fun τ y ↦ Real.exp (2 * y) * deriv (deriv fun x ↦ u₂ x (T - τ)) (Real.exp y)) ''
        Icc 0 T ×ˢ univ)) :
    (∀ t ∈ Icc 0 T, ConcaveOn ℝ (Ici 0) (fun s ↦ u₂ s t)) ∧
      (∀ ⦃s⦄, 0 ≤ s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₂ s t ≤ u₁ s t) := by
  have hconc := blackScholes_concaveOn_of_terminal_concave hT hα₂_bdd hAy_bdd hAyy_bdd hr hu₂_cont
    hu₂ss_cont hu₂_cd hα₂_cd hpde₂ hterminal₂ hg_conc hg_diff hz₂_bdd
  have hsq : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ^ 2 ≤ α₂ s t ^ 2 :=
    fun s hs t ht ↦ sq_le_sq_of_nonneg_le (hα₁_nonneg hs ht) (hα_le hs ht)
  exact ⟨hconc, blackScholes_volatility_antitone_of_concaveOn
    (fun s hs t ht ↦ (hsq hs ht).trans (hα₂_bdd hs ht)) hsq hr hu₁_cont hu₂_cont hgrowth hu₁_cd
    (fun s hs t ht ↦ contDiffAt_slice_fst ((hu₂_cd hs ht).of_le (by norm_num))) hu₁_diff hu₂_diff
    hpde₁ hpde₂ (fun s hs ↦ (hterminal₁ hs.le).trans (hterminal₂ hs.le).symm)
    fun t ht ↦ (hconc t ⟨ht.1.le, ht.2.le⟩).subset Ioi_subset_Ici_self (convex_Ioi 0)⟩

/-- Full PDE version of Theorem 3.2 (convex case): if $u_1, u_2$ solve the local-volatility
Black–Scholes PDE with volatilities $0 \le \alpha_1(s, t) \le \alpha_2(s, t)$ and common convex
terminal payoff $g$ on $[0, \infty)$, then $u_2(\cdot, t)$ is convex on $[0, \infty)$ for all
$t \in [0, T]$ and $u_1(s, t) \le u_2(s, t)$ for all $(s, t) \in [0, \infty) \times [0, T]$. -/
theorem blackScholes_volatility_monotone_of_convex
    {u₁ u₂ α₁ α₂ : ℝ → ℝ → ℝ} {r g : ℝ → ℝ} {T Λ M₁ M₂ R A : ℝ}
    (hT : 0 ≤ T)
    (hα₁_nonneg : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → 0 ≤ α₁ s t)
    (hα_le : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ≤ α₂ s t)
    (hα₂_bdd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₂ s t ^ 2 ≤ Λ)
    (hAy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (fun y' ↦ α₂ (Real.exp y') t ^ 2 / 2) y| ≤ M₁)
    (hAyy_bdd : ∀ ⦃y⦄, ∀ ⦃t⦄, t ∈ Ioo 0 T →
      |deriv (deriv fun y' ↦ α₂ (Real.exp y') t ^ 2 / 2) y| ≤ M₂)
    (hr : ∀ ⦃t⦄, t ∈ Ioo 0 T → |r t| ≤ R)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Ici 0 ×ˢ Icc 0 T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Ici 0 ×ˢ Icc 0 T))
    (hu₂ss_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv fun x ↦ u₂ x p.2) p.1) (Ioi 0 ×ˢ Icc 0 T))
    (hgrowth : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₁ s t - u₂ s t ≤ A * (1 + s))
    (hu₁_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ u₁ x t) s)
    (hu₂_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 4 (Function.uncurry u₂) (s, t))
    (hα₂_cd : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ α₂ x t) s)
    (hu₁_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₁ s τ) t)
    (hu₂_diff : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ u₂ s τ) t)
    (hpde₁ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₁ s τ) t + α₁ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₁ x t) s +
        r t * (s * deriv (fun x ↦ u₁ x t) s - u₁ s t) = 0)
    (hpde₂ : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T →
      deriv (fun τ ↦ u₂ s τ) t + α₂ s t ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ u₂ x t) s +
        r t * (s * deriv (fun x ↦ u₂ x t) s - u₂ s t) = 0)
    (hterminal₁ : ∀ ⦃s⦄, 0 ≤ s → u₁ s T = g s)
    (hterminal₂ : ∀ ⦃s⦄, 0 ≤ s → u₂ s T = g s)
    (hg_conv : ConvexOn ℝ (Ici 0) g)
    (hg_diff : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g s)
    (hz₂_bdd : BddBelow (Function.uncurry
      (fun τ y ↦ Real.exp (2 * y) * deriv (deriv fun x ↦ u₂ x (T - τ)) (Real.exp y)) ''
        Icc 0 T ×ˢ univ)) :
    (∀ t ∈ Icc 0 T, ConvexOn ℝ (Ici 0) (fun s ↦ u₂ s t)) ∧
      (∀ ⦃s⦄, 0 ≤ s → ∀ ⦃t⦄, t ∈ Icc 0 T → u₁ s t ≤ u₂ s t) := by
  have hconv := blackScholes_convexOn_of_terminal_convex hT hα₂_bdd hAy_bdd hAyy_bdd hr hu₂_cont
    hu₂ss_cont hu₂_cd hα₂_cd hpde₂ hterminal₂ hg_conv hg_diff hz₂_bdd
  have hsq : ∀ ⦃s⦄, 0 < s → ∀ ⦃t⦄, t ∈ Ioo 0 T → α₁ s t ^ 2 ≤ α₂ s t ^ 2 :=
    fun s hs t ht ↦ sq_le_sq_of_nonneg_le (hα₁_nonneg hs ht) (hα_le hs ht)
  exact ⟨hconv, blackScholes_volatility_monotone_of_convexOn
    (fun s hs t ht ↦ (hsq hs ht).trans (hα₂_bdd hs ht)) hsq hr hu₁_cont hu₂_cont hgrowth hu₁_cd
    (fun s hs t ht ↦ contDiffAt_slice_fst ((hu₂_cd hs ht).of_le (by norm_num))) hu₁_diff hu₂_diff
    hpde₁ hpde₂ (fun s hs ↦ (hterminal₁ hs.le).trans (hterminal₂ hs.le).symm)
    fun t ht ↦ (hconv t ⟨ht.1.le, ht.2.le⟩).subset Ioi_subset_Ici_self (convex_Ioi 0)⟩

private lemma riskNeutralPrice_linear_comb (g : ℝ → ℝ) (x y a b r σ τ : ℝ)
    (hx : Integrable (fun z ↦ g (terminalSpot x r σ τ z)) (gaussianReal 0 1))
    (hy : Integrable (fun z ↦ g (terminalSpot y r σ τ z)) (gaussianReal 0 1)) :
    a * riskNeutralPrice g x r σ τ + b * riskNeutralPrice g y r σ τ =
      Real.exp (-r * τ) * ∫ z, (a * g (terminalSpot x r σ τ z) +
        b * g (terminalSpot y r σ τ z)) ∂gaussianReal 0 1 := by
  simp only [riskNeutralPrice_def]
  rw [integral_add (hx.const_mul a) (hy.const_mul b), integral_const_mul, integral_const_mul]
  ring

private lemma terminalSpot_convex_comb (x y a b r σ τ z : ℝ) :
    terminalSpot (a * x + b * y) r σ τ z =
      a * terminalSpot x r σ τ z + b * terminalSpot y r σ τ z := by
  simp only [terminalSpot_def]
  ring

/-- Non-smooth payoff concavity preservation via risk-neutral expectation: for **any** concave
payoff $g : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ whose risk-neutral terminal value is
Gaussian-integrable, the Black–Scholes risk-neutral price $s \mapsto
\mathrm{riskNeutralPrice}\;g\;s\;r\;\sigma\;\tau$ is concave on $[0, \infty)$ for all
$\tau \ge 0$. -/
theorem riskNeutralPrice_concaveOn {g : ℝ → ℝ} {r σ τ : ℝ}
    (hg_conc : ConcaveOn ℝ (Ici 0) g)
    (hg_int : ∀ s ∈ Ici (0 : ℝ),
      Integrable (fun z ↦ g (terminalSpot s r σ τ z)) (gaussianReal 0 1)) :
    ConcaveOn ℝ (Ici 0) (fun s ↦ riskNeutralPrice g s r σ τ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [riskNeutralPrice_linear_comb g x y a b r σ τ (hg_int x hx) (hg_int y hy),
    riskNeutralPrice_def]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (((hg_int x hx).const_mul a).add ((hg_int y hy).const_mul b))
    (hg_int (a * x + b * y) (convex_Ici 0 hx hy ha hb hab)) fun z ↦ ?_) (Real.exp_pos _).le
  have hx' : terminalSpot x r σ τ z ∈ Ici 0 := by
    simpa [terminalSpot_def] using mul_nonneg hx (Real.exp_pos _).le
  have hy' : terminalSpot y r σ τ z ∈ Ici 0 := by
    simpa [terminalSpot_def] using mul_nonneg hy (Real.exp_pos _).le
  rw [terminalSpot_convex_comb]
  simpa only [smul_eq_mul] using hg_conc.2 hx' hy' ha hb hab

/-- Non-smooth payoff convexity preservation via risk-neutral expectation: for **any** convex
payoff $g : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ whose risk-neutral terminal value is
Gaussian-integrable, the Black–Scholes risk-neutral price $s \mapsto
\mathrm{riskNeutralPrice}\;g\;s\;r\;\sigma\;\tau$ is convex on $[0, \infty)$ for all
$\tau \ge 0$. -/
theorem riskNeutralPrice_convexOn {g : ℝ → ℝ} {r σ τ : ℝ}
    (hg_conv : ConvexOn ℝ (Ici 0) g)
    (hg_int : ∀ s ∈ Ici (0 : ℝ),
      Integrable (fun z ↦ g (terminalSpot s r σ τ z)) (gaussianReal 0 1)) :
    ConvexOn ℝ (Ici 0) (fun s ↦ riskNeutralPrice g s r σ τ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [riskNeutralPrice_linear_comb g x y a b r σ τ (hg_int x hx) (hg_int y hy),
    riskNeutralPrice_def]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (hg_int (a * x + b * y) (convex_Ici 0 hx hy ha hb hab))
    (((hg_int x hx).const_mul a).add ((hg_int y hy).const_mul b)) fun z ↦ ?_) (Real.exp_pos _).le
  have hx' : terminalSpot x r σ τ z ∈ Ici 0 := by
    simpa [terminalSpot_def] using mul_nonneg hx (Real.exp_pos _).le
  have hy' : terminalSpot y r σ τ z ∈ Ici 0 := by
    simpa [terminalSpot_def] using mul_nonneg hy (Real.exp_pos _).le
  rw [terminalSpot_convex_comb]
  simpa only [smul_eq_mul] using hg_conv.2 hx' hy' ha hb hab

/-- Spatial convexity of the European call price on the closed half-line $[0, \infty)$ for all
$t \in [0, T]$ (with $\sigma > 0$, $K > 0$). -/
theorem callValue_convexOn_Ici {r σ K T t : ℝ} (hσ : 0 < σ) (hK : 0 < K) (ht : t ≤ T) :
    ConvexOn ℝ (Ici 0) (fun s ↦ callValue s r σ K (T - t)) := by
  have hcont : ContinuousOn (fun s ↦ callValue s r σ K (T - t)) (Ici 0) :=
    ((continuous_callValue hσ hK).comp (continuous_id.prodMk continuous_const)).continuousOn
  rcases eq_or_lt_of_le ht with rfl | htT
  · simp only [sub_self, callValue_maturity_zero, posPart_def]
    exact ((convexOn_id (convex_Ici 0)).sub (concaveOn_const K (convex_Ici 0))).sup
      (convexOn_const 0 (convex_Ici 0))
  · have hτ : 0 < T - t := sub_pos.mpr htT
    have hspot : ∀ s, 0 < s → (fun x ↦ callValue x r σ K (T - t)) =ᶠ[𝓝 s]
        fun x ↦ callPrice x r σ K (T - t) := fun s hs ↦ by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact callValue_of_pos hx hτ
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont ?_ ?_ ?_
    · rw [interior_Ici]
      exact fun s hs ↦ (hasDerivAt_callPrice_spot (r := r) hs hK hσ.ne' hτ).congr_of_eventuallyEq
        (hspot s hs) |>.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      refine fun s hs ↦ DifferentiableAt.differentiableWithinAt ?_
      exact ((hasDerivAt_deriv_callPrice_spot (r := r) hs hK hσ.ne' hτ).congr_of_eventuallyEq
        (Filter.EventuallyEq.deriv (hspot s hs))).differentiableAt
    · rw [interior_Ici]
      intro s hs
      dsimp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
      rw [(Filter.EventuallyEq.deriv (hspot s hs)).deriv_eq]
      exact (deriv_deriv_callPrice_spot_pos (r := r) hs hK hσ hτ).le

/-- Spatial convexity of the European put price on the closed half-line $[0, \infty)$ for all
$t \in [0, T]$ (with $\sigma > 0$, $K > 0$). -/
theorem putValue_convexOn_Ici {r σ K T t : ℝ} (hσ : 0 < σ) (hK : 0 < K) (ht : t ≤ T) :
    ConvexOn ℝ (Ici 0) (fun s ↦ putValue s r σ K (T - t)) := by
  have hcall := callValue_convexOn_Ici (r := r) hσ hK ht
  have heq : (fun s ↦ putValue s r σ K (T - t)) =
      fun s ↦ callValue s r σ K (T - t) + (-s + K * Real.exp (-r * (T - t))) := by
    ext s
    rw [putValue_eq_callValue]
    ring
  rw [heq]
  exact hcall.add ((concaveOn_id (convex_Ici 0)).neg.add_const _)

/-- Volatility monotonicity for European call prices on $[0, \infty) \times [0, T]$:
for $0 \le \sigma_1 \le \sigma_2$, $K > 0$, $s \ge 0$, and $t \in [0, T]$,
$\mathrm{callValue}\;s\;r\;\sigma_1\;K\;(T - t) \le
\mathrm{callValue}\;s\;r\;\sigma_2\;K\;(T - t)$. -/
theorem callValue_volatility_monotone {r σ₁ σ₂ K T s t : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hK : 0 < K) (hs : 0 ≤ s) (ht : t ∈ Icc 0 T) :
    callValue s r σ₁ K (T - t) ≤ callValue s r σ₂ K (T - t) := by
  rcases hσ.eq_or_lt with rfl | hσ_lt
  · exact le_rfl
  · have hσ₂ : 0 < σ₂ := hσ₁.trans_lt hσ_lt
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp only [callValue_spot_zero hK.le, le_rfl]
    · rcases ht.2.eq_or_lt with rfl | htT
      · simp only [sub_self, callValue_maturity_zero, le_rfl]
      · have hτ : 0 < T - t := sub_pos.mpr htT
        rw [callValue_of_pos hs_pos hτ, callValue_of_pos hs_pos hτ]
        rcases hσ₁.eq_or_lt with rfl | hσ₁_pos
        · have hzero : callPrice s r 0 K (T - t) =
              (s - K * Real.exp (-r * (T - t))) * (1 / 2) := by
            have hd1 : dPlus s r 0 K (T - t) = 0 := by simp [dPlus_def]
            have hd2 : dMinus s r 0 K (T - t) = 0 := by simp [dMinus_def, hd1]
            rw [callPrice_def, hd1, hd2, cdf_gaussianReal_self 0 one_ne_zero]
            ring
          have hparity : s - K * Real.exp (-r * (T - t)) ≤ callPrice s r σ₂ K (T - t) := by
            have hp : 0 ≤ putPrice s r σ₂ K (T - t) := putPrice_nonneg hσ₂ hK hτ
            linarith [callPrice_sub_putPrice s r σ₂ K (T - t)]
          rw [hzero]
          linarith [callPrice_nonneg (r := r) (K := K) hs_pos hσ₂ hτ]
        · have hmono : MonotoneOn (fun v ↦ callPrice s r v K (T - t)) (Ioi 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ioi 0)
              (isOpen_Ioi.continuousOn_iff.mpr fun v hv ↦
                (hasDerivAt_callPrice_volatility hs_pos hK hv.ne').continuousAt)
              (fun v hv ↦
                (hasDerivAt_callPrice_volatility hs_pos hK
                  (interior_subset hv).ne').differentiableAt.differentiableWithinAt)
              (fun v hv ↦
                (deriv_callPrice_volatility_pos hs_pos hK (interior_subset hv).ne' hτ).le)
          exact hmono hσ₁_pos hσ₂ hσ_lt.le

/-- Volatility monotonicity for European put prices on $[0, \infty) \times [0, T]$:
for $0 \le \sigma_1 \le \sigma_2$, $K > 0$, $s \ge 0$, and $t \in [0, T]$,
$\mathrm{putValue}\;s\;r\;\sigma_1\;K\;(T - t) \le
\mathrm{putValue}\;s\;r\;\sigma_2\;K\;(T - t)$. -/
theorem putValue_volatility_monotone {r σ₁ σ₂ K T s t : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hK : 0 < K) (hs : 0 ≤ s) (ht : t ∈ Icc 0 T) :
    putValue s r σ₁ K (T - t) ≤ putValue s r σ₂ K (T - t) := by
  rw [putValue_eq_callValue, putValue_eq_callValue]
  linarith [callValue_volatility_monotone (r := r) hσ₁ hσ hK hs ht]

private lemma quadSol_deriv_t (α r s t : ℝ) :
    deriv (fun τ ↦ -Real.exp ((α ^ 2 + r) * (1 - τ)) * s ^ 2) t =
      (α ^ 2 + r) * Real.exp ((α ^ 2 + r) * (1 - t)) * s ^ 2 := by
  have h1 : HasDerivAt (fun τ ↦ (α ^ 2 + r) * (1 - τ)) (-(α ^ 2 + r)) t := by
    have h := ((hasDerivAt_id t).const_sub 1).const_mul (α ^ 2 + r)
    rw [show (α ^ 2 + r) * -1 = -(α ^ 2 + r) by ring] at h
    exact h
  have h2 : HasDerivAt (fun τ ↦ -Real.exp ((α ^ 2 + r) * (1 - τ)) * s ^ 2)
      (-(Real.exp ((α ^ 2 + r) * (1 - t)) * -(α ^ 2 + r)) * s ^ 2) t :=
    (h1.exp.neg).mul_const (s ^ 2)
  rw [h2.deriv]
  ring

private lemma quadSol_deriv_s (α r s t : ℝ) :
    deriv (fun x ↦ -Real.exp ((α ^ 2 + r) * (1 - t)) * x ^ 2) s =
      -2 * Real.exp ((α ^ 2 + r) * (1 - t)) * s := by
  rw [((hasDerivAt_pow 2 s).const_mul (-Real.exp ((α ^ 2 + r) * (1 - t)))).deriv]
  ring

private lemma quadSol_deriv2_s (α r s t : ℝ) :
    deriv (deriv fun x ↦ -Real.exp ((α ^ 2 + r) * (1 - t)) * x ^ 2) s =
      -2 * Real.exp ((α ^ 2 + r) * (1 - t)) := by
  rw [show (deriv fun x ↦ -Real.exp ((α ^ 2 + r) * (1 - t)) * x ^ 2) =
      fun x ↦ -2 * Real.exp ((α ^ 2 + r) * (1 - t)) * x from
    funext fun x ↦ quadSol_deriv_s α r x t]
  have h : HasDerivAt (fun x : ℝ ↦ -2 * Real.exp ((α ^ 2 + r) * (1 - t)) * x)
      (-2 * Real.exp ((α ^ 2 + r) * (1 - t)) * 1) s :=
    (hasDerivAt_id s).const_mul (-2 * Real.exp ((α ^ 2 + r) * (1 - t)))
  rw [h.deriv, mul_one]

/-- Joint non-vacuity witness for the concave half of Theorem 3.2: on $[0, \infty) \times [0, 1]$
with $r = 0.05$ and constant volatilities $\alpha_1 = 0.2 < \alpha_2 = 0.4$, the exact quadratic
Black–Scholes solutions $u_i(s, t) = -\exp((\alpha_i^2 + r)(1 - t)) s^2$ satisfy every
hypothesis of `blackScholes_volatility_antitone_of_concave`, are concave in $s$, and satisfy
$u_1(s, t) > u_2(s, t)$ strictly for $s = 1, t = 0$. -/
theorem exists_concave_pde_solution_volatility_antitone :
    ∃ (u₁ u₂ : ℝ → ℝ → ℝ) (α₁ α₂ r : ℝ),
      0 < α₁ ∧ α₁ < α₂ ∧ 0 < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ConcaveOn ℝ (Ici 0) (fun s ↦ u₂ s t)) ∧
      (∀ ⦃s⦄, 0 ≤ s → ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → u₂ s t ≤ u₁ s t) ∧
      u₂ 1 0 < u₁ 1 0 := by
  let r : ℝ := 1 / 20
  let α₁ : ℝ := 1 / 5
  let α₂ : ℝ := 2 / 5
  let u₁ : ℝ → ℝ → ℝ := fun s t ↦ -Real.exp ((α₁ ^ 2 + r) * (1 - t)) * s ^ 2
  let u₂ : ℝ → ℝ → ℝ := fun s t ↦ -Real.exp ((α₂ ^ 2 + r) * (1 - t)) * s ^ 2
  have hpde_quad : ∀ α s t,
      deriv (fun τ ↦ -Real.exp ((α ^ 2 + r) * (1 - τ)) * s ^ 2) t +
        α ^ 2 * s ^ 2 / 2 * deriv (deriv fun x ↦ -Real.exp ((α ^ 2 + r) * (1 - t)) * x ^ 2) s +
        r * (s * deriv (fun x ↦ -Real.exp ((α ^ 2 + r) * (1 - t)) * x ^ 2) s -
          (-Real.exp ((α ^ 2 + r) * (1 - t)) * s ^ 2)) = 0 := fun α s t ↦ by
    rw [quadSol_deriv_t, quadSol_deriv_s, quadSol_deriv2_s]
    ring
  have hmain := blackScholes_volatility_antitone_of_concave
    (u₁ := u₁) (u₂ := u₂) (α₁ := fun _ _ ↦ α₁) (α₂ := fun _ _ ↦ α₂)
    (r := fun _ ↦ r) (g := fun s ↦ -s ^ 2) (T := 1) (Λ := α₂ ^ 2) (M₁ := 0) (M₂ := 0)
    (R := r) (A := 1) (by norm_num) (fun _ _ _ _ ↦ by norm_num [α₁])
    (fun _ _ _ _ ↦ by norm_num [α₁, α₂]) (fun _ _ _ _ ↦ le_rfl) (fun y t _ ↦ by simp)
    (fun y t _ ↦ by simp) (fun t _ ↦ by norm_num [r]) (by fun_prop) (by fun_prop)
    (by
      rw [show (fun p : ℝ × ℝ ↦ deriv (deriv fun x ↦ u₂ x p.2) p.1) =
          fun p : ℝ × ℝ ↦ -2 * Real.exp ((α₂ ^ 2 + r) * (1 - p.2)) from
        funext fun p ↦ quadSol_deriv2_s α₂ r p.1 p.2]
      fun_prop)
    (fun s hs t ht ↦ by
      have hexp : Real.exp ((α₁ ^ 2 + r) * (1 - t)) ≤ Real.exp ((α₂ ^ 2 + r) * (1 - t)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by norm_num [α₁, α₂, r]) (sub_nonneg.mpr ht.2))
      have hle : u₂ s t ≤ u₁ s t := by dsimp [u₁, u₂]; nlinarith [sq_nonneg s]
      linarith)
    (fun s _ t _ ↦ by fun_prop) (fun s _ t _ ↦ by fun_prop) (fun s _ t _ ↦ contDiffAt_const)
    (fun s _ t _ ↦ by fun_prop) (fun s _ t _ ↦ by fun_prop)
    (fun s _ t _ ↦ hpde_quad α₁ s t) (fun s _ t _ ↦ hpde_quad α₂ s t)
    (fun s _ ↦ by simp [u₁]) (fun s _ ↦ by simp [u₂])
    ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
    (fun s _ ↦ (differentiableAt_pow 2).neg)
    ⟨0, by
      rintro _ ⟨⟨τ, y⟩, hτ, rfl⟩
      simp only [Function.uncurry_apply_pair, u₂]
      rw [quadSol_deriv2_s]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)⟩
  refine ⟨u₁, u₂, α₁, α₂, r, by norm_num [α₁], by norm_num [α₁, α₂], by norm_num [r],
    hmain.1, hmain.2, ?_⟩
  simp only [u₁, u₂, sub_zero, mul_one, one_pow]
  linarith [Real.exp_lt_exp.mpr (by norm_num [α₁, α₂, r] : α₁ ^ 2 + r < α₂ ^ 2 + r)]

end ConvexityAndVolatility

end Papers.arxiv_2105_11240
