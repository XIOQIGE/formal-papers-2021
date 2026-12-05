module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, Yunmei Chen, Xiaojing Ye,
   Qingchao Zhang, "An Optimization-Based Meta-Learning Model for MRI Reconstruction with
   Diverse Dataset", arXiv:2110.00715 (v1), https://arxiv.org/abs/2110.00715. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SmoothedNorm
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variational Reconstruction Model, Smoothed Regularizer, and Activation Function

This module defines the nonconvex nonsmooth variational objective and its smoothed approximation
for optimization-based meta-learning MRI reconstruction, built on canonical `Mathlib` and
`PaperLib` carriers (`Optimization.smoothedNorm`, `VariationalAnalysis.IsCoercive`,
`Real.sigmoid`, `ContinuousLinearMap.adjoint`, and `gradient`).

## Main declarations

- `Papers.arxiv_2110_00715.featureReg`: the $l_{2,1}$ feature regularizer
  $r(x) = \sum_{j=1}^m \|g_j(x)\|$.
- `Papers.arxiv_2110_00715.smoothedFeatureRegComp`,
  `Papers.arxiv_2110_00715.smoothedFeatureReg`: smoothed components
  $r_{\varepsilon, j}(x) = \sqrt{\|g_j(x)\|^2 + \varepsilon^2} - \varepsilon$ and their sum
  $r_\varepsilon(x)$.
- `Papers.arxiv_2110_00715.totalObj`, `Papers.arxiv_2110_00715.smoothedObj`: the weighted
  variational objective $\phi(x) = f(x) + \kappa r(x)$ and its smoothed counterpart
  $\phi_\varepsilon(x) = f(x) + \kappa r_\varepsilon(x)$.
- `Papers.arxiv_2110_00715.smoothedFeatureReg_le_featureReg`,
  `Papers.arxiv_2110_00715.featureReg_le_smoothedFeatureReg_add`,
  `Papers.arxiv_2110_00715.smoothedObj_le_totalObj`,
  `Papers.arxiv_2110_00715.totalObj_le_smoothedObj_add`: exact smoothing inequalities with the
  sharp factor $\kappa m \varepsilon$ (and $\varepsilon$ when $\kappa m \le 1$).
- `Papers.arxiv_2110_00715.exists_isMinOn_of_continuous_isCoercive`: attainment of the global
  minimum of a continuous coercive real-valued function on a finite-dimensional real normed space.
- `Papers.arxiv_2110_00715.smoothedReLU`, `Papers.arxiv_2110_00715.smoothedReLUDeriv`,
  `Papers.arxiv_2110_00715.hasDerivAt_smoothedReLU`,
  `Papers.arxiv_2110_00715.abs_smoothedReLUDeriv_sub_le`: the smoothed ReLU activation
  $\varphi_\delta$ and its $C^{1,1}$ regularity with derivative in $[0, 1]$ and Lipschitz constant
  $(2\delta)^{-1}$.
- `Papers.arxiv_2110_00715.mriDataFidelity`,
  `Papers.arxiv_2110_00715.hasGradientAt_mriDataFidelity`,
  `Papers.arxiv_2110_00715.lipschitz_gradient_mriDataFidelity`: quadratic data fidelity
  $f(x) = \frac{1}{2} \|A x - y\|^2$ and its $\|A\|^2$-Lipschitz gradient.

## Source correspondence

Formalizes the definitions and basic smoothing properties from `arXiv:2110.00715v1`
(`template.tex`):
- Section 3.1, equations `model`, `eq:r`, `eq:l21`, and smoothing inequalities (lines 341–378).
- Section 3.2, equation `our_model` (sigmoid weight $\kappa = \sigma(\omega_i)$).
- Section 4.1, equation `eq:sigma` (smoothed ReLU $\varphi_\delta$).
- Appendix A, standing assumptions (a1)–(a4) and equation `eq:r_` (lines 992–1002, 1166–1168).

## Formalization Notes

Section 3.1 (line 378) states $R_\varepsilon(x) \le R(x) \le R_\varepsilon(x) + \varepsilon$ for
all $x$ and $\varepsilon > 0$. Because $r_\varepsilon$ sums $m$ components, the sharp upper bound
is $R(x) \le R_\varepsilon(x) + \kappa m \varepsilon$, which implies the stated $+\varepsilon$ bound
when $\kappa m \le 1$ and can fail when $\kappa m > 1$; see `README.md#formalization-notes` and
`Counterexamples.lean`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_00715

/-! ### 1. Feature regularizer and smoothed regularizer -/

section Regularizer

variable {E F : Type*} [SeminormedAddCommGroup F]

/-- The nonsmooth $l_{2,1}$ feature regularizer $r(x) = \sum_{j=1}^m \|g_j(x)\|$. -/
def featureReg {m : ℕ} (g : Fin m → E → F) (x : E) : ℝ :=
  ∑ j : Fin m, ‖g j x‖

/-- Definitional unfolding of `featureReg`. -/
theorem featureReg_def {m : ℕ} (g : Fin m → E → F) :
    featureReg g = fun x ↦ ∑ j : Fin m, ‖g j x‖ := rfl

/-- Evaluation rule for `featureReg`. -/
@[simp, grind =]
theorem featureReg_apply {m : ℕ} (g : Fin m → E → F) (x : E) :
    featureReg g x = ∑ j : Fin m, ‖g j x‖ := rfl

/-- `featureReg` is always nonnegative. -/
theorem featureReg_nonneg {m : ℕ} (g : Fin m → E → F) (x : E) :
    0 ≤ featureReg g x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Continuity of `featureReg` when every component map `g j` is continuous. -/
theorem continuous_featureReg [TopologicalSpace E] {m : ℕ} {g : Fin m → E → F}
    (hg : ∀ j : Fin m, Continuous (g j)) : Continuous (featureReg g) := by
  rw [featureReg_def]
  fun_prop

/-- A single smoothed regularizer component
$r_{\varepsilon, j}(x) = \sqrt{\|g_j(x)\|^2 + \varepsilon^2} - \varepsilon$. -/
noncomputable def smoothedFeatureRegComp (g : E → F) (ε : ℝ) (x : E) : ℝ :=
  Optimization.smoothedNorm (ε ^ 2) (g x) - ε

/-- Definitional unfolding of `smoothedFeatureRegComp`. -/
theorem smoothedFeatureRegComp_def (g : E → F) (ε : ℝ) :
    smoothedFeatureRegComp g ε = fun x ↦ Optimization.smoothedNorm (ε ^ 2) (g x) - ε := rfl

/-- Evaluation rule for `smoothedFeatureRegComp`. -/
@[simp, grind =]
theorem smoothedFeatureRegComp_apply (g : E → F) (ε : ℝ) (x : E) :
    smoothedFeatureRegComp g ε x = Optimization.smoothedNorm (ε ^ 2) (g x) - ε := rfl

/-- Explicit square-root form of `smoothedFeatureRegComp`. -/
theorem smoothedFeatureRegComp_eq_sqrt (g : E → F) (ε : ℝ) (x : E) :
    smoothedFeatureRegComp g ε x = Real.sqrt (‖g x‖ ^ 2 + ε ^ 2) - ε := by
  rw [smoothedFeatureRegComp_apply, Optimization.smoothedNorm_apply, add_comm]

/-- Adding $\varepsilon$ back to `smoothedFeatureRegComp` recovers the smoothed norm. -/
theorem smoothedFeatureRegComp_add_eps (g : E → F) (ε : ℝ) (x : E) :
    smoothedFeatureRegComp g ε x + ε = Real.sqrt (‖g x‖ ^ 2 + ε ^ 2) := by
  rw [smoothedFeatureRegComp_eq_sqrt, sub_add_cancel]

/-- For $\varepsilon \ge 0$, each smoothed component is nonnegative. -/
theorem smoothedFeatureRegComp_nonneg (g : E → F) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    0 ≤ smoothedFeatureRegComp g ε x := by
  rw [smoothedFeatureRegComp_eq_sqrt, sub_nonneg]
  exact (Real.sqrt_sq hε).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖g x‖]))

/-- For $\varepsilon \ge 0$, the smoothed component satisfies
$r_{\varepsilon, j}(x) \le \|g_j(x)\|$. -/
theorem smoothedFeatureRegComp_le_norm (g : E → F) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    smoothedFeatureRegComp g ε x ≤ ‖g x‖ := by
  rw [smoothedFeatureRegComp_eq_sqrt, sub_le_iff_le_add]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg (g x)]

/-- For any $\varepsilon$, $\|g_j(x)\| \le r_{\varepsilon, j}(x) + \varepsilon$. -/
theorem norm_le_smoothedFeatureRegComp_add (g : E → F) (ε : ℝ) (x : E) :
    ‖g x‖ ≤ smoothedFeatureRegComp g ε x + ε := by
  rw [smoothedFeatureRegComp_add_eps]
  exact (Real.sqrt_sq (norm_nonneg (g x))).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε]))

/-- Monotonicity of $r_{\varepsilon, j}(x) + \varepsilon$ in $\varepsilon \ge 0$. -/
theorem smoothedFeatureRegComp_add_eps_mono (g : E → F) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (x : E) :
    smoothedFeatureRegComp g ε₁ x + ε₁ ≤ smoothedFeatureRegComp g ε₂ x + ε₂ := by
  rw [smoothedFeatureRegComp_add_eps, smoothedFeatureRegComp_add_eps]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Continuity of `smoothedFeatureRegComp`. -/
theorem continuous_smoothedFeatureRegComp [TopologicalSpace E] {g : E → F}
    (hg : Continuous g) (ε : ℝ) : Continuous (smoothedFeatureRegComp g ε) := by
  rw [smoothedFeatureRegComp_def]
  exact ((Optimization.continuous_smoothedNorm (ε ^ 2)).comp hg).sub continuous_const

/-- The smoothed $l_{2,1}$ regularizer
$r_\varepsilon(x) = \sum_{j=1}^m (\sqrt{\|g_j(x)\|^2 + \varepsilon^2} - \varepsilon)$. -/
noncomputable def smoothedFeatureReg {m : ℕ} (g : Fin m → E → F) (ε : ℝ) (x : E) : ℝ :=
  ∑ j : Fin m, smoothedFeatureRegComp (g j) ε x

/-- Definitional unfolding of `smoothedFeatureReg`. -/
theorem smoothedFeatureReg_def {m : ℕ} (g : Fin m → E → F) (ε : ℝ) :
    smoothedFeatureReg g ε = fun x ↦ ∑ j : Fin m, smoothedFeatureRegComp (g j) ε x := rfl

/-- Evaluation rule for `smoothedFeatureReg`. -/
@[simp, grind =]
theorem smoothedFeatureReg_apply {m : ℕ} (g : Fin m → E → F) (ε : ℝ) (x : E) :
    smoothedFeatureReg g ε x = ∑ j : Fin m, smoothedFeatureRegComp (g j) ε x := rfl

/-- For $\varepsilon \ge 0$, `smoothedFeatureReg` is nonnegative. -/
theorem smoothedFeatureReg_nonneg {m : ℕ} (g : Fin m → E → F) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    0 ≤ smoothedFeatureReg g ε x :=
  Finset.sum_nonneg fun j _ ↦ smoothedFeatureRegComp_nonneg (g j) hε x

/-- For $\varepsilon \ge 0$, $r_\varepsilon(x) \le r(x)$. -/
theorem smoothedFeatureReg_le_featureReg {m : ℕ} (g : Fin m → E → F) {ε : ℝ}
    (hε : 0 ≤ ε) (x : E) :
    smoothedFeatureReg g ε x ≤ featureReg g x :=
  Finset.sum_le_sum fun j _ ↦ smoothedFeatureRegComp_le_norm (g j) hε x

/-- Sharp smoothing upper bound: $r(x) \le r_\varepsilon(x) + m \varepsilon$. -/
theorem featureReg_le_smoothedFeatureReg_add {m : ℕ} (g : Fin m → E → F) (ε : ℝ) (x : E) :
    featureReg g x ≤ smoothedFeatureReg g ε x + (m : ℝ) * ε := by
  have hsum :
      featureReg g x ≤ ∑ j : Fin m, (smoothedFeatureRegComp (g j) ε x + ε) :=
    Finset.sum_le_sum fun j _ ↦ norm_le_smoothedFeatureRegComp_add (g j) ε x
  simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using hsum

/-- Exact identity
$r_\varepsilon(x) + m \varepsilon = \sum_{j=1}^m \sqrt{\|g_j(x)\|^2 + \varepsilon^2}$. -/
theorem smoothedFeatureReg_add_mul_eps {m : ℕ} (g : Fin m → E → F) (ε : ℝ) (x : E) :
    smoothedFeatureReg g ε x + (m : ℝ) * ε =
      ∑ j : Fin m, Real.sqrt (‖g j x‖ ^ 2 + ε ^ 2) := by
  calc
    smoothedFeatureReg g ε x + (m : ℝ) * ε
      = ∑ j : Fin m, (smoothedFeatureRegComp (g j) ε x + ε) := by
          rw [smoothedFeatureReg_apply, Finset.sum_add_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j : Fin m, Real.sqrt (‖g j x‖ ^ 2 + ε ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ smoothedFeatureRegComp_add_eps (g j) ε x

/-- Monotonicity of $r_\varepsilon(x) + m \varepsilon$ in $\varepsilon \ge 0$. -/
theorem smoothedFeatureReg_add_mul_eps_mono {m : ℕ} (g : Fin m → E → F) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (x : E) :
    smoothedFeatureReg g ε₁ x + (m : ℝ) * ε₁ ≤ smoothedFeatureReg g ε₂ x + (m : ℝ) * ε₂ := by
  rw [smoothedFeatureReg_add_mul_eps, smoothedFeatureReg_add_mul_eps]
  refine Finset.sum_le_sum fun j _ ↦ Real.sqrt_le_sqrt (by nlinarith)

/-- Continuity of `smoothedFeatureReg`. -/
theorem continuous_smoothedFeatureReg [TopologicalSpace E] {m : ℕ} {g : Fin m → E → F}
    (hg : ∀ j : Fin m, Continuous (g j)) (ε : ℝ) :
    Continuous (smoothedFeatureReg g ε) := by
  rw [smoothedFeatureReg_def]
  have hcomp : ∀ j : Fin m, Continuous (smoothedFeatureRegComp (g j) ε) :=
    fun j ↦ continuous_smoothedFeatureRegComp (hg j) ε
  fun_prop

/-! ### 2. Total variational objective and smoothed objective -/

/-- The nonsmooth variational objective $\phi(x) = f(x) + \kappa r(x)$. -/
def totalObj {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ : ℝ) (x : E) : ℝ :=
  f x + κ * featureReg g x

/-- Definitional unfolding of `totalObj`. -/
theorem totalObj_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ : ℝ) :
    totalObj f g κ = fun x ↦ f x + κ * featureReg g x := rfl

/-- Evaluation rule for `totalObj`. -/
@[simp, grind =]
theorem totalObj_apply {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ : ℝ) (x : E) :
    totalObj f g κ x = f x + κ * featureReg g x := rfl

/-- The smoothed variational objective $\phi_\varepsilon(x) = f(x) + \kappa r_\varepsilon(x)$. -/
noncomputable def smoothedObj {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ ε : ℝ) (x : E) : ℝ :=
  f x + κ * smoothedFeatureReg g ε x

/-- Definitional unfolding of `smoothedObj`. -/
theorem smoothedObj_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ ε : ℝ) :
    smoothedObj f g κ ε = fun x ↦ f x + κ * smoothedFeatureReg g ε x := rfl

/-- Evaluation rule for `smoothedObj`. -/
@[simp, grind =]
theorem smoothedObj_apply {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ ε : ℝ) (x : E) :
    smoothedObj f g κ ε x = f x + κ * smoothedFeatureReg g ε x := rfl

/-- Continuity of `totalObj`. -/
theorem continuous_totalObj [TopologicalSpace E] {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    (hf : Continuous f) (hg : ∀ j : Fin m, Continuous (g j)) (κ : ℝ) :
    Continuous (totalObj f g κ) := by
  rw [totalObj_def]
  exact hf.add (continuous_const.mul (continuous_featureReg hg))

/-- Continuity of `smoothedObj`. -/
theorem continuous_smoothedObj [TopologicalSpace E] {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    (hf : Continuous f) (hg : ∀ j : Fin m, Continuous (g j)) (κ ε : ℝ) :
    Continuous (smoothedObj f g κ ε) := by
  rw [smoothedObj_def]
  exact hf.add (continuous_const.mul (continuous_smoothedFeatureReg hg ε))

/-- For $\kappa \ge 0$ and $\varepsilon \ge 0$, $\phi_\varepsilon(x) \le \phi(x)$. -/
theorem smoothedObj_le_totalObj {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (x : E) :
    smoothedObj f g κ ε x ≤ totalObj f g κ x := by
  have h1 := mul_le_mul_of_nonneg_left (smoothedFeatureReg_le_featureReg g hε x) hκ
  simp only [smoothedObj_apply, totalObj_apply]
  linarith

/-- Sharp upper bound $\phi(x) \le \phi_\varepsilon(x) + \kappa m \varepsilon$ for
$\kappa \ge 0$. -/
theorem totalObj_le_smoothedObj_add {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) {κ : ℝ}
    (hκ : 0 ≤ κ) (ε : ℝ) (x : E) :
    totalObj f g κ x ≤ smoothedObj f g κ ε x + κ * (m : ℝ) * ε := by
  have h1 := featureReg_le_smoothedFeatureReg_add g ε x
  have h2 := mul_le_mul_of_nonneg_left h1 hκ
  simp only [smoothedObj_apply, totalObj_apply]
  linarith

/-- Specialization to $\kappa m \le 1$ and $\varepsilon \ge 0$:
$\phi(x) \le \phi_\varepsilon(x) + \varepsilon$. -/
theorem totalObj_le_smoothedObj_add_eps {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hκm : κ * (m : ℝ) ≤ 1) (x : E) :
    totalObj f g κ x ≤ smoothedObj f g κ ε x + ε := by
  have h1 := totalObj_le_smoothedObj_add f g hκ ε x
  nlinarith

/-- Monotonicity of the Lyapunov potential $\phi_\varepsilon(x) + \kappa m \varepsilon$
in $\varepsilon \ge 0$. -/
theorem smoothedObj_add_mul_eps_mono {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) {κ ε₁ ε₂ : ℝ}
    (hκ : 0 ≤ κ) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (x : E) :
    smoothedObj f g κ ε₁ x + κ * (m : ℝ) * ε₁ ≤
      smoothedObj f g κ ε₂ x + κ * (m : ℝ) * ε₂ := by
  have h := smoothedFeatureReg_add_mul_eps_mono g hε₁ hε x
  have hmul := mul_le_mul_of_nonneg_left h hκ
  simp only [smoothedObj_apply]
  linarith

/-- When $\kappa m \le 1$, $\phi_\varepsilon(x) + \varepsilon$ is also monotone in
$\varepsilon \ge 0$. -/
theorem smoothedObj_add_eps_mono_of_mul_le_one {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    {κ ε₁ ε₂ : ℝ} (hκ : 0 ≤ κ) (hκm : κ * (m : ℝ) ≤ 1) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (x : E) :
    smoothedObj f g κ ε₁ x + ε₁ ≤ smoothedObj f g κ ε₂ x + ε₂ := by
  have h := smoothedObj_add_mul_eps_mono f g hκ hε₁ hε x
  nlinarith

end Regularizer

/-! ### 3. Coercivity, bounded sublevel sets, and minimum attainment -/

section Coercivity

/-- Sublevel sets of a coercive real-valued function are bounded. -/
theorem isBounded_sublevel_of_isCoercive {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → ℝ} (hcoer : VariationalAnalysis.IsCoercive (fun x : E ↦ (φ x : EReal))) (c : ℝ) :
    Bornology.IsBounded {x : E | φ x ≤ c} := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists] at hcoer
  obtain ⟨R, hR⟩ := hcoer (c + 1)
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨max R 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hRx : R ≤ ‖x‖ := (le_max_left R 0).trans hlt.le
  have hge : ((c + 1 : ℝ) : EReal) ≤ (φ x : EReal) := hR x hRx
  rw [EReal.coe_le_coe_iff] at hge
  have hle : φ x ≤ c := hx
  linarith

/-- A continuous coercive real-valued function on a finite-dimensional real normed space attains
its global minimum. -/
theorem exists_isMinOn_of_continuous_isCoercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hcont : Continuous φ) (hcoer : VariationalAnalysis.IsCoercive (fun x : E ↦ (φ x : EReal))) :
    ∃ xStar : E, IsMinOn φ Set.univ xStar := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists] at hcoer
  obtain ⟨R, hR⟩ := hcoer (φ 0)
  let r : ℝ := max R 0
  have hr : 0 ≤ r := le_max_right R 0
  have hne : (Metric.closedBall (0 : E) r).Nonempty := ⟨0, Metric.mem_closedBall_self hr⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (isCompact_closedBall (0 : E) r).exists_isMinOn hne hcont.continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E) r
  · exact hxStar_min hx
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hRx : R ≤ ‖x‖ := (le_max_left R 0).trans hx.le
    have hge : ((φ 0 : ℝ) : EReal) ≤ (φ x : EReal) := hR x hRx
    rw [EReal.coe_le_coe_iff] at hge
    exact (hxStar_min (Metric.mem_closedBall_self hr)).trans hge

end Coercivity

/-! ### 4. Smoothed ReLU activation function (`eq:sigma`) -/

section SmoothedReLU

/-- Piecewise-quadratic $C^{1,1}$ smoothed rectified linear unit activation function with
smoothing parameter $\delta$. -/
noncomputable def smoothedReLU (δ x : ℝ) : ℝ :=
  if x ≤ -δ then 0
  else if x < δ then (1 / (4 * δ)) * x ^ 2 + (1 / 2) * x + δ / 4
  else x

/-- Definitional unfolding of `smoothedReLU`. -/
theorem smoothedReLU_def (δ : ℝ) :
    smoothedReLU δ = fun x ↦
      if x ≤ -δ then 0
      else if x < δ then (1 / (4 * δ)) * x ^ 2 + (1 / 2) * x + δ / 4
      else x := rfl

/-- Evaluation rule for `smoothedReLU`. -/
@[simp, grind =]
theorem smoothedReLU_apply (δ x : ℝ) :
    smoothedReLU δ x =
      if x ≤ -δ then 0
      else if x < δ then (1 / (4 * δ)) * x ^ 2 + (1 / 2) * x + δ / 4
      else x := rfl

/-- The explicit derivative $\varphi_\delta'$ of `smoothedReLU δ`. -/
noncomputable def smoothedReLUDeriv (δ x : ℝ) : ℝ :=
  if x ≤ -δ then 0
  else if x < δ then x / (2 * δ) + 1 / 2
  else 1

/-- Definitional unfolding of `smoothedReLUDeriv`. -/
theorem smoothedReLUDeriv_def (δ : ℝ) :
    smoothedReLUDeriv δ = fun x ↦
      if x ≤ -δ then 0
      else if x < δ then x / (2 * δ) + 1 / 2
      else 1 := rfl

/-- Evaluation rule for `smoothedReLUDeriv`. -/
@[simp, grind =]
theorem smoothedReLUDeriv_apply (δ x : ℝ) :
    smoothedReLUDeriv δ x =
      if x ≤ -δ then 0
      else if x < δ then x / (2 * δ) + 1 / 2
      else 1 := rfl

/-- For $\delta > 0$, `smoothedReLU δ` is nonnegative everywhere. -/
theorem smoothedReLU_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ smoothedReLU δ x := by
  rw [smoothedReLU_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · have hsq : (1 / (4 * δ)) * x ^ 2 + (1 / 2) * x + δ / 4 = (x + δ) ^ 2 / (4 * δ) := by
      field_simp
      ring
    rw [hsq]
    positivity
  · linarith

/-- For $\delta > 0$, `smoothedReLUDeriv δ x` lies in $[0, 1]$. -/
theorem smoothedReLUDeriv_mem_Icc {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothedReLUDeriv δ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, smoothedReLUDeriv_apply]
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · have hnum : 0 ≤ x + δ := by linarith
      have heq : x / (2 * δ) + 1 / 2 = (x + δ) / (2 * δ) := by field_simp
      rw [heq]
      positivity
    · have heq : 1 - (x / (2 * δ) + 1 / 2) = (δ - x) / (2 * δ) := by field_simp; ring
      have hnn : 0 ≤ (δ - x) / (2 * δ) := div_nonneg (by linarith) (by positivity)
      linarith
  · exact ⟨zero_le_one, le_rfl⟩

/-- Clamp identity: `smoothedReLUDeriv δ x = max 0 (min 1 (x / (2 * δ) + 1 / 2))` for `0 < δ`. -/
theorem smoothedReLUDeriv_eq_clamp {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothedReLUDeriv δ x = max 0 (min 1 (x / (2 * δ) + 1 / 2)) := by
  rw [smoothedReLUDeriv_apply]
  split_ifs with h1 h2
  · have hle : x / (2 * δ) + 1 / 2 ≤ 0 := by
      have heq : x / (2 * δ) + 1 / 2 = (x + δ) / (2 * δ) := by field_simp
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  · have h0 : 0 ≤ x / (2 * δ) + 1 / 2 := by
      have hnum : 0 ≤ x + δ := by linarith
      have heq : x / (2 * δ) + 1 / 2 = (x + δ) / (2 * δ) := by field_simp
      rw [heq]
      positivity
    have h1' : x / (2 * δ) + 1 / 2 ≤ 1 := by
      have heq : 1 - (x / (2 * δ) + 1 / 2) = (δ - x) / (2 * δ) := by field_simp; ring
      have hnn : 0 ≤ (δ - x) / (2 * δ) := div_nonneg (by linarith) (by positivity)
      linarith
    rw [min_eq_right h1', max_eq_right h0]
  · have hge : 1 ≤ x / (2 * δ) + 1 / 2 := by
      have heq : (x / (2 * δ) + 1 / 2) - 1 = (x - δ) / (2 * δ) := by field_simp; ring
      have hnn : 0 ≤ (x - δ) / (2 * δ) := div_nonneg (by linarith) (by positivity)
      linarith
    rw [min_eq_left hge, max_eq_right zero_le_one]

/-- For $\delta > 0$, `smoothedReLUDeriv δ` is $(2\delta)^{-1}$-Lipschitz. -/
theorem abs_smoothedReLUDeriv_sub_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |smoothedReLUDeriv δ x - smoothedReLUDeriv δ y| ≤ (1 / (2 * δ)) * |x - y| := by
  rw [smoothedReLUDeriv_eq_clamp hδ x, smoothedReLUDeriv_eq_clamp hδ y]
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
  have h1 := abs_max_sub_max_le_abs (min (1 : ℝ) (x / (2 * δ) + 1 / 2))
    (min (1 : ℝ) (y / (2 * δ) + 1 / 2)) (0 : ℝ)
  have h2 :
      |min (1 : ℝ) (x / (2 * δ) + 1 / 2) - min (1 : ℝ) (y / (2 * δ) + 1 / 2)| ≤
        |(x / (2 * δ) + 1 / 2) - (y / (2 * δ) + 1 / 2)| := by
    have hmin : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      intro a b
      rcases le_total (1 : ℝ) a with ha | ha <;> rcases le_total (1 : ℝ) b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]
        exact (by linarith : 1 - b ≤ a - b).trans (le_abs_self _)
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith)]
        exact (by linarith : -(a - 1) ≤ -(a - b)).trans (neg_le_abs _)
      · rw [min_eq_right ha, min_eq_right hb]
    exact hmin _ _
  have h3 :
      |(x / (2 * δ) + 1 / 2) - (y / (2 * δ) + 1 / 2)| = (1 / (2 * δ)) * |x - y| := by
    have heq : (x / (2 * δ) + 1 / 2) - (y / (2 * δ) + 1 / 2) = (1 / (2 * δ)) * (x - y) := by
      ring
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * δ))]
  exact (h1.trans h2).trans h3.le

/-- Helper: quadratic piece derivative at any point. -/
private lemma hasDerivAt_quadPiece {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / (4 * δ)) * t ^ 2 + (1 / 2) * t + δ / 4)
      (x / (2 * δ) + 1 / 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * δ)) * t ^ 2) ((1 / (4 * δ)) * (2 * x)) x := by
    simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul (1 / (4 * δ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2) x := by
    simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have h3 := (h1.add h2).add_const (δ / 4)
  convert h3 using 1
  field_simp
  ring

/-- Helper: `smoothedReLU δ` agrees with `0` on `x ≤ -δ`. -/
private lemma smoothedReLU_of_le_neg {δ x : ℝ} (h : x ≤ -δ) :
    smoothedReLU δ x = 0 := by
  rw [smoothedReLU_apply]
  split_ifs
  rfl

/-- Helper: `smoothedReLU δ` agrees with the quadratic piece on `-δ ≤ x ≤ δ`. -/
private lemma smoothedReLU_of_mem_Icc {δ x : ℝ} (hδ : 0 < δ) (h1 : -δ ≤ x) (h2 : x ≤ δ) :
    smoothedReLU δ x = (1 / (4 * δ)) * x ^ 2 + (1 / 2) * x + δ / 4 := by
  rw [smoothedReLU_apply]
  split_ifs with ha hb
  · have hxeq : x = -δ := le_antisymm ha h1
    rw [hxeq]
    field_simp
    ring
  · rfl
  · have hxeq : x = δ := le_antisymm h2 (not_lt.1 hb)
    rw [hxeq]
    field_simp
    ring

/-- Helper: `smoothedReLU δ` agrees with `x` on `δ ≤ x`. -/
private lemma smoothedReLU_of_le {δ x : ℝ} (hδ : 0 < δ) (h : δ ≤ x) :
    smoothedReLU δ x = x := by
  rw [smoothedReLU_apply]
  split_ifs <;> linarith

/-- For $\delta > 0$, `smoothedReLU δ` is differentiable everywhere with derivative
`smoothedReLUDeriv δ`. -/
theorem hasDerivAt_smoothedReLU {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothedReLU δ) (smoothedReLUDeriv δ x) x := by
  by_cases hlt : x < -δ
  · have hEq : smoothedReLU δ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      exact smoothedReLU_of_le_neg ht.le
    have hd : smoothedReLUDeriv δ x = 0 := by
      rw [smoothedReLUDeriv_apply]; split_ifs <;> linarith
    rw [hd]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
  · by_cases heq1 : x = -δ
    · rw [heq1]
      have hd : smoothedReLUDeriv δ (-δ) = 0 := by
        rw [smoothedReLUDeriv_apply]; split_ifs <;> linarith
      rw [hd, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := -δ)]
      refine HasDerivWithinAt.union ?_ ?_
      · refine (hasDerivAt_const (-δ) (0 : ℝ)).hasDerivWithinAt.congr ?_ ?_
        · intro t ht
          exact smoothedReLU_of_le_neg (Set.mem_Iic.1 ht)
        · exact smoothedReLU_of_le_neg le_rfl
      · have hq :
            HasDerivAt (fun t : ℝ ↦ (1 / (4 * δ)) * t ^ 2 + (1 / 2) * t + δ / 4) 0 (-δ) := by
          convert hasDerivAt_quadPiece hδ (-δ) using 1
          field_simp
          ring
        have hEq :
            smoothedReLU δ =ᶠ[𝓝[Ici (-δ)] (-δ)]
              fun t : ℝ ↦ (1 / (4 * δ)) * t ^ 2 + (1 / 2) * t + δ / 4 := by
          have hmem : Set.Iio δ ∈ 𝓝 (-δ) := Iio_mem_nhds (by linarith)
          filter_upwards [inter_mem_nhdsWithin (Ici (-δ)) hmem] with t ht
          exact smoothedReLU_of_mem_Icc hδ ht.1 (Set.mem_Iio.1 ht.2).le
        exact hq.hasDerivWithinAt.congr_of_eventuallyEq hEq
          (smoothedReLU_of_mem_Icc hδ le_rfl (by linarith))
    · have hgt1 : -δ < x := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq1)
      by_cases hlt2 : x < δ
      · have hEq :
            smoothedReLU δ =ᶠ[𝓝 x]
              fun t : ℝ ↦ (1 / (4 * δ)) * t ^ 2 + (1 / 2) * t + δ / 4 := by
          filter_upwards [Ioo_mem_nhds hgt1 hlt2] with t ht
          exact smoothedReLU_of_mem_Icc hδ ht.1.le ht.2.le
        have hd : smoothedReLUDeriv δ x = x / (2 * δ) + 1 / 2 := by
          rw [smoothedReLUDeriv_apply]; split_ifs <;> linarith
        rw [hd]
        exact (hasDerivAt_quadPiece hδ x).congr_of_eventuallyEq hEq
      · by_cases heq2 : x = δ
        · rw [heq2]
          have hd : smoothedReLUDeriv δ δ = 1 := by
            rw [smoothedReLUDeriv_apply]; split_ifs <;> linarith
          rw [hd, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := δ)]
          refine HasDerivWithinAt.union ?_ ?_
          · have hq :
                HasDerivAt (fun t : ℝ ↦ (1 / (4 * δ)) * t ^ 2 + (1 / 2) * t + δ / 4) 1 δ := by
              convert hasDerivAt_quadPiece hδ δ using 1
              field_simp
              ring
            have hEq :
                smoothedReLU δ =ᶠ[𝓝[Iic δ] δ]
                  fun t : ℝ ↦ (1 / (4 * δ)) * t ^ 2 + (1 / 2) * t + δ / 4 := by
              have hmem : Set.Ioi (-δ) ∈ 𝓝 δ := Ioi_mem_nhds (by linarith)
              filter_upwards [inter_mem_nhdsWithin (Iic δ) hmem] with t ht
              exact smoothedReLU_of_mem_Icc hδ (Set.mem_Ioi.1 ht.2).le ht.1
            exact hq.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (smoothedReLU_of_mem_Icc hδ (by linarith) le_rfl)
          · refine (hasDerivAt_id δ).hasDerivWithinAt.congr ?_ ?_
            · intro t ht
              exact smoothedReLU_of_le hδ (Set.mem_Ici.1 ht)
            · exact smoothedReLU_of_le hδ le_rfl
        · have hgt2 : δ < x := lt_of_le_of_ne (not_lt.1 hlt2) (Ne.symm heq2)
          have hEq : smoothedReLU δ =ᶠ[𝓝 x] id := by
            filter_upwards [lt_mem_nhds hgt2] with t ht
            exact smoothedReLU_of_le hδ ht.le
          have hd : smoothedReLUDeriv δ x = 1 := by
            rw [smoothedReLUDeriv_apply]; split_ifs <;> linarith
          rw [hd]
          exact (hasDerivAt_id x).congr_of_eventuallyEq hEq

/-- The derivative of `smoothedReLU δ` is `smoothedReLUDeriv δ` for `0 < δ`. -/
theorem deriv_smoothedReLU {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (smoothedReLU δ) x = smoothedReLUDeriv δ x :=
  (hasDerivAt_smoothedReLU hδ x).deriv

/-- For `0 < δ`, `smoothedReLU δ` is differentiable everywhere. -/
theorem differentiable_smoothedReLU {δ : ℝ} (hδ : 0 < δ) :
    Differentiable ℝ (smoothedReLU δ) :=
  fun x ↦ (hasDerivAt_smoothedReLU hδ x).differentiableAt

/-- For `0 < δ`, `smoothedReLU δ` is continuous everywhere. -/
theorem continuous_smoothedReLU {δ : ℝ} (hδ : 0 < δ) :
    Continuous (smoothedReLU δ) :=
  (differentiable_smoothedReLU hδ).continuous

end SmoothedReLU

/-! ### 5. Quadratic MRI data fidelity (`model`) -/

section MRIDataFidelity

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Quadratic data fidelity term $f(x) = \frac{1}{2} \|A x - y\|^2$ for a continuous linear
forward operator $A : E \to_L G$ and observation $y \in G$. -/
noncomputable def mriDataFidelity (A : E →L[ℝ] G) (y : G) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - y‖ ^ 2

/-- Definitional unfolding of `mriDataFidelity`. -/
theorem mriDataFidelity_def (A : E →L[ℝ] G) (y : G) :
    mriDataFidelity A y = fun x ↦ (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 := rfl

/-- Evaluation rule for `mriDataFidelity`. -/
@[simp, grind =]
theorem mriDataFidelity_apply (A : E →L[ℝ] G) (y : G) (x : E) :
    mriDataFidelity A y x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 := rfl

section Complete

variable [CompleteSpace E] [CompleteSpace G]

/-- `mriDataFidelity` has gradient $A^\dagger (A x - y)$ at every $x \in E$. -/
theorem hasGradientAt_mriDataFidelity (A : E →L[ℝ] G) (y : G) (x : E) :
    HasGradientAt (mriDataFidelity A y) (A.adjoint (A x - y)) x := by
  rw [mriDataFidelity_def, hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun z : E ↦ A z - y) A x := A.hasFDerivAt.sub_const y
  have hhalf := (hlin.norm_sq).const_mul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- The gradient of `mriDataFidelity A y` is $A^\dagger (A x - y)$. -/
theorem gradient_mriDataFidelity (A : E →L[ℝ] G) (y : G) (x : E) :
    gradient (mriDataFidelity A y) x = A.adjoint (A x - y) :=
  (hasGradientAt_mriDataFidelity A y x).gradient

/-- `mriDataFidelity A y` is differentiable everywhere. -/
theorem differentiable_mriDataFidelity (A : E →L[ℝ] G) (y : G) :
    Differentiable ℝ (mriDataFidelity A y) :=
  fun x ↦ (hasGradientAt_mriDataFidelity A y x).differentiableAt

/-- The gradient of `mriDataFidelity A y` is $\|A\|^2$-Lipschitz continuous. -/
theorem lipschitz_gradient_mriDataFidelity (A : E →L[ℝ] G) (y : G) (x₁ x₂ : E) :
    ‖gradient (mriDataFidelity A y) x₁ - gradient (mriDataFidelity A y) x₂‖ ≤
      ‖A‖ ^ 2 * ‖x₁ - x₂‖ := by
  rw [gradient_mriDataFidelity, gradient_mriDataFidelity, ← map_sub]
  have hsub : (A x₁ - y) - (A x₂ - y) = A (x₁ - x₂) := by
    rw [sub_sub_sub_cancel_right, map_sub]
  rw [hsub]
  calc
    ‖A.adjoint (A (x₁ - x₂))‖ ≤ ‖A.adjoint‖ * ‖A (x₁ - x₂)‖ := A.adjoint.le_opNorm _
    _ = ‖A‖ * ‖A (x₁ - x₂)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖A‖ * (‖A‖ * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg A)
    _ = ‖A‖ ^ 2 * ‖x₁ - x₂‖ := by ring

end Complete

end MRIDataFidelity

end Papers.arxiv_2110_00715
