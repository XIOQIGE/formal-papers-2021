module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yogita Mahatekar, Pallavi S. Scindia, "A New family of methods for solving delay differential
equations", arXiv:2102.06925 (2021-02-13), https://arxiv.org/abs/2102.06925. Original paper
copyright (c) 2021 Yogita Mahatekar, Pallavi S. Scindia, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.RetardedEquation

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Delay Differential Equations: Initial Value Problems and Well-Posedness

This module formalizes (under standard Lean axioms) the initial value problem and Banach-space
well-posedness theory for constant-delay nonautonomous delay differential equations (DDEs)
$$y'(t) = f(t, y(t), y(t - \tau)), \quad t \in [0, T], \qquad
  y(t) = \varphi(t), \quad t \in [-\tau, 0],$$
corresponding to Section 2.1 of Yogita Mahatekar and Pallavi S. Scindia, *A New family of methods
for solving delay differential equations* (`arXiv:2102.06925v1`).

Working on arbitrary real normed and Banach spaces `E`, we define separate-argument Lipschitz
delay vector fields (`IsDelayLipschitzOn`), finite-horizon classical DDE solutions
(`IsDelayODESolOn`), the bridge from autonomous retarded functional differential equation solutions
(`ODE.IsGlobalRetardedSol`), Volterra integral and step-flow representations via `ODE.nonautFlow`,
Grönwall uniqueness (`eqOn_of_isDelayODESolOn`), constructive method-of-steps existence and
uniqueness (`existsUnique_isDelayODESolOn`), concrete scalar and multi-dimensional nonlinear
bounded witnesses, and a Lipschitz-sharpness counterexample.

## Main declarations

- **Separate-argument Lipschitz delay vector fields**:
  `Papers.arxiv_2102_06925.IsDelayLipschitzOn`,
  `Papers.arxiv_2102_06925.isDelayLipschitzOn_def`,
  `Papers.arxiv_2102_06925.isDelayLipschitzOn_iff`,
  `Papers.arxiv_2102_06925.IsDelayLipschitzOn.nonneg_left`,
  `Papers.arxiv_2102_06925.IsDelayLipschitzOn.nonneg_right`,
  `Papers.arxiv_2102_06925.IsDelayLipschitzOn.norm_sub_left_le`,
  `Papers.arxiv_2102_06925.IsDelayLipschitzOn.norm_sub_right_le`,
  `Papers.arxiv_2102_06925.IsDelayLipschitzOn.norm_sub_le`,
  `Papers.arxiv_2102_06925.IsDelayLipschitzOn.mono`.
- **Finite-horizon constant-delay IVP solutions and step/integral APIs**:
  `Papers.arxiv_2102_06925.IsDelayODESolOn`,
  `Papers.arxiv_2102_06925.isDelayODESolOn_def`,
  `Papers.arxiv_2102_06925.isDelayODESolOn_iff`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.eqOn`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.continuousOn`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.hasDerivWithinAt`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.apply_zero`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.hasDerivAt`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.mono`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.of_eqOn_init`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.congr`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.eq_add_intervalIntegral`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.eq_init_add_intervalIntegral`,
  `Papers.arxiv_2102_06925.IsDelayODESolOn.eq_nonautFlow_on_step`.
- **Autonomous RFDE bridges**:
  `Papers.arxiv_2102_06925.isRetardedLipschitz_of_isDelayLipschitzOn`,
  `Papers.arxiv_2102_06925.isGlobalRetardedSol_to_isDelayODESolOn`.
- **Method-of-steps uniqueness and Banach-space existence**:
  `Papers.arxiv_2102_06925.eqOn_of_isDelayODESolOn`,
  `Papers.arxiv_2102_06925.existsUnique_isDelayODESolOn`.
- **Non-vacuity witnesses and hypothesis sharpness**:
  `Papers.arxiv_2102_06925.isDelayLipschitzOn_sin_cos`,
  `Papers.arxiv_2102_06925.existsUnique_isDelayODESolOn_sin_cos`,
  `Papers.arxiv_2102_06925.isDelayLipschitzOn_coupledVecSinCos`,
  `Papers.arxiv_2102_06925.existsUnique_isDelayODESolOn_coupledVecSinCos`,
  `Papers.arxiv_2102_06925.not_unique_isDelayODESolOn_without_lipschitz`.

## Source correspondence

- `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`), Section 2.1 (Delay differential equations):
  - Equations `` and `` (constant-delay IVP on $[0, T]$ with history
    $\varphi$ on $[-\tau, 0]$): `Papers.arxiv_2102_06925.IsDelayODESolOn`,
    `Papers.arxiv_2102_06925.IsDelayODESolOn.eq_add_intervalIntegral`,
    `Papers.arxiv_2102_06925.IsDelayODESolOn.eq_nonautFlow_on_step`,
    `Papers.arxiv_2102_06925.isGlobalRetardedSol_to_isDelayODESolOn`.
  - Equations `` and `` (current-state and delayed-state Lipschitz bounds
    and well-posedness of the IVP): `Papers.arxiv_2102_06925.IsDelayLipschitzOn`,
    `Papers.arxiv_2102_06925.eqOn_of_isDelayODESolOn`,
    `Papers.arxiv_2102_06925.existsUnique_isDelayODESolOn`,
    `Papers.arxiv_2102_06925.existsUnique_isDelayODESolOn_coupledVecSinCos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_06925

open Filter Function MeasureTheory Metric Real Set Topology

/-! ### 1. Separate-Argument Lipschitz Delay Vector Fields -/

section DelayLipschitz

variable {E : Type*} [NormedAddCommGroup E]

/-- A nonautonomous delay vector field $f \colon \mathbb{R} \to E \to E \to E$ is Lipschitz on
$[0, T]$ with constants $L_1 \ge 0$ and $L_2 \ge 0$ in its current-state and delayed-state
arguments if $\|f(t, x_1, u) - f(t, x_2, u)\| \le L_1 \|x_1 - x_2\|$ and
$\|f(t, x, u_1) - f(t, x, u_2)\| \le L_2 \|u_1 - u_2\|$ for all $t \in [0, T]$ and
$x, x_1, x_2, u, u_1, u_2 \in E$. -/
@[expose]
def IsDelayLipschitzOn (f : ℝ → E → E → E) (T L₁ L₂ : ℝ) : Prop :=
  0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    (∀ t ∈ Icc 0 T, ∀ x₁ x₂ u : E, ‖f t x₁ u - f t x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖) ∧
    (∀ t ∈ Icc 0 T, ∀ x u₁ u₂ : E, ‖f t x u₁ - f t x u₂‖ ≤ L₂ * ‖u₁ - u₂‖)

/-- Definitional unfolding of `IsDelayLipschitzOn`. -/
theorem isDelayLipschitzOn_def (f : ℝ → E → E → E) (T L₁ L₂ : ℝ) :
    IsDelayLipschitzOn f T L₁ L₂ =
      (0 ≤ L₁ ∧ 0 ≤ L₂ ∧
        (∀ t ∈ Icc 0 T, ∀ x₁ x₂ u : E, ‖f t x₁ u - f t x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖) ∧
        (∀ t ∈ Icc 0 T, ∀ x u₁ u₂ : E, ‖f t x u₁ - f t x u₂‖ ≤ L₂ * ‖u₁ - u₂‖)) :=
  rfl

/-- Equivalent logical characterization of `IsDelayLipschitzOn`. -/
@[simp, grind =]
theorem isDelayLipschitzOn_iff (f : ℝ → E → E → E) (T L₁ L₂ : ℝ) :
    IsDelayLipschitzOn f T L₁ L₂ ↔
      0 ≤ L₁ ∧ 0 ≤ L₂ ∧
        (∀ t ∈ Icc 0 T, ∀ x₁ x₂ u : E, ‖f t x₁ u - f t x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖) ∧
        (∀ t ∈ Icc 0 T, ∀ x u₁ u₂ : E, ‖f t x u₁ - f t x u₂‖ ≤ L₂ * ‖u₁ - u₂‖) :=
  Iff.rfl

/-- Nonnegativity of the current-state Lipschitz constant $L_1$. -/
theorem IsDelayLipschitzOn.nonneg_left {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) : 0 ≤ L₁ :=
  hf.1

/-- Nonnegativity of the delayed-state Lipschitz constant $L_2$. -/
theorem IsDelayLipschitzOn.nonneg_right {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) : 0 ≤ L₂ :=
  hf.2.1

/-- Lipschitz bound of $f(t, \cdot, u)$ with respect to its current-state argument on $[0, T]$. -/
theorem IsDelayLipschitzOn.norm_sub_left_le {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) {t : ℝ} (ht : t ∈ Icc 0 T) (x₁ x₂ u : E) :
    ‖f t x₁ u - f t x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖ :=
  hf.2.2.1 t ht x₁ x₂ u

/-- Lipschitz bound of $f(t, x, \cdot)$ with respect to its delayed-state argument on $[0, T]$. -/
theorem IsDelayLipschitzOn.norm_sub_right_le {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) {t : ℝ} (ht : t ∈ Icc 0 T) (x u₁ u₂ : E) :
    ‖f t x u₁ - f t x u₂‖ ≤ L₂ * ‖u₁ - u₂‖ :=
  hf.2.2.2 t ht x u₁ u₂

/-- Joint Lipschitz estimate $\|f(t, x_1, u_1) - f(t, x_2, u_2)\| \le L_1 \|x_1 - x_2\| +
L_2 \|u_1 - u_2\|$ for $t \in [0, T]$. -/
theorem IsDelayLipschitzOn.norm_sub_le {f : ℝ → E → E → E} {T L₁ L₂ : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) {t : ℝ} (ht : t ∈ Icc 0 T) (x₁ x₂ u₁ u₂ : E) :
    ‖f t x₁ u₁ - f t x₂ u₂‖ ≤ L₁ * ‖x₁ - x₂‖ + L₂ * ‖u₁ - u₂‖ := by
  rw [← sub_add_sub_cancel (f t x₁ u₁) (f t x₂ u₁) (f t x₂ u₂)]
  exact (norm_add_le _ _).trans
    (add_le_add (hf.norm_sub_left_le ht x₁ x₂ u₁) (hf.norm_sub_right_le ht x₂ u₁ u₂))

/-- Monotonicity of `IsDelayLipschitzOn` under shrinking the horizon $T' \le T$ and enlarging the
Lipschitz constants $L_1 \le L_1'$, $L_2 \le L_2'$. -/
theorem IsDelayLipschitzOn.mono {f : ℝ → E → E → E} {T T' L₁ L₁' L₂ L₂' : ℝ}
    (hf : IsDelayLipschitzOn f T L₁ L₂) (hT : T' ≤ T) (hL₁ : L₁ ≤ L₁') (hL₂ : L₂ ≤ L₂') :
    IsDelayLipschitzOn f T' L₁' L₂' :=
  ⟨hf.nonneg_left.trans hL₁, hf.nonneg_right.trans hL₂,
    fun t ht x₁ x₂ u ↦ (hf.2.2.1 t (Icc_subset_Icc_right hT ht) x₁ x₂ u).trans
      (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _)),
    fun t ht x u₁ u₂ ↦ (hf.2.2.2 t (Icc_subset_Icc_right hT ht) x u₁ u₂).trans
      (mul_le_mul_of_nonneg_right hL₂ (norm_nonneg _))⟩

/-- Autonomous bridge on Lipschitz constants: an autonomous two-state field $g \colon E \to E \to E$
satisfying `IsDelayLipschitzOn` at $T = 0$ induces a history-Lipschitz functional
$\psi \mapsto g(\psi(0), \psi(-\tau))$ with constant $L_1 + L_2$ for $\tau \ge 0$. -/
theorem isRetardedLipschitz_of_isDelayLipschitzOn {g : E → E → E} {τ L₁ L₂ : ℝ} (hτ : 0 ≤ τ)
    (hg : IsDelayLipschitzOn (fun _ x u ↦ g x u) 0 L₁ L₂) :
    ODE.IsRetardedLipschitz (fun ψ ↦ g (ψ 0) (ψ (-τ))) τ (L₁ + L₂) := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨add_nonneg hg.nonneg_left hg.nonneg_right, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hsub : ContinuousOn (φ₁ - φ₂) (Icc (-τ) 0) := hφ₁.sub hφ₂
  have h0 : ‖φ₁ 0 - φ₂ 0‖ ≤ ODE.historySupNorm τ (φ₁ - φ₂) :=
    ODE.norm_apply_le_historySupNorm hsub ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hdelay : ‖φ₁ (-τ) - φ₂ (-τ)‖ ≤ ODE.historySupNorm τ (φ₁ - φ₂) :=
    ODE.norm_apply_le_historySupNorm hsub ⟨le_rfl, neg_nonpos.mpr hτ⟩
  calc ‖g (φ₁ 0) (φ₁ (-τ)) - g (φ₂ 0) (φ₂ (-τ))‖
    _ ≤ L₁ * ‖φ₁ 0 - φ₂ 0‖ + L₂ * ‖φ₁ (-τ) - φ₂ (-τ)‖ :=
      hg.norm_sub_le ⟨le_rfl, le_rfl⟩ (φ₁ 0) (φ₂ 0) (φ₁ (-τ)) (φ₂ (-τ))
    _ ≤ L₁ * ODE.historySupNorm τ (φ₁ - φ₂) + L₂ * ODE.historySupNorm τ (φ₁ - φ₂) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 hg.nonneg_left)
        (mul_le_mul_of_nonneg_left hdelay hg.nonneg_right)
    _ = (L₁ + L₂) * ODE.historySupNorm τ (φ₁ - φ₂) := by ring

end DelayLipschitz

/-! ### 2. Finite-Horizon Constant-Delay IVP Solutions and Autonomous Bridge -/

section DelayODESol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve $y \colon \mathbb{R} \to E$ is a classical solution on $[0, T]$ of the constant-delay
initial value problem $y'(t) = f(t, y(t), y(t - \tau))$ with history $\varphi$ on $[-\tau, 0]$ if
$y$ agrees with $\varphi$ on $[-\tau, 0]$, is continuous on $[-\tau, T]$, and has derivative
$f(t, y(t), y(t - \tau))$ within $[0, T]$ at every $t \in [0, T]$. -/
@[expose]
def IsDelayODESolOn (τ : ℝ) (f : ℝ → E → E → E) (φ : ℝ → E) (T : ℝ) (y : ℝ → E) : Prop :=
  EqOn y φ (Icc (-τ) 0) ∧ ContinuousOn y (Icc (-τ) T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t) (y (t - τ))) (Icc 0 T) t

/-- Definitional unfolding of `IsDelayODESolOn`. -/
theorem isDelayODESolOn_def (τ : ℝ) (f : ℝ → E → E → E) (φ : ℝ → E) (T : ℝ) (y : ℝ → E) :
    IsDelayODESolOn τ f φ T y =
      (EqOn y φ (Icc (-τ) 0) ∧ ContinuousOn y (Icc (-τ) T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t) (y (t - τ))) (Icc 0 T) t) :=
  rfl

/-- Equivalent logical characterization of `IsDelayODESolOn`. -/
@[simp, grind =]
theorem isDelayODESolOn_iff (τ : ℝ) (f : ℝ → E → E → E) (φ : ℝ → E) (T : ℝ) (y : ℝ → E) :
    IsDelayODESolOn τ f φ T y ↔
      EqOn y φ (Icc (-τ) 0) ∧ ContinuousOn y (Icc (-τ) T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t) (y (t - τ))) (Icc 0 T) t :=
  Iff.rfl

/-- Agreement of a constant-delay IVP solution with its initial history $\varphi$ on
$[-\tau, 0]$. -/
theorem IsDelayODESolOn.eqOn {τ T : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) : EqOn y φ (Icc (-τ) 0) :=
  hy.1

/-- Continuity of a constant-delay IVP solution across $[-\tau, T]$. -/
theorem IsDelayODESolOn.continuousOn {τ T : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) : ContinuousOn y (Icc (-τ) T) :=
  hy.2.1

/-- Within-interval derivative of a constant-delay IVP solution on $[0, T]$. -/
theorem IsDelayODESolOn.hasDerivWithinAt {τ T : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt y (f t (y t) (y (t - τ))) (Icc 0 T) t :=
  hy.2.2 t ht

/-- Pointwise initial condition $y(0) = \varphi(0)$ when $\tau \ge 0$. -/
theorem IsDelayODESolOn.apply_zero {τ T : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) (hτ : 0 ≤ τ) : y 0 = φ 0 :=
  hy.eqOn ⟨neg_nonpos.mpr hτ, le_rfl⟩

/-- Interior two-sided derivative $y'(t) = f(t, y(t), y(t - \tau))$ at every $t \in (0, T)$. -/
theorem IsDelayODESolOn.hasDerivAt {τ T : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt y (f t (y t) (y (t - τ))) t :=
  (hy.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Restriction of a constant-delay IVP solution from horizon $T$ to any sub-horizon
$T' \le T$. -/
theorem IsDelayODESolOn.mono {τ T T' : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) (hT' : T' ≤ T) :
    IsDelayODESolOn τ f φ T' y :=
  ⟨hy.eqOn, hy.continuousOn.mono (Icc_subset_Icc_right hT'), fun _ ht ↦
    (hy.hasDerivWithinAt (Icc_subset_Icc_right hT' ht)).mono (Icc_subset_Icc_right hT')⟩

/-- Invariance of `IsDelayODESolOn` under replacing the initial history by one agreeing on
$[-\tau, 0]$. -/
theorem IsDelayODESolOn.of_eqOn_init {τ T : ℝ} {f : ℝ → E → E → E} {φ₁ φ₂ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ₁ T y) (hφ : EqOn φ₁ φ₂ (Icc (-τ) 0)) :
    IsDelayODESolOn τ f φ₂ T y :=
  ⟨hy.eqOn.trans hφ, hy.continuousOn, fun _ ht ↦ hy.hasDerivWithinAt ht⟩

/-- Congruence of `IsDelayODESolOn` for curves agreeing on $[-\tau, T]$ when $\tau \ge 0$ and
$T \ge 0$. -/
theorem IsDelayODESolOn.congr {τ T : ℝ} {f : ℝ → E → E → E} {φ y z : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (heq : EqOn z y (Icc (-τ) T)) :
    IsDelayODESolOn τ f φ T z := by
  refine ⟨fun t ht ↦ (heq ⟨ht.1, ht.2.trans hT⟩).trans (hy.eqOn ht),
    hy.continuousOn.congr heq, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc (-τ) T := ⟨(neg_nonpos.mpr hτ).trans ht.1, ht.2⟩
  have htd_mem : t - τ ∈ Icc (-τ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [heq ht_mem, heq htd_mem]
  exact (hy.hasDerivWithinAt ht).congr
    (fun s hs ↦ heq ⟨(neg_nonpos.mpr hτ).trans hs.1, hs.2⟩) (heq ht_mem)

/-- Autonomous bridge: any global retarded functional differential equation solution of
$y'(t) = g(y(t), y(t - \tau))$ (`ODE.IsGlobalRetardedSol`) restricts on every horizon $T$ to a
constant-delay IVP solution (`IsDelayODESolOn`). -/
theorem isGlobalRetardedSol_to_isDelayODESolOn {τ T : ℝ} {g : E → E → E} {φ y : ℝ → E}
    (hy : ODE.IsGlobalRetardedSol τ (fun ψ ↦ g (ψ 0) (ψ (-τ))) φ y) :
    IsDelayODESolOn τ (fun _ x u ↦ g x u) φ T y := by
  refine ⟨hy.eqOn, hy.continuousOn.mono Icc_subset_Ici_self, fun t ht ↦ ?_⟩
  have hd := (hy.hasDerivWithinAt t ht.1).mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)
  simpa only [ODE.historySegment_apply, add_zero, ← sub_eq_add_neg] using hd

end DelayODESol

/-! ### 3. Volterra Integral Identity and Step-Flow Representation -/

section IntegralAndStepFlow

private lemma continuousOn_delayRHS {E : Type*} [TopologicalSpace E] {τ T : ℝ}
    {f : ℝ → E → E → E} {y : ℝ → E} (hτ : 0 ≤ τ)
    (hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ))
    (hy_cont : ContinuousOn y (Icc (-τ) T)) :
    ContinuousOn (fun s ↦ f s (y s) (y (s - τ))) (Icc 0 T) := by
  have hy_cur : ContinuousOn y (Icc 0 T) :=
    hy_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ))
  have hy_del : ContinuousOn (fun s ↦ y (s - τ)) (Icc 0 T) :=
    hy_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact hf_cont.comp (continuousOn_id.prodMk (hy_cur.prodMk hy_del))
    fun s hs ↦ ⟨hs, mem_univ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Two-point Volterra integral identity**: on a real Banach space, for $\tau \ge 0$ and $f$
continuous on $[0, T] \times E \times E$, any solution $y$ of the constant-delay IVP satisfies
$y(t_2) = y(t_1) + \int_{t_1}^{t_2} f(s, y(s), y(s - \tau))\,\mathrm{d}s$ for all
$t_1, t_2 \in [0, T]$. -/
theorem IsDelayODESolOn.eq_add_intervalIntegral {τ T : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) (hτ : 0 ≤ τ)
    (hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    y t₂ = y t₁ + ∫ s in t₁..t₂, f s (y s) (y (s - τ)) := by
  have hRHS := continuousOn_delayRHS hτ hf_cont hy.continuousOn
  have haux : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      ∫ s in a..b, f s (y s) (y (s - τ)) = y b - y a := fun {a b} ha hb hab ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hy.continuousOn.mono fun s hs ↦ ⟨(neg_nonpos.mpr hτ).trans (ha.1.trans hs.1),
        hs.2.trans hb.2⟩)
      (fun s hs ↦ hy.hasDerivAt ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩)
      (hRHS.mono (by rw [uIcc_of_le hab]; exact fun s hs ↦
        ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)).intervalIntegrable
  rcases le_total t₁ t₂ with hle | hge
  · rw [haux ht₁ ht₂ hle]; abel
  · rw [intervalIntegral.integral_symm, haux ht₂ ht₁ hge]; abel

/-- **Initial-value Volterra integral equation**: for $\tau \ge 0$, $f$ continuous on
$[0, T] \times E \times E$, and $t \in [0, T]$, any solution $y$ satisfies
$y(t) = \varphi(0) + \int_0^t f(s, y(s), y(s - \tau))\,\mathrm{d}s$. -/
theorem IsDelayODESolOn.eq_init_add_intervalIntegral {τ T : ℝ} {f : ℝ → E → E → E} {φ y : ℝ → E}
    (hy : IsDelayODESolOn τ f φ T y) (hτ : 0 ≤ τ)
    (hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = φ 0 + ∫ s in 0..t, f s (y s) (y (s - τ)) := by
  rw [hy.eq_add_intervalIntegral hτ hf_cont ⟨le_rfl, ht.1.trans ht.2⟩ ht, hy.apply_zero hτ]

/-- **Reduction to nonautonomous ODE flow on subintervals**: on any closed subinterval
$[a, b] \subseteq [0, T]$, a constant-delay IVP solution $y$ coincides with the canonical
nonautonomous ODE flow `ODE.nonautFlow` of the frozen-delay field
$(s, x) \mapsto f(s, x, y(s - \tau))$ starting from $y(a)$ at time $a$. -/
theorem IsDelayODESolOn.eq_nonautFlow_on_step {τ T L₁ L₂ a b : ℝ} {f : ℝ → E → E → E}
    {φ y : ℝ → E} (hy : IsDelayODESolOn τ f φ T y) (hτ : 0 ≤ τ)
    (hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ))
    (hf_lip : IsDelayLipschitzOn f T L₁ L₂) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    EqOn y (ODE.nonautFlow (fun s x ↦ f s x (y (s - τ))) a b a (y a)) (Icc a b) := by
  let F : ℝ → E → E := fun s x ↦ f s x (y (s - τ))
  have hsub : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbT⟩
  have hy_del : ContinuousOn (fun q : ℝ × E ↦ y (q.1 - τ)) (Icc a b ×ˢ univ) :=
    hy.continuousOn.comp (continuous_fst.sub continuous_const).continuousOn
      fun q hq ↦ ⟨by linarith [(hsub hq.1).1], by linarith [(hsub hq.1).2]⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) :=
    hf_cont.comp (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hy_del))
      fun q hq ↦ ⟨hsub hq.1, mem_univ _⟩
  have hF_lip : ∀ s ∈ Icc a b, ∀ x₁ x₂ : E, ‖F s x₁ - F s x₂‖ ≤ L₁ * ‖x₁ - x₂‖ :=
    fun s hs x₁ x₂ ↦ hf_lip.norm_sub_left_le (hsub hs) x₁ x₂ (y (s - τ))
  exact ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hab⟩ hF_cont hF_lip
    (hy.continuousOn.mono fun s hs ↦ ⟨(neg_nonpos.mpr hτ).trans (ha0.trans hs.1),
      hs.2.trans hbT⟩)
    rfl (fun s hs ↦ hy.hasDerivAt ⟨ha0.trans_lt hs.1, hs.2.trans_le hbT⟩)

end IntegralAndStepFlow

/-! ### 4. Method-of-Steps Grönwall Uniqueness and Banach-Space Existence -/

section WellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Method-of-steps Grönwall uniqueness**: on any real normed space $E$, if $\tau > 0$ and $f$
satisfies `IsDelayLipschitzOn f T L₁ L₂`, then any two solutions $y_1, y_2$ of the constant-delay
IVP from the same initial history $\varphi$ agree everywhere on $[-\tau, T]$. -/
theorem eqOn_of_isDelayODESolOn {τ T L₁ L₂ : ℝ} {f : ℝ → E → E → E} {φ y₁ y₂ : ℝ → E}
    (hτ : 0 < τ) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (hy₁ : IsDelayODESolOn τ f φ T y₁) (hy₂ : IsDelayODESolOn τ f φ T y₂) :
    EqOn y₁ y₂ (Icc (-τ) T) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact fun t ht ↦ (hy₁.eqOn ⟨ht.1, ht.2.trans hT.le⟩).trans
      (hy₂.eqOn ⟨ht.1, ht.2.trans hT.le⟩).symm
  have hstep : ∀ k : ℕ, EqOn y₁ y₂ (Icc (-τ) (min ((k : ℝ) * τ) T)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul, min_eq_left hT]
      exact fun t ht ↦ (hy₁.eqOn ht).trans (hy₂.eqOn ht).symm
    | succ k ih =>
      set a := min ((k : ℝ) * τ) T
      set b := min (((k + 1 : ℕ) : ℝ) * τ) T
      rcases le_or_gt T ((k : ℝ) * τ) with hkT | hkT
      · have haT : a = T := min_eq_right hkT
        have hbT : b = T := min_eq_right (hkT.trans (by push_cast; linarith))
        rwa [hbT, ← haT]
      · have ha_eq : a = (k : ℝ) * τ := min_eq_left hkT.le
        have ha0 : 0 ≤ a := by rw [ha_eq]; positivity
        have hbT : b ≤ T := min_le_right _ _
        have hab : a ≤ b := min_le_min_right T (by push_cast; linarith)
        have hIcc_ab : EqOn y₁ y₂ (Icc a b) := fun t ht ↦ by
          have ha_mem : a ∈ Icc (-τ) a := ⟨by linarith, le_rfl⟩
          have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
            (f := fun s ↦ y₁ s - y₂ s)
            (f' := fun s ↦ f s (y₁ s) (y₁ (s - τ)) - f s (y₂ s) (y₂ (s - τ)))
            (δ := 0) (K := L₁) (ε := 0) ⟨le_rfl, hab⟩
            ((hy₁.continuousOn.sub hy₂.continuousOn).mono fun s hs ↦
              ⟨by linarith [hs.1], hs.2.trans hbT⟩)
            (fun s hs ↦ (hy₁.hasDerivAt ⟨ha0.trans_lt hs.1, hs.2.trans_le hbT⟩).sub
              (hy₂.hasDerivAt ⟨ha0.trans_lt hs.1, hs.2.trans_le hbT⟩))
            (by simp [ih ha_mem])
            (fun s hs ↦ by
              have hdel : s - τ ∈ Icc (-τ) a := by
                have hsb : s < ((k + 1 : ℕ) : ℝ) * τ := hs.2.trans_le (min_le_left _ _)
                refine ⟨by linarith [hs.1], ?_⟩
                rw [ha_eq]
                push_cast at hsb
                linarith
              rw [ih hdel, add_zero]
              exact hf.norm_sub_left_le ⟨(ha0.trans_lt hs.1).le, hs.2.le.trans hbT⟩ _ _ _)
            t ht
          rw [gronwallBound_ε0_δ0] at hgr
          exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
        intro t ht
        rcases le_or_gt t a with hta | hat
        · exact ih ⟨ht.1, hta⟩
        · exact hIcc_ab ⟨hat.le, ht.2⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (T / τ)
  have hNT : T ≤ (N : ℝ) * τ := ((div_lt_iff₀ hτ).mp hN).le
  simpa only [min_eq_right hNT] using hstep N

section Existence

variable [CompleteSpace E]

/-- Recursive method-of-steps trajectory extending $\varphi$ across $[0, T]$ in steps of length
$\tau$ via `ODE.nonautFlow`. -/
private noncomputable def delayStepCurve (τ : ℝ) (f : ℝ → E → E → E) (φ : ℝ → E) (T : ℝ) :
    ℕ → ℝ → E
  | 0 => φ
  | k + 1 =>
    let yk := delayStepCurve τ f φ T k
    let a := min ((k : ℝ) * τ) T
    let b := min (((k + 1 : ℕ) : ℝ) * τ) T
    let Fk : ℝ → E → E := fun s x ↦ f s x (yk (s - τ))
    fun t ↦ if t ≤ a then yk t else ODE.nonautFlow Fk a b a (yk a) t

private lemma isDelayODESolOn_delayStepCurve {τ T L₁ L₂ : ℝ} {f : ℝ → E → E → E} {φ : ℝ → E}
    (hτ : 0 < τ) (hT : 0 ≤ T)
    (hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ))
    (hf_lip : IsDelayLipschitzOn f T L₁ L₂) (hφ : ContinuousOn φ (Icc (-τ) 0)) (k : ℕ) :
    IsDelayODESolOn τ f φ (min ((k : ℝ) * τ) T) (delayStepCurve τ f φ T k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, min_eq_left hT]
    refine ⟨eqOn_refl φ _, hφ, fun t ht ↦ ?_⟩
    rw [Icc_self] at ht ⊢
    subst ht
    rw [← hasDerivWithinAt_sdiff_singleton, sdiff_self,
      hasDerivWithinAt_iff_tendsto, nhdsWithin_empty]
    exact tendsto_bot
  | succ k ih =>
    set yk := delayStepCurve τ f φ T k
    set a := min ((k : ℝ) * τ) T
    set b := min (((k + 1 : ℕ) : ℝ) * τ) T
    set Fk : ℝ → E → E := fun s x ↦ f s x (yk (s - τ))
    set γk : ℝ → E := ODE.nonautFlow Fk a b a (yk a)
    set yNext : ℝ → E := delayStepCurve τ f φ T (k + 1)
    have hyNext_def : ∀ t, yNext t = if t ≤ a then yk t else γk t := fun _ ↦ rfl
    rcases le_or_gt T ((k : ℝ) * τ) with hkT | hkT
    · have haT : a = T := min_eq_right hkT
      have hbT : b = T := min_eq_right (hkT.trans (by push_cast; linarith))
      rw [hbT]
      rw [haT] at ih
      exact ih.congr hτ.le hT fun t ht ↦ by rw [hyNext_def, haT, ite_eq_left ht.2]
    · have ha_eq : a = (k : ℝ) * τ := min_eq_left hkT.le
      have ha0 : 0 ≤ a := by rw [ha_eq]; positivity
      have hbT : b ≤ T := min_le_right _ _
      have hab : a < b := lt_min (by rw [ha_eq]; push_cast; linarith) (by rw [ha_eq]; exact hkT)
      have hba_tau : b ≤ a + τ := by
        rw [ha_eq]
        exact (min_le_left _ _).trans_eq (by push_cast; ring)
      have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      have hsub_0T : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbT⟩
      have hy_del : ContinuousOn (fun q : ℝ × E ↦ yk (q.1 - τ)) (Icc a b ×ˢ univ) :=
        ih.continuousOn.comp (continuous_fst.sub continuous_const).continuousOn
          fun q hq ↦ ⟨by linarith [hq.1.1], by linarith [hq.1.2, hba_tau]⟩
      have hFk_cont : ContinuousOn (uncurry Fk) (Icc a b ×ˢ univ) :=
        hf_cont.comp
          (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hy_del))
          fun q hq ↦ ⟨hsub_0T hq.1, mem_univ _⟩
      have hFk_lip : ∀ s ∈ Icc a b, ∀ x₁ x₂ : E, ‖Fk s x₁ - Fk s x₂‖ ≤ L₁ * ‖x₁ - x₂‖ :=
        fun s hs x₁ x₂ ↦ hf_lip.norm_sub_left_le (hsub_0T hs) x₁ x₂ (yk (s - τ))
      have hyNext_le_a : ∀ {t : ℝ}, t ≤ a → yNext t = yk t := fun ht ↦ by
        rw [hyNext_def, ite_eq_left ht]
      have hyNext_ab : EqOn yNext γk (Icc a b) := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | hat
        · rw [hyNext_le_a le_rfl]
          exact (ODE.nonautFlow_init Fk ha_mem (yk a)).symm
        · rw [hyNext_def, ite_eq_right (not_le_of_gt hat)]
      have hyNext_eqOn : EqOn yNext φ (Icc (-τ) 0) := fun t ht ↦ by
        rw [hyNext_le_a (ht.2.trans ha0)]
        exact ih.eqOn ht
      have hyNext_cont : ContinuousOn yNext (Icc (-τ) b) := by
        rw [← Icc_union_Icc_eq_Icc (by linarith : -τ ≤ a) hab.le]
        exact (ih.continuousOn.congr fun t ht ↦ hyNext_le_a ht.2).union_of_isClosed
          ((ODE.continuousOn_nonautFlow ha_mem hFk_cont hFk_lip (yk a)).congr hyNext_ab)
          isClosed_Icc isClosed_Icc
      have h_left_deriv : ∀ t ∈ Icc 0 a,
          HasDerivWithinAt yNext (f t (yNext t) (yNext (t - τ))) (Icc 0 a) t := fun t ht ↦ by
        rw [hyNext_le_a ht.2, hyNext_le_a (by linarith [ht.2])]
        exact (ih.hasDerivWithinAt ht).congr (fun s hs ↦ hyNext_le_a hs.2) (hyNext_le_a ht.2)
      have h_right_deriv : ∀ t ∈ Icc a b,
          HasDerivWithinAt yNext (f t (yNext t) (yNext (t - τ))) (Icc a b) t := fun t ht ↦ by
        have hd := ODE.hasDerivWithinAt_nonautFlow ha_mem hFk_cont hFk_lip (yk a) ht
        have hd' : HasDerivWithinAt yNext (f t (γk t) (yk (t - τ))) (Icc a b) t :=
          hd.congr hyNext_ab (hyNext_ab ht)
        rwa [← hyNext_ab ht, ← hyNext_le_a (by linarith [ht.2, hba_tau])] at hd'
      refine ⟨hyNext_eqOn, hyNext_cont, fun t ht ↦ ?_⟩
      rcases lt_trichotomy t a with hta | rfl | hat
      · exact (h_left_deriv t ⟨ht.1, hta.le⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio a, isOpen_Iio, hta, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩)
      · have hu := (h_left_deriv a ⟨ha0, le_rfl⟩).union (h_right_deriv a ha_mem)
        rwa [Icc_union_Icc_eq_Icc ha0 hab.le] at hu
      · exact (h_right_deriv t ⟨hat.le, ht.2⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat, fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2.2⟩⟩)

/-- **Banach-space existence and uniqueness for constant-delay DDEs (method of steps)**: on a real
Banach space $E$, if $\tau > 0$, $T \ge 0$, $f$ is continuous on $[0, T] \times E \times E$ and
satisfies `IsDelayLipschitzOn f T L₁ L₂`, and $\varphi$ is continuous on $[-\tau, 0]$, then there
exists a classical solution $y$ of the constant-delay IVP on $[0, T]$, unique up to equality on
$[-\tau, T]$. -/
theorem existsUnique_isDelayODESolOn {τ T L₁ L₂ : ℝ} {f : ℝ → E → E → E} {φ : ℝ → E}
    (hτ : 0 < τ) (hT : 0 ≤ T)
    (hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ))
    (hf_lip : IsDelayLipschitzOn f T L₁ L₂) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ y : ℝ → E, IsDelayODESolOn τ f φ T y ∧
      ∀ z : ℝ → E, IsDelayODESolOn τ f φ T z → EqOn z y (Icc (-τ) T) := by
  let N : ℕ := Nat.floor (T / τ) + 1
  have hNT : T ≤ (N : ℝ) * τ := by
    have hlt : T / τ < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (T / τ)
    exact ((div_lt_iff₀ hτ).mp hlt).le
  have hsol : IsDelayODESolOn τ f φ T (delayStepCurve τ f φ T N) := by
    simpa only [min_eq_right hNT] using
      isDelayODESolOn_delayStepCurve hτ hT hf_cont hf_lip hφ N
  exact ⟨delayStepCurve τ f φ T N, hsol, fun z hz ↦ eqOn_of_isDelayODESolOn hτ hf_lip hz hsol⟩

end Existence

end WellPosedness

/-! ### 5. Concrete Non-Vacuity Witnesses and Lipschitz Sharpness -/

section Witnesses

/-- The scalar nonautonomous bounded nonlinear delay field
$(t, x, u) \mapsto \sin(t + x) + \cos u$ satisfies `IsDelayLipschitzOn` on $[0, T]$ with constants
$L_1 = 1$ and $L_2 = 1$. -/
theorem isDelayLipschitzOn_sin_cos (T : ℝ) :
    IsDelayLipschitzOn (fun t x u : ℝ ↦ Real.sin (t + x) + Real.cos u) T 1 1 := by
  refine ⟨zero_le_one, zero_le_one, fun t _ x₁ x₂ u ↦ ?_, fun t _ x u₁ u₂ ↦ ?_⟩
  · rw [add_sub_add_right_eq_sub, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (Real.abs_sin_sub_sin_le (t + x₁) (t + x₂)).trans_eq (by rw [add_sub_add_left_eq_sub])
  · rw [add_sub_add_left_eq_sub, one_mul, ← dist_eq_norm, ← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul u₁ u₂

/-- **Scalar non-vacuity witness**: for every $\tau > 0$, $T \ge 0$, and continuous history
$\varphi$ on $[-\tau, 0]$, the bounded nonautonomous nonlinear DDE
$y'(t) = \sin(t + y(t)) + \cos(y(t - \tau))$ admits a unique classical solution on $[0, T]$. -/
theorem existsUnique_isDelayODESolOn_sin_cos {τ T : ℝ} {φ : ℝ → ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    (∀ t x u : ℝ, ‖Real.sin (t + x) + Real.cos u‖ ≤ 2) ∧
      ∃ y : ℝ → ℝ, IsDelayODESolOn τ (fun t x u ↦ Real.sin (t + x) + Real.cos u) φ T y ∧
        ∀ z : ℝ → ℝ, IsDelayODESolOn τ (fun t x u ↦ Real.sin (t + x) + Real.cos u) φ T z →
          EqOn z y (Icc (-τ) T) := by
  refine ⟨fun t x u ↦ ?_, existsUnique_isDelayODESolOn hτ hT ?_ (isDelayLipschitzOn_sin_cos T) hφ⟩
  · rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (t + x), Real.abs_cos_le_one u])
  · exact ((Real.continuous_sin.comp (continuous_fst.add (continuous_fst.comp continuous_snd))).add
      (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))).continuousOn

/-- Coupled $n$-dimensional bounded nonlinear delay system
$f_i(t, x, u) = \sin(t + x_i) + \cos(u_{\mathrm{rev}(i)})$ on `Fin n → ℝ`, satisfying
`IsDelayLipschitzOn` with constants $L_1 = 1$ and $L_2 = 1$. -/
theorem isDelayLipschitzOn_coupledVecSinCos (n : ℕ) (T : ℝ) :
    IsDelayLipschitzOn
      (fun (t : ℝ) (x u : Fin n → ℝ) (i : Fin n) ↦ Real.sin (t + x i) + Real.cos (u (Fin.rev i)))
      T 1 1 := by
  refine ⟨zero_le_one, zero_le_one, fun t _ x₁ x₂ u ↦ ?_, fun t _ x u₁ u₂ ↦ ?_⟩
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x₁ - x₂))).mpr fun i ↦ ?_
    change |Real.sin (t + x₁ i) + Real.cos (u (Fin.rev i)) -
      (Real.sin (t + x₂ i) + Real.cos (u (Fin.rev i)))| ≤ ‖x₁ - x₂‖
    rw [add_sub_add_right_eq_sub]
    exact (Real.abs_sin_sub_sin_le (t + x₁ i) (t + x₂ i)).trans
      (by
        simpa only [add_sub_add_left_eq_sub, ← Real.norm_eq_abs, Pi.sub_apply] using
          norm_le_pi_norm (x₁ - x₂) i)
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u₁ - u₂))).mpr fun i ↦ ?_
    change ‖Real.sin (t + x i) + Real.cos (u₁ (Fin.rev i)) -
      (Real.sin (t + x i) + Real.cos (u₂ (Fin.rev i)))‖ ≤ ‖u₁ - u₂‖
    rw [add_sub_add_left_eq_sub, ← dist_eq_norm]
    have hcos : dist (Real.cos (u₁ (Fin.rev i))) (Real.cos (u₂ (Fin.rev i))) ≤
        ‖u₁ (Fin.rev i) - u₂ (Fin.rev i)‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
        Real.lipschitzWith_cos.dist_le_mul (u₁ (Fin.rev i)) (u₂ (Fin.rev i))
    exact hcos.trans (norm_le_pi_norm (u₁ - u₂) (Fin.rev i))

/-- **Multi-dimensional system non-vacuity witness**: for every dimension $n \in \mathbb{N}$,
$\tau > 0$, $T \ge 0$, and continuous vector history
$\varphi \colon [-\tau, 0] \to (\mathrm{Fin}\,n \to \mathbb{R})$, the coupled bounded nonlinear DDE
system $y_i'(t) = \sin(t + y_i(t)) + \cos(y_{\mathrm{rev}(i)}(t - \tau))$ admits a unique classical
solution on $[0, T]$. -/
theorem existsUnique_isDelayODESolOn_coupledVecSinCos (n : ℕ) {τ T : ℝ} {φ : ℝ → Fin n → ℝ}
    (hτ : 0 < τ) (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    (∀ (t : ℝ) (x u : Fin n → ℝ),
      ‖(fun i : Fin n ↦ Real.sin (t + x i) + Real.cos (u (Fin.rev i)))‖ ≤ 2) ∧
    ∃ y : ℝ → Fin n → ℝ,
      IsDelayODESolOn τ
        (fun t x u i ↦ Real.sin (t + x i) + Real.cos (u (Fin.rev i))) φ T y ∧
      ∀ z : ℝ → Fin n → ℝ,
        IsDelayODESolOn τ
          (fun t x u i ↦ Real.sin (t + x i) + Real.cos (u (Fin.rev i))) φ T z →
        EqOn z y (Icc (-τ) T) := by
  refine ⟨fun t x u ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_,
    existsUnique_isDelayODESolOn hτ hT ?_ (isDelayLipschitzOn_coupledVecSinCos n T) hφ⟩
  · rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans
      (by linarith [Real.abs_sin_le_one (t + x i), Real.abs_cos_le_one (u (Fin.rev i))])
  · exact (continuous_pi fun i ↦
      (Real.continuous_sin.comp
        (continuous_fst.add ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).add
      (Real.continuous_cos.comp
        ((continuous_apply (Fin.rev i)).comp (continuous_snd.comp continuous_snd)))).continuousOn

/-- **Sharpness of `IsDelayLipschitzOn` in `eqOn_of_isDelayODESolOn`**: for the continuous
non-Lipschitz delay field $f(t, x, u) = 4 t \sqrt{|x|}$ with $\tau = 1$, $T = 1$, and zero history
$\varphi = 0$, both $y_1 \equiv 0$ and $y_2(t) = \max(t, 0)^4$ solve the constant-delay IVP on
$[0, 1]$ while $y_1(1) \ne y_2(1)$. -/
theorem not_unique_isDelayODESolOn_without_lipschitz :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (y₁ y₂ : ℝ → ℝ),
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      IsDelayODESolOn 1 f 0 1 y₁ ∧
      IsDelayODESolOn 1 f 0 1 y₂ ∧
      ¬ EqOn y₁ y₂ (Icc (-1) 1) := by
  let f : ℝ → ℝ → ℝ → ℝ := fun t x _ ↦ 4 * t * Real.sqrt |x|
  let y₁ : ℝ → ℝ := fun _ ↦ 0
  let y₂ : ℝ → ℝ := fun t ↦ (max t 0) ^ 4
  have hf_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    (continuous_const.mul continuous_fst).mul
      (Real.continuous_sqrt.comp (continuous_abs.comp (continuous_fst.comp continuous_snd)))
  refine ⟨f, y₁, y₂, hf_cont, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩
    simpa [f, y₁] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · refine ⟨fun t ht ↦ by simp [y₂, max_eq_right ht.2],
      ((continuous_id.max continuous_const).pow 4).continuousOn, fun t ht ↦ ?_⟩
    have hEq : EqOn y₂ (fun s : ℝ ↦ s ^ 4) (Icc 0 1) := fun s hs ↦ by simp [y₂, max_eq_left hs.1]
    have hyt : y₂ t = t ^ 4 := hEq ht
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t)
    have hval : f t (y₂ t) (y₂ (t - 1)) = 4 * t ^ 3 := by
      change 4 * t * Real.sqrt |y₂ t| = 4 * t ^ 3
      rw [hyt, abs_of_nonneg (by positivity), show t ^ 4 = (t ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg t)]
      ring
    rw [hval]
    exact hd.hasDerivWithinAt.congr hEq hyt
  · intro heq
    have h1 : y₁ 1 = y₂ 1 := heq ⟨by norm_num, le_rfl⟩
    norm_num [y₁, y₂] at h1

end Witnesses

end Papers.arxiv_2102_06925
