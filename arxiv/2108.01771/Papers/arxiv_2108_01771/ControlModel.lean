module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Smith and Margaret P. Chapman,
   "On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria",
   arXiv:2108.01771 (v1, 2021), https://arxiv.org/abs/2108.01771.
   Original paper copyright (c) 2021 Kevin M. Smith and Margaret P. Chapman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Control System Model and Dynamic Programming for Exponential Utility

This module formalizes the discrete-time finite-horizon stochastic control system model
(Section II-B) and the dynamic programming recursion and verification theory for Exponential
Utility (EU) optimal control (Section III-A, Problem 1, Algorithm 1, and Remarks 1 and 3) from
Smith and Chapman (2021), arXiv:2108.01771.

## Main declarations

* `Papers.arxiv_2108_01771.ControlSystemModel`: discrete-time finite-horizon stochastic control
  system with Borel-measurable dynamics $f : S \times A \times D \to S$, Markov disturbance
  kernel $p(\cdot \mid x, u)$, and lower-bounded Borel-measurable stage cost $c$ and terminal cost
  $c_N$ (Section II-B).
* `Papers.arxiv_2108_01771.ControlSystemModel.cumCostLowerBound`: cumulative cost lower bound
  $\underline{b} := (N + 1)\underline{d}$ (Section II-B).
* `Papers.arxiv_2108_01771.ControlSystemModel.translatedStageCost` and
  `Papers.arxiv_2108_01771.ControlSystemModel.translatedTerminalCost`: non-negative translated
  costs $c' := c - \underline{d}$ and $c_N' := c_N - \underline{d}$ (Section II-B).
* `Papers.arxiv_2108_01771.Trajectory`: trajectory sample space
  $\Omega := (S \times A)^N \times S$, together with `cumulativeCost` ($Z$, eq. (1)) and
  `translatedCumulativeCost` ($Z'$, eq. (2)).
* `Papers.arxiv_2108_01771.ControlSystemModel.HasUpperCostBound` and
  `Papers.arxiv_2108_01771.ControlSystemModel.cumCostSpan`: upper cost bound $\bar{d}$ and
  cumulative span $\bar{a} := (\bar{d} - \underline{d})(N + 1)$ (Assumption 2 and Section III-B2).
* `Papers.arxiv_2108_01771.MarkovPolicy` and `Papers.arxiv_2108_01771.IsMeasurableMarkovPolicy`:
  deterministic Borel-measurable Markov policies $\Pi'$ (Section II-B).
* `Papers.arxiv_2108_01771.ControlSystemModel.euStepOp`, `euDPFromEnd`, `euDPValue`, and
  `euDPActionValue`: Bellman operator and backward recursion $V_t^\theta$, $v_{t+1}^\theta$ for
  Exponential Utility (Algorithm 1).
* `Papers.arxiv_2108_01771.ControlSystemModel.policyEUFromEnd`, `policyEUValue`, `policyEU`, and
  `policyExpMomentFromEnd`: policy evaluation $\rho_{\theta, x}^\pi(Z)$ and its exponential moment
  representation $\frac{-2}{\theta} \log E_x^\pi(e^{\frac{-\theta}{2} Z})$ (eq. (3)).
* `Papers.arxiv_2108_01771.ControlSystemModel.optimalEUValue` and `IsOptimalForEU`: optimal EU
  value function $V_\theta^*(x) := \inf_{\pi \in \Pi'} \rho_{\theta, x}^\pi(Z)$ and policy
  optimality (Problem 1).
* `Papers.arxiv_2108_01771.ControlSystemModel.euDPValue_le_policyEUValue`,
  `Papers.arxiv_2108_01771.ControlSystemModel.euDPValue_zero_le_optimalEUValue`, and
  `Papers.arxiv_2108_01771.ControlSystemModel.isOptimalForEU_of_selector`: dynamic programming
  verification and optimal measurable selector theorem for Algorithm 1 (Section III-A).
* `Papers.arxiv_2108_01771.ControlSystemModel.euDPValueTranslated` and
  `Papers.arxiv_2108_01771.ControlSystemModel.euDPValue_zero_eq_add_translated`: Algorithm 1
  restricted to non-negative translated costs satisfies $V_0^\theta(x) = \underline{b} +
  V_0'^\theta(x)$ (Remark 3).
* `Papers.arxiv_2108_01771.ControlSystemModel.policyTranslatedExpectation`, `policyExpectation`,
  and `riskNeutralTranslatedValue`: risk-neutral translated expectation $E_x^\pi(Z')$ and
  optimal risk-neutral value $J'(x) := \inf_{\pi \in \Pi'} E_x^\pi(Z')$ (Sections II-B and III-B3).

## Source correspondence

* Section II-B (`\label{controlsysmodel}`, lines 268–308): `ControlSystemModel`,
  `cumCostLowerBound`, `translatedStageCost`, `translatedTerminalCost`, `Trajectory`,
  `cumulativeCost` (`\eqref{myZ}`), `translatedCumulativeCost` (`\eqref{zprime}`),
  `MarkovPolicy`, `IsMeasurableMarkovPolicy`.
* Section II-C (`\label{euintro}`, lines 310–321): `policyEU`, `policyExpMomentFromEnd`,
  `policyEUFromEnd_eq_log_policyExpMomentFromEnd` (`\eqref{exputility}`).
* Section III, Problem 1 & Remark 1 (`\label{prob1}`, lines 410–434): `optimalEUValue`,
  `IsOptimalForEU`, `cumCostLowerBound_le_policyEU`, `policyEU_le`,
  `cumCostLowerBound_le_optimalEUValue`.
* Section III-A, Algorithm 1 (`\label{valalgwhittle}`, lines 456–464): `euStepOp`, `euDPFromEnd`,
  `euDPValue`, `euDPActionValue`, `euDPValue_horizon`, `euDPActionValue_apply`, `euDPValue_of_lt`,
  `euDPValue_le_policyEUValue`, `isOptimalForEU_of_selector`.
* Section III-A, Remark 3 (`\label{remarkmod}`, lines 466–475): `euStepOpTranslated`,
  `euDPFromEndTranslated`, `euDPValueTranslated`, `euDPActionValueTranslated`,
  `euDPFromEnd_eq_add_euDPFromEndTranslated`, `euDPValue_zero_eq_add_translated`.
* Section III-B3 (`\label{upperboundmethod}`, line 650): `policyTranslatedFromEnd`,
  `policyTranslatedExpectation`, `policyExpectation`, `riskNeutralTranslatedValue`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2108_01771

/-! ## Section II-B: Control System Model and Trajectory Costs -/

/-- Discrete-time finite-horizon stochastic control system model on Borel measurable state space
$S$, control space $A$, and disturbance space $D$ (Section II-B, `root.tex` lines 268–283). -/
structure ControlSystemModel (S A D : Type*)
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D] where
  /-- Discrete time horizon length $N \in \mathbb{N}$. -/
  horizon : ℕ
  /-- System dynamics $f : S \times A \times D \to S$, $x_{t+1} = f(x_t, u_t, w_t)$. -/
  dynamics : S → A → D → S
  /-- Borel measurability of the uncurried dynamics $f : S \times A \times D \to S$. -/
  measurable_dynamics : Measurable (fun p : S × A × D ↦ dynamics p.1 p.2.1 p.2.2)
  /-- Conditional disturbance distribution kernel $p(\cdot \mid x, u)$ on $D$ given $S \times A$. -/
  disturbanceKernel : Kernel (S × A) D
  /-- The disturbance stochastic kernel $p(\cdot \mid x, u)$ is a Markov kernel. -/
  isMarkovKernel : IsMarkovKernel disturbanceKernel
  /-- Stage cost function $c : S \times A \to \mathbb{R}$. -/
  stageCost : S → A → ℝ
  /-- Borel measurability of the uncurried stage cost $c : S \times A \to \mathbb{R}$. -/
  measurable_stageCost : Measurable (Function.uncurry stageCost)
  /-- Terminal cost function $c_N : S \to \mathbb{R}$. -/
  terminalCost : S → ℝ
  /-- Borel measurability of the terminal cost $c_N : S \to \mathbb{R}$. -/
  measurable_terminalCost : Measurable terminalCost
  /-- Common lower bound $\underline{d} \in \mathbb{R}$ for stage and terminal costs. -/
  costLowerBound : ℝ
  /-- The stage cost $c$ is bounded below by $\underline{d}$. -/
  le_stageCost : ∀ x u, costLowerBound ≤ stageCost x u
  /-- The terminal cost $c_N$ is bounded below by $\underline{d}$. -/
  le_terminalCost : ∀ x, costLowerBound ≤ terminalCost x

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

instance (M : ControlSystemModel S A D) : IsMarkovKernel M.disturbanceKernel :=
  M.isMarkovKernel

/-- For fixed $(x, u) \in S \times A$, the disturbance-to-next-state map $w \mapsto f(x, u, w)$ is
measurable. -/
theorem ControlSystemModel.measurable_dynamics_right (M : ControlSystemModel S A D)
    (x : S) (u : A) : Measurable (M.dynamics x u) :=
  M.measurable_dynamics.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The dynamics function viewed on $((S \times A) \times D) \to S$ is measurable. -/
theorem ControlSystemModel.measurable_dynamics_prod (M : ControlSystemModel S A D) :
    Measurable (fun q : (S × A) × D ↦ M.dynamics q.1.1 q.1.2 q.2) :=
  M.measurable_dynamics.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- Cumulative cost lower bound $\underline{b} := (N + 1)\underline{d}$
(Section II-B, `root.tex` line 278). -/
def ControlSystemModel.cumCostLowerBound (M : ControlSystemModel S A D) : ℝ :=
  ((M.horizon : ℝ) + 1) * M.costLowerBound

@[simp, grind =]
theorem ControlSystemModel.cumCostLowerBound_def (M : ControlSystemModel S A D) :
    M.cumCostLowerBound = ((M.horizon : ℝ) + 1) * M.costLowerBound :=
  rfl

/-- Translated non-negative stage cost $c'(x, u) := c(x, u) - \underline{d}$
(Section II-B, `root.tex` line 282). -/
def ControlSystemModel.translatedStageCost (M : ControlSystemModel S A D) (x : S) (u : A) : ℝ :=
  M.stageCost x u - M.costLowerBound

@[simp, grind =]
theorem ControlSystemModel.translatedStageCost_def (M : ControlSystemModel S A D)
    (x : S) (u : A) :
    M.translatedStageCost x u = M.stageCost x u - M.costLowerBound :=
  rfl

/-- Translated non-negative terminal cost $c_N'(x) := c_N(x) - \underline{d}$
(Section II-B, `root.tex` line 282). -/
def ControlSystemModel.translatedTerminalCost (M : ControlSystemModel S A D) (x : S) : ℝ :=
  M.terminalCost x - M.costLowerBound

@[simp, grind =]
theorem ControlSystemModel.translatedTerminalCost_def (M : ControlSystemModel S A D) (x : S) :
    M.translatedTerminalCost x = M.terminalCost x - M.costLowerBound :=
  rfl

/-- The translated stage cost $c'$ is non-negative everywhere. -/
theorem ControlSystemModel.translatedStageCost_nonneg (M : ControlSystemModel S A D)
    (x : S) (u : A) : 0 ≤ M.translatedStageCost x u :=
  sub_nonneg.mpr (M.le_stageCost x u)

/-- The translated terminal cost $c_N'$ is non-negative everywhere. -/
theorem ControlSystemModel.translatedTerminalCost_nonneg (M : ControlSystemModel S A D)
    (x : S) : 0 ≤ M.translatedTerminalCost x :=
  sub_nonneg.mpr (M.le_terminalCost x)

/-- Borel measurability of the uncurried translated stage cost $c'$. -/
theorem ControlSystemModel.measurable_translatedStageCost (M : ControlSystemModel S A D) :
    Measurable (Function.uncurry M.translatedStageCost) :=
  M.measurable_stageCost.sub measurable_const

/-- Borel measurability of the translated terminal cost $c_N'$. -/
theorem ControlSystemModel.measurable_translatedTerminalCost (M : ControlSystemModel S A D) :
    Measurable M.translatedTerminalCost :=
  M.measurable_terminalCost.sub measurable_const

/-- Trajectory sample space $\Omega := (S \times A)^N \times S$
(Section II-B, `root.tex` line 274). -/
abbrev Trajectory (S A : Type*) (N : ℕ) : Type _ :=
  (Fin N → S × A) × S

/-- Cumulative trajectory cost $Z(\omega) := c_N(x_N) + \sum_{t=0}^{N-1} c(x_t, u_t)$
(Section II-B, eq. (1), `root.tex` line 276). -/
def ControlSystemModel.cumulativeCost (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) : ℝ :=
  M.terminalCost ω.2 + ∑ t : Fin M.horizon, M.stageCost (ω.1 t).1 (ω.1 t).2

@[simp, grind =]
theorem ControlSystemModel.cumulativeCost_def (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    M.cumulativeCost ω =
      M.terminalCost ω.2 + ∑ t : Fin M.horizon, M.stageCost (ω.1 t).1 (ω.1 t).2 :=
  rfl

/-- Translated non-negative cumulative trajectory cost
$Z'(\omega) := c_N'(x_N) + \sum_{t=0}^{N-1} c'(x_t, u_t)$
(Section II-B, eq. (2), `root.tex` line 280). -/
def ControlSystemModel.translatedCumulativeCost (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) : ℝ :=
  M.translatedTerminalCost ω.2 + ∑ t : Fin M.horizon, M.translatedStageCost (ω.1 t).1 (ω.1 t).2

@[simp, grind =]
theorem ControlSystemModel.translatedCumulativeCost_def (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    M.translatedCumulativeCost ω =
      M.translatedTerminalCost ω.2 +
        ∑ t : Fin M.horizon, M.translatedStageCost (ω.1 t).1 (ω.1 t).2 :=
  rfl

/-- Identity $Z'(\omega) = Z(\omega) - \underline{b}$
(Section II-B, eq. (2), `root.tex` line 280). -/
theorem ControlSystemModel.translatedCumulativeCost_eq (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    M.translatedCumulativeCost ω = M.cumulativeCost ω - M.cumCostLowerBound := by
  simp only [translatedCumulativeCost_def, translatedTerminalCost_def, translatedStageCost_def,
    cumulativeCost_def, cumCostLowerBound_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Identity $Z(\omega) = \underline{b} + Z'(\omega)$
(Section II-B, eq. (2) and Section II-C, `root.tex` lines 280, 320). -/
theorem ControlSystemModel.cumulativeCost_eq (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    M.cumulativeCost ω = M.cumCostLowerBound + M.translatedCumulativeCost ω := by
  rw [M.translatedCumulativeCost_eq ω]
  ring

/-- The translated cumulative cost $Z'$ is non-negative on every trajectory $\omega \in \Omega$
(Section II-B, `root.tex` line 278). -/
theorem ControlSystemModel.translatedCumulativeCost_nonneg (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    0 ≤ M.translatedCumulativeCost ω :=
  add_nonneg (M.translatedTerminalCost_nonneg ω.2)
    (Finset.sum_nonneg fun t _ ↦ M.translatedStageCost_nonneg (ω.1 t).1 (ω.1 t).2)

/-- The cumulative cost $Z$ is bounded below by $\underline{b} = (N + 1)\underline{d}$ on every
trajectory $\omega \in \Omega$ (Section II-B, eq. (1), `root.tex` line 276). -/
theorem ControlSystemModel.cumCostLowerBound_le_cumulativeCost (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    M.cumCostLowerBound ≤ M.cumulativeCost ω := by
  rw [M.cumulativeCost_eq ω]
  linarith [M.translatedCumulativeCost_nonneg ω]

/-- Upper cost bound predicate $c \le \bar{d}$ and $c_N \le \bar{d}$
(Section II-B, line 303; Assumption 2, line 443; Section III-B2, line 552). -/
def ControlSystemModel.HasUpperCostBound (M : ControlSystemModel S A D) (dBar : ℝ) : Prop :=
  (∀ x u, M.stageCost x u ≤ dBar) ∧ (∀ x, M.terminalCost x ≤ dBar)

@[simp, grind =]
theorem ControlSystemModel.hasUpperCostBound_iff (M : ControlSystemModel S A D) (dBar : ℝ) :
    M.HasUpperCostBound dBar ↔
      (∀ x u, M.stageCost x u ≤ dBar) ∧ (∀ x, M.terminalCost x ≤ dBar) :=
  Iff.rfl

/-- Upper span bound $\bar{a} := (\bar{d} - \underline{d})(N + 1)$ for the translated cumulative
cost $Z'$ (Section III-B2, `root.tex` line 552). -/
def ControlSystemModel.cumCostSpan (M : ControlSystemModel S A D) (dBar : ℝ) : ℝ :=
  (dBar - M.costLowerBound) * ((M.horizon : ℝ) + 1)

@[simp, grind =]
theorem ControlSystemModel.cumCostSpan_def (M : ControlSystemModel S A D) (dBar : ℝ) :
    M.cumCostSpan dBar = (dBar - M.costLowerBound) * ((M.horizon : ℝ) + 1) :=
  rfl

/-- When the state space is non-empty and costs are bounded above by $\bar{d}$,
$\underline{d} \le \bar{d}$. -/
theorem ControlSystemModel.costLowerBound_le_of_hasUpperCostBound (M : ControlSystemModel S A D)
    [Nonempty S] {dBar : ℝ} (hM : M.HasUpperCostBound dBar) :
    M.costLowerBound ≤ dBar :=
  let ⟨x₀⟩ := ‹Nonempty S›
  (M.le_terminalCost x₀).trans (hM.2 x₀)

/-- When the state space is non-empty and costs are bounded above by $\bar{d}$,
$0 \le \bar{a} = (\bar{d} - \underline{d})(N + 1)$. -/
theorem ControlSystemModel.cumCostSpan_nonneg (M : ControlSystemModel S A D)
    [Nonempty S] {dBar : ℝ} (hM : M.HasUpperCostBound dBar) :
    0 ≤ M.cumCostSpan dBar := by
  rw [cumCostSpan_def]
  exact mul_nonneg (sub_nonneg.mpr (M.costLowerBound_le_of_hasUpperCostBound hM)) (by positivity)

/-- Under `M.HasUpperCostBound dBar`, the translated stage cost $c'$ is at most
$\bar{d} - \underline{d}$. -/
theorem ControlSystemModel.translatedStageCost_le (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (x : S) (u : A) :
    M.translatedStageCost x u ≤ dBar - M.costLowerBound :=
  sub_le_sub_right (hM.1 x u) M.costLowerBound

/-- Under `M.HasUpperCostBound dBar`, the translated terminal cost $c_N'$ is at most
$\bar{d} - \underline{d}$. -/
theorem ControlSystemModel.translatedTerminalCost_le (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (x : S) :
    M.translatedTerminalCost x ≤ dBar - M.costLowerBound :=
  sub_le_sub_right (hM.2 x) M.costLowerBound

/-- Under `M.HasUpperCostBound dBar`, every trajectory satisfies $Z'(\omega) \le \bar{a}$
(Section III-B2, `root.tex` line 552). -/
theorem ControlSystemModel.translatedCumulativeCost_le_cumCostSpan (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (ω : Trajectory S A M.horizon) :
    M.translatedCumulativeCost ω ≤ M.cumCostSpan dBar := by
  rw [translatedCumulativeCost_def, cumCostSpan_def]
  have h1 : M.translatedTerminalCost ω.2 ≤ dBar - M.costLowerBound :=
    M.translatedTerminalCost_le hM ω.2
  have h2 : ∑ t : Fin M.horizon, M.translatedStageCost (ω.1 t).1 (ω.1 t).2 ≤
      (M.horizon : ℝ) * (dBar - M.costLowerBound) := by
    calc ∑ t : Fin M.horizon, M.translatedStageCost (ω.1 t).1 (ω.1 t).2
        ≤ ∑ _t : Fin M.horizon, (dBar - M.costLowerBound) :=
          Finset.sum_le_sum fun t _ ↦ M.translatedStageCost_le hM (ω.1 t).1 (ω.1 t).2
      _ = (M.horizon : ℝ) * (dBar - M.costLowerBound) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

/-- Under `M.HasUpperCostBound dBar`, every trajectory satisfies
$Z(\omega) \le (N + 1)\bar{d}$. -/
theorem ControlSystemModel.cumulativeCost_le (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (ω : Trajectory S A M.horizon) :
    M.cumulativeCost ω ≤ ((M.horizon : ℝ) + 1) * dBar := by
  have h := M.translatedCumulativeCost_le_cumCostSpan hM ω
  rw [M.cumulativeCost_eq ω, cumCostLowerBound_def, cumCostSpan_def] at *
  linarith

/-- A deterministic Markov policy $\pi = (\mu_0, \mu_1, \dots)$ assigns a control action
$\mu_t(x) \in A$ to each time index $t \in \mathbb{N}$ and state $x \in S$
(Section II-B, `root.tex` line 284). -/
abbrev MarkovPolicy (S A : Type*) : Type _ :=
  ℕ → S → A

/-- A deterministic Markov policy $\pi \in \Pi'$ on horizon $N$ is Borel measurable if
$\mu_t : S \to A$ is measurable for every $t < N$ (Section II-B, `root.tex` line 284). -/
def IsMeasurableMarkovPolicy (N : ℕ) (π : MarkovPolicy S A) : Prop :=
  ∀ t < N, Measurable (π t)

@[simp, grind =]
theorem isMeasurableMarkovPolicy_iff (N : ℕ) (π : MarkovPolicy S A) :
    IsMeasurableMarkovPolicy N π ↔ ∀ t < N, Measurable (π t) :=
  Iff.rfl

instance instNonemptySubtypeIsMeasurableMarkovPolicy [Nonempty A] (N : ℕ) :
    Nonempty {π : MarkovPolicy S A // IsMeasurableMarkovPolicy N π} :=
  let ⟨u₀⟩ := ‹Nonempty A›
  ⟨⟨fun _ _ ↦ u₀, fun _ _ ↦ measurable_const⟩⟩

/-! ## Section III-A: Bellman Step Operator for Exponential Utility -/

/-- One-step Exponential Utility Bellman action-value operator
$c(x, u) + \frac{-2}{\theta} \log \int_D \exp(\frac{-\theta}{2} V(f(x, u, w))) \,
p(\mathrm{d}w \mid x, u)$
(Section III-A, Algorithm 1, `root.tex` lines 458–461). -/
noncomputable def ControlSystemModel.euStepOp (M : ControlSystemModel S A D) (θ : ℝ)
    (V : S → ℝ) (x : S) (u : A) : ℝ :=
  M.stageCost x u +
    (-2 / θ) * Real.log (∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w))
      ∂(M.disturbanceKernel (x, u)))

@[simp, grind =]
theorem ControlSystemModel.euStepOp_def (M : ControlSystemModel S A D) (θ : ℝ)
    (V : S → ℝ) (x : S) (u : A) :
    M.euStepOp θ V x u =
      M.stageCost x u +
        (-2 / θ) * Real.log (∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w))
          ∂(M.disturbanceKernel (x, u))) :=
  rfl

/-- One-step Exponential Utility Bellman action-value operator using the translated non-negative
stage cost $c'(x, u) = c(x, u) - \underline{d}$ (Section III-A, Remark 3, `root.tex` line 467). -/
noncomputable def ControlSystemModel.euStepOpTranslated (M : ControlSystemModel S A D) (θ : ℝ)
    (V : S → ℝ) (x : S) (u : A) : ℝ :=
  M.translatedStageCost x u +
    (-2 / θ) * Real.log (∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w))
      ∂(M.disturbanceKernel (x, u)))

@[simp, grind =]
theorem ControlSystemModel.euStepOpTranslated_def (M : ControlSystemModel S A D) (θ : ℝ)
    (V : S → ℝ) (x : S) (u : A) :
    M.euStepOpTranslated θ V x u =
      M.translatedStageCost x u +
        (-2 / θ) * Real.log (∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w))
          ∂(M.disturbanceKernel (x, u))) :=
  rfl

/-- Shifting from `euStepOpTranslated` to `euStepOp` adds the stage cost lower bound
$\underline{d}$. -/
theorem ControlSystemModel.euStepOp_eq_add_euStepOpTranslated (M : ControlSystemModel S A D)
    (θ : ℝ) (V : S → ℝ) (x : S) (u : A) :
    M.euStepOp θ V x u = M.costLowerBound + M.euStepOpTranslated θ V x u := by
  simp only [euStepOp_def, euStepOpTranslated_def, translatedStageCost_def]
  ring

/-- Measurability of $w \mapsto \exp(\frac{-\theta}{2} V(f(x, u, w)))$ for measurable $V$. -/
theorem ControlSystemModel.measurable_exp_comp_dynamics (M : ControlSystemModel S A D)
    (θ : ℝ) {V : S → ℝ} (hV : Measurable V) (x : S) (u : A) :
    Measurable (fun w : D ↦ Real.exp ((-θ / 2) * V (M.dynamics x u w))) :=
  Real.measurable_exp.comp
    (measurable_const.mul (hV.comp (M.measurable_dynamics_right x u)))

/-- Joint measurability of $((x, u), w) \mapsto \exp(\frac{-\theta}{2} V(f(x, u, w)))$ for
measurable $V$. -/
theorem ControlSystemModel.measurable_exp_comp_dynamics_prod (M : ControlSystemModel S A D)
    (θ : ℝ) {V : S → ℝ} (hV : Measurable V) :
    Measurable (fun q : (S × A) × D ↦
      Real.exp ((-θ / 2) * V (M.dynamics q.1.1 q.1.2 q.2))) :=
  Real.measurable_exp.comp (measurable_const.mul (hV.comp M.measurable_dynamics_prod))

/-- Measurability of the kernel integral
$(x, u) \mapsto \int_D \exp(\frac{-\theta}{2} V(f(x, u, w))) \, p(\mathrm{d}w \mid x, u)$
for measurable $V$. -/
theorem ControlSystemModel.measurable_integral_exp_comp_dynamics (M : ControlSystemModel S A D)
    (θ : ℝ) {V : S → ℝ} (hV : Measurable V) :
    Measurable (fun p : S × A ↦
      ∫ w, Real.exp ((-θ / 2) * V (M.dynamics p.1 p.2 w)) ∂(M.disturbanceKernel p)) :=
  (M.measurable_exp_comp_dynamics_prod θ
    hV).stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- The uncurried Bellman operator $(x, u) \mapsto \text{euStepOp}(M, \theta, V, x, u)$ is
Borel measurable whenever $V : S \to \mathbb{R}$ is Borel measurable. -/
theorem ControlSystemModel.measurable_uncurry_euStepOp (M : ControlSystemModel S A D)
    (θ : ℝ) {V : S → ℝ} (hV : Measurable V) :
    Measurable (Function.uncurry (M.euStepOp θ V)) :=
  M.measurable_stageCost.add
    (measurable_const.mul
      (Real.measurable_log.comp (M.measurable_integral_exp_comp_dynamics θ hV)))

/-- Composition of `euStepOp` with a measurable control selector $\mu : S \to A$ is measurable
whenever $V : S \to \mathbb{R}$ is measurable. -/
theorem ControlSystemModel.measurable_euStepOp_comp (M : ControlSystemModel S A D)
    (θ : ℝ) {V : S → ℝ} (hV : Measurable V) {μ : S → A} (hμ : Measurable μ) :
    Measurable (fun x : S ↦ M.euStepOp θ V x (μ x)) :=
  (M.measurable_uncurry_euStepOp θ hV).comp (measurable_id.prodMk hμ)

/-- If $V : S \to \mathbb{R}$ is measurable and bounded on $[a, b]$ and $\theta < 0$, then
$w \mapsto \exp(\frac{-\theta}{2} V(f(x, u, w)))$ is integrable with respect to
$p(\cdot \mid x, u)$. -/
theorem ControlSystemModel.integrable_exp_comp_dynamics (M : ControlSystemModel S A D)
    {θ a b : ℝ} (hθ : θ < 0) {V : S → ℝ} (hV : Measurable V)
    (hV_low : ∀ y, a ≤ V y) (hV_high : ∀ y, V y ≤ b) (x : S) (u : A) :
    Integrable (fun w : D ↦ Real.exp ((-θ / 2) * V (M.dynamics x u w)))
      (M.disturbanceKernel (x, u)) := by
  refine Integrable.of_mem_Icc (Real.exp ((-θ / 2) * a)) (Real.exp ((-θ / 2) * b))
    (M.measurable_exp_comp_dynamics θ hV x u).aemeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  have hθ_pos : 0 ≤ -θ / 2 := by linarith
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hV_low _) hθ_pos),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hV_high _) hθ_pos)⟩

/-- Lower bound on the exponential integral for bounded measurable $V$ and $\theta < 0$. -/
theorem ControlSystemModel.exp_le_integral_exp_comp_dynamics (M : ControlSystemModel S A D)
    {θ a b : ℝ} (hθ : θ < 0) {V : S → ℝ} (hV : Measurable V)
    (hV_low : ∀ y, a ≤ V y) (hV_high : ∀ y, V y ≤ b) (x : S) (u : A) :
    Real.exp ((-θ / 2) * a) ≤
      ∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w)) ∂(M.disturbanceKernel (x, u)) := by
  have hθ_pos : 0 ≤ -θ / 2 := by linarith
  calc Real.exp ((-θ / 2) * a)
      = ∫ _w : D, Real.exp ((-θ / 2) * a) ∂(M.disturbanceKernel (x, u)) := by
        simp [integral_const]
    _ ≤ ∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w)) ∂(M.disturbanceKernel (x, u)) := by
        refine integral_mono (integrable_const _)
          (M.integrable_exp_comp_dynamics hθ hV hV_low hV_high x u) fun w ↦ ?_
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hV_low _) hθ_pos)

/-- Strict positivity of the exponential integral for bounded measurable $V$ and $\theta < 0$. -/
theorem ControlSystemModel.integral_exp_comp_dynamics_pos (M : ControlSystemModel S A D)
    {θ a b : ℝ} (hθ : θ < 0) {V : S → ℝ} (hV : Measurable V)
    (hV_low : ∀ y, a ≤ V y) (hV_high : ∀ y, V y ≤ b) (x : S) (u : A) :
    0 < ∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w)) ∂(M.disturbanceKernel (x, u)) :=
  (Real.exp_pos _).trans_le (M.exp_le_integral_exp_comp_dynamics hθ hV hV_low hV_high x u)

/-- Upper bound on the exponential integral for bounded measurable $V$ and $\theta < 0$. -/
theorem ControlSystemModel.integral_exp_comp_dynamics_le_exp (M : ControlSystemModel S A D)
    {θ a b : ℝ} (hθ : θ < 0) {V : S → ℝ} (hV : Measurable V)
    (hV_low : ∀ y, a ≤ V y) (hV_high : ∀ y, V y ≤ b) (x : S) (u : A) :
    ∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w)) ∂(M.disturbanceKernel (x, u)) ≤
      Real.exp ((-θ / 2) * b) := by
  have hθ_pos : 0 ≤ -θ / 2 := by linarith
  calc ∫ w, Real.exp ((-θ / 2) * V (M.dynamics x u w)) ∂(M.disturbanceKernel (x, u))
      ≤ ∫ _w : D, Real.exp ((-θ / 2) * b) ∂(M.disturbanceKernel (x, u)) := by
        refine integral_mono (M.integrable_exp_comp_dynamics hθ hV hV_low hV_high x u)
          (integrable_const _) fun w ↦ ?_
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hV_high _) hθ_pos)
    _ = Real.exp ((-θ / 2) * b) := by simp [integral_const]

/-- Monotonicity of `euStepOp` with respect to bounded measurable value functions when
$\theta < 0$. -/
theorem ControlSystemModel.euStepOp_mono (M : ControlSystemModel S A D)
    {θ a₁ b₁ a₂ b₂ : ℝ} (hθ : θ < 0) {V₁ V₂ : S → ℝ}
    (hV₁ : Measurable V₁) (hV₁_low : ∀ y, a₁ ≤ V₁ y) (hV₁_high : ∀ y, V₁ y ≤ b₁)
    (hV₂ : Measurable V₂) (hV₂_low : ∀ y, a₂ ≤ V₂ y) (hV₂_high : ∀ y, V₂ y ≤ b₂)
    (hV : ∀ y, V₁ y ≤ V₂ y) (x : S) (u : A) :
    M.euStepOp θ V₁ x u ≤ M.euStepOp θ V₂ x u := by
  simp only [euStepOp_def]
  have hθ_pos : 0 ≤ -θ / 2 := by linarith
  have hθ_inv_pos : 0 ≤ -2 / θ := div_nonneg_of_nonpos (by norm_num) (le_of_lt hθ)
  have h_int_le :
      ∫ w, Real.exp ((-θ / 2) * V₁ (M.dynamics x u w)) ∂(M.disturbanceKernel (x, u)) ≤
      ∫ w, Real.exp ((-θ / 2) * V₂ (M.dynamics x u w)) ∂(M.disturbanceKernel (x, u)) := by
    refine integral_mono (M.integrable_exp_comp_dynamics hθ hV₁ hV₁_low hV₁_high x u)
      (M.integrable_exp_comp_dynamics hθ hV₂ hV₂_low hV₂_high x u) fun w ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hV _) hθ_pos)
  have h_pos := M.integral_exp_comp_dynamics_pos hθ hV₁ hV₁_low hV₁_high x u
  have h_mul := mul_le_mul_of_nonneg_left (Real.log_le_log h_pos h_int_le) hθ_inv_pos
  linarith

/-- Lower bound on `euStepOp` when $V \ge a$ is bounded and measurable and $\theta < 0$. -/
theorem ControlSystemModel.stageCost_add_le_euStepOp (M : ControlSystemModel S A D)
    {θ a b : ℝ} (hθ : θ < 0) {V : S → ℝ} (hV : Measurable V)
    (hV_low : ∀ y, a ≤ V y) (hV_high : ∀ y, V y ≤ b) (x : S) (u : A) :
    M.stageCost x u + a ≤ M.euStepOp θ V x u := by
  simp only [euStepOp_def]
  have hθ_ne : θ ≠ 0 := ne_of_lt hθ
  have hθ_inv_pos : 0 ≤ -2 / θ := div_nonneg_of_nonpos (by norm_num) (le_of_lt hθ)
  have h_le := M.exp_le_integral_exp_comp_dynamics hθ hV hV_low hV_high x u
  have h_log := Real.log_le_log (Real.exp_pos _) h_le
  rw [Real.log_exp] at h_log
  have h_mul := mul_le_mul_of_nonneg_left h_log hθ_inv_pos
  have h_cancel : (-2 / θ) * ((-θ / 2) * a) = a := by field_simp [hθ_ne]
  rw [h_cancel] at h_mul
  linarith

/-- Upper bound on `euStepOp` when $V \le b$ is bounded and measurable and $\theta < 0$. -/
theorem ControlSystemModel.euStepOp_le_stageCost_add (M : ControlSystemModel S A D)
    {θ a b : ℝ} (hθ : θ < 0) {V : S → ℝ} (hV : Measurable V)
    (hV_low : ∀ y, a ≤ V y) (hV_high : ∀ y, V y ≤ b) (x : S) (u : A) :
    M.euStepOp θ V x u ≤ M.stageCost x u + b := by
  simp only [euStepOp_def]
  have hθ_ne : θ ≠ 0 := ne_of_lt hθ
  have hθ_inv_pos : 0 ≤ -2 / θ := div_nonneg_of_nonpos (by norm_num) (le_of_lt hθ)
  have h_pos := M.integral_exp_comp_dynamics_pos hθ hV hV_low hV_high x u
  have h_le := M.integral_exp_comp_dynamics_le_exp hθ hV hV_low hV_high x u
  have h_log := Real.log_le_log h_pos h_le
  rw [Real.log_exp] at h_log
  have h_mul := mul_le_mul_of_nonneg_left h_log hθ_inv_pos
  have h_cancel : (-2 / θ) * ((-θ / 2) * b) = b := by field_simp [hθ_ne]
  rw [h_cancel] at h_mul
  linarith

/-- Translation equivariance of `euStepOp`: adding a constant $c$ to a bounded measurable value
function $V$ shifts `euStepOp` by $c$. -/
theorem ControlSystemModel.euStepOp_add_const (M : ControlSystemModel S A D)
    {θ a b : ℝ} (hθ : θ < 0) (c : ℝ) {V : S → ℝ} (hV : Measurable V)
    (hV_low : ∀ y, a ≤ V y) (hV_high : ∀ y, V y ≤ b) (x : S) (u : A) :
    M.euStepOp θ (fun y ↦ c + V y) x u = c + M.euStepOp θ V x u := by
  simp only [euStepOp_def]
  have hθ_ne : θ ≠ 0 := ne_of_lt hθ
  have h_exp : (fun w : D ↦ Real.exp ((-θ / 2) * (c + V (M.dynamics x u w)))) =
      fun w : D ↦ Real.exp ((-θ / 2) * c) * Real.exp ((-θ / 2) * V (M.dynamics x u w)) := by
    ext w
    rw [mul_add, Real.exp_add]
  rw [h_exp, integral_const_mul]
  have h_pos := M.integral_exp_comp_dynamics_pos hθ hV hV_low hV_high x u
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt h_pos), Real.log_exp]
  field_simp [hθ_ne]
  ring

/-! ## Section III-A: Algorithm 1 (Dynamic Programming for Exponential Utility) -/

/-- Backward dynamic programming iterates for Exponential Utility indexed by remaining steps
$k = N - t$ from the terminal time $N$ (Section III-A, Algorithm 1, `root.tex` lines 456–462). -/
noncomputable def ControlSystemModel.euDPFromEnd (M : ControlSystemModel S A D) (θ : ℝ) :
    ℕ → S → ℝ
  | 0, x => M.terminalCost x
  | k + 1, x => ⨅ u : A, M.euStepOp θ (M.euDPFromEnd θ k) x u

@[simp, grind =]
theorem ControlSystemModel.euDPFromEnd_zero (M : ControlSystemModel S A D) (θ : ℝ) (x : S) :
    M.euDPFromEnd θ 0 x = M.terminalCost x :=
  rfl

@[simp, grind =]
theorem ControlSystemModel.euDPFromEnd_succ (M : ControlSystemModel S A D) (θ : ℝ)
    (k : ℕ) (x : S) :
    M.euDPFromEnd θ (k + 1) x = ⨅ u : A, M.euStepOp θ (M.euDPFromEnd θ k) x u :=
  rfl

/-- Dynamic programming value function $V_t^\theta(x)$ at time $t$
(Section III-A, Algorithm 1, `root.tex` line 457). -/
noncomputable def ControlSystemModel.euDPValue (M : ControlSystemModel S A D) (θ : ℝ)
    (t : ℕ) (x : S) : ℝ :=
  M.euDPFromEnd θ (M.horizon - t) x

@[simp, grind =]
theorem ControlSystemModel.euDPValue_def (M : ControlSystemModel S A D) (θ : ℝ)
    (t : ℕ) (x : S) :
    M.euDPValue θ t x = M.euDPFromEnd θ (M.horizon - t) x :=
  rfl

/-- Dynamic programming action-value function $v_{t+1}^\theta(x, u)$ at time $t$
(Section III-A, Algorithm 1, `root.tex` lines 458–461). -/
noncomputable def ControlSystemModel.euDPActionValue (M : ControlSystemModel S A D) (θ : ℝ)
    (t : ℕ) (x : S) (u : A) : ℝ :=
  M.euStepOp θ (M.euDPValue θ (t + 1)) x u

@[simp, grind =]
theorem ControlSystemModel.euDPActionValue_def (M : ControlSystemModel S A D) (θ : ℝ)
    (t : ℕ) (x : S) (u : A) :
    M.euDPActionValue θ t x u = M.euStepOp θ (M.euDPValue θ (t + 1)) x u :=
  rfl

/-- Terminal boundary condition $V_N^\theta(x) = c_N(x)$ in Algorithm 1
(Section III-A, `root.tex` line 457). -/
@[grind =]
theorem ControlSystemModel.euDPValue_horizon (M : ControlSystemModel S A D) (θ : ℝ) (x : S) :
    M.euDPValue θ M.horizon x = M.terminalCost x := by
  simp [euDPValue_def]

/-- Explicit integral formula for the action-value function $v_{t+1}^\theta(x, u)$ in Algorithm 1
(Section III-A, `root.tex` lines 458–461). -/
theorem ControlSystemModel.euDPActionValue_apply (M : ControlSystemModel S A D) (θ : ℝ)
    (t : ℕ) (x : S) (u : A) :
    M.euDPActionValue θ t x u =
      M.stageCost x u +
        (-2 / θ) * Real.log (∫ w, Real.exp ((-θ / 2) * M.euDPValue θ (t + 1) (M.dynamics x u w))
          ∂(M.disturbanceKernel (x, u))) :=
  rfl

/-- Backward Bellman recursion $V_t^\theta(x) = \inf_{u \in A} v_{t+1}^\theta(x, u)$ for $t < N$
in Algorithm 1 (Section III-A, `root.tex` line 457). -/
theorem ControlSystemModel.euDPValue_of_lt (M : ControlSystemModel S A D) (θ : ℝ)
    {t : ℕ} (ht : t < M.horizon) (x : S) :
    M.euDPValue θ t x = ⨅ u : A, M.euDPActionValue θ t x u := by
  have h_sub : M.horizon - t = (M.horizon - (t + 1)) + 1 := by omega
  rw [euDPValue_def, h_sub, euDPFromEnd_succ]
  rfl

/-! ## Section II-C & Section III-A: Policy Evaluation and Exponential Moment Recursion -/

/-- Backward recursion for the Exponential Utility value of a deterministic Markov policy $\pi$,
indexed by remaining steps $k = N - t$. -/
noncomputable def ControlSystemModel.policyEUFromEnd (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) : ℕ → S → ℝ
  | 0, x => M.terminalCost x
  | k + 1, x => M.euStepOp θ (M.policyEUFromEnd θ π k) x (π (M.horizon - (k + 1)) x)

@[simp, grind =]
theorem ControlSystemModel.policyEUFromEnd_zero (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (x : S) :
    M.policyEUFromEnd θ π 0 x = M.terminalCost x :=
  rfl

@[simp, grind =]
theorem ControlSystemModel.policyEUFromEnd_succ (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (k : ℕ) (x : S) :
    M.policyEUFromEnd θ π (k + 1) x =
      M.euStepOp θ (M.policyEUFromEnd θ π k) x (π (M.horizon - (k + 1)) x) :=
  rfl

/-- Time-$t$ Exponential Utility value function of a deterministic Markov policy $\pi$. -/
noncomputable def ControlSystemModel.policyEUValue (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (t : ℕ) (x : S) : ℝ :=
  M.policyEUFromEnd θ π (M.horizon - t) x

@[simp, grind =]
theorem ControlSystemModel.policyEUValue_def (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (t : ℕ) (x : S) :
    M.policyEUValue θ π t x = M.policyEUFromEnd θ π (M.horizon - t) x :=
  rfl

@[grind =]
theorem ControlSystemModel.policyEUValue_horizon (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (x : S) :
    M.policyEUValue θ π M.horizon x = M.terminalCost x := by
  simp [policyEUValue_def]

/-- Policy evaluation recursion at time $t < N$ under policy $\pi$. -/
theorem ControlSystemModel.policyEUValue_of_lt (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) {t : ℕ} (ht : t < M.horizon) (x : S) :
    M.policyEUValue θ π t x = M.euStepOp θ (M.policyEUValue θ π (t + 1)) x (π t x) := by
  have h_sub : M.horizon - t = (M.horizon - (t + 1)) + 1 := by omega
  have h_idx : M.horizon - ((M.horizon - (t + 1)) + 1) = t := by omega
  rw [policyEUValue_def, h_sub, policyEUFromEnd_succ, h_idx]
  rfl

/-- Exponential Utility $\rho_{\theta, x}^\pi(Z)$ of cumulative cost $Z$ under policy $\pi \in \Pi'$
from initial state $x \in S$ (Section II-C, eq. (3), `root.tex` line 315). -/
noncomputable def ControlSystemModel.policyEU (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (x : S) : ℝ :=
  M.policyEUValue θ π 0 x

@[simp, grind =]
theorem ControlSystemModel.policyEU_def (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (x : S) :
    M.policyEU θ π x = M.policyEUValue θ π 0 x :=
  rfl

theorem ControlSystemModel.policyEU_eq_policyEUFromEnd (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) (x : S) :
    M.policyEU θ π x = M.policyEUFromEnd θ π M.horizon x := by
  simp [policyEU_def, policyEUValue_def]

/-- For any measurable Markov policy $\pi \in \Pi'$, the backward policy evaluation iterates
`policyEUFromEnd` are Borel measurable at every step $k \le N$. -/
theorem ControlSystemModel.measurable_policyEUFromEnd (M : ControlSystemModel S A D) (θ : ℝ)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ}, k ≤ M.horizon → Measurable (M.policyEUFromEnd θ π k)
  | 0, _ => M.measurable_terminalCost
  | k + 1, hk => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have ht_lt : M.horizon - (k + 1) < M.horizon := by omega
    exact M.measurable_euStepOp_comp θ (M.measurable_policyEUFromEnd θ hπ hk_le)
      (hπ (M.horizon - (k + 1)) ht_lt)

/-- Upper and lower bounds on `policyEUFromEnd` after $k \le N$ remaining steps:
$(k + 1)\underline{d} \le \text{policyEUFromEnd}(M, \theta, \pi, k, x) \le (k + 1)\bar{d}$. -/
theorem ControlSystemModel.policyEUFromEnd_bounds (M : ControlSystemModel S A D)
    {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ}, k ≤ M.horizon → ∀ x : S,
      ((k : ℝ) + 1) * M.costLowerBound ≤ M.policyEUFromEnd θ π k x ∧
        M.policyEUFromEnd θ π k x ≤ ((k : ℝ) + 1) * dBar
  | 0, _, x => by
    simp only [CharP.cast_eq_zero, zero_add, one_mul, policyEUFromEnd_zero]
    exact ⟨M.le_terminalCost x, hM.2 x⟩
  | k + 1, hk, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have h_meas := M.measurable_policyEUFromEnd θ hπ hk_le
    have h_ih := fun y ↦ M.policyEUFromEnd_bounds hθ hM hπ hk_le y
    have h_low_step := M.stageCost_add_le_euStepOp hθ h_meas
      (fun y ↦ (h_ih y).1) (fun y ↦ (h_ih y).2) x (π (M.horizon - (k + 1)) x)
    have h_high_step := M.euStepOp_le_stageCost_add hθ h_meas
      (fun y ↦ (h_ih y).1) (fun y ↦ (h_ih y).2) x (π (M.horizon - (k + 1)) x)
    have h_c_low := M.le_stageCost x (π (M.horizon - (k + 1)) x)
    have h_c_high := hM.1 x (π (M.horizon - (k + 1)) x)
    rw [policyEUFromEnd_succ]
    push_cast
    constructor <;> linarith

/-- The Exponential Utility $\rho_{\theta, x}^\pi(Z)$ of any measurable policy $\pi \in \Pi'$ is
bounded below by $\underline{b} = (N + 1)\underline{d}$
(Section III, Problem 1 & Remark 1, `root.tex` lines 418, 433). -/
theorem ControlSystemModel.cumCostLowerBound_le_policyEU (M : ControlSystemModel S A D)
    {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    M.cumCostLowerBound ≤ M.policyEU θ π x := by
  rw [policyEU_eq_policyEUFromEnd, cumCostLowerBound_def]
  exact (M.policyEUFromEnd_bounds hθ hM hπ le_rfl x).1

/-- The Exponential Utility $\rho_{\theta, x}^\pi(Z)$ of any measurable policy $\pi \in \Pi'$ is
bounded above by $(N + 1)\bar{d}$ under `M.HasUpperCostBound dBar`
(Section III, Remark 1, `root.tex` line 433). -/
theorem ControlSystemModel.policyEU_le (M : ControlSystemModel S A D)
    {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    M.policyEU θ π x ≤ ((M.horizon : ℝ) + 1) * dBar := by
  rw [policyEU_eq_policyEUFromEnd]
  exact (M.policyEUFromEnd_bounds hθ hM hπ le_rfl x).2

/-- Backward recursion for the exponential moment $E_x^\pi[\exp(\frac{-\theta}{2} Z)]$ of
cumulative cost under policy $\pi$, indexed by remaining steps $k = N - t$
(Section II-C, eq. (3), `root.tex` line 315). -/
noncomputable def ControlSystemModel.policyExpMomentFromEnd (M : ControlSystemModel S A D)
    (θ : ℝ) (π : MarkovPolicy S A) : ℕ → S → ℝ
  | 0, x => Real.exp ((-θ / 2) * M.terminalCost x)
  | k + 1, x =>
    let u := π (M.horizon - (k + 1)) x
    Real.exp ((-θ / 2) * M.stageCost x u) *
      ∫ w, M.policyExpMomentFromEnd θ π k (M.dynamics x u w) ∂(M.disturbanceKernel (x, u))

@[simp, grind =]
theorem ControlSystemModel.policyExpMomentFromEnd_zero (M : ControlSystemModel S A D)
    (θ : ℝ) (π : MarkovPolicy S A) (x : S) :
    M.policyExpMomentFromEnd θ π 0 x = Real.exp ((-θ / 2) * M.terminalCost x) :=
  rfl

@[simp, grind =]
theorem ControlSystemModel.policyExpMomentFromEnd_succ (M : ControlSystemModel S A D)
    (θ : ℝ) (π : MarkovPolicy S A) (k : ℕ) (x : S) :
    M.policyExpMomentFromEnd θ π (k + 1) x =
      Real.exp ((-θ / 2) * M.stageCost x (π (M.horizon - (k + 1)) x)) *
        ∫ w, M.policyExpMomentFromEnd θ π k
          (M.dynamics x (π (M.horizon - (k + 1)) x) w)
          ∂(M.disturbanceKernel (x, π (M.horizon - (k + 1)) x)) :=
  rfl

/-- Time-$t$ exponential moment $E_{x, t}^\pi[\exp(\frac{-\theta}{2} Z_{t:N})]$ under policy
$\pi$. -/
noncomputable def ControlSystemModel.policyExpMoment (M : ControlSystemModel S A D)
    (θ : ℝ) (π : MarkovPolicy S A) (t : ℕ) (x : S) : ℝ :=
  M.policyExpMomentFromEnd θ π (M.horizon - t) x

@[simp, grind =]
theorem ControlSystemModel.policyExpMoment_def (M : ControlSystemModel S A D)
    (θ : ℝ) (π : MarkovPolicy S A) (t : ℕ) (x : S) :
    M.policyExpMoment θ π t x = M.policyExpMomentFromEnd θ π (M.horizon - t) x :=
  rfl

/-- Exact tower-property relationship between the exponential moment recursion
`policyExpMomentFromEnd` and the Exponential Utility recursion `policyEUFromEnd`:
$\text{policyExpMomentFromEnd}(M, \theta, \pi, k, x) =
\exp(\frac{-\theta}{2} \text{policyEUFromEnd}(M, \theta, \pi, k, x))$. -/
theorem ControlSystemModel.policyExpMomentFromEnd_eq_exp_policyEUFromEnd
    (M : ControlSystemModel S A D) {θ dBar : ℝ} (hθ : θ < 0)
    (hM : M.HasUpperCostBound dBar) {π : MarkovPolicy S A}
    (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ}, k ≤ M.horizon → ∀ x : S,
      M.policyExpMomentFromEnd θ π k x =
        Real.exp ((-θ / 2) * M.policyEUFromEnd θ π k x)
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have h_ih := M.policyExpMomentFromEnd_eq_exp_policyEUFromEnd hθ hM hπ hk_le
    have h_meas := M.measurable_policyEUFromEnd θ hπ hk_le
    have h_bnds := M.policyEUFromEnd_bounds hθ hM hπ hk_le
    have hθ_ne : θ ≠ 0 := ne_of_lt hθ
    let u := π (M.horizon - (k + 1)) x
    have h_pos := M.integral_exp_comp_dynamics_pos hθ h_meas
      (fun y ↦ (h_bnds y).1) (fun y ↦ (h_bnds y).2) x u
    rw [policyExpMomentFromEnd_succ, policyEUFromEnd_succ, euStepOp_def]
    have h_int_eq :
        (∫ w, M.policyExpMomentFromEnd θ π k (M.dynamics x u w)
          ∂(M.disturbanceKernel (x, u))) =
        ∫ w, Real.exp ((-θ / 2) * M.policyEUFromEnd θ π k (M.dynamics x u w))
          ∂(M.disturbanceKernel (x, u)) := by
      congr 1
      ext w
      exact h_ih (M.dynamics x u w)
    rw [h_int_eq]
    set I := ∫ w, Real.exp ((-θ / 2) * M.policyEUFromEnd θ π k (M.dynamics x u w))
      ∂(M.disturbanceKernel (x, u))
    have h_alg : (-θ / 2) * (M.stageCost x u + (-2 / θ) * Real.log I) =
        (-θ / 2) * M.stageCost x u + Real.log I := by
      field_simp [hθ_ne]
      ring
    rw [h_alg, Real.exp_add, Real.exp_log h_pos]

/-- Exponential Utility representation $\text{policyEUFromEnd}(M, \theta, \pi, k, x) =
\frac{-2}{\theta} \log \text{policyExpMomentFromEnd}(M, \theta, \pi, k, x)$
(Section II-C, eq. (3), `root.tex` line 315). -/
theorem ControlSystemModel.policyEUFromEnd_eq_log_policyExpMomentFromEnd
    (M : ControlSystemModel S A D) {θ dBar : ℝ} (hθ : θ < 0)
    (hM : M.HasUpperCostBound dBar) {π : MarkovPolicy S A}
    (hπ : IsMeasurableMarkovPolicy M.horizon π) {k : ℕ} (hk : k ≤ M.horizon) (x : S) :
    M.policyEUFromEnd θ π k x =
      (-2 / θ) * Real.log (M.policyExpMomentFromEnd θ π k x) := by
  have hθ_ne : θ ≠ 0 := ne_of_lt hθ
  rw [M.policyExpMomentFromEnd_eq_exp_policyEUFromEnd hθ hM hπ hk x, Real.log_exp]
  field_simp [hθ_ne]

/-- At $t = 0$, the recursively evaluated policy Exponential Utility equals
$\rho_{\theta, x}^\pi(Z) = \frac{-2}{\theta} \log E_x^\pi[\exp(\frac{-\theta}{2} Z)]$
(Section II-C, eq. (3), `root.tex` line 315). -/
theorem ControlSystemModel.policyEU_eq_log_policyExpMoment
    (M : ControlSystemModel S A D) {θ dBar : ℝ} (hθ : θ < 0)
    (hM : M.HasUpperCostBound dBar) {π : MarkovPolicy S A}
    (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    M.policyEU θ π x = (-2 / θ) * Real.log (M.policyExpMoment θ π 0 x) := by
  simp only [policyEU_def, policyEUValue_def, policyExpMoment_def, Nat.sub_zero]
  exact M.policyEUFromEnd_eq_log_policyExpMomentFromEnd hθ hM hπ le_rfl x

/-! ## Section III-A: Problem 1, DP Bounds, Comparison, and Optimal Selector Verification -/

/-- Optimal Exponential Utility value function
$V_\theta^*(x) := \inf_{\pi \in \Pi'} \rho_{\theta, x}^\pi(Z)$
(Section III, Problem 1, `root.tex` line 413). -/
noncomputable def ControlSystemModel.optimalEUValue (M : ControlSystemModel S A D)
    (θ : ℝ) (x : S) : ℝ :=
  ⨅ π : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π}, M.policyEU θ π.1 x

@[simp, grind =]
theorem ControlSystemModel.optimalEUValue_def (M : ControlSystemModel S A D)
    (θ : ℝ) (x : S) :
    M.optimalEUValue θ x =
      ⨅ π : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
        M.policyEU θ π.1 x :=
  rfl

/-- A policy $\pi_\theta^* \in \Pi'$ is optimal for $V_\theta^*$ if $\pi_\theta^*$ is a Borel
measurable Markov policy and $V_\theta^*(x) = \rho_{\theta, x}^{\pi_\theta^*}(Z)$ for all $x \in S$
(Section III, Problem 1, `root.tex` lines 413–415). -/
def ControlSystemModel.IsOptimalForEU (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) : Prop :=
  IsMeasurableMarkovPolicy M.horizon π ∧ ∀ x : S, M.optimalEUValue θ x = M.policyEU θ π x

@[simp, grind =]
theorem ControlSystemModel.isOptimalForEU_iff (M : ControlSystemModel S A D) (θ : ℝ)
    (π : MarkovPolicy S A) :
    M.IsOptimalForEU θ π ↔
      IsMeasurableMarkovPolicy M.horizon π ∧ ∀ x : S, M.optimalEUValue θ x = M.policyEU θ π x :=
  Iff.rfl

/-- For any measurable Markov policy $\pi \in \Pi'$, $V_\theta^*(x) \le \rho_{\theta, x}^\pi(Z)$. -/
theorem ControlSystemModel.optimalEUValue_le_policyEU (M : ControlSystemModel S A D)
    {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    M.optimalEUValue θ x ≤ M.policyEU θ π x := by
  rw [optimalEUValue_def]
  have h_bdd : BddBelow (Set.range fun p :
      {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π} ↦
      M.policyEU θ p.1 x) := by
    refine ⟨M.cumCostLowerBound, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact M.cumCostLowerBound_le_policyEU hθ hM p.2 x
  exact ciInf_le h_bdd ⟨π, hπ⟩

/-- Finiteness / lower bound of the optimal Exponential Utility value function:
$\underline{b} \le V_\theta^*(x)$ (Section III, Problem 1 & Remark 1, `root.tex` lines 418, 433). -/
theorem ControlSystemModel.cumCostLowerBound_le_optimalEUValue (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.cumCostLowerBound ≤ M.optimalEUValue θ x :=
  le_ciInf fun p ↦ M.cumCostLowerBound_le_policyEU hθ hM p.2 x

/-- Finiteness / upper bound of the optimal Exponential Utility value function:
$V_\theta^*(x) \le (N + 1)\bar{d}$ (Section III, Remark 1, `root.tex` line 433). -/
theorem ControlSystemModel.optimalEUValue_le (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.optimalEUValue θ x ≤ ((M.horizon : ℝ) + 1) * dBar := by
  let ⟨p₀⟩ := (inferInstance :
    Nonempty {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π})
  exact (M.optimalEUValue_le_policyEU hθ hM p₀.2 x).trans (M.policyEU_le hθ hM p₀.2 x)

/-- Upper and lower bounds on the DP iterates `euDPFromEnd` after $k$ remaining steps:
$(k + 1)\underline{d} \le \text{euDPFromEnd}(M, \theta, k, x) \le (k + 1)\bar{d}$
(Section III-A, `root.tex` line 464). -/
theorem ControlSystemModel.euDPFromEnd_bounds (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar) :
    ∀ (k : ℕ), (∀ j < k, Measurable (M.euDPFromEnd θ j)) → ∀ x : S,
      ((k : ℝ) + 1) * M.costLowerBound ≤ M.euDPFromEnd θ k x ∧
        M.euDPFromEnd θ k x ≤ ((k : ℝ) + 1) * dBar
  | 0, _, x => by
    simp only [CharP.cast_eq_zero, zero_add, one_mul, euDPFromEnd_zero]
    exact ⟨M.le_terminalCost x, hM.2 x⟩
  | k + 1, hMeas, x => by
    have h_ih := M.euDPFromEnd_bounds hθ hM k (fun j hj ↦ hMeas j (Nat.lt_succ_of_lt hj))
    have h_meas_k : Measurable (M.euDPFromEnd θ k) := hMeas k (Nat.lt_succ_self k)
    have h_u_low : ∀ u : A, (((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound ≤
        M.euStepOp θ (M.euDPFromEnd θ k) x u := by
      intro u
      have h1 := M.stageCost_add_le_euStepOp hθ h_meas_k
        (fun y ↦ (h_ih y).1) (fun y ↦ (h_ih y).2) x u
      have h2 := M.le_stageCost x u
      push_cast
      linarith
    have h_u_high : ∀ u : A, M.euStepOp θ (M.euDPFromEnd θ k) x u ≤
        (((k + 1 : ℕ) : ℝ) + 1) * dBar := by
      intro u
      have h1 := M.euStepOp_le_stageCost_add hθ h_meas_k
        (fun y ↦ (h_ih y).1) (fun y ↦ (h_ih y).2) x u
      have h2 := hM.1 x u
      push_cast
      linarith
    rw [euDPFromEnd_succ]
    refine ⟨le_ciInf h_u_low, ?_⟩
    let ⟨u₀⟩ := ‹Nonempty A›
    have h_bdd : BddBelow (Set.range (M.euStepOp θ (M.euDPFromEnd θ k) x)) := by
      refine ⟨(((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact h_u_low u
    exact (ciInf_le h_bdd u₀).trans (h_u_high u₀)

/-- Lower bound $\underline{b} \le V_0^\theta(x)$ on the time-$0$ DP value function. -/
theorem ControlSystemModel.cumCostLowerBound_le_euDPValue_zero (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    (hMeas : ∀ j < M.horizon, Measurable (M.euDPFromEnd θ j)) (x : S) :
    M.cumCostLowerBound ≤ M.euDPValue θ 0 x := by
  simp only [euDPValue_def, Nat.sub_zero, cumCostLowerBound_def]
  exact (M.euDPFromEnd_bounds hθ hM M.horizon hMeas x).1

/-- Upper bound $V_0^\theta(x) \le (N + 1)\bar{d}$ on the time-$0$ DP value function. -/
theorem ControlSystemModel.euDPValue_zero_le (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    (hMeas : ∀ j < M.horizon, Measurable (M.euDPFromEnd θ j)) (x : S) :
    M.euDPValue θ 0 x ≤ ((M.horizon : ℝ) + 1) * dBar := by
  simp only [euDPValue_def, Nat.sub_zero]
  exact (M.euDPFromEnd_bounds hθ hM M.horizon hMeas x).2

/-- Dynamic programming lower-bound comparison: for every measurable policy $\pi \in \Pi'$ and
remaining step count $k \le N$, $\text{euDPFromEnd}(M, \theta, k, x) \le
\text{policyEUFromEnd}(M, \theta, \pi, k, x)$. -/
theorem ControlSystemModel.euDPFromEnd_le_policyEUFromEnd (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ}, k ≤ M.horizon → (∀ j < k, Measurable (M.euDPFromEnd θ j)) → ∀ x : S,
      M.euDPFromEnd θ k x ≤ M.policyEUFromEnd θ π k x
  | 0, _, _, _ => le_rfl
  | k + 1, hk, hMeas, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have hMeas_k : ∀ j < k, Measurable (M.euDPFromEnd θ j) :=
      fun j hj ↦ hMeas j (Nat.lt_succ_of_lt hj)
    have h_ih := M.euDPFromEnd_le_policyEUFromEnd hθ hM hπ hk_le hMeas_k
    have h_dp_meas : Measurable (M.euDPFromEnd θ k) := hMeas k (Nat.lt_succ_self k)
    have h_dp_bnds := M.euDPFromEnd_bounds hθ hM k hMeas_k
    have h_pi_meas := M.measurable_policyEUFromEnd θ hπ hk_le
    have h_pi_bnds := M.policyEUFromEnd_bounds hθ hM hπ hk_le
    rw [euDPFromEnd_succ, policyEUFromEnd_succ]
    have h_bdd : BddBelow (Set.range (M.euStepOp θ (M.euDPFromEnd θ k) x)) := by
      refine ⟨(((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound, ?_⟩
      rintro _ ⟨u, rfl⟩
      have h1 := M.stageCost_add_le_euStepOp hθ h_dp_meas
        (fun y ↦ (h_dp_bnds y).1) (fun y ↦ (h_dp_bnds y).2) x u
      have h2 := M.le_stageCost x u
      push_cast
      linarith
    refine (ciInf_le h_bdd (π (M.horizon - (k + 1)) x)).trans ?_
    exact M.euStepOp_mono hθ h_dp_meas (fun y ↦ (h_dp_bnds y).1) (fun y ↦ (h_dp_bnds y).2)
      h_pi_meas (fun y ↦ (h_pi_bnds y).1) (fun y ↦ (h_pi_bnds y).2) h_ih x
      (π (M.horizon - (k + 1)) x)

/-- At every time step $t$, the DP value function $V_t^\theta(x)$ lower-bounds the policy
value function of any measurable policy $\pi \in \Pi'$. -/
theorem ControlSystemModel.euDPValue_le_policyEUValue (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (t : ℕ)
    (hMeas : ∀ j < M.horizon - t, Measurable (M.euDPFromEnd θ j)) (x : S) :
    M.euDPValue θ t x ≤ M.policyEUValue θ π t x :=
  M.euDPFromEnd_le_policyEUFromEnd hθ hM hπ (Nat.sub_le M.horizon t) hMeas x

/-- At $t = 0$, $V_0^\theta(x) \le \rho_{\theta, x}^\pi(Z)$ for every measurable policy
$\pi \in \Pi'$. -/
theorem ControlSystemModel.euDPValue_zero_le_policyEU (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π)
    (hMeas : ∀ j < M.horizon, Measurable (M.euDPFromEnd θ j)) (x : S) :
    M.euDPValue θ 0 x ≤ M.policyEU θ π x := by
  simpa [policyEU_def] using M.euDPValue_le_policyEUValue hθ hM hπ 0
    (by simpa using hMeas) x

/-- At $t = 0$, $V_0^\theta(x) \le V_\theta^*(x)$ (Section III-A, `root.tex` line 464). -/
theorem ControlSystemModel.euDPValue_zero_le_optimalEUValue (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    (hMeas : ∀ j < M.horizon, Measurable (M.euDPFromEnd θ j)) (x : S) :
    M.euDPValue θ 0 x ≤ M.optimalEUValue θ x :=
  le_ciInf fun p ↦ M.euDPValue_zero_le_policyEU hθ hM p.2 hMeas x

/-- If a Markov policy $\mu$ selects a minimizer $V_t^\theta(x) = v_{t+1}^\theta(x, \mu_t(x))$
at every time step $t < N$, then `policyEUFromEnd` under $\mu$ coincides with `euDPFromEnd` for
all $k \le N$ (Section III-A, `root.tex` line 464). -/
theorem ControlSystemModel.policyEUFromEnd_eq_euDPFromEnd_of_selector
    (M : ControlSystemModel S A D) (θ : ℝ) (μ : MarkovPolicy S A)
    (hsel : ∀ t < M.horizon, ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (μ t x)) :
    ∀ {k : ℕ}, k ≤ M.horizon → M.policyEUFromEnd θ μ k = M.euDPFromEnd θ k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have h_ih := M.policyEUFromEnd_eq_euDPFromEnd_of_selector θ μ hsel hk_le
    ext x
    have ht_lt : M.horizon - (k + 1) < M.horizon := by omega
    have h_step := hsel (M.horizon - (k + 1)) ht_lt x
    have h_sub1 : M.horizon - (M.horizon - (k + 1)) = k + 1 := by omega
    have h_sub2 : M.horizon - (M.horizon - (k + 1) + 1) = k := by omega
    have h_val : M.euDPValue θ (M.horizon - (k + 1) + 1) = M.euDPFromEnd θ k := by
      ext y
      simp [euDPValue_def, h_sub2]
    simp only [euDPValue_def, euDPActionValue_def, h_sub1, h_val] at h_step
    rw [policyEUFromEnd_succ, h_ih, ← h_step]

/-- Under a Bellman selector $\mu$, `policyEUValue` coincides with `euDPValue` at every time
$t \le N$. -/
theorem ControlSystemModel.policyEUValue_eq_euDPValue_of_selector
    (M : ControlSystemModel S A D) (θ : ℝ) (μ : MarkovPolicy S A)
    (hsel : ∀ t < M.horizon, ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (μ t x))
    (t : ℕ) (x : S) :
    M.policyEUValue θ μ t x = M.euDPValue θ t x := by
  simp only [policyEUValue_def, euDPValue_def]
  exact congrFun
    (M.policyEUFromEnd_eq_euDPFromEnd_of_selector θ μ hsel (Nat.sub_le M.horizon t)) x

/-- At $t = 0$, a Bellman selector policy $\mu$ achieves the DP value function:
$\rho_{\theta, x}^\mu(Z) = V_0^\theta(x)$ (Section III-A, `root.tex` line 464). -/
theorem ControlSystemModel.policyEU_eq_euDPValue_zero_of_selector
    (M : ControlSystemModel S A D) (θ : ℝ) (μ : MarkovPolicy S A)
    (hsel : ∀ t < M.horizon, ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (μ t x))
    (x : S) :
    M.policyEU θ μ x = M.euDPValue θ 0 x :=
  M.policyEUValue_eq_euDPValue_of_selector θ μ hsel 0 x

/-- When a Borel-measurable Bellman selector $\mu \in \Pi'$ exists, every DP iterate
`euDPFromEnd` for $k \le N$ is automatically Borel measurable. -/
theorem ControlSystemModel.measurable_euDPFromEnd_of_selector
    (M : ControlSystemModel S A D) (θ : ℝ) {μ : MarkovPolicy S A}
    (hμ : IsMeasurableMarkovPolicy M.horizon μ)
    (hsel : ∀ t < M.horizon, ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (μ t x))
    {k : ℕ} (hk : k ≤ M.horizon) :
    Measurable (M.euDPFromEnd θ k) := by
  rw [← M.policyEUFromEnd_eq_euDPFromEnd_of_selector θ μ hsel hk]
  exact M.measurable_policyEUFromEnd θ hμ hk

/-- Dynamic programming verification theorem for Algorithm 1: if $\mu \in \Pi'$ is a measurable
Markov policy satisfying $V_t^\theta(x) = v_{t+1}^\theta(x, \mu_t(x))$ for all $t < N$ and
$x \in S$, then $V_\theta^*(x) = \rho_{\theta, x}^\mu(Z) = V_0^\theta(x)$ for all $x \in S$, and
$\mu$ is optimal for $V_\theta^*$ (Section III-A, `root.tex` line 464). -/
theorem ControlSystemModel.isOptimalForEU_of_selector
    (M : ControlSystemModel S A D) {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {μ : MarkovPolicy S A} (hμ : IsMeasurableMarkovPolicy M.horizon μ)
    (hsel : ∀ t < M.horizon, ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (μ t x)) :
    M.IsOptimalForEU θ μ ∧ ∀ x : S, M.optimalEUValue θ x = M.euDPValue θ 0 x := by
  have hMeas : ∀ j < M.horizon, Measurable (M.euDPFromEnd θ j) :=
    fun j hj ↦ M.measurable_euDPFromEnd_of_selector θ hμ hsel (le_of_lt hj)
  have h_eq : ∀ x : S, M.optimalEUValue θ x = M.policyEU θ μ x := by
    intro x
    have hA : Nonempty A := ⟨μ 0 x⟩
    apply le_antisymm
    · exact M.optimalEUValue_le_policyEU hθ hM hμ x
    · rw [M.policyEU_eq_euDPValue_zero_of_selector θ μ hsel x]
      exact M.euDPValue_zero_le_optimalEUValue hθ hM hMeas x
  refine ⟨⟨hμ, h_eq⟩, fun x ↦ ?_⟩
  rw [h_eq x, M.policyEU_eq_euDPValue_zero_of_selector θ μ hsel x]

/-! ## Section III-A, Remark 3: Algorithm 1 Restricted to Non-Negative Translated Costs -/

/-- Backward dynamic programming iterates $V_{N-k}'^\theta$ defined in terms of the non-negative
translated costs $c_N'$ and $c'$ (Section III-A, Remark 3, `root.tex` lines 466–475). -/
noncomputable def ControlSystemModel.euDPFromEndTranslated (M : ControlSystemModel S A D)
    (θ : ℝ) : ℕ → S → ℝ
  | 0, x => M.translatedTerminalCost x
  | k + 1, x => ⨅ u : A, M.euStepOpTranslated θ (M.euDPFromEndTranslated θ k) x u

@[simp, grind =]
theorem ControlSystemModel.euDPFromEndTranslated_zero (M : ControlSystemModel S A D)
    (θ : ℝ) (x : S) :
    M.euDPFromEndTranslated θ 0 x = M.translatedTerminalCost x :=
  rfl

@[simp, grind =]
theorem ControlSystemModel.euDPFromEndTranslated_succ (M : ControlSystemModel S A D)
    (θ : ℝ) (k : ℕ) (x : S) :
    M.euDPFromEndTranslated θ (k + 1) x =
      ⨅ u : A, M.euStepOpTranslated θ (M.euDPFromEndTranslated θ k) x u :=
  rfl

/-- Translated DP value function $V_t'^\theta(x)$ at time $t$
(Section III-A, Remark 3, `root.tex` line 467). -/
noncomputable def ControlSystemModel.euDPValueTranslated (M : ControlSystemModel S A D)
    (θ : ℝ) (t : ℕ) (x : S) : ℝ :=
  M.euDPFromEndTranslated θ (M.horizon - t) x

@[simp, grind =]
theorem ControlSystemModel.euDPValueTranslated_def (M : ControlSystemModel S A D)
    (θ : ℝ) (t : ℕ) (x : S) :
    M.euDPValueTranslated θ t x = M.euDPFromEndTranslated θ (M.horizon - t) x :=
  rfl

/-- Translated DP action-value function $v_{t+1}'^\theta(x, u)$ at time $t$
(Section III-A, Remark 3, `root.tex` line 467). -/
noncomputable def ControlSystemModel.euDPActionValueTranslated (M : ControlSystemModel S A D)
    (θ : ℝ) (t : ℕ) (x : S) (u : A) : ℝ :=
  M.euStepOpTranslated θ (M.euDPValueTranslated θ (t + 1)) x u

@[simp, grind =]
theorem ControlSystemModel.euDPActionValueTranslated_def (M : ControlSystemModel S A D)
    (θ : ℝ) (t : ℕ) (x : S) (u : A) :
    M.euDPActionValueTranslated θ t x u =
      M.euStepOpTranslated θ (M.euDPValueTranslated θ (t + 1)) x u :=
  rfl

omit [MeasurableSpace A] in
private theorem ciInf_const_add [Nonempty A] (c a : ℝ) (f : A → ℝ) (hf : ∀ u, a ≤ f u) :
    (⨅ u : A, (c + f u)) = c + ⨅ u : A, f u := by
  have h_bdd : BddBelow (Set.range f) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hf u
  have h_bdd_add : BddBelow (Set.range fun u : A ↦ c + f u) := by
    refine ⟨c + a, ?_⟩
    rintro _ ⟨u, rfl⟩
    linarith [hf u]
  apply le_antisymm
  · have h_sub : (⨅ u : A, (c + f u)) - c ≤ ⨅ u : A, f u :=
      le_ciInf fun u ↦ by linarith [ciInf_le h_bdd_add u]
    linarith
  · exact le_ciInf fun u ↦ by linarith [ciInf_le h_bdd u]

/-- Relationship between the unrestricted DP iterates `euDPFromEnd` and the non-negative translated
DP iterates `euDPFromEndTranslated` after $k$ remaining steps:
$\text{euDPFromEnd}(M, \theta, k, x) = (k + 1)\underline{d} +
\text{euDPFromEndTranslated}(M, \theta, k, x)$ (Section III-A, Remark 3, `root.tex` line 467). -/
theorem ControlSystemModel.euDPFromEnd_eq_add_euDPFromEndTranslated
    (M : ControlSystemModel S A D) [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0)
    (hM : M.HasUpperCostBound dBar) :
    ∀ (k : ℕ), (∀ j < k, Measurable (M.euDPFromEnd θ j)) → ∀ x : S,
      M.euDPFromEnd θ k x =
        ((k : ℝ) + 1) * M.costLowerBound + M.euDPFromEndTranslated θ k x
  | 0, _, x => by
    simp only [euDPFromEnd_zero, CharP.cast_eq_zero, zero_add, one_mul,
      euDPFromEndTranslated_zero, translatedTerminalCost_def]
    ring
  | k + 1, hMeas, x => by
    have hMeas_k : ∀ j < k, Measurable (M.euDPFromEnd θ j) :=
      fun j hj ↦ hMeas j (Nat.lt_succ_of_lt hj)
    have h_ih := M.euDPFromEnd_eq_add_euDPFromEndTranslated hθ hM k hMeas_k
    have h_dp_meas : Measurable (M.euDPFromEnd θ k) := hMeas k (Nat.lt_succ_self k)
    have h_dp_bnds := M.euDPFromEnd_bounds hθ hM k hMeas_k
    have h_tr_eq : M.euDPFromEndTranslated θ k =
        fun y ↦ M.euDPFromEnd θ k y - ((k : ℝ) + 1) * M.costLowerBound := by
      ext y
      linarith [h_ih y]
    have h_tr_meas : Measurable (M.euDPFromEndTranslated θ k) := by
      rw [h_tr_eq]
      exact h_dp_meas.sub measurable_const
    have h_tr_low : ∀ y : S, 0 ≤ M.euDPFromEndTranslated θ k y := by
      intro y
      linarith [(h_dp_bnds y).1, h_ih y]
    have h_tr_high : ∀ y : S,
        M.euDPFromEndTranslated θ k y ≤ ((k : ℝ) + 1) * (dBar - M.costLowerBound) := by
      intro y
      linarith [(h_dp_bnds y).2, h_ih y]
    have h_step_eq : ∀ u : A,
        M.euStepOp θ (M.euDPFromEnd θ k) x u =
          (((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound +
            M.euStepOpTranslated θ (M.euDPFromEndTranslated θ k) x u := by
      intro u
      have h_fn : M.euDPFromEnd θ k =
          fun y ↦ ((k : ℝ) + 1) * M.costLowerBound + M.euDPFromEndTranslated θ k y :=
        funext h_ih
      rw [h_fn,
        M.euStepOp_add_const hθ (((k : ℝ) + 1) * M.costLowerBound) h_tr_meas h_tr_low h_tr_high x u,
        M.euStepOp_eq_add_euStepOpTranslated]
      push_cast
      ring
    have h_tr_step_low : ∀ u : A,
        0 ≤ M.euStepOpTranslated θ (M.euDPFromEndTranslated θ k) x u := by
      intro u
      have h1 := M.stageCost_add_le_euStepOp hθ h_tr_meas h_tr_low h_tr_high x u
      have h2 := M.le_stageCost x u
      rw [M.euStepOp_eq_add_euStepOpTranslated] at h1
      linarith
    rw [euDPFromEnd_succ, euDPFromEndTranslated_succ]
    simp_rw [h_step_eq]
    exact ciInf_const_add ((((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound) 0
      (M.euStepOpTranslated θ (M.euDPFromEndTranslated θ k) x) h_tr_step_low

/-- At $t = 0$, the unrestricted DP value function and the translated DP value function satisfy
$V_0^\theta(x) = \underline{b} + V_0'^\theta(x)$
(Section III-A, Remark 3, `root.tex` line 467). -/
theorem ControlSystemModel.euDPValue_zero_eq_add_translated
    (M : ControlSystemModel S A D) [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0)
    (hM : M.HasUpperCostBound dBar)
    (hMeas : ∀ j < M.horizon, Measurable (M.euDPFromEnd θ j)) (x : S) :
    M.euDPValue θ 0 x = M.cumCostLowerBound + M.euDPValueTranslated θ 0 x := by
  simp only [euDPValue_def, euDPValueTranslated_def, Nat.sub_zero, cumCostLowerBound_def]
  exact M.euDPFromEnd_eq_add_euDPFromEndTranslated hθ hM M.horizon hMeas x

/-! ## Section II-B & Section III-B3: Risk-Neutral Translated Policy Evaluation and Value -/

/-- Backward recursion for the risk-neutral expected translated cumulative cost $E_x^\pi(Z')$ under
a deterministic Markov policy $\pi$, indexed by remaining steps $k = N - t$
(Section II-B, line 286; Section III-B3, lines 632–650). -/
noncomputable def ControlSystemModel.policyTranslatedFromEnd (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) : ℕ → S → ℝ
  | 0, x => M.translatedTerminalCost x
  | k + 1, x =>
    let u := π (M.horizon - (k + 1)) x
    M.translatedStageCost x u +
      ∫ w, M.policyTranslatedFromEnd π k (M.dynamics x u w) ∂(M.disturbanceKernel (x, u))

@[simp, grind =]
theorem ControlSystemModel.policyTranslatedFromEnd_zero (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (x : S) :
    M.policyTranslatedFromEnd π 0 x = M.translatedTerminalCost x :=
  rfl

@[simp, grind =]
theorem ControlSystemModel.policyTranslatedFromEnd_succ (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (k : ℕ) (x : S) :
    M.policyTranslatedFromEnd π (k + 1) x =
      M.translatedStageCost x (π (M.horizon - (k + 1)) x) +
        ∫ w, M.policyTranslatedFromEnd π k (M.dynamics x (π (M.horizon - (k + 1)) x) w)
          ∂(M.disturbanceKernel (x, π (M.horizon - (k + 1)) x)) :=
  rfl

/-- Risk-neutral expected translated cumulative cost $E_x^\pi(Z')$ from initial state $x \in S$
under policy $\pi \in \Pi'$ (Section III-B3, `root.tex` lines 635–650). -/
noncomputable def ControlSystemModel.policyTranslatedExpectation (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (x : S) : ℝ :=
  M.policyTranslatedFromEnd π M.horizon x

@[simp, grind =]
theorem ControlSystemModel.policyTranslatedExpectation_def (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (x : S) :
    M.policyTranslatedExpectation π x = M.policyTranslatedFromEnd π M.horizon x :=
  rfl

/-- Risk-neutral expected cumulative cost $E_x^\pi(Z) = \underline{b} + E_x^\pi(Z')$ from initial
state $x \in S$ under policy $\pi \in \Pi'$ (Section II-B, `root.tex` lines 280, 286). -/
noncomputable def ControlSystemModel.policyExpectation (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (x : S) : ℝ :=
  M.cumCostLowerBound + M.policyTranslatedExpectation π x

@[simp, grind =]
theorem ControlSystemModel.policyExpectation_def (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (x : S) :
    M.policyExpectation π x = M.cumCostLowerBound + M.policyTranslatedExpectation π x :=
  rfl

/-- Optimal risk-neutral translated value function
$J'(x) := \inf_{\pi \in \Pi'} E_x^\pi(Z')$ (Section III-B3, `root.tex` line 650). -/
noncomputable def ControlSystemModel.riskNeutralTranslatedValue (M : ControlSystemModel S A D)
    (x : S) : ℝ :=
  ⨅ π : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
    M.policyTranslatedExpectation π.1 x

@[simp, grind =]
theorem ControlSystemModel.riskNeutralTranslatedValue_def (M : ControlSystemModel S A D)
    (x : S) :
    M.riskNeutralTranslatedValue x =
      ⨅ π : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
        M.policyTranslatedExpectation π.1 x :=
  rfl

/-- Every iterate `policyTranslatedFromEnd` is non-negative everywhere. -/
theorem ControlSystemModel.policyTranslatedFromEnd_nonneg (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) :
    ∀ (k : ℕ) (x : S), 0 ≤ M.policyTranslatedFromEnd π k x
  | 0, x => M.translatedTerminalCost_nonneg x
  | k + 1, x =>
    add_nonneg (M.translatedStageCost_nonneg x _)
      (integral_nonneg fun w ↦ M.policyTranslatedFromEnd_nonneg π k (M.dynamics x _ w))

/-- The expected translated cumulative cost $E_x^\pi(Z')$ is non-negative for every policy $\pi$
and initial state $x \in S$. -/
theorem ControlSystemModel.policyTranslatedExpectation_nonneg (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (x : S) :
    0 ≤ M.policyTranslatedExpectation π x :=
  M.policyTranslatedFromEnd_nonneg π M.horizon x

/-- The expected cumulative cost $E_x^\pi(Z)$ is bounded below by $\underline{b}$. -/
theorem ControlSystemModel.cumCostLowerBound_le_policyExpectation (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (x : S) :
    M.cumCostLowerBound ≤ M.policyExpectation π x := by
  rw [policyExpectation_def]
  linarith [M.policyTranslatedExpectation_nonneg π x]

/-- The optimal risk-neutral translated value $J'(x) = \inf_{\pi \in \Pi'} E_x^\pi(Z')$ is
non-negative for every $x \in S$ (Section III-B3, `root.tex` line 650). -/
theorem ControlSystemModel.riskNeutralTranslatedValue_nonneg (M : ControlSystemModel S A D)
    (x : S) :
    0 ≤ M.riskNeutralTranslatedValue x :=
  Real.iInf_nonneg fun p ↦ M.policyTranslatedExpectation_nonneg p.1 x

/-- For any measurable Markov policy $\pi \in \Pi'$, the risk-neutral backward iterates
`policyTranslatedFromEnd` are Borel measurable for all $k \le N$. -/
theorem ControlSystemModel.measurable_policyTranslatedFromEnd (M : ControlSystemModel S A D)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ}, k ≤ M.horizon → Measurable (M.policyTranslatedFromEnd π k)
  | 0, _ => M.measurable_translatedTerminalCost
  | k + 1, hk => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have ht_lt : M.horizon - (k + 1) < M.horizon := by omega
    have hV : Measurable (M.policyTranslatedFromEnd π k) :=
      M.measurable_policyTranslatedFromEnd hπ hk_le
    have hμ : Measurable (π (M.horizon - (k + 1))) := hπ (M.horizon - (k + 1)) ht_lt
    have h_joint : Measurable (fun q : (S × A) × D ↦
        M.policyTranslatedFromEnd π k (M.dynamics q.1.1 q.1.2 q.2)) :=
      hV.comp M.measurable_dynamics_prod
    have h_int : Measurable (fun p : S × A ↦
        ∫ w, M.policyTranslatedFromEnd π k (M.dynamics p.1 p.2 w)
          ∂(M.disturbanceKernel p)) :=
      h_joint.stronglyMeasurable.integral_kernel_prod_right'.measurable
    exact (M.measurable_translatedStageCost.add h_int).comp (measurable_id.prodMk hμ)

/-- Under `M.HasUpperCostBound dBar` and a measurable policy $\pi \in \Pi'$, the $k$-step
translated expectation iterate is bounded above by $(\bar{d} - \underline{d})(k + 1)$. -/
theorem ControlSystemModel.policyTranslatedFromEnd_le (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ}, k ≤ M.horizon → ∀ x : S,
      M.policyTranslatedFromEnd π k x ≤ (dBar - M.costLowerBound) * ((k : ℝ) + 1)
  | 0, _, x => by
    simp only [policyTranslatedFromEnd_zero, CharP.cast_eq_zero, zero_add, mul_one]
    exact M.translatedTerminalCost_le hM x
  | k + 1, hk, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have h_ih := M.policyTranslatedFromEnd_le hM hπ hk_le
    have h_meas := M.measurable_policyTranslatedFromEnd hπ hk_le
    let u := π (M.horizon - (k + 1)) x
    have h_comp_meas : Measurable (fun w : D ↦
        M.policyTranslatedFromEnd π k (M.dynamics x u w)) :=
      h_meas.comp (M.measurable_dynamics_right x u)
    have h_int_able : Integrable (fun w : D ↦
        M.policyTranslatedFromEnd π k (M.dynamics x u w))
        (M.disturbanceKernel (x, u)) := by
      refine Integrable.of_mem_Icc 0 ((dBar - M.costLowerBound) * ((k : ℝ) + 1))
        h_comp_meas.aemeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
      exact ⟨M.policyTranslatedFromEnd_nonneg π k _, h_ih _⟩
    have h_int_le :
        (∫ w, M.policyTranslatedFromEnd π k (M.dynamics x u w)
          ∂(M.disturbanceKernel (x, u))) ≤
        (dBar - M.costLowerBound) * ((k : ℝ) + 1) := by
      calc (∫ w, M.policyTranslatedFromEnd π k (M.dynamics x u w)
            ∂(M.disturbanceKernel (x, u)))
          ≤ ∫ _w : D, (dBar - M.costLowerBound) * ((k : ℝ) + 1)
            ∂(M.disturbanceKernel (x, u)) :=
            integral_mono h_int_able (integrable_const _) fun w ↦ h_ih _
        _ = (dBar - M.costLowerBound) * ((k : ℝ) + 1) := by simp [integral_const]
    have h_c_le := M.translatedStageCost_le hM x u
    rw [policyTranslatedFromEnd_succ]
    push_cast
    linarith

/-- Under `M.HasUpperCostBound dBar` and a measurable policy $\pi \in \Pi'$,
$E_x^\pi(Z') \le \bar{a} = (\bar{d} - \underline{d})(N + 1)$. -/
theorem ControlSystemModel.policyTranslatedExpectation_le_cumCostSpan
    (M : ControlSystemModel S A D) {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    M.policyTranslatedExpectation π x ≤ M.cumCostSpan dBar :=
  M.policyTranslatedFromEnd_le hM hπ le_rfl x

/-- Under `M.HasUpperCostBound dBar`, the optimal risk-neutral translated value satisfies
$J'(x) \le E_x^\pi(Z') \le \bar{a}$ for every measurable policy $\pi \in \Pi'$. -/
theorem ControlSystemModel.riskNeutralTranslatedValue_le_policyTranslatedExpectation
    (M : ControlSystemModel S A D) {π : MarkovPolicy S A}
    (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    M.riskNeutralTranslatedValue x ≤ M.policyTranslatedExpectation π x := by
  have h_bdd : BddBelow (Set.range fun p :
      {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π} ↦
      M.policyTranslatedExpectation p.1 x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact M.policyTranslatedExpectation_nonneg p.1 x
  exact ciInf_le h_bdd ⟨π, hπ⟩

/-- Under `M.HasUpperCostBound dBar` and `[Nonempty A]`, the optimal risk-neutral translated value
satisfies $J'(x) \le \bar{a}$. -/
theorem ControlSystemModel.riskNeutralTranslatedValue_le_cumCostSpan
    (M : ControlSystemModel S A D) [Nonempty A] {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (x : S) :
    M.riskNeutralTranslatedValue x ≤ M.cumCostSpan dBar := by
  let ⟨p₀⟩ := (inferInstance :
    Nonempty {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π})
  exact (M.riskNeutralTranslatedValue_le_policyTranslatedExpectation p₀.2 x).trans
    (M.policyTranslatedExpectation_le_cumCostSpan hM p₀.2 x)

end Papers.arxiv_2108_01771


