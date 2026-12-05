module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2104_06108.TrajectoryExistence

/-!
# Bolza Stage Cost, Bellman Dynamic Programming, Time-Grid Recursion, and Terminal Stability

This module formalizes the finite-horizon Bolza stage cost, admissible cost set, local Bellman
dynamic-programming operator, optimal value function $v^*$, open-loop $L^2(0, T; U)$ cost
functional, the Bellman dynamic programming equation, backward time-grid Bellman recursion and
linear time interpolation, and terminal-cost $1$-Lipschitz stability under standard Lean axioms
for Section 2, Section 3, Section 4, Section 5, and Appendix A of Oster, Sallandt, and Schneider
(`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.bolzaStageCost`,
  `Papers.arxiv_2104_06108.admissibleCostSet`,
  `Papers.arxiv_2104_06108.localBellmanValue`,
  `Papers.arxiv_2104_06108.optimalValueFun`,
  `Papers.arxiv_2104_06108.lpCostFunctional`,
  `Papers.arxiv_2104_06108.optimalValueFun_eq_iInf_lpCostFunctional`:
  stage cost, admissible cost set, local Bellman operator, value function $v^*$, and $L^2(0, T; U)$
  open-loop cost functional bridge.
* `Papers.arxiv_2104_06108.optimalValueFun_eq_localBellmanValue`,
  `Papers.arxiv_2104_06108.optimalValueFun_eq_localBellmanValue_univ`,
  `Papers.arxiv_2104_06108.optimalValueFun_eq_localBellmanValue_univ_of_dissipative`:
  Bellman dynamic programming equation on invariant domains, state-Lipschitz systems, and
  one-sided dissipative Hilbert-space systems.
* `Papers.arxiv_2104_06108.exactBackwardBellman`,
  `Papers.arxiv_2104_06108.exactBackwardBellman_eq_optimalValueFun`:
  continuous-space backward Bellman time-grid recursion and exactness at all grid times.
* `Papers.arxiv_2104_06108.timeLinearInterp`,
  `Papers.arxiv_2104_06108.fderiv_timeLinearInterp`:
  linear time interpolation on $[t_0, t_1]$ with endpoint exactness, convex bounds, and spatial
  Fréchet-derivative linearity.
* `Papers.arxiv_2104_06108.localBellmanValue_mono_terminal`,
  `Papers.arxiv_2104_06108.abs_localBellmanValue_sub_le`:
  monotonicity and $1$-Lipschitz continuity of the local Bellman value with respect to the
  terminal condition.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - `\label{eq:cost}` and line 395 (lines 380–396) — `bolzaStageCost`, `lpCostFunctional`,
    `optimalValueFun`, `optimalValueFun_self`, `optimalValueFun_eq_iInf_lpCostFunctional`.
  - `\label{eq:bellman}` and `\label{eq:bellman_repeat}` (Theorem 1, lines 398–405, 448–450) —
    `optimalValueFun_eq_localBellmanValue`, `optimalValueFun_eq_localBellmanValue_univ`,
    `optimalValueFun_eq_localBellmanValue_univ_of_dissipative`.
  - `\label{algo:pol_it_cont}` (Algorithm 1, lines 468–480) — `exactBackwardBellman`,
    `exactBackwardBellman_last`, `exactBackwardBellman_castSucc`,
    `exactBackwardBellman_eq_optimalValueFun`.
  - `\label{eq:linear_interpolation}` and `\label{eq:linear_interpolation_valpha}`
    (lines 486–488, 516–518) — `timeLinearInterp`, `timeLinearInterp_left`,
    `timeLinearInterp_right`, `fderiv_timeLinearInterp`.
  - `\label{eq:local_opt_tilde_v}` (lines 585–587) — `localBellmanValue`.
  - `\label{lem:v_cont_wrt_final}` and Appendix A (Lemma 4, lines 645–654, 1255–1284) —
    `localBellmanValue_mono_terminal`, `bddBelow_admissibleCostSet_of_abs_sub_le`,
    `abs_localBellmanValue_sub_le`.

## Formalization notes

None in this module (in Algorithm 1 line 473, the printed input header `0 = t_0 < ... < t_L < T`
is formalized with $t_L = T$ matching line 445, line 475 `v^*(t_L, ·) = c_T(·)`, and line 505).
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Stage Cost, Admissible Cost Set, Local Bellman Operator, and Value Function -/

section StageAndValue

section BolzaStageCost

variable {E U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Finite-horizon Bolza stage cost
$\left(\int_{t_0}^{t_1} \ell(t, y(t), u(t))\,dt\right) + \psi(y(t_1))$ on $[t_0, t_1]$. -/
noncomputable def bolzaStageCost (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ)
    (t₀ t₁ : ℝ) (u : ℝ → U) (y : ℝ → E) : ℝ :=
  (∫ t in t₀..t₁, quadControlRunningCost c R t (y t) (u t)) + ψ (y t₁)

/-- Function-level unfolding of `bolzaStageCost`. -/
theorem bolzaStageCost_def (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) :
    bolzaStageCost c R ψ = fun t₀ t₁ u y ↦
      (∫ t in t₀..t₁, quadControlRunningCost c R t (y t) (u t)) + ψ (y t₁) := by rfl

@[simp, grind =]
theorem bolzaStageCost_apply (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ)
    (t₀ t₁ : ℝ) (u : ℝ → U) (y : ℝ → E) :
    bolzaStageCost c R ψ t₀ t₁ u y =
      (∫ t in t₀..t₁, quadControlRunningCost c R t (y t) (u t)) + ψ (y t₁) := by rfl

/-- On $[t_0, t_0]$, `bolzaStageCost` evaluates to $\psi(y(t_0))$. -/
theorem bolzaStageCost_self (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ)
    (t₀ : ℝ) (u : ℝ → U) (y : ℝ → E) : bolzaStageCost c R ψ t₀ t₀ u y = ψ (y t₀) := by simp

/-- Additive splitting of `bolzaStageCost` across an intermediate time $t_m$. -/
theorem bolzaStageCost_split {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ}
    {t₀ tₘ t₁ : ℝ} {u : ℝ → U} {y : ℝ → E}
    (h₁ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t) (u t)) volume t₀ tₘ)
    (h₂ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t) (u t)) volume tₘ t₁) :
    bolzaStageCost c R ψ t₀ t₁ u y =
      (∫ t in t₀..tₘ, quadControlRunningCost c R t (y t) (u t)) +
        bolzaStageCost c R ψ tₘ t₁ u y := by
  rw [bolzaStageCost_apply, bolzaStageCost_apply,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_assoc]

/-- Invariance of `bolzaStageCost` on $[t_0, t_1]$ ($t_0 \le t_1$) under a.e.-equal controls
and trajectories agreeing on $[t_0, t_1]$. -/
theorem bolzaStageCost_congr_ae {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ}
    {t₀ t₁ : ℝ} {u₁ u₂ : ℝ → U} {y₁ y₂ : ℝ → E}
    (ht : t₀ ≤ t₁) (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) (hy : EqOn y₁ y₂ (Icc t₀ t₁)) :
    bolzaStageCost c R ψ t₀ t₁ u₁ y₁ = bolzaStageCost c R ψ t₀ t₁ u₂ y₂ := by
  rw [bolzaStageCost_apply, bolzaStageCost_apply, hy (right_mem_Icc.mpr ht)]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht, ← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu,
    ae_restrict_mem measurableSet_Ioc] with s hs hs_ioc
  rw [hy (Ioc_subset_Icc_self hs_ioc), hs]

/-- Nonnegativity of `bolzaStageCost` under nonnegative running and terminal costs. -/
theorem bolzaStageCost_nonneg {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ}
    {t₀ t₁ : ℝ} {u : ℝ → U} {y : ℝ → E} (ht : t₀ ≤ t₁)
    (hc : ∀ t ∈ Icc t₀ t₁, 0 ≤ c t (y t)) (hR : ∀ t ∈ Icc t₀ t₁, 0 ≤ ⟪u t, R t (u t)⟫_ℝ)
    (hψ : 0 ≤ ψ (y t₁)) : 0 ≤ bolzaStageCost c R ψ t₀ t₁ u y := by
  rw [bolzaStageCost_apply]
  have hint_nn : 0 ≤ ∫ t in t₀..t₁, quadControlRunningCost c R t (y t) (u t) :=
    intervalIntegral.integral_nonneg ht fun t htm ↦
      quadControlRunningCost_nonneg (hc t htm) (hR t htm)
  linarith

end BolzaStageCost

section ValueOperators

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Set of stage costs attained by admissible trajectories `(u, y)` on $[t_0, t_1]$ in $\Omega$. -/
def admissibleCostSet (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) : Set ℝ :=
  {J | ∃ u y, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y ∧ J = bolzaStageCost c R ψ t₀ t₁ u y}

/-- Definitional unfolding of `admissibleCostSet`. -/
theorem admissibleCostSet_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) :
    admissibleCostSet f g Ω c R ψ t₀ t₁ x =
      {J | ∃ u y, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y ∧
        J = bolzaStageCost c R ψ t₀ t₁ u y} := by rfl

@[simp, grind =]
theorem mem_admissibleCostSet_iff {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E} {J : ℝ} :
    J ∈ admissibleCostSet f g Ω c R ψ t₀ t₁ x ↔
      ∃ u y, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y ∧
        J = bolzaStageCost c R ψ t₀ t₁ u y := Iff.rfl

/-- Every admissible trajectory contributes its Bolza stage cost to `admissibleCostSet`. -/
theorem bolzaStageCost_mem_admissibleCostSet {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    {u : ℝ → U} {y : ℝ → E} (h : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    bolzaStageCost c R ψ t₀ t₁ u y ∈ admissibleCostSet f g Ω c R ψ t₀ t₁ x :=
  mem_admissibleCostSet_iff.mpr ⟨u, y, h, rfl⟩

/-- `admissibleCostSet` is nonempty iff an admissible trajectory exists on $[t_0, t_1]$. -/
theorem nonempty_admissibleCostSet_iff {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E} :
    (admissibleCostSet f g Ω c R ψ t₀ t₁ x).Nonempty ↔
      ∃ u y, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y := by
  constructor
  · rintro ⟨J, hJ⟩
    obtain ⟨u, y, h, -⟩ := mem_admissibleCostSet_iff.mp hJ
    exact ⟨u, y, h⟩
  · rintro ⟨u, y, h⟩
    exact ⟨_, bolzaStageCost_mem_admissibleCostSet h⟩

/-- On $[t_0, t_0]$ with $x \in \Omega$, `admissibleCostSet` equals $\{\psi(x)\}$. -/
theorem admissibleCostSet_self (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) {Ω : Set E}
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (t₀ : ℝ) {x : E} (hx : x ∈ Ω) :
    admissibleCostSet f g Ω c R ψ t₀ t₀ x = {ψ x} := by
  ext J; simp only [mem_admissibleCostSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨u, y, hadm, hJ⟩ ↦ by rw [hJ, bolzaStageCost_self, hadm.init_eq], fun hJ ↦ ?_⟩
  refine ⟨0, Function.const ℝ x, isAdmissibleControlTrajOn_refl f g t₀ hx, ?_⟩
  rw [hJ, bolzaStageCost_self, Function.const_apply]

/-- Congruence of `admissibleCostSet` when terminal costs agree on $\Omega$. -/
theorem admissibleCostSet_congr_terminal {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ₁ ψ₂ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    (hψ : ∀ z ∈ Ω, ψ₁ z = ψ₂ z) :
    admissibleCostSet f g Ω c R ψ₁ t₀ t₁ x = admissibleCostSet f g Ω c R ψ₂ t₀ t₁ x := by
  ext J; simp only [mem_admissibleCostSet_iff]
  exact exists_congr fun u ↦ exists_congr fun y ↦ and_congr_right fun hadm ↦ by
    rw [bolzaStageCost_apply, bolzaStageCost_apply, hψ (y t₁) hadm.terminal_mem]

/-- `admissibleCostSet` is bounded below when $c \ge 0$, `R` is positive semidefinite, and
$\psi$ is bounded below on $\Omega$. -/
theorem bddBelow_admissibleCostSet {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ : ℝ} (x : E)
    (hc : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, 0 ≤ c t z) (hR : ∀ t ∈ Icc t₀ t₁, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ)
    (hψ : BddBelow (ψ '' Ω)) : BddBelow (admissibleCostSet f g Ω c R ψ t₀ t₁ x) := by
  obtain ⟨B, hB⟩ := hψ; refine ⟨B, fun J hJ ↦ ?_⟩
  obtain ⟨u, y, hadm, rfl⟩ := mem_admissibleCostSet_iff.mp hJ
  rw [bolzaStageCost_apply]
  have hint_nn : 0 ≤ ∫ t in t₀..t₁, quadControlRunningCost c R t (y t) (u t) :=
    intervalIntegral.integral_nonneg hadm.le fun t ht ↦
      quadControlRunningCost_nonneg (hc t ht _ (hadm.mem_domain t ht)) (hR t ht (u t))
  linarith [hB ⟨y t₁, hadm.terminal_mem, rfl⟩]

/-- Local Bellman dynamic-programming value on $[t_0, t_1]$ with terminal cost $\psi$. -/
noncomputable def localBellmanValue (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) : ℝ :=
  sInf (admissibleCostSet f g Ω c R ψ t₀ t₁ x)

/-- Definitional unfolding of `localBellmanValue`. -/
theorem localBellmanValue_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) :
    localBellmanValue f g Ω c R ψ t₀ t₁ x = sInf (admissibleCostSet f g Ω c R ψ t₀ t₁ x) := by rfl

/-- Optimal value function $v^*(t, x)$ on $[t, T]$ with terminal cost $c_T$. -/
noncomputable def optimalValueFun (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T t : ℝ) (x : E) : ℝ :=
  localBellmanValue f g Ω c R c_T t T x

/-- Definitional unfolding of `optimalValueFun`. -/
theorem optimalValueFun_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T t : ℝ) (x : E) :
    optimalValueFun f g Ω c R c_T T t x = localBellmanValue f g Ω c R c_T t T x := by rfl

/-- At $t_0 = t_1$, `localBellmanValue` equals $\psi(x)$ for every $x \in \Omega$. -/
theorem localBellmanValue_self (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) {Ω : Set E}
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (t₀ : ℝ) {x : E} (hx : x ∈ Ω) :
    localBellmanValue f g Ω c R ψ t₀ t₀ x = ψ x := by
  rw [localBellmanValue_def, admissibleCostSet_self f g c R ψ t₀ hx, csInf_singleton]

@[simp, grind =]
theorem localBellmanValue_self_univ (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (t₀ : ℝ) (x : E) :
    localBellmanValue f g Set.univ c R ψ t₀ t₀ x = ψ x :=
  localBellmanValue_self f g c R ψ t₀ (mem_univ x)

/-- Congruence of `localBellmanValue` when terminal costs agree on $\Omega$. -/
theorem localBellmanValue_congr_terminal {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ₁ ψ₂ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    (hψ : ∀ z ∈ Ω, ψ₁ z = ψ₂ z) :
    localBellmanValue f g Ω c R ψ₁ t₀ t₁ x = localBellmanValue f g Ω c R ψ₂ t₀ t₁ x := by
  rw [localBellmanValue_def, localBellmanValue_def, admissibleCostSet_congr_terminal hψ]

/-- Terminal boundary identity $v^*(T, x) = c_T(x)$ for every $x \in \Omega$. -/
theorem optimalValueFun_self (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) {Ω : Set E}
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T : ℝ) {x : E} (hx : x ∈ Ω) :
    optimalValueFun f g Ω c R c_T T T x = c_T x := by
  rw [optimalValueFun_def]; exact localBellmanValue_self f g c R c_T T hx

/-- Alias for `optimalValueFun_self`. -/
theorem optimalValueFun_terminal (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) {Ω : Set E}
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T : ℝ) {x : E} (hx : x ∈ Ω) :
    optimalValueFun f g Ω c R c_T T T x = c_T x :=
  optimalValueFun_self f g c R c_T T hx

@[simp, grind =]
theorem optimalValueFun_self_univ (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T : ℝ) (x : E) :
    optimalValueFun f g Set.univ c R c_T T T x = c_T x :=
  optimalValueFun_self f g c R c_T T (mem_univ x)

/-- `localBellmanValue` bounds every admissible stage cost below when bounded below. -/
theorem localBellmanValue_le_of_admissible {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E} {u : ℝ → U}
    {y : ℝ → E} (hbdd : BddBelow (admissibleCostSet f g Ω c R ψ t₀ t₁ x))
    (hadm : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y) :
    localBellmanValue f g Ω c R ψ t₀ t₁ x ≤ bolzaStageCost c R ψ t₀ t₁ u y := by
  rw [localBellmanValue_def]
  exact csInf_le hbdd (bolzaStageCost_mem_admissibleCostSet hadm)

/-- Greatest-lower-bound introduction rule for `localBellmanValue` when nonempty. -/
theorem le_localBellmanValue {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ B : ℝ} {x : E}
    (hne : (admissibleCostSet f g Ω c R ψ t₀ t₁ x).Nonempty)
    (hbound : ∀ u y, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y →
      B ≤ bolzaStageCost c R ψ t₀ t₁ u y) :
    B ≤ localBellmanValue f g Ω c R ψ t₀ t₁ x := by
  rw [localBellmanValue_def]
  refine le_csInf hne fun J hJ ↦ ?_
  obtain ⟨u, y, hadm, rfl⟩ := mem_admissibleCostSet_iff.mp hJ
  exact hbound u y hadm

/-- Existence of an $\varepsilon$-optimal admissible pair `(u, y)` for any $\varepsilon > 0$. -/
theorem exists_admissible_lt_localBellmanValue_add {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ ε : ℝ} {x : E}
    (hne : (admissibleCostSet f g Ω c R ψ t₀ t₁ x).Nonempty) (hε : 0 < ε) :
    ∃ u y, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y ∧
      bolzaStageCost c R ψ t₀ t₁ u y < localBellmanValue f g Ω c R ψ t₀ t₁ x + ε := by
  have hlt_inf : sInf (admissibleCostSet f g Ω c R ψ t₀ t₁ x) <
      localBellmanValue f g Ω c R ψ t₀ t₁ x + ε := by
    rw [← localBellmanValue_def]
    exact lt_add_of_pos_right _ hε
  obtain ⟨J, hJ, hlt⟩ := exists_lt_of_csInf_lt hne hlt_inf
  obtain ⟨u, y, hadm, rfl⟩ := mem_admissibleCostSet_iff.mp hJ
  exact ⟨u, y, hadm, hlt⟩

/-- Nonnegativity of `localBellmanValue` under nonnegative running and terminal costs. -/
theorem localBellmanValue_nonneg {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    (hne : (admissibleCostSet f g Ω c R ψ t₀ t₁ x).Nonempty)
    (hc : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, 0 ≤ c t z) (hR : ∀ t ∈ Icc t₀ t₁, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ)
    (hψ : ∀ z ∈ Ω, 0 ≤ ψ z) : 0 ≤ localBellmanValue f g Ω c R ψ t₀ t₁ x :=
  le_localBellmanValue hne fun u y hadm ↦ bolzaStageCost_nonneg hadm.le
    (fun t ht ↦ hc t ht (y t) (hadm.mem_domain t ht)) (fun t ht ↦ hR t ht (u t))
    (hψ (y t₁) hadm.terminal_mem)

/-- Nonnegativity of `optimalValueFun` under nonnegative running and terminal costs. -/
theorem optimalValueFun_nonneg {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {T t : ℝ} {x : E}
    (hne : (admissibleCostSet f g Ω c R c_T t T x).Nonempty)
    (hc : ∀ s ∈ Icc t T, ∀ z ∈ Ω, 0 ≤ c s z) (hR : ∀ s ∈ Icc t T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ)
    (hcT : ∀ z ∈ Ω, 0 ≤ c_T z) : 0 ≤ optimalValueFun f g Ω c R c_T T t x := by
  rw [optimalValueFun_def]
  exact localBellmanValue_nonneg hne hc hR hcT

/-- Open-loop cost functional $\mathcal{J}(t_0, x, u)$ on $L^2([0, T]; U)$. -/
noncomputable def lpCostFunctional (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T t₀ : ℝ) (x : E)
    (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc 0 T))) : ℝ :=
  bolzaStageCost c R c_T t₀ T u (controlTrajectory f g t₀ T x u)

/-- Function-level unfolding of `lpCostFunctional`. -/
theorem lpCostFunctional_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T t₀ : ℝ) (x : E) :
    lpCostFunctional f g c R c_T T t₀ x =
      fun u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc 0 T)) ↦
        bolzaStageCost c R c_T t₀ T u (controlTrajectory f g t₀ T x u) := by rfl

@[simp, grind =]
theorem lpCostFunctional_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T t₀ : ℝ) (x : E)
    (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc 0 T))) :
    lpCostFunctional f g c R c_T T t₀ x u =
      bolzaStageCost c R c_T t₀ T u (controlTrajectory f g t₀ T x u) := by rfl

private lemma optimalValueFun_eq_iInf_lpCostFunctional_aux
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {T t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (x : E)
    (hadm_traj : ∀ u : ℝ → U, MemLp u 2 (volume.restrict (Icc t₀ T)) →
      IsAdmissibleControlTrajOn f g Set.univ t₀ T x u (controlTrajectory f g t₀ T x u))
    (heq_traj : ∀ {u₀ u₂ : ℝ → U} {y₀ : ℝ → E},
      IsAdmissibleControlTrajOn f g Set.univ t₀ T x u₀ y₀ →
      u₀ =ᵐ[volume.restrict (Icc t₀ T)] u₂ →
      EqOn y₀ (controlTrajectory f g t₀ T x u₂) (Icc t₀ T))
    (hbdd : BddBelow (admissibleCostSet f g Set.univ c R c_T t₀ T x)) :
    optimalValueFun f g Set.univ c R c_T T t₀ x =
      ⨅ u : Lp U 2 (volume.restrict (Icc 0 T)), lpCostFunctional f g c R c_T T t₀ x u := by
  have hmem_range : ∀ u : Lp U 2 (volume.restrict (Icc 0 T)),
      lpCostFunctional f g c R c_T T t₀ x u ∈ admissibleCostSet f g Set.univ c R c_T t₀ T x :=
    fun u ↦ by
      rw [lpCostFunctional_apply]
      exact bolzaStageCost_mem_admissibleCostSet (hadm_traj u
        ((Lp.memLp u).mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1) le_rfl)))
  have hbdd_range : BddBelow (range (lpCostFunctional f g c R c_T T t₀ x)) :=
    hbdd.mono (range_subset_iff.mpr hmem_range)
  rw [optimalValueFun_def]
  refine le_antisymm (le_ciInf fun u ↦ ?_) ?_
  · rw [localBellmanValue_def]; exact csInf_le hbdd (hmem_range u)
  · refine le_localBellmanValue ⟨_, hmem_range 0⟩ fun u₀ y₀ hadm ↦ ?_
    let u_ind : ℝ → U := (Icc t₀ T).indicator u₀
    have hu_ind_0T : MemLp u_ind 2 (volume.restrict (Icc 0 T)) :=
      ((memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
        hadm.memLp_control).mono_measure Measure.restrict_le_self
    let u_Lp : Lp U 2 (volume.restrict (Icc 0 T)) := hu_ind_0T.toLp u_ind
    have hcoe_t0T : (u_Lp : ℝ → U) =ᵐ[volume.restrict (Icc t₀ T)] u_ind :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀.1) hu_ind_0T.coeFn_toLp
    have hind_eq : u₀ =ᵐ[volume.restrict (Icc t₀ T)] u_ind :=
      (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun s hs ↦ (indicator_of_mem hs u₀).symm)
    have hu_ae : u₀ =ᵐ[volume.restrict (Icc t₀ T)] (u_Lp : ℝ → U) := hind_eq.trans hcoe_t0T.symm
    rw [bolzaStageCost_congr_ae ht₀.2 hu_ae (heq_traj hadm hu_ae), ← lpCostFunctional_apply]
    exact ciInf_le hbdd_range u_Lp

/-- Equivalence between `optimalValueFun` on `Set.univ` and the `iInf` of `lpCostFunctional`
over $u \in L^2([0, T]; U)$ under state-Lipschitz vector fields. -/
theorem optimalValueFun_eq_iInf_lpCostFunctional [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {T t₀ L_f L_g : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (x : E)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ T, ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ T, ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hbdd : BddBelow (admissibleCostSet f g Set.univ c R c_T t₀ T x)) :
    optimalValueFun f g Set.univ c R c_T T t₀ x =
      ⨅ u : Lp U 2 (volume.restrict (Icc 0 T)), lpCostFunctional f g c R c_T T t₀ x u :=
  optimalValueFun_eq_iInf_lpCostFunctional_aux ht₀ x
    (fun _ hu ↦ isAdmissibleControlTrajOn_controlTrajectory ht₀.2 x
      hf_cont hg_cont hf_lip hg_lip hu)
    (fun hadm hu_ae ↦ hadm.eq_on_controlTrajectory hf_cont hg_cont hf_lip hg_lip hu_ae) hbdd

end ValueOperators

section DissipativeLpBridge

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Equivalence between `optimalValueFun` on `Set.univ` and the `iInf` of `lpCostFunctional`
over $u \in L^2([0, T]; U)$ under local Lipschitz regularity and one-sided dissipative drift. -/
theorem optimalValueFun_eq_iInf_lpCostFunctional_of_dissipative
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {T t₀ C_f C_g : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (x : E)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc t₀ T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc t₀ T, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hbdd : BddBelow (admissibleCostSet f g Set.univ c R c_T t₀ T x)) :
    optimalValueFun f g Set.univ c R c_T T t₀ x =
      ⨅ u : Lp U 2 (volume.restrict (Icc 0 T)), lpCostFunctional f g c R c_T T t₀ x u :=
  optimalValueFun_eq_iInf_lpCostFunctional_aux ht₀ x
    (fun _ hu ↦ isAdmissibleControlTrajOn_controlTrajectory_of_dissipative
      ht₀.2 x hf_cont hg_cont hlip_f hlip_g hdiss_f hg_bdd hu)
    (fun hadm hu_ae ↦ hadm.eq_on_controlTrajectory_of_dissipative
      hf_cont hg_cont hlip_f hlip_g hdiss_f hg_bdd hu_ae) hbdd

end DissipativeLpBridge
end StageAndValue

/-! ### 2. Bellman Dynamic Programming Principle -/

section BellmanDPP

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **Bellman dynamic programming principle** (general domain-invariant form). -/
theorem optimalValueFun_eq_localBellmanValue
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {t₀ t₁ T : ℝ} {x : E}
    (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ T))
    (hc_nn : ∀ t ∈ Icc t₀ T, ∀ z ∈ Ω, 0 ≤ c t z)
    (hR_psd : ∀ t ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach₁ : ∃ u₁ y₁, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y₁)
    (hreach₂ : ∀ u₁ y₁, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y₁ →
      ∃ u₂ y₂, IsAdmissibleControlTrajOn f g Ω t₁ T (y₁ t₁) u₂ y₂) :
    optimalValueFun f g Ω c R c_T T t₀ x =
      localBellmanValue f g Ω c R (optimalValueFun f g Ω c R c_T T t₁) t₀ t₁ x := by
  set V₁ : E → ℝ := optimalValueFun f g Ω c R c_T T t₁
  have hbdd_0T : BddBelow (admissibleCostSet f g Ω c R c_T t₀ T x) :=
    bddBelow_admissibleCostSet x hc_nn hR_psd hcT_bdd
  have hne_01 : (admissibleCostSet f g Ω c R V₁ t₀ t₁ x).Nonempty :=
    nonempty_admissibleCostSet_iff.mpr hreach₁
  have hne_0T : (admissibleCostSet f g Ω c R c_T t₀ T x).Nonempty := by
    obtain ⟨u₁, y₁, hadm₁⟩ := hreach₁; obtain ⟨u₂, y₂, hadm₂⟩ := hreach₂ u₁ y₁ hadm₁
    exact nonempty_admissibleCostSet_iff.mpr ⟨_, _, hadm₁.splice hadm₂⟩
  have hbdd_1T : ∀ z : E, BddBelow (admissibleCostSet f g Ω c R c_T t₁ T z) := fun z ↦
    bddBelow_admissibleCostSet z (fun t ht ↦ hc_nn t (Icc_subset_Icc_left ht₀₁ ht))
      (fun t ht ↦ hR_psd t (Icc_subset_Icc_left ht₀₁ ht)) hcT_bdd
  have hbdd_01 : BddBelow (admissibleCostSet f g Ω c R V₁ t₀ t₁ x) := by
    obtain ⟨B, hB⟩ := hcT_bdd; refine ⟨B, fun J hJ ↦ ?_⟩
    obtain ⟨u₁, y₁, hadm₁, rfl⟩ := mem_admissibleCostSet_iff.mp hJ
    have hV1_ge : B ≤ V₁ (y₁ t₁) := by
      dsimp only [V₁]; rw [optimalValueFun_def]
      exact le_localBellmanValue (nonempty_admissibleCostSet_iff.mpr (hreach₂ u₁ y₁ hadm₁))
        fun u₂ y₂ hadm₂ ↦ by
          rw [bolzaStageCost_apply]
          have hint_nn : 0 ≤ ∫ t in t₁..T, quadControlRunningCost c R t (y₂ t) (u₂ t) :=
            intervalIntegral.integral_nonneg ht₁T fun t ht ↦ quadControlRunningCost_nonneg
              (hc_nn t (Icc_subset_Icc_left ht₀₁ ht) _ (hadm₂.mem_domain t ht))
              (hR_psd t (Icc_subset_Icc_left ht₀₁ ht) (u₂ t))
          linarith [hB ⟨y₂ T, hadm₂.terminal_mem, rfl⟩]
    rw [bolzaStageCost_apply]
    have hint1_nn : 0 ≤ ∫ t in t₀..t₁, quadControlRunningCost c R t (y₁ t) (u₁ t) :=
      intervalIntegral.integral_nonneg ht₀₁ fun t ht ↦ quadControlRunningCost_nonneg
        (hc_nn t (Icc_subset_Icc_right ht₁T ht) _ (hadm₁.mem_domain t ht))
        (hR_psd t (Icc_subset_Icc_right ht₁T ht) (u₁ t))
    linarith
  rw [optimalValueFun_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u₁, y₁, hadm₁, hlt₁⟩ := exists_admissible_lt_localBellmanValue_add hne_01 (half_pos hε)
    obtain ⟨u₂, y₂, hadm₂, hlt₂⟩ := exists_admissible_lt_localBellmanValue_add
      (nonempty_admissibleCostSet_iff.mpr (hreach₂ u₁ y₁ hadm₁)) (half_pos hε)
    have hadm_sp := hadm₁.splice hadm₂
    set u_sp := Set.piecewise (Ico t₀ t₁) u₁ u₂
    set y_sp := fun t ↦ if t ≤ t₁ then y₁ t else y₂ t
    have hℓ_sp : IntegrableOn (fun t ↦ quadControlRunningCost c R t (y_sp t) (u_sp t))
        (Icc t₀ T) volume :=
      integrableOn_quadControlRunningCost_of_continuousOn hc_cont hR_cont hadm_sp.continuousOn
        hadm_sp.mem_domain hadm_sp.memLp_control
    have hi_sp₁ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y_sp t) (u_sp t))
        volume t₀ t₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁).mpr
      (hℓ_sp.mono_set (Icc_subset_Icc_right ht₁T))
    have hi_sp₂ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y_sp t) (u_sp t))
        volume t₁ T := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁T).mpr
      (hℓ_sp.mono_set (Icc_subset_Icc_left ht₀₁))
    have hint_eq₁ : (∫ t in t₀..t₁, quadControlRunningCost c R t (y_sp t) (u_sp t)) =
        ∫ t in t₀..t₁, quadControlRunningCost c R t (y₁ t) (u₁ t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht₀₁, ← ae_restrict_iff' measurableSet_Ioc,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [show y_sp t = y₁ t from ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h,
        show u_sp t = u₁ t from piecewise_eq_of_mem _ _ _ ⟨ht.1.le, ht.2⟩]
    have hstage_eq₂ : bolzaStageCost c R c_T t₁ T u_sp y_sp =
        bolzaStageCost c R c_T t₁ T u₂ y₂ :=
      bolzaStageCost_congr_ae ht₁T
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact piecewise_eq_of_notMem _ _ _ fun hm ↦ not_lt_of_ge hs.1 hm.2)
        fun s hs ↦ by
          rcases hs.1.eq_or_lt with rfl | hlt
          · dsimp only [y_sp]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hadm₂.init_eq]
          · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt)
    have hv_le := localBellmanValue_le_of_admissible hbdd_0T hadm_sp
    rw [bolzaStageCost_split hi_sp₁ hi_sp₂, hint_eq₁, hstage_eq₂] at hv_le
    rw [bolzaStageCost_apply] at hlt₁
    have hV₁_eq : V₁ (y₁ t₁) = localBellmanValue f g Ω c R c_T t₁ T (y₁ t₁) :=
      optimalValueFun_def f g Ω c R c_T T t₁ (y₁ t₁)
    linarith
  · refine le_localBellmanValue hne_0T fun u y hadm ↦ ?_
    have hℓ_int : IntegrableOn (fun t ↦ quadControlRunningCost c R t (y t) (u t))
        (Icc t₀ T) volume :=
      integrableOn_quadControlRunningCost_of_continuousOn hc_cont hR_cont hadm.continuousOn
        hadm.mem_domain hadm.memLp_control
    have hi₁ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t) (u t))
        volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁).mpr
        (hℓ_int.mono_set (Icc_subset_Icc_right ht₁T))
    have hi₂ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t) (u t))
        volume t₁ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁T).mpr
        (hℓ_int.mono_set (Icc_subset_Icc_left ht₀₁))
    have hleft := localBellmanValue_le_of_admissible hbdd_01 (hadm.restrict_left ht₀₁ ht₁T)
    have hright : V₁ (y t₁) ≤ bolzaStageCost c R c_T t₁ T u y := by
      dsimp only [V₁]; rw [optimalValueFun_def]
      exact localBellmanValue_le_of_admissible (hbdd_1T (y t₁)) (hadm.restrict_right ht₀₁ ht₁T)
    rw [bolzaStageCost_split hi₁ hi₂]; rw [bolzaStageCost_apply] at hleft; linarith

/-- **Bellman dynamic programming principle** (`Set.univ` specialization under state-Lipschitz
vector fields). -/
theorem optimalValueFun_eq_localBellmanValue_univ [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {t₀ t₁ T L_f L_g : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T) (x : E)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ T, ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ T, ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ c t z) (hR_psd : ∀ t ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ)
    (hcT_bdd : BddBelow (range c_T)) :
    optimalValueFun f g Set.univ c R c_T T t₀ x =
      localBellmanValue f g Set.univ c R (optimalValueFun f g Set.univ c R c_T T t₁) t₀ t₁ x :=
  optimalValueFun_eq_localBellmanValue ht₀₁ ht₁T hc_cont.continuousOn hR_cont.continuousOn
    (fun t ht z _ ↦ hc_nn t ht z) hR_psd (by simpa only [image_univ] using hcT_bdd)
    ⟨0, exists_admissibleControlTrajOn_univ ht₀₁ x hf_cont hg_cont
      (fun t ht ↦ hf_lip t (Icc_subset_Icc_right ht₁T ht))
      (fun t ht ↦ hg_lip t (Icc_subset_Icc_right ht₁T ht)) MemLp.zero⟩
    fun _ y₁ _ ↦ ⟨0, exists_admissibleControlTrajOn_univ ht₁T (y₁ t₁) hf_cont hg_cont
      (fun t ht ↦ hf_lip t (Icc_subset_Icc_left ht₀₁ ht))
      (fun t ht ↦ hg_lip t (Icc_subset_Icc_left ht₀₁ ht)) MemLp.zero⟩

end BellmanDPP

section BellmanDPPDissipative

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **Bellman dynamic programming principle** (`Set.univ` specialization under local Lipschitz
regularity, one-sided dissipative drift, and bounded control operator). -/
theorem optimalValueFun_eq_localBellmanValue_univ_of_dissipative
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {t₀ t₁ T C_f C_g : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T) (x : E)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc t₀ T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc t₀ T, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ c t z) (hR_psd : ∀ t ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ)
    (hcT_bdd : BddBelow (range c_T)) :
    optimalValueFun f g Set.univ c R c_T T t₀ x =
      localBellmanValue f g Set.univ c R (optimalValueFun f g Set.univ c R c_T T t₁) t₀ t₁ x :=
  optimalValueFun_eq_localBellmanValue ht₀₁ ht₁T hc_cont.continuousOn hR_cont.continuousOn
    (fun t ht z _ ↦ hc_nn t ht z) hR_psd (by simpa only [image_univ] using hcT_bdd)
    ⟨0, exists_admissibleControlTrajOn_univ_of_dissipative ht₀₁ x hf_cont hg_cont
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_right ht₁T ht)⟩)
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_right ht₁T ht)⟩)
      (fun t ht ↦ hdiss_f t (Icc_subset_Icc_right ht₁T ht))
      (fun t ht ↦ hg_bdd t (Icc_subset_Icc_right ht₁T ht)) MemLp.zero⟩
    fun _ y₁ _ ↦ ⟨0, exists_admissibleControlTrajOn_univ_of_dissipative ht₁T (y₁ t₁)
      hf_cont hg_cont
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_left ht₀₁ ht)⟩)
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_left ht₀₁ ht)⟩)
      (fun t ht ↦ hdiss_f t (Icc_subset_Icc_left ht₀₁ ht))
      (fun t ht ↦ hg_bdd t (Icc_subset_Icc_left ht₀₁ ht)) MemLp.zero⟩

end BellmanDPPDissipative

/-! ### 3. Continuous-Space Backward Bellman Time-Grid Recursion and Linear Time Interpolation -/

section BackwardGridAndInterpolation

section BackwardBellman

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Continuous-space backward Bellman recursion on a time grid $t : \mathrm{Fin}(L + 1) \to
\mathbb{R}$, initialized at $v_L = c_T$ and stepping backward via `localBellmanValue` on
$[t_l, t_{l+1}]$. -/
noncomputable def exactBackwardBellman {L : ℕ}
    (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ)
    (t : Fin (L + 1) → ℝ) : Fin (L + 1) → E → ℝ :=
  match L with
  | 0 => fun _ ↦ c_T
  | n + 1 =>
    let vTail := exactBackwardBellman f g Ω c R c_T (fun k : Fin (n + 1) ↦ t k.succ)
    Fin.cases (localBellmanValue f g Ω c R (vTail 0) (t 0) (t (0 : Fin (n + 1)).succ)) vTail

@[simp, grind =]
theorem exactBackwardBellman_last {L : ℕ}
    (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (t : Fin (L + 1) → ℝ) :
    exactBackwardBellman f g Ω c R c_T t (Fin.last L) = c_T := by
  induction L with
  | zero => rfl
  | succ n ih =>
    change Fin.cases _ _ (Fin.last n).succ = c_T
    rw [Fin.cases_succ]
    exact ih (fun k ↦ t k.succ)

@[simp, grind =]
theorem exactBackwardBellman_castSucc {L : ℕ}
    (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ)
    (t : Fin (L + 1) → ℝ) (j : Fin L) :
    exactBackwardBellman f g Ω c R c_T t j.castSucc =
      localBellmanValue f g Ω c R (exactBackwardBellman f g Ω c R c_T t j.succ)
        (t j.castSucc) (t j.succ) := by
  induction L with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun m ↦ ?_) j
    · rfl
    · rw [← Fin.succ_castSucc]
      exact ih (fun k ↦ t k.succ) m

/-- Complete index-wise unfolding of `exactBackwardBellman` into terminal and backward-step
cases. -/
theorem exactBackwardBellman_def {L : ℕ}
    (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ)
    (t : Fin (L + 1) → ℝ) (i : Fin (L + 1)) :
    exactBackwardBellman f g Ω c R c_T t i =
      if h : i = Fin.last L then c_T
      else
        let j : Fin L := i.castPred h
        localBellmanValue f g Ω c R (exactBackwardBellman f g Ω c R c_T t j.succ)
          (t j.castSucc) (t j.succ) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · have hne : j.castSucc ≠ Fin.last L := Fin.castSucc_ne_last j
    simp [hne]

/-- **Backward-induction exactness of `exactBackwardBellman`**: for any monotone time grid
$t_0 \le \dots \le t_L = T$, the continuous-space backward Bellman iteration coincides with
`optimalValueFun` at every grid point $t_i$ and state $x \in \Omega$. -/
theorem exactBackwardBellman_eq_optimalValueFun {L : ℕ}
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}
    {t : Fin (L + 1) → ℝ} {T : ℝ}
    (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T))
    (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ)
    (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y) :
    ∀ (i : Fin (L + 1)) {x : E}, x ∈ Ω →
      exactBackwardBellman f g Ω c R c_T t i x = optimalValueFun f g Ω c R c_T T (t i) x := by
  induction L with
  | zero =>
    intro i x hx
    have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    rw [hi, exactBackwardBellman_last, ht_last, optimalValueFun_self f g c R c_T T hx]
  | succ n ih =>
    let t' : Fin (n + 1) → ℝ := fun k ↦ t k.succ
    have ht0_le : t 0 ≤ t' 0 := ht_mono (Fin.zero_le _)
    have ht'_mono : Monotone t' := fun a b hab ↦ ht_mono (Fin.succ_le_succ_iff.mpr hab)
    have ht'_last : t' (Fin.last n) = T := ht_last
    have hsub_t : Icc (t' 0) T ⊆ Icc (t 0) T := Icc_subset_Icc_left ht0_le
    have htail : ∀ (k : Fin (n + 1)) {z : E}, z ∈ Ω →
        exactBackwardBellman f g Ω c R c_T t' k z =
          optimalValueFun f g Ω c R c_T T (t k.succ) z :=
      ih ht'_mono ht'_last
        (hc_cont.mono (Set.prod_mono_left hsub_t)) (hR_cont.mono hsub_t)
        (fun s hs ↦ hc_nn s (hsub_t hs)) (fun s hs ↦ hR_psd s (hsub_t hs))
        (fun a b ha hab hbT z hz ↦ hreach (ht0_le.trans ha) hab hbT z hz)
    intro i x hx
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have h0_eq : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      have hsucc_eq : ∀ z ∈ Ω,
          exactBackwardBellman f g Ω c R c_T t (0 : Fin (n + 1)).succ z =
            optimalValueFun f g Ω c R c_T T (t (0 : Fin (n + 1)).succ) z := fun z hz ↦ htail 0 hz
      have ht01 : t 0 ≤ t (0 : Fin (n + 1)).succ := ht0_le
      have ht1T : t (0 : Fin (n + 1)).succ ≤ T :=
        ht_last ▸ ht_mono (Fin.le_last (0 : Fin (n + 1)).succ)
      rw [h0_eq, exactBackwardBellman_castSucc]
      change localBellmanValue f g Ω c R
          (exactBackwardBellman f g Ω c R c_T t (0 : Fin (n + 1)).succ)
          (t 0) (t (0 : Fin (n + 1)).succ) x =
        optimalValueFun f g Ω c R c_T T (t 0) x
      rw [localBellmanValue_congr_terminal hsucc_eq]
      exact (optimalValueFun_eq_localBellmanValue ht01 ht1T hc_cont hR_cont hc_nn hR_psd hcT_bdd
        (hreach le_rfl ht01 ht1T x hx)
        (fun _ y₁ hadm₁ ↦ hreach ht01 ht1T le_rfl (y₁ _) hadm₁.terminal_mem)).symm
    · exact htail k hx

/-- State-Lipschitz `Set.univ` specialization of `exactBackwardBellman_eq_optimalValueFun`. -/
theorem exactBackwardBellman_eq_optimalValueFun_univ [CompleteSpace E] {L : ℕ}
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}
    {t : Fin (L + 1) → ℝ} {T L_f L_g : ℝ}
    (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ s ∈ Icc (t 0) T, ∀ z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ s ∈ Icc (t 0) T, ∀ z₁ z₂, ‖g s z₁ - g s z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ)
    (hcT_bdd : BddBelow (range c_T)) (i : Fin (L + 1)) (x : E) :
    exactBackwardBellman f g Set.univ c R c_T t i x =
      optimalValueFun f g Set.univ c R c_T T (t i) x :=
  exactBackwardBellman_eq_optimalValueFun ht_mono ht_last hc_cont.continuousOn hR_cont.continuousOn
    (fun s hs z _ ↦ hc_nn s hs z) hR_psd (by simpa only [image_univ] using hcT_bdd)
    (fun a b ha hab hbT z _ ↦ ⟨0, exists_admissibleControlTrajOn_univ hab z hf_cont hg_cont
      (fun s hs ↦ hf_lip s (Icc_subset_Icc ha hbT hs))
      (fun s hs ↦ hg_lip s (Icc_subset_Icc ha hbT hs)) MemLp.zero⟩) i (mem_univ x)

end BackwardBellman

section TimeLinearInterp

variable {E : Type*}

/-- Linear time interpolation between spatial value functions $v_0, v_1 : E \to \mathbb{R}$ across
$[t_0, t_1]$:
$\frac{t_1 - t}{t_1 - t_0} v_0(x) + \frac{t - t_0}{t_1 - t_0} v_1(x)$. -/
noncomputable def timeLinearInterp (t₀ t₁ : ℝ) (v₀ v₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ((t₁ - t) / (t₁ - t₀)) * v₀ x + ((t - t₀) / (t₁ - t₀)) * v₁ x

/-- Function-level unfolding of `timeLinearInterp`. -/
theorem timeLinearInterp_def (t₀ t₁ : ℝ) (v₀ v₁ : E → ℝ) :
    timeLinearInterp t₀ t₁ v₀ v₁ =
      fun t x ↦ ((t₁ - t) / (t₁ - t₀)) * v₀ x + ((t - t₀) / (t₁ - t₀)) * v₁ x := by rfl

@[simp, grind =]
theorem timeLinearInterp_apply (t₀ t₁ : ℝ) (v₀ v₁ : E → ℝ) (t : ℝ) (x : E) :
    timeLinearInterp t₀ t₁ v₀ v₁ t x =
      ((t₁ - t) / (t₁ - t₀)) * v₀ x + ((t - t₀) / (t₁ - t₀)) * v₁ x := by rfl

/-- Left-endpoint exactness of `timeLinearInterp` at $t = t_0$ when $t_0 < t_1$. -/
theorem timeLinearInterp_left {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (v₀ v₁ : E → ℝ) (x : E) :
    timeLinearInterp t₀ t₁ v₀ v₁ t₀ x = v₀ x := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [timeLinearInterp_apply, sub_self, zero_div, zero_mul, add_zero, div_self hne, one_mul]

/-- Function-level left-endpoint exactness of `timeLinearInterp` at $t = t_0$ when $t_0 < t_1$. -/
theorem timeLinearInterp_left_fun {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (v₀ v₁ : E → ℝ) :
    timeLinearInterp t₀ t₁ v₀ v₁ t₀ = v₀ :=
  funext (timeLinearInterp_left hlt v₀ v₁)

/-- Right-endpoint exactness of `timeLinearInterp` at $t = t_1$ when $t_0 < t_1$. -/
theorem timeLinearInterp_right {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (v₀ v₁ : E → ℝ) (x : E) :
    timeLinearInterp t₀ t₁ v₀ v₁ t₁ x = v₁ x := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [timeLinearInterp_apply, sub_self, zero_div, zero_mul, zero_add, div_self hne, one_mul]

/-- Function-level right-endpoint exactness of `timeLinearInterp` at $t = t_1$ when $t_0 < t_1$. -/
theorem timeLinearInterp_right_fun {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (v₀ v₁ : E → ℝ) :
    timeLinearInterp t₀ t₁ v₀ v₁ t₁ = v₁ :=
  funext (timeLinearInterp_right hlt v₀ v₁)

/-- Interpolating identical endpoint functions $v_0 = v_1 = v$ reproduces $v$ for $t_0 < t_1$. -/
theorem timeLinearInterp_same {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (v : E → ℝ) (t : ℝ) (x : E) :
    timeLinearInterp t₀ t₁ v v t x = v x := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [timeLinearInterp_apply]; field_simp [hne]; ring

/-- Lower convex-combination bound $\min(v_0(x), v_1(x)) \le \mathrm{Interp}(t, x)$ on
$t \in [t_0, t_1]$ when $t_0 < t_1$. -/
theorem min_le_timeLinearInterp {t₀ t₁ t : ℝ} (hlt : t₀ < t₁) (ht : t ∈ Icc t₀ t₁)
    (v₀ v₁ : E → ℝ) (x : E) :
    min (v₀ x) (v₁ x) ≤ timeLinearInterp t₀ t₁ v₀ v₁ t x := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hw₀ : 0 ≤ (t₁ - t) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht.2) hpos.le
  have hw₁ : 0 ≤ (t - t₀) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
  have hsum : (t₁ - t) / (t₁ - t₀) + (t - t₀) / (t₁ - t₀) = 1 := by
    field_simp [hpos.ne']; ring
  rw [timeLinearInterp_apply]
  calc min (v₀ x) (v₁ x)
    _ = ((t₁ - t) / (t₁ - t₀)) * min (v₀ x) (v₁ x) +
          ((t - t₀) / (t₁ - t₀)) * min (v₀ x) (v₁ x) := by rw [← add_mul, hsum, one_mul]
    _ ≤ ((t₁ - t) / (t₁ - t₀)) * v₀ x + ((t - t₀) / (t₁ - t₀)) * v₁ x :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw₀)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hw₁)

/-- Upper convex-combination bound $\mathrm{Interp}(t, x) \le \max(v_0(x), v_1(x))$ on
$t \in [t_0, t_1]$ when $t_0 < t_1$. -/
theorem timeLinearInterp_le_max {t₀ t₁ t : ℝ} (hlt : t₀ < t₁) (ht : t ∈ Icc t₀ t₁)
    (v₀ v₁ : E → ℝ) (x : E) :
    timeLinearInterp t₀ t₁ v₀ v₁ t x ≤ max (v₀ x) (v₁ x) := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hw₀ : 0 ≤ (t₁ - t) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht.2) hpos.le
  have hw₁ : 0 ≤ (t - t₀) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
  have hsum : (t₁ - t) / (t₁ - t₀) + (t - t₀) / (t₁ - t₀) = 1 := by
    field_simp [hpos.ne']; ring
  rw [timeLinearInterp_apply]
  calc ((t₁ - t) / (t₁ - t₀)) * v₀ x + ((t - t₀) / (t₁ - t₀)) * v₁ x
    _ ≤ ((t₁ - t) / (t₁ - t₀)) * max (v₀ x) (v₁ x) +
          ((t - t₀) / (t₁ - t₀)) * max (v₀ x) (v₁ x) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw₀)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hw₁)
    _ = max (v₀ x) (v₁ x) := by rw [← add_mul, hsum, one_mul]

/-- Convex-combination error propagation for `timeLinearInterp` on $t \in [t_0, t_1]$. -/
theorem abs_timeLinearInterp_sub_le {t₀ t₁ t δ₀ δ₁ : ℝ} (hlt : t₀ < t₁) (ht : t ∈ Icc t₀ t₁)
    {v₀ v₁ w₀ w₁ : E → ℝ} {x : E}
    (h₀ : |v₀ x - w₀ x| ≤ δ₀) (h₁ : |v₁ x - w₁ x| ≤ δ₁) :
    |timeLinearInterp t₀ t₁ v₀ v₁ t x - timeLinearInterp t₀ t₁ w₀ w₁ t x| ≤
      ((t₁ - t) / (t₁ - t₀)) * δ₀ + ((t - t₀) / (t₁ - t₀)) * δ₁ := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hw₀ : 0 ≤ (t₁ - t) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht.2) hpos.le
  have hw₁ : 0 ≤ (t - t₀) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
  have hdiff : timeLinearInterp t₀ t₁ v₀ v₁ t x - timeLinearInterp t₀ t₁ w₀ w₁ t x =
      ((t₁ - t) / (t₁ - t₀)) * (v₀ x - w₀ x) + ((t - t₀) / (t₁ - t₀)) * (v₁ x - w₁ x) := by
    simp only [timeLinearInterp_apply]; ring
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw₀, abs_mul, abs_of_nonneg hw₁]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ hw₀) (mul_le_mul_of_nonneg_left h₁ hw₁)

/-- Time derivative of `τ ↦ timeLinearInterp t₀ t₁ v₀ v₁ τ x` equals
$(v_1(x) - v_0(x)) / (t_1 - t_0)$. -/
theorem hasDerivAt_timeLinearInterp_left (t₀ t₁ t : ℝ) (v₀ v₁ : E → ℝ) (x : E) :
    HasDerivAt (fun τ ↦ timeLinearInterp t₀ t₁ v₀ v₁ τ x)
      ((v₁ x - v₀ x) / (t₁ - t₀)) t := by
  have hd₀ : HasDerivAt (fun τ ↦ ((t₁ - τ) / (t₁ - t₀)) * v₀ x)
      ((-1 / (t₁ - t₀)) * v₀ x) t := by
    have h1 := (((hasDerivAt_const t t₁).fun_sub (hasDerivAt_id t)).div_const (t₁ - t₀)).mul_const
      (v₀ x)
    exact h1.congr_deriv (by ring)
  have hd₁ : HasDerivAt (fun τ ↦ ((τ - t₀) / (t₁ - t₀)) * v₁ x)
      ((1 / (t₁ - t₀)) * v₁ x) t := by
    have h1 := (((hasDerivAt_id t).fun_sub (hasDerivAt_const t t₀)).div_const (t₁ - t₀)).mul_const
      (v₁ x)
    exact h1.congr_deriv (by ring)
  exact ((hd₀.fun_add hd₁).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ timeLinearInterp_apply t₀ t₁ v₀ v₁ τ x)).congr_deriv
    (by ring)

section SpatialFDeriv

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial `HasFDerivAt` linearity of `timeLinearInterp`. -/
theorem hasFDerivAt_timeLinearInterp {t₀ t₁ t : ℝ} {v₀ v₁ : E → ℝ} {v₀' v₁' : E →L[ℝ] ℝ} {x : E}
    (hv₀ : HasFDerivAt v₀ v₀' x) (hv₁ : HasFDerivAt v₁ v₁' x) :
    HasFDerivAt (timeLinearInterp t₀ t₁ v₀ v₁ t)
      (((t₁ - t) / (t₁ - t₀)) • v₀' + ((t - t₀) / (t₁ - t₀)) • v₁') x :=
  ((hv₀.const_mul ((t₁ - t) / (t₁ - t₀))).fun_add
    (hv₁.const_mul ((t - t₀) / (t₁ - t₀)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ timeLinearInterp_apply t₀ t₁ v₀ v₁ t z)

/-- Spatial differentiability of `timeLinearInterp` at $x$ from differentiability of $v_0, v_1$. -/
theorem differentiableAt_timeLinearInterp {t₀ t₁ t : ℝ} {v₀ v₁ : E → ℝ} {x : E}
    (hv₀ : DifferentiableAt ℝ v₀ x) (hv₁ : DifferentiableAt ℝ v₁ x) :
    DifferentiableAt ℝ (timeLinearInterp t₀ t₁ v₀ v₁ t) x :=
  (hasFDerivAt_timeLinearInterp hv₀.hasFDerivAt hv₁.hasFDerivAt).differentiableAt

/-- Spatial Fréchet derivative of `timeLinearInterp` is the matching linear combination of
`fderiv ℝ v₀ x` and `fderiv ℝ v₁ x`. -/
theorem fderiv_timeLinearInterp {t₀ t₁ t : ℝ} {v₀ v₁ : E → ℝ} {x : E}
    (hv₀ : DifferentiableAt ℝ v₀ x) (hv₁ : DifferentiableAt ℝ v₁ x) :
    fderiv ℝ (timeLinearInterp t₀ t₁ v₀ v₁ t) x =
      ((t₁ - t) / (t₁ - t₀)) • fderiv ℝ v₀ x + ((t - t₀) / (t₁ - t₀)) • fderiv ℝ v₁ x :=
  (hasFDerivAt_timeLinearInterp hv₀.hasFDerivAt hv₁.hasFDerivAt).fderiv

end SpatialFDeriv
end TimeLinearInterp
end BackwardGridAndInterpolation

/-! ### 4. Terminal-Cost Monotonicity and $1$-Lipschitz Stability -/

section TerminalLipschitz

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Monotonicity of `localBellmanValue` with respect to terminal cost on $\Omega$. -/
theorem localBellmanValue_mono_terminal {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c₁ c₂ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    (hne₁ : (admissibleCostSet f g Ω c R c₁ t₀ t₁ x).Nonempty)
    (hbdd₁ : BddBelow (admissibleCostSet f g Ω c R c₁ t₀ t₁ x)) (hle : ∀ z ∈ Ω, c₁ z ≤ c₂ z) :
    localBellmanValue f g Ω c R c₁ t₀ t₁ x ≤ localBellmanValue f g Ω c R c₂ t₀ t₁ x := by
  refine le_localBellmanValue (nonempty_admissibleCostSet_iff.mpr
    (nonempty_admissibleCostSet_iff.mp hne₁)) fun u y hadm ↦ ?_
  have hv₁ := localBellmanValue_le_of_admissible hbdd₁ hadm
  rw [bolzaStageCost_apply] at hv₁ ⊢; linarith [hle _ hadm.terminal_mem]

/-- Transfer of `BddBelow` between terminal costs within uniform distance $\delta$ on $\Omega$. -/
theorem bddBelow_admissibleCostSet_of_abs_sub_le {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c₁ c₂ : E → ℝ} {t₀ t₁ δ : ℝ} {x : E}
    (hbdd₁ : BddBelow (admissibleCostSet f g Ω c R c₁ t₀ t₁ x)) (hδ : ∀ z ∈ Ω, |c₁ z - c₂ z| ≤ δ) :
    BddBelow (admissibleCostSet f g Ω c R c₂ t₀ t₁ x) := by
  obtain ⟨B, hB⟩ := hbdd₁; refine ⟨B - δ, fun J hJ ↦ ?_⟩
  obtain ⟨u, y, hadm, rfl⟩ := mem_admissibleCostSet_iff.mp hJ
  have hJ₁ : B ≤ bolzaStageCost c R c₁ t₀ t₁ u y := hB (bolzaStageCost_mem_admissibleCostSet hadm)
  have hterm : c₁ (y t₁) - c₂ (y t₁) ≤ δ := (le_abs_self _).trans (hδ _ hadm.terminal_mem)
  rw [bolzaStageCost_apply] at hJ₁ ⊢; linarith

private lemma localBellmanValue_sub_le_of_terminal_sub_le
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c₁ c₂ : E → ℝ} {t₀ t₁ δ : ℝ} {x : E}
    (hne₂ : (admissibleCostSet f g Ω c R c₂ t₀ t₁ x).Nonempty)
    (hbdd₁ : BddBelow (admissibleCostSet f g Ω c R c₁ t₀ t₁ x))
    (hsub : ∀ z ∈ Ω, c₁ z - c₂ z ≤ δ) :
    localBellmanValue f g Ω c R c₁ t₀ t₁ x - localBellmanValue f g Ω c R c₂ t₀ t₁ x ≤ δ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, y, hadm, hlt⟩ := exists_admissible_lt_localBellmanValue_add hne₂ hε
  have hv₁ := localBellmanValue_le_of_admissible hbdd₁ hadm
  have hterm := hsub _ hadm.terminal_mem
  rw [bolzaStageCost_apply] at hv₁ hlt; linarith

/-- **$1$-Lipschitz continuity of the local Bellman value with respect to the terminal cost.** -/
theorem abs_localBellmanValue_sub_le {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c₁ c₂ : E → ℝ} {t₀ t₁ δ : ℝ} {x : E}
    (hne₁ : (admissibleCostSet f g Ω c R c₁ t₀ t₁ x).Nonempty)
    (hbdd₁ : BddBelow (admissibleCostSet f g Ω c R c₁ t₀ t₁ x))
    (hδ : ∀ z ∈ Ω, |c₁ z - c₂ z| ≤ δ) :
    |localBellmanValue f g Ω c R c₁ t₀ t₁ x - localBellmanValue f g Ω c R c₂ t₀ t₁ x| ≤ δ := by
  have hne₂ : (admissibleCostSet f g Ω c R c₂ t₀ t₁ x).Nonempty :=
    nonempty_admissibleCostSet_iff.mpr (nonempty_admissibleCostSet_iff.mp hne₁)
  have hbdd₂ : BddBelow (admissibleCostSet f g Ω c R c₂ t₀ t₁ x) :=
    bddBelow_admissibleCostSet_of_abs_sub_le hbdd₁ hδ
  rw [abs_sub_le_iff]
  exact ⟨localBellmanValue_sub_le_of_terminal_sub_le hne₂ hbdd₁
      (fun z hz ↦ (le_abs_self _).trans (hδ z hz)),
    localBellmanValue_sub_le_of_terminal_sub_le hne₁ hbdd₂
      (fun z hz ↦ (le_abs_self _).trans (by rw [abs_sub_comm]; exact hδ z hz))⟩

end TerminalLipschitz

/-! ### 5. Domain-Authentic Value and Backward-Grid Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Exact nontrivial value-function evaluation on `EuclideanSpace ℝ (Fin 2)` over $[0, 1]$:
$v^*(0, x) = \|x\|^2 / 2$ (strictly below the uncontrolled cost $\|x\|^2$ for $x \ne 0$). -/
theorem optimalValueFun_integrator_euclidean_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    optimalValueFun (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ
      (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) 1 0 x = ‖x‖ ^ 2 / 2 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let idE2 : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
  have hadm_opt := isAdmissibleControlTrajOn_integrator_euclidean_fin2 x
  have hbdd : BddBelow (admissibleCostSet (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
      (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2) 0 1 x) :=
    bddBelow_admissibleCostSet x (fun _ _ _ _ ↦ le_rfl)
      (fun _ _ v ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity)
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact sq_nonneg ‖z‖⟩
  rw [optimalValueFun_def]
  refine le_antisymm ?_ ?_
  · refine (localBellmanValue_le_of_admissible hbdd hadm_opt).trans_eq ?_
    have hnorm_half : ‖(-1 / 2 : ℝ) • x‖ ^ 2 = ‖x‖ ^ 2 / 4 := by
      rw [norm_smul, Real.norm_eq_abs]; norm_num; ring
    have hnorm_end : ‖(1 - (1 : ℝ) / 2) • x‖ ^ 2 = ‖x‖ ^ 2 / 4 := by
      rw [norm_smul, Real.norm_eq_abs]; norm_num; ring
    simp only [bolzaStageCost_apply, quadControlRunningCost_apply, Pi.zero_apply, zero_add,
      idE2, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hnorm_half, hnorm_end,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  · refine le_localBellmanValue ⟨_, bolzaStageCost_mem_admissibleCostSet hadm_opt⟩
      fun u y hadm ↦ ?_
    have hy1 : y 1 = x + ∫ s in (0 : ℝ)..1, u s := by
      simpa [controlAffineRHS_apply, idE2] using hadm.eq_add_integral 1 ⟨zero_le_one, le_rfl⟩
    have hx_sub : x = y 1 - ∫ s in (0 : ℝ)..1, u s := eq_sub_of_add_eq hy1.symm
    have htri : ‖x‖ ≤ ‖y 1‖ + ∫ s in (0 : ℝ)..1, ‖u s‖ :=
      calc ‖x‖ = ‖y 1 - ∫ s in (0 : ℝ)..1, u s‖ := by rw [hx_sub]
        _ ≤ ‖y 1‖ + ‖∫ s in (0 : ℝ)..1, u s‖ := norm_sub_le _ _
        _ ≤ ‖y 1‖ + ∫ s in (0 : ℝ)..1, ‖u s‖ :=
            add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    have hu_int : IntervalIntegrable (fun s ↦ ‖u s‖) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (integrableOn_norm_of_memLp_two hadm.memLp_control)
    have hu2_int : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (hadm.memLp_control.integrable_norm_pow (by norm_num))
    have hquad_u : ‖x‖ * (∫ s in (0 : ℝ)..1, ‖u s‖) - ‖x‖ ^ 2 / 4 ≤
        ∫ s in (0 : ℝ)..1, ‖u s‖ ^ 2 := by
      have hlhs_int : IntervalIntegrable (fun s ↦ ‖x‖ * ‖u s‖ - ‖x‖ ^ 2 / 4) volume 0 1 :=
        (hu_int.const_mul ‖x‖).sub intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on zero_le_one hlhs_int hu2_int fun s _ ↦
        show ‖x‖ * ‖u s‖ - ‖x‖ ^ 2 / 4 ≤ ‖u s‖ ^ 2 by nlinarith [sq_nonneg (‖u s‖ - ‖x‖ / 2)]
      rwa [intervalIntegral.integral_sub (hu_int.const_mul ‖x‖) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, one_mul] at hmono
    have hquad_y : ‖x‖ * ‖y 1‖ - ‖x‖ ^ 2 / 4 ≤ ‖y 1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖y 1‖ - ‖x‖ / 2)]
    have hcost_eq : bolzaStageCost (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2)
        0 1 u y = (∫ s in (0 : ℝ)..1, ‖u s‖ ^ 2) + ‖y 1‖ ^ 2 := by
      simp [bolzaStageCost_apply, quadControlRunningCost_apply, idE2]
    rw [hcost_eq]
    nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr htri)]

/-- Multi-step backward Bellman evaluation on the 3-point equidistant grid $t_k = k / 2$
($k \in \mathrm{Fin}\,3$) on `EuclideanSpace ℝ (Fin 2)` recovers $v^*(0, x) = \|x\|^2 / 2$. -/
theorem exactBackwardBellman_integrator_euclidean_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    exactBackwardBellman
      (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ
      (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
      (fun k : Fin 3 ↦ (k : ℝ) / 2) 0 x = ‖x‖ ^ 2 / 2 := by
  have hmono : Monotone (fun k : Fin 3 ↦ (k : ℝ) / 2) := fun _ _ hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le_two
  have hlast : ((Fin.last 2 : Fin 3) : ℝ) / 2 = 1 := by norm_num
  rw [exactBackwardBellman_eq_optimalValueFun_univ (f := 0) (c := 0) (L_f := 0) (L_g := 0) (T := 1)
    hmono hlast continuous_const continuous_const
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    continuous_const continuous_const (fun _ _ _ ↦ le_rfl)
    (fun _ _ v ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact sq_nonneg ‖z‖⟩]
  have ht0 : ((0 : Fin 3) : ℝ) / 2 = 0 := by norm_num
  rw [ht0]
  exact optimalValueFun_integrator_euclidean_fin2 x

/-- Sharpness witness for `abs_localBellmanValue_sub_le` on `EuclideanSpace ℝ (Fin 2)`
attaining $|\tilde v_1(x) - \tilde v_2(x)| = \delta$ for every $\delta \ge 0$. -/
theorem abs_localBellmanValue_sub_eq_euclidean_fin2
    (x : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 ≤ δ) :
    |localBellmanValue
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + δ) 0 1 x -
      localBellmanValue
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ
        (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) 0 1 x| = δ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let idE2 : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
  have hv2 : localBellmanValue (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
      (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2) 0 1 x = ‖x‖ ^ 2 / 2 := by
    rw [← optimalValueFun_def]; exact optimalValueFun_integrator_euclidean_fin2 x
  have hadm_opt := isAdmissibleControlTrajOn_integrator_euclidean_fin2 x
  have hbdd1 : BddBelow (admissibleCostSet (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
      (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2 + δ) 0 1 x) :=
    bddBelow_admissibleCostSet x (fun _ _ _ _ ↦ le_rfl)
      (fun _ _ v ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity)
      ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩
  have hbdd2 : BddBelow (admissibleCostSet (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
      (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2) 0 1 x) :=
    bddBelow_admissibleCostSet x (fun _ _ _ _ ↦ le_rfl)
      (fun _ _ v ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity)
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact sq_nonneg ‖z‖⟩
  have hv1 : localBellmanValue (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
      (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2 + δ) 0 1 x = ‖x‖ ^ 2 / 2 + δ := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨u, y, hadm, hlt⟩ := exists_admissible_lt_localBellmanValue_add
        ⟨_, bolzaStageCost_mem_admissibleCostSet hadm_opt⟩ hε
      have hv1_le := localBellmanValue_le_of_admissible hbdd1 hadm
      rw [hv2] at hlt; rw [bolzaStageCost_apply] at hv1_le hlt; linarith
    · refine le_localBellmanValue ⟨_, bolzaStageCost_mem_admissibleCostSet hadm_opt⟩
        fun u y hadm ↦ ?_
      have hv2_le := localBellmanValue_le_of_admissible hbdd2 hadm
      rw [hv2] at hv2_le; rw [bolzaStageCost_apply] at hv2_le ⊢; linarith
  change |localBellmanValue (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
      (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2 + δ) 0 1 x -
    localBellmanValue (0 : ℝ → E2 → E2) (fun _ _ ↦ idE2) Set.univ
      (0 : ℝ → E2 → ℝ) (fun _ ↦ idE2) (fun z : E2 ↦ ‖z‖ ^ 2) 0 1 x| = δ
  rw [hv1, hv2, add_sub_cancel_left, abs_of_nonneg hδ]

end Witnesses

end Papers.arxiv_2104_06108
