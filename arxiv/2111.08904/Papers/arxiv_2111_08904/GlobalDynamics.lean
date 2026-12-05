module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Ayers, Dmitry Dmitrishin, Ami
   Radunskaya, Alexander Stokolos, Constantine Stokolos, "Search for Invariant Sets of the
   Generalized Tent Map", arXiv:2111.08904, https://arxiv.org/abs/2111.08904. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_2111_08904.TentControl

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Global Dynamics of the Controlled Generalized Tent Map

This module establishes the global trajectory behavior, invariant and attracting intervals,
$\omega$-limit sets, cycle stabilization theorems, and counterexamples to the un-repaired global
statements for the two-term predictive control system
`Papers.arxiv_2111_08904.tentControlMap` (`arXiv:2111.08904`, Section 2):

1. **Midpoint positive-multiplier regime ($\vartheta = \mathrm{posParamMid}\ H\ T$)**:
   exact absorption to $0$ in one step for $x_0 \le 0$ and in two steps for $1 \le x_0$,
   trichotomy/dichotomy for $x_0 \in (0, 1)$ (either staying in $(0, 1)$ forever or eventually
   hitting $0$, and landing in $[0, 1]$ for all $k \ge 3$ when exiting $(0, 1)$ at step $1$),
   together with an explicit $k = 2$ counterexample at $H = 2, T = 1, x_0 = 5 / 8$.
2. **Lower positive-multiplier regime
   ($\mathrm{posParamLower}\ H\ T < \vartheta < \mathrm{posParamMid}\ H\ T$)**:
   geometric contraction toward $0$ on $(-\infty, 0]$ and $[1, \infty)$, and convergence to $0$ or
   permanent confinement in $(0, 1)$ for $x_0 \in (0, 1)$.
3. **Upper positive-multiplier regime
   ($\mathrm{posParamMid}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$)**:
   positive invariance of $[-H^2 + H/2, H/2]$, finite-time entry into $[-H^2 + H/2, H/2]$ from
   every initial state $x_0 \in \mathbb{R}$, and frequent returns to $[0, H/2]$.
4. **Global theorem for positive multipliers and counterexamples**:
   boundedness of all orbits, $\omega$-limit inclusion in $[-H^2 + H/2, H/2]$, nonemptiness of
   $\omega(x_0) \cap [0, H/2]$, sharper $\omega$-limit inclusion in $[0, H/2]$ when
   $\vartheta \le \mathrm{posParamMid}\ H\ T$, local asymptotic stability of positive-multiplier
   cycles of `genTentMap H`, and three counterexamples refuting the un-repaired endpoint stability,
   $\omega$-limit containment in $[0, H/2]$, and spurious-cycle stability claims.
5. **Negative-multiplier regime**:
   divergence to $-\infty$ from $(-\infty, 0)$, positive invariance of $[0, H/2]$ and stability
   of negative-multiplier cycles of `genTentMap H` for
   $\mathrm{negParamLower}\ H\ T < \vartheta \le \mathrm{negParamMid}\ H\ T$, and a spurious
   period-$2$ cycle counterexample at $H = 3, T = 2, \vartheta = 22 / 25$.

## Main declarations

* `Papers.arxiv_2111_08904.tentControlMap_posParamMid_nonpos`,
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_ge_one`,
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_mem_Ioo`,
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_mem_Ioo_ge_three`,
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_exit_counterexample`.
* `Papers.arxiv_2111_08904.tendsto_tentControlMap_lowerPos_nonpos`,
  `Papers.arxiv_2111_08904.tendsto_tentControlMap_lowerPos_ge_one`,
  `Papers.arxiv_2111_08904.tentControlMap_lowerPos_mem_Ioo`.
* `Papers.arxiv_2111_08904.tentControlMap_upperPos_mapsTo`,
  `Papers.arxiv_2111_08904.tentControlMap_upperPos_invariant`,
  `Papers.arxiv_2111_08904.tentControlMap_upperPos_eventually_mem`,
  `Papers.arxiv_2111_08904.tentControlMap_upperPos_frequently_mem_Icc`.
* `Papers.arxiv_2111_08904.tentControlMap_posParam_bounded_and_omegaLimit`,
  `Papers.arxiv_2111_08904.tentControl_posUpper_endpoint_counterexample`,
  `Papers.arxiv_2111_08904.tentControl_posUpper_omegaLimit_counterexample`,
  `Papers.arxiv_2111_08904.tentControl_pos_spurious_cycle_counterexample`.
* `Papers.arxiv_2111_08904.tendsto_tentControlMap_negParam_atBot`,
  `Papers.arxiv_2111_08904.tentControlMap_negParam_mapsTo`,
  `Papers.arxiv_2111_08904.tentControlMap_negParam_invariant_and_stable`,
  `Papers.arxiv_2111_08904.tentControl_neg_spurious_cycle_counterexample`.

## Source correspondence

Corresponds to `Tent.tex` (`arXiv:2111.08904`),
Section `\label{sec:ControlSystem}`:
* Lemma `\label{l2}`:
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_nonpos`,
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_ge_one`,
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_mem_Ioo`,
  `Papers.arxiv_2111_08904.tentControlMap_posParamMid_mem_Ioo_ge_three`.
* Lemma `\label{l3}`:
  `Papers.arxiv_2111_08904.tendsto_tentControlMap_lowerPos_nonpos`,
  `Papers.arxiv_2111_08904.tendsto_tentControlMap_lowerPos_ge_one`,
  `Papers.arxiv_2111_08904.tentControlMap_lowerPos_mem_Ioo`.
* Lemma `\label{l4}`:
  `Papers.arxiv_2111_08904.tentControlMap_upperPos_mapsTo`,
  `Papers.arxiv_2111_08904.tentControlMap_upperPos_invariant`,
  `Papers.arxiv_2111_08904.tentControlMap_upperPos_eventually_mem`,
  `Papers.arxiv_2111_08904.tentControlMap_upperPos_frequently_mem_Icc`.
* Theorem `\label{t2}`:
  `Papers.arxiv_2111_08904.tentControlMap_posParam_bounded_and_omegaLimit`.
* Lemma `\label{l5}`:
  `Papers.arxiv_2111_08904.tendsto_tentControlMap_negParam_atBot`.
* Lemma `\label{l6}`:
  `Papers.arxiv_2111_08904.tentControlMap_negParam_mapsTo`.
* Theorem `\label{t3}`:
  `Papers.arxiv_2111_08904.tentControlMap_negParam_invariant_and_stable`.

## Formalization Notes

1. In Lemma `\label{l2}`, the third clause claims $\{F^{(k)}(x_0)\}_{k=2}^{\infty} \in [0, 1]$
   for all $x_0 \in (0, 1)$, whereas at $H = 2, T = 1, \vartheta = 2, x_0 = 5/8 \in (0, 1)$ one
   has $F(5/8) = 1$ and $F^{(2)}(5/8) = -2 \notin [0, 1]$, with $F^{(k)}(5/8) = 0 \in [0, 1]$
   for all $k \ge 3$ (`Papers.arxiv_2111_08904.tentControlMap_posParamMid_exit_counterexample`).
2. In Theorem `\label{t2}`, the upper endpoint $\vartheta = \frac{H^T + 1/H}{H^T - 1}$ is
   included, where cycles can have multiplier $-1$ and lose local asymptotic stability, and for
   $\frac{H^T}{H^T - 1} < \vartheta \le \frac{H^T + 1/H}{H^T - 1}$ the $\omega$-limit set is
   contained in $[-H^2 + H/2, H/2]$ rather than $[0, H/2]$
   (`Papers.arxiv_2111_08904.tentControl_posUpper_endpoint_counterexample`,
   `Papers.arxiv_2111_08904.tentControl_posUpper_omegaLimit_counterexample`).
3. In Theorems `\label{t2}` and `\label{t3}`, the cycle stability clauses quantify over $T$-cycles
   of the controlled system rather than $T$-cycles of `genTentMap H`; spurious controlled $T$-cycles
   with $\mu > 0$ or $\mu < 0$ can be unstable
   (`Papers.arxiv_2111_08904.tentControl_pos_spurious_cycle_counterexample`,
   `Papers.arxiv_2111_08904.tentControl_neg_spurious_cycle_counterexample`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2111_08904

private lemma two_le_pow_of_two_le {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T) :
    2 ≤ H ^ T := by
  calc (2 : ℝ) ≤ H := hH
    _ = H ^ 1 := (pow_one H).symm
    _ ≤ H ^ T := pow_le_pow_right₀ (by linarith) hT

private lemma tentControlMap_le_half {H : ℝ} (hH : 0 ≤ H) (T : ℕ) (ϑ x : ℝ) :
    tentControlMap H T ϑ x ≤ H / 2 := by
  rw [tentControlMap_apply]
  exact genTentMap_le_half hH _

private lemma tentControlMap_mem_Icc_of_arg_mem_Icc {H : ℝ} (hH : 0 < H) (T : ℕ) (ϑ x : ℝ)
    (h0 : 0 ≤ tentControlArg H T ϑ x) (h1 : tentControlArg H T ϑ x ≤ 1) :
    tentControlMap H T ϑ x ∈ Set.Icc 0 (H / 2) := by
  refine ⟨?_, tentControlMap_le_half hH.le T ϑ x⟩
  rw [tentControlMap_apply]
  exact (genTentMap_nonneg_iff hH).mpr ⟨h0, h1⟩

/-! ### Section 1: Midpoint positive-multiplier regime -/

section MidpointPositiveRegime

private lemma tentControlMap_posParamMid_nonpos_one {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {x : ℝ} (hx : x ≤ 0) :
    tentControlMap H T (posParamMid H T) x = 0 := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : H ^ T - 1 ≠ 0 := by linarith
  have hiter : (genTentMap H)^[T] x = H ^ T * x :=
    iterate_genTentMap_of_nonpos (by linarith) hx T
  have harg : tentControlArg H T (posParamMid H T) x = 0 := by
    rw [tentControlArg_apply, posParamMid_apply, hiter]
    field_simp [hsub]
    ring
  rw [tentControlMap_apply, harg, genTentMap_zero]

/-- For $\vartheta = \mathrm{posParamMid}\ H\ T$ with $H \ge 2$ and $T \ge 1$, every initial
state $x_0 \le 0$ maps to $0$ in one step and stays at $0$ for all iterates $k \ge 1$. -/
theorem tentControlMap_posParamMid_nonpos {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    tentControlMap H T (posParamMid H T) x₀ = 0 ∧
      ∀ k : ℕ, 1 ≤ k → (tentControlMap H T (posParamMid H T))^[k] x₀ = 0 := by
  have h1 : tentControlMap H T (posParamMid H T) x₀ = 0 :=
    tentControlMap_posParamMid_nonpos_one hH hT hx₀
  have hzero : ∀ m : ℕ, (tentControlMap H T (posParamMid H T))^[m] 0 = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      exact tentControlMap_posParamMid_nonpos_one hH hT le_rfl
  refine ⟨h1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Function.iterate_succ_apply, h1, hzero m]

/-- For $\vartheta = \mathrm{posParamMid}\ H\ T$ with $H \ge 2$ and $T \ge 1$, every initial
state $x_0 \ge 1$ maps strictly below $0$ at step $1$ and hits $0$ for all iterates $k \ge 2$. -/
theorem tentControlMap_posParamMid_ge_one {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    tentControlMap H T (posParamMid H T) x₀ < 0 ∧
      ∀ k : ℕ, 2 ≤ k → (tentControlMap H T (posParamMid H T))^[k] x₀ = 0 := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  have hiter : (genTentMap H)^[T] x₀ = H ^ T * (1 - x₀) :=
    iterate_genTentMap_of_ge_one (by linarith) hx₀ hT
  have harg_eq : tentControlArg H T (posParamMid H T) x₀ = H ^ T * (2 * x₀ - 1) / (H ^ T - 1) := by
    rw [tentControlArg_apply, posParamMid_apply, hiter]
    field_simp [hsub.ne']
    ring
  have harg_gt : 1 < tentControlArg H T (posParamMid H T) x₀ := by
    rw [harg_eq, one_lt_div hsub]
    nlinarith
  have h1 : tentControlMap H T (posParamMid H T) x₀ < 0 := by
    rw [tentControlMap_apply, genTentMap_of_half_le (by linarith)]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  refine ⟨h1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact (tentControlMap_posParamMid_nonpos hH hT h1.le).2 m (by omega)

private lemma tentControlMap_posParamMid_not_mem_Ioo_ge_three {H : ℝ} (hH : 2 ≤ H)
    {T : ℕ} (hT : 0 < T) {x₀ : ℝ}
    (h1 : tentControlMap H T (posParamMid H T) x₀ ∉ Set.Ioo 0 1) :
    ∀ k : ℕ, 3 ≤ k → (tentControlMap H T (posParamMid H T))^[k] x₀ ∈ Set.Icc 0 1 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hmem : (tentControlMap H T (posParamMid H T))^[m]
      (tentControlMap H T (posParamMid H T) x₀) = 0 := by
    rcases not_and_or.mp h1 with hle | hge
    · exact (tentControlMap_posParamMid_nonpos hH hT (not_lt.mp hle)).2 m (by omega)
    · exact (tentControlMap_posParamMid_ge_one hH hT (not_lt.mp hge)).2 m (by omega)
  rw [hmem]
  exact ⟨le_rfl, zero_le_one⟩

/-- Repaired third clause for $\vartheta = \mathrm{posParamMid}\ H\ T$: for $x_0 \in (0, 1)$,
either the forward orbit remains in $(0, 1)$ for all $k \ge 1$, or it eventually hits $0$ and
remains $0$ for all $k > k_0$. -/
theorem tentControlMap_posParamMid_mem_Ioo {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {x₀ : ℝ} (_hx₀ : x₀ ∈ Set.Ioo 0 1) :
    (∀ k : ℕ, 1 ≤ k → (tentControlMap H T (posParamMid H T))^[k] x₀ ∈ Set.Ioo 0 1) ∨
      (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ < k →
        (tentControlMap H T (posParamMid H T))^[k] x₀ = 0) := by
  classical
  by_cases hall :
      ∀ k : ℕ, 1 ≤ k → (tentControlMap H T (posParamMid H T))^[k] x₀ ∈ Set.Ioo 0 1
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨m, hm1, hm_not⟩ := hall
    rcases not_and_or.mp hm_not with hle | hge
    · refine Or.inr ⟨m, hm1, fun k hk ↦ ?_⟩
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + m := ⟨k - m, by omega⟩
      rw [Function.iterate_add_apply]
      exact (tentControlMap_posParamMid_nonpos hH hT (not_lt.mp hle)).2 d (by omega)
    · refine Or.inr ⟨m + 1, by omega, fun k hk ↦ ?_⟩
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + m := ⟨k - m, by omega⟩
      rw [Function.iterate_add_apply]
      exact (tentControlMap_posParamMid_ge_one hH hT (not_lt.mp hge)).2 d (by omega)

/-- When $x_0 \in (0, 1)$ and the first controlled iterate at
$\vartheta = \mathrm{posParamMid}\ H\ T$ exits $(0, 1)$, all iterates from $k \ge 3$ onward lie
in $[0, 1]$. -/
theorem tentControlMap_posParamMid_mem_Ioo_ge_three {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {x₀ : ℝ} (_hx₀ : x₀ ∈ Set.Ioo 0 1)
    (h1 : tentControlMap H T (posParamMid H T) x₀ ∉ Set.Ioo 0 1) :
    ∀ k : ℕ, 3 ≤ k → (tentControlMap H T (posParamMid H T))^[k] x₀ ∈ Set.Icc 0 1 :=
  tentControlMap_posParamMid_not_mem_Ioo_ge_three hH hT h1

/-- Counterexample showing that at $H = 2, T = 1, \vartheta = \mathrm{posParamMid}\ 2\ 1 = 2$,
the point $x_0 = 5 / 8 \in (0, 1)$ has second iterate $-2 \notin [0, 1]$. -/
theorem tentControlMap_posParamMid_exit_counterexample :
    (5 / 8 : ℝ) ∈ Set.Ioo 0 1 ∧
      (tentControlMap 2 1 (posParamMid 2 1))^[2] (5 / 8) = -2 ∧
      (-2 : ℝ) ∉ Set.Icc 0 1 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    tentControlMap_apply, tentControlArg_apply, posParamMid_apply, genTentMap_apply]
  norm_num

end MidpointPositiveRegime

/-! ### Section 2: Lower positive-multiplier regime -/

section LowerPositiveRegime

private lemma lowerPos_contraction_bounds {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamMid H T) :
    0 < H * (H ^ T - ϑ * (H ^ T - 1)) ∧ H * (H ^ T - ϑ * (H ^ T - 1)) < 1 := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  rw [posParamLower_apply, div_lt_iff₀ hsub] at hlo
  rw [posParamMid_apply, lt_div_iff₀ hsub] at hhi
  have hpos : 0 < H ^ T - ϑ * (H ^ T - 1) := by linarith
  have hlt : H ^ T - ϑ * (H ^ T - 1) < 1 / H := by linarith
  refine ⟨mul_pos (by linarith) hpos, ?_⟩
  calc H * (H ^ T - ϑ * (H ^ T - 1))
      < H * (1 / H) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = 1 := mul_one_div_cancel (by linarith)

private lemma tentControlMap_lowerPos_nonpos_step {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamMid H T)
    {x : ℝ} (hx : x ≤ 0) :
    tentControlMap H T ϑ x = (H * (H ^ T - ϑ * (H ^ T - 1))) * x ∧
      tentControlMap H T ϑ x ≤ 0 := by
  obtain ⟨hα_pos, _⟩ := lowerPos_contraction_bounds hH hT hlo hhi
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  rw [posParamMid_apply, lt_div_iff₀ hsub] at hhi
  have hiter : (genTentMap H)^[T] x = H ^ T * x :=
    iterate_genTentMap_of_nonpos (by linarith) hx T
  have harg_eq : tentControlArg H T ϑ x = (H ^ T - ϑ * (H ^ T - 1)) * x := by
    rw [tentControlArg_apply, hiter]
    ring
  have harg_nonpos : tentControlArg H T ϑ x ≤ 0 := by
    rw [harg_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hx
  have hfx : tentControlMap H T ϑ x = (H * (H ^ T - ϑ * (H ^ T - 1))) * x := by
    rw [tentControlMap_apply, genTentMap_of_le_half (by linarith), harg_eq]
    ring
  exact ⟨hfx, hfx ▸ mul_nonpos_of_nonneg_of_nonpos hα_pos.le hx⟩

/-- In the lower positive-multiplier regime
$\mathrm{posParamLower}\ H\ T < \vartheta < \mathrm{posParamMid}\ H\ T$, every orbit starting at
$x_0 \le 0$ converges to $0$. -/
theorem tendsto_tentControlMap_lowerPos_nonpos {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamMid H T)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    Tendsto (fun k ↦ (tentControlMap H T ϑ)^[k] x₀) atTop (𝓝 0) := by
  obtain ⟨hα_pos, hα_lt⟩ := lowerPos_contraction_bounds hH hT hlo hhi
  set α : ℝ := H * (H ^ T - ϑ * (H ^ T - 1))
  have horb : ∀ k : ℕ, (tentControlMap H T ϑ)^[k] x₀ = α ^ k * x₀ ∧
      (tentControlMap H T ϑ)^[k] x₀ ≤ 0 := by
    intro k
    induction k with
    | zero => simp [hx₀]
    | succ k ih =>
      obtain ⟨hstep, hnonpos⟩ := tentControlMap_lowerPos_nonpos_step hH hT hlo hhi ih.2
      rw [Function.iterate_succ_apply']
      refine ⟨?_, hnonpos⟩
      rw [hstep, ih.1]
      ring
  have hlim : Tendsto (fun k : ℕ ↦ α ^ k * x₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt).mul_const x₀
  exact hlim.congr fun k ↦ (horb k).1.symm

/-- In the lower positive-multiplier regime
$\mathrm{posParamLower}\ H\ T < \vartheta < \mathrm{posParamMid}\ H\ T$, every orbit starting at
$x_0 \ge 1$ enters $(-\infty, 0)$ at step $1$ and converges to $0$. -/
theorem tendsto_tentControlMap_lowerPos_ge_one {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamMid H T)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    Tendsto (fun k ↦ (tentControlMap H T ϑ)^[k] x₀) atTop (𝓝 0) := by
  have h1_lt : 1 < ϑ := lt_trans (one_lt_posParamLower hH hT) hlo
  have hHT := two_le_pow_of_two_le hH hT
  have hiter : (genTentMap H)^[T] x₀ = H ^ T * (1 - x₀) :=
    iterate_genTentMap_of_ge_one (by linarith) hx₀ hT
  have harg_eq : tentControlArg H T ϑ x₀ = x₀ + (ϑ - 1) * (x₀ + H ^ T * (x₀ - 1)) := by
    rw [tentControlArg_apply, hiter]
    ring
  have hpos_term : 0 < (ϑ - 1) * (x₀ + H ^ T * (x₀ - 1)) :=
    mul_pos (by linarith) (by nlinarith)
  have harg_gt : 1 < tentControlArg H T ϑ x₀ := by linarith
  have hf_neg : tentControlMap H T ϑ x₀ < 0 := by
    rw [tentControlMap_apply, genTentMap_of_half_le (by linarith)]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hshift := tendsto_tentControlMap_lowerPos_nonpos hH hT hlo hhi hf_neg.le
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [Function.iterate_succ_apply] using hshift

/-- In the lower positive-multiplier regime
$\mathrm{posParamLower}\ H\ T < \vartheta < \mathrm{posParamMid}\ H\ T$, every orbit starting in
$(0, 1)$ either converges to $0$ or remains in $(0, 1)$ for all $k \ge 1$. -/
theorem tentControlMap_lowerPos_mem_Ioo {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamLower H T < ϑ) (hhi : ϑ < posParamMid H T)
    {x₀ : ℝ} (_hx₀ : x₀ ∈ Set.Ioo 0 1) :
    Tendsto (fun k ↦ (tentControlMap H T ϑ)^[k] x₀) atTop (𝓝 0) ∨
      (∀ k : ℕ, 1 ≤ k → (tentControlMap H T ϑ)^[k] x₀ ∈ Set.Ioo 0 1) := by
  classical
  by_cases hall : ∀ k : ℕ, 1 ≤ k → (tentControlMap H T ϑ)^[k] x₀ ∈ Set.Ioo 0 1
  · exact Or.inr hall
  · refine Or.inl ?_
    push Not at hall
    obtain ⟨k₀, _, hk₀_not⟩ := hall
    have hshift :
        Tendsto (fun m : ℕ ↦ (tentControlMap H T ϑ)^[m] ((tentControlMap H T ϑ)^[k₀] x₀))
          atTop (𝓝 0) := by
      rcases not_and_or.mp hk₀_not with hle | hge
      · exact tendsto_tentControlMap_lowerPos_nonpos hH hT hlo hhi (not_lt.mp hle)
      · exact tendsto_tentControlMap_lowerPos_ge_one hH hT hlo hhi (not_lt.mp hge)
    rw [← tendsto_add_atTop_iff_nat k₀]
    simpa [Function.iterate_add_apply] using hshift

end LowerPositiveRegime

/-! ### Section 3: Upper positive-multiplier regime -/

section UpperPositiveRegime

private lemma upperPos_expansion_bounds {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T) :
    0 < ϑ * (H ^ T - 1) - H ^ T ∧ ϑ * (H ^ T - 1) - H ^ T < 1 / H := by
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  rw [posParamMid_apply, div_lt_iff₀ hsub] at hlo
  rw [posParamUpper_apply, lt_div_iff₀ hsub] at hhi
  exact ⟨by linarith, by linarith⟩

private lemma upperPos_nonpos_step {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T)
    {x : ℝ} (hx : x ≤ 0) :
    tentControlMap H T ϑ x ∈ Set.Icc 0 (H / 2) ∨
      (x + H < tentControlMap H T ϑ x ∧ tentControlMap H T ϑ x ≤ 0) := by
  obtain ⟨hβ_pos, hβ_lt⟩ := upperPos_expansion_bounds hH hT hlo hhi
  set β : ℝ := ϑ * (H ^ T - 1) - H ^ T
  have hiter : (genTentMap H)^[T] x = H ^ T * x :=
    iterate_genTentMap_of_nonpos (by linarith) hx T
  have harg_eq : tentControlArg H T ϑ x = β * (-x) := by
    rw [tentControlArg_apply, hiter]
    dsimp only [β]
    ring
  have harg_nn : 0 ≤ tentControlArg H T ϑ x := by
    rw [harg_eq]
    exact mul_nonneg hβ_pos.le (by linarith)
  by_cases harg_le : tentControlArg H T ϑ x ≤ 1
  · exact Or.inl (tentControlMap_mem_Icc_of_arg_mem_Icc (by linarith) T ϑ x harg_nn harg_le)
  · refine Or.inr ⟨?_, ?_⟩
    · have hx_neg : 0 < -x := by nlinarith
      have harg_lt : tentControlArg H T ϑ x < (1 / H) * (-x) := by
        rw [harg_eq]
        exact mul_lt_mul_of_pos_right hβ_lt hx_neg
      have hH_ne : H ≠ 0 := by linarith
      have hmul_lt : H * tentControlArg H T ϑ x < -x := by
        calc H * tentControlArg H T ϑ x
            < H * ((1 / H) * (-x)) := mul_lt_mul_of_pos_left harg_lt (by linarith)
          _ = -x := by field_simp [hH_ne]
      rw [tentControlMap_apply, genTentMap_of_half_le (by linarith)]
      linarith
    · rw [tentControlMap_apply, genTentMap_of_half_le (by linarith)]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

private lemma upperPos_eventually_Icc_of_nonpos {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T)
    {x : ℝ} (hx : x ≤ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ (tentControlMap H T ϑ)^[m] x ∈ Set.Icc 0 (H / 2) := by
  by_contra hnone
  push Not at hnone
  have hgrow : ∀ n : ℕ,
      (tentControlMap H T ϑ)^[n] x ≤ 0 ∧ x + n * H ≤ (tentControlMap H T ϑ)^[n] x := by
    intro n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rcases upperPos_nonpos_step hH hT hlo hhi ih.1 with hmem | ⟨hinc, hnonpos⟩
      · exact False.elim
          (hnone (n + 1) (by omega) (by simpa [Function.iterate_succ_apply'] using hmem))
      · rw [Function.iterate_succ_apply']
        refine ⟨hnonpos, ?_⟩
        push_cast
        linarith [ih.2]
  obtain ⟨N, hN⟩ := exists_nat_gt (-x / H)
  have hNH : -x < (N : ℝ) * H := (div_lt_iff₀ (by linarith : 0 < H)).mp hN
  linarith [(hgrow N).1, (hgrow N).2]

private lemma iterate_genTentMap_lower_bound {H : ℝ} (hH : 2 ≤ H) {x : ℝ}
    (hx0 : 0 ≤ x) (hxH : x ≤ H / 2) {p : ℕ} (hp : 1 ≤ p) :
    H ^ p * (1 - H / 2) ≤ (genTentMap H)^[p] x := by
  have hone : ∀ y : ℝ, 0 ≤ y → y ≤ H / 2 → H * (1 - H / 2) ≤ genTentMap H y := by
    intro y hy0 hyH
    rcases le_total y (1 / 2) with hy | hy
    · rw [genTentMap_of_le_half hy]
      have h1 : 0 ≤ H * y := mul_nonneg (by linarith) hy0
      have h2 : H * (1 - H / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    · rw [genTentMap_of_half_le hy]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  induction p with
  | zero => omega
  | succ p ih =>
    rcases eq_or_lt_of_le hp with h1 | hgt
    · have hp0 : p = 0 := by omega
      subst hp0
      simpa using hone x hx0 hxH
    · rw [Function.iterate_succ_apply']
      set y : ℝ := (genTentMap H)^[p] x
      have hy_le : y ≤ H / 2 := by
        obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
        dsimp only [y]
        rw [Function.iterate_succ_apply']
        exact genTentMap_le_half (by linarith) _
      rcases le_total 0 y with hy0 | hy0
      · have hy_ge := hone y hy0 hy_le
        have hpow_ge : 1 ≤ H ^ p := one_le_pow₀ (by linarith)
        have hneg : H * (1 - H / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        calc H ^ (p + 1) * (1 - H / 2)
            = H ^ p * (H * (1 - H / 2)) := by ring
          _ ≤ 1 * (H * (1 - H / 2)) := mul_le_mul_of_nonpos_right hpow_ge hneg
          _ = H * (1 - H / 2) := one_mul _
          _ ≤ genTentMap H y := hy_ge
      · have hy_half : y ≤ 1 / 2 := by linarith
        rw [genTentMap_of_le_half hy_half]
        have hih := ih (by omega)
        calc H ^ (p + 1) * (1 - H / 2)
            = H * (H ^ p * (1 - H / 2)) := by ring
          _ ≤ H * y := mul_le_mul_of_nonneg_left hih (by linarith)

private lemma upperPos_Icc_step {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T)
    {x : ℝ} (hx0 : 0 ≤ x) (hxH : x ≤ H / 2) :
    tentControlMap H T ϑ x ∈ Set.Icc (-H ^ 2 + H / 2) (H / 2) := by
  refine ⟨?_, tentControlMap_le_half (by linarith) T ϑ x⟩
  have hHT := two_le_pow_of_two_le hH hT
  have hsub : 0 < H ^ T - 1 := by linarith
  have h1_lt : 1 < ϑ := lt_trans (one_lt_posParamLower hH hT)
    (lt_trans (posParamLower_lt_posParamMid hH hT) hlo)
  have hiter_le : (genTentMap H)^[T] x ≤ H / 2 := by
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, T = q + 1 := ⟨T - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact genTentMap_le_half (by linarith) _
  have hiter_ge : H ^ T * (1 - H / 2) ≤ (genTentMap H)^[T] x :=
    iterate_genTentMap_lower_bound hH hx0 hxH hT
  rcases le_total (tentControlArg H T ϑ x) (1 / 2) with harg | harg
  · have harg_lb : -(ϑ - 1) * (H / 2) ≤ tentControlArg H T ϑ x := by
      rw [tentControlArg_apply]
      nlinarith
    have hϑ_sub : ϑ - 1 < 3 / 2 := by
      rw [posParamUpper_apply, lt_div_iff₀ hsub] at hhi
      have h2H : 1 / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH
      nlinarith
    have harg_lb2 : -(3 / 4) * H ≤ tentControlArg H T ϑ x := by nlinarith
    rw [tentControlMap_apply, genTentMap_of_le_half harg]
    have hquad : -(3 / 4) * H ^ 2 ≥ -H ^ 2 + H / 2 := by nlinarith
    nlinarith
  · rw [posParamUpper_apply, lt_div_iff₀ hsub] at hhi
    have harg_ub : tentControlArg H T ϑ x * (H ^ T - 1) <
        (H ^ T + 1 / H) * (H / 2) + (1 + 1 / H) * (H ^ T * (H / 2 - 1)) := by
      have harg_le1 : tentControlArg H T ϑ x ≤ ϑ * (H / 2) + (ϑ - 1) * (H ^ T * (H / 2 - 1)) := by
        rw [tentControlArg_apply]
        nlinarith
      have hmul_le : tentControlArg H T ϑ x * (H ^ T - 1) ≤
          (ϑ * (H ^ T - 1)) * (H / 2) + ((ϑ - 1) * (H ^ T - 1)) * (H ^ T * (H / 2 - 1)) := by
        calc tentControlArg H T ϑ x * (H ^ T - 1)
            ≤ (ϑ * (H / 2) + (ϑ - 1) * (H ^ T * (H / 2 - 1))) * (H ^ T - 1) :=
              mul_le_mul_of_nonneg_right harg_le1 hsub.le
          _ = (ϑ * (H ^ T - 1)) * (H / 2) + ((ϑ - 1) * (H ^ T - 1)) * (H ^ T * (H / 2 - 1)) := by
              ring
      have hϑ_sub : (ϑ - 1) * (H ^ T - 1) < 1 + 1 / H := by linarith
      have hterm1 : (ϑ * (H ^ T - 1)) * (H / 2) < (H ^ T + 1 / H) * (H / 2) :=
        mul_lt_mul_of_pos_right hhi (by linarith)
      have hterm2 : ((ϑ - 1) * (H ^ T - 1)) * (H ^ T * (H / 2 - 1)) ≤
          (1 + 1 / H) * (H ^ T * (H / 2 - 1)) :=
        mul_le_mul_of_nonneg_right hϑ_sub.le (mul_nonneg (pow_nonneg (by linarith) T) (by linarith))
      linarith
    have hH_ne : H ≠ 0 := by linarith
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, T = q + 1 := ⟨T - 1, by omega⟩
    have hHq_ge : 1 ≤ H ^ q := one_le_pow₀ (by linarith)
    have hpow_ge : H ≤ H ^ (q + 1) := by
      rw [pow_succ']
      exact le_mul_of_one_le_right (by linarith) hHq_ge
    have hnum_le : (H ^ (q + 1) + 1 / H) * (H / 2) + (1 + 1 / H) * (H ^ (q + 1) * (H / 2 - 1)) ≤
        (H + 1 / 2) * (H ^ (q + 1) - 1) := by
      have hid : (H ^ (q + 1) + 1 / H) * (H / 2) + (1 + 1 / H) * (H ^ (q + 1) * (H / 2 - 1)) =
          H ^ (q + 2) - H ^ (q + 1) / 2 - H ^ q + 1 / 2 := by
        rw [pow_succ' H (q + 1), pow_succ' H q]
        field_simp [hH_ne]
        ring
      have hid2 : (H + 1 / 2) * (H ^ (q + 1) - 1) =
          H ^ (q + 2) + H ^ (q + 1) / 2 - H - 1 / 2 := by
        rw [pow_succ' H (q + 1)]
        ring
      linarith
    have harg_lt : tentControlArg H (q + 1) ϑ x < H + 1 / 2 := by
      rw [← mul_lt_mul_iff_left₀ hsub]
      linarith
    rw [tentControlMap_apply, genTentMap_of_half_le harg]
    nlinarith

/-- In the upper positive-multiplier regime
$\mathrm{posParamMid}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$, the interval
$[-H^2 + H/2, H/2]$ is mapped into itself by `tentControlMap H T ϑ`. -/
theorem tentControlMap_upperPos_mapsTo {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-H ^ 2 + H / 2) (H / 2)) :
    tentControlMap H T ϑ x₀ ∈ Set.Icc (-H ^ 2 + H / 2) (H / 2) := by
  rcases le_total x₀ 0 with hx | hx
  · rcases upperPos_nonpos_step hH hT hlo hhi hx with hmem | ⟨hinc, hnonpos⟩
    · exact ⟨by nlinarith [hmem.1], hmem.2⟩
    · exact ⟨by linarith [hx₀.1], by linarith⟩
  · exact upperPos_Icc_step hH hT hlo hhi hx hx₀.2

/-- In the upper positive-multiplier regime
$\mathrm{posParamMid}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$, the interval
$[-H^2 + H/2, H/2]$ is forward invariant under `tentControlMap H T ϑ`. -/
theorem tentControlMap_upperPos_invariant {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-H ^ 2 + H / 2) (H / 2)) (k : ℕ) :
    (tentControlMap H T ϑ)^[k] x₀ ∈ Set.Icc (-H ^ 2 + H / 2) (H / 2) := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact tentControlMap_upperPos_mapsTo hH hT hlo hhi ih

private lemma upperPos_exists_iterate_mem_Icc {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T) (x : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ (tentControlMap H T ϑ)^[m] x ∈ Set.Icc 0 (H / 2) := by
  rcases le_total x 0 with hx0 | hx0
  · exact upperPos_eventually_Icc_of_nonpos hH hT hlo hhi hx0
  · rcases le_total x (H / 2) with hxH | hxH
    · have h1 := upperPos_Icc_step hH hT hlo hhi hx0 hxH
      rcases le_total (tentControlMap H T ϑ x) 0 with hf0 | hf0
      · obtain ⟨m, hm1, hm⟩ := upperPos_eventually_Icc_of_nonpos hH hT hlo hhi hf0
        refine ⟨m + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hm
      · exact ⟨1, le_rfl, ⟨hf0, h1.2⟩⟩
    · have hx1 : 1 ≤ x := by linarith
      have h1_lt : 1 < ϑ := lt_trans (one_lt_posParamLower hH hT)
        (lt_trans (posParamLower_lt_posParamMid hH hT) hlo)
      have hHT := two_le_pow_of_two_le hH hT
      have hiter : (genTentMap H)^[T] x = H ^ T * (1 - x) :=
        iterate_genTentMap_of_ge_one (by linarith) hx1 hT
      have harg_eq : tentControlArg H T ϑ x = x + (ϑ - 1) * (x + H ^ T * (x - 1)) := by
        rw [tentControlArg_apply, hiter]
        ring
      have hpos_term : 0 < (ϑ - 1) * (x + H ^ T * (x - 1)) :=
        mul_pos (by linarith) (by nlinarith)
      have harg_gt : 1 < tentControlArg H T ϑ x := by linarith
      have hf_neg : tentControlMap H T ϑ x ≤ 0 := by
        rw [tentControlMap_apply, genTentMap_of_half_le (by linarith)]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      obtain ⟨m, hm1, hm⟩ := upperPos_eventually_Icc_of_nonpos hH hT hlo hhi hf_neg
      refine ⟨m + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hm

/-- In the upper positive-multiplier regime
$\mathrm{posParamMid}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$, every trajectory on
$\mathbb{R}$ enters $[-H^2 + H/2, H/2]$ after finitely many steps and remains inside
forever after. -/
theorem tentControlMap_upperPos_eventually_mem {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T) (x₀ : ℝ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      (tentControlMap H T ϑ)^[k] x₀ ∈ Set.Icc (-H ^ 2 + H / 2) (H / 2) := by
  obtain ⟨m, _, hm⟩ := upperPos_exists_iterate_mem_Icc hH hT hlo hhi x₀
  have hm' : (tentControlMap H T ϑ)^[m] x₀ ∈ Set.Icc (-H ^ 2 + H / 2) (H / 2) :=
    ⟨by nlinarith [hm.1], hm.2⟩
  refine ⟨m, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + m := ⟨k - m, by omega⟩
  rw [Function.iterate_add_apply]
  exact tentControlMap_upperPos_invariant hH hT hlo hhi hm' d

/-- In the upper positive-multiplier regime
$\mathrm{posParamMid}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$, every trajectory on
$\mathbb{R}$ visits $[0, H/2]$ infinitely often. -/
theorem tentControlMap_upperPos_frequently_mem_Icc {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : posParamMid H T < ϑ) (hhi : ϑ < posParamUpper H T) (x₀ : ℝ) :
    ∃ᶠ k in atTop, (tentControlMap H T ϑ)^[k] x₀ ∈ Set.Icc 0 (H / 2) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨m, _, hm⟩ := upperPos_exists_iterate_mem_Icc hH hT hlo hhi ((tentControlMap H T ϑ)^[N] x₀)
  refine ⟨m + N, Nat.le_add_left N m, ?_⟩
  rw [Function.iterate_add_apply]
  exact hm

end UpperPositiveRegime

/-! ### Section 4: Global theorem for positive multipliers and counterexamples -/

section GlobalPositiveTheoremAndCounterexamples

private lemma isBounded_range_of_eventually_mem_Icc {u : ℕ → ℝ} {a b : ℝ}
    (h : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → u k ∈ Set.Icc a b) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨k₀, hk₀⟩ := h
  have hsub : Set.range u ⊆ (u '' ↑(Finset.range (k₀ + 1))) ∪ Set.Icc a b := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < k₀ + 1
    · exact Or.inl ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
    · exact Or.inr (hk₀ k (by omega))
  exact ((Finset.finite_toSet _).image u).isBounded.union isCompact_Icc.isBounded |>.subset hsub

private lemma isBounded_range_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  refine isBounded_range_of_eventually_mem_Icc (a := -1) (b := 1) ⟨N, fun k hk ↦ ?_⟩
  have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hN k hk.le)
  exact ⟨hdist.1.le, hdist.2.le⟩

private lemma omegaLimit_singleton_eq {α β : Type*} [TopologicalSpace β]
    (f : Filter ℕ) (ϕ : ℕ → α → β) (x₀ : α) :
    omegaLimit f ϕ {x₀} = omegaLimit f (fun k _ ↦ ϕ k x₀) {x₀} := by
  simp only [omegaLimit_def, Set.image2_singleton_right]

private lemma omegaLimit_iterate_eq_singleton_of_tendsto (F : ℝ → ℝ) {a : ℝ} (x₀ : ℝ)
    (hu : Tendsto (fun k ↦ F^[k] x₀) atTop (𝓝 a)) :
    omegaLimit atTop (fun k x ↦ F^[k] x) {x₀} = {a} := by
  rw [omegaLimit_singleton_eq]
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, Set.mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    obtain ⟨U, V, hU, hV, hyU, haV, hUV⟩ := t2_separation hne
    have hfreq : ∃ᶠ k in atTop, F^[k] x₀ ∈ U :=
      (mapClusterPt_iff_frequently.mp hy) U (hU.mem_nhds hyU)
    have hev : ∀ᶠ k in atTop, F^[k] x₀ ∈ V := hu (hV.mem_nhds haV)
    obtain ⟨k, hkU, hkV⟩ := (hfreq.and_eventually hev).exists
    exact Set.disjoint_left.mp hUV hkU hkV
  · rintro rfl
    exact hu.mapClusterPt

private lemma omegaLimit_iterate_subset_Icc_of_eventually_mem (F : ℝ → ℝ) {a b : ℝ} (x₀ : ℝ)
    (h : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → F^[k] x₀ ∈ Set.Icc a b) :
    omegaLimit atTop (fun k x ↦ F^[k] x) {x₀} ⊆ Set.Icc a b := by
  rw [omegaLimit_singleton_eq]
  obtain ⟨k₀, hk₀⟩ := h
  have hv : {k : ℕ | k₀ < k} ∈ atTop := eventually_gt_atTop k₀
  refine Set.Subset.trans
    (omegaLimit_subset_closure_image2 atTop (fun k _ ↦ F^[k] x₀) {x₀} hv) ?_
  refine closure_minimal ?_ isClosed_Icc
  rintro _ ⟨k, hk, _, _, rfl⟩
  exact hk₀ k hk

private lemma exists_mem_omegaLimit_iterate_inter_Icc_of_frequently (F : ℝ → ℝ) {a b : ℝ}
    (x₀ : ℝ) (hfreq : ∃ᶠ k in atTop, F^[k] x₀ ∈ Set.Icc a b) :
    (omegaLimit atTop (fun k x ↦ F^[k] x) {x₀} ∩ Set.Icc a b).Nonempty := by
  rw [omegaLimit_singleton_eq]
  let Ffilt : Filter ℕ := atTop ⊓ 𝓟 {k | F^[k] x₀ ∈ Set.Icc a b}
  have hne : NeBot Ffilt := frequently_iff_neBot.mp hfreq
  have hne_map : NeBot (Filter.map (fun k ↦ F^[k] x₀) Ffilt) := hne.map _
  have hle : Filter.map (fun k ↦ F^[k] x₀) Ffilt ≤ 𝓟 (Set.Icc a b) :=
    Filter.le_principal_iff.mpr (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  obtain ⟨y, hy_mem, hy_clust⟩ := isCompact_Icc.exists_clusterPt hle
  have hy_omega : y ∈ omegaLimit atTop (fun k _ ↦ F^[k] x₀) {x₀} := by
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hy_clust.mono (Filter.map_mono inf_le_left)
  exact ⟨y, hy_omega, hy_mem⟩

/-- **Repaired Global Theorem for $\mu > 0$**: for $H \ge 2$, $T \ge 1$, and
$\mathrm{posParamLower}\ H\ T < \vartheta < \mathrm{posParamUpper}\ H\ T$:
1. Every forward orbit of `tentControlMap H T ϑ` is bounded.
2. Every $\omega$-limit set $\omega(x_0)$ is contained in $[-H^2 + H/2, H/2]$.
3. Every $\omega$-limit set $\omega(x_0)$ intersects $[0, H/2]$.
4. When $\vartheta \le \mathrm{posParamMid}\ H\ T$, every $\omega$-limit set $\omega(x_0)$ is
   contained in $[0, H/2]$.
5. Every $T$-cycle of `genTentMap H` with positive multiplier $\mu > 0$ is locally asymptotically
   stable for `tentControlMap H T ϑ`. -/
theorem tentControlMap_posParam_bounded_and_omegaLimit {H : ℝ} (hH : 2 ≤ H)
    {T : ℕ} (hT : 0 < T) {ϑ : ℝ} (hlo : posParamLower H T < ϑ)
    (hhi : ϑ < posParamUpper H T) :
    (∀ x₀ : ℝ,
      Bornology.IsBounded (Set.range fun k : ℕ ↦ (tentControlMap H T ϑ)^[k] x₀)) ∧
    (∀ x₀ : ℝ,
      omegaLimit atTop (fun k x ↦ (tentControlMap H T ϑ)^[k] x) {x₀} ⊆
        Set.Icc (-H ^ 2 + H / 2) (H / 2)) ∧
    (∀ x₀ : ℝ,
      (omegaLimit atTop (fun k x ↦ (tentControlMap H T ϑ)^[k] x) {x₀} ∩
        Set.Icc 0 (H / 2)).Nonempty) ∧
    (ϑ ≤ posParamMid H T → ∀ x₀ : ℝ,
      omegaLimit atTop (fun k x ↦ (tentControlMap H T ϑ)^[k] x) {x₀} ⊆
        Set.Icc 0 (H / 2)) ∧
    (∀ (η : Fin T → ℝ), IsCycle (genTentMap H) T η → 0 < tentCycleMultiplier H η →
      IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) T η) := by
  have hIcc_sub : Set.Icc (0 : ℝ) (H / 2) ⊆ Set.Icc (-H ^ 2 + H / 2) (H / 2) :=
    fun _ hx ↦ ⟨by nlinarith [hx.1], hx.2⟩
  have hzero_mem : (0 : ℝ) ∈ Set.Icc 0 (H / 2) := ⟨le_rfl, by linarith⟩
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc 0 (H / 2) :=
    fun _ hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩
  have hle_mid_dich : ϑ ≤ posParamMid H T → ∀ x₀ : ℝ,
      Tendsto (fun k ↦ (tentControlMap H T ϑ)^[k] x₀) atTop (𝓝 0) ∨
        (∀ k : ℕ, 1 ≤ k → (tentControlMap H T ϑ)^[k] x₀ ∈ Set.Ioo 0 1) := by
    intro hle x₀
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rcases lt_trichotomy x₀ 0 with hx0 | rfl | hx0
      · exact Or.inl (tendsto_tentControlMap_lowerPos_nonpos hH hT hlo hlt hx0.le)
      · exact Or.inl (tendsto_tentControlMap_lowerPos_nonpos hH hT hlo hlt le_rfl)
      · rcases lt_trichotomy x₀ 1 with hx1 | rfl | hx1
        · exact tentControlMap_lowerPos_mem_Ioo hH hT hlo hlt ⟨hx0, hx1⟩
        · exact Or.inl (tendsto_tentControlMap_lowerPos_ge_one hH hT hlo hlt le_rfl)
        · exact Or.inl (tendsto_tentControlMap_lowerPos_ge_one hH hT hlo hlt hx1.le)
    · have h0_tendsto : ∀ y₀ : ℝ,
          (∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → (tentControlMap H T (posParamMid H T))^[k] y₀ = 0) →
          Tendsto (fun k ↦ (tentControlMap H T (posParamMid H T))^[k] y₀) atTop (𝓝 0) := by
        rintro y₀ ⟨k₀, hk₀⟩
        exact tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun k hk ↦ hk₀ k (by omega)
      rcases lt_trichotomy x₀ 0 with hx0 | rfl | hx0
      · exact Or.inl (h0_tendsto x₀ ⟨0, fun k hk ↦
          (tentControlMap_posParamMid_nonpos hH hT hx0.le).2 k hk⟩)
      · exact Or.inl (h0_tendsto 0 ⟨0, fun k hk ↦
          (tentControlMap_posParamMid_nonpos hH hT le_rfl).2 k hk⟩)
      · rcases lt_trichotomy x₀ 1 with hx1 | rfl | hx1
        · rcases tentControlMap_posParamMid_mem_Ioo hH hT ⟨hx0, hx1⟩ with hall | ⟨k₀, _, hk₀⟩
          · exact Or.inr hall
          · exact Or.inl (h0_tendsto x₀ ⟨k₀, hk₀⟩)
        · exact Or.inl (h0_tendsto 1 ⟨1, fun k hk ↦
            (tentControlMap_posParamMid_ge_one hH hT le_rfl).2 k hk⟩)
        · exact Or.inl (h0_tendsto x₀ ⟨1, fun k hk ↦
            (tentControlMap_posParamMid_ge_one hH hT hx1.le).2 k hk⟩)
  have hle_mid_omega : ϑ ≤ posParamMid H T → ∀ x₀ : ℝ,
      omegaLimit atTop (fun k x ↦ (tentControlMap H T ϑ)^[k] x) {x₀} ⊆ Set.Icc 0 (H / 2) := by
    intro hle x₀
    rcases hle_mid_dich hle x₀ with htend | hall
    · rw [omegaLimit_iterate_eq_singleton_of_tendsto (tentControlMap H T ϑ) x₀ htend]
      exact Set.singleton_subset_iff.mpr hzero_mem
    · exact omegaLimit_iterate_subset_Icc_of_eventually_mem (tentControlMap H T ϑ) x₀
        ⟨0, fun k hk ↦ hIoo_sub (hall k hk)⟩
  refine ⟨?_, ?_, ?_, hle_mid_omega,
    fun η hcyc hpos ↦ tentCycle_locallyAsymptoticallyStable_of_posParam hH hcyc hpos hlo hhi⟩
  · intro x₀
    rcases le_or_gt ϑ (posParamMid H T) with hle | hgt
    · rcases hle_mid_dich hle x₀ with htend | hall
      · exact isBounded_range_of_tendsto_zero htend
      · exact isBounded_range_of_eventually_mem_Icc ⟨0, fun k hk ↦ hIoo_sub (hall k hk)⟩
    · exact isBounded_range_of_eventually_mem_Icc
        (tentControlMap_upperPos_eventually_mem hH hT hgt hhi x₀)
  · intro x₀
    rcases le_or_gt ϑ (posParamMid H T) with hle | hgt
    · exact Set.Subset.trans (hle_mid_omega hle x₀) hIcc_sub
    · exact omegaLimit_iterate_subset_Icc_of_eventually_mem (tentControlMap H T ϑ) x₀
        (tentControlMap_upperPos_eventually_mem hH hT hgt hhi x₀)
  · intro x₀
    rcases le_or_gt ϑ (posParamMid H T) with hle | hgt
    · rcases hle_mid_dich hle x₀ with htend | hall
      · refine ⟨0, ?_, hzero_mem⟩
        rw [omegaLimit_iterate_eq_singleton_of_tendsto (tentControlMap H T ϑ) x₀ htend]
        exact Set.mem_singleton 0
      · exact exists_mem_omegaLimit_iterate_inter_Icc_of_frequently (tentControlMap H T ϑ) x₀
          (Eventually.frequently (eventually_atTop.mpr ⟨1, fun k hk ↦ hIoo_sub (hall k hk)⟩))
    · exact exists_mem_omegaLimit_iterate_inter_Icc_of_frequently (tentControlMap H T ϑ) x₀
        (tentControlMap_upperPos_frequently_mem_Icc hH hT hgt hhi x₀)

private lemma mem_omegaLimit_of_two_cycle {F : ℝ → ℝ} {x₀ y : ℝ}
    (hxy : F x₀ = y) (hyx : F y = x₀) :
    y ∈ omegaLimit atTop (fun k x ↦ F^[k] x) {x₀} := by
  have heven : ∀ m : ℕ, F^[2 * m] x₀ = x₀ ∧ F^[2 * m + 1] x₀ = y := by
    intro m
    induction m with
    | zero => simp [hxy]
    | succ m ih =>
      have h1 : F^[2 * (m + 1)] x₀ = x₀ := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Function.iterate_succ_apply', ih.2, hyx]
      have h2 : F^[2 * (m + 1) + 1] x₀ = y := by
        rw [Function.iterate_succ_apply', h1, hxy]
      exact ⟨h1, h2⟩
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  intro s hs
  rw [frequently_atTop]
  intro N
  exact ⟨2 * N + 1, by omega, (heven N).2 ▸ mem_of_mem_nhds hs⟩

/-- Counterexample at the right endpoint $\vartheta = \mathrm{posParamUpper}\ 3\ 1 = 5/3$: the fixed
point $\eta \equiv 0$ of `genTentMap 3` has positive multiplier $\mu = 3$ but is not locally
asymptotically stable for `tentControlMap 3 1 (5/3)`, and the orbit of $1$ has $-2 \notin [0, 3/2]$
in its $\omega$-limit set. -/
theorem tentControl_posUpper_endpoint_counterexample :
    let η : Fin 1 → ℝ := fun _ ↦ 0
    IsCycle (genTentMap 3) 1 η ∧
      0 < tentCycleMultiplier 3 η ∧
      ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap 3 1 (posParamUpper 3 1)) 1 η ∧
      (-2 : ℝ) ∈ omegaLimit atTop
        (fun k x ↦ (tentControlMap 3 1 (posParamUpper 3 1))^[k] x) {1} ∧
      (-2 : ℝ) ∉ Set.Icc 0 (3 / 2) := by
  intro η
  have hcyc : IsCycle (genTentMap 3) 1 η := by
    refine ⟨one_pos, fun i j _ ↦ Subsingleton.elim i j, Fin.forall_fin_one.mpr ?_⟩
    simp [η]
  have hmult : 0 < tentCycleMultiplier 3 η := by
    simp [η, tentCycleMultiplier_apply, tentBranchSlope_apply]
  have hnot_stab : ¬ IsLocallyAsymptoticallyStableCycle
      (tentControlMap 3 1 (posParamUpper 3 1)) 1 η := by
    refine not_isLocallyAsymptoticallyStableCycle_of_neg_id_nhds
      (isCycle_tentControlMap hcyc (posParamUpper 3 1)) ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    have hx_abs : |x| < 1 / 2 := by simpa [η] using hx
    have hx_lt : x < 1 / 2 := (abs_lt.mp hx_abs).2
    have harg_eq : tentControlArg 3 1 (posParamUpper 3 1) x = -(1 / 3) * x := by
      rw [tentControlArg_apply, Function.iterate_one, genTentMap_of_le_half hx_lt.le,
        posParamUpper_apply]
      ring
    have harg_lt : tentControlArg 3 1 (posParamUpper 3 1) x ≤ 1 / 2 := by
      rw [harg_eq]
      linarith [(abs_lt.mp hx_abs).1]
    rw [Function.iterate_one, tentControlMap_apply, genTentMap_of_le_half harg_lt, harg_eq]
    simp [η]
  have h1_neg2 : tentControlMap 3 1 (posParamUpper 3 1) 1 = -2 := by
    simp only [tentControlMap_apply, tentControlArg_apply, posParamUpper_apply,
      Function.iterate_one, genTentMap_apply]
    norm_num
  have hneg2_1 : tentControlMap 3 1 (posParamUpper 3 1) (-2) = 1 := by
    simp only [tentControlMap_apply, tentControlArg_apply, posParamUpper_apply,
      Function.iterate_one, genTentMap_apply]
    norm_num
  exact ⟨hcyc, hmult, hnot_stab, mem_omegaLimit_of_two_cycle h1_neg2 hneg2_1, by norm_num⟩

/-- Counterexample in the open upper positive regime ($\vartheta = 13 / 8 \in (4/3, 5/3)$ at
$H = 3, T = 1$): the point $303 / 284 \in [0, 3/2]$ has $-183 / 71 \notin [0, 3/2]$ in its
$\omega$-limit set. -/
theorem tentControl_posUpper_omegaLimit_counterexample :
    posParamLower 3 1 < 13 / 8 ∧
      13 / 8 < posParamUpper 3 1 ∧
      (303 / 284 : ℝ) ∈ Set.Icc 0 (3 / 2) ∧
      (-183 / 71 : ℝ) ∈ omegaLimit atTop
        (fun k x ↦ (tentControlMap 3 1 (13 / 8))^[k] x) {303 / 284} ∧
      (-183 / 71 : ℝ) ∉ Set.Icc 0 (3 / 2) := by
  have hab : tentControlMap 3 1 (13 / 8) (303 / 284) = -183 / 71 := by
    simp only [tentControlMap_apply, tentControlArg_apply, Function.iterate_one, genTentMap_apply]
    norm_num
  have hba : tentControlMap 3 1 (13 / 8) (-183 / 71) = 303 / 284 := by
    simp only [tentControlMap_apply, tentControlArg_apply, Function.iterate_one, genTentMap_apply]
    norm_num
  refine ⟨?_, ?_, by norm_num, mem_omegaLimit_of_two_cycle hab hba, by norm_num⟩ <;>
    · simp only [posParamLower_apply, posParamUpper_apply]
      norm_num

private lemma hasDerivAt_tentControlMap_periodTwo {H : ℝ} (ϑ x : ℝ)
    (h1 : x ≠ 1 / 2) (h2 : genTentMap H x ≠ 1 / 2)
    (h3 : tentControlArg H 2 ϑ x ≠ 1 / 2) :
    HasDerivAt (tentControlMap H 2 ϑ)
      (tentBranchSlope H (tentControlArg H 2 ϑ x) *
        (ϑ + (1 - ϑ) * (tentBranchSlope H (genTentMap H x) * tentBranchSlope H x))) x := by
  have hd1 : HasDerivAt (genTentMap H) (tentBranchSlope H x) x :=
    hasDerivAt_genTentMap_of_ne_half h1
  have hd2 : HasDerivAt (genTentMap H) (tentBranchSlope H (genTentMap H x)) (genTentMap H x) :=
    hasDerivAt_genTentMap_of_ne_half h2
  have hd_f2 : HasDerivAt ((genTentMap H)^[2])
      (tentBranchSlope H (genTentMap H x) * tentBranchSlope H x) x := by
    have hcomp : (genTentMap H)^[2] = genTentMap H ∘ genTentMap H := rfl
    rw [hcomp]
    exact hd2.comp x hd1
  have hd_arg : HasDerivAt (tentControlArg H 2 ϑ)
      (ϑ + (1 - ϑ) * (tentBranchSlope H (genTentMap H x) * tentBranchSlope H x)) x := by
    have hsum : HasDerivAt (tentControlArg H 2 ϑ)
        (ϑ * 1 + (1 - ϑ) * (tentBranchSlope H (genTentMap H x) * tentBranchSlope H x)) x :=
      ((hasDerivAt_id x).const_mul ϑ).add (hd_f2.const_mul (1 - ϑ))
    simpa only [mul_one] using hsum
  have hd_outer : HasDerivAt (genTentMap H) (tentBranchSlope H (tentControlArg H 2 ϑ x))
      (tentControlArg H 2 ϑ x) := hasDerivAt_genTentMap_of_ne_half h3
  exact hd_outer.comp x hd_arg

private lemma not_stable_periodTwo_of_ne_half {H : ℝ} (ϑ : ℝ) {η : Fin 2 → ℝ}
    (hcyc : IsCycle (tentControlMap H 2 ϑ) 2 η)
    (h10 : η 0 ≠ 1 / 2) (h20 : genTentMap H (η 0) ≠ 1 / 2)
    (h30 : tentControlArg H 2 ϑ (η 0) ≠ 1 / 2)
    (h11 : η 1 ≠ 1 / 2) (h21 : genTentMap H (η 1) ≠ 1 / 2)
    (h31 : tentControlArg H 2 ϑ (η 1) ≠ 1 / 2)
    (habs : 1 < |(tentBranchSlope H (tentControlArg H 2 ϑ (η 1)) *
        (ϑ + (1 - ϑ) * (tentBranchSlope H (genTentMap H (η 1)) * tentBranchSlope H (η 1)))) *
      (tentBranchSlope H (tentControlArg H 2 ϑ (η 0)) *
        (ϑ + (1 - ϑ) * (tentBranchSlope H (genTentMap H (η 0)) * tentBranchSlope H (η 0))))|) :
    ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap H 2 ϑ) 2 η := by
  let d₀ : ℝ := tentBranchSlope H (tentControlArg H 2 ϑ (η 0)) *
    (ϑ + (1 - ϑ) * (tentBranchSlope H (genTentMap H (η 0)) * tentBranchSlope H (η 0)))
  let d₁ : ℝ := tentBranchSlope H (tentControlArg H 2 ϑ (η 1)) *
    (ϑ + (1 - ϑ) * (tentBranchSlope H (genTentMap H (η 1)) * tentBranchSlope H (η 1)))
  have hd0 : HasDerivAt (tentControlMap H 2 ϑ) d₀ (η 0) :=
    hasDerivAt_tentControlMap_periodTwo ϑ (η 0) h10 h20 h30
  have hd1 : HasDerivAt (tentControlMap H 2 ϑ) d₁ (η 1) :=
    hasDerivAt_tentControlMap_periodTwo ϑ (η 1) h11 h21 h31
  have hmap0 : tentControlMap H 2 ϑ (η 0) = η 1 := by
    simpa using hcyc.map_eq 0
  have hd_iter : HasDerivAt ((tentControlMap H 2 ϑ)^[2]) (d₁ * d₀) (η ⟨0, hcyc.pos⟩) := by
    have hcomp : (tentControlMap H 2 ϑ)^[2] =
        tentControlMap H 2 ϑ ∘ tentControlMap H 2 ϑ := rfl
    rw [hcomp]
    have hd1' : HasDerivAt (tentControlMap H 2 ϑ) d₁ (tentControlMap H 2 ϑ (η 0)) := by
      rwa [hmap0]
    exact hd1'.comp (η 0) hd0
  exact not_isLocallyAsymptoticallyStableCycle_of_one_lt_abs_deriv hcyc hd_iter habs

private lemma isCycle_two_of_ne_and_eq {F : ℝ → ℝ} {η : Fin 2 → ℝ}
    (hne : η 0 ≠ η 1) (h01 : F (η 0) = η 1) (h10 : F (η 1) = η 0) :
    IsCycle F 2 η := by
  refine ⟨by norm_num, fun i j hij ↦ ?_,
    Fin.forall_fin_two.mpr ⟨by simpa using h01, by simpa using h10⟩⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (hne hij)
  · exact False.elim (hne hij.symm)
  · rfl

/-- Counterexample showing that at $H = 3, T = 2, \vartheta = 11 / 10$, the spurious controlled
period-$2$ cycle $\eta = [111 / 130, 15 / 26]$ has positive multiplier $\mu = 9 > 0$ yet is not a
cycle of `genTentMap 3` and is locally unstable for `tentControlMap 3 2 (11 / 10)`. -/
theorem tentControl_pos_spurious_cycle_counterexample :
    let η : Fin 2 → ℝ := ![111 / 130, 15 / 26]
    posParamLower 3 2 < 11 / 10 ∧
      11 / 10 < posParamUpper 3 2 ∧
      IsCycle (tentControlMap 3 2 (11 / 10)) 2 η ∧
      0 < tentCycleMultiplier 3 η ∧
      ¬ IsCycle (genTentMap 3) 2 η ∧
      ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap 3 2 (11 / 10)) 2 η := by
  intro η
  have hlo : posParamLower 3 2 < 11 / 10 := by simp only [posParamLower_apply]; norm_num
  have hhi : 11 / 10 < posParamUpper 3 2 := by simp only [posParamUpper_apply]; norm_num
  have h01 : tentControlMap 3 2 (11 / 10) (η 0) = η 1 := by
    simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, tentControlMap_apply,
      tentControlArg_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, genTentMap_apply]; norm_num
  have h10 : tentControlMap 3 2 (11 / 10) (η 1) = η 0 := by
    simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, tentControlMap_apply,
      tentControlArg_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, genTentMap_apply]; norm_num
  have hcyc : IsCycle (tentControlMap 3 2 (11 / 10)) 2 η :=
    isCycle_two_of_ne_and_eq (by simp [η]; norm_num) h01 h10
  have hmult : 0 < tentCycleMultiplier 3 η := by
    simp only [η, tentCycleMultiplier_apply, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, tentBranchSlope_apply]; norm_num
  have hnot_cyc : ¬ IsCycle (genTentMap 3) 2 η := by
    intro hc; have hm := hc.map_eq 0
    simp only [η, Fin.val_zero, zero_add, Fin.isValue, Matrix.cons_val_zero, genTentMap_apply] at hm
    norm_num at hm
  have hnot_stab : ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap 3 2 (11 / 10)) 2 η := by
    refine not_stable_periodTwo_of_ne_half (11 / 10) hcyc ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, tentControlArg_apply,
        Function.iterate_succ, Function.comp_apply, genTentMap_apply, tentBranchSlope_apply] <;>
      norm_num
  exact ⟨hlo, hhi, hcyc, hmult, hnot_cyc, hnot_stab⟩

end GlobalPositiveTheoremAndCounterexamples

/-! ### Section 5: Negative-multiplier regime -/

section NegativeMultiplierRegime

/-- In the negative-multiplier stabilization regime
$\mathrm{negParamLower}\ H\ T < \vartheta < \mathrm{negParamUpper}\ H\ T$, every trajectory
starting at $x_0 < 0$ diverges to $-\infty$. -/
theorem tendsto_tentControlMap_negParam_atBot {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : negParamLower H T < ϑ) (hhi : ϑ < negParamUpper H T)
    {x₀ : ℝ} (hx₀ : x₀ < 0) :
    Tendsto (fun k ↦ (tentControlMap H T ϑ)^[k] x₀) atTop atBot := by
  have hhalf : 1 / 2 < ϑ := lt_of_le_of_lt (half_le_negParamLower hH hT) hlo
  have hlt1 : ϑ < 1 := lt_trans hhi (negParamUpper_lt_one hH hT)
  have hHT := two_le_pow_of_two_le hH hT
  have hstep : ∀ x : ℝ, x < 0 →
      tentControlMap H T ϑ x ≤ H * x ∧ tentControlMap H T ϑ x < 0 := by
    intro x hx
    have hiter : (genTentMap H)^[T] x = H ^ T * x :=
      iterate_genTentMap_of_nonpos (by linarith) hx.le T
    have harg_eq : tentControlArg H T ϑ x = (1 + (1 - ϑ) * (H ^ T - 1)) * x := by
      rw [tentControlArg_apply, hiter]
      ring
    have hcoef_gt : 1 < 1 + (1 - ϑ) * (H ^ T - 1) := by nlinarith
    have harg_lt : tentControlArg H T ϑ x < x := by
      rw [harg_eq]
      nlinarith
    have hfx_eq : tentControlMap H T ϑ x = H * tentControlArg H T ϑ x := by
      rw [tentControlMap_apply, genTentMap_of_le_half (by linarith)]
    rw [hfx_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  have horb : ∀ k : ℕ, (tentControlMap H T ϑ)^[k] x₀ ≤ H ^ k * x₀ ∧
      (tentControlMap H T ϑ)^[k] x₀ < 0 := by
    intro k
    induction k with
    | zero => simp [hx₀]
    | succ k ih =>
      obtain ⟨hle, hneg⟩ := hstep _ ih.2
      rw [Function.iterate_succ_apply']
      refine ⟨?_, hneg⟩
      calc tentControlMap H T ϑ ((tentControlMap H T ϑ)^[k] x₀)
          ≤ H * (tentControlMap H T ϑ)^[k] x₀ := hle
        _ ≤ H * (H ^ k * x₀) := mul_le_mul_of_nonneg_left ih.1 (by linarith)
        _ = H ^ (k + 1) * x₀ := by ring
  have hpow : Tendsto (fun k : ℕ ↦ H ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have hbot : Tendsto (fun k : ℕ ↦ H ^ k * x₀) atTop atBot :=
    hpow.atTop_mul_const_of_neg hx₀
  exact tendsto_atBot_mono (fun k ↦ (horb k).1) hbot

private lemma genTentMap_one_sub_bounds {H y : ℝ} (hH : 0 < H) :
    1 / H * genTentMap H y ≤ y ∧ y ≤ 1 - 1 / H * genTentMap H y := by
  have hH_ne : H ≠ 0 := hH.ne'
  rcases le_total y (1 / 2) with hy | hy
  · rw [genTentMap_of_le_half hy]
    have h1 : 1 / H * (H * y) = y := by field_simp [hH_ne]
    rw [h1]
    exact ⟨le_rfl, by linarith⟩
  · rw [genTentMap_of_half_le hy]
    have h1 : 1 / H * (H * (1 - y)) = 1 - y := by field_simp [hH_ne]
    rw [h1]
    exact ⟨by linarith, by ring_nf; rfl⟩

private lemma exists_first_gt_one_of_not_mem_Icc {H x₀ : ℝ} (hH : 2 ≤ H)
    (hx0 : 0 ≤ x₀) (hx1 : x₀ < 1) {T : ℕ}
    (hnot : ¬ (0 ≤ (genTentMap H)^[T] x₀ ∧ (genTentMap H)^[T] x₀ ≤ 1)) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ T ∧
      (∀ j : ℕ, j < p → 0 ≤ (genTentMap H)^[j] x₀ ∧ (genTentMap H)^[j] x₀ < 1) ∧
      1 < (genTentMap H)^[p] x₀ ∧ (genTentMap H)^[p] x₀ ≤ H / 2 := by
  classical
  have hstep_Icc : ∀ k : ℕ, (∀ j : ℕ, j ≤ k → (genTentMap H)^[j] x₀ ≤ 1) →
      ∀ j : ℕ, j ≤ k + 1 → 0 ≤ (genTentMap H)^[j] x₀ := by
    intro k hk j hj
    induction j with
    | zero => simpa using hx0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (genTentMap_nonneg_iff (by linarith)).mpr ⟨ih (by omega), hk j (by omega)⟩
  have hex : ∃ q : ℕ, q ≤ T ∧ ¬ ((genTentMap H)^[q] x₀ ≤ 1) := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hstep_Icc T hall T (by omega), hall T le_rfl⟩
  let p : ℕ := Nat.find hex
  have hp_spec : p ≤ T ∧ ¬ ((genTentMap H)^[p] x₀ ≤ 1) := Nat.find_spec hex
  have hp_gt1 : 1 < (genTentMap H)^[p] x₀ := not_le.mp hp_spec.2
  have hp_ne0 : p ≠ 0 := by
    intro hp0
    rw [hp0] at hp_gt1
    simp at hp_gt1
    linarith
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp_ne0
  have hprev_le : ∀ j : ℕ, j ≤ p - 1 → (genTentMap H)^[j] x₀ ≤ 1 := fun j hj ↦ by
    by_contra hj_gt
    exact Nat.find_min hex (by omega : j < p) ⟨by omega, hj_gt⟩
  have hprev_nonneg : ∀ j : ℕ, j ≤ p → 0 ≤ (genTentMap H)^[j] x₀ :=
    Nat.sub_add_cancel hp_pos ▸ hstep_Icc (p - 1) hprev_le
  have hprev_lt : ∀ j : ℕ, j < p → (genTentMap H)^[j] x₀ < 1 := by
    intro j hj
    refine lt_of_le_of_ne (hprev_le j (by omega)) fun heq ↦ ?_
    have hsucc : (genTentMap H)^[j + 1] x₀ = 0 := by
      rw [Function.iterate_succ_apply', heq, genTentMap_one]
    have hzero_all : ∀ d : ℕ, (genTentMap H)^[(j + 1) + d] x₀ = 0 := by
      intro d
      induction d with
      | zero => simpa using hsucc
      | succ d ih =>
        rw [← add_assoc, Function.iterate_succ_apply', ih, genTentMap_zero]
    have hp_eq := hzero_all (p - (j + 1))
    rw [show (j + 1) + (p - (j + 1)) = p by omega] at hp_eq
    linarith
  have hp_leH : (genTentMap H)^[p] x₀ ≤ H / 2 := by
    rw [← Nat.sub_add_cancel hp_pos, Function.iterate_succ_apply']
    exact genTentMap_le_half (by linarith) _
  exact ⟨p, hp_pos, hp_spec.1, fun j hj ↦ ⟨hprev_nonneg j hj.le, hprev_lt j hj⟩, hp_gt1, hp_leH⟩

private lemma tent_pullback_chain {H : ℝ} (x₀ : ℝ) (hH : 2 ≤ H) {p : ℕ} (hp : 1 ≤ p) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p →
      1 / H ^ j * (genTentMap H)^[p] x₀ ≤ (genTentMap H)^[p - j] x₀ ∧
      (genTentMap H)^[p - j] x₀ ≤ 1 - 1 / H ^ j * (genTentMap H)^[p] x₀ := by
  intro j hj1 hjle
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj1 with hj_eq | hjgt
    · have hj0 : j = 0 := by omega
      subst hj0
      have h1 := genTentMap_one_sub_bounds (H := H) (y := (genTentMap H)^[p - 1] x₀)
        (by linarith : 0 < H)
      rw [← Function.iterate_succ_apply' (genTentMap H), Nat.succ_eq_add_one,
        Nat.sub_add_cancel hp] at h1
      simpa using h1
    · obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
      have hsub_eq : p - (j + 1) + 1 = p - j := by omega
      have h1 := genTentMap_one_sub_bounds (H := H) (y := (genTentMap H)^[p - (j + 1)] x₀)
        (by linarith : 0 < H)
      rw [← Function.iterate_succ_apply' (genTentMap H), Nat.succ_eq_add_one, hsub_eq] at h1
      have hdiv1 : 1 / H ^ (j + 1) * (genTentMap H)^[p] x₀ ≤
          1 / H * (genTentMap H)^[p - j] x₀ := by
        rw [pow_succ']
        have heq : 1 / (H * H ^ j) * (genTentMap H)^[p] x₀ =
            1 / H * (1 / H ^ j * (genTentMap H)^[p] x₀) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left ih1 (one_div_nonneg.mpr (by linarith))
      exact ⟨le_trans hdiv1 h1.1, le_trans h1.2 (sub_le_sub_left hdiv1 1)⟩

private lemma iterate_genTentMap_sub_of_gt_one {H x₀ : ℝ} (hH : 2 ≤ H) {p T : ℕ}
    (hp_lt : p < T) (hp_gt1 : 1 < (genTentMap H)^[p] x₀) :
    (genTentMap H)^[T] x₀ = H ^ (T - p) * (1 - (genTentMap H)^[p] x₀) := by
  conv_lhs => rw [← Nat.sub_add_cancel hp_lt.le, Function.iterate_add_apply]
  exact iterate_genTentMap_of_ge_one (H := H) (n := T - p) (by linarith) hp_gt1.le (by omega)

private lemma negParam_ge_one_arg_mem_Icc {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : negParamLower H T < ϑ) (hhi : ϑ ≤ negParamMid H T)
    {x₀ : ℝ} (hx1 : 1 ≤ x₀) (hxH : x₀ ≤ H / 2) :
    0 ≤ tentControlArg H T ϑ x₀ ∧ tentControlArg H T ϑ x₀ ≤ 1 := by
  have hHT := two_le_pow_of_two_le hH hT
  have hadd : 0 < H ^ T + 1 := by linarith
  have hH_ne : H ≠ 0 := by linarith
  have hiter : (genTentMap H)^[T] x₀ = H ^ T * (1 - x₀) :=
    iterate_genTentMap_of_ge_one (by linarith) hx1 hT
  have hdiff_pos : 0 < x₀ - H ^ T * (1 - x₀) := by nlinarith
  rw [negParamLower_apply, div_lt_iff₀ hadd] at hlo
  rw [negParamMid_apply, le_div_iff₀ hadd] at hhi
  refine ⟨?_, ?_⟩
  · have harg_gt : ((H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (H ^ T * (1 - x₀))) <
        tentControlArg H T ϑ x₀ * (H ^ T + 1) := by
      rw [tentControlArg_apply, hiter]; nlinarith
    have hnum_pos : 0 < (H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (H ^ T * (1 - x₀)) := by
      obtain ⟨q, rfl⟩ : ∃ q : ℕ, T = q + 1 := ⟨T - 1, by omega⟩
      have hHq : 1 ≤ H ^ q := one_le_pow₀ (by linarith)
      have h1 : (H ^ (q + 1) - 1 / H) * x₀ + (1 + 1 / H) * (H ^ (q + 1) * (1 - x₀)) =
          H ^ (q + 1) + H ^ q - (H ^ q + 1 / H) * x₀ := by
        rw [pow_succ']; field_simp [hH_ne]; ring
      have h2 : (H ^ q + 1 / H) * x₀ ≤ (H ^ q + 1 / H) * (H / 2) :=
        mul_le_mul_of_nonneg_left hxH (by positivity)
      have h3 : (H ^ q + 1 / H) * (H / 2) = H ^ (q + 1) / 2 + 1 / 2 := by
        rw [pow_succ']; field_simp [hH_ne]
      have hHq1 : 2 ≤ H ^ (q + 1) := two_le_pow_of_two_le hH (by omega)
      linarith
    exact le_of_lt ((mul_pos_iff_of_pos_right hadd).mp (lt_trans hnum_pos harg_gt))
  · have harg_le : tentControlArg H T ϑ x₀ * (H ^ T + 1) ≤ H ^ T := by
      rw [tentControlArg_apply, hiter]; nlinarith
    exact (mul_le_mul_iff_left₀ hadd).mp
      (by linarith : tentControlArg H T ϑ x₀ * (H ^ T + 1) ≤ 1 * (H ^ T + 1))

/-- In the negative-multiplier regime
$\mathrm{negParamLower}\ H\ T < \vartheta \le \mathrm{negParamMid}\ H\ T$, the interval
$[0, H/2]$ is mapped into itself by `tentControlMap H T ϑ`. -/
theorem tentControlMap_negParam_mapsTo {H : ℝ} (hH : 2 ≤ H) {T : ℕ} (hT : 0 < T)
    {ϑ : ℝ} (hlo : negParamLower H T < ϑ) (hhi : ϑ ≤ negParamMid H T)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 (H / 2)) :
    tentControlMap H T ϑ x₀ ∈ Set.Icc 0 (H / 2) := by
  rcases le_or_gt 1 x₀ with hx1 | hx1
  · obtain ⟨h0, h1⟩ := negParam_ge_one_arg_mem_Icc hH hT hlo hhi hx1 hx₀.2
    exact tentControlMap_mem_Icc_of_arg_mem_Icc (by linarith) T ϑ x₀ h0 h1
  · have hhalf : 1 / 2 < ϑ := lt_of_le_of_lt (half_le_negParamLower hH hT) hlo
    have hlt1 : ϑ < 1 := lt_of_le_of_lt hhi
      (lt_trans (negParamMid_lt_negParamUpper hH hT) (negParamUpper_lt_one hH hT))
    have hHT := two_le_pow_of_two_le hH hT
    have hadd : 0 < H ^ T + 1 := by linarith
    have hH_ne : H ≠ 0 := by linarith
    have h2H : 1 / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH
    by_cases hIcc : 0 ≤ (genTentMap H)^[T] x₀ ∧ (genTentMap H)^[T] x₀ ≤ 1
    · refine tentControlMap_mem_Icc_of_arg_mem_Icc (by linarith) T ϑ x₀ ?_ ?_
      · rw [tentControlArg_apply]; nlinarith [hx₀.1, hIcc.1]
      · rw [tentControlArg_apply]; nlinarith [hx1, hIcc.2]
    · obtain ⟨p, hp1, hpT, _, hp_gt1, hp_leH⟩ :=
        exists_first_gt_one_of_not_mem_Icc hH hx₀.1 hx1 hIcc
      rcases eq_or_lt_of_le hpT with hp_eq | hp_lt
      · rw [hp_eq] at hp_gt1 hp_leH
        refine tentControlMap_mem_Icc_of_arg_mem_Icc (by linarith) T ϑ x₀ ?_ ?_
        · rw [tentControlArg_apply]; nlinarith [hx₀.1, hp_gt1]
        · rw [negParamLower_apply, div_lt_iff₀ hadd] at hlo
          have harg_lt : tentControlArg H T ϑ x₀ * (H ^ T + 1) <
              (H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (genTentMap H)^[T] x₀ := by
            rw [tentControlArg_apply]; nlinarith [hx1, hp_gt1]
          obtain ⟨_, hx_ub⟩ := tent_pullback_chain x₀ hH hp1 p hp1 le_rfl
          rw [Nat.sub_self, Function.iterate_zero, id_eq, hp_eq] at hx_ub
          have hHT_sub : 0 < H ^ T - 1 / H := by linarith
          have hnum_lt : (H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (genTentMap H)^[T] x₀ <
              1 * (H ^ T + 1) := by
            calc (H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (genTentMap H)^[T] x₀
                ≤ (H ^ T - 1 / H) * (1 - 1 / H ^ T * (genTentMap H)^[T] x₀) +
                    (1 + 1 / H) * (genTentMap H)^[T] x₀ := by gcongr
              _ = H ^ T - 1 / H + (1 / H + 1 / H ^ (T + 1)) * (genTentMap H)^[T] x₀ := by
                  rw [pow_succ']; field_simp [hH_ne]; ring
              _ ≤ H ^ T - 1 / H + (1 / H + 1 / H ^ (T + 1)) * (H / 2) := by gcongr
              _ = H ^ T + 1 / 2 - 1 / H + 1 / (2 * H ^ T) := by
                  rw [pow_succ']; field_simp [hH_ne]; ring
              _ < 1 * (H ^ T + 1) := by
                  have h1 : 1 / (2 * H ^ T) ≤ 1 / 4 :=
                    one_div_le_one_div_of_le (by norm_num) (by linarith)
                  have h2 : 0 < 1 / H := one_div_pos.mpr (by linarith)
                  linarith
          exact le_of_lt ((mul_lt_mul_iff_left₀ hadd).mp (lt_trans harg_lt hnum_lt))
      · have hiter_T := iterate_genTentMap_sub_of_gt_one hH hp_lt hp_gt1
        have hiter_T_neg : (genTentMap H)^[T] x₀ < 0 := by
          rw [hiter_T]
          exact mul_neg_of_pos_of_neg (pow_pos (by linarith) _) (by linarith)
        refine tentControlMap_mem_Icc_of_arg_mem_Icc (by linarith) T ϑ x₀ ?_ ?_
        · rw [negParamLower_apply, div_lt_iff₀ hadd] at hlo
          have harg_gt : (H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (genTentMap H)^[T] x₀ <
              tentControlArg H T ϑ x₀ * (H ^ T + 1) := by
            rw [tentControlArg_apply]; nlinarith [hx₀.1, hiter_T_neg]
          obtain ⟨hx_lb, _⟩ := tent_pullback_chain x₀ hH hp1 p hp1 le_rfl
          rw [Nat.sub_self, Function.iterate_zero, id_eq] at hx_lb
          have hHT_sub : 0 < H ^ T - 1 / H := by linarith
          obtain ⟨r, hr⟩ : ∃ r : ℕ, T - p = r + 1 := ⟨T - p - 1, by omega⟩
          have hp_add : p + (r + 1) = T := by omega
          have hpow_cmp : 1 / H ^ (p + 1) * (genTentMap H)^[p] x₀ ≤
              H ^ r * (genTentMap H)^[p] x₀ :=
            mul_le_mul_of_nonneg_right
              (le_trans (div_le_self zero_le_one
                (by linarith [two_le_pow_of_two_le hH (by omega : 0 < p + 1)]))
                (one_le_pow₀ (by linarith)))
              (by linarith)
          have hnum_pos : 0 < (H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (genTentMap H)^[T] x₀ := by
            calc (0 : ℝ)
                < H ^ r := pow_pos (by linarith) r
              _ ≤ (1 + 1 / H) * H ^ (r + 1) - 2 * H ^ r * (H / 2) := by
                  rw [pow_succ']; field_simp [hH_ne]
                  nlinarith [pow_nonneg (by linarith : 0 ≤ H) r]
              _ ≤ (1 + 1 / H) * H ^ (r + 1) - 2 * H ^ r * (genTentMap H)^[p] x₀ := by gcongr
              _ ≤ (1 + 1 / H) * H ^ (r + 1) - H ^ r * (genTentMap H)^[p] x₀ -
                    1 / H ^ (p + 1) * (genTentMap H)^[p] x₀ := by linarith
              _ = (H ^ T - 1 / H) * (1 / H ^ p * (genTentMap H)^[p] x₀) +
                    (1 + 1 / H) * (H ^ (r + 1) * (1 - (genTentMap H)^[p] x₀)) := by
                  rw [← hp_add, pow_add H p (r + 1), pow_succ' H p, pow_succ' H r]
                  field_simp [hH_ne]; ring
              _ ≤ (H ^ T - 1 / H) * x₀ + (1 + 1 / H) * (genTentMap H)^[T] x₀ := by
                  rw [hiter_T, hr]; gcongr
          exact le_of_lt ((mul_pos_iff_of_pos_right hadd).mp (lt_trans hnum_pos harg_gt))
        · rw [tentControlArg_apply]; nlinarith [hx1, hiter_T_neg]

/-- **Repaired Global Theorem for $\mu < 0$**: for $H \ge 2$, $T \ge 1$, and
$\mathrm{negParamLower}\ H\ T < \vartheta \le \mathrm{negParamMid}\ H\ T$:
1. The interval $[0, H/2]$ is mapped into itself and forward invariant under
   `tentControlMap H T ϑ`.
2. Every $T$-cycle of `genTentMap H` with negative multiplier $\mu < 0$ is locally asymptotically
   stable for `tentControlMap H T ϑ`. -/
theorem tentControlMap_negParam_invariant_and_stable {H : ℝ} (hH : 2 ≤ H)
    {T : ℕ} (hT : 0 < T) {ϑ : ℝ} (hlo : negParamLower H T < ϑ)
    (hhi : ϑ ≤ negParamMid H T) :
    Set.MapsTo (tentControlMap H T ϑ) (Set.Icc 0 (H / 2)) (Set.Icc 0 (H / 2)) ∧
      (∀ x₀ ∈ Set.Icc 0 (H / 2), ∀ k : ℕ,
        (tentControlMap H T ϑ)^[k] x₀ ∈ Set.Icc 0 (H / 2)) ∧
      (∀ (η : Fin T → ℝ), IsCycle (genTentMap H) T η → tentCycleMultiplier H η < 0 →
        IsLocallyAsymptoticallyStableCycle (tentControlMap H T ϑ) T η) := by
  have hmaps : Set.MapsTo (tentControlMap H T ϑ) (Set.Icc 0 (H / 2)) (Set.Icc 0 (H / 2)) :=
    fun _ hx₀ ↦ tentControlMap_negParam_mapsTo hH hT hlo hhi hx₀
  refine ⟨hmaps, fun x₀ hx₀ k ↦ hmaps.iterate k hx₀, fun η hcyc hneg ↦ ?_⟩
  exact tentCycle_locallyAsymptoticallyStable_of_negParam hH hcyc hneg hlo
    (lt_of_le_of_lt hhi (negParamMid_lt_negParamUpper hH hT))

/-- Counterexample showing that at $H = 3, T = 2, \vartheta = 22 / 25$, the spurious controlled
period-$2$ cycle $\eta = [186 / 395, 63 / 79]$ has negative multiplier $\mu = -9 < 0$ yet is not a
cycle of `genTentMap 3` and is locally unstable for `tentControlMap 3 2 (22 / 25)`. -/
theorem tentControl_neg_spurious_cycle_counterexample :
    let η : Fin 2 → ℝ := ![186 / 395, 63 / 79]
    negParamLower 3 2 < 22 / 25 ∧
      22 / 25 ≤ negParamMid 3 2 ∧
      IsCycle (tentControlMap 3 2 (22 / 25)) 2 η ∧
      tentCycleMultiplier 3 η < 0 ∧
      ¬ IsCycle (genTentMap 3) 2 η ∧
      ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap 3 2 (22 / 25)) 2 η := by
  intro η
  have hlo : negParamLower 3 2 < 22 / 25 := by simp only [negParamLower_apply]; norm_num
  have hhi : 22 / 25 ≤ negParamMid 3 2 := by simp only [negParamMid_apply]; norm_num
  have h01 : tentControlMap 3 2 (22 / 25) (η 0) = η 1 := by
    simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, tentControlMap_apply,
      tentControlArg_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, genTentMap_apply]; norm_num
  have h10 : tentControlMap 3 2 (22 / 25) (η 1) = η 0 := by
    simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, tentControlMap_apply,
      tentControlArg_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, genTentMap_apply]; norm_num
  have hcyc : IsCycle (tentControlMap 3 2 (22 / 25)) 2 η :=
    isCycle_two_of_ne_and_eq (by simp [η]; norm_num) h01 h10
  have hmult : tentCycleMultiplier 3 η < 0 := by
    simp only [η, tentCycleMultiplier_apply, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, tentBranchSlope_apply]; norm_num
  have hnot_cyc : ¬ IsCycle (genTentMap 3) 2 η := by
    intro hc; have hm := hc.map_eq 0
    simp only [η, Fin.val_zero, zero_add, Fin.isValue, Matrix.cons_val_zero, genTentMap_apply] at hm
    norm_num at hm
  have hnot_stab : ¬ IsLocallyAsymptoticallyStableCycle (tentControlMap 3 2 (22 / 25)) 2 η := by
    refine not_stable_periodTwo_of_ne_half (22 / 25) hcyc ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, tentControlArg_apply,
        Function.iterate_succ, Function.comp_apply, genTentMap_apply, tentBranchSlope_apply] <;>
      norm_num
  exact ⟨hlo, hhi, hcyc, hmult, hnot_cyc, hnot_stab⟩

end NegativeMultiplierRegime

end Papers.arxiv_2111_08904
