module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niangjun Chen, Christian Kurniawan, Yorie
   Nakahira, Lijun Chen, Steven H. Low, "Smoothed Least-Laxity-First Algorithm for EV Charging",
   arXiv:2102.08610 (v1), https://arxiv.org/abs/2102.08610, DOI:
   https://doi.org/10.1109/TSG.2021.3138615. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.WithBot
public import «Papers».arxiv_2102_08610.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vehicle Laxity Dynamics, Feasibility Characterization, and Offline Laxity Optimization

This module formalizes vehicle laxity $\ell_i(t)$, its one-step recurrence and monotonicity bounds,
the characterization of schedule and online-algorithm feasibility via non-negative laxity, and the
offline laxity maximization problem under standard Lean axioms, following Section II-C of Niangjun
Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, and Steven H. Low, *Smoothed
Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».Instance.laxityOfRem`, `Papers.«arxiv-2102.08610».Instance.laxity`,
  `Papers.«arxiv-2102.08610».Instance.extLaxity`: vehicle laxity $\ell_i(t)$ in $\mathbb{R}$ and
  extended laxity in `WithTop ℝ`.
* `Papers.«arxiv-2102.08610».Instance.laxity_succ_of_lt_d`,
  `Papers.«arxiv-2102.08610».Instance.laxity_sub_one_le_laxity_succ`,
  `Papers.«arxiv-2102.08610».Instance.laxity_succ_le_laxity`,
  `Papers.«arxiv-2102.08610».Instance.laxity_updates_of_rate_zero`: one-step laxity dynamics and
  bounds.
* `Papers.«arxiv-2102.08610».Instance.isFeasibleSchedule_iff_laxity_nonneg`,
  `Papers.«arxiv-2102.08610».OnlineAlgorithm.laxity_nonneg_of_isFeasibleOn`,
  `Papers.«arxiv-2102.08610».OnlineAlgorithm.isFeasibleOn_iff_laxity_nonneg`: non-negative laxity
  characterization of feasibility.
* `Papers.«arxiv-2102.08610».Instance.offlineLaxityObj`,
  `Papers.«arxiv-2102.08610».Instance.corollary_feasibility_of_optimization_problem`: offline
  laxity maximization objective and its feasibility and optimality on offline-feasible instances.
* `Papers.«arxiv-2102.08610».Instance.powerAugmented`,
  `Papers.«arxiv-2102.08610».OnlineAlgorithm.IsPowerFeasible`,
  `Papers.«arxiv-2102.08610».Instance.powerRateAugmented`,
  `Papers.«arxiv-2102.08610».OnlineAlgorithm.IsPowerRateFeasible`: $\epsilon$-power and
  $\epsilon$-power+rate augmented instances and feasibility predicates.

## Source correspondence

* `\label{definition:laxity}`: `Instance.laxityOfRem`, `Instance.laxity`, `Instance.extLaxity`,
  `Instance.laxity_succ_of_lt_d`.
* `\label{eq:z_bound}`, `\label{eq:z_updates}`: `Instance.laxity_sub_one_le_laxity_succ`,
  `Instance.laxity_succ_le_laxity`, `Instance.laxity_updates_of_rate_zero`.
* `\label{proposition:feasibility condition}`: `OnlineAlgorithm.laxity_nonneg_of_isFeasibleOn`,
  `Instance.isFeasibleSchedule_iff_laxity_nonneg`,
  `OnlineAlgorithm.isFeasibleOn_iff_laxity_nonneg`,
  `OnlineAlgorithm.isFeasibleOn_iff_extLaxity_nonneg`.
* `\label{eq:offline_laxity}`, `\label{corollary:feasibility of optimization problem}`:
  `Instance.offlineLaxityObj`, `Instance.corollary_feasibility_of_optimization_problem`.
* `\label{definition:pa_inst}`, `\label{definition:pa_feasibl}`:
  `Instance.powerAugmented`, `OnlineAlgorithm.IsPowerFeasible`.
* `\label{definition:pra_inst}`, `\label{definition:pra_feasibl}`:
  `Instance.powerRateAugmented`, `OnlineAlgorithm.IsPowerRateFeasible`.

## Formalization notes

* In the unnumbered display immediately after `\label{definition:laxity}`, the one-step laxity
  update for $t < d_i$ is written with $- r_i(t) / \bar{r}_i$ rather than $+ r_i(t) / \bar{r}_i$;
  since $e_i(t+1) = e_i(t) - r_i(t)$, subtracting $e_i(t+1) / \bar{r}_i$ gives
  $\ell_i(t+1) = \ell_i(t) - 1 + r_i(t) / \bar{r}_i$, matching `\label{eq:z_bound}` and Section
  II-C.
* In `\label{proposition:feasibility condition}`, the forward implication holds unconditionally
  (`OnlineAlgorithm.laxity_nonneg_of_isFeasibleOn`), while the reverse implication requires the
  algorithm's rates to satisfy the per-step rate, power, and remaining-demand constraints
  (`Instance.StepFeasible`, see `Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2102_08610

namespace Instance

section Laxity

variable {V : Type*}

/-- Real laxity formula $[d_i - t]^+ - e_i(t) / \bar{r}_i$ given a remaining-energy vector `remE`
at time $t$. -/
noncomputable def laxityOfRem (I : Instance V) (remE : V → ℝ) (t : ℕ) (i : V) : ℝ :=
  max ((I.d i : ℝ) - (t : ℝ)) 0 - remE i / I.rBar i

theorem laxityOfRem_def (I : Instance V) (remE : V → ℝ) (t : ℕ) (i : V) :
    I.laxityOfRem remE t i = max ((I.d i : ℝ) - (t : ℝ)) 0 - remE i / I.rBar i := by
  rfl

@[simp]
theorem laxityOfRem_apply (I : Instance V) (remE : V → ℝ) (t : ℕ) (i : V) :
    I.laxityOfRem remE t i = max ((I.d i : ℝ) - (t : ℝ)) 0 - remE i / I.rBar i := by
  rfl

/-- Real laxity $\ell_i(t) = [d_i - t]^+ - e_i(t) / \bar{r}_i$ of EV $i$ at time $t$ under
schedule `r`. -/
noncomputable def laxity (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) : ℝ :=
  I.laxityOfRem (fun j ↦ I.remEnergy r j t) t i

theorem laxity_def (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    I.laxity r i t = I.laxityOfRem (fun j ↦ I.remEnergy r j t) t i := by
  rfl

theorem laxity_eq (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    I.laxity r i t = max ((I.d i : ℝ) - (t : ℝ)) 0 - I.remEnergy r i t / I.rBar i := by
  rfl

/-- Extended laxity $\ell_i(t) \in \mathbb{R} \cup \{+\infty\}$ equal to
$[d_i - t]^+ - e_i(t)/\bar{r}_i$ for $t \ge a_i$ and $+\infty$ for $t < a_i$. -/
noncomputable def extLaxity (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) : WithTop ℝ :=
  if I.a i ≤ t then ↑(I.laxity r i t) else ⊤

theorem extLaxity_def (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    I.extLaxity r i t = if I.a i ≤ t then ↑(I.laxity r i t) else ⊤ := by
  rfl

theorem extLaxity_of_a_le (I : Instance V) (r : V → ℕ → ℝ) (i : V) {t : ℕ} (ht : I.a i ≤ t) :
    I.extLaxity r i t = ↑(I.laxity r i t) :=
  ite_eq_left_iff.mpr (fun h ↦ absurd ht h)

theorem extLaxity_of_lt_a (I : Instance V) (r : V → ℕ → ℝ) (i : V) {t : ℕ} (ht : t < I.a i) :
    I.extLaxity r i t = ⊤ :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))

/-- For $t \le d_i$, the projection $[d_i - t]^+$ simplifies to $d_i - t$. -/
theorem laxity_of_le_d (I : Instance V) (r : V → ℕ → ℝ) (i : V) {t : ℕ} (ht : t ≤ I.d i) :
    I.laxity r i t = ((I.d i : ℝ) - (t : ℝ)) - I.remEnergy r i t / I.rBar i := by
  rw [laxity_eq, max_eq_left]
  exact sub_nonneg.mpr (Nat.cast_le.mpr ht)

/-- For $t < d_i$, $\ell_i(t) = (d_i - t) - e_i(t) / \bar{r}_i$. -/
theorem laxity_of_lt_d (I : Instance V) (r : V → ℕ → ℝ) (i : V) {t : ℕ} (ht : t < I.d i) :
    I.laxity r i t = ((I.d i : ℝ) - (t : ℝ)) - I.remEnergy r i t / I.rBar i :=
  I.laxity_of_le_d r i ht.le

/-- For $t \ge d_i$, $[d_i - t]^+ = 0$ and $\ell_i(t) = - e_i(t) / \bar{r}_i$. -/
theorem laxity_of_d_le (I : Instance V) (r : V → ℕ → ℝ) (i : V) {t : ℕ} (ht : I.d i ≤ t) :
    I.laxity r i t = - (I.remEnergy r i t / I.rBar i) := by
  rw [laxity_eq, max_eq_right, zero_sub]
  exact sub_nonpos.mpr (Nat.cast_le.mpr ht)

/-- One-step laxity evolution before departure ($t < d_i$):
$\ell_i(t+1) = \ell_i(t) - 1 + r_i(t) / \bar{r}_i$. -/
theorem laxity_succ_of_lt_d (I : Instance V) (r : V → ℕ → ℝ) (i : V) {t : ℕ} (ht : t < I.d i) :
    I.laxity r i (t + 1) = I.laxity r i t - 1 + r i t / I.rBar i := by
  have hle : t + 1 ≤ I.d i := ht
  rw [I.laxity_of_le_d r i hle, I.laxity_of_lt_d r i ht, remEnergy_succ, Nat.cast_add,
    Nat.cast_one]
  ring

/-- One-step laxity invariance at or after departure ($d_i \le t$) when $r_i(t) = 0$. -/
theorem laxity_succ_of_d_le (I : Instance V) (r : V → ℕ → ℝ) (i : V) {t : ℕ}
    (ht : I.d i ≤ t) (hr : r i t = 0) :
    I.laxity r i (t + 1) = I.laxity r i t := by
  have hle : I.d i ≤ t + 1 := le_trans ht (Nat.le_succ t)
  rw [I.laxity_of_d_le r i hle, I.laxity_of_d_le r i ht, remEnergy_succ, hr, sub_zero]

/-- Laxity update when $r_i(t) = 0$: $\ell_i(t+1) = \ell_i(t) - 1$ if $t < d_i$, and
$\ell_i(t+1) = \ell_i(t)$ if $t \ge d_i$. -/
theorem laxity_updates_of_rate_zero (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ)
    (hr : r i t = 0) :
    I.laxity r i (t + 1) = if t < I.d i then I.laxity r i t - 1 else I.laxity r i t := by
  split_ifs with ht
  · rw [I.laxity_succ_of_lt_d r i ht, hr, zero_div, add_zero]
  · exact I.laxity_succ_of_d_le r i (not_lt.mp ht) hr

/-- Lower bound $\ell_i(t) - 1 \le \ell_i(t+1)$ under the rate constraint. -/
theorem laxity_sub_one_le_laxity_succ {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) (i : V) (t : ℕ) :
    I.laxity r i t - 1 ≤ I.laxity r i (t + 1) := by
  by_cases ht : t < I.d i
  · rw [I.laxity_succ_of_lt_d r i ht]
    have hdiv : 0 ≤ r i t / I.rBar i := div_nonneg (I.rate_nonneg hr i t) (I.rBar_nonneg i)
    linarith
  · rw [I.laxity_succ_of_d_le r i (not_lt.mp ht) (I.rate_eq_zero_of_d_le hr (not_lt.mp ht))]
    linarith

/-- Upper bound $\ell_i(t+1) \le \ell_i(t)$ under the rate constraint. -/
theorem laxity_succ_le_laxity {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) (i : V) (t : ℕ) :
    I.laxity r i (t + 1) ≤ I.laxity r i t := by
  by_cases ht : t < I.d i
  · rw [I.laxity_succ_of_lt_d r i ht]
    have hdiv : r i t / I.rBar i ≤ 1 :=
      (div_le_one (I.rBar_pos i)).mpr (I.rate_le_rBar hr i t)
    linarith
  · rw [I.laxity_succ_of_d_le r i (not_lt.mp ht) (I.rate_eq_zero_of_d_le hr (not_lt.mp ht))]

/-- Under `RateConstrained`, laxity $\ell_i(t)$ is monotone non-increasing in $t$. -/
theorem laxity_anti {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r) (i : V) :
    Antitone (I.laxity r i) :=
  antitone_nat_of_succ_le (I.laxity_succ_le_laxity hr i)

/-- Under `RateConstrained`, $\ell_i(t_2) \le \ell_i(t_1)$ whenever $t_1 \le t_2$. -/
theorem laxity_anti_of_le {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) (i : V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    I.laxity r i t₂ ≤ I.laxity r i t₁ :=
  I.laxity_anti hr i ht

/-- Under a feasible schedule, laxity is identically zero at and after departure ($d_i \le t$). -/
theorem laxity_eq_zero_of_d_le_of_isFeasibleSchedule [Fintype V] {I : Instance V}
    {r : V → ℕ → ℝ} (hf : I.IsFeasibleSchedule r) {i : V} {t : ℕ} (ht : I.d i ≤ t) :
    I.laxity r i t = 0 := by
  rw [I.laxity_of_d_le r i ht, I.remEnergy_eq_zero_of_d_le_of_isFeasibleSchedule hf ht,
    zero_div, neg_zero]

/-- Under a feasible schedule, terminal laxity at the horizon $T$ is zero for every EV. -/
theorem laxity_T_eq_zero_of_isFeasibleSchedule [Fintype V] {I : Instance V}
    {r : V → ℕ → ℝ} (hf : I.IsFeasibleSchedule r) (i : V) :
    I.laxity r i I.T = 0 :=
  I.laxity_eq_zero_of_d_le_of_isFeasibleSchedule hf (I.d_le_T i)

/-- Under a feasible schedule, laxity is non-negative at every time $t$. -/
theorem laxity_nonneg_of_isFeasibleSchedule [Fintype V] {I : Instance V}
    {r : V → ℕ → ℝ} (hf : I.IsFeasibleSchedule r) (i : V) (t : ℕ) :
    0 ≤ I.laxity r i t := by
  by_cases ht : t ≤ I.d i
  · have h1 : I.laxity r i (I.d i) ≤ I.laxity r i t :=
      I.laxity_anti_of_le hf.rateConstrained i ht
    have h2 : I.laxity r i (I.d i) = 0 :=
      I.laxity_eq_zero_of_d_le_of_isFeasibleSchedule hf le_rfl
    linarith
  · rw [I.laxity_eq_zero_of_d_le_of_isFeasibleSchedule hf (not_le.mp ht).le]

/-- Under a feasible schedule, extended laxity is non-negative at every time $t$. -/
theorem extLaxity_nonneg_of_isFeasibleSchedule [Fintype V] {I : Instance V}
    {r : V → ℕ → ℝ} (hf : I.IsFeasibleSchedule r) (i : V) (t : ℕ) :
    0 ≤ I.extLaxity r i t := by
  rw [extLaxity_def]
  split_ifs
  · exact WithTop.coe_le_coe.mpr (I.laxity_nonneg_of_isFeasibleSchedule hf i t)
  · exact le_top

/-- A step-feasible schedule `r` is feasible on instance `I` if and only if it yields
non-negative laxity $\ell_i(t) \ge 0$ for all EVs $i \in \mathscr{V}$ and all times
$t \in \mathscr{T}$. -/
theorem isFeasibleSchedule_iff_laxity_nonneg [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hv : I.StepFeasible r) :
    I.IsFeasibleSchedule r ↔ ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.laxity r i t := by
  refine ⟨fun hf i t _ ↦ I.laxity_nonneg_of_isFeasibleSchedule hf i t, fun hl ↦ ?_⟩
  rw [stepFeasible_iff] at hv
  rw [isFeasibleSchedule_iff]
  refine ⟨hv.1, hv.2.1, (I.energyConstrained_iff_remEnergy_d_eq_zero hv.1).mpr fun i ↦ ?_⟩
  have hnonneg : 0 ≤ I.remEnergy r i (I.d i) := by
    refine I.remEnergy_nonneg_of_stepFeasible ?_ i (I.d i)
    exact stepFeasible_iff.mpr hv
  have hlax : 0 ≤ I.laxity r i (I.d i) := hl i (I.d i) (I.d_mem_timeHorizon i)
  rw [I.laxity_of_d_le r i le_rfl] at hlax
  have hdiv_nonpos : I.remEnergy r i (I.d i) / I.rBar i ≤ 0 := neg_nonneg.mp hlax
  have hdiv_nonneg : 0 ≤ I.remEnergy r i (I.d i) / I.rBar i :=
    div_nonneg hnonneg (I.rBar_nonneg i)
  have hdiv_zero : I.remEnergy r i (I.d i) / I.rBar i = 0 :=
    le_antisymm hdiv_nonpos hdiv_nonneg
  exact (div_eq_zero_iff.mp hdiv_zero).resolve_right (I.rBar_ne_zero i)

/-- A step-feasible schedule `r` is feasible on instance `I` if and only if it yields
non-negative extended laxity $\ell_i(t) \ge 0$ for all EVs $i \in \mathscr{V}$ and all times
$t \in \mathscr{T}$. -/
theorem isFeasibleSchedule_iff_extLaxity_nonneg [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hv : I.StepFeasible r) :
    I.IsFeasibleSchedule r ↔ ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.extLaxity r i t := by
  refine ⟨fun hf i t _ ↦ I.extLaxity_nonneg_of_isFeasibleSchedule hf i t, fun hl ↦ ?_⟩
  rw [I.isFeasibleSchedule_iff_laxity_nonneg hv]
  have hrc : I.RateConstrained r := (stepFeasible_iff.mp hv).1
  intro i t _
  by_cases ht : t ≤ I.d i
  · have hext : 0 ≤ I.extLaxity r i (I.d i) := hl i (I.d i) (I.d_mem_timeHorizon i)
    rw [I.extLaxity_of_a_le r i (I.a_lt_d i).le] at hext
    have hd : 0 ≤ I.laxity r i (I.d i) := WithTop.coe_le_coe.mp hext
    exact le_trans hd (I.laxity_anti_of_le hrc i ht)
  · have hdle : I.d i ≤ t := (not_le.mp ht).le
    rw [I.laxity_of_d_le r i hdle, I.remEnergy_eq_of_d_le hrc hdle,
      ← I.laxity_of_d_le r i le_rfl]
    have hext : 0 ≤ I.extLaxity r i (I.d i) := hl i (I.d i) (I.d_mem_timeHorizon i)
    rw [I.extLaxity_of_a_le r i (I.a_lt_d i).le] at hext
    exact WithTop.coe_le_coe.mp hext

/-- Objective function $\sum_{i \in \mathscr{V}} \bar{r}_i f(\ell_i(T))$ of the offline laxity
optimization problem. -/
noncomputable def offlineLaxityObj [Fintype V] (I : Instance V) (f : ℝ → ℝ)
    (r : V → ℕ → ℝ) : ℝ :=
  ∑ i : V, I.rBar i * f (I.laxity r i I.T)

theorem offlineLaxityObj_def [Fintype V] (I : Instance V) (f : ℝ → ℝ) (r : V → ℕ → ℝ) :
    I.offlineLaxityObj f r = ∑ i : V, I.rBar i * f (I.laxity r i I.T) := by
  rfl

/-- Every feasible schedule achieves terminal laxity $\ell_i(T) = 0$ and objective value
$\sum_{i \in \mathscr{V}} \bar{r}_i f(0)$ in the offline laxity optimization problem. -/
theorem offlineLaxityObj_eq_of_isFeasibleSchedule [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hf : I.IsFeasibleSchedule r) (f : ℝ → ℝ) :
    I.offlineLaxityObj f r = ∑ i : V, I.rBar i * f 0 := by
  rw [offlineLaxityObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [I.laxity_T_eq_zero_of_isFeasibleSchedule hf i]

/-- For any offline-feasible instance $\mathscr{I}$, the offline laxity optimization problem has
a feasible solution `r` yielding non-negative laxities across $\mathscr{T}$, achieving terminal
laxities $\ell_i(T) = 0$ for all $i \in \mathscr{V}$, and attaining the maximum objective value
$\sum_{i \in \mathscr{V}} \bar{r}_i f(0)$ over all feasible schedules. -/
theorem corollary_feasibility_of_optimization_problem [Fintype V] {I : Instance V}
    (hI : I.IsOfflineFeasible) (f : ℝ → ℝ) :
    ∃ r, I.IsFeasibleSchedule r ∧
      (∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.laxity r i t) ∧
      (∀ i, I.laxity r i I.T = 0) ∧
      I.offlineLaxityObj f r = ∑ i : V, I.rBar i * f 0 ∧
      ∀ r', I.IsFeasibleSchedule r' → I.offlineLaxityObj f r' ≤ I.offlineLaxityObj f r := by
  rcases isOfflineFeasible_iff.mp hI with ⟨r, hr⟩
  refine ⟨r, hr, fun i t _ ↦ I.laxity_nonneg_of_isFeasibleSchedule hr i t,
    I.laxity_T_eq_zero_of_isFeasibleSchedule hr,
    I.offlineLaxityObj_eq_of_isFeasibleSchedule hr f, fun r' hr' ↦ ?_⟩
  rw [I.offlineLaxityObj_eq_of_isFeasibleSchedule hr f,
    I.offlineLaxityObj_eq_of_isFeasibleSchedule hr' f]

end Laxity

end Instance

namespace OnlineAlgorithm

variable {V : Type*} [Fintype V]

/-- Forward direction of the laxity feasibility condition: any online algorithm feasible on
instance `I` produces non-negative laxities across $\mathscr{T}$ (and at all times). -/
theorem laxity_nonneg_of_isFeasibleOn {A : OnlineAlgorithm V} {I : Instance V}
    (h : A.IsFeasibleOn I) (i : V) (t : ℕ) :
    0 ≤ I.laxity (A.run I) i t :=
  I.laxity_nonneg_of_isFeasibleSchedule (isFeasibleOn_iff.mp h) i t

/-- Forward direction in extended laxity: any online algorithm feasible on instance `I` produces
non-negative extended laxities at all times. -/
theorem extLaxity_nonneg_of_isFeasibleOn {A : OnlineAlgorithm V} {I : Instance V}
    (h : A.IsFeasibleOn I) (i : V) (t : ℕ) :
    0 ≤ I.extLaxity (A.run I) i t :=
  I.extLaxity_nonneg_of_isFeasibleSchedule (isFeasibleOn_iff.mp h) i t

/-- An online algorithm `A` generating a step-feasible schedule on instance `I` is feasible on
`I` if and only if its generated laxities are non-negative across the time horizon. -/
theorem isFeasibleOn_iff_laxity_nonneg {A : OnlineAlgorithm V} {I : Instance V}
    (hv : I.StepFeasible (A.run I)) :
    A.IsFeasibleOn I ↔ ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.laxity (A.run I) i t := by
  rw [isFeasibleOn_iff]
  exact I.isFeasibleSchedule_iff_laxity_nonneg hv

/-- An online algorithm `A` generating a step-feasible schedule on instance `I` is feasible on
`I` if and only if its generated extended laxities are non-negative across the time horizon. -/
theorem isFeasibleOn_iff_extLaxity_nonneg {A : OnlineAlgorithm V} {I : Instance V}
    (hv : I.StepFeasible (A.run I)) :
    A.IsFeasibleOn I ↔ ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.extLaxity (A.run I) i t := by
  rw [isFeasibleOn_iff]
  exact I.isFeasibleSchedule_iff_extLaxity_nonneg hv

end OnlineAlgorithm

namespace Instance

section Augmentation

variable {V : Type*}

/-- The $\epsilon$-power augmented instance $\mathscr{I}_p(\epsilon) =
\{a_i, d_i, e_i, \bar{r}_i; (1 + \epsilon) P(t)\}$ for $1 + \epsilon \ge 0$. -/
def powerAugmented (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) : Instance V where
  T := I.T
  a := I.a
  d := I.d
  e := I.e
  rBar := I.rBar
  P t := (1 + ε) * I.P t
  rBarMin := I.rBarMin
  rBarMax := I.rBarMax
  PMin := (1 + ε) * I.PMin
  PMax := (1 + ε) * I.PMax
  a_lt_d := I.a_lt_d
  d_le_T := I.d_le_T
  e_nonneg := I.e_nonneg
  rBarMin_pos := I.rBarMin_pos
  rBarMin_le := I.rBarMin_le
  le_rBarMax := I.le_rBarMax
  PMin_nonneg := mul_nonneg hε I.PMin_nonneg
  PMin_le t := mul_le_mul_of_nonneg_left (I.PMin_le t) hε
  le_PMax t := mul_le_mul_of_nonneg_left (I.le_PMax t) hε

@[simp]
theorem powerAugmented_T (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).T = I.T := by rfl

@[simp]
theorem powerAugmented_a (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).a = I.a := by rfl

@[simp]
theorem powerAugmented_d (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).d = I.d := by rfl

@[simp]
theorem powerAugmented_e (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).e = I.e := by rfl

@[simp]
theorem powerAugmented_rBar (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).rBar = I.rBar := by rfl

@[simp]
theorem powerAugmented_P (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) (t : ℕ) :
    (I.powerAugmented ε hε).P t = (1 + ε) * I.P t := by rfl

@[simp]
theorem powerAugmented_PMin (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).PMin = (1 + ε) * I.PMin := by rfl

@[simp]
theorem powerAugmented_PMax (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).PMax = (1 + ε) * I.PMax := by rfl

@[simp]
theorem powerAugmented_rBarMin (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).rBarMin = I.rBarMin := by rfl

@[simp]
theorem powerAugmented_rBarMax (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).rBarMax = I.rBarMax := by rfl

@[simp]
theorem powerAugmented_timeHorizon (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    (I.powerAugmented ε hε).timeHorizon = I.timeHorizon := by
  ext t
  simp

@[simp]
theorem powerAugmented_remEnergy (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε)
    (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    (I.powerAugmented ε hε).remEnergy r i t = I.remEnergy r i t := by
  simp [remEnergy_def]

@[simp]
theorem powerAugmented_laxity (I : Instance V) (ε : ℝ) (hε : 0 ≤ 1 + ε)
    (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    (I.powerAugmented ε hε).laxity r i t = I.laxity r i t := by
  simp [laxity_eq]

/-- The $\epsilon$-power+rate augmented instance $\mathscr{I}_{pr}(\epsilon) =
\{a_i, d_i, e_i, (1 + \epsilon)\bar{r}_i; (1 + \epsilon) P(t)\}$ for $1 + \epsilon > 0$. -/
def powerRateAugmented (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) : Instance V where
  T := I.T
  a := I.a
  d := I.d
  e := I.e
  rBar i := (1 + ε) * I.rBar i
  P t := (1 + ε) * I.P t
  rBarMin := (1 + ε) * I.rBarMin
  rBarMax := (1 + ε) * I.rBarMax
  PMin := (1 + ε) * I.PMin
  PMax := (1 + ε) * I.PMax
  a_lt_d := I.a_lt_d
  d_le_T := I.d_le_T
  e_nonneg := I.e_nonneg
  rBarMin_pos := mul_pos hε I.rBarMin_pos
  rBarMin_le i := mul_le_mul_of_nonneg_left (I.rBarMin_le i) hε.le
  le_rBarMax i := mul_le_mul_of_nonneg_left (I.le_rBarMax i) hε.le
  PMin_nonneg := mul_nonneg hε.le I.PMin_nonneg
  PMin_le t := mul_le_mul_of_nonneg_left (I.PMin_le t) hε.le
  le_PMax t := mul_le_mul_of_nonneg_left (I.le_PMax t) hε.le

@[simp]
theorem powerRateAugmented_T (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).T = I.T := by rfl

@[simp]
theorem powerRateAugmented_a (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).a = I.a := by rfl

@[simp]
theorem powerRateAugmented_d (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).d = I.d := by rfl

@[simp]
theorem powerRateAugmented_e (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).e = I.e := by rfl

@[simp]
theorem powerRateAugmented_rBar (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) (i : V) :
    (I.powerRateAugmented ε hε).rBar i = (1 + ε) * I.rBar i := by rfl

@[simp]
theorem powerRateAugmented_P (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) (t : ℕ) :
    (I.powerRateAugmented ε hε).P t = (1 + ε) * I.P t := by rfl

@[simp]
theorem powerRateAugmented_PMin (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).PMin = (1 + ε) * I.PMin := by rfl

@[simp]
theorem powerRateAugmented_PMax (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).PMax = (1 + ε) * I.PMax := by rfl

@[simp]
theorem powerRateAugmented_rBarMin (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).rBarMin = (1 + ε) * I.rBarMin := by rfl

@[simp]
theorem powerRateAugmented_rBarMax (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).rBarMax = (1 + ε) * I.rBarMax := by rfl

@[simp]
theorem powerRateAugmented_timeHorizon (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε) :
    (I.powerRateAugmented ε hε).timeHorizon = I.timeHorizon := by
  ext t
  simp

@[simp]
theorem powerRateAugmented_remEnergy (I : Instance V) (ε : ℝ) (hε : 0 < 1 + ε)
    (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    (I.powerRateAugmented ε hε).remEnergy r i t = I.remEnergy r i t := by
  simp [remEnergy_def]

end Augmentation

end Instance

namespace OnlineAlgorithm

variable {V : Type*} [Fintype V]

/-- An online algorithm `A` is $\epsilon$-power feasible on an instance `I` if `A` is feasible on
the $\epsilon$-power augmented instance `I.powerAugmented ε hε`. -/
def IsPowerFeasibleOn (A : OnlineAlgorithm V) (I : Instance V)
    (ε : ℝ) (hε : 0 ≤ 1 + ε) : Prop :=
  A.IsFeasibleOn (I.powerAugmented ε hε)

theorem isPowerFeasibleOn_def (A : OnlineAlgorithm V) (I : Instance V)
    (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    A.IsPowerFeasibleOn I ε hε = A.IsFeasibleOn (I.powerAugmented ε hε) := by
  rfl

@[simp]
theorem isPowerFeasibleOn_iff {A : OnlineAlgorithm V} {I : Instance V}
    {ε : ℝ} {hε : 0 ≤ 1 + ε} :
    A.IsPowerFeasibleOn I ε hε ↔ A.IsFeasibleOn (I.powerAugmented ε hε) := by
  rfl

/-- An online algorithm `A` is $\epsilon$-power feasible (over vehicle set `V`) if for every
offline-feasible instance `I : Instance V`, `A` is feasible on `I.powerAugmented ε hε`. -/
def IsPowerFeasible (A : OnlineAlgorithm V) (ε : ℝ) (hε : 0 ≤ 1 + ε) : Prop :=
  ∀ I : Instance V, I.IsOfflineFeasible → A.IsFeasibleOn (I.powerAugmented ε hε)

theorem isPowerFeasible_def (A : OnlineAlgorithm V) (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    A.IsPowerFeasible ε hε =
      (∀ I : Instance V, I.IsOfflineFeasible → A.IsFeasibleOn (I.powerAugmented ε hε)) := by
  rfl

@[simp]
theorem isPowerFeasible_iff {A : OnlineAlgorithm V} {ε : ℝ} {hε : 0 ≤ 1 + ε} :
    A.IsPowerFeasible ε hε ↔
      ∀ I : Instance V, I.IsOfflineFeasible → A.IsFeasibleOn (I.powerAugmented ε hε) := by
  rfl

/-- An online algorithm `A` is $\epsilon$-power+rate feasible on an instance `I` if `A` is
feasible on the $\epsilon$-power+rate augmented instance `I.powerRateAugmented ε hε`. -/
def IsPowerRateFeasibleOn (A : OnlineAlgorithm V) (I : Instance V)
    (ε : ℝ) (hε : 0 < 1 + ε) : Prop :=
  A.IsFeasibleOn (I.powerRateAugmented ε hε)

theorem isPowerRateFeasibleOn_def (A : OnlineAlgorithm V) (I : Instance V)
    (ε : ℝ) (hε : 0 < 1 + ε) :
    A.IsPowerRateFeasibleOn I ε hε = A.IsFeasibleOn (I.powerRateAugmented ε hε) := by
  rfl

@[simp]
theorem isPowerRateFeasibleOn_iff {A : OnlineAlgorithm V} {I : Instance V}
    {ε : ℝ} {hε : 0 < 1 + ε} :
    A.IsPowerRateFeasibleOn I ε hε ↔ A.IsFeasibleOn (I.powerRateAugmented ε hε) := by
  rfl

/-- An online algorithm `A` is $\epsilon$-power+rate feasible (over vehicle set `V`) if for every
offline-feasible instance `I : Instance V`, `A` is feasible on `I.powerRateAugmented ε hε`. -/
def IsPowerRateFeasible (A : OnlineAlgorithm V) (ε : ℝ) (hε : 0 < 1 + ε) : Prop :=
  ∀ I : Instance V, I.IsOfflineFeasible → A.IsFeasibleOn (I.powerRateAugmented ε hε)

theorem isPowerRateFeasible_def (A : OnlineAlgorithm V) (ε : ℝ) (hε : 0 < 1 + ε) :
    A.IsPowerRateFeasible ε hε =
      (∀ I : Instance V, I.IsOfflineFeasible → A.IsFeasibleOn (I.powerRateAugmented ε hε)) := by
  rfl

@[simp]
theorem isPowerRateFeasible_iff {A : OnlineAlgorithm V} {ε : ℝ} {hε : 0 < 1 + ε} :
    A.IsPowerRateFeasible ε hε ↔
      ∀ I : Instance V, I.IsOfflineFeasible → A.IsFeasibleOn (I.powerRateAugmented ε hε) := by
  rfl

end OnlineAlgorithm

end Papers.arxiv_2102_08610
