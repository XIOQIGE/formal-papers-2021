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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EV Charging System Model, Online Algorithms, and Resource Augmentation Definitions

This module formalizes the discrete-time electric vehicle (EV) charging system model, problem
instances, rate/power/energy feasibility constraints, and causal online charging algorithms under
standard Lean axioms, following Sections II-A and II-B (together with Tables I and II) of Niangjun
Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, and Steven H. Low, *Smoothed
Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».Instance`: EV charging problem instance
  $\mathscr{I} = \{a_i, d_i, e_i, \bar{r}_i; P(t)\}_{i \in \mathscr{V}, t \in \mathscr{T}}$.
* `Papers.«arxiv-2102.08610».energySupplied`, `Papers.«arxiv-2102.08610».Instance.timeHorizon`,
  `Papers.«arxiv-2102.08610».Instance.remEnergy`, `Papers.«arxiv-2102.08610».Instance.activeEVs`,
  `Papers.«arxiv-2102.08610».Instance.arrivedEVs`,
  `Papers.«arxiv-2102.08610».Instance.arrivedInInterval`,
  `Papers.«arxiv-2102.08610».Instance.departedOrFinishedEVs`,
  `Papers.«arxiv-2102.08610».Instance.unfinishedEVs`: set and energy supply notations from
  Tables I and II.
* `Papers.«arxiv-2102.08610».Instance.RateConstrained`,
  `Papers.«arxiv-2102.08610».Instance.PowerConstrained`,
  `Papers.«arxiv-2102.08610».Instance.EnergyConstrained`,
  `Papers.«arxiv-2102.08610».Instance.StepFeasible`,
  `Papers.«arxiv-2102.08610».Instance.IsFeasibleSchedule`,
  `Papers.«arxiv-2102.08610».Instance.IsOfflineFeasible`: system constraints and offline
  feasibility.
* `Papers.«arxiv-2102.08610».OnlineAlgorithm`, `Papers.«arxiv-2102.08610».OnlineAlgorithm.run`,
  `Papers.«arxiv-2102.08610».OnlineAlgorithm.IsFeasibleOn`: causal online charging algorithms and
  online feasibility.

## Source correspondence

* `\label{table:notations 1}`, `\label{table:notations 2}`: `Instance`, `energySupplied`,
  `Instance.timeHorizon`, `Instance.remEnergy`, `Instance.activeEVs`, `Instance.arrivedEVs`,
  `Instance.arrivedInInterval`, `Instance.departedOrFinishedEVs`, `Instance.unfinishedEVs`.
* `\label{eq:rate constraint}`, `\label{eq:power constraint}`,
  `\label{eq:energy demand constraint}`: `Instance.RateConstrained`,
  `Instance.PowerConstrained`, `Instance.EnergyConstrained`.
* `\label{definition:feasible instance}`: `Instance.IsFeasibleSchedule`,
  `Instance.IsOfflineFeasible`.
* `\label{eq:current instance}`, `\label{definition:online algrithm}`,
  `\label{definition:feasibility of an algorithm}`: `OnlineAlgorithm`, `OnlineAlgorithm.run`,
  `OnlineAlgorithm.IsFeasibleOn`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2102_08610

/-- An EV charging problem instance
$\mathscr{I} = \{a_i, d_i, e_i, \bar{r}_i; P(t)\}_{i \in \mathscr{V}, t \in \mathscr{T}}$ over a
vehicle index type `V`. -/
@[ext]
structure Instance (V : Type*) where
  /-- Final discrete time index $T$ of the time horizon $\mathscr{T} = \{0, 1, \dots, T\}$. -/
  T : ℕ
  /-- Arrival time $a_i \in \mathbb{N}$ of EV $i$. -/
  a : V → ℕ
  /-- Departure time $d_i \in \mathbb{N}$ of EV $i$. -/
  d : V → ℕ
  /-- Initial energy demand $e_i \in \mathbb{R}$ of EV $i$. -/
  e : V → ℝ
  /-- Peak charging rate $\bar{r}_i \in \mathbb{R}$ of EV $i$. -/
  rBar : V → ℝ
  /-- Station power limit $P(t) \in \mathbb{R}$ at time $t$. -/
  P : ℕ → ℝ
  /-- Lower bound $\bar{r}_{\min}$ on peak charging rates. -/
  rBarMin : ℝ
  /-- Upper bound $\bar{r}_{\max}$ on peak charging rates. -/
  rBarMax : ℝ
  /-- Lower bound $P_{\min}$ on station power limits. -/
  PMin : ℝ
  /-- Upper bound $P_{\max}$ on station power limits. -/
  PMax : ℝ
  /-- Every EV departs strictly after arrival ($a_i < d_i$). -/
  a_lt_d : ∀ i, a i < d i
  /-- Every EV departs within the time horizon ($d_i \le T$). -/
  d_le_T : ∀ i, d i ≤ T
  /-- Initial energy demands are non-negative ($0 \le e_i$). -/
  e_nonneg : ∀ i, 0 ≤ e i
  /-- Minimum peak charging rate is positive ($0 < \bar{r}_{\min}$). -/
  rBarMin_pos : 0 < rBarMin
  /-- Peak charging rates satisfy $\bar{r}_{\min} \le \bar{r}_i$. -/
  rBarMin_le : ∀ i, rBarMin ≤ rBar i
  /-- Peak charging rates satisfy $\bar{r}_i \le \bar{r}_{\max}$. -/
  le_rBarMax : ∀ i, rBar i ≤ rBarMax
  /-- Minimum station power is non-negative ($0 \le P_{\min}$). -/
  PMin_nonneg : 0 ≤ PMin
  /-- Station power satisfies $P_{\min} \le P(t)$. -/
  PMin_le : ∀ t, PMin ≤ P t
  /-- Station power satisfies $P(t) \le P_{\max}$. -/
  le_PMax : ∀ t, P t ≤ PMax

/-- Total energy $\Psi_{[t_1:t_2]}(\mathscr{S}; \mathscr{I}) =
\sum_{i \in \mathscr{S}} \sum_{\tau = t_1}^{t_2} r_i(\tau)$ supplied to a finite set `S` of EVs
during the discrete time interval $[t_1, t_2]$ under schedule `r`. -/
def energySupplied {V : Type*} (r : V → ℕ → ℝ) (S : Finset V) (t₁ t₂ : ℕ) : ℝ :=
  ∑ i ∈ S, ∑ τ ∈ Finset.Icc t₁ t₂, r i τ

theorem energySupplied_def {V : Type*} (r : V → ℕ → ℝ) (S : Finset V) (t₁ t₂ : ℕ) :
    energySupplied r S t₁ t₂ = ∑ i ∈ S, ∑ τ ∈ Finset.Icc t₁ t₂, r i τ := by
  rfl

@[simp]
theorem energySupplied_empty {V : Type*} (r : V → ℕ → ℝ) (t₁ t₂ : ℕ) :
    energySupplied r ∅ t₁ t₂ = 0 := by
  simp [energySupplied]

@[simp]
theorem energySupplied_singleton {V : Type*} (r : V → ℕ → ℝ) (i : V) (t₁ t₂ : ℕ) :
    energySupplied r {i} t₁ t₂ = ∑ τ ∈ Finset.Icc t₁ t₂, r i τ := by
  simp [energySupplied]

/-- Additivity of `energySupplied` over disjoint vehicle subsets. -/
theorem energySupplied_union {V : Type*} [DecidableEq V] (r : V → ℕ → ℝ) {S₁ S₂ : Finset V}
    (h : Disjoint S₁ S₂) (t₁ t₂ : ℕ) :
    energySupplied r (S₁ ∪ S₂) t₁ t₂ =
      energySupplied r S₁ t₁ t₂ + energySupplied r S₂ t₁ t₂ := by
  simp [energySupplied, Finset.sum_union h]

/-- Interval splitting identity for `energySupplied` across $[t_1, t_2]$ and $[t_2 + 1, t_3]$. -/
theorem energySupplied_add_split {V : Type*} (r : V → ℕ → ℝ) (S : Finset V) {t₁ t₂ t₃ : ℕ}
    (h₁ : t₁ ≤ t₂) (h₂ : t₂ < t₃) :
    energySupplied r S t₁ t₂ + energySupplied r S (t₂ + 1) t₃ =
      energySupplied r S t₁ t₃ := by
  rw [energySupplied_def, energySupplied_def, energySupplied_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdisj : Disjoint (Finset.Icc t₁ t₂) (Finset.Icc (t₂ + 1) t₃) := by
    rw [Finset.disjoint_left]
    intro τ hτ₁ hτ₂
    rw [Finset.mem_Icc] at hτ₁ hτ₂
    omega
  have hunion : Finset.Icc t₁ t₂ ∪ Finset.Icc (t₂ + 1) t₃ = Finset.Icc t₁ t₃ := by
    ext τ
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

namespace Instance

section Basic

variable {V : Type*}

/-- Every EV has a strictly positive peak charging rate ($0 < \bar{r}_i$). -/
theorem rBar_pos (I : Instance V) (i : V) : 0 < I.rBar i :=
  lt_of_lt_of_le I.rBarMin_pos (I.rBarMin_le i)

/-- Every EV has a non-negative peak charging rate ($0 \le \bar{r}_i$). -/
theorem rBar_nonneg (I : Instance V) (i : V) : 0 ≤ I.rBar i :=
  (I.rBar_pos i).le

/-- Every EV's peak charging rate is non-zero ($\bar{r}_i \ne 0$). -/
theorem rBar_ne_zero (I : Instance V) (i : V) : I.rBar i ≠ 0 :=
  (I.rBar_pos i).ne'

/-- The upper bound $\bar{r}_{\max}$ on peak charging rates is positive when `V` is nonempty. -/
theorem rBarMax_pos [Nonempty V] (I : Instance V) : 0 < I.rBarMax :=
  let ⟨i⟩ := ‹Nonempty V›
  lt_of_lt_of_le (I.rBar_pos i) (I.le_rBarMax i)

/-- The station power limit is non-negative at every time slot ($0 \le P(t)$). -/
theorem P_nonneg (I : Instance V) (t : ℕ) : 0 ≤ I.P t :=
  le_trans I.PMin_nonneg (I.PMin_le t)

/-- The upper bound $P_{\max}$ on station power limits is non-negative ($0 \le P_{\max}$). -/
theorem PMax_nonneg (I : Instance V) : 0 ≤ I.PMax :=
  le_trans (I.P_nonneg 0) (I.le_PMax 0)

/-- Every EV arrives before the horizon end ($a_i \le T$). -/
theorem a_le_T (I : Instance V) (i : V) : I.a i ≤ I.T :=
  le_trans (I.a_lt_d i).le (I.d_le_T i)

/-- Every EV arrives strictly before the horizon end ($a_i < T$). -/
theorem a_lt_T (I : Instance V) (i : V) : I.a i < I.T :=
  lt_of_lt_of_le (I.a_lt_d i) (I.d_le_T i)

/-- Discrete time horizon $\mathscr{T} = \{0, 1, \dots, T\}$. -/
def timeHorizon (I : Instance V) : Finset ℕ :=
  Finset.Iic I.T

theorem timeHorizon_def (I : Instance V) : I.timeHorizon = Finset.Iic I.T := by
  rfl

@[simp, grind =]
theorem mem_timeHorizon_iff {I : Instance V} {t : ℕ} :
    t ∈ I.timeHorizon ↔ t ≤ I.T :=
  Finset.mem_Iic

theorem zero_mem_timeHorizon (I : Instance V) : 0 ∈ I.timeHorizon := by
  simp [timeHorizon]

theorem self_mem_timeHorizon (I : Instance V) : I.T ∈ I.timeHorizon := by
  simp [timeHorizon]

theorem d_mem_timeHorizon (I : Instance V) (i : V) : I.d i ∈ I.timeHorizon :=
  mem_timeHorizon_iff.mpr (I.d_le_T i)

theorem a_mem_timeHorizon (I : Instance V) (i : V) : I.a i ∈ I.timeHorizon :=
  mem_timeHorizon_iff.mpr (I.a_le_T i)

/-- Remaining energy demand $e_i(t) = e_i - \sum_{\tau=0}^{t-1} r_i(\tau)$ of EV $i$ at time $t$. -/
def remEnergy (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) : ℝ :=
  I.e i - ∑ τ ∈ Finset.range t, r i τ

theorem remEnergy_def (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    I.remEnergy r i t = I.e i - ∑ τ ∈ Finset.range t, r i τ := by
  rfl

@[simp, grind =]
theorem remEnergy_zero (I : Instance V) (r : V → ℕ → ℝ) (i : V) :
    I.remEnergy r i 0 = I.e i := by
  simp [remEnergy]

/-- One-step recurrence $e_i(t+1) = e_i(t) - r_i(t)$ for remaining energy demand. -/
theorem remEnergy_succ (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    I.remEnergy r i (t + 1) = I.remEnergy r i t - r i t := by
  simp only [remEnergy, Finset.sum_range_succ]
  ring

/-- Expression of $e_i(t+1)$ in terms of cumulative energy supplied
$\Psi_{[0:t]}(\{i\}; \mathscr{I})$. -/
theorem remEnergy_succ_eq_sub_energySupplied (I : Instance V) (r : V → ℕ → ℝ) (i : V) (t : ℕ) :
    I.remEnergy r i (t + 1) = I.e i - energySupplied r {i} 0 t := by
  rw [remEnergy_def, energySupplied_singleton, Nat.range_succ_eq_Icc_zero]

end Basic

section FiniteSets

variable {V : Type*} [Fintype V]

/-- Active EVs $\mathscr{V}_t = V_t = \{i \in \mathscr{V} : a_i \le t < d_i\}$ remaining at the
charging station at time $t$. -/
def activeEVs (I : Instance V) (t : ℕ) : Finset V :=
  Finset.univ.filter (fun i ↦ I.a i ≤ t ∧ t < I.d i)

theorem activeEVs_def (I : Instance V) (t : ℕ) :
    I.activeEVs t = Finset.univ.filter (fun i ↦ I.a i ≤ t ∧ t < I.d i) := by
  rfl

@[simp, grind =]
theorem mem_activeEVs_iff {I : Instance V} {t : ℕ} {i : V} :
    i ∈ I.activeEVs t ↔ I.a i ≤ t ∧ t < I.d i := by
  simp [activeEVs]

/-- Set $A_t = \{i \in \mathscr{V} : a_i \le t\}$ of EVs that have arrived by time $t$. -/
def arrivedEVs (I : Instance V) (t : ℕ) : Finset V :=
  Finset.univ.filter (fun i ↦ I.a i ≤ t)

theorem arrivedEVs_def (I : Instance V) (t : ℕ) :
    I.arrivedEVs t = Finset.univ.filter (fun i ↦ I.a i ≤ t) := by
  rfl

@[simp, grind =]
theorem mem_arrivedEVs_iff {I : Instance V} {t : ℕ} {i : V} :
    i ∈ I.arrivedEVs t ↔ I.a i ≤ t := by
  simp [arrivedEVs]

/-- Every active EV at time $t$ has arrived by time $t$ ($\mathscr{V}_t \subseteq A_t$). -/
theorem activeEVs_subset_arrivedEVs (I : Instance V) (t : ℕ) :
    I.activeEVs t ⊆ I.arrivedEVs t := by
  intro i hi
  rw [mem_activeEVs_iff] at hi
  exact mem_arrivedEVs_iff.mpr hi.1

/-- The arrived EV set $A_t$ grows monotonically with $t$. -/
theorem arrivedEVs_mono (I : Instance V) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    I.arrivedEVs t₁ ⊆ I.arrivedEVs t₂ := by
  intro i hi
  rw [mem_arrivedEVs_iff] at hi ⊢
  exact le_trans hi h

/-- Set $A_{[t_1, t_2]} = \{i \in \mathscr{V} : t_1 \le a_i \le t_2\}$ of EVs arriving during the
interval $[t_1, t_2]$. -/
def arrivedInInterval (I : Instance V) (t₁ t₂ : ℕ) : Finset V :=
  Finset.univ.filter (fun i ↦ t₁ ≤ I.a i ∧ I.a i ≤ t₂)

theorem arrivedInInterval_def (I : Instance V) (t₁ t₂ : ℕ) :
    I.arrivedInInterval t₁ t₂ = Finset.univ.filter (fun i ↦ t₁ ≤ I.a i ∧ I.a i ≤ t₂) := by
  rfl

@[simp, grind =]
theorem mem_arrivedInInterval_iff {I : Instance V} {t₁ t₂ : ℕ} {i : V} :
    i ∈ I.arrivedInInterval t₁ t₂ ↔ t₁ ≤ I.a i ∧ I.a i ≤ t₂ := by
  simp [arrivedInInterval]

/-- Set $D_t = \{i \in A_t : d_i \le t \text{ or } e_i(t) = 0\}$ of EVs that have either departed
or finished charging by time $t$. -/
noncomputable def departedOrFinishedEVs (I : Instance V) (r : V → ℕ → ℝ) (t : ℕ) : Finset V :=
  (I.arrivedEVs t).filter (fun i ↦ I.d i ≤ t ∨ I.remEnergy r i t = 0)

theorem departedOrFinishedEVs_def (I : Instance V) (r : V → ℕ → ℝ) (t : ℕ) :
    I.departedOrFinishedEVs r t =
      (I.arrivedEVs t).filter (fun i ↦ I.d i ≤ t ∨ I.remEnergy r i t = 0) := by
  rfl

@[simp, grind =]
theorem mem_departedOrFinishedEVs_iff {I : Instance V} {r : V → ℕ → ℝ} {t : ℕ} {i : V} :
    i ∈ I.departedOrFinishedEVs r t ↔
      I.a i ≤ t ∧ (I.d i ≤ t ∨ I.remEnergy r i t = 0) := by
  simp [departedOrFinishedEVs]

/-- Set $U_t = \{i \in V_t : e_i(t) > 0\}$ of active EVs with unfulfilled energy demand at
time $t$. -/
noncomputable def unfinishedEVs (I : Instance V) (r : V → ℕ → ℝ) (t : ℕ) : Finset V :=
  (I.activeEVs t).filter (fun i ↦ 0 < I.remEnergy r i t)

theorem unfinishedEVs_def (I : Instance V) (r : V → ℕ → ℝ) (t : ℕ) :
    I.unfinishedEVs r t = (I.activeEVs t).filter (fun i ↦ 0 < I.remEnergy r i t) := by
  rfl

@[simp, grind =]
theorem mem_unfinishedEVs_iff {I : Instance V} {r : V → ℕ → ℝ} {t : ℕ} {i : V} :
    i ∈ I.unfinishedEVs r t ↔ (I.a i ≤ t ∧ t < I.d i) ∧ 0 < I.remEnergy r i t := by
  simp [unfinishedEVs]

/-- Every unfinished EV at time $t$ is active at time $t$ ($U_t \subseteq \mathscr{V}_t$). -/
theorem unfinishedEVs_subset_activeEVs (I : Instance V) (r : V → ℕ → ℝ) (t : ℕ) :
    I.unfinishedEVs r t ⊆ I.activeEVs t :=
  Finset.filter_subset _ _

end FiniteSets

section Constraints

variable {V : Type*}

/-- Individual charging rate constraint: $0 \le r_i(t) \le \bar{r}_i$ for $t \in [a_i, d_i)$, and
$r_i(t) = 0$ for $t \notin [a_i, d_i)$. -/
def RateConstrained (I : Instance V) (r : V → ℕ → ℝ) : Prop :=
  (∀ i t, I.a i ≤ t → t < I.d i → 0 ≤ r i t ∧ r i t ≤ I.rBar i) ∧
  (∀ i t, ¬(I.a i ≤ t ∧ t < I.d i) → r i t = 0)

theorem rateConstrained_def (I : Instance V) (r : V → ℕ → ℝ) :
    I.RateConstrained r =
      ((∀ i t, I.a i ≤ t → t < I.d i → 0 ≤ r i t ∧ r i t ≤ I.rBar i) ∧
       (∀ i t, ¬(I.a i ≤ t ∧ t < I.d i) → r i t = 0)) := by
  rfl

@[simp]
theorem rateConstrained_iff {I : Instance V} {r : V → ℕ → ℝ} :
    I.RateConstrained r ↔
      (∀ i t, I.a i ≤ t → t < I.d i → 0 ≤ r i t ∧ r i t ≤ I.rBar i) ∧
      (∀ i t, ¬(I.a i ≤ t ∧ t < I.d i) → r i t = 0) := by
  rfl

/-- Under `RateConstrained`, charging rates are non-negative at all times. -/
theorem rate_nonneg {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r)
    (i : V) (t : ℕ) : 0 ≤ r i t := by
  by_cases h : I.a i ≤ t ∧ t < I.d i
  · exact (hr.1 i t h.1 h.2).1
  · rw [hr.2 i t h]

/-- Under `RateConstrained`, charging rates never exceed the peak rate $\bar{r}_i$. -/
theorem rate_le_rBar {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r)
    (i : V) (t : ℕ) : r i t ≤ I.rBar i := by
  by_cases h : I.a i ≤ t ∧ t < I.d i
  · exact (hr.1 i t h.1 h.2).2
  · rw [hr.2 i t h]
    exact I.rBar_nonneg i

/-- Under `RateConstrained`, $r_i(t) = 0$ prior to arrival ($t < a_i$). -/
theorem rate_eq_zero_of_lt_a {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r)
    {i : V} {t : ℕ} (ht : t < I.a i) : r i t = 0 :=
  hr.2 i t (fun h ↦ Nat.not_le_of_lt ht h.1)

/-- Under `RateConstrained`, $r_i(t) = 0$ at and after departure ($d_i \le t$). -/
theorem rate_eq_zero_of_d_le {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r)
    {i : V} {t : ℕ} (ht : I.d i ≤ t) : r i t = 0 :=
  hr.2 i t (fun h ↦ Nat.not_lt_of_ge ht h.2)

/-- Under `RateConstrained`, remaining energy equals initial demand $e_i$ up to arrival
($t \le a_i$). -/
theorem remEnergy_eq_e_of_le_a {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r)
    {i : V} {t : ℕ} (ht : t ≤ I.a i) : I.remEnergy r i t = I.e i := by
  rw [remEnergy_def, sub_eq_self]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  rw [Finset.mem_range] at hτ
  exact rate_eq_zero_of_lt_a hr (lt_of_lt_of_le hτ ht)

/-- Under `RateConstrained`, remaining energy is constant at and after departure ($d_i \le t$). -/
theorem remEnergy_eq_of_d_le {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r)
    {i : V} {t : ℕ} (ht : I.d i ≤ t) : I.remEnergy r i t = I.remEnergy r i (I.d i) := by
  simp only [remEnergy_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono ht) fun τ _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  exact rate_eq_zero_of_d_le hr hnot

/-- Under `RateConstrained`, remaining energy $e_i(t)$ is monotone non-increasing in $t$. -/
theorem remEnergy_anti {I : Instance V} {r : V → ℕ → ℝ} (hr : I.RateConstrained r)
    (i : V) : Antitone (I.remEnergy r i) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [remEnergy_succ]
  linarith [rate_nonneg hr i t]

/-- Under `RateConstrained`, summing charging rates at time $t$ over all EVs equals summing over
the active EVs $\mathscr{V}_t$. -/
theorem sum_activeEVs_eq_sum_univ [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) (t : ℕ) :
    ∑ i ∈ I.activeEVs t, r i t = ∑ i : V, r i t := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_activeEVs_iff] at hi
  exact hr.2 i t hi

/-- Station power supply constraint: $\sum_{i \in \mathscr{V}} r_i(t) \le P(t)$ for all
$t \in \mathscr{T}$. -/
def PowerConstrained [Fintype V] (I : Instance V) (r : V → ℕ → ℝ) : Prop :=
  ∀ t ∈ I.timeHorizon, ∑ i : V, r i t ≤ I.P t

theorem powerConstrained_def [Fintype V] (I : Instance V) (r : V → ℕ → ℝ) :
    I.PowerConstrained r = (∀ t ∈ I.timeHorizon, ∑ i : V, r i t ≤ I.P t) := by
  rfl

@[simp]
theorem powerConstrained_iff [Fintype V] {I : Instance V} {r : V → ℕ → ℝ} :
    I.PowerConstrained r ↔ ∀ t ∈ I.timeHorizon, ∑ i : V, r i t ≤ I.P t := by
  rfl

/-- Energy demand fulfillment constraint: $\sum_{t \in \mathscr{T}} r_i(t) = e_i$ for all
$i \in \mathscr{V}$. -/
def EnergyConstrained (I : Instance V) (r : V → ℕ → ℝ) : Prop :=
  ∀ i, ∑ t ∈ I.timeHorizon, r i t = I.e i

theorem energyConstrained_def (I : Instance V) (r : V → ℕ → ℝ) :
    I.EnergyConstrained r = (∀ i, ∑ t ∈ I.timeHorizon, r i t = I.e i) := by
  rfl

@[simp]
theorem energyConstrained_iff {I : Instance V} {r : V → ℕ → ℝ} :
    I.EnergyConstrained r ↔ ∀ i, ∑ t ∈ I.timeHorizon, r i t = I.e i := by
  rfl

/-- Under `RateConstrained`, total charging over the horizon $\mathscr{T}$ equals total charging
prior to departure $d_i$. -/
theorem sum_timeHorizon_eq_sum_range_d {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) (i : V) :
    ∑ t ∈ I.timeHorizon, r i t = ∑ t ∈ Finset.range (I.d i), r i t := by
  symm
  refine Finset.sum_subset ?_ fun t _ hnot ↦ ?_
  · intro t ht
    rw [Finset.mem_range] at ht
    exact mem_timeHorizon_iff.mpr (le_trans ht.le (I.d_le_T i))
  · rw [Finset.mem_range, not_lt] at hnot
    exact rate_eq_zero_of_d_le hr hnot

/-- Under `RateConstrained`, total charging over the horizon $\mathscr{T}$ equals total charging
during the stay $[a_i, d_i)$. -/
theorem sum_timeHorizon_eq_sum_Ico {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) (i : V) :
    ∑ t ∈ I.timeHorizon, r i t = ∑ t ∈ Finset.Ico (I.a i) (I.d i), r i t := by
  rw [sum_timeHorizon_eq_sum_range_d hr i]
  symm
  refine Finset.sum_subset ?_ fun t ht hnot ↦ ?_
  · intro t ht
    rw [Finset.mem_Ico] at ht
    exact Finset.mem_range.mpr ht.2
  · rw [Finset.mem_range] at ht
    rw [Finset.mem_Ico, not_and_or] at hnot
    rcases hnot with ha | hd
    · exact rate_eq_zero_of_lt_a hr (not_le.mp ha)
    · exact absurd ht hd

/-- Under `RateConstrained`, the energy demand constraint holds if and only if every EV has zero
remaining energy at its departure time $d_i$. -/
theorem energyConstrained_iff_remEnergy_d_eq_zero {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) :
    I.EnergyConstrained r ↔ ∀ i, I.remEnergy r i (I.d i) = 0 := by
  rw [energyConstrained_iff]
  refine forall_congr' fun i ↦ ?_
  rw [remEnergy_def, ← sum_timeHorizon_eq_sum_range_d hr i, sub_eq_zero, eq_comm]

/-- Under `RateConstrained`, the energy demand constraint holds if and only if every EV has zero
remaining energy at all times $t \ge d_i$. -/
theorem energyConstrained_iff_remEnergy_eq_zero_of_d_le {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) :
    I.EnergyConstrained r ↔ ∀ i t, I.d i ≤ t → I.remEnergy r i t = 0 := by
  rw [energyConstrained_iff_remEnergy_d_eq_zero hr]
  refine ⟨fun h i t ht ↦ ?_, fun h i ↦ h i (I.d i) le_rfl⟩
  rw [remEnergy_eq_of_d_le hr ht, h i]

/-- Per-step feasible schedule satisfying the rate constraint, the station power constraint, and
the per-step remaining-demand bound $r_i(t) \le e_i(t)$. -/
def StepFeasible [Fintype V] (I : Instance V) (r : V → ℕ → ℝ) : Prop :=
  I.RateConstrained r ∧ I.PowerConstrained r ∧ ∀ i t, r i t ≤ I.remEnergy r i t

theorem stepFeasible_def [Fintype V] (I : Instance V) (r : V → ℕ → ℝ) :
    I.StepFeasible r =
      (I.RateConstrained r ∧ I.PowerConstrained r ∧ ∀ i t, r i t ≤ I.remEnergy r i t) := by
  rfl

@[simp]
theorem stepFeasible_iff [Fintype V] {I : Instance V} {r : V → ℕ → ℝ} :
    I.StepFeasible r ↔
      I.RateConstrained r ∧ I.PowerConstrained r ∧ ∀ i t, r i t ≤ I.remEnergy r i t := by
  rfl

/-- Extract the rate constraint from `StepFeasible`. -/
theorem StepFeasible.rateConstrained [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hv : I.StepFeasible r) : I.RateConstrained r :=
  hv.1

/-- Extract the station power constraint from `StepFeasible`. -/
theorem StepFeasible.powerConstrained [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hv : I.StepFeasible r) : I.PowerConstrained r :=
  hv.2.1

/-- Extract the per-step remaining-demand bound $r_i(t) \le e_i(t)$ from `StepFeasible`. -/
theorem StepFeasible.rate_le_remEnergy [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hv : I.StepFeasible r) (i : V) (t : ℕ) : r i t ≤ I.remEnergy r i t :=
  hv.2.2 i t

/-- Under `StepFeasible`, remaining energy $e_i(t)$ is non-negative at every time $t$. -/
theorem remEnergy_nonneg_of_stepFeasible [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hv : I.StepFeasible r) (i : V) (t : ℕ) : 0 ≤ I.remEnergy r i t := by
  induction t with
  | zero =>
    rw [remEnergy_zero]
    exact I.e_nonneg i
  | succ t _ =>
    rw [remEnergy_succ]
    linarith [hv.2.2 i t]

/-- Under `StepFeasible`, remaining energy $e_i(t)$ is monotone non-increasing in $t$. -/
theorem remEnergy_le_of_le_of_stepFeasible [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hv : I.StepFeasible r) (i : V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    I.remEnergy r i t₂ ≤ I.remEnergy r i t₁ :=
  remEnergy_anti hv.1 i ht

/-- A charging rate schedule `r` is feasible on instance `I` if it satisfies the rate, power, and
energy demand constraints. -/
def IsFeasibleSchedule [Fintype V] (I : Instance V) (r : V → ℕ → ℝ) : Prop :=
  I.RateConstrained r ∧ I.PowerConstrained r ∧ I.EnergyConstrained r

theorem isFeasibleSchedule_def [Fintype V] (I : Instance V) (r : V → ℕ → ℝ) :
    I.IsFeasibleSchedule r =
      (I.RateConstrained r ∧ I.PowerConstrained r ∧ I.EnergyConstrained r) := by
  rfl

@[simp]
theorem isFeasibleSchedule_iff [Fintype V] {I : Instance V} {r : V → ℕ → ℝ} :
    I.IsFeasibleSchedule r ↔
      I.RateConstrained r ∧ I.PowerConstrained r ∧ I.EnergyConstrained r := by
  rfl

/-- Extract the rate constraint from `IsFeasibleSchedule`. -/
theorem IsFeasibleSchedule.rateConstrained [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hf : I.IsFeasibleSchedule r) : I.RateConstrained r :=
  hf.1

/-- Extract the station power constraint from `IsFeasibleSchedule`. -/
theorem IsFeasibleSchedule.powerConstrained [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hf : I.IsFeasibleSchedule r) : I.PowerConstrained r :=
  hf.2.1

/-- Extract the energy demand constraint from `IsFeasibleSchedule`. -/
theorem IsFeasibleSchedule.energyConstrained [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hf : I.IsFeasibleSchedule r) : I.EnergyConstrained r :=
  hf.2.2

/-- An EV charging instance $\mathscr{I}$ is *offline feasible* if there exists a feasible
charging schedule. -/
def IsOfflineFeasible [Fintype V] (I : Instance V) : Prop :=
  ∃ r, I.IsFeasibleSchedule r

theorem isOfflineFeasible_def [Fintype V] (I : Instance V) :
    I.IsOfflineFeasible = (∃ r, I.IsFeasibleSchedule r) := by
  rfl

@[simp]
theorem isOfflineFeasible_iff [Fintype V] {I : Instance V} :
    I.IsOfflineFeasible ↔ ∃ r, I.IsFeasibleSchedule r := by
  rfl

/-- Under a feasible schedule, remaining energy is zero at and after departure ($d_i \le t$). -/
theorem remEnergy_eq_zero_of_d_le_of_isFeasibleSchedule [Fintype V] {I : Instance V}
    {r : V → ℕ → ℝ} (hf : I.IsFeasibleSchedule r) {i : V} {t : ℕ} (ht : I.d i ≤ t) :
    I.remEnergy r i t = 0 :=
  (energyConstrained_iff_remEnergy_eq_zero_of_d_le hf.1).mp hf.2.2 i t ht

/-- Under a feasible schedule, remaining energy is non-negative at all times. -/
theorem remEnergy_nonneg_of_isFeasibleSchedule [Fintype V] {I : Instance V}
    {r : V → ℕ → ℝ} (hf : I.IsFeasibleSchedule r) (i : V) (t : ℕ) :
    0 ≤ I.remEnergy r i t := by
  have hzero : I.remEnergy r i (max t (I.d i)) = 0 :=
    remEnergy_eq_zero_of_d_le_of_isFeasibleSchedule hf (le_max_right t (I.d i))
  have hle : I.remEnergy r i (max t (I.d i)) ≤ I.remEnergy r i t :=
    remEnergy_anti hf.1 i (le_max_left t (I.d i))
  linarith

/-- Every feasible schedule is a per-step feasible schedule ($r_i(t) \le e_i(t)$). -/
theorem IsFeasibleSchedule.stepFeasible [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hf : I.IsFeasibleSchedule r) : I.StepFeasible r := by
  refine ⟨hf.1, hf.2.1, fun i t ↦ ?_⟩
  have h := remEnergy_nonneg_of_isFeasibleSchedule hf i (t + 1)
  rw [remEnergy_succ] at h
  linarith

/-- Under any feasible schedule, each EV's energy demand is bounded by its maximum possible energy
absorption $(d_i - a_i) \bar{r}_i$ during its stay. -/
theorem demand_le_sojourn_mul_rBar_of_isFeasibleSchedule [Fintype V] {I : Instance V}
    {r : V → ℕ → ℝ} (hf : I.IsFeasibleSchedule r) (i : V) :
    I.e i ≤ ((I.d i : ℝ) - (I.a i : ℝ)) * I.rBar i := by
  rw [← hf.2.2 i, sum_timeHorizon_eq_sum_Ico hf.1 i]
  calc
    ∑ t ∈ Finset.Ico (I.a i) (I.d i), r i t
      ≤ ∑ _t ∈ Finset.Ico (I.a i) (I.d i), I.rBar i :=
        Finset.sum_le_sum fun t _ ↦ rate_le_rBar hf.1 i t
    _ = ((I.d i : ℝ) - (I.a i : ℝ)) * I.rBar i := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          Nat.cast_sub (I.a_lt_d i).le]

/-- In any offline feasible instance, each EV's energy demand satisfies
$e_i \le (d_i - a_i) \bar{r}_i$. -/
theorem demand_le_sojourn_mul_rBar_of_isOfflineFeasible [Fintype V] {I : Instance V}
    (hI : I.IsOfflineFeasible) (i : V) :
    I.e i ≤ ((I.d i : ℝ) - (I.a i : ℝ)) * I.rBar i := by
  rcases hI with ⟨r, hr⟩
  exact demand_le_sojourn_mul_rBar_of_isFeasibleSchedule hr i

end Constraints

end Instance

/-- A causal online charging algorithm $\mathscr{A} = \{\mathscr{A}_t\}$ mapping the information
$\mathscr{I}_t$ available up to time $t$ to the current charging rates $r(t)$. -/
structure OnlineAlgorithm (V : Type*) where
  /-- Maps an instance and the past charging trajectory up to time $t$ to current rates $r(t)$. -/
  step : Instance V → (V → ℕ → ℝ) → ℕ → (V → ℝ)
  /-- Online causality: the decision at time $t$ depends only on information up to time $t$. -/
  causal : ∀ (I₁ I₂ : Instance V) (r₁ r₂ : V → ℕ → ℝ) (t : ℕ),
    (∀ τ ≤ t, I₁.P τ = I₂.P τ) →
    (∀ i, (I₁.a i ≤ t ↔ I₂.a i ≤ t)) →
    (∀ i, I₁.a i ≤ t → I₁.a i = I₂.a i ∧ I₁.d i = I₂.d i ∧
      I₁.e i = I₂.e i ∧ I₁.rBar i = I₂.rBar i ∧ ∀ τ < t, r₁ i τ = r₂ i τ) →
    step I₁ r₁ t = step I₂ r₂ t

namespace OnlineAlgorithm

variable {V : Type*}

/-- Strong-recursion helper generating the charging vector $r(t)$ at step $t$. -/
private def runAux (A : OnlineAlgorithm V) (I : Instance V) : ℕ → V → ℝ
  | t => A.step I (fun i τ ↦ if τ < t then A.runAux I τ i else 0) t
termination_by t => t

/-- The charging trajectory $r : V \to \mathbb{N} \to \mathbb{R}$ generated by executing online
algorithm `A` on instance `I`. -/
def run (A : OnlineAlgorithm V) (I : Instance V) (i : V) (t : ℕ) : ℝ :=
  A.runAux I t i

/-- Fixed-point unfolding of the online execution trajectory: at time $t$, `A.run I` applies
`A.step` to the trajectory `A.run I`. -/
@[simp]
theorem run_apply (A : OnlineAlgorithm V) (I : Instance V) (i : V) (t : ℕ) :
    A.run I i t = A.step I (A.run I) t i := by
  rw [run, runAux]
  have hstep :
      A.step I (fun j τ ↦ if τ < t then A.runAux I τ j else 0) t =
        A.step I (A.run I) t := by
    refine A.causal I I _ (A.run I) t (fun _ _ ↦ rfl) (fun _ ↦ Iff.rfl) ?_
    intro j _
    refine ⟨rfl, rfl, rfl, rfl, fun τ hτ ↦ ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ h), run]
  exact congrFun hstep i

/-- Causal invariance of `OnlineAlgorithm.run`: if two instances agree on all power limits and
arrived EV parameters up to time $t$, then `A.run` produces identical charging rates at all times
$\tau \le t$. -/
theorem run_eq_of_agree_upto (A : OnlineAlgorithm V) {I₁ I₂ : Instance V} {t : ℕ}
    (hP : ∀ τ ≤ t, I₁.P τ = I₂.P τ)
    (ha : ∀ i, ∀ τ ≤ t, (I₁.a i ≤ τ ↔ I₂.a i ≤ τ))
    (hEV : ∀ i, I₁.a i ≤ t → I₁.a i = I₂.a i ∧ I₁.d i = I₂.d i ∧
      I₁.e i = I₂.e i ∧ I₁.rBar i = I₂.rBar i) :
    ∀ τ ≤ t, ∀ i, A.run I₁ i τ = A.run I₂ i τ := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | ind τ ih =>
    intro hτt i
    rw [run_apply, run_apply]
    have hstep : A.step I₁ (A.run I₁) τ = A.step I₂ (A.run I₂) τ := by
      refine A.causal I₁ I₂ (A.run I₁) (A.run I₂) τ
        (fun s hs ↦ hP s (le_trans hs hτt))
        (fun j ↦ ha j τ hτt) ?_
      intro j hj
      have hjt : I₁.a j ≤ t := le_trans hj hτt
      rcases hEV j hjt with ⟨haj, hdj, hej, hrj⟩
      refine ⟨haj, hdj, hej, hrj, fun s hs ↦ ih s hs (le_trans hs.le hτt) j⟩
    exact congrFun hstep i

/-- An online algorithm $\mathscr{A}$ is feasible on instance $\mathscr{I}$ if its generated
schedule satisfies the rate, power, and energy demand constraints. -/
def IsFeasibleOn [Fintype V] (A : OnlineAlgorithm V) (I : Instance V) : Prop :=
  I.IsFeasibleSchedule (A.run I)

theorem isFeasibleOn_def [Fintype V] (A : OnlineAlgorithm V) (I : Instance V) :
    A.IsFeasibleOn I = I.IsFeasibleSchedule (A.run I) := by
  rfl

@[simp]
theorem isFeasibleOn_iff [Fintype V] {A : OnlineAlgorithm V} {I : Instance V} :
    A.IsFeasibleOn I ↔ I.IsFeasibleSchedule (A.run I) := by
  rfl

end OnlineAlgorithm

end Papers.arxiv_2102_08610
