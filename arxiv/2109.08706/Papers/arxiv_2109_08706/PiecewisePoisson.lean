module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2109_08706.OfflineLearning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Piecewise-Constant Non-Homogeneous Poisson Arrival Process and Bay Area Parameters

This module formalizes under standard Lean axioms the stochastic arrival uncertainty model and
San Francisco Bay Area highway benchmark parameters from Devansh Jalota, Dario Paccagnan,
Maximilian Schiffer, and Marco Pavone, *Online Traffic Routing: Deterministic Limits and
Data-driven Enhancements* (`arXiv:2109.08706v1`).

## Main declarations

- `Papers.arxiv_2109_08706.categoricalVotMeasure`,
  `Papers.arxiv_2109_08706.isProbabilityMeasure_categoricalVotMeasure`, and
  `Papers.arxiv_2109_08706.categoricalVotMeasure_real_singleton`: discrete categorical
  probability measure over user value-of-time types `Fin T`.
- `Papers.arxiv_2109_08706.intervalDuration`, `Papers.arxiv_2109_08706.piecewiseCumHazard`,
  `Papers.arxiv_2109_08706.sum_intervalDuration`,
  `Papers.arxiv_2109_08706.piecewiseCumHazard_sub_eq_of_mem_interval`, and
  `Papers.arxiv_2109_08706.piecewiseCumHazard_sub_eq_of_last`: piecewise-constant cumulative
  intensity on `TimePartition q`, duration partition identity, and linear interval increments.
- `Papers.arxiv_2109_08706.piecewiseInvHazard`,
  `Papers.arxiv_2109_08706.piecewiseCumHazard_piecewiseInvHazard`,
  `Papers.arxiv_2109_08706.piecewiseInvHazard_piecewiseCumHazard`, and
  `Papers.arxiv_2109_08706.measurable_piecewiseInvHazard`: strictly increasing inverse
  cumulative hazard time-change map and Borel measurability.
- `Papers.arxiv_2109_08706.poissonTypedArrival`, `Papers.arxiv_2109_08706.poissonBaseMeasure`,
  `Papers.arxiv_2109_08706.map_cumHazard_increment_eq_expMeasure_one`, and
  `Papers.arxiv_2109_08706.map_interArrival_const_eq_expMeasure`: non-homogeneous Poisson typed
  arrival generator, product probability space, and exponential inter-arrival laws.
- `Papers.arxiv_2109_08706.bayAreaVotWeights`, `Papers.arxiv_2109_08706.bayAreaHighwayRates`,
  and `Papers.arxiv_2109_08706.bayAreaHighwayNetwork120`: San Francisco Bay Area parameters.

## Source correspondence

- Section 5.1 (`\label{uncertainty-set}`, lines 484–485): `categoricalVotMeasure`,
  `intervalDuration`, `piecewiseCumHazard`, `piecewiseInvHazard`, `poissonTypedArrival`,
  `poissonBaseMeasure`, `map_cumHazard_increment_eq_expMeasure_one`,
  `map_interArrival_const_eq_expMeasure`.
- Section 5.2: `bayAreaVotWeights`,
  `bayAreaVotWeights_mem_stdSimplex`, `bayAreaHighwayRates`, `bayAreaHighwayRates_pos`,
  `bayAreaHighwayNetwork120`.

## Formalization Notes

- Section 5.2 prose (line 562) sets the third highway route capacity to `120` for `n = 120` users,
  whereas Table 2 (`\label{tab: data-scenario-1}`, line 574) records `100`
  (`bayAreaHighwayNetwork` in `Defs.lean`). Both parameterizations are formalized.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2109_08706

/-! ### Section 5.1 (Item 1): Discrete categorical value-of-time distribution -/

/-- Discrete measure on user types `Fin T` assigning mass `ENNReal.ofReal (w t)` to each `t`. -/
noncomputable def categoricalVotMeasure {T : ℕ} (w : Fin T → ℝ) : Measure (Fin T) :=
  ∑ t : Fin T, ENNReal.ofReal (w t) • Measure.dirac t

theorem categoricalVotMeasure_def {T : ℕ} (w : Fin T → ℝ) :
    categoricalVotMeasure w = ∑ t : Fin T, ENNReal.ofReal (w t) • Measure.dirac t := by rfl

@[simp]
theorem categoricalVotMeasure_singleton {T : ℕ} (w : Fin T → ℝ) (t : Fin T) :
    categoricalVotMeasure w {t} = ENNReal.ofReal (w t) := by
  rw [categoricalVotMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  simp [Measure.dirac_apply' _ (measurableSet_singleton t), Set.indicator_apply]

/-- When `w` lies in the weight range of `Convexity.StdSimplex ℝ (Fin T)`,
`categoricalVotMeasure w` is a probability measure. -/
theorem isProbabilityMeasure_categoricalVotMeasure {T : ℕ} {w : Fin T → ℝ}
    (hw : w ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin T) ↦ (s.weights : Fin T → ℝ))) :
    IsProbabilityMeasure (categoricalVotMeasure w) := by
  rcases hw with ⟨s, rfl⟩
  refine ⟨?_⟩
  rw [categoricalVotMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ s.weights_nonneg t, s.total_of_fintype,
    ENNReal.ofReal_one]

@[simp]
theorem categoricalVotMeasure_real_singleton {T : ℕ} {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (t : Fin T) : (categoricalVotMeasure w).real {t} = w t := by
  rw [measureReal_def, categoricalVotMeasure_singleton, ENNReal.toReal_ofReal (hw t)]

/-! ### Section 5.1 (Item 2): Piecewise-constant cumulative hazard and inverse time-change -/

section CumHazard

variable {q : ℕ} (P_time : TimePartition q) (rate : Fin q → ℝ)

/-- Duration spent by `[0, τ]` inside the `j`-th interval of `P_time`. -/
noncomputable def intervalDuration (j : Fin q) (τ : ℝ) : ℝ :=
  if h : j.val + 1 < q then
    max 0 (min τ (P_time.breakpoint ⟨j.val + 1, h⟩) - P_time.breakpoint j)
  else max 0 (τ - P_time.breakpoint j)

theorem intervalDuration_def (j : Fin q) (τ : ℝ) :
    intervalDuration P_time j τ =
      if h : j.val + 1 < q then
        max 0 (min τ (P_time.breakpoint ⟨j.val + 1, h⟩) - P_time.breakpoint j)
      else max 0 (τ - P_time.breakpoint j) := by rfl

/-- Every per-interval duration `intervalDuration P_time j τ` is nonnegative. -/
theorem intervalDuration_nonneg (j : Fin q) (τ : ℝ) : 0 ≤ intervalDuration P_time j τ := by
  rw [intervalDuration_def]; split_ifs <;> exact le_max_left 0 _

/-- If `τ ≤ P_time.breakpoint j`, the `j`-th interval duration on `[0, τ]` vanishes. -/
theorem intervalDuration_of_le_breakpoint (j : Fin q) {τ : ℝ} (hτ : τ ≤ P_time.breakpoint j) :
    intervalDuration P_time j τ = 0 := by
  rw [intervalDuration_def]; split_ifs with h
  · exact max_eq_left (by linarith [min_le_left τ (P_time.breakpoint ⟨j.val + 1, h⟩)])
  · exact max_eq_left (by linarith)

/-- Each `intervalDuration P_time j` is monotone in the horizon `τ`. -/
theorem monotone_intervalDuration (j : Fin q) : Monotone (intervalDuration P_time j) :=
  fun _ _ hτ ↦ by
    rw [intervalDuration_def, intervalDuration_def]; split_ifs with h
    · exact max_le_max_left 0
        (sub_le_sub_right (min_le_min_right (P_time.breakpoint ⟨j.val + 1, h⟩) hτ) _)
    · exact max_le_max_left 0 (sub_le_sub_right hτ _)

/-- Continuity of the `j`-th interval duration as a function of `τ`. -/
@[continuity, fun_prop]
theorem continuous_intervalDuration (j : Fin q) : Continuous (intervalDuration P_time j) := by
  rw [funext (intervalDuration_def P_time j)]
  by_cases h : j.val + 1 < q <;> simp only [h, ↓reduceDIte] <;> fun_prop

private lemma max_zero_min_sub_eq {a b : ℝ} (hab : a ≤ b) (τ : ℝ) :
    max 0 (min τ b - a) = min τ b - min τ a := by
  rcases le_total τ a with hτa | haτ
  · rw [min_eq_left (hτa.trans hab), min_eq_left hτa, sub_self, max_eq_left (sub_nonpos.mpr hτa)]
  · rcases le_total τ b with hτb | hbτ
    · rw [min_eq_left hτb, min_eq_right haτ, max_eq_right (sub_nonneg.mpr haτ)]
    · rw [min_eq_right hbτ, min_eq_right haτ, max_eq_right (sub_nonneg.mpr hab)]

private lemma sum_fin_succ_sub : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
    (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last m) - g 0
  | 0, _ => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
    rw [sum_fin_succ_sub m (fun i ↦ g i.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring

/-- On any nonempty `TimePartition q`, the interval durations partition `[0, τ]` for `0 ≤ τ`. -/
theorem sum_intervalDuration [NeZero q] {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ j : Fin q, intervalDuration P_time j τ = τ := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne q) with ⟨m, rfl⟩
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m, intervalDuration P_time i.castSucc τ =
      min τ (P_time.breakpoint i.succ) - min τ (P_time.breakpoint i.castSucc) := fun i ↦ by
    have hi : i.castSucc.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
    have hbp : (⟨i.castSucc.val + 1, hi⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext (by simp [Fin.val_castSucc])
    simp only [intervalDuration_def, hi, ↓reduceDIte, hbp]
    exact max_zero_min_sub_eq (P_time.breakpoint_strictMono i.castSucc_lt_succ).le τ
  have hlast : intervalDuration P_time (Fin.last m) τ =
      τ - min τ (P_time.breakpoint (Fin.last m)) := by
    have hnlt : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
    simp only [intervalDuration_def, hnlt, ↓reduceDIte]
    rcases le_total τ (P_time.breakpoint (Fin.last m)) with hle | hge
    · rw [min_eq_left hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
    · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
  have h0 : P_time.breakpoint 0 = 0 := P_time.breakpoint_zero (Nat.succ_pos m)
  simp_rw [hcast]
  rw [sum_fin_succ_sub m (fun j ↦ min τ (P_time.breakpoint j)), hlast, h0, min_eq_right hτ]; ring

/-- Piecewise-constant cumulative hazard (integrated arrival rate) on `[0, τ]`. -/
noncomputable def piecewiseCumHazard (τ : ℝ) : ℝ :=
  ∑ j : Fin q, rate j * intervalDuration P_time j τ

theorem piecewiseCumHazard_def (τ : ℝ) :
    piecewiseCumHazard P_time rate τ = ∑ j : Fin q, rate j * intervalDuration P_time j τ := by rfl

/-- For `τ ≤ 0`, the cumulative hazard `piecewiseCumHazard P_time rate τ` vanishes. -/
theorem piecewiseCumHazard_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) :
    piecewiseCumHazard P_time rate τ = 0 := by
  rw [piecewiseCumHazard_def]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [intervalDuration_of_le_breakpoint P_time j (hτ.trans (P_time.breakpoint_nonneg j)),
      mul_zero]

@[simp]
theorem piecewiseCumHazard_zero : piecewiseCumHazard P_time rate 0 = 0 :=
  piecewiseCumHazard_of_nonpos P_time rate le_rfl

/-- Continuity of the piecewise-linear cumulative hazard function `piecewiseCumHazard`. -/
@[continuity, fun_prop]
theorem continuous_piecewiseCumHazard : Continuous (piecewiseCumHazard P_time rate) := by
  rw [funext (piecewiseCumHazard_def P_time rate)]; fun_prop

/-- Under a constant rate `lam`, the cumulative hazard on `[0, τ]` (`0 ≤ τ`) equals `lam * τ`. -/
theorem piecewiseCumHazard_const [NeZero q] (lam : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    piecewiseCumHazard P_time (fun _ ↦ lam) τ = lam * τ := by
  rw [piecewiseCumHazard_def, ← Finset.mul_sum, sum_intervalDuration P_time hτ]

/-- Within any bounded partition interval `[μ_j, μ_{j+1}]`, `piecewiseCumHazard` grows linearly
with slope `rate j`. -/
theorem piecewiseCumHazard_sub_eq_of_mem_interval {j : Fin q} (h : j.val + 1 < q) {τ₁ τ₂ : ℝ}
    (h₁ : P_time.breakpoint j ≤ τ₁) (h₁₂ : τ₁ ≤ τ₂)
    (h₂ : τ₂ ≤ P_time.breakpoint ⟨j.val + 1, h⟩) :
    piecewiseCumHazard P_time rate τ₂ - piecewiseCumHazard P_time rate τ₁ =
      rate j * (τ₂ - τ₁) := by
  rw [piecewiseCumHazard_def, piecewiseCumHazard_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin q, rate k * intervalDuration P_time k τ₂ -
      rate k * intervalDuration P_time k τ₁ =
      if k = j then rate j * (τ₂ - τ₁) else 0 := fun k ↦ by
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hk : k.val + 1 < q := by have := Fin.lt_def.mp hkj; omega
      have hbk : P_time.breakpoint ⟨k.val + 1, hk⟩ ≤ P_time.breakpoint j :=
        P_time.breakpoint_strictMono.monotone
          (Fin.le_iff_val_le_val.mpr (by dsimp; have := Fin.lt_def.mp hkj; omega))
      simp only [hkj.ne, ↓reduceIte, intervalDuration_def, hk, ↓reduceDIte]
      rw [min_eq_right (hbk.trans (h₁.trans h₁₂)), min_eq_right (hbk.trans h₁), sub_self]
    · simp only [↓reduceIte, intervalDuration_def, h, ↓reduceDIte]
      rw [min_eq_left (h₁₂.trans h₂), min_eq_left h₂,
        max_eq_right (sub_nonneg.mpr (h₁.trans h₁₂)), max_eq_right (sub_nonneg.mpr h₁)]; ring
    · have hbk : P_time.breakpoint ⟨j.val + 1, h⟩ ≤ P_time.breakpoint k :=
        P_time.breakpoint_strictMono.monotone
          (Fin.le_iff_val_le_val.mpr (by dsimp; have := Fin.lt_def.mp hjk; omega))
      simp only [hjk.ne', ↓reduceIte]
      rw [intervalDuration_of_le_breakpoint P_time k (h₂.trans hbk),
        intervalDuration_of_le_breakpoint P_time k ((h₁₂.trans h₂).trans hbk), mul_zero, sub_self]
  simp_rw [hterm]; simp

/-- On the final unbounded interval `[μ_{q-1}, ∞)`, `piecewiseCumHazard` grows linearly with slope
`rate ⟨q - 1, _⟩`. -/
theorem piecewiseCumHazard_sub_eq_of_last [NeZero q] {τ₁ τ₂ : ℝ}
    (h₁ : P_time.breakpoint ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩ ≤ τ₁)
    (h₁₂ : τ₁ ≤ τ₂) :
    piecewiseCumHazard P_time rate τ₂ - piecewiseCumHazard P_time rate τ₁ =
      rate ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩ * (τ₂ - τ₁) := by
  set last : Fin q := ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩
  rw [piecewiseCumHazard_def, piecewiseCumHazard_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin q, rate k * intervalDuration P_time k τ₂ -
      rate k * intervalDuration P_time k τ₁ =
      if k = last then rate last * (τ₂ - τ₁) else 0 := fun k ↦ by
    by_cases hkl : k = last
    · subst hkl
      have hnlt : ¬ (last.val + 1 < q) := by dsimp [last]; omega
      simp only [↓reduceIte, intervalDuration_def, hnlt, ↓reduceDIte]
      rw [max_eq_right (sub_nonneg.mpr (h₁.trans h₁₂)), max_eq_right (sub_nonneg.mpr h₁)]; ring
    · have hk_lt : k.val < q - 1 := by
        have hk_ne : k.val ≠ q - 1 := fun hv ↦ hkl (Fin.ext hv)
        have := k.isLt; omega
      have hk : k.val + 1 < q := by omega
      have hbk : P_time.breakpoint ⟨k.val + 1, hk⟩ ≤ P_time.breakpoint last :=
        P_time.breakpoint_strictMono.monotone (Fin.le_iff_val_le_val.mpr (by dsimp [last]; omega))
      simp only [hkl, ↓reduceIte, intervalDuration_def, hk, ↓reduceDIte]
      rw [min_eq_right (hbk.trans (h₁.trans h₁₂)), min_eq_right (hbk.trans h₁), sub_self]
  simp_rw [hterm]; simp

/-- Lower bound on increments of `piecewiseCumHazard` on `[0, ∞)` in terms of the minimum rate. -/
theorem piecewiseCumHazard_sub_ge [NeZero q] {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (h₁₂ : τ₁ ≤ τ₂) :
    Finset.univ.inf' ⟨⟨0, NeZero.pos q⟩, Finset.mem_univ _⟩ rate * (τ₂ - τ₁) ≤
      piecewiseCumHazard P_time rate τ₂ - piecewiseCumHazard P_time rate τ₁ := by
  let rMin := Finset.univ.inf' ⟨⟨0, NeZero.pos q⟩, Finset.mem_univ _⟩ rate
  have hsum : rMin * (τ₂ - τ₁) =
      ∑ j : Fin q, rMin * (intervalDuration P_time j τ₂ - intervalDuration P_time j τ₁) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_intervalDuration P_time (hτ₁.trans h₁₂),
      sum_intervalDuration P_time hτ₁]
  rw [hsum, piecewiseCumHazard_def, piecewiseCumHazard_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le rate (Finset.mem_univ j))
    (sub_nonneg.mpr (monotone_intervalDuration P_time j h₁₂))

end CumHazard

section InvHazard

variable {q : ℕ} [NeZero q] (P_time : TimePartition q) (rate : Fin q → ℝ)
  (hrate : ∀ j, 0 < rate j)

/-- When every interval rate is strictly positive, `piecewiseCumHazard` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_piecewiseCumHazard (hrate : ∀ j, 0 < rate j) :
    StrictMonoOn (piecewiseCumHazard P_time rate) (Set.Ici 0) := fun _ hτ₁ _ _ hlt ↦ by
  have hrMin : 0 < Finset.univ.inf' ⟨⟨0, NeZero.pos q⟩, Finset.mem_univ _⟩ rate :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hrate j
  linarith [piecewiseCumHazard_sub_ge P_time rate hτ₁ hlt.le, mul_pos hrMin (sub_pos.mpr hlt)]

/-- Every nonnegative cumulative hazard level `s ≥ 0` is attained at some `τ ≥ 0`. -/
theorem exists_piecewiseCumHazard_eq (hrate : ∀ j, 0 < rate j) {s : ℝ} (hs : 0 ≤ s) :
    ∃ τ : ℝ, 0 ≤ τ ∧ piecewiseCumHazard P_time rate τ = s := by
  let rMin := Finset.univ.inf' ⟨⟨0, NeZero.pos q⟩, Finset.mem_univ _⟩ rate
  have hrMin : 0 < rMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hrate j
  have hB_nonneg : 0 ≤ s / rMin := div_nonneg hs hrMin.le
  have hB_ge : s ≤ piecewiseCumHazard P_time rate (s / rMin) := by
    have hle := piecewiseCumHazard_sub_ge P_time rate le_rfl hB_nonneg
    rwa [piecewiseCumHazard_zero, sub_zero, sub_zero, mul_div_cancel₀ s hrMin.ne'] at hle
  have hmem : s ∈ Set.Icc (piecewiseCumHazard P_time rate 0)
      (piecewiseCumHazard P_time rate (s / rMin)) := by
    rw [piecewiseCumHazard_zero]; exact ⟨hs, hB_ge⟩
  rcases intermediate_value_Icc hB_nonneg (continuous_piecewiseCumHazard P_time rate).continuousOn
      hmem with ⟨τ, hτ, hEq⟩
  exact ⟨τ, hτ.1, hEq⟩

/-- Inverse cumulative hazard time-change map sending unit-rate epoch `s` to physical arrival time
`τ ≥ 0` (clamped to `0` for `s ≤ 0`). -/
noncomputable def piecewiseInvHazard (s : ℝ) : ℝ :=
  if hs : 0 < s then (exists_piecewiseCumHazard_eq P_time rate hrate hs.le).choose else 0

theorem piecewiseInvHazard_def (s : ℝ) :
    piecewiseInvHazard P_time rate hrate s =
      if hs : 0 < s then (exists_piecewiseCumHazard_eq P_time rate hrate hs.le).choose
      else 0 := by rfl

/-- `piecewiseInvHazard` vanishes on nonpositive inputs `s ≤ 0`. -/
theorem piecewiseInvHazard_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    piecewiseInvHazard P_time rate hrate s = 0 := by
  simp only [piecewiseInvHazard_def, not_lt.mpr hs, ↓reduceDIte]

@[simp]
theorem piecewiseInvHazard_zero : piecewiseInvHazard P_time rate hrate 0 = 0 :=
  piecewiseInvHazard_of_nonpos P_time rate hrate le_rfl

/-- `piecewiseInvHazard` takes nonnegative values everywhere on `ℝ`. -/
theorem piecewiseInvHazard_nonneg (s : ℝ) : 0 ≤ piecewiseInvHazard P_time rate hrate s := by
  rw [piecewiseInvHazard_def]; split_ifs with hs
  · exact (exists_piecewiseCumHazard_eq P_time rate hrate hs.le).choose_spec.1
  · exact le_rfl

/-- Right-inverse identity `piecewiseCumHazard (piecewiseInvHazard s) = s` for `0 ≤ s`. -/
@[simp]
theorem piecewiseCumHazard_piecewiseInvHazard {s : ℝ} (hs : 0 ≤ s) :
    piecewiseCumHazard P_time rate (piecewiseInvHazard P_time rate hrate s) = s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [piecewiseInvHazard_zero, piecewiseCumHazard_zero]
  · simp only [piecewiseInvHazard_def, hs_pos, ↓reduceDIte]
    exact (exists_piecewiseCumHazard_eq P_time rate hrate hs_pos.le).choose_spec.2

/-- Left-inverse identity `piecewiseInvHazard (piecewiseCumHazard τ) = τ` for `0 ≤ τ`. -/
@[simp]
theorem piecewiseInvHazard_piecewiseCumHazard {τ : ℝ} (hτ : 0 ≤ τ) :
    piecewiseInvHazard P_time rate hrate (piecewiseCumHazard P_time rate τ) = τ := by
  have hs : 0 ≤ piecewiseCumHazard P_time rate τ := by
    rw [← piecewiseCumHazard_zero P_time rate]
    exact (strictMonoOn_piecewiseCumHazard P_time rate hrate).monotoneOn
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hτ hτ
  exact (strictMonoOn_piecewiseCumHazard P_time rate hrate).injOn
    (piecewiseInvHazard_nonneg P_time rate hrate _) hτ
    (piecewiseCumHazard_piecewiseInvHazard P_time rate hrate hs)

/-- `piecewiseInvHazard` maps strictly positive hazards `0 < s` to strictly positive times. -/
theorem piecewiseInvHazard_pos_of_pos {s : ℝ} (hs : 0 < s) :
    0 < piecewiseInvHazard P_time rate hrate s := by
  refine lt_of_le_of_ne (piecewiseInvHazard_nonneg P_time rate hrate s) fun h0 ↦ ?_
  have hEq := piecewiseCumHazard_piecewiseInvHazard P_time rate hrate hs.le
  rw [← h0, piecewiseCumHazard_zero] at hEq; linarith

/-- `piecewiseInvHazard` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_piecewiseInvHazard :
    StrictMonoOn (piecewiseInvHazard P_time rate hrate) (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  by_contra! hle
  have hmono := (strictMonoOn_piecewiseCumHazard P_time rate hrate).monotoneOn
    (piecewiseInvHazard_nonneg P_time rate hrate s₂)
    (piecewiseInvHazard_nonneg P_time rate hrate s₁) hle
  rw [piecewiseCumHazard_piecewiseInvHazard P_time rate hrate hs₂,
    piecewiseCumHazard_piecewiseInvHazard P_time rate hrate hs₁] at hmono
  linarith

/-- `piecewiseInvHazard` is globally monotone on `ℝ`. -/
theorem monotone_piecewiseInvHazard : Monotone (piecewiseInvHazard P_time rate hrate) :=
  fun s₁ s₂ hle ↦ by
    by_cases hs₁ : 0 ≤ s₁
    · exact (strictMonoOn_piecewiseInvHazard P_time rate hrate).monotoneOn hs₁ (hs₁.trans hle) hle
    · rw [piecewiseInvHazard_of_nonpos P_time rate hrate (le_of_not_ge hs₁)]
      exact piecewiseInvHazard_nonneg P_time rate hrate s₂

/-- Borel measurability of `piecewiseInvHazard`. -/
@[fun_prop]
theorem measurable_piecewiseInvHazard : Measurable (piecewiseInvHazard P_time rate hrate) :=
  (monotone_piecewiseInvHazard P_time rate hrate).measurable

/-- Closed-form inverse cumulative hazard `s / lam` under constant rate `lam > 0` for `0 ≤ s`. -/
theorem piecewiseInvHazard_const {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : 0 ≤ s) :
    piecewiseInvHazard P_time (fun _ ↦ lam) (fun _ ↦ hlam) s = s / lam := by
  have hdiv : 0 ≤ s / lam := div_nonneg hs hlam.le
  have hH : piecewiseCumHazard P_time (fun _ ↦ lam) (s / lam) = s := by
    rw [piecewiseCumHazard_const P_time lam hdiv, mul_div_cancel₀ s hlam.ne']
  simpa only [hH] using
    piecewiseInvHazard_piecewiseCumHazard P_time (fun _ ↦ lam) (fun _ ↦ hlam) hdiv

end InvHazard

/-! ### Section 5.1: Stochastic arrival sequence generator and exponential inter-arrival law -/

/-- Strictly positive clamping of a raw inter-arrival gap, equal to `x` whenever `0 < x`. -/
noncomputable def posGap (x : ℝ) : ℝ := if 0 < x then x else 1

theorem posGap_def (x : ℝ) : posGap x = if 0 < x then x else 1 := by rfl

/-- `posGap x` is strictly positive for all `x : ℝ`. -/
theorem posGap_pos (x : ℝ) : 0 < posGap x := by
  rw [posGap_def]; split_ifs with hx
  · exact hx
  · exact zero_lt_one

/-- On `(0, ∞)`, `posGap` coincides with the identity map. -/
theorem posGap_of_pos {x : ℝ} (hx : 0 < x) : posGap x = x := by
  simp only [posGap_def, hx, ↓reduceIte]

/-- Borel measurability of `posGap`. -/
@[fun_prop]
theorem measurable_posGap : Measurable posGap := by
  rw [funext posGap_def]; exact Measurable.ite measurableSet_Ioi measurable_id measurable_const

/-- Cumulative unit-rate Poisson epoch up to user `i`, anchored at `0` for user `0`. -/
noncomputable def cumUnitEpoch {n : ℕ} (gaps : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 0 < r.val ∧ r ≤ i), posGap (gaps r)

theorem cumUnitEpoch_def {n : ℕ} (gaps : Fin n → ℝ) (i : Fin n) :
    cumUnitEpoch gaps i =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 0 < r.val ∧ r ≤ i), posGap (gaps r) := by rfl

@[simp]
theorem cumUnitEpoch_zero {n : ℕ} (gaps : Fin n → ℝ) (hn : 0 < n) :
    cumUnitEpoch gaps ⟨0, hn⟩ = 0 := by
  rw [cumUnitEpoch_def]
  exact Finset.sum_eq_zero fun r hr ↦ by
    have hle : r.val ≤ 0 := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hr).2.2
    have hpos : 0 < r.val := (Finset.mem_filter.mp hr).2.1
    omega

/-- Every cumulative unit-rate epoch `cumUnitEpoch gaps i` is nonnegative. -/
theorem cumUnitEpoch_nonneg {n : ℕ} (gaps : Fin n → ℝ) (i : Fin n) : 0 ≤ cumUnitEpoch gaps i := by
  rw [cumUnitEpoch_def]; exact Finset.sum_nonneg fun r _ ↦ (posGap_pos (gaps r)).le

/-- One-step increment identity for consecutive cumulative unit-rate epochs. -/
theorem cumUnitEpoch_succ {n : ℕ} (gaps : Fin n → ℝ) (i : Fin n) (hi : i.val + 1 < n) :
    cumUnitEpoch gaps ⟨i.val + 1, hi⟩ = cumUnitEpoch gaps i + posGap (gaps ⟨i.val + 1, hi⟩) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  have hflt : (Finset.univ.filter fun r : Fin n ↦ 0 < r.val ∧ r ≤ i') =
      insert i' (Finset.univ.filter fun r : Fin n ↦ 0 < r.val ∧ r ≤ i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_def, i']
    omega
  have hnotmem : i' ∉ Finset.univ.filter (fun r : Fin n ↦ 0 < r.val ∧ r ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, i']; omega
  rw [cumUnitEpoch_def, cumUnitEpoch_def, hflt, Finset.sum_insert hnotmem, add_comm]

/-- `cumUnitEpoch gaps` is strictly increasing across user indices `Fin n`. -/
theorem strictMono_cumUnitEpoch {n : ℕ} (gaps : Fin n → ℝ) : StrictMono (cumUnitEpoch gaps) :=
  fun i j hij ↦ by
    rw [cumUnitEpoch_def, cumUnitEpoch_def]
    refine Finset.sum_lt_sum_of_subset (fun r hr ↦ ?_)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.zero_lt_of_lt (Fin.lt_def.mp hij), le_rfl⟩)
      (by simp [not_le.mpr hij]) (posGap_pos (gaps j)) (fun r _ _ ↦ (posGap_pos (gaps r)).le)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, hr.2.trans hij.le⟩

/-- Measurability of the `i`-th cumulative unit-rate epoch in the gap vector `gaps`. -/
@[fun_prop]
theorem measurable_cumUnitEpoch {n : ℕ} (i : Fin n) :
    Measurable (fun gaps : Fin n → ℝ ↦ cumUnitEpoch gaps i) := by
  rw [funext fun gaps ↦ cumUnitEpoch_def gaps i]
  exact Finset.measurable_sum _ fun r _ ↦ measurable_posGap.comp (measurable_pi_apply r)

/-- Maps sampled user types and unit-exponential inter-arrival gaps to a `TypedInputSequence T n`
under the inhomogeneous Poisson cumulative hazard `piecewiseCumHazard P_time rate`. -/
noncomputable def poissonTypedArrival {T q n : ℕ} [NeZero q] (P_time : TimePartition q)
    (rate : Fin q → ℝ) (hrate : ∀ j, 0 < rate j) (p : (Fin n → Fin T) × (Fin n → ℝ)) :
    TypedInputSequence T n where
  typeIdx := p.1
  arrivalTime i := piecewiseInvHazard P_time rate hrate (cumUnitEpoch p.2 i)
  arrivalTime_strictMono i j hij :=
    strictMonoOn_piecewiseInvHazard P_time rate hrate (cumUnitEpoch_nonneg p.2 i)
      (cumUnitEpoch_nonneg p.2 j) (strictMono_cumUnitEpoch p.2 hij)
  arrivalTime_zero hn := by rw [cumUnitEpoch_zero p.2 hn, piecewiseInvHazard_zero]

@[simp, grind =]
theorem poissonTypedArrival_typeIdx {T q n : ℕ} [NeZero q] (P_time : TimePartition q)
    (rate : Fin q → ℝ) (hrate : ∀ j, 0 < rate j) (p : (Fin n → Fin T) × (Fin n → ℝ)) :
    (poissonTypedArrival P_time rate hrate p).typeIdx = p.1 := by rfl

@[simp, grind =]
theorem poissonTypedArrival_arrivalTime {T q n : ℕ} [NeZero q] (P_time : TimePartition q)
    (rate : Fin q → ℝ) (hrate : ∀ j, 0 < rate j) (p : (Fin n → Fin T) × (Fin n → ℝ)) (i : Fin n) :
    (poissonTypedArrival P_time rate hrate p).arrivalTime i =
      piecewiseInvHazard P_time rate hrate (cumUnitEpoch p.2 i) := by rfl

/-- Measurability of the coordinate pair `(typeIdx, arrivalTime)` of `poissonTypedArrival`. -/
@[fun_prop]
theorem measurable_poissonTypedArrival_prod {T q n : ℕ} [NeZero q] (P_time : TimePartition q)
    (rate : Fin q → ℝ) (hrate : ∀ j, 0 < rate j) :
    Measurable (fun p : (Fin n → Fin T) × (Fin n → ℝ) ↦
      ((poissonTypedArrival P_time rate hrate p).typeIdx,
       (poissonTypedArrival P_time rate hrate p).arrivalTime)) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  simp only [poissonTypedArrival_arrivalTime]
  exact (measurable_piecewiseInvHazard P_time rate hrate).comp
    ((measurable_cumUnitEpoch i).comp measurable_snd)

/-- Product measure on `(Fin n → Fin T) × (Fin n → ℝ)` combining i.i.d. `categoricalVotMeasure w`
types with i.i.d. unit-rate exponential inter-arrival draws `expMeasure 1`. -/
noncomputable def poissonBaseMeasure {T n : ℕ} (w : Fin T → ℝ) :
    Measure ((Fin n → Fin T) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ categoricalVotMeasure w).prod
    (Measure.pi fun _ : Fin n ↦ expMeasure 1)

theorem poissonBaseMeasure_def {T n : ℕ} (w : Fin T → ℝ) :
    poissonBaseMeasure (n := n) w =
      (Measure.pi fun _ : Fin n ↦ categoricalVotMeasure w).prod
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by rfl

/-- When `w` lies in the weight range of `Convexity.StdSimplex ℝ (Fin T)`, `poissonBaseMeasure w`
is a probability measure. -/
theorem isProbabilityMeasure_poissonBaseMeasure {T n : ℕ} {w : Fin T → ℝ}
    (hw : w ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin T) ↦ (s.weights : Fin T → ℝ))) :
    IsProbabilityMeasure (poissonBaseMeasure (n := n) w) := by
  let _ : IsProbabilityMeasure (categoricalVotMeasure w) :=
    isProbabilityMeasure_categoricalVotMeasure hw
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [poissonBaseMeasure_def]; infer_instance

private lemma map_snd_eval_poissonBaseMeasure {T n : ℕ} {w : Fin T → ℝ}
    (hw : w ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin T) ↦ (s.weights : Fin T → ℝ)))
    (r : Fin n) : (poissonBaseMeasure (n := n) w).map (fun p ↦ p.2 r) = expMeasure 1 := by
  let _ : IsProbabilityMeasure (categoricalVotMeasure w) :=
    isProbabilityMeasure_categoricalVotMeasure hw
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmp : MeasurePreserving ((Function.eval r) ∘ Prod.snd) (poissonBaseMeasure (n := n) w)
      (expMeasure 1) := by
    rw [poissonBaseMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) r).comp measurePreserving_snd
  exact hmp.map_eq

/-- Time-rescaling theorem for `poissonTypedArrival`: for any positive rate profile `rate`, the
cumulative-hazard increment between consecutive arrivals `i` and `i + 1` has exact law
`expMeasure 1` under `poissonBaseMeasure w`. -/
theorem map_cumHazard_increment_eq_expMeasure_one {T q n : ℕ} [NeZero q]
    (P_time : TimePartition q) (rate : Fin q → ℝ) (hrate : ∀ j, 0 < rate j) {w : Fin T → ℝ}
    (hw : w ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin T) ↦ (s.weights : Fin T → ℝ)))
    (i : Fin n) (hi : i.val + 1 < n) :
    (poissonBaseMeasure (n := n) w).map
      (fun p ↦
        piecewiseCumHazard P_time rate
            ((poissonTypedArrival P_time rate hrate p).arrivalTime ⟨i.val + 1, hi⟩) -
          piecewiseCumHazard P_time rate
            ((poissonTypedArrival P_time rate hrate p).arrivalTime i)) =
      expMeasure 1 := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  have hfun : (fun p : (Fin n → Fin T) × (Fin n → ℝ) ↦
      piecewiseCumHazard P_time rate
          ((poissonTypedArrival P_time rate hrate p).arrivalTime i') -
        piecewiseCumHazard P_time rate
          ((poissonTypedArrival P_time rate hrate p).arrivalTime i)) =
      posGap ∘ (fun p ↦ p.2 i') := by
    ext p
    rw [Function.comp_apply, poissonTypedArrival_arrivalTime, poissonTypedArrival_arrivalTime,
      piecewiseCumHazard_piecewiseInvHazard P_time rate hrate (cumUnitEpoch_nonneg p.2 i'),
      piecewiseCumHazard_piecewiseInvHazard P_time rate hrate (cumUnitEpoch_nonneg p.2 i),
      cumUnitEpoch_succ p.2 i hi]
    ring
  rw [hfun, ← Measure.map_map measurable_posGap ((measurable_pi_apply i').comp measurable_snd),
    map_snd_eval_poissonBaseMeasure hw i']
  have hae : posGap =ᵐ[expMeasure 1] id :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ posGap_of_pos hx
  rw [Measure.map_congr hae, Measure.map_id]

/-- Homogeneous exponential inter-arrival theorem: under a constant arrival rate `lam > 0`, every
consecutive inter-arrival gap `τ_{i+1} - τ_i` under `poissonBaseMeasure w` has exact exponential
distribution `expMeasure lam`. -/
theorem map_interArrival_const_eq_expMeasure {T q n : ℕ} [NeZero q] (P_time : TimePartition q)
    {lam : ℝ} (hrate : 0 < lam) {w : Fin T → ℝ}
    (hw : w ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin T) ↦ (s.weights : Fin T → ℝ)))
    (i : Fin n) (hi : i.val + 1 < n) :
    (poissonBaseMeasure (n := n) w).map
      (fun p ↦
        (poissonTypedArrival P_time (fun _ ↦ lam) (fun _ ↦ hrate) p).arrivalTime ⟨i.val + 1, hi⟩ -
          (poissonTypedArrival P_time (fun _ ↦ lam) (fun _ ↦ hrate) p).arrivalTime i) =
      expMeasure lam := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  have hfun : (fun p : (Fin n → Fin T) × (Fin n → ℝ) ↦
      (poissonTypedArrival P_time (fun _ ↦ lam) (fun _ ↦ hrate) p).arrivalTime i' -
        (poissonTypedArrival P_time (fun _ ↦ lam) (fun _ ↦ hrate) p).arrivalTime i) =
      (fun x ↦ lam⁻¹ * posGap x) ∘ (fun p ↦ p.2 i') := by
    ext p
    rw [Function.comp_apply, poissonTypedArrival_arrivalTime, poissonTypedArrival_arrivalTime,
      piecewiseInvHazard_const P_time hrate (cumUnitEpoch_nonneg p.2 i'),
      piecewiseInvHazard_const P_time hrate (cumUnitEpoch_nonneg p.2 i),
      cumUnitEpoch_succ p.2 i hi]
    ring
  rw [hfun, ← Measure.map_map (measurable_posGap.const_mul lam⁻¹)
      ((measurable_pi_apply i').comp measurable_snd),
    map_snd_eval_poissonBaseMeasure hw i']
  have hae : (fun x ↦ lam⁻¹ * posGap x) =ᵐ[expMeasure 1] (lam⁻¹ * ·) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦ by dsimp only; rw [posGap_of_pos hx]
  rw [Measure.map_congr hae, TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hrate),
    one_div, inv_inv]

/-! ### Section 5.2: San Francisco Bay Area calibrated benchmark parameters -/

/-- Empirical user value-of-time population shares `(0.32, 0.39, 0.29)` for the three-type San
Francisco Bay Area menu. -/
noncomputable def bayAreaVotWeights : Fin 3 → ℝ := ![32 / 100, 39 / 100, 29 / 100]

theorem bayAreaVotWeights_def : bayAreaVotWeights = ![32 / 100, 39 / 100, 29 / 100] := by rfl

/-- `bayAreaVotWeights` belongs to the weight range of `Convexity.StdSimplex ℝ (Fin 3)`. -/
theorem bayAreaVotWeights_mem_stdSimplex :
    bayAreaVotWeights ∈
      Set.range (fun s : Convexity.StdSimplex ℝ (Fin 3) ↦ (s.weights : Fin 3 → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun t ↦ by fin_cases t <;> norm_num [bayAreaVotWeights_def], ?_⟩
  simp [Fin.sum_univ_three, bayAreaVotWeights_def]; norm_num

/-- Five-interval morning-rush arrival rate profile `(1.2, 2, 2.25, 2.5, 2.25)` for the San
Francisco Bay Area highway scenario. -/
noncomputable def bayAreaHighwayRates : Fin 5 → ℝ := ![6 / 5, 2, 9 / 4, 5 / 2, 9 / 4]

theorem bayAreaHighwayRates_def :
    bayAreaHighwayRates = ![6 / 5, 2, 9 / 4, 5 / 2, 9 / 4] := by rfl

/-- Every interval arrival rate in `bayAreaHighwayRates` is strictly positive. -/
theorem bayAreaHighwayRates_pos : ∀ j : Fin 5, 0 < bayAreaHighwayRates j := fun j ↦ by
  fin_cases j <;> norm_num [bayAreaHighwayRates_def]

/-- Three-arc San Francisco Bay Area highway network with capacities `(20, 24, 120)` and monotone
travel times `(20, 24, 130)` calibrated for `120` arriving users. -/
noncomputable def bayAreaHighwayNetwork120 : ParallelNetwork 3 where
  capacity := ![20, 24, 120]
  travelTime := ![20, 24, 130]
  travelTime_pos a := by fin_cases a <;> norm_num
  travelTime_mono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num

@[simp, grind =]
theorem bayAreaHighwayNetwork120_capacity :
    bayAreaHighwayNetwork120.capacity = ![20, 24, 120] := by rfl

@[simp, grind =]
theorem bayAreaHighwayNetwork120_travelTime :
    bayAreaHighwayNetwork120.travelTime = ![20, 24, 130] := by rfl

end Papers.arxiv_2109_08706
