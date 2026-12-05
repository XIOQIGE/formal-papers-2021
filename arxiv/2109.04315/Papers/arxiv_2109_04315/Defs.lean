module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien,
   "Yet another proof of the strong law of large numbers", arXiv:2109.04315v1,
   https://arxiv.org/abs/2109.04315v1 (2021-09-09). Original paper copyright (c) 2021
   Nicolas Curien, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Probability.LevyProcess.BallotSpitzer
public import Mathlib.Probability.Process.HittingTime

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Upper-Truncated Increments, Hitting Times, and Weak Descending Records

Core definitions and deterministic/measurability properties for Steps 1 and 2 of Nicolas
Curien's *Yet another proof of the strong law of large numbers* (`arXiv:2109.04315v1`):
upper truncation `truncLt` of random-walk increments at a positive threshold `C`, existence of a
threshold preserving positive expectation via dominated convergence, the first hitting time
`posHittingTime` of the positive axis `(0, ∞)`, and weak descending record times
`IsWeakDescRecord` with their count `weakDescRecordCount`.

## Main declarations

- `Papers.arxiv_2109_04315.truncLt`, `Papers.arxiv_2109_04315.truncLt_def`,
  `Papers.arxiv_2109_04315.truncLt_of_lt`, `Papers.arxiv_2109_04315.truncLt_of_le`,
  `Papers.arxiv_2109_04315.truncLt_eq_indicator`,
  `Papers.arxiv_2109_04315.truncLt_le_self_of_pos`,
  `Papers.arxiv_2109_04315.truncLt_le_of_pos`,
  `Papers.arxiv_2109_04315.abs_truncLt_le`,
  `Papers.arxiv_2109_04315.measurable_truncLt`,
  `Papers.arxiv_2109_04315.stronglyMeasurable_truncLt`,
  `Papers.arxiv_2109_04315.aestronglyMeasurable_truncLt`,
  `Papers.arxiv_2109_04315.integrable_truncLt`,
  `Papers.arxiv_2109_04315.iIndepFun_truncLt`,
  `Papers.arxiv_2109_04315.identDistrib_truncLt`,
  `Papers.arxiv_2109_04315.walkSum_truncLt_le`,
  `Papers.arxiv_2109_04315.bddBelow_range_walkSum_of_truncLt`,
  `Papers.arxiv_2109_04315.exists_pos_integral_truncLt_pos`
- `Papers.arxiv_2109_04315.posHittingTime`, `Papers.arxiv_2109_04315.posHittingTime_def`,
  `Papers.arxiv_2109_04315.posHittingTime_pos_of_nonpos`,
  `Papers.arxiv_2109_04315.coe_lt_posHittingTime_iff`,
  `Papers.arxiv_2109_04315.posHittingTime_eq_top_iff`
- `Papers.arxiv_2109_04315.IsWeakDescRecord`,
  `Papers.arxiv_2109_04315.isWeakDescRecord_def`,
  `Papers.arxiv_2109_04315.isWeakDescRecord_iff_eq_inf'`,
  `Papers.arxiv_2109_04315.isWeakDescRecord_zero`,
  `Papers.arxiv_2109_04315.measurableSet_isWeakDescRecord`,
  `Papers.arxiv_2109_04315.weakDescRecordCount`,
  `Papers.arxiv_2109_04315.weakDescRecordCount_def`,
  `Papers.arxiv_2109_04315.measurable_weakDescRecordCount`,
  `Papers.arxiv_2109_04315.finite_isWeakDescRecord_iff_weakDescRecordCount_lt_top`,
  `Papers.arxiv_2109_04315.bddBelow_range_of_finite_weakDescRecord`

## Source correspondence

`LLN.tex` (`arXiv:2109.04315v1`):
- Step 1 ("Bounding the increments from above"): `truncLt` and its order, measurability,
  integrability, i.i.d. preservation, partial-sum comparison (`walkSum_truncLt_le`,
  `bddBelow_range_walkSum_of_truncLt`), and positive-expectation threshold selection
  (`exists_pos_integral_truncLt_pos`).
- Step 2 ("Duality", hitting time and weak descending records): `posHittingTime` (`T`),
  `IsWeakDescRecord` (`\tilde{S}_n = \min_{0 \le k \le n} \tilde{S}_k`),
  `weakDescRecordCount`, and lower-boundedness from finitely many weak descending records
  (`bddBelow_range_of_finite_weakDescRecord`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PaperLib.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2109_04315

/-! ### Upper-truncated increments (Step 1) -/

section TruncLt

/-- Upper truncation of the increment sequence `X` at threshold `C`: `X i ω` when
`X i ω < C`, and `0` otherwise. -/
noncomputable def truncLt {Ω : Type*} (X : ℕ → Ω → ℝ) (C : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if X i ω < C then X i ω else 0

/-- Definitional expansion of `truncLt`. -/
theorem truncLt_def {Ω : Type*} (X : ℕ → Ω → ℝ) (C : ℝ) (i : ℕ) (ω : Ω) :
    truncLt X C i ω = if X i ω < C then X i ω else 0 := rfl

/-- When `X i ω < C`, `truncLt X C i ω` equals `X i ω`. -/
@[simp, grind =]
theorem truncLt_of_lt {Ω : Type*} {X : ℕ → Ω → ℝ} {C : ℝ} {i : ℕ} {ω : Ω}
    (h : X i ω < C) : truncLt X C i ω = X i ω :=
  ite_eq_left h

/-- When `C ≤ X i ω`, `truncLt X C i ω` equals `0`. -/
@[simp, grind =]
theorem truncLt_of_le {Ω : Type*} {X : ℕ → Ω → ℝ} {C : ℝ} {i : ℕ} {ω : Ω}
    (h : C ≤ X i ω) : truncLt X C i ω = 0 :=
  ite_eq_right (not_lt_of_ge h)

/-- `truncLt X C i` agrees with the indicator of `X i ⁻¹' Set.Iio C` applied to `X i`. -/
theorem truncLt_eq_indicator {Ω : Type*} (X : ℕ → Ω → ℝ) (C : ℝ) (i : ℕ) :
    truncLt X C i = (X i ⁻¹' Set.Iio C).indicator (X i) := by
  ext ω
  simp [truncLt_def, Set.indicator]

/-- For positive threshold `C > 0`, the truncated increment `truncLt X C i ω` is bounded above by
`X i ω`. -/
theorem truncLt_le_self_of_pos {Ω : Type*} (X : ℕ → Ω → ℝ) {C : ℝ} (hC : 0 < C)
    (i : ℕ) (ω : Ω) : truncLt X C i ω ≤ X i ω := by
  by_cases h : X i ω < C
  · rw [truncLt_of_lt h]
  · have hle : C ≤ X i ω := not_lt.mp h
    rw [truncLt_of_le hle]
    exact hC.le.trans hle

/-- For positive threshold `C > 0`, the truncated increment `truncLt X C i ω` is bounded above by
`C`. -/
theorem truncLt_le_of_pos {Ω : Type*} (X : ℕ → Ω → ℝ) {C : ℝ} (hC : 0 < C)
    (i : ℕ) (ω : Ω) : truncLt X C i ω ≤ C := by
  by_cases h : X i ω < C
  · rw [truncLt_of_lt h]
    exact h.le
  · rw [truncLt_of_le (not_lt.mp h)]
    exact hC.le

/-- Pointwise absolute value of `truncLt X C i ω` is bounded by `|X i ω|`. -/
theorem abs_truncLt_le {Ω : Type*} (X : ℕ → Ω → ℝ) (C : ℝ) (i : ℕ) (ω : Ω) :
    |truncLt X C i ω| ≤ |X i ω| := by
  by_cases h : X i ω < C
  · rw [truncLt_of_lt h]
  · rw [truncLt_of_le (not_lt.mp h), abs_zero]
    exact abs_nonneg _

private lemma measurable_truncReal (C : ℝ) :
    Measurable fun x : ℝ ↦ if x < C then x else 0 :=
  measurable_id.ite measurableSet_Iio measurable_const

/-- If `X i` is measurable, then `truncLt X C i` is measurable. -/
theorem measurable_truncLt {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {i : ℕ}
    (hX : Measurable (X i)) (C : ℝ) : Measurable (truncLt X C i) :=
  (measurable_truncReal C).comp hX

/-- If `X i` is strongly measurable, then `truncLt X C i` is strongly measurable. -/
theorem stronglyMeasurable_truncLt {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {i : ℕ}
    (hX : StronglyMeasurable (X i)) (C : ℝ) : StronglyMeasurable (truncLt X C i) :=
  (measurable_truncLt hX.measurable C).stronglyMeasurable

/-- If `X i` is a.e. strongly measurable, then `truncLt X C i` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_truncLt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {i : ℕ} (hX : AEStronglyMeasurable (X i) μ) (C : ℝ) :
    AEStronglyMeasurable (truncLt X C i) μ :=
  ((measurable_truncReal C).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable

/-- If `X i` is integrable, then `truncLt X C i` is integrable. -/
theorem integrable_truncLt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {i : ℕ} (hX : Integrable (X i) μ) (C : ℝ) :
    Integrable (truncLt X C i) μ :=
  hX.mono (aestronglyMeasurable_truncLt hX.aestronglyMeasurable C)
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_truncLt_le X C i ω)

/-- Upper truncation at `C` preserves mutual independence of `X`. -/
theorem iIndepFun_truncLt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (C : ℝ) :
    iIndepFun (truncLt X C) μ :=
  hX.comp (fun _ x ↦ if x < C then x else 0) fun _ ↦ measurable_truncReal C

/-- Upper truncation at `C` preserves identical distribution. -/
theorem identDistrib_truncLt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} {i j : ℕ}
    (hXY : IdentDistrib (X i) (Y j) μ ν) (C : ℝ) :
    IdentDistrib (truncLt X C i) (truncLt Y C j) μ ν :=
  hXY.comp (measurable_truncReal C)

/-- For positive threshold `C > 0`, partial sums of `truncLt X C` are bounded above by the
partial sums of `X`. -/
theorem walkSum_truncLt_le {Ω : Type*} (X : ℕ → Ω → ℝ) {C : ℝ} (hC : 0 < C)
    (n : ℕ) (ω : Ω) :
    walkSum (truncLt X C) n ω ≤ walkSum X n ω := by
  simp only [walkSum_def]
  exact Finset.sum_le_sum fun i _ ↦ truncLt_le_self_of_pos X hC i ω

/-- For `C > 0`, if the truncated random walk `walkSum (truncLt X C) · ω` is bounded below,
then the untruncated walk `walkSum X · ω` is bounded below. -/
theorem bddBelow_range_walkSum_of_truncLt {Ω : Type*} {X : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 < C)
    {ω : Ω} (h : BddBelow (Set.range fun n ↦ walkSum (truncLt X C) n ω)) :
    BddBelow (Set.range fun n ↦ walkSum X n ω) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  exact (hm (Set.mem_range_self n)).trans (walkSum_truncLt_le X hC n ω)

/-- If `X 0` is integrable with strictly positive expectation, then there exists `C > 0` such
that `truncLt X C 0` also has strictly positive expectation (by dominated convergence as
`C = k + 1 → ∞`). -/
theorem exists_pos_integral_truncLt_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : Integrable (X 0) μ) (hpos : 0 < ∫ ω, X 0 ω ∂μ) :
    ∃ C : ℝ, 0 < C ∧ 0 < ∫ ω, truncLt X C 0 ω ∂μ := by
  let F : ℕ → Ω → ℝ := fun k ↦ truncLt X ((k + 1 : ℕ) : ℝ) 0
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k ↦
    aestronglyMeasurable_truncLt hX.aestronglyMeasurable _
  have hF_bound : ∀ k, ∀ᵐ ω ∂μ, ‖F k ω‖ ≤ ‖X 0 ω‖ := fun k ↦
    Eventually.of_forall fun ω ↦ by
      simpa [F, Real.norm_eq_abs] using abs_truncLt_le X ((k + 1 : ℕ) : ℝ) 0 ω
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ F k ω) atTop (𝓝 (X 0 ω)) :=
    Eventually.of_forall fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (X 0 ω)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hlt : X 0 ω < ((k + 1 : ℕ) : ℝ) :=
        hN.trans_le (Nat.cast_le.mpr (hk.trans (Nat.le_succ k)))
      exact (truncLt_of_lt hlt).symm
  have htend : Tendsto (fun k ↦ ∫ ω, F k ω ∂μ) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X 0 ω‖) hF_meas hX.norm hF_bound hF_lim
  obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_nhds hpos)).exists
  exact ⟨((k + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos k), hk⟩

end TruncLt

/-! ### Positive-axis hitting time and weak descending records (Step 2) -/

section HittingAndRecords

/-- First hitting time of the strictly positive half-line `(0, ∞)` at or after time `0`. -/
noncomputable def posHittingTime {Ω : Type*} (S : ℕ → Ω → ℝ) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter S (Set.Ioi 0) 0

/-- Definitional expansion of `posHittingTime`. -/
theorem posHittingTime_def {Ω : Type*} (S : ℕ → Ω → ℝ) :
    posHittingTime S = MeasureTheory.hittingAfter S (Set.Ioi 0) 0 := rfl

/-- `(n : WithTop ℕ) < posHittingTime S ω` if and only if `S k ω ≤ 0` for all `k ≤ n`. -/
theorem coe_lt_posHittingTime_iff {Ω : Type*} {S : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    (n : WithTop ℕ) < posHittingTime S ω ↔ ∀ k ≤ n, S k ω ≤ 0 := by
  rw [← not_le, posHittingTime_def]
  change ¬ MeasureTheory.hittingAfter S (Set.Ioi 0) 0 ω ≤ WithTop.some n ↔ _
  rw [MeasureTheory.hittingAfter_le_iff]
  simp only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_Ioi, not_exists, not_and, not_lt]

/-- If `S 0 ω ≤ 0`, then `posHittingTime S ω` is strictly positive. -/
theorem posHittingTime_pos_of_nonpos {Ω : Type*} {S : ℕ → Ω → ℝ} {ω : Ω}
    (h0 : S 0 ω ≤ 0) : (0 : WithTop ℕ) < posHittingTime S ω := by
  simpa only [Nat.cast_zero] using (coe_lt_posHittingTime_iff (S := S) (n := 0) (ω := ω)).mpr
    fun k hk ↦ (Nat.le_zero.mp hk) ▸ h0

/-- `posHittingTime S ω = ⊤` if and only if `S n ω ≤ 0` for every `n : ℕ`. -/
theorem posHittingTime_eq_top_iff {Ω : Type*} {S : ℕ → Ω → ℝ} {ω : Ω} :
    posHittingTime S ω = ⊤ ↔ ∀ n : ℕ, S n ω ≤ 0 := by
  rw [posHittingTime_def, MeasureTheory.hittingAfter_eq_top_iff]
  simp only [Nat.zero_le, forall_const, Set.mem_Ioi, not_lt]

/-- Time `n` is a weak descending record time for `S` at `ω` if `S n ω ≤ S k ω` for all
`k ≤ n`. -/
def IsWeakDescRecord {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Prop :=
  ∀ k ≤ n, S n ω ≤ S k ω

/-- Definitional expansion of `IsWeakDescRecord`. -/
theorem isWeakDescRecord_def {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    IsWeakDescRecord S n ω ↔ ∀ k ≤ n, S n ω ≤ S k ω := Iff.rfl

/-- `n` is a weak descending record time for `S` at `ω` if and only if `S n ω` equals the
minimum of `S k ω` over `0 ≤ k ≤ n`. -/
theorem isWeakDescRecord_iff_eq_inf' {Ω : Type*} {S : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    IsWeakDescRecord S n ω ↔
      S n ω = (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ S k ω) := by
  constructor
  · intro h
    refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    exact Finset.le_inf' _ _ fun k hk ↦ h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · intro heq k hk
    rw [heq]
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Time `0` is always a weak descending record time. -/
@[simp]
theorem isWeakDescRecord_zero {Ω : Type*} (S : ℕ → Ω → ℝ) (ω : Ω) :
    IsWeakDescRecord S 0 ω := by
  intro k hk
  rw [Nat.le_zero.mp hk]

/-- If every `S k` is measurable, then `{ω | IsWeakDescRecord S n ω}` is measurable. -/
theorem measurableSet_isWeakDescRecord {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Ω → ℝ}
    (hS : ∀ k, Measurable (S k)) (n : ℕ) :
    MeasurableSet {ω | IsWeakDescRecord S n ω} := by
  have heq : {ω | IsWeakDescRecord S n ω} =
      ⋂ k ∈ Finset.range (n + 1), {ω | S n ω ≤ S k ω} := by
    ext ω
    simp [isWeakDescRecord_def]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le (hS n) (hS k)

/-- Total number of weak descending record times of `S` at `ω`, valued in `ℝ≥0∞`. -/
noncomputable def weakDescRecordCount {Ω : Type*} (S : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := by
  classical exact ∑' n : ℕ, if IsWeakDescRecord S n ω then (1 : ℝ≥0∞) else 0

/-- Definitional expansion of `weakDescRecordCount`. -/
theorem weakDescRecordCount_def {Ω : Type*} (S : ℕ → Ω → ℝ) (ω : Ω) :
    weakDescRecordCount S ω = (by
      classical exact ∑' n : ℕ, if IsWeakDescRecord S n ω then (1 : ℝ≥0∞) else 0) :=
  rfl

/-- If every `S n` is measurable, then `weakDescRecordCount S` is measurable. -/
theorem measurable_weakDescRecordCount {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) : Measurable (weakDescRecordCount S) := by
  classical
  have hfun : weakDescRecordCount S =
      fun ω ↦ ∑' n : ℕ, if IsWeakDescRecord S n ω then (1 : ℝ≥0∞) else 0 :=
    funext fun ω ↦ weakDescRecordCount_def S ω
  rw [hfun]
  simp_rw [tsum_eq_iSup_sum]
  exact .iSup fun s ↦ s.measurable_fun_sum fun n _ ↦
    Measurable.ite (measurableSet_isWeakDescRecord hS n) measurable_const measurable_const

/-- The set of weak descending record times is finite if and only if `weakDescRecordCount S ω`
is finite (`< ⊤`). -/
theorem finite_isWeakDescRecord_iff_weakDescRecordCount_lt_top {Ω : Type*}
    {S : ℕ → Ω → ℝ} {ω : Ω} :
    {n : ℕ | IsWeakDescRecord S n ω}.Finite ↔ weakDescRecordCount S ω < ⊤ := by
  classical
  let s : Set ℕ := {n : ℕ | IsWeakDescRecord S n ω}
  have hcount : weakDescRecordCount S ω = s.encard := by
    rw [weakDescRecordCount_def, ← ENNReal.tsum_set_one s, tsum_subtype s (fun _ ↦ (1 : ℝ≥0∞))]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : IsWeakDescRecord S n ω <;> simp [s, Set.indicator, hn]
  rw [hcount, ← Set.encard_lt_top_iff]
  exact ⟨fun h ↦ by simpa using ENat.toENNReal_lt.mpr h,
    fun h ↦ by simpa using h⟩

/-- Any sequence `s : ℕ → ℝ` with only finitely many weak descending record times is bounded
from below. -/
theorem bddBelow_range_of_finite_weakDescRecord {s : ℕ → ℝ}
    (h : {n : ℕ | ∀ k ≤ n, s n ≤ s k}.Finite) : BddBelow (Set.range s) := by
  obtain ⟨N, hN⟩ := h.bddAbove
  let m : ℝ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one s
  refine ⟨m, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ N
    · exact Finset.inf'_le s (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    · have hnot : ¬ (∀ k ≤ n, s n ≤ s k) := fun hrec ↦ hle (hN hrec)
      push Not at hnot
      obtain ⟨k, hk_le, hk_lt⟩ := hnot
      have hk_lt_n : k < n := lt_of_le_of_ne hk_le fun hkn ↦ (hkn ▸ hk_lt).false
      exact (ih k hk_lt_n).trans hk_lt.le

end HittingAndRecords

end Papers.arxiv_2109_04315
