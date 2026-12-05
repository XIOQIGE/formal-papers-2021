module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Renegar, Song Zhou, "A Different
   Perspective On The Stochastic Convex Feasibility Problem", arXiv:2108.12029,
   https://arxiv.org/abs/2108.12029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2108_12029.Deterministic

/-!
# Hölderian Growth Assumption, Complexity Bounds, and Dyadic Stage Schedules

This module formalizes the Hölderian growth assumption, iteration complexity expressions, and
dyadic accuracy schedules shared by the stochastic and high-confidence Polyak feasibility analyses
in Renegar and Zhou ("A Different Perspective On The Stochastic Convex Feasibility Problem",
`arXiv:2108.12029`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_12029.HasHolderGrowth`, `Papers.arxiv_2108_12029.hasHolderGrowth_def`,
  `Papers.arxiv_2108_12029.hasHolderGrowth_iff`,
  `Papers.arxiv_2108_12029.HasHolderGrowth.infDist_le`: the uniform-probability Hölderian
  growth condition on `Metric.closedBall z₀ ‖x₀ - z₀‖ \ feasibleSet f` and its distance bound.
* `Papers.arxiv_2108_12029.growthMinFactor`, `Papers.arxiv_2108_12029.growthIterBound`,
  `Papers.arxiv_2108_12029.confidentGrowthIterBound`,
  `Papers.arxiv_2108_12029.growthMinFactor_nonneg`,
  `Papers.arxiv_2108_12029.four_le_mul_growthIterBound`,
  `Papers.arxiv_2108_12029.one_add_mul_growthIterBound`,
  `Papers.arxiv_2108_12029.growthMinFactor_eq_ennreal`: complexity expressions and basic
  nonnegativity, lower bound, algebraic relation, and `ℝ≥0∞` representation.
* `Papers.arxiv_2108_12029.dyadicLevel`, `Papers.arxiv_2108_12029.dyadicNumStages`,
  `Papers.arxiv_2108_12029.dyadicNumStages_pos`,
  `Papers.arxiv_2108_12029.dyadicLevel_dyadicNumStages_le`,
  `Papers.arxiv_2108_12029.lt_dyadicLevel_dyadicNumStages_sub_one`,
  `Papers.arxiv_2108_12029.dyadicNumStages_sub_one_lt_logb`: forward dyadic accuracy schedule
  and stage count properties.
* `Papers.arxiv_2108_12029.alignedDyadicLevel`,
  `Papers.arxiv_2108_12029.aligned_dyadic_stage_sum_le`,
  `Papers.arxiv_2108_12029.aligned_dyadic_floor_stage_sum_le`,
  `Papers.arxiv_2108_12029.dyadicForwardMinFactor`,
  `Papers.arxiv_2108_12029.dyadic_stage_sum_le_forward`,
  `Papers.arxiv_2108_12029.dyadic_floor_stage_sum_le_forward`,
  `Papers.arxiv_2108_12029.not_dyadic_stage_sum_le`,
  `Papers.arxiv_2108_12029.not_dyadic_floor_stage_sum_le`: dyadic stage-sum inequalities for the
  endpoint-aligned schedule (achieving `growthMinFactor`) and the unaligned forward schedule.

## Source correspondence

Read against `stochastic_convex_feasibility.tex`
(`arXiv:2108.12029v1`):

* Section 3 (``, ``, ``, ``,
  ``): `HasHolderGrowth`, `growthMinFactor`, `growthIterBound`, `dyadicLevel`,
  `dyadicNumStages`, and the dyadic stage-sum bounds. In the proof of ``
  (unnumbered geometric-sum display following ``, `lines 260–266`), re-indexing
  `\sum_{i=2}^I` to `\sum_{i=1}^{I-1}` without shifting `I - i` to `I - 1 - i` drops the
  `j = 0` term of the geometric sum for `dyadicLevel`, so `dyadicLevel` satisfies the sharp
  forward bound `dyadic_stage_sum_le_forward` rather than `growthMinFactor` directly (refuted in
  `not_dyadic_stage_sum_le`), while the endpoint-aligned schedule `alignedDyadicLevel` satisfies
  `aligned_dyadic_stage_sum_le` with `growthMinFactor` verbatim.
* Section 4 (``, ``, ``, ``):
  `confidentGrowthIterBound`, `one_add_mul_growthIterBound`, and `aligned_dyadic_stage_sum_le`.

## Formalization Notes

None on the theorem statements (``, ``); the off-by-one re-indexing
slip in the intermediate proof display (`lines 260–266`) of `arXiv:2108.12029v1` is documented
above.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Finset
open scoped ENNReal

namespace Papers.arxiv_2108_12029

/-! ### Hölderian growth assumption -/

section HolderGrowthAssumption

/-- Hölderian growth condition on `Metric.closedBall z₀ ‖x₀ - z₀‖ \ feasibleSet f` with
growth constant `μ_g > 0`, exponent `d ≥ 1`, and probability threshold `0 < Δ ≤ 1`. -/
def HasHolderGrowth {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (P : Measure Ω) (f : Ω → E → ℝ) (z₀ x₀ : E) (μ_g d Δ : ℝ) : Prop :=
  0 < μ_g ∧ 1 ≤ d ∧ 0 < Δ ∧ Δ ≤ 1 ∧
    ∀ x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ \ feasibleSet f,
      Δ ≤ P.real { ω | μ_g * Metric.infDist x (feasibleSet f) ^ d ≤ f ω x }

/-- Defining formula for `HasHolderGrowth`. -/
theorem hasHolderGrowth_def {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (P : Measure Ω) (f : Ω → E → ℝ) (z₀ x₀ : E) (μ_g d Δ : ℝ) :
    HasHolderGrowth P f z₀ x₀ μ_g d Δ =
      (0 < μ_g ∧ 1 ≤ d ∧ 0 < Δ ∧ Δ ≤ 1 ∧
        ∀ x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ \ feasibleSet f,
          Δ ≤ P.real { ω | μ_g * Metric.infDist x (feasibleSet f) ^ d ≤ f ω x }) := rfl

/-- Equivalence characterization for `HasHolderGrowth`. -/
@[simp, grind =] theorem hasHolderGrowth_iff
    {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (P : Measure Ω) (f : Ω → E → ℝ) (z₀ x₀ : E) (μ_g d Δ : ℝ) :
    HasHolderGrowth P f z₀ x₀ μ_g d Δ ↔
      0 < μ_g ∧ 1 ≤ d ∧ 0 < Δ ∧ Δ ≤ 1 ∧
        ∀ x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ \ feasibleSet f,
          Δ ≤ P.real { ω | μ_g * Metric.infDist x (feasibleSet f) ^ d ≤ f ω x } := Iff.rfl

/-- Distance-to-feasibility bound under `HasHolderGrowth`: any point
`x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖` with `1 - Γ ≤ P.real (sublevelSet f x e)` (`Γ < Δ`,
`0 ≤ e`) satisfies `Metric.infDist x (feasibleSet f) ≤ (e / μ_g) ^ (1 / d)`. -/
theorem HasHolderGrowth.infDist_le
    {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → E → ℝ} {z₀ x₀ : E} {μ_g d Δ : ℝ}
    (hgrowth : HasHolderGrowth P f z₀ x₀ μ_g d Δ)
    {x : E} (hx : x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖)
    (hf : Measurable (fun ω ↦ f ω x))
    {Γ e : ℝ} (hΓΔ : Γ < Δ) (he : 0 ≤ e)
    (hsub : 1 - Γ ≤ P.real (sublevelSet f x e)) :
    Metric.infDist x (feasibleSet f) ≤ (e / μ_g) ^ (1 / d) := by
  obtain ⟨hμ, hd, _, _, hg⟩ := (hasHolderGrowth_iff P f z₀ x₀ μ_g d Δ).1 hgrowth
  exact infDist_le_of_growth_of_prob_sublevelSet_ge P hx hf hμ hd hΓΔ he hg hsub

end HolderGrowthAssumption

/-! ### Iteration complexity expressions under Hölderian growth -/

section ComplexityBounds

/-- Logarithmic-vs-geometric factor `min { 1 / (4^(1 - 1/d) - 1), log₂(M * dist₀ / ε) }`
appearing in the iteration complexity bounds under Hölderian growth (reducing to
`log₂(M * dist₀ / ε)` when `d = 1`). -/
def growthMinFactor (M d ε dist₀ : ℝ) : ℝ :=
  if d = 1 then Real.logb 2 (M * dist₀ / ε)
  else min (1 / (4 ^ (1 - 1 / d) - 1)) (Real.logb 2 (M * dist₀ / ε))

/-- Defining formula for `growthMinFactor`. -/
theorem growthMinFactor_def (M d ε dist₀ : ℝ) :
    growthMinFactor M d ε dist₀ =
      if d = 1 then Real.logb 2 (M * dist₀ / ε)
      else min (1 / (4 ^ (1 - 1 / d) - 1)) (Real.logb 2 (M * dist₀ / ε)) := rfl

/-- Expected iteration complexity bound under Hölderian growth for minibatch Polyak steps with
per-step success probability `p`. -/
def growthIterBound (M μ_g d ε dist₀ p : ℝ) : ℝ :=
  (4 / p) * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
    growthMinFactor M d ε dist₀)

/-- Defining formula for `growthIterBound`. -/
theorem growthIterBound_def (M μ_g d ε dist₀ p : ℝ) :
    growthIterBound M μ_g d ε dist₀ p =
      (4 / p) * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        growthMinFactor M d ε dist₀) := rfl

/-- Deterministic iteration complexity bound under Hölderian growth for the high-confidence
algorithm on error-free trajectories. -/
def confidentGrowthIterBound (M μ_g d ε dist₀ : ℝ) : ℝ :=
  5 + 4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
    growthMinFactor M d ε dist₀

/-- Defining formula for `confidentGrowthIterBound`. -/
theorem confidentGrowthIterBound_def (M μ_g d ε dist₀ : ℝ) :
    confidentGrowthIterBound M μ_g d ε dist₀ =
      5 + 4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        growthMinFactor M d ε dist₀ := rfl

/-- Nonnegativity of `growthMinFactor M d ε dist₀` for `1 ≤ d`, `0 < ε`, and
`ε ≤ M * dist₀`. -/
theorem growthMinFactor_nonneg {M d ε dist₀ : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hle : ε ≤ M * dist₀) :
    0 ≤ growthMinFactor M d ε dist₀ := by
  have hlog : 0 ≤ Real.logb 2 (M * dist₀ / ε) :=
    Real.logb_nonneg one_lt_two ((one_le_div hε).2 hle)
  rw [growthMinFactor_def]
  split_ifs with hd1
  · exact hlog
  · have hd_gt : 1 < d := lt_of_le_of_ne hd (Ne.symm hd1)
    have hd_pos : 0 < d := by linarith
    have hexp : 0 < 1 - 1 / d := sub_pos.2 ((div_lt_one hd_pos).2 hd_gt)
    have hpow : 1 < (4 : ℝ) ^ (1 - 1 / d) := Real.one_lt_rpow (by norm_num) hexp
    have hgeom : 0 ≤ 1 / ((4 : ℝ) ^ (1 - 1 / d) - 1) :=
      div_nonneg zero_le_one (sub_pos.2 hpow).le
    exact le_min hgeom hlog

/-- Lower bound `4 ≤ p * growthIterBound M μ_g d ε dist₀ p` for `p ≠ 0`, `1 ≤ d`, `0 < ε`, and
`ε ≤ M * dist₀`. -/
theorem four_le_mul_growthIterBound {M μ_g d ε dist₀ p : ℝ} (hp : p ≠ 0)
    (hd : 1 ≤ d) (hε : 0 < ε) (hle : ε ≤ M * dist₀) :
    4 ≤ p * growthIterBound M μ_g d ε dist₀ p := by
  rw [growthIterBound_def]
  have hmin : 0 ≤ growthMinFactor M d ε dist₀ := growthMinFactor_nonneg hd hε hle
  have hterm : 0 ≤ (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
      growthMinFactor M d ε dist₀ :=
    mul_nonneg (sq_nonneg _) hmin
  have hmul : p * ((4 / p) * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
      growthMinFactor M d ε dist₀)) =
      4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        growthMinFactor M d ε dist₀) := by
    field_simp
  rw [hmul]
  linarith

/-- Algebraic identity relating `growthIterBound` and `confidentGrowthIterBound` when
`p ≠ 0`. -/
theorem one_add_mul_growthIterBound (M μ_g d ε dist₀ : ℝ) {p : ℝ} (hp : p ≠ 0) :
    1 + p * growthIterBound M μ_g d ε dist₀ p =
      confidentGrowthIterBound M μ_g d ε dist₀ := by
  rw [growthIterBound_def, confidentGrowthIterBound_def]
  field_simp
  ring

/-- Extended-nonnegative representation of `growthMinFactor M d ε dist₀` using `0⁻¹ = ⊤` at
`d = 1`. -/
theorem growthMinFactor_eq_ennreal {M d ε dist₀ : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hle : ε ≤ M * dist₀) :
    growthMinFactor M d ε dist₀ =
      (min ((ENNReal.ofReal (4 ^ (1 - 1 / d) - 1))⁻¹)
        (ENNReal.ofReal (Real.logb 2 (M * dist₀ / ε)))).toReal := by
  have hlog : 0 ≤ Real.logb 2 (M * dist₀ / ε) :=
    Real.logb_nonneg one_lt_two ((one_le_div hε).2 hle)
  rw [growthMinFactor_def]
  split_ifs with hd1
  · subst hd1
    simp only [div_one, sub_self, Real.rpow_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
      min_eq_right le_top]
    exact (ENNReal.toReal_ofReal hlog).symm
  · have hd_gt : 1 < d := lt_of_le_of_ne hd (Ne.symm hd1)
    have hd_pos : 0 < d := by linarith
    have hexp : 0 < 1 - 1 / d := sub_pos.2 ((div_lt_one hd_pos).2 hd_gt)
    have hsub_pos : 0 < (4 : ℝ) ^ (1 - 1 / d) - 1 :=
      sub_pos.2 (Real.one_lt_rpow (by norm_num) hexp)
    rw [← ENNReal.ofReal_inv_of_pos hsub_pos, ← one_div, ← ENNReal.ofReal_min]
    exact (ENNReal.toReal_ofReal (le_min (div_nonneg zero_le_one hsub_pos.le) hlog)).symm

end ComplexityBounds

/-! ### Dyadic accuracy schedules -/

section DyadicSchedule

/-- Dyadic accuracy level `(1 / 2)^i * (M * dist₀)` at stage `i`. -/
def dyadicLevel (M dist₀ : ℝ) (i : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ i * (M * dist₀)

/-- Defining formula for `dyadicLevel`. -/
theorem dyadicLevel_def (M dist₀ : ℝ) (i : ℕ) :
    dyadicLevel M dist₀ i = (1 / 2 : ℝ) ^ i * (M * dist₀) := rfl

/-- Initial dyadic level `dyadicLevel M dist₀ 0 = M * dist₀`. -/
@[simp, grind =] theorem dyadicLevel_zero (M dist₀ : ℝ) :
    dyadicLevel M dist₀ 0 = M * dist₀ := by
  simp [dyadicLevel_def]

/-- One-step halving recurrence `dyadicLevel M dist₀ (i + 1) = (1 / 2) * dyadicLevel M dist₀ i`. -/
theorem dyadicLevel_succ (M dist₀ : ℝ) (i : ℕ) :
    dyadicLevel M dist₀ (i + 1) = (1 / 2 : ℝ) * dyadicLevel M dist₀ i := by
  rw [dyadicLevel_def, dyadicLevel_def, pow_succ', mul_assoc]

/-- Positivity of `dyadicLevel M dist₀ i` when `0 < M` and `0 < dist₀`. -/
theorem dyadicLevel_pos {M dist₀ : ℝ} (hM : 0 < M) (hdist : 0 < dist₀) (i : ℕ) :
    0 < dyadicLevel M dist₀ i := by
  rw [dyadicLevel_def]
  positivity

/-- Monotone nonincreasing property of `dyadicLevel M dist₀` when `0 ≤ M` and `0 ≤ dist₀`. -/
theorem dyadicLevel_antitone {M dist₀ : ℝ} (hM : 0 ≤ M) (hdist : 0 ≤ dist₀) :
    Antitone (dyadicLevel M dist₀) := by
  intro i j hij
  rw [dyadicLevel_def, dyadicLevel_def]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (mul_nonneg hM hdist)

/-- Number of dyadic halving stages `⌈log₂(M * dist₀ / ε)⌉`. -/
def dyadicNumStages (M dist₀ ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (M * dist₀ / ε))

/-- Defining formula for `dyadicNumStages`. -/
theorem dyadicNumStages_def (M dist₀ ε : ℝ) :
    dyadicNumStages M dist₀ ε = Nat.ceil (Real.logb 2 (M * dist₀ / ε)) := rfl

/-- Positivity `1 ≤ dyadicNumStages M dist₀ ε` when `0 < M`, `0 < ε`, and `ε < M * dist₀`. -/
theorem dyadicNumStages_pos {M dist₀ ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hlt : ε < M * dist₀) :
    1 ≤ dyadicNumStages M dist₀ ε := by
  have hlt' : ε / M < dist₀ := (div_lt_iff₀' hM).2 hlt
  have hgt : 1 < M * dist₀ / ε := by
    rw [one_lt_div hε, ← div_lt_iff₀' hM]
    exact hlt'
  rw [dyadicNumStages_def]
  exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (Real.logb_pos one_lt_two hgt))

/-- Terminal bound `dyadicLevel M dist₀ (dyadicNumStages M dist₀ ε) ≤ ε` when `0 < M`, `0 < ε`,
and `ε < M * dist₀`. -/
theorem dyadicLevel_dyadicNumStages_le {M dist₀ ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hlt : ε < M * dist₀) :
    dyadicLevel M dist₀ (dyadicNumStages M dist₀ ε) ≤ ε := by
  have hMdist : 0 < M * dist₀ := mul_pos hM (pos_of_mul_pos_right (hε.trans hlt) hM.le)
  have hle_ceil : Real.logb 2 (M * dist₀ / ε) ≤ (dyadicNumStages M dist₀ ε : ℝ) :=
    Nat.le_ceil _
  have hpow_le : (2 : ℝ) ^ Real.logb 2 (M * dist₀ / ε) ≤
      (2 : ℝ) ^ (dyadicNumStages M dist₀ ε : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hle_ceil
  rw [Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hMdist hε),
    Real.rpow_natCast] at hpow_le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicNumStages M dist₀ ε := by positivity
  rw [dyadicLevel_def, one_div, inv_pow, inv_mul_le_iff₀ hpow_pos]
  exact (div_le_iff₀ hε).1 hpow_le

/-- Strict upper bound `((dyadicNumStages M dist₀ ε - 1 : ℕ) : ℝ) < log₂(M * dist₀ / ε)`
when `0 < M`, `0 < ε`, and `ε < M * dist₀`. -/
theorem dyadicNumStages_sub_one_lt_logb {M dist₀ ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hlt : ε < M * dist₀) :
    ((dyadicNumStages M dist₀ ε - 1 : ℕ) : ℝ) < Real.logb 2 (M * dist₀ / ε) := by
  have hlog_pos : 0 < Real.logb 2 (M * dist₀ / ε) :=
    Real.logb_pos one_lt_two ((one_lt_div hε).2 hlt)
  have hI_pos : 1 ≤ dyadicNumStages M dist₀ ε := dyadicNumStages_pos hM hε hlt
  have hceil_lt : (dyadicNumStages M dist₀ ε : ℝ) < Real.logb 2 (M * dist₀ / ε) + 1 :=
    Nat.ceil_lt_add_one hlog_pos.le
  rw [Nat.cast_sub hI_pos, Nat.cast_one]
  linarith

/-- Strict penultimate lower bound
`ε < dyadicLevel M dist₀ (dyadicNumStages M dist₀ ε - 1)` when `0 < M`, `0 < ε`, and
`ε < M * dist₀`. -/
theorem lt_dyadicLevel_dyadicNumStages_sub_one {M dist₀ ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hlt : ε < M * dist₀) :
    ε < dyadicLevel M dist₀ (dyadicNumStages M dist₀ ε - 1) := by
  have hMdist : 0 < M * dist₀ := hε.trans hlt
  have hlt_log : ((dyadicNumStages M dist₀ ε - 1 : ℕ) : ℝ) <
      Real.logb 2 (M * dist₀ / ε) :=
    dyadicNumStages_sub_one_lt_logb hM hε hlt
  have hpow_lt : (2 : ℝ) ^ ((dyadicNumStages M dist₀ ε - 1 : ℕ) : ℝ) <
      (2 : ℝ) ^ Real.logb 2 (M * dist₀ / ε) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_log
  rw [Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hMdist hε),
    Real.rpow_natCast] at hpow_lt
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (dyadicNumStages M dist₀ ε - 1) := by positivity
  rw [dyadicLevel_def, one_div, inv_pow, lt_inv_mul_iff₀ hpow_pos]
  exact (lt_div_iff₀ hε).1 hpow_lt

end DyadicSchedule

/-! ### Aligned dyadic schedule and stage-sum inequalities -/

section StageSums

private lemma two_rpow_sq_eq_four_rpow (d : ℝ) :
    ((2 : ℝ) ^ (1 - 1 / d)) ^ 2 = (4 : ℝ) ^ (1 - 1 / d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
    Real.rpow_mul zero_le_two]
  norm_num

private lemma two_pow_mul_rpow (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    ((2 : ℝ) ^ n * ε) ^ s = ((2 : ℝ) ^ s) ^ n * ε ^ s := by
  rw [Real.mul_rpow (by positivity) hε, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) s,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma scaled_inv_pow_sq (C a : ℝ) (n : ℕ) :
    (2 * C * (1 / a) ^ n) ^ 2 = 4 * C ^ 2 * (1 / a ^ 2) ^ n := by
  rw [mul_pow, mul_pow, one_div_pow, one_div_pow, ← pow_mul, mul_comm n 2, pow_mul]
  ring

/-- Endpoint-aligned dyadic accuracy schedule `(1 / 2)^i * (2^(dyadicNumStages M dist₀ ε) * ε)`,
which starts at `2^I * ε ≥ M * dist₀` and hits `ε` at stage `I = dyadicNumStages M dist₀ ε`. -/
def alignedDyadicLevel (M dist₀ ε : ℝ) (i : ℕ) : ℝ :=
  dyadicLevel 1 ((2 : ℝ) ^ dyadicNumStages M dist₀ ε * ε) i

/-- Defining formula for `alignedDyadicLevel`. -/
theorem alignedDyadicLevel_def (M dist₀ ε : ℝ) (i : ℕ) :
    alignedDyadicLevel M dist₀ ε i =
      dyadicLevel 1 ((2 : ℝ) ^ dyadicNumStages M dist₀ ε * ε) i := rfl

/-- Initial value `alignedDyadicLevel M dist₀ ε 0 = 2^(dyadicNumStages M dist₀ ε) * ε`. -/
@[simp, grind =] theorem alignedDyadicLevel_zero (M dist₀ ε : ℝ) :
    alignedDyadicLevel M dist₀ ε 0 = (2 : ℝ) ^ dyadicNumStages M dist₀ ε * ε := by
  simp [alignedDyadicLevel_def]

/-- One-step halving recurrence for `alignedDyadicLevel`. -/
theorem alignedDyadicLevel_succ (M dist₀ ε : ℝ) (i : ℕ) :
    alignedDyadicLevel M dist₀ ε (i + 1) =
      (1 / 2 : ℝ) * alignedDyadicLevel M dist₀ ε i :=
  dyadicLevel_succ 1 ((2 : ℝ) ^ dyadicNumStages M dist₀ ε * ε) i

/-- Positivity of `alignedDyadicLevel M dist₀ ε i` when `0 < ε`. -/
theorem alignedDyadicLevel_pos {M dist₀ ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    0 < alignedDyadicLevel M dist₀ ε i :=
  dyadicLevel_pos zero_lt_one (by positivity) i

/-- Monotone nonincreasing property of `alignedDyadicLevel M dist₀ ε` when `0 ≤ ε`. -/
theorem alignedDyadicLevel_antitone {M dist₀ ε : ℝ} (hε : 0 ≤ ε) :
    Antitone (alignedDyadicLevel M dist₀ ε) :=
  dyadicLevel_antitone zero_le_one (by positivity)

/-- Initial dominance `M * dist₀ ≤ alignedDyadicLevel M dist₀ ε 0` when `0 < M`, `0 < ε`, and
`ε < M * dist₀`. -/
theorem mul_le_alignedDyadicLevel_zero {M dist₀ ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hlt : ε < M * dist₀) :
    M * dist₀ ≤ alignedDyadicLevel M dist₀ ε 0 := by
  have hle := dyadicLevel_dyadicNumStages_le hM hε hlt
  rw [dyadicLevel_def, one_div, inv_pow] at hle
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicNumStages M dist₀ ε := by positivity
  rw [alignedDyadicLevel_zero]
  exact (inv_mul_le_iff₀ hpow_pos).1 hle

/-- Exact terminal identity `alignedDyadicLevel M dist₀ ε (dyadicNumStages M dist₀ ε) = ε`. -/
theorem alignedDyadicLevel_dyadicNumStages (M dist₀ ε : ℝ) :
    alignedDyadicLevel M dist₀ ε (dyadicNumStages M dist₀ ε) = ε := by
  rw [alignedDyadicLevel_def, dyadicLevel_def, one_mul, ← mul_assoc, ← mul_pow]
  norm_num

private lemma alignedDyadicLevel_eq_two_pow_mul {M dist₀ ε : ℝ} {i : ℕ}
    (hi : i ≤ dyadicNumStages M dist₀ ε) :
    alignedDyadicLevel M dist₀ ε i =
      (2 : ℝ) ^ (dyadicNumStages M dist₀ ε - i) * ε := by
  rw [alignedDyadicLevel_def, dyadicLevel_def, one_mul,
    show dyadicNumStages M dist₀ ε = i + (dyadicNumStages M dist₀ ε - i) by omega,
    pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num

private lemma geom_Icc_one_le_growthMinFactor {M d ε dist₀ : ℝ} (hd : 1 ≤ d)
    (hε : 0 < ε) (hlt : ε < M * dist₀) :
    ∑ j ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε - 1),
        (1 / (4 : ℝ) ^ (1 - 1 / d)) ^ j ≤
      growthMinFactor M d ε dist₀ := by
  set I : ℕ := dyadicNumStages M dist₀ ε
  have hlog_pos : 0 < Real.logb 2 (M * dist₀ / ε) :=
    Real.logb_pos one_lt_two ((one_lt_div hε).2 hlt)
  have hI_pos : 1 ≤ I := Nat.succ_le_of_lt (Nat.ceil_pos.2 hlog_pos)
  have hI_lt : ((I - 1 : ℕ) : ℝ) < Real.logb 2 (M * dist₀ / ε) := by
    have hceil_lt : (I : ℝ) < Real.logb 2 (M * dist₀ / ε) + 1 :=
      Nat.ceil_lt_add_one hlog_pos.le
    rw [Nat.cast_sub hI_pos, Nat.cast_one]
    linarith
  rw [growthMinFactor_def]
  split_ifs with hd1
  · subst hd1
    simp only [div_one, sub_self, Real.rpow_zero, one_pow, sum_const,
      Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    exact hI_lt.le
  · have hd_gt : 1 < d := lt_of_le_of_ne hd (Ne.symm hd1)
    have hd_pos : 0 < d := by linarith
    have hexp : 0 < 1 - 1 / d := sub_pos.2 ((div_lt_one hd_pos).2 hd_gt)
    have hpow4 : 1 < (4 : ℝ) ^ (1 - 1 / d) := Real.one_lt_rpow (by norm_num) hexp
    set r : ℝ := 1 / (4 : ℝ) ^ (1 - 1 / d)
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := (div_lt_one (by positivity)).2 hpow4
    have hbound_log : ∑ j ∈ Finset.Icc 1 (I - 1), r ^ j ≤ Real.logb 2 (M * dist₀ / ε) := by
      have hterm_le : ∀ j ∈ Finset.Icc 1 (I - 1), r ^ j ≤ (1 : ℝ) := fun j _ ↦
        pow_le_one₀ hr_pos.le hr_lt.le
      calc ∑ j ∈ Finset.Icc 1 (I - 1), r ^ j
          ≤ ∑ _j ∈ Finset.Icc 1 (I - 1), (1 : ℝ) := Finset.sum_le_sum hterm_le
        _ = ((I - 1 : ℕ) : ℝ) := by simp [Nat.card_Icc]
        _ ≤ Real.logb 2 (M * dist₀ / ε) := hI_lt.le
    have hbound_geom : ∑ j ∈ Finset.Icc 1 (I - 1), r ^ j ≤
        1 / ((4 : ℝ) ^ (1 - 1 / d) - 1) := by
      have hshift : ∑ j ∈ Finset.Icc 1 (I - 1), r ^ j =
          r * ∑ k ∈ Finset.range (I - 1), r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun j ↦ j - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact Finset.mem_range.2 (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          omega
        · intro k _
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          simp [pow_succ']
      rw [hshift, geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have h1mr_pos : 0 < 1 - r := sub_pos.2 hr_lt
      have hdiv_le : (1 - r ^ (I - 1)) / (1 - r) ≤ 1 / (1 - r) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le _)) h1mr_pos.le
      have hr_eq : r * (1 / (1 - r)) = 1 / ((4 : ℝ) ^ (1 - 1 / d) - 1) := by
        have h4_ne : (4 : ℝ) ^ (1 - 1 / d) ≠ 0 := by positivity
        have h4_sub_ne : (4 : ℝ) ^ (1 - 1 / d) - 1 ≠ 0 := (sub_pos.2 hpow4).ne'
        dsimp [r]
        field_simp
      exact (mul_le_mul_of_nonneg_left hdiv_le hr_pos.le).trans_eq hr_eq
    exact le_min hbound_geom hbound_log

private lemma stage_quot_eq {M e_prev μ_g d : ℝ} (he_prev : 0 < e_prev) (hμ : 0 < μ_g) :
    M * (e_prev / μ_g) ^ (1 / d) / ((1 / 2 : ℝ) * e_prev) =
      2 * M / (μ_g ^ (1 / d) * e_prev ^ (1 - 1 / d)) := by
  have he_split : e_prev = e_prev ^ (1 - 1 / d) * e_prev ^ (1 / d) := by
    rw [← Real.rpow_add he_prev, sub_add_cancel, Real.rpow_one]
  rw [Real.div_rpow he_prev.le hμ.le (1 / d)]
  conv_lhs =>
    rhs
    rw [he_split]
  have h1 : e_prev ^ (1 / d) ≠ 0 := (Real.rpow_pos_of_pos he_prev _).ne'
  have h2 : μ_g ^ (1 / d) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have h3 : e_prev ^ (1 - 1 / d) ≠ 0 := (Real.rpow_pos_of_pos he_prev _).ne'
  field_simp

private lemma aligned_stage_term_sq_le {M dist₀ ε μ_g d : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hμ : 0 < μ_g) (hd : 1 ≤ d) {i : ℕ} (hi2 : 2 ≤ i)
    (hiI : i ≤ dyadicNumStages M dist₀ ε)
    {dist_prev : ℝ} (hd0 : 0 ≤ dist_prev)
    (hdle : dist_prev ≤ (alignedDyadicLevel M dist₀ ε (i - 1) / μ_g) ^ (1 / d)) :
    (M * dist_prev / alignedDyadicLevel M dist₀ ε i) ^ 2 ≤
      4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        (1 / (4 : ℝ) ^ (1 - 1 / d)) ^ (dyadicNumStages M dist₀ ε - i + 1) := by
  set I : ℕ := dyadicNumStages M dist₀ ε
  set e_prev : ℝ := alignedDyadicLevel M dist₀ ε (i - 1)
  set e_cur : ℝ := alignedDyadicLevel M dist₀ ε i
  have he_prev_pos : 0 < e_prev := alignedDyadicLevel_pos hε (i - 1)
  have he_cur_pos : 0 < e_cur := alignedDyadicLevel_pos hε i
  have he_cur_eq : e_cur = (1 / 2 : ℝ) * e_prev := by
    simpa [e_cur, e_prev, Nat.sub_add_cancel (by omega : 1 ≤ i)] using
      alignedDyadicLevel_succ M dist₀ ε (i - 1)
  have he_prev_eq : e_prev = (2 : ℝ) ^ (I - i + 1) * ε := by
    have hsub : I - (i - 1) = I - i + 1 := by omega
    simpa [e_prev, I, hsub] using
      alignedDyadicLevel_eq_two_pow_mul (M := M) (dist₀ := dist₀) (ε := ε) (by omega : i - 1 ≤ I)
  have hquot_nonneg : 0 ≤ M * dist_prev / e_cur :=
    div_nonneg (mul_nonneg hM.le hd0) he_cur_pos.le
  have hquot_le1 : M * dist_prev / e_cur ≤
      M * (e_prev / μ_g) ^ (1 / d) / ((1 / 2 : ℝ) * e_prev) := by
    rw [he_cur_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdle hM.le)
      (mul_nonneg (by norm_num) he_prev_pos.le)
  have hquot_eq1 : M * (e_prev / μ_g) ^ (1 / d) / ((1 / 2 : ℝ) * e_prev) =
      2 * M / (μ_g ^ (1 / d) * e_prev ^ (1 - 1 / d)) :=
    stage_quot_eq he_prev_pos hμ
  set a : ℝ := (2 : ℝ) ^ (1 - 1 / d)
  have ha_pos : 0 < a := by positivity
  have he_prev_rpow : e_prev ^ (1 - 1 / d) = a ^ (I - i + 1) * ε ^ (1 - 1 / d) := by
    rw [he_prev_eq]
    exact two_pow_mul_rpow (I - i + 1) hε.le (1 - 1 / d)
  have hquot_eq2 : 2 * M / (μ_g ^ (1 / d) * e_prev ^ (1 - 1 / d)) =
      2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i + 1) := by
    rw [he_prev_rpow]
    have h1 : μ_g ^ (1 / d) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    have h2 : ε ^ (1 - 1 / d) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have h3 : a ^ (I - i + 1) ≠ 0 := (pow_pos ha_pos _).ne'
    field_simp
    rw [one_div, inv_pow, mul_inv_cancel₀ h3]
  have hquot_le : M * dist_prev / e_cur ≤
      2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i + 1) :=
    hquot_le1.trans_eq (hquot_eq1.trans hquot_eq2)
  have hsq_le : (M * dist_prev / e_cur) ^ 2 ≤
      (2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i + 1)) ^ 2 :=
    pow_le_pow_left₀ hquot_nonneg hquot_le 2
  have hsq_eq : (2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i + 1)) ^ 2 =
      4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        (1 / (4 : ℝ) ^ (1 - 1 / d)) ^ (I - i + 1) := by
    rw [scaled_inv_pow_sq, two_rpow_sq_eq_four_rpow d]
  exact hsq_le.trans_eq hsq_eq

/-- Dyadic stage-sum inequality for `alignedDyadicLevel`: for any nonnegative sequence
`distSeq : ℕ → ℝ` with `distSeq 0 = dist₀` and
`distSeq (i - 1) ≤ (alignedDyadicLevel M dist₀ ε (i - 1) / μ_g) ^ (1 / d)` for
`2 ≤ i ≤ dyadicNumStages M dist₀ ε`, the stage sum over
`i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε)` is bounded above by
`4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 * growthMinFactor M d ε dist₀)`. -/
theorem aligned_dyadic_stage_sum_le {M dist₀ ε μ_g d : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hlt : ε < M * dist₀) (hμ : 0 < μ_g) (hd : 1 ≤ d)
    (distSeq : ℕ → ℝ) (h0 : distSeq 0 = dist₀)
    (hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
      0 ≤ distSeq (i - 1) ∧
        distSeq (i - 1) ≤ (alignedDyadicLevel M dist₀ ε (i - 1) / μ_g) ^ (1 / d)) :
    ∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
        (M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2 ≤
      4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        growthMinFactor M d ε dist₀) := by
  set I : ℕ := dyadicNumStages M dist₀ ε
  have hI_pos : 1 ≤ I := dyadicNumStages_pos hM hε hlt
  have hIcc_split : Finset.Icc 1 I = insert 1 (Finset.Icc 2 I) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 I := by simp
  rw [hIcc_split, Finset.sum_insert h1_not_mem]
  have hfirst_le : (M * distSeq (1 - 1) / alignedDyadicLevel M dist₀ ε 1) ^ 2 ≤ 4 := by
    simp only [Nat.sub_self, h0]
    have he1_pos : 0 < alignedDyadicLevel M dist₀ ε 1 := alignedDyadicLevel_pos hε 1
    have he1_ge : (1 / 2 : ℝ) * (M * dist₀) ≤ alignedDyadicLevel M dist₀ ε 1 := by
      rw [alignedDyadicLevel_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_alignedDyadicLevel_zero hM hε hlt) (by norm_num)
    have hMdist : 0 < M * dist₀ := hε.trans hlt
    have hdist0_ne : dist₀ ≠ 0 := right_ne_zero_of_mul hMdist.ne'
    have hquot_nonneg : 0 ≤ M * dist₀ / alignedDyadicLevel M dist₀ ε 1 :=
      div_nonneg hMdist.le he1_pos.le
    have hquot_le : M * dist₀ / alignedDyadicLevel M dist₀ ε 1 ≤ 2 := by
      calc M * dist₀ / alignedDyadicLevel M dist₀ ε 1
          ≤ M * dist₀ / ((1 / 2 : ℝ) * (M * dist₀)) :=
            div_le_div_of_nonneg_left hMdist.le (by positivity) he1_ge
        _ = 2 := by
            have hM_ne : M ≠ 0 := hM.ne'
            field_simp
    calc (M * dist₀ / alignedDyadicLevel M dist₀ ε 1) ^ 2
        ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ hquot_nonneg hquot_le 2
      _ = 4 := by norm_num
  set C : ℝ := 4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2
  set r : ℝ := 1 / (4 : ℝ) ^ (1 - 1 / d)
  have hC_nonneg : 0 ≤ C := by positivity
  have htail_le : ∑ i ∈ Finset.Icc 2 I,
      (M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2 ≤
      C * ∑ j ∈ Finset.Icc 1 (I - 1), r ^ j := by
    have hterm : ∀ i ∈ Finset.Icc 2 I,
        (M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2 ≤
          C * r ^ (I - i + 1) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact aligned_stage_term_sq_le hM hε hμ hd hi.1 hi.2
        (hseq i hi.1 hi.2).1 (hseq i hi.1 hi.2).2
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij' (fun i ↦ I - i + 1) (fun j ↦ I + 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro _ _
      rfl
  have hgeom : ∑ j ∈ Finset.Icc 1 (I - 1), r ^ j ≤ growthMinFactor M d ε dist₀ :=
    geom_Icc_one_le_growthMinFactor hd hε hlt
  have htail_bound : ∑ i ∈ Finset.Icc 2 I,
      (M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2 ≤
      4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 * growthMinFactor M d ε dist₀ :=
    htail_le.trans (mul_le_mul_of_nonneg_left hgeom hC_nonneg)
  linarith

/-- Lower bound `4 ≤ Nat.floor (4 * (1 + (M / (μ_g^(1/d) * ε^(1 - 1/d)))^2 *
growthMinFactor M d ε dist₀))` for `1 ≤ d`, `0 < ε`, and `ε ≤ M * dist₀`. -/
theorem four_le_floor_growth_rhs {M dist₀ ε μ_g d : ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hle : ε ≤ M * dist₀) :
    4 ≤ Nat.floor (4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
      growthMinFactor M d ε dist₀)) := by
  have hmin : 0 ≤ growthMinFactor M d ε dist₀ := growthMinFactor_nonneg hd hε hle
  have hterm : 0 ≤ (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
      growthMinFactor M d ε dist₀ :=
    mul_nonneg (sq_nonneg _) hmin
  refine Nat.le_floor ?_
  have hle4 : (4 : ℝ) ≤ 4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
      growthMinFactor M d ε dist₀) := by
    linarith
  exact_mod_cast hle4

/-- Floored dyadic stage-sum inequality for `alignedDyadicLevel`: the sum of
`Nat.floor ((M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2)` over
`i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε)` (cast to `ℝ` and as a natural number bounded by
`Nat.floor` of the right-hand side) satisfies the same bound as `aligned_dyadic_stage_sum_le`. -/
theorem aligned_dyadic_floor_stage_sum_le {M dist₀ ε μ_g d : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hlt : ε < M * dist₀) (hμ : 0 < μ_g) (hd : 1 ≤ d)
    (distSeq : ℕ → ℝ) (h0 : distSeq 0 = dist₀)
    (hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
      0 ≤ distSeq (i - 1) ∧
        distSeq (i - 1) ≤ (alignedDyadicLevel M dist₀ ε (i - 1) / μ_g) ^ (1 / d)) :
    ((∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
        Nat.floor ((M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2) : ℕ) : ℝ) ≤
      4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        growthMinFactor M d ε dist₀) := by
  have hsum := aligned_dyadic_stage_sum_le hM hε hlt hμ hd distSeq h0 hseq
  have hfloor : ((∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
      Nat.floor ((M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
        (M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2 := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ ↦ Nat.floor_le (sq_nonneg _)
  exact hfloor.trans hsum

/-- Natural-number `Nat.floor` form of `aligned_dyadic_floor_stage_sum_le`. -/
theorem aligned_dyadic_floor_stage_sum_le_floor {M dist₀ ε μ_g d : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hlt : ε < M * dist₀) (hμ : 0 < μ_g) (hd : 1 ≤ d)
    (distSeq : ℕ → ℝ) (h0 : distSeq 0 = dist₀)
    (hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
      0 ≤ distSeq (i - 1) ∧
        distSeq (i - 1) ≤ (alignedDyadicLevel M dist₀ ε (i - 1) / μ_g) ^ (1 / d)) :
    ∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
        Nat.floor ((M * distSeq (i - 1) / alignedDyadicLevel M dist₀ ε i) ^ 2) ≤
      Nat.floor (4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        growthMinFactor M d ε dist₀)) :=
  Nat.le_floor (aligned_dyadic_floor_stage_sum_le hM hε hlt hμ hd distSeq h0 hseq)

/-- Sharp logarithmic-vs-geometric factor for the unaligned forward schedule `dyadicLevel`,
replacing `1 / (4^(1 - 1/d) - 1)` by `4^(1 - 1/d) / (4^(1 - 1/d) - 1)` when `d ≠ 1`. -/
def dyadicForwardMinFactor (M d ε dist₀ : ℝ) : ℝ :=
  if d = 1 then Real.logb 2 (M * dist₀ / ε)
  else min ((4 : ℝ) ^ (1 - 1 / d) / ((4 : ℝ) ^ (1 - 1 / d) - 1))
    (Real.logb 2 (M * dist₀ / ε))

/-- Defining formula for `dyadicForwardMinFactor`. -/
theorem dyadicForwardMinFactor_def (M d ε dist₀ : ℝ) :
    dyadicForwardMinFactor M d ε dist₀ =
      if d = 1 then Real.logb 2 (M * dist₀ / ε)
      else min ((4 : ℝ) ^ (1 - 1 / d) / ((4 : ℝ) ^ (1 - 1 / d) - 1))
        (Real.logb 2 (M * dist₀ / ε)) := rfl

private lemma geom_Ico_zero_le_dyadicForwardMinFactor {M d ε dist₀ : ℝ} (hd : 1 ≤ d)
    (hε : 0 < ε) (hlt : ε < M * dist₀) :
    ∑ j ∈ Finset.range (dyadicNumStages M dist₀ ε - 1),
        (1 / (4 : ℝ) ^ (1 - 1 / d)) ^ j ≤
      dyadicForwardMinFactor M d ε dist₀ := by
  set I : ℕ := dyadicNumStages M dist₀ ε
  have hlog_pos : 0 < Real.logb 2 (M * dist₀ / ε) :=
    Real.logb_pos one_lt_two ((one_lt_div hε).2 hlt)
  have hI_pos : 1 ≤ I := Nat.succ_le_of_lt (Nat.ceil_pos.2 hlog_pos)
  have hI_lt : ((I - 1 : ℕ) : ℝ) < Real.logb 2 (M * dist₀ / ε) := by
    have hceil_lt : (I : ℝ) < Real.logb 2 (M * dist₀ / ε) + 1 :=
      Nat.ceil_lt_add_one hlog_pos.le
    rw [Nat.cast_sub hI_pos, Nat.cast_one]
    linarith
  rw [dyadicForwardMinFactor_def]
  split_ifs with hd1
  · subst hd1
    simp only [div_one, sub_self, Real.rpow_zero, one_pow, sum_const,
      card_range, nsmul_eq_mul, mul_one]
    exact hI_lt.le
  · have hd_gt : 1 < d := lt_of_le_of_ne hd (Ne.symm hd1)
    have hd_pos : 0 < d := by linarith
    have hexp : 0 < 1 - 1 / d := sub_pos.2 ((div_lt_one hd_pos).2 hd_gt)
    have hpow4 : 1 < (4 : ℝ) ^ (1 - 1 / d) := Real.one_lt_rpow (by norm_num) hexp
    set r : ℝ := 1 / (4 : ℝ) ^ (1 - 1 / d)
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := (div_lt_one (by positivity)).2 hpow4
    have hbound_log : ∑ j ∈ Finset.range (I - 1), r ^ j ≤ Real.logb 2 (M * dist₀ / ε) := by
      have hterm_le : ∀ j ∈ Finset.range (I - 1), r ^ j ≤ (1 : ℝ) := fun j _ ↦
        pow_le_one₀ hr_pos.le hr_lt.le
      calc ∑ j ∈ Finset.range (I - 1), r ^ j
          ≤ ∑ _j ∈ Finset.range (I - 1), (1 : ℝ) := Finset.sum_le_sum hterm_le
        _ = ((I - 1 : ℕ) : ℝ) := by simp
        _ ≤ Real.logb 2 (M * dist₀ / ε) := hI_lt.le
    have hbound_geom : ∑ j ∈ Finset.range (I - 1), r ^ j ≤
        (4 : ℝ) ^ (1 - 1 / d) / ((4 : ℝ) ^ (1 - 1 / d) - 1) := by
      rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have h1mr_pos : 0 < 1 - r := sub_pos.2 hr_lt
      have hdiv_le : (1 - r ^ (I - 1)) / (1 - r) ≤ 1 / (1 - r) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le _)) h1mr_pos.le
      have hr_eq : 1 / (1 - r) = (4 : ℝ) ^ (1 - 1 / d) / ((4 : ℝ) ^ (1 - 1 / d) - 1) := by
        have h4_ne : (4 : ℝ) ^ (1 - 1 / d) ≠ 0 := by positivity
        have h4_sub_ne : (4 : ℝ) ^ (1 - 1 / d) - 1 ≠ 0 := (sub_pos.2 hpow4).ne'
        dsimp [r]
        field_simp
      exact hdiv_le.trans_eq hr_eq
    exact le_min hbound_geom hbound_log

private lemma forward_stage_term_sq_le {M dist₀ ε μ_g d : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hlt : ε < M * dist₀) (hμ : 0 < μ_g) (hd : 1 ≤ d) {i : ℕ} (hi2 : 2 ≤ i)
    (hiI : i ≤ dyadicNumStages M dist₀ ε)
    {dist_prev : ℝ} (hd0 : 0 ≤ dist_prev)
    (hdle : dist_prev ≤ (dyadicLevel M dist₀ (i - 1) / μ_g) ^ (1 / d)) :
    (M * dist_prev / dyadicLevel M dist₀ i) ^ 2 ≤
      4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        (1 / (4 : ℝ) ^ (1 - 1 / d)) ^ (dyadicNumStages M dist₀ ε - i) := by
  set I : ℕ := dyadicNumStages M dist₀ ε
  set e : ℕ → ℝ := dyadicLevel M dist₀
  have hMdist : 0 < M * dist₀ := hε.trans hlt
  have hdist_pos : 0 < dist₀ := pos_of_mul_pos_right hMdist hM.le
  have he_prev_pos : 0 < e (i - 1) := dyadicLevel_pos hM hdist_pos (i - 1)
  have he_cur_pos : 0 < e i := dyadicLevel_pos hM hdist_pos i
  have he_cur_eq : e i = (1 / 2 : ℝ) * e (i - 1) := by
    simpa [e, Nat.sub_add_cancel (by omega : 1 ≤ i)] using dyadicLevel_succ M dist₀ (i - 1)
  have hquot_nonneg : 0 ≤ M * dist_prev / e i :=
    div_nonneg (mul_nonneg hM.le hd0) he_cur_pos.le
  have hquot_le1 : M * dist_prev / e i ≤
      M * (e (i - 1) / μ_g) ^ (1 / d) / ((1 / 2 : ℝ) * e (i - 1)) := by
    rw [he_cur_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdle hM.le)
      (mul_nonneg (by norm_num) he_prev_pos.le)
  have hquot_eq1 : M * (e (i - 1) / μ_g) ^ (1 / d) / ((1 / 2 : ℝ) * e (i - 1)) =
      2 * M / (μ_g ^ (1 / d) * e (i - 1) ^ (1 - 1 / d)) :=
    stage_quot_eq he_prev_pos hμ
  have he_prev_eq : e (i - 1) = (2 : ℝ) ^ (I - i) * e (I - 1) := by
    dsimp [e]
    rw [dyadicLevel_def, dyadicLevel_def,
      show I - 1 = (i - 1) + (I - i) by omega, pow_add]
    have h2half : (2 : ℝ) ^ (I - i) * (1 / 2 : ℝ) ^ (I - i) = 1 := by
      rw [← mul_pow]
      norm_num
    calc (1 / 2 : ℝ) ^ (i - 1) * (M * dist₀)
        = ((2 : ℝ) ^ (I - i) * (1 / 2 : ℝ) ^ (I - i)) *
            ((1 / 2 : ℝ) ^ (i - 1) * (M * dist₀)) := by
          rw [h2half, one_mul]
      _ = (2 : ℝ) ^ (I - i) *
            ((1 / 2 : ℝ) ^ (i - 1) * (1 / 2 : ℝ) ^ (I - i) * (M * dist₀)) := by
          ring
  have he_penult_gt : ε < e (I - 1) := lt_dyadicLevel_dyadicNumStages_sub_one hM hε hlt
  have he_prev_ge : (2 : ℝ) ^ (I - i) * ε ≤ e (i - 1) := by
    rw [he_prev_eq]
    exact mul_le_mul_of_nonneg_left he_penult_gt.le (by positivity)
  have hexp_nonneg : 0 ≤ 1 - 1 / d :=
    sub_nonneg.2 (div_le_self zero_le_one hd)
  have hrpow_le : ((2 : ℝ) ^ (I - i) * ε) ^ (1 - 1 / d) ≤ e (i - 1) ^ (1 - 1 / d) :=
    Real.rpow_le_rpow (by positivity) he_prev_ge hexp_nonneg
  set a : ℝ := (2 : ℝ) ^ (1 - 1 / d)
  have ha_pos : 0 < a := by positivity
  have hrpow_eq : ((2 : ℝ) ^ (I - i) * ε) ^ (1 - 1 / d) =
      a ^ (I - i) * ε ^ (1 - 1 / d) :=
    two_pow_mul_rpow (I - i) hε.le (1 - 1 / d)
  have hdenom_le : μ_g ^ (1 / d) * (a ^ (I - i) * ε ^ (1 - 1 / d)) ≤
      μ_g ^ (1 / d) * e (i - 1) ^ (1 - 1 / d) :=
    mul_le_mul_of_nonneg_left (hrpow_eq ▸ hrpow_le) (by positivity)
  have hquot_le2 : 2 * M / (μ_g ^ (1 / d) * e (i - 1) ^ (1 - 1 / d)) ≤
      2 * M / (μ_g ^ (1 / d) * (a ^ (I - i) * ε ^ (1 - 1 / d))) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_le
  have hquot_eq2 : 2 * M / (μ_g ^ (1 / d) * (a ^ (I - i) * ε ^ (1 - 1 / d))) =
      2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i) := by
    have h1 : μ_g ^ (1 / d) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    have h2 : ε ^ (1 - 1 / d) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have h3 : a ^ (I - i) ≠ 0 := (pow_pos ha_pos _).ne'
    field_simp
    rw [one_div, inv_pow, mul_inv_cancel₀ h3]
  have hquot_le : M * dist_prev / e i ≤
      2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i) :=
    (hquot_le1.trans_eq hquot_eq1).trans (hquot_le2.trans_eq hquot_eq2)
  have hsq_le : (M * dist_prev / e i) ^ 2 ≤
      (2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i)) ^ 2 :=
    pow_le_pow_left₀ hquot_nonneg hquot_le 2
  have hsq_eq : (2 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) * (1 / a) ^ (I - i)) ^ 2 =
      4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        (1 / (4 : ℝ) ^ (1 - 1 / d)) ^ (I - i) := by
    rw [scaled_inv_pow_sq, two_rpow_sq_eq_four_rpow d]
  exact hsq_le.trans_eq hsq_eq

/-- Sharp dyadic stage-sum inequality for the unaligned forward schedule `dyadicLevel`. -/
theorem dyadic_stage_sum_le_forward {M dist₀ ε μ_g d : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hlt : ε < M * dist₀) (hμ : 0 < μ_g) (hd : 1 ≤ d)
    (distSeq : ℕ → ℝ) (h0 : distSeq 0 = dist₀)
    (hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
      0 ≤ distSeq (i - 1) ∧
        distSeq (i - 1) ≤ (dyadicLevel M dist₀ (i - 1) / μ_g) ^ (1 / d)) :
    ∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
        (M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2 ≤
      4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        dyadicForwardMinFactor M d ε dist₀) := by
  set I : ℕ := dyadicNumStages M dist₀ ε
  have hI_pos : 1 ≤ I := dyadicNumStages_pos hM hε hlt
  have hIcc_split : Finset.Icc 1 I = insert 1 (Finset.Icc 2 I) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 I := by simp
  rw [hIcc_split, Finset.sum_insert h1_not_mem]
  have hfirst_eq : (M * distSeq (1 - 1) / dyadicLevel M dist₀ 1) ^ 2 = 4 := by
    simp only [Nat.sub_self, h0, dyadicLevel_def, pow_one]
    have hMdist : M * dist₀ ≠ 0 := (hε.trans hlt).ne'
    have hM_ne : M ≠ 0 := hM.ne'
    have hdist0_ne : dist₀ ≠ 0 := right_ne_zero_of_mul hMdist
    have hdiv : M * dist₀ / ((1 / 2 : ℝ) * (M * dist₀)) = 2 := by field_simp
    rw [hdiv]
    norm_num
  set C : ℝ := 4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2
  set r : ℝ := 1 / (4 : ℝ) ^ (1 - 1 / d)
  have hC_nonneg : 0 ≤ C := by positivity
  have htail_le : ∑ i ∈ Finset.Icc 2 I,
      (M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2 ≤
      C * ∑ j ∈ Finset.range (I - 1), r ^ j := by
    have hterm : ∀ i ∈ Finset.Icc 2 I,
        (M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2 ≤ C * r ^ (I - i) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact forward_stage_term_sq_le hM hε hlt hμ hd hi.1 hi.2
        (hseq i hi.1 hi.2).1 (hseq i hi.1 hi.2).2
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij' (fun i ↦ I - i) (fun j ↦ I - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.2 (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      omega
    · intro _ _
      rfl
  have hgeom : ∑ j ∈ Finset.range (I - 1), r ^ j ≤ dyadicForwardMinFactor M d ε dist₀ :=
    geom_Ico_zero_le_dyadicForwardMinFactor hd hε hlt
  have htail_bound : ∑ i ∈ Finset.Icc 2 I,
      (M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2 ≤
      4 * (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        dyadicForwardMinFactor M d ε dist₀ :=
    htail_le.trans (mul_le_mul_of_nonneg_left hgeom hC_nonneg)
  linarith

/-- Floored dyadic stage-sum inequality for the unaligned forward schedule `dyadicLevel`. -/
theorem dyadic_floor_stage_sum_le_forward {M dist₀ ε μ_g d : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hlt : ε < M * dist₀) (hμ : 0 < μ_g) (hd : 1 ≤ d)
    (distSeq : ℕ → ℝ) (h0 : distSeq 0 = dist₀)
    (hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
      0 ≤ distSeq (i - 1) ∧
        distSeq (i - 1) ≤ (dyadicLevel M dist₀ (i - 1) / μ_g) ^ (1 / d)) :
    ((∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
        Nat.floor ((M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2) : ℕ) : ℝ) ≤
      4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        dyadicForwardMinFactor M d ε dist₀) := by
  have hsum := dyadic_stage_sum_le_forward hM hε hlt hμ hd distSeq h0 hseq
  have hfloor : ((∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
      Nat.floor ((M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
        (M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2 := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ ↦ Nat.floor_le (sq_nonneg _)
  exact hfloor.trans hsum

private lemma four_rpow_half_eq_two : (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) = 2 := by
  rw [show (1 - 1 / (2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul zero_le_two]
  norm_num

private lemma counterexample_term_sq (dist₀ μ_g : ℝ) (hdist : 0 < dist₀) (hμ : 0 < μ_g) (i : ℕ) :
    (1 * (dyadicLevel 1 dist₀ (i - 1) / μ_g) ^ (1 / (2 : ℝ)) / dyadicLevel 1 dist₀ i) ^ 2 =
      (dyadicLevel 1 dist₀ (i - 1) / μ_g) / (dyadicLevel 1 dist₀ i) ^ 2 := by
  have hnonneg : 0 ≤ dyadicLevel 1 dist₀ (i - 1) / μ_g :=
    div_nonneg (dyadicLevel_pos zero_lt_one hdist (i - 1)).le hμ.le
  rw [one_mul, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

private lemma counterexample_floor_term (distSeq : ℕ → ℝ) (i : ℕ)
    (hdef : distSeq (i - 1) = (dyadicLevel 1 9 (i - 1) / (1 / 10)) ^ (1 / (2 : ℝ)))
    (n : ℕ) (hlo : (n : ℝ) ≤ (dyadicLevel 1 9 (i - 1) / (1 / 10)) / (dyadicLevel 1 9 i) ^ 2)
    (hhi : (dyadicLevel 1 9 (i - 1) / (1 / 10)) / (dyadicLevel 1 9 i) ^ 2 < (n : ℝ) + 1) :
    Nat.floor ((1 * distSeq (i - 1) / dyadicLevel 1 9 i) ^ 2) = n := by
  rw [hdef, counterexample_term_sq 9 (1 / 10) (by norm_num) (by norm_num) i]
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hlo)).2 ⟨hlo, hhi⟩

/-- Counterexample showing that replacing `alignedDyadicLevel` with the unaligned schedule
`dyadicLevel` in `aligned_dyadic_stage_sum_le` fails for `(M, dist₀, ε, μ_g, d) = (1, 5, 1, 1, 2)`
(where `dyadicNumStages 1 5 1 = 3`, the left-hand side equals `44 / 5`, and the right-hand side
equals `8`). -/
theorem not_dyadic_stage_sum_le :
    ¬ (∀ (M dist₀ ε μ_g d : ℝ), 0 < M → 0 < ε → ε < M * dist₀ → 0 < μ_g → 1 ≤ d →
      ∀ distSeq : ℕ → ℝ, distSeq 0 = dist₀ →
        (∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
          0 ≤ distSeq (i - 1) ∧
            distSeq (i - 1) ≤ (dyadicLevel M dist₀ (i - 1) / μ_g) ^ (1 / d)) →
        ∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
            (M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2 ≤
          4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
            growthMinFactor M d ε dist₀)) := by
  intro h
  have hlog_gt : 2 < Real.logb 2 (1 * 5 / 1) := by
    rw [show (1 * 5 / 1 : ℝ) = 5 by norm_num,
      Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
    norm_num
  have hlog_lt : Real.logb 2 (1 * 5 / 1) < 3 := by
    rw [show (1 * 5 / 1 : ℝ) = 5 by norm_num,
      Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  have hI : dyadicNumStages 1 5 1 = 3 := by
    rw [dyadicNumStages_def, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by exact_mod_cast hlog_gt, by exact_mod_cast hlog_lt.le⟩
  let distSeq : ℕ → ℝ := fun k ↦
    if k = 0 then 5 else (dyadicLevel 1 5 k / 1) ^ (1 / (2 : ℝ))
  have h0 : distSeq 0 = 5 := rfl
  have hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages 1 5 1 →
      0 ≤ distSeq (i - 1) ∧
        distSeq (i - 1) ≤ (dyadicLevel 1 5 (i - 1) / 1) ^ (1 / (2 : ℝ)) := by
    intro i hi2 _
    have hne : i - 1 ≠ 0 := by omega
    simp only [distSeq, ite_eq_right hne]
    exact ⟨Real.rpow_nonneg
      (div_nonneg (dyadicLevel_pos zero_lt_one (by norm_num) (i - 1)).le zero_le_one) _, le_rfl⟩
  have hbound := h 1 5 1 1 2 zero_lt_one zero_lt_one (by norm_num) zero_lt_one (by norm_num)
    distSeq h0 hseq
  have hrhs : 4 * (1 + (1 / ((1 : ℝ) ^ (1 / (2 : ℝ)) * (1 : ℝ) ^ (1 - 1 / (2 : ℝ)))) ^ 2 *
      growthMinFactor 1 2 1 5) = 8 := by
    rw [growthMinFactor_def, ite_eq_right (by norm_num), four_rpow_half_eq_two]
    have hmin : min (1 / ((2 : ℝ) - 1)) (Real.logb 2 (1 * 5 / 1)) = 1 := by
      norm_num
      linarith
    rw [hmin]
    norm_num
  have hlhs : ∑ i ∈ Finset.Icc 1 (dyadicNumStages 1 5 1),
      (1 * distSeq (i - 1) / dyadicLevel 1 5 i) ^ 2 = 44 / 5 := by
    rw [hI, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ht1 : (1 * distSeq (1 - 1) / dyadicLevel 1 5 1) ^ 2 = 4 := by
      simp [distSeq, dyadicLevel_def]
      norm_num
    have ht2 : (1 * distSeq (2 - 1) / dyadicLevel 1 5 2) ^ 2 = 8 / 5 := by
      simp only [distSeq, ite_eq_right (by omega : 2 - 1 ≠ 0)]
      rw [counterexample_term_sq 5 1 (by norm_num) zero_lt_one 2]
      simp [dyadicLevel_def]
      norm_num
    have ht3 : (1 * distSeq (3 - 1) / dyadicLevel 1 5 3) ^ 2 = 16 / 5 := by
      simp only [distSeq, ite_eq_right (by omega : 3 - 1 ≠ 0)]
      rw [counterexample_term_sq 5 1 (by norm_num) zero_lt_one 3]
      simp [dyadicLevel_def]
      norm_num
    rw [ht1, ht2, ht3]
    norm_num
  rw [hlhs, hrhs] at hbound
  norm_num at hbound

/-- Counterexample showing that replacing `alignedDyadicLevel` with the unaligned schedule
`dyadicLevel` in `aligned_dyadic_floor_stage_sum_le` fails for
`(M, dist₀, ε, μ_g, d) = (1, 9, 1, 1 / 10, 2)` (where `dyadicNumStages 1 9 1 = 4`, the floored
sum equals `64`, and the right-hand side equals `44`). -/
theorem not_dyadic_floor_stage_sum_le :
    ¬ (∀ (M dist₀ ε μ_g d : ℝ), 0 < M → 0 < ε → ε < M * dist₀ → 0 < μ_g → 1 ≤ d →
      ∀ distSeq : ℕ → ℝ, distSeq 0 = dist₀ →
        (∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
          0 ≤ distSeq (i - 1) ∧
            distSeq (i - 1) ≤ (dyadicLevel M dist₀ (i - 1) / μ_g) ^ (1 / d)) →
        ((∑ i ∈ Finset.Icc 1 (dyadicNumStages M dist₀ ε),
            Nat.floor ((M * distSeq (i - 1) / dyadicLevel M dist₀ i) ^ 2) : ℕ) : ℝ) ≤
          4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
            growthMinFactor M d ε dist₀)) := by
  intro h
  have hlog_gt : 3 < Real.logb 2 (1 * 9 / 1) := by
    rw [show (1 * 9 / 1 : ℝ) = 9 by norm_num,
      Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
    norm_num
  have hlog_lt : Real.logb 2 (1 * 9 / 1) < 4 := by
    rw [show (1 * 9 / 1 : ℝ) = 9 by norm_num,
      Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  have hI : dyadicNumStages 1 9 1 = 4 := by
    rw [dyadicNumStages_def, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by exact_mod_cast hlog_gt, by exact_mod_cast hlog_lt.le⟩
  let distSeq : ℕ → ℝ := fun k ↦
    if k = 0 then 9 else (dyadicLevel 1 9 k / (1 / 10)) ^ (1 / (2 : ℝ))
  have h0 : distSeq 0 = 9 := rfl
  have hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages 1 9 1 →
      0 ≤ distSeq (i - 1) ∧
        distSeq (i - 1) ≤ (dyadicLevel 1 9 (i - 1) / (1 / 10)) ^ (1 / (2 : ℝ)) := by
    intro i hi2 _
    have hne : i - 1 ≠ 0 := by omega
    simp only [distSeq, ite_eq_right hne]
    exact ⟨Real.rpow_nonneg
      (div_nonneg (dyadicLevel_pos zero_lt_one (by norm_num) (i - 1)).le (by norm_num)) _, le_rfl⟩
  have hbound := h 1 9 1 (1 / 10) 2 zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) distSeq h0 hseq
  have hrhs : 4 * (1 + (1 / ((1 / 10 : ℝ) ^ (1 / (2 : ℝ)) *
      (1 : ℝ) ^ (1 - 1 / (2 : ℝ)))) ^ 2 * growthMinFactor 1 2 1 9) = 44 := by
    rw [growthMinFactor_def, ite_eq_right (by norm_num), four_rpow_half_eq_two]
    have hmin : min (1 / ((2 : ℝ) - 1)) (Real.logb 2 (1 * 9 / 1)) = 1 := by
      norm_num
      linarith
    rw [hmin]
    simp only [Real.one_rpow, mul_one, one_div, inv_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlhs : ∑ i ∈ Finset.Icc 1 (dyadicNumStages 1 9 1),
      Nat.floor ((1 * distSeq (i - 1) / dyadicLevel 1 9 i) ^ 2) = 64 := by
    rw [hI, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hf1 : Nat.floor ((1 * distSeq (1 - 1) / dyadicLevel 1 9 1) ^ 2) = 4 := by
      have heq : (1 * distSeq (1 - 1) / dyadicLevel 1 9 1) ^ 2 = (4 : ℝ) := by
        simp [distSeq, dyadicLevel_def]
        norm_num
      rw [heq]
      norm_num
    have hf2 : Nat.floor ((1 * distSeq (2 - 1) / dyadicLevel 1 9 2) ^ 2) = 8 :=
      counterexample_floor_term distSeq 2
        (ite_eq_right (by omega : 2 - 1 ≠ 0)) 8
        (by simp [dyadicLevel_def]; norm_num) (by simp [dyadicLevel_def]; norm_num)
    have hf3 : Nat.floor ((1 * distSeq (3 - 1) / dyadicLevel 1 9 3) ^ 2) = 17 :=
      counterexample_floor_term distSeq 3
        (ite_eq_right (by omega : 3 - 1 ≠ 0)) 17
        (by simp [dyadicLevel_def]; norm_num) (by simp [dyadicLevel_def]; norm_num)
    have hf4 : Nat.floor ((1 * distSeq (4 - 1) / dyadicLevel 1 9 4) ^ 2) = 35 :=
      counterexample_floor_term distSeq 4
        (ite_eq_right (by omega : 4 - 1 ≠ 0)) 35
        (by simp [dyadicLevel_def]; norm_num) (by simp [dyadicLevel_def]; norm_num)
    rw [hf1, hf2, hf3, hf4]
    decide
  rw [hlhs, hrhs] at hbound
  norm_num at hbound

end StageSums

end Papers.arxiv_2108_12029
