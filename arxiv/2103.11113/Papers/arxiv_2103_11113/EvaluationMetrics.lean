module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok Pui Choi, Enzio Hai Hong Kam,
Tze Leung Lai, Xin T. Tong, and Weng Kee Wong, "Exploration Enhancement of Nature-Inspired
Swarm-based Optimization Algorithms", arXiv:2103.11113 (v1), https://arxiv.org/abs/2103.11113.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Benchmark Evaluation Metrics and Heavy-Tailed Perturbation Laws

This module formalizes the empirical performance-comparison metrics and the variance-matched
heavy-tailed Student-$t$ perturbation distributions from Sections V-B and V-C of Choi, Kam, Lai,
Tong, and Wong, *Exploration Enhancement of Nature-Inspired Swarm-based Optimization Algorithms*
(arXiv:2103.11113v1).

## Main declarations

- `Papers.arxiv_2103_11113.winningProportion`,
  `Papers.arxiv_2103_11113.winningProportion_nonneg`,
  `Papers.arxiv_2103_11113.winningProportion_le_one`,
  `Papers.arxiv_2103_11113.winningProportion_add_le_one`,
  `Papers.arxiv_2103_11113.winningProportion_add_symm_eq_one`: empirical winning proportion across
  `R`
  runs and a finite test-function family `F`, its `[0, 1]` bounds, subadditivity under ties,
  exact complementarity `P_{A ≻ B} + P_{B ≻ A} = 1` in the tie-free regime, and invariance under
  strictly increasing affine rescalings.
- `Papers.arxiv_2103_11113.pooledMin`, `Papers.arxiv_2103_11113.pooledMax`,
  `Papers.arxiv_2103_11113.pooledRange`,
  `Papers.arxiv_2103_11113.relativeError`, `Papers.arxiv_2103_11113.overshoot`: pooled `2R`-run
  minimum,
  maximum, and range, single-function relative error, and family-averaged overshoot, together with
  their `[0, 1]` bounds when `pooledMin < pooledMax` and invariance under positive scale and
  positive affine transformations `x ↦ c * x + b` (`0 < c`).
- `Papers.arxiv_2103_11113.studentTScale`, `Papers.arxiv_2103_11113.scaledStudentT1D`,
  `Papers.arxiv_2103_11113.scaledStudentTMeasure`,
  `Papers.arxiv_2103_11113.integral_id_scaledStudentT1D`,
  `Papers.arxiv_2103_11113.variance_id_scaledStudentT1D`,
  `Papers.arxiv_2103_11113.sqrt_variance_id_scaledStudentT1D`: variance-matched univariate and
  `d`-dimensional scaled Student-$t$ laws with scale factor `σ * √((df - 2) / df)`, mean `0`,
  and variance `σ ^ 2` (standard deviation `σ`) for `2 < df`, specialized to the benchmark grid
  `σ = 0.01` and `m ∈ {5, 10, 30, 60}`.
- `Papers.arxiv_2103_11113.scaledStudentTPDFReal`,
  `Papers.arxiv_2103_11113.scaledStudentTMeasure_eq_withDensity`,
  `Papers.arxiv_2103_11113.exists_pos_lt_scaledStudentTPDFReal_sub`: joint real Lebesgue density
  of the
  isotropic scaled Student-$t$ perturbation on `EuclideanSpace ℝ (Fin d)` and uniform positive
  lower density bound `α < p(y - x)` over every compact domain `D`, verifying the perturbation
  density condition required for global exploration.

## Source correspondence

- Section V-B(a) (`TCYB-mA-arxiv.tex`, lines 1064–1070): empirical winning proportion
  `winningProportion` and complementarity `winningProportion_add_symm_eq_one`.
- Section V-B(b) (`TCYB-mA-arxiv.tex`, lines 1083–1091): pooled extrema `pooledMin`, `pooledMax`,
  range `pooledRange`, relative error `relativeError`, class overshoot `overshoot`, `[0, 1]`
  bounds, and positive scale/affine invariance `relativeError_const_mul`, `relativeError_affine`,
  `overshoot_const_mul`, `overshoot_affine`.
- Section V-C(ii) (`TCYB-mA-arxiv.tex`, lines 1114–1116) and perturbation support condition
  `` (`TCYB-mA-arxiv.tex`, lines 682–685): scaled Student-$t$ perturbation
  `studentTScale`, `scaledStudentT1D`, `scaledStudentTMeasure`, variance calibration
  `variance_id_scaledStudentT1D` / `variance_id_scaledStudentT1D_paper`, joint density
  `scaledStudentTPDFReal`, `scaledStudentTMeasure_eq_withDensity`, and compact lower bound
  `exists_pos_lt_scaledStudentTPDFReal_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2103_11113

/-! ### Section V-B(a): Empirical winning proportion -/

section WinningProportion

variable {α : Type*} {R : ℕ}

/-- Empirical winning proportion of algorithm `B` (`valB`) over algorithm `A` (`valA`) across `R`
runs and a finite test-function family `F`, averaging the strict-outperformance indicator
`1` when `valB r f < valA r f` and `0` otherwise. -/
def winningProportion (F : Finset α) (valB valA : Fin R → α → ℝ) : ℝ :=
  ((R : ℝ) * (F.card : ℝ))⁻¹ *
    ∑ f ∈ F, ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0

theorem winningProportion_def (F : Finset α) (valB valA : Fin R → α → ℝ) :
    winningProportion F valB valA =
      ((R : ℝ) * (F.card : ℝ))⁻¹ *
        ∑ f ∈ F, ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem winningProportion_empty (valB valA : Fin R → α → ℝ) :
    winningProportion (∅ : Finset α) valB valA = 0 := by
  simp [winningProportion]

@[simp, grind =]
theorem winningProportion_self (F : Finset α) (valA : Fin R → α → ℝ) :
    winningProportion F valA valA = 0 := by
  simp [winningProportion]

@[simp, grind =]
theorem winningProportion_singleton (f : α) (valB valA : Fin R → α → ℝ) :
    winningProportion {f} valB valA =
      (R : ℝ)⁻¹ * ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0 := by
  simp [winningProportion]

/-- The winning proportion across `F` is the uniform average over `f ∈ F` of the single-function
winning proportions across the `R` runs. -/
theorem winningProportion_eq_average_singleton (F : Finset α) (valB valA : Fin R → α → ℝ) :
    winningProportion F valB valA =
      (F.card : ℝ)⁻¹ * ∑ f ∈ F, winningProportion {f} valB valA := by
  simp only [winningProportion_singleton, ← Finset.mul_sum]
  rw [winningProportion_def, mul_inv, mul_comm (R : ℝ)⁻¹, mul_assoc]

/-- The empirical winning proportion is always nonnegative. -/
theorem winningProportion_nonneg (F : Finset α) (valB valA : Fin R → α → ℝ) :
    0 ≤ winningProportion F valB valA := by
  rw [winningProportion_def]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun f _ ↦ ?_)
  exact Finset.sum_nonneg fun r _ ↦ by split_ifs <;> norm_num

/-- The empirical winning proportion never exceeds `1`. -/
theorem winningProportion_le_one (F : Finset α) (valB valA : Fin R → α → ℝ) :
    winningProportion F valB valA ≤ 1 := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp [winningProportion]
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hsum :
      (∑ f ∈ F, ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0) ≤
        (R : ℝ) * (F.card : ℝ) := by
    calc
      (∑ f ∈ F, ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0)
        ≤ ∑ _f ∈ F, ∑ _r : Fin R, (1 : ℝ) := by
          refine Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
          split_ifs <;> norm_num
      _ = (R : ℝ) * (F.card : ℝ) := by
          simp [mul_comm]
  rw [winningProportion_def]
  calc
    (((R : ℝ) * (F.card : ℝ))⁻¹ *
        ∑ f ∈ F, ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0)
      ≤ ((R : ℝ) * (F.card : ℝ))⁻¹ * ((R : ℝ) * (F.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (mul_pos hR_pos hF_pos).le)
    _ = 1 := inv_mul_cancel₀ (mul_pos hR_pos hF_pos).ne'

/-- The empirical winning proportion lies in the unit interval `[0, 1]`. -/
theorem winningProportion_mem_Icc (F : Finset α) (valB valA : Fin R → α → ℝ) :
    winningProportion F valB valA ∈ Set.Icc 0 1 :=
  ⟨winningProportion_nonneg F valB valA, winningProportion_le_one F valB valA⟩

/-- The sum of the two complementary empirical winning proportions is at most `1`, with slack
accounting for any tied runs or degenerate empty benchmarks. -/
theorem winningProportion_add_le_one (F : Finset α) (valA valB : Fin R → α → ℝ) :
    winningProportion F valA valB + winningProportion F valB valA ≤ 1 := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp [winningProportion]
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hterm : ∀ f r,
      (if valA r f < valB r f then (1 : ℝ) else 0) +
        (if valB r f < valA r f then (1 : ℝ) else 0) ≤ 1 := by
    intro f r
    by_cases h1 : valA r f < valB r f
    · have h2 : ¬ valB r f < valA r f := lt_asymm h1
      simp [h1, h2]
    · by_cases h2 : valB r f < valA r f <;> simp [h1, h2]
  rw [winningProportion_def, winningProportion_def, ← mul_add]
  have hsum :
      (∑ f ∈ F, ∑ r : Fin R, if valA r f < valB r f then (1 : ℝ) else 0) +
        (∑ f ∈ F, ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0) ≤
          (R : ℝ) * (F.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ f ∈ F,
          ((∑ r : Fin R, if valA r f < valB r f then (1 : ℝ) else 0) +
            ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0))
        = ∑ f ∈ F, ∑ r : Fin R,
            ((if valA r f < valB r f then (1 : ℝ) else 0) +
              if valB r f < valA r f then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun f _ ↦ (Finset.sum_add_distrib).symm
      _ ≤ ∑ _f ∈ F, ∑ _r : Fin R, (1 : ℝ) :=
          Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun r _ ↦ hterm f r
      _ = (R : ℝ) * (F.card : ℝ) := by simp [mul_comm]
  calc
    ((R : ℝ) * (F.card : ℝ))⁻¹ *
        ((∑ f ∈ F, ∑ r : Fin R, if valA r f < valB r f then (1 : ℝ) else 0) +
          ∑ f ∈ F, ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0)
      ≤ ((R : ℝ) * (F.card : ℝ))⁻¹ * ((R : ℝ) * (F.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (mul_pos hR_pos hF_pos).le)
    _ = 1 := inv_mul_cancel₀ (mul_pos hR_pos hF_pos).ne'

/-- When `F` is nonempty, `R` is nonzero, and no run produces an exact tie (`valA r f ≠ valB r f`),
the complementary winning proportions sum to `1`. -/
theorem winningProportion_add_symm_eq_one [NeZero R] {F : Finset α} (hF : F.Nonempty)
    {valA valB : Fin R → α → ℝ} (htie : ∀ f ∈ F, ∀ r : Fin R, valA r f ≠ valB r f) :
    winningProportion F valA valB + winningProportion F valB valA = 1 := by
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne R)
  have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_ne_zero
  have hterm : ∀ f ∈ F, ∀ r : Fin R,
      (if valA r f < valB r f then (1 : ℝ) else 0) +
        (if valB r f < valA r f then (1 : ℝ) else 0) = 1 := by
    intro f hf r
    rcases lt_or_gt_of_ne (htie f hf r) with hlt | hgt
    · have hn : ¬ valB r f < valA r f := lt_asymm hlt
      simp [hlt, hn]
    · have hn : ¬ valA r f < valB r f := lt_asymm hgt
      simp [hgt, hn]
  rw [winningProportion_def, winningProportion_def, ← mul_add, ← Finset.sum_add_distrib]
  have hsum :
      (∑ f ∈ F,
        ((∑ r : Fin R, if valA r f < valB r f then (1 : ℝ) else 0) +
          ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0)) =
        (R : ℝ) * (F.card : ℝ) := by
    calc
      (∑ f ∈ F,
          ((∑ r : Fin R, if valA r f < valB r f then (1 : ℝ) else 0) +
            ∑ r : Fin R, if valB r f < valA r f then (1 : ℝ) else 0))
        = ∑ f ∈ F, ∑ r : Fin R,
            ((if valA r f < valB r f then (1 : ℝ) else 0) +
              if valB r f < valA r f then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun f _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ _f ∈ F, ∑ _r : Fin R, (1 : ℝ) :=
          Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr rfl fun r _ ↦ hterm f hf r
      _ = (R : ℝ) * (F.card : ℝ) := by simp [mul_comm]
  rw [hsum]
  exact inv_mul_cancel₀ (mul_ne_zero hR_ne hF_ne)

/-- Positive affine transformations `x ↦ c * x + b` (`0 < c`) preserve strict inequalities and
therefore leave `winningProportion` unchanged. -/
theorem winningProportion_affine {c : ℝ} (hc : 0 < c) (b : ℝ) (F : Finset α)
    (valB valA : Fin R → α → ℝ) :
    winningProportion F (fun r f ↦ c * valB r f + b) (fun r f ↦ c * valA r f + b) =
      winningProportion F valB valA := by
  simp only [winningProportion_def, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hc]

/-- Positive rescaling `x ↦ c * x` (`0 < c`) leaves `winningProportion` unchanged. -/
theorem winningProportion_const_mul {c : ℝ} (hc : 0 < c) (F : Finset α)
    (valB valA : Fin R → α → ℝ) :
    winningProportion F (fun r f ↦ c * valB r f) (fun r f ↦ c * valA r f) =
      winningProportion F valB valA := by
  simpa using winningProportion_affine hc 0 F valB valA

end WinningProportion

/-! ### Section V-B(b): Pooled extrema, relative error, and class overshoot -/

section RelativeErrorAndOvershoot

variable {α : Type*} {R : ℕ} [NeZero R]

/-- Minimum `m_*` of the `2R` pooled outputs of algorithms `A` (`valA`) and `B` (`valB`) on a
single test function. -/
def pooledMin (valA valB : Fin R → ℝ) : ℝ :=
  min (Finset.univ.inf' Finset.univ_nonempty valA) (Finset.univ.inf' Finset.univ_nonempty valB)

/-- Maximum `m^*` of the `2R` pooled outputs of algorithms `A` (`valA`) and `B` (`valB`) on a
single test function. -/
def pooledMax (valA valB : Fin R → ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty valA) (Finset.univ.sup' Finset.univ_nonempty valB)

/-- Range `m^* - m_*` of the `2R` pooled outputs of algorithms `A` (`valA`) and `B` (`valB`). -/
def pooledRange (valA valB : Fin R → ℝ) : ℝ :=
  pooledMax valA valB - pooledMin valA valB

theorem pooledMin_def (valA valB : Fin R → ℝ) :
    pooledMin valA valB =
      min (Finset.univ.inf' Finset.univ_nonempty valA)
        (Finset.univ.inf' Finset.univ_nonempty valB) := by
  rfl

theorem pooledMax_def (valA valB : Fin R → ℝ) :
    pooledMax valA valB =
      max (Finset.univ.sup' Finset.univ_nonempty valA)
        (Finset.univ.sup' Finset.univ_nonempty valB) := by
  rfl

theorem pooledRange_def (valA valB : Fin R → ℝ) :
    pooledRange valA valB = pooledMax valA valB - pooledMin valA valB := by
  rfl

/-- `pooledMin` is symmetric in the two algorithms' run vectors. -/
theorem pooledMin_comm (valA valB : Fin R → ℝ) :
    pooledMin valA valB = pooledMin valB valA :=
  min_comm _ _

/-- `pooledMax` is symmetric in the two algorithms' run vectors. -/
theorem pooledMax_comm (valA valB : Fin R → ℝ) :
    pooledMax valA valB = pooledMax valB valA :=
  max_comm _ _

/-- `pooledRange` is symmetric in the two algorithms' run vectors. -/
theorem pooledRange_comm (valA valB : Fin R → ℝ) :
    pooledRange valA valB = pooledRange valB valA := by
  rw [pooledRange_def, pooledRange_def, pooledMax_comm, pooledMin_comm]

/-- Every run output of algorithm `A` is bounded below by `pooledMin`. -/
theorem pooledMin_le_left (valA valB : Fin R → ℝ) (r : Fin R) :
    pooledMin valA valB ≤ valA r :=
  le_trans (min_le_left _ _) (Finset.inf'_le valA (Finset.mem_univ r))

/-- Every run output of algorithm `B` is bounded below by `pooledMin`. -/
theorem pooledMin_le_right (valA valB : Fin R → ℝ) (r : Fin R) :
    pooledMin valA valB ≤ valB r :=
  le_trans (min_le_right _ _) (Finset.inf'_le valB (Finset.mem_univ r))

/-- Every run output of algorithm `A` is bounded above by `pooledMax`. -/
theorem le_pooledMax_left (valA valB : Fin R → ℝ) (r : Fin R) :
    valA r ≤ pooledMax valA valB :=
  le_trans (Finset.le_sup' valA (Finset.mem_univ r)) (le_max_left _ _)

/-- Every run output of algorithm `B` is bounded above by `pooledMax`. -/
theorem le_pooledMax_right (valA valB : Fin R → ℝ) (r : Fin R) :
    valB r ≤ pooledMax valA valB :=
  le_trans (Finset.le_sup' valB (Finset.mem_univ r)) (le_max_right _ _)

/-- The pooled minimum never exceeds the pooled maximum. -/
theorem pooledMin_le_pooledMax (valA valB : Fin R → ℝ) :
    pooledMin valA valB ≤ pooledMax valA valB :=
  le_trans (pooledMin_le_left valA valB 0) (le_pooledMax_left valA valB 0)

/-- The pooled range `m^* - m_*` is always nonnegative. -/
theorem pooledRange_nonneg (valA valB : Fin R → ℝ) :
    0 ≤ pooledRange valA valB :=
  sub_nonneg.mpr (pooledMin_le_pooledMax valA valB)

@[simp, grind =]
theorem pooledRange_pos_iff (valA valB : Fin R → ℝ) :
    0 < pooledRange valA valB ↔ pooledMin valA valB < pooledMax valA valB :=
  sub_pos

private lemma inf'_univ_affine {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (v : Fin R → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun r ↦ c * v r + b) =
      c * Finset.univ.inf' Finset.univ_nonempty v + b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    rw [hmin]
    exact Finset.inf'_le (fun s ↦ c * v s + b) hr
  · refine Finset.le_inf' Finset.univ_nonempty _ fun r hr ↦ ?_
    linarith [mul_le_mul_of_nonneg_left (Finset.inf'_le v hr) hc]

private lemma sup'_univ_affine {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (v : Fin R → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun r ↦ c * v r + b) =
      c * Finset.univ.sup' Finset.univ_nonempty v + b := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun r hr ↦ ?_
    linarith [mul_le_mul_of_nonneg_left (Finset.le_sup' v hr) hc]
  · obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    rw [hmax]
    exact Finset.le_sup' (fun s ↦ c * v s + b) hr

/-- Nonnegative affine transformations `x ↦ c * x + b` (`0 ≤ c`) commute with `pooledMin`. -/
theorem pooledMin_affine {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (valA valB : Fin R → ℝ) :
    pooledMin (fun r ↦ c * valA r + b) (fun r ↦ c * valB r + b) =
      c * pooledMin valA valB + b := by
  rw [pooledMin_def, pooledMin_def, inf'_univ_affine hc b valA, inf'_univ_affine hc b valB]
  rcases le_total (Finset.univ.inf' Finset.univ_nonempty valA)
      (Finset.univ.inf' Finset.univ_nonempty valB) with h | h
  · have hcb : c * Finset.univ.inf' Finset.univ_nonempty valA + b ≤
        c * Finset.univ.inf' Finset.univ_nonempty valB + b := by
      linarith [mul_le_mul_of_nonneg_left h hc]
    rw [min_eq_left h, min_eq_left hcb]
  · have hcb : c * Finset.univ.inf' Finset.univ_nonempty valB + b ≤
        c * Finset.univ.inf' Finset.univ_nonempty valA + b := by
      linarith [mul_le_mul_of_nonneg_left h hc]
    rw [min_eq_right h, min_eq_right hcb]

/-- Nonnegative scaling `x ↦ c * x` (`0 ≤ c`) commutes with `pooledMin`. -/
theorem pooledMin_const_mul {c : ℝ} (hc : 0 ≤ c) (valA valB : Fin R → ℝ) :
    pooledMin (fun r ↦ c * valA r) (fun r ↦ c * valB r) = c * pooledMin valA valB := by
  simpa using pooledMin_affine hc 0 valA valB

/-- Nonnegative affine transformations `x ↦ c * x + b` (`0 ≤ c`) commute with `pooledMax`. -/
theorem pooledMax_affine {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (valA valB : Fin R → ℝ) :
    pooledMax (fun r ↦ c * valA r + b) (fun r ↦ c * valB r + b) =
      c * pooledMax valA valB + b := by
  rw [pooledMax_def, pooledMax_def, sup'_univ_affine hc b valA, sup'_univ_affine hc b valB]
  rcases le_total (Finset.univ.sup' Finset.univ_nonempty valA)
      (Finset.univ.sup' Finset.univ_nonempty valB) with h | h
  · have hcb : c * Finset.univ.sup' Finset.univ_nonempty valA + b ≤
        c * Finset.univ.sup' Finset.univ_nonempty valB + b := by
      linarith [mul_le_mul_of_nonneg_left h hc]
    rw [max_eq_right h, max_eq_right hcb]
  · have hcb : c * Finset.univ.sup' Finset.univ_nonempty valB + b ≤
        c * Finset.univ.sup' Finset.univ_nonempty valA + b := by
      linarith [mul_le_mul_of_nonneg_left h hc]
    rw [max_eq_left h, max_eq_left hcb]

/-- Nonnegative scaling `x ↦ c * x` (`0 ≤ c`) commutes with `pooledMax`. -/
theorem pooledMax_const_mul {c : ℝ} (hc : 0 ≤ c) (valA valB : Fin R → ℝ) :
    pooledMax (fun r ↦ c * valA r) (fun r ↦ c * valB r) = c * pooledMax valA valB := by
  simpa using pooledMax_affine hc 0 valA valB

/-- Under a nonnegative affine transformation `x ↦ c * x + b` (`0 ≤ c`), the additive shift `b`
cancels and `pooledRange` scales by `c`. -/
theorem pooledRange_affine {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (valA valB : Fin R → ℝ) :
    pooledRange (fun r ↦ c * valA r + b) (fun r ↦ c * valB r + b) =
      c * pooledRange valA valB := by
  rw [pooledRange_def, pooledRange_def, pooledMax_affine hc b, pooledMin_affine hc b]
  ring

/-- Nonnegative scaling `x ↦ c * x` (`0 ≤ c`) scales `pooledRange` by `c`. -/
theorem pooledRange_const_mul {c : ℝ} (hc : 0 ≤ c) (valA valB : Fin R → ℝ) :
    pooledRange (fun r ↦ c * valA r) (fun r ↦ c * valB r) = c * pooledRange valA valB := by
  simpa using pooledRange_affine hc 0 valA valB

/-- Single-function relative error `RE_{A, A·B, f}` of algorithm `A` (`valA`) relative to the
pooled `2R` runs of `A` and `B` (`valB`), defined as the average of
`(valA r - pooledMin valA valB) / pooledRange valA valB` over `r : Fin R`. -/
def relativeError (valA valB : Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, (valA r - pooledMin valA valB) / pooledRange valA valB

/-- Family-averaged overshoot `RE(A, A·B)` of algorithm `A` relative to `A` and `B` over a finite
benchmark family `F`. -/
def overshoot (F : Finset α) (valA valB : Fin R → α → ℝ) : ℝ :=
  (F.card : ℝ)⁻¹ * ∑ f ∈ F, relativeError (fun r ↦ valA r f) (fun r ↦ valB r f)

theorem relativeError_def (valA valB : Fin R → ℝ) :
    relativeError valA valB =
      (R : ℝ)⁻¹ * ∑ r : Fin R, (valA r - pooledMin valA valB) / pooledRange valA valB := by
  rfl

theorem overshoot_def (F : Finset α) (valA valB : Fin R → α → ℝ) :
    overshoot F valA valB =
      (F.card : ℝ)⁻¹ * ∑ f ∈ F, relativeError (fun r ↦ valA r f) (fun r ↦ valB r f) := by
  rfl

@[simp, grind =]
theorem overshoot_empty (valA valB : Fin R → α → ℝ) :
    overshoot (∅ : Finset α) valA valB = 0 := by
  simp [overshoot]

@[simp, grind =]
theorem overshoot_singleton (f : α) (valA valB : Fin R → α → ℝ) :
    overshoot {f} valA valB = relativeError (fun r ↦ valA r f) (fun r ↦ valB r f) := by
  simp [overshoot]

/-- When the pooled `2R` outputs have positive range (`pooledMin valA valB < pooledMax valA valB`),
the relative error is nonnegative. -/
theorem relativeError_nonneg {valA valB : Fin R → ℝ}
    (h : pooledMin valA valB < pooledMax valA valB) :
    0 ≤ relativeError valA valB := by
  have hrange : 0 < pooledRange valA valB := (pooledRange_pos_iff valA valB).mpr h
  rw [relativeError_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ ↦ ?_)
  exact div_nonneg (sub_nonneg.mpr (pooledMin_le_left valA valB r)) hrange.le

/-- When the pooled `2R` outputs have positive range (`pooledMin valA valB < pooledMax valA valB`),
the relative error is at most `1`. -/
theorem relativeError_le_one {valA valB : Fin R → ℝ}
    (h : pooledMin valA valB < pooledMax valA valB) :
    relativeError valA valB ≤ 1 := by
  have hrange : 0 < pooledRange valA valB := (pooledRange_pos_iff valA valB).mpr h
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne R))
  have hterm : ∀ r : Fin R, (valA r - pooledMin valA valB) / pooledRange valA valB ≤ 1 := by
    intro r
    rw [div_le_one hrange, pooledRange_def]
    exact sub_le_sub_right (le_pooledMax_left valA valB r) _
  rw [relativeError_def]
  calc
    (R : ℝ)⁻¹ * ∑ r : Fin R, (valA r - pooledMin valA valB) / pooledRange valA valB
      ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (inv_nonneg.mpr hR_pos.le)
    _ = 1 := by
        simp [inv_mul_cancel₀ hR_pos.ne']

/-- When `pooledMin valA valB < pooledMax valA valB`, `relativeError valA valB` lies in `[0, 1]`. -/
theorem relativeError_mem_Icc {valA valB : Fin R → ℝ}
    (h : pooledMin valA valB < pooledMax valA valB) :
    relativeError valA valB ∈ Set.Icc 0 1 :=
  ⟨relativeError_nonneg h, relativeError_le_one h⟩

/-- On a nonempty benchmark family `F` where every function has nondegenerate pooled range, the
overshoot is nonnegative. -/
theorem overshoot_nonneg {F : Finset α} (hF : F.Nonempty) {valA valB : Fin R → α → ℝ}
    (h : ∀ f ∈ F,
      pooledMin (fun r ↦ valA r f) (fun r ↦ valB r f) <
        pooledMax (fun r ↦ valA r f) (fun r ↦ valB r f)) :
    0 ≤ overshoot F valA valB := by
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  rw [overshoot_def]
  exact mul_nonneg (inv_nonneg.mpr hcard.le)
    (Finset.sum_nonneg fun f hf ↦ relativeError_nonneg (h f hf))

/-- On a nonempty benchmark family `F` where every function has nondegenerate pooled range, the
overshoot is at most `1`. -/
theorem overshoot_le_one {F : Finset α} (hF : F.Nonempty) {valA valB : Fin R → α → ℝ}
    (h : ∀ f ∈ F,
      pooledMin (fun r ↦ valA r f) (fun r ↦ valB r f) <
        pooledMax (fun r ↦ valA r f) (fun r ↦ valB r f)) :
    overshoot F valA valB ≤ 1 := by
  have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  rw [overshoot_def]
  calc
    (F.card : ℝ)⁻¹ * ∑ f ∈ F, relativeError (fun r ↦ valA r f) (fun r ↦ valB r f)
      ≤ (F.card : ℝ)⁻¹ * ∑ _f ∈ F, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun f hf ↦ relativeError_le_one (h f hf))
          (inv_nonneg.mpr hcard.le)
    _ = 1 := by
        simp [inv_mul_cancel₀ hcard.ne']

/-- On a nonempty benchmark family `F` with nondegenerate pooled ranges, `overshoot F valA valB`
lies in `[0, 1]`. -/
theorem overshoot_mem_Icc {F : Finset α} (hF : F.Nonempty) {valA valB : Fin R → α → ℝ}
    (h : ∀ f ∈ F,
      pooledMin (fun r ↦ valA r f) (fun r ↦ valB r f) <
        pooledMax (fun r ↦ valA r f) (fun r ↦ valB r f)) :
    overshoot F valA valB ∈ Set.Icc 0 1 :=
  ⟨overshoot_nonneg hF h, overshoot_le_one hF h⟩

/-- `relativeError` is invariant under positive affine transformations `x ↦ c * x + b` (`0 < c`)
of the objective values. -/
theorem relativeError_affine {c : ℝ} (hc : 0 < c) (b : ℝ) (valA valB : Fin R → ℝ) :
    relativeError (fun r ↦ c * valA r + b) (fun r ↦ c * valB r + b) =
      relativeError valA valB := by
  rw [relativeError_def, relativeError_def, pooledMin_affine hc.le b, pooledRange_affine hc.le b]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnum : c * valA r + b - (c * pooledMin valA valB + b) =
      c * (valA r - pooledMin valA valB) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- `relativeError` is invariant under positive rescaling `x ↦ c * x` (`0 < c`) of the objective
function. -/
theorem relativeError_const_mul {c : ℝ} (hc : 0 < c) (valA valB : Fin R → ℝ) :
    relativeError (fun r ↦ c * valA r) (fun r ↦ c * valB r) = relativeError valA valB := by
  simpa using relativeError_affine hc 0 valA valB

/-- `overshoot` is invariant when each function `f ∈ F` undergoes its own positive affine
transformation `x ↦ c f * x + b f` (`0 < c f`). -/
theorem overshoot_affine_family {F : Finset α} {c b : α → ℝ} (hc : ∀ f ∈ F, 0 < c f)
    (valA valB : Fin R → α → ℝ) :
    overshoot F (fun r f ↦ c f * valA r f + b f) (fun r f ↦ c f * valB r f + b f) =
      overshoot F valA valB := by
  rw [overshoot_def, overshoot_def]
  congr 1
  exact Finset.sum_congr rfl fun f hf ↦
    relativeError_affine (hc f hf) (b f) (fun r ↦ valA r f) (fun r ↦ valB r f)

/-- `overshoot` is invariant under a uniform positive affine transformation `x ↦ c * x + b`
(`0 < c`). -/
theorem overshoot_affine {c : ℝ} (hc : 0 < c) (b : ℝ) (F : Finset α)
    (valA valB : Fin R → α → ℝ) :
    overshoot F (fun r f ↦ c * valA r f + b) (fun r f ↦ c * valB r f + b) =
      overshoot F valA valB :=
  overshoot_affine_family (fun _ _ ↦ hc) valA valB

/-- `overshoot` is invariant under positive rescaling `x ↦ c * x` (`0 < c`). -/
theorem overshoot_const_mul {c : ℝ} (hc : 0 < c) (F : Finset α) (valA valB : Fin R → α → ℝ) :
    overshoot F (fun r f ↦ c * valA r f) (fun r f ↦ c * valB r f) =
      overshoot F valA valB := by
  simpa using overshoot_affine hc 0 F valA valB

end RelativeErrorAndOvershoot

/-! ### Section V-C(ii): Heavy-tailed scaled Student-$t$ perturbations -/

section ScaledStudentT

/-- Scale factor `σ * √((df - 2) / df)` calibrating a Student-$t$ random variable with `df > 2`
degrees of freedom to have standard deviation `σ` (matching `0.01 * √((m - 2) / m)` for
`σ = 0.01`). -/
def studentTScale (σ df : ℝ) : ℝ :=
  σ * Real.sqrt ((df - 2) / df)

theorem studentTScale_def (σ df : ℝ) :
    studentTScale σ df = σ * Real.sqrt ((df - 2) / df) := by
  rfl

/-- For `0 ≤ σ`, the Student-$t$ scale factor is nonnegative. -/
theorem studentTScale_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (df : ℝ) :
    0 ≤ studentTScale σ df :=
  mul_nonneg hσ (Real.sqrt_nonneg _)

/-- For `0 < σ` and `2 < df`, the Student-$t$ scale factor is strictly positive. -/
theorem studentTScale_pos {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df) :
    0 < studentTScale σ df := by
  have hdf_pos : 0 < df := lt_trans zero_lt_two hdf
  have hdiv : 0 < (df - 2) / df := div_pos (sub_pos.mpr hdf) hdf_pos
  exact mul_pos hσ (Real.sqrt_pos.mpr hdiv)

/-- For `2 < df`, the squared Student-$t$ scale factor equals `σ ^ 2 * ((df - 2) / df)`. -/
theorem studentTScale_sq (σ : ℝ) {df : ℝ} (hdf : 2 < df) :
    (studentTScale σ df) ^ 2 = σ ^ 2 * ((df - 2) / df) := by
  have hdf_pos : 0 < df := lt_trans zero_lt_two hdf
  have hdiv : 0 ≤ (df - 2) / df := div_nonneg (sub_pos.mpr hdf).le hdf_pos.le
  rw [studentTScale_def, mul_pow, Real.sq_sqrt hdiv]

/-- Univariate scaled Student-$t$ law of `studentTScale σ df * T` where `T` has law
`TauCeti.Probability.studentTMeasure df`. -/
def scaledStudentT1D (σ df : ℝ) : Measure ℝ :=
  (studentTMeasure df).map (fun x ↦ studentTScale σ df * x)

/-- Isotropic `d`-dimensional scaled Student-$t$ perturbation measure on
`EuclideanSpace ℝ (Fin d)` whose coordinates are independent draws from `scaledStudentT1D σ df`. -/
def scaledStudentTMeasure (d : ℕ) (σ df : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ scaledStudentT1D σ df).map (MeasurableEquiv.toLp 2 (Fin d → ℝ))

theorem scaledStudentT1D_def (σ df : ℝ) :
    scaledStudentT1D σ df = (studentTMeasure df).map (fun x ↦ studentTScale σ df * x) := by
  rfl

theorem scaledStudentTMeasure_def (d : ℕ) (σ df : ℝ) :
    scaledStudentTMeasure d σ df =
      (Measure.pi fun _ : Fin d ↦ scaledStudentT1D σ df).map
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)) := by
  rfl

/-- For `0 < df`, the univariate scaled Student-$t$ law is a probability measure. -/
theorem isProbabilityMeasure_scaledStudentT1D (σ : ℝ) {df : ℝ} (hdf : 0 < df) :
    IsProbabilityMeasure (scaledStudentT1D σ df) := by
  let _ : IsProbabilityMeasure (studentTMeasure df) := isProbabilityMeasure_studentTMeasure hdf
  refine ⟨?_⟩
  rw [scaledStudentT1D_def,
    Measure.map_apply (measurable_const_mul (studentTScale σ df)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- For `0 < df`, the `d`-dimensional scaled Student-$t$ perturbation law on
`EuclideanSpace ℝ (Fin d)` is a probability measure. -/
theorem isProbabilityMeasure_scaledStudentTMeasure (d : ℕ) (σ : ℝ) {df : ℝ} (hdf : 0 < df) :
    IsProbabilityMeasure (scaledStudentTMeasure d σ df) := by
  let _ : ∀ _ : Fin d, IsProbabilityMeasure (scaledStudentT1D σ df) :=
    fun _ ↦ isProbabilityMeasure_scaledStudentT1D σ hdf
  refine ⟨?_⟩
  rw [scaledStudentTMeasure_def,
    Measure.map_apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- For `1 < df`, the identity is integrable under `scaledStudentT1D σ df`. -/
theorem integrable_id_scaledStudentT1D (σ : ℝ) {df : ℝ} (hdf : 1 < df) :
    Integrable id (scaledStudentT1D σ df) := by
  have hdf_pos : 0 < df := lt_trans zero_lt_one hdf
  have hid : Integrable id (studentTMeasure df) :=
    (integrable_id_studentTMeasure_iff hdf_pos).mpr hdf
  rw [scaledStudentT1D_def,
    integrable_map_measure aestronglyMeasurable_id (measurable_const_mul _).aemeasurable]
  exact hid.const_mul (studentTScale σ df)

/-- For `2 < df`, the identity belongs to `L²` under `scaledStudentT1D σ df`. -/
theorem memLp_two_id_scaledStudentT1D (σ : ℝ) {df : ℝ} (hdf : 2 < df) :
    MemLp id 2 (scaledStudentT1D σ df) := by
  have hdf_pos : 0 < df := lt_trans zero_lt_two hdf
  have hmem : MemLp id (2 : ℕ) (studentTMeasure df) :=
    (memLp_id_natCast_studentTMeasure_iff hdf_pos 2).mpr (by exact_mod_cast hdf)
  rw [scaledStudentT1D_def]
  have hcomp : MemLp (id ∘ fun x : ℝ ↦ studentTScale σ df * x) 2 (studentTMeasure df) := by
    simpa [Function.comp_def] using hmem.const_mul (studentTScale σ df)
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_const_mul (studentTScale σ df)).aemeasurable).mpr hcomp

/-- The univariate scaled Student-$t$ law has mean zero. -/
@[simp]
theorem integral_id_scaledStudentT1D (σ df : ℝ) :
    ∫ x, x ∂scaledStudentT1D σ df = 0 := by
  rw [scaledStudentT1D_def,
    integral_map (measurable_const_mul (studentTScale σ df)).aemeasurable
      (f := fun y : ℝ ↦ y) aestronglyMeasurable_id,
    integral_const_mul, integral_id_studentTMeasure, mul_zero]

/-- For `2 < df`, the variance of `scaledStudentT1D σ df` equals `σ ^ 2`, matching the variance of
centered Gaussian noise `N(0, σ ^ 2)`. -/
@[simp]
theorem variance_id_scaledStudentT1D (σ : ℝ) {df : ℝ} (hdf : 2 < df) :
    variance id (scaledStudentT1D σ df) = σ ^ 2 := by
  have hdf_pos : 0 < df := lt_trans zero_lt_two hdf
  have hdf_sub : df - 2 ≠ 0 := (sub_pos.mpr hdf).ne'
  rw [scaledStudentT1D_def,
    variance_map aemeasurable_id (measurable_const_mul (studentTScale σ df)).aemeasurable]
  have hmul : (id ∘ fun x : ℝ ↦ studentTScale σ df * x) = fun x : ℝ ↦ studentTScale σ df * id x :=
    rfl
  rw [hmul, variance_const_mul, variance_id_studentTMeasure hdf, studentTScale_sq σ hdf]
  field_simp [hdf_pos.ne', hdf_sub]

/-- For `0 ≤ σ` and `2 < df`, the standard deviation `√(Var(X))` of `scaledStudentT1D σ df` equals
`σ`. -/
theorem sqrt_variance_id_scaledStudentT1D {σ df : ℝ} (hσ : 0 ≤ σ) (hdf : 2 < df) :
    Real.sqrt (variance id (scaledStudentT1D σ df)) = σ := by
  rw [variance_id_scaledStudentT1D σ hdf, Real.sqrt_sq hσ]

/-- On the benchmark degrees-of-freedom grid `m ∈ {5, 10, 30, 60}` with scale parameter `σ = 0.01`,
the scaled Student-$t$ law `0.01 * √((m - 2) / m) * t_m` has variance `0.01 ^ 2`. -/
theorem variance_id_scaledStudentT1D_paper {m : ℕ}
    (hm : m ∈ ({5, 10, 30, 60} : Finset ℕ)) :
    variance id (scaledStudentT1D 0.01 (m : ℝ)) = (0.01 : ℝ) ^ 2 := by
  have hm2 : (2 : ℝ) < (m : ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num
  exact variance_id_scaledStudentT1D 0.01 hm2

/-- On the benchmark degrees-of-freedom grid `m ∈ {5, 10, 30, 60}` with scale parameter `σ = 0.01`,
the scaled Student-$t$ law `0.01 * √((m - 2) / m) * t_m` has standard deviation `0.01`. -/
theorem sqrt_variance_id_scaledStudentT1D_paper {m : ℕ}
    (hm : m ∈ ({5, 10, 30, 60} : Finset ℕ)) :
    Real.sqrt (variance id (scaledStudentT1D 0.01 (m : ℝ))) = 0.01 := by
  rw [variance_id_scaledStudentT1D_paper hm, Real.sqrt_sq (by norm_num)]

/-- Joint real-valued Lebesgue density of the `d`-dimensional isotropic scaled Student-$t$
perturbation on `EuclideanSpace ℝ (Fin d)`. -/
def scaledStudentTPDFReal (d : ℕ) (σ df : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, (studentTScale σ df)⁻¹ * studentTPDFReal df (x j / studentTScale σ df)

theorem scaledStudentTPDFReal_def (d : ℕ) (σ df : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledStudentTPDFReal d σ df x =
      ∏ j : Fin d, (studentTScale σ df)⁻¹ * studentTPDFReal df (x j / studentTScale σ df) := by
  rfl

@[simp, grind =]
theorem scaledStudentTPDFReal_zero_dim (σ df : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    scaledStudentTPDFReal 0 σ df x = 1 := by
  simp [scaledStudentTPDFReal]

@[simp, grind =]
theorem scaledStudentTPDFReal_neg (d : ℕ) (σ df : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledStudentTPDFReal d σ df (-x) = scaledStudentTPDFReal d σ df x := by
  simp only [scaledStudentTPDFReal_def, PiLp.neg_apply, neg_div, studentTPDFReal_neg]

/-- For `0 < σ` and `2 < df`, the joint scaled Student-$t$ density is strictly positive everywhere
on `EuclideanSpace ℝ (Fin d)`. -/
theorem scaledStudentTPDFReal_pos (d : ℕ) {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < scaledStudentTPDFReal d σ df x := by
  have hc : 0 < studentTScale σ df := studentTScale_pos hσ hdf
  have hdf_pos : 0 < df := lt_trans zero_lt_two hdf
  rw [scaledStudentTPDFReal_def]
  exact Finset.prod_pos fun j _ ↦
    mul_pos (inv_pos.mpr hc) (studentTPDFReal_pos hdf_pos (x j / studentTScale σ df))

/-- For `0 ≤ σ`, the joint scaled Student-$t$ density is nonnegative everywhere. -/
theorem scaledStudentTPDFReal_nonneg (d : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (df : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scaledStudentTPDFReal d σ df x := by
  have hc : 0 ≤ (studentTScale σ df)⁻¹ := inv_nonneg.mpr (studentTScale_nonneg hσ df)
  rw [scaledStudentTPDFReal_def]
  exact Finset.prod_nonneg fun j _ ↦
    mul_nonneg hc (studentTPDFReal_nonneg df (x j / studentTScale σ df))

@[local fun_prop]
private lemma continuous_studentTPDFReal_aux (df : ℝ) :
    Continuous (studentTPDFReal df) := by
  by_cases hdf : 0 < df
  · have hfun : studentTPDFReal df = fun x : ℝ ↦
        Real.Gamma ((df + 1) / 2) / (Real.sqrt (df * Real.pi) * Real.Gamma (df / 2)) *
          (1 + x ^ 2 / df) ^ (-((df + 1) / 2)) :=
      funext (studentTPDFReal_of_pos hdf)
    rw [hfun]
    refine continuous_const.mul ?_
    refine Continuous.rpow_const ?_ (fun x ↦ Or.inl ?_)
    · fun_prop
    · positivity
  · have hfun : studentTPDFReal df = fun _ : ℝ ↦ (0 : ℝ) :=
      funext (studentTPDFReal_of_nonpos (not_lt.mp hdf))
    rw [hfun]
    exact continuous_const

/-- The joint scaled Student-$t$ density is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_scaledStudentTPDFReal (d : ℕ) (σ df : ℝ) :
    Continuous (scaledStudentTPDFReal d σ df) := by
  unfold scaledStudentTPDFReal
  fun_prop

/-- The joint scaled Student-$t$ density is measurable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_scaledStudentTPDFReal (d : ℕ) (σ df : ℝ) :
    Measurable (scaledStudentTPDFReal d σ df) :=
  (continuous_scaledStudentTPDFReal d σ df).measurable

/-- For `0 < σ` and `2 < df`, the univariate scaled Student-$t$ law is Lebesgue measure weighted by
`x ↦ (studentTScale σ df)⁻¹ * studentTPDFReal df (x / studentTScale σ df)`. -/
theorem scaledStudentT1D_eq_withDensity {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df) :
    scaledStudentT1D σ df =
      volume.withDensity (fun x ↦
        ENNReal.ofReal
          ((studentTScale σ df)⁻¹ * studentTPDFReal df (x / studentTScale σ df))) := by
  set c := studentTScale σ df
  have hc : 0 < c := studentTScale_pos hσ hdf
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have he : (e : ℝ → ℝ) = fun x : ℝ ↦ c * x := rfl
  have he_symm : ∀ y : ℝ, e.symm y = y / c := fun y ↦ by
    change c⁻¹ * y = y / c
    rw [div_eq_inv_mul]
  have hvol : (volume : Measure ℝ).map e = ENNReal.ofReal |c⁻¹| • (volume : Measure ℝ) := by
    rw [he]
    exact Real.map_volume_mul_left hc.ne'
  rw [scaledStudentT1D_def, studentTMeasure_def, ← he,
    MeasurableEquiv.map_withDensity e volume (studentTPDF df), hvol,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, he_symm, studentTPDF_eq_ofReal,
    abs_of_pos (inv_pos.mpr hc)]
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hc).le]

/-- For `0 < σ` and `2 < df`, the `d`-dimensional scaled Student-$t$ measure on
`EuclideanSpace ℝ (Fin d)` equals Lebesgue `volume` weighted by `scaledStudentTPDFReal d σ df`. -/
theorem scaledStudentTMeasure_eq_withDensity (d : ℕ) {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df) :
    scaledStudentTMeasure d σ df =
      volume.withDensity (fun x ↦ ENNReal.ofReal (scaledStudentTPDFReal d σ df x)) := by
  set c := studentTScale σ df
  have hc : 0 < c := studentTScale_pos hσ hdf
  let w1 : ℝ → ℝ := fun t ↦ c⁻¹ * studentTPDFReal df (t / c)
  have hw1_meas : Measurable fun t ↦ ENNReal.ofReal (w1 t) := by
    have hcont : Continuous w1 :=
      continuous_const.mul ((continuous_studentTPDFReal_aux df).comp (continuous_id.div_const c))
    exact hcont.measurable.ennreal_ofReal
  have hw1_nonneg : ∀ t : ℝ, 0 ≤ w1 t := fun t ↦
    mul_nonneg (inv_pos.mpr hc).le (studentTPDFReal_nonneg df (t / c))
  have h1D : scaledStudentT1D σ df = volume.withDensity (fun t ↦ ENNReal.ofReal (w1 t)) :=
    scaledStudentT1D_eq_withDensity hσ hdf
  have _ : IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (w1 t))) := by
    rw [← h1D]
    exact isProbabilityMeasure_scaledStudentT1D σ (lt_trans zero_lt_two hdf)
  have hpi :
      Measure.pi (fun _ : Fin d ↦ scaledStudentT1D σ df) =
        (volume : Measure (Fin d → ℝ)).withDensity
          (fun x ↦ ENNReal.ofReal (∏ j : Fin d, w1 (x j))) := by
    have hfam : (fun _ : Fin d ↦ scaledStudentT1D σ df) =
        fun _ : Fin d ↦ volume.withDensity (fun t ↦ ENNReal.ofReal (w1 t)) :=
      funext fun _ ↦ h1D
    rw [hfam, TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ)) fun _ ↦ hw1_meas,
      ← volume_pi]
    exact withDensity_congr_ae (.of_forall fun x ↦
      (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hw1_nonneg (x j)).symm)
  have hvol_toLp :
      (volume : Measure (Fin d → ℝ)).map ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp (Fin d)).map_eq
  rw [scaledStudentTMeasure_def, hpi,
    MeasurableEquiv.map_withDensity (MeasurableEquiv.toLp 2 (Fin d → ℝ)), hvol_toLp]
  refine withDensity_congr_ae (.of_forall fun x ↦ congrArg ENNReal.ofReal ?_)
  rfl

/-- On any compact search domain `D` in `EuclideanSpace ℝ (Fin d)`, for `0 < σ` and `2 < df`,
the joint scaled Student-$t$ perturbation density `scaledStudentTPDFReal d σ df` is uniformly
bounded away from zero on all pairwise displacements `y - x` (`x, y ∈ D`). -/
theorem exists_pos_lt_scaledStudentTPDFReal_sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df) :
    ∃ α > 0, ∀ x ∈ D, ∀ y ∈ D, α < scaledStudentTPDFReal d σ df (y - x) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · let subMap : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) := fun p ↦ p.2 - p.1
    have hsub_cont : Continuous subMap := continuous_snd.sub continuous_fst
    have hsub_compact : IsCompact (subMap '' (D ×ˢ D)) := (hD.prod hD).image hsub_cont
    have hsub_ne : (subMap '' (D ×ˢ D)).Nonempty := (hne.prod hne).image subMap
    obtain ⟨z₀, -, hz₀_min⟩ :=
      hsub_compact.exists_isMinOn hsub_ne
        (continuous_scaledStudentTPDFReal d σ df).continuousOn
    have hz₀_pos : 0 < scaledStudentTPDFReal d σ df z₀ :=
      scaledStudentTPDFReal_pos d hσ hdf z₀
    refine ⟨scaledStudentTPDFReal d σ df z₀ / 2, half_pos hz₀_pos, fun x hx y hy ↦ ?_⟩
    exact lt_of_lt_of_le (half_lt_self hz₀_pos)
      (hz₀_min (Set.mem_image_of_mem subMap (Set.mk_mem_prod hx hy)))

/-- Every scaled Student-$t$ perturbation on the benchmark parameter grid `σ = 0.01` and
`m ∈ {5, 10, 30, 60}` satisfies the uniform positive lower-density bound on compact search
domains `D`. -/
theorem exists_pos_lt_scaledStudentTPDFReal_sub_paper {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) {m : ℕ} (hm : m ∈ ({5, 10, 30, 60} : Finset ℕ)) :
    ∃ α > 0, ∀ x ∈ D, ∀ y ∈ D, α < scaledStudentTPDFReal d 0.01 (m : ℝ) (y - x) := by
  have hm2 : (2 : ℝ) < (m : ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num
  exact exists_pos_lt_scaledStudentTPDFReal_sub hD (by norm_num) hm2

end ScaledStudentT

end Papers.arxiv_2103_11113
