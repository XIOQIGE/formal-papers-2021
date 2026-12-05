module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2112_04992.CompactAge

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Age Differentiability, Mark Test Functions, and Spatial Test Sequences

Formalization of continuous age differentiability on `CompactAge`, the rational and exponential
mark test functions $u_n(\alpha)$ and $w_{k,n}(\alpha)$ with uniform derivative and Lipschitz
estimates, and the base structure `SpatialTestSeq X` of compactly supported spatial test functions
$0 \le v_s < 1$.

## Main declarations

- **Age differentiability**: `Papers.arxiv_2112_04992.ageDeriv`,
  `Papers.arxiv_2112_04992.ageDeriv_eq_deriv_of_pos`,
  `Papers.arxiv_2112_04992.hasDerivWithinAt_ageDeriv_Ici`,
  `Papers.arxiv_2112_04992.ageDeriv_eq_derivWithin_Ici`,
  `Papers.arxiv_2112_04992.IsContAgeDiff`, `Papers.arxiv_2112_04992.isContAgeDiff_iff`.
- **Mark test functions**: `Papers.arxiv_2112_04992.markTestU`,
  `Papers.arxiv_2112_04992.isContAgeDiff_markTestU`,
  `Papers.arxiv_2112_04992.ageDeriv_markTestU`,
  `Papers.arxiv_2112_04992.strictAntiOn_markTestU`,
  `Papers.arxiv_2112_04992.markTestU_le`, `Papers.arxiv_2112_04992.markTestUDerivConst`,
  `Papers.arxiv_2112_04992.abs_ageDeriv_markTestU_le`,
  `Papers.arxiv_2112_04992.AgeExponentSeq`, `Papers.arxiv_2112_04992.canonicalAgeExponentSeq`,
  `Papers.arxiv_2112_04992.markTestW`, `Papers.arxiv_2112_04992.isContAgeDiff_markTestW`,
  `Papers.arxiv_2112_04992.markTestW_ge`, `Papers.arxiv_2112_04992.ageDeriv_markTestW`,
  `Papers.arxiv_2112_04992.abs_ageDeriv_markTestW_le`,
  `Papers.arxiv_2112_04992.exists_markTestW_ageDeriv_lipschitz`.
- **Spatial test sequences**: `Papers.arxiv_2112_04992.SpatialTestSeq`,
  `Papers.arxiv_2112_04992.compoundTestG`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 2.1 lines 321–364 and
Section 2.2 lines 503–573):
- `\label{Ju1df}`: `ageDeriv`, `ageDeriv_eq_deriv_of_pos`, `hasDerivWithinAt_ageDeriv_Ici`,
  `IsContAgeDiff`, `isContAgeDiff_iff`.
- `\label{uM1}`, `\label{uM1a}`: `markTestU`, `isContAgeDiff_markTestU`, `ageDeriv_markTestU`,
  `strictAntiOn_markTestU`, `markTestU_le`, `markTestUDerivConst`, `abs_ageDeriv_markTestU_le`.
- `\label{uM2}`, `\label{uM2z}`: `AgeExponentSeq`, `canonicalAgeExponentSeq`, `markTestW`,
  `isContAgeDiff_markTestW`, `markTestW_ge`, `ageDeriv_markTestW`, `abs_ageDeriv_markTestW_le`,
  `exists_markTestW_ageDeriv_lipschitz`.
- `\label{uM9}`, `\label{uM12z}`: `SpatialTestSeq`, `compoundTestG`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal Topology

/-! ### Age differentiability & test functions -/

/-- Age derivative of `u : ℝ≥0 → ℝ`: the usual derivative at positive ages and the right-hand
derivative at `0`. -/
def ageDeriv (u : ℝ≥0 → ℝ) (α : ℝ≥0) : ℝ :=
  derivWithin (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ)

/-- Definitional unfolding of `ageDeriv`. -/
theorem ageDeriv_def (u : ℝ≥0 → ℝ) (α : ℝ≥0) :
    ageDeriv u α = derivWithin (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ) := by rfl

/-- At positive ages, `ageDeriv u α` agrees with the ordinary derivative. -/
theorem ageDeriv_eq_deriv_of_pos {u : ℝ≥0 → ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    ageDeriv u α = deriv (fun t : ℝ ↦ u (Real.toNNReal t)) (α : ℝ) :=
  derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hα⟩)

/-- At any age `α : ℝ≥0`, `ageDeriv u α` gives the right-hand derivative within
`Set.Ici (α : ℝ)`. -/
theorem hasDerivWithinAt_ageDeriv_Ici {u : ℝ≥0 → ℝ} {α : ℝ≥0}
    (hu : DifferentiableWithinAt ℝ (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ u (Real.toNNReal t)) (ageDeriv u α) (Set.Ici (α : ℝ))
      (α : ℝ) :=
  hu.hasDerivWithinAt.mono (Set.Ici_subset_Ici.mpr α.coe_nonneg)

/-- Agreement of `ageDeriv u α` with the right-hand `derivWithin ... (Set.Ici (α : ℝ)) (α : ℝ)`. -/
theorem ageDeriv_eq_derivWithin_Ici {u : ℝ≥0 → ℝ} {α : ℝ≥0}
    (hu : DifferentiableWithinAt ℝ (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ)) :
    ageDeriv u α = derivWithin (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici (α : ℝ)) (α : ℝ) :=
  ((hasDerivWithinAt_ageDeriv_Ici hu).derivWithin (uniqueDiffWithinAt_Ici (α : ℝ))).symm

/-- Continuous age differentiability on `CompactAge`: both `u` and `ageDeriv u` descend to
continuous functions on `CompactAge`, and `u ∘ Real.toNNReal` is differentiable on `[0, ∞)`. -/
def IsContAgeDiff (u : ℝ≥0 → ℝ) : Prop :=
  Continuous (fun a : CompactAge ↦ u a.toNNReal) ∧
    (∀ α : ℝ≥0, DifferentiableWithinAt ℝ (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ)) ∧
    Continuous (fun a : CompactAge ↦ ageDeriv u a.toNNReal)

/-- Definitional unfolding of `IsContAgeDiff`. -/
theorem isContAgeDiff_def (u : ℝ≥0 → ℝ) : IsContAgeDiff u =
    (Continuous (fun a : CompactAge ↦ u a.toNNReal) ∧
      (∀ α : ℝ≥0, DifferentiableWithinAt ℝ (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ)) ∧
      Continuous (fun a : CompactAge ↦ ageDeriv u a.toNNReal)) := by rfl

/-- Characterization of `IsContAgeDiff`. -/
@[simp, grind =] theorem isContAgeDiff_iff (u : ℝ≥0 → ℝ) : IsContAgeDiff u ↔
    Continuous (fun a : CompactAge ↦ u a.toNNReal) ∧
      (∀ α : ℝ≥0, DifferentiableWithinAt ℝ (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ)) ∧
      Continuous (fun a : CompactAge ↦ ageDeriv u a.toNNReal) := by rfl

/-- Continuity on `CompactAge` extracted from `IsContAgeDiff`. -/
theorem IsContAgeDiff.continuous {u : ℝ≥0 → ℝ} (hu : IsContAgeDiff u) :
    Continuous (fun a : CompactAge ↦ u a.toNNReal) := hu.1

/-- Differentiability within `[0, ∞)` extracted from `IsContAgeDiff`. -/
theorem IsContAgeDiff.differentiableWithinAt {u : ℝ≥0 → ℝ} (hu : IsContAgeDiff u) (α : ℝ≥0) :
    DifferentiableWithinAt ℝ (fun t : ℝ ↦ u (Real.toNNReal t)) (Set.Ici 0) (α : ℝ) := hu.2.1 α

/-- Continuity of `ageDeriv u` on `CompactAge` extracted from `IsContAgeDiff`. -/
theorem IsContAgeDiff.continuous_ageDeriv {u : ℝ≥0 → ℝ} (hu : IsContAgeDiff u) :
    Continuous (fun a : CompactAge ↦ ageDeriv u a.toNNReal) := hu.2.2

/-- Rational age test function $u_n(\alpha) = \frac{\alpha^2}{1 + n \alpha^3}$. -/
def markTestU (n : ℕ+) (α : ℝ≥0) : ℝ := (α : ℝ) ^ 2 / (1 + (n : ℝ) * (α : ℝ) ^ 3)

/-- Definitional unfolding of `markTestU`. -/
theorem markTestU_def (n : ℕ+) (α : ℝ≥0) :
    markTestU n α = (α : ℝ) ^ 2 / (1 + (n : ℝ) * (α : ℝ) ^ 3) := by rfl

@[simp, grind =] theorem markTestU_zero (n : ℕ+) : markTestU n 0 = 0 := by simp [markTestU_def]

/-- Nonnegativity of `markTestU`. -/
theorem markTestU_nonneg (n : ℕ+) (α : ℝ≥0) : 0 ≤ markTestU n α := by rw [markTestU_def]; positivity

/-- Positivity of `markTestU n α` for `α > 0`. -/
theorem markTestU_pos_of_pos {n : ℕ+} {α : ℝ≥0} (hα : 0 < α) : 0 < markTestU n α := by
  rw [markTestU_def]; have hα' : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα; positivity

private def markTestUReal (n : ℕ+) (t : ℝ) : ℝ :=
  t ^ 2 / (1 + (n : ℝ) * t ^ 3)

private lemma markTestU_real_eq_on_Ici (n : ℕ+) :
    Set.EqOn (fun t : ℝ ↦ markTestU n (Real.toNNReal t)) (markTestUReal n) (Set.Ici 0) :=
  fun t ht ↦ by simp only [markTestU_def, markTestUReal, Real.coe_toNNReal t ht]

private lemma hasDerivAt_markTestUReal (n : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (markTestUReal n) ((2 * t - (n : ℝ) * t ^ 4) / (1 + (n : ℝ) * t ^ 3) ^ 2) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + (n : ℝ) * x ^ 3) (0 + (n : ℝ) * (3 * t ^ 2)) t :=
    (hasDerivAt_const t (1 : ℝ)).add (hpow.const_mul (n : ℝ))
  have hne : 1 + (n : ℝ) * t ^ 3 ≠ 0 := by positivity
  change HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 + (n : ℝ) * x ^ 3)) _ t
  convert hnum.div hden hne using 1; ring

private lemma hasDerivWithinAt_markTestU (n : ℕ+) (α : ℝ≥0) :
    HasDerivWithinAt (fun t : ℝ ↦ markTestU n (Real.toNNReal t))
      ((2 * (α : ℝ) - (n : ℝ) * (α : ℝ) ^ 4) / (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2)
      (Set.Ici 0) (α : ℝ) :=
  (hasDerivAt_markTestUReal n α.coe_nonneg).hasDerivWithinAt.congr
    (markTestU_real_eq_on_Ici n) (markTestU_real_eq_on_Ici n α.coe_nonneg)

/-- Closed-form derivative formula for `markTestU`. -/
theorem ageDeriv_markTestU (n : ℕ+) (α : ℝ≥0) :
    ageDeriv (markTestU n) α =
      (2 * (α : ℝ) - (n : ℝ) * (α : ℝ) ^ 4) / (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2 :=
  (hasDerivWithinAt_markTestU n α).derivWithin (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)

/-- Explicit positive constant for the derivative bound of `markTestU`. -/
def markTestUDerivConst : ℝ := 3

/-- Positivity of `markTestUDerivConst`. -/
theorem markTestUDerivConst_pos : 0 < markTestUDerivConst := by norm_num [markTestUDerivConst]

/-- Uniform derivative bound `|ageDeriv (markTestU n) α| ≤ markTestUDerivConst / n ^ (1/3)`. -/
theorem abs_ageDeriv_markTestU_le (n : ℕ+) (α : ℝ≥0) :
    |ageDeriv (markTestU n) α| ≤ markTestUDerivConst / (n : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [ageDeriv_markTestU, markTestUDerivConst]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hden_pos : 0 < (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hn13_pos]
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) * (α : ℝ)
  have hx_nonneg : 0 ≤ x := mul_nonneg hn13_pos.le α.coe_nonneg
  have hx3 : x ^ 3 = (n : ℝ) * (α : ℝ) ^ 3 := by
    dsimp [x]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hn_pos.le]; norm_num
  have hx4 : x ^ 4 = (n : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (α : ℝ) ^ 4) := by
    calc x ^ 4 = x ^ 3 * x := by ring
      _ = ((n : ℝ) * (α : ℝ) ^ 3) * ((n : ℝ) ^ ((1 : ℝ) / 3) * (α : ℝ)) := by rw [hx3]
      _ = (n : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (α : ℝ) ^ 4) := by ring
  rw [show |2 * (α : ℝ) - (n : ℝ) * (α : ℝ) ^ 4| * (n : ℝ) ^ ((1 : ℝ) / 3) = |2 * x - x ^ 4| by
    rw [← abs_of_pos hn13_pos, ← abs_mul]; congr 1; rw [hx4]; dsimp [x]; ring, ← hx3]
  have hx_le : x ≤ 1 + x ^ 3 := by
    rcases le_or_gt x 1 with h | h
    · linarith [pow_nonneg hx_nonneg 3]
    · have : 1 ≤ x ^ 2 := by nlinarith
      nlinarith
  have h1 : 1 ≤ 1 + x ^ 3 := by linarith [pow_nonneg hx_nonneg 3]
  have h_abs_le : |2 * x - x ^ 4| ≤ 2 * x + x ^ 4 := (abs_sub (2 * x) (x ^ 4)).trans
    (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
  have hx4_le : x ^ 4 ≤ (1 + x ^ 3) ^ 2 := by
    calc x ^ 4 = x * x ^ 3 := by ring
      _ ≤ (1 + x ^ 3) * (1 + x ^ 3) := by gcongr; linarith [pow_nonneg hx_nonneg 3]
      _ = (1 + x ^ 3) ^ 2 := by ring
  nlinarith

/-- `markTestU n` is continuously age differentiable. -/
theorem isContAgeDiff_markTestU (n : ℕ+) : IsContAgeDiff (markTestU n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  refine ⟨continuous_compactAge_iff.mpr ⟨?_, ⟨1, fun α ↦ ?_⟩, ?_⟩,
    fun α ↦ (hasDerivWithinAt_markTestU n α).differentiableWithinAt,
    continuous_compactAge_iff.mpr ⟨?_, ⟨3, fun α ↦ ?_⟩, ?_⟩⟩
  · exact ((NNReal.continuous_coe.pow 2).div (continuous_const.add
      (continuous_const.mul (NNReal.continuous_coe.pow 3))) fun x ↦ ne_of_gt (by positivity))
  · rw [abs_of_nonneg (markTestU_nonneg n α), markTestU_def]
    rcases le_or_gt (α : ℝ) 1 with h | h
    · have : (α : ℝ) ^ 2 ≤ 1 := by nlinarith [α.coe_nonneg]
      exact div_le_one_of_le₀ (by linarith [show 0 ≤ (n : ℝ) * (α : ℝ) ^ 3 by positivity])
        (by positivity)
    · have : (α : ℝ) ^ 2 ≤ (α : ℝ) ^ 3 := by nlinarith
      have : (α : ℝ) ^ 3 ≤ (n : ℝ) * (α : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hn1
      exact div_le_one_of_le₀ (by linarith) (by positivity)
  · rw [markTestU_zero, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Filter.eventually_ge_atTop (Real.toNNReal (ε⁻¹ + 1))] with α hα
    have hα_ge : ε⁻¹ + 1 ≤ (α : ℝ) := by
      have h1 : (Real.toNNReal (ε⁻¹ + 1) : ℝ) ≤ (α : ℝ) := hα
      linarith [Real.le_coe_toNNReal (ε⁻¹ + 1)]
    have hα_pos : 0 < (α : ℝ) := by linarith [inv_pos.mpr hε]
    have h_bound : markTestU n α ≤ (α : ℝ)⁻¹ := by
      rw [markTestU_def, div_le_iff₀ (by positivity)]
      have h1 : (α : ℝ) ^ 2 ≤ (α : ℝ)⁻¹ * ((n : ℝ) * (α : ℝ) ^ 3) := by
        rw [show (α : ℝ)⁻¹ * ((n : ℝ) * (α : ℝ) ^ 3) = (n : ℝ) * (α : ℝ) ^ 2 by field_simp]
        nlinarith
      nlinarith [inv_nonneg.mpr hα_pos.le]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (markTestU_nonneg n α)]
    exact lt_of_le_of_lt h_bound ((inv_lt_comm₀ hα_pos hε).mpr (by linarith))
  · rw [show ageDeriv (markTestU n) = fun α : ℝ≥0 ↦ (2 * (α : ℝ) - (n : ℝ) * (α : ℝ) ^ 4) /
        (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2 from funext (ageDeriv_markTestU n)]
    exact Continuous.div ((continuous_const.mul NNReal.continuous_coe).sub
      (continuous_const.mul (NNReal.continuous_coe.pow 4)))
      ((continuous_const.add (continuous_const.mul (NNReal.continuous_coe.pow 3))).pow 2)
      fun α ↦ ne_of_gt (by positivity)
  · exact (abs_ageDeriv_markTestU_le n α).trans (by
      rw [markTestUDerivConst]
      exact div_le_self (by norm_num) (Real.one_le_rpow hn1 (by norm_num)))
  · rw [show ageDeriv (markTestU n) 0 = 0 by simp [ageDeriv_markTestU], Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop (Real.toNNReal (max 1 (4 / ε)))] with α hα
    have hα_ge : max 1 (4 / ε) ≤ (α : ℝ) := by
      have h1 : (Real.toNNReal (max 1 (4 / ε)) : ℝ) ≤ (α : ℝ) := hα
      linarith [Real.le_coe_toNNReal (max 1 (4 / ε))]
    have hα1 : (1 : ℝ) ≤ (α : ℝ) := (le_max_left _ _).trans hα_ge
    have hα_eps : 4 / ε ≤ (α : ℝ) := (le_max_right _ _).trans hα_ge
    have hα_pos : 0 < (α : ℝ) := by linarith
    have hden_pos : 0 < (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2 := by positivity
    rw [Real.dist_eq, sub_zero, ageDeriv_markTestU, abs_div, abs_of_pos hden_pos]
    have hnum : |2 * (α : ℝ) - (n : ℝ) * (α : ℝ) ^ 4| ≤ 3 * (n : ℝ) * (α : ℝ) ^ 4 := by
      have h_abs := (abs_sub (2 * (α : ℝ)) ((n : ℝ) * (α : ℝ) ^ 4)).trans
        (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      have h1 : (α : ℝ) ≤ (α : ℝ) ^ 2 := by nlinarith
      have h1b : (α : ℝ) ^ 2 ≤ (α : ℝ) ^ 4 := by nlinarith
      have h2 : (α : ℝ) ^ 4 ≤ (n : ℝ) * (α : ℝ) ^ 4 := le_mul_of_one_le_left (by positivity) hn1
      linarith
    have hden_ge : ((n : ℝ) * (α : ℝ) ^ 3) ^ 2 ≤ (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2 := by
      gcongr; linarith
    have h_div_le : |2 * (α : ℝ) - (n : ℝ) * (α : ℝ) ^ 4| / (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2 ≤
        3 / (α : ℝ) := calc
      |2 * (α : ℝ) - (n : ℝ) * (α : ℝ) ^ 4| / (1 + (n : ℝ) * (α : ℝ) ^ 3) ^ 2
          ≤ (3 * (n : ℝ) * (α : ℝ) ^ 4) / ((n : ℝ) * (α : ℝ) ^ 3) ^ 2 := by gcongr
      _ = 3 / ((n : ℝ) * (α : ℝ) ^ 2) := by field_simp
      _ ≤ 3 / (α : ℝ) := by
        have h1 : (α : ℝ) ≤ (α : ℝ) ^ 2 := by nlinarith
        have h2 : (α : ℝ) ^ 2 ≤ (n : ℝ) * (α : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hn1
        gcongr; linarith
    exact lt_of_le_of_lt h_div_le
      (by rw [div_lt_iff₀ hα_pos]; nlinarith [(div_le_iff₀ hε).mp hα_eps])

/-- `markTestU n` is strictly decreasing on `{α : ℝ≥0 | 2 < (n : ℝ) * (α : ℝ) ^ 3}`. -/
theorem strictAntiOn_markTestU (n : ℕ+) :
    StrictAntiOn (markTestU n) {α : ℝ≥0 | 2 < (n : ℝ) * (α : ℝ) ^ 3} := by
  intro α₁ h₁ α₂ h₂ hlt
  have hlt' : (α₁ : ℝ) < (α₂ : ℝ) := by exact_mod_cast hlt
  have hα₁_pos : 0 < (α₁ : ℝ) := by
    by_contra hle; have h0 : (α₁ : ℝ) = 0 := le_antisymm (not_lt.mp hle) α₁.coe_nonneg
    simp only [Set.mem_ofPred_eq, h0] at h₁; linarith
  have hα₂_pos : 0 < (α₂ : ℝ) := lt_trans hα₁_pos hlt'
  have h_prod : (α₁ : ℝ) + (α₂ : ℝ) < (n : ℝ) * (α₁ : ℝ) ^ 2 * (α₂ : ℝ) ^ 2 := by
    have hmul : (α₁ : ℝ) * ((α₁ : ℝ) + (α₂ : ℝ)) <
        (α₁ : ℝ) * ((n : ℝ) * (α₁ : ℝ) ^ 2 * (α₂ : ℝ) ^ 2) := by
      rw [show (α₁ : ℝ) * ((n : ℝ) * (α₁ : ℝ) ^ 2 * (α₂ : ℝ) ^ 2) =
          ((n : ℝ) * (α₁ : ℝ) ^ 3) * (α₂ : ℝ) ^ 2 by ring]
      exact lt_trans (by nlinarith) (mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hα₂_pos))
    exact lt_of_mul_lt_mul_left hmul α₁.coe_nonneg
  rw [markTestU_def, markTestU_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hfac : (α₁ : ℝ) ^ 2 * (1 + (n : ℝ) * (α₂ : ℝ) ^ 3) -
      (α₂ : ℝ) ^ 2 * (1 + (n : ℝ) * (α₁ : ℝ) ^ 3) =
      ((α₂ : ℝ) - (α₁ : ℝ)) * ((n : ℝ) * (α₁ : ℝ) ^ 2 * (α₂ : ℝ) ^ 2 - ((α₁ : ℝ) + (α₂ : ℝ))) := by
    ring
  linarith [mul_pos (sub_pos.mpr hlt') (sub_pos.mpr h_prod)]

/-- Uniform upper bound on `markTestU n α`. -/
theorem markTestU_le (n : ℕ+) (α : ℝ≥0) :
    markTestU n α ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) / (3 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  rw [markTestU_def]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) * (α : ℝ)
  have hx3 : x ^ 3 = (n : ℝ) * (α : ℝ) ^ 3 := by
    dsimp [x]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hn_pos.le]; norm_num
  have hx2 : x ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) * (α : ℝ) ^ 2 := by
    dsimp [x]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 2,
      ← Real.rpow_mul hn_pos.le]; norm_num
  have h2_cube : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_cube : (3 * x ^ 2) ^ 3 ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3) * (1 + x ^ 3)) ^ 3 := by
    calc (3 * x ^ 2) ^ 3 = 27 * (x ^ 3) ^ 2 := by ring
      _ ≤ 4 * (1 + x ^ 3) ^ 3 := by
        have : 4 * (1 + x ^ 3) ^ 3 - 27 * (x ^ 3) ^ 2 = (4 * x ^ 3 + 1) * (x ^ 3 - 2) ^ 2 := by
          ring
        linarith [show 0 ≤ (4 * x ^ 3 + 1) * (x ^ 3 - 2) ^ 2 by positivity]
      _ = ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 * (1 + x ^ 3) ^ 3 := by rw [h2_cube]
      _ = ((2 : ℝ) ^ ((2 : ℝ) / 3) * (1 + x ^ 3)) ^ 3 := (mul_pow _ _ 3).symm
  have h_core : 3 * x ^ 2 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 + x ^ 3) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp h_cube
  rw [hx2, hx3] at h_core; linarith

/-- Strictly increasing sequence of nonnegative exponents $\sigma_k \uparrow \bar{\sigma}$ with
$\sigma_1 = 0$. -/
@[ext] structure AgeExponentSeq where
  /-- Sequence of exponents indexed by `ℕ+`. -/
  seq : ℕ+ → ℝ
  /-- Finite limit $\bar{\sigma}$ of the sequence. -/
  upper : ℝ
  /-- Initial value $\sigma_1 = 0$. -/
  seq_one : seq 1 = 0
  /-- Strict monotonicity of the sequence. -/
  strictMono : StrictMono seq
  /-- Convergence of `seq` to `upper`. -/
  tendsto_upper : Filter.Tendsto seq Filter.atTop (𝓝 upper)

/-- Function coercion evaluating an `AgeExponentSeq` at index `k : ℕ+`. -/
instance : CoeFun AgeExponentSeq (fun _ ↦ ℕ+ → ℝ) := ⟨AgeExponentSeq.seq⟩

@[simp] theorem AgeExponentSeq.coe_mk (s : ℕ+ → ℝ) (u : ℝ) (h1 hm ht) (k : ℕ+) :
    (AgeExponentSeq.mk s u h1 hm ht : ℕ+ → ℝ) k = s k := by rfl

@[simp] theorem seq_one' (σ : AgeExponentSeq) : σ 1 = 0 := σ.seq_one

/-- Every term of `AgeExponentSeq` is nonnegative. -/
theorem seq_nonneg (σ : AgeExponentSeq) (k : ℕ+) : 0 ≤ σ k := by
  simpa [σ.seq_one] using σ.strictMono.monotone (show (1 : ℕ+) ≤ k from Nat.succ_le_of_lt k.pos)

/-- Every term of `AgeExponentSeq` is strictly below `σ.upper`. -/
theorem seq_lt_upper (σ : AgeExponentSeq) (k : ℕ+) : σ k < σ.upper :=
  lt_of_lt_of_le (σ.strictMono (Nat.lt_succ_self (k : ℕ)))
    (σ.strictMono.monotone.ge_of_tendsto σ.tendsto_upper (k + 1))

/-- The limiting exponent `σ.upper` is strictly positive. -/
theorem upper_pos (σ : AgeExponentSeq) : 0 < σ.upper := by
  simpa [σ.seq_one] using seq_lt_upper σ 1

/-- Canonical example of an `AgeExponentSeq`: $\sigma_k = 1 - k^{-1}$ with limit $1$. -/
def canonicalAgeExponentSeq : AgeExponentSeq where
  seq k := 1 - (k : ℝ)⁻¹
  upper := 1
  seq_one := by norm_num
  strictMono := fun a b hab ↦ by
    have ha : (0 : ℝ) < a := Nat.cast_pos.mpr a.pos
    have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith [inv_strictAnti₀ ha hab']
  tendsto_upper := by
    have h_pnat : Filter.Tendsto (fun k : ℕ+ ↦ (k : ℕ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun m ↦
        ⟨⟨m + 1, Nat.succ_pos _⟩, fun k hk ↦ le_trans (Nat.le_succ m) hk⟩
    simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h_pnat))

/-- Default `AgeExponentSeq` instance via `canonicalAgeExponentSeq`. -/
instance : Inhabited AgeExponentSeq := ⟨canonicalAgeExponentSeq⟩

/-- Exponential age test function $w_{k,n}(\alpha) = \exp(-\sigma_k u_n(\alpha))$. -/
def markTestW (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) : ℝ :=
  Real.exp (-σ k * markTestU n α)

/-- Definitional unfolding of `markTestW`. -/
theorem markTestW_def (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) :
    markTestW σ k n α = Real.exp (-σ k * markTestU n α) := by rfl

@[simp, grind =] theorem markTestW_zero (σ : AgeExponentSeq) (k n : ℕ+) :
    markTestW σ k n 0 = 1 := by simp [markTestW_def]

@[simp, grind =] theorem markTestW_one_left (σ : AgeExponentSeq) (n : ℕ+) (α : ℝ≥0) :
    markTestW σ 1 n α = 1 := by simp [markTestW_def]

/-- Positivity of `markTestW`. -/
theorem markTestW_pos (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) :
    0 < markTestW σ k n α := Real.exp_pos _

/-- Upper bound `markTestW σ k n α ≤ 1`. -/
theorem markTestW_le_one (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) : markTestW σ k n α ≤ 1 := by
  rw [markTestW_def, Real.exp_le_one_iff]
  nlinarith [seq_nonneg σ k, markTestU_nonneg n α]

/-- Uniform positive lower bound on `markTestW σ k n α`. -/
theorem markTestW_ge (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) :
    Real.exp (-σ.upper * (2 : ℝ) ^ ((2 : ℝ) / 3) / 3) ≤ markTestW σ k n α := by
  rw [markTestW_def, Real.exp_le_exp]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  have hn23 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
  have hu_le : markTestU n α ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) / 3 := (markTestU_le n α).trans (by
    calc (2 : ℝ) ^ ((2 : ℝ) / 3) / (3 * (n : ℝ) ^ ((2 : ℝ) / 3))
        ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) / (3 * 1) := by gcongr
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) / 3 := by ring)
  linarith [mul_le_mul (seq_lt_upper σ k).le hu_le (markTestU_nonneg n α) (upper_pos σ).le]

private lemma hasDerivWithinAt_markTestW (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) :
    HasDerivWithinAt (fun t : ℝ ↦ markTestW σ k n (Real.toNNReal t))
      (-σ k * ageDeriv (markTestU n) α * markTestW σ k n α) (Set.Ici 0) (α : ℝ) := by
  have hu := (hasDerivWithinAt_markTestU n α).const_mul (-σ k)
  rw [← ageDeriv_markTestU n α] at hu
  simpa [markTestW_def, neg_mul, mul_comm, mul_left_comm, mul_assoc] using hu.exp

/-- Closed-form derivative formula for `markTestW`. -/
theorem ageDeriv_markTestW (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) :
    ageDeriv (markTestW σ k n) α = -σ k * ageDeriv (markTestU n) α * markTestW σ k n α :=
  (hasDerivWithinAt_markTestW σ k n α).derivWithin (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)

/-- `markTestW σ k n` is continuously age differentiable. -/
theorem isContAgeDiff_markTestW (σ : AgeExponentSeq) (k n : ℕ+) :
    IsContAgeDiff (markTestW σ k n) := by
  have hU := isContAgeDiff_markTestU n
  refine ⟨Real.continuous_exp.comp (continuous_const.mul hU.1),
    fun α ↦ (hasDerivWithinAt_markTestW σ k n α).differentiableWithinAt, ?_⟩
  rw [show (fun a : CompactAge ↦ ageDeriv (markTestW σ k n) a.toNNReal) = fun a : CompactAge ↦
      -σ k * ageDeriv (markTestU n) a.toNNReal * markTestW σ k n a.toNNReal from
    funext fun a ↦ ageDeriv_markTestW σ k n a.toNNReal]
  exact (continuous_const.mul hU.2.2).mul (Real.continuous_exp.comp (continuous_const.mul hU.1))

/-- Bound on the age derivative of `markTestW`:
$|w'_{k,n}(\alpha)| \le \frac{\bar{\sigma} c}{n^{1/3}} w_{k,n}(\alpha)$. -/
theorem abs_ageDeriv_markTestW_le (σ : AgeExponentSeq) (k n : ℕ+) (α : ℝ≥0) :
    |ageDeriv (markTestW σ k n) α| ≤
      (σ.upper * markTestUDerivConst / (n : ℝ) ^ ((1 : ℝ) / 3)) * markTestW σ k n α := by
  rw [ageDeriv_markTestW, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (seq_nonneg σ k), abs_of_pos (markTestW_pos σ k n α)]
  have h1 := mul_le_mul (seq_lt_upper σ k).le (abs_ageDeriv_markTestU_le n α) (abs_nonneg _)
    (upper_pos σ).le
  exact (mul_le_mul_of_nonneg_right h1 (markTestW_pos σ k n α).le).trans_eq (by ring)

private lemma hasDerivAt_markTestW_deriv_real (σ : AgeExponentSeq) (k n : ℕ+) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt
      (fun x : ℝ ↦ -σ k * ((2 * x - (n : ℝ) * x ^ 4) / (1 + (n : ℝ) * x ^ 3) ^ 2) *
        Real.exp (-σ k * markTestUReal n x))
      ((-σ k * (2 * (1 - 7 * (n : ℝ) * t ^ 3 + ((n : ℝ) * t ^ 3) ^ 2) /
        (1 + (n : ℝ) * t ^ 3) ^ 3) +
        (σ k * ((2 * t - (n : ℝ) * t ^ 4) / (1 + (n : ℝ) * t ^ 3) ^ 2)) ^ 2) *
        Real.exp (-σ k * markTestUReal n t)) t := by
  have hden_ne : 1 + (n : ℝ) * t ^ 3 ≠ 0 := by positivity
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-σ k * markTestUReal n x))
      ((-σ k * ((2 * t - (n : ℝ) * t ^ 4) / (1 + (n : ℝ) * t ^ 3) ^ 2)) *
        Real.exp (-σ k * markTestUReal n t)) t := by
    simpa [mul_comm] using ((hasDerivAt_markTestUReal n ht).const_mul (-σ k)).exp
  have hx1 : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) t := (hasDerivAt_id t).const_mul 2
  have hp4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x - (n : ℝ) * x ^ 4)
      (2 * 1 - (n : ℝ) * (4 * t ^ 3)) t := hx1.sub (hp4.const_mul (n : ℝ))
  have hden2 : HasDerivAt (fun x : ℝ ↦ (1 + (n : ℝ) * x ^ 3) ^ 2)
      (2 * (1 + (n : ℝ) * t ^ 3) ^ 1 * (0 + (n : ℝ) * (3 * t ^ 2))) t :=
    ((hasDerivAt_const t (1 : ℝ)).add (hp3.const_mul (n : ℝ))).pow 2
  have hu'' : HasDerivAt (fun x : ℝ ↦ (2 * x - (n : ℝ) * x ^ 4) / (1 + (n : ℝ) * x ^ 3) ^ 2)
      (2 * (1 - 7 * (n : ℝ) * t ^ 3 + ((n : ℝ) * t ^ 3) ^ 2) / (1 + (n : ℝ) * t ^ 3) ^ 3) t := by
    convert hnum.div hden2 (pow_ne_zero 2 hden_ne) using 1; field_simp [hden_ne]; ring
  convert (hu''.const_mul (-σ k)).mul hexp using 1; ring

/-- Uniform Lipschitz bound on the age derivative of `markTestW σ k n` across all `k, n`. -/
theorem exists_markTestW_ageDeriv_lipschitz (σ : AgeExponentSeq) :
    ∃ C > 0, ∀ (k n : ℕ+) (α β : ℝ≥0),
      |ageDeriv (markTestW σ k n) α - ageDeriv (markTestW σ k n) β| ≤ C * |(α : ℝ) - (β : ℝ)| := by
  have hC_pos : 0 < 6 * σ.upper + 9 * σ.upper ^ 2 :=
    add_pos (mul_pos (by norm_num) (upper_pos σ))
      (mul_pos (by norm_num) (sq_pos_of_pos (upper_pos σ)))
  refine ⟨6 * σ.upper + 9 * σ.upper ^ 2, hC_pos, fun k n α β ↦ ?_⟩
  let f : ℝ → ℝ := fun x ↦ -σ k * ((2 * x - (n : ℝ) * x ^ 4) / (1 + (n : ℝ) * x ^ 3) ^ 2) *
    Real.exp (-σ k * markTestUReal n x)
  let f' : ℝ → ℝ := fun x ↦ (-σ k * (2 * (1 - 7 * (n : ℝ) * x ^ 3 + ((n : ℝ) * x ^ 3) ^ 2) /
      (1 + (n : ℝ) * x ^ 3) ^ 3) + (σ k * ((2 * x - (n : ℝ) * x ^ 4) /
        (1 + (n : ℝ) * x ^ 3) ^ 2)) ^ 2) * Real.exp (-σ k * markTestUReal n x)
  have hf_eq : ∀ γ : ℝ≥0, ageDeriv (markTestW σ k n) γ = f (γ : ℝ) := fun γ ↦ by
    rw [ageDeriv_markTestW, ageDeriv_markTestU, markTestW_def, markTestU_def]; rfl
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ici 0) x := fun x hx ↦
    (hasDerivAt_markTestW_deriv_real σ k n hx).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ici (0 : ℝ), ‖f' x‖ ≤ 6 * σ.upper + 9 * σ.upper ^ 2 := by
    intro x (hx : 0 ≤ x); rw [Real.norm_eq_abs]
    have h_u'_bound : |(2 * x - (n : ℝ) * x ^ 4) / (1 + (n : ℝ) * x ^ 3) ^ 2| ≤ 3 := by
      have h1 := abs_ageDeriv_markTestU_le n (Real.toNNReal x)
      rw [ageDeriv_markTestU, Real.coe_toNNReal x hx, markTestUDerivConst] at h1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
      exact h1.trans (div_le_self (by norm_num) (Real.one_le_rpow hn1 (by norm_num)))
    have h_u''_bound : |2 * (1 - 7 * ((n : ℝ) * x ^ 3) + ((n : ℝ) * x ^ 3) ^ 2) /
        (1 + (n : ℝ) * x ^ 3) ^ 3| ≤ 6 := by
      set y : ℝ := (n : ℝ) * x ^ 3
      have hy_nn : 0 ≤ y := by positivity
      have hden_pos : 0 < (1 + y) ^ 3 := by positivity
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have h_abs : |2 * (1 - 7 * y + y ^ 2)| ≤ 2 * (1 + 7 * y + y ^ 2) := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have h17 : |1 - 7 * y| ≤ 1 + 7 * y := (abs_sub 1 (7 * y)).trans
          (by rw [abs_of_nonneg zero_le_one, abs_of_nonneg (by positivity)])
        linarith [abs_add_le (1 - 7 * y) (y ^ 2),
          show |y ^ 2| = y ^ 2 from abs_of_nonneg (sq_nonneg y)]
      have h_poly : 2 * (1 + 7 * y + y ^ 2) ≤ 6 * (1 + y) ^ 3 := by
        have : 6 * (1 + y) ^ 3 - 2 * (1 + 7 * y + y ^ 2) = 4 + 4 * y + 16 * y ^ 2 + 6 * y ^ 3 := by
          ring
        nlinarith [sq_nonneg y, pow_nonneg hy_nn 3]
      exact h_abs.trans h_poly
    have h_exp_le : Real.exp (-σ k * markTestUReal n x) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have hσ := seq_nonneg σ k
      have hu : 0 ≤ markTestUReal n x := by dsimp [markTestUReal]; positivity
      nlinarith
    have hσ_le := (seq_lt_upper σ k).le; have hσ_nn := seq_nonneg σ k
    have h_term1 : |-σ k * (2 * (1 - 7 * ((n : ℝ) * x ^ 3) + ((n : ℝ) * x ^ 3) ^ 2) /
        (1 + (n : ℝ) * x ^ 3) ^ 3)| ≤ 6 * σ.upper := by
      rw [abs_mul, abs_neg, abs_of_nonneg hσ_nn]
      exact (mul_le_mul hσ_le h_u''_bound (abs_nonneg _) (upper_pos σ).le).trans_eq (mul_comm _ _)
    have h_term2 : |(σ k * ((2 * x - (n : ℝ) * x ^ 4) / (1 + (n : ℝ) * x ^ 3) ^ 2)) ^ 2| ≤
        9 * σ.upper ^ 2 := by
      have h_in : |σ k * ((2 * x - (n : ℝ) * x ^ 4) / (1 + (n : ℝ) * x ^ 3) ^ 2)| ≤
          3 * σ.upper := by
        rw [abs_mul, abs_of_nonneg hσ_nn]
        exact (mul_le_mul hσ_le h_u'_bound (abs_nonneg _) (upper_pos σ).le).trans_eq (mul_comm _ _)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h_in 2).trans_eq (by ring)
    dsimp [f']; rw [show 7 * (n : ℝ) * x ^ 3 = 7 * ((n : ℝ) * x ^ 3) by ring, abs_mul]
    exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add h_term1 h_term2))
      (by rw [abs_of_pos (Real.exp_pos _)]; exact h_exp_le) (abs_nonneg _) hC_pos.le).trans_eq
      (mul_one _)
  simpa [hf_eq α, hf_eq β, Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (show (β : ℝ) ∈ Set.Ici (0 : ℝ) from β.coe_nonneg)
      (show (α : ℝ) ∈ Set.Ici (0 : ℝ) from α.coe_nonneg)

/-! ### Spatial test sequences and elementary compound test functions -/

/-- Countable sequence of continuous compactly supported spatial test functions
$v_s : X \to [0, 1)$. -/
@[ext] structure SpatialTestSeq (X : Type*) [TopologicalSpace X] where
  /-- Underlying sequence of spatial test functions indexed by `ℕ+`. -/
  seq : ℕ+ → X → ℝ
  /-- Continuity of each spatial test function. -/
  continuous_seq : ∀ s : ℕ+, Continuous (seq s)
  /-- Compact support of each spatial test function. -/
  hasCompactSupport_seq : ∀ s : ℕ+, HasCompactSupport (seq s)
  /-- Nonnegativity $0 \le v_s(x)$. -/
  seq_nonneg : ∀ (s : ℕ+) (x : X), 0 ≤ seq s x
  /-- Strict upper bound $v_s(x) < 1$. -/
  seq_lt_one : ∀ (s : ℕ+) (x : X), seq s x < 1

/-- Function coercion evaluating a `SpatialTestSeq` at index `s : ℕ+` and point `x : X`. -/
instance {X : Type*} [TopologicalSpace X] : CoeFun (SpatialTestSeq X) (fun _ ↦ ℕ+ → X → ℝ) :=
  ⟨SpatialTestSeq.seq⟩

@[simp] theorem SpatialTestSeq.coe_mk {X : Type*} [TopologicalSpace X] (f : ℕ+ → X → ℝ)
    (hc hk h0 h1) (s : ℕ+) (x : X) :
    (SpatialTestSeq.mk f hc hk h0 h1 : ℕ+ → X → ℝ) s x = f s x := by rfl

/-- Elementary compound test function $g_{s,k,n}(x, \alpha) = v_s(x) w_{k,n}(\alpha)$. -/
def compoundTestG {X : Type*} [TopologicalSpace X] (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (s k n : ℕ+) (x : X) (α : ℝ≥0) : ℝ :=
  v s x * markTestW σ k n α

/-- Definitional unfolding of `compoundTestG`. -/
theorem compoundTestG_def {X : Type*} [TopologicalSpace X] (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) (s k n : ℕ+) (x : X) (α : ℝ≥0) :
    compoundTestG v σ s k n x α = v s x * markTestW σ k n α := by rfl

@[simp, grind =] theorem compoundTestG_zero {X : Type*} [TopologicalSpace X]
    (v : SpatialTestSeq X) (σ : AgeExponentSeq) (s k n : ℕ+) (x : X) :
    compoundTestG v σ s k n x 0 = v s x := by simp [compoundTestG_def]

/-- Nonnegativity of `compoundTestG`. -/
theorem compoundTestG_nonneg {X : Type*} [TopologicalSpace X] (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) (s k n : ℕ+) (x : X) (α : ℝ≥0) :
    0 ≤ compoundTestG v σ s k n x α :=
  mul_nonneg (v.seq_nonneg s x) (markTestW_pos σ k n α).le

/-- Strict upper bound `compoundTestG v σ s k n x α < 1`. -/
theorem compoundTestG_lt_one {X : Type*} [TopologicalSpace X] (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) (s k n : ℕ+) (x : X) (α : ℝ≥0) :
    compoundTestG v σ s k n x α < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right (v.seq_nonneg s x) (markTestW_le_one σ k n α))
    (v.seq_lt_one s x)

/-- Monotonicity comparison $g_{s,k,n}(x, \alpha) \le g_{s,k,n}(x, 0)$. -/
theorem compoundTestG_le_zero {X : Type*} [TopologicalSpace X] (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) (s k n : ℕ+) (x : X) (α : ℝ≥0) :
    compoundTestG v σ s k n x α ≤ compoundTestG v σ s k n x 0 := by
  rw [compoundTestG_def, compoundTestG_zero]
  exact mul_le_of_le_one_right (v.seq_nonneg s x) (markTestW_le_one σ k n α)

end

end Papers.arxiv_2112_04992
