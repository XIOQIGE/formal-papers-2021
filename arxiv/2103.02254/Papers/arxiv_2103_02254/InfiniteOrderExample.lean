/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02254.FiniteOrderExamples

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-!
# Section 7.2 and Theorem 1.5 — Infinite-Order Example with Zero Escaping Dimension

Formalization of Section 7.2 (`Theorem 7.6` / `\label{prop ex2}`) and Section 1 (`Theorem 1.5` /
`\label{theo examples}`) of Volker Mayer and Mariusz Urbański, *The exact value of Hausdorff
dimension of escaping sets of class $\mathcal{B}$ meromorphic functions* (`arXiv:2103.02254`,
`main.tex`), built on
`Papers.«arxiv-2103.02254».FiniteOrderExamples`.

## Main declarations

* `Papers.«arxiv-2103.02254».infOrderPole`, `Papers.«arxiv-2103.02254».infOrderCoeff`,
  `Papers.«arxiv-2103.02254».infOrderExample`, `Papers.«arxiv-2103.02254».infOrderGoodSet`
* `Papers.«arxiv-2103.02254».infOrder_separation` (`\label{39}`)
* `Papers.«arxiv-2103.02254».infOrderExample_norm_le_two`,
  `Papers.«arxiv-2103.02254».infOrderExample_criticalPoints_subset`,
  `Papers.«arxiv-2103.02254».infOrderExample_classB_and_no_av`
* `Papers.«arxiv-2103.02254».nevanlinnaOrder_infOrderExample`,
  `Papers.«arxiv-2103.02254».poleSeriesCriticalExponent_infOrderExample`
* `Papers.«arxiv-2103.02254».theorem7_6`, `Papers.«arxiv-2103.02254».theorem1_5`

## Source correspondence

Corresponds to `main.tex`:
* Section 7.2 (`\label{120210222}`, `\label{39}`, `Theorem 7.6` / `\label{prop ex2}`):
  `infOrderExample`, `infOrder_separation`, `theorem7_6`.
* Section 1 (`Theorem 1.5` / `\label{theo examples}`, lines 557–562): `theorem1_5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric OnePoint Real Set Topology ValueDistribution
open scoped ENNReal NNReal Topology

/-! ### Section 1: Poles, Coefficients, Series, and Elementary Estimates -/

section InfOrderBasics

/-- Pole $a_j := \log j \in \mathbb{C}$ of the infinite-order example in Section 7.2. -/
noncomputable def infOrderPole (j : ℕ) : ℂ := (Real.log j : ℂ)

/-- Definitional formula for `infOrderPole`. -/
theorem infOrderPole_def (j : ℕ) : infOrderPole j = (Real.log j : ℂ) := by rfl

/-- Coefficient $b_j := e^{-j}$ of the infinite-order example in Section 7.2. -/
noncomputable def infOrderCoeff (j : ℕ) : ℝ := Real.exp (-(j : ℝ))

/-- Definitional formula for `infOrderCoeff`. -/
theorem infOrderCoeff_def (j : ℕ) : infOrderCoeff j = Real.exp (-(j : ℝ)) := by rfl

/-- Every `infOrderCoeff j` is strictly positive. -/
theorem infOrderCoeff_pos (j : ℕ) : 0 < infOrderCoeff j := Real.exp_pos _

/-- The infinite-order meromorphic example $f(z) := \sum_{j \ge 8} e^{-j} / (z - \log j)$
(`main.tex:1578–1580`, `\label{120210222}`). -/
noncomputable def infOrderExample (z : ℂ) : ℂ :=
  ∑' j : ℕ, (infOrderCoeff (j + 8) : ℂ) / (z - infOrderPole (j + 8))

/-- Definitional formula for `infOrderExample`. -/
theorem infOrderExample_def (z : ℂ) :
    infOrderExample z =
      ∑' j : ℕ, (infOrderCoeff (j + 8) : ℂ) / (z - infOrderPole (j + 8)) := by rfl

/-- The good region $\mathcal{U} := \bigcap_{j \ge 8} \mathbb{D}(a_j, b_j)^c$ outside all pole
disks of `infOrderExample`. -/
noncomputable def infOrderGoodSet : Set ℂ :=
  ⋂ j : ℕ, (Metric.ball (infOrderPole (j + 8)) (infOrderCoeff (j + 8)))ᶜ

/-- Definitional formula for `infOrderGoodSet`. -/
theorem infOrderGoodSet_def :
    infOrderGoodSet =
      ⋂ j : ℕ, (Metric.ball (infOrderPole (j + 8)) (infOrderCoeff (j + 8)))ᶜ := by rfl

/-- Membership characterization for `infOrderGoodSet`. -/
@[simp, grind =]
theorem mem_infOrderGoodSet_iff {z : ℂ} :
    z ∈ infOrderGoodSet ↔ ∀ j : ℕ, infOrderCoeff (j + 8) ≤ ‖z - infOrderPole (j + 8)‖ := by
  simp [infOrderGoodSet, Metric.mem_ball, dist_eq_norm]

/-- `infOrderPole` is injective on `j ≥ 1`. -/
theorem infOrderPole_injective_of_pos {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : infOrderPole j = infOrderPole k) : j = k :=
  Nat.cast_injective <| (Real.log_injOn_pos (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hk))
    (Complex.ofReal_injective h)

/-- For `j ≥ 1`, `‖infOrderPole j‖ = Real.log j`. -/
theorem norm_infOrderPole {j : ℕ} (hj : 1 ≤ j) : ‖infOrderPole j‖ = Real.log j := by
  have h1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  rw [infOrderPole_def, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg h1)]

/-- For `j ≥ 8`, `1 < Real.log j`. -/
theorem one_lt_log_of_ge_eight {j : ℕ} (hj : 8 ≤ j) : 1 < Real.log (j : ℝ) := by
  have he : Real.exp 1 < (j : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (8 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he

/-- For `j ≥ 8`, `infOrderPole j ≠ 0`. -/
theorem infOrderPole_ne_zero {j : ℕ} (hj : 8 ≤ j) : infOrderPole j ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_infOrderPole (by omega)]; linarith [one_lt_log_of_ge_eight hj])

/-- **Separation estimate `(7.2)` (`main.tex:1597–1600`, `\label{39}`).** If `j, k ≥ 8` with
`k ≠ j` and `z ∈ Metric.ball (infOrderPole j) (1 / (3 * j))`, then
`1 / (3 * k) ≤ ‖z - infOrderPole k‖`. -/
theorem infOrder_separation {j k : ℕ} (hj : 8 ≤ j) (hk : 8 ≤ k) (hjk : k ≠ j) {z : ℂ}
    (hz : z ∈ Metric.ball (infOrderPole j) (1 / (3 * (j : ℝ)))) :
    1 / (3 * (k : ℝ)) ≤ ‖z - infOrderPole k‖ := by
  have hz_lt : ‖z - infOrderPole j‖ < 1 / (3 * (j : ℝ)) := mem_ball_iff_norm.mp hz
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have htri : |Real.log (k : ℝ) - Real.log (j : ℝ)| - ‖z - infOrderPole j‖ ≤
      ‖z - infOrderPole k‖ := by
    have h1 := norm_sub_norm_le (infOrderPole k - infOrderPole j) (z - infOrderPole j)
    have h2 : (infOrderPole k - infOrderPole j) - (z - infOrderPole j) = infOrderPole k - z := by
      ring
    rw [h2, norm_sub_rev (infOrderPole k) z] at h1
    have h3 : ‖infOrderPole k - infOrderPole j‖ = |Real.log (k : ℝ) - Real.log (j : ℝ)| := by
      rw [infOrderPole_def, infOrderPole_def, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    linarith
  have hstep_log : ∀ n : ℕ, 1 ≤ n → 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) hn_pos)
    rw [Real.log_div (by positivity) hn_pos.ne', inv_div] at h2
    have h3 : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by field_simp; ring
    linarith
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hkp1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
    have hlog_ge : 1 / ((k : ℝ) + 1) ≤ Real.log (j : ℝ) - Real.log (k : ℝ) := by
      have h1 : Real.log ((k : ℝ) + 1) ≤ Real.log (j : ℝ) := Real.log_le_log (by positivity) hkp1
      linarith [hstep_log k (by omega)]
    have habs : Real.log (j : ℝ) - Real.log (k : ℝ) ≤ |Real.log (k : ℝ) - Real.log (j : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h1 : 1 / (3 * (j : ℝ)) ≤ 1 / (3 * ((k : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (3 * (k : ℝ)) ≤ 2 / (3 * ((k : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.one_le_cast (α := ℝ).mpr (show 1 ≤ k by omega)]
    have h3 : 2 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    linarith
  · have hjp1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
    have hlog_ge : 1 / ((j : ℝ) + 1) ≤ Real.log (k : ℝ) - Real.log (j : ℝ) := by
      have h1 : Real.log ((j : ℝ) + 1) ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hjp1
      linarith [hstep_log j (by omega)]
    have h1 : 1 / (3 * (k : ℝ)) ≤ 1 / (3 * (j : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 2 / (3 * (j : ℝ)) ≤ 1 / ((j : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
      linarith
    have h3 : 2 / (3 * (j : ℝ)) = 1 / (3 * (j : ℝ)) + 1 / (3 * (j : ℝ)) := by ring
    linarith [le_abs_self (Real.log (k : ℝ) - Real.log (j : ℝ))]

private lemma infOrder_sq_term_le_geom (j : ℕ) :
    ((j + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (j + 8) ≤ 64 * Real.exp (-8) * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp [infOrderCoeff]; norm_num
  | succ n ih =>
    have he : (2.6 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have hstep : ((n + 1 + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (n + 1 + 8) ≤
        (1 / 2 : ℝ) * (((n + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (n + 8)) := by
      rw [infOrderCoeff_def, infOrderCoeff_def]
      have hexp : Real.exp (-((n + 1 + 8 : ℕ) : ℝ)) =
          (Real.exp 1)⁻¹ * Real.exp (-((n + 8 : ℕ) : ℝ)) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp]
      have hratio : ((n + 1 + 8 : ℕ) : ℝ) ^ 2 * (Real.exp 1)⁻¹ ≤
          (1 / 2 : ℝ) * ((n + 8 : ℕ) : ℝ) ^ 2 := by
        have h1 : 2 * ((n + 1 + 8 : ℕ) : ℝ) ^ 2 ≤ (2.6 : ℝ) * ((n + 8 : ℕ) : ℝ) ^ 2 := by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast; nlinarith
        have h2 := h1.trans (mul_le_mul_of_nonneg_right he.le (by positivity))
        rw [mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith
      have hmul := mul_le_mul_of_nonneg_right hratio (Real.exp_pos (-((n + 8 : ℕ) : ℝ))).le
      linarith
    calc ((n + 1 + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (n + 1 + 8)
        ≤ (1 / 2 : ℝ) * (((n + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (n + 8)) := hstep
      _ ≤ (1 / 2 : ℝ) * (64 * Real.exp (-8) * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 64 * Real.exp (-8) * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma infOrder_nine_sum_sq_le_one :
    Summable (fun j : ℕ ↦ ((j + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (j + 8)) ∧
      9 * ∑' j : ℕ, ((j + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (j + 8) ≤ 1 := by
  have hgeom : Summable (fun j : ℕ ↦ 64 * Real.exp (-8) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : Summable (fun j : ℕ ↦ ((j + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (j + 8)) :=
    hgeom.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (infOrderCoeff_pos _).le)
      infOrder_sq_term_le_geom
  refine ⟨hsum, ?_⟩
  have hsum_geom : ∑' j : ℕ, 64 * Real.exp (-8) * (1 / 2 : ℝ) ^ j = 128 * Real.exp (-8) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hle := (hsum.tsum_le_tsum infOrder_sq_term_le_geom hgeom).trans_eq hsum_geom
  have he8 : (1152 : ℝ) ≤ Real.exp 8 := by
    have h2 : (2.6 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.trans' (by norm_num)).le 8
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
    linarith [show (1152 : ℝ) ≤ (2.6 : ℝ) ^ 8 by norm_num]
  have hexp_le : 9 * (128 * Real.exp (-8)) ≤ 1 := by
    rw [Real.exp_neg, show 9 * (128 * (Real.exp 8)⁻¹) = 1152 * (Real.exp 8)⁻¹ by ring,
      mul_inv_le_iff₀ (Real.exp_pos 8)]
    linarith
  linarith

private lemma infOrder_three_sum_le_one :
    Summable (fun j : ℕ ↦ ((j + 8 : ℕ) : ℝ) * infOrderCoeff (j + 8)) ∧
      3 * ∑' j : ℕ, ((j + 8 : ℕ) : ℝ) * infOrderCoeff (j + 8) ≤ 1 := by
  obtain ⟨hsum2, hle2⟩ := infOrder_nine_sum_sq_le_one
  have hpt : ∀ j : ℕ, ((j + 8 : ℕ) : ℝ) * infOrderCoeff (j + 8) ≤
      3 * (((j + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (j + 8)) := fun j ↦ by
    have hk : (1 : ℝ) ≤ ((j + 8 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have h1 : ((j + 8 : ℕ) : ℝ) ≤ 3 * ((j + 8 : ℕ) : ℝ) ^ 2 := by nlinarith
    calc ((j + 8 : ℕ) : ℝ) * infOrderCoeff (j + 8)
        ≤ (3 * ((j + 8 : ℕ) : ℝ) ^ 2) * infOrderCoeff (j + 8) :=
          mul_le_mul_of_nonneg_right h1 (infOrderCoeff_pos _).le
      _ = 3 * (((j + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (j + 8)) := by ring
  have hsum1 := (hsum2.mul_left 3).of_nonneg_of_le
    (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (infOrderCoeff_pos _).le) hpt
  have htsum := hsum1.tsum_le_tsum hpt (hsum2.mul_left 3)
  rw [tsum_mul_left] at htsum
  exact ⟨hsum1, by linarith⟩

private lemma infOrderCoeff_lt_inv_three_mul {j : ℕ} (hj : 8 ≤ j) :
    infOrderCoeff j < 1 / (3 * (j : ℝ)) := by
  obtain ⟨hsum2, hle2⟩ := infOrder_nine_sum_sq_le_one
  have hk_term : (j : ℝ) ^ 2 * infOrderCoeff j ≤
      ∑' n : ℕ, ((n + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (n + 8) := by
    simpa [Nat.sub_add_cancel hj] using
      hsum2.le_tsum (j - 8) fun _ _ ↦ mul_nonneg (sq_nonneg _) (infOrderCoeff_pos _).le
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge8 : (8 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [infOrderCoeff_pos j]

private lemma infOrder_ball_disjoint :
    (Set.univ : Set ℕ).PairwiseDisjoint
      (fun j ↦ Metric.ball (infOrderPole (j + 8)) (infOrderCoeff (j + 8))) := by
  intro j _ k _ hjk
  change Disjoint _ _; rw [Set.disjoint_left]
  intro z hzj hzk
  have hzj' : z ∈ Metric.ball (infOrderPole (j + 8)) (1 / (3 * ((j + 8 : ℕ) : ℝ))) :=
    Metric.ball_subset_ball (infOrderCoeff_lt_inv_three_mul (by omega)).le hzj
  have hsep := infOrder_separation (by omega) (by omega) (by omega : k + 8 ≠ j + 8) hzj'
  linarith [mem_ball_iff_norm.mp hzk, infOrderCoeff_lt_inv_three_mul (j := k + 8) (by omega)]

end InfOrderBasics

/-! ### Section 2: Meromorphicity, Poles, Critical Points, Class `B`, and Order `⊤` -/

section InfOrderProperties

private noncomputable def infTerm (j : ℕ) (z : ℂ) : ℂ :=
  (infOrderCoeff (j + 8) : ℂ) / (z - infOrderPole (j + 8))

private noncomputable def infDerivTerm (j : ℕ) (z : ℂ) : ℂ :=
  -(infOrderCoeff (j + 8) : ℂ) / (z - infOrderPole (j + 8)) ^ 2

private lemma tsum_split_nat {f : ℕ → ℂ} (j : ℕ)
    (hrest : Summable (fun k ↦ if k = j then (0 : ℂ) else f k)) :
    (∑' k, f k) = f j + ∑' k, (if k = j then 0 else f k) := by
  have h1 : (fun k ↦ (if k = j then f j else 0) + (if k = j then 0 else f k)) = f := by
    ext k; split_ifs with hk <;> [rw [hk, add_zero]; rw [zero_add]]
  have h0 : Summable (fun k ↦ if k = j then f j else 0) :=
    summable_of_ne_finset_zero (s := {j}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]
  conv_lhs => rw [← h1]
  rw [h0.tsum_add hrest, tsum_ite_eq]

private lemma hasDerivAt_infTerm (j : ℕ) {z : ℂ} (hz : z ≠ infOrderPole (j + 8)) :
    HasDerivAt (infTerm j) (infDerivTerm j z) z := by
  have hne : z - infOrderPole (j + 8) ≠ 0 := sub_ne_zero.mpr hz
  change HasDerivAt (fun w : ℂ ↦ (infOrderCoeff (j + 8) : ℂ) / (w - infOrderPole (j + 8)))
    (-(infOrderCoeff (j + 8) : ℂ) / (z - infOrderPole (j + 8)) ^ 2) z
  simpa [div_eq_mul_inv, neg_mul] using
    (((hasDerivAt_id z).sub_const (infOrderPole (j + 8))).inv hne).const_mul
      (infOrderCoeff (j + 8) : ℂ)

private lemma infOrder_tail_local (z₀ : ℂ) :
    ∃ N : ℕ, 2 * (‖z₀‖ + 1) < Real.log ((N + 8 : ℕ) : ℝ) ∧
      AnalyticOnNhd ℂ (fun w ↦ ∑' k : ℕ, infTerm (N + k) w) (Metric.ball z₀ 1) ∧
      (∀ w ∈ Metric.ball z₀ 1,
        infOrderExample w = (∑ i ∈ Finset.range N, infTerm i w) + ∑' k : ℕ, infTerm (N + k) w ∧
        HasDerivAt (fun u ↦ ∑' k : ℕ, infTerm (N + k) u)
          (∑' k : ℕ, infDerivTerm (N + k) w) w ∧
        Summable (fun k : ℕ ↦ infDerivTerm (N + k) w)) := by
  let N : ℕ := ⌈Real.exp (2 * (‖z₀‖ + 1))⌉₊
  have hN_log : 2 * (‖z₀‖ + 1) < Real.log ((N + 8 : ℕ) : ℝ) := by
    have hlt : Real.exp (2 * (‖z₀‖ + 1)) < ((N + 8 : ℕ) : ℝ) := by
      have h1 : Real.exp (2 * (‖z₀‖ + 1)) ≤ (N : ℝ) := Nat.le_ceil _
      push_cast; linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt
  have hdist_ge1 : ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ 1, 1 ≤ ‖w - infOrderPole (N + k + 8)‖ := by
    intro k w hw
    have hw_le : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
    have hlog_ge : 2 * (‖z₀‖ + 1) < ‖infOrderPole (N + k + 8)‖ := by
      rw [norm_infOrderPole (by omega)]
      exact hN_log.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast (by omega :
        N + 8 ≤ N + k + 8)))
    have htri := norm_sub_norm_le (infOrderPole (N + k + 8)) w
    rw [norm_sub_rev] at htri
    linarith [mem_ball_iff_norm.mp hw, norm_nonneg z₀]
  have hgeom : Summable (fun k : ℕ ↦ infOrderCoeff (N + k + 8)) := by
    have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (Real.exp (-((N + 8 : ℕ) : ℝ)))).congr fun k ↦ ?_
    rw [infOrderCoeff_def, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hterm_le : ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ 1,
      ‖infTerm (N + k) w‖ ≤ infOrderCoeff (N + k + 8) := fun k w hw ↦ by
    rw [infTerm, norm_div, Complex.norm_real, Real.norm_of_nonneg (infOrderCoeff_pos _).le]
    exact div_le_self (infOrderCoeff_pos _).le (hdist_ge1 k w hw)
  have hdterm_le : ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ 1,
      ‖infDerivTerm (N + k) w‖ ≤ infOrderCoeff (N + k + 8) := fun k w hw ↦ by
    rw [infDerivTerm, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (infOrderCoeff_pos _).le, norm_pow]
    exact div_le_self (infOrderCoeff_pos _).le (one_le_pow₀ (hdist_ge1 k w hw))
  have hderiv : ∀ w ∈ Metric.ball z₀ 1,
      HasDerivAt (fun u ↦ ∑' k : ℕ, infTerm (N + k) u)
        (∑' k : ℕ, infDerivTerm (N + k) w) w := fun w hw ↦
    hasDerivAt_tsum_of_isPreconnected hgeom isOpen_ball (convex_ball z₀ 1).isPreconnected
      (fun k y hy ↦ hasDerivAt_infTerm (N + k) (sub_ne_zero.mp <| norm_pos_iff.mp <|
        zero_lt_one.trans_le (hdist_ge1 k y hy)))
      (fun k y hy ↦ hdterm_le k y hy) (mem_ball_self zero_lt_one)
      (Summable.of_norm_bounded hgeom (fun k ↦ hterm_le k z₀ (mem_ball_self zero_lt_one))) hw
  refine ⟨N, hN_log, DifferentiableOn.analyticOnNhd
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt) isOpen_ball,
    fun w hw ↦ ⟨?_, hderiv w hw, Summable.of_norm_bounded hgeom (fun k ↦ hdterm_le k w hw)⟩⟩
  have htail_sum : Summable (fun k : ℕ ↦ infTerm (k + N) w) :=
    (Summable.of_norm_bounded hgeom (fun k ↦ hterm_le k w hw)).congr fun k ↦ by rw [Nat.add_comm]
  have hall_sum : Summable (fun j : ℕ ↦ infTerm j w) := (summable_nat_add_iff N).mp htail_sum
  change (∑' j : ℕ, infTerm j w) = _
  exact (hall_sum.sum_add_tsum_nat_add N).symm.trans
    (congrArg _ (tsum_congr fun k ↦ by rw [Nat.add_comm]))

/-- Analytic characterization of `infOrderExample`: meromorphic on `ℂ`, simple poles at
`infOrderPole (j + 8)` with pole scale `infOrderCoeff (j + 8)`, and analytic with term-by-term
derivative everywhere else. -/
theorem infOrderExample_analytic_props :
    MeromorphicOn infOrderExample Set.univ ∧
    (∀ j : ℕ,
      infOrderPole (j + 8) ∈ meromorphicPoles infOrderExample ∧
      poleMultiplicity infOrderExample (infOrderPole (j + 8)) = 1 ∧
      poleScale infOrderExample (infOrderPole (j + 8)) = infOrderCoeff (j + 8)) ∧
    (∀ z : ℂ, (∀ j : ℕ, z ≠ infOrderPole (j + 8)) →
      AnalyticAt ℂ infOrderExample z ∧
      poleMultiplicity infOrderExample z = 0 ∧
      HasDerivAt infOrderExample
        (∑' j : ℕ, -(infOrderCoeff (j + 8) : ℂ) / (z - infOrderPole (j + 8)) ^ 2) z) := by
  have hmer : MeromorphicOn infOrderExample Set.univ := fun z₀ _ ↦ by
    obtain ⟨N, _, htail_an, hsplit⟩ := infOrder_tail_local z₀
    have heq : infOrderExample =ᶠ[𝓝 z₀]
        fun w ↦ (∑ i ∈ Finset.range N, infTerm i w) + ∑' k : ℕ, infTerm (N + k) w := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with w hw; exact (hsplit w hw).1
    have hfin : MeromorphicAt (fun w ↦ ∑ i ∈ Finset.range N, infTerm i w) z₀ :=
      MeromorphicAt.fun_sum fun i _ ↦
        (MeromorphicAt.const _ z₀).fun_div ((MeromorphicAt.id z₀).fun_sub (.const _ z₀))
    exact (hfin.add (htail_an z₀ (mem_ball_self zero_lt_one)).meromorphicAt).congr
      (nhdsWithin_le_nhds heq.symm)
  refine ⟨hmer, ?_, ?_⟩
  · intro j
    set a := infOrderPole (j + 8)
    obtain ⟨N, hN_log, htail_an, hsplit⟩ := infOrder_tail_local a
    have hj_lt_N : j < N := by
      by_contra hge
      have hle : Real.log ((N + 8 : ℕ) : ℝ) ≤ Real.log ((j + 8 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N + 8 ≤ j + 8))
      have hna : ‖a‖ = Real.log ((j + 8 : ℕ) : ℝ) := norm_infOrderPole (by omega)
      linarith [norm_nonneg a]
    let rest : ℂ → ℂ := fun w ↦
      (∑ i ∈ (Finset.range N).erase j, infTerm i w) + ∑' k : ℕ, infTerm (N + k) w
    have hrest_an : AnalyticAt ℂ rest a := AnalyticAt.add
      (Finset.analyticAt_fun_sum _ fun i hi ↦
        analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr fun h ↦
          (Finset.mem_erase.mp hi).1
            (by have := infOrderPole_injective_of_pos (by omega) (by omega) h; omega)))
      (htail_an a (mem_ball_self zero_lt_one))
    have heq_a : infOrderExample =ᶠ[𝓝 a]
        fun w ↦ (infOrderCoeff (j + 8) : ℂ) / (w - a) + rest w := by
      filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with w hw
      rw [(hsplit w hw).1, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj_lt_N)]
      dsimp [rest, infTerm, a]; ring
    have hb_ne : (infOrderCoeff (j + 8) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (infOrderCoeff_pos _).ne'
    have hord : meromorphicOrderAt infOrderExample a = (((-1 : ℤ) : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hmer a (mem_univ a))]
      refine ⟨fun w ↦ (infOrderCoeff (j + 8) : ℂ) + (w - a) * rest w,
        analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hrest_an),
        by simp [hb_ne], ?_⟩
      filter_upwards [nhdsWithin_le_nhds heq_a, self_mem_nhdsWithin] with w hw hne
      have hw_ne : w - a ≠ 0 := sub_ne_zero.mpr hne
      rw [hw]; simp only [zpow_neg, zpow_one, smul_eq_mul]; field_simp [hw_ne]
    have hm1 : poleMultiplicity infOrderExample a = 1 := by
      rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hmer (mem_univ a), hord]; rfl
    have htrail_lim : Tendsto (fun w : ℂ ↦ (w - a) * infOrderExample w)
        (𝓝[≠] a) (𝓝 (infOrderCoeff (j + 8) : ℂ)) := by
      have hcont : ContinuousAt (fun w : ℂ ↦ (infOrderCoeff (j + 8) : ℂ) + (w - a) * rest w) a :=
        continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hrest_an.continuousAt)
      have h1 : Tendsto (fun w : ℂ ↦ (infOrderCoeff (j + 8) : ℂ) + (w - a) * rest w)
          (𝓝[≠] a) (𝓝 (infOrderCoeff (j + 8) : ℂ)) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds heq_a, self_mem_nhdsWithin] with w hw hne
      have hw_ne : w - a ≠ 0 := sub_ne_zero.mpr hne
      rw [hw]; field_simp [hw_ne]
    have htrail : meromorphicTrailingCoeffAt infOrderExample a = (infOrderCoeff (j + 8) : ℂ) := by
      have h2 := (hmer a (mem_univ a)).tendsto_nhds_meromorphicTrailingCoeffAt
      rw [hord, WithTop.untop₀_coe, neg_neg, zpow_one] at h2
      exact tendsto_nhds_unique (h2.congr fun w ↦ by rw [smul_eq_mul, Pi.mul_apply])
        htrail_lim
    have ha_pole : a ∈ meromorphicPoles infOrderExample :=
      mem_meromorphicPoles_iff.mpr (by rw [hm1]; exact one_pos)
    have hps : poleScale infOrderExample a = infOrderCoeff (j + 8) := by
      have hpow := poleScale_pow_poleMultiplicity ha_pole
      rwa [hm1, pow_one, htrail, Complex.norm_real,
        Real.norm_of_nonneg (infOrderCoeff_pos _).le] at hpow
    exact ⟨ha_pole, hm1, hps⟩
  · intro z₀ hz₀
    obtain ⟨N, _, htail_an, hsplit⟩ := infOrder_tail_local z₀
    have heq : infOrderExample =ᶠ[𝓝 z₀]
        fun w ↦ (∑ i ∈ Finset.range N, infTerm i w) + ∑' k : ℕ, infTerm (N + k) w := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with w hw; exact (hsplit w hw).1
    have han : AnalyticAt ℂ infOrderExample z₀ :=
      ((Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (hz₀ i))).add
        (htail_an z₀ (mem_ball_self zero_lt_one))).congr heq.symm
    have hsp0 := hsplit z₀ (mem_ball_self zero_lt_one)
    have hd := (HasDerivAt.fun_sum (u := Finset.range N)
      fun i _ ↦ hasDerivAt_infTerm i (hz₀ i)).add hsp0.2.1
    have hsum_d : Summable (fun j : ℕ ↦ infDerivTerm j z₀) :=
      (summable_nat_add_iff N).mp (hsp0.2.2.congr fun k ↦ by rw [Nat.add_comm])
    have htsum_eq : (∑ i ∈ Finset.range N, infDerivTerm i z₀) + ∑' k : ℕ, infDerivTerm (N + k) z₀ =
        ∑' j : ℕ, infDerivTerm j z₀ := by
      rw [tsum_congr fun k ↦ by rw [Nat.add_comm N k], hsum_d.sum_add_tsum_nat_add N]
    rw [htsum_eq] at hd
    exact ⟨han, poleMultiplicity_eq_zero_of_analyticAt han, hd.congr_of_eventuallyEq heq⟩

/-- Exact pole set of `infOrderExample`. -/
theorem meromorphicPoles_infOrderExample :
    meromorphicPoles infOrderExample = Set.range (fun j : ℕ ↦ infOrderPole (j + 8)) := by
  have han := infOrderExample_analytic_props
  ext z; constructor
  · intro hz; by_contra hnot
    exact (mem_meromorphicPoles_iff.mp hz).ne'
      (han.2.2 z fun j heq ↦ hnot ⟨j, heq.symm⟩).2.1
  · rintro ⟨j, rfl⟩; exact (han.2.1 j).1

private lemma infOrderExample_norm_le_two_raw {z : ℂ} (hz : z ∈ infOrderGoodSet) :
    ‖infOrderExample z‖ ≤ 2 := by
  obtain ⟨hsum1, hle1⟩ := infOrder_three_sum_le_one
  have hmaj := hsum1.mul_left 3
  by_cases hnear : ∃ j : ℕ, z ∈ Metric.ball (infOrderPole (j + 8)) (1 / (3 * ((j + 8 : ℕ) : ℝ)))
  · obtain ⟨j, hj⟩ := hnear
    let rest : ℕ → ℂ := fun k ↦ if k = j then 0 else infTerm k z
    have hrest_norm : ∀ k : ℕ, ‖rest k‖ ≤ 3 * (((k + 8 : ℕ) : ℝ) * infOrderCoeff (k + 8)) := by
      intro k; dsimp [rest]; split_ifs with hkj
      · rw [norm_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
          (infOrderCoeff_pos _).le)
      · have hsep := infOrder_separation (by omega) (by omega) (by omega : k + 8 ≠ j + 8) hj
        rw [infTerm, norm_div, Complex.norm_real, Real.norm_of_nonneg (infOrderCoeff_pos _).le]
        exact (div_le_div_of_nonneg_left (infOrderCoeff_pos _).le (by positivity) hsep).trans_eq
          (by rw [div_div_eq_mul_div, div_one]; ring)
    have hrest_sum : Summable rest := Summable.of_norm_bounded hmaj hrest_norm
    have hsplit : infOrderExample z = infTerm j z + ∑' k : ℕ, rest k :=
      tsum_split_nat (f := fun k ↦ infTerm k z) j hrest_sum
    have hmain : ‖infTerm j z‖ ≤ 1 := by
      rw [infTerm, norm_div, Complex.norm_real, Real.norm_of_nonneg (infOrderCoeff_pos _).le]
      exact div_le_one_of_le₀ (mem_infOrderGoodSet_iff.mp hz j) (norm_nonneg _)
    have hrest_le : ‖∑' k : ℕ, rest k‖ ≤ 1 :=
      (norm_tsum_le_tsum_norm hrest_sum.norm).trans
        ((hrest_sum.norm.tsum_le_tsum hrest_norm hmaj).trans (by rw [tsum_mul_left]; exact hle1))
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  · push Not at hnear
    have hterm_norm : ∀ k : ℕ, ‖infTerm k z‖ ≤ 3 * (((k + 8 : ℕ) : ℝ) * infOrderCoeff (k + 8)) := by
      intro k
      have hge : 1 / (3 * ((k + 8 : ℕ) : ℝ)) ≤ ‖z - infOrderPole (k + 8)‖ :=
        not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hnear k)
      rw [infTerm, norm_div, Complex.norm_real, Real.norm_of_nonneg (infOrderCoeff_pos _).le]
      exact (div_le_div_of_nonneg_left (infOrderCoeff_pos _).le (by positivity) hge).trans_eq
        (by rw [div_div_eq_mul_div, div_one]; ring)
    have hall := Summable.of_norm_bounded hmaj hterm_norm
    calc ‖infOrderExample z‖
        ≤ ∑' k : ℕ, ‖infTerm k z‖ := norm_tsum_le_tsum_norm hall.norm
      _ ≤ 3 * ∑' k : ℕ, ((k + 8 : ℕ) : ℝ) * infOrderCoeff (k + 8) := by
          rw [← tsum_mul_left]; exact hall.norm.tsum_le_tsum hterm_norm hmaj
      _ ≤ 2 := hle1.trans (by norm_num)

/-- Uniform bound on `infOrderGoodSet`: `‖meroEval infOrderExample z‖ ≤ 2` for all
`z ∈ infOrderGoodSet` (`main.tex:1597–1610`). -/
theorem infOrderExample_norm_le_two {z : ℂ} (hz : z ∈ infOrderGoodSet) :
    ‖meroEval infOrderExample z‖ ≤ 2 := by
  have han := infOrderExample_analytic_props
  have hz_np : ∀ j : ℕ, z ≠ infOrderPole (j + 8) := fun j heq ↦ by
    have hle := mem_infOrderGoodSet_iff.mp hz j
    rw [heq, sub_self, norm_zero] at hle; exact (infOrderCoeff_pos _).not_ge hle
  rw [meroEval_eq_of_analyticAt han.1 (han.2.2 z hz_np).1]
  exact infOrderExample_norm_le_two_raw hz

/-- Every critical point of `infOrderExample` lies in `infOrderGoodSet` (`main.tex:1612–1621`). -/
theorem infOrderExample_criticalPoints_subset :
    meromorphicCriticalPoints infOrderExample ⊆ infOrderGoodSet := by
  have han := infOrderExample_analytic_props
  obtain ⟨hsum2, hle2⟩ := infOrder_nine_sum_sq_le_one
  have hmaj := hsum2.mul_left 9
  intro z hz
  rcases (mem_meromorphicCriticalPoints_iff.mp hz) with ⟨_, hz0, hzd⟩
  have hz_np : ∀ j : ℕ, z ≠ infOrderPole (j + 8) := fun j heq ↦ by
    rw [heq, (han.2.1 j).2.1] at hz0; exact one_ne_zero hz0
  have hmev : meroEval infOrderExample =ᶠ[𝓝 z] infOrderExample := by
    filter_upwards [(han.2.2 z hz_np).1.eventually_analyticAt] with w hw
    exact meroEval_eq_of_analyticAt han.1 hw
  have hderiv0 : deriv infOrderExample z = 0 := by rwa [← hmev.deriv_eq]
  rw [mem_infOrderGoodSet_iff]; intro j; by_contra hlt; push Not at hlt
  have hz_ball3 : z ∈ Metric.ball (infOrderPole (j + 8)) (1 / (3 * ((j + 8 : ℕ) : ℝ))) :=
    mem_ball_iff_norm.mpr (hlt.trans (infOrderCoeff_lt_inv_three_mul (by omega)))
  let rest : ℕ → ℂ := fun k ↦ if k = j then 0 else infDerivTerm k z
  have hrest_norm : ∀ k : ℕ, ‖rest k‖ ≤ 9 * (((k + 8 : ℕ) : ℝ) ^ 2 * infOrderCoeff (k + 8)) := by
    intro k; dsimp [rest]; split_ifs with hkj
    · rw [norm_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
        (infOrderCoeff_pos _).le)
    · have hsep := infOrder_separation (by omega) (by omega) (by omega : k + 8 ≠ j + 8) hz_ball3
      rw [infDerivTerm, norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (infOrderCoeff_pos _).le, norm_pow]
      have hsq := pow_le_pow_left₀ (by positivity) hsep 2
      exact (div_le_div_of_nonneg_left (infOrderCoeff_pos _).le (by positivity) hsq).trans_eq
        (by rw [div_pow, one_pow, div_div_eq_mul_div, div_one]; ring)
  have hrest_sum : Summable rest := Summable.of_norm_bounded hmaj hrest_norm
  have hsplit_d : deriv infOrderExample z = infDerivTerm j z + ∑' k : ℕ, rest k :=
    (han.2.2 z hz_np).2.2.deriv.trans (tsum_split_nat (f := fun k ↦ infDerivTerm k z) j hrest_sum)
  have hrest_le1 : ‖∑' k : ℕ, rest k‖ ≤ 1 :=
    (norm_tsum_le_tsum_norm hrest_sum.norm).trans
      ((hrest_sum.norm.tsum_le_tsum hrest_norm hmaj).trans (by rw [tsum_mul_left]; exact hle2))
  have hmain_gt1 : 1 < ‖infDerivTerm j z‖ := by
    rw [infDerivTerm, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (infOrderCoeff_pos _).le, norm_pow]
    have hdist_pos : 0 < ‖z - infOrderPole (j + 8)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_np j))
    have hinv_gt1 : 1 < (infOrderCoeff (j + 8))⁻¹ := by
      rw [infOrderCoeff_def, Real.exp_neg, inv_inv]; exact Real.one_lt_exp_iff.mpr (by positivity)
    calc (1 : ℝ) < (infOrderCoeff (j + 8))⁻¹ := hinv_gt1
      _ = infOrderCoeff (j + 8) / infOrderCoeff (j + 8) ^ 2 := by
          rw [sq]; field_simp [(infOrderCoeff_pos _).ne']
      _ < infOrderCoeff (j + 8) / ‖z - infOrderPole (j + 8)‖ ^ 2 :=
          div_lt_div_of_pos_left (infOrderCoeff_pos _) (sq_pos_of_pos hdist_pos)
            (pow_lt_pow_left₀ hlt hdist_pos.le (by norm_num))
  rw [hsplit_d] at hderiv0
  have := congrArg norm (eq_neg_of_add_eq_zero_left hderiv0)
  rw [norm_neg] at this; linarith

/-- `infOrderExample` has `finiteSingularValues ⊆ closedBall 0 2`, belongs to class $\mathcal{B}$,
and does not admit `∞` as an asymptotic value (`main.tex:1621–1623`). -/
theorem infOrderExample_classB_and_no_av :
    finiteSingularValues infOrderExample ⊆ Metric.closedBall 0 2 ∧
    InClassB infOrderExample ∧
    ¬ IsMeromorphicAsymptoticValue infOrderExample (∞ : OnePoint ℂ) := by
  have han := infOrderExample_analytic_props
  have hgood_eq : (⋂ j ∈ (Set.univ : Set ℕ),
      (Metric.ball (infOrderPole (j + 8)) (infOrderCoeff (j + 8)))ᶜ) = infOrderGoodSet := by
    simp [infOrderGoodSet]
  have hsing : finiteSingularValues infOrderExample ⊆ Metric.closedBall 0 2 := by
    intro w hw
    rw [finiteSingularValues_def, mem_union, mem_meromorphicCriticalValues_iff] at hw
    rw [mem_closedBall_zero_iff]
    rcases hw with ⟨c, hc, rfl⟩ | hw_av
    · exact infOrderExample_norm_le_two (infOrderExample_criticalPoints_subset hc)
    · obtain ⟨γ, hγc, hγ_inf, _, hγw⟩ :=
        (mem_finiteAsymptoticValues_iff_exists_pole_free_curve han.1).mp hw_av
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hγw (Metric.ball_mem_nhds w hε))
      obtain ⟨t, htT, htU⟩ :=
        exists_mem_compl_iUnion_ball_of_tendsto_cobounded infOrder_ball_disjoint hγc hγ_inf T
      rw [hgood_eq] at htU
      have hdist : ‖w - meroEval infOrderExample (γ t)‖ < ε := by
        simpa [dist_eq_norm, norm_sub_rev] using hT t htT
      have htri : ‖w‖ ≤ ‖w - meroEval infOrderExample (γ t)‖ +
          ‖meroEval infOrderExample (γ t)‖ := by
        simpa using norm_add_le (w - meroEval infOrderExample (γ t))
          (meroEval infOrderExample (γ t))
      linarith [infOrderExample_norm_le_two htU]
  refine ⟨hsing, inClassB_iff.mpr ⟨han.1, isBounded_closedBall.subset hsing⟩, ?_⟩
  rw [isMeromorphicAsymptoticValue_iff]
  rintro ⟨_, γ, hγc, hγ_inf, hγ_lim⟩
  have hopen : IsOpen (((↑) '' Metric.closedBall (0 : ℂ) 2 : Set (OnePoint ℂ))ᶜ) :=
    ((isCompact_closedBall (0 : ℂ) 2).image OnePoint.continuous_coe).isClosed.isOpen_compl
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hγ_lim (hopen.mem_nhds OnePoint.infty_notMem_image_coe))
  obtain ⟨t, htT, htU⟩ :=
    exists_mem_compl_iUnion_ball_of_tendsto_cobounded infOrder_ball_disjoint hγc hγ_inf T
  rw [hgood_eq] at htU
  have ht_np : ∀ j : ℕ, γ t ≠ infOrderPole (j + 8) := fun j heq ↦ by
    have hle := mem_infOrderGoodSet_iff.mp htU j
    rw [heq, sub_self, norm_zero] at hle; exact (infOrderCoeff_pos _).not_ge hle
  apply hT t htT; dsimp only
  rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt (han.2.2 (γ t) ht_np).1.continuousAt]
  exact ⟨infOrderExample (γ t), mem_closedBall_zero_iff.mpr (infOrderExample_norm_le_two_raw htU),
    rfl⟩

/-- `infOrderExample` has infinite Nevanlinna order (`ValueDistribution.nevanlinnaOrder = ⊤`). -/
theorem nevanlinnaOrder_infOrderExample :
    ValueDistribution.nevanlinnaOrder infOrderExample = ⊤ := by
  refine nevanlinnaOrder_eq_top_of_forall_not_summable_norm_rpow_neg fun σ hσ hsum ↦ ?_
  have hpoles := meromorphicPoles_infOrderExample
  let emb : ℕ → ↥(meromorphicPoles infOrderExample \ {0}) := fun j ↦
    ⟨infOrderPole (j + 8), hpoles.symm ▸ ⟨j, rfl⟩, infOrderPole_ne_zero (by omega)⟩
  have hemb_inj : Function.Injective emb := fun j k h ↦ by
    have := infOrderPole_injective_of_pos (by omega) (by omega) (congrArg Subtype.val h)
    omega
  have hsum_nat : Summable (fun j : ℕ ↦ (Real.log ((j + 8 : ℕ) : ℝ)) ^ (-σ)) :=
    (hsum.comp_injective hemb_inj).congr fun j ↦ by
      dsimp [emb]; rw [norm_infOrderPole (by omega)]
  have hbound : ∀ j : ℕ, σ ^ (-σ) * ((j + 8 : ℕ) : ℝ)⁻¹ ≤ (Real.log ((j + 8 : ℕ) : ℝ)) ^ (-σ) := by
    intro j
    set x : ℝ := ((j + 8 : ℕ) : ℝ)
    have hx_pos : 0 < x := by positivity
    have hlog_pos : 0 < Real.log x := zero_lt_one.trans (one_lt_log_of_ge_eight (by omega))
    have hlog_le : Real.log x ≤ σ * x ^ (1 / σ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / σ))
      rw [Real.log_rpow hx_pos] at h1
      rw [one_div] at h1 ⊢
      exact (inv_mul_le_iff₀ hσ).mp (by linarith)
    have hpow_le : (Real.log x) ^ σ ≤ σ ^ σ * x :=
      calc (Real.log x) ^ σ ≤ (σ * x ^ (1 / σ)) ^ σ := Real.rpow_le_rpow hlog_pos.le hlog_le hσ.le
        _ = σ ^ σ * (x ^ (1 / σ)) ^ σ := Real.mul_rpow hσ.le (Real.rpow_nonneg hx_pos.le _)
        _ = σ ^ σ * x := by
            rw [← Real.rpow_mul hx_pos.le, one_div, inv_mul_cancel₀ hσ.ne', Real.rpow_one]
    rw [Real.rpow_neg hlog_pos.le, Real.rpow_neg hσ.le, ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos σ) hpow_le
  have hharm_scaled := hsum_nat.of_nonneg_of_le (fun _ ↦ by positivity) hbound
  have hharm : Summable (fun j : ℕ ↦ ((j + 8 : ℕ) : ℝ)⁻¹) :=
    (hharm_scaled.mul_left (σ ^ (-σ))⁻¹).congr fun j ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hσ (-σ)).ne', one_mul]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 8).mp hharm)

/-- The pole-series critical exponent of `infOrderExample` equals `0` (`main.tex:1625–1628`). -/
theorem poleSeriesCriticalExponent_infOrderExample :
    poleSeriesCriticalExponent infOrderExample = 0 := by
  have han := infOrderExample_analytic_props
  have hpoles := meromorphicPoles_infOrderExample
  have hinf : (meromorphicPoles infOrderExample).Infinite := by
    rw [hpoles]
    exact Set.infinite_range_of_injective fun j k h ↦ by
      have := infOrderPole_injective_of_pos (by omega) (by omega) h; omega
  have hfin : {a ∈ meromorphicPoles infOrderExample |
      1 < poleMultiplicity infOrderExample a}.Finite :=
    finite_gt_of_forall_poleMultiplicity_le fun a ha ↦ by
      rw [hpoles] at ha; obtain ⟨j, rfl⟩ := ha; exact (han.2.1 j).2.1.le
  have hmax1 : maxPoleMultiplicityLimsup infOrderExample = 1 := by
    obtain ⟨a, ha_pole, ha_eq⟩ := (infinite_eq_maxPoleMultiplicityLimsup hinf hfin).nonempty
    rw [hpoles] at ha_pole; obtain ⟨j, rfl⟩ := ha_pole
    exact ha_eq.symm.trans (han.2.1 j).2.1
  let e : ℕ ≃ ↥(meromorphicPoles infOrderExample \ {0}) :=
    Equiv.ofBijective
      (fun j ↦ ⟨infOrderPole (j + 8), hpoles.symm ▸ ⟨j, rfl⟩, infOrderPole_ne_zero (by omega)⟩)
      ⟨fun j k h ↦ by
        have := infOrderPole_injective_of_pos (by omega) (by omega) (congrArg Subtype.val h); omega,
       fun ⟨z, hz, _⟩ ↦ by rw [hpoles] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨j, rfl⟩⟩
  rw [poleSeriesCriticalExponent_def, hmax1, poleSeriesCriticalExponentOn_def]
  have hset : {t : ℝ | poleSeriesSummable infOrderExample (meromorphicPoles infOrderExample) 1 t} =
      Set.Ioi 0 := by
    ext t
    rw [Set.mem_ofPred_eq, poleSeriesSummable_iff, ← e.summable_iff, Function.comp_def,
      Set.mem_Ioi]
    have hcongr : (fun j : ℕ ↦
        (poleScale infOrderExample (e j : ℂ) / ‖(e j : ℂ)‖ ^ (1 + 1 / ((1 : ℕ) : ℝ))) ^ t) =
        fun j : ℕ ↦ (Real.exp (-((j + 8 : ℕ) : ℝ)) /
          (Real.log ((j + 8 : ℕ) : ℝ)) ^ (2 : ℝ)) ^ t := by
      ext j
      have he : (e j : ℂ) = infOrderPole (j + 8) := rfl
      rw [he, (han.2.1 j).2.2, infOrderCoeff_def, norm_infOrderPole (by omega)]; norm_num
    rw [hcongr]
    constructor
    · intro hsum; by_contra hle; push Not at hle
      have hge1 : ∀ j : ℕ,
          1 ≤ (Real.exp (-((j + 8 : ℕ) : ℝ)) / (Real.log ((j + 8 : ℕ) : ℝ)) ^ (2 : ℝ)) ^ t := by
        intro j
        have hden : 1 ≤ (Real.log ((j + 8 : ℕ) : ℝ)) ^ (2 : ℝ) :=
          Real.one_le_rpow (one_lt_log_of_ge_eight (by omega)).le (by norm_num)
        have hnum : Real.exp (-((j + 8 : ℕ) : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
          (div_pos (Real.exp_pos _) (zero_lt_one.trans_le hden))
          (div_le_one_of_le₀ (hnum.trans hden) (by linarith)) hle
      linarith [ge_of_tendsto hsum.tendsto_atTop_zero (Filter.Eventually.of_forall hge1)]
    · intro ht
      have hr_lt1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left
        (Real.exp (-(8 * t)))
      refine hgeom.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (by positivity) _) fun j ↦ ?_
      have hden : 1 ≤ (Real.log ((j + 8 : ℕ) : ℝ)) ^ (2 : ℝ) :=
        Real.one_le_rpow (one_lt_log_of_ge_eight (by omega)).le (by norm_num)
      have hdiv : Real.exp (-((j + 8 : ℕ) : ℝ)) / (Real.log ((j + 8 : ℕ) : ℝ)) ^ (2 : ℝ) ≤
          Real.exp (-((j + 8 : ℕ) : ℝ)) := div_le_self (Real.exp_pos _).le hden
      calc (Real.exp (-((j + 8 : ℕ) : ℝ)) / (Real.log ((j + 8 : ℕ) : ℝ)) ^ (2 : ℝ)) ^ t
          ≤ (Real.exp (-((j + 8 : ℕ) : ℝ))) ^ t := Real.rpow_le_rpow (by positivity) hdiv ht.le
        _ = Real.exp (-(8 * t)) * (Real.exp (-t)) ^ j := by
            rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hset, csInf_Ioi]

end InfOrderProperties

/-! ### Section 3: Theorem 7.6 and Theorem 1.5 -/

section MainExamples

/-- **Theorem 7.6 (`main.tex:1582–1588`, `\label{prop ex2}`).** The function
`infOrderExample` is a transcendental meromorphic function in class $\mathcal{B}$ of infinite
Nevanlinna order for which `∞` is not an asymptotic value, all poles are simple at
`infOrderPole (j + 8) = log (j + 8)` with pole scales `infOrderCoeff (j + 8) = exp (-(j + 8))`,
and `dimH (meromorphicEscapingSet infOrderExample) = 0`. -/
theorem theorem7_6 :
    MeromorphicOn infOrderExample Set.univ ∧ ValueDistribution.IsTranscendental infOrderExample ∧
    InClassB infOrderExample ∧ ValueDistribution.nevanlinnaOrder infOrderExample = ⊤ ∧
    ¬ IsMeromorphicAsymptoticValue infOrderExample (∞ : OnePoint ℂ) ∧
    meromorphicPoles infOrderExample = Set.range (fun j : ℕ ↦ infOrderPole (j + 8)) ∧
    (∀ j : ℕ, poleMultiplicity infOrderExample (infOrderPole (j + 8)) = 1 ∧
      poleScale infOrderExample (infOrderPole (j + 8)) = infOrderCoeff (j + 8)) ∧
    dimH (meromorphicEscapingSet infOrderExample) = 0 := by
  have han := infOrderExample_analytic_props
  have hcb := infOrderExample_classB_and_no_av
  have hpoles := meromorphicPoles_infOrderExample
  have hinf : (meromorphicPoles infOrderExample).Infinite := by
    rw [hpoles]
    exact Set.infinite_range_of_injective fun j k h ↦ by
      have := infOrderPole_injective_of_pos (by omega) (by omega) h; omega
  have htr := isTranscendental_of_infinite_meromorphicPoles (fun z ↦ han.1 z (mem_univ z)) hinf
  have hmult_le : ∀ a ∈ meromorphicPoles infOrderExample,
      poleMultiplicity infOrderExample a ≤ 1 := fun a ha ↦ by
    rw [hpoles] at ha; obtain ⟨j, rfl⟩ := ha; exact (han.2.1 j).2.1.le
  obtain ⟨L, _, hIL, hLδ⟩ := proposition3_4_uniform hcb.2.1 hcb.2.2 hmult_le
  have hdim0 : dimH (meromorphicEscapingSet infOrderExample) = 0 := by
    have hle := hIL.trans hLδ
    rw [poleSeriesCriticalExponent_infOrderExample, ENNReal.ofReal_zero] at hle
    exact le_antisymm hle zero_le
  exact ⟨han.1, htr, hcb.2.1, nevanlinnaOrder_infOrderExample, hcb.2.2, hpoles,
    fun j ↦ ⟨(han.2.1 j).2.1, (han.2.1 j).2.2⟩, hdim0⟩

/-- **Theorem 1.5 (`main.tex:557–562`, `\label{theo examples}`).** There exist transcendental
meromorphic functions $f \in \mathcal{B}$ of positive finite order (`0 < nevanlinnaOrder f < ⊤`)
and also of infinite order (`nevanlinnaOrder f = ⊤`) for which $\infty$ is not an asymptotic value,
whose poles have uniformly bounded multiplicities, and $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 0$. -/
theorem theorem1_5 :
    (∃ f : ℂ → ℂ, ValueDistribution.IsTranscendental f ∧ InClassB f ∧
      0 < ValueDistribution.nevanlinnaOrder f ∧ ValueDistribution.nevanlinnaOrder f < ⊤ ∧
      ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      (∃ B : ℕ, ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B) ∧
      dimH (meromorphicEscapingSet f) = 0) ∧
    (∃ f : ℂ → ℂ, ValueDistribution.IsTranscendental f ∧ InClassB f ∧
      ValueDistribution.nevanlinnaOrder f = ⊤ ∧
      ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      (∃ B : ℕ, ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B) ∧
      dimH (meromorphicEscapingSet f) = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, htr, hfB, hord, hno_av, hmult, hdim⟩ := exists_finiteOrder_dimH_zero (M := 1) le_rfl
    exact ⟨f, htr, hfB, by rw [hord]; norm_num, by rw [hord]; exact ENNReal.ofNat_lt_top,
      hno_av, ⟨1, fun a ha ↦ (hmult a ha).le⟩, hdim⟩
  · have h76 := theorem7_6
    refine ⟨infOrderExample, h76.2.1, h76.2.2.1, h76.2.2.2.1, h76.2.2.2.2.1,
      ⟨1, fun a ha ↦ ?_⟩, h76.2.2.2.2.2.2.2⟩
    rw [h76.2.2.2.2.2.1] at ha; obtain ⟨j, rfl⟩ := ha; exact (h76.2.2.2.2.2.2.1 j).1.le

end MainExamples

end Papers.arxiv_2103_02254
