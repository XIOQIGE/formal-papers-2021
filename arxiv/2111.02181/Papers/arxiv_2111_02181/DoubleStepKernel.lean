module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Kn\"odel walks in a
   B\"ohm-Hornik environment", arXiv:2111.02181, https://arxiv.org/abs/2111.02181. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02181.DoubleStep
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Knödel Walks in a Böhm–Hornik Environment: Double-Step Kernel Analysis

This module formalizes the bivariate generating functions and quadratic kernel method of Section 3
of Helmut Prodinger's *Knödel walks in a Böhm–Hornik environment* under standard Lean axioms.

## Main declarations

* `evenBivarFGF`, `evenBivarGGF`, `evenBivarF`, `evenBivarG`: formal and real analytic bivariate
  double-step generating functions `F(u)` and `G(u)`.
* `evenDenom`, `r2Radicand`, `r2Root`, `r1Root`, `r2Smooth`: the quadratic kernel denominator, its
  discriminant factorization, the small root `r₂` (`|r₂| < 1`) and large root `r₁ = 1 / r₂`, and
  the root factorization `evenDenom_eq_mul_roots`.
* `evenBivarF_functional_eq`, `evenBivarG_functional_eq`, `evenDenom_mul_evenBivarF`,
  `evenDenom_mul_evenBivarG`: bivariate functional and implicit kernel equations.
* `evenBivarF_eq_of_ne_r2Root`, `evenBivarG_eq_of_ne_r2Root`, `evenUpperEval_zero_eq_r1Root`,
  `evenLowerEval_zero_eq_r1Root`, `evenLowerEval_eq`, `evenUpperEval_eq_of_pos`: kernel
  cancellation, implicit formulas for `f₀, g₀`, `[u^j] G(u)`, repaired `[u^j] F(u)` (`1 ≤ j`),
  and extended summability / cancelled formulas on `|u * r2Root α z| < 1`.

## Source correspondence

* Bivariate `F(u), G(u)`, denominator factorization, roots `r₁, r₂`, cancellation, and `[u^j]`
  formulas: Section 3, `main.tex`, lines 670–752.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2111_02181

/-! ### 3. Bivariate generating functions, kernel factorization, and `[u^j]` formulas -/

section BivariateFormal

variable {R : Type*} [CommRing R]

/-- Formal bivariate generating function `F(u, X) = ∑ evenUpperGF α n * u^n` in `(R⟦X⟧)⟦X⟧`. -/
def evenBivarFGF (α : R) : (R⟦X⟧)⟦X⟧ := PowerSeries.mk (evenUpperGF α)

/-- Formal bivariate generating function `G(u, X) = ∑ evenLowerGF α n * u^n` in `(R⟦X⟧)⟦X⟧`. -/
def evenBivarGGF (α : R) : (R⟦X⟧)⟦X⟧ := PowerSeries.mk (evenLowerGF α)

/-- Explicit definition of `evenBivarFGF`. -/
theorem evenBivarFGF_def (α : R) : evenBivarFGF α = PowerSeries.mk (evenUpperGF α) := by rfl

/-- Explicit definition of `evenBivarGGF`. -/
theorem evenBivarGGF_def (α : R) : evenBivarGGF α = PowerSeries.mk (evenLowerGF α) := by rfl

/-- `n`-th coefficient in `u` of `evenBivarFGF α` is `evenUpperGF α n`. -/
@[simp, grind =] theorem coeff_evenBivarFGF (α : R) (n : ℕ) :
    PowerSeries.coeff n (evenBivarFGF α) = evenUpperGF α n :=
  PowerSeries.coeff_mk n _

/-- `n`-th coefficient in `u` of `evenBivarGGF α` is `evenLowerGF α n`. -/
@[simp, grind =] theorem coeff_evenBivarGGF (α : R) (n : ℕ) :
    PowerSeries.coeff n (evenBivarGGF α) = evenLowerGF α n :=
  PowerSeries.coeff_mk n _

end BivariateFormal

/-- Analytic bivariate generating function `F(u) = ∑' n, u ^ n * evenUpperEval α z n`. -/
noncomputable def evenBivarF (α z u : ℝ) : ℝ := ∑' n : ℕ, u ^ n * evenUpperEval α z n

/-- Analytic bivariate generating function `G(u) = ∑' n, u ^ n * evenLowerEval α z n`. -/
noncomputable def evenBivarG (α z u : ℝ) : ℝ := ∑' n : ℕ, u ^ n * evenLowerEval α z n

/-- Explicit definition of `evenBivarF`. -/
theorem evenBivarF_def (α z u : ℝ) :
    evenBivarF α z u = ∑' n : ℕ, u ^ n * evenUpperEval α z n := by rfl

/-- Explicit definition of `evenBivarG`. -/
theorem evenBivarG_def (α z u : ℝ) :
    evenBivarG α z u = ∑' n : ℕ, u ^ n * evenLowerEval α z n := by rfl

/-- Evaluating `evenBivarF` at `u = 0` gives `evenUpperEval α z 0`. -/
@[simp, grind =] theorem evenBivarF_zero (α z : ℝ) : evenBivarF α z 0 = evenUpperEval α z 0 := by
  rw [evenBivarF_def, tsum_eq_single 0] <;> simp +contextual

/-- Evaluating `evenBivarG` at `u = 0` gives `evenLowerEval α z 0`. -/
@[simp, grind =] theorem evenBivarG_zero (α z : ℝ) : evenBivarG α z 0 = evenLowerEval α z 0 := by
  rw [evenBivarG_def, tsum_eq_single 0] <;> simp +contextual

/-- Summability of `u ^ n * evenUpperEval α z n` for `α ∈ [0, 1]`, `|z| < 1`, `|u| ≤ 1`. -/
theorem summable_evenBivarF {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) : Summable (fun n : ℕ ↦ u ^ n * evenUpperEval α z n) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (summable_abs_evenUpperEval hα0 hα1 hz)).of_norm
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)

/-- Summability of `u ^ n * evenLowerEval α z n` for `α ∈ [0, 1]`, `|z| < 1`, `|u| ≤ 1`. -/
theorem summable_evenBivarG {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) : Summable (fun n : ℕ ↦ u ^ n * evenLowerEval α z n) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (summable_abs_evenLowerEval hα0 hα1 hz)).of_norm
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)

/-- Quadratic denominator polynomial in `u` from solving the bivariate system (`main.tex` lines
692–695). -/
def evenDenom (α z u : ℝ) : ℝ :=
  u - 2 * u * z * α ^ 2 - z * α * (1 - α) * u ^ 2 + z ^ 2 * α ^ 3 * (1 - α) * u ^ 2 -
    z * α * (1 - α) + z ^ 2 * α ^ 3 * (1 - α) + z ^ 2 * u * α ^ 4 - z * u * (1 - α) ^ 2 +
    z ^ 2 * u * (1 - α) ^ 2 * α ^ 2

/-- Explicit definition of `evenDenom`. -/
theorem evenDenom_def (α z u : ℝ) : evenDenom α z u =
    u - 2 * u * z * α ^ 2 - z * α * (1 - α) * u ^ 2 + z ^ 2 * α ^ 3 * (1 - α) * u ^ 2 -
      z * α * (1 - α) + z ^ 2 * α ^ 3 * (1 - α) + z ^ 2 * u * α ^ 4 - z * u * (1 - α) ^ 2 +
      z ^ 2 * u * (1 - α) ^ 2 * α ^ 2 := by rfl

/-- Discriminant radicand appearing in the quadratic kernel root `r_2` (`main.tex` lines
709–711). -/
def r2Radicand (α z : ℝ) : ℝ :=
  z ^ 2 * α ^ 4 - 2 * z ^ 2 * (1 - α) ^ 2 * α ^ 2 - 2 * z * α ^ 2 + z ^ 2 * (1 - α) ^ 4 -
    2 * z * (1 - α) ^ 2 + 1

/-- Explicit definition of `r2Radicand`. -/
theorem r2Radicand_def (α z : ℝ) : r2Radicand α z =
    z ^ 2 * α ^ 4 - 2 * z ^ 2 * (1 - α) ^ 2 * α ^ 2 - 2 * z * α ^ 2 + z ^ 2 * (1 - α) ^ 4 -
      2 * z * (1 - α) ^ 2 + 1 := by rfl

/-- Exact factored form of `r2Radicand α z`: `(1 - z) * (1 - (2 * α - 1) ^ 2 * z)`. -/
theorem r2Radicand_eq (α z : ℝ) : r2Radicand α z = (1 - z) * (1 - (2 * α - 1) ^ 2 * z) := by
  rw [r2Radicand_def]; ring

/-- For `0 < α < 1` and `|z| < 1`, `r2Radicand α z > 0`. -/
theorem r2Radicand_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) :
    0 < r2Radicand α z := by
  rw [r2Radicand_eq]
  have hz1 : 0 < 1 - z := by linarith [abs_lt.mp hz]
  have ha : (2 * α - 1) ^ 2 < 1 := by nlinarith
  have hz2 : |(2 * α - 1) ^ 2 * z| < 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg z, sq_nonneg (2 * α - 1)]
  exact mul_pos hz1 (by linarith [abs_lt.mp hz2])

/-- Small kernel root `r_2` (`main.tex` lines 709–711). -/
noncomputable def r2Root (α z : ℝ) : ℝ :=
  (1 - z * α ^ 2 - z * (1 - α) ^ 2 - Real.sqrt (r2Radicand α z)) / (2 * z * α * (1 - α))

/-- Explicit definition of `r2Root`. -/
theorem r2Root_def (α z : ℝ) : r2Root α z =
    (1 - z * α ^ 2 - z * (1 - α) ^ 2 - Real.sqrt (r2Radicand α z)) / (2 * z * α * (1 - α)) := by
  rfl

/-- Large kernel root `r_1 = 1 / r_2` (`main.tex` line 713). -/
noncomputable def r1Root (α z : ℝ) : ℝ := 1 / r2Root α z

/-- Explicit definition of `r1Root`. -/
theorem r1Root_def (α z : ℝ) : r1Root α z = 1 / r2Root α z := by rfl

/-- Smooth companion to `r2Root` defined and continuous at `z = 0`. -/
noncomputable def r2Smooth (α z : ℝ) : ℝ :=
  2 * z * α * (1 - α) / (1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z))

/-- Explicit definition of `r2Smooth`. -/
theorem r2Smooth_def (α z : ℝ) : r2Smooth α z =
    2 * z * α * (1 - α) / (1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z)) := by
  rfl

/-- At `z = 0`, `r2Smooth α 0 = 0`. -/
@[simp, grind =] theorem r2Smooth_zero (α : ℝ) : r2Smooth α 0 = 0 := by simp [r2Smooth_def]

private theorem one_sub_sum_sq_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) :
    0 < 1 - z * α ^ 2 - z * (1 - α) ^ 2 := by
  have hsum : α ^ 2 + (1 - α) ^ 2 < 1 := by nlinarith
  have hpos : 0 < α ^ 2 + (1 - α) ^ 2 :=
    add_pos (sq_pos_of_pos hα0) (sq_pos_of_pos (sub_pos.mpr hα1))
  have hmul : |z * (α ^ 2 + (1 - α) ^ 2)| < 1 := by
    rw [abs_mul, abs_of_pos hpos]
    nlinarith [abs_nonneg z]
  linarith [abs_lt.mp hmul]

private theorem r2_sq_sub_radicand (α z : ℝ) :
    (1 - z * α ^ 2 - z * (1 - α) ^ 2) ^ 2 - r2Radicand α z = 4 * z ^ 2 * α ^ 2 * (1 - α) ^ 2 := by
  rw [r2Radicand_def]; ring

/-- For `0 < α < 1`, `|z| < 1`, and `z ≠ 0`, `r2Smooth α z = r2Root α z`. -/
theorem r2Smooth_eq_r2Root {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) (hz0 : z ≠ 0) :
    r2Smooth α z = r2Root α z := by
  have hS : 0 < 1 - z * α ^ 2 - z * (1 - α) ^ 2 := one_sub_sum_sq_pos hα0 hα1 hz
  have hr : 0 < Real.sqrt (r2Radicand α z) := Real.sqrt_pos.mpr (r2Radicand_pos hα0 hα1 hz)
  have hden1 : 1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z) ≠ 0 := by linarith
  have hden2 : 2 * z * α * (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz0) hα0.ne') (sub_ne_zero.mpr hα1.ne')
  rw [r2Smooth_def, r2Root_def, div_eq_div_iff hden1 hden2]
  have hrad := Real.sq_sqrt (le_of_lt (r2Radicand_pos hα0 hα1 hz))
  calc
    2 * z * α * (1 - α) * (2 * z * α * (1 - α))
      = 4 * z ^ 2 * α ^ 2 * (1 - α) ^ 2 := by ring
    _ = (1 - z * α ^ 2 - z * (1 - α) ^ 2) ^ 2 - r2Radicand α z := (r2_sq_sub_radicand α z).symm
    _ = (1 - z * α ^ 2 - z * (1 - α) ^ 2) ^ 2 - Real.sqrt (r2Radicand α z) ^ 2 := by rw [hrad]
    _ = (1 - z * α ^ 2 - z * (1 - α) ^ 2 - Real.sqrt (r2Radicand α z)) *
          (1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z)) := by ring

/-- For `0 < α < 1` and `|z| < 1`, `|r2Smooth α z| < 1`. -/
theorem abs_r2Smooth_lt_one {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) :
    |r2Smooth α z| < 1 := by
  have hS : 0 < 1 - z * α ^ 2 - z * (1 - α) ^ 2 := one_sub_sum_sq_pos hα0 hα1 hz
  have hr : 0 < Real.sqrt (r2Radicand α z) := Real.sqrt_pos.mpr (r2Radicand_pos hα0 hα1 hz)
  have hden : 0 < 1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z) := by linarith
  have hnum_lt : 2 * |z| * α * (1 - α) <
      1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z) := by
    have h1 : 2 * |z| * α * (1 - α) < 1 - z * α ^ 2 - z * (1 - α) ^ 2 := by
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]
        have hz_lt : z < 1 := (abs_lt.mp hz).2
        have hsum_pos : 0 < (1 - α) ^ 2 + α ^ 2 := by positivity
        nlinarith [sq_nonneg (2 * α - 1)]
      · rw [abs_of_neg hz0]
        have hz_gt : -1 < z := (abs_lt.mp hz).1
        have hle1 : -z < 1 := by linarith
        have hsum_lt : α ^ 2 + (1 - α) ^ 2 < 1 := by nlinarith
        have hprod : (-z) * (2 * α * (1 - α)) ≤ (-z) * (α ^ 2 + (1 - α) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          nlinarith [sq_nonneg (2 * α - 1)]
        have hlt : (-z) * (α ^ 2 + (1 - α) ^ 2) < 1 := by nlinarith
        have hsum_id : z * α ^ 2 + z * (1 - α) ^ 2 = z * (α ^ 2 + (1 - α) ^ 2) := by ring
        nlinarith
    linarith
  rw [r2Smooth_def, abs_div, abs_of_pos hden, div_lt_one hden]
  have habs_num : |2 * z * α * (1 - α)| = 2 * |z| * α * (1 - α) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hα0,
      abs_of_pos (sub_pos.mpr hα1)]
  rw [habs_num]
  exact hnum_lt

/-- For `0 < α < 1`, `|z| < 1`, and `z ≠ 0`: `0 < |r2Root α z| < 1 < |r1Root α z|`. -/
theorem zero_lt_abs_r2Root_lt_one {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : 0 < |r2Root α z| ∧ |r2Root α z| < 1 ∧ 1 < |r1Root α z| := by
  rw [← r2Smooth_eq_r2Root hα0 hα1 hz hz0]
  have hpos : 0 < |r2Smooth α z| := by
    rw [r2Smooth_def, abs_div]
    have hS := one_sub_sum_sq_pos hα0 hα1 hz
    have hr := Real.sqrt_pos.mpr (r2Radicand_pos hα0 hα1 hz)
    refine div_pos ?_ (by rw [abs_pos]; linarith)
    rw [abs_pos]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz0) hα0.ne') (sub_ne_zero.mpr hα1.ne')
  have hlt : |r2Smooth α z| < 1 := abs_r2Smooth_lt_one hα0 hα1 hz
  have hr1 : 1 < |r1Root α z| := by
    rw [r1Root_def, ← r2Smooth_eq_r2Root hα0 hα1 hz hz0, one_div, abs_inv, ← one_div]
    exact one_lt_one_div hpos hlt
  exact ⟨hpos, hlt, hr1⟩

private theorem r2Root_eq_inv_iff_quadratic {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    z * α * (1 - α) * r2Root α z ^ 2 - (1 - z * (α ^ 2 + (1 - α) ^ 2)) * r2Root α z +
      z * α * (1 - α) = 0 := by
  have hden : 2 * z * α * (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz0) hα0.ne') (sub_ne_zero.mpr hα1.ne')
  have hrad := Real.sq_sqrt (le_of_lt (r2Radicand_pos hα0 hα1 hz))
  rw [r2Root_def]
  field_simp [hden]
  nlinarith [r2_sq_sub_radicand α z, hrad]

/-- Quadratic root factorization of `evenDenom α z u` (`main.tex` line 705). -/
theorem evenDenom_eq_mul_roots {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (u : ℝ) :
    evenDenom α z u =
      z * α * (1 - α) * (-1 + z * α ^ 2) * (u - r1Root α z) * (u - r2Root α z) := by
  have hr2_ne : r2Root α z ≠ 0 := by
    rw [← abs_pos]
    exact (zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0).1
  have hq := r2Root_eq_inv_iff_quadratic hα0 hα1 hz hz0
  have hprod : r1Root α z * r2Root α z = 1 := by rw [r1Root_def, one_div, inv_mul_cancel₀ hr2_ne]
  have hsum : r1Root α z + r2Root α z = (1 - z * (α ^ 2 + (1 - α) ^ 2)) / (z * α * (1 - α)) := by
    have hden : z * α * (1 - α) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hz0 hα0.ne') (sub_ne_zero.mpr hα1.ne')
    rw [r1Root_def, one_div, eq_div_iff hden]
    field_simp [hr2_ne]
    linarith
  have hden_fac : evenDenom α z u = (-1 + z * α ^ 2) *
      (z * α * (1 - α) * u ^ 2 - (1 - z * (α ^ 2 + (1 - α) ^ 2)) * u + z * α * (1 - α)) := by
    rw [evenDenom_def]; ring
  have hden2 : z * α * (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz0 hα0.ne') (sub_ne_zero.mpr hα1.ne')
  rw [hden_fac]
  have hpoly : z * α * (1 - α) * (u - r1Root α z) * (u - r2Root α z) =
      z * α * (1 - α) * (u ^ 2 - (r1Root α z + r2Root α z) * u + r1Root α z * r2Root α z) := by
    ring
  have hpoly2 : z * α * (1 - α) * (u ^ 2 - (r1Root α z + r2Root α z) * u +
      r1Root α z * r2Root α z) =
      z * α * (1 - α) * u ^ 2 - (1 - z * (α ^ 2 + (1 - α) ^ 2)) * u + z * α * (1 - α) := by
    rw [hprod, hsum]
    field_simp [hden2]
  calc
    (-1 + z * α ^ 2) *
        (z * α * (1 - α) * u ^ 2 - (1 - z * (α ^ 2 + (1 - α) ^ 2)) * u + z * α * (1 - α))
      = (-1 + z * α ^ 2) * (z * α * (1 - α) * (u - r1Root α z) * (u - r2Root α z)) := by
        rw [← hpoly2, ← hpoly]
    _ = z * α * (1 - α) * (-1 + z * α ^ 2) * (u - r1Root α z) * (u - r2Root α z) := by ring

/-- Functional equation for `evenBivarF` (`main.tex` lines 678–679) when `u ≠ 0` and `|u| ≤ 1`. -/
theorem evenBivarF_functional_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    evenBivarF α z u =
      z * α * (1 - α) * u * evenBivarF α z u +
        z * α * (1 - α) / u * (evenBivarF α z u - evenUpperEval α z 0) +
        z * (α ^ 2 + (1 - α) ^ 2) * evenBivarF α z u +
        u * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 / (1 - z * α ^ 2) + 1 +
        z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 / (1 - z * α ^ 2) := by
  have hsum : Summable (fun n : ℕ ↦ u ^ n * evenUpperEval α z n) :=
    summable_evenBivarF hα0 hα1 hz hu
  have hsplit := hsum.tsum_eq_zero_add
  have htail : Summable (fun n : ℕ ↦ u ^ (n + 1) * evenUpperEval α z (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsplit2 := htail.tsum_eq_zero_add
  have htail2 : Summable (fun n : ℕ ↦ u ^ (n + 2) * evenUpperEval α z (n + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have hF0 : evenBivarF α z u =
      evenUpperEval α z 0 + u * evenUpperEval α z 1 +
        ∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 2) := by
    rw [evenBivarF_def, hsplit, hsplit2, pow_zero, one_mul, pow_one, add_assoc]
  have hshift1 : (∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 1)) =
      u * (evenBivarF α z u - evenUpperEval α z 0) := by
    have hs1 : (∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 1)) =
        ∑' n : ℕ, u * (u ^ (n + 1) * evenUpperEval α z (n + 1)) :=
      tsum_congr fun n ↦ by rw [pow_succ']; ring
    rw [hs1, tsum_mul_left]
    have hsub : evenBivarF α z u - evenUpperEval α z 0 =
        ∑' n : ℕ, u ^ (n + 1) * evenUpperEval α z (n + 1) := by
      rw [evenBivarF_def, hsplit, pow_zero, one_mul, add_sub_cancel_left]
    rw [hsub]
  have hshift2 : (∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 3)) =
      (evenBivarF α z u - evenUpperEval α z 0 - u * evenUpperEval α z 1 -
        u ^ 2 * evenUpperEval α z 2) / u := by
    have hsplit3 := htail2.tsum_eq_zero_add
    have hsum3 : (∑' n : ℕ, u ^ (n + 3) * evenUpperEval α z (n + 3)) =
        u * ∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 3) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [pow_succ']; ring
    have htail3 : (∑' n : ℕ, u ^ (n + 3) * evenUpperEval α z (n + 3)) =
        evenBivarF α z u - evenUpperEval α z 0 - u * evenUpperEval α z 1 -
          u ^ 2 * evenUpperEval α z 2 := by
      rw [hF0, hsplit3]; simp only [zero_add, pow_two]; ring
    rw [eq_div_iff hu0]; linarith
  have htail_rec : (∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 2)) =
      z * α * (1 - α) * (u * (evenBivarF α z u - evenUpperEval α z 0)) +
        z * α * (1 - α) * ((evenBivarF α z u - evenUpperEval α z 0 -
          u * evenUpperEval α z 1 - u ^ 2 * evenUpperEval α z 2) / u) +
        z * (α ^ 2 + (1 - α) ^ 2) * ∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 2) := by
    have hrew : (∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 2)) =
        ∑' n : ℕ, (z * α * (1 - α) * (u ^ (n + 2) * evenUpperEval α z (n + 1)) +
          z * α * (1 - α) * (u ^ (n + 2) * evenUpperEval α z (n + 3)) +
          z * (α ^ 2 + (1 - α) ^ 2) * (u ^ (n + 2) * evenUpperEval α z (n + 2))) := by
      refine tsum_congr fun n ↦ ?_
      nth_rw 1 [evenUpperEval_add_two hα0 hα1 hz n]; ring
    have hsA : Summable (fun n : ℕ ↦
        z * α * (1 - α) * (u ^ (n + 2) * evenUpperEval α z (n + 1))) := by
      have := (htail.mul_left u).mul_left (z * α * (1 - α))
      refine this.congr fun n ↦ ?_
      rw [pow_succ']; ring
    have hsB : Summable (fun n : ℕ ↦
        z * α * (1 - α) * (u ^ (n + 2) * evenUpperEval α z (n + 3))) := by
      have htail3 : Summable (fun n : ℕ ↦ u ^ (n + 3) * evenUpperEval α z (n + 3)) :=
        (summable_nat_add_iff 3).mpr hsum
      have := (htail3.mul_left u⁻¹).mul_left (z * α * (1 - α))
      refine this.congr fun n ↦ ?_
      rw [pow_succ' u (n + 2)]
      have hcancel : u⁻¹ * (u * u ^ (n + 2)) = u ^ (n + 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      calc
        z * α * (1 - α) * (u⁻¹ * (u * u ^ (n + 2) * evenUpperEval α z (n + 3)))
          = z * α * (1 - α) * (u⁻¹ * (u * u ^ (n + 2)) * evenUpperEval α z (n + 3)) := by ring
        _ = z * α * (1 - α) * (u ^ (n + 2) * evenUpperEval α z (n + 3)) := by rw [hcancel]
    have hsC : Summable (fun n : ℕ ↦
        z * (α ^ 2 + (1 - α) ^ 2) * (u ^ (n + 2) * evenUpperEval α z (n + 2))) :=
      htail2.mul_left _
    have hshift1' : (∑' n : ℕ, z * α * (1 - α) * (u ^ (n + 2) * evenUpperEval α z (n + 1))) =
        z * α * (1 - α) * (u * (evenBivarF α z u - evenUpperEval α z 0)) := by
      rw [tsum_mul_left, hshift1]
    have hshift2' : (∑' n : ℕ, z * α * (1 - α) * (u ^ (n + 2) * evenUpperEval α z (n + 3))) =
        z * α * (1 - α) * ((evenBivarF α z u - evenUpperEval α z 0 -
          u * evenUpperEval α z 1 - u ^ 2 * evenUpperEval α z 2) / u) := by
      rw [tsum_mul_left, hshift2]
    have hC' : (∑' n : ℕ, z * (α ^ 2 + (1 - α) ^ 2) * (u ^ (n + 2) * evenUpperEval α z (n + 2))) =
        z * (α ^ 2 + (1 - α) ^ 2) * ∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 2) := by
      rw [tsum_mul_left]
    conv_lhs => rw [hrew]
    rw [Summable.tsum_add (hsA.add hsB) hsC, Summable.tsum_add hsA hsB, hshift1', hshift2', hC']
  have hf0 := evenUpperEval_zero hα0 hα1 hz
  have hf1 := evenUpperEval_one hα0 hα1 hz
  have hQ := evenExtraQEval_eq hα0 hα1 hz
  rw [hQ] at hf0 hf1
  have hsub : (∑' n : ℕ, u ^ (n + 2) * evenUpperEval α z (n + 2)) =
      evenBivarF α z u - evenUpperEval α z 0 - u * evenUpperEval α z 1 := by linarith [hF0]
  rw [hsub] at htail_rec
  have hneQ : 1 - z * α ^ 2 ≠ 0 := one_sub_mul_sq_ne_zero hα0 hα1 hz
  have htail_u : u * (evenBivarF α z u - evenUpperEval α z 0 - u * evenUpperEval α z 1) =
      u * (z * α * (1 - α) * (u * (evenBivarF α z u - evenUpperEval α z 0))) +
        z * α * (1 - α) * (evenBivarF α z u - evenUpperEval α z 0 -
          u * evenUpperEval α z 1 - u ^ 2 * evenUpperEval α z 2) +
        u * (z * (α ^ 2 + (1 - α) ^ 2) *
          (evenBivarF α z u - evenUpperEval α z 0 - u * evenUpperEval α z 1)) := by
    have h1 := congrArg (u * ·) htail_rec
    field_simp [hu0] at h1 ⊢
    linarith
  have hf0_q : (1 - z * α ^ 2) * evenUpperEval α z 0 =
      (1 - z * α ^ 2) * (1 + z * α * (1 - α) * evenUpperEval α z 1 +
          z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 0) +
        z * α * (1 - α) * (z * α * (1 - α) * evenLowerEval α z 0) := by
    have h1 := congrArg ((1 - z * α ^ 2) * ·) hf0
    field_simp [hneQ] at h1 ⊢
    linarith
  have hf1_q : (1 - z * α ^ 2) * evenUpperEval α z 1 =
      (1 - z * α ^ 2) * (z * α * (1 - α) * evenUpperEval α z 0 +
          z * α * (1 - α) * evenUpperEval α z 2 +
          z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 1) +
        z * (1 - α) ^ 2 * (z * α * (1 - α) * evenLowerEval α z 0) := by
    have h1 := congrArg ((1 - z * α ^ 2) * ·) hf1
    field_simp [hneQ] at h1 ⊢
    linarith
  have hcomb := congrArg (· / (u * (1 - z * α ^ 2))) (show u * (1 - z * α ^ 2) * evenBivarF α z u =
      u * (1 - z * α ^ 2) * (z * α * (1 - α) * u * evenBivarF α z u) +
        (1 - z * α ^ 2) * (z * α * (1 - α) * (evenBivarF α z u - evenUpperEval α z 0)) +
        u * (1 - z * α ^ 2) * (z * (α ^ 2 + (1 - α) ^ 2) * evenBivarF α z u) +
        u ^ 2 * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 +
        u * (1 - z * α ^ 2) + u * z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 by
    linear_combination (1 - z * α ^ 2) * htail_u + u * hf0_q + u ^ 2 * hf1_q)
  have hnz : u * (1 - z * α ^ 2) ≠ 0 := mul_ne_zero hu0 hneQ
  rw [mul_div_cancel_left₀ _ hnz] at hcomb
  nth_rw 1 [hcomb]
  field_simp [hu0, hneQ]

/-- Functional equation for `evenBivarG` (`main.tex` lines 685–686) when `u ≠ 0` and `|u| ≤ 1`. -/
theorem evenBivarG_functional_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    evenBivarG α z u =
      z * α * (1 - α) * u * evenBivarG α z u +
        z * α * (1 - α) / u * (evenBivarG α z u - evenLowerEval α z 0) +
        z * (α ^ 2 + (1 - α) ^ 2) * evenBivarG α z u +
        z * α * (1 - α) * evenUpperEval α z 0 +
        z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 / (1 - z * α ^ 2) := by
  have hsum : Summable (fun n : ℕ ↦ u ^ n * evenLowerEval α z n) :=
    summable_evenBivarG hα0 hα1 hz hu
  have hsplit := hsum.tsum_eq_zero_add
  have htail : Summable (fun n : ℕ ↦ u ^ (n + 1) * evenLowerEval α z (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hG0 : evenBivarG α z u =
      evenLowerEval α z 0 + ∑' n : ℕ, u ^ (n + 1) * evenLowerEval α z (n + 1) := by
    rw [evenBivarG_def, hsplit, pow_zero, one_mul]
  have hshift1 : (∑' n : ℕ, u ^ (n + 1) * evenLowerEval α z n) = u * evenBivarG α z u := by
    rw [evenBivarG_def, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [pow_succ']; ring
  have hshift2 : (∑' n : ℕ, u ^ (n + 1) * evenLowerEval α z (n + 2)) =
      (evenBivarG α z u - evenLowerEval α z 0 - u * evenLowerEval α z 1) / u := by
    have hsplit2 := htail.tsum_eq_zero_add
    have hsum2 : (∑' n : ℕ, u ^ (n + 2) * evenLowerEval α z (n + 2)) =
        u * ∑' n : ℕ, u ^ (n + 1) * evenLowerEval α z (n + 2) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [pow_succ']; ring
    have htail2 : (∑' n : ℕ, u ^ (n + 2) * evenLowerEval α z (n + 2)) =
        evenBivarG α z u - evenLowerEval α z 0 - u * evenLowerEval α z 1 := by
      rw [hG0, hsplit2]; simp only [zero_add, pow_one]; ring
    rw [eq_div_iff hu0]; linarith
  have htail_rec : (∑' n : ℕ, u ^ (n + 1) * evenLowerEval α z (n + 1)) =
      z * α * (1 - α) * (u * evenBivarG α z u) +
        z * α * (1 - α) * ((evenBivarG α z u - evenLowerEval α z 0 -
          u * evenLowerEval α z 1) / u) +
        z * (α ^ 2 + (1 - α) ^ 2) * (evenBivarG α z u - evenLowerEval α z 0) := by
    have hrew : (∑' n : ℕ, u ^ (n + 1) * evenLowerEval α z (n + 1)) =
        ∑' n : ℕ, (z * α * (1 - α) * (u ^ (n + 1) * evenLowerEval α z n) +
          z * α * (1 - α) * (u ^ (n + 1) * evenLowerEval α z (n + 2)) +
          z * (α ^ 2 + (1 - α) ^ 2) * (u ^ (n + 1) * evenLowerEval α z (n + 1))) := by
      refine tsum_congr fun n ↦ ?_
      nth_rw 1 [evenLowerEval_succ hα0 hα1 hz n]; ring
    have hsA : Summable (fun n : ℕ ↦
        z * α * (1 - α) * (u ^ (n + 1) * evenLowerEval α z n)) := by
      have := (hsum.mul_left u).mul_left (z * α * (1 - α))
      refine this.congr fun n ↦ ?_
      rw [pow_succ']; ring
    have hsB : Summable (fun n : ℕ ↦
        z * α * (1 - α) * (u ^ (n + 1) * evenLowerEval α z (n + 2))) := by
      have htail2 : Summable (fun n : ℕ ↦ u ^ (n + 2) * evenLowerEval α z (n + 2)) :=
        (summable_nat_add_iff 2).mpr hsum
      have := (htail2.mul_left u⁻¹).mul_left (z * α * (1 - α))
      refine this.congr fun n ↦ ?_
      rw [pow_succ' u (n + 1)]
      have hcancel : u⁻¹ * (u * u ^ (n + 1)) = u ^ (n + 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      calc
        z * α * (1 - α) * (u⁻¹ * (u * u ^ (n + 1) * evenLowerEval α z (n + 2)))
          = z * α * (1 - α) * (u⁻¹ * (u * u ^ (n + 1)) * evenLowerEval α z (n + 2)) := by ring
        _ = z * α * (1 - α) * (u ^ (n + 1) * evenLowerEval α z (n + 2)) := by rw [hcancel]
    have hsC : Summable (fun n : ℕ ↦
        z * (α ^ 2 + (1 - α) ^ 2) * (u ^ (n + 1) * evenLowerEval α z (n + 1))) :=
      htail.mul_left _
    have hshift1' : (∑' n : ℕ, z * α * (1 - α) * (u ^ (n + 1) * evenLowerEval α z n)) =
        z * α * (1 - α) * (u * evenBivarG α z u) := by
      rw [tsum_mul_left, hshift1]
    have hshift2' : (∑' n : ℕ, z * α * (1 - α) * (u ^ (n + 1) * evenLowerEval α z (n + 2))) =
        z * α * (1 - α) * ((evenBivarG α z u - evenLowerEval α z 0 -
          u * evenLowerEval α z 1) / u) := by
      rw [tsum_mul_left, hshift2]
    have hC' : (∑' n : ℕ, z * (α ^ 2 + (1 - α) ^ 2) * (u ^ (n + 1) * evenLowerEval α z (n + 1))) =
        z * (α ^ 2 + (1 - α) ^ 2) * (evenBivarG α z u - evenLowerEval α z 0) := by
      rw [tsum_mul_left]
      congr 1
      linarith
    conv_lhs => rw [hrew]
    rw [Summable.tsum_add (hsA.add hsB) hsC, Summable.tsum_add hsA hsB, hshift1', hshift2', hC']
  have hg0 := evenLowerEval_zero_eq hα0 hα1 hz
  have hQ := evenExtraQEval_eq hα0 hα1 hz
  rw [hQ] at hg0
  have hsub : (∑' n : ℕ, u ^ (n + 1) * evenLowerEval α z (n + 1)) =
      evenBivarG α z u - evenLowerEval α z 0 := by linarith [hG0]
  rw [hsub] at htail_rec
  have hneQ : 1 - z * α ^ 2 ≠ 0 := one_sub_mul_sq_ne_zero hα0 hα1 hz
  have htail_u : u * (evenBivarG α z u - evenLowerEval α z 0) =
      u * (z * α * (1 - α) * (u * evenBivarG α z u)) +
        z * α * (1 - α) * (evenBivarG α z u - evenLowerEval α z 0 - u * evenLowerEval α z 1) +
        u * (z * (α ^ 2 + (1 - α) ^ 2) * (evenBivarG α z u - evenLowerEval α z 0)) := by
    have h1 := congrArg (u * ·) htail_rec
    field_simp [hu0] at h1 ⊢
    linarith
  have hg0_q : (1 - z * α ^ 2) * evenLowerEval α z 0 =
      (1 - z * α ^ 2) * (z * α * (1 - α) * evenUpperEval α z 0 +
          z * α * (1 - α) * evenLowerEval α z 1 +
          z * (α ^ 2 + (1 - α) ^ 2) * evenLowerEval α z 0) +
        z * α * (1 - α) * (z * α * (1 - α) * evenLowerEval α z 0) := by
    have h1 := congrArg ((1 - z * α ^ 2) * ·) hg0
    field_simp [hneQ] at h1 ⊢
    linarith
  have hcomb := congrArg (· / (u * (1 - z * α ^ 2))) (show u * (1 - z * α ^ 2) * evenBivarG α z u =
      u * (1 - z * α ^ 2) * (z * α * (1 - α) * u * evenBivarG α z u) +
        (1 - z * α ^ 2) * (z * α * (1 - α) * (evenBivarG α z u - evenLowerEval α z 0)) +
        u * (1 - z * α ^ 2) * (z * (α ^ 2 + (1 - α) ^ 2) * evenBivarG α z u) +
        u * (1 - z * α ^ 2) * (z * α * (1 - α) * evenUpperEval α z 0) +
        u * (z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0) by
    linear_combination (1 - z * α ^ 2) * htail_u + u * hg0_q)
  have hnz : u * (1 - z * α ^ 2) ≠ 0 := mul_ne_zero hu0 hneQ
  rw [mul_div_cancel_left₀ _ hnz] at hcomb
  nth_rw 1 [hcomb]
  field_simp [hu0, hneQ]

/-- Implicit quadratic kernel equation for `evenBivarF` (`main.tex` lines 690–695), valid for all
`|u| ≤ 1` (including `u = 0`). -/
theorem evenDenom_mul_evenBivarF {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    evenDenom α z u * evenBivarF α z u =
      -u * z * α ^ 2 + z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 * u -
        z * α * (1 - α) * evenUpperEval α z 0 + z ^ 2 * α ^ 3 * (1 - α) * evenUpperEval α z 0 +
        u + u ^ 2 * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 := by
  by_cases hu0 : u = 0
  · subst hu0; simp [evenDenom_def]; ring
  · have hfe := evenBivarF_functional_eq hα0 hα1 hz hu hu0
    have hneQ : 1 - z * α ^ 2 ≠ 0 := one_sub_mul_sq_ne_zero hα0 hα1 hz
    have hfe' : u * (1 - z * α ^ 2) * evenBivarF α z u =
        u * (1 - z * α ^ 2) * (z * α * (1 - α) * u * evenBivarF α z u +
          z * α * (1 - α) / u * (evenBivarF α z u - evenUpperEval α z 0) +
          z * (α ^ 2 + (1 - α) ^ 2) * evenBivarF α z u +
          u * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 / (1 - z * α ^ 2) + 1 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 / (1 - z * α ^ 2)) :=
      congrArg (u * (1 - z * α ^ 2) * ·) hfe
    have hrhs : u * (1 - z * α ^ 2) * (z * α * (1 - α) * u * evenBivarF α z u +
          z * α * (1 - α) / u * (evenBivarF α z u - evenUpperEval α z 0) +
          z * (α ^ 2 + (1 - α) ^ 2) * evenBivarF α z u +
          u * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 / (1 - z * α ^ 2) + 1 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 / (1 - z * α ^ 2)) =
        (1 - z * α ^ 2) * (z * α * (1 - α) * u ^ 2 * evenBivarF α z u +
          z * α * (1 - α) * (evenBivarF α z u - evenUpperEval α z 0) +
          u * z * (α ^ 2 + (1 - α) ^ 2) * evenBivarF α z u + u) +
          u ^ 2 * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 +
          u * z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 := by
      field_simp [hu0, hneQ]; ring
    rw [hrhs] at hfe'
    rw [evenDenom_def]
    linear_combination hfe'

/-- Implicit quadratic kernel equation for `evenBivarG` (`main.tex` lines 696–700), valid for all
`|u| ≤ 1`. -/
theorem evenDenom_mul_evenBivarG {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    evenDenom α z u * evenBivarG α z u =
      -(z * α * (1 - α) * (-z * α * (1 - α) * evenLowerEval α z 0 * u + evenLowerEval α z 0 -
        evenLowerEval α z 0 * z * α ^ 2 + z * α ^ 2 * evenUpperEval α z 0 * u -
        evenUpperEval α z 0 * u)) := by
  by_cases hu0 : u = 0
  · subst hu0; simp [evenDenom_def]; ring
  · have hge := evenBivarG_functional_eq hα0 hα1 hz hu hu0
    have hneQ : 1 - z * α ^ 2 ≠ 0 := one_sub_mul_sq_ne_zero hα0 hα1 hz
    have hge' : u * (1 - z * α ^ 2) * evenBivarG α z u =
        u * (1 - z * α ^ 2) * (z * α * (1 - α) * u * evenBivarG α z u +
          z * α * (1 - α) / u * (evenBivarG α z u - evenLowerEval α z 0) +
          z * (α ^ 2 + (1 - α) ^ 2) * evenBivarG α z u +
          z * α * (1 - α) * evenUpperEval α z 0 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 / (1 - z * α ^ 2)) :=
      congrArg (u * (1 - z * α ^ 2) * ·) hge
    have hrhs : u * (1 - z * α ^ 2) * (z * α * (1 - α) * u * evenBivarG α z u +
          z * α * (1 - α) / u * (evenBivarG α z u - evenLowerEval α z 0) +
          z * (α ^ 2 + (1 - α) ^ 2) * evenBivarG α z u +
          z * α * (1 - α) * evenUpperEval α z 0 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 / (1 - z * α ^ 2)) =
        (1 - z * α ^ 2) * (z * α * (1 - α) * u ^ 2 * evenBivarG α z u +
          z * α * (1 - α) * (evenBivarG α z u - evenLowerEval α z 0) +
          u * z * (α ^ 2 + (1 - α) ^ 2) * evenBivarG α z u +
          u * z * α * (1 - α) * evenUpperEval α z 0) +
          u * z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 := by
      field_simp [hu0, hneQ]
    rw [hrhs] at hge'
    rw [evenDenom_def]
    linear_combination hge'

/-- Denominator vanishes at `u = r2Root α z`. -/
theorem evenDenom_r2Root {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) (hz0 : z ≠ 0) :
    evenDenom α z (r2Root α z) = 0 := by
  rw [evenDenom_eq_mul_roots hα0 hα1 hz hz0, sub_self, mul_zero]

/-- Evaluating the implicit kernel equations at `u = r2Root α z` annihilates the numerators. -/
theorem numer_r2Root_eq_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) (hz0 : z ≠ 0) :
    (-r2Root α z * z * α ^ 2 + z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 * r2Root α z -
        z * α * (1 - α) * evenUpperEval α z 0 + z ^ 2 * α ^ 3 * (1 - α) * evenUpperEval α z 0 +
        r2Root α z + r2Root α z ^ 2 * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 = 0) ∧
      (-z * α * (1 - α) * evenLowerEval α z 0 * r2Root α z + evenLowerEval α z 0 -
        evenLowerEval α z 0 * z * α ^ 2 + z * α ^ 2 * evenUpperEval α z 0 * r2Root α z -
        evenUpperEval α z 0 * r2Root α z = 0) := by
  have hr2_le : |r2Root α z| ≤ 1 := le_of_lt (zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0).2.1
  have hden0 := evenDenom_r2Root hα0 hα1 hz hz0
  have hF := evenDenom_mul_evenBivarF hα0.le hα1.le hz hr2_le
  have hG := evenDenom_mul_evenBivarG hα0.le hα1.le hz hr2_le
  rw [hden0, zero_mul] at hF hG
  have hzα : z * α * (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz0 hα0.ne') (sub_ne_zero.mpr hα1.ne')
  refine ⟨hF.symm, ?_⟩
  have hG' := neg_eq_zero.mp hG.symm
  exact (mul_eq_zero.mp hG').resolve_left hzα

private theorem r2Root_denom_setup {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    r2Root α z ≠ 0 ∧ -1 + z * α ^ 2 ≠ 0 ∧ z * α * (1 - α) ≠ 0 ∧
      z * α * (1 - α) * r2Root α z ^ 2 - (1 - z * (α ^ 2 + (1 - α) ^ 2)) * r2Root α z +
        z * α * (1 - α) = 0 := by
  have hbounds := zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0
  have hr2_ne : r2Root α z ≠ 0 := by rw [← abs_pos]; exact hbounds.1
  have hneQ : -1 + z * α ^ 2 ≠ 0 := by
    have h1 := one_sub_mul_sq_ne_zero hα0.le hα1.le hz
    intro h; exact h1 (by linarith)
  have hden : z * α * (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz0 hα0.ne') (sub_ne_zero.mpr hα1.ne')
  exact ⟨hr2_ne, hneQ, hden, r2Root_eq_inv_iff_quadratic hα0 hα1 hz hz0⟩

/-- Cancelled rational formula for `evenBivarF α z u` when `0 < α < 1`, `|z| < 1`, `z ≠ 0`,
`|u| ≤ 1`, and `u ≠ r2Root α z` (`main.tex` lines 717–719). -/
theorem evenBivarF_eq_of_ne_r2Root {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (hu : |u| ≤ 1) (hur2 : u ≠ r2Root α z) :
    evenBivarF α z u =
      (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1 +
          u * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0) /
        (z * α * (1 - α) * (-1 + z * α ^ 2) * (u - r1Root α z)) := by
  have hbounds := zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0
  have hur1 : u - r1Root α z ≠ 0 := by
    intro heq
    have : |u| = |r1Root α z| := congrArg abs (sub_eq_zero.mp heq)
    linarith [hbounds.2.2]
  have ⟨_, hneQ, hden, _⟩ := r2Root_denom_setup hα0 hα1 hz hz0
  have hden_ne : z * α * (1 - α) * (-1 + z * α ^ 2) ≠ 0 := mul_ne_zero hden hneQ
  have hnum0 := (numer_r2Root_eq_zero hα0 hα1 hz hz0).1
  have hF := evenDenom_mul_evenBivarF hα0.le hα1.le hz hu
  rw [evenDenom_eq_mul_roots hα0 hα1 hz hz0] at hF
  have hfac :
      (-u * z * α ^ 2 + z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 * u -
          z * α * (1 - α) * evenUpperEval α z 0 + z ^ 2 * α ^ 3 * (1 - α) * evenUpperEval α z 0 +
          u + u ^ 2 * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0) =
        (u - r2Root α z) * (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 -
          z * α ^ 2 + z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1 +
          u * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0) := by
    linear_combination hnum0
  rw [hfac] at hF
  rw [eq_div_iff (mul_ne_zero hden_ne hur1)]
  exact mul_right_cancel₀ (sub_ne_zero.mpr hur2) (by linear_combination hF)

/-- Cancelled rational formula for `evenBivarG α z u` when `0 < α < 1`, `|z| < 1`, `z ≠ 0`,
`|u| ≤ 1`, and `u ≠ r2Root α z` (`main.tex` lines 723–725). -/
theorem evenBivarG_eq_of_ne_r2Root {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (hu : |u| ≤ 1) (hur2 : u ≠ r2Root α z) :
    evenBivarG α z u =
      -(-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
          evenUpperEval α z 0) /
        ((-1 + z * α ^ 2) * (u - r1Root α z)) := by
  have hbounds := zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0
  have hur1 : u - r1Root α z ≠ 0 := by
    intro heq
    have : |u| = |r1Root α z| := congrArg abs (sub_eq_zero.mp heq)
    linarith [hbounds.2.2]
  have ⟨_, hneQ, hzα, _⟩ := r2Root_denom_setup hα0 hα1 hz hz0
  have hnum0 := (numer_r2Root_eq_zero hα0 hα1 hz hz0).2
  have hG := evenDenom_mul_evenBivarG hα0.le hα1.le hz hu
  rw [evenDenom_eq_mul_roots hα0 hα1 hz hz0] at hG
  have hfac :
      -(z * α * (1 - α) * (-z * α * (1 - α) * evenLowerEval α z 0 * u + evenLowerEval α z 0 -
          evenLowerEval α z 0 * z * α ^ 2 + z * α ^ 2 * evenUpperEval α z 0 * u -
          evenUpperEval α z 0 * u)) =
        (z * α * (1 - α) * (u - r2Root α z)) *
          (-(-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
            evenUpperEval α z 0)) := by
    linear_combination -(z * α * (1 - α)) * hnum0
  rw [hfac] at hG
  rw [eq_div_iff (mul_ne_zero hneQ hur1)]
  exact mul_right_cancel₀ hzα (mul_right_cancel₀ (sub_ne_zero.mpr hur2) (by linear_combination hG))

/-- Implicit formula for `evenUpperEval α z 0` at `u = 0` (`main.tex` lines 728–729). -/
theorem evenUpperEval_zero_eq_r1Root {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    evenUpperEval α z 0 =
      (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) /
        (z * α * (1 - α) * (-1 + z * α ^ 2) * (-r1Root α z)) := by
  have hr2_ne : 0 ≠ r2Root α z := fun h ↦ by
    have := (zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0).1
    rw [← h, abs_zero] at this
    exact lt_irrefl 0 this
  have h := evenBivarF_eq_of_ne_r2Root hα0 hα1 hz hz0 (by simp) hr2_ne
  simpa using h

/-- Implicit formula for `evenLowerEval α z 0` at `u = 0` (`main.tex` lines 730–732). -/
theorem evenLowerEval_zero_eq_r1Root {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    evenLowerEval α z 0 =
      (-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
          evenUpperEval α z 0) /
        ((-1 + z * α ^ 2) * r1Root α z) := by
  have hr2_ne : 0 ≠ r2Root α z := fun h ↦ by
    have := (zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0).1
    rw [← h, abs_zero] at this
    exact lt_irrefl 0 this
  have h := evenBivarG_eq_of_ne_r2Root hα0 hα1 hz hz0 (by simp) hr2_ne
  simp only [evenBivarG_zero, zero_sub] at h
  have h1 := (zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0).2.2
  have hr1_ne : r1Root α z ≠ 0 := by rw [← abs_pos]; linarith
  have hneQ := (r2Root_denom_setup hα0 hα1 hz hz0).2.1
  nth_rw 1 [h]
  rw [div_eq_div_iff (mul_ne_zero hneQ (neg_ne_zero.mpr hr1_ne)) (mul_ne_zero hneQ hr1_ne)]
  ring

private theorem inv_sub_r1Root_hasSum {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (hu : |u * r2Root α z| < 1) :
    HasSum (fun j : ℕ ↦ (-(r2Root α z ^ (j + 1))) * u ^ j) (1 / (u - r1Root α z)) := by
  have hr2_ne : r2Root α z ≠ 0 := by
    rw [← abs_pos]; exact (zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0).1
  have hgeom := (hasSum_geometric_of_abs_lt_one hu).mul_left (-r2Root α z)
  have heq : (-r2Root α z) * (1 - u * r2Root α z)⁻¹ = 1 / (u - r1Root α z) := by
    rw [r1Root_def]
    have h1 : 1 - u * r2Root α z ≠ 0 := by linarith [abs_lt.mp hu]
    have h2 : u - 1 / r2Root α z ≠ 0 := fun h ↦ by
      have : u * r2Root α z = 1 := by
        have h' := sub_eq_zero.mp h
        rw [h', one_div_mul_cancel hr2_ne]
      linarith [abs_lt.mp hu]
    rw [eq_div_iff h2]
    have hmul : -r2Root α z * (u - 1 / r2Root α z) = 1 - u * r2Root α z := by
      field_simp [hr2_ne]; ring
    calc
      -r2Root α z * (1 - u * r2Root α z)⁻¹ * (u - 1 / r2Root α z)
        = (-r2Root α z * (u - 1 / r2Root α z)) * (1 - u * r2Root α z)⁻¹ := by ring
      _ = (1 - u * r2Root α z) * (1 - u * r2Root α z)⁻¹ := by rw [hmul]
      _ = 1 := mul_inv_cancel₀ h1
  rw [heq] at hgeom
  refine hgeom.congr_fun fun j ↦ ?_
  rw [mul_pow, pow_succ]; ring

private theorem evenLowerEval_eq_const_mul_r2Root {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) (hz0 : z ≠ 0) (j : ℕ) :
    evenLowerEval α z j =
      ((-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
          evenUpperEval α z 0) / (-1 + z * α ^ 2)) * r2Root α z ^ (j + 1) := by
  set C := (-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
    evenUpperEval α z 0) / (-1 + z * α ^ 2)
  have ⟨hr2_ne, hneQ, hden, hq⟩ := r2Root_denom_setup hα0 hα1 hz hz0
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · have h0 := evenLowerEval_zero_eq_r1Root hα0 hα1 hz hz0
      rw [r1Root_def] at h0
      rw [h0, pow_one]
      dsimp [C]
      field_simp [hneQ, hr2_ne]
    · have hg0 := evenLowerEval_zero_eq hα0.le hα1.le hz
      rw [evenExtraQEval_eq hα0.le hα1.le hz] at hg0
      have hg0' := ih 0 (by omega)
      have hnum0 := (numer_r2Root_eq_zero hα0 hα1 hz hz0).2
      have hlin : z * α * (1 - α) * evenLowerEval α z 1 =
          evenLowerEval α z 0 - z * α * (1 - α) * evenUpperEval α z 0 -
            z * (α ^ 2 + (1 - α) ^ 2) * evenLowerEval α z 0 -
            z * α * (1 - α) * (z * α * (1 - α) * evenLowerEval α z 0 / (1 - z * α ^ 2)) := by
        linarith
      have hstep : z * α * (1 - α) * r2Root α z * (1 - z * α ^ 2) * evenLowerEval α z 1 =
          z * α * (1 - α) * r2Root α z * (1 - z * α ^ 2) *
            (evenLowerEval α z 0 * r2Root α z) := by
        have h1 : (1 - z * α ^ 2) * (z * α * (1 - α) * evenLowerEval α z 1) =
            (1 - z * α ^ 2) *
                (evenLowerEval α z 0 - z * (α ^ 2 + (1 - α) ^ 2) * evenLowerEval α z 0) -
              z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 -
              z * α * (1 - α) * (1 - z * α ^ 2) * evenUpperEval α z 0 := by
          field_simp [show 1 - z * α ^ 2 ≠ 0 by intro h; exact hneQ (by linarith)] at hlin
          linarith
        have h2 : (1 - z * α ^ 2) * evenUpperEval α z 0 * r2Root α z =
            (1 - z * α ^ 2 - z * α * (1 - α) * r2Root α z) * evenLowerEval α z 0 := by
          linarith
        calc
          z * α * (1 - α) * r2Root α z * (1 - z * α ^ 2) * evenLowerEval α z 1
            = r2Root α z * ((1 - z * α ^ 2) * (z * α * (1 - α) * evenLowerEval α z 1)) := by ring
          _ = r2Root α z * ((1 - z * α ^ 2) * (evenLowerEval α z 0 -
                z * (α ^ 2 + (1 - α) ^ 2) * evenLowerEval α z 0) -
                z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0) -
                z * α * (1 - α) * ((1 - z * α ^ 2) * evenUpperEval α z 0 * r2Root α z) := by
              rw [h1]; ring
          _ = (1 - z * α ^ 2) * evenLowerEval α z 0 *
                ((1 - z * (α ^ 2 + (1 - α) ^ 2)) * r2Root α z - z * α * (1 - α)) := by
              rw [h2]; ring
          _ = (1 - z * α ^ 2) * evenLowerEval α z 0 *
                (z * α * (1 - α) * r2Root α z ^ 2) := by
              rw [show (1 - z * (α ^ 2 + (1 - α) ^ 2)) * r2Root α z - z * α * (1 - α) =
                z * α * (1 - α) * r2Root α z ^ 2 by linarith]
          _ = z * α * (1 - α) * r2Root α z * (1 - z * α ^ 2) *
                (evenLowerEval α z 0 * r2Root α z) := by ring
      have hnz : z * α * (1 - α) * r2Root α z * (1 - z * α ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hden hr2_ne) (fun h ↦ hneQ (by linarith))
      have hg1 : evenLowerEval α z 1 = evenLowerEval α z 0 * r2Root α z :=
        mul_left_cancel₀ hnz hstep
      rw [hg1, hg0']; ring
    · have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hrec := evenLowerEval_succ hα0.le hα1.le hz k
      rw [hk1, hk0] at hrec
      have hmul : z * α * (1 - α) * evenLowerEval α z (k + 2) =
          z * α * (1 - α) * (C * r2Root α z ^ (k + 2 + 1)) := by
        have hpow1 : r2Root α z ^ (k + 2) = r2Root α z ^ (k + 1) * r2Root α z := pow_succ _ _
        have hpow2 : r2Root α z ^ (k + 3) = r2Root α z ^ (k + 1) * r2Root α z ^ 2 := by
          rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
        have hrec' : C * r2Root α z ^ (k + 2) =
            z * α * (1 - α) * (C * r2Root α z ^ (k + 1)) +
              z * α * (1 - α) * evenLowerEval α z (k + 2) +
              z * (α ^ 2 + (1 - α) ^ 2) * (C * r2Root α z ^ (k + 2)) := by
          simpa only [show k + 1 + 1 = k + 2 by omega] using hrec
        rw [show k + 2 + 1 = k + 3 by omega, hpow2]
        rw [hpow1] at hrec'
        linear_combination -(C * r2Root α z ^ (k + 1)) * hq - hrec'
      exact mul_left_cancel₀ hden hmul

/-- Exact `[u^j] G(u)` formula (`main.tex` lines 739–740) for all `j : ℕ` when `0 < α < 1`,
`|z| < 1`, and `z ≠ 0`. -/
theorem evenLowerEval_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) (hz0 : z ≠ 0)
    (j : ℕ) :
    evenLowerEval α z j =
      ((-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
          evenUpperEval α z 0) / (-1 + z * α ^ 2)) * r2Root α z ^ (j + 1) :=
  evenLowerEval_eq_const_mul_r2Root hα0 hα1 hz hz0 j

private theorem evenUpperEval_one_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    evenUpperEval α z 1 =
      -r2Root α z ^ (1 + 1) *
          (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
            z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) /
          (z * α * (1 - α) * (-1 + z * α ^ 2)) -
        r2Root α z ^ 1 * (z * (1 - α) ^ 2 * evenLowerEval α z 0) / (-1 + z * α ^ 2) := by
  have ⟨hr2_ne, hneQ, hden, hq⟩ := r2Root_denom_setup hα0 hα1 hz hz0
  have hf0 := evenUpperEval_zero hα0.le hα1.le hz
  rw [evenExtraQEval_eq hα0.le hα1.le hz] at hf0
  have h0 := evenUpperEval_zero_eq_r1Root hα0 hα1 hz hz0
  rw [r1Root_def] at h0
  have h0' : evenUpperEval α z 0 * (z * α * (1 - α) * (-1 + z * α ^ 2)) =
      -r2Root α z * (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
        z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) := by
    rw [h0]; field_simp [hden, hneQ, hr2_ne]
  have h1_rhs :
      -r2Root α z ^ (1 + 1) *
            (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
              z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) /
            (z * α * (1 - α) * (-1 + z * α ^ 2)) -
          r2Root α z ^ 1 * (z * (1 - α) ^ 2 * evenLowerEval α z 0) / (-1 + z * α ^ 2) =
        r2Root α z * evenUpperEval α z 0 -
          r2Root α z * z * (1 - α) ^ 2 * evenLowerEval α z 0 / (-1 + z * α ^ 2) := by
    have hrhs' : r2Root α z * (evenUpperEval α z 0 * (z * α * (1 - α) * (-1 + z * α ^ 2))) =
        -r2Root α z ^ (1 + 1) *
          (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
            z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) := by
      rw [h0']; ring
    rw [← hrhs']
    field_simp [hden, hneQ]
  rw [h1_rhs]
  have hf0_q : (-1 + z * α ^ 2) * (z * α * (1 - α) * evenUpperEval α z 1) =
      (-1 + z * α ^ 2) *
          (evenUpperEval α z 0 - 1 - z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 0) +
        z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 := by
    field_simp [show 1 - z * α ^ 2 ≠ 0 by intro h; exact hneQ (by linarith)] at hf0
    linarith
  have hA : z * α * (1 - α) * (-1 + z * α ^ 2) * evenUpperEval α z 0 =
      -r2Root α z * (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
        z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) := by
    have h0' : evenUpperEval α z 0 * (z * α * (1 - α) * (-1 + z * α ^ 2) * (-1 / r2Root α z)) =
        r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1 := by
      rw [h0]; field_simp [hden, hneQ, hr2_ne]
    field_simp [hr2_ne] at h0'
    linarith
  have hmul :
      (z * α * (1 - α) * (-1 + z * α ^ 2)) *
        ((-1 + z * α ^ 2) *
            (evenUpperEval α z 0 - 1 - z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 0) +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0) =
      (z * α * (1 - α) * (-1 + z * α ^ 2)) *
        ((-1 + z * α ^ 2) * (z * α * (1 - α) * r2Root α z * evenUpperEval α z 0) -
          z * α * (1 - α) * r2Root α z * z * (1 - α) ^ 2 * evenLowerEval α z 0) := by
    have hL :
        (z * α * (1 - α) * (-1 + z * α ^ 2)) *
          ((-1 + z * α ^ 2) *
              (evenUpperEval α z 0 - 1 - z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 0) +
            z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0) =
        (-1 + z * α ^ 2) * (1 - z * (α ^ 2 + (1 - α) ^ 2)) *
            (z * α * (1 - α) * (-1 + z * α ^ 2) * evenUpperEval α z 0) -
          z * α * (1 - α) * (-1 + z * α ^ 2) ^ 2 +
          z ^ 3 * α ^ 3 * (1 - α) ^ 3 * (-1 + z * α ^ 2) * evenLowerEval α z 0 := by ring
    have hR :
        (z * α * (1 - α) * (-1 + z * α ^ 2)) *
          ((-1 + z * α ^ 2) * (z * α * (1 - α) * r2Root α z * evenUpperEval α z 0) -
            z * α * (1 - α) * r2Root α z * z * (1 - α) ^ 2 * evenLowerEval α z 0) =
        z * α * (1 - α) * (-1 + z * α ^ 2) * r2Root α z *
            (z * α * (1 - α) * (-1 + z * α ^ 2) * evenUpperEval α z 0) -
          z ^ 3 * α ^ 2 * (1 - α) ^ 4 * (-1 + z * α ^ 2) * r2Root α z * evenLowerEval α z 0 := by
      ring
    rw [hL, hR, hA]
    linear_combination
      (-1 + z * α ^ 2) * (1 - z * α ^ 2 + z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 +
        z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 * r2Root α z) * hq
  have hmul_nz : z * α * (1 - α) * (-1 + z * α ^ 2) ≠ 0 := mul_ne_zero hden hneQ
  have hcore := mul_left_cancel₀ hmul_nz hmul
  have htarget : (-1 + z * α ^ 2) * (z * α * (1 - α) * evenUpperEval α z 1) =
      (-1 + z * α ^ 2) * (z * α * (1 - α) * (r2Root α z * evenUpperEval α z 0 -
        r2Root α z * z * (1 - α) ^ 2 * evenLowerEval α z 0 / (-1 + z * α ^ 2))) := by
    have hdiv : (-1 + z * α ^ 2) * (z * α * (1 - α) * (r2Root α z * evenUpperEval α z 0 -
        r2Root α z * z * (1 - α) ^ 2 * evenLowerEval α z 0 / (-1 + z * α ^ 2))) =
        (-1 + z * α ^ 2) * (z * α * (1 - α) * r2Root α z * evenUpperEval α z 0) -
          z * α * (1 - α) * r2Root α z * z * (1 - α) ^ 2 * evenLowerEval α z 0 := by
      field_simp [hneQ]
    rw [hdiv]
    calc
      (-1 + z * α ^ 2) * (z * α * (1 - α) * evenUpperEval α z 1)
        = (-1 + z * α ^ 2) *
              (evenUpperEval α z 0 - 1 - z * (α ^ 2 + (1 - α) ^ 2) * evenUpperEval α z 0) +
            z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 := hf0_q
      _ = (-1 + z * α ^ 2) * (z * α * (1 - α) * r2Root α z * evenUpperEval α z 0) -
            z * α * (1 - α) * r2Root α z * z * (1 - α) ^ 2 * evenLowerEval α z 0 := hcore
  exact mul_left_cancel₀ hden (mul_left_cancel₀ hneQ htarget)

/-- Repaired `[u^j] F(u)` formula (`main.tex` lines 744–749) valid for `1 ≤ j` when `0 < α < 1`,
`|z| < 1`, and `z ≠ 0`. -/
theorem evenUpperEval_eq_of_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    evenUpperEval α z j =
      -r2Root α z ^ (j + 1) *
          (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
            z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) /
          (z * α * (1 - α) * (-1 + z * α ^ 2)) -
        r2Root α z ^ j * (z * (1 - α) ^ 2 * evenLowerEval α z 0) / (-1 + z * α ^ 2) := by
  have ⟨hr2_ne, hneQ, hden, hq⟩ := r2Root_denom_setup hα0 hα1 hz hz0
  set A := r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
    z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1
  set D1 := A / (z * α * (1 - α) * (-1 + z * α ^ 2))
  set D2 := z * (1 - α) ^ 2 * evenLowerEval α z 0 / (-1 + z * α ^ 2)
  set C := -r2Root α z * D1 - D2
  have hgeom_eq : ∀ k : ℕ, 1 ≤ k →
      -r2Root α z ^ (k + 1) * A / (z * α * (1 - α) * (-1 + z * α ^ 2)) -
        r2Root α z ^ k * (z * (1 - α) ^ 2 * evenLowerEval α z 0) / (-1 + z * α ^ 2) =
      C * r2Root α z ^ k := fun k _ ↦ by
    dsimp [C, D1, D2]; rw [pow_succ]; ring
  rw [hgeom_eq j hj]
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · rw [← hgeom_eq 1 (le_refl 1)]; exact evenUpperEval_one_eq hα0 hα1 hz hz0
    · have hf1 := evenUpperEval_one hα0.le hα1.le hz
      rw [evenExtraQEval_eq hα0.le hα1.le hz] at hf1
      have h1 := ih 1 (by omega) (by omega)
      have h0 := evenUpperEval_zero_eq_r1Root hα0 hα1 hz hz0
      rw [r1Root_def] at h0
      have h0C : evenUpperEval α z 0 = -r2Root α z * D1 := by
        dsimp [D1, A]; rw [h0]; field_simp [hden, hneQ, hr2_ne]
      rw [h1, h0C, pow_one] at hf1
      have hf1_mul : z * α * (1 - α) * evenUpperEval α z 2 =
          z * α * (1 - α) * (C * r2Root α z ^ 2) := by
        have hQterm : z * (1 - α) ^ 2 * (z * α * (1 - α) * evenLowerEval α z 0 / (1 - z * α ^ 2)) =
            -(z * α * (1 - α) * D2) := by
          dsimp [D2]; field_simp [hneQ, show 1 - z * α ^ 2 ≠ 0 by intro h; exact hneQ (by linarith)]
          ring
        have hf1' : z * α * (1 - α) * evenUpperEval α z 2 =
            (1 - z * (α ^ 2 + (1 - α) ^ 2)) * (C * r2Root α z) -
              z * α * (1 - α) * (-r2Root α z * D1) + z * α * (1 - α) * D2 := by
          linarith
        rw [hf1']
        have hrel : (1 - z * (α ^ 2 + (1 - α) ^ 2)) * (C * r2Root α z) - z * α * (1 - α) * C =
            z * α * (1 - α) * (C * r2Root α z ^ 2) := by
          linear_combination -C * hq
        have hsubC : -(z * α * (1 - α) * (-r2Root α z * D1)) + z * α * (1 - α) * D2 =
            -(z * α * (1 - α) * C) := by
          dsimp [C]; ring
        linarith [hrel, hsubC]
      exact mul_left_cancel₀ hden hf1_mul
    · have hk1 := ih (k + 1) (by omega) (by omega)
      have hk2 := ih (k + 2) (by omega) (by omega)
      have hrec := evenUpperEval_add_two hα0.le hα1.le hz k
      rw [hk1, hk2] at hrec
      have hmul : z * α * (1 - α) * evenUpperEval α z (k + 3) =
          z * α * (1 - α) * (C * r2Root α z ^ (k + 3)) := by
        have hpow2 : r2Root α z ^ (k + 2) = r2Root α z ^ (k + 1) * r2Root α z := pow_succ _ _
        have hpow3 : r2Root α z ^ (k + 3) = r2Root α z ^ (k + 1) * r2Root α z ^ 2 := by
          rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
        rw [hpow3]
        rw [hpow2] at hrec
        linear_combination -(C * r2Root α z ^ (k + 1)) * hq - hrec
      exact mul_left_cancel₀ hden hmul

private theorem evenUpperEval_eq_const_mul_r2Smooth {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → evenUpperEval α z j = C * r2Smooth α z ^ j := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨0, fun j hj ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp
  · rw [r2Smooth_eq_r2Root hα0 hα1 hz hz0]
    refine ⟨-r2Root α z * (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 -
        z * α ^ 2 + z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) /
        (z * α * (1 - α) * (-1 + z * α ^ 2)) -
        z * (1 - α) ^ 2 * evenLowerEval α z 0 / (-1 + z * α ^ 2), fun j hj ↦ ?_⟩
    rw [evenUpperEval_eq_of_pos hα0 hα1 hz hz0 hj, pow_succ]
    ring

private theorem evenLowerEval_eq_const_mul_r2Smooth {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) :
    ∃ C' : ℝ, ∀ j : ℕ, evenLowerEval α z j = C' * r2Smooth α z ^ (j + 1) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨0, fun j ↦ ?_⟩
    simp
  · rw [r2Smooth_eq_r2Root hα0 hα1 hz hz0]
    refine ⟨(-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
        evenUpperEval α z 0) / (-1 + z * α ^ 2), fun j ↦ ?_⟩
    exact evenLowerEval_eq hα0 hα1 hz hz0 j

/-- Extended summability of `evenBivarF` for all `u` satisfying `|u * r2Smooth α z| < 1`. -/
theorem summable_evenBivarF_of_mul_r2Smooth_lt_one {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) (hu : |u * r2Smooth α z| < 1) :
    Summable (fun n : ℕ ↦ u ^ n * evenUpperEval α z n) := by
  obtain ⟨C, hC⟩ := evenUpperEval_eq_const_mul_r2Smooth hα0 hα1 hz
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable (fun n : ℕ ↦ (u * r2Smooth α z) ^ n) :=
    (hasSum_geometric_of_abs_lt_one hu).summable
  have hmul : Summable (fun n : ℕ ↦ (C * (u * r2Smooth α z)) * (u * r2Smooth α z) ^ n) :=
    hgeom.mul_left _
  refine hmul.congr fun n ↦ ?_
  rw [hC (n + 1) (by omega), pow_succ', pow_succ', mul_pow]
  ring

/-- Extended summability of `evenBivarG` for all `u` satisfying `|u * r2Smooth α z| < 1`. -/
theorem summable_evenBivarG_of_mul_r2Smooth_lt_one {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) (hu : |u * r2Smooth α z| < 1) :
    Summable (fun n : ℕ ↦ u ^ n * evenLowerEval α z n) := by
  obtain ⟨C', hC'⟩ := evenLowerEval_eq_const_mul_r2Smooth hα0 hα1 hz
  have hgeom : Summable (fun n : ℕ ↦ (u * r2Smooth α z) ^ n) :=
    (hasSum_geometric_of_abs_lt_one hu).summable
  have hmul : Summable (fun n : ℕ ↦ (C' * r2Smooth α z) * (u * r2Smooth α z) ^ n) :=
    hgeom.mul_left _
  refine hmul.congr fun n ↦ ?_
  rw [hC' n, pow_succ, mul_pow]
  ring

/-- Extended cancelled rational formula for `evenBivarF α z u` for all `u` with
`|u * r2Root α z| < 1` (including `u = r2Root α z` and an open neighborhood of `u = 1`). -/
theorem evenBivarF_eq_of_mul_r2Root_lt_one {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) (hz0 : z ≠ 0) (hu : |u * r2Root α z| < 1) :
    evenBivarF α z u =
      (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1 +
          u * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0) /
        (z * α * (1 - α) * (-1 + z * α ^ 2) * (u - r1Root α z)) := by
  have ⟨hr2_ne, hneQ, hden, _⟩ := r2Root_denom_setup hα0 hα1 hz hz0
  have h0 := evenUpperEval_zero_eq_r1Root hα0 hα1 hz hz0
  rw [r1Root_def] at h0
  set A := r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
    z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1
  set B := z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0
  set K := z * α * (1 - α) * (-1 + z * α ^ 2)
  have hK : K ≠ 0 := mul_ne_zero hden hneQ
  have hsum : Summable (fun n : ℕ ↦ u ^ n * evenUpperEval α z n) := by
    rw [← r2Smooth_eq_r2Root hα0 hα1 hz hz0] at hu
    exact summable_evenBivarF_of_mul_r2Smooth_lt_one hα0 hα1 hz hu
  rw [evenBivarF_def, hsum.tsum_eq_zero_add, pow_zero, one_mul]
  have hgeom := (hasSum_geometric_of_abs_lt_one hu).mul_left
    ((-r2Root α z ^ 2 * A / K - r2Root α z * (z * (1 - α) ^ 2 * evenLowerEval α z 0) /
      (-1 + z * α ^ 2)) * u)
  have htail :
      HasSum (fun n : ℕ ↦ u ^ (n + 1) * evenUpperEval α z (n + 1))
        ((-r2Root α z ^ 2 * A / K - r2Root α z * (z * (1 - α) ^ 2 * evenLowerEval α z 0) /
          (-1 + z * α ^ 2)) * u * (1 - u * r2Root α z)⁻¹) := by
    refine hgeom.congr_fun fun n ↦ ?_
    rw [evenUpperEval_eq_of_pos hα0 hα1 hz hz0 (by omega : 1 ≤ n + 1)]
    have hp1 : r2Root α z ^ (n + 1 + 1) = r2Root α z ^ 2 * r2Root α z ^ n := by
      rw [show n + 1 + 1 = 2 + n by omega, pow_add]
    have hp2 : r2Root α z ^ (n + 1) = r2Root α z * r2Root α z ^ n := pow_succ' _ _
    have hup : u ^ (n + 1) = u * u ^ n := pow_succ' _ _
    rw [hp1, hp2, hup, mul_pow]
    dsimp [A, K]
    ring
  rw [htail.tsum_eq]
  have h0' : evenUpperEval α z 0 = -r2Root α z * A / K := by
    dsimp [A, K] at h0 ⊢; rw [h0]; field_simp [hden, hneQ, hr2_ne]
  have h_inv_ne : 1 - u * r2Root α z ≠ 0 := by linarith [abs_lt.mp hu]
  have hur1 : u - (r2Root α z)⁻¹ ≠ 0 := by
    intro h
    have : u * r2Root α z = 1 := by
      have := sub_eq_zero.mp h
      rw [this, inv_mul_cancel₀ hr2_ne]
    linarith [abs_lt.mp hu]
  rw [h0']
  have hD2 : r2Root α z * (z * (1 - α) ^ 2 * evenLowerEval α z 0) / (-1 + z * α ^ 2) =
      r2Root α z * B / K := by
    dsimp [B, K]; field_simp [hden, hneQ]
  rw [hD2, r1Root_def, one_div]
  have h1 : (u - (r2Root α z)⁻¹) * r2Root α z = -(1 - u * r2Root α z) := by
    rw [sub_mul, inv_mul_cancel₀ hr2_ne]; ring
  rw [eq_div_iff (mul_ne_zero hK hur1)]
  calc
    (-r2Root α z * A / K + (-r2Root α z ^ 2 * A / K - r2Root α z * B / K) * u *
        (1 - u * r2Root α z)⁻¹) * (K * (u - (r2Root α z)⁻¹))
      = ((-r2Root α z * A * (1 - u * r2Root α z) - r2Root α z ^ 2 * A * u - r2Root α z * B * u) *
          (1 - u * r2Root α z)⁻¹ / K) * (K * (u - (r2Root α z)⁻¹)) := by
          have hA1 : -r2Root α z * A / K =
              (-r2Root α z * A * (1 - u * r2Root α z)) * (1 - u * r2Root α z)⁻¹ / K := by
            rw [mul_assoc (-r2Root α z * A), mul_inv_cancel₀ h_inv_ne, mul_one]
          nth_rw 1 [hA1]; ring
    _ = ((-r2Root α z * (A + u * B)) * (1 - u * r2Root α z)⁻¹) * (u - (r2Root α z)⁻¹) := by
          field_simp [hK]; ring
    _ = ((A + u * B) * (1 - u * r2Root α z)⁻¹) * (-((u - (r2Root α z)⁻¹) * r2Root α z)) := by
          ring
    _ = ((A + u * B) * (1 - u * r2Root α z)⁻¹) * (1 - u * r2Root α z) := by rw [h1]; ring
    _ = A + u * B := by rw [mul_assoc, inv_mul_cancel₀ h_inv_ne, mul_one]
    _ = _ := by dsimp [A, B]; ring

/-- Extended cancelled rational formula for `evenBivarG α z u` for all `u` with
`|u * r2Root α z| < 1`. -/
theorem evenBivarG_eq_of_mul_r2Root_lt_one {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) (hz0 : z ≠ 0) (hu : |u * r2Root α z| < 1) :
    evenBivarG α z u =
      -(-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
          evenUpperEval α z 0) /
        ((-1 + z * α ^ 2) * (u - r1Root α z)) := by
  have ⟨hr2_ne, hneQ, _, _⟩ := r2Root_denom_setup hα0 hα1 hz hz0
  set C := (-z * α * (1 - α) * evenLowerEval α z 0 + z * α ^ 2 * evenUpperEval α z 0 -
    evenUpperEval α z 0) / (-1 + z * α ^ 2)
  have hsum := (inv_sub_r1Root_hasSum hα0 hα1 hz hz0 hu).mul_left (-C)
  have hG : (∑' j : ℕ, u ^ j * evenLowerEval α z j) = (-C) * (1 / (u - r1Root α z)) := by
    rw [← hsum.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [evenLowerEval_eq hα0 hα1 hz hz0 j]
    dsimp [C]
    ring
  rw [evenBivarG_def, hG]
  dsimp [C]
  have hur1 : u - r1Root α z ≠ 0 := by
    rw [r1Root_def, one_div]
    intro h
    have : u * r2Root α z = 1 := by
      have := sub_eq_zero.mp h
      rw [this, inv_mul_cancel₀ hr2_ne]
    linarith [abs_lt.mp hu]
  field_simp [hneQ, hur1]


end Papers.arxiv_2111_02181
