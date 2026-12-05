module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Chailloux, Yann Barsamian,
   "Relativistic zero-knowledge protocol for NP over the internet unconditionally secure against
   quantum adversaries", arXiv:2112.01386, https://arxiv.org/abs/2112.01386. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive Quantum Measurement Lower Bounds

This module formalizes the trigonometric inequality (`Lemma 2`, ,
`main.tex:895-934`), the pure-state consecutive measurement lower bound (`Proposition 3`,
, `main.tex:938-1008`), the projector-splitting Loewner inequality
(`Lemma 3`, , `main.tex:1012-1015`, Proposition 4 of [CL17]), and the
general mixed-state consecutive measurement bound (`Proposition 2`, ,
`main.tex:882-890`, `1019-1039`) from `arXiv:2112.01386`.

## Formalization notes

* In `Lemma 2` (`main.tex:897`), the stated right-hand side reads
  `c₁² + c₁² - 1` instead of `c₁² + c₂² - 1` (the latter is proved in `main.tex:928, 933` and
  invoked in `main.tex:982`). We record `trigoIneq_literal_counterexample` and prove the sharp
  bound `trigo_ineq` (with minimum attainment `trigo_ineq_min_attained`).
* In `Proposition 2` (`main.tex:884, 889`), the statement omits the
  `1 / 3` averaging factor in `V` (used in `main.tex:821, 939`) and the `V ≥ 2 / 3` guard (used
  in `main.tex:939`). We record concrete 1-dimensional counterexamples
  (`proposition_hard_missing_third_counterexample`,
  `proposition_hard_missing_ge_two_thirds_counterexample`) and prove both the guarded bound
  `proposition_hard` and the unguarded positive-part form `proposition_hard_max`.

## Main definitions

* `Papers.arxiv_2112_01386.IsOrthProjLin`: symmetric idempotent linear map on a complex inner
  product space.
* `Papers.arxiv_2112_01386.IsOrthProjMatrix`: Hermitian idempotent complex matrix.
* `Papers.arxiv_2112_01386.IsOrthProjFamily`: finite family of pairwise orthogonal projectors.
* `Papers.arxiv_2112_01386.consecutiveSuccess`: consecutive-measurement success probability
  `E` (`main.tex:886`).

## Main results

* `Papers.arxiv_2112_01386.trigo_ineq`, `trigo_ineq_min_attained`, `trigo_ineq_complex`:
  repaired `Lemma 2`.
* `Papers.arxiv_2112_01386.proposition_S_eq_one`, `proposition_S_eq_one_matrix`:
  `Proposition 3`.
* `Papers.arxiv_2112_01386.lemma_from_CL17`: `Lemma 3`.
* `Papers.arxiv_2112_01386.proposition_hard`, `proposition_hard_max`:
  repaired `Proposition 2`.
-/

public section

namespace Papers.arxiv_2112_01386

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker InnerProductSpace

/-! ### Trigonometric Lemma (`Lemma 2`, , `main.tex:895-934`) -/

section TrigoLemma

/-- Exact algebraic sum-of-squares identity underlying `Lemma 2`. -/
private theorem trigo_sos_identity {c₁ c₂ s₁ s₂ r t : ℝ}
    (h1 : c₁ ^ 2 + s₁ ^ 2 = 1) (h2 : c₂ ^ 2 + s₂ ^ 2 = 1) :
    c₂ ^ 2 * ((c₁ * c₂ + s₂ * r) ^ 2 + (s₂ * t) ^ 2) -
      (c₁ ^ 2 + c₂ ^ 2 - 1) *
        ((c₁ * c₂ + s₂ * r) ^ 2 + (s₂ * t) ^ 2 + s₁ ^ 2 - (r ^ 2 + t ^ 2)) =
    (c₁ * c₂ * r + s₁ ^ 2 * s₂) ^ 2 + (c₁ * c₂ * t) ^ 2 := by
  have h1' : c₁ ^ 2 + s₁ ^ 2 - 1 = 0 := by linarith
  have h2' : c₂ ^ 2 + s₂ ^ 2 - 1 = 0 := by linarith
  linear_combination
    (-((c₁ * c₂ + s₂ * r) ^ 2 + (s₂ * t) ^ 2 + s₁ ^ 2 - (r ^ 2 + t ^ 2)) -
        c₂ ^ 2 * (r ^ 2 + t ^ 2) + s₁ ^ 2 * c₂ ^ 2) * h1' +
      (s₁ ^ 2 * (r ^ 2 + t ^ 2) - s₁ ^ 4) * h2'

/-- Counterexample to the literal RHS `cos² α₁ + cos² α₁ - 1` printed at `main.tex:897`:
for `α₁ = 0`, `α₂ = π / 3`, `y = 0`, the hypotheses hold while the fraction equals `1 / 4 < 1`. -/
theorem trigoIneq_literal_counterexample :
    ∃ α₁ ∈ Set.Ico (0 : ℝ) (Real.pi / 2), ∃ α₂ ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 > 1 ∧
      ∃ y ∈ Set.Icc (-Real.sin α₁) (Real.sin α₁),
        Real.cos α₂ ^ 2 * (Real.cos α₁ * Real.cos α₂ + y * Real.sin α₂) ^ 2 /
          ((Real.cos α₁ * Real.cos α₂ + y * Real.sin α₂) ^ 2 + Real.sin α₁ ^ 2 - y ^ 2) <
        Real.cos α₁ ^ 2 + Real.cos α₁ ^ 2 - 1 := by
  refine ⟨0, ⟨le_rfl, by positivity⟩, Real.pi / 3,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, 0, ?_, ?_⟩
  · rw [Real.cos_zero, Real.cos_pi_div_three]; norm_num
  · simp [Real.sin_zero]
  · rw [Real.cos_zero, Real.cos_pi_div_three, Real.sin_zero]; norm_num

/-- Complex algebraic form of `Lemma 2`: holds for any complex `y`
with `‖y‖ ≤ s₁`, not merely real `y ∈ [-s₁, s₁]`, as needed in complex Hilbert spaces. -/
theorem trigo_ineq_complex {c₁ c₂ s₁ s₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h1 : c₁ ^ 2 + s₁ ^ 2 = 1) (h2 : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hgt : 1 < c₁ ^ 2 + c₂ ^ 2) (y : ℂ) (hy : ‖y‖ ≤ s₁) :
    0 < ‖((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y‖ ^ 2 + s₁ ^ 2 - ‖y‖ ^ 2 ∧
    c₁ ^ 2 + c₂ ^ 2 - 1 ≤
      c₂ ^ 2 * ‖((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y‖ ^ 2 /
        (‖((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y‖ ^ 2 + s₁ ^ 2 - ‖y‖ ^ 2) := by
  set r := y.re
  set t := y.im
  have hy_sq : ‖y‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hu_re : (((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y).re = c₁ * c₂ + s₂ * r := by
    simp [r]
  have hu_im : (((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y).im = s₂ * t := by
    simp [t]
  have hu_sq : ‖((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y‖ ^ 2 =
      (c₁ * c₂ + s₂ * r) ^ 2 + (s₂ * t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu_re, hu_im, sq, sq]
  have hr_abs : |r| ≤ s₁ := (Complex.abs_re_le_norm y).trans hy
  have hprod_lt : s₁ * s₂ < c₁ * c₂ := by
    have hsq : (s₁ * s₂) ^ 2 < (c₁ * c₂) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hc₁ hc₂, mul_nonneg hs₁ hs₂]
  have hlin_pos : 0 < c₁ * c₂ + s₂ * r := by
    have hneg : -s₁ ≤ r := (abs_le.mp hr_abs).1
    nlinarith
  have hysq_le : ‖y‖ ^ 2 ≤ s₁ ^ 2 := by nlinarith [norm_nonneg y]
  have hden_pos : 0 < ‖((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y‖ ^ 2 + s₁ ^ 2 - ‖y‖ ^ 2 := by
    rw [hu_sq]
    nlinarith [sq_nonneg (s₂ * t), sq_pos_of_pos hlin_pos]
  refine ⟨hden_pos, ?_⟩
  rw [le_div_iff₀ hden_pos]
  have hdiff := trigo_sos_identity (r := r) (t := t) h1 h2
  rw [hu_sq, hy_sq]
  nlinarith [sq_nonneg (c₁ * c₂ * r + s₁ ^ 2 * s₂), sq_nonneg (c₁ * c₂ * t)]

/-- **Repaired trigonometric inequality** (`Lemma 2`, ,
`main.tex:895-934`): for `α₁, α₂ ∈ [0, π / 2)` with `cos² α₁ + cos² α₂ > 1` and all
`y ∈ [-sin α₁, sin α₁]`,
`cos² α₂ · (cos α₁ cos α₂ + y sin α₂)² / ((cos α₁ cos α₂ + y sin α₂)² + sin² α₁ - y²)
 ≥ cos² α₁ + cos² α₂ - 1`. -/
theorem trigo_ineq {α₁ α₂ y : ℝ}
    (hα₁ : α₁ ∈ Set.Ico 0 (Real.pi / 2)) (hα₂ : α₂ ∈ Set.Ico 0 (Real.pi / 2))
    (hgt : 1 < Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2)
    (hy : y ∈ Set.Icc (-Real.sin α₁) (Real.sin α₁)) :
    Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 - 1 ≤
      Real.cos α₂ ^ 2 * (Real.cos α₁ * Real.cos α₂ + y * Real.sin α₂) ^ 2 /
        ((Real.cos α₁ * Real.cos α₂ + y * Real.sin α₂) ^ 2 + Real.sin α₁ ^ 2 - y ^ 2) := by
  have hc₁ : 0 ≤ Real.cos α₁ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα₁.1, Real.pi_pos],
    le_of_lt hα₁.2⟩
  have hc₂ : 0 ≤ Real.cos α₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα₂.1, Real.pi_pos],
    le_of_lt hα₂.2⟩
  have hs₁ : 0 ≤ Real.sin α₁ := Real.sin_nonneg_of_nonneg_of_le_pi hα₁.1
    (by linarith [hα₁.2, Real.pi_pos])
  have hs₂ : 0 ≤ Real.sin α₂ := Real.sin_nonneg_of_nonneg_of_le_pi hα₂.1
    (by linarith [hα₂.2, Real.pi_pos])
  have h1 : Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₁
  have h2 : Real.cos α₂ ^ 2 + Real.sin α₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₂
  have hy_norm : ‖(y : ℂ)‖ ≤ Real.sin α₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hy
  have hcomp := (trigo_ineq_complex hc₁ hc₂ hs₁ hs₂ h1 h2 hgt (y : ℂ) hy_norm).2
  have hu_eq : ‖((Real.cos α₁ * Real.cos α₂ : ℝ) : ℂ) + (Real.sin α₂ : ℂ) * (y : ℂ)‖ ^ 2 =
      (Real.cos α₁ * Real.cos α₂ + y * Real.sin α₂) ^ 2 := by
    rw [show ((Real.cos α₁ * Real.cos α₂ : ℝ) : ℂ) + (Real.sin α₂ : ℂ) * (y : ℂ) =
      ((Real.cos α₁ * Real.cos α₂ + y * Real.sin α₂ : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hy_eq : ‖(y : ℂ)‖ ^ 2 = y ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hu_eq, hy_eq] using hcomp

/-- Minimum attainment in `Lemma 2` (`main.tex:916-933`): the lower bound `cos² α₁ + cos² α₂ - 1`
is achieved at `y₀ = -(sin² α₁ · sin α₂) / (cos α₁ · cos α₂) ∈ [-sin α₁, sin α₁]`. -/
theorem trigo_ineq_min_attained {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ico 0 (Real.pi / 2)) (hα₂ : α₂ ∈ Set.Ico 0 (Real.pi / 2))
    (hgt : 1 < Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2) :
    let y₀ := -(Real.sin α₁ ^ 2 * Real.sin α₂) / (Real.cos α₁ * Real.cos α₂)
    y₀ ∈ Set.Icc (-Real.sin α₁) (Real.sin α₁) ∧
      Real.cos α₂ ^ 2 * (Real.cos α₁ * Real.cos α₂ + y₀ * Real.sin α₂) ^ 2 /
        ((Real.cos α₁ * Real.cos α₂ + y₀ * Real.sin α₂) ^ 2 + Real.sin α₁ ^ 2 - y₀ ^ 2) =
      Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 - 1 := by
  intro y₀
  have hc₁ : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₁.1, Real.pi_pos], hα₁.2⟩
  have hc₂ : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₂.1, Real.pi_pos], hα₂.2⟩
  have hs₁ : 0 ≤ Real.sin α₁ := Real.sin_nonneg_of_nonneg_of_le_pi hα₁.1
    (by linarith [hα₁.2, Real.pi_pos])
  have hs₂ : 0 ≤ Real.sin α₂ := Real.sin_nonneg_of_nonneg_of_le_pi hα₂.1
    (by linarith [hα₂.2, Real.pi_pos])
  have h1 : Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₁
  have h2 : Real.cos α₂ ^ 2 + Real.sin α₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₂
  have hc12 : 0 < Real.cos α₁ * Real.cos α₂ := mul_pos hc₁ hc₂
  have hprod_lt : Real.sin α₁ * Real.sin α₂ < Real.cos α₁ * Real.cos α₂ := by
    have hsq : (Real.sin α₁ * Real.sin α₂) ^ 2 < (Real.cos α₁ * Real.cos α₂) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hs₁ hs₂]
  have hy₀_mem : y₀ ∈ Set.Icc (-Real.sin α₁) (Real.sin α₁) := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hc12]
      nlinarith
    · exact le_trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_lt hc12)) hs₁
  refine ⟨hy₀_mem, ?_⟩
  have hden_pos :
      0 < (Real.cos α₁ * Real.cos α₂ + y₀ * Real.sin α₂) ^ 2 + Real.sin α₁ ^ 2 - y₀ ^ 2 := by
    have hlin : 0 < Real.cos α₁ * Real.cos α₂ + y₀ * Real.sin α₂ := by
      have hneg := hy₀_mem.1
      nlinarith
    have hysq : y₀ ^ 2 ≤ Real.sin α₁ ^ 2 := by
      have habs : |y₀| ≤ Real.sin α₁ := abs_le.mpr hy₀_mem
      nlinarith [abs_nonneg y₀, sq_abs y₀]
    nlinarith [sq_pos_of_pos hlin]
  rw [div_eq_iff (ne_of_gt hden_pos)]
  have hzero : Real.cos α₁ * Real.cos α₂ * y₀ + Real.sin α₁ ^ 2 * Real.sin α₂ = 0 := by
    simp only [y₀]
    field_simp [ne_of_gt hc₁, ne_of_gt hc₂]
    ring
  have hdiff := trigo_sos_identity (r := y₀) (t := 0) h1 h2
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hdiff
  rw [mul_comm (Real.sin α₂) y₀] at hdiff
  rw [hzero, zero_pow (by norm_num)] at hdiff
  linarith

end TrigoLemma

/-! ### Pure-State 3-Projector Lower Bound (`Proposition 3`, ) -/

section PureStateBound

/-- An orthogonal projector on a complex inner product space: symmetric and idempotent. -/
def IsOrthProjLin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗ[ℂ] E) : Prop :=
  P.IsSymmetric ∧ ∀ v : E, P (P v) = P v

private theorem norm_add_sq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), h, RCLike.zero_re]
  ring

private theorem IsOrthProjLin.inner_self_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {P : E →ₗ[ℂ] E} (hP : IsOrthProjLin P) (v : E) :
    ⟪v, P v⟫_ℂ = ((‖P v‖ ^ 2 : ℝ) : ℂ) := by
  calc ⟪v, P v⟫_ℂ = ⟪v, P (P v)⟫_ℂ := by rw [hP.2]
    _ = ⟪P v, P v⟫_ℂ := (hP.1 v (P v)).symm
    _ = ((‖P v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P v)]
      push_cast
      rfl

private theorem IsOrthProjLin.norm_sq_add_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {P : E →ₗ[ℂ] E} (hP : IsOrthProjLin P) (v : E) :
    ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 = ‖v‖ ^ 2 := by
  have horth : ⟪P v, v - P v⟫_ℂ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪P v, v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
      calc ⟪P v, v⟫_ℂ = ⟪P (P v), v⟫_ℂ := by rw [hP.2]
        _ = ⟪P v, P v⟫_ℂ := hP.1 (P v) v
    rw [h1, sub_self]
  have hsum : P v + (v - P v) = v := add_sub_cancel (P v) v
  rw [← norm_add_sq_of_inner_eq_zero horth, hsum]

private theorem IsOrthProjLin.norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {P : E →ₗ[ℂ] E} (hP : IsOrthProjLin P) (v : E) :
    ‖P v‖ ≤ ‖v‖ := by
  have hsq : ‖P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [hP.norm_sq_add_sub v, sq_nonneg ‖v - P v‖]
  nlinarith [norm_nonneg (P v), norm_nonneg v]

/-- Algebraic inequality `c * d - √(1 - c²) * √(1 - d²) ≥ c² + d² - 1` for `c, d ∈ [0, 1]`
with `c² + d² ≥ 1` (the exact trig-free form of `cos(α + β) ≥ cos² α + cos² β - 1`). -/
private theorem mul_sub_sqrt_ge_sq_add_sq_sub_one {c d : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hge : 1 ≤ c ^ 2 + d ^ 2) :
    c ^ 2 + d ^ 2 - 1 ≤ c * d - Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - d ^ 2) := by
  have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - d ^ 2 := by nlinarith
  have hnonneg : 0 ≤ 1 + c * d - c ^ 2 - d ^ 2 := by
    by_cases hcd : c ≤ d
    · nlinarith
    · nlinarith
  have hsq :
      (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - d ^ 2)) ^ 2 ≤ (1 + c * d - c ^ 2 - d ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hid :
        (1 + c * d - c ^ 2 - d ^ 2) ^ 2 - (1 - c ^ 2) * (1 - d ^ 2) =
          (c - d) ^ 2 * (c ^ 2 + d ^ 2 - 1) := by ring
    nlinarith [sq_nonneg (c - d)]
  have hle : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - d ^ 2) ≤ 1 + c * d - c ^ 2 - d ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - c ^ 2)) (Real.sqrt_nonneg (1 - d ^ 2))]
  linarith

/-- Overlap triangle inequality for unit vectors (`main.tex:982-988`):
if `‖u‖ = ‖v‖ = ‖w‖ = 1` and `‖⟪u, v⟫‖² + ‖⟪v, w⟫‖² ≥ 1`, then
`‖⟪u, w⟫‖ ≥ ‖⟪u, v⟫‖² + ‖⟪v, w⟫‖² - 1`. -/
private theorem overlap_triangle_sq_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v w : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hge : 1 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 + ‖⟪v, w⟫_ℂ‖ ^ 2) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 + ‖⟪v, w⟫_ℂ‖ ^ 2 - 1 ≤ ‖⟪u, w⟫_ℂ‖ := by
  set a : ℂ := ⟪v, u⟫_ℂ
  set b : ℂ := ⟪v, w⟫_ℂ
  set uPerp : E := u - a • v
  set wPerp : E := w - b • v
  have hv_inner : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv]; norm_num
  have hu_orth : ⟪v, uPerp⟫_ℂ = 0 := by
    simp only [uPerp, inner_sub_right, inner_smul_right, hv_inner, mul_one, a, sub_self]
  have hw_orth : ⟪v, wPerp⟫_ℂ = 0 := by
    simp only [wPerp, inner_sub_right, inner_smul_right, hv_inner, mul_one, b, sub_self]
  have hu_pyth : ‖a‖ ^ 2 + ‖uPerp‖ ^ 2 = 1 := by
    have h0 : ⟪a • v, uPerp⟫_ℂ = 0 := by rw [inner_smul_left, hu_orth, mul_zero]
    have hsum := norm_add_sq_of_inner_eq_zero h0
    rw [add_sub_cancel, hu, norm_smul, hv, mul_one, one_pow] at hsum
    exact hsum.symm
  have hw_pyth : ‖b‖ ^ 2 + ‖wPerp‖ ^ 2 = 1 := by
    have h0 : ⟪b • v, wPerp⟫_ℂ = 0 := by rw [inner_smul_left, hw_orth, mul_zero]
    have hsum := norm_add_sq_of_inner_eq_zero h0
    rw [add_sub_cancel, hw, norm_smul, hv, mul_one, one_pow] at hsum
    exact hsum.symm
  have ha_eq : ‖a‖ = ‖⟪u, v⟫_ℂ‖ := by
    rw [show a = starRingEnd ℂ ⟪u, v⟫_ℂ from (inner_conj_symm v u).symm, Complex.norm_conj]
  have hinner_uw : ⟪u, w⟫_ℂ = starRingEnd ℂ a * b + ⟪uPerp, wPerp⟫_ℂ := by
    have hu_eq : u = a • v + uPerp := (add_sub_cancel (a • v) u).symm
    have hw_eq : w = b • v + wPerp := (add_sub_cancel (b • v) w).symm
    have huP_v : ⟪uPerp, v⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hu_orth, map_zero]
    conv_lhs => rw [hu_eq, hw_eq]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hv_inner, hw_orth, huP_v]
    ring
  have hrev : ‖a‖ * ‖b‖ - ‖uPerp‖ * ‖wPerp‖ ≤ ‖⟪u, w⟫_ℂ‖ := by
    have hcs : ‖⟪uPerp, wPerp⟫_ℂ‖ ≤ ‖uPerp‖ * ‖wPerp‖ := norm_inner_le_norm uPerp wPerp
    have htri : ‖starRingEnd ℂ a * b‖ - ‖⟪uPerp, wPerp⟫_ℂ‖ ≤
        ‖starRingEnd ℂ a * b + ⟪uPerp, wPerp⟫_ℂ‖ := by
      have h := norm_sub_norm_le (starRingEnd ℂ a * b) (-(⟪uPerp, wPerp⟫_ℂ))
      rw [sub_neg_eq_add, norm_neg] at h
      exact h
    rw [norm_mul, Complex.norm_conj] at htri
    rw [hinner_uw]
    linarith
  have hu_norm : ‖uPerp‖ = Real.sqrt (1 - ‖a‖ ^ 2) := by
    rw [show 1 - ‖a‖ ^ 2 = ‖uPerp‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have hw_norm : ‖wPerp‖ = Real.sqrt (1 - ‖b‖ ^ 2) := by
    rw [show 1 - ‖b‖ ^ 2 = ‖wPerp‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have ha1 : ‖a‖ ≤ 1 := by nlinarith [sq_nonneg ‖uPerp‖, norm_nonneg a]
  have hb1 : ‖b‖ ≤ 1 := by nlinarith [sq_nonneg ‖wPerp‖, norm_nonneg b]
  rw [← ha_eq] at hge ⊢
  have halg := mul_sub_sqrt_ge_sq_add_sq_sub_one (norm_nonneg a) ha1 (norm_nonneg b) hb1 hge
  rw [← hu_norm, ← hw_norm] at halg
  linarith

/-- Non-degenerate case (`c₂ < 1`) of the two-projector overlap bound (`main.tex:949-982`),
factored out to keep term sizes small and elaboration fast. -/
private theorem two_proj_overlap_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {P₁ P₂ : E →ₗ[ℂ] E} (hP₂ : IsOrthProjLin P₂)
    {Ω φ₁ φ₂ : E} {c₁ c₂ : ℝ} (hΩ : ‖Ω‖ = 1)
    (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ 1) (hc₂_pos : 0 < c₂) (hc₂_lt : c₂ < 1)
    (hc12_gt : 1 < c₁ ^ 2 + c₂ ^ 2)
    (hφ₁_norm : ‖φ₁‖ = 1) (hφ₂_norm : ‖φ₂‖ = 1)
    (hP₁_eq : P₁ Ω = (c₁ : ℂ) • φ₁) (hP₂_eq : P₂ Ω = (c₂ : ℂ) • φ₂)
    (hP₂_φ₂ : P₂ φ₂ = φ₂) (hΩ_φ₁ : ⟪Ω, φ₁⟫_ℂ = (c₁ : ℂ)) (hΩ_φ₂ : ⟪Ω, φ₂⟫_ℂ = (c₂ : ℂ)) :
    c₁ * (c₁ ^ 2 + c₂ ^ 2 - 1) ≤ ‖P₂ (P₁ Ω)‖ ∧
    (c₁ ^ 2 + c₂ ^ 2 - 1) * ‖P₂ (P₁ Ω)‖ ^ 2 ≤ ‖⟪Ω, P₂ (P₁ Ω)⟫_ℂ‖ ^ 2 := by
  have hc₁_nn : 0 ≤ c₁ := le_of_lt hc₁_pos
  have hc₂_nn : 0 ≤ c₂ := le_of_lt hc₂_pos
  have hc₂_le : c₂ ≤ 1 := le_of_lt hc₂_lt
  set s₁ := Real.sqrt (1 - c₁ ^ 2)
  set s₂ := Real.sqrt (1 - c₂ ^ 2)
  have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by nlinarith)
  have hs₁_sq : c₁ ^ 2 + s₁ ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hs₂_sq : c₂ ^ 2 + s₂ ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]; norm_num
  have hφ₂_inner : ⟪φ₂, φ₂⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hφ₂_norm]; norm_num
  have hφ₂_Ω : ⟪φ₂, Ω⟫_ℂ = (c₂ : ℂ) := by
    rw [← inner_conj_symm, hΩ_φ₂, Complex.conj_ofReal]
  let B : E := ((s₂⁻¹ : ℝ) : ℂ) • (φ₂ - (c₂ : ℂ) • Ω)
  have hΩ_B : ⟪Ω, B⟫_ℂ = 0 := by
    simp only [B, inner_smul_right, inner_sub_right, hΩ_φ₂, hΩ_inner, mul_one, sub_self, mul_zero]
  have hB_Ω : ⟪B, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, hΩ_B, map_zero]
  have hφ₂_decomp : φ₂ = (c₂ : ℂ) • Ω + (s₂ : ℂ) • B := by
    simp only [B, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hs₂_pos),
      Complex.ofReal_one, one_smul, add_sub_cancel]
  have hB_norm : ‖B‖ = 1 := by
    have h0 : ⟪(c₂ : ℂ) • Ω, (s₂ : ℂ) • B⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hΩ_B, mul_zero, mul_zero]
    have hpyth := norm_add_sq_of_inner_eq_zero h0
    rw [← hφ₂_decomp, hφ₂_norm, norm_smul, norm_smul, hΩ, mul_one, one_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hc₂_nn, abs_of_pos hs₂_pos] at hpyth
    have hBsq : ‖B‖ ^ 2 = 1 := by nlinarith [hs₂_sq, sq_pos_of_pos hs₂_pos]
    nlinarith [norm_nonneg B]
  have hB_inner : ⟪B, B⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hB_norm]; norm_num
  let y : ℂ := ⟪B, φ₁⟫_ℂ
  let r : E := φ₁ - (c₁ : ℂ) • Ω - y • B
  have hΩ_r : ⟪Ω, r⟫_ℂ = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, hΩ_φ₁, hΩ_inner, hΩ_B, mul_one, mul_zero,
      sub_self]
  have hB_r : ⟪B, r⟫_ℂ = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, hB_Ω, hB_inner, mul_zero, sub_zero,
      mul_one, y, sub_self]
  have hr_sq : ‖y‖ ^ 2 + ‖r‖ ^ 2 = s₁ ^ 2 := by
    have h1 : ⟪(c₁ : ℂ) • Ω, y • B⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hΩ_B, mul_zero, mul_zero]
    have h2 : ⟪(c₁ : ℂ) • Ω + y • B, r⟫_ℂ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, hΩ_r, hB_r, mul_zero, mul_zero,
        add_zero]
    have hsum := norm_add_sq_of_inner_eq_zero h2
    have hsum1 := norm_add_sq_of_inner_eq_zero h1
    have hdecomp : (c₁ : ℂ) • Ω + y • B + r = φ₁ := by simp only [r]; abel
    rw [hdecomp, hφ₁_norm, one_pow, hsum1, norm_smul, norm_smul, hΩ, hB_norm, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₁_nn] at hsum
    linarith [hs₁_sq]
  have hy_le : ‖y‖ ≤ s₁ := by nlinarith only [hr_sq, sq_nonneg ‖r‖, norm_nonneg y, hs₁_nn]
  let P₂' : E →ₗ[ℂ] E :=
    { toFun := fun v ↦ P₂ v - ⟪φ₂, v⟫_ℂ • φ₂
      map_add' := fun v₁ v₂ ↦ by simp only [map_add, inner_add_right, add_smul]; abel
      map_smul' := fun a v ↦ by
        simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] }
  have hP₂'_orth : IsOrthProjLin P₂' := by
    refine ⟨fun v₁ v₂ ↦ ?_, fun v ↦ ?_⟩
    · simp only [P₂', LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, hP₂.1 v₁ v₂]
      rw [← inner_conj_symm φ₂ v₁, Complex.conj_conj]
      ring
    · simp only [P₂', LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, hP₂.2, hP₂_φ₂,
        hφ₂_inner, one_smul, sub_self, smul_zero, sub_zero]
      rw [← hP₂.1 φ₂ v, hP₂_φ₂]
  have hP₂'_Ω : P₂' Ω = 0 := by
    simp only [P₂', LinearMap.coe_mk, AddHom.coe_mk, hP₂_eq, hφ₂_Ω, sub_self]
  have hP₂'_φ₂ : P₂' φ₂ = 0 := by
    simp only [P₂', LinearMap.coe_mk, AddHom.coe_mk, hP₂_φ₂, hφ₂_inner, one_smul, sub_self]
  have hP₂'_B : P₂' B = 0 := by
    simp only [B, map_smul, map_sub, hP₂'_φ₂, hP₂'_Ω, smul_zero, sub_zero]
  have hP₂'_φ₁ : P₂' φ₁ = P₂' r := by
    have hdecomp : φ₁ = (c₁ : ℂ) • Ω + y • B + r := by simp only [r]; abel
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_smul, hP₂'_Ω, hP₂'_B, smul_zero, add_zero, zero_add]
  let u : ℂ := ((c₁ * c₂ : ℝ) : ℂ) + (s₂ : ℂ) * y
  have hφ₂_φ₁ : ⟪φ₂, φ₁⟫_ℂ = u := by
    rw [hφ₂_decomp, inner_add_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, hΩ_φ₁]
    simp only [u, y, Complex.ofReal_mul]
    ring
  have hW_decomp : P₂ (P₁ Ω) = (c₁ : ℂ) • (u • φ₂ + P₂' r) := by
    have hP₂_split : P₂ φ₁ = ⟪φ₂, φ₁⟫_ℂ • φ₂ + P₂' φ₁ := by
      simp only [P₂', LinearMap.coe_mk, AddHom.coe_mk, add_sub_cancel]
    calc P₂ (P₁ Ω) = P₂ ((c₁ : ℂ) • φ₁) := by rw [hP₁_eq]
      _ = (c₁ : ℂ) • P₂ φ₁ := map_smul P₂ _ _
      _ = (c₁ : ℂ) • (u • φ₂ + P₂' r) := by rw [hP₂_split, hφ₂_φ₁, hP₂'_φ₁]
  have hφ₂_P₂'r : ⟪φ₂, P₂' r⟫_ℂ = 0 := by
    rw [← hP₂'_orth.1 φ₂ r, hP₂'_φ₂, inner_zero_left]
  have hΩ_P₂'r : ⟪Ω, P₂' r⟫_ℂ = 0 := by
    rw [← hP₂'_orth.1 Ω r, hP₂'_Ω, inner_zero_left]
  have hW_norm_sq : ‖P₂ (P₁ Ω)‖ ^ 2 = c₁ ^ 2 * (‖u‖ ^ 2 + ‖P₂' r‖ ^ 2) := by
    have h0 : ⟪u • φ₂, P₂' r⟫_ℂ = 0 := by rw [inner_smul_left, hφ₂_P₂'r, mul_zero]
    rw [hW_decomp, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₁_pos,
      mul_pow, norm_add_sq_of_inner_eq_zero h0, norm_smul, hφ₂_norm, mul_one]
  have hΩW : ⟪Ω, P₂ (P₁ Ω)⟫_ℂ = (c₁ : ℂ) * (c₂ : ℂ) * u := by
    rw [hW_decomp, inner_smul_right, inner_add_right, inner_smul_right, hΩ_φ₂, hΩ_P₂'r, add_zero]
    ring
  have hΩW_sq : ‖⟪Ω, P₂ (P₁ Ω)⟫_ℂ‖ ^ 2 = c₁ ^ 2 * c₂ ^ 2 * ‖u‖ ^ 2 := by
    rw [hΩW, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₁_pos, abs_of_pos hc₂_pos]
    ring
  have hP₂'r_le : ‖P₂' r‖ ^ 2 ≤ s₁ ^ 2 - ‖y‖ ^ 2 := by
    have h := hP₂'_orth.norm_le r
    nlinarith only [hr_sq, h, norm_nonneg (P₂' r), norm_nonneg r]
  constructor
  · have hu_ge : c₁ ^ 2 + c₂ ^ 2 - 1 ≤ ‖u‖ := by
      have hrev : c₁ * c₂ - s₂ * ‖y‖ ≤ ‖u‖ := by
        have h := norm_sub_norm_le (((c₁ * c₂ : ℝ) : ℂ)) (-((s₂ : ℂ) * y))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc₁_nn hc₂_nn), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs₂_pos] at h
        exact h
      have halg := mul_sub_sqrt_ge_sq_add_sq_sub_one hc₁_nn hc₁_le hc₂_nn hc₂_le
        (le_of_lt hc12_gt)
      nlinarith only [hrev, halg, hy_le, hs₂_pos]
    have hW_ge_u : c₁ * ‖u‖ ≤ ‖P₂ (P₁ Ω)‖ := by
      have hsq : (c₁ * ‖u‖) ^ 2 ≤ ‖P₂ (P₁ Ω)‖ ^ 2 := by
        rw [hW_norm_sq, mul_pow]
        nlinarith only [sq_nonneg ‖P₂' r‖, sq_nonneg c₁]
      nlinarith only [hsq, mul_nonneg hc₁_nn (norm_nonneg u), norm_nonneg (P₂ (P₁ Ω))]
    nlinarith only [hu_ge, hW_ge_u, hc₁_nn]
  · have htrig := trigo_ineq_complex hc₁_nn hc₂_nn hs₁_nn (le_of_lt hs₂_pos) hs₁_sq hs₂_sq
      hc12_gt y hy_le
    have htrig_mul :
        (c₁ ^ 2 + c₂ ^ 2 - 1) * (‖u‖ ^ 2 + s₁ ^ 2 - ‖y‖ ^ 2) ≤ c₂ ^ 2 * ‖u‖ ^ 2 :=
      (le_div_iff₀ htrig.1).mp htrig.2
    rw [hΩW_sq, hW_norm_sq]
    have hstep :
        (c₁ ^ 2 + c₂ ^ 2 - 1) * (‖u‖ ^ 2 + ‖P₂' r‖ ^ 2) ≤ c₂ ^ 2 * ‖u‖ ^ 2 := by
      nlinarith only [htrig_mul, hP₂'r_le, hc12_gt]
    nlinarith only [hstep, sq_nonneg c₁]

/-- Core single-ordering lower bound inside `Proposition 3` (`main.tex:942-999`):
under `c₁² + c₂² + c₃² = 2 + 3ε` with `ε > 0`, `‖P₃ P₂ P₁ Ω‖² ≥ 9 c₁² ε⁴`. -/
private theorem norm_P3_P2_P1_sq_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P₁ P₂ P₃ : E →ₗ[ℂ] E} (hP₁ : IsOrthProjLin P₁) (hP₂ : IsOrthProjLin P₂)
    (hP₃ : IsOrthProjLin P₃) {Ω : E} (hΩ : ‖Ω‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hV : (1 / 3 : ℝ) * (‖P₁ Ω‖ ^ 2 + ‖P₂ Ω‖ ^ 2 + ‖P₃ Ω‖ ^ 2) = 2 / 3 + ε) :
    9 * ‖P₁ Ω‖ ^ 2 * ε ^ 4 ≤ ‖P₃ (P₂ (P₁ Ω))‖ ^ 2 := by
  set c₁ := ‖P₁ Ω‖
  set c₂ := ‖P₂ Ω‖
  set c₃ := ‖P₃ Ω‖
  have hc₁_le : c₁ ≤ 1 := by simpa only [hΩ] using hP₁.norm_le Ω
  have hc₂_le : c₂ ≤ 1 := by simpa only [hΩ] using hP₂.norm_le Ω
  have hc₃_le : c₃ ≤ 1 := by simpa only [hΩ] using hP₃.norm_le Ω
  have hc₁_nn : 0 ≤ c₁ := norm_nonneg _
  have hc₂_nn : 0 ≤ c₂ := norm_nonneg _
  have hc₃_nn : 0 ≤ c₃ := norm_nonneg _
  have hsum : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 2 + 3 * ε := by linarith
  have hc12_ge : 1 + 3 * ε ≤ c₁ ^ 2 + c₂ ^ 2 := by nlinarith
  have hc₁_pos : 0 < c₁ := by nlinarith
  have hc₂_pos : 0 < c₂ := by nlinarith
  have hc₃_pos : 0 < c₃ := by nlinarith
  let φ₁ : E := ((c₁⁻¹ : ℝ) : ℂ) • P₁ Ω
  let φ₂ : E := ((c₂⁻¹ : ℝ) : ℂ) • P₂ Ω
  let φ₃ : E := ((c₃⁻¹ : ℝ) : ℂ) • P₃ Ω
  have hφ₁_norm : ‖φ₁‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc₁_pos),
      inv_mul_cancel₀ (ne_of_gt hc₁_pos)]
  have hφ₂_norm : ‖φ₂‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc₂_pos),
      inv_mul_cancel₀ (ne_of_gt hc₂_pos)]
  have hφ₃_norm : ‖φ₃‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc₃_pos),
      inv_mul_cancel₀ (ne_of_gt hc₃_pos)]
  have hP₁_eq : P₁ Ω = (c₁ : ℂ) • φ₁ := by
    simp only [φ₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hc₁_pos),
      Complex.ofReal_one, one_smul]
  have hP₂_eq : P₂ Ω = (c₂ : ℂ) • φ₂ := by
    simp only [φ₂, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hc₂_pos),
      Complex.ofReal_one, one_smul]
  have hP₂_φ₂ : P₂ φ₂ = φ₂ := by simp only [φ₂, map_smul, hP₂.2]
  have hP₃_φ₃ : P₃ φ₃ = φ₃ := by simp only [φ₃, map_smul, hP₃.2]
  have hΩ_φ₁ : ⟪Ω, φ₁⟫_ℂ = (c₁ : ℂ) := by
    rw [inner_smul_right, hP₁.inner_self_apply, ← Complex.ofReal_mul]
    congr 1; field_simp [ne_of_gt hc₁_pos]; rfl
  have hΩ_φ₂ : ⟪Ω, φ₂⟫_ℂ = (c₂ : ℂ) := by
    rw [inner_smul_right, hP₂.inner_self_apply, ← Complex.ofReal_mul]
    congr 1; field_simp [ne_of_gt hc₂_pos]; rfl
  have hΩ_φ₃ : ⟪Ω, φ₃⟫_ℂ = (c₃ : ℂ) := by
    rw [inner_smul_right, hP₃.inner_self_apply, ← Complex.ofReal_mul]
    congr 1; field_simp [ne_of_gt hc₃_pos]; rfl
  let W : E := P₂ (P₁ Ω)
  have hW_bounds :
      c₁ * (c₁ ^ 2 + c₂ ^ 2 - 1) ≤ ‖W‖ ∧
      (c₁ ^ 2 + c₂ ^ 2 - 1) * ‖W‖ ^ 2 ≤ ‖⟪Ω, W⟫_ℂ‖ ^ 2 := by
    by_cases hc2_eq : c₂ = 1
    · have hP2Ω : P₂ Ω = Ω := by
        have hsub : ‖Ω - P₂ Ω‖ ^ 2 = 0 := by
          have := hP₂.norm_sq_add_sub Ω
          rw [hΩ] at this
          nlinarith [sq_nonneg ‖Ω - P₂ Ω‖]
        have hz : Ω - P₂ Ω = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsub)
        exact (sub_eq_zero.mp hz).symm
      have hΩW : ⟪Ω, W⟫_ℂ = ((c₁ ^ 2 : ℝ) : ℂ) := by
        calc ⟪Ω, W⟫_ℂ = ⟪P₂ Ω, P₁ Ω⟫_ℂ := (hP₂.1 Ω (P₁ Ω)).symm
          _ = ⟪Ω, P₁ Ω⟫_ℂ := by rw [hP2Ω]
          _ = ((c₁ ^ 2 : ℝ) : ℂ) := hP₁.inner_self_apply Ω
      have hΩW_norm : ‖⟪Ω, W⟫_ℂ‖ = c₁ ^ 2 := by
        rw [hΩW, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c₁)]
      have hW_le : ‖W‖ ≤ c₁ := hP₂.norm_le (P₁ Ω)
      have hW_ge : c₁ ^ 2 ≤ ‖W‖ := by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) Ω W
        rw [hΩ, one_mul, hΩW_norm] at hcs
        exact hcs
      constructor
      · rw [hc2_eq]; nlinarith
      · rw [hc2_eq, hΩW_norm]
        have hWsq : ‖W‖ ^ 2 ≤ c₁ ^ 2 := by nlinarith [norm_nonneg W]
        nlinarith [sq_nonneg c₁]
    · exact two_proj_overlap_of_lt_one hP₂ hΩ hc₁_pos hc₁_le hc₂_pos
        (lt_of_le_of_ne hc₂_le hc2_eq) (by linarith) hφ₁_norm hφ₂_norm
        hP₁_eq hP₂_eq hP₂_φ₂ hΩ_φ₁ hΩ_φ₂
  have hW_pos : 0 < ‖W‖ := by
    have : 0 < c₁ * (c₁ ^ 2 + c₂ ^ 2 - 1) := mul_pos hc₁_pos (by linarith)
    linarith [hW_bounds.1]
  let Wt : E := ((‖W‖⁻¹ : ℝ) : ℂ) • W
  have hWt_norm : ‖Wt‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hW_pos),
      inv_mul_cancel₀ (ne_of_gt hW_pos)]
  have hΩWt_sq : c₁ ^ 2 + c₂ ^ 2 - 1 ≤ ‖⟪Ω, Wt⟫_ℂ‖ ^ 2 := by
    have hnorm : ‖⟪Ω, Wt⟫_ℂ‖ = ‖W‖⁻¹ * ‖⟪Ω, W⟫_ℂ‖ := by
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hW_pos)]
    rw [hnorm, mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hW_pos)]
    exact hW_bounds.2
  have hφ₃Ω_norm : ‖⟪φ₃, Ω⟫_ℂ‖ = c₃ := by
    rw [← inner_conj_symm, hΩ_φ₃, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc₃_pos]
  have htri := overlap_triangle_sq_bound hφ₃_norm hΩ hWt_norm (by rw [hφ₃Ω_norm]; linarith)
  rw [hφ₃Ω_norm] at htri
  have hφ₃Wt_ge : 3 * ε ≤ ‖⟪φ₃, Wt⟫_ℂ‖ := by linarith
  have hP₃Wt_ge : 3 * ε ≤ ‖P₃ Wt‖ := by
    have hcs : ‖⟪φ₃, P₃ Wt⟫_ℂ‖ ≤ ‖φ₃‖ * ‖P₃ Wt‖ := norm_inner_le_norm φ₃ (P₃ Wt)
    rw [hφ₃_norm, one_mul, ← hP₃.1 φ₃ Wt, hP₃_φ₃] at hcs
    linarith
  have hP₃W_eq : ‖P₃ W‖ ^ 2 = ‖W‖ ^ 2 * ‖P₃ Wt‖ ^ 2 := by
    have hscale : P₃ Wt = ((‖W‖⁻¹ : ℝ) : ℂ) • P₃ W := map_smul P₃ _ _
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hW_pos),
      mul_pow, inv_pow]
    field_simp [ne_of_gt hW_pos]
  have hW_ge_eps : 3 * c₁ * ε ≤ ‖W‖ := by nlinarith only [hW_bounds.1, hc12_ge, hc₁_nn]
  have hW_sq_ge : 9 * c₁ ^ 2 * ε ^ 2 ≤ ‖W‖ ^ 2 := by
    have h1 : (3 * c₁ * ε) ^ 2 ≤ ‖W‖ ^ 2 := by
      nlinarith only [hW_ge_eps, mul_nonneg hc₁_nn (le_of_lt hε), norm_nonneg W]
    linarith [show (3 * c₁ * ε) ^ 2 = 9 * c₁ ^ 2 * ε ^ 2 by ring]
  have hP₃Wt_sq_ge : 9 * ε ^ 2 ≤ ‖P₃ Wt‖ ^ 2 := by
    have h1 : (3 * ε) ^ 2 ≤ ‖P₃ Wt‖ ^ 2 := by nlinarith only [hP₃Wt_ge, hε, norm_nonneg (P₃ Wt)]
    linarith [show (3 * ε) ^ 2 = 9 * ε ^ 2 by ring]
  rw [hP₃W_eq]
  have hmul : (9 * c₁ ^ 2 * ε ^ 2) * (9 * ε ^ 2) ≤ ‖W‖ ^ 2 * ‖P₃ Wt‖ ^ 2 :=
    mul_le_mul hW_sq_ge hP₃Wt_sq_ge (by positivity) (sq_nonneg ‖W‖)
  have h81 : 9 * c₁ ^ 2 * ε ^ 4 ≤ (9 * c₁ ^ 2 * ε ^ 2) * (9 * ε ^ 2) := by
    have hnn : 0 ≤ c₁ ^ 2 * ε ^ 4 := by positivity
    linarith [show (9 * c₁ ^ 2 * ε ^ 2) * (9 * ε ^ 2) = 81 * (c₁ ^ 2 * ε ^ 4) by ring]
  exact h81.trans hmul

/-- **Pure-state consecutive measurement lower bound** (`Proposition 3`, ,
`main.tex:938-1008`): for any unit vector `Ω` in a complex inner product space and three
orthogonal projectors `P₁, P₂, P₃` with average acceptance
`V = (1 / 3) (‖P₁ Ω‖² + ‖P₂ Ω‖² + ‖P₃ Ω‖²) = 2 / 3 + ε` (`ε ≥ 0`),
`(1 / 2) (‖P₃ P₂ P₁ Ω‖² + ‖P₃ P₁ P₂ Ω‖²) ≥ 9 ε⁴ / 2`. -/
theorem proposition_S_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P₁ P₂ P₃ : E →ₗ[ℂ] E} (hP₁ : IsOrthProjLin P₁) (hP₂ : IsOrthProjLin P₂)
    (hP₃ : IsOrthProjLin P₃) {Ω : E} (hΩ : ‖Ω‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hV : (1 / 3 : ℝ) * (‖P₁ Ω‖ ^ 2 + ‖P₂ Ω‖ ^ 2 + ‖P₃ Ω‖ ^ 2) = 2 / 3 + ε) :
    9 * ε ^ 4 / 2 ≤ (1 / 2 : ℝ) * (‖P₃ (P₂ (P₁ Ω))‖ ^ 2 + ‖P₃ (P₁ (P₂ Ω))‖ ^ 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_div]
    positivity
  · have h1 := norm_P3_P2_P1_sq_ge hP₁ hP₂ hP₃ hΩ hε_pos hV
    have hV_swap : (1 / 3 : ℝ) * (‖P₂ Ω‖ ^ 2 + ‖P₁ Ω‖ ^ 2 + ‖P₃ Ω‖ ^ 2) = 2 / 3 + ε := by linarith
    have h2 := norm_P3_P2_P1_sq_ge hP₂ hP₁ hP₃ hΩ hε_pos hV_swap
    have hc₃_le : ‖P₃ Ω‖ ≤ 1 := by simpa only [hΩ] using hP₃.norm_le Ω
    have hc12 : 1 ≤ ‖P₁ Ω‖ ^ 2 + ‖P₂ Ω‖ ^ 2 := by nlinarith [norm_nonneg (P₃ Ω)]
    have hε4 : 0 ≤ ε ^ 4 := by positivity
    nlinarith

end PureStateBound

/-! ### Matrix Projectors, Lemma 3 (`[CL17]` Prop. 4), and Proposition 2 (`Proposition:Hard`) -/

section MatrixProjectors

variable {ι : Type*} [Fintype ι]

/-- A complex matrix is an orthogonal projector if it is Hermitian and idempotent. -/
def IsOrthProjMatrix (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- A finite family `{P_s}` of pairwise orthogonal projectors (`main.tex:883`, `1013`). -/
def IsOrthProjFamily {α : Type*} (P : α → Matrix ι ι ℂ) : Prop :=
  (∀ a, IsOrthProjMatrix (P a)) ∧ ∀ a b, a ≠ b → P a * P b = 0

theorem isOrthProjMatrix_iff {P : Matrix ι ι ℂ} :
    IsOrthProjMatrix P ↔ P.IsHermitian ∧ P * P = P :=
  Iff.rfl

theorem isOrthProjFamily_iff {α : Type*} {P : α → Matrix ι ι ℂ} :
    IsOrthProjFamily P ↔ (∀ a, IsOrthProjMatrix (P a)) ∧ ∀ a b, a ≠ b → P a * P b = 0 :=
  Iff.rfl

/-- Linear operator `ψ ↦ A *ᵥ ψ` on `EuclideanSpace ℂ ι`. -/
private def matToEuclidLin (A : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 (A *ᵥ ψ.ofLp)
  map_add' x y := by ext i; exact congrFun (Matrix.mulVec_add A x.ofLp y.ofLp) i
  map_smul' c x := by ext i; exact congrFun (Matrix.mulVec_smul A c x.ofLp) i

theorem IsOrthProjMatrix.posSemidef {P : Matrix ι ι ℂ} (hP : IsOrthProjMatrix P) :
    P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.1.eq, hP.2]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P

private theorem IsOrthProjMatrix.toOrthProjLin {P : Matrix ι ι ℂ} (hP : IsOrthProjMatrix P) :
    IsOrthProjLin (matToEuclidLin P) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change inner ℂ (WithLp.toLp 2 (P *ᵥ x.ofLp)) y = inner ℂ x (WithLp.toLp 2 (P *ᵥ y.ofLp))
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_mulVec, hP.1.eq]
    rw [dotProduct_comm (P *ᵥ y.ofLp), Matrix.dotProduct_mulVec, dotProduct_comm]
  · ext i
    change (P *ᵥ (P *ᵥ x.ofLp)) i = (P *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec, hP.2]

theorem IsOrthProjFamily.sum_isOrthProjMatrix {α : Type*} [Fintype α]
    {P : α → Matrix ι ι ℂ} (hP : IsOrthProjFamily P) :
    IsOrthProjMatrix (∑ a : α, P a) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (hP.1 a).1.eq
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · exact (hP.1 a).2
    · intro b _ hba
      exact hP.2 a b hba.symm
    · intro h; exact absurd (Finset.mem_univ a) h

private theorem norm_matToEuclidLin_sq_eq_trace (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖matToEuclidLin A ψ‖ ^ 2 = (A * pureState ψ * Aᴴ).trace.re := by
  have h1 : ((‖matToEuclidLin A ψ‖ ^ 2 : ℝ) : ℂ) =
      star (A *ᵥ ψ.ofLp) ⬝ᵥ (A *ᵥ ψ.ofLp) := by
    rw [Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq]
    rfl
  have h2 : A * pureState ψ * Aᴴ = Matrix.vecMulVec (A *ᵥ ψ.ofLp) (star (A *ᵥ ψ.ofLp)) := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h3 : (A * pureState ψ * Aᴴ).trace = star (A *ᵥ ψ.ofLp) ⬝ᵥ (A *ᵥ ψ.ofLp) := by
    rw [h2, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [h3, ← h1, Complex.ofReal_re]

/-- Matrix specialization of `Proposition 3` (`main.tex:938-1008`). -/
theorem proposition_S_eq_one_matrix {P₁ P₂ P₃ : Matrix ι ι ℂ}
    (hP₁ : IsOrthProjMatrix P₁) (hP₂ : IsOrthProjMatrix P₂) (hP₃ : IsOrthProjMatrix P₃)
    {Ω : EuclideanSpace ℂ ι} (hΩ : ‖Ω‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hV : (1 / 3 : ℝ) * ((P₁ * pureState Ω).trace.re + (P₂ * pureState Ω).trace.re +
        (P₃ * pureState Ω).trace.re) = 2 / 3 + ε) :
    9 * ε ^ 4 / 2 ≤
      (1 / 2 : ℝ) *
        ((P₃ * P₂ * P₁ * pureState Ω * P₁ * P₂).trace.re +
          (P₃ * P₁ * P₂ * pureState Ω * P₂ * P₁).trace.re) := by
  have hproj_tr (P : Matrix ι ι ℂ) (hP : IsOrthProjMatrix P) :
      (P * pureState Ω).trace.re = ‖matToEuclidLin P Ω‖ ^ 2 := by
    rw [norm_matToEuclidLin_sq_eq_trace, hP.1.eq, Matrix.trace_mul_cycle, hP.2]
  have htriple (A B C : Matrix ι ι ℂ) (hA : IsOrthProjMatrix A) (hB : IsOrthProjMatrix B)
      (hC : IsOrthProjMatrix C) :
      (C * B * A * pureState Ω * A * B).trace.re =
        ‖matToEuclidLin C (matToEuclidLin B (matToEuclidLin A Ω))‖ ^ 2 := by
    have hcomp :
        matToEuclidLin C (matToEuclidLin B (matToEuclidLin A Ω)) =
          matToEuclidLin (C * B * A) Ω := by
      ext i
      change (C *ᵥ (B *ᵥ (A *ᵥ Ω.ofLp))) i = ((C * B * A) *ᵥ Ω.ofLp) i
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcomp, norm_matToEuclidLin_sq_eq_trace]
    have hconj : (C * B * A)ᴴ = A * B * C := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.1.eq, hB.1.eq, hC.1.eq,
        Matrix.mul_assoc]
    rw [hconj]
    have hcyc : (C * B * A * pureState Ω * (A * B * C)).trace =
        (C * B * A * pureState Ω * A * B).trace := by
      calc (C * B * A * pureState Ω * (A * B * C)).trace
          = ((C * B * A * pureState Ω * A * B) * C).trace := by simp only [Matrix.mul_assoc]
        _ = (C * (C * B * A * pureState Ω * A * B)).trace := Matrix.trace_mul_comm _ C
        _ = ((C * C) * B * A * pureState Ω * A * B).trace := by simp only [Matrix.mul_assoc]
        _ = (C * B * A * pureState Ω * A * B).trace := by rw [hC.2]
    rw [hcyc]
  rw [hproj_tr P₁ hP₁, hproj_tr P₂ hP₂, hproj_tr P₃ hP₃] at hV
  rw [htriple P₁ P₂ P₃ hP₁ hP₂ hP₃, htriple P₂ P₁ P₃ hP₂ hP₁ hP₃]
  exact proposition_S_eq_one hP₁.toOrthProjLin hP₂.toOrthProjLin hP₃.toOrthProjLin hΩ hε hV

/-- Elementary Cauchy–Schwarz inequality `(∑_{a ∈ s} f a)² ≤ |s| · ∑_{a ∈ s} (f a)²`. -/
private theorem sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hexp :
      ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        2 * ((s.card : ℝ) * ∑ a ∈ s, f a ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    have h1 : ∀ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ s, f b) + ∑ b ∈ s, f b ^ 2 := by
      intro a _
      calc ∑ b ∈ s, (f a - f b) ^ 2
          = ∑ b ∈ s, (f a ^ 2 - 2 * f a * f b + f b ^ 2) :=
              Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ b ∈ s, f a ^ 2 - ∑ b ∈ s, 2 * f a * f b + ∑ b ∈ s, f b ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ s, f b) + ∑ b ∈ s, f b ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ a ∈ s, 2 * f a * (∑ b ∈ s, f b) = 2 * (∑ a ∈ s, f a) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [hmid]; ring
  linarith

/-- **Projector-splitting operator inequality** (`Lemma 3`, ,
Proposition 4 of [CL17], `main.tex:1012-1015`): for any finite family of Hermitian matrices
`{P_a}_{a ∈ s}` with sum `P = ∑_{a ∈ s} P_a` and any vector `ψ`,
`|s| · ∑_{a ∈ s} P_a |ψ⟩⟨ψ| P_a - P |ψ⟩⟨ψ| P` is positive semidefinite. -/
theorem lemma_from_CL17_scaled {α : Type*} (s : Finset α) (P : α → Matrix ι ι ℂ)
    (hH : ∀ a ∈ s, (P a).IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    ((s.card : ℂ) • (∑ a ∈ s, P a * pureState ψ * P a) -
      (∑ a ∈ s, P a) * pureState ψ * (∑ a ∈ s, P a)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm_term (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
      (A * pureState ψ * A).IsHermitian := by
    have hpsd : (A * pureState ψ * Aᴴ).PosSemidef :=
      (posSemidef_pureState ψ).mul_mul_conjTranspose_same A
    rw [hA.eq] at hpsd
    exact hpsd.isHermitian
  have hPsum_H : (∑ a ∈ s, P a).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a ha ↦ (hH a ha).eq
  have hHerm : ((s.card : ℂ) • (∑ a ∈ s, P a * pureState ψ * P a) -
      (∑ a ∈ s, P a) * pureState ψ * (∑ a ∈ s, P a)).IsHermitian := by
    have h1 : (∑ a ∈ s, P a * pureState ψ * P a).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun a ha ↦ (hHerm_term (P a) (hH a ha)).eq
    have hsc : IsSelfAdjoint (s.card : ℂ) := by simp [IsSelfAdjoint]
    exact (h1.smul hsc).sub (hHerm_term _ hPsum_H)
  refine ⟨hHerm, fun x ↦ ?_⟩
  have hquad (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
      star x ⬝ᵥ ((A * pureState ψ * A) *ᵥ x) =
        ((‖star (A *ᵥ x) ⬝ᵥ ψ.ofLp‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (A * pureState ψ * A) *ᵥ x =
        ((star ψ.ofLp ⬝ᵥ (A *ᵥ x)) : ℂ) • (A *ᵥ ψ.ofLp) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ((A * pureState ψ * A) *ᵥ x) i
          = ∑ l, (∑ k, (∑ j, A i j * (ψ.ofLp j * star (ψ.ofLp k))) * A k l) * x l := by
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, pureState_apply]
        _ = ∑ l, ∑ k, (∑ j, A i j * ψ.ofLp j) * (star (ψ.ofLp k) * A k l * x l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j, A i j * ψ.ofLp j) * (∑ l, ∑ k, star (ψ.ofLp k) * A k l * x l) := by
              simp only [← Finset.mul_sum]
        _ = (∑ k, star (ψ.ofLp k) * ∑ l, A k l * x l) * (∑ j, A i j * ψ.ofLp j) := by
              rw [mul_comm, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = (star ψ.ofLp ⬝ᵥ (A *ᵥ x)) * (A *ᵥ ψ.ofLp) i := by
              simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
    rw [h1, dotProduct_smul, smul_eq_mul]
    have h2 : star x ⬝ᵥ (A *ᵥ ψ.ofLp) = star (A *ᵥ x) ⬝ᵥ ψ.ofLp := by
      rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
    have h3 : star ψ.ofLp ⬝ᵥ (A *ᵥ x) = star (star (A *ᵥ x) ⬝ᵥ ψ.ofLp) := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h2, h3, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hre_nonneg :
      0 ≤ (s.card : ℝ) * (∑ a ∈ s, ‖star (P a *ᵥ x) ⬝ᵥ ψ.ofLp‖ ^ 2) -
        ‖star ((∑ a ∈ s, P a) *ᵥ x) ⬝ᵥ ψ.ofLp‖ ^ 2 := by
    have hsum_val :
        star ((∑ a ∈ s, P a) *ᵥ x) ⬝ᵥ ψ.ofLp = ∑ a ∈ s, star (P a *ᵥ x) ⬝ᵥ ψ.ofLp := by
      rw [Matrix.sum_mulVec, star_sum]
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum_val]
    have htri : ‖∑ a ∈ s, star (P a *ᵥ x) ⬝ᵥ ψ.ofLp‖ ≤
        ∑ a ∈ s, ‖star (P a *ᵥ x) ⬝ᵥ ψ.ofLp‖ := norm_sum_le _ _
    have hcs := sq_sum_le_card_mul_sum_sq' s (fun a ↦ ‖star (P a *ᵥ x) ⬝ᵥ ψ.ofLp‖)
    have hsq : ‖∑ a ∈ s, star (P a *ᵥ x) ⬝ᵥ ψ.ofLp‖ ^ 2 ≤
        (∑ a ∈ s, ‖star (P a *ᵥ x) ⬝ᵥ ψ.ofLp‖) ^ 2 := by
      nlinarith [norm_nonneg (∑ a ∈ s, star (P a *ᵥ x) ⬝ᵥ ψ.ofLp)]
    linarith
  have heval :
      star x ⬝ᵥ (((s.card : ℂ) • (∑ a ∈ s, P a * pureState ψ * P a) -
        (∑ a ∈ s, P a) * pureState ψ * (∑ a ∈ s, P a)) *ᵥ x) =
      (((s.card : ℝ) * (∑ a ∈ s, ‖star (P a *ᵥ x) ⬝ᵥ ψ.ofLp‖ ^ 2) -
        ‖star ((∑ a ∈ s, P a) *ᵥ x) ⬝ᵥ ψ.ofLp‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.sum_mulVec, dotProduct_sum, hquad _ hPsum_H]
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    congr 2
    exact Finset.sum_congr rfl fun a ha ↦ hquad (P a) (hH a ha)
  rw [heval]
  exact Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact hre_nonneg, by rw [Complex.ofReal_im]⟩

/-- **Lemma 3 (Proposition 4 of [CL17], `main.tex:1012-1015`)**:
for orthogonal projectors `P = ∑_{a ∈ s} P_a` with `|s| > 0` and any state `ψ`,
`(1 / |s|) • P |ψ⟩⟨ψ| P ≤ ∑_{a ∈ s} P_a |ψ⟩⟨ψ| P_a` in the Loewner (positive semidefinite) order. -/
theorem lemma_from_CL17 {α : Type*} (s : Finset α) (hs : 0 < s.card) (P : α → Matrix ι ι ℂ)
    (hP : ∀ a ∈ s, IsOrthProjMatrix (P a)) (ψ : EuclideanSpace ℂ ι) :
    ((s.card : ℂ)⁻¹ • ((∑ a ∈ s, P a) * pureState ψ * (∑ a ∈ s, P a))) ≤
      ∑ a ∈ s, P a * pureState ψ * P a := by
  rw [Matrix.le_iff]
  have hscaled := lemma_from_CL17_scaled s P (fun a ha ↦ (hP a ha).1) ψ
  have hinv_nn : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := by positivity
  have hsmul := hscaled.smul hinv_nn
  have hcast : ((s.card : ℝ)⁻¹ : ℝ) •
      ((s.card : ℂ) • (∑ a ∈ s, P a * pureState ψ * P a) -
        (∑ a ∈ s, P a) * pureState ψ * (∑ a ∈ s, P a)) =
      ∑ a ∈ s, P a * pureState ψ * P a -
        (s.card : ℂ)⁻¹ • ((∑ a ∈ s, P a) * pureState ψ * (∑ a ∈ s, P a)) := by
    have hne : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hs)
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, smul_eq_mul]
    field_simp [hne]
  rwa [hcast] at hsmul

/-- Canonical purification `|Ω⟩ = vec(√σ) ∈ ℂ^{ι × ι}` of a density matrix `σ`
(`main.tex:1020-1029`). -/
noncomputable def sqrtPurification [DecidableEq ι] (σ : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p ↦ CFC.sqrt σ p.1 p.2

theorem norm_sqrtPurification [DecidableEq ι] {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    ‖sqrtPurification σ‖ = 1 := by
  have hsqrt_H : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (CFC.sqrt_nonneg σ).isSelfAdjoint.star_eq
  have hsqrt_sq : CFC.sqrt σ * CFC.sqrt σ = σ :=
    CFC.sqrt_mul_sqrt_self σ (Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef)
  have hnorm_sq : ((‖sqrtPurification σ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    simp only [sqrtPurification, WithLp.ofLp_toLp, Fintype.sum_prod_type]
    have htr : ((CFC.sqrt σ)ᴴ * CFC.sqrt σ).trace = 1 := by
      rw [hsqrt_H, hsqrt_sq, hσ.trace_eq_one]
    rw [← htr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hreal : ‖sqrtPurification σ‖ ^ 2 = 1 := by exact_mod_cast hnorm_sq
  nlinarith [norm_nonneg (sqrtPurification σ)]

theorem partialTraceRight_pureState_sqrtPurification [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    partialTraceRight (pureState (sqrtPurification σ)) = σ := by
  have hsqrt_H : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (CFC.sqrt_nonneg σ).isSelfAdjoint.star_eq
  have hsqrt_sq : CFC.sqrt σ * CFC.sqrt σ = σ :=
    CFC.sqrt_mul_sqrt_self σ (Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef)
  ext i j
  rw [partialTraceRight_apply]
  conv_rhs => rw [← hsqrt_sq]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pureState_apply]
  change CFC.sqrt σ i k * star (CFC.sqrt σ j k) = CFC.sqrt σ i k * CFC.sqrt σ k j
  have hkj : CFC.sqrt σ k j = star (CFC.sqrt σ j k) := by
    have := congrArg (fun M : Matrix ι ι ℂ ↦ M k j) hsqrt_H.symm
    simpa [Matrix.conjTranspose_apply] using this
  rw [hkj]

private theorem trace_kronecker_one_purification [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) (A B : Matrix ι ι ℂ) :
    ((A ⊗ₖ (1 : Matrix ι ι ℂ)) * pureState (sqrtPurification σ) *
      (B ⊗ₖ (1 : Matrix ι ι ℂ))).trace = (A * σ * B).trace := by
  rw [Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    trace_kronecker_one_mul, partialTraceRight_pureState_sqrtPurification hσ,
    Matrix.mul_assoc B A σ, Matrix.trace_mul_comm B (A * σ)]

/-- Consecutive-measurement success probability `E` for three projector families and a density
matrix `σ` (`main.tex:886`). -/
noncomputable def consecutiveSuccess {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (P₁ : α₁ → Matrix ι ι ℂ) (P₂ : α₂ → Matrix ι ι ℂ) (P₃ : α₃ → Matrix ι ι ℂ)
    (σ : Matrix ι ι ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ s₃ : α₃, ∑ s₂ : α₂, ∑ s₁ : α₁,
        (P₃ s₃ * P₂ s₂ * P₁ s₁ * σ * P₁ s₁ * P₂ s₂).trace.re) +
     (∑ s₃ : α₃, ∑ s₂ : α₂, ∑ s₁ : α₁,
        (P₃ s₃ * P₁ s₁ * P₂ s₂ * σ * P₂ s₂ * P₁ s₁).trace.re))

theorem consecutiveSuccess_eq {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (P₁ : α₁ → Matrix ι ι ℂ) (P₂ : α₂ → Matrix ι ι ℂ) (P₃ : α₃ → Matrix ι ι ℂ)
    (σ : Matrix ι ι ℂ) :
    consecutiveSuccess P₁ P₂ P₃ σ =
      (1 / 2 : ℝ) *
        ((∑ s₃ : α₃, ∑ s₂ : α₂, ∑ s₁ : α₁,
            (P₃ s₃ * P₂ s₂ * P₁ s₁ * σ * P₁ s₁ * P₂ s₂).trace.re) +
         (∑ s₃ : α₃, ∑ s₂ : α₂, ∑ s₁ : α₁,
            (P₃ s₃ * P₁ s₁ * P₂ s₂ * σ * P₂ s₂ * P₁ s₁).trace.re)) := by
  rfl

/-- Counterexample 1 to literal `Proposition 2` (`main.tex:884`):
without the `1 / 3` averaging factor in `V = ∑ᵢ tr(Pᵢ σ)`, taking `P₁ = P₂ = P₃ = 1` on `ℂ¹`
gives `V = 3` and `E = 1 < 9 (3 - 2 / 3)⁴ / 2`. -/
theorem proposition_hard_missing_third_counterexample :
    ∃ (σ : Matrix (Fin 1) (Fin 1) ℂ) (P₁ P₂ P₃ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
      IsDensityMatrix σ ∧ IsOrthProjFamily P₁ ∧ IsOrthProjFamily P₂ ∧ IsOrthProjFamily P₃ ∧
      let V_lit := ((∑ s, P₁ s) * σ).trace.re + ((∑ s, P₂ s) * σ).trace.re +
        ((∑ s, P₃ s) * σ).trace.re
      consecutiveSuccess P₁ P₂ P₃ σ < 9 * (V_lit - 2 / 3) ^ 4 / (2 * 1 * 1) := by
  have hone : IsOrthProjFamily (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    ⟨fun _ ↦ ⟨Matrix.isHermitian_one, Matrix.mul_one 1⟩,
      fun a b hab ↦ absurd (Subsingleton.elim a b) hab⟩
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, ⟨Matrix.PosSemidef.one, by simp⟩,
    hone, hone, hone, ?_⟩
  simp only [consecutiveSuccess, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
    Matrix.mul_one, Matrix.trace_one, Complex.one_re, Nat.cast_one]
  norm_num

/-- Counterexample 2 to literal `Proposition 2` (`main.tex:889`):
without the `V ≥ 2 / 3` hypothesis, taking `P₁ = P₂ = P₃ = 0` on `ℂ¹` (with `S₁ = S₂ = S₃ = 1`)
gives `V = 0` and `E = 0 < 9 (0 - 2 / 3)⁴ / 2 = 8 / 9`. -/
theorem proposition_hard_missing_ge_two_thirds_counterexample :
    ∃ (σ : Matrix (Fin 1) (Fin 1) ℂ) (P₁ P₂ P₃ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
      IsDensityMatrix σ ∧ IsOrthProjFamily P₁ ∧ IsOrthProjFamily P₂ ∧ IsOrthProjFamily P₃ ∧
      let V := (1 / 3 : ℝ) * (((∑ s, P₁ s) * σ).trace.re + ((∑ s, P₂ s) * σ).trace.re +
        ((∑ s, P₃ s) * σ).trace.re)
      consecutiveSuccess P₁ P₂ P₃ σ < 9 * (V - 2 / 3) ^ 4 / (2 * 1 * 1) := by
  have hzero : IsOrthProjFamily (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    ⟨fun _ ↦ ⟨Matrix.isHermitian_zero, Matrix.mul_zero 0⟩, fun _ _ _ ↦ Matrix.mul_zero 0⟩
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ⟨Matrix.PosSemidef.one, by simp⟩,
    hzero, hzero, hzero, ?_⟩
  simp only [consecutiveSuccess, Finset.sum_const_zero, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.trace_zero, Complex.zero_re]
  norm_num

/-- Nonnegativity of `consecutiveSuccess` for any density matrix (or PSD matrix) `σ` and
three families of orthogonal projectors. -/
theorem consecutiveSuccess_nonneg {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {P₁ : α₁ → Matrix ι ι ℂ} {P₂ : α₂ → Matrix ι ι ℂ} {P₃ : α₃ → Matrix ι ι ℂ}
    (hP₁ : IsOrthProjFamily P₁) (hP₂ : IsOrthProjFamily P₂) (hP₃ : IsOrthProjFamily P₃)
    {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    0 ≤ consecutiveSuccess P₁ P₂ P₃ σ := by
  have hterm (A B C : Matrix ι ι ℂ) (hA : IsOrthProjMatrix A) (hB : IsOrthProjMatrix B)
      (hC : IsOrthProjMatrix C) :
      0 ≤ (C * B * A * σ * A * B).trace.re := by
    have hmid : (B * A * σ * A * B).PosSemidef := by
      have h1 : (B * A)ᴴ = A * B := by rw [Matrix.conjTranspose_mul, hA.1.eq, hB.1.eq]
      have h2 : B * A * σ * A * B = (B * A) * σ * (B * A)ᴴ := by
        rw [h1]; simp only [Matrix.mul_assoc]
      rw [h2]
      exact hσ.mul_mul_conjTranspose_same (B * A)
    have htr : C * B * A * σ * A * B = C * (B * A * σ * A * B) := by simp only [Matrix.mul_assoc]
    rw [htr]
    exact (Complex.nonneg_iff.mp (hC.posSemidef.trace_mul_nonneg hmid)).1
  rw [consecutiveSuccess]
  refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun s₃ _ ↦ Finset.sum_nonneg fun s₂ _ ↦ Finset.sum_nonneg fun s₁ _ ↦
      hterm (P₁ s₁) (P₂ s₂) (P₃ s₃) (hP₁.1 s₁) (hP₂.1 s₂) (hP₃.1 s₃)
  · exact Finset.sum_nonneg fun s₃ _ ↦ Finset.sum_nonneg fun s₂ _ ↦ Finset.sum_nonneg fun s₁ _ ↦
      hterm (P₂ s₂) (P₁ s₁) (P₃ s₃) (hP₂.1 s₂) (hP₁.1 s₁) (hP₃.1 s₃)

private theorem trace_le_of_posSemidef_sub {κ : Type*} [Fintype κ]
    {R A B : Matrix κ κ ℂ} (hR : R.PosSemidef) (hAB : (A - B).PosSemidef) :
    (R * B).trace.re ≤ (R * A).trace.re := by
  have h := (Complex.nonneg_iff.mp (hR.trace_mul_nonneg hAB)).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

private theorem trace_sum_orthProjFamily_le_one {α : Type*} [Fintype α]
    {P : α → Matrix ι ι ℂ} (hP : IsOrthProjFamily P) {σ : Matrix ι ι ℂ}
    (hσ : IsDensityMatrix σ) :
    ((∑ s, P s) * σ).trace.re ≤ 1 := by
  classical
  have hQ := hP.sum_isOrthProjMatrix
  have h1Q : (1 - ∑ s, P s).PosSemidef := by
    have hid : 1 - ∑ s, P s = (1 - ∑ s, P s)ᴴ * (1 - ∑ s, P s) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.1.eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ.2]
      abel
    rw [hid]
    exact posSemidef_conjTranspose_mul_self _
  have hnonneg := (Complex.nonneg_iff.mp (h1Q.trace_mul_nonneg hσ.posSemidef)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.trace_eq_one,
    Complex.sub_re, Complex.one_re] at hnonneg
  linarith

private theorem isOrthProjFamily_kronecker_one [DecidableEq ι] {α : Type*}
    {P : α → Matrix ι ι ℂ} (hP : IsOrthProjFamily P) :
    IsOrthProjFamily (fun a ↦ P a ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  refine ⟨fun a ↦ ⟨?_, ?_⟩, fun a b hab ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_kronecker, Matrix.conjTranspose_one, (hP.1 a).1.eq]
  · rw [← Matrix.mul_kronecker_mul, (hP.1 a).2, Matrix.mul_one]
  · rw [← Matrix.mul_kronecker_mul, hP.2 a b hab, Matrix.zero_kronecker]

omit [Fintype ι] in
private theorem sum_kronecker_one [DecidableEq ι] {α : Type*} [Fintype α]
    (P : α → Matrix ι ι ℂ) :
    ∑ a : α, (P a ⊗ₖ (1 : Matrix ι ι ℂ)) = (∑ a : α, P a) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

/-- Single-ordering reduction via `Lemma 3` applied twice on a pure state `Ω`
(`main.tex:1030-1037`). -/
private theorem pure_consecutive_single_ge {κ α₁ α₂ α₃ : Type*} [Fintype κ]
    [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {P₁ : α₁ → Matrix κ κ ℂ} {P₂ : α₂ → Matrix κ κ ℂ} {P₃ : α₃ → Matrix κ κ ℂ}
    (hP₁ : IsOrthProjFamily P₁) (hP₂ : IsOrthProjFamily P₂) (hP₃ : IsOrthProjFamily P₃)
    (h1 : 0 < Fintype.card α₁) (h2 : 0 < Fintype.card α₂) (Ω : EuclideanSpace ℂ κ) :
    ((Fintype.card α₁ : ℝ) * Fintype.card α₂)⁻¹ *
        ((∑ s₃, P₃ s₃) * (∑ s₂, P₂ s₂) * (∑ s₁, P₁ s₁) * pureState Ω *
          (∑ s₁, P₁ s₁) * (∑ s₂, P₂ s₂)).trace.re ≤
      ∑ s₃ : α₃, ∑ s₂ : α₂, ∑ s₁ : α₁,
        (P₃ s₃ * P₂ s₂ * P₁ s₁ * pureState Ω * P₁ s₁ * P₂ s₂).trace.re := by
  set Q₁ := ∑ s₁ : α₁, P₁ s₁
  set Q₂ := ∑ s₂ : α₂, P₂ s₂
  set Q₃ := ∑ s₃ : α₃, P₃ s₃
  have hQ₁ : IsOrthProjMatrix Q₁ := hP₁.sum_isOrthProjMatrix
  have hQ₃ : IsOrthProjMatrix Q₃ := hP₃.sum_isOrthProjMatrix
  -- Step 1: apply Lemma 3 to P₁.
  have hL1 : ((Fintype.card α₁ : ℂ)⁻¹ • (Q₁ * pureState Ω * Q₁)) ≤
      ∑ s₁ : α₁, P₁ s₁ * pureState Ω * P₁ s₁ := by
    simpa only [Finset.card_univ] using
      lemma_from_CL17 Finset.univ (by simpa only [Finset.card_univ] using h1) P₁
        (fun a _ ↦ hP₁.1 a) Ω
  have hstep1 :
      (Fintype.card α₁ : ℝ)⁻¹ *
          ∑ s₂ : α₂, (Q₃ * (P₂ s₂ * (Q₁ * pureState Ω * Q₁) * P₂ s₂)).trace.re ≤
        ∑ s₂ : α₂, ∑ s₁ : α₁, (Q₃ * (P₂ s₂ * (P₁ s₁ * pureState Ω * P₁ s₁) * P₂ s₂)).trace.re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s₂ _ ↦ ?_
    have hconj :
        (P₂ s₂ * (∑ s₁ : α₁, P₁ s₁ * pureState Ω * P₁ s₁) * P₂ s₂ -
          P₂ s₂ * ((Fintype.card α₁ : ℂ)⁻¹ • (Q₁ * pureState Ω * Q₁)) * P₂ s₂).PosSemidef := by
      have hsub := Matrix.le_iff.mp hL1
      have h := hsub.mul_mul_conjTranspose_same (P₂ s₂)
      rw [(hP₂.1 s₂).1.eq, Matrix.mul_sub, Matrix.sub_mul] at h
      exact h
    have htr := trace_le_of_posSemidef_sub hQ₃.posSemidef hconj
    have hlinL :
        (Q₃ * (P₂ s₂ * ((Fintype.card α₁ : ℂ)⁻¹ • (Q₁ * pureState Ω * Q₁)) * P₂ s₂)).trace.re =
          (Fintype.card α₁ : ℝ)⁻¹ * (Q₃ * (P₂ s₂ * (Q₁ * pureState Ω * Q₁) * P₂ s₂)).trace.re := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hlinR :
        (Q₃ * (P₂ s₂ * (∑ s₁ : α₁, P₁ s₁ * pureState Ω * P₁ s₁) * P₂ s₂)).trace.re =
          ∑ s₁ : α₁, (Q₃ * (P₂ s₂ * (P₁ s₁ * pureState Ω * P₁ s₁) * P₂ s₂)).trace.re := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    linarith
  -- Step 2: apply Lemma 3 to P₂ with ψ' = Q₁ Ω.
  let Ω₁ : EuclideanSpace ℂ κ := matToEuclidLin Q₁ Ω
  have hpure_Ω₁ : pureState Ω₁ = Q₁ * pureState Ω * Q₁ := by
    ext i j
    have hH := hQ₁.1.eq
    rw [pureState_apply]
    change (Q₁ *ᵥ Ω.ofLp) i * star ((Q₁ *ᵥ Ω.ofLp) j) = (Q₁ * pureState Ω * Q₁) i j
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, pureState_apply,
      Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hkj : Q₁ k j = star (Q₁ j k) := by
      have := congrArg (fun M : Matrix κ κ ℂ ↦ M k j) hH.symm
      simpa [Matrix.conjTranspose_apply] using this
    rw [← hkj]
    ring
  have hL2 : ((Fintype.card α₂ : ℂ)⁻¹ • (Q₂ * pureState Ω₁ * Q₂)) ≤
      ∑ s₂ : α₂, P₂ s₂ * pureState Ω₁ * P₂ s₂ := by
    simpa only [Finset.card_univ] using
      lemma_from_CL17 Finset.univ (by simpa only [Finset.card_univ] using h2) P₂
        (fun a _ ↦ hP₂.1 a) Ω₁
  have hstep2 :
      (Fintype.card α₂ : ℝ)⁻¹ * (Q₃ * (Q₂ * (Q₁ * pureState Ω * Q₁) * Q₂)).trace.re ≤
        ∑ s₂ : α₂, (Q₃ * (P₂ s₂ * (Q₁ * pureState Ω * Q₁) * P₂ s₂)).trace.re := by
    have htr := trace_le_of_posSemidef_sub hQ₃.posSemidef (Matrix.le_iff.mp hL2)
    rw [hpure_Ω₁] at htr
    have hlinL :
        (Q₃ * ((Fintype.card α₂ : ℂ)⁻¹ • (Q₂ * (Q₁ * pureState Ω * Q₁) * Q₂))).trace.re =
          (Fintype.card α₂ : ℝ)⁻¹ * (Q₃ * (Q₂ * (Q₁ * pureState Ω * Q₁) * Q₂)).trace.re := by
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hlinR :
        (Q₃ * (∑ s₂ : α₂, P₂ s₂ * (Q₁ * pureState Ω * Q₁) * P₂ s₂)).trace.re =
          ∑ s₂ : α₂, (Q₃ * (P₂ s₂ * (Q₁ * pureState Ω * Q₁) * P₂ s₂)).trace.re := by
      simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    linarith
  -- Step 3: combine and rewrite sums.
  have hrhs' :
      (∑ s₂ : α₂, ∑ s₁ : α₁, (Q₃ * (P₂ s₂ * (P₁ s₁ * pureState Ω * P₁ s₁) * P₂ s₂)).trace.re) =
        ∑ s₃ : α₃, ∑ s₂ : α₂, ∑ s₁ : α₁,
          (P₃ s₃ * P₂ s₂ * P₁ s₁ * pureState Ω * P₁ s₁ * P₂ s₂).trace.re := by
    have hQ3_expand (s₂ : α₂) (s₁ : α₁) :
        (Q₃ * (P₂ s₂ * (P₁ s₁ * pureState Ω * P₁ s₁) * P₂ s₂)).trace.re =
          ∑ s₃ : α₃, (P₃ s₃ * P₂ s₂ * P₁ s₁ * pureState Ω * P₁ s₁ * P₂ s₂).trace.re := by
      simp only [Q₃, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.mul_assoc]
    simp_rw [hQ3_expand]
    conv_lhs =>
      arg 2; ext s₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hcombine :
      ((Fintype.card α₁ : ℝ) * Fintype.card α₂)⁻¹ *
          (Q₃ * (Q₂ * (Q₁ * pureState Ω * Q₁) * Q₂)).trace.re ≤
        ∑ s₂ : α₂, ∑ s₁ : α₁, (Q₃ * (P₂ s₂ * (P₁ s₁ * pureState Ω * P₁ s₁) * P₂ s₂)).trace.re := by
    rw [mul_inv, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hstep2 (by positivity)) hstep1
  rw [hrhs'] at hcombine
  simpa only [Matrix.mul_assoc] using hcombine

/-- **General consecutive measurement lower bound (guarded form)** (`Proposition 2`,
, `main.tex:882-890`, `1019-1039`):
for three families of pairwise orthogonal projectors `P₁, P₂, P₃`, a density matrix `σ`,
and average acceptance `V = (1 / 3) (tr(P₁ σ) + tr(P₂ σ) + tr(P₃ σ)) ≥ 2 / 3`,
`E ≥ 9 (V - 2 / 3)⁴ / (2 |α₁| |α₂|)`. -/
theorem proposition_hard {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {P₁ : α₁ → Matrix ι ι ℂ} {P₂ : α₂ → Matrix ι ι ℂ} {P₃ : α₃ → Matrix ι ι ℂ}
    (hP₁ : IsOrthProjFamily P₁) (hP₂ : IsOrthProjFamily P₂) (hP₃ : IsOrthProjFamily P₃)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ)
    (hV_ge : 2 / 3 ≤ (1 / 3 : ℝ) *
      (((∑ s₁, P₁ s₁) * σ).trace.re + ((∑ s₂, P₂ s₂) * σ).trace.re +
        ((∑ s₃, P₃ s₃) * σ).trace.re)) :
    9 * ((1 / 3 : ℝ) * (((∑ s₁, P₁ s₁) * σ).trace.re + ((∑ s₂, P₂ s₂) * σ).trace.re +
        ((∑ s₃, P₃ s₃) * σ).trace.re) - 2 / 3) ^ 4 /
      (2 * (Fintype.card α₁ : ℝ) * Fintype.card α₂) ≤
      consecutiveSuccess P₁ P₂ P₃ σ := by
  classical
  set V := (1 / 3 : ℝ) * (((∑ s₁, P₁ s₁) * σ).trace.re + ((∑ s₂, P₂ s₂) * σ).trace.re +
      ((∑ s₃, P₃ s₃) * σ).trace.re) with hV_def
  set ε := V - 2 / 3 with hε_def
  have hε : 0 ≤ ε := sub_nonneg.mpr hV_ge
  rcases eq_or_lt_of_le hε with hε0 | hε_pos
  · rw [← hε0]
    simpa only [zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_div] using
      consecutiveSuccess_nonneg hP₁ hP₂ hP₃ hσ.posSemidef
  · have h1_pos : 0 < Fintype.card α₁ := by
      by_contra h0
      have hemp : IsEmpty α₁ := Fintype.card_eq_zero_iff.mp (by omega)
      have hz : ((∑ s₁ : α₁, P₁ s₁) * σ).trace.re = 0 := by simp
      have h2 := trace_sum_orthProjFamily_le_one hP₂ hσ
      have h3 := trace_sum_orthProjFamily_le_one hP₃ hσ
      linarith [hV_def, hε_def]
    have h2_pos : 0 < Fintype.card α₂ := by
      by_contra h0
      have hemp : IsEmpty α₂ := Fintype.card_eq_zero_iff.mp (by omega)
      have hz : ((∑ s₂ : α₂, P₂ s₂) * σ).trace.re = 0 := by simp
      have h1 := trace_sum_orthProjFamily_le_one hP₁ hσ
      have h3 := trace_sum_orthProjFamily_le_one hP₃ hσ
      linarith [hV_def, hε_def]
    let Ω := sqrtPurification σ
    have hΩ : ‖Ω‖ = 1 := norm_sqrtPurification hσ
    let lift (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ := A ⊗ₖ (1 : Matrix ι ι ℂ)
    have hlift_tr (A : Matrix ι ι ℂ) :
        (lift A * pureState Ω).trace.re = (A * σ).trace.re := by
      have h := trace_kronecker_one_purification hσ A 1
      rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h
      exact congrArg Complex.re h
    have hlift_triple (A B C : Matrix ι ι ℂ) :
        (lift C * lift B * lift A * pureState Ω * lift A * lift B).trace.re =
          (C * B * A * σ * A * B).trace.re := by
      have hL : lift C * lift B * lift A = lift (C * B * A) := by
        simp only [lift, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hR : lift A * lift B = lift (A * B) := by
        simp only [lift, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have h := trace_kronecker_one_purification hσ (C * B * A) (A * B)
      simpa only [Matrix.mul_assoc, hL, hR] using congrArg Complex.re h
    have hP₁' := isOrthProjFamily_kronecker_one hP₁
    have hP₂' := isOrthProjFamily_kronecker_one hP₂
    have hP₃' := isOrthProjFamily_kronecker_one hP₃
    have hE1 := pure_consecutive_single_ge hP₁' hP₂' hP₃' h1_pos h2_pos Ω
    have hE2 := pure_consecutive_single_ge hP₂' hP₁' hP₃' h2_pos h1_pos Ω
    have hS1 := proposition_S_eq_one_matrix
      hP₁'.sum_isOrthProjMatrix hP₂'.sum_isOrthProjMatrix hP₃'.sum_isOrthProjMatrix hΩ hε (by
        simp only [sum_kronecker_one]
        change (1 / 3 : ℝ) * ((lift (∑ s₁, P₁ s₁) * pureState Ω).trace.re +
            (lift (∑ s₂, P₂ s₂) * pureState Ω).trace.re +
            (lift (∑ s₃, P₃ s₃) * pureState Ω).trace.re) = 2 / 3 + ε
        simp only [hlift_tr]
        linarith [hV_def, hε_def])
    have hE_eq :
        consecutiveSuccess (fun a ↦ lift (P₁ a)) (fun a ↦ lift (P₂ a)) (fun a ↦ lift (P₃ a))
          (pureState Ω) = consecutiveSuccess P₁ P₂ P₃ σ := by
      simp only [consecutiveSuccess, hlift_triple]
    rw [← hE_eq, consecutiveSuccess]
    have hS1_scaled :
        ((Fintype.card α₁ : ℝ) * Fintype.card α₂)⁻¹ * (9 * ε ^ 4 / 2) ≤
          (1 / 2 : ℝ) *
            (((Fintype.card α₁ : ℝ) * Fintype.card α₂)⁻¹ *
              ((∑ s₃, lift (P₃ s₃)) * (∑ s₂, lift (P₂ s₂)) * (∑ s₁, lift (P₁ s₁)) * pureState Ω *
                (∑ s₁, lift (P₁ s₁)) * (∑ s₂, lift (P₂ s₂))).trace.re +
             ((Fintype.card α₂ : ℝ) * Fintype.card α₁)⁻¹ *
              ((∑ s₃, lift (P₃ s₃)) * (∑ s₁, lift (P₁ s₁)) * (∑ s₂, lift (P₂ s₂)) * pureState Ω *
                (∑ s₂, lift (P₂ s₂)) * (∑ s₁, lift (P₁ s₁))).trace.re) := by
      rw [mul_comm (Fintype.card α₂ : ℝ) (Fintype.card α₁ : ℝ), ← mul_add, ← mul_assoc,
        mul_comm (1 / 2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hS1 (by positivity)
    have havg :
        ((Fintype.card α₁ : ℝ) * Fintype.card α₂)⁻¹ * (9 * ε ^ 4 / 2) ≤
          (1 / 2 : ℝ) *
            ((∑ s₃, ∑ s₂, ∑ s₁,
                (lift (P₃ s₃) * lift (P₂ s₂) * lift (P₁ s₁) * pureState Ω *
                  lift (P₁ s₁) * lift (P₂ s₂)).trace.re) +
             (∑ s₃, ∑ s₂, ∑ s₁,
                (lift (P₃ s₃) * lift (P₁ s₁) * lift (P₂ s₂) * pureState Ω *
                  lift (P₂ s₂) * lift (P₁ s₁)).trace.re)) := by
      have hE2_swap :
          ((Fintype.card α₂ : ℝ) * Fintype.card α₁)⁻¹ *
              ((∑ s₃, lift (P₃ s₃)) * (∑ s₁, lift (P₁ s₁)) * (∑ s₂, lift (P₂ s₂)) * pureState Ω *
                (∑ s₂, lift (P₂ s₂)) * (∑ s₁, lift (P₁ s₁))).trace.re ≤
            ∑ s₃, ∑ s₂, ∑ s₁,
              (lift (P₃ s₃) * lift (P₁ s₁) * lift (P₂ s₂) * pureState Ω *
                lift (P₂ s₂) * lift (P₁ s₁)).trace.re := by
        refine le_trans hE2 (le_of_eq ?_)
        refine Finset.sum_congr rfl fun s₃ _ ↦ Finset.sum_comm
      linarith
    have hrew :
        9 * ε ^ 4 / (2 * (Fintype.card α₁ : ℝ) * Fintype.card α₂) =
          ((Fintype.card α₁ : ℝ) * Fintype.card α₂)⁻¹ * (9 * ε ^ 4 / 2) := by
      ring
    rw [hrew]
    exact havg

/-- **Unguarded positive-part form of `Proposition 2`** (Eq. (C4),
`main.tex:841`, `889`): holds unconditionally for all `V ∈ [0, 1]` using `(max (V - 2 / 3) 0)⁴`,
which is convex in `V` for Jensen's inequality in `Theorem 3`. -/
theorem proposition_hard_max {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {P₁ : α₁ → Matrix ι ι ℂ} {P₂ : α₂ → Matrix ι ι ℂ} {P₃ : α₃ → Matrix ι ι ℂ}
    (hP₁ : IsOrthProjFamily P₁) (hP₂ : IsOrthProjFamily P₂) (hP₃ : IsOrthProjFamily P₃)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    9 * (max ((1 / 3 : ℝ) * (((∑ s₁, P₁ s₁) * σ).trace.re + ((∑ s₂, P₂ s₂) * σ).trace.re +
        ((∑ s₃, P₃ s₃) * σ).trace.re) - 2 / 3) 0) ^ 4 /
      (2 * (Fintype.card α₁ : ℝ) * Fintype.card α₂) ≤
      consecutiveSuccess P₁ P₂ P₃ σ := by
  set V := (1 / 3 : ℝ) * (((∑ s₁, P₁ s₁) * σ).trace.re + ((∑ s₂, P₂ s₂) * σ).trace.re +
      ((∑ s₃, P₃ s₃) * σ).trace.re)
  by_cases hV : 2 / 3 ≤ V
  · rw [max_eq_left (sub_nonneg.mpr hV)]
    exact proposition_hard hP₁ hP₂ hP₃ hσ hV
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hV))]
    simpa only [zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_div] using
      consecutiveSuccess_nonneg hP₁ hP₂ hP₃ hσ.posSemidef

end MatrixProjectors

end Papers.arxiv_2112_01386
