module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort,
Mohamed Djemai, Alexander G. Loukianov,
"On the Efficient Implementation of an Implicit Discrete-Time Differentiator",
arXiv:2105.00126 (v1), https://arxiv.org/abs/2105.00126.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Horner
public import PaperLib.NumericalAnalysis.RootFinding.HalleyIteration
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2105_00126.HiddModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HIDD Switching Root, Halley Iteration, and Horner State Updates

Formalization of Section II.A (`conference_041818.tex:206–222`) and Section III
(`conference_041818.tex:227–263, 325–343`) of Carvajal-Rubio, Sánchez-Torres, Defoort,
Djemai, and Loukianov (`arXiv:2105.00126v1`, `conference_041818.tex`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2105_00126.halleyStep`, `Papers.arxiv_2105_00126.hiddPolyDeriv1`,
  `Papers.arxiv_2105_00126.hiddPolyDeriv2`, `Papers.arxiv_2105_00126.hiddAuxPoly`,
  `Papers.arxiv_2105_00126.hiddRootNeg_mem_Icc`, `Papers.arxiv_2105_00126.hiddRootNeg_mem_Ioo`,
  `Papers.arxiv_2105_00126.hiddRootPos_mem_Icc`, `Papers.arxiv_2105_00126.hiddRootPos_mem_Ioo`,
  `Papers.arxiv_2105_00126.halleyInitNeg`, `Papers.arxiv_2105_00126.halleyInitPos`,
  `Papers.arxiv_2105_00126.halleyInitNeg_hidd_mem_Icc`,
  `Papers.arxiv_2105_00126.halleyInitPos_hidd_mem_Icc`,
  `Papers.arxiv_2105_00126.hiddPolyNeg_halley_denom_pos`,
  `Papers.arxiv_2105_00126.hiddPolyPos_halley_denom_pos`,
  `Papers.arxiv_2105_00126.isBigO_cubic_halley_hiddRootNeg`,
  `Papers.arxiv_2105_00126.exists_ball_iterate_tendsto_halley_hiddRootNeg`,
  `Papers.arxiv_2105_00126.isBigO_cubic_halley_hiddRootPos`,
  `Papers.arxiv_2105_00126.exists_ball_iterate_tendsto_halley_hiddRootPos`,
  `Papers.arxiv_2105_00126.halley_not_monotone_on_cauchy_interval`,
  `Papers.arxiv_2105_00126.halleyInitNeg_not_monotone`.
- `Papers.arxiv_2105_00126.hiddPhiSeq`, `Papers.arxiv_2105_00126.hiddBBarStar`,
  `Papers.arxiv_2105_00126.hiddDirectNextStateNeg`,
  `Papers.arxiv_2105_00126.hiddDirectNextStateMid`,
  `Papers.arxiv_2105_00126.hiddDirectNextStatePos`,
  `Papers.arxiv_2105_00126.hiddHornerPolyB`,
  `Papers.arxiv_2105_00126.hiddHornerNextStateNeg`,
  `Papers.arxiv_2105_00126.hiddHornerNextStatePos`,
  `Papers.arxiv_2105_00126.hiddNextState_eq_horner_or_mid`,
  `Papers.arxiv_2105_00126.hiddOrderThreeWitness`,
  `Papers.arxiv_2105_00126.hiddHornerNextStatePosUnparenthesized_ne_direct`,
  `Papers.arxiv_2105_00126.hiddHornerNextStatePosUnparenthesized_orderThree_witness`.

## Source correspondence

- `conference_041818.tex` (`arXiv:2105.00126v1`):
  Section II.A (Halley iteration at `conference_041818.tex:206–222`) and Section III
  (precomputed constants, direct state updates, and Horner state updates at
  `conference_041818.tex:227–263, 325–343`).

## Formalization Notes

Statement discrepancies are documented collegially in `README.md`:
- `conference_041818.tex:215`: Halley's method is not globally monotone on
  `[0, (b_k - a_0)^(1/(n+1))]` (`halley_not_monotone_on_cauchy_interval`) or even from the
  paper's explicit initial guess `r_{0,0} = ((b_k - a_0)/2)^(1/(n+1))`
  (`halleyInitNeg_not_monotone`). Local cubic convergence around the positive root still holds
  (`exists_ball_iterate_tendsto_halley_hiddRootNeg`).
- `conference_041818.tex:338` (Horner state update for `b_k < -a_0`): missing grouping
  parentheses after `-` cause a `2 * hiddBBarStar n τ L lam i n` discrepancy for `i < n`
  (`hiddHornerNextStatePosUnparenthesized_ne_direct`), repaired by `hiddHornerNextStatePos`.
-/

public section
namespace Papers.arxiv_2105_00126
open scoped Matrix
open NumericalAnalysis (halleyEvalStep halleyEvalStep_apply halleyEvalStep_gt_self
  halleyEvalStep_lt_self halleyPolyStep halleyPolyStep_apply halleyPolyStep_eq_halleyStep
  hornerEval hornerEval_eq_sum)

private theorem rpow_pow_succ_div (r : ℝ) (hr : 0 ≤ r) (n l : ℕ) :
    (r ^ (n + 1)) ^ ((l : ℝ) / ((n : ℝ) + 1)) = r ^ l := by
  rcases hr.eq_or_lt with rfl | hpos
  · by_cases hl : l = 0
    · simp [hl]
    · simp [zero_pow hl, Real.zero_rpow (by positivity : ((l : ℝ) / ((n : ℝ) + 1)) ≠ 0)]
  · rw [← Real.rpow_natCast r (n + 1), ← Real.rpow_mul hpos.le, show (((n + 1 : ℕ) : ℝ) *
      ((l : ℝ) / ((n : ℝ) + 1))) = (l : ℝ) by push_cast; field_simp [(by positivity :
      (n : ℝ) + 1 ≠ 0)], Real.rpow_natCast]
private theorem rpow_inv_succ_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show 1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1
    by push_cast; exact div_mul_cancel₀ 1 (by positivity), Real.rpow_one]

/-! ### 1. Halley Step, Polynomial Derivatives, Bounds, and Cubic Convergence -/

section HalleyMethod
/-- Single iteration step of Halley's root-finding method (`conference_041818.tex:209–213`). -/
noncomputable def halleyStep (pVal pDeriv1 pDeriv2 r : ℝ) : ℝ :=
  halleyEvalStep pVal pDeriv1 pDeriv2 r
/-- Definitional unfolding of `halleyStep`. -/
theorem halleyStep_def : halleyStep = fun p d1 d2 r ↦ halleyEvalStep p d1 d2 r := by rfl
/-- Evaluation of `halleyStep`. -/
@[simp] theorem halleyStep_apply (pVal pDeriv1 pDeriv2 r : ℝ) :
    halleyStep pVal pDeriv1 pDeriv2 r =
      r - (2 * pDeriv1 * pVal) / (2 * pDeriv1 ^ 2 - pDeriv2 * pVal) := by
  rw [halleyStep, halleyEvalStep_apply]
/-- Any root `pVal = 0` is a fixed point of `halleyStep`. -/
theorem halleyStep_eq_self_of_root (pDeriv1 pDeriv2 r : ℝ) :
    halleyStep 0 pDeriv1 pDeriv2 r = r := by simp
/-- Strictly increasing step when `pVal < 0`, `0 < pDeriv1`, and positive denominator. -/
theorem halleyStep_gt_self {pVal pDeriv1 pDeriv2 r : ℝ} (hv : pVal < 0) (hd1 : 0 < pDeriv1)
    (hden : 0 < 2 * pDeriv1 ^ 2 - pDeriv2 * pVal) : r < halleyStep pVal pDeriv1 pDeriv2 r :=
  halleyEvalStep_gt_self hv hd1 hden
/-- Strictly decreasing step when `0 < pVal`, `0 < pDeriv1`, and positive denominator. -/
theorem halleyStep_lt_self {pVal pDeriv1 pDeriv2 r : ℝ} (hv : 0 < pVal) (hd1 : 0 < pDeriv1)
    (hden : 0 < 2 * pDeriv1 ^ 2 - pDeriv2 * pVal) : halleyStep pVal pDeriv1 pDeriv2 r < r :=
  halleyEvalStep_lt_self hv hd1 hden

/-- Analytic first derivative of `hiddPolyEval n a c₀` at `r`. -/
noncomputable def hiddPolyDeriv1 (n : ℕ) (a : Fin (n + 1) → ℝ) (r : ℝ) : ℝ :=
  ((n : ℝ) + 1) * r ^ n +
    ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), ((l : ℕ) : ℝ) * a l * r ^ ((l : ℕ) - 1)
/-- Definitional unfolding of `hiddPolyDeriv1`. -/
theorem hiddPolyDeriv1_def (n : ℕ) (a : Fin (n + 1) → ℝ) : hiddPolyDeriv1 n a = fun r ↦
    ((n : ℝ) + 1) * r ^ n + ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
      ((l : ℕ) : ℝ) * a l * r ^ ((l : ℕ) - 1) := by rfl
/-- Evaluation of `hiddPolyDeriv1`. -/
@[simp] theorem hiddPolyDeriv1_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (r : ℝ) :
    hiddPolyDeriv1 n a r = ((n : ℝ) + 1) * r ^ n + ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
      ((l : ℕ) : ℝ) * a l * r ^ ((l : ℕ) - 1) := by rfl

/-- Analytic second derivative of `hiddPolyEval n a c₀` at `r`. -/
noncomputable def hiddPolyDeriv2 (n : ℕ) (a : Fin (n + 1) → ℝ) (r : ℝ) : ℝ :=
  ((n : ℝ) + 1) * (n : ℝ) * r ^ (n - 1) + ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
    ((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) - 1) * a l * r ^ ((l : ℕ) - 2)
/-- Definitional unfolding of `hiddPolyDeriv2`. -/
theorem hiddPolyDeriv2_def (n : ℕ) (a : Fin (n + 1) → ℝ) : hiddPolyDeriv2 n a = fun r ↦
    ((n : ℝ) + 1) * (n : ℝ) * r ^ (n - 1) + ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
      ((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) - 1) * a l * r ^ ((l : ℕ) - 2) := by rfl
/-- Evaluation of `hiddPolyDeriv2`. -/
@[simp] theorem hiddPolyDeriv2_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (r : ℝ) :
    hiddPolyDeriv2 n a r = ((n : ℝ) + 1) * (n : ℝ) * r ^ (n - 1) +
      ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
        ((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) - 1) * a l * r ^ ((l : ℕ) - 2) := by rfl

/-- `hiddPolyEval n a c₀` has exact derivative `hiddPolyDeriv1 n a r` everywhere on `ℝ`. -/
theorem hasDerivAt_hiddPolyEval (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    HasDerivAt (hiddPolyEval n a c₀) (hiddPolyDeriv1 n a r) r := by
  let s := Finset.univ.erase (0 : Fin (n + 1))
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ l ∈ s, a l * x ^ (l : ℕ))
      (∑ l ∈ s, ((l : ℕ) : ℝ) * a l * r ^ ((l : ℕ) - 1)) r := by
    convert HasDerivAt.fun_sum fun (l : Fin (n + 1)) _ ↦
      (hasDerivAt_pow (l : ℕ) r).const_mul (a l) using 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hiddPolyEval_def]
  simpa [s, hiddPolyDeriv1_apply, Nat.cast_add, Nat.cast_one, add_zero] using
    ((hasDerivAt_pow (n + 1) r).fun_add hsum).fun_add (hasDerivAt_const r c₀)
/-- `hiddPolyDeriv1 n a` has exact derivative `hiddPolyDeriv2 n a r` everywhere on `ℝ`. -/
theorem hasDerivAt_hiddPolyDeriv1 (n : ℕ) (a : Fin (n + 1) → ℝ) (r : ℝ) :
    HasDerivAt (hiddPolyDeriv1 n a) (hiddPolyDeriv2 n a r) r := by
  let s := Finset.univ.erase (0 : Fin (n + 1))
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ l ∈ s, ((l : ℕ) : ℝ) * a l * x ^ ((l : ℕ) - 1))
      (∑ l ∈ s, ((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) - 1) * a l * r ^ ((l : ℕ) - 2)) r := by
    convert HasDerivAt.fun_sum fun (l : Fin (n + 1)) _ ↦
      (hasDerivAt_pow ((l : ℕ) - 1) r).const_mul (((l : ℕ) : ℝ) * a l) using 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Nat.cast_sub (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hl))),
      Nat.cast_one, show (l : ℕ) - 1 - 1 = (l : ℕ) - 2 by omega]; ring
  rw [hiddPolyDeriv1_def, hiddPolyDeriv2_apply]
  simpa [s, mul_assoc] using ((hasDerivAt_pow n r).const_mul ((n : ℝ) + 1)).fun_add hsum
/-- Strict positivity of `hiddPolyDeriv1 n a r` for `r > 0` when `∀ l ≠ 0, 0 ≤ a l`. -/
theorem hiddPolyDeriv1_pos {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) {r : ℝ} (hr : 0 < r) :
    0 < hiddPolyDeriv1 n a r := by
  rw [hiddPolyDeriv1_apply]
  exact add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun l hl ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (ha l (Finset.ne_of_mem_erase hl))) (pow_nonneg hr.le _))
/-- Nonnegativity of `hiddPolyDeriv2 n a r` for `0 ≤ r` when `∀ l ≠ 0, 0 ≤ a l`. -/
theorem hiddPolyDeriv2_nonneg {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ hiddPolyDeriv2 n a r := by
  rw [hiddPolyDeriv2_apply]; refine add_nonneg (by positivity) (Finset.sum_nonneg fun l hl ↦ ?_)
  have hl1 : (1 : ℝ) ≤ (l : ℕ) := by exact_mod_cast
    (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hl)))
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hl1))
    (ha l (Finset.ne_of_mem_erase hl))) (pow_nonneg hr _)

/-- Canonical `Polynomial ℝ` representation of `hiddPolyEval n a c₀`. -/
noncomputable def hiddAuxPoly (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ (n + 1) + (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
    Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)) + Polynomial.C c₀
/-- Definitional unfolding of `hiddAuxPoly`. -/
theorem hiddAuxPoly_def (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ : ℝ) : hiddAuxPoly n a c₀ =
    Polynomial.X ^ (n + 1) + (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
      Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)) + Polynomial.C c₀ := by rfl
/-- Evaluation of `hiddAuxPoly` agrees everywhere with `hiddPolyEval`. -/
@[simp] theorem hiddAuxPoly_eval (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    (hiddAuxPoly n a c₀).eval r = hiddPolyEval n a c₀ r := by
  rw [hiddAuxPoly_def, hiddPolyEval_apply, ← Polynomial.coe_evalRingHom, map_add, map_add,
    map_sum]; simp
/-- Evaluation of `(hiddAuxPoly n a c₀).derivative` agrees with `hiddPolyDeriv1`. -/
@[simp] theorem hiddAuxPoly_eval_derivative (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    (hiddAuxPoly n a c₀).derivative.eval r = hiddPolyDeriv1 n a r := by
  rw [← Polynomial.deriv, show (fun x : ℝ ↦ (hiddAuxPoly n a c₀).eval x) = hiddPolyEval n a c₀
    from funext (hiddAuxPoly_eval n a c₀)]; exact (hasDerivAt_hiddPolyEval n a c₀ r).deriv
/-- Evaluation of `(hiddAuxPoly n a c₀).derivative.derivative` agrees with `hiddPolyDeriv2`. -/
@[simp] theorem hiddAuxPoly_eval_derivative2 (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    (hiddAuxPoly n a c₀).derivative.derivative.eval r = hiddPolyDeriv2 n a r := by
  rw [← Polynomial.deriv, show (fun x : ℝ ↦ (hiddAuxPoly n a c₀).derivative.eval x) =
    hiddPolyDeriv1 n a from funext (hiddAuxPoly_eval_derivative n a c₀)]
  exact (hasDerivAt_hiddPolyDeriv1 n a r).deriv

/-- Agreement between `halleyStep` on `hiddPolyEval` and `NumericalAnalysis.halleyPolyStep`. -/
theorem halleyStep_hiddPolyEval_eq_halleyPolyStep (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    halleyStep (hiddPolyEval n a c₀ r) (hiddPolyDeriv1 n a r) (hiddPolyDeriv2 n a r) r =
      halleyPolyStep (hiddAuxPoly n a c₀) r := by
  rw [halleyStep_apply, halleyPolyStep_apply, hiddAuxPoly_eval,
    hiddAuxPoly_eval_derivative, hiddAuxPoly_eval_derivative2]
/-- Agreement between `halleyStep` on `hiddPolyEval` and `NumericalAnalysis.halleyStep`. -/
theorem halleyStep_hiddPolyEval_eq_halleyStep (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    halleyStep (hiddPolyEval n a c₀ r) (hiddPolyDeriv1 n a r) (hiddPolyDeriv2 n a r) r =
      NumericalAnalysis.halleyStep (hiddPolyEval n a c₀) r := by
  rw [halleyStep_hiddPolyEval_eq_halleyPolyStep, halleyPolyStep_eq_halleyStep,
    funext (hiddAuxPoly_eval n a c₀)]
/-- Agreement between `halleyStep` on `hiddPolyNeg` and `NumericalAnalysis.halleyStep`. -/
theorem halleyStep_hiddPolyNeg_eq_halleyStep (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    halleyStep (hiddPolyNeg n a b r) (hiddPolyDeriv1 n a r) (hiddPolyDeriv2 n a r) r =
      NumericalAnalysis.halleyStep (hiddPolyNeg n a b) r :=
  (funext (hiddPolyNeg_eq_hiddPolyEval n a b)) ▸
    halleyStep_hiddPolyEval_eq_halleyStep n a (-b + a 0) r
/-- Agreement between `halleyStep` on `hiddPolyPos` and `NumericalAnalysis.halleyStep`. -/
theorem halleyStep_hiddPolyPos_eq_halleyStep (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    halleyStep (hiddPolyPos n a b r) (hiddPolyDeriv1 n a r) (hiddPolyDeriv2 n a r) r =
      NumericalAnalysis.halleyStep (hiddPolyPos n a b) r :=
  (funext (hiddPolyPos_eq_hiddPolyEval n a b)) ▸
    halleyStep_hiddPolyEval_eq_halleyStep n a (b + a 0) r

private theorem hiddPolyEval_bound_nonneg {n : ℕ} {a : Fin (n + 1) → ℝ} {c₀ : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hc₀ : c₀ < 0) :
    0 ≤ hiddPolyEval n a c₀ ((-c₀) ^ (1 / ((n : ℝ) + 1))) := by
  have hpos := neg_pos.mpr hc₀
  rw [hiddPolyEval_apply, rpow_inv_succ_pow hpos.le n, add_right_comm, neg_add_cancel, zero_add]
  exact Finset.sum_nonneg fun l hl ↦
    mul_nonneg (ha l (Finset.ne_of_mem_erase hl)) (pow_nonneg (Real.rpow_nonneg hpos.le _) _)
private theorem hiddPolyEval_bound_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {c₀ : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hc₀ : c₀ < 0) :
    0 < hiddPolyEval n a c₀ ((-c₀) ^ (1 / ((n : ℝ) + 1))) := by
  have hpos := neg_pos.mpr hc₀; have hR := Real.rpow_pos_of_pos hpos (1 / ((n : ℝ) + 1))
  have hm : (⟨1, by omega⟩ : Fin (n + 1)) ∈ Finset.univ.erase 0 := by simp [Fin.ext_iff]
  rw [hiddPolyEval_apply, rpow_inv_succ_pow hpos.le n, add_right_comm, neg_add_cancel, zero_add]
  exact lt_of_lt_of_le (mul_pos (ha _ (Finset.ne_of_mem_erase hm)) (pow_pos hR 1))
    (Finset.single_le_sum (f := fun (l : Fin (n + 1)) ↦
      a l * ((-c₀) ^ (1 / ((n : ℝ) + 1))) ^ (l : ℕ))
      (fun l hl ↦ mul_nonneg (ha l (Finset.ne_of_mem_erase hl)).le (pow_nonneg hR.le _)) hm)
private theorem hiddRoot_mem_Icc_of_bound {n : ℕ} {a : Fin (n + 1) → ℝ} {c₀ r₀ R : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hr₀ : 0 < r₀) (hroot : hiddPolyEval n a c₀ r₀ = 0)
    (hR : 0 ≤ R) (hb : 0 ≤ hiddPolyEval n a c₀ R) : r₀ ∈ Set.Icc 0 R :=
  ⟨hr₀.le, by by_contra h; push Not at h; linarith [strictMonoOn_hiddPolyEval ha c₀ hR hr₀.le h]⟩
private theorem hiddRoot_mem_Ioo_of_bound {n : ℕ} {a : Fin (n + 1) → ℝ} {c₀ r₀ R : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hr₀ : 0 < r₀) (hroot : hiddPolyEval n a c₀ r₀ = 0)
    (hR : 0 ≤ R) (hb : 0 < hiddPolyEval n a c₀ R) : r₀ ∈ Set.Ioo 0 R :=
  ⟨hr₀, by
    by_contra h; push Not at h
    linarith [(strictMonoOn_hiddPolyEval ha c₀).monotoneOn hR hr₀.le h]⟩
/-- Nonnegativity of `hiddPolyNeg n a b` at `(b - a 0) ^ (1 / (n + 1))`. -/
theorem hiddPolyNeg_bound_nonneg {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) :
    0 ≤ hiddPolyNeg n a b ((b - a 0) ^ (1 / ((n : ℝ) + 1))) := by
  simpa [hiddPolyNeg_eq_hiddPolyEval, neg_add_rev, sub_eq_add_neg, add_comm] using
    hiddPolyEval_bound_nonneg ha (by linarith : -b + a 0 < 0)
/-- Strict positivity of `hiddPolyNeg n a b` at `(b - a 0) ^ (1 / (n + 1))`. -/
theorem hiddPolyNeg_bound_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hb : a 0 < b) :
    0 < hiddPolyNeg n a b ((b - a 0) ^ (1 / ((n : ℝ) + 1))) := by
  simpa [hiddPolyNeg_eq_hiddPolyEval, neg_add_rev, sub_eq_add_neg, add_comm] using
    hiddPolyEval_bound_pos hn ha (by linarith : -b + a 0 < 0)
/-- Cauchy root inclusion `hiddRootNeg n a b ∈ [0, (b - a 0) ^ (1 / (n + 1))]`. -/
theorem hiddRootNeg_mem_Icc {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) :
    hiddRootNeg n a b ∈ Set.Icc 0 ((b - a 0) ^ (1 / ((n : ℝ) + 1))) :=
  hiddRoot_mem_Icc_of_bound ha (hiddRootNeg_pos ha hb) ((hiddPolyNeg_eq_hiddPolyEval n a b
    _).symm.trans (hiddPolyNeg_hiddRootNeg ha hb)) (Real.rpow_nonneg (sub_pos.mpr hb).le _)
    (le_of_le_of_eq (hiddPolyNeg_bound_nonneg ha hb) (hiddPolyNeg_eq_hiddPolyEval n a b _))
/-- Strict Cauchy root inclusion `hiddRootNeg n a b ∈ (0, (b - a 0) ^ (1 / (n + 1)))`. -/
theorem hiddRootNeg_mem_Ioo {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hb : a 0 < b) :
    hiddRootNeg n a b ∈ Set.Ioo 0 ((b - a 0) ^ (1 / ((n : ℝ) + 1))) :=
  have ha0 : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l hl ↦ (ha l hl).le
  hiddRoot_mem_Ioo_of_bound ha0 (hiddRootNeg_pos ha0 hb) ((hiddPolyNeg_eq_hiddPolyEval n a b
    _).symm.trans (hiddPolyNeg_hiddRootNeg ha0 hb)) (Real.rpow_nonneg (sub_pos.mpr hb).le _)
    (lt_of_lt_of_eq (hiddPolyNeg_bound_pos hn ha hb) (hiddPolyNeg_eq_hiddPolyEval n a b _))
/-- Nonnegativity of `hiddPolyPos n a b` at `(-b - a 0) ^ (1 / (n + 1))`. -/
theorem hiddPolyPos_bound_nonneg {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) :
    0 ≤ hiddPolyPos n a b ((-b - a 0) ^ (1 / ((n : ℝ) + 1))) := by
  simpa [hiddPolyPos_eq_hiddPolyEval, neg_add_rev, sub_eq_add_neg, add_comm] using
    hiddPolyEval_bound_nonneg ha (by linarith : b + a 0 < 0)
/-- Strict positivity of `hiddPolyPos n a b` at `(-b - a 0) ^ (1 / (n + 1))`. -/
theorem hiddPolyPos_bound_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hb : b < -a 0) :
    0 < hiddPolyPos n a b ((-b - a 0) ^ (1 / ((n : ℝ) + 1))) := by
  simpa [hiddPolyPos_eq_hiddPolyEval, neg_add_rev, sub_eq_add_neg, add_comm] using
    hiddPolyEval_bound_pos hn ha (by linarith : b + a 0 < 0)
/-- Cauchy root inclusion `hiddRootPos n a b ∈ [0, (-b - a 0) ^ (1 / (n + 1))]`. -/
theorem hiddRootPos_mem_Icc {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) :
    hiddRootPos n a b ∈ Set.Icc 0 ((-b - a 0) ^ (1 / ((n : ℝ) + 1))) :=
  hiddRoot_mem_Icc_of_bound ha (hiddRootPos_pos ha hb) ((hiddPolyPos_eq_hiddPolyEval n a b
    _).symm.trans (hiddPolyPos_hiddRootPos ha hb))
    (Real.rpow_nonneg (sub_pos.mpr (lt_neg.mp hb)).le _)
    (le_of_le_of_eq (hiddPolyPos_bound_nonneg ha hb) (hiddPolyPos_eq_hiddPolyEval n a b _))
/-- Strict Cauchy root inclusion `hiddRootPos n a b ∈ (0, (-b - a 0) ^ (1 / (n + 1)))`. -/
theorem hiddRootPos_mem_Ioo {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hb : b < -a 0) :
    hiddRootPos n a b ∈ Set.Ioo 0 ((-b - a 0) ^ (1 / ((n : ℝ) + 1))) :=
  have ha0 : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l hl ↦ (ha l hl).le
  hiddRoot_mem_Ioo_of_bound ha0 (hiddRootPos_pos ha0 hb) ((hiddPolyPos_eq_hiddPolyEval n a b
    _).symm.trans (hiddPolyPos_hiddRootPos ha0 hb))
    (Real.rpow_nonneg (sub_pos.mpr (lt_neg.mp hb)).le _)
    (lt_of_lt_of_eq (hiddPolyPos_bound_pos hn ha hb) (hiddPolyPos_eq_hiddPolyEval n a b _))

/-- Initial guess `((b - a₀) / 2) ^ (1 / (n + 1))` for Halley's method when `a₀ < b`. -/
noncomputable def halleyInitNeg (n : ℕ) (a₀ b : ℝ) : ℝ := ((b - a₀) / 2) ^ (1 / ((n : ℝ) + 1))
/-- Definitional unfolding of `halleyInitNeg`. -/
theorem halleyInitNeg_def (n : ℕ) (a₀ : ℝ) : halleyInitNeg n a₀ =
    fun b ↦ ((b - a₀) / 2) ^ (1 / ((n : ℝ) + 1)) := by rfl
/-- Evaluation of `halleyInitNeg`. -/
@[simp] theorem halleyInitNeg_apply (n : ℕ) (a₀ b : ℝ) : halleyInitNeg n a₀ b =
    ((b - a₀) / 2) ^ (1 / ((n : ℝ) + 1)) := by rfl
/-- Strict open-interval inclusion for `halleyInitNeg`. -/
theorem halleyInitNeg_mem_Ioo {n : ℕ} {a₀ b : ℝ} (hb : a₀ < b) :
    halleyInitNeg n a₀ b ∈ Set.Ioo 0 ((b - a₀) ^ (1 / ((n : ℝ) + 1))) :=
  ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_lt_rpow (by linarith) (by linarith) (by positivity)⟩
/-- Initial guess `((-b - a₀) / 2) ^ (1 / (n + 1))` for Halley's method when `b < -a₀`. -/
noncomputable def halleyInitPos (n : ℕ) (a₀ b : ℝ) : ℝ := ((-b - a₀) / 2) ^ (1 / ((n : ℝ) + 1))
/-- Definitional unfolding of `halleyInitPos`. -/
theorem halleyInitPos_def (n : ℕ) (a₀ : ℝ) : halleyInitPos n a₀ =
    fun b ↦ ((-b - a₀) / 2) ^ (1 / ((n : ℝ) + 1)) := by rfl
/-- Evaluation of `halleyInitPos`. -/
@[simp] theorem halleyInitPos_apply (n : ℕ) (a₀ b : ℝ) : halleyInitPos n a₀ b =
    ((-b - a₀) / 2) ^ (1 / ((n : ℝ) + 1)) := by rfl
/-- Strict open-interval inclusion for `halleyInitPos`. -/
theorem halleyInitPos_mem_Ioo {n : ℕ} {a₀ b : ℝ} (hb : b < -a₀) :
    halleyInitPos n a₀ b ∈ Set.Ioo 0 ((-b - a₀) ^ (1 / ((n : ℝ) + 1))) :=
  ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_lt_rpow (by linarith) (by linarith) (by positivity)⟩

/-- Grounded HIDD strict root inclusion on the negative branch (`b > a₀`). -/
theorem hiddRootNeg_hidd_mem_Ioo {n : ℕ} {τ L : ℝ} (σ₀ : ℝ) {lam z : Fin (n + 1) → ℝ}
    (hn : 1 ≤ n) (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l)
    (hb : hiddCoeffA n τ L lam 0 < hiddCoeffB n τ σ₀ z) :
    hiddRootNeg n (hiddCoeffA n τ L lam) (hiddCoeffB n τ σ₀ z) ∈
      Set.Ioo 0 ((hiddCoeffB n τ σ₀ z - hiddCoeffA n τ L lam 0) ^ (1 / ((n : ℝ) + 1))) :=
  hiddRootNeg_mem_Ioo hn (fun l _ ↦ hiddCoeffA_pos hτ hL hlam l) hb
/-- Grounded HIDD initial guess inclusion on the negative branch (`b > a₀`). -/
theorem halleyInitNeg_hidd_mem_Ioo {n : ℕ} {τ L : ℝ} (σ₀ : ℝ) {lam z : Fin (n + 1) → ℝ}
    (hb : hiddCoeffA n τ L lam 0 < hiddCoeffB n τ σ₀ z) :
    halleyInitNeg n (hiddCoeffA n τ L lam 0) (hiddCoeffB n τ σ₀ z) ∈
      Set.Ioo 0 ((hiddCoeffB n τ σ₀ z - hiddCoeffA n τ L lam 0) ^ (1 / ((n : ℝ) + 1))) :=
  halleyInitNeg_mem_Ioo hb
/-- Grounded HIDD strict root inclusion on the positive branch (`b < -a₀`). -/
theorem hiddRootPos_hidd_mem_Ioo {n : ℕ} {τ L : ℝ} (σ₀ : ℝ) {lam z : Fin (n + 1) → ℝ}
    (hn : 1 ≤ n) (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l)
    (hb : hiddCoeffB n τ σ₀ z < -hiddCoeffA n τ L lam 0) :
    hiddRootPos n (hiddCoeffA n τ L lam) (hiddCoeffB n τ σ₀ z) ∈
      Set.Ioo 0 ((-hiddCoeffB n τ σ₀ z - hiddCoeffA n τ L lam 0) ^ (1 / ((n : ℝ) + 1))) :=
  hiddRootPos_mem_Ioo hn (fun l _ ↦ hiddCoeffA_pos hτ hL hlam l) hb
/-- Grounded HIDD initial guess inclusion on the positive branch (`b < -a₀`). -/
theorem halleyInitPos_hidd_mem_Ioo {n : ℕ} {τ L : ℝ} (σ₀ : ℝ) {lam z : Fin (n + 1) → ℝ}
    (hb : hiddCoeffB n τ σ₀ z < -hiddCoeffA n τ L lam 0) :
    halleyInitPos n (hiddCoeffA n τ L lam 0) (hiddCoeffB n τ σ₀ z) ∈
      Set.Ioo 0 ((-hiddCoeffB n τ σ₀ z - hiddCoeffA n τ L lam 0) ^ (1 / ((n : ℝ) + 1))) :=
  halleyInitPos_mem_Ioo hb
/-- Grounded HIDD closed-interval initial guess inclusion on the negative branch (`b > a₀`). -/
theorem halleyInitNeg_hidd_mem_Icc {n : ℕ} {τ L : ℝ} (σ₀ : ℝ) {lam z : Fin (n + 1) → ℝ}
    (hb : hiddCoeffA n τ L lam 0 < hiddCoeffB n τ σ₀ z) :
    halleyInitNeg n (hiddCoeffA n τ L lam 0) (hiddCoeffB n τ σ₀ z) ∈
      Set.Icc 0 ((hiddCoeffB n τ σ₀ z - hiddCoeffA n τ L lam 0) ^ (1 / ((n : ℝ) + 1))) :=
  Set.Ioo_subset_Icc_self (halleyInitNeg_hidd_mem_Ioo σ₀ hb)
/-- Grounded HIDD closed-interval initial guess inclusion on the positive branch (`b < -a₀`). -/
theorem halleyInitPos_hidd_mem_Icc {n : ℕ} {τ L : ℝ} (σ₀ : ℝ) {lam z : Fin (n + 1) → ℝ}
    (hb : hiddCoeffB n τ σ₀ z < -hiddCoeffA n τ L lam 0) :
    halleyInitPos n (hiddCoeffA n τ L lam 0) (hiddCoeffB n τ σ₀ z) ∈
      Set.Icc 0 ((-hiddCoeffB n τ σ₀ z - hiddCoeffA n τ L lam 0) ^ (1 / ((n : ℝ) + 1))) :=
  Set.Ioo_subset_Icc_self (halleyInitPos_hidd_mem_Ioo σ₀ hb)

/-- Positivity of the Halley denominator on `[0, r₀]` for `hiddPolyEval n a c₀`. -/
theorem hiddPolyEval_halley_denom_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {c₀ r₀ : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hr₀ : 0 ≤ r₀)
    (hroot : hiddPolyEval n a c₀ r₀ = 0) {r : ℝ} (hr : r ∈ Set.Icc 0 r₀) :
    0 < 2 * (hiddPolyDeriv1 n a r) ^ 2 - hiddPolyDeriv2 n a r * hiddPolyEval n a c₀ r := by
  have ha0 : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l hl ↦ (ha l hl).le
  have hm1 : (⟨1, by omega⟩ : Fin (n + 1)) ∈ Finset.univ.erase 0 := by simp [Fin.ext_iff]
  have hle := Finset.single_le_sum (s := Finset.univ.erase (0 : Fin (n + 1)))
    (f := fun (l : Fin (n + 1)) ↦ ((l : ℕ) : ℝ) * a l * r ^ ((l : ℕ) - 1))
    (fun l hl ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (ha0 l (Finset.ne_of_mem_erase hl))) (pow_nonneg hr.1 _)) hm1
  have hd1 : 0 < hiddPolyDeriv1 n a r := by
    simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hle
    rw [hiddPolyDeriv1_apply]; linarith [ha _ (Finset.ne_of_mem_erase hm1),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (pow_nonneg hr.1 n)]
  have hle0 : hiddPolyEval n a c₀ r ≤ 0 :=
    hroot ▸ (strictMonoOn_hiddPolyEval ha0 c₀).monotoneOn hr.1 hr₀ hr.2
  have := mul_nonpos_of_nonneg_of_nonpos (hiddPolyDeriv2_nonneg ha0 hr.1) hle0
  linarith [show 0 < 2 * (hiddPolyDeriv1 n a r) ^ 2 by positivity]
/-- Positivity of the Halley denominator on `[0, hiddRootNeg n a b]` for `hiddPolyNeg n a b`. -/
theorem hiddPolyNeg_halley_denom_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hb : a 0 < b)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (hiddRootNeg n a b)) :
    0 < 2 * (hiddPolyDeriv1 n a r) ^ 2 - hiddPolyDeriv2 n a r * hiddPolyNeg n a b r :=
  have ha0 : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l hl ↦ (ha l hl).le
  (hiddPolyNeg_eq_hiddPolyEval n a b r).symm ▸ hiddPolyEval_halley_denom_pos hn ha
    (hiddRootNeg_pos ha0 hb).le ((hiddPolyNeg_eq_hiddPolyEval n a b _).symm.trans
      (hiddPolyNeg_hiddRootNeg ha0 hb)) hr
/-- Positivity of the Halley denominator on `[0, hiddRootPos n a b]` for `hiddPolyPos n a b`. -/
theorem hiddPolyPos_halley_denom_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hn : 1 ≤ n) (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 < a l) (hb : b < -a 0)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (hiddRootPos n a b)) :
    0 < 2 * (hiddPolyDeriv1 n a r) ^ 2 - hiddPolyDeriv2 n a r * hiddPolyPos n a b r :=
  have ha0 : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l hl ↦ (ha l hl).le
  (hiddPolyPos_eq_hiddPolyEval n a b r).symm ▸ hiddPolyEval_halley_denom_pos hn ha
    (hiddRootPos_pos ha0 hb).le ((hiddPolyPos_eq_hiddPolyEval n a b _).symm.trans
      (hiddPolyPos_hiddRootPos ha0 hb)) hr

private theorem contDiffAt_hiddPolyEval (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    ContDiffAt ℝ 3 (hiddPolyEval n a c₀) r := by
  rw [hiddPolyEval_def]; fun_prop

/-- Local cubic error estimate for Halley's method on `hiddPolyNeg n a b`. -/
theorem isBigO_cubic_halley_hiddRootNeg {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) :
    (fun r ↦ NumericalAnalysis.halleyStep (hiddPolyNeg n a b) r - hiddRootNeg n a b)
      =O[nhds (hiddRootNeg n a b)] (fun r ↦ (r - hiddRootNeg n a b) ^ 3) := by
  have hfn : hiddPolyNeg n a b = hiddPolyEval n a (-b + a 0) :=
    funext (hiddPolyNeg_eq_hiddPolyEval n a b)
  refine NumericalAnalysis.halleyStep_isBigO_cubic
    (hfn ▸ contDiffAt_hiddPolyEval n a (-b + a 0) (hiddRootNeg n a b))
    (hiddPolyNeg_hiddRootNeg ha hb) ?_
  rw [hfn, (hasDerivAt_hiddPolyEval n a (-b + a 0) (hiddRootNeg n a b)).deriv]
  exact (hiddPolyDeriv1_pos ha (hiddRootNeg_pos ha hb)).ne'

/-- Local cubic convergence ball for Halley's method on `hiddPolyNeg n a b`. -/
theorem exists_ball_iterate_tendsto_halley_hiddRootNeg {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ r₀, ‖r₀ - hiddRootNeg n a b‖ < δ →
      (∀ k, ‖(NumericalAnalysis.halleyStep (hiddPolyNeg n a b))^[k] r₀ - hiddRootNeg n a b‖ < δ) ∧
      (∀ k, ‖(NumericalAnalysis.halleyStep (hiddPolyNeg n a b))^[k + 1] r₀ - hiddRootNeg n a b‖ ≤
        C * ‖(NumericalAnalysis.halleyStep (hiddPolyNeg n a b))^[k] r₀ - hiddRootNeg n a b‖ ^ 3) ∧
      Filter.Tendsto (fun k ↦ (NumericalAnalysis.halleyStep (hiddPolyNeg n a b))^[k] r₀)
        Filter.atTop (nhds (hiddRootNeg n a b)) := by
  have hfn : hiddPolyNeg n a b = hiddPolyEval n a (-b + a 0) :=
    funext (hiddPolyNeg_eq_hiddPolyEval n a b)
  refine NumericalAnalysis.exists_ball_iterate_tendsto_halleyStep
    (hfn ▸ contDiffAt_hiddPolyEval n a (-b + a 0) (hiddRootNeg n a b))
    (hiddPolyNeg_hiddRootNeg ha hb) ?_
  rw [hfn, (hasDerivAt_hiddPolyEval n a (-b + a 0) (hiddRootNeg n a b)).deriv]
  exact (hiddPolyDeriv1_pos ha (hiddRootNeg_pos ha hb)).ne'

/-- Local cubic error estimate for Halley's method on `hiddPolyPos n a b`. -/
theorem isBigO_cubic_halley_hiddRootPos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) :
    (fun r ↦ NumericalAnalysis.halleyStep (hiddPolyPos n a b) r - hiddRootPos n a b)
      =O[nhds (hiddRootPos n a b)] (fun r ↦ (r - hiddRootPos n a b) ^ 3) := by
  have hfn : hiddPolyPos n a b = hiddPolyEval n a (b + a 0) :=
    funext (hiddPolyPos_eq_hiddPolyEval n a b)
  refine NumericalAnalysis.halleyStep_isBigO_cubic
    (hfn ▸ contDiffAt_hiddPolyEval n a (b + a 0) (hiddRootPos n a b))
    (hiddPolyPos_hiddRootPos ha hb) ?_
  rw [hfn, (hasDerivAt_hiddPolyEval n a (b + a 0) (hiddRootPos n a b)).deriv]
  exact (hiddPolyDeriv1_pos ha (hiddRootPos_pos ha hb)).ne'

/-- Local cubic convergence ball for Halley's method on `hiddPolyPos n a b`. -/
theorem exists_ball_iterate_tendsto_halley_hiddRootPos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ r₀, ‖r₀ - hiddRootPos n a b‖ < δ →
      (∀ k, ‖(NumericalAnalysis.halleyStep (hiddPolyPos n a b))^[k] r₀ - hiddRootPos n a b‖ < δ) ∧
      (∀ k, ‖(NumericalAnalysis.halleyStep (hiddPolyPos n a b))^[k + 1] r₀ - hiddRootPos n a b‖ ≤
        C * ‖(NumericalAnalysis.halleyStep (hiddPolyPos n a b))^[k] r₀ - hiddRootPos n a b‖ ^ 3) ∧
      Filter.Tendsto (fun k ↦ (NumericalAnalysis.halleyStep (hiddPolyPos n a b))^[k] r₀)
        Filter.atTop (nhds (hiddRootPos n a b)) := by
  have hfn : hiddPolyPos n a b = hiddPolyEval n a (b + a 0) :=
    funext (hiddPolyPos_eq_hiddPolyEval n a b)
  refine NumericalAnalysis.exists_ball_iterate_tendsto_halleyStep
    (hfn ▸ contDiffAt_hiddPolyEval n a (b + a 0) (hiddRootPos n a b))
    (hiddPolyPos_hiddRootPos ha hb) ?_
  rw [hfn, (hasDerivAt_hiddPolyEval n a (b + a 0) (hiddRootPos n a b)).deriv]
  exact (hiddPolyDeriv1_pos ha (hiddRootPos_pos ha hb)).ne'
end HalleyMethod

/-! ### 2. Formalization Notes: Non-Monotonicity of Halley's Method (`conference_041818.tex:215`) -/

section HalleyNonMonotoneNotes
private theorem ce_ab_eval : (hiddCoeffA 2 1 1 ![1, 10, 1] 0 = 1 / 6 ∧
    hiddCoeffA 2 1 1 ![1, 10, 1] 1 = 5 ∧ hiddCoeffA 2 1 1 ![1, 10, 1] 2 = 1) ∧
    hiddCoeffB 2 1 0 ![0, -2, 0] = 2 := by
  refine ⟨⟨by simp; norm_num, by simp; norm_num, by simp⟩, by rw [hiddCoeffB_apply,
    Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_three]; norm_num⟩
private theorem ce_poly_eval (r : ℝ) :
    hiddPolyNeg 2 (hiddCoeffA 2 1 1 ![1, 10, 1]) (hiddCoeffB 2 1 0 ![0, -2, 0]) r =
      r ^ 3 + r ^ 2 + 5 * r - 11 / 6 := by
  obtain ⟨⟨ha0, ha1, ha2⟩, hb⟩ := ce_ab_eval
  rw [hiddPolyNeg_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; rw [ha0, ha1, ha2, hb]; ring
private theorem ce_halley_eq (r : ℝ) : NumericalAnalysis.halleyStep
    (hiddPolyNeg 2 (hiddCoeffA 2 1 1 ![1, 10, 1]) (hiddCoeffB 2 1 0 ![0, -2, 0])) r =
    halleyEvalStep (r ^ 3 + r ^ 2 + 5 * r - 11 / 6) (3 * r ^ 2 + 2 * r + 5) (6 * r + 2) r := by
  have hd1 : hiddPolyDeriv1 2 (hiddCoeffA 2 1 1 ![1, 10, 1]) r = 3 * r ^ 2 + 2 * r + 5 := by
    rw [hiddPolyDeriv1_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 0),
      Fin.sum_univ_three]; simp; norm_num; ring
  have hd2 : hiddPolyDeriv2 2 (hiddCoeffA 2 1 1 ![1, 10, 1]) r = 6 * r + 2 := by
    rw [hiddPolyDeriv2_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 0),
      Fin.sum_univ_three]; simp; norm_num
  rw [← halleyStep_hiddPolyNeg_eq_halleyStep, halleyStep, ce_poly_eval, hd1, hd2]
private theorem ce_root_cmp {r : ℝ} (hr : 0 ≤ r) :
    let a := hiddCoeffA 2 1 1 ![1, 10, 1]; let b := hiddCoeffB 2 1 0 ![0, -2, 0]
    (r ^ 3 + r ^ 2 + 5 * r - 11 / 6 < 0 → r < hiddRootNeg 2 a b) ∧
    (0 < r ^ 3 + r ^ 2 + 5 * r - 11 / 6 → hiddRootNeg 2 a b < r) := by
  intro a b; have ha0 : ∀ l : Fin 3, l ≠ 0 → 0 ≤ a l := fun l _ ↦
    hiddCoeffA_nonneg zero_le_one zero_le_one (fun j ↦ by fin_cases j <;> norm_num) l
  have hb : a 0 < b := by dsimp [a, b]; rw [ce_ab_eval.1.1, ce_ab_eval.2]; norm_num
  have hroot := (hiddPolyNeg_eq_hiddPolyEval 2 a b _).symm.trans (hiddPolyNeg_hiddRootNeg ha0 hb)
  have hp := (hiddPolyNeg_eq_hiddPolyEval 2 a b r).symm.trans (ce_poly_eval r)
  have hm := (strictMonoOn_hiddPolyEval ha0 (-b + a 0)).monotoneOn
  exact ⟨fun _ ↦ by by_contra h; push Not at h; linarith [hm (hiddRootNeg_pos ha0 hb).le hr h],
    fun _ ↦ by by_contra h; push Not at h; linarith [hm hr (hiddRootNeg_pos ha0 hb).le h]⟩
private theorem ce_not_mono_anti {H : ℝ → ℝ} {x : ℝ}
    (h : (x < H x ∧ H (H x) < H x) ∨ (H x < x ∧ H x < H (H x))) :
    ¬ Monotone (fun k ↦ H^[k] x) ∧ ¬ Antitone (fun k ↦ H^[k] x) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩ <;>
    [have := hm (by omega : 1 ≤ 2); have := ha (by omega : 0 ≤ 1);
     have := hm (by omega : 0 ≤ 1); have := ha (by omega : 1 ≤ 2)] <;> (simp at this; linarith)
/-- Explicit counterexample to the claimed monotonicity of Halley's method on
`[0, (b_k - a_0)^{1/(n+1)}]` (`conference_041818.tex:215`). -/
theorem halley_not_monotone_on_cauchy_interval :
    let τ : ℝ := 1; let L : ℝ := 1; let lam : Fin 3 → ℝ := ![1, 10, 1]
    let σ₀ : ℝ := 0; let z : Fin 3 → ℝ := ![0, -2, 0]
    let a := hiddCoeffA 2 τ L lam; let b := hiddCoeffB 2 τ σ₀ z
    let R := (b - a 0) ^ (1 / ((2 : ℝ) + 1))
    let H := NumericalAnalysis.halleyStep (hiddPolyNeg 2 a b)
    (0 < τ ∧ 0 < L ∧ (∀ l, 0 < lam l) ∧ a 0 < b) ∧
    (0 ∈ Set.Icc 0 R ∧ H 0 = 55 / 161 ∧ hiddRootNeg 2 a b < H 0 ∧ H (H 0) < H 0 ∧
      ¬ Monotone (fun k ↦ H^[k] 0) ∧ ¬ Antitone (fun k ↦ H^[k] 0)) ∧
    (1 / 100 ∈ Set.Ioo 0 R ∧ H (1 / 100) = 276682880909 / 811204241800 ∧
      1 / 100 < hiddRootNeg 2 a b ∧ hiddRootNeg 2 a b < H (1 / 100) ∧
      H (H (1 / 100)) < H (1 / 100) ∧
      ¬ Monotone (fun k ↦ H^[k] (1 / 100)) ∧ ¬ Antitone (fun k ↦ H^[k] (1 / 100))) ∧
    (1 / 2 ∈ Set.Ioo 0 R ∧ H (1 / 2) = 1387 / 4124 ∧
      H (1 / 2) < hiddRootNeg 2 a b ∧ hiddRootNeg 2 a b < 1 / 2 ∧
      H (1 / 2) < H (H (1 / 2)) ∧
      ¬ Monotone (fun k ↦ H^[k] (1 / 2)) ∧ ¬ Antitone (fun k ↦ H^[k] (1 / 2))) := by
  intro τ L lam σ₀ z a b R H; have ha0 : a 0 = 1 / 6 := ce_ab_eval.1.1
  have hb : b = 2 := ce_ab_eval.2
  have hR : R = (11 / 6 : ℝ) ^ (1 / ((2 : ℝ) + 1)) := by dsimp [R]; rw [ha0, hb]; norm_num
  have hR3 : R ^ 3 = 11 / 6 := by
    rw [hR]; simpa using rpow_inv_succ_pow (by norm_num : (0 : ℝ) ≤ 11 / 6) 2
  have hRlt {x : ℝ} (hx : x ^ 3 < 11 / 6) : x < R :=
    lt_of_pow_lt_pow_left₀ 3 (by rw [hR]; positivity) (hR3 ▸ hx)
  have hEv (r : ℝ) : H r = r - (2 * (3 * r ^ 2 + 2 * r + 5) * (r ^ 3 + r ^ 2 + 5 * r - 11 / 6)) /
      (2 * (3 * r ^ 2 + 2 * r + 5) ^ 2 - (6 * r + 2) * (r ^ 3 + r ^ 2 + 5 * r - 11 / 6)) := by
    dsimp [H]; rw [ce_halley_eq, halleyEvalStep_apply]
  have hH0 : H 0 = 55 / 161 := by rw [hEv]; norm_num
  have hH1 : H (1 / 100) = 276682880909 / 811204241800 := by rw [hEv]; norm_num
  have hH2 : H (1 / 2) = 1387 / 4124 := by rw [hEv]; norm_num
  have hHH0 : H (H 0) < H 0 := by rw [hH0, hEv]; norm_num
  have hHH1 : H (H (1 / 100)) < H (1 / 100) := by rw [hH1, hEv]; norm_num
  have hHH2 : H (1 / 2) < H (H (1 / 2)) := by rw [hH2, hEv]; norm_num
  have h1r := (ce_root_cmp (by norm_num : (0 : ℝ) ≤ 1 / 100)).1 (by norm_num)
  have hr1 : hiddRootNeg 2 a b < H (1 / 100) :=
    hH1.symm ▸ (ce_root_cmp (by norm_num)).2 (by norm_num)
  have h2r : H (1 / 2) < hiddRootNeg 2 a b :=
    hH2.symm ▸ (ce_root_cmp (by norm_num)).1 (by norm_num)
  have hr2 := (ce_root_cmp (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (by norm_num)
  exact ⟨⟨zero_lt_one, zero_lt_one, fun l ↦ by fin_cases l <;> norm_num [lam],
      by rw [ha0, hb]; norm_num⟩,
    ⟨⟨le_rfl, by rw [hR]; positivity⟩, hH0,
      hH0.symm ▸ (ce_root_cmp (by norm_num)).2 (by norm_num),
      hHH0, ce_not_mono_anti (Or.inl ⟨by rw [hH0]; norm_num, hHH0⟩)⟩,
    ⟨⟨by norm_num, hRlt (by norm_num)⟩, hH1, h1r, hr1, hHH1,
      ce_not_mono_anti (Or.inl ⟨lt_trans h1r hr1, hHH1⟩)⟩,
    ⟨⟨by norm_num, hRlt (by norm_num)⟩, hH2, h2r, hr2, hHH2,
      ce_not_mono_anti (Or.inr ⟨lt_trans h2r hr2, hHH2⟩)⟩⟩

private theorem ce2_ab_eval : (hiddCoeffA 2 1 1 ![1, 40, 1] 0 = 1 / 6 ∧
    hiddCoeffA 2 1 1 ![1, 40, 1] 1 = 20 ∧ hiddCoeffA 2 1 1 ![1, 40, 1] 2 = 1) ∧
    hiddCoeffB 2 1 0 ![0, -13 / 6, 0] = 13 / 6 := by
  refine ⟨⟨by simp; norm_num, by simp; norm_num, by simp⟩, by rw [hiddCoeffB_apply,
    Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_three]; norm_num⟩
private theorem ce2_poly_eval (r : ℝ) :
    hiddPolyNeg 2 (hiddCoeffA 2 1 1 ![1, 40, 1]) (hiddCoeffB 2 1 0 ![0, -13 / 6, 0]) r =
      r ^ 3 + r ^ 2 + 20 * r - 2 := by
  obtain ⟨⟨ha0, ha1, ha2⟩, hb⟩ := ce2_ab_eval
  rw [hiddPolyNeg_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; rw [ha0, ha1, ha2, hb]; ring
private theorem ce2_halley_eq (r : ℝ) : NumericalAnalysis.halleyStep
    (hiddPolyNeg 2 (hiddCoeffA 2 1 1 ![1, 40, 1]) (hiddCoeffB 2 1 0 ![0, -13 / 6, 0])) r =
    halleyEvalStep (r ^ 3 + r ^ 2 + 20 * r - 2) (3 * r ^ 2 + 2 * r + 20) (6 * r + 2) r := by
  have hd1 : hiddPolyDeriv1 2 (hiddCoeffA 2 1 1 ![1, 40, 1]) r = 3 * r ^ 2 + 2 * r + 20 := by
    rw [hiddPolyDeriv1_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 0),
      Fin.sum_univ_three]; simp; norm_num; ring
  have hd2 : hiddPolyDeriv2 2 (hiddCoeffA 2 1 1 ![1, 40, 1]) r = 6 * r + 2 := by
    rw [hiddPolyDeriv2_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 0),
      Fin.sum_univ_three]; simp; norm_num
  rw [← halleyStep_hiddPolyNeg_eq_halleyStep, halleyStep, ce2_poly_eval, hd1, hd2]
private theorem ce2_root_cmp {r : ℝ} (hr : 0 ≤ r) :
    let a := hiddCoeffA 2 1 1 ![1, 40, 1]; let b := hiddCoeffB 2 1 0 ![0, -13 / 6, 0]
    (r ^ 3 + r ^ 2 + 20 * r - 2 < 0 → r < hiddRootNeg 2 a b) ∧
    (0 < r ^ 3 + r ^ 2 + 20 * r - 2 → hiddRootNeg 2 a b < r) := by
  intro a b; have ha0 : ∀ l : Fin 3, l ≠ 0 → 0 ≤ a l := fun l _ ↦
    hiddCoeffA_nonneg zero_le_one zero_le_one (fun j ↦ by fin_cases j <;> norm_num) l
  have hb : a 0 < b := by dsimp [a, b]; rw [ce2_ab_eval.1.1, ce2_ab_eval.2]; norm_num
  have hroot := (hiddPolyNeg_eq_hiddPolyEval 2 a b _).symm.trans (hiddPolyNeg_hiddRootNeg ha0 hb)
  have hp := (hiddPolyNeg_eq_hiddPolyEval 2 a b r).symm.trans (ce2_poly_eval r)
  have hm := (strictMonoOn_hiddPolyEval ha0 (-b + a 0)).monotoneOn
  exact ⟨fun _ ↦ by by_contra h; push Not at h; linarith [hm (hiddRootNeg_pos ha0 hb).le hr h],
    fun _ ↦ by by_contra h; push Not at h; linarith [hm hr (hiddRootNeg_pos ha0 hb).le h]⟩
/-- Explicit counterexample showing that even starting from `r₀₀ = ((b_k - a_0)/2)^{1/(n+1)}`
(`halleyInitNeg`), Halley's method is not globally monotone on valid HIDD parameters
(`conference_041818.tex:215`). -/
theorem halleyInitNeg_not_monotone :
    let τ : ℝ := 1; let L : ℝ := 1; let lam : Fin 3 → ℝ := ![1, 40, 1]
    let σ₀ : ℝ := 0; let z : Fin 3 → ℝ := ![0, -13 / 6, 0]
    let a := hiddCoeffA 2 τ L lam; let b := hiddCoeffB 2 τ σ₀ z
    let r₀₀ := halleyInitNeg 2 (a 0) b
    let R := (b - a 0) ^ (1 / ((2 : ℝ) + 1))
    let H := NumericalAnalysis.halleyStep (hiddPolyNeg 2 a b)
    (0 < τ ∧ 0 < L ∧ (∀ l, 0 < lam l) ∧ a 0 < b) ∧
    r₀₀ = 1 ∧ r₀₀ ∈ Set.Ioo 0 R ∧ H r₀₀ = 9 / 109 ∧
    H r₀₀ < hiddRootNeg 2 a b ∧ hiddRootNeg 2 a b < r₀₀ ∧ H r₀₀ < H (H r₀₀) ∧
    ¬ Monotone (fun k ↦ H^[k] r₀₀) ∧ ¬ Antitone (fun k ↦ H^[k] r₀₀) := by
  intro τ L lam σ₀ z a b r₀₀ R H
  have ha0 : a 0 = 1 / 6 := ce2_ab_eval.1.1
  have hb : b = 13 / 6 := ce2_ab_eval.2
  have hlt : a 0 < b := by rw [ha0, hb]; norm_num
  have hr₀₀ : r₀₀ = 1 := by
    dsimp [r₀₀]; rw [halleyInitNeg_apply, ha0, hb]
    norm_num
  have hEv (r : ℝ) : H r = r - (2 * (3 * r ^ 2 + 2 * r + 20) * (r ^ 3 + r ^ 2 + 20 * r - 2)) /
      (2 * (3 * r ^ 2 + 2 * r + 20) ^ 2 - (6 * r + 2) * (r ^ 3 + r ^ 2 + 20 * r - 2)) := by
    dsimp [H]; rw [ce2_halley_eq, halleyEvalStep_apply]
  have hHr : H r₀₀ = 9 / 109 := by rw [hr₀₀, hEv]; norm_num
  have hHHr : H r₀₀ < H (H r₀₀) := by rw [hHr, hEv]; norm_num
  have hlo : H r₀₀ < hiddRootNeg 2 a b :=
    hHr.symm ▸ (ce2_root_cmp (by norm_num)).1 (by norm_num)
  have hhi : hiddRootNeg 2 a b < r₀₀ :=
    hr₀₀.symm ▸ (ce2_root_cmp zero_le_one).2 (by norm_num)
  obtain ⟨hnm, hna⟩ := ce_not_mono_anti (Or.inr ⟨lt_trans hlo hhi, hHHr⟩)
  exact ⟨⟨zero_lt_one, zero_lt_one, fun l ↦ by fin_cases l <;> norm_num [lam], hlt⟩,
    hr₀₀, halleyInitNeg_mem_Ioo hlt, hHr, hlo, hhi, hHHr, hnm, hna⟩
end HalleyNonMonotoneNotes

/-! ### 3. Precomputed Constants, Direct State Update, and Horner Evaluation -/

section StateUpdateRewrites
/-- Precomputed Taylor factor `τ ^ k / k!` (`conference_041818.tex:231`). -/
noncomputable def hiddPhiSeq (τ : ℝ) (k : ℕ) : ℝ := τ ^ k / (k.factorial : ℝ)
/-- Definitional unfolding of `hiddPhiSeq`. -/
theorem hiddPhiSeq_def (τ : ℝ) : hiddPhiSeq τ = fun k ↦ τ ^ k / (k.factorial : ℝ) := by rfl
/-- Evaluation of `hiddPhiSeq`. -/
@[simp] theorem hiddPhiSeq_apply (τ : ℝ) (k : ℕ) :
    hiddPhiSeq τ k = τ ^ k / (k.factorial : ℝ) := by rfl

/-- Precomputed upper-triangular weight `b̄*_{i+1, j+1}` (`conference_041818.tex:232`). -/
noncomputable def hiddBBarStar (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  (τ ^ ((j : ℕ) - (i : ℕ) + 1) / (((j : ℕ) - (i : ℕ) + 1).factorial : ℝ)) *
    lam ⟨n - (j : ℕ), by omega⟩ * L ^ (((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1))
/-- Definitional unfolding of `hiddBBarStar`. -/
theorem hiddBBarStar_def (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ) : hiddBBarStar n τ L lam =
    fun (i j : Fin (n + 1)) ↦
      (τ ^ ((j : ℕ) - (i : ℕ) + 1) / (((j : ℕ) - (i : ℕ) + 1).factorial : ℝ)) *
        lam ⟨n - (j : ℕ), by omega⟩ * L ^ (((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) := by rfl
/-- Entry evaluation of `hiddBBarStar`. -/
@[simp] theorem hiddBBarStar_apply (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) : hiddBBarStar n τ L lam i j = (τ ^ ((j : ℕ) - (i : ℕ) + 1) /
      (((j : ℕ) - (i : ℕ) + 1).factorial : ℝ)) * lam ⟨n - (j : ℕ), by omega⟩ *
      L ^ (((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) := by rfl
/-- Top-right entry `b̄*_{1, n+1}` coincides with `a_0`. -/
theorem hiddBBarStar_zero_last (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ) :
    hiddBBarStar n τ L lam 0 ⟨n, Nat.lt_succ_self n⟩ = hiddCoeffA n τ L lam 0 := by
  rw [hiddBBarStar_apply, hiddCoeffA_zero]; simp [div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
/-- Direct componentwise state update for `b_k > a_0` (`conference_041818.tex:240-245`). -/
noncomputable def hiddDirectNextStateNeg (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : ℝ := ∑ j ∈ Finset.Ici i,
  (hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j + hiddBBarStar n τ L lam i j * r₀ ^ (n - (j : ℕ)))
/-- Definitional unfolding of `hiddDirectNextStateNeg`. -/
theorem hiddDirectNextStateNeg_def (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) :
    hiddDirectNextStateNeg n τ L lam z r₀ = fun (i : Fin (n + 1)) ↦ ∑ j ∈ Finset.Ici i,
      (hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j +
        hiddBBarStar n τ L lam i j * r₀ ^ (n - (j : ℕ))) := by rfl
/-- Component evaluation of `hiddDirectNextStateNeg`. -/
@[simp] theorem hiddDirectNextStateNeg_apply (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddDirectNextStateNeg n τ L lam z r₀ i = ∑ j ∈ Finset.Ici i,
      (hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j +
        hiddBBarStar n τ L lam i j * r₀ ^ (n - (j : ℕ))) := by rfl

/-- Direct dead-zone state update for `b_k ∈ [-a_0, a_0]` (`conference_041818.tex:248-254`). -/
noncomputable def hiddDirectNextStateMid (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (b : ℝ) (i : Fin (n + 1)) : ℝ :=
  if (i : ℕ) = 0 then b + ∑ j : Fin (n + 1), (τ ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) * z j
  else hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ * (b / hiddCoeffA n τ L lam 0) +
    ∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j
/-- Definitional unfolding of `hiddDirectNextStateMid`. -/
theorem hiddDirectNextStateMid_def (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ) (b : ℝ) :
    hiddDirectNextStateMid n τ L lam z b = fun (i : Fin (n + 1)) ↦
      if (i : ℕ) = 0 then b + ∑ j : Fin (n + 1), (τ ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) * z j
      else hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ * (b / hiddCoeffA n τ L lam 0) +
        ∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j := by rfl
/-- Component evaluation of `hiddDirectNextStateMid`. -/
@[simp] theorem hiddDirectNextStateMid_apply (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (b : ℝ) (i : Fin (n + 1)) : hiddDirectNextStateMid n τ L lam z b i =
      if (i : ℕ) = 0 then b + ∑ j : Fin (n + 1), (τ ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) * z j
      else hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ * (b / hiddCoeffA n τ L lam 0) +
        ∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j := by rfl

/-- Direct componentwise state update for `b_k < -a_0` (`conference_041818.tex:257-262`). -/
noncomputable def hiddDirectNextStatePos (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : ℝ := ∑ j ∈ Finset.Ici i,
  (hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j - hiddBBarStar n τ L lam i j * r₀ ^ (n - (j : ℕ)))
/-- Definitional unfolding of `hiddDirectNextStatePos`. -/
theorem hiddDirectNextStatePos_def (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) :
    hiddDirectNextStatePos n τ L lam z r₀ = fun (i : Fin (n + 1)) ↦ ∑ j ∈ Finset.Ici i,
      (hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j -
        hiddBBarStar n τ L lam i j * r₀ ^ (n - (j : ℕ))) := by rfl
/-- Component evaluation of `hiddDirectNextStatePos`. -/
@[simp] theorem hiddDirectNextStatePos_apply (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddDirectNextStatePos n τ L lam z r₀ i = ∑ j ∈ Finset.Ici i,
      (hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j -
        hiddBBarStar n τ L lam i j * r₀ ^ (n - (j : ℕ))) := by rfl

/-- Component `0` of `hiddDirectNextStateMid` at `b = hiddCoeffB n τ σ₀ z` equals `z 0 - σ₀`. -/
theorem hiddDirectNextStateMid_zero_eq_sub (n : ℕ) (τ L σ₀ : ℝ) (lam z : Fin (n + 1) → ℝ) :
    hiddDirectNextStateMid n τ L lam z (hiddCoeffB n τ σ₀ z) 0 = z 0 - σ₀ := by
  rw [hiddDirectNextStateMid_apply, Fin.val_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    hiddCoeffB_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  simp; ring
private theorem hiddPhi_mulVec_eq_phiSeq_sum (n : ℕ) (τ : ℝ) (z : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : (hiddPhi n τ *ᵥ z) i =
    ∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))
    fun j _ hj ↦ by rw [hiddPhi_of_lt τ (not_le.mp (by simpa using hj)), zero_mul]]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [hiddPhi_apply, Fin.val_le_of_le (Finset.mem_Ici.mp hj)]
private theorem hiddBStar_mulVec_psi_eq_sum (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (σTilde ξ : ℝ) (i : Fin (n + 1)) : (hiddBStar n τ *ᵥ hiddPsi n L lam σTilde ξ) i =
    ∑ j ∈ Finset.Ici i, -(hiddBBarStar n τ L lam i j *
      |σTilde| ^ (((n - (j : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))
    fun j _ hj ↦ by rw [hiddBStar_of_lt τ (not_le.mp (by simpa using hj)), zero_mul]]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [hiddBStar_apply, Fin.val_le_of_le (Finset.mem_Ici.mp hj), hiddPsi_apply]; ring
/-- Equivalence of `hiddDirectNextStateNeg` (`conference_041818.tex:240-245`) and
`hiddNextState` for `σTilde = -r₀ ^ (n + 1)`, `ξ = -1`, `0 ≤ r₀`. -/
theorem hiddDirectNextStateNeg_eq_hiddNextState {n : ℕ} (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (i : Fin (n + 1)) : hiddDirectNextStateNeg n τ L lam z r₀ i =
    hiddNextState n τ L lam z (-r₀ ^ (n + 1)) (-1) i := by
  rw [hiddNextState_apply, hiddPhi_mulVec_eq_phiSeq_sum, hiddBStar_mulVec_psi_eq_sum,
    hiddDirectNextStateNeg_apply, Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_neg, abs_of_nonneg (pow_nonneg hr₀ _), rpow_pow_succ_div r₀ hr₀ n (n - (j : ℕ))]; ring
/-- Equivalence of `hiddDirectNextStateMid` (`conference_041818.tex:248-254`) and
`hiddNextState` for `σTilde = 0`, `ξ = -b / a_0` when `a_0 ≠ 0`. -/
theorem hiddDirectNextStateMid_eq_hiddNextState {n : ℕ} (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (ha₀ : hiddCoeffA n τ L lam 0 ≠ 0) (b : ℝ) (i : Fin (n + 1)) :
    hiddDirectNextStateMid n τ L lam z b i =
      hiddNextState n τ L lam z 0 (-b / hiddCoeffA n τ L lam 0) i := by
  have hpsi : (∑ j ∈ Finset.Ici i, -(hiddBBarStar n τ L lam i j *
      |(0 : ℝ)| ^ (((n - (j : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1)) *
        (-b / hiddCoeffA n τ L lam 0))) =
      -(hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ *
        |(0 : ℝ)| ^ (((n - n : ℕ) : ℝ) / ((n : ℝ) + 1)) * (-b / hiddCoeffA n τ L lam 0)) := by
    refine Finset.sum_eq_single_of_mem (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
      (Finset.mem_Ici.mpr (Nat.le_of_lt_succ i.isLt)) fun j _ hj ↦ ?_
    have hne : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h)
    have : 0 < n - (j : ℕ) := by have := j.isLt; omega
    simp [Real.zero_rpow (by positivity : (((n - (j : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1)) ≠ 0)]
  rw [hiddNextState_apply, hiddPhi_mulVec_eq_phiSeq_sum, hiddBStar_mulVec_psi_eq_sum,
    hiddDirectNextStateMid_apply, hpsi]
  simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, abs_zero, mul_one, neg_div,
    mul_neg, neg_neg]
  split_ifs with hi0
  · obtain rfl : i = 0 := Fin.ext hi0
    rw [show Finset.Ici (0 : Fin (n + 1)) = Finset.univ by ext j; simp,
      hiddBBarStar_zero_last, mul_div_cancel₀ b ha₀]
    simp [hiddPhiSeq_apply, div_eq_mul_inv]; ring
  · ring
/-- Equivalence of `hiddDirectNextStatePos` (`conference_041818.tex:257-262`) and
`hiddNextState` for `σTilde = r₀ ^ (n + 1)`, `ξ = 1`, `0 ≤ r₀`. -/
theorem hiddDirectNextStatePos_eq_hiddNextState {n : ℕ} (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (i : Fin (n + 1)) :
    hiddDirectNextStatePos n τ L lam z r₀ i = hiddNextState n τ L lam z (r₀ ^ (n + 1)) 1 i := by
  rw [hiddNextState_apply, hiddPhi_mulVec_eq_phiSeq_sum, hiddBStar_mulVec_psi_eq_sum,
    hiddDirectNextStatePos_apply, Finset.sum_sub_distrib, sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (pow_nonneg hr₀ _), rpow_pow_succ_div r₀ hr₀ n (n - (j : ℕ)), mul_one]
/-- Nested Horner evaluation via `NumericalAnalysis.hornerEval`
(`conference_041818.tex:327-341`). -/
noncomputable def hiddHornerPolyB (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : ℝ :=
  hornerEval (· + ·) (· * ·) (n - (i : ℕ))
    (fun k ↦ hiddBBarStar n τ L lam i ⟨n - k, by omega⟩) r₀
/-- Definitional unfolding of `hiddHornerPolyB`. -/
theorem hiddHornerPolyB_def (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ) (r₀ : ℝ) :
    hiddHornerPolyB n τ L lam r₀ = fun (i : Fin (n + 1)) ↦ hornerEval (· + ·) (· * ·)
      (n - (i : ℕ)) (fun k ↦ hiddBBarStar n τ L lam i ⟨n - k, by omega⟩) r₀ := by rfl
/-- Component evaluation of `hiddHornerPolyB`. -/
@[simp] theorem hiddHornerPolyB_apply (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddHornerPolyB n τ L lam r₀ i = hornerEval (· + ·) (· * ·)
      (n - (i : ℕ)) (fun k ↦ hiddBBarStar n τ L lam i ⟨n - k, by omega⟩) r₀ := by rfl
/-- Exact equality between `hiddHornerPolyB` and the direct power sum. -/
theorem hiddHornerPolyB_eq_sum (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddHornerPolyB n τ L lam r₀ i =
      ∑ j ∈ Finset.Ici i, hiddBBarStar n τ L lam i j * r₀ ^ (n - (j : ℕ)) := by
  rw [hiddHornerPolyB_apply, hornerEval_eq_sum]
  refine Finset.sum_bij (fun k _ ↦ ⟨n - k, by omega⟩)
    (fun k hk ↦ by have := Finset.mem_range.mp hk; simp [Fin.le_def]; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_range, Fin.mk.injEq] at hk₁ hk₂ h; omega)
    (fun j hj ↦ ⟨n - (j : ℕ), Finset.mem_range.mpr (by
      have := Fin.val_le_of_le (Finset.mem_Ici.mp hj); omega), Fin.ext (by dsimp; omega)⟩)
    (fun k hk ↦ by have := Finset.mem_range.mp hk; dsimp; rw [show n - (n - k) = k by omega])

/-- Horner state update for `b_k > a_0` (`conference_041818.tex:327-333`). -/
noncomputable def hiddHornerNextStateNeg (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : ℝ :=
  (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) + hiddHornerPolyB n τ L lam r₀ i
/-- Definitional unfolding of `hiddHornerNextStateNeg`. -/
theorem hiddHornerNextStateNeg_def (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) :
    hiddHornerNextStateNeg n τ L lam z r₀ = fun (i : Fin (n + 1)) ↦ (∑ j ∈ Finset.Ici i,
      hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) + hiddHornerPolyB n τ L lam r₀ i := by rfl
/-- Component evaluation of `hiddHornerNextStateNeg`. -/
@[simp] theorem hiddHornerNextStateNeg_apply (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddHornerNextStateNeg n τ L lam z r₀ i = (∑ j ∈ Finset.Ici i,
      hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) + hiddHornerPolyB n τ L lam r₀ i := by rfl

/-- Corrected Horner state update for `b_k < -a_0`
(`conference_041818.tex:335-341` parenthesized). -/
noncomputable def hiddHornerNextStatePos (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : ℝ :=
  (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) - hiddHornerPolyB n τ L lam r₀ i
/-- Definitional unfolding of `hiddHornerNextStatePos`. -/
theorem hiddHornerNextStatePos_def (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) :
    hiddHornerNextStatePos n τ L lam z r₀ = fun (i : Fin (n + 1)) ↦ (∑ j ∈ Finset.Ici i,
      hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) - hiddHornerPolyB n τ L lam r₀ i := by rfl
/-- Component evaluation of `hiddHornerNextStatePos`. -/
@[simp] theorem hiddHornerNextStatePos_apply (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddHornerNextStatePos n τ L lam z r₀ i = (∑ j ∈ Finset.Ici i,
      hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) - hiddHornerPolyB n τ L lam r₀ i := by rfl

/-- Equality of `hiddHornerNextStateNeg` and `hiddDirectNextStateNeg`. -/
theorem hiddHornerNextStateNeg_eq_direct (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddHornerNextStateNeg n τ L lam z r₀ i =
    hiddDirectNextStateNeg n τ L lam z r₀ i := by
  rw [hiddHornerNextStateNeg_apply, hiddHornerPolyB_eq_sum, hiddDirectNextStateNeg_apply,
    Finset.sum_add_distrib]
/-- Equality of `hiddHornerNextStatePos` and `hiddDirectNextStatePos`. -/
theorem hiddHornerNextStatePos_eq_direct (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (r₀ : ℝ) (i : Fin (n + 1)) : hiddHornerNextStatePos n τ L lam z r₀ i =
    hiddDirectNextStatePos n τ L lam z r₀ i := by
  rw [hiddHornerNextStatePos_apply, hiddHornerPolyB_eq_sum, hiddDirectNextStatePos_apply,
    Finset.sum_sub_distrib]
/-- Direct equivalence between `hiddHornerNextStateNeg` and `hiddNextState` for `0 ≤ r₀`. -/
theorem hiddHornerNextStateNeg_eq_hiddNextState {n : ℕ} (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (i : Fin (n + 1)) :
    hiddHornerNextStateNeg n τ L lam z r₀ i = hiddNextState n τ L lam z (-r₀ ^ (n + 1)) (-1) i :=
  (hiddHornerNextStateNeg_eq_direct n τ L lam z r₀ i).trans
    (hiddDirectNextStateNeg_eq_hiddNextState τ L lam z hr₀ i)
/-- Direct equivalence between `hiddHornerNextStatePos` and `hiddNextState` for `0 ≤ r₀`. -/
theorem hiddHornerNextStatePos_eq_hiddNextState {n : ℕ} (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (i : Fin (n + 1)) :
    hiddHornerNextStatePos n τ L lam z r₀ i = hiddNextState n τ L lam z (r₀ ^ (n + 1)) 1 i :=
  (hiddHornerNextStatePos_eq_direct n τ L lam z r₀ i).trans
    (hiddDirectNextStatePos_eq_hiddNextState τ L lam z hr₀ i)

/-- Three-regime equivalence expressing `hiddNextState` via Horner/direct updates. -/
theorem hiddNextState_eq_horner_or_mid {n : ℕ} {τ L : ℝ} (σ₀ : ℝ) {lam z : Fin (n + 1) → ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l) (i : Fin (n + 1)) :
    let a := hiddCoeffA n τ L lam; let b := hiddCoeffB n τ σ₀ z
    (a 0 < b → hiddNextState n τ L lam z (hiddSigmaTilde n a b) (hiddXi n a b) i =
      hiddHornerNextStateNeg n τ L lam z (hiddRootNeg n a b) i) ∧
    (b ∈ Set.Icc (-a 0) (a 0) →
      hiddNextState n τ L lam z (hiddSigmaTilde n a b) (hiddXi n a b) i =
        hiddDirectNextStateMid n τ L lam z b i) ∧
    (b < -a 0 → hiddNextState n τ L lam z (hiddSigmaTilde n a b) (hiddXi n a b) i =
      hiddHornerNextStatePos n τ L lam z (hiddRootPos n a b) i) := by
  intro a b; have ha_pos := fun l ↦ hiddCoeffA_pos hτ hL hlam l
  have ha_nn : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l _ ↦ (ha_pos l).le
  refine ⟨fun hgt ↦ ?_, fun hmem ↦ ?_, fun hlt ↦ ?_⟩
  · rw [hiddSigmaTilde_of_gt hgt, hiddXi_of_gt hgt]; symm
    exact hiddHornerNextStateNeg_eq_hiddNextState τ L lam z (hiddRootNeg_pos ha_nn hgt).le i
  · rw [hiddSigmaTilde_of_mem_Icc hmem, hiddXi_of_mem_Icc hmem]; symm
    exact hiddDirectNextStateMid_eq_hiddNextState τ L lam z (ha_pos 0).ne' b i
  · rw [hiddSigmaTilde_of_lt (ha_pos 0).le hlt, hiddXi_of_lt (ha_pos 0).le hlt]; symm
    exact hiddHornerNextStatePos_eq_hiddNextState τ L lam z (hiddRootPos_pos ha_nn hlt).le i

private theorem hiddOrderThree_data : let τ : ℝ := 1 / 1000; let L : ℝ := 1
    let lam : Fin 4 → ℝ := ![2, 3, 5, 8]; let z : Fin 4 → ℝ := ![1, 2, -1, 1 / 2]
    let a := hiddCoeffA 3 τ L lam
    (0 < τ ∧ 0 < L ∧ (∀ l, 0 < lam l) ∧ (∀ l, 0 < a l)) ∧
    a 0 < hiddCoeffB 3 τ (-1) z ∧ hiddCoeffB 3 τ 1 z < -a 0 := by
  intro τ L lam z a
  have hlam : ∀ l : Fin 4, 0 < lam l := fun l ↦ by fin_cases l <;> norm_num [lam]
  have ha₀ : a 0 = (1 / 1000 : ℝ) ^ 4 / 24 * 2 * 1 := by
    change hiddCoeffA 3 τ L lam 0 = _; rw [hiddCoeffA_zero]; norm_num [τ, L, lam]
  have hb (σ₀ : ℝ) : hiddCoeffB 3 τ σ₀ z = -σ₀ - 23994001 / 12000000000 := by
    rw [hiddCoeffB_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_four]
    simp [τ, z]; norm_num
  exact ⟨⟨by norm_num, by norm_num, hlam, fun l ↦ hiddCoeffA_pos (by norm_num) (by norm_num)
      hlam l⟩, by rw [ha₀, hb]; norm_num, by rw [ha₀, hb]; norm_num⟩

/-- Order-3 HIDD witness (`τ = 10⁻³`, `L = 1`, `lam = ![2, 3, 5, 8]`) across all regimes. -/
theorem hiddOrderThreeWitness :
    let τ : ℝ := 1 / 1000; let L : ℝ := 1
    let lam : Fin 4 → ℝ := ![2, 3, 5, 8]; let z : Fin 4 → ℝ := ![1, 2, -1, 1 / 2]
    let a := hiddCoeffA 3 τ L lam
    let b₁ := hiddCoeffB 3 τ (-1) z; let b₂ := hiddCoeffB 3 τ 0 0; let b₃ := hiddCoeffB 3 τ 1 z
    (0 < τ ∧ 0 < L ∧ (∀ l, 0 < lam l) ∧ (∀ l, 0 < a l)) ∧
    (a 0 < b₁ ∧ hiddRootNeg 3 a b₁ ∈ Set.Ioo 0 ((b₁ - a 0) ^ (1 / ((3 : ℝ) + 1))) ∧
      halleyInitNeg 3 (a 0) b₁ ∈ Set.Ioo 0 ((b₁ - a 0) ^ (1 / ((3 : ℝ) + 1))) ∧
      (∀ i, hiddNextState 3 τ L lam z (hiddSigmaTilde 3 a b₁) (hiddXi 3 a b₁) i =
        hiddHornerNextStateNeg 3 τ L lam z (hiddRootNeg 3 a b₁) i)) ∧
    (b₂ ∈ Set.Icc (-a 0) (a 0) ∧
      (∀ i, hiddNextState 3 τ L lam 0 (hiddSigmaTilde 3 a b₂) (hiddXi 3 a b₂) i =
        hiddDirectNextStateMid 3 τ L lam 0 b₂ i)) ∧
    (b₃ < -a 0 ∧ hiddRootPos 3 a b₃ ∈ Set.Ioo 0 ((-b₃ - a 0) ^ (1 / ((3 : ℝ) + 1))) ∧
      halleyInitPos 3 (a 0) b₃ ∈ Set.Ioo 0 ((-b₃ - a 0) ^ (1 / ((3 : ℝ) + 1))) ∧
      (∀ i, hiddNextState 3 τ L lam z (hiddSigmaTilde 3 a b₃) (hiddXi 3 a b₃) i =
        hiddHornerNextStatePos 3 τ L lam z (hiddRootPos 3 a b₃) i)) := by
  intro τ L lam z a b₁ b₂ b₃
  obtain ⟨⟨hτ, hL, hlam, ha_pos⟩, hb₁, hb₃⟩ := hiddOrderThree_data
  have hb₂ : b₂ ∈ Set.Icc (-a 0) (a 0) := by
    rw [show b₂ = 0 by dsimp [b₂]; simp]; exact ⟨neg_nonpos.mpr (ha_pos 0).le, (ha_pos 0).le⟩
  refine ⟨⟨hτ, hL, hlam, ha_pos⟩,
    ⟨hb₁, hiddRootNeg_mem_Ioo (by omega) (fun l _ ↦ ha_pos l) hb₁, halleyInitNeg_mem_Ioo hb₁,
      fun i ↦ (hiddNextState_eq_horner_or_mid (-1) hτ hL hlam i).1 hb₁⟩,
    ⟨hb₂, fun i ↦ (hiddNextState_eq_horner_or_mid 0 hτ hL hlam i).2.1 hb₂⟩,
    ⟨hb₃, hiddRootPos_mem_Ioo (by omega) (fun l _ ↦ ha_pos l) hb₃, halleyInitPos_mem_Ioo hb₃,
      fun i ↦ (hiddNextState_eq_horner_or_mid 1 hτ hL hlam i).2.2 hb₃⟩⟩
end StateUpdateRewrites

/-! ### 4. Formalization Notes: Unparenthesized Sign in `conference_041818.tex:335-341` -/

section HornerSignNotes
/-- Literal `conference_041818.tex:335-341` with unparenthesized `+ b̄*_{i+1,n+1}` (`i < n`). -/
noncomputable def hiddHornerNextStatePosUnparenthesized (n : ℕ) (τ L : ℝ)
    (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) (i : Fin (n + 1)) : ℝ :=
  if (i : ℕ) < n then (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) -
    r₀ * hornerEval (· + ·) (· * ·) (n - (i : ℕ) - 1) (fun k ↦ hiddBBarStar n τ L lam i
      ⟨n - 1 - k, by omega⟩) r₀ + hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩
  else (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) -
    hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩
/-- Definitional unfolding of `hiddHornerNextStatePosUnparenthesized`. -/
theorem hiddHornerNextStatePosUnparenthesized_def (n : ℕ) (τ L : ℝ)
    (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) : hiddHornerNextStatePosUnparenthesized n τ L lam z r₀ =
    fun (i : Fin (n + 1)) ↦ if (i : ℕ) < n then
      (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) -
        r₀ * hornerEval (· + ·) (· * ·) (n - (i : ℕ) - 1) (fun k ↦ hiddBBarStar n τ L lam i
          ⟨n - 1 - k, by omega⟩) r₀ + hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩
    else (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) -
      hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ := by rfl
/-- Component evaluation of `hiddHornerNextStatePosUnparenthesized`. -/
@[simp] theorem hiddHornerNextStatePosUnparenthesized_apply (n : ℕ) (τ L : ℝ)
    (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) (i : Fin (n + 1)) :
    hiddHornerNextStatePosUnparenthesized n τ L lam z r₀ i = if (i : ℕ) < n then
      (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) -
        r₀ * hornerEval (· + ·) (· * ·) (n - (i : ℕ) - 1) (fun k ↦ hiddBBarStar n τ L lam i
          ⟨n - 1 - k, by omega⟩) r₀ + hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩
      else (∑ j ∈ Finset.Ici i, hiddPhiSeq τ ((j : ℕ) - (i : ℕ)) * z j) -
        hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ := by rfl

private theorem hiddHornerPolyB_eq_mul_hornerEval {n : ℕ} (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (r₀ : ℝ) {i : Fin (n + 1)} (hi : (i : ℕ) < n) : hiddHornerPolyB n τ L lam r₀ i =
    r₀ * hornerEval (· + ·) (· * ·) (n - (i : ℕ) - 1) (fun k ↦ hiddBBarStar n τ L lam i
      ⟨n - 1 - k, by omega⟩) r₀ + hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ := by
  rw [hiddHornerPolyB_apply, hornerEval_eq_sum, hornerEval_eq_sum,
    show n - (i : ℕ) + 1 = (n - (i : ℕ) - 1 + 1) + 1 by omega, Finset.sum_range_succ',
    Finset.mul_sum]; simp only [Nat.sub_zero, pow_zero, mul_one]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [show (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) =
    ⟨n - 1 - k, by omega⟩ from Fin.ext (by dsimp; omega), pow_succ']; ring
/-- For `i < n`, unparenthesized `conference_041818.tex:335-341` exceeds direct by
`2 * b̄*_{i+1,n+1}`. -/
theorem hiddHornerNextStatePosUnparenthesized_sub_direct {n : ℕ} (τ L : ℝ)
    (lam z : Fin (n + 1) → ℝ) (r₀ : ℝ) {i : Fin (n + 1)} (hi : (i : ℕ) < n) :
    hiddHornerNextStatePosUnparenthesized n τ L lam z r₀ i -
        hiddDirectNextStatePos n τ L lam z r₀ i =
      2 * hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ := by
  rw [hiddHornerNextStatePosUnparenthesized_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
    ← hiddHornerNextStatePos_eq_direct, hiddHornerNextStatePos_apply,
    hiddHornerPolyB_eq_mul_hornerEval τ L lam r₀ hi]; ring
/-- For `0 < τ`, `0 < L`, `0 < lam`, `i < n`, unparenthesized `conference_041818.tex:335-341`
differs from direct. -/
theorem hiddHornerNextStatePosUnparenthesized_ne_direct {n : ℕ} {τ L : ℝ}
    {lam z : Fin (n + 1) → ℝ} (r₀ : ℝ) {i : Fin (n + 1)} (hi : (i : ℕ) < n)
    (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l) :
    hiddHornerNextStatePosUnparenthesized n τ L lam z r₀ i ≠
      hiddDirectNextStatePos n τ L lam z r₀ i := by
  have hb : 0 < hiddBBarStar n τ L lam i ⟨n, Nat.lt_succ_self n⟩ := by
    rw [hiddBBarStar_apply]; exact mul_pos (mul_pos (div_pos (pow_pos hτ _) (by positivity))
      (hlam _)) (Real.rpow_pos_of_pos hL _)
  rw [ne_eq, ← sub_eq_zero, hiddHornerNextStatePosUnparenthesized_sub_direct τ L lam z r₀ hi]
  positivity
/-- Concrete `n = 3` witness exhibiting the `2 * a_0` discrepancy in
`conference_041818.tex:335-341`. -/
theorem hiddHornerNextStatePosUnparenthesized_orderThree_witness :
    let τ : ℝ := 1 / 1000; let L : ℝ := 1
    let lam : Fin 4 → ℝ := ![2, 3, 5, 8]; let z : Fin 4 → ℝ := ![1, 2, -1, 1 / 2]
    let a := hiddCoeffA 3 τ L lam; let b₃ := hiddCoeffB 3 τ 1 z; let r₀ := hiddRootPos 3 a b₃
    b₃ < -a 0 ∧ hiddHornerNextStatePosUnparenthesized 3 τ L lam z r₀ 0 -
        hiddDirectNextStatePos 3 τ L lam z r₀ 0 = 2 * a 0 ∧
      hiddHornerNextStatePosUnparenthesized 3 τ L lam z r₀ 0 ≠
        hiddDirectNextStatePos 3 τ L lam z r₀ 0 := by
  intro τ L lam z a b₃ r₀; obtain ⟨⟨hτ, hL, hlam, _⟩, _, hb₃⟩ := hiddOrderThree_data
  refine ⟨hb₃, ?_, hiddHornerNextStatePosUnparenthesized_ne_direct r₀ (by decide) hτ hL hlam⟩
  rw [hiddHornerNextStatePosUnparenthesized_sub_direct τ L lam z r₀ (by decide),
    hiddBBarStar_zero_last]
end HornerSignNotes

end Papers.arxiv_2105_00126
end
