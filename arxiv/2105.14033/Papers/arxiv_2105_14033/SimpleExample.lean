module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Ling Liang, Luca Carlone,
   Kim-Chuan Toh, "An inexact projected gradient method with rounding and lifting by nonlinear
   programming for solving rank-one semidefinite relaxation of polynomial optimization",
   arXiv:2105.14033, https://arxiv.org/abs/2105.14033, DOI:
   https://doi.org/10.1007/s10107-022-01912-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2105_14033.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Univariate Quartic Polynomial Optimization Example and Exact Second-Order SDP Relaxation

This module formalizes the illustrative univariate polynomial optimization problem (POP) and its
tight second-order Lasserre semidefinite programming (SDP) relaxation from Yang, Liang, Carlone,
and Toh (*STRIDE*, `arxiv-2105.14033`), demonstrating how projected gradient descent on the convex
spectrahedron escapes a spurious strict isolated local minimum of nonlinear programming and
certifies global optimality:

1. **Univariate quartic POP**: `univariateObj`, `univariateCon`, and `univariateNLP`, exact
   characterization of the four-element feasible set `{2, -2, 1, -1}`, objective evaluations at all
   four feasible points (`-80 / 3`, `-16 / 3`, `-43 / 3`, `1 / 3`), and unique global optimality of
   `x* = 2` with optimal value `-80 / 3`.
2. **Spurious strict and isolated local minimum at `x = -2`**: verification of `HasLICQ`
   (`h'(-2) = -12 ≠ 0`), `IsKKTPoint` with zero equality multiplier (`p'(-2) = 0`),
   `HasStrictComplementarity`, and `HasSSOSC` (`p''(-2) = 24 > 0`), yielding `IsStrictLocalMinOn`
   and `IsIsolatedLocalMinOn` at `-2` despite strict suboptimality `p(2) < p(-2)`.
3. **Second-order semidefinite relaxation**: monomial lift `univariateLift`, reduced moment
   coordinates `univariateCoord`, affine `3 × 3` moment matrix `univariateMomentMat`, linearized
   relaxation objective `univariateRelaxObj` with Euclidean gradient `univariateRelaxGrad`, and
   exact rank-one relaxation consistency on feasible POP points.
4. **Dual SOS certificate, SDP tightness, PGD escape, optimality certification, and `IsSdpKKT`**:
   explicit positive semidefinite dual slack `univariateDualCert` with exact sum-of-squares
   quadratic form and identity `⟪univariateDualCert, univariateMomentMat z⟫ = f(z) - (-80 / 3)`,
   unique spectrahedral minimizer `z* = !₂[2, 4, 8]` with rank-one moment matrix
   `outerSelf (univariateLift 2)`, strict objective descent of Euclidean projected gradient steps
   from `z^{(1)} = !₂[-2, 4, -8]` for every `σ > 0`, fixed-point global optimality certification at
   `z* = !₂[2, 4, 8]`, and equivalence with a standard-form SDP `(sdpConstraintOp univariateSdpA,
   univariateSdpB, univariateSdpC)` satisfying `IsSdpKKT`, primal/dual Slater conditions, and zero
   relative KKT residual.

## Main declarations

- `Papers.arxiv_2105_14033.univariateObj`, `Papers.arxiv_2105_14033.univariateCon`,
  `Papers.arxiv_2105_14033.univariateNLP`,
  `Papers.arxiv_2105_14033.mem_feasibleSet_univariateNLP_iff`,
  `Papers.arxiv_2105_14033.isLeast_image_univariateObj_feasibleSet`,
  `Papers.arxiv_2105_14033.mem_feasibleSet_and_univariateObj_eq_iff`.
- `Papers.arxiv_2105_14033.hasLICQ_univariateNLP_neg_two`,
  `Papers.arxiv_2105_14033.isKKTPoint_univariateNLP_neg_two`,
  `Papers.arxiv_2105_14033.hasStrictComplementarity_univariateNLP_neg_two`,
  `Papers.arxiv_2105_14033.hasSSOSC_univariateNLP_neg_two`,
  `Papers.arxiv_2105_14033.isStrictLocalMinOn_univariateNLP_neg_two`,
  `Papers.arxiv_2105_14033.isIsolatedLocalMinOn_univariateNLP_neg_two`.
- `Papers.arxiv_2105_14033.univariateLift`, `Papers.arxiv_2105_14033.univariateCoord`,
  `Papers.arxiv_2105_14033.univariateMomentMat`,
  `Papers.arxiv_2105_14033.univariateRelaxObj`,
  `Papers.arxiv_2105_14033.univariateRelaxGrad`,
  `Papers.arxiv_2105_14033.univariateMomentMat_univariateCoord_eq_outerSelf`,
  `Papers.arxiv_2105_14033.univariateRelaxObj_univariateCoord`.
- `Papers.arxiv_2105_14033.univariateDualCert`,
  `Papers.arxiv_2105_14033.three_mul_dotProduct_univariateDualCert`,
  `Papers.arxiv_2105_14033.inner_univariateDualCert_univariateMomentMat`,
  `Papers.arxiv_2105_14033.neg_eighty_div_three_le_univariateRelaxObj`,
  `Papers.arxiv_2105_14033.univariateRelaxObj_eq_neg_eighty_div_three_iff`,
  `Papers.arxiv_2105_14033.univariateTrial`,
  `Papers.arxiv_2105_14033.univariateRelaxObj_lt_of_mem_metricProjSet_spurious`,
  `Papers.arxiv_2105_14033.metricProjSet_univariateTrial_opt`,
  `Papers.arxiv_2105_14033.isMinOn_univariateObj_of_pgd_fixed_point`.
- `Papers.arxiv_2105_14033.univariateSdpA`, `Papers.arxiv_2105_14033.univariateSdpB`,
  `Papers.arxiv_2105_14033.univariateSdpC`, `Papers.arxiv_2105_14033.univariateSdpYStar`,
  `Papers.arxiv_2105_14033.mem_primalFeasible_univariateSdp_iff`,
  `Papers.arxiv_2105_14033.isSdpKKT_univariateSdp`.

## Source correspondence

- `simpleexample.tex`:
  - `\label{eq:univariate}`: `Papers.arxiv_2105_14033.univariateObj`,
    `Papers.arxiv_2105_14033.univariateCon`, `Papers.arxiv_2105_14033.univariateNLP`,
    `Papers.arxiv_2105_14033.mem_feasibleSet_univariateNLP_iff`,
    `Papers.arxiv_2105_14033.univariateObj_two`,
    `Papers.arxiv_2105_14033.univariateObj_neg_two`,
    `Papers.arxiv_2105_14033.univariateObj_one`,
    `Papers.arxiv_2105_14033.univariateObj_neg_one`,
    `Papers.arxiv_2105_14033.isLeast_image_univariateObj_feasibleSet`,
    `Papers.arxiv_2105_14033.mem_feasibleSet_and_univariateObj_eq_iff`,
    `Papers.arxiv_2105_14033.hasLICQ_univariateNLP_neg_two`,
    `Papers.arxiv_2105_14033.isKKTPoint_univariateNLP_neg_two`,
    `Papers.arxiv_2105_14033.hasStrictComplementarity_univariateNLP_neg_two`,
    `Papers.arxiv_2105_14033.hasSSOSC_univariateNLP_neg_two`,
    `Papers.arxiv_2105_14033.isStrictLocalMinOn_univariateNLP_neg_two`,
    `Papers.arxiv_2105_14033.isIsolatedLocalMinOn_univariateNLP_neg_two`.
  - `\label{eq:univariaterelax}`: `Papers.arxiv_2105_14033.univariateLift`,
    `Papers.arxiv_2105_14033.univariateCoord`,
    `Papers.arxiv_2105_14033.univariateMomentMat`,
    `Papers.arxiv_2105_14033.univariateRelaxObj`,
    `Papers.arxiv_2105_14033.univariateRelaxGrad`,
    `Papers.arxiv_2105_14033.univariateDualCert`,
    `Papers.arxiv_2105_14033.three_mul_dotProduct_univariateDualCert`,
    `Papers.arxiv_2105_14033.inner_univariateDualCert_univariateMomentMat`,
    `Papers.arxiv_2105_14033.neg_eighty_div_three_le_univariateRelaxObj`,
    `Papers.arxiv_2105_14033.univariateRelaxObj_eq_neg_eighty_div_three_iff`,
    `Papers.arxiv_2105_14033.univariateTrial`,
    `Papers.arxiv_2105_14033.univariateTrial_neg_two_four_neg_eight`,
    `Papers.arxiv_2105_14033.univariateTrial_neg_two_four_neg_eight_five`,
    `Papers.arxiv_2105_14033.univariateRelaxObj_lt_of_mem_metricProjSet_spurious`,
    `Papers.arxiv_2105_14033.ne_spurious_of_frobenius_closest_univariateTrial`,
    `Papers.arxiv_2105_14033.inner_univariateRelaxGrad_sub_nonneg`,
    `Papers.arxiv_2105_14033.metricProjSet_univariateTrial_opt`,
    `Papers.arxiv_2105_14033.frobenius_closest_weighted_trial_opt_iff`,
    `Papers.arxiv_2105_14033.isMinOn_univariateObj_of_pgd_fixed_point`,
    `Papers.arxiv_2105_14033.isSdpKKT_univariateSdp`.

## Formalization notes

None.
-/

@[expose] public section

open Matrix
open scoped Gradient ContDiff

namespace Papers.arxiv_2105_14033

/-! ### 1. Univariate Quartic Polynomial Optimization Problem -/

section UnivariatePOP

/-- Quartic objective polynomial $p(x) = x^4 + \frac{2}{3} x^3 - 8 x^2 - 8 x$. -/
noncomputable def univariateObj (x : ℝ) : ℝ :=
  x ^ 4 + (2 / 3 : ℝ) * x ^ 3 - 8 * x ^ 2 - 8 * x

lemma univariateObj_def :
    univariateObj = fun x : ℝ ↦ x ^ 4 + (2 / 3 : ℝ) * x ^ 3 - 8 * x ^ 2 - 8 * x := rfl

@[simp, grind =] lemma univariateObj_apply (x : ℝ) :
    univariateObj x = x ^ 4 + (2 / 3 : ℝ) * x ^ 3 - 8 * x ^ 2 - 8 * x := rfl

/-- Quartic equality constraint polynomial $h(x) = (x^2 - 4)(x^2 - 1)$. -/
def univariateCon (x : ℝ) : ℝ :=
  (x ^ 2 - 4) * (x ^ 2 - 1)

lemma univariateCon_def :
    univariateCon = fun x : ℝ ↦ (x ^ 2 - 4) * (x ^ 2 - 1) := rfl

@[simp, grind =] lemma univariateCon_apply (x : ℝ) :
    univariateCon x = (x ^ 2 - 4) * (x ^ 2 - 1) := rfl

/-- Expanded quartic form `univariateCon x = x ^ 4 - 5 * x ^ 2 + 4`. -/
theorem univariateCon_eq_quartic (x : ℝ) :
    univariateCon x = x ^ 4 - 5 * x ^ 2 + 4 := by
  rw [univariateCon_apply]; ring

/-- Degree-reduction identity `x ^ 4 = 5 * x ^ 2 - 4` whenever `univariateCon x = 0`. -/
theorem pow_four_eq_of_univariateCon_eq_zero {x : ℝ} (hx : univariateCon x = 0) :
    x ^ 4 = 5 * x ^ 2 - 4 := by
  linarith [univariateCon_eq_quartic x]

/-- Exact real root characterization of `univariateCon`: `h(x) = 0` iff `x ∈ {2, -2, 1, -1}`. -/
theorem univariateCon_eq_zero_iff {x : ℝ} :
    univariateCon x = 0 ↔ x = 2 ∨ x = -2 ∨ x = 1 ∨ x = -1 := by
  have hfac : univariateCon x = ((x - 2) * (x + 2)) * ((x - 1) * (x + 1)) := by
    rw [univariateCon_apply]; ring
  rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl (sub_eq_zero.mp h)
    · exact .inr (.inl (eq_neg_of_add_eq_zero_left h))
    · exact .inr (.inr (.inl (sub_eq_zero.mp h)))
    · exact .inr (.inr (.inr (eq_neg_of_add_eq_zero_left h)))
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

/-- Nonlinear programming formulation of the univariate quartic POP over `ℝ` with one equality
constraint `univariateCon` and no inequality constraints. -/
noncomputable def univariateNLP : Optimization.NonlinearProgram ℝ (Fin 1) Empty where
  obj := univariateObj
  eqCon := fun _ ↦ univariateCon
  ineqCon := isEmptyElim

lemma univariateNLP_def :
    univariateNLP =
      { obj := univariateObj, eqCon := fun _ : Fin 1 ↦ univariateCon, ineqCon := isEmptyElim } :=
  rfl

@[simp, grind =] lemma univariateNLP_obj : univariateNLP.obj = univariateObj := rfl
@[simp, grind =] lemma univariateNLP_eqCon (i : Fin 1) :
    univariateNLP.eqCon i = univariateCon := rfl

/-- Feasibility for `univariateNLP` is equivalent to `univariateCon x = 0`. -/
theorem isFeasible_univariateNLP_iff {x : ℝ} :
    univariateNLP.IsFeasible x ↔ univariateCon x = 0 := by
  rw [univariateNLP.isFeasible_iff]
  exact ⟨fun h ↦ h.1 0, fun hx ↦ ⟨fun _ ↦ hx, isEmptyElim⟩⟩

/-- Exact characterization of `univariateNLP.feasibleSet` as `{2, -2, 1, -1}`. -/
theorem mem_feasibleSet_univariateNLP_iff {x : ℝ} :
    x ∈ univariateNLP.feasibleSet ↔ x = 2 ∨ x = -2 ∨ x = 1 ∨ x = -1 := by
  rw [univariateNLP.mem_feasibleSet_iff, isFeasible_univariateNLP_iff, univariateCon_eq_zero_iff]

/-- Explicit set identity `univariateNLP.feasibleSet = {2, -2, 1, -1}`. -/
theorem feasibleSet_univariateNLP :
    univariateNLP.feasibleSet = {2, -2, 1, -1} := by
  ext x
  rw [mem_feasibleSet_univariateNLP_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Objective value `p(2) = -80 / 3` at the global minimizer `x* = 2`. -/
theorem univariateObj_two : univariateObj 2 = -80 / 3 := by
  rw [univariateObj_apply]; norm_num

/-- Objective value `p(-2) = -16 / 3` at the spurious local minimizer `x^{(1)} = -2`. -/
theorem univariateObj_neg_two : univariateObj (-2) = -16 / 3 := by
  rw [univariateObj_apply]; norm_num

/-- Objective value `p(1) = -43 / 3` at the feasible point `x = 1`. -/
theorem univariateObj_one : univariateObj 1 = -43 / 3 := by
  rw [univariateObj_apply]; norm_num

/-- Objective value `p(-1) = 1 / 3` at the feasible point `x = -1`. -/
theorem univariateObj_neg_one : univariateObj (-1) = 1 / 3 := by
  rw [univariateObj_apply]; norm_num

/-- Strict suboptimality of `x^{(1)} = -2` relative to `x* = 2`. -/
theorem univariateObj_two_lt_neg_two : univariateObj 2 < univariateObj (-2) := by
  rw [univariateObj_two, univariateObj_neg_two]; norm_num

/-- Strict global optimality of `x* = 2` among all distinct feasible points of `univariateNLP`. -/
theorem univariateObj_two_lt_of_mem_feasibleSet_of_ne {x : ℝ}
    (hx : x ∈ univariateNLP.feasibleSet) (hne : x ≠ 2) :
    univariateObj 2 < univariateObj x := by
  rcases mem_feasibleSet_univariateNLP_iff.mp hx with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · norm_num [univariateObj_two, univariateObj_neg_two]
  · norm_num [univariateObj_two, univariateObj_one]
  · norm_num [univariateObj_two, univariateObj_neg_one]

/-- `x* = 2` is a global minimizer of `univariateObj` over `univariateNLP.feasibleSet`. -/
theorem isMinOn_univariateObj_feasibleSet :
    IsMinOn univariateObj univariateNLP.feasibleSet 2 := by
  intro x hx
  rcases eq_or_ne x 2 with rfl | hne
  · exact le_rfl
  · exact (univariateObj_two_lt_of_mem_feasibleSet_of_ne hx hne).le

/-- The global minimum value of `univariateObj` over `univariateNLP.feasibleSet` is `-80 / 3`. -/
theorem isLeast_image_univariateObj_feasibleSet :
    IsLeast (univariateObj '' univariateNLP.feasibleSet) (-80 / 3) := by
  refine ⟨⟨2, mem_feasibleSet_univariateNLP_iff.mpr (.inl rfl), univariateObj_two⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← univariateObj_two]
  exact isMinOn_univariateObj_feasibleSet hx

/-- `x* = 2` is the unique feasible point attaining the global minimum value `-80 / 3`. -/
theorem mem_feasibleSet_and_univariateObj_eq_iff {x : ℝ} :
    x ∈ univariateNLP.feasibleSet ∧ univariateObj x = -80 / 3 ↔ x = 2 := by
  refine ⟨fun ⟨hx, hval⟩ ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne
    have hlt := univariateObj_two_lt_of_mem_feasibleSet_of_ne hx hne
    rw [univariateObj_two, hval] at hlt
    exact lt_irrefl _ hlt
  · subst hx
    exact ⟨mem_feasibleSet_univariateNLP_iff.mpr (.inl rfl), univariateObj_two⟩

end UnivariatePOP

/-! ### 2. Spurious Strict and Isolated Local Minimum at `x^{(1)} = -2` -/

section SpuriousLocalMin

/-- Smoothness (`C^n` for every `n`) of the polynomial objective `univariateObj`. -/
theorem contDiff_univariateObj {n : WithTop ℕ∞} : ContDiff ℝ n univariateObj := by
  rw [univariateObj_def]
  exact (((contDiff_id.pow 4).add (contDiff_const.mul (contDiff_id.pow 3))).sub
    (contDiff_const.mul (contDiff_id.pow 2))).sub (contDiff_const.mul contDiff_id)

/-- Smoothness (`C^n` for every `n`) of the polynomial constraint `univariateCon`. -/
theorem contDiff_univariateCon {n : WithTop ℕ∞} : ContDiff ℝ n univariateCon := by
  rw [univariateCon_def]
  exact ((contDiff_id.pow 2).sub contDiff_const).mul ((contDiff_id.pow 2).sub contDiff_const)

/-- Pointwise derivative formula `p'(x) = 4 x^3 + 2 x^2 - 16 x - 8` for `univariateObj`. -/
theorem hasDerivAt_univariateObj (x : ℝ) :
    HasDerivAt univariateObj (4 * x ^ 3 + 2 * x ^ 2 - 16 * x - 8) x := by
  rw [univariateObj_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have h2 : HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ 3) (2 * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ) using 1; ring
  have h3 : HasDerivAt (fun y : ℝ ↦ 8 * y ^ 2) (16 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (8 : ℝ) using 1; ring
  have h4 : HasDerivAt (fun y : ℝ ↦ 8 * y) 8 x := by
    simpa using (hasDerivAt_id x).const_mul (8 : ℝ)
  exact ((h1.fun_add h2).fun_sub h3).fun_sub h4

/-- Scalar derivative `deriv univariateObj x = 4 x^3 + 2 x^2 - 16 x - 8`. -/
theorem deriv_univariateObj (x : ℝ) :
    deriv univariateObj x = 4 * x ^ 3 + 2 * x ^ 2 - 16 * x - 8 :=
  (hasDerivAt_univariateObj x).deriv

/-- Vanishing first derivative `p'(-2) = 0` at `x^{(1)} = -2`. -/
theorem deriv_univariateObj_neg_two : deriv univariateObj (-2) = 0 := by
  rw [deriv_univariateObj]; norm_num

private lemma hasDerivAt_deriv_univariateObj_neg_two :
    HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3 + 2 * y ^ 2 - 16 * y - 8) 24 (-2) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3) (12 * (-2 : ℝ) ^ 2) (-2) := by
    convert (hasDerivAt_pow 3 (-2 : ℝ)).const_mul (4 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * (-2 : ℝ)) (-2) := by
    convert (hasDerivAt_pow 2 (-2 : ℝ)).const_mul (2 : ℝ) using 1; ring
  have h3 : HasDerivAt (fun y : ℝ ↦ 16 * y) 16 (-2) := by
    simpa using (hasDerivAt_id (-2 : ℝ)).const_mul (16 : ℝ)
  convert ((h1.fun_add h2).fun_sub h3).sub_const 8 using 1
  norm_num

/-- Second derivative `p''(-2) = 24` at `x^{(1)} = -2`. -/
theorem deriv_deriv_univariateObj_neg_two : deriv (deriv univariateObj) (-2) = 24 := by
  rw [funext deriv_univariateObj]
  exact hasDerivAt_deriv_univariateObj_neg_two.deriv

/-- Pointwise derivative formula `h'(x) = 4 x^3 - 10 x` for `univariateCon`. -/
theorem hasDerivAt_univariateCon (x : ℝ) :
    HasDerivAt univariateCon (4 * x ^ 3 - 10 * x) x := by
  rw [funext univariateCon_eq_quartic]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have h2 : HasDerivAt (fun y : ℝ ↦ 5 * y ^ 2) (10 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (5 : ℝ) using 1; ring
  exact (h1.fun_sub h2).add_const 4

/-- Scalar derivative `deriv univariateCon x = 4 x^3 - 10 x`. -/
theorem deriv_univariateCon (x : ℝ) :
    deriv univariateCon x = 4 * x ^ 3 - 10 * x :=
  (hasDerivAt_univariateCon x).deriv

/-- Nonzero constraint derivative `h'(-2) = -12` at `x^{(1)} = -2`. -/
theorem deriv_univariateCon_neg_two : deriv univariateCon (-2) = -12 := by
  rw [deriv_univariateCon]; norm_num

/-- Linear independence constraint qualification (`HasLICQ`) holds for `univariateNLP` at `-2`. -/
theorem hasLICQ_univariateNLP_neg_two : univariateNLP.HasLICQ (-2) := by
  rw [univariateNLP.hasLICQ_iff_forall_sum_eq_zero (-2)]
  intro μ lam _ hsum
  have heval := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hsum
  simp only [Fin.sum_univ_one, Fintype.sum_empty, add_zero, smul_apply, zero_apply,
    univariateNLP_eqCon, smul_eq_mul] at heval
  have hf1 : fderiv ℝ univariateCon (-2) 1 = -12 := by
    rw [(hasDerivAt_univariateCon (-2)).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    norm_num
  rw [hf1] at heval
  have hμ0 : μ 0 = 0 := by linarith
  exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext isEmptyElim⟩

/-- `(x, μ, λ) = (-2, 0, isEmptyElim)` is a Karush–Kuhn–Tucker point of `univariateNLP`. -/
theorem isKKTPoint_univariateNLP_neg_two :
    univariateNLP.IsKKTPoint (-2) (fun _ ↦ 0) isEmptyElim := by
  rw [univariateNLP.isKKTPoint_iff]
  refine ⟨isFeasible_univariateNLP_iff.mpr (univariateCon_eq_zero_iff.mpr (.inr (.inl rfl))),
    isEmptyElim, isEmptyElim, ?_⟩
  simp only [Fin.sum_univ_one, Fintype.sum_empty, zero_smul, sub_zero, univariateNLP_obj]
  have hd : HasDerivAt univariateObj 0 (-2) := by
    convert hasDerivAt_univariateObj (-2) using 1; norm_num
  rw [hd.hasFDerivAt.fderiv]
  ext
  simp

/-- Strict complementarity holds vacuously (no inequality constraints) for `univariateNLP` at
`x^{(1)} = -2`. -/
theorem hasStrictComplementarity_univariateNLP_neg_two :
    univariateNLP.HasStrictComplementarity (-2) isEmptyElim :=
  fun j ↦ isEmptyElim j

/-- Explicit bilinear formula `univariateNLP.lagrangianSecondDeriv (-2) 0 isEmptyElim p q =
24 * p * q` matching `p''(-2) = 24`. -/
theorem lagrangianSecondDeriv_univariateNLP_neg_two (p q : ℝ) :
    univariateNLP.lagrangianSecondDeriv (-2) (fun _ ↦ 0) isEmptyElim p q = 24 * p * q := by
  have hlag : (fun z : ℝ ↦ univariateNLP.lagrangian z (fun _ ↦ 0) isEmptyElim) = univariateObj := by
    ext z; simp
  let L : ℝ →L[ℝ] StrongDual ℝ ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hf1 : (fun y : ℝ ↦ fderiv ℝ univariateObj y) =
      L ∘ fun y : ℝ ↦ 4 * y ^ 3 + 2 * y ^ 2 - 16 * y - 8 := by
    ext y
    rw [(hasDerivAt_univariateObj y).hasFDerivAt.fderiv]
    simp [L]
  rw [univariateNLP.lagrangianSecondDeriv_apply, hlag, hf1]
  have hcomp : HasFDerivAt (L ∘ fun y : ℝ ↦ 4 * y ^ 3 + 2 * y ^ 2 - 16 * y - 8)
      (L.comp (ContinuousLinearMap.toSpanSingleton ℝ 24)) (-2) :=
    L.hasFDerivAt.comp (-2) hasDerivAt_deriv_univariateObj_neg_two.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  ring

/-- Strong second-order sufficient condition (`HasSSOSC`) holds for `univariateNLP` at `-2` with
zero multipliers. -/
theorem hasSSOSC_univariateNLP_neg_two :
    univariateNLP.HasSSOSC (-2) (fun _ ↦ 0) isEmptyElim := by
  rw [univariateNLP.hasSSOSC_iff]
  intro p _ hp
  rw [lagrangianSecondDeriv_univariateNLP_neg_two]
  nlinarith [sq_pos_of_ne_zero hp]

/-- `x^{(1)} = -2` is a strict local minimizer of `univariateObj` on `univariateNLP.feasibleSet`
by `NonlinearProgram.isStrictLocalMinOn_of_ssosc`. -/
theorem isStrictLocalMinOn_univariateNLP_neg_two :
    Optimization.IsStrictLocalMinOn univariateObj univariateNLP.feasibleSet (-2) :=
  univariateNLP.isStrictLocalMinOn_of_ssosc contDiff_univariateObj.contDiffAt
    (fun _ ↦ contDiff_univariateCon.contDiffAt) isEmptyElim isKKTPoint_univariateNLP_neg_two
    hasStrictComplementarity_univariateNLP_neg_two hasSSOSC_univariateNLP_neg_two

/-- `x^{(1)} = -2` is an isolated local minimizer of `univariateObj` on
`univariateNLP.feasibleSet` by `NonlinearProgram.isIsolatedLocalMinOn_of_ssosc`. -/
theorem isIsolatedLocalMinOn_univariateNLP_neg_two :
    Optimization.IsIsolatedLocalMinOn univariateObj univariateNLP.feasibleSet (-2) :=
  univariateNLP.isIsolatedLocalMinOn_of_ssosc contDiff_univariateObj.contDiffAt
    (fun _ ↦ contDiff_univariateCon.contDiffAt) isEmptyElim hasLICQ_univariateNLP_neg_two
    isKKTPoint_univariateNLP_neg_two hasStrictComplementarity_univariateNLP_neg_two
    hasSSOSC_univariateNLP_neg_two

/-- Although strict and isolated locally, `x^{(1)} = -2` is not a global minimizer on
`univariateNLP.feasibleSet`. -/
theorem not_isMinOn_univariateNLP_neg_two :
    ¬ IsMinOn univariateObj univariateNLP.feasibleSet (-2) := by
  intro hmin
  have hle : univariateObj (-2) ≤ univariateObj 2 :=
    hmin (mem_feasibleSet_univariateNLP_iff.mpr (.inl rfl))
  linarith [univariateObj_two_lt_neg_two]

end SpuriousLocalMin

/-! ### 3. Second-Order Semidefinite Relaxation -/

section Relaxation

/-- Degree-2 monomial lifting map $v(x) = [1, x, x^2]^\top \in \mathbb{R}^3$. -/
noncomputable def univariateLift (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1, x, x ^ 2]

lemma univariateLift_def (x : ℝ) : univariateLift x = !₂[1, x, x ^ 2] := rfl
@[simp, grind =] lemma univariateLift_ofLp_zero (x : ℝ) : (univariateLift x).ofLp 0 = 1 := rfl
@[simp, grind =] lemma univariateLift_ofLp_one (x : ℝ) : (univariateLift x).ofLp 1 = x := rfl
@[simp, grind =] lemma univariateLift_ofLp_two (x : ℝ) : (univariateLift x).ofLp 2 = x ^ 2 := rfl

/-- Reduced moment coordinate map $z(x) = [x, x^2, x^3]^\top \in \mathbb{R}^3$. -/
noncomputable def univariateCoord (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, x ^ 2, x ^ 3]

lemma univariateCoord_def (x : ℝ) : univariateCoord x = !₂[x, x ^ 2, x ^ 3] := rfl
@[simp, grind =] lemma univariateCoord_ofLp_zero (x : ℝ) : (univariateCoord x).ofLp 0 = x := rfl
@[simp, grind =] lemma univariateCoord_ofLp_one (x : ℝ) : (univariateCoord x).ofLp 1 = x ^ 2 := rfl
@[simp, grind =] lemma univariateCoord_ofLp_two (x : ℝ) : (univariateCoord x).ofLp 2 = x ^ 3 := rfl

/-- Lifted moment coordinates `univariateCoord 2 = !₂[2, 4, 8]` at `x* = 2`. -/
theorem univariateCoord_two : univariateCoord 2 = !₂[2, 4, 8] := by
  ext i; fin_cases i <;> norm_num [univariateCoord_def]

/-- Lifted moment coordinates `univariateCoord (-2) = !₂[-2, 4, -8]` at `x^{(1)} = -2`. -/
theorem univariateCoord_neg_two : univariateCoord (-2) = !₂[-2, 4, -8] := by
  ext i; fin_cases i <;> norm_num [univariateCoord_def]

/-- Affine `3 × 3` symmetric moment matrix
$X(z) = \begin{bmatrix} 1 & z_0 & z_1 \\ z_0 & z_1 & z_2 \\ z_1 & z_2 & 5 z_1 - 4 \end{bmatrix}$
in `Matrix.SymmFrobenius (Fin 3)`. -/
noncomputable def univariateMomentMat (z : EuclideanSpace ℝ (Fin 3)) :
    Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 | 1, 0 => z.ofLp 0
      | 0, 2 | 1, 1 | 2, 0 => z.ofLp 1
      | 1, 2 | 2, 1 => z.ofLp 2
      | 2, 2 => 5 * z.ofLp 1 - 4)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

lemma univariateMomentMat_def (z : EuclideanSpace ℝ (Fin 3)) :
    univariateMomentMat z =
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j : Fin 3 ↦ match i, j with
          | 0, 0 => 1
          | 0, 1 | 1, 0 => z.ofLp 0
          | 0, 2 | 1, 1 | 2, 0 => z.ofLp 1
          | 1, 2 | 2, 1 => z.ofLp 2
          | 2, 2 => 5 * z.ofLp 1 - 4)
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl) := rfl

@[simp, grind =] lemma toMatrix_univariateMomentMat_zero_zero (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 0 0 = 1 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_zero_one (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 0 1 = z.ofLp 0 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_one_zero (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 1 0 = z.ofLp 0 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_zero_two (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 0 2 = z.ofLp 1 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_one_one (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 1 1 = z.ofLp 1 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_two_zero (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 2 0 = z.ofLp 1 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_one_two (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 1 2 = z.ofLp 2 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_two_one (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 2 1 = z.ofLp 2 := rfl
@[simp, grind =] lemma toMatrix_univariateMomentMat_two_two (z : EuclideanSpace ℝ (Fin 3)) :
    (univariateMomentMat z).toMatrix 2 2 = 5 * z.ofLp 1 - 4 := rfl

/-- `univariateMomentMat` preserves affine combinations `a • z₁ + b • z₂` with `a + b = 1`. -/
theorem univariateMomentMat_affine_combo {z₁ z₂ : EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hab : a + b = 1) :
    univariateMomentMat (a • z₁ + b • z₂) =
      a • univariateMomentMat z₁ + b • univariateMomentMat z₂ := by
  ext i j
  rw [map_add, map_smul, map_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    univariateMomentMat_def, univariateMomentMat_def, univariateMomentMat_def,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    linarith

/-- Continuity of the affine moment matrix map `univariateMomentMat`. -/
theorem continuous_univariateMomentMat : Continuous univariateMomentMat := by
  let E := Matrix.SymmFrobenius.symmSingle (n := Fin 3)
  have hlin : univariateMomentMat = fun z : EuclideanSpace ℝ (Fin 3) ↦
      (E 0 0 - (4 : ℝ) • E 2 2) + z.ofLp 0 • E 0 1 +
        z.ofLp 1 • (E 0 2 + E 1 1 + (5 : ℝ) • E 2 2) + z.ofLp 2 • E 1 2 := by
    ext z i j
    rw [univariateMomentMat_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply]
    simp only [E, map_add, map_sub, map_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    fin_cases i <;> fin_cases j <;> norm_num
    linarith
  rw [hlin]
  fun_prop

/-- Linearized SDP relaxation objective $f(z) = \frac{2}{3} z_2 - 3 z_1 - 8 z_0 - 4$. -/
noncomputable def univariateRelaxObj (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 / 3 : ℝ) * z.ofLp 2 - 3 * z.ofLp 1 - 8 * z.ofLp 0 - 4

lemma univariateRelaxObj_def :
    univariateRelaxObj =
      fun z : EuclideanSpace ℝ (Fin 3) ↦
        (2 / 3 : ℝ) * z.ofLp 2 - 3 * z.ofLp 1 - 8 * z.ofLp 0 - 4 := rfl

@[simp, grind =] lemma univariateRelaxObj_apply (z : EuclideanSpace ℝ (Fin 3)) :
    univariateRelaxObj z = (2 / 3 : ℝ) * z.ofLp 2 - 3 * z.ofLp 1 - 8 * z.ofLp 0 - 4 := rfl

/-- Constant Euclidean gradient $\nabla f(z) = [-8, -3, \frac{2}{3}]^\top$ of
`univariateRelaxObj`. -/
noncomputable def univariateRelaxGrad : EuclideanSpace ℝ (Fin 3) :=
  !₂[-8, -3, 2 / 3]

lemma univariateRelaxGrad_def : univariateRelaxGrad = !₂[-8, -3, 2 / 3] := rfl
@[simp, grind =] lemma univariateRelaxGrad_ofLp_zero : univariateRelaxGrad.ofLp 0 = -8 := rfl
@[simp, grind =] lemma univariateRelaxGrad_ofLp_one : univariateRelaxGrad.ofLp 1 = -3 := rfl
@[simp, grind =] lemma univariateRelaxGrad_ofLp_two : univariateRelaxGrad.ofLp 2 = 2 / 3 := rfl

/-- Exact affine difference identity
`univariateRelaxObj z - univariateRelaxObj w = inner ℝ univariateRelaxGrad (z - w)`. -/
theorem univariateRelaxObj_sub_eq_inner (z w : EuclideanSpace ℝ (Fin 3)) :
    univariateRelaxObj z - univariateRelaxObj w =
      inner ℝ univariateRelaxGrad (z - w) := by
  rw [univariateRelaxObj_apply, univariateRelaxObj_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial,
    univariateRelaxGrad_ofLp_zero, univariateRelaxGrad_ofLp_one, univariateRelaxGrad_ofLp_two]
  ring

/-- `univariateRelaxGrad` is the exact Fréchet gradient of `univariateRelaxObj` at every `z`. -/
theorem hasGradientAt_univariateRelaxObj (z : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt univariateRelaxObj univariateRelaxGrad z := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero : (fun h : EuclideanSpace ℝ (Fin 3) ↦
      univariateRelaxObj (z + h) - univariateRelaxObj z -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) univariateRelaxGrad h) = 0 := by
    ext h
    rw [Pi.zero_apply, InnerProductSpace.toDual_apply_apply, univariateRelaxObj_sub_eq_inner,
      add_sub_cancel_left, sub_self]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- `∇ univariateRelaxObj z = univariateRelaxGrad` at every `z : EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem gradient_univariateRelaxObj (z : EuclideanSpace ℝ (Fin 3)) :
    ∇ univariateRelaxObj z = univariateRelaxGrad :=
  (hasGradientAt_univariateRelaxObj z).gradient

/-- Relaxation moment consistency: for every `x : ℝ` satisfying `univariateCon x = 0`,
`univariateMomentMat (univariateCoord x)` equals the rank-one outer product
`outerSelf (univariateLift x)`. -/
theorem univariateMomentMat_univariateCoord_eq_outerSelf {x : ℝ} (hx : univariateCon x = 0) :
    univariateMomentMat (univariateCoord x) =
      Matrix.SymmFrobenius.outerSelf (univariateLift x) := by
  have hx4 := pow_four_eq_of_univariateCon_eq_zero hx
  ext i j
  rw [univariateMomentMat_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, univariateCoord, univariateLift,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    first | ring1 | linarith

/-- Every POP-feasible point `x` (`univariateCon x = 0`) lifts into the SDP spectrahedron
`univariateMomentMat (univariateCoord x) ∈ ProperCone.psdCone (Fin 3)`. -/
theorem univariateMomentMat_univariateCoord_mem_psdCone {x : ℝ} (hx : univariateCon x = 0) :
    univariateMomentMat (univariateCoord x) ∈ ProperCone.psdCone (Fin 3) := by
  rw [univariateMomentMat_univariateCoord_eq_outerSelf hx]
  exact ProperCone.outerSelf_mem_psdCone (univariateLift x)

/-- Relaxation objective consistency: for every `x : ℝ` satisfying `univariateCon x = 0`,
`univariateRelaxObj (univariateCoord x) = univariateObj x`. -/
theorem univariateRelaxObj_univariateCoord {x : ℝ} (hx : univariateCon x = 0) :
    univariateRelaxObj (univariateCoord x) = univariateObj x := by
  have hx4 := pow_four_eq_of_univariateCon_eq_zero hx
  rw [univariateRelaxObj_apply, univariateObj_apply, univariateCoord_ofLp_zero,
    univariateCoord_ofLp_one, univariateCoord_ofLp_two, hx4]
  ring

end Relaxation

/-! ### 4. Dual Certificate, SDP Tightness, PGD Escape, and Global Optimality Certificate -/

section DualCertAndPGD

/-- Explicit positive semidefinite dual slack certificate
$S^\star = \frac{1}{3} \begin{bmatrix} 80 & -12 & -14 \\ -12 & 4 & 1 \\ -14 & 1 & 3 \end{bmatrix}$
in `Matrix.SymmFrobenius (Fin 3)`. -/
noncomputable def univariateDualCert : Matrix.SymmFrobenius (Fin 3) :=
  (1 / 3 : ℝ) • Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 80
      | 0, 1 | 1, 0 => -12
      | 0, 2 | 2, 0 => -14
      | 1, 1 => 4
      | 1, 2 | 2, 1 => 1
      | 2, 2 => 3)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

lemma univariateDualCert_def :
    univariateDualCert =
      (1 / 3 : ℝ) • Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j : Fin 3 ↦ match i, j with
          | 0, 0 => 80
          | 0, 1 | 1, 0 => -12
          | 0, 2 | 2, 0 => -14
          | 1, 1 => 4
          | 1, 2 | 2, 1 => 1
          | 2, 2 => 3)
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl) := rfl

/-- Exact sum-of-squares decomposition of the quadratic form of `univariateDualCert`:
`3 * (v ⬝ᵥ univariateDualCert.toMatrix *ᵥ v) = 3 * (v 2 + (1/3) * v 1 - (14/3) * v 0) ^ 2 +
(11/3) * (v 1 - 2 * v 0) ^ 2`. -/
theorem three_mul_dotProduct_univariateDualCert (v : Fin 3 → ℝ) :
    3 * (v ⬝ᵥ (univariateDualCert.toMatrix *ᵥ v)) =
      3 * (v 2 + (1 / 3 : ℝ) * v 1 - (14 / 3 : ℝ) * v 0) ^ 2 +
        (11 / 3 : ℝ) * (v 1 - 2 * v 0) ^ 2 := by
  rw [univariateDualCert_def]
  simp only [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- The dual certificate matrix `univariateDualCert` belongs to `ProperCone.psdCone (Fin 3)`. -/
theorem univariateDualCert_mem_psdCone :
    univariateDualCert ∈ ProperCone.psdCone (Fin 3) := by
  rw [ProperCone.mem_psdCone_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    univariateDualCert.isHermitian_toMatrix fun v ↦ ?_
  rw [star_trivial]
  have hsos := three_mul_dotProduct_univariateDualCert v
  have hnn : 0 ≤ 3 * (v 2 + (1 / 3 : ℝ) * v 1 - (14 / 3 : ℝ) * v 0) ^ 2 +
      (11 / 3 : ℝ) * (v 1 - 2 * v 0) ^ 2 := by positivity
  linarith

/-- Exact Frobenius pairing identity
`inner ℝ univariateDualCert (univariateMomentMat z) = univariateRelaxObj z - (-80 / 3)`. -/
theorem inner_univariateDualCert_univariateMomentMat (z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ univariateDualCert (univariateMomentMat z) =
      univariateRelaxObj z - (-80 / 3) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, univariateDualCert_def, univariateRelaxObj_apply]
  simp only [Fin.sum_univ_three, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, toMatrix_univariateMomentMat_zero_zero,
    toMatrix_univariateMomentMat_zero_one, toMatrix_univariateMomentMat_one_zero,
    toMatrix_univariateMomentMat_zero_two, toMatrix_univariateMomentMat_one_one,
    toMatrix_univariateMomentMat_two_zero, toMatrix_univariateMomentMat_one_two,
    toMatrix_univariateMomentMat_two_one, toMatrix_univariateMomentMat_two_two]
  ring

/-- At `z* = !₂[2, 4, 8]`, `univariateMomentMat !₂[2, 4, 8]` equals the rank-one outer product
`outerSelf (univariateLift 2)`. -/
theorem univariateMomentMat_opt_eq_outerSelf :
    univariateMomentMat !₂[2, 4, 8] = Matrix.SymmFrobenius.outerSelf (univariateLift 2) := by
  rw [← univariateCoord_two]
  exact univariateMomentMat_univariateCoord_eq_outerSelf (univariateCon_eq_zero_iff.mpr (.inl rfl))

/-- `z* = !₂[2, 4, 8]` lies in the SDP spectrahedron. -/
theorem univariateMomentMat_opt_mem_psdCone :
    univariateMomentMat !₂[2, 4, 8] ∈ ProperCone.psdCone (Fin 3) := by
  rw [univariateMomentMat_opt_eq_outerSelf]
  exact ProperCone.outerSelf_mem_psdCone (univariateLift 2)

/-- `z^{(1)} = !₂[-2, 4, -8]` lies in the SDP spectrahedron and has moment matrix
`outerSelf (univariateLift (-2))`. -/
theorem univariateMomentMat_spurious_eq_outerSelf :
    univariateMomentMat !₂[-2, 4, -8] = Matrix.SymmFrobenius.outerSelf (univariateLift (-2)) := by
  rw [← univariateCoord_neg_two]
  exact univariateMomentMat_univariateCoord_eq_outerSelf
    (univariateCon_eq_zero_iff.mpr (.inr (.inl rfl)))

/-- `z^{(1)} = !₂[-2, 4, -8]` belongs to the SDP spectrahedron. -/
theorem univariateMomentMat_spurious_mem_psdCone :
    univariateMomentMat !₂[-2, 4, -8] ∈ ProperCone.psdCone (Fin 3) := by
  rw [univariateMomentMat_spurious_eq_outerSelf]
  exact ProperCone.outerSelf_mem_psdCone (univariateLift (-2))

/-- Relaxation objective value `f(2, 4, 8) = -80 / 3` at `z* = !₂[2, 4, 8]`. -/
theorem univariateRelaxObj_opt :
    univariateRelaxObj !₂[2, 4, 8] = -80 / 3 := by
  rw [← univariateCoord_two,
    univariateRelaxObj_univariateCoord (univariateCon_eq_zero_iff.mpr (.inl rfl)),
    univariateObj_two]

/-- Relaxation objective value `f(-2, 4, -8) = -16 / 3` at `z^{(1)} = !₂[-2, 4, -8]`. -/
theorem univariateRelaxObj_spurious :
    univariateRelaxObj !₂[-2, 4, -8] = -16 / 3 := by
  rw [← univariateCoord_neg_two,
    univariateRelaxObj_univariateCoord (univariateCon_eq_zero_iff.mpr (.inr (.inl rfl))),
    univariateObj_neg_two]

/-- Exact SDP lower bound: `-80 / 3 ≤ univariateRelaxObj z` for every `z` in the spectrahedron
`{z | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}`. -/
theorem neg_eighty_div_three_le_univariateRelaxObj {z : EuclideanSpace ℝ (Fin 3)}
    (hz : univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)) :
    -80 / 3 ≤ univariateRelaxObj z := by
  have hnn := ProperCone.inner_nonneg_of_mem_psdCone univariateDualCert_mem_psdCone hz
  rw [inner_univariateDualCert_univariateMomentMat] at hnn
  linarith

/-- Unique attainment on the spectrahedron: for `z` satisfying
`univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)`, `univariateRelaxObj z = -80 / 3` holds if and
only if `z = !₂[2, 4, 8]`. -/
theorem univariateRelaxObj_eq_neg_eighty_div_three_iff {z : EuclideanSpace ℝ (Fin 3)}
    (hz : univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)) :
    univariateRelaxObj z = -80 / 3 ↔ z = !₂[2, 4, 8] := by
  refine ⟨fun hval ↦ ?_, fun h ↦ by rw [h, univariateRelaxObj_opt]⟩
  have hinner : inner ℝ univariateDualCert (univariateMomentMat z) = 0 := by
    rw [inner_univariateDualCert_univariateMomentMat, hval]; ring
  have hmul : univariateDualCert.toMatrix * (univariateMomentMat z).toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      univariateDualCert_mem_psdCone hz).mp hinner
  have h10 := congrFun (congrFun hmul 1) 0
  have h20 := congrFun (congrFun hmul 2) 0
  have h21 := congrFun (congrFun hmul 2) 1
  simp only [univariateDualCert_def, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.zero_apply, toMatrix_univariateMomentMat_zero_zero,
    toMatrix_univariateMomentMat_one_zero, toMatrix_univariateMomentMat_two_zero,
    toMatrix_univariateMomentMat_zero_one, toMatrix_univariateMomentMat_one_one,
    toMatrix_univariateMomentMat_two_one] at h10 h20 h21
  have hz0 : z.ofLp 0 = 2 := by linarith
  have hz1 : z.ofLp 1 = 4 := by linarith
  have hz2 : z.ofLp 2 = 8 := by linarith
  ext i
  fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2

/-- Joint feasibility-and-value uniqueness: `z` lies in the spectrahedron with
`univariateRelaxObj z = -80 / 3` if and only if `z = !₂[2, 4, 8]`. -/
theorem mem_psdCone_and_univariateRelaxObj_eq_iff {z : EuclideanSpace ℝ (Fin 3)} :
    univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) ∧ univariateRelaxObj z = -80 / 3 ↔
      z = !₂[2, 4, 8] :=
  ⟨fun ⟨hz, hval⟩ ↦ (univariateRelaxObj_eq_neg_eighty_div_three_iff hz).mp hval,
    fun h ↦ h ▸ ⟨univariateMomentMat_opt_mem_psdCone, univariateRelaxObj_opt⟩⟩

/-- Exact SDP tightness: the minimum value of `univariateRelaxObj` on the spectrahedron equals the
POP global minimum value `-80 / 3`. -/
theorem isLeast_image_univariateRelaxObj_spectrahedron :
    IsLeast (univariateRelaxObj '' {z | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)})
      (-80 / 3) := by
  refine ⟨⟨!₂[2, 4, 8], univariateMomentMat_opt_mem_psdCone, univariateRelaxObj_opt⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact neg_eighty_div_three_le_univariateRelaxObj hz

/-- Convexity of the SDP spectrahedron
`{z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}`. -/
theorem convex_setOf_univariateMomentMat_mem_psdCone :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 3) |
      univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change univariateMomentMat (a • z₁ + b • z₂) ∈ ProperCone.psdCone (Fin 3)
  rw [univariateMomentMat_affine_combo hab]
  exact (ProperCone.psdCone (Fin 3)).convex hz₁ hz₂ ha hb hab

/-- Closedness of the SDP spectrahedron
`{z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}`. -/
theorem isClosed_setOf_univariateMomentMat_mem_psdCone :
    IsClosed {z : EuclideanSpace ℝ (Fin 3) |
      univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)} :=
  (ProperCone.psdCone (Fin 3)).isClosed.preimage continuous_univariateMomentMat

/-- Nonemptiness of the SDP spectrahedron, together with a negative witness `0` outside the
spectrahedron (`(univariateMomentMat 0).toMatrix 2 2 = -4 < 0`). -/
theorem nonempty_and_zero_notMem_spectrahedron :
    ({z : EuclideanSpace ℝ (Fin 3) |
        univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∉
        {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)} := by
  refine ⟨⟨!₂[2, 4, 8], univariateMomentMat_opt_mem_psdCone⟩, fun h0 ↦ ?_⟩
  rw [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff] at h0
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hnn := h0.dotProduct_mulVec_nonneg e₂
  rw [star_trivial] at hnn
  simp only [e₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
    zero_add, toMatrix_univariateMomentMat_two_two, WithLp.ofLp_zero, Pi.zero_apply] at hnn
  norm_num at hnn

/-- Every trial point `u : EuclideanSpace ℝ (Fin 3)` admits a unique Euclidean closest-point
projection onto `{z | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}`. -/
theorem hasUniqueNearestPoint_univariateSpectrahedron (u : EuclideanSpace ℝ (Fin 3)) :
    Metric.HasUniqueNearestPoint
      {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)} u := by
  rw [← Metric.mem_unpSet_iff,
    Metric.unpSet_eq_univ_of_isClosed_convex nonempty_and_zero_notMem_spectrahedron.1
      isClosed_setOf_univariateMomentMat_mem_psdCone convex_setOf_univariateMomentMat_mem_psdCone]
  trivial

private lemma mem_metricProjSet_spectrahedron_iff_inner_le_zero
    {u zBar : EuclideanSpace ℝ (Fin 3)} :
    zBar ∈ Metric.metricProjSet
        {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)} u ↔
      univariateMomentMat zBar ∈ ProperCone.psdCone (Fin 3) ∧
        ∀ z, univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) →
          inner ℝ (u - zBar) (z - zBar) ≤ 0 := by
  rw [Metric.mem_metricProjSet_iff_inner_le_norm_sq]
  refine and_congr_right fun hzBar ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · by_contra! hpos
    have hne : z - zBar ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
    have hnsq : 0 < ‖z - zBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let t : ℝ := min 1 (inner ℝ (u - zBar) (z - zBar) / ‖z - zBar‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hnsq)
    have ht_le : t ≤ 1 := min_le_left _ _
    have hqt : univariateMomentMat ((1 - t) • zBar + t • z) ∈ ProperCone.psdCone (Fin 3) :=
      convex_setOf_univariateMomentMat_mem_psdCone hzBar hz (sub_nonneg.mpr ht_le) ht_pos.le
        (sub_add_cancel 1 t)
    have hbd := h ((1 - t) • zBar + t • z) hqt
    have hdiff : (1 - t) • zBar + t • z - zBar = t • (z - zBar) := by
      rw [sub_smul, one_smul]; module
    rw [hdiff, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hbd
    have ht_mul : t * ‖z - zBar‖ ^ 2 ≤ inner ℝ (u - zBar) (z - zBar) :=
      (le_div_iff₀ hnsq).mp (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left ht_mul ht_pos.le, mul_pos ht_pos hpos]
  · linarith [h z hz, sq_nonneg ‖z - zBar‖]

/-- Unconstrained gradient descent trial step $z_+(\sigma) = z - \sigma \nabla f(z)$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def univariateTrial (z : EuclideanSpace ℝ (Fin 3)) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  z - σ • univariateRelaxGrad

lemma univariateTrial_def (z : EuclideanSpace ℝ (Fin 3)) (σ : ℝ) :
    univariateTrial z σ = z - σ • univariateRelaxGrad := rfl

@[simp, grind =] lemma univariateTrial_ofLp_apply (z : EuclideanSpace ℝ (Fin 3)) (σ : ℝ)
    (i : Fin 3) :
    (univariateTrial z σ).ofLp i = z.ofLp i - σ * univariateRelaxGrad.ofLp i := rfl

/-- Explicit trial point formula $z_+^{(1)}(\sigma) = [-2 + 8\sigma, 4 + 3\sigma, -8 - \frac{2}{3}
\sigma]^\top$ from `z^{(1)} = !₂[-2, 4, -8]`. -/
theorem univariateTrial_neg_two_four_neg_eight (σ : ℝ) :
    univariateTrial !₂[-2, 4, -8] σ = !₂[-2 + 8 * σ, 4 + 3 * σ, -8 - (2 / 3 : ℝ) * σ] := by
  ext i
  rw [univariateTrial_ofLp_apply, univariateRelaxGrad_def]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

/-- At step size `σ = 5`, `univariateTrial !₂[-2, 4, -8] 5 = !₂[38, 19, -34 / 3]`. -/
theorem univariateTrial_neg_two_four_neg_eight_five :
    univariateTrial !₂[-2, 4, -8] 5 = !₂[38, 19, -34 / 3] := by
  rw [univariateTrial_neg_two_four_neg_eight]
  ext i; fin_cases i <;> norm_num

/-- Quantitative projected gradient descent inequality from any feasible `z₀` in the spectrahedron:
for `σ > 0` and any Euclidean closest-point projection `zBar` of `univariateTrial z₀ σ`,
`univariateRelaxObj zBar + ‖zBar - z₀‖ ^ 2 / σ ≤ univariateRelaxObj z₀`. -/
theorem univariateRelaxObj_add_norm_sq_div_le_of_mem_metricProjSet
    {z₀ zBar : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
    (hz₀ : univariateMomentMat z₀ ∈ ProperCone.psdCone (Fin 3)) (hσ : 0 < σ)
    (hzBar : zBar ∈ Metric.metricProjSet
      {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}
      (univariateTrial z₀ σ)) :
    univariateRelaxObj zBar + ‖zBar - z₀‖ ^ 2 / σ ≤ univariateRelaxObj z₀ := by
  have hvi := (mem_metricProjSet_spectrahedron_iff_inner_le_zero.mp hzBar).2 z₀ hz₀
  have hexp : inner ℝ (univariateTrial z₀ σ - zBar) (z₀ - zBar) =
      ‖zBar - z₀‖ ^ 2 - σ * (univariateRelaxObj z₀ - univariateRelaxObj zBar) := by
    rw [univariateTrial_def, show z₀ - σ • univariateRelaxGrad - zBar =
      (z₀ - zBar) - σ • univariateRelaxGrad by abel, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_sub_rev,
      univariateRelaxObj_sub_eq_inner z₀ zBar]
  rw [hexp] at hvi
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hσ]
  linarith

/-- **Projected gradient escape from `z^{(1)} = !₂[-2, 4, -8]`**: for every step size `σ > 0` and
every Euclidean closest-point projection `zBar` of `univariateTrial !₂[-2, 4, -8] σ` onto the
spectrahedron, `univariateRelaxObj zBar < univariateRelaxObj !₂[-2, 4, -8]` and
`zBar ≠ !₂[-2, 4, -8]`. -/
theorem univariateRelaxObj_lt_of_mem_metricProjSet_spurious {σ : ℝ} (hσ : 0 < σ)
    {zBar : EuclideanSpace ℝ (Fin 3)}
    (hzBar : zBar ∈ Metric.metricProjSet
      {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}
      (univariateTrial !₂[-2, 4, -8] σ)) :
    univariateRelaxObj zBar < univariateRelaxObj !₂[-2, 4, -8] ∧ zBar ≠ !₂[-2, 4, -8] := by
  have hne : zBar ≠ !₂[-2, 4, -8] := by
    rintro rfl
    have hvi := (mem_metricProjSet_spectrahedron_iff_inner_le_zero.mp hzBar).2 !₂[2, 4, 8]
      univariateMomentMat_opt_mem_psdCone
    rw [univariateTrial_def, sub_sub_cancel_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, ← univariateRelaxObj_sub_eq_inner, univariateRelaxObj_opt,
      univariateRelaxObj_spurious] at hvi
    nlinarith
  have hdesc := univariateRelaxObj_add_norm_sq_div_le_of_mem_metricProjSet
    univariateMomentMat_spurious_mem_psdCone hσ hzBar
  have hpos : 0 < ‖zBar - !₂[-2, 4, -8]‖ ^ 2 / σ :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) hσ
  exact ⟨by linarith, hne⟩

/-- Unwrapped norm-minimization form of projected gradient escape from `z^{(1)} = !₂[-2, 4, -8]`
for every `σ > 0`. -/
theorem univariateRelaxObj_lt_of_closest_point_spurious {σ : ℝ} (hσ : 0 < σ)
    {zBar : EuclideanSpace ℝ (Fin 3)}
    (hzBar : univariateMomentMat zBar ∈ ProperCone.psdCone (Fin 3))
    (hproj : ∀ z : EuclideanSpace ℝ (Fin 3),
      univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) →
        ‖univariateTrial !₂[-2, 4, -8] σ - zBar‖ ≤ ‖univariateTrial !₂[-2, 4, -8] σ - z‖) :
    univariateRelaxObj zBar < univariateRelaxObj !₂[-2, 4, -8] :=
  (univariateRelaxObj_lt_of_mem_metricProjSet_spurious hσ
    (Metric.mem_metricProjSet_iff_norm.mpr ⟨hzBar, hproj⟩)).1

/-- First-order variational inequality `0 ≤ inner ℝ univariateRelaxGrad (z - !₂[2, 4, 8])` across
the entire spectrahedron. -/
theorem inner_univariateRelaxGrad_sub_nonneg {z : EuclideanSpace ℝ (Fin 3)}
    (hz : univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)) :
    0 ≤ inner ℝ univariateRelaxGrad (z - !₂[2, 4, 8]) := by
  rw [← univariateRelaxObj_sub_eq_inner, univariateRelaxObj_opt]
  linarith [neg_eighty_div_three_le_univariateRelaxObj hz]

/-- For every `σ > 0`, `z* = !₂[2, 4, 8]` is the unique Euclidean closest-point projection of
`univariateTrial !₂[2, 4, 8] σ` onto `{z | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}`. -/
theorem metricProjSet_univariateTrial_opt {σ : ℝ} (hσ : 0 < σ) :
    Metric.metricProjSet
      {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}
      (univariateTrial !₂[2, 4, 8] σ) = {!₂[2, 4, 8]} := by
  have hmem : !₂[2, 4, 8] ∈ Metric.metricProjSet
      {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}
      (univariateTrial !₂[2, 4, 8] σ) := by
    rw [mem_metricProjSet_spectrahedron_iff_inner_le_zero]
    refine ⟨univariateMomentMat_opt_mem_psdCone, fun z hz ↦ ?_⟩
    rw [univariateTrial_def, sub_sub_cancel_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real]
    nlinarith [inner_univariateRelaxGrad_sub_nonneg hz]
  obtain ⟨p, _, huniq⟩ := Metric.hasUniqueNearestPoint_iff.mp
    (hasUniqueNearestPoint_univariateSpectrahedron (univariateTrial !₂[2, 4, 8] σ))
  ext zBar
  rw [Set.mem_singleton_iff]
  exact ⟨fun hzBar ↦ (huniq zBar hzBar).trans (huniq !₂[2, 4, 8] hmem).symm,
    fun h ↦ h ▸ hmem⟩

/-- Pointwise characterization of the Euclidean closest-point projection of
`univariateTrial !₂[2, 4, 8] σ` (`σ > 0`) onto the spectrahedron as `zBar = !₂[2, 4, 8]`. -/
theorem mem_metricProjSet_univariateTrial_opt_iff {σ : ℝ} (hσ : 0 < σ)
    {zBar : EuclideanSpace ℝ (Fin 3)} :
    zBar ∈ Metric.metricProjSet
        {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}
        (univariateTrial !₂[2, 4, 8] σ) ↔
      zBar = !₂[2, 4, 8] := by
  rw [metricProjSet_univariateTrial_opt hσ, Set.mem_singleton_iff]

/-- **Lift-and-certify global optimality theorem**: if `x ∈ univariateNLP.feasibleSet` lifts to a
fixed point `univariateCoord x` of Euclidean projected gradient descent on the spectrahedron for
some `σ > 0`, then `x` globally minimizes `univariateObj` on `univariateNLP.feasibleSet` and
`x = 2`. -/
theorem isMinOn_univariateObj_of_pgd_fixed_point {x σ : ℝ}
    (hx : x ∈ univariateNLP.feasibleSet) (hσ : 0 < σ)
    (hfix : univariateCoord x ∈ Metric.metricProjSet
      {z : EuclideanSpace ℝ (Fin 3) | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}
      (univariateTrial (univariateCoord x) σ)) :
    IsMinOn univariateObj univariateNLP.feasibleSet x ∧ x = 2 := by
  have hvi := (mem_metricProjSet_spectrahedron_iff_inner_le_zero.mp hfix).2
  have hmin : IsMinOn univariateObj univariateNLP.feasibleSet x := by
    intro y hy
    change univariateObj x ≤ univariateObj y
    have hxc : univariateCon x = 0 :=
      isFeasible_univariateNLP_iff.mp (univariateNLP.mem_feasibleSet_iff.mp hx)
    have hyc : univariateCon y = 0 :=
      isFeasible_univariateNLP_iff.mp (univariateNLP.mem_feasibleSet_iff.mp hy)
    have hle := hvi (univariateCoord y) (univariateMomentMat_univariateCoord_mem_psdCone hyc)
    rw [univariateTrial_def, sub_sub_cancel_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, ← univariateRelaxObj_sub_eq_inner,
      univariateRelaxObj_univariateCoord hyc, univariateRelaxObj_univariateCoord hxc] at hle
    have hmul : 0 ≤ σ * (univariateObj y - univariateObj x) := neg_nonpos.mp hle
    linarith [nonneg_of_mul_nonneg_right hmul hσ]
  have heq : univariateObj x = -80 / 3 := le_antisymm
    (by
      have h2 : univariateObj x ≤ univariateObj 2 :=
        hmin (mem_feasibleSet_univariateNLP_iff.mpr (.inl rfl))
      rwa [univariateObj_two] at h2)
    (by
      have h2 : univariateObj 2 ≤ univariateObj x := isMinOn_univariateObj_feasibleSet hx
      rwa [univariateObj_two] at h2)
  exact ⟨hmin, mem_feasibleSet_and_univariateObj_eq_iff.mp ⟨hx, heq⟩⟩

/-- Scaled Euclidean inner-product identity for the Frobenius inner product of moment-matrix
differences:
`inner ℝ (univariateMomentMat u - univariateMomentMat v)
  (univariateMomentMat w - univariateMomentMat v) =
  2 * (u_0 - v_0) * (w_0 - v_0) + 28 * (u_1 - v_1) * (w_1 - v_1) + 2 * (u_2 - v_2) * (w_2 - v_2)`.
-/
theorem inner_univariateMomentMat_sub (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (univariateMomentMat u - univariateMomentMat v)
        (univariateMomentMat w - univariateMomentMat v) =
      2 * (u.ofLp 0 - v.ofLp 0) * (w.ofLp 0 - v.ofLp 0) +
        28 * (u.ofLp 1 - v.ofLp 1) * (w.ofLp 1 - v.ofLp 1) +
        2 * (u.ofLp 2 - v.ofLp 2) * (w.ofLp 2 - v.ofLp 2) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Fin.sum_univ_three, map_sub, Matrix.sub_apply,
    toMatrix_univariateMomentMat_zero_zero, toMatrix_univariateMomentMat_zero_one,
    toMatrix_univariateMomentMat_one_zero, toMatrix_univariateMomentMat_zero_two,
    toMatrix_univariateMomentMat_one_one, toMatrix_univariateMomentMat_two_zero,
    toMatrix_univariateMomentMat_one_two, toMatrix_univariateMomentMat_two_one,
    toMatrix_univariateMomentMat_two_two]
  ring

/-- Injectivity of the affine moment matrix map `univariateMomentMat`. -/
theorem univariateMomentMat_injective : Function.Injective univariateMomentMat := by
  intro u v h
  ext i
  fin_cases i
  · simpa using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) 0) 1
  · simpa using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) 1) 1
  · simpa using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) 1) 2

/-- Variational inequality for Frobenius closest-point projection
`min_{z : X(z) ⪰ 0} ‖X(z) - X(u)‖_F^2` onto the spectrahedron. -/
theorem frobenius_closest_spectrahedron_iff {u zBar : EuclideanSpace ℝ (Fin 3)}
    (hzBar : univariateMomentMat zBar ∈ ProperCone.psdCone (Fin 3)) :
    (∀ z, univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) →
        ‖univariateMomentMat u - univariateMomentMat zBar‖ ≤
          ‖univariateMomentMat u - univariateMomentMat z‖) ↔
      ∀ z, univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) →
        inner ℝ (univariateMomentMat u - univariateMomentMat zBar)
          (univariateMomentMat z - univariateMomentMat zBar) ≤ 0 := by
  let SX : Set (Matrix.SymmFrobenius (Fin 3)) :=
    univariateMomentMat '' {z | univariateMomentMat z ∈ ProperCone.psdCone (Fin 3)}
  have hconv : Convex ℝ SX := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    exact ⟨a • z₁ + b • z₂, convex_setOf_univariateMomentMat_mem_psdCone hz₁ hz₂ ha hb hab,
      univariateMomentMat_affine_combo hab⟩
  have hmem : univariateMomentMat zBar ∈ SX := ⟨zBar, hzBar, rfl⟩
  have hmp := Metric.mem_metricProjSet_iff_inner_le_norm_sq (S := SX)
    (x := univariateMomentMat u) (p := univariateMomentMat zBar)
  rw [Metric.mem_metricProjSet_iff_norm] at hmp
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hbd_all := (hmp.mp ⟨hmem, by rintro _ ⟨w, hw, rfl⟩; exact h w hw⟩).2
    by_contra! hpos
    set d := univariateMomentMat z - univariateMomentMat zBar
    have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
    have hnsq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    let t : ℝ := min 1 (inner ℝ (univariateMomentMat u - univariateMomentMat zBar) d / ‖d‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hnsq)
    have ht_le : t ≤ 1 := min_le_left _ _
    have hqt : (1 - t) • univariateMomentMat zBar + t • univariateMomentMat z ∈ SX :=
      hconv hmem ⟨z, hz, rfl⟩ (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hbd := hbd_all _ hqt
    have hdiff : (1 - t) • univariateMomentMat zBar + t • univariateMomentMat z -
        univariateMomentMat zBar = t • d := by
      dsimp only [d]; rw [sub_smul, one_smul]; module
    rw [hdiff, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hbd
    have ht_mul : t * ‖d‖ ^ 2 ≤ inner ℝ (univariateMomentMat u - univariateMomentMat zBar) d :=
      (le_div_iff₀ hnsq).mp (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left ht_mul ht_pos.le, mul_pos ht_pos hpos]
  · refine (hmp.mpr ⟨hmem, ?_⟩).2 (univariateMomentMat z) ⟨z, hz, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    linarith [h w hw, sq_nonneg ‖univariateMomentMat w - univariateMomentMat zBar‖]

/-- **Frobenius-norm projected gradient escape from `z^{(1)} = !₂[-2, 4, -8]`**: for every `σ > 0`,
any solution `zBar` of `min_{z : X(z) ⪰ 0} ‖X(u) - X(z)‖_F` at `u = univariateTrial !₂[-2, 4, -8] σ`
strictly leaves the lifted spurious local minimum (`zBar ≠ !₂[-2, 4, -8]`). -/
theorem ne_spurious_of_frobenius_closest_univariateTrial {σ : ℝ} (hσ : 0 < σ)
    {zBar : EuclideanSpace ℝ (Fin 3)}
    (hzBar : univariateMomentMat zBar ∈ ProperCone.psdCone (Fin 3))
    (hproj : ∀ z, univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) →
      ‖univariateMomentMat (univariateTrial !₂[-2, 4, -8] σ) - univariateMomentMat zBar‖ ≤
        ‖univariateMomentMat (univariateTrial !₂[-2, 4, -8] σ) - univariateMomentMat z‖) :
    zBar ≠ !₂[-2, 4, -8] := by
  rintro rfl
  have hvi := (frobenius_closest_spectrahedron_iff hzBar).mp hproj !₂[2, 4, 8]
    univariateMomentMat_opt_mem_psdCone
  rw [inner_univariateMomentMat_sub, univariateTrial_neg_two_four_neg_eight] at hvi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hvi
  linarith

/-- For every `σ > 0`, `z* = !₂[2, 4, 8]` is the unique Frobenius-norm closest point on the
spectrahedron to the Gram-weighted trial point
`!₂[2 + 4 * σ, 4 + (3 / 28) * σ, 8 - (1 / 3) * σ]`. -/
theorem frobenius_closest_weighted_trial_opt_iff {σ : ℝ} (hσ : 0 < σ)
    {zBar : EuclideanSpace ℝ (Fin 3)} :
    (univariateMomentMat zBar ∈ ProperCone.psdCone (Fin 3) ∧
      ∀ z, univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) →
        ‖univariateMomentMat !₂[2 + 4 * σ, 4 + (3 / 28 : ℝ) * σ, 8 - (1 / 3 : ℝ) * σ] -
            univariateMomentMat zBar‖ ≤
          ‖univariateMomentMat !₂[2 + 4 * σ, 4 + (3 / 28 : ℝ) * σ, 8 - (1 / 3 : ℝ) * σ] -
            univariateMomentMat z‖) ↔
      zBar = !₂[2, 4, 8] := by
  let u : EuclideanSpace ℝ (Fin 3) := !₂[2 + 4 * σ, 4 + (3 / 28 : ℝ) * σ, 8 - (1 / 3 : ℝ) * σ]
  have hopt_vi : ∀ z, univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) →
      inner ℝ (univariateMomentMat u - univariateMomentMat !₂[2, 4, 8])
        (univariateMomentMat z - univariateMomentMat !₂[2, 4, 8]) ≤ 0 := by
    intro z hz
    have hgrad := inner_univariateRelaxGrad_sub_nonneg hz
    rw [inner_univariateMomentMat_sub]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hgrad
    simp only [u, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial,
      univariateRelaxGrad_ofLp_zero, univariateRelaxGrad_ofLp_one, univariateRelaxGrad_ofLp_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hgrad ⊢
    nlinarith
  refine ⟨fun ⟨hzBar, hproj⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hvi1 := (frobenius_closest_spectrahedron_iff hzBar).mp hproj !₂[2, 4, 8]
      univariateMomentMat_opt_mem_psdCone
    have hvi2 := hopt_vi zBar hzBar
    set d := univariateMomentMat zBar - univariateMomentMat !₂[2, 4, 8]
    rw [show univariateMomentMat !₂[2, 4, 8] - univariateMomentMat zBar = -d by
      dsimp only [d]; abel, inner_neg_right] at hvi1
    have hsq : ‖d‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hsub : d = (univariateMomentMat u - univariateMomentMat !₂[2, 4, 8]) -
          (univariateMomentMat u - univariateMomentMat zBar) := by dsimp only [d]; abel
      rw [hsub, inner_sub_left, ← hsub]
      linarith
    have hd0 : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    exact univariateMomentMat_injective (sub_eq_zero.mp hd0)
  · subst h
    exact ⟨univariateMomentMat_opt_mem_psdCone,
      (frobenius_closest_spectrahedron_iff univariateMomentMat_opt_mem_psdCone).mpr hopt_vi⟩

end DualCertAndPGD

/-! ### 5. Standard-Form SDP Equivalence and `IsSdpKKT` Optimality -/

section StandardFormSDP

/-- Three-constraint symmetric matrix family `univariateSdpA : Fin 3 → Matrix.SymmFrobenius (Fin 3)`
enforcing $X_{00} = 1$, Hankel consistency $2 X_{02} - 2 X_{11} = 0$, and the linearized quartic
constraint $X_{22} - 5 X_{11} = -4$. -/
noncomputable def univariateSdpA : Fin 3 → Matrix.SymmFrobenius (Fin 3)
  | 0 => Matrix.SymmFrobenius.symmSingle 0 0
  | 1 => Matrix.SymmFrobenius.symmSingle 0 2 - (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1
  | 2 => Matrix.SymmFrobenius.symmSingle 2 2 - (5 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1

lemma univariateSdpA_def :
    univariateSdpA = fun i : Fin 3 ↦ match i with
      | 0 => Matrix.SymmFrobenius.symmSingle 0 0
      | 1 => Matrix.SymmFrobenius.symmSingle 0 2 - (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1
      | 2 => Matrix.SymmFrobenius.symmSingle 2 2 - (5 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 :=
  rfl

@[simp, grind =] lemma univariateSdpA_zero :
    univariateSdpA 0 = Matrix.SymmFrobenius.symmSingle 0 0 := rfl
@[simp, grind =] lemma univariateSdpA_one :
    univariateSdpA 1 =
      Matrix.SymmFrobenius.symmSingle 0 2 - (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 := rfl
@[simp, grind =] lemma univariateSdpA_two :
    univariateSdpA 2 =
      Matrix.SymmFrobenius.symmSingle 2 2 - (5 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 := rfl

/-- Standard-form SDP right-hand side `b = !₂[1, 0, -4]`. -/
noncomputable def univariateSdpB : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, -4]

lemma univariateSdpB_def : univariateSdpB = !₂[1, 0, -4] := rfl
@[simp, grind =] lemma univariateSdpB_ofLp_zero : univariateSdpB.ofLp 0 = 1 := rfl
@[simp, grind =] lemma univariateSdpB_ofLp_one : univariateSdpB.ofLp 1 = 0 := rfl
@[simp, grind =] lemma univariateSdpB_ofLp_two : univariateSdpB.ofLp 2 = -4 := rfl

/-- Standard-form SDP symmetric cost matrix
$C = \begin{bmatrix} 0 & -4 & 0 \\ -4 & -8 & \frac{1}{3} \\ 0 & \frac{1}{3} & 1 \end{bmatrix}$
representing $p(x) = x^4 + \frac{2}{3} x^3 - 8 x^2 - 8 x$. -/
noncomputable def univariateSdpC : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 | 0, 2 | 2, 0 => 0
      | 0, 1 | 1, 0 => -4
      | 1, 1 => -8
      | 1, 2 | 2, 1 => 1 / 3
      | 2, 2 => 1)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

lemma univariateSdpC_def :
    univariateSdpC =
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j : Fin 3 ↦ match i, j with
          | 0, 0 | 0, 2 | 2, 0 => 0
          | 0, 1 | 1, 0 => -4
          | 1, 1 => -8
          | 1, 2 | 2, 1 => 1 / 3
          | 2, 2 => 1)
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl) := rfl

/-- Optimal dual multiplier `y* = !₂[-80 / 3, 14 / 3, 0]` for the standard-form univariate SDP. -/
noncomputable def univariateSdpYStar : EuclideanSpace ℝ (Fin 3) := !₂[-80 / 3, 14 / 3, 0]

lemma univariateSdpYStar_def : univariateSdpYStar = !₂[-80 / 3, 14 / 3, 0] := rfl
@[simp, grind =] lemma univariateSdpYStar_ofLp_zero : univariateSdpYStar.ofLp 0 = -80 / 3 := rfl
@[simp, grind =] lemma univariateSdpYStar_ofLp_one : univariateSdpYStar.ofLp 1 = 14 / 3 := rfl
@[simp, grind =] lemma univariateSdpYStar_ofLp_two : univariateSdpYStar.ofLp 2 = 0 := rfl

/-- Every affine moment matrix `univariateMomentMat z` satisfies the linear constraints
`sdpConstraintOp univariateSdpA (univariateMomentMat z) = univariateSdpB`. -/
theorem sdpConstraintOp_univariateMomentMat (z : EuclideanSpace ℝ (Fin 3)) :
    sdpConstraintOp univariateSdpA (univariateMomentMat z) = univariateSdpB := by
  ext i
  fin_cases i
  · simp [sdpConstraintOp_ofLp_apply]
  · simp only [Fin.mk_one, sdpConstraintOp_ofLp_apply, univariateSdpA_one, univariateSdpB_ofLp_one,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Matrix.SymmFrobenius.inner_symmSingle_self_left, toMatrix_univariateMomentMat_zero_two,
      toMatrix_univariateMomentMat_one_one]
    ring
  · simp only [Fin.reduceFinMk, sdpConstraintOp_ofLp_apply, univariateSdpA_two,
      univariateSdpB_ofLp_two, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      Matrix.SymmFrobenius.inner_symmSingle_self_left, toMatrix_univariateMomentMat_two_two,
      toMatrix_univariateMomentMat_one_one]
    ring

/-- Exact affine slice equivalence: `sdpConstraintOp univariateSdpA X = univariateSdpB` holds if
and only if `X = univariateMomentMat z` for some `z : EuclideanSpace ℝ (Fin 3)` (uniquely given by
`!₂[X 0 1, X 1 1, X 1 2]`). -/
theorem sdpConstraintOp_univariateSdpA_eq_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    sdpConstraintOp univariateSdpA X = univariateSdpB ↔
      ∃ z : EuclideanSpace ℝ (Fin 3), X = univariateMomentMat z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ sdpConstraintOp_univariateMomentMat z⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h
  simp only [sdpConstraintOp_ofLp_apply, univariateSdpA_zero, univariateSdpA_one,
    univariateSdpA_two, univariateSdpB_ofLp_zero, univariateSdpB_ofLp_one, univariateSdpB_ofLp_two,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 3) ≠ 2)] at h0 h1 h2
  refine ⟨!₂[X.toMatrix 0 1, X.toMatrix 1 1, X.toMatrix 1 2], ?_⟩
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  have h20 : X.toMatrix 2 0 = X.toMatrix 0 2 := X.toMatrix_apply_comm 2 0
  have h21 : X.toMatrix 2 1 = X.toMatrix 1 2 := X.toMatrix_apply_comm 2 1
  ext i j
  rw [univariateMomentMat_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    linarith

/-- Primal feasible set equivalence between the standard-form SDP `(univariateSdpA, univariateSdpB)`
on `ProperCone.psdCone (Fin 3)` and the spectrahedron of `univariateMomentMat`. -/
theorem mem_primalFeasible_univariateSdp_iff {X : Matrix.SymmFrobenius (Fin 3)} :
    X ∈ (ProperCone.psdCone (Fin 3)).primalFeasible (sdpConstraintOp univariateSdpA)
        univariateSdpB ↔
      ∃ z : EuclideanSpace ℝ (Fin 3),
        univariateMomentMat z ∈ ProperCone.psdCone (Fin 3) ∧ X = univariateMomentMat z := by
  rw [ProperCone.mem_primalFeasible_iff, sdpConstraintOp_univariateSdpA_eq_iff]
  exact ⟨fun ⟨hX, z, hz⟩ ↦ ⟨z, hz ▸ hX, hz⟩, fun ⟨z, hz, hX⟩ ↦ ⟨hX ▸ hz, z, hX⟩⟩

/-- Exact cost equivalence `inner ℝ univariateSdpC (univariateMomentMat z) = univariateRelaxObj z`
for all `z : EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_univariateSdpC_univariateMomentMat (z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ univariateSdpC (univariateMomentMat z) = univariateRelaxObj z := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, univariateSdpC_def, univariateRelaxObj_apply]
  simp only [Fin.sum_univ_three, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
    toMatrix_univariateMomentMat_zero_zero, toMatrix_univariateMomentMat_zero_one,
    toMatrix_univariateMomentMat_one_zero, toMatrix_univariateMomentMat_zero_two,
    toMatrix_univariateMomentMat_one_one, toMatrix_univariateMomentMat_two_zero,
    toMatrix_univariateMomentMat_one_two, toMatrix_univariateMomentMat_two_one,
    toMatrix_univariateMomentMat_two_two]
  ring

/-- The constraint map `sdpConstraintOp univariateSdpA` is surjective onto
`EuclideanSpace ℝ (Fin 3)`. -/
theorem surjective_sdpConstraintOp_univariateSdpA :
    Function.Surjective (sdpConstraintOp univariateSdpA) := by
  rw [surjective_sdpConstraintOp_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg
  have h00 : (∑ j : Fin 3, g j • univariateSdpA j).toMatrix 0 0 = 0 := by rw [hg, map_zero]; rfl
  have h02 : (∑ j : Fin 3, g j • univariateSdpA j).toMatrix 0 2 = 0 := by rw [hg, map_zero]; rfl
  have h22 : (∑ j : Fin 3, g j • univariateSdpA j).toMatrix 2 2 = 0 := by rw [hg, map_zero]; rfl
  simp only [Fin.sum_univ_three, univariateSdpA_zero, univariateSdpA_one, univariateSdpA_two,
    map_add, map_sub, map_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h00 h02 h22
  norm_num at h00 h02 h22
  intro i
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- Both primal Slater (`X₀ = univariateMomentMat !₂[0, 5 / 2, 0]`) and dual Slater
(`y = !₂[-83 / 3, 14 / 3, 0]`) strict feasibility hold for the standard-form univariate SDP. -/
theorem hasPrimalSlater_and_hasDualSlater_univariateSdp :
    (ProperCone.psdCone (Fin 3)).HasPrimalSlater
        (sdpConstraintOp univariateSdpA) univariateSdpB ∧
      (ProperCone.psdCone (Fin 3)).HasDualSlater
        (sdpConstraintOp univariateSdpA) univariateSdpC := by
  refine ⟨hasPrimalSlater_psdCone_iff.mpr ⟨univariateMomentMat !₂[0, 5 / 2, 0], ?_,
    sdpConstraintOp_univariateMomentMat _⟩,
    hasDualSlater_psdCone_iff.mpr ⟨!₂[-83 / 3, 14 / 3, 0], ?_⟩⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (univariateMomentMat !₂[0, 5 / 2, 0]).isHermitian_toMatrix fun v hv ↦ ?_
    rw [star_trivial]
    have hq : v ⬝ᵥ ((univariateMomentMat !₂[0, 5 / 2, 0]).toMatrix *ᵥ v) =
        (v 0 + (5 / 2 : ℝ) * v 2) ^ 2 + (5 / 2 : ℝ) * v 1 ^ 2 + (9 / 4 : ℝ) * v 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        toMatrix_univariateMomentMat_zero_zero, toMatrix_univariateMomentMat_zero_one,
        toMatrix_univariateMomentMat_one_zero, toMatrix_univariateMomentMat_zero_two,
        toMatrix_univariateMomentMat_one_one, toMatrix_univariateMomentMat_two_zero,
        toMatrix_univariateMomentMat_one_two, toMatrix_univariateMomentMat_two_one,
        toMatrix_univariateMomentMat_two_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hq]
    by_contra! hle
    have hv2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + (5 / 2 : ℝ) * v 2), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv1 : v 1 = 0 := by
      nlinarith [sq_nonneg (v 0 + (5 / 2 : ℝ) * v 2), sq_nonneg (v 1)]
    have hv0 : v 0 = 0 := by
      rw [hv2, hv1] at hle
      nlinarith [sq_nonneg (v 0)]
    exact hv (funext fun i ↦ by
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> assumption)
  · have hslack : univariateSdpC - (sdpConstraintOp univariateSdpA).adjoint !₂[-83 / 3, 14 / 3, 0] =
        univariateDualCert + Matrix.SymmFrobenius.symmSingle 0 0 := by
      rw [adjoint_sdpConstraintOp, Fin.sum_univ_three]
      ext i j
      simp only [univariateSdpC_def, univariateDualCert_def, univariateSdpA_zero,
        univariateSdpA_one, univariateSdpA_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_smul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hslack]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (univariateDualCert + Matrix.SymmFrobenius.symmSingle 0 0).isHermitian_toMatrix fun v hv ↦ ?_
    rw [star_trivial]
    have hq : 3 * (v ⬝ᵥ ((univariateDualCert +
        Matrix.SymmFrobenius.symmSingle 0 0).toMatrix *ᵥ v)) =
        3 * v 0 ^ 2 + 3 * (v 2 + (1 / 3 : ℝ) * v 1 - (14 / 3 : ℝ) * v 0) ^ 2 +
          (11 / 3 : ℝ) * (v 1 - 2 * v 0) ^ 2 := by
      have hsos := three_mul_dotProduct_univariateDualCert v
      have hadd : v ⬝ᵥ ((univariateDualCert +
          Matrix.SymmFrobenius.symmSingle 0 0).toMatrix *ᵥ v) =
          v ⬝ᵥ (univariateDualCert.toMatrix *ᵥ v) + v 0 ^ 2 := by
        rw [map_add, Matrix.add_mulVec, dotProduct_add,
          Matrix.SymmFrobenius.toMatrix_symmSingle_self]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.single_apply]
        norm_num
        ring
      linarith
    by_contra! hle
    have hv0 : v 0 = 0 := by
      nlinarith [hq, sq_nonneg (v 0),
        sq_nonneg (v 2 + (1 / 3 : ℝ) * v 1 - (14 / 3 : ℝ) * v 0),
        sq_nonneg (v 1 - 2 * v 0)]
    have hv1 : v 1 = 0 := by
      rw [hv0] at hq
      nlinarith [hq, sq_nonneg (v 2 + (1 / 3 : ℝ) * v 1 - (14 / 3 : ℝ) * 0),
        sq_nonneg (v 1 - 2 * 0)]
    have hv2 : v 2 = 0 := by
      rw [hv0, hv1] at hq
      nlinarith [hq, sq_nonneg (v 2)]
    exact hv (funext fun i ↦ by
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> assumption)

/-- Standard-form SDP Karush–Kuhn–Tucker optimality `IsSdpKKT` holds for
`(sdpConstraintOp univariateSdpA, univariateSdpB, univariateSdpC)` at the rank-one primal optimum
`outerSelf (univariateLift 2)`, dual multiplier `univariateSdpYStar = !₂[-80 / 3, 14 / 3, 0]`, and
dual slack `univariateDualCert`. -/
theorem isSdpKKT_univariateSdp :
    IsSdpKKT (sdpConstraintOp univariateSdpA) univariateSdpB univariateSdpC
      (Matrix.SymmFrobenius.outerSelf (univariateLift 2))
      univariateSdpYStar univariateDualCert := by
  rw [isSdpKKT_iff]
  refine ⟨?_, ?_, ?_, ProperCone.outerSelf_mem_psdCone (univariateLift 2),
    univariateDualCert_mem_psdCone⟩
  · rw [← univariateMomentMat_opt_eq_outerSelf]
    exact sdpConstraintOp_univariateMomentMat !₂[2, 4, 8]
  · rw [adjoint_sdpConstraintOp, Fin.sum_univ_three]
    ext i j
    simp only [univariateSdpYStar_ofLp_zero, univariateSdpYStar_ofLp_one,
      univariateSdpYStar_ofLp_two, univariateSdpA_zero, univariateSdpA_one, univariateSdpA_two,
      univariateDualCert_def, univariateSdpC_def, map_add, map_sub, map_smul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [← univariateMomentMat_opt_eq_outerSelf, real_inner_comm,
      inner_univariateDualCert_univariateMomentMat, univariateRelaxObj_opt, sub_self]

/-- The combined relative KKT residual `sdpRelKKTRes` vanishes at the optimal triple
`(outerSelf (univariateLift 2), univariateSdpYStar, univariateDualCert)`. -/
theorem sdpRelKKTRes_univariateSdp_eq_zero :
    sdpRelKKTRes (sdpConstraintOp univariateSdpA) univariateSdpB univariateSdpC
      (Matrix.SymmFrobenius.outerSelf (univariateLift 2))
      univariateSdpYStar univariateDualCert = 0 :=
  (sdpRelKKTRes_eq_zero_iff_isSdpKKT (ProperCone.outerSelf_mem_psdCone (univariateLift 2))
    univariateDualCert_mem_psdCone).mpr isSdpKKT_univariateSdp

/-- Negative KKT witness on the univariate SDP: the lifted spurious local minimum
`outerSelf (univariateLift (-2))` is primal feasible for `(univariateSdpA, univariateSdpB)` yet
admits no `(y, S)` satisfying `IsSdpKKT`. -/
theorem not_exists_isSdpKKT_univariateSdp_neg_two :
    Matrix.SymmFrobenius.outerSelf (univariateLift (-2)) ∈
        (ProperCone.psdCone (Fin 3)).primalFeasible
          (sdpConstraintOp univariateSdpA) univariateSdpB ∧
      ¬ ∃ y S, IsSdpKKT (sdpConstraintOp univariateSdpA) univariateSdpB univariateSdpC
        (Matrix.SymmFrobenius.outerSelf (univariateLift (-2))) y S := by
  refine ⟨mem_primalFeasible_univariateSdp_iff.mpr
    ⟨!₂[-2, 4, -8], univariateMomentMat_spurious_mem_psdCone,
      univariateMomentMat_spurious_eq_outerSelf.symm⟩, ?_⟩
  rintro ⟨y, S, hkkt⟩
  have hle := hkkt.isPrimalOptimal.2 (Matrix.SymmFrobenius.outerSelf (univariateLift 2))
    isSdpKKT_univariateSdp.primalFeasible
  rw [← univariateMomentMat_spurious_eq_outerSelf, ← univariateMomentMat_opt_eq_outerSelf,
    inner_univariateSdpC_univariateMomentMat, inner_univariateSdpC_univariateMomentMat,
    univariateRelaxObj_spurious, univariateRelaxObj_opt] at hle
  norm_num at hle

end StandardFormSDP

end Papers.arxiv_2105_14033
