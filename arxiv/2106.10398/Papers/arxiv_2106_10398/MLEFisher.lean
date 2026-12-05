module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cira E. G. Otiniano, Roberto Vila, Pedro C.
   Brom, Marcelo Bourguignon, "On the bimodal Gumbel model with application to environmental
   data", arXiv:2106.10398 (v1), https://arxiv.org/abs/2106.10398. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2106_10398.Basic
public import Papers.arxiv_2106_10398.MomentsMGF
public import Papers.arxiv_2106_10398.ScoreHessian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Expectations, Bartlett Identities, and Fisher Information of the BG Distribution

This module formalizes the second half of Section 5 (`Maximum likelihood estimation`,
lines 1548–1619) of `arXiv:2106.10398v1` ("On the bimodal Gumbel model with application to
environmental data" by Cira E. G. Otiniano, Roberto Vila, Pedro C. Brom, and Marcelo
Bourguignon), building on `Papers.arxiv_2106_10398.ScoreHessian`: integrability and closed-form
expectations for `F₁, F₂, F₃` (and integrability of `F₄`), zero-mean score identities, the 3×3
Fisher information matrix with all six Bartlett identities, symmetry, positive semidefiniteness,
strict positive definiteness at `(0, 1, 0)`, and explicit counterexamples documenting the source
Fisher matrix misprints.

## Main declarations

* `Papers.arxiv_2106_10398.integrable_bgF1`–`integrable_bgF4`,
  `Papers.arxiv_2106_10398.integral_bgF1`–`integral_bgF3`: integrability and closed-form
  expectations of `bgF1`–`bgF4` under `bgMeasure μ σ δ`.
* `Papers.arxiv_2106_10398.integral_scoreMu_eq_zero`, `integral_scoreSigma_eq_zero`,
  `integral_scoreDelta_eq_zero`: zero-mean score identities.
* `Papers.arxiv_2106_10398.bgFisherMatrix`, `bgFisherMatrix_isSymm`,
  `bgFisherMatrix_posSemidef`, `bgFisherMatrix_eq_neg_integral_bgHessian`,
  `bgFisherMatrix_eq`, `bgFisherMatrix_delta_zero`, `bgFisherMatrix_zero_one_zero`,
  `bgFisherMatrix_zero_one_zero_posDef`: Fisher information matrix, Bartlett identities, exact
  closed form, and strict positive definiteness.
* `Papers.arxiv_2106_10398.bgFisherMatrixPrinted`, `bgFisherMatrixPrinted_11_lt_zero`: printed
  Fisher matrix from Section 5 and explicit counterexamples.

## Source correspondence

* Section 5 (lines 1406–1431, zero-mean scores): `integral_scoreMu_eq_zero`,
  `integral_scoreSigma_eq_zero`, `integral_scoreDelta_eq_zero`.
* Section 5 (lines 1550–1619, Fisher information matrix): `integrable_bgF1`–`integrable_bgF4`,
  `integral_bgF1`–`integral_bgF3`, `bgFisherMatrix`, `bgFisherMatrix_isSymm`,
  `bgFisherMatrix_posSemidef`, `bgFisherMatrix_eq_neg_integral_bgHessian`,
  `bgFisherMatrix_eq`, `bgFisherMatrix_delta_zero`, `bgFisherMatrixPrinted`.

## Formalization Notes

* Lines 1581–1613 (`I_X(\Theta)`): the `(1, 1)` (0-indexed) entry prints
  `- (1 / \sigma^3) E[F_3(X)]` instead of `+ (1 / \sigma^3) E[F_3(X)]` (giving a negative
  diagonal entry at `(0, 1, 0)` vs true `(1 - \gamma)^2 + \pi^2 / 6 > 0`), and `D_{1,2}`,
  `D_{1,3}`, `D_{2,2}`, `D_{2,3}`, `D_{3,3}` inherit the `Z_\delta` misprints
  (`bgFisherMatrixPrinted_11_lt_zero`, `bgFisherMatrixPrinted_02_ne`, `bgFisherMatrixPrinted_12_ne`,
  `bgFisherMatrixPrinted_22_ne`, `bgFisherMatrixPrinted_01_ne`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2106_10398

/-! ### Gamma moment recurrence, `F₁`–`F₄` expectations, and zero-mean scores -/

private lemma gammaLogMoment_add_one (k : ℕ) {α : ℝ} (hα : 0 < α) :
    gammaLogMoment k (α + 1) =
      α * gammaLogMoment k α + (k : ℝ) * gammaLogMoment (k - 1) α := by
  induction k generalizing α with
  | zero =>
    have h0 (a : ℝ) (ha : 0 < a) : gammaLogMoment 0 a = Real.Gamma a := by
      rw [gammaLogMoment_eq_iteratedDeriv_Gamma 0 ha, iteratedDeriv_zero]
    rw [h0 (α + 1) (by linarith), h0 α hα, Real.Gamma_add_one hα.ne']
    simp
  | succ k ih =>
    have hL0 := (hasDerivAt_gammaLogMoment k (by linarith : 0 < α + 1)).comp α
      ((hasDerivAt_id' α).add_const 1)
    have hL : HasDerivAt (fun a : ℝ ↦ gammaLogMoment k (a + 1))
        (gammaLogMoment (k + 1) (α + 1)) α :=
      (hL0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    have hev : (fun a : ℝ ↦ gammaLogMoment k (a + 1)) =ᶠ[𝓝 α]
        fun a : ℝ ↦ a * gammaLogMoment k a + (k : ℝ) * gammaLogMoment (k - 1) a := by
      filter_upwards [isOpen_Ioi.mem_nhds hα] with a ha; exact ih ha
    have hR1 := (hasDerivAt_id' α).fun_mul (hasDerivAt_gammaLogMoment k hα)
    cases k with
    | zero =>
      have hev0 : (fun a : ℝ ↦ gammaLogMoment 0 (a + 1)) =ᶠ[𝓝 α]
          fun a : ℝ ↦ a * gammaLogMoment 0 a := by
        filter_upwards [hev] with a ha; simpa using ha
      have hun := (hL.congr_of_eventuallyEq hev0.symm).unique hR1
      simp only [zero_add, Nat.cast_one, Nat.sub_self, one_mul] at hun ⊢
      linarith
    | succ m =>
      have hR := hR1.fun_add ((hasDerivAt_gammaLogMoment m hα).const_mul ((m + 1 : ℕ) : ℝ))
      have hevm : (fun a : ℝ ↦ gammaLogMoment (m + 1) (a + 1)) =ᶠ[𝓝 α]
          fun a : ℝ ↦ a * gammaLogMoment (m + 1) a + ((m + 1 : ℕ) : ℝ) * gammaLogMoment m a := by
        filter_upwards [hev] with a ha; simpa using ha
      have hun := (hL.congr_of_eventuallyEq hevm.symm).unique hR
      push_cast at hun ⊢; linarith

private lemma gammaLogMoment_one_eq (k : ℕ) :
    gammaLogMoment k 1 = (-1 : ℝ) ^ k * incompleteLogExpMoment k 0 ⊤ := by
  rw [gammaLogMoment_eq_iteratedDeriv_Gamma k zero_lt_one,
    incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma k, ← mul_assoc, ← mul_pow]
  norm_num

private lemma integrable_pow_mul_log_pow_expMeasure (m k : ℕ) :
    Integrable (fun e : ℝ ↦ e ^ m * (Real.log e) ^ k) (expMeasure 1) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos]
  refine (integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi k
    (by positivity : 0 < (m : ℝ) + 1)).congr_fun (fun e (he : 0 < e) ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, one_mul, add_sub_cancel_right, Real.rpow_natCast]; ring

private lemma integrable_log_pow_expMeasure (k : ℕ) :
    Integrable (fun e : ℝ ↦ (Real.log e) ^ k) (expMeasure 1) :=
  (integrable_pow_mul_log_pow_expMeasure 0 k).congr (ae_of_all _ fun e ↦ by simp)

private lemma integrable_one_sub_mul_log_pow_expMeasure (k : ℕ) :
    Integrable (fun e : ℝ ↦ (1 - e) * (Real.log e) ^ k) (expMeasure 1) :=
  ((integrable_pow_mul_log_pow_expMeasure 0 k).sub
    (integrable_pow_mul_log_pow_expMeasure 1 k)).congr (ae_of_all _ fun e ↦ by simp; ring)

private lemma integrable_quad_mul_log_pow_expMeasure (k : ℕ) :
    Integrable (fun e : ℝ ↦ (1 - 3 * e + e ^ 2) * (Real.log e) ^ k) (expMeasure 1) :=
  (((integrable_pow_mul_log_pow_expMeasure 0 k).sub
    ((integrable_pow_mul_log_pow_expMeasure 1 k).const_mul 3)).add
    (integrable_pow_mul_log_pow_expMeasure 2 k)).congr (ae_of_all _ fun e ↦ by simp; ring)

private lemma integrable_sigma_op_mul_log_pow_expMeasure (k : ℕ) :
    Integrable (fun e : ℝ ↦ (-1 - (1 - e) * Real.log e) * (Real.log e) ^ k) (expMeasure 1) := by
  refine ((integrable_log_pow_expMeasure k).neg.sub
    (integrable_one_sub_mul_log_pow_expMeasure (k + 1))).congr (ae_of_all _ fun e ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.neg_apply]
  rw [pow_succ']; ring

private lemma integral_pow_mul_log_pow_expMeasure (m k : ℕ) :
    ∫ e : ℝ, e ^ m * (Real.log e) ^ k ∂expMeasure 1 = gammaLogMoment k (m + 1) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos, gammaLogMoment_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun e (he : 0 < e) ↦ ?_
  simp only [smul_eq_mul, one_mul, add_sub_cancel_right, Real.rpow_natCast]; ring

private lemma integral_log_pow_expMeasure (k : ℕ) :
    ∫ e : ℝ, (Real.log e) ^ k ∂expMeasure 1 = gammaLogMoment k 1 := by
  simpa using integral_pow_mul_log_pow_expMeasure 0 k

private lemma integral_one_sub_mul_log_pow_expMeasure (k : ℕ) :
    ∫ e : ℝ, (1 - e) * (Real.log e) ^ k ∂expMeasure 1 =
      -(k : ℝ) * gammaLogMoment (k - 1) 1 := by
  have heq : (fun e : ℝ ↦ (1 - e) * (Real.log e) ^ k) =
      fun e : ℝ ↦ e ^ 0 * (Real.log e) ^ k - e ^ 1 * (Real.log e) ^ k := by ext e; ring
  rw [heq, integral_sub (integrable_pow_mul_log_pow_expMeasure 0 k)
    (integrable_pow_mul_log_pow_expMeasure 1 k), integral_pow_mul_log_pow_expMeasure 0 k,
    integral_pow_mul_log_pow_expMeasure 1 k]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one]
  rw [gammaLogMoment_add_one k zero_lt_one]; ring

private lemma integral_quad_mul_log_pow_expMeasure (k : ℕ) :
    ∫ e : ℝ, (1 - 3 * e + e ^ 2) * (Real.log e) ^ k ∂expMeasure 1 =
      (k : ℝ) * ((k : ℝ) - 1) * gammaLogMoment (k - 2) 1 := by
  have h12 : Integrable (fun e : ℝ ↦ e ^ 0 * (Real.log e) ^ k - 3 * (e ^ 1 * (Real.log e) ^ k))
      (expMeasure 1) :=
    (integrable_pow_mul_log_pow_expMeasure 0 k).sub
      ((integrable_pow_mul_log_pow_expMeasure 1 k).const_mul 3)
  have heq : (fun e : ℝ ↦ (1 - 3 * e + e ^ 2) * (Real.log e) ^ k) =
      fun e : ℝ ↦ (e ^ 0 * (Real.log e) ^ k - 3 * (e ^ 1 * (Real.log e) ^ k)) +
        e ^ 2 * (Real.log e) ^ k := by ext e; ring
  rw [heq, integral_add h12 (integrable_pow_mul_log_pow_expMeasure 2 k),
    integral_sub (integrable_pow_mul_log_pow_expMeasure 0 k)
      ((integrable_pow_mul_log_pow_expMeasure 1 k).const_mul 3),
    integral_const_mul, integral_pow_mul_log_pow_expMeasure 0 k,
    integral_pow_mul_log_pow_expMeasure 1 k, integral_pow_mul_log_pow_expMeasure 2 k]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
  rw [gammaLogMoment_add_one k (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ) = 1 + 1 by norm_num, gammaLogMoment_add_one k zero_lt_one]
  cases k with
  | zero => ring
  | succ m =>
    rw [Nat.add_sub_cancel, gammaLogMoment_add_one m zero_lt_one]
    cases m with
    | zero => simp; ring
    | succ r =>
      simp only [show r + 1 + 1 - 2 = r by omega, show r + 1 - 1 = r by omega]
      push_cast; ring

private lemma integral_sigma_op_mul_log_pow_expMeasure (k : ℕ) :
    ∫ e : ℝ, (-1 - (1 - e) * Real.log e) * (Real.log e) ^ k ∂expMeasure 1 =
      (k : ℝ) * gammaLogMoment k 1 := by
  have hneg : Integrable (fun e : ℝ ↦ -(Real.log e) ^ k) (expMeasure 1) :=
    (integrable_log_pow_expMeasure k).neg
  have heq : (fun e : ℝ ↦ (-1 - (1 - e) * Real.log e) * (Real.log e) ^ k) =
      fun e : ℝ ↦ -(Real.log e) ^ k - (1 - e) * (Real.log e) ^ (k + 1) := by
    ext e; rw [pow_succ']; ring
  rw [heq, integral_sub hneg (integrable_one_sub_mul_log_pow_expMeasure (k + 1)),
    integral_neg, integral_log_pow_expMeasure k,
    integral_one_sub_mul_log_pow_expMeasure (k + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

private lemma integral_poly2_mul_expMeasure (a b c : ℝ) {h : ℝ → ℝ}
    (hh : ∀ k : ℕ, Integrable (fun e ↦ h e * (Real.log e) ^ k) (expMeasure 1)) :
    ∫ e : ℝ, (a + b * Real.log e + c * (Real.log e) ^ 2) * h e ∂expMeasure 1 =
      a * (∫ e, h e * (Real.log e) ^ 0 ∂expMeasure 1) +
      b * (∫ e, h e * (Real.log e) ^ 1 ∂expMeasure 1) +
      c * (∫ e, h e * (Real.log e) ^ 2 ∂expMeasure 1) := by
  have hab : Integrable (fun e ↦ a * (h e * (Real.log e) ^ 0) + b * (h e * (Real.log e) ^ 1))
      (expMeasure 1) :=
    ((hh 0).const_mul a).add ((hh 1).const_mul b)
  have heq : (fun e : ℝ ↦ (a + b * Real.log e + c * (Real.log e) ^ 2) * h e) =
      fun e : ℝ ↦ (a * (h e * (Real.log e) ^ 0) + b * (h e * (Real.log e) ^ 1)) +
        c * (h e * (Real.log e) ^ 2) := by
    ext e; simp only [pow_zero, pow_one, mul_one]; ring
  rw [heq, integral_add hab ((hh 2).const_mul c),
    integral_add ((hh 0).const_mul a) ((hh 1).const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integral_bgMeasure_eq_expMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g (bgMeasure μ σ δ)) :
    ∫ x, g x ∂bgMeasure μ σ δ =
      (partitionZ μ σ δ)⁻¹ *
        ∫ e, (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
            (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * g (μ - σ * Real.log e) ∂expMeasure 1 := by
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  have hpdf : Integrable (fun y ↦ bgPDFReal μ σ δ y * g y) := by
    simpa only [smul_eq_mul] using (integrable_bgMeasure_eq_iff μ σ δ).1 hg
  have hgumb : Integrable (fun y ↦ ((1 - δ * y) ^ 2 + 1) * g y)
      (TauCeti.Probability.gumbelMeasure μ σ) := by
    rw [TauCeti.Probability.integrable_gumbelMeasure_iff μ σ]
    have hmul : (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • (((1 - δ * y) ^ 2 + 1) * g y)) =
        fun y ↦ partitionZ μ σ δ * (bgPDFReal μ σ δ y * g y) := by
      ext y; rw [bgPDFReal_of_pos hσ, smul_eq_mul]; field_simp [hZ.ne']
    rw [hmul]; exact hpdf.const_mul (partitionZ μ σ δ)
  rw [integral_bgMeasure_eq, show (fun y ↦ bgPDFReal μ σ δ y • g y) =
      fun y ↦ (partitionZ μ σ δ)⁻¹ *
        (TauCeti.Probability.gumbelPDFReal μ σ y • (((1 - δ * y) ^ 2 + 1) * g y)) from
      funext fun y ↦ by rw [bgPDFReal_of_pos hσ, smul_eq_mul, smul_eq_mul]; ring,
    integral_const_mul, ← TauCeti.Probability.integral_gumbelMeasure_eq]
  congr 1
  rw [TauCeti.Probability.gumbelMeasure_of_pos hσ μ] at hgumb ⊢
  rw [integral_map (by fun_prop) hgumb.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
  ring

/-- Pointwise quadratic domination bound `|bgF4 δ x| ≤ x ^ 2`. -/
theorem abs_bgF4_le (δ x : ℝ) : |bgF4 δ x| ≤ x ^ 2 := by
  rw [bgF4_def, abs_div, abs_mul, abs_of_nonneg (sq_nonneg x),
    show |((1 - δ * x) ^ 2 + 1) ^ 2| = ((1 - δ * x) ^ 2 + 1) ^ 2 from
      abs_of_nonneg (sq_nonneg _)]
  have h1 : |(1 - δ * x) ^ 2 - 1| ≤ (1 - δ * x) ^ 2 + 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (1 - δ * x)]
  have hpos : 0 < (1 - δ * x) ^ 2 + 1 := by positivity
  have hge : 1 ≤ (1 - δ * x) ^ 2 + 1 := by linarith [sq_nonneg (1 - δ * x)]
  calc
    x ^ 2 * |(1 - δ * x) ^ 2 - 1| / ((1 - δ * x) ^ 2 + 1) ^ 2
      ≤ x ^ 2 * ((1 - δ * x) ^ 2 + 1) / ((1 - δ * x) ^ 2 + 1) ^ 2 := by gcongr
    _ = x ^ 2 / ((1 - δ * x) ^ 2 + 1) := by
      rw [sq ((1 - δ * x) ^ 2 + 1), mul_div_mul_right _ _ hpos.ne']
    _ ≤ x ^ 2 / 1 := by gcongr
    _ = x ^ 2 := div_one _

/-- For `0 < σ`, `bgF1 μ σ` is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_bgF1 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Integrable (bgF1 μ σ) (bgMeasure μ σ δ) := by
  have ht : -1 / σ < 1 / σ := by rw [div_lt_div_iff_of_pos_right hσ]; norm_num
  refine ((integrable_pow_mul_exp_bgMeasure hσ μ δ 0 ht).const_mul (Real.exp (μ / σ))).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [bgF1_def, pow_zero, one_mul, ← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring

/-- For `0 < σ`, `bgF2 μ σ` is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_bgF2 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Integrable (bgF2 μ σ) (bgMeasure μ σ δ) := by
  have ht : -1 / σ < 1 / σ := by rw [div_lt_div_iff_of_pos_right hσ]; norm_num
  have h0 := (integrable_pow_mul_exp_bgMeasure hσ μ δ 0 ht).const_mul
    ((1 + μ / σ) * Real.exp (μ / σ))
  have h1 := (integrable_pow_mul_exp_bgMeasure hσ μ δ 1 ht).const_mul (Real.exp (μ / σ) / σ)
  refine (h0.sub h1).congr (ae_of_all _ fun x ↦ ?_)
  have hexp : Real.exp (-((x - μ) / σ)) = Real.exp (μ / σ) * Real.exp ((-1 / σ) * x) := by
    rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
  dsimp only [Pi.sub_apply]
  rw [bgF2_def, hexp]; simp only [pow_zero, pow_one, one_mul]; field_simp [hσ.ne']; ring

/-- For `0 < σ`, `bgF3 μ σ` is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_bgF3 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Integrable (bgF3 μ σ) (bgMeasure μ σ δ) := by
  have ht : -1 / σ < 1 / σ := by rw [div_lt_div_iff_of_pos_right hσ]; norm_num
  have hp0 := (integrable_pow_bgMeasure hσ μ δ 0).const_mul (-2 * μ)
  have hp1 := (integrable_pow_bgMeasure hσ μ δ 1).const_mul (2 : ℝ)
  have he0 := (integrable_pow_mul_exp_bgMeasure hσ μ δ 0 ht).const_mul
    (μ * (2 + μ / σ) * Real.exp (μ / σ))
  have he1 := (integrable_pow_mul_exp_bgMeasure hσ μ δ 1 ht).const_mul
    ((-2 - 2 * μ / σ) * Real.exp (μ / σ))
  have he2 := (integrable_pow_mul_exp_bgMeasure hσ μ δ 2 ht).const_mul (Real.exp (μ / σ) / σ)
  refine (((hp1.add hp0).add he0).add he1 |>.add he2).congr (ae_of_all _ fun x ↦ ?_)
  have hexp : Real.exp (-((x - μ) / σ)) = Real.exp (μ / σ) * Real.exp ((-1 / σ) * x) := by
    rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
  dsimp only [Pi.add_apply]
  rw [bgF3_def, hexp]; simp only [pow_zero, pow_one, one_mul]; field_simp [hσ.ne']; ring

/-- For `0 < σ`, `bgF4 δ` is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_bgF4 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Integrable (bgF4 δ) (bgMeasure μ σ δ) := by
  have hc : Continuous (bgF4 δ) := by
    rw [show bgF4 δ = fun x ↦ x ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) ^ 2 from
      funext (bgF4_def δ)]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)
  refine (integrable_pow_bgMeasure hσ μ δ 2).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_bgF4_le δ x

private lemma gammaLogMoment_two_eval :
    gammaLogMoment 0 2 = 1 ∧
      gammaLogMoment 1 2 = 1 - Real.eulerMascheroniConstant ∧
      gammaLogMoment 2 2 = Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 -
        2 * Real.eulerMascheroniConstant ∧
      gammaLogMoment 3 2 = -(2 * (riemannZeta 3).re + Real.eulerMascheroniConstant ^ 3 +
          Real.eulerMascheroniConstant * Real.pi ^ 2 / 2) +
        3 * (Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6) ∧
      gammaLogMoment 4 2 = 8 * Real.eulerMascheroniConstant * (riemannZeta 3).re +
          Real.eulerMascheroniConstant ^ 4 + Real.eulerMascheroniConstant ^ 2 * Real.pi ^ 2 +
          3 * Real.pi ^ 4 / 20 -
        4 * (2 * (riemannZeta 3).re + Real.eulerMascheroniConstant ^ 3 +
          Real.eulerMascheroniConstant * Real.pi ^ 2 / 2) := by
  have h0 := gammaLogMoment_add_one 0 zero_lt_one
  have h1 := gammaLogMoment_add_one 1 zero_lt_one
  have h2 := gammaLogMoment_add_one 2 zero_lt_one
  have h3 := gammaLogMoment_add_one 3 zero_lt_one
  have h4 := gammaLogMoment_add_one 4 zero_lt_one
  simp only [Nat.cast_zero, zero_mul, add_zero, one_mul, Nat.cast_one, Nat.sub_self,
    Nat.cast_ofNat] at h0 h1 h2 h3 h4
  norm_num only at h0 h1 h2 h3 h4
  rw [gammaLogMoment_one_eq 0] at h0 h1
  rw [gammaLogMoment_one_eq 1] at h1 h2
  rw [gammaLogMoment_one_eq 2] at h2 h3
  rw [gammaLogMoment_one_eq 3] at h3 h4
  rw [gammaLogMoment_one_eq 4] at h4
  rw [incompleteLogExpMoment_zero_top le_rfl] at h0 h1
  rw [incompleteLogExpMoment_one_top_eq] at h1 h2
  rw [incompleteLogExpMoment_two_top_eq] at h2 h3
  rw [incompleteLogExpMoment_three_top_eq] at h3 h4
  rw [incompleteLogExpMoment_four_top_eq] at h4
  norm_num at h0 h1 h2 h3 h4
  refine ⟨h0, by linarith, by linarith, by linarith, by linarith⟩

/-- Closed-form expectation `E[F₁(X)]` under `bgMeasure μ σ δ` for `0 < σ`. -/
theorem integral_bgF1 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x, bgF1 μ σ x ∂bgMeasure μ σ δ =
      1 + 2 * δ * σ * (1 - δ * (μ + σ * Real.eulerMascheroniConstant)) / partitionZ μ σ δ := by
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ (integrable_bgF1 hσ μ δ)]
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * bgF1 μ σ (μ - σ * Real.log e))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * e := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    rw [bgF1_def, hlog, Real.exp_log he]
  rw [integral_congr_ae hae, integral_poly2_mul_expMeasure _ _ _ (fun k ↦ by
    simpa only [pow_one] using integrable_pow_mul_log_pow_expMeasure 1 k)]
  simp_rw [show ∀ k : ℕ, (fun e : ℝ ↦ e * (Real.log e) ^ k) = fun e ↦ e ^ 1 * (Real.log e) ^ k from
      fun _ ↦ funext fun _ ↦ by simp,
    integral_pow_mul_log_pow_expMeasure 1]
  rcases gammaLogMoment_two_eval with ⟨g0, g1, g2, _, _⟩
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, g0, g1, g2]
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  rw [partitionZ_def]; field_simp [hZ.ne']; ring

/-- Closed-form expectation `E[F₂(X)]` under `bgMeasure μ σ δ` for `0 < σ`. -/
theorem integral_bgF2 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x, bgF2 μ σ x ∂bgMeasure μ σ δ =
      2 - Real.eulerMascheroniConstant +
        (2 * δ * σ * (1 - δ * (μ + σ * Real.eulerMascheroniConstant)) *
            (1 - Real.eulerMascheroniConstant + Real.pi ^ 2 / 6) +
          δ ^ 2 * σ ^ 2 * (Real.pi ^ 2 / 3 - 2 * (riemannZeta 3).re)) /
          partitionZ μ σ δ := by
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ (integrable_bgF2 hσ μ δ)]
  have hint (k : ℕ) : Integrable (fun e : ℝ ↦ (e * (1 + Real.log e)) * (Real.log e) ^ k)
      (expMeasure 1) := by
    refine ((integrable_pow_mul_log_pow_expMeasure 1 k).add
      (integrable_pow_mul_log_pow_expMeasure 1 (k + 1))).congr (ae_of_all _ fun e ↦ by
        dsimp only [Pi.add_apply]; rw [pow_succ']; ring)
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * bgF2 μ σ (μ - σ * Real.log e))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * (e * (1 + Real.log e)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    rw [bgF2_def, show 1 - (μ - σ * Real.log e - μ) / σ = 1 + Real.log e by
      field_simp [hσ.ne']; ring, hlog, Real.exp_log he]; ring
  have heval (k : ℕ) :
      ∫ e : ℝ, (e * (1 + Real.log e)) * (Real.log e) ^ k ∂expMeasure 1 =
        gammaLogMoment k 2 + gammaLogMoment (k + 1) 2 := by
    have heq : (fun e : ℝ ↦ (e * (1 + Real.log e)) * (Real.log e) ^ k) =
        fun e ↦ e ^ 1 * (Real.log e) ^ k + e ^ 1 * (Real.log e) ^ (k + 1) := by
      ext e; rw [pow_succ']; ring
    rw [heq, integral_add (integrable_pow_mul_log_pow_expMeasure 1 k)
        (integrable_pow_mul_log_pow_expMeasure 1 (k + 1)),
      integral_pow_mul_log_pow_expMeasure 1 k, integral_pow_mul_log_pow_expMeasure 1 (k + 1)]
    norm_num
  rw [integral_congr_ae hae, integral_poly2_mul_expMeasure _ _ _ hint, heval 0, heval 1, heval 2]
  rcases gammaLogMoment_two_eval with ⟨g0, g1, g2, g3, _⟩
  rw [g0, g1, g2, g3]
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  rw [partitionZ_def]; field_simp [hZ.ne']; ring

/-- Closed-form expectation `E[F₃(X)]` under `bgMeasure μ σ δ` for `0 < σ`. -/
theorem integral_bgF3 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x, bgF3 μ σ x ∂bgMeasure μ σ δ =
      σ *
        ((1 + (1 - Real.eulerMascheroniConstant) ^ 2 + Real.pi ^ 2 / 6) *
            (1 + (1 - δ * (μ + σ * Real.eulerMascheroniConstant)) ^ 2) +
          2 * δ * σ * (1 - δ * (μ + σ * Real.eulerMascheroniConstant)) *
            ((3 - 2 * Real.eulerMascheroniConstant) * Real.pi ^ 2 / 6 +
              Real.eulerMascheroniConstant ^ 2 - 2 * Real.eulerMascheroniConstant -
              2 * (riemannZeta 3).re) +
          δ ^ 2 * σ ^ 2 *
            (3 * Real.pi ^ 4 / 20 +
              (Real.eulerMascheroniConstant ^ 2 - 6 * Real.eulerMascheroniConstant + 6) *
                Real.pi ^ 2 / 6 +
              4 * (Real.eulerMascheroniConstant - 2) * (riemannZeta 3).re)) /
        partitionZ μ σ δ := by
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ (integrable_bgF3 hσ μ δ)]
  let h : ℝ → ℝ := fun e ↦ -2 * Real.log e + 2 * (e * Real.log e) + e * (Real.log e) ^ 2
  have hint (k : ℕ) : Integrable (fun e : ℝ ↦ h e * (Real.log e) ^ k) (expMeasure 1) := by
    refine (((integrable_log_pow_expMeasure (k + 1)).const_mul (-2)).add
      ((integrable_pow_mul_log_pow_expMeasure 1 (k + 1)).const_mul 2)).add
      (integrable_pow_mul_log_pow_expMeasure 1 (k + 2)) |>.congr (ae_of_all _ fun e ↦ ?_)
    dsimp only [h, Pi.add_apply]
    rw [show (Real.log e) ^ (k + 2) = (Real.log e) ^ 2 * (Real.log e) ^ k by ring,
      pow_succ']; ring
  have heval (k : ℕ) :
      ∫ e : ℝ, h e * (Real.log e) ^ k ∂expMeasure 1 =
        -2 * gammaLogMoment (k + 1) 1 + 2 * gammaLogMoment (k + 1) 2 +
          gammaLogMoment (k + 2) 2 := by
    have h12 : Integrable
        (fun e : ℝ ↦ -2 * (Real.log e) ^ (k + 1) + 2 * (e ^ 1 * (Real.log e) ^ (k + 1)))
        (expMeasure 1) :=
      ((integrable_log_pow_expMeasure (k + 1)).const_mul (-2)).add
        ((integrable_pow_mul_log_pow_expMeasure 1 (k + 1)).const_mul 2)
    have heq : (fun e : ℝ ↦ h e * (Real.log e) ^ k) =
        fun e ↦ (-2 * (Real.log e) ^ (k + 1) + 2 * (e ^ 1 * (Real.log e) ^ (k + 1))) +
          e ^ 1 * (Real.log e) ^ (k + 2) := by
      ext e; dsimp [h]; rw [show (Real.log e) ^ (k + 2) = (Real.log e) ^ 2 * (Real.log e) ^ k by
        ring, pow_succ']; ring
    rw [heq, integral_add h12 (integrable_pow_mul_log_pow_expMeasure 1 (k + 2)),
      integral_add ((integrable_log_pow_expMeasure (k + 1)).const_mul (-2))
        ((integrable_pow_mul_log_pow_expMeasure 1 (k + 1)).const_mul 2),
      integral_const_mul, integral_const_mul, integral_log_pow_expMeasure (k + 1),
      integral_pow_mul_log_pow_expMeasure 1 (k + 1), integral_pow_mul_log_pow_expMeasure 1 (k + 2)]
    norm_num
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * bgF3 μ σ (μ - σ * Real.log e))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ σ * ((((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * h e) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    rw [bgF3_def, show 2 - (μ - σ * Real.log e - μ) / σ = 2 + Real.log e by
      field_simp [hσ.ne']; ring, hlog, Real.exp_log he]
    dsimp [h]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_poly2_mul_expMeasure _ _ _ hint,
    heval 0, heval 1, heval 2]
  rw [gammaLogMoment_one_eq 1, gammaLogMoment_one_eq 2, gammaLogMoment_one_eq 3,
    incompleteLogExpMoment_one_top_eq, incompleteLogExpMoment_two_top_eq]
  rw [incompleteLogExpMoment_three_top_eq]
  rcases gammaLogMoment_two_eval with ⟨_, g1, g2, g3, g4⟩
  rw [g1, g2, g3, g4]
  norm_num only
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  rw [partitionZ_def]; field_simp [hZ.ne']; ring

/-- For `0 < σ`, the single-observation `μ`-score is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_scoreMu {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Integrable (fun x ↦ scoreMu 1 (fun _ ↦ x) μ σ δ) (bgMeasure μ σ δ) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  refine ((integrable_const (μ := bgMeasure μ σ δ)
      (-1 / partitionZ μ σ δ * dZdMu μ σ δ + 1 / σ)).sub
    ((integrable_bgF1 hσ μ δ).const_mul (1 / σ))).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  simp only [scoreMu_def, bgF1_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]

/-- For `0 < σ`, the single-observation `σ`-score is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_scoreSigma {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Integrable (fun x ↦ scoreSigma 1 (fun _ ↦ x) μ σ δ) (bgMeasure μ σ δ) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  have ht : -1 / σ < 1 / σ := by rw [div_lt_div_iff_of_pos_right hσ]; norm_num
  have h0 := integrable_const (μ := bgMeasure μ σ δ)
    (-1 / partitionZ μ σ δ * dZdSigma μ σ δ - 1 / σ)
  have h1 := ((integrable_pow_bgMeasure hσ μ δ 1).sub
    ((integrable_pow_bgMeasure hσ μ δ 0).const_mul μ)).const_mul (1 / σ ^ 2)
  have he1 := (integrable_pow_mul_exp_bgMeasure hσ μ δ 1 ht).const_mul (Real.exp (μ / σ) / σ ^ 2)
  have he0 := (integrable_pow_mul_exp_bgMeasure hσ μ δ 0 ht).const_mul
    (μ * Real.exp (μ / σ) / σ ^ 2)
  refine ((h0.add h1).sub (he1.sub he0)).congr (ae_of_all _ fun x ↦ ?_)
  have hexp : Real.exp (-((x - μ) / σ)) = Real.exp (μ / σ) * Real.exp ((-1 / σ) * x) := by
    rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
  dsimp only [Pi.sub_apply, Pi.add_apply]
  simp only [scoreSigma_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, pow_zero, pow_one, one_mul, hexp]
  ring

private lemma abs_x_mul_one_sub_div_le (δ x : ℝ) :
    |x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)| ≤ |x| := by
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - δ * x) ^ 2 + 1)]
  have hq : 2 * |1 - δ * x| ≤ (1 - δ * x) ^ 2 + 1 := by
    rw [← sq_abs (1 - δ * x)]; nlinarith [sq_nonneg (|1 - δ * x| - 1)]
  calc
    |x| * |1 - δ * x| / ((1 - δ * x) ^ 2 + 1)
      ≤ |x| * ((1 - δ * x) ^ 2 + 1) / ((1 - δ * x) ^ 2 + 1) := by
        gcongr; linarith [abs_nonneg (1 - δ * x)]
    _ = |x| := by
        have hpos : (1 - δ * x) ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hpos]

/-- For `0 < σ`, the single-observation `δ`-score is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_scoreDelta {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Integrable (fun x ↦ scoreDelta 1 (fun _ ↦ x) μ σ δ) (bgMeasure μ σ δ) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  have hc : Continuous (fun x ↦ scoreDelta 1 (fun _ ↦ x) μ σ δ) := by
    have heq : (fun x ↦ scoreDelta 1 (fun _ ↦ x) μ σ δ) = fun x ↦
        -(1 : ℝ) / partitionZ μ σ δ * dZdDelta μ σ δ -
          2 * (x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)) := by
      ext x; simp [scoreDelta_def]
    rw [heq]
    exact Continuous.sub continuous_const (Continuous.const_mul
      (Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)) 2)
  have hb := (integrable_const (μ := bgMeasure μ σ δ)
      (|-(1 : ℝ) / partitionZ μ σ δ * dZdDelta μ σ δ|)).add
    ((integrable_pow_bgMeasure hσ μ δ 1).abs.const_mul 2)
  refine hb.mono' hc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [scoreDelta_def]
  simp only [Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, Pi.add_apply, pow_one]
  have hsub := abs_sub_le (-(1 : ℝ) / partitionZ μ σ δ * dZdDelta μ σ δ) 0
    (2 * (x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)))
  rw [sub_zero, zero_sub, abs_neg] at hsub
  have hab2 : |2 * (x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1))| =
      2 * |x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)| := by
    rw [abs_mul, abs_of_nonneg zero_le_two]
  have hx := abs_x_mul_one_sub_div_le δ x
  have h1 : |-1 / partitionZ μ σ δ * dZdDelta μ σ δ| =
      |-(1 : ℝ) / partitionZ μ σ δ * dZdDelta μ σ δ| := by ring_nf
  linarith

/-- Zero-mean score identity for `μ`: `E[∂ℓ₁/∂μ] = 0` for `0 < σ`. -/
theorem integral_scoreMu_eq_zero {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x, scoreMu 1 (fun _ ↦ x) μ σ δ ∂bgMeasure μ σ δ = 0 := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  have heq : (fun x ↦ scoreMu 1 (fun _ ↦ x) μ σ δ) =
      fun x ↦ (-1 / partitionZ μ σ δ * dZdMu μ σ δ + 1 / σ) - (1 / σ) * bgF1 μ σ x := by
    ext x; simp [scoreMu_def, bgF1_def]
  rw [heq, integral_sub (integrable_const _) ((integrable_bgF1 hσ μ δ).const_mul (1 / σ)),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_bgF1 hσ μ δ, dZdMu_def]
  field_simp [hσ.ne', (partitionZ_pos μ σ δ).ne']; ring

/-- Zero-mean score identity for `σ`: `E[∂ℓ₁/∂σ] = 0` for `0 < σ`. -/
theorem integral_scoreSigma_eq_zero {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x, scoreSigma 1 (fun _ ↦ x) μ σ δ ∂bgMeasure μ σ δ = 0 := by
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ (integrable_scoreSigma hσ μ δ)]
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  let Q : ℝ → ℝ := fun e ↦ ((1 - δ * μ) ^ 2 + 1) +
    (2 * δ * σ * (1 - δ * μ)) * Real.log e + (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2
  have hae : (fun e : ℝ ↦ Q e * scoreSigma 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ)
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (-1 / partitionZ μ σ δ * dZdSigma μ σ δ) * (Q e * (1 : ℝ)) +
        (1 / σ) * (Q e * (-1 - (1 - e) * Real.log e)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    have hs : scoreSigma 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ =
        (-1 / partitionZ μ σ δ * dZdSigma μ σ δ) + (1 / σ) * (-1 - (1 - e) * Real.log e) := by
      simp only [scoreSigma_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hlog, Real.exp_log he]
      field_simp [hσ.ne']; ring
    rw [hs]; ring
  have hQint : Integrable (fun e : ℝ ↦ Q e * (1 : ℝ)) (expMeasure 1) := by
    refine (((integrable_log_pow_expMeasure 0).const_mul ((1 - δ * μ) ^ 2 + 1)).add
      ((integrable_log_pow_expMeasure 1).const_mul (2 * δ * σ * (1 - δ * μ)))).add
      ((integrable_log_pow_expMeasure 2).const_mul (δ ^ 2 * σ ^ 2)) |>.congr
      (ae_of_all _ fun e ↦ by
        dsimp only [Q, Pi.add_apply]; simp only [pow_zero, pow_one, mul_one])
  have hOpInt : Integrable (fun e : ℝ ↦ Q e * (-1 - (1 - e) * Real.log e)) (expMeasure 1) := by
    refine (((integrable_sigma_op_mul_log_pow_expMeasure 0).const_mul
        ((1 - δ * μ) ^ 2 + 1)).add
      ((integrable_sigma_op_mul_log_pow_expMeasure 1).const_mul (2 * δ * σ * (1 - δ * μ)))).add
      ((integrable_sigma_op_mul_log_pow_expMeasure 2).const_mul (δ ^ 2 * σ ^ 2)) |>.congr
      (ae_of_all _ fun e ↦ by
        dsimp only [Q, Pi.add_apply]; simp only [pow_zero, pow_one, mul_one]; ring)
  rw [integral_congr_ae hae, integral_add (hQint.const_mul _) (hOpInt.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_poly2_mul_expMeasure _ _ _ (fun k ↦ by simpa using integrable_log_pow_expMeasure k),
    integral_poly2_mul_expMeasure _ _ _ integrable_sigma_op_mul_log_pow_expMeasure]
  simp only [one_mul, integral_log_pow_expMeasure, integral_sigma_op_mul_log_pow_expMeasure]
  rw [gammaLogMoment_one_eq 0, gammaLogMoment_one_eq 1, gammaLogMoment_one_eq 2,
    incompleteLogExpMoment_zero_top le_rfl, incompleteLogExpMoment_one_top_eq,
    incompleteLogExpMoment_two_top_eq, dZdSigma_def, partitionZ_def]
  simp only [pow_zero, one_mul, pow_one, neg_zero, Real.exp_zero, Nat.cast_zero, zero_mul,
    Nat.cast_one, Nat.cast_ofNat, even_two, Even.neg_one_pow]
  field_simp [hσ.ne', hZ.ne']; ring

private lemma gumbel_second_moment_eq {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ =
      σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  have hvar := variance_eq_sub (TauCeti.Probability.memLp_id_gumbelMeasure μ σ 2)
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [TauCeti.Probability.variance_id_gumbelMeasure hσ μ,
    TauCeti.Probability.integral_id_gumbelMeasure hσ μ] at hvar
  linarith

/-- Zero-mean score identity for `δ`: `E[∂ℓ₁/∂δ] = 0` for `0 < σ`. -/
theorem integral_scoreDelta_eq_zero {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x, scoreDelta 1 (fun _ ↦ x) μ σ δ ∂bgMeasure μ σ δ = 0 := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  have hg_bg : Integrable (fun x ↦ x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)) (bgMeasure μ σ δ) := by
    refine (((integrable_scoreDelta hσ μ δ).sub
      (integrable_const (μ := bgMeasure μ σ δ)
        (-1 / partitionZ μ σ δ * dZdDelta μ σ δ))).const_mul (-1 / 2)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    simp only [scoreDelta_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    ring
  have hpart :
      ∫ x, x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1) ∂bgMeasure μ σ δ =
        (partitionZ μ σ δ)⁻¹ * ∫ y, (y - δ * y ^ 2) ∂TauCeti.Probability.gumbelMeasure μ σ := by
    rw [integral_bgMeasure_eq, show (fun y ↦ bgPDFReal μ σ δ y •
        (y * (1 - δ * y) / ((1 - δ * y) ^ 2 + 1))) =
        fun y ↦ (partitionZ μ σ δ)⁻¹ *
          (TauCeti.Probability.gumbelPDFReal μ σ y • (y - δ * y ^ 2)) from
        funext fun y ↦ by
          rw [bgPDFReal_of_pos hσ, smul_eq_mul, smul_eq_mul]
          have hq : (1 - δ * y) ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hq],
      integral_const_mul, ← TauCeti.Probability.integral_gumbelMeasure_eq]
  have hy1 : Integrable (fun y : ℝ ↦ y) (TauCeti.Probability.gumbelMeasure μ σ) :=
    memLp_one_iff_integrable.1 (TauCeti.Probability.memLp_id_gumbelMeasure μ σ 1)
  have hy2 : Integrable (fun y : ℝ ↦ y ^ 2) (TauCeti.Probability.gumbelMeasure μ σ) := by
    have hm := TauCeti.Probability.memLp_id_gumbelMeasure μ σ 2
    simpa only [Pi.pow_apply, id_eq] using
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
  have heq : (fun x ↦ scoreDelta 1 (fun _ ↦ x) μ σ δ) =
      fun x ↦ (-1 / partitionZ μ σ δ * dZdDelta μ σ δ) -
        2 * (x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)) := by
    ext x; simp [scoreDelta_def]
  rw [heq, integral_sub (integrable_const _) (hg_bg.const_mul 2), integral_const, smul_eq_mul,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul, hpart,
    integral_sub hy1 (hy2.const_mul δ), integral_const_mul,
    TauCeti.Probability.integral_id_gumbelMeasure hσ μ, gumbel_second_moment_eq hσ μ, dZdDelta_def]
  field_simp [hZ.ne']; ring

/-! ### Fisher information matrix, Bartlett identities, positivity, and printed matrix errata -/

/-- Canonical Fisher information matrix `I_X(Θ)_{jk} = E[(∂ℓ₁/∂θ_j)(∂ℓ₁/∂θ_k)]` under
`bgMeasure μ σ δ`. -/
@[expose] def bgFisherMatrix (μ σ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k ↦ ∫ x, bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k ∂bgMeasure μ σ δ

theorem bgFisherMatrix_apply (μ σ δ : ℝ) (j k : Fin 3) :
    bgFisherMatrix μ σ δ j k =
      ∫ x, bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k ∂bgMeasure μ σ δ := rfl

/-- Symmetry of the Fisher information matrix `bgFisherMatrix μ σ δ`. -/
theorem bgFisherMatrix_isSymm (μ σ δ : ℝ) : (bgFisherMatrix μ σ δ).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, bgFisherMatrix_apply, mul_comm]

/-- For `0 < σ`, every squared score component is integrable under `bgMeasure μ σ δ`. -/
theorem integrable_bgScoreVec_sq {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j : Fin 3) :
    Integrable (fun x ↦ (bgScoreVec μ σ δ x j) ^ 2) (bgMeasure μ σ δ) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  have ht : -2 / σ < 1 / σ := by rw [div_lt_div_iff_of_pos_right hσ]; norm_num
  have hsq2 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a + b)]
  have hsq1 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a - b)]
  have hexp_sq (x : ℝ) :
      (Real.exp (-((x - μ) / σ))) ^ 2 = Real.exp (2 * μ / σ) * Real.exp ((-2 / σ) * x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
  fin_cases j
  · have hmeas := ((integrable_scoreMu hσ μ δ).aestronglyMeasurable).pow 2
    let c0 := |-1 / partitionZ μ σ δ * dZdMu μ σ δ + 1 / σ|
    have hb : Integrable (fun x ↦ 2 * c0 ^ 2 * x ^ 0 +
        (2 * Real.exp (2 * μ / σ) / σ ^ 2) * (x ^ 0 * Real.exp ((-2 / σ) * x)))
        (bgMeasure μ σ δ) :=
      ((integrable_pow_bgMeasure hσ μ δ 0).const_mul _).add
        ((integrable_pow_mul_exp_bgMeasure hσ μ δ 0 ht).const_mul _)
    refine hb.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (scoreMu 1 (fun _ ↦ x) μ σ δ) ^ 2 ≤ _
    simp only [scoreMu_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, pow_zero, mul_one, one_mul]
    have h1 := hsq2 (-1 / partitionZ μ σ δ * dZdMu μ σ δ + 1 / σ)
      (1 / σ * Real.exp (-((x - μ) / σ)))
    rw [show c0 ^ 2 = (-1 / partitionZ μ σ δ * dZdMu μ σ δ + 1 / σ) ^ 2 from sq_abs _]
    have he2 : 2 * (1 / σ * Real.exp (-((x - μ) / σ))) ^ 2 =
        2 * Real.exp (2 * μ / σ) / σ ^ 2 * Real.exp ((-2 / σ) * x) := by
      rw [mul_pow, hexp_sq]; ring
    linarith
  · have hmeas := ((integrable_scoreSigma hσ μ δ).aestronglyMeasurable).pow 2
    let c0 := |-1 / partitionZ μ σ δ * dZdSigma μ σ δ - 1 / σ|
    have hpol := ((integrable_pow_bgMeasure hσ μ δ 2).const_mul (8 / σ ^ 4)).add
      ((integrable_pow_bgMeasure hσ μ δ 0).const_mul (2 * c0 ^ 2 + 8 * μ ^ 2 / σ ^ 4))
    have hex := ((integrable_pow_mul_exp_bgMeasure hσ μ δ 2 ht).const_mul
      (8 * Real.exp (2 * μ / σ) / σ ^ 4)).add
      ((integrable_pow_mul_exp_bgMeasure hσ μ δ 0 ht).const_mul
        (8 * μ ^ 2 * Real.exp (2 * μ / σ) / σ ^ 4))
    refine (hpol.add hex).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (scoreSigma 1 (fun _ ↦ x) μ σ δ) ^ 2 ≤ _
    simp only [scoreSigma_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, pow_zero, one_mul, Pi.add_apply]
    have h1 := hsq1 (-1 / partitionZ μ σ δ * dZdSigma μ σ δ - 1 / σ)
      (1 / σ ^ 2 * ((x - μ) * (1 - Real.exp (-((x - μ) / σ)))))
    have h2 : (1 / σ ^ 2 * ((x - μ) * (1 - Real.exp (-((x - μ) / σ))))) ^ 2 ≤
        2 / σ ^ 4 * ((x - μ) ^ 2 + (x - μ) ^ 2 * (Real.exp (-((x - μ) / σ))) ^ 2) := by
      have h1e := hsq2 1 (Real.exp (-((x - μ) / σ)))
      have hnn : 0 ≤ (x - μ) ^ 2 / σ ^ 4 := by positivity
      calc
        (1 / σ ^ 2 * ((x - μ) * (1 - Real.exp (-((x - μ) / σ))))) ^ 2
          = ((x - μ) ^ 2 / σ ^ 4) * (1 - Real.exp (-((x - μ) / σ))) ^ 2 := by ring
        _ ≤ ((x - μ) ^ 2 / σ ^ 4) * (2 * 1 ^ 2 + 2 * (Real.exp (-((x - μ) / σ))) ^ 2) :=
          mul_le_mul_of_nonneg_left h1e hnn
        _ = 2 / σ ^ 4 * ((x - μ) ^ 2 + (x - μ) ^ 2 * (Real.exp (-((x - μ) / σ))) ^ 2) := by ring
    have h3 : (x - μ) ^ 2 * (Real.exp (-((x - μ) / σ))) ^ 2 ≤
        (2 * x ^ 2 + 2 * μ ^ 2) * (Real.exp (-((x - μ) / σ))) ^ 2 :=
      mul_le_mul_of_nonneg_right (hsq2 x μ) (sq_nonneg _)
    have h5 : 2 / σ ^ 4 * ((x - μ) ^ 2 + (x - μ) ^ 2 * (Real.exp (-((x - μ) / σ))) ^ 2) ≤
        2 / σ ^ 4 * ((2 * x ^ 2 + 2 * μ ^ 2) +
          (2 * x ^ 2 + 2 * μ ^ 2) * (Real.exp (-((x - μ) / σ))) ^ 2) := by
      have hxm := hsq2 x μ
      have hinv : 0 ≤ 2 / σ ^ 4 := by positivity
      gcongr
    have h6 : 2 * (1 / σ ^ 2 * ((x - μ) * (1 - Real.exp (-((x - μ) / σ))))) ^ 2 ≤
        4 / σ ^ 4 * ((2 * x ^ 2 + 2 * μ ^ 2) +
          (2 * x ^ 2 + 2 * μ ^ 2) * (Real.exp (-((x - μ) / σ))) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left (h2.trans h5) zero_le_two
      refine hm.trans_eq ?_; ring
    have h4 : (-1 / partitionZ μ σ δ * dZdSigma μ σ δ - 1 / σ +
        1 / σ ^ 2 * ((x - μ) * (1 - Real.exp (-((x - μ) / σ))))) ^ 2 ≤
        2 * c0 ^ 2 + 4 / σ ^ 4 * ((2 * x ^ 2 + 2 * μ ^ 2) +
          (2 * x ^ 2 + 2 * μ ^ 2) * (Real.exp (-((x - μ) / σ))) ^ 2) := by
      rw [show c0 ^ 2 = (-1 / partitionZ μ σ δ * dZdSigma μ σ δ - 1 / σ) ^ 2 from sq_abs _]
      linarith
    refine h4.trans_eq ?_
    rw [hexp_sq]; ring
  · have hmeas := ((integrable_scoreDelta hσ μ δ).aestronglyMeasurable).pow 2
    let c0 := |-(1 : ℝ) / partitionZ μ σ δ * dZdDelta μ σ δ|
    have hb : Integrable (fun x ↦ 2 * c0 ^ 2 * x ^ 0 + 8 * x ^ 2) (bgMeasure μ σ δ) :=
      ((integrable_pow_bgMeasure hσ μ δ 0).const_mul _).add
        ((integrable_pow_bgMeasure hσ μ δ 2).const_mul 8)
    refine hb.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (scoreDelta 1 (fun _ ↦ x) μ σ δ) ^ 2 ≤ _
    simp only [scoreDelta_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, pow_zero, mul_one]
    have hsq1' : (2 * (x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1))) ^ 2 ≤ 4 * x ^ 2 := by
      have hab : |2 * (x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1))| ≤ 2 * |x| := by
        rw [abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (abs_x_mul_one_sub_div_le δ x) zero_le_two
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hpow; nlinarith [sq_abs x]
    have h1 := hsq2 (-1 / partitionZ μ σ δ * dZdDelta μ σ δ)
      (2 * (x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)))
    rw [show c0 ^ 2 = (-1 / partitionZ μ σ δ * dZdDelta μ σ δ) ^ 2 from sq_abs _]
    linarith

/-- For `0 < σ`, every pairwise product of score components is integrable under `bgMeasure μ σ δ`.
-/
theorem integrable_bgScoreVec_mul {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j k : Fin 3) :
    Integrable (fun x ↦ bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k) (bgMeasure μ σ δ) := by
  have hm (m : Fin 3) : AEStronglyMeasurable (fun x ↦ bgScoreVec μ σ δ x m) (bgMeasure μ σ δ) := by
    fin_cases m
    · exact (integrable_scoreMu hσ μ δ).aestronglyMeasurable
    · exact (integrable_scoreSigma hσ μ δ).aestronglyMeasurable
    · exact (integrable_scoreDelta hσ μ δ).aestronglyMeasurable
  refine ((integrable_bgScoreVec_sq hσ μ δ j).add (integrable_bgScoreVec_sq hσ μ δ k)).mono'
    ((hm j).mul (hm k)) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|bgScoreVec μ σ δ x j| - |bgScoreVec μ σ δ x k|),
    sq_abs (bgScoreVec μ σ δ x j), sq_abs (bgScoreVec μ σ δ x k)]

/-- Quadratic form of the Fisher information matrix `bgFisherMatrix μ σ δ` is always nonnegative. -/
theorem quadForm_bgFisherMatrix_nonneg (μ σ δ : ℝ) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (bgFisherMatrix μ σ δ *ᵥ v) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · have hz : bgFisherMatrix μ σ δ = 0 := by
      ext j k; simp [bgFisherMatrix_apply, bgMeasure_of_nonpos hσ]
    rw [hz, Matrix.zero_mulVec, dotProduct_zero]
  · have hint (j k : Fin 3) :
        Integrable (fun x ↦ v j * (bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k * v k))
          (bgMeasure μ σ δ) :=
      ((integrable_bgScoreVec_mul hσ μ δ j k).mul_const (v k)).const_mul (v j)
    have hsum1 (x : ℝ) :
        ∑ j : Fin 3, ∑ k : Fin 3, v j * (bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k * v k) =
          (∑ j : Fin 3, v j * bgScoreVec μ σ δ x j) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hq : v ⬝ᵥ (bgFisherMatrix μ σ δ *ᵥ v) =
        ∫ x, (∑ j : Fin 3, v j * bgScoreVec μ σ δ x j) ^ 2 ∂bgMeasure μ σ δ := by
      calc
        v ⬝ᵥ (bgFisherMatrix μ σ δ *ᵥ v)
          = ∑ j : Fin 3, v j * ∑ k : Fin 3, bgFisherMatrix μ σ δ j k * v k := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ j : Fin 3, ∑ k : Fin 3,
              ∫ x, v j * (bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k * v k) ∂bgMeasure μ σ δ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [bgFisherMatrix_apply, ← integral_mul_const, ← integral_const_mul]
        _ = ∑ j : Fin 3, ∫ x, ∑ k : Fin 3,
              v j * (bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k * v k) ∂bgMeasure μ σ δ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact (integral_finsetSum _ fun k _ ↦ hint j k).symm
        _ = ∫ x, ∑ j : Fin 3, ∑ k : Fin 3,
              v j * (bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k * v k) ∂bgMeasure μ σ δ :=
              (integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k).symm
        _ = ∫ x, (∑ j : Fin 3, v j * bgScoreVec μ σ δ x j) ^ 2 ∂bgMeasure μ σ δ :=
              integral_congr_ae (ae_of_all _ hsum1)
    rw [hq]
    exact integral_nonneg fun x ↦ sq_nonneg _

/-- The Fisher information matrix `bgFisherMatrix μ σ δ` is positive semidefinite for all
parameters. -/
theorem bgFisherMatrix_posSemidef (μ σ δ : ℝ) : (bgFisherMatrix μ σ δ).PosSemidef := by
  have hh : (bgFisherMatrix μ σ δ).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, (bgFisherMatrix_isSymm μ σ δ).apply i j]
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
    (fun v ↦ by simpa only [star_trivial] using quadForm_bgFisherMatrix_nonneg μ σ δ v)

/-- For `0 < σ`, every entry of the single-observation Hessian `bgHessian 1` is integrable under
`bgMeasure μ σ δ`. -/
theorem integrable_bgHessian1 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j k : Fin 3) :
    Integrable (fun x ↦ bgHessian 1 (fun _ ↦ x) μ σ δ j k) (bgMeasure μ σ δ) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  fin_cases j <;> fin_cases k
  · refine ((integrable_const (μ := bgMeasure μ σ δ) (-fisherD 0 0 μ σ δ 1)).sub
      ((integrable_bgF1 hσ μ δ).const_mul (1 / σ ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
    simp [bgHessian_00, d2BgLogLikMu2_def]
  · refine ((integrable_const (μ := bgMeasure μ σ δ)
      (-fisherD 0 1 μ σ δ 1 - (1 : ℝ) / σ ^ 2)).add
      ((integrable_bgF2 hσ μ δ).const_mul (1 / σ ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
    simp [bgHessian_01, d2BgLogLikMuSigma_def]
  · simp [bgHessian_02, d2BgLogLikMuDelta_def]
  · refine ((integrable_const (μ := bgMeasure μ σ δ)
      (-fisherD 0 1 μ σ δ 1 - (1 : ℝ) / σ ^ 2)).add
      ((integrable_bgF2 hσ μ δ).const_mul (1 / σ ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
    simp [bgHessian_10, d2BgLogLikMuSigma_def]
  · refine ((integrable_const (μ := bgMeasure μ σ δ)
      (-fisherD 1 1 μ σ δ 1 + (1 : ℝ) / σ ^ 2)).sub
      ((integrable_bgF3 hσ μ δ).const_mul (1 / σ ^ 3))).congr (ae_of_all _ fun x ↦ ?_)
    simp [bgHessian_11, d2BgLogLikSigma2_def]
  · simp [bgHessian_12, d2BgLogLikSigmaDelta_def]
  · simp [bgHessian_20, d2BgLogLikMuDelta_def]
  · simp [bgHessian_21, d2BgLogLikSigmaDelta_def]
  · refine ((integrable_const (μ := bgMeasure μ σ δ) (-fisherD 2 2 μ σ δ 1)).sub
      ((integrable_bgF4 hσ μ δ).const_mul 2)).congr (ae_of_all _ fun x ↦ ?_)
    simp [bgHessian_22, d2BgLogLikDelta2_def]

private noncomputable def bgScoreRaw (μ σ δ x : ℝ) : Fin 3 → ℝ :=
  ![(1 - Real.exp (-((x - μ) / σ))) / σ,
    -1 / σ + (x - μ) * (1 - Real.exp (-((x - μ) / σ))) / σ ^ 2,
    -2 * x * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)]

private lemma integrable_bgScoreRaw {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j : Fin 3) :
    Integrable (fun x ↦ bgScoreRaw μ σ δ x j) (bgMeasure μ σ δ) := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  have hrel : (fun x ↦ bgScoreRaw μ σ δ x j) =
      fun x ↦ bgScoreVec μ σ δ x j + dZVec μ σ δ j / partitionZ μ σ δ := by
    ext x; fin_cases j <;> simp [bgScoreRaw, bgScoreVec_zero, bgScoreVec_one, bgScoreVec_two,
      dZVec_zero, dZVec_one, dZVec_two, scoreMu_def, scoreSigma_def, scoreDelta_def] <;> ring
  rw [hrel]
  fin_cases j
  · exact (integrable_scoreMu hσ μ δ).add (integrable_const _)
  · exact (integrable_scoreSigma hσ μ δ).add (integrable_const _)
  · exact (integrable_scoreDelta hσ μ δ).add (integrable_const _)

private lemma integral_bgScoreRaw {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j : Fin 3) :
    ∫ x, bgScoreRaw μ σ δ x j ∂bgMeasure μ σ δ = dZVec μ σ δ j / partitionZ μ σ δ := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  have hrel : (fun x ↦ bgScoreRaw μ σ δ x j) =
      fun x ↦ bgScoreVec μ σ δ x j + dZVec μ σ δ j / partitionZ μ σ δ := by
    ext x; fin_cases j <;> simp [bgScoreRaw, bgScoreVec_zero, bgScoreVec_one, bgScoreVec_two,
      dZVec_zero, dZVec_one, dZVec_two, scoreMu_def, scoreSigma_def, scoreDelta_def] <;> ring
  rw [hrel]
  fin_cases j
  · change ∫ x, scoreMu 1 (fun _ ↦ x) μ σ δ + dZdMu μ σ δ / partitionZ μ σ δ ∂bgMeasure μ σ δ =
      dZdMu μ σ δ / partitionZ μ σ δ
    rw [integral_add (integrable_scoreMu hσ μ δ) (integrable_const _),
      integral_scoreMu_eq_zero hσ μ δ, zero_add, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  · change ∫ x, scoreSigma 1 (fun _ ↦ x) μ σ δ +
        dZdSigma μ σ δ / partitionZ μ σ δ ∂bgMeasure μ σ δ =
      dZdSigma μ σ δ / partitionZ μ σ δ
    rw [integral_add (integrable_scoreSigma hσ μ δ) (integrable_const _),
      integral_scoreSigma_eq_zero hσ μ δ, zero_add, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  · change ∫ x, scoreDelta 1 (fun _ ↦ x) μ σ δ +
        dZdDelta μ σ δ / partitionZ μ σ δ ∂bgMeasure μ σ δ =
      dZdDelta μ σ δ / partitionZ μ σ δ
    rw [integral_add (integrable_scoreDelta hσ μ δ) (integrable_const _),
      integral_scoreDelta_eq_zero hσ μ δ, zero_add, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

private lemma integrable_bgScoreRaw_mul {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j k : Fin 3) :
    Integrable (fun x ↦ bgScoreRaw μ σ δ x j * bgScoreRaw μ σ δ x k) (bgMeasure μ σ δ) := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  have heq : (fun x ↦ bgScoreRaw μ σ δ x j * bgScoreRaw μ σ δ x k) =
      fun x ↦ bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k +
        (dZVec μ σ δ j / partitionZ μ σ δ) * bgScoreVec μ σ δ x k +
        (dZVec μ σ δ k / partitionZ μ σ δ) * bgScoreVec μ σ δ x j +
        (dZVec μ σ δ j / partitionZ μ σ δ) * (dZVec μ σ δ k / partitionZ μ σ δ) := by
    ext x
    have hj : bgScoreRaw μ σ δ x j = bgScoreVec μ σ δ x j + dZVec μ σ δ j / partitionZ μ σ δ := by
      fin_cases j <;> simp [bgScoreRaw, bgScoreVec_zero, bgScoreVec_one, bgScoreVec_two,
        dZVec_zero, dZVec_one, dZVec_two, scoreMu_def, scoreSigma_def, scoreDelta_def] <;> ring
    have hk : bgScoreRaw μ σ δ x k = bgScoreVec μ σ δ x k + dZVec μ σ δ k / partitionZ μ σ δ := by
      fin_cases k <;> simp [bgScoreRaw, bgScoreVec_zero, bgScoreVec_one, bgScoreVec_two,
        dZVec_zero, dZVec_one, dZVec_two, scoreMu_def, scoreSigma_def, scoreDelta_def] <;> ring
    rw [hj, hk]; ring
  have hs (m : Fin 3) : Integrable (fun x ↦ bgScoreVec μ σ δ x m) (bgMeasure μ σ δ) := by
    fin_cases m
    · exact integrable_scoreMu hσ μ δ
    · exact integrable_scoreSigma hσ μ δ
    · exact integrable_scoreDelta hσ μ δ
  rw [heq]
  exact (((integrable_bgScoreVec_mul hσ μ δ j k).add ((hs k).const_mul _)).add
    ((hs j).const_mul _)).add (integrable_const _)

private lemma bartlett_reduce {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j k : Fin 3)
    (hcore : ∫ x, (bgScoreRaw μ σ δ x j * bgScoreRaw μ σ δ x k +
        (bgHessian 1 (fun _ ↦ x) μ σ δ j k + fisherD j k μ σ δ 1)) ∂bgMeasure μ σ δ =
      d2ZMat μ σ δ j k / partitionZ μ σ δ) :
    bgFisherMatrix μ σ δ j k =
      - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ j k ∂bgMeasure μ σ δ := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  let cj := dZVec μ σ δ j / partitionZ μ σ δ
  let ck := dZVec μ σ δ k / partitionZ μ σ δ
  have hj : ∀ x, bgScoreVec μ σ δ x j = -cj + bgScoreRaw μ σ δ x j := fun x ↦ by
    fin_cases j <;> simp [cj, bgScoreRaw, bgScoreVec_zero, bgScoreVec_one, bgScoreVec_two,
      dZVec_zero, dZVec_one, dZVec_two, scoreMu_def, scoreSigma_def, scoreDelta_def] <;> ring
  have hk : ∀ x, bgScoreVec μ σ δ x k = -ck + bgScoreRaw μ σ δ x k := fun x ↦ by
    fin_cases k <;> simp [ck, bgScoreRaw, bgScoreVec_zero, bgScoreVec_one, bgScoreVec_two,
      dZVec_zero, dZVec_one, dZVec_two, scoreMu_def, scoreSigma_def, scoreDelta_def] <;> ring
  have hs (m : Fin 3) : ∫ x, bgScoreVec μ σ δ x m ∂bgMeasure μ σ δ = 0 := by
    fin_cases m
    · exact integral_scoreMu_eq_zero hσ μ δ
    · exact integral_scoreSigma_eq_zero hσ μ δ
    · exact integral_scoreDelta_eq_zero hσ μ δ
  have hsm (m : Fin 3) : Integrable (fun x ↦ bgScoreVec μ σ δ x m) (bgMeasure μ σ δ) := by
    fin_cases m
    · exact integrable_scoreMu hσ μ δ
    · exact integrable_scoreSigma hσ μ δ
    · exact integrable_scoreDelta hσ μ δ
  have hsub1 := integral_sub ((integrable_bgScoreRaw_mul hσ μ δ j k).sub
    ((integrable_bgScoreRaw hσ μ δ k).const_mul cj)) ((hsm j).const_mul ck)
  have hsub0 := integral_sub (integrable_bgScoreRaw_mul hσ μ δ j k)
    ((integrable_bgScoreRaw hσ μ δ k).const_mul cj)
  have hraw : ∫ x, bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k ∂bgMeasure μ σ δ =
      (∫ x, bgScoreRaw μ σ δ x j * bgScoreRaw μ σ δ x k ∂bgMeasure μ σ δ) - cj * ck := by
    have hsplit : (fun x ↦ bgScoreVec μ σ δ x j * bgScoreVec μ σ δ x k) =
        fun x ↦ (bgScoreRaw μ σ δ x j * bgScoreRaw μ σ δ x k - cj * bgScoreRaw μ σ δ x k) -
          ck * bgScoreVec μ σ δ x j := by
      ext x; rw [hj x, hk x]; ring
    rw [hsplit]
    dsimp only [Pi.sub_apply] at hsub1 hsub0
    rw [hsub1, hsub0, integral_const_mul, integral_const_mul, hs j, integral_bgScoreRaw hσ μ δ k]
    ring
  have hadd2 := integral_add (integrable_bgHessian1 hσ μ δ j k)
    (integrable_const (μ := bgMeasure μ σ δ) (fisherD j k μ σ δ 1))
  have hadd1 := integral_add (integrable_bgScoreRaw_mul hσ μ δ j k)
    ((integrable_bgHessian1 hσ μ δ j k).add
      (integrable_const (μ := bgMeasure μ σ δ) (fisherD j k μ σ δ 1)))
  dsimp only [Pi.add_apply] at hadd2 hadd1
  rw [hadd1, hadd2, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hcore
  have hD : fisherD j k μ σ δ 1 = d2ZMat μ σ δ j k / partitionZ μ σ δ - cj * ck := by
    rw [fisherD_def]; simp only [Nat.cast_one, cj, ck]; ring
  rw [bgFisherMatrix_apply, hraw]; linarith

private lemma bartlett_00 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgFisherMatrix μ σ δ 0 0 = - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 0 0 ∂bgMeasure μ σ δ := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  refine bartlett_reduce hσ μ δ 0 0 ?_
  have hint : Integrable (fun x ↦ bgScoreRaw μ σ δ x 0 * bgScoreRaw μ σ δ x 0 +
      (bgHessian 1 (fun _ ↦ x) μ σ δ 0 0 + fisherD 0 0 μ σ δ 1)) (bgMeasure μ σ δ) :=
    (integrable_bgScoreRaw_mul hσ μ δ 0 0).add
      ((integrable_bgHessian1 hσ μ δ 0 0).add
        (integrable_const (μ := bgMeasure μ σ δ) (fisherD 0 0 μ σ δ 1)))
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ hint]
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) *
      (bgScoreRaw μ σ δ (μ - σ * Real.log e) 0 * bgScoreRaw μ σ δ (μ - σ * Real.log e) 0 +
        (bgHessian 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ 0 0 + fisherD 0 0 μ σ δ 1)))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (1 / σ ^ 2) * ((((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * (1 - 3 * e + e ^ 2)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    simp only [bgScoreRaw, Matrix.cons_val_zero, bgHessian_00, d2BgLogLikMu2_def, bgF1_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hlog, Real.exp_log he]
    field_simp [hσ.ne']; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_poly2_mul_expMeasure _ _ _ integrable_quad_mul_log_pow_expMeasure]
  simp_rw [integral_quad_mul_log_pow_expMeasure]
  rw [gammaLogMoment_eq_iteratedDeriv_Gamma 0 zero_lt_one, iteratedDeriv_zero, Real.Gamma_one,
    d2ZMat_00, d2ZdMu2_def]
  simp only [Nat.cast_zero, zero_sub, zero_mul, Nat.cast_one, sub_self, mul_zero,
    Nat.cast_ofNat, mul_one]
  field_simp [hσ.ne']; ring

private lemma bartlett_01 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgFisherMatrix μ σ δ 0 1 = - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 0 1 ∂bgMeasure μ σ δ := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  refine bartlett_reduce hσ μ δ 0 1 ?_
  have hint : Integrable (fun x ↦ bgScoreRaw μ σ δ x 0 * bgScoreRaw μ σ δ x 1 +
      (bgHessian 1 (fun _ ↦ x) μ σ δ 0 1 + fisherD 0 1 μ σ δ 1)) (bgMeasure μ σ δ) :=
    (integrable_bgScoreRaw_mul hσ μ δ 0 1).add
      ((integrable_bgHessian1 hσ μ δ 0 1).add
        (integrable_const (μ := bgMeasure μ σ δ) (fisherD 0 1 μ σ δ 1)))
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ hint]
  let h : ℝ → ℝ := fun e ↦ -2 * (1 - e) - (1 - 3 * e + e ^ 2) * Real.log e
  have hi (k : ℕ) : Integrable (fun e : ℝ ↦ h e * (Real.log e) ^ k) (expMeasure 1) := by
    refine ((integrable_one_sub_mul_log_pow_expMeasure k).const_mul (-2)).sub
      (integrable_quad_mul_log_pow_expMeasure (k + 1)) |>.congr (ae_of_all _ fun e ↦ by
        dsimp only [h, Pi.sub_apply]; rw [pow_succ']; ring)
  have hv (k : ℕ) : ∫ e : ℝ, h e * (Real.log e) ^ k ∂expMeasure 1 =
      -(k : ℝ) * ((k : ℝ) - 1) * gammaLogMoment (k - 1) 1 := by
    have hmul : Integrable (fun e ↦ -2 * ((1 - e) * (Real.log e) ^ k)) (expMeasure 1) :=
      (integrable_one_sub_mul_log_pow_expMeasure k).const_mul (-2)
    have heq : (fun e : ℝ ↦ h e * (Real.log e) ^ k) =
        fun e ↦ -2 * ((1 - e) * (Real.log e) ^ k) -
          (1 - 3 * e + e ^ 2) * (Real.log e) ^ (k + 1) := by
      ext e; dsimp [h]; rw [pow_succ']; ring
    rw [heq, integral_sub hmul (integrable_quad_mul_log_pow_expMeasure (k + 1)),
      integral_const_mul, integral_one_sub_mul_log_pow_expMeasure k,
      integral_quad_mul_log_pow_expMeasure (k + 1)]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, show m + 1 + 1 - 2 = m by omega]
      push_cast; ring
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) *
      (bgScoreRaw μ σ δ (μ - σ * Real.log e) 0 * bgScoreRaw μ σ δ (μ - σ * Real.log e) 1 +
        (bgHessian 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ 0 1 + fisherD 0 1 μ σ δ 1)))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (1 / σ ^ 2) * ((((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * h e) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    simp only [bgScoreRaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      bgHessian_01, d2BgLogLikMuSigma_def, bgF2_def, Nat.cast_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hlog, Real.exp_log he]
    dsimp [h]; field_simp [hσ.ne']; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_poly2_mul_expMeasure _ _ _ hi,
    hv 0, hv 1, hv 2, gammaLogMoment_one_eq 1, incompleteLogExpMoment_one_top_eq,
    d2ZMat_01, d2ZdMuSigma_def]
  simp only [Nat.cast_zero, neg_zero, zero_mul, Nat.cast_one, sub_self, mul_zero,
    Nat.cast_ofNat, pow_one]
  field_simp [hσ.ne']; ring

private lemma bartlett_02 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgFisherMatrix μ σ δ 0 2 = - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 0 2 ∂bgMeasure μ σ δ := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  refine bartlett_reduce hσ μ δ 0 2 ?_
  have hint : Integrable (fun x ↦ bgScoreRaw μ σ δ x 0 * bgScoreRaw μ σ δ x 2 +
      (bgHessian 1 (fun _ ↦ x) μ σ δ 0 2 + fisherD 0 2 μ σ δ 1)) (bgMeasure μ σ δ) :=
    (integrable_bgScoreRaw_mul hσ μ δ 0 2).add
      ((integrable_bgHessian1 hσ μ δ 0 2).add
        (integrable_const (μ := bgMeasure μ σ δ) (fisherD 0 2 μ σ δ 1)))
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ hint]
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) *
      (bgScoreRaw μ σ δ (μ - σ * Real.log e) 0 * bgScoreRaw μ σ δ (μ - σ * Real.log e) 2 +
        (bgHessian 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ 0 2 + fisherD 0 2 μ σ δ 1)))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (1 / σ) * ((-2 * μ * (1 - δ * μ) + 2 * σ * (1 - 2 * δ * μ) * Real.log e +
        (2 * δ * σ ^ 2) * (Real.log e) ^ 2) * (1 - e)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    have hq : (1 - δ * (μ - σ * Real.log e)) ^ 2 + 1 ≠ 0 := by positivity
    simp only [bgScoreRaw, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, bgHessian_02, d2BgLogLikMuDelta_def, hlog, Real.exp_log he]
    field_simp [hσ.ne', hq]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_poly2_mul_expMeasure _ _ _ integrable_one_sub_mul_log_pow_expMeasure]
  simp_rw [integral_one_sub_mul_log_pow_expMeasure]
  rw [gammaLogMoment_one_eq 0, gammaLogMoment_one_eq 1,
    incompleteLogExpMoment_zero_top le_rfl, incompleteLogExpMoment_one_top_eq,
    d2ZMat_02, d2ZdMuDelta_def]
  simp only [Nat.cast_zero, neg_zero, zero_mul, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, neg_zero, Real.exp_zero, one_mul]
  field_simp [hσ.ne']; ring

private lemma bartlett_11 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgFisherMatrix μ σ δ 1 1 = - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 1 1 ∂bgMeasure μ σ δ := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  refine bartlett_reduce hσ μ δ 1 1 ?_
  have hint : Integrable (fun x ↦ bgScoreRaw μ σ δ x 1 * bgScoreRaw μ σ δ x 1 +
      (bgHessian 1 (fun _ ↦ x) μ σ δ 1 1 + fisherD 1 1 μ σ δ 1)) (bgMeasure μ σ δ) :=
    (integrable_bgScoreRaw_mul hσ μ δ 1 1).add
      ((integrable_bgHessian1 hσ μ δ 1 1).add
        (integrable_const (μ := bgMeasure μ σ δ) (fisherD 1 1 μ σ δ 1)))
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ hint]
  let h : ℝ → ℝ := fun e ↦ 2 + 4 * (1 - e) * Real.log e + (1 - 3 * e + e ^ 2) * (Real.log e) ^ 2
  have hi (k : ℕ) : Integrable (fun e : ℝ ↦ h e * (Real.log e) ^ k) (expMeasure 1) := by
    refine (((integrable_log_pow_expMeasure k).const_mul 2).add
      ((integrable_one_sub_mul_log_pow_expMeasure (k + 1)).const_mul 4)).add
      (integrable_quad_mul_log_pow_expMeasure (k + 2)) |>.congr (ae_of_all _ fun e ↦ by
        dsimp only [h, Pi.add_apply]
        rw [show (Real.log e) ^ (k + 2) = (Real.log e) ^ 2 * (Real.log e) ^ k by ring,
          pow_succ']; ring)
  have hv (k : ℕ) : ∫ e : ℝ, h e * (Real.log e) ^ k ∂expMeasure 1 =
      ((k : ℝ) ^ 2 - (k : ℝ)) * gammaLogMoment k 1 := by
    have h12 : Integrable
        (fun e ↦ 2 * (Real.log e) ^ k + 4 * ((1 - e) * (Real.log e) ^ (k + 1))) (expMeasure 1) :=
      ((integrable_log_pow_expMeasure k).const_mul 2).add
        ((integrable_one_sub_mul_log_pow_expMeasure (k + 1)).const_mul 4)
    have heq : (fun e : ℝ ↦ h e * (Real.log e) ^ k) =
        fun e ↦ (2 * (Real.log e) ^ k + 4 * ((1 - e) * (Real.log e) ^ (k + 1))) +
          (1 - 3 * e + e ^ 2) * (Real.log e) ^ (k + 2) := by
      ext e; dsimp [h]; rw [show (Real.log e) ^ (k + 2) = (Real.log e) ^ 2 * (Real.log e) ^ k by
        ring, pow_succ']; ring
    rw [heq, integral_add h12 (integrable_quad_mul_log_pow_expMeasure (k + 2)),
      integral_add ((integrable_log_pow_expMeasure k).const_mul 2)
        ((integrable_one_sub_mul_log_pow_expMeasure (k + 1)).const_mul 4),
      integral_const_mul, integral_const_mul, integral_log_pow_expMeasure k,
      integral_one_sub_mul_log_pow_expMeasure (k + 1), integral_quad_mul_log_pow_expMeasure (k + 2)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) *
      (bgScoreRaw μ σ δ (μ - σ * Real.log e) 1 * bgScoreRaw μ σ δ (μ - σ * Real.log e) 1 +
        (bgHessian 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ 1 1 + fisherD 1 1 μ σ δ 1)))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (1 / σ ^ 2) * ((((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) * h e) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    simp only [bgScoreRaw, Matrix.cons_val_one, bgHessian_11, d2BgLogLikSigma2_def,
      bgF3_def, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hlog,
      Real.exp_log he]
    dsimp [h]; field_simp [hσ.ne']; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_poly2_mul_expMeasure _ _ _ hi,
    hv 0, hv 1, hv 2, gammaLogMoment_one_eq 2, incompleteLogExpMoment_two_top_eq,
    d2ZMat_11, d2ZdSigma2_def]
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, Nat.cast_one,
    one_pow, sub_self, Nat.cast_ofNat, even_two, Even.neg_one_pow, one_mul]
  field_simp [hσ.ne']; ring

private lemma bartlett_12 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgFisherMatrix μ σ δ 1 2 = - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 1 2 ∂bgMeasure μ σ δ := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  refine bartlett_reduce hσ μ δ 1 2 ?_
  have hint : Integrable (fun x ↦ bgScoreRaw μ σ δ x 1 * bgScoreRaw μ σ δ x 2 +
      (bgHessian 1 (fun _ ↦ x) μ σ δ 1 2 + fisherD 1 2 μ σ δ 1)) (bgMeasure μ σ δ) :=
    (integrable_bgScoreRaw_mul hσ μ δ 1 2).add
      ((integrable_bgHessian1 hσ μ δ 1 2).add
        (integrable_const (μ := bgMeasure μ σ δ) (fisherD 1 2 μ σ δ 1)))
  rw [integral_bgMeasure_eq_expMeasure hσ μ δ hint]
  have hae : (fun e : ℝ ↦ (((1 - δ * μ) ^ 2 + 1) + (2 * δ * σ * (1 - δ * μ)) * Real.log e +
        (δ ^ 2 * σ ^ 2) * (Real.log e) ^ 2) *
      (bgScoreRaw μ σ δ (μ - σ * Real.log e) 1 * bgScoreRaw μ σ δ (μ - σ * Real.log e) 2 +
        (bgHessian 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ 1 2 + fisherD 1 2 μ σ δ 1)))
      =ᵐ[expMeasure 1]
      fun e : ℝ ↦ (1 / σ) * ((-2 * μ * (1 - δ * μ) + 2 * σ * (1 - 2 * δ * μ) * Real.log e +
        (2 * δ * σ ^ 2) * (Real.log e) ^ 2) * (-1 - (1 - e) * Real.log e)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e (he : 0 < e)
    have hlog : -((μ - σ * Real.log e - μ) / σ) = Real.log e := by field_simp [hσ.ne']; ring
    have hq : (1 - δ * (μ - σ * Real.log e)) ^ 2 + 1 ≠ 0 := by positivity
    have hb1 : bgScoreRaw μ σ δ (μ - σ * Real.log e) 1 =
        (-1 - (1 - e) * Real.log e) / σ := by
      change -1 / σ + (μ - σ * Real.log e - μ) *
        (1 - Real.exp (-((μ - σ * Real.log e - μ) / σ))) / σ ^ 2 = _
      rw [hlog, Real.exp_log he]; field_simp [hσ.ne']; ring
    have hb2 : bgScoreRaw μ σ δ (μ - σ * Real.log e) 2 =
        -2 * (μ - σ * Real.log e) * (1 - δ * (μ - σ * Real.log e)) /
          ((1 - δ * (μ - σ * Real.log e)) ^ 2 + 1) := rfl
    have hh : bgHessian 1 (fun _ ↦ μ - σ * Real.log e) μ σ δ 1 2 =
        -fisherD 1 2 μ σ δ 1 := by
      rw [bgHessian_12, d2BgLogLikSigmaDelta_def]
    rw [hb1, hb2, hh]
    field_simp [hσ.ne', hq]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_poly2_mul_expMeasure _ _ _ integrable_sigma_op_mul_log_pow_expMeasure]
  simp_rw [integral_sigma_op_mul_log_pow_expMeasure]
  rw [gammaLogMoment_one_eq 1, gammaLogMoment_one_eq 2,
    incompleteLogExpMoment_one_top_eq, incompleteLogExpMoment_two_top_eq,
    d2ZMat_12, d2ZdSigmaDelta_def]
  simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat, pow_one, even_two,
    Even.neg_one_pow]
  field_simp [hσ.ne']; ring

private lemma bartlett_22 {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgFisherMatrix μ σ δ 2 2 = - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 2 2 ∂bgMeasure μ σ δ := by
  refine bartlett_reduce hσ μ δ 2 2 ?_
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  have hrel : (fun y ↦ bgPDFReal μ σ δ y *
      (bgScoreRaw μ σ δ y 2 * bgScoreRaw μ σ δ y 2 +
        (bgHessian 1 (fun _ ↦ y) μ σ δ 2 2 + fisherD 2 2 μ σ δ 1))) =
      fun y ↦ (partitionZ μ σ δ)⁻¹ *
        (TauCeti.Probability.gumbelPDFReal μ σ y • (2 * y ^ 2)) := by
    ext y
    have hq : (1 - δ * y) ^ 2 + 1 ≠ 0 := by positivity
    rw [bgPDFReal_of_pos hσ, smul_eq_mul]
    simp only [bgScoreRaw, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, bgHessian_22,
      d2BgLogLikDelta2_def, bgF4_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    field_simp [hq]; ring
  rw [integral_bgMeasure_eq]
  simp only [smul_eq_mul]
  rw [hrel, integral_const_mul, ← TauCeti.Probability.integral_gumbelMeasure_eq,
    integral_const_mul, gumbel_second_moment_eq hσ μ, d2ZMat_22, d2ZdDelta2_def]
  ring

/-- **All six Bartlett identities**: for `0 < σ`, `bgFisherMatrix μ σ δ j k` equals the negative
expectation of the `(j, k)` second partial derivative of `bgLogLik₁` under `bgMeasure μ σ δ`. -/
theorem bgFisherMatrix_eq_neg_integral_bgHessian {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (j k : Fin 3) :
    bgFisherMatrix μ σ δ j k =
      - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ j k ∂bgMeasure μ σ δ := by
  have hsym_H : ∀ x, bgHessian 1 (fun _ ↦ x) μ σ δ j k = bgHessian 1 (fun _ ↦ x) μ σ δ k j :=
    fun x ↦ (bgHessian_isSymm 1 (fun _ ↦ x) μ σ δ).apply k j
  have hsym_I : bgFisherMatrix μ σ δ j k = bgFisherMatrix μ σ δ k j :=
    (bgFisherMatrix_isSymm μ σ δ).apply k j
  fin_cases j <;> fin_cases k
  · exact bartlett_00 hσ μ δ
  · exact bartlett_01 hσ μ δ
  · exact bartlett_02 hσ μ δ
  · rw [hsym_I, integral_congr_ae (ae_of_all _ hsym_H)]; exact bartlett_01 hσ μ δ
  · exact bartlett_11 hσ μ δ
  · exact bartlett_12 hσ μ δ
  · rw [hsym_I, integral_congr_ae (ae_of_all _ hsym_H)]; exact bartlett_02 hσ μ δ
  · rw [hsym_I, integral_congr_ae (ae_of_all _ hsym_H)]; exact bartlett_12 hσ μ δ
  · exact bartlett_22 hσ μ δ

/-- Corrected explicit Fisher information matrix for `0 < σ` (with `+ (1 / σ^3) E[F₃(X)]`
in the `(1, 1)` entry). -/
theorem bgFisherMatrix_eq {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgFisherMatrix μ σ δ =
      ![![fisherD 0 0 μ σ δ 1 + (1 / σ ^ 2) * ∫ x, bgF1 μ σ x ∂bgMeasure μ σ δ,
          fisherD 0 1 μ σ δ 1 + 1 / σ ^ 2 - (1 / σ ^ 2) * ∫ x, bgF2 μ σ x ∂bgMeasure μ σ δ,
          fisherD 0 2 μ σ δ 1],
        ![fisherD 0 1 μ σ δ 1 + 1 / σ ^ 2 - (1 / σ ^ 2) * ∫ x, bgF2 μ σ x ∂bgMeasure μ σ δ,
          fisherD 1 1 μ σ δ 1 - 1 / σ ^ 2 + (1 / σ ^ 3) * ∫ x, bgF3 μ σ x ∂bgMeasure μ σ δ,
          fisherD 1 2 μ σ δ 1],
        ![fisherD 0 2 μ σ δ 1,
          fisherD 1 2 μ σ δ 1,
          fisherD 2 2 μ σ δ 1 + 2 * ∫ x, bgF4 δ x ∂bgMeasure μ σ δ]] := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  ext j k
  rw [bgFisherMatrix_eq_neg_integral_bgHessian hσ μ δ j k]
  fin_cases j <;> fin_cases k <;> dsimp only
  · change - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 0 0 ∂bgMeasure μ σ δ =
      fisherD 0 0 μ σ δ 1 + (1 / σ ^ 2) * ∫ x, bgF1 μ σ x ∂bgMeasure μ σ δ
    simp only [bgHessian_00, d2BgLogLikMu2_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [integral_sub (integrable_const _) ((integrable_bgF1 hσ μ δ).const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]; ring
  · change - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 0 1 ∂bgMeasure μ σ δ =
      fisherD 0 1 μ σ δ 1 + 1 / σ ^ 2 - (1 / σ ^ 2) * ∫ x, bgF2 μ σ x ∂bgMeasure μ σ δ
    simp only [bgHessian_01, d2BgLogLikMuSigma_def, Nat.cast_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    rw [integral_add (integrable_const _) ((integrable_bgF2 hσ μ δ).const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]; ring
  · simp [bgHessian_02, d2BgLogLikMuDelta_def, Measure.real_def]
  · change - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 1 0 ∂bgMeasure μ σ δ =
      fisherD 0 1 μ σ δ 1 + 1 / σ ^ 2 - (1 / σ ^ 2) * ∫ x, bgF2 μ σ x ∂bgMeasure μ σ δ
    simp only [bgHessian_10, d2BgLogLikMuSigma_def, Nat.cast_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    rw [integral_add (integrable_const _) ((integrable_bgF2 hσ μ δ).const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]; ring
  · change - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 1 1 ∂bgMeasure μ σ δ =
      fisherD 1 1 μ σ δ 1 - 1 / σ ^ 2 + (1 / σ ^ 3) * ∫ x, bgF3 μ σ x ∂bgMeasure μ σ δ
    simp only [bgHessian_11, d2BgLogLikSigma2_def, Nat.cast_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    rw [integral_sub (integrable_const _) ((integrable_bgF3 hσ μ δ).const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]; ring
  · simp [bgHessian_12, d2BgLogLikSigmaDelta_def, Measure.real_def]
  · simp [bgHessian_20, d2BgLogLikMuDelta_def, Measure.real_def]
  · simp [bgHessian_21, d2BgLogLikSigmaDelta_def, Measure.real_def]
  · change - ∫ x, bgHessian 1 (fun _ ↦ x) μ σ δ 2 2 ∂bgMeasure μ σ δ =
      fisherD 2 2 μ σ δ 1 + 2 * ∫ x, bgF4 δ x ∂bgMeasure μ σ δ
    simp only [bgHessian_22, d2BgLogLikDelta2_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [integral_sub (integrable_const _) ((integrable_bgF4 hσ μ δ).const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]; ring

/-- Closed-form Fisher information matrix at `δ = 0` for `0 < σ`. -/
theorem bgFisherMatrix_delta_zero {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    bgFisherMatrix μ σ 0 =
      ![![1 / σ ^ 2, (Real.eulerMascheroniConstant - 1) / σ ^ 2, -1],
        ![(Real.eulerMascheroniConstant - 1) / σ ^ 2,
          ((1 - Real.eulerMascheroniConstant) ^ 2 + Real.pi ^ 2 / 6) / σ ^ 2,
          -Real.eulerMascheroniConstant],
        ![-1, -Real.eulerMascheroniConstant, σ ^ 2 * Real.pi ^ 2 / 6]] := by
  rw [bgFisherMatrix_eq hσ μ 0, integral_bgF1 hσ μ 0, integral_bgF2 hσ μ 0,
    integral_bgF3 hσ μ 0, show ∫ x, bgF4 0 x ∂bgMeasure μ σ 0 = 0 by
      have hz : bgF4 0 = fun _ ↦ 0 := funext fun x ↦ by simp [bgF4_def]
      rw [hz, integral_zero]]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [fisherD_def, d2ZdMu2_def, d2ZdSigma2_def, d2ZdDelta2_def, d2ZdMuSigma_def,
      d2ZdMuDelta_def, d2ZdSigmaDelta_def, dZdMu_delta_zero, dZdSigma_delta_zero,
      dZdDelta_delta_zero, partitionZ_delta_zero] <;> field_simp [hσ.ne'] <;> ring

/-- Exact specialization of the Fisher information matrix at `(μ, σ, δ) = (0, 1, 0)`. -/
theorem bgFisherMatrix_zero_one_zero :
    bgFisherMatrix 0 1 0 =
      ![![1, Real.eulerMascheroniConstant - 1, -1],
        ![Real.eulerMascheroniConstant - 1,
          (1 - Real.eulerMascheroniConstant) ^ 2 + Real.pi ^ 2 / 6,
          -Real.eulerMascheroniConstant],
        ![-1, -Real.eulerMascheroniConstant, Real.pi ^ 2 / 6]] := by
  rw [bgFisherMatrix_delta_zero zero_lt_one 0]
  ext j k; fin_cases j <;> fin_cases k <;> simp

/-- Non-vacuity and non-degeneracy: `bgFisherMatrix 0 1 0` is strictly positive definite. -/
theorem bgFisherMatrix_zero_one_zero_posDef : (bgFisherMatrix 0 1 0).PosDef := by
  have hh : (bgFisherMatrix 0 1 0).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, (bgFisherMatrix_isSymm 0 1 0).apply i j]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hh fun v hv ↦ ?_
  rw [bgFisherMatrix_zero_one_zero]
  set g := Real.eulerMascheroniConstant
  set p := Real.pi ^ 2 / 6
  set a := v 0
  set b := v 1
  set c := v 2
  have hp_gt : (1.64 : ℝ) < p := by have := Real.pi_gt_d2; dsimp [p]; nlinarith
  have hp_pos : 0 < p := by linarith
  have hschur : 0 < p - 1 - 1 / p := by
    have h1 : 0 < (p * p - p - 1) / p := by
      have : 0 < p * p - p - 1 := by nlinarith
      positivity
    refine h1.trans_eq ?_
    field_simp [hp_pos.ne']
  have hquad : star v ⬝ᵥ
      (![![1, g - 1, -1], ![g - 1, (1 - g) ^ 2 + p, -g], ![-1, -g, p]] *ᵥ v) =
      (a + (g - 1) * b - c) ^ 2 + p * (b - c / p) ^ 2 + (p - 1 - 1 / p) * c ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, a, b, c]
    field_simp [hp_pos.ne']; ring
  rw [hquad]
  by_contra! hle
  have hsq1 : 0 ≤ (a + (g - 1) * b - c) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ p * (b - c / p) ^ 2 := by positivity
  have hsq3 : 0 ≤ (p - 1 - 1 / p) * c ^ 2 := by positivity
  have hc0 : c = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg c))
  have hb0 : b = 0 := by
    have := sq_eq_zero_iff.mp (le_antisymm (by nlinarith : (b - c / p) ^ 2 ≤ 0) (sq_nonneg _))
    rwa [hc0, zero_div, sub_zero] at this
  have ha0 : a = 0 := by
    have := sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith : (a + (g - 1) * b - c) ^ 2 ≤ 0) (sq_nonneg _))
    rw [hb0, hc0] at this; linarith
  apply hv; ext i; fin_cases i
  · exact ha0
  · exact hb0
  · exact hc0

/-- Printed Fisher information matrix incorporating `fisherDPrinted` and the printed
`- (1 / σ^3) E[F₃(X)]` sign in the `(1, 1)` (0-indexed) entry. -/
@[expose] def bgFisherMatrixPrinted (μ σ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![fisherDPrinted 0 0 μ σ δ 1 + (1 / σ ^ 2) * ∫ x, bgF1 μ σ x ∂bgMeasure μ σ δ,
      fisherDPrinted 0 1 μ σ δ 1 + 1 / σ ^ 2 - (1 / σ ^ 2) * ∫ x, bgF2 μ σ x ∂bgMeasure μ σ δ,
      fisherDPrinted 0 2 μ σ δ 1],
    ![fisherDPrinted 0 1 μ σ δ 1 + 1 / σ ^ 2 - (1 / σ ^ 2) * ∫ x, bgF2 μ σ x ∂bgMeasure μ σ δ,
      fisherDPrinted 1 1 μ σ δ 1 - 1 / σ ^ 2 - (1 / σ ^ 3) * ∫ x, bgF3 μ σ x ∂bgMeasure μ σ δ,
      fisherDPrinted 1 2 μ σ δ 1],
    ![fisherDPrinted 0 2 μ σ δ 1,
      fisherDPrinted 1 2 μ σ δ 1,
      fisherDPrinted 2 2 μ σ δ 1 + 2 * ∫ x, bgF4 δ x ∂bgMeasure μ σ δ]]

/-- Counterexample showing the printed `(1, 1)` Fisher entry at `(0, 1, 0)` is strictly negative
while the true entry is strictly positive. -/
theorem bgFisherMatrixPrinted_11_lt_zero :
    bgFisherMatrixPrinted 0 1 0 1 1 < 0 ∧ 0 < bgFisherMatrix 0 1 0 1 1 := by
  have htrue : bgFisherMatrix 0 1 0 1 1 =
      (1 - Real.eulerMascheroniConstant) ^ 2 + Real.pi ^ 2 / 6 := by
    rw [bgFisherMatrix_zero_one_zero]; simp
  have hF3 : ∫ x, bgF3 0 1 x ∂bgMeasure 0 1 0 =
      1 + (1 - Real.eulerMascheroniConstant) ^ 2 + Real.pi ^ 2 / 6 := by
    rw [integral_bgF3 zero_lt_one 0 0, partitionZ_delta_zero]; ring
  have hpr : bgFisherMatrixPrinted 0 1 0 1 1 =
      -2 - (1 - Real.eulerMascheroniConstant) ^ 2 - Real.pi ^ 2 / 6 := by
    change fisherDPrinted 1 1 0 1 0 1 - 1 / 1 ^ 2 -
        (1 / 1 ^ 3) * ∫ x, bgF3 0 1 x ∂bgMeasure 0 1 0 =
      -2 - (1 - Real.eulerMascheroniConstant) ^ 2 - Real.pi ^ 2 / 6
    rw [fisherDPrinted_def, d2ZMatPrinted_11, dZVecPrinted_one, d2ZdSigma2Printed_def,
      dZdSigmaPrinted_def, partitionZ_delta_zero, hF3]
    norm_num; ring
  constructor <;> linarith [sq_pos_of_pos Real.pi_pos, sq_nonneg (1 - Real.eulerMascheroniConstant)]

/-- Counterexample showing `bgFisherMatrixPrinted 0 1 0 0 2 ≠ bgFisherMatrix 0 1 0 0 2`. -/
theorem bgFisherMatrixPrinted_02_ne :
    bgFisherMatrixPrinted 0 1 0 0 2 ≠ bgFisherMatrix 0 1 0 0 2 := by
  simpa [bgFisherMatrixPrinted, bgFisherMatrix_eq zero_lt_one 0 0] using fisherDPrinted_02_ne

/-- Counterexample showing `bgFisherMatrixPrinted 0 1 0 1 2 ≠ bgFisherMatrix 0 1 0 1 2`. -/
theorem bgFisherMatrixPrinted_12_ne :
    bgFisherMatrixPrinted 0 1 0 1 2 ≠ bgFisherMatrix 0 1 0 1 2 := by
  simpa [bgFisherMatrixPrinted, bgFisherMatrix_eq zero_lt_one 0 0] using fisherDPrinted_12_ne

/-- Counterexample showing `bgFisherMatrixPrinted 0 2 0 2 2 ≠ bgFisherMatrix 0 2 0 2 2`. -/
theorem bgFisherMatrixPrinted_22_ne :
    bgFisherMatrixPrinted 0 2 0 2 2 ≠ bgFisherMatrix 0 2 0 2 2 := by
  simp only [bgFisherMatrixPrinted, bgFisherMatrix_eq (by norm_num : (0 : ℝ) < 2) 0 0,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  intro h
  exact fisherDPrinted_22_ne (by linarith)

/-- Counterexample showing `bgFisherMatrixPrinted 0 1 2 0 1 ≠ bgFisherMatrix 0 1 2 0 1`. -/
theorem bgFisherMatrixPrinted_01_ne :
    bgFisherMatrixPrinted 0 1 2 0 1 ≠ bgFisherMatrix 0 1 2 0 1 := by
  simp only [bgFisherMatrixPrinted, bgFisherMatrix_eq zero_lt_one 0 2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  intro h
  exact fisherDPrinted_01_ne (by linarith)

end Papers.arxiv_2106_10398
end
