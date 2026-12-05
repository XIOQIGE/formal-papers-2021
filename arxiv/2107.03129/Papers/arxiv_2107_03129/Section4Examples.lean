module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2107_03129.Assumptions
public import Papers.arxiv_2107_03129.Trajectory

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# SIRTR Section 4: Classification, Nonlinear Regression, and Sample-Size Rules

Formalization of the binary classification objective, nonlinear regression objective, min-max
feature scaling, adaptive sample-size rules, testing error, and stopping criteria from Section 4 of
`arXiv:2107.03129v3` (Bellavia, Krejić, Morini, Rebegoldi, 2022).

## Main declarations

* `sigmoidLeastSquares`, `sigmoidLeastSquares_hasSubsampledBounded`,
  `sigmoidLeastSquares_hasComponentLipschitzGrad`,
  `norm_gradient_subsampleObj_sigmoidLeastSquares_le`, `sigmoidLeastSquares_hasBoundedGradNorm`:
  sigmoid least-squares objective `(4.4)` (using Mathlib's `Real.sigmoid`) and verification of
  Assumptions 3.2–3.4.
* `irNtildeRule`, `irContractionRatio`, `irContractionRatio_mem_Ioo`,
  `irNtildeRule_satisfies_feas`: restored sample-size rule `(4.1)` and Step 1 contraction `(3.13)`
  (``).
* `irTrialSampleRule`, `irTrialSampleRule_satisfies_step2`: three-branch trial sample-size rule
  `(4.2)` unconditionally satisfying `v3` Step 2 (`L366–367`, `L449–455`).
* `gradSampleRule`, `gradSampleRule_bounds`, `iterationPropCost`, `iterationPropCost_nonneg`,
  `iterationPropCost_le_two`: gradient sample-size rule `(4.3)` and per-iteration propagation cost.
* `predictedLabel`, `classificationError`, `classificationError_nonneg`,
  `classificationError_le_one`, `stoppingCriterion`, `stoppingCriterion_of_unsucc`: testing
  classification error `(4.5)` and stopping criterion `(4.6)`.
* `regressionLeastSquares`, `regressionLeastSquares_nonneg`, `minMaxScale`, `minMaxScale_mem_Icc`,
  `sigmoidRegressionHasSubsampledBounded`: Section 4.2 nonlinear regression objective `(4.7)`,
  min-max feature scaling, and boundedness for sigmoid-output neural network predictors.

## Source correspondence

From `SIRTR_arxiv_v3.tex` (`arXiv:2107.03129v3`):
* `Remark 3.2` (``, `L536–538`), `Assumption 3.4` (``, `L841–848`,
  especially `L848`), and `(4.4)` (``, `L1148–1150`): `sigmoidLeastSquares`,
  `sigmoidLeastSquares_hasSubsampledBounded`, `sigmoidLeastSquares_hasComponentLipschitzGrad`,
  `norm_gradient_subsampleObj_sigmoidLeastSquares_le`, `sigmoidLeastSquares_hasBoundedGradNorm`.
* `(4.1)` (``, `L1124–1128`) and Step 1 contraction `(3.13)` (``):
  `irNtildeRule`, `irContractionRatio`, `irContractionRatio_mem_Ioo`,
  `irNtildeRule_satisfies_feas`.
* `(4.2)` (``, `L1129–1135`): `irTrialSampleRule`,
  `irTrialSampleRule_satisfies_step2`.
* `(4.3)` (``, `L1140–1143`) and propagation cost (`L1193`): `gradSampleRule`,
  `gradSampleRule_bounds`, `iterationPropCost`, `iterationPropCost_nonneg`,
  `iterationPropCost_le_two`.
* `(4.5)` (``, `L1187–1190`): `predictedLabel`, `predictedLabel_eq_zero_or_one`,
  `classificationError`, `classificationError_nonneg`, `classificationError_le_one`.
* `(4.6)` (``, `L1198–1201`): `stoppingCriterion`, `stoppingCriterion_of_unsucc`.
* `(4.7)` (``, `L1407–1409`), min-max feature scaling (`L1415–1424`), and
  sigmoid-output neural network regression (`L1425`): `regressionLeastSquares`,
  `regressionLeastSquares_nonneg`, `minMaxScale`, `minMaxScale_mem_Icc`,
  `sigmoidRegressionHasSubsampledBounded`.

## Formalization notes

None.
-/

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2107_03129

public section

/-! ### Sigmoid least-squares binary classification objective -/

section SigmoidObjective

private lemma hasDerivAt_real_sigmoid (t : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid t * (1 - Real.sigmoid t)) t := by
  have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp).const_add (1 : ℝ)
  have hinv := HasDerivAt.inv hexp hden
  have hfn : (fun s : ℝ ↦ 1 + Real.exp (-s))⁻¹ = Real.sigmoid := by
    ext s; simp [Real.sigmoid_def]
  rw [hfn] at hinv
  refine hinv.congr_deriv ?_
  rw [Real.sigmoid_def]; field_simp [hden]; ring

/-- Sigmoid least-squares binary classification component `(b_i - σ(⟪a_i, x⟫))²`. -/
noncomputable def sigmoidLeastSquares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (a : Fin N → E) (b : Fin N → ℝ) (i : Fin N) (x : E) : ℝ :=
  (b i - Real.sigmoid ⟪a i, x⟫_ℝ) ^ 2

lemma sigmoidLeastSquares_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (a : Fin N → E) (b : Fin N → ℝ) :
    sigmoidLeastSquares a b = fun i x ↦ (b i - Real.sigmoid ⟪a i, x⟫_ℝ) ^ 2 := by rfl

@[simp, grind =]
lemma sigmoidLeastSquares_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (a : Fin N → E) (b : Fin N → ℝ) (i : Fin N) (x : E) :
    sigmoidLeastSquares a b i x = (b i - Real.sigmoid ⟪a i, x⟫_ℝ) ^ 2 := by rfl

/-- Boundedness of all subsampled sigmoid least-squares objectives on `Set.univ` when labels lie
in `[0, 1]`. -/
theorem sigmoidLeastSquares_hasSubsampledBounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (a : Fin N → E) (b : Fin N → ℝ)
    (hb : ∀ i : Fin N, b i ∈ Set.Icc (0 : ℝ) 1) (x : ℕ → E) :
    HasSubsampledBounded (sigmoidLeastSquares a b) x Set.univ (-1) 2 := by
  rw [hasSubsampledBounded_def]
  refine ⟨fun I hI y _ ↦ ?_, fun _ ↦ Set.mem_univ _⟩
  have hterm : ∀ i : Fin N,
      0 ≤ sigmoidLeastSquares a b i y ∧ sigmoidLeastSquares a b i y < 1 := by
    intro i
    have hbi := hb i
    have hsig_pos := Real.sigmoid_pos ⟪a i, y⟫_ℝ
    have hsig_lt := Real.sigmoid_lt_one ⟪a i, y⟫_ℝ
    have habs : |b i - Real.sigmoid ⟪a i, y⟫_ℝ| < 1 :=
      abs_lt.2 ⟨by linarith [hbi.1], by linarith [hbi.2]⟩
    rw [sigmoidLeastSquares_apply]
    exact ⟨sq_nonneg _, (sq_lt_one_iff_abs_lt_one _).2 habs⟩
  rw [subsampleObj_apply]
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.2 hI.card_pos
  have hsum_nonneg : 0 ≤ ∑ i ∈ I, sigmoidLeastSquares a b i y :=
    Finset.sum_nonneg fun i _ ↦ (hterm i).1
  have hsum_lt : ∑ i ∈ I, sigmoidLeastSquares a b i y < (I.card : ℝ) := by
    calc ∑ i ∈ I, sigmoidLeastSquares a b i y
        < ∑ _i ∈ I, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hI fun i _ ↦ (hterm i).2
      _ = (I.card : ℝ) := by simp
  constructor
  · have hnonneg : 0 ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, sigmoidLeastSquares a b i y :=
      mul_nonneg (inv_nonneg.2 hcard.le) hsum_nonneg
    linarith
  · have hlt1 : (I.card : ℝ)⁻¹ * ∑ i ∈ I, sigmoidLeastSquares a b i y < 1 := by
      calc (I.card : ℝ)⁻¹ * ∑ i ∈ I, sigmoidLeastSquares a b i y
          < (I.card : ℝ)⁻¹ * (I.card : ℝ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.2 hcard)
        _ = 1 := inv_mul_cancel₀ hcard.ne'
    linarith

private noncomputable def sigmoidSq (b t : ℝ) : ℝ := (b - Real.sigmoid t) ^ 2

private noncomputable def sigmoidSqDeriv (b t : ℝ) : ℝ :=
  2 * (Real.sigmoid t - b) * Real.sigmoid t * (1 - Real.sigmoid t)

private noncomputable def sigmoidSqDeriv2 (b t : ℝ) : ℝ :=
  2 * (-3 * Real.sigmoid t ^ 2 + 2 * (1 + b) * Real.sigmoid t - b) *
    Real.sigmoid t * (1 - Real.sigmoid t)

private lemma hasDerivAt_sigmoidSq (b t : ℝ) :
    HasDerivAt (sigmoidSq b) (sigmoidSqDeriv b t) t := by
  have h := HasDerivAt.pow ((hasDerivAt_const t b).sub (hasDerivAt_real_sigmoid t)) 2
  have hfn : ((fun _ : ℝ ↦ b) - Real.sigmoid) ^ 2 = sigmoidSq b := by ext s; simp [sigmoidSq]
  rw [hfn] at h
  refine h.congr_deriv ?_
  rw [sigmoidSqDeriv]; dsimp only [Pi.sub_apply]; ring

private lemma hasDerivAt_sigmoidSqDeriv (b t : ℝ) :
    HasDerivAt (sigmoidSqDeriv b) (sigmoidSqDeriv2 b t) t := by
  have hs := hasDerivAt_real_sigmoid t
  have h2 := (((hs.sub_const b).const_mul (2 : ℝ)).mul hs).mul
    ((hasDerivAt_const t (1 : ℝ)).sub hs)
  have hfn : ((fun y : ℝ ↦ 2 * (Real.sigmoid y - b)) * Real.sigmoid *
      ((fun _ : ℝ ↦ (1 : ℝ)) - Real.sigmoid)) = sigmoidSqDeriv b := by
    ext s; simp [sigmoidSqDeriv]
  rw [hfn] at h2
  refine h2.congr_deriv ?_
  rw [sigmoidSqDeriv2]; dsimp only [Pi.mul_apply, Pi.sub_apply]; ring

private lemma abs_two_mul_sub_three_sq_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |2 * u - 3 * u ^ 2| ≤ 1 := by
  rw [abs_le]
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (by linarith [hu.1] : 0 ≤ 3 * u + 1)],
    by nlinarith [sq_nonneg u, sq_nonneg (u - 1)]⟩

private lemma abs_sigmoidSqDeriv2_le {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    |sigmoidSqDeriv2 b t| ≤ 1 := by
  set s : ℝ := Real.sigmoid t
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(Real.sigmoid_pos t).le, (Real.sigmoid_lt_one t).le⟩
  have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
  have hq1 : |2 * s - 3 * s ^ 2| ≤ 1 := abs_two_mul_sub_three_sq_le hs
  have hq2 : |2 * (1 - s) - 3 * (1 - s) ^ 2| ≤ 1 := abs_two_mul_sub_three_sq_le h1s
  have hsplit : -3 * s ^ 2 + 2 * (1 + b) * s - b =
      (1 - b) * (2 * s - 3 * s ^ 2) + b * (2 * (1 - s) - 3 * (1 - s) ^ 2) := by ring
  have hmid : |-3 * s ^ 2 + 2 * (1 + b) * s - b| ≤ 1 := by
    rw [hsplit]
    calc |(1 - b) * (2 * s - 3 * s ^ 2) + b * (2 * (1 - s) - 3 * (1 - s) ^ 2)|
        ≤ |(1 - b) * (2 * s - 3 * s ^ 2)| + |b * (2 * (1 - s) - 3 * (1 - s) ^ 2)| :=
          abs_add_le _ _
      _ = (1 - b) * |2 * s - 3 * s ^ 2| + b * |2 * (1 - s) - 3 * (1 - s) ^ 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hb.2), abs_of_nonneg hb.1]
      _ ≤ (1 - b) * 1 + b * 1 := by gcongr; exacts [sub_nonneg.2 hb.2, hb.1]
      _ = 1 := by ring
  have hprod_nonneg : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  have hprod_le : s * (1 - s) ≤ 1 / 4 := by linarith [sq_nonneg (s - 1 / 2)]
  rw [sigmoidSqDeriv2]
  change |2 * (-3 * s ^ 2 + 2 * (1 + b) * s - b) * s * (1 - s)| ≤ 1
  have hrew : 2 * (-3 * s ^ 2 + 2 * (1 + b) * s - b) * s * (1 - s) =
      2 * (-3 * s ^ 2 + 2 * (1 + b) * s - b) * (s * (1 - s)) := by ring
  rw [hrew, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hprod_nonneg]
  nlinarith

private lemma abs_sigmoidSqDeriv_sub_le {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (t₁ t₂ : ℝ) :
    |sigmoidSqDeriv b t₁ - sigmoidSqDeriv b t₂| ≤ |t₁ - t₂| := by
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_sigmoidSqDeriv b t).differentiableAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, (hasDerivAt_sigmoidSqDeriv b t).deriv]
      exact abs_sigmoidSqDeriv2_le hb t)
    (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [Real.norm_eq_abs] using hmv

private lemma hasGradientAt_sigmoidLeastSquares {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} (a : Fin N → E) (b : Fin N → ℝ)
    (i : Fin N) (x : E) :
    HasGradientAt (sigmoidLeastSquares a b i) (sigmoidSqDeriv (b i) ⟪a i, x⟫_ℝ • a i) x := by
  have hlin : HasGradientAt (fun y : E ↦ ⟪a i, y⟫_ℝ) (a i) x :=
    hasGradientAt_iff_hasFDerivAt.2 (innerSL ℝ (a i)).hasFDerivAt
  have hcomp := (hasDerivAt_sigmoidSq (b i) ⟪a i, x⟫_ℝ).comp_hasGradientAt hlin
  have hfun : (sigmoidSq (b i)) ∘ (fun y : E ↦ ⟪a i, y⟫_ℝ) = sigmoidLeastSquares a b i := by
    ext y; simp [sigmoidSq, sigmoidLeastSquares_apply]
  rwa [hfun] at hcomp

/-- Every component of the sigmoid least-squares objective has globally `‖a_i‖^2`-Lipschitz
gradient whenever `b_i ∈ [0, 1]`. -/
theorem sigmoidLeastSquares_hasComponentLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} (a : Fin N → E) (b : Fin N → ℝ)
    (hb : ∀ i : Fin N, b i ∈ Set.Icc (0 : ℝ) 1) :
    HasComponentLipschitzGrad (sigmoidLeastSquares a b) (fun i ↦ ‖a i‖ ^ 2) := by
  rw [hasComponentLipschitzGrad_def]
  intro i
  rw [TauCeti.hasLipschitzGrad_iff]
  have hgrad : ∀ x : E,
      gradient (sigmoidLeastSquares a b i) x = sigmoidSqDeriv (b i) ⟪a i, x⟫_ℝ • a i :=
    fun x ↦ (hasGradientAt_sigmoidLeastSquares a b i x).gradient
  have hfderiv : ∀ x : E,
      HasFDerivAt (sigmoidLeastSquares a b i)
        (innerSL ℝ (gradient (sigmoidLeastSquares a b i) x)) x := fun x ↦ by
    rw [hgrad x]
    exact hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_sigmoidLeastSquares a b i x)
  refine ⟨sq_nonneg _, hfderiv, fun x y ↦ ?_⟩
  rw [hgrad x, hgrad y, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have h1 : |sigmoidSqDeriv (b i) ⟪a i, x⟫_ℝ - sigmoidSqDeriv (b i) ⟪a i, y⟫_ℝ| ≤
      |⟪a i, x⟫_ℝ - ⟪a i, y⟫_ℝ| := abs_sigmoidSqDeriv_sub_le (hb i) ⟪a i, x⟫_ℝ ⟪a i, y⟫_ℝ
  have h2 : |⟪a i, x⟫_ℝ - ⟪a i, y⟫_ℝ| ≤ ‖a i‖ * ‖x - y‖ := by
    rw [← inner_sub_right]; exact abs_real_inner_le_norm (a i) (x - y)
  calc |sigmoidSqDeriv (b i) ⟪a i, x⟫_ℝ - sigmoidSqDeriv (b i) ⟪a i, y⟫_ℝ| * ‖a i‖
      ≤ (‖a i‖ * ‖x - y‖) * ‖a i‖ :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
    _ = ‖a i‖ ^ 2 * ‖x - y‖ := by ring

private lemma abs_sigmoidSqDeriv_le {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    |sigmoidSqDeriv b t| ≤ 1 / 2 := by
  set s : ℝ := Real.sigmoid t
  have hs0 : 0 < s := Real.sigmoid_pos t
  have hs1 : s < 1 := Real.sigmoid_lt_one t
  have hsb : |s - b| ≤ 1 := abs_le.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hprod_nonneg : 0 ≤ s * (1 - s) := mul_nonneg hs0.le (sub_nonneg.2 hs1.le)
  have hprod_le : s * (1 - s) ≤ 1 / 4 := by linarith [sq_nonneg (s - 1 / 2)]
  rw [sigmoidSqDeriv]
  change |2 * (s - b) * s * (1 - s)| ≤ 1 / 2
  have hrew : 2 * (s - b) * s * (1 - s) = 2 * (s - b) * (s * (1 - s)) := by ring
  rw [hrew, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hprod_nonneg]
  nlinarith

/-- For any sample `I`, the subsampled gradient of the sigmoid least-squares objective is uniformly
bounded in norm by `max_i ‖a_i‖` whenever `b_i ∈ [0, 1]`. -/
theorem norm_gradient_subsampleObj_sigmoidLeastSquares_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} [NeZero N] (a : Fin N → E) (b : Fin N → ℝ)
    (hb : ∀ i : Fin N, b i ∈ Set.Icc (0 : ℝ) 1) (I : Finset (Fin N)) (x : E) :
    ‖gradient (subsampleObj (sigmoidLeastSquares a b) I) x‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖)
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (a 0)).trans (Finset.le_sup' (fun i ↦ ‖a i‖) (Finset.mem_univ 0))
  by_cases hI : I.Nonempty
  · have hd : ∀ i ∈ I, DifferentiableAt ℝ (sigmoidLeastSquares a b i) x :=
      fun i _ ↦ (hasGradientAt_sigmoidLeastSquares a b i x).differentiableAt
    have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.2 hI.card_pos
    rw [gradient_subsampleObj _ I hd, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hcard.le]
    have hterm : ∀ i ∈ I, ‖gradient (sigmoidLeastSquares a b i) x‖ ≤ M := by
      intro i _
      rw [(hasGradientAt_sigmoidLeastSquares a b i x).gradient, norm_smul, Real.norm_eq_abs]
      have hderiv : |sigmoidSqDeriv (b i) ⟪a i, x⟫_ℝ| ≤ 1 :=
        (abs_sigmoidSqDeriv_le (hb i) ⟪a i, x⟫_ℝ).trans (by norm_num)
      have ha : ‖a i‖ ≤ M := Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i)
      calc |sigmoidSqDeriv (b i) ⟪a i, x⟫_ℝ| * ‖a i‖
          ≤ 1 * M := mul_le_mul hderiv ha (norm_nonneg _) (by norm_num)
        _ = M := one_mul M
    have hsum : ‖∑ i ∈ I, gradient (sigmoidLeastSquares a b i) x‖ ≤ (I.card : ℝ) * M := by
      calc ‖∑ i ∈ I, gradient (sigmoidLeastSquares a b i) x‖
          ≤ ∑ i ∈ I, ‖gradient (sigmoidLeastSquares a b i) x‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hterm
        _ = (I.card : ℝ) * M := by simp
    calc (I.card : ℝ)⁻¹ * ‖∑ i ∈ I, gradient (sigmoidLeastSquares a b i) x‖
        ≤ (I.card : ℝ)⁻¹ * ((I.card : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard.le)
      _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hI, gradient_subsampleObj _ ∅ (by simp),
      Finset.sum_empty, smul_zero, norm_zero]
    exact hM_nonneg

/-- Any SIRTR trajectory for the sigmoid least-squares objective with labels `b_i ∈ [0, 1]` has
uniformly bounded subsampled gradient norms with explicit bound `max_i ‖a_i‖ + 1`. -/
theorem sigmoidLeastSquares_hasBoundedGradNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} [NeZero N] (a : Fin N → E) (b : Fin N → ℝ)
    (hb : ∀ i : Fin N, b i ∈ Set.Icc (0 : ℝ) 1) {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} (hφ : alg.φ = sigmoidLeastSquares a b)
    (htr : IsSIRTRTrajectory alg tr) :
    HasBoundedGradNorm tr (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖) + 1) := by
  rw [hasBoundedGradNorm_def]
  have hM_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖) :=
    (norm_nonneg (a 0)).trans (Finset.le_sup' (fun i ↦ ‖a i‖) (Finset.mem_univ 0))
  refine ⟨by linarith, fun k ↦ ?_⟩
  rw [htr.grad_eq k, hφ]
  exact (norm_gradient_subsampleObj_sigmoidLeastSquares_le a b hb (tr.gradSample k) (tr.x k)).trans
    (by linarith)

end SigmoidObjective

/-! ### Restored sample-size rule -/

section RestoredSampleRule

/-- Restored sample-size update rule `min N ⌈c̃ N_k⌉`. -/
noncomputable def irNtildeRule (N : ℕ) (cTilde : ℝ) (Nk : ℕ) : ℕ :=
  min N (Nat.ceil (cTilde * (Nk : ℝ)))

lemma irNtildeRule_def :
    irNtildeRule = fun (N : ℕ) (cTilde : ℝ) (Nk : ℕ) ↦
      min N (Nat.ceil (cTilde * (Nk : ℝ))) := by rfl

@[simp, grind =]
lemma irNtildeRule_apply (N : ℕ) (cTilde : ℝ) (Nk : ℕ) :
    irNtildeRule N cTilde Nk = min N (Nat.ceil (cTilde * (Nk : ℝ))) := by rfl

/-- Infeasibility contraction ratio `(N - (c̃ - 1)) / N` for the restored sample-size rule. -/
noncomputable def irContractionRatio (N : ℕ) (cTilde : ℝ) : ℝ :=
  ((N : ℝ) - (cTilde - 1)) / (N : ℝ)

lemma irContractionRatio_def :
    irContractionRatio = fun (N : ℕ) (cTilde : ℝ) ↦ ((N : ℝ) - (cTilde - 1)) / (N : ℝ) := by rfl

@[simp, grind =]
lemma irContractionRatio_apply (N : ℕ) (cTilde : ℝ) :
    irContractionRatio N cTilde = ((N : ℝ) - (cTilde - 1)) / (N : ℝ) := by rfl

/-- When `2 ≤ N` and `1 < c̃ < 2`, the contraction ratio `(N - (c̃ - 1)) / N` lies in `(0, 1)`. -/
theorem irContractionRatio_mem_Ioo {N : ℕ} {cTilde : ℝ} (hN : 2 ≤ N) (hc1 : 1 < cTilde)
    (hc2 : cTilde < 2) : irContractionRatio N cTilde ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [irContractionRatio_apply]
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  exact ⟨div_pos (by linarith) hNpos, (div_lt_one hNpos).2 (by linarith)⟩

/-- The restored sample-size rule satisfies `N_k ≤ \widetilde{N}_{k+1} ≤ N` and the
inexact-restoration infeasibility contraction condition for `stdInfeas N` with factor
`irContractionRatio N cTilde`. -/
theorem irNtildeRule_satisfies_feas {N : ℕ} {cTilde : ℝ} {Nk : ℕ} (hN : 2 ≤ N)
    (hc1 : 1 < cTilde) (hc2 : cTilde < 2) (hNk1 : 1 ≤ Nk) (hNkN : Nk ≤ N) :
    Nk ≤ irNtildeRule N cTilde Nk ∧
      irNtildeRule N cTilde Nk ≤ N ∧
      stdInfeas N (irNtildeRule N cTilde Nk) ≤ irContractionRatio N cTilde * stdInfeas N Nk := by
  rw [irNtildeRule_apply]
  have hNk_ceil : Nk ≤ Nat.ceil (cTilde * (Nk : ℝ)) := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (le_mul_of_one_le_left (Nat.cast_nonneg Nk) hc1.le).trans (Nat.le_ceil _)
  refine ⟨le_min hNkN hNk_ceil, min_le_left _ _, ?_⟩
  have hr := irContractionRatio_mem_Ioo hN hc1 hc2
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  by_cases hcap : N ≤ Nat.ceil (cTilde * (Nk : ℝ))
  · rw [min_eq_left hcap, stdInfeas_apply, sub_self, zero_div, stdInfeas_apply]
    have hNkR : (Nk : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hNkN
    exact mul_nonneg hr.1.le (div_nonneg (by linarith) hNpos.le)
  · have hlt : Nat.ceil (cTilde * (Nk : ℝ)) < N := Nat.lt_of_not_le hcap
    rw [min_eq_right hlt.le, stdInfeas_apply, stdInfeas_apply, irContractionRatio_apply]
    have hceil : cTilde * (Nk : ℝ) ≤ (Nat.ceil (cTilde * (Nk : ℝ)) : ℝ) := Nat.le_ceil _
    have hdiv1 : ((N : ℝ) - (Nat.ceil (cTilde * (Nk : ℝ)) : ℝ)) / (N : ℝ) ≤
        ((N : ℝ) - cTilde * (Nk : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    have hNkR1 : (1 : ℝ) ≤ (Nk : ℝ) := by exact_mod_cast hNk1
    have hgap : 0 ≤ (cTilde - 1) * ((N : ℝ) * ((Nk : ℝ) - 1) + (Nk : ℝ)) :=
      mul_nonneg (sub_pos.2 hc1).le (by nlinarith)
    have hdiv2 : ((N : ℝ) - cTilde * (Nk : ℝ)) / (N : ℝ) ≤
        ((N : ℝ) - (cTilde - 1)) / (N : ℝ) * (((N : ℝ) - (Nk : ℝ)) / (N : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hNpos (mul_pos hNpos hNpos)]
      nlinarith
    exact hdiv1.trans hdiv2

end RestoredSampleRule

/-! ### Trial sample-size rule -/

section TrialSampleRule

/-- Three-branch trial sample-size rule from the numerical experiments. -/
noncomputable def irTrialSampleRule (N N₀ nTilde : ℕ) (μ Δ : ℝ) : ℕ :=
  if (N₀ : ℝ) ≤ (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) ∧
      (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) ≤ (95 / 100 : ℝ) * (N : ℝ) then
    Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2)
  else if (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) < (N₀ : ℝ) then nTilde
  else N

lemma irTrialSampleRule_def :
    irTrialSampleRule = fun (N N₀ nTilde : ℕ) (μ Δ : ℝ) ↦
      if (N₀ : ℝ) ≤ (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) ∧
          (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) ≤ (95 / 100 : ℝ) * (N : ℝ) then
        Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2)
      else if (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) < (N₀ : ℝ) then nTilde
      else N := by rfl

@[simp, grind =]
lemma irTrialSampleRule_apply (N N₀ nTilde : ℕ) (μ Δ : ℝ) :
    irTrialSampleRule N N₀ nTilde μ Δ =
      if (N₀ : ℝ) ≤ (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) ∧
          (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) ≤ (95 / 100 : ℝ) * (N : ℝ) then
        Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2)
      else if (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) < (N₀ : ℝ) then nTilde
      else N := by rfl

private lemma trial_ceil_branch_bounds {N N₀ nTilde : ℕ} {μ Δ : ℝ} (hN₀ : 1 ≤ N₀)
    (hN₀n : N₀ ≤ nTilde) (hnN : nTilde ≤ N) (hμ : 0 ≤ μ)
    (hm : (N₀ : ℝ) ≤ (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ)) :
    1 ≤ Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) ∧
      Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) ≤ nTilde ∧
      stdInfeas N (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2)) - stdInfeas N nTilde ≤
        μ * Δ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm1 : 1 ≤ Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) :=
    hN₀.trans (Nat.cast_le.1 hm)
  have hmn : Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) ≤ nTilde := by
    rw [Nat.ceil_le]
    linarith [mul_nonneg (mul_nonneg hμ hNpos.le) (sq_nonneg Δ)]
  refine ⟨hm1, hmn, ?_⟩
  rw [stdInfeas_apply, stdInfeas_apply]
  have hceil : (nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2 ≤
      (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ) := Nat.le_ceil _
  calc ((N : ℝ) - (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ)) / (N : ℝ) -
        ((N : ℝ) - (nTilde : ℝ)) / (N : ℝ)
      = (((N : ℝ) - (Nat.ceil ((nTilde : ℝ) - μ * (N : ℝ) * Δ ^ 2) : ℝ)) -
          ((N : ℝ) - (nTilde : ℝ))) / (N : ℝ) := by ring
    _ ≤ (μ * (N : ℝ) * Δ ^ 2) / (N : ℝ) := div_le_div_of_nonneg_right (by linarith) hNpos.le
    _ = μ * Δ ^ 2 := by field_simp [hNpos.ne']

/-- The three-branch trial sample-size rule unconditionally satisfies `1 ≤ N_{k+1}^t ≤ N` and the
infeasibility slack bound `h(N_{k+1}^t) - h(\widetilde{N}_{k+1}) ≤ μ Δ^2` for `stdInfeas N`. -/
theorem irTrialSampleRule_satisfies_step2 {N N₀ nTilde : ℕ} {μ Δ : ℝ} (hN₀ : 1 ≤ N₀)
    (hN₀n : N₀ ≤ nTilde) (hnN : nTilde ≤ N) (hμ : 0 ≤ μ) :
    1 ≤ irTrialSampleRule N N₀ nTilde μ Δ ∧
      irTrialSampleRule N N₀ nTilde μ Δ ≤ N ∧
      stdInfeas N (irTrialSampleRule N N₀ nTilde μ Δ) - stdInfeas N nTilde ≤ μ * Δ ^ 2 := by
  have hμΔ : 0 ≤ μ * Δ ^ 2 := mul_nonneg hμ (sq_nonneg Δ)
  rw [irTrialSampleRule_apply]
  split_ifs with h1 h2
  · obtain ⟨h1', h2', h3'⟩ := trial_ceil_branch_bounds hN₀ hN₀n hnN hμ h1.1
    exact ⟨h1', h2'.trans hnN, h3'⟩
  · exact ⟨hN₀.trans hN₀n, hnN, by linarith⟩
  · refine ⟨(hN₀.trans hN₀n).trans hnN, le_rfl, ?_⟩
    rw [stdInfeas_apply, stdInfeas_apply, sub_self, zero_div]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hnNR : (nTilde : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
    have hnonneg : 0 ≤ ((N : ℝ) - (nTilde : ℝ)) / (N : ℝ) :=
      div_nonneg (sub_nonneg.2 hnNR) hNpos.le
    linarith

end TrialSampleRule

/-! ### Gradient sample-size rule and per-iteration propagation cost -/

section GradSampleRule

/-- Subsampled gradient cardinality rule `⌈c N_{k+1}^t⌉`. -/
noncomputable def gradSampleRule (c : ℝ) (Nt : ℕ) : ℕ :=
  Nat.ceil (c * (Nt : ℝ))

lemma gradSampleRule_def :
    gradSampleRule = fun (c : ℝ) (Nt : ℕ) ↦ Nat.ceil (c * (Nt : ℝ)) := by rfl

@[simp, grind =]
lemma gradSampleRule_apply (c : ℝ) (Nt : ℕ) :
    gradSampleRule c Nt = Nat.ceil (c * (Nt : ℝ)) := by rfl

/-- For `c ∈ (0, 1]` and `1 ≤ N_{k+1}^t`, the gradient sample-size rule satisfies
`1 ≤ N_{k+1,g} ≤ N_{k+1}^t`. -/
theorem gradSampleRule_bounds {c : ℝ} {Nt : ℕ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hNt : 1 ≤ Nt) :
    1 ≤ gradSampleRule c Nt ∧ gradSampleRule c Nt ≤ Nt := by
  rw [gradSampleRule_apply]
  have hNtpos : (0 : ℝ) < (Nt : ℝ) := by exact_mod_cast (by omega : 0 < Nt)
  exact ⟨Nat.ceil_pos.2 (mul_pos hc0 hNtpos), Nat.ceil_le.2 (mul_le_of_le_one_left hNtpos.le hc1)⟩

/-- Per-iteration neural-network propagation cost `(Nt + Ng) / N` when gradient samples form a
subset of function samples. -/
@[expose] noncomputable def iterationPropCost (N Nt Ng : ℕ) : ℝ :=
  (Nt + Ng : ℝ) / (N : ℝ)

lemma iterationPropCost_def (N Nt Ng : ℕ) :
    iterationPropCost N Nt Ng = (Nt + Ng : ℝ) / (N : ℝ) := rfl

@[simp, grind =]
lemma iterationPropCost_apply (N Nt Ng : ℕ) :
    iterationPropCost N Nt Ng = (Nt + Ng : ℝ) / (N : ℝ) := rfl

/-- The per-iteration propagation cost is nonnegative. -/
theorem iterationPropCost_nonneg (N Nt Ng : ℕ) : 0 ≤ iterationPropCost N Nt Ng := by
  rw [iterationPropCost_apply]
  positivity

/-- When `1 ≤ N` and `Ng ≤ Nt ≤ N`, the per-iteration propagation cost is at most `2`. -/
theorem iterationPropCost_le_two {N Nt Ng : ℕ} (hN : 1 ≤ N) (hNg : Ng ≤ Nt) (hNt : Nt ≤ N) :
    iterationPropCost N Nt Ng ≤ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNgR : (Ng : ℝ) ≤ (Nt : ℝ) := Nat.cast_le.2 hNg
  have hNtR : (Nt : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hNt
  rw [iterationPropCost_apply, div_le_iff₀ hNpos]
  linarith

end GradSampleRule

/-! ### Binary classification error, stopping criterion, and nonlinear regression -/

section ClassificationAndStopping

/-- Predicted binary label `b_i^{pred} = max { sign(⟪a_i, x_f⟫), 0 }`. -/
@[expose] noncomputable def predictedLabel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a x : E) : ℝ :=
  max (Real.sign ⟪a, x⟫_ℝ) 0

lemma predictedLabel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    predictedLabel (E := E) = fun a x ↦ max (Real.sign ⟪a, x⟫_ℝ) 0 := rfl

@[simp, grind =]
lemma predictedLabel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) :
    predictedLabel a x = max (Real.sign ⟪a, x⟫_ℝ) 0 := rfl

/-- The predicted label takes values in `{0, 1}`. -/
theorem predictedLabel_eq_zero_or_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) :
    predictedLabel a x = 0 ∨ predictedLabel a x = 1 := by
  rw [predictedLabel_apply]
  rcases Real.sign_apply_eq ⟪a, x⟫_ℝ with h | h | h <;> simp [h]

/-- Average classification error over a testing set of size `N_T`. -/
@[expose] noncomputable def classificationError {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N_T : ℕ} (a : Fin N_T → E) (b : Fin N_T → ℝ) (xf : E) : ℝ :=
  (N_T : ℝ)⁻¹ * ∑ i : Fin N_T, |b i - predictedLabel (a i) xf|

lemma classificationError_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N_T : ℕ} (a : Fin N_T → E) (b : Fin N_T → ℝ) (xf : E) :
    classificationError a b xf =
      (N_T : ℝ)⁻¹ * ∑ i : Fin N_T, |b i - predictedLabel (a i) xf| := rfl

@[simp, grind =]
lemma classificationError_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N_T : ℕ} (a : Fin N_T → E) (b : Fin N_T → ℝ) (xf : E) :
    classificationError a b xf =
      (N_T : ℝ)⁻¹ * ∑ i : Fin N_T, |b i - predictedLabel (a i) xf| := rfl

/-- The average classification error is nonnegative. -/
theorem classificationError_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N_T : ℕ} (a : Fin N_T → E) (b : Fin N_T → ℝ) (xf : E) :
    0 ≤ classificationError a b xf := by
  rw [classificationError_apply]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N_T))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- When testing labels lie in `[0, 1]` and `1 ≤ N_T`, the average classification error is at most
`1`. -/
theorem classificationError_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N_T : ℕ} (hN : 1 ≤ N_T) (a : Fin N_T → E) (b : Fin N_T → ℝ)
    (hb : ∀ i : Fin N_T, b i ∈ Set.Icc (0 : ℝ) 1) (xf : E) :
    classificationError a b xf ≤ 1 := by
  have hNpos : (0 : ℝ) < (N_T : ℝ) := by exact_mod_cast hN
  rw [classificationError_apply]
  have hterm : ∀ i : Fin N_T, |b i - predictedLabel (a i) xf| ≤ 1 := by
    intro i
    have hbi := hb i
    rcases predictedLabel_eq_zero_or_one (a i) xf with hp | hp <;>
      rw [hp, abs_le] <;> constructor <;> linarith [hbi.1, hbi.2]
  calc (N_T : ℝ)⁻¹ * ∑ i : Fin N_T, |b i - predictedLabel (a i) xf|
      ≤ (N_T : ℝ)⁻¹ * ∑ _i : Fin N_T, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.2 hNpos.le)
    _ = (N_T : ℝ)⁻¹ * (N_T : ℝ) := by simp
    _ = 1 := inv_mul_cancel₀ hNpos.ne'

/-- Numerical stopping criterion at iteration `k`: `1 ≤ k` and the consecutive subsampled
objective change satisfies `|f_{N_k}(x_k) - f_{N_{k-1}}(x_{k-1})| ≤
  ε |f_{N_{k-1}}(x_{k-1})| + ε`. -/
@[expose] def stoppingCriterion {E : Type*} {N : ℕ} (alg : SIRTRAlgorithm E N)
    (tr : SIRTRTrajectory E N) (ε : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧
    |subsampleObj alg.φ (tr.sample k) (tr.x k) -
        subsampleObj alg.φ (tr.sample (k - 1)) (tr.x (k - 1))| ≤
      ε * |subsampleObj alg.φ (tr.sample (k - 1)) (tr.x (k - 1))| + ε

lemma stoppingCriterion_def {E : Type*} {N : ℕ} (alg : SIRTRAlgorithm E N)
    (tr : SIRTRTrajectory E N) (ε : ℝ) (k : ℕ) :
    stoppingCriterion alg tr ε k =
      (1 ≤ k ∧
        |subsampleObj alg.φ (tr.sample k) (tr.x k) -
            subsampleObj alg.φ (tr.sample (k - 1)) (tr.x (k - 1))| ≤
          ε * |subsampleObj alg.φ (tr.sample (k - 1)) (tr.x (k - 1))| + ε) := rfl

/-- On any step `k ≥ 1` immediately following an unsuccessful iteration, `stoppingCriterion` holds
whenever `0 ≤ ε`. -/
theorem stoppingCriterion_of_unsucc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (htr : IsSIRTRTrajectory alg tr) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hu : tr.succ (k - 1) = false) :
    stoppingCriterion alg tr ε k := by
  refine ⟨hk, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hu' : tr.succ m = false := by simpa [Nat.add_sub_cancel_left] using hu
  have hstep := htr.step5_unsucc hu'
  have heq : 1 + m = m + 1 := Nat.add_comm 1 m
  rw [Nat.add_sub_cancel_left, heq, hstep.1, hstep.2.1, sub_self, abs_zero]
  exact add_nonneg (mul_nonneg hε (abs_nonneg _)) hε

/-- Nonlinear regression least-squares component `(b_i - h(a_i; x))²`. -/
@[expose] noncomputable def regressionLeastSquares {E : Type*} {N : ℕ} (pred : E → E → ℝ)
    (a : Fin N → E) (b : Fin N → ℝ) (i : Fin N) (x : E) : ℝ :=
  (b i - pred (a i) x) ^ 2

lemma regressionLeastSquares_def {E : Type*} {N : ℕ} (pred : E → E → ℝ) (a : Fin N → E)
    (b : Fin N → ℝ) :
    regressionLeastSquares pred a b = fun i x ↦ (b i - pred (a i) x) ^ 2 := rfl

@[simp, grind =]
lemma regressionLeastSquares_apply {E : Type*} {N : ℕ} (pred : E → E → ℝ) (a : Fin N → E)
    (b : Fin N → ℝ) (i : Fin N) (x : E) :
    regressionLeastSquares pred a b i x = (b i - pred (a i) x) ^ 2 := rfl

/-- Every component of the nonlinear regression least-squares objective is nonnegative. -/
theorem regressionLeastSquares_nonneg {E : Type*} {N : ℕ} (pred : E → E → ℝ) (a : Fin N → E)
    (b : Fin N → ℝ) (i : Fin N) (x : E) :
    0 ≤ regressionLeastSquares pred a b i x := by
  rw [regressionLeastSquares_apply]
  exact sq_nonneg _

/-- Min-max feature scaling `(d - m) / (M - m)` mapping `[m, M]` into `[0, 1]`. -/
noncomputable def minMaxScale (m M d : ℝ) : ℝ :=
  (d - m) / (M - m)

lemma minMaxScale_def : minMaxScale = fun (m M d : ℝ) ↦ (d - m) / (M - m) := by rfl

@[simp, grind =]
lemma minMaxScale_apply (m M d : ℝ) : minMaxScale m M d = (d - m) / (M - m) := by rfl

/-- When `m < M` and `d ∈ [m, M]`, the min-max scaled value `(d - m) / (M - m)` lies in
`[0, 1]`. -/
theorem minMaxScale_mem_Icc {m M d : ℝ} (hM : m < M) (hd : d ∈ Set.Icc m M) :
    minMaxScale m M d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minMaxScale_apply]
  have hpos : 0 < M - m := sub_pos.2 hM
  exact ⟨div_nonneg (sub_nonneg.2 hd.1) hpos.le, (div_le_one hpos).2 (sub_le_sub_right hd.2 m)⟩

/-- Any nonlinear regression least-squares objective whose prediction function has a sigmoid output
layer satisfies `HasSubsampledBounded` on `Set.univ` whenever target values lie in `[bLow, bUp]`. -/
theorem sigmoidRegressionHasSubsampledBounded {E : Type*} {N : ℕ} (innerPred : E → E → ℝ)
    (a : Fin N → E) (b : Fin N → ℝ) {bLow bUp : ℝ}
    (hb : ∀ i : Fin N, b i ∈ Set.Icc bLow bUp) (x : ℕ → E) :
    HasSubsampledBounded
      (regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b) x Set.univ (-1)
      ((max |bLow - 1| |bUp|) ^ 2) := by
  rw [hasSubsampledBounded_def]
  refine ⟨fun I hI y _ ↦ ?_, fun _ ↦ Set.mem_univ _⟩
  set B : ℝ := max |bLow - 1| |bUp|
  have hterm : ∀ i : Fin N,
      0 ≤ regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b i y ∧
        regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b i y < B ^ 2 := by
    intro i
    have hbi := hb i
    have hsig_pos := Real.sigmoid_pos (innerPred (a i) y)
    have hsig_lt := Real.sigmoid_lt_one (innerPred (a i) y)
    have hlow : -B ≤ bLow - 1 := by
      have h1 : |bLow - 1| ≤ B := le_max_left _ _
      linarith [neg_abs_le (bLow - 1)]
    have hup : bUp ≤ B := (le_abs_self bUp).trans (le_max_right _ _)
    have habs : |b i - Real.sigmoid (innerPred (a i) y)| < B :=
      abs_lt.2 ⟨by linarith [hbi.1], by linarith [hbi.2]⟩
    rw [regressionLeastSquares_apply]
    refine ⟨sq_nonneg _, ?_⟩
    have hsq : (b i - Real.sigmoid (innerPred (a i) y)) ^ 2 =
        |b i - Real.sigmoid (innerPred (a i) y)| ^ 2 := (sq_abs _).symm
    rw [hsq]
    nlinarith [abs_nonneg (b i - Real.sigmoid (innerPred (a i) y))]
  rw [subsampleObj_apply]
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.2 hI.card_pos
  have hsum_nonneg :
      0 ≤ ∑ i ∈ I, regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b i y :=
    Finset.sum_nonneg fun i _ ↦ (hterm i).1
  have hsum_lt :
      ∑ i ∈ I, regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b i y <
        (I.card : ℝ) * B ^ 2 := by
    calc ∑ i ∈ I, regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b i y
        < ∑ _i ∈ I, B ^ 2 := Finset.sum_lt_sum_of_nonempty hI fun i _ ↦ (hterm i).2
      _ = (I.card : ℝ) * B ^ 2 := by simp
  constructor
  · have hnonneg :
        0 ≤ (I.card : ℝ)⁻¹ *
          ∑ i ∈ I, regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b i y :=
      mul_nonneg (inv_nonneg.2 hcard.le) hsum_nonneg
    linarith
  · calc (I.card : ℝ)⁻¹ *
          ∑ i ∈ I, regressionLeastSquares (fun u y ↦ Real.sigmoid (innerPred u y)) a b i y
        < (I.card : ℝ)⁻¹ * ((I.card : ℝ) * B ^ 2) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.2 hcard)
      _ = B ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

end ClassificationAndStopping

end

end Papers.arxiv_2107_03129
