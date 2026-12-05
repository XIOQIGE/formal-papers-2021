module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2107_05291.Defs
public import Papers.arxiv_2107_05291.KLInequality

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2107_05291.ObjectiveCalculus
import Papers.arxiv_2107_05291.StochasticAdaptedness

/-!
# Genuine-Domain Counterexamples for KL Constant and Non-Asymptotic Initialization

This companion errata module proves compiling, genuine-domain counterexamples under standard
Lean axioms for two additional source discrepancies in *A stochastic Gauss-Newton algorithm for
regularized semi-discrete optimal transport* (`arXiv:2107.05291`):

1. **Proposition `prop:KL` (`\eqref{eq:choicem}`)**:
   * `counterexample_KL_choicem`: on a 2-point uniform-weight model (`ν = ![1/2, 1/2]`, where
     `\eqref{eq:condeps}` imposes no restriction on `ε`, with `ε = 4` and
     `c(x, j) = 1_{x ≠ j} · 4 log 9`), all standing assumptions hold while the explicit formula
     `m_ε = ε * orthLambdaMin G_* * min 1 (ε / 4)` (`\eqref{eq:choicem}`) strictly exceeds
     `‖∇ H̃_ε(u)‖² + ‖∇ H̃_ε(u)‖² / H̃_ε(u)` at an explicit point `u ∈ vJOrth 2`, `u ≠ u*`.
2. **Proposition `prop:Phip` and Theorem `theo:rates-nonasymp` (`\eqref{eq:nonasymp1}`) under
   square-integrable initialization `V₀ ∈ L²`**:
   * `counterexample_nonAsymptoticRates_L2_init`: on a genuine i.i.d. product probability space
     `Ω = ℕ × (ℕ → Fin 2)` with filtration `ℱ`, all standing and local hypotheses of Theorem
     `theo:rates-nonasymp` hold — including `MemLp V₀ 2 μProb`, `V₀ ω ∈ vJOrth 2`,
     `StronglyMeasurable[ℱ 0] V₀`, `0 < α < 1/2`, `0 < β`, `4β < 1 - 2α`, `0 < γ`,
     `0 < orthLambdaMin G_*`, and `gradCov ≤ hessHEps` — yet both
     `¬ Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar) (G_*^{1/2} (V₀ ω))) μProb` and
     `¬ ∃ c_ε > 0, ∀ n ≥ 1, ∫ ω, ‖V̂_n(ω) - v*‖² ∂μProb ≤ c_ε / n^(1 - α)` hold.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Local Helpers -/

section Helpers

private noncomputable def unifTwoPointR : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1

private lemma unifTwoPointR_prob_eq_one :
    ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_unifTwoPointR : IsProbabilityMeasure unifTwoPointR := by
  refine ⟨?_⟩
  simp only [unifTwoPointR, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact unifTwoPointR_prob_eq_one

private lemma integral_unifTwoPointR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 2 → E) :
    ∫ x : Fin 2, f x ∂unifTwoPointR = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 1 := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 2)) := by
    refine ⟨?_⟩; simp
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Fin 2)) := by
    refine ⟨?_⟩; simp
  rw [unifTwoPointR, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]

private lemma projJ_two_applyR :
    projJ 2 0 0 = 1 / 2 ∧ projJ 2 0 1 = -1 / 2 ∧
      projJ 2 1 0 = -1 / 2 ∧ projJ 2 1 1 = 1 / 2 := by
  simp only [projJ_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma matrix_eq_smul_projJ_twoR {M : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}
    (h00 : M 0 0 = a) (h01 : M 0 1 = -a) (h10 : M 1 0 = -a) (h11 : M 1 1 = a) :
    M = (2 * a) • projJ 2 := by
  have hp := projJ_two_applyR
  ext i j
  fin_cases i <;> fin_cases j
  · change M 0 0 = ((2 * a) • projJ 2) 0 0
    rw [Matrix.smul_apply, smul_eq_mul, h00, hp.1]; ring
  · change M 0 1 = ((2 * a) • projJ 2) 0 1
    rw [Matrix.smul_apply, smul_eq_mul, h01, hp.2.1]; ring
  · change M 1 0 = ((2 * a) • projJ 2) 1 0
    rw [Matrix.smul_apply, smul_eq_mul, h10, hp.2.2.1]; ring
  · change M 1 1 = ((2 * a) • projJ 2) 1 1
    rw [Matrix.smul_apply, smul_eq_mul, h11, hp.2.2.2]; ring

private lemma orthLambdaMin_smul_projJ_twoR (s : ℝ) : orthLambdaMin (s • projJ 2) = s := by
  obtain ⟨v, hv, hv1, hveq⟩ := exists_unit_mem_vJOrth_eq_orthLambdaMin (by norm_num) (s • projJ 2)
  rw [← hveq]
  have hp : (projJ 2).toEuclideanLin v = v := (projJ_mulVec_eq_self_iff (by norm_num) v).mpr hv
  have hlin : (s • projJ 2).toEuclideanLin v = s • (projJ 2).toEuclideanLin v := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hlin, hp, inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one]

private lemma covariancePseudoInverse_projJ_twoR :
    (projJ 2).covariancePseudoInverse = projJ 2 := by
  refine (eq_covariancePseudoInverse_of_penrose (posSemidef_projJ (by norm_num))
    ?_ ?_ ?_ ?_).symm
  · rw [projJ_mul_projJ (by norm_num), projJ_mul_projJ (by norm_num)]
  · rw [projJ_mul_projJ (by norm_num), projJ_mul_projJ (by norm_num)]
  · rw [projJ_mul_projJ (by norm_num)]; exact isHermitian_projJ
  · rw [projJ_mul_projJ (by norm_num)]; exact isHermitian_projJ

private lemma covariancePseudoInverse_smul_projJ_twoR {s : ℝ} (hs : 0 ≤ s) :
    (s • projJ 2).covariancePseudoInverse = s⁻¹ • projJ 2 := by
  rw [Matrix.covariancePseudoInverse_smul _ hs, covariancePseudoInverse_projJ_twoR]

private lemma cfc_sqrt_smul_projJ_twoR {s : ℝ} (hs : 0 ≤ s) :
    CFC.sqrt (s • projJ 2) = Real.sqrt s • projJ 2 := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hs,
      projJ_mul_projJ (by norm_num)]
  · exact Matrix.nonneg_iff_posSemidef.mpr
      ((posSemidef_projJ (by norm_num)).smul (Real.sqrt_nonneg s))

private lemma gradHEps_unifTwoPoint_symmR (c : Fin 2 → Fin 2 → ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {p q : ℝ} (hpq : p + q = 1)
    (h0 : (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = q)
    (h1 : (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = q ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p) :
    gradHEps c ε unifTwoPointR ![1 / 2, 1 / 2] v = 0 := by
  rw [gradHEps_def, integral_unifTwoPointR]
  ext j
  fin_cases j
  · change ((1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 0 v +
      (1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, h0.1, h1.1,
      Matrix.cons_val_zero]
    linarith
  · change ((1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 0 v +
      (1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, h0.2, h1.2,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

private lemma gradCov_unifTwoPoint_symmR (c : Fin 2 → Fin 2 → ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {p q : ℝ} (hpq : p + q = 1)
    (h0 : (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = q)
    (h1 : (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = q ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p) :
    gradCov c ε unifTwoPointR ![1 / 2, 1 / 2] v = (2 * (p - 1 / 2) ^ 2) • projJ 2 := by
  have hq : q = 1 - p := by linarith
  have hg00 : (gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p - 1 / 2 := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, h0.1, Matrix.cons_val_zero]
  have hg01 : (gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = -(p - 1 / 2) := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, h0.2, hq,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hg10 : (gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = -(p - 1 / 2) := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, h1.1, hq, Matrix.cons_val_zero]; ring
  have hg11 : (gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p - 1 / 2 := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, h1.2,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hentry : ∀ i j : Fin 2, gradCov c ε unifTwoPointR ![1 / 2, 1 / 2] v i j =
      (1 / 2 : ℝ) * ((gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp i *
        (gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp j) +
      (1 / 2 : ℝ) * ((gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp i *
        (gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp j) := fun i j ↦ by
    rw [gradCov_apply, integral_unifTwoPointR]; simp [smul_eq_mul]
  refine matrix_eq_smul_projJ_twoR (a := (p - 1 / 2) ^ 2) ?_ ?_ ?_ ?_
  · rw [hentry 0 0, hg00, hg10]; ring
  · rw [hentry 0 1, hg00, hg01, hg10, hg11]; ring
  · rw [hentry 1 0, hg00, hg01, hg10, hg11]; ring
  · rw [hentry 1 1, hg01, hg11]; ring

private lemma hessHEps_unifTwoPoint_symmR (c : Fin 2 → Fin 2 → ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {p q : ℝ} (hpq : p + q = 1)
    (h0 : (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = q)
    (h1 : (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = q ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p) :
    hessHEps c ε unifTwoPointR ![1 / 2, 1 / 2] v = (2 * (p * q / ε)) • projJ 2 := by
  have hq : q = 1 - p := by linarith
  have hentry : ∀ i j : Fin 2, hessHEps c ε unifTwoPointR ![1 / 2, 1 / 2] v i j =
      (1 / 2 : ℝ) * hesshEps c ε ![1 / 2, 1 / 2] 0 v i j +
      (1 / 2 : ℝ) * hesshEps c ε ![1 / 2, 1 / 2] 1 v i j := fun i j ↦ by
    rw [hessHEps_apply, integral_unifTwoPointR]; simp [smul_eq_mul]
  refine matrix_eq_smul_projJ_twoR (a := p * q / ε) ?_ ?_ ?_ ?_
  · rw [hentry 0 0]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.vecMulVec_apply, smul_eq_mul, h0.1, h1.1, hq]; ring
  · rw [hentry 0 1]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.vecMulVec_apply, smul_eq_mul, h0.1, h0.2, h1.1, h1.2, hq]; ring
  · rw [hentry 1 0]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.vecMulVec_apply, smul_eq_mul, h0.1, h0.2, h1.1, h1.2, hq]; ring
  · rw [hentry 1 1]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.vecMulVec_apply, smul_eq_mul, h0.2, h1.2, hq]; ring

private lemma toEuclideanLin_mul_apply_er {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

end Helpers

/-! ### 2. Section 7 (`README.md#formalization-notes`): Explicit KL Constant `\eqref{eq:choicem}` -/

section KLChoiceM

/-- Concrete genuine-domain counterexample refuting the explicit KL constant formula
`\eqref{eq:choicem}` (`m_ε = ε * orthLambdaMin G_* * min 1 (ε / 4)`) in Proposition `prop:KL`
under uniform weights `ν = ![1/2, 1/2]` (for which `\eqref{eq:condeps}` imposes no restriction on
`ε`). At `ε = 4` and `c(x, j) = 1_{x ≠ j} · 4 log 9`, we have `klLowerConst = 32 / 25`, while
`‖∇ H̃_ε(u)‖² + ‖∇ H̃_ε(u)‖² / H̃_ε(u) < 1 / 2` at an explicit `u ∈ vJOrth 2`, `u ≠ u*`. -/
theorem counterexample_KL_choicem :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (ν : Fin 2 → ℝ) (ε : ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (vStar u : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 < ν j) ∧
      (∑ j, ν j = 1) ∧
      (∀ i j, ν i = ν j) ∧
      (∀ x j, 0 ≤ c x j) ∧
      (∀ j, Integrable (fun x ↦ c x j) μ) ∧
      0 < ε ∧
      vStar ∈ vJOrth 2 ∧
      gradHEps c ε μ ν vStar = 0 ∧
      IsMinOn (HEps c ε μ ν) Set.univ vStar ∧
      0 < orthLambdaMin (gradCov c ε μ ν vStar) ∧
      u ∈ vJOrth 2 ∧
      u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar ∧
      ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u <
        klLowerConst c ε μ ν vStar ∧
      ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u <
        ε * orthLambdaMin (gradCov c ε μ ν vStar) * min 1 (ε / 4) := by
  let μ : Measure (Fin 2) := unifTwoPointR
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unifTwoPointR
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ε : ℝ := 4
  let c : Fin 2 → Fin 2 → ℝ := fun x j ↦ if x = j then 0 else 4 * Real.log 9
  let vStar : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 * Real.log 2, -(4 * Real.log 2)]
  let G : Matrix (Fin 2) (Fin 2) ℝ := gradCov c ε μ ν vStar
  let u : EuclideanSpace ℝ (Fin 2) := (CFC.sqrt G).toEuclideanLin v
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hν_sum : ∑ j, ν j = 1 := by rw [Fin.sum_univ_two]; norm_num [ν]
  have hν_unif : ∀ i j, ν i = ν j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ν]
  have hlog9_nn : 0 ≤ 4 * Real.log 9 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hc_nonneg : ∀ x j, 0 ≤ c x j := fun x j ↦ by
    fin_cases x <;> fin_cases j <;> simp only [c] <;> norm_num [hlog9_nn]
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun _ ↦ Integrable.of_finite
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ := fun j ↦
    (hc_int j).aestronglyMeasurable
  have hexp_neg_log9 : Real.exp (-Real.log 9) = 1 / 9 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 9)]; norm_num
  have hsum0_0 : ∑ k : Fin 2, ν k * Real.exp ((vStar.ofLp k - c 0 k) / ε) = 5 / 9 := by
    rw [Fin.sum_univ_two]
    simp only [vStar, c, ν, ε, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, sub_zero, zero_sub, zero_div, Real.exp_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show -(4 * Real.log 9) / (4 : ℝ) = -Real.log 9 by ring, hexp_neg_log9]; norm_num
  have hsum1_0 : ∑ k : Fin 2, ν k * Real.exp ((vStar.ofLp k - c 1 k) / ε) = 5 / 9 := by
    rw [Fin.sum_univ_two]
    simp only [vStar, c, ν, ε, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, sub_zero, zero_sub, zero_div, Real.exp_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show -(4 * Real.log 9) / (4 : ℝ) = -Real.log 9 by ring, hexp_neg_log9]; norm_num
  have hpi0_0 : (gibbsWeight c ε ν 0 vStar).ofLp 0 = 9 / 10 ∧
      (gibbsWeight c ε ν 0 vStar).ofLp 1 = 1 / 10 := by
    constructor
    · rw [gibbsWeight_apply, hsum0_0]
      simp only [vStar, c, ν, ε, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte, sub_zero,
        zero_div, Real.exp_zero, mul_one, Matrix.cons_val_zero]
      norm_num
    · rw [gibbsWeight_apply, hsum0_0]
      simp only [vStar, c, ν, ε, WithLp.ofLp_zero, Pi.zero_apply, show (0 : Fin 2) ≠ 1 by decide,
        ↓reduceIte, zero_sub, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show -(4 * Real.log 9) / (4 : ℝ) = -Real.log 9 by ring, hexp_neg_log9]
      norm_num
  have hpi1_0 : (gibbsWeight c ε ν 1 vStar).ofLp 0 = 1 / 10 ∧
      (gibbsWeight c ε ν 1 vStar).ofLp 1 = 9 / 10 := by
    constructor
    · rw [gibbsWeight_apply, hsum1_0]
      simp only [vStar, c, ν, ε, WithLp.ofLp_zero, Pi.zero_apply, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, zero_sub, Matrix.cons_val_zero]
      rw [show -(4 * Real.log 9) / (4 : ℝ) = -Real.log 9 by ring, hexp_neg_log9]
      norm_num
    · rw [gibbsWeight_apply, hsum1_0]
      simp only [vStar, c, ν, ε, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte, sub_zero,
        zero_div, Real.exp_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_unifTwoPoint_symmR c ε vStar (by norm_num) hpi0_0 hpi1_0
  have hmin : IsMinOn (HEps c ε μ ν) Set.univ vStar :=
    isMinOn_univ_of_gradHEps_eq_zero c (by norm_num [ε]) μ hν_pos hν_sum hc_int hgrad0
  have hG_eq : G = (8 / 25 : ℝ) • projJ 2 := by
    dsimp only [G]
    exact (gradCov_unifTwoPoint_symmR c ε vStar (by norm_num) hpi0_0 hpi1_0).trans (by norm_num)
  have hG_orth : orthLambdaMin G = 8 / 25 := by
    rw [hG_eq, orthLambdaMin_smul_projJ_twoR]
  have hG_pos : 0 < orthLambdaMin G := by rw [hG_orth]; norm_num
  have hG_pinv : G.covariancePseudoInverse = (25 / 8 : ℝ) • projJ 2 := by
    rw [hG_eq, covariancePseudoInverse_smul_projJ_twoR (by norm_num)]; norm_num
  have hv_orth : v ∈ vJOrth 2 := (mem_vJOrth_iff (by norm_num) v).mpr (by
    rw [Fin.sum_univ_two]; simp [v])
  have hu_orth : u ∈ vJOrth 2 := by
    dsimp only [u]
    rw [hG_eq, cfc_sqrt_smul_projJ_twoR (by norm_num)]
    have hlin : (Real.sqrt (8 / 25 : ℝ) • projJ 2).toEuclideanLin v =
        Real.sqrt (8 / 25 : ℝ) • (projJ 2).toEuclideanLin v := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin]
    exact (vJOrth 2).smul_mem _ (projJ_mem_vJOrth (by norm_num) v)
  have hSinv_u : (CFC.sqrt G.covariancePseudoInverse).toEuclideanLin u = v := by
    dsimp only [u]
    rw [← toEuclideanLin_mul_apply_er,
      cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt
        (gradCov_posSemidef c ε μ hν_pos hν_sum hc_aem vStar)
        (gradCov_mulVec_vJ c ε μ hν_pos hν_sum hc_aem vStar) hG_pos,
      (projJ_mulVec_eq_self_iff (by norm_num) v).mpr hv_orth]
  have hu_ne : u ≠ (CFC.sqrt G).toEuclideanLin vStar := by
    intro heq
    have h1 := congrArg (CFC.sqrt G.covariancePseudoInverse).toEuclideanLin heq
    rw [hSinv_u] at h1
    simp only [vStar, map_zero] at h1
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h1
    simp only [v, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero] at h0
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hexp_log2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp_neg_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, hexp_log2]; norm_num
  have hexp_sub_log : Real.exp (-Real.log 2 - Real.log 9) = 1 / 18 := by
    rw [sub_eq_add_neg, Real.exp_add, hexp_neg_log2, hexp_neg_log9]; norm_num
  have hexp_log2_sub_log9 : Real.exp (Real.log 2 - Real.log 9) = 2 / 9 := by
    rw [sub_eq_add_neg, Real.exp_add, hexp_log2, hexp_neg_log9]; norm_num
  have hsum0_v : ∑ k : Fin 2, ν k * Real.exp ((v.ofLp k - c 0 k) / ε) = 37 / 36 := by
    rw [Fin.sum_univ_two]
    simp only [v, c, ν, ε, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show 4 * Real.log 2 / (4 : ℝ) = Real.log 2 by ring,
      show (-(4 * Real.log 2) - 4 * Real.log 9) / (4 : ℝ) = -Real.log 2 - Real.log 9 by ring,
      hexp_log2, hexp_sub_log]
    norm_num
  have hsum1_v : ∑ k : Fin 2, ν k * Real.exp ((v.ofLp k - c 1 k) / ε) = 13 / 36 := by
    rw [Fin.sum_univ_two]
    simp only [v, c, ν, ε, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (4 * Real.log 2 - 4 * Real.log 9) / (4 : ℝ) = Real.log 2 - Real.log 9 by ring,
      show -(4 * Real.log 2) / (4 : ℝ) = -Real.log 2 by ring,
      hexp_log2_sub_log9, hexp_neg_log2]
    norm_num
  have hpi0_v : (gibbsWeight c ε ν 0 v).ofLp 0 = 36 / 37 ∧
      (gibbsWeight c ε ν 0 v).ofLp 1 = 1 / 37 := by
    constructor
    · rw [gibbsWeight_apply, hsum0_v]
      simp only [v, c, ν, ε, ↓reduceIte, sub_zero, Matrix.cons_val_zero]
      rw [show 4 * Real.log 2 / (4 : ℝ) = Real.log 2 by ring, hexp_log2]; norm_num
    · rw [gibbsWeight_apply, hsum0_v]
      simp only [v, c, ν, ε, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (-(4 * Real.log 2) - 4 * Real.log 9) / (4 : ℝ) = -Real.log 2 - Real.log 9 by ring,
        hexp_sub_log]; norm_num
  have hpi1_v : (gibbsWeight c ε ν 1 v).ofLp 0 = 4 / 13 ∧
      (gibbsWeight c ε ν 1 v).ofLp 1 = 9 / 13 := by
    constructor
    · rw [gibbsWeight_apply, hsum1_v]
      simp only [v, c, ν, ε, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_zero]
      rw [show (4 * Real.log 2 - 4 * Real.log 9) / (4 : ℝ) = Real.log 2 - Real.log 9 by ring,
        hexp_log2_sub_log9]; norm_num
    · rw [gibbsWeight_apply, hsum1_v]
      simp only [v, c, ν, ε, ↓reduceIte, sub_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show -(4 * Real.log 2) / (4 : ℝ) = -Real.log 2 by ring, hexp_neg_log2]; norm_num
  have hgradH_v : (gradHEps c ε μ ν v).ofLp 0 = 135 / 962 ∧
      (gradHEps c ε μ ν v).ofLp 1 = -(135 / 962) := by
    rw [gradHEps_def, integral_unifTwoPointR]
    constructor
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0_v.1, hpi1_v.1, ν, Matrix.cons_val_zero]
      norm_num
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0_v.2, hpi1_v.2, ν, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  have hgradH_v_orth : gradHEps c ε μ ν v ∈ vJOrth 2 :=
    gradHEps_mem_vJOrth (by norm_num) c ε μ hν_pos hν_sum hc_aem v
  have hgradH_v_sq : ‖gradHEps c ε μ ν v‖ ^ 2 = 2 * (135 / 962 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hgradH_v.1, hgradH_v.2]
    ring
  have hgradHTilde_sq : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 =
      (25 / 8 : ℝ) * (2 * (135 / 962 : ℝ) ^ 2) := by
    rw [gradHTilde_def, hSinv_u, ← real_inner_self_eq_norm_sq]
    let S₂ := CFC.sqrt G.covariancePseudoInverse
    have h1 : ⟪S₂.toEuclideanLin (gradHEps c ε μ ν v),
        S₂.toEuclideanLin (gradHEps c ε μ ν v)⟫_ℝ =
        ⟪S₂.toEuclideanLin (gradHEps c ε μ ν v),
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
            (S₂.toEuclideanLin (gradHEps c ε μ ν v))⟫_ℝ := by simp
    change ⟪S₂.toEuclideanLin (gradHEps c ε μ ν v),
      S₂.toEuclideanLin (gradHEps c ε μ ν v)⟫_ℝ = _
    rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hsym_s : S₂ᴴ = S₂ := (cfc_sqrt_isHermitian _).eq
    have hGpinv_nn : 0 ≤ G.covariancePseudoInverse :=
      Matrix.nonneg_iff_posSemidef.mpr (posSemidef_covariancePseudoInverse G)
    rw [hsym_s, Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ hGpinv_nn, hG_pinv]
    have hlin : ((25 / 8 : ℝ) • projJ 2).toEuclideanLin (gradHEps c ε μ ν v) =
        (25 / 8 : ℝ) • (projJ 2).toEuclideanLin (gradHEps c ε μ ν v) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin, (projJ_mulVec_eq_self_iff (by norm_num) _).mpr hgradH_v_orth,
      inner_smul_right, real_inner_self_eq_norm_sq, hgradH_v_sq]
  have hH_v : HEps c ε μ ν v = 4 + 2 * Real.log (37 / 36) + 2 * Real.log (13 / 36) := by
    rw [HEps_def, integral_unifTwoPointR]
    simp only [hEps_def, smul_eq_mul, hsum0_v, hsum1_v]
    have hv_sum : ∑ j : Fin 2, v.ofLp j * ν j = 0 := by
      rw [Fin.sum_univ_two]; simp [ν, v]
    rw [hv_sum, sub_zero]
    dsimp only [ε]; ring
  have hH_0 : HEps c ε μ ν vStar = 4 + 4 * Real.log (5 / 9) := by
    rw [HEps_def, integral_unifTwoPointR]
    simp only [hEps_def, smul_eq_mul, hsum0_0, hsum1_0]
    have hv0_sum : ∑ j : Fin 2, vStar.ofLp j * ν j = 0 := by
      rw [Fin.sum_univ_two]; simp [vStar]
    rw [hv0_sum, sub_zero]
    dsimp only [ε]; ring
  have hhTilde_eq : hTilde c ε μ ν vStar u = 2 * Real.log (481 / 400) := by
    rw [hTilde_def, hSinv_u, hH_v, hH_0]
    have h1 : Real.log (37 / 36 : ℝ) + Real.log (13 / 36 : ℝ) = Real.log (481 / 1296 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : 2 * Real.log (5 / 9 : ℝ) = Real.log (25 / 81 : ℝ) := by
      rw [show (2 : ℝ) * Real.log (5 / 9) = Real.log (5 / 9) + Real.log (5 / 9) by ring,
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h3 : Real.log (481 / 1296 : ℝ) - Real.log (25 / 81 : ℝ) = Real.log (481 / 400 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have hhTilde_lb : (1 / 3 : ℝ) < hTilde c ε μ ν vStar u := by
    rw [hhTilde_eq]
    have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 481 / 400 by norm_num)
    norm_num at hlog
    linarith
  have hgt_ub : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 < 1 / 8 := by
    rw [hgradHTilde_sq]; norm_num
  have hdiv_ub : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u < 3 / 8 := by
    have hpos : (0 : ℝ) < hTilde c ε μ ν vStar u := by linarith
    rw [div_lt_iff₀ hpos]
    nlinarith
  have hkl_eq : klLowerConst c ε μ ν vStar = 32 / 25 := by
    rw [klLowerConst_def]
    change ε * orthLambdaMin G * min 1 (ε / 4) = 32 / 25
    rw [hG_orth]; dsimp only [ε]; norm_num
  have hlt : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
      ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u < 32 / 25 := by linarith
  refine ⟨μ, hμ_prob, ν, ε, c, vStar, u, hν_pos, hν_sum, hν_unif, hc_nonneg, hc_int,
    by norm_num [ε], (vJOrth 2).zero_mem, hgrad0, hmin, hG_pos, hu_orth, hu_ne,
    by rwa [hkl_eq], ?_⟩
  have hrhs : ε * orthLambdaMin (gradCov c ε μ ν vStar) * min 1 (ε / 4) = 32 / 25 := by
    change ε * orthLambdaMin G * min 1 (ε / 4) = 32 / 25
    rw [hG_orth]; dsimp only [ε]; norm_num
  rwa [hrhs]

end KLChoiceM

/-! ### 3. Section 6 (`README.md#formalization-notes`): Initial-Iterate Exponential Moment in
`theo:rates-nonasymp` -/

section NonAsymptoticL2Init

private noncomputable def tailWeight (m : ℕ) : ℝ :=
  1 / (((m + 1 : ℝ) * (m + 2 : ℝ)) * (4 : ℝ) ^ (m + 1))

private lemma tailWeight_pos (m : ℕ) : 0 < tailWeight m := by
  dsimp only [tailWeight]; positivity

private lemma tailWeight_le_geom (m : ℕ) : tailWeight m ≤ (1 / 4 : ℝ) ^ (m + 1) := by
  dsimp only [tailWeight]
  rw [_root_.one_div_pow, one_div, one_div]
  have hden : (4 : ℝ) ^ (m + 1) ≤ ((m + 1 : ℝ) * (m + 2 : ℝ)) * (4 : ℝ) ^ (m + 1) := by
    have h1 : (1 : ℝ) ≤ (m + 1 : ℝ) * (m + 2 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hm2 : (1 : ℝ) ≤ m + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    exact le_mul_of_one_le_left (by positivity) h1
  exact inv_anti₀ (by positivity) hden

private lemma summable_tailWeight : Summable tailWeight :=
  Summable.of_nonneg_of_le (fun m ↦ (tailWeight_pos m).le) tailWeight_le_geom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective)

private lemma tsum_tailWeight_le : ∑' m : ℕ, tailWeight m ≤ 1 / 3 := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hsum : ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) = 1 / 3 := by
    have h1 : (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 1)) = fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
      ext m; rw [pow_succ']
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact (summable_tailWeight.tsum_le_tsum tailWeight_le_geom hgeom).trans hsum.le

private noncomputable def natProb : ℕ → ℝ
  | 0 => 1 - ∑' m : ℕ, tailWeight m
  | m + 1 => tailWeight m

private lemma natProb_pos (k : ℕ) : 0 < natProb k := by
  cases k with
  | zero => dsimp only [natProb]; linarith [tsum_tailWeight_le]
  | succ m => exact tailWeight_pos m

private lemma summable_natProb : Summable natProb :=
  (summable_nat_add_iff 1).mp (by simpa [natProb] using summable_tailWeight)

private lemma tsum_natProb : ∑' k : ℕ, natProb k = 1 := by
  rw [summable_natProb.tsum_eq_zero_add]
  change (1 - ∑' m : ℕ, tailWeight m) + ∑' m : ℕ, tailWeight m = 1
  ring

private noncomputable def natMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (natProb k) • Measure.dirac k

private lemma isProbabilityMeasure_natMeasure : IsProbabilityMeasure natMeasure := by
  refine ⟨?_⟩
  rw [natMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (natProb_pos k).le) summable_natProb,
    tsum_natProb, ENNReal.ofReal_one]

private lemma natMeasure_singleton (k : ℕ) :
    natMeasure ({k} : Set ℕ) = ENNReal.ofReal (natProb k) := by
  rw [natMeasure, Measure.sum_apply _ (measurableSet_singleton k)]
  rw [tsum_eq_single k]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton k)]
  · intro j hj
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), hj.symm]

private lemma lintegral_natMeasure (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂natMeasure = ∑' k : ℕ, ENNReal.ofReal (natProb k) * f k := by
  rw [natMeasure, lintegral_sum_measure]
  congr 1; ext k
  rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.of_discrete)]
  simp [smul_eq_mul]

private abbrev ProdSpace := ℕ × (ℕ → Fin 2)

private abbrev atomSpace : Option ℕ → MeasurableSpace ProdSpace
  | none => MeasurableSpace.comap Prod.fst inferInstance
  | some j => MeasurableSpace.comap (fun ω : ProdSpace ↦ ω.2 j) inferInstance

private lemma atomSpace_le (i : Option ℕ) :
    atomSpace i ≤ (inferInstance : MeasurableSpace ProdSpace) := by
  cases i with
  | none => exact measurable_fst.comap_le
  | some j => exact ((measurable_pi_apply j).comp measurable_snd).comap_le

private lemma iIndep_atomSpace {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    {μ : Measure (Fin 2)} [IsProbabilityMeasure μ] :
    iIndep atomSpace (μ₀.prod (Measure.infinitePi fun _ ↦ μ)) := by
  let μ₂ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ ↦ μ
  have : IsProbabilityMeasure μ₂ := inferInstance
  let μProb : Measure ProdSpace := μ₀.prod μ₂
  have hpi : iIndepFun (fun (j : ℕ) (x : ℕ → Fin 2) ↦ x j) μ₂ :=
    iIndepFun_infinitePi (X := fun _ (x : Fin 2) ↦ x) fun _ ↦ measurable_id
  rw [iIndep_iff]
  intro s f hf
  classical
  have hsome_ex : ∀ j : ℕ, some j ∈ s →
      ∃ B : Set (Fin 2), MeasurableSet B ∧
        f (some j) = Prod.snd ⁻¹' ((fun x : ℕ → Fin 2 ↦ x j) ⁻¹' B) := fun j hj ↦ by
    obtain ⟨B, hBm, hBeq⟩ := hf (some j) hj
    exact ⟨B, hBm, hBeq.symm⟩
  let t : Finset ℕ := s.filterMap id fun _ _ _ h1 h2 ↦ by
    simp only [Option.mem_def, id_eq] at h1 h2
    rw [h1, h2]
  have ht_mem : ∀ j : ℕ, j ∈ t ↔ some j ∈ s := fun j ↦ by simp [t]
  let Bset : ℕ → Set (Fin 2) := fun j ↦
    if hj : some j ∈ s then (hsome_ex j hj).choose else Set.univ
  have hB_meas : ∀ j ∈ t, MeasurableSet (Bset j) := fun j hj ↦ by
    have hj' : some j ∈ s := (ht_mem j).mp hj
    simp only [Bset, hj', ↓reduceDIte]
    exact (hsome_ex j hj').choose_spec.1
  let g : ℕ → Set (ℕ → Fin 2) := fun j ↦ (fun x : ℕ → Fin 2 ↦ x j) ⁻¹' (Bset j)
  have hg_f : ∀ j ∈ t, f (some j) = Prod.snd ⁻¹' (g j) := fun j hj ↦ by
    have hj' : some j ∈ s := (ht_mem j).mp hj
    simp only [g, Bset, hj', ↓reduceDIte]
    exact (hsome_ex j hj').choose_spec.2
  have hpi_t : μ₂ (⋂ j ∈ t, g j) = ∏ j ∈ t, μ₂ (g j) :=
    hpi.measure_inter_preimage_eq_mul t hB_meas
  have hprod_snd : ∀ C : Set (ℕ → Fin 2), μProb (Prod.snd ⁻¹' C) = μ₂ C := fun C ↦ by
    have hpre : Prod.snd ⁻¹' C = (Set.univ : Set ℕ) ×ˢ C := by ext ⟨a, b⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hprod_fst : ∀ A : Set ℕ, μProb (Prod.fst ⁻¹' A) = μ₀ A := fun A ↦ by
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (ℕ → Fin 2)) := by ext ⟨a, b⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hprod_t : ∏ j ∈ t, μProb (f (some j)) = ∏ j ∈ t, μ₂ (g j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hg_f j hj, hprod_snd]
  by_cases hnone : (none : Option ℕ) ∈ s
  · obtain ⟨A, _, hAeq⟩ := hf none hnone
    have hA : f none = Prod.fst ⁻¹' A := hAeq.symm
    have hs_eq : s = insert none (t.image some) := by
      ext x; cases x with
      | none => simp [hnone]
      | some j => simp [ht_mem]
    have hnotmem : (none : Option ℕ) ∉ t.image some := by simp
    have hinter : (⋂ i ∈ s, f i) = A ×ˢ (⋂ j ∈ t, g j) := by
      ext ⟨a, b⟩
      simp only [Set.mem_iInter, Set.mem_prod]
      constructor
      · intro h
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have h0 := h none hnone; rwa [hA] at h0
        · have hj' := h (some j) ((ht_mem j).mp hj); rwa [hg_f j hj] at hj'
      · rintro ⟨ha, hb⟩ i hi
        cases i with
        | none => rwa [hA]
        | some j =>
          have hj : j ∈ t := (ht_mem j).mpr hi
          rw [hg_f j hj]; exact hb j hj
    rw [hinter, Measure.prod_prod, hpi_t, hs_eq, Finset.prod_insert hnotmem,
      Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h), hA, hprod_fst, hprod_t]
  · have hs_eq : s = t.image some := by
      ext x; cases x with
      | none => simp [hnone]
      | some j => simp [ht_mem]
    have hinter : (⋂ i ∈ s, f i) = Prod.snd ⁻¹' (⋂ j ∈ t, g j) := by
      ext ⟨a, b⟩
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h j hj
        have hj' := h (some j) ((ht_mem j).mp hj); rwa [hg_f j hj] at hj'
      · intro h i hi
        cases i with
        | none => exact absurd hi hnone
        | some j =>
          have hj : j ∈ t := (ht_mem j).mpr hi
          rw [hg_f j hj]; exact h j hj
    rw [hinter, hprod_snd, hpi_t, hs_eq,
      Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h), hprod_t]

private def filtIdx (n : ℕ) : Set (Option ℕ) :=
  {i | i = none ∨ ∃ j, 1 ≤ j ∧ j ≤ n ∧ i = some j}

private def prodFiltration : Filtration ℕ (inferInstance : MeasurableSpace ProdSpace) where
  seq n := ⨆ i ∈ filtIdx n, atomSpace i
  mono' n m hnm := by
    refine iSup₂_mono' fun i hi ↦ ⟨i, ?_, le_rfl⟩
    rcases hi with rfl | ⟨j, hj1, hjn, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj1, hjn.trans hnm, rfl⟩
  le' _ := iSup₂_le fun i _ ↦ atomSpace_le i

private lemma indep_coord_prodFiltration {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    {μ : Measure (Fin 2)} [IsProbabilityMeasure μ] (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ProdSpace ↦ ω.2 (k + 1)) inferInstance)
      (prodFiltration k) (μ₀.prod (Measure.infinitePi fun _ ↦ μ)) := by
  have hiIndep : iIndep atomSpace (μ₀.prod (Measure.infinitePi fun _ ↦ μ)) := iIndep_atomSpace
  have hdisj : Disjoint ({some (k + 1)} : Set (Option ℕ)) (filtIdx k) := by
    rw [Set.disjoint_singleton_left]
    rintro (h0 | ⟨j, _, hjk, hjeq⟩)
    · cases h0
    · have := Option.some.inj hjeq; omega
  have hind := indep_iSup_of_disjoint atomSpace_le hiIndep hdisj
  have hleft : (⨆ i ∈ ({some (k + 1)} : Set (Option ℕ)), atomSpace i) =
      MeasurableSpace.comap (fun ω : ProdSpace ↦ ω.2 (k + 1)) inferInstance :=
    iSup_singleton
  exact hleft ▸ hind

private lemma norm_sgnV_sub_V0_le {X Ω : Type*} {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 ≤ γ) (n : ℕ) (ω : Ω) :
    ‖sgnV c ε ν Xseq V₀ α γ β n ω - V₀ ω‖ ≤ 2 * (n : ℝ) ^ 2 := by
  have hstep : ∀ k : ℕ, ‖sgnV c ε ν Xseq V₀ α γ β (k + 1) ω -
      sgnV c ε ν Xseq V₀ α γ β k ω‖ ≤ 2 * (k : ℝ) := fun k ↦ by
    have hsucc := sgnV_succ_eq_sub_projJ hJ c ε hν hν_sum Xseq V₀ α γ β hV0_orth k ω
    have hdiff : sgnV c ε ν Xseq V₀ α γ β (k + 1) ω - sgnV c ε ν Xseq V₀ α γ β k ω =
        -((k : ℝ) ^ α • (projJ J * (sgnS c ε ν Xseq V₀ α γ β k ω)⁻¹ * projJ J).toEuclideanLin
          (gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω))) := by
      rw [hsucc]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) α),
      toEuclideanLin_mul_apply_er, toEuclideanLin_mul_apply_er]
    set Sk := sgnS c ε ν Xseq V₀ α γ β k ω
    set gk := gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)
    have hSk_pd : Sk.PosDef := sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β k ω
    have hP_le :
        ‖(projJ J).toEuclideanLin (Sk⁻¹.toEuclideanLin ((projJ J).toEuclideanLin gk))‖ ≤ 2 := by
      calc ‖(projJ J).toEuclideanLin (Sk⁻¹.toEuclideanLin ((projJ J).toEuclideanLin gk))‖
          ≤ ‖Sk⁻¹.toEuclideanLin ((projJ J).toEuclideanLin gk)‖ := norm_projJ_toEuclideanLin_le J _
        _ ≤ eigMax Sk⁻¹ * ‖(projJ J).toEuclideanLin gk‖ :=
            norm_mulVec_le_eigMax_mul hJ hSk_pd.inv.posSemidef _
        _ ≤ 1 * ‖gk‖ := mul_le_mul (eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β k ω)
            (norm_projJ_toEuclideanLin_le J gk) (norm_nonneg _) zero_le_one
        _ ≤ 1 * 2 := mul_le_mul_of_nonneg_left (norm_gradhEps_le c ε hν hν_sum _ _) zero_le_one
        _ = 2 := one_mul 2
    have hka : (k : ℝ) ^ α ≤ (k : ℝ) := by
      cases k with
      | zero => simp [Real.zero_rpow hα0.ne']
      | succ j =>
        have hk1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        calc ((j + 1 : ℕ) : ℝ) ^ α ≤ ((j + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk1 hα1
          _ = ((j + 1 : ℕ) : ℝ) := Real.rpow_one _
    calc (k : ℝ) ^ α *
          ‖(projJ J).toEuclideanLin (Sk⁻¹.toEuclideanLin ((projJ J).toEuclideanLin gk))‖
        ≤ (k : ℝ) ^ α * 2 := mul_le_mul_of_nonneg_left hP_le
          (Real.rpow_nonneg (Nat.cast_nonneg k) α)
      _ ≤ (k : ℝ) * 2 := mul_le_mul_of_nonneg_right hka (by norm_num)
      _ = 2 * (k : ℝ) := by ring
  induction n with
  | zero => simp [sgnV_zero]
  | succ k ih =>
    have htri : ‖sgnV c ε ν Xseq V₀ α γ β (k + 1) ω - V₀ ω‖ ≤
        ‖sgnV c ε ν Xseq V₀ α γ β (k + 1) ω - sgnV c ε ν Xseq V₀ α γ β k ω‖ +
          ‖sgnV c ε ν Xseq V₀ α γ β k ω - V₀ ω‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (sgnV c ε ν Xseq V₀ α γ β (k + 1) ω - sgnV c ε ν Xseq V₀ α γ β k ω)
        (sgnV c ε ν Xseq V₀ α γ β k ω - V₀ ω)
    have h1 := hstep k
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma summable_inv_succ_mul_succ_two :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℝ) * (m + 2 : ℝ))) := by
  refine summable_of_sum_range_le (c := (1 : ℝ)) (fun m ↦ by positivity) fun N ↦ ?_
  have hteles : ∑ m ∈ Finset.range N, (1 : ℝ) / ((m + 1 : ℝ) * (m + 2 : ℝ)) =
      1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  rw [hteles]
  have hpos : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

private lemma pow_eight_ge_cube (r : ℕ) : (r : ℝ) ^ 3 ≤ (8 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      set x : ℝ := (j : ℝ) + 1
      have hx : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
      have hcube : (x + 1) ^ 3 ≤ 8 * x ^ 3 := by nlinarith
      have hcast1 : ((j + 2 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
      have hcast2 : ((j + 1 : ℕ) : ℝ) = x := by dsimp only [x]; push_cast; ring
      rw [hcast1]
      rw [hcast2] at ih
      calc (x + 1) ^ 3 ≤ 8 * x ^ 3 := hcube
        _ ≤ 8 * (8 : ℝ) ^ (j + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (8 : ℝ) ^ (j + 2) := by rw [pow_succ]; ring

private lemma pow_four_ge_cube (m : ℕ) : (m : ℝ) ^ 3 ≤ 4 * (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      cases j with
      | zero => norm_num
      | succ l =>
        set x : ℝ := (l : ℝ) + 2
        have hx : 2 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) l]
        have hx2 : 2 * x ≤ x ^ 2 := by nlinarith
        have hx3 : 2 * x ^ 2 ≤ x ^ 3 := by nlinarith
        have hcube : (x + 1) ^ 3 ≤ 4 * x ^ 3 := by nlinarith
        have hcast1 : ((l + 3 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
        have hcast2 : ((l + 2 : ℕ) : ℝ) = x := by dsimp only [x]; push_cast; ring
        rw [hcast1]
        rw [hcast2] at ih
        calc (x + 1) ^ 3 ≤ 4 * x ^ 3 := hcube
          _ ≤ 4 * (4 * (4 : ℝ) ^ (l + 2)) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 4 * (4 : ℝ) ^ (l + 3) := by rw [pow_succ']; ring

private noncomputable def l2Cost (x j : Fin 2) : ℝ :=
  if x = j then 0 else Real.log 2

private noncomputable def e0Vec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

private noncomputable def l2InitOfNat : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | m + 1 => ((2 : ℝ) ^ (m + 1)) • e0Vec

private lemma l2Init_memLp :
    let μProb : Measure ProdSpace := natMeasure.prod (Measure.infinitePi fun _ ↦ unifTwoPointR)
    MemLp (fun ω : ProdSpace ↦ l2InitOfNat ω.1) 2 μProb := by
  intro μProb
  have : IsProbabilityMeasure unifTwoPointR := isProbabilityMeasure_unifTwoPointR
  have : IsProbabilityMeasure natMeasure := isProbabilityMeasure_natMeasure
  have hmeas : StronglyMeasurable (fun ω : ProdSpace ↦ l2InitOfNat ω.1) :=
    ((Measurable.of_discrete (f := l2InitOfNat)).comp measurable_fst).stronglyMeasurable
  rw [← memLp_norm_iff hmeas.aestronglyMeasurable,
    memLp_two_iff_integrable_sq hmeas.norm.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _)]
  have hm : Measurable (fun ω : ProdSpace ↦ ENNReal.ofReal (‖l2InitOfNat ω.1‖ ^ 2)) :=
    (Measurable.of_discrete (f := fun k ↦ ENNReal.ofReal (‖l2InitOfNat k‖ ^ 2))).comp
      measurable_fst
  rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
  simp only [MeasureTheory.lintegral_const, measure_univ, mul_one, lintegral_natMeasure]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (natProb k) * ENNReal.ofReal (‖l2InitOfNat k‖ ^ 2) =
      ENNReal.ofReal (natProb k * ‖l2InitOfNat k‖ ^ 2) := fun k ↦
    (ENNReal.ofReal_mul (natProb_pos k).le).symm
  simp_rw [hterm]
  have he0_sq : ‖e0Vec‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0Vec]; norm_num
  have hnorm_sq : ∀ m : ℕ, ‖l2InitOfNat (m + 1)‖ ^ 2 = 2 * (4 : ℝ) ^ (m + 1) := fun m ↦ by
    simp only [l2InitOfNat, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), mul_pow, he0_sq]
    rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num; ring
  have hsumm : Summable (fun k : ℕ ↦ natProb k * ‖l2InitOfNat k‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    have hsimp : (fun m : ℕ ↦ natProb (m + 1) * ‖l2InitOfNat (m + 1)‖ ^ 2) =
        fun m : ℕ ↦ 2 * ((1 : ℝ) / ((m + 1 : ℝ) * (m + 2 : ℝ))) := by
      ext m
      rw [hnorm_sq m]
      simp only [natProb, tailWeight]
      field_simp [pow_ne_zero (m + 1) (by norm_num : (4 : ℝ) ≠ 0)]
    rw [hsimp]
    exact summable_inv_succ_mul_succ_two.mul_left 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (natProb_pos k).le (sq_nonneg _)) hsumm]
  exact ENNReal.ofReal_lt_top

private lemma l2HEps_sub_ge (t : ℝ) :
    t - 2 * Real.log 2 ≤
      HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (t • e0Vec) -
        HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0 := by
  have hexp_neg_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hsum0_0 : ∑ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k *
      Real.exp (((0 : EuclideanSpace ℝ (Fin 2)).ofLp k - l2Cost 0 k) / 1) = 3 / 4 := by
    rw [Fin.sum_univ_two]
    simp only [l2Cost, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, sub_zero, zero_sub, div_one, Real.exp_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp_neg_log2]
    norm_num
  have hsum1_0 : ∑ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k *
      Real.exp (((0 : EuclideanSpace ℝ (Fin 2)).ofLp k - l2Cost 1 k) / 1) = 3 / 4 := by
    rw [Fin.sum_univ_two]
    simp only [l2Cost, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, sub_zero, zero_sub, div_one, Real.exp_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp_neg_log2]
    norm_num
  have hH0 : HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0 = 1 + Real.log (3 / 4) := by
    rw [HEps_def, integral_unifTwoPointR]
    simp only [hEps_def, smul_eq_mul, hsum0_0, hsum1_0]
    have hv0_sum : ∑ j : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)).ofLp j *
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 0 := by rw [Fin.sum_univ_two]; simp
    rw [hv0_sum, sub_zero]; ring
  have hsum_v : ∑ j : Fin 2, (t • e0Vec).ofLp j * (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 0 := by
    rw [Fin.sum_univ_two]; simp [e0Vec]
  have h0 : 1 + t - Real.log 2 ≤ hEps l2Cost 1 ![1 / 2, 1 / 2] 0 (t • e0Vec) := by
    rw [hEps_def, hsum_v, sub_zero]
    have hlb : (1 / 2 : ℝ) * Real.exp t ≤
        ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j *
          Real.exp (((t • e0Vec).ofLp j - l2Cost 0 j) / 1) := by
      rw [Fin.sum_univ_two]
      have h0_eq : (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 *
          Real.exp (((t • e0Vec).ofLp 0 - l2Cost 0 0) / 1) = (1 / 2 : ℝ) * Real.exp t := by
        simp [e0Vec, l2Cost]
      have h1_nn : 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 *
          Real.exp (((t • e0Vec).ofLp 1 - l2Cost 0 1) / 1) :=
        mul_nonneg (by norm_num) (Real.exp_pos _).le
      linarith
    have hlog_le := Real.log_le_log (by positivity) hlb
    rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp,
      Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hlog_le
    linarith
  have h1 : 1 + t - 2 * Real.log 2 ≤ hEps l2Cost 1 ![1 / 2, 1 / 2] 1 (t • e0Vec) := by
    rw [hEps_def, hsum_v, sub_zero]
    have hlb : (1 / 4 : ℝ) * Real.exp t ≤
        ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j *
          Real.exp (((t • e0Vec).ofLp j - l2Cost 1 j) / 1) := by
      rw [Fin.sum_univ_two]
      have h0_eq : (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 *
          Real.exp (((t • e0Vec).ofLp 0 - l2Cost 1 0) / 1) = (1 / 4 : ℝ) * Real.exp t := by
        simp only [e0Vec, l2Cost, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one, div_one]
        rw [sub_eq_add_neg, Real.exp_add, hexp_neg_log2]; ring
      have h1_nn : 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 *
          Real.exp (((t • e0Vec).ofLp 1 - l2Cost 1 1) / 1) :=
        mul_nonneg (by norm_num) (Real.exp_pos _).le
      linarith
    have hlog_le := Real.log_le_log (by positivity) hlb
    rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp,
      Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  have hlog34_neg : Real.log (3 / 4 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [HEps_def, integral_unifTwoPointR, hH0]
  simp only [smul_eq_mul]
  linarith

private lemma not_integrable_lyapPhi_l2Init
    (hmin : IsMinOn (HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2]) Set.univ 0)
    (hGpos : 0 < orthLambdaMin (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)) :
    let μProb : Measure ProdSpace := natMeasure.prod (Measure.infinitePi fun _ ↦ unifTwoPointR)
    ¬ Integrable (fun ω : ProdSpace ↦ lyapPhi (hTilde l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)
      ((CFC.sqrt (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)).toEuclideanLin
        (l2InitOfNat ω.1))) μProb := by
  intro μProb hint
  have : IsProbabilityMeasure unifTwoPointR := isProbabilityMeasure_unifTwoPointR
  have : IsProbabilityMeasure natMeasure := isProbabilityMeasure_natMeasure
  have hν_pos : ∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hν_sum : ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have hc_aem : ∀ j : Fin 2, AEStronglyMeasurable (fun x ↦ l2Cost x j) unifTwoPointR :=
    fun _ ↦ Integrable.of_finite.aestronglyMeasurable
  have he0_orth : e0Vec ∈ vJOrth 2 := (mem_vJOrth_iff (by norm_num) e0Vec).mpr (by
    rw [Fin.sum_univ_two]; simp [e0Vec])
  have hlog2_lt : Real.log 2 < 1 := by
    have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
  have hPhi_nn : ∀ ω : ProdSpace, 0 ≤ lyapPhi (hTilde l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)
      ((CFC.sqrt (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)).toEuclideanLin
        (l2InitOfNat ω.1)) := fun ω ↦ by
    rw [lyapPhi_def]
    exact mul_nonneg (hTilde_nonneg l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] hmin _)
      (Real.exp_pos _).le
  have hS_measure : ∀ k : ℕ, μProb {ω : ProdSpace | ω.1 = k} = ENNReal.ofReal (natProb k) := by
    intro k
    have hpre : {ω : ProdSpace | ω.1 = k} = ({k} : Set ℕ) ×ˢ (Set.univ : Set (ℕ → Fin 2)) := by
      ext ⟨a, b⟩; simp
    rw [hpre, Measure.prod_prod, natMeasure_singleton, measure_univ, mul_one]
  let I := ∫ ω : ProdSpace, lyapPhi (hTilde l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)
    ((CFC.sqrt (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)).toEuclideanLin
      (l2InitOfNat ω.1)) ∂μProb
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (1536 * max I 1 + 1))
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast h1.le
  let S := {ω : ProdSpace | ω.1 = m + 1}
  have hS_m : MeasurableSet S := measurable_fst (measurableSet_singleton (m + 1))
  have hconst_le : ∀ ω ∈ S, (16 : ℝ) ^ m / 24 ≤
      lyapPhi (hTilde l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)
        ((CFC.sqrt (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)).toEuclideanLin
          (l2InitOfNat ω.1)) := fun ω hω ↦ by
    have hVω : l2InitOfNat ω.1 = ((2 : ℝ) ^ (m + 1)) • e0Vec := by
      rw [show ω.1 = m + 1 from hω]; rfl
    have hV_orth : l2InitOfNat ω.1 ∈ vJOrth 2 := by
      rw [hVω]; exact (vJOrth 2).smul_mem _ he0_orth
    have hhT : hTilde l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0
        ((CFC.sqrt (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)).toEuclideanLin
          (l2InitOfNat ω.1)) =
        HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (l2InitOfNat ω.1) -
          HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0 := by
      rw [hTilde_def, ← toEuclideanLin_mul_apply_er,
        cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt
          (gradCov_posSemidef l2Cost 1 unifTwoPointR hν_pos hν_sum hc_aem 0)
          (gradCov_mulVec_vJ l2Cost 1 unifTwoPointR hν_pos hν_sum hc_aem 0) hGpos,
        (projJ_mulVec_eq_self_iff (by norm_num) (l2InitOfNat ω.1)).mpr hV_orth]
    rw [lyapPhi_def, hhT, hVω]
    have h2m_ge : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
    have hge_2m : (2 : ℝ) ^ m ≤
        HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (((2 : ℝ) ^ (m + 1)) • e0Vec) -
          HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0 := by
      have h1 := l2HEps_sub_ge ((2 : ℝ) ^ (m + 1))
      have h2p : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ 2 m
      linarith
    have hge_1 : (1 : ℝ) ≤
        HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (((2 : ℝ) ^ (m + 1)) • e0Vec) -
          HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0 := by linarith
    have hexp_ge : (16 : ℝ) ^ m / 24 ≤ Real.exp ((2 : ℝ) ^ m) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity) 5
      have hterm4 : ((2 : ℝ) ^ m) ^ 4 / (Nat.factorial 4 : ℝ) ≤
          ∑ i ∈ Finset.range 5, ((2 : ℝ) ^ m) ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i ↦ ((2 : ℝ) ^ m) ^ i / (Nat.factorial i : ℝ))
          (fun i _ ↦ by positivity) (by decide : 4 ∈ Finset.range 5)
      have h4_eq : ((2 : ℝ) ^ m) ^ 4 / (Nat.factorial 4 : ℝ) = (16 : ℝ) ^ m / 24 := by
        rw [← pow_mul, mul_comm m 4, pow_mul]; norm_num [Nat.factorial]
      linarith
    calc (16 : ℝ) ^ m / 24 ≤ Real.exp ((2 : ℝ) ^ m) := hexp_ge
      _ ≤ Real.exp (HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (((2 : ℝ) ^ (m + 1)) • e0Vec) -
            HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0) := Real.exp_le_exp.mpr hge_2m
      _ = 1 * Real.exp (HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (((2 : ℝ) ^ (m + 1)) • e0Vec) -
            HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0) := (one_mul _).symm
      _ ≤ (HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (((2 : ℝ) ^ (m + 1)) • e0Vec) -
            HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0) *
          Real.exp (HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] (((2 : ℝ) ^ (m + 1)) • e0Vec) -
            HEps l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0) :=
        mul_le_mul_of_nonneg_right hge_1 (Real.exp_pos _).le
  have hset_le : ∫ _ in S, ((16 : ℝ) ^ m / 24) ∂μProb ≤
      ∫ ω in S, lyapPhi (hTilde l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)
        ((CFC.sqrt (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)).toEuclideanLin
          (l2InitOfNat ω.1)) ∂μProb :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hS_m hconst_le
  have hle_full : ∫ ω in S, lyapPhi (hTilde l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)
        ((CFC.sqrt (gradCov l2Cost 1 unifTwoPointR ![1 / 2, 1 / 2] 0)).toEuclideanLin
          (l2InitOfNat ω.1)) ∂μProb ≤ I :=
    setIntegral_le_integral hint (ae_of_all _ hPhi_nn)
  have hconst_val : ∫ _ in S, ((16 : ℝ) ^ m / 24) ∂μProb =
      (4 : ℝ) ^ m / (96 * (m + 1 : ℝ) * (m + 2 : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hS_measure (m + 1),
      ENNReal.toReal_ofReal (natProb_pos (m + 1)).le]
    change tailWeight m * ((16 : ℝ) ^ m / 24) = _
    dsimp only [tailWeight]
    rw [pow_succ, show (16 : ℝ) ^ m = (4 : ℝ) ^ m * (4 : ℝ) ^ m by
      rw [← mul_pow]; norm_num]
    field_simp [pow_ne_zero m (by norm_num : (4 : ℝ) ≠ 0)]
    ring
  have hI_le : (4 : ℝ) ^ m / (96 * (m + 1 : ℝ) * (m + 2 : ℝ)) ≤ I := by linarith
  have hmul := (div_le_iff₀ (show 0 < 96 * (m + 1 : ℝ) * (m + 2 : ℝ) by positivity)).mp hI_le
  have hcube := pow_four_ge_cube m
  have hm_gt : 1536 * max I 1 + 1 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hpoly : (m + 1 : ℝ) * (m + 2 : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
  have hmax_nn : 0 ≤ max I 1 := le_trans (by norm_num) (le_max_right I 1)
  have h5 : I * (96 * ((m + 1 : ℝ) * (m + 2 : ℝ))) ≤
      max I 1 * (96 * (4 * (m : ℝ) ^ 2)) := by
    calc I * (96 * ((m + 1 : ℝ) * (m + 2 : ℝ)))
        ≤ max I 1 * (96 * ((m + 1 : ℝ) * (m + 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max I 1 * (96 * (4 * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hmax_nn
  have h6 : (m : ℝ) ^ 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 * (1536 * max I 1) := by nlinarith
  have h7 : (m : ℝ) ≤ 1536 * max I 1 := le_of_mul_le_mul_left h6 (by positivity)
  linarith

private lemma not_nonAsymptoticRate_l2Init :
    let μProb : Measure ProdSpace := natMeasure.prod (Measure.infinitePi fun _ ↦ unifTwoPointR)
    ¬ ∃ c_ε > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω : ProdSpace,
          ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] (fun k ω ↦ ω.2 k)
              (fun ω ↦ l2InitOfNat ω.1) (1 / 4) 1 (1 / 16) n ω - 0‖ ^ 2 ∂μProb ≤
        c_ε / (n : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
  intro μProb
  rintro ⟨c_ε, hc_pos, hrate⟩
  have : IsProbabilityMeasure unifTwoPointR := isProbabilityMeasure_unifTwoPointR
  have : IsProbabilityMeasure natMeasure := isProbabilityMeasure_natMeasure
  let V₀ : ProdSpace → EuclideanSpace ℝ (Fin 2) := fun ω ↦ l2InitOfNat ω.1
  let Xseq : ℕ → ProdSpace → Fin 2 := fun k ω ↦ ω.2 k
  have hν_pos : ∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hν_sum : ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have hc_meas : ∀ j : Fin 2, Measurable (fun x ↦ l2Cost x j) := fun _ ↦ Measurable.of_discrete
  have he0_orth : e0Vec ∈ vJOrth 2 := (mem_vJOrth_iff (by norm_num) e0Vec).mpr (by
    rw [Fin.sum_univ_two]; simp [e0Vec])
  have he0_sq : ‖e0Vec‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0Vec]; norm_num
  have hV0_orth : ∀ ω, V₀ ω ∈ vJOrth 2 := fun ω ↦ by
    dsimp only [V₀]; cases ω.1 with
    | zero => exact (vJOrth 2).zero_mem
    | succ m => exact (vJOrth 2).smul_mem _ he0_orth
  have hV0_meas : StronglyMeasurable[prodFiltration 0] V₀ := by
    have hle : atomSpace none ≤ prodFiltration 0 :=
      le_iSup₂_of_le (none : Option ℕ) (Or.inl rfl) le_rfl
    exact ((Measurable.of_discrete (f := l2InitOfNat)).comp
      (comap_measurable Prod.fst)).mono hle le_rfl |>.stronglyMeasurable
  have hX_meas : ∀ k, Measurable[prodFiltration (k + 1)] (Xseq (k + 1)) := fun k ↦ by
    have hle : atomSpace (some (k + 1)) ≤ prodFiltration (k + 1) :=
      le_iSup₂_of_le (some (k + 1)) (Or.inr ⟨k + 1, Nat.succ_pos k, le_rfl, rfl⟩) le_rfl
    exact (comap_measurable (fun ω : ProdSpace ↦ ω.2 (k + 1))).mono hle le_rfl
  have hV0_L2 : MemLp V₀ 2 μProb := l2Init_memLp
  have hV0_sq_int : Integrable (fun ω ↦ ‖V₀ ω‖ ^ 2) μProb :=
    (memLp_two_iff_integrable_sq (hV0_meas.mono (prodFiltration.le 0)).norm.aestronglyMeasurable).mp
      hV0_L2.norm
  have hint_V : ∀ n : ℕ, Integrable (fun ω ↦
      ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ ^ 2) μProb := fun n ↦ by
    have hadp := stronglyAdapted_sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16)
      hc_meas hX_meas hV0_meas n
    have hmeas_n : AEStronglyMeasurable (fun ω ↦
        ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ ^ 2) μProb :=
      (((hadp.mono (prodFiltration.le n)).sub
        stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
    refine Integrable.mono' ((hV0_sq_int.const_mul 2).add (integrable_const (8 * (n : ℝ) ^ 4)))
      hmeas_n (ae_of_all _ fun ω ↦ ?_)
    have hdiff := norm_sgnV_sub_V0_le (by norm_num) l2Cost 1 hν_pos hν_sum Xseq V₀ hV0_orth
      (α := 1 / 4) (γ := 1) (β := 1 / 16) (by norm_num) (by norm_num) (by norm_num) n ω
    have hnorm : ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ ≤
        ‖V₀ ω‖ + 2 * (n : ℝ) ^ 2 := by
      have htri := norm_add_le
        (sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - V₀ ω) (V₀ ω)
      simp only [sub_zero, sub_add_cancel] at htri ⊢
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖V₀ ω‖ - 2 * (n : ℝ) ^ 2)]
  have hS_measure : ∀ k : ℕ, μProb {ω : ProdSpace | ω.1 = k} = ENNReal.ofReal (natProb k) := by
    intro k
    have hpre : {ω : ProdSpace | ω.1 = k} = ({k} : Set ℕ) ×ˢ (Set.univ : Set (ℕ → Fin 2)) := by
      ext ⟨a, b⟩; simp
    rw [hpre, Measure.prod_prod, natMeasure_singleton, measure_univ, mul_one]
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (4 * c_ε * 144 + 1))
  have hr1 : 1 ≤ r := by
    have h1 : (1 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
    exact_mod_cast h1.le
  let n : ℕ := 16 ^ r
  let m : ℕ := 8 * r + 2
  have hn1 : 1 ≤ n := Nat.one_le_pow r 16 (by norm_num)
  let S := {ω : ProdSpace | ω.1 = m + 1}
  have hS_m : MeasurableSet S := measurable_fst (measurableSet_singleton (m + 1))
  have hconst_le : ∀ ω ∈ S, (4 : ℝ) ^ (m + 1) / 4 ≤
      ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ ^ 2 := fun ω hω ↦ by
    have hVω : V₀ ω = ((2 : ℝ) ^ (m + 1)) • e0Vec := by
      dsimp only [V₀]; rw [show ω.1 = m + 1 from hω]; rfl
    have hV0_norm : (2 : ℝ) ^ (m + 1) ≤ ‖V₀ ω‖ := by
      have hsq : ((2 : ℝ) ^ (m + 1)) ^ 2 ≤ ‖V₀ ω‖ ^ 2 := by
        rw [hVω, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), mul_pow, he0_sq]
        nlinarith [sq_nonneg ((2 : ℝ) ^ (m + 1))]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have h2m_eq : (2 : ℝ) ^ (m + 1) = 8 * (n : ℝ) ^ 2 := by
      dsimp only [m, n]; push_cast
      have h1 : (2 : ℝ) ^ (8 * r + 2 + 1) = (2 : ℝ) ^ 3 * ((2 : ℝ) ^ 8) ^ r := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h2 : ((16 : ℝ) ^ r) ^ 2 = ((2 : ℝ) ^ 8) ^ r := by
        rw [← pow_mul, ← pow_mul, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
        congr 1; ring
      rw [h1, h2]; norm_num
    have hdiff := norm_sgnV_sub_V0_le (by norm_num) l2Cost 1 hν_pos hν_sum Xseq V₀ hV0_orth
      (α := 1 / 4) (γ := 1) (β := 1 / 16) (by norm_num) (by norm_num) (by norm_num) n ω
    have htri : ‖V₀ ω‖ ≤
        ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ +
          ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - V₀ ω‖ := by
      have h1 := norm_add_le (sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω)
        (V₀ ω - sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω)
      rw [add_sub_cancel, norm_sub_rev] at h1
      simpa using h1
    have hge : (2 : ℝ) ^ (m + 1) / 2 ≤
        ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ := by
      linarith [sq_nonneg (n : ℝ)]
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    have hlhs : ((2 : ℝ) ^ (m + 1) / 2) ^ 2 = (4 : ℝ) ^ (m + 1) / 4 := by
      rw [div_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
    linarith
  have hset_le : ∫ _ in S, ((4 : ℝ) ^ (m + 1) / 4) ∂μProb ≤
      ∫ ω in S, ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ ^ 2 ∂μProb :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint_V n).integrableOn hS_m hconst_le
  have hle_full : ∫ ω in S,
        ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ ^ 2 ∂μProb ≤
      ∫ ω, ‖sgnV l2Cost 1 ![1 / 2, 1 / 2] Xseq V₀ (1 / 4) 1 (1 / 16) n ω - 0‖ ^ 2 ∂μProb :=
    setIntegral_le_integral (hint_V n) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hconst_val : ∫ _ in S, ((4 : ℝ) ^ (m + 1) / 4) ∂μProb =
      1 / (4 * ((8 * (r : ℝ) + 3) * (8 * (r : ℝ) + 4))) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hS_measure (m + 1),
      ENNReal.toReal_ofReal (natProb_pos (m + 1)).le]
    change tailWeight m * ((4 : ℝ) ^ (m + 1) / 4) = _
    dsimp only [tailWeight, m]; push_cast
    field_simp [pow_ne_zero (8 * r + 2 + 1) (by norm_num : (4 : ℝ) ≠ 0)]
    ring
  have hrpow_n : ((n : ℝ)) ^ (1 - (1 / 4 : ℝ)) = (8 : ℝ) ^ r := by
    dsimp only [n]; push_cast
    rw [show (1 : ℝ) - 1 / 4 = (3 : ℝ) / 4 by norm_num,
      ← Real.rpow_natCast (16 : ℝ) r, ← Real.rpow_mul (by norm_num),
      show (r : ℝ) * (3 / 4 : ℝ) = (3 / 4 : ℝ) * (r : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    congr 1
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr_ub := hrate n hn1
  rw [hrpow_n] at hr_ub
  have hcomb : 1 / (4 * ((8 * (r : ℝ) + 3) * (8 * (r : ℝ) + 4))) ≤ c_ε / (8 : ℝ) ^ r := by
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcomb
  have hr_gt : 4 * c_ε * 144 + 1 < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hpoly : (8 * (r : ℝ) + 3) * (8 * (r : ℝ) + 4) ≤ 144 * (r : ℝ) ^ 2 := by nlinarith
  have hcube := pow_eight_ge_cube r
  have h3 : (r : ℝ) ^ 2 * (r : ℝ) ≤ (r : ℝ) ^ 2 * (4 * c_ε * 144) := by
    have h4 : 4 * c_ε * ((8 * (r : ℝ) + 3) * (8 * (r : ℝ) + 4)) ≤
        4 * c_ε * (144 * (r : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    nlinarith
  have h4 : (r : ℝ) ≤ 4 * c_ε * 144 := le_of_mul_le_mul_left h3 (by positivity)
  linarith

/-- Concrete genuine-domain i.i.d. counterexample refuting both Proposition `prop:Phip`
(integrability of `Φ(G_*^{1/2} V₀)`) and literal Theorem `theo:rates-nonasymp`
(`\eqref{eq:nonasymp1}`) under the paper's standing assumption `V₀ ∈ L² ∩ ⟨v_J⟩^⊥` alone.

Every standing and local hypothesis of Theorem `theo:rates-nonasymp` holds — including
`MemLp V₀ 2 μProb`, `V₀ ω ∈ vJOrth 2`, `StronglyMeasurable[ℱ 0] V₀`, i.i.d. `Xseq ~ μ`
independent of `ℱ`, `0 < α < 1/2`, `0 < β`, `4β < 1 - 2α`, `0 < γ`, `0 ≤ c`, `c ∈ L²(μ)`,
`0 < orthLambdaMin G_*`, and `gradCov ≤ hessHEps` — yet `Φ(G_*^{1/2} V₀) ∉ L¹(μProb)` and
`E[‖V̂_n - v*‖²]` decays no faster than `Ω((log n)⁻²)`, contradicting `O(n^{-(1 - α)})`. -/
theorem counterexample_nonAsymptoticRates_L2_init :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μProb : Measure Ω) (_ : IsProbabilityMeasure μProb)
      (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (ν : Fin 2 → ℝ) (ε : ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (ℱ : Filtration ℕ m0) (Xseq : ℕ → Ω → Fin 2)
      (V₀ : Ω → EuclideanSpace ℝ (Fin 2)) (α γ β : ℝ)
      (vStar : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 < ν j) ∧
      (∑ j, ν j = 1) ∧
      (∀ x j, 0 ≤ c x j) ∧
      (∀ j, Measurable (fun x ↦ c x j)) ∧
      (∀ j, Integrable (fun x ↦ c x j ^ 2) μ) ∧
      0 < ε ∧
      0 < α ∧ α < 1 / 2 ∧ 0 < β ∧ 4 * β < 1 - 2 * α ∧ 0 < γ ∧
      vStar ∈ vJOrth 2 ∧
      IsMinOn (HEps c ε μ ν) Set.univ vStar ∧
      0 < orthLambdaMin (gradCov c ε μ ν vStar) ∧
      gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar ∧
      (∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1))) ∧
      (∀ k, Measure.map (Xseq (k + 1)) μProb = μ) ∧
      (∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb) ∧
      iIndepFun (fun k ω ↦ Xseq (k + 1) ω) μProb ∧
      StronglyMeasurable[ℱ 0] V₀ ∧
      (∀ ω, V₀ ω ∈ vJOrth 2) ∧
      MemLp V₀ 2 μProb ∧
      (¬ Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
        ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) ∧
      (¬ ∃ c_ε > 0, ∀ n : ℕ, 1 ≤ n →
        ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤
          c_ε / (n : ℝ) ^ (1 - α)) := by
  have hμ_prob : IsProbabilityMeasure unifTwoPointR := isProbabilityMeasure_unifTwoPointR
  have hμ0_prob : IsProbabilityMeasure natMeasure := isProbabilityMeasure_natMeasure
  let μProb : Measure ProdSpace := natMeasure.prod (Measure.infinitePi fun _ ↦ unifTwoPointR)
  have hμProb_prob : IsProbabilityMeasure μProb := inferInstance
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Xseq : ℕ → ProdSpace → Fin 2 := fun k ω ↦ ω.2 k
  let V₀ : ProdSpace → EuclideanSpace ℝ (Fin 2) := fun ω ↦ l2InitOfNat ω.1
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hν_sum : ∑ j, ν j = 1 := by rw [Fin.sum_univ_two]; norm_num [ν]
  have hc_nonneg : ∀ x j, 0 ≤ l2Cost x j := fun x j ↦ by
    fin_cases x <;> fin_cases j <;> simp only [l2Cost] <;> norm_num [Real.log_nonneg]
  have hc_meas : ∀ j, Measurable (fun x ↦ l2Cost x j) := fun _ ↦ Measurable.of_discrete
  have hc_int : ∀ j, Integrable (fun x ↦ l2Cost x j) unifTwoPointR := fun _ ↦ Integrable.of_finite
  have hc_sq_int : ∀ j, Integrable (fun x ↦ l2Cost x j ^ 2) unifTwoPointR :=
    fun _ ↦ Integrable.of_finite
  have hexp_neg_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hsum0_0 : ∑ k : Fin 2, ν k * Real.exp (((0 : EuclideanSpace ℝ (Fin 2)).ofLp k -
      l2Cost 0 k) / 1) = 3 / 4 := by
    rw [Fin.sum_univ_two]
    simp only [l2Cost, ν, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, sub_zero, zero_sub, div_one, Real.exp_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp_neg_log2]
    norm_num
  have hsum1_0 : ∑ k : Fin 2, ν k * Real.exp (((0 : EuclideanSpace ℝ (Fin 2)).ofLp k -
      l2Cost 1 k) / 1) = 3 / 4 := by
    rw [Fin.sum_univ_two]
    simp only [l2Cost, ν, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, sub_zero, zero_sub, div_one, Real.exp_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp_neg_log2]
    norm_num
  have hpi0 : (gibbsWeight l2Cost 1 ν 0 0).ofLp 0 = 2 / 3 ∧
      (gibbsWeight l2Cost 1 ν 0 0).ofLp 1 = 1 / 3 := by
    constructor
    · rw [gibbsWeight_apply, hsum0_0]
      simp only [l2Cost, ν, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte, sub_zero, zero_div,
        Real.exp_zero, mul_one, Matrix.cons_val_zero]; norm_num
    · rw [gibbsWeight_apply, hsum0_0]
      simp only [l2Cost, ν, WithLp.ofLp_zero, Pi.zero_apply, show (0 : Fin 2) ≠ 1 by decide,
        ↓reduceIte, zero_sub, div_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp_neg_log2]
      norm_num
  have hpi1 : (gibbsWeight l2Cost 1 ν 1 0).ofLp 0 = 1 / 3 ∧
      (gibbsWeight l2Cost 1 ν 1 0).ofLp 1 = 2 / 3 := by
    constructor
    · rw [gibbsWeight_apply, hsum1_0]
      simp only [l2Cost, ν, WithLp.ofLp_zero, Pi.zero_apply, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, zero_sub, div_one, Matrix.cons_val_zero, hexp_neg_log2]; norm_num
    · rw [gibbsWeight_apply, hsum1_0]
      simp only [l2Cost, ν, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte, sub_zero, zero_div,
        Real.exp_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hgrad0 : gradHEps l2Cost 1 unifTwoPointR ν 0 = 0 :=
    gradHEps_unifTwoPoint_symmR l2Cost 1 0 (by norm_num) hpi0 hpi1
  have hmin : IsMinOn (HEps l2Cost 1 unifTwoPointR ν) Set.univ 0 :=
    isMinOn_univ_of_gradHEps_eq_zero l2Cost one_pos unifTwoPointR hν_pos hν_sum hc_int hgrad0
  have hG_eq : gradCov l2Cost 1 unifTwoPointR ν 0 = (1 / 18 : ℝ) • projJ 2 :=
    (gradCov_unifTwoPoint_symmR l2Cost 1 0 (by norm_num) hpi0 hpi1).trans (by norm_num)
  have hH_eq : hessHEps l2Cost 1 unifTwoPointR ν 0 = (4 / 9 : ℝ) • projJ 2 :=
    (hessHEps_unifTwoPoint_symmR l2Cost 1 0 (by norm_num) hpi0 hpi1).trans (by norm_num)
  have hG_pos : 0 < orthLambdaMin (gradCov l2Cost 1 unifTwoPointR ν 0) := by
    rw [hG_eq, orthLambdaMin_smul_projJ_twoR]; norm_num
  have hGH : gradCov l2Cost 1 unifTwoPointR ν 0 ≤ hessHEps l2Cost 1 unifTwoPointR ν 0 := by
    rw [hG_eq, hH_eq, Matrix.le_iff]
    have hdiff : (4 / 9 : ℝ) • projJ 2 - (1 / 18 : ℝ) • projJ 2 = (7 / 18 : ℝ) • projJ 2 := by
      rw [← sub_smul]; norm_num
    rw [hdiff]
    exact (posSemidef_projJ (by norm_num)).smul (by norm_num)
  have hX_meas : ∀ k, Measurable[prodFiltration (k + 1)] (Xseq (k + 1)) := fun k ↦ by
    have hle : atomSpace (some (k + 1)) ≤ prodFiltration (k + 1) :=
      le_iSup₂_of_le (some (k + 1)) (Or.inr ⟨k + 1, Nat.succ_pos k, le_rfl, rfl⟩) le_rfl
    exact (comap_measurable (fun ω : ProdSpace ↦ ω.2 (k + 1))).mono hle le_rfl
  have hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = unifTwoPointR := fun k ↦ by
    have hcomp : Xseq (k + 1) = (fun x : ℕ → Fin 2 ↦ x (k + 1)) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (k + 1)) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact Measure.infinitePi_map_eval (fun _ ↦ unifTwoPointR) (k + 1)
  have hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance)
      (prodFiltration k) μProb := fun k ↦ indep_coord_prodFiltration k
  have hX_iIndep : iIndepFun (fun k ω ↦ Xseq (k + 1) ω) μProb :=
    (iIndep_atomSpace (μ₀ := natMeasure) (μ := unifTwoPointR)).precomp
      (g := fun k : ℕ ↦ some (k + 1)) fun a b h ↦ by
        have := Option.some.inj h; omega
  have hV0_meas : StronglyMeasurable[prodFiltration 0] V₀ := by
    have hle : atomSpace none ≤ prodFiltration 0 :=
      le_iSup₂_of_le (none : Option ℕ) (Or.inl rfl) le_rfl
    exact ((Measurable.of_discrete (f := l2InitOfNat)).comp
      (comap_measurable Prod.fst)).mono hle le_rfl |>.stronglyMeasurable
  have he0_orth : e0Vec ∈ vJOrth 2 := (mem_vJOrth_iff (by norm_num) e0Vec).mpr (by
    rw [Fin.sum_univ_two]; simp [e0Vec])
  have hV0_orth : ∀ ω, V₀ ω ∈ vJOrth 2 := fun ω ↦ by
    dsimp only [V₀]; cases ω.1 with
    | zero => exact (vJOrth 2).zero_mem
    | succ m => exact (vJOrth 2).smul_mem _ he0_orth
  exact ⟨ProdSpace, inferInstance, μProb, hμProb_prob, unifTwoPointR, hμ_prob, ν, 1, l2Cost,
    prodFiltration, Xseq, V₀, 1 / 4, 1, 1 / 16, 0, hν_pos, hν_sum, hc_nonneg, hc_meas, hc_sq_int,
    one_pos, by norm_num, by norm_num, by norm_num, by norm_num, one_pos, (vJOrth 2).zero_mem,
    hmin, hG_pos, hGH, hX_meas, hX_law, hX_indep, hX_iIndep, hV0_meas, hV0_orth, l2Init_memLp,
    not_integrable_lyapPhi_l2Init hmin hG_pos, not_nonAsymptoticRate_l2Init⟩

end NonAsymptoticL2Init

end Papers.arxiv_2107_05291
