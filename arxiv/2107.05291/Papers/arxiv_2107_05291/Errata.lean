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
public import Papers.arxiv_2107_05291.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2107_05291.ProjectedInverse
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Genuine-Domain Counterexamples to Verified Source Discrepancies

This module establishes compiling, genuine-domain counterexamples under all standing assumptions
of *A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`) for Sections 1–5 of `README.md#formalization-notes` (with Sections 6–7 in
`ErrataRates.lean`):

1. **Erratum 1 (`\eqref{eq:boundlambdamin}`, `prop:keystone`, `\eqref{ineq:eiglower}`)**:
   * `counterexample_boundlambdamin_and_keystone`: a 2-point probability distribution with
     `ν = ![1/3, 2/3]`, `ε = 1 ≤ min(ν)/(max(ν) - min(ν))`, nonnegative integrable cost `c`,
     unique minimizer `v* = 0 ∈ vJOrth 2`, and `orthLambdaMin (gradCov c ε μ ν v*) = 1/4 > 0`,
     yet `orthLambdaMin (hessHEps c ε μ ν v*) = 7/36 < 1/3 = min(ν)/ε`,
     `¬ (gradCov c ε μ ν v* ≤ hessHEps c ε μ ν v*)`, and
     `orthLambdaMin (gammaMatrix G_* H_*) = 7/9 < 1`.
   * `counterexample_keystone_uniform`: uniform `ν = ![1/2, 1/2]` counterexample refuting the
     line-442 remark that uniform weights require no restriction on `ε`.
2. **Erratum 2 (`\eqref{eq:asrateinvSnSGN}` and `\eqref{eq:UBmax2}`)**:
   * `counterexample_UBmax2` and `counterexample_asrateinvSnSGN`: for every instance with `2 ≤ J`,
     `0 < γ`, and `0 < β < 1`, `(v_J)ᵀ S̄_n v_J ≤ C n^(-β)` forces `(v_J)ᵀ S̄_n⁻¹ v_J ≥ c n^β → +∞`,
     causing `eigMax (S̄_n⁻¹) → +∞`, `E[(eigMax S̄_n⁻¹)²] → +∞`, and `‖S̄_n⁻¹ - G_*⁻‖_F → +∞`
     everywhere (`counterexample_asrateinvSnSGN_and_UBmax2_iid` witnesses joint satisfiability on an
     i.i.d. product space).
3. **Erratum 3 (`\eqref{eq:lingrad1}`)**:
   * `counterexample_lingrad1`: scaling `c = (1/200) c₀`, `ε = 1/200`, `v = (1/200) w₀` satisfies
     all standing assumptions and `gradCov ≤ hessHEps` while violating the `O(ε⁻¹) ‖v - v*‖²`
     gradient-linearization bound.
4. **Erratum 4 (`\eqref{eq:rec_inv_Sn2}`)**:
   * `counterexample_rec_inv_Sn2`: at `J = 2`, `n = 1`, `ε = 1`, omitting `P_J · P_J` around
     `diag(π₁⁻¹)` yields `(2/3) • P_J ≠ (9/13) • P_J = H₁⁻`.
5. **Erratum 5 (`\eqref{eq:DecRn}` and `\eqref{eq:boundlambda_SnSGN_min}`)**:
   * `counterexample_DecRn`: at `J = 2, p = 1, n = 2, β = 1/4`, the `(1, 1)` entry of `R₂` has
     `2^(-1/4) < 1`, refuting `\eqref{eq:DecRn}`.
   * `counterexample_boundlambda_SnSGN_min`: at `J = 2, n = 4, γ = 1000, β = 2/5`, dropping `+ 1`
     inside `(n / J)^(1 - β)` violates the first inequality of `\eqref{eq:boundlambda_SnSGN_min}`.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Finite Two-Point Measure and `2 × 2` Projection Helpers -/

section Helpers

private lemma isProbabilityMeasure_twoPoint {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • Measure.dirac (0 : Fin 2) + b • Measure.dirac 1) := by
  refine ⟨?_⟩
  simp [hab]

private lemma integral_twoPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ≥0∞} (hab : a + b = 1) (f : Fin 2 → E) :
    ∫ x : Fin 2, f x ∂(a • Measure.dirac (0 : Fin 2) + b • Measure.dirac 1) =
      a.toReal • f 0 + b.toReal • f 1 := by
  have h1 : IsFiniteMeasure (a • Measure.dirac (0 : Fin 2)) := by
    refine ⟨?_⟩
    have ha : a ≤ 1 := le_self_add.trans_eq hab
    simp [ha.trans_lt ENNReal.one_lt_top]
  have h2 : IsFiniteMeasure (b • Measure.dirac (1 : Fin 2)) := by
    refine ⟨?_⟩
    have hb : b ≤ 1 := le_add_self.trans_eq hab
    simp [hb.trans_lt ENNReal.one_lt_top]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]

private noncomputable def unifTwoPoint : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1

private lemma unifTwoPoint_prob_eq_one :
    ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma isProbabilityMeasure_unifTwoPoint : IsProbabilityMeasure unifTwoPoint :=
  isProbabilityMeasure_twoPoint unifTwoPoint_prob_eq_one

private lemma integral_unifTwoPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 2 → E) :
    ∫ x : Fin 2, f x ∂unifTwoPoint = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 1 := by
  rw [unifTwoPoint, integral_twoPoint unifTwoPoint_prob_eq_one, ENNReal.toReal_ofReal (by norm_num)]

private lemma gibbsWeight_fin2_zero {X : Type*} (c : X → Fin 2 → ℝ) (ν : Fin 2 → ℝ) (x : X)
    {a b : ℝ} (ha : ν 0 * Real.exp (-c x 0) = a) (hb : ν 1 * Real.exp (-c x 1) = b)
    (_hab : a + b ≠ 0) :
    (gibbsWeight c 1 ν x 0).ofLp 0 = a / (a + b) ∧
      (gibbsWeight c 1 ν x 0).ofLp 1 = b / (a + b) := by
  have hsum : (∑ k : Fin 2, ν k * Real.exp (((0 : EuclideanSpace ℝ (Fin 2)).ofLp k - c x k) / 1))
      = a + b := by
    rw [Fin.sum_univ_two]
    simpa [div_one] using congrArg₂ (· + ·) ha hb
  constructor
  · rw [gibbsWeight_apply, hsum]
    simpa [div_one] using congrArg (· / (a + b)) ha
  · rw [gibbsWeight_apply, hsum]
    simpa [div_one] using congrArg (· / (a + b)) hb

private lemma projJ_two_apply :
    projJ 2 0 0 = 1 / 2 ∧ projJ 2 0 1 = -1 / 2 ∧
      projJ 2 1 0 = -1 / 2 ∧ projJ 2 1 1 = 1 / 2 := by
  simp only [projJ_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma matrix_eq_smul_projJ_two {M : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}
    (h00 : M 0 0 = a) (h01 : M 0 1 = -a) (h10 : M 1 0 = -a) (h11 : M 1 1 = a) :
    M = (2 * a) • projJ 2 := by
  have hp := projJ_two_apply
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

private lemma orthLambdaMin_smul_projJ_two (s : ℝ) : orthLambdaMin (s • projJ 2) = s := by
  obtain ⟨v, hv, hv1, hveq⟩ := exists_unit_mem_vJOrth_eq_orthLambdaMin (by norm_num) (s • projJ 2)
  rw [← hveq]
  have hp : (projJ 2).toEuclideanLin v = v := (projJ_mulVec_eq_self_iff (by norm_num) v).mpr hv
  have hlin : (s • projJ 2).toEuclideanLin v = s • (projJ 2).toEuclideanLin v := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hlin, hp, inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one]

private lemma covariancePseudoInverse_projJ_two :
    (projJ 2).covariancePseudoInverse = projJ 2 := by
  refine (eq_covariancePseudoInverse_of_penrose (posSemidef_projJ (by norm_num)) ?_ ?_ ?_ ?_).symm
  · rw [projJ_mul_projJ (by norm_num), projJ_mul_projJ (by norm_num)]
  · rw [projJ_mul_projJ (by norm_num), projJ_mul_projJ (by norm_num)]
  · rw [projJ_mul_projJ (by norm_num)]; exact isHermitian_projJ
  · rw [projJ_mul_projJ (by norm_num)]; exact isHermitian_projJ

private lemma covariancePseudoInverse_smul_projJ_two {s : ℝ} (hs : 0 ≤ s) :
    (s • projJ 2).covariancePseudoInverse = s⁻¹ • projJ 2 := by
  rw [Matrix.covariancePseudoInverse_smul _ hs, covariancePseudoInverse_projJ_two]

private lemma cfc_sqrt_smul_projJ_two {s : ℝ} (hs : 0 ≤ s) :
    CFC.sqrt (s • projJ 2) = Real.sqrt s • projJ 2 := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hs,
      projJ_mul_projJ (by norm_num)]
  · exact Matrix.nonneg_iff_posSemidef.mpr
      ((posSemidef_projJ (by norm_num)).smul (Real.sqrt_nonneg s))

private lemma gammaMatrix_smul_projJ_two {a b : ℝ} (ha : 0 < a) :
    gammaMatrix (a • projJ 2) (b • projJ 2) = (b / a) • projJ 2 := by
  have h2 : (0 : ℕ) < 2 := by norm_num
  rw [gammaMatrix_def, covariancePseudoInverse_smul_projJ_two ha.le,
    cfc_sqrt_smul_projJ_two (inv_nonneg.mpr ha.le)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, projJ_mul_projJ h2, smul_smul]
  congr 1
  calc Real.sqrt a⁻¹ * (b * Real.sqrt a⁻¹)
      = (Real.sqrt a⁻¹ * Real.sqrt a⁻¹) * b := by ring
    _ = a⁻¹ * b := by rw [Real.mul_self_sqrt (inv_nonneg.mpr ha.le)]
    _ = b / a := by rw [div_eq_inv_mul]

private lemma not_smul_projJ_two_le {a b : ℝ} (hba : b < a) : ¬ (a • projJ 2 ≤ b • projJ 2) := by
  intro hle
  have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := 0)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, projJ_two_apply.1] at hdiag
  linarith

private lemma gradHEps_unifTwoPoint_symm (c : Fin 2 → Fin 2 → ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {p q : ℝ} (hpq : p + q = 1)
    (hpi0 : (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = q)
    (hpi1 : (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = q ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p) :
    gradHEps c ε unifTwoPoint ![1 / 2, 1 / 2] v = 0 := by
  rw [gradHEps_def, integral_unifTwoPoint]
  ext j
  fin_cases j
  · change ((1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 0 v +
      (1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply,
      hpi0.1, hpi1.1, Matrix.cons_val_zero]
    linarith
  · change ((1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 0 v +
      (1 / 2 : ℝ) • gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply,
      hpi0.2, hpi1.2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

private lemma gradCov_unifTwoPoint_symm (c : Fin 2 → Fin 2 → ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {p q : ℝ} (hpq : p + q = 1)
    (hpi0 : (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = q)
    (hpi1 : (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = q ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p) :
    gradCov c ε unifTwoPoint ![1 / 2, 1 / 2] v = (2 * (p - 1 / 2) ^ 2) • projJ 2 := by
  have hq : q = 1 - p := by linarith
  have hg00 : (gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p - 1 / 2 := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0.1, Matrix.cons_val_zero]
  have hg01 : (gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = -(p - 1 / 2) := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0.2, hq,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hg10 : (gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = -(p - 1 / 2) := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi1.1, hq, Matrix.cons_val_zero]
    ring
  have hg11 : (gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p - 1 / 2 := by
    simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi1.2,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hint : ∀ i j : Fin 2, gradCov c ε unifTwoPoint ![1 / 2, 1 / 2] v i j =
      (1 / 2 : ℝ) * ((gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp i *
        (gradhEps c ε ![1 / 2, 1 / 2] 0 v).ofLp j) +
      (1 / 2 : ℝ) * ((gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp i *
        (gradhEps c ε ![1 / 2, 1 / 2] 1 v).ofLp j) := fun i j ↦ by
    rw [gradCov_apply, integral_unifTwoPoint, smul_eq_mul, smul_eq_mul]
  refine matrix_eq_smul_projJ_two (a := (p - 1 / 2) ^ 2) ?_ ?_ ?_ ?_
  · rw [hint 0 0, hg00, hg10]; ring
  · rw [hint 0 1, hg00, hg01, hg10, hg11]; ring
  · rw [hint 1 0, hg00, hg01, hg10, hg11]; ring
  · rw [hint 1 1, hg01, hg11]; ring

private lemma hessHEps_unifTwoPoint_symm (c : Fin 2 → Fin 2 → ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {p q : ℝ} (hpq : p + q = 1)
    (hpi0 : (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 0 = p ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 0 v).ofLp 1 = q)
    (hpi1 : (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 0 = q ∧
      (gibbsWeight c ε ![1 / 2, 1 / 2] 1 v).ofLp 1 = p) :
    hessHEps c ε unifTwoPoint ![1 / 2, 1 / 2] v = (2 * (p * q / ε)) • projJ 2 := by
  have hq : q = 1 - p := by linarith
  have hint : ∀ i j : Fin 2, hessHEps c ε unifTwoPoint ![1 / 2, 1 / 2] v i j =
      (1 / 2 : ℝ) * hesshEps c ε ![1 / 2, 1 / 2] 0 v i j +
      (1 / 2 : ℝ) * hesshEps c ε ![1 / 2, 1 / 2] 1 v i j := fun i j ↦ by
    rw [hessHEps_apply, integral_unifTwoPoint, smul_eq_mul, smul_eq_mul]
  refine matrix_eq_smul_projJ_two (a := p * q / ε) ?_ ?_ ?_ ?_
  · rw [hint 0 0]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi1.1, hq]
    ring
  · rw [hint 0 1]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi0.2, hpi1.1, hpi1.2, hq]
    ring
  · rw [hint 1 0]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi0.2, hpi1.1, hpi1.2, hq]
    ring
  · rw [hint 1 1]
    simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.vecMulVec_apply, smul_eq_mul, hpi0.2, hpi1.2, hq]
    ring

private lemma unifNu_pos : ∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) j := fun j ↦ by
  fin_cases j <;> norm_num

private lemma unifNu_sum : ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by
  rw [Fin.sum_univ_two]; norm_num

private lemma nonneg_offDiag_log {r : ℝ} (hr : 1 ≤ r) (x j : Fin 2) :
    0 ≤ (if x = j then (0 : ℝ) else Real.log r) := by
  split_ifs
  · exact le_rfl
  · exact Real.log_nonneg hr

private lemma nonneg_diag_log {r : ℝ} (hr : 1 ≤ r) (x j : Fin 2) :
    0 ≤ (if x = j then Real.log r else (0 : ℝ)) := by
  split_ifs
  · exact Real.log_nonneg hr
  · exact le_rfl

end Helpers

/-! ### 2. Erratum 1: `\eqref{eq:boundlambdamin}`, `prop:keystone`, and `\eqref{ineq:eiglower}` -/

section Erratum1

/-- Concrete genuine-domain counterexample refuting `\eqref{eq:boundlambdamin}`,
Proposition `prop:keystone` (`\eqref{eq:condeps}` ⇒ `\eqref{ineqGH}`), and `\eqref{ineq:eiglower}`
simultaneously while satisfying every standing assumption (`μ` probability measure, `ν > 0`
summing to `1`, nonnegative integrable cost `c`, unique minimizer `v* ∈ vJOrth 2`, invertibility
`0 < orthLambdaMin (gradCov c ε μ ν v*)`, and `\eqref{eq:condeps}`). -/
theorem counterexample_boundlambdamin_and_keystone :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (ν : Fin 2 → ℝ) (ε : ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (vStar : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 < ν j) ∧
      (∑ j, ν j = 1) ∧
      (∀ x j, 0 ≤ c x j) ∧
      (∀ j, Integrable (fun x ↦ c x j) μ) ∧
      0 < ε ∧
      vStar ∈ vJOrth 2 ∧
      gradHEps c ε μ ν vStar = 0 ∧
      IsMinOn (HEps c ε μ ν) Set.univ vStar ∧
      (∀ v ∈ vJOrth 2, IsMinOn (HEps c ε μ ν) (vJOrth 2) v → v = vStar) ∧
      0 < orthLambdaMin (gradCov c ε μ ν vStar) ∧
      (let mν := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ ν
       let Mν := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ ν
       ε ≤ mν / (Mν - mν)) ∧
      (let mν := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ ν
       orthLambdaMin (hessHEps c ε μ ν vStar) < mν / ε) ∧
      ¬ (gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar) ∧
      orthLambdaMin (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)) < 1 := by
  let aμ : ℝ≥0∞ := ENNReal.ofReal (1 / 3)
  let bμ : ℝ≥0∞ := ENNReal.ofReal (2 / 3)
  have hab : aμ + bμ = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ : Measure (Fin 2) := aμ • Measure.dirac 0 + bμ • Measure.dirac 1
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPoint hab
  let ν : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let ε : ℝ := 1
  let c : Fin 2 → Fin 2 → ℝ :=
    fun x j ↦ if x = 0 then (if j = 0 then 0 else Real.log 10)
      else (if j = 0 then Real.log (11 / 2) else 0)
  let vStar : EuclideanSpace ℝ (Fin 2) := 0
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hν_sum : ∑ j, ν j = 1 := by rw [Fin.sum_univ_two]; norm_num [ν]
  have hc_nonneg : ∀ x j, 0 ≤ c x j := fun x j ↦ by
    fin_cases x <;> fin_cases j <;> simp only [c] <;> norm_num
    · exact Real.log_nonneg (by norm_num)
    · exact Real.log_nonneg (by norm_num)
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun _ ↦ Integrable.of_finite
  have haμ_toReal : aμ.toReal = 1 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have hbμ_toReal : bμ.toReal = 2 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have hpi0 : (gibbsWeight c ε ν 0 vStar).ofLp 0 = 5 / 6 ∧
      (gibbsWeight c ε ν 0 vStar).ofLp 1 = 1 / 6 := by
    have h := gibbsWeight_fin2_zero c ν 0
      (a := (1 / 3 : ℝ)) (b := (1 / 15 : ℝ))
      (by simp [c, ν])
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]; norm_num)
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hpi1 : (gibbsWeight c ε ν 1 vStar).ofLp 0 = 1 / 12 ∧
      (gibbsWeight c ε ν 1 vStar).ofLp 1 = 11 / 12 := by
    have h := gibbsWeight_fin2_zero c ν 1
      (a := (2 / 33 : ℝ)) (b := (2 / 3 : ℝ))
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 11 / 2)]; norm_num)
      (by simp [c, ν])
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hgrad : gradHEps c ε μ ν vStar = 0 := by
    rw [gradHEps_def, integral_twoPoint hab, haμ_toReal, hbμ_toReal]
    ext j
    fin_cases j
    · change ((1 / 3 : ℝ) • gradhEps c ε ν 0 vStar +
        (2 / 3 : ℝ) • gradhEps c ε ν 1 vStar).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0.1, hpi1.1]
      norm_num [ν]
    · change ((1 / 3 : ℝ) • gradhEps c ε ν 0 vStar +
        (2 / 3 : ℝ) • gradhEps c ε ν 1 vStar).ofLp 1 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0.2, hpi1.2]
      norm_num [ν]
  have hmin : IsMinOn (HEps c ε μ ν) Set.univ vStar :=
    isMinOn_univ_of_gradHEps_eq_zero c (by norm_num) μ hν_pos hν_sum hc_int hgrad
  have huniq : ∀ v ∈ vJOrth 2, IsMinOn (HEps c ε μ ν) (vJOrth 2) v → v = vStar := by
    intro v hv hvmin
    obtain ⟨u, _, hu_uniq⟩ :=
      existsUnique_minimizer_HEps_vJOrth c (ε := ε) (by norm_num [ε]) μ hν_pos hν_sum hc_int
    have hv_eq : v = u := hu_uniq v ⟨hv, hvmin⟩
    have hvStar_eq : vStar = u :=
      hu_uniq vStar ⟨(vJOrth 2).zero_mem, fun w _ ↦ hmin (Set.mem_univ w)⟩
    exact hv_eq.trans hvStar_eq.symm
  have hG_eq : gradCov c ε μ ν vStar = (1 / 4 : ℝ) • projJ 2 := by
    have hg00 : (gradhEps c ε ν 0 vStar).ofLp 0 = 1 / 2 := by
      simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0.1]
      norm_num [ν]
    have hg01 : (gradhEps c ε ν 0 vStar).ofLp 1 = -1 / 2 := by
      simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi0.2]
      norm_num [ν]
    have hg10 : (gradhEps c ε ν 1 vStar).ofLp 0 = -1 / 4 := by
      simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi1.1]
      norm_num [ν]
    have hg11 : (gradhEps c ε ν 1 vStar).ofLp 1 = 1 / 4 := by
      simp only [gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply, hpi1.2]
      norm_num [ν]
    have hint : ∀ i j : Fin 2, gradCov c ε μ ν vStar i j =
        (1 / 3 : ℝ) * ((gradhEps c ε ν 0 vStar).ofLp i * (gradhEps c ε ν 0 vStar).ofLp j) +
        (2 / 3 : ℝ) * ((gradhEps c ε ν 1 vStar).ofLp i * (gradhEps c ε ν 1 vStar).ofLp j) :=
      fun i j ↦ by
        rw [gradCov_apply, integral_twoPoint hab, haμ_toReal, hbμ_toReal, smul_eq_mul, smul_eq_mul]
    refine (matrix_eq_smul_projJ_two (a := (1 / 8 : ℝ)) ?_ ?_ ?_ ?_).trans (by norm_num)
    · rw [hint 0 0, hg00, hg10]; norm_num
    · rw [hint 0 1, hg00, hg01, hg10, hg11]; norm_num
    · rw [hint 1 0, hg00, hg01, hg10, hg11]; norm_num
    · rw [hint 1 1, hg01, hg11]; norm_num
  have hH_eq : hessHEps c ε μ ν vStar = (7 / 36 : ℝ) • projJ 2 := by
    have hint : ∀ i j : Fin 2, hessHEps c ε μ ν vStar i j =
        (1 / 3 : ℝ) * hesshEps c ε ν 0 vStar i j + (2 / 3 : ℝ) * hesshEps c ε ν 1 vStar i j :=
      fun i j ↦ by
        rw [hessHEps_apply, integral_twoPoint hab, haμ_toReal, hbμ_toReal, smul_eq_mul, smul_eq_mul]
    refine (matrix_eq_smul_projJ_two (a := (7 / 72 : ℝ)) ?_ ?_ ?_ ?_).trans (by norm_num)
    · rw [hint 0 0]
      simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi1.1]
      norm_num [ε]
    · rw [hint 0 1]
      simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi0.2, hpi1.1, hpi1.2]
      norm_num [ε]
    · rw [hint 1 0]
      simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi0.2, hpi1.1, hpi1.2]
      norm_num [ε]
    · rw [hint 1 1]
      simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.2, hpi1.2]
      norm_num [ε]
  have hmν : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ ν = 1 / 3 := by
    refine le_antisymm (Finset.inf'_le ν (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> norm_num [ν]
  have hMν : Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ ν = 2 / 3 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (Finset.le_sup' ν (Finset.mem_univ 1))
    fin_cases j <;> norm_num [ν]
  refine ⟨μ, hμ_prob, ν, ε, c, vStar, hν_pos, hν_sum, hc_nonneg, hc_int, by norm_num,
    (vJOrth 2).zero_mem, hgrad, hmin, huniq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG_eq, orthLambdaMin_smul_projJ_two]; norm_num
  · dsimp only; rw [hmν, hMν]; norm_num [ε]
  · dsimp only; rw [hmν, hH_eq, orthLambdaMin_smul_projJ_two]; norm_num [ε]
  · rw [hG_eq, hH_eq]; exact not_smul_projJ_two_le (by norm_num)
  · rw [hG_eq, hH_eq, gammaMatrix_smul_projJ_two (by norm_num), orthLambdaMin_smul_projJ_two]
    norm_num

/-- Uniform-`ν` counterexample refuting the line-442 remark that `ν = ![1/2, 1/2]` requires no
restriction on `ε` in `prop:keystone` (`\eqref{ineqGH}`) and `\eqref{ineq:eiglower}`. -/
theorem counterexample_keystone_uniform :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (ν : Fin 2 → ℝ) (ε : ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (vStar : EuclideanSpace ℝ (Fin 2)),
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
      ¬ (gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar) ∧
      orthLambdaMin (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)) < 1 := by
  let μ : Measure (Fin 2) := unifTwoPoint
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unifTwoPoint
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ε : ℝ := 1
  let c : Fin 2 → Fin 2 → ℝ := fun x j ↦ if x = j then 0 else Real.log 9
  let vStar : EuclideanSpace ℝ (Fin 2) := 0
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hν_sum : ∑ j, ν j = 1 := by rw [Fin.sum_univ_two]; norm_num [ν]
  have hν_unif : ∀ i j, ν i = ν j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ν]
  have hc_nonneg : ∀ x j, 0 ≤ c x j := fun x j ↦ by
    fin_cases x <;> fin_cases j <;> simp only [c] <;> norm_num
    · exact Real.log_nonneg (by norm_num)
    · exact Real.log_nonneg (by norm_num)
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun _ ↦ Integrable.of_finite
  have hpi0 : (gibbsWeight c ε ν 0 vStar).ofLp 0 = 9 / 10 ∧
      (gibbsWeight c ε ν 0 vStar).ofLp 1 = 1 / 10 := by
    have h := gibbsWeight_fin2_zero c ν 0
      (a := (1 / 2 : ℝ)) (b := (1 / 18 : ℝ))
      (by simp [c, ν])
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 9)]; norm_num)
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hpi1 : (gibbsWeight c ε ν 1 vStar).ofLp 0 = 1 / 10 ∧
      (gibbsWeight c ε ν 1 vStar).ofLp 1 = 9 / 10 := by
    have h := gibbsWeight_fin2_zero c ν 1
      (a := (1 / 18 : ℝ)) (b := (1 / 2 : ℝ))
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 9)]; norm_num)
      (by simp [c, ν])
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hgrad : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1
  have hmin : IsMinOn (HEps c ε μ ν) Set.univ vStar :=
    isMinOn_univ_of_gradHEps_eq_zero c (by norm_num) μ hν_pos hν_sum hc_int hgrad
  have hG_eq : gradCov c ε μ ν vStar = (8 / 25 : ℝ) • projJ 2 :=
    (gradCov_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1).trans (by norm_num)
  have hH_eq : hessHEps c ε μ ν vStar = (9 / 50 : ℝ) • projJ 2 :=
    (hessHEps_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1).trans (by norm_num [ε])
  refine ⟨μ, hμ_prob, ν, ε, c, vStar, hν_pos, hν_sum, hν_unif, hc_nonneg, hc_int, by norm_num,
    (vJOrth 2).zero_mem, hgrad, hmin, ?_, ?_, ?_⟩
  · rw [hG_eq, orthLambdaMin_smul_projJ_two]; norm_num
  · rw [hG_eq, hH_eq]; exact not_smul_projJ_two_le (by norm_num)
  · rw [hG_eq, hH_eq, gammaMatrix_smul_projJ_two (by norm_num), orthLambdaMin_smul_projJ_two]
    norm_num

end Erratum1

/-! ### 3. Erratum 2: `\eqref{eq:asrateinvSnSGN}` and `\eqref{eq:UBmax2}` -/

section Erratum2

private lemma dotProduct_vJ_ofLp_self_err {J : ℕ} (hJ : 0 < J) :
    (vJ J).ofLp ⬝ᵥ (vJ J).ofLp = 1 := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
    inner_vJ_self hJ

private lemma dot_mulVec_eq_inner_err {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    v.ofLp ⬝ᵥ A.mulVec v.ofLp = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma sgnSBar_vJ_quad_le {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    (ε : ℝ) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
    0 < (vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp ∧
      (vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp ≤
        (1 + γ * Mν / (1 - β)) * (n : ℝ) ^ (-β) := by
  dsimp only
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSBar_pd : (sgnSBar c ε ν Xseq V₀ α γ β n ω).PosDef := by
    rw [sgnSBar_def]
    exact (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).smul (inv_pos.mpr hn_pos)
  have hv_ne : (vJ J).ofLp ≠ 0 := fun h ↦ by
    have h1 := dotProduct_vJ_ofLp_self_err hJ
    rw [h, dotProduct_zero] at h1
    exact one_ne_zero h1.symm
  refine ⟨by simpa using hSBar_pd.re_dotProduct_pos hv_ne, ?_⟩
  rw [sgnSBar_mulVec_vJ hJ c ε hν hν_sum Xseq V₀ α γ β hn ω, dotProduct_add, dotProduct_smul,
    dotProduct_vJ_ofLp_self_err hJ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_one, dot_mulVec_eq_inner_err]
  have hray : ⟪vJ J, (sgnRegMatrix J ν γ β n).toEuclideanLin (vJ J)⟫_ℝ ≤
      eigMax (sgnRegMatrix J ν γ β n) := by
    simpa [norm_sq_vJ hJ] using rayleigh_le_eigMax (sgnRegMatrix J ν γ β n) (vJ J)
  have heig := eigMax_sgnRegMatrix_le_rpow hJ (fun j ↦ (hν j).le) hγ hβ0 hβ1 hn
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hinv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-β) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hβ1.le
    rw [Real.rpow_one] at hpow
    rw [Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos β) hpow
  have hprod : (n : ℝ)⁻¹ * (γ * Mν * ((n : ℝ) ^ (1 - β) / (1 - β))) =
      (γ * Mν / (1 - β)) * (n : ℝ) ^ (-β) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le]
    field_simp [hn_pos.ne', h1mβ.ne']
  have h2 := mul_le_mul_of_nonneg_left (hray.trans heig) (inv_nonneg.mpr hn_pos.le)
  linarith [hinv_le, h2, hprod]

private lemma one_le_quad_mul_inv_quad {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosDef) :
    1 ≤ ((vJ J).ofLp ⬝ᵥ A.mulVec (vJ J).ofLp) *
      ((vJ J).ofLp ⬝ᵥ A⁻¹.mulVec (vJ J).ofLp) := by
  set R := CFC.sqrt A
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hR_sym : R.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hR_psd.isHermitian
  have hR_inner : ∀ x y : EuclideanSpace ℝ (Fin J),
      ⟪R.toEuclideanLin x, R.toEuclideanLin y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := fun x y ↦ by
    rw [hR_sym x (R.toEuclideanLin y)]
    have hcomp : R.toEuclideanLin (R.toEuclideanLin y) = (R * R).toEuclideanLin y := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, hRR]
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  let u : EuclideanSpace ℝ (Fin J) := R.toEuclideanLin (vJ J)
  let w : EuclideanSpace ℝ (Fin J) := R.toEuclideanLin (A⁻¹.toEuclideanLin (vJ J))
  have hone_vJ : (1 : Matrix (Fin J) (Fin J) ℝ).toEuclideanLin (vJ J) = vJ J := by
    ext i
    simp [Matrix.toEuclideanLin]
  have huw : ⟪u, w⟫_ℝ = 1 := by
    rw [hR_inner (vJ J) (A⁻¹.toEuclideanLin (vJ J))]
    have hcomp : A.toEuclideanLin (A⁻¹.toEuclideanLin (vJ J)) =
        (A * A⁻¹).toEuclideanLin (vJ J) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, hAAinv, hone_vJ, inner_vJ_self hJ]
  have hu2 : ‖u‖ ^ 2 = (vJ J).ofLp ⬝ᵥ A.mulVec (vJ J).ofLp := by
    rw [← real_inner_self_eq_norm_sq, dot_mulVec_eq_inner_err]
    exact hR_inner (vJ J) (vJ J)
  have hw2 : ‖w‖ ^ 2 = (vJ J).ofLp ⬝ᵥ A⁻¹.mulVec (vJ J).ofLp := by
    rw [← real_inner_self_eq_norm_sq, dot_mulVec_eq_inner_err]
    rw [hR_inner (A⁻¹.toEuclideanLin (vJ J)) (A⁻¹.toEuclideanLin (vJ J))]
    have hcomp : A.toEuclideanLin (A⁻¹.toEuclideanLin (vJ J)) =
        (A * A⁻¹).toEuclideanLin (vJ J) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, hAAinv, hone_vJ]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian) (vJ J) (vJ J)
  have hcs : (1 : ℝ) ≤ ‖u‖ * ‖w‖ := by
    calc (1 : ℝ) = |⟪u, w⟫_ℝ| := by rw [huw, abs_one]
      _ ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
  have hsq : (1 : ℝ) ≤ (‖u‖ * ‖w‖) ^ 2 := by nlinarith
  rw [mul_pow, hu2, hw2] at hsq
  exact hsq

private lemma sgnSBar_inv_vJ_quad_ge {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    (ε : ℝ) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
    (1 + γ * Mν / (1 - β))⁻¹ * (n : ℝ) ^ β ≤
      (vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹.mulVec (vJ J).ofLp := by
  dsimp only
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSBar_pd : (sgnSBar c ε ν Xseq V₀ α γ β n ω).PosDef := by
    rw [sgnSBar_def]
    exact (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).smul (inv_pos.mpr hn_pos)
  obtain ⟨ha_pos, ha_le⟩ := sgnSBar_vJ_quad_le hJ c ε hν hν_sum Xseq V₀ α hγ hβ0 hβ1 hn ω
  have hprod := one_le_quad_mul_inv_quad hJ hSBar_pd
  have hb_ge : ((vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp)⁻¹ ≤
      (vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹.mulVec (vJ J).ofLp :=
    (inv_le_iff_one_le_mul₀' ha_pos).mpr hprod
  have hC_ge : (1 + γ * Mν / (1 - β))⁻¹ * (n : ℝ) ^ β ≤
      ((vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp)⁻¹ := by
    refine (inv_anti₀ ha_pos ha_le).trans_eq' ?_
    rw [mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
  exact hC_ge.trans hb_ge

private lemma eigMax_sgnSBar_inv_le_nat {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    (ε : ℝ) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    0 ≤ eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ ∧
      eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_pd : (sgnS c ε ν Xseq V₀ α γ β n ω).PosDef := sgnS_posDef c ε Xseq V₀ α hγ β n ω
  have hSBar_pd : (sgnSBar c ε ν Xseq V₀ α γ β n ω).PosDef := by
    rw [sgnSBar_def]
    exact hS_pd.smul (inv_pos.mpr hn_pos)
  have hinv_eq : (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ =
      (n : ℝ) • (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [sgnSBar_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne',
      one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne')]
  have hnn : 0 ≤ eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
    obtain ⟨v, _, hveq⟩ := exists_unit_eq_eigMax hJ (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹
    rw [← hveq]
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      hSBar_pd.inv.posSemidef.re_dotProduct_nonneg v.ofLp
  refine ⟨hnn, ?_⟩
  obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹
  rw [← hveq, hinv_eq]
  have hlin : ((n : ℝ) • (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹).toEuclideanLin v =
      (n : ℝ) • (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin v := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hlin, inner_smul_right]
  have hray : ⟪v, (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin v⟫_ℝ ≤
      eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
    simpa [hv1] using rayleigh_le_eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ v
  have h1 := eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β n ω
  nlinarith

/-- **Refutation of `\eqref{eq:UBmax2}`**: for every measurable instance with `2 ≤ J`, `0 < γ`,
and `0 < β < 1`, `eigMax (S̄_n⁻¹) → +∞` pointwise for all `ω`, and `E[(eigMax S̄_n⁻¹)²]` is
unbounded over `n ≥ 1`. -/
theorem counterexample_UBmax2 {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (hJ : 2 ≤ J) (c : X → Fin J → ℝ) (ε : ℝ) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable (Xseq (k + 1)))
    (hV0_meas : Measurable V₀) :
    (∀ ω, Tendsto (fun n ↦ eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) atTop atTop) ∧
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 ∂μProb ≤ C := by
  have hJpos : 0 < J := by omega
  set Mν := Finset.univ.sup' ⟨⟨0, hJpos⟩, Finset.mem_univ _⟩ ν
  have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJpos⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJpos⟩))
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  let c₀ : ℝ := (1 + γ * Mν / (1 - β))⁻¹
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hpt : ∀ (n : ℕ) (ω : Ω), 1 ≤ n →
      c₀ * (n : ℝ) ^ β ≤ eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ := fun n ω hn ↦ by
    have hq := sgnSBar_inv_vJ_quad_ge hJpos c ε hν hν_sum Xseq V₀ α hγ.le hβ0.le hβ1 hn ω
    rw [dot_mulVec_eq_inner_err] at hq
    have hray : ⟪vJ J, (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin (vJ J)⟫_ℝ ≤
        eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
      simpa [norm_sq_vJ hJpos] using
        rayleigh_le_eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ (vJ J)
    exact hq.trans hray
  have ht_top : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ β) atTop atTop :=
    ((tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀_pos
  refine ⟨fun ω ↦ tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨1, fun n hn ↦ hpt n ω hn⟩) ht_top, ?_⟩
  rintro ⟨C, hC⟩
  let ℱ : Filtration ℕ m0 := ⟨fun _ ↦ m0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hadpS :=
    adapted_sgnS c ε ν (ℱ := ℱ) Xseq V₀ α γ β hc_meas hX_meas hV0_meas.stronglyMeasurable
  have hint_sq : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω ↦ (eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2) μProb := fun n hn ↦ by
    have hm_S : Measurable (fun ω ↦ sgnS c ε ν Xseq V₀ α γ β n ω) := hadpS n
    have hm_SBar : Measurable (fun ω ↦ sgnSBar c ε ν Xseq V₀ α γ β n ω) := by
      simp_rw [sgnSBar_def]
      exact hm_S.const_smul (n : ℝ)⁻¹
    have hm_sq : AEStronglyMeasurable
        (fun ω ↦ (eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2) μProb :=
      ((continuous_eigMax.measurable.comp
        (TauCeti.measurable_matrix_inv.comp hm_SBar)).pow_const 2).aestronglyMeasurable
    refine Integrable.of_bound hm_sq ((n : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨h0, hle⟩ := eigMax_sgnSBar_inv_le_nat hJpos c ε ν Xseq V₀ α hγ.le β hn ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 hle 2
  have hlow_int : ∀ n : ℕ, 1 ≤ n → (c₀ * (n : ℝ) ^ β) ^ 2 ≤
      ∫ ω, (eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 ∂μProb := fun n hn ↦ by
    have hpt_sq : ∀ ω : Ω, (c₀ * (n : ℝ) ^ β) ^ 2 ≤
        (eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 := fun ω ↦
      pow_le_pow_left₀ (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) β))
        (hpt n ω hn) 2
    simpa using integral_mono (integrable_const _) (hint_sq n hn) hpt_sq
  have ht_sq : Tendsto (fun n : ℕ ↦ (c₀ * (n : ℝ) ^ β) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_top
  obtain ⟨n, hgt, hn1⟩ :=
    (ht_sq.eventually (eventually_gt_atTop C) |>.and (eventually_ge_atTop 1)).exists
  linarith [hC n hn1, hlow_int n hn1, hgt]

/-- **Refutation of `\eqref{eq:asrateinvSnSGN}`**: for every instance with `2 ≤ J`, `0 < γ`, and
`0 < β < 1`, `‖S̄_n⁻¹ - G_*⁻‖_F → +∞` pointwise for every `ω`, violating `O(n^(-β))` everywhere
and hence almost surely. -/
theorem counterexample_asrateinvSnSGN {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {J : ℕ} (hJ : 2 ≤ J) (c : X → Fin J → ℝ) (ε : ℝ) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (vStar : EuclideanSpace ℝ (Fin J)) :
    open scoped Matrix.Norms.Frobenius in
    (∀ ω, Tendsto (fun n ↦
      ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖) atTop atTop) ∧
    (∀ ω, ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖ ≤ C / (n : ℝ) ^ β) ∧
    ¬ (∀ᵐ ω ∂μProb, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖ ≤ C / (n : ℝ) ^ β) := by
  open scoped Matrix.Norms.Frobenius in
  have hJpos : 0 < J := by omega
  set Mν := Finset.univ.sup' ⟨⟨0, hJpos⟩, Finset.mem_univ _⟩ ν
  have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJpos⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJpos⟩))
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  let c₀ : ℝ := (1 + γ * Mν / (1 - β))⁻¹
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hGv : (gradCov c ε μ ν vStar).covariancePseudoInverse.mulVec (vJ J).ofLp = 0 :=
    covariancePseudoInverse_mulVec_vJ (gradCov_isHermitian c ε μ ν vStar)
      (gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas vStar)
  have hGlin : (gradCov c ε μ ν vStar).covariancePseudoInverse.toEuclideanLin (vJ J) = 0 :=
    (mulVec_vJ_eq_zero_iff_toEuclideanLin _).mp hGv
  have hpt : ∀ (n : ℕ) (ω : Ω), 1 ≤ n → c₀ * (n : ℝ) ^ β ≤
      ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖ := fun n ω hn ↦ by
    have hq := sgnSBar_inv_vJ_quad_ge hJpos c ε hν hν_sum Xseq V₀ α hγ.le hβ0.le hβ1 hn ω
    rw [dot_mulVec_eq_inner_err] at hq
    have hinner : ⟪vJ J, (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin (vJ J)⟫_ℝ =
        ⟪vJ J, ((sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
          (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin (vJ J)⟫_ℝ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, hGlin, inner_zero_right, sub_zero]
    rw [hinner] at hq
    have hcs : ⟪vJ J, ((sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
          (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin (vJ J)⟫_ℝ ≤
        ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
          (gradCov c ε μ ν vStar).covariancePseudoInverse‖ := by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (vJ J)
        (((sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
          (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin (vJ J)))
      have h2 : ‖((sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
            (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin (vJ J)‖ ≤
          ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
            (gradCov c ε μ ν vStar).covariancePseudoInverse‖ * ‖vJ J‖ :=
        frobenius_norm_toEuclideanLin_le _ _
      rw [norm_vJ hJpos, one_mul] at h1
      rw [norm_vJ hJpos, mul_one] at h2
      linarith
    exact hq.trans hcs
  have ht_top : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ β) atTop atTop :=
    ((tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀_pos
  have hno : ∀ ω : Ω, ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖ ≤ C / (n : ℝ) ^ β := by
    intro ω ⟨C, hC⟩
    have hbound : ∀ n : ℕ, 1 ≤ n → c₀ * (n : ℝ) ^ (2 * β) ≤ C := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hnb_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
      have h1 := (hpt n ω hn).trans (hC n hn)
      have h2 := mul_le_mul_of_nonneg_right h1 hnb_pos.le
      rw [div_mul_cancel₀ _ hnb_pos.ne'] at h2
      have hpow : (n : ℝ) ^ β * (n : ℝ) ^ β = (n : ℝ) ^ (2 * β) := by
        rw [← Real.rpow_add hn_pos, two_mul]
      linarith [show c₀ * (n : ℝ) ^ β * (n : ℝ) ^ β = c₀ * (n : ℝ) ^ (2 * β) by
        rw [mul_assoc, hpow]]
    have ht2 : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ (2 * β)) atTop atTop :=
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hc₀_pos
    obtain ⟨n, hgt, hn1⟩ := ((ht2.eventually (eventually_gt_atTop C)).and
      (eventually_ge_atTop 1)).exists
    linarith [hbound n hn1, hgt]
  refine ⟨fun ω ↦ tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨1, fun n hn ↦ hpt n ω hn⟩) ht_top, hno, ?_⟩
  intro hae
  obtain ⟨ω, hω⟩ := hae.exists
  exact hno ω hω

/-- Joint satisfiability witness on a genuine i.i.d. probability space (`Ω = ℕ → Fin 2`, product
measure `μProb`) showing all standing hypotheses of Theorems `theo:asrates` and
`theo:rates-nonasymp` hold simultaneously while `\eqref{eq:asrateinvSnSGN}` and `\eqref{eq:UBmax2}`
fail. -/
theorem counterexample_asrateinvSnSGN_and_UBmax2_iid :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μProb : Measure Ω) (_ : IsProbabilityMeasure μProb)
      (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (ν : Fin 2 → ℝ) (ε : ℝ)
      (c : Fin 2 → Fin 2 → ℝ) (Xseq : ℕ → Ω → Fin 2)
      (V₀ : Ω → EuclideanSpace ℝ (Fin 2)) (α γ β : ℝ)
      (vStar : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 < ν j) ∧ (∑ j, ν j = 1) ∧ (∀ x j, 0 ≤ c x j) ∧
      (∀ j, Integrable (fun x ↦ c x j) μ) ∧ 0 < ε ∧
      0 ≤ α ∧ α < 1 / 2 ∧ 0 < γ ∧ 0 < β ∧ 4 * β < 1 - 2 * α ∧
      vStar ∈ vJOrth 2 ∧ IsMinOn (HEps c ε μ ν) Set.univ vStar ∧
      0 < orthLambdaMin (gradCov c ε μ ν vStar) ∧
      gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar ∧
      iIndepFun (fun k ω ↦ Xseq (k + 1) ω) μProb ∧
      (∀ k, Measure.map (Xseq (k + 1)) μProb = μ) ∧
      (∀ ω, V₀ ω ∈ vJOrth 2) ∧
      MemLp V₀ 2 μProb ∧
      (∀ ω, Tendsto (fun n ↦ eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) atTop atTop) ∧
      (¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        ∫ ω, (eigMax (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 ∂μProb ≤ C) ∧
      (open scoped Matrix.Norms.Frobenius in
       ¬ (∀ᵐ ω ∂μProb, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        ‖(sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ -
          (gradCov c ε μ ν vStar).covariancePseudoInverse‖ ≤ C / (n : ℝ) ^ β)) := by
  let μ : Measure (Fin 2) := unifTwoPoint
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unifTwoPoint
  let μProb : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ ↦ μ
  have hμProb_prob : IsProbabilityMeasure μProb := inferInstance
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ε : ℝ := 1
  let c : Fin 2 → Fin 2 → ℝ := fun x j ↦ if x = j then 0 else Real.log 2
  let Xseq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  let V₀ : (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let vStar : EuclideanSpace ℝ (Fin 2) := 0
  have hν_pos : ∀ j, 0 < ν j := unifNu_pos
  have hν_sum : ∑ j, ν j = 1 := unifNu_sum
  have hc_nonneg : ∀ x j, 0 ≤ c x j := nonneg_offDiag_log (by norm_num)
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun _ ↦ Integrable.of_finite
  have hpi0 : (gibbsWeight c ε ν 0 vStar).ofLp 0 = 2 / 3 ∧
      (gibbsWeight c ε ν 0 vStar).ofLp 1 = 1 / 3 := by
    have h := gibbsWeight_fin2_zero c ν 0
      (a := (1 / 2 : ℝ)) (b := (1 / 4 : ℝ))
      (by simp [c, ν])
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num)
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hpi1 : (gibbsWeight c ε ν 1 vStar).ofLp 0 = 1 / 3 ∧
      (gibbsWeight c ε ν 1 vStar).ofLp 1 = 2 / 3 := by
    have h := gibbsWeight_fin2_zero c ν 1
      (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ))
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num)
      (by simp [c, ν])
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hgrad : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1
  have hG_eq : gradCov c ε μ ν vStar = (1 / 18 : ℝ) • projJ 2 :=
    (gradCov_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1).trans (by norm_num)
  have hH_eq : hessHEps c ε μ ν vStar = (4 / 9 : ℝ) • projJ 2 :=
    (hessHEps_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1).trans (by norm_num [ε])
  have hGH : gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar := by
    rw [hG_eq, hH_eq, Matrix.le_iff]
    have hdiff : (4 / 9 : ℝ) • projJ 2 - (1 / 18 : ℝ) • projJ 2 = (7 / 18 : ℝ) • projJ 2 := by
      rw [← sub_smul]; norm_num
    rw [hdiff]
    exact (posSemidef_projJ (by norm_num)).smul (by norm_num)
  have hindep : iIndepFun (fun k (ω : ℕ → Fin 2) ↦ ω (k + 1)) μProb := by
    have hfull : iIndepFun (fun k (ω : ℕ → Fin 2) ↦ ω k) μProb :=
      iIndepFun_infinitePi (X := fun _ (x : Fin 2) ↦ x) fun _ ↦ measurable_id
    exact hfull.precomp fun a b h ↦ by omega
  have hlaw : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ ↦ μ) (k + 1)
  have hub := counterexample_UBmax2 (le_refl 2) c ε μProb hν_pos hν_sum Xseq V₀ 0
    one_pos (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
    (fun _ ↦ Measurable.of_discrete) (fun k ↦ measurable_pi_apply (k + 1)) measurable_const
  have has := counterexample_asrateinvSnSGN (le_refl 2) c ε μProb μ hν_pos hν_sum
    (fun j ↦ (hc_int j).aestronglyMeasurable) Xseq V₀ 0 one_pos
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1) vStar
  exact ⟨ℕ → Fin 2, inferInstance, μProb, hμProb_prob, μ, hμ_prob, ν, ε, c, Xseq, V₀,
    0, 1, 1 / 8, vStar, hν_pos, hν_sum, hc_nonneg, hc_int, by norm_num, le_rfl, by norm_num,
    one_pos, by norm_num, by norm_num, (vJOrth 2).zero_mem,
    isMinOn_univ_of_gradHEps_eq_zero c (by norm_num) μ hν_pos hν_sum hc_int hgrad,
    by rw [hG_eq, orthLambdaMin_smul_projJ_two]; norm_num, hGH, hindep, hlaw,
    fun _ ↦ (vJOrth 2).zero_mem, memLp_const (0 : EuclideanSpace ℝ (Fin 2)),
    hub.1, hub.2, has.2.2⟩

end Erratum2

/-! ### 4. Erratum 3: `\eqref{eq:lingrad1}` -/

section Erratum3

/-- Concrete genuine-domain counterexample refuting `\eqref{eq:lingrad1}` (`‖∇ H_ε(v) -
∇² H_ε(v*)(v - v*)‖ ≤ (2√2 / ε) ‖v - v*‖²` on `vJOrth 2`) under all standing assumptions,
including `0 < orthLambdaMin (gradCov c ε μ ν v*)` and `gradCov c ε μ ν v* ≤ hessHEps c ε μ ν v*`.
-/
theorem counterexample_lingrad1 :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (ν : Fin 2 → ℝ) (ε : ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (vStar v : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 < ν j) ∧
      (∑ j, ν j = 1) ∧
      (∀ x j, 0 ≤ c x j) ∧
      (∀ j, Integrable (fun x ↦ c x j) μ) ∧
      0 < ε ∧
      vStar ∈ vJOrth 2 ∧
      gradHEps c ε μ ν vStar = 0 ∧
      IsMinOn (HEps c ε μ ν) Set.univ vStar ∧
      0 < orthLambdaMin (gradCov c ε μ ν vStar) ∧
      gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar ∧
      v ∈ vJOrth 2 ∧
      (2 * Real.sqrt 2 / ε) * ‖v - vStar‖ ^ 2 <
        ‖gradHEps c ε μ ν v - (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)‖ := by
  let μ : Measure (Fin 2) := unifTwoPoint
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unifTwoPoint
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let lam : ℝ := 1 / 200
  let ε : ℝ := lam
  let c₀ : Fin 2 → Fin 2 → ℝ := fun x j ↦ if x = j then 0 else Real.log 2
  let c : Fin 2 → Fin 2 → ℝ := fun x j ↦ lam * c₀ x j
  let vStar : EuclideanSpace ℝ (Fin 2) := 0
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, -5]
  let v : EuclideanSpace ℝ (Fin 2) := lam • w₀
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hν_sum : ∑ j, ν j = 1 := by rw [Fin.sum_univ_two]; norm_num [ν]
  have hc₀_nonneg : ∀ x j, 0 ≤ c₀ x j := fun x j ↦ by
    fin_cases x <;> fin_cases j <;> simp only [c₀] <;> norm_num
    · exact Real.log_nonneg (by norm_num)
    · exact Real.log_nonneg (by norm_num)
  have hc_nonneg : ∀ x j, 0 ≤ c x j :=
    fun x j ↦ mul_nonneg (by norm_num [lam]) (hc₀_nonneg x j)
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun _ ↦ Integrable.of_finite
  have hgibbs_scale : ∀ (x : Fin 2) (u : EuclideanSpace ℝ (Fin 2)),
      gibbsWeight c ε ν x (lam • u) = gibbsWeight c₀ 1 ν x u := fun x u ↦ by
    ext j
    simp only [gibbsWeight_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, c, ε, div_one]
    have hr : ∀ k : Fin 2, (lam * u.ofLp k - lam * c₀ x k) / lam = u.ofLp k - c₀ x k := by
      intro k; dsimp only [lam]; ring
    simp_rw [hr]
  have hpi0_0 : gibbsWeight c ε ν 0 vStar = gibbsWeight c₀ 1 ν 0 0 := by
    simpa [vStar] using hgibbs_scale 0 0
  have hpi1_0 : gibbsWeight c ε ν 1 vStar = gibbsWeight c₀ 1 ν 1 0 := by
    simpa [vStar] using hgibbs_scale 1 0
  have hpi0 : (gibbsWeight c ε ν 0 vStar).ofLp 0 = 2 / 3 ∧
      (gibbsWeight c ε ν 0 vStar).ofLp 1 = 1 / 3 := by
    rw [hpi0_0]
    have h := gibbsWeight_fin2_zero c₀ ν 0
      (a := (1 / 2 : ℝ)) (b := (1 / 4 : ℝ))
      (by simp [c₀, ν])
      (by simp [c₀, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num)
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hpi1 : (gibbsWeight c ε ν 1 vStar).ofLp 0 = 1 / 3 ∧
      (gibbsWeight c ε ν 1 vStar).ofLp 1 = 2 / 3 := by
    rw [hpi1_0]
    have h := gibbsWeight_fin2_zero c₀ ν 1
      (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ))
      (by simp [c₀, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num)
      (by simp [c₀, ν])
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1
  have hmin : IsMinOn (HEps c ε μ ν) Set.univ vStar :=
    isMinOn_univ_of_gradHEps_eq_zero c (by norm_num [ε, lam]) μ hν_pos hν_sum hc_int hgrad0
  have hG_eq : gradCov c ε μ ν vStar = (1 / 18 : ℝ) • projJ 2 :=
    (gradCov_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1).trans (by norm_num)
  have hH_eq : hessHEps c ε μ ν vStar = (800 / 9 : ℝ) • projJ 2 :=
    (hessHEps_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1).trans (by norm_num [ε, lam])
  have hGH : gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar := by
    rw [hG_eq, hH_eq, Matrix.le_iff]
    have hdiff : (800 / 9 : ℝ) • projJ 2 - (1 / 18 : ℝ) • projJ 2 =
        (1599 / 18 : ℝ) • projJ 2 := by
      rw [← sub_smul]; norm_num
    rw [hdiff]
    exact (posSemidef_projJ (by norm_num)).smul (by norm_num)
  have hw₀_orth : w₀ ∈ vJOrth 2 := (mem_vJOrth_iff (by norm_num) w₀).mpr (by
    rw [Fin.sum_univ_two]; simp [w₀])
  have hv_orth : v ∈ vJOrth 2 := (vJOrth 2).smul_mem lam hw₀_orth
  have hgrad_v : ‖gradHEps c ε μ ν v‖ ≤ 2 := by
    have heq : gradHEps c ε μ ν v = gradHEps c₀ 1 μ ν w₀ := by
      rw [gradHEps_def, gradHEps_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [gradhEps_def, gradhEps_def, hgibbs_scale x w₀]
    rw [heq]
    exact norm_gradHEps_le c₀ 1 μ hν_pos hν_sum w₀
  have hHv_eq : (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar) = (4 / 9 : ℝ) • w₀ := by
    have hvsub : v - vStar = v := sub_zero v
    rw [hvsub, hH_eq]
    have hlin : ((800 / 9 : ℝ) • projJ 2).toEuclideanLin v =
        (800 / 9 : ℝ) • (projJ 2).toEuclideanLin v := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin, (projJ_mulVec_eq_self_iff (by norm_num) v).mpr hv_orth]
    dsimp only [v]
    rw [smul_smul]
    norm_num [lam]
  have hHv_norm : 3 < ‖(hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)‖ := by
    rw [hHv_eq]
    have hsq : (3 : ℝ) ^ 2 < ‖(4 / 9 : ℝ) • w₀‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w₀]
      norm_num
    nlinarith [norm_nonneg ((4 / 9 : ℝ) • w₀)]
  have hLHS : 1 < ‖gradHEps c ε μ ν v - (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)‖ := by
    have htri := norm_sub_le (gradHEps c ε μ ν v)
      (gradHEps c ε μ ν v - (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar))
    have hsub : gradHEps c ε μ ν v -
        (gradHEps c ε μ ν v - (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)) =
        (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar) := by abel
    rw [hsub] at htri
    linarith
  have hRHS : (2 * Real.sqrt 2 / ε) * ‖v - vStar‖ ^ 2 < 1 := by
    have hnsq : ‖v - vStar‖ ^ 2 = 1 / 800 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, w₀, lam]
      norm_num
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hnsq]
    dsimp only [ε, lam]
    nlinarith
  refine ⟨μ, hμ_prob, ν, ε, c, vStar, v, hν_pos, hν_sum, hc_nonneg, hc_int,
    by norm_num [ε, lam], (vJOrth 2).zero_mem, hgrad0, hmin, ?_, hGH, hv_orth, hRHS.trans hLHS⟩
  rw [hG_eq, orthLambdaMin_smul_projJ_two]
  norm_num

end Erratum3

/-! ### 5. Erratum 4: `\eqref{eq:rec_inv_Sn2}` in Proposition `prop:rec_inv_Sn` -/

section Erratum4

/-- Concrete genuine-domain counterexample refuting `\eqref{eq:rec_inv_Sn2}` (omitting `P_J · P_J`
around `diag(π_n⁻¹)` and `+ v_J v_Jᵀ` in Proposition `prop:rec_inv_Sn`), showing `ℍ₁⁻ = (9/13) P_J`
whereas `ℍ₀⁻ - ℍ₀⁻ (ℍ₀⁻ + ε diag(π₁⁻¹))⁻¹ ℍ₀⁻ = (2/3) P_J`. -/
theorem counterexample_rec_inv_Sn2 :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (ν : Fin 2 → ℝ) (ε : ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (Xseq : ℕ → Unit → Fin 2) (V : ℕ → Unit → EuclideanSpace ℝ (Fin 2))
      (vStar : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 < ν j) ∧
      (∑ j, ν j = 1) ∧
      (∀ x j, 0 ≤ c x j) ∧
      (∀ j, Integrable (fun x ↦ c x j) μ) ∧
      0 < ε ∧
      vStar ∈ vJOrth 2 ∧
      IsMinOn (HEps c ε μ ν) Set.univ vStar ∧
      0 < orthLambdaMin (gradCov c ε μ ν vStar) ∧
      (let H₀ := (snH c ε ν Xseq V 0 ()).covariancePseudoInverse
       let π₁ := gibbsWeight c ε ν (Xseq 1 ()) (V 0 ())
       let π₁Inv : Fin 2 → ℝ := fun j ↦ (π₁.ofLp j)⁻¹
       (snH c ε ν Xseq V 1 ()).covariancePseudoInverse ≠
         H₀ - H₀ * (H₀ + ε • Matrix.diagonal π₁Inv)⁻¹ * H₀) := by
  let μ : Measure (Fin 2) := unifTwoPoint
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unifTwoPoint
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ε : ℝ := 1
  let c : Fin 2 → Fin 2 → ℝ := fun x j ↦ if x = j then Real.log 2 else 0
  let Xseq : ℕ → Unit → Fin 2 := fun _ _ ↦ 0
  let V : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let vStar : EuclideanSpace ℝ (Fin 2) := 0
  have hν_pos : ∀ j, 0 < ν j := unifNu_pos
  have hν_sum : ∑ j, ν j = 1 := unifNu_sum
  have hc_nonneg : ∀ x j, 0 ≤ c x j := nonneg_diag_log (by norm_num)
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun _ ↦ Integrable.of_finite
  have hpi0 : (gibbsWeight c ε ν 0 vStar).ofLp 0 = 1 / 3 ∧
      (gibbsWeight c ε ν 0 vStar).ofLp 1 = 2 / 3 := by
    have h := gibbsWeight_fin2_zero c ν 0
      (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ))
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num)
      (by simp [c, ν])
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hpi1 : (gibbsWeight c ε ν 1 vStar).ofLp 0 = 2 / 3 ∧
      (gibbsWeight c ε ν 1 vStar).ofLp 1 = 1 / 3 := by
    have h := gibbsWeight_fin2_zero c ν 1
      (a := (1 / 2 : ℝ)) (b := (1 / 4 : ℝ))
      (by simp [c, ν])
      (by simp [c, ν, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num)
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> [simpa using h.1.trans (by norm_num); simpa using h.2.trans (by norm_num)]
  have hgrad : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1
  have hG_eq : gradCov c ε μ ν vStar = (1 / 18 : ℝ) • projJ 2 :=
    (gradCov_unifTwoPoint_symm c ε vStar (by norm_num) hpi0 hpi1).trans (by norm_num)
  have hH₀_eq : snH c ε ν Xseq V 0 () = projJ 2 := by simp [snH_def]
  have hH₀_pinv : (snH c ε ν Xseq V 0 ()).covariancePseudoInverse = projJ 2 := by
    rw [hH₀_eq, covariancePseudoInverse_projJ_two]
  have hhess_eq : hesshEps c ε ν 0 vStar = (4 / 9 : ℝ) • projJ 2 := by
    refine (matrix_eq_smul_projJ_two (a := (2 / 9 : ℝ)) ?_ ?_ ?_ ?_).trans (by norm_num)
    · simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1]
      norm_num [ε]
    · simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi0.2]
      norm_num [ε]
    · simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.1, hpi0.2]
      norm_num [ε]
    · simp only [hesshEps_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, smul_eq_mul, hpi0.2]
      norm_num [ε]
  have hH₁_eq : snH c ε ν Xseq V 1 () = (13 / 9 : ℝ) • projJ 2 := by
    rw [snH_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
    simp only [Nat.sub_self, Xseq, V]
    change projJ 2 + hesshEps c ε ν 0 vStar = (13 / 9 : ℝ) • projJ 2
    rw [hhess_eq]
    nth_rw 1 [← one_smul ℝ (projJ 2)]
    rw [← add_smul]
    norm_num
  have hH₁_pinv : (snH c ε ν Xseq V 1 ()).covariancePseudoInverse = (9 / 13 : ℝ) • projJ 2 := by
    rw [hH₁_eq, covariancePseudoInverse_smul_projJ_two (by norm_num)]
    norm_num
  let π₁ := gibbsWeight c ε ν (Xseq 1 ()) (V 0 ())
  let π₁Inv : Fin 2 → ℝ := fun j ↦ (π₁.ofLp j)⁻¹
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    (snH c ε ν Xseq V 0 ()).covariancePseudoInverse + ε • Matrix.diagonal π₁Inv
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := !![8 / 27, 2 / 27; 2 / 27, 14 / 27]
  have hM_inv : M⁻¹ = Minv := by
    refine Matrix.inv_eq_right_inv ?_
    have hπ₁0 : π₁.ofLp 0 = 1 / 3 := hpi0.1
    have hπ₁1 : π₁.ofLp 1 = 2 / 3 := hpi0.2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, hH₀_pinv, π₁Inv, hπ₁0, hπ₁1, ε, projJ_two_apply,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨μ, hμ_prob, ν, ε, c, Xseq, V, vStar, hν_pos, hν_sum, hc_nonneg, hc_int,
    by norm_num, (vJOrth 2).zero_mem,
    isMinOn_univ_of_gradHEps_eq_zero c (by norm_num) μ hν_pos hν_sum hc_int hgrad,
    by rw [hG_eq, orthLambdaMin_smul_projJ_two]; norm_num, ?_⟩
  dsimp only
  intro heq
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) heq
  change (snH c ε ν Xseq V 1 ()).covariancePseudoInverse 0 0 =
    ((snH c ε ν Xseq V 0 ()).covariancePseudoInverse -
      (snH c ε ν Xseq V 0 ()).covariancePseudoInverse * M⁻¹ *
        (snH c ε ν Xseq V 0 ()).covariancePseudoInverse) 0 0 at h00
  rw [hH₁_pinv, hH₀_pinv, hM_inv] at h00
  simp [Minv, Matrix.mul_apply, Fin.sum_univ_two, projJ_two_apply] at h00
  norm_num at h00

end Erratum4

/-! ### 6. Erratum 5: `\eqref{eq:DecRn}` and `\eqref{eq:boundlambda_SnSGN_min}` -/

section Erratum5

/-- Concrete counterexample refuting `\eqref{eq:DecRn}` (`R_{pJ} = (∑_{m=1}^p m^{-β}) γ diag(ν)`),
since coordinate `J - 1` receives `(m + 1)^{-β}` rather than `m^{-β}`. -/
theorem counterexample_DecRn :
    let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ j, 0 < ν j) ∧
    (∑ j, ν j = 1) ∧
    sgnRegMatrix 2 ν 1 (1 / 4 : ℝ) (1 * 2) ≠
      (∑ m ∈ Finset.Icc (1 : ℕ) 1, (m : ℝ) ^ (-(1 / 4 : ℝ))) •
        (1 : ℝ) • Matrix.diagonal ν := by
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hν_sum : ∑ j, ν j = 1 := by rw [Fin.sum_univ_two]; norm_num [ν]
  refine ⟨hν_pos, hν_sum, ?_⟩
  intro heq
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) heq
  rw [sgnRegMatrix_mul_J (by norm_num) (fun j ↦ (hν_pos j).le) 1 (1 / 4 : ℝ) 1] at h11
  simp only [Matrix.diagonal_apply, ↓reduceIte, show ¬ ((1 : Fin 2) : ℕ) < 2 - 1 by norm_num,
    Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, one_mul,
    Matrix.smul_apply, smul_eq_mul, ν, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h11
  have hlt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    refine inv_lt_one_of_one_lt₀ ?_
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- Concrete counterexample refuting the first inequality of `\eqref{eq:boundlambda_SnSGN_min}`
(where `+ 1` inside `(n / J + 1)^(1 - β)` was omitted). -/
theorem counterexample_boundlambda_SnSGN_min {X Ω : Type*}
    (c : X → Fin 2 → ℝ) (ε : ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin 2)) (α : ℝ) (ω : Ω) :
    let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let γ : ℝ := 1000
    let β : ℝ := 2 / 5
    let Mν : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ ν
    (∀ j, 0 < ν j) ∧
    (∑ j, ν j = 1) ∧
    0 < γ ∧
    0 < β ∧
    β < 1 / 2 ∧
    eigMin (sgnS c ε ν Xseq V₀ α γ β 4 ω)⁻¹ <
      (1 - β + 4 * (1 - β) * 4 + γ * Mν * ((4 : ℝ) / 2) ^ (1 - β))⁻¹ := by
  dsimp only
  let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let γ : ℝ := 1000
  let β : ℝ := 2 / 5
  let Mν : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ ν
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ by fin_cases j <;> norm_num [ν]
  have hν_sum : ∑ j, ν j = 1 := by rw [Fin.sum_univ_two]; norm_num [ν]
  have hMν : Mν = 1 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (Finset.le_sup' ν (Finset.mem_univ 0))
    fin_cases j <;> norm_num [ν]
  refine ⟨hν_pos, hν_sum, by norm_num [γ], by norm_num [β], by norm_num [β], ?_⟩
  have hS_pd : (sgnS c ε ν Xseq V₀ α γ β 4 ω).PosDef :=
    sgnS_posDef c ε Xseq V₀ α (by norm_num [γ]) β 4 ω
  rw [eigMin_pos_inv_eigMax' (by norm_num) hS_pd]
  have hR_00 : sgnRegMatrix 2 ν γ β 4 0 0 =
      500 * (1 + (2 : ℝ) ^ (-(2 / 5 : ℝ))) := by
    change sgnRegMatrix 2 ν γ β (2 * 2) 0 0 = 500 * (1 + (2 : ℝ) ^ (-(2 / 5 : ℝ)))
    rw [sgnRegMatrix_mul_J (by norm_num) (fun j ↦ (hν_pos j).le) γ β 2]
    simp only [Matrix.diagonal_apply, ↓reduceIte, show ((0 : Fin 2) : ℕ) < 2 - 1 by norm_num,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      Nat.cast_one, Nat.cast_ofNat, Real.one_rpow, ν, Matrix.cons_val_zero, γ, β]
    norm_num
  have hsum_nn : 0 ≤ (∑ k ∈ Finset.Icc 1 4,
      Matrix.vecMulVec (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp) 0 0 := by
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ by
      simp only [Matrix.vecMulVec_apply]
      exact mul_self_nonneg _
  have hS_00 : 1 + 500 * (1 + (2 : ℝ) ^ (-(2 / 5 : ℝ))) ≤
      (sgnS c ε ν Xseq V₀ α γ β 4 ω) 0 0 := by
    rw [sgnS_eq_one_add_sum, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_eq, hR_00]
    linarith
  have heig_ge : (sgnS c ε ν Xseq V₀ α γ β 4 ω) 0 0 ≤
      eigMax (sgnS c ε ν Xseq V₀ α γ β 4 ω) := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀1 : ‖e₀‖ = 1 := by simp [e₀]
    have hq : ⟪e₀, (sgnS c ε ν Xseq V₀ α γ β 4 ω).toEuclideanLin e₀⟫_ℝ =
        (sgnS c ε ν Xseq V₀ α γ β 4 ω) 0 0 := by
      simp [e₀, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simpa [hq, he₀1] using rayleigh_le_eigMax (sgnS c ε ν Xseq V₀ α γ β 4 ω) e₀
  have hrpow_lo : (3 / 4 : ℝ) < (2 : ℝ) ^ (-(2 / 5 : ℝ)) := by
    have h5 : (3 / 4 : ℝ) ^ (5 : ℕ) < ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 / 5 : ℝ))) 5,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg (by norm_num) _) h5
  have hrpow_hi : (2 : ℝ) ^ (1 - (2 / 5 : ℝ)) < (8 / 5 : ℝ) := by
    have h5 : ((2 : ℝ) ^ (1 - (2 / 5 : ℝ))) ^ (5 : ℕ) < (8 / 5 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - (2 / 5 : ℝ))) 5,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h5
  have hmax_gt : (876 : ℝ) < eigMax (sgnS c ε ν Xseq V₀ α γ β 4 ω) := by linarith
  have hclaim_lt : 1 - β + 4 * (1 - β) * 4 + γ * Mν * ((4 : ℝ) / 2) ^ (1 - β) < 811 := by
    rw [hMν]
    dsimp only [γ, β]
    rw [show (4 : ℝ) / 2 = 2 by norm_num]
    linarith
  have hden_pos : 0 < 1 - β + 4 * (1 - β) * 4 + γ * Mν * ((4 : ℝ) / 2) ^ (1 - β) := by
    rw [hMν]; dsimp only [γ, β]
    have hpow_pos : 0 < ((4 : ℝ) / 2) ^ (1 - (2 / 5 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  calc (eigMax (sgnS c ε ν Xseq V₀ α γ β 4 ω))⁻¹
      < (876 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hmax_gt
    _ < (811 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) (by norm_num)
    _ < (1 - β + 4 * (1 - β) * 4 + γ * Mν * ((4 : ℝ) / 2) ^ (1 - β))⁻¹ :=
        inv_strictAnti₀ hden_pos hclaim_lt

end Erratum5

end Papers.arxiv_2107_05291
