module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2106_02589.LeastSquaresHighDimLemma2
public import Papers.arxiv_2106_02589.Defs
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Parameter-Dependence Counterexample and Lemma 3 (`arXiv:2106.02589`)

Formalizes the parameter-dependence counterexample for Lemma 2 together with Lemma 3
(`main.tex:493--509`) of Section 2.2 / Appendix A.2 of `arXiv:2106.02589`:

* `Papers.arxiv_2106_02589.lemma2_const_depends_on_parameters`: proves that the constant
  `C_const` in Lemma 2 (`baiSilverstein_quadraticForm_tail_le`) must depend on `(M_A, σ, C)`,
  not solely on `(η, ε)`.
* `Papers.arxiv_2106_02589.householderUnitRow`,
  `Papers.arxiv_2106_02589.wishartMinEigenvalue_shifted_gaussian_tail_le`,
  `Papers.arxiv_2106_02589.tendsto_prob_minEigenvalue_cluster_ge`,
  `Papers.arxiv_2106_02589.tendsto_prob_minEigenvalue_clusters_and_merged_ge` (Lemma 3):
  explicit Householder orthogonal reflection removing the cluster mean shift `1 μ^T`, yielding an
  exponential lower-tail bound `(1/2)^(m - p) → 0` for the smallest eigenvalue of both cluster
  Gram matrices `m_t⁻¹ X_t^T X_t` and the merged Gram matrix `n⁻¹ X^T X`.

## Source correspondence

* `main.tex` (lines 479--509):
  - Lemma 2 (lines 479--489)
  - Lemma 3 (lines 493--509)

## Formalization Notes

* Line 488 states that `C_{η,ε}` depends only on `η, ε`;
  `lemma2_const_depends_on_parameters` shows dependence on `M_A, σ, C` is necessary.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2106_02589

/-! ### Section 1: Parameter-Dependence Counterexample for Lemma 2 -/

section Lemma2Counterexample

private noncomputable def radMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

private lemma isProbabilityMeasure_radMeasure : IsProbabilityMeasure radMeasure := by
  constructor
  simp [radMeasure, ENNReal.inv_two_add_inv_two]

private lemma integrable_radMeasure (f : ℝ → ℝ) : Integrable f radMeasure :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_radMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂radMeasure = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [radMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private noncomputable def threePointMeasure (δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - δ) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (δ / 2) • Measure.dirac ((Real.sqrt δ)⁻¹) +
    ENNReal.ofReal (δ / 2) • Measure.dirac (-(Real.sqrt δ)⁻¹)

private lemma isProbabilityMeasure_threePointMeasure {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsProbabilityMeasure (threePointMeasure δ) := by
  constructor
  simp only [threePointMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have heq : (1 - δ) + δ / 2 + δ / 2 = 1 := by ring
  rw [heq, ENNReal.ofReal_one]

private lemma integrable_threePointMeasure (δ : ℝ) (f : ℝ → ℝ) :
    Integrable f (threePointMeasure δ) :=
  (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_threePointMeasure {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(threePointMeasure δ) =
      (1 - δ) * f 0 + (δ / 2) * f ((Real.sqrt δ)⁻¹) + (δ / 2) * f (-(Real.sqrt δ)⁻¹) := by
  have hi1 : Integrable f (ENNReal.ofReal (1 - δ) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal (δ / 2) • Measure.dirac ((Real.sqrt δ)⁻¹)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable f (ENNReal.ofReal (δ / 2) • Measure.dirac (-(Real.sqrt δ)⁻¹)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [threePointMeasure, integral_add_measure (hi1.add_measure hi2) hi3,
    integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]

private lemma l2_opNorm_swap01_le {p : ℕ} (hp : 2 ≤ p) :
    ‖Matrix.of (fun i j : Fin p ↦
        if i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 then (1 : ℝ) else 0)‖ ≤ 1 := by
  let S : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j : Fin p ↦
    if i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 then 1 else 0
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e0 : Fin p := ⟨0, by omega⟩
    let e1 : Fin p := ⟨1, by omega⟩
    have he01 : e0 ≠ e1 := by simp [Fin.ext_iff, e0, e1]
    have hrow : ∀ i : Fin p,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) S x).ofLp i‖ ^ 2 =
          if i = e0 then x.ofLp e1 ^ 2 else if i = e1 then x.ofLp e0 ^ 2 else 0 := fun i ↦ by
      have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) S x).ofLp i = ∑ j : Fin p, S i j * x.ofLp j := rfl
      rw [hi, Real.norm_eq_abs, sq_abs]
      by_cases hi0 : i = e0
      · subst hi0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          Finset.sum_eq_single e1 (fun j _ hj ↦ by
            have hj1 : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
            simp [S, e0, hj1]) (by simp)]
        simp [S, e0, e1]
      · by_cases hi1 : i = e1
        · subst hi1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            Finset.sum_eq_single e0 (fun j _ hj ↦ by
              have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
              simp [S, e1, hj0]) (by simp)]
          simp [S, e0, e1]
        · have hi0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hi1v : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
          simp [S, hi0v, hi1v]
    have hsum_lhs : ∑ i : Fin p, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) S x).ofLp i‖ ^ 2 =
        x.ofLp e1 ^ 2 + x.ofLp e0 ^ 2 := by
      simp_rw [hrow]
      rw [Finset.sum_eq_add e0 e1 he01 (fun j _ hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj.2])
        (by simp) (by simp),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h he01.symm,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsub : ({e0, e1} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
    have hle_univ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ sq_nonneg (x.ofLp j))
    rw [Finset.sum_pair he01] at hle_univ
    simp_rw [Real.norm_eq_abs, sq_abs] at hsum_lhs hle_univ ⊢
    linarith
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) S x), norm_nonneg x]

private lemma l2_opNorm_e0e0_le {p : ℕ} (hp : 0 < p) :
    ‖Matrix.of (fun i j : Fin p ↦ if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0)‖ ≤ 1 := by
  let E : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j : Fin p ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) E x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e0 : Fin p := ⟨0, hp⟩
    have hrow : ∀ i : Fin p,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) E x).ofLp i‖ ^ 2 =
          if i = e0 then x.ofLp e0 ^ 2 else 0 := fun i ↦ by
      have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) E x).ofLp i = ∑ j : Fin p, E i j * x.ofLp j := rfl
      rw [hi, Real.norm_eq_abs, sq_abs]
      by_cases hi0 : i = e0
      · subst hi0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          Finset.sum_eq_single e0 (fun j _ hj ↦ by
            have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
            simp [E, e0, hj0]) (by simp)]
        simp [E, e0]
      · have hi0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
        simp [E, hi0v]
    have hsum_lhs : ∑ i : Fin p, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) E x).ofLp i‖ ^ 2 =
        x.ofLp e0 ^ 2 := by
      simp_rw [hrow]
      rw [Finset.sum_eq_single e0 (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
        (by simp)]
      simp
    rw [hsum_lhs]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ e0)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) E x), norm_nonneg x]

private lemma mul_rpow_neg_five_fourths_lt_one {C_const : ℝ} (hCpos : 0 < C_const)
    {p : ℕ} (hp : C_const ^ (4 / 5 : ℝ) < (p : ℝ)) :
    C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) < 1 := by
  have hpR : (0 : ℝ) < p := lt_trans (Real.rpow_pos_of_pos hCpos _) hp
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hCpos.le _) hp (by norm_num : (0 : ℝ) < 5 / 4)
  rw [← Real.rpow_mul hCpos.le, show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at hpow
  rw [show (-1 - (1 : ℝ) / 4 : ℝ) = -(5 / 4) by norm_num, Real.rpow_neg hpR.le,
    ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hpR _)]
  exact hpow

private lemma integral_eval_pi {p : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (i : Fin p)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω : Fin p → ℝ, g (ω i) ∂(Measure.pi fun _ ↦ ν) = ∫ x, g x ∂ν := by
  have hev := (measurePreserving_eval (fun _ : Fin p ↦ ν) i).map_eq
  calc ∫ ω : Fin p → ℝ, g (ω i) ∂(Measure.pi fun _ ↦ ν)
      = ∫ x, g x ∂((Measure.pi fun _ ↦ ν).map (Function.eval i)) :=
        (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ x, g x ∂ν := by rw [hev]

private lemma rademacher_counterexample_prob {p : ℕ} (hp : 2 ≤ p) (s : ℝ) :
    let P : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ radMeasure
    let zStar : Fin p → (Fin p → ℝ) → ℝ := fun i ω ↦ (s / Real.sqrt p) * ω i
    let S : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun i j : Fin p ↦ if i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 then 1 else 0
    (∀ i, AEMeasurable (zStar i) P) ∧ iIndepFun zStar P ∧
      (∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ))) P) ∧
      (∀ i, ∫ ω, zStar i ω ∂P = 0) ∧
      (∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = s ^ 2) ∧
      (∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ)) ∂P ≤ |s| ^ (4 + (1 : ℝ)) + 1) ∧
      (∀ c : ℝ, 2 * c * s ^ 2 / p > 1 →
        P.real {ω | (1 : ℝ) < |(fun i ↦ zStar i ω) ⬝ᵥ ((c • S) *ᵥ fun i ↦ zStar i ω) -
            (s ^ 2 / p) * (c • S).trace|} = 1) := by
  intro P zStar S
  let : IsProbabilityMeasure radMeasure := isProbabilityMeasure_radMeasure
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hmeas : ∀ i, AEMeasurable (zStar i) P := fun i ↦
    (measurable_const_mul _ |>.comp (measurable_pi_apply i)).aemeasurable
  have hindep : iIndepFun zStar P :=
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ x ↦ (s / Real.sqrt p) * x) fun _ ↦ measurable_const_mul _
  have heval : ∀ i, MeasurePreserving (Function.eval i) P radMeasure :=
    fun i ↦ measurePreserving_eval (fun _ : Fin p ↦ radMeasure) i
  have hscale : ∀ i ω, Real.sqrt p * zStar i ω = s * ω i := fun i ω ↦ by
    dsimp only [zStar]; rw [← mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp0).ne']
  have hint : ∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ))) P := fun i ↦ by
    simp_rw [hscale]
    exact (heval i).integrable_comp_of_integrable
      (integrable_radMeasure fun x ↦ |s * x| ^ (4 + (1 : ℝ)))
  have hmean : ∀ i, ∫ ω, zStar i ω ∂P = 0 := fun i ↦ by
    change ∫ ω, (s / Real.sqrt p) * ω i ∂(Measure.pi fun _ ↦ radMeasure) = 0
    rw [integral_eval_pi i (g := fun x : ℝ ↦ (s / Real.sqrt p) * x) (by fun_prop),
      integral_radMeasure]
    norm_num
  have hvar : ∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = s ^ 2 := fun i ↦ by
    simp_rw [hscale]
    change ∫ ω, (s * ω i) ^ 2 ∂(Measure.pi fun _ ↦ radMeasure) = s ^ 2
    rw [integral_eval_pi i (g := fun x : ℝ ↦ (s * x) ^ 2) (by fun_prop), integral_radMeasure]
    norm_num; ring
  have hmom : ∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ)) ∂P ≤ |s| ^ (4 + (1 : ℝ)) + 1 :=
      fun i ↦ by
    simp_rw [hscale]
    change ∫ ω, |s * ω i| ^ (4 + (1 : ℝ)) ∂(Measure.pi fun _ ↦ radMeasure) ≤ _
    rw [integral_eval_pi i (g := fun x : ℝ ↦ |s * x| ^ (4 + (1 : ℝ))) (by fun_prop),
      integral_radMeasure]
    simp only [abs_mul, abs_one, abs_neg, mul_one]; norm_num; linarith
  refine ⟨hmeas, hindep, hint, hmean, hvar, hmom, fun c hgt ↦ ?_⟩
  have hae_sq : ∀ᵐ ω ∂P, ∀ i : Fin p, ω i = 1 ∨ ω i = -1 := ae_all_iff.mpr fun i ↦ by
    have hrad : ∀ᵐ x ∂radMeasure, x = 1 ∨ x = -1 := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ (x = 1 ∨ x = -1)} ⊆ ({1, -1} : Set ℝ)ᶜ := fun x hx ↦ by simpa using hx
      refine measure_mono_null hsub ?_
      simp [radMeasure]
    exact (heval i).quasiMeasurePreserving.ae hrad
  have hsub : {ω | ∀ i : Fin p, ω i = 1 ∨ ω i = -1} ⊆
      {ω | (1 : ℝ) < |(fun i ↦ zStar i ω) ⬝ᵥ ((c • S) *ᵥ fun i ↦ zStar i ω) -
        (s ^ 2 / p) * (c • S).trace|} := fun ω hω ↦ by
    let e0 : Fin p := ⟨0, by omega⟩
    let e1 : Fin p := ⟨1, by omega⟩
    have he01 : e0 ≠ e1 := by simp [Fin.ext_iff, e0, e1]
    have htr : (c • S).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, S,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hnot : ¬(i.val = 0 ∧ i.val = 1 ∨ i.val = 1 ∧ i.val = 0) := by omega
        simp [hnot]
    have hquad : (fun i ↦ zStar i ω) ⬝ᵥ ((c • S) *ᵥ fun i ↦ zStar i ω) =
        2 * c * (s ^ 2 / p) * (ω e0 * ω e1) := by
      have hS_mul : ∀ i : Fin p, ((c • S) *ᵥ fun j ↦ zStar j ω) i =
          if i = e0 then c * zStar e1 ω else if i = e1 then c * zStar e0 ω else 0 := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        by_cases hi0 : i = e0
        · subst hi0
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            Finset.sum_eq_single e1 (fun j _ hj ↦ by
              have hj1 : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
              simp [S, e0, hj1]) (by simp)]
          simp [S, e0, e1]
        · by_cases hi1 : i = e1
          · subst hi1
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              Finset.sum_eq_single e0 (fun j _ hj ↦ by
                have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
                simp [S, e1, hj0]) (by simp)]
            simp [S, e0, e1]
          · have hi0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have hi1v : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
              ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
            simp [S, hi0v, hi1v]
      simp only [dotProduct, hS_mul]
      rw [Finset.sum_eq_add e0 e1 he01 (fun j _ hne ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne.2, mul_zero])
        (by simp) (by simp),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h he01.symm,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [zStar]
      have hsq : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt hp0.le
      field_simp [(Real.sqrt_pos.mpr hp0).ne']; rw [hsq]; ring
    have hprod1 : |ω e0 * ω e1| = 1 := by
      rw [abs_mul]
      rcases hω e0 with h | h <;> rcases hω e1 with k | k <;> simp [h, k]
    rw [Set.mem_ofPred_eq, htr, mul_zero, sub_zero, hquad, abs_mul, hprod1, mul_one,
      show 2 * c * (s ^ 2 / p) = 2 * c * s ^ 2 / p by ring]
    exact lt_of_lt_of_le hgt (le_abs_self _)
  have hprob1 : P.real {ω | ∀ i : Fin p, ω i = 1 ∨ ω i = -1} = 1 := by
    have hm_set : MeasurableSet {ω : Fin p → ℝ | ∀ i : Fin p, ω i = 1 ∨ ω i = -1} := by
      rw [show {ω : Fin p → ℝ | ∀ i : Fin p, ω i = 1 ∨ ω i = -1} =
          Set.univ.pi fun _ ↦ ({1, -1} : Set ℝ) by ext ω; simp]
      exact MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton _).insert _
    have hsum := measure_add_measure_compl hm_set (μ := P)
    have h0 : P {ω : Fin p → ℝ | ∀ i : Fin p, ω i = 1 ∨ ω i = -1}ᶜ = 0 := ae_iff.mp hae_sq
    rw [h0, add_zero, measure_univ] at hsum
    simp [Measure.real, hsum]
  exact le_antisymm measureReal_le_one
    (hprob1.symm.le.trans (measureReal_mono hsub (measure_ne_top P _)))

/-- **Necessity of parameter dependence in Lemma 2**: the constant `C_const` cannot depend solely
on `(η, ε)`; it must depend on `M_A`, `σ`, and `C`. -/
theorem lemma2_const_depends_on_parameters :
    (¬ ∃ C_const : ℝ, 0 < C_const ∧ ∀ {M_A : ℝ}, 0 ≤ M_A →
      ∀ {p : ℕ}, 0 < p → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {zStar : Fin p → Ω → ℝ} {A : Ω → Matrix (Fin p) (Fin p) ℝ},
        (∀ i, AEMeasurable (zStar i) P) → iIndepFun zStar P →
        (∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ))) P) →
        (∀ i, ∫ ω, zStar i ω ∂P = 0) →
        (∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = (1 : ℝ) ^ 2) →
        (∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ)) ∂P ≤ 2) →
        AEMeasurable A P → IndepFun (fun ω i ↦ zStar i ω) A P →
        (∀ᵐ ω ∂P, (A ω).IsSymm) → (∀ᵐ ω ∂P, ‖A ω‖ ≤ M_A) →
        P.real {ω | (1 : ℝ) < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
            ((1 : ℝ) ^ 2 / p) * (A ω).trace|} ≤ C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4)) ∧
    (¬ ∃ C_const : ℝ, 0 < C_const ∧ ∀ (σ : ℝ),
      ∀ {p : ℕ}, 0 < p → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {zStar : Fin p → Ω → ℝ} {A : Ω → Matrix (Fin p) (Fin p) ℝ},
        (∀ i, AEMeasurable (zStar i) P) → iIndepFun zStar P →
        (∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ))) P) →
        (∀ i, ∫ ω, zStar i ω ∂P = 0) →
        (∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = σ ^ 2) →
        (∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ)) ∂P ≤ |σ| ^ (4 + (1 : ℝ)) + 1) →
        AEMeasurable A P → IndepFun (fun ω i ↦ zStar i ω) A P →
        (∀ᵐ ω ∂P, (A ω).IsSymm) → (∀ᵐ ω ∂P, ‖A ω‖ ≤ 1) →
        P.real {ω | (1 : ℝ) < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
            (σ ^ 2 / p) * (A ω).trace|} ≤ C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4)) ∧
    (¬ ∃ C_const : ℝ, 0 < C_const ∧ ∀ {C : ℝ}, 0 < C →
      ∀ {p : ℕ}, 0 < p → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {zStar : Fin p → Ω → ℝ} {A : Ω → Matrix (Fin p) (Fin p) ℝ},
        (∀ i, AEMeasurable (zStar i) P) → iIndepFun zStar P →
        (∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ))) P) →
        (∀ i, ∫ ω, zStar i ω ∂P = 0) →
        (∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = (1 : ℝ) ^ 2) →
        (∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ)) ∂P ≤ C) →
        AEMeasurable A P → IndepFun (fun ω i ↦ zStar i ω) A P →
        (∀ᵐ ω ∂P, (A ω).IsSymm) → (∀ᵐ ω ∂P, ‖A ω‖ ≤ 1) →
        P.real {ω | (1 : ℝ) < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
            ((1 : ℝ) ^ 2 / p) * (A ω).trace|} ≤ C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4)) := by
  let : IsProbabilityMeasure radMeasure := isProbabilityMeasure_radMeasure
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨C_const, hCpos, hbound⟩
    set p : ℕ := Nat.ceil (C_const ^ (4 / 5 : ℝ)) + 2
    have hp2 : 2 ≤ p := by omega
    have hp0 : 0 < p := by omega
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
    let S : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun i j : Fin p ↦ if i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 then 1 else 0
    let A : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun _ ↦ (p : ℝ) • S
    obtain ⟨hm, hi, hint, hmean, hvar, hmom, hprob⟩ := rademacher_counterexample_prob hp2 1
    have hmom2 : ∀ i, ∫ ω, |Real.sqrt p * ((1 / Real.sqrt p) * ω i)| ^ (4 + (1 : ℝ))
        ∂(Measure.pi fun _ : Fin p ↦ radMeasure) ≤ 2 := fun i ↦ by
      simpa using (hmom i).trans (by norm_num)
    have hS_sym : S.IsSymm := by ext i j; simp [S, or_comm, and_comm]
    have hA_norm : ∀ ω, ‖A ω‖ ≤ (p : ℝ) := fun ω ↦ by
      calc ‖A ω‖ ≤ ‖(p : ℝ)‖ * ‖S‖ := Matrix.l2OpNormedAlgebraReal.norm_smul_le (p : ℝ) S
        _ ≤ (p : ℝ) * 1 := by
            rw [Real.norm_of_nonneg hpR.le]
            exact mul_le_mul_of_nonneg_left (l2_opNorm_swap01_le hp2) hpR.le
        _ = (p : ℝ) := mul_one _
    have h1 := hbound (M_A := p) hpR.le hp0 hm hi hint hmean hvar hmom2 aemeasurable_const
      (indepFun_const_right _ _) (ae_of_all _ fun _ ↦ hS_sym.smul _) (ae_of_all _ hA_norm)
    have hp_eq := hprob (p : ℝ) (by field_simp [hpR.ne']; norm_num)
    have hceil : C_const ^ (4 / 5 : ℝ) < (p : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (C_const ^ (4 / 5 : ℝ)) < p))
    have hlt := mul_rpow_neg_five_fourths_lt_one hCpos hceil
    linarith
  · rintro ⟨C_const, hCpos, hbound⟩
    set p : ℕ := Nat.ceil (C_const ^ (4 / 5 : ℝ)) + 2
    have hp2 : 2 ≤ p := by omega
    have hp0 : 0 < p := by omega
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
    let S : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun i j : Fin p ↦ if i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0 then 1 else 0
    let A : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun _ ↦ S
    obtain ⟨hm, hi, hint, hmean, hvar, hmom, hprob⟩ :=
      rademacher_counterexample_prob hp2 (Real.sqrt p)
    have hS_sym : S.IsSymm := by ext i j; simp [S, or_comm, and_comm]
    have h1 := hbound (Real.sqrt p) hp0 hm hi hint hmean hvar hmom aemeasurable_const
      (indepFun_const_right _ _) (ae_of_all _ fun _ ↦ hS_sym)
      (ae_of_all _ fun _ ↦ l2_opNorm_swap01_le hp2)
    have hp_eq := hprob 1 (by rw [Real.sq_sqrt hpR.le]; field_simp [hpR.ne']; norm_num)
    have hceil : C_const ^ (4 / 5 : ℝ) < (p : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (C_const ^ (4 / 5 : ℝ)) < p))
    have hlt := mul_rpow_neg_five_fourths_lt_one hCpos hceil
    have h1' : (1 : ℝ) ≤ C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) := by
      simp only [one_smul] at hp_eq
      calc (1 : ℝ)
          = (Measure.pi fun _ : Fin p ↦ radMeasure).real {ω | (1 : ℝ) <
              |(fun i ↦ (Real.sqrt p / Real.sqrt p) * ω i) ⬝ᵥ
                (S *ᵥ fun i ↦ (Real.sqrt p / Real.sqrt p) * ω i) -
              ((Real.sqrt p) ^ 2 / p) * S.trace|} := hp_eq.symm
        _ ≤ C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) := by simpa only [one_div] using h1
    linarith
  · rintro ⟨C_const, hCpos, hbound⟩
    set p : ℕ := Nat.ceil ((8 * C_const) ^ 4) + 2
    have hp2 : 2 ≤ p := by omega
    have hp0 : 0 < p := by omega
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
    have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    let δ : ℝ := 1 / (2 * (p : ℝ) + 2)
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by linarith)]; linarith
    let ν := threePointMeasure δ
    let : IsProbabilityMeasure ν := isProbabilityMeasure_threePointMeasure hδ0.le hδ1
    let P : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ ν
    let zStar : Fin p → (Fin p → ℝ) → ℝ := fun i ω ↦ (Real.sqrt p)⁻¹ * ω i
    let E : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun i j : Fin p ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
    have hmeas : ∀ i, AEMeasurable (zStar i) P := fun i ↦
      ((measurable_const_mul _).comp (measurable_pi_apply i)).aemeasurable
    have hindep : iIndepFun zStar P :=
      (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp (fun _ x ↦ (Real.sqrt p)⁻¹ * x)
        fun _ ↦ measurable_const_mul _
    have heval : ∀ i, MeasurePreserving (Function.eval i) P ν :=
      fun i ↦ measurePreserving_eval (fun _ : Fin p ↦ ν) i
    have hscale : ∀ i ω, Real.sqrt p * zStar i ω = ω i := fun i ω ↦ by
      dsimp only [zStar]; rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpR).ne', one_mul]
    have hint : ∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ))) P := fun i ↦ by
      simp_rw [hscale]
      exact (heval i).integrable_comp_of_integrable
        (integrable_threePointMeasure δ fun x ↦ |x| ^ (4 + (1 : ℝ)))
    have hmean : ∀ i, ∫ ω, zStar i ω ∂P = 0 := fun i ↦ by
      change ∫ ω, (Real.sqrt p)⁻¹ * ω i ∂(Measure.pi fun _ ↦ ν) = 0
      rw [integral_eval_pi i (by fun_prop), integral_threePointMeasure hδ0.le hδ1]
      ring
    have hvar : ∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = (1 : ℝ) ^ 2 := fun i ↦ by
      simp_rw [hscale]
      change ∫ ω, ω i ^ 2 ∂(Measure.pi fun _ ↦ ν) = (1 : ℝ) ^ 2
      rw [integral_eval_pi i (g := fun x : ℝ ↦ x ^ 2) (by fun_prop),
        integral_threePointMeasure hδ0.le hδ1]
      have hsq : ((Real.sqrt δ)⁻¹) ^ 2 = δ⁻¹ := by rw [inv_pow, Real.sq_sqrt hδ0.le]
      rw [zero_pow two_ne_zero, mul_zero, zero_add, neg_sq, hsq]
      field_simp [hδ0.ne']; norm_num
    set C0 : ℝ := δ * ((Real.sqrt δ)⁻¹) ^ (4 + (1 : ℝ)) + 1
    have hC0 : 0 < C0 := by positivity
    have hmom : ∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + (1 : ℝ)) ∂P ≤ C0 := fun i ↦ by
      simp_rw [hscale]
      change ∫ ω, |ω i| ^ (4 + (1 : ℝ)) ∂(Measure.pi fun _ ↦ ν) ≤ C0
      rw [integral_eval_pi i (g := fun x : ℝ ↦ |x| ^ (4 + (1 : ℝ))) (by fun_prop),
        integral_threePointMeasure hδ0.le hδ1]
      have h0 : |(0 : ℝ)| ^ (4 + (1 : ℝ)) = 0 := by
        rw [abs_zero]; exact Real.zero_rpow (by norm_num)
      rw [h0, mul_zero, zero_add, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      dsimp only [C0]; linarith
    have hE_sym : E.IsSymm := by ext i j; simp [E, and_comm]
    have h1 := hbound hC0 hp0 hmeas hindep hint hmean hvar hmom aemeasurable_const
      (indepFun_const_right _ _) (ae_of_all _ fun _ ↦ hE_sym)
      (ae_of_all _ fun _ ↦ l2_opNorm_e0e0_le hp0)
    let e0 : Fin p := ⟨0, hp0⟩
    have hsub : {ω : Fin p → ℝ | ω e0 = (Real.sqrt δ)⁻¹} ⊆
        {ω | (1 : ℝ) < |(fun i ↦ zStar i ω) ⬝ᵥ (E *ᵥ fun i ↦ zStar i ω) -
          ((1 : ℝ) ^ 2 / p) * E.trace|} := fun ω hω ↦ by
      have htr : E.trace = 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, E, Matrix.of_apply]
        rw [Finset.sum_eq_single e0 (fun j _ hj ↦ by
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj0) (by simp)]
        simp [e0]
      have hquad : (fun i ↦ zStar i ω) ⬝ᵥ (E *ᵥ fun i ↦ zStar i ω) = zStar e0 ω ^ 2 := by
        have hEm : ∀ i : Fin p, (E *ᵥ fun j ↦ zStar j ω) i =
            if i = e0 then zStar e0 ω else 0 := fun i ↦ by
          simp only [Matrix.mulVec, dotProduct]
          by_cases hi0 : i = e0
          · subst hi0
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              Finset.sum_eq_single e0 (fun j _ hj ↦ by
                have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
                have hne : ¬(e0.val = 0 ∧ j.val = 0) := fun h ↦ hj0 h.2
                rw [show E e0 j = if e0.val = 0 ∧ j.val = 0 then 1 else 0 from rfl,
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]) (by simp)]
            simp [E, e0]
          · have hi0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
            exact Finset.sum_eq_zero fun j _ ↦ by
              have hne : ¬(i.val = 0 ∧ j.val = 0) := fun h ↦ hi0v h.1
              rw [show E i j = if i.val = 0 ∧ j.val = 0 then 1 else 0 from rfl,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
        simp only [dotProduct, hEm]
        rw [Finset.sum_eq_single e0 (fun j _ hj ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero]) (by simp),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sq]
      have hval : zStar e0 ω ^ 2 = (p : ℝ)⁻¹ * δ⁻¹ := by
        dsimp only [zStar]; rw [hω, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hpR.le,
          Real.sq_sqrt hδ0.le]
      simp only [Set.mem_ofPred_eq, htr, hquad, hval, one_pow, mul_one, one_div]
      have hdiff : |(p : ℝ)⁻¹ * δ⁻¹ - (p : ℝ)⁻¹| = (2 * (p : ℝ) + 1) / p := by
        have hinv : δ⁻¹ = 2 * (p : ℝ) + 2 := by dsimp only [δ]; rw [one_div, inv_inv]
        have heq : (p : ℝ)⁻¹ * δ⁻¹ - (p : ℝ)⁻¹ = (2 * (p : ℝ) + 1) / p := by
          rw [hinv]; field_simp [hpR.ne']; ring
        rw [heq, abs_of_nonneg (by positivity)]
      rw [hdiff, lt_div_iff₀ hpR]; linarith
    have hprob_lb : δ / 2 ≤ P.real {ω : Fin p → ℝ | ω e0 = (Real.sqrt δ)⁻¹} := by
      have hev : {ω : Fin p → ℝ | ω e0 = (Real.sqrt δ)⁻¹} =
          Function.eval e0 ⁻¹' ({(Real.sqrt δ)⁻¹} : Set ℝ) := rfl
      rw [hev, Measure.real,
        (heval e0).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      have hge : ENNReal.ofReal (δ / 2) ≤ ν {(Real.sqrt δ)⁻¹} := by
        simp only [ν, threePointMeasure, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
        exact le_add_of_le_of_nonneg (le_add_left le_rfl) bot_le
      exact (ENNReal.toReal_ofReal (by positivity)).symm.le.trans
        (ENNReal.toReal_mono (measure_ne_top ν _) hge)
    have hlt : C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) < δ / 2 := by
      have hceil : (8 * C_const) ^ 4 < (p : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil ((8 * C_const) ^ 4) < p))
      have hpow := Real.rpow_lt_rpow (pow_nonneg (by positivity) 4) hceil
        (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_natCast (8 * C_const), ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hpow
      have h8p : (8 * C_const) * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) < 1 / p := by
        have hp14 : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) = (p : ℝ)⁻¹ := by
          rw [← Real.rpow_add hpR, show (1 / 4 : ℝ) + (-1 - 1 / 4) = -1 by ring, Real.rpow_neg_one]
        calc (8 * C_const) * (p : ℝ) ^ (-1 - (1 : ℝ) / 4)
            < (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) :=
              mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hpR _)
          _ = 1 / p := by rw [hp14, one_div]
      have hd2 : 1 / (8 * (p : ℝ)) ≤ δ / 2 := by
        dsimp only [δ]
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4)
          = (8 * C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4)) / 8 := by ring
        _ < (1 / p) / 8 := div_lt_div_of_pos_right h8p (by norm_num)
        _ = 1 / (8 * (p : ℝ)) := by ring
        _ ≤ δ / 2 := hd2
    have hprob_ub : δ / 2 ≤ C_const * (p : ℝ) ^ (-1 - (1 : ℝ) / 4) :=
      hprob_lb.trans ((measureReal_mono hsub).trans h1)
    linarith

end Lemma2Counterexample

/-! ### Section 2: Householder Projection and Wishart Lower-Eigenvalue Tail (Lemma 3) -/

section Lemma3

/-- Explicit `m × m` symmetric Householder orthogonal matrix mapping `m⁻¹/² • 1_m` to `e₀`. -/
@[nolint defsWithUnderscore]
def householderUnitRow (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  if m ≤ 1 then 1
  else
    let u : Fin m → ℝ := fun _ ↦ (Real.sqrt m)⁻¹
    let e0 : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    let v : Fin m → ℝ := u - e0
    1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v

lemma householderUnitRow_def (m : ℕ) :
    householderUnitRow m =
      if m ≤ 1 then 1
      else
        let u : Fin m → ℝ := fun _ ↦ (Real.sqrt m)⁻¹
        let e0 : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 else 0
        let v : Fin m → ℝ := u - e0
        1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v := by rfl

theorem householderUnitRow_isSymm (m : ℕ) : (householderUnitRow m).IsSymm := by
  dsimp only [householderUnitRow]
  split_ifs
  · exact Matrix.isSymm_one
  · ext i j
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      eq_comm, mul_comm]

private lemma householderUnitRow_v_dot_pos {m : ℕ} (hm : 1 < m) :
    let u : Fin m → ℝ := fun _ ↦ (Real.sqrt m)⁻¹
    let e0 : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    let v : Fin m → ℝ := u - e0
    0 < v ⬝ᵥ v ∧ v ⬝ᵥ v = 2 * (v ⬝ᵥ u) := by
  intro u e0 v
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  let i0 : Fin m := ⟨0, by omega⟩
  have hu_dot : u ⬝ᵥ u = 1 := by
    simp only [dotProduct, u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sq, inv_pow, Real.sq_sqrt hm0.le]
    exact mul_inv_cancel₀ hm0.ne'
  have he0_dot : e0 ⬝ᵥ e0 = 1 := by
    simp only [dotProduct, e0]
    rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]) (by simp)]
    simp [i0]
  have hue_dot : u ⬝ᵥ e0 = (Real.sqrt m)⁻¹ := by
    simp only [dotProduct, u, e0]
    rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]) (by simp)]
    simp [i0]
  have hv_dot : v ⬝ᵥ v = 2 * (1 - (Real.sqrt m)⁻¹) := by
    calc v ⬝ᵥ v = u ⬝ᵥ u - 2 * (u ⬝ᵥ e0) + e0 ⬝ᵥ e0 := by
          simp only [v, sub_dotProduct, dotProduct_sub]; rw [dotProduct_comm e0 u]; ring
      _ = 2 * (1 - (Real.sqrt m)⁻¹) := by rw [hu_dot, he0_dot, hue_dot]; ring
  have hvu_dot : v ⬝ᵥ u = 1 - (Real.sqrt m)⁻¹ := by
    calc v ⬝ᵥ u = u ⬝ᵥ u - u ⬝ᵥ e0 := by
          simp only [v, sub_dotProduct]; rw [dotProduct_comm e0 u]
      _ = 1 - (Real.sqrt m)⁻¹ := by rw [hu_dot, hue_dot]
  have hsq_gt : 1 < Real.sqrt m := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hinv_lt : (Real.sqrt m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt
  exact ⟨by rw [hv_dot]; linarith, by rw [hv_dot, hvu_dot]⟩

theorem householderUnitRow_mul_transpose (m : ℕ) :
    householderUnitRow m * (householderUnitRow m)ᵀ = 1 := by
  rw [(householderUnitRow_isSymm m).eq]
  dsimp only [householderUnitRow]
  split_ifs with hm
  · simp
  · have hm1 : 1 < m := Nat.lt_of_not_ge hm
    obtain ⟨hv_pos, _⟩ := householderUnitRow_v_dot_pos hm1
    set u : Fin m → ℝ := fun _ ↦ (Real.sqrt m)⁻¹
    set e0 : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    set v : Fin m → ℝ := u - e0
    set c : ℝ := 2 / (v ⬝ᵥ v)
    have hvv : Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc (1 - c • Matrix.vecMulVec v v) * (1 - c • Matrix.vecMulVec v v)
        = 1 - (2 * c) • Matrix.vecMulVec v v + (c ^ 2) • (Matrix.vecMulVec v v *
            Matrix.vecMulVec v v) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          ext i j; simp; ring
      _ = 1 - (2 * c - c ^ 2 * (v ⬝ᵥ v)) • Matrix.vecMulVec v v := by
          rw [hvv, smul_smul]; ext i j; simp; ring
      _ = 1 := by
          have hzero : 2 * c - c ^ 2 * (v ⬝ᵥ v) = 0 := by
            dsimp only [c]; field_simp [hv_pos.ne']; ring
          rw [hzero, zero_smul, sub_zero]

theorem householderUnitRow_transpose_mul (m : ℕ) :
    (householderUnitRow m)ᵀ * householderUnitRow m = 1 := by
  rw [(householderUnitRow_isSymm m).eq]
  simpa only [(householderUnitRow_isSymm m).eq] using householderUnitRow_mul_transpose m

theorem householderUnitRow_mulVec_const (m : ℕ) (hm : 0 < m) :
    householderUnitRow m *ᵥ (fun _ : Fin m ↦ (Real.sqrt m)⁻¹) =
      fun i : Fin m ↦ if i.val = 0 then 1 else 0 := by
  dsimp only [householderUnitRow]
  split_ifs with hm1
  · have hm_eq1 : m = 1 := by omega
    subst hm_eq1; ext i; simp [Fin.eq_zero i]
  · have hm_gt1 : 1 < m := Nat.lt_of_not_ge hm1
    obtain ⟨hv_pos, hvu⟩ := householderUnitRow_v_dot_pos hm_gt1
    set u : Fin m → ℝ := fun _ ↦ (Real.sqrt m)⁻¹
    set e0 : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    set v : Fin m → ℝ := u - e0
    have hcoeff : (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ u) = 1 := by
      have hvu_ne : v ⬝ᵥ u ≠ 0 := by linarith
      rw [hvu]; field_simp [hv_pos.ne', hvu_ne]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, smul_smul, hcoeff, one_smul]
    dsimp only [v]; abel

private lemma householderUnitRow_succ_row_sum (k : ℕ) (i : Fin k) :
    ∑ j : Fin (k + 1), householderUnitRow (k + 1) i.succ j = 0 := by
  have hmul := congrFun (householderUnitRow_mulVec_const (k + 1) (Nat.succ_pos k)) i.succ
  simp only [Matrix.mulVec, dotProduct, Fin.val_succ, Nat.succ_ne_zero, ite_false] at hmul
  rw [← Finset.sum_mul] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma householder_bottom_block_shifted {k p : ℕ} (Z : Matrix (Fin (k + 1)) (Fin p) ℝ)
    (μ : Fin p → ℝ) :
    let H := householderUnitRow (k + 1)
    let M : Matrix (Fin (k + 1)) (Fin p) ℝ := Matrix.of fun _ j ↦ μ j
    let G : Matrix (Fin k) (Fin p) ℝ := (H * Z).submatrix Fin.succ id
    (H * (Z + M)).submatrix Fin.succ id = G ∧
      ∀ w : Fin p → ℝ, w ⬝ᵥ ((gramMatrix G) *ᵥ w) ≤ w ⬝ᵥ ((gramMatrix (Z + M)) *ᵥ w) := by
  intro H M G
  have hGM : (H * M).submatrix Fin.succ id = 0 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.zero_apply]
    have hsum : ∑ r : Fin (k + 1), H i.succ r * M r (id j) =
        (∑ r : Fin (k + 1), H i.succ r) * μ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [M]
    rw [hsum, householderUnitRow_succ_row_sum k i, zero_mul]
  have hsub : (H * (Z + M)).submatrix Fin.succ id = G := by
    rw [Matrix.mul_add, show (H * Z + H * M).submatrix Fin.succ id =
        (H * Z).submatrix Fin.succ id + (H * M).submatrix Fin.succ id from rfl,
      hGM, add_zero]
  refine ⟨hsub, fun w ↦ ?_⟩
  have hgram : gramMatrix (Z + M) = gramMatrix (H * (Z + M)) := by
    simp only [gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Hᵀ) H, householderUnitRow_transpose_mul (k + 1), Matrix.one_mul]
  rw [hgram, dotProduct_gramMatrix_mulVec, dotProduct_gramMatrix_mulVec]
  calc ∑ i : Fin k, (G *ᵥ w) i ^ 2
      = ∑ i : Fin k, ((H * (Z + M)) *ᵥ w) i.succ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hsub]; simp [Matrix.mulVec]
    _ ≤ ((H * (Z + M)) *ᵥ w) 0 ^ 2 + ∑ i : Fin k, ((H * (Z + M)) *ᵥ w) i.succ ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
    _ = ∑ i : Fin (k + 1), ((H * (Z + M)) *ᵥ w) i ^ 2 :=
        (Fin.sum_univ_succ fun i ↦ ((H * (Z + M)) *ᵥ w) i ^ 2).symm

/-- **Lemma 3 (Single-cluster exponential tail)**: for `X = Z + 1 μ^T` with
`Z ~ stdGaussianMatrix m p`, `0 < p`, `p + 1 ≤ m`, `p / m ≤ κ₀ < 1`, and
`c ≤ ((1 - κ₀) / (2 e))²`, `P(¬(c I_p ≤ m⁻¹ X^T X)) ≤ (1 / 2) ^ (m - p)`. -/
theorem wishartMinEigenvalue_shifted_gaussian_tail_le {m p : ℕ} (hp : 0 < p) (hm : p + 1 ≤ m)
    {κ₀ c : ℝ} (hκ₀_lt : κ₀ < 1) (hpm : (p : ℝ) / m ≤ κ₀) (hc_pos : 0 < c)
    (hc_le : c ≤ ((1 - κ₀) / (2 * Real.exp 1)) ^ 2) (μ : Fin p → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin m) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure (Matrix.of fun _ j ↦ μ j) 1 1) P) :
    P.real {ω | ¬ (∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤
        w ⬝ᵥ (((m : ℝ)⁻¹ • gramMatrix (X ω)) *ᵥ w))} ≤
      (1 / 2 : ℝ) ^ (m - p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hk_ge : p' + 1 ≤ k := by omega
  have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  let M : Matrix (Fin (k + 1)) (Fin (p' + 1)) ℝ := Matrix.of fun _ j ↦ μ j
  let H := householderUnitRow (k + 1)
  let Q : Matrix (Fin (k + 1)) (Fin k) ℝ := Matrix.of fun r i ↦ H i.succ r
  have hQQ : Qᵀ * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply]
    have hH := congrFun (congrFun (householderUnitRow_mul_transpose (k + 1)) i.succ) j.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hH
    exact hH
  have hmp_G : MeasurePreserving (fun Z : Matrix (Fin (k + 1)) (Fin (p' + 1)) ℝ ↦ Qᵀ * Z)
      (stdGaussianMatrix (k + 1) (p' + 1)) (stdGaussianMatrix k (p' + 1)) :=
    measurePreserving_transpose_mul_stdGaussianMatrix hQQ
  have hshift_eq : matrixNormalMeasure M 1 1 =
      (stdGaussianMatrix (k + 1) (p' + 1)).map (fun Z ↦ Z + M) := by
    have h1 := map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin (k + 1)) (Fin (p' + 1)) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one 1 1 M
    simpa [stdGaussianMatrix_def] using h1.symm
  have hlaw_G : HasLaw (fun ω ↦ Qᵀ * (X ω - M)) (stdGaussianMatrix k (p' + 1)) P := by
    have hZ_law : HasLaw (fun ω ↦ X ω - M) (stdGaussianMatrix (k + 1) (p' + 1)) P := by
      have hsub_meas : Measurable (fun Y : Matrix (Fin (k + 1)) (Fin (p' + 1)) ℝ ↦ Y - M) :=
        measurable_id.sub_const M
      have hadd_meas : Measurable (fun Z : Matrix (Fin (k + 1)) (Fin (p' + 1)) ℝ ↦ Z + M) :=
        measurable_id.add_const M
      refine ⟨hsub_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
      change P.map ((fun Y ↦ Y - M) ∘ X) = stdGaussianMatrix (k + 1) (p' + 1)
      rw [← AEMeasurable.map_map_of_aemeasurable hsub_meas.aemeasurable hX.aemeasurable,
        hX.map_eq, hshift_eq, Measure.map_map hsub_meas hadd_meas]
      simp [Function.comp_def]
    exact hmp_G.fun_comp_hasLaw hZ_law
  have hlaw_W : HasLaw (fun ω ↦ gramSym (Qᵀ * (X ω - M))ᵀ)
      (nonsingularWishartMeasure (((p' + 1 : ℕ) : ℝ) + (k - (p' + 1) : ℕ)) 1) P := by
    have hmp_T : MeasurePreserving (Matrix.transpose :
        Matrix (Fin k) (Fin (p' + 1)) ℝ → Matrix (Fin (p' + 1)) (Fin k) ℝ)
        (stdGaussianMatrix k (p' + 1)) (stdGaussianMatrix (p' + 1) k) :=
      ⟨continuous_id.matrix_transpose.measurable, map_transpose_stdGaussianMatrix k (p' + 1)⟩
    have hGt_law : HasLaw (fun ω ↦ (Qᵀ * (X ω - M))ᵀ) (stdGaussianMatrix (p' + 1) k) P :=
      hmp_T.fun_comp_hasLaw hlaw_G
    have hgr_mp : MeasurePreserving (gramSym (k := p' + 1) (n := k))
        (stdGaussianMatrix (p' + 1) k)
        (nonsingularWishartMeasure (((p' + 1 : ℕ) : ℝ) + (k - (p' + 1) : ℕ)) 1) := by
      refine ⟨measurable_gramSym _ _, ?_⟩
      rw [map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hk_ge]
      congr 1; push_cast [Nat.cast_sub hk_ge]; ring
    exact hgr_mp.fun_comp_hasLaw hGt_law
  have hsub_event :
      {ω | ¬ (∀ w : Fin (p' + 1) → ℝ, c * (w ⬝ᵥ w) ≤
          w ⬝ᵥ (((((k + 1 : ℕ) : ℝ))⁻¹ • gramMatrix (X ω)) *ᵥ w))} ⊆
      {ω | ¬ (gramMatrix (Qᵀ * (X ω - M))).PosDef ∨
          wishartMinEigenvalue (gramSym (Qᵀ * (X ω - M))ᵀ) < c * ((k + 1 : ℕ) : ℝ)} := by
    intro ω hω
    by_cases hpd : (gramMatrix (Qᵀ * (X ω - M))).PosDef
    · refine Or.inr ?_
      by_contra! hmin
      apply hω
      intro w
      have hray := (le_wishartMinEigenvalue_iff (gramSym (Qᵀ * (X ω - M))ᵀ)
        (c * ((k + 1 : ℕ) : ℝ))).mp hmin w
      simp only [coe_gramSym, Matrix.transpose_transpose] at hray
      have hQZ : Qᵀ * (X ω - M) = (H * (X ω - M)).submatrix Fin.succ id := by
        ext i j; simp [Q, H, Matrix.mul_apply]
      have hbot := (householder_bottom_block_shifted (X ω - M) μ).2 w
      rw [show (X ω - M) + M = X ω from sub_add_cancel _ _, ← hQZ] at hbot
      have hcomb : (c * ((k + 1 : ℕ) : ℝ)) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (gramMatrix (X ω) *ᵥ w) :=
        hray.trans (by simpa [gramMatrix_def] using hbot)
      have hcomb' := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hm_pos.le)
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      calc c * (w ⬝ᵥ w)
          = ((k + 1 : ℕ) : ℝ)⁻¹ * ((c * ((k + 1 : ℕ) : ℝ)) * (w ⬝ᵥ w)) := by
            field_simp [hm_pos.ne']
        _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * (w ⬝ᵥ (gramMatrix (X ω) *ᵥ w)) := hcomb'
    · exact Or.inl hpd
  have hzero_npd : P {ω | ¬ (gramMatrix (Qᵀ * (X ω - M))).PosDef} = 0 := by
    have hev : {ω | ¬ (gramMatrix (Qᵀ * (X ω - M))).PosDef} =
        (fun ω ↦ gramSym (Qᵀ * (X ω - M))ᵀ) ⁻¹'
          {W : selfAdjoint.submodule ℝ (Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ) |
            ¬ (W : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ).PosDef} := by
      ext ω; simp [coe_gramSym, gramMatrix_def]
    have hms : MeasurableSet
        {W : selfAdjoint.submodule ℝ (Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ) |
          ¬ (W : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ).PosDef} :=
      (TauCeti.isOpen_posDefMatrix (p' + 1)).measurableSet.compl
    rw [hev, ← Measure.map_apply_of_aemeasurable hlaw_W.aemeasurable hms, hlaw_W.map_eq]
    simpa [ae_iff] using ae_posDef_nonsingularWishartMeasure
      (((p' + 1 : ℕ) : ℝ) + (k - (p' + 1) : ℕ)) (1 : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ)
  have hwish := measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
    (k := p' + 1) (p := k - (p' + 1)) (Nat.succ_pos p') (mul_pos hc_pos hm_pos)
  have hbase_le : Real.exp 1 * Real.sqrt (((p' + 1 : ℕ) : ℝ) + (k - (p' + 1) : ℕ)) /
      (((k - (p' + 1) : ℕ) : ℝ) + 1) * Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    have hk_eq : ((p' + 1 : ℕ) : ℝ) + (k - (p' + 1) : ℕ) = (k : ℝ) := by
      push_cast [Nat.cast_sub hk_ge]; ring
    have hm_sub : (((k - (p' + 1) : ℕ) : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) - ((p' + 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk_ge]; ring
    have hm_sub_ge : (1 - κ₀) * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - ((p' + 1 : ℕ) : ℝ) := by
      have hp_le : ((p' + 1 : ℕ) : ℝ) ≤ κ₀ * ((k + 1 : ℕ) : ℝ) := (div_le_iff₀ hm_pos).mp hpm
      linarith
    have hdenom_pos : 0 < (((k - (p' + 1) : ℕ) : ℝ) + 1) := by positivity
    have h1m_pos : 0 < 1 - κ₀ := sub_pos.mpr hκ₀_lt
    have hsqrt_k : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hsqrt_c : Real.sqrt c ≤ (1 - κ₀) / (2 * Real.exp 1) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hc_le
    rw [hk_eq, Real.sqrt_mul hc_pos.le]
    calc Real.exp 1 * Real.sqrt (k : ℝ) / (((k - (p' + 1) : ℕ) : ℝ) + 1) *
          (Real.sqrt c * Real.sqrt ((k + 1 : ℕ) : ℝ))
        ≤ Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) / ((1 - κ₀) * ((k + 1 : ℕ) : ℝ)) *
            (((1 - κ₀) / (2 * Real.exp 1)) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
          rw [hm_sub]; gcongr
      _ = (Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            ((1 - κ₀) * Real.sqrt ((k + 1 : ℕ) : ℝ))) /
            (((1 - κ₀) * ((k + 1 : ℕ) : ℝ)) * (2 * Real.exp 1)) := by
          rw [div_mul_eq_mul_div (1 - κ₀) (2 * Real.exp 1), div_mul_div_comm]
      _ = 1 / 2 := by
          have hnum : Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
              ((1 - κ₀) * Real.sqrt ((k + 1 : ℕ) : ℝ)) =
              Real.exp 1 * (1 - κ₀) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by ring
          rw [hnum, Real.mul_self_sqrt hm_pos.le]
          field_simp [(Real.exp_pos 1).ne', h1m_pos.ne', hm_pos.ne']
  have htail_le : P.real {ω | (gramMatrix (Qᵀ * (X ω - M))).PosDef ∧
      wishartMinEigenvalue (gramSym (Qᵀ * (X ω - M))ᵀ) < c * ((k + 1 : ℕ) : ℝ)} ≤
      (1 / 2 : ℝ) ^ ((k + 1) - (p' + 1)) := by
    have hev : {ω | (gramMatrix (Qᵀ * (X ω - M))).PosDef ∧
        wishartMinEigenvalue (gramSym (Qᵀ * (X ω - M))ᵀ) < c * ((k + 1 : ℕ) : ℝ)} =
        (fun ω ↦ gramSym (Qᵀ * (X ω - M))ᵀ) ⁻¹'
          {W : selfAdjoint.submodule ℝ (Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ) |
            (W : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ).PosDef ∧
              wishartMinEigenvalue W < c * ((k + 1 : ℕ) : ℝ)} := by
      ext ω; simp [coe_gramSym, gramMatrix_def]
    have hms : MeasurableSet
        {W : selfAdjoint.submodule ℝ (Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ) |
          (W : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ).PosDef ∧
            wishartMinEigenvalue W < c * ((k + 1 : ℕ) : ℝ)} :=
      (TauCeti.isOpen_posDefMatrix (p' + 1)).measurableSet.inter
        (measurableSet_lt (measurable_wishartMinEigenvalue _) measurable_const)
    rw [Measure.real, hev, ← Measure.map_apply_of_aemeasurable hlaw_W.aemeasurable hms,
      hlaw_W.map_eq, ← Measure.real]
    refine hwish.trans ?_
    rw [show (k - (p' + 1)) + 1 = (k + 1) - (p' + 1) by omega]
    exact pow_le_pow_left₀ (by positivity) hbase_le _
  have hsplit_union :
      {ω | ¬ (gramMatrix (Qᵀ * (X ω - M))).PosDef ∨
          wishartMinEigenvalue (gramSym (Qᵀ * (X ω - M))ᵀ) < c * ((k + 1 : ℕ) : ℝ)} ⊆
      {ω | ¬ (gramMatrix (Qᵀ * (X ω - M))).PosDef} ∪
        {ω | (gramMatrix (Qᵀ * (X ω - M))).PosDef ∧
          wishartMinEigenvalue (gramSym (Qᵀ * (X ω - M))ᵀ) < c * ((k + 1 : ℕ) : ℝ)} := by
    intro ω hω
    rcases hω with h | h
    · exact Or.inl h
    · by_cases hpd : (gramMatrix (Qᵀ * (X ω - M))).PosDef
      · exact Or.inr ⟨hpd, h⟩
      · exact Or.inl hpd
  calc P.real {ω | ¬ (∀ w : Fin (p' + 1) → ℝ, c * (w ⬝ᵥ w) ≤
          w ⬝ᵥ (((((k + 1 : ℕ) : ℝ))⁻¹ • gramMatrix (X ω)) *ᵥ w))}
      ≤ P.real ({ω | ¬ (gramMatrix (Qᵀ * (X ω - M))).PosDef} ∪
          {ω | (gramMatrix (Qᵀ * (X ω - M))).PosDef ∧
            wishartMinEigenvalue (gramSym (Qᵀ * (X ω - M))ᵀ) < c * ((k + 1 : ℕ) : ℝ)}) :=
        measureReal_mono (hsub_event.trans hsplit_union)
    _ ≤ P.real {ω | ¬ (gramMatrix (Qᵀ * (X ω - M))).PosDef} +
          P.real {ω | (gramMatrix (Qᵀ * (X ω - M))).PosDef ∧
            wishartMinEigenvalue (gramSym (Qᵀ * (X ω - M))ᵀ) < c * ((k + 1 : ℕ) : ℝ)} :=
        measureReal_union_le _ _
    _ ≤ (1 / 2 : ℝ) ^ ((k + 1) - (p' + 1)) := by
        rw [Measure.real, hzero_npd, ENNReal.toReal_zero, zero_add]; exact htail_le

/-- **Lemma 3 (Single-cluster asymptotic version)**: if `m k → ∞` and `p k / m k → κ < 1`,
then for `c := ((1 - κ) / (4 e))² > 0`, `P_k(¬(c I ≤ m_k⁻¹ X_k^T X_k)) → 0`. -/
theorem tendsto_prob_minEigenvalue_cluster_ge {p m : ℕ → ℕ} {κ : ℝ} (hκ : κ < 1)
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atTop)
    (hpm : Tendsto (fun k ↦ (p k : ℝ) / m k) atTop (𝓝 κ))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {μ : ∀ k, Fin (p k) → ℝ}
    {X : ∀ k, Ω k → Matrix (Fin (m k)) (Fin (p k)) ℝ}
    (hX : ∀ k, HasLaw (X k) (matrixNormalMeasure (Matrix.of fun _ j ↦ μ k j) 1 1) (P k)) :
    let c : ℝ := ((1 - κ) / (4 * Real.exp 1)) ^ 2
    0 < c ∧ Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤
        w ⬝ᵥ (((m k : ℝ)⁻¹ • gramMatrix (X k ω)) *ᵥ w))}) atTop (𝓝 0) := by
  intro c
  have hc : 0 < c := sq_pos_of_pos (div_pos (sub_pos.mpr hκ) (by positivity))
  refine ⟨hc, ?_⟩
  set κ₀ : ℝ := (1 + κ) / 2
  have hκ₀_lt : κ₀ < 1 := by dsimp only [κ₀]; linarith
  have hκ_lt_κ₀ : κ < κ₀ := by dsimp only [κ₀]; linarith
  have hc_le : c ≤ ((1 - κ₀) / (2 * Real.exp 1)) ^ 2 := by
    have heq : (1 - κ₀) / (2 * Real.exp 1) = (1 - κ) / (4 * Real.exp 1) := by
      dsimp only [κ₀]; ring
    rw [heq]
  have hev_p : ∀ᶠ k in atTop, 0 < p k := hp.eventually (eventually_gt_atTop 0)
  have hev_ratio : ∀ᶠ k in atTop, (p k : ℝ) / m k ≤ κ₀ :=
    (hpm.eventually (gt_mem_nhds hκ_lt_κ₀)).mono fun _ h ↦ h.le
  have hev_m : ∀ᶠ k in atTop, p k + 1 ≤ m k := by
    filter_upwards [hev_ratio, hm.eventually (eventually_ge_atTop (Nat.ceil (1 / (1 - κ₀)) + 1))]
      with k hrat hmk
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr (by omega)
    have hp_le : (p k : ℝ) ≤ κ₀ * m k := (div_le_iff₀ hm_pos).mp hrat
    have hdiff : (1 : ℝ) ≤ (1 - κ₀) * m k := by
      have hceil : 1 / (1 - κ₀) ≤ (m k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hmk)
      exact (div_le_iff₀' (sub_pos.mpr hκ₀_lt)).mp hceil
    have hreal : (p k : ℝ) + 1 ≤ m k := by linarith
    exact_mod_cast hreal
  have hdiff_tend : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (m k - p k)) atTop (𝓝 0) := by
    have hm_sub : Tendsto (fun k ↦ m k - p k) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_ratio.and
        (hm.eventually (eventually_ge_atTop (Nat.ceil ((b : ℝ) / (1 - κ₀)) + 1))))
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨hrat, hmk⟩ := hN k hk
      have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr (by omega)
      have hp_le : (p k : ℝ) ≤ κ₀ * m k := (div_le_iff₀ hm_pos).mp hrat
      have hceil : (b : ℝ) / (1 - κ₀) ≤ m k :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hmk)
      have hbd : (b : ℝ) ≤ (1 - κ₀) * m k := (div_le_iff₀' (sub_pos.mpr hκ₀_lt)).mp hceil
      have hsub_le : (b : ℝ) ≤ (m k : ℝ) - p k := by linarith
      have hp_le_m : p k ≤ m k := by
        have : (p k : ℝ) ≤ m k := by nlinarith [Nat.cast_nonneg (α := ℝ) (m k)]
        exact_mod_cast this
      exact_mod_cast (by rwa [Nat.cast_sub hp_le_m] : (b : ℝ) ≤ ((m k - p k : ℕ) : ℝ))
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hm_sub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev_p, hev_m, hev_ratio] with k hpk hmk hrat
  exact wishartMinEigenvalue_shifted_gaussian_tail_le hpk hmk hκ₀_lt hrat hc hc_le (μ k) (hX k)

/-- **Lemma 3 (`K` clusters and merged design)**: under the assumptions of Theorem 1 for `K`
clusters with `p_k / m_{k,t} → κ_t < 1`, there exists `c > 0` such that with probability `→ 1`,
every `m_{k,t}⁻¹ X_{k,t}^T X_{k,t}` and the merged matrix `n_k⁻¹ X_k^T X_k` satisfy `λ_min ≥ c`. -/
theorem tendsto_prob_minEigenvalue_clusters_and_merged_ge {K : ℕ} (hK : 0 < K)
    {p : ℕ → ℕ} {m : ℕ → Fin K → ℕ} {κ : Fin K → ℝ} (hκ : ∀ t, κ t < 1)
    (hp : Tendsto p atTop atTop) (hm : ∀ t, Tendsto (fun k ↦ m k t) atTop atTop)
    (hpm : ∀ t, Tendsto (fun k ↦ (p k : ℝ) / m k t) atTop (𝓝 (κ t)))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {μ : ∀ k, Fin K → Fin (p k) → ℝ}
    {X : ∀ k (t : Fin K), Ω k → Matrix (Fin (m k t)) (Fin (p k)) ℝ}
    (hX : ∀ k t, HasLaw (X k t) (matrixNormalMeasure (Matrix.of fun _ j ↦ μ k t j) 1 1) (P k)) :
    ∃ c > 0, Tendsto (fun k ↦ (P k).real {ω | ¬ (
        (∀ t w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w)) ∧
        (∀ w, c * (w ⬝ᵥ w) ≤
          w ⬝ᵥ ((((∑ t : Fin K, m k t : ℕ) : ℝ)⁻¹ •
            gramMatrix (mergedDesign (fun t ↦ X k t ω))) *ᵥ w)))}) atTop (𝓝 0) := by
  let cs : Fin K → ℝ := fun t ↦ ((1 - κ t) / (4 * Real.exp 1)) ^ 2
  have hcs_pos : ∀ t, 0 < cs t := fun t ↦
    sq_pos_of_pos (div_pos (sub_pos.mpr (hκ t)) (by positivity))
  let c : ℝ := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ cs
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun t _ ↦ hcs_pos t
  have hc_le : ∀ t, c ≤ cs t := fun t ↦ Finset.inf'_le cs (Finset.mem_univ t)
  refine ⟨c, hc_pos, ?_⟩
  have h_clust : ∀ t : Fin K, Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w))}) atTop (𝓝 0) := by
    intro t
    have ht := (tendsto_prob_minEigenvalue_cluster_ge (hκ t) hp (hm t) (hpm t)
      (fun k ↦ hX k t)).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono fun ω hω h_all ↦ hω fun w ↦ ?_)
    have h1 := h_all w
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    exact (mul_le_mul_of_nonneg_right (hc_le t) hww).trans h1
  have hsum_tend_set : ∀ s : Finset (Fin K), Tendsto (fun k ↦ ∑ t ∈ s, (P k).real
      {ω | ¬ (∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤
        w ⬝ᵥ (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w))}) atTop (𝓝 0) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [zero_add] using (h_clust a).add ih
  have hsum_tend := hsum_tend_set Finset.univ
  have hev_m_pos : ∀ᶠ k in atTop, ∀ t : Fin K, 0 < m k t :=
    Filter.eventually_all.mpr fun t ↦ (hm t).eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev_m_pos] with k hm_pos
  have hsub :
      {ω | ¬ ((∀ t w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w)) ∧
        (∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((((∑ t : Fin K, m k t : ℕ) : ℝ)⁻¹ •
          gramMatrix (mergedDesign (fun t ↦ X k t ω))) *ᵥ w)))} ⊆
      ⋃ t : Fin K, {ω | ¬ (∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤
        w ⬝ᵥ (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w))} := by
    intro ω hω
    by_contra h_all
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h_all
    apply hω
    refine ⟨h_all, fun w ↦ ?_⟩
    set N : ℕ := ∑ t : Fin K, m k t
    have hN_pos : (0 : ℝ) < N := by
      have : 0 < N := Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨⟨0, hK⟩, Finset.mem_univ _, hm_pos ⟨0, hK⟩⟩
      exact_mod_cast this
    rw [gramMatrix_mergedDesign_eq_sum]
    have hmul : (((N : ℝ)⁻¹ • ∑ t : Fin K, gramMatrix (X k t ω)) *ᵥ w) =
        ∑ t : Fin K, ((m k t : ℝ) / N) • (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w) := by
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.smul_mulVec, smul_smul]
      congr 1
      have hmt : (m k t : ℝ) ≠ 0 := by exact_mod_cast (hm_pos t).ne'
      field_simp [hmt, hN_pos.ne']
    rw [hmul, dotProduct_sum]
    have hsum_w : (∑ t : Fin K, ((m k t : ℝ) / N)) = 1 := by
      rw [← Finset.sum_div,
        show (∑ t : Fin K, (m k t : ℝ)) = (N : ℝ) by dsimp only [N]; push_cast; rfl,
        div_self hN_pos.ne']
    calc c * (w ⬝ᵥ w) = ∑ t : Fin K, ((m k t : ℝ) / N) * (c * (w ⬝ᵥ w)) := by
          rw [← Finset.sum_mul, hsum_w, one_mul]
      _ ≤ ∑ t : Fin K, ((m k t : ℝ) / N) *
            (w ⬝ᵥ (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w)) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (h_all t w) (by positivity)
      _ = ∑ t : Fin K,
            w ⬝ᵥ (((m k t : ℝ) / N) • (((m k t : ℝ)⁻¹ • gramMatrix (X k t ω)) *ᵥ w)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)

end Lemma3

end Papers.arxiv_2106_02589
