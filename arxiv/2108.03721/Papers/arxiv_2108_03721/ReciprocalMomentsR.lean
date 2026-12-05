module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Papers.arxiv_2108_03721.Defs

import Papers.arxiv_2108_03721.ExponentialIntegrals
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Hypoexponential.PDF

/-!
# Distribution and Second Moment of the Reciprocal Quadratic Form $r$

This module derives the cumulative distribution function, probability density function, and exact
second moment of $r = 1 / \|\bar{u}\|_\Lambda^2$ under $\bar{u} \sim \mathcal{CN}(0, I_M)$
for pairwise distinct positive eigenvalues $\lambda_1, \dots, \lambda_M > 0$ in Lean with
standard axioms. It also establishes a concrete counterexample showing that the paper's stated
second-moment expression for $\mathbb{E}[r^2]$ evaluates identically to $1$, whereas the true
second moment for $\lambda = (2, 3, 4, 5)$ is bounded above by $1 / 24$.

## Main declarations

* `Papers.arxiv_2108_03721.cdf_rvR`: closed-form cumulative distribution function of `rvR lam`.
* `Papers.arxiv_2108_03721.pdfR`, `Papers.arxiv_2108_03721.pdfR_nonneg`,
  `Papers.arxiv_2108_03721.map_rvR_eq_withDensity`: explicit density of `rvR lam`, its
  nonnegativity, and identification of the law of `rvR lam` with `volume.withDensity`.
* `Papers.arxiv_2108_03721.integrable_rvR_sq`, `Papers.arxiv_2108_03721.expect_rvR_sq`,
  `Papers.arxiv_2108_03721.expect_rvR_sq_det_form`: square-integrability for $M \ge 3$ and the
  repaired closed-form second moment $\mathbb{E}[r^2]$.
* `Papers.arxiv_2108_03721.paperRMom2Raw`, `Papers.arxiv_2108_03721.paperRMom2Raw_eq_one`,
  `Papers.arxiv_2108_03721.counterexample_secMomr`: the paper's unnormalized expression equals
  $1$ for all valid distinct eigenvalues and differs from $\mathbb{E}[r^2]$ on $(2, 3, 4, 5)$.

## Source correspondence

* `Report_v2.tex` (`arXiv:2108.03721v1`, Section IV-D):
  - Eq. (36): `cdf_rvR`.
  - Eq. (37): `pdfR`, `pdfR_nonneg`, `map_rvR_eq_withDensity`.
  - Eq. (38): repaired formula `expect_rvR_sq`, `expect_rvR_sq_det_form`; original raw
    formula `paperRMom2Raw` and `counterexample_secMomr`.

## Formalization notes

* Eq. (38) states $\mathbb{E}[r^2] = \sum_{m=1}^M \lambda_m^M /
  (|\Lambda| \prod_{i \neq m} (\lambda_{mi} - 1))$, which simplifies identically to $1$ for any
  distinct nonzero $\lambda_m$ (`paperRMom2Raw_eq_one`) because the $1 / x^2$ factor from $p_r(x)$
  cancels against $x^2$ inside $\int_0^\infty x^2 p_r(x)\,dx$ rather than remaining in the
  integrand. The true second moment for $M \ge 3$ is
  $-\sum_{m=1}^M (p_m / \lambda_m^2) \ln(\lambda_m)$ (`expect_rvR_sq`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2108_03721

/-! ### 1. Measurability and CDF of $r$ -/

@[fun_prop] theorem measurable_rvR {M : ℕ} (lam : Fin M → ℝ) : Measurable (rvR lam) := by
  have heq : rvR lam = fun ubar ↦ 1 / diagQuadForm lam ubar := funext (rvR_def lam)
  rw [heq]
  fun_prop

/-- Under $\mathcal{CN}(0, I_M)$ with $M \ge 1$ and $\lambda_m > 0$, the reciprocal quadratic form
$r = 1 / \|\bar{u}\|_\Lambda^2$ is almost surely strictly positive. -/
theorem ae_rvR_pos {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ} (hlam : ∀ m, 0 < lam m) :
    ∀ᵐ ubar ∂stdComplexGaussian M, 0 < rvR lam ubar := by
  filter_upwards [ae_diagQuadForm_pos_stdComplexGaussian hM hlam] with ubar hpos
  rw [rvR_def]
  exact one_div_pos.mpr hpos

/-- For $x \le 0$, the cumulative distribution function of $r$ vanishes. -/
theorem cdf_rvR_of_nonpos {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ} (hlam : ∀ m, 0 < lam m)
    {x : ℝ} (hx : x ≤ 0) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvR lam)) x = 0 := by
  rw [Measure.cdf_map (stdComplexGaussian M) (rvR lam) (measurable_rvR lam).aemeasurable x,
    measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_rvR_pos hM hlam] with ubar hrpos
  simp only [mem_preimage, mem_Iic, not_le]
  exact hx.trans_lt hrpos

/-- Lagrange-weight form of the cumulative distribution function of $r$ for $x > 0$. -/
private lemma cdf_rvR_of_pos_lagrange {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvR lam)) x =
      ∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * x)) := by
  rw [Measure.cdf_map (stdComplexGaussian M) (rvR lam) (measurable_rvR lam).aemeasurable x]
  have hae : (rvR lam ⁻¹' Iic x : Set (Fin M → ℂ)) =ᵐ[stdComplexGaussian M]
      {ubar | 1 / x ≤ diagQuadForm lam ubar} := by
    filter_upwards [ae_diagQuadForm_pos_stdComplexGaussian hM hlam] with ubar hD
    simp only [mem_preimage, mem_Iic, rvR_def]
    exact ⟨fun h ↦ (div_le_iff₀ hx).mpr (by linarith [(div_le_iff₀ hD).mp h]),
      fun h ↦ (div_le_iff₀ hD).mpr (by linarith [(div_le_iff₀ hx).mp h])⟩
  rw [measureReal_congr hae]
  let sqVec : (Fin M → ℂ) → (Fin M → ℝ) := fun z k ↦ ‖z k‖ ^ 2
  have hsq_meas : Measurable sqVec :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).norm.pow_const 2
  have hset_meas : MeasurableSet {w : Fin M → ℝ | 1 / x ≤ ∑ k, lam k * w k} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k))
  have hpre : {ubar : Fin M → ℂ | 1 / x ≤ diagQuadForm lam ubar} =
      sqVec ⁻¹' {w : Fin M → ℝ | 1 / x ≤ ∑ k, lam k * w k} := by
    ext ubar; simp [sqVec, diagQuadForm_def]
  rw [hpre, ← map_measureReal_apply hsq_meas hset_meas,
    map_normSq_stdComplexGaussian M,
    expLinearTail_of_nonneg hM hinj (fun m ↦ (hlam m).ne') (div_nonneg zero_le_one hx.le),
    Finset.filter_true_of_mem fun m _ ↦ hlam m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lagrangeWeight_def, show -(1 / x) / lam m = -1 / (lam m * x) by ring]

/-- Lagrange-weight form of the cumulative distribution function of $r$ across all
$x \in \mathbb{R}$. -/
theorem cdf_rvR_eq_sum_lagrangeWeight {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) (x : ℝ) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvR lam)) x =
      ∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * x)) * unitStep x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [cdf_rvR_of_nonpos hM hlam hx, unitStep_of_nonpos hx]
  · simp [cdf_rvR_of_pos_lagrange hM hinj hlam hx, unitStep_of_pos hx]

/-- Closed-form cumulative distribution function of $r = 1 / \|\bar{u}\|_\Lambda^2$ under
$\mathcal{CN}(0, I_M)$ for pairwise distinct positive eigenvalues $\lambda_m > 0$. -/
theorem cdf_rvR {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ} (hinj : Function.Injective lam)
    (hlam : ∀ m, 0 < lam m) (x : ℝ) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvR lam)) x =
      ∑ m : Fin M,
        (lam m ^ M / ((∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) *
          Real.exp (-1 / (lam m * x)) * unitStep x := by
  rw [cdf_rvR_eq_sum_lagrangeWeight hM hinj hlam x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lagrangeWeight_eq_det_form (fun j ↦ (hlam j).ne') m]

/-! ### 2. PDF of $r$ and density identification -/

/-- Closed-form probability density function $p_r(x)$ of the reciprocal quadratic form
$r = 1 / \|\bar{u}\|_\Lambda^2$, supported on $(0, \infty)$. -/
def pdfR {M : ℕ} (lam : Fin M → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then
    ∑ m : Fin M,
      (lam m ^ (M - 1) / (x ^ 2 * (∏ j, lam j) *
        ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) *
        Real.exp (-1 / (lam m * x))
  else 0

theorem pdfR_def {M : ℕ} (lam : Fin M → ℝ) (x : ℝ) :
    pdfR lam x =
      if 0 < x then
        ∑ m : Fin M,
          (lam m ^ (M - 1) / (x ^ 2 * (∏ j, lam j) *
            ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) *
            Real.exp (-1 / (lam m * x))
      else 0 := by
  rfl

@[simp] theorem pdfR_of_pos {M : ℕ} (lam : Fin M → ℝ) {x : ℝ} (hx : 0 < x) :
    pdfR lam x =
      ∑ m : Fin M,
        (lam m ^ (M - 1) / (x ^ 2 * (∏ j, lam j) *
          ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) *
          Real.exp (-1 / (lam m * x)) :=
  ite_eq_left hx

@[simp] theorem pdfR_of_nonpos {M : ℕ} (lam : Fin M → ℝ) {x : ℝ} (hx : x ≤ 0) :
    pdfR lam x = 0 :=
  ite_eq_right (not_lt.mpr hx)

@[fun_prop] theorem measurable_pdfR {M : ℕ} (lam : Fin M → ℝ) : Measurable (pdfR lam) := by
  have heq : pdfR lam = fun x ↦ if 0 < x then
      ∑ m : Fin M,
        (lam m ^ (M - 1) / (x ^ 2 * (∏ j, lam j) *
          ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) *
          Real.exp (-1 / (lam m * x))
      else 0 := funext (pdfR_def lam)
  rw [heq]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact Finset.measurable_sum _ fun m _ ↦ by fun_prop

@[fun_prop] theorem continuousOn_pdfR {M : ℕ} (lam : Fin M → ℝ) :
    ContinuousOn (pdfR lam) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun x ↦ ∑ m : Fin M,
      (lam m ^ (M - 1) / ((∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) *
        (x ^ 2)⁻¹ * Real.exp ((-1 / lam m) * x⁻¹)) ?_ fun x hx ↦ ?_
  · refine continuousOn_finsetSum Finset.univ fun m _ ↦ ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_)
      exact pow_ne_zero 2 (mem_Ioi.mp hx).ne'
    · refine ContinuousOn.rexp (continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id ?_))
      exact fun x hx ↦ (mem_Ioi.mp hx).ne'
  · rw [pdfR_of_pos lam hx]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : lam m ^ (M - 1) / (x ^ 2 * (∏ j, lam j) *
        ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1)) =
        (lam m ^ (M - 1) / ((∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) *
          (x ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (x ^ 2), mul_inv_rev,
        mul_assoc (lam m ^ (M - 1))]
    have h2 : (-1 / lam m) * x⁻¹ = -1 / (lam m * x) := by
      rw [neg_div, neg_div, one_div, one_div, mul_inv_rev, mul_comm x⁻¹ (lam m)⁻¹, neg_mul]
    rw [h1, h2]

private lemma map_diagQuadForm_stdComplexGaussian {M : ℕ} {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    (stdComplexGaussian M).map (diagQuadForm lam) =
      TauCeti.Probability.hypoexponentialMeasure (fun k ↦ (lam k)⁻¹) := by
  have hnn : ∀ k, 0 ≤ lam k := fun k ↦ (hlam k).le
  have hinv_pos : ∀ k, 0 < (lam k)⁻¹ := fun k ↦ inv_pos.mpr (hlam k)
  have hcomp : diagQuadForm lam = vecNormSq ∘ whitenMap lam := by
    ext ubar; simp [vecNormSq_whitenMap hnn]
  have hsum : vecNormSq (M := M) =
      (fun w : Fin M → ℝ ↦ ∑ k, w k) ∘ (fun u (k : Fin M) ↦ ‖u k‖ ^ 2) := by
    ext u; simp [vecNormSq_def]
  have hsq_meas : Measurable (fun u : Fin M → ℂ ↦ fun k : Fin M ↦ ‖u k‖ ^ 2) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).norm.pow_const 2
  rw [hcomp, ← Measure.map_map measurable_vecNormSq (measurable_whitenMap lam),
    map_whitenMap_stdComplexGaussian hnn, hsum,
    ← Measure.map_map (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) hsq_meas,
    map_normSq_diagComplexGaussian hlam, TauCeti.Probability.hypoexponentialMeasure_eq_map hinv_pos]

private lemma hypoexponentialPDFReal_inv_eq {M : ℕ} {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) {y : ℝ} (hy : 0 < y) :
    TauCeti.Probability.hypoexponentialPDFReal (fun m ↦ (lam m)⁻¹) y =
      ∑ m : Fin M, (lagrangeWeight lam m / lam m) * Real.exp (-y / lam m) := by
  have hr_pos : ∀ m, 0 < (lam m)⁻¹ := fun m ↦ inv_pos.mpr (hlam m)
  have hr_inj : Function.Injective (fun m ↦ (lam m)⁻¹) := inv_injective.comp hinj
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hr_pos hr_inj hy]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_ne : lam m ≠ 0 := (hlam m).ne'
  have hprod : ∏ j ∈ Finset.univ.erase m, (lam j)⁻¹ / ((lam j)⁻¹ - (lam m)⁻¹) =
      lagrangeWeight lam m := by
    have hfac : ∀ j ∈ Finset.univ.erase m,
        (lam j)⁻¹ / ((lam j)⁻¹ - (lam m)⁻¹) = lam m / (lam m - lam j) := by
      intro j hj
      have hj_ne : lam j ≠ 0 := (hlam j).ne'
      have hdiff : lam m - lam j ≠ 0 := sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hj).1.symm)
      field_simp [hj_ne, hm_ne, hdiff]
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin, lagrangeWeight_def]
  rw [hprod, show -((lam m)⁻¹ * y) = -y / lam m by ring]
  ring

private lemma pdfR_eq_inv_sq_mul_hypoexponentialPDFReal {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) (x : ℝ) :
    pdfR lam x =
      (1 / x ^ 2) * TauCeti.Probability.hypoexponentialPDFReal (fun m ↦ (lam m)⁻¹) (1 / x) := by
  rcases le_or_gt x 0 with hx | hx
  · have hinv : 1 / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hx
    rw [pdfR_of_nonpos lam hx,
      TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ hinv, mul_zero]
  · rw [pdfR_of_pos lam hx,
      hypoexponentialPDFReal_inv_eq hinj hlam (one_div_pos.mpr hx), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_ne : lam m ≠ 0 := (hlam m).ne'
    rw [lagrangeWeight_eq_det_form (fun j ↦ (hlam j).ne') m,
      show lam m ^ M = lam m * lam m ^ (M - 1) by rw [← pow_succ', Nat.sub_add_cancel hM],
      show -(1 / x) / lam m = -1 / (lam m * x) by ring]
    have hprod_ne : (∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1) ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hlam j).ne') ?_
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr fun h ↦ ?_
      rw [eigRatio_def, div_eq_one_iff_eq (hlam i).ne'] at h
      exact hinj.ne (Finset.mem_erase.mp hi).1.symm h
    field_simp [hm_ne, hx.ne', hprod_ne]

/-- Nonnegativity of `pdfR lam x` for all $x \in \mathbb{R}$ when $\lambda_1, \dots, \lambda_M$
are pairwise distinct positive eigenvalues. -/
theorem pdfR_nonneg {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ} (hinj : Function.Injective lam)
    (hlam : ∀ m, 0 < lam m) (x : ℝ) : 0 ≤ pdfR lam x := by
  rw [pdfR_eq_inv_sq_mul_hypoexponentialPDFReal hM hinj hlam x]
  exact mul_nonneg (by positivity) (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _)

private lemma hasDerivAt_cdf_aux {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ m, 0 < lam m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * s)))
      (pdfR lam t) t := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      HasDerivAt (fun s : ℝ ↦ lagrangeWeight lam m * Real.exp (-1 / (lam m * s)))
        ((lam m ^ (M - 1) / (t ^ 2 * (∏ j, lam j) *
          ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))) * Real.exp (-1 / (lam m * t))) t := by
    intro m _
    have hm_pos : 0 < lam m := hlam m
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have harg : HasDerivAt (fun s : ℝ ↦ -1 / (lam m * s)) ((lam m * t ^ 2)⁻¹) t := by
      have heq : (fun s : ℝ ↦ (-1 / lam m) * s⁻¹) = fun s : ℝ ↦ -1 / (lam m * s) := by
        ext s
        rw [neg_div, neg_div, one_div, one_div, mul_inv_rev, mul_comm s⁻¹ (lam m)⁻¹, neg_mul]
      have hd := hinv.const_mul (-1 / lam m)
      rw [heq] at hd
      convert hd using 1
      rw [mul_inv_rev, mul_comm (t ^ 2)⁻¹ (lam m)⁻¹]
      ring
    have hexp := (harg.exp).const_mul (lagrangeWeight lam m)
    have hcoeff : lam m ^ (M - 1) / (t ^ 2 * (∏ j, lam j) *
        ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1)) =
        lagrangeWeight lam m * (lam m * t ^ 2)⁻¹ := by
      rw [lagrangeWeight_eq_det_form (fun j ↦ (hlam j).ne') m,
        show lam m ^ M = lam m * lam m ^ (M - 1) by rw [← pow_succ', Nat.sub_add_cancel hM],
        mul_assoc (t ^ 2), div_eq_mul_inv, div_eq_mul_inv,
        mul_inv_rev (t ^ 2), mul_inv_rev (lam m)]
      calc lam m ^ (M - 1) * (((∏ j, lam j) *
              ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))⁻¹ * (t ^ 2)⁻¹)
          = (lam m * (lam m)⁻¹) * (lam m ^ (M - 1) * (((∏ j, lam j) *
              ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))⁻¹ * (t ^ 2)⁻¹)) := by
            rw [mul_inv_cancel₀ hm_pos.ne', one_mul]
        _ = _ := by ring
    convert hexp using 1
    rw [hcoeff]
    ring
  rw [pdfR_of_pos lam ht]
  exact HasDerivAt.fun_sum hterm

private lemma integral_Ioc_pdfR_eq {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ m, 0 < lam m) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Ioc a b, pdfR lam t =
      (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * b))) -
        (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * a))) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hint : IntervalIntegrable (pdfR lam) volume a b := by
    refine ((continuousOn_pdfR lam).mono ?_).intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun t ht ↦ ha.trans_le ht.1
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ ∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * s)))
        (pdfR lam t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact hasDerivAt_cdf_aux hM hlam (ha.trans_le ht.1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma tendsto_cdf_aux_at_zero {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ m, 0 < lam m)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ∑ m : Fin M,
      lagrangeWeight lam m * Real.exp (-1 / (lam m * (x / ((n : ℝ) + 2))))) atTop (𝓝 0) := by
  have htend_n : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Tendsto (fun n : ℕ ↦ lagrangeWeight lam m * Real.exp (-1 / (lam m * (x / ((n : ℝ) + 2)))))
        atTop (𝓝 0) := by
    intro m _
    have hpos : 0 < (lam m * x)⁻¹ := inv_pos.mpr (mul_pos (hlam m) hx)
    have htop : Tendsto (fun n : ℕ ↦ (lam m * x)⁻¹ * ((n : ℝ) + 2)) atTop atTop :=
      htend_n.const_mul_atTop hpos
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((lam m * x)⁻¹ * ((n : ℝ) + 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp htop
    have heq : ∀ n : ℕ, Real.exp (-1 / (lam m * (x / ((n : ℝ) + 2)))) =
        Real.exp (-((lam m * x)⁻¹ * ((n : ℝ) + 2))) := by
      intro n
      congr 1
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [(hlam m).ne', hx.ne', hne]
    simp_rw [heq]
    simpa only [mul_zero] using hexp.const_mul (lagrangeWeight lam m)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hterm

private lemma tendsto_cdf_aux_at_top {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    Tendsto
      (fun n : ℕ ↦ ∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * ((n : ℝ) + 1))))
      atTop (𝓝 1) := by
  have htend_n : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Tendsto (fun n : ℕ ↦ lagrangeWeight lam m * Real.exp (-1 / (lam m * ((n : ℝ) + 1))))
        atTop (𝓝 (lagrangeWeight lam m)) := by
    intro m _
    have htop : Tendsto (fun n : ℕ ↦ lam m * ((n : ℝ) + 1)) atTop atTop :=
      htend_n.const_mul_atTop (hlam m)
    have hzero : Tendsto (fun n : ℕ ↦ (-1 : ℝ) / (lam m * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-1 / (lam m * ((n : ℝ) + 1)))) atTop (𝓝 1) :=
      Real.tendsto_exp_nhds_zero_nhds_one.comp hzero
    simpa only [mul_one] using hexp.const_mul (lagrangeWeight lam m)
  simpa only [sum_lagrangeWeight_eq_one hM hinj] using tendsto_finsetSum Finset.univ hterm

private lemma setLIntegral_pdfR_Ioc {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) {x : ℝ} (hx : 0 < x) :
    ∫⁻ t in Ioc 0 x, ENNReal.ofReal (pdfR lam t) =
      ENNReal.ofReal (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * x))) := by
  let a : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 2)
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (a n) x).indicator (fun t ↦ ENNReal.ofReal (pdfR lam t))
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hx (by positivity)
  have ha_le : ∀ n, a n ≤ x := fun n ↦ div_le_self hx.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_anti : Antitone a := fun m n hmn ↦
    div_le_div_of_nonneg_left hx.le (by positivity) (by gcongr)
  have hIoc_mono : Monotone (fun n ↦ Ioc (a n) x) := fun m n hmn _ ⟨h1, h2⟩ ↦
    ⟨(ha_anti hmn).trans_lt h1, h2⟩
  have hf_mono : Monotone f := fun m n hmn t ↦
    indicator_le_indicator_of_subset (hIoc_mono hmn) (fun _ ↦ bot_le) t
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (measurable_pdfR lam).ennreal_ofReal.indicator measurableSet_Ioc
  have hiUnion : (⋃ n : ℕ, Ioc (a n) x) = Ioc 0 x := by
    ext t
    simp only [mem_iUnion, mem_Ioc]
    refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(ha_pos n).trans h1, h2⟩, fun ⟨ht0, htx⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (x / t)
    refine ⟨n, ?_, htx⟩
    have hn2 : x / t < (n : ℝ) + 2 := lt_trans hn (by linarith)
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
      (by simpa [mul_comm t] using (div_lt_iff₀ ht0).mp hn2)
  have hiSup_f : (fun t ↦ ⨆ n : ℕ, f n t) =
      (Ioc 0 x).indicator (fun t ↦ ENNReal.ofReal (pdfR lam t)) := by
    ext t
    by_cases ht : t ∈ Ioc 0 x
    · rw [indicator_of_mem ht]
      obtain ⟨n₀, hn₀⟩ := hiUnion ▸ ht |> mem_iUnion.mp
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ t) ?_
      refine le_iSup_of_le n₀ ?_
      dsimp only [f]
      rw [indicator_of_mem hn₀]
    · rw [indicator_of_notMem ht, ENNReal.iSup_eq_zero]
      intro n
      dsimp only [f]
      rw [indicator_of_notMem fun htn ↦ ht (hiUnion ▸ mem_iUnion.mpr ⟨n, htn⟩)]
  let u : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ t, f n t
  have hu_eq : ∀ n : ℕ, u n = ENNReal.ofReal
      ((∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * x))) -
        (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * a n)))) := by
    intro n
    have hcont : ContinuousOn (pdfR lam) (Icc (a n) x) :=
      (continuousOn_pdfR lam).mono fun t ht ↦ (ha_pos n).trans_le ht.1
    have hint : IntegrableOn (pdfR lam) (Ioc (a n) x) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (a n) x)] pdfR lam :=
      ae_of_all _ (pdfR_nonneg hM hinj hlam)
    have hu_def : u n = ∫⁻ t in Ioc (a n) x, ENNReal.ofReal (pdfR lam t) := by
      dsimp only [u, f]
      exact lintegral_indicator measurableSet_Ioc (fun t ↦ ENNReal.ofReal (pdfR lam t))
    rw [hu_def, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioc_pdfR_eq hM hlam (ha_pos n) (ha_le n)]
  have hu_mono : Monotone u := fun m n hmn ↦ lintegral_mono (hf_mono hmn)
  have hu_tend : Tendsto u atTop
      (𝓝 (ENNReal.ofReal (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * x))))) := by
    have hsub : Tendsto (fun n : ℕ ↦
        (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * x))) -
          (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * a n))))
        atTop (𝓝 (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * x)))) := by
      simpa using tendsto_const_nhds.sub (tendsto_cdf_aux_at_zero hlam hx)
    refine Tendsto.congr (fun n ↦ (hu_eq n).symm) ?_
    exact ENNReal.tendsto_ofReal hsub
  rw [← lintegral_indicator measurableSet_Ioc (fun t ↦ ENNReal.ofReal (pdfR lam t)),
    ← hiSup_f, lintegral_iSup hf_meas hf_mono]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hu_mono) hu_tend

private lemma setLIntegral_pdfR_Ioi {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (pdfR lam t) = 1 := by
  let f : ℕ → ℝ → ℝ≥0∞ :=
    fun n ↦ (Ioc 0 ((n : ℝ) + 1)).indicator (fun t ↦ ENNReal.ofReal (pdfR lam t))
  have hIoc_mono : Monotone (fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ) + 1)) :=
    fun m n hmn _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (by gcongr)⟩
  have hf_mono : Monotone f := fun m n hmn t ↦
    indicator_le_indicator_of_subset (hIoc_mono hmn) (fun _ ↦ bot_le) t
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (measurable_pdfR lam).ennreal_ofReal.indicator measurableSet_Ioc
  have hiUnion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨_, ht0, _⟩ ↦ ht0, fun ht0 ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht0, (lt_trans hn (by linarith)).le⟩
  have hiSup_f : (fun t ↦ ⨆ n : ℕ, f n t) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (pdfR lam t)) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
      obtain ⟨n₀, hn₀⟩ := hiUnion ▸ ht |> mem_iUnion.mp
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ t) ?_
      refine le_iSup_of_le n₀ ?_
      dsimp only [f]
      rw [indicator_of_mem hn₀]
    · rw [indicator_of_notMem ht, ENNReal.iSup_eq_zero]
      intro n
      dsimp only [f]
      rw [indicator_of_notMem fun htn ↦ ht (hiUnion ▸ mem_iUnion.mpr ⟨n, htn⟩)]
  let u : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ t, f n t
  have hu_eq : ∀ n : ℕ, u n = ENNReal.ofReal
      (∑ m : Fin M, lagrangeWeight lam m * Real.exp (-1 / (lam m * ((n : ℝ) + 1)))) := by
    intro n
    have hu_def : u n = ∫⁻ t in Ioc 0 ((n : ℝ) + 1), ENNReal.ofReal (pdfR lam t) := by
      dsimp only [u, f]
      exact lintegral_indicator measurableSet_Ioc (fun t ↦ ENNReal.ofReal (pdfR lam t))
    rw [hu_def]
    exact setLIntegral_pdfR_Ioc hM hinj hlam (by positivity)
  have hu_mono : Monotone u := fun m n hmn ↦ lintegral_mono (hf_mono hmn)
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    refine Tendsto.congr (fun n ↦ (hu_eq n).symm) ?_
    simpa only [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (tendsto_cdf_aux_at_top hM hinj hlam)
  rw [← lintegral_indicator measurableSet_Ioi (fun t ↦ ENNReal.ofReal (pdfR lam t)),
    ← hiSup_f, lintegral_iSup hf_meas hf_mono]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hu_mono) hu_tend

private lemma lintegral_pdfR_eq_one {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    ∫⁻ t, ENNReal.ofReal (pdfR lam t) = 1 := by
  have h0 : ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal (pdfR lam t) = 0 :=
    setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ by simp [pdfR_of_nonpos lam ht]
  rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), h0, zero_add]
  exact setLIntegral_pdfR_Ioi hM hinj hlam

/-- Total integral of `pdfR lam` over $\mathbb{R}$ equals $1$ when $M \ge 1$ and the eigenvalues
$\lambda_1, \dots, \lambda_M$ are pairwise distinct and strictly positive. -/
@[simp] theorem integral_pdfR_eq_one {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    ∫ t, pdfR lam t = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (pdfR_nonneg hM hinj hlam))
    (measurable_pdfR lam).aestronglyMeasurable,
    lintegral_pdfR_eq_one hM hinj hlam, ENNReal.toReal_one]

/-- Identification of the pushforward law of `rvR lam` under $\mathcal{CN}(0, I_M)$ with the
Lebesgue measure having density `pdfR lam`. -/
theorem map_rvR_eq_withDensity {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    (stdComplexGaussian M).map (rvR lam) =
      MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (pdfR lam x)) := by
  let μ : Measure ℝ := (stdComplexGaussian M).map (rvR lam)
  let ν : Measure ℝ := MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (pdfR lam x))
  have _ : IsProbabilityMeasure μ := inferInstance
  have _ : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_pdfR_eq_one hM hinj hlam⟩
  refine Measure.ext_of_Iic μ ν fun x ↦ ?_
  rw [← ofReal_cdf μ x, withDensity_apply _ measurableSet_Iic]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_rvR_of_nonpos hM hlam hx, ENNReal.ofReal_zero]
    symm
    exact setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ by
      simp [pdfR_of_nonpos lam (ht.trans hx)]
  · rw [cdf_rvR_of_pos_lagrange hM hinj hlam hx]
    have hIic : Iic x = Iic (0 : ℝ) ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx.le).symm
    have h0 : ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal (pdfR lam t) = 0 :=
      setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ by simp [pdfR_of_nonpos lam ht]
    rw [hIic, lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl), h0, zero_add]
    exact (setLIntegral_pdfR_Ioc hM hinj hlam hx).symm

/-- Integral representation of the cumulative distribution function of `rvR lam` via `pdfR lam`. -/
theorem cdf_rvR_eq_integral_pdfR {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) (x : ℝ) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvR lam)) x =
      ∫ t in Iic x, pdfR lam t := by
  rw [cdf_eq_real, map_rvR_eq_withDensity hM hinj hlam, measureReal_def,
    withDensity_apply _ measurableSet_Iic,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (pdfR_nonneg hM hinj hlam))
      (measurable_pdfR lam).aestronglyMeasurable.restrict]

/-- `rvR lam` admits a Lebesgue density under $\mathcal{CN}(0, I_M)$ for $M \ge 1$ and pairwise
distinct positive eigenvalues. -/
theorem hasPDF_rvR {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    HasPDF (rvR lam) (stdComplexGaussian M) :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_pdfR lam).ennreal_ofReal.aemeasurable
    ⟨(measurable_rvR lam).aemeasurable, map_rvR_eq_withDensity hM hinj hlam⟩

/-- The Lebesgue density of `rvR lam` agrees almost everywhere with `ENNReal.ofReal ∘ pdfR lam`. -/
theorem pdf_rvR_ae_eq {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    pdf (rvR lam) (stdComplexGaussian M) =ᵐ[volume] fun x ↦ ENNReal.ofReal (pdfR lam x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_pdfR lam).ennreal_ofReal.aemeasurable
    ⟨(measurable_rvR lam).aemeasurable, map_rvR_eq_withDensity hM hinj hlam⟩

/-! ### 3. Square-integrability and repaired second moment of $r$ -/

private lemma integrableOn_hypoexponentialPDFReal_div_sq {M : ℕ} (hM : 3 ≤ M)
    {lam : Fin M → ℝ} (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    IntegrableOn
      (fun y : ℝ ↦ TauCeti.Probability.hypoexponentialPDFReal (fun m ↦ (lam m)⁻¹) y * (1 / y ^ 2))
      (Ioi 0) := by
  have h1 := integrableOn_sum_exp_div_sq Finset.univ (fun m ↦ lagrangeWeight lam m / lam m) lam
    (fun m _ ↦ hlam m)
    (sum_lagrangeWeight_div_eq_zero (by omega) hinj (fun m ↦ (hlam m).ne'))
    (by
      simp_rw [div_div, ← sq]
      exact sum_lagrangeWeight_div_sq_eq_zero hM hinj (fun m ↦ (hlam m).ne'))
  refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  rw [hypoexponentialPDFReal_inv_eq hinj hlam hy]
  ring

/-- Square-integrability of $r = 1 / \|\bar{u}\|_\Lambda^2$ under $\mathcal{CN}(0, I_M)$ for
$M \ge 3$ and pairwise distinct positive eigenvalues $\lambda_m > 0$. -/
theorem integrable_rvR_sq {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    Integrable (fun ubar ↦ rvR lam ubar ^ 2) (stdComplexGaussian M) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let rRate : Fin M → ℝ := fun m ↦ (lam m)⁻¹
  have hr_pos : ∀ m, 0 < rRate m := fun m ↦ inv_pos.mpr (hlam m)
  let F : ℝ → ℝ := fun y ↦ 1 / y ^ 2
  have hF_meas : Measurable F := measurable_const.div (measurable_id.pow_const 2)
  have hcomp : (fun ubar ↦ rvR lam ubar ^ 2) = fun ubar ↦ F (diagQuadForm lam ubar) := by
    ext ubar; simp [F, rvR_def]
  rw [hcomp]
  change Integrable (F ∘ diagQuadForm lam) (stdComplexGaussian M)
  rw [← integrable_map_measure hF_meas.aestronglyMeasurable
      (measurable_diagQuadForm lam).aemeasurable,
    map_diagQuadForm_stdComplexGaussian hlam,
    TauCeti.Probability.hypoexponentialMeasure_eq_withDensity]
  rw [show TauCeti.Probability.hypoexponentialPDF rRate = fun y ↦
      ENNReal.ofReal (TauCeti.Probability.hypoexponentialPDFReal rRate y) from
    funext (TauCeti.Probability.hypoexponentialPDF_eq_ofReal rRate)]
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    (TauCeti.Probability.measurable_hypoexponentialPDFReal rRate).aemeasurable
    (ae_of_all _ (TauCeti.Probability.hypoexponentialPDFReal_nonneg rRate))]
  have hint_Iic : IntegrableOn (fun y ↦ TauCeti.Probability.hypoexponentialPDFReal rRate y * F y)
      (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    rw [TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ hy, zero_mul]
  have hint_Ioi : IntegrableOn (fun y ↦ TauCeti.Probability.hypoexponentialPDFReal rRate y * F y)
      (Ioi 0) :=
    integrableOn_hypoexponentialPDFReal_div_sq hM hinj hlam
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hint_Iic, hint_Ioi⟩

/-- Repaired closed-form second moment $\mathbb{E}[r^2]$ in Lagrange-weight form for $M \ge 3$ and
pairwise distinct positive eigenvalues $\lambda_m > 0$. -/
theorem expect_rvR_sq {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ} (hinj : Function.Injective lam)
    (hlam : ∀ m, 0 < lam m) :
    ∫ ubar, rvR lam ubar ^ 2 ∂stdComplexGaussian M =
      -∑ m : Fin M, (lagrangeWeight lam m / lam m ^ 2) * Real.log (lam m) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let rRate : Fin M → ℝ := fun m ↦ (lam m)⁻¹
  have hr_pos : ∀ m, 0 < rRate m := fun m ↦ inv_pos.mpr (hlam m)
  let F : ℝ → ℝ := fun y ↦ 1 / y ^ 2
  have hF_meas : Measurable F := measurable_const.div (measurable_id.pow_const 2)
  have hcomp : (fun ubar ↦ rvR lam ubar ^ 2) = fun ubar ↦ F (diagQuadForm lam ubar) := by
    ext ubar; simp [F, rvR_def]
  rw [hcomp, ← integral_map (measurable_diagQuadForm lam).aemeasurable hF_meas.aestronglyMeasurable,
    map_diagQuadForm_stdComplexGaussian hlam,
    TauCeti.Probability.hypoexponentialMeasure_eq_withDensity]
  rw [show TauCeti.Probability.hypoexponentialPDF rRate = fun y ↦
      ENNReal.ofReal (TauCeti.Probability.hypoexponentialPDFReal rRate y) from
    funext (TauCeti.Probability.hypoexponentialPDF_eq_ofReal rRate)]
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_hypoexponentialPDFReal rRate).aemeasurable
    (ae_of_all _ (TauCeti.Probability.hypoexponentialPDFReal_nonneg rRate))]
  have hcompl : ∀ y ∉ Ioi (0 : ℝ),
      TauCeti.Probability.hypoexponentialPDFReal rRate y • F y = 0 := by
    intro y hy
    rw [TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ (not_lt.mp hy), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcongr : ∫ y in Ioi (0 : ℝ),
      TauCeti.Probability.hypoexponentialPDFReal rRate y • F y =
      ∫ y in Ioi (0 : ℝ),
        (∑ m : Fin M, (lagrangeWeight lam m / lam m) * Real.exp (-y / lam m)) / y ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [smul_eq_mul, hypoexponentialPDFReal_inv_eq hinj hlam hy]
    dsimp only [F]
    ring
  rw [hcongr, integral_Ioi_sum_exp_div_sq Finset.univ (fun m ↦ lagrangeWeight lam m / lam m) lam
      (fun m _ ↦ hlam m)
      (sum_lagrangeWeight_div_eq_zero (by omega) hinj (fun m ↦ (hlam m).ne'))
      (by
        simp_rw [div_div, ← sq]
        exact sum_lagrangeWeight_div_sq_eq_zero hM hinj (fun m ↦ (hlam m).ne'))]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_div, sq]

/-- Repaired closed-form second moment $\mathbb{E}[r^2]$ in determinant-ratio form for $M \ge 3$
and pairwise distinct positive eigenvalues $\lambda_m > 0$. -/
theorem expect_rvR_sq_det_form {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, 0 < lam m) :
    ∫ ubar, rvR lam ubar ^ 2 ∂stdComplexGaussian M =
      -∑ m : Fin M,
        (lam m ^ (M - 2) * Real.log (lam m)) /
          ((∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1)) := by
  rw [expect_rvR_sq hM hinj hlam]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_ne : lam m ≠ 0 := (hlam m).ne'
  rw [lagrangeWeight_eq_det_form (fun j ↦ (hlam j).ne') m,
    show lam m ^ M = lam m ^ 2 * lam m ^ (M - 2) by
      rw [← pow_add, show 2 + (M - 2) = M by omega],
    div_div, mul_comm _ (lam m ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hm_ne),
    div_mul_eq_mul_div]

/-! ### 4. Counterexample for the paper's raw $\mathbb{E}[r^2]$ formula -/

/-- Literal right-hand side of the paper's stated second-moment formula for $r$,
$\sum_{m=1}^M \lambda_m^M / (|\Lambda| \prod_{i \neq m} (\lambda_{mi} - 1))$. -/
def paperRMom2Raw {M : ℕ} (lam : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M,
    lam m ^ M / ((∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1))

theorem paperRMom2Raw_def {M : ℕ} (lam : Fin M → ℝ) :
    paperRMom2Raw lam =
      ∑ m : Fin M,
        lam m ^ M / ((∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1)) := by
  rfl

/-- For any $M \ge 1$ and pairwise distinct nonzero eigenvalues $\lambda_m$, `paperRMom2Raw lam`
reduces identically to $1$. -/
theorem paperRMom2Raw_eq_one {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ m, lam m ≠ 0) :
    paperRMom2Raw lam = 1 := by
  rw [paperRMom2Raw_def]
  simp_rw [← lagrangeWeight_eq_det_form hlam]
  exact sum_lagrangeWeight_eq_one hM hinj

/-- Concrete counterexample on $M = 4$ with $\lambda = (2, 3, 4, 5)$ showing that the paper's
stated formula `paperRMom2Raw` disagrees with $\mathbb{E}[r^2]$: by comparison with the Gamma law
of $\|\bar{u}\|^2 \sim \mathrm{Gamma}(4, 1)$, $\mathbb{E}[r^2] \le 1 / 24 < 1 =
\mathrm{paperRMom2Raw}(2, 3, 4, 5)$. -/
theorem counterexample_secMomr :
    ∫ ubar, rvR (![2, 3, 4, 5] : Fin 4 → ℝ) ubar ^ 2 ∂stdComplexGaussian 4 ≠
      paperRMom2Raw (![2, 3, 4, 5] : Fin 4 → ℝ) := by
  let lam : Fin 4 → ℝ := ![2, 3, 4, 5]
  have hinj : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [lam] at hij <;> first | rfl | norm_num at hij
  have hlam : ∀ m, 0 < lam m := fun m ↦ by fin_cases m <;> norm_num [lam]
  have hge2 : ∀ m, (2 : ℝ) ≤ lam m := fun m ↦ by fin_cases m <;> norm_num [lam]
  have hraw : paperRMom2Raw lam = 1 :=
    paperRMom2Raw_eq_one (by omega) hinj (fun m ↦ (hlam m).ne')
  have hlaw : (stdComplexGaussian 4).map vecNormSq = gammaMeasure 4 1 := by
    have hsum : vecNormSq (M := 4) =
        (fun w : Fin 4 → ℝ ↦ ∑ k, w k) ∘ (fun z (k : Fin 4) ↦ ‖z k‖ ^ 2) := by
      ext z; simp [vecNormSq_def]
    have hsq_meas : Measurable (fun z : Fin 4 → ℂ ↦ fun k : Fin 4 ↦ ‖z k‖ ^ 2) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).norm.pow_const 2
    rw [hsum, ← Measure.map_map (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) hsq_meas,
      map_normSq_stdComplexGaussian 4,
      ← TauCeti.Probability.hypoexponentialMeasure_eq_map (fun _ ↦ one_pos)]
    simpa using TauCeti.Probability.hypoexponentialMeasure_const (ι := Fin 4) one_pos
  have hint_gamma : Integrable (fun x : ℝ ↦ (x ^ 2)⁻¹) (gammaMeasure 4 1) :=
    (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (by norm_num : (0 : ℝ) < 4)
      one_pos 2).2 (by norm_num)
  have hint_dom : Integrable (fun ubar ↦ (1 / 4 : ℝ) * (vecNormSq ubar ^ 2)⁻¹)
      (stdComplexGaussian 4) := by
    refine Integrable.const_mul ?_ (1 / 4 : ℝ)
    change Integrable ((fun x : ℝ ↦ (x ^ 2)⁻¹) ∘ vecNormSq) (stdComplexGaussian 4)
    rw [← integrable_map_measure (by fun_prop) measurable_vecNormSq.aemeasurable, hlaw]
    exact hint_gamma
  have hval_dom : ∫ ubar, (1 / 4 : ℝ) * (vecNormSq ubar ^ 2)⁻¹ ∂stdComplexGaussian 4 = 1 / 24 := by
    rw [integral_const_mul]
    have h1 : ∫ ubar, (vecNormSq ubar ^ 2)⁻¹ ∂stdComplexGaussian 4 =
        ∫ x : ℝ, (x ^ 2)⁻¹ ∂gammaMeasure 4 1 := by
      rw [← hlaw, integral_map measurable_vecNormSq.aemeasurable (by fun_prop)]
    rw [h1, TauCeti.Probability.integral_inv_pow_gammaMeasure one_pos 2 (by norm_num)]
    have hG2 : Real.Gamma ((4 : ℝ) - (2 : ℕ)) = 1 := by norm_num [Real.Gamma_two]
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
      norm_num
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]
      norm_num
    rw [hG2, hG4]
    norm_num
  have hbound : ∀ᵐ ubar ∂stdComplexGaussian 4,
      rvR lam ubar ^ 2 ≤ (1 / 4 : ℝ) * (vecNormSq ubar ^ 2)⁻¹ := by
    filter_upwards [ae_vecNormSq_pos_stdComplexGaussian (by omega : 1 ≤ 4)] with ubar hpos
    have hquad : 2 * vecNormSq ubar ≤ diagQuadForm lam ubar := by
      rw [vecNormSq_def, diagQuadForm_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hge2 m) (sq_nonneg _)
    have h2pos : 0 < 2 * vecNormSq ubar := by positivity
    rw [rvR_def, one_div_pow, ← inv_eq_one_div]
    calc ((diagQuadForm lam ubar) ^ 2)⁻¹
        ≤ ((2 * vecNormSq ubar) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos h2pos) (by gcongr)
      _ = (1 / 4 : ℝ) * (vecNormSq ubar ^ 2)⁻¹ := by ring
  have hle : ∫ ubar, rvR lam ubar ^ 2 ∂stdComplexGaussian 4 ≤ 1 / 24 := by
    rw [← hval_dom]
    exact integral_mono_ae (integrable_rvR_sq (by omega) hinj hlam) hint_dom hbound
  change ∫ ubar, rvR lam ubar ^ 2 ∂stdComplexGaussian 4 ≠ paperRMom2Raw lam
  rw [hraw]
  linarith

end Papers.arxiv_2108_03721

end
