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

public import Papers.arxiv_2107_05291.MatrixRecursions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Self-Concordance, Gradient Covariance Lipschitzness, and Keystone Loewner Bounds

Generalized self-concordance, local strong convexity, gradient linearization, gradient-covariance
Lipschitz bounds, matrix norm comparisons, and the repaired keystone Loewner inequality for
*A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`).

## Main declarations

* `Papers.arxiv_2107_05291.exists_hasDerivAt_third_HEps`: directional third derivative bound
  `|φ'''(t)| ≤ (√2 / ε) ‖w‖ φ''(t)` (`\eqref{Selfcvarphi}`).
* `Papers.arxiv_2107_05291.localStrongConvexity_HEps`: generalized self-concordance local strong
  convexity (`lem:LocalConvexity`, `\eqref{eq:LocalConvexity}`).
* `Papers.arxiv_2107_05291.norm_gradHEps_sub_hessHEps_le`: repaired Taylor gradient
  linearization bound `‖∇ H_ε(v) - ∇ H_ε(v*) - ∇² H_ε(v*)(v - v*)‖ ≤ (√2 / (2ε²)) ‖v - v*‖²`
  (repaired `\eqref{eq:lingrad1}`).
* `Papers.arxiv_2107_05291.gradCov_isHermitian`, `gradCov_posSemidef`, `gradCov_mulVec_vJ`,
  `eigMax_gradCov_le`, `gradCov_sub_loewner_le`, `l2_opNorm_gradCov_sub_le`,
  `frobenius_norm_gradCov_sub_le`, `continuous_gradCov`: spectral, invariance, and Lipschitz
  properties of `G_ε` (`lem:LipGv`, `\eqref{ineq:Gstar}`).
* `Papers.arxiv_2107_05291.gradCov_le_hessHEps_of_max_nu_le`,
  `one_le_orthLambdaMin_gammaMatrix_at_minimizer`: repaired `prop:keystone` and
  `\eqref{ineq:eiglower}` under the sharp condition `max(ν) ≤ (1 + ε) orthLambdaMin (∇² H_ε(v*))`.

## Source correspondence

* Section 4.3 (`\eqref{Selfcvarphi}`, `\eqref{eq:lingrad1}`, `lem:LocalConvexity`, `lem:LipGv`),
  Section 3 (`prop:keystone`, `\eqref{ineq:eiglower}`), Section 5.1, Appendix A.1.

## Formalization Notes

* Formula `\eqref{eq:lingrad1}` states `2 s_ε = 2√2/ε` instead of the sharp `O(ε⁻²)` bound;
  `norm_gradHEps_sub_hessHEps_le` establishes `(√2 / (2ε²)) ‖v - v*‖²`
  (hence `≤ (√2/ε²) ‖v - v*‖²`).
* Proposition `\ref{prop:keystone}` depends on the false bound `\eqref{eq:boundlambdamin}`
  `min(ν)/ε ≤ orthLambdaMin (∇² H_ε(v*))`; `gradCov_le_hessHEps_of_max_nu_le` proves `G_* ≤ H_*`
  under `max(ν) ≤ (1 + ε) orthLambdaMin (∇² H_ε(v*))`, and `gradCov_le_hessHEps_of_condeps` shows
  `\eqref{eq:condeps}` suffices whenever `min(ν)/ε ≤ orthLambdaMin (∇² H_ε(v*))` also holds.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Pointwise & Population Self-Concordance and Gradient Linearization -/

section SelfConcordance

private lemma fin_pos_of_sum_eq_one_sc {J : ℕ} {ν : Fin J → ℝ} (hν_sum : ∑ j, ν j = 1) :
    0 < J := by
  by_contra h0
  have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
  simp at hν_sum

private lemma lineDeriv_HEps_sc {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (v₀ w : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    HasDerivAt (fun s ↦ HEps c ε μ ν (v₀ + s • w)) ⟪gradHEps c ε μ ν (v₀ + t • w), w⟫_ℝ t ∧
    HasDerivAt (fun s ↦ ⟪gradHEps c ε μ ν (v₀ + s • w), w⟫_ℝ)
      ⟪w, (hessHEps c ε μ ν (v₀ + t • w)).toEuclideanLin w⟫_ℝ t := by
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hγ : HasDerivAt (fun s : ℝ ↦ v₀ + s • w) w t :=
    (((hasDerivAt_id t).smul_const w).const_add v₀).congr_deriv (by simp)
  have hg_comp : HasDerivAt (fun s ↦ HEps c ε μ ν (v₀ + s • w))
      ⟪gradHEps c ε μ ν (v₀ + t • w), w⟫_ℝ t := by
    refine ((hasGradientAt_HEps c hε μ hν hν_sum hc_int
      (v₀ + t • w)).hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
    simp [InnerProductSpace.toDual_apply_apply]
  refine ⟨hg_comp, ?_⟩
  have hgrad_d := (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_meas (v₀ + t • w)).comp_hasDerivAt t hγ
  have heq : (fun s : ℝ ↦ ⟪gradHEps c ε μ ν (v₀ + s • w), w⟫_ℝ) =
      (innerSL ℝ w) ∘ gradHEps c ε μ ν ∘ fun s : ℝ ↦ v₀ + s • w :=
    funext fun _ ↦ real_inner_comm _ _
  rw [heq]
  exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hgrad_d

private lemma hasDerivAt_gibbsWeight_line {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v₀ w : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    HasDerivAt (fun s ↦ gibbsWeight c ε ν x (v₀ + s • w))
      ((hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ v₀ + s • w) w t :=
    (((hasDerivAt_id t).smul_const w).const_add v₀).congr_deriv (by simp)
  exact (hasFDerivAt_gibbsWeight hJ c hε hν x (v₀ + t • w)).comp_hasDerivAt t hγ

private lemma hasDerivAt_gibbsWeight_coord {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v₀ w : EuclideanSpace ℝ (Fin J)) (t : ℝ) (j : Fin J) :
    HasDerivAt (fun s ↦ (gibbsWeight c ε ν x (v₀ + s • w)).ofLp j)
      (ε⁻¹ * ((gibbsWeight c ε ν x (v₀ + t • w)).ofLp j *
        (w.ofLp j - ∑ k : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp k * w.ofLp k))) t := by
  have hvec := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_gibbsWeight_line hJ c hε hν x v₀ w t)
  refine hvec.congr_deriv ?_
  rw [EuclideanSpace.coe_proj]
  dsimp only
  rw [hesshEps_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  dsimp only
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hsum : ∑ k : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp j *
      (gibbsWeight c ε ν x (v₀ + t • w)).ofLp k * w.ofLp k =
      (gibbsWeight c ε ν x (v₀ + t • w)).ofLp j *
        ∑ k : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp k * w.ofLp k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma abs_sub_weighted_avg_le_sqrt_two {J : ℕ} (p : Fin J → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Fin J, p j = 1) (w : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    |w.ofLp j - ∑ k : Fin J, p k * w.ofLp k| ≤ Real.sqrt 2 * ‖w‖ := by
  have hdiff : w.ofLp j - ∑ k : Fin J, p k * w.ofLp k =
      ∑ k : Fin J, p k * (w.ofLp j - w.ofLp k) := by
    calc w.ofLp j - ∑ k : Fin J, p k * w.ofLp k
        = (∑ k : Fin J, p k) * w.ofLp j - ∑ k : Fin J, p k * w.ofLp k := by rw [hp1, one_mul]
      _ = ∑ k : Fin J, (p k * w.ofLp j - p k * w.ofLp k) := by
          rw [Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ k : Fin J, p k * (w.ofLp j - w.ofLp k) := Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair : ∀ k : Fin J, |w.ofLp j - w.ofLp k| ≤ Real.sqrt 2 * ‖w‖ := fun k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)]
    · have hsq_le : (w.ofLp j - w.ofLp k) ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
        have hsum_pair : (w.ofLp j) ^ 2 + (w.ofLp k) ^ 2 ≤ ∑ i : Fin J, (w.ofLp i) ^ 2 := by
          have hpair_sum : (w.ofLp j) ^ 2 + (w.ofLp k) ^ 2 =
              ∑ i ∈ ({j, k} : Finset (Fin J)), (w.ofLp i) ^ 2 :=
            (Finset.sum_pair (f := fun i ↦ (w.ofLp i) ^ 2) hjk).symm
          rw [hpair_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({j, k} : Finset (Fin J))) fun _ _ _ ↦ sq_nonneg _
        rw [EuclideanSpace.norm_sq_eq]
        have heq : ∑ i : Fin J, ‖w.ofLp i‖ ^ 2 = ∑ i : Fin J, (w.ofLp i) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        rw [heq]; nlinarith [sq_nonneg (w.ofLp j + w.ofLp k)]
      have hr : (Real.sqrt 2 * ‖w‖) ^ 2 = 2 * ‖w‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact (abs_le_of_sq_le_sq' (sq_abs (w.ofLp j - w.ofLp k) ▸ (hr ▸ hsq_le)) (by positivity)).2
  rw [hdiff]
  calc |∑ k : Fin J, p k * (w.ofLp j - w.ofLp k)|
      ≤ ∑ k : Fin J, |p k * (w.ofLp j - w.ofLp k)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin J, p k * |w.ofLp j - w.ofLp k| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hp0 k)]
    _ ≤ ∑ k : Fin J, p k * (Real.sqrt 2 * ‖w‖) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hpair k) (hp0 k)
    _ = (∑ k : Fin J, p k) * (Real.sqrt 2 * ‖w‖) := (Finset.sum_mul _ _ _).symm
    _ = Real.sqrt 2 * ‖w‖ := by rw [hp1, one_mul]

private lemma inner_hesshEps_eq_centered_sum {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    (ε : ℝ) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v u w : EuclideanSpace ℝ (Fin J)) :
    ⟪u, (hesshEps c ε ν x v).toEuclideanLin w⟫_ℝ =
      ε⁻¹ * ∑ j : Fin J, (gibbsWeight c ε ν x v).ofLp j *
        (u.ofLp j - ∑ k : Fin J, (gibbsWeight c ε ν x v).ofLp k * u.ofLp k) *
        (w.ofLp j - ∑ k : Fin J, (gibbsWeight c ε ν x v).ofLp k * w.ofLp k) := by
  set p := (gibbsWeight c ε ν x v).ofLp
  set uBar := ∑ k : Fin J, p k * u.ofLp k
  set wBar := ∑ k : Fin J, p k * w.ofLp k
  have hp1 : ∑ j : Fin J, p j = 1 := gibbsWeight_sum_eq_one c ε hJ hν x v
  have hzero : ∑ j : Fin J, p j * (w.ofLp j - wBar) = 0 := by
    calc ∑ j : Fin J, p j * (w.ofLp j - wBar)
        = (∑ j : Fin J, p j * w.ofLp j) - (∑ j : Fin J, p j) * wBar := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 0 := by rw [hp1, one_mul, sub_self]
  have hsplit : ∑ j : Fin J, p j * (u.ofLp j - uBar) * (w.ofLp j - wBar) =
      ∑ j : Fin J, u.ofLp j * (p j * (w.ofLp j - wBar)) := by
    calc ∑ j : Fin J, p j * (u.ofLp j - uBar) * (w.ofLp j - wBar)
        = ∑ j : Fin J, (u.ofLp j * (p j * (w.ofLp j - wBar)) -
            uBar * (p j * (w.ofLp j - wBar))) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin J, u.ofLp j * (p j * (w.ofLp j - wBar))) -
            uBar * ∑ j : Fin J, p j * (w.ofLp j - wBar) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ j : Fin J, u.ofLp j * (p j * (w.ofLp j - wBar)) := by rw [hzero, mul_zero, sub_zero]
  rw [hsplit]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hesshEps_def,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp_rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  simp only [smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : ∑ k : Fin J, p j * p k * w.ofLp k = p j * wBar := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [p, wBar] at hj_eq ⊢
  rw [hj_eq]; ring

private noncomputable def thirdBilinHEps {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v₀ w u : EuclideanSpace ℝ (Fin J)) (t : ℝ) : ℝ :=
  let p := (gibbsWeight c ε ν x (v₀ + t • w)).ofLp
  let uBar := ∑ k : Fin J, p k * u.ofLp k
  let wBar := ∑ k : Fin J, p k * w.ofLp k
  ε⁻¹ ^ 2 * ∑ j : Fin J, p j * (u.ofLp j - uBar) * (w.ofLp j - wBar) ^ 2

private lemma hasDerivAt_inner_hesshEps_line {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v₀ w u : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    HasDerivAt (fun s ↦ ⟪u, (hesshEps c ε ν x (v₀ + s • w)).toEuclideanLin w⟫_ℝ)
      (thirdBilinHEps c ε ν x v₀ w u t) t := by
  let p : ℝ → Fin J → ℝ := fun s j ↦ (gibbsWeight c ε ν x (v₀ + s • w)).ofLp j
  let wBar : ℝ → ℝ := fun s ↦ ∑ k : Fin J, p s k * w.ofLp k
  let uBar : ℝ → ℝ := fun s ↦ ∑ k : Fin J, p s k * u.ofLp k
  let p' : Fin J → ℝ := fun j ↦ ε⁻¹ * (p t j * (w.ofLp j - wBar t))
  have hp_deriv : ∀ j : Fin J, HasDerivAt (fun s ↦ p s j) (p' j) t :=
    fun j ↦ hasDerivAt_gibbsWeight_coord hJ c hε hν x v₀ w t j
  have hp1 : ∑ j : Fin J, p t j = 1 := gibbsWeight_sum_eq_one c ε hJ hν x _
  have hSuw : HasDerivAt (fun s ↦ ∑ j : Fin J, p s j * (u.ofLp j * w.ofLp j))
      (∑ j : Fin J, p' j * (u.ofLp j * w.ofLp j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hp_deriv j).mul_const (u.ofLp j * w.ofLp j)
  have hSu : HasDerivAt uBar (∑ j : Fin J, p' j * u.ofLp j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hp_deriv j).mul_const (u.ofLp j)
  have hSw : HasDerivAt wBar (∑ j : Fin J, p' j * w.ofLp j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hp_deriv j).mul_const (w.ofLp j)
  have hcomb : HasDerivAt
      (fun s ↦ ε⁻¹ * ((∑ j : Fin J, p s j * (u.ofLp j * w.ofLp j)) - uBar s * wBar s))
      (ε⁻¹ * ((∑ j : Fin J, p' j * (u.ofLp j * w.ofLp j)) -
        ((∑ j : Fin J, p' j * u.ofLp j) * wBar t + uBar t * (∑ j : Fin J, p' j * w.ofLp j)))) t :=
    (hSuw.sub (hSu.mul hSw)).const_mul ε⁻¹
  have heq_fn : (fun s ↦ ⟪u, (hesshEps c ε ν x (v₀ + s • w)).toEuclideanLin w⟫_ℝ) =
      fun s ↦ ε⁻¹ * ((∑ j : Fin J, p s j * (u.ofLp j * w.ofLp j)) - uBar s * wBar s) := by
    ext s
    rw [inner_hesshEps_eq_centered_sum hJ c ε hν x (v₀ + s • w) u w]
    congr 1
    have hp1s : ∑ j : Fin J, p s j = 1 := gibbsWeight_sum_eq_one c ε hJ hν x _
    have hcalc : ∑ j : Fin J, p s j * (u.ofLp j - uBar s) * (w.ofLp j - wBar s) =
        (∑ j : Fin J, p s j * (u.ofLp j * w.ofLp j)) -
          uBar s * (∑ j : Fin J, p s j * w.ofLp j) -
          wBar s * (∑ j : Fin J, p s j * u.ofLp j) +
          (∑ j : Fin J, p s j) * (uBar s * wBar s) := by
      have h1s : uBar s * ∑ j : Fin J, p s j * w.ofLp j =
          ∑ j : Fin J, p s j * (uBar s * w.ofLp j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2s : wBar s * ∑ j : Fin J, p s j * u.ofLp j =
          ∑ j : Fin J, p s j * (u.ofLp j * wBar s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h3s : (∑ j : Fin J, p s j) * (uBar s * wBar s) =
          ∑ j : Fin J, p s j * (uBar s * wBar s) :=
        Finset.sum_mul _ _ _
      nth_rw 1 [h1s]; nth_rw 1 [h2s]; rw [h3s, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [p, uBar, wBar] at hcalc hp1s ⊢
    rw [hcalc, hp1s]; ring
  rw [heq_fn]
  refine hcomb.congr_deriv ?_
  have hp'_sum : ∑ j : Fin J, p' j = 0 := by
    have hsum : ∑ j : Fin J, p t j * (w.ofLp j - wBar t) =
        (∑ j : Fin J, p t j * w.ofLp j) - (∑ j : Fin J, p t j) * wBar t := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    calc ∑ j : Fin J, p' j
        = ε⁻¹ * ∑ j : Fin J, p t j * (w.ofLp j - wBar t) := by
          dsimp only [p']; rw [Finset.mul_sum]
      _ = ε⁻¹ * ((∑ j : Fin J, p t j * w.ofLp j) - (∑ j : Fin J, p t j) * wBar t) := by rw [hsum]
      _ = 0 := by rw [hp1, one_mul]; dsimp only [wBar]; ring
  have h1 : (∑ j : Fin J, p' j * u.ofLp j) * wBar t =
      ∑ j : Fin J, p' j * (u.ofLp j * wBar t) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : uBar t * (∑ j : Fin J, p' j * w.ofLp j) =
      ∑ j : Fin J, p' j * (uBar t * w.ofLp j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ε⁻¹ * ((∑ j : Fin J, p' j * (u.ofLp j * w.ofLp j)) -
          ((∑ j : Fin J, p' j * u.ofLp j) * wBar t + uBar t * (∑ j : Fin J, p' j * w.ofLp j)))
      = ε⁻¹ * (∑ j : Fin J, p' j * (u.ofLp j * w.ofLp j) -
          ∑ j : Fin J, p' j * (u.ofLp j * wBar t) -
          ∑ j : Fin J, p' j * (uBar t * w.ofLp j) +
          (∑ j : Fin J, p' j) * (uBar t * wBar t)) := by
        rw [h1, h2, hp'_sum, zero_mul]; ring
    _ = ε⁻¹ * ∑ j : Fin J, p' j * (u.ofLp j - uBar t) * (w.ofLp j - wBar t) := by
        congr 1
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = thirdBilinHEps c ε ν x v₀ w u t := by
        dsimp only [thirdBilinHEps, p']
        have hL : ∀ j : Fin J, ε⁻¹ * (p t j * (w.ofLp j - wBar t)) *
            (u.ofLp j - uBar t) * (w.ofLp j - wBar t) =
            ε⁻¹ * (p t j * (u.ofLp j - uBar t) * (w.ofLp j - wBar t) ^ 2) := fun j ↦ by
          dsimp only [p, uBar, wBar]; ring
        calc ε⁻¹ * ∑ j : Fin J, ε⁻¹ * (p t j * (w.ofLp j - wBar t)) *
              (u.ofLp j - uBar t) * (w.ofLp j - wBar t)
            = ε⁻¹ * ∑ j : Fin J,
                ε⁻¹ * (p t j * (u.ofLp j - uBar t) * (w.ofLp j - wBar t) ^ 2) := by
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ hL j
          _ = ε⁻¹ ^ 2 * ∑ j : Fin J,
                p t j * (u.ofLp j - uBar t) * (w.ofLp j - wBar t) ^ 2 := by
              rw [← Finset.mul_sum, sq, mul_assoc]

private lemma abs_thirdBilinHEps_le_self {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (_hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v₀ w u : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    |thirdBilinHEps c ε ν x v₀ w u t| ≤
      (Real.sqrt 2 / ε) * ‖u‖ * (ε⁻¹ * ∑ j : Fin J,
        (gibbsWeight c ε ν x (v₀ + t • w)).ofLp j *
          (w.ofLp j - ∑ k : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp k * w.ofLp k) ^ 2) := by
  set p := (gibbsWeight c ε ν x (v₀ + t • w)).ofLp
  set uBar := ∑ k : Fin J, p k * u.ofLp k
  set wBar := ∑ k : Fin J, p k * w.ofLp k
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ (gibbsWeight_pos c ε hJ hν x _ j).le
  have hp1 : ∑ j : Fin J, p j = 1 := gibbsWeight_sum_eq_one c ε hJ hν x _
  dsimp only [thirdBilinHEps]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsum_le : |∑ j : Fin J, p j * (u.ofLp j - uBar) * (w.ofLp j - wBar) ^ 2| ≤
      (Real.sqrt 2 * ‖u‖) * ∑ j : Fin J, p j * (w.ofLp j - wBar) ^ 2 := by
    calc |∑ j : Fin J, p j * (u.ofLp j - uBar) * (w.ofLp j - wBar) ^ 2|
        ≤ ∑ j : Fin J, |p j * (u.ofLp j - uBar) * (w.ofLp j - wBar) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin J, p j * |u.ofLp j - uBar| * (w.ofLp j - wBar) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (hp0 j),
              abs_of_nonneg (sq_nonneg (w.ofLp j - wBar))]
      _ ≤ ∑ j : Fin J, p j * (Real.sqrt 2 * ‖u‖) * (w.ofLp j - wBar) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_sub_weighted_avg_le_sqrt_two p hp0 hp1 u j) (hp0 j))
            (sq_nonneg _)
      _ = (Real.sqrt 2 * ‖u‖) * ∑ j : Fin J, p j * (w.ofLp j - wBar) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ε⁻¹ ^ 2 * |∑ j : Fin J, p j * (u.ofLp j - uBar) * (w.ofLp j - wBar) ^ 2|
      ≤ ε⁻¹ ^ 2 * ((Real.sqrt 2 * ‖u‖) * ∑ j : Fin J, p j * (w.ofLp j - wBar) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (Real.sqrt 2 / ε) * ‖u‖ * (ε⁻¹ * ∑ j : Fin J, p j * (w.ofLp j - wBar) ^ 2) := by
        rw [div_eq_mul_inv]; ring

private lemma abs_thirdBilinHEps_le_const {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X)
    (v₀ w u : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    |thirdBilinHEps c ε ν x v₀ w u t| ≤ (Real.sqrt 2 / ε ^ 2) * ‖u‖ * ‖w‖ ^ 2 := by
  have h1 := abs_thirdBilinHEps_le_self hJ c hε hν x v₀ w u t
  have hquad : ε⁻¹ * ∑ j : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp j *
      (w.ofLp j - ∑ k : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp k * w.ofLp k) ^ 2 ≤
      ε⁻¹ * ‖w‖ ^ 2 := by
    have heq := (inner_hesshEps_eq_centered_sum hJ c ε hν x (v₀ + t • w) w w).symm
    simp_rw [mul_assoc, ← sq] at heq
    rw [heq]
    have hray := rayleigh_le_eigMax (hesshEps c ε ν x (v₀ + t • w)) w
    exact hray.trans (mul_le_mul_of_nonneg_right
      (eigMax_hesshEps_le hJ c hε.le hν x (v₀ + t • w)) (sq_nonneg ‖w‖))
  calc |thirdBilinHEps c ε ν x v₀ w u t|
      ≤ (Real.sqrt 2 / ε) * ‖u‖ * (ε⁻¹ * ‖w‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hquad (by positivity))
    _ = (Real.sqrt 2 / ε ^ 2) * ‖u‖ * ‖w‖ ^ 2 := by ring

private lemma aestronglyMeasurable_gibbsWeight_sc {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (v : EuclideanSpace ℝ (Fin J)) :
    AEStronglyMeasurable (fun x ↦ gibbsWeight c ε ν x v) μ := by
  have heq : (fun x ↦ gibbsWeight c ε ν x v) =
      fun x ↦ gradhEps c ε ν x v + WithLp.toLp 2 ν := by
    ext x j; simp [gradhEps_def]
  rw [heq]
  exact (integrable_gradhEps c ε μ hν hν_sum hc_meas v).aestronglyMeasurable.add
    aestronglyMeasurable_const

private lemma aestronglyMeasurable_thirdBilinHEps {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v₀ w u : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ thirdBilinHEps c ε ν x v₀ w u t) μ := by
  have hgm := aestronglyMeasurable_gibbsWeight_sc c ε μ hν hν_sum hc_meas (v₀ + t • w)
  have hpi : ∀ j : Fin J, AEStronglyMeasurable
      (fun x ↦ (gibbsWeight c ε ν x (v₀ + t • w)).ofLp j) μ := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hgm
  have huBar : AEStronglyMeasurable
      (fun x ↦ ∑ k : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp k * u.ofLp k) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hpi k).mul_const _
  have hwBar : AEStronglyMeasurable
      (fun x ↦ ∑ k : Fin J, (gibbsWeight c ε ν x (v₀ + t • w)).ofLp k * w.ofLp k) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hpi k).mul_const _
  dsimp only [thirdBilinHEps]
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).const_mul _
  exact ((hpi j).mul (aestronglyMeasurable_const.sub huBar)).mul
    ((aestronglyMeasurable_const.sub hwBar).pow 2)

private lemma hasDerivAt_hessHEps_quad {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v₀ w u : EuclideanSpace ℝ (Fin J)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ⟪u, (hessHEps c ε μ ν (v₀ + t • w)).toEuclideanLin w⟫_ℝ)
      (∫ x, thirdBilinHEps c ε ν x v₀ w u t₀ ∂μ) t₀ := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  let F : ℝ → X → ℝ := fun t x ↦ ⟪u, (hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w⟫_ℝ
  let F' : ℝ → X → ℝ := fun t x ↦ thirdBilinHEps c ε ν x v₀ w u t
  let B : ℝ := (Real.sqrt 2 / ε ^ 2) * ‖u‖ * ‖w‖ ^ 2
  have hF_meas : ∀ t, AEStronglyMeasurable (F t) μ := fun t ↦ by
    have hint : ∀ i j : Fin J, Integrable (fun x ↦ hesshEps c ε ν x (v₀ + t • w) i j) μ :=
      fun i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas (v₀ + t • w) i j
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (((hint i j).aestronglyMeasurable.mul_const _).mul_const _)
  have hF_int : Integrable (F t₀) μ := by
    have hint : ∀ i j : Fin J, Integrable (fun x ↦ hesshEps c ε ν x (v₀ + t₀ • w) i j) μ :=
      fun i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas (v₀ + t₀ • w) i j
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hint i j).mul_const _).mul_const _
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    Filter.univ_mem (Eventually.of_forall hF_meas) hF_int
    (aestronglyMeasurable_thirdBilinHEps c ε μ hν hν_sum hc_meas v₀ w u t₀)
    (ae_of_all _ fun x t _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_thirdBilinHEps_le_const hJ c hε hν x v₀ w u t)
    (integrable_const B)
    (ae_of_all _ fun x t _ ↦ hasDerivAt_inner_hesshEps_line hJ c hε.ne' hν x v₀ w u t)
  have heq : (fun t ↦ ∫ x, F t x ∂μ) =
      fun t ↦ ⟪u, (hessHEps c ε μ ν (v₀ + t • w)).toEuclideanLin w⟫_ℝ := funext fun t ↦ by
    have hint : ∀ i j : Fin J, Integrable (fun x ↦ hesshEps c ε ν x (v₀ + t • w) i j) μ :=
      fun i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas (v₀ + t • w) i j
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessHEps_apply, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((hint i j).mul_const _).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((hint i j).mul_const _).mul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_mul_const]
  rw [heq] at hres
  exact hres.2

/-- **Generalized self-concordance (`\eqref{Selfcvarphi}`)**: along `v_t = v* + t w`,
`φ''(t) = ⟪w, ∇² H_ε(v_t) w⟫` is differentiable and `|φ'''(t)| ≤ (√2 / ε) ‖w‖ φ''(t)`. -/
theorem exists_hasDerivAt_third_HEps {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar w : EuclideanSpace ℝ (Fin J)) :
    ∃ φ3 : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ ⟪w, (hessHEps c ε μ ν (vStar + s • w)).toEuclideanLin w⟫_ℝ) (φ3 t) t) ∧
      (∀ t : ℝ, |φ3 t| ≤ (Real.sqrt 2 / ε) * ‖w‖ *
        ⟪w, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ) := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  let φ3 : ℝ → ℝ := fun t ↦ ∫ x, thirdBilinHEps c ε ν x vStar w w t ∂μ
  refine ⟨φ3, fun t ↦ hasDerivAt_hessHEps_quad c hε μ hν hν_sum hc_meas vStar w w t, fun t ↦ ?_⟩
  have hint_pt : Integrable (fun x ↦ thirdBilinHEps c ε ν x vStar w w t) μ :=
    Integrable.of_bound
      (aestronglyMeasurable_thirdBilinHEps c ε μ hν hν_sum hc_meas vStar w w t)
      ((Real.sqrt 2 / ε ^ 2) * ‖w‖ * ‖w‖ ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_thirdBilinHEps_le_const hJ c hε hν x vStar w w t)
  have hint_h : ∀ i j : Fin J, Integrable (fun x ↦ hesshEps c ε ν x (vStar + t • w) i j) μ :=
    fun i j ↦ integrable_hesshEps hJ c ε μ hν hc_meas (vStar + t • w) i j
  have hint_q : Integrable (fun x ↦ ⟪w, (hesshEps c ε ν x (vStar + t • w)).toEuclideanLin w⟫_ℝ)
      μ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hint_h i j).mul_const _).mul_const _
  have hquad_int : ⟪w, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ =
      ∫ x, ⟪w, (hesshEps c ε ν x (vStar + t • w)).toEuclideanLin w⟫_ℝ ∂μ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessHEps_apply, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((hint_h i j).mul_const _).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((hint_h i j).mul_const _).mul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_mul_const]
  calc |φ3 t|
      = ‖∫ x, thirdBilinHEps c ε ν x vStar w w t ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, |thirdBilinHEps c ε ν x vStar w w t| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ thirdBilinHEps c ε ν x vStar w w t)
    _ ≤ ∫ x, (Real.sqrt 2 / ε) * ‖w‖ *
          ⟪w, (hesshEps c ε ν x (vStar + t • w)).toEuclideanLin w⟫_ℝ ∂μ := by
        refine integral_mono hint_pt.abs (hint_q.const_mul _) fun x ↦ ?_
        have h1 := abs_thirdBilinHEps_le_self hJ c hε hν x vStar w w t
        have hhess := inner_hesshEps_eq_centered_sum hJ c ε hν x (vStar + t • w) w w
        simp_rw [mul_assoc, ← sq] at hhess
        rwa [← hhess] at h1
    _ = (Real.sqrt 2 / ε) * ‖w‖ *
          ⟪w, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ := by
        rw [integral_const_mul, hquad_int]

/-- **Lemma `lem:LocalConvexity` (`\eqref{eq:LocalConvexity}`)**: generalized self-concordance
local strong convexity `((1 - exp(-δ)) / δ) ⟪v - v*, ∇² H_ε(v*)(v - v*)⟫ ≤ ⟪∇ H_ε(v), v - v*⟫`
where `δ = (√2 / ε) ‖v - v*‖`. -/
theorem localStrongConvexity_HEps {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0)
    (v : EuclideanSpace ℝ (Fin J)) :
    let δ := (Real.sqrt 2 / ε) * ‖v - vStar‖
    ((1 - Real.exp (-δ)) / δ) *
        ⟪v - vStar, (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)⟫_ℝ ≤
      ⟪gradHEps c ε μ ν v, v - vStar⟫_ℝ := by
  dsimp only
  set w : EuclideanSpace ℝ (Fin J) := v - vStar
  set δ : ℝ := (Real.sqrt 2 / ε) * ‖w‖
  by_cases hw0 : w = 0
  · simp [w, δ, hw0]
  have hδpos : 0 < δ :=
    mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) hε) (norm_pos_iff.mpr hw0)
  have hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  obtain ⟨φ3, hφ3_deriv, hφ3_bd⟩ :=
    exists_hasDerivAt_third_HEps c hε μ hν hν_sum hc_meas vStar w
  let φ2 : ℝ → ℝ := fun t ↦ ⟪w, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ
  let g : ℝ → ℝ := fun t ↦ Real.exp (δ * t) * φ2 t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (δ * t) * (δ * φ2 t + φ3 t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (δ * s)) (Real.exp (δ * t) * δ) t := by
      simpa using ((hasDerivAt_id t).const_mul δ).exp
    have hmul := hexp.mul (hφ3_deriv t)
    refine hmul.congr_deriv ?_; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hg_deriv t).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have habs := (abs_le.mp (hφ3_bd t)).1
    change -((Real.sqrt 2 / ε) * ‖w‖ * φ2 t) ≤ φ3 t at habs
    linarith
  have hφ2_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp (-(δ * t)) * φ2 0 ≤ φ2 t := fun t ht ↦ by
    have h0t : g 0 ≤ g t := hg_mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [g, mul_zero, Real.exp_zero, one_mul] at h0t
    have hmul := mul_le_mul_of_nonneg_left h0t (Real.exp_pos (-(δ * t))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  have hcont_exp : Continuous fun t : ℝ ↦ Real.exp (-(δ * t)) * φ2 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul continuous_const
  have hcont_φ2 : Continuous φ2 := continuous_iff_continuousAt.mpr fun t ↦
    (hφ3_deriv t).continuousAt
  have hint1 : IntervalIntegrable (fun t ↦ Real.exp (-(δ * t)) * φ2 0) volume 0 1 :=
    hcont_exp.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable φ2 volume 0 1 := hcont_φ2.intervalIntegrable 0 1
  have hmono_int := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hφ2_lb
  have hlhs : ∫ t in (0 : ℝ)..1, Real.exp (-(δ * t)) * φ2 0 =
      ((1 - Real.exp (-δ)) / δ) * φ2 0 := by
    let F : ℝ → ℝ := fun t ↦ -((Real.exp (-(δ * t)) / δ) * φ2 0)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-(δ * t)) * φ2 0) t :=
      fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(δ * s)) (-δ) t :=
          ((hasDerivAt_neg (δ * t)).comp t ((hasDerivAt_id t).const_mul δ)).congr_deriv
            (by ring)
        have hd := ((hlin.exp.div_const δ).mul_const (φ2 0)).neg
        refine hd.congr_deriv ?_
        field_simp [hδpos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint1]
    dsimp only [F]
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hδpos.ne']
    ring
  have hrhs : ∫ t in (0 : ℝ)..1, φ2 t = ⟪gradHEps c ε μ ν v, w⟫_ℝ := by
    have hd1 := fun t ↦ (lineDeriv_HEps_sc c hε μ hν hν_sum hc_int vStar w t).2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd1 t) hint2]
    have hv1 : vStar + (1 : ℝ) • w = v := by simp [w]
    have hv0 : vStar + (0 : ℝ) • w = vStar := by simp
    rw [hv1, hv0, hgrad, inner_zero_left, sub_zero]
  rw [hlhs, hrhs] at hmono_int
  simpa [φ2, w] using hmono_int

/-- Normalized form of `localStrongConvexity_HEps` taking the limit value `1` at `v = v*`. -/
theorem localStrongConvexity_HEps_if {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0)
    (v : EuclideanSpace ℝ (Fin J)) :
    let δ := (Real.sqrt 2 / ε) * ‖v - vStar‖
    (if v = vStar then 1 else (1 - Real.exp (-δ)) / δ) *
        ⟪v - vStar, (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)⟫_ℝ ≤
      ⟪gradHEps c ε μ ν v, v - vStar⟫_ℝ := by
  dsimp only
  split_ifs with h
  · subst h; simp
  · exact localStrongConvexity_HEps c hε μ hν hν_sum hc_int hgrad v

/-- **Repaired gradient linearization bound (`\eqref{eq:lingrad1}`)**:
`‖∇ H_ε(v) - ∇ H_ε(v*) - ∇² H_ε(v*)(v - v*)‖ ≤ (√2 / (2ε²)) ‖v - v*‖²` for all `v, v*`. -/
theorem norm_gradHEps_sub_hessHEps_le {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar v : EuclideanSpace ℝ (Fin J)) :
    ‖gradHEps c ε μ ν v - gradHEps c ε μ ν vStar -
        (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)‖ ≤
      (Real.sqrt 2 / (2 * ε ^ 2)) * ‖v - vStar‖ ^ 2 := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  set w : EuclideanSpace ℝ (Fin J) := v - vStar
  set z : EuclideanSpace ℝ (Fin J) :=
    gradHEps c ε μ ν v - gradHEps c ε μ ν vStar - (hessHEps c ε μ ν vStar).toEuclideanLin w
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; positivity
  set u : EuclideanSpace ℝ (Fin J) := ‖z‖⁻¹ • z
  have hu1 : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have huz : ⟪u, z⟫_ℝ = ‖z‖ := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    field_simp [hz_ne]
  let g : ℝ → ℝ := fun t ↦
    ⟪u, gradHEps c ε μ ν (vStar + t • w) - gradHEps c ε μ ν vStar -
      t • (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ
  let g' : ℝ → ℝ := fun t ↦
    ⟪u, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ -
      ⟪u, (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ vStar + s • w) w t :=
      (((hasDerivAt_id t).smul_const w).const_add vStar).congr_deriv (by simp)
    have h1 := (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_meas (vStar + t • w)).comp_hasDerivAt t hγ
    have h2 : HasDerivAt (fun s : ℝ ↦ s • (hessHEps c ε μ ν vStar).toEuclideanLin w)
        ((hessHEps c ε μ ν vStar).toEuclideanLin w) t := by
      simpa using (hasDerivAt_id t).smul_const ((hessHEps c ε μ ν vStar).toEuclideanLin w)
    have hsub := (h1.sub_const (gradHEps c ε μ ν vStar)).sub h2
    have heq_g : g = (innerSL ℝ u) ∘ fun s : ℝ ↦
        (gradHEps c ε μ ν ∘ fun r ↦ vStar + r • w) s - gradHEps c ε μ ν vStar -
          s • (hessHEps c ε μ ν vStar).toEuclideanLin w :=
      funext fun s ↦ by simp [g]
    rw [heq_g]
    refine ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hsub).congr_deriv ?_
    simp only [g', LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, inner_sub_right]
  let k : ℝ → ℝ := fun s ↦ ⟪u, (hessHEps c ε μ ν (vStar + s • w)).toEuclideanLin w⟫_ℝ
  let k' : ℝ → ℝ := fun s ↦ ∫ x, thirdBilinHEps c ε ν x vStar w u s ∂μ
  have hk_deriv : ∀ s : ℝ, HasDerivAt k (k' s) s :=
    fun s ↦ hasDerivAt_hessHEps_quad c hε μ hν hν_sum hc_meas vStar w u s
  have hk'_bd : ∀ s : ℝ, ‖k' s‖ ≤ (Real.sqrt 2 / ε ^ 2) * ‖w‖ ^ 2 := fun s ↦ by
    have hint_pt : Integrable (fun x ↦ thirdBilinHEps c ε ν x vStar w u s) μ :=
      Integrable.of_bound
        (aestronglyMeasurable_thirdBilinHEps c ε μ hν hν_sum hc_meas vStar w u s)
        ((Real.sqrt 2 / ε ^ 2) * ‖u‖ * ‖w‖ ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_thirdBilinHEps_le_const hJ c hε hν x vStar w u s)
    calc ‖k' s‖ ≤ ∫ x, ‖thirdBilinHEps c ε ν x vStar w u s‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (Real.sqrt 2 / ε ^ 2) * ‖w‖ ^ 2 ∂μ :=
          integral_mono hint_pt.norm (integrable_const _) fun x ↦ by
            rw [Real.norm_eq_abs]
            simpa [hu1] using abs_thirdBilinHEps_le_const hJ c hε hν x vStar w u s
      _ = (Real.sqrt 2 / ε ^ 2) * ‖w‖ ^ 2 := by simp
  have hg'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g' t ≤ t * ((Real.sqrt 2 / ε ^ 2) * ‖w‖ ^ 2) := fun t ht ↦ by
    have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hk_deriv s).differentiableAt)
      (fun s _ ↦ by rw [(hk_deriv s).deriv]; exact hk'_bd s)
      (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    have hkt : g' t = k t - k 0 := by simp [g', k]
    rw [← hkt, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmvt
    exact (le_abs_self _).trans (hmvt.trans_eq (mul_comm _ _))
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr fun t ↦
    ((hk_deriv t).continuousAt).sub continuousAt_const
  have hint_g' : IntervalIntegrable g' volume 0 1 := hg'_cont.intervalIntegrable 0 1
  have hint_lin : IntervalIntegrable (fun t : ℝ ↦ t * ((Real.sqrt 2 / ε ^ 2) * ‖w‖ ^ 2))
      volume 0 1 := (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_g' hint_lin hg'_bd
  have hlhs : ∫ t in (0 : ℝ)..1, g' t = ‖z‖ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t) hint_g']
    have hg1 : g 1 = ‖z‖ := by
      dsimp only [g]; simp only [one_smul]; rw [show vStar + w = v by simp [w], huz]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg1, hg0, sub_zero]
  have hrhs : ∫ t in (0 : ℝ)..1, t * ((Real.sqrt 2 / ε ^ 2) * ‖w‖ ^ 2) =
      (Real.sqrt 2 / (2 * ε ^ 2)) * ‖w‖ ^ 2 := by
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have hint_id : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
        (continuous_id : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_id]
      norm_num
    rw [intervalIntegral.integral_mul_const, hid]; ring
  rwa [hlhs, hrhs] at hmono

/-- Specialization of `norm_gradHEps_sub_hessHEps_le` at a critical point `∇ H_ε(v*) = 0`. -/
theorem norm_gradHEps_sub_hessHEps_le_of_eq_zero {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0)
    (v : EuclideanSpace ℝ (Fin J)) :
    ‖gradHEps c ε μ ν v - (hessHEps c ε μ ν vStar).toEuclideanLin (v - vStar)‖ ≤
      (Real.sqrt 2 / (2 * ε ^ 2)) * ‖v - vStar‖ ^ 2 := by
  simpa [hgrad] using norm_gradHEps_sub_hessHEps_le c hε μ hν hν_sum hc_meas vStar v

end SelfConcordance

/-! ### 2. Gradient Covariance `G_ε` Properties and Lemma `lem:LipGv` -/

section GradCovProperties

private lemma integrable_gradhEps_mul {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) (i j : Fin J) :
    Integrable (fun x ↦ (gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) μ := by
  have hi : AEStronglyMeasurable (fun x ↦ (gradhEps c ε ν x v).ofLp i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      (integrable_gradhEps c ε μ hν hν_sum hc_meas v).aestronglyMeasurable
  have hj : AEStronglyMeasurable (fun x ↦ (gradhEps c ε ν x v).ofLp j) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
      (integrable_gradhEps c ε μ hν hν_sum hc_meas v).aestronglyMeasurable
  refine Integrable.of_bound (hi.mul hj) 4 (ae_of_all _ fun x ↦ ?_)
  have hb := norm_gradhEps_le c ε hν hν_sum x v
  have h1 : |(gradhEps c ε ν x v).ofLp i| ≤ 2 :=
    (PiLp.norm_apply_le (gradhEps c ε ν x v) i).trans hb
  have h2 : |(gradhEps c ε ν x v).ofLp j| ≤ 2 :=
    (PiLp.norm_apply_le (gradhEps c ε ν x v) j).trans hb
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_nonneg ((gradhEps c ε ν x v).ofLp i), abs_nonneg ((gradhEps c ε ν x v).ofLp j)]

/-- Symmetry of the gradient covariance matrix `G_ε(v)`. -/
theorem gradCov_isHermitian {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    (gradCov c ε μ ν v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, gradCov_apply, mul_comm]

/-- Quadratic form identity `⟪u, G_ε(v) w⟫ = ∫ ⟪∇_v h_ε(x, v), u⟫ ⟪∇_v h_ε(x, v), w⟫ dμ(x)`. -/
theorem inner_gradCov_eq {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v u w : EuclideanSpace ℝ (Fin J)) :
    ⟪u, (gradCov c ε μ ν v).toEuclideanLin w⟫_ℝ =
      ∫ x, ⟪gradhEps c ε ν x v, u⟫_ℝ * ⟪gradhEps c ε ν x v, w⟫_ℝ ∂μ := by
  have hint := integrable_gradhEps_mul c ε μ hν hν_sum hc_meas v
  have hint_prod : ∀ i j : Fin J, Integrable
      (fun x ↦ ((gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) *
        w.ofLp j * u.ofLp i) μ := fun i j ↦ ((hint i j).mul_const _).mul_const _
  have hLHS : ⟪u, (gradCov c ε μ ν v).toEuclideanLin w⟫_ℝ =
      ∫ x, ∑ i : Fin J, ∑ j : Fin J,
        ((gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) * w.ofLp j * u.ofLp i ∂μ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gradCov_apply, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_mul_const]
  rw [hLHS]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `G_ε(v)`. -/
theorem gradCov_posSemidef {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (gradCov c ε μ ν v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gradCov_isHermitian c ε μ ν v) fun u ↦ ?_
  let w : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 u
  have h1 : star u ⬝ᵥ (gradCov c ε μ ν v).mulVec u =
      ⟪w, (gradCov c ε μ ν v).toEuclideanLin w⟫_ℝ := by
    simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1, inner_gradCov_eq c ε μ hν hν_sum hc_meas v w w]
  exact integral_nonneg fun x ↦ mul_self_nonneg _

/-- The vector `v_J` lies in the kernel of `G_ε(v)`. -/
theorem gradCov_mulVec_vJ {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (gradCov c ε μ ν v).mulVec (vJ J).ofLp = 0 := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  have hint := integrable_gradhEps_mul c ε μ hν hν_sum hc_meas v
  ext i
  simp only [Matrix.mulVec, dotProduct, gradCov_apply, Pi.zero_apply]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const _]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  have hsum : ∑ j : Fin J, (gradhEps c ε ν x v).ofLp j = 0 :=
    (mem_vJOrth_iff hJ _).mp (gradhEps_mem_vJOrth c ε hJ hν hν_sum x v)
  calc ∑ j : Fin J, (gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j * (vJ J).ofLp j
      = (gradhEps c ε ν x v).ofLp i * (Real.sqrt J)⁻¹ *
          ∑ j : Fin J, (gradhEps c ε ν x v).ofLp j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [vJ_ofLp_apply]; ring
    _ = 0 := by rw [hsum, mul_zero]

/-- Projection invariance `P_J * G_ε(v) = G_ε(v)`. -/
theorem projJ_mul_gradCov {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    projJ J * gradCov c ε μ ν v = gradCov c ε μ ν v :=
  projJ_mul_eq_self_of_isHermitian (gradCov_isHermitian c ε μ ν v)
    (gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas v)

/-- Projection invariance `G_ε(v) * P_J = G_ε(v)`. -/
theorem gradCov_mul_projJ {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    gradCov c ε μ ν v * projJ J = gradCov c ε μ ν v :=
  mul_projJ_eq_self_of_mulVec_vJ (gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas v)

/-- Largest eigenvalue bound `λ_max(G_ε(v)) ≤ 4`. -/
theorem eigMax_gradCov_le {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    eigMax (gradCov c ε μ ν v) ≤ 4 := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  refine eigMax_le_of_forall hJ _ fun u ↦ ?_
  rw [inner_gradCov_eq c ε μ hν hν_sum hc_meas v u u]
  calc ∫ x, ⟪gradhEps c ε ν x v, u⟫_ℝ * ⟪gradhEps c ε ν x v, u⟫_ℝ ∂μ
      ≤ ∫ _x, 4 * ‖u‖ ^ 2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_self_nonneg _) (integrable_const _)
          (ae_of_all _ fun x ↦ by
            have hcs := abs_real_inner_le_norm (gradhEps c ε ν x v) u
            have hbd := norm_gradhEps_le c ε hν hν_sum x v
            have habs : |⟪gradhEps c ε ν x v, u⟫_ℝ| ≤ 2 * ‖u‖ :=
              hcs.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg u))
            have hsq : |⟪gradhEps c ε ν x v, u⟫_ℝ| ^ 2 ≤ (2 * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
            rw [sq_abs] at hsq
            linarith)
    _ = 4 * ‖u‖ ^ 2 := by simp

private lemma abs_inner_gradCov_sub_le {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v₀ v u : EuclideanSpace ℝ (Fin J)) :
    |⟪u, (gradCov c ε μ ν v - gradCov c ε μ ν v₀).toEuclideanLin u⟫_ℝ| ≤
      (4 / ε) * ‖v - v₀‖ * ‖u‖ ^ 2 := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  set w : EuclideanSpace ℝ (Fin J) := v - v₀
  let ψ : X → ℝ → ℝ := fun x t ↦ ⟪gradhEps c ε ν x (v₀ + t • w), u⟫_ℝ ^ 2
  let ψ' : X → ℝ → ℝ := fun x t ↦
    2 * ⟪gradhEps c ε ν x (v₀ + t • w), u⟫_ℝ *
      ⟪u, (hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w⟫_ℝ
  have hψ_deriv : ∀ x t, HasDerivAt (ψ x) (ψ' x t) t := fun x t ↦ by
    have hgrad_line : HasDerivAt (fun s ↦ gradhEps c ε ν x (v₀ + s • w))
        ((hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w) t := by
      have hγ : HasDerivAt (fun s : ℝ ↦ v₀ + s • w) w t :=
        (((hasDerivAt_id t).smul_const w).const_add v₀).congr_deriv (by simp)
      exact (hasFDerivAt_gradhEps hJ c hε.ne' hν x (v₀ + t • w)).comp_hasDerivAt t hγ
    have hin : HasDerivAt (fun s : ℝ ↦ ⟪gradhEps c ε ν x (v₀ + s • w), u⟫_ℝ)
        ⟪u, (hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w⟫_ℝ t := by
      have hheq : (fun s : ℝ ↦ ⟪gradhEps c ε ν x (v₀ + s • w), u⟫_ℝ) =
          (innerSL ℝ u) ∘ fun s : ℝ ↦ gradhEps c ε ν x (v₀ + s • w) :=
        funext fun _ ↦ real_inner_comm _ _
      rw [hheq]
      exact (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hgrad_line
    have hsq := hin.pow 2
    refine hsq.congr_deriv ?_
    dsimp only [ψ']; ring
  have hψ'_bd : ∀ x t, |ψ' x t| ≤ (4 / ε) * ‖w‖ * ‖u‖ ^ 2 := fun x t ↦ by
    have h1 : |⟪gradhEps c ε ν x (v₀ + t • w), u⟫_ℝ| ≤ 2 * ‖u‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_gradhEps_le c ε hν hν_sum x _) (norm_nonneg u))
    have h2 : |⟪u, (hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w⟫_ℝ| ≤ ε⁻¹ * ‖u‖ * ‖w‖ := by
      have hcs := abs_real_inner_le_norm u ((hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w)
      have hop := (hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin.toContinuousLinearMap.le_opNorm w
      have hnm := opNorm_hesshEps_le hJ c hε.le hν x (v₀ + t • w)
      calc |⟪u, (hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w⟫_ℝ|
          ≤ ‖u‖ * ‖(hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w‖ := hcs
        _ ≤ ‖u‖ * (‖(hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin.toContinuousLinearMap‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left hop (norm_nonneg u)
        _ ≤ ‖u‖ * (ε⁻¹ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnm (norm_nonneg w))
              (norm_nonneg u)
        _ = ε⁻¹ * ‖u‖ * ‖w‖ := by ring
    dsimp only [ψ']
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪gradhEps c ε ν x (v₀ + t • w), u⟫_ℝ| *
          |⟪u, (hesshEps c ε ν x (v₀ + t • w)).toEuclideanLin w⟫_ℝ|
        ≤ 2 * (2 * ‖u‖) * (ε⁻¹ * ‖u‖ * ‖w‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
            (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (norm_nonneg u)))
      _ = (4 / ε) * ‖w‖ * ‖u‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  have hdiff_x : ∀ x : X, |ψ x 1 - ψ x 0| ≤ (4 / ε) * ‖w‖ * ‖u‖ ^ 2 := fun x ↦ by
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hψ_deriv x s).differentiableAt)
      (fun s _ ↦ by rw [(hψ_deriv x s).deriv, Real.norm_eq_abs]; exact hψ'_bd x s)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa [Real.norm_eq_abs] using hmvt
  have hint_g : ∀ y : EuclideanSpace ℝ (Fin J),
      Integrable (fun x ↦ ⟪gradhEps c ε ν x y, u⟫_ℝ * ⟪gradhEps c ε ν x y, u⟫_ℝ) μ := fun y ↦
    Integrable.of_bound
      ((((integrable_gradhEps c ε μ hν hν_sum hc_meas y).aestronglyMeasurable.inner
        aestronglyMeasurable_const).mul
        ((integrable_gradhEps c ε μ hν hν_sum hc_meas y).aestronglyMeasurable.inner
        aestronglyMeasurable_const)))
      (4 * ‖u‖ ^ 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hcs : |⟪gradhEps c ε ν x y, u⟫_ℝ| ≤ 2 * ‖u‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_gradhEps_le c ε hν hν_sum x y) (norm_nonneg u))
        nlinarith [abs_nonneg ⟪gradhEps c ε ν x y, u⟫_ℝ])
  have hinner_sub : ⟪u, (gradCov c ε μ ν v - gradCov c ε μ ν v₀).toEuclideanLin u⟫_ℝ =
      ∫ x, (ψ x 1 - ψ x 0) ∂μ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right,
      inner_gradCov_eq c ε μ hν hν_sum hc_meas v u u,
      inner_gradCov_eq c ε μ hν hν_sum hc_meas v₀ u u, ← integral_sub (hint_g v) (hint_g v₀)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ψ, one_smul, zero_smul, add_zero, sq, w, add_sub_cancel]
  rw [hinner_sub]
  calc |∫ x, (ψ x 1 - ψ x 0) ∂μ|
      ≤ ∫ x, |ψ x 1 - ψ x 0| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ ψ x 1 - ψ x 0)
    _ ≤ ∫ _x, (4 / ε) * ‖w‖ * ‖u‖ ^ 2 ∂μ :=
        integral_mono (by simpa [ψ, sq, w] using ((hint_g v).sub (hint_g v₀)).abs)
          (integrable_const _) hdiff_x
    _ = (4 / ε) * ‖w‖ * ‖u‖ ^ 2 := by simp

/-- **Lemma `lem:LipGv` (`\eqref{ineq:Gstar}`, Loewner form)**:
`-((4 / ε) ‖v - v₀‖) • 1 ≤ G_ε(v) - G_ε(v₀) ≤ ((4 / ε) ‖v - v₀‖) • 1` for all `v, v₀`. -/
theorem gradCov_sub_loewner_le {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v₀ v : EuclideanSpace ℝ (Fin J)) :
    -((4 / ε) * ‖v - v₀‖) • (1 : Matrix (Fin J) (Fin J) ℝ) ≤
        gradCov c ε μ ν v - gradCov c ε μ ν v₀ ∧
      gradCov c ε μ ν v - gradCov c ε μ ν v₀ ≤
        ((4 / ε) * ‖v - v₀‖) • (1 : Matrix (Fin J) (Fin J) ℝ) := by
  have hH : (gradCov c ε μ ν v - gradCov c ε μ ν v₀).IsHermitian :=
    (gradCov_isHermitian c ε μ ν v).sub (gradCov_isHermitian c ε μ ν v₀)
  have h1 : (gradCov c ε μ ν v - gradCov c ε μ ν v₀ -
      (-((4 / ε) * ‖v - v₀‖) • (1 : Matrix (Fin J) (Fin J) ℝ))).IsHermitian :=
    hH.sub (Matrix.isHermitian_one.smul (star_trivial _))
  have h2 : (((4 / ε) * ‖v - v₀‖) • (1 : Matrix (Fin J) (Fin J) ℝ) -
      (gradCov c ε μ ν v - gradCov c ε μ ν v₀)).IsHermitian :=
    (Matrix.isHermitian_one.smul (star_trivial _)).sub hH
  rw [Matrix.le_iff, Matrix.le_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h1 fun x ↦ ?_,
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h2 fun x ↦ ?_⟩ <;>
  · let u : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 x
    have hq : x ⬝ᵥ (gradCov c ε μ ν v).mulVec x - x ⬝ᵥ (gradCov c ε μ ν v₀).mulVec x =
        ⟪u, (gradCov c ε μ ν v - gradCov c ε μ ν v₀).toEuclideanLin u⟫_ℝ := by
      simp [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.inner_apply, dotProduct, mul_comm, Finset.sum_sub_distrib, mul_sub]
    have hx1 : x ⬝ᵥ (1 : Matrix (Fin J) (Fin J) ℝ).mulVec x = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, dotProduct, Real.norm_eq_abs, sq]
    have habs := abs_le.mp (abs_inner_gradCov_sub_le c hε μ hν hν_sum hc_meas v₀ v u)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, neg_mul]
    rw [hq, hx1]
    linarith [habs.1, habs.2]

end GradCovProperties

/-! ### 3. Matrix Norm Equivalences and `G_ε` Lipschitz Bounds (`L²` & Frobenius) -/

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- If `A` is Hermitian and `|⟪u, A u⟫| ≤ C ‖u‖²` for all `u`, then `‖A‖_{op} ≤ C`. -/
theorem l2_opNorm_le_of_isHermitian_inner_le {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : EuclideanSpace ℝ (Fin J), |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ C * ‖u‖ ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hA, pi_norm_le_iff_of_nonneg hC]
  intro i
  let u : EuclideanSpace ℝ (Fin J) := hA.eigenvectorBasis i
  have hu1 : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hev : hA.eigenvalues i = ⟪u, A.toEuclideanLin u⟫_ℝ := by
    have he := hA.eigenvalues_eq i
    rw [he]
    simp [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  rw [Real.norm_eq_abs, hev]
  simpa [hu1] using hbound u

/-- Helper bounding `∑ i, ∑ j, (A i j)²` by `J * C²` via `L²` operator norm. -/
private lemma sum_sq_matrix_le_card_mul_sq_of_isHermitian {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : EuclideanSpace ℝ (Fin J), |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ C * ‖u‖ ^ 2) :
    ∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2 ≤ (J : ℝ) * C ^ 2 := by
  have hop : ‖A‖ ≤ C := l2_opNorm_le_of_isHermitian_inner_le hA hC hbound
  have htr_eq : (Aᴴ * A).trace = ∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, ← sq]
    exact Finset.sum_comm
  have htr_le : (Aᴴ * A).trace ≤ (J : ℝ) * ‖Aᴴ * A‖ := by
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (Aᴴ * A)
    simp only [Fintype.card_fin, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hnorm_sq : ‖Aᴴ * A‖ ≤ C ^ 2 := by
    calc ‖Aᴴ * A‖ ≤ ‖Aᴴ‖ * ‖A‖ := norm_mul_le _ _
      _ = ‖A‖ * ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ = ‖A‖ ^ 2 := (sq _).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [← htr_eq]
  exact htr_le.trans (mul_le_mul_of_nonneg_left hnorm_sq (Nat.cast_nonneg J))

/-- **Lemma `lem:LipGv` (`L²` operator norm)**: `‖G_ε(v) - G_ε(v₀)‖_{op} ≤ (4 / ε) ‖v - v₀‖`. -/
theorem l2_opNorm_gradCov_sub_le {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v₀ v : EuclideanSpace ℝ (Fin J)) :
    ‖gradCov c ε μ ν v - gradCov c ε μ ν v₀‖ ≤ (4 / ε) * ‖v - v₀‖ :=
  l2_opNorm_le_of_isHermitian_inner_le
    ((gradCov_isHermitian c ε μ ν v).sub (gradCov_isHermitian c ε μ ν v₀))
    (by positivity) (abs_inner_gradCov_sub_le c hε μ hν hν_sum hc_meas v₀ v)

/-- Continuity of `v ↦ G_ε(v)` (for `Matrix` equipped with product topology). -/
theorem continuous_gradCov {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) :
    Continuous (gradCov c ε μ ν) := by
  change Continuous (fun v i j ↦ gradCov c ε μ ν v i j)
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  refine Metric.continuous_iff.mpr fun v₀ η hη ↦ ?_
  refine ⟨η * ε / 4, by positivity, fun v hv ↦ ?_⟩
  have h1 : dist (gradCov c ε μ ν v i j) (gradCov c ε μ ν v₀ i j) =
      ‖(gradCov c ε μ ν v - gradCov c ε μ ν v₀) i j‖ := by
    rw [Real.dist_eq, Matrix.sub_apply, Real.norm_eq_abs]
  have h2 := Matrix.norm_apply_le_l2_opNorm (gradCov c ε μ ν v - gradCov c ε μ ν v₀) i j
  have h3 := l2_opNorm_gradCov_sub_le c hε μ hν hν_sum hc_meas v₀ v
  rw [h1]
  have hdist : ‖v - v₀‖ < η * ε / 4 := by simpa [dist_eq_norm] using hv
  calc ‖(gradCov c ε μ ν v - gradCov c ε μ ν v₀) i j‖
      ≤ ‖gradCov c ε μ ν v - gradCov c ε μ ν v₀‖ := h2
    _ ≤ (4 / ε) * ‖v - v₀‖ := h3
    _ < (4 / ε) * (η * ε / 4) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = η := by field_simp [hε.ne']

end L2Norm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- If `A` is Hermitian and `|⟪u, A u⟫| ≤ C ‖u‖²`, then `‖A‖_F ≤ √J * C`. -/
theorem frobenius_norm_le_sqrt_mul_of_isHermitian_inner_le {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : EuclideanSpace ℝ (Fin J), |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ C * ‖u‖ ^ 2) :
    ‖A‖ ≤ Real.sqrt J * C := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsq : ∑ i : Fin J, ∑ j : Fin J, ‖A i j‖ ^ (2 : ℝ) ≤ (J : ℝ) * C ^ 2 := by
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      sum_sq_matrix_le_card_mul_sq_of_isHermitian hA hC hbound
  calc Real.sqrt (∑ i : Fin J, ∑ j : Fin J, ‖A i j‖ ^ (2 : ℝ))
      ≤ Real.sqrt ((J : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt J * C := by rw [Real.sqrt_mul (Nat.cast_nonneg J), Real.sqrt_sq hC]

/-- `‖G_ε(v) - G_ε(v₀)‖_F ≤ (4 * √J / ε) * ‖v - v₀‖` (`lem:LipGv` in Frobenius norm). -/
theorem frobenius_norm_gradCov_sub_le {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v₀ v : EuclideanSpace ℝ (Fin J)) :
    ‖gradCov c ε μ ν v - gradCov c ε μ ν v₀‖ ≤ (4 * Real.sqrt J / ε) * ‖v - v₀‖ := by
  have h := frobenius_norm_le_sqrt_mul_of_isHermitian_inner_le
    ((gradCov_isHermitian c ε μ ν v).sub (gradCov_isHermitian c ε μ ν v₀))
    (by positivity) (abs_inner_gradCov_sub_le c hε μ hν hν_sum hc_meas v₀ v)
  refine h.trans_eq ?_; ring

end FrobeniusNorm

/-! ### 4. Minimizer Decomposition and Repaired Keystone Property (`prop:keystone`) -/

section KeystoneProperty

/-- At any critical point `∇ H_ε(v*) = 0`, the marginal expected Gibbs weight equals `ν`. -/
theorem integral_gibbsWeight_eq_of_gradHEps_eq_zero {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0) (j : Fin J) :
    ∫ x, (gibbsWeight c ε ν x vStar).ofLp j ∂μ = ν j := by
  have hgm := aestronglyMeasurable_gibbsWeight_sc c ε μ hν hν_sum hc_meas vStar
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  have hg_int : Integrable (fun x ↦ gibbsWeight c ε ν x vStar) μ :=
    Integrable.of_bound hgm 1 (ae_of_all _ fun x ↦ norm_gibbsWeight_le_one hJ c ε hν x vStar)
  have hj_int : Integrable (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp j) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hg_int
  have h0 : ∫ x, gradhEps c ε ν x vStar ∂μ = 0 := by rw [← gradHEps_def]; exact hgrad
  have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) h0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
    (integrable_gradhEps c ε μ hν hν_sum hc_meas vStar), map_zero] at hproj
  simp only [EuclideanSpace.coe_proj, gradhEps_def, WithLp.ofLp_sub, Pi.sub_apply] at hproj
  rw [integral_sub hj_int (integrable_const (ν j)), integral_const, probReal_univ, smul_eq_mul,
    one_mul, sub_eq_zero] at hproj
  exact hproj

/-- Identity `G_ε(v*) = diag(ν) - ν νᵀ - ε • ∇² H_ε(v*)` at any critical point `∇ H_ε(v*) = 0`. -/
theorem gradCov_eq_at_minimizer {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : ε ≠ 0) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0) :
    gradCov c ε μ ν vStar =
      Matrix.diagonal ν - Matrix.vecMulVec ν ν - ε • hessHEps c ε μ ν vStar := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  have hgm := aestronglyMeasurable_gibbsWeight_sc c ε μ hν hν_sum hc_meas vStar
  have hg_int : Integrable (fun x ↦ gibbsWeight c ε ν x vStar) μ :=
    Integrable.of_bound hgm 1 (ae_of_all _ fun x ↦ norm_gibbsWeight_le_one hJ c ε hν x vStar)
  have hEpi := integral_gibbsWeight_eq_of_gradHEps_eq_zero c ε μ hν hν_sum hc_meas hgrad
  have hHess := hessHEps_eq_at_minimizer c ε μ hν hν_sum hc_meas hgrad
  ext i j
  have hi_int : Integrable (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_int
  have hj_int : Integrable (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp j) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hg_int
  have hij_int : Integrable
      (fun x ↦ (gibbsWeight c ε ν x vStar).ofLp i * (gibbsWeight c ε ν x vStar).ofLp j) μ := by
    refine Integrable.of_bound (hi_int.aestronglyMeasurable.mul hj_int.aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ ?_)
    have hi0 := (gibbsWeight_pos c ε hJ hν x vStar i).le
    have hj0 := (gibbsWeight_pos c ε hJ hν x vStar j).le
    have hi1 := gibbsWeight_le_one c ε hν x vStar i
    have hj1 := gibbsWeight_le_one c ε hν x vStar j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hi0, abs_of_nonneg hj0]
    nlinarith
  have hG_ij : gradCov c ε μ ν vStar i j =
      (∫ x, (gibbsWeight c ε ν x vStar).ofLp i * (gibbsWeight c ε ν x vStar).ofLp j ∂μ) -
        ν i * ν j := by
    rw [gradCov_apply]
    have hsplit : (fun x ↦ (gradhEps c ε ν x vStar).ofLp i * (gradhEps c ε ν x vStar).ofLp j) =
        fun x ↦ (gibbsWeight c ε ν x vStar).ofLp i * (gibbsWeight c ε ν x vStar).ofLp j -
          (gibbsWeight c ε ν x vStar).ofLp i * ν j - ν i * (gibbsWeight c ε ν x vStar).ofLp j +
          ν i * ν j := by
      ext x; simp [gradhEps_def]; ring
    have hA : Integrable (fun x ↦
        (gibbsWeight c ε ν x vStar).ofLp i * (gibbsWeight c ε ν x vStar).ofLp j -
          (gibbsWeight c ε ν x vStar).ofLp i * ν j) μ := hij_int.sub (hi_int.mul_const _)
    have hB : Integrable (fun x ↦
        (gibbsWeight c ε ν x vStar).ofLp i * (gibbsWeight c ε ν x vStar).ofLp j -
          (gibbsWeight c ε ν x vStar).ofLp i * ν j -
          ν i * (gibbsWeight c ε ν x vStar).ofLp j) μ := hA.sub (hj_int.const_mul _)
    have h1 := integral_add hB (integrable_const (ν i * ν j))
    have h2 := integral_sub hA (hj_int.const_mul (ν i))
    have h3 := integral_sub hij_int (hi_int.mul_const (ν j))
    dsimp only [Pi.sub_apply] at h1 h2
    rw [hsplit, h1, h2, h3, integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hEpi i, hEpi j]
    ring
  rw [hG_ij]
  have hH_ij := congrArg (fun M : Matrix (Fin J) (Fin J) ℝ ↦ ε * M i j) hHess
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    smul_eq_mul, mul_inv_cancel_left₀ hε] at hH_ij
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, hH_ij]
  ring

private lemma diag_sub_vecMulVec_mulVec_vJ {J : ℕ} {ν : Fin J → ℝ} (hν_sum : ∑ j, ν j = 1) :
    (Matrix.diagonal ν - Matrix.vecMulVec ν ν).mulVec (vJ J).ofLp = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, vJ_ofLp_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin J, (if i = j then ν i else 0) * (Real.sqrt J)⁻¹ = ν i * (Real.sqrt J)⁻¹ := by
    simp
  have h2 : ∑ j : Fin J, ν i * ν j * (Real.sqrt J)⁻¹ = ν i * (Real.sqrt J)⁻¹ := by
    calc ∑ j : Fin J, ν i * ν j * (Real.sqrt J)⁻¹
        = ν i * (Real.sqrt J)⁻¹ * ∑ j : Fin J, ν j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ν i * (Real.sqrt J)⁻¹ := by rw [hν_sum, mul_one]
  rw [h1, h2, sub_self]

/-- **Repaired Proposition `prop:keystone` (`\eqref{ineqGH}`)**: if `∇ H_ε(v*) = 0` and
`max(ν) ≤ (1 + ε) orthLambdaMin (∇² H_ε(v*))`, then `G_ε(v*) ≤ ∇² H_ε(v*)`. -/
theorem gradCov_le_hessHEps_of_max_nu_le {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0)
    (hcond :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν ≤
        (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) :
    gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  set D : Matrix (Fin J) (Fin J) ℝ := Matrix.diagonal ν - Matrix.vecMulVec ν ν
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij, Matrix.vecMulVec_apply, mul_comm]
  have hDv : D.mulVec (vJ J).ofLp = 0 := diag_sub_vecMulVec_mulVec_vJ hν_sum
  have hPDP : projJ J * D * projJ J = D := by
    rw [projJ_mul_eq_self_of_isHermitian hD_herm hDv, mul_projJ_eq_self_of_mulVec_vJ hDv]
  have hD_le_M : D ≤ Mν • (1 : Matrix (Fin J) (Fin J) ℝ) := by
    rw [Matrix.le_iff]
    have h1 : (Mν • (1 : Matrix (Fin J) (Fin J) ℝ) - Matrix.diagonal ν).PosSemidef := by
      have heq : Mν • (1 : Matrix (Fin J) (Fin J) ℝ) - Matrix.diagonal ν =
          Matrix.diagonal fun j ↦ Mν - ν j := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> ring
      rw [heq]
      exact Matrix.PosSemidef.diagonal fun j ↦ sub_nonneg.mpr (Finset.le_sup' ν (Finset.mem_univ j))
    have h2 : (Matrix.vecMulVec ν ν).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ν
    have heq : Mν • (1 : Matrix (Fin J) (Fin J) ℝ) - D =
        (Mν • (1 : Matrix (Fin J) (Fin J) ℝ) - Matrix.diagonal ν) + Matrix.vecMulVec ν ν := by
      dsimp only [D]; abel
    rw [heq]
    exact h1.add h2
  have hD_le_proj : D ≤ Mν • projJ J := by
    have hconj : projJ J * D * projJ J ≤
        projJ J * (Mν • (1 : Matrix (Fin J) (Fin J) ℝ)) * projJ J := by
      rw [Matrix.le_iff] at hD_le_M ⊢
      have heq : projJ J * (Mν • (1 : Matrix (Fin J) (Fin J) ℝ)) * projJ J - projJ J * D * projJ J =
          (projJ J)ᴴ * (Mν • (1 : Matrix (Fin J) (Fin J) ℝ) - D) * projJ J := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
        simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      exact hD_le_M.conjTranspose_mul_mul_same (projJ J)
    have hP1P : projJ J * (Mν • (1 : Matrix (Fin J) (Fin J) ℝ)) * projJ J = Mν • projJ J := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, projJ_mul_projJ hJ]
    rwa [hPDP, hP1P] at hconj
  have hproj_le_H : Mν • projJ J ≤ (1 + ε) • hessHEps c ε μ ν vStar := by
    have hloew := orthLambdaMin_smul_projJ_le (hessHEps_isHermitian c ε μ ν vStar)
      (hessHEps_mulVec_vJ hJ c ε μ hν hc_meas vStar)
    have hloew' : ((1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) • projJ J ≤
        (1 + ε) • hessHEps c ε μ ν vStar := by
      rw [Matrix.le_iff] at hloew ⊢
      have heq : (1 + ε) • hessHEps c ε μ ν vStar -
          ((1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) • projJ J =
          (1 + ε) • (hessHEps c ε μ ν vStar -
            orthLambdaMin (hessHEps c ε μ ν vStar) • projJ J) := by
        rw [smul_sub, smul_smul]
      rw [heq]; exact hloew.smul (by linarith)
    have hsmul : Mν • projJ J ≤ ((1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) • projJ J := by
      rw [Matrix.le_iff]
      have heq : ((1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) • projJ J - Mν • projJ J =
          ((1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar) - Mν) • projJ J := by
        rw [← sub_smul]
      rw [heq]
      exact (posSemidef_projJ hJ).smul (sub_nonneg.mpr hcond)
    exact hsmul.trans hloew'
  have hD_le_H : D ≤ (1 + ε) • hessHEps c ε μ ν vStar := hD_le_proj.trans hproj_le_H
  have hG_eq := gradCov_eq_at_minimizer c hε.ne' μ hν hν_sum hc_meas hgrad
  rw [Matrix.le_iff] at hD_le_H ⊢
  have heq : hessHEps c ε μ ν vStar - gradCov c ε μ ν vStar =
      (1 + ε) • hessHEps c ε μ ν vStar - D := by
    rw [hG_eq]; dsimp only [D]; rw [add_smul, one_smul]; abel
  rwa [heq]

/-- Conditional form of `prop:keystone` under `\eqref{eq:condeps}` together with the lower bound
`min(ν)/ε ≤ orthLambdaMin (∇² H_ε(v*))` (which is falsely claimed unconditionally in
`\eqref{eq:boundlambdamin}`). -/
theorem gradCov_le_hessHEps_of_condeps {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0)
    (hcondeps :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      let mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
      let Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
      ε * (Mν - mν) ≤ mν)
    (hlambdamin :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      let mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
      mν / ε ≤ orthLambdaMin (hessHEps c ε μ ν vStar)) :
    gradCov c ε μ ν vStar ≤ hessHEps c ε μ ν vStar := by
  have hJ : 0 < J := fin_pos_of_sum_eq_one_sc hν_sum
  set mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  refine gradCov_le_hessHEps_of_max_nu_le c hε μ hν hν_sum hc_meas hgrad ?_
  calc Mν ≤ ((1 + ε) * mν) / ε := (le_div_iff₀ hε).mpr (by linarith)
    _ = (1 + ε) * (mν / ε) := by ring
    _ ≤ (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar) :=
        mul_le_mul_of_nonneg_left hlambdamin (by linarith)

/-- **Keystone eigenvalue lower bound (`\eqref{ineq:eiglower}`)**: at a minimizer `v*`, if
`2 ≤ J`, `0 < orthLambdaMin (G_ε(v*))`, and `max(ν) ≤ (1 + ε) orthLambdaMin (∇² H_ε(v*))`, then
`1 ≤ orthLambdaMin (Γ_ε(v*))`. -/
theorem one_le_orthLambdaMin_gammaMatrix_at_minimizer {X : Type*} [MeasurableSpace X] {J : ℕ}
    (hJ2 : 2 ≤ J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X)
    [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hgrad : gradHEps c ε μ ν vStar = 0)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hcond :
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ ν ≤
        (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) :
    1 ≤ orthLambdaMin (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)) :=
  one_le_orthLambdaMin_gammaMatrix hJ2
    (gradCov_posSemidef c ε μ hν hν_sum hc_meas vStar)
    (gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas vStar)
    (gradCov_le_hessHEps_of_max_nu_le c hε μ hν hν_sum hc_meas hgrad hcond)
    hGpos

end KeystoneProperty

end Papers.arxiv_2107_05291
