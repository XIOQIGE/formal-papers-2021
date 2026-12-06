module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829v2, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2103_05829.Algorithm

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.SplitIfs

/-!
# Counterexamples for Algorithmic and Local-Rate Statement Discrepancies

Concrete smooth Euclidean counterexamples documenting three statement discrepancies in Xin-long
Luo and Hang Xiao, *Generalized Continuation Newton Methods and the Trust-Region Updating Strategy
for the Underdetermined System* (`arXiv:2103.05829v2`), proved under standard Lean axioms:

1. **Nested Jacobian refresh on rejected steps (`alg1LiteralIter`)**: on a smooth rational
   underdetermined system `F : ℝ² → ℝ¹` satisfying existence of a zero, global Lipschitz continuity
   of `fderiv ℝ F`, and a global positive lower bound on `rowMinSingularValue`, the literal loop
   `alg1LiteralIter` freezes its Jacobian on an accepted step and then rejects every subsequent
   step without refreshing the stale Jacobian, driving `Δt_k → 0` and stalling at a positive
   residual norm.
2. **Pre-fixed zero on an underdetermined solution manifold**: on `F : ℝ² → ℝ¹` with a
   one-dimensional zero set, every closed ball around a pre-selected zero `xStar` contains initial
   points `x0` with `F x0 ≠ 0` from which `updjk1Iter`, `exactJacIter`, and `alg1LiteralIter` all
   converge to a distinct zero `xHat ≠ xStar` rather than `xStar`.
3. **Fixed-threshold Jacobian freezing vs. superlinear convergence**: on both `F : ℝ¹ → ℝ¹` and
   `F : ℝ² → ℝ¹` with quadratic nonlinearity, every ball around `xStar = 0` contains initial points
   along which `|1 - ρ_k| ≤ η_1` holds at every iteration, permanently freezing `J_k = J(x_0)` in
   `updjk1Iter` and `alg1LiteralIter` so the iteration reduces to a chord method with strictly
   positive asymptotic error ratio and does not converge Q-superlinearly.

## Main declarations

* Rejected-frozen step stagnation of `alg1LiteralIter` (`m = 1 < n = 2`):
  `Papers.arxiv_2103_05829.exists_alg1Literal_not_dt_bounded_and_liminf_pos`.
* Non-convergence to a pre-fixed zero on an underdetermined manifold (`m = 1 < n = 2`):
  `Papers.arxiv_2103_05829.exists_underdetermined_not_tendsto_prefixed_zero`.
* Chord-method asymptotic error ratio under fixed-threshold Jacobian freezing (`m = n = 1` and
  `m = 1 < n = 2`):
  `Papers.arxiv_2103_05829.exists_square_updjk1_not_superlinear`,
  `Papers.arxiv_2103_05829.exists_underdetermined_updjk1_not_superlinear`.

## Source correspondence

`ptctrunle_R1.tex` (Sections 2.4 and 3):
* Algorithm 1, Eq. (28), Lemma 2, Theorem 3.1 (`ptctrunle_R1.tex:620--624,658--723,787--893`):
  `exists_alg1Literal_not_dt_bounded_and_liminf_pos`.
* Lemma 3, Lemma 4, Theorem 3.2 (`ptctrunle_R1.tex:952--960,1050--1058,1176--1184`):
  `exists_underdetermined_not_tendsto_prefixed_zero`.
* Eq. (28), Algorithm 1, Theorem 3.2 (`ptctrunle_R1.tex:620--624,688,1176--1184`):
  `exists_square_updjk1_not_superlinear`, `exists_underdetermined_updjk1_not_superlinear`.

## Formalization notes

1. In Algorithm 1 (`ptctrunle_R1.tex:682--695`), the Jacobian refresh test `|1 - ρ_k| > η_1` is
   placed inside `if (flag_success_trialstep == 1)`, whereas Eq. (28) (`ptctrunle_R1.tex:620--624`)
   updates `J_{k+1} = J(x_{k+1})` unconditionally whenever `|1 - ρ_k| > η_1`. Under the nested
   test (`alg1LiteralIter`), a rejected step using a frozen Jacobian never refreshes `J_k`, allowing
   `Δt_k → 0` and `liminf_{k → ∞} ‖F(x_k)‖ > 0` under all assumptions of Lemma 2 and Theorem 3.1.
2. In Lemma 3, Lemma 4, and Theorem 3.2 (`ptctrunle_R1.tex:952--960,1050--1058,1176--1184`), fixing
   a zero `x^*` in advance on an underdetermined system (`m < n`) overlooks nearby zeros on the
   `(n - m)`-dimensional solution manifold `F^{-1}(0)`: trajectories starting arbitrarily close to
   `x^*` converge to an adjacent zero `\hat{x} ≠ x^*`.
3. Under the fixed-threshold rule Eq. (28) (`η_1 > 0`), once iterates enter a small neighborhood of
   `x^*`, `|1 - ρ_k| ≤ η_1` can hold for all subsequent iterations so the Jacobian remains frozen at
   `J(x_0)` and the error ratio converges to a positive limit rather than `0` (Q-linear rather than
   Q-superlinear convergence in Theorem 3.2).
-/

public section

namespace Papers.arxiv_2103_05829

open Filter InnerProductSpace Module
open scoped InnerProductSpace Topology

/-! ### Rank-One Scalar-Codomain Operator Helpers -/

section RankOneHelpers

private noncomputable abbrev e10 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = x i :=
  rfl

private lemma norm_smul_single_one {n : ℕ} (i : Fin n) (c : ℝ) :
    ‖c • EuclideanSpace.single i (1 : ℝ)‖ = |c| := by
  have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [norm_smul, Real.norm_eq_abs, h1, mul_one]

private lemma norm_smul_e10 (c : ℝ) : ‖c • e10‖ = |c| :=
  norm_smul_single_one 0 c

private lemma smul_e10_eq_zero_iff (c : ℝ) : c • e10 = 0 ↔ c = 0 := by
  rw [← norm_eq_zero, norm_smul_e10, abs_eq_zero]

private lemma inner_single_one_left {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := by
  simp [EuclideanSpace.single, PiLp.inner_apply]

private lemma eq_apply_zero_smul_e10 (y : EuclideanSpace ℝ (Fin 1)) : y = y 0 • e10 := by
  ext i; fin_cases i; simp [e10, EuclideanSpace.single]

private noncomputable def rankOneCLM {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (innerSL ℝ g).smulRight e10

private lemma rankOneCLM_apply {n : ℕ} (g v : EuclideanSpace ℝ (Fin n)) :
    rankOneCLM g v = ⟪g, v⟫_ℝ • e10 :=
  rfl

private lemma opNorm_rankOneCLM_sub_le {n : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin n)) :
    ‖rankOneCLM g₁ - rankOneCLM g₂‖ ≤ ‖g₁ - g₂‖ := by
  have hsub : rankOneCLM g₁ - rankOneCLM g₂ = rankOneCLM (g₁ - g₂) := by
    ext v i; simp [rankOneCLM_apply, inner_sub_left, sub_smul]
  rw [hsub]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [rankOneCLM_apply, norm_smul_e10]
  exact abs_real_inner_le_norm (g₁ - g₂) v

private lemma rowMinSingularValue_rankOneCLM {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    rowMinSingularValue (rankOneCLM g) = ‖g‖ := by
  rcases eq_or_ne g 0 with rfl | hg
  · have hz : rankOneCLM (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
      ext v i; simp [rankOneCLM_apply]
    rw [hz, norm_zero, rowMinSingularValue_def]; simp
  · set J := rankOneCLM g
    have hg_sq : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    have hJ_ne : J ≠ 0 := fun h0 ↦ hg_sq <| by
      simpa [J, rankOneCLM_apply, real_inner_self_eq_norm_sq, zero_apply, smul_e10_eq_zero_iff]
        using DFunLike.congr_fun h0 g
    have hsurj : LinearMap.range J.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr fun y ↦
      ⟨(y 0 / ‖g‖ ^ 2) • g, by
        change J ((y 0 / ‖g‖ ^ 2) • g) = y
        rw [rankOneCLM_apply, inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hg_sq, ← eq_apply_zero_smul_e10 y]⟩
    have hrank : Module.finrank ℝ (LinearMap.range J.toLinearMap) = 1 := by
      rw [hsurj, finrank_top, finrank_euclideanSpace_fin]
    obtain ⟨v, hv_orth, hv_norm, hv_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hJ_ne
    have hz_ker : v - (⟪g, v⟫_ℝ / ‖g‖ ^ 2) • g ∈ LinearMap.ker J.toLinearMap := by
      rw [LinearMap.mem_ker]
      change J (v - (⟪g, v⟫_ℝ / ‖g‖ ^ 2) • g) = 0
      rw [map_sub, map_smul, rankOneCLM_apply, rankOneCLM_apply, real_inner_self_eq_norm_sq,
        smul_smul, div_mul_cancel₀ _ hg_sq, sub_self]
    have hinner0 := (Submodule.mem_orthogonal (LinearMap.ker J.toLinearMap) v).mp hv_orth _ hz_ker
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hv_norm, one_pow] at hinner0
    have habs_eq : |⟪g, v⟫_ℝ| = ‖g‖ := (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg g)).mp <| by
      rw [sq_abs]; field_simp [hg_sq] at hinner0; linarith
    have hsmv : J.smallestNonzeroSingularValue = rowMinSingularValue J := by
      rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, hrank]
      simp [rowMinSingularValue_def]
    rw [← hsmv, ← hv_eq, rankOneCLM_apply, norm_smul_e10, habs_eq]

private lemma newtonStep_rankOneCLM {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) (c : ℝ) :
    newtonStep (rankOneCLM g) (c • e10) = -(c / ‖g‖ ^ 2) • g := by
  set J := rankOneCLM g
  have hg_sq : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hJs : J ((c / ‖g‖ ^ 2) • g) = c • e10 := by
    rw [rankOneCLM_apply, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hg_sq]
  have hls : J.IsLeastSquaresSol (c • e10) ((c / ‖g‖ ^ 2) • g) := fun w ↦ by
    rw [hJs, sub_self, norm_zero]; exact norm_nonneg _
  have horth : (c / ‖g‖ ^ 2) • g ∈ (LinearMap.ker J.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu0 : ⟪g, u⟫_ℝ = 0 := (smul_e10_eq_zero_iff ⟪g, u⟫_ℝ).mp (LinearMap.mem_ker.mp hu)
    rw [inner_smul_right, real_inner_comm, hu0, mul_zero]
  rw [newtonStep_def, clmMoorePenrose_apply,
    ← J.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal hls horth, neg_smul]

private lemma gcnmStep_rankOneCLM {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    (dt c : ℝ) :
    gcnmStep dt (rankOneCLM g) (c • e10) = -((dt / (1 + dt)) * (c / ‖g‖ ^ 2)) • g := by
  rw [gcnmStep_def, newtonStep_rankOneCLM hg c, smul_smul, mul_neg, neg_smul]

private noncomputable def dtDoublingSeq (k : ℕ) : ℝ := 2 ^ k * (1 / 100)

private lemma dtDoublingSeq_pos (k : ℕ) : 0 < dtDoublingSeq k := by
  dsimp [dtDoublingSeq]; positivity

private lemma dtDoublingSeq_ge_init (k : ℕ) : 1 / 100 ≤ dtDoublingSeq k := by
  dsimp [dtDoublingSeq]
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]

private lemma tendsto_dtDoublingSeq_ratio :
    Tendsto (fun k ↦ dtDoublingSeq k / (1 + dtDoublingSeq k)) atTop (𝓝 1) := by
  have hgeom : Tendsto (fun k : ℕ ↦ 100 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 100
  have hsub : Tendsto (fun k ↦ 1 - dtDoublingSeq k / (1 + dtDoublingSeq k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hgeom
    · have hdt := dtDoublingSeq_pos k
      linarith [(div_le_one (by linarith : 0 < 1 + dtDoublingSeq k)).mpr (by linarith)]
    · have hdt := dtDoublingSeq_pos k
      have h1dt : 0 < 1 + dtDoublingSeq k := by linarith
      have hrew : 1 - dtDoublingSeq k / (1 + dtDoublingSeq k) = 1 / (1 + dtDoublingSeq k) := by
        field_simp [h1dt.ne']; ring
      rw [hrew, div_le_iff₀ h1dt]
      have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hnn : (0 : ℝ) ≤ 100 * (1 / 2 : ℝ) ^ k := by positivity
      dsimp [dtDoublingSeq]; nlinarith
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  rw [sub_zero] at h1
  exact h1.congr fun k ↦ by ring

end RankOneHelpers

/-! ### Discrepancy 1: Nested Jacobian Refresh Stagnation (`alg1LiteralIter`, `m = 1 < n = 2`) -/

section RejectedFrozenCounterexample

private noncomputable def ratCurve (v : ℝ) : ℝ := 10 * v / (1 + v ^ 2)
private noncomputable def ratCurveDeriv (v : ℝ) : ℝ := 10 * (1 - v ^ 2) / (1 + v ^ 2) ^ 2

private lemma hasDerivAt_ratCurve (v : ℝ) : HasDerivAt ratCurve (ratCurveDeriv v) v := by
  have hpos : 0 < 1 + v ^ 2 := by positivity
  have h : HasDerivAt ratCurve
      ((10 * 1 * (1 + v ^ 2) - 10 * v * (((2 : ℕ) : ℝ) * v ^ (2 - 1))) / (1 + v ^ 2) ^ 2) v :=
    ((hasDerivAt_id' v).const_mul (10 : ℝ)).div ((hasDerivAt_pow 2 v).const_add (1 : ℝ)) hpos.ne'
  have heq : (10 * 1 * (1 + v ^ 2) - 10 * v * (((2 : ℕ) : ℝ) * v ^ (2 - 1))) /
      (1 + v ^ 2) ^ 2 = ratCurveDeriv v := by
    rw [ratCurveDeriv]; ring
  rwa [heq] at h

private lemma abs_ratCurveDeriv_sub_le (a b : ℝ) :
    |ratCurveDeriv a - ratCurveDeriv b| ≤ 30 * |a - b| := by
  have ha : 0 < (1 + a ^ 2) ^ 2 := by positivity
  have hb : 0 < (1 + b ^ 2) ^ 2 := by positivity
  have hden : 0 < (1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2 := mul_pos ha hb
  have hsub : ratCurveDeriv a - ratCurveDeriv b =
      (10 * (b - a) * ((a + b) * (3 + a ^ 2 + b ^ 2 - a ^ 2 * b ^ 2))) /
        ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2) := by
    dsimp [ratCurveDeriv]; field_simp [ha.ne', hb.ne']; ring
  rw [hsub, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul, abs_mul, abs_sub_comm]
  have hab : |a + b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (a + 1 / 2), sq_nonneg (b + 1 / 2), sq_nonneg (a * b)],
     by nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2), sq_nonneg (a * b)]⟩
  have hpoly : |3 + a ^ 2 + b ^ 2 - a ^ 2 * b ^ 2| ≤ 3 * ((1 + a ^ 2) * (1 + b ^ 2)) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)]⟩
  have hprod : |(a + b) * (3 + a ^ 2 + b ^ 2 - a ^ 2 * b ^ 2)| ≤
      3 * ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2) := by
    rw [abs_mul]
    exact (mul_le_mul hab hpoly (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)

private noncomputable def cex1Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  (coordCLM 0 x + ratCurve (coordCLM 1 x)) • e10

private noncomputable def cex1Grad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, ratCurveDeriv (x 1)]

private lemma contDiff_cex1Map : ContDiff ℝ 1 cex1Map :=
  have hrat : ContDiff ℝ 1 ratCurve :=
    (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
      fun v ↦ (by positivity : 0 < 1 + v ^ 2).ne'
  ((coordCLM (0 : Fin 2)).contDiff.add (hrat.comp (coordCLM (1 : Fin 2)).contDiff)).smul
    contDiff_const

private lemma fderiv_cex1Map (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ cex1Map x = rankOneCLM (cex1Grad x) := by
  have h0 := (coordCLM (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (hasDerivAt_ratCurve (coordCLM 1 x)).comp_hasFDerivAt x (coordCLM 1).hasFDerivAt
  have hf : HasFDerivAt cex1Map
      ((coordCLM (0 : Fin 2) + ratCurveDeriv (coordCLM 1 x) • coordCLM 1).smulRight e10) x :=
    (h0.add h1).smul_const e10
  rw [hf.fderiv]
  ext v i
  simp [rankOneCLM_apply, cex1Grad, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma rowMinSingularValue_fderiv_cex1Map (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ rowMinSingularValue (fderiv ℝ cex1Map x) := by
  rw [fderiv_cex1Map, rowMinSingularValue_rankOneCLM]
  simpa [cex1Grad] using PiLp.norm_apply_le (cex1Grad x) 0

private lemma lipschitz_fderiv_cex1Map (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ cex1Map x - fderiv ℝ cex1Map y‖ ≤ 30 * ‖x - y‖ := by
  rw [fderiv_cex1Map, fderiv_cex1Map]
  refine (opNorm_rankOneCLM_sub_le _ _).trans ?_
  have hsq : ‖cex1Grad x - cex1Grad y‖ ^ 2 = (ratCurveDeriv (x 1) - ratCurveDeriv (y 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [cex1Grad, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖cex1Grad x - cex1Grad y‖ = |ratCurveDeriv (x 1) - ratCurveDeriv (y 1)| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [hsq, sq_abs])
  have hcoord : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  exact hnorm.trans_le ((abs_ratCurveDeriv_sub_le (x 1) (y 1)).trans
    (mul_le_mul_of_nonneg_left hcoord (by norm_num)))

private noncomputable def cex1G01 : ℝ := 1000 / 289
private noncomputable def cex1F0 : ℝ := 101 * (13 / 5) * (1 + cex1G01 ^ 2) / cex1G01
private noncomputable def cex1U0 : ℝ := cex1F0 - 75 / 17
private noncomputable def cex1X0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cex1U0, 3 / 5]
private noncomputable def cex1U1 : ℝ := cex1U0 - (13 / 5) / cex1G01
private noncomputable def cex1X1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cex1U1, -2]
private noncomputable def cex1F1 : ℝ := cex1U1 - 4

private lemma cex1Map_x1_eq : cex1Map cex1X1 = cex1F1 • e10 := by
  have hrat1 : ratCurve (-2) = -4 := by dsimp [ratCurve]; norm_num
  have hsub : cex1U1 + -4 = cex1F1 := by dsimp [cex1F1]; ring
  simp [cex1Map, cex1X1, hrat1, hsub]

private lemma cex1F1_pos : 0 < cex1F1 := by
  dsimp [cex1F1, cex1U1, cex1U0, cex1F0, cex1G01]; norm_num

private lemma norm_cex1Map_x1 : ‖cex1Map cex1X1‖ = cex1F1 := by
  rw [cex1Map_x1_eq, norm_smul_e10, abs_of_pos cex1F1_pos]

private lemma cex1_step_zero_updjk1 :
    cex1Map cex1X0 ≠ 0 ∧
    (updjk1Iter cex1Map (fderiv ℝ cex1Map) defaultThresholds cex1X0 1).accepted = true ∧
    (updjk1Iter cex1Map (fderiv ℝ cex1Map) defaultThresholds cex1X0 1).x = cex1X1 ∧
    (updjk1Iter cex1Map (fderiv ℝ cex1Map) defaultThresholds cex1X0 1).dt = 1 / 50 ∧
    (updjk1Iter cex1Map (fderiv ℝ cex1Map) defaultThresholds cex1X0 1).jac =
      fderiv ℝ cex1Map cex1X0 := by
  have hrat0 : ratCurve (3 / 5) = 75 / 17 := by dsimp [ratCurve]; norm_num
  have hratd0 : ratCurveDeriv (3 / 5) = cex1G01 := by dsimp [ratCurveDeriv, cex1G01]; norm_num
  have hFx0 : cex1Map cex1X0 = cex1F0 • e10 := by simp [cex1Map, cex1X0, cex1U0, hrat0]
  have hF0_pos : 0 < cex1F0 := by dsimp [cex1F0, cex1G01]; norm_num
  have hFx0_ne : cex1Map cex1X0 ≠ 0 := by
    rw [hFx0, ne_eq, smul_e10_eq_zero_iff]; exact hF0_pos.ne'
  have hg_ne : cex1Grad cex1X0 ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [cex1Grad] at h0
  have hg_sq : ‖cex1Grad cex1X0‖ ^ 2 = 1 + cex1G01 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [cex1Grad, cex1X0, hratd0, Real.norm_eq_abs, sq_abs]
  have hs0 : gcnmStep (1 / 100) (fderiv ℝ cex1Map cex1X0) (cex1Map cex1X0) =
      -((13 / 5) / cex1G01) • cex1Grad cex1X0 := by
    rw [fderiv_cex1Map, hFx0, gcnmStep_rankOneCLM hg_ne, hg_sq]
    congr 1; dsimp [cex1F0, cex1G01]; norm_num
  have htrial : cex1X0 + gcnmStep (1 / 100) (fderiv ℝ cex1Map cex1X0) (cex1Map cex1X0) =
      cex1X1 := by
    rw [hs0]; ext i; fin_cases i
    · simp [cex1X0, cex1X1, cex1U1, cex1Grad]; ring
    · simp [cex1X0, cex1X1, cex1Grad, hratd0, cex1G01]; norm_num
  have hrho0 : effectiveTrustRatio cex1Map cex1X0 (1 / 100) (fderiv ℝ cex1Map cex1X0) =
      (cex1F0 - cex1F1) / (((1 / 100 : ℝ) / (1 + 1 / 100)) * cex1F0) := by
    rw [effectiveTrustRatio_eq_trustRatio cex1Map cex1X0 (by norm_num) zero_lt_one
      (rowMinSingularValue_fderiv_cex1Map cex1X0), trustRatio_def, htrial, hFx0, norm_smul_e10,
      abs_of_pos hF0_pos, norm_cex1Map_x1]
  set rho0 := effectiveTrustRatio cex1Map cex1X0 (1 / 100) (fderiv ℝ cex1Map cex1X0)
  have hetaA : defaultThresholds.etaA ≤ rho0 := by
    rw [hrho0, defaultThresholds_etaA]; dsimp [cex1F1, cex1U1, cex1U0, cex1F0, cex1G01]; norm_num
  have heta1 : |1 - rho0| ≤ defaultThresholds.eta1 := by
    rw [hrho0, defaultThresholds_eta1]; dsimp [cex1F1, cex1U1, cex1U0, cex1F0, cex1G01]; norm_num
  refine ⟨hFx0_ne, ?_⟩
  rw [updjk1Iter_succ, updjk1Iter_zero, updjk1Step_def]
  simp only [updjk1Init_x, updjk1Init_jac, updjk1Init_dt, defaultThresholds_dt0,
    ite_eq_right hFx0_ne]
  rw [ite_eq_left hetaA]
  refine ⟨rfl, htrial, ?_, ?_⟩
  · rw [updateDt_of_le _ _ _ heta1, defaultThresholds_gamma1]; norm_num
  · rw [updjk1NextJac_def, ite_eq_left heta1]

private lemma cex1_alg1Literal_tail (m : ℕ) :
    let st := alg1LiteralIter cex1Map (fderiv ℝ cex1Map) defaultThresholds cex1X0 (m + 1)
    st.x = cex1X1 ∧
    alg1LiteralEffJac (fderiv ℝ cex1Map) defaultThresholds st = fderiv ℝ cex1Map cex1X0 ∧
    st.dt = (1 / 50) * (1 / 2) ^ m := by
  induction m with
  | zero =>
    obtain ⟨h0_ne, hacc, hx1, hdt1, hjac1⟩ := cex1_step_zero_updjk1
    have hag := alg1LiteralIter_eq_updjk1Iter_of_accepted_before cex1Map (fderiv ℝ cex1Map)
      admissible_defaultThresholds cex1X0 1
      (fun j hj ↦ by interval_cases j; simpa using h0_ne)
      (fun j hj ↦ by interval_cases j; exact hacc)
    exact ⟨hag.1.trans hx1, hag.2.2.2.2.trans hjac1, by rw [hag.2.1, hdt1]; norm_num⟩
  | succ m ih =>
    obtain ⟨hx, hjac, hdt⟩ := ih
    set st := alg1LiteralIter cex1Map (fderiv ℝ cex1Map) defaultThresholds cex1X0 (m + 1)
    have hdir : alg1LiteralEffDir cex1Map (fderiv ℝ cex1Map) defaultThresholds st =
        newtonStep (fderiv ℝ cex1Map cex1X0) (cex1Map cex1X1) := by
      rw [alg1LiteralIter_effDir_eq, hjac, hx]
    have hratd0 : ratCurveDeriv (3 / 5) = cex1G01 := by dsimp [ratCurveDeriv, cex1G01]; norm_num
    have hF1_pos := cex1F1_pos
    have hFx1_ne : cex1Map st.x ≠ 0 := by
      rw [hx, cex1Map_x1_eq, ne_eq, smul_e10_eq_zero_iff]; exact hF1_pos.ne'
    have hnot_stop : ¬(st.flag = true ∧ cex1Map st.x = 0) := fun ⟨_, hz⟩ ↦ hFx1_ne hz
    have hdt_pos : 0 < st.dt := by rw [hdt]; positivity
    have hdt_le : st.dt ≤ 1 / 50 := by
      rw [hdt]; linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := m)]
    set α := st.dt / (1 + st.dt)
    have hα_pos : 0 < α := div_pos hdt_pos (by linarith)
    have hα_le : α ≤ 1 / 51 := by dsimp [α]; rw [div_le_iff₀ (by linarith)]; linarith
    set t := α * (cex1F1 / (1 + cex1G01 ^ 2))
    have ht_pos : 0 < t := by dsimp [t, cex1G01]; positivity
    set Δ := t * cex1G01
    have hΔ_pos : 0 < Δ := by dsimp [Δ, cex1G01]; positivity
    have hΔ_lt : Δ < 6 := by
      have hc_lt : (cex1F1 / (1 + cex1G01 ^ 2)) * cex1G01 < 6 * 51 := by
        dsimp [cex1F1, cex1U1, cex1U0, cex1F0, cex1G01]; norm_num
      have hΔ_eq : Δ = α * ((cex1F1 / (1 + cex1G01 ^ 2)) * cex1G01) := by dsimp [Δ, t]; ring
      have h1 := mul_le_mul_of_nonneg_right hα_le
        (by dsimp [cex1G01]; positivity : 0 ≤ (cex1F1 / (1 + cex1G01 ^ 2)) * cex1G01)
      linarith
    have hg_ne : cex1Grad cex1X0 ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [cex1Grad] at h0
    have hg_sq : ‖cex1Grad cex1X0‖ ^ 2 = 1 + cex1G01 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [cex1Grad, cex1X0, hratd0, Real.norm_eq_abs, sq_abs]
    have hs_eq : α • alg1LiteralEffDir cex1Map (fderiv ℝ cex1Map) defaultThresholds st =
        -t • cex1Grad cex1X0 := by
      rw [hdir, fderiv_cex1Map, cex1Map_x1_eq, newtonStep_rankOneCLM hg_ne, hg_sq,
        smul_smul, mul_neg, neg_smul]
    set xTrial := st.x + α • alg1LiteralEffDir cex1Map (fderiv ℝ cex1Map) defaultThresholds st
    have hxTrial_val : cex1Map xTrial = (cex1U1 - t + ratCurve (-2 - Δ)) • e10 := by
      have hxT : xTrial = cex1X1 + (-t • cex1Grad cex1X0) := by dsimp [xTrial]; rw [hx, hs_eq]
      have h0 : xTrial 0 = cex1U1 - t := by rw [hxT]; simp [cex1X1, cex1Grad]; ring
      have h1 : xTrial 1 = -2 - Δ := by
        have hx01 : cex1X0 1 = 3 / 5 := rfl
        rw [hxT]
        simp only [cex1X1, cex1Grad, hx01, hratd0, Δ, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      simp [cex1Map, h0, h1]
    have hy_gt : cex1F1 < cex1U1 - t + ratCurve (-2 - Δ) := by
      have hden_pos : 0 < 5 + 4 * Δ + Δ ^ 2 := by positivity
      have hdiff : (cex1U1 - t + ratCurve (-2 - Δ)) - cex1F1 =
          Δ * (4555 + Δ * (2844 - 289 * Δ)) / (1000 * (5 + 4 * Δ + Δ ^ 2)) := by
        have ht_rel : t = (289 / 1000) * Δ := by dsimp [Δ, cex1G01]; ring
        have hden2 : 1 + (-2 - Δ) ^ 2 = 5 + 4 * Δ + Δ ^ 2 := by ring
        dsimp [ratCurve, cex1F1]; rw [hden2, ht_rel]; field_simp [hden_pos.ne']; ring
      have hquot_pos : 0 < (cex1U1 - t + ratCurve (-2 - Δ)) - cex1F1 := by
        rw [hdiff]; exact div_pos (mul_pos hΔ_pos (by nlinarith)) (by positivity)
      linarith
    have hnorm_lt : ‖cex1Map st.x‖ < ‖cex1Map xTrial‖ := by
      rw [hx, norm_cex1Map_x1, hxTrial_val, norm_smul_e10, abs_of_pos (hF1_pos.trans hy_gt)]
      exact hy_gt
    rw [alg1LiteralIter_succ, alg1LiteralStep_def, ite_eq_right hnot_stop]
    dsimp only
    set rhoNew :=
      if ‖cex1Map st.x‖ <
          ‖cex1Map st.x + alg1LiteralEffJac (fderiv ℝ cex1Map) defaultThresholds st
            ((st.dt / (1 + st.dt)) •
              alg1LiteralEffDir cex1Map (fderiv ℝ cex1Map) defaultThresholds st)‖
        then (-1 : ℝ)
        else (‖cex1Map st.x‖ - ‖cex1Map xTrial‖) / ((st.dt / (1 + st.dt)) * ‖cex1Map st.x‖)
    have hrho_neg : rhoNew < 0 := by
      dsimp only [rhoNew]; split_ifs
      · norm_num
      · exact div_neg_of_neg_of_pos (by linarith) (mul_pos hα_pos (norm_pos_iff.mpr hFx1_ne))
    have hnot_acc : ¬(defaultThresholds.etaA ≤ rhoNew) := by
      rw [defaultThresholds_etaA]; linarith
    rw [ite_eq_right hnot_acc]
    refine ⟨hx, by rw [alg1LiteralEffJac_def, ite_eq_right (by simp), hjac], ?_⟩
    have habs_ge : defaultThresholds.eta2 ≤ |1 - rhoNew| := by
      rw [defaultThresholds_eta2]; exact le_trans (by linarith) (le_abs_self _)
    rw [updateDt_of_ge _ _ _ admissible_defaultThresholds.eta1_lt_eta2 habs_ge,
      defaultThresholds_gamma2, hdt]
    ring

private lemma tendsto_cex1_alg1Literal_dt :
    Tendsto (fun k ↦ (alg1LiteralIter cex1Map (fderiv ℝ cex1Map) defaultThresholds cex1X0 k).dt)
      atTop (𝓝 0) := by
  have hgeom : Tendsto (fun m : ℕ ↦ (1 / 50 : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (1 / 50 : ℝ)
  exact (tendsto_add_atTop_iff_nat 1).mp (hgeom.congr fun m ↦ ((cex1_alg1Literal_tail m).2.2).symm)

/-- On an underdetermined smooth rational map `F : ℝ² → ℝ¹` admitting a zero `xStar`, globally
Lipschitz `fderiv ℝ F`, and a global positive lower bound on `rowMinSingularValue` (both pointwise
and along all effective Jacobians), the literal loop `alg1LiteralIter` under `defaultThresholds`
drives `Δt_k → 0` (admitting no positive uniform lower bound) and stalls at a constant positive
residual norm with positive `liminf`. -/
theorem exists_alg1Literal_not_dt_bounded_and_liminf_pos :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (xStar x0 : EuclideanSpace ℝ (Fin 2)) (L cσ : ℝ),
      ContDiff ℝ 1 F ∧ F xStar = 0 ∧ 0 < L ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧ 0 < cσ ∧
      (∀ x, cσ ≤ rowMinSingularValue (fderiv ℝ F x)) ∧
      (∀ k, cσ ≤ rowMinSingularValue (alg1LiteralEffJac (fderiv ℝ F) defaultThresholds
        (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k))) ∧
      Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).dt)
        atTop (𝓝 0) ∧
      (¬∃ δ > 0, ∀ k, defaultThresholds.gamma2 * δ ≤
        (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).dt) ∧
      (∃ c > 0, ∀ k ≥ 1,
        ‖F (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x‖ = c) ∧
      0 < Filter.liminf (fun k ↦
        ‖F (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x‖) atTop := by
  refine ⟨cex1Map, 0, cex1X0, 30, 1, contDiff_cex1Map, by simp [cex1Map, ratCurve], by norm_num,
    lipschitz_fderiv_cex1Map, zero_lt_one, rowMinSingularValue_fderiv_cex1Map, ?_,
    tendsto_cex1_alg1Literal_dt, ?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      rw [alg1LiteralIter_zero, alg1LiteralEffJac_def]
      split_ifs <;> simpa using rowMinSingularValue_fderiv_cex1Map cex1X0
    | succ m =>
      rw [(cex1_alg1Literal_tail m).2.1]; exact rowMinSingularValue_fderiv_cex1Map cex1X0
  · rintro ⟨δ, hδ, hbound⟩
    have hle0 := ge_of_tendsto tendsto_cex1_alg1Literal_dt (Eventually.of_forall hbound)
    rw [defaultThresholds_gamma2] at hle0; linarith
  · refine ⟨cex1F1, cex1F1_pos, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [(cex1_alg1Literal_tail m).1, norm_cex1Map_x1]
  · have hev : (fun k ↦ ‖cex1Map (alg1LiteralIter cex1Map (fderiv ℝ cex1Map)
        defaultThresholds cex1X0 k).x‖) =ᶠ[atTop] fun _ ↦ cex1F1 :=
      eventually_atTop.mpr ⟨1, fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
        dsimp only
        rw [(cex1_alg1Literal_tail m).1, norm_cex1Map_x1]⟩
    rw [(tendsto_const_nhds.congr' hev.symm).liminf_eq]
    exact cex1F1_pos

end RejectedFrozenCounterexample

/-! ### Discrepancy 2: Underdetermined Zero-Manifold Non-Convergence (`m = 1 < n = 2`) -/

section UnderdeterminedZeroManifold

private noncomputable abbrev e20 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def cex2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  rankOneCLM e20

private lemma cex2CLM_apply (x : EuclideanSpace ℝ (Fin 2)) : cex2CLM x = x 0 • e10 := by
  change rankOneCLM e20 x = x 0 • e10
  rw [rankOneCLM_apply, inner_single_one_left]

private noncomputable def cex2U (r : ℝ) : ℕ → ℝ
  | 0 => r / 2
  | k + 1 => (1 / (1 + dtDoublingSeq k)) * cex2U r k

private lemma cex2U_pos {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 < cex2U r k := by
  induction k with
  | zero => dsimp [cex2U]; linarith
  | succ k ih =>
    dsimp [cex2U]; exact mul_pos (div_pos zero_lt_one (by linarith [dtDoublingSeq_pos k])) ih

private lemma tendsto_cex2U_zero {r : ℝ} (hr : 0 < r) : Tendsto (cex2U r) atTop (𝓝 0) := by
  have hle : ∀ k, cex2U r k ≤ (100 / 101 : ℝ) ^ k * (r / 2) := fun k ↦ by
    induction k with
    | zero => simp [cex2U]
    | succ k ih =>
      dsimp [cex2U]
      have hfac : 1 / (1 + dtDoublingSeq k) ≤ 100 / 101 := by
        rw [div_le_iff₀ (by linarith [dtDoublingSeq_ge_init k])]
        linarith [dtDoublingSeq_ge_init k]
      exact (mul_le_mul hfac ih (cex2U_pos hr k).le (by norm_num)).trans_eq
        (by rw [pow_succ', mul_assoc])
  have hgeom : Tendsto (fun k : ℕ ↦ (100 / 101 : ℝ) ^ k * (r / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 100 / 101)
      (by norm_num)).mul_const (r / 2)
  exact squeeze_zero (fun k ↦ (cex2U_pos hr k).le) hle hgeom

private noncomputable def cex2Pt (r : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![cex2U r k, r / 2]

private lemma cex2_trajectories {r : ℝ} (hr : 0 < r) (k : ℕ) :
    let x0 := cex2Pt r 0
    (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).x = cex2Pt r k ∧
    (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).jac = cex2CLM ∧
    (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).dt = dtDoublingSeq k ∧
    (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 (k + 1)).accepted = true ∧
    (exactJacIter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).x = cex2Pt r k ∧
    (exactJacIter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).dt =
      dtDoublingSeq k := by
  have he20_ne : e20 ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [e20, EuclideanSpace.single] at h0
  have he20_norm : ‖e20‖ = 1 := by simp [e20]
  have hsv : 1 ≤ rowMinSingularValue cex2CLM := by
    rw [cex2CLM, rowMinSingularValue_rankOneCLM, he20_norm]
  have hstep_calc : ∀ j : ℕ,
      cex2CLM (cex2Pt r j) ≠ 0 ∧
      cex2Pt r j + gcnmStep (dtDoublingSeq j) cex2CLM (cex2CLM (cex2Pt r j)) = cex2Pt r (j + 1) ∧
      effectiveTrustRatio (⇑cex2CLM) (cex2Pt r j) (dtDoublingSeq j) cex2CLM = 1 := fun j ↦ by
    have hu_pos := cex2U_pos hr j
    have hu1_pos := cex2U_pos hr (j + 1)
    have hdt_pos := dtDoublingSeq_pos j
    have h1dt : 0 < 1 + dtDoublingSeq j := by linarith
    have hFx : cex2CLM (cex2Pt r j) = cex2U r j • e10 := cex2CLM_apply _
    have hFx1 : cex2CLM (cex2Pt r (j + 1)) = cex2U r (j + 1) • e10 := cex2CLM_apply _
    have hFx_ne : cex2CLM (cex2Pt r j) ≠ 0 := by
      rw [hFx, ne_eq, smul_e10_eq_zero_iff]; exact hu_pos.ne'
    have hs : gcnmStep (dtDoublingSeq j) cex2CLM (cex2CLM (cex2Pt r j)) =
        -((dtDoublingSeq j / (1 + dtDoublingSeq j)) * cex2U r j) • e20 := by
      rw [hFx, cex2CLM, gcnmStep_rankOneCLM he20_ne, he20_norm, one_pow, div_one]
    have htrial : cex2Pt r j + gcnmStep (dtDoublingSeq j) cex2CLM (cex2CLM (cex2Pt r j)) =
        cex2Pt r (j + 1) := by
      rw [hs]; ext i; fin_cases i
      · simp [cex2Pt, cex2U, e20, EuclideanSpace.single]; field_simp [h1dt.ne']; ring
      · simp [cex2Pt, e20, EuclideanSpace.single]
    have hrho : effectiveTrustRatio (⇑cex2CLM) (cex2Pt r j) (dtDoublingSeq j) cex2CLM = 1 := by
      rw [effectiveTrustRatio_eq_trustRatio (⇑cex2CLM) (cex2Pt r j) hdt_pos.le zero_lt_one hsv,
        trustRatio_def, htrial, hFx, hFx1, norm_smul_e10, norm_smul_e10,
        abs_of_pos hu_pos, abs_of_pos hu1_pos]
      dsimp [cex2U]; field_simp [h1dt.ne', hdt_pos.ne', hu_pos.ne']; ring
    exact ⟨hFx_ne, htrial, hrho⟩
  have hetaA1 : defaultThresholds.etaA ≤ 1 := by norm_num
  have heta11 : |(1 : ℝ) - 1| ≤ defaultThresholds.eta1 := by norm_num
  have hstate : ∀ m : ℕ,
      (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds (cex2Pt r 0) m).x =
        cex2Pt r m ∧
      (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds (cex2Pt r 0) m).jac =
        cex2CLM ∧
      (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds (cex2Pt r 0) m).dt =
        dtDoublingSeq m ∧
      (exactJacIter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds (cex2Pt r 0) m).x =
        cex2Pt r m ∧
      (exactJacIter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds (cex2Pt r 0) m).dt =
        dtDoublingSeq m := fun m ↦ by
    induction m with
    | zero =>
      exact ⟨by simp, by simp [cex2CLM.fderiv], by simp [dtDoublingSeq], by simp,
        by simp [dtDoublingSeq]⟩
    | succ m ih =>
      obtain ⟨hux, huj, hudt, hex, hedt⟩ := ih
      obtain ⟨hm_ne, htrm, hrhom⟩ := hstep_calc m
      have hdt_next : updateDt defaultThresholds (dtDoublingSeq m) 1 = dtDoublingSeq (m + 1) := by
        rw [updateDt_of_le _ _ _ heta11, defaultThresholds_gamma1]; dsimp [dtDoublingSeq]; ring
      have hu_step :
          updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds (cex2Pt r 0) (m + 1) =
            { x := cex2Pt r (m + 1), jac := cex2CLM, dt := dtDoublingSeq (m + 1),
              rho := 1, accepted := true } := by
        rw [updjk1Iter_succ, updjk1Step_def, hux, huj, hudt, ite_eq_right hm_ne]
        dsimp only
        rw [hrhom, htrm, ite_eq_left hetaA1, hdt_next, updjk1NextJac_def, ite_eq_left heta11]
      have he_step :
          exactJacIter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds (cex2Pt r 0) (m + 1) =
            { x := cex2Pt r (m + 1), dt := dtDoublingSeq (m + 1), rho := 1,
              accepted := true } := by
        rw [exactJacIter_succ, exactJacStep_def, hex, hedt, ite_eq_right hm_ne]
        dsimp only
        rw [cex2CLM.fderiv, hrhom, htrm, ite_eq_left hetaA1, hdt_next]
      exact ⟨by rw [hu_step], by rw [hu_step], by rw [hu_step], by rw [he_step], by rw [he_step]⟩
  obtain ⟨hux, huj, hudt, hex, hedt⟩ := hstate k
  obtain ⟨hk_ne, _, hrhok⟩ := hstep_calc k
  refine ⟨hux, huj, hudt, ?_, hex, hedt⟩
  rw [updjk1Iter_succ, updjk1Step_def, hux, huj, hudt, ite_eq_right hk_ne]
  dsimp only
  rw [hrhok, ite_eq_left hetaA1]

/-- On an underdetermined map `F : ℝ² → ℝ¹` with a pre-fixed zero `xStar`, globally Lipschitz
`fderiv ℝ F`, and a global positive lower bound on `rowMinSingularValue`, every closed ball
`Metric.closedBall xStar r` (`r > 0`) contains an initial point `x0` with `F x0 ≠ 0` from which
`updjk1Iter`, `exactJacIter`, and `alg1LiteralIter` preserve a nonzero orthogonal coordinate
`r / 2`, converge to a distinct zero `xHat ≠ xStar`, and fail to converge to `xStar`. -/
theorem exists_underdetermined_not_tendsto_prefixed_zero :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (δ L cσ : ℝ),
      ContDiff ℝ 1 F ∧ F xStar = 0 ∧ 0 < δ ∧ 0 < L ∧ 0 < cσ ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧
      (∀ x, cσ ≤ rowMinSingularValue (fderiv ℝ F x)) ∧
      ∀ r > 0, ∃ (x0 xHat : EuclideanSpace ℝ (Fin 2)),
        x0 ∈ Metric.closedBall xStar r ∧ F x0 ≠ 0 ∧ F xHat = 0 ∧ xHat ≠ xStar ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x 1 = r / 2) ∧
        (∀ k, (exactJacIter F (fderiv ℝ F) defaultThresholds x0 k).x 1 = r / 2) ∧
        (∀ k, (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x 1 = r / 2) ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xHat) ∧
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xHat) ∧
        Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xHat) ∧
        ¬Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xStar) ∧
        ¬Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xStar) ∧
        ¬Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xStar) := by
  refine ⟨⇑cex2CLM, 0, 1, 1, 1, cex2CLM.contDiff, map_zero cex2CLM, zero_lt_one, zero_lt_one,
    zero_lt_one, ?_, ?_, ?_⟩
  · intro x y; rw [cex2CLM.fderiv, cex2CLM.fderiv, sub_self, norm_zero]; positivity
  · intro x; rw [cex2CLM.fderiv, cex2CLM, rowMinSingularValue_rankOneCLM]; simp [e20]
  · intro r hr
    let x0 := cex2Pt r 0
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, r / 2]
    have hx0_ball : x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x0‖ ^ 2 ≤ r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [x0, cex2Pt, cex2U, Real.norm_eq_abs, sq_abs]
        dsimp; nlinarith
      exact (sq_le_sq₀ (norm_nonneg x0) hr.le).mp hsq
    have hx0_ne : cex2CLM x0 ≠ 0 := by
      rw [cex2CLM_apply, ne_eq, smul_e10_eq_zero_iff]; dsimp [x0, cex2Pt, cex2U]; linarith
    have hxHat_zero : cex2CLM xHat = 0 := by rw [cex2CLM_apply]; simp [xHat]
    have hxHat_ne : xHat ≠ 0 := fun h ↦ by
      have h1 := congrFun (congrArg WithLp.ofLp h) 1; dsimp [xHat] at h1; linarith
    have hpt_lim : Tendsto (cex2Pt r) atTop (𝓝 xHat) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine (tendsto_cex2U_zero hr).congr fun k ↦ ?_
      have hsub : cex2Pt r k - xHat = cex2U r k • e20 := by
        ext i; fin_cases i <;> simp [cex2Pt, xHat, e20, EuclideanSpace.single]
      rw [hsub, norm_smul_single_one, abs_of_pos (cex2U_pos hr k)]
    have hupd : ∀ k, (updjk1Iter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).x =
        cex2Pt r k := fun k ↦ (cex2_trajectories hr k).1
    have hex : ∀ k, (exactJacIter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).x =
        cex2Pt r k := fun k ↦ (cex2_trajectories hr k).2.2.2.2.1
    have halg : ∀ k, (alg1LiteralIter (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM) defaultThresholds x0 k).x =
        cex2Pt r k := fun k ↦ by
      rw [alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted (⇑cex2CLM) (fderiv ℝ ⇑cex2CLM)
        admissible_defaultThresholds x0 (fun j _ ↦ (cex2_trajectories hr j).2.2.2.1) k, hupd k]
    have hupd_lim := (funext hupd) ▸ hpt_lim
    have hex_lim := (funext hex) ▸ hpt_lim
    have halg_lim := (funext halg) ▸ hpt_lim
    exact ⟨x0, xHat, hx0_ball, hx0_ne, hxHat_zero, hxHat_ne,
      fun k ↦ by rw [hupd k]; rfl, fun k ↦ by rw [hex k]; rfl, fun k ↦ by rw [halg k]; rfl,
      hupd_lim, hex_lim, halg_lim,
      fun h0 ↦ hxHat_ne (tendsto_nhds_unique hupd_lim h0),
      fun h0 ↦ hxHat_ne (tendsto_nhds_unique hex_lim h0),
      fun h0 ↦ hxHat_ne (tendsto_nhds_unique halg_lim h0)⟩

end UnderdeterminedZeroManifold

/-! ### Discrepancy 3: Fixed-Threshold Jacobian Freezing vs. Superlinear Convergence -/

section ChordFreezingCounterexample

private noncomputable abbrev e0d (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def quadMap (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin 1) :=
  (coordCLM 0 x + coordCLM 0 x ^ 2) • e10

private noncomputable def quadGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (1 + 2 * x 0) • e0d d

private lemma contDiff_quadMap (d : ℕ) : ContDiff ℝ 1 (quadMap d) := by
  have hp := (coordCLM (0 : Fin (d + 1))).contDiff (n := 1)
  exact (hp.add (hp.pow 2)).smul contDiff_const

private lemma fderiv_quadMap (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    fderiv ℝ (quadMap d) x = rankOneCLM (quadGrad d x) := by
  have hp := (coordCLM (0 : Fin (d + 1))).hasFDerivAt (x := x)
  have hsq := (hasDerivAt_pow 2 (coordCLM 0 x)).comp_hasFDerivAt x hp
  have hf : HasFDerivAt (quadMap d)
      ((coordCLM 0 + (((2 : ℕ) : ℝ) * coordCLM 0 x ^ (2 - 1)) • coordCLM 0).smulRight e10) x :=
    (hp.add hsq).smul_const e10
  rw [hf.fderiv]
  ext v i
  simp [rankOneCLM_apply, quadGrad, e0d, inner_smul_left, inner_single_one_left]
  ring

private lemma lipschitz_fderiv_quadMap (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖fderiv ℝ (quadMap d) x - fderiv ℝ (quadMap d) y‖ ≤ 2 * ‖x - y‖ := by
  rw [fderiv_quadMap, fderiv_quadMap]
  refine (opNorm_rankOneCLM_sub_le _ _).trans ?_
  have hsub : quadGrad d x - quadGrad d y = (2 * (x 0 - y 0)) • e0d d := by
    dsimp [quadGrad]; rw [← sub_smul]; congr 1; ring
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  rw [hsub, norm_smul_single_one, abs_mul, abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left hcoord zero_le_two

private lemma rowMinSingularValue_fderiv_quadMap_ge (d : ℕ)
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 / 4)) :
    1 / 2 ≤ rowMinSingularValue (fderiv ℝ (quadMap d) x) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hc0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hlow : -1 / 4 ≤ x 0 := by linarith [(abs_le.mp (hc0.trans hx)).1]
  rw [fderiv_quadMap, rowMinSingularValue_rankOneCLM, quadGrad, norm_smul_single_one,
    abs_of_pos (by linarith)]
  linarith

private noncomputable def chordU (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | k + 1 =>
      chordU ε k *
        (1 - (dtDoublingSeq k / (1 + dtDoublingSeq k)) * (1 + chordU ε k) / (1 + 2 * ε))

private lemma chordU_bounds {ε : ℝ} (hε0 : 0 < ε) (k : ℕ) :
    0 < chordU ε k ∧ chordU ε k ≤ ε := by
  induction k with
  | zero => exact ⟨hε0, le_rfl⟩
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih
    have hdt := dtDoublingSeq_pos k
    have hα_pos : 0 < dtDoublingSeq k / (1 + dtDoublingSeq k) := div_pos hdt (by linarith)
    have hα_lt : dtDoublingSeq k / (1 + dtDoublingSeq k) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    have hrat_pos : 0 < (1 + chordU ε k) / (1 + 2 * ε) := div_pos (by linarith) (by linarith)
    have hrat_lt : (1 + chordU ε k) / (1 + 2 * ε) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    have hprod_pos :
        0 < (dtDoublingSeq k / (1 + dtDoublingSeq k)) * (1 + chordU ε k) / (1 + 2 * ε) := by
      rw [mul_div_assoc]; exact mul_pos hα_pos hrat_pos
    have hprod_lt :
        (dtDoublingSeq k / (1 + dtDoublingSeq k)) * (1 + chordU ε k) / (1 + 2 * ε) < 1 := by
      rw [mul_div_assoc]; nlinarith
    dsimp [chordU]
    exact ⟨mul_pos hpos (by linarith), (mul_le_of_le_one_right hpos.le (by linarith)).trans hle⟩

private lemma tendsto_chordU_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    Tendsto (chordU ε) atTop (𝓝 0) := by
  have hgeom_le : ∀ k, chordU ε k ≤ (201 / 202 : ℝ) ^ k * ε := fun k ↦ by
    induction k with
    | zero => simp [chordU]
    | succ k ih =>
      obtain ⟨hpos, hle⟩ := chordU_bounds hε0 k
      have hdt := dtDoublingSeq_ge_init k
      have hα_ge : 1 / 101 ≤ dtDoublingSeq k / (1 + dtDoublingSeq k) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hα_lt : dtDoublingSeq k / (1 + dtDoublingSeq k) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      have hrat_ge : 1 / 2 ≤ (1 + chordU ε k) / (1 + 2 * ε) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hrat_lt : (1 + chordU ε k) / (1 + 2 * ε) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      have hfac_nn :
          0 ≤ 1 - (dtDoublingSeq k / (1 + dtDoublingSeq k)) * (1 + chordU ε k) / (1 + 2 * ε) := by
        rw [mul_div_assoc]; nlinarith
      have hfac_le :
          1 - (dtDoublingSeq k / (1 + dtDoublingSeq k)) * (1 + chordU ε k) / (1 + 2 * ε) ≤
            201 / 202 := by
        rw [mul_div_assoc]
        linarith [mul_le_mul hα_ge hrat_ge (by norm_num) (by positivity)]
      dsimp [chordU]
      exact (mul_le_mul ih hfac_le hfac_nn (by positivity)).trans_eq (by ring)
  have hgeom : Tendsto (fun k : ℕ ↦ (201 / 202 : ℝ) ^ k * ε) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 201 / 202)
      (by norm_num)).mul_const ε
  exact squeeze_zero (fun k ↦ (chordU_bounds hε0 k).1.le) hgeom_le hgeom

private lemma tendsto_chordU_ratio {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    Tendsto (fun k ↦ chordU ε (k + 1) / chordU ε k) atTop (𝓝 (2 * ε / (1 + 2 * ε))) := by
  have h1u : Tendsto (fun k ↦ 1 + chordU ε k) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_chordU_zero hε0 hε1)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_dtDoublingSeq_ratio.mul h1u).div_const (1 + 2 * ε))
  have hval : (1 : ℝ) - 1 * (1 + 0) / (1 + 2 * ε) = 2 * ε / (1 + 2 * ε) := by
    field_simp [(by linarith : (1 : ℝ) + 2 * ε ≠ 0)]; ring
  rw [hval] at hlim
  exact hlim.congr fun k ↦ (mul_div_cancel_left₀ _ (chordU_bounds hε0 k).1.ne').symm

private lemma quadMap_chord_iter (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (k : ℕ) :
    let x0 := ε • e0d d
    (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x =
      chordU ε k • e0d d ∧
    (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).jac =
      fderiv ℝ (quadMap d) x0 ∧
    (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).dt =
      dtDoublingSeq k ∧
    (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 (k + 1)).accepted =
      true := by
  set x0 := ε • e0d d
  have hg0 : quadGrad d x0 = (1 + 2 * ε) • e0d d := by
    simp [quadGrad, x0, e0d, EuclideanSpace.single]
  have hg0_norm : ‖quadGrad d x0‖ = 1 + 2 * ε := by
    rw [hg0, norm_smul_single_one, abs_of_pos (by linarith)]
  have hg0_ne : quadGrad d x0 ≠ 0 := by rw [← norm_ne_zero_iff, hg0_norm]; linarith
  have hsv0 : 1 ≤ rowMinSingularValue (fderiv ℝ (quadMap d) x0) := by
    rw [fderiv_quadMap, rowMinSingularValue_rankOneCLM, hg0_norm]; linarith
  have hstep_calc : ∀ j : ℕ,
      let xj := chordU ε j • e0d d
      quadMap d xj ≠ 0 ∧
      xj + gcnmStep (dtDoublingSeq j) (fderiv ℝ (quadMap d) x0) (quadMap d xj) =
        chordU ε (j + 1) • e0d d ∧
      defaultThresholds.etaA ≤
        effectiveTrustRatio (quadMap d) xj (dtDoublingSeq j) (fderiv ℝ (quadMap d) x0) ∧
      |1 - effectiveTrustRatio (quadMap d) xj (dtDoublingSeq j) (fderiv ℝ (quadMap d) x0)| ≤
        defaultThresholds.eta1 := fun j ↦ by
    obtain ⟨huj_pos, huj_le⟩ := chordU_bounds hε0 j
    obtain ⟨huj1_pos, huj1_le⟩ := chordU_bounds hε0 (j + 1)
    have hdt_pos := dtDoublingSeq_pos j
    have h1dt : 0 < 1 + dtDoublingSeq j := by linarith
    have h12ε : 0 < 1 + 2 * ε := by linarith
    have hFxj : quadMap d (chordU ε j • e0d d) = (chordU ε j + chordU ε j ^ 2) • e10 := by
      simp [quadMap, e0d, EuclideanSpace.single]
    have hFxj1 : quadMap d (chordU ε (j + 1) • e0d d) =
        (chordU ε (j + 1) + chordU ε (j + 1) ^ 2) • e10 := by
      simp [quadMap, e0d, EuclideanSpace.single]
    have hval_pos : 0 < chordU ε j + chordU ε j ^ 2 := by positivity
    have hval1_pos : 0 < chordU ε (j + 1) + chordU ε (j + 1) ^ 2 := by positivity
    have hFxj_ne : quadMap d (chordU ε j • e0d d) ≠ 0 := by
      rw [hFxj, ne_eq, smul_e10_eq_zero_iff]; exact hval_pos.ne'
    have hs : gcnmStep (dtDoublingSeq j) (fderiv ℝ (quadMap d) x0)
        (quadMap d (chordU ε j • e0d d)) =
        -(((dtDoublingSeq j / (1 + dtDoublingSeq j)) *
            (chordU ε j * (1 + chordU ε j) / (1 + 2 * ε)))) • e0d d := by
      rw [fderiv_quadMap, hFxj, gcnmStep_rankOneCLM hg0_ne, hg0_norm, hg0, smul_smul]
      congr 1; field_simp [h12ε.ne']
    have htrial : chordU ε j • e0d d +
        gcnmStep (dtDoublingSeq j) (fderiv ℝ (quadMap d) x0) (quadMap d (chordU ε j • e0d d)) =
        chordU ε (j + 1) • e0d d := by
      rw [hs, ← add_smul]; congr 1; dsimp [chordU]; ring
    have hrho_eq : effectiveTrustRatio (quadMap d) (chordU ε j • e0d d) (dtDoublingSeq j)
        (fderiv ℝ (quadMap d) x0) = (1 + chordU ε j + chordU ε (j + 1)) / (1 + 2 * ε) := by
      rw [effectiveTrustRatio_eq_trustRatio _ _ hdt_pos.le zero_lt_one hsv0, trustRatio_def,
        htrial, hFxj, hFxj1, norm_smul_e10, norm_smul_e10, abs_of_pos hval_pos,
        abs_of_pos hval1_pos]
      have hdiff : chordU ε j - chordU ε (j + 1) =
          (dtDoublingSeq j / (1 + dtDoublingSeq j)) * chordU ε j * (1 + chordU ε j) /
            (1 + 2 * ε) := by dsimp [chordU]; ring
      have hnum : (chordU ε j + chordU ε j ^ 2) - (chordU ε (j + 1) + chordU ε (j + 1) ^ 2) =
          (chordU ε j - chordU ε (j + 1)) * (1 + chordU ε j + chordU ε (j + 1)) := by ring
      have hval_fac : chordU ε j + chordU ε j ^ 2 = chordU ε j * (1 + chordU ε j) := by ring
      rw [hnum, hdiff, hval_fac]
      field_simp [hdt_pos.ne', h1dt.ne', huj_pos.ne', (by linarith : 1 + chordU ε j ≠ 0), h12ε.ne']
    have hetaA : defaultThresholds.etaA ≤
        effectiveTrustRatio (quadMap d) (chordU ε j • e0d d) (dtDoublingSeq j)
          (fderiv ℝ (quadMap d) x0) := by
      rw [hrho_eq, defaultThresholds_etaA, le_div_iff₀ h12ε]; linarith
    have heta1 : |1 - effectiveTrustRatio (quadMap d) (chordU ε j • e0d d) (dtDoublingSeq j)
        (fderiv ℝ (quadMap d) x0)| ≤ defaultThresholds.eta1 := by
      rw [hrho_eq, defaultThresholds_eta1]
      have hsub : 1 - (1 + chordU ε j + chordU ε (j + 1)) / (1 + 2 * ε) =
          (2 * ε - chordU ε j - chordU ε (j + 1)) / (1 + 2 * ε) := by field_simp [h12ε.ne']; ring
      rw [hsub, abs_of_nonneg (div_nonneg (by linarith) h12ε.le), div_le_iff₀ h12ε]; linarith
    exact ⟨hFxj_ne, htrial, hetaA, heta1⟩
  have hstate : ∀ m : ℕ,
      (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 m).x =
        chordU ε m • e0d d ∧
      (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 m).jac =
        fderiv ℝ (quadMap d) x0 ∧
      (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 m).dt =
        dtDoublingSeq m := fun m ↦ by
    induction m with
    | zero => exact ⟨by simp [x0, chordU], by simp, by simp [dtDoublingSeq]⟩
    | succ m ih =>
      obtain ⟨hx, hjac, hdt⟩ := ih
      obtain ⟨hm_ne, htrm, hetaAm, heta1m⟩ := hstep_calc m
      have hst_next :
          updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 (m + 1) =
            { x := chordU ε (m + 1) • e0d d, jac := fderiv ℝ (quadMap d) x0,
              dt := dtDoublingSeq (m + 1),
              rho := effectiveTrustRatio (quadMap d) (chordU ε m • e0d d) (dtDoublingSeq m)
                (fderiv ℝ (quadMap d) x0),
              accepted := true } := by
        rw [updjk1Iter_succ, updjk1Step_def, hx, hjac, hdt, ite_eq_right hm_ne]
        dsimp only
        rw [htrm, ite_eq_left hetaAm, updjk1NextJac_def, ite_eq_left heta1m,
          updateDt_of_le _ _ _ heta1m, defaultThresholds_gamma1]
        congr 1; dsimp [dtDoublingSeq]; ring
      exact ⟨by rw [hst_next], by rw [hst_next], by rw [hst_next]⟩
  obtain ⟨hx, hjac, hdt⟩ := hstate k
  obtain ⟨hk_ne, _, hetaAk, _⟩ := hstep_calc k
  refine ⟨hx, hjac, hdt, ?_⟩
  rw [updjk1Iter_succ, updjk1Step_def, hx, hjac, hdt, ite_eq_right hk_ne]
  dsimp only
  rw [ite_eq_left hetaAk]

private lemma exists_quadMap_updjk1_not_superlinear (d : ℕ) :
    ∃ (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin (d + 1))) (δ L cσ : ℝ),
      ContDiff ℝ 1 F ∧ F xStar = 0 ∧ 0 < δ ∧ 0 < L ∧ 0 < cσ ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x)) ∧
      ∀ r > 0, ∃ (x0 : EuclideanSpace ℝ (Fin (d + 1))) (q : ℝ),
        x0 ∈ Metric.closedBall xStar r ∧ F x0 ≠ 0 ∧ 0 < q ∧ q < 1 ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x ∈
          Metric.closedBall xStar δ) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x ≠ xStar) ∧
        (∀ k, (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x =
          (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).jac = fderiv ℝ F x0) ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦
            ‖(updjk1Iter F (fderiv ℝ F) defaultThresholds x0 (k + 1)).x - xStar‖ /
              ‖(updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x - xStar‖)
          atTop (𝓝 q) ∧
        (∀ xHat, ¬Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x) xHat) ∧
        (∀ xHat, ¬Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x) xHat) := by
  refine ⟨quadMap d, 0, 1 / 4, 2, 1 / 2, contDiff_quadMap d, by simp [quadMap],
    by norm_num, zero_lt_two, by norm_num, lipschitz_fderiv_quadMap d,
    fun x hx ↦ rowMinSingularValue_fderiv_quadMap_ge d hx, ?_⟩
  intro r hr
  let ε := min (r / 2) (1 / 100)
  have hε0 : 0 < ε := lt_min (half_pos hr) (by norm_num)
  have hε_r : ε ≤ r := (min_le_left _ _).trans (by linarith)
  have hε1 : ε ≤ 1 / 100 := min_le_right _ _
  let x0 := ε • e0d d
  let q := 2 * ε / (1 + 2 * ε)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hx0_ball : x0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul_single_one, abs_of_pos hε0]; exact hε_r
  have hx0_ne : quadMap d x0 ≠ 0 := by
    have hval : quadMap d x0 = (ε + ε ^ 2) • e10 := by
      simp [quadMap, x0, e0d, EuclideanSpace.single]
    rw [hval, ne_eq, smul_e10_eq_zero_iff]; positivity
  have hx_eq : ∀ k,
      (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x =
        chordU ε k • e0d d := fun k ↦ (quadMap_chord_iter d hε0 hε1 k).1
  have halg_eq : ∀ k,
      (alg1LiteralIter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x =
        (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x :=
    alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted (quadMap d) (fderiv ℝ (quadMap d))
      admissible_defaultThresholds x0 fun j _ ↦ (quadMap_chord_iter d hε0 hε1 j).2.2.2
  have hx_in_δ : ∀ k,
      (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 / 4) := fun k ↦ by
    obtain ⟨hpos, hle⟩ := chordU_bounds hε0 k
    rw [hx_eq k, Metric.mem_closedBall, dist_zero_right, norm_smul_single_one, abs_of_pos hpos]
    linarith
  have hx_ne : ∀ k,
      (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x ≠ 0 := fun k ↦ by
    rw [hx_eq k, ← norm_ne_zero_iff, norm_smul_single_one, abs_of_pos (chordU_bounds hε0 k).1]
    exact (chordU_bounds hε0 k).1.ne'
  have hx_lim : Tendsto
      (fun k ↦ (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_chordU_zero hε0 hε1).congr fun k ↦ ?_
    rw [hx_eq k, sub_zero, norm_smul_single_one, abs_of_pos (chordU_bounds hε0 k).1]
  have hrat_lim : Tendsto
      (fun k ↦
        ‖(updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 (k + 1)).x - 0‖ /
          ‖(updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x - 0‖)
      atTop (𝓝 q) := by
    refine (tendsto_chordU_ratio hε0 hε1).congr fun k ↦ ?_
    rw [hx_eq (k + 1), hx_eq k, sub_zero, sub_zero, norm_smul_single_one, norm_smul_single_one,
      abs_of_pos (chordU_bounds hε0 (k + 1)).1, abs_of_pos (chordU_bounds hε0 k).1]
  have hnot_sup : ∀ xHat, ¬Optimization.ConvergesQSuperlinearlyTo
      (fun k ↦ (updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x) xHat := by
    intro xHat hsup
    have hxHat0 : xHat = 0 := tendsto_nhds_unique hsup.tendsto hx_lim
    subst hxHat0
    have hzero : Tendsto
        (fun k ↦
          ‖(updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 (k + 1)).x - 0‖ /
            ‖(updjk1Iter (quadMap d) (fderiv ℝ (quadMap d)) defaultThresholds x0 k).x - 0‖)
        atTop (𝓝 0) := by simpa only [dist_eq_norm] using hsup.tendsto_dist_div_zero
    exact hq0.ne' (tendsto_nhds_unique hrat_lim hzero)
  exact ⟨x0, q, hx0_ball, hx0_ne, hq0, hq1, hx_in_δ, hx_ne, halg_eq,
    fun k ↦ (quadMap_chord_iter d hε0 hε1 k).2.1, hx_lim, hrat_lim, hnot_sup,
    fun xHat hsup ↦ hnot_sup xHat ((funext halg_eq) ▸ hsup)⟩

/-- On a square smooth quadratic map `F : ℝ¹ → ℝ¹` with `F xStar = 0`, globally Lipschitz
`fderiv ℝ F`, and a positive lower bound on `rowMinSingularValue` on `Metric.closedBall xStar δ`,
every closed ball `Metric.closedBall xStar r` (`r > 0`) contains an initial point `x0` with
`F x0 ≠ 0` along which `updjk1Iter` and `alg1LiteralIter` permanently freeze `J_k = fderiv ℝ F x0`,
converge to `xStar` with a strictly positive asymptotic error ratio `q ∈ (0, 1)`, and do not
converge Q-superlinearly to any point. -/
theorem exists_square_updjk1_not_superlinear :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 1)) (δ L cσ : ℝ),
      ContDiff ℝ 1 F ∧ F xStar = 0 ∧ 0 < δ ∧ 0 < L ∧ 0 < cσ ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x)) ∧
      ∀ r > 0, ∃ (x0 : EuclideanSpace ℝ (Fin 1)) (q : ℝ),
        x0 ∈ Metric.closedBall xStar r ∧ F x0 ≠ 0 ∧ 0 < q ∧ q < 1 ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x ∈
          Metric.closedBall xStar δ) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x ≠ xStar) ∧
        (∀ k, (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x =
          (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).jac = fderiv ℝ F x0) ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦
            ‖(updjk1Iter F (fderiv ℝ F) defaultThresholds x0 (k + 1)).x - xStar‖ /
              ‖(updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x - xStar‖)
          atTop (𝓝 q) ∧
        (∀ xHat, ¬Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x) xHat) ∧
        (∀ xHat, ¬Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x) xHat) :=
  exists_quadMap_updjk1_not_superlinear 0

/-- On a strictly underdetermined smooth quadratic map `F : ℝ² → ℝ¹` (`m = 1 < n = 2`) with
`F xStar = 0`, globally Lipschitz `fderiv ℝ F`, and a positive lower bound on
`rowMinSingularValue` on `Metric.closedBall xStar δ`, every closed ball `Metric.closedBall xStar r`
(`r > 0`) contains an initial point `x0` with `F x0 ≠ 0` along which `updjk1Iter` and
`alg1LiteralIter` permanently freeze `J_k = fderiv ℝ F x0`, converge to `xStar` with a strictly
positive asymptotic error ratio `q ∈ (0, 1)`, and do not converge Q-superlinearly to any point. -/
theorem exists_underdetermined_updjk1_not_superlinear :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (δ L cσ : ℝ),
      ContDiff ℝ 1 F ∧ F xStar = 0 ∧ 0 < δ ∧ 0 < L ∧ 0 < cσ ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x)) ∧
      ∀ r > 0, ∃ (x0 : EuclideanSpace ℝ (Fin 2)) (q : ℝ),
        x0 ∈ Metric.closedBall xStar r ∧ F x0 ≠ 0 ∧ 0 < q ∧ q < 1 ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x ∈
          Metric.closedBall xStar δ) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x ≠ xStar) ∧
        (∀ k, (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x =
          (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x) ∧
        (∀ k, (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).jac = fderiv ℝ F x0) ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x)
          atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦
            ‖(updjk1Iter F (fderiv ℝ F) defaultThresholds x0 (k + 1)).x - xStar‖ /
              ‖(updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x - xStar‖)
          atTop (𝓝 q) ∧
        (∀ xHat, ¬Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (updjk1Iter F (fderiv ℝ F) defaultThresholds x0 k).x) xHat) ∧
        (∀ xHat, ¬Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) defaultThresholds x0 k).x) xHat) :=
  exists_quadMap_updjk1_not_superlinear 1

end ChordFreezingCounterexample

end Papers.arxiv_2103_05829
