module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.ConstraintTightening

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Section V (Part 2): Iterative Constraint Tightening, Algorithm 1, and Section V Errata

Continuation of `Papers.arxiv_2105_13799.ConstraintTightening` covering forward and backward
iterative tightening, the Algorithm 1 nested Pontryagin ball step, and the Section V non-vacuity
witness and errata counterexamples from Omar J. Faqir and Eric C. Kerrigan, *"Inaccuracy matters:
accounting for solution accuracy in event-triggered nonlinear model predictive control"*
(`arXiv:2105.13799v1`), under standard Lean axioms:

- **Iterative tightening and Algorithm 1 nested Pontryagin ball step**: `upsilonBound`,
  `le_upsilonBound`, `upsilonBound_nonneg`, `forwardIterativeTightening_of_le`,
  `forwardIterativeTightening`, `backwardIterativeTightening_of_le`, `backwardIterativeTightening`,
  `alg1_nested_ball_step`, `alg1_meshNode_nested_ball_step`, and
  `alg1_meshNode_nested_ball_step_unweighted`.
- **Non-vacuity witness and errata counterexamples**: `witness_constraintTightening`,
  `counterexample_ass1_coordinate_order`, `counterexample_lemma1_trigger_cap_theta`,
  `counterexample_th4_constant_beta_jump`, `counterexample_eq49_50_missing_minus_sign`,
  `counterexample_th4_unweighted_xiHat`, `counterexample_th4_missing_M_Lf`, and
  `counterexample_th4_swapped_g_args`.

## Source correspondence

Read against `main.tex` (`arXiv:2105.13799v1`, Section V
`\label{sec:constraintTightening}`, lines 815–882, and `Images/ConstraintTighteningPic.tex`):
- Iterative tightening margins `\label{eq:tight_iter}` and `\label{eq:tight_iter2}` (lines
  818–832): `upsilonBound`, `forwardIterativeTightening`, `backwardIterativeTightening`.
- Algorithm 1 (`\label{alg:MR}`, line 873, `\label{line:BallTight}`): `alg1_nested_ball_step`,
  `alg1_meshNode_nested_ball_step`, `alg1_meshNode_nested_ball_step_unweighted`.
- Figure `\label{fig:ConstraintTighteningExample}` (`Images/ConstraintTighteningPic.tex`) and
  Section V non-vacuity: `witness_constraintTightening`.

## Source discrepancies

1. **Missing weighted norm around `x` in Assumption 1 (`\label{ass:Nonempty}`, line 661)**:
   formalized in `counterexample_ass1_coordinate_order`.
2. **Trigger cap `Δ` instead of `Δ + diagRootInducedNorm p M * thetaHat` in Lemma 1
   (`\label{lemma:ConstraintTightening}`, lines 680–681, 695–696) and Theorem 4
   (`\label{th:tight}`, line 759)**: formalized in `counterexample_lemma1_trigger_cap_theta`.
3. **Constant-`β` omission of active-segment jumps across mesh nodes in Theorem 4
   (`\label{th:tight}`, lines 757–764)**: formalized in `counterexample_th4_constant_beta_jump`.
4. **Missing minus sign on `Upsilon(x̃, T_k)` in `\label{eq:tight_iter}`, `\label{eq:tight_iter2}`,
   and Algorithm 1 (lines 824, 829, 872)**: formalized in
   `counterexample_eq49_50_missing_minus_sign`.
5. **Unweighted `‖ξ̂‖`, omitted `‖M‖_root` on `L_f |T_k|`, and reversed `g(t_k^m, t_{k+1}^m)`
   arguments in Theorem 4 (`\label{th:tight}`, lines 730, 778, 784, 789, 799)**: formalized in
   `counterexample_th4_unweighted_xiHat`, `counterexample_th4_missing_M_Lf`, and
   `counterexample_th4_swapped_g_args`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set
open scoped Pointwise

/-! ### 1. Forward and backward iterative tightening and nested ball step -/

section IterativeTighteningAndAlgorithm1

private lemma continuous_weightedNorm_of_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (M : Fin n → ℝ) :
    Continuous (weightedNorm p M) := by
  refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp))
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuous_const])
    fun i s his hs ↦ ?_
  simp_rw [Finset.sum_insert his]
  exact (continuous_const.mul ((continuous_abs.comp (continuous_apply i)).rpow_const
    (fun _ ↦ Or.inr hp))).add hs

private lemma weightedInfDist_nonneg {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · refine le_csInf (hS.image _) ?_; rintro r ⟨y, _, rfl⟩; exact weightedNorm_nonneg p hM _

private lemma weightedInfDist_le_of_mem {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {S : Set (Fin n → ℝ)} {x y : Fin n → ℝ} (hy : y ∈ S) :
    sInf ((fun z ↦ weightedNorm p M (x - z)) '' S) ≤ weightedNorm p M (x - y) :=
  csInf_le ⟨0, by rintro r ⟨z, _, rfl⟩; exact weightedNorm_nonneg p hM _⟩ ⟨y, hy, rfl⟩

private lemma weightedInfDist_zero_of_mem {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ S) :
    sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) = 0 :=
  le_antisymm ((weightedInfDist_le_of_mem p hM hx).trans_eq (by simp [hp]))
    (weightedInfDist_nonneg p hM S x)

/-- Iterative tightening margin on segment `k`, combining the maximum trajectory increment over
`[mesh.leftNode k, mesh.rightNode k]` with `exactTighteningIncrement`. -/
noncomputable def upsilonBound {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (p : ℝ) (M : Fin n → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (xiHat : Fin n → ℝ)
    (Lx thetaHat vHat Δ : ℝ) (k : Fin K) : ℝ :=
  sSup ((fun t ↦ weightedNorm p M (xTilde t - xTilde (mesh.leftNode k))) ''
    Icc (mesh.leftNode k) (mesh.rightNode k)) +
    exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k

/-- Definitional unfolding of `upsilonBound`. -/
lemma upsilonBound_def {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (p : ℝ)
    (M : Fin n → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ)
    (k : Fin K) :
    upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k =
      sSup ((fun t ↦ weightedNorm p M (xTilde t - xTilde (mesh.leftNode k))) ''
        Icc (mesh.leftNode k) (mesh.rightNode k)) +
        exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k := rfl

/-- Pointwise evaluation of `upsilonBound`. -/
@[simp, grind =]
lemma upsilonBound_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (p : ℝ)
    (M : Fin n → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ)
    (k : Fin K) :
    upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k =
      sSup ((fun t ↦ weightedNorm p M (xTilde t - xTilde (mesh.leftNode k))) ''
        Icc (mesh.leftNode k) (mesh.rightNode k)) +
        exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k := rfl

/-- On any continuous trajectory segment, `upsilonBound` upper-bounds
`weightedNorm p M (xTilde t - xTilde (mesh.leftNode k)) + exactTighteningIncrement ... k`. -/
lemma le_upsilonBound {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 0 ≤ p) (M : Fin n → ℝ) {xTilde : ℝ → (Fin n → ℝ)} (k : Fin K)
    (hcont : ContinuousOn xTilde (Icc (mesh.leftNode k) (mesh.rightNode k)))
    (xiHat : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ)
    {t : ℝ} (ht : t ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) :
    weightedNorm p M (xTilde t - xTilde (mesh.leftNode k)) +
      exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k ≤
      upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k :=
  add_le_add_left (le_csSup (isCompact_Icc.image_of_continuousOn
    ((continuous_weightedNorm_of_nonneg hp M).comp_continuousOn
      (hcont.sub continuousOn_const))).bddAbove ⟨t, ht, rfl⟩) _

/-- Nonnegativity of `upsilonBound` on any continuous trajectory segment. -/
lemma upsilonBound_nonneg {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 0 < p) (M : Fin n → ℝ) {xTilde : ℝ → (Fin n → ℝ)} (k : Fin K)
    (hcont : ContinuousOn xTilde (Icc (mesh.leftNode k) (mesh.rightNode k)))
    (xiHat : Fin n → ℝ) {Lx thetaHat vHat Δ : ℝ} (hM : ∀ i, 0 ≤ M i) (hLx : 0 ≤ Lx)
    (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat) :
    0 ≤ upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k := by
  have hle := le_upsilonBound mesh hp.le M k hcont xiHat Lx thetaHat vHat Δ
    (left_mem_Icc.mpr (mesh.leftNode_le_rightNode k))
  rw [sub_self, weightedNorm_zero hp M, zero_add] at hle
  exact (exactTighteningIncrement_nonneg mesh hp.le hM xiHat Δ hLx htheta hv k).trans hle

/-- Forward iterative tightening propagation under an explicit margin `Υ`. -/
theorem forwardIterativeTightening_of_le {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {xTilde : ℝ → (Fin n → ℝ)}
    {xiHat : Fin n → ℝ} {Lx thetaHat vHat Δ Υ : ℝ} (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat)
    (hv : 0 ≤ vHat) (hΔ : 0 ≤ Δ) {X : Set (Fin n → ℝ)} (hX : ConstraintAssumption X p M thetaHat Δ)
    (k : Fin K) (hΥ : ∀ t ∈ Icc (mesh.leftNode k) (mesh.rightNode k),
      weightedNorm p M (xTilde t - xTilde (mesh.leftNode k)) +
        exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k ≤ Υ)
    (hsd : weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ -Υ) :
    ∀ t ∈ Icc (mesh.leftNode k) (mesh.rightNode k),
      xTilde t ∈ tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (t - t₀)) ∧
      weightedSignedDist p M (tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (t - t₀))) (xTilde t) ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  let r := tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ
  have hs₁_nonneg : 0 ≤ mesh.leftNode k - t₀ := sub_nonneg.mpr (mesh.left_le_leftNode k)
  have hΥ_nonneg : 0 ≤ Υ := by
    have h0 := hΥ (mesh.leftNode k) (left_mem_Icc.mpr (mesh.leftNode_le_rightNode k))
    rw [sub_self, weightedNorm_zero hp_pos M, zero_add] at h0
    exact (exactTighteningIncrement_nonneg
      mesh hp_pos.le hM_nonneg xiHat Δ hLx htheta hv k).trans h0
  have hball : weightedClosedBall p M (xTilde (mesh.leftNode k)) Υ ⊆
      tightenedConstraintSet X p M (r (mesh.leftNode k - t₀)) :=
    weightedClosedBall_subset_of_weightedSignedDist_le_neg hp_pos hM
      (tightenedConstraintSet_closed hX.1 p M _)
      (tightenedConstraintSet_nonempty hX
        (tighteningRadius_le_cap mesh p M xiHat Lx thetaHat vHat Δ _)) hΥ_nonneg hsd
  intro t ht
  exact weightedBall_tightenedConstraintSet_step hp hM_nonneg
    (tighteningRadius_nonneg mesh p hM_nonneg xiHat htheta hv hΔ hs₁_nonneg)
    hΥ_nonneg hball ((add_le_add_right (by
      rw [exactTighteningIncrement_def]
      exact sub_le_sub_right (tighteningRadius_mono mesh hp_pos.le hM_nonneg xiHat Δ hLx htheta hv
        (hs₁_nonneg.trans (sub_le_sub_right ht.1 t₀)) (sub_le_sub_right ht.2 t₀)) _) _).trans
      (hΥ t ht))

/-- Forward iterative tightening propagation across segment `k` using `-upsilonBound`. -/
theorem forwardIterativeTightening {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {xTilde : ℝ → (Fin n → ℝ)} (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) {xiHat : Fin n → ℝ}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : 0 ≤ Δ)
    {X : Set (Fin n → ℝ)} (hX : ConstraintAssumption X p M thetaHat Δ) (k : Fin K)
    (hsd : weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ -upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k) :
    ∀ t ∈ Icc (mesh.leftNode k) (mesh.rightNode k),
      xTilde t ∈ tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (t - t₀)) ∧
      weightedSignedDist p M (tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (t - t₀))) (xTilde t) ≤ 0 :=
  forwardIterativeTightening_of_le mesh hp hM hLx htheta hv hΔ hX k
    (fun _ ht ↦ le_upsilonBound mesh (zero_lt_one.trans_le hp).le M k
      (hxT.continuousOn.mono (mesh.Icc_seg_subset_Icc k)) xiHat Lx thetaHat vHat Δ ht) hsd

/-- Backward iterative tightening propagation under an explicit margin `Υ`. -/
theorem backwardIterativeTightening_of_le {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {xTilde : ℝ → (Fin n → ℝ)}
    {xiHat : Fin n → ℝ} {Lx thetaHat vHat Δ Υ : ℝ} (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat)
    (hv : 0 ≤ vHat) {X : Set (Fin n → ℝ)} (hX : ConstraintAssumption X p M thetaHat Δ) (k : Fin K)
    (hΥ : weightedNorm p M (xTilde (mesh.rightNode k) - xTilde (mesh.leftNode k)) +
      exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k ≤ Υ)
    (hsd : weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.rightNode k - t₀)))
      (xTilde (mesh.rightNode k)) ≤ -Υ) :
    xTilde (mesh.leftNode k) ∈ tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)) ∧
    weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hinc_nonneg : 0 ≤ exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k :=
    exactTighteningIncrement_nonneg mesh hp_pos.le hM_nonneg xiHat Δ hLx htheta hv k
  have hball : weightedClosedBall p M (xTilde (mesh.rightNode k)) Υ ⊆
      tightenedConstraintSet X p M
        (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.rightNode k - t₀)) :=
    weightedClosedBall_subset_of_weightedSignedDist_le_neg hp_pos hM
      (tightenedConstraintSet_closed hX.1 p M _)
      (tightenedConstraintSet_nonempty hX
        (tighteningRadius_le_cap mesh p M xiHat Lx thetaHat vHat Δ _))
      ((add_nonneg (weightedNorm_nonneg p hM_nonneg _) hinc_nonneg).trans hΥ) hsd
  have hleft_S₁ : xTilde (mesh.leftNode k) ∈ tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)) :=
    tightenedConstraintSet_anti X p M
      (tighteningRadius_mono mesh hp_pos.le hM_nonneg xiHat Δ hLx htheta hv
        (sub_nonneg.mpr (mesh.left_le_leftNode k))
        (sub_le_sub_right (mesh.leftNode_le_rightNode k) t₀))
      (hball (by
        rw [mem_weightedClosedBall, weightedNorm_sub_comm]
        exact (le_add_of_nonneg_right hinc_nonneg).trans hΥ))
  exact ⟨hleft_S₁, weightedSignedDist_nonpos_of_mem hp_pos hM_nonneg hleft_S₁⟩

/-- Backward iterative tightening propagation across segment `k` using `-upsilonBound`. -/
theorem backwardIterativeTightening {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {xTilde : ℝ → (Fin n → ℝ)} (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) {xiHat : Fin n → ℝ}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    {X : Set (Fin n → ℝ)} (hX : ConstraintAssumption X p M thetaHat Δ) (k : Fin K)
    (hsd : weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.rightNode k - t₀)))
      (xTilde (mesh.rightNode k)) ≤ -upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k) :
    xTilde (mesh.leftNode k) ∈ tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)) ∧
    weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ 0 :=
  backwardIterativeTightening_of_le mesh hp hM hLx htheta hv hX k
    (le_upsilonBound mesh (zero_lt_one.trans_le hp).le M k
      (hxT.continuousOn.mono (mesh.Icc_seg_subset_Icc k)) xiHat Lx thetaHat vHat Δ
      (right_mem_Icc.mpr (mesh.leftNode_le_rightNode k))) hsd

/-- Nested Pontryagin ball step: membership in
`X.pontryaginDiff (weightedZeroBall p M r + weightedZeroBall p M Υ)` implies
`weightedSignedDist p M (tightenedConstraintSet X p M r) x ≤ -Υ` whenever the complement of
`tightenedConstraintSet X p M r` is nonempty. -/
theorem alg1_nested_ball_step {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {X : Set (Fin n → ℝ)} {r Υ : ℝ} (hΥ : 0 ≤ Υ)
    (hSc : (tightenedConstraintSet X p M r)ᶜ.Nonempty) {x : Fin n → ℝ}
    (hx : x ∈ X.pontryaginDiff (weightedZeroBall p M r + weightedZeroBall p M Υ)) :
    weightedSignedDist p M (tightenedConstraintSet X p M r) x ≤ -Υ := by
  have hx_iter : x ∈ (tightenedConstraintSet X p M r).pontryaginDiff
      (weightedZeroBall p M Υ) := by
    rwa [tightenedConstraintSet_def, ← Set.pontryaginDiff_add_right]
  have hx0 : x ∈ tightenedConstraintSet X p M r := by
    simpa only [add_zero] using
      Set.mem_pontryaginDiff_iff.mp hx_iter 0 (zero_mem_weightedZeroBall hp M hΥ)
  rw [weightedSignedDist_def, weightedInfDist_zero_of_mem hp hM hx0, zero_sub]
  refine neg_le_neg (le_csInf (hSc.image _) ?_)
  rintro _ ⟨z, hz, rfl⟩; by_contra hlt; push Not at hlt
  have hz_mem := (Set.mem_pontryaginDiff_iff.mp hx_iter) (z - x)
    ((mem_weightedZeroBall p M Υ (z - x)).mpr (by rw [weightedNorm_sub_comm]; exact hlt.le))
  rw [add_sub_cancel] at hz_mem; exact hz hz_mem

/-- Mesh-node specialization of `alg1_nested_ball_step` with
`Υ = upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k`. -/
theorem alg1_meshNode_nested_ball_step {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {deg : ℕ}
    {xTilde : ℝ → (Fin n → ℝ)} (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) {xiHat : Fin n → ℝ}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : 0 ≤ Δ)
    {X : Set (Fin n → ℝ)} (hXc : Xᶜ.Nonempty) (k : Fin K)
    (hx : xTilde (mesh.leftNode k) ∈ X.pontryaginDiff
      (weightedZeroBall p M (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ
        (mesh.leftNode k - t₀)) +
      weightedZeroBall p M (upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k))) :
    weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ -upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  exact alg1_nested_ball_step hp_pos hM
    (upsilonBound_nonneg mesh hp_pos M k (hxT.continuousOn.mono (mesh.Icc_seg_subset_Icc k))
      xiHat hM hLx htheta hv)
    (hXc.mono (compl_subset_compl.mpr (tightenedConstraintSet_subset X hp_pos M
      (tighteningRadius_nonneg mesh p hM xiHat htheta hv hΔ
        (sub_nonneg.mpr (mesh.left_le_leftNode k))))))
    hx

/-- Unweighted-margin ball variant (`weightedZeroBall p 1 Υ`) of `alg1_meshNode_nested_ball_step`
when all diagonal weights satisfy `1 ≤ M i`. -/
theorem alg1_meshNode_nested_ball_step_unweighted {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 1 ≤ M i) {deg : ℕ}
    {xTilde : ℝ → (Fin n → ℝ)} (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) {xiHat : Fin n → ℝ}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (htheta : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : 0 ≤ Δ)
    {X : Set (Fin n → ℝ)} (hXc : Xᶜ.Nonempty) (k : Fin K)
    (hx : xTilde (mesh.leftNode k) ∈ X.pontryaginDiff
      (weightedZeroBall p M (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ
        (mesh.leftNode k - t₀)) +
      weightedZeroBall p 1 (upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k))) :
    weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ -upsilonBound mesh p M xTilde xiHat Lx thetaHat vHat Δ k := by
  refine alg1_meshNode_nested_ball_step mesh hp (fun i ↦ zero_le_one.trans (hM i))
    hxT hLx htheta hv hΔ hXc k (Set.pontryaginDiff_anti_right ?_ hx)
  rintro _ ⟨a, ha, b, hb, rfl⟩; refine ⟨a, ha, b, ?_, rfl⟩
  rw [mem_weightedZeroBall, weightedNorm_def] at hb ⊢
  exact (lpNorm_le_weightedLpNorm_of_one_le (zero_lt_one.trans_le hp) hM b).trans hb

end IterativeTighteningAndAlgorithm1

/-! ### 2. Non-vacuity witness and errata counterexamples -/

section WitnessAndCounterexamples

private lemma weightedNorm_two_one_fin1 {M : Fin 1 → ℝ} (hM : M 0 = 1) (v : Fin 1 → ℝ) :
    weightedNorm 2 M v = |v 0| := by
  rw [weightedNorm_def, weightedLpNorm_def, Fin.sum_univ_one, hM, one_mul,
    ← Real.rpow_mul (abs_nonneg _)]; norm_num

private lemma convex_box1 (a b : ℝ) : Convex ℝ {x : Fin 1 → ℝ | x 0 ∈ Icc a b} := by
  rw [convex_iff_add_mem]; intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq, mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have ha : u * a + v * a = a := by linear_combination a * huv
  have hb : u * b + v * b = b := by linear_combination b * huv
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 hu, mul_le_mul_of_nonneg_left hy.1 hv],
    by linarith [mul_le_mul_of_nonneg_left hx.2 hu, mul_le_mul_of_nonneg_left hy.2 hv]⟩

private lemma tightenedConstraintSet_box1 (a b r : ℝ) (hr : 0 ≤ r) :
    tightenedConstraintSet {z : Fin 1 → ℝ | z 0 ∈ Icc a b} 2 ![1] r =
      {z | z 0 ∈ Icc (a + r) (b - r)} := by
  ext z; simp only [mem_tightenedConstraintSet, mem_weightedZeroBall,
    weightedNorm_two_one_fin1 (rfl : (![1] : Fin 1 → ℝ) 0 = 1),
    mem_ofPred_eq, mem_Icc, Pi.add_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ q hq ↦ ⟨?_, ?_⟩⟩
  · have hneg := h ![-r] (by simp [abs_of_nonneg hr])
    simp only [Matrix.cons_val_zero] at hneg; linarith
  · have hpos := h ![r] (by simp [abs_of_nonneg hr])
    simp only [Matrix.cons_val_zero] at hpos; linarith
  · linarith [(abs_le.mp hq).1]
  · linarith [(abs_le.mp hq).2]

private lemma weightedSignedDist_box1_le (a b x₀ m : ℝ) (hm : 0 ≤ m)
    (h1 : a + m ≤ x₀) (h2 : x₀ ≤ b - m) :
    weightedSignedDist 2 ![1] {z : Fin 1 → ℝ | z 0 ∈ Icc a b} ![x₀] ≤ -m := by
  have hmem : (![x₀] : Fin 1 → ℝ) ∈ {z : Fin 1 → ℝ | z 0 ∈ Icc a b} := by
    simp only [mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩
  have hinf1 : sInf ((fun y ↦ weightedNorm 2 (![1] : Fin 1 → ℝ) (![x₀] - y)) ''
      {z : Fin 1 → ℝ | z 0 ∈ Icc a b}) = 0 :=
    weightedInfDist_zero_of_mem (by norm_num) (fun _ ↦ zero_le_one) hmem
  have hcompl : ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ))ᶜ.Nonempty := ⟨![b + 1], by simp⟩
  have hinf2 : m ≤ sInf ((fun y ↦ weightedNorm 2 (![1] : Fin 1 → ℝ) (![x₀] - y)) ''
      ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ))ᶜ) := by
    refine le_csInf (hcompl.image _) ?_; rintro _ ⟨y, hy, rfl⟩; dsimp only
    rw [weightedNorm_two_one_fin1 rfl]
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and, not_le,
      Pi.sub_apply, Matrix.cons_val_zero] at hy ⊢
    rcases lt_or_ge (y 0) a with hlt | hge
    · rw [abs_of_pos (by linarith)]; linarith
    · have hgt := hy hge; rw [abs_of_neg (by linarith)]; linarith
  rw [weightedSignedDist_def, hinf1, zero_sub]; linarith

private lemma weightedSignedDist_box1_pos (a b x₀ : ℝ) (hab : a ≤ b) (hx : b < x₀) :
    0 < weightedSignedDist 2 ![1] {z : Fin 1 → ℝ | z 0 ∈ Icc a b} ![x₀] := by
  have hnot : (![x₀] : Fin 1 → ℝ) ∉ {z : Fin 1 → ℝ | z 0 ∈ Icc a b} := by
    simp only [mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero]; exact fun h ↦ hx.not_ge h.2
  have hinf2 : sInf ((fun z ↦ weightedNorm 2 (![1] : Fin 1 → ℝ) (![x₀] - z)) ''
      ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ))ᶜ) = 0 :=
    weightedInfDist_zero_of_mem (by norm_num) (fun _ ↦ zero_le_one) (mem_compl hnot)
  have hne : ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ)).Nonempty := ⟨![a], by simp [hab]⟩
  have hinf1 : x₀ - b ≤ sInf ((fun y ↦ weightedNorm 2 (![1] : Fin 1 → ℝ) (![x₀] - y)) ''
      {z : Fin 1 → ℝ | z 0 ∈ Icc a b}) := by
    refine le_csInf (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩; dsimp only
    rw [weightedNorm_two_one_fin1 rfl]
    simp only [mem_ofPred_eq, mem_Icc, Pi.sub_apply, Matrix.cons_val_zero] at hy ⊢
    rw [abs_of_pos (by linarith)]; linarith
  rw [weightedSignedDist_def, hinf2, sub_zero]; linarith

/-- Concrete non-vacuity witness on `X = {x : Fin 1 → ℝ | x 0 ∈ Icc (1 / 2) (7 / 2)}` with
`Δ = 3 / 4` and tightened set `{y | y 0 ∈ Icc (5 / 4) (11 / 4)}`, jointly witnessing
`ConstraintAssumption`, `weightedSignedDist`, `meshNodes_tightened_implies_actualState`,
`forwardIterativeTightening`, `backwardIterativeTightening`, and
`alg1_meshNode_nested_ball_step`. -/
theorem witness_constraintTightening :
    let X : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (1 / 2 : ℝ) (7 / 2)}
    let Δ : ℝ := 3 / 4
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let x : ℝ → (Fin 1 → ℝ) := fun t ↦ ![2 + (1 / 4) * t]
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![2 + (1 / 4) * t]
    ConstraintAssumption X 2 ![1] 0 Δ ∧
    tightenedConstraintSet X 2 ![1] Δ = {y | y 0 ∈ Icc (5 / 4 : ℝ) (11 / 4)} ∧
    weightedSignedDist 2 ![1] X ![2] = -(3 / 2 : ℝ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ X) ∧
    (∀ t ∈ Icc (mesh.leftNode 0) (mesh.rightNode 0),
      xTilde t ∈ tightenedConstraintSet X 2 ![1]
        (tighteningRadius mesh 2 ![1] 0 0 0 0 Δ (t - 0))) ∧
    (xTilde (mesh.leftNode 0) ∈ tightenedConstraintSet X 2 ![1]
      (tighteningRadius mesh 2 ![1] 0 0 0 0 Δ (mesh.leftNode 0 - 0))) := by
  intro X Δ mesh x xTilde
  let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ ![1 / 4]
  let z : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
  have hΔ_set : tightenedConstraintSet X 2 ![1] Δ = {y | y 0 ∈ Icc (5 / 4 : ℝ) (11 / 4)} := by
    rw [tightenedConstraintSet_box1 (1 / 2) (7 / 2) Δ (by norm_num [Δ])]
    ext y; simp only [mem_ofPred_eq, mem_Icc, Δ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hX_ass : ConstraintAssumption X 2 ![1] 0 Δ :=
    ⟨isClosed_Icc.preimage (continuous_apply 0), convex_box1 (1 / 2) (7 / 2), ![2], by
      rw [(by simp [Δ] : Δ + diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) * 0 = Δ), hΔ_set]
      simp; norm_num⟩
  have hsd_2 : weightedSignedDist 2 ![1] X ![2] = -(3 / 2 : ℝ) := by
    have hinf1 : sInf ((fun y ↦ weightedNorm 2 (![1] : Fin 1 → ℝ) (![2] - y)) '' X) = 0 :=
      weightedInfDist_zero_of_mem (by norm_num) (fun _ ↦ zero_le_one) (by simp [X]; norm_num)
    refine le_antisymm (weightedSignedDist_box1_le (1 / 2) (7 / 2) 2 (3 / 2)
      (by norm_num) (by norm_num) (by norm_num)) ?_
    rw [weightedSignedDist_def, hinf1, zero_sub, neg_le_neg_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ (weightedInfDist_le_of_mem 2 (M := ![1])
      (fun _ ↦ by norm_num) (x := ![2]) (y := ![7 / 2 + ε]) fun h ↦ by
        have h2 : (7 / 2 + ε : ℝ) ≤ 7 / 2 := h.2; linarith).trans_eq ?_
    rw [weightedNorm_two_one_fin1 rfl]; simp only [Pi.sub_apply, Matrix.cons_val_zero]
    rw [abs_of_neg (by linarith)]; ring
  have hM_pos : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := fun i ↦ (Fin.eq_zero i) ▸ zero_lt_one
  let P : Polynomial ℝ := Polynomial.C 2 + Polynomial.C (1 / 4) * Polynomial.X
  have hP_eval : ∀ t : ℝ, P.eval t = 2 + (1 / 4) * t := fun t ↦ by simp [P]
  have hP_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ 2 + (1 / 4) * s) (1 / 4) t := fun t ↦ by
    have hd := (P.hasDerivAt t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hP_eval s).symm)
    rwa [(by simp [P] : P.derivative.eval t = 1 / 4)] at hd
  have hxT_poly : IsPiecewisePolyOnMesh mesh 1 xTilde := fun _ ↦ Fin.forall_fin_one.mpr
    ⟨P, (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))), fun t _ ↦ (hP_eval t).symm⟩
  have hrad0 : ∀ s : ℝ, tighteningRadius mesh 2 ![1] 0 0 0 0 Δ s = 0 := fun s ↦ by
    have h0 : (fun i : Fin 1 ↦ ((mesh.activeSegs (0 + s)).card : ℝ) * (0 : Fin 1 → ℝ) i) = 0 := by
      ext i; simp
    simp only [tighteningRadius_apply, h0, mul_zero, add_zero]
    rw [weightedNorm_zero (by norm_num)]; norm_num [Δ]
  have hleft0 : mesh.leftNode 0 = 0 := mesh.left_eq
  have hright1 : mesh.rightNode 0 = 1 := by simp [mesh]
  have hx_in := meshNodes_tightened_implies_actualState mesh Nat.one_pos (by norm_num) hM_pos
    le_rfl le_rfl (f := f) (x := x) (θ := z) (u := z) (v := z) (xiHat := 0) (Lx := 0) (Lf := 1 / 4)
    (thetaHat := 0) (vHat := 0) (Δ := Δ) (nodes := ∅) (deg := 1)
    (α := fun _ : Fin 1 ↦ (1 / 4 : ℝ))
    ⟨continuousOn_pi.mpr (Fin.forall_fin_one.mpr
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)), fun t _ ↦
      Fin.forall_fin_one.mpr (by simpa [f, x, z] using hP_deriv t), Fin.forall_fin_one.mpr (by
        rw [(funext fun t ↦ by simpa [x] using (hP_deriv t).deriv :
          (fun t ↦ deriv (fun s ↦ x s 0) t) = fun _ ↦ (1 / 4 : ℝ))]
        exact intervalIntegrable_const)⟩
    hxT_poly (by rw [measuredState_apply]; ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, x, z])
    (fun t _ ↦ by rw [lpVecNorm_def, weightedLpNorm_def]; simp [z])
    (fun t _ ↦ by rw [lpVecNorm_def, weightedLpNorm_def]; simp [z])
    (fun k i ↦ by
      obtain rfl := Fin.eq_zero i; rw [quadratureError_apply]
      have hzero : ∀ τ, |absLocalError f xTilde z τ 0| = 0 := fun τ ↦ by
        rw [absLocalError_apply, (by simpa [xTilde] using (hP_deriv τ).deriv :
          deriv (fun s ↦ xTilde s 0) τ = 1 / 4)]; simp [f]
      simp_rw [hzero]; simp)
    (fun τ _ x₁ x₂ ↦ by simp [f, weightedNorm_zero])
    (fun τ _ x₁ u₁ ↦ by
      rw [lpVecNorm_def, ← weightedNorm_def, weightedNorm_two_one_fin1 (by simp)]; simp [f])
    (Fin.forall_fin_one.mpr (by simp [f])) (Fin.forall_fin_one.mpr (by simp [f])) hX_ass
    (fun k ↦ by
      obtain rfl := Fin.eq_zero k
      rw [weightedNorm_zero (by norm_num), (by simp [diagRootInducedNorm_def] :
        diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) = 1), (by simp [mesh] : mesh.segLen 0 = 1),
        exactTighteningIncrement_def, hrad0, hrad0]
      norm_num)
    (fun k ↦ by
      obtain rfl := Fin.eq_zero k
      rw [hleft0, sub_zero, hrad0, tightenedConstraintSet_box1 (1 / 2) (7 / 2) 0 le_rfl]
      simp only [add_zero, sub_zero, xTilde, mul_zero]
      exact weightedSignedDist_box1_le (1 / 2) (7 / 2) 2 (1 / 4)
        (by norm_num) (by norm_num) (by norm_num))
    (fun t _ ↦ by
      have herr : measuredPredictionError xTilde x z t = 0 := by
        rw [measuredPredictionError_apply, measuredState_apply]; ext i; obtain rfl := Fin.eq_zero i
        simp [xTilde, x, z]
      rw [herr, weightedNorm_zero (by norm_num)]; norm_num [Δ])
  have hups_le : upsilonBound mesh 2 ![1] xTilde 0 0 0 0 Δ 0 ≤ 1 / 4 := by
    rw [upsilonBound_def, exactTighteningIncrement_def, hrad0, hrad0, sub_zero, add_zero]
    refine csSup_le ((nonempty_Icc.mpr (mesh.leftNode_le_rightNode 0)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [weightedNorm_two_one_fin1 rfl, hleft0]
    simp only [Pi.sub_apply, xTilde, Matrix.cons_val_zero, mul_zero, add_zero]
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [hright1 ▸ ht.2]
  refine ⟨hX_ass, hΔ_set, hsd_2, hx_in, fun t ht ↦ (forwardIterativeTightening mesh (by norm_num)
    hM_pos hxT_poly le_rfl le_rfl le_rfl (by norm_num [Δ]) hX_ass 0
    (alg1_meshNode_nested_ball_step (p := 2) (M := (![1] : Fin 1 → ℝ)) (xiHat := 0) (Δ := Δ)
      mesh (by norm_num) (fun i ↦ (hM_pos i).le) hxT_poly le_rfl le_rfl le_rfl (by norm_num [Δ])
      ⟨![4], by simp [X]; norm_num⟩ 0 (by
        rw [hleft0, sub_zero, hrad0]; rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [mem_weightedZeroBall, weightedNorm_two_one_fin1 rfl, abs_nonpos_iff] at ha
        rw [mem_weightedZeroBall, weightedNorm_two_one_fin1 rfl] at hb
        simp only [mem_ofPred_eq, mem_Icc, Pi.add_apply, xTilde, Matrix.cons_val_zero, mul_zero,
          ha, X]
        exact ⟨by linarith [(abs_le.mp (hb.trans hups_le)).1],
          by linarith [(abs_le.mp (hb.trans hups_le)).2]⟩)) t ht).1,
    (backwardIterativeTightening mesh (by norm_num) hM_pos hxT_poly le_rfl le_rfl le_rfl
      hX_ass 0 (by
        rw [hright1, sub_zero, hrad0, tightenedConstraintSet_box1 (1 / 2) (7 / 2) 0 le_rfl]
        simp only [add_zero, sub_zero, xTilde, mul_one]
        rw [show (2 : ℝ) + 1 / 4 = 9 / 4 by norm_num]
        exact (weightedSignedDist_box1_le (1 / 2) (7 / 2) (9 / 4) (1 / 4)
          (by norm_num) (by norm_num) (by norm_num)).trans (neg_le_neg hups_le))).1⟩

/-- Counterexample showing that the un-normed coordinatewise set `{b : Fin 1 → ℝ | ∀ i, b i ≤ Δ}`
is unbounded below, making `X.pontryaginDiff {b : Fin 1 → ℝ | ∀ i, b i ≤ Δ}` empty for
`X = {x : Fin 1 → ℝ | x 0 ∈ Icc 0 1}` and `Δ = 1 / 10`, whereas `ConstraintAssumption X 2 ![1] 0 Δ`
holds. -/
theorem counterexample_ass1_coordinate_order :
    let X : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    let Δ : ℝ := 1 / 10
    IsClosed X ∧ Convex ℝ X ∧
      X.pontryaginDiff {b : Fin 1 → ℝ | ∀ i, b i ≤ Δ} = ∅ ∧
      ConstraintAssumption X 2 ![1] 0 Δ := by
  intro X Δ
  refine ⟨isClosed_Icc.preimage (continuous_apply 0), convex_box1 0 1, ?_,
    ⟨isClosed_Icc.preimage (continuous_apply 0), convex_box1 0 1, ![1 / 2], by
      rw [(by simp [Δ] : Δ + diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) * 0 = 1 / 10),
        tightenedConstraintSet_box1 0 1 (1 / 10) (by norm_num)]; simp; norm_num⟩⟩
  ext x; simp only [Set.mem_pontryaginDiff_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
    not_forall, X, mem_Icc, Pi.add_apply]
  refine ⟨![min Δ (-1 - x 0)], fun i ↦ by obtain rfl := Fin.eq_zero i; exact min_le_left _ _,
    fun h ↦ ?_⟩
  have h1 := h.1; have hmin : min Δ (-1 - x 0) ≤ -1 - x 0 := min_le_right _ _
  simp only [Matrix.cons_val_zero] at h1 hmin; linarith

/-- Counterexample showing that capping `tighteningRadius` by `Δ` instead of
`Δ + diagRootInducedNorm p M * thetaHat` in Lemma 1 (`\label{lemma:ConstraintTightening}`,
lines 680–681, 695–696) and Theorem 4 (`\label{th:tight}`, line 759) fails under measurement noise
`thetaHat = 1`: all hypotheses of Lemma 1 and `ConstraintAssumption` hold on `X = [0, 10]` with
`Δ = 1`, `xTilde (0 + s) ∈ X ⊖ B_{literalRadius s}`, and measured error `≤ Δ` on all of `[0, 1]`,
yet `x (0 + 1) = ![-1 / 2] ∉ X` (while the repaired `tighteningRadius = 2` excludes `xTilde 1`). -/
theorem counterexample_lemma1_trigger_cap_theta :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let M : Fin 1 → ℝ := ![1]
    let X : Set (Fin 1 → ℝ) := {z | z 0 ∈ Icc (0 : ℝ) 10}
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ ![-2]
    let x : ℝ → (Fin 1 → ℝ) := fun t ↦ ![3 / 2 - 2 * t]
    let θ : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t]
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let v : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let xTilde : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![3 / 2]
    let xiHat : Fin 1 → ℝ := ![2]
    let literalRadius : ℝ → ℝ := fun s ↦
      min ((weightedNorm 2 M (fun i ↦ ((mesh.activeSegs (0 + s)).card : ℝ) * xiHat i) +
        diagRootInducedNorm 2 M * (2 * 1 + s * 0)) * Real.exp (0 * s)) 1
    IsPlantTrajectory f x u v 0 1 ∅ ∧
    IsPiecewisePolyOnMesh mesh 0 xTilde ∧
    xTilde 0 = measuredState x θ 0 ∧
    IsBoundedSignal 2 1 θ 0 1 ∧
    IsBoundedSignal 2 0 v 0 1 ∧
    AbsErrorBounded mesh f xTilde u xiHat ∧
    IsStateLipschitz 2 0 f 0 1 ∧
    ConstraintAssumption X 2 M 1 1 ∧
    x 0 ∈ X ∧
    (∀ s ∈ Icc (0 : ℝ) 1, literalRadius s = 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      xTilde (0 + s) ∈ tightenedConstraintSet X 2 M (literalRadius s)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      weightedNorm 2 M (measuredPredictionError xTilde x θ (0 + s)) ≤ 1) ∧
    x (0 + 1) ∉ X ∧
    tighteningRadius mesh 2 M xiHat 0 1 0 1 1 = 2 ∧
    xTilde (0 + 1) ∉ tightenedConstraintSet X 2 M
      (tighteningRadius mesh 2 M xiHat 0 1 0 1 1) := by
  intro mesh M X f x θ u v xTilde xiHat literalRadius
  let Px : Polynomial ℝ := Polynomial.C (3 / 2) + Polynomial.C (-2) * Polynomial.X
  have hPx_eval : ∀ t : ℝ, Px.eval t = 3 / 2 - 2 * t := fun t ↦ by simp [Px]; ring
  have hPx_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ 3 / 2 - 2 * s) (-2) t := fun t ↦ by
    have hd := (Px.hasDerivAt t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hPx_eval s).symm)
    rwa [(by simp [Px] : Px.derivative.eval t = -2)] at hd
  have hdiag : diagRootInducedNorm 2 M = 1 := by simp [diagRootInducedNorm_def, M]
  have hlit_eq : ∀ s ∈ Icc (0 : ℝ) 1, literalRadius s = 1 := fun s _ ↦ by
    dsimp only [literalRadius]
    rw [zero_mul, Real.exp_zero, mul_one, hdiag, mul_zero, add_zero, mul_one]
    have hwn : 0 ≤ weightedNorm 2 M (fun i ↦ ((mesh.activeSegs (0 + s)).card : ℝ) * xiHat i) :=
      weightedNorm_nonneg 2 (fun i ↦ by fin_cases i; norm_num [M]) _
    exact min_eq_right (by linarith)
  have htight_eq : tighteningRadius mesh 2 M xiHat 0 1 0 1 1 = 2 := by
    rw [tighteningRadius_apply, zero_mul, Real.exp_zero, mul_one, hdiag, mul_zero, add_zero,
      mul_one, (by ext k; obtain rfl := Fin.eq_zero k; simp [mesh] :
        mesh.activeSegs (0 + 1) = ({0} : Finset (Fin 1))), Finset.card_singleton, Nat.cast_one,
      weightedNorm_two_one_fin1 (rfl : M 0 = 1)]
    simp [xiHat]; norm_num
  refine ⟨⟨continuousOn_pi.mpr (Fin.forall_fin_one.mpr
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)),
      fun t _ ↦ Fin.forall_fin_one.mpr (by simpa [f, x, v] using hPx_deriv t),
      Fin.forall_fin_one.mpr (by
        rw [(funext fun t ↦ by simpa [x] using (hPx_deriv t).deriv :
          (fun t ↦ deriv (fun s ↦ x s 0) t) = fun _ ↦ (-2 : ℝ))]
        exact intervalIntegrable_const)⟩,
    fun _ ↦ Fin.forall_fin_one.mpr ⟨Polynomial.C (3 / 2), by simp, fun _ _ ↦ by simp [xTilde]⟩,
    by ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, measuredState_apply, x, θ],
    fun t ht ↦ by
      rw [lpVecNorm_def, weightedLpNorm_def, Fin.sum_univ_one, one_mul,
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num; simp only [θ, Matrix.cons_val_zero, abs_of_nonneg ht.1]; exact ht.2,
    fun t _ ↦ by rw [lpVecNorm_def, weightedLpNorm_def]; simp [v],
    fun k i ↦ by
      obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
      rw [quadratureError_apply, (by simp [mesh] : mesh.leftNode 0 = 0),
        (by simp [mesh] : mesh.rightNode 0 = 1)]
      have hae : ∀ τ, |absLocalError f xTilde u τ 0| = 2 := fun τ ↦ by
        rw [absLocalError_apply, (by rfl : (fun s ↦ xTilde s 0) = fun _ ↦ (3 / 2 : ℝ)),
          deriv_const]; simp [f]
      simp_rw [hae]; simp [xiHat],
    fun _ _ _ _ _ ↦ by simp [f, lpVecNorm_def, weightedLpNorm_def],
    ⟨isClosed_Icc.preimage (continuous_apply 0), convex_box1 0 10, ![5], by
      rw [hdiag, (by norm_num : (1 + 1 * 1 : ℝ) = 2),
        tightenedConstraintSet_box1 0 10 2 (by norm_num)]
      simp; norm_num⟩,
    by simp [X, x]; norm_num, hlit_eq,
    fun s hs ↦ by
      rw [hlit_eq s hs, tightenedConstraintSet_box1 0 10 1 zero_le_one]
      simp [xTilde]; norm_num,
    fun s hs ↦ by
      rw [measuredPredictionError_apply, measuredState_apply, weightedNorm_two_one_fin1 rfl]
      simp only [Pi.sub_apply, Pi.add_apply, xTilde, x, θ, Matrix.cons_val_zero]
      have hval : (3 / 2 - (3 / 2 - 2 * (0 + s) + (0 + s)) : ℝ) = s := by ring
      rw [hval, abs_of_nonneg hs.1]; exact hs.2,
    by simp [X, x]; norm_num, htight_eq,
    by
      rw [htight_eq, tightenedConstraintSet_box1 0 10 2 (by norm_num)]
      simp [xTilde]; norm_num⟩

/-- Counterexample showing that holding `β` constant across a mesh node `mesh.leftNode 1 = 1`
underestimates `exactTighteningIncrement` when `xiHat > 0` (`0 < 1`), allowing a trajectory to
satisfy the constant-`β` nodal margin `-3 / 2 ≤ -1` at `mesh.leftNode 1` yet exit
`tightenedConstraintSet X 2 ![1] (r (mesh.rightNode 1 - 0))` at `mesh.rightNode 1 = 2`. -/
theorem counterexample_th4_constant_beta_jump :
    let mesh := Mesh.uniform 2 (by norm_num) 0 2 (by norm_num)
    let X : Set (Fin 1 → ℝ) := {z | z 0 ∈ Icc (-10 : ℝ) (7 / 2)}
    let xiHat : Fin 1 → ℝ := ![1]
    let Δ : ℝ := 5
    let r := tighteningRadius mesh 2 ![1] xiHat 0 0 0 Δ
    let gConst : ℝ :=
      min ((weightedNorm 2 (![1] : Fin 1 → ℝ)
        (fun i ↦ ((mesh.activeSegs (mesh.rightNode 1)).card : ℝ) * xiHat i) +
        diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) * (2 * 0 + (mesh.rightNode 1 - 0) * 0)) *
        Real.exp (0 * (mesh.rightNode 1 - 0))) (Δ + diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) * 0) -
      min ((weightedNorm 2 (![1] : Fin 1 → ℝ)
        (fun i ↦ ((mesh.activeSegs (mesh.rightNode 1)).card : ℝ) * xiHat i) +
        diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) * (2 * 0 + (mesh.leftNode 1 - 0) * 0)) *
        Real.exp (0 * (mesh.leftNode 1 - 0))) (Δ + diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) * 0)
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t]
    gConst < exactTighteningIncrement mesh 2 ![1] xiHat 0 0 0 Δ 1 ∧
    weightedSignedDist 2 ![1] (tightenedConstraintSet X 2 ![1] (r (mesh.leftNode 1 - 0)))
      (xTilde (mesh.leftNode 1)) ≤
      -(weightedNorm 2 (![1] : Fin 1 → ℝ) xiHat +
        diagRootInducedNorm 2 (![1] : Fin 1 → ℝ) * 0 * mesh.segLen 1 + gConst) ∧
    xTilde (mesh.rightNode 1) ∉
      tightenedConstraintSet X 2 ![1] (r (mesh.rightNode 1 - 0)) ∧
    0 < weightedSignedDist 2 ![1]
      (tightenedConstraintSet X 2 ![1] (r (mesh.rightNode 1 - 0))) (xTilde (mesh.rightNode 1)) := by
  intro mesh X xiHat Δ r gConst xTilde
  have hn1 : mesh.leftNode 1 = 1 := by simp [mesh]
  have hn2 : mesh.rightNode 1 = 2 := by simp [mesh]
  have hr1 : r (mesh.leftNode 1 - 0) = 1 := by
    dsimp only [r]; rw [tighteningRadius_apply, hn1, sub_zero, zero_add,
      (by ext k; fin_cases k <;> simp [mesh] : mesh.activeSegs 1 = ({0} : Finset (Fin 2)))]
    simp only [Finset.card_singleton, Nat.cast_one, mul_zero, add_zero, Real.exp_zero, mul_one,
      weightedNorm_two_one_fin1 (rfl : (![1] : Fin 1 → ℝ) 0 = 1), xiHat, one_mul, Δ]; norm_num
  have hr2 : r (mesh.rightNode 1 - 0) = 2 := by
    dsimp only [r]; rw [tighteningRadius_apply, hn2, sub_zero, zero_add,
      (by ext k; fin_cases k <;> simp [mesh] : mesh.activeSegs 2 = ({0, 1} : Finset (Fin 2)))]
    simp only [(by decide : ({0, 1} : Finset (Fin 2)).card = 2), Nat.cast_ofNat, mul_zero,
      add_zero, weightedNorm_two_one_fin1 (rfl : (![1] : Fin 1 → ℝ) 0 = 1), xiHat, Δ]; norm_num
  have hgConst_eq : gConst = 0 := by
    simp only [gConst, mul_zero, zero_mul, add_zero, Real.exp_zero, mul_one, sub_self]
  have hS1_eq : tightenedConstraintSet X 2 ![1] (r (mesh.leftNode 1 - 0)) =
      {z | z 0 ∈ Icc (-9 : ℝ) (5 / 2)} := by
    rw [hr1, tightenedConstraintSet_box1 (-10) (7 / 2) 1 zero_le_one]
    ext z; simp only [mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hS2_eq : tightenedConstraintSet X 2 ![1] (r (mesh.rightNode 1 - 0)) =
      {z | z 0 ∈ Icc (-8 : ℝ) (3 / 2)} := by
    rw [hr2, tightenedConstraintSet_box1 (-10) (7 / 2) 2 (by norm_num)]
    ext z; simp only [mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgConst_eq, exactTighteningIncrement_def]
    change 0 < r (mesh.rightNode 1 - 0) - r (mesh.leftNode 1 - 0); rw [hr2, hr1]; norm_num
  · rw [hS1_eq, hn1, hgConst_eq, weightedNorm_two_one_fin1 rfl]
    simp only [xiHat, Matrix.cons_val_zero, abs_one, mul_zero, zero_mul, add_zero]
    exact (weightedSignedDist_box1_le (-9) (5 / 2) 1 (3 / 2)
      (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  · rw [hS2_eq, hn2]; simp [xTilde]; norm_num
  · rw [hS2_eq, hn2]; exact weightedSignedDist_box1_pos (-8) (3 / 2) 2 (by norm_num) (by norm_num)

/-- Counterexample showing that omitting the minus sign in iterative tightening allows
`x₀ = ![19 / 10]` in `X = {x | x 0 ∈ Icc (-2) 2}` (with `r = 0`, `Υ = 1`) to satisfy
`weightedSignedDist 2 ![1] X x₀ ≤ Υ`, yet moving by `weightedNorm 2 ![1] (x₁ - x₀) = 1 / 2 ≤ Υ`
to `x₁ = ![24 / 10]` exits `X` with `0 < weightedSignedDist 2 ![1] X x₁`. -/
theorem counterexample_eq49_50_missing_minus_sign :
    let X : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (-2 : ℝ) 2}
    let Υ : ℝ := 1
    let x₀ : Fin 1 → ℝ := ![19 / 10]
    let x₁ : Fin 1 → ℝ := ![24 / 10]
    weightedSignedDist 2 ![1] (tightenedConstraintSet X 2 ![1] 0) x₀ ≤ Υ ∧
    weightedNorm 2 ![1] (x₁ - x₀) ≤ Υ ∧
    x₁ ∉ tightenedConstraintSet X 2 ![1] 0 ∧
    0 < weightedSignedDist 2 ![1] (tightenedConstraintSet X 2 ![1] 0) x₁ := by
  intro X Υ x₀ x₁
  rw [tightenedConstraintSet_box1 (-2) 2 0 le_rfl,
    (by simp [X] : {z : Fin 1 → ℝ | z 0 ∈ Icc (-2 + 0 : ℝ) (2 - 0)} = X)]
  refine ⟨(weightedSignedDist_box1_le (-2) 2 (19 / 10) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num [Υ]), ?_,
    by simp [X, x₁]; norm_num,
    weightedSignedDist_box1_pos (-2) 2 (24 / 10) (by norm_num) (by norm_num)⟩
  rw [weightedNorm_two_one_fin1 rfl]; simp only [Pi.sub_apply, x₁, x₀, Matrix.cons_val_zero, Υ]
  norm_num

private lemma weightedNorm_two_four_fin1 (v : Fin 1 → ℝ) :
    weightedNorm 2 (![4] : Fin 1 → ℝ) v = 2 * |v 0| := by
  rw [weightedNorm_def, weightedLpNorm_def, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.rpow_one,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) from by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * (1 / 2) = 1 from by norm_num, Real.rpow_one]

private lemma tightenedConstraintSet_box1_four (a b r : ℝ) (hr : 0 ≤ r) :
    tightenedConstraintSet {z : Fin 1 → ℝ | z 0 ∈ Icc a b} 2 ![4] r =
      {z | z 0 ∈ Icc (a + r / 2) (b - r / 2)} := by
  ext z; simp only [mem_tightenedConstraintSet, mem_weightedZeroBall,
    weightedNorm_two_four_fin1, mem_ofPred_eq, mem_Icc, Pi.add_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ q hq ↦ ⟨?_, ?_⟩⟩
  · have hneg := h ![-(r / 2)] (by
      rw [Matrix.cons_val_zero, abs_neg, abs_of_nonneg (div_nonneg hr (by norm_num))]
      linarith)
    simp only [Matrix.cons_val_zero] at hneg; linarith
  · have hpos := h ![r / 2] (by
      rw [Matrix.cons_val_zero, abs_of_nonneg (div_nonneg hr (by norm_num))]
      linarith)
    simp only [Matrix.cons_val_zero] at hpos; linarith
  · linarith [(abs_le.mp (by linarith : |q 0| ≤ r / 2)).1]
  · linarith [(abs_le.mp (by linarith : |q 0| ≤ r / 2)).2]

private lemma weightedSignedDist_box1_four_le (a b x₀ m : ℝ) (hm : 0 ≤ m)
    (h1 : a + m / 2 ≤ x₀) (h2 : x₀ ≤ b - m / 2) :
    weightedSignedDist 2 ![4] {z : Fin 1 → ℝ | z 0 ∈ Icc a b} ![x₀] ≤ -m := by
  have hmem : (![x₀] : Fin 1 → ℝ) ∈ {z : Fin 1 → ℝ | z 0 ∈ Icc a b} := by
    simp only [mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩
  have hinf1 : sInf ((fun y ↦ weightedNorm 2 (![4] : Fin 1 → ℝ) (![x₀] - y)) ''
      {z : Fin 1 → ℝ | z 0 ∈ Icc a b}) = 0 :=
    weightedInfDist_zero_of_mem (by norm_num) (fun _ ↦ by norm_num) hmem
  have hcompl : ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ))ᶜ.Nonempty := ⟨![b + 1], by simp⟩
  have hinf2 : m ≤ sInf ((fun y ↦ weightedNorm 2 (![4] : Fin 1 → ℝ) (![x₀] - y)) ''
      ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ))ᶜ) := by
    refine le_csInf (hcompl.image _) ?_; rintro _ ⟨y, hy, rfl⟩; dsimp only
    rw [weightedNorm_two_four_fin1]
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and, not_le,
      Pi.sub_apply, Matrix.cons_val_zero] at hy ⊢
    rcases lt_or_ge (y 0) a with hlt | hge
    · rw [abs_of_pos (by linarith)]; linarith
    · have hgt := hy hge; rw [abs_of_neg (by linarith)]; linarith
  rw [weightedSignedDist_def, hinf1, zero_sub]; linarith

private lemma weightedSignedDist_box1_four_pos (a b x₀ : ℝ) (hab : a ≤ b) (hx : b < x₀) :
    0 < weightedSignedDist 2 ![4] {z : Fin 1 → ℝ | z 0 ∈ Icc a b} ![x₀] := by
  have hnot : (![x₀] : Fin 1 → ℝ) ∉ {z : Fin 1 → ℝ | z 0 ∈ Icc a b} := by
    simp only [mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero]; exact fun h ↦ hx.not_ge h.2
  have hinf2 : sInf ((fun z ↦ weightedNorm 2 (![4] : Fin 1 → ℝ) (![x₀] - z)) ''
      ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ))ᶜ) = 0 :=
    weightedInfDist_zero_of_mem (by norm_num) (fun _ ↦ by norm_num) (mem_compl hnot)
  have hne : ({z : Fin 1 → ℝ | z 0 ∈ Icc a b} : Set (Fin 1 → ℝ)).Nonempty := ⟨![a], by simp [hab]⟩
  have hinf1 : 2 * (x₀ - b) ≤ sInf ((fun y ↦ weightedNorm 2 (![4] : Fin 1 → ℝ) (![x₀] - y)) ''
      {z : Fin 1 → ℝ | z 0 ∈ Icc a b}) := by
    refine le_csInf (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩; dsimp only
    rw [weightedNorm_two_four_fin1]
    simp only [mem_ofPred_eq, mem_Icc, Pi.sub_apply, Matrix.cons_val_zero] at hy ⊢
    rw [abs_of_pos (by linarith)]; linarith
  rw [weightedSignedDist_def, hinf2, sub_zero]; linarith

/-- Counterexample showing that omitting the `M` weight on `‖ξ̂‖` in Theorem 4 (`\label{th:tight}`,
lines 730, 778, 784, 789, 799) understates `α_k` when `M = ![4]` (`diagRootInducedNorm = 2`):
`literalAlpha = 3 < 4 = weightedNorm 2 M xiHat + ...`, allowing `xTilde (leftNode 0)` to satisfy
`-3 ≤ -literalAlpha` while exiting `tightenedConstraintSet` at `rightNode 0 = 1`. -/
theorem counterexample_th4_unweighted_xiHat :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let M : Fin 1 → ℝ := ![4]
    let X : Set (Fin 1 → ℝ) := {z | z 0 ∈ Icc (-10 : ℝ) (3 / 2)}
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let x : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let v : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t]
    let xiHat : Fin 1 → ℝ := ![1]
    let Δ : ℝ := 5
    let r := tighteningRadius mesh 2 M xiHat 0 0 0 Δ
    let literalAlpha : ℝ := lpVecNorm 2 xiHat + diagRootInducedNorm 2 M * 0 * mesh.segLen 0 +
      exactTighteningIncrement mesh 2 M xiHat 0 0 0 Δ 0
    IsPlantTrajectory f x u v 0 1 ∅ ∧
    IsPiecewisePolyOnMesh mesh 1 xTilde ∧
    AbsErrorBounded mesh f xTilde u xiHat ∧
    IsDynamicsBounded 2 0 f 0 1 ∧
    ConstraintAssumption X 2 M 0 Δ ∧
    literalAlpha < weightedNorm 2 M xiHat + diagRootInducedNorm 2 M * 0 * mesh.segLen 0 +
      exactTighteningIncrement mesh 2 M xiHat 0 0 0 Δ 0 ∧
    weightedSignedDist 2 M (tightenedConstraintSet X 2 M (r (mesh.leftNode 0 - 0)))
      (xTilde (mesh.leftNode 0)) ≤ -literalAlpha ∧
    xTilde (mesh.rightNode 0) ∉ tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)) ∧
    0 < weightedSignedDist 2 M (tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)))
      (xTilde (mesh.rightNode 0)) := by
  intro mesh M X f x u v xTilde xiHat Δ r literalAlpha
  have hl0 : mesh.leftNode 0 = 0 := mesh.left_eq
  have hr0 : mesh.rightNode 0 = 1 := by simp [mesh]
  have hdiag : diagRootInducedNorm 2 M = 2 := by
    rw [diagRootInducedNorm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton, M,
      Matrix.cons_val_zero]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) from by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hact1 : mesh.activeSegs 1 = ({0} : Finset (Fin 1)) := by
    ext k; obtain rfl := Fin.eq_zero k; simp [mesh]
  have hr_l : r (mesh.leftNode 0 - 0) = 0 := by
    dsimp only [r]
    rw [tighteningRadius_apply, hl0, sub_zero, zero_add, mesh.activeSegs_left]
    rw [show (fun i : Fin 1 ↦ (((∅ : Finset (Fin 1)).card : ℝ) * xiHat i)) = 0 from by
      ext; simp, weightedNorm_zero (by norm_num)]
    simp [Δ]
  have hr_r : r (mesh.rightNode 0 - 0) = 2 := by
    dsimp only [r]
    rw [tighteningRadius_apply, hr0, sub_zero, zero_add, hact1]
    simp only [Finset.card_singleton, Nat.cast_one, one_mul, mul_zero, add_zero]
    rw [weightedNorm_two_four_fin1]; simp [xiHat, Δ]; norm_num
  have hinc : exactTighteningIncrement mesh 2 M xiHat 0 0 0 Δ 0 = 2 := by
    rw [exactTighteningIncrement_def]
    change r (mesh.rightNode 0 - 0) - r (mesh.leftNode 0 - 0) = 2
    rw [hr_r, hr_l]; norm_num
  have hlp_xi : lpVecNorm 2 xiHat = 1 := by
    rw [lpVecNorm_def, weightedLpNorm_def]; simp [xiHat]
  have hwn_xi : weightedNorm 2 M xiHat = 2 := by
    rw [weightedNorm_two_four_fin1]; simp [xiHat]
  have hlit_eq : literalAlpha = 3 := by
    dsimp only [literalAlpha]; rw [hlp_xi, hinc]; ring
  have hS_l : tightenedConstraintSet X 2 M (r (mesh.leftNode 0 - 0)) = X := by
    rw [hr_l, tightenedConstraintSet_box1_four (-10) (3 / 2) 0 le_rfl]
    simp [X]
  have hS_r : tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)) =
      {z | z 0 ∈ Icc (-9 : ℝ) (1 / 2)} := by
    rw [hr_r, tightenedConstraintSet_box1_four (-10) (3 / 2) 2 (by norm_num)]
    ext z; simp only [mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨⟨continuousOn_const, fun t _ i ↦ by simpa [f, x, v] using hasDerivAt_const t (x t i),
      fun i ↦ by
        rw [(funext fun _ ↦ deriv_const _ _ :
          (fun t ↦ deriv (fun s ↦ x s i) t) = fun _ ↦ 0)]
        exact intervalIntegrable_const⟩,
    fun _ i ↦ Fin.eq_zero i ▸ ⟨Polynomial.X, by simp, fun t _ ↦ by simp [xTilde]⟩,
    fun k i ↦ by
      obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
      rw [quadratureError_apply, hl0, hr0]
      have hfn : (fun τ ↦ |absLocalError f xTilde u τ 0|) = fun _ ↦ (1 : ℝ) := by
        ext τ; rw [absLocalError_apply]
        have hd : deriv (fun s ↦ xTilde s 0) τ = 1 := (hasDerivAt_id τ).deriv
        rw [hd]; simp [f]
      rw [hfn, intervalIntegral.integral_const, smul_eq_mul]; simp [xiHat],
    fun _ _ _ _ ↦ by simp [f, lpVecNorm_def, weightedLpNorm_def],
    ⟨isClosed_Icc.preimage (continuous_apply 0), convex_box1 (-10) (3 / 2), ![-4], by
      rw [hdiag, mul_zero, add_zero,
        tightenedConstraintSet_box1_four (-10) (3 / 2) Δ (by norm_num [Δ])]
      simp [Δ]; norm_num⟩,
    by rw [hlit_eq, hwn_xi, hinc]; norm_num,
    by
      rw [hS_l, hl0, hlit_eq]
      exact weightedSignedDist_box1_four_le (-10) (3 / 2) 0 3
        (by norm_num) (by norm_num) (by norm_num),
    by rw [hS_r, hr0]; simp [xTilde]; norm_num,
    by
      rw [hS_r, hr0]
      exact weightedSignedDist_box1_four_pos (-9) (1 / 2) 1 (by norm_num) (by norm_num)⟩

/-- Counterexample showing that omitting `diagRootInducedNorm p M` on `L_f |T_k|` in Theorem 4
(`\label{th:tight}`, lines 730, 784, 789, 799) understates `α_k` when `M = ![4]` (`Lf = 1`):
`literalAlpha = 1 < 2 = repairedAlpha`, allowing `xTilde (leftNode 0)` to satisfy `-1 ≤ -1`
while both `xTilde (rightNode 0)` exits `tightenedConstraintSet` and `x (rightNode 0) ∉ X` even
under exact collocation (`xiHat = 0`, `measuredPredictionError = 0`). -/
theorem counterexample_th4_missing_M_Lf :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let M : Fin 1 → ℝ := ![4]
    let X : Set (Fin 1 → ℝ) := {z | z 0 ∈ Icc (-10 : ℝ) (1 / 2)}
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ ![1]
    let x : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t]
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let v : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let θ : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t]
    let xiHat : Fin 1 → ℝ := ![0]
    let Δ : ℝ := 5
    let r := tighteningRadius mesh 2 M xiHat 0 0 0 Δ
    let literalAlpha : ℝ := weightedNorm 2 M xiHat + 1 * mesh.segLen 0 +
      exactTighteningIncrement mesh 2 M xiHat 0 0 0 Δ 0
    IsPlantTrajectory f x u v 0 1 ∅ ∧
    IsPiecewisePolyOnMesh mesh 1 xTilde ∧
    AbsErrorBounded mesh f xTilde u xiHat ∧
    IsDynamicsBounded 2 1 f 0 1 ∧
    ConstraintAssumption X 2 M 0 Δ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, weightedNorm 2 M (measuredPredictionError xTilde x θ t) ≤ Δ) ∧
    literalAlpha < weightedNorm 2 M xiHat + diagRootInducedNorm 2 M * 1 * mesh.segLen 0 +
      exactTighteningIncrement mesh 2 M xiHat 0 0 0 Δ 0 ∧
    weightedSignedDist 2 M (tightenedConstraintSet X 2 M (r (mesh.leftNode 0 - 0)))
      (xTilde (mesh.leftNode 0)) ≤ -literalAlpha ∧
    xTilde (mesh.rightNode 0) ∉ tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)) ∧
    0 < weightedSignedDist 2 M (tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)))
      (xTilde (mesh.rightNode 0)) ∧
    x (mesh.rightNode 0) ∉ X := by
  intro mesh M X f x u v θ xTilde xiHat Δ r literalAlpha
  have hl0 : mesh.leftNode 0 = 0 := mesh.left_eq
  have hr0 : mesh.rightNode 0 = 1 := by simp [mesh]
  have hseg0 : mesh.segLen 0 = 1 :=
    (Mesh.uniform_segLen 1 Nat.one_pos 0 1 zero_lt_one 0).trans (by norm_num)
  have hdiag : diagRootInducedNorm 2 M = 2 := by
    rw [diagRootInducedNorm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton, M,
      Matrix.cons_val_zero]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) from by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr0_fn : ∀ s : ℝ, r s = 0 := fun s ↦ by
    have h0 : (fun i : Fin 1 ↦ ((mesh.activeSegs (0 + s)).card : ℝ) * xiHat i) = 0 := by
      ext i; simp [xiHat]
    dsimp only [r]
    rw [tighteningRadius_apply, h0, weightedNorm_zero (by norm_num)]
    simp [Δ]
  have hwn_xi : weightedNorm 2 M xiHat = 0 := by
    rw [weightedNorm_two_four_fin1]; simp [xiHat]
  have hinc : exactTighteningIncrement mesh 2 M xiHat 0 0 0 Δ 0 = 0 := by
    rw [exactTighteningIncrement_def]
    change r (mesh.rightNode 0 - 0) - r (mesh.leftNode 0 - 0) = 0
    rw [hr0_fn, hr0_fn, sub_self]
  have hlit_eq : literalAlpha = 1 := by
    dsimp only [literalAlpha]; rw [hwn_xi, hseg0, hinc]; ring
  have hS_eq : ∀ s : ℝ, tightenedConstraintSet X 2 M (r s) = X := fun s ↦ by
    rw [hr0_fn s, tightenedConstraintSet_box1_four (-10) (1 / 2) 0 le_rfl]
    simp [X]
  have hdx : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s) 1 t := fun t ↦ by
    have hd := (Polynomial.X : Polynomial ℝ).hasDerivAt t
    simpa using hd
  refine ⟨⟨continuousOn_pi.mpr (Fin.forall_fin_one.mpr continuous_id.continuousOn),
      fun t _ i ↦ Fin.eq_zero i ▸ (by simpa [f, x, v] using hdx t),
      fun i ↦ Fin.eq_zero i ▸ (by
        rw [(funext fun τ ↦ (hdx τ).deriv :
          (fun τ ↦ deriv (fun s ↦ x s 0) τ) = fun _ ↦ (1 : ℝ))]
        exact intervalIntegrable_const)⟩,
    fun _ i ↦ Fin.eq_zero i ▸ ⟨Polynomial.X, by simp, fun t _ ↦ by simp [xTilde]⟩,
    fun k i ↦ by
      obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
      rw [quadratureError_apply]
      have hfn : ∀ τ, |absLocalError f xTilde u τ 0| = 0 := fun τ ↦ by
        have hd : deriv (fun s ↦ xTilde s 0) τ = 1 := (hdx τ).deriv
        rw [absLocalError_apply, hd]; simp [f]
      simp_rw [hfn]; simp [xiHat],
    fun _ _ _ _ ↦ by simp [f, lpVecNorm_def, weightedLpNorm_def],
    ⟨isClosed_Icc.preimage (continuous_apply 0), convex_box1 (-10) (1 / 2), ![-4], by
      rw [hdiag, mul_zero, add_zero,
        tightenedConstraintSet_box1_four (-10) (1 / 2) Δ (by norm_num [Δ])]
      simp [Δ]; norm_num⟩,
    fun t _ ↦ by
      have herr : measuredPredictionError xTilde x θ t = 0 := by
        rw [measuredPredictionError_apply, measuredState_apply]
        ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, x, θ]
      rw [herr, weightedNorm_zero (by norm_num)]; norm_num [Δ],
    by rw [hlit_eq, hwn_xi, hdiag, hseg0, hinc]; norm_num,
    by
      rw [hS_eq, hl0, hlit_eq]
      exact weightedSignedDist_box1_four_le (-10) (1 / 2) 0 1
        (by norm_num) (by norm_num) (by norm_num),
    by rw [hS_eq, hr0]; simp [X, xTilde]; norm_num,
    by
      rw [hS_eq, hr0]
      exact weightedSignedDist_box1_four_pos (-10) (1 / 2) 1 (by norm_num) (by norm_num),
    by rw [hr0]; simp [X, x]; norm_num⟩

/-- Counterexample showing that writing `g(t_k^m, t_{k+1}^m)` instead of `g(t_{k+1}^m, t_k^m)`
in Theorem 4 (`\label{th:tight}`, lines 730, 799 vs. line 758) makes the tightening increment
strictly negative (`-1 < 0 < 1`) when `vHat = 1` and `M = ![1]`: all hypotheses hold with
`-1 / 2 ≤ -literalAlpha` at `leftNode 0 = 0`, yet `xTilde (rightNode 0)` exits
`tightenedConstraintSet` and `x (rightNode 0) = ![1] ∉ X` while `‖δ(t)‖_M ≤ Δ`. -/
theorem counterexample_th4_swapped_g_args :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let M : Fin 1 → ℝ := ![1]
    let X : Set (Fin 1 → ℝ) := {z | z 0 ∈ Icc (-10 : ℝ) (1 / 2)}
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let x : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t]
    let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let v : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![1]
    let θ : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let xTilde : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![0]
    let xiHat : Fin 1 → ℝ := ![0]
    let Δ : ℝ := 5
    let r := tighteningRadius mesh 2 M xiHat 0 0 1 Δ
    let gLiteral : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ r (s₁ - 0) - r (s₂ - 0)
    let literalAlpha : ℝ := weightedNorm 2 M xiHat + diagRootInducedNorm 2 M * 0 * mesh.segLen 0 +
      gLiteral (mesh.leftNode 0) (mesh.rightNode 0)
    IsPlantTrajectory f x u v 0 1 ∅ ∧
    IsPiecewisePolyOnMesh mesh 0 xTilde ∧
    AbsErrorBounded mesh f xTilde u xiHat ∧
    IsBoundedSignal 2 1 v 0 1 ∧
    IsDynamicsBounded 2 0 f 0 1 ∧
    ConstraintAssumption X 2 M 0 Δ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, weightedNorm 2 M (measuredPredictionError xTilde x θ t) ≤ Δ) ∧
    gLiteral (mesh.leftNode 0) (mesh.rightNode 0) < 0 ∧
    0 < gLiteral (mesh.rightNode 0) (mesh.leftNode 0) ∧
    weightedSignedDist 2 M (tightenedConstraintSet X 2 M (r (mesh.leftNode 0 - 0)))
      (xTilde (mesh.leftNode 0)) ≤ -literalAlpha ∧
    xTilde (mesh.rightNode 0) ∉ tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)) ∧
    0 < weightedSignedDist 2 M (tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)))
      (xTilde (mesh.rightNode 0)) ∧
    x (mesh.rightNode 0) ∉ X := by
  intro mesh M X f x u v θ xTilde xiHat Δ r gLiteral literalAlpha
  have hl0 : mesh.leftNode 0 = 0 := mesh.left_eq
  have hr0 : mesh.rightNode 0 = 1 := by simp [mesh]
  have hdiag : diagRootInducedNorm 2 M = 1 := by simp [diagRootInducedNorm_def, M]
  have hr_l : r (mesh.leftNode 0 - 0) = 0 := by
    dsimp only [r]
    rw [tighteningRadius_apply, hl0, sub_zero, zero_add]
    have h0 : (fun i : Fin 1 ↦ ((mesh.activeSegs 0).card : ℝ) * xiHat i) = 0 := by
      ext i; simp [xiHat]
    rw [h0, weightedNorm_zero (by norm_num)]; simp [Δ]
  have hr_r : r (mesh.rightNode 0 - 0) = 1 := by
    dsimp only [r]
    rw [tighteningRadius_apply, hr0, sub_zero, zero_add]
    have h0 : (fun i : Fin 1 ↦ ((mesh.activeSegs 1).card : ℝ) * xiHat i) = 0 := by
      ext i; simp [xiHat]
    rw [h0, weightedNorm_zero (by norm_num), hdiag]
    norm_num [Δ]
  have hg_neg : gLiteral (mesh.leftNode 0) (mesh.rightNode 0) = -1 := by
    dsimp only [gLiteral]; rw [hr_l, hr_r]; norm_num
  have hg_pos : gLiteral (mesh.rightNode 0) (mesh.leftNode 0) = 1 := by
    dsimp only [gLiteral]; rw [hr_l, hr_r]; norm_num
  have hlit_eq : literalAlpha = -1 := by
    dsimp only [literalAlpha]; rw [hg_neg, weightedNorm_two_one_fin1 rfl]; simp [xiHat]
  have hS_l : tightenedConstraintSet X 2 M (r (mesh.leftNode 0 - 0)) = X := by
    rw [hr_l, tightenedConstraintSet_box1 (-10) (1 / 2) 0 le_rfl]; simp [X]
  have hS_r : tightenedConstraintSet X 2 M (r (mesh.rightNode 0 - 0)) =
      {z | z 0 ∈ Icc (-9 : ℝ) (-(1 / 2))} := by
    rw [hr_r, tightenedConstraintSet_box1 (-10) (1 / 2) 1 zero_le_one]
    ext z; simp only [mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hdx : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s) 1 t := fun t ↦ by
    have hd := (Polynomial.X : Polynomial ℝ).hasDerivAt t
    simpa using hd
  refine ⟨⟨continuousOn_pi.mpr (Fin.forall_fin_one.mpr continuous_id.continuousOn),
      fun t _ i ↦ Fin.eq_zero i ▸ (by simpa [f, x, v] using hdx t),
      fun i ↦ Fin.eq_zero i ▸ (by
        rw [(funext fun τ ↦ (hdx τ).deriv :
          (fun τ ↦ deriv (fun s ↦ x s 0) τ) = fun _ ↦ (1 : ℝ))]
        exact intervalIntegrable_const)⟩,
    fun _ i ↦ Fin.eq_zero i ▸ ⟨0, by simp, fun _ _ ↦ by simp [xTilde]⟩,
    fun k i ↦ by
      obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
      rw [quadratureError_apply]
      have hfn : ∀ τ, |absLocalError f xTilde u τ 0| = 0 := fun τ ↦ by
        rw [absLocalError_apply, (by rfl : (fun s ↦ xTilde s 0) = fun _ ↦ (0 : ℝ)), deriv_const]
        simp [f]
      simp_rw [hfn]; simp [xiHat],
    fun _ _ ↦ by
      rw [lpVecNorm_def, weightedLpNorm_def, Fin.sum_univ_one]; simp [v],
    fun _ _ _ _ ↦ by simp [f, lpVecNorm_def, weightedLpNorm_def],
    ⟨isClosed_Icc.preimage (continuous_apply 0), convex_box1 (-10) (1 / 2), ![-5], by
      rw [hdiag, mul_zero, add_zero, tightenedConstraintSet_box1 (-10) (1 / 2) Δ (by norm_num [Δ])]
      simp [Δ]; norm_num⟩,
    fun t ht ↦ by
      rw [measuredPredictionError_apply, measuredState_apply, weightedNorm_two_one_fin1 rfl]
      simp only [Pi.sub_apply, xTilde, x, θ, Matrix.cons_val_zero, zero_sub,
        add_zero, abs_neg, abs_of_nonneg ht.1]
      exact ht.2.trans (by norm_num [Δ]),
    by rw [hg_neg]; norm_num, by rw [hg_pos]; norm_num,
    by
      rw [hS_l, hl0, hlit_eq]
      exact (weightedSignedDist_box1_le (-10) (1 / 2) 0 (1 / 2)
        (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    by rw [hS_r, hr0]; simp [xTilde],
    by
      rw [hS_r, hr0]
      exact weightedSignedDist_box1_pos (-9) (-(1 / 2)) 0 (by norm_num) (by norm_num),
    by rw [hr0]; simp [X, x]; norm_num⟩

end WitnessAndCounterexamples

end Papers.arxiv_2105_13799
