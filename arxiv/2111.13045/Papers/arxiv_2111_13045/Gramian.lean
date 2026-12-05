module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulla Azamov, Gafurjan Ibragimov,
   Khudoyor Mamayusupov, Marks Ruziboev, "On the stability and null-controllability of an
   infinite system of linear differential equations", arXiv:2111.13045,
   https://arxiv.org/abs/2111.13045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SemilinearControl.LinearGramian
public import Papers.arxiv_2111_13045.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Controllability Gramian Operator and Coercivity on `ℓ²`

Invertibility of coercive self-adjoint Hilbert-space operators, construction and properties of
the controllability Gramian $W(\tau) = \int_0^\tau e^{-sA} e^{-sA^*} \, ds$ on
$\ell^2(\mathbb{N}, \mathbb{R})$ for $A = \lambda I + E$, uniform coercivity and invertibility
for $\tau > 0$, and boundary counterexamples for $\tau \le 0$.

## Main declarations

* `Papers.arxiv_2111_13045.isUnit_and_norm_ringInverse_le_of_selfAdjoint_coercive`:
  invertibility and inverse norm bound for a coercive self-adjoint Hilbert-space operator.
* `Papers.arxiv_2111_13045.gramianOp`, `Papers.arxiv_2111_13045.gramianOp_def`,
  `Papers.arxiv_2111_13045.gramianOp_zero`, `Papers.arxiv_2111_13045.gramianOp_apply`,
  `Papers.arxiv_2111_13045.gramianOp_eq_controllabilityGramian`:
  the controllability Gramian $W(\tau)$ and its identification with
  `SemilinearControl.controllabilityGramian` for $\tau \ge 0$.
* `Papers.arxiv_2111_13045.norm_gramianOp_le`,
  `Papers.arxiv_2111_13045.isSelfAdjoint_gramianOp`,
  `Papers.arxiv_2111_13045.inner_gramianOp`,
  `Papers.arxiv_2111_13045.inner_gramianOp_self`,
  `Papers.arxiv_2111_13045.integral_norm_sq_adjoint_expOp_systemOp`:
  operator norm bound, self-adjointness, and bilinear/quadratic form identities.
* `Papers.arxiv_2111_13045.integral_exp_neg_mul_le_inner_gramianOp`,
  `Papers.arxiv_2111_13045.gramianOp_posDef`,
  `Papers.arxiv_2111_13045.exists_kappa_gramianOp_uniform`,
  `Papers.arxiv_2111_13045.gramianOp_properties_of_pos`:
  coercivity, positive definiteness, and uniform invertibility on $[\tau_0, \infty)$ for
  $\tau_0 > 0$.
* `Papers.arxiv_2111_13045.not_isUnit_gramianOp_zero`,
  `Papers.arxiv_2111_13045.not_posDef_gramianOp_zero`,
  `Papers.arxiv_2111_13045.gramianOp_neg_def`:
  counterexamples showing $W(0) = 0$ is neither invertible nor positive definite and $W(\tau)$ is
  strictly negative definite for $\tau < 0$.

## Source correspondence

* `main.tex` (`arXiv:2111.13045v1`), Section 3
  (``):
  - `` — `isUnit_and_norm_ringInverse_le_of_selfAdjoint_coercive`
  - ``, ``, ``, ``,
    `` — `gramianOp`, `gramianOp_eq_controllabilityGramian`,
    `norm_gramianOp_le`, `isSelfAdjoint_gramianOp`, `inner_gramianOp`, `inner_gramianOp_self`,
    `integral_exp_neg_mul_le_inner_gramianOp`, `gramianOp_posDef`,
    `exists_kappa_gramianOp_uniform`, `gramianOp_properties_of_pos`

## Formalization Notes

* In Section 3 (`arXiv:2111.13045v1`), the Gramian lemma asserts positive definiteness and
  invertibility of $W(\tau)$ for every $\tau \in \mathbb{R}$. At $\tau = 0$ one has $W(0) = 0$,
  which is neither positive definite (`not_posDef_gramianOp_zero`) nor invertible
  (`not_isUnit_gramianOp_zero`), and for $\tau < 0$ the quadratic form is strictly negative on
  nonzero vectors (`gramianOp_neg_def`). The positive statements hold for every $\tau > 0$
  (`gramianOp_properties_of_pos`).
-/

public section

noncomputable section

open MeasureTheory Set PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2111_13045

/-! ### Operator Invertibility for Self-Adjoint Coercive Operators -/

/-- A self-adjoint bounded linear operator `L` on a real Hilbert space satisfying
`kappa * ‖x‖ ≤ ‖L x‖` for some `kappa > 0` and all `x` is invertible with
`‖Ring.inverse L‖ ≤ kappa⁻¹`. -/
theorem isUnit_and_norm_ringInverse_le_of_selfAdjoint_coercive
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    {L : ℋ →L[ℝ] ℋ} (hsa : IsSelfAdjoint L) {kappa : ℝ} (hkappa : 0 < kappa)
    (hbound : ∀ x : ℋ, kappa * ‖x‖ ≤ ‖L x‖) :
    IsUnit L ∧ ‖Ring.inverse L‖ ≤ kappa⁻¹ := by
  have hinj : Function.Injective (ContinuousLinearMap.adjoint L) := by
    rw [hsa.adjoint_eq]
    intro x y hxy
    have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle : kappa * ‖x - y‖ ≤ 0 := by simpa [h0] using hbound (x - y)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hkappa))
  exact ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le
    (inv_nonneg.mpr hkappa.le) (fun x ↦ (le_inv_mul_iff₀ hkappa).mpr (hbound x)) hinj

/-! ### Controllability Gramian `W(τ)` and Basic Properties -/

private lemma continuous_expOp_neg (lam : ℝ) :
    Continuous fun s : ℝ ↦ expOp (systemOp lam) (-s) :=
  (differentiable_exp_smul_const ℝ (systemOp lam)).continuous.comp continuous_neg

private lemma continuous_gramianIntegrand (lam : ℝ) :
    Continuous fun s : ℝ ↦
      (expOp (systemOp lam) (-s)).comp
        (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s))) := by
  have hexp := continuous_expOp_neg lam
  have hadj : Continuous fun s : ℝ ↦
      ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s)) :=
    ContinuousLinearMap.adjoint.continuous.comp hexp
  change Continuous fun s : ℝ ↦
    expOp (systemOp lam) (-s) * ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s))
  exact hexp.mul hadj

private lemma intervalIntegrable_gramianIntegrand (lam tau : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦
        (expOp (systemOp lam) (-s)).comp
          (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s))))
      volume 0 tau :=
  (continuous_gramianIntegrand lam).intervalIntegrable 0 tau

/-- The controllability Gramian operator
`W(tau) = ∫ s in (0 : ℝ)..tau, expOp (systemOp lam) (-s) ∘ (expOp (systemOp lam) (-s))†`
on `ℓ²(ℕ, ℝ)`. -/
@[expose] def gramianOp (lam tau : ℝ) : SeqL2 →L[ℝ] SeqL2 :=
  ∫ s in (0 : ℝ)..tau,
    (expOp (systemOp lam) (-s)).comp (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s)))

/-- Unfolding of `gramianOp`. -/
theorem gramianOp_def (lam tau : ℝ) :
    gramianOp lam tau =
      ∫ s in (0 : ℝ)..tau,
        (expOp (systemOp lam) (-s)).comp
          (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s))) := rfl

/-- At `tau = 0`, the controllability Gramian vanishes: `gramianOp lam 0 = 0`. -/
@[simp, grind =]
theorem gramianOp_zero (lam : ℝ) : gramianOp lam 0 = 0 := by
  simp [gramianOp]

/-- Pointwise evaluation of `gramianOp` via Bochner interval integration. -/
theorem gramianOp_apply (lam tau : ℝ) (y : SeqL2) :
    gramianOp lam tau y =
      ∫ s in (0 : ℝ)..tau,
        expOp (systemOp lam) (-s) (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s)) y) := by
  rw [gramianOp, ContinuousLinearMap.intervalIntegral_apply
    (intervalIntegrable_gramianIntegrand lam tau)]
  rfl

/-- Agreement of `gramianOp` with `SemilinearControl.controllabilityGramian` for the
bounded-generator semigroup `ofBounded (-(systemOp lam))` whenever `0 ≤ tau`. -/
theorem gramianOp_eq_controllabilityGramian (lam : ℝ) {tau : ℝ} (htau : 0 ≤ tau) :
    gramianOp lam tau =
      SemilinearControl.controllabilityGramian
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (-(systemOp lam)))
        (ContinuousLinearMap.id ℝ SeqL2) tau := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [gramianOp_apply, SemilinearControl.controllabilityGramian_apply
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (-(systemOp lam)))
    (ContinuousLinearMap.id ℝ SeqL2) htau]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le htau] at hs
  have hofB :
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (-(systemOp lam))).realOperator s =
        expOp (systemOp lam) (-s) := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg
      (-(systemOp lam)) hs.1, expOp_def, smul_neg, neg_smul]
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.hilbertAdjoint_realOperator, hofB,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- Operator norm estimate `‖gramianOp lam tau‖ ≤ ∫ t in 0..tau, exp (2 * t * (1 - lam))`
for `0 ≤ tau`. -/
theorem norm_gramianOp_le (lam : ℝ) {tau : ℝ} (htau : 0 ≤ tau) :
    ‖gramianOp lam tau‖ ≤ ∫ t in (0 : ℝ)..tau, Real.exp (2 * t * (1 - lam)) := by
  rw [gramianOp]
  refine intervalIntegral.norm_integral_le_of_norm_le htau
    (Filter.Eventually.of_forall fun t ht ↦ ?_) ?_
  · have hnorm : ‖expOp (systemOp lam) (-t)‖ ≤ Real.exp (t * (1 - lam)) := by
      have h := norm_expOp_systemOpLp_le 2 lam (-t)
      rw [abs_neg, abs_of_nonneg ht.1.le] at h
      exact h.trans_eq (congrArg Real.exp (by ring))
    calc ‖(expOp (systemOp lam) (-t)).comp
            (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t)))‖
        ≤ ‖expOp (systemOp lam) (-t)‖ *
            ‖ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖expOp (systemOp lam) (-t)‖ * ‖expOp (systemOp lam) (-t)‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ Real.exp (t * (1 - lam)) * Real.exp (t * (1 - lam)) :=
          mul_le_mul hnorm hnorm (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * t * (1 - lam)) := by
          rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable 0 tau

/-- Explicit adjoint of `expOp (systemOp lam) t` via `expOp (adjoint leftShiftL2) t`. -/
theorem adjoint_expOp_systemOp (lam t : ℝ) :
    ContinuousLinearMap.adjoint (expOp (systemOp lam) t) =
      Real.exp (lam * t) • expOp (ContinuousLinearMap.adjoint leftShiftL2) t := by
  rw [expOp_systemOpLp 2 lam t, map_smul, adjoint_expOp]

/-- Bilinear form identity for `gramianOp` valid for all `tau : ℝ`. -/
theorem inner_gramianOp (lam tau : ℝ) (y z : SeqL2) :
    inner ℝ (gramianOp lam tau y) z =
      ∫ t in (0 : ℝ)..tau,
        Real.exp (-2 * t * lam) *
          inner ℝ (expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y)
            (expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) z) := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦
        expOp (systemOp lam) (-s) (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-s)) y))
      volume 0 tau :=
    ((continuous_gramianIntegrand lam).clm_apply continuous_const).intervalIntegrable 0 tau
  have hcomm := (innerSL ℝ z).intervalIntegral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  rw [gramianOp_apply, real_inner_comm, ← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  conv_lhs =>
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm, adjoint_expOp_systemOp]
    simp only [smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, ← Real.exp_add]
  congr 1
  exact congrArg Real.exp (by ring)

/-- `gramianOp lam tau` is self-adjoint for every `tau : ℝ`. -/
theorem isSelfAdjoint_gramianOp (lam tau : ℝ) : IsSelfAdjoint (gramianOp lam tau) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun y z ↦ by
    change inner ℝ (gramianOp lam tau y) z = inner ℝ y (gramianOp lam tau z)
    rw [inner_gramianOp]
    conv_rhs => rw [real_inner_comm, inner_gramianOp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [real_inner_comm]

/-- Quadratic form identity for `gramianOp` valid for all `tau : ℝ`. -/
theorem inner_gramianOp_self (lam tau : ℝ) (y : SeqL2) :
    inner ℝ (gramianOp lam tau y) y =
      ∫ t in (0 : ℝ)..tau,
        Real.exp (-2 * t * lam) *
          ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_gramianOp lam tau y y

/-- Energy integral identity `∫ t in 0..tau, ‖(expOp (systemOp lam) (-t))† z‖² = ⟪W(tau) z, z⟫`
valid for all `tau : ℝ`. -/
theorem integral_norm_sq_adjoint_expOp_systemOp (lam tau : ℝ) (z : SeqL2) :
    ∫ t in (0 : ℝ)..tau, ‖ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t)) z‖ ^ 2 =
      inner ℝ (gramianOp lam tau z) z := by
  rw [inner_gramianOp_self]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [adjoint_expOp_systemOp, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul]
  congr 1
  exact congrArg Real.exp (by ring)

/-- Positive semidefiniteness of `gramianOp lam tau` for `0 ≤ tau`. -/
theorem inner_gramianOp_nonneg (lam : ℝ) {tau : ℝ} (htau : 0 ≤ tau) (y : SeqL2) :
    0 ≤ inner ℝ (gramianOp lam tau y) y := by
  rw [inner_gramianOp_self]
  exact intervalIntegral.integral_nonneg htau fun t _ ↦
    mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

/-- Self-adjointness of `Ring.inverse (gramianOp lam tau)` for every `tau : ℝ`. -/
theorem isSelfAdjoint_ringInverse_gramianOp (lam tau : ℝ) :
    IsSelfAdjoint (Ring.inverse (gramianOp lam tau)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.ringInverse_adjoint,
    (isSelfAdjoint_gramianOp lam tau).adjoint_eq]

/-! ### Coercivity, Positive Definiteness, and Uniform Invertibility for `τ > 0` -/

private lemma norm_expOp_adjoint_leftShiftL2_le (t : ℝ) :
    ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) t‖ ≤ Real.exp |t| := by
  refine (norm_expOp_le _ t).trans (Real.exp_le_exp.mpr ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_right (abs_nonneg t) (norm_leftShiftLp_le 2)

private lemma exp_neg_mul_norm_sq_le_integrand (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) (y : SeqL2) :
    Real.exp (-2 * (1 + lam) * t) * ‖y‖ ^ 2 ≤
      Real.exp (-2 * t * lam) *
        ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ ^ 2 := by
  have hy_eq :
      y = expOp (ContinuousLinearMap.adjoint leftShiftL2) t
        (expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y) :=
    (expOp_apply_neg_apply _ t y).symm
  have hnorm_le :
      ‖y‖ ≤ Real.exp t * ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ := by
    calc ‖y‖ = ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) t
          (expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y)‖ := by rw [← hy_eq]
      _ ≤ ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) t‖ *
            ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp t * ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ := by
          gcongr
          simpa only [abs_of_nonneg ht] using norm_expOp_adjoint_leftShiftL2_le t
  have hlow :
      Real.exp (-t) * ‖y‖ ≤ ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ := by
    calc Real.exp (-t) * ‖y‖
        ≤ Real.exp (-t) *
            (Real.exp t * ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.exp_nonneg _)
      _ = ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hsq :
      Real.exp (-2 * t) * ‖y‖ ^ 2 ≤
        ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ ^ 2 := by
    calc Real.exp (-2 * t) * ‖y‖ ^ 2
        = (Real.exp (-t) * ‖y‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 1; exact congrArg Real.exp (by ring)
      _ ≤ ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hlow 2
  calc Real.exp (-2 * (1 + lam) * t) * ‖y‖ ^ 2
      = Real.exp (-2 * t * lam) * (Real.exp (-2 * t) * ‖y‖ ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 1; exact congrArg Real.exp (by ring)
    _ ≤ Real.exp (-2 * t * lam) *
          ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)

private lemma continuous_gramianQuadIntegrand (lam : ℝ) (y : SeqL2) :
    Continuous fun t : ℝ ↦
      Real.exp (-2 * t * lam) *
        ‖expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y‖ ^ 2 := by
  have hexp_adj :
      Continuous fun t : ℝ ↦ expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) :=
    (differentiable_exp_smul_const ℝ
      (ContinuousLinearMap.adjoint leftShiftL2)).continuous.comp continuous_neg
  exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul
    continuous_const)).mul ((hexp_adj.clm_apply continuous_const).norm.pow 2)

/-- Explicit integral coercivity lower bound for `gramianOp lam tau` when `0 ≤ tau`. -/
theorem integral_exp_neg_mul_le_inner_gramianOp (lam : ℝ) {tau : ℝ} (htau : 0 ≤ tau)
    (y : SeqL2) :
    (∫ t in (0 : ℝ)..tau, Real.exp (-2 * (1 + lam) * t)) * ‖y‖ ^ 2 ≤
      inner ℝ (gramianOp lam tau y) y := by
  rw [inner_gramianOp_self, ← intervalIntegral.integral_mul_const]
  have hcont_lhs : Continuous fun t : ℝ ↦ Real.exp (-2 * (1 + lam) * t) * ‖y‖ ^ 2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  exact intervalIntegral.integral_mono_on htau (hcont_lhs.intervalIntegrable 0 tau)
    ((continuous_gramianQuadIntegrand lam y).intervalIntegrable 0 tau)
    fun t ht ↦ exp_neg_mul_norm_sq_le_integrand lam ht.1 y

/-- Strict positive definiteness of `gramianOp lam tau` for every `tau > 0`. -/
theorem gramianOp_posDef {lam tau : ℝ} (htau : 0 < tau) {y : SeqL2} (hy : y ≠ 0) :
    0 < inner ℝ (gramianOp lam tau y) y := by
  have hint_pos : 0 < ∫ t in (0 : ℝ)..tau, Real.exp (-2 * (1 + lam) * t) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 tau)
      (fun t ↦ Real.exp_pos _) htau
  have hnorm_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  exact (mul_pos hint_pos hnorm_pos).trans_le
    (integral_exp_neg_mul_le_inner_gramianOp lam htau.le y)

private lemma coercivity_norm_bound {W : SeqL2 →L[ℝ] SeqL2} {kappa : ℝ}
    (hcoer : ∀ y : SeqL2, kappa * ‖y‖ ^ 2 ≤ inner ℝ (W y) y) (y : SeqL2) :
    kappa * ‖y‖ ≤ ‖W y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h : kappa * ‖y‖ ^ 2 ≤ ‖W y‖ * ‖y‖ := (hcoer y).trans (real_inner_le_norm (W y) y)
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy)).mp (by nlinarith)

/-- Uniform coercivity and invertibility of `gramianOp lam tau` on `[tau0, ∞)` for any
`tau0 > 0`, with coercivity constant `kappa > 0` independent of `tau ≥ tau0`. -/
theorem exists_kappa_gramianOp_uniform (lam : ℝ) {tau0 : ℝ} (htau0 : 0 < tau0) :
    ∃ kappa > 0, ∀ {tau : ℝ}, tau0 ≤ tau →
      (∀ y : SeqL2, kappa * ‖y‖ ^ 2 ≤ inner ℝ (gramianOp lam tau y) y) ∧
      (∀ y : SeqL2, kappa * ‖y‖ ≤ ‖gramianOp lam tau y‖) ∧
      IsUnit (gramianOp lam tau) ∧
      ‖Ring.inverse (gramianOp lam tau)‖ ≤ kappa⁻¹ := by
  let kappa : ℝ := ∫ t in (0 : ℝ)..tau0, Real.exp (-2 * (1 + lam) * t)
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-2 * (1 + lam) * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hkappa : 0 < kappa :=
    intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable 0 tau0)
      (fun t ↦ Real.exp_pos _) htau0
  refine ⟨kappa, hkappa, fun {tau} htau ↦ ?_⟩
  have htau_nn : 0 ≤ tau := htau0.le.trans htau
  have hmono : kappa ≤ ∫ t in (0 : ℝ)..tau, Real.exp (-2 * (1 + lam) * t) :=
    intervalIntegral.integral_mono_interval le_rfl htau0.le htau
      (Filter.Eventually.of_forall fun t ↦ (Real.exp_pos _).le) (hcont.intervalIntegrable 0 tau)
  have hcoer : ∀ y : SeqL2, kappa * ‖y‖ ^ 2 ≤ inner ℝ (gramianOp lam tau y) y := fun y ↦
    (mul_le_mul_of_nonneg_right hmono (sq_nonneg _)).trans
      (integral_exp_neg_mul_le_inner_gramianOp lam htau_nn y)
  have hbound : ∀ y : SeqL2, kappa * ‖y‖ ≤ ‖gramianOp lam tau y‖ :=
    coercivity_norm_bound hcoer
  have ⟨hunit, hinv⟩ := isUnit_and_norm_ringInverse_le_of_selfAdjoint_coercive
    (isSelfAdjoint_gramianOp lam tau) hkappa hbound
  exact ⟨hcoer, hbound, hunit, hinv⟩

/-- Combined Gramian properties for every `tau > 0`: self-adjointness, strict positive
definiteness, invertibility, and positive coercivity with inverse norm bound. -/
theorem gramianOp_properties_of_pos (lam : ℝ) {tau : ℝ} (htau : 0 < tau) :
    IsSelfAdjoint (gramianOp lam tau) ∧
    (∀ y : SeqL2, y ≠ 0 → 0 < inner ℝ (gramianOp lam tau y) y) ∧
    IsUnit (gramianOp lam tau) ∧
    ∃ kappa > 0,
      (∀ y : SeqL2, kappa * ‖y‖ ≤ ‖gramianOp lam tau y‖) ∧
      ‖Ring.inverse (gramianOp lam tau)‖ ≤ kappa⁻¹ := by
  obtain ⟨kappa, hkappa, hunif⟩ := exists_kappa_gramianOp_uniform lam htau
  obtain ⟨_, hbound, hunit, hinv⟩ := hunif le_rfl
  exact ⟨isSelfAdjoint_gramianOp lam tau, fun _ hy ↦ gramianOp_posDef htau hy, hunit,
    kappa, hkappa, hbound, hinv⟩

/-! ### Boundary Counterexamples at `τ = 0` and `τ < 0` -/

private lemma lp_single_zero_ne_zero : (lp.single 2 0 (1 : ℝ) : SeqL2) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : SeqL2 ↦ x 0) h
  simp at h0

/-- At `tau = 0`, `gramianOp lam 0 = 0` is not invertible on `ℓ²(ℕ, ℝ)`. -/
theorem not_isUnit_gramianOp_zero (lam : ℝ) : ¬ IsUnit (gramianOp lam 0) := by
  rw [gramianOp_zero]
  intro hunit
  have h01 : (0 : SeqL2 →L[ℝ] SeqL2) = 1 := by
    calc (0 : SeqL2 →L[ℝ] SeqL2) = 0 * ↑hunit.unit⁻¹ := (zero_mul _).symm
      _ = 1 := hunit.mul_val_inv
  have hev := congrArg
    (fun T : SeqL2 →L[ℝ] SeqL2 ↦ T (lp.single 2 0 (1 : ℝ) : SeqL2)) h01
  simp only [zero_apply, one_apply_eq_self] at hev
  exact lp_single_zero_ne_zero hev.symm

/-- At `tau = 0`, `gramianOp lam 0 = 0` is not positive definite on `ℓ²(ℕ, ℝ)`. -/
theorem not_posDef_gramianOp_zero (lam : ℝ) :
    ¬ (∀ y : SeqL2, y ≠ 0 → 0 < inner ℝ (gramianOp lam 0 y) y) := by
  intro hpos
  have h := hpos (lp.single 2 0 (1 : ℝ) : SeqL2) lp_single_zero_ne_zero
  simp only [gramianOp_zero, zero_apply, inner_zero_left, lt_self_iff_false] at h

/-- For `tau < 0`, `gramianOp lam tau` is strictly negative definite:
`inner ℝ (gramianOp lam tau y) y < 0` for every nonzero `y : SeqL2`. -/
theorem gramianOp_neg_def {lam tau : ℝ} (htau : tau < 0) {y : SeqL2} (hy : y ≠ 0) :
    inner ℝ (gramianOp lam tau y) y < 0 := by
  rw [inner_gramianOp_self, intervalIntegral.integral_symm tau 0, neg_lt_zero]
  refine intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_gramianQuadIntegrand lam y).intervalIntegrable tau 0) ?_ htau
  intro t
  have hne : expOp (ContinuousLinearMap.adjoint leftShiftL2) (-t) y ≠ 0 := by
    intro hzero
    apply hy
    rw [← expOp_apply_neg_apply (ContinuousLinearMap.adjoint leftShiftL2) t y, hzero, map_zero]
  exact mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hne))

end Papers.arxiv_2111_13045

end
