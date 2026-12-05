module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "A Unified Convergence Rate
   Analysis of The Accelerated Smoothed Gap Reduction Algorithm", arXiv:2104.01314 (v2),
   https://arxiv.org/abs/2104.01314. Original paper copyright (c) 2021 Quoc Tran-Dinh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01314.LinearRates

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Counterexamples and Joint Composite Instantiation for ASGARD+ Linear Convergence

Formalization of explicit counterexamples refuting the unadjusted Case 3 formulas in Section 3.4
of Quoc Tran-Dinh, *A Unified Convergence Rate Analysis of The Accelerated Smoothed Gap Reduction
Algorithm* (`arXiv:2104.01314v2`), together with a non-degenerate joint composite instantiation
satisfying all primal and dual strong-convexity and Lipschitz-continuity hypotheses.

## Main declarations

* `Papers.arxiv_2104_01314.erratum_theorem3a_unadjusted_false`:
  refutes the unadjusted `(1 - τ) ^ k` exponent in `\eqref{eq:key_est40}`.
* `Papers.arxiv_2104_01314.erratum_theorem3a_missing_beta0_false`:
  refutes the omitted `β₀` numerator factor in `\eqref{eq:key_est40}`.
* `Papers.arxiv_2104_01314.erratum_theorem3b_unadjusted_false`:
  refutes the unadjusted `(1 - τ) ^ k` and `(1 + τ) ^ k` exponents in `\eqref{eq:key_est40b}`.
* `Papers.arxiv_2104_01314.erratum_theorem3c_unadjusted_false`:
  refutes the `- D(\tilde{y}^0)` sign in `\bar{\mathcal{R}}_d^\star` in `\eqref{eq:key_est40c}`.
* `Papers.arxiv_2104_01314.case3_joint_huber_convergence`:
  joint intended-domain instantiation on `EuclideanSpace ℝ (Fin 2)` with
  `f = quadBallIndicator 1 2` and `g = huberBallLoss 1 2`.

## Source correspondence

Anchored to `OptLetter2021_Revision_June.tex` (`arXiv:2104.01314v2`):
* `\label{th:convergence_1b}`, `\eqref{eq:key_est40}`, `\eqref{eq:key_est40b}`,
  `\eqref{eq:key_est40c}` (lines 646–685):
  `erratum_theorem3a_unadjusted_false`, `erratum_theorem3a_missing_beta0_false`,
  `erratum_theorem3b_unadjusted_false`, `erratum_theorem3c_unadjusted_false`,
  `case3_joint_huber_convergence`.

## Formalization Notes

* In `\label{th:convergence_1b}` (Section 3.4, lines 646–685 of `arXiv:2104.01314v2`):
  1. Induction from `𝒱_1(x)` to `𝒱_k(x)` and the update `β_k = β_{k - 1} / (1 + τ)` yield exponents
     `k - 1` (rather than `k`) in `(1 - τ) ^ (k - 1)` and `(1 + τ) ^ (k - 1)` across
     `\eqref{eq:key_est40}`, `\eqref{eq:key_est40b}`, and `\eqref{eq:key_est40c}`, and
     `\eqref{eq:key_est40}` omits the numerator factor `β_0` in `β_0 / (2 * (1 + τ) ^ (k - 1))`
     (`erratum_theorem3a_unadjusted_false`, `erratum_theorem3a_missing_beta0_false`,
     `erratum_theorem3b_unadjusted_false`).
  2. In `\eqref{eq:key_est40c}` (line 664), `\bar{\mathcal{R}}_d^\star` writes
     `F_{β_0}(x^0) - D(\tilde{y}^0)` in place of `F_{β_0}(x^0) + D(\tilde{y}^0)`
     (`erratum_theorem3c_unadjusted_false`).
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2104_01314

/-! ### Counterexamples to unadjusted Case 3 formulas and joint composite instantiation -/

section CounterexamplesAndInstantiation

private def projCoordZero : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma norm_projCoordZero : ‖projCoordZero‖ = 1 ∧ projCoordZero ≠ 0 := by
  have he1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  have he2 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  have hle : ‖projCoordZero‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, projCoordZero, ContinuousLinearMap.smulRight_apply, norm_smul, he1, mul_one]
    exact PiLp.norm_apply_le x 0
  have hge : 1 ≤ ‖projCoordZero‖ := by
    have hbound := projCoordZero.le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have happ : projCoordZero (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      simp [projCoordZero]
    rwa [happ, he1, he2, mul_one] at hbound
  have hnorm : ‖projCoordZero‖ = 1 := le_antisymm hle hge
  exact ⟨hnorm, fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm⟩

private lemma norm_id_euclidean_succ (d : ℕ) :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 ∧
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
  have he : ‖EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  let _ : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by rw [← h, norm_zero] at he; norm_num at he⟩
  have hnorm : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
    ContinuousLinearMap.norm_id
  exact ⟨hnorm, fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm⟩

private lemma slater_of_forall_ne_top {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → EReal} {g : F → EReal}
    (hf0 : f 0 ≠ ⊤) (hg_fin : ∀ u : F, g u ≠ ⊤) (K : E →L[ℝ] F) :
    (0 : F) ∈ intrinsicInterior ℝ ({u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}) := by
  have huniv : {u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ ⟨u, hg_fin u, 0, ⟨0, hf0, K.map_zero⟩, sub_zero u⟩
  rw [huniv, TauCeti.intrinsicInterior_univ]; exact mem_univ 0

private lemma eq_of_mem_subdifferential_elasticNetReg_zero_one {p : ℕ}
    {x w : EuclideanSpace ℝ (Fin p)}
    (hw : w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
      (elasticNetReg 0 1) x) : w = x := by
  have hle := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin p))) (elasticNetReg_ne_bot 0 1)
    (elasticNetReg_ne_top 0 1 x)).mp hw w (elasticNetReg_ne_top 0 1 w)
  simp only [elasticNetReg_apply, zero_mul, zero_add, EReal.toReal_coe, innerₗ_apply_apply] at hle
  have hsq : ‖w - x‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real w x
  have hin : ⟪w - x, w⟫ = ‖w‖ ^ 2 - ⟪w, x⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm x w]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (w - x)]) (norm_nonneg _)))

private lemma asgardPrimalStep_elasticNetReg_zero_one {p n : ℕ}
    (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L)
    (xHat : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin n)) :
    asgardPrimalStep (elasticNetReg 0 1) K L xHat yNext =
      (1 / (L + 1)) • (L • xHat - ContinuousLinearMap.adjoint K yNext) := by
  set xNext := asgardPrimalStep (elasticNetReg 0 1) K L xHat yNext
  have heq := eq_of_mem_subdifferential_elasticNetReg_zero_one
    (smul_sub_mem_subdifferential_asgardPrimalStep
      (inGamma0_elasticNetReg le_rfl zero_le_one) K hL xHat yNext)
  have hlin : (L + 1) • xNext = L • xHat - ContinuousLinearMap.adjoint K yNext := by
    rw [add_smul, one_smul]
    conv_rhs => rw [← sub_add_cancel (L • xHat - ContinuousLinearMap.adjoint K yNext) (L • xNext)]
    rw [show L • xHat - ContinuousLinearMap.adjoint K yNext - L • xNext =
      L • (xHat - xNext) - ContinuousLinearMap.adjoint K yNext by rw [smul_sub]; abel, heq]; abel
  rw [← hlin, smul_smul, one_div_mul_cancel (by linarith : L + 1 ≠ 0), one_smul]

private lemma fenchelConjugate_elasticNetReg_zero_one {n : ℕ} :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (elasticNetReg 0 1) =
      elasticNetReg 0 1 := by
  ext y; refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin n))) fun u ↦ ?_
    simp only [innerₗ_apply_apply, elasticNetReg_apply, zero_mul, zero_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith [norm_sub_sq_real u y, sq_nonneg ‖u - y‖]
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (elasticNetReg 0 1) y y
    simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, elasticNetReg_apply, zero_mul,
      zero_add, ← EReal.coe_sub] at h
    rw [elasticNetReg_apply, zero_mul, zero_add]
    exact (EReal.coe_eq_coe_iff.mpr
      (by ring : 1 / 2 * ‖y‖ ^ 2 = ‖y‖ ^ 2 - 1 / 2 * ‖y‖ ^ 2)).trans_le h

private lemma smoothedGrad_elasticNetReg_zero_one {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (yDot u : EuclideanSpace ℝ (Fin n)) :
    smoothedGrad (elasticNetReg 0 1) β yDot u = (1 / (β + 1)) • (u + β • yDot) := by
  set yNext := smoothedGrad (elasticNetReg 0 1) β yDot u
  have hmem := sub_smul_smoothedGrad_mem_subdifferential_fenchelConjugate
    (inGamma0_elasticNetReg (p := n) le_rfl zero_le_one) hβ yDot u
  rw [fenchelConjugate_elasticNetReg_zero_one] at hmem
  have heq : u - β • (yNext - yDot) = yNext :=
    eq_of_mem_subdifferential_elasticNetReg_zero_one hmem
  have hlin : (β + 1) • yNext = u + β • yDot := by
    rw [add_smul, one_smul]
    calc β • yNext + yNext = β • yNext + (u - β • (yNext - yDot)) := by rw [heq]
      _ = u + β • yDot := by rw [smul_sub]; abel
  rw [← hlin, smul_smul, one_div_mul_cancel (by linarith : β + 1 ≠ 0), one_smul]

private lemma huberBallLoss_zero_and_smoothed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μg β : ℝ} (hμg : 0 < μg) (hβ : 0 < β) :
    huberBallLoss μg 1 (0 : H) = 0 ∧ smoothedGrad (huberBallLoss μg 1) β (0 : H) 0 = 0 ∧
      smoothedFunc (huberBallLoss μg 1) β (0 : H) 0 = 0 := by
  have hg0 : huberBallLoss μg 1 (0 : H) = 0 := by
    rw [huberBallLoss_def]; refine le_antisymm ?_ ?_
    · simpa using fenchelConjugate_quadBallIndicator_le_mul_norm hμg.le 1 (0 : H)
    · simpa [quadBallIndicator_zero μg zero_le_one] using
        TauCeti.sub_le_fenchelConjugate (innerₗ H) (quadBallIndicator μg (1 : ℝ)) 0 0
  have hg_pcc := inGamma0_huberBallLoss (H := H) hμg.le 1
  have hsf_le : smoothedFunc (huberBallLoss μg 1) β (0 : H) 0 ≤ 0 := by
    simpa [hg0] using smoothedFunc_le_toReal hg_pcc hβ (0 : H) (huberBallLoss_ne_top hμg.le 1 0)
  have hgc0 : TauCeti.fenchelConjugate (innerₗ H) (huberBallLoss μg 1) (0 : H) = 0 := by
    rw [fenchelConjugate_huberBallLoss hμg.le 1, NNReal.coe_one,
      quadBallIndicator_zero μg zero_le_one]
  have hgrad0 : (0 : H) = smoothedGrad (huberBallLoss μg 1) β (0 : H) 0 :=
    eq_smoothedGrad_of_smoothedFunc_le hg_pcc hβ 0 0 0
      ((fenchelConjugate_huberBallLoss_ne_top_iff hμg.le 1 0).mpr (by simp))
      (by simpa [hgc0] using hsf_le)
  have hsf0 : smoothedFunc (huberBallLoss μg 1) β (0 : H) 0 = 0 := by
    rw [smoothedFunc_eq_eval_smoothedGrad hg_pcc hβ 0 0, ← hgrad0, hgc0]; simp
  exact ⟨hg0, hgrad0.symm, hsf0⟩

private lemma projCoordZero_huber_step_one {μg β₀ : ℝ} (hμg : 0 < μg) (hβ₀ : 0 < β₀) :
    let E := EuclideanSpace ℝ (Fin 2); let F := EuclideanSpace ℝ (Fin 1)
    let f : E → EReal := elasticNetReg 0 1; let g : F → EReal := huberBallLoss μg 1
    let K := projCoordZero; let τ := asgardLinearTau K 1 μg
    let x₀ : E := WithLp.toLp 2 ![0, 1]; let s₁ := asgardState f g K 1 μg (fun _ ↦ τ) β₀ x₀ 0 0 1
    IsSaddlePoint f g K 0 0 ∧
      (0 : F) ∈ intrinsicInterior ℝ ({u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}) ∧
      K x₀ = 0 ∧ s₁.y = 0 ∧ s₁.yTilde = 0 ∧ s₁.x = (1 / (1 + μg + β₀)) • x₀ ∧
      asgardLinearPrimalInitPoint f g K 1 μg β₀ x₀ 0 0 0 =
        (1 - τ) / 2 + τ ^ 2 / (2 * (μg + β₀)) ∧
      gapFunc f g K {0} {0} s₁.x s₁.yTilde = 1 / (2 * (1 + μg + β₀) ^ 2) ∧
      (primalObj f g K s₁.x).toReal - (primalOptVal f g K).toReal =
        1 / (2 * (1 + μg + β₀) ^ 2) := by
  intro E F f g K τ x₀ s₁
  have hK := norm_projCoordZero
  obtain ⟨hg0, hgrad0, hsf0⟩ := huberBallLoss_zero_and_smoothed (H := F) hμg hβ₀
  have hgc_eq : TauCeti.fenchelConjugate (innerₗ F) g = quadBallIndicator μg 1 := by
    simpa [g] using fenchelConjugate_huberBallLoss (H := F) hμg.le 1
  have hsp : IsSaddlePoint f g K 0 0 := by
    refine isSaddlePoint_iff.mpr ⟨elasticNetReg_ne_top 0 1 0,
      (fenchelConjugate_huberBallLoss_ne_top_iff hμg.le 1 0).mpr (by simp), fun x _ y hy ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by
      simpa [NNReal.coe_one] using (fenchelConjugate_huberBallLoss_ne_top_iff hμg.le 1 y).mp hy
    simp only [saddleLagrangian_apply, f, elasticNetReg_apply, zero_mul, zero_add, norm_zero, sq,
      EReal.toReal_zero, EReal.toReal_coe, map_zero, inner_zero_left, inner_zero_right, hgc_eq,
      quadBallIndicator_zero μg zero_le_one, quadBallIndicator_of_le μg hy_norm]
    exact ⟨by linarith [mul_nonneg (div_nonneg hμg.le zero_le_two) (mul_self_nonneg ‖y‖)],
      by linarith [mul_self_nonneg ‖x‖]⟩
  have hslater := slater_of_forall_ne_top (elasticNetReg_ne_top 0 1 (0 : E))
    (huberBallLoss_ne_top hμg.le 1) K
  have hx₀_single : x₀ = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [x₀, EuclideanSpace.single]
  have hx₀_norm : ‖x₀‖ = 1 := hx₀_single ▸ EuclideanSpace.orthonormal_single.1 1
  have hKx₀ : K x₀ = 0 := by rw [hx₀_single]; simp [K, projCoordZero]
  have hy₁ : s₁.y = 0 := by
    dsimp only [s₁]
    rw [asgardState_succ_y, asgardState_zero, asgardBeta_zero,
      asgardDualStep_eq_smoothedGrad, hKx₀]
    exact hgrad0
  have hyTilde₁ : s₁.yTilde = 0 := by
    dsimp only [s₁]
    rw [asgardState_succ_yTilde, asgardState_zero]
    change (1 - τ) • (0 : F) + τ • s₁.y = 0
    rw [hy₁, smul_zero, smul_zero, add_zero]
  have hL₀ : asgardL K μg (fun _ ↦ τ) β₀ 0 = 1 / (μg + β₀) := by rw [asgardL_zero, hK.1, one_pow]
  have hL₀_pos : 0 < asgardL K μg (fun _ ↦ τ) β₀ 0 := by rw [hL₀]; positivity
  have hx₁ : s₁.x = (1 / (1 + μg + β₀)) • x₀ := by
    dsimp only [s₁]
    rw [asgardState_succ_x, ← asgardState_succ_y (f := f), asgardState_zero]
    dsimp only
    rw [hy₁, asgardPrimalStep_elasticNetReg_zero_one K hL₀_pos x₀ 0, map_zero, sub_zero,
      smul_smul, hL₀]; congr 1
    field_simp [(by linarith : μg + β₀ ≠ 0), (by positivity : 1 / (μg + β₀) + 1 ≠ 0),
      (by linarith : 1 + μg + β₀ ≠ 0)]; ring
  have hinit : asgardLinearPrimalInitPoint f g K 1 μg β₀ x₀ 0 0 0 =
      (1 - τ) / 2 + τ ^ 2 / (2 * (μg + β₀)) := by
    rw [asgardLinearPrimalInitPoint_def, smoothedPrimal_apply, hKx₀, hsf0, add_zero,
      saddleLagrangian_apply]
    have hK1 : ‖K‖ = 1 := hK.1
    simp only [f, elasticNetReg_apply, zero_mul, zero_add, hx₀_norm, EReal.toReal_coe, norm_zero,
      sq, EReal.toReal_zero, map_zero, inner_zero_left, hgc_eq,
      quadBallIndicator_zero μg zero_le_one, sub_zero, hK1]; ring
  have hs₁_norm_sq : ‖s₁.x‖ ^ 2 = 1 / (1 + μg + β₀) ^ 2 := by
    rw [hx₁, norm_smul, Real.norm_of_nonneg (by positivity), hx₀_norm, mul_one, one_div_pow]
  have hKs₁ : K s₁.x = 0 := by rw [hx₁, map_smul, hKx₀, smul_zero]
  have hden_pos : 0 < (1 + μg + β₀) ^ 2 := by positivity
  have hgap : gapFunc f g K {0} {0} s₁.x s₁.yTilde = 1 / (2 * (1 + μg + β₀) ^ 2) := by
    have hset : {r : ℝ | ∃ xTilde ∈ ({0} : Set E), ∃ yTilde ∈ ({0} : Set F),
        r = saddleLagrangian f g K s₁.x yTilde - saddleLagrangian f g K xTilde s₁.yTilde} =
        {saddleLagrangian f g K s₁.x 0 - saddleLagrangian f g K 0 s₁.yTilde} := by ext r; simp
    rw [gapFunc_def, hset, csSup_singleton, hyTilde₁, saddleLagrangian_apply,
      saddleLagrangian_apply]
    simp only [f, elasticNetReg_apply, zero_mul, zero_add, hs₁_norm_sq, EReal.toReal_coe,
      norm_zero, sq, EReal.toReal_zero, map_zero, inner_zero_right, hgc_eq,
      quadBallIndicator_zero μg zero_le_one]; field_simp [hden_pos.ne']; ring
  have hprimal : (primalObj f g K s₁.x).toReal - (primalOptVal f g K).toReal =
      1 / (2 * (1 + μg + β₀) ^ 2) := by
    have hopt : (primalOptVal f g K).toReal = 0 := by
      rw [hsp.primalOptVal_eq_coe_saddleLagrangian
        (inGamma0_elasticNetReg le_rfl zero_le_one)
        (inGamma0_huberBallLoss hμg.le 1), EReal.toReal_coe, saddleLagrangian_apply,
        hgc_eq, quadBallIndicator_zero μg zero_le_one]; simp
    have hg0' : g 0 = 0 := hg0
    have hf_s₁ : f s₁.x = ((1 / 2 * (1 / (1 + μg + β₀) ^ 2) : ℝ) : EReal) := by
      simp [f, hs₁_norm_sq]
    rw [hopt, sub_zero, primalObj_apply, hKs₁, hg0', add_zero, hf_s₁, EReal.toReal_coe]
    field_simp [hden_pos.ne']
  exact ⟨hsp, hslater, hKx₀, hy₁, hyTilde₁, hx₁, hinit, hgap, hprimal⟩

/-- **Counterexample refuting the unadjusted `(1 - τ) ^ k` exponent in the Case 3 gap bound**:
on `E = EuclideanSpace ℝ (Fin 2)` and `F = EuclideanSpace ℝ (Fin 1)` with `μf = 1`, `μg = 8`,
`β₀ = 1`, `x₀ = (0, 1)`, `yTilde₀ = 0`, `yDot = 0`, `X = {0}`, `Y = {0}`, and `k = 1`, all
assumptions of the Case 3 gap convergence theorem hold, yet the unadjusted bound
`(1 - τ) ^ 1 * R̄_p + 1 / (2 * (1 + τ) ^ 1) * sup_{y ∈ Y} ‖yDot - y‖ ^ 2` is strictly smaller than
`gapFunc f g K X Y x^1 ỹ^1`. -/
theorem erratum_theorem3a_unadjusted_false :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      let E := EuclideanSpace ℝ (Fin 2); let F := EuclideanSpace ℝ (Fin 1)
      let f : E → EReal := elasticNetReg 0 1; let g : F → EReal := huberBallLoss 8 1
      let τ := asgardLinearTau K 1 8; let x₀ : E := WithLp.toLp 2 ![0, 1]
      let X : Set E := {0}; let Y : Set F := {0}
      let s₁ := asgardState f g K 1 8 (fun _ ↦ τ) 1 x₀ 0 0 1
      K ≠ 0 ∧ ‖K‖ = 1 ∧ VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
        VariationalAnalysis.IsStronglyConvexWith 1 f ∧
        VariationalAnalysis.IsStronglyConvexWith 8 (TauCeti.fenchelConjugate (innerₗ F) g) ∧
        (0 : F) ∈ intrinsicInterior ℝ ({u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}) ∧
        IsSaddlePoint f g K 0 0 ∧ (0 : E) ∈ X ∧ (0 : F) ∈ Y ∧
        X.Nonempty ∧ Y.Nonempty ∧ IsClosed X ∧ IsClosed Y ∧ IsBounded X ∧ IsBounded Y ∧
        Convex ℝ X ∧ Convex ℝ Y ∧
        X ⊆ {x : E | f x ≠ ⊤} ∧ Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤} ∧
        f x₀ ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ F) g 0 ≠ ⊤ ∧
        (1 - τ) ^ (1 : ℕ) * asgardLinearGapInit f g K 1 8 1 x₀ 0 0 X +
            1 / (2 * (1 + τ) ^ (1 : ℕ)) * sSup ((fun y : F ↦ ‖(0 : F) - y‖ ^ 2) '' Y) <
          gapFunc f g K X Y s₁.x s₁.yTilde := by
  refine ⟨projCoordZero, ?_⟩
  have hK := norm_projCoordZero
  have hμg : (0 : ℝ) < 8 := by norm_num
  obtain ⟨hsp, hslater, -, -, -, -, hinit, hgap, -⟩ := projCoordZero_huber_step_one hμg zero_lt_one
  refine ⟨hK.2, hK.1, inGamma0_elasticNetReg le_rfl zero_le_one,
    inGamma0_huberBallLoss hμg.le 1, isStronglyConvexWith_elasticNetReg le_rfl,
    isStronglyConvexWith_fenchelConjugate_huberBallLoss hμg.le 1, hslater, hsp,
    mem_singleton 0, mem_singleton 0, singleton_nonempty 0, singleton_nonempty 0,
    isClosed_singleton, isClosed_singleton, isBounded_singleton, isBounded_singleton,
    convex_singleton 0, convex_singleton 0, singleton_subset_iff.mpr (elasticNetReg_ne_top 0 1 0),
    singleton_subset_iff.mpr ((fenchelConjugate_huberBallLoss_ne_top_iff hμg.le 1 0).mpr (by simp)),
    elasticNetReg_ne_top 0 1 _,
    (fenchelConjugate_huberBallLoss_ne_top_iff hμg.le 1 0).mpr (by simp), ?_⟩
  set τ := asgardLinearTau projCoordZero 1 8
  have hτ_mem : τ ∈ Set.Ioo 0 1 := asgardLinearTau_mem_Ioo hK.2 zero_lt_one hμg
  have hτ_sq : τ ^ 2 = 8 / 9 := by
    rw [asgardLinearTau_sq projCoordZero zero_lt_one hμg, hK.1]; norm_num
  have hτ_gt : 47 / 50 < τ := by
    have hsq_lt : (47 / 50 : ℝ) ^ 2 < τ ^ 2 := by rw [hτ_sq]; norm_num
    nlinarith [hτ_mem.1]
  have hgap_init : asgardLinearGapInit (elasticNetReg 0 1) (huberBallLoss 8 1) projCoordZero 1 8 1
      (WithLp.toLp 2 ![0, 1]) 0 0 {0} = (1 - τ) / 2 + 4 / 81 := by
    rw [asgardLinearGapInit_def, image_singleton, csSup_singleton, hinit, hτ_sq]; ring
  have hsupY : sSup ((fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖(0 : _) - y‖ ^ 2) '' {0}) = 0 := by simp
  rw [hgap_init, hsupY, hgap]
  have hprod : (1 - τ) ^ (1 : ℕ) * ((1 - τ) / 2 + 4 / 81) < (3 / 50) * ((3 / 50) / 2 + 4 / 81) := by
    rw [pow_one]
    exact mul_lt_mul'' (by linarith) (by linarith)
      (sub_pos.mpr hτ_mem.2).le (by linarith [hτ_mem.2])
  linarith [show (3 / 50 : ℝ) * ((3 / 50) / 2 + 4 / 81) < 1 / (2 * (1 + 8 + 1) ^ 2) by norm_num]

/-- **Counterexample refuting the omitted `β₀` factor in the Case 3 gap bound**:
on `E = F = EuclideanSpace ℝ (Fin 1)` with `K = id`, `f = g = (1 / 2) ‖·‖ ^ 2` (`μf = μg = 1`),
`x₀ = 0`, `yTilde₀ = 0`, `‖yDot‖ = 1`, `β₀ = 10`, `X = {0}`, `Y = {0}`, and `k = 1`, omitting the
numerator factor `β₀` in `1 / (2 * (1 + τ) ^ m)` violates the gap bound for both `m = 1` and
`m = 0`. -/
theorem erratum_theorem3a_missing_beta0_false :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → EReal := elasticNetReg 0 1; let g : E → EReal := elasticNetReg 0 1
    let K := ContinuousLinearMap.id ℝ E; let τ := asgardLinearTau K 1 1
    let yDot : E := EuclideanSpace.single 0 1; let X : Set E := {0}; let Y : Set E := {0}
    let s₁ := asgardState f g K 1 1 (fun _ ↦ τ) 10 0 0 yDot 1
    K ≠ 0 ∧ ‖K‖ = 1 ∧ VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      VariationalAnalysis.IsStronglyConvexWith 1 f ∧
      VariationalAnalysis.IsStronglyConvexWith 1 (TauCeti.fenchelConjugate (innerₗ E) g) ∧
      (0 : E) ∈ intrinsicInterior ℝ ({u : E | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}) ∧
      IsSaddlePoint f g K 0 0 ∧ (0 : E) ∈ X ∧ (0 : E) ∈ Y ∧
      (1 - τ) ^ (1 : ℕ) * asgardLinearGapInit f g K 1 1 10 0 0 yDot X +
          1 / (2 * (1 + τ) ^ (1 : ℕ)) * sSup ((fun y : E ↦ ‖yDot - y‖ ^ 2) '' Y) <
        gapFunc f g K X Y s₁.x s₁.yTilde ∧
      (1 - τ) ^ (0 : ℕ) * asgardLinearGapInit f g K 1 1 10 0 0 yDot X +
          1 / (2 * (1 + τ) ^ (0 : ℕ)) * sSup ((fun y : E ↦ ‖yDot - y‖ ^ 2) '' Y) <
        gapFunc f g K X Y s₁.x s₁.yTilde := by
  intro E f g K τ yDot X Y s₁
  have hyDot_norm : ‖yDot‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  obtain ⟨hK_norm, hK_ne⟩ : ‖K‖ = 1 ∧ K ≠ 0 := norm_id_euclidean_succ 0
  have hgc_eq : TauCeti.fenchelConjugate (innerₗ E) g = elasticNetReg 0 1 :=
    fenchelConjugate_elasticNetReg_zero_one
  have hsp : IsSaddlePoint f g K 0 0 := by
    refine isSaddlePoint_iff.mpr ⟨elasticNetReg_ne_top 0 1 0,
      by rw [hgc_eq]; exact elasticNetReg_ne_top 0 1 0, fun x _ y _ ↦ ?_⟩
    simp only [saddleLagrangian_apply, hgc_eq, f, elasticNetReg_apply, zero_mul, zero_add,
      norm_zero, sq, EReal.toReal_coe, map_zero, inner_zero_left, inner_zero_right]
    exact ⟨by linarith [mul_self_nonneg ‖y‖], by linarith [mul_self_nonneg ‖x‖]⟩
  have hslater := slater_of_forall_ne_top (elasticNetReg_ne_top 0 1 (0 : E))
    (elasticNetReg_ne_top 0 1) K
  have hτ_mem : τ ∈ Set.Ioo 0 1 := asgardLinearTau_mem_Ioo hK_ne zero_lt_one zero_lt_one
  have hinit_nonpos : asgardLinearGapInit f g K 1 1 10 0 0 yDot X ≤ 0 := by
    rw [asgardLinearGapInit_def, show X = {0} from rfl, image_singleton, csSup_singleton,
      asgardLinearPrimalInitPoint_def, smoothedPrimal_apply]
    have hsf_le : smoothedFunc g 10 yDot (K 0) ≤ 0 := by
      simpa [g, K] using smoothedFunc_le_toReal (inGamma0_elasticNetReg le_rfl
        zero_le_one) (by norm_num : (0 : ℝ) < 10) yDot (elasticNetReg_ne_top 0 1 (K 0))
    have hlag0 : saddleLagrangian f g K 0 0 = 0 := by simp [f, hgc_eq]
    have hf0 : (f 0).toReal = 0 := by simp [f]
    have hzero_dist : ‖K‖ ^ 2 * τ ^ 2 / (2 * (1 + 10)) * ‖(0 : E) - 0‖ ^ 2 = 0 := by simp
    rw [hf0, zero_add, hlag0, sub_zero, hzero_dist, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτ_mem.2.le) hsf_le
  have hy₁ : s₁.y = (10 / 11 : ℝ) • yDot := by
    dsimp only [s₁]
    rw [asgardState_succ_y, asgardState_zero, asgardBeta_zero, asgardDualStep_eq_smoothedGrad,
      K.map_zero, smoothedGrad_elasticNetReg_zero_one (by norm_num : (0 : ℝ) < 10) yDot 0,
      zero_add, smul_smul]
    norm_num
  have hL₀ : asgardL K 1 (fun _ ↦ τ) 10 0 = 1 / 11 := by rw [asgardL_zero, hK_norm]; norm_num
  have hx₁ : s₁.x = (-5 / 6 : ℝ) • yDot := by
    dsimp only [s₁]
    rw [asgardState_succ_x, ← asgardState_succ_y (f := f), asgardState_zero]
    dsimp only
    have hL₀_pos : 0 < asgardL K 1 (fun _ ↦ τ) 10 0 := by rw [hL₀]; norm_num
    rw [asgardPrimalStep_elasticNetReg_zero_one K hL₀_pos 0 s₁.y, smul_zero, zero_sub,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hy₁, hL₀, smul_neg, smul_smul,
      ← neg_smul]; norm_num
  have hyTilde₁ : s₁.yTilde = (τ * (10 / 11)) • yDot := by
    dsimp only [s₁]
    rw [asgardState_succ_yTilde, asgardState_zero]
    dsimp only
    rw [hy₁, smul_zero, zero_add, smul_smul]
  have hτ_sq : τ ^ 2 = 1 / 2 := by
    rw [asgardLinearTau_sq K zero_lt_one zero_lt_one, hK_norm]; norm_num
  have hgap_val : gapFunc f g K X Y s₁.x s₁.yTilde = 25 / 72 + 25 / 121 := by
    have hset : {r : ℝ | ∃ xTilde ∈ X, ∃ yTilde ∈ Y,
        r = saddleLagrangian f g K s₁.x yTilde - saddleLagrangian f g K xTilde s₁.yTilde} =
        {saddleLagrangian f g K s₁.x 0 - saddleLagrangian f g K 0 s₁.yTilde} := by
      ext r; simp [X, Y]
    rw [gapFunc_def, hset, csSup_singleton, saddleLagrangian_apply, saddleLagrangian_apply,
      hx₁, hyTilde₁]
    simp only [hgc_eq, f, elasticNetReg_apply, zero_mul, zero_add, norm_smul, Real.norm_eq_abs,
      hyDot_norm, mul_one, EReal.toReal_coe, norm_zero, sq, map_zero, inner_zero_left,
      inner_zero_right]
    have habs1 : |(-5 / 6 : ℝ)| * |(-5 / 6 : ℝ)| = 25 / 36 := by norm_num
    have habs2 : |τ * (10 / 11)| * |τ * (10 / 11)| = (10 / 11) ^ 2 * τ ^ 2 := by
      rw [← sq, sq_abs]; ring
    rw [habs1, habs2, hτ_sq]; norm_num
  have hsupY : sSup ((fun y : E ↦ ‖yDot - y‖ ^ 2) '' Y) = 1 := by simp [Y, hyDot_norm]
  refine ⟨hK_ne, hK_norm, inGamma0_elasticNetReg le_rfl zero_le_one,
    inGamma0_elasticNetReg le_rfl zero_le_one,
    isStronglyConvexWith_elasticNetReg le_rfl,
    hgc_eq ▸ isStronglyConvexWith_elasticNetReg le_rfl, hslater, hsp,
    mem_singleton 0, mem_singleton 0, ?_, ?_⟩
  · simp only [pow_one, hsupY, mul_one, hgap_val]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτ_mem.2.le) hinit_nonpos
    have h2 : 1 / (2 * (1 + τ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith [hτ_mem.1]) zero_lt_two]; linarith [hτ_mem.1]
    linarith [show (1 / 2 : ℝ) < 25 / 72 + 25 / 121 by norm_num]
  · simp only [pow_zero, one_mul, mul_one, hsupY, hgap_val]
    linarith [show (1 / 2 : ℝ) < 25 / 72 + 25 / 121 by norm_num]

/-- **Counterexample refuting the unadjusted `(1 - τ) ^ k` and `(1 + τ) ^ k` exponents in the
Case 3 primal residual bound**: on `E = EuclideanSpace ℝ (Fin 2)` and
`F = EuclideanSpace ℝ (Fin 1)` with `f = (1 / 2) ‖·‖ ^ 2` (`μf = 1`), `g = huberBallLoss 15 1`
(`μg = 15`, `Mg = 1`), `x₀ = (0, 1)`, `yTilde₀ = 0`, `yDot = 0`, `β₀ = 1 / 10000`, and `k = 1`,
every assumption of the Case 3 primal convergence theorem holds, yet the unadjusted bound
`(1 - τ) ^ 1 * R̄_p^⋆ + β₀ / (2 * (1 + τ) ^ 1) * (‖yDot‖ + Mg) ^ 2` is strictly smaller than
`F(x^1) - F⋆`. -/
theorem erratum_theorem3b_unadjusted_false :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      let E := EuclideanSpace ℝ (Fin 2); let F := EuclideanSpace ℝ (Fin 1)
      let f : E → EReal := elasticNetReg 0 1; let g : F → EReal := huberBallLoss 15 1
      let τ := asgardLinearTau K 1 15; let x₀ : E := WithLp.toLp 2 ![0, 1]
      let β₀ : ℝ := 1 / 10000; let s₁ := asgardState f g K 1 15 (fun _ ↦ τ) β₀ x₀ 0 0 1
      K ≠ 0 ∧ ‖K‖ = 1 ∧ VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
        VariationalAnalysis.IsStronglyConvexWith 1 f ∧
        VariationalAnalysis.IsStronglyConvexWith 15 (TauCeti.fenchelConjugate (innerₗ F) g) ∧
        LipschitzOnWith 1 (fun u ↦ (g u).toReal) {u : F | g u ≠ ⊤} ∧
        (0 : F) ∈ intrinsicInterior ℝ ({u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}) ∧
        IsSaddlePoint f g K 0 0 ∧ f x₀ ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ F) g 0 ≠ ⊤ ∧
        K x₀ = 0 ∧ s₁.y = 0 ∧ asgardL K 15 (fun _ ↦ τ) β₀ 0 = 1 / (15 + β₀) ∧
        s₁.x = (1 / (16 + β₀)) • x₀ ∧
        (1 - τ) ^ (1 : ℕ) * asgardLinearPrimalInit f g K 1 15 β₀ x₀ 0 0 0 +
            β₀ / (2 * (1 + τ) ^ (1 : ℕ)) * (‖(0 : F)‖ + (1 : ℝ)) ^ 2 <
          (primalObj f g K s₁.x).toReal - (primalOptVal f g K).toReal := by
  refine ⟨projCoordZero, ?_⟩
  have hK := norm_projCoordZero
  have hμg : (0 : ℝ) < 15 := by norm_num
  obtain ⟨hsp, hslater, hKx₀, hy₁, -, hx₁, hinit, -, hprimal⟩ :=
    projCoordZero_huber_step_one hμg (by norm_num : (0 : ℝ) < 1 / 10000)
  have hL₀ : asgardL projCoordZero 15 (fun _ ↦ asgardLinearTau projCoordZero 1 15)
      (1 / 10000) 0 = 1 / (15 + 1 / 10000) := by rw [asgardL_zero, hK.1, one_pow]
  have hx₁' : (asgardState (elasticNetReg 0 1) (huberBallLoss 15 1) projCoordZero 1 15
      (fun _ ↦ asgardLinearTau projCoordZero 1 15) (1 / 10000) (WithLp.toLp 2 ![0, 1]) 0 0 1).x =
      (1 / (16 + 1 / 10000 : ℝ)) • WithLp.toLp 2 ![0, 1] := by rw [hx₁]; norm_num
  refine ⟨hK.2, hK.1, inGamma0_elasticNetReg le_rfl zero_le_one,
    inGamma0_huberBallLoss hμg.le 1, isStronglyConvexWith_elasticNetReg le_rfl,
    isStronglyConvexWith_fenchelConjugate_huberBallLoss hμg.le 1,
    (lipschitzWith_toReal_huberBallLoss hμg.le 1).lipschitzOnWith, hslater, hsp,
    elasticNetReg_ne_top 0 1 _,
    (fenchelConjugate_huberBallLoss_ne_top_iff hμg.le 1 0).mpr (by simp), hKx₀, hy₁, hL₀, hx₁', ?_⟩
  set τ := asgardLinearTau projCoordZero 1 15
  set pInit := asgardLinearPrimalInit (elasticNetReg 0 1) (huberBallLoss 15 1) projCoordZero 1 15
    (1 / 10000) (WithLp.toLp 2 ![0, 1]) 0 0 0
  have hτ_mem : τ ∈ Set.Ioo 0 1 := asgardLinearTau_mem_Ioo hK.2 zero_lt_one hμg
  have hτ_sq : τ ^ 2 = 15 / 16 := by
    rw [asgardLinearTau_sq projCoordZero zero_lt_one hμg, hK.1]; norm_num
  have hτ_gt : 30 / 31 < τ := by
    have hsq_lt : (30 / 31 : ℝ) ^ 2 < τ ^ 2 := by rw [hτ_sq]; norm_num
    nlinarith [hτ_mem.1]
  have hp_lt : pInit < 47 / 992 := by
    dsimp only [pInit]; rw [asgardLinearPrimalInit_def, hinit, hτ_sq]
    linarith [show (15 / 16 : ℝ) / (2 * (15 + 1 / 10000)) < 1 / 32 by norm_num]
  have hp_nn : 0 ≤ pInit := by
    dsimp only [pInit]; rw [asgardLinearPrimalInit_def, hinit, hτ_sq]; linarith [hτ_mem.2]
  have hterm1 : (1 - τ) ^ (1 : ℕ) * pInit < 47 / 30752 := by
    rw [pow_one]
    calc (1 - τ) * pInit < (1 / 31) * (47 / 992) :=
          mul_lt_mul'' (by linarith) hp_lt (sub_pos.mpr hτ_mem.2).le hp_nn
      _ = 47 / 30752 := by norm_num
  have hterm2 : (1 / 10000 : ℝ) / (2 * (1 + τ) ^ (1 : ℕ)) *
      (‖(0 : EuclideanSpace ℝ (Fin 1))‖ + (1 : ℝ)) ^ 2 < 1 / 20000 := by
    rw [pow_one, norm_zero, zero_add, one_pow, mul_one,
      div_lt_div_iff₀ (by linarith [hτ_mem.1]) (by norm_num)]; linarith [hτ_mem.1]
  rw [hprimal]
  linarith [show (47 / 30752 : ℝ) + 1 / 20000 < 1 / (2 * (1 + 15 + 1 / 10000) ^ 2) by norm_num]

/-- **Counterexample refuting the unadjusted `- D(yTilde₀)` sign in `\bar{\mathcal{R}}_d^\star`**:
on `E = F = EuclideanSpace ℝ (Fin 1)` with `K = id`, `f = quadBallIndicator 1 1` (`μf = 1`,
`MfStar = 1`), `g = (1 / 2) ‖·‖ ^ 2` (`μg = 1`), `x₀ = 0`, `yDot = 0`, `β₀ = 1`,
`yTilde₀ = WithLp.toLp 2 ![10]`, and `k = 1`, every assumption of the Case 3 dual convergence
theorem holds, yet the unadjusted right-hand side with `F_{β₀}(x₀) - D(yTilde₀)` is strictly
negative while `0 ≤ D(ỹ^1) - D⋆`. -/
theorem erratum_theorem3c_unadjusted_false :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → EReal := quadBallIndicator 1 1; let g : E → EReal := elasticNetReg 0 1
    let K := ContinuousLinearMap.id ℝ E; let τ := asgardLinearTau K 1 1
    let yTilde₀ : E := WithLp.toLp 2 ![10]
    let s₁ := asgardState f g K 1 1 (fun _ ↦ τ) 1 0 yTilde₀ 0 1
    K ≠ 0 ∧ ‖K‖ = 1 ∧ VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      VariationalAnalysis.IsStronglyConvexWith 1 f ∧
      VariationalAnalysis.IsStronglyConvexWith 1 (TauCeti.fenchelConjugate (innerₗ E) g) ∧
      LipschitzOnWith 1 (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal)
        {z : E | TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤} ∧
      (0 : E) ∈ intrinsicInterior ℝ ({u : E | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}) ∧
      IsSaddlePoint f g K 0 0 ∧ f 0 ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ E) g yTilde₀ ≠ ⊤ ∧
      (1 - τ) ^ (1 : ℕ) *
          ((1 - τ) * (smoothedPrimal f g K 1 0 0 - (dualObj f g K yTilde₀).toReal) +
            ‖K‖ ^ 2 * τ ^ 2 / (2 * (1 + 1)) * (‖(0 : E)‖ + (1 : ℝ)) ^ 2) +
          1 * ‖(0 : E) - 0‖ ^ 2 / (2 * (1 + τ) ^ (1 : ℕ)) < 0 ∧
      0 ≤ (dualObj f g K s₁.yTilde).toReal - (dualOptVal f g K).toReal := by
  intro E f g K τ yTilde₀ s₁
  have hy₀_norm : ‖yTilde₀‖ = 10 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have h0 : yTilde₀.ofLp 0 = 10 := rfl
    change √(‖yTilde₀.ofLp 0‖ ^ 2) = 10
    rw [h0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by norm_num)]
  obtain ⟨hK_norm, hK_ne⟩ : ‖K‖ = 1 ∧ K ≠ 0 := norm_id_euclidean_succ 0
  have hf_pcc := inGamma0_quadBallIndicator (H := E) zero_le_one zero_le_one
  have hg_pcc := inGamma0_elasticNetReg (p := 1) le_rfl zero_le_one
  have hgc_eq : TauCeti.fenchelConjugate (innerₗ E) g = elasticNetReg 0 1 :=
    fenchelConjugate_elasticNetReg_zero_one
  have hfc_Lip : LipschitzWith 1 (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal) := by
    simpa [f, NNReal.coe_one] using
      lipschitzWith_toReal_fenchelConjugate_quadBallIndicator (H := E) zero_le_one 1
  have hsp : IsSaddlePoint f g K 0 0 := by
    refine isSaddlePoint_iff.mpr ⟨quadBallIndicator_zero_mem 1 zero_le_one,
      by rw [hgc_eq]; exact elasticNetReg_ne_top 0 1 0, fun x hx y _ ↦ ?_⟩
    have hx_norm : ‖x‖ ≤ 1 := quadBallIndicator_ne_top_iff.mp hx
    simp only [saddleLagrangian_apply, hgc_eq, f, quadBallIndicator_zero 1 zero_le_one,
      quadBallIndicator_of_le 1 hx_norm, elasticNetReg_apply, zero_mul, zero_add, norm_zero, sq,
      EReal.toReal_zero, EReal.toReal_coe, map_zero, inner_zero_left, inner_zero_right]
    exact ⟨by linarith [mul_self_nonneg ‖y‖],
      by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_self_nonneg ‖x‖)]⟩
  have hslater := slater_of_forall_ne_top (quadBallIndicator_zero_mem 1 (zero_le_one : (0 : ℝ) ≤ 1))
    (elasticNetReg_ne_top 0 1) K
  have hτ_mem : τ ∈ Set.Ioo 0 1 := asgardLinearTau_mem_Ioo hK_ne zero_lt_one zero_lt_one
  have hτ_sq : τ ^ 2 = 1 / 2 := by
    rw [asgardLinearTau_sq K zero_lt_one zero_lt_one, hK_norm]; norm_num
  have hτ_lt : τ < 3 / 4 := by
    have hsq_lt : τ ^ 2 < (3 / 4 : ℝ) ^ 2 := by rw [hτ_sq]; norm_num
    nlinarith [hτ_mem.1]
  have h1_sub_pos : 0 < 1 - τ := sub_pos.mpr hτ_mem.2
  have hsp_le : smoothedPrimal f g K 1 0 0 ≤ 0 := by
    have hf0 : (f 0).toReal = 0 := by simp [f]
    rw [smoothedPrimal_apply, hf0, zero_add]
    simpa [g, K] using smoothedFunc_le_toReal hg_pcc zero_lt_one 0 (elasticNetReg_ne_top 0 1 (K 0))
  have hdual_y0 : 50 ≤ (dualObj f g K yTilde₀).toReal := by
    have hfc_top : TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K yTilde₀) ≠
        ⊤ := by
      simpa [f, NNReal.coe_one] using fenchelConjugate_quadBallIndicator_ne_top zero_le_one 1
        (-ContinuousLinearMap.adjoint K yTilde₀)
    have hfc_bot := hf_pcc.fenchelConjugate.ne_bot (-ContinuousLinearMap.adjoint K yTilde₀)
    have hfc_nn : 0 ≤
        (TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K yTilde₀)).toReal :=
      EReal.toReal_nonneg (by
        simpa [f, quadBallIndicator_zero 1 zero_le_one] using
          TauCeti.sub_le_fenchelConjugate (innerₗ E) f 0 (-ContinuousLinearMap.adjoint K yTilde₀))
    rw [dualObj_apply, hgc_eq, elasticNetReg_apply, zero_mul, zero_add, hy₀_norm,
      EReal.toReal_add hfc_top hfc_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
    linarith [show (1 / 2 : ℝ) * 10 ^ 2 = 50 by norm_num]
  have hrhs_neg : (1 - τ) ^ (1 : ℕ) *
      ((1 - τ) * (smoothedPrimal f g K 1 0 0 - (dualObj f g K yTilde₀).toReal) +
        ‖K‖ ^ 2 * τ ^ 2 / (2 * (1 + 1)) * (‖(0 : E)‖ + (1 : ℝ)) ^ 2) +
      1 * ‖(0 : E) - 0‖ ^ 2 / (2 * (1 + τ) ^ (1 : ℕ)) < 0 := by
    rw [pow_one, pow_one, hK_norm, hτ_sq, norm_zero, zero_add, sub_self, norm_zero]
    have hzero_term : (1 : ℝ) * 0 ^ 2 / (2 * (1 + τ)) = 0 := by norm_num
    rw [hzero_term, add_zero]
    have hmul_lt : (1 - τ) * (smoothedPrimal f g K 1 0 0 - (dualObj f g K yTilde₀).toReal) <
        -25 / 2 := by
      calc (1 - τ) * (smoothedPrimal f g K 1 0 0 - (dualObj f g K yTilde₀).toReal)
          ≤ (1 - τ) * (-50) := mul_le_mul_of_nonneg_left (by linarith) h1_sub_pos.le
        _ < (1 / 4) * (-50) := by linarith
        _ = -25 / 2 := by norm_num
    exact mul_neg_of_pos_of_neg h1_sub_pos
      (by linarith [show (1 : ℝ) ^ 2 * (1 / 2) / (2 * (1 + 1)) * 1 ^ 2 = 1 / 8 by norm_num])
  have hg_sc : VariationalAnalysis.IsStronglyConvexWith 1
      (TauCeti.fenchelConjugate (innerₗ E) g) := by
    rw [hgc_eq]; exact isStronglyConvexWith_elasticNetReg le_rfl
  have hdual_top : dualObj f g K s₁.yTilde ≠ ⊤ :=
    (toReal_dualObj_sub_dualOptVal_asgardLinearTau_le_of_lipschitzWith hf_pcc hg_pcc hK_ne
      zero_lt_one (isStronglyConvexWith_quadBallIndicator 1 1) zero_lt_one hg_sc hsp hfc_Lip
      zero_lt_one (quadBallIndicator_zero_mem 1 zero_le_one)
      (by rw [hgc_eq]; exact elasticNetReg_ne_top 0 1 yTilde₀) 0 le_rfl).1
  have hdual_nonneg : 0 ≤ (dualObj f g K s₁.yTilde).toReal - (dualOptVal f g K).toReal := by
    have hmin : dualOptVal f g K ≤ dualObj f g K s₁.yTilde := by
      rw [hsp.dualOptVal_eq_coe_neg_saddleLagrangian hf_pcc hg_pcc,
        ← hsp.dualObj_eq_coe_neg_saddleLagrangian hf_pcc hg_pcc]
      exact hsp.isMinOn_dualObj hf_pcc hg_pcc (mem_univ s₁.yTilde)
    exact sub_nonneg.mpr (EReal.toReal_le_toReal hmin
      (by rw [hsp.dualOptVal_eq_coe_neg_saddleLagrangian hf_pcc hg_pcc, ← EReal.coe_neg]
          exact EReal.coe_ne_bot _) hdual_top)
  exact ⟨hK_ne, hK_norm, hf_pcc, hg_pcc, isStronglyConvexWith_quadBallIndicator 1 1, hg_sc,
    hfc_Lip.lipschitzOnWith, hslater, hsp, quadBallIndicator_zero_mem 1 zero_le_one,
    by rw [hgc_eq]; exact elasticNetReg_ne_top 0 1 yTilde₀, hrhs_neg, hdual_nonneg⟩

/-- **Joint intended-domain Case 3 instantiation** on `EuclideanSpace ℝ (Fin 2)` with
`K = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ≠ 0`,
`f = quadBallIndicator 1 2` (`μf = 1`, `MfStar = 2`), `g = huberBallLoss 1 2` (`μg = 1`,
`Mg = 2`), `X = closedBall 0 2`, `Y = closedBall 0 2`, and `β₀ = 1`: establishes existence of a
primal-dual saddle point `(xStar, yStar) ∈ X × Y` together with simultaneous linear convergence of
the restricted gap function, last-iterate primal residual, and averaged-iterate dual residual for
all feasible initial iterates `(x₀, yTilde₀) ∈ X × Y`, centers `yDot`, and steps `1 ≤ k`. -/
theorem case3_joint_huber_convergence :
    let E := EuclideanSpace ℝ (Fin 2); let K := ContinuousLinearMap.id ℝ E
    let f : E → EReal := quadBallIndicator 1 (2 : ℝ); let g : E → EReal := huberBallLoss 1 2
    let X : Set E := closedBall 0 2; let Y : Set E := closedBall 0 2
    let τ := asgardLinearTau K 1 1
    K ≠ 0 ∧ τ ∈ Set.Ioo 0 1 ∧
      ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePoint f g K xStar yStar ∧
        ∀ x₀ ∈ X, ∀ yTilde₀ ∈ Y, ∀ yDot : E, ∀ k : ℕ, 1 ≤ k →
          gapFunc f g K X Y
              (asgardState f g K 1 1 (fun _ ↦ τ) 1 x₀ yTilde₀ yDot k).x
              (asgardState f g K 1 1 (fun _ ↦ τ) 1 x₀ yTilde₀ yDot k).yTilde ≤
            (1 - τ) ^ (k - 1) * asgardLinearGapInit f g K 1 1 1 x₀ yTilde₀ yDot X +
              1 / (2 * (1 + τ) ^ (k - 1)) * sSup ((fun y : E ↦ ‖yDot - y‖ ^ 2) '' Y) ∧
          (primalObj f g K (asgardState f g K 1 1 (fun _ ↦ τ) 1 x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
            (primalObj f g K
                (asgardState f g K 1 1 (fun _ ↦ τ) 1 x₀ yTilde₀ yDot k).x).toReal -
              (primalOptVal f g K).toReal ≤
              (1 - τ) ^ (k - 1) * asgardLinearPrimalInit f g K 1 1 1 x₀ yTilde₀ yDot xStar +
                1 / (2 * (1 + τ) ^ (k - 1)) * (‖yDot‖ + (2 : ℝ)) ^ 2) ∧
          (dualObj f g K (asgardState f g K 1 1 (fun _ ↦ τ) 1 x₀ yTilde₀ yDot k).yTilde ≠ ⊤ ∧
            (dualObj f g K
                (asgardState f g K 1 1 (fun _ ↦ τ) 1 x₀ yTilde₀ yDot k).yTilde).toReal -
              (dualOptVal f g K).toReal ≤
              (1 - τ) ^ (k - 1) * asgardLinearDualInit f g K 1 1 1 x₀ yTilde₀ yDot 2 +
                1 * ‖yDot - yStar‖ ^ 2 / (2 * (1 + τ) ^ (k - 1))) := by
  intro E K f g X Y τ
  obtain ⟨-, hK_ne⟩ : ‖K‖ = 1 ∧ K ≠ 0 := norm_id_euclidean_succ 1
  have hτ_mem : τ ∈ Set.Ioo 0 1 := asgardLinearTau_mem_Ioo hK_ne zero_lt_one zero_lt_one
  have hf_pcc := inGamma0_quadBallIndicator (H := E) zero_le_one zero_le_two
  have hg_pcc := inGamma0_huberBallLoss (H := E) zero_le_one 2
  have hf_sc := isStronglyConvexWith_quadBallIndicator (H := E) 1 2
  have hg_sc := isStronglyConvexWith_fenchelConjugate_huberBallLoss (H := E) zero_le_one 2
  have hfc_Lip : LipschitzWith 2 (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal) := by
    simpa [f] using lipschitzWith_toReal_fenchelConjugate_quadBallIndicator (H := E) zero_le_one 2
  have hg_Lip := lipschitzWith_toReal_huberBallLoss (H := E) zero_le_one 2
  obtain ⟨xStar, yStar, hsp⟩ := exists_isSaddlePoint_quadBallIndicator_huberBallLoss (μf := 1)
    (μg := 1) zero_le_one zero_le_one 2 2 K
  have hX_dom : X ⊆ {x : E | f x ≠ ⊤} := fun _ hx ↦
    quadBallIndicator_ne_top_iff.mpr (mem_closedBall_zero_iff.mp hx)
  have hY_dom : Y ⊆ {y : E | TauCeti.fenchelConjugate (innerₗ E) g y ≠ ⊤} := fun y hy ↦
    (fenchelConjugate_huberBallLoss_ne_top_iff zero_le_one 2 y).mpr (mem_closedBall_zero_iff.mp hy)
  refine ⟨hK_ne, hτ_mem, xStar,
    mem_closedBall_zero_iff.mpr (quadBallIndicator_ne_top_iff.mp (isSaddlePoint_iff.mp hsp).1),
    yStar, mem_closedBall_zero_iff.mpr ((fenchelConjugate_huberBallLoss_ne_top_iff zero_le_one 2
      yStar).mp (isSaddlePoint_iff.mp hsp).2.1), hsp,
    fun x₀ hx₀ yTilde₀ hyTilde₀ yDot k hk ↦ ⟨?_, ?_, ?_⟩⟩
  · exact gapFunc_asgardLinearTau_le hf_pcc hg_pcc hK_ne zero_lt_one hf_sc zero_lt_one hg_sc
      zero_lt_one (hX_dom hx₀) (hY_dom hyTilde₀) yDot hk ⟨0, mem_closedBall_self zero_le_two⟩
      ⟨0, mem_closedBall_self zero_le_two⟩ isBounded_closedBall isBounded_closedBall hX_dom hY_dom
  · exact toReal_primalObj_sub_primalOptVal_asgardLinearTau_le_of_lipschitzWith hf_pcc hg_pcc
      hK_ne zero_lt_one hf_sc zero_lt_one hg_sc hsp hg_Lip zero_lt_one (hX_dom hx₀)
      (hY_dom hyTilde₀) yDot hk
  · exact toReal_dualObj_sub_dualOptVal_asgardLinearTau_le_of_lipschitzWith hf_pcc hg_pcc
      hK_ne zero_lt_one hf_sc zero_lt_one hg_sc hsp hfc_Lip zero_lt_one (hX_dom hx₀)
      (hY_dom hyTilde₀) yDot hk

end CounterexamplesAndInstantiation

end Papers.arxiv_2104_01314

end
