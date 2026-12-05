/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "Smoothing Proximal Gradient
   Methods for Nonsmooth Sparsity Constrained Optimization: Optimality Conditions and Global
   Convergence", arXiv:2104.13782 (v5), https://arxiv.org/abs/2104.13782. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13782.Defs
public import Papers.arxiv_2104_13782.BlockExpectations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Convex.Differentiability

/-!
# Case-2 Refutations of SPGM-BCD Global Convergence Claims (`arxiv-2104.13782` v5)

Standard-Lean-axioms disproofs of the four false `SPGM-BCD` statements in `arXiv:2104.13782v5`:
`lemma:bcd:bound` (b) (`main.tex:1076`, `gamma:1111` at `main.tex:1989`), `lemma:BCD:Ht1:Ht`
(`main.tex:2118-2120`), `theorem:DEC:stepsize:constant` (`main.tex:1106-1117`), and
`theorem:DEC:stepsize:diminishing` (`main.tex:1122-1134`).

## Main declarations

* `Papers.arxiv_2104_13782.lemma_bcd_bound_b_refuted`
* `Papers.arxiv_2104_13782.lemma_bcd_ht1_ht_refuted`
* `Papers.arxiv_2104_13782.theorem_dec_stepsize_constant_rec_refuted`
* `Papers.arxiv_2104_13782.theorem_dec_stepsize_constant_refuted`
* `Papers.arxiv_2104_13782.theorem_dec_stepsize_diminishing_rec_refuted`
* `Papers.arxiv_2104_13782.theorem_dec_stepsize_diminishing_refuted`
-/

public section
noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_13782

section DiagonalQuadraticModel

private abbrev dqF (n : ℕ) (xC : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z - xC‖ ^ 2 / 2

private abbrev dqGradF (n : ℕ) (xC : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - xC

private abbrev dqH (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0

private abbrev dqA (n : ℕ) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

private def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

private lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

private lemma onesVec_norm_sq (n : ℕ) : ‖onesVec n‖ ^ 2 = n := by
  simp [onesVec, EuclideanSpace.real_norm_sq_eq]

private lemma dq_global {n : ℕ} (xC : EuclideanSpace ℝ (Fin n)) :
    HasGlobalObjAssumptions (dqF n xC) (dqGradF n xC) (dqH n) (dqA n) 0 1 1 1 := by
  have hf_lip : TauCeti.HasLipschitzGrad 1 (dqF n xC) (dqGradF n xC) :=
    ⟨zero_le_one, fun u ↦ (((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (u - xC)).comp u
        ((hasFDerivAt_id u).sub_const xC)).congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl), fun _ _ ↦ by simp [dqGradF]⟩
  refine ⟨fun z ↦ hasGradientAt_iff_hasFDerivAt.2 (hf_lip.hasFDerivAt z),
    strongConvexOn_iff_convex.2 ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩,
    hf_lip, ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [dqH]⟩,
    le_rfl, fun _ _ ↦ by simp [dqH], zero_lt_one, le_rfl, zero_lt_one, fun _ ↦ by simp [dqA]⟩
  have hid (w : EuclideanSpace ℝ (Fin n)) :
      ‖w - xC‖ ^ 2 / 2 - (1 : ℝ) / 2 * ‖w‖ ^ 2 = -⟪w, xC⟫ + ‖xC‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real]; ring
  simp only [dqF, smul_eq_mul, hid, inner_add_left, real_inner_smul_left]
  exact le_of_eq (by linear_combination -(‖xC‖ ^ 2 / 2) * hab)

private lemma dq_min {n : ℕ} (xC : EuclideanSpace ℝ (Fin n)) :
    IsGlobalSparseMin (dqF n xC) (dqH n) (dqA n) 0 n xC :=
  ⟨l0Norm_le_card xC, fun z _ ↦ by
    simp only [reducedObj_apply, dqF, dqH, dqA, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_div, add_zero]
    positivity⟩

private lemma dq_prox {n : ℕ} {μVal : ℝ} (hμ : 0 < μVal) (z : EuclideanSpace ℝ (Fin n)) :
    moreauProx (dqH n) μVal (dqA n z - 0) = z := by
  symm
  have hS := (dq_global (0 : EuclideanSpace ℝ (Fin n))).toStanding n
  rw [moreauProx_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
      hS.convex_epigraph_h hS.lsc_h (Real.toNNReal_pos.2 hμ),
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (TauCeti.isProper_coe _) hS.convex_epigraph_h
      (Real.toNNReal_pos.2 hμ),
    TauCeti.mem_subdifferential_coe_iff]
  intro w; simp [dqA, dqH]

private lemma dq_spectral {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (θ₁ θ₂ μ : ℝ)
    (hM : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪dqA n u, v⟫ = ⟪u, dqA n v⟫) :
    Aup (dqA n) hk hkn = 1 ∧ Alow (dqA n) hk hkn = 1 ∧
      Vup (dqA n) hM hk hkn = 1 ∧ Vlow (dqA n) hM hk hkn = 1 ∧
      Hup (dqA n) (dqA n) hM θ₁ θ₂ μ hk hkn = (1 + θ₁) / μ + 1 + θ₂ ∧
      Hlow (dqA n) (dqA n) hM θ₁ θ₂ μ hk hkn = (1 + θ₁) / μ + 1 + θ₂ := by
  have hOne : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪((1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u, v⟫ =
        ⟪u, ((1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫ :=
    fun u v ↦ by simp
  have hOp : ∀ {M₁ M₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
      (h₁ : ∀ u v, ⟪M₁ u, v⟫ = ⟪u, M₁ v⟫) (h₂ : ∀ u v, ⟪M₂ u, v⟫ = ⟪u, M₂ v⟫),
      M₁ = M₂ → maxBlockEig M₁ h₁ hk hkn = maxBlockEig M₂ h₂ hk hkn ∧
        minBlockEig M₁ h₁ hk hkn = minBlockEig M₂ h₂ hk hkn := by
    rintro M _ h₁ h₂ rfl; exact ⟨rfl, rfl⟩
  have hAdj : (dqA n).adjoint.comp (dqA n) = (1 : ℝ) • ContinuousLinearMap.id ℝ _ := by
    ext u; simp [dqA, ContinuousLinearMap.adjoint_id]
  have hId : dqA n = (1 : ℝ) • ContinuousLinearMap.id ℝ _ := by ext u; simp [dqA]
  have hAup : Aup (dqA n) hk hkn = 1 :=
    (hOp (adjoint_comp_selfAdjoint (dqA n)) hOne hAdj).1.trans (maxBlockEig_smul_id 1 hOne hk hkn)
  have hAlow : Alow (dqA n) hk hkn = 1 :=
    (hOp (adjoint_comp_selfAdjoint (dqA n)) hOne hAdj).2.trans (minBlockEig_smul_id 1 hOne hk hkn)
  have hVup : Vup (dqA n) hM hk hkn = 1 :=
    (hOp hM hOne hId).1.trans (maxBlockEig_smul_id 1 hOne hk hkn)
  have hVlow : Vlow (dqA n) hM hk hkn = 1 :=
    (hOp hM hOne hId).2.trans (minBlockEig_smul_id 1 hOne hk hkn)
  exact ⟨hAup, hAlow, hVup, hVlow, by rw [Hup_def, hAup, hVup], by rw [Hlow_def, hAlow, hVlow]⟩

private lemma dq_bcdHessian {n : ℕ} (μ : ℝ) :
    bcdHessian (dqA n) (dqA n) 1 1 μ = (2 / μ + 2) • dqA n := by
  ext u
  simp only [bcdHessian_def, dqA, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma dq_bcdBlockHessian {n : ℕ} (μ : ℝ) (B : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    bcdBlockHessian (dqA n) (dqA n) 1 1 μ B v = (2 / μ + 2) • blockProj B v := by
  simp only [bcdBlockHessian_def, ContinuousLinearMap.comp_apply, dq_bcdHessian,
    smul_apply, map_smul, dqA, ContinuousLinearMap.id_apply, blockProj_idem]

private def dqX (n k T : ℕ) (xC xInit : EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ) :
    ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin n)
  | 0, _ => xInit
  | 1, _ => xInit
  | t + 2, ω =>
    let xPrev := dqX n k T xC xInit μ (t + 1) ω
    let c := 2 / μ (t + 1) + 2
    if ht : t < T then
      WithLp.toLp 2 (fun i : Fin n ↦
        if i ∈ (ω ⟨t, ht⟩).1 then xPrev i - (xPrev i - xC i) / c else xPrev i)
    else xPrev

private lemma dqX_adapted {n k T : ℕ} (xC xInit : EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ) :
    ∀ t, 1 ≤ t → t ≤ T → ∀ ω₁ ω₂ : Fin T → Block n k,
      (∀ j : Fin T, j.1 + 1 < t → ω₁ j = ω₂ j) →
        dqX n k T xC xInit μ t ω₁ = dqX n k T xC xInit μ t ω₂ := by
  intro t ht1 htT ω₁ ω₂ hω
  induction t with
  | zero => exact absurd ht1 (by omega)
  | succ r ih =>
    rcases r with _ | m
    · rfl
    · have hp := ih (by omega) (by omega) fun j hj ↦ hω j (by omega)
      have hmt : m < T := by omega
      have hblk : ω₁ ⟨m, hmt⟩ = ω₂ ⟨m, hmt⟩ := hω ⟨m, hmt⟩ (by simp)
      simp only [dqX, hmt, ↓reduceDIte, hp, hblk]

private lemma dqX_isProcess {n k T : ℕ} (xC xInit : EuclideanSpace ℝ (Fin n)) {μ : ℕ → ℝ}
    (hμ_pos : ∀ t, 0 < μ t) (hμ_anti : ∀ t, μ (t + 1) ≤ μ t) :
    let x := dqX n k T xC xInit μ
    IsSPGMBCDProcess (dqGradF n xC) (dqH n) (dqA n) 0 (dqA n) n k T 1 1 μ x x := by
  intro x
  refine ⟨hμ_pos, hμ_anti, ⟨xInit, fun _ ↦ rfl⟩, fun _ ↦ l0Norm_le_card _,
    fun _ ↦ (dq_prox (hμ_pos 0) _).symm, dqX_adapted xC xInit μ, dqX_adapted xC xInit μ,
    fun t ht1 htT ω ↦ ?_⟩
  rcases t with _ | r
  · exact absurd ht1 (by omega)
  · have hrT : r < T := by omega
    set B := (ω ⟨r, hrT⟩).1
    have hB : (ω ⟨r + 1 - 1, by omega⟩).1 = B := rfl
    set xCur := x (r + 1) ω; set xNext := x (r + 2) ω; set c := 2 / μ (r + 1) + 2
    have hc : 0 < c := by have := hμ_pos (r + 1); positivity
    have hxNext (i : Fin n) :
        xNext i = if i ∈ B then xCur i - (xCur i - xC i) / c else xCur i := by
      simp only [xNext, x, dqX, hrT, ↓reduceDIte, xCur, B, c]
    have hr_eq : penalizedSmoothGrad (dqGradF n xC) (dqA n) 0 (x (r + 1) ω) (μ (r + 1))
        (x (r + 1) ω) = xCur - xC := by simp [penalizedSmoothGrad_apply, dqGradF, dqA, xCur]
    refine ⟨fun i hi ↦ by rw [hB] at hi; rw [hxNext i, ite_eq_right_iff.2 fun h ↦ absurd h hi],
      l0Norm_le_card _, fun z hz_out _ ↦ ?_, (dq_prox (hμ_pos (r + 1)) _).symm⟩
    rw [hr_eq, dq_bcdHessian (μ (r + 1))]
    simp only [smul_apply, dqA, ContinuousLinearMap.id_apply, PiLp.inner_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ B
    · have hxi : xNext i - xCur i = -(xCur i - xC i) / c := by
        rw [hxNext i, ite_eq_left_iff.2 fun h ↦ absurd hi h]; ring
      rw [hxi]
      have hid : (1 / 2 : ℝ) * ((z i - xCur i) * (c * (z i - xCur i))) +
          (z i - xCur i) * (xCur i - xC i) - ((1 / 2 : ℝ) * ((-(xCur i - xC i) / c) *
          (c * (-(xCur i - xC i) / c))) + (-(xCur i - xC i) / c) * (xCur i - xC i)) =
          (c / 2) * (z i - xCur i + (xCur i - xC i) / c) ^ 2 := by
        field_simp [hc.ne']; ring
      linarith [mul_nonneg (by positivity : 0 ≤ c / 2)
        (sq_nonneg (z i - xCur i + (xCur i - xC i) / c))]
    · rw [hxNext i, ite_eq_right_iff.2 fun h ↦ absurd h hi, hz_out i (by rwa [hB])]

private lemma dqX_zero_succ_apply {n k T : ℕ} (μ : ℕ → ℝ) (m : ℕ)
    (ω : Fin T → Block n k) (i : Fin n) :
    dqX n k T 0 (onesVec n) μ (m + 2) ω i =
      if hm : m < T then
        if i ∈ (ω ⟨m, hm⟩).1 then
          (1 - 1 / (2 / μ (m + 1) + 2)) * dqX n k T 0 (onesVec n) μ (m + 1) ω i
        else dqX n k T 0 (onesVec n) μ (m + 1) ω i
      else dqX n k T 0 (onesVec n) μ (m + 1) ω i := by
  by_cases hm : m < T
  · simp only [dqX, hm, ↓reduceDIte, PiLp.zero_apply, sub_zero]
    split_ifs <;> [ring; rfl]
  · simp only [dqX, hm, ↓reduceDIte]

private lemma dqX_zero_props {n k T : ℕ} {μ : ℕ → ℝ} (hμ_pos : ∀ t, 0 < μ t) :
    let x := dqX n k T 0 (onesVec n) μ
    (∀ t ω i, 0 ≤ x t ω i ∧ x t ω i ≤ 1) ∧
      (∀ t ω i, x (t + 1) ω i ≤ x t ω i) ∧
      (∀ t ω, ‖dqGradF n 0 (x t ω)‖ ≤ Real.sqrt n) ∧
      (∀ t ω i, (∀ j : Fin T, j.1 < t → i ∉ (ω j).1) → x (t + 1) ω i = 1) := by
  intro x
  have hfac (t : ℕ) : 0 ≤ 1 - 1 / (2 / μ (t + 1) + 2) ∧ 1 - 1 / (2 / μ (t + 1) + 2) ≤ 1 := by
    have hc : 2 < 2 / μ (t + 1) + 2 := by linarith [div_pos two_pos (hμ_pos (t + 1))]
    exact ⟨sub_nonneg.2 ((div_le_one (by linarith)).2 (by linarith)), sub_le_self 1 (by positivity)⟩
  have hbd : ∀ t ω i, 0 ≤ x t ω i ∧ x t ω i ≤ 1 := fun t ↦ by
    induction t with
    | zero => intro ω i; simp [x, dqX, onesVec_apply]
    | succ r ih =>
      rcases r with _ | m
      · intro ω i; simp [x, dqX, onesVec_apply]
      · intro ω i; simp only [x]; rw [dqX_zero_succ_apply]
        split_ifs
        · exact ⟨mul_nonneg (hfac m).1 (ih ω i).1,
            by nlinarith [(hfac m).1, (hfac m).2, (ih ω i).1, (ih ω i).2]⟩
        · exact ih ω i
        · exact ih ω i
  have hanti : ∀ t ω i, x (t + 1) ω i ≤ x t ω i := fun t ω i ↦ by
    rcases t with _ | m
    · simp [x, dqX]
    · simp only [x]; rw [dqX_zero_succ_apply]
      split_ifs <;> [nlinarith [(hbd (m + 1) ω i).1, (hfac m).2]; exact le_rfl; exact le_rfl]
  have hgrad : ∀ t ω, ‖dqGradF n 0 (x t ω)‖ ≤ Real.sqrt n := fun t ω ↦ by
    rw [dqGradF, sub_zero, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin n, ‖x t ω i‖ ^ 2
        = ∑ i : Fin n, (x t ω i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by nlinarith [hbd t ω i]
      _ = n := by simp
  have hsurv : ∀ t ω i, (∀ j : Fin T, j.1 < t → i ∉ (ω j).1) → x (t + 1) ω i = 1 := fun t ↦ by
    induction t with
    | zero => intro ω i _; simp [x, dqX, onesVec_apply]
    | succ r ih =>
      intro ω i hnot
      have hprev := ih ω i fun j hj ↦ hnot j (Nat.lt_succ_of_lt hj)
      simp only [x]; rw [dqX_zero_succ_apply]
      split_ifs with hr hi <;> [exact absurd hi (hnot ⟨r, hr⟩ (Nat.lt_succ_self r));
        exact hprev; exact hprev]
  exact ⟨hbd, hanti, hgrad, hsurv⟩

private lemma dqX_zero_inf_eq {n k T : ℕ} {μ : ℕ → ℝ} (hμ_pos : ∀ t, 0 < μ t)
    {t : ℕ} (ht : 1 ≤ t) (ω : Fin T → Block n k) :
    let x := dqX n k T 0 (onesVec n) μ
    (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.2 ht)
        (fun j ↦ reducedObj (dqF n 0) (dqH n) (dqA n) 0 (x j ω)) = ‖x t ω‖ ^ 2 / 2 := by
  intro x
  obtain ⟨hbd, hanti, _, _⟩ := dqX_zero_props (n := n) (k := k) (T := T) hμ_pos
  have hmono : ∀ a b, a ≤ b → reducedObj (dqF n 0) (dqH n) (dqA n) 0 (x b ω) ≤
      reducedObj (dqF n 0) (dqH n) (dqA n) 0 (x a ω) := fun a b hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      rename_i m _
      refine le_trans ?_ ih
      simp only [reducedObj_apply, dqF, dqH, sub_zero, add_zero, EuclideanSpace.real_norm_sq_eq]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
      have ha1 := (hbd (m + 1) ω i).1; have ha2 := hanti m ω i; nlinarith
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨ht, le_rfl⟩)).trans_eq
      (by simp [reducedObj_apply, dqF, dqH])
  · exact Finset.le_inf' _ _ fun j hj ↦
      (by simp [reducedObj_apply, dqF, dqH] :
        ‖x t ω‖ ^ 2 / 2 = reducedObj (dqF n 0) (dqH n) (dqA n) 0 (x t ω)).trans_le
        (hmono j t (Finset.mem_Icc.1 hj).2)

private lemma block_not_mem_integral {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (i : Fin n) :
    ∫ B : Block n k, (if i ∉ B.1 then (1 : ℝ) else 0) ∂uniformBlockMeasure n k =
      ((n : ℝ) - k) / n := by
  classical
  have _ := block_nonempty hk
  have hcardB : (Fintype.card (Block n k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnat := congrArg (Nat.cast (R := ℝ)) (card_filter_not_mem_block (n := n) (k := k) i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at hnat
  rw [uniformBlockMeasure_integral_eq, Finset.sum_boole]
  have hcnt : ((Finset.univ.filter (fun B : Block n k ↦ i ∉ B.1)).card : ℝ) =
      (Fintype.card (Block n k) : ℝ) * (((n : ℝ) - k) / n) := by
    rw [← mul_div_assoc]; exact (eq_div_iff hn0).2 hnat
  rw [hcnt, ← mul_assoc, inv_mul_cancel₀ hcardB, one_mul]

private lemma block_mem_integral {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (i : Fin n) :
    ∫ B : Block n k, (if i ∈ B.1 then (1 : ℝ) else 0) ∂uniformBlockMeasure n k = (k : ℝ) / n := by
  classical
  have _ := block_nonempty hk
  have hcardB : (Fintype.card (Block n k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnat := congrArg (Nat.cast (R := ℝ)) (card_filter_mem_block (n := n) (k := k) hk i)
  rw [Nat.cast_mul, Nat.cast_mul] at hnat
  rw [uniformBlockMeasure_integral_eq, Finset.sum_boole]
  have hcnt : ((Finset.univ.filter (fun B : Block n k ↦ i ∈ B.1)).card : ℝ) =
      (Fintype.card (Block n k) : ℝ) * ((k : ℝ) / n) := by
    rw [← mul_div_assoc]; exact (eq_div_iff hn0).2 hnat
  rw [hcnt, ← mul_assoc, inv_mul_cancel₀ hcardB, one_mul]

private lemma dqX_norm_sq_lb {n k T : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {μ : ℕ → ℝ}
    (hμ_pos : ∀ t, 0 < μ t) {t : ℕ} (ht : t ≤ T) :
    (n : ℝ) * (1 - (t : ℝ) * k / n) ≤
      ∫ ω, ‖dqX n k T 0 (onesVec n) μ (t + 1) ω‖ ^ 2 ∂uniformTrajMeasure T n k := by
  let surv (r : ℕ) (ω : Fin T → Block n k) (i : Fin n) : ℝ :=
    if ∀ j : Fin T, j.1 < r → i ∉ (ω j).1 then 1 else 0
  have hsurv_int : ∀ (r : ℕ), r ≤ T → ∀ i : Fin n,
      ∫ ω, surv r ω i ∂uniformTrajMeasure T n k = (((n : ℝ) - k) / n) ^ r := fun r ↦ by
    induction r with
    | zero =>
      intro _ i
      have h1 : (fun ω : Fin T → Block n k ↦ surv 0 ω i) = fun _ ↦ 1 := by ext ω; simp [surv]
      rw [h1, integral_const_traj T n k hk, pow_zero]
    | succ m ih =>
      intro hm i
      have hm_lt : m < T := by omega
      have ih_m := ih (by omega) i
      have hsplit : (fun ω : Fin T → Block n k ↦ surv (m + 1) ω i) =
          fun ω ↦ surv m ω i * (if i ∉ (ω ⟨m, hm_lt⟩).1 then 1 else 0) := by
        ext ω
        have hiff : (∀ j : Fin T, j.1 < m + 1 → i ∉ (ω j).1) ↔
            (∀ j : Fin T, j.1 < m → i ∉ (ω j).1) ∧ i ∉ (ω ⟨m, hm_lt⟩).1 :=
          ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h ⟨m, hm_lt⟩ (Nat.lt_succ_self m)⟩,
            fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h1 j)
              fun heq ↦ (Fin.ext heq : j = ⟨m, hm_lt⟩) ▸ h2⟩
        simp only [surv, hiff]
        by_cases h1 : ∀ j : Fin T, j.1 < m → i ∉ (ω j).1 <;>
          by_cases h2 : i ∉ (ω ⟨m, hm_lt⟩).1 <;> simp [h1, h2]
      rw [hsplit]
      have hcond := integral_traj_cond_block (T := T) (n := n) (k := k) hk
        (t := m + 1) (by omega) hm
        (fun ω B ↦ surv m ω i * (if i ∉ B.1 then 1 else 0)) fun ω₁ ω₂ hω B ↦ by
          have heq : (∀ j : Fin T, j.1 < m → i ∉ (ω₁ j).1) ↔
              (∀ j : Fin T, j.1 < m → i ∉ (ω₂ j).1) :=
            forall₂_congr fun j hj ↦ by rw [hω j (by simp; omega)]
          simp [surv, heq]
      simp only [Nat.add_sub_cancel] at hcond
      rw [hcond]
      have hin (ω : Fin T → Block n k) :
          ∫ B, surv m ω i * (if i ∉ B.1 then 1 else 0) ∂uniformBlockMeasure n k =
            (((n : ℝ) - k) / n) * surv m ω i := by
        rw [uniformBlockMeasure_integral_eq, ← Finset.mul_sum, mul_left_comm,
          ← uniformBlockMeasure_integral_eq, block_not_mem_integral hn hk i]; ring
      simp_rw [hin, integral_const_mul_traj, ih_m, pow_succ']
  obtain ⟨_, _, _, hsurv_val⟩ := dqX_zero_props (n := n) (k := k) (T := T) hμ_pos
  have hpt : ∀ ω : Fin T → Block n k,
      ∑ i : Fin n, surv t ω i ≤ ‖dqX n k T 0 (onesVec n) μ (t + 1) ω‖ ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [surv]
    split_ifs with h <;> [rw [hsurv_val t ω i h, one_pow]; exact sq_nonneg _]
  have hsum_int : ∫ ω, (∑ i : Fin n, surv t ω i) ∂uniformTrajMeasure T n k =
      (n : ℝ) * (((n : ℝ) - k) / n) ^ t := by
    rw [uniformTrajMeasure_integral_eq, Finset.sum_comm, Finset.mul_sum]
    have hterm (i : Fin n) : (Fintype.card (Fin T → Block n k) : ℝ)⁻¹ *
        ∑ ω : Fin T → Block n k, surv t ω i = (((n : ℝ) - k) / n) ^ t := by
      rw [← uniformTrajMeasure_integral_eq, hsurv_int t ht i]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbern : 1 - (t : ℝ) * k / n ≤ (((n : ℝ) - k) / n) ^ t := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hdiv : ((n : ℝ) - k) / n = 1 + (-(k : ℝ) / n) := by
      rw [sub_div, div_self hn_pos.ne', sub_eq_add_neg, neg_div]
    have hkn_le : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).2 (by exact_mod_cast hk)
    have hb := one_add_mul_le_pow (by rw [neg_div]; linarith : (-2 : ℝ) ≤ -(k : ℝ) / n) t
    rw [← hdiv] at hb
    linarith [show 1 + (t : ℝ) * (-(k : ℝ) / n) = 1 - (t : ℝ) * k / n by ring]
  exact (mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg n)).trans
    (hsum_int.symm.le.trans (integral_mono_traj hpt))

private lemma dqX_zero_deltaF_lb {n k T : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {μ : ℕ → ℝ}
    (hμ_pos : ∀ t, 0 < μ t) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    let x := dqX n k T 0 (onesVec n) μ
    ((n : ℝ) * (1 - ((t - 1 : ℕ) : ℝ) * k / n)) / 2 ≤
      ∫ ω, ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.2 ht1)
        (fun i ↦ reducedObj (dqF n 0) (dqH n) (dqA n) 0 (x i ω)) -
          reducedObj (dqF n 0) (dqH n) (dqA n) 0 0) ∂uniformTrajMeasure T n k := by
  intro x
  have hlb := dqX_norm_sq_lb (n := n) (k := k) (T := T) hn hk hμ_pos (t := t - 1) (by omega)
  rw [Nat.sub_add_cancel ht1] at hlb
  have hpt : ∀ ω : Fin T → Block n k,
      (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.2 ht1)
        (fun i ↦ reducedObj (dqF n 0) (dqH n) (dqA n) 0 (x i ω)) -
          reducedObj (dqF n 0) (dqH n) (dqA n) 0 0 = (1 / 2 : ℝ) * ‖x t ω‖ ^ 2 := fun ω ↦ by
    rw [dqX_zero_inf_eq hμ_pos ht1 ω]; simp [reducedObj_apply, dqF, dqH]; ring
  simp_rw [hpt, integral_const_mul_traj]; linarith

private lemma integral_bcdBlockHessian_smul_id {n k T : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) (idx : Fin T) (hidx : idx.1 + 1 = t) (μVal : ℝ)
    (v : (Fin T → Block n k) → EuclideanSpace ℝ (Fin n))
    (hv : ∀ ω₁ ω₂ : Fin T → Block n k,
      (∀ j : Fin T, j.1 + 1 < t → ω₁ j = ω₂ j) → v ω₁ = v ω₂) :
    ∫ ω, ⟪v ω, bcdBlockHessian (dqA n) (dqA n) 1 1 μVal (ω idx).1 (v ω)⟫
        ∂uniformTrajMeasure T n k =
      (2 / μVal + 2) * ((k : ℝ) / n) * ∫ ω, ‖v ω‖ ^ 2 ∂uniformTrajMeasure T n k := by
  have hpt (ω : Fin T → Block n k) (B : Block n k) :
      ⟪v ω, bcdBlockHessian (dqA n) (dqA n) 1 1 μVal B.1 (v ω)⟫ =
        (2 / μVal + 2) * ‖blockProj B.1 (v ω)‖ ^ 2 := by
    rw [dq_bcdBlockHessian, real_inner_smul_right, ← blockProj_idem B.1 (v ω),
      ← blockProj_selfAdjoint, blockProj_idem, real_inner_self_eq_norm_sq]
  have hidx_eq : idx = ⟨t - 1, by omega⟩ := Fin.ext (show idx.1 = t - 1 by omega)
  simp_rw [hpt]; rw [integral_const_mul_traj, hidx_eq]
  have hcond := integral_traj_cond_block (T := T) (n := n) (k := k) hk ht1 htT
    (fun ω B ↦ ‖blockProj B.1 (v ω)‖ ^ 2) fun ω₁ ω₂ hω B ↦ by rw [hv ω₁ ω₂ hω]
  rw [hcond]; simp_rw [lemma_bcd_simple_basic_norm_sq hn hk]
  rw [integral_const_mul_traj, mul_assoc]

private lemma dq42_quad_integrals {μ : ℕ → ℝ} (hμ1 : μ 1 = 1) (μVal : ℝ) :
    let x := dqX 4 2 2 0 (onesVec 4) μ
    (∀ ω (i : Fin 4), x 2 ω i = if i ∈ (ω 0).1 then (3 / 4 : ℝ) else 1) ∧
      (∀ ω, ‖x 2 ω‖ ^ 2 = 25 / 8) ∧
      (∫ ω, (1 / 2 : ℝ) * ⟪x 2 ω, bcdBlockHessian (dqA 4) (dqA 4) 1 1 μVal (ω 1).1 (x 2 ω)⟫
        ∂uniformTrajMeasure 2 4 2 = (2 / μVal + 2) * (25 / 32)) ∧
      (∫ ω, (1 / 2 : ℝ) * ⟪x 1 ω, bcdBlockHessian (dqA 4) (dqA 4) 1 1 (μ 1) (ω 0).1 (x 1 ω)⟫
        ∂uniformTrajMeasure 2 4 2 = 4) ∧
      (∫ ω, ‖x 1 ω‖ ^ 2 ∂uniformTrajMeasure 2 4 2 = 4) ∧
      (∫ ω, ‖x 2 ω‖ ^ 2 ∂uniformTrajMeasure 2 4 2 = 25 / 8) ∧
      (∫ ω, (reducedObj (dqF 4 0) (dqH 4) (dqA 4) 0 0 -
        reducedObj (dqF 4 0) (dqH 4) (dqA 4) 0 (x 1 ω)) ∂uniformTrajMeasure 2 4 2 = -2) := by
  intro x
  have hx2 (ω : Fin 2 → Block 4 2) (i : Fin 4) :
      x 2 ω i = if i ∈ (ω 0).1 then (3 / 4 : ℝ) else 1 := by
    simp only [x]; rw [dqX_zero_succ_apply]
    simp only [show 0 < 2 by omega, ↓reduceDIte, show dqX 4 2 2 0 (onesVec 4) μ 1 ω i = 1 from
      onesVec_apply 4 i, hμ1, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
    split_ifs <;> norm_num
  have hx2_sq (ω : Fin 2 → Block 4 2) : ‖x 2 ω‖ ^ 2 = 25 / 8 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ (ω 0).1)]
    have h1 : ∑ i ∈ Finset.univ \ (ω 0).1, (x 2 ω i) ^ 2 = 2 := by
      have hsub : ∑ i ∈ Finset.univ \ (ω 0).1, (x 2 ω i) ^ 2 =
          ∑ _ ∈ Finset.univ \ (ω 0).1, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
        rw [hx2 ω i, ite_eq_right_iff.2 fun h ↦ absurd h (Finset.mem_sdiff.1 hi).2]; norm_num
      rw [hsub, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, (ω 0).2]; norm_num
    have h2 : ∑ i ∈ (ω 0).1, (x 2 ω i) ^ 2 = 9 / 8 := by
      have hsub : ∑ i ∈ (ω 0).1, (x 2 ω i) ^ 2 = ∑ _ ∈ (ω 0).1, (9 / 16 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hx2 ω i, ite_eq_left_iff.2 fun h ↦ absurd hi h]; norm_num
      rw [hsub, Finset.sum_const, (ω 0).2]; norm_num
    rw [h1, h2]; norm_num
  have hx1_sq : ∀ ω : Fin 2 → Block 4 2, ‖x 1 ω‖ ^ 2 = 4 := fun _ ↦ onesVec_norm_sq 4
  have hup_pt : ∀ ω : Fin 2 → Block 4 2, reducedObj (dqF 4 0) (dqH 4) (dqA 4) 0 0 -
      reducedObj (dqF 4 0) (dqH 4) (dqA 4) 0 (x 1 ω) = -2 := fun _ ↦ by
    simp [reducedObj_apply, dqF, dqH, show x 1 _ = onesVec 4 from rfl, onesVec_norm_sq]
    norm_num
  refine ⟨hx2, hx2_sq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_const_mul_traj, integral_bcdBlockHessian_smul_id (by omega) (by omega)
      (by omega : 1 ≤ 2) le_rfl 1 rfl μVal (x 2) (dqX_adapted 0 (onesVec 4) μ 2 (by omega) le_rfl)]
    simp_rw [hx2_sq, integral_const_traj 2 4 2 (by omega)]; ring
  · rw [integral_const_mul_traj, integral_bcdBlockHessian_smul_id (by omega) (by omega)
      le_rfl (by omega : 1 ≤ 2) 0 rfl (μ 1) (x 1) (dqX_adapted 0 (onesVec 4) μ 1 le_rfl (by omega))]
    simp_rw [hx1_sq, integral_const_traj 2 4 2 (by omega), hμ1]; norm_num
  · simp_rw [hx1_sq]; exact integral_const_traj 2 4 2 (by omega) _
  · simp_rw [hx2_sq]; exact integral_const_traj 2 4 2 (by omega) _
  · simp_rw [hup_pt]; exact integral_const_traj 2 4 2 (by omega) _

end DiagonalQuadraticModel

section Refutations

/-- **Refuted Source Claim**: `lemma:bcd:bound` (b) (`main.tex:1076`) and its inequality form
(`gamma:1111`, `main.tex:1989`) both fail under all standing and local hypotheses on
`n = m = s = 4, k = 2` (`2 ≤ k ≤ n - 1`). Here `lhs = 1 / 8 > 1 / 16 = rhs`. -/
theorem lemma_bcd_bound_b_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (h : EuclideanSpace ℝ (Fin 4) → ℝ)
      (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (b xBar : EuclideanSpace ℝ (Fin 4))
      (Mtilde : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (L_f L_h V_s M_s A_s θ₁ θ₂ : ℝ) (μ : ℕ → ℝ)
      (x y : ℕ → (Fin 1 → Block 4 2) → EuclideanSpace ℝ (Fin 4)),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 4 L_h V_s M_s A_s ∧
        HasQuadMajorizer f gradF Mtilde 4 V_s M_s ∧ IsGlobalSparseMin f h A b 4 xBar ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 ≤ L_f ∧
        IsSPGMBCDProcess gradF h A b Mtilde 4 2 1 θ₁ θ₂ μ x y ∧
        (∀ t ω, ‖gradF (x t ω)‖ ≤ L_f) ∧
        let r1 : (Fin 1 → Block 4 2) → EuclideanSpace ℝ (Fin 4) := fun ω ↦
          penalizedSmoothGrad gradF A b (y 1 ω) (μ 1) (x 1 ω)
        let lhs : ℝ := ∫ ω,
          ⟪bcdBlockHessian A Mtilde θ₁ θ₂ (μ 1) (ω 0).1 (x 2 ω - x 1 ω), x 2 ω⟫
            ∂uniformTrajMeasure 1 4 2
        let rhs : ℝ := -((2 : ℝ) / 4) * ∫ ω, ⟪r1 ω, x 2 ω⟫ ∂uniformTrajMeasure 1 4 2
        lhs ≠ rhs ∧ ¬ (lhs ≤ rhs) := by
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ)
  let xC : EuclideanSpace ℝ (Fin 4) := -e0
  let μ : ℕ → ℝ := fun _ ↦ 1
  let x := dqX 4 2 1 xC 0 μ
  have hGlob := dq_global xC; have hStand := hGlob.toStanding 4
  have hProc := dqX_isProcess (n := 4) (k := 2) (T := 1) xC 0 (μ := μ)
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
  have hx1 (ω : Fin 1 → Block 4 2) : x 1 ω = 0 := rfl
  have hx2 (ω : Fin 1 → Block 4 2) (i : Fin 4) :
      x 2 ω i = if i ∈ (ω 0).1 then (e0 i) / (-4 : ℝ) else 0 := by
    simp only [x, dqX, zero_lt_one, ↓reduceDIte, PiLp.zero_apply, xC, PiLp.neg_apply,
      Subsingleton.elim (⟨0, zero_lt_one⟩ : Fin 1) 0]
    split_ifs <;> simp [μ]; ring
  have hgrad : ∀ t ω, ‖dqGradF 4 xC (x t ω)‖ ≤ (2 : ℝ) := fun t ω ↦ by
    have hnorm_e0 : ‖e0‖ = 1 := by simp [e0]
    have hxC_norm : ‖xC‖ = 1 := by simp [xC, hnorm_e0]
    have hx_le : ∀ r, ‖x r ω‖ ≤ 1 := fun r ↦ by
      rcases r with _ | _ | k
      · simp [x, dqX]
      · simp [x, dqX]
      · suffices ‖x 2 ω‖ ≤ 1 by
          induction k with
          | zero => exact this
          | succ m ih =>
            have heq : x (m + 1 + 2) ω = x (m + 2) ω := by
              simp [x, dqX, show ¬ (m + 1 < 1) by omega]
            simpa [heq] using ih
        rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_one.2 ?_
        have hle : ∑ i : Fin 4, ‖x 2 ω i‖ ^ 2 ≤ ∑ i : Fin 4, (e0 i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [hx2 ω i]; split_ifs
            · fin_cases i <;> simp [e0]; norm_num
            · simp only [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        exact hle.trans_eq (by rw [← EuclideanSpace.real_norm_sq_eq, hnorm_e0, one_pow])
    exact (norm_sub_le (x t ω) xC).trans (by linarith [hx_le t])
  refine ⟨dqF 4 xC, dqGradF 4 xC, dqH 4, dqA 4, 0, xC, dqA 4, 2, 0, 1, 1, 1, 1, 1, μ, x, x,
    hGlob, hStand, by simpa using hStand.toQuadMajorizer_smul_id, dq_min xC, zero_lt_one,
    zero_lt_one, by norm_num, hProc, hgrad, ?_⟩
  have hmem_int : ∫ ω : Fin 1 → Block 4 2,
      (if (0 : Fin 4) ∈ (ω 0).1 then (1 : ℝ) else 0) ∂uniformTrajMeasure 1 4 2 = 1 / 2 := by
    have hc := integral_traj_cond_block (T := 1) (n := 4) (k := 2) (by omega)
      (t := 1) le_rfl le_rfl (fun _ B ↦ if (0 : Fin 4) ∈ B.1 then (1 : ℝ) else 0)
      (fun _ _ _ _ ↦ rfl)
    rw [Subsingleton.elim (⟨1 - 1, by omega⟩ : Fin 1) 0] at hc
    rw [hc, show (fun _ : Fin 1 → Block 4 2 ↦
        ∫ B, (if (0 : Fin 4) ∈ B.1 then (1 : ℝ) else 0) ∂uniformBlockMeasure 4 2) =
      fun _ ↦ ((2 : ℝ) / 4) from funext fun _ ↦ block_mem_integral (by omega) (by omega) 0,
      integral_const_traj 1 4 2 (by omega)]
    norm_num
  have hlhs_pt (ω : Fin 1 → Block 4 2) :
      ⟪bcdBlockHessian (dqA 4) (dqA 4) 1 1 (μ 1) (ω 0).1 (x 2 ω - x 1 ω), x 2 ω⟫ =
        (1 / 4 : ℝ) * (if (0 : Fin 4) ∈ (ω 0).1 then (1 : ℝ) else 0) := by
    have hbp : blockProj (ω 0).1 (x 2 ω) = x 2 ω := by
      ext i; simp only [blockProj_apply, hx2]; split_ifs <;> rfl
    rw [dq_bcdBlockHessian, hx1, sub_zero, show μ 1 = 1 from rfl, real_inner_smul_left,
      hbp, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [hx2, e0, PiLp.single_apply, Fin.isValue]
    by_cases h0 : (0 : Fin 4) ∈ (ω 0).1 <;> simp [h0]; norm_num
  have hrhs_pt (ω : Fin 1 → Block 4 2) :
      ⟪penalizedSmoothGrad (dqGradF 4 xC) (dqA 4) 0 (x 1 ω) (μ 1) (x 1 ω), x 2 ω⟫ =
        (-1 / 4 : ℝ) * (if (0 : Fin 4) ∈ (ω 0).1 then (1 : ℝ) else 0) := by
    have hr : penalizedSmoothGrad (dqGradF 4 xC) (dqA 4) 0 (x 1 ω) (μ 1) (x 1 ω) = e0 := by
      simp [penalizedSmoothGrad_apply, dqGradF, dqA, hx1, xC]
    rw [hr, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, hx2, e0, PiLp.single_apply, Fin.isValue]
    by_cases h0 : (0 : Fin 4) ∈ (ω 0).1 <;> simp [h0]; norm_num
  dsimp only; simp_rw [hlhs_pt, hrhs_pt, integral_const_mul_traj, hmem_int]
  constructor <;> norm_num

/-- **Refuted Source Claim**: Appendix `Lemma C.1` (`lemma:BCD:Ht1:Ht`) (`main.tex:2118-2120`) fails
under all standing and local hypotheses on `n = m = s = 4, k = 2` (`2 ≤ k ≤ n - 1`). Here
`LHS = 125 / 32 > 97 / 32 = RHS`. -/
theorem lemma_bcd_ht1_ht_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (h : EuclideanSpace ℝ (Fin 4) → ℝ)
      (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (b xBar : EuclideanSpace ℝ (Fin 4))
      (Mtilde : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (L_f L_h V_s M_s A_s θ₁ θ₂ η ε : ℝ) (t₀ : ℕ) (μ : ℕ → ℝ)
      (x y : ℕ → (Fin 2 → Block 4 2) → EuclideanSpace ℝ (Fin 4)),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 4 L_h V_s M_s A_s ∧
        HasQuadMajorizer f gradF Mtilde 4 V_s M_s ∧ IsGlobalSparseMin f h A b 4 xBar ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 < ε ∧ 0 ≤ L_f ∧ 1 ≤ t₀ ∧
        IsSPGMBCDProcess gradF h A b Mtilde 4 2 2 θ₁ θ₂ μ x y ∧
        (∀ t ω, ‖gradF (x t ω)‖ ≤ L_f) ∧
        ∀ (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫),
          (Aup (k := 2) A (by decide) (by decide) -
            Alow (k := 2) A (by decide) (by decide) * (1 + ε)) / ε ≤ θ₁ ∧
          (Vup (k := 2) Mtilde hM (by decide) (by decide) -
            Vlow (k := 2) Mtilde hM (by decide) (by decide) * (1 + ε)) / ε ≤ θ₂ ∧
          η = (Aup (k := 2) A (by decide) (by decide) + θ₁) / V_s ∧
          (∀ t : ℕ, μ t = η / ((t : ℝ) + (t₀ : ℝ))) ∧
          ¬ (∫ ω, (1 / 2 : ℝ) *
                ⟪x 2 ω - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ (μ 2) (ω 1).1 (x 2 ω - xBar)⟫
                ∂uniformTrajMeasure 2 4 2 ≤
              ∫ ω, (1 / 2 : ℝ) *
                  ⟪x 2 ω - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ (μ 1) (ω 0).1 (x 2 ω - xBar)⟫
                  ∂uniformTrajMeasure 2 4 2 +
                (V_s * ((2 : ℝ) / 4) / 2) * ∫ ω, ‖x 2 ω - xBar‖ ^ 2 ∂uniformTrajMeasure 2 4 2) := by
  let μ : ℕ → ℝ := fun t ↦ (2 : ℝ) / ((t : ℝ) + 1)
  have hμ_pos : ∀ t, 0 < μ t := fun t ↦ div_pos two_pos (by positivity)
  let x := dqX 4 2 2 0 (onesVec 4) μ
  have hGlob := dq_global (0 : EuclideanSpace ℝ (Fin 4)); have hStand := hGlob.toStanding 4
  have hProc := dqX_isProcess (n := 4) (k := 2) (T := 2) 0 (onesVec 4) hμ_pos
    fun t ↦ div_le_div_of_nonneg_left two_pos.le (by positivity) (by push_cast; linarith)
  obtain ⟨_, _, hgrad, _⟩ := dqX_zero_props (n := 4) (k := 2) (T := 2) hμ_pos
  have hμ1 : μ 1 = 1 := by simp [μ]; norm_num
  obtain ⟨hx2, _, hlhs, _, _, hrhs2, _⟩ := dq42_quad_integrals hμ1 (μ 2)
  refine ⟨dqF 4 0, dqGradF 4 0, dqH 4, dqA 4, 0, 0, dqA 4, 2, 0, 1, 1, 1, 1, 1, 2, 1, 1, μ, x, x,
    hGlob, hStand, by simpa using hStand.toQuadMajorizer_smul_id, dq_min 0, zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, le_rfl, hProc, fun t ω ↦ (hgrad t ω).trans (by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]),
    fun hM ↦ ?_⟩
  obtain ⟨hAup, hAlow, hVup, hVlow, _, _⟩ :=
    dq_spectral (n := 4) (k := 2) (by decide) (by decide) 1 1 (μ 1) hM
  refine ⟨by rw [hAup, hAlow]; norm_num, by rw [hVup, hVlow]; norm_num,
    by rw [hAup]; norm_num, fun t ↦ by simp [μ], fun hle ↦ ?_⟩
  simp only [sub_zero] at hle
  have hrhs1 : ∫ ω, (1 / 2 : ℝ) *
        ⟪x 2 ω, bcdBlockHessian (dqA 4) (dqA 4) 1 1 (μ 1) (ω 0).1 (x 2 ω)⟫
        ∂uniformTrajMeasure 2 4 2 = 9 / 4 := by
    have hpt (ω : Fin 2 → Block 4 2) :
        (1 / 2 : ℝ) * ⟪x 2 ω, bcdBlockHessian (dqA 4) (dqA 4) 1 1 (μ 1) (ω 0).1 (x 2 ω)⟫ =
          9 / 4 := by
      rw [dq_bcdBlockHessian, real_inner_smul_right, ← blockProj_idem (ω 0).1 (x 2 ω),
        ← blockProj_selfAdjoint, inner_blockProj, hμ1]
      have hsum : ∑ i ∈ (ω 0).1, x 2 ω i * x 2 ω i = ∑ _ ∈ (ω 0).1, (9 / 16 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hx2 ω i, ite_eq_left_iff.2 fun h ↦ absurd hi h]; norm_num
      rw [hsum, Finset.sum_const, (ω 0).2]; norm_num
    simp_rw [hpt]; exact integral_const_traj 2 4 2 (by omega) _
  rw [hlhs, hrhs1, hrhs2, show μ 2 = 2 / 3 by simp [μ]; norm_num] at hle; norm_num at hle

/-- **Refuted Source Claim**: the recursive inequality of `theorem:DEC:stepsize:constant`
(`main.tex:1108`) fails strictly at `t = 1` under all standing and local hypotheses on
`n = m = s = 4, k = 2` (`2 ≤ k ≤ n - 1`). Here `LHS = 25 / 8 > 3 = RHS`. -/
theorem theorem_dec_stepsize_constant_rec_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (h : EuclideanSpace ℝ (Fin 4) → ℝ)
      (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (b xBar : EuclideanSpace ℝ (Fin 4))
      (Mtilde : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (L_f L_h V_s M_s A_s θ₁ θ₂ ε μBar : ℝ) (μ : ℕ → ℝ)
      (x y : ℕ → (Fin 2 → Block 4 2) → EuclideanSpace ℝ (Fin 4)),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 4 L_h V_s M_s A_s ∧
        HasQuadMajorizer f gradF Mtilde 4 V_s M_s ∧ IsGlobalSparseMin f h A b 4 xBar ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 < ε ∧ 0 ≤ L_f ∧ 0 < μBar ∧ (∀ t, μ t = μBar) ∧
        IsSPGMBCDProcess gradF h A b Mtilde 4 2 2 θ₁ θ₂ μ x y ∧
        (∀ t ω, ‖gradF (x t ω)‖ ≤ L_f) ∧
        ∀ (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫),
          (Aup (k := 2) A (by decide) (by decide) -
            Alow (k := 2) A (by decide) (by decide) * (1 + ε)) / ε ≤ θ₁ ∧
          (Vup (k := 2) Mtilde hM (by decide) (by decide) -
            Vlow (k := 2) Mtilde hM (by decide) (by decide) * (1 + ε)) / ε ≤ θ₂ ∧
          let Sup := Hup (k := 2) A Mtilde hM θ₁ θ₂ μBar (by decide) (by decide)
          let Slow := Hlow (k := 2) A Mtilde hM θ₁ θ₂ μBar (by decide) (by decide)
          let γ := 1 - V_s / Sup
          let L_F := compositeLipConst L_f L_h A
          let Upsilon1 : (Fin 2 → Block 4 2) → ℝ := fun ω ↦
            reducedObj f h A b xBar - reducedObj f h A b (x 1 ω) + (μ 0 * L_h ^ 2) / 2 +
              (2 * L_F * L_h / V_s) * ‖A‖ * (μ 0 / μ 1 - 1)
          0 < γ ∧ γ < 1 ∧
          ¬ (∫ ω, (1 / 2 : ℝ) *
                ⟪x 2 ω - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ (μ 2) (ω 1).1 (x 2 ω - xBar)⟫
                ∂uniformTrajMeasure 2 4 2 ≤
              γ * ∫ ω, (1 / 2 : ℝ) *
                  ⟪x 1 ω - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ (μ 1) (ω 0).1 (x 1 ω - xBar)⟫
                  ∂uniformTrajMeasure 2 4 2 +
                ((2 : ℝ) / 4) * ((∫ ω, Upsilon1 ω ∂uniformTrajMeasure 2 4 2) +
                  2 * L_F ^ 2 / Slow + (3 + 2 * ε) * L_F * ‖xBar‖)) := by
  let μ : ℕ → ℝ := fun _ ↦ 1
  let x := dqX 4 2 2 0 (onesVec 4) μ
  have hGlob := dq_global (0 : EuclideanSpace ℝ (Fin 4)); have hStand := hGlob.toStanding 4
  have hProc := dqX_isProcess (n := 4) (k := 2) (T := 2) 0 (onesVec 4)
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
  obtain ⟨_, _, hgrad, _⟩ := dqX_zero_props (n := 4) (k := 2) (T := 2) (fun _ ↦ zero_lt_one)
  obtain ⟨_, _, hlhs, hrhs1, _, _, hup⟩ := dq42_quad_integrals (μ := μ) rfl 1
  refine ⟨dqF 4 0, dqGradF 4 0, dqH 4, dqA 4, 0, 0, dqA 4, 2, 0, 1, 1, 1, 1, 1, 1, 1, μ, x, x,
    hGlob, hStand, by simpa using hStand.toQuadMajorizer_smul_id, dq_min 0, zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, fun _ ↦ rfl, hProc,
    fun t ω ↦ (hgrad t ω).trans (by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]),
    fun hM ↦ ?_⟩
  obtain ⟨hAup, hAlow, hVup, hVlow, hHup, hHlow⟩ :=
    dq_spectral (n := 4) (k := 2) (by decide) (by decide) 1 1 1 hM
  refine ⟨by rw [hAup, hAlow]; norm_num, by rw [hVup, hVlow]; norm_num,
    by rw [hHup]; norm_num, by rw [hHup]; norm_num, fun hle ↦ ?_⟩
  simp only [sub_zero, norm_zero, mul_zero, zero_pow two_ne_zero, zero_mul, add_zero, zero_div]
    at hle
  have hLF : compositeLipConst 2 0 (dqA 4) = 2 := by simp [compositeLipConst_def]
  rw [hlhs, hrhs1, hHup, hHlow, hup, hLF] at hle
  norm_num at hle

/-- **Refuted Source Claim**: the finite-horizon convergence bounds `eq:BCD:constant:F` and
`eq:BCD:constant:x` of `theorem:DEC:stepsize:constant` (`main.tex:1110-1115`) both fail strictly
at `t = 45` on `n = m = s = 400, k = 2` (`2 ≤ k ≤ n - 1`). Here `Δ_F^45 ≥ 156 > 100 > RHS_F`
and `Δ_x^46 ≥ 310 > 200 > RHS_x`. -/
theorem theorem_dec_stepsize_constant_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 400) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 400) → EuclideanSpace ℝ (Fin 400))
      (h : EuclideanSpace ℝ (Fin 400) → ℝ)
      (A : EuclideanSpace ℝ (Fin 400) →L[ℝ] EuclideanSpace ℝ (Fin 400))
      (b xBar : EuclideanSpace ℝ (Fin 400))
      (Mtilde : EuclideanSpace ℝ (Fin 400) →L[ℝ] EuclideanSpace ℝ (Fin 400))
      (L_f L_h V_s M_s A_s θ₁ θ₂ ε μBar : ℝ) (μ : ℕ → ℝ)
      (x y : ℕ → (Fin 45 → Block 400 2) → EuclideanSpace ℝ (Fin 400)),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 400 L_h V_s M_s A_s ∧
        HasQuadMajorizer f gradF Mtilde 400 V_s M_s ∧ IsGlobalSparseMin f h A b 400 xBar ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 < ε ∧ 0 ≤ L_f ∧ 0 < μBar ∧ (∀ t, μ t = μBar) ∧
        IsSPGMBCDProcess gradF h A b Mtilde 400 2 45 θ₁ θ₂ μ x y ∧
        (∀ t ω, ‖gradF (x t ω)‖ ≤ L_f) ∧
        ∀ (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫),
          (Aup (k := 2) A (by decide) (by decide) -
            Alow (k := 2) A (by decide) (by decide) * (1 + ε)) / ε ≤ θ₁ ∧
          (Vup (k := 2) Mtilde hM (by decide) (by decide) -
            Vlow (k := 2) Mtilde hM (by decide) (by decide) * (1 + ε)) / ε ≤ θ₂ ∧
          let Sup := Hup (k := 2) A Mtilde hM θ₁ θ₂ μBar (by decide) (by decide)
          let γ := 1 - V_s / Sup
          let L_F := compositeLipConst L_f L_h A
          let Δx1 := ∫ ω, ‖x 1 ω - xBar‖ ^ 2 ∂uniformTrajMeasure 45 400 2
          let Δx46 := ∫ ω, ‖x 46 ω - xBar‖ ^ 2 ∂uniformTrajMeasure 45 400 2
          let ΔF45 := ∫ ω, ((Finset.Icc 1 45).inf' (Finset.nonempty_Icc.2 (by decide))
            (fun i ↦ reducedObj f h A b (x i ω)) - reducedObj f h A b xBar)
            ∂uniformTrajMeasure 45 400 2
          let K3 := (V_s * (1 + ε) / 2) * Δx1
          let D3 := 2 * L_F ^ 2 / (θ₁ + Aup (k := 2) A (by decide) (by decide)) + L_h ^ 2 / 2
          0 < γ ∧ γ < 1 ∧
          ¬ (ΔF45 ≤ K3 * γ ^ 45 + D3 * μBar + (3 + 2 * ε) * L_F * ‖xBar‖) ∧
          ¬ (Δx46 ≤ (K3 * γ ^ 45 + D3 * μBar + (3 + 2 * ε) * L_F * ‖xBar‖) * (2 / V_s)) := by
  let μ : ℕ → ℝ := fun _ ↦ 1 / 10
  have hμ_pos : ∀ t, 0 < μ t := fun _ ↦ by norm_num [μ]
  let x := dqX 400 2 45 0 (onesVec 400) μ
  have hGlob := dq_global (0 : EuclideanSpace ℝ (Fin 400)); have hStand := hGlob.toStanding 400
  have hProc := dqX_isProcess (n := 400) (k := 2) (T := 45) 0 (onesVec 400) hμ_pos
    (fun _ ↦ le_rfl)
  obtain ⟨_, _, hgrad, _⟩ := dqX_zero_props (n := 400) (k := 2) (T := 45) hμ_pos
  refine ⟨dqF 400 0, dqGradF 400 0, dqH 400, dqA 400, 0, 0, dqA 400, 20, 0, 1, 1, 1, 1, 1, 1,
    1 / 10, μ, x, x, hGlob, hStand, by simpa using hStand.toQuadMajorizer_smul_id, dq_min 0,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, fun _ ↦ rfl, hProc,
    fun t ω ↦ (hgrad t ω).trans_eq (by
      rw [Nat.cast_ofNat, show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]),
    fun hM ↦ ?_⟩
  obtain ⟨hAup, hAlow, hVup, hVlow, hHup, _⟩ :=
    dq_spectral (n := 400) (k := 2) (by decide) (by decide) 1 1 (1 / 10) hM
  refine ⟨by rw [hAup, hAlow]; norm_num, by rw [hVup, hVlow]; norm_num,
    by rw [hHup]; norm_num, by rw [hHup]; norm_num, ?_⟩
  have hγ_pow : (21 / 22 : ℝ) ^ 45 < 15 / 100 := by
    have h9 : (21 / 22 : ℝ) ^ 9 < 2 / 3 := by norm_num
    have h45 := pow_lt_pow_left₀ h9 (by positivity) (by omega : 5 ≠ 0)
    rw [← pow_mul] at h45; linarith [show (2 / 3 : ℝ) ^ 5 < 15 / 100 by norm_num]
  have hΔx1 : ∫ ω, ‖x 1 ω - 0‖ ^ 2 ∂uniformTrajMeasure 45 400 2 = 400 := by
    have hx1 : ∀ ω, ‖x 1 ω‖ ^ 2 = 400 := fun _ ↦ by simpa [x, dqX] using onesVec_norm_sq 400
    simp_rw [sub_zero, hx1]; exact integral_const_traj 45 400 2 (by omega) _
  have hΔF45 : (156 : ℝ) ≤ ∫ ω, ((Finset.Icc 1 45).inf' (Finset.nonempty_Icc.2 (by decide))
      (fun i ↦ reducedObj (dqF 400 0) (dqH 400) (dqA 400) 0 (x i ω)) -
        reducedObj (dqF 400 0) (dqH 400) (dqA 400) 0 0) ∂uniformTrajMeasure 45 400 2 := by
    have hlb := dqX_zero_deltaF_lb (n := 400) (k := 2) (T := 45) (by omega) (by omega) hμ_pos
      (t := 45) (by omega) le_rfl
    linarith [show (((400 : ℕ) : ℝ) * (1 - ((44 : ℕ) : ℝ) * (2 : ℕ) / (400 : ℕ))) / 2 = 156 by
      norm_num]
  have hΔx46 : (310 : ℝ) ≤ ∫ ω, ‖x 46 ω - 0‖ ^ 2 ∂uniformTrajMeasure 45 400 2 := by
    simp_rw [sub_zero]
    have hlb := dqX_norm_sq_lb (n := 400) (k := 2) (T := 45) (by omega) (by omega) hμ_pos
      (t := 45) le_rfl
    linarith [show ((400 : ℕ) : ℝ) * (1 - ((45 : ℕ) : ℝ) * (2 : ℕ) / (400 : ℕ)) = 310 by
      norm_num]
  have hLF : compositeLipConst 20 0 (dqA 400) = 20 := by simp [compositeLipConst_def]
  constructor <;> intro hle <;>
    rw [hΔx1, hHup, hAup, hLF, norm_zero, mul_zero, add_zero] at hle <;>
    nlinarith [show (1 - 1 / ((1 + 1) / (1 / 10 : ℝ) + 1 + 1)) ^ 45 = (21 / 22 : ℝ) ^ 45 by
      norm_num]

/-- **Refuted Source Claim**: the recursive inequality of `theorem:DEC:stepsize:diminishing`
(`main.tex:1124`) fails strictly at `t = 1` under all standing and local hypotheses on
`n = m = s = 4, k = 2` (`2 ≤ k ≤ n - 1`). Here `Φ² - Φ¹ = 1 / 8 > 0 = RHS`. -/
theorem theorem_dec_stepsize_diminishing_rec_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (h : EuclideanSpace ℝ (Fin 4) → ℝ)
      (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (b xBar : EuclideanSpace ℝ (Fin 4))
      (Mtilde : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (L_f L_h V_s M_s A_s θ₁ θ₂ η ε : ℝ) (t₀ : ℕ) (μ : ℕ → ℝ)
      (x y : ℕ → (Fin 2 → Block 4 2) → EuclideanSpace ℝ (Fin 4)),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 4 L_h V_s M_s A_s ∧
        HasQuadMajorizer f gradF Mtilde 4 V_s M_s ∧ IsGlobalSparseMin f h A b 4 xBar ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 < ε ∧ 0 ≤ L_f ∧ 1 ≤ t₀ ∧
        IsSPGMBCDProcess gradF h A b Mtilde 4 2 2 θ₁ θ₂ μ x y ∧
        (∀ t ω, ‖gradF (x t ω)‖ ≤ L_f) ∧
        ∀ (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫),
          (Aup (k := 2) A (by decide) (by decide) -
            Alow (k := 2) A (by decide) (by decide) * (1 + ε)) / ε ≤ θ₁ ∧
          (Vup (k := 2) Mtilde hM (by decide) (by decide) -
            Vlow (k := 2) Mtilde hM (by decide) (by decide) * (1 + ε)) / ε ≤ θ₂ ∧
          η = (Aup (k := 2) A (by decide) (by decide) + θ₁) / V_s ∧
          (∀ t : ℕ, μ t = η / ((t : ℝ) + (t₀ : ℝ))) ∧
          let Slow1 := Hlow (k := 2) A Mtilde hM θ₁ θ₂ (μ 1) (by decide) (by decide)
          let L_F := compositeLipConst L_f L_h A
          let Lp_F := dimCompositeLipConst L_f L_h (t₀ : ℝ) A
          let Upsilon1 : (Fin 2 → Block 4 2) → ℝ := fun ω ↦
            reducedObj f h A b xBar - reducedObj f h A b (x 1 ω) + (μ 0 * L_h ^ 2) / 2 +
              (2 * L_F * L_h / V_s) * ‖A‖ * (μ 0 / μ 1 - 1)
          let Φ1 := ∫ ω, ((1 / 2 : ℝ) *
              ⟪x 1 ω - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ (μ 1) (ω 0).1 (x 1 ω - xBar)⟫ -
            ((2 : ℝ) / 4) * (V_s / 2) * ‖x 1 ω - xBar‖ ^ 2) ∂uniformTrajMeasure 2 4 2
          let Φ2 := ∫ ω, ((1 / 2 : ℝ) *
              ⟪x 2 ω - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ (μ 2) (ω 1).1 (x 2 ω - xBar)⟫ -
            ((2 : ℝ) / 4) * (V_s / 2) * ‖x 2 ω - xBar‖ ^ 2) ∂uniformTrajMeasure 2 4 2
          ¬ (Φ2 - Φ1 ≤ ((2 : ℝ) / 4) * (∫ ω, Upsilon1 ω ∂uniformTrajMeasure 2 4 2) +
            2 * ((2 : ℝ) / 4) * Lp_F ^ 2 / Slow1 +
            (3 + 2 * ε) * ((2 : ℝ) / 4) * Lp_F * ‖xBar‖) := by
  let μ : ℕ → ℝ := fun t ↦ (2 : ℝ) / ((t : ℝ) + 1)
  have hμ_pos : ∀ t, 0 < μ t := fun t ↦ div_pos two_pos (by positivity)
  let x := dqX 4 2 2 0 (onesVec 4) μ
  have hGlob := dq_global (0 : EuclideanSpace ℝ (Fin 4)); have hStand := hGlob.toStanding 4
  have hProc := dqX_isProcess (n := 4) (k := 2) (T := 2) 0 (onesVec 4) hμ_pos
    fun t ↦ div_le_div_of_nonneg_left two_pos.le (by positivity) (by push_cast; linarith)
  obtain ⟨_, _, hgrad, _⟩ := dqX_zero_props (n := 4) (k := 2) (T := 2) hμ_pos
  have hμ1 : μ 1 = 1 := by simp [μ]; norm_num
  obtain ⟨_, _, hlhs2, hrhs1, hx1_sq, hx2_sq, hup⟩ := dq42_quad_integrals hμ1 (μ 2)
  refine ⟨dqF 4 0, dqGradF 4 0, dqH 4, dqA 4, 0, 0, dqA 4, 2, 0, 1, 1, 1, 1, 1, 2, 1, 1, μ, x, x,
    hGlob, hStand, by simpa using hStand.toQuadMajorizer_smul_id, dq_min 0, zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, le_rfl, hProc, fun t ω ↦ (hgrad t ω).trans (by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]),
    fun hM ↦ ?_⟩
  obtain ⟨hAup, hAlow, hVup, hVlow, _, hHlow⟩ :=
    dq_spectral (n := 4) (k := 2) (by decide) (by decide) 1 1 (μ 1) hM
  refine ⟨by rw [hAup, hAlow]; norm_num, by rw [hVup, hVlow]; norm_num,
    by rw [hAup]; norm_num, fun t ↦ by simp [μ], fun hle ↦ ?_⟩
  simp only [sub_zero, norm_zero, mul_zero, zero_pow two_ne_zero, zero_mul, add_zero, zero_div]
    at hle
  have hPhi1 : ∫ ω, ((1 / 2 : ℝ) *
        ⟪x 1 ω, bcdBlockHessian (dqA 4) (dqA 4) 1 1 (μ 1) (ω 0).1 (x 1 ω)⟫ -
      ((2 : ℝ) / 4) * (1 / 2) * ‖x 1 ω‖ ^ 2) ∂uniformTrajMeasure 2 4 2 = 3 := by
    rw [integral_sub_traj, hrhs1, integral_const_mul_traj, hx1_sq]; norm_num
  have hPhi2 : ∫ ω, ((1 / 2 : ℝ) *
        ⟪x 2 ω, bcdBlockHessian (dqA 4) (dqA 4) 1 1 (μ 2) (ω 1).1 (x 2 ω)⟫ -
      ((2 : ℝ) / 4) * (1 / 2) * ‖x 2 ω‖ ^ 2) ∂uniformTrajMeasure 2 4 2 = 25 / 8 := by
    rw [integral_sub_traj, hlhs2, integral_const_mul_traj, hx2_sq,
      show μ 2 = 2 / 3 by simp [μ]; norm_num]; norm_num
  have hLp : dimCompositeLipConst 2 0 ((1 : ℕ) : ℝ) (dqA 4) = 2 := by
    simp [dimCompositeLipConst_def]
  rw [hPhi1, hPhi2, hup, hLp, hHlow, hμ1] at hle; norm_num at hle

/-- **Refuted Source Claim**: the finite-horizon convergence bounds `eq:BCD:diminishing:F` and
`eq:BCD:diminishing:x` of `theorem:DEC:stepsize:diminishing` (`main.tex:1126-1131`) both fail
strictly at `t = 50` on `n = m = s = 1000, k = 2` (`2 ≤ k ≤ n - 1`). Here
`Δ_F^50 ≥ 451 > 240 ≥ RHS_F` and `Δ_x^51 ≥ 900 > 471 > RHS_x`. -/
theorem theorem_dec_stepsize_diminishing_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 1000) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1000) → EuclideanSpace ℝ (Fin 1000))
      (h : EuclideanSpace ℝ (Fin 1000) → ℝ)
      (A : EuclideanSpace ℝ (Fin 1000) →L[ℝ] EuclideanSpace ℝ (Fin 1000))
      (b xBar : EuclideanSpace ℝ (Fin 1000))
      (Mtilde : EuclideanSpace ℝ (Fin 1000) →L[ℝ] EuclideanSpace ℝ (Fin 1000))
      (L_f L_h V_s M_s A_s θ₁ θ₂ η ε : ℝ) (t₀ : ℕ) (μ : ℕ → ℝ)
      (x y : ℕ → (Fin 50 → Block 1000 2) → EuclideanSpace ℝ (Fin 1000)),
      HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s ∧
        HasStandingObjAssumptions f gradF h A 1000 L_h V_s M_s A_s ∧
        HasQuadMajorizer f gradF Mtilde 1000 V_s M_s ∧ IsGlobalSparseMin f h A b 1000 xBar ∧
        0 < θ₁ ∧ 0 < θ₂ ∧ 0 < ε ∧ 0 ≤ L_f ∧ 1 ≤ t₀ ∧
        IsSPGMBCDProcess gradF h A b Mtilde 1000 2 50 θ₁ θ₂ μ x y ∧
        (∀ t ω, ‖gradF (x t ω)‖ ≤ L_f) ∧
        ∀ (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫),
          (Aup (k := 2) A (by decide) (by decide) -
            Alow (k := 2) A (by decide) (by decide) * (1 + ε)) / ε ≤ θ₁ ∧
          (Vup (k := 2) Mtilde hM (by decide) (by decide) -
            Vlow (k := 2) Mtilde hM (by decide) (by decide) * (1 + ε)) / ε ≤ θ₂ ∧
          η = (Aup (k := 2) A (by decide) (by decide) + θ₁) / V_s ∧
          (∀ t : ℕ, μ t = η / ((t : ℝ) + (t₀ : ℝ))) ∧
          let Sup1 := Hup (k := 2) A Mtilde hM θ₁ θ₂ (μ 1) (by decide) (by decide)
          let L_F := compositeLipConst L_f L_h A
          let Lp_F := dimCompositeLipConst L_f L_h (t₀ : ℝ) A
          let C_Upsilon := η * L_h ^ 2 / 2 + (2 * L_F * L_h / V_s) * ‖A‖
          let Δx1 := ∫ ω, ‖x 1 ω - xBar‖ ^ 2 ∂uniformTrajMeasure 50 1000 2
          let Δx51 := ∫ ω, ‖x 51 ω - xBar‖ ^ 2 ∂uniformTrajMeasure 50 1000 2
          let ΔF50 := ∫ ω, ((Finset.Icc 1 50).inf' (Finset.nonempty_Icc.2 (by decide))
            (fun i ↦ reducedObj f h A b (x i ω)) - reducedObj f h A b xBar)
            ∂uniformTrajMeasure 50 1000 2
          let K4 := (Sup1 / 2) * Δx1
          let D4 := 2 * Lp_F ^ 2 / V_s + C_Upsilon
          ¬ (ΔF50 ≤ K4 / 50 + D4 * (1 + Real.log 50) / 50 + (3 + 2 * ε) * Lp_F * ‖xBar‖) ∧
          ¬ (Δx51 ≤ (K4 / 51 + D4 * (Real.log 50 + 1) / 51 +
            (3 + 2 * ε) * Lp_F * ‖xBar‖) * (2 / V_s)) := by
  let μ : ℕ → ℝ := fun t ↦ (2 : ℝ) / ((t : ℝ) + 1)
  have hμ_pos : ∀ t, 0 < μ t := fun t ↦ div_pos two_pos (by positivity)
  let x := dqX 1000 2 50 0 (onesVec 1000) μ
  have hGlob := dq_global (0 : EuclideanSpace ℝ (Fin 1000)); have hStand := hGlob.toStanding 1000
  have hProc := dqX_isProcess (n := 1000) (k := 2) (T := 50) 0 (onesVec 1000) hμ_pos
    fun t ↦ div_le_div_of_nonneg_left two_pos.le (by positivity) (by push_cast; linarith)
  obtain ⟨_, _, hgrad, _⟩ := dqX_zero_props (n := 1000) (k := 2) (T := 50) hμ_pos
  refine ⟨dqF 1000 0, dqGradF 1000 0, dqH 1000, dqA 1000, 0, 0, dqA 1000, Real.sqrt 1000, 0,
    1, 1, 1, 1, 1, 2, 1, 1, μ, x, x, hGlob, hStand, by simpa using hStand.toQuadMajorizer_smul_id,
    dq_min 0, zero_lt_one, zero_lt_one, zero_lt_one, Real.sqrt_nonneg _, le_rfl, hProc,
    fun t ω ↦ hgrad t ω, fun hM ↦ ?_⟩
  obtain ⟨hAup, hAlow, hVup, hVlow, hHup, _⟩ :=
    dq_spectral (n := 1000) (k := 2) (by decide) (by decide) 1 1 (μ 1) hM
  refine ⟨by rw [hAup, hAlow]; norm_num, by rw [hVup, hVlow]; norm_num,
    by rw [hAup]; norm_num, fun t ↦ by simp [μ], ?_⟩
  have hlog50 : Real.log 50 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hexp : (2.7182818283 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] at hexp
    linarith [show (50 : ℝ) < (2.7182818283 : ℝ) ^ 4 by norm_num]
  have hΔx1 : ∫ ω, ‖x 1 ω - 0‖ ^ 2 ∂uniformTrajMeasure 50 1000 2 = 1000 := by
    have hx1 : ∀ ω, ‖x 1 ω‖ ^ 2 = 1000 := fun _ ↦ by simpa [x, dqX] using onesVec_norm_sq 1000
    simp_rw [sub_zero, hx1]; exact integral_const_traj 50 1000 2 (by omega) _
  have hΔF50 : (451 : ℝ) ≤ ∫ ω, ((Finset.Icc 1 50).inf' (Finset.nonempty_Icc.2 (by decide))
      (fun i ↦ reducedObj (dqF 1000 0) (dqH 1000) (dqA 1000) 0 (x i ω)) -
        reducedObj (dqF 1000 0) (dqH 1000) (dqA 1000) 0 0) ∂uniformTrajMeasure 50 1000 2 := by
    have hlb := dqX_zero_deltaF_lb (n := 1000) (k := 2) (T := 50) (by omega) (by omega) hμ_pos
      (t := 50) (by omega) le_rfl
    linarith [show (((1000 : ℕ) : ℝ) * (1 - ((49 : ℕ) : ℝ) * (2 : ℕ) / (1000 : ℕ))) / 2 = 451 by
      norm_num]
  have hΔx51 : (900 : ℝ) ≤ ∫ ω, ‖x 51 ω - 0‖ ^ 2 ∂uniformTrajMeasure 50 1000 2 := by
    simp_rw [sub_zero]
    have hlb := dqX_norm_sq_lb (n := 1000) (k := 2) (T := 50) (by omega) (by omega) hμ_pos
      (t := 50) le_rfl
    linarith [show ((1000 : ℕ) : ℝ) * (1 - ((50 : ℕ) : ℝ) * (2 : ℕ) / (1000 : ℕ)) = 900 by
      norm_num]
  have hLp : dimCompositeLipConst (Real.sqrt 1000) 0 ((1 : ℕ) : ℝ) (dqA 1000) = Real.sqrt 1000 := by
    simp [dimCompositeLipConst_def]
  constructor <;> intro hle <;>
    rw [hHup, hΔx1, hLp, Real.sq_sqrt (by norm_num), norm_zero,
      show μ 1 = 1 by simp [μ]; norm_num] at hle <;>
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, add_zero] at hle
  · linarith [hΔF50, hlog50]
  · linarith [hΔx51, hlog50]

end Refutations

end Papers.arxiv_2104_13782
