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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic

/-!
# Smooth and Optimality Analysis for `arxiv-2104.13782`

Moreau-envelope smoothness bounds (`lemma:lip:variable:mu`, `lemma:lip:variable:x` (a)–(c)),
global-Lipschitz counterexample, stationary-point definitions (`Definitions 3.3–3.5`), block-`k`
monotonicity, and the refutation of `proposition:hierarchy` (`arXiv:2104.13782v5`,
`main.tex:349-460, 1261-1380`), proved under standard Lean axioms.

Main declarations: `HasStandingObjAssumptions.hasGradientAt_smoothedObj`, `lemma_lip_variable_mu`,
`lemma_lip_variable_x_a`, `lemma_lip_variable_x_b_{grad, subdiff, lip_on, global_refuted}`,
`lemma_lip_variable_x_c_{sparse, global}`, `smoothedObj_tendsto_reducedObj`,
`Is{Basic,Lipschitz,BlockK}Stationary`, `IsBlockKStationary.mono`, `proposition_hierarchy_refuted`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_13782

section PrivateHelpers

private lemma convexOn_l1Norm {m : ℕ} :
    ConvexOn ℝ Set.univ (l1Norm : EuclideanSpace ℝ (Fin m) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Norm_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  refine (Finset.sum_le_sum fun i _ ↦ abs_add_le _ _).trans_eq ?_
  simp only [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, ← Finset.mul_sum]

private lemma l1Norm_sub_abs_le {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    |l1Norm y₁ - l1Norm y₂| ≤ Real.sqrt m * ‖y₁ - y₂‖ := by
  have h1 := l1Norm_add_le (y₁ - y₂) y₂; have h2 := l1Norm_add_le (y₂ - y₁) y₁
  rw [sub_add_cancel] at h1 h2
  rw [show y₂ - y₁ = -(y₁ - y₂) from (neg_sub _ _).symm, l1Norm_neg] at h2
  exact (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩).trans (l1Norm_le_sqrt_card_mul_norm _)

private lemma half_norm_sq_strongConvexOn {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ ^ 2 / 2) := by
  refine strongConvexOn_iff_convex.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid (z : EuclideanSpace ℝ (Fin n)) :
      ‖z - c‖ ^ 2 / 2 - (1 : ℝ) / 2 * ‖z‖ ^ 2 = -⟪z, c⟫ + ‖c‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real]; ring
  simp only [hid, smul_eq_mul, inner_add_left, real_inner_smul_left]; nlinarith [hab]

private lemma quad_l1_global {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    HasGlobalObjAssumptions (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ ^ 2 / 2)
      (fun x ↦ x - c) (fun y ↦ α * l1Norm y) (ContinuousLinearMap.id ℝ _)
      (α * Real.sqrt n) 1 1 1 := by
  have hf_lip : TauCeti.HasLipschitzGrad 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ ^ 2 / 2)
      (fun x ↦ x - c) := ⟨zero_le_one, fun x ↦ by
    simpa [Function.comp_def] using (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt
      (x - c)).comp x ((hasFDerivAt_id x).sub_const c), fun x y ↦ by simp⟩
  exact ⟨fun x ↦ hasGradientAt_iff_hasFDerivAt.2 (hf_lip.hasFDerivAt x),
    half_norm_sq_strongConvexOn c, hf_lip, ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ by
      have hc := convexOn_l1Norm.2 (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
      simp only [smul_eq_mul] at hc ⊢; nlinarith⟩, mul_nonneg hα (Real.sqrt_nonneg n),
    fun y₁ y₂ ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg hα, mul_assoc]
      exact mul_le_mul_of_nonneg_left (l1Norm_sub_abs_le y₁ y₂) hα,
    zero_lt_one, le_rfl, zero_lt_one, by simp⟩

private lemma prox_subgrad_facts {m n s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {L_h V_s M_s A_s : ℝ}
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {μ : ℝ} (hμ : 0 < μ) (c : EuclideanSpace ℝ (Fin m)) :
    let τμ := Real.toNNReal μ; let v := TauCeti.proximalMap (fun y ↦ (h y : EReal)) τμ c
    let sv := μ⁻¹ • (c - v)
    sv ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun y ↦ (h y : EReal)) v ∧
      ‖c - v‖ ^ 2 / (2 * (τμ : ℝ)) = (μ / 2) * ‖sv‖ ^ 2 ∧ ‖sv‖ ^ 2 ≤ L_h ^ 2 ∧
      h c - (μ / 2) * L_h ^ 2 ≤ TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) τμ c := by
  intro τμ v sv
  have hτμ : 0 < τμ := Real.toNNReal_pos.2 hμ; have hcoe : (τμ : ℝ) = μ := Real.coe_toNNReal μ hμ.le
  have hsv_mem : sv ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun y ↦ (h y : EReal)) v := by
    simpa [sv, hcoe] using TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _)
      hA.convex_epigraph_h hA.lsc_h hτμ c
  have hcv : c - v = μ • sv := by simp [sv, smul_inv_smul₀ hμ.ne']
  have hnorm : ‖c - v‖ ^ 2 / (2 * (τμ : ℝ)) = (μ / 2) * ‖sv‖ ^ 2 := by
    rw [hcoe, hcv, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]; field_simp
  have hsv_sq : ‖sv‖ ^ 2 ≤ L_h ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg sv, hA.Lh_nonneg]) (hA.norm_le_of_mem_subdiff_h hsv_mem)
  have heq :=
    TauCeti.moreauEnvelope_eq_toReal_add_div
      (TauCeti.isProper_coe _) hA.convex_epigraph_h hA.lsc_h hτμ c
  simp only [EReal.toReal_coe] at heq
  change TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) τμ c =
    h v + ‖c - v‖ ^ 2 / (2 * (τμ : ℝ)) at heq
  have hlip := (abs_le.1 (hA.hLip c v)).2; rw [hcv, norm_smul, Real.norm_of_nonneg hμ.le] at hlip
  refine ⟨hsv_mem, hnorm, hsv_sq, ?_⟩
  nlinarith [hμ, sq_nonneg (L_h - ‖sv‖)]

private lemma norm_grad_add_adjoint_le {m n : ℕ} {gradF_x : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin m)} {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {L_f L_h : ℝ} (hg : ‖gradF_x‖ ≤ L_f) (hv : ‖v‖ ≤ L_h) :
    ‖gradF_x + A.adjoint v‖ ≤ compositeLipConst L_f L_h A := by
  have hadj : ‖A.adjoint v‖ ≤ L_h * ‖A‖ := (A.adjoint.le_opNorm v).trans <| by
    rw [LinearIsometryEquiv.norm_map, mul_comm]; exact mul_le_mul_of_nonneg_right hv (norm_nonneg A)
  rw [compositeLipConst_def]; exact (norm_add_le _ _).trans (add_le_add hg hadj)

end PrivateHelpers

section SmoothAnalysisSection

variable {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {s : ℕ} {L_h V_s M_s A_s : ℝ}

/-- For `0 < μ`, `smoothedObj f h A b · μ` has Fréchet gradient `smoothedGrad gradF h A b μ x`
at every `x`. -/
theorem HasStandingObjAssumptions.hasGradientAt_smoothedObj
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ smoothedObj f h A b z μ) (smoothedGrad gradF h A b μ x) x := by
  simp only [smoothedObj_def]; let τμ := Real.toNNReal μ
  let g := (τμ : ℝ)⁻¹ • (A x - b - TauCeti.proximalMap (fun y ↦ (h y : EReal)) τμ (A x - b))
  have henv := (TauCeti.hasGradientAt_moreauEnvelope (TauCeti.isProper_coe _) hA.convex_epigraph_h
    hA.lsc_h (Real.toNNReal_pos.2 hμ) (A x - b)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) τμ (A z - b))
      (InnerProductSpace.toDual ℝ _ (A.adjoint g)) x := by
    refine (henv.comp x (A.hasFDerivAt.sub_const b)).congr_fderiv ?_
    ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact (A.adjoint_inner_left w g).symm
  have hfd_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradF x) +
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (A.adjoint g) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (smoothedGrad gradF h A b μ x) := by
    rw [← map_add]; simp [smoothedGrad_apply, moreauProx_def, g, τμ, Real.coe_toNNReal μ hμ.le]
  exact hasGradientAt_iff_hasFDerivAt.2 (((hA.hasGrad x).hasFDerivAt.add hcomp).congr_fderiv hfd_eq)

/-- `lemma:lip:variable:mu` (`main.tex:377-381`): For fixed `x`, `μ ↦ smoothedObj f h A b x μ`
is antitone and `½ L_h²`-Lipschitz continuous on `(0, ∞)`. -/
theorem lemma_lip_variable_mu
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    0 ≤ smoothedObj f h A b x μ₁ - smoothedObj f h A b x μ₂ ∧
      smoothedObj f h A b x μ₁ - smoothedObj f h A b x μ₂ ≤ (1 / 2) * L_h ^ 2 * (μ₂ - μ₁) := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hμ
  let τ₁ := Real.toNNReal μ₁; let τ₂ := Real.toNNReal μ₂; let c := A x - b
  have hτ₁ : 0 < τ₁ := Real.toNNReal_pos.2 hμ₁; have hτ₂ : 0 < τ₂ := Real.toNNReal_pos.2 hμ₂
  let u := TauCeti.proximalMap (fun y ↦ (h y : EReal)) τ₁ c
  let w := TauCeti.proximalMap (fun y ↦ (h y : EReal)) τ₂ c
  have he₁ :=
    TauCeti.moreauEnvelope_eq_toReal_add_div
      (TauCeti.isProper_coe _) hA.convex_epigraph_h hA.lsc_h hτ₁ c
  have he₂ :=
    TauCeti.moreauEnvelope_eq_toReal_add_div
      (TauCeti.isProper_coe _) hA.convex_epigraph_h hA.lsc_h hτ₂ c
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div (TauCeti.isProper_coe _) hA.convex_epigraph_h
    hA.lsc_h hτ₂ c (z := u) (EReal.coe_ne_top _)
  simp only [EReal.toReal_coe] at he₁ he₂ hle
  have hdiv : ‖c - u‖ ^ 2 / (2 * (τ₂ : ℝ)) ≤ ‖c - u‖ ^ 2 / (2 * (τ₁ : ℝ)) := by
    rw [Real.coe_toNNReal μ₁ hμ₁.le, Real.coe_toNNReal μ₂ hμ₂.le]; gcongr
  have hdiff : smoothedObj f h A b x μ₁ - smoothedObj f h A b x μ₂ =
      TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) τ₁ c -
        TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) τ₂ c := by
    simp only [smoothedObj_def, c, τ₁, τ₂]; ring
  refine ⟨by linarith, ?_⟩
  obtain ⟨hsv_mem, hnorm_u, hsv_sq, _⟩ := prox_subgrad_facts hA hμ₁ c
  obtain ⟨_, hnorm_w, _, _⟩ := prox_subgrad_facts hA hμ₂ c
  let sv := μ₁⁻¹ • (c - u); let tv := μ₂⁻¹ • (c - w)
  have hsub_u := (TauCeti.mem_subdifferential_coe_iff (innerₗ _) h).1 hsv_mem w
  rw [innerₗ_apply_apply] at hsub_u
  have hwu : w - u = μ₁ • sv - μ₂ • tv := by
    calc w - u = (c - u) - (c - w) := by abel
      _ = μ₁ • sv - μ₂ • tv := by simp [sv, tv, smul_inv_smul₀ hμ₁.ne', smul_inv_smul₀ hμ₂.ne']
  have hinner : ⟪w - u, sv⟫ = μ₁ * ‖sv‖ ^ 2 - μ₂ * ⟪sv, tv⟫ := by
    rw [hwu, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_comm tv sv]
  have hsq_st : 0 ≤ (μ₂ / 2) * ‖sv - tv‖ ^ 2 := by positivity
  rw [norm_sub_sq_real] at hsq_st
  linarith [hdiff, he₁, he₂, hsub_u, hnorm_u, hnorm_w, hinner, hsq_st,
    mul_le_mul_of_nonneg_left hsv_sq (by linarith : 0 ≤ (μ₂ - μ₁) / 2)]

/-- `lemma:lip:variable:x` (a) (`main.tex:388`): Sandwich inequalities and proximal attainment
for `smoothedObj`: `F(x) - (μ/2) L_h² ≤ G(x; μ) = L(x, P_μ(Ax - b); μ) ≤ F(x)`. -/
theorem lemma_lip_variable_x_a
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ) :
    reducedObj f h A b x - (μ / 2) * L_h ^ 2 ≤ smoothedObj f h A b x μ ∧
      smoothedObj f h A b x μ = penalizedObjReal f h A b x (moreauProx h μ (A x - b)) μ ∧
      smoothedObj f h A b x μ ≤ reducedObj f h A b x := by
  let τμ := Real.toNNReal μ; let c := A x - b; have hτμ : 0 < τμ := Real.toNNReal_pos.2 hμ
  have heq :=
    TauCeti.moreauEnvelope_eq_toReal_add_div
      (TauCeti.isProper_coe _) hA.convex_epigraph_h hA.lsc_h hτμ c
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div (TauCeti.isProper_coe _) hA.convex_epigraph_h
    hA.lsc_h hτμ c (z := c) (EReal.coe_ne_top _)
  simp only [EReal.toReal_coe, sub_self, norm_zero, zero_pow two_ne_zero, zero_div,
    add_zero] at heq hle
  have hlow := (prox_subgrad_facts hA hμ c).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [smoothedObj_def, reducedObj_def]; change f x + h c - _ ≤ f x + _; linarith [hlow]
  · simp only [smoothedObj_def, penalizedObjReal_def, penalizedSmoothTerm_def, moreauProx_def]
    change f x + TauCeti.moreauEnvelope _ τμ c =
      f x + (1 / (2 * μ)) * ‖c - TauCeti.proximalMap _ τμ c‖ ^ 2 + h _
    rw [heq, Real.coe_toNNReal μ hμ.le]; ring
  · simp only [smoothedObj_def, reducedObj_def]; change f x + _ ≤ f x + h c; linarith

/-- `lemma:lip:variable:x` (b) (`main.tex:390`): Pointwise gradient bound for `smoothedGrad`
at any point where `‖∇f(x)‖ ≤ L_f`. -/
theorem lemma_lip_variable_x_b_grad
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)} {L_f μ : ℝ}
    (hμ : 0 < μ) (hx : ‖gradF x‖ ≤ L_f) :
    ‖smoothedGrad gradF h A b μ x‖ ≤ compositeLipConst L_f L_h A := by
  let v₀ := μ⁻¹ • (A x - b - moreauProx h μ (A x - b))
  have hv₀ : v₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (h z : EReal)) (moreauProx h μ (A x - b)) := by
    simpa [v₀, moreauProx_def, Real.coe_toNNReal μ hμ.le] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _) hA.convex_epigraph_h
        hA.lsc_h (Real.toNNReal_pos.2 hμ) (A x - b)
  rw [show smoothedGrad gradF h A b μ x = gradF x + A.adjoint v₀ by
    simp only [smoothedGrad_apply, v₀, one_div, map_smul]]
  exact norm_grad_add_adjoint_le hx (hA.norm_le_of_mem_subdiff_h hv₀)

/-- `lemma:lip:variable:x` (b) (`main.tex:390`, `1344`): Composite subgradient norm bound
`‖∇f(x) + Aᵀv‖ ≤ L_f + L_h ‖A‖` for every `v ∈ ∂h(Ax - b)` whenever `‖∇f(x)‖ ≤ L_f`. -/
theorem lemma_lip_variable_x_b_subdiff
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)} {L_f : ℝ}
    (hx : ‖gradF x‖ ≤ L_f) {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (h z : EReal)) (A x - b)) :
    ‖gradF x + A.adjoint v‖ ≤ compositeLipConst L_f L_h A :=
  norm_grad_add_adjoint_le hx (hA.norm_le_of_mem_subdiff_h hv)

/-- `lemma:lip:variable:x` (b) (`main.tex:390`): Local `compositeLipConst L_f L_h A`-Lipschitz
bounds for both `reducedObj` and `smoothedObj` along any segment where `‖∇f(z)‖ ≤ L_f`. -/
theorem lemma_lip_variable_x_b_lip_on
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) {L_f μ : ℝ} (hμ : 0 < μ)
    {x y : EuclideanSpace ℝ (Fin n)} (hbdd : ∀ z ∈ segment ℝ x y, ‖gradF z‖ ≤ L_f) :
    |reducedObj f h A b x - reducedObj f h A b y| ≤ compositeLipConst L_f L_h A * ‖x - y‖ ∧
      |smoothedObj f h A b x μ - smoothedObj f h A b y μ| ≤
        compositeLipConst L_f L_h A * ‖x - y‖ := by
  constructor
  · have hf_lip : |f x - f y| ≤ L_f * ‖x - y‖ := by
      simpa only [Real.norm_eq_abs] using
        (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ ↦ (hA.hasGrad z).hasFDerivAt.hasFDerivWithinAt)
          (fun z hz ↦ by rw [LinearIsometryEquiv.norm_map]; exact hbdd z hz)
          (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
    have hh_lip : |h (A x - b) - h (A y - b)| ≤ (L_h * ‖A‖) * ‖x - y‖ := by
      have h1 := hA.hLip (A x - b) (A y - b)
      rw [show (A x - b) - (A y - b) = A (x - y) by rw [map_sub]; abel] at h1
      exact h1.trans <|
        (mul_le_mul_of_nonneg_left (A.le_opNorm (x - y)) hA.Lh_nonneg).trans (by rw [mul_assoc])
    have htri := abs_add_le (f x - f y) (h (A x - b) - h (A y - b))
    simp only [reducedObj_apply, compositeLipConst_def]
    rw [show f x + h (A x - b) - (f y + h (A y - b)) =
      (f x - f y) + (h (A x - b) - h (A y - b)) by ring]; linarith
  · simpa only [Real.norm_eq_abs] using
      (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (hA.hasGradientAt_smoothedObj b hμ z).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ by
          rw [LinearIsometryEquiv.norm_map]; exact lemma_lip_variable_x_b_grad hA b hμ (hbdd z hz))
        (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

/-- **Refuted Source Claim**: Global Lipschitzness of `F` and `G(·; μ)` in
`lemma:lip:variable:x` (b) fails whenever `V_s > 0`. On `(n = 2, f(x) = ½‖x‖², h(y) = ‖y‖₁,
A = I)`, neither `smoothedObj` nor `reducedObj` is globally `LipschitzWith` for any `L` and
any `μ > 0`. -/
theorem lemma_lip_variable_x_b_global_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      HasGlobalObjAssumptions f gradF h A (Real.sqrt 2) 1 1 1 ∧
        HasStandingObjAssumptions f gradF h A 1 (Real.sqrt 2) 1 1 1 ∧
        ∀ L μ : ℝ, 0 < μ →
          ¬ LipschitzWith L.toNNReal (fun x ↦ smoothedObj f h A 0 x μ) ∧
            ¬ LipschitzWith L.toNNReal (reducedObj f h A 0) := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - 0‖ ^ 2 / 2
  let g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - 0
  let h₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 * l1Norm y
  let A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  have hGlob : HasGlobalObjAssumptions f₀ g₀ h₀ A₀ (Real.sqrt 2) 1 1 1 := by
    simpa [f₀, g₀, h₀, A₀] using quad_l1_global (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hStand := hGlob.toStanding 1
  refine ⟨f₀, g₀, h₀, A₀, hGlob, hStand, fun L μ hμ ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_n : ‖e0‖ = 1 := by simp [e0]
  have ht_red (t : ℝ) (ht : 0 ≤ t) : reducedObj f₀ h₀ A₀ 0 (t • e0) = t ^ 2 / 2 + t := by
    have hl1 : l1Norm (t • e0) = t := by
      rw [l1Norm_def, Fin.sum_univ_two]; simp [e0, abs_of_nonneg ht]
    simp [reducedObj_apply, f₀, h₀, A₀, norm_smul, Real.norm_of_nonneg ht, he0_n, hl1]
  have h0_val : reducedObj f₀ h₀ A₀ 0 0 = 0 := by simp [f₀, h₀, A₀]
  constructor <;> intro hLip
  · let t : ℝ := max 1 (2 * ((L.toNNReal : ℝ) + μ + 1))
    have ht1 : 1 ≤ t := le_max_left _ _; have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hlow := (lemma_lip_variable_x_a hStand 0 (t • e0) hμ).1
    have hupp := (lemma_lip_variable_x_a hStand 0 0 hμ).2.2
    rw [ht_red t ht_pos.le, show (Real.sqrt 2) ^ 2 = 2 by norm_num] at hlow; rw [h0_val] at hupp
    have hdist := hLip.dist_le_mul (t • e0) 0
    simp only [Real.dist_eq, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he0_n,
      mul_one] at hdist
    nlinarith [(abs_le.1 hdist).2, ht1, hμ,
      le_max_right (1 : ℝ) (2 * ((L.toNNReal : ℝ) + μ + 1)), ht_pos]
  · let t : ℝ := max 1 (2 * ((L.toNNReal : ℝ) + 1))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hdist := hLip.dist_le_mul (t • e0) 0
    rw [Real.dist_eq, h0_val, sub_zero, ht_red t ht_pos.le] at hdist
    simp only [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he0_n, mul_one] at hdist
    nlinarith [(abs_le.1 hdist).2, ht_pos, le_max_right (1 : ℝ) (2 * ((L.toNNReal : ℝ) + 1))]

/-- `lemma:lip:variable:x` (c) sparse version (`main.tex:392`): under `HasStandingObjAssumptions`,
on all `s`-sparse pairs, `smoothedObj` satisfies restricted `V_s`-strong convexity, the stated
restricted `(M_s + A_s ‖A‖ / μ)`-smoothness Bregman bound, and the tighter restricted
`(M_s + A_s² / μ)`-smoothness Bregman bound. -/
theorem lemma_lip_variable_x_c_sparse
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : l0Norm x ≤ s) (hy : l0Norm y ≤ s) :
    (V_s / 2) * ‖x - y‖ ^ 2 ≤ smoothedObj f h A b y μ - smoothedObj f h A b x μ -
        ⟪smoothedGrad gradF h A b μ x, y - x⟫ ∧
      smoothedObj f h A b y μ - smoothedObj f h A b x μ -
          ⟪smoothedGrad gradF h A b μ x, y - x⟫ ≤
        ((M_s + A_s * ‖A‖ / μ) / 2) * ‖x - y‖ ^ 2 ∧
      smoothedObj f h A b y μ - smoothedObj f h A b x μ -
          ⟪smoothedGrad gradF h A b μ x, y - x⟫ ≤
        ((M_s + A_s ^ 2 / μ) / 2) * ‖x - y‖ ^ 2 := by
  let τμ := Real.toNNReal μ; let u := A x - b; let v := A y - b
  have hsand := TauCeti.moreauEnvelope_sub_sandwich (TauCeti.isProper_coe _) hA.convex_epigraph_h
    hA.lsc_h (Real.toNNReal_pos.2 hμ) u (v - u)
  rw [add_sub_cancel u v, Real.coe_toNNReal μ hμ.le] at hsand
  have hvu : v - u = A (y - x) := by simp only [v, u, map_sub]; abel
  have hadj : ⟪smoothedGrad gradF h A b μ x, y - x⟫ = ⟪gradF x, y - x⟫ +
      ⟪μ⁻¹ • (u - TauCeti.proximalMap (fun z ↦ (h z : EReal)) τμ u), v - u⟫ := by
    simp only [smoothedGrad_apply, inner_add_left, one_div, ← map_smul,
      ContinuousLinearMap.adjoint_inner_left, moreauProx_def, τμ, u, hvu]
  have hsplit : smoothedObj f h A b y μ - smoothedObj f h A b x μ -
        ⟪smoothedGrad gradF h A b μ x, y - x⟫ =
      (f y - f x - ⟪gradF x, y - x⟫) + (TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) τμ v -
        TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) τμ u -
        ⟪μ⁻¹ • (u - TauCeti.proximalMap (fun z ↦ (h z : EReal)) τμ u), v - u⟫) := by
    rw [hadj]; simp only [smoothedObj_def, τμ, v, u]; ring
  have hbreg := hA.bregman_bounds x y hx hy
  have hvu' : ‖v - u‖ = ‖A (x - y)‖ := by rw [hvu, ← norm_neg, ← map_neg, neg_sub]
  have h1 : ‖v - u‖ ≤ A_s * ‖x - y‖ := hvu'.trans_le (hA.linOp_sparse_bdd x y hx hy)
  have h2 : ‖v - u‖ ≤ ‖A‖ * ‖x - y‖ := hvu'.trans_le (A.le_opNorm _)
  have hdiv_op : ‖v - u‖ ^ 2 / (2 * μ) ≤ ((A_s * ‖A‖ / μ) / 2) * ‖x - y‖ ^ 2 := by
    rw [show ((A_s * ‖A‖ / μ) / 2) * ‖x - y‖ ^ 2 = ((A_s * ‖A‖) * ‖x - y‖ ^ 2) / (2 * μ) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hA.As_pos.le (norm_nonneg _))]
  have hdiv_sq : ‖v - u‖ ^ 2 / (2 * μ) ≤ ((A_s ^ 2 / μ) / 2) * ‖x - y‖ ^ 2 := by
    rw [show ((A_s ^ 2 / μ) / 2) * ‖x - y‖ ^ 2 = (A_s ^ 2 * ‖x - y‖ ^ 2) / (2 * μ) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hvu']; exact hA.linOp_sparse_sq_bdd hx hy
  exact ⟨by linarith [hsand.1, hsand.2.1], by linarith [hsand.2.2], by linarith [hsand.2.2]⟩

/-- `lemma:lip:variable:x` (c) global version (`main.tex:392`, `1375`): under
`HasGlobalObjAssumptions`, `smoothedObj` is globally `V_s`-strongly convex and has globally
`(M_s + A_s ‖A‖ / μ)`-Lipschitz gradient. -/
theorem lemma_lip_variable_x_c_global
    (hG : HasGlobalObjAssumptions f gradF h A L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ) :
    StrongConvexOn Set.univ V_s (fun x ↦ smoothedObj f h A b x μ) ∧
      TauCeti.HasLipschitzGrad (M_s + A_s * ‖A‖ / μ) (fun x ↦ smoothedObj f h A b x μ)
        (smoothedGrad gradF h A b μ) := by
  have hStand := hG.toStanding 0; let τμ := Real.toNNReal μ
  have hτμ : 0 < τμ := Real.toNNReal_pos.2 hμ
  have henv :=
    TauCeti.convexOn_moreauEnvelope
      (TauCeti.isProper_coe _) hStand.convex_epigraph_h hStand.lsc_h hτμ
  constructor
  · refine ⟨convex_univ, fun x _ y _ a bc ha hb hab ↦ ?_⟩
    have hf_sc := hG.fStrongConvex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have he := henv.2 (Set.mem_univ (A x - b)) (Set.mem_univ (A y - b)) ha hb hab
    rw [show a • (A x - b) + bc • (A y - b) = A (a • x + bc • y) - b by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab,
        one_smul]] at he
    simp only [smoothedObj_def, smul_eq_mul, τμ] at hf_sc he ⊢; linarith
  · refine ⟨add_nonneg hG.fSmooth.nonneg
        (div_nonneg (mul_nonneg hG.As_pos.le (norm_nonneg A)) hμ.le),
      fun x ↦ ((hStand.hasGradientAt_smoothedObj b hμ x).hasFDerivAt).congr_fderiv
        (by ext w; simp [InnerProductSpace.toDual_apply_apply]), fun x y ↦ ?_⟩
    let u := A x - b; let v := A y - b
    let pu := TauCeti.proximalMap (fun z ↦ (h z : EReal)) τμ u
    let pv := TauCeti.proximalMap (fun z ↦ (h z : EReal)) τμ v
    have hcs : ‖(u - pu) - (v - pv)‖ ≤ ‖u - v‖ := by
      have hin := (TauCeti.norm_sub_proximalMap_sub_sq_le_inner (TauCeti.isProper_coe _)
        hStand.convex_epigraph_h hStand.lsc_h hτμ u v).trans (real_inner_le_norm _ _)
      dsimp only [pu, pv] at *; rw [sq] at hin
      by_cases h0 : ‖(u - pu) - (v - pv)‖ = 0
      · rw [h0]; exact norm_nonneg _
      · exact le_of_mul_le_mul_left hin (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have h1 : ‖A.adjoint ((u - pu) - (v - pv))‖ ≤ (A_s * ‖A‖) * ‖x - y‖ := by
      have hA_xy : ‖u - v‖ ≤ A_s * ‖x - y‖ := by
        rw [show u - v = A (x - y) by simp only [u, v, map_sub]; abel]; exact hG.linOp_bdd (x - y)
      exact (A.adjoint.le_opNorm _).trans <| by
        rw [LinearIsometryEquiv.norm_map]
        exact (mul_le_mul_of_nonneg_left (hcs.trans hA_xy) (norm_nonneg A)).trans_eq (by ring)
    rw [show smoothedGrad gradF h A b μ x - smoothedGrad gradF h A b μ y =
      (gradF x - gradF y) + (1 / μ) • A.adjoint ((u - pu) - (v - pv)) by
        simp only [smoothedGrad_apply, moreauProx_def, τμ, u, v, pu, pv, map_sub, smul_sub]; abel]
    calc ‖(gradF x - gradF y) + (1 / μ) • A.adjoint ((u - pu) - (v - pv))‖
        ≤ ‖gradF x - gradF y‖ + (1 / μ) * ‖A.adjoint ((u - pu) - (v - pv))‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (by positivity)])
      _ ≤ M_s * ‖x - y‖ + (1 / μ) * ((A_s * ‖A‖) * ‖x - y‖) :=
          add_le_add (hG.fSmooth.lipschitz x y) (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = (M_s + A_s * ‖A‖ / μ) * ‖x - y‖ := by ring

/-- As `μ → 0⁺`, `smoothedObj f h A b x μ → reducedObj f h A b x` (`main.tex:361`). -/
theorem smoothedObj_tendsto_reducedObj
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun μ ↦ smoothedObj f h A b x μ) (𝓝[>] 0) (𝓝 (reducedObj f h A b x)) := by
  have hlim : Tendsto (fun μ : ℝ ↦ (μ / 2) * L_h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (by fun_prop : ContinuousAt (fun μ : ℝ ↦ (μ / 2) * L_h ^ 2) 0).tendsto.mono_left
      nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have h2 := lemma_lip_variable_x_a hA b x hμ
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h2.1], by linarith [h2.2.2]⟩

end SmoothAnalysisSection

section OptimalityHierarchy

variable {m n : ℕ}

/-- `Definition 3.3` (`main.tex:408-412`): Basic stationary point of `reducedObj`. -/
@[expose] def IsBasicStationary (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  l0Norm x ≤ s ∧ ∀ z : EuclideanSpace ℝ (Fin n), l0Norm z ≤ s → (∀ i, x i = 0 → z i = 0) →
    reducedObj f h A b x ≤ reducedObj f h A b z

/-- `Definition 3.4` (`def:point:L`, `main.tex:421-433`): Fixed-`μ > 0` Lipschitz stationary
point `(xDot, yDot)`. -/
@[expose] def IsLipschitzStationary (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (s : ℕ) (A_s M_s θ μ : ℝ) (xDot : EuclideanSpace ℝ (Fin n))
    (yDot : EuclideanSpace ℝ (Fin m)) : Prop :=
  l0Norm xDot ≤ s ∧ yDot = moreauProx h μ (A xDot - b) ∧
    ∀ z : EuclideanSpace ℝ (Fin n), l0Norm z ≤ s →
      ihtMajorizer f gradF A b A_s M_s θ μ xDot yDot xDot ≤
        ihtMajorizer f gradF A b A_s M_s θ μ xDot yDot z

/-- `Definition 3.5` (`def:point:K`, `main.tex:436-444`): Fixed-`μ > 0` block-`k` stationary
point `(xDdot, yDdot)`. -/
@[expose] def IsBlockKStationary (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : ℕ) (θ₁ θ₂ μ : ℝ) (k : ℕ) (xDdot : EuclideanSpace ℝ (Fin n))
    (yDdot : EuclideanSpace ℝ (Fin m)) : Prop :=
  l0Norm xDdot ≤ s ∧ yDdot = moreauProx h μ (A xDdot - b) ∧
    ∀ (B : Block n k) (z : EuclideanSpace ℝ (Fin n)), (∀ i, i ∉ B.1 → z i = xDdot i) →
      l0Norm z ≤ s → bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ xDdot yDdot xDdot ≤
        bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ xDdot yDdot z

section StationaryLemmas

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
  {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {s : ℕ}

/-- Characterization of `IsBasicStationary`. -/
theorem isBasicStationary_iff {x : EuclideanSpace ℝ (Fin n)} :
    IsBasicStationary f h A b s x ↔ l0Norm x ≤ s ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      l0Norm z ≤ s → (∀ i, x i = 0 → z i = 0) →
        reducedObj f h A b x ≤ reducedObj f h A b z := Iff.rfl

/-- Characterization of `IsLipschitzStationary`. -/
theorem isLipschitzStationary_iff {A_s M_s θ μ : ℝ} {xDot : EuclideanSpace ℝ (Fin n)}
    {yDot : EuclideanSpace ℝ (Fin m)} :
    IsLipschitzStationary f gradF h A b s A_s M_s θ μ xDot yDot ↔
      l0Norm xDot ≤ s ∧ yDot = moreauProx h μ (A xDot - b) ∧
        ∀ z : EuclideanSpace ℝ (Fin n), l0Norm z ≤ s →
          ihtMajorizer f gradF A b A_s M_s θ μ xDot yDot xDot ≤
            ihtMajorizer f gradF A b A_s M_s θ μ xDot yDot z := Iff.rfl

/-- Quadratic-form characterization of `IsLipschitzStationary`. -/
theorem isLipschitzStationary_iff_quad {A_s M_s θ μ : ℝ} {xDot : EuclideanSpace ℝ (Fin n)}
    {yDot : EuclideanSpace ℝ (Fin m)} :
    IsLipschitzStationary f gradF h A b s A_s M_s θ μ xDot yDot ↔
      l0Norm xDot ≤ s ∧ yDot = moreauProx h μ (A xDot - b) ∧
        ∀ z : EuclideanSpace ℝ (Fin n), l0Norm z ≤ s →
          0 ≤ (ihtStepSize A_s M_s θ μ / 2) * ‖z - xDot‖ ^ 2 +
            ⟪z - xDot, penalizedSmoothGrad gradF A b yDot μ xDot⟫ := by
  rw [isLipschitzStationary_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  simp only [ihtMajorizer_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    inner_zero_left]
  constructor <;> intro hle <;> linarith

/-- Characterization of `IsBlockKStationary`. -/
theorem isBlockKStationary_iff {θ₁ θ₂ μ : ℝ} {k : ℕ} {xDdot : EuclideanSpace ℝ (Fin n)}
    {yDdot : EuclideanSpace ℝ (Fin m)} :
    IsBlockKStationary f gradF h A b Mtilde s θ₁ θ₂ μ k xDdot yDdot ↔
      l0Norm xDdot ≤ s ∧ yDdot = moreauProx h μ (A xDdot - b) ∧
        ∀ (B : Block n k) (z : EuclideanSpace ℝ (Fin n)), (∀ i, i ∉ B.1 → z i = xDdot i) →
          l0Norm z ≤ s → bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ xDdot yDdot xDdot ≤
            bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ xDdot yDdot z := Iff.rfl

/-- Quadratic-form characterization of `IsBlockKStationary`. -/
theorem isBlockKStationary_iff_quad {θ₁ θ₂ μ : ℝ} {k : ℕ} {xDdot : EuclideanSpace ℝ (Fin n)}
    {yDdot : EuclideanSpace ℝ (Fin m)} :
    IsBlockKStationary f gradF h A b Mtilde s θ₁ θ₂ μ k xDdot yDdot ↔
      l0Norm xDdot ≤ s ∧ yDdot = moreauProx h μ (A xDdot - b) ∧
        ∀ (B : Block n k) (z : EuclideanSpace ℝ (Fin n)), (∀ i, i ∉ B.1 → z i = xDdot i) →
          l0Norm z ≤ s → 0 ≤ (1 / 2) * ⟪z - xDdot, bcdHessian A Mtilde θ₁ θ₂ μ (z - xDdot)⟫ +
            ⟪z - xDdot, penalizedSmoothGrad gradF A b yDdot μ xDdot⟫ := by
  rw [isBlockKStationary_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₄_congr fun B z _ _ ↦ ?_
  simp only [bcdMajorizer_def, sub_self, map_zero, inner_zero_left, mul_zero, add_zero]
  constructor <;> intro hle <;> linarith

/-- Valid inclusion of `proposition:hierarchy` (`main.tex:453`): for `k₁ ≤ k₂ ≤ n`,
block-`k₂` stationarity implies block-`k₁` stationarity. -/
theorem IsBlockKStationary.mono {θ₁ θ₂ μ : ℝ} {k₁ k₂ : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n)
    (hstat : IsBlockKStationary f gradF h A b Mtilde s θ₁ θ₂ μ k₂ x y) :
    IsBlockKStationary f gradF h A b Mtilde s θ₁ θ₂ μ k₁ x y := by
  refine ⟨hstat.1, hstat.2.1, fun B z hz_out hz_sp ↦ ?_⟩
  have hcard : k₂ - k₁ ≤ (Finset.univ \ B.1).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, B.2]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard
  let B' : Block n k₂ := ⟨B.1 ∪ T, by
    rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hT_sub), B.2, hT_card]
    omega⟩
  exact hstat.2.2 B' z (fun i hi ↦ hz_out i fun hiB ↦ hi (Finset.mem_union_left T hiB)) hz_sp

end StationaryLemmas

/-- **Refuted Source Claim**: `proposition:hierarchy` (`main.tex:450-457`) fails even under
`HasGlobalObjAssumptions`, `HasStandingObjAssumptions`, and `HasQuadMajorizer`. On
`(n = 3, m = 3, s = 3, k = 2)` with `f(x) = ½‖x - 2·1‖²`, `h(y) = 2‖y‖₁`, `A = I`, `b = 1`,
`Mtilde = I`, for every `μ ∈ (0, 1)` and `θ = θ₁ = θ₂ = 1`: (1) `xBar = 1` is an
`IsGlobalSparseMin` failing `IsBlockKStationary` (`k = 3`) and `IsLipschitzStationary`;
(2) `xDot = (1 + μ / (1 + μ)) • 1, yDot = 0` satisfies `IsBlockKStationary` (`k = 3, 2`) and
`IsLipschitzStationary`, yet fails `IsGlobalSparseMin` and `IsBasicStationary`. -/
theorem proposition_hierarchy_refuted :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3))
      (Mtilde : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (xBar : EuclideanSpace ℝ (Fin 3)),
      HasGlobalObjAssumptions f gradF h A (2 * Real.sqrt 3) 1 1 1 ∧
        HasStandingObjAssumptions f gradF h A 3 (2 * Real.sqrt 3) 1 1 1 ∧
        HasQuadMajorizer f gradF Mtilde 3 1 1 ∧ IsGlobalSparseMin f h A b 3 xBar ∧
        ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
          ¬ IsBlockKStationary f gradF h A b Mtilde 3 1 1 μ 3 xBar
              (moreauProx h μ (A xBar - b)) ∧
          ¬ IsLipschitzStationary f gradF h A b 3 1 1 1 μ xBar
              (moreauProx h μ (A xBar - b)) ∧
          ∃ (xDot yDot : EuclideanSpace ℝ (Fin 3)),
            IsBlockKStationary f gradF h A b Mtilde 3 1 1 μ 3 xDot yDot ∧
            IsBlockKStationary f gradF h A b Mtilde 3 1 1 μ 2 xDot yDot ∧
            IsLipschitzStationary f gradF h A b 3 1 1 1 μ xDot yDot ∧
            ¬ IsGlobalSparseMin f h A b 3 xDot ∧ ¬ IsBasicStationary f h A b 3 xDot := by
  let v1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
  let c2 : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • v1
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x - c2‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ x - c2
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 2 * l1Norm y
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.id ℝ _
  let Mtilde : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.id ℝ _
  have hv1_c (i : Fin 3) : v1 i = 1 := rfl
  have hc2_c (i : Fin 3) : c2 i = 2 := by simp [c2, hv1_c i]
  have hv1_sq : ‖v1‖ ^ 2 = 3 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp only [hv1_c]; norm_num
  have hGlob : HasGlobalObjAssumptions f gradF h A (2 * Real.sqrt 3) 1 1 1 := by
    simpa using quad_l1_global c2 (by norm_num : (0 : ℝ) ≤ 2)
  have hStand := hGlob.toStanding 3
  have hQuad : HasQuadMajorizer f gradF Mtilde 3 1 1 := by
    simpa [Mtilde] using hStand.toQuadMajorizer_smul_id
  have hred_sum (x : EuclideanSpace ℝ (Fin 3)) :
      reducedObj f h A v1 x = ∑ i : Fin 3, ((x i - 2) ^ 2 / 2 + 2 * |x i - 1|) := by
    simp only [reducedObj_apply, f, h, A, ContinuousLinearMap.id_apply,
      EuclideanSpace.real_norm_sq_eq, l1Norm_def, PiLp.sub_apply, hc2_c, hv1_c, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_div]
  have hv1_val : reducedObj f h A v1 v1 = 3 / 2 := by
    rw [hred_sum, Fin.sum_univ_three]; simp only [hv1_c]; norm_num
  have hv1_sp : l0Norm v1 ≤ 3 := (l0Norm_le_card v1).trans (by simp)
  have hv1_min : IsGlobalSparseMin f h A v1 3 v1 := by
    refine ⟨hv1_sp, fun z _ ↦ ?_⟩; rw [hv1_val, hred_sum, Fin.sum_univ_three]
    have hc (i : Fin 3) : 1 / 2 ≤ (z i - 2) ^ 2 / 2 + 2 * |z i - 1| := by
      linarith [show 0 ≤ (z i - 1) ^ 2 / 2 by positivity, le_abs_self (z i - 1),
        abs_nonneg (z i - 1),
        show (z i - 2) ^ 2 / 2 = (z i - 1) ^ 2 / 2 - (z i - 1) + 1 / 2 by ring]
    linarith [hc 0, hc 1, hc 2]
  refine ⟨f, gradF, h, A, v1, Mtilde, v1, hGlob, hStand, hQuad, hv1_min, fun μ hμ ↦ ?_⟩
  have hμ0 : 0 < μ := hμ.1; have h1μ : 0 < 1 + μ := by linarith
  have hprox_v1 : moreauProx h μ (A v1 - v1) = 0 := by
    rw [show A v1 - v1 = 0 by ext i; simp [A], moreauProx_def]
    refine (TauCeti.proximalMap_eq_self_iff_forall_le
      (TauCeti.isProper_coe _) hStand.convex_epigraph_h
      hStand.lsc_h (Real.toNNReal_pos.2 hμ0) 0).2 fun z ↦ ?_
    rw [EReal.coe_le_coe_iff]; simp only [h, l1Norm_zero, mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hgrad_v1 : penalizedSmoothGrad gradF A v1 0 μ v1 = -v1 := by
    simp only [penalizedSmoothGrad_apply, show A v1 - v1 = 0 by ext i; simp [A], sub_zero,
      map_zero, smul_zero, add_zero, gradF]
    ext i; simp [hv1_c i, hc2_c i]; norm_num
  let t : ℝ := μ / (2 * (1 + μ)); have ht0 : 0 < t := div_pos hμ0 (by positivity)
  let z1 : EuclideanSpace ℝ (Fin 3) := v1 + t • v1
  have hz1_sp : l0Norm z1 ≤ 3 := (l0Norm_le_card z1).trans (by simp)
  have hz1_diff : z1 - v1 = t • v1 := by simp [z1]
  have hblk_fail : ¬ IsBlockKStationary f gradF h A v1 Mtilde 3 1 1 μ 3 v1
      (moreauProx h μ (A v1 - v1)) := fun hblk ↦ by
    have hq := (isBlockKStationary_iff_quad.1 hblk).2.2 ⟨Finset.univ, Finset.card_fin 3⟩ z1
      (fun _ hi ↦ (hi (Finset.mem_univ _)).elim) hz1_sp
    rw [hprox_v1, hgrad_v1, hz1_diff, inner_bcdHessian_self] at hq
    simp only [A, Mtilde, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow, hv1_sq, inner_neg_right, real_inner_smul_left] at hq
    linarith [show (1 / 2 : ℝ) * ((1 / μ) * (t ^ 2 * 3 + 1 * (t ^ 2 * 3)) + t ^ 2 * 3 +
      1 * (t ^ 2 * 3)) + -(t * 3) = -(3 / 2) * t by
        dsimp only [t]; field_simp [hμ0.ne', h1μ.ne']; ring]
  have hlip_fail : ¬ IsLipschitzStationary f gradF h A v1 3 1 1 1 μ v1
      (moreauProx h μ (A v1 - v1)) := fun hlip ↦ by
    have hq := (isLipschitzStationary_iff_quad.1 hlip).2.2 z1 hz1_sp
    rw [hprox_v1, hgrad_v1, hz1_diff, ihtStepSize_apply, norm_smul, Real.norm_of_nonneg ht0.le,
      mul_pow, hv1_sq, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hv1_sq]
      at hq
    have hid : ((1 ^ 2 / μ + 1 + 1) / 2) * (t ^ 2 * 3) + -(t * 3) =
        -(3 * t) * (3 + 2 * μ) / (4 * (1 + μ)) := by
      dsimp only [t]; field_simp [hμ0.ne', h1μ.ne']; ring
    linarith [show -(3 * t) * (3 + 2 * μ) / (4 * (1 + μ)) < 0 by
      rw [div_neg_iff]; right; exact ⟨by nlinarith, by positivity⟩]
  let r : ℝ := μ / (1 + μ); have hr0 : 0 < r := div_pos hμ0 h1μ
  let xDot : EuclideanSpace ℝ (Fin 3) := (1 + r) • v1; let yDot : EuclideanSpace ℝ (Fin 3) := 0
  have hxDot_sp : l0Norm xDot ≤ 3 := (l0Norm_le_card xDot).trans (by simp)
  have hyDot_eq : yDot = moreauProx h μ (A xDot - v1) := by
    rw [moreauProx_def,
      TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
        hStand.convex_epigraph_h hStand.lsc_h (Real.toNNReal_pos.2 hμ0),
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe _)
        hStand.convex_epigraph_h (Real.toNNReal_pos.2 hμ0), TauCeti.mem_subdifferential_coe_iff]
    intro z
    have hinv : (Real.toNNReal μ : ℝ)⁻¹ • ((A xDot - v1) - yDot) = (1 / (1 + μ)) • v1 := by
      rw [show A xDot - v1 = r • v1 by ext i; simp [A, xDot, hv1_c i], sub_zero,
        Real.coe_toNNReal μ hμ0.le]
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, hv1_c i, mul_one, r]
      field_simp [hμ0.ne', h1μ.ne']
    rw [hinv, innerₗ_apply_apply, sub_zero, real_inner_smul_right, PiLp.inner_apply]
    simp only [h, yDot, l1Norm_zero, mul_zero, zero_add, hv1_c, RCLike.inner_apply, conj_trivial,
      one_mul]
    rw [l1Norm_def]
    have hsum : ∑ i : Fin 3, z i ≤ ∑ i : Fin 3, |z i| :=
      Finset.sum_le_sum fun i _ ↦ le_abs_self (z i)
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one h1μ.le)).trans
      (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ h1μ]; linarith)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hgrad_xDot : penalizedSmoothGrad gradF A v1 yDot μ xDot = 0 := by
    ext i; simp only [penalizedSmoothGrad_apply, gradF, A, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_id, xDot, yDot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, hv1_c i, hc2_c i, sub_zero, mul_one, r]
    field_simp [hμ0.ne', h1μ.ne']; ring
  have hblk3 : IsBlockKStationary f gradF h A v1 Mtilde 3 1 1 μ 3 xDot yDot := by
    rw [isBlockKStationary_iff_quad]; refine ⟨hxDot_sp, hyDot_eq, fun _ z _ _ ↦ ?_⟩
    rw [hgrad_xDot, inner_zero_right, add_zero, inner_bcdHessian_self]
    simp only [A, Mtilde, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity
  have hlip_xDot : IsLipschitzStationary f gradF h A v1 3 1 1 1 μ xDot yDot := by
    rw [isLipschitzStationary_iff_quad]; refine ⟨hxDot_sp, hyDot_eq, fun z _ ↦ ?_⟩
    rw [hgrad_xDot, inner_zero_right, add_zero, ihtStepSize_apply]; positivity
  have hred_gt : reducedObj f h A v1 v1 < reducedObj f h A v1 xDot := by
    rw [hv1_val, hred_sum, Fin.sum_univ_three]
    have hc (i : Fin 3) : 1 / 2 < (xDot i - 2) ^ 2 / 2 + 2 * |xDot i - 1| := by
      rw [show xDot i = 1 + r by simp [xDot, hv1_c i], show 1 + r - 1 = r by ring, abs_of_pos hr0]
      nlinarith [sq_pos_of_pos hr0]
    linarith [hc 0, hc 1, hc 2]
  exact ⟨hblk_fail, hlip_fail, xDot, yDot, hblk3, hblk3.mono (by omega) le_rfl, hlip_xDot,
    fun hm ↦ not_lt_of_ge (hm.2 v1 hv1_sp) hred_gt, fun hb ↦ not_lt_of_ge (hb.2 v1 hv1_sp
      fun i hi ↦ by linarith [show xDot i = 1 + r by simp [xDot, hv1_c i]]) hred_gt⟩

end OptimalityHierarchy

end Papers.arxiv_2104_13782
