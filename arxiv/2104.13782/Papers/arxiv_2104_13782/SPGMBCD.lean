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
public import Papers.arxiv_2104_13782.SmoothAnalysis
public import Papers.arxiv_2104_13782.TrajectoryBounds
public import Papers.arxiv_2104_13782.BlockExpectations
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Positive Convergence Analysis for SPGM-BCD (`arxiv-2104.13782` v5)

Formalizes the positive results of Section 4.2 (`sect:spgm:bcd`, `main.tex:987-1095`) of Ganzhao
Yuan (`arXiv:2104.13782v5`) under standard Lean axioms:

* Approximate block-`k` stationarity (`main.tex:1004-1009`): `bcdSubprobArgmin`, `bcdProxYArgmin`,
  `bcdStationarityResidual`, and `IsApproxBlockKStationary`.
* `Theorem 4.10` (`theorem:convergence:bcd`, `main.tex:1018-1039`): expected one-step decrease,
  telescoped energy bounds for constant and diminishing penalty schedules, and `O(ε⁻¹)` expected
  iteration complexity to an `ε`-approximate block-`k` stationary point.
* `Lemma 4.12` (`lemma:bcd:bound`, `main.tex:1068-1092`) parts (a) and (c): pointwise and expected
  step-length bounds, exact pointwise block-Hessian optimality identity `bcdStep_inner_hessian_eq`,
  and a repaired proof of part (c) bypassing the refuted part (b).
* Non-degenerate joint-hypothesis witness `spgm_bcd_joint_witness`.
-/

public section
noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_13782

section ApproxBlockKStationarity

variable {m n : ℕ}

/-- Argmin set of the block-`B` sparse BCD majorizer subproblem (`main.tex:1005`). -/
@[expose] def bcdSubprobArgmin (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : ℕ) (θ₁ θ₂ μ : ℝ) (B : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | (∀ i, i ∉ B → z i = x i) ∧ l0Norm z ≤ s ∧
    ∀ w : EuclideanSpace ℝ (Fin n), (∀ i, i ∉ B → w i = x i) → l0Norm w ≤ s →
      bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y z ≤
        bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y w}

/-- Argmin set of the proximal `y`-subproblem (`main.tex:1005`). -/
@[expose] def bcdProxYArgmin (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y' | ∀ z : EuclideanSpace ℝ (Fin m),
    h y' + (1 / (2 * μ)) * ‖A x - b - y'‖ ^ 2 ≤ h z + (1 / (2 * μ)) * ‖A x - b - z‖ ^ 2}

/-- Expected squared block-`k` stationarity residual (`main.tex:1005`). -/
@[expose] def bcdStationarityResidual (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (θ₁ θ₂ μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Metric.infDist y (bcdProxYArgmin h A b μ x) ^ 2 +
    ∫ B, Metric.infDist x (bcdSubprobArgmin f gradF A b Mtilde s θ₁ θ₂ μ B.1 x y) ^ 2
      ∂uniformBlockMeasure n k

/-- `ε`-approximate block-`k` stationary point (`main.tex:1004-1009`). -/
@[expose] def IsApproxBlockKStationary (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (θ₁ θ₂ μ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Prop :=
  l0Norm x ≤ s ∧ bcdStationarityResidual f gradF h A b Mtilde s k θ₁ θ₂ μ x y ≤ ε

section ApproxAPI

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
  {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {s k : ℕ}
  {L_h V_s M_s A_s θ₁ θ₂ μ ε : ℝ}

/-- Membership characterization for `bcdSubprobArgmin`. -/
theorem mem_bcdSubprobArgmin_iff {B : Finset (Fin n)} {x z : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} :
    z ∈ bcdSubprobArgmin f gradF A b Mtilde s θ₁ θ₂ μ B x y ↔
      (∀ i, i ∉ B → z i = x i) ∧ l0Norm z ≤ s ∧
        ∀ w : EuclideanSpace ℝ (Fin n), (∀ i, i ∉ B → w i = x i) → l0Norm w ≤ s →
          bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y z ≤
            bcdMajorizer f gradF A b Mtilde θ₁ θ₂ μ x y w := Iff.rfl

/-- Membership characterization for `bcdProxYArgmin`. -/
theorem mem_bcdProxYArgmin_iff {x : EuclideanSpace ℝ (Fin n)} {y' : EuclideanSpace ℝ (Fin m)} :
    y' ∈ bcdProxYArgmin h A b μ x ↔
      ∀ z : EuclideanSpace ℝ (Fin m),
        h y' + (1 / (2 * μ)) * ‖A x - b - y'‖ ^ 2 ≤
          h z + (1 / (2 * μ)) * ‖A x - b - z‖ ^ 2 := Iff.rfl

/-- Definitional unfolding of `bcdStationarityResidual`. -/
theorem bcdStationarityResidual_def (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    bcdStationarityResidual f gradF h A b Mtilde s k θ₁ θ₂ μ x y =
      Metric.infDist y (bcdProxYArgmin h A b μ x) ^ 2 +
        ∫ B, Metric.infDist x (bcdSubprobArgmin f gradF A b Mtilde s θ₁ θ₂ μ B.1 x y) ^ 2
          ∂uniformBlockMeasure n k := rfl

/-- Characterization of `IsApproxBlockKStationary`. -/
theorem isApproxBlockKStationary_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} :
    IsApproxBlockKStationary f gradF h A b Mtilde s k θ₁ θ₂ μ ε x y ↔
      l0Norm x ≤ s ∧ bcdStationarityResidual f gradF h A b Mtilde s k θ₁ θ₂ μ x y ≤ ε := Iff.rfl

/-- Under `HasStandingObjAssumptions` and `0 < μ`, `moreauProx h μ (A x - b)` lies in
`bcdProxYArgmin h A b μ x`. -/
theorem moreauProx_mem_bcdProxYArgmin
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    moreauProx h μ (A x - b) ∈ bcdProxYArgmin h A b μ x := by
  intro z; let τμ := Real.toNNReal μ
  have hτμ : 0 < τμ := Real.toNNReal_pos.2 hμ
  have hcoe : (τμ : ℝ) = μ := Real.coe_toNNReal μ hμ.le
  have heq := TauCeti.moreauEnvelope_eq_toReal_add_div (TauCeti.isProper_coe _) hA.convex_epigraph_h
    hA.lsc_h hτμ (A x - b)
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div (TauCeti.isProper_coe _) hA.convex_epigraph_h
    hA.lsc_h hτμ (A x - b) (z := z) (EReal.coe_ne_top _)
  simp only [EReal.toReal_coe] at heq hle; rw [moreauProx_def]
  have h1 : h (TauCeti.proximalMap (fun y ↦ (h y : EReal)) τμ (A x - b)) +
      (1 / (2 * μ)) * ‖A x - b - TauCeti.proximalMap (fun y ↦ (h y : EReal)) τμ (A x - b)‖ ^ 2 =
      TauCeti.moreauEnvelope (fun y ↦ (h y : EReal)) τμ (A x - b) := by rw [heq, hcoe]; ring
  have h2 : h z + (1 / (2 * μ)) * ‖A x - b - z‖ ^ 2 =
      h z + ‖A x - b - z‖ ^ 2 / (2 * (τμ : ℝ)) := by rw [hcoe]; ring
  linarith

end ApproxAPI

end ApproxBlockKStationarity

section Theorem47

variable {m n s k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
  {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {L_h V_s M_s A_s θ₁ θ₂ : ℝ} {μ : ℕ → ℝ}
  {x : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin n)}
  {y : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin m)}

private lemma integral_finset_sum_traj {ι : Type*} (S : Finset ι)
    (F : ι → (Fin T → Block n k) → ℝ) :
    ∫ ω, (∑ i ∈ S, F i ω) ∂uniformTrajMeasure T n k =
      ∑ i ∈ S, ∫ ω, F i ω ∂uniformTrajMeasure T n k := by
  simp only [uniformTrajMeasure_integral_eq, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma bcdProcess_to_proxYSeq
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y) (ω : Fin T → Block n k) :
    IsProxYSeq h A b μ (fun t ↦ x t ω)
      (fun t ↦ if t ≤ T + 1 then y t ω else moreauProx h (μ (t - 1)) (A (x t ω) - b)) where
  mu_pos := hp.mu_pos
  mu_antitone := hp.mu_antitone
  y_eq t ht := by
    split_ifs with hle
    · exact hp.y_eq ht hle ω
    · rfl

private lemma prox_y_decrease (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (b : EuclideanSpace ℝ (Fin m)) {μv : ℝ} (hμ : 0 < μv)
    (xNext : EuclideanSpace ℝ (Fin n)) (y0 : EuclideanSpace ℝ (Fin m)) :
    (1 / (2 * μv)) * ‖moreauProx h μv (A xNext - b) - y0‖ ^ 2 ≤
      penalizedObjReal f h A b xNext y0 μv -
        penalizedObjReal f h A b xNext (moreauProx h μv (A xNext - b)) μv := by
  let c := A xNext - b; let yNext := moreauProx h μv c
  have hg : μv⁻¹ • (c - yNext) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (h z : EReal)) yNext := by
    simpa [yNext, moreauProx_def, Real.coe_toNNReal μv hμ.le] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _) hA.convex_epigraph_h
        hA.lsc_h (Real.toNNReal_pos.2 hμ) c
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ _) h).1 hg y0
  rw [innerₗ_apply_apply, real_inner_smul_right] at hsub
  have hsq : ‖c - y0‖ ^ 2 - ‖c - yNext‖ ^ 2 = -2 * ⟪y0 - yNext, c - yNext⟫ + ‖yNext - y0‖ ^ 2 := by
    rw [show c - y0 = (c - yNext) - (y0 - yNext) by abel, norm_sub_sq_real,
      real_inner_comm (c - yNext) (y0 - yNext), norm_sub_rev y0 yNext]; ring
  simp only [penalizedObjReal_apply, penalizedSmoothTerm_apply]
  change (1 / (2 * μv)) * ‖yNext - y0‖ ^ 2 ≤ f xNext + (1 / (2 * μv)) * ‖c - y0‖ ^ 2 + h y0 -
    (f xNext + (1 / (2 * μv)) * ‖c - yNext‖ ^ 2 + h yNext)
  linarith [show (1 / (2 * μv)) * (‖c - y0‖ ^ 2 - ‖c - yNext‖ ^ 2) =
    -(μv⁻¹ * ⟪y0 - yNext, c - yNext⟫) + (1 / (2 * μv)) * ‖yNext - y0‖ ^ 2 by
      rw [hsq]; field_simp [hμ.ne']]

private lemma bcd_step_decrease_pointwise
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    (hθ₁ : 0 < θ₁) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) (ω : Fin T → Block n k) :
    ((θ₁ / μ 1 + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 +
        (1 / (2 * μ 1)) * ‖y (t + 1) ω - y t ω‖ ^ 2 ≤
      psiTerm L_h μ t + penalizedObjReal f h A b (x t ω) (y t ω) (μ (t - 1)) -
        penalizedObjReal f h A b (x (t + 1) ω) (y (t + 1) ω) (μ t) := by
  have hstep := hp.step t ht1 htT ω; have hx_sp := hp.x_sparse ht1 (by omega) ω
  have hμt : 0 < μ t := hp.mu_pos t; have hμ1 : 0 < μ 1 := hp.mu_pos 1
  have hμ_le1 : μ t ≤ μ 1 := antitone_nat_of_succ_le hp.mu_antitone ht1
  have hmaj_le :=
    penalizedSmoothTerm_le_bcdMajorizer hQuad A b (y t ω) θ₁ θ₂ (μ t) hx_sp hstep.2.1
  have hmin_x := ((isSPGMBCDStep_iff_bcdMajorizer (f := f)).1 hstep).2.2.1
    (x t ω) (fun _ _ ↦ rfl) hx_sp
  have hmaj_self : bcdMajorizer f gradF A b Mtilde θ₁ θ₂ (μ t) (x t ω) (y t ω) (x t ω) =
      penalizedSmoothTerm f A b (y t ω) (μ t) (x t ω) := by simp [bcdMajorizer_def]
  have hx_dec : ((θ₁ / μ t + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 ≤
      penalizedObjReal f h A b (x t ω) (y t ω) (μ t) -
        penalizedObjReal f h A b (x (t + 1) ω) (y t ω) (μ t) := by
    simp only [penalizedObjReal_apply]; linarith
  have hy_dec : (1 / (2 * μ t)) * ‖y (t + 1) ω - y t ω‖ ^ 2 ≤
      penalizedObjReal f h A b (x (t + 1) ω) (y t ω) (μ t) -
        penalizedObjReal f h A b (x (t + 1) ω) (y (t + 1) ω) (μ t) := by
    rw [hstep.2.2.2]; exact prox_y_decrease hA b hμt (x (t + 1) ω) (y t ω)
  have hμ_inc : penalizedObjReal f h A b (x t ω) (y t ω) (μ t) -
      penalizedObjReal f h A b (x t ω) (y t ω) (μ (t - 1)) ≤ psiTerm L_h μ t := by
    simpa [show t ≤ T + 1 by omega] using lemma_first_bound_e hA (bcdProcess_to_proxYSeq hp ω) t ht1
  have hθ_le : (θ₁ / μ 1 + θ₂) / 2 ≤ (θ₁ / μ t + θ₂) / 2 := by
    linarith [div_le_div_of_nonneg_left hθ₁.le hμt hμ_le1]
  have hinv_le : 1 / (2 * μ 1) ≤ 1 / (2 * μ t) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith [mul_le_mul_of_nonneg_right hθ_le (sq_nonneg ‖x (t + 1) ω - x t ω‖),
    mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖y (t + 1) ω - y t ω‖)]

private lemma sum_Icc_sub_succ (J : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (J t - J (t + 1)) = J 1 - J (N + 1) := by
  induction N with
  | zero => simp
  | succ r ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), ih]; ring

private lemma Hlow_le_Hup (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫)
    {μv : ℝ} (hμ : 0 < μv) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Hlow A Mtilde hM θ₁ θ₂ μv hk hkn ≤ Hup A Mtilde hM θ₁ θ₂ μv hk hkn := by
  have hA_le := minBlockEig_le_maxBlockEig (A.adjoint.comp A) (adjoint_comp_selfAdjoint A) hk hkn
  have hV_le := minBlockEig_le_maxBlockEig Mtilde hM hk hkn
  rw [← Alow_def, ← Aup_def] at hA_le; rw [← Vlow_def, ← Vup_def] at hV_le
  rw [Hlow_def, Hup_def]; linarith [div_le_div_of_nonneg_right (by linarith :
    Alow A hk hkn + θ₁ ≤ Aup A hk hkn + θ₁) hμ.le]

private lemma Hlow_pos_of_assumptions
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫)
    {μv : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hμ : 0 < μv) (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < Hlow A Mtilde hM θ₁ θ₂ μv hk hkn := by
  rw [Hlow_def]
  have hAl := zero_le_Alow A hk hkn
  have hVl := Vs_le_Vlow hM (fun u ↦ (hQuad.spectral_bounds u).1) hk hkn
  linarith [div_pos (by linarith : 0 < Alow A hk hkn + θ₁) hμ, hA.Vs_pos]

private lemma norm_blockProj_le (B : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖blockProj B v‖ ≤ ‖v‖ := by
  have hsq : ‖blockProj B v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_blockProj, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (v i)
  nlinarith [norm_nonneg (blockProj B v), norm_nonneg v, sq_nonneg (‖blockProj B v‖ - ‖v‖)]

private lemma blockProj_eq_self_of_supp {B : Finset (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i, i ∉ B → v i = 0) : blockProj B v = v := by
  ext i; by_cases hi : i ∈ B <;> simp [blockProj_apply, hi, hv i]

private lemma bcd_stationarity_sum_bound
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hk : k ≤ n) :
    (min (θ₁ / μ 1 + θ₂) (μ 0)⁻¹ / 2) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, bcdStationarityResidual f gradF h A b Mtilde s k θ₁ θ₂ (μ t) (x t ω) (y t ω)
            ∂uniformTrajMeasure T n k ≤
      (∑ t ∈ Finset.Icc 1 T,
          (psiTerm L_h μ t + (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2)) +
        ((∫ ω, penalizedObjReal f h A b (x 1 ω) (y 1 ω) (μ 0) ∂uniformTrajMeasure T n k) -
          (∫ ω, penalizedObjReal f h A b (x (T + 1) ω) (y (T + 1) ω) (μ T)
            ∂uniformTrajMeasure T n k)) := by
  set α := min (θ₁ / μ 1 + θ₂) (μ 0)⁻¹
  have hμ0 : 0 < μ 0 := hp.mu_pos 0; have hμ1 : 0 < μ 1 := hp.mu_pos 1
  have hα_pos : 0 < α := lt_min (by positivity) (inv_pos.2 hμ0)
  have hα_le_θ : α ≤ θ₁ / μ 1 + θ₂ := min_le_left _ _
  have hα_le_inv : α ≤ (μ 0)⁻¹ := min_le_right _ _
  let J : ℕ → ℝ := fun r ↦
    ∫ ω, penalizedObjReal f h A b (x r ω) (y r ω) (μ (r - 1)) ∂uniformTrajMeasure T n k
  have hstep_t : ∀ t ∈ Finset.Icc 1 T,
      (α / 2) * ∫ ω, bcdStationarityResidual f gradF h A b Mtilde s k θ₁ θ₂ (μ t)
          (x t ω) (y t ω) ∂uniformTrajMeasure T n k ≤
        (psiTerm L_h μ t + (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2) + (J t - J (t + 1)) := by
    intro t ht; obtain ⟨ht1, htT⟩ := Finset.mem_Icc.1 ht
    have hμt : 0 < μ t := hp.mu_pos t; have hμprev : 0 < μ (t - 1) := hp.mu_pos (t - 1)
    have hμ_le : μ t ≤ μ (t - 1) := antitone_nat_of_succ_le hp.mu_antitone (Nat.sub_le t 1)
    let gx : (Fin T → Block n k) → Block n k → ℝ := fun ω B ↦
      Metric.infDist (x t ω)
        (bcdSubprobArgmin f gradF A b Mtilde s θ₁ θ₂ (μ t) B.1 (x t ω) (y t ω)) ^ 2
    have hx_tower := (integral_traj_cond_block hk ht1 htT gx fun ω₁ ω₂ hω B ↦ by
      dsimp only [gx]; rw [hp.adapted_x t ht1 htT ω₁ ω₂ hω, hp.adapted_y t ht1 htT ω₁ ω₂ hω]).symm
    have hx_pt : ∀ ω, gx ω (ω ⟨t - 1, by omega⟩) ≤ ‖x (t + 1) ω - x t ω‖ ^ 2 := fun ω ↦ by
      have hopt := (isSPGMBCDStep_iff_bcdMajorizer (f := f)).1 (hp.step t ht1 htT ω)
      exact pow_le_pow_left₀ Metric.infDist_nonneg (by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem
          (show x (t + 1) ω ∈ bcdSubprobArgmin f gradF A b Mtilde s θ₁ θ₂ (μ t)
            (ω ⟨t - 1, by omega⟩).1 (x t ω) (y t ω) from ⟨hopt.1, hopt.2.1, hopt.2.2.1⟩)) 2
    have hy_pt : ∀ ω, Metric.infDist (y t ω) (bcdProxYArgmin h A b (μ t) (x t ω)) ^ 2 ≤
        L_h ^ 2 * (μ (t - 1) - μ t) ^ 2 := fun ω ↦ by
      have hd : Metric.infDist (y t ω) (bcdProxYArgmin h A b (μ t) (x t ω)) ≤
          L_h * (μ (t - 1) - μ t) := by
        calc _ ≤ dist (y t ω) (moreauProx h (μ t) (A (x t ω) - b)) :=
              Metric.infDist_le_dist_of_mem (moreauProx_mem_bcdProxYArgmin hA b hμt (x t ω))
          _ = ‖moreauProx h (μ (t - 1)) (A (x t ω) - b) - moreauProx h (μ t) (A (x t ω) - b)‖ := by
              rw [dist_eq_norm, hp.y_eq ht1 (by omega) ω]
          _ ≤ L_h * |μ (t - 1) - μ t| := prox_mu_lip hA hμprev hμt (A (x t ω) - b)
          _ = L_h * (μ (t - 1) - μ t) := by rw [abs_of_nonneg (sub_nonneg.2 hμ_le)]
      simpa [mul_pow] using pow_le_pow_left₀ Metric.infDist_nonneg hd 2
    have hy_int : (α / 2) * (∫ ω, Metric.infDist (y t ω) (bcdProxYArgmin h A b (μ t) (x t ω)) ^ 2
        ∂uniformTrajMeasure T n k) ≤ (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2 := by
      have h1 := (integral_mono_traj hy_pt).trans_eq (integral_const_traj T n k hk _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α / 2)
      have h3 := mul_le_mul_of_nonneg_right (show α / 2 ≤ (μ 0)⁻¹ / 2 by linarith)
        (by positivity : 0 ≤ L_h ^ 2 * (μ (t - 1) - μ t) ^ 2)
      linarith [show (μ 0)⁻¹ / 2 * (L_h ^ 2 * (μ (t - 1) - μ t) ^ 2) =
        (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2 by field_simp [hμ0.ne']]
    have hx_int : (α / 2) * (∫ ω, gx ω (ω ⟨t - 1, by omega⟩) ∂uniformTrajMeasure T n k) ≤
        psiTerm L_h μ t + (J t - J (t + 1)) := by
      have hpt : ∀ ω, (α / 2) * gx ω (ω ⟨t - 1, by omega⟩) ≤
          psiTerm L_h μ t + penalizedObjReal f h A b (x t ω) (y t ω) (μ (t - 1)) -
            penalizedObjReal f h A b (x (t + 1) ω) (y (t + 1) ω) (μ t) := fun ω ↦ by
        have hdec := bcd_step_decrease_pointwise hA hQuad hp hθ₁ ht1 htT ω
        have hy_nn : 0 ≤ (1 / (2 * μ 1)) * ‖y (t + 1) ω - y t ω‖ ^ 2 := by positivity
        have h1 : (α / 2) * gx ω (ω ⟨t - 1, by omega⟩) ≤
            ((θ₁ / μ 1 + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left (hx_pt ω) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        linarith
      calc _ = ∫ ω, (α / 2) * gx ω (ω ⟨t - 1, by omega⟩) ∂uniformTrajMeasure T n k :=
            (integral_const_mul_traj _ _).symm
        _ ≤ ∫ ω, (psiTerm L_h μ t + penalizedObjReal f h A b (x t ω) (y t ω) (μ (t - 1)) -
              penalizedObjReal f h A b (x (t + 1) ω) (y (t + 1) ω) (μ t))
              ∂uniformTrajMeasure T n k := integral_mono_traj hpt
        _ = psiTerm L_h μ t + (J t - J (t + 1)) := by
            rw [integral_sub_traj, integral_add_traj, integral_const_traj T n k hk]
            simp only [J, Nat.add_sub_cancel]; ring
    simp_rw [bcdStationarityResidual_def]; rw [integral_add_traj, hx_tower, mul_add]; linarith
  have hsum := Finset.sum_le_sum hstep_t
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_Icc_sub_succ J T] at hsum
  simpa only [J, Nat.add_sub_cancel] using hsum

private lemma exists_min_le_eps_of_sum_le (hT : 1 ≤ T) {α C ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hT_ge : 2 * C / (ε * α) ≤ (T : ℝ))
    {R : ℕ → ℝ} (hsum : (α / 2) * ∑ t ∈ Finset.Icc 1 T, R t ≤ C) :
    ∃ tBar ∈ Finset.Icc 1 T, R tBar ≤ ε := by
  obtain ⟨tBar, htBar, hmin⟩ :=
    Finset.exists_min_image (Finset.Icc 1 T) R ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
  refine ⟨tBar, htBar, ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hTR : (T : ℝ) * R tBar ≤ ∑ t ∈ Finset.Icc 1 T, R t := by
    calc (T : ℝ) * R tBar = ∑ _t ∈ Finset.Icc 1 T, R tBar := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
      _ ≤ ∑ t ∈ Finset.Icc 1 T, R t := Finset.sum_le_sum fun t ht ↦ hmin t ht
  have hC : 2 * C ≤ (T : ℝ) * (ε * α) := (div_le_iff₀ (mul_pos hε hα)).1 hT_ge
  have hprod := (mul_le_mul_of_nonneg_left hTR (by positivity : 0 ≤ α / 2)).trans hsum
  nlinarith [mul_pos hα hTpos]

/-- **Theorem 4.10(a)** (`theorem:convergence:bcd`, `main.tex:1025`): expected one-step decrease
for `SPGM-BCD` with `θ = θ₁ / μ 1 + θ₂`. -/
theorem theorem_convergence_bcd_a
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    (hk : k ≤ n) (hθ₁ : 0 < θ₁) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ∫ ω, (((θ₁ / μ 1 + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 +
        (1 / (2 * μ 1)) * ‖y (t + 1) ω - y t ω‖ ^ 2) ∂uniformTrajMeasure T n k ≤
      psiTerm L_h μ t +
        (∫ ω, penalizedObjReal f h A b (x t ω) (y t ω) (μ (t - 1)) ∂uniformTrajMeasure T n k) -
        (∫ ω, penalizedObjReal f h A b (x (t + 1) ω) (y (t + 1) ω) (μ t)
          ∂uniformTrajMeasure T n k) := by
  calc _ ≤ ∫ ω, (psiTerm L_h μ t + penalizedObjReal f h A b (x t ω) (y t ω) (μ (t - 1)) -
            penalizedObjReal f h A b (x (t + 1) ω) (y (t + 1) ω) (μ t))
            ∂uniformTrajMeasure T n k :=
          integral_mono_traj fun ω ↦ bcd_step_decrease_pointwise hA hQuad hp hθ₁ ht1 htT ω
    _ = _ := by rw [integral_sub_traj, integral_add_traj, integral_const_traj T n k hk]

private lemma bcd_sum_decrease
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    (hk : k ≤ n) (hθ₁ : 0 < θ₁) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        (((θ₁ / μ 1 + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 +
          (1 / (2 * μ 1)) * ‖y (t + 1) ω - y t ω‖ ^ 2)) ∂uniformTrajMeasure T n k ≤
      (∑ t ∈ Finset.Icc 1 T, psiTerm L_h μ t) +
        ((∫ ω, penalizedObjReal f h A b (x 1 ω) (y 1 ω) (μ 0) ∂uniformTrajMeasure T n k) -
          (∫ ω, penalizedObjReal f h A b (x (T + 1) ω) (y (T + 1) ω) (μ T)
            ∂uniformTrajMeasure T n k)) := by
  let J : ℕ → ℝ := fun r ↦
    ∫ ω, penalizedObjReal f h A b (x r ω) (y r ω) (μ (r - 1)) ∂uniformTrajMeasure T n k
  rw [integral_finset_sum_traj]
  have hsum : ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, (((θ₁ / μ 1 + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 +
          (1 / (2 * μ 1)) * ‖y (t + 1) ω - y t ω‖ ^ 2) ∂uniformTrajMeasure T n k ≤
      ∑ t ∈ Finset.Icc 1 T, (psiTerm L_h μ t + (J t - J (t + 1))) :=
    Finset.sum_le_sum fun t ht ↦ by
      obtain ⟨ht1, htT⟩ := Finset.mem_Icc.1 ht
      have ha := theorem_convergence_bcd_a hA hQuad hp hk hθ₁ ht1 htT
      simp only [J, Nat.add_sub_cancel]; linarith
  rw [Finset.sum_add_distrib, sum_Icc_sub_succ J T] at hsum
  simpa only [J, Nat.add_sub_cancel] using hsum

/-- **Theorem 4.10(b)** (`theorem:convergence:bcd`, `main.tex:1027`), constant penalty schedule
`μ t = μBar`: telescoped expected energy bound `J^1 - J^{T+1}`. -/
theorem theorem_convergence_bcd_b_const
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    {μBar : ℝ} (hμ : ∀ t, μ t = μBar) (hk : k ≤ n) (hθ₁ : 0 < θ₁) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        (((θ₁ / μ 1 + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 +
          (1 / (2 * μ 1)) * ‖y (t + 1) ω - y t ω‖ ^ 2)) ∂uniformTrajMeasure T n k ≤
      (∫ ω, penalizedObjReal f h A b (x 1 ω) (y 1 ω) (μ 0) ∂uniformTrajMeasure T n k) -
      (∫ ω, penalizedObjReal f h A b (x (T + 1) ω) (y (T + 1) ω) (μ T)
        ∂uniformTrajMeasure T n k) := by
  have hsum := bcd_sum_decrease hA hQuad hp hk hθ₁
  rw [(lemma_first_bound_f_const L_h (hμ 0 ▸ hp.mu_pos 0) hμ).1 T, zero_add] at hsum; exact hsum

/-- **Theorem 4.10(b)** (`theorem:convergence:bcd`, `main.tex:1027`), diminishing penalty schedule
`μ t = η / (t + t₀)`: telescoped expected energy bound `J^1 - J^{T+1} + η L_h²`. -/
theorem theorem_convergence_bcd_b_diminishing
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 1 ≤ t₀) (hμ : ∀ t : ℕ, μ t = η / ((t : ℝ) + t₀))
    (hk : k ≤ n) (hθ₁ : 0 < θ₁) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        (((θ₁ / μ 1 + θ₂) / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 +
          (1 / (2 * μ 1)) * ‖y (t + 1) ω - y t ω‖ ^ 2)) ∂uniformTrajMeasure T n k ≤
      (∫ ω, penalizedObjReal f h A b (x 1 ω) (y 1 ω) (μ 0) ∂uniformTrajMeasure T n k) -
      (∫ ω, penalizedObjReal f h A b (x (T + 1) ω) (y (T + 1) ω) (μ T)
        ∂uniformTrajMeasure T n k) + η * L_h ^ 2 := by
  linarith [bcd_sum_decrease hA hQuad hp hk hθ₁,
    (lemma_first_bound_f_diminishing L_h hη ht₀ hμ).2.2 T]

/-- **Theorem 4.10(c)** (`theorem:convergence:bcd`, `main.tex:1029`), constant penalty schedule
`μ t = μBar`: if `2 C / (ε min(θ₁/μ¹ + θ₂, (μ⁰)⁻¹)) ≤ T`, then some iterate `tBar ∈ [1, T]` has
expected block-`k` stationarity residual at most `ε`. -/
theorem theorem_convergence_bcd_c_const
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    {μBar ε : ℝ} (hμ : ∀ t, μ t = μBar)
    (hε : 0 < ε) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hk : k ≤ n) (hT : 1 ≤ T)
    (hT_ge : 2 * ((∫ ω, penalizedObjReal f h A b (x 1 ω) (y 1 ω) (μ 0) ∂uniformTrajMeasure T n k) -
      (∫ ω, penalizedObjReal f h A b (x (T + 1) ω) (y (T + 1) ω) (μ T)
        ∂uniformTrajMeasure T n k)) / (ε * min (θ₁ / μ 1 + θ₂) (μ 0)⁻¹) ≤ (T : ℝ)) :
    ∃ tBar ∈ Finset.Icc 1 T,
      ∫ ω, bcdStationarityResidual f gradF h A b Mtilde s k θ₁ θ₂ (μ tBar) (x tBar ω) (y tBar ω)
        ∂uniformTrajMeasure T n k ≤ ε := by
  have hsum := bcd_stationarity_sum_bound hA hQuad hp hθ₁ hθ₂ hk
  have hzero : ∑ t ∈ Finset.Icc 1 T,
      (psiTerm L_h μ t + (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2) = 0 := by
    rw [Finset.sum_add_distrib, (lemma_first_bound_f_const L_h (hμ 0 ▸ hp.mu_pos 0) hμ).1 T,
      zero_add]
    exact Finset.sum_eq_zero fun t _ ↦ by simp [hμ (t - 1), hμ t]
  rw [hzero, zero_add] at hsum
  exact exists_min_le_eps_of_sum_le hT
    (lt_min (by have := hp.mu_pos 1; positivity) (inv_pos.2 (hp.mu_pos 0))) hε hT_ge hsum

/-- **Theorem 4.10(c)** (`theorem:convergence:bcd`, `main.tex:1029`), diminishing penalty schedule
`μ t = η / (t + t₀)`: if `2 C / (ε min(θ₁/μ¹ + θ₂, (μ⁰)⁻¹)) ≤ T` with
`C = J^1 - J^{T+1} + η L_h²`, then some iterate `tBar ∈ [1, T]` has expected block-`k`
stationarity residual at most `ε`. -/
theorem theorem_convergence_bcd_c_diminishing
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    {η t₀ ε : ℝ} (hη : 0 < η) (ht₀ : 1 ≤ t₀) (hμ : ∀ t : ℕ, μ t = η / ((t : ℝ) + t₀))
    (hε : 0 < ε) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hk : k ≤ n) (hT : 1 ≤ T)
    (hT_ge : 2 * ((∫ ω, penalizedObjReal f h A b (x 1 ω) (y 1 ω) (μ 0) ∂uniformTrajMeasure T n k) -
      (∫ ω, penalizedObjReal f h A b (x (T + 1) ω) (y (T + 1) ω) (μ T)
        ∂uniformTrajMeasure T n k) + η * L_h ^ 2) /
      (ε * min (θ₁ / μ 1 + θ₂) (μ 0)⁻¹) ≤ (T : ℝ)) :
    ∃ tBar ∈ Finset.Icc 1 T,
      ∫ ω, bcdStationarityResidual f gradF h A b Mtilde s k θ₁ θ₂ (μ tBar) (x tBar ω) (y tBar ω)
        ∂uniformTrajMeasure T n k ≤ ε :=
  exists_min_le_eps_of_sum_le hT
    (lt_min (by have := hp.mu_pos 1; positivity) (inv_pos.2 (hp.mu_pos 0))) hε hT_ge
    (by linarith [bcd_stationarity_sum_bound hA hQuad hp hθ₁ hθ₂ hk,
      sum_psi_add_prox_drift_diminishing L_h hη ht₀ hμ T])

end Theorem47

section Lemma49

variable {m n s k T : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
  {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {L_f L_h V_s M_s A_s θ₁ θ₂ : ℝ} {μ : ℕ → ℝ}

/-- **Lemma 4.12(a)** pointwise form (`lemma:bcd:bound`, `main.tex:1074`): for any `SPGM-BCD` step
on a block `B : Block n k` with `0 < Hlow`,
`‖xNext - x‖ ≤ (2 / Hlow) * ‖blockProj B.1 r‖` and hence `‖xNext - x‖ ≤ (2 / Hlow) * ‖r‖`. -/
theorem lemma_bcd_bound_a_pointwise (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫)
    {μv : ℝ} (hμ : 0 < μv) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hHlow : 0 < Hlow A Mtilde hM θ₁ θ₂ μv hk hkn)
    {B : Block n k} {x xNext : EuclideanSpace ℝ (Fin n)} {y yNext : EuclideanSpace ℝ (Fin m)}
    (hx : l0Norm x ≤ s)
    (hstep : IsSPGMBCDStep gradF h A b Mtilde s θ₁ θ₂ μv B.1 x y xNext yNext) :
    ‖xNext - x‖ ≤ (2 / Hlow A Mtilde hM θ₁ θ₂ μv hk hkn) *
        ‖blockProj B.1 (penalizedSmoothGrad gradF A b y μv x)‖ ∧
      ‖xNext - x‖ ≤ (2 / Hlow A Mtilde hM θ₁ θ₂ μv hk hkn) *
        ‖penalizedSmoothGrad gradF A b y μv x‖ := by
  set r := penalizedSmoothGrad gradF A b y μv x; set Hlow_val := Hlow A Mtilde hM θ₁ θ₂ μv hk hkn
  have hsupp : ∀ i, i ∉ B.1 → (xNext - x) i = 0 := fun i hi ↦ by simp [PiLp.sub_apply, hstep.1 i hi]
  have hopt := hstep.2.2.1 x (fun _ _ ↦ rfl) hx
  simp only [sub_self, map_zero, inner_zero_left, mul_zero, add_zero] at hopt
  have hquad := (bcdHessian_block_bounds A hM θ₁ θ₂ hμ hk hkn hsupp).1
  have hcs : -⟪xNext - x, r⟫ ≤ ‖xNext - x‖ * ‖blockProj B.1 r‖ := by
    have hrew : ⟪xNext - x, r⟫ = ⟪xNext - x, blockProj B.1 r⟫ := by
      conv_lhs => rw [← blockProj_eq_self_of_supp hsupp]
      exact blockProj_selfAdjoint B.1 (xNext - x) r
    rw [hrew]; linarith [(abs_le.1 (abs_real_inner_le_norm (xNext - x) (blockProj B.1 r))).1]
  have hsq : (Hlow_val / 2) * ‖xNext - x‖ ^ 2 ≤ ‖blockProj B.1 r‖ * ‖xNext - x‖ := by linarith
  have hbd1 : ‖xNext - x‖ ≤ (2 / Hlow_val) * ‖blockProj B.1 r‖ := by
    by_cases h0 : ‖xNext - x‖ = 0
    · rw [h0]; positivity
    · have hlin : (Hlow_val / 2) * ‖xNext - x‖ ≤ ‖blockProj B.1 r‖ :=
        le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      rw [div_mul_eq_mul_div, le_div_iff₀ hHlow]; linarith
  exact ⟨hbd1, hbd1.trans (mul_le_mul_of_nonneg_left (norm_blockProj_le B.1 r) (by positivity))⟩

/-- **Lemma 4.12(a)** expectation form (`lemma:bcd:bound`, `main.tex:1074`):
`E[‖x^{t+1} - x^t‖] ≤ (2 / Hlow^t) * E[‖r^t‖]`. -/
theorem lemma_bcd_bound_a (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫)
    {x : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin m)}
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    (hk : 1 ≤ k) (hkn : k ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hHlow : 0 < Hlow A Mtilde hM θ₁ θ₂ (μ t) hk hkn) :
    ∫ ω, ‖x (t + 1) ω - x t ω‖ ∂uniformTrajMeasure T n k ≤
      (2 / Hlow A Mtilde hM θ₁ θ₂ (μ t) hk hkn) *
        ∫ ω, ‖penalizedSmoothGrad gradF A b (y t ω) (μ t) (x t ω)‖
          ∂uniformTrajMeasure T n k := by
  rw [← integral_const_mul_traj]
  exact integral_mono_traj fun ω ↦ (lemma_bcd_bound_a_pointwise hM (hp.mu_pos t) hk hkn hHlow
    (hp.x_sparse ht1 (by omega) ω) (hp.step t ht1 htT ω)).2

/-- Exact pointwise first-order optimality identity for any `SPGM-BCD` step:
`⟪bcdBlockHessian A Mtilde θ₁ θ₂ μ B (xNext - x), xNext⟫ = -⟪blockProj B r, blockProj B xNext⟫`. -/
theorem bcdStep_inner_hessian_eq (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫)
    {μv : ℝ} {B : Finset (Fin n)}
    {x xNext : EuclideanSpace ℝ (Fin n)} {y yNext : EuclideanSpace ℝ (Fin m)}
    (hstep : IsSPGMBCDStep gradF h A b Mtilde s θ₁ θ₂ μv B x y xNext yNext) :
    ⟪bcdBlockHessian A Mtilde θ₁ θ₂ μv B (xNext - x), xNext⟫ =
      -⟪blockProj B (penalizedSmoothGrad gradF A b y μv x), blockProj B xNext⟫ := by
  classical
  set H := bcdHessian A Mtilde θ₁ θ₂ μv; set r := penalizedSmoothGrad gradF A b y μv x
  have hHsym := bcdHessian_selfAdjoint A hM θ₁ θ₂ μv
  have hproj_diff : blockProj B (xNext - x) = xNext - x :=
    blockProj_eq_self_of_supp fun i hi ↦ by simp [PiLp.sub_apply, hstep.1 i hi]
  have hcoord : ∀ i ∈ B, xNext i ≠ 0 → (H (xNext - x)) i + r i = 0 := by
    intro i hi hxi
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    have hinner_e (v : EuclideanSpace ℝ (Fin n)) : ⟪e, v⟫ = v i := by
      simp [e, EuclideanSpace.inner_single_left]
    have hquad_nonneg (δ : ℝ) :
        0 ≤ δ * ((H (xNext - x)) i + r i) + (δ ^ 2 / 2) * ⟪e, H e⟫ := by
      let z : EuclideanSpace ℝ (Fin n) := xNext + δ • e
      have hz_out : ∀ j, j ∉ B → z j = x j := fun j hj ↦ by
        have hji : j ≠ i := fun hEq ↦ hj (hEq ▸ hi)
        simp [z, e, PiLp.add_apply, PiLp.smul_apply, hji, hstep.1 j hj]
      have hz_sp : l0Norm z ≤ s := le_trans (by
        rw [l0Norm_def, l0Norm_def]; refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases hji : j = i
        · exact hji ▸ hxi
        · simpa [z, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hji] using hj) hstep.2.1
      have hopt := hstep.2.2.1 z hz_out hz_sp
      rw [show z - x = (xNext - x) + δ • e by dsimp only [z]; abel, map_add, map_smul,
        inner_add_left, inner_add_right, inner_add_right, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left] at hopt
      have hsym_e : ⟪xNext - x, H e⟫ = ⟪e, H (xNext - x)⟫ := by
        rw [← hHsym (xNext - x) e, real_inner_comm]
      have he_r : ⟪e, r⟫ = r i := hinner_e r
      have he_Hd : ⟪e, H (xNext - x)⟫ = (H (xNext - x)) i := hinner_e (H (xNext - x))
      change (1 / 2 : ℝ) * ⟪xNext - x, H (xNext - x)⟫ + ⟪xNext - x, r⟫ ≤
        (1 / 2 : ℝ) * (⟪xNext - x, H (xNext - x)⟫ + δ * ⟪xNext - x, H e⟫ +
          (δ * ⟪e, H (xNext - x)⟫ + δ * (δ * ⟪e, H e⟫))) + (⟪xNext - x, r⟫ + δ * ⟪e, r⟫) at hopt
      rw [hsym_e, he_Hd, he_r] at hopt; linarith
    set c := (H (xNext - x)) i + r i; set a := ⟪e, H e⟫
    by_contra hc; let D : ℝ := |a| + 1
    have hD : 0 < D := by dsimp [D]; positivity
    have h0 := hquad_nonneg (-c / D)
    have hval : (-c / D) * c + ((-c / D) ^ 2 / 2) * a = (c ^ 2 / (2 * D ^ 2)) * (a - 2 * D) := by
      field_simp [hD.ne']; ring
    have ha_lt : a - 2 * D < 0 := by linarith [le_abs_self a, show D = |a| + 1 from rfl]
    linarith [mul_neg_of_pos_of_neg (div_pos (sq_pos_iff.2 hc) (by positivity) :
      0 < c ^ 2 / (2 * D ^ 2)) ha_lt]
  have hlhs : ⟪bcdBlockHessian A Mtilde θ₁ θ₂ μv B (xNext - x), xNext⟫ =
      ∑ i ∈ B, (H (xNext - x)) i * xNext i := by
    rw [bcdBlockHessian_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hproj_diff, ← blockProj_idem B (H (xNext - x)), blockProj_selfAdjoint, inner_blockProj]
  rw [hlhs, inner_blockProj, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases hxi : xNext i = 0
  · simp [hxi]
  · rw [← add_mul, hcoord i hi hxi, zero_mul]

private lemma integral_blockProj_mul_le (hn : 1 ≤ n) (hkn : k ≤ n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ∫ B, ‖blockProj B.1 u‖ * ‖blockProj B.1 v‖ ∂uniformBlockMeasure n k ≤
      ((k : ℝ) / n) * ‖u‖ * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Block n k))
    (fun B ↦ ‖blockProj B.1 u‖) (fun B ↦ ‖blockProj B.1 v‖)
  set N : ℝ := (Fintype.card (Block n k) : ℝ)
  have hmul : (N⁻¹ * ∑ B : Block n k, ‖blockProj B.1 u‖ * ‖blockProj B.1 v‖) ^ 2 ≤
      (N⁻¹ * ∑ B : Block n k, ‖blockProj B.1 u‖ ^ 2) *
        (N⁻¹ * ∑ B : Block n k, ‖blockProj B.1 v‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg N⁻¹)
    nlinarith [show (N⁻¹ * ∑ B : Block n k, ‖blockProj B.1 u‖ * ‖blockProj B.1 v‖) ^ 2 =
        N⁻¹ ^ 2 * (∑ B : Block n k, ‖blockProj B.1 u‖ * ‖blockProj B.1 v‖) ^ 2 by ring,
      show (N⁻¹ * ∑ B : Block n k, ‖blockProj B.1 u‖ ^ 2) *
          (N⁻¹ * ∑ B : Block n k, ‖blockProj B.1 v‖ ^ 2) = N⁻¹ ^ 2 *
          ((∑ B : Block n k, ‖blockProj B.1 u‖ ^ 2) * (∑ B : Block n k, ‖blockProj B.1 v‖ ^ 2))
          by ring]
  simp only [N, ← uniformBlockMeasure_integral_eq] at hmul
  rw [lemma_bcd_simple_basic_norm_sq hn hkn u, lemma_bcd_simple_basic_norm_sq hn hkn v] at hmul
  have hlhs_nn : 0 ≤ ∫ B, ‖blockProj B.1 u‖ * ‖blockProj B.1 v‖ ∂uniformBlockMeasure n k := by
    rw [uniformBlockMeasure_integral_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun B _ ↦ by positivity)
  have hrhs_nn : 0 ≤ ((k : ℝ) / n) * ‖u‖ * ‖v‖ := by positivity
  nlinarith [sq_nonneg ((∫ B, ‖blockProj B.1 u‖ * ‖blockProj B.1 v‖ ∂uniformBlockMeasure n k) -
    ((k : ℝ) / n) * ‖u‖ * ‖v‖), show (((k : ℝ) / n) * ‖u‖ ^ 2) * (((k : ℝ) / n) * ‖v‖ ^ 2) =
      (((k : ℝ) / n) * ‖u‖ * ‖v‖) ^ 2 by ring]

private lemma bcd_bound_c_pointwise (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫)
    {μv : ℝ} (hμ : 0 < μv) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hHlow : 0 < Hlow A Mtilde hM θ₁ θ₂ μv hk hkn)
    {B : Block n k} {x xNext xBar : EuclideanSpace ℝ (Fin n)} {y yNext : EuclideanSpace ℝ (Fin m)}
    (hx : l0Norm x ≤ s)
    (hstep : IsSPGMBCDStep gradF h A b Mtilde s θ₁ θ₂ μv B.1 x y xNext yNext) :
    (1 / 2 : ℝ) * ⟪xNext - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ μv B.1 (xNext - xBar)⟫ -
        (1 / 2 : ℝ) * ⟪x - xBar, bcdBlockHessian A Mtilde θ₁ θ₂ μv B.1 (x - xBar)⟫ ≤
      (2 / Hlow A Mtilde hM θ₁ θ₂ μv hk hkn) *
          ‖blockProj B.1 (penalizedSmoothGrad gradF A b y μv x)‖ ^ 2 -
        ⟪penalizedSmoothGrad gradF A b y μv x, blockProj B.1 x⟫ +
        2 * kappa A Mtilde hM θ₁ θ₂ μv hk hkn *
          ‖blockProj B.1 (penalizedSmoothGrad gradF A b y μv x)‖ * ‖blockProj B.1 xBar‖ := by
  set Hstar := bcdBlockHessian A Mtilde θ₁ θ₂ μv B.1; set r := penalizedSmoothGrad gradF A b y μv x
  set Hlow_val := Hlow A Mtilde hM θ₁ θ₂ μv hk hkn; set Hup_val := Hup A Mtilde hM θ₁ θ₂ μv hk hkn
  have hHstar_sym := bcdBlockHessian_selfAdjoint A hM θ₁ θ₂ μv B.1
  have hsupp : ∀ i, i ∉ B.1 → (xNext - x) i = 0 := fun i hi ↦ by simp [PiLp.sub_apply, hstep.1 i hi]
  have hproj_diff : blockProj B.1 (xNext - x) = xNext - x := blockProj_eq_self_of_supp hsupp
  have hproj_diff' : blockProj B.1 (x - xNext) = x - xNext := by
    rw [← neg_sub xNext x, map_neg, hproj_diff]
  have hpyth := pythagoras_quadForm Hstar hHstar_sym xNext xBar x
  have hpyth_rew :
      (1 / 2 : ℝ) * ⟪xNext - x, Hstar (xNext - x)⟫ - ⟪xNext - x, Hstar (xBar - x)⟫ =
        -(1 / 2 : ℝ) * ⟪xNext - x, Hstar (xNext - x)⟫ +
          ⟪Hstar (x - xNext), xBar⟫ + ⟪Hstar (xNext - x), xNext⟫ := by
    rw [show xBar - x = (xBar - xNext) + (xNext - x) by abel, map_add, inner_add_right,
      ← hHstar_sym (xNext - x) (xBar - xNext), inner_sub_right, ← neg_sub xNext x, map_neg,
      inner_neg_left]; ring
  have hquad_nn : 0 ≤ ⟪xNext - x, Hstar (xNext - x)⟫ := by
    rw [inner_bcdBlockHessian, hproj_diff]
    exact (mul_nonneg hHlow.le (sq_nonneg _)).trans
      (bcdHessian_block_bounds A hM θ₁ θ₂ hμ hk hkn hsupp).1
  have hstep_bd := (lemma_bcd_bound_a_pointwise hM hμ hk hkn hHlow hx hstep).1
  have hG1 : ⟪Hstar (x - xNext), xBar⟫ ≤
      2 * kappa A Mtilde hM θ₁ θ₂ μv hk hkn * ‖blockProj B.1 r‖ * ‖blockProj B.1 xBar‖ := by
    have hinner_eq : ⟪Hstar (x - xNext), xBar⟫ = ⟪Hstar (x - xNext), blockProj B.1 xBar⟫ := by
      conv_lhs => rw [← show blockProj B.1 (Hstar (x - xNext)) = Hstar (x - xNext) by
        simp [Hstar, bcdBlockHessian_def]]
      exact blockProj_selfAdjoint B.1 _ _
    have hnorm_H : ‖Hstar (x - xNext)‖ ≤ Hup_val * ‖xNext - x‖ := by
      have h1 := norm_bcdBlockHessian_le (B := B) A hM θ₁ θ₂ hμ hk hkn hHlow (x - xNext)
      rwa [hproj_diff', norm_sub_rev] at h1
    have h1 := (hinner_eq.le.trans (real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right hnorm_H (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_bd
      (hHlow.le.trans (Hlow_le_Hup hM hμ hk hkn))) (norm_nonneg (blockProj B.1 xBar))
    exact (h1.trans h2).trans_eq (by rw [kappa_def]; ring)
  have hG2 : ⟪Hstar (xNext - x), xNext⟫ ≤
      (2 / Hlow_val) * ‖blockProj B.1 r‖ ^ 2 - ⟪r, blockProj B.1 x⟫ := by
    rw [bcdStep_inner_hessian_eq hM hstep]
    have hsplit : -⟪blockProj B.1 r, blockProj B.1 xNext⟫ =
        -⟪r, blockProj B.1 x⟫ + ⟪blockProj B.1 r, blockProj B.1 (x - xNext)⟫ := by
      rw [show blockProj B.1 xNext = blockProj B.1 x - blockProj B.1 (x - xNext) by
        rw [map_sub]; abel, inner_sub_right, blockProj_selfAdjoint, blockProj_idem]; ring
    have h2 : ⟪blockProj B.1 r, blockProj B.1 (x - xNext)⟫ ≤
        (2 / Hlow_val) * ‖blockProj B.1 r‖ ^ 2 := by
      calc _ ≤ ‖blockProj B.1 r‖ * ‖blockProj B.1 (x - xNext)‖ := real_inner_le_norm _ _
        _ = ‖blockProj B.1 r‖ * ‖xNext - x‖ := by rw [hproj_diff', norm_sub_rev]
        _ ≤ ‖blockProj B.1 r‖ * ((2 / Hlow_val) * ‖blockProj B.1 r‖) :=
            mul_le_mul_of_nonneg_left hstep_bd (norm_nonneg _)
        _ = (2 / Hlow_val) * ‖blockProj B.1 r‖ ^ 2 := by ring
    linarith
  linarith

/-- **Lemma 4.12(c)** (`lemma:bcd:bound`, `main.tex:1078`), proved via a repaired argument bypassing
the refuted Part (b). -/
theorem lemma_bcd_bound_c (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫)
    {xBar : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin m)}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hQuad : HasQuadMajorizer f gradF Mtilde s V_s M_s)
    (hBar : IsGlobalSparseMin f h A b s xBar)
    (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    (hgrad : ∀ ω, ‖gradF (x t ω)‖ ≤ L_f) :
    ∫ ω, ((1 / 2 : ℝ) * ⟪x (t + 1) ω - xBar,
            bcdBlockHessian A Mtilde θ₁ θ₂ (μ t) (ω ⟨t - 1, by omega⟩).1 (x (t + 1) ω - xBar)⟫ -
          (1 / 2 : ℝ) * ⟪x t ω - xBar,
            bcdBlockHessian A Mtilde θ₁ θ₂ (μ t) (ω ⟨t - 1, by omega⟩).1 (x t ω - xBar)⟫)
      ∂uniformTrajMeasure T n k ≤
      ((k : ℝ) / n) * ∫ ω,
        ((2 / Hlow A Mtilde hM θ₁ θ₂ (μ t) hk hkn) *
           ‖penalizedSmoothGrad gradF A b (y t ω) (μ t) (x t ω)‖ ^ 2 +
         upsilonTerm f h A b L_f L_h V_s μ xBar (fun r ↦ x r ω) t +
         (1 + 2 * kappa A Mtilde hM θ₁ θ₂ (μ t) hk hkn) *
           ‖penalizedSmoothGrad gradF A b (y t ω) (μ t) (x t ω)‖ * ‖xBar‖ -
         (V_s / 2) * ‖x t ω - xBar‖ ^ 2) ∂uniformTrajMeasure T n k := by
  have hμt : 0 < μ t := hp.mu_pos t
  have hHlow := Hlow_pos_of_assumptions hA hQuad hM hθ₁ hθ₂ hμt hk hkn
  have hκ_nn : 0 ≤ kappa A Mtilde hM θ₁ θ₂ (μ t) hk hkn :=
    div_nonneg (hHlow.le.trans (Hlow_le_Hup hM hμt hk hkn)) hHlow.le
  set Hlow_val := Hlow A Mtilde hM θ₁ θ₂ (μ t) hk hkn
  set κ_val := kappa A Mtilde hM θ₁ θ₂ (μ t) hk hkn
  let rOf : (Fin T → Block n k) → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ penalizedSmoothGrad gradF A b (y t ω) (μ t) (x t ω)
  let g : (Fin T → Block n k) → Block n k → ℝ := fun ω B ↦
    (2 / Hlow_val) * ‖blockProj B.1 (rOf ω)‖ ^ 2 - ⟪rOf ω, blockProj B.1 (x t ω)⟫ +
      2 * κ_val * ‖blockProj B.1 (rOf ω)‖ * ‖blockProj B.1 xBar‖
  have hinner_bd : ∀ ω, ∫ B, g ω B ∂uniformBlockMeasure n k ≤ ((k : ℝ) / n) *
      ((2 / Hlow_val) * ‖rOf ω‖ ^ 2 + upsilonTerm f h A b L_f L_h V_s μ xBar (fun j ↦ x j ω) t +
        (1 + 2 * κ_val) * ‖rOf ω‖ * ‖xBar‖ - (V_s / 2) * ‖x t ω - xBar‖ ^ 2) := fun ω ↦ by
    have hsplit : ∫ B, g ω B ∂uniformBlockMeasure n k =
        (2 / Hlow_val) * (∫ B, ‖blockProj B.1 (rOf ω)‖ ^ 2 ∂uniformBlockMeasure n k) -
          (∫ B, ⟪rOf ω, blockProj B.1 (x t ω)⟫ ∂uniformBlockMeasure n k) + (2 * κ_val) *
          (∫ B, ‖blockProj B.1 (rOf ω)‖ * ‖blockProj B.1 xBar‖ ∂uniformBlockMeasure n k) := by
      simp only [g, uniformBlockMeasure_integral_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, mul_assoc]; ring
    rw [hsplit, lemma_bcd_simple_basic_norm_sq hn hkn (rOf ω),
      lemma_bcd_simple_basic_inner_integral hn hkn (rOf ω) (x t ω)]
    have hcs_blk := mul_le_mul_of_nonneg_left (integral_blockProj_mul_le hn hkn (rOf ω) xBar)
      (by positivity : 0 ≤ 2 * κ_val)
    have hneg_l2 : ⟪rOf ω, xBar - x t ω⟫ ≤ upsilonTerm f h A b L_f L_h V_s μ xBar
        (fun j ↦ x j ω) t - (V_s / 2) * ‖x t ω - xBar‖ ^ 2 := by
      simpa [show t ≤ T + 1 by omega, rOf] using lemma_bound_negative_l2_a hA
        (bcdProcess_to_proxYSeq hp ω) hBar ht1 (hp.x_sparse ht1 (by omega) ω) (hgrad ω)
    have hrx : -⟪rOf ω, x t ω⟫ ≤ upsilonTerm f h A b L_f L_h V_s μ xBar (fun j ↦ x j ω) t +
        ‖rOf ω‖ * ‖xBar‖ - (V_s / 2) * ‖x t ω - xBar‖ ^ 2 := by
      have hsplit_r : -⟪rOf ω, x t ω⟫ = ⟪rOf ω, xBar - x t ω⟫ - ⟪rOf ω, xBar⟫ := by
        rw [inner_sub_right]; ring
      linarith [(abs_le.1 (abs_real_inner_le_norm (rOf ω) xBar)).1]
    linarith [mul_le_mul_of_nonneg_left hrx (by positivity : (0 : ℝ) ≤ (k : ℝ) / n)]
  calc _ ≤ ∫ ω, g ω (ω ⟨t - 1, by omega⟩) ∂uniformTrajMeasure T n k :=
        integral_mono_traj fun ω ↦ bcd_bound_c_pointwise hM hμt hk hkn hHlow
          (hp.x_sparse ht1 (by omega) ω) (hp.step t ht1 htT ω)
    _ = ∫ ω, (∫ B, g ω B ∂uniformBlockMeasure n k) ∂uniformTrajMeasure T n k :=
        integral_traj_cond_block hkn ht1 htT g fun ω₁ ω₂ hω B ↦ by
          dsimp only [g, rOf]; rw [hp.adapted_x t ht1 htT ω₁ ω₂ hω, hp.adapted_y t ht1 htT ω₁ ω₂ hω]
    _ ≤ ∫ ω, ((k : ℝ) / n) * ((2 / Hlow_val) * ‖rOf ω‖ ^ 2 +
          upsilonTerm f h A b L_f L_h V_s μ xBar (fun j ↦ x j ω) t +
          (1 + 2 * κ_val) * ‖rOf ω‖ * ‖xBar‖ - (V_s / 2) * ‖x t ω - xBar‖ ^ 2)
          ∂uniformTrajMeasure T n k := integral_mono_traj hinner_bd
    _ = _ := integral_const_mul_traj _ _

end Lemma49

section JointWitness

/-- Non-degenerate joint-hypothesis witness on `(n = 3, m = 3, s = 2, k = 2, T = 2)` with
nonzero `2`-sparse global minimizer `xBar = (1, 1, 0) ≠ 0`, quadratic `f(x) = ½‖x - xBar‖²`,
nonsmooth `h(y) = ‖y‖₁`, `A = I`, `b = xBar`, `Mtilde = I`, inhabiting
`HasGlobalObjAssumptions`, `HasStandingObjAssumptions`, `HasQuadMajorizer`, `IsGlobalSparseMin`,
`IsSPGMBCDProcess` (for every positive nonincreasing schedule `μ`), uniform gradient bound
`‖∇f(x^t)‖ ≤ 1`, and exact `0`-approximate block-`2` stationarity. -/
theorem spgm_bcd_joint_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3))
      (Mtilde : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (xBar : EuclideanSpace ℝ (Fin 3))
      (x : ℕ → (Fin 2 → Block 3 2) → EuclideanSpace ℝ (Fin 3))
      (y : ℕ → (Fin 2 → Block 3 2) → EuclideanSpace ℝ (Fin 3)),
      xBar ≠ 0 ∧ l0Norm xBar = 2 ∧
        HasGlobalObjAssumptions f gradF h A (Real.sqrt 3) 1 1 1 ∧
        HasStandingObjAssumptions f gradF h A 2 (Real.sqrt 3) 1 1 1 ∧
        HasQuadMajorizer f gradF Mtilde 2 1 1 ∧
        IsGlobalSparseMin f h A b 2 xBar ∧ (∀ t ω, ‖gradF (x t ω)‖ ≤ 1) ∧
        (∀ μ : ℕ → ℝ, (∀ t, 0 < μ t) → (∀ t, μ (t + 1) ≤ μ t) →
          IsSPGMBCDProcess gradF h A b Mtilde 2 2 2 1 1 μ x y ∧
            IsApproxBlockKStationary f gradF h A b Mtilde 2 2 1 1 (μ 1) 0 xBar 0) := by
  classical
  let xBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ‖z - xBar‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦ z - xBar
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := l1Norm
  let I3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.id ℝ _
  have hxBar_ne : xBar ≠ 0 := fun h0 ↦ by
    have h00 : xBar 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [xBar] at h00
  have hxBar_l0 : l0Norm xBar = 2 := by
    rw [l0Norm_def, show Finset.univ.filter (fun i : Fin 3 ↦ xBar i ≠ 0) = ({0, 1} : Finset (Fin 3))
      by ext i; fin_cases i <;> simp [xBar]]; decide
  have hf_lip : TauCeti.HasLipschitzGrad 1 f gradF := ⟨zero_le_one, fun z ↦ by
    simpa [Function.comp_def, f, gradF] using (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt
      (z - xBar)).comp z ((hasFDerivAt_id z).sub_const xBar), fun _ _ ↦ by simp [gradF]⟩
  have hf_sc : StrongConvexOn Set.univ 1 f := strongConvexOn_iff_convex.2 ⟨convex_univ,
    fun z₁ _ z₂ _ a₁ a₂ ha₁ ha₂ ha12 ↦ by
      have hid (z : EuclideanSpace ℝ (Fin 3)) :
          f z - (1 : ℝ) / 2 * ‖z‖ ^ 2 = -⟪z, xBar⟫ + ‖xBar‖ ^ 2 / 2 := by
        simp only [f, norm_sub_sq_real]; ring
      simp only [hid, smul_eq_mul, inner_add_left, real_inner_smul_left]; nlinarith⟩
  have hh_conv : ConvexOn ℝ Set.univ h := ⟨convex_univ, fun z₁ _ z₂ _ a₁ a₂ ha₁ ha₂ _ ↦ by
    simp only [h, l1Norm_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    refine (Finset.sum_le_sum fun i _ ↦ abs_add_le _ _).trans_eq ?_
    simp only [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂,
      ← Finset.mul_sum]⟩
  have hh_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 3), |h y₁ - h y₂| ≤ Real.sqrt 3 * ‖y₁ - y₂‖ :=
    fun y₁ y₂ ↦ by
      have h1 := l1Norm_add_le (y₁ - y₂) y₂; have h2 := l1Norm_add_le (y₂ - y₁) y₁
      rw [sub_add_cancel] at h1 h2
      rw [show y₂ - y₁ = -(y₁ - y₂) from (neg_sub _ _).symm, l1Norm_neg] at h2
      simpa [Fintype.card_fin] using (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩ :
        |h y₁ - h y₂| ≤ l1Norm (y₁ - y₂)).trans (l1Norm_le_sqrt_card_mul_norm (y₁ - y₂))
  have hGlob : HasGlobalObjAssumptions f gradF h I3 (Real.sqrt 3) 1 1 1 :=
    ⟨fun z ↦ hasGradientAt_iff_hasFDerivAt.2 (hf_lip.hasFDerivAt z), hf_sc, hf_lip, hh_conv,
      Real.sqrt_nonneg 3, hh_lip, zero_lt_one, le_rfl, zero_lt_one, fun z ↦ by simp [I3]⟩
  have hStand := hGlob.toStanding 2
  have hQuad : HasQuadMajorizer f gradF I3 2 1 1 := by
    simpa [I3] using hStand.toQuadMajorizer_smul_id
  have hMin : IsGlobalSparseMin f h I3 xBar 2 xBar := ⟨hxBar_l0.le, fun z _ ↦ by
    simp only [reducedObj_apply, f, h, I3, ContinuousLinearMap.id_apply, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_div, l1Norm_zero, add_zero]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩
  refine ⟨f, gradF, h, I3, xBar, I3, xBar, fun _ _ ↦ xBar, fun _ _ ↦ 0, hxBar_ne, hxBar_l0, hGlob,
    hStand, hQuad, hMin, fun _ _ ↦ by simp [gradF], fun μ hμ_pos hμ_anti ↦ ?_⟩
  have hprox0 (μv : ℝ) (hμv : 0 < μv) : moreauProx h μv (I3 xBar - xBar) = 0 := by
    rw [show I3 xBar - xBar = 0 by ext i; simp [I3], moreauProx_def]
    refine (TauCeti.proximalMap_eq_self_iff_forall_le
      (TauCeti.isProper_coe _) hStand.convex_epigraph_h
      hStand.lsc_h (Real.toNNReal_pos.2 hμv) 0).2 fun z ↦ ?_
    rw [EReal.coe_le_coe_iff]; simp only [h, l1Norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hgrad0 (μv : ℝ) : penalizedSmoothGrad gradF I3 xBar 0 μv xBar = 0 := by
    simp [penalizedSmoothGrad_apply, gradF, I3]
  refine ⟨⟨hμ_pos, hμ_anti, ⟨xBar, fun _ ↦ rfl⟩, fun _ ↦ hxBar_l0.le,
      fun _ ↦ (hprox0 (μ 0) (hμ_pos 0)).symm, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl,
      fun t _ _ _ ↦ ⟨fun _ _ ↦ rfl, hxBar_l0.le, fun z _ _ ↦ by
        simp only [hgrad0, sub_self, map_zero, inner_zero_right, mul_zero, add_zero,
          inner_bcdHessian_self, I3, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
        have := hμ_pos t; positivity, (hprox0 (μ t) (hμ_pos t)).symm⟩⟩,
    ⟨hxBar_l0.le, ?_⟩⟩
  rw [bcdStationarityResidual_def]
  have hy0 : Metric.infDist (0 : EuclideanSpace ℝ (Fin 3)) (bcdProxYArgmin h I3 xBar (μ 1) xBar) =
      0 := Metric.infDist_zero_of_mem (hprox0 (μ 1) (hμ_pos 1) ▸
    moreauProx_mem_bcdProxYArgmin hStand xBar (hμ_pos 1) xBar)
  have hx0 : ∀ B : Block 3 2,
      Metric.infDist xBar (bcdSubprobArgmin f gradF I3 xBar I3 2 1 1 (μ 1) B.1 xBar 0) = 0 :=
    fun B ↦ Metric.infDist_zero_of_mem ⟨fun _ _ ↦ rfl, hxBar_l0.le, fun z _ _ ↦ by
      simp only [bcdMajorizer_def, hgrad0, sub_self, map_zero, inner_zero_right, mul_zero,
        add_zero, inner_bcdHessian_self, I3, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq]
      have := hμ_pos 1
      linarith [show 0 ≤ (1 / 2 : ℝ) * ((1 / μ 1) * (‖z - xBar‖ ^ 2 + 1 * ‖z - xBar‖ ^ 2) +
        ‖z - xBar‖ ^ 2 + 1 * ‖z - xBar‖ ^ 2) by positivity]⟩
  simp [hy0, hx0]

end JointWitness

end Papers.arxiv_2104_13782
