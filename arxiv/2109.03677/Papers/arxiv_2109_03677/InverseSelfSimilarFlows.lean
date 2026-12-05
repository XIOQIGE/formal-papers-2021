module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.SelfSimilarFlows

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Self-Similar Characterization for Inverse Curvature Flow (`Theorem c3t3`) and Trivial Solutions

This module formalizes Theorem `c3t3` characterizing self-similar and soliton solutions to the
inverse curvature flow (ICF) via $1/k(s) = c + \langle T(s), v \rangle$ (`\eqref{eq2n}`), via
CF/ICF duality with `-assocCurve X`, together with the trivial conic solutions (parabolas,
ellipses, and hyperbolas) from Section 1.

## Main declarations

- `thm_c3t3`, `thm_c3t3_soliton`: self-similar and soliton ICF characterization (`\eqref{eq2n}`).
- `trivialSolutions_satisfy_eq2`: parabolas, ellipses, and hyperbolas as trivial self-similar
  solutions.

## Source correspondence

- `Self_similar_cone2021.tex` Section 1 (`Theorem c3t3`, trivial solutions, lines 202–213) and
  Section 2 (lines 262, 376).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2109_03677

/-! ### 1. Dual Self-Similar Evolution and Characterization (`Theorem c3t3`) -/

private lemma exists_const_negAssoc_tangent_sign {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ u ∈ I, curvature X u ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ u ∈ I, unitTangent (fun v ↦ -assocCurve X v) u = σ • unitTangent X u := by
  have hk_cont : ContinuousOn (curvature X) I :=
    (contDiffOn_curvature_of_isSpacelike hX).continuousOn
  obtain ⟨u₀, hu₀⟩ := hX.nonempty
  let ρ : ℝ → ℝ := fun u ↦ if 0 < curvature X u then 1 else -1
  have hρ_pm : ∀ u ∈ I, ρ u = 1 ∨ ρ u = -1 := fun u _ ↦ by
    by_cases h : 0 < curvature X u <;> simp [ρ, h]
  have hρ_eq : ∀ u ∈ I, ρ u = ρ u₀ := fun u hu ↦ by
    by_contra hne
    have h0 : ∃ w ∈ I, curvature X w = 0 := by
      rcases lt_or_gt_of_ne (hk u hu) with hun | hup <;>
        rcases lt_or_gt_of_ne (hk u₀ hu₀) with hu0n | hu0p
      · have : ρ u = -1 ∧ ρ u₀ = -1 := by simp [ρ, hun.not_gt, hu0n.not_gt]
        exact absurd (this.1.trans this.2.symm) hne
      · rcases le_total u u₀ with hle | hle
        · have hseg := hX.ordConnected.out hu hu₀
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc hle (hk_cont.mono hseg) ⟨hun.le, hu0p.le⟩
          exact ⟨w, hseg hw, hw0⟩
        · have hseg := hX.ordConnected.out hu₀ hu
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc' hle (hk_cont.mono hseg) ⟨hun.le, hu0p.le⟩
          exact ⟨w, hseg hw, hw0⟩
      · rcases le_total u u₀ with hle | hle
        · have hseg := hX.ordConnected.out hu hu₀
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc' hle (hk_cont.mono hseg) ⟨hu0n.le, hup.le⟩
          exact ⟨w, hseg hw, hw0⟩
        · have hseg := hX.ordConnected.out hu₀ hu
          obtain ⟨w, hw, hw0⟩ :=
            intermediate_value_Icc hle (hk_cont.mono hseg) ⟨hu0n.le, hup.le⟩
          exact ⟨w, hseg hw, hw0⟩
      · have : ρ u = 1 ∧ ρ u₀ = 1 := by simp [ρ, hup, hu0p]
        exact absurd (this.1.trans this.2.symm) hne
    obtain ⟨w, hw, hw0⟩ := h0
    exact hk w hw hw0
  refine ⟨ρ u₀, hρ_pm u₀ hu₀, fun u hu ↦ ?_⟩
  rw [(frame_negAssoc hX hk hu).1]
  change ρ u • unitTangent X u = ρ u₀ • unitTangent X u
  rw [hρ_eq u hu]

private lemma isSelfSimilarEvolution_inv {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {M : ℝ → O13} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hss : IsSelfSimilarEvolution Xhat f M X I J) :
    IsSelfSimilarEvolution (fun u t ↦ -assocCurve (fun v ↦ Xhat v t) u) (fun t ↦ (f t)⁻¹) M
      (fun u ↦ -assocCurve X u) I J := by
  refine IsSelfSimilarEvolution.mk
    (hss.contDiff_f.inv fun t ht ↦ (hss.f_pos ht).ne')
    (fun t ht ↦ inv_pos.mpr (hss.f_pos ht))
    (by simp [hss.f_zero]) hss.contDiff_M (fun t ht ↦ hss.isPosIso_M ht) hss.M_zero ?_
  intro u hu t ht
  obtain ⟨_, hY, _⟩ := prop_c3p1 hX hss hu ht
  rw [hY, map_neg, smul_neg]

private lemma differentiableAt_selfSimilar {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {M : ℝ → O13} {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ}
    (hJ_open : IsOpen J) (hss : IsSelfSimilarEvolution Xhat f M X I J)
    {u : ℝ} (hu : u ∈ I) {t : ℝ} (ht : t ∈ J) : DifferentiableAt ℝ (Xhat u) t := by
  have heq : Xhat u =ᶠ[𝓝 t]
      fun τ ↦ f τ • (((M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix').mulVec
        (X u) := by
    filter_upwards [hJ_open.mem_nhds ht] with τ hτ
    rw [hss.eq hu hτ]
    congr 1
    exact (LinearMap.toMatrix'_mulVec
      ((M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap) (X u)).symm
  have hdf : DifferentiableAt ℝ f t :=
    (hss.contDiff_f.differentiableOn (by simp) t ht).differentiableAt (hJ_open.mem_nhds ht)
  have hdM : DifferentiableAt ℝ
      (fun τ ↦ (((M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix').mulVec
        (X u)) t := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun j _ ↦
      ((hss.contDiff_M i j).differentiableOn (by simp) t ht |>.differentiableAt
        (hJ_open.mem_nhds ht)).mul_const (X u j)
  exact (hdf.smul hdM).congr_of_eventuallyEq heq

private lemma isCurvatureFlow_congr {Xhat₁ Xhat₂ : ℝ → ℝ → Fin 3 → ℝ} {X₁ X₂ : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (hI : IsOpen I) (hI_ord : I.OrdConnected) (hJ : IsOpen J)
    (heq : ∀ u ∈ I, ∀ t ∈ J, Xhat₁ u t = Xhat₂ u t) (hinit : ∀ u ∈ I, X₁ u = X₂ u)
    (hCF : IsCurvatureFlow Xhat₁ X₁ I J) : IsCurvatureFlow Xhat₂ X₂ I J := by
  refine IsCurvatureFlow.mk hI hI_ord (hCF.spacelike hCF.zero_mem_time).nonempty
    hJ hCF.ordConnected_time hCF.zero_mem_time ?_ ?_ ?_ ?_
  · intro t ht
    have hsp := hCF.spacelike ht
    refine IsSpacelikeCurveOn.mk hsp.isOpen hsp.ordConnected hsp.nonempty
      (hsp.contDiffOn.congr fun u hu ↦ (heq u hu t ht).symm)
      (fun u hu ↦ by rw [← heq u hu t ht]; exact hsp.mem_posLightCone hu)
      (fun u hu ↦ ?_)
    have hev : (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] fun v ↦ Xhat₂ v t := by
      filter_upwards [hI.mem_nhds hu] with v hv; exact heq v hv t ht
    rw [← hev.deriv_eq]; exact hsp.inner_deriv_pos hu
  · intro u hu; rw [← heq u hu 0 hCF.zero_mem_time, ← hinit u hu]; exact hCF.init hu
  · intro u hu t ht
    have hev : Xhat₁ u =ᶠ[𝓝 t] Xhat₂ u := by
      filter_upwards [hJ.mem_nhds ht] with τ hτ; exact heq u hu τ hτ
    exact (hCF.differentiableAt hu ht).congr_of_eventuallyEq hev.symm
  · intro u hu t ht
    have hev_t : Xhat₁ u =ᶠ[𝓝 t] Xhat₂ u := by
      filter_upwards [hJ.mem_nhds ht] with τ hτ; exact heq u hu τ hτ
    have hev_s : (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] fun v ↦ Xhat₂ v t := by
      filter_upwards [hI.mem_nhds hu] with v hv; exact heq v hv t ht
    have hdT : unitTangent (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] unitTangent (fun v ↦ Xhat₂ v t) := by
      filter_upwards [hev_s.deriv] with v hv; simp only [unitTangent_def, hv]
    have harc : arcDerivUnitTangent (fun v ↦ Xhat₁ v t) u =
        arcDerivUnitTangent (fun v ↦ Xhat₂ v t) u := by
      simp only [arcDerivUnitTangent_def, hev_s.deriv.eq_of_nhds, hdT.deriv_eq]
    have hk : curvature (fun v ↦ Xhat₁ v t) u = curvature (fun v ↦ Xhat₂ v t) u := by
      simp only [curvature_def, harc]
    have hY : assocCurve (fun v ↦ Xhat₁ v t) u = assocCurve (fun v ↦ Xhat₂ v t) u := by
      rw [assocCurve_def, hk, hev_s.eq_of_nhds, harc, assocCurve_def]
    rw [← hev_t.deriv_eq, ← hY, ← hk]
    exact hCF.eq hu ht

private lemma isInverseCurvatureFlow_congr {Xhat₁ Xhat₂ : ℝ → ℝ → Fin 3 → ℝ}
    {X₁ X₂ : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (hI : IsOpen I) (hI_ord : I.OrdConnected)
    (hJ : IsOpen J) (heq : ∀ u ∈ I, ∀ t ∈ J, Xhat₁ u t = Xhat₂ u t)
    (hinit : ∀ u ∈ I, X₁ u = X₂ u)
    (hICF : IsInverseCurvatureFlow Xhat₁ X₁ I J) : IsInverseCurvatureFlow Xhat₂ X₂ I J := by
  have hsp1 := hICF.spacelike hICF.zero_mem_time
  refine IsInverseCurvatureFlow.mk hI hI_ord hsp1.nonempty
    hJ hICF.ordConnected_time hICF.zero_mem_time ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hsp := hICF.spacelike ht
    refine IsSpacelikeCurveOn.mk hsp.isOpen hsp.ordConnected hsp.nonempty
      (hsp.contDiffOn.congr fun u hu ↦ (heq u hu t ht).symm)
      (fun u hu ↦ by rw [← heq u hu t ht]; exact hsp.mem_posLightCone hu)
      (fun u hu ↦ ?_)
    have hev : (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] fun v ↦ Xhat₂ v t := by
      filter_upwards [hI.mem_nhds hu] with v hv; exact heq v hv t ht
    rw [← hev.deriv_eq]; exact hsp.inner_deriv_pos hu
  · intro u hu t ht
    have hev_s : (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] fun v ↦ Xhat₂ v t := by
      filter_upwards [hI.mem_nhds hu] with v hv; exact heq v hv t ht
    have hdT : unitTangent (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] unitTangent (fun v ↦ Xhat₂ v t) := by
      filter_upwards [hev_s.deriv] with v hv; simp only [unitTangent_def, hv]
    have harc : arcDerivUnitTangent (fun v ↦ Xhat₁ v t) u =
        arcDerivUnitTangent (fun v ↦ Xhat₂ v t) u := by
      simp only [arcDerivUnitTangent_def, hev_s.deriv.eq_of_nhds, hdT.deriv_eq]
    rw [← show curvature (fun v ↦ Xhat₁ v t) u = curvature (fun v ↦ Xhat₂ v t) u by
      simp only [curvature_def, harc]]
    exact hICF.curvature_ne_zero hu ht
  · intro u hu; rw [← heq u hu 0 hICF.zero_mem_time, ← hinit u hu]; exact hICF.init hu
  · intro u hu t ht
    have hev : Xhat₁ u =ᶠ[𝓝 t] Xhat₂ u := by
      filter_upwards [hJ.mem_nhds ht] with τ hτ; exact heq u hu τ hτ
    exact (hICF.differentiableAt hu ht).congr_of_eventuallyEq hev.symm
  · intro u hu t ht
    have hev_t : Xhat₁ u =ᶠ[𝓝 t] Xhat₂ u := by
      filter_upwards [hJ.mem_nhds ht] with τ hτ; exact heq u hu τ hτ
    have hev_s : (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] fun v ↦ Xhat₂ v t := by
      filter_upwards [hI.mem_nhds hu] with v hv; exact heq v hv t ht
    have hdT : unitTangent (fun v ↦ Xhat₁ v t) =ᶠ[𝓝 u] unitTangent (fun v ↦ Xhat₂ v t) := by
      filter_upwards [hev_s.deriv] with v hv; simp only [unitTangent_def, hv]
    have harc : arcDerivUnitTangent (fun v ↦ Xhat₁ v t) u =
        arcDerivUnitTangent (fun v ↦ Xhat₂ v t) u := by
      simp only [arcDerivUnitTangent_def, hev_s.deriv.eq_of_nhds, hdT.deriv_eq]
    have hk : curvature (fun v ↦ Xhat₁ v t) u = curvature (fun v ↦ Xhat₂ v t) u := by
      simp only [curvature_def, harc]
    have hY : assocCurve (fun v ↦ Xhat₁ v t) u = assocCurve (fun v ↦ Xhat₂ v t) u := by
      rw [assocCurve_def, hk, hev_s.eq_of_nhds, harc, assocCurve_def]
    rw [← hev_t.deriv_eq, ← hY, ← hk]
    exact hICF.eq hu ht

private lemma negAssoc_icf_dual_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ u ∈ I, curvature X u ≠ 0) :
    (IsSelfSimilarInverseCurvatureFlowSol X I ↔
      IsSelfSimilarCurvatureFlowSol (fun u ↦ -assocCurve X u) I) ∧
    (IsSolitonInverseCurvatureFlowSol X I ↔
      IsSolitonCurvatureFlowSol (fun u ↦ -assocCurve X u) I) := by
  let W : ℝ → Fin 3 → ℝ := fun u ↦ -assocCurve X u
  have hW : IsSpacelikeCurveOn W I := isSpacelikeCurveOn_negAssoc hX hk
  have hkW : ∀ u ∈ I, curvature W u ≠ 0 := fun u hu ↦ by
    rw [negAssoc_curvature_eq_inv hX hk hu]; exact inv_ne_zero (hk u hu)
  have hWW : ∀ u ∈ I, -assocCurve W u = X u := fun u hu ↦ by
    rw [negAssoc_assocCurve_eq_neg hX hk hu, neg_neg]
  have fwd : ∀ {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13} {J : Set ℝ},
      IsOpen J → J.OrdConnected → (0 : ℝ) ∈ J →
      IsSelfSimilarEvolution Xhat f M X I J → IsInverseCurvatureFlow Xhat X I J →
      IsSelfSimilarEvolution (fun u t ↦ -assocCurve (fun v ↦ Xhat v t) u) (fun t ↦ (f t)⁻¹)
        M W I J ∧
      IsCurvatureFlow (fun u t ↦ -assocCurve (fun v ↦ Xhat v t) u) W I J := by
    intro Xhat f M J hJo hJord h0J hss hICF
    let What : ℝ → ℝ → Fin 3 → ℝ := fun u t ↦ -assocCurve (fun v ↦ Xhat v t) u
    have hss_W := isSelfSimilarEvolution_inv hX hss
    refine ⟨hss_W, ?_⟩
    have hdual : ∀ u ∈ I, ∀ t ∈ J, -assocCurve (fun v ↦ What v t) u = Xhat u t :=
      fun u hu t ht ↦ by
        have hsp := hICF.spacelike ht
        have hk_t : ∀ v ∈ I, curvature (fun w ↦ Xhat w t) v ≠ 0 :=
          fun v hv ↦ hICF.curvature_ne_zero hv ht
        rw [negAssoc_assocCurve_eq_neg hsp hk_t hu, neg_neg]
    have hYdiff_W : ∀ u ∈ I, ∀ t ∈ J,
        DifferentiableAt ℝ (fun τ ↦ assocCurve (fun v ↦ What v τ) u) t := fun u hu t ht ↦ by
      have hev : (fun τ ↦ assocCurve (fun v ↦ What v τ) u) =ᶠ[𝓝 t]
          fun τ ↦ -Xhat u τ := by
        filter_upwards [hJo.mem_nhds ht] with τ hτ
        exact neg_eq_iff_eq_neg.mp (hdual u hu τ hτ)
      exact (hICF.differentiableAt hu ht).fun_neg.congr_of_eventuallyEq hev
    have hrem := remark_c3t0 hX.isOpen hX.ordConnected hX.nonempty hJo hJord h0J
      (fun t ht ↦ isSpacelikeCurveOn_negAssoc (hICF.spacelike ht)
        (fun v hv ↦ hICF.curvature_ne_zero hv ht))
      (fun u hu ↦ by
        rw [hss_W.eq hu h0J, hss.f_zero, hss.M_zero, o13_one_apply, inv_one, one_smul])
      (fun u hu t ht ↦ by
        rw [negAssoc_curvature_eq_inv (hICF.spacelike ht)
          (fun v hv ↦ hICF.curvature_ne_zero hv ht) hu]
        exact inv_ne_zero (hICF.curvature_ne_zero hu ht))
      (fun u hu t ht ↦ differentiableAt_selfSimilar hJo hss_W hu ht) hYdiff_W
    exact hrem.mpr (isInverseCurvatureFlow_congr hX.isOpen hX.ordConnected hJo
      (fun u hu t ht ↦ (hdual u hu t ht).symm) (fun u hu ↦ (hWW u hu).symm) hICF)
  have bwd : ∀ {What : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {M : ℝ → O13} {J : Set ℝ},
      IsOpen J → J.OrdConnected → (0 : ℝ) ∈ J →
      IsSelfSimilarEvolution What f M W I J → IsCurvatureFlow What W I J →
      IsSelfSimilarEvolution (fun u t ↦ -assocCurve (fun v ↦ What v t) u) (fun t ↦ (f t)⁻¹)
        M X I J ∧
      IsInverseCurvatureFlow (fun u t ↦ -assocCurve (fun v ↦ What v t) u) X I J := by
    intro What f M J hJo hJord h0J hss_W hCF_W
    have hss_X := isSelfSimilarEvolution_inv hW hss_W
    have hss_X' : IsSelfSimilarEvolution (fun u t ↦ -assocCurve (fun v ↦ What v t) u)
        (fun t ↦ (f t)⁻¹) M X I J :=
      IsSelfSimilarEvolution.mk hss_X.contDiff_f (fun t ht ↦ hss_X.f_pos ht) hss_X.f_zero
        hss_X.contDiff_M (fun t ht ↦ hss_X.isPosIso_M ht) hss_X.M_zero
        fun u hu t ht ↦ by rw [hss_X.eq hu ht, hWW u hu]
    refine ⟨hss_X', ?_⟩
    have hXdiff_W : ∀ u ∈ I, ∀ t ∈ J, DifferentiableAt ℝ (What u) t :=
      fun u hu t ht ↦ differentiableAt_selfSimilar hJo hss_W hu ht
    have hYdiff_W : ∀ u ∈ I, ∀ t ∈ J,
        DifferentiableAt ℝ (fun τ ↦ assocCurve (fun v ↦ What v τ) u) t := fun u hu t ht ↦ by
      have hev : (fun τ ↦ assocCurve (fun v ↦ What v τ) u) =ᶠ[𝓝 t]
          fun τ ↦ -((f τ)⁻¹ • (M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)) := by
        filter_upwards [hJo.mem_nhds ht] with τ hτ
        exact neg_eq_iff_eq_neg.mp (hss_X'.eq hu hτ)
      have hev2 : (fun τ ↦ -assocCurve (fun v ↦ What v τ) u) =ᶠ[𝓝 t]
          fun τ ↦ (f τ)⁻¹ • (M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u) := by
        filter_upwards [hJo.mem_nhds ht] with τ hτ; exact hss_X'.eq hu hτ
      have hd1 : DifferentiableAt ℝ
          (fun τ ↦ (f τ)⁻¹ • (M τ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X u)) t :=
        (differentiableAt_selfSimilar hJo hss_X' hu ht).congr_of_eventuallyEq hev2.symm
      exact hd1.fun_neg.congr_of_eventuallyEq hev
    have hrem := remark_c3t0 hW.isOpen hW.ordConnected hW.nonempty hJo hJord h0J
      (fun t ht ↦ hCF_W.spacelike ht) (fun u hu ↦ hCF_W.init hu)
      (fun u hu t ht ↦ by
        obtain ⟨_, _, hkhat⟩ := prop_c3p1 hW hss_W hu ht
        rw [hkhat]
        exact div_ne_zero (hkW u hu) (pow_ne_zero 2 (hss_W.f_pos ht).ne'))
      hXdiff_W hYdiff_W
    exact isInverseCurvatureFlow_congr hW.isOpen hW.ordConnected hJo
      (fun _ _ _ _ ↦ rfl) hWW (hrem.mp hCF_W)
  rw [isSelfSimilarInverseCurvatureFlowSol_iff, isSelfSimilarCurvatureFlowSol_iff,
    isSolitonInverseCurvatureFlowSol_iff, isSolitonCurvatureFlowSol_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, Xhat, f, M, J, hJo, hJord, h0J, hss, hICF⟩
    obtain ⟨h1, h2⟩ := fwd hJo hJord h0J hss hICF
    exact ⟨hW, _, _, M, J, hJo, hJord, h0J, h1, h2⟩
  · rintro ⟨_, What, f, M, J, hJo, hJord, h0J, hss, hCF⟩
    obtain ⟨h1, h2⟩ := bwd hJo hJord h0J hss hCF
    exact ⟨hX, _, _, M, J, hJo, hJord, h0J, h1, h2⟩
  · rintro ⟨_, Xhat, M, J, hJo, hJord, h0J, hss, hICF⟩
    obtain ⟨h1, h2⟩ := fwd hJo hJord h0J hss hICF
    have h1' : IsSelfSimilarEvolution (fun u t ↦ -assocCurve (fun v ↦ Xhat v t) u)
        (fun _ ↦ 1) M W I J := by simpa using h1
    exact ⟨hW, _, M, J, hJo, hJord, h0J, h1', h2⟩
  · rintro ⟨_, What, M, J, hJo, hJord, h0J, hss, hCF⟩
    obtain ⟨h1, h2⟩ := bwd hJo hJord h0J hss hCF
    have h1' : IsSelfSimilarEvolution (fun u t ↦ -assocCurve (fun v ↦ What v t) u)
        (fun _ ↦ 1) M X I J := by simpa using h1
    exact ⟨hX, _, M, J, hJo, hJord, h0J, h1', h2⟩

/-- **Theorem `c3t3`** (`\label{c3t3}`, lines 202–210): a spacelike curve $X : I \to Q_+^2$ with
nonvanishing curvature $k(s) \neq 0$ is a self-similar solution to the ICF if and only if there
exist $v \in \mathbb{R}_1^3 \setminus \{0\}$ and $c \in \mathbb{R}$ such that
$c + \langle T(s), v \rangle = 1/k(s)$ for all $s \in I$ (generalizing the
arc-length-parametrized statement). In particular, $X$ is a soliton solution to the ICF whenever
$c = 0$. -/
theorem thm_c3t3 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hX : IsSpacelikeCurveOn X I)
    (hk : ∀ s ∈ I, curvature X s ≠ 0) :
    (IsSelfSimilarInverseCurvatureFlowSol X I ↔
      ∃ (v : Fin 3 → ℝ) (c : ℝ), v ≠ 0 ∧
        ∀ s ∈ I, (curvature X s)⁻¹ = c + minkowski3Inner (unitTangent X s) v) ∧
    (∀ {v : Fin 3 → ℝ}, v ≠ 0 →
      (∀ s ∈ I, (curvature X s)⁻¹ = minkowski3Inner (unitTangent X s) v) →
      IsSolitonInverseCurvatureFlowSol X I) := by
  let W : ℝ → Fin 3 → ℝ := fun u ↦ -assocCurve X u
  have hW : IsSpacelikeCurveOn W I := isSpacelikeCurveOn_negAssoc hX hk
  obtain ⟨σ, hσ, hTW⟩ := exists_const_negAssoc_tangent_sign hX hk
  have hσne : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨hdual_ss, hdual_sol⟩ := negAssoc_icf_dual_iff hX hk
  have hW_ss := (thm_c3t2 hW).1
  have hW_sol := thm_c3t2_soliton hW
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hICF
    obtain ⟨v, c, hv, hcurv⟩ := hW_ss.mp (hdual_ss.mp hICF)
    refine ⟨σ • v, c, smul_ne_zero hσne hv, fun s hs ↦ ?_⟩
    have h1 := hcurv s hs
    rw [negAssoc_curvature_eq_inv hX hk hs, hTW s hs, minkowski3Inner_smul_left,
      ← minkowski3Inner_smul_right] at h1
    exact h1
  · rintro ⟨v, c, hv, hcurv⟩
    apply hdual_ss.mpr
    apply hW_ss.mpr
    refine ⟨σ • v, c, smul_ne_zero hσne hv, fun s hs ↦ ?_⟩
    rw [negAssoc_curvature_eq_inv hX hk hs, hTW s hs, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, hcurv s hs]
    have hσsq : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
    rw [← mul_assoc, hσsq, one_mul]
  · intro v hv hcurv
    apply hdual_sol.mpr
    apply hW_sol.mpr
    refine ⟨σ • v, smul_ne_zero hσne hv, fun s hs ↦ ?_⟩
    rw [negAssoc_curvature_eq_inv hX hk hs, hTW s hs, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, hcurv s hs]
    have hσsq : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
    rw [← mul_assoc, hσsq, one_mul]

/-- **Soliton equivalence for Theorem `c3t3`**: a curve `X` with nonvanishing curvature is a
soliton solution to the ICF iff $1/k(s) = \langle T(s), v \rangle$ for some
$v \in \mathbb{R}_1^3 \setminus \{0\}$. -/
theorem thm_c3t3_soliton {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hX : IsSpacelikeCurveOn X I)
    (hk : ∀ s ∈ I, curvature X s ≠ 0) :
    IsSolitonInverseCurvatureFlowSol X I ↔
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ s ∈ I, (curvature X s)⁻¹ = minkowski3Inner (unitTangent X s) v := by
  let W : ℝ → Fin 3 → ℝ := fun u ↦ -assocCurve X u
  have hW : IsSpacelikeCurveOn W I := isSpacelikeCurveOn_negAssoc hX hk
  obtain ⟨σ, hσ, hTW⟩ := exists_const_negAssoc_tangent_sign hX hk
  have hσne : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨_, hdual_sol⟩ := negAssoc_icf_dual_iff hX hk
  rw [hdual_sol, thm_c3t2_soliton hW]
  constructor
  · rintro ⟨v, hv, hcurv⟩
    refine ⟨σ • v, smul_ne_zero hσne hv, fun s hs ↦ ?_⟩
    have h1 := hcurv s hs
    rw [negAssoc_curvature_eq_inv hX hk hs, hTW s hs, minkowski3Inner_smul_left,
      ← minkowski3Inner_smul_right] at h1
    exact h1
  · rintro ⟨v, hv, hcurv⟩
    refine ⟨σ • v, smul_ne_zero hσne hv, fun s hs ↦ ?_⟩
    rw [negAssoc_curvature_eq_inv hX hk hs, hTW s hs, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, hcurv s hs]
    have hσsq : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
    rw [← mul_assoc, hσsq, one_mul]

/-! ### 2. Trivial Conic Solutions (Section 1, lines 212–213) -/

private lemma planar_conic_selfSimilar_cf {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {k₀ : ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk : ∀ s ∈ I, curvature X s = k₀) :
    (∃ (v : Fin 3 → ℝ), v ≠ 0 ∧
      ∀ s ∈ I, curvature X s = k₀ + minkowski3Inner (unitTangent X s) v) ∧
    IsSelfSimilarCurvatureFlowSol X I := by
  obtain ⟨s₀, hs₀⟩ := hX.nonempty
  let w₀ : Fin 3 → ℝ := k₀ • X s₀ + assocCurve X s₀
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have h1 : minkowski3Inner (X s₀) w₀ = 1 := by
      dsimp only [w₀]
      rw [minkowski3Inner_add_right, minkowski3Inner_smul_right,
        (mem_posLightCone_iff.mp (hX.mem_posLightCone hs₀)).2.1,
        minkowski3Inner_X_assocCurve hX hs₀, mul_zero, zero_add]
    rw [h0, minkowski3Inner_zero_right] at h1
    norm_num at h1
  have hw_const : ∀ s ∈ I, k₀ • X s + assocCurve X s = w₀ := fun s hs ↦ by
    have hd : ∀ u ∈ I, HasDerivAt (fun t ↦ k₀ • X t + assocCurve X t) 0 u := fun u hu ↦ by
      have hx := (hX.hasDerivAt_X hu).const_smul k₀
      have hx_norm : deriv X u =
          Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) • unitTangent X u := by
        rw [unitTangent_def, smul_smul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hX.inner_deriv_pos hu)).ne', one_smul]
      have hx' : HasDerivAt (fun t ↦ k₀ • X t)
          ((Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) * k₀) •
            unitTangent X u) u := by
        refine hx.congr_deriv ?_
        conv_lhs => rw [hx_norm]
        rw [smul_smul, mul_comm k₀ _]
      have hy := hasDerivAt_assocCurve_of_isSpacelike hX hu
      rw [hk u hu] at hy
      exact (hx'.fun_add hy).congr_deriv (by rw [neg_smul, add_neg_cancel])
    exact hX.isOpen.is_const_of_deriv_eq_zero hX.ordConnected.isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).deriv) hs hs₀
  have heq : ∀ s ∈ I, curvature X s = k₀ + minkowski3Inner (unitTangent X s) w₀ := fun s hs ↦ by
    rw [← hw_const s hs, minkowski3Inner_add_right, minkowski3Inner_smul_right,
      minkowski3Inner_comm (unitTangent X s) (X s), minkowski3Inner_X_unitTangent hX hs,
      minkowski3Inner_comm (unitTangent X s) (assocCurve X s),
      minkowski3Inner_assocCurve_unitTangent hX hs, mul_zero, add_zero, add_zero, hk s hs]
  exact ⟨⟨w₀, hw₀_ne, heq⟩, (thm_c3t2 hX).1.mpr ⟨w₀, k₀, hw₀_ne, heq⟩⟩

/-- **Trivial solutions (`lines 212–213`)**: every parabola (`k ≡ 0`), ellipse (`k ≡ k₀ < 0`), and
hyperbola (`k ≡ k₀ > 0`) on $Q_+^2$ is a trivial self-similar solution to the CF (with $c = k$ and
$v \neq 0$ orthogonal to $T$), and every ellipse or hyperbola is a trivial self-similar solution to
the ICF (with $c = 1/k$). -/
theorem trivialSolutions_satisfy_eq2 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    (IsParabolaOn X I → IsSelfSimilarCurvatureFlowSol X I) ∧
    (IsEllipseOn X I →
      IsSelfSimilarCurvatureFlowSol X I ∧ IsSelfSimilarInverseCurvatureFlowSol X I) ∧
    (IsHyperbolaOn X I →
      IsSelfSimilarCurvatureFlowSol X I ∧ IsSelfSimilarInverseCurvatureFlowSol X I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hP
    obtain ⟨hX, hk⟩ := isParabolaOn_iff.mp hP
    exact (planar_conic_selfSimilar_cf hX hk).2
  · intro hE
    obtain ⟨hX, k₀, hk0, hk⟩ := isEllipseOn_iff.mp hE
    obtain ⟨⟨v, hv, hcf⟩, hssCF⟩ := planar_conic_selfSimilar_cf hX hk
    have hkne : ∀ s ∈ I, curvature X s ≠ 0 := fun s hs ↦ by rw [hk s hs]; exact hk0.ne
    have hssICF := (thm_c3t3 hX hkne).1.mpr ⟨v, k₀⁻¹, hv, fun s hs ↦ by
      have h1 := hcf s hs
      rw [hk s hs] at h1 ⊢
      have hT : minkowski3Inner (unitTangent X s) v = 0 := by linarith
      rw [hT, add_zero]⟩
    exact ⟨hssCF, hssICF⟩
  · intro hH
    obtain ⟨hX, k₀, hk0, hk⟩ := isHyperbolaOn_iff.mp hH
    obtain ⟨⟨v, hv, hcf⟩, hssCF⟩ := planar_conic_selfSimilar_cf hX hk
    have hkne : ∀ s ∈ I, curvature X s ≠ 0 := fun s hs ↦ by rw [hk s hs]; exact hk0.ne'
    have hssICF := (thm_c3t3 hX hkne).1.mpr ⟨v, k₀⁻¹, hv, fun s hs ↦ by
      have h1 := hcf s hs
      rw [hk s hs] at h1 ⊢
      have hT : minkowski3Inner (unitTangent X s) v = 0 := by linarith
      rw [hT, add_zero]⟩
    exact ⟨hssCF, hssICF⟩

end Papers.arxiv_2109_03677
