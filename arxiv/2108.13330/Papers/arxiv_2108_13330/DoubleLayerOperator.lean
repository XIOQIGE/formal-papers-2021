module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesBoundaryIntegral.LayerPotentials
public import Papers.arxiv_2108_13330.TestSurfaces

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2108_13330.ChartErrorIntegral
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Boundary Continuity and Convex $L^\infty$ Operator Bounds for Stokes Layer Potentials

This module establishes boundary regularity and operator bounds used in the Section 4.2
two-viscosity capillary interface Picard iteration (`Higher_regularization_revised.tex`):

- `continuousOn_stokesSingleLayerPotential_frontier` and
  `continuousOn_stokesDoubleLayerPotential_frontier`: boundary continuity on $\partial\Omega$ of
  the three-dimensional Stokes single-layer and double-layer potentials for continuous boundary
  densities on any bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$.
- `inner_sub_outwardNormal_nonpos_of_convex`: supporting-hyperplane sign
  $\langle x_0 - x, \nu_\Omega(x) \rangle \le 0$ for boundary points $x, x_0 \in \partial\Omega$ of
  any bounded $C^{2,0}$ convex domain $\Omega \subset \mathbb{R}^3$.
- `norm_stokesDoubleLayerPotential_le_of_convex`: unconditional $L^\infty(\partial\Omega)$ bound
  $\|\mathcal{D}_\Omega[v](x_0)\| \le \frac{3}{2} \sup_{\partial\Omega} \|v\|$ on bounded
  $C^{2,0}$ convex domains.
- `convex_unitSphereDomain`, `convex_ellipsoidDomain`, and `convex_standardEllipsoidDomain`:
  convexity of the Section 4 unit sphere and ellipsoid domains.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_13330

private lemma continuousOn_frontier_integral_of_inv_norm_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK_int : ∀ y ∈ frontier Ω, Integrable (K y) (euclideanSurfaceMeasure Ω))
    (hK_cont_y : ∀ y₀ ∈ frontier Ω, ∀ x ∈ frontier Ω, x ≠ y₀ →
      ContinuousWithinAt (fun y ↦ K y x) (frontier Ω) y₀)
    {C_K : ℝ} (hCK_nn : 0 ≤ C_K)
    (hK_bd : ∀ y ∈ frontier Ω, ∀ x ∈ frontier Ω, x ≠ y → |K y x| ≤ C_K / ‖y - x‖) :
    ContinuousOn (fun y ↦ ∫ x, K y x ∂(euclideanSurfaceMeasure Ω)) (frontier Ω) := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) :=
    hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, _, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, _, hcd, hbd, _, hmatch⟩ := hcharts y₀ hy₀
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let A : ℝ := Real.sqrt (1 + M ^ 2) * C_K * (2 * V₁ * 3)
  have hA_nn : 0 ≤ A := by positivity
  let η : ℝ := min (r₀ / 5) (ε / (4 * (A + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hAη_lt : A * η < ε / 3 := by
    have h1 : η ≤ ε / (4 * (A + 1)) := min_le_right _ _
    have h2 : A * η ≤ (A / (A + 1)) * (ε / 4) :=
      (mul_le_mul_of_nonneg_left h1 hA_nn).trans_eq (by field_simp)
    have h3 : A / (A + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h4 : (A / (A + 1)) * (ε / 4) < 1 * (ε / 4) :=
      mul_lt_mul_of_pos_right h3 (by positivity)
    linarith
  let S_near : Set (EuclideanSpace ℝ (Fin 3)) := ball y₀ (2 * η)
  let S_far : Set (EuclideanSpace ℝ (Fin 3)) := (ball y₀ (2 * η))ᶜ
  have hS_near_meas : MeasurableSet S_near := isOpen_ball.measurableSet
  have hnear_bd : ∀ y ∈ frontier Ω, y ∈ ball y₀ η →
      |∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)| < ε / 3 := by
    intro y hy hy_ball
    have hint_near : IntegrableOn (fun x ↦ |K y x|) S_near (euclideanSurfaceMeasure Ω) :=
      (hK_int y hy).abs.integrableOn
    have hnorm_le : |∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)| ≤
        ∫ x in S_near, |K y x| ∂(euclideanSurfaceMeasure Ω) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ K y x)
    let e := chartSplitIso3 C
    let S₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ | |C.profile ξ| < (2 * M + 2) * r₀}
    let S_sub : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ ∈ S₀ | e.symm (TauCeti.normalGraphEmbedding C.profile ξ) ∈ ball y₀ (2 * η)}
    have hcd2 : ContDiff ℝ (2 : ℕ) C.profile := hcd
    have hlip : LipschitzWith ⟨M, hM.le⟩ C.profile :=
      lipschitzWith_of_nnNorm_fderiv_le (hcd2.differentiable (by norm_num)) fun ξ ↦ by
        rw [← norm_toNNReal, ← norm_iteratedFDeriv_one]
        exact Real.toNNReal_le_iff_le_coe.mpr (hbd 1 (by norm_num) ξ)
    have hS_meas : MeasurableSet S_sub :=
      (isOpen_ball.measurableSet.inter
        ((isOpen_lt (continuous_abs.comp hcd2.continuous) continuous_const).measurableSet)).inter
        (isOpen_ball.preimage
          (e.symm.continuous.comp (hlip.normalGraphEmbedding).continuous)).measurableSet
    have hto_fn : ∀ ξ, C.toCoord (e.symm (TauCeti.normalGraphEmbedding C.profile ξ)) =
        @euclideanSplitJoin 3 ξ (C.profile ξ) := fun ξ ↦ by
      rw [chartSplitIso3_symm_apply, C.toCoord_fromCoord, normalGraphEmbedding_eq3]; rfl
    have htang_sub : ∀ u v : EuclideanSpace ℝ (Fin 3),
        tangentialCoord (u - v) = tangentialCoord u - tangentialCoord v := fun u v ↦ by
      conv_lhs =>
        rw [← euclideanSplitJoin_tangentialCoord_verticalCoord u,
          ← euclideanSplitJoin_tangentialCoord_verticalCoord v,
          ← euclideanSplitJoin_sub, tangentialCoord_euclideanSplitJoin]
    have hset_eq : frontier Ω ∩ ball y₀ (2 * η) =
        e.symm '' (TauCeti.normalGraphEmbedding C.profile '' S_sub) := by
      have h2η_r0 : 2 * η ≤ r₀ := by
        have h1 : η ≤ r₀ / 5 := min_le_left _ _
        linarith
      have hfr_r0 := C.inter_ball_frontier_eq hmatch hr₀ hM.le
      ext x; constructor
      · rintro ⟨hx_fr, hx_2η⟩
        have hxbC : x ∈ ball C.center r₀ := by
          rw [hcent]; exact ball_subset_ball h2η_r0 hx_2η
        have hx_r0 : x ∈ ball C.center r₀ ∩ frontier Ω := ⟨hxbC, hx_fr⟩
        rw [hfr_r0, mem_ofPred_eq] at hx_r0
        have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxbC
        refine ⟨e x, ⟨tangentialCoord (C.toCoord x), ⟨?_, ?_⟩, ?_⟩, e.symm_apply_apply x⟩
        · rw [mem_ofPred_eq, mem_ball_zero_iff, ← hx_r0.2]; exact mem_boundaryCylinder.mp hcyl
        · dsimp only [e]
          rw [normalGraphEmbedding_eq3, ← hx_r0.2, ← chartSplitIso3_apply,
            (chartSplitIso3 C).symm_apply_apply]
          exact hx_2η
        · rw [chartSplitIso3_apply, hx_r0.2, normalGraphEmbedding_eq3]
      · rintro ⟨w, ⟨ξ, hξ, rfl⟩, rfl⟩
        rcases mem_ofPred_eq.mp hξ with ⟨hξ0, hx_2η⟩
        have hxbC : e.symm (TauCeti.normalGraphEmbedding C.profile ξ) ∈ ball C.center r₀ := by
          rw [hcent]; exact ball_subset_ball h2η_r0 hx_2η
        have hm : e.symm (TauCeti.normalGraphEmbedding C.profile ξ) ∈
            ball C.center r₀ ∩ frontier Ω := by
          rw [hfr_r0, mem_ofPred_eq]
          exact ⟨hxbC, by rw [hto_fn, verticalCoord_euclideanSplitJoin (by norm_num),
            tangentialCoord_euclideanSplitJoin]⟩
        exact ⟨hm.2, hx_2η⟩
    let ξy : EuclideanSpace ℝ (Fin 2) := tangentialCoord (C.toCoord y)
    have hsub_ball : S_sub ⊆ ball ξy (3 * η) := by
      intro ξ hξ
      rcases mem_ofPred_eq.mp hξ with ⟨_, hx_2η⟩
      set x := e.symm (TauCeti.normalGraphEmbedding C.profile ξ)
      have hdx : dist y x < 3 * η := by
        calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle y y₀ x
          _ < η + 2 * η := add_lt_add (mem_ball.mp hy_ball) (mem_ball'.mp hx_2η)
          _ = 3 * η := by ring
      have htang_le : ‖ξy - ξ‖ ≤ ‖y - x‖ := by
        have h1 : tangentialCoord (C.toCoord y - C.toCoord x) = ξy - ξ := by
          rw [htang_sub, hto_fn, tangentialCoord_euclideanSplitJoin]
        have h2 : C.toCoord y - C.toCoord x = C.rotation (y - x) := by
          rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply,
            ← map_sub, sub_sub_sub_cancel_right]
        rw [← h1]
        exact (norm_tangentialCoord_le _).trans_eq (by rw [h2, C.rotation.norm_map])
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact htang_le.trans_lt (by simpa [dist_eq_norm] using hdx)
    have hμ_eq_near : ∫ x in S_near, |K y x| ∂(euclideanSurfaceMeasure Ω) =
        ∫ x in frontier Ω ∩ ball y₀ (2 * η), |K y x| ∂μHE[2] := by
      rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict hS_near_meas,
        inter_comm S_near (frontier Ω), show (3 : ℕ) - 1 = 2 by norm_num]
    have hmp_surf : MeasurePreserving e.symm μHE[2] μHE[2] :=
      e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2
    have himg_eq : ∫ x in frontier Ω ∩ ball y₀ (2 * η), |K y x| ∂μHE[2] =
        ∫ ξ in S_sub, Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) •
          |(K y ∘ e.symm) (TauCeti.normalGraphEmbedding C.profile ξ)| := by
      rw [hset_eq]
      rw [hmp_surf.setIntegral_image_emb e.symm.toHomeomorph.measurableEmbedding]
      have hfr2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hμ2 : (μHE[2] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
          μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] := by rw [hfr2]
      rw [hμ2,
        TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
          hS_meas (fun ξ _ ↦ (hcd2.differentiable (by norm_num)) ξ)]
      rfl
    have hint_S_sub : IntegrableOn
        (fun ξ ↦ Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) •
          |(K y ∘ e.symm) (TauCeti.normalGraphEmbedding C.profile ξ)|) S_sub volume := by
      have hint_img : IntegrableOn (fun x ↦ |K y x|) (frontier Ω ∩ ball y₀ (2 * η)) μHE[2] := by
        rw [IntegrableOn, ← show (3 : ℕ) - 1 = 2 by norm_num, inter_comm,
          ← Measure.restrict_restrict hS_near_meas, ← euclideanSurfaceMeasure_def]
        exact hint_near
      rw [hset_eq] at hint_img
      change IntegrableOn (fun x ↦ |K y x|)
        (⇑e.symm '' (TauCeti.normalGraphEmbedding C.profile '' S_sub)) μHE[2] at hint_img
      rw [hmp_surf.integrableOn_image e.symm.toHomeomorph.measurableEmbedding] at hint_img
      have hfr2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hμ2 : (μHE[2] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
          μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] := by rw [hfr2]
      rw [hμ2,
  TauCeti.integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
        hS_meas (fun ξ _ ↦ (hcd2.differentiable (by norm_num)) ξ)] at hint_img
      exact hint_img
    have hdom_ball : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          (Real.sqrt (1 + M ^ 2) * C_K) * ‖ξy - ξ‖ ^ (-1 : ℝ))
        (ball ξy (3 * η)) volume :=
      (TauCeti.integrableOn_norm_sub_rpow_ball
        (by norm_num : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < -1) ξy).const_mul _
    have hmono : ∫ ξ in S_sub, Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) •
          |(K y ∘ e.symm) (TauCeti.normalGraphEmbedding C.profile ξ)| ≤
        ∫ ξ in ball ξy (3 * η),
          (Real.sqrt (1 + M ^ 2) * C_K) * ‖ξy - ξ‖ ^ (-1 : ℝ) := by
      have hmono_ae :
          ∫ ξ in S_sub, Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) •
            |(K y ∘ e.symm) (TauCeti.normalGraphEmbedding C.profile ξ)| ≤
          ∫ ξ in S_sub, (Real.sqrt (1 + M ^ 2) * C_K) * ‖ξy - ξ‖ ^ (-1 : ℝ) := by
        refine setIntegral_mono_ae_restrict hint_S_sub (hdom_ball.mono_set hsub_ball) ?_
        change ∀ᵐ ξ ∂volume.restrict S_sub, _
        rw [ae_restrict_iff' hS_meas]
        have hne_y : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2) ∂volume, ξ ≠ ξy := by
          rw [ae_iff]; simp
        filter_upwards [hne_y] with ξ hξ_ne hξS
        set x := e.symm (TauCeti.normalGraphEmbedding C.profile ξ)
        have hx_mem : x ∈ frontier Ω ∩ ball y₀ (2 * η) := by
          rw [hset_eq]; exact ⟨_, ⟨ξ, hξS, rfl⟩, rfl⟩
        have htang_le : ‖ξy - ξ‖ ≤ ‖y - x‖ := by
          have h1 : tangentialCoord (C.toCoord y - C.toCoord x) = ξy - ξ := by
            rw [htang_sub, hto_fn, tangentialCoord_euclideanSplitJoin]
          have h2 : C.toCoord y - C.toCoord x = C.rotation (y - x) := by
            rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply,
              ← map_sub, sub_sub_sub_cancel_right]
          rw [← h1]
          exact (norm_tangentialCoord_le _).trans_eq (by rw [h2, C.rotation.norm_map])
        have hxy : x ≠ y := fun h ↦ hξ_ne (by
          have h0 : ‖ξy - ξ‖ = 0 := le_antisymm (htang_le.trans_eq (by simp [h])) (norm_nonneg _)
          exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm)
        have hsqrt_le : Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) ≤ Real.sqrt (1 + M ^ 2) :=
          Real.sqrt_le_sqrt (by
            have hfd_le : ‖fderiv ℝ C.profile ξ‖ ≤ M := by
              rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by norm_num) ξ
            gcongr)
        have hg_le : |K y x| ≤ C_K * ‖ξy - ξ‖ ^ (-1 : ℝ) := by
          refine (hK_bd y hy x hx_mem.1 hxy).trans ?_
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hCK_nn (norm_pos_iff.mpr (sub_ne_zero.mpr hξ_ne.symm))
            htang_le
        change Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) * |K y x| ≤
          (Real.sqrt (1 + M ^ 2) * C_K) * ‖ξy - ξ‖ ^ (-1 : ℝ)
        rw [mul_assoc]
        exact mul_le_mul hsqrt_le hg_le (abs_nonneg _) (Real.sqrt_nonneg _)
      refine hmono_ae.trans (setIntegral_mono_set hdom_ball ?_
        (Eventually.of_forall fun _ h ↦ hsub_ball h))
      exact Eventually.of_forall fun ξ ↦ by positivity
    have hball_eval : ∫ ξ in ball ξy (3 * η),
        (Real.sqrt (1 + M ^ 2) * C_K) * ‖ξy - ξ‖ ^ (-1 : ℝ) = A * η := by
      rw [integral_const_mul,
        TauCeti.integral_norm_sub_rpow_ball
          (by norm_num : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < -1)
          (by positivity : 0 ≤ 3 * η) ξy]
      have hfr2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
      rw [hfr2, show (2 : ℝ) + (-1 : ℝ) = 1 by norm_num, Real.rpow_one, div_one]
      dsimp only [A, V₁]; ring
    calc |∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)|
        ≤ ∫ x in S_near, |K y x| ∂(euclideanSurfaceMeasure Ω) := hnorm_le
      _ = ∫ ξ in S_sub, Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) •
            |(K y ∘ e.symm) (TauCeti.normalGraphEmbedding C.profile ξ)| := by
          rw [hμ_eq_near, himg_eq]
      _ ≤ A * η := hmono.trans_eq hball_eval
      _ < ε / 3 := hAη_lt
  have hfar_tendsto : Tendsto (fun y ↦ ∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω))
      (nhdsWithin y₀ (frontier Ω))
      (𝓝 (∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω))) := by
    let μ_far : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (euclideanSurfaceMeasure Ω).restrict S_far
    have hF_meas : ∀ᶠ y in nhdsWithin y₀ (frontier Ω),
        AEStronglyMeasurable (K y) μ_far := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hK_int y hy).aestronglyMeasurable.restrict
    have hbound : ∀ᶠ y in nhdsWithin y₀ (frontier Ω),
        ∀ᵐ x ∂μ_far, ‖K y x‖ ≤ C_K / η := by
      have hmem_ball : frontier Ω ∩ ball y₀ η ∈ nhdsWithin y₀ (frontier Ω) :=
        inter_mem_nhdsWithin (frontier Ω) (isOpen_ball.mem_nhds (mem_ball_self hη_pos))
      filter_upwards [hmem_ball] with y ⟨hy_fr, hy_ball⟩
      dsimp only [μ_far]
      rw [ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet]
      refine ae_iff.mpr ?_
      have hsub_null : {a | ¬(a ∈ S_far → ‖K y a‖ ≤ C_K / η)} ⊆ (frontier Ω)ᶜ := by
        intro x hx hx_fr
        apply hx
        intro hx_far
        have hx_ge : 2 * η ≤ dist y₀ x := by
          simpa [S_far, mem_compl_iff, mem_ball', dist_comm, not_lt] using hx_far
        have hy_lt : dist y₀ y < η := mem_ball'.mp hy_ball
        have hyx_ge : η ≤ ‖y - x‖ := by
          have htri := dist_triangle y₀ y x
          have h1 : η ≤ dist y x := by linarith
          simpa [dist_eq_norm] using h1
        have hne : x ≠ y := fun h ↦ by
          rw [h, sub_self, norm_zero] at hyx_ge; linarith
        rw [Real.norm_eq_abs]
        exact (hK_bd y hy_fr x hx_fr hne).trans (div_le_div_of_nonneg_left hCK_nn hη_pos hyx_ge)
      have hnull_fr : (euclideanSurfaceMeasure Ω) (frontier Ω)ᶜ = 0 := by
        rw [euclideanSurfaceMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet]
        simp
      exact measure_mono_null hsub_null hnull_fr
    have hlim : ∀ᵐ x ∂μ_far,
        Tendsto (fun y ↦ K y x) (nhdsWithin y₀ (frontier Ω)) (𝓝 (K y₀ x)) := by
      dsimp only [μ_far]
      rw [ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet]
      have hnull_fr : (euclideanSurfaceMeasure Ω) (frontier Ω)ᶜ = 0 := by
        rw [euclideanSurfaceMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet]
        simp
      filter_upwards [ae_iff.mpr hnull_fr] with x hx_fr hx_far
      have hx_ge : 2 * η ≤ dist y₀ x := by
        simpa [S_far, mem_compl_iff, mem_ball', dist_comm, not_lt] using hx_far
      have hne : x ≠ y₀ := fun h ↦ by rw [h, dist_self] at hx_ge; linarith
      exact (hK_cont_y y₀ hy₀ x hx_fr hne).tendsto
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C_K / η) hF_meas hbound (integrable_const (C_K / η)) hlim
  rw [Metric.tendsto_nhds] at hfar_tendsto
  have hfar_ev := hfar_tendsto (ε / 3) (by positivity)
  have hball_ev : ∀ᶠ y in nhdsWithin y₀ (frontier Ω), y ∈ ball y₀ η :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hη_pos))
  have hev := (hfar_ev.and (hball_ev.and self_mem_nhdsWithin))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ_pos, hδ_sub⟩
  refine ⟨δ, hδ_pos, fun y hy_fr hy_dist ↦ ?_⟩
  rcases hδ_sub ⟨hy_dist, hy_fr⟩ with ⟨hfar_dist, hy_ball, _⟩
  have hsplit_y : ∫ x, K y x ∂(euclideanSurfaceMeasure Ω) =
      (∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)) +
        ∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω) := by
    simpa [S_near, S_far] using
      (integral_add_compl hS_near_meas (hK_int y hy_fr)).symm
  have hsplit_y₀ : ∫ x, K y₀ x ∂(euclideanSurfaceMeasure Ω) =
      (∫ x in S_near, K y₀ x ∂(euclideanSurfaceMeasure Ω)) +
        ∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω) := by
    simpa [S_near, S_far] using
      (integral_add_compl hS_near_meas (hK_int y₀ hy₀)).symm
  have hnear_y := hnear_bd y hy_fr hy_ball
  have hnear_y₀ := hnear_bd y₀ hy₀ (mem_ball_self hη_pos)
  rw [Real.dist_eq, hsplit_y, hsplit_y₀]
  have hdiff_eq :
      ((∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)) +
          ∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω)) -
        ((∫ x in S_near, K y₀ x ∂(euclideanSurfaceMeasure Ω)) +
          ∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω)) =
      (∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)) -
        (∫ x in S_near, K y₀ x ∂(euclideanSurfaceMeasure Ω)) +
        ((∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω)) -
          ∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω)) := by ring
  rw [hdiff_eq]
  have hfar_abs :
      |(∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω)) -
        ∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω)| < ε / 3 := by
    simpa [Real.dist_eq] using hfar_dist
  calc |(∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)) -
          (∫ x in S_near, K y₀ x ∂(euclideanSurfaceMeasure Ω)) +
          ((∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω)) -
            ∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω))|
      ≤ |(∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)) -
          (∫ x in S_near, K y₀ x ∂(euclideanSurfaceMeasure Ω))| +
        |(∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω)) -
          ∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω)| := abs_add_le _ _
    _ ≤ (|∫ x in S_near, K y x ∂(euclideanSurfaceMeasure Ω)| +
          |∫ x in S_near, K y₀ x ∂(euclideanSurfaceMeasure Ω)|) +
        |(∫ x in S_far, K y x ∂(euclideanSurfaceMeasure Ω)) -
          ∫ x in S_far, K y₀ x ∂(euclideanSurfaceMeasure Ω)| := by
          gcongr; exact abs_sub _ _
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-- Boundary continuity of `stokesSingleLayerPotential Ω f` on $\partial\Omega$ for any bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$ and continuous boundary density
$f \in C^0(\partial\Omega, \mathbb{R}^3)$. -/
theorem continuousOn_stokesSingleLayerPotential_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (frontier Ω)) :
    ContinuousOn (stokesSingleLayerPotential Ω f) (frontier Ω) := by
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcoord : ∀ i : Fin 3, ContinuousOn
      (fun y ↦ (stokesSingleLayerPotential Ω f y).ofLp i) (frontier Ω) := by
    intro i
    simp_rw [stokesSingleLayerPotential_ofLp_apply]
    refine continuousOn_const.mul ?_
    have hterm : ∀ j : Fin 3, ContinuousOn
        (fun y ↦ ∫ x, stokesletMatrix y x i j * (f x).ofLp j ∂(euclideanSurfaceMeasure Ω))
        (frontier Ω) := fun j ↦ by
      have hfj : ContinuousOn (fun x ↦ (f x).ofLp j) (frontier Ω) :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hf
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hfj
      let B₀ : ℝ := max B 0
      refine continuousOn_frontier_integral_of_inv_norm_bound hΩ
        (fun y _ ↦ integrable_stokesSingleLayer_mul hΩ hf y i j) ?_ (by positivity : 0 ≤ 2 * B₀) ?_
      · intro y₀ _ x _ hxy
        have hyx : y₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have hc_sub : ContinuousAt (fun y ↦ y - x) y₀ :=
          (continuous_id.sub continuous_const).continuousAt
        have hc_norm : ContinuousAt (fun y ↦ ‖y - x‖) y₀ :=
          continuous_norm.continuousAt.comp hc_sub
        let pi_i := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        let pi_j := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        have heq : (fun y ↦ stokesletMatrix y x i j) =
            (fun y ↦ (if i = j then (1 : ℝ) else 0) / ‖y - x‖ +
              ((y - x).ofLp i * (y - x).ofLp j) / ‖y - x‖ ^ 3) :=
          funext fun y ↦ stokesletMatrix_def y x i j
        have hcont_mat : ContinuousAt (fun y ↦ stokesletMatrix y x i j) y₀ := by
          rw [heq]
          exact (continuousAt_const.div hc_norm (norm_ne_zero_iff.mpr hyx)).add
            (((pi_i.continuous.continuousAt.comp hc_sub).mul
              (pi_j.continuous.continuousAt.comp hc_sub)).div
              (hc_norm.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hyx)))
        exact (hcont_mat.mul continuousAt_const).continuousWithinAt
      · intro y _ x hx hxy
        rw [abs_mul]
        calc |stokesletMatrix y x i j| * |(f x).ofLp j|
            ≤ (2 / ‖y - x‖) * B₀ := mul_le_mul (abs_stokesletMatrix_le hxy i j)
                ((hB x hx).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
          _ = 2 * B₀ / ‖y - x‖ := by ring
    have hsum : (fun y ↦ ∫ x, ∑ j : Fin 3,
          stokesletMatrix y x i j * (f x).ofLp j ∂(euclideanSurfaceMeasure Ω)) =
        fun y ↦ ∑ j : Fin 3,
          ∫ x, stokesletMatrix y x i j * (f x).ofLp j ∂(euclideanSurfaceMeasure Ω) := by
      ext y
      simp only [Fin.sum_univ_three]
      have h0 := integrable_stokesSingleLayer_mul hΩ hf y i 0
      have h1 := integrable_stokesSingleLayer_mul hΩ hf y i 1
      have h2 := integrable_stokesSingleLayer_mul hΩ hf y i 2
      exact (integral_add (h0.add h1) h2).trans (congrArg (· + _) (integral_add h0 h1))
    rw [hsum]
    simp only [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr hcoord)

/-- Boundary continuity of `stokesDoubleLayerPotential Ω q` on $\partial\Omega$ for any bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$ and continuous boundary density
$q \in C^0(\partial\Omega, \mathbb{R}^3)$. -/
theorem continuousOn_stokesDoubleLayerPotential_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω)) :
    ContinuousOn (stokesDoubleLayerPotential Ω q) (frontier Ω) := by
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C_ch, hCch_nn, hCch⟩ := hΩ.exists_normal_chord_and_lipschitz_bound
  have hcoord : ∀ i : Fin 3, ContinuousOn
      (fun y ↦ (stokesDoubleLayerPotential Ω q y).ofLp i) (frontier Ω) := by
    intro i
    simp_rw [stokesDoubleLayerPotential_ofLp_apply]
    refine continuousOn_const.mul ?_
    have hterm : ∀ j : Fin 3, ContinuousOn
        (fun y ↦ ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
          ∂(euclideanSurfaceMeasure Ω)) (frontier Ω) := fun j ↦ by
      have hqj : ContinuousOn (fun x ↦ (q x).ofLp j) (frontier Ω) :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hq
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hqj
      let B₀ : ℝ := max B 0
      refine continuousOn_frontier_integral_of_inv_norm_bound hΩ
        (fun y _ ↦ integrable_stokesDoubleLayer_mul hΩ hq y i j) ?_
        (by positivity : 0 ≤ (6 * C_ch) * B₀) ?_
      · intro y₀ _ x _ hxy
        have hyx : y₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have hc_sub : ContinuousAt (fun y ↦ y - x) y₀ :=
          (continuous_id.sub continuous_const).continuousAt
        have hc_norm : ContinuousAt (fun y ↦ ‖y - x‖) y₀ :=
          continuous_norm.continuousAt.comp hc_sub
        let pi_i := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        let pi_j := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        have hcol_cont : ContinuousAt (fun y ↦ stressletColVec y i j x) y₀ := by
          rw [show (fun y ↦ stressletColVec y i j x) =
              fun y ↦ (-6 * (y - x).ofLp i * (y - x).ofLp j / ‖y - x‖ ^ 5) • (y - x) from
            funext fun y ↦ stressletColVec_eq_smul y i j x]
          have hnum : ContinuousAt (fun y ↦ -6 * (y - x).ofLp i * (y - x).ofLp j) y₀ :=
            (continuousAt_const.mul (pi_i.continuous.continuousAt.comp hc_sub)).mul
              (pi_j.continuous.continuousAt.comp hc_sub)
          exact (hnum.div (hc_norm.pow 5) (pow_ne_zero 5 (norm_ne_zero_iff.mpr hyx))).smul hc_sub
        exact ((hcol_cont.inner continuousAt_const).mul continuousAt_const).continuousWithinAt
      · intro y hy x hx hxy
        have hch := (hCch y hy x hx).1
        have hcol_abs : |⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ| ≤
            (6 * C_ch) / ‖y - x‖ := by
          have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
          have hinner_eq : ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ =
              (-6 * (y - x).ofLp i * (y - x).ofLp j / ‖y - x‖ ^ 5) *
                ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ := by
            rw [stressletColVec_eq_smul, real_inner_smul_left]
          have hi_le : |(y - x).ofLp i| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
          have hj_le : |(y - x).ofLp j| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) j
          rw [hinner_eq, abs_mul, abs_div, abs_pow, abs_of_nonneg (norm_nonneg _), abs_mul,
            abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          have hprod : 6 * |(y - x).ofLp i| * |(y - x).ofLp j| *
              |⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ| ≤
              6 * ‖y - x‖ * ‖y - x‖ * (C_ch * ‖x - y‖ ^ 2) := by
            gcongr
          rw [norm_sub_rev x y] at hprod
          calc 6 * |(y - x).ofLp i| * |(y - x).ofLp j| / ‖y - x‖ ^ 5 *
                |⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ|
              = (6 * |(y - x).ofLp i| * |(y - x).ofLp j| *
                  |⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ|) / ‖y - x‖ ^ 5 := by ring
            _ ≤ (6 * ‖y - x‖ * ‖y - x‖ * (C_ch * ‖y - x‖ ^ 2)) / ‖y - x‖ ^ 5 :=
                div_le_div_of_nonneg_right hprod (by positivity)
            _ = (6 * C_ch) / ‖y - x‖ := by field_simp
        rw [abs_mul]
        calc |⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ| * |(q x).ofLp j|
            ≤ ((6 * C_ch) / ‖y - x‖) * B₀ := mul_le_mul hcol_abs
                ((hB x hx).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
          _ = (6 * C_ch) * B₀ / ‖y - x‖ := by ring
    have hsum : (fun y ↦ ∫ x, ∑ j : Fin 3,
          ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
          ∂(euclideanSurfaceMeasure Ω)) =
        fun y ↦ ∑ j : Fin 3,
          ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
            ∂(euclideanSurfaceMeasure Ω) := by
      ext y
      simp only [Fin.sum_univ_three]
      have h0 := integrable_stokesDoubleLayer_mul hΩ hq y i 0
      have h1 := integrable_stokesDoubleLayer_mul hΩ hq y i 1
      have h2 := integrable_stokesDoubleLayer_mul hΩ hq y i 2
      exact (integral_add (h0.add h1) h2).trans (congrArg (· + _) (integral_add h0 h1))
    rw [hsum]
    simp only [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr hcoord)

/-- On any bounded $C^{2,0}$ convex domain $\Omega \subset \mathbb{R}^3$, every chord between
boundary points $x, x_0 \in \partial\Omega$ satisfies
$\langle x_0 - x, \nu_\Omega(x) \rangle \le 0$. -/
theorem inner_sub_outwardNormal_nonpos_of_convex
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconv : Convex ℝ Ω) {x₀ x : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ frontier Ω) (hx : x ∈ frontier Ω) :
    ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ ≤ 0 := by
  have hz_nonpos : ∀ z ∈ Ω, ⟪z - x, domainOutwardUnitNormal Ω x⟫_ℝ ≤ 0 := by
    intro z hz
    obtain ⟨Q, r₀, M, ψ, hr₀, hM, hψ_cd, hψ0, hfd0, _, hQν, _, hmatch⟩ :=
      hΩ.exists_tangent_aligned_chart hx
    let C : BoundaryGraphChart 3 := { center := x, rotation := Q, profile := ψ }
    rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hC_Ω, _⟩
    have hzx_ray : ∀ t ∈ Ioo (0 : ℝ) 1, x + t • (z - x) ∈ Ω := by
      intro t ht
      have hopen : ∃ ε > 0, ball z ε ⊆ Ω := Metric.isOpen_iff.mp hΩ.isOpen z hz
      rcases hopen with ⟨ε, hε, hball⟩
      have hx_cl : x ∈ closure Ω := frontier_subset_closure hx
      have hpos_ratio : 0 < t / (1 - t) := div_pos ht.1 (sub_pos.mpr ht.2)
      let δ : ℝ := (t / (1 - t)) * ε
      have hδ : 0 < δ := mul_pos hpos_ratio hε
      rcases Metric.mem_closure_iff.mp hx_cl δ hδ with ⟨x', hx', hxx'⟩
      let w : EuclideanSpace ℝ (Fin 3) := z + ((1 - t) / t) • (x - x')
      have hw_ball : w ∈ ball z ε := by
        rw [mem_ball, dist_eq_norm, show w - z = ((1 - t) / t) • (x - x') by dsimp [w]; abel,
          norm_smul, Real.norm_eq_abs]
        have hpos : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht.2) ht.1
        rw [abs_of_pos hpos]
        have hlt : ‖x - x'‖ < δ := by simpa [dist_eq_norm] using hxx'
        calc ((1 - t) / t) * ‖x - x'‖
            < ((1 - t) / t) * δ := mul_lt_mul_of_pos_left hlt hpos
          _ = ε := by dsimp [δ]; field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']
      have hwΩ : w ∈ Ω := hball hw_ball
      have hcomb : (1 - t) • x' + t • w ∈ Ω :=
        hconv hx' hwΩ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      have heq : (1 - t) • x' + t • w = x + t • (z - x) := by
        dsimp only [w]
        rw [smul_add, smul_smul]
        have hmul : t * ((1 - t) / t) = 1 - t := mul_div_cancel₀ (1 - t) ht.1.ne'
        rw [hmul, smul_sub, smul_sub, sub_smul 1 t x, one_smul]
        abel
      rwa [← heq]
    let u : EuclideanSpace ℝ (Fin 3) := Q (z - x)
    let u' : EuclideanSpace ℝ (Fin 2) := tangentialCoord u
    let u₃ : ℝ := verticalCoord u
    have hu_cont : Continuous (fun t : ℝ ↦ t • u) := continuous_id.smul continuous_const
    have hcyl_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t • u ∈ boundaryCylinder 3 r₀ M := by
      refine nhdsWithin_le_nhds (hu_cont.continuousAt.preimage_mem_nhds ?_)
      rw [zero_smul]
      refine (isOpen_boundaryCylinder (by norm_num : 0 < 3) r₀ M).mem_nhds ?_
      rw [mem_boundaryCylinder, ← euclideanSplitJoin_zero_zero (d := 3),
        tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin (by norm_num),
        norm_zero, abs_zero]
      exact ⟨hr₀, by positivity⟩
    have hray_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (z - x) ∈ Ω := by
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
      filter_upwards [hIoo] with t ht
      exact hzx_ray t ht
    have htang_smul : ∀ c : ℝ, ∀ w : EuclideanSpace ℝ (Fin 3),
        tangentialCoord (c • w) = c • tangentialCoord w := fun c w ↦ by
      conv_lhs =>
        rw [← euclideanSplitJoin_tangentialCoord_verticalCoord w,
          ← euclideanSplitJoin_smul, tangentialCoord_euclideanSplitJoin]
    have hvert_smul : ∀ c : ℝ, ∀ w : EuclideanSpace ℝ (Fin 3),
        verticalCoord (c • w) = c * verticalCoord w := fun c w ↦ by
      conv_lhs =>
        rw [← euclideanSplitJoin_tangentialCoord_verticalCoord w,
          ← euclideanSplitJoin_smul, verticalCoord_euclideanSplitJoin (by norm_num)]
    have hineq_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * ψ (t • u') < u₃ := by
      filter_upwards [hcyl_ev, hray_ev, self_mem_nhdsWithin] with t hcyl hmem (ht : 0 < t)
      have hto : C.toCoord (x + t • (z - x)) = t • u := by
        rw [BoundaryGraphChart.toCoord_apply]; simp [C, u]
      have hmem_im : t • u ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M :=
        ⟨⟨x + t • (z - x), hmem, hto⟩, hcyl⟩
      rw [hC_Ω] at hmem_im
      have hvert : ψ (tangentialCoord (t • u)) < verticalCoord (t • u) := hmem_im.2
      rw [htang_smul, hvert_smul] at hvert
      change ψ (t • u') < t * u₃ at hvert
      rw [inv_mul_lt_iff₀ ht]
      simpa [mul_comm] using hvert
    have hderiv_psi : HasDerivAt (fun t : ℝ ↦ ψ (t • u')) 0 0 := by
      have hfd_psi : HasFDerivAt ψ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (0 : EuclideanSpace ℝ (Fin 2)) :=
        hfd0 ▸ (hψ_cd.differentiable (by simp) 0).hasFDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ t • u') u' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u')
      convert hfd_psi.comp_hasDerivAt_of_eq (0 : ℝ) hlin (zero_smul ℝ u').symm
      simp
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ψ (t • u')) (𝓝[>] 0) (𝓝 0) := by
      have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ (mem_Ioi.mp ht).ne'
      have hslope := hderiv_psi.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
      simpa [slope_def_field, div_eq_inv_mul, hψ0] using hslope
    have hu₃_nonneg : 0 ≤ u₃ := le_of_tendsto htend (hineq_ev.mono fun _ h ↦ h.le)
    have hinner_eq : ⟪z - x, domainOutwardUnitNormal Ω x⟫_ℝ = -u₃ := by
      rw [← Q.inner_map_map (z - x) (domainOutwardUnitNormal Ω x), hQν]
      change ⟪u, @euclideanSplitJoin 3 0 (-1)⟫_ℝ = -u₃
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord u,
        inner_euclideanSplitJoin_of_pos (by norm_num : 0 < 3)]
      change ⟪u', 0⟫_ℝ + u₃ * (-1) = -u₃
      simp
    linarith
  have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  have hcont : Continuous (fun z ↦ ⟪z - x, domainOutwardUnitNormal Ω x⟫_ℝ) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hcl_sub : closure Ω ⊆ {z | ⟪z - x, domainOutwardUnitNormal Ω x⟫_ℝ ≤ 0} :=
    (isClosed_le hcont continuous_const).closure_subset_iff.mpr hz_nonpos
  exact hcl_sub hx₀_cl

/-- **Unconditional $L^\infty(\partial\Omega)$ bound for the Stokes double-layer potential on
convex domains**: for any bounded $C^{2,0}$ convex domain $\Omega \subset \mathbb{R}^3$,
continuous boundary density $v \in C^0(\partial\Omega, \mathbb{R}^3)$ with
$\|v(x)\| \le C$ on $\partial\Omega$, and boundary point $x_0 \in \partial\Omega$,
$$\|\mathcal{D}_\Omega[v](x_0)\| \le \frac{3}{2} C.$$ -/
theorem norm_stokesDoubleLayerPotential_le_of_convex
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconv : Convex ℝ Ω)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContinuousOn v (frontier Ω))
    {C : ℝ} (hC_nn : 0 ≤ C) (hv_bd : ∀ x ∈ frontier Ω, ‖v x‖ ≤ C)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    ‖stokesDoubleLayerPotential Ω v x₀‖ ≤ (3 / 2 : ℝ) * C := by
  set w := stokesDoubleLayerPotential Ω v x₀
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · let e : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hw_eq : ‖w‖ = ⟪e, w⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div,
        sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw)]
    have hint_w : ∀ i j : Fin 3,
        Integrable
          (fun x ↦ ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j)
          (euclideanSurfaceMeasure Ω) := fun i j ↦ integrable_stokesDoubleLayer_mul hΩ hv x₀ i j
    have hint_tr : ∀ i : Fin 3,
        Integrable (fun x ↦ ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ)
          (euclideanSurfaceMeasure Ω) := fun i ↦ hΩ.integrable_stresslet_frontier hx₀ i i
    have hint_row : ∀ i : Fin 3, Integrable (fun x ↦ e.ofLp i * ∑ j : Fin 3,
          ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j)
        (euclideanSurfaceMeasure Ω) := fun i ↦ by
      simp only [Fin.sum_univ_three]
      exact (((hint_w i 0).add (hint_w i 1)).add (hint_w i 2)).const_mul (e.ofLp i)
    have hcomb_int : Integrable (fun x ↦ ∑ i : Fin 3, e.ofLp i * ∑ j : Fin 3,
          ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j)
        (euclideanSurfaceMeasure Ω) := by
      rw [show (fun x ↦ ∑ i : Fin 3, e.ofLp i * ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) =
          (fun x ↦ (e.ofLp 0 * ∑ j : Fin 3,
              ⟪stressletColVec x₀ 0 j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j +
            e.ofLp 1 * ∑ j : Fin 3,
              ⟪stressletColVec x₀ 1 j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) +
            e.ofLp 2 * ∑ j : Fin 3,
              ⟪stressletColVec x₀ 2 j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) from
        funext fun _ ↦ Fin.sum_univ_three _]
      exact ((hint_row 0).add (hint_row 1)).add (hint_row 2)
    have htr_int : Integrable (fun x ↦ C * ∑ i : Fin 3,
          ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ)
        (euclideanSurfaceMeasure Ω) := by
      simp only [Fin.sum_univ_three]
      exact (((hint_tr 0).add (hint_tr 1)).add (hint_tr 2)).const_mul C
    have hinner_w : ⟪e, w⟫_ℝ = (8 * Real.pi)⁻¹ *
        ∫ x, ∑ i : Fin 3, e.ofLp i * ∑ j : Fin 3,
          ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j
          ∂(euclideanSurfaceMeasure Ω) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, w, stokesDoubleLayerPotential_ofLp_apply]
      have hterm : ∀ i : Fin 3,
          ((8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j
            ∂(euclideanSurfaceMeasure Ω)) * e.ofLp i =
          (8 * Real.pi)⁻¹ * ∫ x, e.ofLp i * ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j
            ∂(euclideanSurfaceMeasure Ω) := fun i ↦ by
        rw [mul_assoc, mul_comm (∫ x, _ ∂(euclideanSurfaceMeasure Ω)) (e.ofLp i),
          ← integral_const_mul]
      rw [Fin.sum_univ_three (f := fun i : Fin 3 ↦ ((8 * Real.pi)⁻¹ *
        ∫ x, ∑ j : Fin 3,
          ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j
          ∂(euclideanSurfaceMeasure Ω)) * e.ofLp i), hterm 0, hterm 1, hterm 2,
        ← mul_add, ← mul_add]
      congr 1
      have hsum_fn : (fun x ↦ ∑ i : Fin 3, e.ofLp i * ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) =
          (fun x ↦ (e.ofLp 0 * ∑ j : Fin 3,
              ⟪stressletColVec x₀ 0 j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j +
            e.ofLp 1 * ∑ j : Fin 3,
              ⟪stressletColVec x₀ 1 j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) +
            e.ofLp 2 * ∑ j : Fin 3,
              ⟪stressletColVec x₀ 2 j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) :=
        funext fun _ ↦ Fin.sum_univ_three _
      rw [hsum_fn]
      exact ((integral_add ((hint_row 0).add (hint_row 1)) (hint_row 2)).trans
        (congrArg (· + _) (integral_add (hint_row 0) (hint_row 1)))).symm
    have hle_ae : (fun x ↦ ∑ i : Fin 3, e.ofLp i * ∑ j : Fin 3,
          ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) ≤ᵐ[
          euclideanSurfaceMeasure Ω]
        (fun x ↦ C * ∑ i : Fin 3, ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ) := by
      change ∀ᵐ x ∂euclideanSurfaceMeasure Ω, _
      rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      by_cases hxx₀ : x = x₀
      · subst hxx₀; simp [stressletColVec_self]
      · have hnorm_pos : 0 < ‖x₀ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxx₀))
        have hch_nonpos : ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ ≤ 0 :=
          inner_sub_outwardNormal_nonpos_of_convex hΩ hconv hx₀ hx
        have hlhs_eq : (∑ i : Fin 3, e.ofLp i * ∑ j : Fin 3,
              ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j) =
            (-6 * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ / ‖x₀ - x‖ ^ 5) *
              (⟪e, x₀ - x⟫_ℝ * ⟪x₀ - x, v x⟫_ℝ) := by
          have hitem : ∀ i j : Fin 3,
              ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ =
                (-6 * (x₀ - x).ofLp i * (x₀ - x).ofLp j / ‖x₀ - x‖ ^ 5) *
                  ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ := fun i j ↦ by
            rw [stressletColVec_eq_smul, real_inner_smul_left]
          simp_rw [hitem, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct, Fin.sum_univ_three]
          ring
        have hrhs_eq : (C * ∑ i : Fin 3,
              ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ) =
            (-6 * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ / ‖x₀ - x‖ ^ 5) *
              (C * ‖x₀ - x‖ ^ 2) := by
          have hitem : ∀ i : Fin 3,
              ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ =
                (-6 * (x₀ - x).ofLp i ^ 2 / ‖x₀ - x‖ ^ 5) *
                  ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ := fun i ↦ by
            rw [stressletColVec_eq_smul, real_inner_smul_left]; ring
          simp_rw [hitem, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          ring
        dsimp only
        rw [hlhs_eq, hrhs_eq]
        have hcoeff_nn : 0 ≤ -6 * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ / ‖x₀ - x‖ ^ 5 :=
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hch_nonpos) (by positivity)
        have hprod_le : ⟪e, x₀ - x⟫_ℝ * ⟪x₀ - x, v x⟫_ℝ ≤ C * ‖x₀ - x‖ ^ 2 := by
          calc ⟪e, x₀ - x⟫_ℝ * ⟪x₀ - x, v x⟫_ℝ
              ≤ |⟪e, x₀ - x⟫_ℝ| * |⟪x₀ - x, v x⟫_ℝ| := by
                exact le_trans (le_abs_self _) (by rw [abs_mul])
            _ ≤ ‖x₀ - x‖ * (C * ‖x₀ - x‖) := by
                refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
                · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [he_norm, one_mul])
                · exact (abs_real_inner_le_norm _ _).trans
                    ((mul_le_mul_of_nonneg_left (hv_bd x hx) (norm_nonneg _)).trans_eq
                      (mul_comm _ _))
            _ = C * ‖x₀ - x‖ ^ 2 := by ring
        exact mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
    have htr_eval : (∫ x, C * ∑ i : Fin 3,
          ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) =
        C * (12 * Real.pi) := by
      have hterm : ∀ i : Fin 3,
          (∫ x, ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ
            ∂(euclideanSurfaceMeasure Ω)) = 4 * Real.pi := fun i ↦ by
        rw [hΩ.integral_stresslet_eq_solidAngleWeight x₀ i i,
          stokesSolidAngleWeight_of_mem_frontier hΩ.isOpen hx₀]
        simp
      simp_rw [Fin.sum_univ_three]
      rw [integral_const_mul]
      have hadd := (integral_add ((hint_tr 0).add (hint_tr 1)) (hint_tr 2)).trans
        (congrArg (· + _) (integral_add (hint_tr 0) (hint_tr 1)))
      exact congrArg (C * ·) (hadd.trans (by rw [hterm 0, hterm 1, hterm 2]; ring))
    calc ‖w‖ = ⟪e, w⟫_ℝ := hw_eq
      _ = (8 * Real.pi)⁻¹ * ∫ x, ∑ i : Fin 3, e.ofLp i * ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (v x).ofLp j
            ∂(euclideanSurfaceMeasure Ω) := hinner_w
      _ ≤ (8 * Real.pi)⁻¹ * ∫ x, C * ∑ i : Fin 3,
            ⟪stressletColVec x₀ i i x, domainOutwardUnitNormal Ω x⟫_ℝ
            ∂(euclideanSurfaceMeasure Ω) := by
          refine mul_le_mul_of_nonneg_left (integral_mono_ae hcomb_int htr_int hle_ae) ?_
          positivity
      _ = (8 * Real.pi)⁻¹ * (C * (12 * Real.pi)) := by rw [htr_eval]
      _ = (3 / 2 : ℝ) * C := by field_simp [Real.pi_ne_zero]; ring

/-- Convexity of the unit sphere domain `unitSphereDomain`. -/
theorem convex_unitSphereDomain : Convex ℝ unitSphereDomain := by
  rw [unitSphereDomain_eq_ball]
  exact convex_ball 0 1

/-- Convexity of any positive-semi-axes ellipsoid domain `ellipsoidDomain a b c`. -/
theorem convex_ellipsoidDomain {a b c : ℝ} (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c) :
    Convex ℝ (ellipsoidDomain a b c) := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
      ((LinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => a⁻¹ • (EuclideanSpace.proj (0 : Fin 3)).toLinearMap
        | 1 => b⁻¹ • (EuclideanSpace.proj (1 : Fin 3)).toLinearMap
        | 2 => c⁻¹ • (EuclideanSpace.proj (2 : Fin 3)).toLinearMap))
  have hpre : ellipsoidDomain a b c = L ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    rw [ellipsoidDomain_def]
    simp only [Set.mem_preimage, mem_ball_zero_iff, Set.mem_ofPred_eq,
      ellipsoidLevelSet_eq_div_sq]
    rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hL : (L x).ofLp 0 = x.ofLp 0 / a ∧ (L x).ofLp 1 = x.ofLp 1 / b ∧
        (L x).ofLp 2 = x.ofLp 2 / c := by
      simp [L, div_eq_inv_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs,
      hL.1, hL.2.1, hL.2.2, div_pow, div_pow, div_pow]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact (convex_ball 0 1).linear_preimage L

/-- Convexity of the Section 4 benchmark ellipsoid `standardEllipsoidDomain`. -/
theorem convex_standardEllipsoidDomain : Convex ℝ standardEllipsoidDomain := by
  rw [standardEllipsoidDomain_def, ← ellipsoidDomain_def]
  exact convex_ellipsoidDomain one_pos (by norm_num) (by norm_num)

end Papers.arxiv_2108_13330
end
