module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12465.CylGeometry
public import Papers.arxiv_2110_12465.OneDimGreen

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# All-Dimension Gauss–Green Theorem and Boundary Flux Measurability

Extends `TauCeti.PDE.surfaceMeasure`, `TauCeti.PDE.boundaryOutwardUnitNormal`,
`TauCeti.PDE.exists_smoothOutwardNormalExtension`, and `TauCeti.PDE.gaussGreen_outward` to all
spatial dimensions `d : ℕ` (`d = 0`, `d = 1`, `2 ≤ d`) for any `IsSmoothBoundedDomain Ω ⊆ ℝ^d`,
and proves measurability of the lateral characteristic boundary slices `∂Ω_+(t)` and `∂Ω_-(t)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section AllDimensionGaussGreen

private theorem oneDimEquiv_image_frontier (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    frontier (oneDimEquiv '' Ω) = oneDimEquiv '' frontier Ω := by
  change frontier (oneDimEquiv.toHomeomorph '' Ω) = oneDimEquiv.toHomeomorph '' frontier Ω
  exact (oneDimEquiv.toHomeomorph.image_frontier Ω).symm

theorem isFiniteMeasure_surfaceMeasure_allDim {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) := by
  rcases lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd : d = 0 := by omega
    subst hd
    have hfr : frontier Ω = ∅ := by
      rcases eq_empty_or_nonempty Ω with rfl | ⟨y, hy⟩
      · simp
      · have hΩ_univ : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
        simp [hΩ_univ]
    rw [TauCeti.PDE.surfaceMeasure_def, hfr, Measure.restrict_empty]
    infer_instance
  · have hU := hasOneDimSmoothFrontier_image hΩ
    have hfr_fin : (frontier Ω).Finite := by
      have hfinU := hasOneDimSmoothFrontier_finite hU
      rw [oneDimEquiv_image_frontier Ω] at hfinU
      exact hfinU.of_finite_image oneDimEquiv.injective.injOn
    have hmeas : TauCeti.PDE.surfaceMeasure Ω = Measure.count.restrict (frontier Ω) := by
      rw [TauCeti.PDE.surfaceMeasure_def]
      norm_num
    rw [hmeas]
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.count_apply_finite _ hfr_fin]
    exact ENNReal.natCast_lt_top _
  · exact TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd2 hΩ

theorem norm_boundaryOutwardUnitNormal_allDim {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    ‖TauCeti.PDE.boundaryOutwardUnitNormal Ω x‖ = 1 := by
  rcases lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd : d = 0 := by omega
    subst hd
    exfalso
    rcases eq_empty_or_nonempty Ω with rfl | ⟨y, hy⟩
    · simp at hx
    · have hΩ_univ : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
      simp [hΩ_univ] at hx
  · rcases oneDim_boundaryOutwardUnitNormal_eq hΩ hx with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  · exact TauCeti.PDE.norm_boundaryOutwardUnitNormal hd2
      (by rw [hΩ.isOpen.interior_eq]; exact hΩ)
      (by rw [hΩ.isOpen.interior_eq]; exact hx)

theorem exists_smoothOutwardNormalExtension_allDim {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    ∃ N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ N ∧ HasCompactSupport N ∧ (∀ x, ‖N x‖ ≤ 1) ∧
      ∀ x ∈ frontier Ω, N x = TauCeti.PDE.boundaryOutwardUnitNormal Ω x := by
  rcases lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd : d = 0 := by omega
    subst hd
    refine ⟨0, contDiff_const, HasCompactSupport.zero, fun _ => by simp, fun x hx => ?_⟩
    exfalso
    rcases eq_empty_or_nonempty Ω with rfl | ⟨y, hy⟩
    · simp at hx
    · have hΩ_univ : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
      simp [hΩ_univ] at hx
  · have hU := hasOneDimSmoothFrontier_image hΩ
    have hfr_fin : (frontier Ω).Finite := by
      have hfinU := hasOneDimSmoothFrontier_finite hU
      rw [oneDimEquiv_image_frontier Ω] at hfinU
      exact hfinU.of_finite_image oneDimEquiv.injective.injOn
    let S := hfr_fin.toFinset
    have hloc : ∀ x₀ : S, ∃ χ : EuclideanSpace ℝ (Fin 1) → ℝ,
        ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ χ x₀.1 = 1 ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ {y | ∀ z ∈ S, z ≠ x₀.1 → y ≠ z} ∧
        ∀ y, χ y ≠ 0 → ∀ z ∈ S, z ≠ x₀.1 → dist y x₀.1 < dist y z := by
      intro x₀
      let W : Set (EuclideanSpace ℝ (Fin 1)) :=
        {y | ∀ z ∈ S, z ≠ x₀.1 → dist y x₀.1 < dist y z}
      have hW_open : IsOpen W := by
        have hfin : W = ⋂ z ∈ S.filter (· ≠ x₀.1),
            {y : EuclideanSpace ℝ (Fin 1) | dist y x₀.1 < dist y z} := by
          ext y
          simp [W, Finset.mem_filter]
        rw [hfin]
        exact isOpen_biInter_finset fun z _ =>
          isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
      have hx₀W : x₀.1 ∈ W := fun z _ hz => by
        rw [dist_self, dist_pos]
        exact hz.symm
      obtain ⟨χ, hχ_cd, hχ_rg, hχ_one, hχ_cs, hχ_ts⟩ :=
        isCompact_singleton.exists_contDiff_cutoff hW_open (singleton_subset_iff.mpr hx₀W)
      refine ⟨χ, hχ_cd, hχ_rg, ?_, hχ_cs, fun y hy z hzS hzne heq => ?_, fun y hy z hzS hzne => ?_⟩
      · have : x₀.1 ∈ χ ⁻¹' {1} := interior_subset (hχ_one rfl)
        simpa using this
      · have hdist := hχ_ts hy z hzS hzne
        rw [heq, dist_self] at hdist
        exact absurd hdist (not_lt.mpr dist_nonneg)
      · exact hχ_ts (subset_tsupport χ hy) z hzS hzne
    choose χ hχ_cd hχ_rg hχ_one hχ_cs hχ_ts hχ_sep using hloc
    let N : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y =>
      ∑ x₀ : S, χ x₀ y • TauCeti.PDE.boundaryOutwardUnitNormal Ω x₀.1
    refine ⟨N, ?_, ?_, fun y => ?_, fun y hy => ?_⟩
    · refine ContDiff.sum fun x₀ _ => (hχ_cd x₀).smul contDiff_const
    · convert HasCompactSupport.finset_sum (s := Finset.univ)
        (f := fun x₀ y => χ x₀ y • TauCeti.PDE.boundaryOutwardUnitNormal Ω x₀.1)
        fun x₀ _ => (hχ_cs x₀).smul_right
      ext y
      simp [N]
    · by_cases hall : ∀ x₀ : S, χ x₀ y = 0
      · simp [N, hall]
      · push Not at hall
        obtain ⟨x₀, hx₀⟩ := hall
        have hother : ∀ x₁ : S, x₁ ≠ x₀ → χ x₁ y = 0 := by
          intro x₁ hne
          by_contra h1
          have hlt1 := hχ_sep x₀ y hx₀ x₁.1 x₁.2 (Subtype.coe_ne_coe.mpr hne)
          have hlt2 := hχ_sep x₁ y h1 x₀.1 x₀.2 (Subtype.coe_ne_coe.mpr hne.symm)
          linarith
        have hNx : N y = χ x₀ y • TauCeti.PDE.boundaryOutwardUnitNormal Ω x₀.1 := by
          simp only [N]
          rw [Finset.sum_eq_single x₀ (fun x₁ _ hne => by simp [hother x₁ hne]) (by simp)]
        rw [hNx, norm_smul, Real.norm_eq_abs,
          norm_boundaryOutwardUnitNormal_allDim hΩ (hfr_fin.mem_toFinset.mp x₀.2), mul_one]
        have hmem := hχ_rg x₀ (mem_range_self y)
        rw [abs_of_nonneg hmem.1]
        exact hmem.2
    · have hyS : y ∈ S := hfr_fin.mem_toFinset.mpr hy
      let y₀ : S := ⟨y, hyS⟩
      have hother : ∀ x₁ : S, x₁ ≠ y₀ → χ x₁ y = 0 := by
        intro x₁ hne
        by_contra h1
        have hlt := hχ_sep x₁ y h1 y hyS (Subtype.coe_ne_coe.mpr hne.symm)
        rw [dist_self] at hlt
        exact absurd hlt (not_lt.mpr dist_nonneg)
      simp only [N]
      rw [Finset.sum_eq_single y₀ (fun x₁ _ hne => by simp [hother x₁ hne]) (by simp),
        hχ_one y₀, one_smul]
  · refine TauCeti.PDE.exists_smoothOutwardNormalExtension hd2 (by rwa [hΩ.isOpen.interior_eq])
      |> fun ⟨N, h1, h2, h3, h4⟩ =>
        ⟨N, h1, h2, h3, fun x hx => h4 x (by rw [hΩ.isOpen.interior_eq]; exact hx)⟩

theorem continuousOn_boundaryOutwardUnitNormal_allDim {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    ContinuousOn (TauCeti.PDE.boundaryOutwardUnitNormal Ω) (frontier Ω) := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ := exists_smoothOutwardNormalExtension_allDim hΩ
  exact hN_cd.continuous.continuousOn.congr fun x hx => (hN_eq x hx).symm

theorem volume_frontier_eq_zero_allDim {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    volume (frontier Ω) = 0 := by
  rcases lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd : d = 0 := by omega
    subst hd
    rcases eq_empty_or_nonempty Ω with rfl | ⟨y, hy⟩
    · simp
    · have hΩ_univ : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
      simp [hΩ_univ]
  · have hU := hasOneDimSmoothFrontier_image hΩ
    have hfr_fin : (frontier Ω).Finite := by
      have hfinU := hasOneDimSmoothFrontier_finite hU
      rw [oneDimEquiv_image_frontier Ω] at hfinU
      exact hfinU.of_finite_image oneDimEquiv.injective.injOn
    exact hfr_fin.countable.measure_zero volume
  · have hlt : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier Ω) < ⊤ := by
      simpa [TauCeti.PDE.surfaceMeasure_def] using TauCeti.PDE.surfaceMeasure_lt_top hd2 hΩ
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]
    exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : d - 1 < d) (frontier Ω))
      |>.resolve_right hlt.ne

private theorem interior_closure_eq_of_isSmoothBoundedDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    interior (closure Ω) = Ω := by
  rcases TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ with ⟨hΩopen, _, hcharts⟩
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal subset_closure hΩopen)
  by_contra hxΩ
  have hxfr : x ∈ frontier Ω := ⟨interior_subset hx, by rwa [hΩopen.interior_eq]⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφx, hgrad, hchart⟩ := hcharts x hxfr
  have hgrad_at : HasGradientAt φ (gradient φ x) x :=
    (hφ.differentiable (by simp) x).hasGradientAt
  have hd : HasDerivAt (fun t : ℝ => φ (x + t • gradient φ x)) (‖gradient φ x‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x + t • gradient φ x) (gradient φ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient φ x)).const_add x
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
        (x + (0 : ℝ) • gradient φ x) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hgrad_at
    have hcomp := hφ_at.comp_hasDerivAt 0 hline
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hcomp
    exact hcomp
  have hpos : 0 < ‖gradient φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hev_open : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • gradient φ x ∈ V ∩ interior (closure Ω) := by
    have hcont : Continuous (fun t : ℝ => x + t • gradient φ x) := by fun_prop
    have hxmem : (fun t : ℝ => x + t • gradient φ x) 0 ∈ V ∩ interior (closure Ω) := by
      simpa using ⟨hxV, hx⟩
    exact hcont.continuousAt.preimage_mem_nhds ((hV.inter isOpen_interior).mem_nhds hxmem)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ x < φ (x + t • gradient φ x) := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have hdiff_pos : 0 < φ (x + t • gradient φ x) - φ x := by
      have hmul := mul_pos ht_pos ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hev_both : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (x + t • gradient φ x ∈ V ∩ interior (closure Ω)) ∧
      φ x < φ (x + t • gradient φ x) :=
    (hev_open.filter_mono nhdsWithin_le_nhds).and hev_pos
  obtain ⟨t, ⟨⟨htV, ht_int⟩, ht_φ⟩, _⟩ := (hev_both.and self_mem_nhdsWithin).exists
  rw [hφx] at ht_φ
  have hW : IsOpen (V ∩ {y | 0 < φ y}) :=
    hV.inter (isOpen_lt continuous_const hφ.continuous)
  obtain ⟨z, ⟨hzV, hzφ⟩, hzΩ⟩ := mem_closure_iff.mp (interior_subset ht_int) _ hW ⟨htV, ht_φ⟩
  have hzφ' : φ z < 0 := (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzΩ⟩).2
  change 0 < φ z at hzφ
  linarith

theorem gaussGreen_outward_allDim {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsOpen W) (hsub : closure Ω ⊆ W) (hF : ContDiffOn ℝ 1 F W) :
    ∫ x in Ω, TauCeti.PDE.divVec F x =
      ∫ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω := by
  rcases lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd : d = 0 := by omega
    subst hd
    have hdiv0 : ∀ x, TauCeti.PDE.divVec F x = 0 := fun x => by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 0) ℝ)]
      simp
    have hsurf : TauCeti.PDE.surfaceMeasure Ω = 0 := by
      have hfr : frontier Ω = ∅ := by
        rcases eq_empty_or_nonempty Ω with rfl | ⟨y, hy⟩
        · simp
        · have hΩ_univ : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
          simp [hΩ_univ]
      rw [TauCeti.PDE.surfaceMeasure_def, hfr, Measure.restrict_empty]
    simp [hdiv0, hsurf]
  · classical
    have hcl_cpt : IsCompact (closure Ω) := hΩ.isCompact_closure
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_ts⟩ :=
      hcl_cpt.exists_contDiff_cutoff_eventuallyEq_one hW hsub
    let F' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => χ x • F x
    have hF'_cd : ContDiff ℝ 1 F' :=
      hF.contDiff_smul_of_tsupport_subset hW (hχ_cd.of_le (by simp)).contDiffOn hχ_ts
    have hF'_cs : HasCompactSupport F' := hχ_cs.smul_right
    let g : ℝ → ℝ := fun r => F' (oneDimEquiv.symm r) 0
    have hg_cd : ContDiff ℝ 1 g := by
      have hcomp := hF'_cd.comp oneDimEquiv.symm.toLinearIsometry.toContinuousLinearMap.contDiff
      exact (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp hcomp
    have hg_cs : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hF'_cs.isCompact.image oneDimEquiv.continuous) fun r hr => ?_
      refine ⟨oneDimEquiv.symm r, subset_tsupport F' ?_, by simp⟩
      intro h0
      exact hr (by simp [g, h0])
    have hU := hasOneDimSmoothFrontier_image hΩ
    have hgg_U := oneDim_gaussGreen_ind hg_cd hg_cs
      (hasOneDimSmoothFrontier_finite hU).toFinset.card (oneDimEquiv '' Ω) hU rfl
    have hvol_eq : ∫ x in Ω, TauCeti.PDE.divVec F x = ∫ r in oneDimEquiv '' Ω, deriv g r := by
      have hdiv_eq : ∀ x ∈ Ω, TauCeti.PDE.divVec F x = deriv g (oneDimEquiv x) := by
        intro x hx
        have hxcl : x ∈ closure Ω := subset_closure hx
        have hev : F =ᶠ[𝓝 x] F' := by
          filter_upwards [hχ_one x hxcl] with y hy
          simp [F', hy]
        have hdiv_F' : TauCeti.PDE.divVec F x = TauCeti.PDE.divVec F' x := by
          rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 1) ℝ),
            TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 1) ℝ),
            hev.fderiv_eq]
        rw [hdiv_F']
        have hdiffF' : DifferentiableAt ℝ F' x := hF'_cd.differentiable one_ne_zero x
        rw [TauCeti.PDE.divVec_eq_sum_single hdiffF', Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        have hcomp_deriv : HasDerivAt g
            (fderiv ℝ (fun y => F' y 0) x (oneDimEquiv.symm 1)) (oneDimEquiv x) := by
          let e := oneDimEquiv.symm.toLinearIsometry.toContinuousLinearMap
          have hline : HasDerivAt (fun r : ℝ => oneDimEquiv.symm r)
              (oneDimEquiv.symm 1) (oneDimEquiv x) := by
            simpa [e] using e.hasFDerivAt.comp_hasDerivAt (oneDimEquiv x) (hasDerivAt_id _)
          have hcoord : HasFDerivAt (fun y => F' y 0) (fderiv ℝ (fun y => F' y 0) x)
              (oneDimEquiv.symm (oneDimEquiv x)) := by
            rw [oneDimEquiv.symm_apply_apply]
            exact ((EuclideanSpace.proj (0 : Fin 1)).differentiableAt.comp x hdiffF').hasFDerivAt
          exact hcoord.comp_hasDerivAt (oneDimEquiv x) hline
        rw [hcomp_deriv.deriv, oneDimEquiv_symm_one]
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_eq]
      have hmp := oneDimEquiv.measurePreserving
      rw [← hmp.setIntegral_preimage_emb oneDimEquiv.toHomeomorph.measurableEmbedding
        (deriv g) (oneDimEquiv '' Ω)]
      change _ = ∫ x in oneDimEquiv.toEquiv ⁻¹' (oneDimEquiv.toEquiv '' Ω), deriv g (oneDimEquiv x)
      rw [oneDimEquiv.toEquiv.preimage_image Ω]
    have hfr_fin : (frontier Ω).Finite := by
      have hfinU := hasOneDimSmoothFrontier_finite hU
      rw [oneDimEquiv_image_frontier Ω] at hfinU
      exact hfinU.of_finite_image oneDimEquiv.injective.injOn
    have hsurf_eq : ∫ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂TauCeti.PDE.surfaceMeasure Ω =
        ∑ r ∈ (hasOneDimSmoothFrontier_finite hU).toFinset,
          (if ∃ δ > 0, Ioo (r - δ) r ⊆ oneDimEquiv '' Ω then (1 : ℝ) else -1) * g r := by
      have hmeas : TauCeti.PDE.surfaceMeasure Ω = Measure.count.restrict (frontier Ω) := by
        rw [TauCeti.PDE.surfaceMeasure_def]
        norm_num
      have hint_fr : IntegrableOn
          (fun x => ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ)
          hfr_fin.toFinset Measure.count := by
        have hbi : (hfr_fin.toFinset : Set (EuclideanSpace ℝ (Fin 1))) =
            ⋃ x ∈ hfr_fin.toFinset, ({x} : Set (EuclideanSpace ℝ (Fin 1))) := by
          ext y
          simp
        rw [hbi, integrableOn_finset_iUnion]
        intro x _
        simp [IntegrableOn, Measure.restrict_singleton, integrable_dirac]
      rw [hmeas, ← hfr_fin.coe_toFinset, MeasureTheory.setIntegral_finset hfr_fin.toFinset hint_fr]
      simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      have himg_fin : (hasOneDimSmoothFrontier_finite hU).toFinset =
          hfr_fin.toFinset.image oneDimEquiv := by
        ext r
        simp only [Set.Finite.mem_toFinset, Finset.mem_image, oneDimEquiv_image_frontier Ω,
          mem_image]
      rw [himg_fin, Finset.sum_image (fun x _ y _ hxy => oneDimEquiv.injective hxy)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxfr : x ∈ frontier Ω := hfr_fin.mem_toFinset.mp hx
      have hχx : χ x = 1 := (hχ_one x (frontier_subset_closure hxfr)).self_of_nhds
      have hgx : g (oneDimEquiv x) = F x 0 := by
        simp [g, F', hχx]
      have hinner : ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ =
          F x 0 * (TauCeti.PDE.boundaryOutwardUnitNormal Ω x 0) := by
        simp [PiLp.inner_apply, mul_comm]
      rw [hinner, hgx]
      rcases oneDim_boundaryOutwardUnitNormal_eq hΩ hxfr with
        ⟨⟨δ, hδ, hL, _⟩, hν⟩ | ⟨⟨δ, hδ, hL, _⟩, hν⟩
      · have hν0 : TauCeti.PDE.boundaryOutwardUnitNormal Ω x 0 = 1 := by
          rw [hν, oneDimEquiv_symm_one]
          simp
        rw [hν0, mul_one]
        split_ifs with h
        · ring
        · exact False.elim (h ⟨δ, hδ, hL⟩)
      · have hν0 : TauCeti.PDE.boundaryOutwardUnitNormal Ω x 0 = -1 := by
          rw [hν, PiLp.neg_apply, oneDimEquiv_symm_one]
          simp
        rw [hν0, mul_neg_one]
        split_ifs with h
        · rcases h with ⟨r', hr', hsub'⟩
          let z := oneDimEquiv x - min δ r' / 2
          have hmin : 0 < min δ r' := lt_min hδ hr'
          have hz1 : z ∈ Ioo (oneDimEquiv x - δ) (oneDimEquiv x) :=
            ⟨by dsimp [z]; linarith [min_le_left δ r'], by dsimp [z]; linarith⟩
          have hz2 : z ∈ Ioo (oneDimEquiv x - r') (oneDimEquiv x) :=
            ⟨by dsimp [z]; linarith [min_le_right δ r'], by dsimp [z]; linarith⟩
          exact False.elim (Set.disjoint_left.mp hL hz1 (hsub' hz2))
        · ring
    rw [hvol_eq, hgg_U, hsurf_eq]
  · have hK := TauCeti.PDE.IsCompactSmoothDomain.of_isSmoothBoundedDomain hΩ
    have hint_eq : interior (closure Ω) = Ω := interior_closure_eq_of_isSmoothBoundedDomain hΩ
    have hgg := TauCeti.PDE.gaussGreen_outward hd2 hK hW hsub hF
    have hae : (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] closure Ω := by
      have hnull : volume (closure Ω \ Ω) = 0 := by
        have hfr : closure Ω \ Ω = frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]
        rw [hfr]
        exact volume_frontier_eq_zero_allDim hΩ
      refine eventuallyEqSet_iff.mpr ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      exact ⟨fun h => subset_closure h, fun h => by_contra fun hn => hx ⟨h, hn⟩⟩
    have hsurf_eq : TauCeti.PDE.surfaceMeasure (closure Ω) = TauCeti.PDE.surfaceMeasure Ω := by
      rw [← hK.surfaceMeasure_interior, hint_eq]
    have hnorm_eq : TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) =
        TauCeti.PDE.boundaryOutwardUnitNormal Ω := by
      rw [← TauCeti.PDE.boundaryOutwardUnitNormal_interior (closure Ω), hint_eq]
    rw [Measure.restrict_congr_set hae, hgg, hsurf_eq, hnorm_eq]

end AllDimensionGaussGreen

section BoundaryMeasurability

private def ratVec {N : ℕ} (q : Fin N → ℚ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => (q i : ℝ)

private theorem dense_ratVec (N : ℕ) :
    DenseRange (ratVec (N := N)) := by
  rw [Metric.denseRange_iff]
  intro v r hr
  have heach : ∀ i : Fin N, ∃ q : ℚ, |((q : ℝ) - v i)| < r / (N + 1) := fun i => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v i - r / (N + 1) < v i + r / (N + 1) by
      linarith [div_pos hr (by positivity : (0 : ℝ) < (N : ℝ) + 1)])
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using heach
  refine ⟨q, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hsq : ‖ratVec q - v‖ ^ 2 ≤ (N : ℝ) * (r / ((N : ℝ) + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin N, ‖(ratVec q - v) i‖ ^ 2 = ∑ i : Fin N, ((q i : ℝ) - v i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [ratVec, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i : Fin N, (r / ((N : ℝ) + 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs ((q i : ℝ) - v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hq i).le 2
      _ = (N : ℝ) * (r / ((N : ℝ) + 1)) ^ 2 := by simp
  have hlt : (N : ℝ) * (r / ((N : ℝ) + 1)) ^ 2 < r ^ 2 := by
    have hle : (N : ℝ) * (r / ((N : ℝ) + 1)) ^ 2 ≤ ((N : ℝ) / ((N : ℝ) + 1) ^ 2) * r ^ 2 :=
      le_of_eq (by rw [div_pow]; ring)
    have hcoeff : (N : ℝ) / ((N : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    nlinarith [sq_pos_of_pos hr]
  nlinarith [norm_nonneg (ratVec q - v), hr]

private theorem ratVec_le_of_closed {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hq : ∀ q : Fin N → ℚ, f (ratVec q) ≤ g (ratVec q))
    (v : EuclideanSpace ℝ (Fin N)) : f v ≤ g v := by
  have hcl : IsClosed {w : EuclideanSpace ℝ (Fin N) | f w ≤ g w} := isClosed_le hf hg
  have hsub : range (ratVec (N := N)) ⊆ {w | f w ≤ g w} := by
    rintro _ ⟨q, rfl⟩
    exact hq q
  exact hcl.closure_subset_iff.mpr hsub ((dense_ratVec N) v)

private theorem continuous_toEuclideanLin_apply {N : ℕ} (q : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M.toEuclideanLin q) := by
  have h : (fun M : Matrix (Fin N) (Fin N) ℝ => M.toEuclideanLin q) =
      fun M => (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => ∑ j : Fin N, M i j * q j) := by
    funext M
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [h]
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (by fun_prop)

private theorem closure_cylOpenSet_eq_of_pos {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {T : ℝ} (hT : 0 < T) :
    closure (cylOpenSet Ω T) = WithLp.ofLp ⁻¹' (closure Ω ×ˢ Icc 0 T) := by
  let e : SpaceTime d ≃ₜ EuclideanSpace ℝ (Fin d) × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).toHomeomorph
  have hpre : cylOpenSet Ω T = e ⁻¹' (Ω ×ˢ Ioo 0 T) := by
    rw [cylOpenSet_def]
    rfl
  rw [hpre, ← e.preimage_closure (Ω ×ˢ Ioo 0 T), closure_prod_eq, closure_Ioo hT.ne]
  rfl

private theorem continuousOn_bdryMatrix {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) => bdryMatrix Ω H p.2 p.1)
      (Icc 0 T ×ˢ frontier Ω) := by
  have hν : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2) (Icc 0 T ×ˢ frontier Ω) :=
    (continuousOn_boundaryOutwardUnitNormal_allDim hΩ).comp continuousOn_snd
      (fun _ hp => hp.2)
  have hHcont : ∀ k : Fin d, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      H k.succ (mkST p.2 p.1)) (Icc 0 T ×ˢ frontier Ω) := by
    intro k
    have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => mkST p.2 p.1) := by
      have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => mkST p.2 p.1) =
          (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
            fun p => (p.2, p.1) := by
        funext p
        rw [mkST_def]
        rfl
      rw [hfn]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)
    have hsub : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => mkST p.2 p.1) '' (Icc 0 T ×ˢ frontier Ω) ⊆
        closure (cylOpenSet Ω T) := by
      rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      dsimp only
      rw [closure_cylOpenSet_eq_of_pos Ω hT, mem_preimage, mem_prod, mkST_def]
      exact ⟨frontier_subset_closure hx, ht⟩
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hij := (isC1MatrixOnClosure_def _ _).mp (hH k.succ) i j
    exact (isC1OnClosure_continuousOn hij).comp hmap.continuousOn
      (fun p hp => hsub ⟨p, hp, rfl⟩)
  simp_rw [bdryMatrix_def]
  exact continuousOn_finsetSum Finset.univ fun k _ =>
    ((EuclideanSpace.proj k).continuous.comp_continuousOn hν).smul (hHcont k)

theorem measurableSet_nonposBoundary_prod {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k)) :
    MeasurableSet
      {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1} := by
  by_cases hT : 0 < T
  · let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ frontier Ω
    have hS_closed : IsClosed S := isClosed_Icc.prod isClosed_frontier
    have hcontB := continuousOn_bdryMatrix hΩ hT hH
    have heq : {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1} =
        (Ioo 0 T ×ˢ univ) ∩
          ⋂ q : Fin N → ℚ,
            {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p ∈ S ∧ ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ratVec q), ratVec q⟫_ℝ ≤ 0} := by
      ext ⟨t, x⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter, S,
        mem_nonposBoundary_iff]
      constructor
      · rintro ⟨ht, hx, hv⟩
        refine ⟨ht, fun q => ⟨⟨Ioo_subset_Icc_self ht, hx⟩, hv (ratVec q)⟩⟩
      · rintro ⟨ht, hq⟩
        have hx : x ∈ frontier Ω := (hq 0).1.2
        refine ⟨ht, hx, fun v => ?_⟩
        have hcontQ : Continuous (fun w : EuclideanSpace ℝ (Fin N) =>
            ⟪(bdryMatrix Ω H x t).toEuclideanLin w, w⟫_ℝ) :=
          ((bdryMatrix Ω H x t).toEuclideanLin.toContinuousLinearMap.continuous).inner
            continuous_id
        exact ratVec_le_of_closed hcontQ continuous_const (fun q => (hq q).2) v
    rw [heq]
    refine (isOpen_Ioo.prod isOpen_univ).measurableSet.inter ?_
    refine MeasurableSet.iInter fun q => IsClosed.measurableSet ?_
    have hcontQ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ratVec q), ratVec q⟫_ℝ) S :=
      ((continuous_toEuclideanLin_apply (ratVec q)).comp_continuousOn hcontB).inner
        continuousOn_const
    exact hcontQ.preimage_isClosed_of_isClosed hS_closed isClosed_Iic
  · have hempty : {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1} = ∅ := by
      ext ⟨t, x⟩
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht
      exact False.elim (hT (ht.1.trans ht.2))
    rw [hempty]
    exact MeasurableSet.empty

theorem measurableSet_posBoundary_prod {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k)) :
    MeasurableSet
      {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ posBoundary Ω H p.1} := by
  by_cases hT : 0 < T
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have heq : {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 T ∧ p.2 ∈ posBoundary Ω H p.1} = Ioo 0 T ×ˢ frontier Ω := by
        ext ⟨t, x⟩
        simp only [mem_ofPred_eq, mem_prod, mem_posBoundary_iff]
        refine ⟨fun ⟨ht, hx, _⟩ => ⟨ht, hx⟩, fun ⟨ht, hx⟩ => ⟨ht, hx, fun v hv => ?_⟩⟩
        exact False.elim (hv (Subsingleton.elim v 0))
      rw [heq]
      exact (isOpen_Ioo.measurableSet.prod isClosed_frontier.measurableSet)
    · let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ frontier Ω
      have hS_closed : IsClosed S := isClosed_Icc.prod isClosed_frontier
      have hcontB := continuousOn_bdryMatrix hΩ hT hH
      have heq : {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 T ∧ p.2 ∈ posBoundary Ω H p.1} =
          (Ioo 0 T ×ˢ univ) ∩
            ⋃ n : ℕ, ⋂ q : Fin N → ℚ,
              {p : ℝ × EuclideanSpace ℝ (Fin d) |
                p ∈ S ∧ (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2 ≤
                  ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ratVec q), ratVec q⟫_ℝ} := by
        ext ⟨t, x⟩
        simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iUnion,
          mem_iInter, S, mem_posBoundary_iff]
        constructor
        · rintro ⟨ht, hx, hv⟩
          let Q : EuclideanSpace ℝ (Fin N) → ℝ :=
            fun w => ⟪(bdryMatrix Ω H x t).toEuclideanLin w, w⟫_ℝ
          have hQcont : Continuous Q :=
            ((bdryMatrix Ω H x t).toEuclideanLin.toContinuousLinearMap.continuous).inner
              continuous_id
          have hsph_cpt : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
            isCompact_sphere 0 1
          have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1).Nonempty :=
            ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp⟩
          obtain ⟨v₀, hv₀, hv₀_min⟩ := hsph_cpt.exists_isMinOn hsph_ne hQcont.continuousOn
          have hv₀_ne : v₀ ≠ 0 := by
            intro h0
            rw [h0, Metric.mem_sphere, dist_self] at hv₀
            norm_num at hv₀
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hv v₀ hv₀_ne)
          refine ⟨ht, n, fun q => ⟨⟨Ioo_subset_Icc_self ht, hx⟩, ?_⟩⟩
          by_cases hq0 : ratVec q = 0
          · simp [hq0]
          · have hnorm_pos : 0 < ‖ratVec q‖ := norm_pos_iff.mpr hq0
            let u := ‖ratVec q‖⁻¹ • ratVec q
            have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
              simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
            have hQ_scale : Q u = (‖ratVec q‖ ^ 2)⁻¹ * Q (ratVec q) := by
              simp only [Q, u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
              rw [← mul_assoc, ← sq, ← inv_pow]
            have hbound : (n + 1 : ℝ)⁻¹ ≤ Q u := by
              have h1 : (n + 1 : ℝ)⁻¹ < Q v₀ := by simpa [one_div] using hn
              exact h1.le.trans (hv₀_min hu_sph)
            rw [hQ_scale] at hbound
            have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖ratVec q‖)
            rwa [mul_assoc, mul_comm (Q (ratVec q)), ← mul_assoc,
              inv_mul_cancel₀ (sq_pos_of_pos hnorm_pos).ne', one_mul] at hmul
        · rintro ⟨ht, n, hq⟩
          have hx : x ∈ frontier Ω := (hq 0).1.2
          refine ⟨ht, hx, fun v hv => ?_⟩
          have hcontL : Continuous (fun w : EuclideanSpace ℝ (Fin N) =>
              (n + 1 : ℝ)⁻¹ * ‖w‖ ^ 2) :=
            continuous_const.mul (continuous_norm.pow 2)
          have hcontR : Continuous (fun w : EuclideanSpace ℝ (Fin N) =>
              ⟪(bdryMatrix Ω H x t).toEuclideanLin w, w⟫_ℝ) :=
            ((bdryMatrix Ω H x t).toEuclideanLin.toContinuousLinearMap.continuous).inner
              continuous_id
          have hle := ratVec_le_of_closed hcontL hcontR (fun q => (hq q).2) v
          have hpos : 0 < (n + 1 : ℝ)⁻¹ * ‖v‖ ^ 2 :=
            mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hv))
          linarith
      rw [heq]
      refine (isOpen_Ioo.prod isOpen_univ).measurableSet.inter ?_
      refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => IsClosed.measurableSet ?_
      have hcontQ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ratVec q), ratVec q⟫_ℝ -
            (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2) S :=
        (((continuous_toEuclideanLin_apply (ratVec q)).comp_continuousOn hcontB).inner
          continuousOn_const).sub continuousOn_const
      have hset : {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p ∈ S ∧ (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2 ≤
            ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ratVec q), ratVec q⟫_ℝ} =
          S ∩ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
            ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ratVec q), ratVec q⟫_ℝ -
              (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2) ⁻¹' Ici 0 := by
        ext p
        simp [sub_nonneg]
      rw [hset]
      exact hcontQ.preimage_isClosed_of_isClosed hS_closed isClosed_Ici
  · have hempty : {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ posBoundary Ω H p.1} = ∅ := by
      ext ⟨t, x⟩
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht
      exact False.elim (hT (ht.1.trans ht.2))
    rw [hempty]
    exact MeasurableSet.empty

theorem measurableSet_nonposBoundary_slice {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasurableSet (nonposBoundary Ω H t) := by
  have hS : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  have hcontB := (continuousOn_bdryMatrix hΩ hT hH).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun x hx => ⟨ht, hx⟩)
  have heq : nonposBoundary Ω H t =
      ⋂ q : Fin N → ℚ,
        {x : EuclideanSpace ℝ (Fin d) |
          x ∈ frontier Ω ∧ ⟪(bdryMatrix Ω H x t).toEuclideanLin (ratVec q), ratVec q⟫_ℝ ≤ 0} := by
    ext x
    simp only [mem_nonposBoundary_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hv⟩ q
      exact ⟨hx, hv (ratVec q)⟩
    · intro hq
      refine ⟨(hq 0).1, fun v => ?_⟩
      have hcontQ : Continuous (fun w : EuclideanSpace ℝ (Fin N) =>
          ⟪(bdryMatrix Ω H x t).toEuclideanLin w, w⟫_ℝ) :=
        ((bdryMatrix Ω H x t).toEuclideanLin.toContinuousLinearMap.continuous).inner
          continuous_id
      exact ratVec_le_of_closed hcontQ continuous_const (fun q => (hq q).2) v
  rw [heq]
  refine MeasurableSet.iInter fun q => IsClosed.measurableSet ?_
  have hcontQ : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
      ⟪(bdryMatrix Ω H x t).toEuclideanLin (ratVec q), ratVec q⟫_ℝ) (frontier Ω) :=
    ((continuous_toEuclideanLin_apply (ratVec q)).comp_continuousOn hcontB).inner
      continuousOn_const
  exact hcontQ.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Iic

theorem measurableSet_posBoundary_slice {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasurableSet (posBoundary Ω H t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have heq : posBoundary Ω H t = frontier Ω := by
      ext x
      simp only [mem_posBoundary_iff]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun v hv => False.elim (hv (Subsingleton.elim v 0))⟩⟩
    rw [heq]
    exact isClosed_frontier.measurableSet
  · have hcontB := (continuousOn_bdryMatrix hΩ hT hH).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨ht, hx⟩)
    have heq : posBoundary Ω H t =
        ⋃ n : ℕ, ⋂ q : Fin N → ℚ,
          {x : EuclideanSpace ℝ (Fin d) |
            x ∈ frontier Ω ∧ (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2 ≤
              ⟪(bdryMatrix Ω H x t).toEuclideanLin (ratVec q), ratVec q⟫_ℝ} := by
      ext x
      simp only [mem_posBoundary_iff, mem_iUnion, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hv⟩
        let Q : EuclideanSpace ℝ (Fin N) → ℝ :=
          fun w => ⟪(bdryMatrix Ω H x t).toEuclideanLin w, w⟫_ℝ
        have hQcont : Continuous Q :=
          ((bdryMatrix Ω H x t).toEuclideanLin.toContinuousLinearMap.continuous).inner
            continuous_id
        have hsph_cpt : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
          isCompact_sphere 0 1
        have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1).Nonempty :=
          ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp⟩
        obtain ⟨v₀, hv₀, hv₀_min⟩ := hsph_cpt.exists_isMinOn hsph_ne hQcont.continuousOn
        have hv₀_ne : v₀ ≠ 0 := by
          intro h0
          rw [h0, Metric.mem_sphere, dist_self] at hv₀
          norm_num at hv₀
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hv v₀ hv₀_ne)
        refine ⟨n, fun q => ⟨hx, ?_⟩⟩
        by_cases hq0 : ratVec q = 0
        · simp [hq0]
        · have hnorm_pos : 0 < ‖ratVec q‖ := norm_pos_iff.mpr hq0
          let u := ‖ratVec q‖⁻¹ • ratVec q
          have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
            simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
          have hQ_scale : Q u = (‖ratVec q‖ ^ 2)⁻¹ * Q (ratVec q) := by
            simp only [Q, u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
            rw [← mul_assoc, ← sq, ← inv_pow]
          have hbound : (n + 1 : ℝ)⁻¹ ≤ Q u := by
            have h1 : (n + 1 : ℝ)⁻¹ < Q v₀ := by simpa [one_div] using hn
            exact h1.le.trans (hv₀_min hu_sph)
          rw [hQ_scale] at hbound
          have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖ratVec q‖)
          rwa [mul_assoc, mul_comm (Q (ratVec q)), ← mul_assoc,
            inv_mul_cancel₀ (sq_pos_of_pos hnorm_pos).ne', one_mul] at hmul
      · rintro ⟨n, hq⟩
        refine ⟨(hq 0).1, fun v hv => ?_⟩
        have hcontL : Continuous (fun w : EuclideanSpace ℝ (Fin N) =>
            (n + 1 : ℝ)⁻¹ * ‖w‖ ^ 2) :=
          continuous_const.mul (continuous_norm.pow 2)
        have hcontR : Continuous (fun w : EuclideanSpace ℝ (Fin N) =>
            ⟪(bdryMatrix Ω H x t).toEuclideanLin w, w⟫_ℝ) :=
          ((bdryMatrix Ω H x t).toEuclideanLin.toContinuousLinearMap.continuous).inner
            continuous_id
        have hle := ratVec_le_of_closed hcontL hcontR (fun q => (hq q).2) v
        have hpos : 0 < (n + 1 : ℝ)⁻¹ * ‖v‖ ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hv))
        linarith
    rw [heq]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => IsClosed.measurableSet ?_
    have hcontQ : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
        ⟪(bdryMatrix Ω H x t).toEuclideanLin (ratVec q), ratVec q⟫_ℝ -
          (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2) (frontier Ω) :=
      (((continuous_toEuclideanLin_apply (ratVec q)).comp_continuousOn hcontB).inner
        continuousOn_const).sub continuousOn_const
    have hset : {x : EuclideanSpace ℝ (Fin d) |
        x ∈ frontier Ω ∧ (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2 ≤
          ⟪(bdryMatrix Ω H x t).toEuclideanLin (ratVec q), ratVec q⟫_ℝ} =
        frontier Ω ∩ (fun x : EuclideanSpace ℝ (Fin d) =>
          ⟪(bdryMatrix Ω H x t).toEuclideanLin (ratVec q), ratVec q⟫_ℝ -
            (n + 1 : ℝ)⁻¹ * ‖ratVec q‖ ^ 2) ⁻¹' Ici 0 := by
      ext x
      simp [sub_nonneg]
    rw [hset]
    exact hcontQ.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Ici

end BoundaryMeasurability

end Papers.arxiv_2110_12465
