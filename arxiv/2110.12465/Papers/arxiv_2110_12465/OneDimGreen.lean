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

public import PaperLib.Geometry.SmoothBoundary.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# One-Dimensional Smooth Frontier Geometry and Outward-Normal Gauss–Green

Develops the finite-boundary characterization, outward unit normal identification, and
interval-by-interval Gauss–Green formula for smooth bounded open subsets of `EuclideanSpace ℝ
(Fin 1)`, supporting the `d = 1` branch of `AllDimGreen.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section OneDimGreen

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
def oneDimEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ => r)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv r := rfl
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    change ‖x 0‖ = ‖x‖
    rw [Real.norm_eq_abs]
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]

theorem oneDimEquiv_symm_one :
    oneDimEquiv.symm (1 : ℝ) = EuclideanSpace.single (0 : Fin 1) 1 := by
  ext i
  fin_cases i
  change (1 : ℝ) = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  simp

/-- One-dimensional open bounded subset `U ⊆ ℝ` with one-sided open neighborhood and disjoint
complement behavior at every frontier point. -/
def HasOneDimSmoothFrontier (U : Set ℝ) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧
    ∀ x₀ ∈ frontier U,
      (∃ r > 0, Ioo (x₀ - r) x₀ ⊆ U ∧ Disjoint (Ioo x₀ (x₀ + r)) U) ∨
      (∃ r > 0, Disjoint (Ioo (x₀ - r) x₀) U ∧ Ioo x₀ (x₀ + r) ⊆ U)

theorem hasOneDimSmoothFrontier_image {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    HasOneDimSmoothFrontier (oneDimEquiv '' Ω) := by
  let U : Set ℝ := oneDimEquiv '' Ω
  have hU_open : IsOpen U := oneDimEquiv.toHomeomorph.isOpenMap _ hΩ.isOpen
  have hU_bdd : Bornology.IsBounded U := oneDimEquiv.lipschitzWith.isBounded_image hΩ.isBounded
  refine ⟨hU_open, hU_bdd, fun x₀ hx₀ => ?_⟩
  have hy₀ : oneDimEquiv.symm x₀ ∈ frontier Ω := by
    have hfr : frontier U = oneDimEquiv '' frontier Ω :=
      (oneDimEquiv.toHomeomorph.image_frontier Ω).symm
    rw [hfr] at hx₀
    rcases hx₀ with ⟨y, hy, hyx⟩
    have : oneDimEquiv.symm x₀ = y := by
      rw [← hyx, oneDimEquiv.symm_apply_apply]
    rwa [this]
  obtain ⟨V, φ, hV, hy₀V, hφ, hφ0, hgrad, hchart⟩ :=
    (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ).2.2 (oneDimEquiv.symm x₀) hy₀
  let ψ : ℝ → ℝ := fun r => φ (oneDimEquiv.symm r)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    hφ.comp oneDimEquiv.symm.toLinearIsometry.toContinuousLinearMap.contDiff
  have hψ_deriv : deriv ψ x₀ ≠ 0 := by
    intro h0
    apply hgrad
    rw [TauCeti.gradient_eq_zero_iff]
    ext v
    have hv : v = (oneDimEquiv v) • oneDimEquiv.symm 1 := by
      apply oneDimEquiv.injective
      simp
    have hline : HasDerivAt (fun r : ℝ => oneDimEquiv.symm r) (oneDimEquiv.symm 1) x₀ := by
      let f := oneDimEquiv.symm.toLinearIsometry.toContinuousLinearMap
      simpa [f] using f.hasFDerivAt.comp_hasDerivAt x₀ (hasDerivAt_id x₀)
    have hφd : HasFDerivAt φ (fderiv ℝ φ (oneDimEquiv.symm x₀)) (oneDimEquiv.symm x₀) :=
      (hφ.differentiable (by simp) _).hasFDerivAt
    have hcomp : HasDerivAt ψ (fderiv ℝ φ (oneDimEquiv.symm x₀) (oneDimEquiv.symm 1)) x₀ :=
      hφd.comp_hasDerivAt x₀ hline
    have hd : deriv ψ x₀ = fderiv ℝ φ (oneDimEquiv.symm x₀) (oneDimEquiv.symm 1) :=
      hcomp.deriv
    rw [hv, map_smul, smul_eq_mul, ← hd, h0, mul_zero, zero_apply]
  have hV_im : IsOpen (oneDimEquiv '' V) := oneDimEquiv.toHomeomorph.isOpenMap _ hV
  have hx₀V : x₀ ∈ oneDimEquiv '' V := ⟨oneDimEquiv.symm x₀, hy₀V, by simp⟩
  have hU_chart : (oneDimEquiv '' V) ∩ U = (oneDimEquiv '' V) ∩ {r : ℝ | ψ r < 0} := by
    ext r
    constructor
    · rintro ⟨⟨y, hyV, rfl⟩, ⟨y', hy'Ω, hy'eq⟩⟩
      have hyy' : y' = y := oneDimEquiv.injective hy'eq
      subst hyy'
      have hmem : y' ∈ V ∩ {z | φ z < 0} := hchart ▸ ⟨hyV, hy'Ω⟩
      exact ⟨⟨y', hyV, rfl⟩, by simpa [ψ] using hmem.2⟩
    · rintro ⟨⟨y, hyV, rfl⟩, hψr⟩
      have hφy : φ y < 0 := by simpa [ψ] using hψr
      have hmem : y ∈ V ∩ Ω := hchart.symm ▸ ⟨hyV, hφy⟩
      exact ⟨⟨y, hyV, rfl⟩, ⟨y, hmem.2, rfl⟩⟩
  have hderiv_cont : Continuous (deriv ψ) := by
    have hfd : Continuous (fun r => fderiv ℝ ψ r 1) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hfd.congr fun r => ((hψ_cd.differentiable (by simp) r).hasFDerivAt.hasDerivAt.deriv)
  rcases lt_or_gt_of_ne hψ_deriv with hneg | hpos
  · have hev : ∀ᶠ r in 𝓝 x₀, r ∈ oneDimEquiv '' V ∧ deriv ψ r < 0 :=
      Filter.Eventually.and (hV_im.mem_nhds hx₀V)
        (hderiv_cont.continuousAt.eventually (Iio_mem_nhds hneg))
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
    have hstrict : StrictAntiOn ψ (Ioo (x₀ - r) (x₀ + r)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
        (hψ_cd.continuous.continuousOn) fun z hz => ?_
      have hz' : z ∈ Ioo (x₀ - r) (x₀ + r) := interior_subset hz
      have hball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
      exact (hr_sub hball).2
    have hIoo_V : Ioo (x₀ - r) (x₀ + r) ⊆ oneDimEquiv '' V := fun z hz => by
      have hball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact (hr_sub hball).1
    refine Or.inr ⟨r, hr, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro z hz hzU
      have hzI : z ∈ Ioo (x₀ - r) (x₀ + r) := ⟨hz.1, hz.2.trans (by linarith)⟩
      have hψ_gt : ψ x₀ < ψ z := hstrict ⟨hz.1, hz.2.trans (by linarith)⟩
        ⟨by linarith, by linarith⟩ hz.2
      have hmem : z ∈ (oneDimEquiv '' V) ∩ U := ⟨hIoo_V hzI, hzU⟩
      rw [hU_chart] at hmem
      have : ψ z < 0 := hmem.2
      have hψ0 : ψ x₀ = 0 := hφ0
      linarith
    · intro z hz
      have hzI : z ∈ Ioo (x₀ - r) (x₀ + r) := ⟨(by linarith : x₀ - r < x₀).trans hz.1, hz.2⟩
      have hψ_lt : ψ z < ψ x₀ := hstrict ⟨by linarith, by linarith⟩ hzI hz.1
      have hψ0 : ψ x₀ = 0 := hφ0
      have hmem : z ∈ (oneDimEquiv '' V) ∩ {y | ψ y < 0} :=
        ⟨hIoo_V hzI, show ψ z < 0 by linarith⟩
      rw [← hU_chart] at hmem
      exact hmem.2
  · have hev : ∀ᶠ r in 𝓝 x₀, r ∈ oneDimEquiv '' V ∧ 0 < deriv ψ r :=
      Filter.Eventually.and (hV_im.mem_nhds hx₀V)
        (hderiv_cont.continuousAt.eventually (Ioi_mem_nhds hpos))
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
    have hstrict : StrictMonoOn ψ (Ioo (x₀ - r) (x₀ + r)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (hψ_cd.continuous.continuousOn) fun z hz => ?_
      have hz' : z ∈ Ioo (x₀ - r) (x₀ + r) := interior_subset hz
      have hball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
      exact (hr_sub hball).2
    have hIoo_V : Ioo (x₀ - r) (x₀ + r) ⊆ oneDimEquiv '' V := fun z hz => by
      have hball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact (hr_sub hball).1
    refine Or.inl ⟨r, hr, ?_, ?_⟩
    · intro z hz
      have hzI : z ∈ Ioo (x₀ - r) (x₀ + r) := ⟨hz.1, hz.2.trans (by linarith)⟩
      have hψ_lt : ψ z < ψ x₀ := hstrict hzI ⟨by linarith, by linarith⟩ hz.2
      have hψ0 : ψ x₀ = 0 := hφ0
      have hmem : z ∈ (oneDimEquiv '' V) ∩ {y | ψ y < 0} :=
        ⟨hIoo_V hzI, show ψ z < 0 by linarith⟩
      rw [← hU_chart] at hmem
      exact hmem.2
    · rw [Set.disjoint_left]
      intro z hz hzU
      have hzI : z ∈ Ioo (x₀ - r) (x₀ + r) := ⟨(by linarith : x₀ - r < x₀).trans hz.1, hz.2⟩
      have hψ_gt : ψ x₀ < ψ z := hstrict ⟨by linarith, by linarith⟩ hzI hz.1
      have hmem : z ∈ (oneDimEquiv '' V) ∩ U := ⟨hIoo_V hzI, hzU⟩
      rw [hU_chart] at hmem
      have : ψ z < 0 := hmem.2
      have hψ0 : ψ x₀ = 0 := hφ0
      linarith

theorem hasOneDimSmoothFrontier_finite {U : Set ℝ} (hU : HasOneDimSmoothFrontier U) :
    (frontier U).Finite := by
  have hfr_cpt : IsCompact (frontier U) :=
    hU.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ x₀ : frontier U, ∃ r > 0,
      frontier U ∩ Ioo (x₀.1 - r) (x₀.1 + r) = {x₀.1} := by
    rintro ⟨x₀, hx₀⟩
    rcases hU.2.2 x₀ hx₀ with ⟨r, hr, hL, hR⟩ | ⟨r, hr, hL, hR⟩
    · refine ⟨r, hr, ?_⟩
      ext y
      refine ⟨fun ⟨hyfr, hyI⟩ => ?_, fun hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        exact ⟨hx₀, by constructor <;> linarith⟩⟩
      rcases lt_trichotomy y x₀ with hlt | rfl | hgt
      · exact False.elim (hyfr.2 (mem_interior_iff_mem_nhds.mpr
          (hU.1.mem_nhds (hL ⟨hyI.1, hlt⟩))))
      · rfl
      · have hnotcl : y ∉ closure U := fun hcl => by
          obtain ⟨z, hzI, hzU⟩ := mem_closure_iff.mp hcl _ isOpen_Ioo ⟨hgt, hyI.2⟩
          exact Set.disjoint_left.mp hR hzI hzU
        exact False.elim (hnotcl hyfr.1)
    · refine ⟨r, hr, ?_⟩
      ext y
      refine ⟨fun ⟨hyfr, hyI⟩ => ?_, fun hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        exact ⟨hx₀, by constructor <;> linarith⟩⟩
      rcases lt_trichotomy y x₀ with hlt | rfl | hgt
      · have hnotcl : y ∉ closure U := fun hcl => by
          obtain ⟨z, hzI, hzU⟩ := mem_closure_iff.mp hcl _ isOpen_Ioo ⟨hyI.1, hlt⟩
          exact Set.disjoint_left.mp hL hzI hzU
        exact False.elim (hnotcl hyfr.1)
      · rfl
      · exact False.elim (hyfr.2 (mem_interior_iff_mem_nhds.mpr
          (hU.1.mem_nhds (hR ⟨hgt, hyI.2⟩))))
  choose r hr hsing using hloc
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier U => Ioo (x.1 - r x) (x.1 + r x))
    (fun _ => isOpen_Ioo)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, by constructor <;> linarith [hr ⟨x, hx⟩]⟩)
  have hsub : frontier U ⊆ ⋃ x ∈ t, ({x.1} : Set ℝ) := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
    have : y ∈ ({x.1} : Set ℝ) := hsing x ▸ ⟨hy, hyx⟩
    exact mem_iUnion₂.mpr ⟨x, hxt, this⟩
  exact (t.finite_toSet.biUnion fun _ _ => finite_singleton _).subset hsub

theorem oneDim_boundaryOutwardUnitNormal_eq {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {y₀ : EuclideanSpace ℝ (Fin 1)}
    (hy₀ : y₀ ∈ frontier Ω) :
    (∃ r > 0, Ioo (oneDimEquiv y₀ - r) (oneDimEquiv y₀) ⊆ oneDimEquiv '' Ω ∧
        Disjoint (Ioo (oneDimEquiv y₀) (oneDimEquiv y₀ + r)) (oneDimEquiv '' Ω)) ∧
      TauCeti.PDE.boundaryOutwardUnitNormal Ω y₀ = oneDimEquiv.symm 1 ∨
    (∃ r > 0, Disjoint (Ioo (oneDimEquiv y₀ - r) (oneDimEquiv y₀)) (oneDimEquiv '' Ω) ∧
        Ioo (oneDimEquiv y₀) (oneDimEquiv y₀ + r) ⊆ oneDimEquiv '' Ω) ∧
      TauCeti.PDE.boundaryOutwardUnitNormal Ω y₀ = -(oneDimEquiv.symm 1) := by
  classical
  have hU := hasOneDimSmoothFrontier_image hΩ
  have hx₀ : oneDimEquiv y₀ ∈ frontier (oneDimEquiv '' Ω) := by
    change oneDimEquiv.toHomeomorph y₀ ∈ frontier (oneDimEquiv.toHomeomorph '' Ω)
    rw [← oneDimEquiv.toHomeomorph.image_frontier Ω]
    exact ⟨y₀, hy₀, rfl⟩
  have hunit : ∀ ν : EuclideanSpace ℝ (Fin 1), ‖ν‖ = 1 →
      ν = oneDimEquiv.symm 1 ∨ ν = -(oneDimEquiv.symm 1) := by
    intro ν hν
    have hnorm : |oneDimEquiv ν| = 1 := by
      simpa only [← oneDimEquiv.norm_map, Real.norm_eq_abs] using hν
    rcases abs_eq zero_le_one |>.mp hnorm with h1 | h1
    · left; exact oneDimEquiv.injective (by simpa using h1)
    · right; exact oneDimEquiv.injective (by simp [h1])
  have hinward_of : ∀ (ν : EuclideanSpace ℝ (Fin 1)), ‖ν‖ = 1 →
      (∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) ε, y₀ + s • ν ∈ Ω) →
      TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) ν y₀ := by
    intro ν hν hray
    rw [hΩ.isOpen.interior_eq]
    refine TauCeti.PDE.hasInwardUnitNormalAt_iff.mpr ⟨hy₀, hν, hray, fun τ hτ => ?_⟩
    have hmul : oneDimEquiv ν * oneDimEquiv τ = 0 := by
      rw [← oneDimEquiv.inner_map_map τ ν, RCLike.inner_apply, conj_trivial] at hτ
      exact hτ
    have hν0 : oneDimEquiv ν ≠ 0 := by
      intro h0
      have : ‖ν‖ = 0 := by rw [← oneDimEquiv.norm_map, h0, norm_zero]
      linarith
    have hτ0 : τ = 0 := oneDimEquiv.injective (by
      simpa using (mul_eq_zero.mp hmul).resolve_left hν0)
    subst hτ0
    exact ⟨fun _ => y₀, rfl, hasDerivAt_const 0 y₀, Eventually.of_forall fun _ => hy₀⟩
  have hchoose : ∀ (ν₀ : EuclideanSpace ℝ (Fin 1)),
      TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) ν₀ y₀ →
      (∀ ν, TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) ν y₀ → ν = ν₀) →
      TauCeti.PDE.boundaryOutwardUnitNormal Ω y₀ = -ν₀ := by
    intro ν₀ hν₀ huniq
    have hex : ∃ ν, TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) ν y₀ := ⟨ν₀, hν₀⟩
    rw [TauCeti.PDE.boundaryOutwardUnitNormal_def, TauCeti.PDE.boundaryInwardUnitNormal_def]
    simp only [hex, ↓reduceDIte]
    rw [huniq _ (Classical.choose_spec hex)]
  rcases hU.2.2 (oneDimEquiv y₀) hx₀ with ⟨r, hr, hL, hR⟩ | ⟨r, hr, hL, hR⟩
  · left
    refine ⟨⟨r, hr, hL, hR⟩, ?_⟩
    have hnorm1 : ‖-(oneDimEquiv.symm (1 : ℝ))‖ = 1 := by simp
    have hin : TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) (-(oneDimEquiv.symm 1)) y₀ := by
      refine hinward_of _ hnorm1 ⟨r, hr, fun s hs => ?_⟩
      have hmem : oneDimEquiv y₀ - s ∈ Ioo (oneDimEquiv y₀ - r) (oneDimEquiv y₀) :=
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      obtain ⟨y, hyΩ, hy_eq⟩ := hL hmem
      have : y₀ + s • (-(oneDimEquiv.symm (1 : ℝ))) = y := by
        apply oneDimEquiv.injective
        simp [hy_eq, sub_eq_add_neg]
      rwa [this]
    have huniq : ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) ν y₀ →
        ν = -(oneDimEquiv.symm 1) := by
      intro ν hν
      have hprop := TauCeti.PDE.hasInwardUnitNormalAt_iff.mp hν
      rcases hunit ν hprop.2.1 with rfl | rfl
      · obtain ⟨ε, hε, hray⟩ := hprop.2.2.1
        let s := min r ε / 2
        have hmin : 0 < min r ε := lt_min hr hε
        have hs0 : 0 < s := by dsimp [s]; positivity
        have hsr : s < r := by dsimp [s]; linarith [min_le_left r ε]
        have hsε : s < ε := by dsimp [s]; linarith [min_le_right r ε]
        have hyΩ : y₀ + s • oneDimEquiv.symm 1 ∈ Ω :=
          hΩ.isOpen.interior_eq ▸ hray s ⟨hs0, hsε⟩
        have hmemU : oneDimEquiv y₀ + s ∈ oneDimEquiv '' Ω :=
          ⟨y₀ + s • oneDimEquiv.symm 1, hyΩ, by simp⟩
        exact False.elim (Set.disjoint_left.mp hR ⟨by linarith, by linarith⟩ hmemU)
      · rfl
    simpa using hchoose _ hin huniq
  · right
    refine ⟨⟨r, hr, hL, hR⟩, ?_⟩
    have hnorm1 : ‖oneDimEquiv.symm (1 : ℝ)‖ = 1 := by simp
    have hin : TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) (oneDimEquiv.symm 1) y₀ := by
      refine hinward_of _ hnorm1 ⟨r, hr, fun s hs => ?_⟩
      have hmem : oneDimEquiv y₀ + s ∈ Ioo (oneDimEquiv y₀) (oneDimEquiv y₀ + r) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨y, hyΩ, hy_eq⟩ := hR hmem
      have : y₀ + s • oneDimEquiv.symm (1 : ℝ) = y := by
        apply oneDimEquiv.injective
        simp [hy_eq]
      rwa [this]
    have huniq : ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) ν y₀ →
        ν = oneDimEquiv.symm 1 := by
      intro ν hν
      have hprop := TauCeti.PDE.hasInwardUnitNormalAt_iff.mp hν
      rcases hunit ν hprop.2.1 with rfl | rfl
      · rfl
      · obtain ⟨ε, hε, hray⟩ := hprop.2.2.1
        let s := min r ε / 2
        have hmin : 0 < min r ε := lt_min hr hε
        have hs0 : 0 < s := by dsimp [s]; positivity
        have hsr : s < r := by dsimp [s]; linarith [min_le_left r ε]
        have hsε : s < ε := by dsimp [s]; linarith [min_le_right r ε]
        have hyΩ : y₀ + s • (-(oneDimEquiv.symm 1)) ∈ Ω :=
          hΩ.isOpen.interior_eq ▸ hray s ⟨hs0, hsε⟩
        have hmemU : oneDimEquiv y₀ - s ∈ oneDimEquiv '' Ω :=
          ⟨y₀ + s • (-(oneDimEquiv.symm 1)), hyΩ, by simp [sub_eq_add_neg]⟩
        exact False.elim (Set.disjoint_left.mp hL ⟨by linarith, by linarith⟩ hmemU)
    exact hchoose _ hin huniq

theorem oneDim_gaussGreen_ind {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfcs : HasCompactSupport f) :
    ∀ (n : ℕ) (U : Set ℝ) (hU : HasOneDimSmoothFrontier U),
      (hasOneDimSmoothFrontier_finite hU).toFinset.card = n →
      ∫ x in U, deriv f x =
        ∑ x ∈ (hasOneDimSmoothFrontier_finite hU).toFinset,
          (@ite ℝ (∃ r > 0, Ioo (x - r) x ⊆ U) (Classical.propDecidable _) 1 (-1)) * f x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU hcard
    let S := (hasOneDimSmoothFrontier_finite hU).toFinset
    by_cases hSne : S.Nonempty
    · let x₀ := S.min' hSne
      have hx₀S : x₀ ∈ S := Finset.min'_mem S hSne
      have hx₀fr : x₀ ∈ frontier U := (hasOneDimSmoothFrontier_finite hU).mem_toFinset.mp hx₀S
      have hdisj_left : Disjoint (Iio x₀) U := by
        have hnofr : ∀ y ∈ Iio x₀, y ∉ frontier U := fun y hy hyfr => by
          have hyS : y ∈ S := (hasOneDimSmoothFrontier_finite hU).mem_toFinset.mpr hyfr
          have hle := Finset.min'_le S y hyS
          exact (lt_irrefl y) (hy.trans_le hle)
        have hcl : IsClosed {y : Iio x₀ | y.1 ∈ U} := by
          rw [isClosed_induced_iff]
          refine ⟨closure U, isClosed_closure, ?_⟩
          ext ⟨y, hy⟩
          simp only [mem_preimage, mem_ofPred_eq]
          constructor
          · intro hcl
            by_contra hyU
            exact hnofr y hy ⟨hcl, by rwa [hU.1.interior_eq]⟩
          · exact fun hyU => subset_closure hyU
        have hopen : IsOpen {y : Iio x₀ | y.1 ∈ U} := hU.1.preimage continuous_subtype_val
        have : PreconnectedSpace (Iio x₀) :=
          isPreconnected_iff_preconnectedSpace.mp (convex_Iio x₀).isPreconnected
        rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
            isPreconnected_univ {y : Iio x₀ | y.1 ∈ U}ᶜ {y : Iio x₀ | y.1 ∈ U}
            hopen.isClosed_compl hcl (compl_union_self _).ge disjoint_compl_left with hem | hall
        · rw [Set.disjoint_left]
          intro y hy hyU
          have hy_mem : (⟨y, hy⟩ : Iio x₀) ∈ univ := mem_univ _
          have : (⟨y, hy⟩ : Iio x₀) ∈ {z : Iio x₀ | z.1 ∈ U}ᶜ := hem hy_mem
          exact this hyU
        · have hsub : Iio x₀ ⊆ U := fun y hy => hall (mem_univ ⟨y, hy⟩)
          have hIio_bdd : Bornology.IsBounded (Iio x₀) := hU.2.1.subset hsub
          obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hIio_bdd
          let y := min (x₀ - 1) (-R - 1)
          have hy_mem : y ∈ Iio x₀ := show y < x₀ by
            dsimp [y]
            linarith [min_le_left (x₀ - 1) (-R - 1)]
          have hy_ball := hR hy_mem
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy_ball
          have : -R ≤ y := hy_ball.1
          have : y ≤ -R - 1 := min_le_right _ _
          linarith
      obtain ⟨r₀, hr₀, hL₀, hR₀⟩ :
          ∃ r > 0, Disjoint (Ioo (x₀ - r) x₀) U ∧ Ioo x₀ (x₀ + r) ⊆ U := by
        rcases hU.2.2 x₀ hx₀fr with ⟨r, hr, hL, _⟩ | hgood
        · let y := x₀ - r / 2
          have hyU : y ∈ U := hL ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
          exact False.elim (Set.disjoint_left.mp hdisj_left
            (show y < x₀ by dsimp [y]; linarith) hyU)
        · exact hgood
      let A : Set ℝ := Uᶜ ∩ Ioi x₀
      have hAne : A.Nonempty := by
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hU.2.1
        let y := max (x₀ + 1) (R + 1)
        refine ⟨y, fun hyU => ?_, show x₀ < y by
          dsimp [y]
          linarith [le_max_left (x₀ + 1) (R + 1)]⟩
        have hy_ball := hR hyU
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy_ball
        have : y ≤ R := hy_ball.2
        have : R + 1 ≤ y := le_max_right _ _
        linarith
      have hAbdd : BddBelow A := ⟨x₀, fun _ hy => hy.2.le⟩
      let x₁ : ℝ := sInf A
      have hx₁_ge : x₀ + r₀ ≤ x₁ := by
        refine le_csInf hAne fun y hy => ?_
        by_contra hlt
        push Not at hlt
        exact hy.1 (hR₀ ⟨hy.2, hlt⟩)
      have hx₀_lt_x₁ : x₀ < x₁ := by linarith
      have hIoo_sub : Ioo x₀ x₁ ⊆ U := fun y hy => by
        by_contra hyU
        have hyA : y ∈ A := ⟨hyU, hy.1⟩
        have := csInf_le hAbdd hyA
        linarith [hy.2]
      have hx₁_fr : x₁ ∈ frontier U := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closure_iff]
          intro ε hε
          let z := max (x₀ + (x₁ - x₀) / 2) (x₁ - ε / 2)
          have hz_ge0 : x₀ + (x₁ - x₀) / 2 ≤ z := le_max_left _ _
          have hz_geε : x₁ - ε / 2 ≤ z := le_max_right _ _
          have hz_lt : z < x₁ := max_lt (by linarith) (by linarith)
          refine ⟨z, hIoo_sub ⟨by linarith, hz_lt⟩, ?_⟩
          rw [Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith, by linarith⟩
        · rw [hU.1.interior_eq]
          intro hx₁U
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU.1 x₁ hx₁U
          obtain ⟨y, hyA, hyδ⟩ := (Metric.mem_closure_iff.mp (csInf_mem_closure hAne hAbdd)) δ hδ
          exact hyA.1 (hδ_sub (by simpa [Metric.mem_ball, dist_comm] using hyδ))
      obtain ⟨r₁, hr₁, hL₁, hR₁⟩ :
          ∃ r > 0, Ioo (x₁ - r) x₁ ⊆ U ∧ Disjoint (Ioo x₁ (x₁ + r)) U := by
        rcases hU.2.2 x₁ hx₁_fr with hgood | ⟨r, hr, hL, _⟩
        · exact hgood
        · let y := x₁ - min r (x₁ - x₀) / 2
          have hm : 0 < min r (x₁ - x₀) := lt_min hr (sub_pos.mpr hx₀_lt_x₁)
          have hy_sub : y ∈ Ioo x₀ x₁ :=
            ⟨by dsimp [y]; linarith [min_le_right r (x₁ - x₀)], by dsimp [y]; linarith⟩
          have hy_L : y ∈ Ioo (x₁ - r) x₁ :=
            ⟨by dsimp [y]; linarith [min_le_left r (x₁ - x₀)], by dsimp [y]; linarith⟩
          exact False.elim (Set.disjoint_left.mp hL hy_L (hIoo_sub hy_sub))
      let U' : Set ℝ := U \ Icc x₀ x₁
      have hx₀_notU : x₀ ∉ U := fun h => hx₀fr.2 (hU.1.interior_eq.symm ▸ h)
      have hx₁_notU : x₁ ∉ U := fun h => hx₁_fr.2 (hU.1.interior_eq.symm ▸ h)
      have hU_split : U = Ioo x₀ x₁ ∪ U' := by
        ext y
        constructor
        · intro hyU
          by_cases hyI : y ∈ Ioo x₀ x₁
          · exact Or.inl hyI
          · refine Or.inr ⟨hyU, fun hyIcc => ?_⟩
            rcases eq_or_lt_of_le hyIcc.1 with rfl | hgt
            · exact hx₀_notU hyU
            · rcases eq_or_lt_of_le hyIcc.2 with rfl | hlt
              · exact hx₁_notU hyU
              · exact hyI ⟨hgt, hlt⟩
        · rintro (hyI | hyU')
          · exact hIoo_sub hyI
          · exact hyU'.1
      have hU_disj : Disjoint (Ioo x₀ x₁) U' := by
        rw [Set.disjoint_left]
        intro y hyI hyU'
        exact hyU'.2 ⟨hyI.1.le, hyI.2.le⟩
      have hW₀_disj : Disjoint (Ioo (x₀ - r₀) (x₁ + r₁)) U' := by
        rw [Set.disjoint_left]
        intro y hyW ⟨hyU, hy_notIcc⟩
        rcases lt_or_ge y x₀ with hlt₀ | hge₀
        · exact Set.disjoint_left.mp hL₀ ⟨hyW.1, hlt₀⟩ hyU
        · rcases le_or_gt y x₁ with hle₁ | hgt₁
          · exact hy_notIcc ⟨hge₀, hle₁⟩
          · exact Set.disjoint_left.mp hR₁ ⟨hgt₁, hyW.2⟩ hyU
      have hagree : ∀ y ∈ (Icc x₀ x₁)ᶜ, (y ∈ U' ↔ y ∈ U) := fun y hy => by
        rw [mem_compl_iff] at hy
        simp [U', hy]
      have hfrU' : frontier U' = frontier U \ {x₀, x₁} := by
        ext y
        by_cases hyI : y ∈ Icc x₀ x₁
        · have hyW : y ∈ Ioo (x₀ - r₀) (x₁ + r₁) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
          have hnot : y ∉ frontier U' := fun h => by
            obtain ⟨z, hzW, hzU'⟩ := mem_closure_iff.mp h.1 _ isOpen_Ioo hyW
            exact Set.disjoint_left.mp hW₀_disj hzW hzU'
          have hnotR : y ∉ frontier U \ {x₀, x₁} := fun ⟨hyfr, hyne⟩ => by
            have hyIoo : y ∈ Ioo x₀ x₁ :=
              ⟨lt_of_le_of_ne hyI.1 (Ne.symm fun h => hyne (Or.inl h)),
                lt_of_le_of_ne hyI.2 fun h => hyne (Or.inr h)⟩
            exact hyfr.2 (hU.1.interior_eq.symm ▸ hIoo_sub hyIoo)
          simp [hnot, hnotR]
        · have hVopen : IsOpen (Icc x₀ x₁)ᶜ := isClosed_Icc.isOpen_compl
          have hcl_iff : y ∈ closure U' ↔ y ∈ closure U := by
            simp only [Metric.mem_closure_iff]
            constructor
            · intro h ε hε
              obtain ⟨z, hzU', hzd⟩ := h ε hε
              exact ⟨z, hzU'.1, hzd⟩
            · intro h ε hε
              obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hVopen y hyI
              obtain ⟨z, hzU, hzd⟩ := h (min ε δ) (lt_min hε hδ)
              refine ⟨z, ⟨hzU, hδ_sub (Metric.mem_ball.mpr (by
                rw [dist_comm]; exact hzd.trans_le (min_le_right _ _)))⟩,
                hzd.trans_le (min_le_left _ _)⟩
          have hU'open : IsOpen U' := hU.1.inter hVopen
          have hint_iff : y ∈ interior U' ↔ y ∈ interior U := by
            rw [hU'open.interior_eq, hU.1.interior_eq]
            exact hagree y hyI
          have hne : y ∉ ({x₀, x₁} : Set ℝ) := by
            rintro (rfl | rfl) <;> exact hyI ⟨by linarith, by linarith⟩
          simp only [frontier, Set.mem_sdiff]
          tauto
      have hU'_smooth : HasOneDimSmoothFrontier U' := by
        refine ⟨hU.1.inter isClosed_Icc.isOpen_compl, hU.2.1.subset sdiff_subset, fun y hy => ?_⟩
        have hy_diff : y ∈ frontier U \ {x₀, x₁} := hfrU' ▸ hy
        have hy_notIcc : y ∉ Icc x₀ x₁ := by
          intro hyI
          have hnot : y ∉ frontier U' := by
            have hyW : y ∈ Ioo (x₀ - r₀) (x₁ + r₁) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
            intro h
            obtain ⟨z, hzW, hzU'⟩ := mem_closure_iff.mp h.1 _ isOpen_Ioo hyW
            exact Set.disjoint_left.mp hW₀_disj hzW hzU'
          exact hnot hy
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl y hy_notIcc
        rcases hU.2.2 y hy_diff.1 with ⟨r, hr, hL, hR⟩ | ⟨r, hr, hL, hR⟩
        · refine Or.inl ⟨min r δ, lt_min hr hδ, fun z hz =>
            ⟨hL ⟨by linarith [hz.1, min_le_left r δ], hz.2⟩,
              hδ_sub (by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hz.1, min_le_right r δ], by linarith [hz.2, hδ]⟩)⟩,
            (hR.mono_left (Ioo_subset_Ioo_right (by linarith [min_le_left r δ]))).mono_right
              sdiff_subset⟩
        · refine Or.inr ⟨min r δ, lt_min hr hδ,
            (hL.mono_left (Ioo_subset_Ioo_left (by linarith [min_le_left r δ]))).mono_right
              sdiff_subset,
            fun z hz => ⟨hR ⟨hz.1, by linarith [hz.2, min_le_left r δ]⟩,
              hδ_sub (by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hz.1, hδ], by linarith [hz.2, min_le_right r δ]⟩)⟩⟩
      let S' := (hasOneDimSmoothFrontier_finite hU'_smooth).toFinset
      have hS_eq : S = insert x₀ (insert x₁ S') := by
        ext y
        simp only [S, S', Set.Finite.mem_toFinset, Finset.mem_insert, hfrU', Set.mem_sdiff,
          mem_insert_iff, mem_singleton_iff]
        rcases eq_or_ne y x₀ with rfl | h0
        · simp [hx₀fr]
        · rcases eq_or_ne y x₁ with rfl | h1
          · simp [hx₁_fr]
          · simp [h0, h1]
      have hx₀_notS' : x₀ ∉ S' := by
        simp [S', hfrU']
      have hx₁_notS' : x₁ ∉ S' := by
        simp [S', hfrU']
      have hcard' : S'.card < n := by
        change S.card = n at hcard
        rw [← hcard, hS_eq, Finset.card_insert_of_notMem (by simp [hx₀_lt_x₁.ne, hx₀_notS']),
          Finset.card_insert_of_notMem hx₁_notS']
        omega
      have ihU' := ih S'.card hcard' U' hU'_smooth rfl
      have hderiv_int : Integrable (deriv f) volume := by
        have hcd : Continuous (deriv f) := by
          have : deriv f = fun r => fderiv ℝ f r 1 := by
            ext r; exact ((hf.differentiable one_ne_zero r).hasFDerivAt.hasDerivAt.deriv)
          rw [this]
          exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact hcd.integrable_of_hasCompactSupport (hfcs.deriv)
      have hint_Ioo : IntegrableOn (deriv f) (Ioo x₀ x₁) volume := hderiv_int.integrableOn
      have hint_U' : IntegrableOn (deriv f) U' volume := hderiv_int.integrableOn
      have hvol_split : ∫ x in U, deriv f x =
          (∫ x in Ioo x₀ x₁, deriv f x) + ∫ x in U', deriv f x := by
        rw [hU_split]
        exact setIntegral_union hU_disj hU'_smooth.1.measurableSet hint_Ioo hint_U'
      have hftc : ∫ x in Ioo x₀ x₁, deriv f x = f x₁ - f x₀ := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hx₀_lt_x₁.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
          hderiv_int.intervalIntegrable
      have hcoef₀ : (if ∃ r > 0, Ioo (x₀ - r) x₀ ⊆ U then (1 : ℝ) else -1) = -1 := by
        split_ifs with h
        · rcases h with ⟨r, hr, hsub⟩
          let y := x₀ - r / 2
          exact False.elim (Set.disjoint_left.mp hdisj_left
            (show y < x₀ by dsimp [y]; linarith)
            (hsub ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩))
        · rfl
      have hcoef₁ : (if ∃ r > 0, Ioo (x₁ - r) x₁ ⊆ U then (1 : ℝ) else -1) = 1 := by
        split_ifs with h
        · rfl
        · exact False.elim (h ⟨r₁, hr₁, hL₁⟩)
      have hsum_congr : ∑ x ∈ S', (if ∃ r > 0, Ioo (x - r) x ⊆ U' then (1 : ℝ) else -1) * f x =
          ∑ x ∈ S', (if ∃ r > 0, Ioo (x - r) x ⊆ U then (1 : ℝ) else -1) * f x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxfr' : x ∈ frontier U' :=
          (hasOneDimSmoothFrontier_finite hU'_smooth).mem_toFinset.mp hx
        have hx_notIcc : x ∉ Icc x₀ x₁ := by
          intro hyI
          have hnot : x ∉ frontier U' := by
            have hyW : x ∈ Ioo (x₀ - r₀) (x₁ + r₁) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
            intro h
            obtain ⟨z, hzW, hzU'⟩ := mem_closure_iff.mp h.1 _ isOpen_Ioo hyW
            exact Set.disjoint_left.mp hW₀_disj hzW hzU'
          exact hnot hxfr'
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl x hx_notIcc
        have hiff : (∃ r > 0, Ioo (x - r) x ⊆ U') ↔ (∃ r > 0, Ioo (x - r) x ⊆ U) := by
          constructor
          · rintro ⟨r, hr, hsub⟩
            exact ⟨r, hr, hsub.trans sdiff_subset⟩
          · rintro ⟨r, hr, hsub⟩
            refine ⟨min r δ, lt_min hr hδ, fun z hz => ⟨hsub ⟨by linarith [hz.1, min_le_left r δ],
              hz.2⟩, hδ_sub (by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hz.1, min_le_right r δ], by linarith [hz.2, hδ]⟩)⟩⟩
        simp only [hiff]
      change _ = ∑ x ∈ S, _
      rw [hvol_split, hftc, ihU', hsum_congr, hS_eq,
        Finset.sum_insert (by simp [hx₀_lt_x₁.ne, hx₀_notS']),
        Finset.sum_insert hx₁_notS', hcoef₀, hcoef₁]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hfr_empty : frontier U = ∅ := by
        rw [← (hasOneDimSmoothFrontier_finite hU).coe_toFinset]
        simp [S, hSne]
      have hclopen : IsClopen U := ⟨(isClopen_iff_frontier_eq_empty.mpr hfr_empty).1,
        (isClopen_iff_frontier_eq_empty.mpr hfr_empty).2⟩
      have hU_empty : U = ∅ := by
        rcases isClopen_iff.mp hclopen with rfl | h_univ
        · rfl
        · exfalso
          obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (h_univ ▸ hU.2.1)
          have hmem := hR (mem_univ (R + 1))
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
          linarith [hmem.2]
      simp [hU_empty]

end OneDimGreen

end Papers.arxiv_2110_12465
