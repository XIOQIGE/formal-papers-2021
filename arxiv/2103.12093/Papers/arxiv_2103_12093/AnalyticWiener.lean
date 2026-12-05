module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Lassalle, "Contraction criteria for
   Brownian filtrations samplings", arXiv:2103.12093, https://arxiv.org/abs/2103.12093. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12093.Defs
public import PaperLib.Probability.Gaussian.AbstractWiener
public import PaperLib.Probability.Gaussian.CameronMartinSpace
public import PaperLib.Analysis.TimeScales.GuseinovMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Analytic Structure of the Sampled Wiener Measure

This module formalizes Sections 3.1, 3.3, and 4.1 of Rémi Lassalle, *Contraction criteria for
Brownian filtrations samplings* (`arXiv:2103.12093`):

* **Proposition 3.1 (`JDEF`)**: the restriction operator `restrictCM` (`J|_{H¹}`) from
  `CameronMartinSpace` to `SampledCameronMartin 𝕋 h𝕋`, together with its isometric adjoint
  `restrictCMAdjoint` (`J|_{H¹}⋆`), evaluation formulas on and off `𝕋`, and right-inverse
  property `restrictCM ∘ restrictCMAdjoint = id`.
* **Proposition 3.2 (`abstractWiener`)**: density of `SampledCameronMartin.toZeroPath 𝕋 h𝕋`,
  Riesz-dual compatibility (`identif1`), the dual characteristic function (`caracteristicdelta`),
  and the Abstract Wiener Space theorem `isAbstractWienerSpace_sampledWienerMeasure`.
* **Proposition 3.3**: the sampled Paley–Wiener stochastic integral `paleyWienerIso` and its
  explicit evaluation on indicator Cameron–Martin elements `indicatorCM 𝕋 h𝕋 s t`.
* **Theorem 4.1 (`HCMtheorem`)**: the `H_𝕋`-Cameron–Martin–Segal quasi-invariance, equivalence,
  Radon–Nikodym density, and singularity dichotomy for `sampledWienerMeasure 𝕋 h𝕋`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Topology
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology unitInterval
open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_12093

open scoped Papers.arxiv_2103_12093

/-! ### 1. Time-Scale Jump Helpers and Proposition 3.1 (`JDEF`) -/

/-- For every `t ∈ [0, 1]`, its backward jump `𝕋.rho t` belongs to `𝕋`. -/
theorem rho_mem_unitInterval (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 𝕋.rho t ∈ 𝕋 :=
  (TimeScale.rho_mem_Icc h𝕋.zero_mem h𝕋.subset_Icc ht).2

/-- If `t ∈ [0, 1]` does not belong to `𝕋`, then `𝕋.rho t` is right-scattered and
`t < 𝕋.sigma (𝕋.rho t)`. -/
theorem isRightScattered_rho_and_lt_sigma_of_notMem (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {t : unitInterval} (ht : (t : ℝ) ∉ 𝕋) :
    𝕋.IsRightScattered (𝕋.rho t.1) ∧ (t : ℝ) < 𝕋.sigma (𝕋.rho t.1) := by
  have ht_lt_one : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.2.2 fun h1 ↦ ht (h1 ▸ h𝕋.one_mem)
  have ht_mem : (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 \ (𝕋 : Set ℝ) := ⟨⟨t.2.1, ht_lt_one⟩, ht⟩
  rw [TimeScale.Ico_diff_carrier_eq_biUnion h𝕋.zero_mem h𝕋.one_mem] at ht_mem
  simp only [Set.mem_iUnion, Set.mem_inter_iff, TimeScale.mem_rightScatteredSet_iff,
    Set.mem_Ico, Set.mem_Ioo, exists_prop] at ht_mem
  obtain ⟨s, ⟨hs_rs, _⟩, hs_oo⟩ := ht_mem
  have hrho : 𝕋.rho t.1 = s := TimeScale.rho_eq_of_mem_Ioo_sigma hs_rs.1 hs_oo
  rw [hrho]
  exact ⟨hs_rs, hs_oo.2⟩

/-- If `t ∈ [0, 1]` does not belong to `𝕋`, then `𝕋.rho t` is right-scattered in `𝕋`. -/
theorem isRightScattered_rho_of_notMem (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {t : unitInterval} (ht : (t : ℝ) ∉ 𝕋) : 𝕋.IsRightScattered (𝕋.rho t.1) :=
  (isRightScattered_rho_and_lt_sigma_of_notMem 𝕋 h𝕋 ht).1

private noncomputable def rhoProj (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (x : ℝ) : 𝕋 :=
  ⟨𝕋.rho (Set.projIcc (0 : ℝ) 1 zero_le_one x),
    rho_mem_unitInterval 𝕋 h𝕋 (Set.projIcc (0 : ℝ) 1 zero_le_one x).2⟩

private lemma measurable_rhoProj (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Measurable (rhoProj 𝕋 h𝕋) :=
  (𝕋.measurable_rho.comp (continuous_subtype_val.comp continuous_projIcc).measurable).subtype_mk

private lemma measurePreserving_rhoProj (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    MeasurePreserving (rhoProj 𝕋 h𝕋) (volume.restrict (Set.Icc (0 : ℝ) 1)) 𝕋.deltaSubMeasure := by
  refine ⟨measurable_rhoProj 𝕋 h𝕋, ?_⟩
  ext s hs
  have hs_img : MeasurableSet (Subtype.val '' s) :=
    (MeasurableEmbedding.subtype_coe 𝕋.measurableSet).measurableSet_image.mpr hs
  rw [Measure.map_apply (measurable_rhoProj 𝕋 h𝕋) hs, TimeScale.deltaSubMeasure_apply hs,
    ← TimeScale.map_rho_volume_restrict_Icc h𝕋.zero_mem h𝕋.one_mem h𝕋.subset_Icc,
    Measure.map_apply 𝕋.measurable_rho hs_img]
  refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp only [Set.mem_preimage, Set.mem_image, rhoProj, Set.projIcc_of_mem zero_le_one hx,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun h ↦ ⟨rho_mem_unitInterval 𝕋 h𝕋 hx, h⟩, fun ⟨_, h⟩ ↦ h⟩

private noncomputable def restrictCMAdjointLI (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    SampledCameronMartin 𝕋 h𝕋 →ₗᵢ[ℝ] CameronMartinSpace :=
  cameronMartinDerivEquiv.symm.toLinearIsometry.comp
    ((Lp.compMeasurePreservingₗᵢ ℝ (rhoProj 𝕋 h𝕋) (measurePreserving_rhoProj 𝕋 h𝕋)).comp
      (SampledCameronMartin.derivEquiv 𝕋 h𝕋).toLinearIsometry)

/-- The isometric adjoint `J|_{H¹}⋆ : H_𝕋 →L[ℝ] H¹` of `restrictCM`, mapping `h` to the
Cameron–Martin element on `[0, 1]` with weak derivative `s ↦ h^Δ(ρ(s))`. -/
noncomputable def restrictCMAdjoint (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    SampledCameronMartin 𝕋 h𝕋 →L[ℝ] CameronMartinSpace :=
  (restrictCMAdjointLI 𝕋 h𝕋).toContinuousLinearMap

private lemma restrictCMAdjoint_deriv_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) :
    (restrictCMAdjoint 𝕋 h𝕋 h).deriv =
      Lp.compMeasurePreserving (rhoProj 𝕋 h𝕋) (measurePreserving_rhoProj 𝕋 h𝕋) h.deriv := by
  change (cameronMartinDerivEquiv.symm
    (Lp.compMeasurePreservingₗᵢ ℝ (rhoProj 𝕋 h𝕋) (measurePreserving_rhoProj 𝕋 h𝕋)
      (SampledCameronMartin.derivEquiv 𝕋 h𝕋 h))).deriv = _
  rw [SampledCameronMartin.derivEquiv_apply, cameronMartinDerivEquiv_symm_apply]
  rfl

/-- Almost everywhere on `[0, 1]`, the weak derivative of `restrictCMAdjoint 𝕋 h𝕋 h` agrees
with `s ↦ h.deriv ⟨𝕋.rho (Set.projIcc 0 1 zero_le_one s), ...⟩`. -/
theorem restrictCMAdjoint_deriv_ae (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) :
    ((restrictCMAdjoint 𝕋 h𝕋 h).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun s ↦ h.deriv ⟨𝕋.rho (Set.projIcc (0 : ℝ) 1 zero_le_one s),
        rho_mem_unitInterval 𝕋 h𝕋 (Set.projIcc (0 : ℝ) 1 zero_le_one s).2⟩ := by
  rw [restrictCMAdjoint_deriv_eq]
  exact Lp.coeFn_compMeasurePreserving h.deriv (measurePreserving_rhoProj 𝕋 h𝕋)

/-- `restrictCMAdjoint 𝕋 h𝕋` preserves norms (`‖J|_{H¹}⋆ h‖ = ‖h‖`). -/
theorem norm_restrictCMAdjoint (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) :
    ‖restrictCMAdjoint 𝕋 h𝕋 h‖ = ‖h‖ :=
  (restrictCMAdjointLI 𝕋 h𝕋).norm_map h

/-- `restrictCMAdjoint 𝕋 h𝕋` is an isometry into `CameronMartinSpace`. -/
theorem isometry_restrictCMAdjoint (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Isometry (restrictCMAdjoint 𝕋 h𝕋) :=
  (restrictCMAdjointLI 𝕋 h𝕋).isometry

private lemma inner_restrictCMAdjoint (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h₁ h₂ : SampledCameronMartin 𝕋 h𝕋) :
    ⟪restrictCMAdjoint 𝕋 h𝕋 h₁, restrictCMAdjoint 𝕋 h𝕋 h₂⟫ = ⟪h₁, h₂⟫ :=
  (restrictCMAdjointLI 𝕋 h𝕋).inner_map_map h₁ h₂

/-- The restriction operator `J|_{H¹} : H¹ →L[ℝ] H_𝕋` between Cameron–Martin spaces. -/
noncomputable def restrictCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    CameronMartinSpace →L[ℝ] SampledCameronMartin 𝕋 h𝕋 :=
  ContinuousLinearMap.adjoint (restrictCMAdjoint 𝕋 h𝕋)

/-- Definitional formula for `restrictCM`. -/
theorem restrictCM_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    restrictCM 𝕋 h𝕋 = ContinuousLinearMap.adjoint (restrictCMAdjoint 𝕋 h𝕋) := by
  rfl

/-- `restrictCMAdjoint 𝕋 h𝕋` is the Hilbert-space adjoint of `restrictCM 𝕋 h𝕋`. -/
theorem restrictCMAdjoint_eq_adjoint (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    restrictCMAdjoint 𝕋 h𝕋 = ContinuousLinearMap.adjoint (restrictCM 𝕋 h𝕋) :=
  (ContinuousLinearMap.adjoint_adjoint (restrictCMAdjoint 𝕋 h𝕋)).symm

/-- Adjoint inner-product relation `⟪restrictCM h₁, h₂⟫ = ⟪h₁, restrictCMAdjoint h₂⟫`. -/
theorem inner_restrictCM_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h₁ : CameronMartinSpace) (h₂ : SampledCameronMartin 𝕋 h𝕋) :
    ⟪restrictCM 𝕋 h𝕋 h₁, h₂⟫ = ⟪h₁, restrictCMAdjoint 𝕋 h𝕋 h₂⟫ :=
  ContinuousLinearMap.adjoint_inner_left (restrictCMAdjoint 𝕋 h𝕋) h₂ h₁

/-- `restrictCMAdjoint 𝕋 h𝕋` is a right inverse to `restrictCM 𝕋 h𝕋`. -/
theorem restrictCM_comp_restrictCMAdjoint (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) :
    restrictCM 𝕋 h𝕋 (restrictCMAdjoint 𝕋 h𝕋 h) = h := by
  refine ext_inner_right ℝ fun h' ↦ ?_
  rw [inner_restrictCM_eq, inner_restrictCMAdjoint]

/-- The restriction operator `restrictCM : H¹ →L[ℝ] H_𝕋` is surjective. -/
theorem restrictCM_surjective (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Function.Surjective (restrictCM 𝕋 h𝕋) := fun h ↦
  ⟨restrictCMAdjoint 𝕋 h𝕋 h, restrictCM_comp_restrictCMAdjoint 𝕋 h𝕋 h⟩

private noncomputable def indSampledCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (S : Set 𝕋) (hS : MeasurableSet S) : SampledCameronMartin 𝕋 h𝕋 :=
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  ⟨indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℝ)⟩

private lemma inner_indSampledCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {S : Set 𝕋} (hS : MeasurableSet S) (h : SampledCameronMartin 𝕋 h𝕋) :
    ⟪indSampledCM 𝕋 h𝕋 S hS, h⟫ = ∫ s in S, h.deriv s ∂𝕋.deltaSubMeasure := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  rw [SampledCameronMartin.inner_def, L2.inner_def]
  have h_ae :
      (fun s : 𝕋 ↦ ⟪((indSampledCM 𝕋 h𝕋 S hS).deriv : 𝕋 → ℝ) s, h.deriv s⟫) =ᵐ[𝕋.deltaSubMeasure]
        S.indicator (fun s ↦ h.deriv s) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := 𝕋.deltaSubMeasure)
      (s := S) (hs := hS) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with s hs
    change ⟪(indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℝ) : 𝕋 → ℝ) s, h.deriv s⟫ =
      S.indicator (fun s ↦ h.deriv s) s
    rw [hs]
    by_cases hmem : s ∈ S <;> simp [hmem]
  rw [integral_congr_ae h_ae, integral_indicator hS]

private lemma preimage_rhoProj_Ico_ae_eq_Ioc (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    ((rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t : Set ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.Ioc (0 : ℝ) t.1 := by
  have hsub1 : Set.Ico (0 : ℝ) t.1 ⊆
      Set.Icc (0 : ℝ) 1 ∩ (rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t := by
    intro s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans (h𝕋.mem_unitInterval t).2⟩
    refine ⟨hs01, ?_⟩
    simp only [Set.mem_preimage, Set.mem_Ico, rhoProj, Set.projIcc_of_mem zero_le_one hs01]
    exact ⟨h𝕋.t0_le _, (𝕋.rho_le s).trans_lt hs.2⟩
  have hsub2 : Set.Icc (0 : ℝ) 1 ∩ (rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t ⊆
      Set.Icc (0 : ℝ) t.1 := by
    intro s ⟨hs01, hs_pre⟩
    simp only [Set.mem_preimage, Set.mem_Ico, rhoProj,
      Set.projIcc_of_mem zero_le_one hs01] at hs_pre
    refine ⟨hs01.1, ?_⟩
    by_contra hgt
    push Not at hgt
    exact not_le_of_gt hs_pre.2 (TimeScale.le_rho_of_mem_of_lt t.2 hgt)
  have hIco_ae : (Set.Ico (0 : ℝ) t.1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) t.1 :=
    Ico_ae_eq_Ioc
  have hIcc_ae : (Set.Icc (0 : ℝ) t.1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) t.1 :=
    Ioc_ae_eq_Icc.symm
  have h_vol_ae :
      (Set.Icc (0 : ℝ) 1 ∩ (rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t : Set ℝ) =ᵐ[volume]
        Set.Ioc (0 : ℝ) t.1 := by
    rw [ae_eq_set] at hIco_ae hIcc_ae ⊢
    exact ⟨measure_mono_null (Set.sdiff_subset_sdiff_left hsub2) hIcc_ae.1,
      measure_mono_null (Set.sdiff_subset_sdiff_right hsub1) hIco_ae.2⟩
  have h_res_ae :
      (Set.Icc (0 : ℝ) 1 ∩ (rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t : Set ℝ)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] Set.Ioc (0 : ℝ) t.1 :=
    ae_restrict_of_ae h_vol_ae
  have h_inter_ae :
      ((rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t : Set ℝ)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        (Set.Icc (0 : ℝ) 1 ∩ (rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t : Set ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp [hs]
  exact h_inter_ae.trans h_res_ae

/-- Compatibility of `restrictCM` (`J|_{H¹}`) with path restriction `restrictMap`:
`toZeroPath 𝕋 h𝕋 (restrictCM 𝕋 h𝕋 h) = restrictMap 𝕋 h𝕋 (cameronMartinEmb h)`. -/
theorem toZeroPath_restrictCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : CameronMartinSpace) :
    SampledCameronMartin.toZeroPath 𝕋 h𝕋 (restrictCM 𝕋 h𝕋 h) =
      restrictMap 𝕋 h𝕋 (cameronMartinEmb h) := by
  ext t
  rw [SampledCameronMartin.toZeroPath_apply, restrictMap_apply, cameronMartinEmb_apply,
    h𝕋.toUnitInterval_apply]
  let ind := indSampledCM 𝕋 h𝕋 (Set.Ico h𝕋.t0 t) measurableSet_Ico
  calc
    ∫ s in Set.Ico h𝕋.t0 t, (restrictCM 𝕋 h𝕋 h).deriv s ∂𝕋.deltaSubMeasure
      = ⟪ind, restrictCM 𝕋 h𝕋 h⟫ := (inner_indSampledCM 𝕋 h𝕋 measurableSet_Ico _).symm
    _ = ⟪restrictCM 𝕋 h𝕋 h, ind⟫ := real_inner_comm _ _
    _ = ⟪h, restrictCMAdjoint 𝕋 h𝕋 ind⟫ := inner_restrictCM_eq 𝕋 h𝕋 h ind
    _ = ∫ s in Set.Icc (0 : ℝ) 1, h.deriv s * (restrictCMAdjoint 𝕋 h𝕋 ind).deriv s :=
        inner_cameronMartin h (restrictCMAdjoint 𝕋 h𝕋 ind)
    _ = ∫ s in Set.Icc (0 : ℝ) 1,
          h.deriv s * (Set.Ico h𝕋.t0 t).indicator (fun _ ↦ (1 : ℝ)) (rhoProj 𝕋 h𝕋 s) := by
        have h_ind_ae :
            ((restrictCMAdjoint 𝕋 h𝕋 ind).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
              fun s ↦ (Set.Ico h𝕋.t0 t).indicator (fun _ ↦ (1 : ℝ)) (rhoProj 𝕋 h𝕋 s) := by
          have h1 : (ind.deriv : 𝕋 → ℝ) =ᵐ[𝕋.deltaSubMeasure]
              (Set.Ico h𝕋.t0 t).indicator (fun _ ↦ (1 : ℝ)) := by
            have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
            exact indicatorConstLp_coeFn (p := 2) (μ := 𝕋.deltaSubMeasure)
              (s := Set.Ico h𝕋.t0 t) (hs := measurableSet_Ico) (hμs := measure_ne_top _ _)
              (c := (1 : ℝ))
          have h2 := (measurePreserving_rhoProj 𝕋 h𝕋).quasiMeasurePreserving.ae_eq_comp h1
          rw [restrictCMAdjoint_deriv_eq]
          exact (Lp.coeFn_compMeasurePreserving ind.deriv
            (measurePreserving_rhoProj 𝕋 h𝕋)).trans h2
        refine integral_congr_ae ?_
        filter_upwards [h_ind_ae] with s hs
        rw [hs]
    _ = ∫ s in Set.Icc (0 : ℝ) 1,
          ((rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t).indicator (fun s ↦ h.deriv s) s := by
        refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun s _ ↦ ?_)
        by_cases hmem : rhoProj 𝕋 h𝕋 s ∈ Set.Ico h𝕋.t0 t
        · simp [hmem]
        · simp [hmem]
    _ = ∫ s in Set.Icc (0 : ℝ) 1, (Set.Ioc (0 : ℝ) t.1).indicator (fun s ↦ h.deriv s) s := by
        have h_ind_ae :
            ((rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t).indicator (fun s ↦ h.deriv s)
              =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
              (Set.Ioc (0 : ℝ) t.1).indicator (fun s ↦ h.deriv s) := by
          filter_upwards [preimage_rhoProj_Ico_ae_eq_Ioc 𝕋 h𝕋 t] with s hs
          by_cases h1 : s ∈ (rhoProj 𝕋 h𝕋) ⁻¹' Set.Ico h𝕋.t0 t
          · have h2 : s ∈ Set.Ioc (0 : ℝ) t.1 := by simpa [h1] using hs
            simp [h1, h2]
          · have h2 : s ∉ Set.Ioc (0 : ℝ) t.1 := by simpa [h1] using hs
            simp [h1, h2]
        exact integral_congr_ae h_ind_ae
    _ = ∫ s in Set.Ioc (0 : ℝ) t.1, h.deriv s := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        have hinter : Set.Ioc (0 : ℝ) t.1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) t.1 :=
          Set.inter_eq_left.2 fun s hs ↦ ⟨hs.1.le, hs.2.trans (h𝕋.mem_unitInterval t).2⟩
        rw [hinter]

/-- Applying `restrictMap` to `cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h)` recovers
`SampledCameronMartin.toZeroPath 𝕋 h𝕋 h`. -/
theorem restrictMap_cameronMartinEmb_restrictCMAdjoint (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) :
    restrictMap 𝕋 h𝕋 (cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h)) =
      SampledCameronMartin.toZeroPath 𝕋 h𝕋 h := by
  rw [← toZeroPath_restrictCM 𝕋 h𝕋 (restrictCMAdjoint 𝕋 h𝕋 h),
    restrictCM_comp_restrictCMAdjoint 𝕋 h𝕋 h]

/-- At any `t : 𝕋`, `cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h)` agrees with
`SampledCameronMartin.toZeroPath 𝕋 h𝕋 h` at `t`. -/
theorem cameronMartinEmb_restrictCMAdjoint_apply_mem (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) (t : 𝕋) :
    (cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h) : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) =
      (SampledCameronMartin.toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) t := by
  rw [← restrictMap_apply 𝕋 h𝕋 (cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h)) t,
    restrictMap_cameronMartinEmb_restrictCMAdjoint 𝕋 h𝕋 h]

/-- Outside `𝕋`, `cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h)` linearly interpolates on
`(ρ(t), σ(ρ(t))]` with slope `derivAtRS h ⟨𝕋.rho t, ...⟩`. -/
theorem cameronMartinEmb_restrictCMAdjoint_apply_notMem (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) {t : unitInterval} (ht : (t : ℝ) ∉ 𝕋) :
    let a : 𝕋 := ⟨𝕋.rho t.1, rho_mem_unitInterval 𝕋 h𝕋 t.2⟩
    (cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h) : C(unitInterval, ℝ)) t =
      (SampledCameronMartin.toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) a +
        ((t : ℝ) - a.1) * SampledCameronMartin.derivAtRS h a := by
  intro a
  obtain ⟨ha_rs, ht_sig⟩ := isRightScattered_rho_and_lt_sigma_of_notMem 𝕋 h𝕋 ht
  let a_ui : unitInterval := h𝕋.toUnitInterval a
  have ha_le : a_ui ≤ t := Subtype.coe_le_coe.mp (by
    rw [h𝕋.toUnitInterval_apply]
    exact 𝕋.rho_le t.1)
  have hsub := cameronMartinEmb_sub_apply (restrictCMAdjoint 𝕋 h𝕋 h) ha_le
  have hmem := cameronMartinEmb_restrictCMAdjoint_apply_mem 𝕋 h𝕋 h a
  rw [h𝕋.toUnitInterval_apply] at hsub
  have h_Ioc_sub : Set.Ioc a.1 (t : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(h𝕋.mem_unitInterval a).1.trans hs.1.le, hs.2.trans t.2.2⟩
  have h_ae :
      ∀ᵐ s ∂(volume.restrict (Set.Ioc a.1 (t : ℝ))),
        (restrictCMAdjoint 𝕋 h𝕋 h).deriv s = SampledCameronMartin.derivAtRS h a := by
    have h1 := ae_restrict_of_ae_restrict_of_subset h_Ioc_sub (restrictCMAdjoint_deriv_ae 𝕋 h𝕋 h)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with s hs hs_mem
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := h_Ioc_sub hs_mem
    have hs_oo : s ∈ Set.Ioo a.1 (𝕋.sigma a.1) := ⟨hs_mem.1, hs_mem.2.trans_lt ht_sig⟩
    have hrho_s : 𝕋.rho s = a.1 := TimeScale.rho_eq_of_mem_Ioo_sigma a.2 hs_oo
    have h_sub_eq :
        (⟨𝕋.rho (Set.projIcc (0 : ℝ) 1 zero_le_one s),
          rho_mem_unitInterval 𝕋 h𝕋 (Set.projIcc (0 : ℝ) 1 zero_le_one s).2⟩ : 𝕋) = a := by
      ext
      simp only [Set.projIcc_of_mem zero_le_one hs01, hrho_s]
    rw [hs, h_sub_eq]
    exact SampledCameronMartin.derivAtRS_eq_of_ae_eq h Filter.EventuallyEq.rfl ha_rs
  have hint :
      ∫ s in Set.Ioc a.1 (t : ℝ), (restrictCMAdjoint 𝕋 h𝕋 h).deriv s =
        ((t : ℝ) - a.1) * SampledCameronMartin.derivAtRS h a := by
    have ha_le' : (a : ℝ) ≤ (t : ℝ) := by
      simpa [a_ui, h𝕋.toUnitInterval_apply] using Subtype.coe_le_coe.mpr ha_le
    rw [integral_congr_ae h_ae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 ha_le')]
  change (cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h) : C(unitInterval, ℝ)) t -
      (cameronMartinEmb (restrictCMAdjoint 𝕋 h𝕋 h) : C(unitInterval, ℝ)) a_ui =
    ∫ s in Set.Ioc (a : ℝ) (t : ℝ), (restrictCMAdjoint 𝕋 h𝕋 h).deriv s at hsub
  linarith [hsub, hmem, hint]

/-- At any right-scattered point `t : 𝕋`, the delta derivative `(restrictCM h).deriv t` equals
the difference quotient `(cameronMartinEmb h (σ t) - cameronMartinEmb h t) / μ(t)`. -/
theorem restrictCM_deriv_of_isRightScattered (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : CameronMartinSpace) {t : 𝕋} (ht : 𝕋.IsRightScattered t.1) :
    (restrictCM 𝕋 h𝕋 h).deriv t =
      ((cameronMartinEmb h : C(unitInterval, ℝ))
          (h𝕋.toUnitInterval ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩) -
        (cameronMartinEmb h : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t)) / 𝕋.mu t.1 := by
  have h1 :=
    SampledCameronMartin.derivAtRS_eq_of_ae_eq (restrictCM 𝕋 h𝕋 h) Filter.EventuallyEq.rfl ht
  rw [h1, SampledCameronMartin.derivAtRS_def, toZeroPath_restrictCM 𝕋 h𝕋 h,
    restrictMap_apply, restrictMap_apply]

/-! ### 2. Proposition 3.2 (`abstractWiener`) -/

/-- The canonical embedding `SampledCameronMartin.toZeroPath 𝕋 h𝕋 : H_𝕋 →L[ℝ] C_𝕋` has dense
range in `ZeroPathSpace 𝕋 h𝕋`. -/
theorem denseRange_toZeroPath (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    DenseRange (SampledCameronMartin.toZeroPath 𝕋 h𝕋) := by
  have hcomp : DenseRange (restrictMap 𝕋 h𝕋 ∘ cameronMartinEmb) :=
    (restrictMap_surjective 𝕋 h𝕋).denseRange.comp denseRange_cameronMartinEmb
      (restrictMap 𝕋 h𝕋).continuous
  refine hcomp.mono ?_
  rintro _ ⟨h, rfl⟩
  exact ⟨restrictCM 𝕋 h𝕋 h, toZeroPath_restrictCM 𝕋 h𝕋 h⟩

/-- Riesz-dual compatibility under path restriction `restrictMap 𝕋 h𝕋`. -/
theorem rieszDual_comp_restrictMap (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) [CompactSpace 𝕋]
    (l : StrongDual ℝ (ZeroPathSpace 𝕋 h𝕋)) :
    rieszDual cameronMartinEmb (l.comp (restrictMap 𝕋 h𝕋)) =
      restrictCMAdjoint 𝕋 h𝕋 (rieszDual (SampledCameronMartin.toZeroPath 𝕋 h𝕋) l) := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_rieszDual_left, ContinuousLinearMap.comp_apply, ← toZeroPath_restrictCM 𝕋 h𝕋 h,
    ← inner_rieszDual_left (SampledCameronMartin.toZeroPath 𝕋 h𝕋) l (restrictCM 𝕋 h𝕋 h)]
  rw [real_inner_comm, inner_restrictCM_eq 𝕋 h𝕋 h, real_inner_comm]

/-- Dual characteristic function formula for `sampledWienerMeasure 𝕋 h𝕋`. -/
theorem charFunDual_sampledWienerMeasure (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    [CompactSpace 𝕋] (l : StrongDual ℝ (ZeroPathSpace 𝕋 h𝕋)) :
    charFunDual (sampledWienerMeasure 𝕋 h𝕋) l =
      Complex.exp (-(‖rieszDual (SampledCameronMartin.toZeroPath 𝕋 h𝕋) l‖ ^ 2 : ℂ) / 2) := by
  rw [sampledWienerMeasure_def, charFunDual_map, charFunDual_stdWienerZeroMeasure]
  change Complex.exp (-(‖rieszDual cameronMartinEmb (l.comp (restrictMap 𝕋 h𝕋))‖ ^ 2 : ℂ) / 2) =
    _
  rw [rieszDual_comp_restrictMap, norm_restrictCMAdjoint]

/-- `(SampledCameronMartin 𝕋 h𝕋, ZeroPathSpace 𝕋 h𝕋, sampledWienerMeasure 𝕋 h𝕋)` with canonical
embedding `SampledCameronMartin.toZeroPath 𝕋 h𝕋` is an Abstract Wiener Space. -/
theorem isAbstractWienerSpace_sampledWienerMeasure (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    [CompactSpace 𝕋] :
    IsAbstractWienerSpace (SampledCameronMartin.toZeroPath 𝕋 h𝕋) (sampledWienerMeasure 𝕋 h𝕋) where
  injective := SampledCameronMartin.toZeroPath_injective 𝕋 h𝕋
  denseRange := denseRange_toZeroPath 𝕋 h𝕋
  isProbabilityMeasure := inferInstance
  charFunDual_eq := charFunDual_sampledWienerMeasure 𝕋 h𝕋

/-! ### 3. Paley–Wiener Stochastic Integral and Proposition 3.3 -/

/-- The Paley–Wiener stochastic integral `I_𝕋 : H_𝕋 →ₗᵢ[ℝ] L²(μ_𝕋)` for the sampled Wiener
measure. -/
noncomputable def paleyWienerIso (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    SampledCameronMartin 𝕋 h𝕋 →ₗᵢ[ℝ] Lp ℝ 2 (sampledWienerMeasure 𝕋 h𝕋) :=
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  (isAbstractWienerSpace_sampledWienerMeasure 𝕋 h𝕋).paleyWienerIso

/-- Definitional formula for `paleyWienerIso`. -/
theorem paleyWienerIso_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    have : CompactSpace 𝕋 := h𝕋.compactSpace
    paleyWienerIso 𝕋 h𝕋 = (isAbstractWienerSpace_sampledWienerMeasure 𝕋 h𝕋).paleyWienerIso := by
  rfl

/-- The element of `SampledCameronMartin 𝕋 h𝕋` whose delta derivative is the indicator
`Set.indicator (Set.Ioc s t) (fun _ ↦ (1 : ℝ))` in `L²(𝕋, λ_Δ)`. -/
noncomputable def indicatorCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (s t : 𝕋) :
    SampledCameronMartin 𝕋 h𝕋 :=
  indSampledCM 𝕋 h𝕋 (Set.Ioc s t) measurableSet_Ioc

/-- Almost everywhere with respect to `λ_Δ`, the derivative of `indicatorCM 𝕋 h𝕋 s t` equals
`Set.indicator (Set.Ioc s t) (fun _ ↦ 1)`. -/
theorem indicatorCM_deriv_ae (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (s t : 𝕋) :
    ((indicatorCM 𝕋 h𝕋 s t).deriv : 𝕋 → ℝ) =ᵐ[𝕋.deltaSubMeasure]
      (Set.Ioc s t).indicator (fun _ ↦ (1 : ℝ)) := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  exact indicatorConstLp_coeFn (p := 2) (μ := 𝕋.deltaSubMeasure) (s := Set.Ioc s t)
    (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))

/-- Graininess identity `t + μ(t) = σ(t)`. -/
theorem add_mu_eq_sigma (𝕋 : TimeScale) (t : ℝ) : t + 𝕋.mu t = 𝕋.sigma t := by
  rw [TimeScale.mu_def]
  ring

private lemma Ioc_ae_eq_Ico_sigma (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (s t : 𝕋) :
    (Set.Ioc s t : Set 𝕋) =ᵐ[𝕋.deltaSubMeasure]
      Set.Ico ⟨𝕋.sigma s.1, h𝕋.sigma_mem s.2⟩ ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ := by
  let s' : 𝕋 := ⟨𝕋.sigma s.1, h𝕋.sigma_mem s.2⟩
  let t' : 𝕋 := ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩
  have hs_null : (Set.Ioc s t \ Set.Ico s' t' : Set 𝕋) ⊆ {t} := by
    intro u ⟨⟨hsu, hut⟩, hnot⟩
    rw [Set.mem_singleton_iff]
    by_contra hut_ne
    have hut_lt : u < t := lt_of_le_of_ne hut hut_ne
    have hu_lt_t' : u < t' := hut_lt.trans_le (𝕋.le_sigma t.1)
    have hs'_le_u : s' ≤ u := TimeScale.sigma_le_of_mem_of_lt u.2 hsu
    exact hnot ⟨hs'_le_u, hu_lt_t'⟩
  have ht_null : (Set.Ico s' t' \ Set.Ioc s t : Set 𝕋) ⊆ {s} := by
    intro u ⟨⟨hs'_le_u, hu_lt_t'⟩, hnot⟩
    rw [Set.mem_singleton_iff]
    by_contra hus_ne
    have hsu_le : s ≤ u := (𝕋.le_sigma s.1).trans hs'_le_u
    have hsu_lt : s < u := lt_of_le_of_ne hsu_le (fun h ↦ hus_ne h.symm)
    have hut : u ≤ t := by
      by_contra hgt
      push Not at hgt
      exact not_le_of_gt hu_lt_t' (TimeScale.sigma_le_of_mem_of_lt u.2 hgt)
    exact hnot ⟨hsu_lt, hut⟩
  have hdiff1 : 𝕋.deltaSubMeasure (Set.Ioc s t \ Set.Ico s' t') = 0 := by
    by_cases hmem : t ∈ Set.Ioc s t \ Set.Ico s' t'
    · have hmu0 : 𝕋.mu t.1 = 0 := by
        have hs'_le_t : s' ≤ t := TimeScale.sigma_le_of_mem_of_lt t.2 hmem.1.1
        have hlt_t' : ¬ t < t' := fun h ↦ hmem.2 ⟨hs'_le_t, h⟩
        rw [TimeScale.mu_def]
        have hsig_eq : 𝕋.sigma t.1 = t.1 := le_antisymm (not_lt.1 hlt_t') (𝕋.le_sigma t.1)
        rw [hsig_eq, sub_self]
      have hsing : 𝕋.deltaSubMeasure {t} = 0 := by
        rw [TimeScale.deltaSubMeasure_singleton, hmu0, ENNReal.ofReal_zero]
      exact measure_mono_null hs_null hsing
    · have hempty : (Set.Ioc s t \ Set.Ico s' t' : Set 𝕋) = ∅ := by
        ext u
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hu
        have hu_t : u = t := hs_null hu
        exact hmem (hu_t ▸ hu)
      rw [hempty, measure_empty]
  have hdiff2 : 𝕋.deltaSubMeasure (Set.Ico s' t' \ Set.Ioc s t) = 0 := by
    by_cases hmem : s ∈ Set.Ico s' t' \ Set.Ioc s t
    · have hmu0 : 𝕋.mu s.1 = 0 := by
        have hs'_le_s : s' ≤ s := hmem.1.1
        rw [TimeScale.mu_def]
        have hsig_eq : 𝕋.sigma s.1 = s.1 := le_antisymm hs'_le_s (𝕋.le_sigma s.1)
        rw [hsig_eq, sub_self]
      have hsing : 𝕋.deltaSubMeasure {s} = 0 := by
        rw [TimeScale.deltaSubMeasure_singleton, hmu0, ENNReal.ofReal_zero]
      exact measure_mono_null ht_null hsing
    · have hempty : (Set.Ico s' t' \ Set.Ioc s t : Set 𝕋) = ∅ := by
        ext u
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hu
        have hu_s : u = s := ht_null hu
        exact hmem (hu_s ▸ hu)
      rw [hempty, measure_empty]
  rw [ae_eq_set]
  exact ⟨hdiff1, hdiff2⟩

/-- For `s ≤ t` in `𝕋`, the Paley–Wiener stochastic integral of `indicatorCM 𝕋 h𝕋 s t` agrees
`μ_𝕋`-a.e. with `ω(σ(t)) - ω(σ(s))`. -/
theorem paleyWienerIso_indicatorCM_ae (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (s t : 𝕋) (hst : s ≤ t) :
    paleyWienerIso 𝕋 h𝕋 (indicatorCM 𝕋 h𝕋 s t) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      fun ω ↦ (ω : C(𝕋, ℝ)) ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ -
        (ω : C(𝕋, ℝ)) ⟨𝕋.sigma s.1, h𝕋.sigma_mem s.2⟩ := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  let s' : 𝕋 := ⟨𝕋.sigma s.1, h𝕋.sigma_mem s.2⟩
  let t' : 𝕋 := ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩
  let l : StrongDual ℝ (ZeroPathSpace 𝕋 h𝕋) := evalMap 𝕋 h𝕋 t' - evalMap 𝕋 h𝕋 s'
  have hriesz : rieszDual (SampledCameronMartin.toZeroPath 𝕋 h𝕋) l = indicatorCM 𝕋 h𝕋 s t := by
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [inner_rieszDual_left]
    change (evalMap 𝕋 h𝕋 t' - evalMap 𝕋 h𝕋 s') (SampledCameronMartin.toZeroPath 𝕋 h𝕋 h) =
      ⟪indicatorCM 𝕋 h𝕋 s t, h⟫
    rw [sub_apply, evalMap_apply, evalMap_apply,
      SampledCameronMartin.toZeroPath_sub_apply h (𝕋.sigma_mono hst),
      indicatorCM, inner_indSampledCM 𝕋 h𝕋 measurableSet_Ioc h]
    exact (setIntegral_congr_set (Ioc_ae_eq_Ico_sigma 𝕋 h𝕋 s t)).symm
  have hpw := (isAbstractWienerSpace_sampledWienerMeasure 𝕋 h𝕋).paleyWienerIso_rieszDual l
  rw [hriesz] at hpw
  filter_upwards [hpw] with ω hω
  simpa [paleyWienerIso_def, l, evalMap_apply, s', t'] using hω

/-- Reformulation of `paleyWienerIso_indicatorCM_ae` using `t + μ(t)` and `s + μ(s)`. -/
theorem paleyWienerIso_indicatorCM_ae_add_mu (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (s t : 𝕋) (hst : s ≤ t) :
    paleyWienerIso 𝕋 h𝕋 (indicatorCM 𝕋 h𝕋 s t) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      fun ω ↦ (ω : C(𝕋, ℝ)) ⟨t.1 + 𝕋.mu t.1, (add_mu_eq_sigma 𝕋 t.1).symm ▸ h𝕋.sigma_mem t.2⟩ -
        (ω : C(𝕋, ℝ)) ⟨s.1 + 𝕋.mu s.1, (add_mu_eq_sigma 𝕋 s.1).symm ▸ h𝕋.sigma_mem s.2⟩ := by
  have hcongr :
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦
        (ω : C(𝕋, ℝ)) ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ -
          (ω : C(𝕋, ℝ)) ⟨𝕋.sigma s.1, h𝕋.sigma_mem s.2⟩) =
      fun ω : ZeroPathSpace 𝕋 h𝕋 ↦
        (ω : C(𝕋, ℝ)) ⟨t.1 + 𝕋.mu t.1, (add_mu_eq_sigma 𝕋 t.1).symm ▸ h𝕋.sigma_mem t.2⟩ -
          (ω : C(𝕋, ℝ)) ⟨s.1 + 𝕋.mu s.1, (add_mu_eq_sigma 𝕋 s.1).symm ▸ h𝕋.sigma_mem s.2⟩ := by
    funext ω
    congr 2 <;> exact Subtype.ext (add_mu_eq_sigma 𝕋 _).symm
  exact hcongr ▸ paleyWienerIso_indicatorCM_ae 𝕋 h𝕋 s t hst

/-! ### 4. Theorem 4.1 (`HCMtheorem`) -/

/-- The `H_𝕋`-Cameron–Martin–Segal absolute continuity dichotomy: the translated sampled Wiener
measure `(μ_𝕋).map (· + y)` is absolutely continuous with respect to `μ_𝕋` if and only if
`y ∈ Set.range (SampledCameronMartin.toZeroPath 𝕋 h𝕋)`. -/
theorem cameronMartinSegal_absolutelyContinuous_iff (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (y : ZeroPathSpace 𝕋 h𝕋) :
    (sampledWienerMeasure 𝕋 h𝕋).map (fun ω ↦ ω + y) ≪ sampledWienerMeasure 𝕋 h𝕋 ↔
      y ∈ Set.range (SampledCameronMartin.toZeroPath 𝕋 h𝕋) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  exact (isAbstractWienerSpace_sampledWienerMeasure 𝕋 h𝕋).map_add_absolutelyContinuous_iff y

/-- The `H_𝕋`-Cameron–Martin–Segal singularity dichotomy: the translated sampled Wiener measure
`(μ_𝕋).map (· + y)` is mutually singular with respect to `μ_𝕋` if and only if
`y ∉ Set.range (SampledCameronMartin.toZeroPath 𝕋 h𝕋)`. -/
theorem cameronMartinSegal_mutuallySingular_iff (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (y : ZeroPathSpace 𝕋 h𝕋) :
    (sampledWienerMeasure 𝕋 h𝕋).map (fun ω ↦ ω + y) ⟂ₘ sampledWienerMeasure 𝕋 h𝕋 ↔
      y ∉ Set.range (SampledCameronMartin.toZeroPath 𝕋 h𝕋) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  exact (isAbstractWienerSpace_sampledWienerMeasure 𝕋 h𝕋).mutuallySingular_map_add_iff y

/-- The `H_𝕋`-Cameron–Martin–Segal Radon–Nikodym density: for `h : SampledCameronMartin 𝕋 h𝕋`,
shifting `μ_𝕋` by `SampledCameronMartin.toZeroPath 𝕋 h𝕋 h` has exact exponential Radon–Nikodym
density with respect to `μ_𝕋`. -/
theorem cameronMartinSegal_withDensity (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) :
    (sampledWienerMeasure 𝕋 h𝕋).map (fun ω ↦ ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 h) =
      (sampledWienerMeasure 𝕋 h𝕋).withDensity (fun ω ↦ ENNReal.ofReal (Real.exp
        (paleyWienerIso 𝕋 h𝕋 h ω - (1 / 2) * ∫ s : 𝕋, (h.deriv s) ^ 2 ∂𝕋.deltaSubMeasure))) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  rw [(isAbstractWienerSpace_sampledWienerMeasure 𝕋 h𝕋).map_add_cameronMartin_eq_withDensity h]
  congr 1
  funext ω
  rw [IsAbstractWienerSpace.cameronMartinDensity_apply, paleyWienerIso_def,
    SampledCameronMartin.norm_sq_eq_integral h]
  congr 2
  ring

/-- The `H_𝕋`-Cameron–Martin–Segal equivalence: for any `h : SampledCameronMartin 𝕋 h𝕋`, the
shifted measure is equivalent to `μ_𝕋`. -/
theorem cameronMartinSegal_equivalent (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (h : SampledCameronMartin 𝕋 h𝕋) :
    (sampledWienerMeasure 𝕋 h𝕋).map (fun ω ↦ ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 h) ≪
        sampledWienerMeasure 𝕋 h𝕋 ∧
      sampledWienerMeasure 𝕋 h𝕋 ≪
        (sampledWienerMeasure 𝕋 h𝕋).map (fun ω ↦ ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 h) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  let hW := isAbstractWienerSpace_sampledWienerMeasure 𝕋 h𝕋
  exact ⟨hW.map_add_cameronMartin_absolutelyContinuous h,
    hW.absolutelyContinuous_map_add_cameronMartin h⟩

end Papers.arxiv_2103_12093
