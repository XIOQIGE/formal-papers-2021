module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.LocalityKInfty

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Unrestricted (`K = ∞`) Energy Decomposition and Relaxed-to-Strict Reduction (`arXiv:2106.06470v2`)

Measure restriction / AC-density uniqueness lemmas, the reduction from finite-set-relaxed
admissibility (`IsLimitAdmissibleKInftyRelaxed`) to strict admissibility
(`IsLimitAdmissibleKInfty`), and the partition-coarsened energy decomposition
`limitEnergyKInfty_eq_coarsen_sum` used in `Corollary 6.5` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».relaxed_to_strict_admissible_clean`: reduction from relaxed `K = ∞`
  admissible pairs `(u, γ)` to strict admissible pairs `(u, γClean)` preserving energy and
  `TendstoL0FlatLoc` limits.
- `Papers.«arxiv-2106.06470».limitEnergyKInfty_eq_coarsen_sum`: decomposition of `limitEnergyKInfty`
  along `rep₀.coarsen hab` into finite-locus subinterval energies plus `2 c₀ (#P - 1)`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Corollary 6.5 (`main.tex:1515–1549`).

## Formalization notes

See `README.md#formalization-notes` regarding finite-atomic perturbations in `𝓕(u)` under
`TendstoL0FlatLoc`; bridged here via `relaxed_to_strict_admissible_clean`.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Measure restriction, AC density uniqueness, and relaxed-to-strict reduction -/

private lemma signedIntegralIoo_eq_zero_of_restrict_eq_zero {a b : ℝ}
    {σ : SignedMeasure (Ioo a b)} {U : Set ℝ} (hU : MeasurableSet U)
    (hres : σ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' U) = 0) {φ : ℝ → ℝ} (hφ : ∀ x ∉ U, φ x = 0) :
    signedIntegralIoo σ φ = 0 := by
  let U_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' U
  have hU_sub : MeasurableSet U_sub := hU.preimage measurable_subtype_coe
  have h1 := congrArg (fun m : Measure (Ioo a b) ↦ m U_sub)
    (VectorMeasure.variation_restrict (μ := σ) hU_sub)
  rw [hres, ← SignedMeasure.totalVariation_eq_variation (0 : SignedMeasure (Ioo a b)),
    SignedMeasure.totalVariation_zero, Measure.restrict_apply hU_sub, inter_self] at h1
  have htv : σ.totalVariation U_sub = 0 := by
    rw [SignedMeasure.totalVariation_eq_variation]; exact h1.symm
  have hp0 : σ.toJordanDecomposition.posPart U_sub = 0 :=
    nonpos_iff_eq_zero.mp (htv ▸ by rw [SignedMeasure.totalVariation]; exact le_self_add)
  have hn0 : σ.toJordanDecomposition.negPart U_sub = 0 :=
    nonpos_iff_eq_zero.mp (htv ▸ by rw [SignedMeasure.totalVariation]; exact le_add_self)
  have hz {ρ : Measure (Ioo a b)} (hρ : ρ U_sub = 0) : ∫ x : Ioo a b, φ x.1 ∂ρ = 0 := by
    have hae : (fun x : Ioo a b ↦ φ x.1) =ᵐ[ρ] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun x hx ↦ by_contra fun hn ↦ hx (hφ x.1 hn)) hρ
    rw [integral_congr_ae hae, integral_zero]
  rw [signedIntegralIoo_def, hz hp0, hz hn0, sub_zero]

private lemma measureACDensity_ae_eq_of_restrict_eq {a b : ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) (hU_sub : U ⊆ Ioo a b) {μ ν : SignedMeasure (Ioo a b)}
    (hres : μ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' U) =
      ν.restrict (((↑) : Ioo a b → ℝ) ⁻¹' U)) :
    measureACDensity a b μ =ᵐ[volume.restrict U] measureACDensity a b ν := by
  let U_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' U
  have hUm : MeasurableSet U_sub := hU.preimage measurable_subtype_coe
  have hae_σ (σ : SignedMeasure (Ioo a b)) :
      measureACDensity a b (σ.restrict U_sub) =ᵐ[volume.restrict (Ioo a b)]
        U.indicator (measureACDensity a b σ) := by
    have hσ : σ = σ.singularPart (lebesgueIoo a b) +
        lebesgueDensityMeasure a b (measureACDensity a b σ) := by
      have hac : lebesgueDensityMeasure a b (measureACDensity a b σ) = σ.acPart (lebesgueIoo a b) :=
        WithDensityᵥEq.congr_ae (Eventually.of_forall fun x ↦ dite_eq_left x.2)
      rw [hac, add_comm, SignedMeasure.acPart_add_singularPart]
    have hld : (lebesgueDensityMeasure a b (measureACDensity a b σ)).restrict U_sub =
        lebesgueDensityMeasure a b (U.indicator (measureACDensity a b σ)) := by
      have hf := integrableOn_measureACDensity a b σ
      ext E hE
      rw [VectorMeasure.restrict_apply _ hUm hE, lebesgueDensityMeasure_def,
        lebesgueDensityMeasure_def,
        withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hf) (hE.inter hUm),
        withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr (hf.indicator hU))
          hE, ← setIntegral_indicator hUm]
      refine setIntegral_congr_fun hE fun x _ ↦ ?_
      by_cases hx : x.1 ∈ U <;> simp [U_sub, hx]
    have hms : (σ.singularPart (lebesgueIoo a b)).restrict U_sub ⟂ᵥ
        (lebesgueIoo a b).toENNRealVectorMeasure := by
      have hm0 := SignedMeasure.mutuallySingular_singularPart σ (lebesgueIoo a b)
      rw [SignedMeasure.mutuallySingular_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hm0 ⊢
      obtain ⟨A, hAm, hAtv, hAleb⟩ := hm0
      refine ⟨A, hAm, ?_, hAleb⟩
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hUm,
        Measure.restrict_apply hAm, ← SignedMeasure.totalVariation_eq_variation]
      exact measure_mono_null inter_subset_left hAtv
    have hdec : σ.restrict U_sub =
        (σ.singularPart (lebesgueIoo a b)).restrict U_sub +
          lebesgueDensityMeasure a b (U.indicator (measureACDensity a b σ)) := by
      conv_lhs => rw [hσ, VectorMeasure.restrict_add, hld]
    have hp := (singular_add_lebesgueDensityMeasure_props hms
      ((integrableOn_measureACDensity a b σ).indicator hU)).2.1
    rwa [← hdec] at hp
  have h1 := hae_σ μ; have h2 := hae_σ ν; rw [hres] at h1
  filter_upwards [ae_restrict_mem hU,
    ae_restrict_of_ae_restrict_of_subset hU_sub (h1.symm.trans h2)] with x hxU hxeq
  rwa [indicator_of_mem hxU, indicator_of_mem hxU] at hxeq

/-- Reduction from finite-set-relaxed admissibility (`IsLimitAdmissibleKInftyRelaxed`) to strict
admissibility (`IsLimitAdmissibleKInfty`), preserving `limitEnergyKInftyRelaxed` and lifting
`TendstoL0FlatLoc` convergence back to the original measure `γ`. -/
theorem relaxed_to_strict_admissible_clean {a b c₀ : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (hadm : IsLimitAdmissibleKInftyRelaxed a b u γ) :
    let F := finiteLocus a b u; let w := finitePartFun a b u
    ∃ (S : Set ℝ) (g : ℝ → ℝ), S.Finite ∧ IntegrableOn g F volume ∧
      let γClean := bvSingularPart a b w + lebesgueDensityMeasure a b (F.indicator g)
      IsLimitAdmissibleKInfty a b u γClean ∧
      limitEnergyKInftyRelaxed a b c₀ u γ = limitEnergyKInfty a b c₀ u γClean ∧
      (∀ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
        TendstoL0FlatLoc a b uSeq γSeq u γClean → TendstoL0FlatLoc a b uSeq γSeq u γ) := by
  classical
  have hadm_rel := hadm
  obtain ⟨⟨rep₀⟩, S, g, hS_fin, hg_F, hγ_res, hl2_F⟩ := hadm
  let F := finiteLocus a b u; let w := finitePartFun a b u; let U := F \ S
  let γClean := bvSingularPart a b w + lebesgueDensityMeasure a b (F.indicator g)
  have hadm_clean : IsLimitAdmissibleKInfty a b u γClean := ⟨⟨rep₀⟩, g, hg_F, rfl, hl2_F⟩
  have hU_open : IsOpen U := isOpen_finiteLocus.sdiff hS_fin.isClosed
  have hF_ae_U : F =ᵐ[volume] U := eventuallyEqSet_iff.mpr <| measure_mono_null
    (fun x hx ↦ by_contra fun hxS ↦ hx ⟨fun hF ↦ ⟨hF, hxS⟩, fun hU ↦ hU.1⟩)
    (hS_fin.countable.measure_zero volume)
  have hdens_ae : measureACDensity a b γ =ᵐ[volume.restrict F] measureACDensity a b γClean := by
    rw [Measure.restrict_congr_set hF_ae_U]
    exact measureACDensity_ae_eq_of_restrict_eq hU_open.measurableSet
      (sdiff_subset.trans finiteLocus_subset_Ioo) hγ_res
  have hen_eq : limitEnergyKInftyRelaxed a b c₀ u γ = limitEnergyKInfty a b c₀ u γClean := by
    rw [limitEnergyKInftyRelaxed_of_admissible hadm_rel,
      limitEnergyKInfty_of_admissible hadm_clean]
    have hl1 : (∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b γ x) ^ 2)) =
        ∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b γClean x) ^ 2) :=
      lintegral_congr_ae (hdens_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hl2 : (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γ x|) =
        ∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γClean x| :=
      lintegral_congr_ae (hdens_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    congr 1; rw [limitEnergyKInftyCoreENNReal_def, limitEnergyKInftyCoreENNReal_def]
    rw [show finiteLocus a b u = F from rfl, show finitePartFun a b u = w from rfl, hl1, hl2]
  refine ⟨S, g, hS_fin, hg_F, hadm_clean, hen_eq, ?_⟩
  rintro uSeq γSeq ⟨hu_ae, P, hflat⟩
  let S_in := (P.finite_interiorPts.union (hS_fin.subset (inter_subset_left (t := F)))).toFinset
  have hS_in_ioo : (S_in : Set ℝ) ⊆ Ioo a b := by
    rw [Set.Finite.coe_toFinset]; rintro x (hxP | hxS); exacts [hxP.1, finiteLocus_subset_Ioo hxS.2]
  let P_full := IntervalPartition.ofFinset hab S_in hS_in_ioo
  have hP_full_int : P_full.interiorPts = P.interiorPts ∪ (S ∩ F) := by
    dsimp only [P_full]; rw [IntervalPartition.interiorPts_ofFinset, Set.Finite.coe_toFinset]
  refine ⟨hu_ae, P_full, fun A hA_open hA_comp hA_sub ↦ ?_⟩
  have hA_sub_U : A ∩ Ioo a b ⊆ U := fun x hx ↦
    ⟨(hA_sub (subset_closure hx.1)).1, fun hm ↦ (hA_sub (subset_closure hx.1)).2 <|
      hP_full_int ▸ Or.inr ⟨hm, (hA_sub (subset_closure hx.1)).1⟩⟩
  have hflat_eq (n : ℕ) :
      flatNormOnOpen a b A (γSeq n - γ) = flatNormOnOpen a b A (γSeq n - γClean) := by
    have hint_eq (φ : ℝ → ℝ) (hφ : IsFlatTestFunOn (A ∩ Ioo a b) φ) :
        signedIntegralIoo (γSeq n - γ) φ = signedIntegralIoo (γSeq n - γClean) φ := by
      have hint (σ : SignedMeasure (Ioo a b)) :
          Integrable (fun x : Ioo a b ↦ φ x.1) σ.totalVariation :=
        integrable_of_continuousOn_bounded hφ.1.continuous.continuousOn fun x _ ↦ hφ.2.1 x
      have hd0 : signedIntegralIoo (γClean - γ) φ = 0 :=
        signedIntegralIoo_eq_zero_of_restrict_eq_zero hU_open.measurableSet
          (by rw [VectorMeasure.restrict_sub, hγ_res, sub_self])
          fun x hxU ↦ hφ.2.2 x fun hm ↦ hxU (hA_sub_U hm)
      rw [show γSeq n - γ = (γSeq n - γClean) + (γClean - γ) by abel,
        signedIntegralIoo_measure_add (hint _) (hint _), hd0, add_zero]
    rw [flatNormOnOpen_def, flatNormOnOpen_def]; congr 1; ext r
    exact ⟨fun ⟨φ, hφ, hr⟩ ↦ ⟨φ, hφ, hr.trans (congrArg abs (hint_eq φ hφ))⟩,
      fun ⟨φ, hφ, hr⟩ ↦ ⟨φ, hφ, hr.trans (congrArg abs (hint_eq φ hφ).symm)⟩⟩
  simp_rw [hflat_eq]
  exact hflat A hA_open hA_comp fun x hx ↦
    ⟨(hA_sub hx).1, fun hm ↦ (hA_sub hx).2 (hP_full_int ▸ Or.inl hm)⟩

/-! ### 2. Cantor/jump restriction and energy decomposition via `BVInftyRep.coarsen` -/

private lemma preimage_coe_image_coe_eq_inclusion {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    (s : Set (Ioo c d)) :
    ((↑) : Ioo a b → ℝ) ⁻¹' (((↑) : Ioo c d → ℝ) '' s) = Set.inclusion hsub '' s := by
  ext x; constructor
  · rintro ⟨y, hy, he⟩; exact ⟨y, hy, Subtype.ext he⟩
  · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, congrArg Subtype.val hyx⟩

private lemma restrictSignedMeasureIoo_totalVariation_apply {a b c d : ℝ}
    (hsub : Ioo c d ⊆ Ioo a b) (μ : SignedMeasure (Ioo a b))
    {E : Set (Ioo c d)} (hE : MeasurableSet E) :
    (restrictSignedMeasureIoo a b c d μ).totalVariation E =
      μ.totalVariation (Set.inclusion hsub '' E) := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    restrictSignedMeasureIoo_def, variation_comapSignedMeasureIoo, variation_mapSignedMeasureIoo,
    (measurableEmbedding_coe_Ioo c d).comap_apply,
    Measure.map_apply measurable_subtype_coe
      ((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hE),
    preimage_coe_image_coe_eq_inclusion hsub E]

private lemma restrictSignedMeasureIoo_bvCantorPart {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    {w : ℝ → ℝ} (hw : MemBV volume (iooOpens a b) w) :
    restrictSignedMeasureIoo a b c d (bvCantorPart a b w) = bvCantorPart c d w ∧
      (bvCantorPart a b w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' Ioo c d) =
        (bvCantorPart c d w).totalVariation univ := by
  have hsum : restrictSignedMeasureIoo a b c d (bvJumpPart a b w) +
      restrictSignedMeasureIoo a b c d (bvCantorPart a b w) = bvSingularPart c d w := by
    rw [← restrictSignedMeasureIoo_add, ← bvSingularPart_eq_jump_add_cantor,
      (restrictSignedMeasureIoo_bvSingularPart hsub hw).1]
  have hatom :
      IsPurelyAtomicSignedMeasure (restrictSignedMeasureIoo a b c d (bvJumpPart a b w)) := by
    obtain ⟨S, hS_cnt, hS_tv⟩ :=
      SignedMeasure.isPurelyAtomicSignedMeasure_atomicPart (derivSignedMeasure a b w)
    rw [← bvJumpPart_def] at hS_tv
    refine ⟨Set.inclusion hsub ⁻¹' S, hS_cnt.preimage (Set.inclusion_injective hsub), ?_⟩
    rw [restrictSignedMeasureIoo_totalVariation_apply hsub _
      (hS_cnt.measurableSet.preimage (measurable_inclusion hsub)).compl]
    exact measure_mono_null (fun x ⟨_, hy, hyx⟩ ↦ hyx ▸ hy) hS_tv
  have hdiff :
      IsDiffuseSignedMeasure (restrictSignedMeasureIoo a b c d (bvCantorPart a b w)) := fun x ↦ by
    rw [restrictSignedMeasureIoo_apply a b c d _ (measurableSet_singleton x), image_singleton,
      show ((↑) : Ioo a b → ℝ) ⁻¹' {x.1} = {⟨x.1, hsub x.2⟩} by ext z; simp [Subtype.ext_iff],
      bvCantorPart_def, SignedMeasure.singularContinuousPart_def]
    exact SignedMeasure.isDiffuseSignedMeasure_diffusePart _ _
  have hcantor : restrictSignedMeasureIoo a b c d (bvCantorPart a b w) = bvCantorPart c d w := by
    have heq := (SignedMeasure.eq_atomicPart_and_diffusePart hsum hatom hdiff).2
    rwa [bvCantorPart_def, SignedMeasure.singularContinuousPart_def, ← bvSingularPart_def]
  refine ⟨hcantor, ?_⟩
  rw [← hcantor, restrictSignedMeasureIoo_totalVariation_apply hsub _ MeasurableSet.univ,
    image_univ, show range (Set.inclusion hsub) = ((↑) : Ioo a b → ℝ) ⁻¹' Ioo c d by ext x; simp]

private lemma approxJump_Ioo_sub_eq {a b c d : ℝ} (hab : a < b) (hsub : Ioo c d ⊆ Ioo a b)
    {v₁ v₂ : ℝ → ℝ} (hv₁ : MemBV volume (iooOpens a b) v₁) (hv₂ : MemBV volume (iooOpens c d) v₂)
    (hae : v₁ =ᵐ[volume.restrict (Ioo c d)] v₂) :
    (∀ x ∈ Ioo c d, approxJump v₁ x = approxJump v₂ x) ∧
      approxJumpSet a b v₁ ∩ Ioo c d = approxJumpSet c d v₂ := by
  obtain ⟨uR, huR_bv, -, -, -, -, huR_ae, -, -⟩ := exists_rightContinuous_univ_bv_rep_Ioo hab hv₁
  have h1 := (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hv₁ huR_bv huR_ae).2.2
  have h2 := (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hv₂ huR_bv
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hsub huR_ae) hae)).2.2
  have hj : ∀ x ∈ Ioo c d, approxJump v₁ x = approxJump v₂ x :=
    fun x hx ↦ (h1 x (hsub hx)).trans (h2 x hx).symm
  refine ⟨hj, ?_⟩
  ext x; simp only [mem_inter_iff, mem_approxJumpSet_iff]
  exact ⟨fun ⟨⟨_, hn⟩, hx⟩ ↦ ⟨hx, hj x hx ▸ hn⟩,
    fun ⟨hx, hn⟩ ↦ ⟨⟨hsub hx, (hj x hx).symm ▸ hn⟩, hx⟩⟩

private lemma restrictSignedMeasureIoo_eq_of_restrict_eq {a b c d : ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) (hsub : Ioo c d ⊆ U) {μ ν : SignedMeasure (Ioo a b)}
    (hres : μ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' U) = ν.restrict (((↑) : Ioo a b → ℝ) ⁻¹' U)) :
    restrictSignedMeasureIoo a b c d μ = restrictSignedMeasureIoo a b c d ν := by
  have hUm : MeasurableSet (((↑) : Ioo a b → ℝ) ⁻¹' U) := hU.preimage measurable_subtype_coe
  ext s hs
  rw [restrictSignedMeasureIoo_apply a b c d μ hs, restrictSignedMeasureIoo_apply a b c d ν hs]
  let E : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' (((↑) : Ioo c d → ℝ) '' s)
  have hEm : MeasurableSet E :=
    ((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hs).preimage measurable_subtype_coe
  have hEU : E ⊆ ((↑) : Ioo a b → ℝ) ⁻¹' U := fun x ⟨y, _, hy⟩ ↦ hsub (hy ▸ y.2)
  have h1 := congrArg (fun m : SignedMeasure (Ioo a b) ↦ m E) hres
  rwa [VectorMeasure.restrict_apply _ hUm hEm, VectorMeasure.restrict_apply _ hUm hEm,
    inter_eq_left.mpr hEU] at h1

private lemma measureACDensity_ae_eq_of_restrict_finiteLocus {a b : ℝ} {u : L0ERealIoo a b}
    {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ} (hg_F : IntegrableOn g (finiteLocus a b u) volume)
    (hγ_res : γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) =
      (bvSingularPart a b (finitePartFun a b u) +
        lebesgueDensityMeasure a b ((finiteLocus a b u).indicator g)).restrict
        (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u)) :
    measureACDensity a b γ =ᵐ[volume.restrict (finiteLocus a b u)] g := by
  let F := finiteLocus a b u; let w := finitePartFun a b u
  have hg_ind : IntegrableOn (F.indicator g) (Ioo a b) volume :=
    ((integrable_indicator_iff isOpen_finiteLocus.measurableSet).mpr hg_F).integrableOn
  have h1 := measureACDensity_ae_eq_of_restrict_eq isOpen_finiteLocus.measurableSet
    (finiteLocus_subset_Ioo (u := u)) hγ_res
  have h2 := ae_restrict_of_ae_restrict_of_subset (finiteLocus_subset_Ioo (u := u))
    (bvSingularPart_add_lebesgueDensityMeasure_props w hg_ind).2.1
  filter_upwards [ae_restrict_mem isOpen_finiteLocus.measurableSet, h1, h2] with x hxF hx1 hx2
  rw [hx1, hx2, indicator_of_mem hxF]

private lemma summable_cohesiveF_approxJump_sub {c d c₀ : ℝ} (hcd : c < d) (hc₀ : 0 ≤ c₀)
    {v : ℝ → ℝ} (hv : MemBV volume (iooOpens c d) v) :
    Summable (fun x : approxJumpSet c d v ↦ cohesiveF c₀ (|approxJump v x.1| / 2)) := by
  obtain ⟨-, hsum, -⟩ := countable_approxJumpSet_and_summable_of_memBV hcd hv
  exact Summable.of_nonneg_of_le (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
    (fun _ ↦ (cohesiveF_le_mul hc₀ _).trans_eq (by ring)) (hsum.mul_left (c₀ / 2))

/-- Decomposition of `limitEnergyKInfty a b c₀ u γ` along the coarsened partition `rep₀.coarsen hab`
into subinterval BV energy terms on `goodIdx` plus the infinite-jump contribution
`2 * c₀ * (P.m - 1)`. -/
theorem limitEnergyKInfty_eq_coarsen_sum {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)} (rep₀ : BVInftyRep a b u)
    {g : ℝ → ℝ} (hg_F : IntegrableOn g (finiteLocus a b u) volume)
    (hγ_res : γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) =
      (bvSingularPart a b (finitePartFun a b u) +
        lebesgueDensityMeasure a b ((finiteLocus a b u).indicator g)).restrict
        (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u))
    (hl2_F : MemLp (fun x ↦ bvACDeriv a b (finitePartFun a b u) x - g x) 2
      (volume.restrict (finiteLocus a b u))) :
    let rep := rep₀.coarsen hab; let P := rep.part
    let goodIdx := Finset.univ.filter fun i : Fin P.m ↦ rep.α i = 0
    (finiteLocus a b u = ⋃ i ∈ goodIdx, P.subinterval i) ∧
    ∃ (wSub : ∀ i : Fin P.m, L1Ioo (P.pts i.castSucc) (P.pts i.succ))
      (KSub : Fin P.m → ℝ)
      (γSub : ∀ i : Fin P.m, SignedMeasure (Ioo (P.pts i.castSucc) (P.pts i.succ))),
      (∀ i ∈ goodIdx,
        (wSub i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] rep.w ∧
        MemBV volume (iooOpens (P.pts i.castSucc) (P.pts i.succ)) (wSub i) ∧
        0 < KSub i ∧
        MemLinftyLe (P.pts i.castSucc) (P.pts i.succ) (KSub i) (wSub i) ∧
        IntegrableOn g (P.subinterval i) volume ∧
        γSub i = restrictSignedMeasureIoo a b (P.pts i.castSucc) (P.pts i.succ) γ ∧
        γSub i = bvSingularPart (P.pts i.castSucc) (P.pts i.succ) (wSub i) +
          lebesgueDensityMeasure (P.pts i.castSucc) (P.pts i.succ) g ∧
        MemLp (fun x ↦ bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) 2
          (volume.restrict (P.subinterval i))) ∧
      limitEnergyKInfty a b c₀ u γ =
        ((2 * c₀ * ((P.m : ℝ) - 1) + ∑ i ∈ goodIdx,
          ((∫ x in P.subinterval i,
              (bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) ^ 2) +
            c₀ * (∫ x in P.subinterval i, |g x|) +
            2 * (∑' x : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i),
              cohesiveF c₀ (|approxJump (wSub i) x.1| / 2)) +
            c₀ * (bvCantorPart (P.pts i.castSucc) (P.pts i.succ) (wSub i)).radonNorm) : ℝ) :
          EReal) := by
  classical
  let rep := rep₀.coarsen hab; let P := rep.part
  let F := finiteLocus a b u; let w := finitePartFun a b u
  let goodIdx := Finset.univ.filter fun i : Fin P.m ↦ rep.α i = 0
  have hcoarsen := rep₀.coarsen_props hab
  have hF_eq : F = ⋃ i ∈ goodIdx, P.subinterval i := by
    ext x; constructor
    · intro hxF
      have hx_un : x ∈ ⋃ i : Fin P.m, P.subinterval i := by
        rw [← P.sdiff_interiorPts_eq_iUnion, hcoarsen.2.2.1]
        exact ⟨finiteLocus_subset_Ioo hxF, fun h ↦ h.2 hxF⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_un
      have hα0 : rep.α i = 0 := by_contra fun hne ↦
        Set.disjoint_iff.mp ((rep.subinterval_finiteLocus_dichotomy i).2 hne) ⟨hxi, hxF⟩
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0⟩) hxi
    · intro hxu; obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxu
      exact (rep.subinterval_finiteLocus_dichotomy i).1 (Finset.mem_filter.mp hi).2 hxi
  have hw_bv : MemBV volume (iooOpens a b) w := rep.memBV_finitePartFun
  have hw_sub_bv (i : Fin P.m) : MemBV volume (iooOpens (P.pts i.castSucc) (P.pts i.succ)) w :=
    (restrictSignedMeasureIoo_bvDeriv (P.subinterval_props i).2 hw_bv).1
  let wSub : ∀ i : Fin P.m, L1Ioo (P.pts i.castSucc) (P.pts i.succ) := fun i ↦
    (memLp_one_iff_integrable.mpr (hw_sub_bv i).integrableOn).toLp w
  let KSub : Fin P.m → ℝ := fun i ↦
    max ((eLpNorm w ⊤ (volume.restrict (P.subinterval i))).toReal) 1
  let γSub : ∀ i : Fin P.m, SignedMeasure (Ioo (P.pts i.castSucc) (P.pts i.succ)) := fun i ↦
    restrictSignedMeasureIoo a b (P.pts i.castSucc) (P.pts i.succ) γ
  have hwSub_ae_w (i : Fin P.m) : (wSub i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] w :=
    (memLp_one_iff_integrable.mpr (hw_sub_bv i).integrableOn).coeFn_toLp
  have hsub_F (i : Fin P.m) (hi : i ∈ goodIdx) : P.subinterval i ⊆ F :=
    (rep.subinterval_finiteLocus_dichotomy i).1 (Finset.mem_filter.mp hi).2
  have hwSub_ae_rep (i : Fin P.m) (hi : i ∈ goodIdx) :
      (wSub i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] rep.w :=
    (hwSub_ae_w i).trans (ae_restrict_of_ae_restrict_of_subset (hsub_F i hi)
      rep.finitePartFun_ae_eq_on_finiteLocus)
  have hwSub_bv (i : Fin P.m) :
      MemBV volume (iooOpens (P.pts i.castSucc) (P.pts i.succ)) (wSub i) :=
    (memBV_congr_ae (hwSub_ae_w i).symm).mp (hw_sub_bv i)
  have hKSub_pos (i : Fin P.m) : 0 < KSub i := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKSub_bd (i : Fin P.m) :
      MemLinftyLe (P.pts i.castSucc) (P.pts i.succ) (KSub i) (wSub i) := by
    have htop := (memLp_top_Ioo_of_memBV (hw_sub_bv i)).1
    have hle_top : eLpNorm w ⊤ (volume.restrict (P.subinterval i)) ≤ ENNReal.ofReal (KSub i) := by
      rw [P.subinterval_def, ← ENNReal.ofReal_toReal htop.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ((memLinftyLe_iff_eLpNorm_top_le (hKSub_pos i).le htop.aestronglyMeasurable).mpr
      hle_top).congr_ae (hwSub_ae_w i).symm
  have hg_ind : IntegrableOn (F.indicator g) (Ioo a b) volume :=
    ((integrable_indicator_iff isOpen_finiteLocus.measurableSet).mpr hg_F).integrableOn
  have hg_sub (i : Fin P.m) (hi : i ∈ goodIdx) : IntegrableOn g (P.subinterval i) volume :=
    hg_F.mono_set (hsub_F i hi)
  have hγSub_eq (i : Fin P.m) (hi : i ∈ goodIdx) :
      γSub i = bvSingularPart (P.pts i.castSucc) (P.pts i.succ) (wSub i) +
        lebesgueDensityMeasure (P.pts i.castSucc) (P.pts i.succ) g := by
    have h1 := restrictSignedMeasureIoo_eq_of_restrict_eq isOpen_finiteLocus.measurableSet
      (hsub_F i hi) hγ_res
    dsimp only [γSub]
    rw [h1, restrictSignedMeasureIoo_add,
      (restrictSignedMeasureIoo_bvSingularPart (P.subinterval_props i).2 hw_bv).1,
      restrictSignedMeasureIoo_lebesgueDensityMeasure (P.subinterval_props i).2 hg_ind,
      bvSingularPart_congr_ae (hwSub_ae_w i).symm]
    congr 1
    exact lebesgueDensityMeasure_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      indicator_of_mem (hsub_F i hi hx) g)
  have h_ac_sub (i : Fin P.m) : bvACDeriv a b w =ᵐ[volume.restrict (P.subinterval i)]
      bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) :=
    (bvACDeriv_restrict_Ioo_ae_eq (P.subinterval_props i).2 hw_bv).trans
      (Filter.Eventually.of_forall fun x ↦ congrFun (bvACDeriv_congr_ae (hwSub_ae_w i).symm) x)
  have hl2_sub (i : Fin P.m) (hi : i ∈ goodIdx) :
      MemLp (fun x ↦ bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) 2
        (volume.restrict (P.subinterval i)) :=
    (hl2_F.mono_measure (Measure.restrict_mono (hsub_F i hi) le_rfl)).ae_eq
      ((h_ac_sub i).mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨hF_eq, wSub, KSub, γSub, fun i hi ↦ ⟨hwSub_ae_rep i hi, hwSub_bv i, hKSub_pos i,
    hKSub_bd i, hg_sub i hi, rfl, hγSub_eq i hi, hl2_sub i hi⟩, ?_⟩
  have hadm : IsLimitAdmissibleKInfty a b u γ := ⟨⟨rep₀⟩, g, hg_F, hγ_res, hl2_F⟩
  rw [limitEnergyKInfty_of_admissible hadm, limitEnergyKInftyCoreENNReal_def]
  have hdens_F := measureACDensity_ae_eq_of_restrict_finiteLocus hg_F hγ_res
  have hdisj : (goodIdx : Set (Fin P.m)).PairwiseDisjoint P.subinterval :=
    fun _ _ _ _ hne ↦ P.pairwise_disjoint_subinterval hne
  have hterm1 : (∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b γ x) ^ 2)) =
      ∑ i ∈ goodIdx, ENNReal.ofReal (∫ x in P.subinterval i,
        (bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) ^ 2) := by
    rw [show finiteLocus a b u = F from rfl] at hdens_F
    rw [lintegral_congr_ae (hdens_F.mono fun x hx ↦
        congrArg (fun t ↦ ENNReal.ofReal ((bvACDeriv a b w x - t) ^ 2)) hx),
      hF_eq, lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lintegral_congr_ae ((h_ac_sub i).mono fun x hx ↦
        congrArg (fun t ↦ ENNReal.ofReal ((t - g x) ^ 2)) hx),
      ← ofReal_integral_eq_lintegral_ofReal (hl2_sub i hi).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hterm2 : ENNReal.ofReal c₀ * (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γ x|) =
      ∑ i ∈ goodIdx, ENNReal.ofReal (c₀ * ∫ x in P.subinterval i, |g x|) := by
    rw [show finiteLocus a b u = F from rfl] at hdens_F
    rw [lintegral_congr_ae (hdens_F.mono fun x hx ↦
        congrArg (fun t ↦ ENNReal.ofReal |t|) hx),
      hF_eq, lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_sub i hi).abs (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul hc₀]
  have hterm4 : ENNReal.ofReal c₀ * (bvCantorPart a b w).totalVariation
        (((↑) : Ioo a b → ℝ) ⁻¹' F) =
      ∑ i ∈ goodIdx, ENNReal.ofReal
        (c₀ * (bvCantorPart (P.pts i.castSucc) (P.pts i.succ) (wSub i)).radonNorm) := by
    have hdisj_pre : (goodIdx : Set (Fin P.m)).PairwiseDisjoint
        (fun i ↦ ((↑) : Ioo a b → ℝ) ⁻¹' P.subinterval i) :=
      fun _ hi _ hj hne ↦ (hdisj hi hj hne).preimage ((↑) : Ioo a b → ℝ)
    rw [show ((↑) : Ioo a b → ℝ) ⁻¹' F =
        ⋃ i ∈ goodIdx, (((↑) : Ioo a b → ℝ) ⁻¹' P.subinterval i) by rw [hF_eq, preimage_iUnion₂],
      measure_biUnion_finset hdisj_pre
        (fun _ _ ↦ measurableSet_Ioo.preimage measurable_subtype_coe), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [P.subinterval_def,
      (restrictSignedMeasureIoo_bvCantorPart (P.subinterval_props i).2 hw_bv).2,
      bvCantorPart_congr_ae (hwSub_ae_w i).symm,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_mul hc₀]; rfl
  have hjump_sub (i : Fin P.m) (hi : i ∈ goodIdx) :
      (∀ x ∈ P.subinterval i, approxJump rep.w x = approxJump (wSub i) x) ∧
        approxJumpSet a b rep.w ∩ P.subinterval i =
          approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i) :=
    approxJump_Ioo_sub_eq hab (P.subinterval_props i).2 rep.memBV_w (hwSub_bv i)
      (hwSub_ae_rep i hi).symm
  have hdisj_int_F : Disjoint P.interiorPts F := by
    rw [hcoarsen.2.2.1]; exact disjoint_sdiff_self_left
  let invJ : P.interiorPts ⊕
      (Σ i : goodIdx, approxJumpSet (P.pts i.1.castSucc) (P.pts i.1.succ) (wSub i.1)) →
      extJumpSet a b u := fun s ↦ match s with
    | Sum.inl x => ⟨x.1, ((Set.ext_iff.mp hcoarsen.2.2.1 x.1).mp x.2).1⟩
    | Sum.inr ⟨i, y⟩ => ⟨y.1, ((rep.subinterval_extLim_and_jump hab i.1).1
        (Finset.mem_filter.mp i.2).2 y.1 y.2.1).2.2.1.mpr
        ((hjump_sub i.1 i.2).2.symm.subset y.2).1⟩
  have hinvJ_bij : Function.Bijective invJ := by
    refine ⟨?_, ?_⟩
    · rintro (x₁ | ⟨i₁, y₁⟩) (x₂ | ⟨i₂, y₂⟩) heq <;>
        have h1 : _ = _ := congrArg Subtype.val heq
      · exact congrArg Sum.inl (Subtype.ext h1)
      · exact (Set.disjoint_left.mp hdisj_int_F x₁.2 (h1 ▸ hsub_F i₂.1 i₂.2 y₂.2.1)).elim
      · exact (Set.disjoint_left.mp hdisj_int_F x₂.2 (h1.symm ▸ hsub_F i₁.1 i₁.2 y₁.2.1)).elim
      · have hi_eq : i₁ = i₂ := Subtype.ext (by_contra fun hne ↦
          Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) y₁.2.1 (h1 ▸ y₂.2.1))
        subst hi_eq; exact congrArg Sum.inr (congrArg (Sigma.mk i₁) (Subtype.ext h1))
    · intro x
      by_cases hx : x.1 ∈ P.interiorPts
      · exact ⟨Sum.inl ⟨x.1, hx⟩, Subtype.ext rfl⟩
      · have hxF : x.1 ∈ F := (rep.extJumpSet_subset hab x.2).resolve_left hx
        rw [hF_eq, mem_iUnion₂] at hxF; obtain ⟨i, hi, hxi⟩ := hxF
        have hy_rep := ((rep.subinterval_extLim_and_jump hab i).1
          (Finset.mem_filter.mp hi).2 x.1 hxi).2.2.1.mp x.2
        exact ⟨Sum.inr ⟨⟨i, hi⟩, ⟨x.1, (hjump_sub i hi).2 ▸ ⟨hy_rep, hxi⟩⟩⟩, Subtype.ext rfl⟩
  let eJump := Equiv.ofBijective invJ hinvJ_bij
  have hterm3 : 2 * (∑' x : extJumpSet a b u, cohesiveFExt c₀ (extJumpAbs a b u x.1 / 2)) =
      ENNReal.ofReal (2 * c₀ * ((P.m : ℝ) - 1)) + ∑ i ∈ goodIdx,
        ENNReal.ofReal (2 * ∑' x : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i),
          cohesiveF c₀ (|approxJump (wSub i) x.1| / 2)) := by
    let f : ℝ → ℝ≥0∞ := fun x ↦ cohesiveFExt c₀ (extJumpAbs a b u x / 2)
    have hsplit : (∑' x : extJumpSet a b u, f x.1) = (∑' x : P.interiorPts, f x.1) +
        ∑' p : (Σ i : goodIdx,
          approxJumpSet (P.pts i.1.castSucc) (P.pts i.1.succ) (wSub i.1)), f p.2.1 := by
      rw [← eJump.tsum_eq (fun x : extJumpSet a b u ↦ f x.1)]
      have h_eq : (fun s ↦ f (eJump s).1) =
          fun s ↦ match s with | Sum.inl x => f x.1 | Sum.inr p => f p.2.1 := by
        ext s; rcases s with x | ⟨i, y⟩ <;> rfl
      rw [h_eq]; exact Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable
    have h_int : 2 * (∑' x : P.interiorPts, f x.1) = ENNReal.ofReal (2 * c₀ * ((P.m : ℝ) - 1)) := by
      let S_int := P.finite_interiorPts.toFinset
      let e_int : P.interiorPts ≃ {x : ℝ // x ∈ S_int} :=
        ⟨fun x ↦ ⟨x.1, P.finite_interiorPts.mem_toFinset.mpr x.2⟩,
          fun x ↦ ⟨x.1, P.finite_interiorPts.mem_toFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hconst : (∑' x : P.interiorPts, f x.1) =
          ∑' _ : {x : ℝ // x ∈ S_int}, ENNReal.ofReal c₀ := by
        rw [← e_int.symm.tsum_eq (fun x : P.interiorPts ↦ f x.1)]
        refine tsum_congr fun x ↦ ?_
        change cohesiveFExt c₀ (extJumpAbs a b u x.1 / 2) = ENNReal.ofReal c₀
        rw [hcoarsen.2.2.2 x.1 (P.finite_interiorPts.mem_toFinset.mp x.2),
          ENNReal.top_div_of_ne_top (by norm_num), cohesiveFExt_top]
      have hcard_eq : (S_int.card : ℝ) = (P.m : ℝ) - 1 := by
        rw [show S_int.card = P.m - 1 by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, P.ncard_interiorPts_eq hab],
          Nat.cast_sub (P.one_le_m hab), Nat.cast_one]
      rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two, hcard_eq]
      congr 1; ring
    have h_good : 2 * (∑' p : (Σ i : goodIdx,
          approxJumpSet (P.pts i.1.castSucc) (P.pts i.1.succ) (wSub i.1)), f p.2.1) =
        ∑ i ∈ goodIdx, ENNReal.ofReal
          (2 * ∑' x : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i),
            cohesiveF c₀ (|approxJump (wSub i) x.1| / 2)) := by
      rw [tsum_sigma' (β := fun i : goodIdx ↦
          approxJumpSet (P.pts i.1.castSucc) (P.pts i.1.succ) (wSub i.1))
        (fun p ↦ f p.2.1), tsum_fintype, Finset.sum_coe_sort goodIdx (fun i ↦
          ∑' j : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i), f j.1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hterm_eq (y : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i)) :
          f y.1 = ENNReal.ofReal (cohesiveF c₀ (|approxJump (wSub i) y.1| / 2)) := by
        dsimp only [f]
        rw [((rep.subinterval_extLim_and_jump hab i).1
            (Finset.mem_filter.mp hi).2 y.1 y.2.1).2.2.2,
          (hjump_sub i hi).1 y.1 y.2.1, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_div_of_pos zero_lt_two, cohesiveFExt_ofReal hc₀]
      simp_rw [hterm_eq]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
          (summable_cohesiveF_approxJump_sub (P.subinterval_props i).1 hc₀ (hwSub_bv i)),
        ← ENNReal.ofReal_mul zero_le_two]
    rw [hsplit, mul_add, h_int, h_good]
  rw [hterm1, hterm2, hterm3, hterm4]
  let t1 : Fin P.m → ℝ := fun i ↦
    ∫ x in P.subinterval i, (bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) ^ 2
  let t2 : Fin P.m → ℝ := fun i ↦ c₀ * ∫ x in P.subinterval i, |g x|
  let t3 : Fin P.m → ℝ := fun i ↦
    2 * ∑' x : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i),
      cohesiveF c₀ (|approxJump (wSub i) x.1| / 2)
  let t4 : Fin P.m → ℝ := fun i ↦
    c₀ * (bvCantorPart (P.pts i.castSucc) (P.pts i.succ) (wSub i)).radonNorm
  have ht_nn (i : Fin P.m) : 0 ≤ t1 i ∧ 0 ≤ t2 i ∧ 0 ≤ t3 i ∧ 0 ≤ t4 i :=
    ⟨integral_nonneg fun _ ↦ sq_nonneg _, mul_nonneg hc₀ (integral_nonneg fun _ ↦ abs_nonneg _),
      mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ cohesiveF_nonneg hc₀ (by positivity)),
      mul_nonneg hc₀ (SignedMeasure.radonNorm_nonneg _)⟩
  have hm1_nn : 0 ≤ 2 * c₀ * ((P.m : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast P.one_le_m hab
    nlinarith
  have hs1 := Finset.sum_nonneg (s := goodIdx) fun i _ ↦ (ht_nn i).1
  have hs2 := Finset.sum_nonneg (s := goodIdx) fun i _ ↦ (ht_nn i).2.1
  have hs3 := Finset.sum_nonneg (s := goodIdx) fun i _ ↦ (ht_nn i).2.2.1
  have hs4 := Finset.sum_nonneg (s := goodIdx) fun i _ ↦ (ht_nn i).2.2.2
  have hsum_enn :
      (∑ i ∈ goodIdx, ENNReal.ofReal (t1 i)) + (∑ i ∈ goodIdx, ENNReal.ofReal (t2 i)) +
        (ENNReal.ofReal (2 * c₀ * ((P.m : ℝ) - 1)) + ∑ i ∈ goodIdx, ENNReal.ofReal (t3 i)) +
        (∑ i ∈ goodIdx, ENNReal.ofReal (t4 i)) =
      ENNReal.ofReal (2 * c₀ * ((P.m : ℝ) - 1) +
        ∑ i ∈ goodIdx, (t1 i + t2 i + t3 i + t4 i)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (ht_nn i).1,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (ht_nn i).2.1,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (ht_nn i).2.2.1,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (ht_nn i).2.2.2,
      ← ENNReal.ofReal_add hs1 hs2, ← ENNReal.ofReal_add hm1_nn hs3,
      ← ENNReal.ofReal_add (add_nonneg hs1 hs2) (add_nonneg hm1_nn hs3),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hs1 hs2) (add_nonneg hm1_nn hs3)) hs4]
    congr 1; simp only [Finset.sum_add_distrib]; ring
  rw [hsum_enn, EReal.coe_ennreal_ofReal, max_eq_left
    ((add_nonneg (add_nonneg (add_nonneg hs1 hs2) (add_nonneg hm1_nn hs3)) hs4).trans_eq
      (by simp only [Finset.sum_add_distrib]; ring))]

end Papers.arxiv_2106_06470
