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

public import Papers.arxiv_2106_06470.Defs

import PaperLib.Analysis.BoundedVariation.BraidesLemmas
import PaperLib.Analysis.BoundedVariation.OneDimDecomposition
import PaperLib.MeasureTheory.Measure.RadonDecomposition
import Papers.arxiv_2106_06470.Compactness
import Papers.arxiv_2106_06470.GammaLiminfStep
import Papers.arxiv_2106_06470.GammaLiminfVol

/-!
# General `BV` `Γ`-Liminf Bound for `K < ∞` (`arXiv:2106.06470v2`)

Localized and global `Γ`-lower limit inequalities for `K < ∞` (`Theorem generalliminf`,
`main.tex:1158–1195`), combining the jump bound (`GammaLiminfStep`), the volume and Cantor
bounds (`GammaLiminfVol`), and Braides' measure-theoretic supremum lemma
(`MeasureTheory.setLIntegral_iSup_le_of_superadditive`), together with compactness-backed
`∞` enforcement outside `IsLimitAdmissible` and the continuous-parameter filter `HasGammaLiminf`
bound along `𝓝[>] (0 : ℝ)`. Verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».limitEnergyOn_le_seqGammaLiminfOn`: localized `Γ`-lower limit
  inequality `E(u, γ, A) ≤ E'(u, γ, A)` for any open `A ⊆ (a, b)` on admissible pairs.
- `Papers.«arxiv-2106.06470».limitEnergy_le_seqGammaLiminf_of_admissible`: global inequality
  `E(u, γ) ≤ E'(u, γ)` on admissible pairs (`Theorem generalliminf`).
- `Papers.«arxiv-2106.06470».limitEnergy_le_seqGammaLiminf`: unconditional sequential `Γ`-liminf
  inequality on `L¹(a, b) × 𝓜(a, b)` for `0 < c₀`.
- `Papers.«arxiv-2106.06470».hasGammaLiminf_nhdsGT_approxEnergyProd`: continuous-parameter
  filter `Γ`-liminf bound `HasGammaLiminf (𝓝[>] 0) (approxEnergyProd ...) (limitEnergyProd ...)`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: estimate from below 1d`, Theorem `generalliminf`
  (`main.tex:1158–1195`), and the `liminf` part of Theorem `mainresult` (`main.tex:450–456`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Measure assembly and Braides supremum argument (`Theorem generalliminf`) -/

private lemma summable_cohesiveF_jump_all {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u) :
    Summable (fun x : approxJumpSet a b u ↦ cohesiveF c₀ (|approxJump u x.1| / 2)) := by
  obtain ⟨-, hsum, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  exact Summable.of_nonneg_of_le (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
    (fun _ ↦ (cohesiveF_le_mul hc₀ _).trans_eq (by ring)) (hsum.mul_left (c₀ / 2))

private lemma summable_cohesiveF_jump_sub {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u) (A : Set ℝ) :
    Summable (fun x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A} ↦
      cohesiveF c₀ (|approxJump u x.1| / 2)) :=
  (summable_cohesiveF_jump_all hab hc₀ hu).comp_injective
    (f := fun x : approxJumpSet a b u ↦ cohesiveF c₀ (|approxJump u x.1| / 2))
    (i := fun x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A} ↦ ⟨x.1, x.2.1⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private lemma exists_cantor_support_set {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) :
    ∃ C : Set ℝ, MeasurableSet C ∧ C ⊆ Ioo a b ∧ Disjoint C (approxJumpSet a b u) ∧
      volume C = 0 ∧
      ((bvCantorPart a b u).totalVariation.map ((↑) : Ioo a b → ℝ)) (Ioo a b \ C) = 0 := by
  have hmut_v : bvCantorPart a b u ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure := by
    rw [bvCantorPart_def]
    exact SignedMeasure.singularContinuousPart_mutuallySingular_nu
      (derivSignedMeasure a b u) (lebesgueIoo a b)
  have hmut_m : (bvCantorPart a b u).totalVariation ⟂ₘ lebesgueIoo a b := by
    rwa [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hmut_v
  obtain ⟨S₀, hS₀_meas, hS₀_cant, hS₀_leb⟩ := hmut_m
  let J : Set ℝ := approxJumpSet a b u
  obtain ⟨hJ_cnt, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  let C₀ : Set ℝ := ((↑) : Ioo a b → ℝ) '' S₀ᶜ
  have hC₀_meas : MeasurableSet C₀ :=
    (measurableEmbedding_coe_Ioo a b).measurableSet_image.mpr hS₀_meas.compl
  have hC₀_sub : C₀ ⊆ Ioo a b := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have hC₀_vol : volume C₀ = 0 := by
    rwa [← lebesgueIoo_apply a b S₀ᶜ]
  let C : Set ℝ := C₀ \ J
  refine ⟨C, hC₀_meas.diff hJ_cnt.measurableSet, Set.sdiff_subset.trans hC₀_sub,
    disjoint_sdiff_self_left, measure_mono_null Set.sdiff_subset hC₀_vol, ?_⟩
  have : NullSingletonClass (bvCantorPart a b u).totalVariation := by
    rw [← isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation, bvCantorPart_def,
      SignedMeasure.singularContinuousPart_def]
    exact SignedMeasure.isDiffuseSignedMeasure_diffusePart _
  have hJ_pre_cnt : (((↑) : Ioo a b → ℝ) ⁻¹' J).Countable :=
    hJ_cnt.preimage Subtype.val_injective
  have hJ_pre_zero : (bvCantorPart a b u).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' J) = 0 :=
    hJ_pre_cnt.measure_zero _
  have hpre_sub : ((↑) : Ioo a b → ℝ) ⁻¹' (Ioo a b \ C) ⊆
      S₀ ∪ ((↑) : Ioo a b → ℝ) ⁻¹' J := by
    intro x hx
    by_cases hxJ : x.1 ∈ J
    · exact Or.inr hxJ
    · refine Or.inl ?_
      by_contra hxS
      exact hx.2 ⟨⟨x, hxS, rfl⟩, hxJ⟩
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_Ioo.diff
    (hC₀_meas.diff hJ_cnt.measurableSet))]
  exact measure_mono_null hpre_sub (by simp [hS₀_cant, hJ_pre_zero])

private lemma eval_phi0 {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀) {u : L1Ioo a b} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {J C : Set ℝ} (hJ_vol : volume J = 0) (hC_vol : volume C = 0)
    {κ_jump μC : Measure ℝ} (hκ_jump_compl : κ_jump Jᶜ = 0)
    (hC_cant_zero : μC (Ioo a b \ C) = 0)
    {w_m : ℝ → ℝ}
    (hw_m_ae : (fun x ↦ (bvACDeriv a b u x - g x) ^ 2 + c₀ * |g x|) =ᵐ[volume.restrict (Ioo a b)]
      w_m)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo a b) :
    ∫⁻ x in U, (Ioo a b \ (J ∪ C)).indicator (fun z ↦ ENNReal.ofReal (w_m z)) x
        ∂(volume.restrict (Ioo a b) + κ_jump + μC) =
      ENNReal.ofReal ((∫ x in U, (bvACDeriv a b u x - g x) ^ 2) + c₀ * ∫ x in U, |g x|) := by
  let S₀ : Set ℝ := Ioo a b \ (J ∪ C)
  let w : ℝ → ℝ := fun x ↦ (bvACDeriv a b u x - g x) ^ 2 + c₀ * |g x|
  have hw_int : IntegrableOn w (Ioo a b) volume := hl2.integrable_sq.add (hg.abs.const_mul c₀)
  have hvol : ∫⁻ x in U, S₀.indicator (fun z ↦ ENNReal.ofReal (w_m z)) x
        ∂(volume.restrict (Ioo a b)) =
      ENNReal.ofReal ((∫ x in U, (bvACDeriv a b u x - g x) ^ 2) + c₀ * ∫ x in U, |g x|) := by
    have hS₀_mem : ∀ᵐ x ∂volume.restrict U, x ∈ S₀ := by
      have hae_ioo : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∈ S₀ := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hJ_vol hC_vol)
        by_contra hnot
        exact hx.1 ⟨hx.2, hnot⟩
      exact ae_restrict_of_ae_restrict_of_subset hU_sub hae_ioo
    have hae_U : (fun x ↦ S₀.indicator (fun z ↦ ENNReal.ofReal (w_m z)) x) =ᵐ[volume.restrict U]
        fun x ↦ ENNReal.ofReal (w x) := by
      filter_upwards [hS₀_mem, ae_restrict_of_ae_restrict_of_subset hU_sub hw_m_ae] with x hxS hxwm
      rw [indicator_of_mem hxS]
      exact congrArg ENNReal.ofReal hxwm.symm
    rw [Measure.restrict_restrict hU_open.measurableSet, inter_eq_left.mpr hU_sub,
      lintegral_congr_ae hae_U, ← ofReal_integral_eq_lintegral_ofReal (hw_int.mono_set hU_sub)
        (Eventually.of_forall fun z ↦ add_nonneg (sq_nonneg _)
          (mul_nonneg hc₀ (abs_nonneg _))),
      integral_add (IntegrableOn.mono_set hl2.integrable_sq hU_sub)
        ((IntegrableOn.mono_set hg.abs hU_sub).const_mul c₀), integral_const_mul]
  have hjump_0 : ∫⁻ x in U, S₀.indicator (fun z ↦ ENNReal.ofReal (w_m z)) x ∂κ_jump = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae : ∀ᵐ x ∂κ_jump, x ∈ J := by rw [ae_iff]; exact hκ_jump_compl
    refine ae_restrict_of_ae (hae.mono fun x hx ↦ ?_)
    exact indicator_of_notMem (fun (hm : x ∈ Ioo a b \ (J ∪ C)) ↦ hm.2 (Or.inl hx)) _
  have hcant_0 : ∫⁻ x in U, S₀.indicator (fun z ↦ ENNReal.ofReal (w_m z)) x ∂μC = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hsub_compl : S₀ ⊆ Ioo a b \ C := fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, fun hm ↦ hx2 (Or.inr hm)⟩
    have hμC_S₀ : μC S₀ = 0 := measure_mono_null hsub_compl hC_cant_zero
    have hae : ∀ᵐ x ∂μC, x ∉ S₀ := by
      rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx) hμC_S₀
    refine ae_restrict_of_ae (hae.mono fun x hx ↦ ?_)
    exact indicator_of_notMem hx _
  rw [Measure.restrict_add, Measure.restrict_add, lintegral_add_measure, lintegral_add_measure,
    hvol, hjump_0, hcant_0, add_zero, add_zero]

private lemma eval_phi1 {a b c₀ : ℝ} {u : L1Ioo a b}
    {J : Set ℝ} (hJ_def : J = approxJumpSet a b u) (hJ_meas : MeasurableSet J)
    (hJ_vol : volume J = 0)
    {μC : Measure ℝ} (hμC_J : μC J = 0)
    {U : Set ℝ} (hU_open : IsOpen U) :
    let w_jump : approxJumpSet a b u → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2))
    let κ_jump : Measure ℝ := Measure.sum fun x : approxJumpSet a b u ↦ w_jump x • Measure.dirac x.1
    ∫⁻ x in U, J.indicator (fun _ ↦ (2 : ℝ≥0∞)) x ∂(volume.restrict (Ioo a b) + κ_jump + μC) =
      2 * ∑' x : {x : ℝ // x ∈ J ∧ x ∈ U},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2)) := by
  intro w_jump κ_jump
  have hvol_1 : ∫⁻ x in U, J.indicator (fun _ ↦ (2 : ℝ≥0∞)) x ∂(volume.restrict (Ioo a b)) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae : ∀ᵐ x ∂volume, x ∉ J := by
      rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx) hJ_vol
    refine ae_restrict_of_ae (ae_restrict_of_ae (hae.mono fun x hx ↦ ?_))
    exact indicator_of_notMem hx _
  have hcant_1 : ∫⁻ x in U, J.indicator (fun _ ↦ (2 : ℝ≥0∞)) x ∂μC = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae : ∀ᵐ x ∂μC, x ∉ J := by
      rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx) hμC_J
    refine ae_restrict_of_ae (hae.mono fun x hx ↦ ?_)
    exact indicator_of_notMem hx _
  have hjump_1 : ∫⁻ x in U, J.indicator (fun _ ↦ (2 : ℝ≥0∞)) x ∂κ_jump =
      2 * ∑' x : {x : ℝ // x ∈ J ∧ x ∈ U},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2)) := by
    rw [lintegral_indicator hJ_meas, Measure.restrict_restrict hJ_meas,
      setLIntegral_const, Measure.sum_apply _ (hJ_meas.inter hU_open.measurableSet)]
    have hsum_eq : (∑' x : approxJumpSet a b u, (w_jump x • Measure.dirac x.1) (J ∩ U)) =
        ∑' x : {x : ℝ // x ∈ J ∧ x ∈ U},
          ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2)) := by
      have hterm (x : approxJumpSet a b u) :
          (w_jump x • Measure.dirac x.1) (J ∩ U) =
            ({z : approxJumpSet a b u | z.1 ∈ U}).indicator w_jump x := by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x.1 (hJ_meas.inter hU_open.measurableSet)]
        have hxJ : x.1 ∈ J := hJ_def ▸ x.2
        by_cases hxU : x.1 ∈ U
        · rw [indicator_of_mem (⟨hxJ, hxU⟩ : x.1 ∈ J ∩ U), Pi.one_apply, mul_one,
            indicator_of_mem (show x ∈ {z : approxJumpSet a b u | z.1 ∈ U} from hxU)]
        · rw [indicator_of_notMem (fun (hm : x.1 ∈ J ∩ U) ↦ hxU hm.2), mul_zero,
            indicator_of_notMem (show x ∉ {z : approxJumpSet a b u | z.1 ∈ U} from hxU)]
      simp_rw [hterm]
      rw [← tsum_subtype {z : approxJumpSet a b u | z.1 ∈ U} w_jump]
      let e : {z : approxJumpSet a b u // z.1 ∈ U} ≃ {x : ℝ // x ∈ J ∧ x ∈ U} :=
        { toFun := fun z ↦ ⟨z.1.1, hJ_def ▸ z.1.2, z.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hJ_def ▸ x.2.1⟩, x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.tsum_eq (fun x : {x : ℝ // x ∈ J ∧ x ∈ U} ↦
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2)))
    rw [hsum_eq]
  rw [Measure.restrict_add, Measure.restrict_add, lintegral_add_measure, lintegral_add_measure,
    hvol_1, hjump_1, hcant_1, zero_add, add_zero]

private lemma eval_phi2 {a b c₀ : ℝ} (hc₀ : 0 ≤ c₀) {u : L1Ioo a b}
    {C : Set ℝ} (hC_meas : MeasurableSet C) (hC_vol : volume C = 0)
    {κ_jump : Measure ℝ} (hκ_jump_C : κ_jump C = 0)
    (hC_cant_zero :
      ((bvCantorPart a b u).totalVariation.map ((↑) : Ioo a b → ℝ)) (Ioo a b \ C) = 0)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo a b) :
    let μC : Measure ℝ := (bvCantorPart a b u).totalVariation.map ((↑) : Ioo a b → ℝ)
    ∫⁻ x in U, C.indicator (fun _ ↦ ENNReal.ofReal c₀) x
        ∂(volume.restrict (Ioo a b) + κ_jump + μC) =
      ENNReal.ofReal (c₀ *
        (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' U)) := by
  intro μC
  have hvol_2 : ∫⁻ x in U, C.indicator (fun _ ↦ ENNReal.ofReal c₀) x
      ∂(volume.restrict (Ioo a b)) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae : ∀ᵐ x ∂volume, x ∉ C := by
      rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx) hC_vol
    refine ae_restrict_of_ae (ae_restrict_of_ae (hae.mono fun x hx ↦ ?_))
    exact indicator_of_notMem hx _
  have hjump_2 : ∫⁻ x in U, C.indicator (fun _ ↦ ENNReal.ofReal c₀) x ∂κ_jump = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae : ∀ᵐ x ∂κ_jump, x ∉ C := by
      rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx) hκ_jump_C
    refine ae_restrict_of_ae (hae.mono fun x hx ↦ ?_)
    exact indicator_of_notMem hx _
  have hcant_2 : ∫⁻ x in U, C.indicator (fun _ ↦ ENNReal.ofReal c₀) x ∂μC =
      ENNReal.ofReal (c₀ *
        (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' U)) := by
    rw [lintegral_indicator hC_meas, Measure.restrict_restrict hC_meas, setLIntegral_const]
    have hμC_eq : μC (C ∩ U) = μC U := by
      have hsplit : U = (C ∩ U) ∪ (U \ C) := by ext x; simp; tauto
      have hd : Disjoint (C ∩ U) (U \ C) := disjoint_sdiff_self_right.mono_left inter_subset_left
      have hU_sdiff_zero : μC (U \ C) = 0 :=
        measure_mono_null (Set.sdiff_subset_sdiff_left hU_sub) hC_cant_zero
      nth_rw 2 [hsplit]
      rw [measure_union hd (hU_open.measurableSet.diff hC_meas), hU_sdiff_zero, add_zero]
    rw [hμC_eq, Measure.map_apply measurable_subtype_coe hU_open.measurableSet,
      ENNReal.ofReal_mul hc₀, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Measure.restrict_add, Measure.restrict_add, lintegral_add_measure, lintegral_add_measure,
    hvol_2, hjump_2, hcant_2, add_zero, zero_add]

/-- Localized `Γ`-lower limit inequality `E(u, γ, A) ≤ E'(u, γ, A)` on any open `A ⊆ (a, b)`
for admissible pairs `(u, γ)` under `K < ∞` (`Theorem generalliminf`, `main.tex:1158–1195`). -/
theorem limitEnergyOn_le_seqGammaLiminfOn {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {A : Set ℝ} (hA_open : IsOpen A) (hA_sub : A ⊆ Ioo a b) :
    limitEnergyOn a b c₀ K u γ A ≤ seqGammaLiminfOn a b c₀ K ε u γ A := by
  classical
  let J : Set ℝ := approxJumpSet a b u
  obtain ⟨hJ_cnt, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  have hJ_meas : MeasurableSet J := hJ_cnt.measurableSet
  have hJ_vol : volume J = 0 := hJ_cnt.measure_zero volume
  obtain ⟨C, hC_meas, hC_sub, hCJ_disj, hC_vol, hC_cant_zero⟩ := exists_cantor_support_set hab hu
  let μC : Measure ℝ := (bvCantorPart a b u).totalVariation.map ((↑) : Ioo a b → ℝ)
  have hμC_J : μC J = 0 := by
    have : NullSingletonClass (bvCantorPart a b u).totalVariation := by
      rw [← isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation, bvCantorPart_def,
        SignedMeasure.singularContinuousPart_def]
      exact SignedMeasure.isDiffuseSignedMeasure_diffusePart _
    rw [Measure.map_apply measurable_subtype_coe hJ_meas]
    exact (hJ_cnt.preimage Subtype.val_injective).measure_zero _
  let w_jump : approxJumpSet a b u → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2))
  let κ_jump : Measure ℝ := Measure.sum fun x : approxJumpSet a b u ↦ w_jump x • Measure.dirac x.1
  have hκ_jump_compl : κ_jump Jᶜ = 0 := by
    rw [Measure.sum_apply _ hJ_meas.compl]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    simp [Measure.dirac_apply' x.1 hJ_meas.compl, show x.1 ∈ J from x.2]
  have hκ_jump_C : κ_jump C = 0 := measure_mono_null hCJ_disj.subset_compl_right hκ_jump_compl
  have hκ_jump_univ : κ_jump univ < ⊤ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm_eq : (fun x : approxJumpSet a b u ↦ (w_jump x • Measure.dirac x.1) univ) =
        w_jump := by ext x; simp
    rw [hterm_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
      (summable_cohesiveF_jump_all hab hc₀ hu)]
    exact ENNReal.ofReal_lt_top
  let κ : Measure ℝ := volume.restrict (Ioo a b) + κ_jump + μC
  have hκ_fin : κ (Ioo a b) ≠ ⊤ := by
    have h1 : (volume.restrict (Ioo a b)) (Ioo a b) ≠ ⊤ := by
      rw [Measure.restrict_apply_self, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have h2 : κ_jump (Ioo a b) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt hκ_jump_univ).ne
    have h3 : μC (Ioo a b) ≠ ⊤ := by
      rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioo]
      exact measure_ne_top _ _
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h3⟩
  let w : ℝ → ℝ := fun x ↦ (bvACDeriv a b u x - g x) ^ 2 + c₀ * |g x|
  have hw_int : IntegrableOn w (Ioo a b) volume := hl2.integrable_sq.add (hg.abs.const_mul c₀)
  let w_m : ℝ → ℝ := hw_int.aestronglyMeasurable.mk w
  have hw_m_meas : Measurable fun x ↦ ENNReal.ofReal (w_m x) :=
    hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ennreal_ofReal
  have hw_m_ae : w =ᵐ[volume.restrict (Ioo a b)] w_m := hw_int.aestronglyMeasurable.ae_eq_mk
  let S₀ : Set ℝ := Ioo a b \ (J ∪ C)
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ioo.diff (hJ_meas.union hC_meas)
  let φ : Fin 3 → ℝ → ℝ≥0∞
    | 0 => S₀.indicator (fun x ↦ ENNReal.ofReal (w_m x))
    | 1 => J.indicator (fun _ ↦ (2 : ℝ≥0∞))
    | 2 => C.indicator (fun _ ↦ ENNReal.ofReal c₀)
  have hφ_meas : ∀ i : Fin 3, Measurable (φ i) := by
    intro i; fin_cases i
    · exact hw_m_meas.indicator hS₀_meas
    · exact measurable_const.indicator hJ_meas
    · exact measurable_const.indicator hC_meas
  have heval_0 (U : Set ℝ) (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo a b) :
      ∫⁻ x in U, φ 0 x ∂κ =
        ENNReal.ofReal ((∫ x in U, (bvACDeriv a b u x - g x) ^ 2) + c₀ * ∫ x in U, |g x|) :=
    eval_phi0 hc₀ hg hl2 hJ_vol hC_vol hκ_jump_compl hC_cant_zero hw_m_ae hU_open hU_sub
  have heval_1 (U : Set ℝ) (hU_open : IsOpen U) :
      ∫⁻ x in U, φ 1 x ∂κ = 2 * ∑' x : {x : ℝ // x ∈ J ∧ x ∈ U},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2)) :=
    eval_phi1 rfl hJ_meas hJ_vol hμC_J hU_open
  have heval_2 (U : Set ℝ) (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo a b) :
      ∫⁻ x in U, φ 2 x ∂κ = ENNReal.ofReal (c₀ *
        (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' U)) :=
    eval_phi2 hc₀ hC_meas hC_vol hκ_jump_C hC_cant_zero hU_open hU_sub
  have hφ_le : ∀ (i : Fin 3) (U : Set ℝ), IsOpen U → U ⊆ Ioo a b →
      ∫⁻ x in U, φ i x ∂κ ≤ seqGammaLiminfOnENNReal a b c₀ K ε u γ U := by
    intro i U hU_open hU_sub
    fin_cases i
    · rw [heval_0 U hU_open hU_sub]
      have hvc := volCantor_le_seqGammaLiminfOnENNReal hab hc₀ hε_pos hε_lim hu hK hg hγ hl2
        hU_open hU_sub
      exact le_trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
        (mul_nonneg hc₀ measureReal_nonneg))) hvc
    · rw [heval_1 U hU_open]
      exact jump_le_seqGammaLiminfOnENNReal hab hc₀ hε_pos hε_lim γ hu hU_open hU_sub
    · rw [heval_2 U hU_open hU_sub]
      have hvc := volCantor_le_seqGammaLiminfOnENNReal hab hc₀ hε_pos hε_lim hu hK hg hγ hl2
        hU_open hU_sub
      have hvol_nn : 0 ≤ (∫ x in U, (bvACDeriv a b u x - g x) ^ 2) + c₀ * ∫ x in U, |g x| :=
        add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (mul_nonneg hc₀ (integral_nonneg fun _ ↦ abs_nonneg _))
      exact le_trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hvol_nn)) hvc
  have hbraides := setLIntegral_iSup_le_of_superadditive isOpen_Ioo
    (fun _ _ _ _ hUV _ ↦ seqGammaLiminfOnENNReal_mono hUV)
    (fun _ _ _ hVo _ _ hdisj ↦ seqGammaLiminfOnENNReal_superadditive hVo.measurableSet hdisj)
    κ hκ_fin hφ_meas hφ_le hA_open hA_sub
  have hsum_le_sup : ∀ x : ℝ, φ 0 x + φ 1 x + φ 2 x ≤ ⨆ i : Fin 3, φ i x := by
    intro x
    by_cases hxJ : x ∈ J
    · have h0 : φ 0 x = 0 :=
        indicator_of_notMem (fun (hm : x ∈ Ioo a b \ (J ∪ C)) ↦ hm.2 (Or.inl hxJ)) _
      have h2 : φ 2 x = 0 := indicator_of_notMem (Disjoint.notMem_of_mem_right hCJ_disj hxJ) _
      rw [h0, h2, zero_add, add_zero]
      exact le_iSup (fun i ↦ φ i x) 1
    · by_cases hxC : x ∈ C
      · have h0 : φ 0 x = 0 :=
          indicator_of_notMem (fun (hm : x ∈ Ioo a b \ (J ∪ C)) ↦ hm.2 (Or.inr hxC)) _
        have h1 : φ 1 x = 0 := indicator_of_notMem hxJ _
        rw [h0, h1, zero_add, zero_add]
        exact le_iSup (fun i ↦ φ i x) 2
      · have h1 : φ 1 x = 0 := indicator_of_notMem hxJ _
        have h2 : φ 2 x = 0 := indicator_of_notMem hxC _
        rw [h1, h2, add_zero, add_zero]
        exact le_iSup (fun i ↦ φ i x) 0
  have hadd_lint : (∫⁻ x in A, φ 0 x ∂κ) + (∫⁻ x in A, φ 1 x ∂κ) + (∫⁻ x in A, φ 2 x ∂κ) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ A := by
    rw [← lintegral_add_left (hφ_meas 0) (φ 1),
      ← lintegral_add_left (f := fun x ↦ φ 0 x + φ 1 x) ((hφ_meas 0).add (hφ_meas 1)) (φ 2)]
    exact (lintegral_mono hsum_le_sup).trans hbraides
  rw [heval_0 A hA_open hA_sub, heval_1 A hA_open, heval_2 A hA_open hA_sub] at hadd_lint
  have hlim_eq := limitEnergyOn_eq_of_admissible (K := K) hc₀ hu hK hg hl2 hA_sub
  rw [← hγ] at hlim_eq
  rw [hlim_eq]
  have hsum_jump := summable_cohesiveF_jump_sub hab hc₀ hu A
  have hjump_enn : 2 * (∑' x : {x : ℝ // x ∈ J ∧ x ∈ A},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2))) =
      ENNReal.ofReal (2 * ∑' x : {x : ℝ // x ∈ J ∧ x ∈ A},
        cohesiveF c₀ (|approxJump u x.1| / 2)) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity)) hsum_jump]
  have hnn_vol : 0 ≤ (∫ x in A, (bvACDeriv a b u x - g x) ^ 2) + c₀ * ∫ x in A, |g x| :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hc₀ (integral_nonneg fun _ ↦ abs_nonneg _))
  have hnn_jump : 0 ≤ 2 * ∑' x : {x : ℝ // x ∈ J ∧ x ∈ A},
      cohesiveF c₀ (|approxJump u x.1| / 2) :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
  have hnn_cant : 0 ≤ c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' A) :=
    mul_nonneg hc₀ measureReal_nonneg
  rw [hjump_enn, ← ENNReal.ofReal_add hnn_vol hnn_jump,
    ← ENNReal.ofReal_add (add_nonneg hnn_vol hnn_jump) hnn_cant] at hadd_lint
  have hnn_tot : 0 ≤ (∫ x in A, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in A, |g x|) +
      2 * (∑' x : {x : ℝ // x ∈ J ∧ x ∈ A}, cohesiveF c₀ (|approxJump u x.1| / 2)) +
      c₀ * (bvCantorPart a b u).totalVariation.real (((↑) : Ioo a b → ℝ) ⁻¹' A) := by
    linarith
  rw [← toEReal_seqGammaLiminfOnENNReal]
  have hfin := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hadd_lint
  rw [EReal.coe_ennreal_ofReal, max_eq_left hnn_tot] at hfin
  simpa only [add_assoc] using hfin

/-! ### 2. Global sequential and `𝓝[>] 0` filter `Γ`-liminf theorems (`K < ∞`) -/

/-- Global `Γ`-lower limit inequality `E(u, γ) ≤ E'(u, γ)` on admissible pairs
(`Theorem generalliminf`, `main.tex:1158–1195`). -/
theorem limitEnergy_le_seqGammaLiminf_of_admissible {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    limitEnergy a b c₀ K u γ ≤ seqGammaLiminf a b c₀ K ε u γ :=
  limitEnergyOn_le_seqGammaLiminfOn hab hc₀ hε_pos hε_lim hu hK hg hγ hl2 isOpen_Ioo Subset.rfl

/-- Unconditional global sequential `Γ`-liminf inequality `E(u, γ) ≤ E'(u, γ)` on all of
`L¹(a, b) × 𝓜(a, b)` for `0 < c₀`, enforcing `E'(u, γ) = ⊤` outside `IsLimitAdmissible` via
compactness (`Theorem com` + `Theorem generalliminf`). -/
theorem limitEnergy_le_seqGammaLiminf {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    limitEnergy a b c₀ K u γ ≤ seqGammaLiminf a b c₀ K ε u γ := by
  by_cases hadm : IsLimitAdmissible a b K u γ
  · rcases (isLimitAdmissible_iff a b K u γ).mp hadm with ⟨hu, hK, g, hg, hγ, hl2⟩
    exact limitEnergy_le_seqGammaLiminf_of_admissible hab hc₀.le hε_pos hε_lim hu hK hg hγ hl2
  · rw [limitEnergy_of_not_admissible hadm, seqGammaLiminf_def, seqGammaLiminfOn_def]
    refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun hconv ↦ ?_
    change ⊤ ≤ liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop
    rw [top_le_iff]
    by_contra hne_top
    have hlt_top : liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop < ⊤ :=
      lt_top_iff_ne_top.mpr hne_top
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ,
        liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop < (C₀ : EReal) := by
      cases hval : liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (lt_add_one r)⟩
      | top => rw [hval] at hlt_top; exact (lt_irrefl ⊤ hlt_top).elim
    have hfreq : ∃ᶠ n in atTop, approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n) < (C₀ : EReal) := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hle : (C₀ : EReal) ≤
          liminf (fun n ↦ approxEnergy a b c₀ K (ε n) (uSeq n) (γSeq n)) atTop :=
        Filter.le_liminf_of_le (by isBoundedDefault) (hnot.mono fun _ h ↦ not_lt.mp h)
      exact hC₀.not_ge hle
    obtain ⟨ψ, hψ_mono, hψ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨φ, u', γ', -, hφ_mono, -, -, hadm', hu'_l1, -, -, hγ'_flat, -⟩ :=
      exists_subseq_compactness hab hc₀ (fun k ↦ hε_pos (ψ k))
        (hε_lim.comp hψ_mono.tendsto_atTop) (uSeq ∘ ψ) (γSeq ∘ ψ) (fun k ↦ (hψ_lt k).le)
    have hsub_u : Tendsto (fun k ↦ uSeq (ψ (φ k))) atTop (𝓝 u) :=
      hconv.1.comp (hψ_mono.comp hφ_mono).tendsto_atTop
    have hsub_γ : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γSeq (ψ (φ k)))) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) :=
      hconv.2.comp (hψ_mono.comp hφ_mono).tendsto_atTop
    have hu_eq : u' = u := tendsto_nhds_unique hu'_l1 hsub_u
    have hγ_eq : γ' = γ :=
      congrArg FlatMeasureIoo.toSignedMeasure (tendsto_nhds_unique hγ'_flat hsub_γ)
    exact hadm (hu_eq ▸ hγ_eq ▸ hadm')

/-- Continuous-parameter filter `Γ`-liminf bound along `𝓝[>] (0 : ℝ)` on the product metric
space `L1Ioo a b × FlatMeasureIoo a b` for `K < ∞` and `0 < c₀`
(`Theorem mainresult (i)`, `main.tex:453–456`). -/
theorem hasGammaLiminf_nhdsGT_approxEnergyProd {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 < c₀) :
    PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf (𝓝[>] (0 : ℝ))
      (fun ε ↦ approxEnergyProd a b c₀ K ε) (limitEnergyProd a b c₀ K) := by
  rw [PaperLib.Analysis.CalculusOfVariations.hasGammaLiminf_iff]
  rintro ⟨u, μ⟩ p hp_tend
  let γ : SignedMeasure (Ioo a b) := μ.toSignedMeasure
  change limitEnergy a b c₀ K u γ ≤
    liminf (fun ε ↦ approxEnergyProd a b c₀ K ε (p ε)) (𝓝[>] 0)
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hLr, hrb⟩ := exists_between hlt
  have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), approxEnergyProd a b c₀ K ε (p ε) < r := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    exact hLr.not_ge (Filter.le_liminf_of_le (by isBoundedDefault)
      (hnot.mono fun _ h ↦ not_lt.mp h))
  have hex (n : ℕ) : ∃ ε ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
      approxEnergyProd a b c₀ K ε (p ε) < r :=
    (Filter.frequently_iff.mp hfreq) (Ioo_mem_nhdsGT (by positivity))
  choose εSeq hε_mem hε_lt using hex
  have hε_pos (n : ℕ) : 0 < εSeq n := (hε_mem n).1
  have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_mem n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hε_nhdsGT : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  have hp_seq : Tendsto (fun n ↦ p (εSeq n)) atTop (𝓝 (u, μ)) := hp_tend.comp hε_nhdsGT
  have hconv : TendstoL1Flat a b (fun n ↦ (p (εSeq n)).1)
      (fun n ↦ (p (εSeq n)).2.toSignedMeasure) u γ :=
    ⟨(continuous_fst.tendsto _).comp hp_seq, (continuous_snd.tendsto _).comp hp_seq⟩
  have hlim_seq : seqGammaLiminf a b c₀ K εSeq u γ ≤ r := by
    rw [seqGammaLiminf_def, seqGammaLiminfOn_def]
    refine iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hconv ?_))
    exact Filter.liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ (hε_lt n).le).frequently
  exact hrb.not_ge ((limitEnergy_le_seqGammaLiminf hab hc₀ hε_pos hε_lim u γ).trans hlim_seq)

end Papers.arxiv_2106_06470
