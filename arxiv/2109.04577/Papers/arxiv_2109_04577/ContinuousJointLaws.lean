module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gane Samb Lo, Mohammad Ahsanullah, and
   Aladji Babacar Niang, "Simultaneous Joint Lower and Upper record values Probability Laws for
   Absolutely Continuous or Discrete Data", arXiv:2109.04577 (v1),
   https://arxiv.org/abs/2109.04577.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2109_04577.Defs
public import TauCeti.Probability.Density

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Simultaneous Continuous Joint Record Laws (Propositions 1 and 2)

For an independent and identically distributed real sequence `Y : ℕ → Ω → ℝ` with atomless or
absolutely continuous common law `μ` (`μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))`),
this module establishes:

1. **Atomless pairwise distinctness and automatic almost-sure finiteness of record times**:
   almost-sure pairwise distinctness `Y m ω ≠ Y n ω` (`m ≠ n`) and almost-sure finiteness of all
   strong upper and lower record times `upperRecordTime (Y · ω) k < ⊤` and
   `lowerRecordTime (Y · ω) k < ⊤` for every atomless probability law `μ`, specialized to laws
   with a Lebesgue density `f`.
2. **Measurability and almost-everywhere nonnegativity** of the joint density kernels
   `continuousJointRecordPDF2` (`ℝ³ → ℝ`) and `continuousJointRecordPDF3` (`ℝ⁵ → ℝ`).
3. **Proposition 1 (Simultaneous continuous joint law for `n = 2`)**:
   `HasLaw`, `HasPDF`, `pdf =ᵐ[volume]`, and total-mass normalization (`∫ = 1`) for
   `jointRecordVec2 (Y · ω) = (Y 0 ω, Y_{(2)} ω, Y^{(2)} ω)`.
4. **Proposition 2 (Simultaneous continuous joint law for `n = 3`)**:
   `HasLaw`, `HasPDF`, `pdf =ᵐ[volume]`, and total-mass normalization (`∫ = 1`) for
   `jointRecordVec3 (Y · ω) = (Y 0 ω, Y_{(2)} ω, Y_{(3)} ω, Y^{(2)} ω, Y^{(3)} ω)`.

## Main declarations

- `ae_pairwise_ne_of_iIndepFun_nullSingleton`, `ae_upperRecordTime_lt_top_of_nullSingleton`,
  `ae_lowerRecordTime_lt_top_of_nullSingleton`,
  `ae_upper_and_lower_recordTime_lt_top_of_eq_withDensity`.
- `aemeasurable_continuousJointRecordPDF2`, `ae_nonneg_continuousJointRecordPDF2`,
  `aemeasurable_continuousJointRecordPDF3`, `ae_nonneg_continuousJointRecordPDF3`.
- `hasLaw_jointRecordVec2_of_eq_withDensity`, `hasPDF_jointRecordVec2_of_eq_withDensity`,
  `pdf_jointRecordVec2_ae_eq`, `integral_continuousJointRecordPDF2_eq_one`.
- `hasLaw_jointRecordVec3_of_eq_withDensity`, `hasPDF_jointRecordVec3_of_eq_withDensity`,
  `pdf_jointRecordVec3_ae_eq`, `integral_continuousJointRecordPDF3_eq_one`.

## Source correspondence

- Section 1 and Section 2.1.1:
  `ae_pairwise_ne_of_iIndepFun_nullSingleton`, `ae_upperRecordTime_lt_top_of_nullSingleton`,
  `ae_lowerRecordTime_lt_top_of_nullSingleton`,
  `ae_upper_and_lower_recordTime_lt_top_of_eq_withDensity`.
- Section 2.1.1, Proposition 1:
  `hasLaw_jointRecordVec2_of_eq_withDensity`, `hasPDF_jointRecordVec2_of_eq_withDensity`,
  `pdf_jointRecordVec2_ae_eq`, `integral_continuousJointRecordPDF2_eq_one`.
- Section 2.2.1, Proposition 2:
  `hasLaw_jointRecordVec3_of_eq_withDensity`, `hasPDF_jointRecordVec3_of_eq_withDensity`,
  `pdf_jointRecordVec3_ae_eq`, `integral_continuousJointRecordPDF3_eq_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_04577

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal ProbabilityTheory Topology

/-! ### 0. Internal Product-Measure, CDF-Endpoint, and Tuple-Law Helpers -/

section Helpers

private lemma hasLaw_measure_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (h : HasLaw X μ P)
    {s : Set α} (hs : MeasurableSet s) : P {ω | X ω ∈ s} = μ s := by
  rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hs]; rfl

private lemma exists_measurable_iIndepFun_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    ∃ Y' : ℕ → Ω → ℝ, (∀ n, Measurable (Y' n)) ∧ iIndepFun Y' P ∧
      (∀ n, HasLaw (Y' n) μ P) ∧ (∀ᵐ ω ∂P, ∀ n, Y n ω = Y' n ω) :=
  ⟨fun n ↦ (hlaw n).aemeasurable.mk (Y n), fun n ↦ (hlaw n).aemeasurable.measurable_mk,
    hindep.congr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk,
    fun n ↦ (hlaw n).congr (hlaw n).aemeasurable.ae_eq_mk.symm,
    ae_all_iff.mpr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk⟩

private lemma nullSingletonClass_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) : NullSingletonClass μ :=
  ⟨fun t ↦ hμ ▸ withDensity_absolutelyContinuous volume _ (measure_singleton t)⟩

private lemma measure_cdf_eq_one_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : μ {x : ℝ | cdf μ x = 1} = 0 := by
  let S : Set ℝ := {x : ℝ | cdf μ x = 1}
  by_cases hne : S.Nonempty
  · have hcl : IsClosed S := isClosed_singleton.preimage (Measure.continuous_cdf_of_noAtoms μ)
    obtain ⟨B, hB⟩ :=
      eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds zero_lt_one))
    have hbdd : BddBelow S := ⟨B, fun x hx ↦ le_of_not_gt fun hlt ↦ (hB x hlt.le).ne hx⟩
    let a : ℝ := sInf S
    have ha : cdf μ a = 1 := hcl.csInf_mem hne hbdd
    have hIoi : μ (Ioi a) = 0 := by
      have hr := Measure.measureReal_Ioi_eq_one_sub_cdf μ a
      rw [ha, sub_self, measureReal_eq_zero_iff] at hr
      exact hr
    have hsub : S ⊆ {a} ∪ Ioi a := fun x hx ↦
      (eq_or_lt_of_le (csInf_le hbdd hx)).imp Eq.symm id
    exact measure_mono_null hsub (measure_union_null (measure_singleton a) hIoi)
  · dsimp only [S] at hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma measure_cdf_eq_zero_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : μ {x : ℝ | cdf μ x = 0} = 0 := by
  let S : Set ℝ := {x : ℝ | cdf μ x = 0}
  by_cases hne : S.Nonempty
  · have hcl : IsClosed S := isClosed_singleton.preimage (Measure.continuous_cdf_of_noAtoms μ)
    obtain ⟨B, hB⟩ :=
      eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds zero_lt_one))
    have hbdd : BddAbove S := ⟨B, fun x hx ↦ le_of_not_gt fun hgt ↦ (hB x hgt.le).ne' hx⟩
    let a : ℝ := sSup S
    have ha : cdf μ a = 0 := hcl.csSup_mem hne hbdd
    have hIic : μ (Iic a) = 0 := by
      rw [cdf_eq_real, measureReal_eq_zero_iff] at ha; exact ha
    exact measure_mono_null (fun x hx ↦ le_csSup hbdd hx) hIic
  · dsimp only [S] at hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma ae_eq_zero_of_measure_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {s : Set ℝ} (hs : MeasurableSet s) (hnull : μ s = 0) : ∀ᵐ t ∂volume, t ∈ s → f t = 0 := by
  rw [hμ, withDensity_apply _ hs, lintegral_eq_zero_iff' hf.ennreal_ofReal.restrict] at hnull
  filter_upwards [ae_imp_of_ae_restrict hnull, hnn] with t ht hft hmem
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (ht hmem)) hft

private lemma ae_eq_zero_or_cdf_pos_and_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    ∀ᵐ t ∂volume, f t = 0 ∨ (0 < cdf μ t ∧ cdf μ t < 1) := by
  have : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  have hm0 : MeasurableSet {t : ℝ | cdf μ t = 0} :=
    (monotone_cdf μ).measurable (measurableSet_singleton 0)
  have hm1 : MeasurableSet {t : ℝ | cdf μ t = 1} :=
    (monotone_cdf μ).measurable (measurableSet_singleton 1)
  filter_upwards [ae_eq_zero_of_measure_eq_zero hμ hf hnn hm0 (measure_cdf_eq_zero_eq_zero μ),
    ae_eq_zero_of_measure_eq_zero hμ hf hnn hm1 (measure_cdf_eq_one_eq_zero μ)] with t h0 h1
  by_cases hc0 : cdf μ t = 0
  · exact Or.inl (h0 hc0)
  · by_cases hc1 : cdf μ t = 1
    · exact Or.inl (h1 hc1)
    · exact Or.inr ⟨lt_of_le_of_ne (cdf_nonneg μ t) (Ne.symm hc0),
        lt_of_le_of_ne (cdf_le_one μ t) hc1⟩

private lemma measure_Ici_of_nullSingleton (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) : μ (Ici x) = ENNReal.ofReal (1 - cdf μ x) := by
  rw [← measure_congr Ioi_ae_eq_Ici, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
    ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf]

private lemma measure_Icc_of_nullSingleton (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a ≤ b) :
    μ (Icc a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := by
  rw [← measure_congr Ioc_ae_eq_Icc, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
    ← measureReal_def, Measure.measureReal_Ioc_eq_cdf_sub μ hab]

private lemma qmp_fst {α β : Type*} [MeasureSpace α] [MeasureSpace β] :
    QuasiMeasurePreserving Prod.fst (volume : Measure (α × β)) volume :=
  Measure.quasiMeasurePreserving_fst

private lemma qmp_snd {α β : Type*} [MeasureSpace α] [MeasureSpace β] :
    QuasiMeasurePreserving Prod.snd (volume : Measure (α × β)) volume :=
  Measure.quasiMeasurePreserving_snd

private lemma ae_prod_pair {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ p : ℝ × ℝ ∂volume, P p.1 ∧ P p.2 := (qmp_fst.ae hP).and (qmp_snd.ae hP)

private lemma ae_prod_triple {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, P p.1 ∧ P p.2.1 ∧ P p.2.2 :=
  (qmp_fst.ae hP).and (qmp_snd.ae (ae_prod_pair hP))

private lemma ae_prod_five {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ ∂volume,
      P p.1 ∧ P p.2.1 ∧ P p.2.2.1 ∧ P p.2.2.2.1 ∧ P p.2.2.2.2 :=
  (qmp_fst.ae hP).and (qmp_snd.ae ((qmp_fst.ae hP).and (qmp_snd.ae (ae_prod_triple hP))))

private def equivFin3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma equivFin3_apply (v : Fin 3 → ℝ) : equivFin3 v = (v 0, v 1, v 2) := rfl

private lemma measurePreserving_equivFin3 (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving equivFin3 (Measure.pi fun _ : Fin 3 ↦ μ) (μ.prod (μ.prod μ)) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0)

private def equivFin5 : (Fin 5 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0).trans <|
    (MeasurableEquiv.refl ℝ).prodCongr <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans <|
        (MeasurableEquiv.refl ℝ).prodCongr equivFin3

private lemma equivFin5_apply (v : Fin 5 → ℝ) : equivFin5 v = (v 0, v 1, v 2, v 3, v 4) := rfl

private lemma measurePreserving_equivFin5 (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving equivFin5 (Measure.pi fun _ : Fin 5 ↦ μ)
      (μ.prod (μ.prod (μ.prod (μ.prod μ)))) :=
  ((MeasurePreserving.id μ).prod
    (((MeasurePreserving.id μ).prod (measurePreserving_equivFin3 μ)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 4 ↦ μ) 0))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 5 ↦ μ) 0)

private lemma hasLaw_comp_measurePreserving {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μa : Measure α} {μb : Measure β}
    {X : Ω → α} {e : α → β} (hX : HasLaw X μa P) (he : MeasurePreserving e μa μb) :
    HasLaw (e ∘ X) μb P := by
  refine ⟨he.measurable.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hX.aemeasurable,
    hX.map_eq, he.map_eq]

private lemma prod_volume_withDensity {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure β)]
    {g₁ : α → ℝ≥0∞} {g₂ : β → ℝ≥0∞} (hg₁ : AEMeasurable g₁ volume) (hg₂ : AEMeasurable g₂ volume) :
    (volume.withDensity g₁).prod (volume.withDensity g₂) =
      (volume : Measure (α × β)).withDensity (fun p ↦ g₁ p.1 * g₂ p.2) ∧
      AEMeasurable (fun p : α × β ↦ g₁ p.1 * g₂ p.2) volume :=
  ⟨MeasureTheory.prod_withDensity₀ hg₁ hg₂,
    (hg₁.comp_quasiMeasurePreserving qmp_fst).mul (hg₂.comp_quasiMeasurePreserving qmp_snd)⟩

private lemma integral_eq_one_of_hasLaw_withDensity
    {E : Type*} [MeasureSpace E] {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : E → ℝ}
    (hg_meas : AEMeasurable g volume) (hg_nn : 0 ≤ᵐ[volume] g)
    {Z : (ℕ → ℝ) → E}
    (hZ : HasLaw Z (volume.withDensity fun q ↦ ENNReal.ofReal (g q))
      (Measure.infinitePi fun _ : ℕ ↦ μ)) :
    ∫ q : E, g q = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hprob : IsProbabilityMeasure (volume.withDensity fun q ↦ ENNReal.ofReal (g q)) := by
    rw [← hZ.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have h1 : ∫ _ : E, (1 : ℝ) ∂(volume.withDensity fun q ↦ ENNReal.ofReal (g q)) = 1 := by
    simp [probReal_univ]
  rw [TauCeti.Probability.integral_withDensity_ofReal hg_meas hg_nn] at h1
  simpa using h1

private lemma measurableSet_chain5 :
    MeasurableSet {q : ℝ × ℝ × ℝ × ℝ × ℝ |
      q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2} := by
  have m1 : Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.1) := measurable_fst
  have m2 : Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.1) := measurable_fst.comp measurable_snd
  have m3 : Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have m4 : Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have m5 : Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (measurableSet_lt m3 m2).inter <| (measurableSet_lt m2 m1).inter <|
    (measurableSet_lt m1 m4).inter (measurableSet_lt m4 m5)

private lemma measurable_cdf_coords5 (μ : Measure ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ cdf μ q.1) ∧
    Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ cdf μ q.2.1) ∧
    Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ cdf μ q.2.2.2.1) :=
  ⟨(monotone_cdf μ).measurable.comp measurable_fst,
    (monotone_cdf μ).measurable.comp (measurable_fst.comp measurable_snd),
    (monotone_cdf μ).measurable.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))⟩

end Helpers

/-! ### 1. Atomless Pairwise Distinctness and Record-Time Finiteness -/

section RecordFiniteness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Under an atomless common law `μ`, independent identically distributed observations
`Y : ℕ → Ω → ℝ` are almost surely pairwise distinct. -/
theorem ae_pairwise_ne_of_iIndepFun_nullSingleton [IsProbabilityMeasure P] [NullSingletonClass μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, m ≠ n → Y m ω ≠ Y n ω := by
  refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ ?_
  by_cases hmn : m = n
  · exact Eventually.of_forall fun _ h ↦ (h hmn).elim
  · have hpair : HasLaw (fun ω ↦ (Y m ω, Y n ω)) (μ.prod μ) P :=
      ⟨(hlaw m).aemeasurable.prodMk (hlaw n).aemeasurable, by
        rw [(hindep.indepFun hmn).map_prod_eq_prod_map_map
          (hlaw m).aemeasurable (hlaw n).aemeasurable, (hlaw m).map_eq, (hlaw n).map_eq]⟩
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [ae_iff]
    have hset : {ω | ¬ (m ≠ n → Y m ω ≠ Y n ω)} = {ω | (Y m ω, Y n ω) ∈ {p : ℝ × ℝ | p.1 = p.2}} :=
      by ext ω; simp [hmn]
    rw [hset, hasLaw_measure_preimage hpair hdiag, Measure.prod_apply hdiag]
    simp

private lemma measure_forall_gt_le_eq_zero [NullSingletonClass μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P)
    (m : ℕ) : P {ω | ∀ j, m < j → Y j ω ≤ Y m ω} = 0 := by
  have hle (d : ℕ) : P {ω | ∀ j, m < j → Y j ω ≤ Y m ω} ≤ ∫⁻ x, (μ (Iic x)) ^ d ∂μ := by
    let idx : Unit ⊕ Fin d → ℕ := Sum.elim (fun _ ↦ m) (fun j ↦ m + 1 + j.1)
    have hidx : Function.Injective idx := by
      rintro (_ | i) (_ | j) h <;> simp [idx, Fin.ext_iff] at h ⊢ <;> omega
    have hpi : HasLaw (fun ω u ↦ Y (idx u) ω) (Measure.pi fun _ : Unit ⊕ Fin d ↦ μ) P :=
      (hindep.precomp hidx).hasLaw_pi fun u ↦ hlaw (idx u)
    let e : (Unit ⊕ Fin d → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin d ↦ ℝ)).trans
        ((MeasurableEquiv.funUnique Unit ℝ).prodCongr (MeasurableEquiv.refl (Fin d → ℝ)))
    have hmp : MeasurePreserving e (Measure.pi fun _ : Unit ⊕ Fin d ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin d ↦ μ)) :=
      ((measurePreserving_funUnique μ Unit).prod
        (MeasurePreserving.id (Measure.pi fun _ : Fin d ↦ μ))).comp
        (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Fin d ↦ μ))
    have hU := hasLaw_comp_measurePreserving hpi hmp
    let A : Set (ℝ × (Fin d → ℝ)) := {p | ∀ j : Fin d, p.2 j ≤ p.1}
    have hAm : MeasurableSet A := by
      have heq : A = ⋂ j ∈ (Finset.univ : Finset (Fin d)), {p | p.2 j ≤ p.1} := by ext p; simp [A]
      exact heq ▸ Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_fst
    have hsub : {ω | ∀ j, m < j → Y j ω ≤ Y m ω} ⊆
        {ω | (e ∘ fun ω' u ↦ Y (idx u) ω') ω ∈ A} :=
      fun ω hω (j : Fin d) ↦ hω (m + 1 + j.1) (by omega)
    refine (measure_mono hsub).trans ?_
    rw [hasLaw_measure_preimage hU hAm, Measure.prod_apply hAm]
    refine le_of_eq (lintegral_congr fun x ↦ ?_)
    have hfib : Prod.mk x ⁻¹' A = Set.univ.pi (fun _ : Fin d ↦ Iic x) := by
      ext v; simp [A, Pi.le_def]
    rw [hfib, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hae_lt : ∀ᵐ x ∂μ, μ (Iic x) < 1 := by
    have hae_cdf : ∀ᵐ x ∂μ, cdf μ x < 1 := by
      rw [ae_iff]
      have heq : {x : ℝ | ¬ cdf μ x < 1} = {x : ℝ | cdf μ x = 1} := by
        ext x
        simp only [mem_ofPred_eq]
        exact ⟨fun h ↦ le_antisymm (cdf_le_one μ x) (not_lt.mp h), fun h ↦ by linarith⟩
      rw [heq]; exact measure_cdf_eq_one_eq_zero μ
    filter_upwards [hae_cdf] with x hx
    rw [← ofReal_cdf μ x]
    exact ENNReal.ofReal_lt_one.mpr hx
  have hm_pow (d : ℕ) : Measurable (fun x : ℝ ↦ (μ (Iic x)) ^ d) := by
    simp_rw [← ofReal_cdf μ]
    exact (monotone_cdf μ).measurable.ennreal_ofReal.pow_const d
  have htend : Tendsto (fun d ↦ ∫⁻ x, (μ (Iic x)) ^ d ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun d x ↦ (μ (Iic x)) ^ d) (f := fun _ ↦ 0) (fun _ : ℝ ↦ (1 : ℝ≥0∞))
      hm_pow (fun d ↦ Eventually.of_forall fun x ↦ pow_le_one' (prob_le_one (μ := μ)) d)
      (by simp) (hae_lt.mono fun x hx ↦ ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hx)
    simpa using hdom
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)

/-- Under an atomless common law `μ`, every strong upper record time
`upperRecordTime (Y · ω) k` of an i.i.d. sequence `Y` is almost surely finite. -/
theorem ae_upperRecordTime_lt_top_of_nullSingleton [NullSingletonClass μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) (k : ℕ) :
    ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) k < ⊤ := by
  obtain ⟨Y', _, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  have hno_stall : ∀ᵐ ω ∂P, ∀ m : ℕ, ¬ (∀ j, m < j → Y' j ω ≤ Y' m ω) :=
    ae_all_iff.mpr fun m ↦ by
      rw [ae_iff]; push Not
      exact measure_forall_gt_le_eq_zero hindep' hlaw' m
  have hfin' : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y' m ω) k < ⊤ := by
    induction k with
    | zero => exact Eventually.of_forall fun _ ↦ by simp
    | succ k ih =>
      filter_upwards [ih, hno_stall] with ω hk hωn
      rw [lt_top_iff_ne_top]; intro htop
      rcases (upperRecordTime_succ_eq_top_iff (fun m ↦ Y' m ω) k).mp htop with hk_top | ⟨m, _, hle⟩
      exacts [hk.ne hk_top, hωn m hle]
  filter_upwards [hfin', hae] with ω hω hYeq
  rwa [funext hYeq]

/-- Under an atomless common law `μ`, every strong lower record time
`lowerRecordTime (Y · ω) k` of an i.i.d. sequence `Y` is almost surely finite. -/
theorem ae_lowerRecordTime_lt_top_of_nullSingleton [NullSingletonClass μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) (k : ℕ) :
    ∀ᵐ ω ∂P, lowerRecordTime (fun m ↦ Y m ω) k < ⊤ := by
  let μn : Measure ℝ := μ.map Neg.neg
  have : IsProbabilityMeasure μn :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have : NullSingletonClass μn := ⟨fun t ↦ by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton t)]
    have hpre : Neg.neg ⁻¹' ({t} : Set ℝ) = {-t} := by ext x; simp
    rw [hpre, measure_singleton]⟩
  have hindep_neg : iIndepFun (fun n ω ↦ -Y n ω) P :=
    hindep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hlaw_neg (n : ℕ) : HasLaw (fun ω ↦ -Y n ω) μn P :=
    (hasLaw_map measurable_neg.aemeasurable).comp (hlaw n)
  filter_upwards [ae_upperRecordTime_lt_top_of_nullSingleton hindep_neg hlaw_neg k] with ω hω
  rwa [lowerRecordTime_eq_upperRecordTime_neg]

/-- When `μ` admits a density `f` with respect to Lebesgue measure `volume`, both
`upperRecordTime (Y · ω) k` and `lowerRecordTime (Y · ω) k` are almost surely finite for all
`k : ℕ`. -/
theorem ae_upper_and_lower_recordTime_lt_top_of_eq_withDensity {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) (k : ℕ) :
    ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) k < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) k < ⊤ := by
  have : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  exact (ae_upperRecordTime_lt_top_of_nullSingleton hindep hlaw k).and
    (ae_lowerRecordTime_lt_top_of_nullSingleton hindep hlaw k)

end RecordFiniteness

/-! ### 2. Measurability and Almost-Everywhere Nonnegativity of Joint Record Densities -/

section DensityMeasurability

/-- `volume`-almost-everywhere measurability of the `n = 2` joint record density
`continuousJointRecordPDF2` on `ℝ × ℝ × ℝ`. -/
theorem aemeasurable_continuousJointRecordPDF2 {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable
      (fun q : ℝ × ℝ × ℝ ↦ continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2) volume := by
  have hS : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.1 < q.1 ∧ q.1 < q.2.2} :=
    (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
  have heq : (fun q : ℝ × ℝ × ℝ ↦ continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2) =
      {q : ℝ × ℝ × ℝ | q.2.1 < q.1 ∧ q.1 < q.2.2}.indicator fun q ↦
        f q.1 * f q.2.1 * f q.2.2 * (1 / (1 - cdf μ q.1) + 1 / cdf μ q.1) := by
    ext q
    by_cases hq : q.2.1 < q.1 ∧ q.1 < q.2.2 <;>
      simp [continuousJointRecordPDF2_def, Set.mem_ofPred_eq, hq]
  have hker : Measurable (fun q : ℝ × ℝ × ℝ ↦ 1 / (1 - cdf μ q.1) + 1 / cdf μ q.1) := by
    have hF : Measurable (fun q : ℝ × ℝ × ℝ ↦ cdf μ q.1) :=
      (monotone_cdf μ).measurable.comp measurable_fst
    fun_prop
  rw [heq]
  exact (((hf.comp_quasiMeasurePreserving qmp_fst).mul
    (hf.comp_quasiMeasurePreserving (qmp_fst.comp qmp_snd))).mul
    (hf.comp_quasiMeasurePreserving (qmp_snd.comp qmp_snd)) |>.mul
    hker.aemeasurable).indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousJointRecordPDF2` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousJointRecordPDF2 {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ × ℝ ↦ continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2 := by
  filter_upwards [ae_prod_triple hnn] with q ⟨hf1, hf2, hf3⟩
  rw [continuousJointRecordPDF2_def]
  split_ifs
  · have hF0 : 0 ≤ cdf μ q.1 := cdf_eq_real μ q.1 ▸ measureReal_nonneg
    have hF1 : 0 ≤ 1 - cdf μ q.1 := sub_nonneg.mpr (cdf_le_one μ q.1)
    exact mul_nonneg (mul_nonneg (mul_nonneg hf1 hf2) hf3)
      (add_nonneg (div_nonneg zero_le_one hF1) (div_nonneg zero_le_one hF0))
  · exact le_rfl

/-- `volume`-almost-everywhere measurability of the `n = 3` joint record density
`continuousJointRecordPDF3` on `ℝ × ℝ × ℝ × ℝ × ℝ`. -/
theorem aemeasurable_continuousJointRecordPDF3 {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      continuousJointRecordPDF3 f (cdf μ) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) volume := by
  let S : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {q | q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2}
  have hS : MeasurableSet S := measurableSet_chain5
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        continuousJointRecordPDF3 f (cdf μ) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) =
      S.indicator fun q ↦ f q.1 * f q.2.1 * f q.2.2.1 * f q.2.2.2.1 * f q.2.2.2.2 *
        continuousRecordKernel3 (cdf μ) q.1 q.2.1 q.2.2.2.1 := by
    ext q
    by_cases hq : q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2 <;>
      simp [S, continuousJointRecordPDF3_def, Set.mem_ofPred_eq, hq]
  have hker : Measurable (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      continuousRecordKernel3 (cdf μ) q.1 q.2.1 q.2.2.2.1) := by
    simp_rw [continuousRecordKernel3_def]
    obtain ⟨hFx, hFy, hFz⟩ := measurable_cdf_coords5 μ
    fun_prop
  have q1 := qmp_fst (α := ℝ) (β := ℝ × ℝ × ℝ × ℝ)
  have q2 := qmp_fst.comp (qmp_snd (α := ℝ) (β := ℝ × ℝ × ℝ × ℝ))
  have q3 := qmp_fst.comp (qmp_snd.comp (qmp_snd (α := ℝ) (β := ℝ × ℝ × ℝ × ℝ)))
  have q4 := qmp_fst.comp (qmp_snd.comp (qmp_snd.comp (qmp_snd (α := ℝ) (β := ℝ × ℝ × ℝ × ℝ))))
  have q5 := qmp_snd.comp (qmp_snd.comp (qmp_snd.comp (qmp_snd (α := ℝ) (β := ℝ × ℝ × ℝ × ℝ))))
  rw [heq]
  exact ((((((hf.comp_quasiMeasurePreserving q1).mul
    (hf.comp_quasiMeasurePreserving q2)).mul
    (hf.comp_quasiMeasurePreserving q3)).mul
    (hf.comp_quasiMeasurePreserving q4)).mul
    (hf.comp_quasiMeasurePreserving q5)).mul
    hker.aemeasurable).indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousJointRecordPDF3` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousJointRecordPDF3 {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      continuousJointRecordPDF3 f (cdf μ) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  filter_upwards [ae_prod_five hnn] with q ⟨hf1, hf2, hf3, hf4, hf5⟩
  rw [continuousJointRecordPDF3_def]
  split_ifs with hch
  · have hFy0 : 0 ≤ cdf μ q.2.1 := cdf_eq_real μ q.2.1 ▸ measureReal_nonneg
    have hFx0 : 0 ≤ cdf μ q.1 := cdf_nonneg μ q.1
    have hFz1 : cdf μ q.2.2.2.1 ≤ 1 := cdf_le_one μ q.2.2.2.1
    have hFx1 : cdf μ q.1 ≤ 1 := cdf_le_one μ q.1
    have hL : 0 ≤ continuousRecordKernel3 (cdf μ) q.1 q.2.1 q.2.2.2.1 := by
      rw [continuousRecordKernel3_eq_sum]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      fin_cases r <;> rw [continuousRecordKernel3Term_def] <;> dsimp only <;>
        refine div_nonneg (zero_le_one' ℝ) (mul_nonneg (mul_nonneg ?_ ?_) ?_) <;> linarith
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hf1 hf2) hf3) hf4) hf5) hL
  · exact le_rfl

end DensityMeasurability

/-! ### 3. Proposition 1 (`n = 2` Simultaneous Continuous Joint Law) -/

section ContinuousJointLaw2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
private lemma measure_threeMilestone_oneGap
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P)
    {idx : Fin 3 → ℕ} (hidx : Function.Injective idx) {d : ℕ}
    (hdis : ∀ (k : Fin 3) (j : Fin d), idx k ≠ 2 + j.1)
    {T : Set (ℝ × ℝ × ℝ)} (hT : MeasurableSet T) {B : ℝ × ℝ × ℝ → Set ℝ}
    (hB_pair : MeasurableSet {p : (ℝ × ℝ × ℝ) × ℝ | p.2 ∈ B p.1}) :
    P {ω | (Y (idx 0) ω, Y (idx 1) ω, Y (idx 2) ω) ∈ T ∧
        ∀ j : Fin d, Y (2 + j.1) ω ∈ B (Y (idx 0) ω, Y (idx 1) ω, Y (idx 2) ω)} =
      ∫⁻ q in T, (μ (B q)) ^ d ∂(μ.prod (μ.prod μ)) := by
  let s : Fin 3 ⊕ Fin d → ℕ := Sum.elim idx (fun j ↦ 2 + j.1)
  have hs : Function.Injective s := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hidx h)
    · exact (hdis i j h).elim
    · exact (hdis j i h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (by dsimp [s] at h; omega))
  have hpi : HasLaw (fun ω u ↦ Y (s u) ω) (Measure.pi fun _ : Fin 3 ⊕ Fin d ↦ μ) P :=
    (hindep.precomp hs).hasLaw_pi fun u ↦ hlaw (s u)
  let e : (Fin 3 ⊕ Fin d → ℝ) ≃ᵐ (ℝ × ℝ × ℝ) × (Fin d → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin d ↦ ℝ)).trans
      (equivFin3.prodCongr (MeasurableEquiv.refl (Fin d → ℝ)))
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 3 ⊕ Fin d ↦ μ)
      ((μ.prod (μ.prod μ)).prod (Measure.pi fun _ : Fin d ↦ μ)) :=
    ((measurePreserving_equivFin3 μ).prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin d ↦ μ))).comp
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin d ↦ μ))
  have hUV := hasLaw_comp_measurePreserving hpi hmp
  let A : Set ((ℝ × ℝ × ℝ) × (Fin d → ℝ)) := {p | p.1 ∈ T ∧ ∀ j : Fin d, p.2 j ∈ B p.1}
  have hAm : MeasurableSet A := by
    have heq : A = (Prod.fst ⁻¹' T) ∩
        ⋂ j ∈ (Finset.univ : Finset (Fin d)),
          (fun p : (ℝ × ℝ × ℝ) × (Fin d → ℝ) ↦ (p.1, p.2 j)) ⁻¹'
            {r : (ℝ × ℝ × ℝ) × ℝ | r.2 ∈ B r.1} := by ext p; simp [A]
    exact heq ▸ (measurable_fst hT).inter (Finset.measurableSet_biInter _ fun j _ ↦
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) hB_pair)
  have hpre : {ω | (Y (idx 0) ω, Y (idx 1) ω, Y (idx 2) ω) ∈ T ∧
      ∀ j : Fin d, Y (2 + j.1) ω ∈ B (Y (idx 0) ω, Y (idx 1) ω, Y (idx 2) ω)} =
      {ω | (e ∘ fun ω' u ↦ Y (s u) ω') ω ∈ A} := rfl
  rw [hpre, hasLaw_measure_preimage hUV hAm, Measure.prod_apply hAm]
  have hfib : (fun q : ℝ × ℝ × ℝ ↦ (Measure.pi fun _ : Fin d ↦ μ) (Prod.mk q ⁻¹' A)) =
      T.indicator fun q ↦ (μ (B q)) ^ d := by
    ext q
    by_cases hq : q ∈ T
    · rw [indicator_of_mem hq]
      have hf : Prod.mk q ⁻¹' A = Set.univ.pi (fun _ : Fin d ↦ B q) := by ext v; simp [A, hq]
      rw [hf, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hf : Prod.mk q ⁻¹' A = ∅ := by ext v; simp [A, hq]
      simp [hq, hf]
  rw [hfib, lintegral_indicator hT]

/-- **Proposition 1 (Simultaneous continuous joint law for `n = 2`)**:
for an i.i.d. sequence `Y : ℕ → Ω → ℝ` whose common law `μ` has nonnegative Lebesgue density `f`,
`jointRecordVec2 (Y · ω) = (Y 0 ω, Y_{(2)} ω, Y^{(2)} ω)` has joint Lebesgue density
`continuousJointRecordPDF2 f (cdf μ)`. -/
theorem hasLaw_jointRecordVec2_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦ jointRecordVec2 (fun m ↦ Y m ω))
      (volume.withDensity fun q : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2)) P := by
  have : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  have hZ_ae : (fun ω ↦ jointRecordVec2 (fun m ↦ Y m ω)) =ᵐ[P]
      (fun ω ↦ jointRecordVec2 (fun m ↦ Y' m ω)) :=
    hae.mono fun ω hω ↦ congrArg jointRecordVec2 (funext hω)
  refine HasLaw.congr ?_ hZ_ae
  refine ⟨(measurable_jointRecordVec2 hY'm).aemeasurable, ?_⟩
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply (measurable_jointRecordVec2 hY'm) hS, withDensity_apply _ hS]
  let C₃ : Set (ℝ × ℝ × ℝ) := {q | q.2.1 < q.1 ∧ q.1 < q.2.2}
  have hC₃ : MeasurableSet C₃ :=
    (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
  let T : Set (ℝ × ℝ × ℝ) := S ∩ C₃
  have hTm : MeasurableSet T := hS.inter hC₃
  let E₁ : ℕ → Set Ω := fun d ↦
    {ω | upperRecordTime (fun m ↦ Y' m ω) 1 = 1 ∧
      lowerRecordTime (fun m ↦ Y' m ω) 1 = ↑(2 + d) ∧
      jointRecordVec2 (fun m ↦ Y' m ω) ∈ S}
  let E₂ : ℕ → Set Ω := fun d ↦
    {ω | lowerRecordTime (fun m ↦ Y' m ω) 1 = 1 ∧
      upperRecordTime (fun m ↦ Y' m ω) 1 = ↑(2 + d) ∧
      jointRecordVec2 (fun m ↦ Y' m ω) ∈ S}
  have hE₁m (d : ℕ) : MeasurableSet (E₁ d) :=
    (measurableSet_upperRecordTime_eq hY'm 1 1).inter <|
      (measurableSet_lowerRecordTime_eq hY'm 1 ((2 + d : ℕ) : ℕ∞)).inter
        ((measurable_jointRecordVec2 hY'm) hS)
  have hE₂m (d : ℕ) : MeasurableSet (E₂ d) :=
    (measurableSet_lowerRecordTime_eq hY'm 1 1).inter <|
      (measurableSet_upperRecordTime_eq hY'm 1 ((2 + d : ℕ) : ℕ∞)).inter
        ((measurable_jointRecordVec2 hY'm) hS)
  have hE₁_dis : Pairwise (Disjoint on E₁) := fun a b hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦
    hab (by have h := Nat.cast_injective (ha.2.1.symm.trans hb.2.1); omega)
  have hE₂_dis : Pairwise (Disjoint on E₂) := fun a b hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦
    hab (by have h := Nat.cast_injective (ha.2.1.symm.trans hb.2.1); omega)
  have hbranch_dis : Disjoint (⋃ d, E₁ d) (⋃ d, E₂ d) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      obtain ⟨d₁, hu1, _, -⟩ := mem_iUnion.mp h1
      obtain ⟨d₂, _, hu2, -⟩ := mem_iUnion.mp h2
      have heq : ((1 : ℕ) : ℕ∞) = ((2 + d₂ : ℕ) : ℕ∞) := hu1.symm.trans hu2
      have h := Nat.cast_injective heq
      omega
  have hae_part : ((fun ω ↦ jointRecordVec2 (fun m ↦ Y' m ω)) ⁻¹' S : Set Ω) =ᵐ[P]
      (⋃ d, E₁ d) ∪ (⋃ d, E₂ d) := by
    filter_upwards [ae_pairwise_ne_of_iIndepFun_nullSingleton hindep' hlaw',
      ae_upper_and_lower_recordTime_lt_top_of_eq_withDensity hμ hindep' hlaw' 1] with ω hne hfin
    simp only [E₁, E₂, mem_preimage, mem_union, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hZS ↦ ?_, by rintro (⟨_, _, _, hZS⟩ | ⟨_, _, _, hZS⟩) <;> exact hZS⟩
    have h10 : Y' 1 ω ≠ Y' 0 ω := hne 1 0 (by decide)
    rcases (upperRecordTime_one_and_lowerRecordTime_one_lt_top_iff (fun m ↦ Y' m ω)).mp hfin with
      ⟨hlt, hl_top⟩ | ⟨hlt, hu_top⟩
    · obtain ⟨nl, hnl⟩ := ENat.ne_top_iff_exists.mp hl_top.ne
      obtain ⟨nu, hnu⟩ := ENat.ne_top_iff_exists.mp (hlt.trans hl_top).ne
      have hge := one_le_of_upperRecordTime_succ_eq_coe hnu.symm
      have hlt' := Nat.cast_lt.mp (hnu ▸ hnl ▸ hlt)
      have hh : nu - 1 = 0 := by
        by_contra hh0
        obtain ⟨heq0, -⟩ := (upperRecordTime_one_eq_and_lowerRecordTime_one_eq_iff
          (fun m ↦ Y' m ω) (nu - 1) (nl - nu - 1)).mp
          ⟨hnu.symm.trans (congrArg Nat.cast (by omega)),
            hnl.symm.trans (congrArg Nat.cast (by omega))⟩
        exact h10 (heq0 1 le_rfl (by omega))
      exact Or.inl ⟨nl - 2,
        hnu.symm.trans ((congrArg Nat.cast (by omega : nu = 1)).trans Nat.cast_one),
        hnl.symm.trans (congrArg Nat.cast (by omega)), hZS⟩
    · obtain ⟨nu, hnu⟩ := ENat.ne_top_iff_exists.mp hu_top.ne
      obtain ⟨nl, hnl⟩ := ENat.ne_top_iff_exists.mp (hlt.trans hu_top).ne
      have hge := one_le_of_lowerRecordTime_succ_eq_coe hnl.symm
      have hlt' := Nat.cast_lt.mp (hnl ▸ hnu ▸ hlt)
      have hh : nl - 1 = 0 := by
        by_contra hh0
        obtain ⟨heq0, -⟩ := (lowerRecordTime_one_eq_and_upperRecordTime_one_eq_iff
          (fun m ↦ Y' m ω) (nl - 1) (nu - nl - 1)).mp
          ⟨hnl.symm.trans (congrArg Nat.cast (by omega)),
            hnu.symm.trans (congrArg Nat.cast (by omega))⟩
        exact h10 (heq0 1 le_rfl (by omega))
      exact Or.inr ⟨nu - 2,
        hnl.symm.trans ((congrArg Nat.cast (by omega : nl = 1)).trans Nat.cast_one),
        hnu.symm.trans (congrArg Nat.cast (by omega)), hZS⟩
  have hE₁_eval (d : ℕ) :
      P (E₁ d) = ∫⁻ q in T, (μ (Ici q.1)) ^ d ∂(μ.prod (μ.prod μ)) := by
    let idx : Fin 3 → ℕ := ![0, 2 + d, 1]
    have hidx : Function.Injective idx := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp [idx] at h ⊢ <;> omega
    have hdis : ∀ (k : Fin 3) (j : Fin d), idx k ≠ 2 + j.1 := by
      intro k j; fin_cases k <;> simp [idx] <;> omega
    have hE₁_eq : E₁ d = {ω | (Y' (idx 0) ω, Y' (idx 1) ω, Y' (idx 2) ω) ∈ T ∧
        ∀ j : Fin d, Y' (2 + j.1) ω ∈ Ici (Y' (idx 0) ω, Y' (idx 1) ω, Y' (idx 2) ω).1} := by
      ext ω; simp only [E₁, T, C₃, idx, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, mem_ofPred_eq, mem_inter_iff, mem_Ici]
      have hiff := upperRecordTime_one_eq_and_lowerRecordTime_one_eq_iff (fun m ↦ Y' m ω) 0 d
      simp only [Nat.add_zero, Nat.cast_one] at hiff
      refine ⟨fun ⟨hu, hl, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hlt1, hlt2⟩, hgap⟩ ↦ ?_⟩
      · obtain ⟨_, hyu, hge, hyl⟩ := hiff.mp ⟨hu, hl⟩
        rw [jointRecordVec2_def, lowerRecordVal_of_eq_coe hl, upperRecordVal_of_eq_coe hu] at hZS
        exact ⟨⟨hZS, hyl, hyu⟩, fun j ↦ hge (2 + j.1) (by omega) (by omega)⟩
      · obtain ⟨hu, hl⟩ := hiff.mpr ⟨fun r hr1 hr0 ↦ (by omega : False).elim, hlt2,
          fun r hr1 hr2 ↦ by
            have hr_eq : 2 + (r - 2) = r := by omega
            exact hr_eq ▸ hgap ⟨r - 2, by omega⟩,
          hlt1⟩
        refine ⟨hu, hl, ?_⟩
        rwa [jointRecordVec2_def, lowerRecordVal_of_eq_coe hl, upperRecordVal_of_eq_coe hu]
    rw [hE₁_eq]
    exact measure_threeMilestone_oneGap (B := fun q ↦ Ici q.1) hindep' hlaw' hidx hdis hTm
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd)
  have hE₂_eval (d : ℕ) :
      P (E₂ d) = ∫⁻ q in T, (μ (Iic q.1)) ^ d ∂(μ.prod (μ.prod μ)) := by
    let idx : Fin 3 → ℕ := ![0, 1, 2 + d]
    have hidx : Function.Injective idx := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp [idx] at h ⊢ <;> omega
    have hdis : ∀ (k : Fin 3) (j : Fin d), idx k ≠ 2 + j.1 := by
      intro k j; fin_cases k <;> simp [idx] <;> omega
    have hE₂_eq : E₂ d = {ω | (Y' (idx 0) ω, Y' (idx 1) ω, Y' (idx 2) ω) ∈ T ∧
        ∀ j : Fin d, Y' (2 + j.1) ω ∈ Iic (Y' (idx 0) ω, Y' (idx 1) ω, Y' (idx 2) ω).1} := by
      ext ω; simp only [E₂, T, C₃, idx, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, mem_ofPred_eq, mem_inter_iff, mem_Iic]
      have hiff := lowerRecordTime_one_eq_and_upperRecordTime_one_eq_iff (fun m ↦ Y' m ω) 0 d
      simp only [Nat.add_zero, Nat.cast_one] at hiff
      refine ⟨fun ⟨hl, hu, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hlt1, hlt2⟩, hgap⟩ ↦ ?_⟩
      · obtain ⟨_, hyl, hle, hyu⟩ := hiff.mp ⟨hl, hu⟩
        rw [jointRecordVec2_def, lowerRecordVal_of_eq_coe hl, upperRecordVal_of_eq_coe hu] at hZS
        exact ⟨⟨hZS, hyl, hyu⟩, fun j ↦ hle (2 + j.1) (by omega) (by omega)⟩
      · obtain ⟨hl, hu⟩ := hiff.mpr ⟨fun r hr1 hr0 ↦ (by omega : False).elim, hlt1,
          fun r hr1 hr2 ↦ by
            have hr_eq : 2 + (r - 2) = r := by omega
            exact hr_eq ▸ hgap ⟨r - 2, by omega⟩,
          hlt2⟩
        refine ⟨hl, hu, ?_⟩
        rwa [jointRecordVec2_def, lowerRecordVal_of_eq_coe hl, upperRecordVal_of_eq_coe hu]
    rw [hE₂_eq]
    exact measure_threeMilestone_oneGap (B := fun q ↦ Iic q.1) hindep' hlaw' hidx hdis hTm
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hmeas_Ici : Measurable (fun q : ℝ × ℝ × ℝ ↦ μ (Ici q.1)) := by
    simp_rw [measure_Ici_of_nullSingleton μ]
    exact (measurable_const.sub ((monotone_cdf μ).measurable.comp measurable_fst)).ennreal_ofReal
  have hmeas_Iic : Measurable (fun q : ℝ × ℝ × ℝ ↦ μ (Iic q.1)) := by
    simp_rw [← ofReal_cdf μ]
    exact ((monotone_cdf μ).measurable.comp measurable_fst).ennreal_ofReal
  rw [measure_congr hae_part, measure_union hbranch_dis (MeasurableSet.iUnion hE₂m),
    measure_iUnion hE₁_dis hE₁m, measure_iUnion hE₂_dis hE₂m]
  simp_rw [hE₁_eval, hE₂_eval]
  rw [← lintegral_tsum (fun d ↦ (hmeas_Ici.pow_const d).aemeasurable.restrict),
    ← lintegral_tsum (fun d ↦ (hmeas_Iic.pow_const d).aemeasurable.restrict),
    ← lintegral_add_left' (Measurable.tsum fun d ↦ hmeas_Ici.pow_const d).aemeasurable]
  simp_rw [ENNReal.tsum_geometric]
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f t)
  obtain ⟨hw2, hwm2⟩ := prod_volume_withDensity hf.ennreal_ofReal hf.ennreal_ofReal
  obtain ⟨hw3, hwm3⟩ := prod_volume_withDensity hf.ennreal_ofReal hwm2
  have hμ3 : μ.prod (μ.prod μ) = (volume : Measure (ℝ × ℝ × ℝ)).withDensity
      (fun q ↦ w q.1 * (w q.2.1 * w q.2.2)) := by rw [hμ, hw2, hw3]
  have hker_m : Measurable (fun q : ℝ × ℝ × ℝ ↦ (1 - μ (Ici q.1))⁻¹ + (1 - μ (Iic q.1))⁻¹) :=
    ((measurable_const.sub hmeas_Ici).inv).add ((measurable_const.sub hmeas_Iic).inv)
  rw [hμ3, setLIntegral_withDensity_eq_lintegral_mul₀ hwm3 hker_m.aemeasurable hTm,
    ← lintegral_indicator hTm]
  have hT_eq : (T.indicator fun q : ℝ × ℝ × ℝ ↦
        (w q.1 * (w q.2.1 * w q.2.2)) * ((1 - μ (Ici q.1))⁻¹ + (1 - μ (Iic q.1))⁻¹)) =ᵐ[volume]
      S.indicator fun q : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2) := by
    filter_upwards [ae_prod_triple hnn,
      ae_prod_triple (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q ⟨h1, h2, h3⟩ ⟨hc1, _, _⟩
    by_cases hqS : q ∈ S
    · rw [indicator_of_mem hqS, continuousJointRecordPDF2_def]
      by_cases hqC : q ∈ C₃
      · have hqT : q ∈ T := ⟨hqS, hqC⟩
        rw [indicator_of_mem hqT]
        simp only [C₃, mem_ofPred_eq] at hqC
        simp only [hqC.1, hqC.2, and_self, ↓reduceIte]
        rcases hc1 with hfq1 | ⟨hpos, hlt1⟩
        · simp [w, hfq1]
        · have hw_eq : w q.1 * (w q.2.1 * w q.2.2) =
              ENNReal.ofReal (f q.1 * f q.2.1 * f q.2.2) := by
            dsimp only [w]
            rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h1, mul_assoc]
          have hsub1 : 1 - ENNReal.ofReal (1 - cdf μ q.1) = ENNReal.ofReal (cdf μ q.1) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hlt1.le),
              sub_sub_cancel]
          have hsub2 : 1 - ENNReal.ofReal (cdf μ q.1) = ENNReal.ofReal (1 - cdf μ q.1) := by
            rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hpos.le]
          rw [hw_eq, measure_Ici_of_nullSingleton μ, ← ofReal_cdf μ, hsub1, hsub2,
            ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt1),
            ← ENNReal.ofReal_add (inv_nonneg.mpr hpos.le) (inv_nonneg.mpr (sub_pos.mpr hlt1).le),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1 h2) h3)]
          congr 1; simp only [one_div]; ring
      · have hqT : q ∉ T := fun h ↦ hqC h.2
        simp only [C₃, mem_ofPred_eq] at hqC
        simp [hqT, hqC]
    · have hqT : q ∉ T := fun h ↦ hqS h.1
      simp [hqS, hqT]
  exact (lintegral_congr_ae hT_eq).trans (lintegral_indicator hS _)

/-- `HasPDF` with respect to Lebesgue measure `volume` for `jointRecordVec2 (Y · ω)` under an
i.i.d. sequence with common Lebesgue density `f`. -/
theorem hasPDF_jointRecordVec2_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦ jointRecordVec2 (fun m ↦ Y m ω)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousJointRecordPDF2 hf).ennreal_ofReal
    (hasLaw_jointRecordVec2_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of `jointRecordVec2 (Y · ω)` with
`ENNReal.ofReal (continuousJointRecordPDF2 f (cdf μ) · · ·)`. -/
theorem pdf_jointRecordVec2_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦ jointRecordVec2 (fun m ↦ Y m ω)) P volume =ᵐ[volume]
      fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousJointRecordPDF2 hf).ennreal_ofReal
    (hasLaw_jointRecordVec2_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Total-mass normalization `∫ q, continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2 = 1` for
every probability measure `μ` with nonnegative Lebesgue density `f`. -/
theorem integral_continuousJointRecordPDF2_eq_one
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    ∫ q : ℝ × ℝ × ℝ, continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2 = 1 :=
  integral_eq_one_of_hasLaw_withDensity (aemeasurable_continuousJointRecordPDF2 hf)
    (ae_nonneg_continuousJointRecordPDF2 hnn) <|
    hasLaw_jointRecordVec2_of_eq_withDensity hμ hf hnn
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ))
      (fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩)

end ContinuousJointLaw2

/-! ### 4. Proposition 2 (`n = 3` Simultaneous Continuous Joint Law) -/

section ContinuousJointLaw3

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

private def milestoneIdx3 (r : Fin 6) (t₁ t₂ t₃ t₄ : ℕ) : Fin 5 → ℕ :=
  match r with
  | ⟨0, _⟩ => ![0, t₃, t₄, t₁, t₂] | ⟨1, _⟩ => ![0, t₂, t₃, t₁, t₄]
  | ⟨2, _⟩ => ![0, t₂, t₄, t₁, t₃] | ⟨3, _⟩ => ![0, t₁, t₃, t₂, t₄]
  | ⟨4, _⟩ => ![0, t₁, t₄, t₂, t₃] | ⟨5, _⟩ => ![0, t₁, t₂, t₃, t₄]

private def contGapSet1 (r : Fin 6) (q : ℝ × ℝ × ℝ × ℝ × ℝ) : Set ℝ :=
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => Icc q.1 q.2.2.2.1
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => Icc q.2.1 q.1

private def contGapSet2 (r : Fin 6) (q : ℝ × ℝ × ℝ × ℝ × ℝ) : Set ℝ :=
  match r with
  | ⟨0, _⟩ => Ici q.1
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => Icc q.2.1 q.2.2.2.1
  | ⟨5, _⟩ => Iic q.1

private def contGapSet3 (r : Fin 6) (q : ℝ × ℝ × ℝ × ℝ × ℝ) : Set ℝ :=
  match r with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => Ici q.2.1
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => Iic q.2.2.2.1

private lemma measurableSet_contGapSets (r : Fin 6) :
    MeasurableSet {p : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ | p.2 ∈ contGapSet1 r p.1} ∧
    MeasurableSet {p : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ | p.2 ∈ contGapSet2 r p.1} ∧
    MeasurableSet {p : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ | p.2 ∈ contGapSet3 r p.1} := by
  have mx : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have my₁ : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have mz₁ : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2.2.1) :=
    measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have mv : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.2) := measurable_snd
  fin_cases r <;> dsimp only [contGapSet1, contGapSet2, contGapSet3] <;>
    simp only [mem_Icc, mem_Ici, mem_Iic, ofPred_and] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
    | exact (measurableSet_le mx mv).inter (measurableSet_le mv mz₁)
    | exact (measurableSet_le my₁ mv).inter (measurableSet_le mv mx)
    | exact (measurableSet_le my₁ mv).inter (measurableSet_le mv mz₁)
    | exact measurableSet_le mx mv
    | exact measurableSet_le my₁ mv
    | exact measurableSet_le mv mx
    | exact measurableSet_le mv mz₁

omit [IsProbabilityMeasure P] in
private lemma measure_fiveMilestone_threeGap
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P)
    (r : Fin 6) (idx : ℕ × ℕ × ℕ)
    {T : Set (ℝ × ℝ × ℝ × ℝ × ℝ)} (hT : MeasurableSet T) :
    let t₁ := 1; let t₂ := 2 + idx.1; let t₃ := t₂ + 1 + idx.2.1; let t₄ := t₃ + 1 + idx.2.2
    let mIdx := milestoneIdx3 r t₁ t₂ t₃ t₄
    let U : Ω → ℝ × ℝ × ℝ × ℝ × ℝ := fun ω ↦
      (Y (mIdx 0) ω, Y (mIdx 1) ω, Y (mIdx 2) ω, Y (mIdx 3) ω, Y (mIdx 4) ω)
    P {ω | U ω ∈ T ∧ (∀ j : Fin idx.1, Y (t₁ + 1 + j.1) ω ∈ contGapSet1 r (U ω)) ∧
        (∀ j : Fin idx.2.1, Y (t₂ + 1 + j.1) ω ∈ contGapSet2 r (U ω)) ∧
        (∀ j : Fin idx.2.2, Y (t₃ + 1 + j.1) ω ∈ contGapSet3 r (U ω))} =
      ∫⁻ q in T, (μ (contGapSet1 r q)) ^ idx.1 * (μ (contGapSet2 r q)) ^ idx.2.1 *
        (μ (contGapSet3 r q)) ^ idx.2.2 ∂(μ.prod (μ.prod (μ.prod (μ.prod μ)))) := by
  intro t₁ t₂ t₃ t₄ mIdx U
  let Gap := Fin idx.1 ⊕ Fin idx.2.1 ⊕ Fin idx.2.2
  let gIdx : Gap → ℕ
    | .inl j => t₁ + 1 + j.1
    | .inr (.inl j) => t₂ + 1 + j.1
    | .inr (.inr j) => t₃ + 1 + j.1
  have hmIdx : Function.Injective mIdx := by
    fin_cases r <;> intro i j h <;> fin_cases i <;> fin_cases j <;>
      simp [mIdx, milestoneIdx3, t₁, t₂, t₃, t₄] at h ⊢ <;> omega
  have hgIdx : Function.Injective gIdx := by
    rintro (i | i | i) (j | j | j) h <;> simp only [gIdx, t₁, t₂, t₃] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := i.2; omega
    · have := i.2; omega
    · have := j.2; omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
    · have := i.2; omega
    · have := j.2; omega
    · have := j.2; omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
  have hdis : ∀ (k : Fin 5) (u : Gap), mIdx k ≠ gIdx u := by
    intro k u
    rcases u with j | j | j <;> (have := j.2; fin_cases r <;> fin_cases k <;>
      simp [mIdx, milestoneIdx3, gIdx, t₁, t₂, t₃, t₄] <;> omega)
  let s : Fin 5 ⊕ Gap → ℕ := Sum.elim mIdx gIdx
  have hs : Function.Injective s := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hmIdx h)
    · exact (hdis a b h).elim
    · exact (hdis b a h.symm).elim
    · exact congrArg Sum.inr (hgIdx h)
  have hpi : HasLaw (fun ω u ↦ Y (s u) ω) (Measure.pi fun _ : Fin 5 ⊕ Gap ↦ μ) P :=
    (hindep.precomp hs).hasLaw_pi fun u ↦ hlaw (s u)
  let μ₅ := μ.prod (μ.prod (μ.prod (μ.prod μ)))
  let e : (Fin 5 ⊕ Gap → ℝ) ≃ᵐ (ℝ × ℝ × ℝ × ℝ × ℝ) × (Gap → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 5 ⊕ Gap ↦ ℝ)).trans
      (equivFin5.prodCongr (MeasurableEquiv.refl (Gap → ℝ)))
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 5 ⊕ Gap ↦ μ)
      (μ₅.prod (Measure.pi fun _ : Gap ↦ μ)) :=
    ((measurePreserving_equivFin5 μ).prod
      (MeasurePreserving.id (Measure.pi fun _ : Gap ↦ μ))).comp
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin 5 ⊕ Gap ↦ μ))
  have hUV := hasLaw_comp_measurePreserving hpi hmp
  let C : (ℝ × ℝ × ℝ × ℝ × ℝ) → Gap → Set ℝ := fun q u ↦
    match u with
    | .inl _ => contGapSet1 r q
    | .inr (.inl _) => contGapSet2 r q
    | .inr (.inr _) => contGapSet3 r q
  obtain ⟨hB₁, hB₂, hB₃⟩ := measurableSet_contGapSets r
  let A : Set ((ℝ × ℝ × ℝ × ℝ × ℝ) × (Gap → ℝ)) :=
    {p | p.1 ∈ T ∧ ∀ u : Gap, p.2 u ∈ C p.1 u}
  have hAm : MeasurableSet A := by
    have heq : A = (Prod.fst ⁻¹' T) ∩
        ⋂ u ∈ (Finset.univ : Finset Gap),
          {p : (ℝ × ℝ × ℝ × ℝ × ℝ) × (Gap → ℝ) | p.2 u ∈ C p.1 u} := by ext p; simp [A]
    rw [heq]
    refine (measurable_fst hT).inter (Finset.measurableSet_biInter _ fun u _ ↦ ?_)
    have hproj : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ × ℝ) × (Gap → ℝ) ↦ (p.1, p.2 u)) :=
      measurable_fst.prodMk ((measurable_pi_apply u).comp measurable_snd)
    rcases u with _ | _ | _
    exacts [hproj hB₁, hproj hB₂, hproj hB₃]
  have he1 (ω : Ω) : ((e ∘ fun ω' u ↦ Y (s u) ω') ω).1 = U ω := rfl
  have he2 (ω : Ω) (u : Gap) : ((e ∘ fun ω' u ↦ Y (s u) ω') ω).2 u = Y (gIdx u) ω := rfl
  have hpre : {ω | U ω ∈ T ∧ (∀ j : Fin idx.1, Y (t₁ + 1 + j.1) ω ∈ contGapSet1 r (U ω)) ∧
      (∀ j : Fin idx.2.1, Y (t₂ + 1 + j.1) ω ∈ contGapSet2 r (U ω)) ∧
      (∀ j : Fin idx.2.2, Y (t₃ + 1 + j.1) ω ∈ contGapSet3 r (U ω))} =
      {ω | (e ∘ fun ω' u ↦ Y (s u) ω') ω ∈ A} := by
    ext ω
    simp only [A, mem_ofPred_eq, he1, he2]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ u ↦ ?_,
      fun h ↦ ⟨fun j ↦ h (.inl j), fun j ↦ h (.inr (.inl j)), fun j ↦ h (.inr (.inr j))⟩⟩
    rcases u with j | j | j
    exacts [h1 j, h2 j, h3 j]
  rw [hpre, hasLaw_measure_preimage hUV hAm, Measure.prod_apply hAm]
  have hfib : (fun q ↦ (Measure.pi fun _ : Gap ↦ μ) (Prod.mk q ⁻¹' A)) =
      T.indicator fun q ↦ (μ (contGapSet1 r q)) ^ idx.1 * (μ (contGapSet2 r q)) ^ idx.2.1 *
        (μ (contGapSet3 r q)) ^ idx.2.2 := by
    ext q
    by_cases hq : q ∈ T
    · rw [indicator_of_mem hq]
      have hf : Prod.mk q ⁻¹' A = Set.univ.pi (C q) := by ext v; simp [A, hq]
      rw [hf, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [C, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
    · have hf : Prod.mk q ⁻¹' A = ∅ := by ext v; simp [A, hq]
      simp [hq, hf]
  rw [hfib, lintegral_indicator hT]

private lemma recordTimeAtOrder3_one_and_mem_iff
    {S : Set (ℝ × ℝ × ℝ × ℝ × ℝ)} (r : Fin 6) (Z : ℕ → ℝ) (idx : ℕ × ℕ × ℕ) :
    let t₁ := 1; let t₂ := 2 + idx.1; let t₃ := t₂ + 1 + idx.2.1; let t₄ := t₃ + 1 + idx.2.2
    let mIdx := milestoneIdx3 r t₁ t₂ t₃ t₄
    let U := (Z (mIdx 0), Z (mIdx 1), Z (mIdx 2), Z (mIdx 3), Z (mIdx 4))
    (recordTimeAtOrder3 r t₁ t₂ t₃ t₄ Z ∧ jointRecordVec3 Z ∈ S) ↔
      U ∈ S ∩ {q | q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2} ∧
        (∀ j : Fin idx.1, Z (t₁ + 1 + j.1) ∈ contGapSet1 r U) ∧
        (∀ j : Fin idx.2.1, Z (t₂ + 1 + j.1) ∈ contGapSet2 r U) ∧
        (∀ j : Fin idx.2.2, Z (t₃ + 1 + j.1) ∈ contGapSet3 r U) := by
  intro t₁ t₂ t₃ t₄ mIdx U
  have hvac : ∀ m, 1 ≤ m → m < 1 + 0 → Z m = Z 0 := fun _ h1 h2 ↦ (by omega : False).elim
  have hgap_iff (a d : ℕ) (B : Set ℝ) :
      (∀ m, a < m → m < a + 1 + d → Z m ∈ B) ↔ ∀ j : Fin d, Z (a + 1 + j.1) ∈ B :=
    ⟨fun h j ↦ h (a + 1 + j.1) (by omega) (by omega), fun h m hm1 hm2 ↦ by
      have hm_eq : a + 1 + (m - (a + 1)) = m := by omega
      exact hm_eq ▸ h ⟨m - (a + 1), by omega⟩⟩
  fin_cases r
  · have hiff := recordTimeAtOrder3_zero_iff Z 0 idx.1 idx.2.1 idx.2.2
    dsimp only at hiff
    refine ⟨fun ⟨hr, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hch⟩, g1, g2, g3⟩ ↦ ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hZS
      obtain ⟨hch, _, g1, g2, g3⟩ := hiff.mp hr
      exact ⟨⟨hZS, hch⟩, (hgap_iff t₁ idx.1 _).mp g1, (hgap_iff t₂ idx.2.1 _).mp g2,
        (hgap_iff t₃ idx.2.2 _).mp g3⟩
    · have hr := hiff.mpr ⟨hch, hvac, (hgap_iff t₁ idx.1 _).mpr g1,
        (hgap_iff t₂ idx.2.1 _).mpr g2, (hgap_iff t₃ idx.2.2 _).mpr g3⟩
      exact ⟨hr, (jointRecordVec3_of_recordTimeAtOrder3 hr).symm ▸ hUS⟩
  · have hiff := recordTimeAtOrder3_one_iff Z 0 idx.1 idx.2.1 idx.2.2
    dsimp only at hiff
    refine ⟨fun ⟨hr, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hch⟩, g1, g2, g3⟩ ↦ ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hZS
      obtain ⟨hch, _, g1, g2, g3⟩ := hiff.mp hr
      exact ⟨⟨hZS, hch⟩, (hgap_iff t₁ idx.1 _).mp g1, (hgap_iff t₂ idx.2.1 _).mp g2,
        (hgap_iff t₃ idx.2.2 _).mp g3⟩
    · have hr := hiff.mpr ⟨hch, hvac, (hgap_iff t₁ idx.1 _).mpr g1,
        (hgap_iff t₂ idx.2.1 _).mpr g2, (hgap_iff t₃ idx.2.2 _).mpr g3⟩
      exact ⟨hr, (jointRecordVec3_of_recordTimeAtOrder3 hr).symm ▸ hUS⟩
  · have hiff := recordTimeAtOrder3_two_iff Z 0 idx.1 idx.2.1 idx.2.2
    dsimp only at hiff
    refine ⟨fun ⟨hr, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hch⟩, g1, g2, g3⟩ ↦ ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hZS
      obtain ⟨hch, _, g1, g2, g3⟩ := hiff.mp hr
      exact ⟨⟨hZS, hch⟩, (hgap_iff t₁ idx.1 _).mp g1, (hgap_iff t₂ idx.2.1 _).mp g2,
        (hgap_iff t₃ idx.2.2 _).mp g3⟩
    · have hr := hiff.mpr ⟨hch, hvac, (hgap_iff t₁ idx.1 _).mpr g1,
        (hgap_iff t₂ idx.2.1 _).mpr g2, (hgap_iff t₃ idx.2.2 _).mpr g3⟩
      exact ⟨hr, (jointRecordVec3_of_recordTimeAtOrder3 hr).symm ▸ hUS⟩
  · have hiff := recordTimeAtOrder3_three_iff Z 0 idx.1 idx.2.1 idx.2.2
    dsimp only at hiff
    refine ⟨fun ⟨hr, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hch⟩, g1, g2, g3⟩ ↦ ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hZS
      obtain ⟨hch, _, g1, g2, g3⟩ := hiff.mp hr
      exact ⟨⟨hZS, hch⟩, (hgap_iff t₁ idx.1 _).mp g1, (hgap_iff t₂ idx.2.1 _).mp g2,
        (hgap_iff t₃ idx.2.2 _).mp g3⟩
    · have hr := hiff.mpr ⟨hch, hvac, (hgap_iff t₁ idx.1 _).mpr g1,
        (hgap_iff t₂ idx.2.1 _).mpr g2, (hgap_iff t₃ idx.2.2 _).mpr g3⟩
      exact ⟨hr, (jointRecordVec3_of_recordTimeAtOrder3 hr).symm ▸ hUS⟩
  · have hiff := recordTimeAtOrder3_four_iff Z 0 idx.1 idx.2.1 idx.2.2
    dsimp only at hiff
    refine ⟨fun ⟨hr, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hch⟩, g1, g2, g3⟩ ↦ ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hZS
      obtain ⟨hch, _, g1, g2, g3⟩ := hiff.mp hr
      exact ⟨⟨hZS, hch⟩, (hgap_iff t₁ idx.1 _).mp g1, (hgap_iff t₂ idx.2.1 _).mp g2,
        (hgap_iff t₃ idx.2.2 _).mp g3⟩
    · have hr := hiff.mpr ⟨hch, hvac, (hgap_iff t₁ idx.1 _).mpr g1,
        (hgap_iff t₂ idx.2.1 _).mpr g2, (hgap_iff t₃ idx.2.2 _).mpr g3⟩
      exact ⟨hr, (jointRecordVec3_of_recordTimeAtOrder3 hr).symm ▸ hUS⟩
  · have hiff := recordTimeAtOrder3_five_iff Z 0 idx.1 idx.2.1 idx.2.2
    dsimp only at hiff
    refine ⟨fun ⟨hr, hZS⟩ ↦ ?_, fun ⟨⟨hUS, hch⟩, g1, g2, g3⟩ ↦ ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hZS
      obtain ⟨hch, _, g1, g2, g3⟩ := hiff.mp hr
      exact ⟨⟨hZS, hch⟩, (hgap_iff t₁ idx.1 _).mp g1, (hgap_iff t₂ idx.2.1 _).mp g2,
        (hgap_iff t₃ idx.2.2 _).mp g3⟩
    · have hr := hiff.mpr ⟨hch, hvac, (hgap_iff t₁ idx.1 _).mpr g1,
        (hgap_iff t₂ idx.2.1 _).mpr g2, (hgap_iff t₃ idx.2.2 _).mpr g3⟩
      exact ⟨hr, (jointRecordVec3_of_recordTimeAtOrder3 hr).symm ▸ hUS⟩

private lemma tsum_three_geometric_ennreal (a b c : ℝ≥0∞) :
    (∑' idx : ℕ × ℕ × ℕ, a ^ idx.1 * b ^ idx.2.1 * c ^ idx.2.2) =
      (1 - a)⁻¹ * (1 - b)⁻¹ * (1 - c)⁻¹ := by
  rw [tsum_prod']
  simp_rw [tsum_prod', mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric]

private lemma measurable_measure_contGapSets [NullSingletonClass μ]
    (r : Fin 6) :
    let C₅ : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
      {q | q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2}
    Measurable (C₅.indicator fun q ↦ μ (contGapSet1 r q)) ∧
    Measurable (C₅.indicator fun q ↦ μ (contGapSet2 r q)) ∧
    Measurable (C₅.indicator fun q ↦ μ (contGapSet3 r q)) := by
  intro C₅
  have hC₅ : MeasurableSet C₅ := measurableSet_chain5
  obtain ⟨hFx, hFy, hFz⟩ := measurable_cdf_coords5 μ
  have hind_Icc_xz : C₅.indicator (fun q ↦ μ (Icc q.1 q.2.2.2.1)) =
      C₅.indicator (fun q ↦ ENNReal.ofReal (cdf μ q.2.2.2.1 - cdf μ q.1)) :=
    indicator_congr fun q hq ↦ measure_Icc_of_nullSingleton μ hq.2.2.1.le
  have hind_Icc_yx : C₅.indicator (fun q ↦ μ (Icc q.2.1 q.1)) =
      C₅.indicator (fun q ↦ ENNReal.ofReal (cdf μ q.1 - cdf μ q.2.1)) :=
    indicator_congr fun q hq ↦ measure_Icc_of_nullSingleton μ hq.2.1.le
  have hind_Icc_yz : C₅.indicator (fun q ↦ μ (Icc q.2.1 q.2.2.2.1)) =
      C₅.indicator (fun q ↦ ENNReal.ofReal (cdf μ q.2.2.2.1 - cdf μ q.2.1)) :=
    indicator_congr fun q hq ↦ measure_Icc_of_nullSingleton μ (hq.2.1.trans hq.2.2.1).le
  fin_cases r <;> dsimp only [contGapSet1, contGapSet2, contGapSet3] <;>
    simp only [hind_Icc_xz, hind_Icc_yx, hind_Icc_yz, measure_Ici_of_nullSingleton μ,
      ← ofReal_cdf μ] <;>
    exact ⟨Measurable.indicator (by fun_prop) hC₅,
      Measurable.indicator (by fun_prop) hC₅,
      Measurable.indicator (by fun_prop) hC₅⟩

private lemma inv_sub_gapSets_eq_ofReal_kernelTerm [NullSingletonClass μ]
    (r : Fin 6) {q : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hq : q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2)
    (hy₁_pos : 0 < cdf μ q.2.1) (hz₁_lt : cdf μ q.2.2.2.1 < 1) :
    (1 - μ (contGapSet1 r q))⁻¹ * (1 - μ (contGapSet2 r q))⁻¹ * (1 - μ (contGapSet3 r q))⁻¹ =
      ENNReal.ofReal (continuousRecordKernel3Term r (cdf μ) q.1 q.2.1 q.2.2.2.1) := by
  have hyx : cdf μ q.2.1 ≤ cdf μ q.1 := monotone_cdf μ hq.2.1.le
  have hxz : cdf μ q.1 ≤ cdf μ q.2.2.2.1 := monotone_cdf μ hq.2.2.1.le
  have hprod3 {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : 0 < 1 - a) (hb0 : 0 ≤ b) (hb1 : 0 < 1 - b)
      (hc0 : 0 ≤ c) (hc1 : 0 < 1 - c) :
      (1 - ENNReal.ofReal a)⁻¹ * (1 - ENNReal.ofReal b)⁻¹ * (1 - ENNReal.ofReal c)⁻¹ =
        ENNReal.ofReal (1 / ((1 - a) * (1 - b) * (1 - c))) := by
    have hinv {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 0 < 1 - p) :
        (1 - ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - p)⁻¹ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0, ← ENNReal.ofReal_inv_of_pos hp1]
    rw [hinv ha0 ha1, hinv hb0 hb1, hinv hc0 hc1,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ha1.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ha1.le) (inv_nonneg.mpr hb1.le))]
    congr 1; field_simp
  fin_cases r <;> rw [continuousRecordKernel3Term_def] <;>
    dsimp only [contGapSet1, contGapSet2, contGapSet3] <;>
    simp only [measure_Icc_of_nullSingleton μ hq.2.2.1.le,
      measure_Icc_of_nullSingleton μ hq.2.1.le,
      measure_Icc_of_nullSingleton μ (hq.2.1.trans hq.2.2.1).le,
      measure_Ici_of_nullSingleton μ, ← ofReal_cdf μ] <;>
    rw [hprod3 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)] <;>
    (congr 1; ring)

/-- **Proposition 2 (Simultaneous continuous joint law for `n = 3`)**:
for an i.i.d. sequence `Y : ℕ → Ω → ℝ` whose common law `μ` has nonnegative Lebesgue density `f`,
`jointRecordVec3 (Y · ω) = (Y 0 ω, Y_{(2)} ω, Y_{(3)} ω, Y^{(2)} ω, Y^{(3)} ω)` has joint
Lebesgue density `continuousJointRecordPDF3 f (cdf μ)`. -/
theorem hasLaw_jointRecordVec3_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦ jointRecordVec3 (fun m ↦ Y m ω))
      (volume.withDensity fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (continuousJointRecordPDF3 f (cdf μ)
          q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) P := by
  have : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  have hZ_ae : (fun ω ↦ jointRecordVec3 (fun m ↦ Y m ω)) =ᵐ[P]
      (fun ω ↦ jointRecordVec3 (fun m ↦ Y' m ω)) :=
    hae.mono fun ω hω ↦ congrArg jointRecordVec3 (funext hω)
  refine HasLaw.congr ?_ hZ_ae
  refine ⟨(measurable_jointRecordVec3 hY'm).aemeasurable, ?_⟩
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply (measurable_jointRecordVec3 hY'm) hS, withDensity_apply _ hS]
  let C₅ : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {q | q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2}
  have hC₅ : MeasurableSet C₅ := measurableSet_chain5
  let T : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := S ∩ C₅
  have hTm : MeasurableSet T := hS.inter hC₅
  let G : Fin 6 → ℕ × ℕ × ℕ → Set Ω := fun r idx ↦
    {ω | recordTimeAtOrder3 r 1 (2 + idx.1) (2 + idx.1 + 1 + idx.2.1)
      (2 + idx.1 + 1 + idx.2.1 + 1 + idx.2.2) (fun m ↦ Y' m ω) ∧
      jointRecordVec3 (fun m ↦ Y' m ω) ∈ S}
  have hGm (r : Fin 6) (idx : ℕ × ℕ × ℕ) : MeasurableSet (G r idx) := by
    have hrec : MeasurableSet {ω | recordTimeAtOrder3 r 1 (2 + idx.1) (2 + idx.1 + 1 + idx.2.1)
        (2 + idx.1 + 1 + idx.2.1 + 1 + idx.2.2) (fun m ↦ Y' m ω)} := by
      fin_cases r <;> simp_rw [recordTimeAtOrder3_def, ofPred_and] <;>
        refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)) <;>
        first
        | exact measurableSet_upperRecordTime_eq hY'm _ _
        | exact measurableSet_lowerRecordTime_eq hY'm _ _
    exact hrec.inter ((measurable_jointRecordVec3 hY'm) hS)
  have hG_dis (r : Fin 6) : Pairwise (Disjoint on G r) := fun _ _ hab ↦
    Set.disjoint_left.mpr fun _ ha hb ↦ hab <| by
      obtain ⟨_, e2, e3, e4⟩ := recordTimeAtOrder3_unique ha.1 hb.1
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  let H : Fin 6 → Set Ω := fun r ↦ ⋃ idx, G r idx
  have hHm (r : Fin 6) : MeasurableSet (H r) := MeasurableSet.iUnion (hGm r)
  have hH_sub (r : Fin 6) : H r ⊆ {ω | recordTimeOrder3 r (fun m ↦ Y' m ω)} := fun ω hω ↦ by
    obtain ⟨idx, hr, -⟩ := mem_iUnion.mp hω
    exact (recordTimeOrder3_iff_exists_gaps r (fun m ↦ Y' m ω)).mpr
      ⟨0, idx.1, idx.2.1, idx.2.2, hr⟩
  have hH_dis : Pairwise (Disjoint on H) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      recordTimeOrder3_pairwise_disjoint hne (fun m ↦ Y' m ω) ⟨hH_sub _ h1, hH_sub _ h2⟩
  have hae_part : ((fun ω ↦ jointRecordVec3 (fun m ↦ Y' m ω)) ⁻¹' S : Set Ω) =ᵐ[P]
      ⋃ r : Fin 6, H r := by
    filter_upwards [ae_pairwise_ne_of_iIndepFun_nullSingleton hindep' hlaw',
      ae_upper_and_lower_recordTime_lt_top_of_eq_withDensity hμ hindep' hlaw' 2] with ω hne hfin
    simp only [H, G, mem_preimage, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hZS ↦ ?_, fun ⟨_, _, _, hZS⟩ ↦ hZS⟩
    obtain ⟨r, hr⟩ := (upperRecordTime_two_and_lowerRecordTime_two_lt_top_iff _).mp hfin
    obtain ⟨i₁, i₂, i₃, i₄, hat⟩ := (recordTimeOrder3_iff_exists_gaps r _).mp hr
    have hi₁ : i₁ = 0 := by
      by_contra h0
      have h10 : Y' 1 ω = Y' 0 ω := by
        fin_cases r
        · exact ((recordTimeAtOrder3_zero_iff _ _ _ _ _).mp hat).2.1 1 le_rfl (by omega)
        · exact ((recordTimeAtOrder3_one_iff _ _ _ _ _).mp hat).2.1 1 le_rfl (by omega)
        · exact ((recordTimeAtOrder3_two_iff _ _ _ _ _).mp hat).2.1 1 le_rfl (by omega)
        · exact ((recordTimeAtOrder3_three_iff _ _ _ _ _).mp hat).2.1 1 le_rfl (by omega)
        · exact ((recordTimeAtOrder3_four_iff _ _ _ _ _).mp hat).2.1 1 le_rfl (by omega)
        · exact ((recordTimeAtOrder3_five_iff _ _ _ _ _).mp hat).2.1 1 le_rfl (by omega)
      exact hne 1 0 (by decide) h10
    subst hi₁
    exact ⟨r, (i₂, i₃, i₄), hat, hZS⟩
  let μ₅ := μ.prod (μ.prod (μ.prod (μ.prod μ)))
  have hH_eval (r : Fin 6) : P (H r) = ∫⁻ q in T,
      (1 - μ (contGapSet1 r q))⁻¹ * (1 - μ (contGapSet2 r q))⁻¹ *
        (1 - μ (contGapSet3 r q))⁻¹ ∂μ₅ := by
    rw [measure_iUnion (hG_dis r) (hGm r)]
    let g : ℕ × ℕ × ℕ → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun idx q ↦
      (C₅.indicator (fun q' ↦ μ (contGapSet1 r q')) q) ^ idx.1 *
        (C₅.indicator (fun q' ↦ μ (contGapSet2 r q')) q) ^ idx.2.1 *
        (C₅.indicator (fun q' ↦ μ (contGapSet3 r q')) q) ^ idx.2.2
    have hG_eval (idx : ℕ × ℕ × ℕ) : P (G r idx) = ∫⁻ q in T, g idx q ∂μ₅ := by
      let t₁ := 1; let t₂ := 2 + idx.1; let t₃ := t₂ + 1 + idx.2.1; let t₄ := t₃ + 1 + idx.2.2
      let mIdx := milestoneIdx3 r t₁ t₂ t₃ t₄
      let U : Ω → ℝ × ℝ × ℝ × ℝ × ℝ := fun ω ↦
        (Y' (mIdx 0) ω, Y' (mIdx 1) ω, Y' (mIdx 2) ω, Y' (mIdx 3) ω, Y' (mIdx 4) ω)
      have hG_eq : G r idx = {ω | U ω ∈ T ∧
          (∀ j : Fin idx.1, Y' (t₁ + 1 + j.1) ω ∈ contGapSet1 r (U ω)) ∧
          (∀ j : Fin idx.2.1, Y' (t₂ + 1 + j.1) ω ∈ contGapSet2 r (U ω)) ∧
          (∀ j : Fin idx.2.2, Y' (t₃ + 1 + j.1) ω ∈ contGapSet3 r (U ω))} :=
        Set.ext fun ω ↦ recordTimeAtOrder3_one_and_mem_iff (S := S) r (fun m ↦ Y' m ω) idx
      rw [hG_eq, measure_fiveMilestone_threeGap hindep' hlaw' r idx hTm]
      refine setLIntegral_congr_fun hTm fun q hq ↦ ?_
      simp [g, indicator_of_mem hq.2]
    simp_rw [hG_eval]
    obtain ⟨hm₁, hm₂, hm₃⟩ := measurable_measure_contGapSets (μ := μ) r
    have hgm (idx : ℕ × ℕ × ℕ) : Measurable (g idx) :=
      show Measurable (g idx) from
        ((hm₁.pow_const idx.1).mul (hm₂.pow_const idx.2.1)).mul (hm₃.pow_const idx.2.2)
    rw [← lintegral_tsum fun idx ↦ (hgm idx).aemeasurable.restrict]
    simp_rw [g, tsum_three_geometric_ennreal]
    refine setLIntegral_congr_fun hTm fun q hq ↦ ?_
    simp [indicator_of_mem hq.2]
  have hsum_m (r : Fin 6) : Measurable (T.indicator fun q ↦
      (1 - μ (contGapSet1 r q))⁻¹ * (1 - μ (contGapSet2 r q))⁻¹ *
        (1 - μ (contGapSet3 r q))⁻¹) := by
    obtain ⟨hm₁, hm₂, hm₃⟩ := measurable_measure_contGapSets (μ := μ) r
    have heq : (T.indicator fun q ↦
        (1 - μ (contGapSet1 r q))⁻¹ * (1 - μ (contGapSet2 r q))⁻¹ *
          (1 - μ (contGapSet3 r q))⁻¹) =
      T.indicator fun q ↦
        (1 - C₅.indicator (fun q' ↦ μ (contGapSet1 r q')) q)⁻¹ *
        (1 - C₅.indicator (fun q' ↦ μ (contGapSet2 r q')) q)⁻¹ *
        (1 - C₅.indicator (fun q' ↦ μ (contGapSet3 r q')) q)⁻¹ :=
      indicator_congr fun q hq ↦ by simp [indicator_of_mem hq.2]
    rw [heq]
    exact ((((measurable_const.sub hm₁).inv).mul ((measurable_const.sub hm₂).inv)).mul
      ((measurable_const.sub hm₃).inv)).indicator hTm
  rw [measure_congr hae_part, measure_iUnion hH_dis hHm]
  simp_rw [hH_eval, ← lintegral_indicator hTm]
  rw [← lintegral_tsum fun r ↦ (hsum_m r).aemeasurable]
  simp_rw [tsum_fintype]
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f t)
  obtain ⟨hw2, hwm2⟩ := prod_volume_withDensity hf.ennreal_ofReal hf.ennreal_ofReal
  obtain ⟨hw3, hwm3⟩ := prod_volume_withDensity hf.ennreal_ofReal hwm2
  obtain ⟨hw4, hwm4⟩ := prod_volume_withDensity hf.ennreal_ofReal hwm3
  obtain ⟨hw5, hwm5⟩ := prod_volume_withDensity hf.ennreal_ofReal hwm4
  have hμ5 : μ₅ = (volume : Measure (ℝ × ℝ × ℝ × ℝ × ℝ)).withDensity
      (fun q ↦ w q.1 * (w q.2.1 * (w q.2.2.1 * (w q.2.2.2.1 * w q.2.2.2.2)))) := by
    dsimp only [μ₅]; rw [hμ, hw2, hw3, hw4, hw5]
  rw [hμ5, lintegral_withDensity_eq_lintegral_mul₀ hwm5
    (Finset.measurable_sum _ fun r _ ↦ hsum_m r).aemeasurable]
  have hae_eq : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        (w q.1 * (w q.2.1 * (w q.2.2.1 * (w q.2.2.2.1 * w q.2.2.2.2)))) *
          ∑ r : Fin 6, T.indicator (fun q' ↦
            (1 - μ (contGapSet1 r q'))⁻¹ * (1 - μ (contGapSet2 r q'))⁻¹ *
              (1 - μ (contGapSet3 r q'))⁻¹) q) =ᵐ[volume]
      S.indicator fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (continuousJointRecordPDF3 f (cdf μ)
          q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
    filter_upwards [ae_prod_five hnn,
      ae_prod_five (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q
      ⟨h1, h2, h3, h4, h5⟩ ⟨_, hc2, _, hc4, _⟩
    by_cases hqS : q ∈ S
    · rw [indicator_of_mem hqS, continuousJointRecordPDF3_def]
      by_cases hqC : q ∈ C₅
      · have hqT : q ∈ T := ⟨hqS, hqC⟩
        simp only [indicator_of_mem hqT]
        have hch : q.2.2.1 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2 := hqC
        simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2, and_self, ↓reduceIte]
        rcases hc2 with hfq2 | ⟨hy₁_pos, -⟩
        · simp [w, hfq2]
        · rcases hc4 with hfq4 | ⟨-, hz₁_lt⟩
          · simp [w, hfq4]
          · have hw_eq : w q.1 * (w q.2.1 * (w q.2.2.1 * (w q.2.2.2.1 * w q.2.2.2.2))) =
                ENNReal.ofReal (f q.1 * f q.2.1 * f q.2.2.1 * f q.2.2.2.1 * f q.2.2.2.2) := by
              dsimp only [w]
              rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul h2,
                ← ENNReal.ofReal_mul h1]
              congr 1; ring
            have hsum_eq : (∑ r : Fin 6,
                (1 - μ (contGapSet1 r q))⁻¹ * (1 - μ (contGapSet2 r q))⁻¹ *
                  (1 - μ (contGapSet3 r q))⁻¹) =
                ENNReal.ofReal (continuousRecordKernel3 (cdf μ) q.1 q.2.1 q.2.2.2.1) := by
              simp_rw [fun r ↦ inv_sub_gapSets_eq_ofReal_kernelTerm r hch hy₁_pos hz₁_lt,
                continuousRecordKernel3_eq_sum]
              exact (ENNReal.ofReal_sum_of_nonneg fun r _ ↦
                (continuousRecordKernel3Term_pos r hy₁_pos (monotone_cdf μ hch.2.1.le)
                  (monotone_cdf μ hch.2.2.1.le) hz₁_lt).le).symm
            rw [hw_eq, hsum_eq, ← ENNReal.ofReal_mul
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5)]
      · have hqT : q ∉ T := fun h ↦ hqC h.2
        simp only [C₅, mem_ofPred_eq] at hqC
        simp [hqT, hqC]
    · have hqT : q ∉ T := fun h ↦ hqS h.1
      simp [hqS, hqT]
  rw [Pi.mul_def]
  exact (lintegral_congr_ae hae_eq).trans (lintegral_indicator hS _)

/-- `HasPDF` with respect to Lebesgue measure `volume` for `jointRecordVec3 (Y · ω)` under an
i.i.d. sequence with common Lebesgue density `f`. -/
theorem hasPDF_jointRecordVec3_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦ jointRecordVec3 (fun m ↦ Y m ω)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousJointRecordPDF3 hf).ennreal_ofReal
    (hasLaw_jointRecordVec3_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of `jointRecordVec3 (Y · ω)` with
`ENNReal.ofReal (continuousJointRecordPDF3 f (cdf μ) · · · · ·)`. -/
theorem pdf_jointRecordVec3_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦ jointRecordVec3 (fun m ↦ Y m ω)) P volume =ᵐ[volume]
      fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (continuousJointRecordPDF3 f (cdf μ)
          q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousJointRecordPDF3 hf).ennreal_ofReal
    (hasLaw_jointRecordVec3_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Total-mass normalization
`∫ q, continuousJointRecordPDF3 f (cdf μ) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 = 1` for every
probability measure `μ` with nonnegative Lebesgue density `f`. -/
theorem integral_continuousJointRecordPDF3_eq_one
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    ∫ q : ℝ × ℝ × ℝ × ℝ × ℝ,
      continuousJointRecordPDF3 f (cdf μ) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 = 1 :=
  integral_eq_one_of_hasLaw_withDensity (aemeasurable_continuousJointRecordPDF3 hf)
    (ae_nonneg_continuousJointRecordPDF3 hnn) <|
    hasLaw_jointRecordVec3_of_eq_withDensity hμ hf hnn
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ))
      (fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩)

end ContinuousJointLaw3

end Papers.arxiv_2109_04577
