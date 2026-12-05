module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrey Sanadhya, "A shrinking target theorem
   for ergodic transformations of the unit interval", arXiv:2105.00301,
   https://arxiv.org/abs/2105.00301, DOI: https://doi.org/10.3934/dcds.2022042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.ProductSpectrum
public import PaperLib.Dynamics.IntervalMap.GeneratingPartition
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Probability.Distributions.Uniform.AddCircle

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Foundations for `arXiv:2105.00301`

Core measure-theoretic and dynamical infrastructure on $[0, 1)$ (`Set.Ico (0 : ℝ) 1`) and
`UnitAddCircle` for Shrey Sanadhya, *"A shrinking target theorem for ergodic transformations of
the unit interval"* (`arXiv:2105.00301`):

1. Normalized Lebesgue measure `lebesgueIco` on `Set.Ico (0 : ℝ) 1`, circle rotation
   `rotAlpha α`, and the measure-preserving measurable equivalence `icoUnitCircleEquiv` with
   `UnitAddCircle`.
2. Measure preservation of the two-time shear `phiJK j k (x, α) = (x + j • α, x + k • α)` on
   `UnitAddCircle × UnitAddCircle` for `j < k`.
3. A pairwise-independent second Borel–Cantelli lemma (`measure_limsup_eq_one_of_pairwise_indep`).
4. Proposition 3.2 (`exists_shrinking_subseq`): construction of the thinned decreasing sequence
   `b'`.
5. Lemma 3.7 (`measure_inter_interval_gt_of_periodic`): periodic density lower bound on intervals
   of length in `(100 / k, 101 / k)`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2105_00301

/-! ### 1. Lebesgue measure on `[0, 1)`, rotations, and `UnitAddCircle` bridge -/

section UnitIntervalSetup

/-- Normalized Lebesgue probability measure on `Set.Ico (0 : ℝ) 1`. -/
noncomputable def lebesgueIco : Measure (Set.Ico (0 : ℝ) 1) :=
  Dynamics.restrictIcoMeasure (volume.restrict (Set.Ico (0 : ℝ) 1))

lemma lebesgueIco_def :
    lebesgueIco = Dynamics.restrictIcoMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := rfl

@[simp]
lemma lebesgueIco_apply {B : Set (Set.Ico (0 : ℝ) 1)} (hB : MeasurableSet B) :
    lebesgueIco B = volume (Subtype.val '' B) := by
  rw [lebesgueIco_def, Dynamics.restrictIcoMeasure_apply _ hB,
    Measure.restrict_apply' measurableSet_Ico,
    Set.inter_eq_left.mpr (Subtype.coe_image_subset (Set.Ico (0 : ℝ) 1) B)]

/-- Standard probability measure on `Set.Ico (0 : ℝ) 1`. -/
instance isProbabilityMeasure_lebesgueIco : IsProbabilityMeasure lebesgueIco := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply' measurableSet_Ico]⟩
  have hsupp : (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply' measurableSet_Ico, Set.compl_inter_self, measure_empty]
  exact Dynamics.isProbabilityMeasure_restrictIcoMeasure hsupp

/-- Singletons are null under `lebesgueIco`. -/
instance nullSingletonClass_lebesgueIco : NullSingletonClass lebesgueIco := by
  refine ⟨fun x ↦ ?_⟩
  rw [lebesgueIco_apply (MeasurableSet.singleton x), Set.image_singleton, Real.volume_singleton]

/-- Rotation `R_α(x) = x + α - ⌊x + α⌋ = Int.fract (x + α)` on `Set.Ico (0 : ℝ) 1`. -/
noncomputable def rotAlpha (α : ℝ) (x : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract (x.1 + α), Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma rotAlpha_def (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    rotAlpha α x = ⟨Int.fract (x.1 + α), Int.fract_nonneg _, Int.fract_lt_one _⟩ := rfl

@[simp]
lemma coe_rotAlpha (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    (rotAlpha α x : ℝ) = Int.fract (x.1 + α) := rfl

lemma rotAlpha_eq_sub_floor (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    (rotAlpha α x : ℝ) = x.1 + α - ↑⌊x.1 + α⌋ := rfl

lemma measurable_rotAlpha (α : ℝ) : Measurable (rotAlpha α) :=
  (measurable_fract.comp (measurable_subtype_coe.add_const α)).subtype_mk

lemma coe_iterate_rotAlpha (α : ℝ) (n : ℕ) (x : Set.Ico (0 : ℝ) 1) :
    ((rotAlpha α)^[n] x : ℝ) = Int.fract (x.1 + (n : ℝ) * α) := by
  induction n generalizing x with
  | zero =>
    simp [Int.fract_eq_self.mpr x.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_rotAlpha, ih, add_comm _ α, Int.fract_add_fract]
    push_cast
    ring_nf

/-- Measurable equivalence between `Set.Ico (0 : ℝ) 1` and `UnitAddCircle`. -/
noncomputable def icoUnitCircleEquiv : Set.Ico (0 : ℝ) 1 ≃ᵐ UnitAddCircle where
  toFun x := (x.1 : UnitAddCircle)
  invFun θ :=
    let := @Fact.mk (0 < (1 : ℝ)) zero_lt_one
    ⟨(AddCircle.equivIco (1 : ℝ) 0 θ : ℝ), by
      simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 θ).2⟩
  left_inv x := by
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    ext
    dsimp only
    have hx : x.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using x.2
    rw [AddCircle.equivIco_coe_eq hx]
  right_inv θ := by
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  measurable_toFun := AddCircle.measurable_mk'.comp measurable_subtype_coe
  measurable_invFun := by
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    exact (measurable_subtype_coe.comp
      (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).subtype_mk

lemma icoUnitCircleEquiv_apply (x : Set.Ico (0 : ℝ) 1) :
    icoUnitCircleEquiv x = (x.1 : UnitAddCircle) := rfl

lemma icoUnitCircleEquiv_symm_apply (θ : UnitAddCircle) :
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    ((icoUnitCircleEquiv.symm θ : Set.Ico (0 : ℝ) 1) : ℝ) =
      (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) := rfl

lemma icoUnitCircleEquiv_rotAlpha (α : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    icoUnitCircleEquiv (rotAlpha α x) = (α : UnitAddCircle) + icoUnitCircleEquiv x := by
  rw [icoUnitCircleEquiv_apply, icoUnitCircleEquiv_apply, coe_rotAlpha, Int.fract]
  have hz : (((⌊x.1 + α⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨⌊x.1 + α⌋, by simp⟩
  have hsub : ((x.1 + α - ((⌊x.1 + α⌋ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
      (x.1 : UnitAddCircle) + (α : UnitAddCircle) - (((⌊x.1 + α⌋ : ℤ) : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_add]
  rw [hsub, hz, sub_zero, add_comm (x.1 : UnitAddCircle)]

private lemma haarAddCircle_unit_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]

/-- The inverse equivalence `icoUnitCircleEquiv.symm` preserves Haar measure to `lebesgueIco`. -/
theorem measurePreserving_icoUnitCircleEquiv_symm :
    MeasurePreserving icoUnitCircleEquiv.symm AddCircle.haarAddCircle lebesgueIco := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨icoUnitCircleEquiv.symm.measurable, ?_⟩
  ext B hB
  rw [Measure.map_apply icoUnitCircleEquiv.symm.measurable hB, lebesgueIco_apply hB,
    haarAddCircle_unit_eq_volume]
  have hmap := AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  have hpre : ((fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) ⁻¹'
      (Subtype.val '' B)) = icoUnitCircleEquiv.symm ⁻¹' B := by
    ext θ
    simp only [mem_preimage]
    refine ⟨fun ⟨y, hy, hyEq⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
    have hy_eq : y = icoUnitCircleEquiv.symm θ := Subtype.ext (by
      rw [icoUnitCircleEquiv_symm_apply, hyEq])
    exact hy_eq ▸ hy
  have hm : Measurable (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hB_img : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hB
  have heq := congrArg (fun μ : Measure ℝ ↦ μ (Subtype.val '' B)) hmap
  rw [Measure.map_apply hm hB_img, hpre, zero_add,
    Measure.restrict_apply' measurableSet_Ico,
    Set.inter_eq_left.mpr (Subtype.coe_image_subset (Set.Ico (0 : ℝ) 1) B)] at heq
  exact heq

/-- The measurable equivalence `icoUnitCircleEquiv` preserves `lebesgueIco` to Haar measure. -/
theorem measurePreserving_icoUnitCircleEquiv :
    MeasurePreserving icoUnitCircleEquiv lebesgueIco AddCircle.haarAddCircle := by
  have hs := measurePreserving_icoUnitCircleEquiv_symm
  refine ⟨icoUnitCircleEquiv.measurable, ?_⟩
  rw [← hs.map_eq, Measure.map_map icoUnitCircleEquiv.measurable
    icoUnitCircleEquiv.symm.measurable]
  simp [Function.comp_def]

/-- Every interval rotation `rotAlpha α` preserves `lebesgueIco`. -/
theorem measurePreserving_rotAlpha (α : ℝ) :
    MeasurePreserving (rotAlpha α) lebesgueIco lebesgueIco := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (fun θ : UnitAddCircle ↦ (α : UnitAddCircle) + θ)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    rw [haarAddCircle_unit_eq_volume]
    exact measurePreserving_add_left volume (α : UnitAddCircle)
  have hconj : icoUnitCircleEquiv.symm ∘ (fun θ ↦ (α : UnitAddCircle) + θ) ∘
      icoUnitCircleEquiv = rotAlpha α := by
    ext x
    simp only [Function.comp_apply, ← icoUnitCircleEquiv_rotAlpha α x,
      MeasurableEquiv.symm_apply_apply]
  rw [← hconj]
  exact (measurePreserving_icoUnitCircleEquiv_symm.comp hmp).comp
    measurePreserving_icoUnitCircleEquiv

/-- An irrational real projects to an element of infinite additive order in `UnitAddCircle`. -/
theorem addOrderOf_coe_eq_zero_of_irrational {α : ℝ} (hα : Irrational α) :
    addOrderOf (α : UnitAddCircle) = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q hq
  rw [div_one] at hq
  exact hα ⟨q, hq⟩

/-- Any irrational rotation `rotAlpha α` is ergodic with respect to `lebesgueIco`. -/
theorem ergodic_rotAlpha_of_irrational {α : ℝ} (hα : Irrational α) :
    Ergodic (rotAlpha α) lebesgueIco := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have herg : Ergodic (fun θ : UnitAddCircle ↦ (α : UnitAddCircle) + θ)
      AddCircle.haarAddCircle :=
    AddCircle.ergodic_add_left_haarAddCircle.mpr (addOrderOf_coe_eq_zero_of_irrational hα)
  have hconj : icoUnitCircleEquiv ∘ rotAlpha α ∘ icoUnitCircleEquiv.symm =
      fun θ : UnitAddCircle ↦ (α : UnitAddCircle) + θ := by
    ext θ
    simp only [Function.comp_apply, icoUnitCircleEquiv_rotAlpha,
      MeasurableEquiv.apply_symm_apply]
  rw [← measurePreserving_icoUnitCircleEquiv.ergodic_conjugate_iff]
  rwa [hconj]

lemma ae_irrational_lebesgueIco : ∀ᵐ α ∂lebesgueIco, Irrational α.1 := by
  rw [ae_iff]
  have hcnt : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  have hnull : volume (Subtype.val '' {α : Set.Ico (0 : ℝ) 1 | ¬ Irrational α.1}) = 0 := by
    refine measure_mono_null (fun x ⟨α, hα, hx⟩ ↦ ?_) (hcnt.measure_zero volume)
    rw [← hx]
    simpa [Irrational] using hα
  have hm : MeasurableSet {α : Set.Ico (0 : ℝ) 1 | ¬ Irrational α.1} := by
    have hq : {α : Set.Ico (0 : ℝ) 1 | ¬ Irrational α.1} =
        Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
      ext α
      simp [Irrational]
    rw [hq]
    exact hcnt.measurableSet.preimage measurable_subtype_coe
  rw [lebesgueIco_apply hm]
  exact hnull

end UnitIntervalSetup

/-! ### 2. Two-time shear measure preservation on `UnitAddCircle × UnitAddCircle` -/

section ShearMap

/-- Two-time rotation map `(x, α) ↦ (x + j • α, x + k • α)` on `UnitAddCircle × UnitAddCircle`. -/
def phiJK (j k : ℕ) (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (p.1 + j • p.2, p.1 + k • p.2)

lemma phiJK_def (j k : ℕ) (p : UnitAddCircle × UnitAddCircle) :
    phiJK j k p = (p.1 + j • p.2, p.1 + k • p.2) := rfl

@[simp, grind =]
lemma phiJK_apply (j k : ℕ) (p : UnitAddCircle × UnitAddCircle) :
    phiJK j k p = (p.1 + j • p.2, p.1 + k • p.2) := rfl

lemma measurable_phiJK (j k : ℕ) : Measurable (phiJK j k) :=
  (measurable_fst.add ((continuous_nsmul j).measurable.comp measurable_snd)).prodMk
    (measurable_fst.add ((continuous_nsmul k).measurable.comp measurable_snd))

private lemma measurePreserving_shearLeft (j : ℕ) :
    MeasurePreserving (fun p : UnitAddCircle × UnitAddCircle ↦ (p.1 + j • p.2, p.2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hm : Measurable (fun p : UnitAddCircle × UnitAddCircle ↦ (p.1 + j • p.2, p.2)) :=
    (measurable_fst.add ((continuous_nsmul j).measurable.comp measurable_snd)).prodMk
      measurable_snd
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm), Measure.prod_apply_symm hs]
  refine lintegral_congr fun α ↦ ?_
  have hpre : (fun x : UnitAddCircle ↦ (x, α)) ⁻¹'
      ((fun p : UnitAddCircle × UnitAddCircle ↦ (p.1 + j • p.2, p.2)) ⁻¹' s) =
      (fun x : UnitAddCircle ↦ x + j • α) ⁻¹' ((fun x ↦ (x, α)) ⁻¹' s) := by
    ext x
    simp
  change AddCircle.haarAddCircle ((fun x ↦ (x, α)) ⁻¹'
    ((fun p : UnitAddCircle × UnitAddCircle ↦ (p.1 + j • p.2, p.2)) ⁻¹' s)) =
    AddCircle.haarAddCircle ((fun x ↦ (x, α)) ⁻¹' s)
  rw [hpre, haarAddCircle_unit_eq_volume,
    (measurePreserving_add_right volume (j • α)).measure_preimage
      (hs.preimage measurable_prodMk_right).nullMeasurableSet]

private lemma measurePreserving_shearRight (m : ℕ) (hm0 : m ≠ 0) :
    MeasurePreserving (fun p : UnitAddCircle × UnitAddCircle ↦ (p.1, p.1 + m • p.2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hm : Measurable (fun p : UnitAddCircle × UnitAddCircle ↦ (p.1, p.1 + m • p.2)) :=
    measurable_fst.prodMk
      (measurable_fst.add ((continuous_nsmul m).measurable.comp measurable_snd))
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm), Measure.prod_apply hs]
  refine lintegral_congr fun u ↦ ?_
  have hpre : Prod.mk u ⁻¹'
      ((fun p : UnitAddCircle × UnitAddCircle ↦ (p.1, p.1 + m • p.2)) ⁻¹' s) =
      (fun α : UnitAddCircle ↦ u + m • α) ⁻¹' (Prod.mk u ⁻¹' s) := by
    ext α
    simp
  rw [hpre, haarAddCircle_unit_eq_volume]
  have hmp_m : MeasurePreserving (fun α : UnitAddCircle ↦ (m : ℤ) • α) volume volume :=
    Measure.measurePreserving_zsmul volume (Int.ofNat_ne_zero.mpr hm0)
  have hmp_add : MeasurePreserving (fun α : UnitAddCircle ↦ u + α) volume volume :=
    measurePreserving_add_left volume u
  have hcomp : (fun α : UnitAddCircle ↦ u + m • α) =
      (fun α : UnitAddCircle ↦ u + α) ∘ (fun α : UnitAddCircle ↦ (m : ℤ) • α) := by
    ext α
    simp
  rw [hcomp]
  exact (hmp_add.comp hmp_m).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet

/-- For `j < k`, `(x, α) ↦ (x + j • α, x + k • α)` preserves `haarAddCircle × haarAddCircle`. -/
theorem measurePreserving_phiJK {j k : ℕ} (hjk : j < k) :
    MeasurePreserving (phiJK j k)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hcomp : phiJK j k =
      (fun p : UnitAddCircle × UnitAddCircle ↦ (p.1, p.1 + (k - j) • p.2)) ∘
        (fun p : UnitAddCircle × UnitAddCircle ↦ (p.1 + j • p.2, p.2)) := by
    ext p <;> simp only [phiJK, Function.comp_apply]
    rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hjk.le]
  rw [hcomp]
  exact (measurePreserving_shearRight (k - j) (by omega)).comp (measurePreserving_shearLeft j)

/-- For any `n : ℕ`, `(x, α) ↦ x + n • α` preserves `haarAddCircle.prod haarAddCircle`
pushed forward to `haarAddCircle`. -/
theorem measurePreserving_add_nsmul_prod (n : ℕ) :
    MeasurePreserving (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + n • p.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) AddCircle.haarAddCircle := by
  have hcomp : (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + n • p.2) =
      Prod.fst ∘ (fun p : UnitAddCircle × UnitAddCircle ↦ (p.1 + n • p.2, p.2)) := rfl
  rw [hcomp]
  exact (measurePreserving_fst (μ := AddCircle.haarAddCircle) (ν := AddCircle.haarAddCircle)).comp
    (measurePreserving_shearLeft n)

end ShearMap

/-! ### 3. Pairwise-independent second Borel–Cantelli lemma -/

section PairwiseBorelCantelli

private lemma integral_finset_sum_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet (E n)) (I : Finset ℕ) :
    ∫ ω, (∑ i ∈ I, (E i).indicator (1 : Ω → ℝ) ω) ∂μ = ∑ i ∈ I, μ.real (E i) := by
  rw [integral_finsetSum I (f := fun i ω ↦ (E i).indicator (1 : Ω → ℝ) ω)
    fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hEm i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_one (hEm i)]

private lemma integral_sq_finset_sum_indicator_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet (E n))
    (hInd : ∀ i j, i < j → μ (E i ∩ E j) = μ (E i) * μ (E j)) (I : Finset ℕ) :
    ∫ ω, (∑ i ∈ I, (E i).indicator (1 : Ω → ℝ) ω) ^ 2 ∂μ ≤
      (∑ i ∈ I, μ.real (E i)) + (∑ i ∈ I, μ.real (E i)) ^ 2 := by
  let f : ℕ → Ω → ℝ := fun i ω ↦ (E i).indicator (1 : Ω → ℝ) ω
  have hf_int : ∀ i j, Integrable (fun ω ↦ f i ω * f j ω) μ := fun i j ↦ by
    have heq : (fun ω ↦ f i ω * f j ω) = (E i ∩ E j).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [f, hi, hj]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator ((hEm i).inter (hEm j))
  have hsq : (fun ω ↦ (∑ i ∈ I, f i ω) ^ 2) =
      fun ω ↦ ∑ i ∈ I, ∑ j ∈ I, f i ω * f j ω := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  rw [hsq, integral_finsetSum I (fun i _ ↦ integrable_finsetSum I fun j _ ↦ hf_int i j)]
  have hsplit : ∀ i ∈ I, ∫ ω, (∑ j ∈ I, f i ω * f j ω) ∂μ =
      ∑ j ∈ I, μ.real (E i ∩ E j) := fun i _ ↦ by
    rw [integral_finsetSum I (fun j _ ↦ hf_int i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun ω ↦ f i ω * f j ω) = (E i ∩ E j).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [f, hi, hj]
    rw [heq, integral_indicator_one ((hEm i).inter (hEm j))]
  rw [Finset.sum_congr rfl hsplit]
  have hterm : ∀ i ∈ I, ∀ j ∈ I,
      μ.real (E i ∩ E j) ≤ (if i = j then μ.real (E i) else 0) + μ.real (E i) * μ.real (E j) := by
    intro i _ j _
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij.ne, ↓reduceIte, zero_add]
      rw [Measure.real, hInd i j hij, ENNReal.toReal_mul]
      rfl
    · simp only [↓reduceIte, inter_self]
      linarith [mul_nonneg (measureReal_nonneg (μ := μ) (s := E i))
        (measureReal_nonneg (μ := μ) (s := E i))]
    · simp only [hij.ne', ↓reduceIte, zero_add]
      rw [inter_comm, Measure.real, hInd j i hij, ENNReal.toReal_mul, mul_comm]
      rfl
  calc
    ∑ i ∈ I, ∑ j ∈ I, μ.real (E i ∩ E j)
      ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then μ.real (E i) else 0) + μ.real (E i) * μ.real (E j)) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = (∑ i ∈ I, μ.real (E i)) + (∑ i ∈ I, μ.real (E i)) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [sq, Finset.sum_mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [Finset.sum_ite_eq, hi]

/-- Pairwise-independent second Borel–Cantelli lemma: if `E : ℕ → Set Ω` are pairwise independent
measurable events in a probability space with divergent measure sum, then `limsup E` has
measure `1`. -/
theorem measure_limsup_eq_one_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet (E n))
    (hInd : ∀ i j, i < j → μ (E i ∩ E j) = μ (E i) * μ (E j))
    (hDiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    μ (⋂ N : ℕ, ⋃ i ≥ N, E i) = 1 := by
  have hTail : ∀ N : ℕ, μ (⋃ i ≥ N, E i) = 1 := by
    intro N
    let U : Set Ω := ⋃ i ≥ N, E i
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hEm i
    have hle1 : μ.real U ≤ 1 := by simp
    have hge1 : 1 ≤ μ.real U := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hnot : ¬ Summable (fun k : ℕ ↦ μ.real (E (k + N))) := by
        intro hs
        exact hDiv ((summable_nat_add_iff N).mp hs)
      have hunb : ∃ M : ℕ, 1 / ε < ∑ k ∈ Finset.range M, μ.real (E (k + N)) := by
        by_contra hbd
        push Not at hbd
        exact hnot (summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) hbd)
      obtain ⟨M, hM⟩ := hunb
      let I : Finset ℕ := Finset.Ico N (N + M)
      let A : Set Ω := ⋃ i ∈ I, E i
      have hA_meas : MeasurableSet A := Finset.measurableSet_biUnion I fun i _ ↦ hEm i
      have hA_sub : A ⊆ U := by
        intro ω hω
        simp only [A, mem_iUnion] at hω
        rcases hω with ⟨i, hi, hωi⟩
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨(Finset.mem_Ico.mp hi).1, hωi⟩⟩
      let S : Ω → ℝ := fun ω ↦ ∑ i ∈ I, (E i).indicator (1 : Ω → ℝ) ω
      let χ : Ω → ℝ := A.indicator (1 : Ω → ℝ)
      have hS_int : Integrable S μ :=
        integrable_finsetSum I fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hEm i)
      have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) μ := by
        have hbd : ∀ ω, ‖S ω ^ 2‖ ≤ (I.card : ℝ) ^ 2 := fun ω ↦ by
          have hS0 : 0 ≤ S ω :=
            Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
          have hS1 : S ω ≤ I.card := by
            calc S ω ≤ ∑ _i ∈ I, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                  by_cases h : ω ∈ E i <;> simp [h]
              _ = I.card := by simp
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith) hS1
        refine Integrable.of_bound ?_ ((I.card : ℝ) ^ 2) (Eventually.of_forall hbd)
        exact (Finset.measurable_sum I fun i _ ↦
          measurable_const.indicator (hEm i)).pow_const 2 |>.aestronglyMeasurable
      have hχ_int : Integrable χ μ := (integrable_const (1 : ℝ)).indicator hA_meas
      have hχ_sq : ∀ ω, χ ω ^ 2 = χ ω := fun ω ↦ by
        by_cases h : ω ∈ A <;> simp [χ, h]
      have hχS : ∀ ω, χ ω * S ω = S ω := fun ω ↦ by
        by_cases h : ω ∈ A
        · simp [χ, h]
        · have h0 : S ω = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hni : ω ∉ E i := fun hmem ↦ h (mem_biUnion hi hmem)
            simp [hni]
          simp [χ, h, h0]
      let s₁ : ℝ := ∫ ω, S ω ∂μ
      let s₂ : ℝ := ∫ ω, S ω ^ 2 ∂μ
      have hs₁_eq : s₁ = ∑ i ∈ I, μ.real (E i) := integral_finset_sum_indicator hEm I
      have hs₁_gt : 1 / ε < s₁ := by
        rw [hs₁_eq]
        have hshift : ∑ k ∈ Finset.range M, μ.real (E (k + N)) = ∑ i ∈ I, μ.real (E i) := by
          refine Finset.sum_bij (fun k _ ↦ k + N) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
          · intro a _ b _ hab; omega
          · intro i hi
            rw [Finset.mem_Ico] at hi
            exact ⟨i - N, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _; rfl
        rwa [← hshift]
      have hs₁_pos : 0 < s₁ := lt_trans (one_div_pos.mpr hε) hs₁_gt
      have hs₂_le : s₂ ≤ s₁ + s₁ ^ 2 := by
        rw [hs₁_eq]
        exact integral_sq_finset_sum_indicator_le hEm hInd I
      have hcs : s₁ ^ 2 ≤ μ.real A * s₂ := by
        have hnonneg : 0 ≤ ∫ ω, (s₂ * χ ω - s₁ * S ω) ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : (fun ω ↦ (s₂ * χ ω - s₁ * S ω) ^ 2) =
            fun ω ↦ s₂ ^ 2 * χ ω - 2 * s₂ * s₁ * S ω + s₁ ^ 2 * S ω ^ 2 := by
          ext ω
          calc (s₂ * χ ω - s₁ * S ω) ^ 2
              = s₂ ^ 2 * (χ ω ^ 2) - 2 * s₂ * s₁ * (χ ω * S ω) + s₁ ^ 2 * S ω ^ 2 := by ring
            _ = s₂ ^ 2 * χ ω - 2 * s₂ * s₁ * S ω + s₁ ^ 2 * S ω ^ 2 := by
              rw [hχ_sq ω, hχS ω]
        have hint1 : Integrable (fun ω ↦ s₂ ^ 2 * χ ω) μ := hχ_int.const_mul _
        have hint2 : Integrable (fun ω ↦ 2 * s₂ * s₁ * S ω) μ := hS_int.const_mul _
        have hint3 : Integrable (fun ω ↦ s₁ ^ 2 * S ω ^ 2) μ := hS_sq_int.const_mul _
        have hlin : ∫ ω, (s₂ ^ 2 * χ ω - 2 * s₂ * s₁ * S ω + s₁ ^ 2 * S ω ^ 2) ∂μ =
            s₂ ^ 2 * (∫ ω, χ ω ∂μ) - 2 * s₂ * s₁ * (∫ ω, S ω ∂μ) +
              s₁ ^ 2 * (∫ ω, S ω ^ 2 ∂μ) := by
          rw [integral_add (f := fun ω ↦ s₂ ^ 2 * χ ω - 2 * s₂ * s₁ * S ω)
              (g := fun ω ↦ s₁ ^ 2 * S ω ^ 2) (hint1.sub hint2) hint3,
            integral_sub (f := fun ω ↦ s₂ ^ 2 * χ ω) (g := fun ω ↦ 2 * s₂ * s₁ * S ω) hint1 hint2,
            integral_const_mul, integral_const_mul, integral_const_mul]
        rw [hexp, hlin] at hnonneg
        have hχ_val : ∫ ω, χ ω ∂μ = μ.real A := integral_indicator_one hA_meas
        rw [hχ_val] at hnonneg
        change 0 ≤ s₂ ^ 2 * μ.real A - 2 * s₂ * s₁ * s₁ + s₁ ^ 2 * s₂ at hnonneg
        have hs₂_pos : 0 < s₂ := by
          by_contra hle
          have h0 : s₂ = 0 := le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ sq_nonneg _)
          have hae : (fun ω ↦ S ω ^ 2) =ᵐ[μ] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hS_sq_int).mp h0
          have hae0 : S =ᵐ[μ] 0 := hae.mono fun ω hω ↦ sq_eq_zero_iff.mp hω
          have hs₁_0 : s₁ = 0 := by
            change ∫ ω, S ω ∂μ = 0
            simp [integral_congr_ae hae0]
          linarith
        nlinarith
      have hA_ge : s₁ / (1 + s₁) ≤ μ.real A := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : s₁ ^ 2 ≤ μ.real A * (s₁ + s₁ ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hs₂_le measureReal_nonneg)
        have h2 : s₁ * (s₁ - μ.real A * (1 + s₁)) ≤ 0 := by linarith
        rcases mul_nonpos_iff.mp h2 with ⟨_, hle⟩ | ⟨hle, _⟩
        · linarith
        · linarith
      have hε_bound : 1 ≤ s₁ / (1 + s₁) + ε := by
        rw [← sub_le_iff_le_add', one_sub_div (by positivity : (1 + s₁) ≠ 0), add_sub_cancel_right,
          div_le_iff₀ (by positivity)]
        have h1 : 1 < ε * s₁ := by
          rw [mul_comm]
          exact (div_lt_iff₀ hε).mp hs₁_gt
        nlinarith [mul_pos hε hs₁_pos]
      exact hε_bound.trans (add_le_add_left (hA_ge.trans (measureReal_mono hA_sub)) ε)
    have hU_eq1 : μ.real U = 1 := le_antisymm hle1 hge1
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at hU_eq1
    exact hU_eq1
  refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
  have hcompl : (⋂ N : ℕ, ⋃ i ≥ N, E i)ᶜ = ⋃ N : ℕ, (⋃ i ≥ N, E i)ᶜ := by simp
  have hnull : μ (⋂ N : ℕ, ⋃ i ≥ N, E i)ᶜ = 0 := by
    rw [hcompl]
    refine measure_iUnion_null fun N ↦ ?_
    have hUm : MeasurableSet (⋃ i ≥ N, E i) :=
      MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hEm i
    rw [measure_compl hUm (measure_ne_top μ _), hTail N, measure_univ, tsub_self]
  have hIm : MeasurableSet (⋂ N : ℕ, ⋃ i ≥ N, E i) :=
    MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hEm i
  have hadd := measure_add_measure_compl hIm (μ := μ)
  rw [hnull, add_zero, measure_univ] at hadd
  exact hadd.symm.le

lemma iInter_iUnion_ge_succ_eq {Ω : Type*} (E : ℕ → Set Ω) :
    (⋂ n : ℕ, ⋃ i ≥ n + 1, E i) = ⋂ n : ℕ, ⋃ i ≥ n, E i := by
  ext x
  simp only [mem_iInter, mem_iUnion]
  refine ⟨fun h n ↦ ?_, fun h n ↦ h (n + 1)⟩
  rcases h n with ⟨i, hi, hxi⟩
  exact ⟨i, Nat.le_of_succ_le hi, hxi⟩

end PairwiseBorelCantelli

/-! ### 4. Proposition 3.2: Shrinking subsequence `b'` -/

section ShrinkingSubsequence

private lemma exists_partial_sum_ge {b : ℕ → ℝ} (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) (a : ℕ) (ha : 1 ≤ a) (M : ℝ) :
    ∃ m : ℕ, a < m ∧ M ≤ ∑ i ∈ Finset.Ico a m, b i := by
  by_contra hnot
  push Not at hnot
  have hnot_shift : ¬ Summable (fun k ↦ b (k + a)) := fun hs ↦
    hb_div ((summable_nat_add_iff a).mp hs)
  refine hnot_shift (summable_of_sum_range_le (c := max M 0)
    (fun k ↦ (hb_pos (k + a) (by omega)).le) ?_)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hshift : ∑ k ∈ Finset.range n, b (k + a) = ∑ i ∈ Finset.Ico a (a + n), b i := by
      refine Finset.sum_bij (fun k _ ↦ k + a) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · intro x _ y _ hxy; omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        exact ⟨i - a, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hshift]
    exact (hnot (a + n) (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hn))).le.trans
      (le_max_left M 0)

private noncomputable def blockEndpointAux (b : ℕ → ℝ) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) : ℕ → { a : ℕ // 1 ≤ a }
  | 0 => ⟨1, le_rfl⟩
  | k + 1 =>
    let prev := blockEndpointAux b hb_pos hb_div k
    let h := exists_partial_sum_ge hb_pos hb_div prev.1 prev.2 ((k : ℝ) + 2)
    ⟨h.choose, le_trans prev.2 (Nat.le_of_lt h.choose_spec.1)⟩

private noncomputable def blockEndpoint (b : ℕ → ℝ) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) (k : ℕ) : ℕ :=
  (blockEndpointAux b hb_pos hb_div k).1

private lemma blockEndpoint_zero (b : ℕ → ℝ) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) : blockEndpoint b hb_pos hb_div 0 = 1 := rfl

private lemma blockEndpoint_ge_one (b : ℕ → ℝ) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) (k : ℕ) : 1 ≤ blockEndpoint b hb_pos hb_div k :=
  (blockEndpointAux b hb_pos hb_div k).2

private lemma blockEndpoint_strictMono (b : ℕ → ℝ) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) : StrictMono (blockEndpoint b hb_pos hb_div) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  exact (exists_partial_sum_ge hb_pos hb_div (blockEndpoint b hb_pos hb_div k)
    (blockEndpoint_ge_one b hb_pos hb_div k) ((k : ℝ) + 2)).choose_spec.1

private lemma blockEndpoint_sum_ge (b : ℕ → ℝ) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_div : ¬ Summable b) (k : ℕ) :
    (k : ℝ) + 2 ≤ ∑ i ∈ Finset.Ico (blockEndpoint b hb_pos hb_div k)
      (blockEndpoint b hb_pos hb_div (k + 1)), b i :=
  (exists_partial_sum_ge hb_pos hb_div (blockEndpoint b hb_pos hb_div k)
    (blockEndpoint_ge_one b hb_pos hb_div k) ((k : ℝ) + 2)).choose_spec.2

private lemma tendsto_mul_zero_of_antitoneOn_summable {f : ℕ → ℝ} (hf_pos : ∀ n ≥ 1, 0 ≤ f n)
    (hf_anti : AntitoneOn f (Set.Ici 1)) (hf_sum : Summable f) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * f n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcauchy : ∃ M ≥ 1, ∀ m ≥ M, ∀ k ≥ m, ∑ i ∈ Finset.Ico m k, f i < ε / 4 := by
    have hc := hf_sum.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨M, hM⟩ := hc (ε / 4) (by positivity)
    refine ⟨max M 1, le_max_right _ _, fun m hm k hk ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
    have hmM : M ≤ m := le_trans (le_max_left M 1) hm
    have hd := hM k (hmM.trans hk) m hmM
    rw [Real.dist_eq] at hd
    have hsplit : ∑ i ∈ Finset.range k, f i - ∑ i ∈ Finset.range m, f i =
        ∑ i ∈ Finset.Ico m k, f i := by
      rw [← Finset.sum_range_add_sum_Ico f hk, add_sub_cancel_left]
    rw [hsplit, abs_of_nonneg (Finset.sum_nonneg fun i hi ↦
      hf_pos i (hm1.trans (Finset.mem_Ico.mp hi).1))] at hd
    exact hd
  obtain ⟨M, hM1, hM⟩ := hcauchy
  refine ⟨2 * M, fun n hn ↦ ?_⟩
  let m : ℕ := n / 2
  have hm_ge_M : M ≤ m := by omega
  have hmn : m ≤ n := Nat.div_le_self n 2
  have h1m : 1 ≤ m := hM1.trans hm_ge_M
  have hsum_ge : ((n - m : ℕ) : ℝ) * f n ≤ ∑ i ∈ Finset.Ico m n, f i := by
    have hle : ∀ i ∈ Finset.Ico m n, f n ≤ f i := fun i hi ↦ by
      have him : m ≤ i := (Finset.mem_Ico.mp hi).1
      have hin : i ≤ n := (Finset.mem_Ico.mp hi).2.le
      exact hf_anti (h1m.trans him) (h1m.trans hmn) hin
    calc ((n - m : ℕ) : ℝ) * f n
        = ((Finset.Ico m n).card : ℝ) * f n := by rw [Nat.card_Ico]
      _ = ∑ _i ∈ Finset.Ico m n, f n := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Ico m n, f i := Finset.sum_le_sum hle
  have hsum_lt := hM m hm_ge_M n hmn
  have hn_le : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - m) := by omega
    exact_mod_cast this
  have hfn_nonneg : 0 ≤ f n := hf_pos n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hfn_nonneg)]
  calc (n : ℝ) * f n
      ≤ 2 * (((n - m : ℕ) : ℝ) * f n) := by nlinarith
    _ ≤ 2 * ∑ i ∈ Finset.Ico m n, f i := by linarith
    _ < 2 * (ε / 4) := by linarith
    _ < ε := by linarith

private noncomputable def blockIdx (ep : ℕ → ℕ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ep k ≤ n}

private lemma blockIdx_spec {ep : ℕ → ℕ} (hep0 : ep 0 = 1) (hep : StrictMono ep) {n : ℕ}
    (hn : 1 ≤ n) : ep (blockIdx ep n) ≤ n ∧ n < ep (blockIdx ep n + 1) := by
  have hne : {k : ℕ | ep k ≤ n}.Nonempty := ⟨0, by simpa [hep0] using hn⟩
  have hbd : BddAbove {k : ℕ | ep k ≤ n} := ⟨n, fun k hk ↦ (hep.id_le k).trans hk⟩
  have hmem : blockIdx ep n ∈ {k : ℕ | ep k ≤ n} := Nat.sSup_mem hne hbd
  refine ⟨hmem, ?_⟩
  by_contra hle
  push Not at hle
  exact Nat.not_lt_of_ge (le_csSup hbd hle) (Nat.lt_succ_self _)

private lemma blockIdx_mono {ep : ℕ → ℕ} (hep : StrictMono ep) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hep0 : ep 0 = 1) : blockIdx ep m ≤ blockIdx ep n := by
  have hne : {k : ℕ | ep k ≤ m}.Nonempty := ⟨0, by simpa [hep0] using hm⟩
  have hbd : BddAbove {k : ℕ | ep k ≤ n} := ⟨n, fun k hk ↦ (hep.id_le k).trans hk⟩
  exact csSup_le_csSup hbd hne fun k hk ↦ le_trans hk hmn

private lemma blockIdx_ge_of_ge {ep : ℕ → ℕ} (hep : StrictMono ep) {k n : ℕ} (hk : ep k ≤ n) :
    k ≤ blockIdx ep n := by
  have hbd : BddAbove {j : ℕ | ep j ≤ n} := ⟨n, fun j hj ↦ (hep.id_le j).trans hj⟩
  exact le_csSup hbd hk

/-- Given an antitone sequence of positive real numbers `b` on `{n | 1 ≤ n}` with divergent sum,
there exists an antitone sequence `b'` of positive real numbers on `{n | 1 ≤ n}` with divergent sum
such that `b' n / b n → 0`, `b' n < 1 / (16 * n)`, and `b' n < b n` for all `n ≥ 1`. -/
theorem exists_shrinking_subseq {b : ℕ → ℝ} (hb_anti : AntitoneOn b (Set.Ici 1))
    (hb_pos : ∀ n ≥ 1, 0 < b n) (hb_div : ¬ Summable b) :
    ∃ b' : ℕ → ℝ, AntitoneOn b' (Set.Ici 1) ∧ (∀ n ≥ 1, 0 < b' n) ∧ ¬ Summable b' ∧
      Tendsto (fun n ↦ b' n / b n) atTop (𝓝 0) ∧
      (∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ))) ∧ (∀ n ≥ 1, b' n < b n) := by
  let ep := blockEndpoint b hb_pos hb_div
  have hep0 : ep 0 = 1 := blockEndpoint_zero b hb_pos hb_div
  have hep_mono : StrictMono ep := blockEndpoint_strictMono b hb_pos hb_div
  let c : ℕ → ℝ := fun n ↦ b n / ((blockIdx ep n : ℝ) + 2)
  let b' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else min (1 / (17 * (n : ℝ))) (c n)
  have hc_pos : ∀ n ≥ 1, 0 < c n := fun n hn ↦
    div_pos (hb_pos n hn) (by positivity)
  have hc_anti : AntitoneOn c (Set.Ici 1) := by
    intro m hm n hn hmn
    change 1 ≤ m at hm
    change 1 ≤ n at hn
    refine div_le_div₀ (hb_pos m hm).le (hb_anti hm hn hmn) (by positivity) ?_
    have hk := blockIdx_mono hep_mono hm hmn hep0
    have hkR : (blockIdx ep m : ℝ) ≤ (blockIdx ep n : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hc_div : ¬ Summable c := by
    intro hc_sum
    have hbd : ∀ k : ℕ, 1 ≤ ∑ i ∈ Finset.Ico (ep k) (ep (k + 1)), c i := fun k ↦ by
      have hidx : ∀ i ∈ Finset.Ico (ep k) (ep (k + 1)), blockIdx ep i = k := fun i hi ↦ by
        have hi1 : ep k ≤ i := (Finset.mem_Ico.mp hi).1
        have hi2 : i < ep (k + 1) := (Finset.mem_Ico.mp hi).2
        have h1 : k ≤ blockIdx ep i := blockIdx_ge_of_ge hep_mono hi1
        have hi_ge1 : 1 ≤ i := le_trans (blockEndpoint_ge_one b hb_pos hb_div k) hi1
        have hspec := blockIdx_spec hep0 hep_mono hi_ge1
        by_contra hne
        have hlt : k + 1 ≤ blockIdx ep i := by omega
        exact absurd ((hep_mono.monotone hlt).trans hspec.1) (not_le_of_gt hi2)
      have hsum_eq : ∑ i ∈ Finset.Ico (ep k) (ep (k + 1)), c i =
          (∑ i ∈ Finset.Ico (ep k) (ep (k + 1)), b i) / ((k : ℝ) + 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [c, hidx i hi]
      rw [hsum_eq, le_div_iff₀ (by positivity), one_mul]
      exact blockEndpoint_sum_ge b hb_pos hb_div k
    have htail := hc_sum.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at htail
    obtain ⟨M, hM⟩ := htail (1 / 2) (by norm_num)
    have hkM : M ≤ ep M := hep_mono.id_le M
    have hd := hM (ep (M + 1)) (le_trans hkM (hep_mono (Nat.lt_succ_self M)).le) (ep M) hkM
    rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico c (hep_mono (Nat.lt_succ_self M)).le,
      add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun i hi ↦ (hc_pos i
        (le_trans (blockEndpoint_ge_one b hb_pos hb_div M) (Finset.mem_Ico.mp hi).1)).le)] at hd
    linarith [hbd M]
  have hb'_anti : AntitoneOn b' (Set.Ici 1) := by
    intro m hm n hn hmn
    change 1 ≤ m at hm
    change 1 ≤ n at hn
    simp only [b', show m ≠ 0 by omega, show n ≠ 0 by omega, ↓reduceIte]
    refine min_le_min ?_ (hc_anti hm hn hmn)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hb'_pos : ∀ n ≥ 1, 0 < b' n := fun n hn ↦ by
    simp only [b', show n ≠ 0 by omega, ↓reduceIte]
    exact lt_min (by positivity) (hc_pos n hn)
  have hb'_lt_16 : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)) := fun n hn ↦ by
    simp only [b', show n ≠ 0 by omega, ↓reduceIte]
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hb'_lt_b : ∀ n ≥ 1, b' n < b n := fun n hn ↦ by
    simp only [b', show n ≠ 0 by omega, ↓reduceIte]
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    change b n / ((blockIdx ep n : ℝ) + 2) < b n
    rw [div_lt_iff₀ (by positivity)]
    have hbn := hb_pos n hn
    have hk0 : (0 : ℝ) ≤ (blockIdx ep n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hb'_ratio : Tendsto (fun n ↦ b' n / b n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((blockIdx ep n : ℝ) + 2)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      refine ⟨ep k, fun n hn ↦ ?_⟩
      have hk_le : k ≤ blockIdx ep n := blockIdx_ge_of_ge hep_mono hn
      have hkR : (k : ℝ) ≤ (blockIdx ep n : ℝ) := Nat.cast_le.mpr hk_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div_lt (by positivity) hε]
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (hb'_pos n hn).le (hb_pos n hn).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [b', show n ≠ 0 by omega, ↓reduceIte]
      have hle : min (1 / (17 * (n : ℝ))) (c n) / b n ≤ c n / b n :=
        div_le_div_of_nonneg_right (min_le_right _ _) (hb_pos n hn).le
      have heq : c n / b n = 1 / ((blockIdx ep n : ℝ) + 2) := by
        simp only [c]
        have hpos1 : (0 : ℝ) < (blockIdx ep n : ℝ) + 2 := by positivity
        have hpos2 : (0 : ℝ) < b n := hb_pos n hn
        rw [div_div, div_eq_div_iff (mul_pos hpos1 hpos2).ne' hpos1.ne']
        ring
      exact hle.trans_eq heq
  have hb'_div : ¬ Summable b' := by
    intro hb'_sum
    have hmul := tendsto_mul_zero_of_antitoneOn_summable
      (fun n hn ↦ (hb'_pos n hn).le) hb'_anti hb'_sum
    rw [Metric.tendsto_atTop] at hmul
    obtain ⟨N, hN⟩ := hmul (1 / 34) (by norm_num)
    have hev : ∀ n ≥ max N 1, b' n = c n := fun n hn ↦ by
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hd := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (hb'_pos n hn1).le)] at hd
      have hlt : (n : ℝ) * b' n < 1 / 17 := by linarith
      have hlt2 : b' n < 1 / (17 * (n : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      simp only [b', show n ≠ 0 by omega, ↓reduceIte] at hlt2 ⊢
      exact min_eq_right (by
        by_contra hge
        push Not at hge
        rw [min_eq_left hge.le] at hlt2
        exact (lt_irrefl _ hlt2))
    have hcsum : Summable (fun n ↦ b' (n + max N 1)) := (summable_nat_add_iff (max N 1)).mpr hb'_sum
    have hceqv : (fun n ↦ b' (n + max N 1)) = (fun n ↦ c (n + max N 1)) :=
      funext fun n ↦ hev (n + max N 1) (by omega)
    rw [hceqv, summable_nat_add_iff] at hcsum
    exact hc_div hcsum
  exact ⟨b', hb'_anti, hb'_pos, hb'_div, hb'_ratio, hb'_lt_16, hb'_lt_b⟩

end ShrinkingSubsequence

/-! ### 5. Lemma 3.7: Periodic density lower bound on intervals -/

section PeriodicInterval

private lemma fract_add_nat_div_mem {k j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) (1 / (k : ℝ))) :
    x + (j : ℝ) / (k : ℝ) ∈ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1) / (k : ℝ)) := by
  constructor
  · linarith [hx.1]
  · rw [add_div]
    linarith [hx.2]

private lemma mem_periodic_step {B : Set ℝ} {k : ℕ} (hk : 0 < k)
    (hB_inv : ∀ x ∈ Set.Ico (0 : ℝ) 1, Int.fract (x + 1 / (k : ℝ)) ∈ B ↔ x ∈ B) :
    ∀ j : ℕ, j < k → ∀ x ∈ Set.Ico (0 : ℝ) (1 / (k : ℝ)),
      x + (j : ℝ) / (k : ℝ) ∈ B ↔ x ∈ B := by
  intro j hj x hx
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  induction j with
  | zero => simp
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt hj
    have hxm_mem : x + (m : ℝ) / (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj.le
      constructor
      · positivity [hx.1]
      · have h1 := hx.2
        have h2 : (m : ℝ) / (k : ℝ) + 1 / (k : ℝ) ≤ 1 := by
          rw [← add_div, div_le_one hkR]
          exact hm1
        linarith
    have hxm1_mem : x + ((m + 1 : ℕ) : ℝ) / (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      have hm1 : ((m + 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      constructor
      · have : 0 ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
        linarith [hx.1]
      · have h1 := hx.2
        have h2 : ((m + 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) ≤ 1 := by
          rw [← add_div, div_le_one hkR]
          exact hm1
        linarith
    have hfr : Int.fract (x + (m : ℝ) / (k : ℝ) + 1 / (k : ℝ)) =
        x + ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
      have heq : x + (m : ℝ) / (k : ℝ) + 1 / (k : ℝ) = x + ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
        push_cast; rw [add_div]; ring
      rw [heq, Int.fract_eq_self.mpr hxm1_mem]
    rw [← hfr, hB_inv (x + (m : ℝ) / (k : ℝ)) hxm_mem]
    exact ih hm

/-- Periodic density lower bound on subintervals: if a measurable set `B ⊆ [0, 1)` is invariant
under translation modulo `1` by `1 / k` (`k > 0`) with `volume.real B > σ > 0` and
`J ⊆ ℝ` contains `(u, v) ⊆ [0, 1)` with `100 / k < v - u < 101 / k`, then
`volume.real (J ∩ B) > (99 / 101) * σ * (v - u)`. -/
theorem measure_inter_interval_gt_of_periodic {B J : Set ℝ} {k : ℕ} (hk : 0 < k)
    (hB_sub : B ⊆ Set.Ico (0 : ℝ) 1) (hB_meas : MeasurableSet B)
    (hB_inv : ∀ x ∈ Set.Ico (0 : ℝ) 1, Int.fract (x + 1 / (k : ℝ)) ∈ B ↔ x ∈ B)
    {σ u v : ℝ} (hσ0 : 0 < σ) (hB_vol : σ < volume.real B)
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (hJ_lower : Set.Ioo u v ⊆ J)
    (hlen_gt : 100 / (k : ℝ) < v - u) (hlen_lt : v - u < 101 / (k : ℝ)) :
    (99 / 101 : ℝ) * σ * (v - u) < volume.real (J ∩ B) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstep := mem_periodic_step hk hB_inv
  have hpiece : ∀ j : ℕ, j < k →
      volume (B ∩ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1) / (k : ℝ))) =
        volume (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) := fun j hj ↦ by
    have himg : (fun x : ℝ ↦ x + (j : ℝ) / (k : ℝ)) ⁻¹'
        (B ∩ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1) / (k : ℝ))) =
        B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ)) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_Ico]
      constructor
      · rintro ⟨hxB, hx1, hx2⟩
        have hx0 : x ∈ Set.Ico (0 : ℝ) (1 / (k : ℝ)) := by
          constructor
          · linarith
          · rw [add_div] at hx2; linarith
        exact ⟨(hstep j hj x hx0).mp hxB, hx0⟩
      · rintro ⟨hxB, hx0⟩
        exact ⟨(hstep j hj x hx0).mpr hxB, fract_add_nat_div_mem hx0⟩
    rw [← himg, measure_preimage_add_right]
  have hB_eq : B = ⋃ j ∈ Finset.range k,
      (B ∩ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1) / (k : ℝ))) := by
    ext x
    simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, mem_Ico]
    refine ⟨fun hxB ↦ ?_, fun ⟨_, _, hxB, _⟩ ↦ hxB⟩
    have hxIco := hB_sub hxB
    refine ⟨Nat.floor (x * (k : ℝ)), ?_, hxB, ?_⟩
    · exact (Nat.floor_lt (mul_nonneg hxIco.1 hkR.le)).mpr (by nlinarith [hxIco.2])
    · have hfl := Nat.floor_le (mul_nonneg hxIco.1 hkR.le)
      have hlt := Nat.lt_floor_add_one (x * (k : ℝ))
      constructor
      · exact (div_le_iff₀ hkR).mpr hfl
      · exact (lt_div_iff₀ hkR).mpr hlt
  have hdisj : Pairwise (fun i j : ℕ ↦
      Disjoint (B ∩ Set.Ico ((i : ℝ) / (k : ℝ)) (((i : ℝ) + 1) / (k : ℝ)))
        (B ∩ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1) / (k : ℝ)))) := by
    intro i j hij
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hi1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have hdiv : ((i : ℝ) + 1) / (k : ℝ) ≤ (j : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hi1 hkR.le
      linarith [hxi.2, hxj.1]
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
      have hdiv : ((j : ℝ) + 1) / (k : ℝ) ≤ (i : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hj1 hkR.le
      linarith [hxj.2, hxi.1]
  have hvol_B : volume.real B = (k : ℝ) * volume.real (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) := by
    rw [Measure.real]
    conv_lhs => rw [hB_eq]
    rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
      (fun j _ ↦ hB_meas.inter measurableSet_Ico)]
    have hsum : ∑ j ∈ Finset.range k,
        volume (B ∩ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1) / (k : ℝ))) =
        (k : ℝ≥0∞) * volume (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) := by
      calc ∑ j ∈ Finset.range k,
            volume (B ∩ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1) / (k : ℝ)))
          = ∑ _j ∈ Finset.range k, volume (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) :=
            Finset.sum_congr rfl fun j hj ↦ hpiece j (Finset.mem_range.mp hj)
        _ = (k : ℝ≥0∞) * volume (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) := by simp
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  have h0k_gt : σ / (k : ℝ) < volume.real (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) := by
    rw [div_lt_iff₀ hkR]
    linarith
  let m₀ : ℕ := Nat.floor (u * (k : ℝ)) + 1
  have hm₀_gt : u < (m₀ : ℝ) / (k : ℝ) := by
    rw [lt_div_iff₀ hkR]
    have hlt := Nat.lt_floor_add_one (u * (k : ℝ))
    exact_mod_cast hlt
  have hm₀_le : (m₀ : ℝ) / (k : ℝ) ≤ u + 1 / (k : ℝ) := by
    rw [div_le_iff₀ hkR]
    have hfl := Nat.floor_le (mul_nonneg hu0 hkR.le)
    have h1 : (m₀ : ℝ) = (Nat.floor (u * (k : ℝ)) : ℝ) + 1 := by simp [m₀]
    rw [h1, add_mul, one_div_mul_cancel hkR.ne']
    linarith
  have hright_lt : ∀ j ∈ Finset.range 99, (((m₀ + j : ℕ) : ℝ) + 1) / (k : ℝ) < v := by
    intro j hj
    have hj_lt : j < 99 := Finset.mem_range.mp hj
    have hjR : (j : ℝ) ≤ 98 := by exact_mod_cast Nat.le_of_lt_succ hj_lt
    have h1 : (((m₀ + j : ℕ) : ℝ) + 1) / (k : ℝ) =
        (m₀ : ℝ) / (k : ℝ) + ((j : ℝ) + 1) / (k : ℝ) := by
      push_cast; rw [add_div, add_div]; ring
    rw [h1]
    have h2 : ((j : ℝ) + 1) / (k : ℝ) ≤ 99 / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hkR.le
    have h3 : 1 / (k : ℝ) + 99 / (k : ℝ) = 100 / (k : ℝ) := by rw [← add_div]; norm_num
    linarith
  have hsub_J : ∀ j ∈ Finset.range 99,
      Set.Ico (((m₀ + j : ℕ) : ℝ) / (k : ℝ)) ((((m₀ + j : ℕ) : ℝ) + 1) / (k : ℝ)) ⊆ J := by
    intro j hj x hx
    refine hJ_lower ⟨?_, ?_⟩
    · have hmj : (m₀ : ℝ) / (k : ℝ) ≤ ((m₀ + j : ℕ) : ℝ) / (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hkR.le
        push_cast; linarith
      linarith [hx.1]
    · exact hx.2.trans (hright_lt j hj)
  have hlt_k : ∀ j ∈ Finset.range 99, m₀ + j < k := fun j hj ↦ by
    have h1 := (hright_lt j hj).trans_le hv1
    have h2 : (((m₀ + j : ℕ) : ℝ) + 1) < (k : ℝ) := (div_lt_one hkR).mp h1
    have h3 : m₀ + j + 1 < k := by exact_mod_cast h2
    omega
  have hU_sub : (⋃ j ∈ Finset.range 99,
      B ∩ Set.Ico (((m₀ + j : ℕ) : ℝ) / (k : ℝ)) ((((m₀ + j : ℕ) : ℝ) + 1) / (k : ℝ))) ⊆
      J ∩ B := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range, mem_inter_iff] at hx
    rcases hx with ⟨j, hj, hxB, hxI⟩
    exact ⟨hsub_J j (Finset.mem_range.mpr hj) hxI, hxB⟩
  have hU_disj : (Finset.range 99 : Set ℕ).PairwiseDisjoint (fun j ↦
      B ∩ Set.Ico (((m₀ + j : ℕ) : ℝ) / (k : ℝ)) ((((m₀ + j : ℕ) : ℝ) + 1) / (k : ℝ))) := by
    intro i _ j _ hij
    exact hdisj (by omega)
  have hU_vol : volume (⋃ j ∈ Finset.range 99,
      B ∩ Set.Ico (((m₀ + j : ℕ) : ℝ) / (k : ℝ)) ((((m₀ + j : ℕ) : ℝ) + 1) / (k : ℝ))) =
      (99 : ℝ≥0∞) * volume (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) := by
    rw [measure_biUnion_finset hU_disj (fun j _ ↦ hB_meas.inter measurableSet_Ico)]
    calc ∑ j ∈ Finset.range 99,
          volume (B ∩ Set.Ico (((m₀ + j : ℕ) : ℝ) / (k : ℝ)) ((((m₀ + j : ℕ) : ℝ) + 1) / (k : ℝ)))
        = ∑ _j ∈ Finset.range 99, volume (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) :=
          Finset.sum_congr rfl fun j hj ↦ hpiece (m₀ + j) (hlt_k j hj)
      _ = (99 : ℝ≥0∞) * volume (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) := by simp
  have hfin_JB : volume (J ∩ B) ≠ ⊤ := by
    have hsub1 : J ∩ B ⊆ Set.Ico (0 : ℝ) 1 := inter_subset_right.trans hB_sub
    exact ne_top_of_le_ne_top (by simp) (measure_mono hsub1)
  have hreal_ge : 99 * volume.real (B ∩ Set.Ico (0 : ℝ) (1 / (k : ℝ))) ≤ volume.real (J ∩ B) := by
    have hm := measure_mono (μ := volume) hU_sub
    rw [hU_vol] at hm
    have hm_real := ENNReal.toReal_mono hfin_JB hm
    rw [ENNReal.toReal_mul] at hm_real
    simpa [Measure.real] using hm_real
  have hchain : (99 / 101 : ℝ) * σ * (v - u) < 99 * (σ / (k : ℝ)) := by
    have h1 : 99 * (σ / (k : ℝ)) = (99 / 101 : ℝ) * σ * (101 / (k : ℝ)) := by ring
    rw [h1]
    exact mul_lt_mul_of_pos_left hlen_lt (by positivity)
  linarith

end PeriodicInterval

end Papers.arxiv_2105_00301
