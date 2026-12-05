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

public import Papers.arxiv_2105_00301.Basic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 3 Area Formulas, Errata Counterexample, and Repaired Independence

This module formalizes:
1. Remark 1 (`extIterate`) and the Section 3 sets `Uset`, `Vset`, `Wset`.
2. Proposition 3.3 (`measure_unitSquare_inter_Vset` and `measure_unitStrip_inter_Uset_zero`):
   for every Lebesgue measure-preserving `f` on `[0, 1)`, `n ≥ 1`, and `0 ≤ b_n ≤ 1/2`
   (in particular `b'_n < 1/(16n)`), `λ₂(S ∩ V_n) = λ₂(K ∩ U_{n,0}) = 2 b_n`.
3. Disproof of Proposition 3.4 (`prop_3_4_counterexample`): the genuine Lebesgue-preserving ergodic
   doubling map `f(y) = Int.fract (2 * y)` on `[0, 1)` violates `λ₂(S ∩ V'_1 ∩ V'_2) = 4 b'_1 b'_2`
   (in fact `λ₂(S ∩ V'_1 ∩ V'_2) ≥ b'_2 > 4 b'_1 b'_2`).
4. Sharp repaired forms of Proposition 3.4 and Lemma 3.5:
   - Phase-shifted 3D / `(x, α, y)` repair (`phaseShiftedEvent`, `measure_phaseShiftedEvent`,
     `measure_phaseShiftedEvent_inter`, `exists_union_phaseShiftedEvent_measure_gt_one_eighth`):
     valid for **every** measure-preserving `f` and recovers the rest of Section 3.
   - Direct 2D (`x = 0`) repair for interval rotations `f = rotAlpha β`
     (`measure_Vset_inter_rotAlpha`, `exists_union_Vset_rotAlpha_measure_gt_one_eighth`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2105_00301

/-! ### 1. Remark 1 (`extIterate`) and Section 3 sets `Uset`, `Vset`, `Wset` -/

section SectionThreeSets

/-- Integer-periodic extension of `f^[n]` from `[0, 1)` to `ℝ` via
`extIterate f n y = f^[n] (Int.fract y) + ⌊y⌋`. -/
noncomputable def extIterate (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (n : ℕ) (y : ℝ) : ℝ :=
  ((f^[n] ⟨Int.fract y, Int.fract_nonneg y, Int.fract_lt_one y⟩ : Set.Ico (0 : ℝ) 1) : ℝ) +
    (⌊y⌋ : ℝ)

lemma extIterate_def (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (n : ℕ) (y : ℝ) :
    extIterate f n y =
      ((f^[n] ⟨Int.fract y, Int.fract_nonneg y, Int.fract_lt_one y⟩ : Set.Ico (0 : ℝ) 1) : ℝ) +
        (⌊y⌋ : ℝ) := rfl

lemma extIterate_eq_coe_of_mem {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (n : ℕ)
    {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    extIterate f n y = (f^[n] ⟨y, hy⟩ : ℝ) := by
  have hfl : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr hy
  have hfr : Int.fract y = y := Int.fract_eq_self.mpr hy
  simp only [extIterate_def, hfl, Int.cast_zero, add_zero]
  congr 2
  ext
  exact hfr

lemma extIterate_add_int {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (n : ℕ) (y : ℝ) (k : ℤ) :
    extIterate f n (y + k) = extIterate f n y + k := by
  have hfr : Int.fract (y + (k : ℝ)) = Int.fract y := Int.fract_add_intCast y k
  have hfl : (⌊y + (k : ℝ)⌋ : ℤ) = ⌊y⌋ + k := Int.floor_add_intCast y k
  simp only [extIterate_def, hfr, hfl, Int.cast_add]
  ring

lemma measurable_extIterate {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : Measurable f)
    (n : ℕ) : Measurable (extIterate f n) := by
  have h1 : Measurable (fun y : ℝ ↦ (⟨Int.fract y, Int.fract_nonneg y, Int.fract_lt_one y⟩ :
      Set.Ico (0 : ℝ) 1)) := measurable_fract.subtype_mk
  exact (measurable_subtype_coe.comp ((hf.iterate n).comp h1)).add
    (measurable_from_top.comp Int.measurable_floor)

/-- Diophantine-strip event `{(α, y) ∈ [0, 1) × ℝ : |extIterate f n y - n * α - m| ≤ b n}`. -/
def Uset (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ) (n : ℕ) (m : ℤ) :
    Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ |extIterate f n p.2 - (n : ℝ) * p.1 - (m : ℝ)| ≤ b n}

/-- Integer-translate union `⋃ m : ℤ, Uset f b n m` at time `n`. -/
def Vset (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ m : ℤ, Uset f b n m

/-- Tail-intersection limsup set `⋂ s ≥ 1, ⋃ n ≥ s, Vset f b n` in `ℝ × ℝ`. -/
def Wset (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ) : Set (ℝ × ℝ) :=
  ⋂ s ≥ (1 : ℕ), ⋃ n ≥ s, Vset f b n

/-- Unit square `[0, 1) × [0, 1)` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

/-- Vertical strip `[0, 1) × ℝ` in `ℝ × ℝ`. -/
def unitStrip : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)

lemma measurableSet_Uset {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : Measurable f)
    (b : ℕ → ℝ) (n : ℕ) (m : ℤ) : MeasurableSet (Uset f b n m) := by
  have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ico (0 : ℝ) 1} :=
    measurableSet_Ico.preimage measurable_fst
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ |extIterate f n p.2 - (n : ℝ) * p.1 - (m : ℝ)|) :=
    continuous_abs.measurable.comp
      (((measurable_extIterate hf n).comp measurable_snd).sub
        (measurable_const.mul measurable_fst) |>.sub_const (m : ℝ))
  exact hm1.inter (measurableSet_le hm2 measurable_const)

lemma measurableSet_Vset {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : Measurable f)
    (b : ℕ → ℝ) (n : ℕ) : MeasurableSet (Vset f b n) :=
  MeasurableSet.iUnion fun m ↦ measurableSet_Uset hf b n m

lemma measurableSet_Wset {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : Measurable f)
    (b : ℕ → ℝ) : MeasurableSet (Wset f b) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Vset hf b n

lemma measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_unitStrip : MeasurableSet unitStrip :=
  measurableSet_Ico.prod MeasurableSet.univ

end SectionThreeSets

/-! ### 2. Circle-distance helpers and Proposition 3.3 (``) -/

section AreaFormula

lemma dist_unitCircle_coe_le_iff {z w r : ℝ} :
    dist (z : UnitAddCircle) (w : UnitAddCircle) ≤ r ↔ ∃ m : ℤ, |z - w - (m : ℝ)| ≤ r := by
  have hpre : (z : UnitAddCircle) ∈ Metric.closedBall (w : UnitAddCircle) r ↔
      z ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall (w : UnitAddCircle) r := Iff.rfl
  rw [← Metric.mem_closedBall, hpre, AddCircle.coe_real_preimage_closedBall_eq_iUnion]
  simp only [mem_iUnion, Metric.mem_closedBall, Real.dist_eq, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [sub_sub]; exact hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [← sub_sub]; exact hm⟩

lemma closedBall_unitAddCircle_measure {z : UnitAddCircle} {r : ℝ} (hr : r ≤ 1 / 2) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) (Metric.closedBall z r) =
      ENNReal.ofReal (2 * r) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  rw [hhaar, AddCircle.volume_closedBall, min_eq_right (by linarith)]

private lemma mem_Vset_iff_closedBall {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} {b : ℕ → ℝ}
    {n : ℕ} {α y : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    (α, y) ∈ unitSquare ∩ Vset f b n ↔
      ((n : ℕ) • (α : UnitAddCircle) ∈
        Metric.closedBall ((f^[n] ⟨y, hy⟩ : ℝ) : UnitAddCircle) (b n)) := by
  simp only [unitSquare, Vset, mem_inter_iff, mem_prod, mem_iUnion, Uset, mem_ofPred_eq,
    Metric.mem_closedBall]
  rw [dist_comm, ← AddCircle.coe_nsmul, dist_unitCircle_coe_le_iff]
  constructor
  · rintro ⟨_, m, _, hm⟩
    rw [extIterate_eq_coe_of_mem n hy] at hm
    exact ⟨m, by simpa [nsmul_eq_mul] using hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨⟨hα, hy⟩, m, hα, ?_⟩
    rw [extIterate_eq_coe_of_mem n hy]
    simpa [nsmul_eq_mul] using hm

private lemma preimage_unitSquare_inter_Vset_eq {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    {b : ℕ → ℝ} (n : ℕ) :
    (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.1.1, p.2.1)) ⁻¹'
        (unitSquare ∩ Vset f b n) =
      {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
        (n : ℕ) • icoUnitCircleEquiv p.1 ∈
          Metric.closedBall (icoUnitCircleEquiv (f^[n] p.2)) (b n)} := by
  ext ⟨α, y⟩
  simp only [mem_preimage, mem_ofPred_eq, icoUnitCircleEquiv_apply]
  exact mem_Vset_iff_closedBall α.2 y.2

private lemma volume_unitSquare_inter_eq_lebesgueIco_prod {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) :
    volume (unitSquare ∩ E) =
      (lebesgueIco.prod lebesgueIco)
        ((fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.1.1, p.2.1)) ⁻¹'
          (unitSquare ∩ E)) := by
  let g : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 → ℝ × ℝ := fun p ↦ (p.1.1, p.2.1)
  have hmg : Measurable g :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  have hlift : (lebesgueIco.prod lebesgueIco).map g =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    have hmap1 : lebesgueIco.map Subtype.val = volume.restrict (Set.Ico (0 : ℝ) 1) := by
      rw [lebesgueIco_def]
      exact Dynamics.liftIcoMeasure_restrictIcoMeasure (by
        rw [Measure.restrict_apply' measurableSet_Ico, Set.compl_inter_self, measure_empty])
    change Measure.map (Prod.map Subtype.val Subtype.val) (lebesgueIco.prod lebesgueIco) = _
    rw [← Measure.map_prod_map lebesgueIco lebesgueIco
      measurable_subtype_coe measurable_subtype_coe, hmap1]
  rw [← Measure.map_apply hmg (measurableSet_unitSquare.inter hE), hlift, Measure.prod_restrict,
    Measure.restrict_apply (measurableSet_unitSquare.inter hE)]
  congr 1
  ext p
  simp only [unitSquare, mem_inter_iff]
  tauto

private lemma measure_unitSquare_inter_Vset_ennreal {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : MeasurePreserving f lebesgueIco lebesgueIco) (b : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hb1 : b n ≤ 1 / 2) :
    volume (unitSquare ∩ Vset f b n) = ENNReal.ofReal (2 * b n) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [volume_unitSquare_inter_eq_lebesgueIco_prod (measurableSet_Vset hf.measurable b n),
    preimage_unitSquare_inter_Vset_eq n]
  have hmp_iter : MeasurePreserving (f^[n]) lebesgueIco lebesgueIco := hf.iterate n
  have hset_eq : {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
      (n : ℕ) • icoUnitCircleEquiv p.1 ∈
        Metric.closedBall (icoUnitCircleEquiv (f^[n] p.2)) (b n)} =
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        (icoUnitCircleEquiv p.1, icoUnitCircleEquiv (f^[n] p.2))) ⁻¹'
        {q : UnitAddCircle × UnitAddCircle | (n : ℕ) • q.1 ∈ Metric.closedBall q.2 (b n)} := rfl
  have hq_meas : MeasurableSet
      {q : UnitAddCircle × UnitAddCircle | (n : ℕ) • q.1 ∈ Metric.closedBall q.2 (b n)} := by
    have hcont : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦
        dist ((n : ℕ) • q.1) q.2) :=
      ((continuous_nsmul n).comp continuous_fst).dist continuous_snd
    exact measurableSet_le hcont.measurable measurable_const
  have hmp_full : MeasurePreserving
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        (icoUnitCircleEquiv p.1, icoUnitCircleEquiv (f^[n] p.2)))
      (lebesgueIco.prod lebesgueIco) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    measurePreserving_icoUnitCircleEquiv.prod (measurePreserving_icoUnitCircleEquiv.comp hmp_iter)
  rw [hset_eq, hmp_full.measure_preimage hq_meas.nullMeasurableSet, Measure.prod_apply_symm hq_meas]
  have hsec : ∀ z : UnitAddCircle,
      AddCircle.haarAddCircle ((fun α ↦ (α, z)) ⁻¹'
        {q : UnitAddCircle × UnitAddCircle | (n : ℕ) • q.1 ∈ Metric.closedBall q.2 (b n)}) =
        ENNReal.ofReal (2 * b n) := fun z ↦ by
    have hpre : ((fun α : UnitAddCircle ↦ (α, z)) ⁻¹'
        {q : UnitAddCircle × UnitAddCircle | (n : ℕ) • q.1 ∈ Metric.closedBall q.2 (b n)}) =
        (fun α : UnitAddCircle ↦ (n : ℤ) • α) ⁻¹' Metric.closedBall z (b n) := by
      ext α
      simp
    have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
    have hmp_n : MeasurePreserving (fun α : UnitAddCircle ↦ (n : ℤ) • α)
        AddCircle.haarAddCircle AddCircle.haarAddCircle := by
      rw [hhaar]
      exact Measure.measurePreserving_zsmul volume (Int.ofNat_ne_zero.mpr (by omega))
    rw [hpre, hmp_n.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      closedBall_unitAddCircle_measure hb1]
  simp_rw [hsec]
  rw [lintegral_const, measure_univ, mul_one]

/-- Real Lebesgue area of the intersection of the unit square with `Vset f b n`:
for every Lebesgue measure-preserving transformation `f : [0, 1) → [0, 1)`, `n ≥ 1`, and
`0 ≤ b n ≤ 1 / 2`, `volume.real (unitSquare ∩ Vset f b n) = 2 * b n`. -/
theorem measureReal_unitSquare_inter_Vset {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : MeasurePreserving f lebesgueIco lebesgueIco) (b : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hb0 : 0 ≤ b n) (hb1 : b n ≤ 1 / 2) :
    volume.real (unitSquare ∩ Vset f b n) = 2 * b n := by
  rw [Measure.real, measure_unitSquare_inter_Vset_ennreal hf b hn hb1,
    ENNReal.toReal_ofReal (by linarith)]

/-- Lebesgue area of the intersection of the unit square with `Vset f b n`:
for every Lebesgue measure-preserving transformation `f : [0, 1) → [0, 1)`, `n ≥ 1`, and
`0 ≤ b n ≤ 1 / 2`, `volume (unitSquare ∩ Vset f b n) = ENNReal.ofReal (2 * b n)`. -/
theorem measure_unitSquare_inter_Vset {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : MeasurePreserving f lebesgueIco lebesgueIco) (b : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hb0 : 0 ≤ b n) (hb1 : b n ≤ 1 / 2) :
    volume (unitSquare ∩ Vset f b n) = ENNReal.ofReal (2 * b n) := by
  have hne : volume (unitSquare ∩ Vset f b n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    change (volume.prod volume) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) ≠ ⊤
    simp [Measure.prod_prod]
  rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def,
    measureReal_unitSquare_inter_Vset hf b hn hb0 hb1]

private lemma extIterate_measurePreserving
    {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : MeasurePreserving f lebesgueIco lebesgueIco) (n : ℕ) :
    MeasurePreserving (extIterate f n) volume volume := by
  refine ⟨measurable_extIterate hf.measurable n, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_extIterate hf.measurable n) hs]
  have hpart : ∀ E : Set ℝ, MeasurableSet E →
      volume E = ∑' k : ℤ, volume ((· + (k : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1) := fun E hE ↦ by
    have hEq : E = ⋃ k : ℤ, (· + (k : ℝ)) '' ((· + (k : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1) := by
      ext y
      simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · intro hy
        refine ⟨⌊y⌋, Int.fract y, ⟨?_, Int.fract_nonneg y, Int.fract_lt_one y⟩,
          Int.fract_add_floor y⟩
        rwa [Int.fract_add_floor]
      · rintro ⟨k, z, ⟨hz, _⟩, rfl⟩
        exact hz
    have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦
        Disjoint ((· + (k₁ : ℝ)) '' ((· + (k₁ : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1))
          ((· + (k₂ : ℝ)) '' ((· + (k₂ : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1))) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      rintro y ⟨x₁, ⟨_, hx₁⟩, rfl⟩ ⟨x₂, ⟨_, hx₂⟩, hxEq⟩
      have h1 : x₁ + (k₁ : ℝ) = x₂ + (k₂ : ℝ) := hxEq.symm
      have hk1 : ⌊x₁ + (k₁ : ℝ)⌋ = k₁ := by
        rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hx₁, zero_add]
      have hk2 : ⌊x₂ + (k₂ : ℝ)⌋ = k₂ := by
        rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hx₂, zero_add]
      exact hne (hk1.symm.trans (congrArg Int.floor h1 |>.trans hk2))
    have hm_piece : ∀ k : ℤ,
        MeasurableSet ((· + (k : ℝ)) '' ((· + (k : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1)) := fun k ↦ by
      have himg : (· + (k : ℝ)) '' ((· + (k : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1) =
          E ∩ (· + (k : ℝ)) '' Set.Ico (0 : ℝ) 1 := by
        ext y
        simp only [mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨x, ⟨hxE, hx⟩, rfl⟩
          exact ⟨hxE, x, hx, rfl⟩
        · rintro ⟨hyE, x, hx, rfl⟩
          exact ⟨x, ⟨hyE, hx⟩, rfl⟩
      rw [himg]
      exact hE.inter ((MeasurableEquiv.addRight (k : ℝ)).measurableSet_image.mpr measurableSet_Ico)
    conv_lhs => rw [hEq]
    rw [measure_iUnion hdisj hm_piece]
    refine tsum_congr fun k ↦ ?_
    have himg : (· + (k : ℝ)) '' ((· + (k : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1) =
        (· + -(k : ℝ)) ⁻¹' ((· + (k : ℝ)) ⁻¹' E ∩ Set.Ico (0 : ℝ) 1) := by
      ext y
      simp only [mem_image, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [add_neg_cancel_right] using hx
      · intro hy
        exact ⟨y + -(k : ℝ), hy, by ring⟩
    rw [himg, measure_preimage_add_right]
  have hshift : ∀ k : ℤ,
      volume ((· + (k : ℝ)) ⁻¹' (extIterate f n ⁻¹' s) ∩ Set.Ico (0 : ℝ) 1) =
        volume ((· + (k : ℝ)) ⁻¹' s ∩ Set.Ico (0 : ℝ) 1) := fun k ↦ by
    have hpre : (· + (k : ℝ)) ⁻¹' (extIterate f n ⁻¹' s) ∩ Set.Ico (0 : ℝ) 1 =
        Subtype.val '' ((f^[n]) ⁻¹'
          (Subtype.val ⁻¹' ((· + (k : ℝ)) ⁻¹' s ∩ Set.Ico (0 : ℝ) 1))) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · rintro ⟨hys, hy⟩
        refine ⟨hy, ⟨?_, (f^[n] ⟨y, hy⟩).2⟩⟩
        rw [extIterate_add_int, extIterate_eq_coe_of_mem n hy] at hys
        exact hys
      · rintro ⟨hy, hfs, _⟩
        refine ⟨?_, hy⟩
        rw [extIterate_add_int, extIterate_eq_coe_of_mem n hy]
        exact hfs
    let A : Set ℝ := (· + (k : ℝ)) ⁻¹' s ∩ Set.Ico (0 : ℝ) 1
    have hAm : MeasurableSet A :=
      (hs.preimage (measurable_id.add_const (k : ℝ))).inter measurableSet_Ico
    have hsub_eq : volume A = lebesgueIco (Subtype.val ⁻¹' A) := by
      rw [lebesgueIco_apply (hAm.preimage measurable_subtype_coe), Subtype.image_preimage_coe]
      congr 1
      ext x
      simp [A]
    have hmB : MeasurableSet ((f^[n]) ⁻¹' (Subtype.val ⁻¹' A)) :=
      (hAm.preimage measurable_subtype_coe).preimage (hf.measurable.iterate n)
    have hpre_eq : (· + (k : ℝ)) ⁻¹' (extIterate f n ⁻¹' s) ∩ Set.Ico (0 : ℝ) 1 =
        Subtype.val '' ((f^[n]) ⁻¹' (Subtype.val ⁻¹' A)) := hpre
    rw [hpre_eq, ← lebesgueIco_apply hmB,
      (hf.iterate n).measure_preimage (hAm.preimage measurable_subtype_coe).nullMeasurableSet,
      ← hsub_eq]
  rw [hpart (extIterate f n ⁻¹' s) (hs.preimage (measurable_extIterate hf.measurable n)),
    hpart s hs]
  exact tsum_congr hshift

private lemma measure_unitStrip_inter_Uset_zero_ennreal
    {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : MeasurePreserving f lebesgueIco lebesgueIco) (b : ℕ → ℝ) (n : ℕ) :
    volume (unitStrip ∩ Uset f b n 0) = ENNReal.ofReal (2 * b n) := by
  have hm : MeasurableSet (unitStrip ∩ Uset f b n 0) :=
    measurableSet_unitStrip.inter (measurableSet_Uset hf.measurable b n 0)
  change (volume.prod volume) (unitStrip ∩ Uset f b n 0) = ENNReal.ofReal (2 * b n)
  rw [Measure.prod_apply hm]
  have h1 : ∀ α : ℝ,
      volume (Prod.mk α ⁻¹' (unitStrip ∩ Uset f b n 0)) =
        (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (2 * b n)) α := fun α ↦ by
    by_cases hα : α ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hα]
      have hsec : Prod.mk α ⁻¹' (unitStrip ∩ Uset f b n 0) =
          extIterate f n ⁻¹' Metric.closedBall ((n : ℝ) * α) (b n) := by
        ext y
        simp only [mem_preimage, mem_inter_iff, unitStrip, mem_prod, mem_univ, and_true,
          Uset, mem_ofPred_eq, Int.cast_zero, sub_zero, Metric.mem_closedBall, Real.dist_eq]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hα, hα, h⟩⟩
      rw [hsec, (extIterate_measurePreserving hf n).measure_preimage
        measurableSet_closedBall.nullMeasurableSet, Real.volume_closedBall]
    · rw [Set.indicator_of_notMem hα]
      have hsec : Prod.mk α ⁻¹' (unitStrip ∩ Uset f b n 0) = ∅ := by
        ext y
        simp [unitStrip, hα]
      rw [hsec, measure_empty]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- Real Lebesgue area of the intersection of the vertical strip `[0, 1) × ℝ` with
`Uset f b n 0`: for every Lebesgue measure-preserving map `f : [0, 1) → [0, 1)`, `n : ℕ`,
and `0 ≤ b n`, `volume.real (unitStrip ∩ Uset f b n 0) = 2 * b n`. -/
theorem measureReal_unitStrip_inter_Uset_zero {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : MeasurePreserving f lebesgueIco lebesgueIco) (b : ℕ → ℝ) (n : ℕ) (hb0 : 0 ≤ b n) :
    volume.real (unitStrip ∩ Uset f b n 0) = 2 * b n := by
  rw [Measure.real, measure_unitStrip_inter_Uset_zero_ennreal hf b n,
    ENNReal.toReal_ofReal (by linarith)]

/-- Lebesgue area of the intersection of the vertical strip `[0, 1) × ℝ` with `Uset f b n 0`:
for every Lebesgue measure-preserving map `f : [0, 1) → [0, 1)`, `n : ℕ`, and `0 ≤ b n`,
`volume (unitStrip ∩ Uset f b n 0) = ENNReal.ofReal (2 * b n)`. -/
theorem measure_unitStrip_inter_Uset_zero {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : MeasurePreserving f lebesgueIco lebesgueIco) (b : ℕ → ℝ) (n : ℕ) (hb0 : 0 ≤ b n) :
    volume (unitStrip ∩ Uset f b n 0) = ENNReal.ofReal (2 * b n) := by
  have hne : volume (unitStrip ∩ Uset f b n 0) ≠ ⊤ := by
    rw [measure_unitStrip_inter_Uset_zero_ennreal hf b n]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def,
    measureReal_unitStrip_inter_Uset_zero hf b n hb0]

end AreaFormula

/-! ### 3. Counterexample disproving Proposition 3.4 (``) -/

section Counterexample

/-- Doubling map `y ↦ (2 * y) mod 1` on `Set.Ico (0 : ℝ) 1`. -/
noncomputable def doublingIco (y : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract (2 * y.1), Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma coe_doublingIco (y : Set.Ico (0 : ℝ) 1) :
    (doublingIco y : ℝ) = Int.fract (2 * y.1) := rfl

lemma measurable_doublingIco : Measurable doublingIco :=
  (measurable_fract.comp (measurable_const.mul measurable_subtype_coe)).subtype_mk

lemma icoUnitCircleEquiv_doublingIco (y : Set.Ico (0 : ℝ) 1) :
    icoUnitCircleEquiv (doublingIco y) = (2 : ℕ) • icoUnitCircleEquiv y := by
  rw [icoUnitCircleEquiv_apply, icoUnitCircleEquiv_apply, coe_doublingIco, Int.fract]
  have hz : (((⌊2 * y.1⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨⌊2 * y.1⌋, by simp⟩
  have hsub : ((2 * y.1 - ((⌊2 * y.1⌋ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
      ((2 * y.1 : ℝ) : UnitAddCircle) - (((⌊2 * y.1⌋ : ℤ) : ℝ) : UnitAddCircle) :=
    AddCircle.coe_sub (p := (1 : ℝ)) (2 * y.1) (⌊2 * y.1⌋ : ℝ)
  rw [hsub, hz, sub_zero, two_mul, AddCircle.coe_add, two_nsmul]

/-- The doubling map `doublingIco` is ergodic with respect to `lebesgueIco`. -/
theorem ergodic_doublingIco : Ergodic doublingIco lebesgueIco := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have herg_vol : Ergodic (fun θ : UnitAddCircle ↦ (2 : ℕ) • θ) volume :=
    AddCircle.ergodic_nsmul (by norm_num)
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  have herg : Ergodic (fun θ : UnitAddCircle ↦ (2 : ℕ) • θ) AddCircle.haarAddCircle := by
    rwa [hhaar]
  have hconj : icoUnitCircleEquiv ∘ doublingIco ∘ icoUnitCircleEquiv.symm =
      fun θ : UnitAddCircle ↦ (2 : ℕ) • θ := by
    ext θ
    simp only [Function.comp_apply, icoUnitCircleEquiv_doublingIco,
      MeasurableEquiv.apply_symm_apply]
  rw [← measurePreserving_icoUnitCircleEquiv.ergodic_conjugate_iff]
  rwa [hconj]

lemma measurePreserving_doublingIco :
    MeasurePreserving doublingIco lebesgueIco lebesgueIco :=
  ergodic_doublingIco.toMeasurePreserving

/-- Counterexample showing that pairwise product-measure independence of `S ∩ V'_j` and
`S ∩ V'_k` fails for the ergodic Lebesgue measure-preserving doubling map `doublingIco`:
for any antitone sequence `b'` on `{n | 1 ≤ n}` with `b' 1 < 1 / 16` and `0 < b' 2 < 1 / 32`,
`volume (unitSquare ∩ Vset doublingIco b' 1 ∩ Vset doublingIco b' 2)` strictly exceeds
`ENNReal.ofReal (4 * b' 1 * b' 2)` (with `4 * b' 1 * b' 2 < b' 2`). -/
theorem prop_3_4_counterexample (b' : ℕ → ℝ) (hb'_anti : AntitoneOn b' (Set.Ici 1))
    (hb1_lt : b' 1 < 1 / 16) (hb2_pos : 0 < b' 2) (hb2_lt : b' 2 < 1 / 32) :
    4 * b' 1 * b' 2 < b' 2 ∧
      ENNReal.ofReal (4 * b' 1 * b' 2) <
        volume (unitSquare ∩ Vset doublingIco b' 1 ∩ Vset doublingIco b' 2) := by
  have hb2_le_b1 : b' 2 ≤ b' 1 := hb'_anti (by decide) (by decide) (by decide)
  have h4b1 : 4 * b' 1 < 1 / 4 := by linarith
  have hstrict_real : 4 * b' 1 * b' 2 < b' 2 := by nlinarith
  refine ⟨hstrict_real, ?_⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hE1 : MeasurableSet (Vset doublingIco b' 1) := measurableSet_Vset measurable_doublingIco b' 1
  have hE2 : MeasurableSet (Vset doublingIco b' 2) := measurableSet_Vset measurable_doublingIco b' 2
  have hinter_eq : unitSquare ∩ Vset doublingIco b' 1 ∩ Vset doublingIco b' 2 =
      unitSquare ∩ (Vset doublingIco b' 1 ∩ Vset doublingIco b' 2) := by
    ext p; simp only [mem_inter_iff]; tauto
  rw [hinter_eq, volume_unitSquare_inter_eq_lebesgueIco_prod (hE1.inter hE2)]
  have hsub : {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
      icoUnitCircleEquiv p.1 ∈
        Metric.closedBall ((2 : ℕ) • icoUnitCircleEquiv p.2) (b' 2 / 2)} ⊆
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.1.1, p.2.1)) ⁻¹'
        (unitSquare ∩ (Vset doublingIco b' 1 ∩ Vset doublingIco b' 2)) := by
    intro ⟨α, y⟩ hdist
    simp only [mem_ofPred_eq, Metric.mem_closedBall] at hdist
    have hd1 : (1 : ℕ) • icoUnitCircleEquiv α ∈
        Metric.closedBall (icoUnitCircleEquiv (doublingIco^[1] y)) (b' 1) := by
      rw [Metric.mem_closedBall, one_nsmul, Function.iterate_one, icoUnitCircleEquiv_doublingIco]
      exact hdist.trans (by linarith)
    have hd2 : (2 : ℕ) • icoUnitCircleEquiv α ∈
        Metric.closedBall (icoUnitCircleEquiv (doublingIco^[2] y)) (b' 2) := by
      rw [Metric.mem_closedBall]
      have h2y : icoUnitCircleEquiv (doublingIco^[2] y) =
          (2 : ℕ) • ((2 : ℕ) • icoUnitCircleEquiv y) := by
        rw [Function.iterate_succ_apply', Function.iterate_one, icoUnitCircleEquiv_doublingIco,
          icoUnitCircleEquiv_doublingIco]
      rw [h2y, dist_eq_norm, ← smul_sub]
      calc ‖(2 : ℕ) • (icoUnitCircleEquiv α - (2 : ℕ) • icoUnitCircleEquiv y)‖
          ≤ ((2 : ℕ) : ℝ) * ‖icoUnitCircleEquiv α - (2 : ℕ) • icoUnitCircleEquiv y‖ :=
            norm_nsmul_le
        _ = 2 * dist (icoUnitCircleEquiv α) ((2 : ℕ) • icoUnitCircleEquiv y) := by
            rw [dist_eq_norm]; norm_num
        _ ≤ 2 * (b' 2 / 2) := by linarith
        _ = b' 2 := by ring
    have hm1 : (α.1, y.1) ∈ unitSquare ∩ Vset doublingIco b' 1 := by
      have := preimage_unitSquare_inter_Vset_eq (f := doublingIco) (b := b') 1
      exact Set.ext_iff.mp this (α, y) |>.mpr hd1
    have hm2 : (α.1, y.1) ∈ unitSquare ∩ Vset doublingIco b' 2 := by
      have := preimage_unitSquare_inter_Vset_eq (f := doublingIco) (b := b') 2
      exact Set.ext_iff.mp this (α, y) |>.mpr hd2
    exact ⟨hm1.1, hm1.2, hm2.2⟩
  have hmeas_sub :
      (lebesgueIco.prod lebesgueIco)
        {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
          icoUnitCircleEquiv p.1 ∈
            Metric.closedBall ((2 : ℕ) • icoUnitCircleEquiv p.2) (b' 2 / 2)} =
        ENNReal.ofReal (b' 2) := by
    have hset : {p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
        icoUnitCircleEquiv p.1 ∈
          Metric.closedBall ((2 : ℕ) • icoUnitCircleEquiv p.2) (b' 2 / 2)} =
        (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
          (icoUnitCircleEquiv p.1, (2 : ℕ) • icoUnitCircleEquiv p.2)) ⁻¹'
          {q : UnitAddCircle × UnitAddCircle | q.1 ∈ Metric.closedBall q.2 (b' 2 / 2)} := rfl
    have hq_meas : MeasurableSet
        {q : UnitAddCircle × UnitAddCircle | q.1 ∈ Metric.closedBall q.2 (b' 2 / 2)} :=
      measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
    have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
    have hmp2 : MeasurePreserving (fun y : Set.Ico (0 : ℝ) 1 ↦ (2 : ℕ) • icoUnitCircleEquiv y)
        lebesgueIco AddCircle.haarAddCircle := by
      have hmp_z : MeasurePreserving (fun θ : UnitAddCircle ↦ (2 : ℤ) • θ)
          AddCircle.haarAddCircle AddCircle.haarAddCircle := by
        rw [hhaar]
        exact Measure.measurePreserving_zsmul volume (by decide)
      exact hmp_z.comp measurePreserving_icoUnitCircleEquiv
    have hmp_prod : MeasurePreserving
        (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
          (icoUnitCircleEquiv p.1, (2 : ℕ) • icoUnitCircleEquiv p.2))
        (lebesgueIco.prod lebesgueIco) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
      measurePreserving_icoUnitCircleEquiv.prod hmp2
    rw [hset, hmp_prod.measure_preimage hq_meas.nullMeasurableSet, Measure.prod_apply_symm hq_meas]
    have hsec : ∀ z : UnitAddCircle,
        AddCircle.haarAddCircle ((fun α ↦ (α, z)) ⁻¹'
          {q : UnitAddCircle × UnitAddCircle | q.1 ∈ Metric.closedBall q.2 (b' 2 / 2)}) =
          ENNReal.ofReal (b' 2) := fun z ↦ by
      have hpre : (fun α ↦ (α, z)) ⁻¹'
          {q : UnitAddCircle × UnitAddCircle | q.1 ∈ Metric.closedBall q.2 (b' 2 / 2)} =
          Metric.closedBall z (b' 2 / 2) := rfl
      rw [hpre, closedBall_unitAddCircle_measure (by linarith)]
      congr 1
      ring
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one]
  have hlt_enn : ENNReal.ofReal (4 * b' 1 * b' 2) < ENNReal.ofReal (b' 2) :=
    (ENNReal.ofReal_lt_ofReal_iff hb2_pos).mpr hstrict_real
  exact hlt_enn.trans_le (hmeas_sub ▸ measure_mono hsub)

end Counterexample

/-! ### 4. Sharp Repaired Proposition 3.4 & Lemma 3.5 -/

section RepairedProp34AndLemma35

/-- Phase-shifted event in the rotation-center & angle space `(x, α) ∈ [0, 1) × [0, 1)` for a
fixed target point `y ∈ [0, 1)` at time `n`: `d_𝕋(x + n α, f^[n] y) ≤ b n`. -/
def phaseShiftedEvent (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ)
    (y : Set.Ico (0 : ℝ) 1) (n : ℕ) : Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
  {p | (icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2) ∈
    Metric.closedBall (icoUnitCircleEquiv (f^[n] y)) (b n)}

lemma measurableSet_phaseShiftedEvent (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1) (n : ℕ) :
    MeasurableSet (phaseShiftedEvent f b y n) := by
  have hm : Measurable (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
      icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2) :=
    (icoUnitCircleEquiv.measurable.comp measurable_fst).add
      ((continuous_nsmul n).measurable.comp (icoUnitCircleEquiv.measurable.comp measurable_snd))
  exact measurableSet_closedBall.preimage hm

private lemma measure_phaseShiftedEvent_ennreal (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1) (n : ℕ) (hb1 : b n ≤ 1 / 2) :
    (lebesgueIco.prod lebesgueIco) (phaseShiftedEvent f b y n) = ENNReal.ofReal (2 * b n) := by
  have hmp : MeasurePreserving
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2)
      (lebesgueIco.prod lebesgueIco) AddCircle.haarAddCircle :=
    (measurePreserving_add_nsmul_prod n).comp
      (measurePreserving_icoUnitCircleEquiv.prod measurePreserving_icoUnitCircleEquiv)
  change (lebesgueIco.prod lebesgueIco)
      ((fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        icoUnitCircleEquiv p.1 + n • icoUnitCircleEquiv p.2) ⁻¹'
        Metric.closedBall (icoUnitCircleEquiv (f^[n] y)) (b n)) = _
  rw [hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    closedBall_unitAddCircle_measure hb1]

/-- Exact real single-time measure in the phase-shifted `(x, α)` coordinates:
for every map `f : [0, 1) → [0, 1)`, every `y ∈ [0, 1)`, every `n : ℕ`, and `0 ≤ b n ≤ 1 / 2`,
`(lebesgueIco.prod lebesgueIco).real (phaseShiftedEvent f b y n) = 2 * b n`. -/
theorem measureReal_phaseShiftedEvent (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ)
    (y : Set.Ico (0 : ℝ) 1) (n : ℕ) (hb0 : 0 ≤ b n) (hb1 : b n ≤ 1 / 2) :
    (lebesgueIco.prod lebesgueIco).real (phaseShiftedEvent f b y n) = 2 * b n := by
  rw [Measure.real, measure_phaseShiftedEvent_ennreal f b y n hb1,
    ENNReal.toReal_ofReal (by linarith)]

/-- Exact single-time measure in the phase-shifted `(x, α)` coordinates:
for every map `f : [0, 1) → [0, 1)`, every `y ∈ [0, 1)`, every `n : ℕ`, and `0 ≤ b n ≤ 1 / 2`,
`(lebesgueIco.prod lebesgueIco) (phaseShiftedEvent f b y n) = ENNReal.ofReal (2 * b n)`. -/
theorem measure_phaseShiftedEvent (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ)
    (y : Set.Ico (0 : ℝ) 1) (n : ℕ) (hb0 : 0 ≤ b n) (hb1 : b n ≤ 1 / 2) :
    (lebesgueIco.prod lebesgueIco) (phaseShiftedEvent f b y n) = ENNReal.ofReal (2 * b n) := by
  have hne : (lebesgueIco.prod lebesgueIco) (phaseShiftedEvent f b y n) ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def,
    measureReal_phaseShiftedEvent f b y n hb0 hb1]

private lemma measure_phaseShiftedEvent_inter_ennreal
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (b : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1)
    {j k : ℕ} (hjk : j < k) (hbj0 : 0 ≤ b j) (hbj1 : b j ≤ 1 / 2) (hbk1 : b k ≤ 1 / 2) :
    (lebesgueIco.prod lebesgueIco) (phaseShiftedEvent f b y j ∩ phaseShiftedEvent f b y k) =
      ENNReal.ofReal (4 * b j * b k) := by
  have hmp : MeasurePreserving
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        phiJK j k (icoUnitCircleEquiv p.1, icoUnitCircleEquiv p.2))
      (lebesgueIco.prod lebesgueIco) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (measurePreserving_phiJK hjk).comp
      (measurePreserving_icoUnitCircleEquiv.prod measurePreserving_icoUnitCircleEquiv)
  let B := Metric.closedBall (icoUnitCircleEquiv (f^[j] y)) (b j) ×ˢ
    Metric.closedBall (icoUnitCircleEquiv (f^[k] y)) (b k)
  have hB : MeasurableSet B := measurableSet_closedBall.prod measurableSet_closedBall
  have hpre : phaseShiftedEvent f b y j ∩ phaseShiftedEvent f b y k =
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        phiJK j k (icoUnitCircleEquiv p.1, icoUnitCircleEquiv p.2)) ⁻¹' B := by
    ext p
    simp [phaseShiftedEvent, phiJK_apply, B, mem_inter_iff, mem_preimage, mem_prod]
  rw [hpre, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_prod,
    closedBall_unitAddCircle_measure hbj1, closedBall_unitAddCircle_measure hbk1,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- Real pairwise product-measure independence for phase-shifted events in `(x, α) ∈ [0, 1)²`:
for every map `f : [0, 1) → [0, 1)`, every `y ∈ [0, 1)`, every `j < k`, and `0 ≤ b j, b k ≤ 1 / 2`,
`(lebesgueIco.prod lebesgueIco).real (E_j(y) ∩ E_k(y)) = 4 * b j * b k`. -/
theorem measureReal_phaseShiftedEvent_inter (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1) {j k : ℕ} (hjk : j < k)
    (hbj0 : 0 ≤ b j) (hbj1 : b j ≤ 1 / 2) (hbk0 : 0 ≤ b k) (hbk1 : b k ≤ 1 / 2) :
    (lebesgueIco.prod lebesgueIco).real (phaseShiftedEvent f b y j ∩ phaseShiftedEvent f b y k) =
      4 * b j * b k := by
  rw [Measure.real, measure_phaseShiftedEvent_inter_ennreal f b y hjk hbj0 hbj1 hbk1,
    ENNReal.toReal_ofReal (by positivity)]

/-- Pairwise product-measure independence for phase-shifted events in `(x, α) ∈ [0, 1)²`:
for every map `f : [0, 1) → [0, 1)`, every `y ∈ [0, 1)`, every `j < k`, and `0 ≤ b j, b k ≤ 1 / 2`,
`(lebesgueIco.prod lebesgueIco) (E_j(y) ∩ E_k(y)) = ENNReal.ofReal (4 * b j * b k)`. -/
theorem measure_phaseShiftedEvent_inter (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (b : ℕ → ℝ) (y : Set.Ico (0 : ℝ) 1) {j k : ℕ} (hjk : j < k)
    (hbj0 : 0 ≤ b j) (hbj1 : b j ≤ 1 / 2) (hbk0 : 0 ≤ b k) (hbk1 : b k ≤ 1 / 2) :
    (lebesgueIco.prod lebesgueIco) (phaseShiftedEvent f b y j ∩ phaseShiftedEvent f b y k) =
      ENNReal.ofReal (4 * b j * b k) := by
  have hne : (lebesgueIco.prod lebesgueIco)
      (phaseShiftedEvent f b y j ∩ phaseShiftedEvent f b y k) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def,
    measureReal_phaseShiftedEvent_inter f b y hjk hbj0 hbj1 hbk0 hbk1]

private lemma subseq_not_summable_of_antitone {b' : ℕ → ℝ}
    (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') {t : ℕ} (ht : 1 ≤ t) (N₀ : ℕ) :
    ¬ Summable (fun n ↦ b' (t * (n + N₀))) := by
  intro hsum
  have hsum_all : Summable (fun k ↦ b' (t * k)) := (summable_nat_add_iff N₀).mp hsum
  have hsum_grouped : Summable (fun k ↦ (t : ℝ) * b' (t * k)) :=
    hsum_all.mul_left (t : ℝ)
  have hpartial : ∀ K : ℕ, ∑ m ∈ Finset.Ico t (t + K), b' m ≤
      ∑ k ∈ Finset.range (K + 2), (t : ℝ) * b' (t * (k + 1)) := fun K ↦ by
    have hsub_fin : Finset.Ico t (t + K) ⊆
        (Finset.range (K + 1)).biUnion fun q ↦ Finset.Ico (t * (q + 1)) (t * (q + 2)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_biUnion]
      refine ⟨m / t - 1, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ?_⟩
      · have h1 : m / t ≤ (t + K) / t := Nat.div_le_div_right hm.2.le
        have h2 : (t + K) / t ≤ K + 1 := by
          rw [Nat.add_div_left _ ht]
          exact Nat.add_le_add_right (Nat.div_le_self K t) 1
        omega
      · have h1 : 1 ≤ m / t := Nat.div_pos hm.1 ht
        have h2 : t * (m / t - 1 + 1) = t * (m / t) := by congr 1; omega
        have h3 : m / t - 1 + 2 = m / t + 1 := by omega
        rw [h2, h3]
        refine ⟨Nat.mul_div_le m t, ?_⟩
        have := Nat.lt_mul_div_succ m ht
        omega
    have hsum_le1 : ∑ m ∈ Finset.Ico t (t + K), b' m ≤
        ∑ q ∈ Finset.range (K + 1), ∑ m ∈ Finset.Ico (t * (q + 1)) (t * (q + 2)), b' m := by
      have hnonneg : ∀ m ∈ (Finset.range (K + 1)).biUnion
          (fun q ↦ Finset.Ico (t * (q + 1)) (t * (q + 2))), 0 ≤ b' m := fun m hm ↦ by
        rw [Finset.mem_biUnion] at hm
        rcases hm with ⟨q, _, hmq⟩
        have hm1 : t * (q + 1) ≤ m := (Finset.mem_Ico.mp hmq).1
        have h1mul : 1 ≤ t * (q + 1) := by nlinarith
        exact (hb'_pos m (le_trans h1mul hm1)).le
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun m hm _ ↦ hnonneg m hm)).trans ?_
      rw [Finset.sum_biUnion]
      intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      rw [Finset.mem_Ico] at hm₁ hm₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : t * (q₁ + 2) ≤ t * (q₂ + 1) := Nat.mul_le_mul_left t (by omega)
        omega
      · have : t * (q₂ + 2) ≤ t * (q₁ + 1) := Nat.mul_le_mul_left t (by omega)
        omega
    have hblock : ∀ q ∈ Finset.range (K + 1),
        ∑ m ∈ Finset.Ico (t * (q + 1)) (t * (q + 2)), b' m ≤ (t : ℝ) * b' (t * (q + 1)) := by
      intro q _
      have hle_pt : ∀ m ∈ Finset.Ico (t * (q + 1)) (t * (q + 2)), b' m ≤ b' (t * (q + 1)) := by
        intro m hm
        have hm1 : t * (q + 1) ≤ m := (Finset.mem_Ico.mp hm).1
        have hge1 : 1 ≤ t * (q + 1) := by nlinarith
        exact hb'_anti hge1 (hge1.trans hm1) hm1
      calc ∑ m ∈ Finset.Ico (t * (q + 1)) (t * (q + 2)), b' m
          ≤ ∑ _m ∈ Finset.Ico (t * (q + 1)) (t * (q + 2)), b' (t * (q + 1)) :=
            Finset.sum_le_sum hle_pt
        _ = ((Finset.Ico (t * (q + 1)) (t * (q + 2))).card : ℝ) * b' (t * (q + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (t : ℝ) * b' (t * (q + 1)) := by
            congr 1
            rw [Nat.card_Ico]
            have heq : t * (q + 2) - t * (q + 1) = t := by
              have : t * (q + 2) = t * (q + 1) + t := by ring
              omega
            exact_mod_cast heq
    have h1 := hsum_le1.trans (Finset.sum_le_sum hblock)
    have h2 : ∑ q ∈ Finset.range (K + 1), (t : ℝ) * b' (t * (q + 1)) ≤
        ∑ k ∈ Finset.range (K + 2), (t : ℝ) * b' (t * (k + 1)) := by
      conv_rhs => rw [show K + 2 = (K + 1) + 1 by rfl, Finset.sum_range_succ]
      have hnn : 0 ≤ (t : ℝ) * b' (t * (K + 1 + 1)) := by
        have hpos : 0 < b' (t * (K + 1 + 1)) := hb'_pos _ (by nlinarith)
        positivity
      linarith
    exact h1.trans h2
  have hbd_all : ∃ C : ℝ, ∀ K : ℕ, ∑ m ∈ Finset.Ico t (t + K), b' m ≤ C := by
    have hsum1 : Summable (fun k ↦ (t : ℝ) * b' (t * (k + 1))) :=
      (summable_nat_add_iff 1).mpr hsum_grouped
    refine ⟨∑' k, (t : ℝ) * b' (t * (k + 1)), fun K ↦ (hpartial K).trans ?_⟩
    exact hsum1.sum_le_tsum (Finset.range (K + 2)) (fun k _ ↦ by
      have := (hb'_pos (t * (k + 1)) (by nlinarith)).le
      positivity)
  rcases hbd_all with ⟨C, hC⟩
  have hsum_shift : Summable (fun K ↦ b' (K + t)) := by
    refine summable_of_sum_range_le (c := C) (fun K ↦ (hb'_pos _ (by omega)).le) fun K ↦ ?_
    have hshift : ∑ k ∈ Finset.range K, b' (k + t) = ∑ m ∈ Finset.Ico t (t + K), b' m := by
      refine Finset.sum_bij (fun k _ ↦ k + t) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · intro a _ b _ hab; omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨m - t, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hshift]
    exact hC K
  exact hb'_div ((summable_nat_add_iff t).mp hsum_shift)

private lemma bonferroni_two_le_biUnion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet (E n)) (I : Finset ℕ) :
    (∑ n ∈ I, μ.real (E n)) - ∑ p ∈ I.product I with p.1 < p.2, μ.real (E p.1 ∩ E p.2) ≤
      μ.real (⋃ n ∈ I, E n) := by
  classical
  have hU_meas : MeasurableSet (⋃ n ∈ I, E n) := Finset.measurableSet_biUnion I fun n _ ↦ hEm n
  let Sfn : Ω → ℝ := fun ω ↦ ∑ n ∈ I, (E n).indicator (1 : Ω → ℝ) ω
  let Pfn : Ω → ℝ :=
    fun ω ↦ ∑ p ∈ I.product I with p.1 < p.2, (E p.1 ∩ E p.2).indicator (1 : Ω → ℝ) ω
  let χ : Ω → ℝ := (⋃ n ∈ I, E n).indicator (1 : Ω → ℝ)
  have hpt : ∀ ω, Sfn ω - Pfn ω ≤ χ ω := fun ω ↦ by
    let J : Finset ℕ := I.filter (fun n ↦ ω ∈ E n)
    by_cases hJ : J.Nonempty
    · have hωU : ω ∈ ⋃ n ∈ I, E n := by
        obtain ⟨n, hn⟩ := hJ
        rw [Finset.mem_filter] at hn
        exact mem_biUnion hn.1 hn.2
      have hχ1 : χ ω = 1 := Set.indicator_of_mem hωU _
      have hS_eq : Sfn ω = (J.card : ℝ) := by
        simp only [Sfn, J, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases h : ω ∈ E n <;> simp [h]
      have hP_ge : (J.card : ℝ) - 1 ≤ Pfn ω := by
        rcases hJ with ⟨n₀, hn₀J⟩
        have hn₀ := hn₀J
        rw [Finset.mem_filter] at hn₀
        have hsub_P : (J.erase n₀).image (fun n ↦ if n < n₀ then (n, n₀) else (n₀, n)) ⊆
            (I.product I).filter (fun p ↦ p.1 < p.2 ∧ ω ∈ E p.1 ∩ E p.2) := by
          intro p hp
          rw [Finset.mem_image] at hp
          rcases hp with ⟨n, hn, rfl⟩
          have hne : n ≠ n₀ := (Finset.mem_erase.mp hn).1
          have hnJ : n ∈ J := (Finset.mem_erase.mp hn).2
          rw [Finset.mem_filter] at hnJ
          simp only [Finset.mem_filter]
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · simp [hlt, hnJ.1, hn₀.1, hnJ.2, hn₀.2]
          · simp [not_lt.mpr hlt.le, hlt, hnJ.1, hn₀.1, hnJ.2, hn₀.2]
        have hinj : Set.InjOn (fun n ↦ if n < n₀ then (n, n₀) else (n₀, n)) ↑(J.erase n₀) := by
          intro a ha b hb hab
          have ha' : a ≠ n₀ := (Finset.mem_erase.mp ha).1
          have hb' : b ≠ n₀ := (Finset.mem_erase.mp hb).1
          by_cases ha_lt : a < n₀ <;> by_cases hb_lt : b < n₀
          · simp only [ha_lt, hb_lt, ↓reduceIte, Prod.mk.injEq] at hab; exact hab.1
          · simp only [ha_lt, hb_lt, ↓reduceIte, Prod.mk.injEq] at hab
            exact absurd hab.1 ha'
          · simp only [ha_lt, hb_lt, ↓reduceIte, Prod.mk.injEq] at hab
            exact absurd hab.1.symm hb'
          · simp only [ha_lt, hb_lt, ↓reduceIte, Prod.mk.injEq] at hab; exact hab.2
        have hcard : (J.erase n₀).card ≤
            ((I.product I).filter (fun p ↦ p.1 < p.2 ∧ ω ∈ E p.1 ∩ E p.2)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub_P
        have hP_card : Pfn ω =
            (((I.product I).filter (fun p ↦ p.1 < p.2 ∧ ω ∈ E p.1 ∩ E p.2)).card : ℝ) := by
          simp only [Pfn, Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases h1 : p.1 < p.2 <;> by_cases h2 : ω ∈ E p.1 ∩ E p.2 <;> simp [h1, h2]
        rw [hP_card]
        have hcard_er : J.card - 1 = (J.erase n₀).card := (Finset.card_erase_of_mem hn₀J).symm
        have h1 : 1 ≤ J.card := Finset.card_pos.mpr ⟨n₀, hn₀J⟩
        have hleR : ((J.erase n₀).card : ℝ) ≤
            (((I.product I).filter (fun p ↦ p.1 < p.2 ∧ ω ∈ E p.1 ∩ E p.2)).card : ℝ) :=
          Nat.cast_le.mpr hcard
        rw [← hcard_er, Nat.cast_sub h1, Nat.cast_one] at hleR
        exact hleR
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      have hS0 : Sfn ω = 0 := Finset.sum_eq_zero fun n hn ↦ by
        have hnot : ω ∉ E n := fun hmem ↦ by
          have : n ∈ J := Finset.mem_filter.mpr ⟨hn, hmem⟩
          rw [hJ] at this
          simp at this
        simp [hnot]
      have hP0 : Pfn ω = 0 := Finset.sum_eq_zero fun p hp ↦ by
        have hpI : p.1 ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hnot : ω ∉ E p.1 ∩ E p.2 := fun hmem ↦ by
          have : p.1 ∈ J := Finset.mem_filter.mpr ⟨hpI, hmem.1⟩
          rw [hJ] at this
          simp at this
        simp [hnot]
      have hχ0 : 0 ≤ χ ω := indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      linarith
  have hS_int : Integrable Sfn μ :=
    integrable_finsetSum I fun n _ ↦ (integrable_const (1 : ℝ)).indicator (hEm n)
  have hP_int : Integrable Pfn μ :=
    integrable_finsetSum _ fun p _ ↦
      (integrable_const (1 : ℝ)).indicator ((hEm p.1).inter (hEm p.2))
  have hχ_int : Integrable χ μ := (integrable_const (1 : ℝ)).indicator hU_meas
  have hint := integral_mono (hS_int.sub hP_int) hχ_int hpt
  rw [show ∫ x, (Sfn - Pfn) x ∂μ = ∫ x, Sfn x ∂μ - ∫ x, Pfn x ∂μ from
    integral_sub hS_int hP_int] at hint
  have hS_val : ∫ ω, Sfn ω ∂μ = ∑ n ∈ I, μ.real (E n) := by
    rw [integral_finsetSum I (f := fun n ω ↦ (E n).indicator (1 : Ω → ℝ) ω)
      fun n _ ↦ (integrable_const (1 : ℝ)).indicator (hEm n)]
    exact Finset.sum_congr rfl fun n _ ↦ integral_indicator_one (hEm n)
  have hP_val : ∫ ω, Pfn ω ∂μ =
      ∑ p ∈ I.product I with p.1 < p.2, μ.real (E p.1 ∩ E p.2) := by
    rw [integral_finsetSum ((I.product I).filter (fun p ↦ p.1 < p.2))
      (f := fun p ω ↦ (E p.1 ∩ E p.2).indicator (1 : Ω → ℝ) ω)
      fun p _ ↦ (integrable_const (1 : ℝ)).indicator ((hEm p.1).inter (hEm p.2))]
    exact Finset.sum_congr rfl fun p _ ↦ integral_indicator_one ((hEm p.1).inter (hEm p.2))
  have hχ_val : ∫ ω, χ ω ∂μ = μ.real (⋃ n ∈ I, E n) := integral_indicator_one hU_meas
  rwa [hS_val, hP_val, hχ_val] at hint

/-- Generic Bonferroni union lower bound `15 / 64 > 1 / 8` along arithmetic subsequences `t * n`
for pairwise-independent-in-measure events with measures `2 * b' n < 1 / (8 * n)`. -/
lemma exists_biUnion_measure_ge_fifteen_sixtyfourths {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet (E n))
    {b' : ℕ → ℝ} (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)))
    (hE_meas : ∀ n ≥ 1, μ (E n) = ENNReal.ofReal (2 * b' n))
    (hE_inter : ∀ j k, 1 ≤ j → j < k → μ (E j ∩ E k) = ENNReal.ofReal (4 * b' j * b' k))
    {t : ℕ} (ht : 1 ≤ t) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ N ≥ N₀, (15 / 64 : ℝ) ≤ μ.real (⋃ n ∈ Finset.Icc N₀ N, E (t * n)) := by
  have hdiv_sub := subseq_not_summable_of_antitone hb'_anti hb'_pos hb'_div ht N₀
  let s : ℕ → ℝ := fun m ↦ 2 * ∑ n ∈ Finset.Ico N₀ (N₀ + m), b' (t * n)
  have hs0 : s 0 = 0 := by simp [s]
  have hs_step : ∀ m : ℕ, s (m + 1) - s m < 1 / 8 := fun m ↦ by
    have heq : s (m + 1) - s m = 2 * b' (t * (N₀ + m)) := by
      simp only [s]
      have hle : N₀ ≤ N₀ + m := by omega
      rw [show N₀ + (m + 1) = (N₀ + m) + 1 by omega, Finset.sum_Ico_succ_top hle]
      ring
    rw [heq]
    have hge1 : 1 ≤ t * (N₀ + m) := by nlinarith
    have hlt := hb'_lt (t * (N₀ + m)) hge1
    have h16 : (1 : ℝ) ≤ (t * (N₀ + m) : ℕ) := by exact_mod_cast hge1
    calc 2 * b' (t * (N₀ + m))
        < 2 * (1 / (16 * ((t * (N₀ + m) : ℕ) : ℝ))) := by linarith
      _ ≤ 2 * (1 / (16 * 1)) := by gcongr
      _ = 1 / 8 := by norm_num
  have hs_unb : ∃ m : ℕ, 3 / 8 < s m := by
    by_contra hbd
    push Not at hbd
    apply hdiv_sub
    refine summable_of_sum_range_le (c := 3 / 16)
      (fun n ↦ (hb'_pos _ (by nlinarith)).le) fun m ↦ ?_
    have hshift : ∑ n ∈ Finset.range m, b' (t * (n + N₀)) =
        ∑ n ∈ Finset.Ico N₀ (N₀ + m), b' (t * n) := by
      refine Finset.sum_bij (fun n _ ↦ n + N₀) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega
      · intro a _ b _ hab; omega
      · intro n hn
        rw [Finset.mem_Ico] at hn
        exact ⟨n - N₀, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _; rfl
    rw [hshift]
    have hm := hbd m
    simp only [s] at hm
    linarith
  have hex_win : ∃ m : ℕ, 3 / 8 < s m ∧ s m < 1 / 2 := by
    classical
    let m₁ := Nat.find hs_unb
    have hm₁_gt : 3 / 8 < s m₁ := Nat.find_spec hs_unb
    have hm₁_pos : 0 < m₁ := by
      by_contra h0
      have hz : m₁ = 0 := by omega
      rw [hz, hs0] at hm₁_gt
      norm_num at hm₁_gt
    have hm₁_prev : s (m₁ - 1) ≤ 3 / 8 := not_lt.mp (Nat.find_min hs_unb (by omega))
    have hstep := hs_step (m₁ - 1)
    rw [Nat.sub_add_cancel hm₁_pos] at hstep
    exact ⟨m₁, hm₁_gt, by linarith⟩
  obtain ⟨m, hm_gt, hm_lt⟩ := hex_win
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hz : m = 0 := by omega
    rw [hz, hs0] at hm_gt
    norm_num at hm_gt
  let N : ℕ := N₀ + m - 1
  have hN_ge : N₀ ≤ N := by omega
  have hIcc : Finset.Icc N₀ N = Finset.Ico N₀ (N₀ + m) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  refine ⟨N, hN_ge, ?_⟩
  let I : Finset ℕ := Finset.Icc N₀ N
  let Et : ℕ → Set Ω := fun n ↦ E (t * n)
  have hEt_meas : ∀ n ∈ I, μ.real (Et n) = 2 * b' (t * n) := fun n hn ↦ by
    have hn1 : 1 ≤ t * n := by have := hN₀.trans (Finset.mem_Icc.mp hn).1; nlinarith
    have hb0 : 0 ≤ b' (t * n) := (hb'_pos _ hn1).le
    rw [Measure.real, hE_meas (t * n) hn1, ENNReal.toReal_ofReal (by linarith)]
  have hInd : ∀ j k, j < k → j ∈ I → k ∈ I →
      μ (Et j ∩ Et k) = μ (Et j) * μ (Et k) := fun j k hjk hj hk ↦ by
    have hj1 : 1 ≤ t * j := by have := hN₀.trans (Finset.mem_Icc.mp hj).1; nlinarith
    have hk1 : 1 ≤ t * k := by have := hN₀.trans (Finset.mem_Icc.mp hk).1; nlinarith
    have hbj0 : 0 ≤ b' (t * j) := (hb'_pos _ hj1).le
    have hbk0 : 0 ≤ b' (t * k) := (hb'_pos _ hk1).le
    have htjk : t * j < t * k := Nat.mul_lt_mul_of_pos_left hjk ht
    rw [show Et j ∩ Et k = E (t * j) ∩ E (t * k) from rfl, hE_inter _ _ hj1 htjk,
      hE_meas (t * j) hj1, hE_meas (t * k) hk1, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hbonf := bonferroni_two_le_biUnion (μ := μ) (fun n ↦ hEm (t * n)) I
  have hsum_eq : ∑ n ∈ I, μ.real (Et n) = s m := by
    calc ∑ n ∈ I, μ.real (Et n)
        = ∑ n ∈ I, 2 * b' (t * n) := Finset.sum_congr rfl hEt_meas
      _ = 2 * ∑ n ∈ Finset.Ico N₀ (N₀ + m), b' (t * n) := by
          rw [← hIcc, Finset.mul_sum]
      _ = s m := rfl
  have hpair_le : ∑ p ∈ I.product I with p.1 < p.2, μ.real (Et p.1 ∩ Et p.2) ≤ (s m) ^ 2 := by
    have hprod_eq : ∀ p ∈ (I.product I).filter (fun p ↦ p.1 < p.2),
        μ.real (Et p.1 ∩ Et p.2) = μ.real (Et p.1) * μ.real (Et p.2) := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      have hp1 : p.1 ∈ I ∧ p.2 ∈ I := Finset.mem_product.mp hp.1
      rw [Measure.real, hInd p.1 p.2 hp.2 hp1.1 hp1.2, ENNReal.toReal_mul]
      rfl
    calc ∑ p ∈ I.product I with p.1 < p.2, μ.real (Et p.1 ∩ Et p.2)
        = ∑ p ∈ I.product I with p.1 < p.2, μ.real (Et p.1) * μ.real (Et p.2) :=
          Finset.sum_congr rfl hprod_eq
      _ ≤ ∑ p ∈ I.product I, μ.real (Et p.1) * μ.real (Et p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
      _ = (∑ n ∈ I, μ.real (Et n)) ^ 2 := by
          change ∑ p ∈ I ×ˢ I, μ.real (Et p.1) * μ.real (Et p.2) = _
          rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      _ = (s m) ^ 2 := by rw [hsum_eq]
  have h15 : (15 / 64 : ℝ) ≤ s m - (s m) ^ 2 := by nlinarith
  have hle_U : s m - (s m) ^ 2 ≤ μ.real (⋃ n ∈ I, Et n) := by linarith
  exact h15.trans hle_U

private lemma exists_biUnion_measure_gt_one_eighth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet (E n)) {b' : ℕ → ℝ}
    (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)))
    (hE_meas : ∀ n ≥ 1, μ (E n) = ENNReal.ofReal (2 * b' n))
    (hE_inter : ∀ j k, 1 ≤ j → j < k → μ (E j ∩ E k) = ENNReal.ofReal (4 * b' j * b' k))
    {t : ℕ} (ht : 1 ≤ t) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ N ≥ N₀, (1 / 8 : ℝ) < μ.real (⋃ n ∈ Finset.Icc N₀ N, E (t * n)) := by
  obtain ⟨N, hN, hge⟩ := exists_biUnion_measure_ge_fifteen_sixtyfourths hEm hb'_anti hb'_pos
    hb'_div hb'_lt hE_meas hE_inter ht hN₀
  exact ⟨N, hN, (by norm_num : (1 / 8 : ℝ) < 15 / 64).trans_le hge⟩

private lemma b_le_half_of_lt_16n {b' : ℕ → ℝ} (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) : b' n ≤ 1 / 2 := by
  have h16 := hb'_lt n hn
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle16 : 16 ≤ 16 * (n : ℝ) := by linarith
  linarith [show (1 : ℝ) / (16 * (n : ℝ)) ≤ 1 / 16 by gcongr]

/-- For any map `f : [0, 1) → [0, 1)`, target point `y ∈ [0, 1)`, step `t ≥ 1`, index
`N₀ ≥ 1`, and antitone positive divergent sequence `b'` with `b' n < 1 / (16 * n)`, there exists
`N ≥ N₀` such that the finite union `⋃ n ∈ Icc N₀ N, phaseShiftedEvent f b' y (t * n)` has
product measure strictly greater than `1 / 8`. -/
theorem exists_union_phaseShiftedEvent_measure_gt_one_eighth
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) {b' : ℕ → ℝ}
    (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)))
    (y : Set.Ico (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ N ≥ N₀, (1 / 8 : ℝ) <
      (lebesgueIco.prod lebesgueIco).real
        (⋃ n ∈ Finset.Icc N₀ N, phaseShiftedEvent f b' y (t * n)) :=
  exists_biUnion_measure_gt_one_eighth (measurableSet_phaseShiftedEvent f b' y)
    hb'_anti hb'_pos hb'_div hb'_lt
    (fun n hn ↦ measure_phaseShiftedEvent f b' y n (hb'_pos n hn).le
      (b_le_half_of_lt_16n hb'_lt hn))
    (fun j k hj hjk ↦ measure_phaseShiftedEvent_inter f b' y hjk
      (hb'_pos j hj).le (b_le_half_of_lt_16n hb'_lt hj)
      (hb'_pos k (hj.trans hjk.le)).le (b_le_half_of_lt_16n hb'_lt (hj.trans hjk.le)))
    ht hN₀

/-- Quantitative `15 / 64 > 1 / 8` uniform lower bound for finite unions of phase-shifted events
along arithmetic subsequences `t * n`. -/
theorem exists_union_phaseShiftedEvent_measure_ge_fifteen_sixtyfourths
    (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) {b' : ℕ → ℝ}
    (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)))
    (y : Set.Ico (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ N ≥ N₀, (15 / 64 : ℝ) ≤
      (lebesgueIco.prod lebesgueIco).real
        (⋃ n ∈ Finset.Icc N₀ N, phaseShiftedEvent f b' y (t * n)) :=
  exists_biUnion_measure_ge_fifteen_sixtyfourths (measurableSet_phaseShiftedEvent f b' y)
    hb'_anti hb'_pos hb'_div hb'_lt
    (fun n hn ↦ measure_phaseShiftedEvent f b' y n (hb'_pos n hn).le
      (b_le_half_of_lt_16n hb'_lt hn))
    (fun j k hj hjk ↦ measure_phaseShiftedEvent_inter f b' y hjk
      (hb'_pos j hj).le (b_le_half_of_lt_16n hb'_lt hj)
      (hb'_pos k (hj.trans hjk.le)).le (b_le_half_of_lt_16n hb'_lt (hj.trans hjk.le)))
    ht hN₀

private lemma measure_Vset_inter_rotAlpha_ennreal (β : ℝ) (b : ℕ → ℝ) {j k : ℕ} (hjk : j < k)
    (hbj0 : 0 ≤ b j) (hbj1 : b j ≤ 1 / 2) (hbk1 : b k ≤ 1 / 2) :
    volume (unitSquare ∩ Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k) =
      ENNReal.ofReal (4 * b j * b k) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hinter_eq : unitSquare ∩ Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k =
      unitSquare ∩ (Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k) := by
    ext p; simp only [mem_inter_iff]; tauto
  have hE1 : MeasurableSet (Vset (rotAlpha β) b j) :=
    measurableSet_Vset (measurable_rotAlpha β) b j
  have hE2 : MeasurableSet (Vset (rotAlpha β) b k) :=
    measurableSet_Vset (measurable_rotAlpha β) b k
  rw [hinter_eq, volume_unitSquare_inter_eq_lebesgueIco_prod (hE1.inter hE2)]
  have hrot_iter : ∀ n (y : Set.Ico (0 : ℝ) 1),
      icoUnitCircleEquiv ((rotAlpha β)^[n] y) = icoUnitCircleEquiv y + n • (β : UnitAddCircle) := by
    intro n y
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', icoUnitCircleEquiv_rotAlpha, ih, succ_nsmul']
      abel
  let Φ : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 → UnitAddCircle × UnitAddCircle :=
    fun p ↦ phiJK j k (icoUnitCircleEquiv p.2, (β : UnitAddCircle) - icoUnitCircleEquiv p.1)
  have hmp_neg : MeasurePreserving (fun α : UnitAddCircle ↦ (β : UnitAddCircle) - α)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
    rw [hhaar]
    have hinv : MeasurePreserving (fun α : UnitAddCircle ↦ -α) volume volume :=
      Measure.measurePreserving_neg volume
    have hadd : MeasurePreserving (fun α : UnitAddCircle ↦ (β : UnitAddCircle) + α) volume volume :=
      measurePreserving_add_left volume (β : UnitAddCircle)
    have hcomp : (fun α : UnitAddCircle ↦ (β : UnitAddCircle) - α) =
        (fun α : UnitAddCircle ↦ (β : UnitAddCircle) + α) ∘ (fun α : UnitAddCircle ↦ -α) := by
      ext α; simp [sub_eq_add_neg]
    rw [hcomp]
    exact hadd.comp hinv
  have hmp_swap : MeasurePreserving
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        (icoUnitCircleEquiv p.2, (β : UnitAddCircle) - icoUnitCircleEquiv p.1))
      (lebesgueIco.prod lebesgueIco) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    have h1 : MeasurePreserving
        (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.2, p.1))
        (lebesgueIco.prod lebesgueIco) (lebesgueIco.prod lebesgueIco) :=
      Measure.measurePreserving_swap
    have h2 : MeasurePreserving
        (fun q : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
          (icoUnitCircleEquiv q.1, (β : UnitAddCircle) - icoUnitCircleEquiv q.2))
        (lebesgueIco.prod lebesgueIco) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
      measurePreserving_icoUnitCircleEquiv.prod (hmp_neg.comp measurePreserving_icoUnitCircleEquiv)
    exact h2.comp h1
  have hmp_Φ : MeasurePreserving Φ
      (lebesgueIco.prod lebesgueIco) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (measurePreserving_phiJK hjk).comp hmp_swap
  let B := Metric.closedBall (0 : UnitAddCircle) (b j) ×ˢ
    Metric.closedBall (0 : UnitAddCircle) (b k)
  have hB : MeasurableSet B := measurableSet_closedBall.prod measurableSet_closedBall
  have hpre_eq :
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.1.1, p.2.1)) ⁻¹'
        (unitSquare ∩ (Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k)) =
      Φ ⁻¹' B := by
    ext ⟨α, y⟩
    have hj := Set.ext_iff.mp
      (preimage_unitSquare_inter_Vset_eq (f := rotAlpha β) (b := b) j) (α, y)
    have hk := Set.ext_iff.mp
      (preimage_unitSquare_inter_Vset_eq (f := rotAlpha β) (b := b) k) (α, y)
    simp only [mem_preimage, mem_inter_iff, unitSquare, mem_prod, mem_ofPred_eq] at hj hk ⊢
    constructor
    · rintro ⟨⟨hα, hy⟩, hVj, hVk⟩
      have h1 : j • icoUnitCircleEquiv α ∈
          Metric.closedBall (icoUnitCircleEquiv ((rotAlpha β)^[j] y)) (b j) :=
        hj.mp ⟨⟨hα, hy⟩, hVj⟩
      have h2 : k • icoUnitCircleEquiv α ∈
          Metric.closedBall (icoUnitCircleEquiv ((rotAlpha β)^[k] y)) (b k) :=
        hk.mp ⟨⟨hα, hy⟩, hVk⟩
      rw [Metric.mem_closedBall, dist_eq_norm, hrot_iter] at h1 h2
      refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_zero_right]
      · have heq : (Φ (α, y)).1 = -(j • icoUnitCircleEquiv α -
            (icoUnitCircleEquiv y + j • (β : UnitAddCircle))) := by
          simp only [Φ, phiJK_apply, smul_sub]
          abel
        rw [heq, norm_neg]
        exact h1
      · have heq : (Φ (α, y)).2 = -(k • icoUnitCircleEquiv α -
            (icoUnitCircleEquiv y + k • (β : UnitAddCircle))) := by
          simp only [Φ, phiJK_apply, smul_sub]
          abel
        rw [heq, norm_neg]
        exact h2
    · rintro ⟨h1, h2⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
      have h1' : j • icoUnitCircleEquiv α ∈
          Metric.closedBall (icoUnitCircleEquiv ((rotAlpha β)^[j] y)) (b j) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hrot_iter]
        have heq : j • icoUnitCircleEquiv α - (icoUnitCircleEquiv y + j • (β : UnitAddCircle)) =
            -(Φ (α, y)).1 := by
          simp only [Φ, phiJK_apply, smul_sub]
          abel
        simpa [heq, norm_neg] using h1
      have h2' : k • icoUnitCircleEquiv α ∈
          Metric.closedBall (icoUnitCircleEquiv ((rotAlpha β)^[k] y)) (b k) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hrot_iter]
        have heq : k • icoUnitCircleEquiv α - (icoUnitCircleEquiv y + k • (β : UnitAddCircle)) =
            -(Φ (α, y)).2 := by
          simp only [Φ, phiJK_apply, smul_sub]
          abel
        simpa [heq, norm_neg] using h2
      have m1 := hj.mpr h1'
      have m2 := hk.mpr h2'
      exact ⟨m1.1, m1.2, m2.2⟩
  rw [hpre_eq, hmp_Φ.measure_preimage hB.nullMeasurableSet, Measure.prod_prod,
    closedBall_unitAddCircle_measure hbj1, closedBall_unitAddCircle_measure hbk1,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- Real pairwise intersection area for any interval rotation `rotAlpha β` on `[0, 1)`:
for `j < k` and `0 ≤ b j, b k ≤ 1 / 2`,
`volume.real (unitSquare ∩ Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k) = 4 * b j * b k`. -/
theorem measureReal_Vset_inter_rotAlpha (β : ℝ) (b : ℕ → ℝ) {j k : ℕ} (hjk : j < k)
    (hbj0 : 0 ≤ b j) (hbj1 : b j ≤ 1 / 2) (hbk0 : 0 ≤ b k) (hbk1 : b k ≤ 1 / 2) :
    volume.real (unitSquare ∩ Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k) =
      4 * b j * b k := by
  rw [Measure.real, measure_Vset_inter_rotAlpha_ennreal β b hjk hbj0 hbj1 hbk1,
    ENNReal.toReal_ofReal (by positivity)]

/-- Pairwise intersection area for any interval rotation `rotAlpha β` on `[0, 1)`:
for `j < k` and `0 ≤ b j, b k ≤ 1 / 2`,
`volume (unitSquare ∩ Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k)` equals
`ENNReal.ofReal (4 * b j * b k)`. -/
theorem measure_Vset_inter_rotAlpha (β : ℝ) (b : ℕ → ℝ) {j k : ℕ} (hjk : j < k)
    (hbj0 : 0 ≤ b j) (hbj1 : b j ≤ 1 / 2) (hbk0 : 0 ≤ b k) (hbk1 : b k ≤ 1 / 2) :
    volume (unitSquare ∩ Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k) =
      ENNReal.ofReal (4 * b j * b k) := by
  have hne : volume (unitSquare ∩ Vset (rotAlpha β) b j ∩ Vset (rotAlpha β) b k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_left.trans inter_subset_left))
    change (volume.prod volume) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) ≠ ⊤
    simp [Measure.prod_prod]
  rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def,
    measureReal_Vset_inter_rotAlpha β b hjk hbj0 hbj1 hbk0 hbk1]

/-- For any interval rotation `rotAlpha β` on `[0, 1)`, any `t ≥ 1`, any `N₀ ≥ 1`, and any
antitone positive divergent sequence `b'` with `b' n < 1 / (16 * n)`, there exists `N ≥ N₀`
such that `volume.real (unitSquare ∩ ⋃ n ∈ Icc N₀ N, Vset (rotAlpha β) b' (t * n)) > 1 / 8`. -/
theorem exists_union_Vset_rotAlpha_measure_gt_one_eighth (β : ℝ) {b' : ℕ → ℝ}
    (hb'_anti : AntitoneOn b' (Set.Ici 1)) (hb'_pos : ∀ n ≥ 1, 0 < b' n)
    (hb'_div : ¬ Summable b') (hb'_lt : ∀ n ≥ 1, b' n < 1 / (16 * (n : ℝ)))
    {t : ℕ} (ht : 1 ≤ t) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ N ≥ N₀, (1 / 8 : ℝ) <
      volume.real (unitSquare ∩ ⋃ n ∈ Finset.Icc N₀ N, Vset (rotAlpha β) b' (t * n)) := by
  let E : ℕ → Set (Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) := fun n ↦
    (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.1.1, p.2.1)) ⁻¹'
      (unitSquare ∩ Vset (rotAlpha β) b' n)
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_unitSquare.inter (measurableSet_Vset (measurable_rotAlpha β) b' n)).preimage
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd))
  have hE_meas : ∀ n ≥ 1, (lebesgueIco.prod lebesgueIco) (E n) = ENNReal.ofReal (2 * b' n) := by
    intro n hn
    rw [← volume_unitSquare_inter_eq_lebesgueIco_prod
      (measurableSet_Vset (measurable_rotAlpha β) b' n)]
    exact measure_unitSquare_inter_Vset (measurePreserving_rotAlpha β) b' hn
      (hb'_pos n hn).le (b_le_half_of_lt_16n hb'_lt hn)
  have hE_inter : ∀ j k, 1 ≤ j → j < k →
      (lebesgueIco.prod lebesgueIco) (E j ∩ E k) = ENNReal.ofReal (4 * b' j * b' k) := by
    intro j k hj hjk
    have hpre_jk : E j ∩ E k =
        (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.1.1, p.2.1)) ⁻¹'
          (unitSquare ∩ (Vset (rotAlpha β) b' j ∩ Vset (rotAlpha β) b' k)) := by
      ext p; simp only [E, mem_inter_iff, mem_preimage]; tauto
    rw [hpre_jk, ← volume_unitSquare_inter_eq_lebesgueIco_prod
      ((measurableSet_Vset (measurable_rotAlpha β) b' j).inter
        (measurableSet_Vset (measurable_rotAlpha β) b' k))]
    have heq_ass : unitSquare ∩ (Vset (rotAlpha β) b' j ∩ Vset (rotAlpha β) b' k) =
        unitSquare ∩ Vset (rotAlpha β) b' j ∩ Vset (rotAlpha β) b' k := by
      ext p; simp only [mem_inter_iff]; tauto
    rw [heq_ass]
    exact measure_Vset_inter_rotAlpha β b' hjk
      (hb'_pos j hj).le (b_le_half_of_lt_16n hb'_lt hj)
      (hb'_pos k (hj.trans hjk.le)).le (b_le_half_of_lt_16n hb'_lt (hj.trans hjk.le))
  obtain ⟨N, hN, hgt⟩ := exists_biUnion_measure_gt_one_eighth hEm hb'_anti hb'_pos hb'_div hb'_lt
    hE_meas hE_inter ht hN₀
  refine ⟨N, hN, ?_⟩
  let I : Finset ℕ := Finset.Icc N₀ N
  have hpre_U : (⋃ n ∈ I, E (t * n)) =
      (fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦ (p.1.1, p.2.1)) ⁻¹'
        (unitSquare ∩ ⋃ n ∈ I, Vset (rotAlpha β) b' (t * n)) := by
    ext p
    simp only [E, mem_iUnion, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨n, hn, hpS, hpV⟩; exact ⟨hpS, n, hn, hpV⟩
    · rintro ⟨hpS, n, hn, hpV⟩; exact ⟨n, hn, hpS, hpV⟩
  have hU_eq : volume.real (unitSquare ∩ ⋃ n ∈ I, Vset (rotAlpha β) b' (t * n)) =
      (lebesgueIco.prod lebesgueIco).real (⋃ n ∈ I, E (t * n)) := by
    rw [Measure.real, Measure.real, volume_unitSquare_inter_eq_lebesgueIco_prod
        (Finset.measurableSet_biUnion I fun n _ ↦
          measurableSet_Vset (measurable_rotAlpha β) b' (t * n)),
      ← hpre_U]
  rwa [hU_eq]

end RepairedProp34AndLemma35

end Papers.arxiv_2105_00301
