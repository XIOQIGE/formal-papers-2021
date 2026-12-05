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

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Simultaneous Joint Laws of Discrete Lower and Upper Record Values

For an independent and identically distributed real sequence `Y : ℕ → Ω → ℝ` with discrete common
law `p.toMeasure` (`p : PMF ℝ`), this module establishes:

1. **Exact characterization of almost-sure record-time finiteness**:
   `upperRecordTime (Y · ω) 1 < ⊤` holds almost surely if and only if `cdf p.toMeasure y < 1` for
   all `y ∈ p.support` (in which case all upper record times are almost surely finite), and dually
   `lowerRecordTime (Y · ω) 1 < ⊤` holds almost surely if and only if `0 < strictCdf p.toMeasure y`
   for all `y ∈ p.support` (in which case all lower record times are almost surely finite).
2. **Simultaneous discrete joint laws for `n = 2` and `n = 3` records**:
   exact probability mass formulas for `jointRecordVec2` (`discreteJointRecordPMF2`) and
   `jointRecordVec3` (`discreteJointRecordPMF3`), both unconditionally on the finite-record event
   and almost surely when the corresponding record times are finite, together with nonnegativity
   and total-mass normalization (`HasSum · 1`).
3. **Admissible record-time shuffle permutations**:
   `admissibleRecordShufflePerm m` has cardinality `(2 * m).choose m`, equals
   `(2 * m)! / (m !)^2` over `ℝ`, and admits a unique sorting witness whenever
   `upperRecordTime Y m < ⊤` and `lowerRecordTime Y m < ⊤`.

## Main declarations

- `ae_upperRecordTime_lt_top_iff_forall_support_cdf_lt_one`,
  `ae_upperRecordTime_lt_top_of_forall_support_cdf_lt_one`,
  `ae_lowerRecordTime_lt_top_iff_forall_support_strictCdf_pos`,
  `ae_lowerRecordTime_lt_top_of_forall_support_strictCdf_pos`,
  `ae_upper_and_lower_recordTime_one_lt_top_iff`,
  `ae_upper_and_lower_recordTime_lt_top_of_one`.
- `probReal_jointRecordVec2_eq_of_lt_top`,
  `probReal_jointRecordVec2_eq_discreteJointRecordPMF2`,
  `discreteJointRecordPMF2_nonneg`, `hasSum_discreteJointRecordPMF2`.
- `probReal_jointRecordVec3_eq_of_lt_top`,
  `probReal_jointRecordVec3_eq_discreteJointRecordPMF3`,
  `discreteJointRecordPMF3_nonneg`, `hasSum_discreteJointRecordPMF3`.
- `admissibleRecordShufflePerm`, `card_admissibleRecordShufflePerm`,
  `card_admissibleRecordShufflePerm_eq_div_factorial`,
  `card_admissibleRecordShufflePerm_pred_eq_div_factorial`,
  `existsUnique_admissibleRecordShufflePerm_of_lt_top`.

## Source correspondence

- Section 1: `ae_upperRecordTime_lt_top_iff_forall_support_cdf_lt_one`,
  `ae_lowerRecordTime_lt_top_iff_forall_support_strictCdf_pos`,
  `ae_upper_and_lower_recordTime_one_lt_top_iff`, `ae_upper_and_lower_recordTime_lt_top_of_one`,
  `existsUnique_admissibleRecordShufflePerm_of_lt_top`.
- Section 3.1, Proposition 3: `probReal_jointRecordVec2_eq_of_lt_top`,
  `probReal_jointRecordVec2_eq_discreteJointRecordPMF2`, `discreteJointRecordPMF2_nonneg`,
  `hasSum_discreteJointRecordPMF2`.
- Section 3.2, Proposition 4: `probReal_jointRecordVec3_eq_of_lt_top`,
  `probReal_jointRecordVec3_eq_discreteJointRecordPMF3`, `discreteJointRecordPMF3_nonneg`,
  `hasSum_discreteJointRecordPMF3`.
- Conclusions and perspectives: `admissibleRecordShufflePerm`,
  `card_admissibleRecordShufflePerm`, `card_admissibleRecordShufflePerm_eq_div_factorial`,
  `card_admissibleRecordShufflePerm_pred_eq_div_factorial`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_04577

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal ProbabilityTheory Topology

/-! ### 0. Internal Cylinder, PMF Interval, and Geometric-Series Helpers -/

section Helpers
private lemma hasLaw_measure_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (h : HasLaw X μ P)
    {s : Set α} (hs : MeasurableSet s) : P {ω | X ω ∈ s} = μ s := by
  rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hs]; rfl
private lemma measurableSet_and {Ω : Type*} [MeasurableSpace Ω] {p q : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ∧ q ω} := hp.inter hq
private lemma probReal_eq_zero_of_ae_not {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} (h : ∀ᵐ ω ∂P, ω ∉ E) : P.real E = 0 := by
  have h0 : P E = 0 := by simpa [ae_iff] using h
  rw [measureReal_def, h0, ENNReal.toReal_zero]
private lemma exists_measurable_iIndepFun_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    ∃ Y' : ℕ → Ω → ℝ, (∀ n, Measurable (Y' n)) ∧ iIndepFun Y' P ∧
      (∀ n, HasLaw (Y' n) μ P) ∧ (∀ᵐ ω ∂P, ∀ n, Y n ω = Y' n ω) :=
  ⟨fun n ↦ (hlaw n).aemeasurable.mk (Y n), fun n ↦ (hlaw n).aemeasurable.measurable_mk,
    hindep.congr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk,
    fun n ↦ (hlaw n).congr (hlaw n).aemeasurable.ae_eq_mk.symm,
    ae_all_iff.mpr fun n ↦ (hlaw n).aemeasurable.ae_eq_mk⟩
private lemma measure_forall_mem_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P)
    (S : Finset ℕ) {B : ℕ → Set ℝ} (hB : ∀ n ∈ S, MeasurableSet (B n)) :
    P {ω | ∀ n ∈ S, Y n ω ∈ B n} = ∏ n ∈ S, μ (B n) := by
  have hpi : HasLaw (fun ω (i : S) ↦ Y i.1 ω) (Measure.pi fun _ : S ↦ μ) P :=
    (hindep.precomp Subtype.val_injective).hasLaw_pi fun i ↦ hlaw i.1
  have heq : {ω | ∀ n ∈ S, Y n ω ∈ B n} =
      {ω | (fun i : S ↦ Y i.1 ω) ∈ Set.univ.pi fun i : S ↦ B i.1} := by ext ω; simp
  rw [heq, hasLaw_measure_preimage hpi (MeasurableSet.univ_pi fun i ↦ hB i.1 i.2), Measure.pi_pi]
  exact Finset.prod_coe_sort S (fun n ↦ μ (B n))
private lemma probReal_forall_mem_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P)
    (S : Finset ℕ) {B : ℕ → Set ℝ} (hB : ∀ n ∈ S, MeasurableSet (B n)) :
    P.real {ω | ∀ n ∈ S, Y n ω ∈ B n} = ∏ n ∈ S, μ.real (B n) := by
  rw [measureReal_def, measure_forall_mem_of_iIndepFun hindep hlaw S hB, ENNReal.toReal_prod]; rfl
private lemma probReal_iUnion_eq_tsum
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ι → Set Ω} (hdis : Pairwise (Disjoint on A)) (hmeas : ∀ i, MeasurableSet (A i)) :
    P.real (⋃ i, A i) = ∑' i, P.real (A i) := by
  rw [measureReal_def, measure_iUnion hdis hmeas,
    ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top P (A i)]; rfl
private lemma hasSum_pmf_of_ae_mem_countable
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → α} (hZm : Measurable Z)
    {S : Set α} (hSc : S.Countable) {g : α → ℝ} (hsupp : Function.support g ⊆ S)
    (hval : ∀ q ∈ S, g q = P.real {ω | Z ω = q}) (hae : ∀ᵐ ω ∂P, Z ω ∈ S) :
    HasSum g 1 := by
  have hcnt : Countable S := hSc.to_subtype
  rw [← hasSum_subtype_iff_of_support_subset hsupp]
  let A : S → Set Ω := fun q ↦ {ω | Z ω = q.1}
  have hdis : Pairwise (Disjoint on A) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab (Subtype.ext (ha.symm.trans hb))
  have hmeas (q : S) : MeasurableSet (A q) := hZm (measurableSet_singleton q.1)
  have hsum : Summable (fun q : S ↦ P.real (A q)) := by
    refine summable_of_sum_le (fun _ ↦ measureReal_nonneg) (c := 1) fun s ↦ ?_
    have hbs : ∑ q ∈ s, P.real (A q) = P.real (⋃ q ∈ s, A q) := by
      rw [measureReal_def, measure_biUnion_finset (fun i _ j _ hij ↦ hdis hij)
        (fun i _ ↦ hmeas i), ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (A i)]; rfl
    exact hbs ▸ (measureReal_mono (subset_univ _) (measure_ne_top P univ)).trans probReal_univ.le
  have huniv : P.real (⋃ q : S, A q) = 1 := by
    have hae_u : ∀ᵐ ω ∂P, ω ∈ ⋃ q : S, A q := hae.mono fun ω hω ↦ mem_iUnion.mpr ⟨⟨Z ω, hω⟩, rfl⟩
    rw [measureReal_congr ((ae_eq_univ (s := ⋃ q : S, A q)).mpr hae_u), probReal_univ]
  have heq : g ∘ Subtype.val = fun q : S ↦ P.real (A q) := funext fun q ↦ hval q.1 q.2
  rw [heq, ← huniv, probReal_iUnion_eq_tsum hdis hmeas]; exact hsum.hasSum
private lemma ae_forall_mem_support_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ} {p : PMF ℝ}
    (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) : ∀ᵐ ω ∂P, ∀ n : ℕ, Y n ω ∈ p.support := by
  refine ae_all_iff.mpr fun n ↦ ?_
  have hsc : MeasurableSet (p.support)ᶜ := p.support_countable.measurableSet.compl
  rw [ae_iff]; change P {ω | Y n ω ∈ (p.support)ᶜ} = 0
  rw [hasLaw_measure_preimage (hlaw n) hsc]
  exact (p.toMeasure_apply_eq_zero_iff hsc).mpr disjoint_compl_right
private lemma pmf_toReal_pos_of_mem_support {p : PMF ℝ} {y : ℝ} (hy : y ∈ p.support) :
    0 < (p y).toReal := ENNReal.toReal_pos ((p.mem_support_iff y).mp hy) (p.apply_ne_top y)
private lemma toMeasure_real_singleton (p : PMF ℝ) (y : ℝ) :
    p.toMeasure.real {y} = (p y).toReal := by
  rw [measureReal_def, p.toMeasure_apply_singleton y (measurableSet_singleton y)]
private lemma toMeasure_real_Iic (p : PMF ℝ) (y : ℝ) :
    p.toMeasure.real (Iic y) = cdf p.toMeasure y := (cdf_eq_real p.toMeasure y).symm
private lemma toMeasure_real_Ici (p : PMF ℝ) (y : ℝ) :
    p.toMeasure.real (Ici y) = 1 - strictCdf p.toMeasure y := by
  have h := measureReal_add_measureReal_compl (μ := p.toMeasure) (measurableSet_Iio (a := y))
  rw [compl_Iio, probReal_univ, ← strictCdf_def] at h; linarith
private lemma toMeasure_real_Icc (p : PMF ℝ) {a b : ℝ} (hab : a ≤ b) :
    p.toMeasure.real (Icc a b) = cdf p.toMeasure b - strictCdf p.toMeasure a := by
  have hunion : Iio a ∪ Icc a b = Iic b := by
    ext z; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
    exact ⟨by rintro (h | ⟨_, h⟩); exacts [(h.trans_le hab).le, h],
      fun h ↦ (lt_or_ge z a).imp_right fun hza ↦ ⟨hza, h⟩⟩
  have hdis : Disjoint (Iio a) (Icc a b) :=
    Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_le_of_gt hz1 hz2.1
  have h := measureReal_union (μ := p.toMeasure) hdis measurableSet_Icc
  rw [hunion, ← strictCdf_def, toMeasure_real_Iic] at h; linarith
private lemma strictCdf_pos_of_mem_support_lt {p : PMF ℝ} {y x : ℝ}
    (hy : y ∈ p.support) (hyx : y < x) : 0 < strictCdf p.toMeasure x := by
  rw [strictCdf_def]
  exact (pmf_toReal_pos_of_mem_support hy).trans_le <| by
    rw [← toMeasure_real_singleton]
    exact measureReal_mono (singleton_subset_iff.mpr hyx) (measure_ne_top _ _)
private lemma cdf_lt_one_of_mem_support_gt {p : PMF ℝ} {x z : ℝ}
    (hz : z ∈ p.support) (hxz : x < z) : cdf p.toMeasure x < 1 := by
  have hdis : Disjoint (Iic x) {z} := disjoint_singleton_right.mpr (not_le_of_gt hxz)
  have hle : p.toMeasure.real (Iic x ∪ {z}) ≤ 1 :=
    (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans probReal_univ.le
  rw [measureReal_union hdis (measurableSet_singleton z), toMeasure_real_Iic,
    toMeasure_real_singleton] at hle
  linarith [pmf_toReal_pos_of_mem_support hz]
private def extendGapSet (B : ℕ → Set ℝ) (a : ℕ) (v : ℝ) (S : Set ℝ) (m : ℕ) : Set ℝ :=
  if m < a then B m else if m = a then {v} else S
private lemma measurableSet_extendGapSet {B : ℕ → Set ℝ} (hB : ∀ m, MeasurableSet (B m))
    (a : ℕ) (v : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (m : ℕ) :
    MeasurableSet (extendGapSet B a v S m) := by
  dsimp only [extendGapSet]; split_ifs; exacts [hB m, measurableSet_singleton v, hS]
private lemma forall_range_extendGapSet_iff (Z : ℕ → ℝ) (B : ℕ → Set ℝ)
    (a d : ℕ) (v : ℝ) (S : Set ℝ) :
    (∀ m ∈ Finset.range (a + 1 + d), Z m ∈ extendGapSet B a v S m) ↔
      (∀ m ∈ Finset.range a, Z m ∈ B m) ∧ Z a = v ∧
        (∀ m, a < m → m < a + 1 + d → Z m ∈ S) := by
  simp only [Finset.mem_range, extendGapSet]
  refine ⟨fun h ↦ ⟨fun m hma ↦ by simpa [hma] using h m (by omega),
    by simpa using h a (by omega), fun m ham hmd ↦ ?_⟩, fun ⟨hprev, heq, hgap⟩ m hmd ↦ ?_⟩
  · have hm := h m hmd
    have hna : ¬ m < a := by omega
    have hne : m ≠ a := by omega
    simpa [hna, hne] using hm
  · split_ifs with hlt hma
    · exact hprev m hlt
    · subst hma; exact mem_singleton_iff.mpr heq
    · exact hgap m (by omega) hmd
private lemma prod_range_extendGapSet (p : PMF ℝ) (B : ℕ → Set ℝ)
    (a d : ℕ) (v : ℝ) (S : Set ℝ) :
    ∏ m ∈ Finset.range (a + 1 + d), p.toMeasure.real (extendGapSet B a v S m) =
      (∏ m ∈ Finset.range a, p.toMeasure.real (B m)) * (p v).toReal *
        (p.toMeasure.real S) ^ d := by
  rw [Finset.prod_range_add, Finset.prod_range_succ]
  have hprev : ∏ m ∈ Finset.range a, p.toMeasure.real (extendGapSet B a v S m) =
      ∏ m ∈ Finset.range a, p.toMeasure.real (B m) :=
    Finset.prod_congr rfl fun m hm ↦ by simp [extendGapSet, Finset.mem_range.mp hm]
  have hat : p.toMeasure.real (extendGapSet B a v S a) = (p v).toReal := by
    simp [extendGapSet, toMeasure_real_singleton]
  have hgap : ∏ j ∈ Finset.range d, p.toMeasure.real (extendGapSet B a v S (a + 1 + j)) =
      (p.toMeasure.real S) ^ d := by
    have hc : ∀ j ∈ Finset.range d,
        p.toMeasure.real (extendGapSet B a v S (a + 1 + j)) = p.toMeasure.real S := fun j _ ↦ by
      have hna : ¬ a + 1 + j < a := by omega
      have hne : a + 1 + j ≠ a := by omega
      simp [extendGapSet, hna, hne]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_range]
  rw [hprev, hat, hgap]
private lemma summable_pow_mul_of_lt_one {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (hf : Summable f) :
    Summable (fun x : ℕ × α ↦ q ^ x.1 * f x.2) :=
  (summable_geometric_of_lt_one hq0 hq1).mul_of_nonneg hf (fun _ ↦ pow_nonneg hq0 _) hf_nn
private lemma tsum_pow_mul_of_lt_one {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (hf : Summable f) :
    (∑' x : ℕ × α, q ^ x.1 * f x.2) = (1 - q)⁻¹ * ∑' a : α, f a := by
  have hgeom := summable_geometric_of_lt_one hq0 hq1
  rw [← hgeom.tsum_mul_tsum hf (hgeom.mul_of_nonneg hf (fun _ ↦ pow_nonneg hq0 _) hf_nn),
    tsum_geometric_of_lt_one hq0 hq1]
end Helpers

/-! ### 1. Almost-Sure Finiteness of Discrete Strong Record Times -/

section DiscreteRecordFiniteness
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℕ → Ω → ℝ} {p : PMF ℝ}

private lemma measure_forall_gt_mem_eq_zero
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (m : ℕ) {B : Set ℝ} (hB : MeasurableSet B) (hlt1 : p.toMeasure.real B < 1) :
    P {ω | ∀ j, m < j → Y j ω ∈ B} = 0 := by
  have hB_lt : p.toMeasure B < 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top p.toMeasure B), ← measureReal_def]
    exact ENNReal.ofReal_lt_one.mpr hlt1
  have hle (d : ℕ) : P {ω | ∀ j, m < j → Y j ω ∈ B} ≤ (p.toMeasure B) ^ d := by
    have hsub : {ω | ∀ j, m < j → Y j ω ∈ B} ⊆ {ω | ∀ j ∈ Finset.Ioc m (m + d), Y j ω ∈ B} :=
      fun ω hω j hj ↦ hω j (Finset.mem_Ioc.mp hj).1
    refine (measure_mono hsub).trans ?_
    rw [measure_forall_mem_of_iIndepFun hindep hlaw (Finset.Ioc m (m + d)) (fun _ _ ↦ hB),
      Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left]
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hB_lt) hle)

/-- If `cdf p.toMeasure y < 1` at every atom `y ∈ p.support`, then every strong upper record time
`upperRecordTime (Y · ω) k` is almost surely finite. -/
theorem ae_upperRecordTime_lt_top_of_forall_support_cdf_lt_one
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hcdf : ∀ y ∈ p.support, cdf p.toMeasure y < 1) (k : ℕ) :
    ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) k < ⊤ := by
  have hsupp := ae_forall_mem_support_of_hasLaw hlaw
  have hcnt : Countable p.support := p.support_countable.to_subtype
  have hno_stall : ∀ᵐ ω ∂P, ∀ (m : ℕ) (y : p.support),
      ¬ (Y m ω = y.1 ∧ ∀ j, m < j → Y j ω ≤ y.1) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun y ↦ by
      rw [ae_iff]; push Not
      have hsub : {ω | Y m ω = y.1 ∧ ∀ j, m < j → Y j ω ≤ y.1} ⊆
          {ω | ∀ j, m < j → Y j ω ∈ Iic y.1} := fun _ hω j hj ↦ hω.2 j hj
      exact measure_mono_null hsub <| measure_forall_gt_mem_eq_zero hindep hlaw m measurableSet_Iic
        ((toMeasure_real_Iic p y.1).trans_lt (hcdf y.1 y.2))
  induction k with
  | zero => exact Eventually.of_forall fun ω ↦ by simp
  | succ k ih =>
    filter_upwards [ih, hsupp, hno_stall] with ω hk hωs hωn
    rw [lt_top_iff_ne_top]; intro htop
    rcases (upperRecordTime_succ_eq_top_iff (fun m ↦ Y m ω) k).mp htop with hk_top | ⟨m, _, hle⟩
    exacts [hk.ne hk_top, hωn m ⟨Y m ω, hωs m⟩ ⟨rfl, hle⟩]

/-- For i.i.d. observations with common discrete law `p : PMF ℝ`, the second strong upper record
time `upperRecordTime (Y · ω) 1` is almost surely finite if and only if `cdf p.toMeasure y < 1`
for every `y ∈ p.support`. -/
theorem ae_upperRecordTime_lt_top_iff_forall_support_cdf_lt_one
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) :
    (∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤) ↔
      ∀ y ∈ p.support, cdf p.toMeasure y < 1 := by
  refine ⟨fun hfin y hy ↦ ?_,
    fun hcdf ↦ ae_upperRecordTime_lt_top_of_forall_support_cdf_lt_one hindep hlaw hcdf 1⟩
  by_contra hge
  have heq1 : cdf p.toMeasure y = 1 := le_antisymm (cdf_le_one p.toMeasure y) (not_lt.mp hge)
  have hIoi : p.toMeasure (Ioi y) = 0 := by
    have h := measureReal_add_measureReal_compl (μ := p.toMeasure) (measurableSet_Iic (a := y))
    rw [compl_Iic, probReal_univ, toMeasure_real_Iic, heq1] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by linarith)
  have hae_le : ∀ᵐ ω ∂P, ∀ j : ℕ, Y j ω ≤ y := ae_all_iff.mpr fun j ↦ by
    rw [ae_iff]; simp only [not_le]; change P {ω | Y j ω ∈ Ioi y} = 0
    rw [hasLaw_measure_preimage (hlaw j) measurableSet_Ioi, hIoi]
  have hp0 : P {ω | Y 0 ω = y} = 0 := measure_mono_null
    (t := ({ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤} ∩ {ω | ∀ j : ℕ, Y j ω ≤ y})ᶜ)
    (by rintro ω rfl ⟨hu1, hle⟩
        exact hu1.ne ((upperRecordTime_succ_eq_top_iff (fun m ↦ Y m ω) 0).mpr
          (Or.inr ⟨0, upperRecordTime_zero _, fun j _ ↦ hle j⟩)))
    (ae_iff.mp (hfin.and hae_le))
  have hpy : p y = 0 := by
    rw [← p.toMeasure_apply_singleton y (measurableSet_singleton y),
      ← hasLaw_measure_preimage (hlaw 0) (measurableSet_singleton y)]; exact hp0
  exact (p.mem_support_iff y).mp hy hpy

/-- If `0 < strictCdf p.toMeasure y` at every atom `y ∈ p.support`, then every strong lower record
time `lowerRecordTime (Y · ω) k` is almost surely finite. -/
theorem ae_lowerRecordTime_lt_top_of_forall_support_strictCdf_pos
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hstrict : ∀ y ∈ p.support, 0 < strictCdf p.toMeasure y) (k : ℕ) :
    ∀ᵐ ω ∂P, lowerRecordTime (fun m ↦ Y m ω) k < ⊤ := by
  have hsupp := ae_forall_mem_support_of_hasLaw hlaw
  have hcnt : Countable p.support := p.support_countable.to_subtype
  have hno_stall : ∀ᵐ ω ∂P, ∀ (m : ℕ) (y : p.support),
      ¬ (Y m ω = y.1 ∧ ∀ j, m < j → y.1 ≤ Y j ω) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun y ↦ by
      rw [ae_iff]; push Not
      have hsub : {ω | Y m ω = y.1 ∧ ∀ j, m < j → y.1 ≤ Y j ω} ⊆
          {ω | ∀ j, m < j → Y j ω ∈ Ici y.1} := fun _ hω j hj ↦ hω.2 j hj
      refine measure_mono_null hsub <|
        measure_forall_gt_mem_eq_zero hindep hlaw m measurableSet_Ici ?_
      rw [toMeasure_real_Ici]; linarith [hstrict y.1 y.2]
  induction k with
  | zero => exact Eventually.of_forall fun ω ↦ by simp
  | succ k ih =>
    filter_upwards [ih, hsupp, hno_stall] with ω hk hωs hωn
    rw [lt_top_iff_ne_top]; intro htop
    rcases (lowerRecordTime_succ_eq_top_iff (fun m ↦ Y m ω) k).mp htop with hk_top | ⟨m, _, hge⟩
    exacts [hk.ne hk_top, hωn m ⟨Y m ω, hωs m⟩ ⟨rfl, hge⟩]

/-- For i.i.d. observations with common discrete law `p : PMF ℝ`, the second strong lower record
time `lowerRecordTime (Y · ω) 1` is almost surely finite if and only if
`0 < strictCdf p.toMeasure y` for every `y ∈ p.support`. -/
theorem ae_lowerRecordTime_lt_top_iff_forall_support_strictCdf_pos
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) :
    (∀ᵐ ω ∂P, lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) ↔
      ∀ y ∈ p.support, 0 < strictCdf p.toMeasure y := by
  refine ⟨fun hfin y hy ↦ ?_,
    fun hstrict ↦ ae_lowerRecordTime_lt_top_of_forall_support_strictCdf_pos hindep hlaw hstrict 1⟩
  by_contra hle
  have heq0 : strictCdf p.toMeasure y = 0 :=
    le_antisymm (not_lt.mp hle) (strictCdf_nonneg p.toMeasure y)
  have hIio : p.toMeasure (Iio y) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    ((strictCdf_def p.toMeasure y).symm.trans heq0)
  have hae_ge : ∀ᵐ ω ∂P, ∀ j : ℕ, y ≤ Y j ω := ae_all_iff.mpr fun j ↦ by
    rw [ae_iff]; simp only [not_le]; change P {ω | Y j ω ∈ Iio y} = 0
    rw [hasLaw_measure_preimage (hlaw j) measurableSet_Iio, hIio]
  have hp0 : P {ω | Y 0 ω = y} = 0 := measure_mono_null
    (t := ({ω | lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤} ∩ {ω | ∀ j : ℕ, y ≤ Y j ω})ᶜ)
    (by rintro ω rfl ⟨hl1, hge⟩
        exact hl1.ne ((lowerRecordTime_succ_eq_top_iff (fun m ↦ Y m ω) 0).mpr
          (Or.inr ⟨0, lowerRecordTime_zero _, fun j _ ↦ hge j⟩)))
    (ae_iff.mp (hfin.and hae_ge))
  have hpy : p y = 0 := by
    rw [← p.toMeasure_apply_singleton y (measurableSet_singleton y),
      ← hasLaw_measure_preimage (hlaw 0) (measurableSet_singleton y)]; exact hp0
  exact (p.mem_support_iff y).mp hy hpy

/-- Joint characterization of almost-sure finiteness of both second strong record times
`upperRecordTime (Y · ω) 1` and `lowerRecordTime (Y · ω) 1` for discrete i.i.d. data. -/
theorem ae_upper_and_lower_recordTime_one_lt_top_iff
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) :
    (∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) ↔
      ∀ y ∈ p.support, 0 < strictCdf p.toMeasure y ∧ cdf p.toMeasure y < 1 := by
  rw [eventually_and, ae_upperRecordTime_lt_top_iff_forall_support_cdf_lt_one hindep hlaw,
    ae_lowerRecordTime_lt_top_iff_forall_support_strictCdf_pos hindep hlaw]
  exact ⟨fun ⟨hu, hl⟩ y hy ↦ ⟨hl y hy, hu y hy⟩,
    fun h ↦ ⟨fun y hy ↦ (h y hy).2, fun y hy ↦ (h y hy).1⟩⟩

/-- If both second strong record times (`k = 1`) are almost surely finite for discrete i.i.d.
observations, then all upper and lower strong record times of every rank `k : ℕ` are almost surely
finite. -/
theorem ae_upper_and_lower_recordTime_lt_top_of_one
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) (k : ℕ) :
    ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) k < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) k < ⊤ := by
  have hsupp := (ae_upper_and_lower_recordTime_one_lt_top_iff hindep hlaw).mp hfin
  exact (ae_upperRecordTime_lt_top_of_forall_support_cdf_lt_one hindep hlaw
    (fun y hy ↦ (hsupp y hy).2) k).and
    (ae_lowerRecordTime_lt_top_of_forall_support_strictCdf_pos hindep hlaw
      (fun y hy ↦ (hsupp y hy).1) k)
end DiscreteRecordFiniteness

/-! ### 2. Simultaneous Discrete Joint Law for Two Records (`n = 2`, Proposition 3) -/

section DiscreteJointLaw2
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℕ → Ω → ℝ} {p : PMF ℝ}

private def twoGapCylinder (Y : ℕ → Ω → ℝ) (v₀ v₁ v₂ : ℝ) (S₁ S₂ : Set ℝ)
    (hd : ℕ × ℕ) : Set Ω :=
  {ω | Y 0 ω = v₀ ∧ (∀ r, 1 ≤ r → r < 1 + hd.1 → Y r ω ∈ S₁) ∧
    Y (1 + hd.1) ω = v₁ ∧ (∀ r, 1 + hd.1 < r → r < 2 + hd.1 + hd.2 → Y r ω ∈ S₂) ∧
    Y (2 + hd.1 + hd.2) ω = v₂}

private lemma probReal_twoGapCylinder
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (v₀ v₁ v₂ : ℝ) {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hd : ℕ × ℕ) :
    P.real (twoGapCylinder Y v₀ v₁ v₂ S₁ S₂ hd) =
      (p v₀).toReal * (p v₁).toReal * (p v₂).toReal *
        (p.toMeasure.real S₁) ^ hd.1 * (p.toMeasure.real S₂) ^ hd.2 := by
  let t₁ := 1 + hd.1; let t₂ := t₁ + 1 + hd.2
  let B₃ := extendGapSet (extendGapSet (extendGapSet (fun _ ↦ univ) 0 v₀ S₁) t₁ v₁ S₂) t₂ v₂ univ
  have hB₃ (m : ℕ) : MeasurableSet (B₃ m) := measurableSet_extendGapSet
    (measurableSet_extendGapSet (measurableSet_extendGapSet (fun _ ↦ MeasurableSet.univ) 0 v₀ hS₁)
      t₁ v₁ hS₂) t₂ v₂ MeasurableSet.univ m
  have heq : twoGapCylinder Y v₀ v₁ v₂ S₁ S₂ hd =
      {ω | ∀ m ∈ Finset.range (t₂ + 1 + 0), Y m ω ∈ B₃ m} := by
    ext ω; simp only [twoGapCylinder, mem_ofPred_eq]
    rw [forall_range_extendGapSet_iff, show t₂ = t₁ + 1 + hd.2 from rfl,
      forall_range_extendGapSet_iff, show t₁ = 0 + 1 + hd.1 by omega, forall_range_extendGapSet_iff]
    simp only [Finset.range_zero, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      and_true, mem_univ, show 2 + hd.1 + hd.2 = t₂ by omega]
    exact ⟨fun ⟨h0, g1, h1, g2, h2⟩ ↦ ⟨⟨⟨h0, fun r _ hrt1 ↦ g1 r (by omega) hrt1⟩, h1, g2⟩, h2⟩,
      fun ⟨⟨⟨h0, g1⟩, h1, g2⟩, h2⟩ ↦ ⟨h0, fun r hr1 hrt1 ↦ g1 r (by omega) hrt1, h1, g2, h2⟩⟩
  rw [heq, probReal_forall_mem_of_iIndepFun hindep hlaw _ (fun m _ ↦ hB₃ m),
    prod_range_extendGapSet, show t₂ = t₁ + 1 + hd.2 from rfl, prod_range_extendGapSet,
    show t₁ = 0 + 1 + hd.1 by omega, prod_range_extendGapSet, Finset.prod_range_zero, pow_zero]
  ring

variable [IsProbabilityMeasure P]

private lemma probReal_twoGap_branch
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    {T₁ T₂ : Ω → ℕ∞} (hT₁m : ∀ n : ℕ, MeasurableSet {ω | T₁ ω = ↑n})
    (hT₂m : ∀ n : ℕ, MeasurableSet {ω | T₂ ω = ↑n})
    (hT₁_ge : ∀ ω (n : ℕ), T₁ ω = ↑n → 1 ≤ n) {J : Set Ω} (hJm : MeasurableSet J)
    (v₀ v₁ v₂ : ℝ) {S₂ : Set ℝ} (hS₂ : MeasurableSet S₂) (hq₁ : (p v₀).toReal < 1)
    (hq₂ : p.toMeasure.real S₂ < 1)
    (hcyl : ∀ hd : ℕ × ℕ, {ω | T₁ ω = ↑(1 + hd.1) ∧ T₂ ω = ↑(2 + hd.1 + hd.2) ∧ ω ∈ J} =
      twoGapCylinder Y v₀ v₁ v₂ {v₀} S₂ hd) :
    MeasurableSet {ω | T₁ ω < T₂ ω ∧ T₂ ω < ⊤ ∧ ω ∈ J} ∧
      P.real {ω | T₁ ω < T₂ ω ∧ T₂ ω < ⊤ ∧ ω ∈ J} =
        (p v₀).toReal * (p v₁).toReal * (p v₂).toReal /
          ((1 - (p v₀).toReal) * (1 - p.toMeasure.real S₂)) := by
  let G : ℕ × ℕ → Set Ω := fun hd ↦ {ω | T₁ ω = ↑(1 + hd.1) ∧ T₂ ω = ↑(2 + hd.1 + hd.2) ∧ ω ∈ J}
  have hGm (hd : ℕ × ℕ) : MeasurableSet (G hd) :=
    measurableSet_and (hT₁m _) (measurableSet_and (hT₂m _) hJm)
  have hGd : Pairwise (Disjoint on G) := fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦
    hab (by have e1 := Nat.cast_injective (ha.1.symm.trans hb.1)
            have e2 := Nat.cast_injective (ha.2.1.symm.trans hb.2.1)
            exact Prod.ext (by omega) (by omega))
  have hunion : {ω | T₁ ω < T₂ ω ∧ T₂ ω < ⊤ ∧ ω ∈ J} = ⋃ hd : ℕ × ℕ, G hd := by
    ext ω; simp only [G, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hlt, htop, hj⟩ ↦ ?_, fun ⟨_, h1, h2, hj⟩ ↦ ?_⟩
    · obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp htop.ne
      obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp (hlt.trans htop).ne
      have hge := hT₁_ge ω n₁ hn₁.symm; have hlt' := Nat.cast_lt.mp (hn₁ ▸ hn₂ ▸ hlt)
      exact ⟨(n₁ - 1, n₂ - n₁ - 1), hn₁ ▸ congrArg Nat.cast (by omega),
        hn₂ ▸ congrArg Nat.cast (by omega), hj⟩
    · rw [h1, h2]; exact ⟨Nat.cast_lt.mpr (by omega), ENat.natCast_lt_top _, hj⟩
  refine ⟨hunion ▸ MeasurableSet.iUnion hGm, ?_⟩
  rw [hunion, probReal_iUnion_eq_tsum hGd hGm]
  dsimp only [G]
  simp_rw [hcyl, probReal_twoGapCylinder hindep hlaw v₀ v₁ v₂ (measurableSet_singleton v₀) hS₂,
    toMeasure_real_singleton]
  have hrew : (fun hd : ℕ × ℕ ↦ (p v₀).toReal * (p v₁).toReal * (p v₂).toReal *
      (p v₀).toReal ^ hd.1 * (p.toMeasure.real S₂) ^ hd.2) = fun hd ↦
      ((p v₀).toReal * (p v₁).toReal * (p v₂).toReal) *
        ((p v₀).toReal ^ hd.1 * (p.toMeasure.real S₂) ^ hd.2) := by ext hd; ring
  rw [hrew, tsum_mul_left, tsum_pow_mul_of_lt_one ENNReal.toReal_nonneg hq₁
    (fun _ ↦ pow_nonneg measureReal_nonneg _)
    (summable_geometric_of_lt_one measureReal_nonneg hq₂),
    tsum_geometric_of_lt_one measureReal_nonneg hq₂]
  have hne1 : 1 - (p v₀).toReal ≠ 0 := by linarith
  have hne2 : 1 - p.toMeasure.real S₂ ≠ 0 := by linarith
  field_simp

/-- Unconditional discrete `n = 2` joint record law on the event where both second record times are
finite: for every `p : PMF ℝ`, the simultaneous event that `upperRecordTime (Y · ω) 1 < ⊤`,
`lowerRecordTime (Y · ω) 1 < ⊤`, and `jointRecordVec2 (Y · ω) = (y₁, y₂, y₃)` has exact probability
`discreteJointRecordPMF2 p y₁ y₂ y₃`. -/
theorem probReal_jointRecordVec2_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) (y₁ y₂ y₃ : ℝ) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      jointRecordVec2 (fun m ↦ Y m ω) = (y₁, y₂, y₃)} =
    discreteJointRecordPMF2 p y₁ y₂ y₃ := by
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  have hcongr : {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        jointRecordVec2 (fun m ↦ Y m ω) = (y₁, y₂, y₃)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧
        jointRecordVec2 (fun m ↦ Y' m ω) = (y₁, y₂, y₃)} :=
    hae.mono fun ω hω ↦ by simp [funext hω]
  rw [measureReal_congr hcongr, discreteJointRecordPMF2_def]; classical
  split_ifs with hcond
  · rcases hcond with ⟨_, hy₂, hy₃, hy₂₁, hy₁₃⟩
    have hFsy₁ : 0 < strictCdf p.toMeasure y₁ := strictCdf_pos_of_mem_support_lt hy₂ hy₂₁
    have hFy₁ : cdf p.toMeasure y₁ < 1 := cdf_lt_one_of_mem_support_gt hy₃ hy₁₃
    have hrel := strictCdf_add_toReal_pmf_eq_cdf p y₁
    have hpy₁_lt : (p y₁).toReal < 1 := by linarith
    let J := {ω | jointRecordVec2 (fun m ↦ Y' m ω) = (y₁, y₂, y₃)}
    have hJm : MeasurableSet J := (measurable_jointRecordVec2 hY'm) (measurableSet_singleton _)
    obtain ⟨_, hP₁⟩ := probReal_twoGap_branch hindep' hlaw'
      (fun n ↦ measurableSet_upperRecordTime_eq hY'm 1 n)
      (fun n ↦ measurableSet_lowerRecordTime_eq hY'm 1 n)
      (fun _ _ h ↦ one_le_of_upperRecordTime_succ_eq_coe h) hJm y₁ y₃ y₂ measurableSet_Ici hpy₁_lt
      (by rw [toMeasure_real_Ici]; linarith) fun hd ↦ by
        ext ω; simp only [J, twoGapCylinder, mem_ofPred_eq, jointRecordVec2_def, Prod.mk.injEq,
          mem_singleton_iff, mem_Ici]
        refine ⟨fun ⟨hu, hl, h0, hlv, huv⟩ ↦ ?_, fun ⟨h0, hg1, h1, hg2, h2⟩ ↦ ?_⟩
        · rw [lowerRecordVal_of_eq_coe hl] at hlv; rw [upperRecordVal_of_eq_coe hu] at huv
          obtain ⟨heq0, _, hge, _⟩ :=
            (upperRecordTime_one_eq_and_lowerRecordTime_one_eq_iff _ hd.1 hd.2).mp ⟨hu, hl⟩
          exact ⟨h0, fun r hr1 hrt ↦ (heq0 r hr1 (by omega)).trans h0, huv,
            fun r hr1 hrt ↦ h0 ▸ hge r (by omega) hrt, hlv⟩
        · obtain ⟨hu, hl⟩ := (upperRecordTime_one_eq_and_lowerRecordTime_one_eq_iff
            (fun m ↦ Y' m ω) hd.1 hd.2).mpr ⟨fun r hr1 hrh ↦ (hg1 r hr1 (by omega)).trans h0.symm,
              by linarith, fun r hr1 hrt ↦ h0.symm ▸ hg2 r (by omega) hrt, by linarith⟩
          exact ⟨hu, hl, h0, (lowerRecordVal_of_eq_coe hl).trans h2,
            (upperRecordVal_of_eq_coe hu).trans h1⟩
    obtain ⟨hH₂m, hP₂⟩ := probReal_twoGap_branch hindep' hlaw'
      (fun n ↦ measurableSet_lowerRecordTime_eq hY'm 1 n)
      (fun n ↦ measurableSet_upperRecordTime_eq hY'm 1 n)
      (fun _ _ h ↦ one_le_of_lowerRecordTime_succ_eq_coe h) hJm y₁ y₂ y₃ measurableSet_Iic hpy₁_lt
      (by rw [toMeasure_real_Iic]; exact hFy₁) fun hd ↦ by
        ext ω; simp only [J, twoGapCylinder, mem_ofPred_eq, jointRecordVec2_def, Prod.mk.injEq,
          mem_singleton_iff, mem_Iic]
        refine ⟨fun ⟨hl, hu, h0, hlv, huv⟩ ↦ ?_, fun ⟨h0, hg1, h1, hg2, h2⟩ ↦ ?_⟩
        · rw [lowerRecordVal_of_eq_coe hl] at hlv; rw [upperRecordVal_of_eq_coe hu] at huv
          obtain ⟨heq0, _, hle, _⟩ :=
            (lowerRecordTime_one_eq_and_upperRecordTime_one_eq_iff _ hd.1 hd.2).mp ⟨hl, hu⟩
          exact ⟨h0, fun r hr1 hrt ↦ (heq0 r hr1 (by omega)).trans h0, hlv,
            fun r hr1 hrt ↦ h0 ▸ hle r (by omega) hrt, huv⟩
        · obtain ⟨hl, hu⟩ := (lowerRecordTime_one_eq_and_upperRecordTime_one_eq_iff
            (fun m ↦ Y' m ω) hd.1 hd.2).mpr ⟨fun r hr1 hrh ↦ (hg1 r hr1 (by omega)).trans h0.symm,
              by linarith, fun r hr1 hrt ↦ h0.symm ▸ hg2 r (by omega) hrt, by linarith⟩
          exact ⟨hl, hu, h0, (lowerRecordVal_of_eq_coe hl).trans h1,
            (upperRecordVal_of_eq_coe hu).trans h2⟩
    have hE_eq : {ω | upperRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧
        jointRecordVec2 (fun m ↦ Y' m ω) = (y₁, y₂, y₃)} =
        {ω | upperRecordTime (fun m ↦ Y' m ω) 1 < lowerRecordTime (fun m ↦ Y' m ω) 1 ∧
          lowerRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧ ω ∈ J} ∪
        {ω | lowerRecordTime (fun m ↦ Y' m ω) 1 < upperRecordTime (fun m ↦ Y' m ω) 1 ∧
          upperRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧ ω ∈ J} := by
      ext ω; simp only [J, mem_ofPred_eq, mem_union, ← and_assoc,
        upperRecordTime_one_and_lowerRecordTime_one_lt_top_iff, or_and_right]
    have hH_dis : Disjoint
        {ω | upperRecordTime (fun m ↦ Y' m ω) 1 < lowerRecordTime (fun m ↦ Y' m ω) 1 ∧
          lowerRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧ ω ∈ J}
        {ω | lowerRecordTime (fun m ↦ Y' m ω) 1 < upperRecordTime (fun m ↦ Y' m ω) 1 ∧
          upperRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧ ω ∈ J} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        not_upper_lt_lower_and_lower_lt_upper_one (fun m ↦ Y' m ω) ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩
    rw [hE_eq, measureReal_union hH_dis hH₂m, hP₁, hP₂, toMeasure_real_Ici, sub_sub_cancel,
      toMeasure_real_Iic]
    have hpy₁_eq : (p y₁).toReal = cdf p.toMeasure y₁ - strictCdf p.toMeasure y₁ := by linarith
    have hne1 : 1 - (cdf p.toMeasure y₁ - strictCdf p.toMeasure y₁) ≠ 0 := by linarith
    have hne2 : strictCdf p.toMeasure y₁ ≠ 0 := by linarith
    have hne3 : 1 - cdf p.toMeasure y₁ ≠ 0 := by linarith
    rw [hpy₁_eq]; field_simp; ring
  · refine probReal_eq_zero_of_ae_not <| (ae_forall_mem_support_of_hasLaw hlaw').mono ?_
    rintro ω hωs ⟨hu, hl, hj⟩; apply hcond
    rw [jointRecordVec2_def, Prod.mk.injEq, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl, rfl⟩
    obtain ⟨mu, hmu⟩ := ENat.ne_top_iff_exists.mp hu.ne
    obtain ⟨ml, hml⟩ := ENat.ne_top_iff_exists.mp hl.ne
    exact ⟨hωs 0, (lowerRecordVal_of_eq_coe hml.symm).symm ▸ hωs ml,
      (upperRecordVal_of_eq_coe hmu.symm).symm ▸ hωs mu,
      lowerRecordVal_succ_lt_initial hl, initial_lt_upperRecordVal_succ hu⟩

/-- **Simultaneous discrete joint record law for `n = 2` records**: when both second strong record
times are almost surely finite, `jointRecordVec2 (Y · ω)` has probability mass function
`discreteJointRecordPMF2 p`. -/
theorem probReal_jointRecordVec2_eq_discreteJointRecordPMF2
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) (y₁ y₂ y₃ : ℝ) :
    P.real {ω | jointRecordVec2 (fun m ↦ Y m ω) = (y₁, y₂, y₃)} =
      discreteJointRecordPMF2 p y₁ y₂ y₃ := by
  have hcongr : {ω | jointRecordVec2 (fun m ↦ Y m ω) = (y₁, y₂, y₃)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
        jointRecordVec2 (fun m ↦ Y m ω) = (y₁, y₂, y₃)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_jointRecordVec2_eq_of_lt_top hindep hlaw y₁ y₂ y₃

/-- Nonnegativity of the discrete `n = 2` joint record probability mass function
`discreteJointRecordPMF2 p y₁ y₂ y₃`. -/
theorem discreteJointRecordPMF2_nonneg (p : PMF ℝ) (y₁ y₂ y₃ : ℝ) :
    0 ≤ discreteJointRecordPMF2 p y₁ y₂ y₃ := by
  rw [discreteJointRecordPMF2_def]; classical
  split_ifs with h
  · have h1 : 0 ≤ strictCdf p.toMeasure y₁ := strictCdf_nonneg p.toMeasure y₁
    have h2 : 0 ≤ 1 - cdf p.toMeasure y₁ := sub_nonneg.mpr (cdf_le_one p.toMeasure y₁)
    positivity
  · exact le_rfl

/-- Total mass normalization `HasSum (fun q ↦ discreteJointRecordPMF2 p q.1 q.2.1 q.2.2) 1` when
both second strong record times are almost surely finite. -/
theorem hasSum_discreteJointRecordPMF2
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 1 < ⊤) :
    HasSum (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF2 p q.1 q.2.1 q.2.2) 1 := by
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  have hfin' : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y' m ω) 1 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y' m ω) 1 < ⊤ := by
    filter_upwards [hfin, hae] with ω hω hYeq; rwa [← funext hYeq]
  refine hasSum_pmf_of_ae_mem_countable (measurable_jointRecordVec2 hY'm)
    (p.support_countable.prod (p.support_countable.prod p.support_countable)) (fun q hq ↦ ?_)
    (fun q _ ↦ (probReal_jointRecordVec2_eq_discreteJointRecordPMF2 hindep' hlaw' hfin'
      q.1 q.2.1 q.2.2).symm) ?_
  · rw [Function.mem_support, discreteJointRecordPMF2_def] at hq; classical
    split_ifs at hq with h; exacts [⟨h.1, h.2.1, h.2.2.1⟩, (hq rfl).elim]
  · filter_upwards [hfin', ae_forall_mem_support_of_hasLaw hlaw'] with ω ⟨hu, hl⟩ hωs
    obtain ⟨mu, hmu⟩ := ENat.ne_top_iff_exists.mp hu.ne
    obtain ⟨ml, hml⟩ := ENat.ne_top_iff_exists.mp hl.ne
    rw [jointRecordVec2_def]
    exact ⟨hωs 0, (lowerRecordVal_of_eq_coe hml.symm).symm ▸ hωs ml,
      (upperRecordVal_of_eq_coe hmu.symm).symm ▸ hωs mu⟩
end DiscreteJointLaw2

/-! ### 3. Simultaneous Discrete Joint Law for Three Records (`n = 3`, Proposition 4) -/

section DiscreteJointLaw3
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℕ → Ω → ℝ} {p : PMF ℝ}

private def fourGapProp (Y : ℕ → ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ)
    (S : Set ℝ × Set ℝ × Set ℝ × Set ℝ) (idx : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let t₁ := 1 + idx.1; let t₂ := t₁ + 1 + idx.2.1
  let t₃ := t₂ + 1 + idx.2.2.1; let t₄ := t₃ + 1 + idx.2.2.2
  Y 0 = v.1 ∧ Y t₁ = v.2.1 ∧ Y t₂ = v.2.2.1 ∧ Y t₃ = v.2.2.2.1 ∧ Y t₄ = v.2.2.2.2 ∧
    (∀ m, 1 ≤ m → m < t₁ → Y m ∈ S.1) ∧ (∀ m, t₁ < m → m < t₂ → Y m ∈ S.2.1) ∧
    (∀ m, t₂ < m → m < t₃ → Y m ∈ S.2.2.1) ∧ (∀ m, t₃ < m → m < t₄ → Y m ∈ S.2.2.2)

private lemma probReal_fourGapProp
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (v : ℝ × ℝ × ℝ × ℝ × ℝ) {S : Set ℝ × Set ℝ × Set ℝ × Set ℝ}
    (hS₁ : MeasurableSet S.1) (hS₂ : MeasurableSet S.2.1)
    (hS₃ : MeasurableSet S.2.2.1) (hS₄ : MeasurableSet S.2.2.2) (idx : ℕ × ℕ × ℕ × ℕ) :
    P.real {ω | fourGapProp (fun m ↦ Y m ω) v S idx} =
      (p v.1).toReal * (p v.2.1).toReal * (p v.2.2.1).toReal *
        (p v.2.2.2.1).toReal * (p v.2.2.2.2).toReal *
        (p.toMeasure.real S.1) ^ idx.1 * (p.toMeasure.real S.2.1) ^ idx.2.1 *
        (p.toMeasure.real S.2.2.1) ^ idx.2.2.1 * (p.toMeasure.real S.2.2.2) ^ idx.2.2.2 := by
  let t₁ := 1 + idx.1; let t₂ := t₁ + 1 + idx.2.1
  let t₃ := t₂ + 1 + idx.2.2.1; let t₄ := t₃ + 1 + idx.2.2.2
  let B₅ := extendGapSet (extendGapSet (extendGapSet (extendGapSet
    (extendGapSet (fun _ ↦ univ) 0 v.1 S.1) t₁ v.2.1 S.2.1) t₂ v.2.2.1 S.2.2.1)
    t₃ v.2.2.2.1 S.2.2.2) t₄ v.2.2.2.2 univ
  have hB₅ (m : ℕ) : MeasurableSet (B₅ m) :=
    measurableSet_extendGapSet (measurableSet_extendGapSet (measurableSet_extendGapSet
      (measurableSet_extendGapSet (measurableSet_extendGapSet (fun _ ↦ MeasurableSet.univ)
        0 v.1 hS₁) t₁ v.2.1 hS₂) t₂ v.2.2.1 hS₃) t₃ v.2.2.2.1 hS₄) t₄ v.2.2.2.2
      MeasurableSet.univ m
  have heq : {ω | fourGapProp (fun m ↦ Y m ω) v S idx} =
      {ω | ∀ m ∈ Finset.range (t₄ + 1 + 0), Y m ω ∈ B₅ m} := by
    ext ω; simp only [fourGapProp, mem_ofPred_eq]
    rw [forall_range_extendGapSet_iff, show t₄ = t₃ + 1 + idx.2.2.2 from rfl,
      forall_range_extendGapSet_iff, show t₃ = t₂ + 1 + idx.2.2.1 from rfl,
      forall_range_extendGapSet_iff, show t₂ = t₁ + 1 + idx.2.1 from rfl,
      forall_range_extendGapSet_iff, show t₁ = 0 + 1 + idx.1 by omega,
      forall_range_extendGapSet_iff]
    simp only [Finset.range_zero, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      and_true, mem_univ, zero_add]
    exact ⟨fun ⟨h0, h1, h2, h3, h4, g1, g2, g3, g4⟩ ↦
      ⟨⟨⟨⟨⟨h0, fun m _ hmt1 ↦ g1 m (by omega) hmt1⟩, h1, g2⟩, h2, g3⟩, h3, g4⟩, h4⟩,
      fun ⟨⟨⟨⟨⟨h0, g1⟩, h1, g2⟩, h2, g3⟩, h3, g4⟩, h4⟩ ↦
        ⟨h0, h1, h2, h3, h4, fun m hm1 hmt1 ↦ g1 m (by omega) hmt1, g2, g3, g4⟩⟩
  rw [heq, probReal_forall_mem_of_iIndepFun hindep hlaw _ (fun m _ ↦ hB₅ m),
    prod_range_extendGapSet, show t₄ = t₃ + 1 + idx.2.2.2 from rfl, prod_range_extendGapSet,
    show t₃ = t₂ + 1 + idx.2.2.1 from rfl, prod_range_extendGapSet,
    show t₂ = t₁ + 1 + idx.2.1 from rfl, prod_range_extendGapSet,
    show t₁ = 0 + 1 + idx.1 by omega, prod_range_extendGapSet, Finset.prod_range_zero, pow_zero]
  ring

private lemma tsum_fourGap_geometric {c q₁ q₂ q₃ q₄ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ < 1)
    (hq₃0 : 0 ≤ q₃) (hq₃1 : q₃ < 1) (hq₄0 : 0 ≤ q₄) (hq₄1 : q₄ < 1) :
    (∑' idx : ℕ × ℕ × ℕ × ℕ,
        c * q₁ ^ idx.1 * q₂ ^ idx.2.1 * q₃ ^ idx.2.2.1 * q₄ ^ idx.2.2.2) =
      c * (1 / ((1 - q₁) * (1 - q₂) * (1 - q₃) * (1 - q₄))) := by
  let f₄ : ℕ → ℝ := fun i ↦ q₄ ^ i
  let f₃ : ℕ × ℕ → ℝ := fun a ↦ q₃ ^ a.1 * f₄ a.2
  let f₂ : ℕ × ℕ × ℕ → ℝ := fun a ↦ q₂ ^ a.1 * f₃ a.2
  let f₁ : ℕ × ℕ × ℕ × ℕ → ℝ := fun a ↦ q₁ ^ a.1 * f₂ a.2
  have hf₄_nn (i : ℕ) : 0 ≤ f₄ i := pow_nonneg hq₄0 i
  have hf₃_nn (a : ℕ × ℕ) : 0 ≤ f₃ a := mul_nonneg (pow_nonneg hq₃0 _) (hf₄_nn _)
  have hf₂_nn (a : ℕ × ℕ × ℕ) : 0 ≤ f₂ a := mul_nonneg (pow_nonneg hq₂0 _) (hf₃_nn _)
  have hf₄ : Summable f₄ := summable_geometric_of_lt_one hq₄0 hq₄1
  have hf₃ : Summable f₃ := summable_pow_mul_of_lt_one hq₃0 hq₃1 hf₄_nn hf₄
  have hf₂ : Summable f₂ := summable_pow_mul_of_lt_one hq₂0 hq₂1 hf₃_nn hf₃
  have hrew : (fun idx : ℕ × ℕ × ℕ × ℕ ↦
      c * q₁ ^ idx.1 * q₂ ^ idx.2.1 * q₃ ^ idx.2.2.1 * q₄ ^ idx.2.2.2) =
      fun idx ↦ c * f₁ idx := by ext idx; dsimp only [f₁, f₂, f₃, f₄]; ring
  rw [hrew, tsum_mul_left, tsum_pow_mul_of_lt_one hq₁0 hq₁1 hf₂_nn hf₂,
    tsum_pow_mul_of_lt_one hq₂0 hq₂1 hf₃_nn hf₃, tsum_pow_mul_of_lt_one hq₃0 hq₃1 hf₄_nn hf₄,
    tsum_geometric_of_lt_one hq₄0 hq₄1]
  have h1 : 1 - q₁ ≠ 0 := by linarith
  have h2 : 1 - q₂ ≠ 0 := by linarith
  have h3 : 1 - q₃ ≠ 0 := by linarith
  have h4 : 1 - q₄ ≠ 0 := by linarith
  field_simp

private def orderMilestones3 (r : Fin 6) (x y₁ y₂ z₁ z₂ : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  match r with
  | ⟨0, _⟩ => (x, z₁, z₂, y₁, y₂) | ⟨1, _⟩ => (x, z₁, y₁, y₂, z₂)
  | ⟨2, _⟩ => (x, z₁, y₁, z₂, y₂) | ⟨3, _⟩ => (x, y₁, z₁, y₂, z₂)
  | ⟨4, _⟩ => (x, y₁, z₁, z₂, y₂) | ⟨5, _⟩ => (x, y₁, y₂, z₁, z₂)
private def orderGapSets3 (r : Fin 6) (x y₁ z₁ : ℝ) : Set ℝ × Set ℝ × Set ℝ × Set ℝ :=
  match r with
  | ⟨0, _⟩ => ({x}, Icc x z₁, Ici x, Ici y₁) | ⟨1, _⟩ => ({x}, Icc x z₁, Icc y₁ z₁, Iic z₁)
  | ⟨2, _⟩ => ({x}, Icc x z₁, Icc y₁ z₁, Ici y₁) | ⟨3, _⟩ => ({x}, Icc y₁ x, Icc y₁ z₁, Iic z₁)
  | ⟨4, _⟩ => ({x}, Icc y₁ x, Icc y₁ z₁, Ici y₁) | ⟨5, _⟩ => ({x}, Icc y₁ x, Iic x, Iic z₁)

private lemma recordTimeAtOrder3_and_jointRecordVec3_eq_iff
    {x y₁ y₂ z₁ z₂ : ℝ} (hchain : y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂)
    (r : Fin 6) (Z : ℕ → ℝ) (idx : ℕ × ℕ × ℕ × ℕ) :
    let t₁ := 1 + idx.1; let t₂ := t₁ + 1 + idx.2.1
    let t₃ := t₂ + 1 + idx.2.2.1; let t₄ := t₃ + 1 + idx.2.2.2
    (recordTimeAtOrder3 r t₁ t₂ t₃ t₄ Z ∧ jointRecordVec3 Z = (x, y₁, y₂, z₁, z₂)) ↔
      fourGapProp Z (orderMilestones3 r x y₁ y₂ z₁ z₂) (orderGapSets3 r x y₁ z₁) idx := by
  intro t₁ t₂ t₃ t₄; rcases hchain with ⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩
  fin_cases r <;> dsimp only [orderMilestones3, orderGapSets3, fourGapProp]
  · refine ⟨fun ⟨hr, hj⟩ ↦ ?_, ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hj; simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, g1, g2, g3, g4⟩ := (recordTimeAtOrder3_zero_iff Z _ _ _ _).mp hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
      exact ⟨(recordTimeAtOrder3_zero_iff Z _ _ _ _).mpr ⟨⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩, g1, g2, g3, g4⟩,
        jointRecordVec3_of_recordTimeAtOrder3
          ((recordTimeAtOrder3_zero_iff Z _ _ _ _).mpr ⟨⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩, g1, g2, g3, g4⟩)⟩
  · refine ⟨fun ⟨hr, hj⟩ ↦ ?_, ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hj; simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, g1, g2, g3, g4⟩ := (recordTimeAtOrder3_one_iff Z _ _ _ _).mp hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
      have hr := (recordTimeAtOrder3_one_iff Z _ _ _ _).mpr
        ⟨⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩, g1, g2, g3, g4⟩
      exact ⟨hr, jointRecordVec3_of_recordTimeAtOrder3 hr⟩
  · refine ⟨fun ⟨hr, hj⟩ ↦ ?_, ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hj; simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, g1, g2, g3, g4⟩ := (recordTimeAtOrder3_two_iff Z _ _ _ _).mp hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
      have hr := (recordTimeAtOrder3_two_iff Z _ _ _ _).mpr
        ⟨⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩, g1, g2, g3, g4⟩
      exact ⟨hr, jointRecordVec3_of_recordTimeAtOrder3 hr⟩
  · refine ⟨fun ⟨hr, hj⟩ ↦ ?_, ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hj; simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, g1, g2, g3, g4⟩ := (recordTimeAtOrder3_three_iff Z _ _ _ _).mp hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
      have hr := (recordTimeAtOrder3_three_iff Z _ _ _ _).mpr
        ⟨⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩, g1, g2, g3, g4⟩
      exact ⟨hr, jointRecordVec3_of_recordTimeAtOrder3 hr⟩
  · refine ⟨fun ⟨hr, hj⟩ ↦ ?_, ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hj; simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, g1, g2, g3, g4⟩ := (recordTimeAtOrder3_four_iff Z _ _ _ _).mp hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
      have hr := (recordTimeAtOrder3_four_iff Z _ _ _ _).mpr
        ⟨⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩, g1, g2, g3, g4⟩
      exact ⟨hr, jointRecordVec3_of_recordTimeAtOrder3 hr⟩
  · refine ⟨fun ⟨hr, hj⟩ ↦ ?_, ?_⟩
    · rw [jointRecordVec3_of_recordTimeAtOrder3 hr] at hj; simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, g1, g2, g3, g4⟩ := (recordTimeAtOrder3_five_iff Z _ _ _ _).mp hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, g1, g2, g3, g4⟩
      have hr := (recordTimeAtOrder3_five_iff Z _ _ _ _).mpr
        ⟨⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩, g1, g2, g3, g4⟩
      exact ⟨hr, jointRecordVec3_of_recordTimeAtOrder3 hr⟩

private lemma measurableSet_recordTimeAtOrder3
    (hYm : ∀ n, Measurable (Y n)) (r : Fin 6) (t₁ t₂ t₃ t₄ : ℕ) :
    MeasurableSet {ω | recordTimeAtOrder3 r t₁ t₂ t₃ t₄ (fun m ↦ Y m ω)} := by
  fin_cases r <;> simp_rw [recordTimeAtOrder3_def] <;>
    refine measurableSet_and ?_ (measurableSet_and ?_ (measurableSet_and ?_ ?_)) <;>
    first
    | exact measurableSet_upperRecordTime_eq hYm _ _
    | exact measurableSet_lowerRecordTime_eq hYm _ _

variable [IsProbabilityMeasure P]

private lemma probReal_recordTimeOrder3_and_jointRecordVec3
    (hYm : ∀ n, Measurable (Y n)) (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    {x y₁ y₂ z₁ z₂ : ℝ} (hy₂ : y₂ ∈ p.support) (hz₂ : z₂ ∈ p.support)
    (hchain : y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂) (r : Fin 6) :
    P.real {ω | recordTimeOrder3 r (fun m ↦ Y m ω) ∧
        jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} =
      (p x).toReal * (p y₁).toReal * (p y₂).toReal * (p z₁).toReal * (p z₂).toReal *
        discreteRecordKernel3Term r p x y₁ z₁ := by
  let G : ℕ × ℕ × ℕ × ℕ → Set Ω := fun idx ↦
    {ω | recordTimeAtOrder3 r (1 + idx.1) (1 + idx.1 + 1 + idx.2.1)
        (1 + idx.1 + 1 + idx.2.1 + 1 + idx.2.2.1)
        (1 + idx.1 + 1 + idx.2.1 + 1 + idx.2.2.1 + 1 + idx.2.2.2) (fun m ↦ Y m ω) ∧
      jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)}
  have hjm : MeasurableSet {ω | jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} :=
    (measurable_jointRecordVec3 hYm) (measurableSet_singleton _)
  have hG_meas (idx : ℕ × ℕ × ℕ × ℕ) : MeasurableSet (G idx) :=
    measurableSet_and (measurableSet_recordTimeAtOrder3 hYm r _ _ _ _) hjm
  have hG_dis : Pairwise (Disjoint on G) := fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦
    hab (by obtain ⟨e1, e2, e3, e4⟩ := recordTimeAtOrder3_unique ha.1 hb.1
            exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega))))
  have hunion : {ω | recordTimeOrder3 r (fun m ↦ Y m ω) ∧
        jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} = ⋃ idx, G idx := by
    ext ω; simp only [G, mem_ofPred_eq, mem_iUnion, recordTimeOrder3_iff_exists_gaps]
    exact ⟨fun ⟨⟨i₁, i₂, i₃, i₄, h⟩, hj⟩ ↦ ⟨(i₁, i₂, i₃, i₄), h, hj⟩,
      fun ⟨idx, h, hj⟩ ↦ ⟨⟨idx.1, idx.2.1, idx.2.2.1, idx.2.2.2, h⟩, hj⟩⟩
  rw [hunion, probReal_iUnion_eq_tsum hG_dis hG_meas]
  have hG_eq (idx : ℕ × ℕ × ℕ × ℕ) : G idx =
      {ω | fourGapProp (fun m ↦ Y m ω) (orderMilestones3 r x y₁ y₂ z₁ z₂)
        (orderGapSets3 r x y₁ z₁) idx} :=
    Set.ext fun ω ↦ recordTimeAtOrder3_and_jointRecordVec3_eq_iff hchain r (fun m ↦ Y m ω) idx
  have hSm : MeasurableSet (orderGapSets3 r x y₁ z₁).1 ∧
      MeasurableSet (orderGapSets3 r x y₁ z₁).2.1 ∧
      MeasurableSet (orderGapSets3 r x y₁ z₁).2.2.1 ∧
      MeasurableSet (orderGapSets3 r x y₁ z₁).2.2.2 := by
    fin_cases r <;> dsimp only [orderGapSets3] <;>
      exact ⟨measurableSet_singleton _, measurableSet_Icc,
        by first | exact measurableSet_Icc | exact measurableSet_Ici | exact measurableSet_Iic,
        by first | exact measurableSet_Ici | exact measurableSet_Iic⟩
  have hv_prod : (p (orderMilestones3 r x y₁ y₂ z₁ z₂).1).toReal *
      (p (orderMilestones3 r x y₁ y₂ z₁ z₂).2.1).toReal *
      (p (orderMilestones3 r x y₁ y₂ z₁ z₂).2.2.1).toReal *
      (p (orderMilestones3 r x y₁ y₂ z₁ z₂).2.2.2.1).toReal *
      (p (orderMilestones3 r x y₁ y₂ z₁ z₂).2.2.2.2).toReal =
      (p x).toReal * (p y₁).toReal * (p y₂).toReal * (p z₁).toReal * (p z₂).toReal := by
    fin_cases r <;> dsimp only [orderMilestones3] <;> ring
  simp_rw [hG_eq, probReal_fourGapProp hindep hlaw _ hSm.1 hSm.2.1 hSm.2.2.1 hSm.2.2.2, hv_prod]
  rcases hchain with ⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩
  have hFsy₁ : 0 < strictCdf p.toMeasure y₁ := strictCdf_pos_of_mem_support_lt hy₂ hy₂₁
  have hFsx : strictCdf p.toMeasure y₁ ≤ strictCdf p.toMeasure x :=
    monotone_strictCdf p.toMeasure hy₁x.le
  have hFx : cdf p.toMeasure x ≤ cdf p.toMeasure z₁ := monotone_cdf p.toMeasure hxz₁.le
  have hFz₁ : cdf p.toMeasure z₁ < 1 := cdf_lt_one_of_mem_support_gt hz₂ hz₁₂
  have hrel := strictCdf_add_toReal_pmf_eq_cdf p x
  have hpx_lt : (p x).toReal < 1 := by linarith
  have hS_lt : p.toMeasure.real (orderGapSets3 r x y₁ z₁).1 < 1 ∧
      p.toMeasure.real (orderGapSets3 r x y₁ z₁).2.1 < 1 ∧
      p.toMeasure.real (orderGapSets3 r x y₁ z₁).2.2.1 < 1 ∧
      p.toMeasure.real (orderGapSets3 r x y₁ z₁).2.2.2 < 1 := by
    fin_cases r <;> dsimp only [orderGapSets3] <;>
      refine ⟨by rw [toMeasure_real_singleton]; exact hpx_lt, ?_, ?_, ?_⟩ <;>
      first
      | (rw [toMeasure_real_Icc p (by linarith)]; linarith)
      | (rw [toMeasure_real_Ici]; linarith)
      | (rw [toMeasure_real_Iic]; linarith)
  rw [tsum_fourGap_geometric measureReal_nonneg hS_lt.1 measureReal_nonneg hS_lt.2.1
    measureReal_nonneg hS_lt.2.2.1 measureReal_nonneg hS_lt.2.2.2]
  congr 1
  fin_cases r <;> rw [discreteRecordKernel3Term_def] <;> dsimp only [orderGapSets3] <;>
    simp only [toMeasure_real_singleton, toMeasure_real_Ici, toMeasure_real_Iic,
      toMeasure_real_Icc p hy₁x.le, toMeasure_real_Icc p hxz₁.le,
      toMeasure_real_Icc p (hy₁x.trans hxz₁).le, sub_sub_cancel]

/-- Unconditional discrete `n = 3` joint record law on the event where both third record times are
finite: for every `p : PMF ℝ`, the simultaneous event that `upperRecordTime (Y · ω) 2 < ⊤`,
`lowerRecordTime (Y · ω) 2 < ⊤`, and `jointRecordVec3 (Y · ω) = (x, y₁, y₂, z₁, z₂)` has exact
probability `discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂`. -/
theorem probReal_jointRecordVec3_eq_of_lt_top
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P) (x y₁ y₂ z₁ z₂ : ℝ) :
    P.real {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} =
    discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ := by
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  have hcongr : {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y' m ω) 2 < ⊤ ∧
        lowerRecordTime (fun m ↦ Y' m ω) 2 < ⊤ ∧
        jointRecordVec3 (fun m ↦ Y' m ω) = (x, y₁, y₂, z₁, z₂)} :=
    hae.mono fun ω hω ↦ by simp [funext hω]
  rw [measureReal_congr hcongr, discreteJointRecordPMF3_def]; classical
  split_ifs with hcond
  · rcases hcond with ⟨_, _, hy₂, _, hz₂, hchain⟩
    let H : Fin 6 → Set Ω := fun r ↦ {ω | recordTimeOrder3 r (fun m ↦ Y' m ω) ∧
      jointRecordVec3 (fun m ↦ Y' m ω) = (x, y₁, y₂, z₁, z₂)}
    have hH_dis : Pairwise (Disjoint on H) := fun _ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      recordTimeOrder3_pairwise_disjoint hne (fun m ↦ Y' m ω) ⟨h1.1, h2.1⟩
    have hjm : MeasurableSet {ω | jointRecordVec3 (fun m ↦ Y' m ω) = (x, y₁, y₂, z₁, z₂)} :=
      (measurable_jointRecordVec3 hY'm) (measurableSet_singleton _)
    have hH_meas (r : Fin 6) : MeasurableSet (H r) := by
      have heq : H r = ⋃ idx : ℕ × ℕ × ℕ × ℕ,
          {ω | recordTimeAtOrder3 r (1 + idx.1) (1 + idx.1 + 1 + idx.2.1)
              (1 + idx.1 + 1 + idx.2.1 + 1 + idx.2.2.1)
              (1 + idx.1 + 1 + idx.2.1 + 1 + idx.2.2.1 + 1 + idx.2.2.2) (fun m ↦ Y' m ω) ∧
            jointRecordVec3 (fun m ↦ Y' m ω) = (x, y₁, y₂, z₁, z₂)} := by
        ext ω; simp only [H, mem_ofPred_eq, mem_iUnion, recordTimeOrder3_iff_exists_gaps]
        exact ⟨fun ⟨⟨i₁, i₂, i₃, i₄, h⟩, hj⟩ ↦ ⟨(i₁, i₂, i₃, i₄), h, hj⟩,
          fun ⟨idx, h, hj⟩ ↦ ⟨⟨idx.1, idx.2.1, idx.2.2.1, idx.2.2.2, h⟩, hj⟩⟩
      exact heq ▸ MeasurableSet.iUnion fun _ ↦
        measurableSet_and (measurableSet_recordTimeAtOrder3 hY'm r _ _ _ _) hjm
    have hunion : {ω | upperRecordTime (fun m ↦ Y' m ω) 2 < ⊤ ∧
          lowerRecordTime (fun m ↦ Y' m ω) 2 < ⊤ ∧
          jointRecordVec3 (fun m ↦ Y' m ω) = (x, y₁, y₂, z₁, z₂)} = ⋃ r : Fin 6, H r := by
      ext ω; simp only [H, mem_ofPred_eq, mem_iUnion, ← and_assoc,
        upperRecordTime_two_and_lowerRecordTime_two_lt_top_iff]
      exact ⟨fun ⟨⟨r, hr⟩, hj⟩ ↦ ⟨r, hr, hj⟩, fun ⟨r, hr, hj⟩ ↦ ⟨⟨r, hr⟩, hj⟩⟩
    rw [hunion, measureReal_iUnion_fintype hH_dis hH_meas, discreteRecordKernel3_eq_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      probReal_recordTimeOrder3_and_jointRecordVec3 hY'm hindep' hlaw' hy₂ hz₂ hchain r
  · refine probReal_eq_zero_of_ae_not <| (ae_forall_mem_support_of_hasLaw hlaw').mono ?_
    rintro ω hωs ⟨hu₂, hl₂, hj⟩; apply hcond
    have hch := jointRecordVec3_strictChain hu₂ hl₂
    obtain ⟨mu₁, hmu₁⟩ := ENat.ne_top_iff_exists.mp
      (upperRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hu₂).ne
    obtain ⟨mu₂, hmu₂⟩ := ENat.ne_top_iff_exists.mp hu₂.ne
    obtain ⟨ml₁, hml₁⟩ := ENat.ne_top_iff_exists.mp
      (lowerRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hl₂).ne
    obtain ⟨ml₂, hml₂⟩ := ENat.ne_top_iff_exists.mp hl₂.ne
    rw [jointRecordVec3_def] at hj; simp only [Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hωs 0, (lowerRecordVal_of_eq_coe hml₁.symm).symm ▸ hωs ml₁,
      (lowerRecordVal_of_eq_coe hml₂.symm).symm ▸ hωs ml₂,
      (upperRecordVal_of_eq_coe hmu₁.symm).symm ▸ hωs mu₁,
      (upperRecordVal_of_eq_coe hmu₂.symm).symm ▸ hωs mu₂, hch⟩

/-- **Simultaneous discrete joint record law for `n = 3` records**: when both third strong record
times are almost surely finite, `jointRecordVec3 (Y · ω)` has probability mass function
`discreteJointRecordPMF3 p`. -/
theorem probReal_jointRecordVec3_eq_discreteJointRecordPMF3
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) (x y₁ y₂ z₁ z₂ : ℝ) :
    P.real {ω | jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} =
      discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ := by
  have hcongr : {ω | jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} =ᵐ[P]
      {ω | upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧ lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
        jointRecordVec3 (fun m ↦ Y m ω) = (x, y₁, y₂, z₁, z₂)} :=
    hfin.mono fun _ ⟨hu, hl⟩ ↦ by simp [hu, hl]
  rw [measureReal_congr hcongr]
  exact probReal_jointRecordVec3_eq_of_lt_top hindep hlaw x y₁ y₂ z₁ z₂

/-- Nonnegativity of the discrete `n = 3` joint record probability mass function
`discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂`. -/
theorem discreteJointRecordPMF3_nonneg (p : PMF ℝ) (x y₁ y₂ z₁ z₂ : ℝ) :
    0 ≤ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ := by
  rw [discreteJointRecordPMF3_def]; classical
  split_ifs with h
  · rcases h with ⟨_, _, hy₂, _, hz₂, hy₂₁, hy₁x, hxz₁, hz₁₂⟩
    have hL : 0 ≤ discreteRecordKernel3 p x y₁ z₁ := by
      rw [discreteRecordKernel3_eq_sum]
      exact Finset.sum_nonneg fun r _ ↦ (discreteRecordKernel3Term_pos r
        (strictCdf_pos_of_mem_support_lt hy₂ hy₂₁) (monotone_strictCdf p.toMeasure hy₁x.le)
        (monotone_cdf p.toMeasure hxz₁.le) (cdf_lt_one_of_mem_support_gt hz₂ hz₁₂)).2.le
    positivity
  · exact le_rfl

/-- Total mass normalization
`HasSum (fun q ↦ discreteJointRecordPMF3 p q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) 1` when both
third strong record times are almost surely finite. -/
theorem hasSum_discreteJointRecordPMF3
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) p.toMeasure P)
    (hfin : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y m ω) 2 < ⊤) :
    HasSum (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      discreteJointRecordPMF3 p q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) 1 := by
  obtain ⟨Y', hY'm, hindep', hlaw', hae⟩ := exists_measurable_iIndepFun_hasLaw hindep hlaw
  have hfin' : ∀ᵐ ω ∂P, upperRecordTime (fun m ↦ Y' m ω) 2 < ⊤ ∧
      lowerRecordTime (fun m ↦ Y' m ω) 2 < ⊤ := by
    filter_upwards [hfin, hae] with ω hω hYeq; rwa [← funext hYeq]
  refine hasSum_pmf_of_ae_mem_countable (measurable_jointRecordVec3 hY'm)
    (p.support_countable.prod (p.support_countable.prod
      (p.support_countable.prod (p.support_countable.prod p.support_countable))))
    (fun q hq ↦ ?_)
    (fun q _ ↦ (probReal_jointRecordVec3_eq_discreteJointRecordPMF3 hindep' hlaw' hfin'
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).symm) ?_
  · rw [Function.mem_support, discreteJointRecordPMF3_def] at hq; classical
    split_ifs at hq with h
    exacts [⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, (hq rfl).elim]
  · filter_upwards [hfin', ae_forall_mem_support_of_hasLaw hlaw'] with ω ⟨hu₂, hl₂⟩ hωs
    obtain ⟨mu₁, hmu₁⟩ := ENat.ne_top_iff_exists.mp
      (upperRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hu₂).ne
    obtain ⟨mu₂, hmu₂⟩ := ENat.ne_top_iff_exists.mp hu₂.ne
    obtain ⟨ml₁, hml₁⟩ := ENat.ne_top_iff_exists.mp
      (lowerRecordTime_lt_top_of_le (by decide : 1 ≤ 2) hl₂).ne
    obtain ⟨ml₂, hml₂⟩ := ENat.ne_top_iff_exists.mp hl₂.ne
    rw [jointRecordVec3_def]
    exact ⟨hωs 0, (lowerRecordVal_of_eq_coe hml₁.symm).symm ▸ hωs ml₁,
      (lowerRecordVal_of_eq_coe hml₂.symm).symm ▸ hωs ml₂,
      (upperRecordVal_of_eq_coe hmu₁.symm).symm ▸ hωs mu₁,
      (upperRecordVal_of_eq_coe hmu₂.symm).symm ▸ hωs mu₂⟩
end DiscreteJointLaw3

/-! ### 4. Admissible Record-Time Shuffle Permutations -/

section AdmissibleRecordShufflePerm
/-- Finite set of admissible record-time shuffle permutations `σ : Equiv.Perm (Fin (m + m))`
preserving the internal strict order of both the `m` upper record slots (`Fin.castAdd m`) and the
`m` lower record slots (`Fin.natAdd m`). -/
def admissibleRecordShufflePerm (m : ℕ) : Finset (Equiv.Perm (Fin (m + m))) :=
  Finset.univ.filter fun σ ↦
    StrictMono (fun i : Fin m ↦ σ (Fin.castAdd m i)) ∧
      StrictMono (fun i : Fin m ↦ σ (Fin.natAdd m i))

/-- Definitional unfolding of `admissibleRecordShufflePerm`. -/
theorem admissibleRecordShufflePerm_def (m : ℕ) :
    admissibleRecordShufflePerm m = Finset.univ.filter fun σ ↦
      StrictMono (fun i : Fin m ↦ σ (Fin.castAdd m i)) ∧
        StrictMono (fun i : Fin m ↦ σ (Fin.natAdd m i)) := (rfl)

@[simp, grind =]
theorem mem_admissibleRecordShufflePerm {m : ℕ} {σ : Equiv.Perm (Fin (m + m))} :
    σ ∈ admissibleRecordShufflePerm m ↔
      StrictMono (fun i : Fin m ↦ σ (Fin.castAdd m i)) ∧
        StrictMono (fun i : Fin m ↦ σ (Fin.natAdd m i)) := by
  simp [admissibleRecordShufflePerm_def]

private lemma image_natAdd_eq_compl_image_castAdd {m : ℕ} (σ : Equiv.Perm (Fin (m + m))) :
    Finset.univ.image (fun i : Fin m ↦ σ (Fin.natAdd m i)) =
      (Finset.univ.image (fun i : Fin m ↦ σ (Fin.castAdd m i)))ᶜ := by
  ext x; simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  refine ⟨?_, fun hnot ↦ ?_⟩
  · rintro ⟨i, rfl⟩ j hj
    have hlt := (Fin.castAdd m j).is_lt
    have hval := congrArg Fin.val (σ.injective hj)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  · obtain ⟨k, rfl⟩ := σ.surjective x
    induction k using Fin.addCases with
    | left i => exact (hnot i rfl).elim
    | right j => exact ⟨j, rfl⟩

/-- The number of admissible record-time shuffle permutations of `m` upper and `m` lower records is
`(2 * m).choose m`. -/
theorem card_admissibleRecordShufflePerm (m : ℕ) :
    #(admissibleRecordShufflePerm m) = (2 * m).choose m := by
  let φ : Equiv.Perm (Fin (m + m)) → Finset (Fin (m + m)) :=
    fun σ ↦ Finset.univ.image (σ ∘ Fin.castAdd m)
  have hcard_φ (σ : Equiv.Perm (Fin (m + m))) : #(φ σ) = m := by
    rw [Finset.card_image_of_injective _ (σ.injective.comp (Fin.castAdd_injective m m)),
      Finset.card_univ, Fintype.card_fin]
  have hbij : #(admissibleRecordShufflePerm m) =
      #(Finset.powersetCard m (Finset.univ : Finset (Fin (m + m)))) := by
    refine Finset.card_bij (fun σ _ ↦ φ σ)
      (fun σ _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_φ σ⟩)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ ?_) (fun S hS ↦ ?_)
    · obtain ⟨hu₁, hl₁⟩ := mem_admissibleRecordShufflePerm.mp h₁
      obtain ⟨hu₂, hl₂⟩ := mem_admissibleRecordShufflePerm.mp h₂
      have hcardS := hcard_φ σ₁
      have hcardSc : #(φ σ₁)ᶜ = m := by
        rw [Finset.card_compl, Fintype.card_fin, hcardS, Nat.add_sub_cancel]
      have heq_u : (fun i : Fin m ↦ σ₁ (Fin.castAdd m i)) =
          (fun i : Fin m ↦ σ₂ (Fin.castAdd m i)) :=
        (Finset.orderEmbOfFin_unique hcardS
          (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hu₁).trans
          (Finset.orderEmbOfFin_unique hcardS
            (fun i ↦ heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hu₂).symm
      have hc1 : Finset.univ.image (fun i : Fin m ↦ σ₁ (Fin.natAdd m i)) = (φ σ₁)ᶜ :=
        image_natAdd_eq_compl_image_castAdd σ₁
      have hc2 : Finset.univ.image (fun i : Fin m ↦ σ₂ (Fin.natAdd m i)) = (φ σ₁)ᶜ :=
        (image_natAdd_eq_compl_image_castAdd σ₂).trans (congrArg compl heq.symm)
      have heq_l : (fun i : Fin m ↦ σ₁ (Fin.natAdd m i)) =
          (fun i : Fin m ↦ σ₂ (Fin.natAdd m i)) :=
        (Finset.orderEmbOfFin_unique hcardSc
          (fun i ↦ hc1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hl₁).trans
          (Finset.orderEmbOfFin_unique hcardSc
            (fun i ↦ hc2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hl₂).symm
      ext k; induction k using Fin.addCases with
      | left i => exact congrArg Fin.val (congrFun heq_u i)
      | right j => exact congrArg Fin.val (congrFun heq_l j)
    · have hScard : #S = m := (Finset.mem_powersetCard.mp hS).2
      have hSccard : #Sᶜ = m := by
        rw [Finset.card_compl, Fintype.card_fin, hScard, Nat.add_sub_cancel]
      let f₁ := S.orderEmbOfFin hScard; let f₂ := Sᶜ.orderEmbOfFin hSccard
      let g : Fin (m + m) → Fin (m + m) := Fin.append f₁ f₂
      have hginj : Function.Injective g := by
        intro a b hab
        induction a using Fin.addCases with
        | left i =>
          induction b using Fin.addCases with
          | left j =>
            simp only [g, Fin.append_left] at hab
            exact congrArg (Fin.castAdd m) (f₁.injective hab)
          | right j =>
            simp only [g, Fin.append_left, Fin.append_right] at hab
            exact (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem hSccard j)
              (hab ▸ S.orderEmbOfFin_mem hScard i)).elim
        | right i =>
          induction b using Fin.addCases with
          | left j =>
            simp only [g, Fin.append_left, Fin.append_right] at hab
            exact (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem hSccard i)
              (hab.symm ▸ S.orderEmbOfFin_mem hScard j)).elim
          | right j =>
            simp only [g, Fin.append_right] at hab
            exact congrArg (Fin.natAdd m) (f₂.injective hab)
      let σ : Equiv.Perm (Fin (m + m)) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨σ, mem_admissibleRecordShufflePerm.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [σ, g, Equiv.ofBijective_apply, Fin.append_left]; exact f₁.strictMono
      · simp only [σ, g, Equiv.ofBijective_apply, Fin.append_right]; exact f₂.strictMono
      · refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hScard, hcard_φ])
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simp only [Function.comp_apply, σ, g, Equiv.ofBijective_apply, Fin.append_left]
        exact S.orderEmbOfFin_mem hScard i
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, two_mul]

/-- Factorial ratio formula `((2 * m)!) / (m !)^2` over `ℝ` for the number of admissible
record-time shuffle permutations. -/
theorem card_admissibleRecordShufflePerm_eq_div_factorial (m : ℕ) :
    (#(admissibleRecordShufflePerm m) : ℝ) =
      ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) := by
  rw [card_admissibleRecordShufflePerm]
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega] at hfac
  have hcast : (((2 * m).choose m : ℝ) * ((m.factorial : ℝ) ^ 2)) = ((2 * m).factorial : ℝ) := by
    rw [sq, ← mul_assoc]; exact_mod_cast hfac
  exact (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr m.factorial_ne_zero))).mpr hcast

/-- Factorial ratio formula `((2 * (n - 1))!) / ((n - 1)!)^2` over `ℝ` for the `n - 1` positive-rank
upper and lower record times associated with `n` records. -/
theorem card_admissibleRecordShufflePerm_pred_eq_div_factorial (n : ℕ) :
    (#(admissibleRecordShufflePerm (n - 1)) : ℝ) =
      ((2 * (n - 1)).factorial : ℝ) / (((n - 1).factorial : ℝ) ^ 2) :=
  card_admissibleRecordShufflePerm_eq_div_factorial (n - 1)

private lemma upperRecordTime_strictMonoOn {Y : ℕ → ℝ} {m : ℕ} (hu : upperRecordTime Y m < ⊤) :
    ∀ {a b : ℕ}, a < b → b ≤ m → upperRecordTime Y a < upperRecordTime Y b := by
  intro a b hab hbm; induction b with
  | zero => omega
  | succ b ih =>
    have hstep : upperRecordTime Y b < upperRecordTime Y (b + 1) :=
      upperRecordTime_lt_succ_of_lt_top (upperRecordTime_lt_top_of_le (by omega) hu)
    rcases lt_or_eq_of_le (by omega : a ≤ b) with hlt | heq
    · exact (ih hlt (by omega)).trans hstep
    · exact heq ▸ hstep
private lemma strictMono_upperRecordTime_fin {Y : ℕ → ℝ} {m : ℕ} (hu : upperRecordTime Y m < ⊤) :
    StrictMono (fun i : Fin m ↦ upperRecordTime Y (i.1 + 1)) :=
  fun _ j hij ↦ upperRecordTime_strictMonoOn hu (Nat.add_lt_add_right hij 1) j.2
private lemma strictMono_lowerRecordTime_fin {Y : ℕ → ℝ} {m : ℕ} (hl : lowerRecordTime Y m < ⊤) :
    StrictMono (fun i : Fin m ↦ lowerRecordTime Y (i.1 + 1)) := by
  simp_rw [lowerRecordTime_eq_upperRecordTime_neg] at hl ⊢
  exact strictMono_upperRecordTime_fin hl

/-- Whenever `upperRecordTime Y m < ⊤` and `lowerRecordTime Y m < ⊤`, there exists a unique
admissible shuffle permutation `σ ∈ admissibleRecordShufflePerm m` sorting the `2 * m` positive-rank
upper and lower record times into strictly increasing order. -/
theorem existsUnique_admissibleRecordShufflePerm_of_lt_top {Y : ℕ → ℝ} {m : ℕ}
    (hu : upperRecordTime Y m < ⊤) (hl : lowerRecordTime Y m < ⊤) :
    ∃! σ ∈ admissibleRecordShufflePerm m,
      StrictMono (fun r : Fin (m + m) ↦
        (Fin.append (fun i : Fin m ↦ upperRecordTime Y (i.1 + 1))
          (fun i : Fin m ↦ lowerRecordTime Y (i.1 + 1))) (σ.symm r)) := by
  let u : Fin m → ℕ∞ := fun i ↦ upperRecordTime Y (i.1 + 1)
  let l : Fin m → ℕ∞ := fun i ↦ lowerRecordTime Y (i.1 + 1)
  let T : Fin (m + m) → ℕ∞ := Fin.append u l
  have hu_mono : StrictMono u := strictMono_upperRecordTime_fin hu
  have hl_mono : StrictMono l := strictMono_lowerRecordTime_fin hl
  have hT_inj : Function.Injective T := by
    intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [T, Fin.append_left] at hab
        exact congrArg (Fin.castAdd m) (hu_mono.injective hab)
      | right j =>
        simp only [T, Fin.append_left, Fin.append_right, u, l] at hab; have hi := i.2
        exact (upperRecordTime_succ_ne_lowerRecordTime_succ
          (upperRecordTime_lt_top_of_le (by omega) hu) hab).elim
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [T, Fin.append_left, Fin.append_right, u, l] at hab; have hj := j.2
        exact (upperRecordTime_succ_ne_lowerRecordTime_succ
          (upperRecordTime_lt_top_of_le (by omega) hu) hab.symm).elim
      | right j =>
        simp only [T, Fin.append_right] at hab
        exact congrArg (Fin.natAdd m) (hl_mono.injective hab)
  let σ : Equiv.Perm (Fin (m + m)) := (Tuple.sort T).symm
  have hσ_mono : StrictMono (fun r : Fin (m + m) ↦ T (σ.symm r)) := by
    change StrictMono (T ∘ Tuple.sort T)
    exact (Tuple.monotone_sort T).strictMono_of_injective (hT_inj.comp (Tuple.sort T).injective)
  have hσ_adm : σ ∈ admissibleRecordShufflePerm m := by
    refine mem_admissibleRecordShufflePerm.mpr ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · refine hσ_mono.lt_iff_lt.mp ?_
      simp only [σ, Equiv.symm_symm, Equiv.apply_symm_apply, T, Fin.append_left]
      exact hu_mono hij
    · refine hσ_mono.lt_iff_lt.mp ?_
      simp only [σ, Equiv.symm_symm, Equiv.apply_symm_apply, T, Fin.append_right]
      exact hl_mono hij
  refine ⟨σ, ⟨hσ_adm, hσ_mono⟩, fun τ ⟨_, hτ_mono⟩ ↦ ?_⟩
  have heq : (T ∘ τ.symm) = (T ∘ σ.symm) :=
    Tuple.unique_monotone hτ_mono.monotone hσ_mono.monotone
  exact Equiv.symm_bijective.injective (Equiv.ext fun r ↦ hT_inj (congrFun heq r))
end AdmissibleRecordShufflePerm

end Papers.arxiv_2109_04577
