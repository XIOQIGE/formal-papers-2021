module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Order.Monotone

/-!
# The Cone `L₂↑` of Monotone Square-Integrable Functions on `(0, 1)`

This module sets up the Hilbert space `L₂ = L²((0, 1), du)` (`L2Unit`), the closed convex cone
`L₂↑` (`InL2Monotone` / `L2Monotone`) of square-integrable equivalence classes admitting a
non-decreasing version, the canonical right-continuous representative on `(0, 1)` (Remark 1.1 of
`arXiv:2102.10943`), the distinct-values count `♯f` (`distinctValuesCount`), and the step-function
test vectors `h_{u,v} = 𝟙_{[(u+v)/2, v)} - 𝟙_{[u, (u+v)/2)}` (`testStep`).

## Main declarations

* `Papers.«arxiv-2102.10943».unitIntervalMeasure`: Lebesgue measure restricted to `(0, 1)`.
* `Papers.«arxiv-2102.10943».L2Unit`: the Hilbert space `L²(unitIntervalMeasure)`.
* `Papers.«arxiv-2102.10943».InL2Monotone`, `Papers.«arxiv-2102.10943».L2Monotone`: the cone `L₂↑`.
* `Papers.«arxiv-2102.10943».rightContVersion`, `Papers.«arxiv-2102.10943».unique_rightContVersion`:
  canonical right-continuous monotone version on `(0, 1)` and its uniqueness.
* `Papers.«arxiv-2102.10943».distinctValuesCount`: number of distinct values `♯f : ℕ∞`.
* `Papers.«arxiv-2102.10943».testStep`: antisymmetric step function `h_{u,v}` on `[u, v)`.

## Source correspondence

* `Konarovskyi.tex`, Section 1 (`rem_right_continuous_version`) and
  Section 3 (`h_{u,v}`).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

/-! ### Base Hilbert space `L₂((0, 1), du)` and indicator / step test vectors -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num

/-- The Hilbert space `L₂ = L²((0, 1), du)`. -/
abbrev L2Unit := Lp ℝ 2 unitIntervalMeasure

/-- The `L₂` element represented by the indicator `𝟙_s` of a measurable set `s ⊆ ℝ`. -/
def indicatorL2 (s : Set ℝ) (hs : MeasurableSet s) : L2Unit :=
  indicatorConstLp 2 hs (measure_ne_top unitIntervalMeasure s) 1

theorem indicatorL2_def (s : Set ℝ) (hs : MeasurableSet s) :
    indicatorL2 s hs = indicatorConstLp 2 hs (measure_ne_top unitIntervalMeasure s) 1 := rfl

theorem indicatorL2_ae_eq (s : Set ℝ) (hs : MeasurableSet s) :
    (indicatorL2 s hs : ℝ → ℝ) =ᵐ[unitIntervalMeasure] s.indicator fun _ ↦ (1 : ℝ) :=
  indicatorConstLp_coeFn

theorem inner_indicatorL2_left (f : L2Unit) {s : Set ℝ} (hs : MeasurableSet s) :
    ⟪indicatorL2 s hs, f⟫_ℝ = ∫ u in s, (f : ℝ → ℝ) u ∂unitIntervalMeasure := by
  rw [indicatorL2_def, L2.inner_indicatorConstLp_eq_setIntegral_inner]
  refine setIntegral_congr_fun hs fun u _ ↦ ?_
  simp

theorem inner_indicatorL2_right (f : L2Unit) {s : Set ℝ} (hs : MeasurableSet s) :
    ⟪f, indicatorL2 s hs⟫_ℝ = ∫ u in s, (f : ℝ → ℝ) u ∂unitIntervalMeasure := by
  rw [real_inner_comm, inner_indicatorL2_left f hs]

theorem inner_indicatorL2_indicatorL2 {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ⟪indicatorL2 s hs, indicatorL2 t ht⟫_ℝ = unitIntervalMeasure.real (s ∩ t) := by
  rw [indicatorL2_def, indicatorL2_def,
    L2.inner_indicatorConstLp_indicatorConstLp hs ht
      (measure_ne_top unitIntervalMeasure s) (measure_ne_top unitIntervalMeasure t)]
  simp

theorem norm_indicatorL2_sq {s : Set ℝ} (hs : MeasurableSet s) :
    ‖indicatorL2 s hs‖ ^ 2 = unitIntervalMeasure.real s := by
  rw [← real_inner_self_eq_norm_sq, inner_indicatorL2_indicatorL2 hs hs, Set.inter_self]

/-- The test step function `h_{u,v} = 𝟙_{[(u+v)/2, v)} - 𝟙_{[u, (u+v)/2)}` in `L₂`. -/
def testStep (u v : ℝ) : L2Unit :=
  indicatorL2 (Set.Ico ((u + v) / 2) v) measurableSet_Ico -
    indicatorL2 (Set.Ico u ((u + v) / 2)) measurableSet_Ico

theorem testStep_def (u v : ℝ) :
    testStep u v =
      indicatorL2 (Set.Ico ((u + v) / 2) v) measurableSet_Ico -
        indicatorL2 (Set.Ico u ((u + v) / 2)) measurableSet_Ico := rfl

theorem inner_testStep_left (f : L2Unit) (u v : ℝ) :
    ⟪f, testStep u v⟫_ℝ =
      (∫ w in Set.Ico ((u + v) / 2) v, (f : ℝ → ℝ) w ∂unitIntervalMeasure) -
        ∫ w in Set.Ico u ((u + v) / 2), (f : ℝ → ℝ) w ∂unitIntervalMeasure := by
  rw [testStep_def, inner_sub_right, inner_indicatorL2_right, inner_indicatorL2_right]

/-! ### The cone `L₂↑` (`InL2Monotone` / `L2Monotone`) and right-continuous versions -/

/-- Predicate asserting that `f ∈ L₂((0, 1), du)` admits a non-decreasing representative on
`(0, 1)`. -/
def InL2Monotone (f : L2Unit) : Prop :=
  ∃ g : ℝ → ℝ, MonotoneOn g (Set.Ioo 0 1) ∧ (f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] g

theorem inL2Monotone_def (f : L2Unit) :
    InL2Monotone f =
      ∃ g : ℝ → ℝ, MonotoneOn g (Set.Ioo 0 1) ∧ (f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] g := rfl

/-- The closed convex cone `L₂↑` of non-decreasing elements in `L₂((0, 1), du)`. -/
abbrev L2Monotone := {f : L2Unit // InL2Monotone f}

/-- Constant function `c` as an element of `L₂((0, 1), du)`. -/
def constL2 (c : ℝ) : L2Unit := Lp.const 2 unitIntervalMeasure c

theorem constL2_def (c : ℝ) : constL2 c = Lp.const 2 unitIntervalMeasure c := rfl

theorem constL2_ae_eq (c : ℝ) : (constL2 c : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun _ ↦ c :=
  Lp.coeFn_const 2 unitIntervalMeasure c

theorem inL2Monotone_constL2 (c : ℝ) : InL2Monotone (constL2 c) :=
  ⟨fun _ ↦ c, fun _ _ _ _ _ ↦ le_rfl, constL2_ae_eq c⟩

/-- Canonical right-continuous monotone representative of `f ∈ L₂↑` on `(0, 1)` (extended by `0`
outside `(0, 1)`). -/
def rightContVersion (f : L2Unit) : ℝ → ℝ := by
  classical
  exact if hf : InL2Monotone f then
    let g := Classical.choose hf
    fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then sInf (g '' Set.Ioo u 1) else 0
  else 0

private lemma rightInf_nonempty_bddBelow {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo 0 1))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (g '' Set.Ioo u 1).Nonempty ∧ BddBelow (g '' Set.Ioo u 1) := by
  refine ⟨⟨g ((u + 1) / 2), (u + 1) / 2, ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩, rfl⟩, ?_⟩
  refine ⟨g u, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hg hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1.le

private lemma rightInf_monotoneOn {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo 0 1)) :
    MonotoneOn (fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then sInf (g '' Set.Ioo u 1) else 0)
      (Set.Ioo 0 1) := by
  intro u hu v hv huv
  simp only [hu, hv, ↓reduceIte]
  obtain ⟨hne_v, hbdd_v⟩ := rightInf_nonempty_bddBelow hg hv
  obtain ⟨_, hbdd_u⟩ := rightInf_nonempty_bddBelow hg hu
  exact csInf_le_csInf hbdd_u hne_v (Set.image_mono (Set.Ioo_subset_Ioo_left huv))

private lemma rightInf_rightContinuousWithinAt {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo 0 1))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then sInf (g '' Set.Ioo x 1) else 0)
      (Set.Ici u) u := by
  let h : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then sInf (g '' Set.Ioo x 1) else 0
  have hh_mono : MonotoneOn h (Set.Ioo 0 1) := rightInf_monotoneOn hg
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hne_u, hbdd_u⟩ := rightInf_nonempty_bddBelow hg hu
  have hlt : sInf (g '' Set.Ioo u 1) < sInf (g '' Set.Ioo u 1) + ε := lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨w, hw, rfl⟩, hgw⟩ := (csInf_lt_iff hbdd_u hne_u).mp hlt
  have hw01 : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans hw.1, hw.2⟩
  refine ⟨w - u, sub_pos.mpr hw.1, fun x hx hdist ↦ ?_⟩
  have hux : u ≤ x := hx
  have hxw : x < w := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hux)] at hdist
    linarith
  have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans_le hux, hxw.trans hw.2⟩
  have hle1 : h u ≤ h x := hh_mono hu hx01 hux
  have hle2 : h x ≤ g w := by
    simp only [h, hx01, ↓reduceIte]
    obtain ⟨_, hbdd_x⟩ := rightInf_nonempty_bddBelow hg hx01
    exact csInf_le hbdd_x ⟨w, ⟨hxw, hw.2⟩, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  simp only [h, hu, ↓reduceIte] at hle1 ⊢
  linarith

private lemma rightInf_eq_of_continuousWithinAt {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioo 0 1))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hc : ContinuousWithinAt g (Set.Ioo 0 1) u) :
    sInf (g '' Set.Ioo u 1) = g u := by
  obtain ⟨hne_u, hbdd_u⟩ := rightInf_nonempty_bddBelow hg hu
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
    let x := min (u + δ / 2) ((u + 1) / 2)
    have hux : u < x := lt_min (by linarith) (by linarith [hu.2])
    have hx1 : x < 1 := (min_le_right _ _).trans_lt (by linarith [hu.2])
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans hux, hx1⟩
    have hdist : dist x u < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hux)]
      linarith [min_le_left (u + δ / 2) ((u + 1) / 2)]
    have hgx := hball hx01 hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg hu hx01 hux.le))] at hgx
    exact (csInf_le hbdd_u ⟨x, ⟨hux, hx1⟩, rfl⟩).trans (by linarith)
  · refine le_csInf hne_u ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hg hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1.le

private lemma rightContVersion_of_pos {f : L2Unit} (hf : InL2Monotone f) :
    rightContVersion f =
      fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then sInf ((Classical.choose hf) '' Set.Ioo u 1) else 0 :=
  dite_eq_left hf

private lemma rightContVersion_of_neg {f : L2Unit} (hf : ¬ InL2Monotone f) :
    rightContVersion f = 0 :=
  dite_eq_right hf

/-- `rightContVersion f` is non-decreasing on `(0, 1)` whenever `f ∈ L₂↑`. -/
theorem monotoneOn_rightContVersion {f : L2Unit} (hf : InL2Monotone f) :
    MonotoneOn (rightContVersion f) (Set.Ioo 0 1) := by
  rw [rightContVersion_of_pos hf]
  exact rightInf_monotoneOn (Classical.choose_spec hf).1

/-- `rightContVersion f` is right-continuous at every `u ∈ (0, 1)` whenever `f ∈ L₂↑`. -/
theorem rightContinuousWithinAt_rightContVersion {f : L2Unit} (hf : InL2Monotone f)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (rightContVersion f) (Set.Ici u) u := by
  rw [rightContVersion_of_pos hf]
  exact rightInf_rightContinuousWithinAt (Classical.choose_spec hf).1 hu

/-- `rightContVersion f` agrees almost everywhere with `f` on `(0, 1)`. -/
theorem ae_eq_rightContVersion {f : L2Unit} (hf : InL2Monotone f) :
    (f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] rightContVersion f := by
  have hdef := rightContVersion_of_pos hf
  have hg := (Classical.choose_spec hf).1
  have hae := (Classical.choose_spec hf).2
  have hcnt : ({u ∈ Set.Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt (Classical.choose hf)
      (Set.Ioo 0 1) u}).Countable := hg.countable_not_continuousWithinAt
  have hnull : unitIntervalMeasure
      {u ∈ Set.Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt (Classical.choose hf) (Set.Ioo 0 1) u} =
      0 := by
    rw (occs := [1]) [unitIntervalMeasure_def]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hcnt.measure_zero volume).le)
      bot_le
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo,
    compl_mem_ae_iff.mpr hnull] with u hu_eq hu01 hu_cont
  rw [hu_eq, hdef]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hu01, true_and, not_not] at hu_cont
  simp only [hu01, ↓reduceIte]
  exact (rightInf_eq_of_continuousWithinAt hg hu01 hu_cont).symm

theorem memLp_rightContVersion {f : L2Unit} (hf : InL2Monotone f) :
    MemLp (rightContVersion f) 2 unitIntervalMeasure :=
  (Lp.memLp f).ae_eq (ae_eq_rightContVersion hf)

theorem toLp_rightContVersion {f : L2Unit} (hf : InL2Monotone f) :
    (memLp_rightContVersion hf).toLp (rightContVersion f) = f := by
  apply Lp.ext
  exact (memLp_rightContVersion hf).coeFn_toLp.trans (ae_eq_rightContVersion hf).symm

/-- `rightContVersion f` is Borel measurable for every `f : L₂`. -/
theorem measurable_rightContVersion (f : L2Unit) : Measurable (rightContVersion f) := by
  by_cases hf : InL2Monotone f
  · have hmono : Monotone (fun u : Set.Ioo (0 : ℝ) 1 ↦ rightContVersion f u.1) :=
      fun a b hab ↦ monotoneOn_rightContVersion hf a.2 b.2 hab
    have heq : rightContVersion f =
        Function.extend Subtype.val (fun u : Set.Ioo (0 : ℝ) 1 ↦ rightContVersion f u.1)
          (fun _ ↦ 0) := by
      ext u
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · exact (Subtype.val_injective.extend_apply
          (fun v : Set.Ioo (0 : ℝ) 1 ↦ rightContVersion f v.1) (fun _ ↦ 0) ⟨u, hu⟩).symm
      · have h0 : rightContVersion f u = 0 := by
          rw [rightContVersion_of_pos hf]
          exact ite_eq_right fun h ↦ absurd h hu
        rw [h0, Function.extend_apply' _ _ _ (by simpa using hu)]
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurable_extend hmono.measurable
      measurable_const
  · rw [rightContVersion_of_neg hf]
    exact measurable_zero

/-- **Remark 1.1 (`rem_right_continuous_version`)**: Any two right-continuous functions on
`(0, 1)` that agree `unitIntervalMeasure`-almost everywhere coincide pointwise on `(0, 1)`. -/
theorem unique_rightContVersion {h₁ h₂ : ℝ → ℝ}
    (hr₁ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt h₁ (Set.Ici u) u)
    (hr₂ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt h₂ (Set.Ici u) u)
    (hae : h₁ =ᵐ[unitIntervalMeasure] h₂) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, h₁ u = h₂ u := by
  intro u hu
  by_contra hne
  have hcont : ContinuousWithinAt (fun x ↦ h₁ x - h₂ x) (Set.Ici u) u :=
    (hr₁ u hu).sub (hr₂ u hu)
  have hpos : 0 < |h₁ u - h₂ u| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp hcont (|h₁ u - h₂ u| / 2) (half_pos hpos)
  let b := min (u + δ) 1
  have hub : u < b := lt_min (by linarith) hu.2
  have hvol : 0 < unitIntervalMeasure (Set.Ioo u b) := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hu.1.le (min_le_right _ _)), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hub)
  have hex : ∃ x ∈ Set.Ioo u b, h₁ x = h₂ x := by
    by_contra hall
    push Not at hall
    have hsub : Set.Ioo u b ⊆ {x | h₁ x ≠ h₂ x} := fun x hx ↦ hall x hx
    have hzero : unitIntervalMeasure {x | h₁ x ≠ h₂ x} = 0 := ae_iff.mp hae
    exact hvol.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)
  obtain ⟨x, hx, hxeq⟩ := hex
  have hdist : dist x u < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2.trans_le (min_le_left (u + δ) 1)]
  have hdiff := hball hx.1.le hdist
  rw [Real.dist_eq, hxeq, sub_self, zero_sub, abs_neg] at hdiff
  linarith

theorem rightContVersion_eq_of_monotoneOn {f : L2Unit} {h : ℝ → ℝ}
    (hm : MonotoneOn h (Set.Ioo 0 1))
    (hr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt h (Set.Ici u) u)
    (hout : ∀ u ∉ Set.Ioo (0 : ℝ) 1, h u = 0)
    (hae : (f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] h) :
    rightContVersion f = h := by
  have hf : InL2Monotone f := ⟨h, hm, hae⟩
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · exact unique_rightContVersion
      (fun x hx ↦ rightContinuousWithinAt_rightContVersion hf hx) hr
      ((ae_eq_rightContVersion hf).symm.trans hae) u hu
  · rw [rightContVersion_of_pos hf]
    exact (ite_eq_right fun h ↦ absurd h hu).trans (hout u hu).symm

@[simp]
theorem rightContVersion_constL2 (c : ℝ) :
    rightContVersion (constL2 c) = (Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ c := by
  refine rightContVersion_eq_of_monotoneOn
    (fun _ hu _ hv _ ↦ by simp [hu, hv])
    (fun u hu ↦ ?_)
    (fun u hu ↦ Set.indicator_of_notMem hu _)
    ((constL2_ae_eq c).trans ?_)
  · refine ((continuous_const (y := c)).continuousWithinAt
        (s := Set.Ici u) (x := u)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hu.1 hu.2)) fun x hx ↦
        Set.indicator_of_mem hx fun _ ↦ c)
      (Set.indicator_of_mem hu fun _ ↦ c)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp [hu]

/-- Canonical extension of `rightContVersion f` to `[0, 1]`, setting `f(0) = inf_{(0,1)} f` and
`f(1) = sup_{(0,1)} f`. -/
def rightContExt01 (f : L2Unit) (u : ℝ) : ℝ :=
  if u = 0 then sInf ((rightContVersion f) '' Set.Ioo 0 1)
  else if u = 1 then sSup ((rightContVersion f) '' Set.Ioo 0 1)
  else rightContVersion f u

theorem rightContExt01_def (f : L2Unit) (u : ℝ) :
    rightContExt01 f u =
      if u = 0 then sInf ((rightContVersion f) '' Set.Ioo 0 1)
      else if u = 1 then sSup ((rightContVersion f) '' Set.Ioo 0 1)
      else rightContVersion f u := rfl

theorem rightContExt01_of_mem_Ioo (f : L2Unit) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    rightContExt01 f u = rightContVersion f u := by
  rw [rightContExt01_def, ite_eq_right fun h ↦ absurd h hu.1.ne',
    ite_eq_right fun h ↦ absurd h hu.2.ne]

/-! ### Number of distinct values `♯f` (`distinctValuesCount`) -/

/-- The number of distinct values `♯f : ℕ∞` taken by the right-continuous version of `f` on
`(0, 1)`. -/
def distinctValuesCount (f : L2Unit) : ENat :=
  Set.encard ((rightContVersion f) '' Set.Ioo 0 1)

theorem distinctValuesCount_def (f : L2Unit) :
    distinctValuesCount f = Set.encard ((rightContVersion f) '' Set.Ioo 0 1) := rfl

theorem distinctValuesCount_pos (f : L2Unit) : 1 ≤ distinctValuesCount f := by
  rw [distinctValuesCount_def, Order.one_le_iff_ne_zero, Set.encard_ne_zero]
  exact ⟨rightContVersion f (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩

theorem distinctValuesCount_constL2 (c : ℝ) : distinctValuesCount (constL2 c) = 1 := by
  rw [distinctValuesCount_def, rightContVersion_constL2]
  have himg : ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ c) '' Set.Ioo 0 1 = {c} := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; simp [hu]
    · rintro rfl; exact ⟨1 / 2, by norm_num, by norm_num⟩
  rw [himg, Set.encard_singleton]

theorem distinctValuesCount_eq_top_iff_infinite (f : L2Unit) :
    distinctValuesCount f = ⊤ ↔ ((rightContVersion f) '' Set.Ioo 0 1).Infinite :=
  Set.encard_eq_top_iff

theorem distinctValuesCount_ne_top_iff_finite (f : L2Unit) :
    distinctValuesCount f ≠ ⊤ ↔ ((rightContVersion f) '' Set.Ioo 0 1).Finite :=
  Set.encard_ne_top_iff

end Papers.arxiv_2102_10943
