module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Singular Sturm–Liouville Quasi-Derivatives, Carathéodory IVPs, and Solution Space

This module establishes the foundational coefficient, measure, quasi-derivative, Wronskian,
and Carathéodory initial-value theory for general singular three-coefficient Sturm–Liouville
differential expressions on an arbitrary open interval `(a, b) ⊆ ℝ` (`a, b : EReal`) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».openInterval`, `Papers.«arxiv-2110.15913».rightFilter`,
  `Papers.«arxiv-2110.15913».leftFilter`, `Papers.«arxiv-2110.15913».Hypothesis2_1`,
  `Papers.«arxiv-2110.15913».slMeasure`, `Papers.«arxiv-2110.15913».SLHilbert`,
  `Papers.«arxiv-2110.15913».reflectHilbert`, `Papers.«arxiv-2110.15913».conjLp`: open
  intervals `(a, b) ⊆ ℝ`, endpoint filters, Hypothesis 2.1 local integrability assumptions, and
  the weighted Hilbert space `L²((a, b); r dx)`.
* `Papers.«arxiv-2110.15913».IsQuasiDiffPair`, `Papers.«arxiv-2110.15913».IsSLQuasiSol`,
  `Papers.«arxiv-2110.15913».slWronskian`, `Papers.«arxiv-2110.15913».slWronskian_sub_eq_integral`:
  locally absolutely continuous quasi-derivative pairs, global Carathéodory Sturm–Liouville
  solutions, uniqueness, classical `C¹` bridge, and Lagrange's identity.

## Source correspondence

* `main.tex`, Section 2 (lines 478–510):
  - Hypothesis 2.1 (`\label{h2.1}`): `Hypothesis2_1`, `slMeasure`, `SLHilbert`.
  - Differential expression, quasi-derivatives, and Wronskian (`\label{2.1}`, `(504)`):
    `IsQuasiDiffPair`, `IsSLQuasiSol`, `slWronskian`, `slWronskian_sub_eq_integral`.

## Formalization notes

None.
-/
public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. General Open Intervals `(a, b) ⊆ ℝ`, Endpoint Filters, and Hypothesis 2.1 -/

/-- The open real interval `(a, b) ⊆ ℝ` associated with extended-real endpoints `a, b : EReal`. -/
@[expose] def openInterval (a b : EReal) : Set ℝ :=
  {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}

/-- Definitional unfolding of `openInterval`. -/
theorem openInterval_def (a b : EReal) :
    openInterval a b = {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := rfl

@[simp, grind =]
theorem mem_openInterval_iff {a b : EReal} {x : ℝ} :
    x ∈ openInterval a b ↔ a < (x : EReal) ∧ (x : EReal) < b := Iff.rfl

/-- Right-hand endpoint filter `x ↓ a` in `ℝ` for `a : EReal`. -/
@[expose] def rightFilter (a : EReal) : Filter ℝ :=
  Filter.comap ((↑) : ℝ → EReal) (nhdsWithin a (Set.Ioi a))

/-- Definitional unfolding of `rightFilter`. -/
theorem rightFilter_def (a : EReal) :
    rightFilter a = Filter.comap ((↑) : ℝ → EReal) (nhdsWithin a (Set.Ioi a)) := rfl

/-- Left-hand endpoint filter `x ↑ b` in `ℝ` for `b : EReal`. -/
@[expose] def leftFilter (b : EReal) : Filter ℝ :=
  Filter.comap ((↑) : ℝ → EReal) (nhdsWithin b (Set.Iio b))

/-- Definitional unfolding of `leftFilter`. -/
theorem leftFilter_def (b : EReal) :
    leftFilter b = Filter.comap ((↑) : ℝ → EReal) (nhdsWithin b (Set.Iio b)) := rfl

@[simp]
theorem openInterval_coe_coe (a₀ b₀ : ℝ) :
    openInterval (a₀ : EReal) (b₀ : EReal) = Set.Ioo a₀ b₀ := by
  ext x; simp [openInterval]

@[simp]
theorem openInterval_bot_top : openInterval ⊥ ⊤ = Set.univ := by
  ext x; simp [openInterval, EReal.bot_lt_coe, EReal.coe_lt_top]

@[simp]
theorem openInterval_bot_coe (b₀ : ℝ) : openInterval ⊥ (b₀ : EReal) = Set.Iio b₀ := by
  ext x; simp [openInterval, EReal.bot_lt_coe]

@[simp]
theorem openInterval_coe_top (a₀ : ℝ) : openInterval (a₀ : EReal) ⊤ = Set.Ioi a₀ := by
  ext x; simp [openInterval, EReal.coe_lt_top]

@[simp]
theorem rightFilter_coe (a₀ : ℝ) : rightFilter (a₀ : EReal) = nhdsWithin a₀ (Set.Ioi a₀) := by
  rw [rightFilter, nhdsWithin, Filter.comap_inf,
    ← EReal.isEmbedding_coe.nhds_eq_comap]
  congr 1
  ext x; simp

@[simp]
theorem rightFilter_bot : rightFilter ⊥ = Filter.atBot := by
  ext s
  simp only [rightFilter, Filter.mem_comap, mem_nhdsWithin_iff_exists_mem_nhds_inter,
    Filter.mem_atBot_sets]
  constructor
  · rintro ⟨t, ⟨U, hU, hUt⟩, hts⟩
    obtain ⟨b, _, hb⟩ := EReal.nhds_bot_basis.mem_iff.mp hU
    refine ⟨b - 1, fun x hxb ↦ hts (hUt ⟨hb ?_, EReal.bot_lt_coe x⟩)⟩
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · rintro ⟨b, hb⟩
    refine ⟨((↑) : ℝ → EReal) '' s, ⟨Set.Iio (b : EReal),
      EReal.nhds_bot_basis.mem_iff.mpr ⟨b, trivial, fun _ h ↦ h⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩,
      fun x ⟨y, hys, hxy⟩ ↦ EReal.coe_injective hxy ▸ hys⟩
    induction y using EReal.rec with
    | bot => exact absurd (mem_Ioi.mp hy2) (lt_irrefl ⊥)
    | coe x => exact ⟨x, hb x (EReal.coe_lt_coe_iff.mp hy1).le, rfl⟩
    | top => exact absurd (hy1.trans (EReal.coe_lt_top b)) (lt_irrefl _)

@[simp]
theorem leftFilter_coe (b₀ : ℝ) : leftFilter (b₀ : EReal) = nhdsWithin b₀ (Set.Iio b₀) := by
  rw [leftFilter, nhdsWithin, Filter.comap_inf,
    ← EReal.isEmbedding_coe.nhds_eq_comap]
  congr 1
  ext x; simp

@[simp]
theorem leftFilter_top : leftFilter ⊤ = Filter.atTop := by
  ext s
  simp only [leftFilter, Filter.mem_comap, mem_nhdsWithin_iff_exists_mem_nhds_inter,
    Filter.mem_atTop_sets]
  constructor
  · rintro ⟨t, ⟨U, hU, hUt⟩, hts⟩
    obtain ⟨a, _, ha⟩ := EReal.nhds_top_basis.mem_iff.mp hU
    refine ⟨a + 1, fun x hax ↦ hts (hUt ⟨ha ?_, EReal.coe_lt_top x⟩)⟩
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · rintro ⟨a, ha⟩
    refine ⟨((↑) : ℝ → EReal) '' s, ⟨Set.Ioi (a : EReal),
      EReal.nhds_top_basis.mem_iff.mpr ⟨a, trivial, fun _ h ↦ h⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩,
      fun x ⟨y, hys, hxy⟩ ↦ EReal.coe_injective hxy ▸ hys⟩
    induction y using EReal.rec with
    | bot => exact absurd ((EReal.bot_lt_coe a).trans hy1) (lt_irrefl _)
    | coe x => exact ⟨x, ha x (EReal.coe_lt_coe_iff.mp hy1).le, rfl⟩
    | top => exact absurd (mem_Iio.mp hy2) (lt_irrefl ⊤)

/-- Every general open interval `openInterval a b` is an open subset of `ℝ`. -/
theorem isOpen_openInterval (a b : EReal) : IsOpen (openInterval a b) := by
  have heq : openInterval a b = ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b := rfl
  rw [heq]
  exact isOpen_Ioo.preimage continuous_coe_real_ereal

/-- Every open interval `openInterval a b` with `a < b` is nonempty. -/
theorem nonempty_openInterval {a b : EReal} (hab : a < b) : (openInterval a b).Nonempty := by
  obtain ⟨q, haq, hqb⟩ := EReal.exists_rat_btwn_of_lt hab
  exact ⟨(q : ℝ), by exact_mod_cast haq, by exact_mod_cast hqb⟩

/-- Every open interval `openInterval a b` is order-connected in `ℝ`. -/
theorem ordConnected_openInterval (a b : EReal) : (openInterval a b).OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le (EReal.coe_le_coe_iff.mpr hz.1),
      (EReal.coe_le_coe_iff.mpr hz.2).trans_lt hy.2⟩⟩

theorem Icc_subset_openInterval {a b : EReal} {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    Set.Icc c d ⊆ openInterval a b :=
  (ordConnected_openInterval a b).out hc hd

theorem MeasurableSet.openInterval (a b : EReal) : MeasurableSet (openInterval a b) :=
  (isOpen_openInterval a b).measurableSet

private lemma neg_mem_openInterval_iff {a b : EReal} {x : ℝ} :
    -x ∈ openInterval a b ↔ x ∈ openInterval (-b) (-a) := by
  simp only [mem_openInterval_iff, EReal.coe_neg]
  rw [EReal.lt_neg_comm, EReal.neg_lt_comm, and_comm]

private lemma preimage_neg_openInterval (a b : EReal) :
    Neg.neg ⁻¹' openInterval a b = openInterval (-b) (-a) :=
  Set.ext fun _ ↦ neg_mem_openInterval_iff

private lemma map_neg_rightFilter (b : EReal) :
    Filter.map Neg.neg (rightFilter (-b)) = leftFilter b := by
  induction b using EReal.rec with
  | bot =>
    rw [EReal.neg_bot]
    have hemptyL : Set.Iio (⊥ : EReal) = ∅ := by ext z; simp
    have hemptyR : Set.Ioi (⊤ : EReal) = ∅ := by ext z; simp
    simp only [rightFilter, leftFilter, hemptyL, hemptyR, nhdsWithin_empty, Filter.comap_bot,
      Filter.map_bot]
  | coe b₀ =>
    rw [← EReal.coe_neg, rightFilter_coe, leftFilter_coe]
    ext s
    simp only [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    constructor
    · rintro ⟨U, hU, hsub⟩
      refine ⟨Neg.neg ⁻¹' U, continuous_neg.continuousAt.preimage_mem_nhds
        (by simpa only [mem_preimage, neg_neg] using hU), fun y ⟨hyU, hyb⟩ ↦ ?_⟩
      have h1 : -y ∈ U ∩ Set.Ioi (-b₀) := ⟨hyU, neg_lt_neg hyb⟩
      simpa only [mem_preimage, neg_neg] using hsub h1
    · rintro ⟨U, hU, hsub⟩
      refine ⟨Neg.neg ⁻¹' U, ?_, fun y ⟨hyU, hyb⟩ ↦ ?_⟩
      · have hneg : ContinuousAt (Neg.neg : ℝ → ℝ) (-b₀) := continuous_neg.continuousAt
        exact hneg.preimage_mem_nhds (by simpa only [neg_neg] using hU)
      · exact hsub ⟨hyU, neg_lt.mp (mem_Ioi.mp hyb)⟩
  | top =>
    rw [EReal.neg_top, rightFilter_bot, leftFilter_top, Filter.map_neg_atBot]

private lemma map_neg_leftFilter (a : EReal) :
    Filter.map Neg.neg (leftFilter (-a)) = rightFilter a := by
  have h := congrArg (Filter.map Neg.neg) (map_neg_rightFilter (-a))
  simpa only [neg_neg, Filter.map_map, neg_comp_neg, Filter.map_id] using h.symm

theorem rightFilter_neBot {a b : EReal} (hab : a < b) : (rightFilter a).NeBot := by
  induction a using EReal.rec with
  | bot => rw [rightFilter_bot]; infer_instance
  | coe a₀ => rw [rightFilter_coe]; exact nhdsGT_neBot a₀
  | top => exact absurd hab (not_lt_of_ge le_top)

theorem leftFilter_neBot {a b : EReal} (hab : a < b) : (leftFilter b).NeBot := by
  have hneg : -b < -a := EReal.neg_lt_neg_iff.mpr hab
  have := rightFilter_neBot hneg
  rw [← map_neg_rightFilter b]
  exact Filter.map_neBot

theorem openInterval_mem_rightFilter {a : EReal} {c : ℝ} (hac : a < (c : EReal)) :
    openInterval a c ∈ rightFilter a := by
  induction a using EReal.rec with
  | bot =>
    rw [rightFilter_bot, openInterval_bot_coe]
    exact Filter.Iio_mem_atBot c
  | coe a₀ =>
    rw [rightFilter_coe, openInterval_coe_coe]
    exact Ioo_mem_nhdsGT (EReal.coe_lt_coe_iff.mp hac)
  | top => exact absurd hac (not_lt_of_ge le_top)

theorem openInterval_mem_leftFilter {b : EReal} {c : ℝ} (hcb : (c : EReal) < b) :
    openInterval c b ∈ leftFilter b := by
  rw [← map_neg_rightFilter b, Filter.mem_map, preimage_neg_openInterval]
  have heq : -(c : EReal) = ((-c : ℝ) : EReal) := (EReal.coe_neg c).symm
  rw [heq]
  exact openInterval_mem_rightFilter (by
    rw [← heq]
    exact EReal.neg_lt_neg_iff.mpr hcb)

/-- Three-coefficient local integrability and positivity assumptions on `(a, b) ⊆ ℝ` for the
singular Sturm–Liouville differential expression `τ = r⁻¹ (-(p ·')' + q)`. -/
@[expose] def Hypothesis2_1 (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  a < b ∧
    AEStronglyMeasurable p (volume.restrict (openInterval a b)) ∧
    (∀ᵐ x ∂volume.restrict (openInterval a b), 0 < r x) ∧
    LocallyIntegrableOn r (openInterval a b) volume ∧
    (∀ᵐ x ∂volume.restrict (openInterval a b), 0 < p x) ∧
    LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (openInterval a b) volume ∧
    LocallyIntegrableOn q (openInterval a b) volume

/-- Definitional unfolding of `Hypothesis2_1`. -/
theorem hypothesis2_1_def (a b : EReal) (p q r : ℝ → ℝ) :
    Hypothesis2_1 a b p q r =
      (a < b ∧
        AEStronglyMeasurable p (volume.restrict (openInterval a b)) ∧
        (∀ᵐ x ∂volume.restrict (openInterval a b), 0 < r x) ∧
        LocallyIntegrableOn r (openInterval a b) volume ∧
        (∀ᵐ x ∂volume.restrict (openInterval a b), 0 < p x) ∧
        LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (openInterval a b) volume ∧
        LocallyIntegrableOn q (openInterval a b) volume) := rfl

@[simp, grind =]
theorem hypothesis2_1_iff (a b : EReal) (p q r : ℝ → ℝ) :
    Hypothesis2_1 a b p q r ↔
      a < b ∧
        AEStronglyMeasurable p (volume.restrict (openInterval a b)) ∧
        (∀ᵐ x ∂volume.restrict (openInterval a b), 0 < r x) ∧
        LocallyIntegrableOn r (openInterval a b) volume ∧
        (∀ᵐ x ∂volume.restrict (openInterval a b), 0 < p x) ∧
        LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (openInterval a b) volume ∧
        LocallyIntegrableOn q (openInterval a b) volume := Iff.rfl

namespace Hypothesis2_1

variable {a b : EReal} {p q r : ℝ → ℝ}

theorem lt (h : Hypothesis2_1 a b p q r) : a < b := h.1
theorem aestronglyMeasurable_p (h : Hypothesis2_1 a b p q r) :
    AEStronglyMeasurable p (volume.restrict (openInterval a b)) := h.2.1
theorem ae_r_pos (h : Hypothesis2_1 a b p q r) :
    ∀ᵐ x ∂volume.restrict (openInterval a b), 0 < r x := h.2.2.1
theorem locallyIntegrableOn_r (h : Hypothesis2_1 a b p q r) :
    LocallyIntegrableOn r (openInterval a b) volume := h.2.2.2.1
theorem ae_p_pos (h : Hypothesis2_1 a b p q r) :
    ∀ᵐ x ∂volume.restrict (openInterval a b), 0 < p x := h.2.2.2.2.1
theorem locallyIntegrableOn_inv_p (h : Hypothesis2_1 a b p q r) :
    LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (openInterval a b) volume := h.2.2.2.2.2.1
theorem locallyIntegrableOn_q (h : Hypothesis2_1 a b p q r) :
    LocallyIntegrableOn q (openInterval a b) volume := h.2.2.2.2.2.2

theorem aestronglyMeasurable_r (h : Hypothesis2_1 a b p q r) :
    AEStronglyMeasurable r (volume.restrict (openInterval a b)) := by
  obtain ⟨u, _, hcov, hint⟩ := h.locallyIntegrableOn_r.exists_nat_integrableOn
  have h1 : AEStronglyMeasurable r (volume.restrict (⋃ n, u n ∩ openInterval a b)) :=
    aestronglyMeasurable_iUnion_iff.mpr fun n ↦ (hint n).aestronglyMeasurable
  have heq : (⋃ n, u n ∩ openInterval a b) = openInterval a b :=
    Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right) fun x hx ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨n, hn, hx⟩
  rwa [heq] at h1

theorem integrableOn_r_Icc (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    IntegrableOn r (Set.Icc c d) volume :=
  h.locallyIntegrableOn_r.integrableOn_compact_subset (Icc_subset_openInterval hc hd) isCompact_Icc

theorem integrableOn_inv_p_Icc (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    IntegrableOn (fun x ↦ (p x)⁻¹) (Set.Icc c d) volume :=
  h.locallyIntegrableOn_inv_p.integrableOn_compact_subset
    (Icc_subset_openInterval hc hd) isCompact_Icc

theorem integrableOn_q_Icc (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    IntegrableOn q (Set.Icc c d) volume :=
  h.locallyIntegrableOn_q.integrableOn_compact_subset (Icc_subset_openInterval hc hd) isCompact_Icc

/-- Restriction of `Hypothesis2_1` to a sub-interval `(a', b') ⊆ (a, b)` with `a' < b'`. -/
theorem mono (h : Hypothesis2_1 a b p q r) {a' b' : EReal}
    (hab' : a' < b') (ha : a ≤ a') (hb : b' ≤ b) :
    Hypothesis2_1 a' b' p q r := by
  have hsub : openInterval a' b' ⊆ openInterval a b := fun x ⟨hx1, hx2⟩ ↦
    ⟨ha.trans_lt hx1, hx2.trans_le hb⟩
  refine ⟨hab', h.aestronglyMeasurable_p.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub h.ae_r_pos,
    h.locallyIntegrableOn_r.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos,
    h.locallyIntegrableOn_inv_p.mono_set hsub,
    h.locallyIntegrableOn_q.mono_set hsub⟩

private lemma measurePreserving_neg_restrict (a b : EReal) :
    MeasurePreserving Neg.neg
      (volume.restrict (openInterval (-b) (-a))) (volume.restrict (openInterval a b)) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := openInterval a b) (MeasurableSet.openInterval a b)
  rwa [preimage_neg_openInterval] at hmp

private lemma locallyIntegrableOn_comp_neg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (openInterval a b) volume) :
    LocallyIntegrableOn (fun x ↦ f (-x)) (openInterval (-b) (-a)) volume := by
  intro x hx
  have hnx : -x ∈ openInterval a b := neg_mem_openInterval_iff.mpr hx
  obtain ⟨t, ht, hint⟩ := hf (-x) hnx
  obtain ⟨u, hu_open, hnxu, husub⟩ := mem_nhdsWithin.mp ht
  refine ⟨Neg.neg ⁻¹' (u ∩ openInterval a b), ?_, ?_⟩
  · refine mem_nhdsWithin.mpr ⟨Neg.neg ⁻¹' u, hu_open.preimage continuous_neg, hnxu, ?_⟩
    intro y ⟨hy1, hy2⟩
    exact ⟨hy1, neg_mem_openInterval_iff.mpr hy2⟩
  · have h1 : IntegrableOn f (u ∩ openInterval a b) volume := hint.mono_set husub
    let m : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have h2 : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' (u ∩ openInterval a b)) volume :=
      (hmp.integrableOn_comp_preimage m).mpr h1
    exact h2

/-- Endpoint reflection `x ↦ -x` carries `Hypothesis2_1` on `(a, b)` to `(-b, -a)`. -/
theorem reflect (h : Hypothesis2_1 a b p q r) :
    Hypothesis2_1 (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) := by
  have hmp := measurePreserving_neg_restrict a b
  refine ⟨EReal.neg_lt_neg_iff.mpr h.lt,
    h.aestronglyMeasurable_p.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
    hmp.quasiMeasurePreserving.ae h.ae_r_pos,
    locallyIntegrableOn_comp_neg h.locallyIntegrableOn_r,
    hmp.quasiMeasurePreserving.ae h.ae_p_pos,
    locallyIntegrableOn_comp_neg h.locallyIntegrableOn_inv_p,
    locallyIntegrableOn_comp_neg h.locallyIntegrableOn_q⟩

end Hypothesis2_1

/-- The weighted Sturm–Liouville measure `r(x) dx` restricted to `openInterval a b`. -/
@[expose] def slMeasure (a b : EReal) (r : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (openInterval a b)).withDensity (fun x ↦ ENNReal.ofReal (r x))

/-- Definitional unfolding of `slMeasure`. -/
theorem slMeasure_def (a b : EReal) (r : ℝ → ℝ) :
    slMeasure a b r =
      (volume.restrict (openInterval a b)).withDensity (fun x ↦ ENNReal.ofReal (r x)) := rfl

/-- The weighted complex Hilbert space `L²((a, b); r dx)` for a Sturm–Liouville problem. -/
abbrev SLHilbert (a b : EReal) (r : ℝ → ℝ) : Type :=
  Lp ℂ 2 (slMeasure a b r)

/-- Under `Hypothesis2_1`, `slMeasure a b r` and `volume.restrict (openInterval a b)` have the
exact same `ae` filter (identical null sets). -/
theorem ae_slMeasure_eq {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r) :
    ae (slMeasure a b r) = ae (volume.restrict (openInterval a b)) := by
  ext s
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) (volume.restrict (openInterval a b)) :=
    h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  change (∀ᵐ x ∂slMeasure a b r, x ∈ s) ↔ ∀ᵐ x ∂volume.restrict (openInterval a b), x ∈ s
  rw [slMeasure, ae_withDensity_iff' hm]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.mono fun _ hx _ ↦ hx⟩
  filter_upwards [hs, h.ae_r_pos] with x hx hrx
  exact hx (ENNReal.ofReal_pos.mpr hrx).ne'

/-- Mutual absolute continuity of `slMeasure a b r` and `volume.restrict (openInterval a b)`. -/
theorem slMeasure_absolutelyContinuous_iff {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (s : Set ℝ) :
    slMeasure a b r s = 0 ↔ volume.restrict (openInterval a b) s = 0 := by
  simp only [← compl_mem_ae_iff, ae_slMeasure_eq h]

lemma measurePreserving_neg_slMeasure (a b : EReal) (r : ℝ → ℝ) :
    MeasurePreserving Neg.neg
      (slMeasure (-b) (-a) (fun x ↦ r (-x))) (slMeasure a b r) := by
  have hmp := Hypothesis2_1.measurePreserving_neg_restrict a b
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, slMeasure, slMeasure,
    withDensity_apply _ hs, withDensity_apply _ (measurable_neg hs)]
  have h1 := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
    (fun x ↦ ENNReal.ofReal (r x)) s
  simpa only [Function.comp_apply] using h1

lemma measurePreserving_neg_slMeasure_symm (a b : EReal) (r : ℝ → ℝ) :
    MeasurePreserving Neg.neg
      (slMeasure a b r) (slMeasure (-b) (-a) (fun x ↦ r (-x))) := by
  have h1 := measurePreserving_neg_slMeasure (-b) (-a) (fun x ↦ r (-x))
  simpa only [neg_neg] using h1

/-- Unitary reflection `g(x) ↦ g(-x)` identifying `SLHilbert a b r` with
`SLHilbert (-b) (-a) (fun x ↦ r (-x))`. -/
def reflectHilbert (a b : EReal) (r : ℝ → ℝ) :
    SLHilbert a b r ≃ₗᵢ[ℂ] SLHilbert (-b) (-a) (fun x ↦ r (-x)) :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (measurePreserving_neg_slMeasure a b r))
    (Lp.compMeasurePreservingₗ ℂ Neg.neg (measurePreserving_neg_slMeasure_symm a b r))
    (LinearMap.ext fun g ↦ by
      have h1 := Lp.compMeasurePreserving_comp_apply (E := ℂ) (p := 2) g
        (measurePreserving_neg_slMeasure_symm a b r) (measurePreserving_neg_slMeasure a b r)
      change Lp.compMeasurePreserving Neg.neg _ (Lp.compMeasurePreserving Neg.neg _ g) = g
      exact h1.symm.trans (by simp))
    (LinearMap.ext fun g ↦ by
      have h1 := Lp.compMeasurePreserving_comp_apply (E := ℂ) (p := 2) g
        (measurePreserving_neg_slMeasure a b r) (measurePreserving_neg_slMeasure_symm a b r)
      change Lp.compMeasurePreserving Neg.neg _ (Lp.compMeasurePreserving Neg.neg _ g) = g
      exact h1.symm.trans (by simp))

/-- Almost-everywhere action of `reflectHilbert`. -/
theorem coeFn_reflectHilbert (a b : EReal) (r : ℝ → ℝ) (g : SLHilbert a b r) :
    (reflectHilbert a b r g : ℝ → ℂ) =ᵐ[slMeasure (-b) (-a) (fun x ↦ r (-x))]
      fun x ↦ g (-x) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_neg_slMeasure a b r)

/-- Pointwise complex conjugation on `SLHilbert a b r`. -/
def conjLp {a b : EReal} {r : ℝ → ℝ} (f : SLHilbert a b r) : SLHilbert a b r :=
  Complex.conjCLE.toContinuousLinearMap.lipschitzWith.compLp (map_zero _) f

/-- Almost-everywhere action of `conjLp`. -/
theorem coeFn_conjLp {a b : EReal} {r : ℝ → ℝ} (f : SLHilbert a b r) :
    (conjLp f : ℝ → ℂ) =ᵐ[slMeasure a b r] fun x ↦ conj (f x) :=
  LipschitzWith.coeFn_compLp _ _ f

@[simp]
theorem conjLp_conjLp {a b : EReal} {r : ℝ → ℝ} (f : SLHilbert a b r) :
    conjLp (conjLp f) = f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_conjLp (conjLp f), coeFn_conjLp f] with x hx1 hx2
  rw [hx1, hx2, Complex.conj_conj]

private lemma integrableOn_r_mul_of_memLp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {f : ℝ → ℂ} (hf : MemLp f 2 (slMeasure a b r))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    IntegrableOn (fun x ↦ (r x : ℂ) * f x) (Set.Icc c d) volume := by
  have hsub : Set.Icc c d ⊆ openInterval a b := Icc_subset_openInterval hc hd
  have hr_int : IntegrableOn r (Set.Icc c d) volume := h.integrableOn_r_Icc hc hd
  have hf_meas : AEStronglyMeasurable f (volume.restrict (openInterval a b)) := by
    have h1 := hf.aestronglyMeasurable
    rcases h1 with ⟨g, hg, hfg⟩
    refine ⟨g, hg, ?_⟩
    rwa [← ae_slMeasure_eq h]
  have hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) (slMeasure a b r) :=
    hf.integrable_norm_pow (by norm_num)
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) (volume.restrict (openInterval a b)) :=
    h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hlt_top : ∀ᵐ x ∂volume.restrict (openInterval a b), ENNReal.ofReal (r x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hf2_vol : IntegrableOn (fun x ↦ r x * ‖f x‖ ^ 2) (openInterval a b) volume := by
    have h1 : Integrable (fun x ↦ (ENNReal.ofReal (r x)).toReal • ‖f x‖ ^ 2)
        (volume.restrict (openInterval a b)) :=
      (integrable_withDensity_iff_integrable_smul₀' hrm hlt_top).mp hf2
    refine Integrable.congr h1 ?_
    filter_upwards [h.ae_r_pos] with x hrx
    simp [ENNReal.toReal_ofReal hrx.le, smul_eq_mul]
  have hdom : IntegrableOn (fun x ↦ r x + r x * ‖f x‖ ^ 2) (Set.Icc c d) volume :=
    hr_int.add (hf2_vol.mono_set hsub)
  refine hdom.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hr_int.aestronglyMeasurable)).mul (hf_meas.mono_set hsub)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_r_pos] with x hrx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrx.le]
  have hsq : ‖f x‖ ≤ 1 + ‖f x‖ ^ 2 := by nlinarith [sq_nonneg (‖f x‖ - 1)]
  nlinarith

private lemma mem_ball_sub_half {x ε : ℝ} (hε : 0 < ε) : x - ε / 2 ∈ Metric.ball x ε := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma mem_ball_add_half {x ε : ℝ} (hε : 0 < ε) : x + ε / 2 ∈ Metric.ball x ε := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

lemma locallyIntegrableOn_r_mul_of_memLp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {f : ℝ → ℂ} (hf : MemLp f 2 (slMeasure a b r)) :
    LocallyIntegrableOn (fun x ↦ (r x : ℂ) * f x) (openInterval a b) volume := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) x hx
  exact ⟨Set.Icc (x - ε / 2) (x + ε / 2),
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)),
    integrableOn_r_mul_of_memLp h hf (hball (mem_ball_sub_half hε))
      (hball (mem_ball_add_half hε))⟩

/-! ### 2. Quasi-Derivatives, Carathéodory Solutions, Wronskian, and 2D Solution Space -/

/-- A pair `(g₀, g₁)` of complex-valued functions is a locally absolutely continuous
quasi-differentiable pair on `openInterval a b` with weight `p` (`g₁ = p g₀'` a.e.) if `g₀` and
`g₁` are continuous on `openInterval a b`, and on every `[c, d] ⊆ openInterval a b`, `g₀` is
absolutely continuous with `g₀ d - g₀ c = ∫ t in c..d, (p t)⁻¹ * g₁ t`. -/
@[expose] def IsQuasiDiffPair (a b : EReal) (p : ℝ → ℝ) (g₀ g₁ : ℝ → ℂ) : Prop :=
  ContinuousOn g₀ (openInterval a b) ∧ ContinuousOn g₁ (openInterval a b) ∧
    ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      AbsolutelyContinuousOnInterval g₀ c d ∧
      g₀ d - g₀ c = ∫ t in c..d, ((p t)⁻¹ : ℂ) * g₁ t

/-- Definitional unfolding of `IsQuasiDiffPair`. -/
theorem isQuasiDiffPair_def (a b : EReal) (p : ℝ → ℝ) (g₀ g₁ : ℝ → ℂ) :
    IsQuasiDiffPair a b p g₀ g₁ =
      (ContinuousOn g₀ (openInterval a b) ∧ ContinuousOn g₁ (openInterval a b) ∧
        ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
          AbsolutelyContinuousOnInterval g₀ c d ∧
          g₀ d - g₀ c = ∫ t in c..d, ((p t)⁻¹ : ℂ) * g₁ t) := rfl

@[simp, grind =]
theorem isQuasiDiffPair_iff (a b : EReal) (p : ℝ → ℝ) (g₀ g₁ : ℝ → ℂ) :
    IsQuasiDiffPair a b p g₀ g₁ ↔
      ContinuousOn g₀ (openInterval a b) ∧ ContinuousOn g₁ (openInterval a b) ∧
        ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
          AbsolutelyContinuousOnInterval g₀ c d ∧
          g₀ d - g₀ c = ∫ t in c..d, ((p t)⁻¹ : ℂ) * g₁ t := Iff.rfl

/-- Carathéodory solution predicate for `τ g = f` on `openInterval a b`, i.e., `(g₀, g₁)` is a
quasi-differentiable pair, `r * f` is locally integrable on `openInterval a b`, and on every
`[c, d] ⊆ openInterval a b`, `g₁` is absolutely continuous with
`g₁ d - g₁ c = ∫ t in c..d, (q t * g₀ t - r t * f t)`. -/
@[expose] def IsSLQuasiSol (a b : EReal) (p q r : ℝ → ℝ) (g₀ g₁ f : ℝ → ℂ) : Prop :=
  IsQuasiDiffPair a b p g₀ g₁ ∧
    LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume ∧
    ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      AbsolutelyContinuousOnInterval g₁ c d ∧
      g₁ d - g₁ c = ∫ t in c..d, ((q t : ℂ) * g₀ t - (r t : ℂ) * f t)

/-- Definitional unfolding of `IsSLQuasiSol`. -/
theorem isSLQuasiSol_def (a b : EReal) (p q r : ℝ → ℝ) (g₀ g₁ f : ℝ → ℂ) :
    IsSLQuasiSol a b p q r g₀ g₁ f =
      (IsQuasiDiffPair a b p g₀ g₁ ∧
        LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume ∧
        ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
          AbsolutelyContinuousOnInterval g₁ c d ∧
          g₁ d - g₁ c = ∫ t in c..d, ((q t : ℂ) * g₀ t - (r t : ℂ) * f t)) := rfl

@[simp, grind =]
theorem isSLQuasiSol_iff (a b : EReal) (p q r : ℝ → ℝ) (g₀ g₁ f : ℝ → ℂ) :
    IsSLQuasiSol a b p q r g₀ g₁ f ↔
      IsQuasiDiffPair a b p g₀ g₁ ∧
        LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume ∧
        ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
          AbsolutelyContinuousOnInterval g₁ c d ∧
          g₁ d - g₁ c = ∫ t in c..d, ((q t : ℂ) * g₀ t - (r t : ℂ) * f t) := Iff.rfl

private lemma eqOn_of_continuousOn_ae_eq {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hae : f =ᵐ[volume.restrict U] g) :
    EqOn f g U := by
  intro x hx
  by_contra hne
  have hset : {y ∈ U | f y ≠ g y} = U ∩ (fun y ↦ f y - g y) ⁻¹' {(0 : ℂ)}ᶜ := by
    ext y; simp [sub_eq_zero]
  have hopen : IsOpen {y ∈ U | f y ≠ g y} := by
    rw [hset]
    exact (hf.sub hg).isOpen_inter_preimage hU isOpen_compl_singleton
  have hpos : volume {y ∈ U | f y ≠ g y} ≠ 0 :=
    hopen.measure_ne_zero volume ⟨x, hx, hne⟩
  have hzero : volume {y ∈ U | f y ≠ g y} = 0 := by
    have hsub : {y ∈ U | f y ≠ g y} ⊆ U := fun _ hy ↦ hy.1
    have h1 : volume.restrict U {y ∈ U | f y ≠ g y} = 0 := by
      have hae' : (volume.restrict U) {y | f y ≠ g y} = 0 := ae_iff.mp hae
      exact measure_mono_null (fun y hy ↦ hy.2) hae'
    rwa [Measure.restrict_apply' hU.measurableSet, inter_eq_self_of_subset_left hsub] at h1
  exact hpos hzero

private lemma ae_eq_zero_on_openInterval_of_intervalIntegral_eq_zero {a b : EReal} {F : ℝ → ℂ}
    (hF : LocallyIntegrableOn F (openInterval a b) volume)
    (hint : ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      (∫ t in c..d, F t) = 0) :
    ∀ᵐ t ∂volume.restrict (openInterval a b), F t = 0 := by
  have hIoo : ∀ c d : ℚ, (c : ℝ) ∈ openInterval a b → (d : ℝ) ∈ openInterval a b →
      (c : ℝ) ≤ (d : ℝ) → ∀ᵐ t ∂volume.restrict (Set.Ioo (c : ℝ) (d : ℝ)), F t = 0 := by
    intro c d hc hd hcd
    have hFi : IntervalIntegrable F volume c d :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (hF.integrableOn_compact_subset (Icc_subset_openInterval hc hd) isCompact_Icc)
    have hzero : ∀ r ∈ Set.uIcc (c : ℝ) (d : ℝ), (∫ t in (c : ℝ)..r, F t) = 0 := fun r hr ↦ by
      rw [uIcc_of_le hcd] at hr
      exact hint c r hc (Icc_subset_openInterval hc hd hr) hr.1
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hFi.ae_hasDerivAt_integral] with t ht ht_mem
    have hd1 : HasDerivAt (fun r ↦ ∫ s in (c : ℝ)..r, F s) (F t) t :=
      ht (uIcc_of_le hcd ▸ Ioo_subset_Icc_self ht_mem) c left_mem_uIcc
    have hd2 : HasDerivAt (fun r ↦ ∫ s in (c : ℝ)..r, F s) 0 t :=
      (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq <| by
        filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with r hr
        exact hzero r (uIcc_of_le hcd ▸ Ioo_subset_Icc_self hr)
    exact hd1.unique hd2
  have hcover : openInterval a b =
      ⋃ p : {p : ℚ × ℚ | (p.1 : ℝ) ∈ openInterval a b ∧ (p.2 : ℝ) ∈ openInterval a b ∧
        (p.1 : ℝ) ≤ (p.2 : ℝ)}, Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    ext x; constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) x hx
      obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith)
      obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
      have hq₁_mem : (q₁ : ℝ) ∈ openInterval a b := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      have hq₂_mem : (q₂ : ℝ) ∈ openInterval a b := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      exact mem_iUnion.mpr ⟨⟨(q₁, q₂), hq₁_mem, hq₂_mem, (hq₁r.trans hq₂l).le⟩, hq₁r, hq₂l⟩
    · intro hx
      rw [mem_iUnion] at hx
      rcases hx with ⟨⟨⟨q₁, q₂⟩, hq₁, hq₂, _⟩, hx⟩
      exact Icc_subset_openInterval hq₁ hq₂ (Ioo_subset_Icc_self hx)
  rw [hcover, ae_restrict_iUnion_iff]
  rintro ⟨⟨q₁, q₂⟩, hq₁, hq₂, hle⟩
  exact hIoo q₁ q₂ hq₁ hq₂ hle

lemma integrableOn_inv_p_mul_cont {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {g₁ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ (openInterval a b))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    IntegrableOn (fun t ↦ ((p t)⁻¹ : ℂ) * g₁ t) (Set.Icc c d) volume := by
  have hsub := Icc_subset_openInterval hc hd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg₁.mono hsub)
  have hpi := h.integrableOn_inv_p_Icc hc hd
  have hm : AEStronglyMeasurable (fun t ↦ ((p t)⁻¹ : ℂ) * g₁ t) (volume.restrict (Set.Icc c d)) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hpi.aestronglyMeasurable).mul
      ((hg₁.mono hsub).aestronglyMeasurable measurableSet_Icc)).congr
      (Eventually.of_forall fun t ↦ by simp)
  refine (hpi.norm.mul_const (max M 0)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (abs_nonneg _)

lemma integrableOn_q_mul_cont {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {g₀ : ℝ → ℂ} (hg₀ : ContinuousOn g₀ (openInterval a b))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    IntegrableOn (fun t ↦ (q t : ℂ) * g₀ t) (Set.Icc c d) volume := by
  have hsub := Icc_subset_openInterval hc hd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg₀.mono hsub)
  have hqi := h.integrableOn_q_Icc hc hd
  have hm : AEStronglyMeasurable (fun t ↦ (q t : ℂ) * g₀ t) (volume.restrict (Set.Icc c d)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hqi.aestronglyMeasurable).mul
      ((hg₀.mono hsub).aestronglyMeasurable measurableSet_Icc)
  refine (hqi.norm.mul_const (max M 0)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

/-- **Uniqueness of quasi-derivatives.** Under `Hypothesis2_1`, if `(g₀, g₁)` and `(g₀', g₁')` are
quasi-differentiable pairs with `g₀ =ᵐ[slMeasure a b r] g₀'`, then `g₀` and `g₀'` agree everywhere
on `openInterval a b`, and `g₁` and `g₁'` agree everywhere on `openInterval a b`. -/
theorem IsQuasiDiffPair.eqOn_of_ae_eq {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {g₀ g₁ g₀' g₁' : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) (hg' : IsQuasiDiffPair a b p g₀' g₁')
    (hae : g₀ =ᵐ[slMeasure a b r] g₀') :
    EqOn g₀ g₀' (openInterval a b) ∧ EqOn g₁ g₁' (openInterval a b) := by
  rw [ae_slMeasure_eq h] at hae
  have h0 : EqOn g₀ g₀' (openInterval a b) :=
    eqOn_of_continuousOn_ae_eq (isOpen_openInterval a b) hg.1 hg'.1 hae
  refine ⟨h0, ?_⟩
  have hloc : LocallyIntegrableOn (fun t ↦ ((p t)⁻¹ : ℂ) * (g₁ t - g₁' t))
      (openInterval a b) volume := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) x hx
    have hc := hball (mem_ball_sub_half hε)
    have hd := hball (mem_ball_add_half hε)
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    exact ((integrableOn_inv_p_mul_cont h hg.2.1 hc hd).sub
      (integrableOn_inv_p_mul_cont h hg'.2.1 hc hd)).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply, mul_sub]) measurableSet_Icc
  have hint0 : ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      (∫ t in c..d, ((p t)⁻¹ : ℂ) * (g₁ t - g₁' t)) = 0 := by
    intro c d hc hd hcd
    have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (integrableOn_inv_p_mul_cont h hg.2.1 hc hd)
    have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (integrableOn_inv_p_mul_cont h hg'.2.1 hc hd)
    have heq : (∫ t in c..d, ((p t)⁻¹ : ℂ) * (g₁ t - g₁' t)) =
        (∫ t in c..d, ((p t)⁻¹ : ℂ) * g₁ t) - ∫ t in c..d, ((p t)⁻¹ : ℂ) * g₁' t := by
      simp_rw [mul_sub]; exact intervalIntegral.integral_sub hi1 hi2
    rw [heq, ← (hg.2.2 c d hc hd hcd).2, ← (hg'.2.2 c d hc hd hcd).2, h0 hd, h0 hc, sub_self]
  have hae1 : g₁ =ᵐ[volume.restrict (openInterval a b)] g₁' := by
    filter_upwards [ae_eq_zero_on_openInterval_of_intervalIntegral_eq_zero hloc hint0, h.ae_p_pos]
      with t ht hpt
    have hpne : ((p t)⁻¹ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_inv]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpt.ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hpne)
  exact eqOn_of_continuousOn_ae_eq (isOpen_openInterval a b) hg.2.1 hg'.2.1 hae1

/-- **Uniqueness of Carathéodory Sturm–Liouville right-hand sides.** Under `Hypothesis2_1`, if
`(g₀, g₁, f)` and `(g₀', g₁', f')` satisfy `IsSLQuasiSol` and `g₀ =ᵐ[slMeasure a b r] g₀'`, then
`EqOn g₀ g₀' (openInterval a b)`, `EqOn g₁ g₁' (openInterval a b)`, and
`f =ᵐ[slMeasure a b r] f'`. -/
theorem IsSLQuasiSol.eqOn_and_ae_eq_of_ae_eq {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {g₀ g₁ f g₀' g₁' f' : ℝ → ℂ}
    (hg : IsSLQuasiSol a b p q r g₀ g₁ f) (hg' : IsSLQuasiSol a b p q r g₀' g₁' f')
    (hae : g₀ =ᵐ[slMeasure a b r] g₀') :
    EqOn g₀ g₀' (openInterval a b) ∧ EqOn g₁ g₁' (openInterval a b) ∧
      f =ᵐ[slMeasure a b r] f' := by
  obtain ⟨h0, h1⟩ := hg.1.eqOn_of_ae_eq h hg'.1 hae
  refine ⟨h0, h1, ?_⟩
  rw [ae_slMeasure_eq h]
  have hloc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (f t - f' t)) (openInterval a b) volume :=
    (hg.2.1.sub hg'.2.1).congr (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply, mul_sub])
  have hint0 : ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      (∫ t in c..d, (r t : ℂ) * (f t - f' t)) = 0 := by
    intro c d hc hd hcd
    have hsub := Icc_subset_openInterval hc hd
    have hq1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (integrableOn_q_mul_cont h hg.1.1 hc hd)
    have hq2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (integrableOn_q_mul_cont h hg'.1.1 hc hd)
    have hr1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hg.2.1.integrableOn_compact_subset hsub isCompact_Icc)
    have hr2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hg'.2.1.integrableOn_compact_subset hsub isCompact_Icc)
    have heq1 := (hg.2.2 c d hc hd hcd).2
    have heq2 := (hg'.2.2 c d hc hd hcd).2
    rw [intervalIntegral.integral_sub hq1 hr1] at heq1
    rw [intervalIntegral.integral_sub hq2 hr2] at heq2
    have hq_eq : (∫ t in c..d, (q t : ℂ) * g₀ t) = ∫ t in c..d, (q t : ℂ) * g₀' t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [h0 (hsub (uIcc_of_le hcd ▸ ht))]
    have hrf_eq : (∫ t in c..d, (r t : ℂ) * f t) = ∫ t in c..d, (r t : ℂ) * f' t := by
      have h1_eq : g₁ d - g₁ c = g₁' d - g₁' c := by rw [h1 hd, h1 hc]
      linear_combination heq1 - heq2 + hq_eq - h1_eq
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hr1 hr2, hrf_eq, sub_self]
  filter_upwards [ae_eq_zero_on_openInterval_of_intervalIntegral_eq_zero hloc hint0, h.ae_r_pos]
    with t ht hrt
  have hrne : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hrne)

/-- **Classical `C¹` bridge for quasi-derivatives.** When `p` is continuous on `openInterval a b`
and `g₀` is `C¹` on `openInterval a b`, the quasi-derivative `g₁` satisfies
`g₁ x = p x * deriv g₀ x` at every `x ∈ openInterval a b`. -/
theorem IsQuasiDiffPair.quasiDeriv_eq_mul_deriv {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {g₀ g₁ : ℝ → ℂ} (hg : IsQuasiDiffPair a b p g₀ g₁)
    (hp_cont : ContinuousOn p (openInterval a b))
    (hg₀_c1 : ContDiffOn ℝ 1 g₀ (openInterval a b)) :
    ∀ x ∈ openInterval a b, g₁ x = (p x : ℂ) * deriv g₀ x := by
  have hopen := isOpen_openInterval a b
  have hderiv_cont : ContinuousOn (deriv g₀) (openInterval a b) :=
    ContDiffOn.continuousOn_deriv_of_isOpen hg₀_c1 hopen le_rfl
  have hloc : LocallyIntegrableOn (fun t ↦ ((p t)⁻¹ : ℂ) * g₁ t - deriv g₀ t)
      (openInterval a b) volume := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hc := hball (mem_ball_sub_half hε)
    have hd := hball (mem_ball_add_half hε)
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    exact (integrableOn_inv_p_mul_cont h hg.2.1 hc hd).sub
      ((hderiv_cont.mono (Icc_subset_openInterval hc hd)).integrableOn_Icc)
  have hint0 : ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      (∫ t in c..d, (((p t)⁻¹ : ℂ) * g₁ t - deriv g₀ t)) = 0 := by
    intro c d hc hd hcd
    have hsub := Icc_subset_openInterval hc hd
    have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (integrableOn_inv_p_mul_cont h hg.2.1 hc hd)
    have hi2 := (hderiv_cont.mono (uIcc_of_le hcd ▸ hsub)).intervalIntegrable (μ := volume)
    have hftc : (∫ t in c..d, deriv g₀ t) = g₀ d - g₀ c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ ((hg₀_c1.differentiableOn one_ne_zero).differentiableAt
          (hopen.mem_nhds (hsub (uIcc_of_le hcd ▸ hx)))).hasDerivAt) hi2
    rw [intervalIntegral.integral_sub hi1 hi2, ← (hg.2.2 c d hc hd hcd).2, hftc, sub_self]
  have hae : g₁ =ᵐ[volume.restrict (openInterval a b)] fun t ↦ (p t : ℂ) * deriv g₀ t := by
    filter_upwards [ae_eq_zero_on_openInterval_of_intervalIntegral_eq_zero hloc hint0, h.ae_p_pos]
      with t ht hpt
    have h1 : ((p t)⁻¹ : ℂ) * g₁ t = deriv g₀ t := sub_eq_zero.mp ht
    calc g₁ t = (p t : ℂ) * (((p t)⁻¹ : ℂ) * g₁ t) := by
          rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hpt.ne', Complex.ofReal_one, one_mul]
      _ = (p t : ℂ) * deriv g₀ t := by rw [h1]
  exact eqOn_of_continuousOn_ae_eq hopen hg.2.1
    ((Complex.continuous_ofReal.comp_continuousOn hp_cont).mul hderiv_cont) hae

/-! #### Wronskian and Lagrange's identity -/

/-- Two-function Sturm–Liouville Wronskian `W(f, g)(x) = f₀(x) g₁(x) - f₁(x) g₀(x)` in terms of
quasi-derivative pairs `(f₀, f₁)` and `(g₀, g₁)`. -/
@[expose] def slWronskian (f₀ f₁ g₀ g₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  f₀ x * g₁ x - f₁ x * g₀ x

/-- Definitional unfolding of `slWronskian`. -/
theorem slWronskian_def (f₀ f₁ g₀ g₁ : ℝ → ℂ) :
    slWronskian f₀ f₁ g₀ g₁ = fun x ↦ f₀ x * g₁ x - f₁ x * g₀ x := rfl

@[simp, grind =]
theorem slWronskian_apply (f₀ f₁ g₀ g₁ : ℝ → ℂ) (x : ℝ) :
    slWronskian f₀ f₁ g₀ g₁ x = f₀ x * g₁ x - f₁ x * g₀ x := rfl

theorem slWronskian_swap (f₀ f₁ g₀ g₁ : ℝ → ℂ) (x : ℝ) :
    slWronskian g₀ g₁ f₀ f₁ x = -slWronskian f₀ f₁ g₀ g₁ x := by
  simp only [slWronskian_apply]; ring

theorem slWronskian_self (f₀ f₁ : ℝ → ℂ) (x : ℝ) :
    slWronskian f₀ f₁ f₀ f₁ x = 0 := by
  simp only [slWronskian_apply]; ring

theorem conj_slWronskian (f₀ f₁ g₀ g₁ : ℝ → ℂ) (x : ℝ) :
    conj (slWronskian f₀ f₁ g₀ g₁ x) =
      slWronskian (fun t ↦ conj (f₀ t)) (fun t ↦ conj (f₁ t))
        (fun t ↦ conj (g₀ t)) (fun t ↦ conj (g₁ t)) x := by
  simp only [slWronskian_apply, map_sub, map_mul]

/-- Pointwise Plücker identity for four quasi-derivative pairs. -/
theorem slWronskian_plucker (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ → ℂ) (x : ℝ) :
    slWronskian a₀ a₁ b₀ b₁ x * slWronskian c₀ c₁ d₀ d₁ x =
      slWronskian a₀ a₁ c₀ c₁ x * slWronskian b₀ b₁ d₀ d₁ x -
        slWronskian a₀ a₁ d₀ d₁ x * slWronskian b₀ b₁ c₀ c₁ x := by
  simp only [slWronskian_apply]; ring

private lemma intervalIntegral_conj_eq (F : ℝ → ℂ) (c d : ℝ) :
    conj (∫ t in c..d, F t) = ∫ t in c..d, conj (F t) := by
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  split_ifs <;> simp [integral_conj]

/-- Complex conjugation preserves `IsQuasiDiffPair`. -/
theorem IsQuasiDiffPair.conj {a b : EReal} {p : ℝ → ℝ} {g₀ g₁ : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) :
    IsQuasiDiffPair a b p (fun t ↦ starRingEnd ℂ (g₀ t)) (fun t ↦ starRingEnd ℂ (g₁ t)) := by
  refine ⟨Complex.continuous_conj.comp_continuousOn hg.1,
    Complex.continuous_conj.comp_continuousOn hg.2.1, fun c d hc hd hcd ↦ ?_⟩
  obtain ⟨hac, heq⟩ := hg.2.2 c d hc hd hcd
  refine ⟨Complex.conjLIE.isometry.absolutelyContinuousOnInterval_comp_iff.mpr hac, ?_⟩
  have h1 := congrArg conj heq
  rw [map_sub, intervalIntegral_conj_eq] at h1
  refine h1.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  simp [← Complex.ofReal_inv]

/-- Complex conjugation preserves `IsSLQuasiSol` since `p, q, r` are real-valued. -/
theorem IsSLQuasiSol.conj {a b : EReal} {p q r : ℝ → ℝ} {g₀ g₁ f : ℝ → ℂ}
    (hg : IsSLQuasiSol a b p q r g₀ g₁ f) :
    IsSLQuasiSol a b p q r (fun t ↦ starRingEnd ℂ (g₀ t)) (fun t ↦ starRingEnd ℂ (g₁ t))
      (fun t ↦ starRingEnd ℂ (f t)) := by
  refine ⟨hg.1.conj, ?_, fun c d hc hd hcd ↦ ?_⟩
  · have h1 : (fun t ↦ (r t : ℂ) * starRingEnd ℂ (f t)) =
        fun t ↦ Complex.conjCLE ((r t : ℂ) * f t) := by
      ext t; simp
    rw [h1]
    intro x hx
    obtain ⟨u, hu, hint⟩ := hg.2.1 x hx
    exact ⟨u, hu, Complex.conjCLE.toContinuousLinearMap.integrable_comp hint⟩
  · obtain ⟨hac, heq⟩ := hg.2.2 c d hc hd hcd
    refine ⟨Complex.conjLIE.isometry.absolutelyContinuousOnInterval_comp_iff.mpr hac, ?_⟩
    have h1 := congrArg conj heq
    rw [map_sub, intervalIntegral_conj_eq] at h1
    refine h1.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
    simp

/-- **Lagrange's identity on `[c, d] ⊆ openInterval a b`.** For any two Carathéodory solutions
`(f₀, f₁, Tf)` and `(g₀, g₁, Tg)` under `Hypothesis2_1` and any `c, d ∈ openInterval a b`,
`W(f, g)(d) - W(f, g)(c) = ∫ t in c..d, r t * (Tf t * g₀ t - f₀ t * Tg t)`. -/
theorem slWronskian_sub_eq_integral {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {f₀ f₁ Tf g₀ g₁ Tg : ℝ → ℂ}
    (hf : IsSLQuasiSol a b p q r f₀ f₁ Tf) (hg : IsSLQuasiSol a b p q r g₀ g₁ Tg)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    slWronskian f₀ f₁ g₀ g₁ d - slWronskian f₀ f₁ g₀ g₁ c =
      ∫ t in c..d, (r t : ℂ) * (Tf t * g₀ t - f₀ t * Tg t) := by
  suffices hle : ∀ c' d', c' ∈ openInterval a b → d' ∈ openInterval a b → c' ≤ d' →
      slWronskian f₀ f₁ g₀ g₁ d' - slWronskian f₀ f₁ g₀ g₁ c' =
        ∫ t in c'..d', (r t : ℂ) * (Tf t * g₀ t - f₀ t * Tg t) by
    rcases le_total c d with hcd | hdc
    · exact hle c d hc hd hcd
    · rw [intervalIntegral.integral_symm, ← hle d c hd hc hdc]; ring
  intro c' d' hc' hd' hcd'
  have hsub := Icc_subset_openInterval hc' hd'
  have hf₀_i := integrableOn_inv_p_mul_cont h hf.1.2.1 hc' hd'
  have hg₀_i := integrableOn_inv_p_mul_cont h hg.1.2.1 hc' hd'
  have hf₁_i : IntegrableOn (fun t ↦ (q t : ℂ) * f₀ t - (r t : ℂ) * Tf t) (Set.Icc c' d') volume :=
    (integrableOn_q_mul_cont h hf.1.1 hc' hd').sub
      (hf.2.1.integrableOn_compact_subset hsub isCompact_Icc)
  have hg₁_i : IntegrableOn (fun t ↦ (q t : ℂ) * g₀ t - (r t : ℂ) * Tg t) (Set.Icc c' d') volume :=
    (integrableOn_q_mul_cont h hg.1.1 hc' hd').sub
      (hg.2.1.integrableOn_compact_subset hsub isCompact_Icc)
  have hdf₀ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := f₀) hcd' hf₀_i).mpr fun t ht ↦ by
      rw [← (hf.1.2.2 c' t hc' (hsub ht) ht.1).2]; abel
  have hdg₀ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := g₀) hcd' hg₀_i).mpr fun t ht ↦ by
      rw [← (hg.1.2.2 c' t hc' (hsub ht) ht.1).2]; abel
  have hdf₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := f₁) hcd' hf₁_i).mpr fun t ht ↦ by
      rw [← (hf.2.2 c' t hc' (hsub ht) ht.1).2]; abel
  have hdg₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := g₁) hcd' hg₁_i).mpr fun t ht ↦ by
      rw [← (hg.2.2 c' t hc' (hsub ht) ht.1).2]; abel
  have hW_ac : AbsolutelyContinuousOnInterval (slWronskian f₀ f₁ g₀ g₁) c' d' :=
    ((hdf₀.1.smul hdg₁.1 : AbsolutelyContinuousOnInterval (fun t ↦ f₀ t • g₁ t) c' d').sub
      (hdf₁.1.smul hdg₀.1 : AbsolutelyContinuousOnInterval (fun t ↦ f₁ t • g₀ t) c' d')).congr
      fun _ _ ↦ rfl
  refine (hW_ac.integral_eq_sub_of_ae_hasDerivAt (V := fun t ↦
      (r t : ℂ) * (Tf t * g₀ t - f₀ t * Tg t)) ?_).symm
  have h1 : ∀ᵐ t, t ∈ Set.uIoc c' d' → HasDerivAt f₀ (((p t)⁻¹ : ℂ) * f₁ t) t := by
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hdf₀.2
    filter_upwards [hae] with t ht hmem
    exact ht (Ioc_subset_Icc_self (uIoc_of_le hcd' ▸ hmem))
  have h2 : ∀ᵐ t, t ∈ Set.uIoc c' d' → HasDerivAt g₀ (((p t)⁻¹ : ℂ) * g₁ t) t := by
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hdg₀.2
    filter_upwards [hae] with t ht hmem
    exact ht (Ioc_subset_Icc_self (uIoc_of_le hcd' ▸ hmem))
  have h3 : ∀ᵐ t, t ∈ Set.uIoc c' d' →
      HasDerivAt f₁ ((q t : ℂ) * f₀ t - (r t : ℂ) * Tf t) t := by
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hdf₁.2
    filter_upwards [hae] with t ht hmem
    exact ht (Ioc_subset_Icc_self (uIoc_of_le hcd' ▸ hmem))
  have h4 : ∀ᵐ t, t ∈ Set.uIoc c' d' →
      HasDerivAt g₁ ((q t : ℂ) * g₀ t - (r t : ℂ) * Tg t) t := by
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hdg₁.2
    filter_upwards [hae] with t ht hmem
    exact ht (Ioc_subset_Icc_self (uIoc_of_le hcd' ▸ hmem))
  have hall : ∀ᵐ t, t ∈ Set.uIoc c' d' → HasDerivAt (slWronskian f₀ f₁ g₀ g₁)
      ((r t : ℂ) * (Tf t * g₀ t - f₀ t * Tg t)) t := by
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4 hmem
    have ha1 := (ht1 hmem).mul (ht4 hmem)
    have ha2 := (ht3 hmem).mul (ht2 hmem)
    change HasDerivAt (fun s ↦ f₀ s * g₁ s - f₁ s * g₀ s) _ t
    exact (ha1.sub ha2).congr_deriv (by ring)
  exact hall

/-- **Sesquilinear Lagrange identity.** For Carathéodory solutions `(f₀, f₁, Tf)` and `(g₀, g₁, Tg)`
and `c, d ∈ openInterval a b`,
`W(conj f, g)(d) - W(conj f, g)(c) = ∫ t in c..d, r t * (conj (Tf t) * g₀ t - conj (f₀ t) * Tg t)`.
-/
theorem slWronskian_conj_sub_eq_integral {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {f₀ f₁ Tf g₀ g₁ Tg : ℝ → ℂ}
    (hf : IsSLQuasiSol a b p q r f₀ f₁ Tf) (hg : IsSLQuasiSol a b p q r g₀ g₁ Tg)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    slWronskian (fun t ↦ conj (f₀ t)) (fun t ↦ conj (f₁ t)) g₀ g₁ d -
        slWronskian (fun t ↦ conj (f₀ t)) (fun t ↦ conj (f₁ t)) g₀ g₁ c =
      ∫ t in c..d, (r t : ℂ) * (conj (Tf t) * g₀ t - conj (f₀ t) * Tg t) :=
  slWronskian_sub_eq_integral h hf.conj hg hc hd

/-- **Constancy of the Wronskian for homogeneous solutions.** Any two solutions `(f₀, f₁)` and
`(g₀, g₁)` of `(τ - z) u = 0` on `openInterval a b` have constant Wronskian across
`openInterval a b`. -/
theorem slWronskian_eq_const_of_hom {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {z : ℂ} {f₀ f₁ g₀ g₁ : ℝ → ℂ}
    (hf : IsSLQuasiSol a b p q r f₀ f₁ (fun t ↦ z * f₀ t))
    (hg : IsSLQuasiSol a b p q r g₀ g₁ (fun t ↦ z * g₀ t))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    slWronskian f₀ f₁ g₀ g₁ d = slWronskian f₀ f₁ g₀ g₁ c := by
  have hsub := slWronskian_sub_eq_integral h hf hg hc hd
  have hzero : (∫ t in c..d, (r t : ℂ) * (z * f₀ t * g₀ t - f₀ t * (z * g₀ t))) = 0 := by
    simp [show ∀ t, z * f₀ t * g₀ t - f₀ t * (z * g₀ t) = 0 by intro t; ring]
  exact sub_eq_zero.mp (hsub.trans hzero)

/-! #### Algebraic closure, restriction, and Carathéodory IVP on `openInterval a b` -/

theorem IsQuasiDiffPair.zero (a b : EReal) (p : ℝ → ℝ) :
    IsQuasiDiffPair a b p (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨continuousOn_const, continuousOn_const, fun _ _ _ _ _ ↦
    ⟨(LipschitzWith.const (0 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval, by simp⟩⟩

theorem IsQuasiDiffPair.add {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {f₀ f₁ g₀ g₁ : ℝ → ℂ} (hf : IsQuasiDiffPair a b p f₀ f₁)
    (hg : IsQuasiDiffPair a b p g₀ g₁) :
    IsQuasiDiffPair a b p (fun t ↦ f₀ t + g₀ t) (fun t ↦ f₁ t + g₁ t) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun c d hc hd hcd ↦ ?_⟩
  obtain ⟨hfac, hfeq⟩ := hf.2.2 c d hc hd hcd
  obtain ⟨hgac, hgeq⟩ := hg.2.2 c d hc hd hcd
  have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
    (integrableOn_inv_p_mul_cont h hf.2.1 hc hd)
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
    (integrableOn_inv_p_mul_cont h hg.2.1 hc hd)
  refine ⟨hfac.add hgac, ?_⟩
  have hmul : (fun t ↦ ((p t)⁻¹ : ℂ) * (f₁ t + g₁ t)) =
      fun t ↦ ((p t)⁻¹ : ℂ) * f₁ t + ((p t)⁻¹ : ℂ) * g₁ t := funext fun _ ↦ by ring
  rw [hmul, intervalIntegral.integral_add hfi hgi, ← hfeq, ← hgeq]
  dsimp only
  ring

theorem IsQuasiDiffPair.smul {a b : EReal} {p : ℝ → ℝ} (c₀ : ℂ) {g₀ g₁ : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) :
    IsQuasiDiffPair a b p (fun t ↦ c₀ * g₀ t) (fun t ↦ c₀ * g₁ t) := by
  refine ⟨continuousOn_const.mul hg.1, continuousOn_const.mul hg.2.1, fun c d hc hd hcd ↦ ?_⟩
  obtain ⟨hac, heq⟩ := hg.2.2 c d hc hd hcd
  refine ⟨hac.const_smul c₀, ?_⟩
  have hmul : (fun t ↦ ((p t)⁻¹ : ℂ) * (c₀ * g₁ t)) =
      fun t ↦ c₀ * (((p t)⁻¹ : ℂ) * g₁ t) := funext fun _ ↦ by ring
  rw [hmul, intervalIntegral.integral_const_mul, ← heq]
  dsimp only
  ring

theorem IsQuasiDiffPair.mono {a b a' b' : EReal} {p : ℝ → ℝ} {g₀ g₁ : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) (ha : a ≤ a') (hb : b' ≤ b) :
    IsQuasiDiffPair a' b' p g₀ g₁ := by
  have hsub : openInterval a' b' ⊆ openInterval a b :=
    fun _ ⟨hx1, hx2⟩ ↦ ⟨ha.trans_lt hx1, hx2.trans_le hb⟩
  exact ⟨hg.1.mono hsub, hg.2.1.mono hsub,
    fun c d hc hd hcd ↦ hg.2.2 c d (hsub hc) (hsub hd) hcd⟩

theorem IsSLQuasiSol.zero (a b : EReal) (p q r : ℝ → ℝ) :
    IsSLQuasiSol a b p q r (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨IsQuasiDiffPair.zero a b p,
    by simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ),
    fun _ _ _ _ _ ↦
      ⟨(LipschitzWith.const (0 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval, by simp⟩⟩

theorem IsSLQuasiSol.add {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {f₀ f₁ Tf g₀ g₁ Tg : ℝ → ℂ} (hf : IsSLQuasiSol a b p q r f₀ f₁ Tf)
    (hg : IsSLQuasiSol a b p q r g₀ g₁ Tg) :
    IsSLQuasiSol a b p q r (fun t ↦ f₀ t + g₀ t) (fun t ↦ f₁ t + g₁ t)
      (fun t ↦ Tf t + Tg t) := by
  refine ⟨hf.1.add h hg.1,
    (hf.2.1.add hg.2.1).congr (Eventually.of_forall fun t ↦ by simp [mul_add]),
    fun c d hc hd hcd ↦ ?_⟩
  obtain ⟨hfac, hfeq⟩ := hf.2.2 c d hc hd hcd
  obtain ⟨hgac, hgeq⟩ := hg.2.2 c d hc hd hcd
  have hsub := Icc_subset_openInterval hc hd
  have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
    ((integrableOn_q_mul_cont h hf.1.1 hc hd).sub
      (hf.2.1.integrableOn_compact_subset hsub isCompact_Icc))
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
    ((integrableOn_q_mul_cont h hg.1.1 hc hd).sub
      (hg.2.1.integrableOn_compact_subset hsub isCompact_Icc))
  refine ⟨hfac.add hgac, ?_⟩
  have hcongr : (fun t ↦ (q t : ℂ) * (f₀ t + g₀ t) - (r t : ℂ) * (Tf t + Tg t)) =
      fun t ↦ ((q t : ℂ) * f₀ t - (r t : ℂ) * Tf t) +
        ((q t : ℂ) * g₀ t - (r t : ℂ) * Tg t) := funext fun _ ↦ by ring
  rw [hcongr]
  have hadd := intervalIntegral.integral_add hfi hgi
  change (∫ t in c..d, (((q t : ℂ) * f₀ t - (r t : ℂ) * Tf t) +
      ((q t : ℂ) * g₀ t - (r t : ℂ) * Tg t))) =
    (∫ t in c..d, ((q t : ℂ) * f₀ t - (r t : ℂ) * Tf t)) +
      (∫ t in c..d, ((q t : ℂ) * g₀ t - (r t : ℂ) * Tg t)) at hadd
  rw [hadd, ← hfeq, ← hgeq]
  dsimp only
  ring

theorem IsSLQuasiSol.smul {a b : EReal} {p q r : ℝ → ℝ} (c₀ : ℂ) {g₀ g₁ f : ℝ → ℂ}
    (hg : IsSLQuasiSol a b p q r g₀ g₁ f) :
    IsSLQuasiSol a b p q r (fun t ↦ c₀ * g₀ t) (fun t ↦ c₀ * g₁ t) (fun t ↦ c₀ * f t) := by
  have hloc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (c₀ * f t)) (openInterval a b) volume := by
    have hsm : LocallyIntegrableOn (fun t ↦ c₀ • ((r t : ℂ) * f t)) (openInterval a b) volume :=
      hg.2.1.smul c₀
    exact hsm.congr (Eventually.of_forall fun t ↦ by dsimp only; rw [smul_eq_mul]; ring)
  refine ⟨hg.1.smul c₀, hloc, fun c d hc hd hcd ↦ ?_⟩
  obtain ⟨hac, heq⟩ := hg.2.2 c d hc hd hcd
  refine ⟨hac.const_smul c₀, ?_⟩
  have hcongr : (fun t ↦ (q t : ℂ) * (c₀ * g₀ t) - (r t : ℂ) * (c₀ * f t)) =
      fun t ↦ c₀ * ((q t : ℂ) * g₀ t - (r t : ℂ) * f t) := funext fun _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← heq]
  dsimp only
  ring

theorem IsSLQuasiSol.mono {a b a' b' : EReal} {p q r : ℝ → ℝ} {g₀ g₁ f : ℝ → ℂ}
    (hg : IsSLQuasiSol a b p q r g₀ g₁ f) (ha : a ≤ a') (hb : b' ≤ b) :
    IsSLQuasiSol a' b' p q r g₀ g₁ f := by
  have hsub : openInterval a' b' ⊆ openInterval a b :=
    fun _ ⟨hx1, hx2⟩ ↦ ⟨ha.trans_lt hx1, hx2.trans_le hb⟩
  exact ⟨hg.1.mono ha hb, hg.2.1.mono_set hsub,
    fun c d hc hd hcd ↦ hg.2.2 c d (hsub hc) (hsub hd) hcd⟩

theorem IsSLQuasiSol.congr_rhs {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {g₀ g₁ f f' : ℝ → ℂ} (hg : IsSLQuasiSol a b p q r g₀ g₁ f)
    (hae : f =ᵐ[slMeasure a b r] f') :
    IsSLQuasiSol a b p q r g₀ g₁ f' := by
  rw [ae_slMeasure_eq h] at hae
  have hae_mul : (fun t ↦ (r t : ℂ) * f t) =ᵐ[volume.restrict (openInterval a b)]
      fun t ↦ (r t : ℂ) * f' t := hae.mono fun t ht ↦ by dsimp only; rw [ht]
  refine ⟨hg.1, hg.2.1.congr hae_mul, fun c d hc hd hcd ↦ ?_⟩
  obtain ⟨hac, heq⟩ := hg.2.2 c d hc hd hcd
  refine ⟨hac, heq.trans (intervalIntegral.integral_congr_ae_restrict ?_)⟩
  have hsub : Set.uIoc c d ⊆ openInterval a b :=
    uIoc_subset_uIcc.trans (uIcc_of_le hcd ▸ Icc_subset_openInterval hc hd)
  exact (ae_restrict_of_ae_restrict_of_subset hsub hae).mono fun t ht ↦ by dsimp only; rw [ht]


end Papers.arxiv_2110_15913
