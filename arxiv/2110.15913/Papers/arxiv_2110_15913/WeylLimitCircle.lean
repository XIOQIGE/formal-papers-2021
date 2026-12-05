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

public import Papers.arxiv_2110_15913.WeylAlternative

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weyl's Limit-Circle / Limit-Point Alternative

This module formalizes Weyl's limit-circle / limit-point classification at interval endpoints,
single-parameter invariance, regular-endpoint sufficiency, and Weyl's alternative for nonreal
spectral parameters under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».IsLimitCircleAtRight`,
  `Papers.«arxiv-2110.15913».IsLimitPointAtRight`,
  `Papers.«arxiv-2110.15913».IsLimitCircleAtLeft`,
  `Papers.«arxiv-2110.15913».IsLimitPointAtLeft`,
  `Papers.«arxiv-2110.15913».IsQuasiRegular`: endpoint classification and reflection equivalences.
* `Papers.«arxiv-2110.15913».isLimitCircleAtRight_iff_exists_z`,
  `Papers.«arxiv-2110.15913».isLimitCircleAtRight_of_integrableOn`: single-parameter invariance
  and regular-endpoint sufficiency.
* `Papers.«arxiv-2110.15913».weyl_alternative_right`,
  `Papers.«arxiv-2110.15913».weyl_alternative_left`: Weyl's alternative at both endpoints.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 531–559,
  Theorem 2.5 `\label{t2.5}` and Definition 2.6 `\label{d2.6}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Limit-Circle / Limit-Point Predicates, Reflection, and Endpoint Criteria -/

section EndpointClassification

/-- Limit-circle property at `b`: every solution of `(τ - z) u = 0` is `L²` near `b`. -/
@[expose] def IsLimitCircleAtRight (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  ∀ (z : ℂ) (u₀ u₁ : ℝ → ℂ),
    IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) → MemL2NearRight a b r u₀

/-- Definitional unfolding of `IsLimitCircleAtRight`. -/
theorem isLimitCircleAtRight_def (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitCircleAtRight a b p q r = (∀ (z : ℂ) (u₀ u₁ : ℝ → ℂ),
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) → MemL2NearRight a b r u₀) := rfl

@[simp, grind =] theorem isLimitCircleAtRight_iff (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitCircleAtRight a b p q r ↔ ∀ (z : ℂ) (u₀ u₁ : ℝ → ℂ),
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) → MemL2NearRight a b r u₀ := Iff.rfl

/-- Limit-point property at `b`: negation of `IsLimitCircleAtRight`. -/
@[expose] def IsLimitPointAtRight (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  ¬ IsLimitCircleAtRight a b p q r

/-- Definitional unfolding of `IsLimitPointAtRight`. -/
theorem isLimitPointAtRight_def (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitPointAtRight a b p q r = ¬ IsLimitCircleAtRight a b p q r := rfl

@[simp, grind =] theorem isLimitPointAtRight_iff (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitPointAtRight a b p q r ↔ ¬ IsLimitCircleAtRight a b p q r := Iff.rfl

/-- Limit-circle property at `a`: every solution of `(τ - z) u = 0` is `L²` near `a`. -/
@[expose] def IsLimitCircleAtLeft (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  ∀ (z : ℂ) (u₀ u₁ : ℝ → ℂ),
    IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) → MemL2NearLeft a b r u₀

/-- Definitional unfolding of `IsLimitCircleAtLeft`. -/
theorem isLimitCircleAtLeft_def (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitCircleAtLeft a b p q r = (∀ (z : ℂ) (u₀ u₁ : ℝ → ℂ),
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) → MemL2NearLeft a b r u₀) := rfl

@[simp, grind =] theorem isLimitCircleAtLeft_iff (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitCircleAtLeft a b p q r ↔ ∀ (z : ℂ) (u₀ u₁ : ℝ → ℂ),
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) → MemL2NearLeft a b r u₀ := Iff.rfl

/-- Limit-point property at `a`: negation of `IsLimitCircleAtLeft`. -/
@[expose] def IsLimitPointAtLeft (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  ¬ IsLimitCircleAtLeft a b p q r

/-- Definitional unfolding of `IsLimitPointAtLeft`. -/
theorem isLimitPointAtLeft_def (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitPointAtLeft a b p q r = ¬ IsLimitCircleAtLeft a b p q r := rfl

@[simp, grind =] theorem isLimitPointAtLeft_iff (a b : EReal) (p q r : ℝ → ℝ) :
    IsLimitPointAtLeft a b p q r ↔ ¬ IsLimitCircleAtLeft a b p q r := Iff.rfl

/-- Quasi-regularity on `(a, b)`: limit-circle property at both endpoints `a` and `b`. -/
@[expose] def IsQuasiRegular (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  IsLimitCircleAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r

/-- Definitional unfolding of `IsQuasiRegular`. -/
theorem isQuasiRegular_def (a b : EReal) (p q r : ℝ → ℝ) :
    IsQuasiRegular a b p q r =
      (IsLimitCircleAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r) := rfl

@[simp, grind =] theorem isQuasiRegular_iff (a b : EReal) (p q r : ℝ → ℝ) :
    IsQuasiRegular a b p q r ↔
      IsLimitCircleAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r := Iff.rfl

variable {a b : EReal} {p q r : ℝ → ℝ}

/-- Membership in the reflected open interval `(-b, -a)` via negation. -/
theorem neg_mem_openInterval_reflect {c : ℝ} :
    (-c : ℝ) ∈ openInterval (-b) (-a) ↔ c ∈ openInterval a b := by
  simp only [mem_openInterval_iff, EReal.coe_neg, EReal.neg_lt_neg_iff, and_comm]

private lemma mem_openInterval_reflect_iff {c : ℝ} :
    c ∈ openInterval (-b) (-a) ↔ -c ∈ openInterval a b := by
  simpa only [neg_neg] using @neg_mem_openInterval_reflect a b (-c)

/-- Reflection equivalence between `MemL2NearLeft` and `MemL2NearRight`. -/
theorem memL2NearLeft_reflect_iff {u : ℝ → ℂ} :
    MemL2NearLeft a b r u ↔
      MemL2NearRight (-b) (-a) (fun x ↦ r (-x)) (fun x ↦ u (-x)) := by
  refine ⟨fun ⟨c, hc, hm⟩ ↦ ⟨-c, neg_mem_openInterval_reflect.mpr hc, ?_⟩,
    fun ⟨c, hc, hm⟩ ↦ ⟨-c, mem_openInterval_reflect_iff.mp hc, ?_⟩⟩
  · rw [EReal.coe_neg]; exact hm.comp_measurePreserving (measurePreserving_neg_slMeasure a c r)
  · have hmp := measurePreserving_neg_slMeasure_symm a ((-c : ℝ) : EReal) r
    rw [EReal.coe_neg, neg_neg] at hmp
    exact (hm.comp_measurePreserving hmp).ae_eq (Eventually.of_forall fun _ ↦ by simp)

/-- Reflection equivalence between `MemL2NearRight` and `MemL2NearLeft`. -/
theorem memL2NearRight_reflect_iff {u : ℝ → ℂ} :
    MemL2NearRight a b r u ↔
      MemL2NearLeft (-b) (-a) (fun x ↦ r (-x)) (fun x ↦ u (-x)) := by
  simpa only [neg_neg] using
    (@memL2NearLeft_reflect_iff (-b) (-a) (fun x ↦ r (-x)) (fun x ↦ u (-x))).symm

private lemma ac_of_int {F G : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d) (hi : IntegrableOn G (Set.Icc c d))
    (he : ∀ t ∈ Set.Icc c d, F t - F c = ∫ s in c..t, G s) :
    AbsolutelyContinuousOnInterval F c d :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := F) hcd hi).mpr fun t ht ↦ by rw [← he t ht]; abel).1

/-- Reflection symmetry of Sturm–Liouville quasi-differential solutions. -/
theorem isSLQuasiSol_reflect (h : Hypothesis2_1 a b p q r) {g₀ g₁ f : ℝ → ℂ}
    (hg : IsSLQuasiSol a b p q r g₀ g₁ f) :
    IsSLQuasiSol (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x))
      (fun x ↦ g₀ (-x)) (fun x ↦ -g₁ (-x)) (fun x ↦ f (-x)) := by
  have href := h.reflect
  have hmap : MapsTo Neg.neg (openInterval (-b) (-a)) (openInterval a b) :=
    fun _ hx ↦ mem_openInterval_reflect_iff.mp hx
  have hg0_c := hg.1.1.comp continuous_neg.continuousOn hmap
  have hg1_c := (hg.1.2.1.comp continuous_neg.continuousOn hmap).neg
  have hloc : LocallyIntegrableOn (fun t ↦ (r (-t) : ℂ) * f (-t))
      (openInterval (-b) (-a)) volume := fun x hx ↦ by
    obtain ⟨U, hU, hint⟩ := hg.2.1 (-x) (hmap hx)
    rw [(isOpen_openInterval a b).nhdsWithin_eq (hmap hx)] at hU
    exact ⟨Neg.neg ⁻¹' U, nhdsWithin_le_nhds (continuous_neg.continuousAt.preimage_mem_nhds hU),
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hint⟩
  have heq1 c d (hc : c ∈ openInterval (-b) (-a)) (hd : d ∈ openInterval (-b) (-a))
      (hcd : c ≤ d) : g₀ (-d) - g₀ (-c) = ∫ t in c..d, ((p (-t))⁻¹ : ℂ) * -g₁ (-t) := by
    have h1 := intervalIntegral.integral_comp_neg (a := c) (b := d) (fun t ↦ ((p t)⁻¹ : ℂ) * g₁ t)
    rw [← (hg.1.2.2 (-d) (-c) (hmap hd) (hmap hc) (neg_le_neg hcd)).2] at h1
    rw [intervalIntegral.integral_congr (g := fun t ↦ -(((p (-t))⁻¹ : ℂ) * g₁ (-t)))
      (fun _ _ ↦ by ring), intervalIntegral.integral_neg, h1]; ring
  have heq2 c d (hc : c ∈ openInterval (-b) (-a)) (hd : d ∈ openInterval (-b) (-a))
      (hcd : c ≤ d) : -g₁ (-d) - -g₁ (-c) =
        ∫ t in c..d, ((q (-t) : ℂ) * g₀ (-t) - (r (-t) : ℂ) * f (-t)) := by
    rw [intervalIntegral.integral_comp_neg (a := c) (b := d)
      (fun t ↦ (q t : ℂ) * g₀ t - (r t : ℂ) * f t),
      ← (hg.2.2 (-d) (-c) (hmap hd) (hmap hc) (neg_le_neg hcd)).2]; ring
  exact ⟨⟨hg0_c, hg1_c, fun c d hc hd hcd ↦ ⟨ac_of_int hcd
      (integrableOn_inv_p_mul_cont href hg1_c hc hd)
      fun t ht ↦ heq1 c t hc (Icc_subset_openInterval hc hd ht) ht.1, heq1 c d hc hd hcd⟩⟩,
    hloc, fun c d hc hd hcd ↦ ⟨ac_of_int hcd ((integrableOn_q_mul_cont href hg0_c hc hd).sub
      (hloc.integrableOn_compact_subset (Icc_subset_openInterval hc hd) isCompact_Icc))
      fun t ht ↦ heq2 c t hc (Icc_subset_openInterval hc hd ht) ht.1, heq2 c d hc hd hcd⟩⟩

/-- Reflection equivalence between `IsLimitCircleAtLeft` and `IsLimitCircleAtRight`. -/
theorem isLimitCircleAtLeft_iff_reflect (h : Hypothesis2_1 a b p q r) :
    IsLimitCircleAtLeft a b p q r ↔
      IsLimitCircleAtRight (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) := by
  refine ⟨fun hL z _ _ hu ↦ ?_, fun hR z _ _ hu ↦
    memL2NearLeft_reflect_iff.mpr (hR z _ _ (isSLQuasiSol_reflect h hu))⟩
  have hu_ref := isSLQuasiSol_reflect h.reflect hu; simp only [neg_neg] at hu_ref
  simpa only [neg_neg] using memL2NearLeft_reflect_iff.mp (hL z _ _ hu_ref)

/-- Reflection equivalence between `IsLimitPointAtLeft` and `IsLimitPointAtRight`. -/
theorem isLimitPointAtLeft_iff_reflect (h : Hypothesis2_1 a b p q r) :
    IsLimitPointAtLeft a b p q r ↔
      IsLimitPointAtRight (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) :=
  not_congr (isLimitCircleAtLeft_iff_reflect h)

/-- Reflection equivalence between `IsLimitCircleAtRight` and `IsLimitCircleAtLeft`. -/
theorem isLimitCircleAtRight_iff_reflect (h : Hypothesis2_1 a b p q r) :
    IsLimitCircleAtRight a b p q r ↔
      IsLimitCircleAtLeft (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) := by
  simpa only [neg_neg] using (isLimitCircleAtLeft_iff_reflect h.reflect).symm

/-- Reflection equivalence between `IsLimitPointAtRight` and `IsLimitPointAtLeft`. -/
theorem isLimitPointAtRight_iff_reflect (h : Hypothesis2_1 a b p q r) :
    IsLimitPointAtRight a b p q r ↔
      IsLimitPointAtLeft (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) :=
  not_congr (isLimitCircleAtRight_iff_reflect h)

/-- Reflection invariance of `IsQuasiRegular`. -/
theorem isQuasiRegular_iff_reflect (h : Hypothesis2_1 a b p q r) :
    IsQuasiRegular a b p q r ↔
      IsQuasiRegular (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) := by
  rw [isQuasiRegular_iff, isQuasiRegular_iff, isLimitCircleAtLeft_iff_reflect h,
    isLimitCircleAtRight_iff_reflect h, and_comm]

private lemma memL2NearRight_congr_openInterval (h : Hypothesis2_1 a b p q r) {u v : ℝ → ℂ}
    (huv : EqOn u v (openInterval a b)) : MemL2NearRight a b r u ↔ MemL2NearRight a b r v := by
  suffices ∀ {u₁ u₂ : ℝ → ℂ}, EqOn u₁ u₂ (openInterval a b) →
      MemL2NearRight a b r u₁ → MemL2NearRight a b r u₂ from ⟨this huv, this huv.symm⟩
  intro _ _ heq ⟨c, hc, hm⟩; refine ⟨c, hc, hm.ae_eq ?_⟩
  rw [ae_slMeasure_eq (h.mono hc.2 hc.1.le le_rfl)]
  exact (ae_restrict_mem (MeasurableSet.openInterval c b)).mono fun _ hx ↦
    heq ⟨hc.1.trans hx.1, hx.2⟩

/-- Subinterval invariance of `IsLimitCircleAtRight`. -/
theorem isLimitCircleAtRight_subinterval_iff (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) :
    IsLimitCircleAtRight c b p q r ↔ IsLimitCircleAtRight a b p q r :=
  have h_cb := h.mono hc.2 hc.1.le le_rfl
  ⟨fun hLC_cb z u₀ u₁ hu ↦ let ⟨d, hd⟩ := nonempty_openInterval hc.2
    ⟨d, ⟨hc.1.trans hd.1, hd.2⟩, (memL2NearRight_iff_memLp h_cb
      (hu.1.1.mono fun _ hx ↦ ⟨hc.1.trans hx.1, hx.2⟩) hd).mp
        (hLC_cb z u₀ u₁ (hu.mono hc.1.le le_rfl))⟩,
   fun hLC_ab z u₀ u₁ hu ↦ let ⟨x₀, hx₀⟩ := nonempty_openInterval hc.2
    have hx₀_ab : x₀ ∈ openInterval a b := ⟨hc.1.trans hx₀.1, hx₀.2⟩
    have hU := isSLQuasiSol_slHomSol h z hx₀_ab (u₀ x₀) (u₁ x₀)
    (memL2NearRight_congr_openInterval h_cb
      (eqOn_slHomSol_of_isSLQuasiSol_subinterval h hc.1.le le_rfl z hx₀ hu rfl rfl).1.symm).mp
      ⟨x₀, hx₀, (memL2NearRight_iff_memLp h hU.1.1 hx₀_ab).mp (hLC_ab z _ _ hU)⟩⟩

/-- Subinterval invariance of `IsLimitPointAtRight`. -/
theorem isLimitPointAtRight_subinterval_iff (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) :
    IsLimitPointAtRight c b p q r ↔ IsLimitPointAtRight a b p q r :=
  not_congr (isLimitCircleAtRight_subinterval_iff h hc)

/-- Subinterval invariance of `IsLimitCircleAtLeft`. -/
theorem isLimitCircleAtLeft_subinterval_iff (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) :
    IsLimitCircleAtLeft a c p q r ↔ IsLimitCircleAtLeft a b p q r := by
  rw [isLimitCircleAtLeft_iff_reflect (h.mono hc.1 le_rfl hc.2.le),
    isLimitCircleAtLeft_iff_reflect h]
  simpa only [EReal.coe_neg] using
    isLimitCircleAtRight_subinterval_iff h.reflect (neg_mem_openInterval_reflect.mpr hc)

/-- Subinterval invariance of `IsLimitPointAtLeft`. -/
theorem isLimitPointAtLeft_subinterval_iff (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) :
    IsLimitPointAtLeft a c p q r ↔ IsLimitPointAtLeft a b p q r :=
  not_congr (isLimitCircleAtLeft_subinterval_iff h hc)

private lemma isCountablyGenerated_leftFilter' (b : EReal) :
    (leftFilter b).IsCountablyGenerated := by
  induction b using EReal.rec with
  | bot =>
    simp only [leftFilter_def, show Set.Iio (⊥ : EReal) = ∅ by ext; simp, nhdsWithin_empty,
      Filter.comap_bot]; infer_instance
  | coe _ => rw [leftFilter_coe]; infer_instance
  | top => rw [leftFilter_top]; infer_instance

/-- Equivalence between `L²(slMeasure)` membership and weighted integrability on `(α, β)`. -/
theorem memLp_slMeasure_iff_integrableOn {α β : EReal} (h : Hypothesis2_1 α β p q r)
    {u : ℝ → ℂ} : MemLp u 2 (slMeasure α β r) ↔
      AEStronglyMeasurable u (volume.restrict (openInterval α β)) ∧
        IntegrableOn (fun x ↦ r x * ‖u x‖ ^ 2) (openInterval α β) volume := by
  have hrm := h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume.restrict (openInterval α β), ENNReal.ofReal (r x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨fun hm ↦ ?_, fun ⟨⟨g, hg, hae⟩, hint⟩ ↦ ?_⟩
  · have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    rw [slMeasure_def, integrable_withDensity_iff_integrable_smul₀' hrm hlt] at hint
    rcases hm.aestronglyMeasurable with ⟨g, hg, hae⟩
    exact ⟨⟨g, hg, (ae_slMeasure_eq h) ▸ hae⟩,
      hint.congr (h.ae_r_pos.mono fun _ hrx ↦ by simp [ENNReal.toReal_ofReal hrx.le])⟩
  · rw [memLp_two_iff_integrable_sq_norm ⟨g, hg, (ae_slMeasure_eq h).symm ▸ hae⟩, slMeasure_def,
      integrable_withDensity_iff_integrable_smul₀' hrm hlt]
    exact hint.congr (h.ae_r_pos.mono fun _ hrx ↦ by simp [ENNReal.toReal_ofReal hrx.le])

private abbrev indToLp (h : Hypothesis2_1 a b p q r) {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) :
    SLHilbert a b r :=
  (memLp_indicator_Icc_of_continuousOn h hc hd (hu.mono (Icc_subset_openInterval hc hd))).toLp
    ((Set.Icc c d).indicator u)

private lemma int_r_sq_Icc' (h : Hypothesis2_1 a b p q r) {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) :
    IntegrableOn (fun x ↦ r x * ‖u x‖ ^ 2) (Set.Icc c d) volume :=
  ((((memLp_slMeasure_iff_integrableOn h).mp (memLp_indicator_Icc_of_continuousOn h hc hd
    (hu.mono (Icc_subset_openInterval hc hd)))).2.mono_set
    (Icc_subset_openInterval hc hd)).congr_fun_ae
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦ by simp [hx]))

private lemma inner_indToLp_eq (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) {u v : ℝ → ℂ}
    (hu : ContinuousOn u (openInterval a b)) (hv : ContinuousOn v (openInterval a b)) :
    ⟪indToLp h hc hd hu, indToLp h hc hd hv⟫_ℂ = ∫ t in c..d, (r t : ℂ) * conj (u t) * v t := by
  have hum :=
    memLp_indicator_Icc_of_continuousOn h hc hd (hu.mono (Icc_subset_openInterval hc hd))
  rw [inner_slHilbert_eq_integral_Icc h hc hd hcd, intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_of_le hcd]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_openInterval hc hd))
    ((ae_slMeasure_eq h) ▸ hum.coeFn_toLp), ae_restrict_mem measurableSet_Ioc] with t ht hx
  simp [ht, Ioc_subset_Icc_self hx]

private lemma norm_sq_indToLp_eq (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d)
    {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) :
    ‖indToLp h hc hd hu‖ ^ 2 = ∫ t in c..d, r t * ‖u t‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_indToLp_eq h hc hd hcd hu hu,
    show (fun t ↦ (r t : ℂ) * conj (u t) * u t) = fun t ↦ ((r t * ‖u t‖ ^ 2 : ℝ) : ℂ) from
      funext fun t ↦ by rw [mul_assoc, mul_comm (conj (u t)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; push_cast; rfl, intervalIntegral.integral_ofReal]; simp

private lemma norm_sq_int_r_mul_le (h : Hypothesis2_1 a b p q r) {c x : ℝ}
    (hc : c ∈ openInterval a b) (hx : x ∈ openInterval a b) (hcx : c ≤ x) {w v : ℝ → ℂ}
    (hw : ContinuousOn w (openInterval a b)) (hv : ContinuousOn v (openInterval a b)) :
    ‖∫ t in c..x, (r t : ℂ) * w t * v t‖ ^ 2 ≤
      (∫ t in c..x, r t * ‖w t‖ ^ 2) * ∫ t in c..x, r t * ‖v t‖ ^ 2 := by
  have hwc := Complex.continuous_conj.comp_continuousOn hw
  have h1 := mul_self_le_mul_self (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (indToLp h hc hx hwc) (indToLp h hc hx hv))
  rw [show ⟪indToLp h hc hx hwc, indToLp h hc hx hv⟫_ℂ = ∫ t in c..x, (r t : ℂ) * w t * v t by
      simpa only [Function.comp_apply, Complex.conj_conj] using
        inner_indToLp_eq h hc hx hcx hwc hv,
    ← sq, mul_mul_mul_comm, ← sq, ← sq, norm_sq_indToLp_eq h hc hx hcx hwc,
    norm_sq_indToLp_eq h hc hx hcx hv] at h1
  simpa only [Function.comp_apply, Complex.norm_conj] using h1

private lemma int_le_openInt {c x : ℝ} (hcx : c ≤ x) (hxb : (x : EReal) < b)
    {F : ℝ → ℝ} (hFi : IntegrableOn F (openInterval c b) volume)
    (hFnn : ∀ᵐ t ∂volume.restrict (openInterval c b), 0 ≤ F t) :
    ∫ t in c..x, F t ≤ ∫ t in openInterval (c : EReal) b, F t :=
  (intervalIntegral.integral_of_le hcx).trans_le <| setIntegral_mono_set hFi hFnn <|
    Eventually.of_forall fun _ ht ↦
      ⟨EReal.coe_lt_coe_iff.mpr ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hxb⟩

private lemma int_r_sq_mono (h : Hypothesis2_1 a b p q r) {c x d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcx : c ≤ x) (hxd : x ≤ d)
    {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) :
    ∫ t in c..x, r t * ‖u t‖ ^ 2 ≤ ∫ t in c..d, r t * ‖u t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hcx, intervalIntegral.integral_of_le (hcx.trans hxd)]
  exact setIntegral_mono_set ((int_r_sq_Icc' h hc hd hu).mono_set Ioc_subset_Icc_self)
    ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
      (Icc_subset_openInterval hc hd)) h.ae_r_pos).mono fun _ hrt ↦
      mul_nonneg hrt.le (sq_nonneg _))
    (Eventually.of_forall fun _ ht ↦ ⟨ht.1, ht.2.trans hxd⟩)

private lemma memLp_cb_of_int_bdd (h : Hypothesis2_1 a b p q r) {c d₀ : ℝ}
    (hc : c ∈ openInterval a b) (hd₀ : d₀ ∈ openInterval c b) {u : ℝ → ℂ}
    (hu : ContinuousOn u (openInterval a b)) {M : ℝ}
    (hbound : ∀ d ∈ openInterval d₀ b, ∫ t in c..d, r t * ‖u t‖ ^ 2 ≤ M) :
    MemLp u 2 (slMeasure c b r) := by
  classical
  have := leftFilter_neBot hc.2; have := isCountablyGenerated_leftFilter' b
  have hsub : openInterval (c : EReal) b ⊆ openInterval a b := fun _ hx ↦ ⟨hc.1.trans hx.1, hx.2⟩
  let S : ℝ → Set ℝ := fun d ↦ if d ∈ openInterval c b then Set.Ioc c d else ∅
  have hcov : AECover (volume.restrict (openInterval c b)) (leftFilter b) S :=
    { ae_eventually_mem := (ae_restrict_mem (MeasurableSet.openInterval c b)).mono fun t ht ↦ by
        filter_upwards [openInterval_mem_leftFilter ht.2,
          openInterval_mem_leftFilter (ht.1.trans ht.2)] with d hd1 hd2
        simp only [S, hd2, ↓reduceIte, mem_Ioc]
        exact ⟨EReal.coe_lt_coe_iff.mp ht.1, (EReal.coe_lt_coe_iff.mp hd1.1).le⟩
      measurableSet := fun _ ↦ by dsimp only [S]; split_ifs <;> simp [measurableSet_Ioc] }
  rw [memLp_slMeasure_iff_integrableOn (h.mono hc.2 hc.1.le le_rfl)]
  refine ⟨(hu.mono hsub).aestronglyMeasurable (MeasurableSet.openInterval c b),
    hcov.integrable_of_integral_bounded_of_nonneg_ae M (fun d ↦ ?_)
      ((ae_restrict_of_ae_restrict_of_subset hsub h.ae_r_pos).mono fun _ hrx ↦
        mul_nonneg hrx.le (sq_nonneg _)) ?_⟩
  · dsimp only [S]; split_ifs with hd
    · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc]
      exact (int_r_sq_Icc' h hc (hsub hd) hu).mono_set
        (inter_subset_left.trans Ioc_subset_Icc_self)
    · simp
  · filter_upwards [openInterval_mem_leftFilter hd₀.2] with d hd
    have hd_cb : d ∈ openInterval c b := ⟨hd₀.1.trans hd.1, hd.2⟩
    have hsub_oc : Set.Ioc c d ⊆ openInterval c b := fun _ ht ↦
      ⟨EReal.coe_lt_coe_iff.mpr ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hd_cb.2⟩
    simp only [S, hd_cb, ↓reduceIte, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub_oc,
      ← intervalIntegral.integral_of_le (EReal.coe_lt_coe_iff.mp hd_cb.1).le]
    exact hbound d hd

private lemma tendsto_tail_integral_zero_leftFilter {c₀ : ℝ} (hc₀ : (c₀ : EReal) < b)
    {F : ℝ → ℝ} (hF : IntegrableOn F (openInterval c₀ b) volume) :
    Tendsto (fun c : ℝ ↦ ∫ t in openInterval (c : EReal) b, F t) (leftFilter b) (𝓝 0) := by
  have := isCountablyGenerated_leftFilter' b
  have h1 : Tendsto (fun c : ℝ ↦ ∫ t in openInterval (c₀ : EReal) b, (Set.Ioi c).indicator F t)
      (leftFilter b) (𝓝 (∫ _ in openInterval (c₀ : EReal) b, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖F t‖)
      (Eventually.of_forall fun _ ↦ hF.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self F t)
      hF.norm ((ae_restrict_mem (MeasurableSet.openInterval c₀ b)).mono fun t ht ↦
        tendsto_const_nhds.congr' (Filter.Eventually.mono (openInterval_mem_leftFilter ht.2)
          fun c hc ↦ (Set.indicator_of_notMem
            (not_lt.mpr (EReal.coe_lt_coe_iff.mp hc.1).le) F).symm))
  rw [integral_zero] at h1
  refine h1.congr' (Filter.Eventually.mono (openInterval_mem_leftFilter hc₀) fun c hc ↦ ?_)
  have hinter : openInterval c₀ b ∩ Set.Ioi c = openInterval (c : EReal) b := by
    ext t; simp only [mem_inter_iff, mem_openInterval_iff, mem_Ioi]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨EReal.coe_lt_coe_iff.mpr h3, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨hc.1.trans h1, h2⟩, EReal.coe_lt_coe_iff.mp h1⟩⟩
  rw [setIntegral_indicator measurableSet_Ioi, hinter]

/-- **Single-parameter limit-circle criterion at `b`.** -/
theorem isLimitCircleAtRight_iff_exists_z (h : Hypothesis2_1 a b p q r) :
    IsLimitCircleAtRight a b p q r ↔ ∃ z₀ : ℂ, ∀ u₀ u₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z₀ * u₀ t) → MemL2NearRight a b r u₀ := by
  refine ⟨fun hLC ↦ ⟨0, hLC 0⟩, fun ⟨z₀, hz₀⟩ z v₀ v₁ hv ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ := nonempty_openInterval h.lt
  let u₁ := slHomSol h z₀ c₀ 1 0; let u₁' := slHomQuasiDeriv h z₀ c₀ 1 0
  let u₂ := slHomSol h z₀ c₀ 0 1; let u₂' := slHomQuasiDeriv h z₀ c₀ 0 1
  have hu₁ := isSLQuasiSol_slHomSol h z₀ hc₀ 1 0; have hu₂ := isSLQuasiSol_slHomSol h z₀ hc₀ 0 1
  have hm₁ := (memL2NearRight_iff_forall h hu₁.1.1).mp (hz₀ u₁ u₁' hu₁)
  have hm₂ := (memL2NearRight_iff_forall h hu₂.1.1).mp (hz₀ u₂ u₂' hu₂)
  let B : ℝ → ℝ := fun t ↦ r t * (‖u₁ t‖ ^ 2 + ‖u₂ t‖ ^ 2)
  have hB0 : IntegrableOn B (openInterval c₀ b) volume :=
    ((((memLp_slMeasure_iff_integrableOn (h.mono hc₀.2 hc₀.1.le le_rfl)).mp (hm₁ c₀ hc₀)).2).add
      (((memLp_slMeasure_iff_integrableOn (h.mono hc₀.2 hc₀.1.le le_rfl)).mp
        (hm₂ c₀ hc₀)).2)).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.add_apply, B]; ring) (MeasurableSet.openInterval c₀ b)
  have := leftFilter_neBot hc₀.2
  obtain ⟨c, hc_c₀b, hsmall⟩ := (Filter.Eventually.and (openInterval_mem_leftFilter hc₀.2)
    ((tendsto_order.mp (((by fun_prop : Continuous fun s : ℝ ↦ 2 * ‖z - z₀‖ ^ 2 * s ^ 2).tendsto
      0).comp (tendsto_tail_integral_zero_leftFilter hc₀.2 hB0))).2 (1 / 2) (by norm_num)
      |>.mono fun _ hc ↦ hc.le)).exists
  have hc : c ∈ openInterval a b := ⟨hc₀.1.trans hc_c₀b.1, hc_c₀b.2⟩
  obtain ⟨d₀, hd₀⟩ := nonempty_openInterval hc.2
  have hsub_cb : openInterval (c : EReal) b ⊆ openInterval a b :=
    fun _ hx ↦ ⟨hc.1.trans hx.1, hx.2⟩
  let K : ℝ := ∫ t in openInterval (c : EReal) b, B t
  have hBc : IntegrableOn B (openInterval c b) volume :=
    hB0.mono_set fun _ hx ↦ ⟨hc_c₀b.1.trans hx.1, hx.2⟩
  have hBnn : ∀ᵐ t ∂volume.restrict (openInterval c b), 0 ≤ B t :=
    (ae_restrict_of_ae_restrict_of_subset hsub_cb h.ae_r_pos).mono fun _ hrt ↦
      mul_nonneg hrt.le (by positivity)
  let h₀ : ℝ → ℂ := fun x ↦ slWronskian u₁ u₁' v₀ v₁ c * u₂ x - slWronskian u₂ u₂' v₀ v₁ c * u₁ x
  have hh₀ : IntegrableOn (fun x ↦ r x * ‖h₀ x‖ ^ 2) (openInterval c b) volume :=
    ((memLp_slMeasure_iff_integrableOn (h.mono hc.2 hc.1.le le_rfl)).mp
      (((hm₂ c hc).const_mul _).sub ((hm₁ c hc).const_mul _))).2
  let H₀ : ℝ := ∫ x in openInterval (c : EReal) b, r x * ‖h₀ x‖ ^ 2
  refine ⟨c, hc, memLp_cb_of_int_bdd h hc hd₀ hv.1.1 (M := 4 * H₀) fun d hd_d₀b ↦ ?_⟩
  have hd_cb : d ∈ openInterval c b := ⟨hd₀.1.trans hd_d₀b.1, hd_d₀b.2⟩
  have hd : d ∈ openInterval a b := ⟨hc.1.trans hd_cb.1, hd_cb.2⟩
  have hcd : c < d := EReal.coe_lt_coe_iff.mp hd_cb.1
  let S : ℝ := ∫ x in c..d, r x * ‖v₀ x‖ ^ 2
  have hg_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * ((z - z₀) * v₀ t))
      (openInterval a b) volume :=
    ((Complex.ofRealCLM.locallyIntegrableOn_comp h.locallyIntegrableOn_r).mul_continuousOn
      (continuousOn_const.mul hv.1.1) (isOpen_openInterval a b).isLocallyClosed).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hpt x (hx_cc : x ∈ Set.Icc c d) : ‖v₀ x‖ ^ 2 ≤
      2 * ‖h₀ x‖ ^ 2 + 2 * ‖z - z₀‖ ^ 2 * K * S * (‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2) := by
    have hx_ab := Icc_subset_openInterval hc hd hx_cc
    have hvop := (variation_of_parameters h hu₁ hu₂
      (fun _ ht ↦ wronskian_slHomSol_basis h z₀ hc₀ ht) hg_loc
      (hv.congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring)) hc hx_ab).1
    have hint_w w (hw : ContinuousOn w (openInterval a b)) :
        IntervalIntegrable (fun t ↦ (r t : ℂ) * w t * v₀ t) volume c x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx_cc.1).mpr <|
        ((Complex.ofRealCLM.integrableOn_comp (h.integrableOn_r_Icc hc hx_ab)).mul_continuousOn
          ((hw.mono (Icc_subset_openInterval hc hx_ab)).mul
            (hv.1.1.mono (Icc_subset_openInterval hc hx_ab))) isCompact_Icc).congr_fun
          (fun _ _ ↦ by dsimp only [Function.comp_apply, Pi.mul_apply]; simp [mul_assoc])
          measurableSet_Icc
    let J₁ := ∫ t in c..x, (r t : ℂ) * u₁ t * v₀ t
    let J₂ := ∫ t in c..x, (r t : ℂ) * u₂ t * v₀ t
    have hsplit : (∫ t in c..x, (r t : ℂ) * (u₁ x * u₂ t - u₂ x * u₁ t) * ((z - z₀) * v₀ t)) =
        (z - z₀) * (u₁ x * J₂ - u₂ x * J₁) := by
      rw [(intervalIntegral.integral_congr fun _ _ ↦ by ring : _ = ∫ t in c..x,
        ((z - z₀) * u₁ x) * ((r t : ℂ) * u₂ t * v₀ t) -
          ((z - z₀) * u₂ x) * ((r t : ℂ) * u₁ t * v₀ t)),
        intervalIntegral.integral_sub ((hint_w u₂ hu₂.1.1).const_mul _)
          ((hint_w u₁ hu₁.1.1).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have hBx : (∫ t in c..x, r t * ‖u₁ t‖ ^ 2) + (∫ t in c..x, r t * ‖u₂ t‖ ^ 2) ≤ K := by
      rw [← intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hx_cc.1).mpr
          (int_r_sq_Icc' h hc hx_ab hu₁.1.1))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hx_cc.1).mpr
          (int_r_sq_Icc' h hc hx_ab hu₂.1.1)),
        intervalIntegral.integral_congr (g := B) (fun _ _ ↦ by dsimp only [B]; ring)]
      exact int_le_openInt hx_cc.1 hx_ab.2 hBc hBnn
    have hJ : ‖J₁‖ ^ 2 + ‖J₂‖ ^ 2 ≤ K * S :=
      (show ‖J₁‖ ^ 2 + ‖J₂‖ ^ 2 ≤ ((∫ t in c..x, r t * ‖u₁ t‖ ^ 2) +
          ∫ t in c..x, r t * ‖u₂ t‖ ^ 2) * ∫ t in c..x, r t * ‖v₀ t‖ ^ 2 by
        linarith [norm_sq_int_r_mul_le h hc hx_ab hx_cc.1 hu₁.1.1 hv.1.1,
          norm_sq_int_r_mul_le h hc hx_ab hx_cc.1 hu₂.1.1 hv.1.1]).trans
        (mul_le_mul hBx (int_r_sq_mono h hc hd hx_cc.1 hx_cc.2 hv.1.1)
          (by rw [← norm_sq_indToLp_eq h hc hx_ab hx_cc.1 hv.1.1]; positivity)
          (integral_nonneg_of_ae hBnn))
    have hcs2 : ‖u₁ x * J₂ - u₂ x * J₁‖ ^ 2 ≤
        (‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2) * (‖J₁‖ ^ 2 + ‖J₂‖ ^ 2) := by
      have h1 := mul_self_le_mul_self (norm_nonneg _)
        (by simpa only [norm_mul] using norm_sub_le (u₁ x * J₂) (u₂ x * J₁))
      nlinarith [sq_nonneg (‖u₁ x‖ * ‖J₁‖ - ‖u₂ x‖ * ‖J₂‖)]
    have hadd2 : ‖h₀ x + (z - z₀) * (u₁ x * J₂ - u₂ x * J₁)‖ ^ 2 ≤
        2 * ‖h₀ x‖ ^ 2 + 2 * ‖z - z₀‖ ^ 2 * ‖u₁ x * J₂ - u₂ x * J₁‖ ^ 2 := by
      have h1 := mul_self_le_mul_self (norm_nonneg _)
        (norm_add_le (h₀ x) ((z - z₀) * (u₁ x * J₂ - u₂ x * J₁)))
      rw [norm_mul] at h1; nlinarith [sq_nonneg (‖h₀ x‖ - ‖z - z₀‖ * ‖u₁ x * J₂ - u₂ x * J₁‖)]
    rw [hvop, hsplit]; refine hadd2.trans ?_
    have h3 := hcs2.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * ‖z - z₀‖ ^ 2 by positivity)]
  have hsub_oc : Set.Ioc c d ⊆ openInterval c b := fun _ ht ↦
    ⟨EReal.coe_lt_coe_iff.mpr ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hd_cb.2⟩
  have hS_nn : 0 ≤ S := by
    dsimp only [S]; rw [← norm_sq_indToLp_eq h hc hd hcd.le hv.1.1]; positivity
  let C : ℝ := 2 * ‖z - z₀‖ ^ 2 * K * S
  have hmono : S ≤ 2 * (∫ x in c..d, r x * ‖h₀ x‖ ^ 2) + C * ∫ x in c..d, B x := by
    have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr
      ((hh₀.mono_set hsub_oc).const_mul 2)
    have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr
      ((hBc.mono_set hsub_oc).const_mul C)
    have hm := intervalIntegral.integral_mono_ae_restrict hcd.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le).mpr (int_r_sq_Icc' h hc hd hv.1.1))
      (hi1.add hi2) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hc hd)
          h.ae_r_pos, ae_restrict_mem measurableSet_Icc] with x hrx hx
        have hb := mul_le_mul_of_nonneg_left (hpt x hx) hrx.le; dsimp only [B, C]; linarith)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hm; exact hm
  have hH₀_le := int_le_openInt hcd.le hd_cb.2 hh₀
    ((ae_restrict_of_ae_restrict_of_subset hsub_cb h.ae_r_pos).mono
      fun _ hrx ↦ mul_nonneg hrx.le (sq_nonneg _))
  have h1 : C * ∫ x in c..d, B x ≤ (2 * ‖z - z₀‖ ^ 2 * K ^ 2) * S :=
    (mul_le_mul_of_nonneg_left (int_le_openInt hcd.le hd_cb.2 hBc hBnn)
      (by have := integral_nonneg_of_ae hBnn; dsimp only [C]; positivity)).trans_eq
      (by dsimp only [C]; ring)
  dsimp only [Function.comp_apply] at hsmall
  have hsmall_K := mul_le_mul_of_nonneg_right hsmall hS_nn
  change S ≤ 4 * H₀; linarith

/-- **Single-parameter limit-circle criterion at `a`.** -/
theorem isLimitCircleAtLeft_iff_exists_z (h : Hypothesis2_1 a b p q r) :
    IsLimitCircleAtLeft a b p q r ↔ ∃ z₀ : ℂ, ∀ u₀ u₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z₀ * u₀ t) → MemL2NearLeft a b r u₀ := by
  rw [isLimitCircleAtLeft_iff_reflect h, isLimitCircleAtRight_iff_exists_z h.reflect]
  refine ⟨fun ⟨z₀, hz₀⟩ ↦ ⟨z₀, fun _ _ hu ↦
      memL2NearLeft_reflect_iff.mpr (hz₀ _ _ (isSLQuasiSol_reflect h hu))⟩,
    fun ⟨z₀, hz₀⟩ ↦ ⟨z₀, fun _ _ hu ↦ ?_⟩⟩
  have hu_ref := isSLQuasiSol_reflect h.reflect hu; simp only [neg_neg] at hu_ref
  simpa only [neg_neg] using memL2NearLeft_reflect_iff.mp (hz₀ _ _ hu_ref)

/-- Characterization of `IsLimitPointAtRight`. -/
theorem isLimitPointAtRight_iff_forall_exists_not_memL2NearRight (h : Hypothesis2_1 a b p q r) :
    IsLimitPointAtRight a b p q r ↔ ∀ z : ℂ, ∃ u₀ u₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧ ¬ MemL2NearRight a b r u₀ := by
  rw [isLimitPointAtRight_iff, isLimitCircleAtRight_iff_exists_z h]; push Not; rfl

/-- Characterization of `IsLimitPointAtLeft`. -/
theorem isLimitPointAtLeft_iff_forall_exists_not_memL2NearLeft (h : Hypothesis2_1 a b p q r) :
    IsLimitPointAtLeft a b p q r ↔ ∀ z : ℂ, ∃ u₀ u₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧ ¬ MemL2NearLeft a b r u₀ := by
  rw [isLimitPointAtLeft_iff, isLimitCircleAtLeft_iff_exists_z h]; push Not; rfl

/-- **Regular-endpoint limit-circle sufficiency at `b`.** -/
theorem isLimitCircleAtRight_of_integrableOn (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) (hp : IntegrableOn (fun x ↦ (p x)⁻¹) (openInterval c b) volume)
    (hq : IntegrableOn q (openInterval c b) volume)
    (hr : IntegrableOn r (openInterval c b) volume) : IsLimitCircleAtRight a b p q r := by
  rw [isLimitCircleAtRight_iff_exists_z h]; refine ⟨0, fun u₀ u₁ hu ↦ ?_⟩
  let L : ℝ → ℝ := fun t ↦ ‖(p t)⁻¹‖ + ‖q t‖; let S : ℝ → ℝ := fun t ↦ ‖u₀ t‖ + ‖u₁ t‖
  have hLi : IntegrableOn L (openInterval c b) volume := hp.norm.add hq.norm
  let M : ℝ := S c * Real.exp (∫ t in openInterval (c : EReal) b, L t)
  have hbound x (hx : x ∈ openInterval c b) : ‖u₀ x‖ ≤ M := by
    have hx_ab : x ∈ openInterval a b := ⟨hc.1.trans hx.1, hx.2⟩
    have hcx : c ≤ x := (EReal.coe_lt_coe_iff.mp hx.1).le
    have hsub := Icc_subset_openInterval hc hx_ab
    have hSc : ContinuousOn S (Set.Icc c x) :=
      ((hu.1.1.mono hsub).norm).add ((hu.1.2.1.mono hsub).norm)
    have hLcc : IntegrableOn L (Set.Icc c x) volume :=
      (h.integrableOn_inv_p_Icc hc hx_ab).norm.add (h.integrableOn_q_Icc hc hx_ab).norm
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hSc hLcc
      (Eventually.of_forall fun _ ↦ by dsimp only [L]; positivity) (fun t ht ↦ by
        have ht_ab := hsub ht
        have h0 : ‖u₀ t‖ ≤ ‖u₀ c‖ + ∫ s in c..t, ‖((p s)⁻¹ : ℂ) * u₁ s‖ :=
          (eq_add_of_sub_eq (hu.1.2.2 c t hc ht_ab ht.1).2).trans (add_comm _ _) ▸
            (norm_add_le _ _).trans
              (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
        have h1 : ‖u₁ t‖ ≤ ‖u₁ c‖ + ∫ s in c..t, ‖(q s : ℂ) * u₀ s‖ :=
          (eq_add_of_sub_eq ((hu.2.2 c t hc ht_ab ht.1).2.trans
            (intervalIntegral.integral_congr fun _ _ ↦ show (q _ : ℂ) * u₀ _ - (r _ : ℂ) *
              (0 * u₀ _) = (q _ : ℂ) * u₀ _ by ring))).trans (add_comm _ _) ▸
            (norm_add_le _ _).trans
              (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
        have hi0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (integrableOn_inv_p_mul_cont h hu.1.2.1 hc ht_ab).norm
        have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (integrableOn_q_mul_cont h hu.1.1 hc ht_ab).norm
        have hiLS := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hLcc.mono_set (Icc_subset_Icc_right ht.2)).mul_continuousOn
            (hSc.mono (Icc_subset_Icc_right ht.2)) isCompact_Icc)
        have himono := (intervalIntegral.integral_add hi0 hi1).symm.trans_le
          (intervalIntegral.integral_mono_on ht.1 (hi0.add hi1) hiLS fun s _ ↦ by
            dsimp only [Pi.add_apply, L, S]
            rw [norm_mul, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Complex.norm_real]
            nlinarith [norm_nonneg (p s)⁻¹, norm_nonneg (q s),
              norm_nonneg (u₀ s), norm_nonneg (u₁ s)])
        change S t ≤ S c + ∫ s in c..t, L s * S s; dsimp only [S]; linarith) x ⟨hcx, le_rfl⟩
    exact (le_add_of_nonneg_right (norm_nonneg (u₁ x))).trans (hgr.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (int_le_openInt hcx hx.2
        hLi (Eventually.of_forall fun _ ↦ by dsimp only [L]; positivity))) (by positivity)))
  have hsub_cb : openInterval c b ⊆ openInterval a b := fun _ hx ↦ ⟨hc.1.trans hx.1, hx.2⟩
  refine ⟨c, hc, (memLp_slMeasure_iff_integrableOn (h.mono hc.2 hc.1.le le_rfl)).mpr
    ⟨(hu.1.1.mono hsub_cb).aestronglyMeasurable (MeasurableSet.openInterval c b),
    (hr.norm.mul_const (M ^ 2)).mono'
      (hr.aestronglyMeasurable.mul (((hu.1.1.mono hsub_cb).norm.pow 2).aestronglyMeasurable
        (MeasurableSet.openInterval c b))) ?_⟩⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cb h.ae_r_pos,
    ae_restrict_mem (MeasurableSet.openInterval c b)] with x hrx hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrx.le, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hrx.le]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) (hbound x hx)) hrx.le

/-- **Regular-endpoint limit-circle sufficiency at `a`.** -/
theorem isLimitCircleAtLeft_of_integrableOn (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) (hp : IntegrableOn (fun x ↦ (p x)⁻¹) (openInterval a c) volume)
    (hq : IntegrableOn q (openInterval a c) volume)
    (hr : IntegrableOn r (openInterval a c) volume) : IsLimitCircleAtLeft a b p q r := by
  rw [isLimitCircleAtLeft_iff_reflect h]
  have htr {f : ℝ → ℝ} (hf : IntegrableOn f (openInterval a c) volume) :
      IntegrableOn (fun x ↦ f (-x)) (openInterval (-c : ℝ) (-a)) volume := by
    have hpre : Neg.neg ⁻¹' openInterval a c = openInterval (-c : ℝ) (-a) := by
      ext x; simp only [mem_preimage, mem_openInterval_iff, EReal.coe_neg, EReal.lt_neg_comm,
        EReal.neg_lt_comm, and_comm]
    exact hpre ▸ ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hf
  exact isLimitCircleAtRight_of_integrableOn h.reflect (neg_mem_openInterval_reflect.mpr hc)
    (htr hp) (htr hq) (htr hr)

/-- Any interior point `c ∈ openInterval a b` is limit-circle as left endpoint of `(c, b)`. -/
theorem isLimitCircleAtLeft_interior (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) : IsLimitCircleAtLeft c b p q r := by
  obtain ⟨d, hd⟩ := nonempty_openInterval hc.2
  have hd_ab : d ∈ openInterval a b := ⟨hc.1.trans hd.1, hd.2⟩
  refine isLimitCircleAtLeft_of_integrableOn (h.mono hc.2 hc.1.le le_rfl) hd ?_ ?_ ?_ <;>
    rw [openInterval_coe_coe]
  exacts [(h.integrableOn_inv_p_Icc hc hd_ab).mono_set Ioo_subset_Icc_self,
    (h.integrableOn_q_Icc hc hd_ab).mono_set Ioo_subset_Icc_self,
    (h.integrableOn_r_Icc hc hd_ab).mono_set Ioo_subset_Icc_self]

/-- Any interior point `c ∈ openInterval a b` is limit-circle as right endpoint of `(a, c)`. -/
theorem isLimitCircleAtRight_interior (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) : IsLimitCircleAtRight a c p q r := by
  obtain ⟨d, hd⟩ := nonempty_openInterval hc.1
  have hd_ab : d ∈ openInterval a b := ⟨hd.1, hd.2.trans hc.2⟩
  refine isLimitCircleAtRight_of_integrableOn (h.mono hc.1 le_rfl hc.2.le) hd ?_ ?_ ?_ <;>
    rw [openInterval_coe_coe]
  exacts [(h.integrableOn_inv_p_Icc hd_ab hc).mono_set Ioo_subset_Icc_self,
    (h.integrableOn_q_Icc hd_ab hc).mono_set Ioo_subset_Icc_self,
    (h.integrableOn_r_Icc hd_ab hc).mono_set Ioo_subset_Icc_self]

end EndpointClassification

/-! ### 2. Weyl's Alternative at Both Endpoints -/

section WeylAlternativeTheorem

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma lagrange_im_identity_hom (h : Hypothesis2_1 a b p q r) {z : ℂ} {u₀ u₁ : ℝ → ℂ}
    (hu : IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    slWronskian (fun t ↦ conj (u₀ t)) (fun t ↦ conj (u₁ t)) u₀ u₁ d -
        slWronskian (fun t ↦ conj (u₀ t)) (fun t ↦ conj (u₁ t)) u₀ u₁ c =
      (-(2 : ℂ) * I * (z.im : ℂ)) * ((∫ t in c..d, r t * ‖u₀ t‖ ^ 2 : ℝ) : ℂ) := by
  have hint : (fun t ↦ (r t : ℂ) * (conj (z * u₀ t) * u₀ t - conj (u₀ t) * (z * u₀ t))) =
      fun t ↦ (-(2 : ℂ) * I * (z.im : ℂ)) * ((r t * ‖u₀ t‖ ^ 2 : ℝ) : ℂ) := by
    ext t
    have hn : conj (u₀ t) * u₀ t = ((‖u₀ t‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hd' : conj z - z = -(2 : ℂ) * I * (z.im : ℂ) := by apply Complex.ext <;> simp; ring
    calc (r t : ℂ) * (conj (z * u₀ t) * u₀ t - conj (u₀ t) * (z * u₀ t))
        = (r t : ℂ) * ((conj z - z) * (conj (u₀ t) * u₀ t)) := by rw [map_mul]; ring
      _ = (-(2 : ℂ) * I * (z.im : ℂ)) * ((r t * ‖u₀ t‖ ^ 2 : ℝ) : ℂ) := by
          rw [hd', hn]; push_cast; ring
  rw [slWronskian_conj_sub_eq_integral h hu hu hc hd, hint,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

private lemma int_r_norm_sq_pos (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c < d) {u₀ : ℝ → ℂ}
    (hu₀ : ContinuousOn u₀ (openInterval a b)) (hne : ∃ x ∈ Set.Icc c d, u₀ x ≠ 0) :
    0 < ∫ t in c..d, r t * ‖u₀ t‖ ^ 2 := by
  obtain ⟨x, hx, hxne⟩ := hne
  have hnn : 0 ≤ ∫ t in c..d, r t * ‖u₀ t‖ ^ 2 := by
    rw [← norm_sq_indToLp_eq h hc hd hcd.le hu₀]; positivity
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hw0 : indToLp h hc hd hu₀ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [norm_sq_indToLp_eq h hc hd hcd.le hu₀, ← h0]
  have hsub := Icc_subset_openInterval hc hd
  have hum := memLp_indicator_Icc_of_continuousOn h hc hd (hu₀.mono hsub)
  have hae : (Set.Icc c d).indicator u₀ =ᵐ[volume.restrict (openInterval a b)] 0 := by
    rw [← ae_slMeasure_eq h]
    have h0' : (hum.toLp ((Set.Icc c d).indicator u₀) : SLHilbert a b r) = 0 := hw0
    exact hum.coeFn_toLp.symm.trans (by rw [h0']; exact Lp.coeFn_zero ℂ 2 _)
  have hae_oo : u₀ =ᵐ[volume.restrict (Set.Ioo c d)] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub) hae,
      ae_restrict_mem measurableSet_Ioo] with t ht htoo
    simpa [Ioo_subset_Icc_self htoo] using ht
  have heq_oo : EqOn u₀ 0 (Set.Ioo c d) := fun y hy ↦ by
    by_contra hne_y
    have hpos : volume (Set.Ioo c d ∩ u₀ ⁻¹' {(0 : ℂ)}ᶜ) ≠ 0 :=
      ((hu₀.mono (Ioo_subset_Icc_self.trans hsub)).isOpen_inter_preimage
        isOpen_Ioo isOpen_compl_singleton).measure_ne_zero volume ⟨y, hy, hne_y⟩
    have hnull : (volume.restrict (Set.Ioo c d)) (Set.Ioo c d ∩ u₀ ⁻¹' {(0 : ℂ)}ᶜ) = 0 :=
      measure_mono_null (fun _ ht ↦ ht.2) (ae_iff.mp hae_oo)
    rw [Measure.restrict_apply' measurableSet_Ioo,
      inter_eq_self_of_subset_left (inter_subset_left (t := u₀ ⁻¹' {(0 : ℂ)}ᶜ))] at hnull
    exact hpos hnull
  exact hxne ((heq_oo.of_subset_closure (hu₀.mono hsub) continuousOn_const
    Ioo_subset_Icc_self (closure_Ioo hcd.ne ▸ Subset.rfl)) hx)

private lemma exists_ne_zero_Icc_of_quasiDiffPair {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c < d) (h : Hypothesis2_1 a b p q r)
    {u₀ u₁ : ℝ → ℂ} (hu : IsQuasiDiffPair a b p u₀ u₁) (hne : u₁ c ≠ 0) :
    ∃ x ∈ Set.Icc c d, u₀ x ≠ 0 := by
  by_contra hall; push Not at hall
  have h_cd := h.mono (EReal.coe_lt_coe_iff.mpr hcd) hc.1.le hd.2.le
  have hae : u₀ =ᵐ[slMeasure c d r] (0 : ℝ → ℂ) := by
    rw [ae_slMeasure_eq h_cd]
    filter_upwards [ae_restrict_mem (MeasurableSet.openInterval c d)] with t ht
    rw [openInterval_coe_coe] at ht; exact hall t (Ioo_subset_Icc_self ht)
  have heq_oo := (hu.mono hc.1.le hd.2.le).eqOn_of_ae_eq h_cd (IsQuasiDiffPair.zero c d p) hae
  rw [openInterval_coe_coe] at heq_oo
  exact hne ((heq_oo.2.of_subset_closure (hu.2.1.mono (Icc_subset_openInterval hc hd))
    continuousOn_const Ioo_subset_Icc_self (closure_Ioo hcd.ne ▸ Subset.rfl)) ⟨le_rfl, hcd.le⟩)

/-- Existence of at least one `L²`-near-`b` homogeneous solution whenever `z.im ≠ 0`. -/
theorem exists_memL2NearRight_of_im_ne_zero (h : Hypothesis2_1 a b p q r) {z : ℂ}
    (hz : z.im ≠ 0) : ∃ u₀ u₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧
        (∃ x ∈ openInterval a b, u₀ x ≠ 0) ∧ MemL2NearRight a b r u₀ := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt; obtain ⟨d₀, hd₀_cb⟩ := nonempty_openInterval hc.2
  have hd₀ : d₀ ∈ openInterval a b := ⟨hc.1.trans hd₀_cb.1, hd₀_cb.2⟩
  let θ := slHomSol h z c 1 0; let θ' := slHomQuasiDeriv h z c 1 0
  let φ := slHomSol h z c 0 1; let φ' := slHomQuasiDeriv h z c 0 1
  have hθ := isSLQuasiSol_slHomSol h z hc 1 0; have hφ := isSLQuasiSol_slHomSol h z hc 0 1
  have hden : (-(2 : ℂ) * I * (z.im : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hz)
  have hφ_ne d (hd : d ∈ openInterval c b) : φ d ≠ 0 := fun h0 ↦ by
    have hd_ab : d ∈ openInterval a b := ⟨hc.1.trans hd.1, hd.2⟩
    have hcd := EReal.coe_lt_coe_iff.mp hd.1
    have hlag := lagrange_im_identity_hom h hφ hc hd_ab
    have hWc : slWronskian (fun t ↦ conj (φ t)) (fun t ↦ conj (φ' t)) φ φ' c = 0 := by
      simp [φ, slWronskian_apply, slHomSol_initial h z hc]
    have hWd : slWronskian (fun t ↦ conj (φ t)) (fun t ↦ conj (φ' t)) φ φ' d = 0 := by
      simp [slWronskian_apply, h0]
    rw [hWc, hWd, sub_zero] at hlag
    have him := congrArg (fun w : ℂ ↦ (w / (-(2 : ℂ) * I * (z.im : ℂ))).re) hlag
    rw [zero_div, Complex.zero_re, mul_div_cancel_left₀ _ hden, Complex.ofReal_re] at him
    have := int_r_norm_sq_pos h hc hd_ab hcd hφ.1.1 (exists_ne_zero_Icc_of_quasiDiffPair hc hd_ab
      hcd h hφ.1 (by simp [slHomQuasiDeriv_initial h z hc]))
    linarith
  let D : ℝ → Set ℂ := fun d ↦ {m : ℂ | ∫ t in c..d, r t * ‖θ t + m * φ t‖ ^ 2 ≤ m.im / z.im}
  have hD_ne {d : ℝ} (hd : d ∈ openInterval c b) : (D d).Nonempty := by
    let m : ℂ := -θ d / φ d; refine ⟨m, ?_⟩
    have hu : IsSLQuasiSol a b p q r (fun t ↦ θ t + m * φ t) (fun t ↦ θ' t + m * φ' t)
        (fun t ↦ z * (θ t + m * φ t)) :=
      (hθ.add h (hφ.smul m)).congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hlag := lagrange_im_identity_hom h hu hc ⟨hc.1.trans hd.1, hd.2⟩
    have h0 : θ d + m * φ d = 0 := by simp [m, div_mul_cancel₀ _ (hφ_ne d hd)]
    have h0c : conj (θ d) + conj m * conj (φ d) = 0 := by
      simpa only [map_add, map_mul, _root_.map_zero] using congrArg conj h0
    have hWd : slWronskian (fun t ↦ conj (θ t + m * φ t)) (fun t ↦ conj (θ' t + m * φ' t))
        (fun t ↦ θ t + m * φ t) (fun t ↦ θ' t + m * φ' t) d = 0 := by
      simp [slWronskian_apply, h0, h0c]
    have hWc : slWronskian (fun t ↦ conj (θ t + m * φ t)) (fun t ↦ conj (θ' t + m * φ' t))
        (fun t ↦ θ t + m * φ t) (fun t ↦ θ' t + m * φ' t) c = ((2 : ℂ) * I * (m.im : ℂ)) := by
      have hu_c : θ c + m * φ c = 1 := by simp [θ, φ, slHomSol_initial h z hc]
      have hu'_c : θ' c + m * φ' c = m := by simp [θ', φ', slHomQuasiDeriv_initial h z hc]
      simp only [slWronskian_apply, hu_c, hu'_c, map_one, one_mul, mul_one]
      apply Complex.ext <;> simp; ring
    rw [hWd, hWc, zero_sub] at hlag
    have hdiv := congrArg (fun w : ℂ ↦ (w / (-(2 : ℂ) * I * (z.im : ℂ))).re) hlag
    have heq : -((2 : ℂ) * I * (m.im : ℂ)) / (-(2 : ℂ) * I * (z.im : ℂ)) =
        ((m.im / z.im : ℝ) : ℂ) := by push_cast; field_simp [Complex.I_ne_zero, hz]
    rw [mul_div_cancel_left₀ _ hden, Complex.ofReal_re, heq, Complex.ofReal_re] at hdiv
    change ∫ t in c..d, r t * ‖θ t + m * φ t‖ ^ 2 ≤ m.im / z.im; linarith
  have hD_anti {d₁ d₂ : ℝ} (hd₁ : d₁ ∈ openInterval c b) (hd₂ : d₂ ∈ openInterval c b)
      (hle : d₁ ≤ d₂) : D d₂ ⊆ D d₁ := fun _ hm ↦
    (int_r_sq_mono h hc ⟨hc.1.trans hd₂.1, hd₂.2⟩ (EReal.coe_lt_coe_iff.mp hd₁.1).le hle
      (hθ.1.1.add (continuousOn_const.mul hφ.1.1))).trans hm
  have hD_quad {d : ℝ} (hd : d ∈ openInterval c b) (m : ℂ) :
      ∫ t in c..d, r t * ‖θ t + m * φ t‖ ^ 2 = (∫ t in c..d, r t * ‖φ t‖ ^ 2) * ‖m‖ ^ 2 +
        2 * (m * ∫ t in c..d, (r t : ℂ) * conj (θ t) * φ t).re + ∫ t in c..d, r t * ‖θ t‖ ^ 2 := by
    have hd_ab : d ∈ openInterval a b := ⟨hc.1.trans hd.1, hd.2⟩
    have hcd := (EReal.coe_lt_coe_iff.mp hd.1).le
    have hu : ContinuousOn (fun t ↦ θ t + m * φ t) (openInterval a b) :=
      hθ.1.1.add (continuousOn_const.mul hφ.1.1)
    rw [← norm_sq_indToLp_eq h hc hd_ab hcd hu]
    have hind : indToLp h hc hd_ab hu =
        indToLp h hc hd_ab hθ.1.1 + m • indToLp h hc hd_ab hφ.1.1 := by
      rw [Lp.ext_iff]; have hsub := Icc_subset_openInterval hc hd_ab
      have h1 := memLp_indicator_Icc_of_continuousOn h hc hd_ab (hu.mono hsub)
      have h2 := memLp_indicator_Icc_of_continuousOn h hc hd_ab (hθ.1.1.mono hsub)
      have h3 := memLp_indicator_Icc_of_continuousOn h hc hd_ab (hφ.1.1.mono hsub)
      filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, h3.coeFn_toLp,
        Lp.coeFn_add (indToLp h hc hd_ab hθ.1.1) (m • indToLp h hc hd_ab hφ.1.1),
        Lp.coeFn_smul m (indToLp h hc hd_ab hφ.1.1)] with t ht1 ht2 ht3 ht4 ht5
      change (h1.toLp _ : ℝ → ℂ) t = _
      rw [ht1, ht4, Pi.add_apply, ht5, Pi.smul_apply, smul_eq_mul, ht2, ht3]
      by_cases htm : t ∈ Set.Icc c d <;> simp [htm, θ, φ]
    rw [hind, norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow,
      norm_sq_indToLp_eq h hc hd_ab hcd hθ.1.1, norm_sq_indToLp_eq h hc hd_ab hcd hφ.1.1,
      inner_smul_right, inner_indToLp_eq h hc hd_ab hcd hθ.1.1 hφ.1.1]
    simp only [RCLike.re_to_complex, θ, φ]; ring
  have hD_closed {d : ℝ} (hd : d ∈ openInterval c b) : IsClosed (D d) :=
    isClosed_le (by simp_rw [hD_quad hd]; fun_prop) (by fun_prop)
  have hD_compact : IsCompact (D d₀) := by
    have hcd₀ := EReal.coe_lt_coe_iff.mp hd₀_cb.1
    have hA_pos : 0 < ∫ t in c..d₀, r t * ‖φ t‖ ^ 2 :=
      int_r_norm_sq_pos h hc hd₀ hcd₀ hφ.1.1 (exists_ne_zero_Icc_of_quasiDiffPair hc hd₀ hcd₀ h
        hφ.1 (by simp [slHomQuasiDeriv_initial h z hc]))
    let A := ∫ t in c..d₀, r t * ‖φ t‖ ^ 2; let B := ∫ t in c..d₀, r t * ‖θ t‖ ^ 2
    let C : ℂ := ∫ t in c..d₀, (r t : ℂ) * conj (θ t) * φ t
    refine Metric.isCompact_of_isClosed_isBounded (hD_closed hd₀_cb)
      (isBounded_iff_forall_norm_le.mpr ⟨(2 * ‖C‖ + |z.im|⁻¹ + 1 + |B| + 1) / A + 1, fun m hm ↦ ?_⟩)
    change ∫ t in c..d₀, r t * ‖θ t + m * φ t‖ ^ 2 ≤ m.im / z.im at hm
    rw [hD_quad hd₀_cb m] at hm
    have hre_le : -(‖m‖ * ‖C‖) ≤ (m * C).re :=
      neg_le_of_abs_le ((norm_mul m C) ▸ Complex.abs_re_le_norm (m * C))
    have him_le : m.im / z.im ≤ |z.im|⁻¹ * ‖m‖ := by
      rw [div_eq_mul_inv, mul_comm, ← abs_inv]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm m) (by positivity)
    by_contra hlt; push Not at hlt
    have hm1 : 1 < ‖m‖ := (le_add_of_nonneg_of_le (div_nonneg (by positivity) hA_pos.le)
      le_rfl).trans_lt hlt
    have hAm : 2 * ‖C‖ + |z.im|⁻¹ + 1 + |B| + 1 < A * ‖m‖ :=
      mul_comm A ‖m‖ ▸ (div_lt_iff₀ hA_pos).mp (by linarith)
    have hAm2 : (2 * ‖C‖ + |z.im|⁻¹ + 1 + |B| + 1) * ‖m‖ < A * ‖m‖ ^ 2 := by
      have := mul_lt_mul_of_pos_right hAm (by linarith : 0 < ‖m‖)
      linarith [show A * ‖m‖ * ‖m‖ = A * ‖m‖ ^ 2 by ring]
    have hB1 : |B| + 1 < (|B| + 1) * ‖m‖ := lt_mul_of_one_lt_right (by positivity) hm1
    have hCm : 0 ≤ ‖C‖ * ‖m‖ := mul_nonneg (norm_nonneg C) (norm_nonneg m)
    have hzm : 0 ≤ |z.im|⁻¹ * ‖m‖ := mul_nonneg (by positivity) (norm_nonneg m)
    have hBneg : -|B| ≤ B := neg_abs_le B
    linarith [show (2 * ‖C‖ + |z.im|⁻¹ + 1 + |B| + 1) * ‖m‖ =
        2 * (‖m‖ * ‖C‖) + |z.im|⁻¹ * ‖m‖ + ‖m‖ + (|B| + 1) * ‖m‖ by ring]
  let ι := {d : ℝ // d ∈ openInterval d₀ b}
  have hι : Nonempty ι := let ⟨d, hd⟩ := nonempty_openInterval hd₀.2; ⟨⟨d, hd⟩⟩
  have hsub_d₀ : ∀ d : ι, d.1 ∈ openInterval c b := fun d ↦ ⟨hd₀_cb.1.trans d.2.1, d.2.2⟩
  have hdir : Directed (fun x₁ x₂ ↦ x₁ ⊇ x₂) (fun d : ι ↦ D d.1) := fun d₁ d₂ ↦ by
    have hmax : max d₁.1 d₂.1 ∈ openInterval d₀ b := by
      rcases max_cases d₁.1 d₂.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exacts [d₁.2, d₂.2]
    exact ⟨⟨max d₁.1 d₂.1, hmax⟩, hD_anti (hsub_d₀ d₁) (hsub_d₀ ⟨_, hmax⟩) (le_max_left _ _),
      hD_anti (hsub_d₀ d₂) (hsub_d₀ ⟨_, hmax⟩) (le_max_right _ _)⟩
  obtain ⟨m_inf, hm_inf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun d : ι ↦ D d.1) hdir (fun d ↦ hD_ne (hsub_d₀ d))
    (fun d ↦ hD_compact.of_isClosed_subset (hD_closed (hsub_d₀ d))
      (hD_anti hd₀_cb (hsub_d₀ d) (EReal.coe_lt_coe_iff.mp d.2.1).le))
    (fun d ↦ hD_closed (hsub_d₀ d))
  let u₀ : ℝ → ℂ := fun x ↦ θ x + m_inf * φ x
  let u₁ : ℝ → ℂ := fun x ↦ θ' x + m_inf * φ' x
  have hu : IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) :=
    (hθ.add h (hφ.smul m_inf)).congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact ⟨u₀, u₁, hu, ⟨c, hc, by simp [u₀, θ, φ, slHomSol_initial h z hc]⟩, c, hc,
    memLp_cb_of_int_bdd h hc hd₀_cb hu.1.1 (M := m_inf.im / z.im) fun d hd ↦
      mem_iInter.mp hm_inf ⟨d, hd⟩⟩

/-- Existence of at least one `L²`-near-`a` homogeneous solution whenever `z.im ≠ 0`. -/
theorem exists_memL2NearLeft_of_im_ne_zero (h : Hypothesis2_1 a b p q r) {z : ℂ}
    (hz : z.im ≠ 0) : ∃ u₀ u₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧
        (∃ x ∈ openInterval a b, u₀ x ≠ 0) ∧ MemL2NearLeft a b r u₀ := by
  obtain ⟨v₀, v₁, hv, ⟨x, hx, hxv⟩, c, hc, hm⟩ := exists_memL2NearRight_of_im_ne_zero h.reflect hz
  have href := isSLQuasiSol_reflect h.reflect hv; simp only [neg_neg] at href
  have hmp := measurePreserving_neg_slMeasure_symm a ((-c : ℝ) : EReal) r
  rw [EReal.coe_neg, neg_neg] at hmp
  exact ⟨fun t ↦ v₀ (-t), fun t ↦ -v₁ (-t), href,
    ⟨-x, mem_openInterval_reflect_iff.mp hx, by simpa only [neg_neg] using hxv⟩,
    ⟨-c, mem_openInterval_reflect_iff.mp hc,
      (hm.comp_measurePreserving hmp).ae_eq (Eventually.of_forall fun _ ↦ rfl)⟩⟩

/-- In the limit-point case at `b` with `z.im ≠ 0`, any two `L²`-near-`b` homogeneous solutions
are linearly dependent. -/
theorem eqOn_smul_of_isLimitPointAtRight (h : Hypothesis2_1 a b p q r)
    (hLP : IsLimitPointAtRight a b p q r) {z : ℂ} (_hz : z.im ≠ 0)
    {u₀ u₁ v₀ v₁ : ℝ → ℂ} (hu : IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t))
    (hv : IsSLQuasiSol a b p q r v₀ v₁ (fun t ↦ z * v₀ t))
    (huR : MemL2NearRight a b r u₀) (hvR : MemL2NearRight a b r v₀)
    (hu_ne : ∃ x ∈ openInterval a b, u₀ x ≠ 0) :
    ∃ k : ℂ, EqOn v₀ (fun x ↦ k * u₀ x) (openInterval a b) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  by_cases hW : slWronskian u₀ u₁ v₀ v₁ c = 0
  · obtain ⟨x₀, hx₀, hux₀⟩ := hu_ne
    have hWx₀ := (slWronskian_eq_const_of_hom h hu hv hc hx₀).trans hW
    have hv1 : (v₀ x₀ / u₀ x₀) * u₁ x₀ = v₁ x₀ := by
      simp only [slWronskian_apply] at hWx₀
      rw [div_mul_eq_mul_div, eq_comm, eq_div_iff hux₀]; linear_combination hWx₀
    have hus := (hu.smul (v₀ x₀ / u₀ x₀)).congr_rhs h (Eventually.of_forall fun t ↦
      show (v₀ x₀ / u₀ x₀) * (z * u₀ t) = z * ((v₀ x₀ / u₀ x₀) * u₀ t) by ring)
    exact ⟨v₀ x₀ / u₀ x₀, (eqOn_slHomSol_of_isSLQuasiSol h z hx₀ hv rfl rfl).1.trans
      ((eqOn_slHomSol_of_isSLQuasiSol h z hx₀ hus (div_mul_cancel₀ _ hux₀) hv1).1.symm)⟩
  · exfalso; apply hLP; rw [isLimitCircleAtRight_iff_exists_z h]; refine ⟨z, fun w₀ w₁ hw ↦ ?_⟩
    let W := slWronskian u₀ u₁ v₀ v₁ c
    let α := slWronskian w₀ w₁ v₀ v₁ c / W; let β := slWronskian u₀ u₁ w₀ w₁ c / W
    have hsum : EqOn w₀ (fun t ↦ α * u₀ t + β * v₀ t) (openInterval a b) := by
      have hsol := ((hu.smul α).add h (hv.smul β)).congr_rhs h
        (Eventually.of_forall fun t ↦ show α * (z * u₀ t) + β * (z * v₀ t) =
          z * (α * u₀ t + β * v₀ t) by ring)
      refine (eqOn_slHomSol_of_isSLQuasiSol h z hc hw rfl rfl).1.trans
        ((eqOn_slHomSol_of_isSLQuasiSol h z hc hsol ?_ ?_).1.symm)
      · have hp := slWronskian_plucker (fun _ ↦ 1) (fun _ ↦ 0) u₀ u₁ v₀ v₁ w₀ w₁ c
        simp only [slWronskian_apply, one_mul, zero_mul, sub_zero] at hp
        exact mul_left_cancel₀ hW <| by
          dsimp only [W, α, β]; field_simp [hW]; simp only [slWronskian_apply] at hp ⊢
          linear_combination -hp
      · have hp := slWronskian_plucker (fun _ ↦ 0) (fun _ ↦ 1) u₀ u₁ v₀ v₁ w₀ w₁ c
        simp only [slWronskian_apply, one_mul, zero_mul, zero_sub] at hp
        exact mul_left_cancel₀ hW <| by
          dsimp only [W, α, β]; field_simp [hW]; simp only [slWronskian_apply] at hp ⊢
          linear_combination hp
    exact (memL2NearRight_congr_openInterval h hsum).mpr
      ((memL2NearRight_iff_memLp h ((continuousOn_const.mul hu.1.1).add
        (continuousOn_const.mul hv.1.1)) hc).mpr
        ((((memL2NearRight_iff_memLp h hu.1.1 hc).mp huR).const_smul α).add
          (((memL2NearRight_iff_memLp h hv.1.1 hc).mp hvR).const_smul β)))

/-- In the limit-point case at `a` with `z.im ≠ 0`, any two `L²`-near-`a` homogeneous solutions
are linearly dependent. -/
theorem eqOn_smul_of_isLimitPointAtLeft (h : Hypothesis2_1 a b p q r)
    (hLP : IsLimitPointAtLeft a b p q r) {z : ℂ} (hz : z.im ≠ 0)
    {u₀ u₁ v₀ v₁ : ℝ → ℂ} (hu : IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t))
    (hv : IsSLQuasiSol a b p q r v₀ v₁ (fun t ↦ z * v₀ t))
    (huL : MemL2NearLeft a b r u₀) (hvL : MemL2NearLeft a b r v₀)
    (hu_ne : ∃ x ∈ openInterval a b, u₀ x ≠ 0) :
    ∃ k : ℂ, EqOn v₀ (fun x ↦ k * u₀ x) (openInterval a b) := by
  obtain ⟨x, hx, hxu⟩ := hu_ne
  obtain ⟨k, hk⟩ := eqOn_smul_of_isLimitPointAtRight h.reflect
    ((isLimitPointAtLeft_iff_reflect h).mp hLP) hz (isSLQuasiSol_reflect h hu)
    (isSLQuasiSol_reflect h hv) (memL2NearLeft_reflect_iff.mp huL)
    (memL2NearLeft_reflect_iff.mp hvL) ⟨-x, neg_mem_openInterval_reflect.mpr hx, by simpa using hxu⟩
  exact ⟨k, fun t ht ↦ by simpa using hk (neg_mem_openInterval_reflect.mpr ht)⟩

/-- **Weyl's Alternative at the right endpoint `b`.** -/
theorem weyl_alternative_right (h : Hypothesis2_1 a b p q r) :
    IsLimitCircleAtRight a b p q r ∨
      ((∀ z : ℂ, ∃ u₀ u₁ : ℝ → ℂ,
          IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧ ¬ MemL2NearRight a b r u₀) ∧
       ∀ z : ℂ, z.im ≠ 0 → ∃ u₀ u₁ : ℝ → ℂ,
          IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧
            (∃ x ∈ openInterval a b, u₀ x ≠ 0) ∧ MemL2NearRight a b r u₀ ∧
            ∀ v₀ v₁ : ℝ → ℂ, IsSLQuasiSol a b p q r v₀ v₁ (fun t ↦ z * v₀ t) →
              MemL2NearRight a b r v₀ →
              ∃ k : ℂ, EqOn v₀ (fun x ↦ k * u₀ x) (openInterval a b)) := by
  by_cases hLC : IsLimitCircleAtRight a b p q r
  · exact Or.inl hLC
  · refine Or.inr ⟨(isLimitPointAtRight_iff_forall_exists_not_memL2NearRight h).mp hLC,
      fun z hz ↦ ?_⟩
    obtain ⟨u₀, u₁, hu, hu_ne, huR⟩ := exists_memL2NearRight_of_im_ne_zero h hz
    exact ⟨u₀, u₁, hu, hu_ne, huR, fun v₀ v₁ hv hvR ↦
      eqOn_smul_of_isLimitPointAtRight h hLC hz hu hv huR hvR hu_ne⟩

/-- **Weyl's Alternative at the left endpoint `a`.** -/
theorem weyl_alternative_left (h : Hypothesis2_1 a b p q r) :
    IsLimitCircleAtLeft a b p q r ∨
      ((∀ z : ℂ, ∃ u₀ u₁ : ℝ → ℂ,
          IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧ ¬ MemL2NearLeft a b r u₀) ∧
       ∀ z : ℂ, z.im ≠ 0 → ∃ u₀ u₁ : ℝ → ℂ,
          IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t) ∧
            (∃ x ∈ openInterval a b, u₀ x ≠ 0) ∧ MemL2NearLeft a b r u₀ ∧
            ∀ v₀ v₁ : ℝ → ℂ, IsSLQuasiSol a b p q r v₀ v₁ (fun t ↦ z * v₀ t) →
              MemL2NearLeft a b r v₀ →
              ∃ k : ℂ, EqOn v₀ (fun x ↦ k * u₀ x) (openInterval a b)) := by
  by_cases hLC : IsLimitCircleAtLeft a b p q r
  · exact Or.inl hLC
  · refine Or.inr ⟨(isLimitPointAtLeft_iff_forall_exists_not_memL2NearLeft h).mp hLC,
      fun z hz ↦ ?_⟩
    obtain ⟨u₀, u₁, hu, hu_ne, huL⟩ := exists_memL2NearLeft_of_im_ne_zero h hz
    exact ⟨u₀, u₁, hu, hu_ne, huL, fun v₀ v₁ hv hvL ↦
      eqOn_smul_of_isLimitPointAtLeft h hLC hz hu hv huL hvL hu_ne⟩

end WeylAlternativeTheorem


end Papers.arxiv_2110_15913

end
