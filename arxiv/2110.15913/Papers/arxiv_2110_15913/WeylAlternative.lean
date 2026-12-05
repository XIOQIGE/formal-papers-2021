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

public import Papers.arxiv_2110_15913.SturmLiouvilleAdjoint

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Endpoint Weighted $L^2$ Spaces and Naimark Patching on $\mathrm{dom}(T_{\max})$

This module establishes endpoint square-integrability (`MemL2NearLeft`, `MemL2NearRight`),
cutoff-point independence, endpoint reflection equivariance, and the Naimark patching and cutoff
lemmas on `dom(T_max)` under standard Lean axioms, providing the analytic foundation for Weyl's
alternative and deficiency-index theory.

## Main declarations

* `Papers.«arxiv-2110.15913».MemL2NearRight`, `Papers.«arxiv-2110.15913».MemL2NearLeft`,
  `Papers.«arxiv-2110.15913».memL2NearRight_iff_forall`,
  `Papers.«arxiv-2110.15913».memL2NearLeft_iff_forall`,
  `Papers.«arxiv-2110.15913».memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight`,
  `Papers.«arxiv-2110.15913».memL2NearRight_reflect_iff`,
  `Papers.«arxiv-2110.15913».memL2NearLeft_reflect_iff`:
  endpoint weighted `L²` predicates, cutoff-point independence, and reflection.
* `Papers.«arxiv-2110.15913».exists_slMaxOp_patch`,
  `Papers.«arxiv-2110.15913».exists_slMaxOp_cutoff_right`,
  `Papers.«arxiv-2110.15913».exists_slMaxOp_cutoff_left`: Naimark patching and endpoint cutoffs on
  `dom(T_max)`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 531–566):
  endpoint `L²((a, b); r dx)` neighborhoods and Naimark patching on `dom(T_max)`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Endpoint `L²` Predicates, Cutoff Independence, and Reflection -/

section EndpointL2

/-- Square-integrability with respect to `r(x) dx` near the right endpoint `b`: there exists an
interior cutoff `c ∈ openInterval a b` such that `u ∈ L²((c, b); r dx)`. -/
@[expose] def MemL2NearRight (a b : EReal) (r : ℝ → ℝ) (u : ℝ → ℂ) : Prop :=
  ∃ c ∈ openInterval a b, MemLp u 2 (slMeasure c b r)

/-- Definitional unfolding of `MemL2NearRight`. -/
theorem memL2NearRight_def (a b : EReal) (r : ℝ → ℝ) (u : ℝ → ℂ) :
    MemL2NearRight a b r u = (∃ c ∈ openInterval a b, MemLp u 2 (slMeasure c b r)) := rfl

@[simp, grind =]
theorem memL2NearRight_iff (a b : EReal) (r : ℝ → ℝ) (u : ℝ → ℂ) :
    MemL2NearRight a b r u ↔ ∃ c ∈ openInterval a b, MemLp u 2 (slMeasure c b r) := Iff.rfl

/-- Square-integrability with respect to `r(x) dx` near the left endpoint `a`: there exists an
interior cutoff `c ∈ openInterval a b` such that `u ∈ L²((a, c); r dx)`. -/
@[expose] def MemL2NearLeft (a b : EReal) (r : ℝ → ℝ) (u : ℝ → ℂ) : Prop :=
  ∃ c ∈ openInterval a b, MemLp u 2 (slMeasure a c r)

/-- Definitional unfolding of `MemL2NearLeft`. -/
theorem memL2NearLeft_def (a b : EReal) (r : ℝ → ℝ) (u : ℝ → ℂ) :
    MemL2NearLeft a b r u = (∃ c ∈ openInterval a b, MemLp u 2 (slMeasure a c r)) := rfl

@[simp, grind =]
theorem memL2NearLeft_iff (a b : EReal) (r : ℝ → ℝ) (u : ℝ → ℂ) :
    MemL2NearLeft a b r u ↔ ∃ c ∈ openInterval a b, MemLp u 2 (slMeasure a c r) := Iff.rfl

private lemma aestronglyMeasurable_slMeasure_iff {α β : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 α β p q r) {u : ℝ → ℂ} :
    AEStronglyMeasurable u (slMeasure α β r) ↔
      AEStronglyMeasurable u (volume.restrict (openInterval α β)) := by
  constructor <;> rintro ⟨g, hg, hae⟩ <;> refine ⟨g, hg, ?_⟩
  · rwa [← ae_slMeasure_eq h]
  · rwa [ae_slMeasure_eq h]

private lemma memLp_slMeasure_iff_integrableOn {α β : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 α β p q r) {u : ℝ → ℂ} :
    MemLp u 2 (slMeasure α β r) ↔
      AEStronglyMeasurable u (volume.restrict (openInterval α β)) ∧
        IntegrableOn (fun x ↦ r x * ‖u x‖ ^ 2) (openInterval α β) volume := by
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) (volume.restrict (openInterval α β)) :=
    h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume.restrict (openInterval α β), ENNReal.ofReal (r x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  constructor
  · intro hmem
    have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    rw [slMeasure_def, integrable_withDensity_iff_integrable_smul₀' hrm hlt] at hint
    exact ⟨(aestronglyMeasurable_slMeasure_iff h).mp hmem.aestronglyMeasurable,
      hint.congr (h.ae_r_pos.mono fun x hrx ↦ by simp [ENNReal.toReal_ofReal hrx.le])⟩
  · rintro ⟨hm_vol, hint_vol⟩
    have hm_sl := (aestronglyMeasurable_slMeasure_iff h).mpr hm_vol
    rw [memLp_two_iff_integrable_sq_norm hm_sl, slMeasure_def,
      integrable_withDensity_iff_integrable_smul₀' hrm hlt]
    exact hint_vol.congr (h.ae_r_pos.mono fun x hrx ↦ by simp [ENNReal.toReal_ofReal hrx.le])

private lemma integrableOn_r_mul_norm_sq_Icc {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    IntegrableOn (fun x ↦ r x * ‖u x‖ ^ 2) (Set.Icc c d) volume := by
  have hsub := Icc_subset_openInterval hc hd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.mono hsub)
  have hri := h.integrableOn_r_Icc hc hd
  refine (hri.norm.mul_const ((max M 0) ^ 2)).mono'
    (hri.aestronglyMeasurable.mul (((hu.mono hsub).norm.pow 2).aestronglyMeasurable
      measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_r_pos,
    ae_restrict_mem measurableSet_Icc] with x hrx hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrx.le, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hrx.le]
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith [norm_nonneg (u x), le_max_right M 0])
      ((hM x hx).trans (le_max_left M 0))) hrx.le

private lemma integrableOn_split_openInterval {α β : EReal} {c : ℝ} (hc : c ∈ openInterval α β)
    {F : ℝ → ℝ} :
    IntegrableOn F (openInterval α β) volume ↔
      IntegrableOn F (openInterval α c) volume ∧ IntegrableOn F (openInterval c β) volume := by
  have hpart : openInterval α β = openInterval α c ∪ (openInterval c β ∪ {c}) := by
    ext x; simp only [mem_openInterval_iff, mem_union, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact Or.inl ⟨h1, EReal.coe_lt_coe_iff.mpr hlt⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨EReal.coe_lt_coe_iff.mpr hgt, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl)
      exacts [⟨h1, h2.trans hc.2⟩, ⟨hc.1.trans h1, h2⟩, hc]
  exact ⟨fun hF ↦ ⟨hF.mono_set (fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hc.2⟩ :
        openInterval α c ⊆ openInterval α β),
      hF.mono_set (fun _ ⟨h1, h2⟩ ↦ ⟨hc.1.trans h1, h2⟩ : openInterval c β ⊆ openInterval α β)⟩,
    fun ⟨hL, hR⟩ ↦ hpart ▸ hL.union (hR.union (integrableOn_singleton (hx := by simp)))⟩

/-- Cutoff-point independence near `b`: for `u` continuous on `openInterval a b`,
`MemL2NearRight a b r u` holds iff `u ∈ L²((c, b); r dx)` for every `c ∈ openInterval a b`. -/
theorem memL2NearRight_iff_forall {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) :
    MemL2NearRight a b r u ↔ ∀ c ∈ openInterval a b, MemLp u 2 (slMeasure c b r) := by
  refine ⟨fun ⟨c₀, hc₀, hmem₀⟩ c hc ↦ ?_,
    fun hall ↦ let ⟨c, hc⟩ := nonempty_openInterval h.lt; ⟨c, hc, hall c hc⟩⟩
  have hint₀ := ((memLp_slMeasure_iff_integrableOn (h.mono hc₀.2 hc₀.1.le le_rfl)).mp hmem₀).2
  have hsub : openInterval (c : EReal) b ⊆ openInterval a b := fun _ ⟨h1, h2⟩ ↦ ⟨hc.1.trans h1, h2⟩
  rw [memLp_slMeasure_iff_integrableOn (h.mono hc.2 hc.1.le le_rfl)]
  refine ⟨(hu.mono hsub).aestronglyMeasurable (MeasurableSet.openInterval c b), ?_⟩
  rcases lt_trichotomy c c₀ with hlt | rfl | hgt
  · rw [integrableOn_split_openInterval ⟨EReal.coe_lt_coe_iff.mpr hlt, hc₀.2⟩,
      openInterval_coe_coe]
    exact ⟨(integrableOn_r_mul_norm_sq_Icc h hu hc hc₀).mono_set Ioo_subset_Icc_self, hint₀⟩
  · exact hint₀
  · exact hint₀.mono_set (fun _ ⟨h1, h2⟩ ↦ ⟨(EReal.coe_lt_coe_iff.mpr hgt).trans h1, h2⟩ :
      openInterval (c : EReal) b ⊆ openInterval (c₀ : EReal) b)

/-- For continuous `u` on `openInterval a b` and any `c ∈ openInterval a b`,
`MemL2NearRight a b r u` is equivalent to `MemLp u 2 (slMeasure c b r)`. -/
theorem memL2NearRight_iff_memLp {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) {c : ℝ} (hc : c ∈ openInterval a b) :
    MemL2NearRight a b r u ↔ MemLp u 2 (slMeasure c b r) :=
  ⟨fun hR ↦ (memL2NearRight_iff_forall h hu).mp hR c hc, fun hm ↦ ⟨c, hc, hm⟩⟩

/-- Cutoff-point independence near `a`: for `u` continuous on `openInterval a b`,
`MemL2NearLeft a b r u` holds iff `u ∈ L²((a, c); r dx)` for every `c ∈ openInterval a b`. -/
theorem memL2NearLeft_iff_forall {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) :
    MemL2NearLeft a b r u ↔ ∀ c ∈ openInterval a b, MemLp u 2 (slMeasure a c r) := by
  refine ⟨fun ⟨c₀, hc₀, hmem₀⟩ c hc ↦ ?_,
    fun hall ↦ let ⟨c, hc⟩ := nonempty_openInterval h.lt; ⟨c, hc, hall c hc⟩⟩
  have hint₀ := ((memLp_slMeasure_iff_integrableOn (h.mono hc₀.1 le_rfl hc₀.2.le)).mp hmem₀).2
  have hsub : openInterval a (c : EReal) ⊆ openInterval a b := fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hc.2⟩
  rw [memLp_slMeasure_iff_integrableOn (h.mono hc.1 le_rfl hc.2.le)]
  refine ⟨(hu.mono hsub).aestronglyMeasurable (MeasurableSet.openInterval a c), ?_⟩
  rcases lt_trichotomy c₀ c with hlt | rfl | hgt
  · rw [integrableOn_split_openInterval ⟨hc₀.1, EReal.coe_lt_coe_iff.mpr hlt⟩,
      openInterval_coe_coe]
    exact ⟨hint₀, (integrableOn_r_mul_norm_sq_Icc h hu hc₀ hc).mono_set Ioo_subset_Icc_self⟩
  · exact hint₀
  · exact hint₀.mono_set (fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (EReal.coe_lt_coe_iff.mpr hgt)⟩ :
      openInterval a (c : EReal) ⊆ openInterval a (c₀ : EReal))

/-- For continuous `u` on `openInterval a b` and any `c ∈ openInterval a b`,
`MemL2NearLeft a b r u` is equivalent to `MemLp u 2 (slMeasure a c r)`. -/
theorem memL2NearLeft_iff_memLp {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) {c : ℝ} (hc : c ∈ openInterval a b) :
    MemL2NearLeft a b r u ↔ MemLp u 2 (slMeasure a c r) :=
  ⟨fun hL ↦ (memL2NearLeft_iff_forall h hu).mp hL c hc, fun hm ↦ ⟨c, hc, hm⟩⟩

/-- Global `L²((a, b); r dx)` membership splits into `MemL2NearLeft` and `MemL2NearRight` for
any function continuous on `openInterval a b`. -/
theorem memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {u : ℝ → ℂ} (hu : ContinuousOn u (openInterval a b)) :
    MemLp u 2 (slMeasure a b r) ↔ MemL2NearLeft a b r u ∧ MemL2NearRight a b r u := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have hsub_ac : openInterval a (c : EReal) ⊆ openInterval a b :=
    fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hc.2⟩
  have hsub_cb : openInterval (c : EReal) b ⊆ openInterval a b :=
    fun _ ⟨h1, h2⟩ ↦ ⟨hc.1.trans h1, h2⟩
  rw [memL2NearLeft_iff_memLp h hu hc, memL2NearRight_iff_memLp h hu hc,
    memLp_slMeasure_iff_integrableOn h,
    memLp_slMeasure_iff_integrableOn (h.mono hc.1 le_rfl hc.2.le),
    memLp_slMeasure_iff_integrableOn (h.mono hc.2 hc.1.le le_rfl),
    integrableOn_split_openInterval hc]
  have hm_ab : AEStronglyMeasurable u (volume.restrict (openInterval a b)) :=
    hu.aestronglyMeasurable (MeasurableSet.openInterval a b)
  have hm_ac : AEStronglyMeasurable u (volume.restrict (openInterval a c)) :=
    (hu.mono hsub_ac).aestronglyMeasurable (MeasurableSet.openInterval a c)
  have hm_cb : AEStronglyMeasurable u (volume.restrict (openInterval c b)) :=
    (hu.mono hsub_cb).aestronglyMeasurable (MeasurableSet.openInterval c b)
  exact ⟨fun ⟨_, hL, hR⟩ ↦ ⟨⟨hm_ac, hL⟩, ⟨hm_cb, hR⟩⟩,
    fun ⟨⟨_, hL⟩, ⟨_, hR⟩⟩ ↦ ⟨hm_ab, hL, hR⟩⟩

private lemma memL2NearRight_congr {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {u v : ℝ → ℂ} (huv : EqOn u v (openInterval a b)) :
    MemL2NearRight a b r u ↔ MemL2NearRight a b r v := by
  suffices ∀ {u₁ u₂ : ℝ → ℂ}, EqOn u₁ u₂ (openInterval a b) →
      MemL2NearRight a b r u₁ → MemL2NearRight a b r u₂ from ⟨this huv, this huv.symm⟩
  intro u₁ u₂ heq ⟨c, hc, hm⟩
  refine ⟨c, hc, hm.ae_eq ?_⟩
  rw [ae_slMeasure_eq (h.mono hc.2 hc.1.le le_rfl)]
  filter_upwards [ae_restrict_mem (MeasurableSet.openInterval c b)] with x hx
  exact heq ⟨hc.1.trans hx.1, hx.2⟩

private lemma neg_mem_openInterval_reflect {a b : EReal} {c : ℝ} :
    (-c : ℝ) ∈ openInterval (-b) (-a) ↔ c ∈ openInterval a b := by
  simp only [mem_openInterval_iff, EReal.coe_neg, EReal.neg_lt_neg_iff, and_comm]

private lemma mem_openInterval_reflect_iff {a b : EReal} {c : ℝ} :
    c ∈ openInterval (-b) (-a) ↔ -c ∈ openInterval a b := by
  simpa only [neg_neg] using @neg_mem_openInterval_reflect a b (-c)

private lemma memL2NearLeft_iff_memL2NearRight_reflect {a b : EReal} {r : ℝ → ℝ} {u : ℝ → ℂ} :
    MemL2NearLeft a b r u ↔
      MemL2NearRight (-b) (-a) (fun x ↦ r (-x)) (fun x ↦ u (-x)) := by
  constructor
  · rintro ⟨c, hc, hm⟩
    refine ⟨-c, neg_mem_openInterval_reflect.mpr hc, ?_⟩
    rw [EReal.coe_neg]
    exact hm.comp_measurePreserving (measurePreserving_neg_slMeasure a (c : EReal) r)
  · rintro ⟨c, hc, hm⟩
    refine ⟨-c, mem_openInterval_reflect_iff.mp hc, ?_⟩
    have hmp := measurePreserving_neg_slMeasure_symm a ((-c : ℝ) : EReal) r
    rw [EReal.coe_neg, neg_neg] at hmp
    exact (hm.comp_measurePreserving hmp).ae_eq (Eventually.of_forall fun x ↦ by simp)

private lemma isSLQuasiSol_reflect {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {g₀ g₁ f : ℝ → ℂ} (hg : IsSLQuasiSol a b p q r g₀ g₁ f) :
    IsSLQuasiSol (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x))
      (fun x ↦ g₀ (-x)) (fun x ↦ -g₁ (-x)) (fun x ↦ f (-x)) := by
  have href := h.reflect
  have hmap : MapsTo Neg.neg (openInterval (-b) (-a)) (openInterval a b) :=
    fun _ hx ↦ mem_openInterval_reflect_iff.mp hx
  have hg0_cont : ContinuousOn (fun x ↦ g₀ (-x)) (openInterval (-b) (-a)) :=
    hg.1.1.comp continuous_neg.continuousOn hmap
  have hg1_cont : ContinuousOn (fun x ↦ -g₁ (-x)) (openInterval (-b) (-a)) :=
    (hg.1.2.1.comp continuous_neg.continuousOn hmap).neg
  have hloc : LocallyIntegrableOn (fun t ↦ (r (-t) : ℂ) * f (-t))
      (openInterval (-b) (-a)) volume := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval (-b) (-a)) x hx
    have hc : x - ε / 2 ∈ openInterval (-b) (-a) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have hd : x + ε / 2 ∈ openInterval (-b) (-a) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have hint_ab := hg.2.1.integrableOn_compact_subset
      (Icc_subset_openInterval (hmap hd) (hmap hc)) isCompact_Icc
    have hpre : Neg.neg ⁻¹' Set.Icc (-(x + ε / 2)) (-(x - ε / 2)) =
        Set.Icc (x - ε / 2) (x + ε / 2) := by
      ext y; simp only [mem_preimage, mem_Icc]
      exact ⟨fun hy ↦ ⟨by linarith, by linarith⟩, fun hy ↦ ⟨by linarith, by linarith⟩⟩
    have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hint_neg := (hmp_neg.integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_ab
    rw [hpre] at hint_neg
    exact ⟨Set.Icc (x - ε / 2) (x + ε / 2),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), hint_neg⟩
  have heq1 : ∀ c d, c ∈ openInterval (-b) (-a) → d ∈ openInterval (-b) (-a) → c ≤ d →
      g₀ (-d) - g₀ (-c) = ∫ t in c..d, ((p (-t))⁻¹ : ℂ) * -g₁ (-t) := by
    intro c d hc hd hcd
    have h1 := (hg.1.2.2 (-d) (-c) (hmap hd) (hmap hc) (neg_le_neg hcd)).2
    have hcomp := intervalIntegral.integral_comp_neg (a := c) (b := d)
      (fun t ↦ ((p t)⁻¹ : ℂ) * g₁ t)
    have hneg : (∫ t in c..d, ((p (-t))⁻¹ : ℂ) * -g₁ (-t)) =
        -∫ t in c..d, ((p (-t))⁻¹ : ℂ) * g₁ (-t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hneg, hcomp, ← h1]; ring
  have heq2 : ∀ c d, c ∈ openInterval (-b) (-a) → d ∈ openInterval (-b) (-a) → c ≤ d →
      -g₁ (-d) - -g₁ (-c) =
        ∫ t in c..d, ((q (-t) : ℂ) * g₀ (-t) - (r (-t) : ℂ) * f (-t)) := by
    intro c d hc hd hcd
    have h2 := (hg.2.2 (-d) (-c) (hmap hd) (hmap hc) (neg_le_neg hcd)).2
    have hcomp := intervalIntegral.integral_comp_neg (a := c) (b := d)
      (fun t ↦ (q t : ℂ) * g₀ t - (r t : ℂ) * f t)
    rw [hcomp, ← h2]; ring
  refine ⟨⟨hg0_cont, hg1_cont, fun c d hc hd hcd ↦ ?_⟩, hloc, fun c d hc hd hcd ↦ ?_⟩
  · have hi := integrableOn_inv_p_mul_cont href hg1_cont hc hd
    exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun x ↦ g₀ (-x)) hcd hi).mpr fun t ht ↦ by
        rw [← heq1 c t hc (Icc_subset_openInterval hc hd ht) ht.1]; abel).1,
      heq1 c d hc hd hcd⟩
  · have hi : IntegrableOn (fun t ↦ (q (-t) : ℂ) * g₀ (-t) - (r (-t) : ℂ) * f (-t))
        (Set.Icc c d) volume :=
      (integrableOn_q_mul_cont href hg0_cont hc hd).sub
        (hloc.integrableOn_compact_subset (Icc_subset_openInterval hc hd) isCompact_Icc)
    exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun x ↦ -g₁ (-x)) hcd hi).mpr fun t ht ↦ by
        rw [← heq2 c t hc (Icc_subset_openInterval hc hd ht) ht.1]; abel).1,
      heq2 c d hc hd hcd⟩

end EndpointL2

/-! ### 2. Naimark Patching Lemma on `dom(T_max)` -/

section NaimarkPatching

private lemma exists_bridge_weight_on_Icc {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c < d) (γ₀ γ₁ : ℂ) :
    let φ₁ := slHomSol h 0 d 1 0
    let φ₂ := slHomSol h 0 d 0 1
    ∃ w : ℝ → ℂ, ContinuousOn w (openInterval a b) ∧
      (∫ t in c..d, (r t : ℂ) * φ₂ t * w t) = γ₀ ∧
      (-∫ t in c..d, (r t : ℂ) * φ₁ t * w t) = γ₁ := by
  intro φ₁ φ₂
  have hφ₁ := isSLQuasiSol_slHomSol h 0 hd 1 0
  have hφ₂ := isSLQuasiSol_slHomSol h 0 hd 0 1
  have hsub_cc : Set.Icc c d ⊆ openInterval a b := Icc_subset_openInterval hc hd
  let wk : ℂ × ℂ → ℝ → ℂ := fun k t ↦ k.1 * conj (φ₂ t) + k.2 * conj (φ₁ t)
  have hwk_cont : ∀ k, ContinuousOn (wk k) (openInterval a b) := fun k ↦
    (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hφ₂.1.1)).add
      (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hφ₁.1.1))
  have hwk_int : ∀ u, ContinuousOn u (openInterval a b) → ∀ k,
      IntervalIntegrable (fun t ↦ (r t : ℂ) * u t * wk k t) volume c d := by
    intro u hu k
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le]
    have hpc := (hu.mono hsub_cc).mul ((hwk_cont k).mono hsub_cc)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
    have hri := h.integrableOn_r_Icc hc hd
    refine (hri.norm.mul_const (max M 0)).mono'
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable hri.aestronglyMeasurable).mul
        (hpc.aestronglyMeasurable measurableSet_Icc)).congr
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (abs_nonneg _)
  have hI_add : ∀ {u}, ContinuousOn u (openInterval a b) → ∀ k₁ k₂,
      (∫ t in c..d, (r t : ℂ) * u t * wk (k₁ + k₂) t) =
        (∫ t in c..d, (r t : ℂ) * u t * wk k₁ t) + ∫ t in c..d, (r t : ℂ) * u t * wk k₂ t :=
    fun hu k₁ k₂ ↦ (intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [wk, Prod.fst_add, Prod.snd_add]; ring).trans
      (intervalIntegral.integral_add (hwk_int _ hu k₁) (hwk_int _ hu k₂))
  have hI_smul : ∀ (α : ℂ) (u : ℝ → ℂ) (k : ℂ × ℂ),
      (∫ t in c..d, (r t : ℂ) * u t * wk (α • k) t) =
        α * ∫ t in c..d, (r t : ℂ) * u t * wk k t :=
    fun α u k ↦ (intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [wk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring).trans
      (intervalIntegral.integral_const_mul α _)
  let L : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun k ↦
        (∫ t in c..d, (r t : ℂ) * φ₂ t * wk k t, -∫ t in c..d, (r t : ℂ) * φ₁ t * wk k t)
      map_add' := fun k₁ k₂ ↦ Prod.ext (hI_add hφ₂.1.1 k₁ k₂)
        (by dsimp only [Prod.snd_add, φ₁]; rw [hI_add hφ₁.1.1 k₁ k₂]; ring)
      map_smul' := fun α k ↦ Prod.ext (hI_smul α φ₂ k)
        (by dsimp only [RingHom.id_apply]; rw [hI_smul α φ₁ k]; simp [smul_eq_mul]) }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro k hk
    have hk1 : (∫ t in c..d, (r t : ℂ) * φ₂ t * wk k t) = 0 := congrArg Prod.fst hk
    have hk2 : (∫ t in c..d, (r t : ℂ) * φ₁ t * wk k t) = 0 :=
      neg_eq_zero.mp (congrArg Prod.snd hk)
    have hmem_ind := memLp_indicator_Icc_of_continuousOn h hc hd ((hwk_cont k).mono hsub_cc)
    let W_lp : SLHilbert a b r := hmem_ind.toLp ((Set.Icc c d).indicator (wk k))
    have hinner0 : ⟪W_lp, W_lp⟫_ℂ = 0 := by
      rw [inner_slHilbert_eq_integral_Icc h hc hd hcd.le W_lp hmem_ind]
      have hae_u : ∀ᵐ t ∂volume, t ∈ Set.uIoc c d →
          (r t : ℂ) * conj ((W_lp : ℝ → ℂ) t) * wk k t =
            conj k.1 * ((r t : ℂ) * φ₂ t * wk k t) +
              conj k.2 * ((r t : ℂ) * φ₁ t * wk k t) := by
        have hsub_u : Set.uIoc c d ⊆ openInterval a b :=
          uIoc_subset_uIcc.trans (uIcc_of_le hcd.le ▸ hsub_cc)
        have h1 := ae_restrict_of_ae_restrict_of_subset hsub_u
          ((ae_slMeasure_eq h) ▸ hmem_ind.coeFn_toLp)
        rw [ae_restrict_iff' measurableSet_uIoc] at h1
        filter_upwards [h1] with t ht htu
        have htm : t ∈ Set.Icc c d := Ioc_subset_Icc_self (uIoc_of_le hcd.le ▸ htu)
        have hval := ht htu
        simp only [htm, Set.indicator_of_mem] at hval
        rw [hval]; dsimp only [wk]; simp only [map_add, map_mul, Complex.conj_conj]; ring
      rw [intervalIntegral.integral_congr_ae hae_u,
        intervalIntegral.integral_add ((hwk_int φ₂ hφ₂.1.1 k).const_mul _)
          ((hwk_int φ₁ hφ₁.1.1 k).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hk1, hk2, mul_zero, mul_zero, add_zero]
    have hW_zero : W_lp = 0 := inner_self_eq_zero.mp hinner0
    let u₀ := slHomSol h 0 d (conj k.2) (conj k.1)
    let u₁ := slHomQuasiDeriv h 0 d (conj k.2) (conj k.1)
    have h_cd := h.mono (EReal.coe_lt_coe_iff.mpr hcd) hc.1.le hd.2.le
    have hae_u : u₀ =ᵐ[slMeasure c d r] fun _ ↦ (0 : ℂ) := by
      rw [ae_slMeasure_eq h_cd]
      have hsub_oo : openInterval (c : EReal) (d : EReal) ⊆ openInterval a b :=
        fun _ ⟨h1, h2⟩ ↦ ⟨hc.1.trans h1, h2.trans hd.2⟩
      have hae_ab : (Set.Icc c d).indicator (wk k) =ᵐ[volume.restrict (openInterval a b)]
          fun _ ↦ (0 : ℂ) := by
        rw [← ae_slMeasure_eq h]
        have h0 : (W_lp : ℝ → ℂ) =ᵐ[slMeasure a b r] fun _ ↦ (0 : ℂ) := by
          rw [hW_zero]; exact Lp.coeFn_zero ℂ 2 (slMeasure a b r)
        exact hmem_ind.coeFn_toLp.symm.trans h0
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oo hae_ab,
        ae_restrict_mem (MeasurableSet.openInterval (c : EReal) (d : EReal))] with t ht ht_oo
      have ht_ab := hsub_oo ht_oo
      rw [openInterval_coe_coe] at ht_oo
      have htm : t ∈ Set.Icc c d := Ioo_subset_Icc_self ht_oo
      simp only [htm, Set.indicator_of_mem] at ht
      have hlin := (slHomSol_linear h 0 (conj k.2) (conj k.1) hd 1 0 0 1).1 ht_ab
      simp only [mul_one, mul_zero, add_zero, zero_add] at hlin
      dsimp only [u₀]
      rw [← hlin]
      have hconj := congrArg conj ht
      dsimp only [wk, φ₁, φ₂] at hconj
      simp only [map_add, map_mul, Complex.conj_conj, _root_.map_zero] at hconj
      linear_combination hconj
    have hu_pair := (isSLQuasiSol_slHomSol h 0 hd (conj k.2) (conj k.1)).1
    obtain ⟨h0_oo, h1_oo⟩ := (hu_pair.mono hc.1.le hd.2.le).eqOn_of_ae_eq h_cd
      (IsQuasiDiffPair.zero c d p) hae_u
    rw [openInterval_coe_coe] at h0_oo h1_oo
    have h0_cc := h0_oo.of_subset_closure (hu_pair.1.mono hsub_cc) continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hcd.ne ▸ Subset.rfl)
    have h1_cc := h1_oo.of_subset_closure (hu_pair.2.1.mono hsub_cc) continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hcd.ne ▸ Subset.rfl)
    have hk2_0 : conj k.2 = 0 := by
      simpa only [u₀, slHomSol_initial h 0 hd] using h0_cc ⟨hcd.le, le_rfl⟩
    have hk1_0 : conj k.1 = 0 := by
      simpa only [u₁, slHomQuasiDeriv_initial h 0 hd] using h1_cc ⟨hcd.le, le_rfl⟩
    exact Prod.ext (by simpa using congrArg conj hk1_0) (by simpa using congrArg conj hk2_0)
  obtain ⟨k, hk⟩ := LinearMap.injective_iff_surjective.mp hL_inj (γ₀, γ₁)
  exact ⟨wk k, hwk_cont k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩

private lemma exists_bridge_inhom_on_Icc {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c < d) (α₀ α₁ β₀ β₁ : ℂ) :
    ∃ w : ℝ → ℂ, ContinuousOn w (openInterval a b) ∧
      let wext : ℝ → ℂ := fun t ↦ if t ∈ Set.Icc c d then w t else 0
      LocallyIntegrableOn (fun t ↦ (r t : ℂ) * wext t) (openInterval a b) volume ∧
      slInhomSol h wext c α₀ α₁ c = α₀ ∧
      slInhomQuasiDeriv h wext c α₀ α₁ c = α₁ ∧
      slInhomSol h wext c α₀ α₁ d = β₀ ∧
      slInhomQuasiDeriv h wext c α₀ α₁ d = β₁ := by
  let m_hom0 := slHomSol h 0 c α₀ α₁
  let m_hom1 := slHomQuasiDeriv h 0 c α₀ α₁
  obtain ⟨w, hw_cont, hint1, hint2⟩ :=
    exists_bridge_weight_on_Icc h hc hd hcd (β₀ - m_hom0 d) (β₁ - m_hom1 d)
  let wext : ℝ → ℂ := fun t ↦ if t ∈ Set.Icc c d then w t else 0
  have hw_int_cc : IntegrableOn (fun t ↦ (r t : ℂ) * w t) (Set.Icc c d) volume := by
    have hsub := Icc_subset_openInterval hc hd
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_cont.mono hsub)
    have hri := h.integrableOn_r_Icc hc hd
    refine (hri.norm.mul_const (max M 0)).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hri.aestronglyMeasurable).mul
        ((hw_cont.mono hsub).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (abs_nonneg _)
  have hwext_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * wext t)
      (openInterval a b) volume := fun _ _ ↦ by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    have heq : (fun t ↦ (r t : ℂ) * wext t) =
        (Set.Icc c d).indicator (fun t ↦ (r t : ℂ) * w t) := by
      ext t; dsimp only [wext]; split_ifs with ht <;> simp [ht]
    rw [IntegrableOn, Measure.restrict_univ, heq]
    exact hw_int_cc.integrable_indicator measurableSet_Icc
  have hzero_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (0 : ℂ))
      (openInterval a b) volume := by
    simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ)
  have hhom_eq := eqOn_slHomSol_of_isSLQuasiSol h 0 hc
    ((isSLQuasiSol_slInhomSol h hzero_loc hc α₀ α₁).congr_rhs h
      (Eventually.of_forall fun _ ↦ (zero_mul _).symm))
    (slInhomSol_initial h hzero_loc hc α₀ α₁)
    (slInhomQuasiDeriv_initial h hzero_loc hc α₀ α₁)
  have hlin := slInhomSol_linear h 1 1 hzero_loc hwext_loc hc α₀ α₁ 0 0
  have hvop := variation_of_parameters h (isSLQuasiSol_slHomSol h 0 hd 1 0)
    (isSLQuasiSol_slHomSol h 0 hd 0 1) (fun t ht ↦ wronskian_slHomSol_basis h 0 hd ht) hwext_loc
    ((isSLQuasiSol_slInhomSol h hwext_loc hc 0 0).congr_rhs h
      (Eventually.of_forall fun _ ↦ by simp)) hc hd
  refine ⟨w, hw_cont, hwext_loc, slInhomSol_initial h hwext_loc hc α₀ α₁,
    slInhomQuasiDeriv_initial h hwext_loc hc α₀ α₁, ?_, ?_⟩
  · have hl := hlin.1 hd
    simp only [one_mul, add_zero, zero_add] at hl
    have hi : (∫ t in c..d, (r t : ℂ) *
        (slHomSol h 0 d 1 0 d * slHomSol h 0 d 0 1 t -
          slHomSol h 0 d 0 1 d * slHomSol h 0 d 1 0 t) * wext t) = β₀ - m_hom0 d := by
      rw [slHomSol_initial h 0 hd 1 0, slHomSol_initial h 0 hd 0 1, ← hint1]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hcd.le] at ht
      simp only [wext, ht, ↓reduceIte]; ring
    rw [← hl, hhom_eq.1 hd, hvop.1, hi]
    simp only [slWronskian_apply, slHomSol_initial h 0 hd,
      slInhomSol_initial h hwext_loc hc 0 0, slInhomQuasiDeriv_initial h hwext_loc hc 0 0]
    ring
  · have hl := hlin.2 hd
    simp only [one_mul, add_zero, zero_add] at hl
    have hi : (∫ t in c..d, (r t : ℂ) *
        (slHomQuasiDeriv h 0 d 1 0 d * slHomSol h 0 d 0 1 t -
          slHomQuasiDeriv h 0 d 0 1 d * slHomSol h 0 d 1 0 t) * wext t) = β₁ - m_hom1 d := by
      rw [slHomQuasiDeriv_initial h 0 hd 1 0, slHomQuasiDeriv_initial h 0 hd 0 1, ← hint2,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hcd.le] at ht
      simp only [wext, ht, ↓reduceIte]; ring
    rw [← hl, hhom_eq.2 hd, hvop.2, hi]
    simp only [slWronskian_apply, slHomQuasiDeriv_initial h 0 hd,
      slInhomSol_initial h hwext_loc hc 0 0, slInhomQuasiDeriv_initial h hwext_loc hc 0 0]
    ring

private lemma continuousOn_three_piece {U : Set ℝ} {c d : ℝ} (hcd : c < d) {u m v : ℝ → ℂ}
    (hu : ContinuousOn u U) (hm : ContinuousOn m U) (hv : ContinuousOn v U)
    (hmc : m c = u c) (hmd : m d = v d) :
    ContinuousOn (fun x ↦ if x ≤ c then u x else if x < d then m x else v x) U := by
  have glue : ∀ (p : ℝ) {f₁ f₂ : ℝ → ℂ}, ContinuousOn f₁ U → ContinuousOn f₂ U →
      f₁ p = f₂ p → ContinuousOn (fun x ↦ if x ≤ p then f₁ x else f₂ x) U := by
    intro p f₁ f₂ hf₁ hf₂ hfp x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁ x hx) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂ x hx) ε hε
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · refine ⟨min δ₁ (p - x), lt_min hδ₁ (sub_pos.mpr hlt), fun y hy hyd ↦ ?_⟩
      have hyp : y ≤ p := by
        have hd' : |y - x| < p - x := Real.dist_eq y x ▸ lt_of_lt_of_le hyd (min_le_right _ _)
        linarith [(abs_lt.mp hd').2]
      simp only [hyp, hlt.le, ↓reduceIte]
      exact hb₁ hy (lt_of_lt_of_le hyd (min_le_left _ _))
    · refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyd ↦ ?_⟩
      simp only [le_rfl, ↓reduceIte]
      split_ifs
      · exact hb₁ hy (lt_of_lt_of_le hyd (min_le_left _ _))
      · rw [hfp]; exact hb₂ hy (lt_of_lt_of_le hyd (min_le_right _ _))
    · refine ⟨min δ₂ (x - p), lt_min hδ₂ (sub_pos.mpr hgt), fun y hy hyd ↦ ?_⟩
      have hyp : ¬ y ≤ p := by
        have hd' : |y - x| < x - p := Real.dist_eq y x ▸ lt_of_lt_of_le hyd (min_le_right _ _)
        linarith [(abs_lt.mp hd').1]
      simp only [hyp, hgt.not_ge, ↓reduceIte]
      exact hb₂ hy (lt_of_lt_of_le hyd (min_le_left _ _))
  have hg₁ := glue c hu hm hmc.symm
  have hg₂ := glue d hg₁ hv (by simp [hcd.not_ge, hmd])
  refine hg₂.congr fun x _ ↦ ?_
  by_cases hxc : x ≤ c
  · have hxd : x < d := hxc.trans_lt hcd
    simp [hxc, hxd.le]
  · by_cases hxd : x < d
    · simp [hxc, hxd, hxd.le]
    · rcases (le_of_not_gt hxd).eq_or_lt with rfl | hgt
      · simp [hxc, hmd]
      · simp [hxc, hgt.not_gt, hgt.not_ge]

private lemma three_piece_integral_sub {a b : EReal} {c d : ℝ} (hcd : c < d)
    {g u m v fg fu fm fv : ℝ → ℂ}
    (hgL : ∀ x ≤ c, g x = u x) (hgM : ∀ x ∈ Set.Icc c d, g x = m x) (hgR : ∀ x ≥ d, g x = v x)
    (hfgL : ∀ x ≤ c, fg x = fu x) (hfgM : ∀ x ∈ Set.Ioo c d, fg x = fm x)
    (hfgR : ∀ x > d, fg x = fv x)
    (hfg_loc : LocallyIntegrableOn fg (openInterval a b) volume)
    (hu : ∀ x₁ x₂, x₁ ∈ openInterval a b → x₂ ∈ openInterval a b → x₁ ≤ x₂ →
      u x₂ - u x₁ = ∫ t in x₁..x₂, fu t)
    (hm : ∀ x₁ x₂, x₁ ∈ openInterval a b → x₂ ∈ openInterval a b → x₁ ≤ x₂ →
      m x₂ - m x₁ = ∫ t in x₁..x₂, fm t)
    (hv : ∀ x₁ x₂, x₁ ∈ openInterval a b → x₂ ∈ openInterval a b → x₁ ≤ x₂ →
      v x₂ - v x₁ = ∫ t in x₁..x₂, fv t)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hle : x₁ ≤ x₂) :
    g x₂ - g x₁ = ∫ t in x₁..x₂, fg t := by
  let p₁ := min (max x₁ c) x₂
  let p₂ := min (max x₁ d) x₂
  have hp₁_cc : p₁ ∈ Set.Icc x₁ x₂ := ⟨le_min (le_max_left _ _) hle, min_le_right _ _⟩
  have hp₂_cc : p₂ ∈ Set.Icc x₁ x₂ := ⟨le_min (le_max_left _ _) hle, min_le_right _ _⟩
  have hp₁_ab := Icc_subset_openInterval hx₁ hx₂ hp₁_cc
  have hp₂_ab := Icc_subset_openInterval hx₁ hx₂ hp₂_cc
  have hle1 : x₁ ≤ p₁ := hp₁_cc.1
  have hle2 : p₁ ≤ p₂ := min_le_min_right x₂ (max_le_max_left x₁ hcd.le)
  have hle3 : p₂ ≤ x₂ := hp₂_cc.2
  have hF_cc := hfg_loc.integrableOn_compact_subset (Icc_subset_openInterval hx₁ hx₂) isCompact_Icc
  have hiv : ∀ s₁ s₂, s₁ ∈ Set.Icc x₁ x₂ → s₂ ∈ Set.Icc x₁ x₂ →
      IntervalIntegrable fg volume s₁ s₂ := fun s₁ s₂ hs₁ hs₂ ↦
    intervalIntegrable_iff.mpr (hF_cc.mono_set (uIoc_subset_uIcc.trans
      (Icc_subset_Icc (le_min hs₁.1 hs₂.1) (max_le hs₁.2 hs₂.2))))
  have hsplit : (∫ t in x₁..x₂, fg t) =
      (∫ t in x₁..p₁, fg t) + (∫ t in p₁..p₂, fg t) + (∫ t in p₂..x₂, fg t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hiv x₁ p₁ ⟨le_rfl, hle⟩ hp₁_cc) (hiv p₁ p₂ hp₁_cc hp₂_cc),
      intervalIntegral.integral_add_adjacent_intervals
        (hiv x₁ p₂ ⟨le_rfl, hle⟩ hp₂_cc) (hiv p₂ x₂ hp₂_cc ⟨hle, le_rfl⟩)]
  have seg1 : g p₁ - g x₁ = ∫ t in x₁..p₁, fg t := by
    rcases le_or_gt c x₁ with hcx₁ | hx₁c
    · have hp₁_eq : p₁ = x₁ := by simp [p₁, max_eq_left hcx₁, min_eq_left hle]
      rw [hp₁_eq, sub_self, intervalIntegral.integral_same]
    · have hp₁_le : p₁ ≤ c := (min_le_left _ _).trans (max_le hx₁c.le le_rfl)
      rw [hgL p₁ hp₁_le, hgL x₁ (hle1.trans hp₁_le), hu x₁ p₁ hx₁ hp₁_ab hle1]
      exact intervalIntegral.integral_congr fun t ht ↦
        (hfgL t ((uIcc_of_le hle1 ▸ ht).2.trans hp₁_le)).symm
  have seg2 : g p₂ - g p₁ = ∫ t in p₁..p₂, fg t := by
    by_cases hcond : p₁ = p₂
    · rw [hcond, sub_self, intervalIntegral.integral_same]
    · have hlt12 : p₁ < p₂ := lt_of_le_of_ne hle2 hcond
      have hc_le_p₁ : c ≤ p₁ := by
        by_contra hnot
        rcases min_cases (max x₁ c) x₂ with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hp₁_eq : p₁ = max x₁ c := h1
          exact hnot (hp₁_eq ▸ le_max_right x₁ c)
        · linarith [h1, hlt12, hle3]
      have hp₂_le_d : p₂ ≤ d := by
        by_contra hnot
        have hx₁_gt : d < x₁ := by
          by_contra hx₁d
          exact hnot ((min_le_left _ _).trans (max_le (le_of_not_gt hx₁d) le_rfl))
        exact hcond (by simp [p₁, p₂, max_eq_left (hcd.trans hx₁_gt).le, max_eq_left hx₁_gt.le])
      rw [hgM p₂ ⟨hc_le_p₁.trans hle2, hp₂_le_d⟩, hgM p₁ ⟨hc_le_p₁, hle2.trans hp₂_le_d⟩,
        hm p₁ p₂ hp₁_ab hp₂_ab hle2]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p₂)] with t htp₂ ht
      rw [uIoc_of_le hle2] at ht
      exact (hfgM t ⟨hc_le_p₁.trans_lt ht.1,
        (lt_of_le_of_ne ht.2 htp₂).trans_le hp₂_le_d⟩).symm
  have seg3 : g x₂ - g p₂ = ∫ t in p₂..x₂, fg t := by
    rcases le_or_gt x₂ d with hx₂d | hdx₂
    · have hp₂_eq : p₂ = x₂ := min_eq_right (hx₂d.trans (le_max_right x₁ d))
      rw [hp₂_eq, sub_self, intervalIntegral.integral_same]
    · have hd_le_p₂ : d ≤ p₂ := le_min (le_max_right x₁ d) hdx₂.le
      rw [hgR x₂ hdx₂.le, hgR p₂ hd_le_p₂, hv p₂ x₂ hp₂_ab hx₂ hle3]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hle3] at ht
      exact (hfgR t (hd_le_p₂.trans_lt ht.1)).symm
  rw [hsplit]
  linear_combination seg1 + seg2 + seg3

private lemma memLp_three_piece {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c < d)
    {fu w fv : ℝ → ℂ} (hfu : MemLp fu 2 (slMeasure a c r))
    (hw : ContinuousOn w (openInterval a b)) (hfv : MemLp fv 2 (slMeasure d b r)) :
    MemLp (fun x ↦ if x ≤ c then fu x else if x < d then w x else fv x) 2 (slMeasure a b r) := by
  let fg := fun x ↦ if x ≤ c then fu x else if x < d then w x else fv x
  obtain ⟨hm_u, hi_u⟩ := (memLp_slMeasure_iff_integrableOn (h.mono hc.1 le_rfl hc.2.le)).mp hfu
  obtain ⟨hm_v, hi_v⟩ := (memLp_slMeasure_iff_integrableOn (h.mono hd.2 hd.1.le le_rfl)).mp hfv
  rw [memLp_slMeasure_iff_integrableOn h]
  have hsub_ac : openInterval a (c : EReal) ⊆ openInterval a b :=
    fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hc.2⟩
  have hsub_oo : Set.Ioo c d ⊆ openInterval a b :=
    Ioo_subset_Icc_self.trans (Icc_subset_openInterval hc hd)
  have hsub_db : openInterval (d : EReal) b ⊆ openInterval a b :=
    fun _ ⟨h1, h2⟩ ↦ ⟨hd.1.trans h1, h2⟩
  have hfg_decomp : fg =ᵐ[volume.restrict (openInterval a b)]
      fun x ↦ (openInterval a c).indicator fu x +
        (Set.Ioo c d).indicator w x + (openInterval d b).indicator fv x := by
    filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton c)),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton d))] with x hx hxc hxd
    dsimp only [fg]
    by_cases hlec : x ≤ c
    · have hlt := lt_of_le_of_ne hlec hxc
      simp [hlec, (⟨hx.1, EReal.coe_lt_coe_iff.mpr hlt⟩ : x ∈ openInterval a c),
        show x ∉ Set.Ioo c d from fun hh ↦ hlec.not_gt hh.1,
        show x ∉ openInterval d b from fun hh ↦
          (hlt.trans hcd).not_gt (EReal.coe_lt_coe_iff.mp hh.1)]
    · by_cases hltd : x < d
      · simp [hlec, hltd, show x ∉ openInterval a c from fun hh ↦
            (lt_of_not_ge hlec).not_gt (EReal.coe_lt_coe_iff.mp hh.2),
          (⟨lt_of_not_ge hlec, hltd⟩ : x ∈ Set.Ioo c d),
          show x ∉ openInterval d b from fun hh ↦ hltd.not_gt (EReal.coe_lt_coe_iff.mp hh.1)]
      · have hgt := lt_of_le_of_ne (le_of_not_gt hltd) (Ne.symm hxd)
        simp [hlec, hltd, show x ∉ openInterval a c from fun hh ↦
            (hcd.trans hgt).not_gt (EReal.coe_lt_coe_iff.mp hh.2),
          show x ∉ Set.Ioo c d from fun hh ↦ hgt.not_gt hh.2,
          (⟨EReal.coe_lt_coe_iff.mpr hgt, hx.2⟩ : x ∈ openInterval d b)]
  have hm_ind : ∀ {S : Set ℝ} {f : ℝ → ℂ}, MeasurableSet S → S ⊆ openInterval a b →
      AEStronglyMeasurable f (volume.restrict S) →
      AEStronglyMeasurable (S.indicator f) (volume.restrict (openInterval a b)) :=
    fun hS hsub hf ↦ by
      rwa [aestronglyMeasurable_indicator_iff hS, Measure.restrict_restrict hS,
        inter_eq_self_of_subset_left hsub]
  refine ⟨(((hm_ind (MeasurableSet.openInterval a c) hsub_ac hm_u).add
      (hm_ind measurableSet_Ioo hsub_oo ((hw.mono hsub_oo).aestronglyMeasurable measurableSet_Ioo)))
      |>.add (hm_ind (MeasurableSet.openInterval d b) hsub_db hm_v)).congr hfg_decomp.symm, ?_⟩
  rw [integrableOn_split_openInterval hc,
    integrableOn_split_openInterval ⟨EReal.coe_lt_coe_iff.mpr hcd, hd.2⟩, openInterval_coe_coe]
  refine ⟨hi_u.congr_fun_ae ?_, (integrableOn_r_mul_norm_sq_Icc h hw hc hd).mono_set
    Ioo_subset_Icc_self |>.congr_fun_ae ?_, hi_v.congr_fun_ae ?_⟩
  · filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a c)] with x hx
    simp [(EReal.coe_lt_coe_iff.mp hx.2).le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [hx.1.not_ge, hx.2]
  · filter_upwards [ae_restrict_mem (MeasurableSet.openInterval d b)] with x hx
    have hdx := EReal.coe_lt_coe_iff.mp hx.1
    simp [(hcd.trans hdx).not_ge, hdx.not_gt]

/-- **Naimark Patching Lemma on `dom(T_max)`.** Given `c < d` in `openInterval a b`, a left
Carathéodory quasi-solution `(u₀, u₁, fu)` square-integrable on `(a, c)`, and a right Carathéodory
quasi-solution `(v₀, v₁, fv)` square-integrable on `(d, b)`, there exists `g ∈ dom(T_max)` whose
canonical representatives `(slMaxRep0 h g, slMaxRep1 h g)` agree with `(u₀, u₁)` on `(a, c]` and
with `(v₀, v₁)` on `[d, b)`. -/
theorem exists_slMaxOp_patch {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c < d)
    {u₀ u₁ fu v₀ v₁ fv : ℝ → ℂ}
    (hu : IsSLQuasiSol a b p q r u₀ u₁ fu)
    (hu₀_l2 : MemLp u₀ 2 (slMeasure a c r)) (hfu_l2 : MemLp fu 2 (slMeasure a c r))
    (hv : IsSLQuasiSol a b p q r v₀ v₁ fv)
    (hv₀_l2 : MemLp v₀ 2 (slMeasure d b r)) (hfv_l2 : MemLp fv 2 (slMeasure d b r)) :
    ∃ g : (slMaxOp h).domain,
      (∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h g x = u₀ x ∧ slMaxRep1 h g x = u₁ x) ∧
      (∀ x ∈ openInterval a b, d ≤ x →
        slMaxRep0 h g x = v₀ x ∧ slMaxRep1 h g x = v₁ x) := by
  obtain ⟨w, hw_cont, hwext_loc, hmc0, hmc1, hmd0, hmd1⟩ :=
    exists_bridge_inhom_on_Icc h hc hd hcd (u₀ c) (u₁ c) (v₀ d) (v₁ d)
  let wext : ℝ → ℂ := fun t ↦ if t ∈ Set.Icc c d then w t else 0
  let m₀ := slInhomSol h wext c (u₀ c) (u₁ c)
  let m₁ := slInhomQuasiDeriv h wext c (u₀ c) (u₁ c)
  have hm : IsSLQuasiSol a b p q r m₀ m₁ wext :=
    isSLQuasiSol_slInhomSol h hwext_loc hc (u₀ c) (u₁ c)
  let g₀ : ℝ → ℂ := fun x ↦ if x ≤ c then u₀ x else if x < d then m₀ x else v₀ x
  let g₁ : ℝ → ℂ := fun x ↦ if x ≤ c then u₁ x else if x < d then m₁ x else v₁ x
  let fg : ℝ → ℂ := fun x ↦ if x ≤ c then fu x else if x < d then w x else fv x
  have hg₀_cont := continuousOn_three_piece hcd hu.1.1 hm.1.1 hv.1.1 hmc0 hmd0
  have hg₁_cont := continuousOn_three_piece hcd hu.1.2.1 hm.1.2.1 hv.1.2.1 hmc1 hmd1
  have hg_on_L : ∀ x ≤ c, g₀ x = u₀ x ∧ g₁ x = u₁ x := fun x hxc ↦ by simp [g₀, g₁, hxc]
  have hg_on_M : ∀ x ∈ Set.Icc c d, g₀ x = m₀ x ∧ g₁ x = m₁ x := by
    rintro x ⟨hcx, hxd⟩
    rcases hcx.eq_or_lt with rfl | hlt_c
    · simp only [g₀, g₁, le_rfl, ↓reduceIte]; exact ⟨hmc0.symm, hmc1.symm⟩
    · rcases hxd.eq_or_lt with rfl | hlt_d
      · simp only [g₀, g₁, hlt_c.not_ge, lt_irrefl, ↓reduceIte]; exact ⟨hmd0.symm, hmd1.symm⟩
      · simp [g₀, g₁, hlt_c.not_ge, hlt_d]
  have hg_on_R : ∀ x ≥ d, g₀ x = v₀ x ∧ g₁ x = v₁ x := fun x hdx ↦ by
    simp [g₀, g₁, (hcd.trans_le hdx).not_ge, hdx.not_gt]
  have hfg_l2 : MemLp fg 2 (slMeasure a b r) :=
    memLp_three_piece h hc hd hcd hfu_l2 hw_cont hfv_l2
  have hfg_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * fg t) (openInterval a b) volume :=
    locallyIntegrableOn_r_mul_of_memLp h hfg_l2
  have hlc := (isOpen_openInterval a b).isLocallyClosed
  have hloc_p1 : LocallyIntegrableOn (fun t ↦ ((p t)⁻¹ : ℂ) * g₁ t)
      (openInterval a b) volume :=
    ((Complex.ofRealCLM.locallyIntegrableOn_comp h.2.2.2.2.2.1).mul_continuousOn hg₁_cont
      hlc).congr (Eventually.of_forall fun _ ↦ by simp [g₁])
  have hloc_rhs : LocallyIntegrableOn (fun t ↦ (q t : ℂ) * g₀ t - (r t : ℂ) * fg t)
      (openInterval a b) volume :=
    (((Complex.ofRealCLM.locallyIntegrableOn_comp h.2.2.2.2.2.2).mul_continuousOn hg₀_cont
      hlc).sub hfg_loc).congr (Eventually.of_forall fun _ ↦ by simp [g₀])
  have hstep1 : ∀ x₁ x₂, x₁ ∈ openInterval a b → x₂ ∈ openInterval a b → x₁ ≤ x₂ →
      g₀ x₂ - g₀ x₁ = ∫ t in x₁..x₂, ((p t)⁻¹ : ℂ) * g₁ t := fun x₁ x₂ hx₁ hx₂ hle ↦
    three_piece_integral_sub hcd (fun x hx ↦ (hg_on_L x hx).1) (fun x hx ↦ (hg_on_M x hx).1)
      (fun x hx ↦ (hg_on_R x hx).1)
      (fun x hx ↦ by rw [(hg_on_L x hx).2])
      (fun x hx ↦ by rw [(hg_on_M x (Ioo_subset_Icc_self hx)).2])
      (fun x hx ↦ by rw [(hg_on_R x hx.le).2])
      hloc_p1
      (fun s₁ s₂ hs₁ hs₂ hs ↦ (hu.1.2.2 s₁ s₂ hs₁ hs₂ hs).2)
      (fun s₁ s₂ hs₁ hs₂ hs ↦ (hm.1.2.2 s₁ s₂ hs₁ hs₂ hs).2)
      (fun s₁ s₂ hs₁ hs₂ hs ↦ (hv.1.2.2 s₁ s₂ hs₁ hs₂ hs).2) hx₁ hx₂ hle
  have hstep2 : ∀ x₁ x₂, x₁ ∈ openInterval a b → x₂ ∈ openInterval a b → x₁ ≤ x₂ →
      g₁ x₂ - g₁ x₁ = ∫ t in x₁..x₂, ((q t : ℂ) * g₀ t - (r t : ℂ) * fg t) :=
    fun x₁ x₂ hx₁ hx₂ hle ↦
      three_piece_integral_sub hcd (fun x hx ↦ (hg_on_L x hx).2) (fun x hx ↦ (hg_on_M x hx).2)
        (fun x hx ↦ (hg_on_R x hx).2)
        (fun x hx ↦ by simp [(hg_on_L x hx).1, fg, hx])
        (fun x hx ↦ by
          have htm : x ∈ Set.Icc c d := Ioo_subset_Icc_self hx
          rw [(hg_on_M x htm).1]
          simp only [fg, wext, hx.1.not_ge, hx.2, htm, ↓reduceIte])
        (fun x hx ↦ by simp [(hg_on_R x hx.le).1, fg, (hcd.trans hx).not_ge, hx.not_gt])
        hloc_rhs
        (fun s₁ s₂ hs₁ hs₂ hs ↦ (hu.2.2 s₁ s₂ hs₁ hs₂ hs).2)
        (fun s₁ s₂ hs₁ hs₂ hs ↦ (hm.2.2 s₁ s₂ hs₁ hs₂ hs).2)
        (fun s₁ s₂ hs₁ hs₂ hs ↦ (hv.2.2 s₁ s₂ hs₁ hs₂ hs).2) hx₁ hx₂ hle
  have hg_sol : IsSLQuasiSol a b p q r g₀ g₁ fg := by
    refine ⟨⟨hg₀_cont, hg₁_cont, fun x₁ x₂ hx₁ hx₂ hle ↦ ?_⟩, hfg_loc,
      fun x₁ x₂ hx₁ hx₂ hle ↦ ?_⟩
    · have hi := integrableOn_inv_p_mul_cont h hg₁_cont hx₁ hx₂
      exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := g₀) hle hi).mpr fun t ht ↦ by
          rw [← hstep1 x₁ t hx₁ (Icc_subset_openInterval hx₁ hx₂ ht) ht.1]; abel).1,
        hstep1 x₁ x₂ hx₁ hx₂ hle⟩
    · have hi : IntegrableOn (fun t ↦ (q t : ℂ) * g₀ t - (r t : ℂ) * fg t)
          (Set.Icc x₁ x₂) volume :=
        (integrableOn_q_mul_cont h hg₀_cont hx₁ hx₂).sub
          (hfg_loc.integrableOn_compact_subset (Icc_subset_openInterval hx₁ hx₂) isCompact_Icc)
      exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := g₁) hle hi).mpr fun t ht ↦ by
          rw [← hstep2 x₁ t hx₁ (Icc_subset_openInterval hx₁ hx₂ ht) ht.1]; abel).1,
        hstep2 x₁ x₂ hx₁ hx₂ hle⟩
  have hg₀_l2 : MemLp g₀ 2 (slMeasure a b r) := by
    rw [memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight h hg₀_cont]
    refine ⟨⟨c, hc, hu₀_l2.ae_eq ?_⟩, ⟨d, hd, hv₀_l2.ae_eq ?_⟩⟩
    · rw [ae_slMeasure_eq (h.mono hc.1 le_rfl hc.2.le)]
      filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a c)] with x hx
      exact ((hg_on_L x (EReal.coe_lt_coe_iff.mp hx.2).le).1).symm
    · rw [ae_slMeasure_eq (h.mono hd.2 hd.1.le le_rfl)]
      filter_upwards [ae_restrict_mem (MeasurableSet.openInterval d b)] with x hx
      exact ((hg_on_R x (EReal.coe_lt_coe_iff.mp hx.1).le).1).symm
  let g_lp : SLHilbert a b r := hg₀_l2.toLp g₀
  let Tg_lp : SLHilbert a b r := hfg_l2.toLp fg
  have hg_sol_lp : IsSLQuasiSol a b p q r g₀ g₁ Tg_lp :=
    hg_sol.congr_rhs h hfg_l2.coeFn_toLp.symm
  have hg_dom : g_lp ∈ (slMaxOp h).domain :=
    (mem_slMaxOp_domain_iff h g_lp).mpr ⟨g₀, g₁, Tg_lp, hg_sol_lp, hg₀_l2.coeFn_toLp.symm⟩
  let g : (slMaxOp h).domain := ⟨g_lp, hg_dom⟩
  obtain ⟨hrep0, hrep1, _⟩ := eqOn_slMaxRep_of_isSLQuasiSol (g := g) h hg_sol_lp
    hg₀_l2.coeFn_toLp.symm
  exact ⟨g, fun x hx hxc ↦ ⟨(hrep0 hx).symm.trans (hg_on_L x hxc).1,
      (hrep1 hx).symm.trans (hg_on_L x hxc).2⟩,
    fun x hx hdx ↦ ⟨(hrep0 hx).symm.trans (hg_on_R x hdx).1,
      (hrep1 hx).symm.trans (hg_on_R x hdx).2⟩⟩

private lemma memLp_subinterval_left {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {c : ℝ} (hc : c ∈ openInterval a b) {f : ℝ → ℂ} (hf : MemLp f 2 (slMeasure a b r)) :
    MemLp f 2 (slMeasure a c r) := by
  have hsub : openInterval a (c : EReal) ⊆ openInterval a b := fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hc.2⟩
  obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn h).mp hf
  rw [memLp_slMeasure_iff_integrableOn (h.mono hc.1 le_rfl hc.2.le)]
  exact ⟨hm.mono_set hsub, hi.mono_set hsub⟩

private lemma memLp_subinterval_right {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {d : ℝ} (hd : d ∈ openInterval a b) {f : ℝ → ℂ} (hf : MemLp f 2 (slMeasure a b r)) :
    MemLp f 2 (slMeasure d b r) := by
  have hsub : openInterval (d : EReal) b ⊆ openInterval a b := fun _ ⟨h1, h2⟩ ↦ ⟨hd.1.trans h1, h2⟩
  obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn h).mp hf
  rw [memLp_slMeasure_iff_integrableOn (h.mono hd.2 hd.1.le le_rfl)]
  exact ⟨hm.mono_set hsub, hi.mono_set hsub⟩

/-- Right-cutoff corollary of Naimark patching: for `f ∈ dom(T_max)` and `c < d` in
`openInterval a b`, there exists `g ∈ dom(T_max)` agreeing with `f` on `(a, c]` and vanishing on
`[d, b)`. -/
theorem exists_slMaxOp_cutoff_right {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (f : (slMaxOp h).domain) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c < d) :
    ∃ g : (slMaxOp h).domain,
      (∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h g x = slMaxRep0 h f x ∧ slMaxRep1 h g x = slMaxRep1 h f x) ∧
      (∀ x ∈ openInterval a b, d ≤ x →
        slMaxRep0 h g x = 0 ∧ slMaxRep1 h g x = 0) :=
  exists_slMaxOp_patch h hc hd hcd (isSLQuasiSol_slMaxRep h f)
    (memLp_subinterval_left h hc ((Lp.memLp (f : SLHilbert a b r)).ae_eq
      (slMaxRep0_ae_eq h f).symm))
    (memLp_subinterval_left h hc (Lp.memLp (slMaxOp h f)))
    (IsSLQuasiSol.zero a b p q r) MemLp.zero MemLp.zero

/-- Left-cutoff corollary of Naimark patching: for `f ∈ dom(T_max)` and `c < d` in
`openInterval a b`, there exists `g ∈ dom(T_max)` vanishing on `(a, c]` and agreeing with `f` on
`[d, b)`. -/
theorem exists_slMaxOp_cutoff_left {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (f : (slMaxOp h).domain) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c < d) :
    ∃ g : (slMaxOp h).domain,
      (∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h g x = 0 ∧ slMaxRep1 h g x = 0) ∧
      (∀ x ∈ openInterval a b, d ≤ x →
        slMaxRep0 h g x = slMaxRep0 h f x ∧ slMaxRep1 h g x = slMaxRep1 h f x) :=
  exists_slMaxOp_patch h hc hd hcd
    (IsSLQuasiSol.zero a b p q r) MemLp.zero MemLp.zero
    (isSLQuasiSol_slMaxRep h f)
    (memLp_subinterval_right h hd ((Lp.memLp (f : SLHilbert a b r)).ae_eq
      (slMaxRep0_ae_eq h f).symm))
    (memLp_subinterval_right h hd (Lp.memLp (slMaxOp h f)))

end NaimarkPatching

end Papers.arxiv_2110_15913
