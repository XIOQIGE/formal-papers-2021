module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.Controllability
public import Papers.arxiv_2103_08260.ObservabilityExamples
public import Papers.arxiv_2103_08260.StrongExample

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# End-to-End Non-Vacuity Witnesses for Weak and Strong Interior Degeneration

This module provides concrete end-to-end non-vacuity witnesses on `Ω = (0, 2)`
(`SpatialDomain.unitSymm`) simultaneously instantiating all structural, spectral, observability,
and exact-controllability hypotheses of `arXiv:2103.08260` in both regimes:
* **Weak interior degeneration** (`p = 1/2`, `a(x) = |x - 1|^(1/2)`): `1/a ∈ L¹(Ω)`,
  `H¹_a(Ω) = W¹_a(Ω)`, `(4.0.1)`–`(4.0.2)`, `μ_{1,a} = μ_{2,a} = 1/2 < 2`, explicit critical time
  `T_a`, and boundary observability, null controllability, and exact controllability for every
  `T > T_a` (`exists_weak_degeneration_controllable_witness`).
* **Strong interior degeneration** (`p = 3/2`, `a(x) = |x - 1|^(3/2)`, and `p = 7/4`,
  `a(x) = |x - 1|^(7/4)` with `T_a = 30`): `1/a ∉ L¹(Ω)`, `(4.0.1)`–`(4.0.2)`,
  `μ_{1,a} = μ_{2,a} < 2`, and boundary observability, null controllability, and exact
  controllability for every intermediate space `V¹_{a,0}(Ω)` and every `T > T_a`
  (`exists_strong_degeneration_controllable_witness`,
  `exists_strong_74_controllable_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-- Characterization of weak interior degeneration `1/a ∈ L¹(0, 2)` for `a(x) = |x - 1|^p` when
`0 < p < 1`. -/
theorem isWeakDegeneration_example41Weight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (example41Weight p hp0 (by linarith)).IsWeakDegeneration := by
  let D := SpatialDomain.unitSymm
  let W := example41Weight p hp0 (by linarith)
  rw [DegenerateWeight.isWeakDegeneration_iff]
  have hWa : ∀ x, W.a x = |x - 1| ^ p := fun x ↦ example41Weight_a hp0 (by linarith) x
  have hrpow01 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-p)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)
  have hintL : IntegrableOn (fun x : ℝ ↦ (W.a x)⁻¹) (Ioo 0 1) := by
    have hii1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-p)) volume 0 1 := by
      have h := hrpow01.comp_sub_left 1 eNorm_ne_top
      norm_num at h
      exact h.symm
    have hon := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hii1
    refine hon.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [hWa, abs_of_neg (sub_neg.2 hx.2), neg_sub, Real.rpow_neg (sub_pos.2 hx.2).le]
  have hintR : IntegrableOn (fun x : ℝ ↦ (W.a x)⁻¹) (Ioo 1 2) := by
    have hii2 : IntervalIntegrable (fun x : ℝ ↦ (x - 1) ^ (-p)) volume 1 2 := by
      have h := hrpow01.comp_sub_right 1 eNorm_ne_top
      norm_num at h
      exact h
    have hon := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)).1 hii2
    refine hon.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [hWa, abs_of_pos (sub_pos.2 hx.1), Real.rpow_neg (sub_pos.2 hx.1).le]
  have hunion : IntegrableOn (fun x : ℝ ↦ (W.a x)⁻¹) (Ioo 0 1 ∪ {1} ∪ Ioo 1 2) := by
    refine (hintL.union ?_).union hintR
    rw [IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
    exact integrable_zero_measure
  have homega : D.omega = Ioo 0 1 ∪ {1} ∪ Ioo 1 2 := by
    ext x
    simp only [D, SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d,
      mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx0, hx2⟩
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hx0, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hgt, hx2⟩
    · rintro ((⟨hx0, hx1⟩ | rfl) | ⟨hx1, hx2⟩)
      · exact ⟨hx0, by linarith⟩
      · norm_num
      · exact ⟨by linarith, hx2⟩
  rwa [homega]

/-- Characterization of strong interior degeneration `1/a ∉ L¹(0, 2)` for `a(x) = |x - 1|^p` when
`1 ≤ p < 2`. -/
theorem isStrongDegeneration_example41Weight {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    (example41Weight p (by linarith) hp2).IsStrongDegeneration := by
  let W := example41Weight p (by linarith) hp2
  rw [DegenerateWeight.isStrongDegeneration_iff]
  intro hint
  have hWa : ∀ x, W.a x = |x - 1| ^ p := fun x ↦ example41Weight_a (by linarith) hp2 x
  rw [SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d] at hint
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x - 1)⁻¹) (volume.restrict (Ioo 1 2)) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun _ (hx : _ ∈ Ioo (1 : ℝ) 2) ↦
      (sub_pos.2 hx.1).ne').aestronglyMeasurable measurableSet_Ioo
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (x - 1)⁻¹) (Ioo 1 2) := by
    refine (hint.mono_set (Ioo_subset_Ioo_left zero_le_one)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx1 : 0 < x - 1 := sub_pos.2 hx.1
    have hpow : (x - 1) ^ p ≤ x - 1 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hx1 (by linarith [hx.2]) hp1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx1), hWa, abs_of_pos hx1]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx1 _) hpow
  rcases (intervalIntegrable_sub_inv_iff (a := (1 : ℝ)) (b := 2) (c := 1)).1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)).2 hint_inv) with
    h | h
  · norm_num at h
  · exact h left_mem_uIcc

/-- Joint concrete end-to-end witness for **weak interior degeneration** (`a(x) = |x - 1|^(1/2)`
on `Ω = (0, 2)`). -/
theorem exists_weak_degeneration_controllable_witness :
    ∃ (D : SpatialDomain) (W : DegenerateWeight D),
      (∀ x, W.a x = |x - 1| ^ (1 / 2 : ℝ)) ∧
      W.IsWeakDegeneration ∧
      W.mu1 = 1 / 2 ∧ W.mu2 = 1 / 2 ∧
      HasOuterLogDerivBounds W ∧
      h1aSubmodule D W = w1aSubmodule D W ∧
      0 < criticalObservabilityTime W ∧
      (∀ (V : V1a0Space D W) {T : ℝ} (hT : 0 < T),
        criticalObservabilityTime W < T →
          IsBoundaryObservable V hT ∧
          IsBoundaryNullControllable V hT ∧
          IsBoundaryExactlyControllable V hT) := by
  let D := SpatialDomain.unitSymm
  let W := example41Weight (1 / 2 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨-, -, hmu1, hmu2, hlog, -, -, -, -⟩ :=
    example41_constants (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hweak : W.IsWeakDegeneration :=
    isWeakDegeneration_example41Weight (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hμ1_lt : W.mu1 < 2 := by rw [hmu1]; norm_num
  have hμ2_lt : W.mu2 < 2 := by rw [hmu2]; norm_num
  refine ⟨D, W, fun x ↦ example41Weight_a (by norm_num) (by norm_num) x,
    hweak, hmu1, hmu2, hlog, h1aSubmodule_eq_w1aSubmodule hweak,
    criticalObservabilityTime_pos hμ1_lt hμ2_lt, fun V T _ hT_gt ↦ ?_⟩
  exact ⟨(isBoundaryObservable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hT_gt).1,
    isBoundaryNullControllable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hT_gt,
    isBoundaryExactlyControllable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hT_gt⟩

/-- Joint concrete end-to-end witness for **strong interior degeneration** (`a(x) = |x - 1|^(3/2)`
on `Ω = (0, 2)`). -/
theorem exists_strong_degeneration_controllable_witness :
    ∃ (D : SpatialDomain) (W : DegenerateWeight D),
      (∀ x, W.a x = |x - 1| ^ (3 / 2 : ℝ)) ∧
      W.IsStrongDegeneration ∧
      W.mu1 = 3 / 2 ∧ W.mu2 = 3 / 2 ∧
      HasOuterLogDerivBounds W ∧
      0 < criticalObservabilityTime W ∧
      (∀ (V : V1a0Space D W) {T : ℝ} (hT : 0 < T),
        criticalObservabilityTime W < T →
          IsBoundaryObservable V hT ∧
          IsBoundaryNullControllable V hT ∧
          IsBoundaryExactlyControllable V hT) := by
  let D := SpatialDomain.unitSymm
  let W := example41Weight (3 / 2 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨-, -, hmu1, hmu2, hlog, -, -, -, -⟩ :=
    example41_constants (p := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hstrong : W.IsStrongDegeneration :=
    isStrongDegeneration_example41Weight (p := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hμ1_lt : W.mu1 < 2 := by rw [hmu1]; norm_num
  have hμ2_lt : W.mu2 < 2 := by rw [hmu2]; norm_num
  refine ⟨D, W, fun x ↦ example41Weight_a (by norm_num) (by norm_num) x,
    hstrong, hmu1, hmu2, hlog, criticalObservabilityTime_pos hμ1_lt hμ2_lt,
    fun V T _ hT_gt ↦ ?_⟩
  exact ⟨(isBoundaryObservable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hT_gt).1,
    isBoundaryNullControllable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hT_gt,
    isBoundaryExactlyControllable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hT_gt⟩

/-- Joint concrete end-to-end witness in the upper branch `p = 7/4 ∈ [7/4, 2)` of `Example 4.1`
(`a(x) = |x - 1|^(7/4)` on `Ω = (0, 2)`), where `T_a = 30` and exact boundary controllability holds
for every `T > 30`. -/
theorem exists_strong_74_controllable_witness :
    ∃ (D : SpatialDomain) (W : DegenerateWeight D),
      (∀ x, W.a x = |x - 1| ^ (7 / 4 : ℝ)) ∧
      W.IsStrongDegeneration ∧
      criticalObservabilityTime W = 30 ∧
      (∀ (V : V1a0Space D W) {T : ℝ} (hT : 0 < T),
        (30 : ℝ) < T →
          IsBoundaryObservable V hT ∧
          IsBoundaryNullControllable V hT ∧
          IsBoundaryExactlyControllable V hT) := by
  let D := SpatialDomain.unitSymm
  let W := example41Weight (7 / 4 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨-, -, hmu1, hmu2, hlog, -, -, -, -⟩ :=
    example41_constants (p := (7 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hstrong : W.IsStrongDegeneration :=
    isStrongDegeneration_example41Weight (p := (7 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hTa : criticalObservabilityTime W = 30 := by
    have h := example41_criticalTime_ge (p := (7 / 4 : ℝ)) ⟨le_rfl, by norm_num⟩
    norm_num at h
    exact h
  have hμ1_lt : W.mu1 < 2 := by rw [hmu1]; norm_num
  have hμ2_lt : W.mu2 < 2 := by rw [hmu2]; norm_num
  refine ⟨D, W, fun x ↦ example41Weight_a (by norm_num) (by norm_num) x,
    hstrong, hTa, fun V T _ hT_gt ↦ ?_⟩
  have hcrit : criticalObservabilityTime W < T := hTa.symm ▸ hT_gt
  exact ⟨(isBoundaryObservable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hcrit).1,
    isBoundaryNullControllable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hcrit,
    isBoundaryExactlyControllable_of_gt_criticalTime V hμ1_lt hμ2_lt hlog hcrit⟩

end Papers.arxiv_2103_08260
