module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.Preisach.Semiflow

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preisach Reproduction Envelopes `R̂⁰`, `R̂¹`, and `R̂^θ`

This submodule builds on `Preisach.Semiflow` to formalize the upper, lower, and interpolated
reproduction-number envelopes from §3.3, §3.5, and Appendix 6.2 of Dmitrii Rachinskii and Samiha
Rouf (`arXiv:2103.07989v1`), under standard Lean axioms:

- `preisachUpperSubtriangle`, `preisachLowerSubtriangle`, `preisachMiddleRect`: the disjoint
  compatibility partition of the Preisach triangle `Π` at infection level `I`.
- `upperEnvelopeR0`, `lowerEnvelopeR0`, `thetaEnvelopeR0`: the reproduction envelopes `R̂⁰(I)`,
  `R̂¹(I)`, and `R̂^θ(I)`, together with Fubini iterated interval integrals, global Lipschitz
  continuity, derivative `0` at `I = 0`, strict monotonicity on `[0, 1]`, and strict interior
  sandwich `R₀^{int} < R̂¹(I) < R̂⁰(I) < R₀^{nat}` on `(0, 1)`.

## Source correspondence

- Source file: `Paper_copy.tex` (`arXiv:2103.07989v1`).
- Section 3.5 & Appendix 6.2 (`\label{R00}`, `\label{R01}`, `\label{bla}`, `\label{r0theta1}`):
  `upperEnvelopeR0`, `lowerEnvelopeR0`, `thetaEnvelopeR0`, `upperEnvelopeR0_eq_iteratedIntegral`,
  `lowerEnvelopeR0_eq_iteratedIntegral`, and `envelopeR0_strict_bounds_on_Ioo`.

## Formalization notes

None in this submodule.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_07989

/-! ### 1. Compatibility Partition of `Π` and Reproduction-Number Envelopes -/

/-- Subregion `{α ∈ Π | α₂ ≤ I}` where relay compatibility forces `r_α = 1`. -/
@[expose] def preisachUpperSubtriangle (I : ℝ) : Set (ℝ × ℝ) :=
  {α ∈ preisachTriangle | α.2 ≤ I}

/-- Subregion `{α ∈ Π | I ≤ α₁}` where relay compatibility forces `r_α = 0`. -/
@[expose] def preisachLowerSubtriangle (I : ℝ) : Set (ℝ × ℝ) :=
  {α ∈ preisachTriangle | I ≤ α.1}

/-- Hysteretic middle rectangle `{α ∈ Π | α₁ < I < α₂}` where `0` and `1` are compatible. -/
@[expose] def preisachMiddleRect (I : ℝ) : Set (ℝ × ℝ) :=
  {α ∈ preisachTriangle | α.1 < I ∧ I < α.2}

@[simp, grind =]
theorem mem_preisachUpperSubtriangle {I : ℝ} {α : ℝ × ℝ} :
    α ∈ preisachUpperSubtriangle I ↔ α ∈ preisachTriangle ∧ α.2 ≤ I := by
  rfl

@[simp, grind =]
theorem mem_preisachLowerSubtriangle {I : ℝ} {α : ℝ × ℝ} :
    α ∈ preisachLowerSubtriangle I ↔ α ∈ preisachTriangle ∧ I ≤ α.1 := by
  rfl

@[simp, grind =]
theorem mem_preisachMiddleRect {I : ℝ} {α : ℝ × ℝ} :
    α ∈ preisachMiddleRect I ↔ α ∈ preisachTriangle ∧ α.1 < I ∧ I < α.2 := by
  rfl

theorem measurableSet_preisachUpperSubtriangle (I : ℝ) :
    MeasurableSet (preisachUpperSubtriangle I) :=
  measurableSet_preisachTriangle.inter (measurableSet_le measurable_snd measurable_const)

theorem measurableSet_preisachLowerSubtriangle (I : ℝ) :
    MeasurableSet (preisachLowerSubtriangle I) :=
  measurableSet_preisachTriangle.inter (measurableSet_le measurable_const measurable_fst)

theorem measurableSet_preisachMiddleRect (I : ℝ) :
    MeasurableSet (preisachMiddleRect I) :=
  measurableSet_preisachTriangle.inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd))

theorem preisachUpperSubtriangle_subset (I : ℝ) :
    preisachUpperSubtriangle I ⊆ preisachTriangle := fun _ h ↦ h.1

theorem preisachLowerSubtriangle_subset (I : ℝ) :
    preisachLowerSubtriangle I ⊆ preisachTriangle := fun _ h ↦ h.1

theorem preisachMiddleRect_subset (I : ℝ) :
    preisachMiddleRect I ⊆ preisachTriangle := fun _ h ↦ h.1

theorem disjoint_preisachUpper_middle (I : ℝ) :
    Disjoint (preisachUpperSubtriangle I) (preisachMiddleRect I) :=
  Set.disjoint_left.mpr fun _ hu hm ↦ not_lt_of_ge hu.2 hm.2.2

theorem disjoint_preisachUpper_lower (I : ℝ) :
    Disjoint (preisachUpperSubtriangle I) (preisachLowerSubtriangle I) :=
  Set.disjoint_left.mpr fun _ hu hl ↦ by linarith [hu.1.2.1, hu.2, hl.2]

theorem disjoint_preisachMiddle_lower (I : ℝ) :
    Disjoint (preisachMiddleRect I) (preisachLowerSubtriangle I) :=
  Set.disjoint_left.mpr fun _ hm hl ↦ not_le_of_gt hm.2.1 hl.2

theorem preisachTriangle_eq_union_partition (I : ℝ) :
    preisachTriangle =
      preisachUpperSubtriangle I ∪ preisachMiddleRect I ∪ preisachLowerSubtriangle I := by
  ext α
  simp only [Set.mem_union, mem_preisachUpperSubtriangle, mem_preisachMiddleRect,
    mem_preisachLowerSubtriangle]
  refine ⟨fun hα ↦ ?_, fun h ↦ by rcases h with (⟨hα, _⟩ | ⟨hα, _⟩) | ⟨hα, _⟩ <;> exact hα⟩
  rcases le_or_gt α.2 I with h2 | h2
  · exact Or.inl (Or.inl ⟨hα, h2⟩)
  · rcases le_or_gt I α.1 with h1 | h1
    · exact Or.inr ⟨hα, h1⟩
    · exact Or.inl (Or.inr ⟨hα, h1, h2⟩)

theorem setIntegral_partition_preisachTriangle {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (I : ℝ) :
    (∫ α in preisachUpperSubtriangle I, q α) +
      (∫ α in preisachMiddleRect I, q α) +
      (∫ α in preisachLowerSubtriangle I, q α) = 1 := by
  have hiu := hq.integrableOn.mono_set (preisachUpperSubtriangle_subset I)
  have him := hq.integrableOn.mono_set (preisachMiddleRect_subset I)
  have hil := hq.integrableOn.mono_set (preisachLowerSubtriangle_subset I)
  have h1 := MeasureTheory.setIntegral_union (disjoint_preisachUpper_middle I)
    (measurableSet_preisachMiddleRect I) hiu him
  have hd2 : Disjoint (preisachUpperSubtriangle I ∪ preisachMiddleRect I)
      (preisachLowerSubtriangle I) :=
    (disjoint_preisachUpper_lower I).union_left (disjoint_preisachMiddle_lower I)
  have h2 := MeasureTheory.setIntegral_union hd2 (measurableSet_preisachLowerSubtriangle I)
    (hiu.union him) hil
  rw [← h1, ← h2, ← preisachTriangle_eq_union_partition I]
  exact hq.2.2.2

/-- Upper reproduction-number envelope
`R̂⁰(I) = R₀^{nat} - (R₀^{nat} - R₀^{int}) ∫_{α ∈ Π, α₂ ≤ I} q(α) dα`. -/
noncomputable def upperEnvelopeR0 (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (I : ℝ) : ℝ :=
  Rnat - (Rnat - Rint) * ∫ α in preisachUpperSubtriangle I, q α

theorem upperEnvelopeR0_def (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (I : ℝ) :
    upperEnvelopeR0 Rnat Rint q I =
      Rnat - (Rnat - Rint) * ∫ α in preisachUpperSubtriangle I, q α := by
  rfl

/-- Lower reproduction-number envelope
`R̂¹(I) = R₀^{int} + (R₀^{nat} - R₀^{int}) ∫_{α ∈ Π, I ≤ α₁} q(α) dα`. -/
noncomputable def lowerEnvelopeR0 (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (I : ℝ) : ℝ :=
  Rint + (Rnat - Rint) * ∫ α in preisachLowerSubtriangle I, q α

theorem lowerEnvelopeR0_def (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (I : ℝ) :
    lowerEnvelopeR0 Rnat Rint q I =
      Rint + (Rnat - Rint) * ∫ α in preisachLowerSubtriangle I, q α := by
  rfl

/-- Convex-combination envelope `R̂^θ(I) = θ R̂¹(I) + (1 - θ) R̂⁰(I)` for `θ ∈ [0, 1]`. -/
noncomputable def thetaEnvelopeR0 (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (θ I : ℝ) : ℝ :=
  θ * lowerEnvelopeR0 Rnat Rint q I + (1 - θ) * upperEnvelopeR0 Rnat Rint q I

theorem thetaEnvelopeR0_def (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (θ I : ℝ) :
    thetaEnvelopeR0 Rnat Rint q θ I =
      θ * lowerEnvelopeR0 Rnat Rint q I + (1 - θ) * upperEnvelopeR0 Rnat Rint q I := by
  rfl

@[simp, grind =]
theorem thetaEnvelopeR0_zero (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (I : ℝ) :
    thetaEnvelopeR0 Rnat Rint q 0 I = upperEnvelopeR0 Rnat Rint q I := by
  simp [thetaEnvelopeR0]

@[simp, grind =]
theorem thetaEnvelopeR0_one (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (I : ℝ) :
    thetaEnvelopeR0 Rnat Rint q 1 I = lowerEnvelopeR0 Rnat Rint q I := by
  simp [thetaEnvelopeR0]

/-- Difference identity `R̂⁰(I) - R̂¹(I) = (R₀^{nat} - R₀^{int}) ∫_{α₁ < I < α₂} q(α) dα`. -/
theorem upperEnvelopeR0_sub_lowerEnvelopeR0 (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (I : ℝ) :
    upperEnvelopeR0 Rnat Rint q I - lowerEnvelopeR0 Rnat Rint q I =
      (Rnat - Rint) * ∫ α in preisachMiddleRect I, q α := by
  have hp := setIntegral_partition_preisachTriangle hq I
  rw [upperEnvelopeR0_def, lowerEnvelopeR0_def]
  linear_combination -(Rnat - Rint) * hp

theorem thetaEnvelopeR0_eq_sub_integral (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (θ I : ℝ) :
    thetaEnvelopeR0 Rnat Rint q θ I =
      Rnat - (Rnat - Rint) *
        ((∫ α in preisachUpperSubtriangle I, q α) + θ * ∫ α in preisachMiddleRect I, q α) := by
  have hdiff := upperEnvelopeR0_sub_lowerEnvelopeR0 Rnat Rint hq I
  rw [thetaEnvelopeR0_def,
    show lowerEnvelopeR0 Rnat Rint q I =
      upperEnvelopeR0 Rnat Rint q I - (Rnat - Rint) * ∫ α in preisachMiddleRect I, q α
      by linarith [hdiff],
    upperEnvelopeR0_def]
  ring

theorem upperEnvelopeR0_of_nonpos (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) {I : ℝ} (hI : I ≤ 0) :
    upperEnvelopeR0 Rnat Rint q I = Rnat := by
  have hemp : preisachUpperSubtriangle I = ∅ := by
    ext α; simp only [mem_preisachUpperSubtriangle, mem_preisachTriangle, Set.mem_empty_iff_false,
      iff_false, not_and]; intro hα hle; linarith [hα.1, hα.2.1]
  simp [upperEnvelopeR0, hemp]

theorem lowerEnvelopeR0_of_nonpos (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {I : ℝ} (hI : I ≤ 0) :
    lowerEnvelopeR0 Rnat Rint q I = Rnat := by
  have heq : preisachLowerSubtriangle I = preisachTriangle := by
    ext α; simp only [mem_preisachLowerSubtriangle, mem_preisachTriangle]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hI.trans h.1⟩⟩
  rw [lowerEnvelopeR0_def, heq, hq.2.2.2]; ring

theorem upperEnvelopeR0_of_one_le (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {I : ℝ} (hI : 1 ≤ I) :
    upperEnvelopeR0 Rnat Rint q I = Rint := by
  have heq : preisachUpperSubtriangle I = preisachTriangle := by
    ext α; simp only [mem_preisachUpperSubtriangle, mem_preisachTriangle]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.2.trans hI⟩⟩
  rw [upperEnvelopeR0_def, heq, hq.2.2.2]; ring

theorem lowerEnvelopeR0_of_one_le (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) {I : ℝ} (hI : 1 ≤ I) :
    lowerEnvelopeR0 Rnat Rint q I = Rint := by
  have hemp : preisachLowerSubtriangle I = ∅ := by
    ext α; simp only [mem_preisachLowerSubtriangle, mem_preisachTriangle, Set.mem_empty_iff_false,
      iff_false, not_and]; intro hα hge; linarith [hα.2.1, hα.2.2]
  simp [lowerEnvelopeR0, hemp]

@[simp, grind =]
theorem upperEnvelopeR0_zero (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) :
    upperEnvelopeR0 Rnat Rint q 0 = Rnat :=
  upperEnvelopeR0_of_nonpos Rnat Rint q le_rfl

theorem lowerEnvelopeR0_zero (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    lowerEnvelopeR0 Rnat Rint q 0 = Rnat :=
  lowerEnvelopeR0_of_nonpos Rnat Rint hq le_rfl

theorem upperEnvelopeR0_one (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    upperEnvelopeR0 Rnat Rint q 1 = Rint :=
  upperEnvelopeR0_of_one_le Rnat Rint hq le_rfl

@[simp, grind =]
theorem lowerEnvelopeR0_one (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) :
    lowerEnvelopeR0 Rnat Rint q 1 = Rint :=
  lowerEnvelopeR0_of_one_le Rnat Rint q le_rfl

/-- Iterated interval-integral representation of `R̂⁰(I)` on `[0, 1]`. -/
theorem upperEnvelopeR0_eq_iteratedIntegral (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {I : ℝ} (hI : I ∈ Set.Icc (0 : ℝ) 1) :
    upperEnvelopeR0 Rnat Rint q I =
      Rnat - (Rnat - Rint) * ∫ y in (0 : ℝ)..I, ∫ x in (0 : ℝ)..y, q (x, y) := by
  rw [upperEnvelopeR0_def]
  congr 2
  let S := preisachUpperSubtriangle I
  have hS : MeasurableSet S := measurableSet_preisachUpperSubtriangle I
  have hint : Integrable (S.indicator q) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff hS).mpr (hq.integrableOn.mono_set (preisachUpperSubtriangle_subset I))
  rw [← MeasureTheory.integral_indicator hS, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ hint]
  have hind_y : ∀ y : ℝ, (∫ x : ℝ, S.indicator q (x, y)) =
      (Set.Ioc (0 : ℝ) I).indicator (fun y ↦ ∫ x in (0 : ℝ)..y, q (x, y)) y := by
    intro y
    by_cases hy : y ∈ Set.Ioc (0 : ℝ) I
    · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le hy.1.le,
        ← MeasureTheory.integral_Ico_eq_integral_Ioc, ← MeasureTheory.integral_indicator
        measurableSet_Ico]
      congr 1; ext x
      by_cases hx : x ∈ Set.Ico (0 : ℝ) y
      · have hm : (x, y) ∈ S := ⟨⟨hx.1, hx.2, hy.2.trans hI.2⟩, hy.2⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx]
      · have hnm : (x, y) ∉ S := fun hm ↦ hx ⟨hm.1.1, hm.1.2.1⟩
        rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem hy]
      have h0 : ∀ x : ℝ, S.indicator q (x, y) = 0 := fun x ↦
        Set.indicator_of_notMem (fun (hm : (x, y) ∈ S) ↦
          hy ⟨lt_of_le_of_lt hm.1.1 hm.1.2.1, hm.2⟩) q
      simp [h0]
  simp_rw [hind_y]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hI.1]

/-- Iterated interval-integral representation of `R̂¹(I)` on `[0, 1]`. -/
theorem lowerEnvelopeR0_eq_iteratedIntegral (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {I : ℝ} (hI : I ∈ Set.Icc (0 : ℝ) 1) :
    lowerEnvelopeR0 Rnat Rint q I =
      Rint + (Rnat - Rint) * ∫ y in I..1, ∫ x in I..y, q (x, y) := by
  rw [lowerEnvelopeR0_def]
  congr 2
  let S := preisachLowerSubtriangle I
  have hS : MeasurableSet S := measurableSet_preisachLowerSubtriangle I
  have hint : Integrable (S.indicator q) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff hS).mpr (hq.integrableOn.mono_set (preisachLowerSubtriangle_subset I))
  rw [← MeasureTheory.integral_indicator hS, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ hint]
  have hind_y : ∀ y : ℝ, (∫ x : ℝ, S.indicator q (x, y)) =
      (Set.Ioc I 1).indicator (fun y ↦ ∫ x in I..y, q (x, y)) y := by
    intro y
    by_cases hy : y ∈ Set.Ioc I 1
    · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le hy.1.le,
        ← MeasureTheory.integral_Ico_eq_integral_Ioc, ← MeasureTheory.integral_indicator
        measurableSet_Ico]
      congr 1; ext x
      by_cases hx : x ∈ Set.Ico I y
      · have hm : (x, y) ∈ S := ⟨⟨hI.1.trans hx.1, hx.2, hy.2⟩, hx.1⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx]
      · have hnm : (x, y) ∉ S := fun hm ↦ hx ⟨hm.2, hm.1.2.1⟩
        rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem hy]
      have h0 : ∀ x : ℝ, S.indicator q (x, y) = 0 := fun x ↦
        Set.indicator_of_notMem (fun (hm : (x, y) ∈ S) ↦
          hy ⟨lt_of_le_of_lt hm.2 hm.1.2.1, hm.1.2.2⟩) q
      simp [h0]
  simp_rw [hind_y]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hI.2]

/-! ### 2. Regularity, Strict Monotonicity, and Envelope Bounds -/

private lemma integral_pos_of_open_rect_subset {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ preisachTriangle)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hrect : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ S) :
    0 < ∫ α in S, q α := by
  have hnn : 0 ≤ᵐ[volume.restrict S] q :=
    (ae_restrict_mem hS_meas).mono fun α hα ↦ (hq.2.1 α (hS_sub hα)).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn (hq.integrableOn.mono_set hS_sub)]
  have hsupp : Function.support q ∩ S = S :=
    Set.inter_eq_right.mpr fun α hα ↦ (hq.2.1 α (hS_sub hα)).ne'
  rw [hsupp]
  have hpos : (0 : ENNReal) < volume (Set.Ioo a b ×ˢ Set.Ioo c d) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne'
  exact hpos.trans_le (measure_mono hrect)

theorem setIntegral_preisach_le_mul_volume {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ preisachTriangle) :
    ∫ α in S, q α ≤ preisachSup q * (volume S).toReal := by
  have hint : IntegrableOn q S volume := hq.integrableOn.mono_set hS_sub
  have hfin : volume S < ⊤ := (measure_mono hS_sub).trans_lt volume_preisachTriangle_lt_top
  calc ∫ α in S, q α ≤ ∫ _ in S, preisachSup q := by
        refine MeasureTheory.setIntegral_mono_on hint (integrableOn_const hfin.ne) hS_meas
          fun α hα ↦ hq.le_preisachSup (hS_sub hα)
    _ = preisachSup q * (volume S).toReal := by
        rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]

theorem setIntegral_preisachUpperSubtriangle_nonneg {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (I : ℝ) : 0 ≤ ∫ α in preisachUpperSubtriangle I, q α :=
  MeasureTheory.setIntegral_nonneg (measurableSet_preisachUpperSubtriangle I)
    fun α hα ↦ (hq.2.1 α hα.1).le

theorem setIntegral_preisachLowerSubtriangle_nonneg {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (I : ℝ) : 0 ≤ ∫ α in preisachLowerSubtriangle I, q α :=
  MeasureTheory.setIntegral_nonneg (measurableSet_preisachLowerSubtriangle I)
    fun α hα ↦ (hq.2.1 α hα.1).le

theorem setIntegral_preisachMiddleRect_nonneg {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (I : ℝ) : 0 ≤ ∫ α in preisachMiddleRect I, q α :=
  MeasureTheory.setIntegral_nonneg (measurableSet_preisachMiddleRect I)
    fun α hα ↦ (hq.2.1 α hα.1).le

/-- Quadratic bound near `I = 0`: `∫_{α₂ ≤ I} q(α) dα ≤ preisachSup q * I²` for `0 ≤ I`. -/
theorem setIntegral_preisachUpperSubtriangle_le_sq {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {I : ℝ} (hI : 0 ≤ I) :
    ∫ α in preisachUpperSubtriangle I, q α ≤ preisachSup q * I ^ 2 := by
  have hsub : preisachUpperSubtriangle I ⊆ Set.Icc (0 : ℝ) I ×ˢ Set.Icc (0 : ℝ) I :=
    fun α hα ↦ ⟨⟨hα.1.1, hα.1.2.1.le.trans hα.2⟩, ⟨hα.1.1.trans hα.1.2.1.le, hα.2⟩⟩
  have hvol : (volume (preisachUpperSubtriangle I)).toReal ≤ I ^ 2 := by
    have hfin : volume (Set.Icc (0 : ℝ) I ×ˢ Set.Icc (0 : ℝ) I) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    calc (volume (preisachUpperSubtriangle I)).toReal
        ≤ (volume (Set.Icc (0 : ℝ) I ×ˢ Set.Icc (0 : ℝ) I)).toReal :=
          ENNReal.toReal_mono hfin (measure_mono hsub)
      _ = I ^ 2 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hI]; ring
  exact (setIntegral_preisach_le_mul_volume hq (measurableSet_preisachUpperSubtriangle I)
    (preisachUpperSubtriangle_subset I)).trans
    (mul_le_mul_of_nonneg_left hvol hq.preisachSup_nonneg)

/-- `R̂⁰` is differentiable at `I = 0` with derivative `0` for every bounded measurable density
`q` (`IsPreisachDensity q`). -/
theorem hasDerivAt_upperEnvelopeR0_zero (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) :
    HasDerivAt (upperEnvelopeR0 Rnat Rint q) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hC : 0 < |Rnat - Rint| * preisachSup q + 1 := by positivity [hq.preisachSup_nonneg]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hC)] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  simp only [zero_add, upperEnvelopeR0_zero, smul_zero, sub_zero, Real.norm_eq_abs]
  rcases le_or_gt h 0 with hh0 | hh0
  · rw [upperEnvelopeR0_of_nonpos Rnat Rint q hh0, sub_self, abs_zero]
    exact mul_nonneg hε.le (abs_nonneg h)
  · rw [upperEnvelopeR0_def, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_of_nonneg (setIntegral_preisachUpperSubtriangle_nonneg hq h)]
    calc |Rnat - Rint| * ∫ α in preisachUpperSubtriangle h, q α
        ≤ |Rnat - Rint| * (preisachSup q * h ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_preisachUpperSubtriangle_le_sq hq hh0.le)
            (abs_nonneg _)
      _ ≤ (|Rnat - Rint| * preisachSup q + 1) * |h| * |h| := by
          rw [abs_of_pos hh0]; nlinarith [hq.preisachSup_nonneg, abs_nonneg (Rnat - Rint)]
      _ ≤ ε * |h| := by
          have hlt : (|Rnat - Rint| * preisachSup q + 1) * |h| < ε :=
            (lt_div_iff₀' hC).mp hh
          exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg h)

/-- Global Lipschitz bound for `R̂⁰` on `ℝ`. -/
theorem abs_upperEnvelopeR0_sub_le (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (I₁ I₂ : ℝ) :
    |upperEnvelopeR0 Rnat Rint q I₁ - upperEnvelopeR0 Rnat Rint q I₂| ≤
      |Rnat - Rint| * preisachSup q * |I₁ - I₂| := by
  wlog hle : I₁ ≤ I₂ generalizing I₁ I₂
  · rw [abs_sub_comm, abs_sub_comm I₁ I₂]; exact this I₂ I₁ (le_of_not_ge hle)
  have hsub_u : preisachUpperSubtriangle I₁ ⊆ preisachUpperSubtriangle I₂ :=
    fun α hα ↦ ⟨hα.1, hα.2.trans hle⟩
  let D : Set (ℝ × ℝ) := {α ∈ preisachTriangle | I₁ < α.2 ∧ α.2 ≤ I₂}
  have hD_meas : MeasurableSet D :=
    measurableSet_preisachTriangle.inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hD_sub : D ⊆ preisachTriangle := fun _ h ↦ h.1
  have hunion : preisachUpperSubtriangle I₁ ∪ D = preisachUpperSubtriangle I₂ := by
    ext α; simp only [Set.mem_union, mem_preisachUpperSubtriangle, D, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ hsub_u h1) (fun h2 ↦ ⟨h2.1, h2.2.2⟩),
      fun ⟨hα, h2⟩ ↦ (le_or_gt α.2 I₁).elim (fun h1 ↦ Or.inl ⟨hα, h1⟩)
        (fun h1 ↦ Or.inr ⟨hα, h1, h2⟩)⟩
  have hdisj : Disjoint (preisachUpperSubtriangle I₁) D :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1
  have hint_diff : (∫ α in preisachUpperSubtriangle I₂, q α) -
      (∫ α in preisachUpperSubtriangle I₁, q α) = ∫ α in D, q α := by
    rw [← hunion, MeasureTheory.setIntegral_union hdisj hD_meas
      (hq.integrableOn.mono_set (preisachUpperSubtriangle_subset I₁))
      (hq.integrableOn.mono_set hD_sub)]
    ring
  have hD_box : D ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioc I₁ I₂ :=
    fun α hα ↦ ⟨⟨hα.1.1, hα.1.2.1.le.trans hα.1.2.2⟩, ⟨hα.2.1, hα.2.2⟩⟩
  have hD_vol : (volume D).toReal ≤ I₂ - I₁ := by
    have hfin : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioc I₁ I₂) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    calc (volume D).toReal ≤ (volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioc I₁ I₂)).toReal :=
          ENNReal.toReal_mono hfin (measure_mono hD_box)
      _ = I₂ - I₁ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc,
            sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, one_mul,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have hD_nn : 0 ≤ ∫ α in D, q α :=
    MeasureTheory.setIntegral_nonneg hD_meas fun α hα ↦ (hq.2.1 α hα.1).le
  have hD_le : ∫ α in D, q α ≤ preisachSup q * (I₂ - I₁) :=
    (setIntegral_preisach_le_mul_volume hq hD_meas hD_sub).trans
      (mul_le_mul_of_nonneg_left hD_vol hq.preisachSup_nonneg)
  have h1 : upperEnvelopeR0 Rnat Rint q I₁ - upperEnvelopeR0 Rnat Rint q I₂ =
      (Rnat - Rint) * ∫ α in D, q α := by
    rw [upperEnvelopeR0_def, upperEnvelopeR0_def, ← hint_diff]; ring
  rw [h1, abs_mul, abs_of_nonneg hD_nn, abs_sub_comm I₁ I₂, abs_of_nonneg (sub_nonneg.mpr hle),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hD_le (abs_nonneg _)

/-- Global Lipschitz bound for `R̂¹` on `ℝ`. -/
theorem abs_lowerEnvelopeR0_sub_le (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (I₁ I₂ : ℝ) :
    |lowerEnvelopeR0 Rnat Rint q I₁ - lowerEnvelopeR0 Rnat Rint q I₂| ≤
      |Rnat - Rint| * preisachSup q * |I₁ - I₂| := by
  wlog hle : I₁ ≤ I₂ generalizing I₁ I₂
  · rw [abs_sub_comm, abs_sub_comm I₁ I₂]; exact this I₂ I₁ (le_of_not_ge hle)
  have hsub_l : preisachLowerSubtriangle I₂ ⊆ preisachLowerSubtriangle I₁ :=
    fun α hα ↦ ⟨hα.1, hle.trans hα.2⟩
  let D : Set (ℝ × ℝ) := {α ∈ preisachTriangle | I₁ ≤ α.1 ∧ α.1 < I₂}
  have hD_meas : MeasurableSet D :=
    measurableSet_preisachTriangle.inter
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  have hD_sub : D ⊆ preisachTriangle := fun _ h ↦ h.1
  have hunion : preisachLowerSubtriangle I₂ ∪ D = preisachLowerSubtriangle I₁ := by
    ext α; simp only [Set.mem_union, mem_preisachLowerSubtriangle, D, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim (fun h2 ↦ hsub_l h2) (fun hd ↦ ⟨hd.1, hd.2.1⟩),
      fun ⟨hα, h1⟩ ↦ (le_or_gt I₂ α.1).elim (fun h2 ↦ Or.inl ⟨hα, h2⟩)
        (fun h2 ↦ Or.inr ⟨hα, h1, h2⟩)⟩
  have hdisj : Disjoint (preisachLowerSubtriangle I₂) D :=
    Set.disjoint_left.mpr fun _ h2 hd ↦ not_lt_of_ge h2.2 hd.2.2
  have hint_diff : (∫ α in preisachLowerSubtriangle I₁, q α) -
      (∫ α in preisachLowerSubtriangle I₂, q α) = ∫ α in D, q α := by
    rw [← hunion, MeasureTheory.setIntegral_union hdisj hD_meas
      (hq.integrableOn.mono_set (preisachLowerSubtriangle_subset I₂))
      (hq.integrableOn.mono_set hD_sub)]
    ring
  have hD_box : D ⊆ Set.Ico I₁ I₂ ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun α hα ↦ ⟨⟨hα.2.1, hα.2.2⟩, ⟨hα.1.1.trans hα.1.2.1.le, hα.1.2.2⟩⟩
  have hD_vol : (volume D).toReal ≤ I₂ - I₁ := by
    have hfin : volume (Set.Ico I₁ I₂ ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    calc (volume D).toReal ≤ (volume (Set.Ico I₁ I₂ ×ˢ Set.Icc (0 : ℝ) 1)).toReal :=
          ENNReal.toReal_mono hfin (measure_mono hD_box)
      _ = I₂ - I₁ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
            sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, mul_one,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have hD_nn : 0 ≤ ∫ α in D, q α :=
    MeasureTheory.setIntegral_nonneg hD_meas fun α hα ↦ (hq.2.1 α hα.1).le
  have hD_le : ∫ α in D, q α ≤ preisachSup q * (I₂ - I₁) :=
    (setIntegral_preisach_le_mul_volume hq hD_meas hD_sub).trans
      (mul_le_mul_of_nonneg_left hD_vol hq.preisachSup_nonneg)
  have h1 : lowerEnvelopeR0 Rnat Rint q I₁ - lowerEnvelopeR0 Rnat Rint q I₂ =
      (Rnat - Rint) * ∫ α in D, q α := by
    rw [lowerEnvelopeR0_def, lowerEnvelopeR0_def, ← hint_diff]; ring
  rw [h1, abs_mul, abs_of_nonneg hD_nn, abs_sub_comm I₁ I₂, abs_of_nonneg (sub_nonneg.mpr hle),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hD_le (abs_nonneg _)

theorem continuous_upperEnvelopeR0 (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    Continuous (upperEnvelopeR0 Rnat Rint q) := by
  rw [Metric.continuous_iff]; intro x ε hε
  let L := |Rnat - Rint| * preisachSup q + 1
  have hL : 0 < L := by dsimp [L]; positivity [hq.preisachSup_nonneg]
  refine ⟨ε / L, div_pos hε hL, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |upperEnvelopeR0 Rnat Rint q y - upperEnvelopeR0 Rnat Rint q x|
      ≤ |Rnat - Rint| * preisachSup q * |y - x| := abs_upperEnvelopeR0_sub_le Rnat Rint hq y x
    _ ≤ L * |y - x| := by dsimp [L]; nlinarith [abs_nonneg (y - x)]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

theorem continuous_lowerEnvelopeR0 (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    Continuous (lowerEnvelopeR0 Rnat Rint q) := by
  rw [Metric.continuous_iff]; intro x ε hε
  let L := |Rnat - Rint| * preisachSup q + 1
  have hL : 0 < L := by dsimp [L]; positivity [hq.preisachSup_nonneg]
  refine ⟨ε / L, div_pos hε hL, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |lowerEnvelopeR0 Rnat Rint q y - lowerEnvelopeR0 Rnat Rint q x|
      ≤ |Rnat - Rint| * preisachSup q * |y - x| := abs_lowerEnvelopeR0_sub_le Rnat Rint hq y x
    _ ≤ L * |y - x| := by dsimp [L]; nlinarith [abs_nonneg (y - x)]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

theorem continuous_thetaEnvelopeR0 (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    Continuous (fun p : ℝ × ℝ ↦ thetaEnvelopeR0 Rnat Rint q p.1 p.2) :=
  (continuous_fst.mul ((continuous_lowerEnvelopeR0 Rnat Rint hq).comp continuous_snd)).add
    ((continuous_const.sub continuous_fst).mul
      ((continuous_upperEnvelopeR0 Rnat Rint hq).comp continuous_snd))

/-- `R̂⁰` is nonincreasing on all of `ℝ`. -/
theorem antitone_upperEnvelopeR0 {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) :
    Antitone (upperEnvelopeR0 Rnat Rint q) := by
  intro I₁ I₂ hle
  rw [upperEnvelopeR0_def, upperEnvelopeR0_def]
  have hmono : ∫ α in preisachUpperSubtriangle I₁, q α ≤
      ∫ α in preisachUpperSubtriangle I₂, q α :=
    MeasureTheory.setIntegral_mono_set
      (hq.integrableOn.mono_set (preisachUpperSubtriangle_subset I₂))
      ((ae_restrict_mem (measurableSet_preisachUpperSubtriangle I₂)).mono
        fun α hα ↦ (hq.2.1 α hα.1).le)
      (Eventually.of_forall fun α hα ↦ ⟨hα.1, hα.2.trans hle⟩)
  nlinarith

/-- `R̂¹` is nonincreasing on all of `ℝ`. -/
theorem antitone_lowerEnvelopeR0 {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) :
    Antitone (lowerEnvelopeR0 Rnat Rint q) := by
  intro I₁ I₂ hle
  rw [lowerEnvelopeR0_def, lowerEnvelopeR0_def]
  have hmono : ∫ α in preisachLowerSubtriangle I₂, q α ≤
      ∫ α in preisachLowerSubtriangle I₁, q α :=
    MeasureTheory.setIntegral_mono_set
      (hq.integrableOn.mono_set (preisachLowerSubtriangle_subset I₁))
      ((ae_restrict_mem (measurableSet_preisachLowerSubtriangle I₁)).mono
        fun α hα ↦ (hq.2.1 α hα.1).le)
      (Eventually.of_forall fun α hα ↦ ⟨hα.1, hle.trans hα.2⟩)
  nlinarith

/-- `R̂⁰` is strictly decreasing on `[0, 1]` when `Rint < Rnat`. -/
theorem strictAntiOn_upperEnvelopeR0 {Rnat Rint : ℝ} (hR : Rint < Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) :
    StrictAntiOn (upperEnvelopeR0 Rnat Rint q) (Set.Icc 0 1) := by
  intro I₁ h₁ I₂ h₂ hlt
  let D : Set (ℝ × ℝ) := {α ∈ preisachTriangle | I₁ < α.2 ∧ α.2 ≤ I₂}
  have hD_meas : MeasurableSet D :=
    measurableSet_preisachTriangle.inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hunion : preisachUpperSubtriangle I₁ ∪ D = preisachUpperSubtriangle I₂ := by
    ext α; simp only [Set.mem_union, mem_preisachUpperSubtriangle, D, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨ha.1, ha.2.trans hlt.le⟩) (fun hb ↦ ⟨hb.1, hb.2.2⟩),
      fun ⟨hα, hle⟩ ↦ (le_or_gt α.2 I₁).elim (fun ha ↦ Or.inl ⟨hα, ha⟩)
        (fun hb ↦ Or.inr ⟨hα, hb, hle⟩)⟩
  have hdisj : Disjoint (preisachUpperSubtriangle I₁) D :=
    Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge ha.2 hb.2.1
  have hpos : 0 < ∫ α in D, q α :=
    integral_pos_of_open_rect_subset hq hD_meas (fun _ h ↦ h.1)
      (a := 0) (b := (I₁ + I₂) / 2) (c := (I₁ + I₂) / 2) (d := I₂)
      (by linarith [h₁.1]) (by linarith)
      (fun α ⟨hx, hy⟩ ↦ ⟨⟨hx.1.le, hx.2.trans hy.1, hy.2.le.trans h₂.2⟩,
        by linarith [hy.1], hy.2.le⟩)
  have hdiff : upperEnvelopeR0 Rnat Rint q I₁ - upperEnvelopeR0 Rnat Rint q I₂ =
      (Rnat - Rint) * ∫ α in D, q α := by
    rw [upperEnvelopeR0_def, upperEnvelopeR0_def, ← hunion,
      MeasureTheory.setIntegral_union hdisj hD_meas
        (hq.integrableOn.mono_set (preisachUpperSubtriangle_subset I₁))
        (hq.integrableOn.mono_set fun _ h ↦ h.1)]
    ring
  linarith [mul_pos (sub_pos.mpr hR) hpos]

/-- `R̂¹` is strictly decreasing on `[0, 1]` when `Rint < Rnat`. -/
theorem strictAntiOn_lowerEnvelopeR0 {Rnat Rint : ℝ} (hR : Rint < Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) :
    StrictAntiOn (lowerEnvelopeR0 Rnat Rint q) (Set.Icc 0 1) := by
  intro I₁ h₁ I₂ h₂ hlt
  let D : Set (ℝ × ℝ) := {α ∈ preisachTriangle | I₁ ≤ α.1 ∧ α.1 < I₂}
  have hD_meas : MeasurableSet D :=
    measurableSet_preisachTriangle.inter
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  have hunion : preisachLowerSubtriangle I₂ ∪ D = preisachLowerSubtriangle I₁ := by
    ext α; simp only [Set.mem_union, mem_preisachLowerSubtriangle, D, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨ha.1, hlt.le.trans ha.2⟩) (fun hb ↦ ⟨hb.1, hb.2.1⟩),
      fun ⟨hα, hge⟩ ↦ (le_or_gt I₂ α.1).elim (fun ha ↦ Or.inl ⟨hα, ha⟩)
        (fun hb ↦ Or.inr ⟨hα, hge, hb⟩)⟩
  have hdisj : Disjoint (preisachLowerSubtriangle I₂) D :=
    Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge ha.2 hb.2.2
  have hpos : 0 < ∫ α in D, q α :=
    integral_pos_of_open_rect_subset hq hD_meas (fun _ h ↦ h.1)
      (a := I₁) (b := (I₁ + I₂) / 2) (c := (I₁ + I₂) / 2) (d := 1)
      (by linarith) (by linarith [h₂.2])
      (fun α ⟨hx, hy⟩ ↦ ⟨⟨h₁.1.trans hx.1.le, hx.2.trans hy.1, hy.2.le⟩,
        hx.1.le, by linarith [hx.2]⟩)
  have hdiff : lowerEnvelopeR0 Rnat Rint q I₁ - lowerEnvelopeR0 Rnat Rint q I₂ =
      (Rnat - Rint) * ∫ α in D, q α := by
    rw [lowerEnvelopeR0_def, lowerEnvelopeR0_def, ← hunion,
      MeasureTheory.setIntegral_union hdisj hD_meas
        (hq.integrableOn.mono_set (preisachLowerSubtriangle_subset I₂))
        (hq.integrableOn.mono_set fun _ h ↦ h.1)]
    ring
  linarith [mul_pos (sub_pos.mpr hR) hpos]

/-- Strict interior envelope ordering `R₀^{int} < R̂¹(I) < R̂⁰(I) < R₀^{nat}` for `I ∈ (0, 1)`. -/
theorem envelopeR0_strict_bounds_on_Ioo {Rnat Rint : ℝ} (hR : Rint < Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {I : ℝ} (hI : I ∈ Set.Ioo 0 1) :
    Rint < lowerEnvelopeR0 Rnat Rint q I ∧
    lowerEnvelopeR0 Rnat Rint q I < upperEnvelopeR0 Rnat Rint q I ∧
    upperEnvelopeR0 Rnat Rint q I < Rnat := by
  have h1 : Rint < lowerEnvelopeR0 Rnat Rint q I := by
    simpa [lowerEnvelopeR0_one] using strictAntiOn_lowerEnvelopeR0 hR hq
      ⟨hI.1.le, hI.2.le⟩ ⟨zero_le_one, le_rfl⟩ hI.2
  have h3 : upperEnvelopeR0 Rnat Rint q I < Rnat := by
    simpa [upperEnvelopeR0_zero] using strictAntiOn_upperEnvelopeR0 hR hq
      ⟨le_rfl, zero_le_one⟩ ⟨hI.1.le, hI.2.le⟩ hI.1
  have hmid_pos : 0 < ∫ α in preisachMiddleRect I, q α :=
    integral_pos_of_open_rect_subset hq (measurableSet_preisachMiddleRect I)
      (preisachMiddleRect_subset I) (a := 0) (b := I) (c := I) (d := 1) hI.1 hI.2
      (fun α ⟨hx, hy⟩ ↦ ⟨⟨hx.1.le, hx.2.trans hy.1, hy.2.le⟩, hx.2, hy.1⟩)
  have h2 : lowerEnvelopeR0 Rnat Rint q I < upperEnvelopeR0 Rnat Rint q I := by
    linarith [upperEnvelopeR0_sub_lowerEnvelopeR0 Rnat Rint hq I,
      mul_pos (sub_pos.mpr hR) hmid_pos]
  exact ⟨h1, h2, h3⟩

theorem envelopeR0_bounds {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (I : ℝ) :
    Rint ≤ lowerEnvelopeR0 Rnat Rint q I ∧
    lowerEnvelopeR0 Rnat Rint q I ≤ upperEnvelopeR0 Rnat Rint q I ∧
    upperEnvelopeR0 Rnat Rint q I ≤ Rnat := by
  have hp := setIntegral_partition_preisachTriangle hq I
  have hu := setIntegral_preisachUpperSubtriangle_nonneg hq I
  have hm := setIntegral_preisachMiddleRect_nonneg hq I
  have hl := setIntegral_preisachLowerSubtriangle_nonneg hq I
  have hdiff := upperEnvelopeR0_sub_lowerEnvelopeR0 Rnat Rint hq I
  refine ⟨?_, ?_, ?_⟩
  · rw [lowerEnvelopeR0_def]; nlinarith
  · nlinarith
  · rw [upperEnvelopeR0_def]; nlinarith

theorem thetaEnvelopeR0_bounds {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (I : ℝ) :
    Rint ≤ thetaEnvelopeR0 Rnat Rint q θ I ∧ thetaEnvelopeR0 Rnat Rint q θ I ≤ Rnat := by
  have hb := envelopeR0_bounds hR hq I
  rw [thetaEnvelopeR0_def]
  exact ⟨by nlinarith [hθ.1, hθ.2, hb.1, hb.2.1], by nlinarith [hθ.1, hθ.2, hb.2.1, hb.2.2]⟩

theorem strictAntiOn_thetaEnvelopeR0_I {Rnat Rint : ℝ} (hR : Rint < Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    StrictAntiOn (thetaEnvelopeR0 Rnat Rint q θ) (Set.Icc 0 1) := by
  intro I₁ h₁ I₂ h₂ hlt
  have hu := strictAntiOn_upperEnvelopeR0 hR hq h₁ h₂ hlt
  have hl := strictAntiOn_lowerEnvelopeR0 hR hq h₁ h₂ hlt
  rw [thetaEnvelopeR0_def, thetaEnvelopeR0_def]
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · simp [hu]
  · have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    nlinarith

theorem strictAntiOn_thetaEnvelopeR0_theta {Rnat Rint : ℝ} (hR : Rint < Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {I : ℝ} (hI : I ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun θ ↦ thetaEnvelopeR0 Rnat Rint q θ I) Set.univ := by
  intro θ₁ _ θ₂ _ hlt
  have hb := (envelopeR0_strict_bounds_on_Ioo hR hq hI).2.1
  dsimp only
  rw [thetaEnvelopeR0_def, thetaEnvelopeR0_def]
  nlinarith


end Papers.arxiv_2103_07989

end
