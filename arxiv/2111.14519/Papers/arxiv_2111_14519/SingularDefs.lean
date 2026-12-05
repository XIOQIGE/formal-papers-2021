module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marta Kossaczká and Luděk Zajíček, "On the set of points
at which an increasing continuous singular function has a nonzero finite
derivative", arXiv:2111.14519 (2021-11-29), https://arxiv.org/abs/2111.14519.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Singular Functions on Real Intervals

Defines continuous singular functions on a real interval `I : Set ℝ` and establishes their basic
calculus, affine-invariance, and interval-endpoint derivative APIs, together with a concrete
instantiation on the Cantor–Lebesgue function `TauCeti.cantorFunction`.

## Main declarations

* `IsSingularOn`: predicate stating that `f : ℝ → ℝ` is continuous on `I`, nonconstant on `I`,
  and has derivative `0` within `I` Lebesgue-almost everywhere on `I`.
* `isSingularOn_def`, `isSingularOn_iff`: definitional and `@[simp, grind =]`
  characterizations of `IsSingularOn`.
* `IsSingularOn.continuousOn`, `IsSingularOn.nonconstant`,
  `IsSingularOn.ae_hasDerivWithinAt_zero`: projection lemmas for `IsSingularOn`.
* `IsSingularOn.congr`, `IsSingularOn.const_mul`, `IsSingularOn.mul_const`,
  `IsSingularOn.neg`, `IsSingularOn.add_const`, `IsSingularOn.const_add`,
  `IsSingularOn.sub_const`, `IsSingularOn.const_sub`: congruence and nonzero-affine
  invariance of singularity.
* `hasDerivWithinAt_Icc_iff_hasDerivAt`: interior points of a closed interval `Set.Icc a b`
  have the same derivative within `Set.Icc a b` as unrestricted derivative.
* `hasDerivWithinAt_Icc_left_iff`: at the left endpoint `a` of `Set.Icc a b` (`a < b`), the
  derivative within `Set.Icc a b` coincides with the right-hand derivative within `Set.Ici a`.
* `hasDerivWithinAt_Icc_right_iff`: at the right endpoint `b` of `Set.Icc a b` (`a < b`), the
  derivative within `Set.Icc a b` coincides with the left-hand derivative within `Set.Iic b`.
* `isSingularOn_Icc_iff_ae_hasDerivAt`, `IsSingularOn.ae_hasDerivAt_Ioo`:
  characterization and interior almost-everywhere derivative extraction on a nondegenerate closed
  interval `Set.Icc a b` (`a < b`).
* `isSingularOn_cantorFunction`: verification that `TauCeti.cantorFunction` satisfies
  `IsSingularOn _ (Set.Icc 0 1)`.

## Source correspondence

Formalization of the definitions and standing conventions from
`main.tex` (`arXiv:2111.14519`, 2021-11-29):

* Section 1 (`Introduction`, lines 126–133): definition of a singular function as a continuous
  nonconstant function with zero derivative almost everywhere (`IsSingularOn`).
* Section 2 (`\begin{notation}`, lines 153–157): Lebesgue measure on `ℝ` (`MeasureTheory.volume`),
  continuity and nonconstancy conventions, and limits/derivatives computed with respect to the
  domain interval `I` (`hasDerivWithinAt_Icc_iff_hasDerivAt`,
  `hasDerivWithinAt_Icc_left_iff`, `hasDerivWithinAt_Icc_right_iff`,
  `isSingularOn_Icc_iff_ae_hasDerivAt`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_14519

open MeasureTheory Set

/-- A function `f : ℝ → ℝ` is *singular* on a set (typically an interval) `I : Set ℝ` if `f` is
continuous on `I`, nonconstant on `I`, and has derivative `0` within `I` almost everywhere on `I`
with respect to Lebesgue measure. -/
def IsSingularOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn f I ∧ (∃ x ∈ I, ∃ y ∈ I, f x ≠ f y) ∧
    ∀ᵐ x ∂(MeasureTheory.volume.restrict I), HasDerivWithinAt f 0 I x

/-- Definitional expansion of `IsSingularOn`. -/
theorem isSingularOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsSingularOn f I =
      (ContinuousOn f I ∧ (∃ x ∈ I, ∃ y ∈ I, f x ≠ f y) ∧
        ∀ᵐ x ∂(MeasureTheory.volume.restrict I), HasDerivWithinAt f 0 I x) :=
  rfl

/-- Unfolding equivalence for `IsSingularOn`. -/
@[simp, grind =]
theorem isSingularOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsSingularOn f I ↔
      ContinuousOn f I ∧ (∃ x ∈ I, ∃ y ∈ I, f x ≠ f y) ∧
        ∀ᵐ x ∂(MeasureTheory.volume.restrict I), HasDerivWithinAt f 0 I x :=
  Iff.rfl

/-- A singular function on `I` is continuous on `I`. -/
theorem IsSingularOn.continuousOn {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) :
    ContinuousOn f I :=
  hf.1

/-- A singular function on `I` is nonconstant on `I`. -/
theorem IsSingularOn.nonconstant {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) :
    ∃ x ∈ I, ∃ y ∈ I, f x ≠ f y :=
  hf.2.1

/-- A singular function on `I` has derivative `0` within `I` Lebesgue-almost everywhere on `I`. -/
theorem IsSingularOn.ae_hasDerivWithinAt_zero {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict I), HasDerivWithinAt f 0 I x :=
  hf.2.2

/-- Singularity is preserved under agreement `Set.EqOn f g I` on a null-measurable set `I`. -/
theorem IsSingularOn.congr {f g : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I)
    (hfg : Set.EqOn f g I)
    (hI : MeasureTheory.NullMeasurableSet I MeasureTheory.volume := by measurability) :
    IsSingularOn g I := by
  refine ⟨hf.continuousOn.congr hfg.symm, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hf.nonconstant
    exact ⟨x, hx, y, hy, by rwa [← hfg hx, ← hfg hy]⟩
  · filter_upwards [hf.ae_hasDerivWithinAt_zero, ae_restrict_mem₀ hI] with x hx hxI
    exact hx.congr (fun y hy ↦ (hfg hy).symm) (hfg hxI).symm

/-- Multiplying a singular function on `I` by a nonzero constant `c ≠ 0` preserves singularity. -/
theorem IsSingularOn.const_mul {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I)
    {c : ℝ} (hc : c ≠ 0) :
    IsSingularOn (fun x ↦ c * f x) I := by
  refine ⟨continuousOn_const.mul hf.continuousOn, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hf.nonconstant
    exact ⟨x, hx, y, hy, fun h ↦ hxy (mul_left_cancel₀ hc h)⟩
  · filter_upwards [hf.ae_hasDerivWithinAt_zero] with x hx
    simpa only [mul_zero] using hx.const_mul c

/-- Multiplying a singular function on `I` on the right by a nonzero constant `c ≠ 0` preserves
singularity. -/
theorem IsSingularOn.mul_const {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I)
    {c : ℝ} (hc : c ≠ 0) :
    IsSingularOn (fun x ↦ f x * c) I := by
  simpa only [mul_comm] using hf.const_mul hc

/-- Negating a singular function on `I` preserves singularity. -/
theorem IsSingularOn.neg {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) :
    IsSingularOn (fun x ↦ -f x) I := by
  simpa only [neg_one_mul] using hf.const_mul (neg_ne_zero.mpr one_ne_zero)

/-- Adding a constant on the right to a singular function on `I` preserves singularity. -/
theorem IsSingularOn.add_const {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) (c : ℝ) :
    IsSingularOn (fun x ↦ f x + c) I := by
  refine ⟨hf.continuousOn.add continuousOn_const, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hf.nonconstant
    exact ⟨x, hx, y, hy, fun h ↦ hxy (add_right_cancel h)⟩
  · filter_upwards [hf.ae_hasDerivWithinAt_zero] with x hx
    exact hx.add_const c

/-- Adding a constant on the left to a singular function on `I` preserves singularity. -/
theorem IsSingularOn.const_add {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) (c : ℝ) :
    IsSingularOn (fun x ↦ c + f x) I := by
  refine ⟨continuousOn_const.add hf.continuousOn, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hf.nonconstant
    exact ⟨x, hx, y, hy, fun h ↦ hxy (add_left_cancel h)⟩
  · filter_upwards [hf.ae_hasDerivWithinAt_zero] with x hx
    exact hx.const_add c

/-- Subtracting a constant from a singular function on `I` preserves singularity. -/
theorem IsSingularOn.sub_const {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) (c : ℝ) :
    IsSingularOn (fun x ↦ f x - c) I := by
  simpa only [sub_eq_add_neg] using hf.add_const (-c)

/-- Subtracting a singular function on `I` from a constant preserves singularity. -/
theorem IsSingularOn.const_sub {f : ℝ → ℝ} {I : Set ℝ} (hf : IsSingularOn f I) (c : ℝ) :
    IsSingularOn (fun x ↦ c - f x) I := by
  simpa only [sub_eq_add_neg] using hf.neg.const_add c

/-- At an interior point `x ∈ Set.Ioo a b`, the derivative within `Set.Icc a b` coincides with the
unrestricted derivative. -/
theorem hasDerivWithinAt_Icc_iff_hasDerivAt {f : ℝ → ℝ} {L a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivWithinAt f L (Set.Icc a b) x ↔ HasDerivAt f L x :=
  ⟨fun h ↦ h.hasDerivAt (Icc_mem_nhds hx.1 hx.2), HasDerivAt.hasDerivWithinAt⟩

/-- At the left endpoint `a` of a nondegenerate closed interval `Set.Icc a b` (`a < b`), the
derivative within `Set.Icc a b` coincides with the right-hand derivative within `Set.Ici a`. -/
theorem hasDerivWithinAt_Icc_left_iff {f : ℝ → ℝ} {L a b : ℝ} (hab : a < b) :
    HasDerivWithinAt f L (Set.Icc a b) a ↔ HasDerivWithinAt f L (Set.Ici a) a :=
  ⟨fun h ↦ h.mono_of_mem_nhdsWithin (nhdsWithin_Icc_eq_nhdsGE hab ▸ self_mem_nhdsWithin),
    fun h ↦ h.mono Icc_subset_Ici_self⟩

/-- At the right endpoint `b` of a nondegenerate closed interval `Set.Icc a b` (`a < b`), the
derivative within `Set.Icc a b` coincides with the left-hand derivative within `Set.Iic b`. -/
theorem hasDerivWithinAt_Icc_right_iff {f : ℝ → ℝ} {L a b : ℝ} (hab : a < b) :
    HasDerivWithinAt f L (Set.Icc a b) b ↔ HasDerivWithinAt f L (Set.Iic b) b :=
  ⟨fun h ↦ h.mono_of_mem_nhdsWithin (nhdsWithin_Icc_eq_nhdsLE hab ▸ self_mem_nhdsWithin),
    fun h ↦ h.mono Icc_subset_Iic_self⟩

/-- On a nondegenerate closed interval `Set.Icc a b` (`a < b`), `IsSingularOn f (Set.Icc a b)`
is equivalent to continuity on `Set.Icc a b`, nonconstancy on `Set.Icc a b`, and having
unrestricted derivative `0` Lebesgue-almost everywhere on `Set.Ioo a b`. -/
theorem isSingularOn_Icc_iff_ae_hasDerivAt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    IsSingularOn f (Set.Icc a b) ↔
      ContinuousOn f (Set.Icc a b) ∧ (∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, f x ≠ f y) ∧
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), HasDerivAt f 0 x := by
  have hIcc : Set.Icc a b = Set.Ioo a b ∪ ({a, b} : Set ℝ) := by
    rw [← Set.insert_right_Ico hab.le, ← Set.insert_left_Ioo hab]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_Ioo]
    tauto
  have hdisj : Disjoint (Set.Ioo a b) ({a, b} : Set ℝ) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro x hx y (rfl | rfl) <;> linarith [hx.1, hx.2]
  have hpair_null : MeasureTheory.volume ({a, b} : Set ℝ) = 0 := by
    rw [Set.insert_eq, MeasureTheory.measure_union_null (by simp) (by simp)]
  have hres :
      MeasureTheory.volume.restrict (Set.Icc a b) =
        MeasureTheory.volume.restrict (Set.Ioo a b) := by
    rw [hIcc, MeasureTheory.Measure.restrict_union hdisj (by measurability),
      MeasureTheory.Measure.restrict_eq_zero.mpr hpair_null, add_zero]
  rw [isSingularOn_iff, hres]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ Filter.eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hasDerivWithinAt_Icc_iff_hasDerivAt hx

/-- A singular function on a nondegenerate closed interval `Set.Icc a b` (`a < b`) has
unrestricted derivative `0` Lebesgue-almost everywhere on `Set.Ioo a b`. -/
theorem IsSingularOn.ae_hasDerivAt_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : IsSingularOn f (Set.Icc a b))
    (hab : a < b) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), HasDerivAt f 0 x :=
  ((isSingularOn_Icc_iff_ae_hasDerivAt hab).mp hf).2.2

/-- The Cantor–Lebesgue function `TauCeti.cantorFunction` is singular on `Set.Icc 0 1`. -/
theorem isSingularOn_cantorFunction : IsSingularOn TauCeti.cantorFunction (Set.Icc 0 1) := by
  refine (isSingularOn_Icc_iff_ae_hasDerivAt zero_lt_one).mpr
    ⟨TauCeti.continuous_cantorFunction.continuousOn, ?_,
      ae_restrict_of_ae TauCeti.ae_hasDerivAt_cantorFunction⟩
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [TauCeti.cantorFunction_zero, TauCeti.cantorFunction_one]
  exact zero_ne_one

end Papers.arxiv_2111_14519
