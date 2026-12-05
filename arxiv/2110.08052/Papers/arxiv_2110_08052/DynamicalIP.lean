module

/- Source paper attribution (adapted work):
   Title: Dynamical IP*-sets in weak rings
   Authors: Pintu Debnath, Sayan Goswami
   Source: arXiv:2110.08052v1 (2021-10-14 LaTeX source), https://arxiv.org/abs/2110.08052v1
   Copyright: Copyright © 2021 Pintu Debnath and Sayan Goswami (retained under CC BY 4.0)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: Adapted from the source preprint as an AI-generated Lean 4 formalization.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Papers.arxiv_2110_08052.SemigroupIP

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Measure-Preserving Semigroup Actions, Dynamical Recurrence, and Dynamical IP*-Sets

This module develops measure-preserving semigroup actions on measurable spaces, Furstenberg–
Katznelson dynamical IP*-recurrence for finite measures, and the dynamical IP*-set predicate with
universe lifting and concrete parity separation witnesses:

1. **Measurable-set criterion and measure-preserving semigroup actions**:
   - `Papers.arxiv_2110_08052.measurePreserving_iff_forall_measurableSet`: equivalence between
     `MeasurePreserving T μ μ` and measurability plus measure preservation of preimages of all
     measurable sets.
   - `Papers.arxiv_2110_08052.IsMeasurePreservingAction` and its additive counterpart
     `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction`: semigroup (resp. additive semigroup)
     actions by measure-preserving measurable self-maps, together with
     `isMeasurePreservingAction_def`, `isMeasurePreservingAction_iff`, `.measurable`,
     `.measure_preimage`, `.comp_apply`, and their `@[to_additive]` counterparts.
2. **Dynamical IP*-recurrence and dynamical IP*-sets**:
   - `Papers.arxiv_2110_08052.IsMeasurePreservingAction.isIPStarSet_recurrence` (`@[to_additive
     IsAddMeasurePreservingAction.isAddIPStarSet_recurrence]`): for any finite measure-preserving
     semigroup action and positive-measure measurable set `A`, the return-time set
     `{s : S | 0 < μ (A ∩ T s ⁻¹' A)}` is an IP*-set (`Papers.arxiv_2110_08052.IsIPStarSet`).
   - `Papers.arxiv_2110_08052.IsDynamicalIPStarSet` (`@[to_additive IsAddDynamicalIPStarSet]`):
     subsets containing the positive-measure return times of a finite measure-preserving action,
     with `_def`, `_iff`, `.mono`, `.isIPStarSet`, and universe lifting `.ulift`.
3. **Concrete parity and positivity witnesses**:
   - `Papers.arxiv_2110_08052.even_isAddDynamicalIPStarSet_int` and
     `Papers.arxiv_2110_08052.even_isAddDynamicalIPStarSet_pnat`: `{n : ℤ | Even n}` and
     `{n : ℕ+ | Even (n : ℕ)}` are additive dynamical IP*-sets at universe `0` via the modular
     shift action on `(ZMod 2, Measure.count)`.
   - `Papers.arxiv_2110_08052.not_isAddDynamicalIPStarSet_pos_int` and
     `Papers.arxiv_2110_08052.not_isAddDynamicalIPStarSet_odd_int`: `{n : ℤ | 0 < n}` and
     `{n : ℤ | ¬ Even n}` fail to be additive dynamical IP*-sets at every universe level.

## Main declarations

- `Papers.arxiv_2110_08052.measurePreserving_iff_forall_measurableSet`
- `Papers.arxiv_2110_08052.IsMeasurePreservingAction`,
  `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction`,
  `Papers.arxiv_2110_08052.isMeasurePreservingAction_def`,
  `Papers.arxiv_2110_08052.isAddMeasurePreservingAction_def`,
  `Papers.arxiv_2110_08052.isMeasurePreservingAction_iff`,
  `Papers.arxiv_2110_08052.isAddMeasurePreservingAction_iff`,
  `Papers.arxiv_2110_08052.IsMeasurePreservingAction.measurable`,
  `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction.measurable`,
  `Papers.arxiv_2110_08052.IsMeasurePreservingAction.measure_preimage`,
  `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction.measure_preimage`,
  `Papers.arxiv_2110_08052.IsMeasurePreservingAction.comp_apply`,
  `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction.comp_apply`
- `Papers.arxiv_2110_08052.IsMeasurePreservingAction.isIPStarSet_recurrence`,
  `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction.isAddIPStarSet_recurrence`
- `Papers.arxiv_2110_08052.IsDynamicalIPStarSet`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet`,
  `Papers.arxiv_2110_08052.isDynamicalIPStarSet_def`,
  `Papers.arxiv_2110_08052.isAddDynamicalIPStarSet_def`,
  `Papers.arxiv_2110_08052.isDynamicalIPStarSet_iff`,
  `Papers.arxiv_2110_08052.isAddDynamicalIPStarSet_iff`,
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.mono`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.mono`,
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.isIPStarSet`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.isAddIPStarSet`,
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.ulift`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.ulift`
- `Papers.arxiv_2110_08052.even_isAddDynamicalIPStarSet_int`,
  `Papers.arxiv_2110_08052.even_isAddDynamicalIPStarSet_pnat`,
  `Papers.arxiv_2110_08052.not_isAddDynamicalIPStarSet_pos_int`,
  `Papers.arxiv_2110_08052.not_isAddDynamicalIPStarSet_odd_int`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.08052v1`, 2021-10-14):
- Def. 1.5 (`main.tex:190-212`): `Papers.arxiv_2110_08052.IsMeasurePreservingAction`,
  `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction`,
  `Papers.arxiv_2110_08052.measurePreserving_iff_forall_measurableSet`.
- Thm. 1.6 (`main.tex:216-221`):
  `Papers.arxiv_2110_08052.IsMeasurePreservingAction.isIPStarSet_recurrence`,
  `Papers.arxiv_2110_08052.IsAddMeasurePreservingAction.isAddIPStarSet_recurrence`.
- Def. 1.7 (`main.tex:225-230`): `Papers.arxiv_2110_08052.IsDynamicalIPStarSet`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace Papers.arxiv_2110_08052

/-! ### 1. Measurable-Set Criterion and Measure-Preserving Semigroup Actions -/

section MeasurePreservingActions

/-- A self-map `T : X → X` is measure-preserving with respect to `μ` if and only if for every
measurable set `B`, `T ⁻¹' B` is measurable and has the same measure `μ (T ⁻¹' B) = μ B`. -/
theorem measurePreserving_iff_forall_measurableSet {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} :
    MeasurePreserving T μ μ ↔
      ∀ B : Set X, MeasurableSet B → MeasurableSet (T ⁻¹' B) ∧ μ (T ⁻¹' B) = μ B := by
  refine ⟨fun h B hB ↦ ⟨h.measurable hB, h.measure_preimage hB.nullMeasurableSet⟩, fun h ↦ ?_⟩
  have hmeas : Measurable T := fun B hB ↦ (h B hB).1
  refine ⟨hmeas, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hmeas hB]
  exact (h B hB).2

/-- An additive semigroup `S` acts by measure-preserving measurable self-maps on `(X, μ)` via
`T : S → X → X` if each `T s` preserves `μ`, `T s ∘ T t = T (s + t)`, and every two-sided
additive identity acts as `id`. -/
structure IsAddMeasurePreservingAction {S X : Type*} [AddSemigroup S] [MeasurableSpace X]
    (T : S → X → X) (μ : Measure X) : Prop where
  /-- Each map `T s` is measure-preserving with respect to `μ`. -/
  measurePreserving : ∀ s : S, MeasurePreserving (T s) μ μ
  /-- Composition law `T s ∘ T t = T (s + t)`. -/
  comp_eq : ∀ s t : S, T s ∘ T t = T (s + t)
  /-- Any two-sided additive identity in `S` acts as the identity map on `X`. -/
  identity_eq : ∀ e : S, (∀ s : S, e + s = s ∧ s + e = s) → T e = id

/-- A semigroup `S` acts by measure-preserving measurable self-maps on `(X, μ)` via
`T : S → X → X` if each `T s` preserves `μ`, `T s ∘ T t = T (s * t)`, and every two-sided
identity acts as `id`. -/
@[to_additive existing IsAddMeasurePreservingAction]
structure IsMeasurePreservingAction {S X : Type*} [Semigroup S] [MeasurableSpace X]
    (T : S → X → X) (μ : Measure X) : Prop where
  /-- Each map `T s` is measure-preserving with respect to `μ`. -/
  measurePreserving : ∀ s : S, MeasurePreserving (T s) μ μ
  /-- Composition law `T s ∘ T t = T (s * t)`. -/
  comp_eq : ∀ s t : S, T s ∘ T t = T (s * t)
  /-- Any two-sided identity in `S` acts as the identity map on `X`. -/
  identity_eq : ∀ e : S, (∀ s : S, e * s = s ∧ s * e = s) → T e = id

/-- Definitional unfolding of `MeasureTheory.IsMeasurePreservingAction`. -/
@[to_additive isAddMeasurePreservingAction_def
/-- Definitional unfolding of `MeasureTheory.IsAddMeasurePreservingAction`. -/]
theorem isMeasurePreservingAction_def {S X : Type*} [Semigroup S] [MeasurableSpace X]
    (T : S → X → X) (μ : Measure X) :
    IsMeasurePreservingAction T μ ↔
      (∀ s : S, MeasurePreserving (T s) μ μ) ∧
      (∀ s t : S, T s ∘ T t = T (s * t)) ∧
      (∀ e : S, (∀ s : S, e * s = s ∧ s * e = s) → T e = id) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Logical characterization of `MeasureTheory.IsMeasurePreservingAction`. -/
@[to_additive (attr := simp, grind =) isAddMeasurePreservingAction_iff
/-- Logical characterization of `MeasureTheory.IsAddMeasurePreservingAction`. -/]
theorem isMeasurePreservingAction_iff {S X : Type*} [Semigroup S] [MeasurableSpace X]
    {T : S → X → X} {μ : Measure X} :
    IsMeasurePreservingAction T μ ↔
      (∀ s : S, MeasurePreserving (T s) μ μ) ∧
      (∀ s t : S, T s ∘ T t = T (s * t)) ∧
      (∀ e : S, (∀ s : S, e * s = s ∧ s * e = s) → T e = id) :=
  isMeasurePreservingAction_def T μ

namespace IsMeasurePreservingAction

/-- Each map `T s` in a measure-preserving semigroup action is measurable. -/
@[to_additive /-- Each map `T s` in an additive measure-preserving semigroup action is
measurable. -/]
theorem measurable {S X : Type*} [Semigroup S] [MeasurableSpace X]
    {T : S → X → X} {μ : Measure X} (hT : IsMeasurePreservingAction T μ) (s : S) :
    Measurable (T s) :=
  (hT.measurePreserving s).measurable

/-- Each map `T s` in a measure-preserving semigroup action preserves the measure of every
null-measurable set. -/
@[to_additive /-- Each map `T s` in an additive measure-preserving semigroup action preserves the
measure of every null-measurable set. -/]
theorem measure_preimage {S X : Type*} [Semigroup S] [MeasurableSpace X]
    {T : S → X → X} {μ : Measure X} (hT : IsMeasurePreservingAction T μ) (s : S)
    {B : Set X} (hB : NullMeasurableSet B μ) : μ (T s ⁻¹' B) = μ B :=
  (hT.measurePreserving s).measure_preimage hB

/-- Pointwise composition law `T s (T t x) = T (s * t) x` for a measure-preserving semigroup
action. -/
@[to_additive /-- Pointwise composition law `T s (T t x) = T (s + t) x` for an additive
measure-preserving semigroup action. -/]
theorem comp_apply {S X : Type*} [Semigroup S] [MeasurableSpace X]
    {T : S → X → X} {μ : Measure X} (hT : IsMeasurePreservingAction T μ) (s t : S) (x : X) :
    T s (T t x) = T (s * t) x :=
  congrFun (hT.comp_eq s t) x

/-! ### 2. Furstenberg–Katznelson Dynamical IP*-Recurrence -/

/-- **Dynamical IP*-recurrence**: for any measure-preserving action `T` of a semigroup `S` on a
finite measure space `(X, μ)` and any measurable set `A` with `0 < μ A`, the positive-measure
return-time set `{s : S | 0 < μ (A ∩ T s ⁻¹' A)}` is an IP*-set in `S`. -/
@[to_additive isAddIPStarSet_recurrence
/-- **Additive dynamical IP*-recurrence**: for any measure-preserving action `T` of an additive
semigroup `S` on a finite measure space `(X, μ)` and any measurable set `A` with `0 < μ A`, the
positive-measure return-time set `{s : S | 0 < μ (A ∩ T s ⁻¹' A)}` is an additive IP*-set in
`S`. -/]
theorem isIPStarSet_recurrence {S X : Type*} [Semigroup S] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : S → X → X} (hT : IsMeasurePreservingAction T μ)
    {A : Set X} (hA_meas : MeasurableSet A) (hA_pos : 0 < μ A) :
    IsIPStarSet {s : S | 0 < μ (A ∩ T s ⁻¹' A)} := by
  classical
  rw [isIPStarSet_iff_forall_fpSet]
  intro x
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hA_pos.ne' (measure_ne_top μ Set.univ)
  let e : Fin N ↪o ℕ+ := ⟨⟨fun i ↦ i.1.succPNat, fun _ _ h ↦
    Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩,
    fun {a b} ↦ by
      change (a.1 + 1 ≤ b.1 + 1) ↔ a ≤ b
      rw [Fin.le_def]; omega⟩
  let z : Fin N → S := fun k ↦
    orderedProd (Finset.univ.filter (k ≤ ·)) ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, le_rfl⟩⟩ (fun i ↦ x (e i))
  let B : Fin N → Set X := fun k ↦ T (z k) ⁻¹' A
  have hB_meas : ∀ k : Fin N, MeasurableSet (B k) :=
    fun k ↦ hA_meas.preimage (hT.measurable (z k))
  have hB_eq : ∀ k : Fin N, μ (B k) = μ A :=
    fun k ↦ hT.measure_preimage (z k) hA_meas.nullMeasurableSet
  have hinter : ∃ i j : Fin N, i ≠ j ∧ 0 < μ (B i ∩ B j) := by
    by_contra! hzero
    have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin N))) (AEDisjoint μ on B) :=
      fun i _ j _ hij ↦ nonpos_iff_eq_zero.mp (hzero i j hij)
    have hsum : (∑ k : Fin N, μ (B k)) ≤ μ Set.univ := by
      rw [← measure_biUnion_finset₀ hdisj fun k _ ↦ (hB_meas k).nullMeasurableSet]
      exact measure_mono (Set.subset_univ _)
    have hsum_eq : (∑ k : Fin N, μ (B k)) = (N : ℝ≥0∞) * μ A := by
      simp [hB_eq, Finset.sum_const, nsmul_eq_mul]
    exact not_lt_of_ge (hsum_eq ▸ hsum) hN
  obtain ⟨i, j, hij, hij_pos⟩ := hinter
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (by rwa [Set.inter_comm]) (hij.lt_or_gt.resolve_left hlt)
  let F_mid : Finset (Fin N) := Finset.univ.filter (fun t ↦ i ≤ t ∧ t < j)
  have hF_mid : F_mid.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, hlt⟩⟩
  let F_j : Finset (Fin N) := Finset.univ.filter (j ≤ ·)
  have hF_j : F_j.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
  let F_i : Finset (Fin N) := Finset.univ.filter (i ≤ ·)
  have hF_union : F_i = F_mid ∪ F_j := by
    ext t; simp only [F_i, F_mid, F_j, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hit ↦ by
        by_cases htj : t < j
        · exact Or.inl ⟨hit, htj⟩
        · exact Or.inr (not_lt.mp htj),
      fun h ↦ h.elim And.left (le_trans hlt.le)⟩
  have hF_lt : ∀ a ∈ F_mid, ∀ b ∈ F_j, a < b := fun a ha b hb ↦
    lt_of_lt_of_le (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2
  let s : S := orderedProd (F_mid.map e.toEmbedding) hF_mid.map x
  have hs_fp : s ∈ fpSet x := orderedProd_mem_fpSet x hF_mid.map
  have hz_eq : z i = s * z j := by
    dsimp [z, s]
    have hsplit := orderedProd_union_of_lt hF_mid hF_j hF_lt (fun t ↦ x (e t))
      (hFG := by rw [← hF_union]; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩)
    have hcongr : orderedProd F_i
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun t ↦ x (e t)) =
        orderedProd (F_mid ∪ F_j)
          (by rw [← hF_union]; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩)
          (fun t ↦ x (e t)) := by
      congr 1
    rw [hcongr, hsplit, orderedProd_map F_mid hF_mid e x]
    rfl
  have hpre_eq : B j ∩ B i = T (z j) ⁻¹' (A ∩ T s ⁻¹' A) := by
    dsimp [B]
    rw [hz_eq, ← hT.comp_eq s (z j), Set.preimage_comp, ← Set.preimage_inter]
  have hmeas_inter : MeasurableSet (A ∩ T s ⁻¹' A) :=
    hA_meas.inter (hA_meas.preimage (hT.measurable s))
  have hpos_s : 0 < μ (A ∩ T s ⁻¹' A) := by
    rw [← hT.measure_preimage (z j) hmeas_inter.nullMeasurableSet, ← hpre_eq]
    rwa [Set.inter_comm]
  exact ⟨s, hpos_s, hs_fp⟩

end IsMeasurePreservingAction

end MeasurePreservingActions

/-! ### 3. Dynamical IP*-Sets -/

section DynamicalIPStarSets

universe u in
/-- A subset `C ⊆ S` of a semigroup is a *dynamical IP*-set* (at universe level `u`) if there
exist a finite measure-preserving action `(X, μ, T)` of `S` with `X : Type u` and a measurable
set `A ⊆ X` of positive measure such that `{s : S | 0 < μ (A ∩ T s ⁻¹' A)} ⊆ C`. -/
@[to_additive IsAddDynamicalIPStarSet
/-- A subset `C ⊆ S` of an additive semigroup is an *additive dynamical IP*-set* (at universe level
`u`) if there exist a finite measure-preserving action `(X, μ, T)` of `S` with `X : Type u` and
a measurable set `A ⊆ X` of positive measure such that `{s : S | 0 < μ (A ∩ T s ⁻¹' A)} ⊆ C`. -/]
def IsDynamicalIPStarSet {S : Type*} [Semigroup S] (C : Set S) : Prop :=
  ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsFiniteMeasure μ)
    (T : S → X → X) (A : Set X),
    IsMeasurePreservingAction T μ ∧ MeasurableSet A ∧ 0 < μ A ∧
      {s : S | 0 < μ (A ∩ T s ⁻¹' A)} ⊆ C

universe u in
/-- Definitional unfolding of `MeasureTheory.IsDynamicalIPStarSet`. -/
@[to_additive isAddDynamicalIPStarSet_def
/-- Definitional unfolding of `MeasureTheory.IsAddDynamicalIPStarSet`. -/]
theorem isDynamicalIPStarSet_def {S : Type*} [Semigroup S] (C : Set S) :
    IsDynamicalIPStarSet.{u} C =
      (∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsFiniteMeasure μ)
        (T : S → X → X) (A : Set X),
        IsMeasurePreservingAction T μ ∧ MeasurableSet A ∧ 0 < μ A ∧
          {s : S | 0 < μ (A ∩ T s ⁻¹' A)} ⊆ C) := rfl

universe u in
/-- Characterization of `MeasureTheory.IsDynamicalIPStarSet`. -/
@[to_additive (attr := simp, grind =) isAddDynamicalIPStarSet_iff
/-- Characterization of `MeasureTheory.IsAddDynamicalIPStarSet`. -/]
theorem isDynamicalIPStarSet_iff {S : Type*} [Semigroup S] {C : Set S} :
    IsDynamicalIPStarSet.{u} C ↔
      ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsFiniteMeasure μ)
        (T : S → X → X) (A : Set X),
        IsMeasurePreservingAction T μ ∧ MeasurableSet A ∧ 0 < μ A ∧
          {s : S | 0 < μ (A ∩ T s ⁻¹' A)} ⊆ C := Iff.rfl

namespace IsDynamicalIPStarSet

/-- Upward monotonicity of `MeasureTheory.IsDynamicalIPStarSet`. -/
@[to_additive /-- Upward monotonicity of `MeasureTheory.IsAddDynamicalIPStarSet`. -/]
theorem mono.{u, v} {S : Type v} [Semigroup S] {C D : Set S}
    (hC : IsDynamicalIPStarSet.{u} C) (hCD : C ⊆ D) : IsDynamicalIPStarSet.{u} D := by
  obtain ⟨X, mX, μ, hμ, T, A, hT, hA_meas, hA_pos, hsub⟩ := hC
  exact ⟨X, mX, μ, hμ, T, A, hT, hA_meas, hA_pos, hsub.trans hCD⟩

/-- Every dynamical IP*-set in a semigroup `S` is a combinatorial IP*-set in `S`. -/
@[to_additive isAddIPStarSet
/-- Every additive dynamical IP*-set in an additive semigroup `S` is a combinatorial additive
IP*-set in `S`. -/]
theorem isIPStarSet.{u, v} {S : Type v} [Semigroup S] {C : Set S}
    (hC : IsDynamicalIPStarSet.{u} C) : IsIPStarSet C := by
  obtain ⟨X, mX, μ, hμ, T, A, hT, hA_meas, hA_pos, hsub⟩ := hC
  exact (hT.isIPStarSet_recurrence hA_meas hA_pos).mono hsub

/-- Universe lifting for `MeasureTheory.IsDynamicalIPStarSet` via `ULift` pushforward measure. -/
@[to_additive
/-- Universe lifting for `MeasureTheory.IsAddDynamicalIPStarSet` via `ULift` pushforward
measure. -/]
theorem ulift.{v, u, w} {S : Type w} [Semigroup S] {C : Set S}
    (hC : IsDynamicalIPStarSet.{u} C) : IsDynamicalIPStarSet.{max u v} C := by
  obtain ⟨X, mX, μ, hμ, T, A, hT, hA_meas, hA_pos, hsub⟩ := hC
  let e : ULift.{v, u} X ≃ᵐ X := MeasurableEquiv.ulift
  let μ' : Measure (ULift.{v, u} X) := μ.map e.symm
  have he_up : MeasurePreserving e.symm μ μ' := e.symm.measurable.measurePreserving μ
  have he_down : MeasurePreserving e μ' μ := MeasurePreserving.symm e.symm he_up
  have hμ' : IsFiniteMeasure μ' :=
    ⟨by change μ' Set.univ < ∞
        rw [← Set.preimage_univ (f := e),
          he_down.measure_preimage MeasurableSet.univ.nullMeasurableSet]
        exact measure_lt_top μ _⟩
  let T' : S → ULift.{v, u} X → ULift.{v, u} X := fun s ↦ e.symm ∘ T s ∘ e
  let A' : Set (ULift.{v, u} X) := e ⁻¹' A
  have hT' : IsMeasurePreservingAction T' μ' :=
    ⟨fun s ↦ he_up.comp ((hT.measurePreserving s).comp he_down),
      fun s t ↦ by funext y; simp [T', hT.comp_apply],
      fun w hw ↦ by funext y; simp [T', hT.identity_eq w hw]⟩
  have hA'_meas : MeasurableSet A' := hA_meas.preimage e.measurable
  have hA'_pos : 0 < μ' A' := by
    rwa [he_down.measure_preimage hA_meas.nullMeasurableSet]
  have hsub' : {s : S | 0 < μ' (A' ∩ T' s ⁻¹' A')} ⊆ C := fun s hs ↦ by
    apply hsub
    have hpre : A' ∩ T' s ⁻¹' A' = e ⁻¹' (A ∩ T s ⁻¹' A) := by
      ext y; simp [A', T', e]
    have hmeas : MeasurableSet (A ∩ T s ⁻¹' A) :=
      hA_meas.inter (hA_meas.preimage (hT.measurable s))
    change 0 < μ (A ∩ T s ⁻¹' A)
    rw [← he_down.measure_preimage hmeas.nullMeasurableSet, ← hpre]
    exact hs
  exact ⟨ULift.{v, u} X, ULift.instMeasurableSpace, μ', hμ', T', A', hT', hA'_meas, hA'_pos, hsub'⟩

end IsDynamicalIPStarSet

end DynamicalIPStarSets

/-! ### 4. Concrete Witnesses and Non-Examples -/

section Witnesses

private lemma zmod2_addRight_measurePreserving (c : ZMod 2) :
    @MeasurePreserving (ZMod 2) (ZMod 2) ⊤ ⊤ (fun x : ZMod 2 ↦ x + c)
      (@Measure.count (ZMod 2) ⊤) (@Measure.count (ZMod 2) ⊤) := by
  rw [@measurePreserving_iff_forall_measurableSet (ZMod 2) ⊤]
  intro B _
  refine ⟨trivial, ?_⟩
  have himg : (fun x : ZMod 2 ↦ x + c) ⁻¹' B = (fun x : ZMod 2 ↦ x - c) '' B := by
    ext x
    exact ⟨fun hx ↦ ⟨x + c, hx, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [himg]
  exact Measure.count_injective_image' (fun x y h ↦ by simpa using h) trivial trivial

private lemma isAddDynamicalIPStarSet_zmod2 {S : Type*} [AddSemigroup S] (f : S → ZMod 2)
    (hf_add : ∀ s t : S, f (s + t) = f s + f t)
    (hf_id : ∀ e : S, (∀ s : S, e + s = s ∧ s + e = s) → f e = 0)
    {C : Set S} (hf_sub : ∀ s : S, f s = 0 → s ∈ C) :
    IsAddDynamicalIPStarSet.{0} C := by
  let mX : MeasurableSpace (ZMod 2) := ⊤
  let μ : Measure (ZMod 2) := @Measure.count (ZMod 2) mX
  have hμ : IsFiniteMeasure μ := @Measure.count.isFiniteMeasure (ZMod 2) mX _
  let T : S → ZMod 2 → ZMod 2 := fun s x ↦ x + f s
  have hT : @IsAddMeasurePreservingAction S (ZMod 2) _ mX T μ :=
    ⟨fun s ↦ zmod2_addRight_measurePreserving (f s),
      fun s t ↦ by funext x; simp [T, hf_add, add_assoc, add_comm (f t) (f s)],
      fun e he ↦ by funext x; simp [T, hf_id e he]⟩
  refine ⟨ZMod 2, mX, μ, hμ, T, {0}, hT, trivial, ?_, fun s hs ↦ ?_⟩
  · change 0 < @Measure.count (ZMod 2) mX {0}
    rw [@Measure.count_singleton' (ZMod 2) mX 0 trivial]
    exact zero_lt_one
  · change 0 < μ ({0} ∩ T s ⁻¹' {0}) at hs
    have hne : ({0} ∩ T s ⁻¹' {0}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hs
    obtain ⟨x, hx0, hxs⟩ := hne
    rw [Set.mem_singleton_iff] at hx0
    rw [Set.mem_preimage, Set.mem_singleton_iff, hx0] at hxs
    dsimp [T] at hxs
    rw [zero_add] at hxs
    exact hf_sub s hxs

/-- The set `{n : ℤ | Even n}` of even integers is an additive dynamical IP*-set in `ℤ` at
universe `0`, witnessed by the shift action on `(ZMod 2, Measure.count)`. -/
theorem even_isAddDynamicalIPStarSet_int :
    IsAddDynamicalIPStarSet.{0} {n : ℤ | Even n} :=
  isAddDynamicalIPStarSet_zmod2 (fun n : ℤ ↦ (n : ZMod 2))
    (fun s t ↦ by push_cast; rfl)
    (fun e he ↦ by
      have he0 : e = 0 := by simpa using (he 0).1
      simp [he0])
    (fun n hn ↦ by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
      exact even_iff_two_dvd.mpr (by simpa using hn))

/-- The set `{n : ℕ+ | Even (n : ℕ)}` of even positive integers is an additive dynamical IP*-set
in `ℕ+` at universe `0`, witnessed by the shift action on `(ZMod 2, Measure.count)`. -/
theorem even_isAddDynamicalIPStarSet_pnat :
    IsAddDynamicalIPStarSet.{0} {n : ℕ+ | Even (n : ℕ)} :=
  isAddDynamicalIPStarSet_zmod2 (fun n : ℕ+ ↦ ((n : ℕ) : ZMod 2))
    (fun s t ↦ by push_cast; rfl)
    (fun e he ↦ by
      exfalso
      have h1 : (e : ℕ) + 1 = 1 := congrArg PNat.val (he 1).1
      have hpos : 0 < (e : ℕ) := e.pos
      omega)
    (fun n hn ↦ ZMod.natCast_eq_zero_iff_even.mp hn)

/-- The set `{n : ℤ | 0 < n}` of positive integers is not an additive dynamical IP*-set in `ℤ` at
any universe level `u`. -/
theorem not_isAddDynamicalIPStarSet_pos_int.{u} :
    ¬ IsAddDynamicalIPStarSet.{u} {n : ℤ | 0 < n} := fun h ↦
  pos_isAddIPSet_not_isAddIPStarSet_int.2 h.isAddIPStarSet

/-- The set `{n : ℤ | ¬ Even n}` of odd integers is not an additive dynamical IP*-set in `ℤ` at any
universe level `u`. -/
theorem not_isAddDynamicalIPStarSet_odd_int.{u} :
    ¬ IsAddDynamicalIPStarSet.{u} {n : ℤ | ¬ Even n} := fun h ↦ by
  have heven : IsAddIPSet {n : ℤ | Even n} :=
    ⟨fun _ ↦ 0, fun z hz ↦ by
      obtain ⟨F, hF, rfl⟩ := mem_fsSet_iff.mp hz
      rw [orderedSum_eq_finset_sum]
      simp⟩
  obtain ⟨z, hz_odd, hz_even⟩ := h.isAddIPStarSet {n : ℤ | Even n} heven
  exact hz_odd hz_even

end Witnesses

end Papers.arxiv_2110_08052

end
