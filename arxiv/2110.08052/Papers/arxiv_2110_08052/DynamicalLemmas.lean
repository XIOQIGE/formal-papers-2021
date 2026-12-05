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

public import Papers.arxiv_2110_08052.DynamicalIP
public import Papers.arxiv_2110_08052.Zigzag

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Semigroup

/-!
# Structural and Combinatorial Lemmas for Dynamical IP*-Sets

Formalization of the structural closure lemmas for dynamical IP*-sets and the multi-sequence
simultaneous sum-subsystem lemma over additive IP*-sets:

1. **Quotient stability inside dynamical IP*-sets**:
   - `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.exists_subset_leftQuotient` and its additive
     counterpart `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.exists_subset_leftAddQuotient`:
     every dynamical IP*-set `B` contains a dynamical IP*-subset `C ⊆ B` whose left quotients
     `leftQuotient t C` at points `t ∈ C` remain dynamical IP*-sets.
2. **Finite intersection closure of dynamical IP*-sets**:
   - `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.univ`,
     `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.inter`,
     `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.biInter_finset`, and their additive
     counterparts `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.univ`,
     `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.inter`,
     `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.biInter_finset`.
3. **Weak-ring multiplicative quotients of additive dynamical IP*-sets**:
   - `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.preimage_of_add_hom`: preimages of additive
     dynamical IP*-sets under additive endomorphisms remain additive dynamical IP*-sets, handling
     any two-sided additive identity via restriction to the fixed-point subspace of `T (φ e)`.
   - `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.leftQuotient`,
     `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.rightQuotient`,
     `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.twoSidedQuotient`, and
     `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.quotients_of_isWeakRing`: closure of
     additive dynamical IP*-sets under left, right, and two-sided multiplicative quotients.
4. **Simultaneous sum subsystems for finitely many sequences**:
   - `Papers.arxiv_2110_08052.exists_sumSubsystem_forall_fsSet_subset`: given an additive IP*-set
     `A` and `l` sequences `x : Fin l → ℕ+ → S`, there exists a single block sequence `H` producing
     simultaneous sum subsystems whose finite-sum sets all lie in `A`.
   - `Papers.arxiv_2110_08052.exists_finset_forall_orderedSum_mem_of_isAddIPStarSet` and
     `Papers.arxiv_2110_08052.exists_finset_gt_forall_orderedSum_mem_of_isAddIPStarSet`:
     single-block and shifted single-block corollaries above any index threshold `p`.

## Main declarations

- `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.exists_subset_leftQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.exists_subset_leftAddQuotient`
- `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.univ`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.univ`,
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.inter`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.inter`,
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.biInter_finset`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.biInter_finset`
- `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.preimage_of_add_hom`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.leftQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.rightQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.twoSidedQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.quotients_of_isWeakRing`
- `Papers.arxiv_2110_08052.exists_sumSubsystem_forall_fsSet_subset`,
  `Papers.arxiv_2110_08052.exists_finset_forall_orderedSum_mem_of_isAddIPStarSet`,
  `Papers.arxiv_2110_08052.exists_finset_gt_forall_orderedSum_mem_of_isAddIPStarSet`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.08052v1`, 2021-10-14):
- Lem. 2.1 (`\label{Lemma 1}`, `main.tex:245-279`):
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.exists_subset_leftQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.exists_subset_leftAddQuotient`.
- Lem. 2.2 (`\label{lemma 2}`, `main.tex:282-306`):
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.univ`,
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.inter`,
  `Papers.arxiv_2110_08052.IsDynamicalIPStarSet.biInter_finset`, and additive counterparts.
- Lem. 2.8 (`main.tex:381-393`):
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.preimage_of_add_hom`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.leftQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.rightQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.twoSidedQuotient`,
  `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.quotients_of_isWeakRing`.
- Lem. 2.9 (`\label{newlem}`, `main.tex:395-406`):
  `Papers.arxiv_2110_08052.exists_sumSubsystem_forall_fsSet_subset`,
  `Papers.arxiv_2110_08052.exists_finset_forall_orderedSum_mem_of_isAddIPStarSet`,
  `Papers.arxiv_2110_08052.exists_finset_gt_forall_orderedSum_mem_of_isAddIPStarSet`.

## Formalization notes

In the proof of Lem. 2.8 at `main.tex:391-392`, when `(S, +)` admits a two-sided identity `e` and
an additive endomorphism `φ` fails to fix `e`, the induced map `T (φ e)` need only be idempotent
rather than `id` on `X`; restricting to the fixed-point subspace `{x | T (φ e) x = x}` with the
pushforward measure under `T (φ e)` verifies the identity-action condition without additional
assumptions on `S` (see `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory Set Function

namespace Papers.arxiv_2110_08052

/-! ### 1. Left-Quotient Subsets and Finite Intersections of Dynamical IP*-Sets -/

namespace IsDynamicalIPStarSet

/-- Every dynamical IP*-set `B` in a semigroup `S` contains a dynamical IP*-subset `C ⊆ B` such
that `Papers.arxiv_2110_08052.leftQuotient t C` is a dynamical IP*-set for every `t ∈ C`. -/
@[to_additive exists_subset_leftAddQuotient
/-- Every additive dynamical IP*-set `B` in an additive semigroup `S` contains an additive
dynamical IP*-subset `C ⊆ B` such that `Papers.arxiv_2110_08052.leftAddQuotient t C` is an
additive dynamical IP*-set for every `t ∈ C`. -/]
theorem exists_subset_leftQuotient.{u, v} {S : Type v} [Semigroup S] {B : Set S}
    (hB : IsDynamicalIPStarSet.{u} B) :
    ∃ C ⊆ B, IsDynamicalIPStarSet.{u} C ∧
      ∀ t ∈ C, IsDynamicalIPStarSet.{u} (Papers.arxiv_2110_08052.leftQuotient t C) := by
  obtain ⟨X, mX, μ, hμ, T, A, hT, hA_meas, hA_pos, hsub⟩ := isDynamicalIPStarSet_iff.mp hB
  let C : Set S := {s : S | 0 < μ (A ∩ T s ⁻¹' A)}
  have hC : IsDynamicalIPStarSet.{u} C :=
    isDynamicalIPStarSet_iff.mpr ⟨X, mX, μ, hμ, T, A, hT, hA_meas, hA_pos, Subset.rfl⟩
  refine ⟨C, hsub, hC, fun t ht ↦ ?_⟩
  let D : Set X := A ∩ T t ⁻¹' A
  have hD_meas : MeasurableSet D := hA_meas.inter (hA_meas.preimage (hT.measurable t))
  refine isDynamicalIPStarSet_iff.mpr ⟨X, mX, μ, hμ, T, D, hT, hD_meas, ht, fun s hs ↦ ?_⟩
  have hsub_D : D ∩ T s ⁻¹' D ⊆ A ∩ T (t * s) ⁻¹' A := by
    intro x ⟨hxA, hxs⟩
    refine ⟨hxA.1, ?_⟩
    change T (t * s) x ∈ A
    rw [← hT.comp_apply t s x]
    exact hxs.2
  exact Papers.arxiv_2110_08052.mem_leftQuotient_iff.mpr (lt_of_lt_of_le hs (measure_mono hsub_D))

/-- The whole semigroup `Set.univ` is a dynamical IP*-set at every universe level `u`. -/
@[to_additive
/-- The whole additive semigroup `Set.univ` is an additive dynamical IP*-set at every universe
level `u`. -/]
theorem univ.{u, v} {S : Type v} [Semigroup S] : IsDynamicalIPStarSet.{u} (Set.univ : Set S) := by
  let X := ULift.{u, 0} Unit
  let mX : MeasurableSpace X := ULift.instMeasurableSpace
  let μ : Measure X := Measure.dirac (ULift.up ())
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_dirac
  let T : S → X → X := fun _ ↦ id
  have hT : IsMeasurePreservingAction T μ :=
    ⟨fun _ ↦ MeasurePreserving.id μ, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact isDynamicalIPStarSet_iff.mpr
    ⟨X, mX, μ, hμ, T, Set.univ, hT, MeasurableSet.univ, by simp [μ], Set.subset_univ _⟩

/-- The intersection of two dynamical IP*-sets is a dynamical IP*-set. -/
@[to_additive
/-- The intersection of two additive dynamical IP*-sets is an additive dynamical IP*-set. -/]
theorem inter.{u, v, w} {S : Type w} [Semigroup S] {A B : Set S}
    (hA : IsDynamicalIPStarSet.{u} A) (hB : IsDynamicalIPStarSet.{v} B) :
    IsDynamicalIPStarSet.{max u v} (A ∩ B) := by
  obtain ⟨X, mX, μ, hμ, T, C, hT, hC_meas, hC_pos, hCA⟩ := isDynamicalIPStarSet_iff.mp hA
  obtain ⟨Y, mY, ν, hν, R, D, hR, hD_meas, hD_pos, hDB⟩ := isDynamicalIPStarSet_iff.mp hB
  let P : S → X × Y → X × Y := fun s ↦ Prod.map (T s) (R s)
  have hP : IsMeasurePreservingAction P (μ.prod ν) :=
    ⟨fun s ↦ (hT.measurePreserving s).prod (hR.measurePreserving s),
      fun s t ↦ by funext ⟨x, y⟩; simp [P, hT.comp_apply, hR.comp_apply],
      fun e he ↦ by funext ⟨x, y⟩; simp [P, hT.identity_eq e he, hR.identity_eq e he]⟩
  have hCD_meas : MeasurableSet (C ×ˢ D) := hC_meas.prod hD_meas
  have hCD_pos : 0 < (μ.prod ν) (C ×ˢ D) := by
    rw [Measure.prod_prod]
    exact CanonicallyOrderedAdd.mul_pos.mpr ⟨hC_pos, hD_pos⟩
  refine isDynamicalIPStarSet_iff.mpr
    ⟨X × Y, MeasurableSpace.prod mX mY, μ.prod ν, inferInstance, P, C ×ˢ D, hP, hCD_meas,
      hCD_pos, fun s hs ↦ ?_⟩
  have hpre_eq : (C ×ˢ D) ∩ P s ⁻¹' (C ×ˢ D) = (C ∩ T s ⁻¹' C) ×ˢ (D ∩ R s ⁻¹' D) := by
    ext ⟨x, y⟩
    simp only [P, mem_inter_iff, mem_prod, mem_preimage, Prod.map_apply]
    tauto
  change 0 < (μ.prod ν) ((C ×ˢ D) ∩ P s ⁻¹' (C ×ˢ D)) at hs
  rw [hpre_eq, Measure.prod_prod, CanonicallyOrderedAdd.mul_pos] at hs
  exact ⟨hCA hs.1, hDB hs.2⟩

/-- A finite intersection of dynamical IP*-sets indexed by a finset is a dynamical IP*-set. -/
@[to_additive
/-- A finite intersection of additive dynamical IP*-sets indexed by a finset is an additive
dynamical IP*-set. -/]
theorem biInter_finset.{u, v, w} {S : Type v} [Semigroup S] {ι : Type w} (s : Finset ι)
    (F : ι → Set S) (hF : ∀ i ∈ s, IsDynamicalIPStarSet.{u} (F i)) :
    IsDynamicalIPStarSet.{u} (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using univ.{u}
  | @insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hF a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

end IsDynamicalIPStarSet

/-! ### 2. Additive Endomorphism Preimages and Weak-Ring Quotients -/

namespace IsAddDynamicalIPStarSet

/-- The preimage of an additive dynamical IP*-set under an additive endomorphism `φ : S → S` is
an additive dynamical IP*-set at the same universe level. -/
theorem preimage_of_add_hom.{u, v} {S : Type v} [AddSemigroup S] {A : Set S}
    (hA : IsAddDynamicalIPStarSet.{u} A) (φ : S → S)
    (hφ : ∀ u v : S, φ (u + v) = φ u + φ v) :
    IsAddDynamicalIPStarSet.{u} (φ ⁻¹' A) := by
  obtain ⟨X, mX, μ, hμ, T, C, hT, hC_meas, hC_pos, hCA⟩ := isAddDynamicalIPStarSet_iff.mp hA
  by_cases hid : ∃ e : S, ∀ u : S, e + u = u ∧ u + e = u
  · obtain ⟨e, he⟩ := hid
    let e' : S := φ e
    have he'_left : ∀ u : S, e' + φ u = φ u := fun u ↦ by rw [← hφ e u, (he u).1]
    have he'_right : ∀ u : S, φ u + e' = φ u := fun u ↦ by rw [← hφ u e, (he u).2]
    have he'_idem : e' + e' = e' := by rw [← hφ e e, (he e).1]
    let X' : Type u := {x : X // T e' x = x}
    let mX' : MeasurableSpace X' := Subtype.instMeasurableSpace
    let q : X → X' := fun x ↦ ⟨T e' x, by rw [hT.comp_apply, he'_idem]⟩
    have hq_meas : Measurable q := (hT.measurable e').subtype_mk
    let μ' : Measure X' := μ.map q
    let R : S → X' → X' := fun u x ↦ ⟨T (φ u) x.1, by rw [hT.comp_apply, he'_left u]⟩
    have hR_meas : ∀ u : S, Measurable (R u) :=
      fun u ↦ ((hT.measurable (φ u)).comp measurable_subtype_coe).subtype_mk
    have hq_semi : ∀ u : S, Semiconj q (T (φ u)) (R u) := fun u x ↦ by
      apply Subtype.ext
      change T e' (T (φ u) x) = T (φ u) (T e' x)
      rw [hT.comp_apply, hT.comp_apply, he'_left u, he'_right u]
    have hR : IsAddMeasurePreservingAction R μ' :=
      ⟨fun u ↦ (hq_meas.measurePreserving μ).of_semiconj
          (hT.measurePreserving (φ u)) (hq_semi u) (hR_meas u),
        fun u v ↦ by
          funext x
          apply Subtype.ext
          change T (φ u) (T (φ v) x.1) = T (φ (u + v)) x.1
          rw [hT.comp_apply, hφ u v],
        fun e₀ he₀ ↦ by
          have he₀_eq : e₀ = e := ((he e₀).1).symm.trans (he₀ e).2
          funext x
          apply Subtype.ext
          change T (φ e₀) x.1 = x.1
          rw [he₀_eq]
          exact x.2⟩
    let C' : Set X' := Subtype.val ⁻¹' C
    have hC'_meas : MeasurableSet C' := hC_meas.preimage measurable_subtype_coe
    have hC'_pos : 0 < μ' C' := by
      rw [Measure.map_apply hq_meas hC'_meas]
      change 0 < μ (T e' ⁻¹' C)
      rwa [hT.measure_preimage e' hC_meas.nullMeasurableSet]
    refine isAddDynamicalIPStarSet_iff.mpr
      ⟨X', mX', μ', inferInstance, R, C', hR, hC'_meas, hC'_pos, fun u hu ↦ ?_⟩
    have hmeas'_u : MeasurableSet (C' ∩ R u ⁻¹' C') :=
      hC'_meas.inter (hC'_meas.preimage (hR_meas u))
    have hmeas_u : MeasurableSet (C ∩ T (φ u) ⁻¹' C) :=
      hC_meas.inter (hC_meas.preimage (hT.measurable (φ u)))
    change 0 < μ' (C' ∩ R u ⁻¹' C') at hu
    rw [Measure.map_apply hq_meas hmeas'_u] at hu
    change 0 < μ (T e' ⁻¹' (C ∩ T (φ u) ⁻¹' C)) at hu
    rw [hT.measure_preimage e' hmeas_u.nullMeasurableSet] at hu
    exact hCA hu
  · let R : S → X → X := fun u ↦ T (φ u)
    have hR : IsAddMeasurePreservingAction R μ :=
      ⟨fun u ↦ hT.measurePreserving (φ u),
        fun u v ↦ by funext x; change T (φ u) (T (φ v) x) = T (φ (u + v)) x; rw [hT.comp_apply, hφ],
        fun e he ↦ absurd ⟨e, he⟩ hid⟩
    exact isAddDynamicalIPStarSet_iff.mpr
      ⟨X, mX, μ, hμ, R, C, hR, hC_meas, hC_pos, fun u hu ↦ hCA hu⟩

/-- In a left-distributive weak ring, additive dynamical IP*-sets are closed under left
multiplicative quotients `Papers.arxiv_2110_08052.leftQuotient`. -/
theorem leftQuotient.{u, v} {S : Type v} [AddSemigroup S] [Mul S] [LeftDistribClass S]
    {A : Set S} (hA : IsAddDynamicalIPStarSet.{u} A) (s : S) :
    IsAddDynamicalIPStarSet.{u} (Papers.arxiv_2110_08052.leftQuotient s A) := by
  have hpre : Papers.arxiv_2110_08052.leftQuotient s A = (fun u ↦ s * u) ⁻¹' A := by
    ext u
    simp
  rw [hpre]
  exact hA.preimage_of_add_hom (fun u ↦ s * u) (fun u v ↦ left_distrib s u v)

/-- In a right-distributive weak ring, additive dynamical IP*-sets are closed under right
multiplicative quotients `Papers.arxiv_2110_08052.rightQuotient`. -/
theorem rightQuotient.{u, v} {S : Type v} [AddSemigroup S] [Mul S] [RightDistribClass S]
    {A : Set S} (hA : IsAddDynamicalIPStarSet.{u} A) (s : S) :
    IsAddDynamicalIPStarSet.{u} (Papers.arxiv_2110_08052.rightQuotient A s) := by
  have hpre : Papers.arxiv_2110_08052.rightQuotient A s = (fun u ↦ u * s) ⁻¹' A := by
    ext u
    simp
  rw [hpre]
  exact hA.preimage_of_add_hom (fun u ↦ u * s) (fun u v ↦ right_distrib u v s)

/-- In a two-sided weak ring, additive dynamical IP*-sets are closed under two-sided
multiplicative quotients `Papers.arxiv_2110_08052.twoSidedQuotient`. -/
theorem twoSidedQuotient.{u, v} {S : Type v} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S] {A : Set S}
    (hA : IsAddDynamicalIPStarSet.{u} A) (s t : S) :
    IsAddDynamicalIPStarSet.{u} (Papers.arxiv_2110_08052.twoSidedQuotient s A t) := by
  rw [Papers.arxiv_2110_08052.twoSidedQuotient_eq_rightQuotient_leftQuotient]
  exact (hA.leftQuotient s).rightQuotient t

/-- In any weak ring `Papers.arxiv_2110_08052.IsWeakRing S`, left, right, and two-sided
multiplicative quotients of an additive dynamical IP*-set remain additive dynamical IP*-sets. -/
theorem quotients_of_isWeakRing.{u, v} {S : Type v} [AddSemigroup S] [Semigroup S]
    (hS : IsWeakRing S) {A : Set S} (hA : IsAddDynamicalIPStarSet.{u} A)
    (s t : S) :
    IsAddDynamicalIPStarSet.{u} (Papers.arxiv_2110_08052.leftQuotient s A) ∧
      IsAddDynamicalIPStarSet.{u} (Papers.arxiv_2110_08052.rightQuotient A s) ∧
      IsAddDynamicalIPStarSet.{u} (Papers.arxiv_2110_08052.twoSidedQuotient s A t) := by
  obtain ⟨hL, hR⟩ := isWeakRing_iff_distribClass.mp hS
  exact ⟨hA.leftQuotient s, hA.rightQuotient s, hA.twoSidedQuotient s t⟩

end IsAddDynamicalIPStarSet

/-! ### 3. Simultaneous Sum Subsystems for Finitely Many Sequences -/

section SimultaneousSumSubsystems

open Filter

attribute [local instance] Ultrafilter.add
attribute [local instance] Ultrafilter.addSemigroup

private def pnatToStream {S : Type*} (x : ℕ+ → S) : Stream' S := fun n : ℕ ↦ x n.succPNat

private lemma orderedSum_eq_of_eq {ι S : Type*} [LinearOrder ι] [AddSemigroup S]
    {F₁ F₂ : Finset ι} (h : F₁ = F₂) (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty) (f : ι → S) :
    orderedSum F₁ h₁ f = orderedSum F₂ h₂ f := by subst h; rfl

private lemma orderedSum_of_hindman_FS_drop {S : Type*} [AddSemigroup S] (x : ℕ+ → S) :
    ∀ (b : Stream' S) (z : S), Hindman.FS b z → ∀ k : ℕ, b = (pnatToStream x).drop k →
      ∃ (F : Finset ℕ+) (hF : F.Nonempty), (∀ n ∈ F, k.succPNat ≤ n) ∧ orderedSum F hF x = z := by
  intro b z hz
  induction hz with
  | head b =>
    intro k hk
    refine ⟨{k.succPNat}, Finset.singleton_nonempty _, fun n hn ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hn
      exact hn ▸ le_rfl
    · rw [orderedSum_singleton, hk, Stream'.head_drop]
      simp [pnatToStream, Stream'.get]
  | of_tail b m _ ih =>
    intro k hk
    obtain ⟨F, hF, hge, rfl⟩ := ih (k + 1) (by rw [hk, Stream'.tail_eq_drop, Stream'.drop_drop])
    exact ⟨F, hF, fun n hn ↦ le_trans (Nat.succPNat_le_succPNat.mpr (Nat.le_succ k)) (hge n hn),
      rfl⟩
  | cons b m _ ih =>
    intro k hk
    obtain ⟨F, hF, hge, rfl⟩ := ih (k + 1) (by rw [hk, Stream'.tail_eq_drop, Stream'.drop_drop])
    have hlt : ∀ n ∈ F, k.succPNat < n := fun n hn ↦
      lt_of_lt_of_le (Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self k)) (hge n hn)
    refine ⟨insert k.succPNat F, Finset.insert_nonempty _ F, fun n hn ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hn with rfl | hn'
      · exact le_rfl
      · exact le_of_lt (hlt n hn')
    · rw [orderedSum_insert_of_lt hF hlt x, hk, Stream'.head_drop]
      simp [pnatToStream, Stream'.get]

private lemma exists_idempotent_ultrafilter_forall_drop_FS {S : Type*} [AddSemigroup S]
    (a : Stream' S) :
    ∃ U : Ultrafilter S, U + U = U ∧ ∀ n : ℕ, ∀ᶠ m in U, Hindman.FS (a.drop n) m := by
  let K : Set (Ultrafilter S) := ⋂ n : ℕ, {U | ∀ᶠ m in U, Hindman.FS (a.drop n) m}
  have hK_ne : K.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ {U : Ultrafilter S | ∀ᶠ m in U, Hindman.FS (a.drop n) m})
    (fun n U hU ↦ by
      filter_upwards [hU]
      rw [← Stream'.drop_drop, ← Stream'.tail_eq_drop]
      exact Hindman.FS.of_tail _)
    (fun n ↦ ⟨pure _, mem_pure.mpr <| Hindman.FS.head _⟩)
    (ultrafilter_isClosed_basic _).isCompact (fun _ ↦ ultrafilter_isClosed_basic _)
  have hK_add : ∀ U ∈ K, ∀ V ∈ K, U + V ∈ K := fun U hU V hV ↦ by
    rw [Set.mem_iInter] at hU hV ⊢
    intro n
    rw [Set.mem_ofPred_eq, Ultrafilter.eventually_add]
    filter_upwards [hU n] with m hm
    obtain ⟨n', hn'⟩ := Hindman.FS.add hm
    filter_upwards [hV (n' + n)] with m' hm'
    exact hn' m' (by simpa only [Stream'.drop_drop, add_comm] using hm')
  obtain ⟨U, hUK, hU_idem⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left K hK_ne
    (isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic _).isCompact hK_add
  exact ⟨U, hU_idem, fun n ↦ Set.mem_iInter.mp hUK n⟩

private structure SumBlockPrefix {S : Type*} [AddSemigroup S] (x : ℕ+ → S) (A₀ : Set S) where
  len : ℕ
  H : ℕ+ → Finset ℕ+
  hH_ne : ∀ n, (H n).Nonempty
  hH_step : ∀ n : ℕ+, (n : ℕ) < len → ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b
  bound : ℕ
  hbound : ∀ n : ℕ+, (n : ℕ) ≤ len → ∀ a ∈ H n, (a : ℕ) ≤ bound
  fs_sub : zfsFinSet (fun (_ : Fin 1) n ↦ orderedSum (H n) (hH_ne n) x) len ⊆ A₀

private noncomputable def sumBlockPrefixNext {S : Type*} [AddSemigroup S]
    {x : ℕ+ → S} {A₀ : Set S} {U : Ultrafilter S}
    (hU_drop : ∀ n : ℕ, ∀ᶠ z in U, Hindman.FS ((pnatToStream x).drop n) z)
    (hA₀_mem : A₀ ∈ U) (hA₀_shift : ∀ z ∈ A₀, {w | z + w ∈ A₀} ∈ U)
    (st : SumBlockPrefix x A₀) : SumBlockPrefix x A₀ := by
  classical
  let y : ℕ+ → S := fun n ↦ orderedSum (st.H n) (st.hH_ne n) x
  let FS_fin : Finset S := (zfsFinSet_finite (fun (_ : Fin 1) ↦ y) st.len).toFinset
  let goodSet : Set S :=
    A₀ ∩ (⋂ s ∈ FS_fin, {w | s + w ∈ A₀}) ∩ {w | Hindman.FS ((pnatToStream x).drop st.bound) w}
  have hgood_U : goodSet ∈ U := Filter.inter_mem (Filter.inter_mem hA₀_mem
    ((Filter.biInter_finset_mem FS_fin).mpr fun s hs ↦
      hA₀_shift s (st.fs_sub ((Set.Finite.mem_toFinset _).mp hs)))) (hU_drop st.bound)
  let hex := Ultrafilter.nonempty_of_mem hgood_U
  let w := hex.some
  have hw := hex.some_mem
  have hwA₀ : w ∈ A₀ := hw.1.1
  have hwFS : ∀ s ∈ FS_fin, s + w ∈ A₀ := Set.mem_iInter₂.mp hw.1.2
  have hblocks := orderedSum_of_hindman_FS_drop x _ w hw.2 st.bound rfl
  let H_new := hblocks.choose
  have hH_new : H_new.Nonempty := hblocks.choose_spec.choose
  have hge_new : ∀ a ∈ H_new, st.bound.succPNat ≤ a := hblocks.choose_spec.choose_spec.1
  have hw_sum : orderedSum H_new hH_new x = w := hblocks.choose_spec.choose_spec.2
  let H' : ℕ+ → Finset ℕ+ := fun n ↦ if n = st.len.succPNat then H_new else st.H n
  have hH'_ne : ∀ n, (H' n).Nonempty := fun n ↦ by
    dsimp [H']
    split_ifs <;> [exact hH_new; exact st.hH_ne n]
  have hH'_agree : ∀ n : ℕ+, (n : ℕ) ≤ st.len → H' n = st.H n := fun n hn ↦ by
    have hne : n ≠ st.len.succPNat := fun h ↦ by
      have hv := congrArg PNat.val h
      change (n : ℕ) = st.len + 1 at hv
      omega
    simp [H', hne]
  let y' : ℕ+ → S := fun n ↦ orderedSum (H' n) (hH'_ne n) x
  have hy'_agree : ∀ n : ℕ+, (n : ℕ) ≤ st.len → y' n = y n := fun n hn ↦ by
    dsimp [y', y]
    congr 1
    exact hH'_agree n hn
  have hy'_last : y' st.len.succPNat = w := by
    dsimp [y']
    rw [orderedSum_eq_of_eq (by simp [H'] : H' st.len.succPNat = H_new) _ hH_new, hw_sum]
  exact
    { len := st.len + 1
      H := H'
      hH_ne := hH'_ne
      hH_step := fun n hn a ha b hb ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | heq
        · rw [hH'_agree n (le_of_lt hlt)] at ha
          rw [hH'_agree (n + 1) (by change (n : ℕ) + 1 ≤ st.len; omega)] at hb
          exact st.hH_step n hlt a ha b hb
        · rw [hH'_agree n (le_of_eq heq)] at ha
          have hn1 : n + 1 = st.len.succPNat :=
            PNat.eq (by change (n : ℕ) + 1 = st.len + 1; omega)
          have hb' : b ∈ H_new := by simpa [H', hn1] using hb
          have h1 : (a : ℕ) ≤ st.bound := st.hbound n (le_of_eq heq) a ha
          have h2 : st.bound + 1 ≤ (b : ℕ) := hge_new b hb'
          change (a : ℕ) < (b : ℕ)
          omega
      bound := max st.bound (H_new.max' hH_new : ℕ)
      hbound := fun n hn a ha ↦ by
        rcases Nat.lt_or_eq_of_le hn with hlt | heq
        · rw [hH'_agree n (Nat.lt_succ_iff.mp hlt)] at ha
          exact le_trans (st.hbound n (Nat.lt_succ_iff.mp hlt) a ha) (le_max_left _ _)
        · have hns : n = st.len.succPNat := PNat.eq heq
          have ha' : a ∈ H_new := by simpa [H', hns] using ha
          exact le_trans (Finset.le_max' H_new a ha') (le_max_right _ _)
      fs_sub := fun z hz ↦ by
        rcases zfsFinSet_succ_decomp (fun (_ : Fin 1) ↦ y') st.len hz with
          h1 | ⟨_, rfl⟩ | ⟨s, hs, _, rfl⟩
        · rw [zfsFinSet_congr (fun _ n hn ↦ hy'_agree n hn)] at h1
          exact st.fs_sub h1
        · rw [hy'_last]
          exact hwA₀
        · rw [zfsFinSet_congr (fun _ n hn ↦ hy'_agree n hn)] at hs
          rw [hy'_last]
          exact hwFS s ((Set.Finite.mem_toFinset _).mpr hs) }

private lemma exists_sumSubsystem_fsSet_subset_one {S : Type*} [AddSemigroup S]
    {A : Set S} (hA : IsAddIPStarSet A) (x : ℕ+ → S) :
    ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
      (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
      fsSet (fun n ↦ orderedSum (H n) (hH n) x) ⊆ A := by
  classical
  obtain ⟨U, hU_idem, hU_drop⟩ := exists_idempotent_ultrafilter_forall_drop_FS (pnatToStream x)
  let A₀ : Set S := A ∩ {z | {w | z + w ∈ A} ∈ U}
  have hAU : A ∈ U := hA.mem_of_idempotent hU_idem
  have hA₀_mem : A₀ ∈ U := Filter.inter_mem hAU <| by
    have h' : A ∈ U + U := by rw [hU_idem]; exact hAU
    exact (Ultrafilter.eventually_add U U (· ∈ A)).mp h'
  have hA₀_shift : ∀ z ∈ A₀, {w | z + w ∈ A₀} ∈ U := fun z hz ↦ Filter.inter_mem hz.2 <| by
    have h' : {w | z + w ∈ A} ∈ U + U := by rw [hU_idem]; exact hz.2
    have h'' := (Ultrafilter.eventually_add U U (fun w ↦ z + w ∈ A)).mp h'
    simp only [← add_assoc] at h''
    exact h''
  let st0 : SumBlockPrefix x A₀ :=
    ⟨0, fun _ ↦ {1}, fun _ ↦ Finset.singleton_nonempty 1, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      0, fun n hn ↦ absurd hn (Nat.not_le_of_gt n.pos),
      fun z ⟨F, ⟨n, hn⟩, _, hle, _⟩ ↦ absurd (hle n hn) (Nat.not_le_of_gt n.pos)⟩
  let step := sumBlockPrefixNext hU_drop hA₀_mem hA₀_shift
  let seq : ℕ → SumBlockPrefix x A₀ := Nat.rec st0 (fun _ st ↦ step st)
  have hlen : ∀ m : ℕ, (seq m).len = m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (· + 1) ih
  have hagree : ∀ m k : ℕ, m ≤ k → ∀ n : ℕ+, (n : ℕ) ≤ m → (seq k).H n = (seq m).H n := by
    intro m k hmk
    suffices ∀ d : ℕ, ∀ n : ℕ+, (n : ℕ) ≤ m → (seq (m + d)).H n = (seq m).H n by
      rw [← Nat.add_sub_cancel' hmk]; exact this (k - m)
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro n hn
      have hne : n ≠ (seq (m + d)).len.succPNat := fun h ↦ by
        have hv := congrArg PNat.val h
        rw [hlen (m + d)] at hv
        change (n : ℕ) = m + d + 1 at hv
        omega
      have hst : (seq (m + d + 1)).H n = (seq (m + d)).H n := by
        change (if n = (seq (m + d)).len.succPNat then _ else (seq (m + d)).H n) =
          (seq (m + d)).H n
        split_ifs with h
        · exact absurd h hne
        · rfl
      exact hst.trans (ih n hn)
  let H : ℕ+ → Finset ℕ+ := fun n ↦ (seq (n : ℕ)).H n
  have hH_ne : ∀ n : ℕ+, (H n).Nonempty := fun n ↦ (seq (n : ℕ)).hH_ne n
  have hcoh : ∀ (k : ℕ) (n : ℕ+), (n : ℕ) ≤ k → (seq k).H n = H n :=
    fun k n hn ↦ hagree (n : ℕ) k hn n le_rfl
  have hH_step : ∀ n : ℕ+, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b := fun n a ha b hb ↦ by
    have ha' : a ∈ (seq ((n : ℕ) + 1)).H n := by rwa [hcoh ((n : ℕ) + 1) n (Nat.le_succ _)]
    have hlt : (n : ℕ) < (seq ((n : ℕ) + 1)).len := by
      have h1 := hlen ((n : ℕ) + 1)
      change (n : ℕ) < (seq ((n : ℕ) + 1)).len
      omega
    exact (seq ((n : ℕ) + 1)).hH_step n hlt a ha' b hb
  let y : ℕ+ → S := fun n ↦ orderedSum (H n) (hH_ne n) x
  refine ⟨H, hH_ne, hH_step, fun z hz ↦ ?_⟩
  obtain ⟨F, hF, rfl⟩ := hz
  let M : ℕ := (F.max' hF : ℕ)
  have hzM : orderedSum F hF y ∈ zfsFinSet (fun (_ : Fin 1) ↦ y) M :=
    ⟨F, hF, fun _ ↦ 0, fun n hn ↦ Finset.le_max' F n hn, rfl⟩
  have heq := zfsFinSet_congr (x := fun (_ : Fin 1) ↦ y)
    (y := fun (_ : Fin 1) n ↦ orderedSum ((seq M).H n) ((seq M).hH_ne n) x)
    (fun _ n hn ↦ by dsimp [y]; congr 1; exact (hcoh M n hn).symm)
  have hsub := (seq M).fs_sub
  rw [hlen M] at hsub
  exact (hsub (heq ▸ hzM)).1

private lemma blocks_lt_of_lt {H : ℕ+ → Finset ℕ+} (hH : ∀ n, (H n).Nonempty)
    (hstep : ∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) :
    ∀ {m n : ℕ+}, m < n → ∀ a ∈ H m, ∀ b ∈ H n, a < b := by
  intro m n hmn
  obtain ⟨d, hd⟩ : ∃ d : ℕ+, m + d = n :=
    ⟨⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hmn⟩, PNat.eq (Nat.add_sub_cancel' (le_of_lt hmn))⟩
  subst hd
  clear hmn
  induction d using PNat.recOn with
  | one => exact hstep m
  | succ d ih =>
    intro a ha b hb
    obtain ⟨c, hc⟩ := hH (m + d)
    exact lt_trans (ih a ha c hc) (hstep (m + d) c hc b hb)

/-- Given an additive IP*-set `A` in an additive semigroup `S` and `l` sequences
`x : Fin l → ℕ+ → S`, there exists a single strictly increasing block sequence `H` whose induced sum
subsystems `n ↦ orderedSum (H n) (hH n) (x i)` all have their finite-sum sets contained in `A`. -/
theorem exists_sumSubsystem_forall_fsSet_subset {S : Type*} [AddSemigroup S]
    {A : Set S} (hA : IsAddIPStarSet A) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
      (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
      ∀ i : Fin l, fsSet (fun n ↦ orderedSum (H n) (hH n) (x i)) ⊆ A := by
  induction l with
  | zero =>
    refine ⟨fun n ↦ {n}, fun n ↦ Finset.singleton_nonempty n, fun n a ha b hb ↦ ?_,
      fun i ↦ i.elim0⟩
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact PNat.lt_add_right n 1
  | succ k ih =>
    obtain ⟨K, hK, hK_step, hK_sub⟩ := ih (fun i : Fin k ↦ x i.castSucc)
    let z : Fin (k + 1) → ℕ+ → S := fun i n ↦ orderedSum (K n) (hK n) (x i)
    obtain ⟨M, hM, hM_step, hM_sub⟩ := exists_sumSubsystem_fsSet_subset_one hA (z (Fin.last k))
    let H : ℕ+ → Finset ℕ+ := fun n ↦ (M n).biUnion K
    have hH : ∀ n, (H n).Nonempty := fun n ↦ by
      obtain ⟨j, hj⟩ := hM n
      exact (hK j).mono (Finset.subset_biUnion_of_mem K hj)
    have hH_step : ∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b := fun n a ha b hb ↦ by
      obtain ⟨j₁, hj₁, haK⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j₂, hj₂, hbK⟩ := Finset.mem_biUnion.mp hb
      exact blocks_lt_of_lt hK hK_step (hM_step n j₁ hj₁ j₂ hj₂) a haK b hbK
    refine ⟨H, hH, hH_step, fun i ↦ ?_⟩
    let y : Fin (k + 1) → ℕ+ → S := fun i n ↦ orderedSum (H n) (hH n) (x i)
    have hy_sub : ∀ i : Fin (k + 1), IsSumSubsystem (y i) (z i) := fun i ↦
      ⟨M, hM, hM_step, fun n ↦ by
        dsimp [y, z, H]
        exact orderedSum_biUnion_blocks (M n) (hM n) K hK
          (fun j₁ _ j₂ _ hj ↦ blocks_lt_of_lt hK hK_step hj) (x i) (hbi := hH n)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro w hw
      have hw' : w ∈ fsSet (fun n ↦ orderedSum (M n) (hM n) (z (Fin.last k))) := by
        obtain ⟨F, hF, rfl⟩ := hw
        refine ⟨F, hF, ?_⟩
        refine orderedSum_congr hF fun n _ ↦ ?_
        exact (orderedSum_biUnion_blocks (M n) (hM n) K hK
          (fun j₁ _ j₂ _ hj ↦ blocks_lt_of_lt hK hK_step hj) (x (Fin.last k))
          (hbi := hH n)).symm
      exact hM_sub hw'
    · exact (hy_sub j.castSucc).fsSet_subset.trans (hK_sub j)

/-- Given an additive IP*-set `A` in an additive semigroup `S` and `l` sequences
`x : Fin l → ℕ+ → S`, there exists a single nonempty finset `H : Finset ℕ+` such that
`orderedSum H hH (x i) ∈ A` for every `i : Fin l`. -/
theorem exists_finset_forall_orderedSum_mem_of_isAddIPStarSet {S : Type*} [AddSemigroup S]
    {A : Set S} (hA : IsAddIPStarSet A) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ (H : Finset ℕ+) (hH : H.Nonempty), ∀ i : Fin l, orderedSum H hH (x i) ∈ A := by
  obtain ⟨H, hH, _, hsub⟩ := exists_sumSubsystem_forall_fsSet_subset hA l x
  exact ⟨H 1, hH 1, fun i ↦ hsub i (apply_mem_fsSet (fun n ↦ orderedSum (H n) (hH n) (x i)) 1)⟩

/-- Shifted single-block corollary: given an additive IP*-set `A`, `l` sequences
`x : Fin l → ℕ+ → S`, and a threshold `p : ℕ`, there exists a nonempty finset `H : Finset ℕ+`
whose elements all satisfy `p < (t : ℕ)` and `orderedSum H hH (x i) ∈ A` for all `i : Fin l`. -/
theorem exists_finset_gt_forall_orderedSum_mem_of_isAddIPStarSet {S : Type*} [AddSemigroup S]
    {A : Set S} (hA : IsAddIPStarSet A) (l : ℕ) (x : Fin l → ℕ+ → S) (p : ℕ) :
    ∃ (H : Finset ℕ+) (hH : H.Nonempty),
      (∀ t ∈ H, p < (t : ℕ)) ∧ ∀ i : Fin l, orderedSum H hH (x i) ∈ A := by
  let e : ℕ+ ↪o ℕ+ :=
    ⟨⟨fun n ↦ ⟨(n : ℕ) + p, Nat.add_pos_left n.pos p⟩, fun a b h ↦ by
        have hv : (a : ℕ) + p = (b : ℕ) + p := congrArg PNat.val h
        exact PNat.eq (by omega)⟩,
      fun {a b} ↦ by
        change (a : ℕ) + p ≤ (b : ℕ) + p ↔ a ≤ b
        rw [← PNat.coe_le_coe]
        omega⟩
  obtain ⟨K, hK, hmem⟩ :=
    exists_finset_forall_orderedSum_mem_of_isAddIPStarSet hA l (fun i n ↦ x i (e n))
  refine ⟨K.map e.toEmbedding, hK.map, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp ht
    change p < (n : ℕ) + p
    have hn : 0 < (n : ℕ) := n.pos
    omega
  · rw [orderedSum_map K hK e (x i)]
    exact hmem i

end SimultaneousSumSubsystems

end Papers.arxiv_2110_08052

end
