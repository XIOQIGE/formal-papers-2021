module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.AugShapes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Intersection Patterns and Pattern Counting (`psdness.tex` §6.5)

Formalization of `AugIntersectionPattern`, `PatternEquiv`, forward/backward dormant
normalization, and `count_nonequivalent_intersection_patterns`
(`lem:count-nonequivalent-intersection-patterns`, `psdness.tex:1000-1078`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-- An intersection pattern on a tuple of augmented shapes `α : Fin (m + 1) → AugShape`. -/
abbrev AugIntersectionPattern {m : ℕ} (α : Fin (m + 1) → AugShape) :=
  IntersectionPattern (fun i ↦ (α i).toShape)

namespace AugIntersectionPattern

/-- Canonical numbering of the blocks of `P` by `Fin P.part.parts.card`. -/
noncomputable def augBlockEquiv {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : P.part.parts ≃ Fin P.part.parts.card :=
  P.part.parts.equivFin

/-- Factor embedding `Fin (α i).v ↪ Fin P.part.parts.card` sending each vertex to its block. -/
noncomputable def augFactorEmbed {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) (i : Fin (m + 1)) : Fin (α i).v ↪ Fin P.part.parts.card :=
  ⟨fun u ↦ P.augBlockEquiv ⟨P.part.part ⟨i, u⟩, P.part.part_mem.mpr (Finset.mem_univ _)⟩,
    fun u v h ↦ P.inj_within i u v (congrArg Subtype.val (P.augBlockEquiv.injective h))⟩

/-- `augFactorEmbed` agrees with `augBlockEquiv` on blocks. -/
theorem augFactorEmbed_apply {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) (i : Fin (m + 1)) (u : Fin (α i).v) :
    P.augFactorEmbed i u =
      P.augBlockEquiv ⟨P.part.part ⟨i, u⟩, P.part.part_mem.mpr (Finset.mem_univ _)⟩ := by
  rfl

/-- Composed augmented shape `τ_P` obtained from an `AugIntersectionPattern α`. -/
@[expose, simps]
noncomputable def toAugShape {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : AugShape where
  v := P.part.parts.card
  E := ∑ i : Fin (m + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))
  U := (α 0).U.map (P.augFactorEmbed 0)
  V := (α (Fin.last m)).V.map (P.augFactorEmbed (Fin.last m))
  F_miss := Finset.univ.biUnion fun i ↦ (α i).F_miss.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))
  Q_quasi := ∑ i : Fin (m + 1),
    (α i).Q_quasi.map fun S ↦ S.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))

/-- Adjacent boundaries map to the same vertex set inside `Fin P.toAugShape.v`. -/
theorem boundary_map_augFactorEmbed {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) (j : Fin m) :
    (α j.castSucc).V.map (P.augFactorEmbed j.castSucc) =
      (α j.succ).U.map (P.augFactorEmbed j.succ) := by
  ext b
  simp only [Finset.mem_map, augFactorEmbed_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hmem : P.part.part ⟨j.castSucc, v⟩ ∈
        (α j.succ).toShape.U.image (fun u ↦ P.part.part ⟨j.succ, u⟩) := by
      rw [← P.boundary_eq j]; exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hmem
    exact ⟨u, hu, congrArg P.augBlockEquiv (Subtype.ext hEq)⟩
  · rintro ⟨u, hu, rfl⟩
    have hmem : P.part.part ⟨j.succ, u⟩ ∈
        (α j.castSucc).toShape.V.image (fun v ↦ P.part.part ⟨j.castSucc, v⟩) := by
      rw [P.boundary_eq j]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hmem
    exact ⟨v, hv, congrArg P.augBlockEquiv (Subtype.ext hEq)⟩

/-- Every vertex of `P.toAugShape` lies in the image of `augFactorEmbed P i` for some `i`. -/
theorem exists_augFactorEmbed_eq {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) (b : Fin P.toAugShape.v) :
    ∃ (i : Fin (m + 1)) (u : Fin (α i).v), P.augFactorEmbed i u = b := by
  let b' : Fin P.part.parts.card := b
  obtain ⟨⟨i, u⟩, _, hu⟩ := P.part.part_surjOn (P.augBlockEquiv.symm b').2
  let u' : Fin (α i).v := u
  refine ⟨i, u', ?_⟩
  rw [augFactorEmbed_apply]
  have h1 : (⟨P.part.part ⟨i, u'⟩, P.part.part_mem.mpr (Finset.mem_univ _)⟩ : P.part.parts) =
      P.augBlockEquiv.symm b' := Subtype.ext hu
  rw [h1]
  exact P.augBlockEquiv.apply_symm_apply b'

/-- Glued vertex type of `α` (non-intersecting composition vertex set), of size
`∑_i |V(α_i)| - ∑_{j < m} |U_{α_{j+1}}|`. -/
abbrev GluedVerts {m : ℕ} (α : Fin (m + 1) → AugShape) : Type :=
  Fin (α 0).v ⊕ Σ j : Fin m, { x : Fin (α j.succ).v // x ∉ (α j.succ).U }

/-- Cardinality of `GluedVerts α`. -/
theorem card_gluedVerts {m : ℕ} (α : Fin (m + 1) → AugShape) :
    Fintype.card (GluedVerts α) =
      (∑ i : Fin (m + 1), (α i).v) - (∑ j : Fin m, (α j.succ).U.card) := by
  simp only [GluedVerts, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Fin.sum_univ_succ]
  have hle : ∀ j : Fin m, (α j.succ).U.card ≤ (α j.succ).v := fun j ↦ by
    simpa using Finset.card_le_card (Finset.subset_univ (α j.succ).U)
  have hsum_sub : ∑ j : Fin m, ((α j.succ).v - (α j.succ).U.card) =
      (∑ j : Fin m, (α j.succ).v) - ∑ j : Fin m, (α j.succ).U.card := by
    zify [Finset.sum_le_sum fun j _ ↦ hle j]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    zify [hle j]
  rw [hsum_sub]
  have hle_sum : ∑ j : Fin m, (α j.succ).U.card ≤ ∑ j : Fin m, (α j.succ).v :=
    Finset.sum_le_sum fun j _ ↦ hle j
  omega

/-- Canonical projection from `GluedVerts α` to blocks `P.part.parts`. -/
def gluedProj {m : ℕ} {α : Fin (m + 1) → AugShape} (P : AugIntersectionPattern α) :
    GluedVerts α → P.part.parts
  | Sum.inl u => ⟨P.part.part ⟨0, u⟩, P.part.part_mem.mpr (Finset.mem_univ _)⟩
  | Sum.inr ⟨j, x⟩ => ⟨P.part.part ⟨j.succ, x.1⟩, P.part.part_mem.mpr (Finset.mem_univ _)⟩

/-- `gluedProj P` is surjective onto `P.part.parts`. -/
theorem gluedProj_surjective {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : Function.Surjective (gluedProj P) := by
  intro ⟨B, hB⟩
  have hex : ∃ k : ℕ, ∃ (hk : k < m + 1) (u : Fin (α ⟨k, hk⟩).v),
      P.part.part ⟨⟨k, hk⟩, u⟩ = B := by
    obtain ⟨⟨i, u⟩, _, hi⟩ := P.part.part_surjOn hB
    exact ⟨i.1, i.2, u, hi⟩
  classical
  obtain ⟨hk, u, hu⟩ := Nat.find_spec hex
  match hk_eq : Nat.find hex, hk, u, hu with
  | 0, _, u, hu =>
    exact ⟨Sum.inl u, Subtype.ext hu⟩
  | j + 1, hk, u, hu =>
    have hj : j < m := by omega
    by_cases huU : u ∈ (α ⟨j + 1, hk⟩).U
    · have hmem : P.part.part ⟨⟨j + 1, hk⟩, u⟩ ∈
          (α ⟨j, by omega⟩).V.image (fun v ↦ P.part.part ⟨⟨j, by omega⟩, v⟩) := by
        have hb := P.boundary_eq ⟨j, hj⟩
        change (α ⟨j, by omega⟩).V.image (fun v ↦ P.part.part ⟨⟨j, by omega⟩, v⟩) =
          (α ⟨j + 1, hk⟩).U.image (fun w ↦ P.part.part ⟨⟨j + 1, hk⟩, w⟩) at hb
        rw [hb]; exact Finset.mem_image.mpr ⟨u, huU, rfl⟩
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      exact (Nat.find_min hex (show j < Nat.find hex by omega) ⟨by omega, v, hv.trans hu⟩).elim
    · exact ⟨Sum.inr ⟨⟨j, hj⟩, ⟨u, huU⟩⟩, Subtype.ext hu⟩

/-- Number of blocks of `P` is at most `Fintype.card (GluedVerts α)`. -/
theorem card_parts_le_gluedVerts {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) :
    P.part.parts.card ≤ Fintype.card (GluedVerts α) := by
  simpa [Fintype.card_coe] using Fintype.card_le_of_surjective _ (gluedProj_surjective P)

/-- Number of intersections `k = |GluedVerts α| - |V(τ_P)|` (`psdness.tex:1072-1076`). -/
@[expose]
def numIntersections {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : ℕ :=
  Fintype.card (GluedVerts α) - P.part.parts.card

/-- Cardinality formula for `numIntersections`. -/
theorem numIntersections_eq {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) :
    P.numIntersections = Fintype.card (GluedVerts α) - P.part.parts.card := rfl

/-- Vertex-excess conservation identity (`psdness.tex:1074-1075`):
`∑_i (|V(α_i)| - (|U_i| + |V_i|)/2) = |V(τ_P)| - (|U_{τ_P}| + |V_{τ_P}|)/2 + k`. -/
theorem sum_excess_eq_toAugShape_add_intersections {m : ℕ} {α : Fin (m + 1) → AugShape}
    (hcomp : ∀ j : Fin m, (α j.castSucc).V.card = (α j.succ).U.card)
    (P : AugIntersectionPattern α) :
    ∑ i : Fin (m + 1), (((α i).v : ℝ) - (((α i).U.card + (α i).V.card : ℕ) : ℝ) / 2) =
      ((P.toAugShape.v : ℝ) -
        ((P.toAugShape.U.card + P.toAugShape.V.card : ℕ) : ℝ) / 2) +
      (P.numIntersections : ℝ) := by
  have h1 := card_gluedVerts α
  have h2 := card_parts_le_gluedVerts P
  have hU : P.toAugShape.U.card = (α 0).U.card := Finset.card_map _
  have hV : P.toAugShape.V.card = (α (Fin.last m)).V.card := Finset.card_map _
  have hsum_U : ∑ i : Fin (m + 1), ((α i).U.card : ℝ) =
      ((α 0).U.card : ℝ) + ∑ j : Fin m, ((α j.succ).U.card : ℝ) := by
    rw [Fin.sum_univ_succ]
  have hsum_V : ∑ i : Fin (m + 1), ((α i).V.card : ℝ) =
      (∑ j : Fin m, ((α j.succ).U.card : ℝ)) + ((α (Fin.last m)).V.card : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by exact_mod_cast hcomp j
  have hle_sum : ∑ j : Fin m, (α j.succ).U.card ≤ ∑ i : Fin (m + 1), (α i).v := by
    rw [Fin.sum_univ_succ]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (Nat.le_add_left _ _)
    simpa using Finset.card_le_card (Finset.subset_univ (α j.succ).U)
  have hG_R : (Fintype.card (GluedVerts α) : ℝ) =
      (∑ i : Fin (m + 1), ((α i).v : ℝ)) - ∑ j : Fin m, ((α j.succ).U.card : ℝ) := by
    rw [h1, Nat.cast_sub hle_sum]; push_cast; rfl
  have hk_R : (P.numIntersections : ℝ) =
      (Fintype.card (GluedVerts α) : ℝ) - (P.part.parts.card : ℝ) := by
    unfold numIntersections; rw [Nat.cast_sub h2]
  rw [hU, hV, hk_R, hG_R, Finset.sum_sub_distrib]
  simp only [Nat.cast_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div, hsum_U, hsum_V]
  change _ = ((P.part.parts.card : ℝ) - _) + _
  ring

/-- Action of `g : ∀ i, (α i).autGroup` on `AugIntersectionPattern α` (`psdness.tex:912-917`). -/
noncomputable def actPattern {m : ℕ} {α : Fin (m + 1) → AugShape}
    (g : ∀ i : Fin (m + 1), (α i).autGroup) (P : AugIntersectionPattern α) :
    AugIntersectionPattern α := by
  classical
  let f : VertSum (fun i ↦ (α i).toShape) → Finset (VertSum (fun i ↦ (α i).toShape)) :=
    fun z ↦ P.part.part ⟨z.1, (g z.1).1 z.2⟩
  let s : Setoid (VertSum (fun i ↦ (α i).toShape)) := Setoid.ker f
  let part := Finpartition.ofSetoid s
  have hpart_eq : ∀ z₁ z₂, part.part z₁ = part.part z₂ ↔ f z₁ = f z₂ := fun z₁ z₂ ↦ by
    rw [← part.mem_part_iff_part_eq_part (Finset.mem_univ z₁) (Finset.mem_univ z₂),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  refine ⟨part, fun i u v h ↦ (g i).1.injective (P.inj_within i _ _ ((hpart_eq _ _).mp h)),
    fun j ↦ ?_⟩
  ext B; simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hgv : (g j.castSucc).1 v ∈ (α j.castSucc).V := by
      rw [← (g j.castSucc).2.2.1]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
    have hmem : P.part.part ⟨j.castSucc, (g j.castSucc).1 v⟩ ∈
        (α j.succ).toShape.U.image (fun u ↦ P.part.part ⟨j.succ, u⟩) := by
      rw [← P.boundary_eq j]; exact Finset.mem_image.mpr ⟨(g j.castSucc).1 v, hgv, rfl⟩
    obtain ⟨u', hu', hEq⟩ := Finset.mem_image.mp hmem
    have hgu' : (g j.succ).1.symm u' ∈ (α j.succ).U := by
      have hu'' : u' ∈ (α j.succ).U.map (g j.succ).1.toEmbedding := by
        rw [(g j.succ).2.1]; exact hu'
      obtain ⟨w, hw, hwEq⟩ := Finset.mem_map.mp hu''
      have hw' : (g j.succ).1 w = u' := hwEq
      change (g j.succ).1.symm u' ∈ (α j.succ).U
      rw [← hw', Equiv.symm_apply_apply]; exact hw
    refine ⟨(g j.succ).1.symm u', hgu', (hpart_eq _ _).mpr ?_⟩
    have hinv : (g j.succ).1 ((g j.succ).1.symm u') = u' := (g j.succ).1.apply_symm_apply u'
    change P.part.part ⟨j.succ, (g j.succ).1 ((g j.succ).1.symm u')⟩ = _
    rw [hinv]; exact hEq
  · rintro ⟨u, hu, rfl⟩
    have hgu : (g j.succ).1 u ∈ (α j.succ).U := by
      rw [← (g j.succ).2.1]; exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
    have hmem : P.part.part ⟨j.succ, (g j.succ).1 u⟩ ∈
        (α j.castSucc).toShape.V.image (fun v ↦ P.part.part ⟨j.castSucc, v⟩) := by
      rw [P.boundary_eq j]; exact Finset.mem_image.mpr ⟨(g j.succ).1 u, hgu, rfl⟩
    obtain ⟨v', hv', hEq⟩ := Finset.mem_image.mp hmem
    have hgv' : (g j.castSucc).1.symm v' ∈ (α j.castSucc).V := by
      have hv'' : v' ∈ (α j.castSucc).V.map (g j.castSucc).1.toEmbedding := by
        rw [(g j.castSucc).2.2.1]; exact hv'
      obtain ⟨w, hw, hwEq⟩ := Finset.mem_map.mp hv''
      have hw' : (g j.castSucc).1 w = v' := hwEq
      change (g j.castSucc).1.symm v' ∈ (α j.castSucc).V
      rw [← hw', Equiv.symm_apply_apply]; exact hw
    refine ⟨(g j.castSucc).1.symm v', hgv', (hpart_eq _ _).mpr ?_⟩
    have hinv : (g j.castSucc).1 ((g j.castSucc).1.symm v') = v' :=
      (g j.castSucc).1.apply_symm_apply v'
    change P.part.part ⟨j.castSucc, (g j.castSucc).1 ((g j.castSucc).1.symm v')⟩ = _
    rw [hinv]; exact hEq

/-- Equivalence of intersection patterns under `∏_i Aut(α_i)` (`psdness.tex:912-917`). -/
def PatternEquiv {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P₁ P₂ : AugIntersectionPattern α) : Prop :=
  ∃ g : ∀ i : Fin (m + 1), (α i).autGroup, actPattern g P₁ = P₂

theorem patternEquiv_refl {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : PatternEquiv P P := by
  refine ⟨fun _ ↦ 1, ?_⟩
  ext1; apply Finpartition.ext; ext B
  classical
  have hpart : ∀ z, (actPattern (fun _ ↦ 1) P).part.part z = P.part.part z := fun z ↦ by
    ext y
    rw [(actPattern (fun _ ↦ 1) P).part.mem_part_iff_part_eq_part (Finset.mem_univ y)
      (Finset.mem_univ z), P.part.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ z)]
    simp only [actPattern]
    have : ∀ z₁ z₂, (Finpartition.ofSetoid (Setoid.ker fun w : VertSum (fun i ↦ (α i).toShape) ↦
        P.part.part ⟨w.1, (1 : (α w.1).autGroup).1 w.2⟩)).part z₁ =
      (Finpartition.ofSetoid (Setoid.ker fun w : VertSum (fun i ↦ (α i).toShape) ↦
        P.part.part ⟨w.1, (1 : (α w.1).autGroup).1 w.2⟩)).part z₂ ↔
        P.part.part z₁ = P.part.part z₂ := fun z₁ z₂ ↦ by
      rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
        Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    exact this y z
  constructor <;> intro hB
  · obtain ⟨z, _, rfl⟩ := (actPattern (fun _ ↦ 1) P).part.part_surjOn hB
    rw [hpart z]; exact P.part.part_mem.mpr (Finset.mem_univ z)
  · obtain ⟨z, _, rfl⟩ := P.part.part_surjOn hB
    rw [← hpart z]; exact (actPattern (fun _ ↦ 1) P).part.part_mem.mpr (Finset.mem_univ z)

/-- `actPattern` preserves the number of blocks (hence `numIntersections`). -/
theorem actPattern_card_parts {m : ℕ} {α : Fin (m + 1) → AugShape}
    (g : ∀ i : Fin (m + 1), (α i).autGroup) (P : AugIntersectionPattern α) :
    (actPattern g P).part.parts.card = P.part.parts.card := by
  classical
  let e : VertSum (fun i ↦ (α i).toShape) ≃ VertSum (fun i ↦ (α i).toShape) :=
    Equiv.sigmaCongrRight fun i ↦ (g i).1
  have hker : ∀ z₁ z₂, (actPattern g P).part.part z₁ = (actPattern g P).part.part z₂ ↔
      P.part.part (e z₁) = P.part.part (e z₂) := fun z₁ z₂ ↦ by
    simp only [actPattern]
    rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  refine Finset.card_bij
    (fun B hB ↦ P.part.part (e (Classical.choose ((actPattern g P).part.part_surjOn hB))))
    (fun _ _ ↦ P.part.part_mem.mpr (Finset.mem_univ _)) ?_ ?_
  · intro B₁ h₁ B₂ h₂ hEq
    have hz₁ := (Classical.choose_spec ((actPattern g P).part.part_surjOn h₁)).2
    have hz₂ := (Classical.choose_spec ((actPattern g P).part.part_surjOn h₂)).2
    rw [← hz₁, ← hz₂]; exact (hker _ _).mpr hEq
  · intro B hB
    obtain ⟨z, _, rfl⟩ := P.part.part_surjOn hB
    refine ⟨(actPattern g P).part.part (e.symm z),
      (actPattern g P).part.part_mem.mpr (Finset.mem_univ _), ?_⟩
    have hz := (Classical.choose_spec ((actPattern g P).part.part_surjOn
      ((actPattern g P).part.part_mem.mpr (Finset.mem_univ (e.symm z))))).2
    have hEq := (hker _ (e.symm z)).mp hz
    simpa using hEq

private lemma gluingEquiv_exists {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) (j : Fin m) (v : (α j.castSucc).V) :
    ∃ u : (α j.succ).U, P.part.part ⟨j.succ, u.1⟩ = P.part.part ⟨j.castSucc, v.1⟩ := by
  classical
  have hmem : P.part.part ⟨j.castSucc, v.1⟩ ∈
      (α j.succ).toShape.U.image (fun u ↦ P.part.part ⟨j.succ, u⟩) := by
    rw [← P.boundary_eq j]; exact Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩
  obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨⟨u, hu⟩, hEq⟩

/-- The unique gluing bijection `φ_j : (α j.castSucc).V ≃ (α j.succ).U` determined by `P`. -/
noncomputable def gluingEquiv {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) (j : Fin m) : (α j.castSucc).V ≃ (α j.succ).U := by
  classical
  let f : (α j.castSucc).V → (α j.succ).U := fun v ↦ Classical.choose (gluingEquiv_exists P j v)
  have hf : ∀ v, P.part.part ⟨j.succ, (f v).1⟩ = P.part.part ⟨j.castSucc, v.1⟩ :=
    fun v ↦ Classical.choose_spec (gluingEquiv_exists P j v)
  have hinj : Function.Injective f := fun v₁ v₂ h ↦ Subtype.ext
    (P.inj_within j.castSucc v₁.1 v₂.1 (by rw [← hf v₁, ← hf v₂, h]))
  have hsurj : Function.Surjective f := fun ⟨u, hu⟩ ↦ by
    have hmem : P.part.part ⟨j.succ, u⟩ ∈
        (α j.castSucc).toShape.V.image (fun v ↦ P.part.part ⟨j.castSucc, v⟩) := by
      rw [P.boundary_eq j]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hmem
    refine ⟨⟨v, hv⟩, Subtype.ext (P.inj_within j.succ _ _ ((hf ⟨v, hv⟩).trans hEq))⟩
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

theorem gluingEquiv_part {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) (j : Fin m) (v : (α j.castSucc).V) :
    P.part.part ⟨j.succ, (P.gluingEquiv j v).1⟩ = P.part.part ⟨j.castSucc, v.1⟩ :=
  Classical.choose_spec (gluingEquiv_exists P j v)

private lemma aut_mem_U {α : AugShape} (g : α.autGroup) {u : Fin α.v} (hu : u ∈ α.U) :
    g.1 u ∈ α.U :=
  g.2.1 ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩

private lemma aut_symm_mem_V {α : AugShape} (g : α.autGroup) {v : Fin α.v} (hv : v ∈ α.V) :
    g.1.symm v ∈ α.V := by
  have hv' : v ∈ α.V.map g.1.toEmbedding := g.2.2.1.symm ▸ hv
  obtain ⟨w, hw, hwEq⟩ := Finset.mem_map.mp hv'
  simp only [Equiv.coe_toEmbedding] at hwEq
  rw [← hwEq, Equiv.symm_apply_apply]; exact hw

/-- A pattern `P` is forward-normalized if for every `j : Fin m`, `(P.gluingEquiv j).symm` is
strictly increasing on `(α j.succ).dormantVerts` (`psdness.tex:1022`). -/
def IsFwdNormalized {m : ℕ} {α : Fin (m + 1) → AugShape} (P : AugIntersectionPattern α) : Prop :=
  ∀ (j : Fin m) (u₁ u₂ : (α j.succ).U),
    u₁.1 ∈ (α j.succ).dormantVerts → u₂.1 ∈ (α j.succ).dormantVerts → u₁.1 < u₂.1 →
      ((P.gluingEquiv j).symm u₁).1 < ((P.gluingEquiv j).symm u₂).1

/-- Every `AugIntersectionPattern α` on permissible shapes is `PatternEquiv` to a forward-normalized
pattern (normalizing sequentially `j = 0, …, m - 1` via permutations of `Dormant(α_{j+1})`). -/
theorem exists_fwdNormalized {m : ℕ} {α : Fin (m + 1) → AugShape}
    (hperm : ∀ i, (α i).HasPermissibleIndicators) (P : AugIntersectionPattern α) :
    ∃ P' : AugIntersectionPattern α, PatternEquiv P P' ∧ P'.IsFwdNormalized := by
  classical
  have hstep : ∀ (j : Fin m) (gprev : (α j.castSucc).autGroup),
      ∃ gnext : (α j.succ).autGroup,
        ∀ (u₁ u₂ : (α j.succ).U),
          u₁.1 ∈ (α j.succ).dormantVerts → u₂.1 ∈ (α j.succ).dormantVerts → u₁.1 < u₂.1 →
            gprev.1.symm ((P.gluingEquiv j).symm ⟨gnext.1 u₁.1, aut_mem_U gnext u₁.2⟩).1 <
            gprev.1.symm ((P.gluingEquiv j).symm ⟨gnext.1 u₂.1, aut_mem_U gnext u₂.2⟩).1 := by
    intro j gprev
    let D := (α j.succ).dormantVerts
    have hDU : D ⊆ (α j.succ).U :=
      (Finset.filter_subset _ _).trans Finset.inter_subset_left
    let targetFn : D → Fin (α j.castSucc).v := fun u ↦
      gprev.1.symm ((P.gluingEquiv j).symm ⟨u.1, hDU u.2⟩).1
    have htinj : Function.Injective targetFn := fun u₁ u₂ h ↦ by
      have h1 : (⟨u₁.1, hDU u₁.2⟩ : (α j.succ).U) = ⟨u₂.1, hDU u₂.2⟩ :=
        (P.gluingEquiv j).symm.injective (Subtype.ext (gprev.1.symm.injective h))
      exact Subtype.ext (congrArg (fun x : (α j.succ).U ↦ x.1) h1)
    let S : Finset (Fin (α j.castSucc).v) := Finset.univ.image targetFn
    have hScard : S.card = D.card := by
      rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_coe]
    let eD : Fin D.card ≃o D := D.orderIsoOfFin rfl
    let eS : Fin D.card ≃o S := S.orderIsoOfFin hScard
    have hpre : ∀ y : S, ∃ w : D, targetFn w = y.1 := fun ⟨y, hy⟩ ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hy; exact ⟨w, hw⟩
    let τfn : D → D := fun u ↦ Classical.choose (hpre (eS (eD.symm u)))
    have hτspec : ∀ u : D, targetFn (τfn u) = (eS (eD.symm u)).1 :=
      fun u ↦ Classical.choose_spec (hpre (eS (eD.symm u)))
    have hτinj : Function.Injective τfn := fun u₁ u₂ h ↦ by
      have h1 : (eS (eD.symm u₁)).1 = (eS (eD.symm u₂)).1 := by
        rw [← hτspec u₁, ← hτspec u₂, h]
      exact eD.symm.injective (eS.injective (Subtype.ext h1))
    let τ : Equiv.Perm D := Equiv.ofBijective τfn (Finite.injective_iff_bijective.mp hτinj)
    let σ : Equiv.Perm (Fin (α j.succ).v) := Equiv.Perm.ofSubtype τ
    have hσaut : σ ∈ (α j.succ).autGroup :=
      AugShape.perm_supported_dormant_mem_autGroup (hperm j.succ) σ
        (fun x hx ↦ Equiv.Perm.ofSubtype_apply_of_not_mem τ hx)
    refine ⟨⟨σ, hσaut⟩, fun u₁ u₂ hu₁ hu₂ hlt ↦ ?_⟩
    have h1 : gprev.1.symm ((P.gluingEquiv j).symm ⟨σ u₁.1, aut_mem_U ⟨σ, hσaut⟩ u₁.2⟩).1 =
        (eS (eD.symm ⟨u₁.1, hu₁⟩)).1 := by
      have hσ1 : σ u₁.1 = (τfn ⟨u₁.1, hu₁⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem τ hu₁
      simpa only [targetFn, hσ1] using hτspec ⟨u₁.1, hu₁⟩
    have h2 : gprev.1.symm ((P.gluingEquiv j).symm ⟨σ u₂.1, aut_mem_U ⟨σ, hσaut⟩ u₂.2⟩).1 =
        (eS (eD.symm ⟨u₂.1, hu₂⟩)).1 := by
      have hσ2 : σ u₂.1 = (τfn ⟨u₂.1, hu₂⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem τ hu₂
      simpa only [targetFn, hσ2] using hτspec ⟨u₂.1, hu₂⟩
    rw [h1, h2]
    have hlt' : (⟨u₁.1, hu₁⟩ : D) < ⟨u₂.1, hu₂⟩ := hlt
    exact eS.strictMono (eD.symm.strictMono hlt')
  have hprefix : ∀ (r : ℕ), r ≤ m →
      ∃ g : ∀ i : Fin (m + 1), (α i).autGroup,
        ∀ (j : Fin m), j.1 < r →
          ∀ (u₁ u₂ : (α j.succ).U),
            u₁.1 ∈ (α j.succ).dormantVerts → u₂.1 ∈ (α j.succ).dormantVerts → u₁.1 < u₂.1 →
              (g j.castSucc).1.symm
                ((P.gluingEquiv j).symm ⟨(g j.succ).1 u₁.1, aut_mem_U _ u₁.2⟩).1 <
              (g j.castSucc).1.symm
                ((P.gluingEquiv j).symm ⟨(g j.succ).1 u₂.1, aut_mem_U _ u₂.2⟩).1 := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun _ ↦ 1, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ r ih =>
      intro hr
      obtain ⟨g₀, hg₀⟩ := ih (by omega)
      let jr : Fin m := ⟨r, by omega⟩
      obtain ⟨gnext, hgnext⟩ := hstep jr (g₀ jr.castSucc)
      let g' : ∀ i : Fin (m + 1), (α i).autGroup := fun i ↦
        if hi : i = jr.succ then hi ▸ gnext else g₀ i
      refine ⟨g', fun j hj u₁ u₂ hu₁ hu₂ hlt ↦ ?_⟩
      have hcast_ne : j.castSucc ≠ jr.succ := by
        intro hEq; have := congrArg Fin.val hEq; simp [jr] at this; omega
      have hcast_eq : g' j.castSucc = g₀ j.castSucc := by simp [g', hcast_ne]
      by_cases hjlt : j.1 < r
      · have hsucc_ne : j.succ ≠ jr.succ := by
          intro hEq; have := congrArg Fin.val hEq; simp [jr] at this; omega
        have hsucc_eq : g' j.succ = g₀ j.succ := by simp [g', hsucc_ne]
        simpa only [hcast_eq, hsucc_eq] using hg₀ j hjlt u₁ u₂ hu₁ hu₂ hlt
      · have hjEq : j = jr := Fin.ext (by simp [jr]; omega)
        subst hjEq
        have hsucc_eq : g' jr.succ = gnext := by simp [g']
        simpa only [hcast_eq, hsucc_eq] using hgnext u₁ u₂ hu₁ hu₂ hlt
  obtain ⟨g, hg_mono⟩ := hprefix m (le_refl m)
  refine ⟨actPattern g P, ⟨g, rfl⟩, fun j u₁ u₂ hu₁ hu₂ hlt ↦ ?_⟩
  have hEq_gl : ∀ u : (α j.succ).U,
      ((actPattern g P).gluingEquiv j).symm u =
        ⟨(g j.castSucc).1.symm
          ((P.gluingEquiv j).symm ⟨(g j.succ).1 u.1, aut_mem_U _ u.2⟩).1,
          aut_symm_mem_V _ ((P.gluingEquiv j).symm ⟨(g j.succ).1 u.1, aut_mem_U _ u.2⟩).2⟩ :=
    fun u ↦ by
    apply ((actPattern g P).gluingEquiv j).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have hpart := (actPattern g P).gluingEquiv_part j
      ⟨(g j.castSucc).1.symm
        ((P.gluingEquiv j).symm ⟨(g j.succ).1 u.1, aut_mem_U _ u.2⟩).1,
        aut_symm_mem_V _ ((P.gluingEquiv j).symm ⟨(g j.succ).1 u.1, aut_mem_U _ u.2⟩).2⟩
    have hpart_act : ∀ z₁ z₂, (actPattern g P).part.part z₁ = (actPattern g P).part.part z₂ ↔
        P.part.part ⟨z₁.1, (g z₁.1).1 z₁.2⟩ = P.part.part ⟨z₂.1, (g z₂.1).1 z₂.2⟩ := fun z₁ z₂ ↦ by
      simp only [actPattern]
      rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
        Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    have h1 := (hpart_act _ _).mp hpart
    simp only [Equiv.apply_symm_apply] at h1
    have h2 := P.gluingEquiv_part j ((P.gluingEquiv j).symm ⟨(g j.succ).1 u.1, aut_mem_U _ u.2⟩)
    rw [Equiv.apply_symm_apply] at h2
    exact ((g j.succ).1.injective (P.inj_within j.succ _ _ (h1.trans h2.symm))).symm
  rw [hEq_gl u₁, hEq_gl u₂]
  exact hg_mono j j.2 u₁ u₂ hu₁ hu₂ hlt

/-- **Forward bound** on the number of forward-normalized `AugIntersectionPattern`s with `k`
intersections (`≤ D_SoS^{∑_{j≥1} |U_j \ Dormant_j|} · 2^{∑_i |V_i \ U_i|} · (3 D_V)^k`). -/
theorem card_fwdNormalized_le {m D_SoS D_V k : ℕ}
    {α : Fin (m + 1) → AugShape}
    (hU : ∀ i : Fin (m + 1), (α i).U.card ≤ D_SoS)
    (hDV : Fintype.card (GluedVerts α) ≤ 3 * D_V) :
    (@Finset.filter _ (fun P : AugIntersectionPattern α ↦
      P.IsFwdNormalized ∧ P.numIntersections = k) (Classical.decPred _) Finset.univ).card ≤
      D_SoS ^ (∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card) *
        2 ^ (∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card) * (3 * D_V) ^ k := by
  classical
  -- Step 1: Bound the number of forward-normalized gluing bijections at each step `j`.
  let ValidGluing (j : Fin m) := { φ : (α j.castSucc).V ≃ (α j.succ).U //
    ∀ u₁ u₂ : (α j.succ).U, u₁.1 ∈ (α j.succ).dormantVerts → u₂.1 ∈ (α j.succ).dormantVerts →
      u₁.1 < u₂.1 → (φ.symm u₁).1 < (φ.symm u₂).1 }
  have hgl_card : ∀ j : Fin m, Fintype.card (ValidGluing j) ≤
      D_SoS ^ ((α j.succ).U \ (α j.succ).dormantVerts).card := by
    intro j
    let NonD := (α j.succ).U \ (α j.succ).dormantVerts
    have hNonD_sub : NonD ⊆ (α j.succ).U := Finset.sdiff_subset
    -- Map `φ ↦ restriction of φ.symm to NonD` (injective because `φ.symm` on `Dormant` is uniquely
    -- determined as the strictly increasing bijection onto the complement!)
    let enc : ValidGluing j → (NonD → (α j.castSucc).V) :=
      fun ⟨φ, _⟩ u ↦ φ.symm ⟨u.1, hNonD_sub u.2⟩
    have henc_inj : Function.Injective enc := by
      rintro ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ hEq
      apply Subtype.ext; apply Equiv.symm_bijective.injective; apply Equiv.ext; intro u
      by_cases huD : u.1 ∈ (α j.succ).dormantVerts
      · -- Both `φ₁.symm` and `φ₂.symm` are strictly increasing bijections from `D` onto the
        -- SAME complement `Finset.univ \ (NonD.image enc)`!
        let D := (α j.succ).dormantVerts
        have hDU : D ⊆ (α j.succ).U :=
          (Finset.filter_subset _ _).trans Finset.inter_subset_left
        let S₁ : Finset (Fin (α j.castSucc).v) :=
          D.attach.image fun x ↦ (φ₁.symm ⟨x.1, hDU x.2⟩).1
        let S₂ : Finset (Fin (α j.castSucc).v) :=
          D.attach.image fun x ↦ (φ₂.symm ⟨x.1, hDU x.2⟩).1
        have hS_eq : S₁ = S₂ := by
          ext w
          have hmem_iff : ∀ (φ : (α j.castSucc).V ≃ (α j.succ).U),
              w ∈ D.attach.image (fun x ↦ (φ.symm ⟨x.1, hDU x.2⟩).1) ↔
                ∃ hw : w ∈ (α j.castSucc).V, (φ ⟨w, hw⟩).1 ∈ D := fun φ ↦ by
            simp only [Finset.mem_image, Finset.mem_attach, true_and]
            constructor
            · rintro ⟨⟨x, hx⟩, rfl⟩
              exact ⟨(φ.symm ⟨x, hDU hx⟩).2, by simpa using hx⟩
            · rintro ⟨hw, hφD⟩
              refine ⟨⟨(φ ⟨w, hw⟩).1, hφD⟩, ?_⟩
              exact congrArg Subtype.val (φ.symm_apply_apply ⟨w, hw⟩)
          rw [hmem_iff φ₁, hmem_iff φ₂]
          have hnot : ∀ (hw : w ∈ (α j.castSucc).V),
              (φ₁ ⟨w, hw⟩).1 ∉ D ↔ (φ₂ ⟨w, hw⟩).1 ∉ D := fun hw ↦ by
            constructor <;> intro hnotD
            · have hmemND : (φ₁ ⟨w, hw⟩).1 ∈ NonD :=
                Finset.mem_sdiff.mpr ⟨(φ₁ ⟨w, hw⟩).2, hnotD⟩
              have he := congrFun hEq ⟨(φ₁ ⟨w, hw⟩).1, hmemND⟩
              dsimp only [enc] at he
              have h1 : φ₁.symm ⟨(φ₁ ⟨w, hw⟩).1, hNonD_sub hmemND⟩ = ⟨w, hw⟩ :=
                φ₁.symm_apply_apply ⟨w, hw⟩
              rw [h1] at he
              have h2 := congrArg φ₂ he.symm
              rw [Equiv.apply_symm_apply] at h2
              have h2v : (φ₁ ⟨w, hw⟩).1 = (φ₂ ⟨w, hw⟩).1 := congrArg Subtype.val h2
              rw [← h2v]; exact hnotD
            · have hmemND : (φ₂ ⟨w, hw⟩).1 ∈ NonD :=
                Finset.mem_sdiff.mpr ⟨(φ₂ ⟨w, hw⟩).2, hnotD⟩
              have he := congrFun hEq ⟨(φ₂ ⟨w, hw⟩).1, hmemND⟩
              dsimp only [enc] at he
              have h2 : φ₂.symm ⟨(φ₂ ⟨w, hw⟩).1, hNonD_sub hmemND⟩ = ⟨w, hw⟩ :=
                φ₂.symm_apply_apply ⟨w, hw⟩
              rw [h2] at he
              have h1 := congrArg φ₁ he
              rw [Equiv.apply_symm_apply] at h1
              have h1v : (φ₂ ⟨w, hw⟩).1 = (φ₁ ⟨w, hw⟩).1 := congrArg Subtype.val h1
              rw [← h1v]; exact hnotD
          exact ⟨fun ⟨hw, hD1⟩ ↦ ⟨hw, by by_contra h2; exact (hnot hw).mpr h2 hD1⟩,
            fun ⟨hw, hD2⟩ ↦ ⟨hw, by by_contra h1; exact (hnot hw).mp h1 hD2⟩⟩
        -- Two strictly increasing bijections from `D` onto `S₁ = S₂` must be equal!
        have hlt_count : ∀ (φ : (α j.castSucc).V ≃ (α j.succ).U),
            (∀ a b : (α j.succ).U, a.1 ∈ D → b.1 ∈ D → a.1 < b.1 → (φ.symm a).1 < (φ.symm b).1) →
            (D.filter fun x ↦ x < u.1).card =
              ((D.attach.image fun x ↦ (φ.symm ⟨x.1, hDU x.2⟩).1).filter
                fun w ↦ w < (φ.symm u).1).card := fun φ hmono ↦ by
          refine Finset.card_bij (fun x hx ↦ (φ.symm ⟨x, hDU (Finset.mem_filter.mp hx).1⟩).1)
            ?_ ?_ ?_
          · intro x hx
            obtain ⟨hxD, hxlt⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨x, hxD⟩, Finset.mem_attach _ _,
              rfl⟩,
              hmono ⟨x, hDU hxD⟩ u hxD huD hxlt⟩
          · intro x₁ hx₁ x₂ hx₂ hEqx
            exact congrArg Subtype.val (φ.symm.injective (Subtype.ext hEqx))
          · intro w hw
            obtain ⟨hwS, hwlt⟩ := Finset.mem_filter.mp hw
            obtain ⟨⟨x, hxD⟩, _, rfl⟩ := Finset.mem_image.mp hwS
            refine ⟨x, Finset.mem_filter.mpr ⟨hxD, ?_⟩, rfl⟩
            rcases lt_trichotomy x u.1 with h | rfl | h
            · exact h
            · exact (lt_irrefl _ hwlt).elim
            · exact (lt_asymm hwlt (hmono u ⟨x, hDU hxD⟩ huD hxD h)).elim
        have hc1 := hlt_count φ₁ h₁
        have hc2 := hlt_count φ₂ h₂
        change _ = (S₁.filter fun w ↦ w < (φ₁.symm u).1).card at hc1
        change _ = (S₂.filter fun w ↦ w < (φ₂.symm u).1).card at hc2
        rw [← hS_eq] at hc2
        have hEq_cnt : (S₁.filter fun w ↦ w < (φ₁.symm u).1).card =
            (S₁.filter fun w ↦ w < (φ₂.symm u).1).card := hc1.symm.trans hc2
        have hm1 : (φ₁.symm u).1 ∈ S₁ :=
          Finset.mem_image.mpr ⟨⟨u.1, huD⟩, Finset.mem_attach _ _, rfl⟩
        have hm2 : (φ₂.symm u).1 ∈ S₁ := by
          rw [hS_eq]; exact Finset.mem_image.mpr ⟨⟨u.1, huD⟩, Finset.mem_attach _ _, rfl⟩
        apply Subtype.ext
        rcases lt_trichotomy (φ₁.symm u).1 (φ₂.symm u).1 with hlt | hEqv | hgt
        · have hsub : S₁.filter (fun w ↦ w < (φ₁.symm u).1) ⊂
              S₁.filter (fun w ↦ w < (φ₂.symm u).1) :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨fun w hw ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hlt⟩,
              fun hEqf ↦ by
                have : (φ₁.symm u).1 ∈ S₁.filter (fun w ↦ w < (φ₁.symm u).1) := by
                  rw [hEqf]; exact Finset.mem_filter.mpr ⟨hm1, hlt⟩
                exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
          exact (ne_of_lt (Finset.card_lt_card hsub) hEq_cnt).elim
        · exact hEqv
        · have hsub : S₁.filter (fun w ↦ w < (φ₂.symm u).1) ⊂
              S₁.filter (fun w ↦ w < (φ₁.symm u).1) :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨fun w hw ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hgt⟩,
              fun hEqf ↦ by
                have : (φ₂.symm u).1 ∈ S₁.filter (fun w ↦ w < (φ₂.symm u).1) := by
                  rw [hEqf]; exact Finset.mem_filter.mpr ⟨hm2, hgt⟩
                exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
          exact (ne_of_gt (Finset.card_lt_card hsub) hEq_cnt).elim
      · exact congrFun hEq ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huD⟩⟩
    by_cases hne : Nonempty (ValidGluing j)
    · obtain ⟨⟨φ, _⟩⟩ := hne
      have hV_le : (α j.castSucc).V.card ≤ D_SoS := by
        have hEq := Fintype.card_congr φ
        simp only [Fintype.card_coe] at hEq
        exact hEq ▸ hU j.succ
      calc Fintype.card (ValidGluing j)
          ≤ Fintype.card (NonD → (α j.castSucc).V) := Fintype.card_le_of_injective enc henc_inj
        _ = (α j.castSucc).V.card ^ NonD.card := by simp [Fintype.card_coe]
        _ ≤ D_SoS ^ NonD.card := Nat.pow_le_pow_left hV_le _
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
      exact Nat.zero_le _
  -- Step 2: Partition encoding on `GluedVerts α` putting `(α 0).U` first (`Finset.univ \ U` non-U).
  let NonU := { x : Fin (α 0).v // x ∉ (α 0).U } ⊕
    Σ j : Fin m, { x : Fin (α j.succ).v // x ∉ (α j.succ).U }
  have hNonU_card : Fintype.card NonU = ∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card := by
    simp only [NonU, Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_succ]
    congr 1
    · rw [← Fintype.card_coe]; exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eG : GluedVerts α ≃ Fin (Fintype.card (GluedVerts α)) := Fintype.equivFin (GluedVerts α)
  -- Order `GluedVerts α` putting `(α 0).U` first, then `NonU`!
  let toGlued : (α 0).U ⊕ NonU ≃ GluedVerts α :=
    { toFun := fun
        | Sum.inl u => Sum.inl u.1
        | Sum.inr (Sum.inl u) => Sum.inl u.1
        | Sum.inr (Sum.inr x) => Sum.inr x
      invFun := fun
        | Sum.inl u => if hu : u ∈ (α 0).U then Sum.inl ⟨u, hu⟩ else Sum.inr (Sum.inl ⟨u, hu⟩)
        | Sum.inr x => Sum.inr (Sum.inr x)
      left_inv := fun x ↦ by
        rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ | x
        · simp [hu]
        · simp [hu]
        · rfl
      right_inv := fun x ↦ by
        rcases x with u | x
        · by_cases hu : u ∈ (α 0).U <;> simp [hu]
        · rfl }
  let ordG : GluedVerts α ≃ Fin (Fintype.card (GluedVerts α)) :=
    (toGlued.symm.trans ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans
      finSumFinEquiv)).trans (finCongr (by
        have := Fintype.card_congr toGlued
        simpa [Fintype.card_sum] using this))
  let ValidP := Finset.univ.filter fun P : AugIntersectionPattern α ↦
    P.IsFwdNormalized ∧ P.numIntersections = k
  -- For each `P ∈ ValidP`, encode `(gluingEquivs, nonRootSet : Finset NonU, rootMap : Fin k →
  -- GluedVerts α)`
  let Code := (∀ j : Fin m, ValidGluing j) ×
    { S : Finset NonU // S.card = k } × (Fin k → GluedVerts α)
  let nonRootSet (P : AugIntersectionPattern α) : Finset NonU :=
    Finset.univ.filter fun x ↦
      ∃ y : GluedVerts α, gluedProj P y = gluedProj P (toGlued (Sum.inr x)) ∧
        ordG y < ordG (toGlued (Sum.inr x))
  have hnonRoot_card : ∀ P ∈ ValidP, (nonRootSet P).card = k := by
    intro P hP
    have hk : P.numIntersections = k := (Finset.mem_filter.mp hP).2.2
    -- Every block `B ∈ P.part.parts` has a UNIQUE minimum element under `ordG`, and every element
    -- of
    -- `(α 0).U` IS the minimum of its block (since `(α 0).U` comes first and `P.inj_within 0`!).
    let roots : Finset (GluedVerts α) := Finset.univ.filter fun g ↦
      ∀ y : GluedVerts α, gluedProj P y = gluedProj P g → ordG g ≤ ordG y
    have hroots_card : roots.card = P.part.parts.card := by
      rw [← Fintype.card_coe P.part.parts, ← Finset.card_univ]
      refine Finset.card_bij (fun g _ ↦ gluedProj P g) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro g₁ h₁ g₂ h₂ hEq
        have hl1 := (Finset.mem_filter.mp h₁).2 g₂ hEq.symm
        have hl2 := (Finset.mem_filter.mp h₂).2 g₁ hEq
        exact ordG.injective (le_antisymm hl1 hl2)
      · intro B _
        have hfib_ne : (Finset.univ.filter fun y : GluedVerts α ↦ gluedProj P y = B).Nonempty := by
          obtain ⟨y, hy⟩ := gluedProj_surjective P B
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
        obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image _ ordG hfib_ne
        obtain ⟨_, hgB⟩ := Finset.mem_filter.mp hg
        exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦
          hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.trans hgB⟩)⟩, hgB⟩
    have hU_roots : ∀ u : (α 0).U, toGlued (Sum.inl u) ∈ roots := fun u ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩
      cases hy' : toGlued.symm y with
      | inl u' =>
        have hy_eq : y = toGlued (Sum.inl u') := by
          have := congrArg toGlued hy'; rwa [Equiv.apply_symm_apply] at this
        have hy_inl : y = Sum.inl u'.1 := hy_eq
        rw [hy_inl] at hy
        have huEq : u'.1 = u.1 := P.inj_within 0 u'.1 u.1 (congrArg Subtype.val hy)
        have : y = toGlued (Sum.inl u) := by rw [hy_inl, huEq]; rfl
        rw [this]
      | inr x =>
        rw [Fin.le_def]
        simp only [ordG, Equiv.trans_apply, Equiv.symm_apply_apply, hy', Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
        omega
    have hbij : (nonRootSet P).card = (Finset.univ \ roots).card := by
      refine Finset.card_bij (fun x _ ↦ toGlued (Sum.inr x)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨y, hy, hlt⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr ↦ ?_⟩
        exact not_le_of_gt hlt ((Finset.mem_filter.mp hr).2 y hy)
      · intro x₁ _ x₂ _ hEq
        exact Sum.inr.inj (toGlued.injective hEq)
      · intro g hg
        have hnotr := (Finset.mem_sdiff.mp hg).2
        cases hg' : toGlued.symm g with
        | inl u =>
          have : g = toGlued (Sum.inl u) := by
            have := congrArg toGlued hg'; rwa [Equiv.apply_symm_apply] at this
          exact (hnotr (this ▸ hU_roots u)).elim
        | inr x =>
          have hgx : toGlued (Sum.inr x) = g := by
            have := congrArg toGlued hg'; rw [Equiv.apply_symm_apply] at this; exact this.symm
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgx⟩
          simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
            not_le] at hnotr
          obtain ⟨y, hy, hlt⟩ := hnotr
          exact ⟨y, hgx.symm ▸ hy, hgx.symm ▸ hlt⟩
    rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hroots_card]
    exact hk
  let rootOf (P : AugIntersectionPattern α) (g : GluedVerts α) : GluedVerts α :=
    Classical.choose (Finset.exists_min_image
      (Finset.univ.filter fun y : GluedVerts α ↦ gluedProj P y = gluedProj P g) ordG
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have hroot_spec : ∀ P g, gluedProj P (rootOf P g) = gluedProj P g ∧
      ∀ y, gluedProj P y = gluedProj P g → ordG (rootOf P g) ≤ ordG y := fun P g ↦ by
    have hs := Classical.choose_spec (Finset.exists_min_image
      (Finset.univ.filter fun y : GluedVerts α ↦ gluedProj P y = gluedProj P g) ordG
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    exact ⟨(Finset.mem_filter.mp hs.1).2,
      fun y hy ↦ hs.2 y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩
  let encP : ValidP → Code := fun ⟨P, hP⟩ ↦
    let S : { S : Finset NonU // S.card = k } := ⟨nonRootSet P, hnonRoot_card P hP⟩
    let eS : Fin k ≃ S.1 := S.1.equivFin.symm.trans (Equiv.refl _) |> fun _ ↦
      (S.1.equivFin.trans (finCongr S.2)).symm
    (fun j ↦ ⟨P.gluingEquiv j, (Finset.mem_filter.mp hP).2.1 j⟩,
     S,
     fun i ↦ rootOf P (toGlued (Sum.inr (eS i).1)))
  have hencP_inj : Function.Injective encP := by
    rintro ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ hEq
    have hgl : ∀ j : Fin m, P₁.gluingEquiv j = P₂.gluingEquiv j := fun j ↦
      congrArg Subtype.val (congrFun (congrArg Prod.fst hEq) j)
    have hS : nonRootSet P₁ = nonRootSet P₂ :=
      congrArg Subtype.val (congrArg (fun x : Code ↦ x.2.1) hEq)
    -- `rootOf P₁ g = rootOf P₂ g` for EVERY `g : GluedVerts α`!
    have hroot_eq : ∀ g : GluedVerts α, rootOf P₁ g = rootOf P₂ g := by
      intro g
      have hmin_self : ∀ P, (¬ ∃ y, gluedProj P y = gluedProj P g ∧ ordG y < ordG g) →
          rootOf P g = g := fun P hno ↦ by
        apply ordG.injective; apply le_antisymm
        · exact (hroot_spec P g).2 g rfl
        · by_contra hlt; push Not at hlt
          exact hno ⟨rootOf P g, (hroot_spec P g).1, hlt⟩
      cases hg : toGlued.symm g with
      | inl u =>
        have hgu : g = toGlued (Sum.inl u) := by
          have := congrArg toGlued hg; rwa [Equiv.apply_symm_apply] at this
        have hno : ∀ P, ¬ ∃ y, gluedProj P y = gluedProj P g ∧ ordG y < ordG g := by
          rintro P ⟨y, hy, hlt⟩
          rw [hgu] at hy hlt
          cases hy' : toGlued.symm y with
          | inl u' =>
            have hy_eq : y = toGlued (Sum.inl u') := by
              have := congrArg toGlued hy'; rwa [Equiv.apply_symm_apply] at this
            have hy_inl : y = Sum.inl u'.1 := hy_eq
            rw [hy_inl] at hy
            have huEq : u'.1 = u.1 := P.inj_within 0 u'.1 u.1 (congrArg Subtype.val hy)
            have : y = toGlued (Sum.inl u) := by rw [hy_inl, huEq]; rfl
            rw [this] at hlt; exact lt_irrefl _ hlt
          | inr x =>
            have hge : ordG (toGlued (Sum.inl u)) ≤ ordG y := by
              rw [Fin.le_def]
              simp only [ordG, Equiv.trans_apply, Equiv.symm_apply_apply, hy',
                Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            exact not_lt_of_ge hge hlt
        rw [hmin_self P₁ (hno P₁), hmin_self P₂ (hno P₂)]
      | inr x =>
        have hgx : g = toGlued (Sum.inr x) := by
          have := congrArg toGlued hg; rwa [Equiv.apply_symm_apply] at this
        by_cases hx : x ∈ nonRootSet P₁
        · have hx₂ : x ∈ nonRootSet P₂ := hS ▸ hx
          have hrm := congrArg (fun c : Code ↦ c.2.2) hEq
          dsimp only [encP] at hrm
          have hcast : ∀ (S₁ S₂ : { S : Finset NonU // S.card = k })
              (f₁ f₂ : Fin k → GluedVerts α), S₁ = S₂ → f₁ = f₂ →
              ∀ (hx₁ : x ∈ S₁.1) (hx₂ : x ∈ S₂.1),
                f₁ ((S₁.1.equivFin.trans (finCongr S₁.2)) ⟨x, hx₁⟩) =
                f₂ ((S₂.1.equivFin.trans (finCongr S₂.2)) ⟨x, hx₂⟩) := by
            rintro S _ f _ rfl rfl _ _; rfl
          have h1 := hcast ⟨nonRootSet P₁, hnonRoot_card P₁ h₁⟩
            ⟨nonRootSet P₂, hnonRoot_card P₂ h₂⟩ _ _ (Subtype.ext hS) hrm hx hx₂
          simp only [Equiv.symm_apply_apply] at h1
          rw [hgx]; exact h1
        · have hx₂ : x ∉ nonRootSet P₂ := hS ▸ hx
          have hno1 : ¬ ∃ y, gluedProj P₁ y = gluedProj P₁ g ∧ ordG y < ordG g := fun h ↦
            hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx ▸ h⟩)
          have hno2 : ¬ ∃ y, gluedProj P₂ y = gluedProj P₂ g ∧ ordG y < ordG g := fun h ↦
            hx₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx ▸ h⟩)
          rw [hmin_self P₁ hno1, hmin_self P₂ hno2]
    -- Equal `rootOf` + equal `gluingEquiv` implies equal `part.part` everywhere!
    have hglued_iff : ∀ g₁ g₂ : GluedVerts α,
        gluedProj P₁ g₁ = gluedProj P₁ g₂ ↔ gluedProj P₂ g₁ = gluedProj P₂ g₂ := fun g₁ g₂ ↦ by
      have hroot_iff : ∀ P, gluedProj P g₁ = gluedProj P g₂ ↔ rootOf P g₁ = rootOf P g₂ :=
        fun P ↦ by
        constructor
        · intro hEq'
          apply ordG.injective; apply le_antisymm
          · exact (hroot_spec P g₁).2 (rootOf P g₂) ((hroot_spec P g₂).1.trans hEq'.symm)
          · exact (hroot_spec P g₂).2 (rootOf P g₁) ((hroot_spec P g₁).1.trans hEq')
        · intro hEq'
          rw [← (hroot_spec P g₁).1, ← (hroot_spec P g₂).1, hEq']
      rw [hroot_iff P₁, hroot_iff P₂, hroot_eq g₁, hroot_eq g₂]
    -- Lift from `GluedVerts α` to all of `VertSum` by induction on `i : Fin (m + 1)`!
    have hlift : ∀ z : VertSum (fun i ↦ (α i).toShape),
        ∃ g : GluedVerts α,
          P₁.part.part z = (gluedProj P₁ g).1 ∧ P₂.part.part z = (gluedProj P₂ g).1 := by
      rintro ⟨⟨r, hr⟩, u⟩
      induction r with
      | zero => exact ⟨Sum.inl u, rfl, rfl⟩
      | succ j ih =>
        by_cases hu : u ∈ (α ⟨j + 1, hr⟩).U
        · let j' : Fin m := ⟨j, by omega⟩
          let v := (P₁.gluingEquiv j').symm ⟨u, hu⟩
          obtain ⟨g, hg1, hg2⟩ := ih (by omega) v.1
          have h1 := P₁.gluingEquiv_part j' v
          have h2 := P₂.gluingEquiv_part j' v
          rw [← hgl j', Equiv.apply_symm_apply] at h2
          rw [Equiv.apply_symm_apply] at h1
          exact ⟨g, h1.trans hg1, h2.trans hg2⟩
        · exact ⟨Sum.inr ⟨⟨j, by omega⟩, ⟨u, hu⟩⟩, rfl, rfl⟩
    have hker_all : ∀ z₁ z₂ : VertSum (fun i ↦ (α i).toShape),
        P₁.part.part z₁ = P₁.part.part z₂ ↔ P₂.part.part z₁ = P₂.part.part z₂ := fun z₁ z₂ ↦ by
      obtain ⟨g₁, h11, h21⟩ := hlift z₁
      obtain ⟨g₂, h12, h22⟩ := hlift z₂
      rw [h11, h12, h21, h22]
      exact ⟨fun h ↦ congrArg Subtype.val ((hglued_iff g₁ g₂).mp (Subtype.ext h)),
        fun h ↦ congrArg Subtype.val ((hglued_iff g₁ g₂).mpr (Subtype.ext h))⟩
    apply Subtype.ext; ext1; apply Finpartition.ext; ext B
    have hpart_eq : ∀ z, P₁.part.part z = P₂.part.part z := fun z ↦ by
      ext y
      rw [P₁.part.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ z),
        P₂.part.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ z)]
      exact hker_all y z
    constructor <;> intro hB
    · obtain ⟨z, _, rfl⟩ := P₁.part.part_surjOn hB
      rw [hpart_eq z]; exact P₂.part.part_mem.mpr (Finset.mem_univ z)
    · obtain ⟨z, _, rfl⟩ := P₂.part.part_surjOn hB
      rw [← hpart_eq z]; exact P₁.part.part_mem.mpr (Finset.mem_univ z)
  -- Step 3: Bound `Fintype.card Code`!
  have hcode_le : Fintype.card Code ≤
      D_SoS ^ (∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card) *
        2 ^ (∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card) * (3 * D_V) ^ k := by
    simp only [Code, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hA : ∏ j : Fin m, Fintype.card (ValidGluing j) ≤
        D_SoS ^ (∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun j _ ↦ hgl_card j)
    have hB : Fintype.card { S : Finset NonU // S.card = k } ≤
        2 ^ (∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card) := by
      calc Fintype.card { S : Finset NonU // S.card = k }
          ≤ Fintype.card (Finset NonU) :=
            Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = 2 ^ Fintype.card NonU := Fintype.card_finset
        _ = _ := by rw [hNonU_card]
    have hC : Fintype.card (GluedVerts α) ^ k ≤ (3 * D_V) ^ k := Nat.pow_le_pow_left hDV k
    rw [mul_assoc]
    exact Nat.mul_le_mul hA (Nat.mul_le_mul hB hC)
  have hle := Fintype.card_le_of_injective encP hencP_inj
  have hcard_eq : (@Finset.filter _ (fun P : AugIntersectionPattern α ↦
      P.IsFwdNormalized ∧ P.numIntersections = k) (Classical.decPred _) Finset.univ).card =
      Fintype.card ValidP := by
    rw [Fintype.card_coe]; congr 1; ext; simp [ValidP]
  rw [hcard_eq]; exact hle.trans hcode_le

/-- Reversing a tuple of augmented shapes `α_rev i = (α (Fin.rev i)).transpose`. -/
def revShapes {m : ℕ} (α : Fin (m + 1) → AugShape) : Fin (m + 1) → AugShape :=
  fun i ↦ (α i.rev).transpose

/-- **Lemma (`lem:count-nonequivalent-intersection-patterns`, `psdness.tex:1000-1078`)**:
for any composable tuple of permissible augmented shapes `α : Fin (m + 1) → AugShape` with
degrees `≤ D_SoS` (`D_SoS ≥ 1`) and `|GluedVerts α| ≤ 3 * D_V`, any pairwise non-equivalent
finset `Pset` of `AugIntersectionPattern α` with `k` intersections has cardinality at most
`(4 D_SoS)^{|V(τ_P)| - (|U_{τ_P}| + |V_{τ_P}|)/2 + k} * (3 D_V)^k`
(expressed cleanly via the common vertex excess `∑_i (|V(α_i)| - (|U_i| + |V_i|)/2)`). -/
theorem count_nonequivalent_intersection_patterns {m D_SoS D_V k : ℕ} (hD : 1 ≤ D_SoS)
    {α : Fin (m + 1) → AugShape}
    (hcomp : ∀ j : Fin m, (α j.castSucc).V.card = (α j.succ).U.card)
    (hperm : ∀ i : Fin (m + 1), (α i).HasPermissibleIndicators)
    (hU : ∀ i : Fin (m + 1), (α i).U.card ≤ D_SoS)
    (hV : ∀ i : Fin (m + 1), (α i).V.card ≤ D_SoS)
    (hDV : Fintype.card (GluedVerts α) ≤ 3 * D_V)
    (Pset : Finset (AugIntersectionPattern α))
    (hk : ∀ P ∈ Pset, P.numIntersections = k)
    (hnoneq : ∀ P₁ ∈ Pset, ∀ P₂ ∈ Pset, PatternEquiv P₁ P₂ → P₁ = P₂) :
    (Pset.card : ℝ) ≤
      (4 * (D_SoS : ℝ)) ^ (∑ i : Fin (m + 1),
        (((α i).v : ℝ) - (((α i).U.card + (α i).V.card : ℕ) : ℝ) / 2)) *
      ((3 * D_V : ℕ) : ℝ) ^ k := by
  classical
  have hDpos : (0 : ℝ) < D_SoS := by exact_mod_cast hD
  let revE : ∀ k : ℕ, Fin k ≃ Fin k := fun _ ↦ ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  -- Bound 1 (forward normalization on `α`):
  have hfwd : Pset.card ≤
      D_SoS ^ (∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card) *
        2 ^ (∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card) * (3 * D_V) ^ k := by
    let rep : AugIntersectionPattern α → AugIntersectionPattern α :=
      fun P ↦ Classical.choose (exists_fwdNormalized hperm P)
    have hrep_sub : Pset.card ≤ (Finset.univ.filter fun P : AugIntersectionPattern α ↦
        P.IsFwdNormalized ∧ P.numIntersections = k).card := by
      refine Finset.card_le_card_of_injOn rep ?_ ?_
      · intro P hP
        obtain ⟨⟨g, hEq⟩, hnorm⟩ := Classical.choose_spec (exists_fwdNormalized hperm P)
        have hkp : (rep P).numIntersections = k := by
          dsimp only [numIntersections, rep]
          rw [← hEq, actPattern_card_parts]; exact hk P hP
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnorm, hkp⟩
      · intro P₁ h₁ P₂ h₂ hEq
        obtain ⟨⟨g₁, hg₁⟩, _⟩ := Classical.choose_spec (exists_fwdNormalized hperm P₁)
        obtain ⟨⟨g₂, hg₂⟩, _⟩ := Classical.choose_spec (exists_fwdNormalized hperm P₂)
        -- `actPattern g₁ P₁ = actPattern g₂ P₂`, so `P₁` and `P₂` are `PatternEquiv`!
        have hact_eq : actPattern g₁ P₁ = actPattern g₂ P₂ := hg₁.trans (hEq.trans hg₂.symm)
        have heq_p : PatternEquiv P₁ P₂ := by
          refine ⟨fun i ↦ g₁ i * (g₂ i)⁻¹, ?_⟩
          have hker : ∀ (g : ∀ i, (α i).autGroup) (P : AugIntersectionPattern α) z₁ z₂,
              (actPattern g P).part.part z₁ = (actPattern g P).part.part z₂ ↔
              P.part.part ⟨z₁.1, (g z₁.1).1 z₁.2⟩ = P.part.part ⟨z₂.1, (g z₂.1).1 z₂.2⟩ :=
            fun g P z₁ z₂ ↦ by
              simp only [actPattern]
              rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁)
                (Finset.mem_univ z₂), Finpartition.mem_part_ofSetoid_iff_rel]
              exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
          have hker_eq : ∀ z₁ z₂,
              (actPattern (fun i ↦ g₁ i * (g₂ i)⁻¹) P₁).part.part z₁ =
                (actPattern (fun i ↦ g₁ i * (g₂ i)⁻¹) P₁).part.part z₂ ↔
              P₂.part.part z₁ = P₂.part.part z₂ := fun z₁ z₂ ↦ by
            rw [hker]
            have h1 := (hker g₁ P₁ ⟨z₁.1, (g₂ z₁.1)⁻¹.1 z₁.2⟩ ⟨z₂.1, (g₂ z₂.1)⁻¹.1 z₂.2⟩).symm
            have h2 := hker g₂ P₂ ⟨z₁.1, (g₂ z₁.1)⁻¹.1 z₁.2⟩ ⟨z₂.1, (g₂ z₂.1)⁻¹.1 z₂.2⟩
            rw [hact_eq] at h1
            have hmul : ∀ z : VertSum (fun i ↦ (α i).toShape),
                (g₁ z.1 * (g₂ z.1)⁻¹).1 z.2 = (g₁ z.1).1 ((g₂ z.1)⁻¹.1 z.2) := fun _ ↦ rfl
            have hinv : ∀ z : VertSum (fun i ↦ (α i).toShape),
                (g₂ z.1).1 ((g₂ z.1)⁻¹.1 z.2) = z.2 := fun z ↦ Equiv.apply_symm_apply _ _
            rw [hmul z₁, hmul z₂, h1, h2, hinv z₁, hinv z₂]
          ext1; apply Finpartition.ext; ext B
          have hpeq : ∀ z, (actPattern (fun i ↦ g₁ i * (g₂ i)⁻¹) P₁).part.part z =
              P₂.part.part z := fun z ↦ by
            ext y
            rw [(actPattern (fun i ↦ g₁ i * (g₂ i)⁻¹) P₁).part.mem_part_iff_part_eq_part
              (Finset.mem_univ y) (Finset.mem_univ z),
              P₂.part.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ z)]
            exact hker_eq y z
          constructor <;> intro hB
          · obtain ⟨z, _, rfl⟩ := (actPattern _ P₁).part.part_surjOn hB
            rw [hpeq z]; exact P₂.part.part_mem.mpr (Finset.mem_univ z)
          · obtain ⟨z, _, rfl⟩ := P₂.part.part_surjOn hB
            rw [← hpeq z]; exact (actPattern _ P₁).part.part_mem.mpr (Finset.mem_univ z)
        exact hnoneq P₁ h₁ P₂ h₂ heq_p
    exact hrep_sub.trans
      ((congrArg Finset.card (by ext; simp)).trans_le (card_fwdNormalized_le hU hDV))
  -- Bound 2 (backward normalization via reversing `α` to `β := revShapes α`)!
  have hdormant_tr : ∀ γ : AugShape, γ.transpose.dormantVerts = γ.dormantVerts := fun γ ↦ by
    have h1 : γ.transpose.dormantVerts =
        @Finset.filter _ (fun u ↦ ∀ e ∈ γ.E, u ∉ e.1) (Classical.decPred _) (γ.V ∩ γ.U) :=
      AugShape.dormantVerts_eq γ.transpose
    rw [h1, AugShape.dormantVerts_eq, Finset.inter_comm]
  let β := revShapes α
  have hβ_perm : ∀ i, (β i).HasPermissibleIndicators := fun i ↦ by
    have hD_eq : (β i).dormantVerts = (α i.rev).dormantVerts := hdormant_tr (α i.rev)
    refine ⟨fun σ hsupp ↦ (hperm i.rev).1 σ (hD_eq ▸ hsupp), ?_⟩
    have h1 : (β i).U ∩ (β i).V = (α i.rev).U ∩ (α i.rev).V := Finset.inter_comm _ _
    have h2 : (β i).U ∪ (β i).V = (α i.rev).U ∪ (α i.rev).V := Finset.union_comm _ _
    change (((β i).U ∩ (β i).V) \ (β i).dormantVerts).card ≤
      (Finset.univ \ ((β i).U ∪ (β i).V)).card
    rw [h1, h2, hD_eq]
    exact (hperm i.rev).2
  have hβ_U : ∀ i, (β i).U.card ≤ D_SoS := fun i ↦ hV i.rev
  have hβ_glued : Fintype.card (GluedVerts β) = Fintype.card (GluedVerts α) := by
    rw [card_gluedVerts β, card_gluedVerts α]
    have hv : ∑ i : Fin (m + 1), (β i).v = ∑ i : Fin (m + 1), (α i).v :=
      Equiv.sum_comp (revE (m + 1)) (fun i ↦ (α i).v)
    have hu : ∑ j : Fin m, (β j.succ).U.card = ∑ j : Fin m, (α j.succ).U.card := by
      calc ∑ j : Fin m, (β j.succ).U.card
          = ∑ j : Fin m, (α j.rev.castSucc).V.card := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change (α j.succ.rev).V.card = _
            rw [Fin.rev_succ]
        _ = ∑ j : Fin m, (α j.castSucc).V.card :=
            Equiv.sum_comp (revE m) (fun j : Fin m ↦ (α j.castSucc).V.card)
        _ = ∑ j : Fin m, (α j.succ).U.card := Finset.sum_congr rfl fun j _ ↦ hcomp j
    rw [hv, hu]
  have hsig_cast : ∀ {a b : Fin (m + 1)} (h : a = b) (u : Fin (α a).v),
      (⟨b, Fin.cast (congrArg (fun k ↦ (α k).v) h) u⟩ : VertSum fun k ↦ (α k).toShape) =
        ⟨a, u⟩ := by
    rintro a _ rfl u; rfl
  have hsig_cast_β : ∀ {a b : Fin (m + 1)} (h : a = b) (u : Fin (β a).v),
      (⟨b, Fin.cast (congrArg (fun k ↦ (β k).v) h) u⟩ : VertSum fun k ↦ (β k).toShape) =
        ⟨a, u⟩ := by
    rintro a _ rfl u; rfl
  have hmem_cast_U : ∀ {a b : Fin (m + 1)} (h : a = b) {u : Fin (α a).v},
      u ∈ (α a).U → Fin.cast (congrArg (fun k ↦ (α k).v) h) u ∈ (α b).U := by
    rintro a _ rfl u hu; exact hu
  have hmem_cast_V : ∀ {a b : Fin (m + 1)} (h : a = b) {u : Fin (α a).v},
      u ∈ (α a).V → Fin.cast (congrArg (fun k ↦ (α k).v) h) u ∈ (α b).V := by
    rintro a _ rfl u hu; exact hu
  -- Map `P : AugIntersectionPattern α` bijectively to `revPattern P : AugIntersectionPattern β`
  let revVert : VertSum (fun i ↦ (β i).toShape) ≃ VertSum (fun i ↦ (α i).toShape) :=
    { toFun := fun ⟨i, u⟩ ↦ ⟨i.rev, u⟩
      invFun := fun ⟨i, u⟩ ↦
        ⟨i.rev, Fin.cast (congrArg (fun k ↦ (α k).v) (Fin.rev_rev i).symm) u⟩
      left_inv := fun ⟨i, u⟩ ↦ hsig_cast_β (Fin.rev_rev i).symm u
      right_inv := fun ⟨i, u⟩ ↦ hsig_cast (Fin.rev_rev i).symm u }
  let revPat : AugIntersectionPattern α → AugIntersectionPattern β := fun P ↦ by
    let part := Finpartition.ofSetoid (Setoid.ker fun z ↦ P.part.part (revVert z))
    have hpe : ∀ z₁ z₂, part.part z₁ = part.part z₂ ↔
        P.part.part (revVert z₁) = P.part.part (revVert z₂) := fun z₁ z₂ ↦ by
      rw [← part.mem_part_iff_part_eq_part (Finset.mem_univ z₁) (Finset.mem_univ z₂),
        Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    refine ⟨part, fun i u v h ↦ P.inj_within i.rev u v ((hpe _ _).mp h), fun j ↦ ?_⟩
    have hb := P.boundary_eq j.rev
    have hrc : j.castSucc.rev = j.rev.succ := Fin.rev_castSucc j
    have hrs : j.succ.rev = j.rev.castSucc := Fin.rev_succ j
    ext B; simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      let v' : Fin (α j.rev.succ).v := Fin.cast (congrArg (fun k ↦ (α k).v) hrc) v
      have hv' : v' ∈ (α j.rev.succ).toShape.U := hmem_cast_U hrc hv
      have hmem : P.part.part ⟨j.rev.succ, v'⟩ ∈
          (α j.rev.castSucc).toShape.V.image (fun w ↦ P.part.part ⟨j.rev.castSucc, w⟩) := by
        rw [hb]; exact Finset.mem_image.mpr ⟨v', hv', rfl⟩
      obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp hmem
      let w' : Fin (β j.succ).toShape.v := Fin.cast (congrArg (fun k ↦ (α k).v) hrs.symm) w
      have hw' : w' ∈ (β j.succ).toShape.U := hmem_cast_V hrs.symm hw
      refine ⟨w', hw', (hpe _ _).mpr ?_⟩
      have hz1 : revVert ⟨j.succ, w'⟩ = ⟨j.rev.castSucc, w⟩ := hsig_cast hrs.symm w
      have hz2 : revVert ⟨j.castSucc, v⟩ = ⟨j.rev.succ, v'⟩ := (hsig_cast hrc v).symm
      rw [hz1, hz2]; exact hwEq
    · rintro ⟨u, hu, rfl⟩
      let u' : Fin (α j.rev.castSucc).v := Fin.cast (congrArg (fun k ↦ (α k).v) hrs) u
      have hu' : u' ∈ (α j.rev.castSucc).toShape.V := hmem_cast_V hrs hu
      have hmem : P.part.part ⟨j.rev.castSucc, u'⟩ ∈
          (α j.rev.succ).toShape.U.image (fun w ↦ P.part.part ⟨j.rev.succ, w⟩) := by
        rw [← hb]; exact Finset.mem_image.mpr ⟨u', hu', rfl⟩
      obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp hmem
      let w' : Fin (β j.castSucc).toShape.v := Fin.cast (congrArg (fun k ↦ (α k).v) hrc.symm) w
      have hw' : w' ∈ (β j.castSucc).toShape.V := hmem_cast_U hrc.symm hw
      refine ⟨w', hw', (hpe _ _).mpr ?_⟩
      have hz1 : revVert ⟨j.castSucc, w'⟩ = ⟨j.rev.succ, w⟩ := hsig_cast hrc.symm w
      have hz2 : revVert ⟨j.succ, u⟩ = ⟨j.rev.castSucc, u'⟩ := (hsig_cast hrs u).symm
      rw [hz1, hz2]; exact hwEq
  have hrev_card : ∀ P, (revPat P).part.parts.card = P.part.parts.card := fun P ↦ by
    have hpe : ∀ z₁ z₂, (revPat P).part.part z₁ = (revPat P).part.part z₂ ↔
        P.part.part (revVert z₁) = P.part.part (revVert z₂) := fun z₁ z₂ ↦ by
      simp only [revPat]
      rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
        Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    refine Finset.card_bij
      (fun B hB ↦ P.part.part (revVert (Classical.choose ((revPat P).part.part_surjOn hB))))
      (fun _ _ ↦ P.part.part_mem.mpr (Finset.mem_univ _)) ?_ ?_
    · intro B₁ h₁ B₂ h₂ hEq
      have hz₁ := (Classical.choose_spec ((revPat P).part.part_surjOn h₁)).2
      have hz₂ := (Classical.choose_spec ((revPat P).part.part_surjOn h₂)).2
      rw [← hz₁, ← hz₂]; exact (hpe _ _).mpr hEq
    · intro B hB
      obtain ⟨z, _, rfl⟩ := P.part.part_surjOn hB
      refine ⟨(revPat P).part.part (revVert.symm z),
        (revPat P).part.part_mem.mpr (Finset.mem_univ _), ?_⟩
      have hz := (Classical.choose_spec ((revPat P).part.part_surjOn
        ((revPat P).part.part_mem.mpr (Finset.mem_univ (revVert.symm z))))).2
      simpa using (hpe _ (revVert.symm z)).mp hz
  have hbwd : Pset.card ≤
      D_SoS ^ (∑ j : Fin m, ((α j.castSucc).V \ (α j.castSucc).dormantVerts).card) *
        2 ^ (∑ i : Fin (m + 1), (Finset.univ \ (α i).V).card) * (3 * D_V) ^ k := by
    let repB : AugIntersectionPattern α → AugIntersectionPattern β :=
      fun P ↦ Classical.choose (exists_fwdNormalized hβ_perm (revPat P))
    have hrep_le : Pset.card ≤ (Finset.univ.filter fun Q : AugIntersectionPattern β ↦
        Q.IsFwdNormalized ∧ Q.numIntersections = k).card := by
      refine Finset.card_le_card_of_injOn repB ?_ ?_
      · intro P hP
        obtain ⟨⟨g, hEq⟩, hnorm⟩ := Classical.choose_spec (exists_fwdNormalized hβ_perm (revPat P))
        have hkq : (repB P).numIntersections = k := by
          dsimp only [numIntersections, repB]
          rw [← hEq, actPattern_card_parts, hrev_card, hβ_glued]
          exact hk P hP
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnorm, hkq⟩
      · intro P₁ h₁ P₂ h₂ hEq
        obtain ⟨⟨g₁, hg₁⟩, _⟩ := Classical.choose_spec (exists_fwdNormalized hβ_perm (revPat P₁))
        obtain ⟨⟨g₂, hg₂⟩, _⟩ := Classical.choose_spec (exists_fwdNormalized hβ_perm (revPat P₂))
        have hact_eq : actPattern g₁ (revPat P₁) = actPattern g₂ (revPat P₂) :=
          hg₁.trans (hEq.trans hg₂.symm)
        -- Pull back `g₁, g₂` across `Fin.rev` to get `PatternEquiv P₁ P₂`!
        let autTrans : ∀ i : Fin (m + 1), (β i).autGroup → (α i.rev).autGroup := fun i g ↦
          ⟨g.1, g.2.2.1, g.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2⟩
        let g : ∀ i : Fin (m + 1), (α i).autGroup := fun i ↦ by
          have hi : i.rev.rev = i := Fin.rev_rev i
          exact hi ▸ (autTrans i.rev (g₁ i.rev) * (autTrans i.rev (g₂ i.rev))⁻¹)
        have hker : ∀ (P : AugIntersectionPattern α) (h : ∀ i, (β i).autGroup) z₁ z₂,
            (actPattern h (revPat P)).part.part z₁ = (actPattern h (revPat P)).part.part z₂ ↔
            P.part.part ⟨z₁.1.rev, (h z₁.1).1 z₁.2⟩ = P.part.part ⟨z₂.1.rev, (h z₂.1).1 z₂.2⟩ := by
          intro P h z₁ z₂
          simp only [actPattern, revPat]
          rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
            Finpartition.mem_part_ofSetoid_iff_rel]
          change (Finpartition.ofSetoid (Setoid.ker fun z ↦ P.part.part (revVert z))).part _ =
            (Finpartition.ofSetoid (Setoid.ker fun z ↦ P.part.part (revVert z))).part _ ↔ _
          rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ _) (Finset.mem_univ _),
            Finpartition.mem_part_ofSetoid_iff_rel]
          exact ⟨fun heq ↦ heq, fun heq ↦ heq⟩
        have hpeq_g : PatternEquiv P₁ P₂ := by
          refine ⟨g, ?_⟩
          have hker_g : ∀ z₁ z₂,
              (actPattern g P₁).part.part z₁ = (actPattern g P₁).part.part z₂ ↔
              P₂.part.part z₁ = P₂.part.part z₂ := fun z₁ z₂ ↦ by
            have h1 : (actPattern g P₁).part.part z₁ = (actPattern g P₁).part.part z₂ ↔
                P₁.part.part ⟨z₁.1, (g z₁.1).1 z₁.2⟩ = P₁.part.part ⟨z₂.1, (g z₂.1).1 z₂.2⟩ := by
              simp only [actPattern]
              rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁)
                (Finset.mem_univ z₂), Finpartition.mem_part_ofSetoid_iff_rel]
              exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
            rw [h1]
            let castU : ∀ (i : Fin (m + 1)), Fin (α i).v → Fin (β i.rev).v := fun i u ↦
              Fin.cast (congrArg (fun k ↦ (α k).v) (Fin.rev_rev i).symm) u
            let w₁ : VertSum (fun i ↦ (β i).toShape) :=
              ⟨z₁.1.rev, (g₂ z₁.1.rev)⁻¹.1 (castU z₁.1 z₁.2)⟩
            let w₂ : VertSum (fun i ↦ (β i).toShape) :=
              ⟨z₂.1.rev, (g₂ z₂.1.rev)⁻¹.1 (castU z₂.1 z₂.2)⟩
            have ha := (hker P₁ g₁ w₁ w₂).symm
            have hb' := hker P₂ g₂ w₁ w₂
            rw [hact_eq] at ha
            have hcast_aut : ∀ {a b : Fin (m + 1)} (h : a = b) (x : (α a).autGroup)
                (u : Fin (α b).v),
                (⟨a, x.1 (Fin.cast (congrArg (fun k ↦ (α k).v) h.symm) u)⟩ :
                  VertSum fun k ↦ (α k).toShape) = ⟨b, (h ▸ x).1 u⟩ := by
              rintro a _ rfl x u; rfl
            have hzz : ∀ z : VertSum (fun i ↦ (α i).toShape),
                (⟨z.1.rev.rev, (g₁ z.1.rev).1 ((g₂ z.1.rev)⁻¹.1 (castU z.1 z.2))⟩ :
                  VertSum (fun i ↦ (α i).toShape)) = ⟨z.1, (g z.1).1 z.2⟩ := fun ⟨i, u⟩ ↦
              hcast_aut (Fin.rev_rev i)
                (autTrans i.rev (g₁ i.rev) * (autTrans i.rev (g₂ i.rev))⁻¹) u
            have hzz2 : ∀ z : VertSum (fun i ↦ (α i).toShape),
                (⟨z.1.rev.rev, (g₂ z.1.rev).1 ((g₂ z.1.rev)⁻¹.1 (castU z.1 z.2))⟩ :
                  VertSum (fun i ↦ (α i).toShape)) = z := fun ⟨i, u⟩ ↦ by
              have hinv : (g₂ i.rev).1 ((g₂ i.rev)⁻¹.1 (castU i u)) = castU i u := by
                change ((g₂ i.rev) * (g₂ i.rev)⁻¹).1 (castU i u) = _
                rw [mul_inv_cancel]; rfl
              rw [hinv]
              exact hsig_cast (Fin.rev_rev i).symm u
            rw [← hzz z₁, ← hzz z₂]
            exact ha.trans (hb'.trans (by rw [hzz2 z₁, hzz2 z₂]))
          ext1; apply Finpartition.ext; ext B
          have hpeq : ∀ z, (actPattern g P₁).part.part z = P₂.part.part z := fun z ↦ by
            ext y
            rw [(actPattern g P₁).part.mem_part_iff_part_eq_part (Finset.mem_univ y)
              (Finset.mem_univ z),
              P₂.part.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ z)]
            exact hker_g y z
          constructor <;> intro hB
          · obtain ⟨z, _, rfl⟩ := (actPattern g P₁).part.part_surjOn hB
            rw [hpeq z]; exact P₂.part.part_mem.mpr (Finset.mem_univ z)
          · obtain ⟨z, _, rfl⟩ := P₂.part.part_surjOn hB
            rw [← hpeq z]; exact (actPattern g P₁).part.part_mem.mpr (Finset.mem_univ z)
        exact hnoneq P₁ h₁ P₂ h₂ hpeq_g
    have hcard_b := card_fwdNormalized_le (k := k) hβ_U (hβ_glued.symm ▸ hDV)
    have hsum1 : ∑ j : Fin m, ((β j.succ).U \ (β j.succ).dormantVerts).card =
        ∑ j : Fin m, ((α j.castSucc).V \ (α j.castSucc).dormantVerts).card := by
      calc ∑ j : Fin m, ((β j.succ).U \ (β j.succ).dormantVerts).card
          = ∑ j : Fin m, ((α j.rev.castSucc).V \ (α j.rev.castSucc).dormantVerts).card := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hD_eq : (β j.succ).dormantVerts = (α j.succ.rev).dormantVerts :=
              hdormant_tr (α j.succ.rev)
            change ((α j.succ.rev).V \ (β j.succ).dormantVerts).card = _
            rw [hD_eq]
            have hcard_eq : ∀ {a b : Fin (m + 1)}, a = b →
                ((α a).V \ (α a).dormantVerts).card = ((α b).V \ (α b).dormantVerts).card := by
              rintro a _ rfl; rfl
            exact hcard_eq (Fin.rev_succ j)
        _ = _ := Equiv.sum_comp (revE m)
              (fun j : Fin m ↦ ((α j.castSucc).V \ (α j.castSucc).dormantVerts).card)
    have hsum2 : ∑ i : Fin (m + 1), (Finset.univ \ (β i).U).card =
        ∑ i : Fin (m + 1), (Finset.univ \ (α i).V).card :=
      Equiv.sum_comp (revE (m + 1)) (fun i ↦ (Finset.univ \ (α i).V).card)
    rw [hsum1, hsum2] at hcard_b
    exact hrep_le.trans ((congrArg Finset.card (by ext; simp)).trans_le hcard_b)
  -- Step 3: Geometric mean of `hfwd` and `hbwd`!
  set E_sum : ℝ := ∑ i : Fin (m + 1),
    (((α i).v : ℝ) - (((α i).U.card + (α i).V.card : ℕ) : ℝ) / 2)
  have h2E_nat : (∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card) +
      (∑ i : Fin (m + 1), (Finset.univ \ (α i).V).card) =
      ∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (Finset.univ \ (α i).U).card = (α i).v - (α i).U.card := by
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have h2 : (Finset.univ \ (α i).V).card = (α i).v - (α i).V.card := by
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hUle : (α i).U.card ≤ (α i).v := by
      simpa using Finset.card_le_card (Finset.subset_univ (α i).U)
    have hVle : (α i).V.card ≤ (α i).v := by
      simpa using Finset.card_le_card (Finset.subset_univ (α i).V)
    omega
  have hD_exp_le : (∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card) +
      (∑ j : Fin m, ((α j.castSucc).V \ (α j.castSucc).dormantVerts).card) ≤
      ∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card)) := by
    have hle1 : ∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card ≤
        ∑ i : Fin (m + 1), ((α i).U \ (α i).dormantVerts).card := by
      rw [Fin.sum_univ_succ]; exact Nat.le_add_left _ _
    have hle2 : ∑ j : Fin m, ((α j.castSucc).V \ (α j.castSucc).dormantVerts).card ≤
        ∑ i : Fin (m + 1), ((α i).V \ (α i).dormantVerts).card := by
      rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
    calc _ ≤ (∑ i : Fin (m + 1), ((α i).U \ (α i).dormantVerts).card) +
          (∑ i : Fin (m + 1), ((α i).V \ (α i).dormantVerts).card) := Nat.add_le_add hle1 hle2
      _ = ∑ i : Fin (m + 1),
          (((α i).U \ (α i).dormantVerts).card + ((α i).V \ (α i).dormantVerts).card) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hDU : (α i).dormantVerts ⊆ (α i).U :=
            (Finset.filter_subset _ _).trans Finset.inter_subset_left
          have hDV' : (α i).dormantVerts ⊆ (α i).V :=
            (Finset.filter_subset _ _).trans Finset.inter_subset_right
          have hDUV : (α i).dormantVerts ⊆ (α i).U ∩ (α i).V := Finset.filter_subset _ _
          have h1 : ((α i).U \ (α i).dormantVerts).card =
              (α i).U.card - (α i).dormantVerts.card := Finset.card_sdiff_of_subset hDU
          have h2 : ((α i).V \ (α i).dormantVerts).card =
              (α i).V.card - (α i).dormantVerts.card := Finset.card_sdiff_of_subset hDV'
          have h3 : (((α i).U ∩ (α i).V) \ (α i).dormantVerts).card =
              ((α i).U ∩ (α i).V).card - (α i).dormantVerts.card :=
            Finset.card_sdiff_of_subset hDUV
          have h4 := (hperm i).2
          have h5 : (Finset.univ \ ((α i).U ∪ (α i).V)).card =
              (α i).v - ((α i).U ∪ (α i).V).card := by
            simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
          have hu := Finset.card_union_add_card_inter (α i).U (α i).V
          have hsub : ((α i).U ∪ (α i).V).card ≤ (α i).v := by
            simpa using Finset.card_le_card (Finset.subset_univ ((α i).U ∪ (α i).V))
          have hDc : (α i).dormantVerts.card ≤ ((α i).U ∩ (α i).V).card :=
            Finset.card_le_card hDUV
          have hUVU : ((α i).U ∩ (α i).V).card ≤ (α i).U.card :=
            Finset.card_le_card Finset.inter_subset_left
          have hUVV : ((α i).U ∩ (α i).V).card ≤ (α i).V.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
  have h2E_R : ((∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card)) : ℕ) : ℝ) =
      2 * E_sum := by
    simp only [E_sum, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : (α i).U.card + (α i).V.card ≤ 2 * (α i).v := by
      have h1 : (α i).U.card ≤ (α i).v := by
        simpa using Finset.card_le_card (Finset.subset_univ (α i).U)
      have h2 : (α i).V.card ≤ (α i).v := by
        simpa using Finset.card_le_card (Finset.subset_univ (α i).V)
      omega
    rw [Nat.cast_sub hle]; push_cast; ring
  have hsq_nat : Pset.card ^ 2 ≤
      (2 * D_SoS) ^ (∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card))) *
        ((3 * D_V) ^ k) ^ 2 := by
    calc Pset.card ^ 2 = Pset.card * Pset.card := sq _
      _ ≤ (D_SoS ^ (∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card) *
            2 ^ (∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card) * (3 * D_V) ^ k) *
          (D_SoS ^ (∑ j : Fin m, ((α j.castSucc).V \ (α j.castSucc).dormantVerts).card) *
            2 ^ (∑ i : Fin (m + 1), (Finset.univ \ (α i).V).card) * (3 * D_V) ^ k) :=
          Nat.mul_le_mul hfwd hbwd
      _ = D_SoS ^ ((∑ j : Fin m, ((α j.succ).U \ (α j.succ).dormantVerts).card) +
              (∑ j : Fin m, ((α j.castSucc).V \ (α j.castSucc).dormantVerts).card)) *
          2 ^ ((∑ i : Fin (m + 1), (Finset.univ \ (α i).U).card) +
              (∑ i : Fin (m + 1), (Finset.univ \ (α i).V).card)) * ((3 * D_V) ^ k) ^ 2 := by
          rw [pow_add, pow_add]; ring
      _ ≤ D_SoS ^ (∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card))) *
          2 ^ (∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card))) *
          ((3 * D_V) ^ k) ^ 2 := by
          rw [h2E_nat]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD hD_exp_le))
      _ = (2 * D_SoS) ^ (∑ i : Fin (m + 1), (2 * (α i).v - ((α i).U.card + (α i).V.card))) *
          ((3 * D_V) ^ k) ^ 2 := by rw [← mul_pow, mul_comm D_SoS 2]
  have h2E_nn : 0 ≤ E_sum := by
    have : (0 : ℝ) ≤ 2 * E_sum := by rw [← h2E_R]; exact Nat.cast_nonneg _
    linarith
  have hsq_R : (Pset.card : ℝ) ^ 2 ≤
      ((2 * (D_SoS : ℝ)) ^ E_sum * ((3 * D_V : ℕ) : ℝ) ^ k) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * (D_SoS : ℝ)) ^ E_sum),
      ← Real.rpow_mul (by positivity), show E_sum * (2 : ℕ) = 2 * E_sum by push_cast; ring,
      ← h2E_R, Real.rpow_natCast]
    exact_mod_cast hsq_nat
  have h2D_le : (Pset.card : ℝ) ≤ (2 * (D_SoS : ℝ)) ^ E_sum * ((3 * D_V : ℕ) : ℝ) ^ k :=
    le_of_sq_le_sq hsq_R (by positivity)
  calc (Pset.card : ℝ) ≤ (2 * (D_SoS : ℝ)) ^ E_sum * ((3 * D_V : ℕ) : ℝ) ^ k := h2D_le
    _ ≤ (4 * (D_SoS : ℝ)) ^ E_sum * ((3 * D_V : ℕ) : ℝ) ^ k := by
        gcongr; linarith

/-- Characterization of `PatternEquiv`: `P₁` and `P₂` are equivalent iff `actPattern g P₁ = P₂`
for some tuple of factor automorphisms `g : ∀ i, (α i).autGroup`. -/
theorem patternEquiv_iff {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P₁ P₂ : AugIntersectionPattern α) :
    PatternEquiv P₁ P₂ ↔ ∃ g : ∀ i : Fin (m + 1), (α i).autGroup, actPattern g P₁ = P₂ :=
  Iff.rfl

/-- Partition-block equality characterization for `actPattern g P`. -/
theorem actPattern_part_eq_iff {m : ℕ} {α : Fin (m + 1) → AugShape}
    (g : ∀ i : Fin (m + 1), (α i).autGroup) (P : AugIntersectionPattern α)
    (z₁ z₂ : VertSum (fun i ↦ (α i).toShape)) :
    (actPattern g P).part.part z₁ = (actPattern g P).part.part z₂ ↔
      P.part.part ⟨z₁.1, (g z₁.1).1 z₁.2⟩ = P.part.part ⟨z₂.1, (g z₂.1).1 z₂.2⟩ := by
  classical
  simp only [actPattern]
  rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
    Finpartition.mem_part_ofSetoid_iff_rel]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end AugIntersectionPattern

end Papers.arxiv_2111_09250
