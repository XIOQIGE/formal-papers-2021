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

public import Papers.arxiv_2111_09250.IntersectionPatterns

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decomposition Multiplicity `N_P(τ_P)` (`def:np`, `lem:bound-np`, `psdness.tex:895-1113`)

Formalization of the decomposition stabilizer `decompStabilizer`, multiplicity `numDecomp`
(`N_P(τ_P)`), and `bound_np` (`lem:bound-np`, `psdness.tex:1080-1113`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

namespace AugIntersectionPattern

/-- Canonical projection from `GluedVerts α` to `Fin P.toAugShape.v`. -/
noncomputable def gluedEmbed {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : GluedVerts α → Fin P.toAugShape.v
  | Sum.inl u => P.augFactorEmbed 0 u
  | Sum.inr ⟨j, x⟩ => P.augFactorEmbed j.succ x.1

/-- `gluedEmbed P` is surjective onto `Fin P.toAugShape.v`. -/
theorem gluedEmbed_surjective {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : Function.Surjective (gluedEmbed P) := by
  classical
  intro b
  have hex : ∃ k : ℕ, ∃ (hk : k < m + 1) (u : Fin (α ⟨k, hk⟩).v),
      P.augFactorEmbed ⟨k, hk⟩ u = b := by
    obtain ⟨i, u, hu⟩ := exists_augFactorEmbed_eq P b
    exact ⟨i.1, i.2, u, hu⟩
  obtain ⟨hk, u, hu⟩ := Nat.find_spec hex
  match hk_eq : Nat.find hex, hk, u, hu with
  | 0, _, u, hu => exact ⟨Sum.inl u, hu⟩
  | j + 1, hk, u, hu =>
    have hj : j < m := by omega
    by_cases huU : u ∈ (α ⟨j + 1, hk⟩).U
    · have hmem : b ∈ (α (⟨j, hj⟩ : Fin m).castSucc).V.map
          (P.augFactorEmbed (⟨j, hj⟩ : Fin m).castSucc) := by
        rw [boundary_map_augFactorEmbed P ⟨j, hj⟩]
        exact Finset.mem_map.mpr ⟨u, huU, hu⟩
      obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hmem
      exact (Nat.find_min hex (show j < Nat.find hex by omega) ⟨by omega, v, hv⟩).elim
    · exact ⟨Sum.inr ⟨⟨j, hj⟩, ⟨u, huU⟩⟩, hu⟩

/-- Subgroup `H_P ≤ Aut(τ_P)` of automorphisms of `P.toAugShape` that lift to factor automorphisms
on every component shape `α i`. -/
def decompStabilizer {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : Subgroup P.toAugShape.autGroup where
  carrier := { σ | ∀ i : Fin (m + 1), ∃ g : (α i).autGroup,
    ∀ u : Fin (α i).v, σ.1 (P.augFactorEmbed i u) = P.augFactorEmbed i (g.1 u) }
  mul_mem' := by
    rintro σ τ hσ hτ i
    obtain ⟨gσ, hgσ⟩ := hσ i
    obtain ⟨gτ, hgτ⟩ := hτ i
    exact ⟨gσ * gτ, fun u ↦ by
      change σ.1 (τ.1 (P.augFactorEmbed i u)) = P.augFactorEmbed i (gσ.1 (gτ.1 u))
      rw [hgτ u, hgσ (gτ.1 u)]⟩
  one_mem' := fun i ↦ ⟨1, fun _ ↦ rfl⟩
  inv_mem' := by
    rintro σ hσ i
    obtain ⟨g, hg⟩ := hσ i
    refine ⟨g⁻¹, fun u ↦ ?_⟩
    apply σ.1.injective
    have hL : σ.1 (σ.1.symm (P.augFactorEmbed i u)) = P.augFactorEmbed i u :=
      σ.1.apply_symm_apply (P.augFactorEmbed i u)
    change σ.1 (σ.1.symm (P.augFactorEmbed i u)) = σ.1 (P.augFactorEmbed i (g.1.symm u))
    rw [hL, hg (g.1.symm u), g.1.apply_symm_apply]

/-- `decompStabilizer P` is finite. -/
noncomputable instance instFintypeDecompStabilizer {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : Fintype (decompStabilizer P) := by
  classical exact inferInstance

/-- `N_P(τ_P)` (`def:np`, `psdness.tex:895-899`): index `[Aut(τ_P) : H_P] = |Aut(τ_P)| / |H_P|`,
the exact number of ribbon tuples `(R_0, …, R_m)` of shapes `α` with intersection pattern `P`
whose composition equals a fixed ribbon of shape `τ_P`. -/
noncomputable def numDecomp {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : ℕ :=
  (decompStabilizer P).index

/-- `numDecomp P * |decompStabilizer P| = |Aut(τ_P)|`. -/
theorem numDecomp_mul_card_stabilizer {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) :
    numDecomp P * Fintype.card (decompStabilizer P) = Fintype.card P.toAugShape.autGroup := by
  classical
  have h := Subgroup.index_mul_card (decompStabilizer P)
  simpa [numDecomp, Nat.card_eq_fintype_card] using h

/-- Pattern-level dormant vertices `Dormant(P)` (`psdness.tex:1089-1093`): vertices
`b ∈ U_{τ_P} ∩ V_{τ_P}` with a unique preimage in `GluedVerts α` (no intersection) that are
dormant in every factor `α_i`. -/
noncomputable def patternDormant {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) : Finset (Fin P.toAugShape.v) := by
  classical
  exact (P.toAugShape.U ∩ P.toAugShape.V).filter fun b ↦
    (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card = 1 ∧
    ∀ i : Fin (m + 1), ∃ u ∈ (α i).dormantVerts, P.augFactorEmbed i u = b

/-- Membership characterization of `patternDormant`. -/
theorem mem_patternDormant {m : ℕ} {α : Fin (m + 1) → AugShape}
    {P : AugIntersectionPattern α} {b : Fin P.toAugShape.v} :
    b ∈ patternDormant P ↔ b ∈ P.toAugShape.U ∩ P.toAugShape.V ∧
      (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card = 1 ∧
      ∀ i : Fin (m + 1), ∃ u ∈ (α i).dormantVerts, P.augFactorEmbed i u = b := by
  classical unfold patternDormant; simp

/-- **Lemma (`lem:bound-np`, `psdness.tex:1080-1113`)**:
for any composable permissible shapes `α : Fin (m + 1) → AugShape` with degrees `≤ D_SoS`
(`D_SoS ≥ 1`) and `P : AugIntersectionPattern α` with `k = P.numIntersections` intersections,
`N_P(τ_P) ≤ D_SoS^{2k + |V(τ_P)| - (|U_{τ_P}| +
  |V_{τ_P}|)/2} / |U_{τ_P} ∩ V_{τ_P}|! · |Aut(τ_P)|`. -/
theorem bound_np {m D_SoS : ℕ} (hD : 1 ≤ D_SoS) {α : Fin (m + 1) → AugShape}
    (hcomp : ∀ j : Fin m, (α j.castSucc).V.card = (α j.succ).U.card)
    (hperm : ∀ i : Fin (m + 1), (α i).HasPermissibleIndicators)
    (hU0 : (α 0).U.card ≤ D_SoS)
    (P : AugIntersectionPattern α) :
    (numDecomp P : ℝ) ≤
      (D_SoS : ℝ) ^ (2 * (P.numIntersections : ℝ) +
        ((P.toAugShape.v : ℝ) -
          ((P.toAugShape.U.card + P.toAugShape.V.card : ℕ) : ℝ) / 2)) /
        (((P.toAugShape.U ∩ P.toAugShape.V).card.factorial : ℕ) : ℝ) *
      (Fintype.card P.toAugShape.autGroup : ℝ) := by
  classical
  set Dp := patternDormant P
  -- Step 1: Every permutation of `Dp` lies in `decompStabilizer P`, so `|Dp|! ≤ |H_P|`!
  have hDp_fact : Dp.card.factorial ≤ Fintype.card (decompStabilizer P) := by
    have hperm_in : ∀ τ : Equiv.Perm Dp,
        let σ := Equiv.Perm.ofSubtype τ
        ∃ hσ : σ ∈ P.toAugShape.autGroup, (⟨σ,
          hσ⟩ : P.toAugShape.autGroup) ∈ decompStabilizer P := by
      intro τ
      set σ := Equiv.Perm.ofSubtype τ
      have hfac : ∀ i : Fin (m + 1), ∃ g : (α i).autGroup,
          ∀ u : Fin (α i).v, σ (P.augFactorEmbed i u) = P.augFactorEmbed i (g.1 u) := by
        intro i
        let Di : Finset (Fin (α i).v) := Finset.univ.filter fun u ↦ P.augFactorEmbed i u ∈ Dp
        have hDi_sub : Di ⊆ (α i).dormantVerts := fun u hu ↦ by
          have hbDp : P.augFactorEmbed i u ∈ Dp := (Finset.mem_filter.mp hu).2
          obtain ⟨u', hu', hEq⟩ := (mem_patternDormant.mp hbDp).2.2 i
          exact ((P.augFactorEmbed i).injective hEq) ▸ hu'
        have himg : ∀ u : Di, ∃ w : Di, P.augFactorEmbed i w.1 = σ (P.augFactorEmbed i u.1) :=
          fun ⟨u, hu⟩ ↦ by
          have hbDp : P.augFactorEmbed i u ∈ Dp := (Finset.mem_filter.mp hu).2
          have hσb : σ (P.augFactorEmbed i u) ∈ Dp := by
            rw [Equiv.Perm.ofSubtype_apply_of_mem τ hbDp]; exact (τ ⟨_, hbDp⟩).2
          obtain ⟨w, _, hwEq⟩ := (mem_patternDormant.mp hσb).2.2 i
          exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwEq.symm ▸ hσb⟩⟩, hwEq⟩
        let fi : Di → Di := fun u ↦ Classical.choose (himg u)
        have hfi : ∀ u : Di, P.augFactorEmbed i (fi u).1 = σ (P.augFactorEmbed i u.1) :=
          fun u ↦ Classical.choose_spec (himg u)
        have hfi_inj : Function.Injective fi := fun u₁ u₂ h ↦ Subtype.ext
          ((P.augFactorEmbed i).injective (σ.injective (by rw [← hfi u₁, ← hfi u₂, h])))
        let τi : Equiv.Perm Di := Equiv.ofBijective fi (Finite.injective_iff_bijective.mp hfi_inj)
        let σi : Equiv.Perm (Fin (α i).v) := Equiv.Perm.ofSubtype τi
        have hσi_aut : σi ∈ (α i).autGroup :=
          AugShape.perm_supported_dormant_mem_autGroup (hperm i) σi fun x hx ↦
            Equiv.Perm.ofSubtype_apply_of_not_mem τi fun hxDi ↦ hx (hDi_sub hxDi)
        refine ⟨⟨σi, hσi_aut⟩, fun u ↦ ?_⟩
        by_cases hu : u ∈ Di
        · rw [Equiv.Perm.ofSubtype_apply_of_mem τi hu]; exact (hfi ⟨u, hu⟩).symm
        · have hbnot : P.augFactorEmbed i u ∉ Dp :=
            fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem τi hu,
            Equiv.Perm.ofSubtype_apply_of_not_mem τ hbnot]
      let σ' : Equiv.Perm (Fin P.part.parts.card) := σ
      have hcomm : ∀ i : Fin (m + 1),
          (P.augFactorEmbed i).trans σ'.toEmbedding =
            (Classical.choose (hfac i)).1.toEmbedding.trans (P.augFactorEmbed i) := fun i ↦
        Function.Embedding.ext (Classical.choose_spec (hfac i))
      have hcommE : ∀ i : Fin (m + 1),
          (mapNonDiagEdgeEmb (P.augFactorEmbed i)).trans (mapNonDiagEdgeEmb σ'.toEmbedding) =
            (mapNonDiagEdgeEmb (Classical.choose (hfac i)).1.toEmbedding).trans
              (mapNonDiagEdgeEmb (P.augFactorEmbed i)) := fun i ↦ by
        rw [mapNonDiagEdgeEmb_trans, mapNonDiagEdgeEmb_trans, hcomm i]
      have hσ_aut : σ ∈ P.toAugShape.autGroup := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change ((α 0).U.map (P.augFactorEmbed 0)).map σ'.toEmbedding =
            (α 0).U.map (P.augFactorEmbed 0)
          rw [Finset.map_map, hcomm 0, ← Finset.map_map, (Classical.choose (hfac 0)).2.1]
        · change ((α (Fin.last m)).V.map (P.augFactorEmbed (Fin.last m))).map σ'.toEmbedding =
            (α (Fin.last m)).V.map (P.augFactorEmbed (Fin.last m))
          rw [Finset.map_map, hcomm (Fin.last m), ← Finset.map_map,
            (Classical.choose (hfac (Fin.last m))).2.2.1]
        · change (∑ i : Fin (m + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).map
              (mapNonDiagEdge σ'.toEmbedding) =
            ∑ i : Fin (m + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))
          have hms : ∀ (s : Finset (Fin (m + 1)))
              (f : Fin (m + 1) → Multiset (NonDiagEdge P.part.parts.card)),
              (∑ i ∈ s, f i).map (mapNonDiagEdge σ'.toEmbedding) =
                ∑ i ∈ s, (f i).map (mapNonDiagEdge σ'.toEmbedding) := fun s f ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
          rw [hms]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Multiset.map_map]
          have hfn : mapNonDiagEdge σ'.toEmbedding ∘ mapNonDiagEdge (P.augFactorEmbed i) =
              mapNonDiagEdge (P.augFactorEmbed i) ∘
                mapNonDiagEdge (Classical.choose (hfac i)).1.toEmbedding := by
            funext e; exact congrArg (fun f : _ ↪ _ ↦ f e) (hcommE i)
          rw [hfn, ← Multiset.map_map, (Classical.choose (hfac i)).2.2.2.1]
        · change (Finset.univ.biUnion fun i ↦
              (α i).F_miss.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))).map
              (mapNonDiagEdgeEmb σ'.toEmbedding) =
            Finset.univ.biUnion fun i ↦ (α i).F_miss.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))
          ext e
          simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨i, e₀, he₀, rfl⟩, rfl⟩
            refine ⟨i, ?_⟩
            have hmem : mapNonDiagEdgeEmb σ'.toEmbedding (mapNonDiagEdgeEmb (P.augFactorEmbed i) e₀)
                ∈ ((α i).F_miss.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))).map
                    (mapNonDiagEdgeEmb σ'.toEmbedding) :=
              Finset.mem_map.mpr ⟨_, Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩, rfl⟩
            rw [Finset.map_map, hcommE i, ← Finset.map_map,
              (Classical.choose (hfac i)).2.2.2.2.1] at hmem
            exact Finset.mem_map.mp hmem
          · rintro ⟨i, e₀, he₀, rfl⟩
            have hmem : mapNonDiagEdgeEmb (P.augFactorEmbed i) e₀ ∈
                ((α i).F_miss.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))).map
                  (mapNonDiagEdgeEmb σ'.toEmbedding) := by
              rw [Finset.map_map, hcommE i, ← Finset.map_map,
                (Classical.choose (hfac i)).2.2.2.2.1]
              exact Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩
            obtain ⟨e₁, he₁, hEq⟩ := Finset.mem_map.mp hmem
            obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₁
            exact ⟨_, ⟨i, e₂, he₂, rfl⟩, hEq⟩
        · change (∑ i : Fin (m + 1), (α i).Q_quasi.map
              fun S : Finset (NonDiagEdge (α i).v) ↦
                S.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))).map
              (fun S : Finset (NonDiagEdge P.part.parts.card) ↦
                S.map (mapNonDiagEdgeEmb σ'.toEmbedding)) =
            ∑ i : Fin (m + 1), (α i).Q_quasi.map
              fun S : Finset (NonDiagEdge (α i).v) ↦ S.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))
          have hms : ∀ (s : Finset (Fin (m + 1)))
              (f : Fin (m + 1) → Multiset (Finset (NonDiagEdge P.part.parts.card))),
              (∑ i ∈ s, f i).map (fun S : Finset (NonDiagEdge P.part.parts.card) ↦
                S.map (mapNonDiagEdgeEmb σ'.toEmbedding)) =
                ∑ i ∈ s, (f i).map (fun S : Finset (NonDiagEdge P.part.parts.card) ↦
                  S.map (mapNonDiagEdgeEmb σ'.toEmbedding)) := fun s f ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
          rw [hms]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Multiset.map_map]
          have hfn : (fun S : Finset (NonDiagEdge P.part.parts.card) ↦
                S.map (mapNonDiagEdgeEmb σ'.toEmbedding)) ∘
              (fun S : Finset (NonDiagEdge (α i).v) ↦
                S.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))) =
              (fun S : Finset (NonDiagEdge (α i).v) ↦
                S.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))) ∘
              (fun S : Finset (NonDiagEdge (α i).v) ↦
                S.map (mapNonDiagEdgeEmb (Classical.choose (hfac i)).1.toEmbedding)) := by
            funext S; simp only [Function.comp_apply, Finset.map_map, hcommE i]
          rw [hfn, ← Multiset.map_map, (Classical.choose (hfac i)).2.2.2.2.2]
      exact ⟨hσ_aut, hfac⟩
    let emb : Equiv.Perm Dp → decompStabilizer P := fun τ ↦
      ⟨⟨Equiv.Perm.ofSubtype τ, (hperm_in τ).1⟩, (hperm_in τ).2⟩
    have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦
      Equiv.Perm.ofSubtype_injective (congrArg (fun x : decompStabilizer P ↦ x.1.1) h)
    simpa [Fintype.card_perm, Fintype.card_coe] using Fintype.card_le_of_injective emb hinj
  -- Step 2: Lower bound `|Dp|`.
  let Bad := (P.toAugShape.U ∩ P.toAugShape.V) \ Dp
  let BadInt := Bad.filter fun b ↦
    2 ≤ (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card
  let BadND := Bad.filter fun b ↦
    (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card = 1
  have hBad_sub : Bad ⊆ BadInt ∪ BadND := fun b hb ↦ by
    obtain ⟨g₀, hg₀⟩ := gluedEmbed_surjective P b
    have hpos : 1 ≤ (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card :=
      Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
    by_cases h1 : (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card = 1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, by omega⟩)
  have hBadInt_le : BadInt.card ≤ P.numIntersections := by
    have hsum_fib : ∑ b : Fin P.toAugShape.v,
        (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card =
        Fintype.card (GluedVerts α) := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := gluedEmbed P) (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
      simpa using this
    have hge1 : ∀ b : Fin P.toAugShape.v,
        1 ≤ (Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card := fun b ↦ by
      obtain ⟨g, hg⟩ := gluedEmbed_surjective P b
      exact Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
    have hsum_sub : ∑ b : Fin P.toAugShape.v,
        ((Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card - 1) =
        P.numIntersections := by
      simp only [AugIntersectionPattern.numIntersections_eq]
      have h1 : ∑ b : Fin P.toAugShape.v,
          (((Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card - 1) + 1) =
          Fintype.card (GluedVerts α) := by
        rw [← hsum_fib]; exact Finset.sum_congr rfl fun b _ ↦ Nat.sub_add_cancel (hge1 b)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      change ∑ b : Fin P.toAugShape.v,
        ((Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card - 1) =
        Fintype.card (GluedVerts α) - P.toAugShape.v
      omega
    calc BadInt.card
        = ∑ _b ∈ BadInt, 1 := by simp
      _ ≤ ∑ b ∈ BadInt,
          ((Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card - 1) :=
          Finset.sum_le_sum fun b hb ↦ by
            have := (Finset.mem_filter.mp hb).2; omega
      _ ≤ ∑ b : Fin P.toAugShape.v,
          ((Finset.univ.filter fun g : GluedVerts α ↦ gluedEmbed P g = b).card - 1) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = P.numIntersections := hsum_sub
  have hBadND_le : BadND.card ≤ ∑ i : Fin (m + 1), (Finset.univ \ ((α i).U ∪ (α i).V)).card := by
    have hhit_all : ∀ b ∈ BadND,
        ∃ (i : Fin (m + 1)) (u : Fin (α i).v),
          u ∈ ((α i).U ∩ (α i).V) \ (α i).dormantVerts ∧ P.augFactorEmbed i u = b := by
      intro b hb
      obtain ⟨hbBad, hfib1⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbUV, hbnotDp⟩ := Finset.mem_sdiff.mp hbBad
      obtain ⟨hbU, hbV⟩ := Finset.mem_inter.mp hbUV
      obtain ⟨u₀, hu₀, hEq0⟩ : ∃ u₀ ∈ (α 0).U, P.augFactorEmbed 0 u₀ = b := Finset.mem_map.mp hbU
      have huniq_g : ∀ g : GluedVerts α, gluedEmbed P g = b → g = Sum.inl u₀ := by
        intro g hg
        have hm1 : Sum.inl u₀ ∈ Finset.univ.filter fun y : GluedVerts α ↦ gluedEmbed P y = b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq0⟩
        have hm2 : g ∈ Finset.univ.filter fun y : GluedVerts α ↦ gluedEmbed P y = b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
        exact Finset.card_le_one.mp hfib1.le g hm2 (Sum.inl u₀) hm1
      have hV_all : ∀ (r : ℕ) (hr : r ≤ m),
          let idx : Fin (m + 1) := ⟨m - r, by omega⟩
          ∃ u : Fin (α idx).v, u ∈ (α idx).V ∧ P.augFactorEmbed idx u = b := by
        intro r
        induction r with
        | zero =>
          intro _
          obtain ⟨um, hum, hEqm⟩ :
              ∃ um ∈ (α (Fin.last m)).V, P.augFactorEmbed (Fin.last m) um = b :=
            Finset.mem_map.mp hbV
          exact ⟨um, hum, hEqm⟩
        | succ r ih =>
          intro hr
          obtain ⟨u, _, huEq⟩ := ih (by omega)
          have hlt : m - (r + 1) < m := by omega
          let j : Fin m := ⟨m - (r + 1), hlt⟩
          have hj_s : j.succ = ⟨m - r, by omega⟩ := by ext; simp [j]; omega
          have hj_c : j.castSucc = ⟨m - (r + 1), by omega⟩ := by ext; simp [j]
          let u' : Fin (α j.succ).v := hj_s.symm ▸ u
          have hu'Eq : P.augFactorEmbed j.succ u' = b := by
            have htr : ∀ {a c : Fin (m + 1)} (h : a = c) (x : Fin (α a).v),
                P.augFactorEmbed c (h ▸ x) = P.augFactorEmbed a x := by
              rintro a _ rfl x; rfl
            exact (htr hj_s.symm u).trans huEq
          have hu'U : u' ∈ (α j.succ).U := Classical.byContradiction fun hnotU ↦ by
            have hg : gluedEmbed P (Sum.inr ⟨j, ⟨u', hnotU⟩⟩) = b := hu'Eq
            exact nomatch (huniq_g _ hg)
          have hmemV : b ∈ (α j.castSucc).V.map (P.augFactorEmbed j.castSucc) := by
            rw [boundary_map_augFactorEmbed P j]
            exact Finset.mem_map.mpr ⟨u', hu'U, hu'Eq⟩
          obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp hmemV
          have htrV : ∀ {a c : Fin (m + 1)} (h : a = c) (x : Fin (α a).v),
              x ∈ (α a).V → (h ▸ x) ∈ (α c).V := by rintro a _ rfl x hx; exact hx
          have htrE : ∀ {a c : Fin (m + 1)} (h : a = c) (x : Fin (α a).v),
              P.augFactorEmbed c (h ▸ x) = P.augFactorEmbed a x := by rintro a _ rfl x; rfl
          exact ⟨hj_c ▸ v, htrV hj_c v hv, (htrE hj_c v).trans hvEq⟩
      have hUV_all : ∀ i : Fin (m + 1),
          ∃ u : Fin (α i).v, u ∈ (α i).U ∩ (α i).V ∧ P.augFactorEmbed i u = b := by
        intro i
        obtain ⟨u, huV, huEq⟩ := hV_all (m - i.1) (by omega)
        have hi : (⟨m - (m - i.1), by omega⟩ : Fin (m + 1)) = i := by ext; simp; omega
        let u' : Fin (α i).v := hi ▸ u
        have huV' : u' ∈ (α i).V := by
          have htr : ∀ {a c : Fin (m + 1)} (h : a = c) (x : Fin (α a).v),
              x ∈ (α a).V → (h ▸ x) ∈ (α c).V := by rintro a _ rfl x hx; exact hx
          exact htr hi u huV
        have huEq' : P.augFactorEmbed i u' = b := by
          have htr : ∀ {a c : Fin (m + 1)} (h : a = c) (x : Fin (α a).v),
              P.augFactorEmbed c (h ▸ x) = P.augFactorEmbed a x := by rintro a _ rfl x; rfl
          exact (htr hi u).trans huEq
        have huU' : u' ∈ (α i).U := by
          refine Fin.cases ?_ ?_ i u' huV' huEq'
          · intro x _ hxEq
            have : x = u₀ := (P.augFactorEmbed 0).injective (hxEq.trans hEq0.symm)
            rw [this]; exact hu₀
          · intro j x _ hxEq
            exact Classical.byContradiction fun hnotU ↦ by
              have hg : gluedEmbed P (Sum.inr ⟨j, ⟨x, hnotU⟩⟩) = b := hxEq
              exact nomatch (huniq_g _ hg)
        exact ⟨u', Finset.mem_inter.mpr ⟨huU', huV'⟩, huEq'⟩
      exact Classical.byContradiction fun hno ↦ by
        push Not at hno
        apply hbnotDp
        refine mem_patternDormant.mpr ⟨hbUV, hfib1, fun i ↦ ?_⟩
        obtain ⟨u, huUV, huEq⟩ := hUV_all i
        have huD : u ∈ (α i).dormantVerts := Classical.byContradiction fun hnotD ↦
          hno i u (Finset.mem_sdiff.mpr ⟨huUV, hnotD⟩) huEq
        exact ⟨u, huD, huEq⟩
    let Target := Σ i : Fin (m + 1),
      { u : Fin (α i).v // u ∈ ((α i).U ∩ (α i).V) \ (α i).dormantVerts }
    let f : BadND → Target := fun ⟨b, hb⟩ ↦
      let i := Classical.choose (hhit_all b hb)
      let u := Classical.choose (Classical.choose_spec (hhit_all b hb))
      ⟨i, ⟨u, (Classical.choose_spec (Classical.choose_spec (hhit_all b hb))).1⟩⟩
    have hf_inj : Function.Injective f := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ hEq ↦ by
      have hs1 := (Classical.choose_spec (Classical.choose_spec (hhit_all b₁ h₁))).2
      have hs2 := (Classical.choose_spec (Classical.choose_spec (hhit_all b₂ h₂))).2
      apply Subtype.ext
      change b₁ = b₂
      rw [← hs1, ← hs2]
      have hcast : ∀ (z₁ z₂ : Σ i : Fin (m + 1), Fin (α i).v), z₁ = z₂ →
          P.augFactorEmbed z₁.1 z₁.2 = P.augFactorEmbed z₂.1 z₂.2 := by
        rintro z _ rfl; rfl
      exact hcast ⟨_, _⟩ ⟨_, _⟩ (congrArg (fun t : Target ↦
        (⟨t.1, t.2.1⟩ : Σ i : Fin (m + 1), Fin (α i).v)) hEq)
    calc BadND.card
        ≤ Fintype.card Target := by
          simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
      _ = ∑ i : Fin (m + 1), (((α i).U ∩ (α i).V) \ (α i).dormantVerts).card := by
          simp only [Target, Fintype.card_sigma, Fintype.card_coe]
      _ ≤ ∑ i : Fin (m + 1), (Finset.univ \ ((α i).U ∪ (α i).V)).card :=
          Finset.sum_le_sum fun i _ ↦ (hperm i).2
  -- Step 3: Combine `|Bad| ≤ k + ∑ |V_i \ (U_i ∪ V_i)| ≤ 2k + |V(τ_P)| - (|U_{τ_P}| +
  -- |V_{τ_P}|)/2`.
  have hsum_int_le : (∑ i : Fin (m + 1), ((Finset.univ \ ((α i).U ∪ (α i).V)).card : ℝ)) ≤
      ((P.toAugShape.v : ℝ) - ((P.toAugShape.U.card + P.toAugShape.V.card : ℕ) : ℝ) / 2) +
        (P.numIntersections : ℝ) := by
    rw [← sum_excess_eq_toAugShape_add_intersections hcomp P]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint : (Finset.univ \ ((α i).U ∪ (α i).V)).card = (α i).v - ((α i).U ∪ (α i).V).card := by
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hu := Finset.card_union_add_card_inter (α i).U (α i).V
    have hsub : ((α i).U ∪ (α i).V).card ≤ (α i).v := by
      simpa using Finset.card_le_card (Finset.subset_univ ((α i).U ∪ (α i).V))
    have hR : ((Finset.univ \ ((α i).U ∪ (α i).V)).card : ℝ) =
        ((α i).v : ℝ) - (((α i).U ∪ (α i).V).card : ℝ) := by
      rw [hint, Nat.cast_sub hsub]
    have huR : (((α i).U ∪ (α i).V).card : ℝ) + (((α i).U ∩ (α i).V).card : ℝ) =
        ((α i).U.card : ℝ) + ((α i).V.card : ℝ) := by exact_mod_cast hu
    have hUVU : (((α i).U ∩ (α i).V).card : ℝ) ≤ ((α i).U.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hUVV : (((α i).U ∩ (α i).V).card : ℝ) ≤ ((α i).V.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    rw [hR]; push_cast; linarith
  have hUV_le_D : (P.toAugShape.U ∩ P.toAugShape.V).card ≤ D_SoS := by
    calc (P.toAugShape.U ∩ P.toAugShape.V).card
        ≤ P.toAugShape.U.card := Finset.card_le_card Finset.inter_subset_left
      _ = (α 0).U.card := Finset.card_map _
      _ ≤ D_SoS := hU0
  have hDp_sub : Dp ⊆ P.toAugShape.U ∩ P.toAugShape.V := Finset.filter_subset _ _
  have hfac_ratio := AugShape.factorial_le_pow_mul_factorial
    (Finset.card_le_card hDp_sub) hUV_le_D
  have hBad_card : (P.toAugShape.U ∩ P.toAugShape.V).card - Dp.card = Bad.card :=
    (Finset.card_sdiff_of_subset hDp_sub).symm
  have hBad_le : (Bad.card : ℝ) ≤
      2 * (P.numIntersections : ℝ) +
        ((P.toAugShape.v : ℝ) - ((P.toAugShape.U.card + P.toAugShape.V.card : ℕ) : ℝ) / 2) := by
    have h1 : Bad.card ≤ BadInt.card + BadND.card :=
      (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
    have h2 : Bad.card ≤ P.numIntersections +
        ∑ i : Fin (m + 1), (Finset.univ \ ((α i).U ∪ (α i).V)).card :=
      h1.trans (Nat.add_le_add hBadInt_le hBadND_le)
    have h2R : (Bad.card : ℝ) ≤ (P.numIntersections : ℝ) +
        ∑ i : Fin (m + 1), ((Finset.univ \ ((α i).U ∪ (α i).V)).card : ℝ) := by
      exact_mod_cast h2
    linarith
  have hDge1 : (1 : ℝ) ≤ D_SoS := by exact_mod_cast hD
  have hfact_pos : (0 : ℝ) < ((P.toAugShape.U ∩ P.toAugShape.V).card.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlag : (numDecomp P : ℝ) * (Fintype.card (decompStabilizer P) : ℝ) =
      (Fintype.card P.toAugShape.autGroup : ℝ) := by
    exact_mod_cast numDecomp_mul_card_stabilizer P
  have hmain : (numDecomp P : ℝ) * (((P.toAugShape.U ∩ P.toAugShape.V).card.factorial : ℕ) : ℝ) ≤
      (D_SoS : ℝ) ^ (Bad.card : ℝ) * (Fintype.card P.toAugShape.autGroup : ℝ) := by
    rw [← hlag, Real.rpow_natCast]
    have hnat : numDecomp P * (P.toAugShape.U ∩ P.toAugShape.V).card.factorial ≤
        D_SoS ^ Bad.card * (numDecomp P * Fintype.card (decompStabilizer P)) := by
      rw [← hBad_card]
      calc numDecomp P * (P.toAugShape.U ∩ P.toAugShape.V).card.factorial
          ≤ numDecomp P * (D_SoS ^ ((P.toAugShape.U ∩ P.toAugShape.V).card - Dp.card) *
              Dp.card.factorial) := Nat.mul_le_mul_left _ hfac_ratio
        _ ≤ numDecomp P * (D_SoS ^ ((P.toAugShape.U ∩ P.toAugShape.V).card - Dp.card) *
              Fintype.card (decompStabilizer P)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDp_fact)
        _ = _ := by ring
    exact_mod_cast hnat
  calc (numDecomp P : ℝ)
      ≤ ((D_SoS : ℝ) ^ (Bad.card : ℝ) * (Fintype.card P.toAugShape.autGroup : ℝ)) /
          (((P.toAugShape.U ∩ P.toAugShape.V).card.factorial : ℕ) : ℝ) :=
        (le_div_iff₀ hfact_pos).mpr hmain
    _ = (D_SoS : ℝ) ^ (Bad.card : ℝ) /
          (((P.toAugShape.U ∩ P.toAugShape.V).card.factorial : ℕ) : ℝ) *
          (Fintype.card P.toAugShape.autGroup : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hDge1 hBad_le) hfact_pos.le)
          (Nat.cast_nonneg _)

/-- Membership characterization of `decompStabilizer P`. -/
theorem mem_decompStabilizer {m : ℕ} {α : Fin (m + 1) → AugShape}
    {P : AugIntersectionPattern α} {σ : P.toAugShape.autGroup} :
    σ ∈ decompStabilizer P ↔
      ∀ i : Fin (m + 1), ∃ g : (α i).autGroup,
        ∀ u : Fin (α i).v, σ.1 (P.augFactorEmbed i u) = P.augFactorEmbed i (g.1 u) := by
  rfl

/-- `numDecomp P` equals the subgroup index `(decompStabilizer P).index`. -/
theorem numDecomp_eq_index {m : ℕ} {α : Fin (m + 1) → AugShape}
    (P : AugIntersectionPattern α) :
    numDecomp P = (decompStabilizer P).index := by
  rfl

end AugIntersectionPattern

end Papers.arxiv_2111_09250
