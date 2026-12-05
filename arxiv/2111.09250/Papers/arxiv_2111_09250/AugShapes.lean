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

public import Papers.arxiv_2111_09250.SparseDecomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Shapes, Orbit Collapse, Automorphisms, and Intersection Pattern Counting

Formalization of Section 6.5 (`psdness.tex:881-1114`), Proposition `prop:midshape-aut`
(`psdness.tex:1528-1548`), and Proposition `prop:edge-bound-in-composition`
(`psdness.tex:1650-1666`):

- `AugShape`, `AugShape.embed`, `AugShape.autGroup`, `AugShape.subGraphMatrix`,
  `AugShape.subGraphMatrix_eq_card_aut_smul_sum_ribbons`, `AugShape.ofRibbon`, and
  `sum_equivariant_augRibbons_eq_sum_shapes` (grouping any `Equiv.Perm (Fin n)`-invariant
  ribbon family into shape graph matrices weighted by `1 / |Aut(α)|`).
- `AugShape.dormantVerts`, `AugShape.HasPermissibleIndicators`, `midshape_aut_bound`
  (`prop:midshape-aut`), and `edge_bound_in_composition` (`prop:edge-bound-in-composition`).
- `AugIntersectionPattern`, `PatternEquiv`, `numDecomp` (`N_P(τ_P)`, `def:np`),
  `composable_factorial_bound` (`psdness.tex:1043`), `count_nonequivalent_intersection_patterns`
  (`lem:count-nonequivalent-intersection-patterns`, `psdness.tex:1000-1078`), `bound_np`
  (`lem:bound-np`, `psdness.tex:1080-1113`), and `full_shape_decomposition`
  (`lem:full-shape-decomposition`, `psdness.tex:940-987`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Augmented shapes, embeddings, automorphisms, and graph matrices -/

/-- Injection `NonDiagEdge m ↪ NonDiagEdge n` induced by `φ : Fin m ↪ Fin n`. -/
@[expose, simps]
def mapNonDiagEdgeEmb {m n : ℕ} (φ : Fin m ↪ Fin n) : NonDiagEdge m ↪ NonDiagEdge n :=
  ⟨mapNonDiagEdge φ, mapNonDiagEdge_injective φ⟩

/-- `mapNonDiagEdgeEmb` on `refl` is `refl`. -/
theorem mapNonDiagEdgeEmb_refl {m : ℕ} :
    mapNonDiagEdgeEmb (Function.Embedding.refl (Fin m)) = Function.Embedding.refl _ :=
  Function.Embedding.ext fun e ↦ mapNonDiagEdge_refl e

/-- `mapNonDiagEdgeEmb` respects composition of embeddings. -/
theorem mapNonDiagEdgeEmb_trans {m k n : ℕ} (ψ : Fin m ↪ Fin k) (φ : Fin k ↪ Fin n) :
    (mapNonDiagEdgeEmb ψ).trans (mapNonDiagEdgeEmb φ) = mapNonDiagEdgeEmb (ψ.trans φ) :=
  Function.Embedding.ext fun e ↦ (mapNonDiagEdge_trans ψ φ e).symm

/-- Explicit action of `mapNonDiagEdge φ` on `s(a, b)`. -/
theorem mapNonDiagEdge_mk {m n : ℕ} (φ : Fin m ↪ Fin n) {a b : Fin m} (h : a ≠ b) :
    mapNonDiagEdge φ ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ =
      ⟨s(φ a, φ b), Sym2.mk_isDiag_iff.not.mpr (fun hEq ↦ h (φ.injective hEq))⟩ := by
  apply Subtype.ext; ext w
  simp only [mem_mapNonDiagEdge_iff, Sym2.mem_iff]
  constructor
  · rintro ⟨u, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

/-- Augmented shape carrying Fourier edges `E`, missing-edge indicators `F_miss`, and
quasi-missing-edge indicator families `Q_quasi` on canonical vertex set `Fin v`. -/
@[ext]
structure AugShape where
  /-- Number of vertices `|V(α)|`. -/
  v : ℕ
  /-- Multiset of Fourier-character edges. -/
  E : Multiset (NonDiagEdge v)
  /-- Left boundary `U_α ⊆ Fin v`. -/
  U : Finset (Fin v)
  /-- Right boundary `V_α ⊆ Fin v`. -/
  V : Finset (Fin v)
  /-- Set of missing-edge indicators. -/
  F_miss : Finset (NonDiagEdge v)
  /-- Multiset of quasi-missing-edge indicator edge sets. -/
  Q_quasi : Multiset (Finset (NonDiagEdge v))

namespace AugShape

/-- Underlying Fourier `Shape` (forgetting missing and quasi-missing indicators). -/
@[expose, simps]
def toShape (α : AugShape) : Shape where
  v := α.v
  E := α.E
  U := α.U
  V := α.V

/-- Transposed augmented shape swapping `U` and `V`. -/
@[expose, simps]
def transpose (α : AugShape) : AugShape where
  v := α.v
  E := α.E
  U := α.V
  V := α.U
  F_miss := α.F_miss
  Q_quasi := α.Q_quasi

/-- Non-`(U ∩ V)` vertex set `Fin α.v \ (U_α ∩ V_α)`. -/
@[expose]
def nonABVerts (α : AugShape) : Finset (Fin α.v) :=
  Finset.univ \ (α.U ∩ α.V)

/-- Set-difference formula for `AugShape.nonABVerts`. -/
theorem nonABVerts_eq (α : AugShape) : α.nonABVerts = Finset.univ \ (α.U ∩ α.V) := rfl

/-- Simple edge support of `α.E`. -/
@[expose]
noncomputable def edgeSupport (α : AugShape) : Finset (NonDiagEdge α.v) := by
  classical
  exact α.E.toFinset

/-- Equality characterizing `AugShape.edgeSupport`. -/
theorem edgeSupport_eq (α : AugShape) :
    α.edgeSupport = @Multiset.toFinset _ (Classical.decEq _) α.E := by
  classical unfold edgeSupport; ext; simp

/-- Non-`(U ∩ V)` edge support of `α`. -/
@[expose]
noncomputable def nonABEdges (α : AugShape) : Finset (NonDiagEdge α.v) :=
  α.edgeSupport ∩ edgesInside α.nonABVerts

/-- Intersection formula for `AugShape.nonABEdges`. -/
theorem nonABEdges_eq (α : AugShape) :
    α.nonABEdges = α.edgeSupport ∩ edgesInside α.nonABVerts := rfl

/-- An augmented shape is `C'`-sparse if its non-`(U ∩ V)` edges have cardinality at most
`C' * |V(α) \ (U_α ∩ V_α)|`. -/
@[expose]
def IsSparse (C' : ℕ) (α : AugShape) : Prop :=
  α.nonABEdges.card ≤ C' * α.nonABVerts.card

/-- Characterization of `AugShape.IsSparse`. -/
theorem isSparse_iff (C' : ℕ) (α : AugShape) :
    α.IsSparse C' ↔ α.nonABEdges.card ≤ C' * α.nonABVerts.card := Iff.rfl

/-- Embed an augmented shape `α` into `Fin n` along an injection `φ : Fin α.v ↪ Fin n`. -/
@[expose, simps]
def embed {n : ℕ} (α : AugShape) (φ : Fin α.v ↪ Fin n) : AugRibbon n where
  V := Finset.univ.map φ
  A := α.U.map φ
  B := α.V.map φ
  E := α.E.map (mapNonDiagEdge φ)
  F_miss := α.F_miss.map (mapNonDiagEdgeEmb φ)
  Q_quasi := α.Q_quasi.map fun S ↦ S.map (mapNonDiagEdgeEmb φ)
  hA := Finset.map_subset_map.mpr (Finset.subset_univ _)
  hB := Finset.map_subset_map.mpr (Finset.subset_univ _)
  hE := fun e he v hv ↦ by
    obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp he
    obtain ⟨u, _, rfl⟩ := (mem_mapNonDiagEdge_iff φ e₀ v).mp hv
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
  hF := fun e he v hv ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨u, _, rfl⟩ := (mem_mapNonDiagEdge_iff φ e₀ v).mp hv
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
  hQ := fun S hS e he v hv ↦ by
    obtain ⟨S₀, _, rfl⟩ := Multiset.mem_map.mp hS
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨u, _, rfl⟩ := (mem_mapNonDiagEdge_iff φ e₀ v).mp hv
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩

/-- `embed` commutes with `AugRibbon.mapPerm`. -/
theorem embed_mapPerm {n : ℕ} (α : AugShape) (φ : Fin α.v ↪ Fin n) (σ : Equiv.Perm (Fin n)) :
    (α.embed φ).mapPerm σ = α.embed (φ.trans σ.toEmbedding) := by
  have he : ∀ e : NonDiagEdge α.v,
      permEdgeEmb σ (mapNonDiagEdge φ e) = mapNonDiagEdge (φ.trans σ.toEmbedding) e := fun e ↦ by
    simp only [permEdgeEmb_apply, mapNonDiagEdge_trans]
  have hefn : (mapNonDiagEdgeEmb φ).trans (permEdgeEmb σ) =
      mapNonDiagEdgeEmb (φ.trans σ.toEmbedding) := Function.Embedding.ext he
  apply AugRibbon.ext
  · simp [embed, Finset.map_map]
  · simp [embed, Finset.map_map]
  · simp [embed, Finset.map_map]
  · simp only [AugRibbon.mapPerm_E,
    embed, Multiset.map_map]
    exact Multiset.map_congr rfl fun e _ ↦ he e
  · simp [embed, Finset.map_map, hefn]
  · simp only [
    AugRibbon.mapPerm_Q_quasi, embed, Multiset.map_map]
    exact Multiset.map_congr rfl fun S _ ↦ by
      change (S.map (mapNonDiagEdgeEmb φ)).map (permEdgeEmb σ) =
        S.map (mapNonDiagEdgeEmb (φ.trans σ.toEmbedding))
      rw [Finset.map_map, hefn]

/-- Automorphism group `Aut(α)` of an augmented shape `α`. -/
@[expose]
def autGroup (α : AugShape) : Subgroup (Equiv.Perm (Fin α.v)) where
  carrier := { σ |
    α.U.map σ.toEmbedding = α.U ∧
    α.V.map σ.toEmbedding = α.V ∧
    α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E ∧
    α.F_miss.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.F_miss ∧
    α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) = α.Q_quasi }
  mul_mem' := by
    rintro σ τ ⟨hσU, hσV, hσE, hσF, hσQ⟩ ⟨hτU, hτV, hτE, hτF, hτQ⟩
    have hcomp : (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := by ext x; rfl
    have hecomp : mapNonDiagEdgeEmb (σ * τ).toEmbedding =
        (mapNonDiagEdgeEmb τ.toEmbedding).trans (mapNonDiagEdgeEmb σ.toEmbedding) := by
      rw [hcomp, mapNonDiagEdgeEmb_trans]
    refine ⟨by rw [hcomp, ← Finset.map_map, hτU, hσU],
      by rw [hcomp, ← Finset.map_map, hτV, hσV], ?_,
      by rw [hecomp, ← Finset.map_map, hτF, hσF], ?_⟩
    · have hE : mapNonDiagEdge (σ * τ).toEmbedding =
          mapNonDiagEdge σ.toEmbedding ∘ mapNonDiagEdge τ.toEmbedding := by
        funext e; exact congrArg (fun f : _ ↪ _ ↦ f e) hecomp
      rw [hE, ← Multiset.map_map, hτE, hσE]
    · have hQ : (fun S : Finset (NonDiagEdge α.v) ↦ S.map (mapNonDiagEdgeEmb (σ * τ).toEmbedding)) =
          (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) ∘
          (fun S ↦ S.map (mapNonDiagEdgeEmb τ.toEmbedding)) := by
        funext S; simp only [Function.comp_apply, hecomp, Finset.map_map]
      rw [hQ, ← Multiset.map_map, hτQ, hσQ]
  one_mem' := by
    have hone : (1 : Equiv.Perm (Fin α.v)).toEmbedding = Function.Embedding.refl _ := by ext x; rfl
    simp [hone, mapNonDiagEdgeEmb_refl]
  inv_mem' := by
    rintro σ ⟨hσU, hσV, hσE, hσF, hσQ⟩
    have hcomp : σ.toEmbedding.trans σ⁻¹.toEmbedding = Function.Embedding.refl _ := by
      ext x; simp
    have hecomp : (mapNonDiagEdgeEmb σ.toEmbedding).trans (mapNonDiagEdgeEmb σ⁻¹.toEmbedding) =
        Function.Embedding.refl _ := by
      rw [mapNonDiagEdgeEmb_trans, hcomp, mapNonDiagEdgeEmb_refl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [← hσU]
      rw [Finset.map_map, hcomp, Finset.map_refl]
    · conv_lhs => rw [← hσV]
      rw [Finset.map_map, hcomp, Finset.map_refl]
    · conv_lhs => rw [← hσE]
      rw [Multiset.map_map]
      have : mapNonDiagEdge σ⁻¹.toEmbedding ∘ mapNonDiagEdge σ.toEmbedding = id := by
        funext e; exact congrArg (fun f : _ ↪ _ ↦ f e) hecomp
      rw [this, Multiset.map_id]
    · conv_lhs => rw [← hσF]
      rw [Finset.map_map, hecomp, Finset.map_refl]
    · conv_lhs => rw [← hσQ]
      rw [Multiset.map_map]
      have : (fun S : Finset (NonDiagEdge α.v) ↦ S.map (mapNonDiagEdgeEmb σ⁻¹.toEmbedding)) ∘
          (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) = id := by
        funext S; simp only [Function.comp_apply, id_eq, Finset.map_map, hecomp, Finset.map_refl]
      rw [this, Multiset.map_id]

/-- `α.autGroup` is finite. -/
noncomputable instance instFintypeAutGroup (α : AugShape) : Fintype α.autGroup := by
  classical exact inferInstance

/-- Two embeddings of `α` yield the same augmented ribbon iff they differ by an automorphism in
`α.autGroup`. -/
theorem embed_eq_embed_iff {n : ℕ} (α : AugShape) (φ₁ φ₂ : Fin α.v ↪ Fin n) :
    α.embed φ₁ = α.embed φ₂ ↔ ∃ σ : α.autGroup, σ.1.toEmbedding.trans φ₂ = φ₁ := by
  constructor
  · intro hEq
    have hV : Finset.univ.map φ₁ = Finset.univ.map φ₂ := congrArg AugRibbon.V hEq
    have hA : α.U.map φ₁ = α.U.map φ₂ := congrArg AugRibbon.A hEq
    have hB : α.V.map φ₁ = α.V.map φ₂ := congrArg AugRibbon.B hEq
    have hE : α.E.map (mapNonDiagEdge φ₁) = α.E.map (mapNonDiagEdge φ₂) := congrArg AugRibbon.E hEq
    have hF : α.F_miss.map (mapNonDiagEdgeEmb φ₁) = α.F_miss.map (mapNonDiagEdgeEmb φ₂) :=
      congrArg AugRibbon.F_miss hEq
    have hQ : α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb φ₁)) =
        α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb φ₂)) := congrArg AugRibbon.Q_quasi hEq
    have hsurj : ∀ u : Fin α.v, ∃ w : Fin α.v, φ₂ w = φ₁ u := fun u ↦ by
      have hmem : φ₁ u ∈ Finset.univ.map φ₂ := by
        rw [← hV]; exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
      obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hmem
      exact ⟨w, hw⟩
    let f : Fin α.v → Fin α.v := fun u ↦ Classical.choose (hsurj u)
    have hf : ∀ u, φ₂ (f u) = φ₁ u := fun u ↦ Classical.choose_spec (hsurj u)
    have hfinj : Function.Injective f := fun u₁ u₂ h ↦
      φ₁.injective (by rw [← hf u₁, ← hf u₂, h])
    let σ : Equiv.Perm (Fin α.v) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hσφ : σ.toEmbedding.trans φ₂ = φ₁ := Function.Embedding.ext hf
    have heσ : (mapNonDiagEdgeEmb σ.toEmbedding).trans (mapNonDiagEdgeEmb φ₂) =
        mapNonDiagEdgeEmb φ₁ := by
      rw [mapNonDiagEdgeEmb_trans, hσφ]
    have hmemU : α.U.map σ.toEmbedding = α.U := by
      have := hA; rw [← hσφ, ← Finset.map_map] at this
      exact Finset.map_injective φ₂ this
    have hmemV : α.V.map σ.toEmbedding = α.V := by
      have := hB; rw [← hσφ, ← Finset.map_map] at this
      exact Finset.map_injective φ₂ this
    have hmemE : α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E := by
      have h1 : (α.E.map (mapNonDiagEdge σ.toEmbedding)).map (mapNonDiagEdge φ₂) =
          α.E.map (mapNonDiagEdge φ₂) := by
        rw [Multiset.map_map]
        have : mapNonDiagEdge φ₂ ∘ mapNonDiagEdge σ.toEmbedding = mapNonDiagEdge φ₁ := by
          funext e; exact congrArg (fun g : _ ↪ _ ↦ g e) heσ
        rw [this, hE]
      exact Multiset.map_injective (mapNonDiagEdge_injective φ₂) h1
    have hmemF : α.F_miss.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.F_miss := by
      have := hF; rw [← heσ, ← Finset.map_map] at this
      exact Finset.map_injective (mapNonDiagEdgeEmb φ₂) this
    have hmemQ : α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) = α.Q_quasi := by
      have h1 : (α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding))).map
            (fun S ↦ S.map (mapNonDiagEdgeEmb φ₂)) =
          α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb φ₂)) := by
        rw [Multiset.map_map]
        have : (fun S : Finset (NonDiagEdge α.v) ↦ S.map (mapNonDiagEdgeEmb φ₂)) ∘
            (fun S : Finset (NonDiagEdge α.v) ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) =
            (fun S : Finset (NonDiagEdge α.v) ↦ S.map (mapNonDiagEdgeEmb φ₁)) := by
          funext S; simp only [Function.comp_apply, Finset.map_map, heσ]
        rw [this, hQ]
      exact Multiset.map_injective (Finset.map_injective (mapNonDiagEdgeEmb φ₂)) h1
    exact ⟨⟨σ, hmemU, hmemV, hmemE, hmemF, hmemQ⟩, hσφ⟩
  · rintro ⟨⟨σ, hσU, hσV, hσE, hσF, hσQ⟩, rfl⟩
    have heσ : (mapNonDiagEdgeEmb σ.toEmbedding).trans (mapNonDiagEdgeEmb φ₂) =
        mapNonDiagEdgeEmb (σ.toEmbedding.trans φ₂) := mapNonDiagEdgeEmb_trans _ _
    apply AugRibbon.ext
    · change Finset.univ.map (σ.toEmbedding.trans φ₂) = Finset.univ.map φ₂
      rw [← Finset.map_map]
      congr 1; ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact iff_true_intro ⟨σ.symm x, by simp⟩
    · change α.U.map (σ.toEmbedding.trans φ₂) = α.U.map φ₂
      rw [← Finset.map_map, hσU]
    · change α.V.map (σ.toEmbedding.trans φ₂) = α.V.map φ₂
      rw [← Finset.map_map, hσV]
    · change α.E.map (mapNonDiagEdge (σ.toEmbedding.trans φ₂)) = α.E.map (mapNonDiagEdge φ₂)
      have hE : mapNonDiagEdge (σ.toEmbedding.trans φ₂) =
          mapNonDiagEdge φ₂ ∘ mapNonDiagEdge σ.toEmbedding := by
        funext e; exact (congrArg (fun g : _ ↪ _ ↦ g e) heσ).symm
      rw [hE, ← Multiset.map_map, hσE]
    · change α.F_miss.map (mapNonDiagEdgeEmb (σ.toEmbedding.trans φ₂)) =
        α.F_miss.map (mapNonDiagEdgeEmb φ₂)
      rw [← heσ, ← Finset.map_map, hσF]
    · change α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb (σ.toEmbedding.trans φ₂))) =
        α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb φ₂))
      have : (fun S : Finset (NonDiagEdge α.v) ↦
            S.map (mapNonDiagEdgeEmb (σ.toEmbedding.trans φ₂))) =
          (fun S ↦ S.map (mapNonDiagEdgeEmb φ₂)) ∘
            (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) := by
        funext S; simp only [Function.comp_apply, Finset.map_map, heσ]
      rw [this, ← Multiset.map_map, hσQ]

/-- Finite set of all augmented ribbons on `Fin n` of shape `α`. -/
@[expose]
noncomputable def ribbons (α : AugShape) (n : ℕ) : Finset (AugRibbon n) := by
  classical exact Finset.univ.image (fun φ : Fin α.v ↪ Fin n ↦ α.embed φ)

/-- Image formula for `AugShape.ribbons`. -/
theorem ribbons_eq (α : AugShape) (n : ℕ) :
    α.ribbons n = @Finset.image _ _ (Classical.decEq _)
      (fun φ : Fin α.v ↪ Fin n ↦ α.embed φ) Finset.univ := rfl

/-- Augmented graph matrix `M_α` restricted to `SubsetsLe n d`. -/
@[expose]
noncomputable def subGraphMatrix (α : AugShape) (n d : ℕ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ φ : Fin α.v ↪ Fin n, (α.embed φ).subMatrix d p ω

/-- Sum formula for `AugShape.subGraphMatrix`. -/
theorem subGraphMatrix_eq_sum (α : AugShape) (n d : ℕ) (p : ℝ) (ω : NonDiagEdge n → Bool) :
    α.subGraphMatrix n d p ω = ∑ φ : Fin α.v ↪ Fin n, (α.embed φ).subMatrix d p ω := rfl

/-- **Orbit-stabilizer formula for augmented graph matrices**:
`M_α = |Aut(α)| • ∑_{R ∈ α.ribbons n} M_R`. -/
theorem subGraphMatrix_eq_card_aut_smul_sum_ribbons (α : AugShape) (n d : ℕ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    α.subGraphMatrix n d p ω =
      (Fintype.card α.autGroup : ℝ) • ∑ R ∈ α.ribbons n, R.subMatrix d p ω := by
  classical
  unfold subGraphMatrix
  rw [Finset.smul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin α.v ↪ Fin n)))
    (t := α.ribbons n) (g := fun φ ↦ α.embed φ)
    (fun φ _ ↦ by simp [ribbons]) (fun φ ↦ (α.embed φ).subMatrix d p ω)
  rw [← hfib]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hcong : ∀ φ ∈ Finset.univ.filter (fun φ : Fin α.v ↪ Fin n ↦ α.embed φ = R),
      (α.embed φ).subMatrix d p ω = R.subMatrix d p ω := fun φ hφ ↦ by
    rw [(Finset.mem_filter.mp hφ).2]
  rw [Finset.sum_congr rfl hcong, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  simp only [ribbons, Finset.mem_image, Finset.mem_univ, true_and] at hR
  obtain ⟨φ₀, rfl⟩ := hR
  have hcard : (Finset.univ.filter (fun φ : Fin α.v ↪ Fin n ↦ α.embed φ = α.embed φ₀)).card =
      Fintype.card α.autGroup := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun φ hφ ↦ Classical.choose
        ((α.embed_eq_embed_iff φ φ₀).mp (Finset.mem_filter.mp hφ).2))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro φ₁ hφ₁ φ₂ hφ₂ hEq
      have h1 :=
        Classical.choose_spec ((α.embed_eq_embed_iff φ₁ φ₀).mp (Finset.mem_filter.mp hφ₁).2)
      have h2 :=
        Classical.choose_spec ((α.embed_eq_embed_iff φ₂ φ₀).mp (Finset.mem_filter.mp hφ₂).2)
      rw [← h1, ← h2, hEq]
    · intro σ _
      refine ⟨σ.1.toEmbedding.trans φ₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (α.embed_eq_embed_iff _ _).mpr ⟨σ, rfl⟩⟩, ?_⟩
      have hspec := Classical.choose_spec
        ((α.embed_eq_embed_iff (σ.1.toEmbedding.trans φ₀) φ₀).mp
          ((α.embed_eq_embed_iff _ _).mpr ⟨σ, rfl⟩))
      apply Subtype.ext; apply Equiv.ext; intro x
      exact φ₀.injective (congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hspec)
  exact congrArg (Nat.cast (R := ℝ)) hcard

/-- Transposition identity `M_{αᵀ} = (M_α)ᵀ`. -/
theorem subGraphMatrix_transpose (α : AugShape) (n d : ℕ) (p : ℝ) (ω : NonDiagEdge n → Bool) :
    α.transpose.subGraphMatrix n d p ω = (α.subGraphMatrix n d p ω)ᵀ := by
  unfold subGraphMatrix
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  ext I J
  simp [Matrix.transpose_apply, AugRibbon.subMatrix_apply, embed, transpose,
    and_comm]

/-- Helper: any two injections `Fin k ↪ Fin n` are conjugate by a permutation of `Fin n`. -/
private lemma exists_perm_trans_eq {k n : ℕ} (φ₀ φ₁ : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), φ₀.trans σ.toEmbedding = φ₁ := by
  classical
  let S₀ : Finset (Fin n) := Finset.univ.map φ₀
  let S₁ : Finset (Fin n) := Finset.univ.map φ₁
  have hS₀ : S₀.card = k := by simp [S₀]
  have hS₁ : S₁.card = k := by simp [S₁]
  have hcomp : (Finset.univ \ S₀).card = (Finset.univ \ S₁).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hS₀, hS₁]
  let eOut : {x : Fin n // x ∈ Finset.univ \ S₀} ≃ {x : Fin n // x ∈ Finset.univ \ S₁} :=
    Finset.equivOfCardEq hcomp
  let f : Fin n → Fin n := fun x ↦
    if hx : x ∈ S₀ then
      φ₁ (Classical.choose (Finset.mem_map.mp hx))
    else
      (eOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  have hfinj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    by_cases hx : x ∈ S₀ <;> by_cases hy : y ∈ S₀
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have h1 := (Classical.choose_spec (Finset.mem_map.mp hx)).2
      have h2 := (Classical.choose_spec (Finset.mem_map.mp hy)).2
      rw [← h1, ← h2, φ₁.injective hxy]
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmem : φ₁ (Classical.choose (Finset.mem_map.mp hx)) ∈ S₁ :=
        Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rw [hxy] at hmem
      exact ((Finset.mem_sdiff.mp (eOut _).2).2 hmem).elim
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmem : φ₁ (Classical.choose (Finset.mem_map.mp hy)) ∈ S₁ :=
        Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rw [← hxy] at hmem
      exact ((Finset.mem_sdiff.mp (eOut _).2).2 hmem).elim
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eOut.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  ext i
  have hi : φ₀ i ∈ S₀ := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply,
    f, hi, ↓reduceDIte]
  have hspec := (Classical.choose_spec (Finset.mem_map.mp hi)).2
  rw [φ₀.injective hspec]

/-- Every edge inside the image of `φ : Fin m ↪ Fin n` has a unique preimage under
`mapNonDiagEdge φ`. -/
theorem exists_preimage_mapNonDiagEdge {m n : ℕ} (φ : Fin m ↪ Fin n) (ed : NonDiagEdge n)
    (hed : ∀ u ∈ ed.1, u ∈ Finset.univ.map φ) :
    ∃ e₀ : NonDiagEdge m, mapNonDiagEdge φ e₀ = ed := by
  rcases ed with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hnd
    obtain ⟨ix, _, rfl⟩ := Finset.mem_map.mp (hed x (Sym2.mem_mk_left x y))
    obtain ⟨iy, _, rfl⟩ := Finset.mem_map.mp (hed y (Sym2.mem_mk_right _ y))
    have hixy : ix ≠ iy := fun h ↦ hxy (congrArg φ h)
    exact ⟨⟨s(ix, iy), Sym2.mk_isDiag_iff.not.mpr hixy⟩, mapNonDiagEdge_mk φ hixy⟩

/-- Pull back an edge inside `Finset.univ.map φ` to `NonDiagEdge m`. -/
noncomputable def pullEdge {m n : ℕ} (φ : Fin m ↪ Fin n) (ed : NonDiagEdge n)
    (hed : ∀ u ∈ ed.1, u ∈ Finset.univ.map φ) : NonDiagEdge m :=
  Classical.choose (exists_preimage_mapNonDiagEdge φ ed hed)

private lemma mapNonDiagEdge_pullEdge {m n : ℕ} (φ : Fin m ↪ Fin n) (ed : NonDiagEdge n)
    (hed : ∀ u ∈ ed.1, u ∈ Finset.univ.map φ) :
    mapNonDiagEdge φ (pullEdge φ ed hed) = ed :=
  Classical.choose_spec (exists_preimage_mapNonDiagEdge φ ed hed)

/-- Canonical embedding `Fin R.V.card ↪ Fin n` enumerating `R.V` in increasing order. -/
noncomputable def canonEmbed {n : ℕ} (R : AugRibbon n) : Fin R.V.card ↪ Fin n :=
  (R.V.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

/-- `Finset.univ.map (canonEmbed R) = R.V`. -/
theorem map_univ_canonEmbed {n : ℕ} (R : AugRibbon n) :
    Finset.univ.map (canonEmbed R) = R.V := by
  ext x
  simp only [canonEmbed, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, OrderIso.coe_toEquiv, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨i, rfl⟩; exact (R.V.orderIsoOfFin rfl i).2
  · intro hx
    refine ⟨(R.V.orderIsoOfFin rfl).symm ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val ((R.V.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

/-- Canonical `AugShape` extracted from an augmented ribbon `R : AugRibbon n`. -/
@[expose]
noncomputable def ofRibbon {n : ℕ} (R : AugRibbon n) : AugShape := by
  classical
  let φ := canonEmbed R
  have hV : Finset.univ.map φ = R.V := map_univ_canonEmbed R
  let pullSet : (S : Finset (NonDiagEdge n)) → (∀ e ∈ S, ∀ v ∈ e.1, v ∈ R.V) →
      Finset (NonDiagEdge R.V.card) := fun S hS ↦
    S.attach.image fun ⟨e, he⟩ ↦ pullEdge φ e (fun v hv ↦ hV.symm ▸ hS e he v hv)
  exact
    { v := R.V.card
      U := Finset.univ.filter fun i ↦ φ i ∈ R.A
      V := Finset.univ.filter fun i ↦ φ i ∈ R.B
      E := R.E.attach.map fun ⟨e, he⟩ ↦ pullEdge φ e (fun v hv ↦ hV.symm ▸ R.hE e he v hv)
      F_miss := pullSet R.F_miss R.hF
      Q_quasi := R.Q_quasi.attach.map fun ⟨S, hS⟩ ↦ pullSet S (R.hQ S hS) }

/-- Embedding `AugShape.ofRibbon R` along `canonEmbed R` recovers `R` identically. -/
theorem ofRibbon_embed {n : ℕ} (R : AugRibbon n) :
    (ofRibbon R).embed (canonEmbed R) = R := by
  classical
  let φ := canonEmbed R
  have hV : Finset.univ.map φ = R.V := map_univ_canonEmbed R
  have hpull_map : ∀ (S : Finset (NonDiagEdge n)) (hS : ∀ e ∈ S, ∀ v ∈ e.1, v ∈ R.V),
      (S.attach.image fun ⟨e, he⟩ ↦
        pullEdge φ e (fun v hv ↦ hV.symm ▸ hS e he v hv)).map (mapNonDiagEdgeEmb φ) = S := by
    intro S hS; ext e
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨⟨e₀, he₀⟩, rfl⟩, rfl⟩
      rw [show mapNonDiagEdgeEmb φ _ = e₀ from mapNonDiagEdge_pullEdge φ e₀ _]
      exact he₀
    · intro he
      exact ⟨pullEdge φ e (fun v hv ↦ hV.symm ▸ hS e he v hv),
        ⟨⟨e, he⟩, rfl⟩, mapNonDiagEdge_pullEdge φ e _⟩
  apply AugRibbon.ext
  · exact hV
  · ext x; simp only [embed, ofRibbon, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV.symm ▸ R.hA hx)
      exact ⟨i, hx, rfl⟩
  · ext x; simp only [embed, ofRibbon, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV.symm ▸ R.hB hx)
      exact ⟨i, hx, rfl⟩
  · simp only [embed, ofRibbon, Multiset.map_map]
    calc R.E.attach.map _ = R.E.attach.map Subtype.val :=
          Multiset.map_congr rfl fun ⟨e, he⟩ _ ↦ mapNonDiagEdge_pullEdge φ e _
      _ = R.E := Multiset.attach_map_val R.E
  · exact hpull_map R.F_miss R.hF
  · simp only [embed, ofRibbon, Multiset.map_map]
    calc R.Q_quasi.attach.map _ = R.Q_quasi.attach.map Subtype.val :=
          Multiset.map_congr rfl fun ⟨S, hS⟩ _ ↦ hpull_map S (R.hQ S hS)
      _ = R.Q_quasi := Multiset.attach_map_val R.Q_quasi

/-- `R ∈ (AugShape.ofRibbon R).ribbons n`. -/
theorem mem_ofRibbon_ribbons {n : ℕ} (R : AugRibbon n) :
    R ∈ (ofRibbon R).ribbons n := by
  classical
  exact Finset.mem_image.mpr ⟨canonEmbed R, Finset.mem_univ _, ofRibbon_embed R⟩

/-- For any embedding `φ₀`, `α.ribbons n` is the full `Equiv.Perm (Fin n)`-orbit of `α.embed φ₀`. -/
theorem ribbons_eq_perm_orbit {n : ℕ} (α : AugShape) (φ₀ : Fin α.v ↪ Fin n) :
    α.ribbons n =
      @Finset.image _ _ (Classical.decEq _)
        (fun σ : Equiv.Perm (Fin n) ↦ (α.embed φ₀).mapPerm σ) Finset.univ := by
  classical
  ext R
  simp only [ribbons, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨φ₁, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_perm_trans_eq φ₀ φ₁
    exact ⟨σ, by rw [embed_mapPerm, hσ]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨φ₀.trans σ.toEmbedding, (embed_mapPerm α φ₀ σ).symm⟩

/-- Two augmented ribbons on `Fin n` generate the same `ribbons` orbit iff they are
`mapPerm`-conjugate. -/
theorem ofRibbon_ribbons_eq_iff {n : ℕ} (R₁ R₂ : AugRibbon n) :
    (ofRibbon R₁).ribbons n = (ofRibbon R₂).ribbons n ↔
      ∃ σ : Equiv.Perm (Fin n), R₁.mapPerm σ = R₂ := by
  classical
  have h1 := ribbons_eq_perm_orbit (ofRibbon R₁) (canonEmbed R₁)
  have h2 := ribbons_eq_perm_orbit (ofRibbon R₂) (canonEmbed R₂)
  rw [ofRibbon_embed R₁] at h1
  rw [ofRibbon_embed R₂] at h2
  rw [h1, h2]
  constructor
  · intro hEq
    have hmem : R₂ ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ R₁.mapPerm σ) := by
      rw [hEq]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, AugRibbon.mapPerm_one R₂⟩
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, rfl⟩
    ext R; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * σ⁻¹, by rw [← AugRibbon.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * σ, by rw [AugRibbon.mapPerm_mul]⟩

/-- Canonical representative of a nonempty orbit of augmented ribbons. -/
noncomputable def orbitRep {n : ℕ} (O : Finset (AugRibbon n)) (hO : O.Nonempty) : AugRibbon n :=
  Classical.choose hO

theorem orbitRep_mem {n : ℕ} {O : Finset (AugRibbon n)} (hO : O.Nonempty) :
    orbitRep O hO ∈ O :=
  Classical.choose_spec hO

/-- **Universal equivariant orbit-to-shape collapse**:
any `Equiv.Perm (Fin n)`-invariant sum `∑ R ∈ 𝒮, w R • R.subMatrix d p ω` collapses identically
into a sum over distinct shape orbits `O ∈ 𝒮.image (fun R ↦ (ofRibbon R).ribbons n)`, weighted
by `w (R_O) / |Aut(α_O)|` times the shape graph matrix `α_O.subGraphMatrix n d p ω`. -/
theorem sum_equivariant_augRibbons_eq_sum_shapes {n d : ℕ} (p : ℝ) (ω : NonDiagEdge n → Bool)
    (𝒮 : Finset (AugRibbon n)) (w : AugRibbon n → ℝ)
    (h𝒮 : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n), R.mapPerm σ ∈ 𝒮 ↔ R ∈ 𝒮)
    (hw : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n), w (R.mapPerm σ) = w R) :
    let orbits := @Finset.image _ _ (Classical.decEq _) (fun R ↦ (ofRibbon R).ribbons n) 𝒮
    ∑ R ∈ 𝒮, w R • R.subMatrix d p ω =
      ∑ O ∈ orbits.attach,
        let hO : O.1.Nonempty := by
          obtain ⟨R, _, hEq⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp O.2
          exact ⟨R, hEq ▸ mem_ofRibbon_ribbons R⟩
        let R₀ := orbitRep O.1 hO
        let α := ofRibbon R₀
        (w R₀ / (Fintype.card α.autGroup : ℝ)) • α.subGraphMatrix n d p ω := by
  classical
  intro orbits
  have hfib := Finset.sum_fiberwise_of_maps_to (s := 𝒮) (t := orbits)
    (g := fun R ↦ (ofRibbon R).ribbons n)
    (fun R hR ↦ @Finset.mem_image_of_mem _ _ (Classical.decEq _) _ _ _ hR)
    (fun R ↦ w R • R.subMatrix d p ω)
  rw [← hfib, ← Finset.sum_attach orbits]
  refine Finset.sum_congr rfl fun ⟨O, hOmem⟩ _ ↦ ?_
  have hO : O.Nonempty := by
    obtain ⟨R, _, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hOmem
    exact ⟨R, mem_ofRibbon_ribbons R⟩
  set R₀ := orbitRep O hO
  set α := ofRibbon R₀
  have hR₀O : R₀ ∈ O := orbitRep_mem hO
  have hO_eq : O = α.ribbons n := by
    obtain ⟨R₁, _, hEq⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hOmem
    have hR₀in : R₀ ∈ (ofRibbon R₁).ribbons n := hEq ▸ hR₀O
    have h1 := ribbons_eq_perm_orbit (ofRibbon R₁) (canonEmbed R₁)
    rw [ofRibbon_embed R₁] at h1
    rw [h1] at hR₀in
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hR₀in
    exact hEq.symm.trans ((ofRibbon_ribbons_eq_iff R₁ R₀).mpr ⟨σ, hσ⟩)
  have hfilt_eq : 𝒮.filter (fun R ↦ (ofRibbon R).ribbons n = O) = α.ribbons n := by
    ext R
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hEq⟩; rw [← hO_eq, ← hEq]; exact mem_ofRibbon_ribbons R
    · intro hR
      have h1 := ribbons_eq_perm_orbit α (canonEmbed R₀)
      rw [ofRibbon_embed R₀] at h1
      rw [h1] at hR
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨R₁, hR₁𝒮, hEq1⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hOmem
      have hR₀𝒮 : R₀ ∈ 𝒮 := by
        have hR₀in : R₀ ∈ (ofRibbon R₁).ribbons n := hEq1 ▸ hR₀O
        have h2 := ribbons_eq_perm_orbit (ofRibbon R₁) (canonEmbed R₁)
        rw [ofRibbon_embed R₁] at h2
        rw [h2] at hR₀in
        obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp hR₀in
        rw [← hτ]
        exact (h𝒮 τ R₁).mpr hR₁𝒮
      exact ⟨(h𝒮 σ R₀).mpr hR₀𝒮,
        ((ofRibbon_ribbons_eq_iff R₀ (R₀.mapPerm σ)).mpr ⟨σ, rfl⟩).symm.trans hO_eq.symm⟩
  rw [hfilt_eq]
  have hw_const : ∀ R ∈ α.ribbons n, w R = w R₀ := fun R hR ↦ by
    have h1 := ribbons_eq_perm_orbit α (canonEmbed R₀)
    rw [ofRibbon_embed R₀] at h1
    rw [h1] at hR
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
    exact hw σ R₀
  have hsum : ∑ R ∈ α.ribbons n, w R • R.subMatrix d p ω =
      w R₀ • ∑ R ∈ α.ribbons n, R.subMatrix d p ω := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun R hR ↦ by rw [hw_const R hR]
  have haut_pos : (Fintype.card α.autGroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  dsimp only
  rw [hsum, α.subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul,
    div_mul_cancel₀ _ haut_pos]

/-! ### Dormant vertices, `prop:midshape-aut`, and `prop:edge-bound-in-composition` -/

/-- Dormant vertices of an augmented shape `α`: vertices in `U_α ∩ V_α` not incident to any
Fourier edge in `E(α)` (`psdness.tex:1022, 1542`). -/
@[expose]
noncomputable def dormantVerts (α : AugShape) : Finset (Fin α.v) := by
  classical
  exact (α.U ∩ α.V).filter fun u ↦ ∀ e ∈ α.E, u ∉ e.1

/-- Filter formula for `AugShape.dormantVerts`. -/
theorem dormantVerts_eq (α : AugShape) :
    α.dormantVerts =
      @Finset.filter _ (fun u ↦ ∀ e ∈ α.E, u ∉ e.1) (Classical.decPred _) (α.U ∩ α.V) := by
  classical unfold dormantVerts; ext; simp

/-- Structural permissibility indicator property for an augmented shape `α`:
1. Every permutation supported on `α.dormantVerts` preserves `F_miss` and `Q_quasi`, and
2. `|(U_α ∩ V_α) \ Dormant(α)| ≤ |V(α) \ (U_α ∪ V_α)|` (each non-dormant vertex in `U ∩ V` is
   charged to a distinct disconnected component / interior vertex, `psdness.tex:1037, 1543`). -/
@[expose]
def HasPermissibleIndicators (α : AugShape) : Prop :=
  (∀ σ : Equiv.Perm (Fin α.v), (∀ x, x ∉ α.dormantVerts → σ x = x) →
    α.F_miss.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.F_miss ∧
    α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) = α.Q_quasi) ∧
  ((α.U ∩ α.V) \ α.dormantVerts).card ≤ (Finset.univ \ (α.U ∪ α.V)).card

/-- Any permutation supported on `α.dormantVerts` belongs to `α.autGroup` under
`HasPermissibleIndicators`. -/
theorem perm_supported_dormant_mem_autGroup {α : AugShape} (hperm : α.HasPermissibleIndicators)
    (σ : Equiv.Perm (Fin α.v)) (hsupp : ∀ x, x ∉ α.dormantVerts → σ x = x) :
    σ ∈ α.autGroup := by
  have hmemD : ∀ x, σ x ∈ α.dormantVerts ↔ x ∈ α.dormantVerts := fun x ↦ by
    constructor
    · intro h
      by_contra hnot
      rw [hsupp x hnot] at h; exact hnot h
    · intro hx
      by_contra hnot
      have h1 := hsupp (σ x) hnot
      have h2 := σ.injective h1
      rw [← h2] at hx; exact hnot hx
  have hU : α.U.map σ.toEmbedding = α.U := by
    ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxD : x ∈ α.dormantVerts
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp ((hmemD x).mpr hxD)).1).1
      · rwa [hsupp x hxD]
    · intro hy
      by_cases hyD : y ∈ α.dormantVerts
      · refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
        have hD' : σ.symm y ∈ α.dormantVerts := (hmemD (σ.symm y)).mp (by simpa using hyD)
        exact (Finset.mem_inter.mp (Finset.mem_filter.mp hD').1).1
      · exact ⟨y, hy, hsupp y hyD⟩
  have hV : α.V.map σ.toEmbedding = α.V := by
    ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxD : x ∈ α.dormantVerts
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp ((hmemD x).mpr hxD)).1).2
      · rwa [hsupp x hxD]
    · intro hy
      by_cases hyD : y ∈ α.dormantVerts
      · refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
        have hD' : σ.symm y ∈ α.dormantVerts := (hmemD (σ.symm y)).mp (by simpa using hyD)
        exact (Finset.mem_inter.mp (Finset.mem_filter.mp hD').1).2
      · exact ⟨y, hy, hsupp y hyD⟩
  have hE : α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E := by
    conv_rhs => rw [← Multiset.map_id α.E]
    refine Multiset.map_congr rfl fun e he ↦ ?_
    rcases e with ⟨ed, hnd⟩
    induction ed using Sym2.ind with
    | _ x y =>
      have hx : x ∉ α.dormantVerts := fun h ↦
        (Finset.mem_filter.mp h).2 ⟨s(x, y), hnd⟩ he (Sym2.mem_mk_left x y)
      have hy : y ∉ α.dormantVerts := fun h ↦
        (Finset.mem_filter.mp h).2 ⟨s(x, y), hnd⟩ he (Sym2.mem_mk_right x y)
      have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hnd
      have hmk := mapNonDiagEdge_mk σ.toEmbedding hxy
      change mapNonDiagEdge σ.toEmbedding ⟨s(x, y), hnd⟩ = ⟨s(x, y), hnd⟩
      rw [hmk]
      apply Subtype.ext
      change s(σ x, σ y) = s(x, y)
      rw [hsupp x hx, hsupp y hy]
  exact ⟨hU, hV, hE, (hperm.1 σ hsupp).1, (hperm.1 σ hsupp).2⟩

/-- Lower bound `|Dormant(α)|! ≤ |Aut(α)|` for permissible augmented shapes. -/
theorem card_dormant_factorial_le_aut {α : AugShape} (hperm : α.HasPermissibleIndicators) :
    α.dormantVerts.card.factorial ≤ Fintype.card α.autGroup := by
  classical
  let emb : Equiv.Perm α.dormantVerts → α.autGroup := fun τ ↦
    ⟨Equiv.Perm.ofSubtype τ, perm_supported_dormant_mem_autGroup hperm (Equiv.Perm.ofSubtype τ)
      (fun x hx ↦ Equiv.Perm.ofSubtype_apply_of_not_mem τ hx)⟩
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have h1 : Equiv.Perm.ofSubtype τ₁ = Equiv.Perm.ofSubtype τ₂ := congrArg Subtype.val h
    exact Equiv.Perm.ofSubtype_injective h1
  have hcard := Fintype.card_le_of_injective emb hinj
  simpa [Fintype.card_perm, Fintype.card_coe] using hcard

/-- Helper: factorial ratio bound `a! ≤ D^{a - b} * b!` when `b ≤ a ≤ D`. -/
theorem factorial_le_pow_mul_factorial {a b D : ℕ} (hba : b ≤ a) (haD : a ≤ D) :
    a.factorial ≤ D ^ (a - b) * b.factorial := by
  induction a with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ a ih =>
    by_cases h : b = a + 1
    · subst h; simp
    · have hba' : b ≤ a := by omega
      have haD' : a ≤ D := by omega
      have hsub : a + 1 - b = (a - b) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc, Nat.factorial_succ]
      exact Nat.mul_le_mul haD (ih hba' haD')

/-- **Proposition (`prop:midshape-aut`, `psdness.tex:1528-1548`)**:
for a permissible augmented shape `α` with `|U_α|, |V_α| ≤ D_SoS` (`D_SoS ≥ 1`),
`√(|U_α|! |V_α|!) / |Aut(α)| ≤ D_SoS^{|V(α) \ (U_α ∩ V_α)| / 2 + |V(α) \ (U_α ∪ V_α)|}`. -/
theorem midshape_aut_bound {D_SoS : ℕ} (hD : 1 ≤ D_SoS) {α : AugShape}
    (hperm : α.HasPermissibleIndicators) (hU : α.U.card ≤ D_SoS) (hV : α.V.card ≤ D_SoS) :
    Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
        (Fintype.card α.autGroup : ℝ) ≤
      (D_SoS : ℝ) ^ (((α.nonABVerts.card : ℝ) / 2) +
        ((Finset.univ \ (α.U ∪ α.V)).card : ℝ)) := by
  have hDpos : (0 : ℝ) < D_SoS := by exact_mod_cast hD
  have hDge1 : (1 : ℝ) ≤ D_SoS := by exact_mod_cast hD
  have haut_pos : (0 : ℝ) < Fintype.card α.autGroup :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hUV_U : (α.U ∩ α.V).card ≤ α.U.card := Finset.card_le_card Finset.inter_subset_left
  have hUV_V : (α.U ∩ α.V).card ≤ α.V.card := Finset.card_le_card Finset.inter_subset_right
  have hD_UV : α.dormantVerts.card ≤ (α.U ∩ α.V).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h1 : α.U.card.factorial ≤
    D_SoS ^ (α.U.card - (α.U ∩ α.V).card) * (α.U ∩ α.V).card.factorial :=
    factorial_le_pow_mul_factorial hUV_U hU
  have h2 : α.V.card.factorial ≤
    D_SoS ^ (α.V.card - (α.U ∩ α.V).card) * (α.U ∩ α.V).card.factorial :=
    factorial_le_pow_mul_factorial hUV_V hV
  have h3 : (α.U ∩ α.V).card.factorial ≤
      D_SoS ^ ((α.U ∩ α.V).card - α.dormantVerts.card) * α.dormantVerts.card.factorial :=
    factorial_le_pow_mul_factorial hD_UV (hUV_U.trans hU)
  have h4 : α.dormantVerts.card.factorial ≤ Fintype.card α.autGroup :=
    card_dormant_factorial_le_aut hperm
  have hexp1 : (α.U.card - (α.U ∩ α.V).card) + (α.V.card - (α.U ∩ α.V).card) ≤
    α.nonABVerts.card := by
    have hu := Finset.card_union_add_card_inter α.U α.V
    have hsub : (α.U ∪ α.V).card ≤ α.v := by
      simpa using Finset.card_le_card (Finset.subset_univ (α.U ∪ α.V))
    have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
      simp [nonABVerts, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  have hexp2 : (α.U ∩ α.V).card - α.dormantVerts.card ≤ (Finset.univ \ (α.U ∪ α.V)).card := by
    have hsd : ((α.U ∩ α.V) \ α.dormantVerts).card = (α.U ∩ α.V).card - α.dormantVerts.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    rw [← hsd]; exact hperm.2
  -- Square both sides to avoid any square-root awkwardness
  have hsq_nat : α.U.card.factorial * α.V.card.factorial ≤
      D_SoS ^ (α.nonABVerts.card + 2 * (Finset.univ \ (α.U ∪ α.V)).card) *
        (Fintype.card α.autGroup) ^ 2 := by
    have hmul12 : α.U.card.factorial * α.V.card.factorial ≤
        D_SoS ^ ((α.U.card - (α.U ∩ α.V).card) + (α.V.card - (α.U ∩ α.V).card)) *
          ((α.U ∩ α.V).card.factorial) ^ 2 := by
      calc α.U.card.factorial * α.V.card.factorial
          ≤ (D_SoS ^ (α.U.card - (α.U ∩ α.V).card) * (α.U ∩ α.V).card.factorial) *
            (D_SoS ^ (α.V.card - (α.U ∩ α.V).card) * (α.U ∩ α.V).card.factorial) :=
            Nat.mul_le_mul h1 h2
        _ = (D_SoS ^ (α.U.card - (α.U ∩ α.V).card) * D_SoS ^ (α.V.card - (α.U ∩ α.V).card)) *
            ((α.U ∩ α.V).card.factorial) ^ 2 := by ring
        _ = _ := by rw [← pow_add]
    have hmul3 : ((α.U ∩ α.V).card.factorial) ^ 2 ≤
        D_SoS ^ (2 * ((α.U ∩ α.V).card - α.dormantVerts.card)) *
          (Fintype.card α.autGroup) ^ 2 := by
      calc ((α.U ∩ α.V).card.factorial) ^ 2
          ≤ (D_SoS ^ ((α.U ∩ α.V).card - α.dormantVerts.card) *
              α.dormantVerts.card.factorial) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = D_SoS ^ (2 * ((α.U ∩ α.V).card - α.dormantVerts.card)) *
              (α.dormantVerts.card.factorial) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm _ 2]
        _ ≤ D_SoS ^ (2 * ((α.U ∩ α.V).card - α.dormantVerts.card)) *
              (Fintype.card α.autGroup) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 2)
    calc α.U.card.factorial * α.V.card.factorial
        ≤ D_SoS ^ ((α.U.card - (α.U ∩ α.V).card) + (α.V.card - (α.U ∩ α.V).card)) *
            (D_SoS ^ (2 * ((α.U ∩ α.V).card - α.dormantVerts.card)) *
              (Fintype.card α.autGroup) ^ 2) :=
          hmul12.trans (Nat.mul_le_mul_left _ hmul3)
      _ = D_SoS ^ (((α.U.card - (α.U ∩ α.V).card) + (α.V.card - (α.U ∩ α.V).card)) +
              2 * ((α.U ∩ α.V).card - α.dormantVerts.card)) *
            (Fintype.card α.autGroup) ^ 2 := by rw [← mul_assoc, ← pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD (by omega))
  rw [div_le_iff₀ haut_pos]
  have hsq_R : ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) ≤
      ((D_SoS : ℝ) ^ (((α.nonABVerts.card : ℝ) / 2) + ((Finset.univ \ (α.U ∪ α.V)).card : ℝ)) *
        (Fintype.card α.autGroup : ℝ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((D_SoS : ℝ) ^ _), ← Real.rpow_mul hDpos.le]
    have hexp_eq : (((α.nonABVerts.card : ℝ) / 2) + ((Finset.univ \ (α.U ∪ α.V)).card : ℝ)) *
        (2 : ℕ) = ((α.nonABVerts.card + 2 * (Finset.univ \ (α.U ∪ α.V)).card : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp_eq, Real.rpow_natCast]
    exact_mod_cast hsq_nat
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq_R⟩

/-- **Proposition (`prop:edge-bound-in-composition`, `psdness.tex:1650-1666`)**:
for any proper `C'`-sparse augmented shape `α` whose edges incident to `U_α ∩ V_α` number at most
`|V(α) \ (U_α ∪ V_α)|`, `|E(α)| ≤ (2 * C' + 1) * (|V(α)| - (|U_α| + |V_α|)/2)`. -/
theorem edge_bound_single {C' : ℕ} {α : AugShape} (hprop : α.E.Nodup) (hsp : α.IsSparse C')
    (hinc : (α.edgeSupport \ α.nonABEdges).card ≤ (Finset.univ \ (α.U ∪ α.V)).card) :
    (α.E.card : ℝ) ≤
      ((2 * C' + 1 : ℕ) : ℝ) * ((α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
  have hEcard : α.E.card = α.edgeSupport.card := (Multiset.toFinset_card_of_nodup hprop).symm
  have hpart : α.edgeSupport.card = (α.edgeSupport \ α.nonABEdges).card + α.nonABEdges.card := by
    have hsub : α.nonABEdges ⊆ α.edgeSupport := Finset.inter_subset_left
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hnab_le : (α.nonABVerts.card : ℝ) ≤
      2 * ((α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
    have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
      simp [nonABVerts, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hu := Finset.card_union_add_card_inter α.U α.V
    have hsub : (α.U ∪ α.V).card ≤ α.v := by
      simpa using Finset.card_le_card (Finset.subset_univ (α.U ∪ α.V))
    have hnat : α.nonABVerts.card ≤ 2 * α.v - (α.U.card + α.V.card) := by omega
    have hle2 : α.U.card + α.V.card ≤ 2 * α.v := by
      have h1 : α.U.card ≤ α.v := by simpa using Finset.card_le_card (Finset.subset_univ α.U)
      have h2 : α.V.card ≤ α.v := by simpa using Finset.card_le_card (Finset.subset_univ α.V)
      omega
    have hR : (α.nonABVerts.card : ℝ) ≤ ((2 * α.v - (α.U.card + α.V.card) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hle2] at hR
    push_cast at hR ⊢
    linarith
  have hint_le : ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) ≤
      (α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2 := by
    have hint : (Finset.univ \ (α.U ∪ α.V)).card = α.v - (α.U ∪ α.V).card := by
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hu := Finset.card_union_add_card_inter α.U α.V
    have hsub : (α.U ∪ α.V).card ≤ α.v := by
      simpa using Finset.card_le_card (Finset.subset_univ (α.U ∪ α.V))
    have hU_u : α.U.card ≤ (α.U ∪ α.V).card := Finset.card_le_card Finset.subset_union_left
    have hV_u : α.V.card ≤ (α.U ∪ α.V).card := Finset.card_le_card Finset.subset_union_right
    have hle2 : α.U.card + α.V.card ≤ 2 * α.v := by omega
    have hnat : 2 * (Finset.univ \ (α.U ∪ α.V)).card ≤ 2 * α.v - (α.U.card + α.V.card) := by omega
    have hR : ((2 * (Finset.univ \ (α.U ∪ α.V)).card : ℕ) : ℝ) ≤
        ((2 * α.v - (α.U.card + α.V.card) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hle2] at hR
    push_cast at hR ⊢
    linarith
  have h1 : (α.E.card : ℝ) ≤
      ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) + (C' : ℝ) * (α.nonABVerts.card : ℝ) := by
    have hnat : α.E.card ≤ (Finset.univ \ (α.U ∪ α.V)).card + C' * α.nonABVerts.card := by
      have := hsp; unfold IsSparse at this; omega
    exact_mod_cast hnat
  have hCnn : (0 : ℝ) ≤ C' := Nat.cast_nonneg C'
  push_cast at hnab_le hint_le ⊢
  nlinarith

end AugShape

/-! ### Composable factorial bound, `AugIntersectionPattern`,
  `lem:count-nonequivalent-intersection-patterns`, `lem:bound-np` -/

/-- **Proposition (`psdness.tex:1043-1063`)**:
for any composable tuple of shapes `α : Fin (m + 1) → Shape` with boundary sizes `≤ D_SoS`,
`∏_{i=0}^{m-1} |V_{α_i}|! ≤
  D_SoS^{∑_{i=0}^{m} (|U_i \ V_i| + |V_i \ U_i|)/2} * ∏_{i=0}^{m} |U_i ∩ V_i|!`. -/
theorem composable_factorial_bound {m D_SoS : ℕ} (hD : 1 ≤ D_SoS) (α : Fin (m + 1) → Shape)
    (hcomp : ∀ i : Fin m, (α i.castSucc).V.card = (α i.succ).U.card)
    (hU : ∀ i : Fin (m + 1), (α i).U.card ≤ D_SoS)
    (hV : ∀ i : Fin (m + 1), (α i).V.card ≤ D_SoS) :
    ((∏ i : Fin m, (α i.castSucc).V.card.factorial : ℕ) : ℝ) ≤
      (D_SoS : ℝ) ^ (∑ i : Fin (m + 1),
        ((((α i).U \ (α i).V).card + ((α i).V \ (α i).U).card : ℕ) : ℝ) / 2) *
      ((∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < D_SoS := by exact_mod_cast hD
  have hleft : ∏ i : Fin m, (α i.castSucc).V.card.factorial ≤
      D_SoS ^ (∑ i : Fin (m + 1), ((α i).V \ (α i).U).card) *
        ∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial := by
    have hstep : ∀ i : Fin m, (α i.castSucc).V.card.factorial ≤
        D_SoS ^ ((α i.castSucc).V \ (α i.castSucc).U).card *
          ((α i.castSucc).U ∩ (α i.castSucc).V).card.factorial := fun i ↦ by
      have hsd : ((α i.castSucc).V \ (α i.castSucc).U).card =
          (α i.castSucc).V.card - ((α i.castSucc).U ∩ (α i.castSucc).V).card := by
        rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_right (s₁ := (α i.castSucc).U))]
        congr 1; ext x; simp [Finset.mem_sdiff]
      rw [hsd]
      exact AugShape.factorial_le_pow_mul_factorial
        (Finset.card_le_card Finset.inter_subset_right) (hV i.castSucc)
    calc ∏ i : Fin m, (α i.castSucc).V.card.factorial
        ≤ ∏ i : Fin m, (D_SoS ^ ((α i.castSucc).V \ (α i.castSucc).U).card *
            ((α i.castSucc).U ∩ (α i.castSucc).V).card.factorial) :=
          Finset.prod_le_prod (fun i _ ↦ hstep i)
      _ = D_SoS ^ (∑ i : Fin m, ((α i.castSucc).V \ (α i.castSucc).U).card) *
            ∏ i : Fin m, ((α i.castSucc).U ∩ (α i.castSucc).V).card.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ D_SoS ^ (∑ i : Fin (m + 1), ((α i).V \ (α i).U).card) *
            ∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial := by
          rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hD (Nat.le_add_right _ _))
            (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have hright : ∏ i : Fin m, (α i.castSucc).V.card.factorial ≤
      D_SoS ^ (∑ i : Fin (m + 1), ((α i).U \ (α i).V).card) *
        ∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial := by
    have hstep : ∀ i : Fin m, (α i.castSucc).V.card.factorial ≤
        D_SoS ^ ((α i.succ).U \ (α i.succ).V).card *
          ((α i.succ).U ∩ (α i.succ).V).card.factorial := fun i ↦ by
      rw [hcomp i]
      have hsd : ((α i.succ).U \ (α i.succ).V).card =
          (α i.succ).U.card - ((α i.succ).U ∩ (α i.succ).V).card := by
        rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_left (s₂ := (α i.succ).V))]
        congr 1; ext x; simp [Finset.mem_sdiff]
      rw [hsd]
      exact AugShape.factorial_le_pow_mul_factorial
        (Finset.card_le_card Finset.inter_subset_left) (hU i.succ)
    calc ∏ i : Fin m, (α i.castSucc).V.card.factorial
        ≤ ∏ i : Fin m, (D_SoS ^ ((α i.succ).U \ (α i.succ).V).card *
            ((α i.succ).U ∩ (α i.succ).V).card.factorial) :=
          Finset.prod_le_prod (fun i _ ↦ hstep i)
      _ = D_SoS ^ (∑ i : Fin m, ((α i.succ).U \ (α i.succ).V).card) *
            ∏ i : Fin m, ((α i.succ).U ∩ (α i.succ).V).card.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ D_SoS ^ (∑ i : Fin (m + 1), ((α i).U \ (α i).V).card) *
            ∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial := by
          rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hD (Nat.le_add_left _ _))
            (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  have hsq : ((∏ i : Fin m, (α i.castSucc).V.card.factorial : ℕ) : ℝ) ^ 2 ≤
      ((D_SoS : ℝ) ^ (∑ i : Fin (m + 1),
        ((((α i).U \ (α i).V).card + ((α i).V \ (α i).U).card : ℕ) : ℝ) / 2) *
      ((∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((D_SoS : ℝ) ^ _), ← Real.rpow_mul hDpos.le]
    have hexp : (∑ i : Fin (m + 1),
        ((((α i).U \ (α i).V).card + ((α i).V \ (α i).U).card : ℕ) : ℝ) / 2) * (2 : ℕ) =
        (((∑ i : Fin (m + 1), ((α i).U \ (α i).V).card) +
          (∑ i : Fin (m + 1), ((α i).V \ (α i).U).card) : ℕ) : ℝ) := by
      rw [Finset.sum_mul]
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, Real.rpow_natCast]
    have hnat_sq : (∏ i : Fin m, (α i.castSucc).V.card.factorial) ^ 2 ≤
        D_SoS ^ ((∑ i : Fin (m + 1), ((α i).U \ (α i).V).card) +
          (∑ i : Fin (m + 1), ((α i).V \ (α i).U).card)) *
        (∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial) ^ 2 := by
      calc (∏ i : Fin m, (α i.castSucc).V.card.factorial) ^ 2
          = (∏ i : Fin m, (α i.castSucc).V.card.factorial) *
            (∏ i : Fin m, (α i.castSucc).V.card.factorial) := sq _
        _ ≤ (D_SoS ^ (∑ i : Fin (m + 1), ((α i).U \ (α i).V).card) *
              ∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial) *
            (D_SoS ^ (∑ i : Fin (m + 1), ((α i).V \ (α i).U).card) *
              ∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial) :=
            Nat.mul_le_mul hright hleft
        _ = (D_SoS ^ (∑ i : Fin (m + 1), ((α i).U \ (α i).V).card) *
              D_SoS ^ (∑ i : Fin (m + 1), ((α i).V \ (α i).U).card)) *
            (∏ i : Fin (m + 1), ((α i).U ∩ (α i).V).card.factorial) ^ 2 := by ring
        _ = _ := by rw [← pow_add]
    exact_mod_cast hnat_sq
  exact le_of_sq_le_sq hsq (by positivity)

end Papers.arxiv_2111_09250
