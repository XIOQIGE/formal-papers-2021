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

public import Papers.arxiv_2111_09250.DecompMultiplicity

import Papers.arxiv_2111_09250.BFSOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permissible Shape Isomorphism and Basic Counting (`lem:shapecountboundone`, `psdness.tex` §6.6)

Formalization of:

- `AugShape.Iso` and `AugShape.IsIso` (isomorphism of augmented shapes).
- `AugShape.nonABGraph`, `AugShape.connFromOuter`, `AugShape.disconnVerts`,
  `AugShape.disconnComps`, and `AugShape.IsPermissibleShape` (canonical permissibility
  characterizing both left and middle augmented shapes and determining `F_miss` and `Q_quasi`
  uniquely from `(v, U, V, E)`).
- `AugShape.IsPermissibleShape.hasPermissibleIndicators` and
  `AugShape.IsPermissibleShape.isoOfCoreEquiv`.
- `shape_count_bound_one` (`lem:shapecountboundone`, `psdness.tex:1167-1186`):
  at most `2 * D_SoS^{k + 1} * 2^v * v^{2e}` pairwise non-isomorphic permissible shapes with
  parameters `(v, e, k)`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Helper transport lemmas for `edgesInside`, `crossEdges`, and `List.Nodup` -/

private lemma map_edgesInside_equiv {m n : ℕ} (g : Fin m ≃ Fin n) (S : Finset (Fin m)) :
    (edgesInside S).map (mapNonDiagEdgeEmb g.toEmbedding) = edgesInside (S.map g.toEmbedding) := by
  have hg_inv : g.symm.toEmbedding.trans g.toEmbedding = Function.Embedding.refl _ := by ext x; simp
  ext ed
  simp only [Finset.mem_map, mem_edgesInside]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩ y hy
    obtain ⟨x, hx, rfl⟩ := (mem_mapNonDiagEdge_iff g.toEmbedding e₀ y).mp hy
    exact ⟨x, he₀ x hx, rfl⟩
  · intro hed
    let e₀ := mapNonDiagEdge g.symm.toEmbedding ed
    have he₀_map : mapNonDiagEdge g.toEmbedding e₀ = ed := by
      simp only [e₀, ← mapNonDiagEdge_trans, hg_inv, mapNonDiagEdge_refl]
    refine ⟨e₀, fun x hx ↦ ?_, he₀_map⟩
    obtain ⟨y, hy, rfl⟩ := (mem_mapNonDiagEdge_iff g.symm.toEmbedding ed x).mp hx
    obtain ⟨x', hx', hEq⟩ := hed y hy
    have : g.symm y = x' := by rw [← hEq]; simp
    exact this.symm ▸ hx'

private lemma map_crossEdges_equiv {m n : ℕ} (g : Fin m ≃ Fin n) (S T : Finset (Fin m)) :
    (crossEdges S T).map (mapNonDiagEdgeEmb g.toEmbedding) =
      crossEdges (S.map g.toEmbedding) (T.map g.toEmbedding) := by
  have hg_inv : g.symm.toEmbedding.trans g.toEmbedding = Function.Embedding.refl _ := by ext x; simp
  ext ed
  simp only [Finset.mem_map, mem_crossEdges]
  constructor
  · rintro ⟨e₀, ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, rfl⟩
    exact ⟨⟨g a, ⟨a, ha, rfl⟩, (mem_mapNonDiagEdge_iff g.toEmbedding e₀ (g a)).mpr ⟨a, hae, rfl⟩⟩,
      ⟨g b, ⟨b, hb, rfl⟩, (mem_mapNonDiagEdge_iff g.toEmbedding e₀ (g b)).mpr ⟨b, hbe, rfl⟩⟩⟩
  · rintro ⟨⟨a', ⟨a, ha, rfl⟩, hae⟩, ⟨b', ⟨b, hb, rfl⟩, hbe⟩⟩
    let e₀ := mapNonDiagEdge g.symm.toEmbedding ed
    have he₀_map : mapNonDiagEdge g.toEmbedding e₀ = ed := by
      simp only [e₀, ← mapNonDiagEdge_trans, hg_inv, mapNonDiagEdge_refl]
    refine ⟨e₀, ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩, he₀_map⟩
    · exact (mem_mapNonDiagEdge_iff g.symm.toEmbedding ed a).mpr ⟨g a, hae, by simp⟩
    · exact (mem_mapNonDiagEdge_iff g.symm.toEmbedding ed b).mpr ⟨g b, hbe, by simp⟩

private lemma list_nodup_of_length_le_card_toFinset {β : Type*} [DecidableEq β]
    (l : List β) (hle : l.length ≤ l.toFinset.card) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hcard : t.toFinset.card ≤ t.length := List.toFinset_card_le t
    by_cases ha : a ∈ t
    · have heq : (a :: t).toFinset = t.toFinset := by
        ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ ha) id, Or.inr⟩
      rw [heq, List.length_cons] at hle
      omega
    · have hnot : a ∉ t.toFinset := by simpa using ha
      have hc : (a :: t).toFinset.card = t.toFinset.card + 1 := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem hnot]
      rw [hc, List.length_cons] at hle
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

/-! ### Augmented-shape isomorphism and canonical permissibility -/

namespace AugShape

/-- Isomorphism of augmented shapes: a vertex bijection preserving `U`, `V`, `E`, `F_miss`, and
`Q_quasi`. -/
structure Iso (α β : AugShape) where
  /-- Vertex bijection `Fin α.v ≃ Fin β.v`. -/
  toEquiv : Fin α.v ≃ Fin β.v
  /-- Preserves left boundary `U`. -/
  map_U : α.U.map toEquiv.toEmbedding = β.U
  /-- Preserves right boundary `V`. -/
  map_V : α.V.map toEquiv.toEmbedding = β.V
  /-- Preserves Fourier edge multiset `E`. -/
  map_E : α.E.map (mapNonDiagEdge toEquiv.toEmbedding) = β.E
  /-- Preserves missing-edge indicators `F_miss`. -/
  map_F : α.F_miss.map (mapNonDiagEdgeEmb toEquiv.toEmbedding) = β.F_miss
  /-- Preserves quasi-missing-edge indicator families `Q_quasi`. -/
  map_Q : α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb toEquiv.toEmbedding)) = β.Q_quasi

/-- Predicate asserting that two augmented shapes are isomorphic. -/
@[expose]
def IsIso (α β : AugShape) : Prop := Nonempty (Iso α β)

/-- Reflexivity of `Iso`. -/
def Iso.refl (α : AugShape) : Iso α α where
  toEquiv := Equiv.refl _
  map_U := by simp [Equiv.refl_toEmbedding]
  map_V := by simp [Equiv.refl_toEmbedding]
  map_E := by
    have h : mapNonDiagEdge (Equiv.refl (Fin α.v)).toEmbedding = id := by
      funext e; exact mapNonDiagEdge_refl e
    rw [h, Multiset.map_id]
  map_F := by simp [Equiv.refl_toEmbedding, mapNonDiagEdgeEmb_refl]
  map_Q := by simp [Equiv.refl_toEmbedding, mapNonDiagEdgeEmb_refl]

/-- Symmetry of `Iso`. -/
def Iso.symm {α β : AugShape} (e : Iso α β) : Iso β α where
  toEquiv := e.toEquiv.symm
  map_U := by
    have hcomp : e.toEquiv.toEmbedding.trans e.toEquiv.symm.toEmbedding =
        Function.Embedding.refl _ := by ext x; simp
    rw [← e.map_U, Finset.map_map, hcomp, Finset.map_refl]
  map_V := by
    have hcomp : e.toEquiv.toEmbedding.trans e.toEquiv.symm.toEmbedding =
        Function.Embedding.refl _ := by ext x; simp
    rw [← e.map_V, Finset.map_map, hcomp, Finset.map_refl]
  map_E := by
    have hcomp : e.toEquiv.toEmbedding.trans e.toEquiv.symm.toEmbedding =
        Function.Embedding.refl _ := by ext x; simp
    have hfn : mapNonDiagEdge e.toEquiv.symm.toEmbedding ∘ mapNonDiagEdge e.toEquiv.toEmbedding =
        id := by
      funext ed; simp only [Function.comp_apply, id_eq, ← mapNonDiagEdge_trans, hcomp,
        mapNonDiagEdge_refl]
    rw [← e.map_E, Multiset.map_map, hfn, Multiset.map_id]
  map_F := by
    have hcomp : (mapNonDiagEdgeEmb e.toEquiv.toEmbedding).trans
        (mapNonDiagEdgeEmb e.toEquiv.symm.toEmbedding) = Function.Embedding.refl _ := by
      rw [mapNonDiagEdgeEmb_trans]
      have : e.toEquiv.toEmbedding.trans e.toEquiv.symm.toEmbedding =
          Function.Embedding.refl _ := by ext x; simp
      rw [this, mapNonDiagEdgeEmb_refl]
    rw [← e.map_F, Finset.map_map, hcomp, Finset.map_refl]
  map_Q := by
    have hcomp : (mapNonDiagEdgeEmb e.toEquiv.toEmbedding).trans
        (mapNonDiagEdgeEmb e.toEquiv.symm.toEmbedding) = Function.Embedding.refl _ := by
      rw [mapNonDiagEdgeEmb_trans]
      have : e.toEquiv.toEmbedding.trans e.toEquiv.symm.toEmbedding =
          Function.Embedding.refl _ := by ext x; simp
      rw [this, mapNonDiagEdgeEmb_refl]
    have hfn : (fun S : Finset (NonDiagEdge β.v) ↦
          S.map (mapNonDiagEdgeEmb e.toEquiv.symm.toEmbedding)) ∘
        (fun S : Finset (NonDiagEdge α.v) ↦
          S.map (mapNonDiagEdgeEmb e.toEquiv.toEmbedding)) = id := by
      funext S; simp only [Function.comp_apply, id_eq, Finset.map_map, hcomp, Finset.map_refl]
    rw [← e.map_Q, Multiset.map_map, hfn, Multiset.map_id]

/-- Transitivity of `Iso`. -/
def Iso.trans {α β γ : AugShape} (e₁ : Iso α β) (e₂ : Iso β γ) : Iso α γ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_U := by
    have hc : (e₁.toEquiv.trans e₂.toEquiv).toEmbedding =
        e₁.toEquiv.toEmbedding.trans e₂.toEquiv.toEmbedding := by ext x; rfl
    rw [hc, ← Finset.map_map, e₁.map_U, e₂.map_U]
  map_V := by
    have hc : (e₁.toEquiv.trans e₂.toEquiv).toEmbedding =
        e₁.toEquiv.toEmbedding.trans e₂.toEquiv.toEmbedding := by ext x; rfl
    rw [hc, ← Finset.map_map, e₁.map_V, e₂.map_V]
  map_E := by
    have hc : (e₁.toEquiv.trans e₂.toEquiv).toEmbedding =
        e₁.toEquiv.toEmbedding.trans e₂.toEquiv.toEmbedding := by ext x; rfl
    have hfn : mapNonDiagEdge (e₁.toEquiv.trans e₂.toEquiv).toEmbedding =
        mapNonDiagEdge e₂.toEquiv.toEmbedding ∘ mapNonDiagEdge e₁.toEquiv.toEmbedding := by
      funext ed; rw [hc]; exact mapNonDiagEdge_trans _ _ ed
    rw [hfn, ← Multiset.map_map, e₁.map_E, e₂.map_E]
  map_F := by
    have hc : mapNonDiagEdgeEmb (e₁.toEquiv.trans e₂.toEquiv).toEmbedding =
        (mapNonDiagEdgeEmb e₁.toEquiv.toEmbedding).trans
          (mapNonDiagEdgeEmb e₂.toEquiv.toEmbedding) := by
      rw [mapNonDiagEdgeEmb_trans]; rfl
    rw [hc, ← Finset.map_map, e₁.map_F, e₂.map_F]
  map_Q := by
    have hc : mapNonDiagEdgeEmb (e₁.toEquiv.trans e₂.toEquiv).toEmbedding =
        (mapNonDiagEdgeEmb e₁.toEquiv.toEmbedding).trans
          (mapNonDiagEdgeEmb e₂.toEquiv.toEmbedding) := by
      rw [mapNonDiagEdgeEmb_trans]; rfl
    have hfn : (fun S : Finset (NonDiagEdge α.v) ↦
          S.map (mapNonDiagEdgeEmb (e₁.toEquiv.trans e₂.toEquiv).toEmbedding)) =
        (fun S : Finset (NonDiagEdge β.v) ↦
          S.map (mapNonDiagEdgeEmb e₂.toEquiv.toEmbedding)) ∘
        (fun S : Finset (NonDiagEdge α.v) ↦
          S.map (mapNonDiagEdgeEmb e₁.toEquiv.toEmbedding)) := by
      funext S; simp only [Function.comp_apply, hc, Finset.map_map]
    rw [hfn, ← Multiset.map_map, e₁.map_Q, e₂.map_Q]

/-- Simple graph on `Fin α.v` formed by `α.nonABEdges` (Fourier edges not incident to
`α.U ∩ α.V`). -/
@[expose, simps]
def nonABGraph (α : AugShape) : SimpleGraph (Fin α.v) where
  Adj u v := ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ α.nonABEdges
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by convert he using 1; apply Subtype.ext; exact Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Vertices in `α.nonABVerts` reachable in `α.nonABGraph` from `(α.U ∪ α.V) \ (α.U ∩ α.V)`. -/
@[expose]
noncomputable def connFromOuter (α : AugShape) : Finset (Fin α.v) := by
  classical
  exact α.nonABVerts.filter fun x ↦
    ∃ u ∈ (α.U ∪ α.V) \ (α.U ∩ α.V), α.nonABGraph.Reachable u x

/-- Filter formula for `AugShape.connFromOuter`. -/
theorem connFromOuter_eq (α : AugShape) :
    α.connFromOuter = @Finset.filter _ (fun x ↦
      ∃ u ∈ (α.U ∪ α.V) \ (α.U ∩ α.V), α.nonABGraph.Reachable u x)
      (Classical.decPred _) α.nonABVerts := by
  classical unfold connFromOuter; ext; simp

/-- Vertices in `α.nonABVerts` not reachable in `α.nonABGraph` from
`(α.U ∪ α.V) \ (α.U ∩ α.V)`. -/
@[expose]
noncomputable def disconnVerts (α : AugShape) : Finset (Fin α.v) :=
  α.nonABVerts \ α.connFromOuter

/-- Set-difference formula for `AugShape.disconnVerts`. -/
theorem disconnVerts_eq (α : AugShape) : α.disconnVerts = α.nonABVerts \ α.connFromOuter := rfl

/-- Connected components of `α.nonABGraph` contained in `α.disconnVerts`. -/
@[expose]
noncomputable def disconnComps (α : AugShape) : Finset (Finset (Fin α.v)) := by
  classical
  exact α.disconnVerts.image fun x ↦ α.nonABVerts.filter fun y ↦ α.nonABGraph.Reachable x y

/-- Image formula for `AugShape.disconnComps`. -/
theorem disconnComps_eq (α : AugShape) :
    α.disconnComps = @Finset.image _ _ (Classical.decEq _) (fun x ↦
      @Finset.filter _ (fun y ↦ α.nonABGraph.Reachable x y)
        (Classical.decPred _) α.nonABVerts) α.disconnVerts := by
  classical unfold disconnComps; ext; simp only [Finset.mem_image]

/-- Every component `K ∈ α.disconnComps` is nonempty and contained in
`Finset.univ \ (α.U ∪ α.V)`. -/
theorem disconnComps_props (α : AugShape) :
    (∀ K ∈ α.disconnComps, K.Nonempty ∧ K ⊆ α.disconnVerts ∧
      K ⊆ Finset.univ \ (α.U ∪ α.V)) ∧
    (∀ K₁ ∈ α.disconnComps, ∀ K₂ ∈ α.disconnComps, K₁ ≠ K₂ → Disjoint K₁ K₂) ∧
    (∀ x ∈ α.disconnVerts, ∃ K ∈ α.disconnComps, x ∈ K) := by
  classical
  have hsub_int : α.disconnVerts ⊆ Finset.univ \ (α.U ∪ α.V) := fun x hx ↦ by
    obtain ⟨hxnab, hxnc⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxUV ↦ hxnc ?_⟩
    refine Finset.mem_filter.mpr ⟨hxnab, x, Finset.mem_sdiff.mpr
      ⟨hxUV, (Finset.mem_sdiff.mp hxnab).2⟩, SimpleGraph.Reachable.refl x⟩
  refine ⟨fun K hK ↦ ?_, fun K₁ h₁ K₂ h₂ hne ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hK
    have hxnab : x ∈ α.nonABVerts := (Finset.mem_sdiff.mp hx).1
    have hKsub : (α.nonABVerts.filter fun y ↦ α.nonABGraph.Reachable x y) ⊆ α.disconnVerts := by
      intro y hy
      obtain ⟨hynab, hxy⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_sdiff.mpr ⟨hynab, fun hyc ↦ (Finset.mem_sdiff.mp hx).2 ?_⟩
      obtain ⟨_, u, hu, huy⟩ := Finset.mem_filter.mp hyc
      exact Finset.mem_filter.mpr ⟨hxnab, u, hu, huy.trans hxy.symm⟩
    exact ⟨⟨x, Finset.mem_filter.mpr ⟨hxnab, SimpleGraph.Reachable.refl x⟩⟩, hKsub,
      hKsub.trans hsub_int⟩
  · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h12 : α.nonABGraph.Reachable x₁ x₂ :=
      (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
    apply hne; ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, hr⟩ ↦ ⟨hz, h12.symm.trans hr⟩, fun ⟨hz, hr⟩ ↦ ⟨hz, h12.trans hr⟩⟩
  · exact ⟨_, Finset.mem_image_of_mem _ hx,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, SimpleGraph.Reachable.refl x⟩⟩

/-- Canonical permissibility predicate on an augmented shape `α` (`psdness.tex:1167-1203`):
proper, boundary degrees `≤ D_SoS`, every edge incident to `U_α ∩ V_α` attaches a disconnected
component `K ∈ α.disconnComps` with exact attachment multiplicity `1`, and `F_miss`/`Q_quasi` are
the canonical permissible indicators uniquely determined by `(v, U, V, E)`. -/
@[expose]
def IsPermissibleShape (D_SoS : ℕ) (α : AugShape) : Prop :=
  α.E.Nodup ∧
  α.U.card ≤ D_SoS ∧
  α.V.card ≤ D_SoS ∧
  (∀ e ∈ α.edgeSupport \ α.nonABEdges, ∃ K ∈ α.disconnComps, e ∈ crossEdges (α.U ∩ α.V) K) ∧
  (∀ K ∈ α.disconnComps, (α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K).card = 1) ∧
  α.F_miss = (edgesInside α.U ∪ edgesInside α.V) ∪ crossEdges (α.U ∩ α.V) α.connFromOuter ∧
  α.Q_quasi = α.disconnComps.val.map fun K ↦ crossEdges (α.U ∩ α.V) K \ α.edgeSupport

/-- Two `IsPermissibleShape` shapes whose `(U, V, E)` cores are related by a vertex bijection `g`
are isomorphic as full augmented shapes (`F_miss` and `Q_quasi` are canonically preserved). -/
noncomputable def IsPermissibleShape.isoOfCoreEquiv {D_SoS : ℕ} {α₁ α₂ : AugShape}
    (hα₁ : α₁.IsPermissibleShape D_SoS) (hα₂ : α₂.IsPermissibleShape D_SoS)
    (g : Fin α₁.v ≃ Fin α₂.v)
    (hU : α₁.U.map g.toEmbedding = α₂.U)
    (hV : α₁.V.map g.toEmbedding = α₂.V)
    (hE : α₁.E.map (mapNonDiagEdge g.toEmbedding) = α₂.E) :
    α₁.Iso α₂ := by
  classical
  have hUV : (α₁.U ∩ α₁.V).map g.toEmbedding = α₂.U ∩ α₂.V := by
    ext y; simp only [Finset.mem_map, Finset.mem_inter, Equiv.coe_toEmbedding]
    rw [← hU, ← hV]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    · rintro ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩
      exact ⟨x1, ⟨hx1, g.injective (h1.trans h2.symm) ▸ hx2⟩, h1⟩
  have hnab : α₁.nonABVerts.map g.toEmbedding = α₂.nonABVerts := by
    ext y; simp only [nonABVerts, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    rw [← hUV]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩; exact hx (g.injective hEq ▸ hx')
    · intro hy; exact ⟨g.symm y, fun h ↦ hy ⟨_, h, g.apply_symm_apply y⟩, g.apply_symm_apply y⟩
  have hsupp : α₁.edgeSupport.map (mapNonDiagEdgeEmb g.toEmbedding) = α₂.edgeSupport := by
    ext ed; simp only [AugShape.edgeSupport_eq, Finset.mem_map, Multiset.mem_toFinset, ← hE,
      Multiset.mem_map]
    rfl
  have hnabE : α₁.nonABEdges.map (mapNonDiagEdgeEmb g.toEmbedding) = α₂.nonABEdges := by
    unfold nonABEdges
    rw [← hsupp, ← hnab, ← map_edgesInside_equiv g]
    ext ed; simp only [Finset.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨e₀, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨e₀, h1, rfl⟩, ⟨e₀, h2, rfl⟩⟩
    · rintro ⟨⟨e₁, h1, hEq1⟩, ⟨e₂, h2, hEq2⟩⟩
      exact ⟨e₁, ⟨h1, (mapNonDiagEdgeEmb g.toEmbedding).injective (hEq1.trans hEq2.symm) ▸ h2⟩,
        hEq1⟩
  have hadj : ∀ x y : Fin α₁.v, α₂.nonABGraph.Adj (g x) (g y) ↔ α₁.nonABGraph.Adj x y := by
    intro x y; simp only [nonABGraph, ← hnabE, Finset.mem_map]
    constructor
    · rintro ⟨hne, e₀, he₀, hEq⟩
      refine ⟨fun h ↦ hne (congrArg g h), ?_⟩
      have h1 : mapNonDiagEdge g.toEmbedding ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr
          (fun h ↦ hne (congrArg g h))⟩ = ⟨s(g x, g y), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
        mapNonDiagEdge_mk g.toEmbedding (fun h ↦ hne (congrArg g h))
      exact (mapNonDiagEdge_injective g.toEmbedding (hEq.trans h1.symm)) ▸ he₀
    · rintro ⟨hne, he⟩
      exact ⟨fun h ↦ hne (g.injective h), ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩, he,
        mapNonDiagEdge_mk g.toEmbedding hne⟩
  have hreach : ∀ x y : Fin α₁.v,
      α₂.nonABGraph.Reachable (g x) (g y) ↔ α₁.nonABGraph.Reachable x y := fun x y ↦ by
    let isoG : α₁.nonABGraph ≃g α₂.nonABGraph :=
      { toEquiv := g, map_rel_iff' := fun {a b} ↦ hadj a b }
    exact ⟨fun hr ↦ by have := hr.map isoG.symm.toHom; simpa [isoG] using this,
      fun hr ↦ hr.map isoG.toHom⟩
  have houter : ((α₁.U ∪ α₁.V) \ (α₁.U ∩ α₁.V)).map g.toEmbedding =
      (α₂.U ∪ α₂.V) \ (α₂.U ∩ α₂.V) := by
    rw [← hUV, ← hU, ← hV]
    ext y; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_union, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hx1 | hx2, hx3⟩, rfl⟩
      · exact ⟨Or.inl ⟨x, hx1, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hx3 (g.injective hEq ▸ hx')⟩
      · exact ⟨Or.inr ⟨x, hx2, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hx3 (g.injective hEq ▸ hx')⟩
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hnot⟩
      · exact ⟨x, ⟨Or.inl hx, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩
      · exact ⟨x, ⟨Or.inr hx, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩
  have hconn : α₁.connFromOuter.map g.toEmbedding = α₂.connFromOuter := by
    ext y; simp only [connFromOuter, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
    rw [← hnab, ← houter]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hx, u, hu, hr⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, g u, ⟨u, hu, rfl⟩, (hreach u x).mpr hr⟩
    · rintro ⟨⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, hr⟩
      exact ⟨x, ⟨hx, u, hu, (hreach u x).mp hr⟩, rfl⟩
  have hdisconnV : α₁.disconnVerts.map g.toEmbedding = α₂.disconnVerts := by
    unfold disconnVerts; rw [← hnab, ← hconn]
    ext y; simp only [Finset.mem_map, Finset.mem_sdiff, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hx, hnc⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hnc (g.injective hEq ▸ hx')⟩
    · rintro ⟨⟨x, hx, rfl⟩, hnc⟩; exact ⟨x, ⟨hx, fun hc ↦ hnc ⟨x, hc, rfl⟩⟩, rfl⟩
  have hdisconnC : α₁.disconnComps.image (fun K ↦ K.map g.toEmbedding) = α₂.disconnComps := by
    ext K'; simp only [disconnComps, ← hdisconnV, ← hnab, Finset.mem_image, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
      ext y; simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hr⟩; exact ⟨z, ⟨hz, (hreach x z).mp hr⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hr⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, (hreach x z).mpr hr⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      ext y; simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨z, ⟨hz, hr⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, (hreach x z).mpr hr⟩
      · rintro ⟨⟨z, hz, rfl⟩, hr⟩; exact ⟨z, ⟨hz, (hreach x z).mp hr⟩, rfl⟩
  refine ⟨g, hU, hV, hE, ?_, ?_⟩
  · rw [hα₁.2.2.2.2.2.1, hα₂.2.2.2.2.2.1, Finset.map_union, Finset.map_union,
      map_edgesInside_equiv g α₁.U, map_edgesInside_equiv g α₁.V,
      map_crossEdges_equiv g (α₁.U ∩ α₁.V) α₁.connFromOuter, hU, hV, hUV, hconn]
  · rw [hα₁.2.2.2.2.2.2, hα₂.2.2.2.2.2.2, ← hdisconnC]
    have hmap_val : (α₁.disconnComps.image fun K ↦ K.map g.toEmbedding).val =
        α₁.disconnComps.val.map fun K ↦ K.map g.toEmbedding := by
      rw [Finset.image_val_of_injOn]
      intro K₁ _ K₂ _ hEq; exact Finset.map_injective g.toEmbedding hEq
    rw [hmap_val, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun K _ ↦ ?_
    change (crossEdges (α₁.U ∩ α₁.V) K \ α₁.edgeSupport).map (mapNonDiagEdgeEmb g.toEmbedding) =
      crossEdges (α₂.U ∩ α₂.V) (K.map g.toEmbedding) \ α₂.edgeSupport
    rw [← hUV, ← hsupp, ← map_crossEdges_equiv g]
    ext ed; simp only [Finset.mem_map, Finset.mem_sdiff]
    constructor
    · rintro ⟨e₀, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨e₀, h1, rfl⟩, fun ⟨e', he', hEq⟩ ↦
        h2 ((mapNonDiagEdgeEmb g.toEmbedding).injective hEq ▸ he')⟩
    · rintro ⟨⟨e₀, h1, rfl⟩, hnot⟩
      exact ⟨e₀, ⟨h1, fun h2 ↦ hnot ⟨e₀, h2, rfl⟩⟩, rfl⟩

/-- Number of disconnected components is bounded by interior vertices `|V(α) \ (U_α ∪ V_α)|`. -/
theorem card_disconnComps_le_interior (α : AugShape) :
    α.disconnComps.card ≤ (Finset.univ \ (α.U ∪ α.V)).card := by
  classical
  have hprops := disconnComps_props α
  calc α.disconnComps.card
      = ∑ _K ∈ α.disconnComps, 1 := by simp
    _ ≤ ∑ K ∈ α.disconnComps, K.card :=
        Finset.sum_le_sum fun K hK ↦ Finset.card_pos.mpr (hprops.1 K hK).1
    _ = (α.disconnComps.biUnion id).card :=
        (Finset.card_biUnion fun K₁ h₁ K₂ h₂ hne ↦ hprops.2.1 K₁ h₁ K₂ h₂ hne).symm
    _ ≤ (Finset.univ \ (α.U ∪ α.V)).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun K hK ↦ (hprops.1 K hK).2.2)

/-- Exact count of incident edges `|edgeSupport \ nonABEdges| = |disconnComps|` for any
`IsPermissibleShape`. -/
theorem IsPermissibleShape.card_inc_edges_eq {D_SoS : ℕ} {α : AugShape}
    (h : α.IsPermissibleShape D_SoS) :
    (α.edgeSupport \ α.nonABEdges).card = α.disconnComps.card := by
  classical
  have hprops := disconnComps_props α
  have hpart : α.edgeSupport \ α.nonABEdges =
      α.disconnComps.biUnion fun K ↦ α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro he
      obtain ⟨K, hK, heK⟩ := h.2.2.2.1 e (Finset.mem_sdiff.mpr he)
      exact ⟨K, hK, he.1, heK⟩
    · rintro ⟨K, hK, heE, heK⟩
      refine ⟨heE, fun henab ↦ ?_⟩
      obtain ⟨⟨a, ha, hae⟩, _⟩ := mem_crossEdges.mp heK
      have ha' := mem_edgesInside.mp (Finset.mem_inter.mp henab).2 a hae
      exact (Finset.mem_sdiff.mp ha').2 ha
  have hdisj : (α.disconnComps : Set (Finset (Fin α.v))).PairwiseDisjoint
      (fun K ↦ α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K) := by
    intro K₁ h₁ K₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨⟨a, ha, hae⟩, ⟨x₁, hx₁, hx₁e⟩⟩ := mem_crossEdges.mp (Finset.mem_inter.mp he₁).2
    obtain ⟨_, ⟨x₂, hx₂, hx₂e⟩⟩ := mem_crossEdges.mp (Finset.mem_inter.mp he₂).2
    have hdisj_UV : ∀ K ∈ α.disconnComps, Disjoint (α.U ∩ α.V) K := fun K hK ↦
      Finset.disjoint_left.mpr fun u hu hK' ↦
        (Finset.mem_sdiff.mp ((hprops.1 K hK).2.2 hK')).2
          (Finset.mem_union_left _ (Finset.mem_inter.mp hu).1)
    have hne1 : a ≠ x₁ := fun hEq ↦ Finset.disjoint_left.mp (hdisj_UV K₁ h₁) ha (hEq ▸ hx₁)
    have hne2 : a ≠ x₂ := fun hEq ↦ Finset.disjoint_left.mp (hdisj_UV K₂ h₂) ha (hEq ▸ hx₂)
    have hx12 : x₁ = x₂ := by
      rcases e with ⟨ed, _⟩
      induction ed using Sym2.ind with
      | _ p q =>
        simp only [Sym2.mem_iff] at hae hx₁e hx₂e
        rcases hae with rfl | rfl <;> rcases hx₁e with rfl | rfl <;> rcases hx₂e with rfl | rfl
        all_goals first | rfl | exact (hne1 rfl).elim | exact (hne2 rfl).elim
    exact Finset.disjoint_left.mp (hprops.2.1 K₁ h₁ K₂ h₂ hne) hx₁ (hx12 ▸ hx₂)
  rw [hpart, Finset.card_biUnion hdisj]
  calc ∑ K ∈ α.disconnComps, (α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K).card
      = ∑ _K ∈ α.disconnComps, 1 := Finset.sum_congr rfl fun K hK ↦ h.2.2.2.2.1 K hK
    _ = α.disconnComps.card := by simp

/-- Every `IsPermissibleShape` satisfies `HasPermissibleIndicators`. -/
theorem IsPermissibleShape.hasPermissibleIndicators {D_SoS : ℕ} {α : AugShape}
    (h : α.IsPermissibleShape D_SoS) : α.HasPermissibleIndicators := by
  classical
  have hprops := disconnComps_props α
  constructor
  · intro σ hsupp
    have hmemD : ∀ x, σ x ∈ α.dormantVerts ↔ x ∈ α.dormantVerts := fun x ↦ by
      constructor
      · intro hx; by_contra hn; rw [hsupp x hn] at hx; exact hn hx
      · intro hx; by_contra hn; have h1 := σ.injective (hsupp (σ x) hn); rw [h1] at hn; exact hn hx
    have hU : α.U.map σ.toEmbedding = α.U := by
      ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxD : x ∈ α.dormantVerts
        · exact (Finset.mem_inter.mp (Finset.mem_filter.mp ((hmemD x).mpr hxD)).1).1
        · rwa [hsupp x hxD]
      · intro hy
        by_cases hyD : y ∈ α.dormantVerts
        · exact ⟨σ.symm y, (Finset.mem_inter.mp
            (Finset.mem_filter.mp ((hmemD (σ.symm y)).mp (by simpa using hyD))).1).1,
            σ.apply_symm_apply y⟩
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
        · exact ⟨σ.symm y, (Finset.mem_inter.mp
            (Finset.mem_filter.mp ((hmemD (σ.symm y)).mp (by simpa using hyD))).1).2,
            σ.apply_symm_apply y⟩
        · exact ⟨y, hy, hsupp y hyD⟩
    have hE : α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E := by
      conv_rhs => rw [← Multiset.map_id α.E]
      refine Multiset.map_congr rfl fun e he ↦ ?_
      rcases e with ⟨ed, hnd⟩
      induction ed using Sym2.ind with
      | _ x y =>
        have hx : x ∉ α.dormantVerts := fun hD ↦
          (Finset.mem_filter.mp hD).2 ⟨s(x, y), hnd⟩ he (Sym2.mem_mk_left x y)
        have hy : y ∉ α.dormantVerts := fun hD ↦
          (Finset.mem_filter.mp hD).2 ⟨s(x, y), hnd⟩ he (Sym2.mem_mk_right x y)
        have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hnd
        change mapNonDiagEdge σ.toEmbedding ⟨s(x, y), hnd⟩ = ⟨s(x, y), hnd⟩
        rw [mapNonDiagEdge_mk σ.toEmbedding hxy]
        apply Subtype.ext; change s(σ x, σ y) = s(x, y); rw [hsupp x hx, hsupp y hy]
    let hiso := h.isoOfCoreEquiv h σ hU hV hE
    have hto : hiso.toEquiv = σ := rfl
    exact ⟨hto ▸ hiso.map_F, hto ▸ hiso.map_Q⟩
  · have hhit : ∀ u ∈ (α.U ∩ α.V) \ α.dormantVerts,
        ∃ e ∈ α.edgeSupport \ α.nonABEdges, u ∈ e.1 := fun u hu ↦ by
      obtain ⟨huUV, huND⟩ := Finset.mem_sdiff.mp hu
      have hex : ∃ e ∈ α.E, u ∈ e.1 := Classical.byContradiction fun hno ↦ by
        push Not at hno; exact huND (Finset.mem_filter.mpr ⟨huUV, hno⟩)
      obtain ⟨e, heE, hue⟩ := hex
      refine ⟨e, Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr heE, fun henab ↦ ?_⟩, hue⟩
      exact (Finset.mem_sdiff.mp (mem_edgesInside.mp (Finset.mem_inter.mp henab).2 u hue)).2 huUV
    let f : {u // u ∈ (α.U ∩ α.V) \ α.dormantVerts} → {e // e ∈ α.edgeSupport \ α.nonABEdges} :=
      fun ⟨u, hu⟩ ↦ ⟨Classical.choose (hhit u hu), (Classical.choose_spec (hhit u hu)).1⟩
    have hf_inj : Function.Injective f := fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ hEq ↦ by
      have heEq : Classical.choose (hhit u₁ h₁) = Classical.choose (hhit u₂ h₂) :=
        congrArg Subtype.val hEq
      have hu1_e := (Classical.choose_spec (hhit u₁ h₁)).2
      have hu2_e := heEq ▸ (Classical.choose_spec (hhit u₂ h₂)).2
      have he_inc := (Classical.choose_spec (hhit u₁ h₁)).1
      obtain ⟨K, hK, heK⟩ := h.2.2.2.1 _ he_inc
      obtain ⟨_, ⟨w, hwK, hwe⟩⟩ := mem_crossEdges.mp heK
      have hu1_UV := (Finset.mem_sdiff.mp h₁).1
      have hu2_UV := (Finset.mem_sdiff.mp h₂).1
      have hw_not_UV : w ∉ α.U ∩ α.V := fun hwUV ↦
        (Finset.mem_sdiff.mp ((hprops.1 K hK).2.2 hwK)).2
          (Finset.mem_union_left _ (Finset.mem_inter.mp hwUV).1)
      have hne1 : u₁ ≠ w := fun hE ↦ hw_not_UV (hE ▸ hu1_UV)
      have hne2 : u₂ ≠ w := fun hE ↦ hw_not_UV (hE ▸ hu2_UV)
      apply Subtype.ext
      rcases hce : Classical.choose (hhit u₁ h₁) with ⟨ed, _⟩
      rw [hce] at hu1_e hu2_e hwe
      induction ed using Sym2.ind with
      | _ p q =>
        simp only [Sym2.mem_iff] at hu1_e hu2_e hwe
        rcases hwe with rfl | rfl <;> rcases hu1_e with rfl | rfl <;> rcases hu2_e with rfl | rfl
        all_goals first | rfl | exact (hne1 rfl).elim | exact (hne2 rfl).elim
    calc ((α.U ∩ α.V) \ α.dormantVerts).card
        ≤ (α.edgeSupport \ α.nonABEdges).card := by
          have := Fintype.card_le_of_injective f hf_inj
          simp only [Fintype.card_coe] at this; exact this
      _ = α.disconnComps.card := h.card_inc_edges_eq
      _ ≤ (Finset.univ \ (α.U ∪ α.V)).card := card_disconnComps_le_interior α

/-- Excess identity: `2 * |V(α)| - (|U_α| + |V_α|) = |nonABVerts| + |V(α) \ (U_α ∪ V_α)|`,
so `|disconnComps| + |nonABVerts| ≤ 2 * |V(α)| - (|U_α| + |V_α|)`. -/
theorem card_disconnComps_add_nonABVerts_le (α : AugShape) :
    α.disconnComps.card + α.nonABVerts.card ≤ 2 * α.v - (α.U.card + α.V.card) := by
  have hu := Finset.card_union_add_card_inter α.U α.V
  have hsub : (α.U ∪ α.V).card ≤ α.v := by
    simpa using Finset.card_le_card (Finset.subset_univ (α.U ∪ α.V))
  have hU_le : α.U.card ≤ α.v := by simpa using Finset.card_le_card (Finset.subset_univ α.U)
  have hV_le : α.V.card ≤ α.v := by simpa using Finset.card_le_card (Finset.subset_univ α.V)
  have hinter_le : (α.U ∩ α.V).card ≤ α.v :=
    (Finset.card_le_card Finset.inter_subset_left).trans hU_le
  have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
    simp [nonABVerts, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hint : (Finset.univ \ (α.U ∪ α.V)).card = α.v - (α.U ∪ α.V).card := by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hk := card_disconnComps_le_interior α
  omega

/-- Helper: unique attachment pair `(a, w)` for a disconnected component `K ∈ α.disconnComps`
in a permissible shape `α`. -/
theorem IsPermissibleShape.exists_unique_attach {D_SoS : ℕ} {α : AugShape}
    (h : α.IsPermissibleShape D_SoS) {K : Finset (Fin α.v)} (hK : K ∈ α.disconnComps) :
    ∃ a ∈ α.U ∩ α.V, ∃ w ∈ K, ∃ hne : a ≠ w,
      α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K = {⟨s(a, w), Sym2.mk_isDiag_iff.not.mpr hne⟩} := by
  classical
  have hcard1 := h.2.2.2.2.1 K hK
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
  have he_mem : e ∈ α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K := he ▸ Finset.mem_singleton_self e
  obtain ⟨⟨a, ha, hae⟩, ⟨w, hw, hwe⟩⟩ := mem_crossEdges.mp (Finset.mem_inter.mp he_mem).2
  have hprops := disconnComps_props α
  have hne : a ≠ w := fun hEq ↦
    (Finset.mem_sdiff.mp ((hprops.1 K hK).2.2 hw)).2
      (Finset.mem_union_left _ (Finset.mem_inter.mp (hEq ▸ ha)).1)
  have heq : e = ⟨s(a, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
    apply Subtype.ext
    rcases e with ⟨ed, _⟩
    induction ed using Sym2.ind with
    | _ p q =>
      simp only [Sym2.mem_iff] at hae hwe
      rcases hae with rfl | rfl <;> rcases hwe with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne rfl).elim
  exact ⟨a, ha, w, hw, hne, heq ▸ he⟩

end AugShape

/-! ### Lemma 1: Basic permissible-shape count (`lem:shapecountboundone`) -/

/-- Helper: reconstruct `(U, V, E)` on `Fin (r + v)` from the basic-count code
`(bU, bV, splits, attach, edges)`. -/
private noncomputable def decodeBasicShape {D_SoS v e k : ℕ} (r : ℕ)
    (bU bV : Bool) (splits : Finset (Fin (v - 1)))
    (attach : Fin k → Fin D_SoS) (edges : Fin e → Fin v × Fin v) :
    Finset (Fin (r + v)) × Finset (Fin (r + v)) × Multiset (NonDiagEdge (r + v)) := by
  classical
  let grp : Fin v → ℕ := fun j ↦ (splits.filter fun s : Fin (v - 1) ↦ s.1 < j.1).card
  let uGrp : ℕ := 0
  let vGrp : ℕ := if bU then 1 else 0
  let kBase : ℕ := (if bU then 1 else 0) + (if bV then 1 else 0)
  let inAB : Finset (Fin (r + v)) := Finset.univ.filter fun x : Fin (r + v) ↦ x.1 < r
  let liftV : Fin v ↪ Fin (r + v) :=
    ⟨fun j ↦ ⟨r + j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)⟩
  let uNonAB : Finset (Fin (r + v)) :=
    if bU then (Finset.univ.filter fun j : Fin v ↦ grp j = uGrp).map liftV else ∅
  let vNonAB : Finset (Fin (r + v)) :=
    if bV then (Finset.univ.filter fun j : Fin v ↦ grp j = vGrp).map liftV else ∅
  let incEdges : Finset (NonDiagEdge (r + v)) :=
    (Finset.univ : Finset (Fin k)).biUnion fun t ↦
      if ht : (attach t).1 < r ∧ ∃ j : Fin v, grp j = kBase + t.1 then
        let j0 : Fin v := ⟨Nat.find (show ∃ m : ℕ, ∃ hm : m < v, grp ⟨m, hm⟩ = kBase + t.1 by
          obtain ⟨j, hj⟩ := ht.2; exact ⟨j.1, j.2, hj⟩),
          (Nat.find_spec (show ∃ m : ℕ, ∃ hm : m < v, grp ⟨m, hm⟩ = kBase + t.1 by
            obtain ⟨j, hj⟩ := ht.2; exact ⟨j.1, j.2, hj⟩)).1⟩
        let a0 : Fin (r + v) := ⟨(attach t).1, by omega⟩
        have hne : a0 ≠ liftV j0 := fun hEq ↦ by
          have hv := congrArg Fin.val hEq
          have h1 : a0.1 = (attach t).1 := rfl
          have h2 : (liftV j0).1 = r + j0.1 := rfl
          omega
        {⟨s(a0, liftV j0), Sym2.mk_isDiag_iff.not.mpr hne⟩}
      else ∅
  let nabEdges : Finset (NonDiagEdge (r + v)) :=
    (Finset.univ : Finset (Fin e)).biUnion fun i ↦
      let p := edges i
      if hne : p.1 ≠ p.2 then
        {⟨s(liftV p.1, liftV p.2),
          Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hne (liftV.injective h))⟩}
      else ∅
  exact (inAB ∪ uNonAB, inAB ∪ vNonAB, (incEdges ∪ nabEdges).val)

/-- Helper: given an abstract block decomposition of `α.nonABVerts` and its encoding components,
verify that `decodeBasicShape` reconstructs `(α.U, α.V, α.E)` under `eα`. -/
private lemma decodeBasicShape_eq {D_SoS v e k r : ℕ} {α : AugShape}
    (hp : α.IsPermissibleShape D_SoS)
    (hflat_len_eq : α.nonABVerts.card = v) (heα : α.nonABEdges.card = e)
    (hkα : α.disconnComps.card = k) (hr_eq : (α.U ∩ α.V).card = r)
    (bU bV : Bool)
    (hbU_eq : bU = decide (α.U \ α.V).Nonempty)
    (hbV_eq : bV = decide (α.V \ α.U).Nonempty)
    (compEquiv : Fin k ≃ α.disconnComps)
    (aVert wVert : Fin k → Fin α.v)
    (ha_mem : ∀ t : Fin k, aVert t ∈ α.U ∩ α.V)
    (hw_mem : ∀ t : Fin k, wVert t ∈ (compEquiv t).1)
    (hattach_eq : ∀ t : Fin k, ∃ hne : aVert t ≠ wVert t,
      α.edgeSupport ∩ crossEdges (α.U ∩ α.V) (compEquiv t).1 =
        {⟨s(aVert t, wVert t), Sym2.mk_isDiag_iff.not.mpr hne⟩})
    (blocks : List (List (Fin α.v)))
    (hblocks_ne : ∀ L ∈ blocks, L ≠ [])
    (hflat_nodup : blocks.flatten.Nodup)
    (hflat_len : blocks.flatten.length = v)
    (hblk_U : bU = true → ∃ h : 0 < blocks.length, blocks[0]'h = (α.U \ α.V).toList)
    (hblk_V : bV = true → ∃ h : (if bU then 1 else 0) < blocks.length,
      blocks[if bU then 1 else 0]'h = (α.V \ α.U).toList)
    (hblk_K : ∀ t : Fin k,
      ∃ h : (if bU then 1 else 0) + (if bV then 1 else 0) + t.1 < blocks.length,
      blocks[(if bU then 1 else 0) + (if bV then 1 else 0) + t.1]'h =
        wVert t :: ((compEquiv t).1.erase (wVert t)).toList)
    (eAB : ↥(α.U ∩ α.V) ≃ Fin r)
    (eNab : Fin v ≃ α.nonABVerts)
    (heNab_val : ∀ j : Fin v, (eNab j).1 = blocks.flatten[j.1]'(hflat_len.symm ▸ j.2))
    (eα : Fin α.v ≃ Fin (r + v))
    (heα_AB : ∀ (x : Fin α.v) (hx : x ∈ α.U ∩ α.V), eα x = ⟨(eAB ⟨x, hx⟩).1, by omega⟩)
    (heα_nab : ∀ j : Fin v, eα (eNab j).1 = ⟨r + j.1, by omega⟩)
    (splits : Finset (Fin (v - 1)))
    (attach : Fin k → Fin D_SoS)
    (hattach_val : ∀ t : Fin k, (attach t).1 = (eAB ⟨aVert t, ha_mem t⟩).1)
    (edgeEquiv : Fin e ≃ α.nonABEdges)
    (edgesCode : Fin e → Fin v × Fin v)
    (hedgesCode_spec : ∀ i : Fin e, (edgesCode i).1 ≠ (edgesCode i).2 ∧
      (edgeEquiv i).1.1 = s((eNab (edgesCode i).1).1, (eNab (edgesCode i).2).1))
    (hprefix_strict : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ blocks.length →
      ((blocks.take i₁).map List.length).sum < ((blocks.take i₂).map List.length).sum)
    (hblock_idx : ∀ (i : ℕ) (hi : i < blocks.length) (j : Fin v),
      ((blocks.take i).map List.length).sum ≤ j.1 →
      j.1 < ((blocks.take (i + 1)).map List.length).sum →
      (splits.filter fun s : Fin (v - 1) ↦ s.1 < j.1).card = i ∧ (eNab j).1 ∈ blocks[i]'hi)
    (hex_block : ∀ j : Fin v, ∃ i, ∃ _ : i < blocks.length,
      ((blocks.take i).map List.length).sum ≤ j.1 ∧
      j.1 < ((blocks.take (i + 1)).map List.length).sum) :
    let dec := decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
      r bU bV splits attach edgesCode
    α.U.map eα.toEmbedding = dec.1 ∧
    α.V.map eα.toEmbedding = dec.2.1 ∧
    α.E.map (mapNonDiagEdge eα.toEmbedding) = dec.2.2 := by
  classical
  have _ := hflat_len_eq; have _ := heα; have _ := hkα; have _ := hr_eq
  have hprops := AugShape.disconnComps_props α
  let grp : Fin v → ℕ := fun j ↦ (splits.filter fun s : Fin (v - 1) ↦ s.1 < j.1).card
  have hgrp_eq_iff : ∀ (j : Fin v) (i : ℕ) (hi : i < blocks.length),
      grp j = i ↔ (eNab j).1 ∈ blocks[i]'hi := fun j i hi ↦ by
    obtain ⟨i₀, hi₀, hlo, hhi⟩ := hex_block j
    obtain ⟨hg, hmem⟩ := hblock_idx i₀ hi₀ j hlo hhi
    constructor
    · intro hEq; have : i₀ = i := hg.symm.trans hEq; subst this; exact hmem
    · intro hmem'
      by_contra hne
      have hpw : blocks.Pairwise List.Disjoint := (List.nodup_flatten.mp hflat_nodup).2
      have hdisj : List.Disjoint (blocks[i₀]'hi₀) (blocks[i]'hi) := by
        rcases lt_or_gt_of_ne (show i₀ ≠ i by intro h; exact hne (hg.trans h)) with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hpw) i₀ i hi₀ hi hlt
        · exact ((List.pairwise_iff_getElem.mp hpw) i i₀ hi hi₀ hgt).symm
      exact hdisj hmem hmem'
  refine ⟨?_, ?_, ?_⟩
  · ext y
    simp only [decodeBasicShape, Finset.mem_map, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxU, rfl⟩
      by_cases hxV : x ∈ α.V
      · left; rw [heα_AB x (Finset.mem_inter.mpr ⟨hxU, hxV⟩)]; exact (eAB _).2
      · right
        have hxUV : x ∈ α.U \ α.V := Finset.mem_sdiff.mpr ⟨hxU, hxV⟩
        have hbU : bU = true := hbU_eq.trans (decide_eq_true ⟨x, hxUV⟩)
        simp only [hbU, ↓reduceIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        have hxnab : x ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h ↦ hxV (Finset.mem_inter.mp h).2⟩
        refine ⟨eNab.symm ⟨x, hxnab⟩, ?_, ?_⟩
        · exact (hgrp_eq_iff _ 0 (hblk_U hbU).1).mpr
            (by rw [(hblk_U hbU).2]; simpa using hxUV)
        · have h1 := heα_nab (eNab.symm ⟨x, hxnab⟩)
          rw [Equiv.apply_symm_apply] at h1
          exact h1.symm
    · rintro (hy_lt | hy_u)
      · let a := eAB.symm ⟨y.1, hy_lt⟩
        refine ⟨a.1, (Finset.mem_inter.mp a.2).1, ?_⟩
        rw [heα_AB a.1 a.2]; apply Fin.ext; simp [a]
      · by_cases hbU : bU = true
        · simp only [hbU, ↓reduceIte] at hy_u
          obtain ⟨j, hjg, rfl⟩ := Finset.mem_map.mp hy_u
          have hjmem : (eNab j).1 ∈ (α.U \ α.V).toList := by
            rw [← (hblk_U hbU).2]
            exact (hgrp_eq_iff j 0 (hblk_U hbU).1).mp (Finset.mem_filter.mp hjg).2
          exact ⟨(eNab j).1, (Finset.mem_sdiff.mp (Finset.mem_toList.mp hjmem)).1, heα_nab j⟩
        · simp only [hbU] at hy_u; exact (Finset.notMem_empty y hy_u).elim
  · ext y
    simp only [decodeBasicShape, Finset.mem_map, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxV, rfl⟩
      by_cases hxU : x ∈ α.U
      · left; rw [heα_AB x (Finset.mem_inter.mpr ⟨hxU, hxV⟩)]; exact (eAB _).2
      · right
        have hxVU : x ∈ α.V \ α.U := Finset.mem_sdiff.mpr ⟨hxV, hxU⟩
        have hbV : bV = true := hbV_eq.trans (decide_eq_true ⟨x, hxVU⟩)
        simp only [hbV, ↓reduceIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        have hxnab : x ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h ↦ hxU (Finset.mem_inter.mp h).1⟩
        refine ⟨eNab.symm ⟨x, hxnab⟩, ?_, ?_⟩
        · exact (hgrp_eq_iff _ (if bU then 1 else 0) (hblk_V hbV).1).mpr
            (by rw [(hblk_V hbV).2]; simpa using hxVU)
        · have h1 := heα_nab (eNab.symm ⟨x, hxnab⟩)
          rw [Equiv.apply_symm_apply] at h1
          exact h1.symm
    · rintro (hy_lt | hy_v)
      · let a := eAB.symm ⟨y.1, hy_lt⟩
        refine ⟨a.1, (Finset.mem_inter.mp a.2).2, ?_⟩
        rw [heα_AB a.1 a.2]; apply Fin.ext; simp [a]
      · by_cases hbV : bV = true
        · simp only [hbV, ↓reduceIte] at hy_v
          obtain ⟨j, hjg, rfl⟩ := Finset.mem_map.mp hy_v
          have hjmem : (eNab j).1 ∈ (α.V \ α.U).toList := by
            rw [← (hblk_V hbV).2]
            exact (hgrp_eq_iff j (if bU then 1 else 0) (hblk_V hbV).1).mp
              (Finset.mem_filter.mp hjg).2
          exact ⟨(eNab j).1, (Finset.mem_sdiff.mp (Finset.mem_toList.mp hjmem)).1, heα_nab j⟩
        · simp only [hbV] at hy_v; exact (Finset.notMem_empty y hy_v).elim
  · have hnodupL : (α.E.map (mapNonDiagEdge eα.toEmbedding)).Nodup :=
      Multiset.Nodup.map (mapNonDiagEdge_injective eα.toEmbedding) hp.1
    have hnodupR : (decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
        r bU bV splits attach edgesCode).2.2.Nodup := by
      unfold decodeBasicShape; dsimp only; exact Finset.nodup _
    rw [Multiset.Nodup.ext hnodupL hnodupR]
    intro ed
    have hfirst_K : ∀ t : Fin k,
        let kBase := (if bU then 1 else 0) + (if bV then 1 else 0)
        (attach t).1 < r ∧
        (∃ j : Fin v, grp j = kBase + t.1) ∧
        ∀ (hex : ∃ m : ℕ, ∃ hm : m < v, grp ⟨m, hm⟩ = kBase + t.1),
          (eNab ⟨Nat.find hex, (Nat.find_spec hex).1⟩).1 = wVert t := fun t ↦ by
      set kBase := (if bU then 1 else 0) + (if bV then 1 else 0)
      have hlt_r : (attach t).1 < r := (hattach_val t).symm ▸ (eAB ⟨aVert t, ha_mem t⟩).2
      have hwt_nab : wVert t ∈ α.nonABVerts :=
        ((hprops.1 _ (compEquiv t).2).2.1.trans Finset.sdiff_subset) (hw_mem t)
      let jt : Fin v := eNab.symm ⟨wVert t, hwt_nab⟩
      have hjt_grp : grp jt = kBase + t.1 := (hgrp_eq_iff jt _ (hblk_K t).1).mpr
        (by rw [(hblk_K t).2]; simp [jt])
      refine ⟨hlt_r, ⟨jt, hjt_grp⟩, fun hex ↦ ?_⟩
      let idx := kBase + t.1
      have hidx : idx < blocks.length := (hblk_K t).1
      set st := ((blocks.take idx).map List.length).sum
      have hst_lt : st < v := by
        have hlen1 : ((blocks.take (idx + 1)).map List.length).sum =
            st + (blocks[idx]'hidx).length := by
          rw [List.take_add_one, List.getElem?_eq_getElem hidx, Option.toList_some,
            List.map_append, List.sum_append]; simp [st]
        have hpos_b : 0 < (blocks[idx]'hidx).length :=
          List.length_pos_iff.mpr (hblocks_ne _ (List.getElem_mem _))
        have hle_v : ((blocks.take (idx + 1)).map List.length).sum ≤ v := by
          have htot : ((blocks.take blocks.length).map List.length).sum = v := by
            rw [List.take_length, ← List.length_flatten]; exact hflat_len
          rcases Nat.eq_or_lt_of_le (show idx + 1 ≤ blocks.length by omega) with hEq | hlt
          · rw [hEq, htot]
          · exact (hprefix_strict _ _ hlt le_rfl).le.trans htot.le
        omega
      have hfind_eq : Nat.find hex = st := by
        apply le_antisymm
        · apply Nat.find_min' hex
          refine ⟨hst_lt, ?_⟩
          have hlen1 : ((blocks.take (idx + 1)).map List.length).sum =
              st + (blocks[idx]'hidx).length := by
            rw [List.take_add_one, List.getElem?_eq_getElem hidx, Option.toList_some,
              List.map_append, List.sum_append]; simp [st]
          have hpos_b : 0 < (blocks[idx]'hidx).length :=
            List.length_pos_iff.mpr (hblocks_ne _ (List.getElem_mem _))
          exact (hblock_idx idx hidx ⟨st, hst_lt⟩ le_rfl (by dsimp only; omega)).1
        · by_contra hlt
          have hnf := (Nat.find_spec hex).2
          obtain ⟨i₀, hi₀, hlo, hhi⟩ := hex_block ⟨Nat.find hex, (Nat.find_spec hex).1⟩
          have hi0_eq : i₀ = idx := ((hblock_idx i₀ hi₀ _ hlo hhi).1).symm.trans hnf
          subst hi0_eq
          dsimp only at hlo
          omega
      rw [heNab_val]
      have h1 : blocks.flatten[Nat.find hex]'(hflat_len.symm ▸ (Nat.find_spec hex).1) =
          blocks.flatten[st]'(hflat_len.symm ▸ hst_lt) := by congr 1
      rw [h1, getElem_flatten_at_start blocks hidx (hblocks_ne _ (List.getElem_mem _))]
      have h3 : (blocks[idx]'hidx)[0]'(List.length_pos_iff.mpr
            (hblocks_ne _ (List.getElem_mem _))) =
          (wVert t :: ((compEquiv t).1.erase (wVert t)).toList)[0]'(by simp) := by
        congr 1; exact (hblk_K t).2
      rw [h3]; rfl
    simp only [Multiset.mem_map, decodeBasicShape, Finset.mem_val, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have he₀_supp : e₀ ∈ α.edgeSupport := Multiset.mem_toFinset.mpr he₀
      by_cases he₀_nab : e₀ ∈ α.nonABEdges
      · right
        let i := edgeEquiv.symm ⟨e₀, he₀_nab⟩
        refine ⟨i, ?_⟩
        have hspec := hedgesCode_spec i
        have hne : (edgesCode i).1 ≠ (edgesCode i).2 := hspec.1
        rw [dite_eq_left_of_eq_true (eq_true hne), Finset.mem_singleton]
        have he₀_eq : e₀ = ⟨s((eNab (edgesCode i).1).1, (eNab (edgesCode i).2).1),
            Sym2.mk_isDiag_iff.not.mpr fun h ↦ hne (eNab.injective (Subtype.ext h))⟩ := by
          apply Subtype.ext
          have hi : (edgeEquiv i).1 = e₀ := congrArg Subtype.val (edgeEquiv.apply_symm_apply _)
          rw [← hi]; exact hspec.2
        rw [he₀_eq, mapNonDiagEdge_mk eα.toEmbedding
          (fun h ↦ hne (eNab.injective (Subtype.ext h)))]
        apply Subtype.ext
        change s(eα (eNab (edgesCode i).1).1, eα (eNab (edgesCode i).2).1) = _
        rw [heα_nab, heα_nab]; rfl
      · left
        obtain ⟨K, hK, heK⟩ := hp.2.2.2.1 e₀ (Finset.mem_sdiff.mpr ⟨he₀_supp, he₀_nab⟩)
        let t := compEquiv.symm ⟨K, hK⟩
        have htK : (compEquiv t).1 = K := congrArg Subtype.val (compEquiv.apply_symm_apply _)
        obtain ⟨hne_aw, hsing⟩ := hattach_eq t
        have he₀_in : e₀ ∈ α.edgeSupport ∩ crossEdges (α.U ∩ α.V) (compEquiv t).1 :=
          Finset.mem_inter.mpr ⟨he₀_supp, htK.symm ▸ heK⟩
        rw [hsing, Finset.mem_singleton] at he₀_in
        obtain ⟨hlt_r, hexj, hfw⟩ := hfirst_K t
        refine ⟨t, ?_⟩
        have hcond : (attach t).1 < r ∧
            ∃ j : Fin v, (splits.filter fun s : Fin (v - 1) ↦ s.1 < j.1).card =
              (if bU then 1 else 0) + (if bV then 1 else 0) + t.1 := ⟨hlt_r, hexj⟩
        simp only [hcond, and_self, ↓reduceDIte, Finset.mem_singleton]
        rw [he₀_in, mapNonDiagEdge_mk eα.toEmbedding hne_aw]
        apply Subtype.ext
        change s(eα (aVert t), eα (wVert t)) = _
        have hw_eq := hfw (show ∃ m : ℕ, ∃ hm : m < v,
          grp ⟨m, hm⟩ = ((if bU then 1 else 0) + (if bV then 1 else 0)) + t.1 by
            obtain ⟨j, hj⟩ := hexj; exact ⟨j.1, j.2, hj⟩)
        rw [heα_AB (aVert t) (ha_mem t), ← hw_eq, heα_nab]
        congr 1; apply Fin.ext; exact (hattach_val t).symm
    · rintro (⟨t, ht⟩ | ⟨i, hi⟩)
      · obtain ⟨hlt_r, hexj, hfw⟩ := hfirst_K t
        have hcond : (attach t).1 < r ∧
            ∃ j : Fin v, (splits.filter fun s : Fin (v - 1) ↦ s.1 < j.1).card =
              (if bU then 1 else 0) + (if bV then 1 else 0) + t.1 := ⟨hlt_r, hexj⟩
        simp only [hcond, and_self, ↓reduceDIte, Finset.mem_singleton] at ht
        obtain ⟨hne_aw, hsing⟩ := hattach_eq t
        let e₀ : NonDiagEdge α.v := ⟨s(aVert t, wVert t), Sym2.mk_isDiag_iff.not.mpr hne_aw⟩
        have he₀_mem : e₀ ∈ α.edgeSupport :=
          (Finset.mem_inter.mp (hsing ▸ Finset.mem_singleton_self e₀)).1
        refine ⟨e₀, Multiset.mem_toFinset.mp he₀_mem, ?_⟩
        rw [ht, mapNonDiagEdge_mk eα.toEmbedding hne_aw]
        apply Subtype.ext
        change s(eα (aVert t), eα (wVert t)) = _
        have hw_eq := hfw (show ∃ m : ℕ, ∃ hm : m < v,
          grp ⟨m, hm⟩ = ((if bU then 1 else 0) + (if bV then 1 else 0)) + t.1 by
            obtain ⟨j, hj⟩ := hexj; exact ⟨j.1, j.2, hj⟩)
        rw [heα_AB (aVert t) (ha_mem t), ← hw_eq, heα_nab]
        congr 1; apply Fin.ext; exact (hattach_val t).symm
      · have hspec := hedgesCode_spec i
        have hne : (edgesCode i).1 ≠ (edgesCode i).2 := hspec.1
        rw [dite_eq_left_of_eq_true (eq_true hne), Finset.mem_singleton] at hi
        let e₀ := (edgeEquiv i).1
        have he₀_mem : e₀ ∈ α.E :=
          Multiset.mem_toFinset.mp (Finset.mem_inter.mp (edgeEquiv i).2).1
        refine ⟨e₀, he₀_mem, ?_⟩
        have he₀_eq : e₀ = ⟨s((eNab (edgesCode i).1).1, (eNab (edgesCode i).2).1),
            Sym2.mk_isDiag_iff.not.mpr fun h ↦ hne (eNab.injective (Subtype.ext h))⟩ :=
          Subtype.ext hspec.2
        rw [hi, he₀_eq, mapNonDiagEdge_mk eα.toEmbedding
          (fun h ↦ hne (eNab.injective (Subtype.ext h)))]
        apply Subtype.ext
        change s(eα (eNab (edgesCode i).1).1, eα (eNab (edgesCode i).2).1) = _
        rw [heα_nab, heα_nab]; rfl

/-- **Lemma (`lem:shapecountboundone`, `psdness.tex:1167-1186`)**:
for all `D_SoS : ℕ`, `v ≥ 1`, and `e, k : ℕ`, any finite set `𝒮` of pairwise non-isomorphic
permissible shapes of degree `≤ D_SoS` with `|V(α) \ (U_α ∩ V_α)| = v`, `|nonABEdges| = e`, and
`|disconnComps| = k` has cardinality at most `2 * D_SoS ^ (k + 1) * 2 ^ v * v ^ (2 * e)`. -/
theorem shape_count_bound_one {D_SoS v e k : ℕ} (hv : 1 ≤ v)
    (𝒮 : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮, α.IsPermissibleShape D_SoS)
    (hnoniso : ∀ α ∈ 𝒮, ∀ β ∈ 𝒮, α.IsIso β → α = β)
    (hpar : ∀ α ∈ 𝒮, α.nonABVerts.card = v ∧ α.nonABEdges.card = e ∧ α.disconnComps.card = k) :
    𝒮.card ≤ 2 * D_SoS ^ (k + 1) * 2 ^ v * v ^ (2 * e) := by
  classical
  let Code := Fin D_SoS × (Bool × Bool) × Finset (Fin (v - 1)) ×
    (Fin k → Fin D_SoS) × (Fin e → Fin v × Fin v)
  have hcard_code : Fintype.card Code = 2 * D_SoS ^ (k + 1) * 2 ^ v * v ^ (2 * e) := by
    simp only [Code, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_finset,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    have h2v : 4 * 2 ^ (v - 1) = 2 * 2 ^ v := by
      cases v with
      | zero => omega
      | succ v' => simp [pow_succ]; ring
    have hv2e : (v * v) ^ e = v ^ (2 * e) := by rw [← sq, ← pow_mul]
    calc D_SoS * (2 * 2 * (2 ^ (v - 1) * (D_SoS ^ k * (v * v) ^ e)))
        = (4 * 2 ^ (v - 1)) * (D_SoS * D_SoS ^ k) * (v * v) ^ e := by ring
      _ = (2 * 2 ^ v) * D_SoS ^ (k + 1) * v ^ (2 * e) := by
          rw [h2v, hv2e]; rw [← pow_succ' D_SoS k]
      _ = _ := by ring
  have henc : ∀ α ∈ 𝒮, ∃ c : Code,
      let r := if k = 0 then c.1.1 else c.1.1 + 1
      let dec := decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
        r c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2.1 c.2.2.2.2
      ∃ eα : Fin α.v ≃ Fin (r + v),
        α.U.map eα.toEmbedding = dec.1 ∧
        α.V.map eα.toEmbedding = dec.2.1 ∧
        α.E.map (mapNonDiagEdge eα.toEmbedding) = dec.2.2 := by
    intro α hα
    have hp := hperm α hα
    obtain ⟨hvα, heα, hkα⟩ := hpar α hα
    have hprops := AugShape.disconnComps_props α
    set r := (α.U ∩ α.V).card
    have hr_le : r ≤ D_SoS := (Finset.card_le_card Finset.inter_subset_left).trans hp.2.1
    have hr_range : if k = 0 then r < D_SoS else 1 ≤ r := by
      split_ifs with hk0
      · by_contra hge
        have hr_eq : r = D_SoS := by omega
        have hUeq : α.U = α.U ∩ α.V :=
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by have := hp.2.1; omega)).symm
        have hVeq : α.V = α.U ∩ α.V :=
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by have := hp.2.2.1; omega)).symm
        have houter : (α.U ∪ α.V) \ (α.U ∩ α.V) = ∅ := by rw [hUeq, hVeq]; simp
        have hconn0 : α.connFromOuter = ∅ := by ext x; simp [AugShape.connFromOuter, houter]
        have hdisconn : α.disconnVerts = α.nonABVerts := by simp [AugShape.disconnVerts, hconn0]
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < α.nonABVerts.card by omega)
        obtain ⟨K, hK, _⟩ := hprops.2.2 x₀ (hdisconn.symm ▸ hx₀)
        have : 0 < α.disconnComps.card := Finset.card_pos.mpr ⟨K, hK⟩
        omega
      · obtain ⟨K, hK⟩ := Finset.card_pos.mp (show 0 < α.disconnComps.card by omega)
        obtain ⟨a, ha, _⟩ := hp.exists_unique_attach hK
        exact Finset.card_pos.mpr ⟨a, ha⟩
    let rCode : Fin D_SoS :=
      if hk0 : k = 0 then ⟨r, by simpa [hk0] using hr_range⟩
      else ⟨r - 1, by
        have h1 : 1 ≤ r := by simpa [hk0] using hr_range
        omega⟩
    have hr_rec : (if k = 0 then rCode.1 else rCode.1 + 1) = r := by
      split_ifs with hk0
      · simp [rCode, hk0]
      · have h1 : 1 ≤ r := by simpa [hk0] using hr_range
        simp [rCode, hk0]; omega
    let bU : Bool := decide (α.U \ α.V).Nonempty
    let bV : Bool := decide (α.V \ α.U).Nonempty
    let compEquiv : Fin k ≃ α.disconnComps :=
      (α.disconnComps.equivFin.trans (finCongr hkα)).symm
    let aVert : Fin k → Fin α.v := fun t ↦
      Classical.choose (hp.exists_unique_attach (compEquiv t).2)
    let wVert : Fin k → Fin α.v := fun t ↦
      Classical.choose (Classical.choose_spec (hp.exists_unique_attach (compEquiv t).2)).2
    have ha_mem : ∀ t, aVert t ∈ α.U ∩ α.V := fun t ↦
      (Classical.choose_spec (hp.exists_unique_attach (compEquiv t).2)).1
    have hw_mem : ∀ t, wVert t ∈ (compEquiv t).1 := fun t ↦
      (Classical.choose_spec (Classical.choose_spec
        (hp.exists_unique_attach (compEquiv t).2)).2).1
    have hattach_eq : ∀ t, ∃ hne : aVert t ≠ wVert t,
        α.edgeSupport ∩ crossEdges (α.U ∩ α.V) (compEquiv t).1 =
          {⟨s(aVert t, wVert t), Sym2.mk_isDiag_iff.not.mpr hne⟩} := fun t ↦
      (Classical.choose_spec (Classical.choose_spec
        (hp.exists_unique_attach (compEquiv t).2)).2).2
    let rem : Finset (Fin α.v) := α.connFromOuter \ (α.U ∪ α.V)
    let listU : List (Fin α.v) := (α.U \ α.V).toList
    let listV : List (Fin α.v) := (α.V \ α.U).toList
    let listK : Fin k → List (Fin α.v) := fun t ↦
      wVert t :: ((compEquiv t).1.erase (wVert t)).toList
    let listRem : List (Fin α.v) := rem.toList
    let blocks : List (List (Fin α.v)) :=
      (if bU then [listU] else []) ++
      (if bV then [listV] else []) ++
      (List.ofFn listK) ++
      (if rem.Nonempty then [listRem] else [])
    have hblocks_ne : ∀ L ∈ blocks, L ≠ [] := by
      intro L hL
      simp only [blocks, List.mem_append, List.mem_ofFn] at hL
      rcases hL with (((h1 | h2) | ⟨t, rfl⟩) | h4)
      · split_ifs at h1 with hbU
        · simp only [List.mem_singleton] at h1; subst h1
          intro hemp; obtain ⟨x, hx⟩ := of_decide_eq_true hbU
          have hx' : x ∈ listU := Finset.mem_toList.mpr hx
          rw [hemp] at hx'; exact List.not_mem_nil hx'
        · simp at h1
      · split_ifs at h2 with hbV
        · simp only [List.mem_singleton] at h2; subst h2
          intro hemp; obtain ⟨x, hx⟩ := of_decide_eq_true hbV
          have hx' : x ∈ listV := Finset.mem_toList.mpr hx
          rw [hemp] at hx'; exact List.not_mem_nil hx'
        · simp at h2
      · simp [listK]
      · split_ifs at h4 with hrem
        · simp only [List.mem_singleton] at h4; subst h4
          intro hemp; obtain ⟨x, hx⟩ := hrem
          have hx' : x ∈ listRem := Finset.mem_toList.mpr hx
          rw [hemp] at hx'; exact List.not_mem_nil hx'
        · simp at h4
    let flat : List (Fin α.v) := blocks.flatten
    have hmem_flat : ∀ x : Fin α.v, x ∈ flat ↔ x ∈ α.nonABVerts := fun x ↦ by
      simp only [flat, List.mem_flatten, blocks, List.mem_append, List.mem_ofFn]
      constructor
      · rintro ⟨L, (((h1 | h2) | ⟨t, rfl⟩) | h4), hxL⟩
        · split_ifs at h1 with hbU
          · simp only [List.mem_singleton] at h1; subst h1
            have := Finset.mem_toList.mp hxL
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
              (Finset.mem_sdiff.mp this).2 (Finset.mem_inter.mp h).2⟩
          · simp at h1
        · split_ifs at h2 with hbV
          · simp only [List.mem_singleton] at h2; subst h2
            have := Finset.mem_toList.mp hxL
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
              (Finset.mem_sdiff.mp this).2 (Finset.mem_inter.mp h).1⟩
          · simp at h2
        · have hxK : x ∈ (compEquiv t).1 := by
            rcases List.mem_cons.mp hxL with rfl | htl
            · exact hw_mem t
            · exact Finset.mem_of_mem_erase (Finset.mem_toList.mp htl)
          exact ((hprops.1 _ (compEquiv t).2).2.1.trans Finset.sdiff_subset) hxK
        · split_ifs at h4 with hrem
          · simp only [List.mem_singleton] at h4; subst h4
            exact (Finset.filter_subset _ _) (Finset.mem_sdiff.mp (Finset.mem_toList.mp hxL)).1
          · simp at h4
      · intro hx
        by_cases hxU : x ∈ α.U \ α.V
        · have hbU : bU = true := decide_eq_true ⟨x, hxU⟩
          exact ⟨listU, Or.inl (Or.inl (Or.inl (by simp [hbU]))), Finset.mem_toList.mpr hxU⟩
        · by_cases hxV : x ∈ α.V \ α.U
          · have hbV : bV = true := decide_eq_true ⟨x, hxV⟩
            exact ⟨listV, Or.inl (Or.inl (Or.inr (by simp [hbV]))), Finset.mem_toList.mpr hxV⟩
          · by_cases hxc : x ∈ α.connFromOuter
            · have hxrem : x ∈ rem := Finset.mem_sdiff.mpr ⟨hxc, fun hxUV ↦ by
                have hnotAB := (Finset.mem_sdiff.mp hx).2
                rcases Finset.mem_union.mp hxUV with h1 | h2
                · exact hxU (Finset.mem_sdiff.mpr ⟨h1, fun h2 ↦ hnotAB (Finset.mem_inter.mpr ⟨h1,
                  h2⟩)⟩)
                · exact hxV (Finset.mem_sdiff.mpr ⟨h2, fun h1 ↦ hnotAB (Finset.mem_inter.mpr ⟨h1,
                  h2⟩)⟩)⟩
              exact ⟨listRem, Or.inr (by simp [show rem.Nonempty from ⟨x, hxrem⟩]),
                Finset.mem_toList.mpr hxrem⟩
            · obtain ⟨K, hK, hxK⟩ := hprops.2.2 x (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
              let t := compEquiv.symm ⟨K, hK⟩
              have htK : (compEquiv t).1 = K := congrArg Subtype.val (compEquiv.apply_symm_apply _)
              refine ⟨listK t, Or.inl (Or.inr ⟨t, rfl⟩), ?_⟩
              by_cases hxw : x = wVert t
              · subst hxw; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr
                  (Finset.mem_erase.mpr ⟨hxw, htK.symm ▸ hxK⟩))
    have hflat_nodup : flat.Nodup := by
      have hlen_U : (if bU then [listU] else []).flatten.length = (α.U \ α.V).card := by
        split_ifs with hbU
        · simp [listU]
        · have hemp : α.U \ α.V = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (of_decide_eq_false (Bool.eq_false_iff.mpr hbU))
          simp [hemp]
      have hlen_V : (if bV then [listV] else []).flatten.length = (α.V \ α.U).card := by
        split_ifs with hbV
        · simp [listV]
        · have hemp : α.V \ α.U = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (of_decide_eq_false (Bool.eq_false_iff.mpr hbV))
          simp [hemp]
      have hlen_K : (List.ofFn listK).flatten.length = α.disconnVerts.card := by
        rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
        have hcomp_len : ∀ t : Fin k, (listK t).length = (compEquiv t).1.card := fun t ↦ by
          simp only [listK, List.length_cons, Finset.length_toList,
            Finset.card_erase_of_mem (hw_mem t)]
          have hpos := Finset.card_pos.mpr ⟨wVert t, hw_mem t⟩
          omega
        simp only [Function.comp_apply, hcomp_len]
        have hsum_eq : ∑ t : Fin k, (compEquiv t).1.card = ∑ K ∈ α.disconnComps, K.card := by
          rw [← Finset.sum_attach α.disconnComps]
          exact Equiv.sum_comp compEquiv (fun K : α.disconnComps ↦ K.1.card)
        rw [hsum_eq, ← Finset.card_biUnion (fun K₁ h₁ K₂ h₂ hne ↦ hprops.2.1 K₁ h₁ K₂ h₂ hne)]
        congr 1; ext x; simp only [Finset.mem_biUnion]
        exact ⟨fun ⟨K, hK, hxK⟩ ↦ (hprops.1 K hK).2.1 hxK, fun hx ↦ hprops.2.2 x hx⟩
      have hlen_rem : (if rem.Nonempty then [listRem] else []).flatten.length = rem.card := by
        split_ifs with hrem
        · simp [listRem]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hrem]; simp
      have hlen_flat : flat.length = α.nonABVerts.card := by
        simp only [flat, blocks, List.flatten_append, List.length_append, hlen_U, hlen_V, hlen_K,
          hlen_rem]
        have hdisj1 : Disjoint (α.U \ α.V) (α.V \ α.U) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        have houter_eq : (α.U \ α.V) ∪ (α.V \ α.U) = (α.U ∪ α.V) \ (α.U ∩ α.V) := by
          ext x; simp [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hconn_part : α.connFromOuter = ((α.U \ α.V) ∪ (α.V \ α.U)) ∪ rem := by
          ext x; simp only [rem, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · intro hxc
            by_cases hxUV : x ∈ α.U ∪ α.V
            · left
              have hnotAB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxc).1).2
              rcases Finset.mem_union.mp hxUV with h1 | h2
              · left; exact ⟨h1, fun h2 ↦ hnotAB (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩
              · right; exact ⟨h2, fun h1 ↦ hnotAB (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩
            · right; exact ⟨hxc, fun h ↦ hxUV (Finset.mem_union.mpr h)⟩
          · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | ⟨hxc, _⟩)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h ↦ h2 (Finset.mem_inter.mp h).2⟩, x, Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ h1, fun h ↦ h2 (Finset.mem_inter.mp h).2⟩,
                SimpleGraph.Reachable.refl x⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h ↦ h1 (Finset.mem_inter.mp h).1⟩, x, Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_right _ h2, fun h ↦ h1 (Finset.mem_inter.mp h).1⟩,
                SimpleGraph.Reachable.refl x⟩
            · exact hxc
        have hdisj_or : Disjoint ((α.U \ α.V) ∪ (α.V \ α.U)) rem :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h2).2
            (by rw [houter_eq] at h1; exact (Finset.mem_sdiff.mp h1).1)
        have hconn_card : α.connFromOuter.card =
          (α.U \ α.V).card + (α.V \ α.U).card + rem.card := by
          rw [hconn_part, Finset.card_union_of_disjoint hdisj_or,
            Finset.card_union_of_disjoint hdisj1]
        have hdisconn_card : α.disconnVerts.card + α.connFromOuter.card = α.nonABVerts.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        omega
      have htoFinset : flat.toFinset = α.nonABVerts := by ext x; simp [hmem_flat]
      exact list_nodup_of_length_le_card_toFinset flat (by rw [htoFinset, hlen_flat])
    have hflat_len : flat.length = v := by
      have h1 : flat.toFinset = α.nonABVerts := by ext x; simp [hmem_flat]
      rw [← List.toFinset_card_of_nodup hflat_nodup, h1, hvα]
    let eAB : ↥(α.U ∩ α.V) ≃ Fin r := (α.U ∩ α.V).equivFin
    let eNab : Fin v ≃ α.nonABVerts :=
      Equiv.ofBijective (fun j : Fin v ↦ ⟨flat[j.1]'(hflat_len ▸ j.2),
          (hmem_flat _).mp (List.getElem_mem _)⟩)
        (by
          have hinj : Function.Injective (fun j : Fin v ↦
              (⟨flat[j.1]'(hflat_len ▸ j.2), (hmem_flat _).mp (List.getElem_mem _)⟩ :
                α.nonABVerts)) := fun j₁ j₂ h ↦ Fin.ext <|
            (List.Nodup.getElem_inj_iff hflat_nodup).mp (congrArg Subtype.val h)
          exact (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hinj, by simp [Fintype.card_coe, hvα]⟩)
    let eα : Fin α.v ≃ Fin (r + v) :=
      Equiv.ofBijective (fun x : Fin α.v ↦
          if hx : x ∈ α.U ∩ α.V then ⟨(eAB ⟨x, hx⟩).1, by omega⟩
          else ⟨r + (eNab.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1, by omega⟩)
        (by
          have hinj : Function.Injective (fun x : Fin α.v ↦
              if hx : x ∈ α.U ∩ α.V then (⟨(eAB ⟨x, hx⟩).1, by omega⟩ : Fin (r + v))
              else ⟨r + (eNab.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1,
                by omega⟩) := by
            intro x₁ x₂ hEq
            by_cases h1 : x₁ ∈ α.U ∩ α.V <;> by_cases h2 : x₂ ∈ α.U ∩ α.V
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have hv12 := congrArg Fin.val hEq; dsimp only at hv12
              exact congrArg Subtype.val (eAB.injective (Fin.ext hv12))
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have := congrArg Fin.val hEq; dsimp only at this
              have := (eAB ⟨x₁, h1⟩).2; omega
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have := congrArg Fin.val hEq; dsimp only at this
              have := (eAB ⟨x₂, h2⟩).2; omega
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have hv12 := congrArg Fin.val hEq; dsimp only at hv12
              have hEq_nab : eNab.symm ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩ =
                  eNab.symm ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩ :=
                Fin.ext (by omega)
              exact congrArg Subtype.val (eNab.symm.injective hEq_nab)
          have hcard : α.v = r + v := by
            have h1 : α.nonABVerts.card = α.v - r := by
              simp [AugShape.nonABVerts_eq, r, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            have h2 : r ≤ α.v := by
              simpa [r] using Finset.card_le_card (Finset.subset_univ (α.U ∩ α.V))
            omega
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩)
    let blockStarts : Finset ℕ :=
      (Finset.range blocks.length).image fun i ↦ ((blocks.take i).map List.length).sum
    let splits : Finset (Fin (v - 1)) :=
      Finset.univ.filter fun s : Fin (v - 1) ↦ s.1 + 1 ∈ blockStarts
    let attach : Fin k → Fin D_SoS := fun t ↦
      ⟨(eAB ⟨aVert t, ha_mem t⟩).1, lt_of_lt_of_le (eAB ⟨aVert t, ha_mem t⟩).2 hr_le⟩
    let edgeEquiv : Fin e ≃ α.nonABEdges := (α.nonABEdges.equivFin.trans (finCongr heα)).symm
    have hedge_ex : ∀ i : Fin e, ∃ p : Fin v × Fin v, p.1 ≠ p.2 ∧
        (edgeEquiv i).1.1 = s((eNab p.1).1, (eNab p.2).1) := fun i ↦ by
      rcases hpair : edgeEquiv i with ⟨⟨s2, hnd⟩, hed⟩
      induction s2 using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hnd
        have hx : x ∈ α.nonABVerts :=
          mem_edgesInside.mp (Finset.mem_inter.mp hed).2 x (Sym2.mem_mk_left x y)
        have hy : y ∈ α.nonABVerts :=
          mem_edgesInside.mp (Finset.mem_inter.mp hed).2 y (Sym2.mem_mk_right x y)
        refine ⟨(eNab.symm ⟨x, hx⟩, eNab.symm ⟨y, hy⟩),
          fun hEq ↦ hxy (congrArg Subtype.val (eNab.symm.injective hEq)), by simp⟩
    let edgesCode : Fin e → Fin v × Fin v := fun i ↦ Classical.choose (hedge_ex i)
    have hprefix_strict : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ blocks.length →
        ((blocks.take i₁).map List.length).sum < ((blocks.take i₂).map List.length).sum := by
      intro i₁ i₂ hlt hle
      have hpos : 0 < (blocks[i₁]'(by omega)).length :=
        List.length_pos_iff.mpr (hblocks_ne _ (List.getElem_mem _))
      have htake1 : ((blocks.take (i₁ + 1)).map List.length).sum =
          ((blocks.take i₁).map List.length).sum + (blocks[i₁]'(by omega)).length := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          List.map_append, List.sum_append]; simp
      have hmono : ∀ a d : ℕ,
          ((blocks.take a).map List.length).sum ≤ ((blocks.take (a + d)).map List.length).sum := by
        intro a d
        induction d with
        | zero => simp
        | succ d ih =>
          calc ((blocks.take a).map List.length).sum
              ≤ ((blocks.take (a + d)).map List.length).sum := ih
            _ ≤ ((blocks.take (a + d + 1)).map List.length).sum := by
                rw [List.take_add_one, List.map_append, List.sum_append]; exact Nat.le_add_right _ _
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i₁ + 1 ≤ i₂ by omega)
      have hm := hmono (i₁ + 1) d
      rw [← hd] at hm
      omega
    have hblock_idx : ∀ (i : ℕ) (hi : i < blocks.length) (j : Fin v),
        ((blocks.take i).map List.length).sum ≤ j.1 →
        j.1 < ((blocks.take (i + 1)).map List.length).sum →
        (splits.filter fun s : Fin (v - 1) ↦ s.1 < j.1).card = i ∧
        (eNab j).1 ∈ blocks[i]'hi := by
      intro i hi j hlo hhi
      constructor
      · have hbij : (splits.filter fun s : Fin (v - 1) ↦ s.1 < j.1).card =
            (Finset.Icc 1 i).card := by
          refine (Finset.card_bij (fun (m : ℕ) hm ↦
              ⟨((blocks.take m).map List.length).sum - 1, by
                have hm1 := (Finset.mem_Icc.mp hm).1
                have hmi := (Finset.mem_Icc.mp hm).2
                have hlt1 : 0 < ((blocks.take m).map List.length).sum :=
                  hprefix_strict 0 m (by omega) (by omega)
                have hle_j : ((blocks.take m).map List.length).sum ≤ j.1 := by
                  rcases Nat.eq_or_lt_of_le hmi with rfl | hlt
                  · exact hlo
                  · exact le_trans (hprefix_strict m i hlt hi.le).le hlo
                omega⟩) ?_ ?_ ?_).symm
          · intro m hm
            have hm1 := (Finset.mem_Icc.mp hm).1
            have hmi := (Finset.mem_Icc.mp hm).2
            have hpos_m : 0 < ((blocks.take m).map List.length).sum :=
              hprefix_strict 0 m (by omega) (by omega)
            have hle_j : ((blocks.take m).map List.length).sum ≤ j.1 := by
              rcases Nat.eq_or_lt_of_le hmi with rfl | hlt
              · exact hlo
              · exact le_trans (hprefix_strict m i hlt hi.le).le hlo
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only
              rw [Nat.sub_add_cancel hpos_m]
              exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
            · dsimp only; omega
          · intro m₁ h₁ m₂ h₂ hEq
            have hp1 : 0 < ((blocks.take m₁).map List.length).sum :=
              hprefix_strict 0 m₁ (by have := (Finset.mem_Icc.mp h₁).1; omega)
                (by have := (Finset.mem_Icc.mp h₁).2; omega)
            have hp2 : 0 < ((blocks.take m₂).map List.length).sum :=
              hprefix_strict 0 m₂ (by have := (Finset.mem_Icc.mp h₂).1; omega)
                (by have := (Finset.mem_Icc.mp h₂).2; omega)
            have hval := congrArg Fin.val hEq; dsimp only at hval
            have hsum_eq : ((blocks.take m₁).map List.length).sum =
                ((blocks.take m₂).map List.length).sum := by omega
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact (ne_of_lt (hprefix_strict m₁ m₂ hlt
                (by have := (Finset.mem_Icc.mp h₂).2; omega))) hsum_eq
            · exact (ne_of_gt (hprefix_strict m₂ m₁ hgt
                (by have := (Finset.mem_Icc.mp h₁).2; omega))) hsum_eq
          · intro s hs
            obtain ⟨hs_sp, hs_lt⟩ := Finset.mem_filter.mp hs
            obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs_sp).2
            have hmlt := Finset.mem_range.mp hm
            have hm_ge1 : 1 ≤ m := by
              by_contra h0; have : m = 0 := by omega
              subst this; simp at hm_eq
            have hm_lei : m ≤ i := by
              by_contra hgt
              have : ((blocks.take (i + 1)).map List.length).sum ≤
                  ((blocks.take m).map List.length).sum := by
                rcases Nat.eq_or_lt_of_le (show i + 1 ≤ m by omega) with rfl | hlt
                · exact le_rfl
                · exact (hprefix_strict (i + 1) m hlt hmlt.le).le
              omega
            refine ⟨m, Finset.mem_Icc.mpr ⟨hm_ge1, hm_lei⟩, Fin.ext ?_⟩
            dsimp only; omega
        rw [hbij]; simp
      · exact getElem_flatten_of_between blocks hi hlo hhi (hflat_len ▸ j.2)
    have hex_block : ∀ j : Fin v, ∃ (i : ℕ) (hi : i < blocks.length),
        ((blocks.take i).map List.length).sum ≤ j.1 ∧
        j.1 < ((blocks.take (i + 1)).map List.length).sum := fun j ↦ by
      have htot : ((blocks.take blocks.length).map List.length).sum = v := by
        rw [List.take_length, ← List.length_flatten]; exact hflat_len
      have hex : ∃ m : ℕ, j.1 < ((blocks.take m).map List.length).sum := ⟨blocks.length, by omega⟩
      let m := Nat.find hex
      have hm_lt : j.1 < ((blocks.take m).map List.length).sum := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hm_lt; simp at hm_lt
      have hm_le : m ≤ blocks.length := Nat.find_min' hex (by omega)
      have hprev : ((blocks.take (m - 1)).map List.length).sum ≤ j.1 := by
        by_contra hgt; exact Nat.find_min hex (show m - 1 < m by omega) (by omega)
      exact ⟨m - 1, by omega, hprev, by rwa [Nat.sub_add_cancel hm_pos]⟩
    have heα_AB : ∀ (x : Fin α.v) (hx : x ∈ α.U ∩ α.V),
        eα x = ⟨(eAB ⟨x, hx⟩).1, by omega⟩ := fun x hx ↦ by
      simp only [eα, Equiv.ofBijective_apply, hx, ↓reduceDIte]
    have heα_nab : ∀ (j : Fin v), eα (eNab j).1 = ⟨r + j.1, by omega⟩ := fun j ↦ by
      have hnot : (eNab j).1 ∉ α.U ∩ α.V := (Finset.mem_sdiff.mp (eNab j).2).2
      simp only [eα, Equiv.ofBijective_apply, hnot, ↓reduceDIte]
      apply Fin.ext; dsimp only; congr 1
      have hsub : (⟨(eNab j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ : α.nonABVerts) =
          eNab j := Subtype.ext rfl
      exact congrArg Fin.val (by rw [hsub, Equiv.symm_apply_apply])
    -- Prove ONCE that `decodeBasicShape` on `r` matches `(α.U, α.V, α.E)` under `eα`!
    obtain ⟨hblk_U0, hblk_V0, hblk_K0⟩ :=
      getElem_four_blocks bU bV listU listV listK (if rem.Nonempty then [listRem] else [])
    have hdec_base := decodeBasicShape_eq hp hvα heα hkα rfl bU bV rfl rfl compEquiv aVert wVert
      ha_mem hw_mem hattach_eq blocks hblocks_ne hflat_nodup hflat_len hblk_U0 hblk_V0 hblk_K0
      eAB eNab (fun _ ↦ rfl) eα heα_AB heα_nab splits attach (fun _ ↦ rfl) edgeEquiv edgesCode
      (fun i ↦ Classical.choose_spec (hedge_ex i)) hprefix_strict hblock_idx hex_block
    have htr : ∀ (r' : ℕ) (hrr : r' = r),
        let dec := decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
          r' bU bV splits attach edgesCode
        let e' : Fin α.v ≃ Fin (r' + v) := eα.trans (finCongr (by rw [hrr]))
        α.U.map e'.toEmbedding = dec.1 ∧
        α.V.map e'.toEmbedding = dec.2.1 ∧
        α.E.map (mapNonDiagEdge e'.toEmbedding) = dec.2.2 := by
      rintro _ rfl
      have hfinr : eα.trans (finCongr rfl) = eα := by ext x; rfl
      simpa only [hfinr] using hdec_base
    refine ⟨(rCode, (bU, bV), splits, attach, edgesCode), ?_⟩
    dsimp only
    exact ⟨eα.trans (finCongr (by rw [hr_rec])),
      (htr _ hr_rec).1, (htr _ hr_rec).2.1, (htr _ hr_rec).2.2⟩
  let enc : {α // α ∈ 𝒮} → Code := fun ⟨α, hα⟩ ↦ Classical.choose (henc α hα)
  have henc_inj : Function.Injective enc := fun ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ hEq ↦ by
    apply Subtype.ext
    apply hnoniso α₁ h₁ α₂ h₂
    obtain ⟨e₁, hU₁, hV₁, hE₁⟩ := Classical.choose_spec (henc α₁ h₁)
    obtain ⟨e₂, hU₂, hV₂, hE₂⟩ := Classical.choose_spec (henc α₂ h₂)
    have hiso : ∀ {x y : Code} (_ : x = y)
        (f₁ : Fin α₁.v ≃ Fin ((if k = 0 then x.1.1 else x.1.1 + 1) + v))
        (f₂ : Fin α₂.v ≃ Fin ((if k = 0 then y.1.1 else y.1.1 + 1) + v)),
        α₁.U.map f₁.toEmbedding =
          (decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
            (if k = 0 then x.1.1 else x.1.1 + 1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1 →
        α₁.V.map f₁.toEmbedding =
          (decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
            (if k = 0 then x.1.1 else x.1.1 + 1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.1 →
        α₁.E.map (mapNonDiagEdge f₁.toEmbedding) =
          (decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
            (if k = 0 then x.1.1 else x.1.1 + 1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.2 →
        α₂.U.map f₂.toEmbedding =
          (decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
            (if k = 0 then y.1.1 else y.1.1 + 1) y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2.1 y.2.2.2.2).1 →
        α₂.V.map f₂.toEmbedding =
          (decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
            (if k = 0 then y.1.1 else y.1.1 + 1) y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2.1 y.2.2.2.2).2.1 →
        α₂.E.map (mapNonDiagEdge f₂.toEmbedding) =
          (decodeBasicShape (D_SoS := D_SoS) (v := v) (e := e) (k := k)
            (if k = 0 then y.1.1 else y.1.1 + 1) y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2.1 y.2.2.2.2).2.2 →
        α₁.IsIso α₂ := by
      rintro c _ rfl f₁ f₂ h1U h1V h1E h2U h2V h2E
      let g : Fin α₁.v ≃ Fin α₂.v := f₁.trans f₂.symm
      have hc1 : g.toEmbedding = f₁.toEmbedding.trans f₂.symm.toEmbedding := by ext x; rfl
      have hc2 : f₂.toEmbedding.trans f₂.symm.toEmbedding = Function.Embedding.refl _ := by
        ext x; simp
      have hgU : α₁.U.map g.toEmbedding = α₂.U := by
        rw [hc1, ← Finset.map_map, h1U, ← h2U, Finset.map_map, hc2, Finset.map_refl]
      have hgV : α₁.V.map g.toEmbedding = α₂.V := by
        rw [hc1, ← Finset.map_map, h1V, ← h2V, Finset.map_map, hc2, Finset.map_refl]
      have hgE : α₁.E.map (mapNonDiagEdge g.toEmbedding) = α₂.E := by
        have hm1 : mapNonDiagEdge g.toEmbedding =
            mapNonDiagEdge f₂.symm.toEmbedding ∘ mapNonDiagEdge f₁.toEmbedding := by
          funext ed; rw [hc1]; exact mapNonDiagEdge_trans _ _ ed
        have hm2 : mapNonDiagEdge f₂.symm.toEmbedding ∘ mapNonDiagEdge f₂.toEmbedding = id := by
          funext ed; simp only [Function.comp_apply, id_eq, ← mapNonDiagEdge_trans, hc2,
            mapNonDiagEdge_refl]
        rw [hm1, ← Multiset.map_map, h1E, ← h2E, Multiset.map_map, hm2, Multiset.map_id]
      exact ⟨(hperm α₁ h₁).isoOfCoreEquiv (hperm α₂ h₂) g hgU hgV hgE⟩
    exact hiso hEq e₁ e₂ hU₁ hV₁ hE₁ hU₂ hV₂ hE₂
  calc 𝒮.card
      ≤ Fintype.card Code := by
        have := Fintype.card_le_of_injective enc henc_inj
        simp only [Fintype.card_coe] at this; exact this
    _ = 2 * D_SoS ^ (k + 1) * 2 ^ v * v ^ (2 * e) := hcard_code

end Papers.arxiv_2111_09250
