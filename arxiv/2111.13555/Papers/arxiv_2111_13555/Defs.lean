module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oksana Firman and Joachim Spoerhase, "Hypergraph Representation via Axis-Aligned Point-Subspace
Cover", arXiv:2111.13555 (v4), https://arxiv.org/abs/2111.13555 (DOI: 10.46298/dmtcs.11676).
Original paper copyright (c) 2021 Oksana Firman and Joachim Spoerhase, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Foundations for Axis-Aligned Point-Subspace Cover Hypergraph Representations

Foundational definitions for hypergraph representations via axis-aligned point-subspace covers from
Oksana Firman and Joachim Spoerhase, *Hypergraph Representation via Axis-Aligned Point-Subspace
Cover* (`arXiv:2111.13555v4`, `dmtcs-poin-line-covering.tex`, Sections 1–3).

## Main declarations

- `PartiteHypergraph`, `PartiteHypergraph.PartiteIso`, `HasNoIsolatedVertices`: prescribed-partition
  `ι`-partite hypergraphs, part-preserving isomorphisms, relabeling, and isolated-vertex absence.
- `CoordSubset`, `axisAlignedSubspace`, `permuteCoords`: `ℓ`-element coordinate subsets of `Fin d`,
  axis-aligned affine subspaces of `ℝ^d`, and coordinate permutations.
- `pointSubspaceEdge`, `pointSubspaceHypergraph`, `pointLineHypergraph`, `IsLabeledRepresentable`,
  `IsRepresentable`, `IsLineRepresentable`: point-subspace/line hypergraphs and representability.
- `IsVertexPath`, `IsEdgePath`, `PartiteHypergraph.coordCut`, `PartiteHypergraph.IsVertexSeparable`,
  `PartiteHypergraph.IsEdgeSeparable`, `PartiteHypergraph.IsLineVertexSeparable`,
  `PartiteHypergraph.IsLineEdgeSeparable`, `PartiteHypergraph.auxGraph`,
  `PartiteHypergraph.lineAuxGraph`: paths, separability, and auxiliary graphs `G_i`.

## Source correspondence

- Sec. 1 (`pointSubspaceHypergraph`, `pointLineHypergraph`, `IsLineRepresentable`): `G_P`.
- `\label{def:path}`, Sec. 2: `IsVertexPath`, `IsEdgePath`.
- `\label{def:e-sep}`, Sec. 2: `PartiteHypergraph.AreLineVerticesSeparable`,
  `PartiteHypergraph.IsLineVertexSeparable`, `PartiteHypergraph.AreLineEdgesSeparable`,
  `PartiteHypergraph.IsLineEdgeSeparable`.
- `\label{def:graph-G_i}`, Sec. 2: `PartiteHypergraph.lineAuxGraph`.
- `\label{def:e-sep-general}`, `\label{def:graph-G_i-general}`, Sec. 3:
  `PartiteHypergraph.coordCut`, `PartiteHypergraph.AreVerticesSeparable`,
  `PartiteHypergraph.IsVertexSeparable`, `PartiteHypergraph.AreEdgesSeparable`,
  `PartiteHypergraph.IsEdgeSeparable`, `PartiteHypergraph.auxGraph`,
  `IsLabeledRepresentable`, `IsRepresentable`.
-/

@[expose] public section

open scoped Hypergraph

namespace Papers.arxiv_2111_13555

section PartiteHypergraphs

variable {ι ι' ι'' V V₁ V₂ V₃ : Type*}

/-- A prescribed-partition `ι`-partite hypergraph on `V`: an underlying `Hypergraph V` with an
`ι`-indexed family of pairwise disjoint parts covering `V(toHypergraph)` such that every hyperedge
meets each part in a unique vertex. -/
@[ext]
structure PartiteHypergraph (ι : Type*) (V : Type*) where
  /-- The underlying set-based hypergraph. -/
  toHypergraph : Hypergraph V
  /-- The prescribed `ι`-indexed vertex partition. -/
  part : ι → Set V
  /-- Distinct vertex parts are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint part)
  /-- The union of all parts equals the vertex set of `toHypergraph`. -/
  iUnion_part : ⋃ i, part i = V(toHypergraph)
  /-- Every hyperedge meets each part in a unique vertex. -/
  edge_unique_mem : ∀ e ∈ E(toHypergraph), ∀ i : ι, ∃! v : V, v ∈ e ∧ v ∈ part i

namespace PartiteHypergraph

/-- Every part `H.part i` is a subset of `V(H.toHypergraph)`. -/
theorem part_subset_vertexSet (H : PartiteHypergraph ι V) (i : ι) :
    H.part i ⊆ V(H.toHypergraph) := by
  rw [← H.iUnion_part]; exact Set.subset_iUnion H.part i

/-- The unique part index `i : ι` containing a vertex `v ∈ V(H.toHypergraph)`. -/
noncomputable def partOf (H : PartiteHypergraph ι V) {v : V} (hv : v ∈ V(H.toHypergraph)) : ι :=
  (Set.mem_iUnion.mp (H.iUnion_part ▸ hv)).choose
lemma partOf_def (H : PartiteHypergraph ι V) {v : V} (hv : v ∈ V(H.toHypergraph)) :
    H.partOf hv = (Set.mem_iUnion.mp (H.iUnion_part ▸ hv)).choose := rfl
/-- A vertex `v ∈ V(H.toHypergraph)` belongs to `H.part (H.partOf hv)`. -/
@[simp] theorem partOf_mem (H : PartiteHypergraph ι V) {v : V} (hv : v ∈ V(H.toHypergraph)) :
    v ∈ H.part (H.partOf hv) := (Set.mem_iUnion.mp (H.iUnion_part ▸ hv)).choose_spec
/-- If `v ∈ H.part i`, then `H.partOf hv = i`. -/
theorem partOf_eq_of_mem_part {H : PartiteHypergraph ι V} {v : V} {i : ι}
    (hv : v ∈ V(H.toHypergraph)) (hvi : v ∈ H.part i) : H.partOf hv = i := by
  by_contra hne; exact Set.disjoint_left.mp (H.pairwiseDisjoint hne) (H.partOf_mem hv) hvi
@[simp] theorem partOf_eq_iff {H : PartiteHypergraph ι V} {v : V} (hv : v ∈ V(H.toHypergraph))
    {i : ι} : H.partOf hv = i ↔ v ∈ H.part i :=
  ⟨fun h ↦ h ▸ H.partOf_mem hv, H.partOf_eq_of_mem_part hv⟩

/-- The unique vertex of a hyperedge `e ∈ E(H.toHypergraph)` belonging to part `H.part i`. -/
noncomputable def edgeVert (H : PartiteHypergraph ι V) {e : Set V}
    (he : e ∈ E(H.toHypergraph)) (i : ι) : V := (H.edge_unique_mem e he i).choose
lemma edgeVert_def (H : PartiteHypergraph ι V) {e : Set V} (he : e ∈ E(H.toHypergraph)) (i : ι) :
    H.edgeVert he i = (H.edge_unique_mem e he i).choose := rfl
@[simp] theorem edgeVert_mem_edge (H : PartiteHypergraph ι V) {e : Set V}
    (he : e ∈ E(H.toHypergraph)) (i : ι) : H.edgeVert he i ∈ e :=
  ((H.edge_unique_mem e he i).choose_spec.1).1
@[simp] theorem edgeVert_mem_part (H : PartiteHypergraph ι V) {e : Set V}
    (he : e ∈ E(H.toHypergraph)) (i : ι) : H.edgeVert he i ∈ H.part i :=
  ((H.edge_unique_mem e he i).choose_spec.1).2
@[simp] theorem edgeVert_mem_vertexSet (H : PartiteHypergraph ι V) {e : Set V}
    (he : e ∈ E(H.toHypergraph)) (i : ι) : H.edgeVert he i ∈ V(H.toHypergraph) :=
  H.toHypergraph.mem_vertexSet_of_mem_edgeSet he (H.edgeVert_mem_edge he i)
/-- Any vertex `v ∈ e ∩ H.part i` equals `H.edgeVert he i`. -/
theorem edgeVert_eq_of_mem {H : PartiteHypergraph ι V} {e : Set V} (he : e ∈ E(H.toHypergraph))
    {i : ι} {v : V} (hve : v ∈ e) (hvi : v ∈ H.part i) : H.edgeVert he i = v :=
  ((H.edge_unique_mem e he i).choose_spec.2 v ⟨hve, hvi⟩).symm
/-- Characterization of `H.edgeVert he i = v` as `v ∈ e ∧ v ∈ H.part i`. -/
theorem edgeVert_eq_iff {H : PartiteHypergraph ι V} {e : Set V} (he : e ∈ E(H.toHypergraph))
    {i : ι} {v : V} : H.edgeVert he i = v ↔ v ∈ e ∧ v ∈ H.part i :=
  ⟨fun h ↦ h ▸ ⟨H.edgeVert_mem_edge he i, H.edgeVert_mem_part he i⟩,
    fun ⟨hve, hvi⟩ ↦ H.edgeVert_eq_of_mem he hve hvi⟩
/-- `H.edgeVert he` is injective as a function of the part index `i : ι`. -/
theorem edgeVert_injective (H : PartiteHypergraph ι V) {e : Set V} (he : e ∈ E(H.toHypergraph)) :
    Function.Injective (H.edgeVert he) := by
  intro i j hij; by_contra hne
  exact Set.disjoint_left.mp (H.pairwiseDisjoint hne)
    (H.edgeVert_mem_part he i) (hij ▸ H.edgeVert_mem_part he j)
/-- A vertex `v` belongs to `e ∈ E(H.toHypergraph)` iff `v = H.edgeVert he i` for some `i : ι`. -/
theorem mem_edge_iff_exists_edgeVert {H : PartiteHypergraph ι V} {e : Set V}
    (he : e ∈ E(H.toHypergraph)) {v : V} : v ∈ e ↔ ∃ i : ι, H.edgeVert he i = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ H.edgeVert_mem_edge he i⟩
  have hvV := H.toHypergraph.mem_vertexSet_of_mem_edgeSet he hv
  exact ⟨H.partOf hvV, H.edgeVert_eq_of_mem he hv (H.partOf_mem hvV)⟩
/-- Every hyperedge `e ∈ E(H.toHypergraph)` is the range of `H.edgeVert he`. -/
theorem edge_eq_range_edgeVert {H : PartiteHypergraph ι V} {e : Set V}
    (he : e ∈ E(H.toHypergraph)) : e = Set.range (H.edgeVert he) := by
  ext v; simp [mem_edge_iff_exists_edgeVert he]

/-- The underlying hypergraph of `H : PartiteHypergraph ι V` with `[Fintype ι]` is
`(Fintype.card ι)`-partite. -/
theorem toHypergraph_isPartite [Fintype ι] (H : PartiteHypergraph ι V) :
    H.toHypergraph.IsPartite (Fintype.card ι) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun j ↦ H.part (e.symm j), fun _ _ hij ↦ H.pairwiseDisjoint (e.symm.injective.ne hij),
    ?_, fun edge hedge j ↦ H.edge_unique_mem edge hedge (e.symm j)⟩
  rw [e.symm.surjective.iUnion_comp H.part, H.iUnion_part]

/-- The underlying hypergraph of `H : PartiteHypergraph ι V` with `[Fintype ι]` is
`(Fintype.card ι)`-uniform. -/
theorem toHypergraph_isUniform [Fintype ι] (H : PartiteHypergraph ι V) :
    H.toHypergraph.IsUniform (Fintype.card ι) := H.toHypergraph_isPartite.isUniform

/-- A part-preserving isomorphism between prescribed-partition `ι`-partite hypergraphs `H₁` and
`H₂`. -/
@[ext]
structure PartiteIso (H₁ : PartiteHypergraph ι V₁) (H₂ : PartiteHypergraph ι V₂) where
  /-- The underlying hypergraph isomorphism. -/
  toIso : H₁.toHypergraph.Iso H₂.toHypergraph
  /-- The vertex bijection preserves each part `i : ι`. -/
  mem_part_iff : ∀ (i : ι) (v : V(H₁.toHypergraph)),
    (v : V₁) ∈ H₁.part i ↔ (toIso.toEquiv v : V₂) ∈ H₂.part i

namespace PartiteIso
/-- The identity part-preserving isomorphism on `H`. -/
def refl (H : PartiteHypergraph ι V) : PartiteIso H H :=
  ⟨Hypergraph.Iso.refl H.toHypergraph, fun _ _ ↦ Iff.rfl⟩
@[simp] theorem refl_toIso (H : PartiteHypergraph ι V) :
    (refl H).toIso = Hypergraph.Iso.refl H.toHypergraph := rfl
/-- The inverse of a part-preserving isomorphism `φ : PartiteIso H₁ H₂`. -/
def symm {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    (φ : PartiteIso H₁ H₂) : PartiteIso H₂ H₁ :=
  ⟨φ.toIso.symm, fun i w ↦ by simpa using (φ.mem_part_iff i (φ.toIso.toEquiv.symm w)).symm⟩
@[simp] theorem symm_toIso {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    (φ : PartiteIso H₁ H₂) : φ.symm.toIso = φ.toIso.symm := rfl
@[simp] theorem symm_symm {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    (φ : PartiteIso H₁ H₂) : φ.symm.symm = φ := by ext x; rfl
/-- Composition of part-preserving isomorphisms `φ` and `ψ`. -/
def trans {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    {H₃ : PartiteHypergraph ι V₃} (φ : PartiteIso H₁ H₂) (ψ : PartiteIso H₂ H₃) :
    PartiteIso H₁ H₃ :=
  ⟨φ.toIso.trans ψ.toIso,
    fun i v ↦ (φ.mem_part_iff i v).trans (ψ.mem_part_iff i (φ.toIso.toEquiv v))⟩
@[simp] theorem trans_toIso {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    {H₃ : PartiteHypergraph ι V₃} (φ : PartiteIso H₁ H₂) (ψ : PartiteIso H₂ H₃) :
    (φ.trans ψ).toIso = φ.toIso.trans ψ.toIso := rfl
/-- A part-preserving isomorphism maps `H₁.edgeVert he i` to `H₂.edgeVert` of the image edge. -/
theorem map_edgeVert {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    (φ : PartiteIso H₁ H₂) {e : Set V₁} (he : e ∈ E(H₁.toHypergraph)) (i : ι) :
    (φ.toIso.toEquiv ⟨H₁.edgeVert he i, H₁.edgeVert_mem_vertexSet he i⟩ : V₂) =
      H₂.edgeVert (φ.toIso.mapSet_mem_edgeSet he) i :=
  (H₂.edgeVert_eq_of_mem (φ.toIso.mapSet_mem_edgeSet he)
    (φ.toIso.apply_mem_mapSet_iff.mpr (H₁.edgeVert_mem_edge he i))
    ((φ.mem_part_iff i ⟨H₁.edgeVert he i, H₁.edgeVert_mem_vertexSet he i⟩).mp
      (H₁.edgeVert_mem_part he i))).symm
/-- A part-preserving isomorphism preserves `partOf`. -/
@[simp] theorem partOf_map {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    (φ : PartiteIso H₁ H₂) (v : V(H₁.toHypergraph)) :
    H₂.partOf (φ.toIso.toEquiv v).2 = H₁.partOf v.2 :=
  (H₂.partOf_eq_iff _).mpr ((φ.mem_part_iff (H₁.partOf v.2) v).mp (H₁.partOf_mem v.2))
end PartiteIso

/-- Relabels the part indices of a `PartiteHypergraph ι V` along an equivalence `e : ι ≃ ι'`. -/
def relabel (H : PartiteHypergraph ι V) (e : ι ≃ ι') : PartiteHypergraph ι' V where
  toHypergraph := H.toHypergraph
  part i' := H.part (e.symm i')
  pairwiseDisjoint _ _ hij := H.pairwiseDisjoint (e.symm.injective.ne hij)
  iUnion_part := by rw [e.symm.surjective.iUnion_comp H.part, H.iUnion_part]
  edge_unique_mem edge hedge i' := H.edge_unique_mem edge hedge (e.symm i')
lemma relabel_def (H : PartiteHypergraph ι V) (e : ι ≃ ι') :
    H.relabel e = ⟨H.toHypergraph, fun i' ↦ H.part (e.symm i'),
      fun _ _ hij ↦ H.pairwiseDisjoint (e.symm.injective.ne hij),
      by rw [e.symm.surjective.iUnion_comp H.part, H.iUnion_part],
      fun edge hedge i' ↦ H.edge_unique_mem edge hedge (e.symm i')⟩ := rfl
@[simp] theorem relabel_toHypergraph (H : PartiteHypergraph ι V) (e : ι ≃ ι') :
    (H.relabel e).toHypergraph = H.toHypergraph := rfl
@[simp] theorem relabel_part (H : PartiteHypergraph ι V) (e : ι ≃ ι') (i' : ι') :
    (H.relabel e).part i' = H.part (e.symm i') := rfl
@[simp] theorem relabel_relabel (H : PartiteHypergraph ι V) (e₁ : ι ≃ ι') (e₂ : ι' ≃ ι'') :
    (H.relabel e₁).relabel e₂ = H.relabel (e₁.trans e₂) := rfl
@[simp] theorem relabel_refl (H : PartiteHypergraph ι V) : H.relabel (Equiv.refl ι) = H := rfl
theorem relabel_symm_relabel (H : PartiteHypergraph ι V) (e : ι ≃ ι') :
    (H.relabel e).relabel e.symm = H := by ext <;> simp
@[simp] theorem partOf_relabel (H : PartiteHypergraph ι V) (e : ι ≃ ι') {v : V}
    (hv : v ∈ V((H.relabel e).toHypergraph)) : (H.relabel e).partOf hv = e (H.partOf hv) := by
  rw [partOf_eq_iff, relabel_part, e.symm_apply_apply]; exact H.partOf_mem hv
@[simp] theorem edgeVert_relabel (H : PartiteHypergraph ι V) (e : ι ≃ ι') {edge : Set V}
    (hedge : edge ∈ E((H.relabel e).toHypergraph)) (i' : ι') :
    (H.relabel e).edgeVert hedge i' = H.edgeVert hedge (e.symm i') :=
  ((H.relabel e).edgeVert_eq_of_mem hedge (H.edgeVert_mem_edge hedge _)
    (H.edgeVert_mem_part hedge _)).symm
/-- Relabeling both sides of a `PartiteIso` along `e : ι ≃ ι'` yields a `PartiteIso`. -/
def PartiteIso.relabel {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    (φ : PartiteIso H₁ H₂) (e : ι ≃ ι') : PartiteIso (H₁.relabel e) (H₂.relabel e) :=
  ⟨φ.toIso, fun i' v ↦ φ.mem_part_iff (e.symm i') v⟩

end PartiteHypergraph

/-- A hypergraph `H` has no isolated vertices if every `v ∈ V(H)` belongs to some `e ∈ E(H)`. -/
def HasNoIsolatedVertices (H : Hypergraph V) : Prop := ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e
lemma hasNoIsolatedVertices_def (H : Hypergraph V) :
    HasNoIsolatedVertices H ↔ ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e := Iff.rfl
@[simp, grind =] theorem hasNoIsolatedVertices_iff_sUnion_eq (H : Hypergraph V) :
    HasNoIsolatedVertices H ↔ ⋃₀ E(H) = V(H) := by
  rw [hasNoIsolatedVertices_def]
  refine ⟨fun h ↦ Set.ext fun v ↦ ⟨fun ⟨e, he, hv⟩ ↦ H.mem_vertexSet_of_mem_edgeSet he hv,
    fun hv ↦ h v hv⟩, fun h v hv ↦ Set.mem_sUnion.mp (h ▸ hv)⟩
/-- A hypergraph has no isolated vertices iff no vertex in `V(H)` satisfies `H.IsIsolated`. -/
theorem hasNoIsolatedVertices_iff_not_isIsolated (H : Hypergraph V) :
    HasNoIsolatedVertices H ↔ ∀ v ∈ V(H), ¬H.IsIsolated v := by
  rw [hasNoIsolatedVertices_iff_sUnion_eq,
    Hypergraph.sUnion_edgeSet_eq_vertexSet_iff_all_vertex_not_isolated]

end PartiteHypergraphs

section AxisAlignedSubspaces

/-- The type of `ℓ`-element coordinate subsets of `Fin d`. -/
abbrev CoordSubset (d ℓ : ℕ) : Type := {I : Finset (Fin d) // I.card = ℓ}
/-- There are `Nat.choose d ℓ` many `ℓ`-element coordinate subsets of `Fin d`. -/
theorem card_coordSubset (d ℓ : ℕ) : Fintype.card (CoordSubset d ℓ) = Nat.choose d ℓ := by
  simp

/-- The axis-aligned affine subspace of `Fin d → ℝ` through `p` whose free coordinates are `I`,
i.e., `{q : Fin d → ℝ | ∀ j ∉ I, q j = p j}`. -/
def axisAlignedSubspace {d : ℕ} (I : Finset (Fin d)) (p : Fin d → ℝ) :
    AffineSubspace ℝ (Fin d → ℝ) where
  carrier := {q : Fin d → ℝ | ∀ j ∉ I, q j = p j}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ j hj := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
    change c * (p₁ j - p₂ j) + p₃ j = p j; rw [hp₁ j hj, hp₂ j hj, hp₃ j hj]; ring
lemma axisAlignedSubspace_def {d : ℕ} (I : Finset (Fin d)) (p : Fin d → ℝ) :
    (axisAlignedSubspace I p : Set (Fin d → ℝ)) = {q : Fin d → ℝ | ∀ j ∉ I, q j = p j} := rfl
@[simp, grind =] theorem mem_axisAlignedSubspace_iff {d : ℕ} {I : Finset (Fin d)}
    {p q : Fin d → ℝ} : q ∈ axisAlignedSubspace I p ↔ ∀ j ∉ I, q j = p j := Iff.rfl
/-- The base point `p` belongs to `axisAlignedSubspace I p`. -/
theorem self_mem_axisAlignedSubspace {d : ℕ} (I : Finset (Fin d)) (p : Fin d → ℝ) :
    p ∈ axisAlignedSubspace I p := fun _ _ ↦ rfl
/-- Every `axisAlignedSubspace I p` is nonempty. -/
theorem axisAlignedSubspace_nonempty {d : ℕ} (I : Finset (Fin d)) (p : Fin d → ℝ) :
    (axisAlignedSubspace I p : Set (Fin d → ℝ)).Nonempty := ⟨p, self_mem_axisAlignedSubspace I p⟩
@[simp, grind =] theorem mem_direction_axisAlignedSubspace_iff {d : ℕ} {I : Finset (Fin d)}
    {p v : Fin d → ℝ} : v ∈ (axisAlignedSubspace I p).direction ↔ ∀ j ∉ I, v j = 0 := by
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (self_mem_axisAlignedSubspace I p)]
  simp only [mem_axisAlignedSubspace_iff, vadd_eq_add, Pi.add_apply]
  exact forall₂_congr fun _ _ ↦ add_eq_right
/-- The direction of `axisAlignedSubspace I p` has dimension `I.card`. -/
@[simp] theorem finrank_direction_axisAlignedSubspace {d : ℕ} (I : Finset (Fin d))
    (p : Fin d → ℝ) : Module.finrank ℝ (axisAlignedSubspace I p).direction = I.card := by
  classical
  let e : (axisAlignedSubspace I p).direction ≃ₗ[ℝ] (I → ℝ) :=
    { toFun := fun v j ↦ v.1 j.1
      invFun := fun f ↦ ⟨fun j ↦ if hj : j ∈ I then f ⟨j, hj⟩ else 0,
        mem_direction_axisAlignedSubspace_iff.mpr fun j hj ↦ by simp [hj]⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j ∈ I <;> simp [hj, mem_direction_axisAlignedSubspace_iff.mp v.2 j]
      right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
/-- Two axis-aligned subspaces `axisAlignedSubspace I p` and `axisAlignedSubspace J q` are equal
iff `I = J` and `p` and `q` agree outside `I`. -/
theorem axisAlignedSubspace_eq_iff {d : ℕ} {I J : Finset (Fin d)} {p q : Fin d → ℝ} :
    axisAlignedSubspace I p = axisAlignedSubspace J q ↔ I = J ∧ ∀ j ∉ I, p j = q j := by
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, h⟩ ↦ ?_⟩
  · have hdir := congrArg AffineSubspace.direction heq
    have hIJ : I = J := by
      classical
      ext j
      have hj := SetLike.ext_iff.mp hdir (Pi.single j (1 : ℝ))
      simp only [mem_direction_axisAlignedSubspace_iff] at hj
      have hmem : ∀ (K : Finset (Fin d)),
          (∀ k ∉ K, (Pi.single j (1 : ℝ) : Fin d → ℝ) k = 0) ↔ j ∈ K := fun K ↦
        ⟨fun h ↦ by_contra fun hjK ↦
          one_ne_zero (by have h1 := h j hjK; rwa [Pi.single_eq_same] at h1),
         fun hjK k hkK ↦ Pi.single_eq_of_ne (fun hkj ↦ hkK (by subst hkj; exact hjK)) 1⟩
      rwa [hmem I, hmem J] at hj
    exact ⟨hIJ, fun j hj ↦
      (mem_axisAlignedSubspace_iff.mp (heq ▸ self_mem_axisAlignedSubspace I p)) j (hIJ ▸ hj)⟩
  · ext x; simp only [mem_axisAlignedSubspace_iff]; exact forall₂_congr fun j hj ↦ by rw [h j hj]
/-- If `p` and `q` agree outside `I`, then `axisAlignedSubspace I p = axisAlignedSubspace I q`. -/
theorem axisAlignedSubspace_eq_of_eq_on {d : ℕ} {I : Finset (Fin d)} {p q : Fin d → ℝ}
    (h : ∀ j ∉ I, p j = q j) : axisAlignedSubspace I p = axisAlignedSubspace I q :=
  axisAlignedSubspace_eq_iff.mpr ⟨rfl, h⟩
/-- Any point `q ∈ axisAlignedSubspace I p` satisfies
`axisAlignedSubspace I q = axisAlignedSubspace I p`. -/
theorem axisAlignedSubspace_eq_of_mem {d : ℕ} {I : Finset (Fin d)} {p q : Fin d → ℝ}
    (hq : q ∈ axisAlignedSubspace I p) : axisAlignedSubspace I q = axisAlignedSubspace I p :=
  axisAlignedSubspace_eq_of_eq_on (mem_axisAlignedSubspace_iff.mp hq)
/-- Coordinate permutation on `Fin d → ℝ` induced by `σ : Equiv.Perm (Fin d)`, sending `j` to
`σ j`. -/
def permuteCoords {d : ℕ} (σ : Equiv.Perm (Fin d)) (p : Fin d → ℝ) : Fin d → ℝ := p ∘ σ.symm
lemma permuteCoords_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (p : Fin d → ℝ) :
    permuteCoords σ p = p ∘ σ.symm := rfl
@[simp] theorem permuteCoords_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (p : Fin d → ℝ) (j : Fin d) :
    permuteCoords σ p j = p (σ.symm j) := rfl
theorem permuteCoords_apply_self {d : ℕ} (σ : Equiv.Perm (Fin d)) (p : Fin d → ℝ)
    (j : Fin d) : permuteCoords σ p (σ j) = p j := by simp
@[simp] theorem permuteCoords_one {d : ℕ} (p : Fin d → ℝ) :
    permuteCoords (1 : Equiv.Perm (Fin d)) p = p := rfl
@[simp] theorem permuteCoords_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (p : Fin d → ℝ) :
    permuteCoords (σ * τ) p = permuteCoords σ (permuteCoords τ p) := rfl
@[simp] theorem permuteCoords_symm_permuteCoords {d : ℕ} (σ : Equiv.Perm (Fin d))
    (p : Fin d → ℝ) : permuteCoords σ.symm (permuteCoords σ p) = p := by ext j; simp
@[simp] theorem permuteCoords_permuteCoords_symm {d : ℕ} (σ : Equiv.Perm (Fin d))
    (p : Fin d → ℝ) : permuteCoords σ (permuteCoords σ.symm p) = p := by ext j; simp
/-- `permuteCoords σ` is injective for every `σ : Equiv.Perm (Fin d)`. -/
theorem permuteCoords_injective {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Function.Injective (permuteCoords σ) :=
  Function.LeftInverse.injective (permuteCoords_symm_permuteCoords σ)
/-- Coordinate permutation on `Fin d → ℝ` bundled as an affine equivalence. -/
def permuteCoordsAffineEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) where
  toFun := permuteCoords σ
  invFun := permuteCoords σ.symm
  left_inv := permuteCoords_symm_permuteCoords σ
  right_inv := permuteCoords_permuteCoords_symm σ
  linear := ⟨⟨⟨permuteCoords σ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    permuteCoords σ.symm, permuteCoords_symm_permuteCoords σ, permuteCoords_permuteCoords_symm σ⟩
  map_vadd' _ _ := rfl
@[simp] theorem permuteCoordsAffineEquiv_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (p : Fin d → ℝ) : permuteCoordsAffineEquiv σ p = permuteCoords σ p := rfl
/-- Coordinate permutations preserve membership in axis-aligned subspaces with mapped sets. -/
theorem permuteCoords_mem_axisAlignedSubspace_iff {d : ℕ} (σ : Equiv.Perm (Fin d))
    (I : Finset (Fin d)) (p q : Fin d → ℝ) :
    permuteCoords σ q ∈ axisAlignedSubspace (I.map σ.toEmbedding) (permuteCoords σ p) ↔
      q ∈ axisAlignedSubspace I p := by
  simp only [mem_axisAlignedSubspace_iff, Finset.mem_map, Equiv.coe_toEmbedding, not_exists,
    not_and, permuteCoords_apply]
  refine ⟨fun h j hj ↦ ?_, fun h j' hj' ↦ ?_⟩
  · simpa using h (σ j) fun k hk heq ↦ hj (σ.injective heq ▸ hk)
  · exact h (σ.symm j') fun hk ↦ hj' (σ.symm j') hk (σ.apply_symm_apply j')
/-- Coordinate permutations map `axisAlignedSubspace I p` to
`axisAlignedSubspace (I.map σ.toEmbedding) (permuteCoords σ p)`. -/
@[simp] theorem axisAlignedSubspace_map_permuteCoordsAffineEquiv {d : ℕ} (σ : Equiv.Perm (Fin d))
    (I : Finset (Fin d)) (p : Fin d → ℝ) :
    (axisAlignedSubspace I p).map (permuteCoordsAffineEquiv σ).toAffineMap =
      axisAlignedSubspace (I.map σ.toEmbedding) (permuteCoords σ p) := by
  ext q
  simp only [AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap, permuteCoordsAffineEquiv_apply]
  refine ⟨fun ⟨r, hr, hrq⟩ ↦ hrq ▸ (permuteCoords_mem_axisAlignedSubspace_iff σ I p r).mpr hr,
    fun hq ↦ ⟨permuteCoords σ.symm q, ?_, by simp⟩⟩
  have hmem : permuteCoords σ (permuteCoords σ.symm q) ∈
      axisAlignedSubspace (I.map σ.toEmbedding) (permuteCoords σ p) := by simpa using hq
  exact (permuteCoords_mem_axisAlignedSubspace_iff σ I p (permuteCoords σ.symm q)).mp hmem
/-- Applying `permuteCoordsAffineEquiv σ` then `σ.symm` fixes every affine subspace. -/
@[simp] theorem affineSubspace_map_permuteCoords_symm {d : ℕ} (σ : Equiv.Perm (Fin d))
    (S : AffineSubspace ℝ (Fin d → ℝ)) :
    (S.map (permuteCoordsAffineEquiv σ).toAffineMap).map
      (permuteCoordsAffineEquiv σ.symm).toAffineMap = S := by
  rw [AffineSubspace.map_map]; convert S.map_id; ext x; simp
/-- The bijection on `CoordSubset d ℓ` induced by `σ : Equiv.Perm (Fin d)`. -/
def permuteCoordSubset {d ℓ : ℕ} (σ : Equiv.Perm (Fin d)) :
    CoordSubset d ℓ ≃ CoordSubset d ℓ where
  toFun I := ⟨I.1.map σ.toEmbedding, by simp [I.2]⟩
  invFun I := ⟨I.1.map σ.symm.toEmbedding, by simp [I.2]⟩
  left_inv I := Subtype.ext <| by ext j; simp
  right_inv I := Subtype.ext <| by ext j; simp
@[simp] theorem permuteCoordSubset_apply_coe {d ℓ : ℕ} (σ : Equiv.Perm (Fin d))
    (I : CoordSubset d ℓ) : (permuteCoordSubset σ I).1 = I.1.map σ.toEmbedding := rfl
@[simp] theorem permuteCoordSubset_symm_apply_coe {d ℓ : ℕ} (σ : Equiv.Perm (Fin d))
    (I : CoordSubset d ℓ) : ((permuteCoordSubset σ).symm I).1 = I.1.map σ.symm.toEmbedding := rfl

end AxisAlignedSubspaces

section PointSubspaceRepresentations

/-- The hyperedge associated with a point `p : Fin d → ℝ`, consisting of all axis-aligned
`ℓ`-subspaces containing `p`. -/
def pointSubspaceEdge (d ℓ : ℕ) (p : Fin d → ℝ) : Set (AffineSubspace ℝ (Fin d → ℝ)) :=
  Set.range (fun I : CoordSubset d ℓ ↦ axisAlignedSubspace I.1 p)
lemma pointSubspaceEdge_def (d ℓ : ℕ) (p : Fin d → ℝ) :
    pointSubspaceEdge d ℓ p = Set.range (fun I : CoordSubset d ℓ ↦ axisAlignedSubspace I.1 p) := rfl
@[simp, grind =] theorem mem_pointSubspaceEdge_iff {d ℓ : ℕ} {p : Fin d → ℝ}
    {S : AffineSubspace ℝ (Fin d → ℝ)} :
    S ∈ pointSubspaceEdge d ℓ p ↔ ∃ I : CoordSubset d ℓ, axisAlignedSubspace I.1 p = S := Iff.rfl
/-- When `ℓ < d`, distinct points `p ≠ q` in `ℝ^d` determine distinct hyperedges. -/
theorem pointSubspaceEdge_injective {d ℓ : ℕ} (hℓ : ℓ < d) :
    Function.Injective (pointSubspaceEdge d ℓ) := by
  intro p q hpq; ext j
  have hcard : ℓ ≤ (Finset.univ.erase j : Finset (Fin d)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hcard
  have hjI : j ∉ I := fun hj ↦ (Finset.mem_erase.mp (hIsub hj)).1 rfl
  have hmem : axisAlignedSubspace I p ∈ pointSubspaceEdge d ℓ q := by
    rw [← hpq]; exact ⟨⟨I, hIcard⟩, rfl⟩
  obtain ⟨I', hI'eq⟩ := mem_pointSubspaceEdge_iff.mp hmem
  obtain ⟨rfl, hagree⟩ := axisAlignedSubspace_eq_iff.mp hI'eq
  exact (hagree j hjI).symm

/-- The `CoordSubset d ℓ`-partite hypergraph generated by a finite point set
`P : Finset (Fin d → ℝ)` covered by axis-aligned `ℓ`-subspaces. -/
def pointSubspaceHypergraph (d ℓ : ℕ) (P : Finset (Fin d → ℝ)) :
    PartiteHypergraph (CoordSubset d ℓ) (AffineSubspace ℝ (Fin d → ℝ)) where
  toHypergraph :=
    { vertexSet := ⋃ I : CoordSubset d ℓ, {S | ∃ p ∈ P, S = axisAlignedSubspace I.1 p}
      edgeSet := (pointSubspaceEdge d ℓ) '' (P : Set (Fin d → ℝ))
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨p, hp, rfl⟩ S ⟨I, rfl⟩; exact Set.mem_iUnion.mpr ⟨I, p, hp, rfl⟩ }
  part I := {S | ∃ p ∈ P, S = axisAlignedSubspace I.1 p}
  pairwiseDisjoint := by
    rintro I J hne; rw [Function.onFun, Set.disjoint_left]
    rintro S ⟨p, _, rfl⟩ ⟨q, _, hEq⟩
    exact hne (Subtype.ext (axisAlignedSubspace_eq_iff.mp hEq).1)
  iUnion_part := rfl
  edge_unique_mem := by
    rintro _ ⟨p, hp, rfl⟩ I
    refine ⟨axisAlignedSubspace I.1 p, ⟨⟨I, rfl⟩, ⟨p, hp, rfl⟩⟩, ?_⟩
    rintro S ⟨⟨I', hI'⟩, ⟨q, -, hq⟩⟩
    obtain ⟨hII', -⟩ := axisAlignedSubspace_eq_iff.mp (hI'.trans hq)
    rw [← hI', Subtype.ext hII']

@[simp, grind =] theorem pointSubspaceHypergraph_mem_part_iff {d ℓ : ℕ} {P : Finset (Fin d → ℝ)}
    {I : CoordSubset d ℓ} {S : AffineSubspace ℝ (Fin d → ℝ)} :
    S ∈ (pointSubspaceHypergraph d ℓ P).part I ↔ ∃ p ∈ P, S = axisAlignedSubspace I.1 p :=
  Iff.rfl
@[simp, grind =] theorem pointSubspaceHypergraph_mem_edgeSet_iff {d ℓ : ℕ}
    {P : Finset (Fin d → ℝ)} {e : Set (AffineSubspace ℝ (Fin d → ℝ))} :
    e ∈ E((pointSubspaceHypergraph d ℓ P).toHypergraph) ↔
      ∃ p ∈ P, e = pointSubspaceEdge d ℓ p := by
  change e ∈ (pointSubspaceEdge d ℓ) '' (P : Set (Fin d → ℝ)) ↔ _
  simp only [Set.mem_image, Finset.mem_coe]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ eq_comm
@[simp, grind =] theorem pointSubspaceHypergraph_mem_vertexSet_iff {d ℓ : ℕ}
    {P : Finset (Fin d → ℝ)} {S : AffineSubspace ℝ (Fin d → ℝ)} :
    S ∈ V((pointSubspaceHypergraph d ℓ P).toHypergraph) ↔
      ∃ I : CoordSubset d ℓ, ∃ p ∈ P, S = axisAlignedSubspace I.1 p := by
  rw [← (pointSubspaceHypergraph d ℓ P).iUnion_part, Set.mem_iUnion]; rfl
/-- `pointSubspaceHypergraph d ℓ P` has a finite vertex set. -/
theorem pointSubspaceHypergraph_finite_vertexSet (d ℓ : ℕ) (P : Finset (Fin d → ℝ)) :
    V((pointSubspaceHypergraph d ℓ P).toHypergraph).Finite := by
  rw [← (pointSubspaceHypergraph d ℓ P).iUnion_part]
  exact Set.finite_iUnion fun I ↦ (P.finite_toSet.image (axisAlignedSubspace I.1)).subset
    fun _ ⟨p, hp, hS⟩ ↦ ⟨p, hp, hS.symm⟩
/-- `pointSubspaceHypergraph d ℓ P` has a finite edge set. -/
theorem pointSubspaceHypergraph_finite_edgeSet (d ℓ : ℕ) (P : Finset (Fin d → ℝ)) :
    E((pointSubspaceHypergraph d ℓ P).toHypergraph).Finite :=
  P.finite_toSet.image (pointSubspaceEdge d ℓ)
/-- `pointSubspaceHypergraph d ℓ P` has no isolated vertices. -/
theorem pointSubspaceHypergraph_noIsolatedVertices (d ℓ : ℕ) (P : Finset (Fin d → ℝ)) :
    HasNoIsolatedVertices (pointSubspaceHypergraph d ℓ P).toHypergraph := by
  intro S hS; obtain ⟨I, p, hp, rfl⟩ := pointSubspaceHypergraph_mem_vertexSet_iff.mp hS
  exact ⟨pointSubspaceEdge d ℓ p, pointSubspaceHypergraph_mem_edgeSet_iff.mpr ⟨p, hp, rfl⟩,
    ⟨I, rfl⟩⟩

/-- The vertex-set bijection between `pointSubspaceHypergraph d ℓ P` and
`pointSubspaceHypergraph d ℓ (P.image (permuteCoords σ))` induced by `σ`. -/
noncomputable def permuteSubspaceVertexEquiv {d ℓ : ℕ} (σ : Equiv.Perm (Fin d))
    (P : Finset (Fin d → ℝ)) :
    V((pointSubspaceHypergraph d ℓ P).toHypergraph) ≃
      V((pointSubspaceHypergraph d ℓ (P.image (permuteCoords σ))).toHypergraph) where
  toFun S := ⟨S.1.map (permuteCoordsAffineEquiv σ).toAffineMap, by
    obtain ⟨I, q, hq, hS⟩ := pointSubspaceHypergraph_mem_vertexSet_iff.mp S.2
    rw [hS, axisAlignedSubspace_map_permuteCoordsAffineEquiv]
    exact pointSubspaceHypergraph_mem_vertexSet_iff.mpr
      ⟨permuteCoordSubset σ I, permuteCoords σ q, Finset.mem_image_of_mem _ hq, rfl⟩⟩
  invFun T := ⟨T.1.map (permuteCoordsAffineEquiv σ.symm).toAffineMap, by
    obtain ⟨I, q, hq, hT⟩ := pointSubspaceHypergraph_mem_vertexSet_iff.mp T.2
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    rw [hT, axisAlignedSubspace_map_permuteCoordsAffineEquiv, permuteCoords_symm_permuteCoords]
    exact pointSubspaceHypergraph_mem_vertexSet_iff.mpr
      ⟨(permuteCoordSubset σ).symm I, r, hr, by simp⟩⟩
  left_inv S := Subtype.ext (affineSubspace_map_permuteCoords_symm σ S.1)
  right_inv T := Subtype.ext (by simpa using affineSubspace_map_permuteCoords_symm σ.symm T.1)

private theorem mapSet_permuteSubspaceVertexEquiv {d ℓ : ℕ} (σ : Equiv.Perm (Fin d))
    (P : Finset (Fin d → ℝ)) {p : Fin d → ℝ} (hp : p ∈ P) :
    Hypergraph.mapSet (permuteSubspaceVertexEquiv (ℓ := ℓ) σ P) (pointSubspaceEdge d ℓ p) =
      pointSubspaceEdge d ℓ (permuteCoords σ p) := by
  ext T; rw [Hypergraph.mem_mapSet_iff]; constructor
  · rintro ⟨S, hS, rfl⟩; obtain ⟨I, hI⟩ := mem_pointSubspaceEdge_iff.mp hS
    exact ⟨permuteCoordSubset σ I, by
      simp [permuteSubspaceVertexEquiv, ← hI, axisAlignedSubspace_map_permuteCoordsAffineEquiv]⟩
  · rintro ⟨I, rfl⟩
    refine ⟨⟨axisAlignedSubspace ((permuteCoordSubset σ).symm I).1 p,
      pointSubspaceHypergraph_mem_vertexSet_iff.mpr ⟨_, p, hp, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
    simp only [permuteSubspaceVertexEquiv, Equiv.coe_fn_mk,
      axisAlignedSubspace_map_permuteCoordsAffineEquiv, permuteCoordSubset_symm_apply_coe]
    have hI : (I.1.map σ.symm.toEmbedding).map σ.toEmbedding = I.1 := by ext j; simp
    rw [hI]

/-- Hypergraph isomorphism between `pointSubspaceHypergraph d ℓ P` and
`pointSubspaceHypergraph d ℓ (P.image (permuteCoords σ))` induced by `σ`. -/
noncomputable def permuteSubspaceHypergraphIso (d ℓ : ℕ) (P : Finset (Fin d → ℝ))
    (σ : Equiv.Perm (Fin d)) :
    (pointSubspaceHypergraph d ℓ P).toHypergraph.Iso
      (pointSubspaceHypergraph d ℓ (P.image (permuteCoords σ))).toHypergraph :=
  Hypergraph.Iso.ofBijectiveEdges (permuteSubspaceVertexEquiv (ℓ := ℓ) σ P)
    (fun _ hedge ↦ by
      obtain ⟨p, hp, rfl⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp hedge
      rw [mapSet_permuteSubspaceVertexEquiv (ℓ := ℓ) σ P hp]
      exact pointSubspaceHypergraph_mem_edgeSet_iff.mpr
        ⟨permuteCoords σ p, Finset.mem_image_of_mem _ hp, rfl⟩)
    (fun _ hedge ↦ by
      obtain ⟨q, hq, rfl⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp hedge
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rw [← mapSet_permuteSubspaceVertexEquiv (ℓ := ℓ) σ P hp,
        Hypergraph.mapSet_symm_mapSet (permuteSubspaceVertexEquiv (ℓ := ℓ) σ P)
          ((pointSubspaceHypergraph d ℓ P).toHypergraph.subset_vertexSet_of_mem_edgeSet
            (pointSubspaceHypergraph_mem_edgeSet_iff.mpr ⟨p, hp, rfl⟩))]
      exact pointSubspaceHypergraph_mem_edgeSet_iff.mpr ⟨p, hp, rfl⟩)

/-- Coordinate permutations induce a part-preserving isomorphism between
`(pointSubspaceHypergraph d ℓ P).relabel (permuteCoordSubset σ)` and
`pointSubspaceHypergraph d ℓ (P.image (permuteCoords σ))`. -/
noncomputable def pointSubspaceHypergraph.permuteCoordsIso (d ℓ : ℕ) (P : Finset (Fin d → ℝ))
    (σ : Equiv.Perm (Fin d)) :
    ((pointSubspaceHypergraph d ℓ P).relabel (permuteCoordSubset σ)).PartiteIso
      (pointSubspaceHypergraph d ℓ (P.image (permuteCoords σ))) where
  toIso := permuteSubspaceHypergraphIso d ℓ P σ
  mem_part_iff := fun I S ↦ by
    change S.1 ∈ (pointSubspaceHypergraph d ℓ P).part ((permuteCoordSubset σ).symm I) ↔
      S.1.map (permuteCoordsAffineEquiv σ).toAffineMap ∈
        (pointSubspaceHypergraph d ℓ (P.image (permuteCoords σ))).part I
    simp only [pointSubspaceHypergraph_mem_part_iff]
    constructor
    · rintro ⟨p, hp, hS⟩; refine ⟨permuteCoords σ p, Finset.mem_image_of_mem _ hp, ?_⟩
      rw [hS, axisAlignedSubspace_map_permuteCoordsAffineEquiv, permuteCoordSubset_symm_apply_coe]
      have hI : (I.1.map σ.symm.toEmbedding).map σ.toEmbedding = I.1 := by ext j; simp
      rw [hI]
    · rintro ⟨q, hq, hS⟩; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, hp, ?_⟩
      rw [← affineSubspace_map_permuteCoords_symm σ S.1, hS,
        axisAlignedSubspace_map_permuteCoordsAffineEquiv, permuteCoords_symm_permuteCoords,
        permuteCoordSubset_symm_apply_coe]

/-- A `CoordSubset d ℓ`-partite hypergraph `H` is *labeled `(d, ℓ)`-representable* if it is
part-preservingly isomorphic to `pointSubspaceHypergraph d ℓ P` for some
`P : Finset (Fin d → ℝ)`. -/
def IsLabeledRepresentable (d ℓ : ℕ) {V : Type*}
    (H : PartiteHypergraph (CoordSubset d ℓ) V) : Prop :=
  ∃ P : Finset (Fin d → ℝ), Nonempty (H.PartiteIso (pointSubspaceHypergraph d ℓ P))
lemma isLabeledRepresentable_def (d ℓ : ℕ) {V : Type*}
    (H : PartiteHypergraph (CoordSubset d ℓ) V) :
    IsLabeledRepresentable d ℓ H ↔
      ∃ P : Finset (Fin d → ℝ), Nonempty (H.PartiteIso (pointSubspaceHypergraph d ℓ P)) := Iff.rfl
/-- A prescribed-partition `ι`-partite hypergraph `H` is *`(d, ℓ)`-representable* if there exists
`e : ι ≃ CoordSubset d ℓ` such that `H.relabel e` is labeled `(d, ℓ)`-representable. -/
def IsRepresentable (d ℓ : ℕ) {ι V : Type*} (H : PartiteHypergraph ι V) : Prop :=
  ∃ e : ι ≃ CoordSubset d ℓ, IsLabeledRepresentable d ℓ (H.relabel e)
lemma isRepresentable_def (d ℓ : ℕ) {ι V : Type*} (H : PartiteHypergraph ι V) :
    IsRepresentable d ℓ H ↔
      ∃ e : ι ≃ CoordSubset d ℓ, IsLabeledRepresentable d ℓ (H.relabel e) := Iff.rfl
/-- Canonical equivalence between `Fin k` and `CoordSubset k 1` sending `i` to `{i}`. -/
noncomputable def coordSubsetOneEquiv (k : ℕ) : Fin k ≃ CoordSubset k 1 where
  toFun i := ⟨{i}, Finset.card_singleton i⟩
  invFun I := (Finset.card_eq_one.mp I.2).choose
  left_inv i := (Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec).symm
  right_inv I := Subtype.ext (Finset.card_eq_one.mp I.2).choose_spec.symm
@[simp] theorem coordSubsetOneEquiv_apply (k : ℕ) (i : Fin k) :
    coordSubsetOneEquiv k i = ⟨{i}, Finset.card_singleton i⟩ := rfl
@[simp] theorem coordSubsetOneEquiv_symm_apply_singleton (k : ℕ) (i : Fin k) :
    (coordSubsetOneEquiv k).symm ⟨{i}, Finset.card_singleton i⟩ = i :=
  (coordSubsetOneEquiv k).left_inv i
theorem coordSubsetOneEquiv_symm_apply_mem (k : ℕ) (I : CoordSubset k 1) :
    (coordSubsetOneEquiv k).symm I ∈ I.1 := by
  have h : I.1 = {(coordSubsetOneEquiv k).symm I} :=
    congrArg Subtype.val ((coordSubsetOneEquiv k).apply_symm_apply I).symm
  rw [h, Finset.mem_singleton]
@[simp] theorem mem_val_coordSubsetOneEquiv_iff {k : ℕ} {i : Fin k} {I : CoordSubset k 1} :
    i ∈ I.1 ↔ (coordSubsetOneEquiv k).symm I = i := by
  have h : I.1 = {(coordSubsetOneEquiv k).symm I} :=
    congrArg Subtype.val ((coordSubsetOneEquiv k).apply_symm_apply I).symm
  rw [h, Finset.mem_singleton, eq_comm]
/-- The `Fin k`-partite hypergraph generated by `P : Finset (Fin k → ℝ)` covered by axis-parallel
lines. -/
noncomputable def pointLineHypergraph (k : ℕ) (P : Finset (Fin k → ℝ)) :
    PartiteHypergraph (Fin k) (AffineSubspace ℝ (Fin k → ℝ)) :=
  (pointSubspaceHypergraph k 1 P).relabel (coordSubsetOneEquiv k).symm
lemma pointLineHypergraph_def (k : ℕ) (P : Finset (Fin k → ℝ)) :
    pointLineHypergraph k P =
      (pointSubspaceHypergraph k 1 P).relabel (coordSubsetOneEquiv k).symm := rfl
@[simp] theorem pointLineHypergraph_mem_part_iff {k : ℕ} {P : Finset (Fin k → ℝ)} {i : Fin k}
    {S : AffineSubspace ℝ (Fin k → ℝ)} :
    S ∈ (pointLineHypergraph k P).part i ↔ ∃ p ∈ P, S = axisAlignedSubspace {i} p := by
  simp [pointLineHypergraph_def]
@[simp] theorem pointLineHypergraph_mem_edgeSet_iff {k : ℕ} {P : Finset (Fin k → ℝ)}
    {e : Set (AffineSubspace ℝ (Fin k → ℝ))} :
    e ∈ E((pointLineHypergraph k P).toHypergraph) ↔ ∃ p ∈ P, e = pointSubspaceEdge k 1 p := by
  simp [pointLineHypergraph_def]
@[simp] theorem pointLineHypergraph_mem_vertexSet_iff {k : ℕ} {P : Finset (Fin k → ℝ)}
    {S : AffineSubspace ℝ (Fin k → ℝ)} :
    S ∈ V((pointLineHypergraph k P).toHypergraph) ↔
      ∃ i : Fin k, ∃ p ∈ P, S = axisAlignedSubspace {i} p := by
  rw [pointLineHypergraph_def, PartiteHypergraph.relabel_toHypergraph,
    pointSubspaceHypergraph_mem_vertexSet_iff]
  exact (coordSubsetOneEquiv k).symm.exists_congr_left
/-- A `Fin k`-partite hypergraph `H` is *line-representable* if it is part-preservingly
isomorphic to `pointLineHypergraph k P` for some `P : Finset (Fin k → ℝ)`. -/
def IsLineRepresentable (k : ℕ) {V : Type*} (H : PartiteHypergraph (Fin k) V) : Prop :=
  ∃ P : Finset (Fin k → ℝ), Nonempty (H.PartiteIso (pointLineHypergraph k P))
lemma isLineRepresentable_def (k : ℕ) {V : Type*} (H : PartiteHypergraph (Fin k) V) :
    IsLineRepresentable k H ↔
      ∃ P : Finset (Fin k → ℝ), Nonempty (H.PartiteIso (pointLineHypergraph k P)) := Iff.rfl
/-- Line representability of `H` is equivalent to labeled `(k, 1)`-representability of
`H.relabel (coordSubsetOneEquiv k)`. -/
theorem isLineRepresentable_iff_isLabeledRepresentable_relabel {k : ℕ} {V : Type*}
    (H : PartiteHypergraph (Fin k) V) :
    IsLineRepresentable k H ↔
      IsLabeledRepresentable k 1 (H.relabel (coordSubsetOneEquiv k)) := by
  refine ⟨fun ⟨P, ⟨φ⟩⟩ ↦ ⟨P, ⟨?_⟩⟩, fun ⟨P, ⟨φ⟩⟩ ↦ ⟨P, ⟨?_⟩⟩⟩
  · have hψ := φ.relabel (coordSubsetOneEquiv k)
    rwa [pointLineHypergraph_def, PartiteHypergraph.relabel_relabel,
      Equiv.symm_trans_self, PartiteHypergraph.relabel_refl] at hψ
  · have hψ := φ.relabel (coordSubsetOneEquiv k).symm
    rwa [PartiteHypergraph.relabel_symm_relabel] at hψ
/-- Line representability of a `Fin k`-partite hypergraph `H` is equivalent to general
`(k, 1)`-representability of `H`. -/
theorem isLineRepresentable_iff_isRepresentable {k : ℕ} {V : Type*}
    (H : PartiteHypergraph (Fin k) V) : IsLineRepresentable k H ↔ IsRepresentable k 1 H := by
  refine ⟨fun h ↦ ⟨coordSubsetOneEquiv k,
    (isLineRepresentable_iff_isLabeledRepresentable_relabel H).mp h⟩, ?_⟩
  rintro ⟨e, P, ⟨φ⟩⟩
  let σ : Equiv.Perm (Fin k) := (coordSubsetOneEquiv k).trans e.symm
  have hperm : (permuteCoordSubset σ).trans (coordSubsetOneEquiv k).symm = e.symm :=
    Equiv.ext fun I ↦ by
      have hI := congrArg Subtype.val ((coordSubsetOneEquiv k).apply_symm_apply I).symm
      have h1 : permuteCoordSubset σ I =
          coordSubsetOneEquiv k (σ ((coordSubsetOneEquiv k).symm I)) := by
        apply Subtype.ext
        rw [permuteCoordSubset_apply_coe, hI, coordSubsetOneEquiv_apply, Finset.map_singleton]; rfl
      simp only [Equiv.trans_apply, h1, Equiv.symm_apply_apply]
      change e.symm (coordSubsetOneEquiv k ((coordSubsetOneEquiv k).symm I)) = e.symm I
      rw [Equiv.apply_symm_apply]
  have ψ₁ : H.PartiteIso ((pointSubspaceHypergraph k 1 P).relabel e.symm) := by
    rw [(PartiteHypergraph.relabel_symm_relabel H e).symm]; exact φ.relabel e.symm
  have ψ₂ := (pointSubspaceHypergraph.permuteCoordsIso k 1 P σ).relabel (coordSubsetOneEquiv k).symm
  rw [PartiteHypergraph.relabel_relabel, hperm] at ψ₂
  exact ⟨P.image (permuteCoords σ), ⟨ψ₁.trans ψ₂⟩⟩

end PointSubspaceRepresentations

section PathsSeparabilityAndAuxGraphs

variable {V : Type*}

/-- An `s`--`t` vertex path in `H` is a nonempty list `L` starting at `s`, ending at `t`, with
`s, t ∈ V(H)`, such that consecutive vertices are adjacent in `H`. -/
def IsVertexPath (H : Hypergraph V) (s t : V) (L : List V) : Prop :=
  ∃ hne : L ≠ [], L.head hne = s ∧ L.getLast hne = t ∧ s ∈ V(H) ∧ t ∈ V(H) ∧ L.IsChain H.Adj
lemma isVertexPath_def (H : Hypergraph V) (s t : V) (L : List V) :
    IsVertexPath H s t L ↔ ∃ hne : L ≠ [],
      L.head hne = s ∧ L.getLast hne = t ∧ s ∈ V(H) ∧ t ∈ V(H) ∧ L.IsChain H.Adj := Iff.rfl
/-- Every vertex appearing in an `IsVertexPath` belongs to `V(H)`. -/
theorem IsVertexPath.mem_vertexSet {H : Hypergraph V} {s t : V} {L : List V}
    (h : IsVertexPath H s t L) : ∀ w ∈ L, w ∈ V(H) := by
  induction L generalizing s with
  | nil => exact absurd rfl h.1
  | cons a l ih =>
    obtain ⟨hne, hhead, hlast, hsV, htV, hchain⟩ := h
    rw [List.head_cons] at hhead
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · rw [hhead]; exact hsV
    · cases l with
      | nil => simp at hw
      | cons b l' =>
        obtain ⟨e, he, -, hb⟩ := (List.isChain_cons_cons.mp hchain).1
        exact ih ⟨List.cons_ne_nil b l', rfl, hlast, H.mem_vertexSet_of_mem_edgeSet he hb,
          htV, (List.isChain_cons_cons.mp hchain).2⟩ w hw
/-- The single-vertex path `[s]` is an `s`--`s` vertex path whenever `s ∈ V(H)`. -/
theorem IsVertexPath.single {H : Hypergraph V} {s : V} (hs : s ∈ V(H)) : IsVertexPath H s s [s] :=
  ⟨List.cons_ne_nil s [], rfl, rfl, hs, hs, List.IsChain.singleton s⟩
/-- Prepending `s` to a `u`--`t` vertex path when `H.Adj s u` yields an `s`--`t` vertex path. -/
theorem IsVertexPath.cons {H : Hypergraph V} {s u t : V} {L : List V} (hadj : H.Adj s u)
    (h : IsVertexPath H u t L) : IsVertexPath H s t (s :: L) := by
  obtain ⟨hne, hhead, hlast, -, htV, hchain⟩ := h
  have hsV : s ∈ V(H) := let ⟨e, he, hs, _⟩ := hadj; H.mem_vertexSet_of_mem_edgeSet he hs
  exact ⟨List.cons_ne_nil s L, rfl, by simpa [List.getLast_cons hne] using hlast, hsV, htV,
    List.IsChain.cons_of_ne_nil hne hchain (hhead ▸ hadj)⟩
/-- Concatenating an `s`--`u` vertex path `L₁` with `L₂.tail` for a `u`--`t` path `L₂` yields an
`s`--`t` vertex path. -/
theorem IsVertexPath.append_tail {H : Hypergraph V} {s u t : V} {L₁ L₂ : List V}
    (h₁ : IsVertexPath H s u L₁) (h₂ : IsVertexPath H u t L₂) :
    IsVertexPath H s t (L₁ ++ L₂.tail) := by
  obtain ⟨hne₁, hhead₁, hlast₁, hsV, -, hchain₁⟩ := h₁
  obtain ⟨hne₂, hhead₂, hlast₂, -, htV, hchain₂⟩ := h₂
  cases L₂ with
  | nil => exact (hne₂ rfl).elim
  | cons a L₂' =>
    have ha : a = u := hhead₂
    have hne : L₁ ++ L₂' ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ L₂'
    refine ⟨hne, ?_, ?_, hsV, htV, ?_⟩
    · change (L₁ ++ L₂').head hne = s; rw [List.head_append_of_ne_nil hne₁, hhead₁]
    · change (L₁ ++ L₂').getLast hne = t
      by_cases hL₂' : L₂' = []
      · subst hL₂'; simpa [hlast₁, ha] using hlast₂
      · rw [List.getLast_append_of_ne_nil _ hL₂']; simpa [List.getLast_cons hL₂'] using hlast₂
    · refine hchain₁.append hchain₂.tail fun x hx y hy ↦ ?_
      have hx_eq : L₁.getLast hne₁ = x := by
        simpa [List.getLast?_eq_some_getLast hne₁] using hx
      rw [← hx_eq, hlast₁, ← ha]; exact hchain₂.rel_head? hy
/-- Reversing an `s`--`t` vertex path yields a `t`--`s` vertex path. -/
theorem IsVertexPath.reverse {H : Hypergraph V} {s t : V} {L : List V}
    (h : IsVertexPath H s t L) : IsVertexPath H t s L.reverse := by
  obtain ⟨hne, hhead, hlast, hsV, htV, hchain⟩ := h
  refine ⟨by simpa using hne, by simpa [List.head_reverse] using hlast,
    by simpa [List.getLast_reverse] using hhead, htV, hsV,
    List.isChain_reverse.mpr (hchain.imp fun _ _ hadj ↦ hadj.symm)⟩
/-- There exists an `s`--`t` vertex path in `H` if and only if `H.VertReachable s t`. -/
theorem exists_isVertexPath_iff_vertReachable {H : Hypergraph V} {s t : V} :
    (∃ L, IsVertexPath H s t L) ↔ H.VertReachable s t := by
  constructor
  · rintro ⟨L, h⟩
    induction L generalizing s with
    | nil => exact absurd rfl h.1
    | cons x l ih =>
      obtain ⟨hne, hhead, hlast, hsV, htV, hchain⟩ := h
      cases l with
      | nil =>
        have h1 : x = s := hhead; have h2 : x = t := hlast
        rw [← h1, h2] at hsV; rw [← h1, h2]; exact Hypergraph.VertReachable.refl hsV
      | cons y l' =>
        have hxy : H.Adj x y := (List.isChain_cons_cons.mp hchain).1
        have hyV : y ∈ V(H) := let ⟨e, he, _, hy⟩ := hxy; H.mem_vertexSet_of_mem_edgeSet he hy
        have hyt := ih ⟨List.cons_ne_nil y l', rfl, hlast, hyV, htV,
          (List.isChain_cons_cons.mp hchain).2⟩
        have h1 : x = s := hhead; rw [← h1]; exact (Hypergraph.VertReachable.of_adj hxy).trans hyt
  · rintro ⟨hsV, htV, hrel⟩
    obtain ⟨l, hlchain, hllast⟩ := List.exists_isChain_cons_of_relationReflTransGen hrel
    exact ⟨s :: l, List.cons_ne_nil s l, rfl, hllast, hsV, htV, hlchain⟩

/-- An `e`--`e'` edge path in `H` is a vertex path from some `v ∈ e` to some `v' ∈ e'`, where
`e, e' ∈ E(H)`. -/
def IsEdgePath (H : Hypergraph V) (e e' : Set V) (L : List V) : Prop :=
  e ∈ E(H) ∧ e' ∈ E(H) ∧ ∃ v ∈ e, ∃ v' ∈ e', IsVertexPath H v v' L
lemma isEdgePath_def (H : Hypergraph V) (e e' : Set V) (L : List V) :
    IsEdgePath H e e' L ↔
      e ∈ E(H) ∧ e' ∈ E(H) ∧ ∃ v ∈ e, ∃ v' ∈ e', IsVertexPath H v v' L := Iff.rfl
/-- Every vertex appearing in an `IsEdgePath` belongs to `V(H)`. -/
theorem IsEdgePath.mem_vertexSet {H : Hypergraph V} {e e' : Set V} {L : List V}
    (h : IsEdgePath H e e' L) : ∀ w ∈ L, w ∈ V(H) := by
  obtain ⟨_, _, _, _, _, _, hp⟩ := h; exact hp.mem_vertexSet
/-- Reversing an `e`--`e'` edge path yields an `e'`--`e` edge path. -/
theorem IsEdgePath.reverse {H : Hypergraph V} {e e' : Set V} {L : List V}
    (h : IsEdgePath H e e' L) : IsEdgePath H e' e L.reverse := by
  obtain ⟨he, he', v, hv, v', hv', hp⟩ := h; exact ⟨he', he, v', hv', v, hv, hp.reverse⟩

namespace PartiteHypergraph

section GeneralSeparability

variable {d ℓ : ℕ}

/-- The union of all vertex parts `H.part I` whose free coordinate set `I` contains `j : Fin d`. -/
def coordCut (H : PartiteHypergraph (CoordSubset d ℓ) V) (j : Fin d) : Set V :=
  ⋃ (I : CoordSubset d ℓ) (_ : j ∈ I.1), H.part I
lemma coordCut_def (H : PartiteHypergraph (CoordSubset d ℓ) V) (j : Fin d) :
    H.coordCut j = ⋃ (I : CoordSubset d ℓ) (_ : j ∈ I.1), H.part I := rfl
@[simp, grind =] theorem mem_coordCut_iff {H : PartiteHypergraph (CoordSubset d ℓ) V}
    {j : Fin d} {w : V} : w ∈ H.coordCut j ↔ ∃ I : CoordSubset d ℓ, j ∈ I.1 ∧ w ∈ H.part I := by
  simp [coordCut_def]
/-- Every coordinate cut `H.coordCut j` is contained in `V(H.toHypergraph)`. -/
theorem coordCut_subset_vertexSet (H : PartiteHypergraph (CoordSubset d ℓ) V) (j : Fin d) :
    H.coordCut j ⊆ V(H.toHypergraph) := by
  rintro w hw; obtain ⟨I, -, hwI⟩ := mem_coordCut_iff.mp hw; exact H.part_subset_vertexSet I hwI
/-- For `v ∈ V(H.toHypergraph)`, `v ∈ H.coordCut j` iff `j` lies in `(H.partOf hv).1`. -/
theorem mem_coordCut_iff_partOf {H : PartiteHypergraph (CoordSubset d ℓ) V} {j : Fin d}
    {v : V} (hv : v ∈ V(H.toHypergraph)) : v ∈ H.coordCut j ↔ j ∈ (H.partOf hv).1 := by
  rw [mem_coordCut_iff]
  refine ⟨fun ⟨I, hjI, hvI⟩ ↦ ?_, fun hj ↦ ⟨H.partOf hv, hj, H.partOf_mem hv⟩⟩
  rwa [H.partOf_eq_of_mem_part hv hvI]

/-- Two vertices `v, v'` from `H.part I` are *separable* if some `j ∉ I.1` hits every `v`--`v'`
vertex path via `H.coordCut j`. -/
def AreVerticesSeparable (H : PartiteHypergraph (CoordSubset d ℓ) V) (I : CoordSubset d ℓ)
    (v v' : V) : Prop :=
  ∃ j : Fin d, j ∉ I.1 ∧ ∀ L, IsVertexPath H.toHypergraph v v' L → ∃ w ∈ L, w ∈ H.coordCut j
lemma areVerticesSeparable_def (H : PartiteHypergraph (CoordSubset d ℓ) V) (I : CoordSubset d ℓ)
    (v v' : V) : H.AreVerticesSeparable I v v' ↔ ∃ j : Fin d, j ∉ I.1 ∧
      ∀ L, IsVertexPath H.toHypergraph v v' L → ∃ w ∈ L, w ∈ H.coordCut j := Iff.rfl
/-- `H` is *vertex-separable* if any two distinct vertices in the same part are separable. -/
def IsVertexSeparable (H : PartiteHypergraph (CoordSubset d ℓ) V) : Prop :=
  ∀ (I : CoordSubset d ℓ) (v v' : V),
    v ∈ H.part I → v' ∈ H.part I → v ≠ v' → H.AreVerticesSeparable I v v'
lemma isVertexSeparable_def (H : PartiteHypergraph (CoordSubset d ℓ) V) :
    H.IsVertexSeparable ↔ ∀ (I : CoordSubset d ℓ) (v v' : V),
      v ∈ H.part I → v' ∈ H.part I → v ≠ v' → H.AreVerticesSeparable I v v' := Iff.rfl
/-- Two hyperedges `e, e'` are *separable* if some `j : Fin d` hits every `e`--`e'` edge path via
`H.coordCut j`. -/
def AreEdgesSeparable (H : PartiteHypergraph (CoordSubset d ℓ) V) (e e' : Set V) : Prop :=
  ∃ j : Fin d, ∀ L, IsEdgePath H.toHypergraph e e' L → ∃ w ∈ L, w ∈ H.coordCut j
lemma areEdgesSeparable_def (H : PartiteHypergraph (CoordSubset d ℓ) V) (e e' : Set V) :
    H.AreEdgesSeparable e e' ↔
      ∃ j : Fin d, ∀ L, IsEdgePath H.toHypergraph e e' L → ∃ w ∈ L, w ∈ H.coordCut j := Iff.rfl
/-- `H` is *edge-separable* if any two distinct hyperedges in `E(H.toHypergraph)` are separable. -/
def IsEdgeSeparable (H : PartiteHypergraph (CoordSubset d ℓ) V) : Prop :=
  ∀ e ∈ E(H.toHypergraph), ∀ e' ∈ E(H.toHypergraph), e ≠ e' → H.AreEdgesSeparable e e'
lemma isEdgeSeparable_def (H : PartiteHypergraph (CoordSubset d ℓ) V) :
    H.IsEdgeSeparable ↔ ∀ e ∈ E(H.toHypergraph), ∀ e' ∈ E(H.toHypergraph), e ≠ e' →
      H.AreEdgesSeparable e e' := Iff.rfl
/-- The auxiliary simple graph `G_i` on `E(H.toHypergraph)` where distinct hyperedges `e ≠ e'` are
adjacent iff they share a vertex in a part `H.part I` with `i ∉ I.1`. -/
def auxGraph (H : PartiteHypergraph (CoordSubset d ℓ) V) (i : Fin d) :
    SimpleGraph E(H.toHypergraph) where
  Adj e e' := e ≠ e' ∧ ∃ I : CoordSubset d ℓ, i ∉ I.1 ∧ ∃ v ∈ H.part I, v ∈ e.1 ∧ v ∈ e'.1
  symm := ⟨fun _ _ ⟨hne, I, hi, v, hv, he, he'⟩ ↦ ⟨hne.symm, I, hi, v, hv, he', he⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
lemma auxGraph_def (H : PartiteHypergraph (CoordSubset d ℓ) V) (i : Fin d) :
    (H.auxGraph i).Adj = fun e e' ↦
      e ≠ e' ∧ ∃ I : CoordSubset d ℓ, i ∉ I.1 ∧ ∃ v ∈ H.part I, v ∈ e.1 ∧ v ∈ e'.1 := rfl
@[simp, grind =] theorem auxGraph_adj {H : PartiteHypergraph (CoordSubset d ℓ) V} {i : Fin d}
    {e e' : E(H.toHypergraph)} : (H.auxGraph i).Adj e e' ↔
      e ≠ e' ∧ ∃ I : CoordSubset d ℓ, i ∉ I.1 ∧ ∃ v ∈ H.part I, v ∈ e.1 ∧ v ∈ e'.1 := Iff.rfl

end GeneralSeparability

section LineSeparability

variable {k : ℕ}

/-- In a `Fin k`-partite hypergraph `H`, two vertices `v, v'` from `H.part i` are
*line-separable* if some part `j ≠ i` hits every `v`--`v'` vertex path. -/
def AreLineVerticesSeparable (H : PartiteHypergraph (Fin k) V) (i : Fin k) (v v' : V) : Prop :=
  ∃ j : Fin k, j ≠ i ∧ ∀ L, IsVertexPath H.toHypergraph v v' L → ∃ w ∈ L, w ∈ H.part j
lemma areLineVerticesSeparable_def (H : PartiteHypergraph (Fin k) V) (i : Fin k) (v v' : V) :
    H.AreLineVerticesSeparable i v v' ↔ ∃ j : Fin k, j ≠ i ∧
      ∀ L, IsVertexPath H.toHypergraph v v' L → ∃ w ∈ L, w ∈ H.part j := Iff.rfl
/-- A `Fin k`-partite hypergraph `H` is *line vertex-separable* if any two distinct vertices in the
same part are line-separable. -/
def IsLineVertexSeparable (H : PartiteHypergraph (Fin k) V) : Prop :=
  ∀ (i : Fin k) (v v' : V),
    v ∈ H.part i → v' ∈ H.part i → v ≠ v' → H.AreLineVerticesSeparable i v v'
lemma isLineVertexSeparable_def (H : PartiteHypergraph (Fin k) V) :
    H.IsLineVertexSeparable ↔ ∀ (i : Fin k) (v v' : V),
      v ∈ H.part i → v' ∈ H.part i → v ≠ v' → H.AreLineVerticesSeparable i v v' := Iff.rfl
/-- In a `Fin k`-partite hypergraph `H`, two hyperedges `e, e'` are *line-separable* if some part
`H.part j` hits every `e`--`e'` edge path. -/
def AreLineEdgesSeparable (H : PartiteHypergraph (Fin k) V) (e e' : Set V) : Prop :=
  ∃ j : Fin k, ∀ L, IsEdgePath H.toHypergraph e e' L → ∃ w ∈ L, w ∈ H.part j
lemma areLineEdgesSeparable_def (H : PartiteHypergraph (Fin k) V) (e e' : Set V) :
    H.AreLineEdgesSeparable e e' ↔
      ∃ j : Fin k, ∀ L, IsEdgePath H.toHypergraph e e' L → ∃ w ∈ L, w ∈ H.part j := Iff.rfl
/-- A `Fin k`-partite hypergraph `H` is *line edge-separable* if any two distinct hyperedges in
`E(H.toHypergraph)` are line-separable. -/
def IsLineEdgeSeparable (H : PartiteHypergraph (Fin k) V) : Prop :=
  ∀ e ∈ E(H.toHypergraph), ∀ e' ∈ E(H.toHypergraph), e ≠ e' → H.AreLineEdgesSeparable e e'
lemma isLineEdgeSeparable_def (H : PartiteHypergraph (Fin k) V) :
    H.IsLineEdgeSeparable ↔ ∀ e ∈ E(H.toHypergraph), ∀ e' ∈ E(H.toHypergraph), e ≠ e' →
      H.AreLineEdgesSeparable e e' := Iff.rfl

/-- Relabeling `H : PartiteHypergraph (Fin k) V` by `coordSubsetOneEquiv k` turns `coordCut j`
into `H.part j`. -/
@[simp] theorem coordCut_relabel_coordSubsetOneEquiv (H : PartiteHypergraph (Fin k) V) (j : Fin k) :
    (H.relabel (coordSubsetOneEquiv k)).coordCut j = H.part j := by
  ext w; simp only [mem_coordCut_iff, relabel_part, mem_val_coordSubsetOneEquiv_iff]
  exact ⟨fun ⟨I, hI, hw⟩ ↦ hI ▸ hw, fun hw ↦ ⟨coordSubsetOneEquiv k j, by simp, by simpa using hw⟩⟩
/-- Line vertex-separability agrees with general vertex-separability after relabeling. -/
theorem areLineVerticesSeparable_iff_areVerticesSeparable_relabel
    (H : PartiteHypergraph (Fin k) V) (i : Fin k) (v v' : V) :
    H.AreLineVerticesSeparable i v v' ↔
      (H.relabel (coordSubsetOneEquiv k)).AreVerticesSeparable (coordSubsetOneEquiv k i) v v' := by
  simp [areLineVerticesSeparable_def, areVerticesSeparable_def]
/-- Line vertex-separability of `H` is equivalent to vertex-separability of
`H.relabel (coordSubsetOneEquiv k)`. -/
theorem isLineVertexSeparable_iff_isVertexSeparable_relabel (H : PartiteHypergraph (Fin k) V) :
    H.IsLineVertexSeparable ↔ (H.relabel (coordSubsetOneEquiv k)).IsVertexSeparable := by
  rw [isLineVertexSeparable_def, isVertexSeparable_def]
  refine ⟨fun h I v v' hv hv' hne ↦ ?_, fun h i v v' hv hv' hne ↦ ?_⟩
  · have h' := h ((coordSubsetOneEquiv k).symm I) v v' hv hv' hne
    rw [areLineVerticesSeparable_iff_areVerticesSeparable_relabel] at h'; simpa using h'
  · rw [areLineVerticesSeparable_iff_areVerticesSeparable_relabel]
    exact h (coordSubsetOneEquiv k i) v v' (by simpa using hv) (by simpa using hv') hne
/-- Line edge-separability agrees with general edge-separability after relabeling. -/
theorem areLineEdgesSeparable_iff_areEdgesSeparable_relabel
    (H : PartiteHypergraph (Fin k) V) (e e' : Set V) :
    H.AreLineEdgesSeparable e e' ↔ (H.relabel (coordSubsetOneEquiv k)).AreEdgesSeparable e e' := by
  simp [areLineEdgesSeparable_def, areEdgesSeparable_def]
/-- Line edge-separability of `H` is equivalent to edge-separability of
`H.relabel (coordSubsetOneEquiv k)`. -/
theorem isLineEdgeSeparable_iff_isEdgeSeparable_relabel (H : PartiteHypergraph (Fin k) V) :
    H.IsLineEdgeSeparable ↔ (H.relabel (coordSubsetOneEquiv k)).IsEdgeSeparable := by
  simp [isLineEdgeSeparable_def, isEdgeSeparable_def,
    areLineEdgesSeparable_iff_areEdgesSeparable_relabel]

/-- The line-case auxiliary simple graph `G_i` on `E(H.toHypergraph)` where distinct hyperedges
`e ≠ e'` are adjacent iff they share a vertex in some part `H.part j` with `j ≠ i`. -/
def lineAuxGraph (H : PartiteHypergraph (Fin k) V) (i : Fin k) :
    SimpleGraph E(H.toHypergraph) where
  Adj e e' := e ≠ e' ∧ ∃ j : Fin k, j ≠ i ∧ ∃ v ∈ H.part j, v ∈ e.1 ∧ v ∈ e'.1
  symm := ⟨fun _ _ ⟨hne, j, hj, v, hv, he, he'⟩ ↦ ⟨hne.symm, j, hj, v, hv, he', he⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
lemma lineAuxGraph_def (H : PartiteHypergraph (Fin k) V) (i : Fin k) :
    (H.lineAuxGraph i).Adj = fun e e' ↦
      e ≠ e' ∧ ∃ j : Fin k, j ≠ i ∧ ∃ v ∈ H.part j, v ∈ e.1 ∧ v ∈ e'.1 := rfl
@[simp, grind =] theorem lineAuxGraph_adj {H : PartiteHypergraph (Fin k) V} {i : Fin k}
    {e e' : E(H.toHypergraph)} : (H.lineAuxGraph i).Adj e e' ↔
      e ≠ e' ∧ ∃ j : Fin k, j ≠ i ∧ ∃ v ∈ H.part j, v ∈ e.1 ∧ v ∈ e'.1 := Iff.rfl
/-- The line-case auxiliary graph `H.lineAuxGraph i` equals
`(H.relabel (coordSubsetOneEquiv k)).auxGraph i`. -/
theorem lineAuxGraph_eq_auxGraph_relabel (H : PartiteHypergraph (Fin k) V) (i : Fin k) :
    H.lineAuxGraph i = (H.relabel (coordSubsetOneEquiv k)).auxGraph i := by
  ext e e'
  rw [lineAuxGraph_adj, (auxGraph_adj (H := H.relabel (coordSubsetOneEquiv k)) (i := i)
    (e := e) (e' := e'))]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨j, hj, v, hv, he, he'⟩
    exact ⟨coordSubsetOneEquiv k j, by simp [hj.symm], v, by simpa using hv, he, he'⟩
  · rintro ⟨I, hI, v, hv, he, he'⟩
    exact ⟨(coordSubsetOneEquiv k).symm I, fun h ↦ hI (mem_val_coordSubsetOneEquiv_iff.mpr h),
      v, hv, he, he'⟩

end LineSeparability
end PartiteHypergraph
end PathsSeparabilityAndAuxGraphs
end Papers.arxiv_2111_13555
