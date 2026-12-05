module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2106_07042.Energy

import Papers.arxiv_2106_07042.NeverOdd

/-!
# Vertex and Edge Deletion in Hypergraphs and Adjacency Energy Variation Bounds

Formalizes Section 5 Part 1 ("Vertex and edge deletion": vertex deletion monotonicity and
single-edge deletion energy variation bounds) of Cardoso, Del-Vecchio, Portugal, and Trevisan,
*Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`), under standard Lean axioms:
1. Vertex deletion on `MultiHypergraph` (`MultiHypergraph.deleteVertex`) and `Hypergraph`
   (`Hypergraph.deleteVertexMulti`, `Hypergraph.shrinkDeleteVertex`), principal-submatrix
   compression of `adjMatrix`, Cauchy interlacing, and energy monotonicity `E(H - v) ≤ E(H)`.
   Because deleting `v` may shrink an incident edge `e` onto an existing edge `e \ {v} ∈ E(H)`
   (creating parallel multi-edges), `H - v` is canonically modeled on `MultiHypergraph`; set-based
   `Hypergraph.shrinkDeleteVertex` agrees whenever `∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H)` (in
   particular for all uniform hypergraphs).
2. Single-edge deletion energy variation bounds `|E(H) - E(H - e)| ≤ 2 |e| - 2` on `Hypergraph`
   (`Hypergraph.deleteEdge`) and `MultiHypergraph` (`MultiHypergraph.deleteEdges`).

See `Papers.arxiv_2106_07042.DeletionWitnesses` for Section 5 Part 2 (Example 5.3
`\label{ExAresta}` spectral proofs of all three edge-deletion phenomena).

## Main declarations

- **Vertex deletion & energy monotonicity**: `MultiHypergraph.deleteVertex`,
  `MultiHypergraph.deleteVertex_verts`, `MultiHypergraph.mem_deleteVertex_verts_iff`,
  `MultiHypergraph.deleteVertex_edges`, `MultiHypergraph.deleteVertex_inc`,
  `MultiHypergraph.mem_deleteVertex_inc_iff`, `MultiHypergraph.deleteVertex_setDegree_of_notMem`,
  `MultiHypergraph.deleteVertex_setDegree_pair`, `MultiHypergraph.deleteVertexVertsEquiv`,
  `MultiHypergraph.deleteVertexSubmatrixEmb`, `MultiHypergraph.reindex_deleteVertex_adjMatrix`,
  `MultiHypergraph.deleteVertex_adjMatrix_eq_submatrix`, `MultiHypergraph.interlaces_deleteVertex`,
  `MultiHypergraph.deleteVertex_adjEigenvalues_bounds`, `MultiHypergraph.deleteVertex_energy_le`,
  `Hypergraph.deleteVertexMulti`, `Hypergraph.interlaces_deleteVertexMulti`,
  `Hypergraph.deleteVertexMulti_energy_le`, `Hypergraph.shrinkDeleteVertex`,
  `Hypergraph.shrinkDeleteVertex_edgeSet_eq_union`,
  `Hypergraph.shrinkDeleteVertex_energy_eq_deleteVertexMulti`,
  `Hypergraph.shrinkDeleteVertex_energy_le`, `Hypergraph.IsUniform.shrinkDeleteVertex_energy_le`.
- **Edge deletion bounds**: `Hypergraph.deleteEdge_setDegree_of_mem`,
  `Hypergraph.abs_energy_sub_deleteEdge_energy_le`,
  `MultiHypergraph.deleteEdges_singleton_setDegree_of_mem`,
  `MultiHypergraph.abs_energy_sub_deleteEdges_singleton_le`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{deletion}` (lines 406–467):
- Vertex deletion (lines 409–423): `MultiHypergraph.deleteVertex`, `Hypergraph.deleteVertexMulti`,
  `Hypergraph.shrinkDeleteVertex`, `MultiHypergraph.interlaces_deleteVertex`,
  `MultiHypergraph.deleteVertex_energy_le`, `Hypergraph.deleteVertexMulti_energy_le`,
  `Hypergraph.shrinkDeleteVertex_energy_le`.
- `\label{lem:energy-subgrafo}` (lines 430–433): provided directly by `Matrix.nuclearNorm_add_le`
  and `Matrix.abs_nuclearNorm_sub_nuclearNorm_le` (`PaperLib.Analysis.Matrix.NuclearNorm`) via
  `Hypergraph.energy_eq_nuclearNorm_adjMatrix` and
  `MultiHypergraph.energy_eq_nuclearNorm_adjMatrix`.
- Edge deletion (lines 435–467): reuses `Hypergraph.deleteEdge` and `MultiHypergraph.deleteEdges`;
  bounds in `Hypergraph.abs_energy_sub_deleteEdge_energy_le` and
  `MultiHypergraph.abs_energy_sub_deleteEdges_singleton_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix

/-! ### 1. Vertex Deletion on `MultiHypergraph` and `Hypergraph` -/

namespace MultiHypergraph

open _root_.MultiHypergraph

section VertexDeletion

variable {V E : Type*}

/-- Delete a vertex `v : V` from a multi-hypergraph `M`, removing `v` from `M.verts` and from
`M.inc e` for every `e ∈ M.edges` while retaining all hyperedge indices with multiplicity. -/
noncomputable def deleteVertex (M : MultiHypergraph V E) (v : V) : MultiHypergraph V E where
  verts := @Finset.filter V (· ≠ v) (Classical.decPred _) M.verts
  edges := M.edges
  inc e := @Finset.filter V (· ≠ v) (Classical.decPred _) (M.inc e)
  inc_subset_verts e he u hu := by
    have hu' := (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) (M.inc e) u).mp hu
    exact (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) M.verts u).mpr
      ⟨M.inc_subset_verts he hu'.1, hu'.2⟩
  inc_eq_empty_of_notMem e he := by
    rw [M.inc_eq_empty_of_notMem he]; exact @Finset.filter_empty V (· ≠ v) (Classical.decPred _)

lemma deleteVertex_def (M : MultiHypergraph V E) (v : V) :
    (deleteVertex M v).verts = @Finset.filter V (· ≠ v) (Classical.decPred _) M.verts ∧
      (deleteVertex M v).edges = M.edges ∧
      ∀ e : E, (deleteVertex M v).inc e =
        @Finset.filter V (· ≠ v) (Classical.decPred _) (M.inc e) := ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex finset of `deleteVertex M v` is `M.verts` filtered by `(· ≠ v)`. -/
theorem deleteVertex_verts (M : MultiHypergraph V E) (v : V) :
    (deleteVertex M v).verts = @Finset.filter V (· ≠ v) (Classical.decPred _) M.verts := rfl

@[simp, grind =] theorem mem_deleteVertex_verts_iff {M : MultiHypergraph V E} {v u : V} :
    u ∈ (deleteVertex M v).verts ↔ u ∈ M.verts ∧ u ≠ v :=
  @Finset.mem_filter V (· ≠ v) (Classical.decPred _) M.verts u

@[simp, grind =] theorem deleteVertex_edges (M : MultiHypergraph V E) (v : V) :
    (deleteVertex M v).edges = M.edges := rfl

/-- The incident vertex finset of `e` in `deleteVertex M v` is `M.inc e` filtered by `(· ≠ v)`. -/
theorem deleteVertex_inc (M : MultiHypergraph V E) (v : V) (e : E) :
    (deleteVertex M v).inc e = @Finset.filter V (· ≠ v) (Classical.decPred _) (M.inc e) := rfl

@[simp, grind =] theorem mem_deleteVertex_inc_iff {M : MultiHypergraph V E} {v u : V} {e : E} :
    u ∈ (deleteVertex M v).inc e ↔ u ∈ M.inc e ∧ u ≠ v :=
  @Finset.mem_filter V (· ≠ v) (Classical.decPred _) (M.inc e) u

/-- Deleting `v` never increases `#M.verts`. -/
theorem card_deleteVertex_verts_le (M : MultiHypergraph V E) (v : V) :
    #(deleteVertex M v).verts ≤ #M.verts := by
  rw [deleteVertex_verts]; exact @Finset.card_filter_le V M.verts (· ≠ v) (Classical.decPred _)

/-- For any vertex subset `s : Set V` with `v ∉ s`, `setDegree (deleteVertex M v) s` equals
`setDegree M s`. -/
theorem deleteVertex_setDegree_of_notMem (M : MultiHypergraph V E) {v : V} {s : Set V}
    (hv : v ∉ s) : setDegree (deleteVertex M v) s = setDegree M s := by
  rw [setDegree_def, setDegree_def]; congr 1; ext e
  simp only [@Finset.mem_filter E _ (Classical.decPred _) _ e, deleteVertex_edges]
  exact and_congr_right fun _ ↦ ⟨fun hsub x hx ↦ (mem_deleteVertex_inc_iff.mp (hsub hx)).1,
    fun hsub x hx ↦ Finset.mem_coe.mpr
      (mem_deleteVertex_inc_iff.mpr ⟨hsub hx, fun hxv ↦ hv (hxv ▸ hx)⟩)⟩

/-- Off-diagonal pair degrees away from `v` are preserved by `deleteVertex M v`. -/
theorem deleteVertex_setDegree_pair (M : MultiHypergraph V E) {v u w : V}
    (hu : u ≠ v) (hw : w ≠ v) : setDegree (deleteVertex M v) {u, w} = setDegree M {u, w} :=
  deleteVertex_setDegree_of_notMem M (by simp [hu.symm, hw.symm])

/-- Canonical equivalence between `(deleteVertex M v).verts` and `{u : M.verts // (u : V) ≠ v}`. -/
def deleteVertexVertsEquiv (M : MultiHypergraph V E) (v : V) :
    (deleteVertex M v).verts ≃ {u : M.verts // (u : V) ≠ v} :=
  ⟨fun u ↦ ⟨⟨u.1, (mem_deleteVertex_verts_iff.mp u.2).1⟩, (mem_deleteVertex_verts_iff.mp u.2).2⟩,
    fun u ↦ ⟨u.1.1, mem_deleteVertex_verts_iff.mpr ⟨u.1.2, u.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma deleteVertexVertsEquiv_def (M : MultiHypergraph V E) (v : V) :
    deleteVertexVertsEquiv M v =
      ⟨fun u ↦ ⟨⟨u.1, (mem_deleteVertex_verts_iff.mp u.2).1⟩,
          (mem_deleteVertex_verts_iff.mp u.2).2⟩,
        fun u ↦ ⟨u.1.1, mem_deleteVertex_verts_iff.mpr ⟨u.1.2, u.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Canonical subtype inclusion `(deleteVertex M v).verts ↪ M.verts`. -/
def deleteVertexSubmatrixEmb (M : MultiHypergraph V E) (v : V) :
    (deleteVertex M v).verts ↪ M.verts :=
  ⟨fun u ↦ ⟨u.1, (mem_deleteVertex_verts_iff.mp u.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

@[simp] theorem coe_deleteVertexSubmatrixEmb (M : MultiHypergraph V E) (v : V)
    (u : (deleteVertex M v).verts) :
    ((deleteVertexSubmatrixEmb M v u : M.verts) : V) = (u : V) := rfl

/-- `adjMatrix (deleteVertex M v)` is the principal submatrix of `adjMatrix M` along
`deleteVertexSubmatrixEmb M v`. -/
theorem deleteVertex_adjMatrix_eq_submatrix (M : MultiHypergraph V E) (v : V) :
    adjMatrix (deleteVertex M v) =
      (adjMatrix M).submatrix (deleteVertexSubmatrixEmb M v) (deleteVertexSubmatrixEmb M v) := by
  ext i j; rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [adjMatrix_apply_self (deleteVertex M v), adjMatrix_apply_self M]
  · rw [adjMatrix_apply_of_ne (deleteVertex M v) hij,
      adjMatrix_apply_of_ne M ((deleteVertexSubmatrixEmb M v).injective.ne hij),
      coe_deleteVertexSubmatrixEmb, coe_deleteVertexSubmatrixEmb,
      deleteVertex_setDegree_pair M (mem_deleteVertex_verts_iff.mp i.2).2
        (mem_deleteVertex_verts_iff.mp j.2).2]

/-- Reindexing `adjMatrix (deleteVertex M v)` along `deleteVertexVertsEquiv M v` yields the
principal submatrix of `adjMatrix M` on `{u : M.verts // (u : V) ≠ v}`. -/
theorem reindex_deleteVertex_adjMatrix (M : MultiHypergraph V E) (v : V) :
    Matrix.reindex (deleteVertexVertsEquiv M v) (deleteVertexVertsEquiv M v)
        (adjMatrix (deleteVertex M v)) =
      (adjMatrix M).submatrix (Subtype.val : {u : M.verts // (u : V) ≠ v} → M.verts)
        (Subtype.val : {u : M.verts // (u : V) ≠ v} → M.verts) := by
  rw [deleteVertex_adjMatrix_eq_submatrix M v]; rfl

/-- Cauchy eigenvalue interlacing between `adjMatrix (deleteVertex M v)` and `adjMatrix M`. -/
theorem interlaces_deleteVertex (M : MultiHypergraph V E) (v : V)
    [DecidableEq (deleteVertex M v).verts] [DecidableEq M.verts] :
    Matrix.Interlaces (isHermitian_adjMatrix (deleteVertex M v)) (isHermitian_adjMatrix M) := by
  have hinter :=
    Matrix.Interlaces.submatrix (isHermitian_adjMatrix M) (deleteVertexSubmatrixEmb M v)
  have heq := Matrix.IsHermitian.eigenvaluesInc_congr (deleteVertex_adjMatrix_eq_submatrix M v)
    (isHermitian_adjMatrix (deleteVertex M v))
    ((isHermitian_adjMatrix M).submatrix (deleteVertexSubmatrixEmb M v))
  rw [Matrix.interlaces_iff] at hinter ⊢
  exact ⟨hinter.1, fun i ↦ by rw [heq]; exact hinter.2 i⟩

/-- Descending ordered-eigenvalue Cauchy interlacing bounds for `deleteVertex M v`. -/
theorem deleteVertex_adjEigenvalues_bounds (M : MultiHypergraph V E) (v : V)
    (i : Fin #(deleteVertex M v).verts) :
    adjEigenvalues M ⟨i.1 + (#M.verts - #(deleteVertex M v).verts), by
        have := i.2; have := card_deleteVertex_verts_le M v; omega⟩ ≤
        adjEigenvalues (deleteVertex M v) i ∧
      adjEigenvalues (deleteVertex M v) i ≤
        adjEigenvalues M ⟨i.1, by
          have := i.2; have := card_deleteVertex_verts_le M v; omega⟩ := by
  classical
  have hinter := interlaces_deleteVertex M v
  have hcm : Fintype.card (deleteVertex M v).verts = #(deleteVertex M v).verts :=
    Fintype.card_coe _
  have hcn : Fintype.card M.verts = #M.verts := Fintype.card_coe _
  let j : Fin (Fintype.card (deleteVertex M v).verts) := (finCongr hcm.symm i).rev
  have hlow := hinter.le_eigenvaluesInc j; have hup := hinter.eigenvaluesInc_le j
  rw [(isHermitian_adjMatrix (deleteVertex M v)).eigenvaluesInc_def, Fin.rev_rev,
    (isHermitian_adjMatrix M).eigenvaluesInc_def] at hlow hup
  rw [adjEigenvalues_eq_eigenvalues₀ (deleteVertex M v), adjEigenvalues_eq_eigenvalues₀ M,
    adjEigenvalues_eq_eigenvalues₀ M]
  refine ⟨(le_of_eq (congrArg (isHermitian_adjMatrix M).eigenvalues₀ ?_)).trans hlow,
    hup.trans (le_of_eq (congrArg (isHermitian_adjMatrix M).eigenvalues₀ ?_))⟩ <;>
    (ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_rev, Fin.val_castLE, j];
     have := i.2; have := card_deleteVertex_verts_le M v; omega)

/-- Deleting any vertex `v` from a multi-hypergraph `M` never increases its adjacency energy. -/
theorem deleteVertex_energy_le (M : MultiHypergraph V E) (v : V) :
    energy (deleteVertex M v) ≤ energy M := by
  classical
  rw [energy_eq_nuclearNorm_adjMatrix (deleteVertex M v), energy_eq_nuclearNorm_adjMatrix M,
    ← Matrix.nuclearNorm_reindex (deleteVertexVertsEquiv M v) (deleteVertexVertsEquiv M v),
    reindex_deleteVertex_adjMatrix M v]
  exact Matrix.nuclearNorm_submatrix_le (fun u : M.verts ↦ (u : V) ≠ v) (adjMatrix M)

end VertexDeletion
end MultiHypergraph

namespace Hypergraph

open _root_.Hypergraph

section VertexDeletion

variable {V : Type*}

/-- Canonical multi-hypergraph vertex deletion `H - v` for a finite hypergraph `H`
(`hV : V(H).Finite`), retaining shrunk hyperedges and parallel multi-edges with multiplicity. -/
noncomputable def deleteVertexMulti (H : Hypergraph V) (hV : V(H).Finite) (v : V) :
    MultiHypergraph V (Set V) :=
  MultiHypergraph.deleteVertex (toMultiHypergraph H hV) v

lemma deleteVertexMulti_def (H : Hypergraph V) (hV : V(H).Finite) (v : V) :
    deleteVertexMulti H hV v = MultiHypergraph.deleteVertex (toMultiHypergraph H hV) v := rfl

@[simp, grind =] theorem mem_deleteVertexMulti_verts_iff {H : Hypergraph V} (hV : V(H).Finite)
    {v u : V} : u ∈ (deleteVertexMulti H hV v).verts ↔ u ∈ V(H) ∧ u ≠ v := by
  rw [deleteVertexMulti_def, MultiHypergraph.mem_deleteVertex_verts_iff,
    toMultiHypergraph_verts, hV.mem_toFinset]

@[simp, grind =] theorem mem_deleteVertexMulti_edges_iff {H : Hypergraph V} (hV : V(H).Finite)
    {v : V} {e : Set V} : e ∈ (deleteVertexMulti H hV v).edges ↔ e ∈ E(H) := by
  rw [deleteVertexMulti_def, MultiHypergraph.deleteVertex_edges, mem_toMultiHypergraph_edges_iff]

/-- Off-diagonal pair degrees away from `v` in `deleteVertexMulti H hV v` equal `setDegree H`. -/
theorem deleteVertexMulti_setDegree_pair {H : Hypergraph V} (hV : V(H).Finite) {v u w : V}
    (hu : u ≠ v) (hw : w ≠ v) :
    MultiHypergraph.setDegree (deleteVertexMulti H hV v) {u, w} = setDegree H {u, w} := by
  rw [deleteVertexMulti_def,
    MultiHypergraph.deleteVertex_setDegree_pair (toMultiHypergraph H hV) hu hw,
    toMultiHypergraph_setDegree H hV]

/-- Cauchy eigenvalue interlacing between `MultiHypergraph.adjMatrix (deleteVertexMulti H hV v)`
and `MultiHypergraph.adjMatrix (toMultiHypergraph H hV)`. -/
theorem interlaces_deleteVertexMulti (H : Hypergraph V) (hV : V(H).Finite) (v : V)
    [inst₁ : DecidableEq (deleteVertexMulti H hV v).verts]
    [DecidableEq (toMultiHypergraph H hV).verts] :
    Matrix.Interlaces (MultiHypergraph.isHermitian_adjMatrix (deleteVertexMulti H hV v))
      (MultiHypergraph.isHermitian_adjMatrix (toMultiHypergraph H hV)) :=
  @MultiHypergraph.interlaces_deleteVertex _ _ (toMultiHypergraph H hV) v inst₁ _

/-- Deleting any vertex `v` via `Hypergraph.deleteVertexMulti` never increases `energy H`. -/
theorem deleteVertexMulti_energy_le {H : Hypergraph V} (hV : V(H).Finite) (v : V) :
    MultiHypergraph.energy (deleteVertexMulti H hV v) ≤ energy H := by
  rw [deleteVertexMulti_def, ← toMultiHypergraph_energy H hV]
  exact MultiHypergraph.deleteVertex_energy_le (toMultiHypergraph H hV) v

/-- Set-based vertex deletion `H - v` (`V = V(H) \ {v}`, `E = (· \ {v}) '' E(H)`). -/
def shrinkDeleteVertex (H : Hypergraph V) (v : V) : Hypergraph V where
  vertexSet := V(H) \ {v}
  edgeSet := (· \ {v}) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩ u ⟨hue, huv⟩; exact ⟨H.mem_vertexSet_of_mem_edgeSet he hue, huv⟩

lemma shrinkDeleteVertex_def (H : Hypergraph V) (v : V) :
    shrinkDeleteVertex H v = ⟨V(H) \ {v}, (· \ {v}) '' E(H),
      fun _ hf ↦ (shrinkDeleteVertex H v).subset_vertexSet_of_mem_edgeSet hf⟩ := rfl

@[simp] theorem shrinkDeleteVertex_vertexSet (H : Hypergraph V) (v : V) :
    V(shrinkDeleteVertex H v) = V(H) \ {v} := rfl

@[simp] theorem shrinkDeleteVertex_edgeSet (H : Hypergraph V) (v : V) :
    E(shrinkDeleteVertex H v) = (· \ {v}) '' E(H) := rfl

@[grind =] theorem mem_shrinkDeleteVertex_edgeSet_iff {H : Hypergraph V} {v : V} {f : Set V} :
    f ∈ E(shrinkDeleteVertex H v) ↔ ∃ e ∈ E(H), e \ {v} = f := Iff.rfl

/-- Set-equality `(E(H) \ E_[v]) ∪ {e \ {v} | e ∈ E_[v]} = (· \ {v}) '' E(H)` decomposing shrunk
edges into non-incident and incident parts. -/
theorem shrinkDeleteVertex_edgeSet_eq_union (H : Hypergraph V) (v : V) :
    E(shrinkDeleteVertex H v) = (E(H) \ H.incEdges v) ∪ ((· \ {v}) '' H.incEdges v) := by
  ext f; simp only [shrinkDeleteVertex_edgeSet, Set.mem_image, Set.mem_union, Set.mem_sdiff,
    mem_incEdges_iff]
  refine ⟨fun ⟨e, he, hf⟩ ↦ ?_, ?_⟩
  · subst hf; by_cases hve : v ∈ e
    · exact Or.inr ⟨e, ⟨he, hve⟩, rfl⟩
    · rw [Set.sdiff_singleton_eq_self hve]; exact Or.inl ⟨he, fun h ↦ hve h.2⟩
  · rintro (⟨hfE, hnot⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
    · exact ⟨f, hfE, Set.sdiff_singleton_eq_self fun hvf ↦ hnot ⟨hfE, hvf⟩⟩
    · exact ⟨e, he, rfl⟩

/-- Under `∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H)`, off-diagonal pair degrees away from `v` in
`shrinkDeleteVertex H v` equal those in `H`. -/
theorem shrinkDeleteVertex_setDegree_pair {H : Hypergraph V} {v u w : V}
    (hno : ∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H)) (hu : u ≠ v) (hw : w ≠ v) :
    setDegree (shrinkDeleteVertex H v) {u, w} = setDegree H {u, w} := by
  symm; rw [setDegree_def, setDegree_def]
  refine Set.ncard_congr (fun e _ ↦ e \ {v}) ?_ ?_ ?_
  · rintro e ⟨he, hsub⟩
    refine ⟨⟨e, he, rfl⟩, fun x hx ↦ ⟨hsub hx, ?_⟩⟩
    rcases hx with rfl | rfl <;> assumption
  · rintro e₁ e₂ ⟨he₁, _⟩ ⟨he₂, _⟩ heq
    by_cases hv₁ : v ∈ e₁ <;> by_cases hv₂ : v ∈ e₂
    · ext x; by_cases hxv : x = v
      · subst hxv; exact iff_of_true hv₁ hv₂
      · exact ⟨fun hx ↦ ((Set.ext_iff.mp heq x).mp ⟨hx, hxv⟩).1,
          fun hx ↦ ((Set.ext_iff.mp heq x).mpr ⟨hx, hxv⟩).1⟩
    · rw [Set.sdiff_singleton_eq_self hv₂] at heq
      exact False.elim (hno e₁ he₁ hv₁ (heq ▸ he₂))
    · rw [Set.sdiff_singleton_eq_self hv₁] at heq
      exact False.elim (hno e₂ he₂ hv₂ (heq.symm ▸ he₁))
    · rw [← Set.sdiff_singleton_eq_self hv₁, ← Set.sdiff_singleton_eq_self hv₂, heq]
  · rintro f ⟨⟨e, he, rfl⟩, hsub⟩; exact ⟨e, ⟨he, fun x hx ↦ (hsub hx).1⟩, rfl⟩

/-- Under `∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H)`, `energy (shrinkDeleteVertex H v)` agrees with
`MultiHypergraph.energy (deleteVertexMulti H hV v)`. -/
theorem shrinkDeleteVertex_energy_eq_deleteVertexMulti {H : Hypergraph V} (hV : V(H).Finite)
    {v : V} (hno : ∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H)) :
    energy (shrinkDeleteVertex H v) = MultiHypergraph.energy (deleteVertexMulti H hV v) := by
  classical
  have hVs : V(shrinkDeleteVertex H v).Finite := (shrinkDeleteVertex_vertexSet H v).symm ▸ hV.sdiff
  let _ : Fintype V(shrinkDeleteVertex H v) := hVs.fintype
  let equiv : (deleteVertexMulti H hV v).verts ≃ V(shrinkDeleteVertex H v) :=
    ⟨fun x ↦ ⟨x.1, (shrinkDeleteVertex_vertexSet H v).symm.subset
        ((mem_deleteVertexMulti_verts_iff hV).mp x.2)⟩,
      fun x ↦ ⟨x.1, (mem_deleteVertexMulti_verts_iff hV).mpr
        ((shrinkDeleteVertex_vertexSet H v).subset x.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hadj : Matrix.reindex equiv equiv (MultiHypergraph.adjMatrix (deleteVertexMulti H hV v)) =
      adjMatrix (shrinkDeleteVertex H v) := by
    ext x y
    change MultiHypergraph.adjMatrix (deleteVertexMulti H hV v) (equiv.symm x) (equiv.symm y) =
      adjMatrix (shrinkDeleteVertex H v) x y
    by_cases hxy : x = y
    · subst hxy; rw [MultiHypergraph.adjMatrix_apply_self (deleteVertexMulti H hV v),
        adjMatrix_apply_self (shrinkDeleteVertex H v)]
    · have hx' : x.1 ∈ V(H) \ {v} := (shrinkDeleteVertex_vertexSet H v).subset x.2
      have hy' : y.1 ∈ V(H) \ {v} := (shrinkDeleteVertex_vertexSet H v).subset y.2
      rw [MultiHypergraph.adjMatrix_apply_of_ne (deleteVertexMulti H hV v)
          (equiv.symm.injective.ne hxy),
        adjMatrix_apply_of_ne (shrinkDeleteVertex H v) hxy]
      change (MultiHypergraph.setDegree (deleteVertexMulti H hV v) {x.1, y.1} : ℝ) =
        (setDegree (shrinkDeleteVertex H v) {x.1, y.1} : ℝ)
      rw [deleteVertexMulti_setDegree_pair hV hx'.2 hy'.2,
        shrinkDeleteVertex_setDegree_pair hno hx'.2 hy'.2]
  rw [energy_eq_nuclearNorm_adjMatrix (shrinkDeleteVertex H v),
    MultiHypergraph.energy_eq_nuclearNorm_adjMatrix (deleteVertexMulti H hV v),
    ← hadj, Matrix.nuclearNorm_reindex]

/-- Set-based vertex deletion satisfies `energy (shrinkDeleteVertex H v) ≤ energy H` whenever
`∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H)`. -/
theorem shrinkDeleteVertex_energy_le {H : Hypergraph V} {v : V}
    (hno : ∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H)) :
    energy (shrinkDeleteVertex H v) ≤ energy H := by
  by_cases hV : V(H).Finite
  · rw [shrinkDeleteVertex_energy_eq_deleteVertexMulti hV hno]
    exact deleteVertexMulti_energy_le hV v
  · have hinf : V(shrinkDeleteVertex H v).Infinite := fun hfin ↦ hV <|
      (hfin.union (Set.finite_singleton v)).subset fun x hx ↦ by
        rw [shrinkDeleteVertex_vertexSet]
        by_cases hxv : x = v
        · exact Or.inr (Set.mem_singleton_iff.mpr hxv)
        · exact Or.inl ⟨hx, hxv⟩
    have h0 : (shrinkDeleteVertex H v).order = 0 := by rw [order_def, hinf.ncard]
    have hempty : IsEmpty (Fin (shrinkDeleteVertex H v).order) := by rw [h0]; infer_instance
    rw [energy_def, Finset.sum_eq_zero fun i _ ↦ False.elim (hempty.false i)]
    exact energy_nonneg H

private lemma IsUniform.notMem_sdiff_singleton {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    {v : V} : ∀ e ∈ E(H), v ∈ e → e \ {v} ∉ E(H) := fun e he hve hmem ↦ by
  have hpos : 0 < e.ncard := (Set.ncard_pos (hu.finite_of_mem he)).mpr ⟨v, hve⟩
  have := hu.ncard_eq he; have := hu.ncard_eq hmem
  have := Set.ncard_sdiff_singleton_of_mem hve; omega

/-- For any `k`-uniform finite hypergraph `H`, `energy (shrinkDeleteVertex H v)` equals
`MultiHypergraph.energy (deleteVertexMulti H hV v)`. -/
theorem IsUniform.shrinkDeleteVertex_energy_eq_deleteVertexMulti {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hV : V(H).Finite) (v : V) :
    energy (shrinkDeleteVertex H v) = MultiHypergraph.energy (deleteVertexMulti H hV v) :=
  Hypergraph.shrinkDeleteVertex_energy_eq_deleteVertexMulti hV (IsUniform.notMem_sdiff_singleton hu)

/-- For any `k`-uniform hypergraph `H`, `energy (shrinkDeleteVertex H v) ≤ energy H`. -/
theorem IsUniform.shrinkDeleteVertex_energy_le {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (v : V) : energy (shrinkDeleteVertex H v) ≤ energy H :=
  Hypergraph.shrinkDeleteVertex_energy_le (IsUniform.notMem_sdiff_singleton hu)

end VertexDeletion
end Hypergraph

/-! ### 2. Single-Edge Deletion Energy Variation Bounds -/

section CliqueIndicatorHelper

private lemma completeUniform_self_setDegree_pair {k : ℕ} (i j : Fin k) :
    Hypergraph.setDegree (Hypergraph.completeUniform k k) {i, j} = 1 := by
  have hset : {s ∈ E(Hypergraph.completeUniform k k) | ({i, j} : Set (Fin k)) ⊆ s} =
      {Set.univ} := by
    ext s; simp only [Hypergraph.mem_completeUniform_edgeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hc, _⟩ ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ s) (by simp [hc]),
      fun hs ↦ by subst hs; simp⟩
  rw [Hypergraph.setDegree_def, hset, Set.ncard_singleton]

private lemma nuclearNorm_cliqueIndicator {U : Type*} [Fintype U] [DecidableEq U]
    (p : U → Prop) [DecidablePred p] (hne : Nonempty {u : U // p u})
    {D : Matrix U U ℝ} (hD : ∀ i j : U, D i j = if i ≠ j ∧ p i ∧ p j then 1 else 0) :
    Matrix.nuclearNorm D = 2 * (Fintype.card {u : U // p u} : ℝ) - 2 := by
  classical
  let k := Fintype.card {u : U // p u}
  have hk : 1 ≤ k := Fintype.card_pos_iff.mpr hne
  let B : Matrix {u : U // p u} {u : U // p u} ℝ := Matrix.of fun x y ↦ if x = y then 0 else 1
  have hblk : D.submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      Matrix.fromBlocks B 0 0 (0 : Matrix {u : U // ¬ p u} {u : U // ¬ p u} ℝ) := by
    ext (x | x) (y | y)
    · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl, hD, x.2, y.2, and_self,
        and_true, Matrix.fromBlocks_apply₁₁, B, Matrix.of_apply, ne_eq, Subtype.ext_iff]
      by_cases hxy : x.1 = y.1 <;> simp [hxy]
    · simp [hD, y.2]
    · simp [hD, x.2]
    · simp [hD, x.2]
  let φ : {u : U // p u} ≃ Fin k := Fintype.equivFin {u : U // p u}
  let ψ : V(Hypergraph.completeUniform k k) ≃ Fin k :=
    ⟨Subtype.val, fun i ↦ ⟨i, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let eqB : {u : U // p u} ≃ V(Hypergraph.completeUniform k k) := φ.trans ψ.symm
  have hre : Matrix.reindex eqB eqB B = Hypergraph.adjMatrix (Hypergraph.completeUniform k k) := by
    ext i j
    change B (eqB.symm i) (eqB.symm j) = Hypergraph.adjMatrix (Hypergraph.completeUniform k k) i j
    by_cases hij : i = j
    · subst hij; rw [Hypergraph.adjMatrix_apply_self (Hypergraph.completeUniform k k)]; simp [B]
    · have hne' : eqB.symm i ≠ eqB.symm j := eqB.symm.injective.ne hij
      rw [Hypergraph.adjMatrix_apply_of_ne (Hypergraph.completeUniform k k) hij]
      change B (eqB.symm i) (eqB.symm j) =
        (Hypergraph.setDegree (Hypergraph.completeUniform k k) {i.1, j.1} : ℝ)
      rw [completeUniform_self_setDegree_pair i.1 j.1]
      simp only [B, Matrix.of_apply, ite_eq_right hne', Nat.cast_one]
  let _ : Fintype V(Hypergraph.completeUniform k k) := Fintype.ofEquiv (Fin k) ψ.symm
  rw [← Matrix.nuclearNorm_submatrix_equiv (Equiv.sumCompl p) (Equiv.sumCompl p) D, hblk,
    Matrix.nuclearNorm_fromBlocks_zero, Matrix.nuclearNorm_zero, add_zero,
    ← Matrix.nuclearNorm_reindex eqB eqB B, hre,
    ← Hypergraph.energy_eq_nuclearNorm_adjMatrix (Hypergraph.completeUniform k k),
    Hypergraph.completeUniform_self_energy hk]
  ring

end CliqueIndicatorHelper

namespace Hypergraph

open _root_.Hypergraph

section EdgeDeletionBound

variable {V : Type*}

/-- Deleting `e ∈ E(H)` decreases `setDegree H s` by `1` when `s ⊆ e` and by `0` otherwise. -/
theorem deleteEdge_setDegree_of_mem {H : Hypergraph V} (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (s : Set V) :
    setDegree H s =
      setDegree (H.deleteEdge e) s + (by classical exact if s ⊆ e then 1 else 0) := by
  classical
  rw [setDegree_def, setDegree_def]
  have hfin := finite_edges_superset (H := H.deleteEdge e) ((H.deleteEdge_vertexSet e).symm ▸ hV) s
  by_cases hse : s ⊆ e
  · have hins : {f ∈ E(H) | s ⊆ f} = insert e {f ∈ E(H.deleteEdge e) | s ⊆ f} := by
      ext f; simp only [Set.mem_sep_iff, mem_deleteEdge_edgeSet_iff, Set.mem_insert_iff]
      exact ⟨fun ⟨hfE, hsf⟩ ↦ if hfe : f = e then Or.inl hfe else Or.inr ⟨⟨hfE, hfe⟩, hsf⟩,
        by rintro (rfl | ⟨⟨hfE, _⟩, hsf⟩) <;> [exact ⟨he, hse⟩; exact ⟨hfE, hsf⟩]⟩
    have hnot : e ∉ {f ∈ E(H.deleteEdge e) | s ⊆ f} := fun h ↦
      (mem_deleteEdge_edgeSet_iff.mp h.1).2 rfl
    rw [ite_eq_left hse, hins, Set.ncard_insert_of_notMem hnot hfin]
  · have heq : {f ∈ E(H) | s ⊆ f} = {f ∈ E(H.deleteEdge e) | s ⊆ f} := by
      ext f; simp only [Set.mem_sep_iff, mem_deleteEdge_edgeSet_iff]
      exact ⟨fun ⟨hfE, hsf⟩ ↦ ⟨⟨hfE, fun hfe ↦ hse (hfe ▸ hsf)⟩, hsf⟩,
        fun ⟨⟨hfE, _⟩, hsf⟩ ↦ ⟨hfE, hsf⟩⟩
    rw [ite_eq_right hse, add_zero, heq]

/-- Sharp single-edge deletion energy variation bound: for any finite hypergraph `H` and any
nonempty hyperedge `e ∈ E(H)`, `|E(H) - E(H - e)| ≤ 2 |e| - 2`. -/
theorem abs_energy_sub_deleteEdge_energy_le {H : Hypergraph V} (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (hne : e.Nonempty) :
    |energy H - energy (H.deleteEdge e)| ≤ 2 * (e.ncard : ℝ) - 2 := by
  classical
  have hV' : V(H.deleteEdge e).Finite := (H.deleteEdge_vertexSet e).symm ▸ hV
  let _ : Fintype V(H) := hV.fintype; let _ : Fintype V(H.deleteEdge e) := hV'.fintype
  let eqV : V(H.deleteEdge e) ≃ V(H) :=
    ⟨fun u ↦ ⟨u.1, (H.deleteEdge_vertexSet e).subset u.2⟩,
      fun u ↦ ⟨u.1, (H.deleteEdge_vertexSet e).symm.subset u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let A' : Matrix V(H) V(H) ℝ := Matrix.reindex eqV eqV (adjMatrix (H.deleteEdge e))
  have hdiff : ∀ i j : V(H), (adjMatrix H - A') i j =
      if i ≠ j ∧ (i : V) ∈ e ∧ (j : V) ∈ e then 1 else 0 := fun i j ↦ by
    rw [Matrix.sub_apply]
    change adjMatrix H i j - adjMatrix (H.deleteEdge e) (eqV.symm i) (eqV.symm j) = _
    by_cases hij : i = j
    · subst hij; rw [adjMatrix_apply_self H, adjMatrix_apply_self (H.deleteEdge e), sub_self]
      simp
    · rw [adjMatrix_apply_of_ne H hij,
        adjMatrix_apply_of_ne (H.deleteEdge e) (eqV.symm.injective.ne hij)]
      change (setDegree H {i.1, j.1} : ℝ) - (setDegree (H.deleteEdge e) {i.1, j.1} : ℝ) = _
      rw [deleteEdge_setDegree_of_mem hV he {i.1, j.1}]
      have hsub_iff : ({i.1, j.1} : Set V) ⊆ e ↔ (i : V) ∈ e ∧ (j : V) ∈ e := by
        rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      push_cast
      by_cases hmem : (i : V) ∈ e ∧ (j : V) ∈ e
      · simp [hij, hmem, hsub_iff.mpr hmem]
      · simp [hij, hmem, show ¬ ({i.1, j.1} : Set V) ⊆ e from fun h ↦ hmem (hsub_iff.mp h)]
  obtain ⟨v₀, hv₀⟩ := hne
  have hne_sub : Nonempty {u : V(H) // (u : V) ∈ e} :=
    ⟨⟨⟨v₀, H.mem_vertexSet_of_mem_edgeSet he hv₀⟩, hv₀⟩⟩
  have he_fin : e.Finite := H.finite_of_mem_edgeSet hV he
  let _ : Fintype e := he_fin.fintype
  have hcard : Fintype.card {u : V(H) // (u : V) ∈ e} = e.ncard := by
    let eqv : {u : V(H) // (u : V) ∈ e} ≃ e :=
      ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun x ↦ ⟨⟨x.1, H.mem_vertexSet_of_mem_edgeSet he x.2⟩, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eqv, Set.ncard_eq_toFinset_card e he_fin]
    exact Fintype.card_of_finset' _ fun _ ↦ he_fin.mem_toFinset
  rw [energy_eq_nuclearNorm_adjMatrix H, energy_eq_nuclearNorm_adjMatrix (H.deleteEdge e),
    ← Matrix.nuclearNorm_reindex eqV eqV (adjMatrix (H.deleteEdge e))]
  exact (Matrix.abs_nuclearNorm_sub_nuclearNorm_le (adjMatrix H) A').trans_eq
    (by rw [nuclearNorm_cliqueIndicator (fun u : V(H) ↦ (u : V) ∈ e) hne_sub hdiff, hcard])

end EdgeDeletionBound
end Hypergraph

namespace MultiHypergraph

open _root_.MultiHypergraph

section EdgeDeletionBound

variable {V E : Type*}

/-- Deleting `e ∈ M.edges` decreases `setDegree M s` by `1` when `s ⊆ (M.inc e : Set V)` and by
`0` otherwise. -/
theorem deleteEdges_singleton_setDegree_of_mem (M : MultiHypergraph V E) {e : E} (he : e ∈ M.edges)
    (s : Set V) :
    setDegree M s =
      setDegree (M.deleteEdges {e}) s +
        (by classical exact if s ⊆ (M.inc e : Set V) then 1 else 0) := by
  classical
  rw [setDegree_def, setDegree_def]
  let S₁ := @Finset.filter E (fun f ↦ s ⊆ (M.inc f : Set V)) (Classical.decPred _) M.edges
  let S₂ := @Finset.filter E (fun f ↦ s ⊆ ((M.deleteEdges {e}).inc f : Set V))
    (Classical.decPred _) (M.deleteEdges {e}).edges
  change #S₁ = #S₂ + if s ⊆ (M.inc e : Set V) then 1 else 0
  by_cases hse : s ⊆ (M.inc e : Set V)
  · have hins : S₁ = insert e S₂ := by
      ext f; simp only [S₁, S₂, @Finset.mem_filter E _ (Classical.decPred _) _ f,
        mem_deleteEdges_edges_iff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hfe : f = e
      · subst hfe; simp [he, hse]
      · simp [hfe]
    have hnot : e ∉ S₂ := fun h ↦
      (mem_deleteEdges_edges_iff.mp ((@Finset.mem_filter E _ (Classical.decPred _) _ e).mp h).1).2
        (Finset.mem_singleton_self e)
    rw [ite_eq_left hse, hins, Finset.card_insert_of_notMem hnot]
  · have heq : S₁ = S₂ := by
      ext f; simp only [S₁, S₂, @Finset.mem_filter E _ (Classical.decPred _) _ f,
        mem_deleteEdges_edges_iff, Finset.mem_singleton]
      by_cases hfe : f = e
      · subst hfe; simp [hse]
      · simp [hfe]
    rw [ite_eq_right hse, add_zero, heq]

/-- Sharp single-edge deletion energy variation bound on `MultiHypergraph`: for `e ∈ M.edges` with
`(M.inc e).Nonempty`, `|E(M) - E(M.deleteEdges {e})| ≤ 2 * #(M.inc e) - 2`. -/
theorem abs_energy_sub_deleteEdges_singleton_le (M : MultiHypergraph V E) {e : E}
    (he : e ∈ M.edges) (hne : (M.inc e).Nonempty) :
    |energy M - energy (M.deleteEdges {e})| ≤ 2 * (#(M.inc e) : ℝ) - 2 := by
  classical
  let eqV : (M.deleteEdges {e}).verts ≃ M.verts :=
    ⟨fun u ↦ ⟨u.1, Finset.subset_of_eq (M.deleteEdges_verts {e}) u.2⟩,
      fun u ↦ ⟨u.1, Finset.subset_of_eq (M.deleteEdges_verts {e}).symm u.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let A' : Matrix M.verts M.verts ℝ := Matrix.reindex eqV eqV (adjMatrix (M.deleteEdges {e}))
  have hdiff : ∀ i j : M.verts, (adjMatrix M - A') i j =
      if i ≠ j ∧ (i : V) ∈ M.inc e ∧ (j : V) ∈ M.inc e then 1 else 0 := fun i j ↦ by
    rw [Matrix.sub_apply]
    change adjMatrix M i j - adjMatrix (M.deleteEdges {e}) (eqV.symm i) (eqV.symm j) = _
    by_cases hij : i = j
    · subst hij; rw [adjMatrix_apply_self M, adjMatrix_apply_self (M.deleteEdges {e}), sub_self]
      simp
    · rw [adjMatrix_apply_of_ne M hij,
        adjMatrix_apply_of_ne (M.deleteEdges {e}) (eqV.symm.injective.ne hij)]
      change (setDegree M {i.1, j.1} : ℝ) - (setDegree (M.deleteEdges {e}) {i.1, j.1} : ℝ) = _
      rw [deleteEdges_singleton_setDegree_of_mem M he {i.1, j.1}]
      have hsub_iff : ({i.1, j.1} : Set V) ⊆ (M.inc e : Set V) ↔
          (i : V) ∈ M.inc e ∧ (j : V) ∈ M.inc e := by
        rw [Set.insert_subset_iff, Set.singleton_subset_iff, Finset.mem_coe, Finset.mem_coe]
      push_cast
      by_cases hmem : (i : V) ∈ M.inc e ∧ (j : V) ∈ M.inc e
      · simp [hij, hmem, hsub_iff.mpr hmem]
      · simp [hij, hmem,
          show ¬ ({i.1, j.1} : Set V) ⊆ (M.inc e : Set V) from fun h ↦ hmem (hsub_iff.mp h)]
  obtain ⟨v₀, hv₀⟩ := hne
  have hne_sub : Nonempty {u : M.verts // (u : V) ∈ M.inc e} :=
    ⟨⟨⟨v₀, M.inc_subset_verts he hv₀⟩, hv₀⟩⟩
  have hcard : Fintype.card {u : M.verts // (u : V) ∈ M.inc e} = #(M.inc e) := by
    let eqv : {u : M.verts // (u : V) ∈ M.inc e} ≃ M.inc e :=
      ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun x ↦ ⟨⟨x.1, M.inc_subset_verts he x.2⟩, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eqv, Fintype.card_coe]
  rw [energy_eq_nuclearNorm_adjMatrix M, energy_eq_nuclearNorm_adjMatrix (M.deleteEdges {e}),
    ← Matrix.nuclearNorm_reindex eqV eqV (adjMatrix (M.deleteEdges {e}))]
  exact (Matrix.abs_nuclearNorm_sub_nuclearNorm_le (adjMatrix M) A').trans_eq
    (by rw [nuclearNorm_cliqueIndicator (fun u : M.verts ↦ (u : V) ∈ M.inc e) hne_sub hdiff, hcard])

end EdgeDeletionBound
end MultiHypergraph

end Papers.arxiv_2106_07042
