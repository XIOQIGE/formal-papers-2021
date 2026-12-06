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

public import Papers.arxiv_2106_07042.Energy

/-!
# Edge Division and Adjacency Energy Variation Bounds for Hypergraphs

Formalizes Section 6 Part 1 ("Edge division": definitions, bipartite all-ones spectrum, and
single-edge / isolated-edge division bounds) of Cardoso, Del-Vecchio, Portugal, and Trevisan,
*Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`), under standard Lean axioms:
1. Hyperedge division on `MultiHypergraph` (`MultiHypergraph.IsEdgeDivision`,
   `MultiHypergraph.divideEdges`, `MultiHypergraph.IsSingleEdgeDivision`,
   `MultiHypergraph.divideEdge`) and finite `Hypergraph` (`Hypergraph.IsEdgeSetDivision`,
   `Hypergraph.divideEdges`, `Hypergraph.IsSingleEdgeDivision`, `Hypergraph.divideEdge`), together
   with the benchmark division on `Hypergraph.figEx3Hypergraph`.
2. Characteristic polynomial, eigenvalue multiset, algebraic multiplicities, and nuclear norm
   `2 * √(p q)` of the `(p + q) × (p + q)` bipartite all-ones block matrix
   `Matrix.bipartiteOnesBlock p q`.
3. Sharp single-edge division energy variation bound `|E(H) - E(H ◁ e)| ≤ 2 * √(|e'| |e''|)`, the
   exact isolated-edge division energy drop `E(H) - E(H ◁ e) = 2`, and the equality
   characterization `|E(H) - E(H ◁ e)| = 2 * √(|e'| |e''|) ↔ e.ncard = 2`.

## Main declarations

- **Edge division (`MultiHypergraph` & `Hypergraph`)**: `MultiHypergraph.IsEdgeDivision`,
  `MultiHypergraph.divideEdges`, `MultiHypergraph.IsEdgeDivision.setDegree_eq_divideEdges_add`,
  `MultiHypergraph.IsEdgeDivision.divideEdges_degree_eq`,
  `MultiHypergraph.IsSingleEdgeDivision`, `MultiHypergraph.divideEdge`,
  `Hypergraph.IsEdgeSetDivision`, `Hypergraph.divideEdges`,
  `Hypergraph.IsEdgeSetDivision.setDegree_eq_divideEdges_add`,
  `Hypergraph.IsEdgeSetDivision.divideEdges_degree_eq`,
  `Hypergraph.IsSingleEdgeDivision`, `Hypergraph.divideEdge`,
  `Hypergraph.IsSingleEdgeDivision.divideEdge_comm_energy_eq`,
  `Hypergraph.figEx3Hypergraph`, `Hypergraph.isSingleEdgeDivision_figEx3Hypergraph`.
- **Bipartite all-ones block matrix (`Matrix`)**: `Matrix.bipartiteOnesBlock`,
  `Matrix.charpoly_bipartiteOnesBlock`, `Matrix.roots_charpoly_bipartiteOnesBlock`,
  `Matrix.mem_roots_charpoly_bipartiteOnesBlock_iff_of_ne_zero`,
  `Matrix.rootMultiplicity_charpoly_bipartiteOnesBlock_sqrt`,
  `Matrix.rootMultiplicity_charpoly_bipartiteOnesBlock_neg_sqrt`,
  `Matrix.nuclearNorm_bipartiteOnesBlock`.
- **Single-edge & isolated-edge division energy**:
  `MultiHypergraph.abs_energy_sub_divideEdge_energy_le`,
  `Hypergraph.abs_energy_sub_divideEdge_energy_le`,
  `MultiHypergraph.energy_sub_divideEdge_energy_of_isolated`,
  `MultiHypergraph.abs_energy_sub_divideEdge_energy_of_isolated`,
  `Hypergraph.energy_sub_divideEdge_energy_of_isolated`,
  `Hypergraph.abs_energy_sub_divideEdge_energy_of_isolated`,
  `Hypergraph.abs_energy_sub_divideEdge_energy_eq_iff_ncard_eq_two`.

## Source correspondence

`Energia_hipergrafos.tex`, Section 6 (lines 495–611):
- Edge division & Example 6.2 (Fig. 2, lines 498–549): `MultiHypergraph.IsEdgeDivision`,
  `MultiHypergraph.divideEdges`, `Hypergraph.IsEdgeSetDivision`, `Hypergraph.divideEdges`,
  `Hypergraph.IsSingleEdgeDivision`, `Hypergraph.divideEdge`, `Hypergraph.figEx3Hypergraph`,
  `Hypergraph.isSingleEdgeDivision_figEx3Hypergraph`.
- Remark 6.3 (lines 552–557): `Matrix.bipartiteOnesBlock`,
  `Matrix.charpoly_bipartiteOnesBlock`, `Matrix.roots_charpoly_bipartiteOnesBlock`,
  `Matrix.mem_roots_charpoly_bipartiteOnesBlock_iff_of_ne_zero`,
  `Matrix.nuclearNorm_bipartiteOnesBlock`.
- Single-edge & isolated-edge division energy bounds (lines 561–611):
  `MultiHypergraph.abs_energy_sub_divideEdge_energy_le`,
  `Hypergraph.abs_energy_sub_divideEdge_energy_le`,
  `MultiHypergraph.energy_sub_divideEdge_energy_of_isolated`,
  `MultiHypergraph.abs_energy_sub_divideEdge_energy_of_isolated`,
  `Hypergraph.energy_sub_divideEdge_energy_of_isolated`,
  `Hypergraph.abs_energy_sub_divideEdge_energy_of_isolated`,
  `Hypergraph.abs_energy_sub_divideEdge_energy_eq_iff_ncard_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix

/-! ### 1. Edge Division on `MultiHypergraph` and `Hypergraph` -/

namespace MultiHypergraph

open _root_.MultiHypergraph

section EdgeDivision

variable {V E : Type*}

/-- `(F, p₁, p₂)` is a valid *edge division* of `M` if `F ⊆ M.edges` and each `e ∈ F` is
partitioned into two nonempty disjoint vertex subsets `p₁ e` and `p₂ e` with union `M.inc e`. -/
@[expose]
def IsEdgeDivision (M : MultiHypergraph V E) (F : Finset E) (p₁ p₂ : E → Finset V) : Prop :=
  F ⊆ M.edges ∧ ∀ e ∈ F, (p₁ e).Nonempty ∧ (p₂ e).Nonempty ∧ Disjoint (p₁ e) (p₂ e) ∧
    (p₁ e : Set V) ∪ (p₂ e : Set V) = (M.inc e : Set V)
lemma isEdgeDivision_def (M : MultiHypergraph V E) (F : Finset E) (p₁ p₂ : E → Finset V) :
    IsEdgeDivision M F p₁ p₂ ↔ F ⊆ M.edges ∧ ∀ e ∈ F, (p₁ e).Nonempty ∧ (p₂ e).Nonempty ∧
      Disjoint (p₁ e) (p₂ e) ∧ (p₁ e : Set V) ∪ (p₂ e : Set V) = (M.inc e : Set V) := Iff.rfl
@[grind =] theorem isEdgeDivision_iff {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} :
    IsEdgeDivision M F p₁ p₂ ↔ F ⊆ M.edges ∧ ∀ e ∈ F, (p₁ e).Nonempty ∧ (p₂ e).Nonempty ∧
      Disjoint (p₁ e) (p₂ e) ∧ (p₁ e : Set V) ∪ (p₂ e : Set V) = (M.inc e : Set V) := Iff.rfl

/-- For any valid edge division `(F, p₁, p₂)` of `M` and `e ∈ F`, `p₁ e ⊆ M.verts`. -/
theorem IsEdgeDivision.subset_verts_left {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hdiv : IsEdgeDivision M F p₁ p₂) {e : E} (he : e ∈ F) :
    p₁ e ⊆ M.verts := fun _ hv ↦ M.inc_subset_verts (hdiv.1 he)
  (Finset.mem_coe.mp ((hdiv.2 e he).2.2.2 ▸ Set.mem_union_left _ (Finset.mem_coe.mpr hv)))

/-- For any valid edge division `(F, p₁, p₂)` of `M` and `e ∈ F`, `p₂ e ⊆ M.verts`. -/
theorem IsEdgeDivision.subset_verts_right {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hdiv : IsEdgeDivision M F p₁ p₂) {e : E} (he : e ∈ F) :
    p₂ e ⊆ M.verts := fun _ hv ↦ M.inc_subset_verts (hdiv.1 he)
  (Finset.mem_coe.mp ((hdiv.2 e he).2.2.2 ▸ Set.mem_union_right _ (Finset.mem_coe.mpr hv)))

/-- The multi-hypergraph `M ◁ (F, p₁, p₂)` on edge-index type `E ⊕ E` obtained from `M` by
replacing each active hyperedge `e ∈ F` with two active hyperedges `Sum.inl e` and `Sum.inr e`. -/
@[expose] noncomputable def divideEdges (M : MultiHypergraph V E) (F : Finset E)
    (p₁ p₂ : E → Finset V) : MultiHypergraph V (E ⊕ E) where
  verts := M.verts
  edges := (M.edges.map Function.Embedding.inl).disjUnion
    ((@Finset.filter E (· ∈ F) (Classical.decPred _) M.edges).map Function.Embedding.inr)
    (Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨_, -, h⟩ := Finset.mem_map.mp hx₂; cases h)
  inc := Sum.elim
    (fun e ↦ @ite _ (e ∈ M.edges ∧ e ∈ F) (Classical.dec _)
      (@Finset.filter V (· ∈ M.verts) (Classical.decPred _) (p₁ e)) (M.inc e))
    (fun e ↦ @ite _ (e ∈ M.edges ∧ e ∈ F) (Classical.dec _)
      (@Finset.filter V (· ∈ M.verts) (Classical.decPred _) (p₂ e)) ∅)
  inc_subset_verts x hx := by
    cases x with
    | inl e =>
      dsimp only [Sum.elim_inl]
      have heM : e ∈ M.edges := by
        rcases Finset.mem_disjUnion.mp hx with hx₁ | hx₂
        · obtain ⟨_, he', h⟩ := Finset.mem_map.mp hx₁; cases h; exact he'
        · obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₂; cases h
      by_cases h : e ∈ M.edges ∧ e ∈ F
      · rw [ite_eq_left h]
        exact fun v hv ↦ ((@Finset.mem_filter V _ (Classical.decPred _) (p₁ e) v).mp hv).2
      · rw [ite_eq_right h]; exact M.inc_subset_verts heM
    | inr e =>
      dsimp only [Sum.elim_inr]
      have h : e ∈ M.edges ∧ e ∈ F := by
        rcases Finset.mem_disjUnion.mp hx with hx₁ | hx₂
        · obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₁; cases h
        · obtain ⟨_, he', h⟩ := Finset.mem_map.mp hx₂
          cases h; exact (@Finset.mem_filter E _ (Classical.decPred _) M.edges e).mp he'
      rw [ite_eq_left h]
      exact fun v hv ↦ ((@Finset.mem_filter V _ (Classical.decPred _) (p₂ e) v).mp hv).2
  inc_eq_empty_of_notMem x hx := by
    cases x with
    | inl e =>
      dsimp only [Sum.elim_inl]
      have heM : e ∉ M.edges := fun he ↦ hx (Finset.mem_disjUnion.mpr
        (Or.inl (Finset.mem_map.mpr ⟨e, he, rfl⟩)))
      rw [ite_eq_right fun h ↦ heM h.1, M.inc_eq_empty_of_notMem heM]
    | inr e =>
      dsimp only [Sum.elim_inr]
      exact ite_eq_right fun h ↦ hx (Finset.mem_disjUnion.mpr (Or.inr (Finset.mem_map.mpr
        ⟨e, (@Finset.mem_filter E _ (Classical.decPred _) M.edges e).mpr h, rfl⟩)))

lemma divideEdges_def (M : MultiHypergraph V E) (F : Finset E) (p₁ p₂ : E → Finset V) :
    (divideEdges M F p₁ p₂).verts = M.verts ∧
      (∀ e : E, Sum.inl e ∈ (divideEdges M F p₁ p₂).edges ↔ e ∈ M.edges) ∧
      (∀ e : E, Sum.inr e ∈ (divideEdges M F p₁ p₂).edges ↔ e ∈ M.edges ∧ e ∈ F) :=
  ⟨rfl, fun _ ↦ by simp [divideEdges],
    fun _ ↦ by simp [divideEdges, @Finset.mem_filter E _ (Classical.decPred _) M.edges]⟩

private lemma sum_divideEdges_edges {A : Type*} [AddCommMonoid A] (M : MultiHypergraph V E)
    (F : Finset E) (p₁ p₂ : E → Finset V) (f : E ⊕ E → A) :
    ∑ x ∈ (divideEdges M F p₁ p₂).edges, f x = (∑ e ∈ M.edges, f (Sum.inl e)) +
      ∑ e ∈ @Finset.filter E (· ∈ F) (Classical.decPred _) M.edges, f (Sum.inr e) := by
  simp [divideEdges]

@[simp, grind =] theorem divideEdges_verts (M : MultiHypergraph V E) (F : Finset E)
    (p₁ p₂ : E → Finset V) : (divideEdges M F p₁ p₂).verts = M.verts := rfl
@[simp, grind =] theorem mem_divideEdges_edges_inl_iff {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} {e : E} :
    Sum.inl e ∈ (divideEdges M F p₁ p₂).edges ↔ e ∈ M.edges := (divideEdges_def M F p₁ p₂).2.1 e
@[simp, grind =] theorem mem_divideEdges_edges_inr_iff {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} {e : E} :
    Sum.inr e ∈ (divideEdges M F p₁ p₂).edges ↔ e ∈ M.edges ∧ e ∈ F :=
  (divideEdges_def M F p₁ p₂).2.2 e
theorem mem_divideEdges_edges_iff {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} {x : E ⊕ E} :
    x ∈ (divideEdges M F p₁ p₂).edges ↔
      match x with | Sum.inl e => e ∈ M.edges | Sum.inr e => e ∈ M.edges ∧ e ∈ F := by
  cases x <;> simp

/-- For `e ∈ M.edges` with `e ∈ F`, the left divided edge `Sum.inl e` in `divideEdges M F p₁ p₂`
has vertex set `(p₁ e).filter (· ∈ M.verts)`. -/
theorem divideEdges_inc_inl_of_mem {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} {e : E} (heM : e ∈ M.edges) (heF : e ∈ F) :
    (divideEdges M F p₁ p₂).inc (Sum.inl e) =
      @Finset.filter V (· ∈ M.verts) (Classical.decPred _) (p₁ e) := ite_eq_left ⟨heM, heF⟩

/-- For `e ∉ F`, the hyperedge `Sum.inl e` in `divideEdges M F p₁ p₂` retains `M.inc e`. -/
theorem divideEdges_inc_inl_of_notMem {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} {e : E} (heF : e ∉ F) :
    (divideEdges M F p₁ p₂).inc (Sum.inl e) = M.inc e := ite_eq_right fun h ↦ heF h.2

/-- For `e ∈ M.edges` with `e ∈ F`, the right divided edge `Sum.inr e` in `divideEdges M F p₁ p₂`
has vertex set `(p₂ e).filter (· ∈ M.verts)`. -/
theorem divideEdges_inc_inr_of_mem {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} {e : E} (heM : e ∈ M.edges) (heF : e ∈ F) :
    (divideEdges M F p₁ p₂).inc (Sum.inr e) =
      @Finset.filter V (· ∈ M.verts) (Classical.decPred _) (p₂ e) := ite_eq_left ⟨heM, heF⟩

/-- When `¬ (e ∈ M.edges ∧ e ∈ F)`, `Sum.inr e` has empty incidence in `divideEdges M F p₁ p₂`. -/
theorem divideEdges_inc_inr_of_notMem {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} {e : E} (h : ¬ (e ∈ M.edges ∧ e ∈ F)) :
    (divideEdges M F p₁ p₂).inc (Sum.inr e) = ∅ := ite_eq_right h

/-- Under `IsEdgeDivision M F p₁ p₂`, the left divided edge `Sum.inl e` (`e ∈ F`) has incidence
`p₁ e`. -/
theorem IsEdgeDivision.divideEdges_inc_inl_of_mem {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hdiv : IsEdgeDivision M F p₁ p₂) {e : E} (he : e ∈ F) :
    (divideEdges M F p₁ p₂).inc (Sum.inl e) = p₁ e := by
  rw [MultiHypergraph.divideEdges_inc_inl_of_mem (hdiv.1 he) he]
  ext v; rw [@Finset.mem_filter V _ (Classical.decPred _) (p₁ e)]
  exact and_iff_left_iff_imp.mpr fun hv ↦ hdiv.subset_verts_left he hv

/-- Under `IsEdgeDivision M F p₁ p₂`, the right divided edge `Sum.inr e` (`e ∈ F`) has incidence
`p₂ e`. -/
theorem IsEdgeDivision.divideEdges_inc_inr_of_mem {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hdiv : IsEdgeDivision M F p₁ p₂) {e : E} (he : e ∈ F) :
    (divideEdges M F p₁ p₂).inc (Sum.inr e) = p₂ e := by
  rw [MultiHypergraph.divideEdges_inc_inr_of_mem (hdiv.1 he) he]
  ext v; rw [@Finset.mem_filter V _ (Classical.decPred _) (p₂ e)]
  exact and_iff_left_iff_imp.mpr fun hv ↦ hdiv.subset_verts_right he hv

/-- Exact pair-degree relation under `IsEdgeDivision`: `setDegree M {u, v}` equals
`setDegree (divideEdges M F p₁ p₂) {u, v}` plus the number of divided hyperedges `e ∈ F` placing
`u` and `v` in opposite parts. -/
theorem IsEdgeDivision.setDegree_eq_divideEdges_add {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hdiv : IsEdgeDivision M F p₁ p₂) (u v : V) :
    setDegree M {u, v} = setDegree (divideEdges M F p₁ p₂) {u, v} +
      #(@Finset.filter E (fun e ↦ (u ∈ p₁ e ∧ v ∈ p₂ e) ∨ (u ∈ p₂ e ∧ v ∈ p₁ e))
        (Classical.decPred _) F) := by
  classical
  let M' := divideEdges M F p₁ p₂
  have hF_eq : @Finset.filter E (· ∈ F) (Classical.decPred _) M.edges = F := by
    ext e; simp [@Finset.mem_filter E _ (Classical.decPred _), and_iff_right_of_imp (hdiv.1 ·)]
  have hM : setDegree M {u, v} =
      ∑ e ∈ M.edges, if {u, v} ⊆ (M.inc e : Set V) then 1 else 0 := by
    rw [setDegree_def, Subsingleton.elim (Classical.decPred _) inferInstance, Finset.card_filter]
  have hM' : setDegree M' {u, v} =
      (∑ e ∈ M.edges, if {u, v} ⊆ (M'.inc (Sum.inl e) : Set V) then 1 else 0) +
        ∑ e ∈ F, if {u, v} ⊆ (M'.inc (Sum.inr e) : Set V) then 1 else 0 := by
    rw [setDegree_def, Subsingleton.elim (Classical.decPred _) inferInstance, Finset.card_filter,
      sum_divideEdges_edges, hF_eq]
  have hcr : #(@Finset.filter E (fun e ↦ (u ∈ p₁ e ∧ v ∈ p₂ e) ∨ (u ∈ p₂ e ∧ v ∈ p₁ e))
      (Classical.decPred _) F) =
      ∑ e ∈ F, if (u ∈ p₁ e ∧ v ∈ p₂ e) ∨ (u ∈ p₂ e ∧ v ∈ p₁ e) then 1 else 0 := by
    rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.card_filter]
  rw [hM, hM', hcr, ← Finset.sum_sdiff hdiv.1,
    ← Finset.sum_sdiff (s₁ := F) (s₂ := M.edges) hdiv.1]
  have hsdiff : ∑ e ∈ M.edges \ F, (if {u, v} ⊆ (M.inc e : Set V) then 1 else 0) =
      ∑ e ∈ M.edges \ F, (if {u, v} ⊆ (M'.inc (Sum.inl e) : Set V) then 1 else 0) :=
    Finset.sum_congr rfl fun e he ↦ by
      rw [divideEdges_inc_inl_of_notMem (Finset.mem_sdiff.mp he).2]
  have hF_sum : ∑ e ∈ F, (if {u, v} ⊆ (M.inc e : Set V) then 1 else 0) =
      (∑ e ∈ F, if {u, v} ⊆ (M'.inc (Sum.inl e) : Set V) then 1 else 0) +
        (∑ e ∈ F, if {u, v} ⊆ (M'.inc (Sum.inr e) : Set V) then 1 else 0) +
        ∑ e ∈ F, if (u ∈ p₁ e ∧ v ∈ p₂ e) ∨ (u ∈ p₂ e ∧ v ∈ p₁ e) then 1 else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hdiv.divideEdges_inc_inl_of_mem he, hdiv.divideEdges_inc_inr_of_mem he]
    obtain ⟨-, -, hdisj, hunion⟩ := hdiv.2 e he; rw [← hunion]
    have hd : ∀ x, ¬ (x ∈ p₁ e ∧ x ∈ p₂ e) := fun x ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hdisj h1 h2
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_union, Finset.mem_coe]
    by_cases hu1 : u ∈ p₁ e <;> by_cases hv1 : v ∈ p₁ e <;>
      by_cases hu2 : u ∈ p₂ e <;> by_cases hv2 : v ∈ p₂ e
    all_goals first
      | exact False.elim (hd u ⟨hu1, hu2⟩) | exact False.elim (hd v ⟨hv1, hv2⟩)
      | simp [hu1, hv1, hu2, hv2]
  omega

/-- Edge division preserves the degree of every vertex `v : V`. -/
theorem IsEdgeDivision.divideEdges_degree_eq {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hdiv : IsEdgeDivision M F p₁ p₂) (v : V) :
    (divideEdges M F p₁ p₂).degree v = M.degree v := by
  have h := hdiv.setDegree_eq_divideEdges_add v v
  have hemp : @Finset.filter E (fun e ↦ (v ∈ p₁ e ∧ v ∈ p₂ e) ∨ (v ∈ p₂ e ∧ v ∈ p₁ e))
      (Classical.decPred _) F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨heF, hmem⟩ := (@Finset.mem_filter E _ (Classical.decPred _) F e).mp he
    rcases hmem with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
      exact Finset.disjoint_left.mp (hdiv.2 e heF).2.2.1 h1 h2
  rw [hemp, Finset.card_empty, add_zero, Set.pair_eq_singleton, setDegree_singleton,
    setDegree_singleton] at h
  exact h.symm

@[simp] theorem divideEdges_empty_adj_iff (M : MultiHypergraph V E) (p₁ p₂ : E → Finset V)
    {u v : V} : (divideEdges M ∅ p₁ p₂).Adj u v ↔ M.Adj u v := by
  rw [adj_def, adj_def]
  refine ⟨?_, fun ⟨e, he, hu, hv⟩ ↦ ⟨Sum.inl e, mem_divideEdges_edges_inl_iff.mpr he,
    by rwa [divideEdges_inc_inl_of_notMem (Finset.notMem_empty e)],
    by rwa [divideEdges_inc_inl_of_notMem (Finset.notMem_empty e)]⟩⟩
  rintro ⟨e | e, he, hu, hv⟩
  · rw [mem_divideEdges_edges_inl_iff] at he
    rw [divideEdges_inc_inl_of_notMem (Finset.notMem_empty e)] at hu hv; exact ⟨e, he, hu, hv⟩
  · simp at he

@[simp] theorem divideEdges_empty_vertReachable_iff (M : MultiHypergraph V E)
    (p₁ p₂ : E → Finset V) {u v : V} :
    (divideEdges M ∅ p₁ p₂).VertReachable u v ↔ M.VertReachable u v := by
  rw [vertReachable_def, vertReachable_def, divideEdges_verts]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · clear hu hv; induction h with
    | refl => exact .refl
    | tail _ ha ih => exact ih.tail ((divideEdges_empty_adj_iff M p₁ p₂).mp ha)
  · clear hu hv; induction h with
    | refl => exact .refl
    | tail _ ha ih => exact ih.tail ((divideEdges_empty_adj_iff M p₁ p₂).mpr ha)

@[simp] theorem divideEdges_empty_isConnected_iff (M : MultiHypergraph V E)
    (p₁ p₂ : E → Finset V) : (divideEdges M ∅ p₁ p₂).IsConnected ↔ M.IsConnected := by
  simp only [isConnected_def, divideEdges_verts, divideEdges_empty_vertReachable_iff]

/-- Single-edge division predicate on `MultiHypergraph V E`. -/
@[expose]
def IsSingleEdgeDivision (M : MultiHypergraph V E) (e : E) (s₁ s₂ : Finset V) : Prop :=
  e ∈ M.edges ∧ s₁.Nonempty ∧ s₂.Nonempty ∧ Disjoint s₁ s₂ ∧
    (s₁ : Set V) ∪ (s₂ : Set V) = (M.inc e : Set V)
lemma isSingleEdgeDivision_def (M : MultiHypergraph V E) (e : E) (s₁ s₂ : Finset V) :
    IsSingleEdgeDivision M e s₁ s₂ ↔ e ∈ M.edges ∧ s₁.Nonempty ∧ s₂.Nonempty ∧ Disjoint s₁ s₂ ∧
      (s₁ : Set V) ∪ (s₂ : Set V) = (M.inc e : Set V) := Iff.rfl
@[grind =] theorem isSingleEdgeDivision_iff {M : MultiHypergraph V E} {e : E}
    {s₁ s₂ : Finset V} :
    IsSingleEdgeDivision M e s₁ s₂ ↔ e ∈ M.edges ∧ s₁.Nonempty ∧ s₂.Nonempty ∧ Disjoint s₁ s₂ ∧
      (s₁ : Set V) ∪ (s₂ : Set V) = (M.inc e : Set V) := Iff.rfl
/-- `IsSingleEdgeDivision M e s₁ s₂` is equivalent to `IsEdgeDivision M {e}` with constant parts
`s₁` and `s₂`. -/
theorem isSingleEdgeDivision_iff_isEdgeDivision_singleton {M : MultiHypergraph V E} {e : E}
    {s₁ s₂ : Finset V} :
    IsSingleEdgeDivision M e s₁ s₂ ↔ IsEdgeDivision M {e} (fun _ ↦ s₁) (fun _ ↦ s₂) := by
  simp [isSingleEdgeDivision_def, isEdgeDivision_def]

/-- Divide a single hyperedge `e` of `M` into `s₁` and `s₂`. -/
@[expose] noncomputable def divideEdge (M : MultiHypergraph V E) (e : E) (s₁ s₂ : Finset V) :
    MultiHypergraph V (E ⊕ E) := divideEdges M {e} (fun _ ↦ s₁) (fun _ ↦ s₂)
lemma divideEdge_def (M : MultiHypergraph V E) (e : E) (s₁ s₂ : Finset V) :
    divideEdge M e s₁ s₂ = divideEdges M {e} (fun _ ↦ s₁) (fun _ ↦ s₂) := rfl
@[simp, grind =] theorem divideEdge_verts (M : MultiHypergraph V E) (e : E) (s₁ s₂ : Finset V) :
    (divideEdge M e s₁ s₂).verts = M.verts := rfl
@[simp, grind =] theorem mem_divideEdge_edges_inl_iff {M : MultiHypergraph V E} {e x : E}
    {s₁ s₂ : Finset V} :
    Sum.inl x ∈ (divideEdge M e s₁ s₂).edges ↔ x ∈ M.edges := mem_divideEdges_edges_inl_iff
@[simp, grind =] theorem mem_divideEdge_edges_inr_iff {M : MultiHypergraph V E} {e x : E}
    {s₁ s₂ : Finset V} :
    Sum.inr x ∈ (divideEdge M e s₁ s₂).edges ↔ x ∈ M.edges ∧ x = e := by simp [divideEdge_def]
theorem mem_divideEdge_edges_iff {M : MultiHypergraph V E} {e : E} {s₁ s₂ : Finset V}
    {x : E ⊕ E} : x ∈ (divideEdge M e s₁ s₂).edges ↔
      match x with | Sum.inl y => y ∈ M.edges | Sum.inr y => y ∈ M.edges ∧ y = e := by
  cases x <;> simp

/-- Under `IsSingleEdgeDivision M e s₁ s₂`, `setDegree M {u, v}` equals
`setDegree (divideEdge M e s₁ s₂) {u, v}` plus `1` if `u` and `v` lie in opposite parts (`0`
otherwise). -/
theorem IsSingleEdgeDivision.setDegree_eq_divideEdge_add {M : MultiHypergraph V E} {e : E}
    {s₁ s₂ : Finset V} (hdiv : IsSingleEdgeDivision M e s₁ s₂) (u v : V) :
    setDegree M {u, v} = setDegree (divideEdge M e s₁ s₂) {u, v} +
      by classical exact if (u ∈ s₁ ∧ v ∈ s₂) ∨ (u ∈ s₂ ∧ v ∈ s₁) then 1 else 0 := by
  classical
  have h := (isSingleEdgeDivision_iff_isEdgeDivision_singleton.mp hdiv).setDegree_eq_divideEdges_add
    u v
  rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.filter_singleton,
    ← divideEdge_def] at h
  rw [h]; split_ifs <;> simp

end EdgeDivision

end MultiHypergraph

namespace Hypergraph

open _root_.Hypergraph

section EdgeDivision

variable {V : Type*}

/-- `(F, p₁, p₂)` is a valid *edge-set division* of a hypergraph `H` if `F ⊆ E(H)` and every
hyperedge `e ∈ F` is partitioned into two nonempty disjoint subsets `p₁ e` and `p₂ e` with
`p₁ e ∪ p₂ e = e`. -/
@[expose]
def IsEdgeSetDivision (H : Hypergraph V) (F : Set (Set V)) (p₁ p₂ : Set V → Set V) : Prop :=
  F ⊆ E(H) ∧ ∀ e ∈ F, (p₁ e).Nonempty ∧ (p₂ e).Nonempty ∧ Disjoint (p₁ e) (p₂ e) ∧ p₁ e ∪ p₂ e = e
lemma isEdgeSetDivision_def (H : Hypergraph V) (F : Set (Set V)) (p₁ p₂ : Set V → Set V) :
    IsEdgeSetDivision H F p₁ p₂ ↔ F ⊆ E(H) ∧
      ∀ e ∈ F, (p₁ e).Nonempty ∧ (p₂ e).Nonempty ∧ Disjoint (p₁ e) (p₂ e) ∧ p₁ e ∪ p₂ e = e :=
  Iff.rfl
@[grind =] theorem isEdgeSetDivision_iff {H : Hypergraph V} {F : Set (Set V)}
    {p₁ p₂ : Set V → Set V} :
    IsEdgeSetDivision H F p₁ p₂ ↔ F ⊆ E(H) ∧
      ∀ e ∈ F, (p₁ e).Nonempty ∧ (p₂ e).Nonempty ∧ Disjoint (p₁ e) (p₂ e) ∧ p₁ e ∪ p₂ e = e :=
  Iff.rfl

/-- The multi-hypergraph `H ◁ (F, p₁, p₂)` obtained from a finite hypergraph `H`
(`hV : V(H).Finite`) by dividing each hyperedge `e ∈ F` into `p₁ e` and `p₂ e`. -/
@[expose] noncomputable def divideEdges (H : Hypergraph V) (hV : V(H).Finite) (F : Set (Set V))
    (p₁ p₂ : Set V → Set V) : MultiHypergraph V (Set V ⊕ Set V) :=
  MultiHypergraph.divideEdges (toMultiHypergraph H hV)
    (@Finset.filter (Set V) (· ∈ F) (Classical.decPred _) (toMultiHypergraph H hV).edges)
    (fun e ↦ @Finset.filter V (· ∈ p₁ e) (Classical.decPred _) hV.toFinset)
    (fun e ↦ @Finset.filter V (· ∈ p₂ e) (Classical.decPred _) hV.toFinset)
lemma divideEdges_def (H : Hypergraph V) (hV : V(H).Finite) (F : Set (Set V))
    (p₁ p₂ : Set V → Set V) :
    divideEdges H hV F p₁ p₂ = MultiHypergraph.divideEdges (toMultiHypergraph H hV)
      (@Finset.filter (Set V) (· ∈ F) (Classical.decPred _) (toMultiHypergraph H hV).edges)
      (fun e ↦ @Finset.filter V (· ∈ p₁ e) (Classical.decPred _) hV.toFinset)
      (fun e ↦ @Finset.filter V (· ∈ p₂ e) (Classical.decPred _) hV.toFinset) := rfl
@[simp, grind =] theorem divideEdges_verts (H : Hypergraph V) (hV : V(H).Finite) (F : Set (Set V))
    (p₁ p₂ : Set V → Set V) : (divideEdges H hV F p₁ p₂).verts = hV.toFinset := rfl
@[simp, grind =] theorem mem_divideEdges_edges_inl_iff {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} {e : Set V} :
    Sum.inl e ∈ (divideEdges H hV F p₁ p₂).edges ↔ e ∈ E(H) := by simp [divideEdges_def]
@[simp, grind =] theorem mem_divideEdges_edges_inr_iff {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} {e : Set V} :
    Sum.inr e ∈ (divideEdges H hV F p₁ p₂).edges ↔ e ∈ E(H) ∧ e ∈ F := by
  simp [divideEdges_def,
    @Finset.mem_filter (Set V) _ (Classical.decPred _) (toMultiHypergraph H hV).edges]
theorem mem_divideEdges_edges_iff {H : Hypergraph V} (hV : V(H).Finite) {F : Set (Set V)}
    {p₁ p₂ : Set V → Set V} {x : Set V ⊕ Set V} :
    x ∈ (divideEdges H hV F p₁ p₂).edges ↔
      match x with | Sum.inl e => e ∈ E(H) | Sum.inr e => e ∈ E(H) ∧ e ∈ F := by
  cases x <;> simp

private lemma coe_filter_toFinset_of_subset {H : Hypergraph V} (hV : V(H).Finite) {s : Set V}
    (hs : s ⊆ V(H)) :
    ((@Finset.filter V (· ∈ s) (Classical.decPred _) hV.toFinset : Finset V) : Set V) = s := by
  ext x; rw [Finset.mem_coe, @Finset.mem_filter V _ (Classical.decPred _) hV.toFinset,
    Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs h, h⟩⟩

/-- Any valid edge-set division `IsEdgeSetDivision H F p₁ p₂` of a finite hypergraph `H` induces a
valid `MultiHypergraph.IsEdgeDivision` on `toMultiHypergraph H hV`. -/
theorem IsEdgeSetDivision.toMultiHypergraph_isEdgeDivision {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} (hdiv : IsEdgeSetDivision H F p₁ p₂) :
    MultiHypergraph.IsEdgeDivision (toMultiHypergraph H hV)
      (@Finset.filter (Set V) (· ∈ F) (Classical.decPred _) (toMultiHypergraph H hV).edges)
      (fun e ↦ @Finset.filter V (· ∈ p₁ e) (Classical.decPred _) hV.toFinset)
      (fun e ↦ @Finset.filter V (· ∈ p₂ e) (Classical.decPred _) hV.toFinset) := by
  refine ⟨@Finset.filter_subset _ _ (Classical.decPred _) _, fun e he ↦ ?_⟩
  obtain ⟨heM, heF⟩ :=
    (@Finset.mem_filter (Set V) _ (Classical.decPred _) (toMultiHypergraph H hV).edges e).mp he
  have heE : e ∈ E(H) := (mem_toMultiHypergraph_edges_iff H hV).mp heM
  obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hdisj, hunion⟩ := hdiv.2 e heF
  have hsub₁ : p₁ e ⊆ V(H) := fun x hx ↦
    H.mem_vertexSet_of_mem_edgeSet heE (hunion ▸ Set.mem_union_left _ hx)
  have hsub₂ : p₂ e ⊆ V(H) := fun x hx ↦
    H.mem_vertexSet_of_mem_edgeSet heE (hunion ▸ Set.mem_union_right _ hx)
  have hcoe₁ := coe_filter_toFinset_of_subset hV hsub₁
  have hcoe₂ := coe_filter_toFinset_of_subset hV hsub₂
  refine ⟨⟨u₁, (@Finset.mem_filter V _ (Classical.decPred _) hV.toFinset u₁).mpr
      ⟨hV.mem_toFinset.mpr (hsub₁ hu₁), hu₁⟩⟩,
    ⟨u₂, (@Finset.mem_filter V _ (Classical.decPred _) hV.toFinset u₂).mpr
      ⟨hV.mem_toFinset.mpr (hsub₂ hu₂), hu₂⟩⟩,
    Finset.disjoint_coe.mp (by rw [hcoe₁, hcoe₂]; exact hdisj), ?_⟩
  rw [hcoe₁, hcoe₂, hunion, coe_toMultiHypergraph_inc_of_mem H hV heE]

/-- Under `IsEdgeSetDivision H F p₁ p₂` on a finite hypergraph `H`, the left divided edge
`Sum.inl e` (`e ∈ F`) has vertex set `p₁ e`. -/
theorem IsEdgeSetDivision.coe_divideEdges_inc_inl_of_mem {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} (hdiv : IsEdgeSetDivision H F p₁ p₂)
    {e : Set V} (he : e ∈ F) :
    ((divideEdges H hV F p₁ p₂).inc (Sum.inl e) : Set V) = p₁ e := by
  have heF : e ∈ @Finset.filter (Set V) (· ∈ F) (Classical.decPred _)
      (toMultiHypergraph H hV).edges := (@Finset.mem_filter (Set V) _ (Classical.decPred _) _ e).mpr
    ⟨(mem_toMultiHypergraph_edges_iff H hV).mpr (hdiv.1 he), he⟩
  rw [divideEdges_def, (hdiv.toMultiHypergraph_isEdgeDivision hV).divideEdges_inc_inl_of_mem heF]
  exact coe_filter_toFinset_of_subset hV fun x hx ↦
    H.mem_vertexSet_of_mem_edgeSet (hdiv.1 he) ((hdiv.2 e he).2.2.2 ▸ Set.mem_union_left _ hx)

/-- On a finite hypergraph `H`, an undivided hyperedge `e ∈ E(H)` with `e ∉ F` retains vertex set
`e` at `Sum.inl e` in `divideEdges H hV F p₁ p₂`. -/
theorem coe_divideEdges_inc_inl_of_notMem {H : Hypergraph V} (hV : V(H).Finite) {F : Set (Set V)}
    {p₁ p₂ : Set V → Set V} {e : Set V} (heE : e ∈ E(H)) (heF : e ∉ F) :
    ((divideEdges H hV F p₁ p₂).inc (Sum.inl e) : Set V) = e := by
  have hnot : e ∉ @Finset.filter (Set V) (· ∈ F) (Classical.decPred _)
      (toMultiHypergraph H hV).edges :=
    fun h ↦ heF ((@Finset.mem_filter (Set V) _ (Classical.decPred _) _ e).mp h).2
  rw [divideEdges_def, MultiHypergraph.divideEdges_inc_inl_of_notMem hnot,
    coe_toMultiHypergraph_inc_of_mem H hV heE]

/-- Under `IsEdgeSetDivision H F p₁ p₂` on a finite hypergraph `H`, the right divided edge
`Sum.inr e` (`e ∈ F`) has vertex set `p₂ e`. -/
theorem IsEdgeSetDivision.coe_divideEdges_inc_inr_of_mem {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} (hdiv : IsEdgeSetDivision H F p₁ p₂)
    {e : Set V} (he : e ∈ F) :
    ((divideEdges H hV F p₁ p₂).inc (Sum.inr e) : Set V) = p₂ e := by
  have heF : e ∈ @Finset.filter (Set V) (· ∈ F) (Classical.decPred _)
      (toMultiHypergraph H hV).edges := (@Finset.mem_filter (Set V) _ (Classical.decPred _) _ e).mpr
    ⟨(mem_toMultiHypergraph_edges_iff H hV).mpr (hdiv.1 he), he⟩
  rw [divideEdges_def, (hdiv.toMultiHypergraph_isEdgeDivision hV).divideEdges_inc_inr_of_mem heF]
  exact coe_filter_toFinset_of_subset hV fun x hx ↦
    H.mem_vertexSet_of_mem_edgeSet (hdiv.1 he) ((hdiv.2 e he).2.2.2 ▸ Set.mem_union_right _ hx)

/-- Exact pair-degree relation under `IsEdgeSetDivision` on a finite hypergraph `H`. -/
theorem IsEdgeSetDivision.setDegree_eq_divideEdges_add {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} (hdiv : IsEdgeSetDivision H F p₁ p₂) (u v : V) :
    setDegree H {u, v} = MultiHypergraph.setDegree (divideEdges H hV F p₁ p₂) {u, v} +
      {e ∈ F | (u ∈ p₁ e ∧ v ∈ p₂ e) ∨ (u ∈ p₂ e ∧ v ∈ p₁ e)}.ncard := by
  rw [← toMultiHypergraph_setDegree H hV,
    (hdiv.toMultiHypergraph_isEdgeDivision hV).setDegree_eq_divideEdges_add u v, divideEdges_def]
  congr 1
  have hset : {e ∈ F | (u ∈ p₁ e ∧ v ∈ p₂ e) ∨ (u ∈ p₂ e ∧ v ∈ p₁ e)} =
      ↑(@Finset.filter (Set V)
        (fun e ↦ (u ∈ @Finset.filter V (· ∈ p₁ e) (Classical.decPred _) hV.toFinset ∧
            v ∈ @Finset.filter V (· ∈ p₂ e) (Classical.decPred _) hV.toFinset) ∨
          (u ∈ @Finset.filter V (· ∈ p₂ e) (Classical.decPred _) hV.toFinset ∧
            v ∈ @Finset.filter V (· ∈ p₁ e) (Classical.decPred _) hV.toFinset))
        (Classical.decPred _)
        (@Finset.filter (Set V) (· ∈ F) (Classical.decPred _)
          (toMultiHypergraph H hV).edges)) := by
    ext e
    simp only [Set.mem_sep_iff, Finset.mem_coe, @Finset.mem_filter (Set V) _ (Classical.decPred _),
      @Finset.mem_filter V _ (Classical.decPred _) hV.toFinset, mem_toMultiHypergraph_edges_iff,
      Set.Finite.mem_toFinset]
    refine ⟨fun ⟨heF, h⟩ ↦ ?_, fun ⟨⟨_, heF⟩, h⟩ ↦ ⟨heF, ?_⟩⟩
    · have heE := hdiv.1 heF; have hun := (hdiv.2 e heF).2.2.2
      rcases h with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · exact ⟨⟨heE, heF⟩, Or.inl ⟨⟨H.mem_vertexSet_of_mem_edgeSet heE
          (hun ▸ Set.mem_union_left _ hu1), hu1⟩,
          ⟨H.mem_vertexSet_of_mem_edgeSet heE (hun ▸ Set.mem_union_right _ hv2), hv2⟩⟩⟩
      · exact ⟨⟨heE, heF⟩, Or.inr ⟨⟨H.mem_vertexSet_of_mem_edgeSet heE
          (hun ▸ Set.mem_union_right _ hu2), hu2⟩,
          ⟨H.mem_vertexSet_of_mem_edgeSet heE (hun ▸ Set.mem_union_left _ hv1), hv1⟩⟩⟩
    · rcases h with ⟨⟨_, hu1⟩, ⟨_, hv2⟩⟩ | ⟨⟨_, hu2⟩, ⟨_, hv1⟩⟩
      · exact Or.inl ⟨hu1, hv2⟩
      · exact Or.inr ⟨hu2, hv1⟩
  rw [hset, Set.ncard_coe_finset]

/-- Edge-set division preserves the degree of every vertex `v : V`. -/
theorem IsEdgeSetDivision.divideEdges_degree_eq {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} (hdiv : IsEdgeSetDivision H F p₁ p₂) (v : V) :
    (divideEdges H hV F p₁ p₂).degree v = H.degree v := by
  rw [divideEdges_def, (hdiv.toMultiHypergraph_isEdgeDivision hV).divideEdges_degree_eq v,
    ← MultiHypergraph.setDegree_singleton, toMultiHypergraph_setDegree H hV, setDegree_singleton]

@[simp] theorem divideEdges_empty_isConnected_iff (H : Hypergraph V) (hV : V(H).Finite)
    (p₁ p₂ : Set V → Set V) : (divideEdges H hV ∅ p₁ p₂).IsConnected ↔ H.IsConnected := by
  have hemp : @Finset.filter (Set V) (· ∈ (∅ : Set (Set V))) (Classical.decPred _)
      (toMultiHypergraph H hV).edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
    ((@Finset.mem_filter (Set V) _ (Classical.decPred _) _ e).mp he).2
  rw [divideEdges_def, hemp, MultiHypergraph.divideEdges_empty_isConnected_iff,
    toMultiHypergraph_isConnected_iff H hV]

/-- Single-edge division predicate on `Hypergraph V`. -/
@[expose]
def IsSingleEdgeDivision (H : Hypergraph V) (e e' e'' : Set V) : Prop :=
  e ∈ E(H) ∧ e'.Nonempty ∧ e''.Nonempty ∧ Disjoint e' e'' ∧ e' ∪ e'' = e
lemma isSingleEdgeDivision_def (H : Hypergraph V) (e e' e'' : Set V) :
    IsSingleEdgeDivision H e e' e'' ↔
      e ∈ E(H) ∧ e'.Nonempty ∧ e''.Nonempty ∧ Disjoint e' e'' ∧ e' ∪ e'' = e := Iff.rfl
@[grind =] theorem isSingleEdgeDivision_iff {H : Hypergraph V} {e e' e'' : Set V} :
    IsSingleEdgeDivision H e e' e'' ↔
      e ∈ E(H) ∧ e'.Nonempty ∧ e''.Nonempty ∧ Disjoint e' e'' ∧ e' ∪ e'' = e := Iff.rfl
/-- `IsSingleEdgeDivision H e e' e''` is equivalent to `IsEdgeSetDivision H {e}` with constant
parts `e'` and `e''`. -/
theorem isSingleEdgeDivision_iff_isEdgeSetDivision_singleton {H : Hypergraph V}
    {e e' e'' : Set V} :
    IsSingleEdgeDivision H e e' e'' ↔ IsEdgeSetDivision H {e} (fun _ ↦ e') (fun _ ↦ e'') := by
  simp [isSingleEdgeDivision_def, isEdgeSetDivision_def]

/-- Divide a single hyperedge `e` of a finite hypergraph `H` (`hV : V(H).Finite`) into `e'` and
`e''`. -/
@[expose] noncomputable def divideEdge (H : Hypergraph V) (hV : V(H).Finite) (e e' e'' : Set V) :
    MultiHypergraph V (Set V ⊕ Set V) := divideEdges H hV {e} (fun _ ↦ e') (fun _ ↦ e'')
lemma divideEdge_def (H : Hypergraph V) (hV : V(H).Finite) (e e' e'' : Set V) :
    divideEdge H hV e e' e'' = divideEdges H hV {e} (fun _ ↦ e') (fun _ ↦ e'') := rfl
@[simp, grind =] theorem divideEdge_verts (H : Hypergraph V) (hV : V(H).Finite)
    (e e' e'' : Set V) : (divideEdge H hV e e' e'').verts = hV.toFinset := rfl
@[simp, grind =] theorem mem_divideEdge_edges_inl_iff {H : Hypergraph V} (hV : V(H).Finite)
    {e x : Set V} {e' e'' : Set V} :
    Sum.inl x ∈ (divideEdge H hV e e' e'').edges ↔ x ∈ E(H) := mem_divideEdges_edges_inl_iff hV
@[simp, grind =] theorem mem_divideEdge_edges_inr_iff {H : Hypergraph V} (hV : V(H).Finite)
    {e x : Set V} {e' e'' : Set V} :
    Sum.inr x ∈ (divideEdge H hV e e' e'').edges ↔ x ∈ E(H) ∧ x = e := by simp [divideEdge_def]
theorem mem_divideEdge_edges_iff {H : Hypergraph V} (hV : V(H).Finite)
    {e e' e'' : Set V} {x : Set V ⊕ Set V} : x ∈ (divideEdge H hV e e' e'').edges ↔
      match x with | Sum.inl y => y ∈ E(H) | Sum.inr y => y ∈ E(H) ∧ y = e := by
  cases x <;> simp

/-- For `e ∈ E(H)` on a finite hypergraph `H`, `divideEdge H hV e e' e''` agrees with
`MultiHypergraph.divideEdge (toMultiHypergraph H hV)` on the filtered vertex finsets of `e'` and
`e''`. -/
theorem divideEdge_eq_toMultiHypergraph_divideEdge {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) (e' e'' : Set V) :
    divideEdge H hV e e' e'' = MultiHypergraph.divideEdge (toMultiHypergraph H hV) e
      (@Finset.filter V (· ∈ e') (Classical.decPred _) hV.toFinset)
      (@Finset.filter V (· ∈ e'') (Classical.decPred _) hV.toFinset) := by
  have hflt : @Finset.filter (Set V) (· ∈ ({e} : Set (Set V))) (Classical.decPred _)
      (toMultiHypergraph H hV).edges = {e} := by
    ext x; rw [@Finset.mem_filter (Set V) _ (Classical.decPred _),
      mem_toMultiHypergraph_edges_iff H hV, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ he, h⟩⟩
  rw [divideEdge_def, divideEdges_def, hflt, MultiHypergraph.divideEdge_def]

/-- Any valid single-edge division `IsSingleEdgeDivision H e e' e''` on a finite hypergraph `H`
induces a valid `MultiHypergraph.IsSingleEdgeDivision` on `toMultiHypergraph H hV`. -/
theorem IsSingleEdgeDivision.toMultiHypergraph_isSingleEdgeDivision {H : Hypergraph V}
    (hV : V(H).Finite) {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'') :
    MultiHypergraph.IsSingleEdgeDivision (toMultiHypergraph H hV) e
      (@Finset.filter V (· ∈ e') (Classical.decPred _) hV.toFinset)
      (@Finset.filter V (· ∈ e'') (Classical.decPred _) hV.toFinset) := by
  have h1 := (isSingleEdgeDivision_iff_isEdgeSetDivision_singleton.mp
    hdiv).toMultiHypergraph_isEdgeDivision hV
  have hflt : @Finset.filter (Set V) (· ∈ ({e} : Set (Set V))) (Classical.decPred _)
      (toMultiHypergraph H hV).edges = {e} := by
    ext x; rw [@Finset.mem_filter (Set V) _ (Classical.decPred _),
      mem_toMultiHypergraph_edges_iff H hV, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hdiv.1, h⟩⟩
  rw [hflt] at h1; exact MultiHypergraph.isSingleEdgeDivision_iff_isEdgeDivision_singleton.mpr h1

/-- Under `IsSingleEdgeDivision H e e' e''` on a finite hypergraph `H`, `setDegree H {u, v}` equals
`MultiHypergraph.setDegree (divideEdge H hV e e' e'') {u, v}` plus `1` if `u` and `v` lie in
opposite parts (`0` otherwise). -/
theorem IsSingleEdgeDivision.setDegree_eq_divideEdge_add {H : Hypergraph V} (hV : V(H).Finite)
    {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'') (u v : V) :
    setDegree H {u, v} = MultiHypergraph.setDegree (divideEdge H hV e e' e'') {u, v} +
      by classical exact if (u ∈ e' ∧ v ∈ e'') ∨ (u ∈ e'' ∧ v ∈ e') then 1 else 0 := by
  classical
  rw [divideEdge_def, (isSingleEdgeDivision_iff_isEdgeSetDivision_singleton.mp
    hdiv).setDegree_eq_divideEdges_add hV u v]; congr 1
  by_cases hc : (u ∈ e' ∧ v ∈ e'') ∨ (u ∈ e'' ∧ v ∈ e')
  · rw [show {x ∈ ({e} : Set (Set V)) | (u ∈ e' ∧ v ∈ e'') ∨ (u ∈ e'' ∧ v ∈ e')} = {e} by
      ext x; simp [hc], Set.ncard_singleton, ite_eq_left hc]
  · rw [show {x ∈ ({e} : Set (Set V)) | (u ∈ e' ∧ v ∈ e'') ∨ (u ∈ e'' ∧ v ∈ e')} = ∅ by
      ext x; simp [hc], Set.ncard_empty, ite_eq_right hc]

/-- Symmetry of `Hypergraph.IsSingleEdgeDivision` in its two parts `e'` and `e''`. -/
theorem IsSingleEdgeDivision.symm {H : Hypergraph V} {e e' e'' : Set V}
    (hdiv : IsSingleEdgeDivision H e e' e'') : IsSingleEdgeDivision H e e'' e' :=
  ⟨hdiv.1, hdiv.2.2.1, hdiv.2.1, hdiv.2.2.2.1.symm, Set.union_comm e'' e' ▸ hdiv.2.2.2.2⟩

/-- Swapping the two parts `e'` and `e''` of a single-edge division preserves adjacency energy. -/
theorem IsSingleEdgeDivision.divideEdge_comm_energy_eq {H : Hypergraph V} (hV : V(H).Finite)
    {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'') :
    MultiHypergraph.energy (divideEdge H hV e e' e'') =
      MultiHypergraph.energy (divideEdge H hV e e'' e') := by
  classical
  let M₁ := divideEdge H hV e e' e''
  let M₂ := divideEdge H hV e e'' e'
  let eqv : M₁.verts ≃ M₂.verts :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hadj : MultiHypergraph.adjMatrix M₁ =
      (MultiHypergraph.adjMatrix M₂).submatrix eqv eqv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [MultiHypergraph.adjMatrix_apply_self M₁, Matrix.submatrix_apply,
        MultiHypergraph.adjMatrix_apply_self M₂]
    · have hij' : eqv i ≠ eqv j := fun h ↦ hij (eqv.injective h)
      rw [MultiHypergraph.adjMatrix_apply_of_ne M₁ hij, Matrix.submatrix_apply,
        MultiHypergraph.adjMatrix_apply_of_ne M₂ hij']
      have h1 := hdiv.setDegree_eq_divideEdge_add hV (i : V) (j : V)
      have h2 := hdiv.symm.setDegree_eq_divideEdge_add hV (i : V) (j : V)
      have hor : (((i : V) ∈ e' ∧ (j : V) ∈ e'') ∨ ((i : V) ∈ e'' ∧ (j : V) ∈ e')) ↔
          (((i : V) ∈ e'' ∧ (j : V) ∈ e') ∨ ((i : V) ∈ e' ∧ (j : V) ∈ e'')) := or_comm
      simp only [hor] at h1
      exact_mod_cast (by omega :
        MultiHypergraph.setDegree (divideEdge H hV e e' e'') {(i : V), (j : V)} =
          MultiHypergraph.setDegree (divideEdge H hV e e'' e') {(i : V), (j : V)})
  rw [MultiHypergraph.energy_eq_nuclearNorm_adjMatrix M₁,
    MultiHypergraph.energy_eq_nuclearNorm_adjMatrix M₂, hadj, Matrix.nuclearNorm_submatrix_equiv]

/-- Benchmark hypergraph on `Fin 10`: vertex set `{0, …, 9}` and hyperedges `{0, 1, 2}`,
`{2, 3, 4, 5, 6, 7}`, and `{7, 8, 9}`. -/
@[expose] def figEx3Hypergraph : Hypergraph (Fin 10) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {2, 3, 4, 5, 6, 7}, {7, 8, 9}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
lemma figEx3Hypergraph_def : figEx3Hypergraph =
    ⟨Set.univ, {{0, 1, 2}, {2, 3, 4, 5, 6, 7}, {7, 8, 9}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem figEx3Hypergraph_vertexSet : V(figEx3Hypergraph) = Set.univ := rfl
@[simp, grind =] theorem mem_figEx3Hypergraph_edgeSet_iff {e : Set (Fin 10)} :
    e ∈ E(figEx3Hypergraph) ↔ e = {0, 1, 2} ∨ e = {2, 3, 4, 5, 6, 7} ∨ e = {7, 8, 9} := Iff.rfl

/-- Validity of the edge division `{2, 3, 4, 5, 6, 7} = {2, 3, 4, 5} ∪ {6, 7}` in
`figEx3Hypergraph`. -/
theorem isSingleEdgeDivision_figEx3Hypergraph :
    IsSingleEdgeDivision figEx3Hypergraph {2, 3, 4, 5, 6, 7} {2, 3, 4, 5} {6, 7} := by
  refine ⟨by simp, ⟨2, by simp⟩, ⟨6, by simp⟩, Set.disjoint_left.mpr ?_, ?_⟩
  · intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
  · ext x; fin_cases x <;> simp

end EdgeDivision

end Hypergraph

/-! ### 2. Bipartite All-Ones Block Matrix -/

namespace Matrix

open _root_.Matrix

section BipartiteOnesBlock

/-- The `(p + q) × (p + q)` bipartite all-ones block matrix `[[0, J_{p × q}], [J_{q × p}, 0]]` on
`Fin p ⊕ Fin q`. -/
@[expose] def bipartiteOnesBlock (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) 0
lemma bipartiteOnesBlock_def (p q : ℕ) :
    bipartiteOnesBlock p q = fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) 0 := rfl

/-- `bipartiteOnesBlock p q` is symmetric for all `p, q : ℕ`. -/
theorem isSymm_bipartiteOnesBlock (p q : ℕ) : (bipartiteOnesBlock p q).IsSymm := by
  ext (i | i) (j | j) <;> simp [bipartiteOnesBlock_def]

/-- `bipartiteOnesBlock p q` is Hermitian for all `p, q : ℕ`. -/
theorem isHermitian_bipartiteOnesBlock (p q : ℕ) : (bipartiteOnesBlock p q).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_bipartiteOnesBlock p q)

/-- Characteristic polynomial of `bipartiteOnesBlock p q` (`1 ≤ p`, `1 ≤ q`):
`X ^ (p + q - 2) * (X ^ 2 - C (p * q))`. -/
theorem charpoly_bipartiteOnesBlock {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (bipartiteOnesBlock p q).charpoly =
      Polynomial.X ^ (p + q - 2) * (Polynomial.X ^ 2 - Polynomial.C ((p : ℝ) * (q : ℝ))) := by
  let L : Matrix (Fin p ⊕ Fin q) (Fin 2) ℝ := Matrix.of fun r c ↦ match r with
    | Sum.inl _ => if c = 0 then 1 else 0 | Sum.inr _ => if c = 1 then 1 else 0
  let R : Matrix (Fin 2) (Fin p ⊕ Fin q) ℝ := Matrix.of fun c s ↦ match s with
    | Sum.inl _ => if c = 1 then 1 else 0 | Sum.inr _ => if c = 0 then 1 else 0
  have hLR : bipartiteOnesBlock p q = L * R := by
    ext (i | i) (j | j) <;> simp [bipartiteOnesBlock_def, L, R, Matrix.mul_apply]
  have hRL : R * L = twoByTwoZeroDiag (q : ℝ) (p : ℝ) 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, L, Matrix.mul_apply, Fintype.sum_sum_type]
  have hcard : Fintype.card (Fin 2) ≤ Fintype.card (Fin p ⊕ Fin q) := by
    simp only [Fintype.card_fin, Fintype.card_sum]; omega
  rw [hLR, charpoly_mul_comm_of_le L R hcard, hRL, charpoly_twoByTwoZeroDiag]
  simp [Fintype.card_sum, mul_comm (q : ℝ) (p : ℝ)]

/-- Eigenvalue multiset of `bipartiteOnesBlock p q` (`1 ≤ p`, `1 ≤ q`): `√(p q)`, `-√(p q)`, and
`p + q - 2` copies of `0`. -/
theorem roots_charpoly_bipartiteOnesBlock {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (bipartiteOnesBlock p q).charpoly.roots = Real.sqrt ((p : ℝ) * (q : ℝ)) ::ₘ
      (-Real.sqrt ((p : ℝ) * (q : ℝ))) ::ₘ Multiset.replicate (p + q - 2) 0 := by
  set s := Real.sqrt ((p : ℝ) * (q : ℝ))
  have hquad : Polynomial.X ^ 2 - Polynomial.C ((p : ℝ) * (q : ℝ)) =
      (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s)) := by
    have hsq : s ^ 2 = (p : ℝ) * (q : ℝ) := Real.sq_sqrt (by positivity)
    rw [← hsq, Polynomial.C_pow]; simp only [map_neg]; ring
  have hne₁ : (Polynomial.X : ℝ[X]) ^ (p + q - 2) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hne₂ : (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [charpoly_bipartiteOnesBlock hp hq, hquad, Polynomial.roots_mul (mul_ne_zero hne₁ hne₂),
    Polynomial.roots_mul hne₂, Polynomial.roots_X_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, add_comm (Multiset.replicate (p + q - 2) 0)]
  simp [Multiset.singleton_add]

/-- The nonzero eigenvalues of `bipartiteOnesBlock p q` (`1 ≤ p`, `1 ≤ q`) are precisely
`√(p q)` and `-√(p q)`. -/
theorem mem_roots_charpoly_bipartiteOnesBlock_iff_of_ne_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {r : ℝ} (hr : r ≠ 0) :
    r ∈ (bipartiteOnesBlock p q).charpoly.roots ↔
      r = Real.sqrt ((p : ℝ) * (q : ℝ)) ∨ r = -Real.sqrt ((p : ℝ) * (q : ℝ)) := by
  rw [roots_charpoly_bipartiteOnesBlock hp hq, Multiset.mem_cons, Multiset.mem_cons,
    Multiset.mem_replicate]
  exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim Or.inr fun ⟨_, h0⟩ ↦ False.elim (hr h0),
    fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)⟩

/-- `√(p q)` has algebraic multiplicity `1` in `(bipartiteOnesBlock p q).charpoly` (`1 ≤ p, q`). -/
theorem rootMultiplicity_charpoly_bipartiteOnesBlock_sqrt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (bipartiteOnesBlock p q).charpoly.rootMultiplicity (Real.sqrt ((p : ℝ) * (q : ℝ))) = 1 := by
  set s := Real.sqrt ((p : ℝ) * (q : ℝ))
  have hs : 0 < s :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  rw [← Polynomial.count_roots, roots_charpoly_bipartiteOnesBlock hp hq,
    Multiset.count_cons_self, Multiset.count_cons_of_ne (by linarith),
    Multiset.count_replicate, ite_eq_right hs.ne'.symm]

/-- `-√(p q)` has algebraic multiplicity `1` in `(bipartiteOnesBlock p q).charpoly` (`1 ≤ p, q`). -/
theorem rootMultiplicity_charpoly_bipartiteOnesBlock_neg_sqrt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (bipartiteOnesBlock p q).charpoly.rootMultiplicity (-Real.sqrt ((p : ℝ) * (q : ℝ))) = 1 := by
  set s := Real.sqrt ((p : ℝ) * (q : ℝ))
  have hs : 0 < s :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  rw [← Polynomial.count_roots, roots_charpoly_bipartiteOnesBlock hp hq,
    Multiset.count_cons_of_ne (by linarith), Multiset.count_cons_self,
    Multiset.count_replicate, ite_eq_right (by linarith)]

/-- Nuclear norm of `bipartiteOnesBlock p q` for all `p, q : ℕ`: `2 * √(p q)`. -/
theorem nuclearNorm_bipartiteOnesBlock (p q : ℕ) :
    nuclearNorm (bipartiteOnesBlock p q) = 2 * Real.sqrt ((p : ℝ) * (q : ℝ)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [show bipartiteOnesBlock 0 q = 0 by
      ext (i | i) (j | j)
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 j
      · simp [bipartiteOnesBlock_def]]; simp
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [show bipartiteOnesBlock p 0 = 0 by
        ext (i | i) (j | j)
        · simp [bipartiteOnesBlock_def]
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i]; simp
    · have hnn : 0 ≤ Real.sqrt ((p : ℝ) * (q : ℝ)) := Real.sqrt_nonneg _
      rw [(isSymm_bipartiteOnesBlock p q).nuclearNorm_eq_sum_abs_eigenvalues,
        ← (isHermitian_bipartiteOnesBlock p q).energy_def,
        (isHermitian_bipartiteOnesBlock p q).energy_eq_charpolyEnergy, charpolyEnergy_def,
        roots_charpoly_bipartiteOnesBlock hp hq]
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate,
        Multiset.sum_replicate, abs_neg, abs_zero, smul_zero, add_zero, abs_of_nonneg hnn]; ring

end BipartiteOnesBlock

end Matrix

/-! ### 3. Single-Edge Division Bound and Isolated Edge Division -/

section SingleAndIsolatedDivision

private lemma abs_nuclearNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    |Matrix.nuclearNorm A - Matrix.nuclearNorm B| ≤ Matrix.nuclearNorm (A - B) := by
  have h1 : Matrix.nuclearNorm A ≤ Matrix.nuclearNorm (A - B) + Matrix.nuclearNorm B := by
    simpa only [sub_add_cancel] using Matrix.nuclearNorm_add_le (A - B) B
  have h2 : Matrix.nuclearNorm B ≤ Matrix.nuclearNorm A + Matrix.nuclearNorm (A - B) := by
    have h := Matrix.nuclearNorm_add_le A (B - A)
    rwa [add_sub_cancel, show B - A = -(A - B) by abel, Matrix.nuclearNorm_neg] at h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def threeWayEquiv {α : Type*} (s₁ s₂ : Set α) [DecidablePred (· ∈ s₁)]
    [DecidablePred (· ∈ s₂)] (hdisj : Disjoint s₁ s₂) :
    (↥s₁ ⊕ ↥s₂) ⊕ {x : α // x ∉ s₁ ∧ x ∉ s₂} ≃ α where
  toFun | Sum.inl (Sum.inl x) => x.1 | Sum.inl (Sum.inr x) => x.1 | Sum.inr x => x.1
  invFun x :=
    if h1 : x ∈ s₁ then Sum.inl (Sum.inl ⟨x, h1⟩)
    else if h2 : x ∈ s₂ then Sum.inl (Sum.inr ⟨x, h2⟩) else Sum.inr ⟨x, ⟨h1, h2⟩⟩
  left_inv
    | Sum.inl (Sum.inl ⟨x, hx⟩) => by simp [hx]
    | Sum.inl (Sum.inr ⟨x, hx⟩) => by simp [Set.disjoint_right.mp hdisj hx, hx]
    | Sum.inr ⟨x, ⟨hx1, hx2⟩⟩ => by simp [hx1, hx2]
  right_inv x := by by_cases h1 : x ∈ s₁ <;> by_cases h2 : x ∈ s₂ <;> simp [h1, h2]

private lemma nuclearNorm_ones_sub_one {k : ℕ} (hk : 1 ≤ k) :
    Matrix.nuclearNorm (Matrix.of fun i j : Fin k ↦ if i = j then (0 : ℝ) else 1) =
      2 * ((k : ℝ) - 1) := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
  have hsym : M.IsSymm := by ext i j; simp [M, eq_comm]
  have hM : M = Matrix.vecMulVec (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin k ↦ (1 : ℝ)) -
      Matrix.scalar (Fin k) 1 := by
    ext i j; by_cases hij : i = j <;> simp [M, hij, Matrix.vecMulVec_apply, Matrix.scalar_apply]
  have hcp : M.charpoly = (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
      (Polynomial.X + Polynomial.C 1) ^ (k - 1) := by
    rw [hM, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec, Fintype.card_fin,
      show ((fun _ : Fin k ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin k ↦ (1 : ℝ))) = (k : ℝ) by simp [dotProduct],
      Polynomial.smul_eq_C_mul]
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.C_1]
    rw [show (Polynomial.X + 1 : ℝ[X]) ^ k = (Polynomial.X + 1) ^ (k - 1) * (Polynomial.X + 1) by
        rw [← pow_succ, Nat.sub_add_cancel hk],
      show Polynomial.C (k : ℝ) = Polynomial.C ((k : ℝ) - 1) + 1 by
        rw [← Polynomial.C_1, ← map_add]; congr 1; ring]; ring
  have hk0 : 0 ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hsym.nuclearNorm_eq_sum_abs_eigenvalues,
    ← (Matrix.isHermitian_iff_isSymm.mpr hsym).energy_def,
    (Matrix.isHermitian_iff_isSymm.mpr hsym).energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero _ (Polynomial.monic_X_add_C 1).ne_zero) hcp,
    Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton,
    Matrix.sum_map_abs_roots_X_add_C_pow, abs_of_nonneg hk0, abs_one, mul_one, hcast, two_mul]

private lemma nuclearNorm_of_isolated_clique_block {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (N : Matrix α α ℝ)
    (hp : 1 ≤ Fintype.card {x : α // p x})
    (hin : ∀ i j : α, p i → p j → N i j = if i = j then 0 else 1)
    (hout : ∀ i j : α, p i → ¬ p j → N i j = 0 ∧ N j i = 0) :
    Matrix.nuclearNorm N = 2 * ((Fintype.card {x : α // p x} : ℝ) - 1) +
      Matrix.nuclearNorm (N.submatrix (Subtype.val : {x : α // ¬ p x} → α)
        (Subtype.val : {x : α // ¬ p x} → α)) := by
  let k := Fintype.card {x : α // p x}
  let Q := {x : α // ¬ p x}
  let eqP : Fin k ≃ {x : α // p x} := (Fintype.equivFin {x : α // p x}).symm
  let eqAll : Fin k ⊕ Q ≃ α := (Equiv.sumCongr eqP (Equiv.refl Q)).trans (Equiv.sumCompl p)
  have hblk : N.submatrix eqAll eqAll =
      Matrix.fromBlocks (Matrix.of fun i j : Fin k ↦ if i = j then (0 : ℝ) else 1)
        (0 : Matrix (Fin k) Q ℝ) (0 : Matrix Q (Fin k) ℝ)
        (N.submatrix (Subtype.val : Q → α) (Subtype.val : Q → α)) := by
    ext (i | i) (j | j)
    · change N (eqP i).1 (eqP j).1 = if i = j then 0 else 1
      rw [hin (eqP i).1 (eqP j).1 (eqP i).2 (eqP j).2]
      simp [Subtype.ext_iff.symm, eqP.injective.eq_iff]
    · exact (hout (eqP i).1 j.1 (eqP i).2 j.2).1
    · exact (hout (eqP j).1 i.1 (eqP j).2 i.2).2
    · rfl
  have hre := Matrix.nuclearNorm_submatrix_equiv eqAll eqAll N
  rw [← hre, hblk, Matrix.nuclearNorm_fromBlocks_zero, nuclearNorm_ones_sub_one hp]

namespace MultiHypergraph

open _root_.MultiHypergraph

variable {V E : Type*}

private noncomputable def divideEdgeAdj (M : MultiHypergraph V E) (e : E) (s₁ s₂ : Finset V) :
    Matrix M.verts M.verts ℝ :=
  (adjMatrix (divideEdge M e s₁ s₂)).submatrix (fun i : M.verts ↦ (⟨i.1, i.2⟩ :
    (divideEdge M e s₁ s₂).verts)) (fun i : M.verts ↦ ⟨i.1, i.2⟩)

private lemma divideEdge_energy_eq_nuclearNorm_divideEdgeAdj (M : MultiHypergraph V E) (e : E)
    (s₁ s₂ : Finset V) [DecidableEq M.verts] :
    energy (divideEdge M e s₁ s₂) = Matrix.nuclearNorm (divideEdgeAdj M e s₁ s₂) := by
  let eqv : M.verts ≃ (divideEdge M e s₁ s₂).verts :=
    ⟨fun i ↦ ⟨i.1, i.2⟩, fun i ↦ ⟨i.1, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : DecidableEq (divideEdge M e s₁ s₂).verts := Classical.decEq _
  have hre := Matrix.nuclearNorm_submatrix_equiv eqv eqv (adjMatrix (divideEdge M e s₁ s₂))
  rw [energy_eq_nuclearNorm_adjMatrix (divideEdge M e s₁ s₂), ← hre]; rfl

private lemma adjMatrix_sub_divideEdgeAdj_apply {M : MultiHypergraph V E} {e : E}
    {s₁ s₂ : Finset V} (hdiv : IsSingleEdgeDivision M e s₁ s₂) (i j : M.verts) :
    (adjMatrix M - divideEdgeAdj M e s₁ s₂) i j =
      by classical exact
        if ((i : V) ∈ s₁ ∧ (j : V) ∈ s₂) ∨ ((i : V) ∈ s₂ ∧ (j : V) ∈ s₁) then 1 else 0 := by
  classical
  rw [Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (((i : V) ∈ s₁ ∧ (i : V) ∈ s₂) ∨ ((i : V) ∈ s₂ ∧ (i : V) ∈ s₁)) := by
      rintro (⟨h1, h2⟩ | ⟨h2, h1⟩) <;> exact Finset.disjoint_left.mp hdiv.2.2.2.1 h1 h2
    rw [adjMatrix_apply_self M, divideEdgeAdj, Matrix.submatrix_apply,
      adjMatrix_apply_self (divideEdge M e s₁ s₂), sub_self, ite_eq_right hnot]
  · have hij' : (⟨i.1, i.2⟩ : (divideEdge M e s₁ s₂).verts) ≠ ⟨j.1, j.2⟩ :=
      fun h ↦ hij (Subtype.ext (Subtype.mk.inj h))
    rw [adjMatrix_apply_of_ne M hij, divideEdgeAdj, Matrix.submatrix_apply,
      adjMatrix_apply_of_ne (divideEdge M e s₁ s₂) hij',
      hdiv.setDegree_eq_divideEdge_add (i : V) (j : V), Nat.cast_add]
    split_ifs <;> simp

/-- Single-edge division energy variation bound on `MultiHypergraph`:
`|energy M - energy (divideEdge M e s₁ s₂)| ≤ 2 * √(|s₁| |s₂|)`. -/
theorem abs_energy_sub_divideEdge_energy_le {M : MultiHypergraph V E} {e : E}
    {s₁ s₂ : Finset V} (hdiv : IsSingleEdgeDivision M e s₁ s₂) :
    |energy M - energy (divideEdge M e s₁ s₂)| ≤ 2 * Real.sqrt ((#s₁ : ℝ) * (#s₂ : ℝ)) := by
  classical
  have hdiv' := isSingleEdgeDivision_iff_isEdgeDivision_singleton.mp hdiv
  have hs₁V : s₁ ⊆ M.verts := hdiv'.subset_verts_left (Finset.mem_singleton_self e)
  have hs₂V : s₂ ⊆ M.verts := hdiv'.subset_verts_right (Finset.mem_singleton_self e)
  let S₁ : Set M.verts := {x : M.verts | (x : V) ∈ s₁}
  let S₂ : Set M.verts := {x : M.verts | (x : V) ∈ s₂}
  let R := {x : M.verts // x ∉ S₁ ∧ x ∉ S₂}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Finset.disjoint_left.mp hdiv.2.2.2.1 hx₁ hx₂
  let eq₁ : Fin #s₁ ≃ ↥S₁ := s₁.equivFin.symm.trans
    ⟨fun x ↦ ⟨⟨x.1, hs₁V x.2⟩, x.2⟩, fun x ↦ ⟨x.1.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eq₂ : Fin #s₂ ≃ ↥S₂ := s₂.equivFin.symm.trans
    ⟨fun x ↦ ⟨⟨x.1, hs₂V x.2⟩, x.2⟩, fun x ↦ ⟨x.1.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqAll : (Fin #s₁ ⊕ Fin #s₂) ⊕ R ≃ M.verts :=
    (Equiv.sumCongr (Equiv.sumCongr eq₁ eq₂) (Equiv.refl R)).trans (threeWayEquiv S₁ S₂ hdisj)
  let D : Matrix M.verts M.verts ℝ := adjMatrix M - divideEdgeAdj M e s₁ s₂
  have hD_sub : D.submatrix eqAll eqAll = Matrix.fromBlocks (Matrix.bipartiteOnesBlock #s₁ #s₂)
      (0 : Matrix (Fin #s₁ ⊕ Fin #s₂) R ℝ) (0 : Matrix R (Fin #s₁ ⊕ Fin #s₂) ℝ) 0 := by
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j
      · simp [Matrix.submatrix_apply, eqAll, threeWayEquiv, D,
          adjMatrix_sub_divideEdgeAdj_apply hdiv, Matrix.bipartiteOnesBlock_def,
          Finset.disjoint_left.mp hdiv.2.2.2.1 (eq₁ i).2,
          Finset.disjoint_left.mp hdiv.2.2.2.1 (eq₁ j).2]
      · simp [Matrix.submatrix_apply, eqAll, threeWayEquiv, D,
          adjMatrix_sub_divideEdgeAdj_apply hdiv, Matrix.bipartiteOnesBlock_def,
          show ((eq₁ i).1 : V) ∈ s₁ from (eq₁ i).2, show ((eq₂ j).1 : V) ∈ s₂ from (eq₂ j).2]
      · simp [Matrix.submatrix_apply, eqAll, threeWayEquiv, D,
          adjMatrix_sub_divideEdgeAdj_apply hdiv, Matrix.bipartiteOnesBlock_def,
          show ((eq₂ i).1 : V) ∈ s₂ from (eq₂ i).2, show ((eq₁ j).1 : V) ∈ s₁ from (eq₁ j).2]
      · simp [Matrix.submatrix_apply, eqAll, threeWayEquiv, D,
          adjMatrix_sub_divideEdgeAdj_apply hdiv, Matrix.bipartiteOnesBlock_def,
          Finset.disjoint_right.mp hdiv.2.2.2.1 (eq₂ i).2,
          Finset.disjoint_right.mp hdiv.2.2.2.1 (eq₂ j).2]
    · rcases i with i | i <;> simp [Matrix.submatrix_apply, eqAll, threeWayEquiv, D,
        adjMatrix_sub_divideEdgeAdj_apply hdiv,
        show (j.1 : V) ∉ s₁ from j.2.1, show (j.1 : V) ∉ s₂ from j.2.2]
    · rcases j with j | j <;> simp [Matrix.submatrix_apply, eqAll, threeWayEquiv, D,
        adjMatrix_sub_divideEdgeAdj_apply hdiv,
        show (i.1 : V) ∉ s₁ from i.2.1, show (i.1 : V) ∉ s₂ from i.2.2]
    · simp [Matrix.submatrix_apply, eqAll, threeWayEquiv, D, adjMatrix_sub_divideEdgeAdj_apply hdiv,
        show (i.1 : V) ∉ s₁ from i.2.1, show (i.1 : V) ∉ s₂ from i.2.2]
  have hre := Matrix.nuclearNorm_submatrix_equiv eqAll eqAll D
  rw [energy_eq_nuclearNorm_adjMatrix M, divideEdge_energy_eq_nuclearNorm_divideEdgeAdj]
  refine (abs_nuclearNorm_sub_le (adjMatrix M) (divideEdgeAdj M e s₁ s₂)).trans_eq ?_
  rw [← hre, hD_sub, Matrix.nuclearNorm_fromBlocks_zero, Matrix.nuclearNorm_zero, add_zero,
    Matrix.nuclearNorm_bipartiteOnesBlock]

/-- Exact energy drop `energy M - energy (divideEdge M e s₁ s₂) = 2` when dividing an isolated
hyperedge `e ∈ M.edges`. -/
theorem energy_sub_divideEdge_energy_of_isolated {M : MultiHypergraph V E} {e : E}
    {s₁ s₂ : Finset V} (hdiv : IsSingleEdgeDivision M e s₁ s₂)
    (hiso : ∀ f ∈ M.edges, f ≠ e → Disjoint (M.inc e) (M.inc f)) :
    energy M - energy (divideEdge M e s₁ s₂) = 2 := by
  classical
  have hdiv' := isSingleEdgeDivision_iff_isEdgeDivision_singleton.mp hdiv
  have hs₁V : s₁ ⊆ M.verts := hdiv'.subset_verts_left (Finset.mem_singleton_self e)
  have hs₂V : s₂ ⊆ M.verts := hdiv'.subset_verts_right (Finset.mem_singleton_self e)
  have hunion_fin : s₁ ∪ s₂ = M.inc e := Finset.coe_inj.mp (by rw [Finset.coe_union, hdiv.2.2.2.2])
  have hcard_inc : #(M.inc e) = #s₁ + #s₂ := by
    rw [← hunion_fin, Finset.card_union_of_disjoint hdiv.2.2.2.1]
  have hcard_sub : ∀ {t : Finset V}, t ⊆ M.verts →
      Fintype.card {x : M.verts // (x : V) ∈ t} = #t := fun {t} ht ↦ by
    let eqv : {x : M.verts // (x : V) ∈ t} ≃ ↥t :=
      ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, ht x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Fintype.card_congr eqv).trans (Fintype.card_coe t)
  have hdeg_in : ∀ {u v : V}, u ∈ M.inc e → v ∈ M.inc e → u ≠ v → setDegree M {u, v} = 1 := by
    intro u v hu hv _
    rw [setDegree_def, Subsingleton.elim (Classical.decPred _) inferInstance, show M.edges.filter
        (fun f ↦ ({u, v} : Set V) ⊆ (M.inc f : Set V)) = {e} by
      ext f; simp only [Finset.mem_filter, Set.insert_subset_iff, Set.singleton_subset_iff,
        Finset.mem_coe, Finset.mem_singleton]
      exact ⟨fun ⟨hf, huf, _⟩ ↦ by_contra fun hfe ↦
        Finset.disjoint_left.mp (hiso f hf hfe) hu huf, fun hfe ↦ hfe ▸ ⟨hdiv.1, hu, hv⟩⟩,
      Finset.card_singleton]
  have hdeg_cross : ∀ {u v : V}, u ∈ M.inc e → v ∉ M.inc e → setDegree M {u, v} = 0 := by
    intro u v hu hv
    rw [setDegree_def, Subsingleton.elim (Classical.decPred _) inferInstance,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf; obtain ⟨hfE, hsub⟩ := Finset.mem_filter.mp hf
    have huf : u ∈ M.inc f := Finset.mem_coe.mp (hsub (Set.mem_insert u {v}))
    have hvf : v ∈ M.inc f := Finset.mem_coe.mp (hsub (Set.mem_insert_of_mem u rfl))
    exact if hfe : f = e then hv (hfe ▸ hvf) else Finset.disjoint_left.mp (hiso f hfE hfe) hu huf
  let A' := divideEdgeAdj M e s₁ s₂
  have hA'_apply : ∀ x y : M.verts, A' x y = adjMatrix M x y -
      if ((x : V) ∈ s₁ ∧ (y : V) ∈ s₂) ∨ ((x : V) ∈ s₂ ∧ (y : V) ∈ s₁) then 1 else 0 :=
    fun x y ↦ by
      have h := adjMatrix_sub_divideEdgeAdj_apply hdiv x y; rw [Matrix.sub_apply] at h; linarith
  have hM_eq : Matrix.nuclearNorm (adjMatrix M) = 2 * ((#(M.inc e) : ℝ) - 1) +
      Matrix.nuclearNorm ((adjMatrix M).submatrix
        (Subtype.val : {x : M.verts // ¬ (x : V) ∈ M.inc e} → M.verts)
        (Subtype.val : {x : M.verts // ¬ (x : V) ∈ M.inc e} → M.verts)) := by
    have hblk := nuclearNorm_of_isolated_clique_block (fun x : M.verts ↦ (x : V) ∈ M.inc e)
      (adjMatrix M)
      (by rw [hcard_sub (M.inc_subset_verts hdiv.1), hcard_inc]; exact
        Nat.le_add_right_of_le (Finset.card_pos.mpr hdiv.2.1))
      (fun i j hi hj ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · rw [adjMatrix_apply_of_ne M hij, hdeg_in hi hj (fun h ↦ hij (Subtype.ext h))]; simp [hij])
      (fun i j hi hj ↦ by
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        rw [adjMatrix_apply_of_ne M hij, adjMatrix_apply_of_ne M hij.symm,
          setDegree_pair_comm M (j : V) (i : V), hdeg_cross hi hj]; simp)
    rwa [hcard_sub (M.inc_subset_verts hdiv.1)] at hblk
  let N₁ : Matrix {x : M.verts // ¬ (x : V) ∈ s₁} {x : M.verts // ¬ (x : V) ∈ s₁} ℝ :=
    A'.submatrix Subtype.val Subtype.val
  have hA'₁ : Matrix.nuclearNorm A' = 2 * ((#s₁ : ℝ) - 1) + Matrix.nuclearNorm N₁ := by
    have hblk := nuclearNorm_of_isolated_clique_block (fun x : M.verts ↦ (x : V) ∈ s₁) A'
      (by rw [hcard_sub hs₁V]; exact Finset.card_pos.mpr hdiv.2.1)
      (fun i j hi hj ↦ by
        rw [hA'_apply]
        have hi2 := Finset.disjoint_left.mp hdiv.2.2.2.1 hi
        have hj2 := Finset.disjoint_left.mp hdiv.2.2.2.1 hj
        by_cases hij : i = j
        · subst hij; simp [hi2]
        · rw [adjMatrix_apply_of_ne M hij, hdeg_in (hunion_fin ▸ Finset.mem_union_left s₂ hi)
            (hunion_fin ▸ Finset.mem_union_left s₂ hj) (fun h ↦ hij (Subtype.ext h))]
          simp [hij, hi2, hj2])
      (fun i j hi hj ↦ by
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        have hi2 := Finset.disjoint_left.mp hdiv.2.2.2.1 hi
        rw [hA'_apply, hA'_apply, adjMatrix_apply_of_ne M hij, adjMatrix_apply_of_ne M hij.symm,
          setDegree_pair_comm M (j : V) (i : V)]
        by_cases hj2 : (j : V) ∈ s₂
        · rw [hdeg_in (hunion_fin ▸ Finset.mem_union_left s₂ hi)
            (hunion_fin ▸ Finset.mem_union_right s₁ hj2) (fun h ↦ hij (Subtype.ext h))]
          simp [hi, hj2]
        · rw [hdeg_cross (hunion_fin ▸ Finset.mem_union_left s₂ hi) fun hm ↦ by
            rw [← hunion_fin, Finset.mem_union] at hm; exact hm.elim hj hj2]
          simp [hi2, hj, hj2])
    rwa [hcard_sub hs₁V] at hblk
  have hcard_s₂ : Fintype.card {y : {x : M.verts // ¬ (x : V) ∈ s₁} // (y.1 : V) ∈ s₂} = #s₂ := by
    let eqv : {y : {x : M.verts // ¬ (x : V) ∈ s₁} // (y.1 : V) ∈ s₂} ≃ ↥s₂ :=
      ⟨fun y ↦ ⟨y.1.1.1, y.2⟩,
        fun y ↦ ⟨⟨⟨y.1, hs₂V y.2⟩, Finset.disjoint_right.mp hdiv.2.2.2.1 y.2⟩, y.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Fintype.card_congr eqv).trans (Fintype.card_coe s₂)
  have hN₁ : Matrix.nuclearNorm N₁ = 2 * ((#s₂ : ℝ) - 1) +
      Matrix.nuclearNorm ((adjMatrix M).submatrix
        (Subtype.val : {x : M.verts // ¬ (x : V) ∈ M.inc e} → M.verts)
        (Subtype.val : {x : M.verts // ¬ (x : V) ∈ M.inc e} → M.verts)) := by
    have hblk := nuclearNorm_of_isolated_clique_block
      (fun y : {x : M.verts // ¬ (x : V) ∈ s₁} ↦ (y.1 : V) ∈ s₂) N₁
      (by rw [hcard_s₂]; exact Finset.card_pos.mpr hdiv.2.2.1)
      (fun i j hi hj ↦ by
        change A' i.1 j.1 = if i = j then 0 else 1; rw [hA'_apply]
        by_cases hij : i = j
        · subst hij; simp [i.2]
        · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
          rw [adjMatrix_apply_of_ne M hij', hdeg_in (hunion_fin ▸ Finset.mem_union_right s₁ hi)
            (hunion_fin ▸ Finset.mem_union_right s₁ hj) (fun h ↦ hij' (Subtype.ext h))]
          simp [hij, i.2, j.2])
      (fun i j hi hj ↦ by
        have hij' : i.1 ≠ j.1 := fun h ↦ hj (h ▸ hi)
        change A' i.1 j.1 = 0 ∧ A' j.1 i.1 = 0
        rw [hA'_apply, hA'_apply, adjMatrix_apply_of_ne M hij', adjMatrix_apply_of_ne M hij'.symm,
          setDegree_pair_comm M (j.1 : V) (i.1 : V),
          hdeg_cross (hunion_fin ▸ Finset.mem_union_right s₁ hi) fun hm ↦ by
            rw [← hunion_fin, Finset.mem_union] at hm; exact hm.elim j.2 hj]
        simp [i.2, j.2, hj])
    let eqR : {y : {x : M.verts // ¬ (x : V) ∈ s₁} // ¬ (y.1 : V) ∈ s₂} ≃
        {x : M.verts // ¬ (x : V) ∈ M.inc e} :=
      ⟨fun y ↦ ⟨y.1.1, fun hm ↦ by
          rw [← hunion_fin, Finset.mem_union] at hm; exact hm.elim y.1.2 y.2⟩,
        fun x ↦ ⟨⟨x.1, fun h1 ↦ x.2 (Finset.mem_coe.mp (hdiv.2.2.2.2 ▸ Set.mem_union_left _ h1))⟩,
          fun h2 ↦ x.2 (Finset.mem_coe.mp (hdiv.2.2.2.2 ▸ Set.mem_union_right _ h2))⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let B₀ : Matrix {x : M.verts // ¬ (x : V) ∈ M.inc e}
        {x : M.verts // ¬ (x : V) ∈ M.inc e} ℝ := (adjMatrix M).submatrix Subtype.val Subtype.val
    let B₁ : Matrix {y : {x : M.verts // ¬ (x : V) ∈ s₁} // ¬ (y.1 : V) ∈ s₂}
        {y : {x : M.verts // ¬ (x : V) ∈ s₁} // ¬ (y.1 : V) ∈ s₂} ℝ :=
      N₁.submatrix Subtype.val Subtype.val
    have hB_eq : B₀.submatrix eqR eqR = B₁ := by
      ext i j; change adjMatrix M i.1.1 j.1.1 = A' i.1.1 j.1.1; rw [hA'_apply]; simp [i.1.2, i.2]
    have hre : Matrix.nuclearNorm B₁ = Matrix.nuclearNorm B₀ := by
      rw [← hB_eq, Matrix.nuclearNorm_submatrix_equiv]
    rw [hcard_s₂] at hblk; exact hblk.trans (congrArg (_ + ·) hre)
  rw [energy_eq_nuclearNorm_adjMatrix M, divideEdge_energy_eq_nuclearNorm_divideEdgeAdj,
    hM_eq, hA'₁, hN₁, hcard_inc]; push_cast; ring

/-- Absolute energy variation `|energy M - energy (divideEdge M e s₁ s₂)| = 2` when dividing an
isolated hyperedge `e ∈ M.edges`. -/
theorem abs_energy_sub_divideEdge_energy_of_isolated {M : MultiHypergraph V E} {e : E}
    {s₁ s₂ : Finset V} (hdiv : IsSingleEdgeDivision M e s₁ s₂)
    (hiso : ∀ f ∈ M.edges, f ≠ e → Disjoint (M.inc e) (M.inc f)) :
    |energy M - energy (divideEdge M e s₁ s₂)| = 2 := by
  rw [energy_sub_divideEdge_energy_of_isolated hdiv hiso]; norm_num

end MultiHypergraph

namespace Hypergraph

open _root_.Hypergraph

variable {V : Type*}

private lemma filter_mem_toFinset_card {H : Hypergraph V} (hV : V(H).Finite) {s : Set V}
    (hs : s ⊆ V(H)) : #(@Finset.filter V (· ∈ s) (Classical.decPred _) hV.toFinset) = s.ncard := by
  have hs_fin : s.Finite := hV.subset hs
  have heq : @Finset.filter V (· ∈ s) (Classical.decPred _) hV.toFinset = hs_fin.toFinset := by
    ext x; rw [@Finset.mem_filter V _ (Classical.decPred _) hV.toFinset, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs h, h⟩⟩
  rw [heq, ← Set.ncard_eq_toFinset_card s hs_fin]

/-- Single-edge division energy variation bound on a finite hypergraph `H`:
`|energy H - MultiHypergraph.energy (divideEdge H hV e e' e'')| ≤ 2 * √(|e'| |e''|)`. -/
theorem abs_energy_sub_divideEdge_energy_le {H : Hypergraph V} (hV : V(H).Finite)
    {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'') :
    |energy H - MultiHypergraph.energy (divideEdge H hV e e' e'')| ≤
      2 * Real.sqrt ((e'.ncard : ℝ) * (e''.ncard : ℝ)) := by
  have he'V : e' ⊆ V(H) := fun x hx ↦
    H.mem_vertexSet_of_mem_edgeSet hdiv.1 (hdiv.2.2.2.2 ▸ Set.mem_union_left _ hx)
  have he''V : e'' ⊆ V(H) := fun x hx ↦
    H.mem_vertexSet_of_mem_edgeSet hdiv.1 (hdiv.2.2.2.2 ▸ Set.mem_union_right _ hx)
  rw [← toMultiHypergraph_energy H hV, divideEdge_eq_toMultiHypergraph_divideEdge hV hdiv.1,
    ← filter_mem_toFinset_card hV he'V, ← filter_mem_toFinset_card hV he''V]
  exact MultiHypergraph.abs_energy_sub_divideEdge_energy_le
    (hdiv.toMultiHypergraph_isSingleEdgeDivision hV)

/-- Exact energy drop `energy H - MultiHypergraph.energy (divideEdge H hV e e' e'') = 2` when
dividing an isolated hyperedge `e ∈ E(H)`. -/
theorem energy_sub_divideEdge_energy_of_isolated {H : Hypergraph V} (hV : V(H).Finite)
    {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'')
    (hiso : ∀ f ∈ E(H), f ≠ e → Disjoint e f) :
    energy H - MultiHypergraph.energy (divideEdge H hV e e' e'') = 2 := by
  rw [← toMultiHypergraph_energy H hV, divideEdge_eq_toMultiHypergraph_divideEdge hV hdiv.1]
  refine MultiHypergraph.energy_sub_divideEdge_energy_of_isolated
    (hdiv.toMultiHypergraph_isSingleEdgeDivision hV) fun f hf hfe ↦ ?_
  have hfE : f ∈ E(H) := (mem_toMultiHypergraph_edges_iff H hV).mp hf
  exact Finset.disjoint_coe.mp (by
    rw [coe_toMultiHypergraph_inc_of_mem H hV hdiv.1, coe_toMultiHypergraph_inc_of_mem H hV hfE]
    exact hiso f hfE hfe)

/-- Absolute energy variation `|energy H - MultiHypergraph.energy (divideEdge H hV e e' e'')| = 2`
when dividing an isolated hyperedge `e ∈ E(H)`. -/
theorem abs_energy_sub_divideEdge_energy_of_isolated {H : Hypergraph V} (hV : V(H).Finite)
    {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'')
    (hiso : ∀ f ∈ E(H), f ≠ e → Disjoint e f) :
    |energy H - MultiHypergraph.energy (divideEdge H hV e e' e'')| = 2 := by
  rw [energy_sub_divideEdge_energy_of_isolated hV hdiv hiso]; norm_num

/-- Equality characterization for an isolated hyperedge `e ∈ E(H)`:
`|energy H - MultiHypergraph.energy (divideEdge H hV e e' e'')| = 2 * √(|e'| |e''|)` iff
`e.ncard = 2`. -/
theorem abs_energy_sub_divideEdge_energy_eq_iff_ncard_eq_two {H : Hypergraph V} (hV : V(H).Finite)
    {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'')
    (hiso : ∀ f ∈ E(H), f ≠ e → Disjoint e f) :
    |energy H - MultiHypergraph.energy (divideEdge H hV e e' e'')| =
        2 * Real.sqrt ((e'.ncard : ℝ) * (e''.ncard : ℝ)) ↔ e.ncard = 2 := by
  have he_fin : e.Finite := H.finite_of_mem_edgeSet hV hdiv.1
  have he'_fin : e'.Finite := he_fin.subset (hdiv.2.2.2.2 ▸ Set.subset_union_left)
  have he''_fin : e''.Finite := he_fin.subset (hdiv.2.2.2.2 ▸ Set.subset_union_right)
  have h1 : 1 ≤ e'.ncard := (Set.ncard_pos he'_fin).mpr hdiv.2.1
  have h2 : 1 ≤ e''.ncard := (Set.ncard_pos he''_fin).mpr hdiv.2.2.1
  have hsum : e.ncard = e'.ncard + e''.ncard := by
    rw [← hdiv.2.2.2.2, Set.ncard_union_eq hdiv.2.2.2.1 he'_fin he''_fin]
  rw [abs_energy_sub_divideEdge_energy_of_isolated hV hdiv hiso]
  constructor
  · intro heq
    have hsqrt : Real.sqrt ((e'.ncard : ℝ) * (e''.ncard : ℝ)) = 1 := by linarith
    have hmul : e'.ncard * e''.ncard = 1 := by
      have hsq := congrArg (· ^ 2) hsqrt
      rw [Real.sq_sqrt (by positivity), one_pow] at hsq; exact_mod_cast hsq
    nlinarith
  · intro he2
    have hc1 : e'.ncard = 1 := by omega
    have hc2 : e''.ncard = 1 := by omega
    simp [hc1, hc2]

end Hypergraph

end SingleAndIsolatedDivision

end Papers.arxiv_2106_07042
