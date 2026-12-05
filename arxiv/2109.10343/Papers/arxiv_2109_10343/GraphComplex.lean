module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare

/-!
# One-Dimensional Simplicial Complex of a Simple Graph and Walk Darts

This module constructs the 1-dimensional abstract simplicial complex associated to a simple graph,
establishes the isomorphism between its first simplicial homology and the kernel of `∂₀`, and
provides path/cycle vertex-pair, dart, and edge-cell decompositions.

## Main declarations

* `Papers.arxiv_2109_10343.graphSimplicialComplex`: the `1`-skeleton of `G.cliqueComplex`.
* `Papers.arxiv_2109_10343.boundary_graphSimplicialComplex_one_eq_zero`,
  `Papers.arxiv_2109_10343.simplicialHomologyOneEquivKer`: vanishing of `∂₁` and the
  `ℤ`-linear equivalence `H₁(G; ℤ) ≃ₗ[ℤ] ker ∂₀`.
* `Papers.arxiv_2109_10343.listPathPairs`, `Papers.arxiv_2109_10343.cyclePairs`,
  `Papers.arxiv_2109_10343.listPathDarts`, `Papers.arxiv_2109_10343.cycleDarts`:
  consecutive pair and dart sequences along graph walks and closed cycles.
* `Papers.arxiv_2109_10343.graphEdgeCell`, `Papers.arxiv_2109_10343.listPathEdgeCells`,
  `Papers.arxiv_2109_10343.cycleEdgeCells`, `Papers.arxiv_2109_10343.cycleEdgeCells_nodup`,
  `Papers.arxiv_2109_10343.cycleDarts_nodup`: `1`-cells along paths and simple cycles.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 2 (lines 93–118): `graphSimplicialComplex`, `simplicialHomologyOneEquivKer`,
    `graphEdgeCell`, `listPathPairs`, `cyclePairs`, `listPathDarts`, `cycleDarts`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti

public section

/-! ### 1. One-Dimensional Simplicial Complex of a Simple Graph -/

section OneDimComplex

variable {ι : Type*}

/-- The `1`-dimensional abstract simplicial complex `G.cliqueComplex.skeleton 1` associated to a
simple graph `G`, whose faces are the nonempty vertex sets of cardinality at most `2` that form
cliques in `G`. -/
def graphSimplicialComplex (G : SimpleGraph ι) : AbstractSimplicialComplex ι :=
  G.cliqueComplex.skeleton 1

/-- Definitional equation for `graphSimplicialComplex`. -/
lemma graphSimplicialComplex_def (G : SimpleGraph ι) :
    graphSimplicialComplex G = G.cliqueComplex.skeleton 1 := by rfl

/-- Membership characterization for `graphSimplicialComplex G`: a finite set `σ` is a face iff it
is nonempty, forms a clique of `G`, and has cardinality at most `2`. -/
@[simp, grind =]
theorem mem_graphSimplicialComplex_iff {G : SimpleGraph ι} {σ : Finset ι} :
    σ ∈ graphSimplicialComplex G ↔ σ.Nonempty ∧ G.IsClique (σ : Set ι) ∧ σ.card ≤ 2 := by
  rw [graphSimplicialComplex_def, AbstractSimplicialComplex.mem_skeleton,
    SimpleGraph.mem_cliqueComplex_iff, and_assoc]

/-- Recovering `G` as the `1`-skeleton of `graphSimplicialComplex G`. -/
@[simp]
theorem oneSkeleton_graphSimplicialComplex (G : SimpleGraph ι) :
    (graphSimplicialComplex G).oneSkeleton = G := by
  rw [graphSimplicialComplex_def, AbstractSimplicialComplex.oneSkeleton_skeleton _ le_rfl,
    SimpleGraph.oneSkeleton_cliqueComplex]

/-- Over `[DecidableEq ι]`, a pair `{u, v}` belongs to `graphSimplicialComplex G` iff `u = v` or
`G.Adj u v`. -/
@[grind =]
theorem pair_mem_graphSimplicialComplex_iff [DecidableEq ι] {G : SimpleGraph ι} {u v : ι} :
    ({u, v} : Finset ι) ∈ graphSimplicialComplex G ↔ u = v ∨ G.Adj u v := by
  rw [mem_graphSimplicialComplex_iff]
  constructor
  · rintro ⟨_, hcl, _⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at hcl
      exact Or.inr (hcl huv)
  · intro h
    refine ⟨Finset.insert_nonempty u {v}, ?_, Finset.card_le_two⟩
    rcases h with rfl | hadj
    · simp
    · rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
      exact fun _ ↦ hadj

/-- Adjacent vertices `u` and `v` in `G` span a `1`-face `{u, v}` of `graphSimplicialComplex G`. -/
theorem pair_mem_graphSimplicialComplex_of_adj [DecidableEq ι] {G : SimpleGraph ι}
    {u v : ι} (h : G.Adj u v) : ({u, v} : Finset ι) ∈ graphSimplicialComplex G :=
  pair_mem_graphSimplicialComplex_iff.mpr (Or.inr h)

/-- A graph `1`-complex `graphSimplicialComplex G` has no `2`-dimensional cells. -/
theorem isEmpty_graphSimplicialComplex_cell_two (G : SimpleGraph ι) :
    IsEmpty ((graphSimplicialComplex G).RealizationCell 2) :=
  ⟨fun c ↦ by
    have hle := (mem_graphSimplicialComplex_iff.mp c.1.2).2.2
    have hcard := c.2
    omega⟩

end OneDimComplex

section HomologyOneEquiv

variable {ι : Type*} [LinearOrder ι]

/-- On `graphSimplicialComplex G`, the boundary map `∂₁` from `2`-chains to `1`-chains vanishes
identically because there are no `2`-cells. -/
@[simp]
theorem boundary_graphSimplicialComplex_one_eq_zero (G : SimpleGraph ι) :
    OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 1 = 0 := by
  have hempty : IsEmpty ((graphSimplicialComplex G).RealizationCell 2) :=
    isEmpty_graphSimplicialComplex_cell_two G
  exact LinearMap.ext fun x ↦ by rw [Subsingleton.eq_zero x, map_zero, LinearMap.zero_apply]

/-- Canonical `ℤ`-linear equivalence `H₁(G; ℤ) ≃ₗ[ℤ] ker ∂₀` identifying the first simplicial
homology of `graphSimplicialComplex G` with the module of `1`-cycles. -/
noncomputable def simplicialHomologyOneEquivKer (G : SimpleGraph ι) :
    (graphSimplicialComplex G).SimplicialHomology ℤ 1 ≃ₗ[ℤ]
      LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0) :=
  Submodule.quotEquivOfEqBot _ (by
    rw [boundary_graphSimplicialComplex_one_eq_zero, LinearMap.range_zero, Submodule.comap_bot,
      Submodule.ker_subtype])

/-- Applying `simplicialHomologyOneEquivKer G` to the quotient class of a `1`-cycle `x` recovers
`x`. -/
@[simp, grind =]
theorem simplicialHomologyOneEquivKer_mk (G : SimpleGraph ι)
    (x : LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0)) :
    simplicialHomologyOneEquivKer G (Submodule.Quotient.mk x) = x := by
  rfl

/-- The inverse of `simplicialHomologyOneEquivKer G` sends a `1`-cycle `x` to its homology
quotient class. -/
@[simp, grind =]
theorem simplicialHomologyOneEquivKer_symm_apply (G : SimpleGraph ι)
    (x : LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0)) :
    (simplicialHomologyOneEquivKer G).symm x = Submodule.Quotient.mk x := by
  rfl

end HomologyOneEquiv

/-! ### 2. Walk Pairs, Darts, and Edge Cells -/

section PairsAndDarts

variable {ι : Type*}

/-- The list of consecutive vertex pairs `(u, v)` along a list `L`. -/
def listPathPairs : List ι → List (ι × ι)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: listPathPairs (v :: rest)

/-- The list of consecutive pairs of the empty list is empty. -/
@[simp, grind =]
lemma listPathPairs_nil : listPathPairs ([] : List ι) = [] := by rfl

/-- The list of consecutive pairs of a singleton list is empty. -/
@[simp, grind =]
lemma listPathPairs_singleton (u : ι) : listPathPairs [u] = [] := by rfl

/-- Recursive unfolding of `listPathPairs` on a list of length at least `2`. -/
@[simp, grind =]
lemma listPathPairs_cons_cons (u v : ι) (rest : List ι) :
    listPathPairs (u :: v :: rest) = (u, v) :: listPathPairs (v :: rest) := by rfl

/-- The cyclic list of consecutive vertex pairs along a nonempty list `C`, ending with the closing
pair `(C.getLast hne, C.head hne)`. -/
def cyclePairs (C : List ι) (hne : C ≠ []) : List (ι × ι) :=
  listPathPairs C ++ [(C.getLast hne, C.head hne)]

/-- Definitional unfolding of `cyclePairs`. -/
lemma cyclePairs_def (C : List ι) (hne : C ≠ []) :
    cyclePairs C hne = listPathPairs C ++ [(C.getLast hne, C.head hne)] := by rfl

/-- Every pair `(u, v)` in `listPathPairs L` satisfies `G.Adj u v` when `L.IsChain G.Adj`. -/
theorem adj_of_mem_listPathPairs {G : SimpleGraph ι} {L : List ι} (hchain : L.IsChain G.Adj)
    {u v : ι} (hmem : (u, v) ∈ listPathPairs L) : G.Adj u v := by
  induction L using List.twoStepInduction with
  | nil => simp at hmem
  | singleton _ => simp at hmem
  | cons_cons a b rest _ ih =>
    have h' := List.isChain_cons_cons.mp hchain
    rw [listPathPairs_cons_cons, List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · cases heq; exact h'.1
    · exact ih b h'.2 hrest

/-- Every pair `(u, v)` in `cyclePairs C hne` satisfies `G.Adj u v` when `C` is a `G.Adj`-chain
with closing edge `hclose`. -/
theorem adj_of_mem_cyclePairs {G : SimpleGraph ι} {C : List ι} (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne))
    {u v : ι} (hmem : (u, v) ∈ cyclePairs C hne) : G.Adj u v := by
  rw [cyclePairs_def, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hpath | heq
  · exact adj_of_mem_listPathPairs hchain hpath
  · cases heq; exact hclose

/-- The list of directed graph darts (`SimpleGraph.Dart`) along a `G.Adj`-chain `L`. -/
def listPathDarts (G : SimpleGraph ι) : (L : List ι) → L.IsChain G.Adj → List G.Dart
  | [], _ => []
  | [_], _ => []
  | u :: v :: rest, h =>
      let h' := List.isChain_cons_cons.mp h
      ⟨(u, v), h'.1⟩ :: listPathDarts G (v :: rest) h'.2

/-- The dart list of the empty list is empty. -/
@[simp, grind =]
lemma listPathDarts_nil (G : SimpleGraph ι) (h : ([] : List ι).IsChain G.Adj) :
    listPathDarts G [] h = [] := by rfl

/-- The dart list of a singleton list is empty. -/
@[simp, grind =]
lemma listPathDarts_singleton (G : SimpleGraph ι) (u : ι) (h : [u].IsChain G.Adj) :
    listPathDarts G [u] h = [] := by rfl

/-- Recursive unfolding of `listPathDarts` on a chain of length at least `2`. -/
@[simp, grind =]
lemma listPathDarts_cons_cons (G : SimpleGraph ι) (u v : ι) (rest : List ι)
    (h : (u :: v :: rest).IsChain G.Adj) :
    listPathDarts G (u :: v :: rest) h =
      ⟨(u, v), (List.isChain_cons_cons.mp h).1⟩ ::
        listPathDarts G (v :: rest) (List.isChain_cons_cons.mp h).2 := by rfl

/-- The list of directed darts along a closed cycle `C`, appending the closing dart from
`C.getLast hne` to `C.head hne`. -/
def cycleDarts (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) : List G.Dart :=
  listPathDarts G C hchain ++ [⟨(C.getLast hne, C.head hne), hclose⟩]

/-- Definitional unfolding of `cycleDarts`. -/
lemma cycleDarts_def (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    cycleDarts G C hne hchain hclose =
      listPathDarts G C hchain ++ [⟨(C.getLast hne, C.head hne), hclose⟩] := by rfl

/-- Mapping `Dart.toProd` over `listPathDarts G L h` recovers `listPathPairs L`. -/
theorem listPathDarts_map_toProd (G : SimpleGraph ι) (L : List ι) (h : L.IsChain G.Adj) :
    (listPathDarts G L h).map SimpleGraph.Dart.toProd = listPathPairs L := by
  induction L using List.twoStepInduction with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons u v rest _ ih =>
    have h' := List.isChain_cons_cons.mp h
    simp [listPathDarts_cons_cons, listPathPairs_cons_cons, ih v h'.2]

/-- Mapping `Dart.toProd` over `cycleDarts G C hne hchain hclose` recovers `cyclePairs C hne`. -/
theorem cycleDarts_map_toProd (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    (cycleDarts G C hne hchain hclose).map SimpleGraph.Dart.toProd = cyclePairs C hne := by
  simp [cycleDarts_def, cyclePairs_def, listPathDarts_map_toProd]

/-- The number of consecutive pairs in `listPathPairs L` is `L.length - 1`. -/
@[simp]
theorem listPathPairs_length (L : List ι) : (listPathPairs L).length = L.length - 1 := by
  induction L using List.twoStepInduction with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons _ _ rest _ ih => simp [ih]

/-- The number of pairs in `cyclePairs C hne` equals `C.length`. -/
@[simp]
theorem cyclePairs_length (C : List ι) (hne : C ≠ []) : (cyclePairs C hne).length = C.length := by
  rw [cyclePairs_def, List.length_append, List.length_singleton, listPathPairs_length]
  have hpos : 1 ≤ C.length := List.length_pos_of_ne_nil hne
  omega

/-- The number of darts in `cycleDarts G C hne hchain hclose` equals `C.length`. -/
@[simp]
theorem cycleDarts_length (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    (cycleDarts G C hne hchain hclose).length = C.length := by
  rw [← List.length_map SimpleGraph.Dart.toProd, cycleDarts_map_toProd, cyclePairs_length]

end PairsAndDarts

section EdgeCells

variable {ι : Type*} [DecidableEq ι]

/-- The `1`-cell of `graphSimplicialComplex G` corresponding to an edge `G.Adj u v`. -/
def graphEdgeCell (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    (graphSimplicialComplex G).RealizationCell 1 :=
  ⟨⟨{u, v}, pair_mem_graphSimplicialComplex_of_adj h⟩, Finset.card_pair h.ne⟩

/-- The underlying vertex finset of `graphEdgeCell G h` is `{u, v}`. -/
@[simp, grind =]
lemma graphEdgeCell_val (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    (graphEdgeCell G h).1.1 = {u, v} := by rfl

/-- Reversing the endpoints of an adjacency proof produces the same `1`-cell. -/
theorem graphEdgeCell_symm (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    graphEdgeCell G h.symm = graphEdgeCell G h :=
  RealizationCell.ext (Finset.pair_comm v u)

/-- Two edge cells are equal if and only if they have the same unordered pair of endpoints. -/
theorem graphEdgeCell_eq_iff (G : SimpleGraph ι) {u₁ v₁ u₂ v₂ : ι}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    graphEdgeCell G h₁ = graphEdgeCell G h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hval : ({u₁, v₁} : Finset ι) = {u₂, v₂} := by
      simpa only [graphEdgeCell_val] using congrArg (fun c ↦ c.1.1) heq
    have hu₁ : u₁ ∈ ({u₂, v₂} : Finset ι) := hval ▸ Finset.mem_insert_self u₁ {v₁}
    have hv₁ : v₁ ∈ ({u₂, v₂} : Finset ι) :=
      hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
    · exact absurd rfl h₁.ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl h₁.ne
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact RealizationCell.ext (Finset.pair_comm u₁ v₁)

/-- The list of `1`-cells traversed along a `G.Adj`-chain `L`. -/
def listPathEdgeCells (G : SimpleGraph ι) :
    (L : List ι) → L.IsChain G.Adj → List ((graphSimplicialComplex G).RealizationCell 1)
  | [], _ => []
  | [_], _ => []
  | _ :: v :: rest, h =>
      let h' := List.isChain_cons_cons.mp h
      graphEdgeCell G h'.1 :: listPathEdgeCells G (v :: rest) h'.2

/-- The edge-cell list of the empty list is empty. -/
@[simp, grind =]
lemma listPathEdgeCells_nil (G : SimpleGraph ι) (h : ([] : List ι).IsChain G.Adj) :
    listPathEdgeCells G [] h = [] := by rfl

/-- The edge-cell list of a singleton list is empty. -/
@[simp, grind =]
lemma listPathEdgeCells_singleton (G : SimpleGraph ι) (u : ι) (h : [u].IsChain G.Adj) :
    listPathEdgeCells G [u] h = [] := by rfl

/-- Recursive unfolding of `listPathEdgeCells` on a chain of length at least `2`. -/
@[simp, grind =]
lemma listPathEdgeCells_cons_cons (G : SimpleGraph ι) (u v : ι) (rest : List ι)
    (h : (u :: v :: rest).IsChain G.Adj) :
    listPathEdgeCells G (u :: v :: rest) h =
      graphEdgeCell G (List.isChain_cons_cons.mp h).1 ::
        listPathEdgeCells G (v :: rest) (List.isChain_cons_cons.mp h).2 := by rfl

/-- The list of `1`-cells traversed around a closed cycle `C`, ending with the closing edge cell. -/
def cycleEdgeCells (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    List ((graphSimplicialComplex G).RealizationCell 1) :=
  listPathEdgeCells G C hchain ++ [graphEdgeCell G hclose]

/-- Definitional unfolding of `cycleEdgeCells`. -/
lemma cycleEdgeCells_def (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    cycleEdgeCells G C hne hchain hclose =
      listPathEdgeCells G C hchain ++ [graphEdgeCell G hclose] := by rfl

/-- Mapping `fun d ↦ graphEdgeCell G d.adj` over `listPathDarts` gives `listPathEdgeCells`. -/
theorem listPathDarts_map_graphEdgeCell (G : SimpleGraph ι) (L : List ι) (h : L.IsChain G.Adj) :
    (listPathDarts G L h).map (fun d ↦ graphEdgeCell G d.adj) = listPathEdgeCells G L h := by
  induction L using List.twoStepInduction with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons u v rest _ ih =>
    have h' := List.isChain_cons_cons.mp h
    simp [listPathDarts_cons_cons, listPathEdgeCells_cons_cons, ih v h'.2]

/-- Mapping `fun d ↦ graphEdgeCell G d.adj` over `cycleDarts` gives `cycleEdgeCells`. -/
theorem cycleDarts_map_graphEdgeCell (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    (cycleDarts G C hne hchain hclose).map (fun d ↦ graphEdgeCell G d.adj) =
      cycleEdgeCells G C hne hchain hclose := by
  simp [cycleDarts_def, cycleEdgeCells_def, listPathDarts_map_graphEdgeCell]

private lemma mem_list_of_mem_listPathEdgeCells {G : SimpleGraph ι} {L : List ι}
    {h : L.IsChain G.Adj} {c : (graphSimplicialComplex G).RealizationCell 1}
    (hc : c ∈ listPathEdgeCells G L h) {w : ι} (hw : w ∈ c.1.1) : w ∈ L := by
  induction L using List.twoStepInduction with
  | nil => simp at hc
  | singleton _ => simp at hc
  | cons_cons a b rest _ ih =>
    have h' := List.isChain_cons_cons.mp h
    rw [listPathEdgeCells_cons_cons, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · rw [graphEdgeCell_val, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem a (ih b hrest)

private lemma listPathEdgeCells_nodup {G : SimpleGraph ι} {L : List ι} (h : L.IsChain G.Adj)
    (hnodup : L.Nodup) : (listPathEdgeCells G L h).Nodup := by
  induction L using List.twoStepInduction with
  | nil => simp
  | singleton _ => simp
  | cons_cons a b rest _ ih =>
    have h' := List.isChain_cons_cons.mp h
    rw [List.nodup_cons] at hnodup
    rw [listPathEdgeCells_cons_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ hnodup.1 ?_, ih b h'.2 hnodup.2⟩
    exact mem_list_of_mem_listPathEdgeCells hmem (by simp)

/-- For a simple cycle `C` (`C.Nodup` and `3 ≤ C.length`), the traversed edge cells
`cycleEdgeCells G C hne hchain hclose` are pairwise distinct (`Nodup`). -/
theorem cycleEdgeCells_nodup (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne))
    (hnodup : C.Nodup) (hlen : 3 ≤ C.length) :
    (cycleEdgeCells G C hne hchain hclose).Nodup := by
  rcases C with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact absurd rfl hne
  · simp at hlen
  · have hrest_ne : rest ≠ [] := by
      intro hr
      subst hr
      simp at hlen
    have hlast : (a :: b :: rest).getLast hne = rest.getLast hrest_ne := by
      simp [List.getLast_cons, hrest_ne]
    have hhead : (a :: b :: rest).head hne = a := rfl
    rw [cycleEdgeCells_def, List.nodup_append]
    refine ⟨listPathEdgeCells_nodup hchain hnodup, List.nodup_singleton _, fun c hc d hmem hcd ↦ ?_⟩
    rw [List.mem_singleton] at hmem
    subst hmem
    subst hcd
    have h' := List.isChain_cons_cons.mp hchain
    rw [listPathEdgeCells_cons_cons, List.mem_cons] at hc
    rcases hc with heq | htail
    · rw [graphEdgeCell_eq_iff, hlast, hhead] at heq
      rcases heq with ⟨hl, _⟩ | ⟨hl, _⟩
      · exact hclose.ne (by rw [hlast, hhead, hl])
      · have hnodup_b := (List.nodup_cons.mp hnodup).2
        have hb_not_mem := (List.nodup_cons.mp hnodup_b).1
        exact hb_not_mem (hl ▸ List.getLast_mem hrest_ne)
    · have ha_mem : a ∈ (graphEdgeCell G hclose).1.1 := by
        rw [graphEdgeCell_val, hhead]
        simp
      have ha_tail := mem_list_of_mem_listPathEdgeCells htail ha_mem
      exact (List.nodup_cons.mp hnodup).1 ha_tail

omit [DecidableEq ι] in
/-- For a simple cycle `C` (`C.Nodup` and `3 ≤ C.length`), the traversed darts
`cycleDarts G C hne hchain hclose` are pairwise distinct (`Nodup`). -/
theorem cycleDarts_nodup (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne))
    (hnodup : C.Nodup) (hlen : 3 ≤ C.length) :
    (cycleDarts G C hne hchain hclose).Nodup := by
  classical
  have hmap := cycleDarts_map_graphEdgeCell G C hne hchain hclose
  have hnd := cycleEdgeCells_nodup G C hne hchain hclose hnodup hlen
  rw [← hmap] at hnd
  exact List.Nodup.of_map _ hnd

end EdgeCells

end

end Papers.arxiv_2109_10343
