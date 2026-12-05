module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.Hall.Finite

/-!
# Auxiliary Bipartite Graph and Dilation-Freeness Matching Criterion

This module formalizes the auxiliary bipartite graph $\mathcal{H}_b(S)$ and the maximum-matching
characterization of dilation-freeness from Guo, Karaca, Azhdari, Kamgarpour, and Ferrari-Trecate
(`arXiv:2104.01850`, Section II-B) under standard Lean axioms:

1. **Auxiliary bipartite graph $\mathcal{H}_b(S)$**:
   `AuxVert V = (V ⊕ V) ⊕ V`, embeddings `leftState`, `leftAct`, and `rightState`, the bipartite
   simple graph `auxBipartiteGraph D S`, and monotonicity in `S` (`auxBipartiteGraph_mono`).
2. **Matchings and maximum matching cardinality**:
   `matchingEdgeCard`, right-perfect matchings `IsRightPerfectMatching`
   (`isRightPerfectMatching_iff_card`), `maxMatchingCard D S` ($\bar{m}(S)$), cardinality bounds,
   attainment (`exists_maxMatching`), and monotonicity (`maxMatchingCard_mono`).
3. **Hall's Marriage Theorem equivalence and dilation-feasible families (Lemma 1)**:
   `isDilationFree_iff_maxMatchingCard_eq`, `DilationFeasible` ($\mathcal{C}_K$),
   `ExtensibleDilationFeasible` ($\tilde{\mathcal{C}}_K$), both parts of Lemma 1
   (`dilationFeasible_iff_maxMatchingCard_eq`, `extensibleDilationFeasible_iff_maxMatchingCard_ge`,
   `extensibleDilationFeasible_iff_maxMatchingCard_ge_of_le`), downward closure and
   matroid-exchange augmentation of $\tilde{\mathcal{C}}_K$, and partner extraction
   `exists_matching_fn_of_isDilationFree`.

## Main declarations

* `AuxVert`, `leftState`, `leftAct`, `rightState`, `auxBipartiteRel`, `auxBipartiteGraph`,
  `auxBipartiteGraph_mono`.
* `matchingEdgeCard`, `IsRightPerfectMatching`, `isRightPerfectMatching_iff_card`,
  `maxMatchingCard`, `matchingEdgeCard_le_card`, `maxMatchingCard_le_card`, `le_maxMatchingCard`,
  `exists_maxMatching`, `maxMatchingCard_mono`.
* `isDilationFree_iff_maxMatchingCard_eq`, `DilationFeasible`, `ExtensibleDilationFeasible`,
  `dilationFeasible_iff_maxMatchingCard_eq`,
  `extensibleDilationFeasible_iff_maxMatchingCard_ge`,
  `extensibleDilationFeasible_iff_maxMatchingCard_ge_of_le`, `extensibleDilationFeasible_subset`,
  `exists_insert_extensibleDilationFeasible`, `dilationFeasible_iff_extensible_of_card_eq`,
  `exists_matching_fn_of_isDilationFree`.

## Source correspondence

* `root.tex`, Section II-B
  (``):
  * Auxiliary bipartite graph $\mathcal{H}_b(S)$ (`root.tex` lines 210–215): `AuxVert`,
    `leftState`, `leftAct`, `rightState`, `auxBipartiteRel`, `auxBipartiteGraph`,
    `matchingEdgeCard`, `IsRightPerfectMatching`, `maxMatchingCard`.
  * Lemma 1 (`Dilation-freeness check`, `root.tex` lines 215–221):
    `isDilationFree_iff_maxMatchingCard_eq`, `DilationFeasible`, `ExtensibleDilationFeasible`,
    `dilationFeasible_iff_maxMatchingCard_eq`,
    `extensibleDilationFeasible_iff_maxMatchingCard_ge`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2104_01850

/-! ### Auxiliary bipartite graph $\mathcal{H}_b(S)$ -/

section AuxiliaryGraph
variable {V : Type*}

/-- Vertex type `(V ⊕ V) ⊕ V` of the auxiliary bipartite graph $\mathcal{H}_b(S)$:
`leftState v` represents $v \in V$, `leftAct v` represents the actuator copy $v'' \in V''$, and
`rightState v` represents $v' \in V'$. -/
abbrev AuxVert (V : Type*) := (V ⊕ V) ⊕ V

/-- Left state vertex $v_i \in V$ in $\mathcal{H}_b(S)$. -/
def leftState (v : V) : AuxVert V := .inl (.inl v)

/-- Definitional unfolding of `leftState`. -/
lemma leftState_def (v : V) : leftState v = (.inl (.inl v) : AuxVert V) := by
  unfold leftState; rfl

/-- `leftState` is injective. -/
@[simp]
theorem leftState_injective : Injective (leftState (V := V)) := fun _ _ h ↦ by
  rw [leftState_def, leftState_def] at h
  cases h
  rfl

/-- Left actuator-copy vertex $v''_k \in V''$ in $\mathcal{H}_b(S)$. -/
def leftAct (v : V) : AuxVert V := .inl (.inr v)

/-- Definitional unfolding of `leftAct`. -/
lemma leftAct_def (v : V) : leftAct v = (.inl (.inr v) : AuxVert V) := by
  unfold leftAct; rfl

/-- `leftAct` is injective. -/
@[simp]
theorem leftAct_injective : Injective (leftAct (V := V)) := fun _ _ h ↦ by
  rw [leftAct_def, leftAct_def] at h
  cases h
  rfl

/-- Right state-copy vertex $v'_j \in V'$ in $\mathcal{H}_b(S)$. -/
def rightState (v : V) : AuxVert V := .inr v

/-- Definitional unfolding of `rightState`. -/
lemma rightState_def (v : V) : rightState v = (.inr v : AuxVert V) := by
  unfold rightState; rfl

/-- `rightState` is injective. -/
@[simp]
theorem rightState_injective : Injective (rightState (V := V)) := fun _ _ h ↦ by
  rw [rightState_def, rightState_def] at h
  cases h
  rfl

/-- Raw asymmetric adjacency for the auxiliary bipartite graph $\mathcal{H}_b(S)$. -/
def auxBipartiteRel (D : Digraph V) (S : Finset V) : AuxVert V → AuxVert V → Prop
  | .inl (.inl i), .inr j => D.Adj i j
  | .inl (.inr k), .inr j => k ∈ S ∧ k = j
  | _, _ => False

/-- The auxiliary undirected bipartite graph $\mathcal{H}_b(S) = (V \cup S'', V', \mathsf{E} \cup
\mathsf{E}_S)$ on `AuxVert V`: `leftState i` is adjacent to `rightState j` iff `D.Adj i j`, and
`leftAct k` is adjacent to `rightState k` iff `k ∈ S`. -/
def auxBipartiteGraph (D : Digraph V) (S : Finset V) : SimpleGraph (AuxVert V) where
  Adj x y := auxBipartiteRel D S x y ∨ auxBipartiteRel D S y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by
    rintro ((i | k) | j) (h | h) <;> cases h⟩

/-- Adjacency between `leftState i` and `rightState j` in `auxBipartiteGraph D S`. -/
@[simp, grind =]
theorem auxBipartiteGraph_adj_leftState_rightState (D : Digraph V) (S : Finset V) (i j : V) :
    (auxBipartiteGraph D S).Adj (leftState i) (rightState j) ↔ D.Adj i j := by
  simp [auxBipartiteGraph, auxBipartiteRel, leftState, rightState]

/-- Adjacency between `leftAct k` and `rightState j` in `auxBipartiteGraph D S`. -/
@[simp, grind =]
theorem auxBipartiteGraph_adj_leftAct_rightState (D : Digraph V) (S : Finset V) (k j : V) :
    (auxBipartiteGraph D S).Adj (leftAct k) (rightState j) ↔ k ∈ S ∧ k = j := by
  simp [auxBipartiteGraph, auxBipartiteRel, leftAct, rightState]

/-- No edge in `auxBipartiteGraph D S` joins two left vertices. -/
@[simp]
theorem not_auxBipartiteGraph_adj_inl (D : Digraph V) (S : Finset V) (a b : V ⊕ V) :
    ¬ (auxBipartiteGraph D S).Adj (.inl a) (.inl b) := by
  rcases a with i | k <;> rcases b with i' | k' <;>
    simp [auxBipartiteGraph, auxBipartiteRel]

/-- No edge in `auxBipartiteGraph D S` joins two right vertices. -/
@[simp]
theorem not_auxBipartiteGraph_adj_rightState (D : Digraph V) (S : Finset V) (i j : V) :
    ¬ (auxBipartiteGraph D S).Adj (rightState i) (rightState j) := by
  simp [auxBipartiteGraph, auxBipartiteRel, rightState]

/-- `auxBipartiteGraph D S` is monotone in `S`. -/
theorem auxBipartiteGraph_mono {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    auxBipartiteGraph D S₁ ≤ auxBipartiteGraph D S₂ := by
  intro x y h
  rcases x with (i | k) | j <;> rcases y with (i' | k') | j' <;>
    simp only [auxBipartiteGraph, auxBipartiteRel, or_false, false_or] at h ⊢
  · exact h
  · exact ⟨hsub h.1, h.2⟩
  · exact h
  · exact ⟨hsub h.1, h.2⟩

end AuxiliaryGraph

/-! ### Matchings, right-perfect matchings, and maximum matching cardinality -/

section MatchingTheory
variable {V : Type*}

/-- Number of edges in a subgraph `M` of `auxBipartiteGraph D S`. -/
noncomputable def matchingEdgeCard (D : Digraph V) (S : Finset V)
    (M : (auxBipartiteGraph D S).Subgraph) : ℕ :=
  M.edgeSet.ncard

/-- Definitional unfolding of `matchingEdgeCard`. -/
lemma matchingEdgeCard_def (D : Digraph V) (S : Finset V)
    (M : (auxBipartiteGraph D S).Subgraph) :
    matchingEdgeCard D S M = M.edgeSet.ncard := by
  unfold matchingEdgeCard; rfl

/-- A subgraph `M` of `auxBipartiteGraph D S` is a *right-perfect matching* (covering $V'$)
if `M` is a matching and every right vertex `rightState j` belongs to `M.verts`. -/
def IsRightPerfectMatching (D : Digraph V) (S : Finset V)
    (M : (auxBipartiteGraph D S).Subgraph) : Prop :=
  M.IsMatching ∧ ∀ j : V, rightState j ∈ M.verts

/-- Definitional unfolding of `IsRightPerfectMatching`. -/
lemma isRightPerfectMatching_def (D : Digraph V) (S : Finset V)
    (M : (auxBipartiteGraph D S).Subgraph) :
    IsRightPerfectMatching D S M =
      (M.IsMatching ∧ ∀ j : V, rightState j ∈ M.verts) := by
  unfold IsRightPerfectMatching; rfl

/-- Cardinality $\bar{m}(S)$ of a maximum matching in the auxiliary bipartite graph
$\mathcal{H}_b(S)$. -/
noncomputable def maxMatchingCard (D : Digraph V) (S : Finset V) : ℕ :=
  sSup {m : ℕ | ∃ M : (auxBipartiteGraph D S).Subgraph,
    M.IsMatching ∧ matchingEdgeCard D S M = m}

/-- Definitional unfolding of `maxMatchingCard`. -/
lemma maxMatchingCard_def (D : Digraph V) (S : Finset V) :
    maxMatchingCard D S =
      sSup {m : ℕ | ∃ M : (auxBipartiteGraph D S).Subgraph,
        M.IsMatching ∧ matchingEdgeCard D S M = m} := by
  unfold maxMatchingCard; rfl

/-- If the edges of a subgraph `M` of `auxBipartiteGraph D S` are covered by the pairs
`(.inl (f u), rightState u.1)` for `u : U`, then `matchingEdgeCard D S M = U.card`. -/
private theorem card_edgeSet_of_rightPartner {D : Digraph V} {S : Finset V}
    {M : (auxBipartiteGraph D S).Subgraph} (U : Finset V) (f : U → V ⊕ V)
    (hcov : ∀ x y, M.Adj x y →
      (∃ u : U, x = .inl (f u) ∧ y = rightState u.1) ∨
      (∃ u : U, x = rightState u.1 ∧ y = .inl (f u)))
    (hf : ∀ u : U, M.Adj (.inl (f u)) (rightState u.1)) :
    matchingEdgeCard D S M = U.card := by
  classical
  have hbij : Set.BijOn (fun u : U ↦ s((Sum.inl (f u) : AuxVert V), rightState u.1))
      Set.univ M.edgeSet := by
    refine ⟨fun u _ ↦ M.mem_edgeSet.mpr (hf u), fun u₁ _ u₂ _ h ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Sym2.eq_iff] at h
      rcases h with ⟨-, hr⟩ | ⟨h₁, -⟩
      · exact Subtype.ext (rightState_injective hr)
      · rw [rightState_def] at h₁
        cases h₁
    · induction e using Sym2.ind with
      | _ x y =>
        rw [Subgraph.mem_edgeSet] at he
        rcases hcov x y he with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · exact ⟨u, Set.mem_univ u, rfl⟩
        · exact ⟨u, Set.mem_univ u, Sym2.eq_swap⟩
  rw [matchingEdgeCard_def, ← hbij.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Extract the matched right-endpoint set `U : Finset V` and injective left-partner map
`f : U → V ⊕ V` from any matching `M` in `auxBipartiteGraph D S`. -/
private theorem exists_inj_of_matching [Finite V] {D : Digraph V} {S : Finset V}
    {M : (auxBipartiteGraph D S).Subgraph} (hM : M.IsMatching) :
    ∃ (U : Finset V) (f : U → V ⊕ V),
      (∀ j : V, j ∈ U ↔ rightState j ∈ M.verts) ∧
      U.card = matchingEdgeCard D S M ∧ Injective f ∧
      ∀ u : U, M.Adj (.inl (f u)) (rightState u.1) := by
  have := Fintype.ofFinite V
  classical
  let U : Finset V := Finset.univ.filter fun j : V ↦ rightState j ∈ M.verts
  have hmemU : ∀ j : V, j ∈ U ↔ rightState j ∈ M.verts := fun j ↦ by simp [U]
  have hex : ∀ j ∈ U, ∃ x : V ⊕ V, M.Adj (.inl x) (rightState j) := by
    intro j hj
    obtain ⟨z, hz, -⟩ := hM ((hmemU j).mp hj)
    rcases z with x | j'
    · exact ⟨x, hz.symm⟩
    · exact (not_auxBipartiteGraph_adj_rightState D S j j' (M.adj_sub hz)).elim
  choose f hf using fun u : U ↦ hex u.1 u.2
  have hinj : Injective f := fun u₁ u₂ hfeq ↦
    Subtype.ext (rightState_injective (hM.eq_of_adj_left (hf u₁) (hfeq ▸ hf u₂)))
  refine ⟨U, f, hmemU, ?_, hinj, hf⟩
  refine (card_edgeSet_of_rightPartner U f (fun x y he ↦ ?_) hf).symm
  have hadj := M.adj_sub he
  rcases x with a | j
  · rcases y with b | j'
    · exact (not_auxBipartiteGraph_adj_inl D S a b hadj).elim
    · have hj' : j' ∈ U := (hmemU j').mpr (M.edge_vert he.symm)
      exact Or.inl ⟨⟨j', hj'⟩,
        congrArg Sum.inl (Sum.inl.inj (hM.eq_of_adj_right he (hf ⟨j', hj'⟩))), rfl⟩
  · rcases y with b | j'
    · have hj : j ∈ U := (hmemU j).mpr (M.edge_vert he)
      exact Or.inr ⟨⟨j, hj⟩, rfl,
        congrArg Sum.inl (Sum.inl.inj (hM.eq_of_adj_right he.symm (hf ⟨j, hj⟩)))⟩
    · exact (not_auxBipartiteGraph_adj_rightState D S j j' hadj).elim

/-- A subgraph `M` of `auxBipartiteGraph D S` is a right-perfect matching if and only if
`M` is a matching with `Fintype.card V` edges. -/
theorem isRightPerfectMatching_iff_card [Fintype V] {D : Digraph V} {S : Finset V}
    {M : (auxBipartiteGraph D S).Subgraph} :
    IsRightPerfectMatching D S M ↔ M.IsMatching ∧ matchingEdgeCard D S M = Fintype.card V := by
  rw [isRightPerfectMatching_def]
  constructor
  · rintro ⟨hM, hcov⟩
    obtain ⟨U, -, hmemU, hcard, -⟩ := exists_inj_of_matching hM
    have hU : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ (hmemU j).mpr (hcov j)
    exact ⟨hM, by rw [← hcard, hU, Finset.card_univ]⟩
  · rintro ⟨hM, hcard⟩
    obtain ⟨U, -, hmemU, hUcard, -⟩ := exists_inj_of_matching hM
    have hU : U = Finset.univ := Finset.eq_univ_of_card U (hUcard.trans hcard)
    exact ⟨hM, fun j ↦ (hmemU j).mp (hU ▸ Finset.mem_univ j)⟩

/-- Every matching in `auxBipartiteGraph D S` has at most `Fintype.card V` edges, because each
edge has a unique right endpoint `rightState j` (`j : V`). -/
theorem matchingEdgeCard_le_card [Fintype V] {D : Digraph V} {S : Finset V}
    {M : (auxBipartiteGraph D S).Subgraph} (hM : M.IsMatching) :
    matchingEdgeCard D S M ≤ Fintype.card V := by
  obtain ⟨U, -, -, hcard, -⟩ := exists_inj_of_matching hM
  rw [← hcard]
  exact Finset.card_le_univ U

/-- The set of matching cardinalities in `auxBipartiteGraph D S` is bounded above on finite `V`. -/
theorem bddAbove_matchingCard [Finite V] (D : Digraph V) (S : Finset V) :
    BddAbove {m : ℕ | ∃ M : (auxBipartiteGraph D S).Subgraph,
      M.IsMatching ∧ matchingEdgeCard D S M = m} := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, by rintro m ⟨M, hM, rfl⟩; exact matchingEdgeCard_le_card hM⟩

/-- The set of matching cardinalities in `auxBipartiteGraph D S` is nonempty (via the empty
subgraph `⊥`). -/
theorem nonempty_matchingCard (D : Digraph V) (S : Finset V) :
    {m : ℕ | ∃ M : (auxBipartiteGraph D S).Subgraph,
      M.IsMatching ∧ matchingEdgeCard D S M = m}.Nonempty :=
  ⟨0, ⊥, fun _ hv ↦ by simp at hv, by simp [matchingEdgeCard_def]⟩

/-- `maxMatchingCard D S` never exceeds `Fintype.card V`. -/
theorem maxMatchingCard_le_card [Fintype V] (D : Digraph V) (S : Finset V) :
    maxMatchingCard D S ≤ Fintype.card V :=
  csSup_le (nonempty_matchingCard D S) (by rintro m ⟨M, hM, rfl⟩; exact matchingEdgeCard_le_card hM)

/-- Every matching `M` in `auxBipartiteGraph D S` certifies
`matchingEdgeCard D S M ≤ maxMatchingCard D S`. -/
theorem le_maxMatchingCard [Finite V] {D : Digraph V} {S : Finset V}
    {M : (auxBipartiteGraph D S).Subgraph} (hM : M.IsMatching) :
    matchingEdgeCard D S M ≤ maxMatchingCard D S :=
  le_csSup (bddAbove_matchingCard D S) ⟨M, hM, rfl⟩

/-- There exists a matching in `auxBipartiteGraph D S` realizing `maxMatchingCard D S`. -/
theorem exists_maxMatching [Finite V] (D : Digraph V) (S : Finset V) :
    ∃ M : (auxBipartiteGraph D S).Subgraph,
      M.IsMatching ∧ matchingEdgeCard D S M = maxMatchingCard D S :=
  Nat.sSup_mem (nonempty_matchingCard D S) (bddAbove_matchingCard D S)

/-- `maxMatchingCard` is monotone in `S`. -/
theorem maxMatchingCard_mono [Finite V] {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    maxMatchingCard D S₁ ≤ maxMatchingCard D S₂ := by
  obtain ⟨M, hM, hcard⟩ := exists_maxMatching D S₁
  rw [← hcard]
  let M' : (auxBipartiteGraph D S₂).Subgraph :=
    { verts := M.verts
      Adj := M.Adj
      adj_sub := fun h ↦ auxBipartiteGraph_mono hsub (M.adj_sub h)
      edge_vert := M.edge_vert
      symm := M.symm }
  have hM' : M'.IsMatching := hM
  have hcard' : matchingEdgeCard D S₂ M' = matchingEdgeCard D S₁ M := by
    simp only [matchingEdgeCard_def]
    rfl
  rw [← hcard']
  exact le_maxMatchingCard hM'

end MatchingTheory

/-! ### Hall's Marriage Theorem equivalence and dilation-feasible families (Lemma 1) -/

section DilationCheck
variable {V : Type*}

/-- Construct a matching in `auxBipartiteGraph D S` of cardinality `U.card` from an injective map
`f : U → V ⊕ V` selecting valid left neighbors of `rightState u` for each `u ∈ U`. -/
private theorem exists_matching_of_inj (D : Digraph V) (S : Finset V)
    (U : Finset V) (f : U → V ⊕ V) (hinj : Injective f)
    (hadj : ∀ u : U, (auxBipartiteGraph D S).Adj (.inl (f u)) (rightState u.1)) :
    ∃ M : (auxBipartiteGraph D S).Subgraph, M.IsMatching ∧ matchingEdgeCard D S M = U.card := by
  let M : (auxBipartiteGraph D S).Subgraph :=
    { verts := (Set.range fun u : U ↦ (Sum.inl (f u) : AuxVert V)) ∪
               (Set.range fun u : U ↦ rightState u.1)
      Adj := fun x y ↦
        (∃ u : U, x = .inl (f u) ∧ y = rightState u.1) ∨
        (∃ u : U, x = rightState u.1 ∧ y = .inl (f u))
      adj_sub := by
        rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
        · exact hadj u
        · exact (hadj u).symm
      edge_vert := by
        rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
        · exact .inl ⟨u, rfl⟩
        · exact .inr ⟨u, rfl⟩
      symm := ⟨by
        rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
        · exact .inr ⟨u, rfl, rfl⟩
        · exact .inl ⟨u, rfl, rfl⟩⟩ }
  have hM : M.IsMatching := by
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · refine ⟨rightState u.1, Or.inl ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', h1, rfl⟩ | ⟨u', h2, _⟩)
      · rw [hinj (Sum.inl.inj h1)]
      · rw [rightState_def] at h2
        cases h2
    · refine ⟨.inl (f u), Or.inr ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', h1, _⟩ | ⟨u', h2, rfl⟩)
      · dsimp only at h1
        rw [rightState_def] at h1
        cases h1
      · rw [Subtype.ext (rightState_injective h2)]
  exact ⟨M, hM, card_edgeSet_of_rightPartner U f (fun _ _ h ↦ h) fun u ↦ Or.inl ⟨u, rfl, rfl⟩⟩

/-- Extract a full right-covering partner map `f : V → V ⊕ V` when
`maxMatchingCard D S = Fintype.card V`. -/
private theorem exists_fn_of_maxMatchingCard_eq [Fintype V] {D : Digraph V} {S : Finset V}
    (hmax : maxMatchingCard D S = Fintype.card V) :
    ∃ f : V → V ⊕ V, Injective f ∧
      ∀ u : V, (auxBipartiteGraph D S).Adj (.inl (f u)) (rightState u) := by
  obtain ⟨M, hM, hMcard⟩ := exists_maxMatching D S
  obtain ⟨W, f₀, -, hWcard, hinj₀, hadj₀⟩ := exists_inj_of_matching hM
  have hWuniv : W = Finset.univ := Finset.eq_univ_of_card W (hWcard.trans (hMcard.trans hmax))
  exact ⟨fun u ↦ f₀ ⟨u, hWuniv ▸ Finset.mem_univ u⟩,
    fun _ _ h ↦ Subtype.mk.inj (hinj₀ h),
    fun u ↦ M.adj_sub (hadj₀ ⟨u, hWuniv ▸ Finset.mem_univ u⟩)⟩

/-- Certify `maxMatchingCard D S = Fintype.card V` from an injective partner map
`f : V → V ⊕ V`. -/
private theorem maxMatchingCard_eq_card_of_fn [Fintype V] {D : Digraph V} {S : Finset V}
    (f : V → V ⊕ V) (hinj : Injective f)
    (hadj : ∀ u : V, (auxBipartiteGraph D S).Adj (.inl (f u)) (rightState u)) :
    maxMatchingCard D S = Fintype.card V := by
  obtain ⟨M, hM, hcard⟩ := exists_matching_of_inj D S Finset.univ
    (fun u : {x : V // x ∈ (Finset.univ : Finset V)} ↦ f u.1)
    (fun _ _ h ↦ Subtype.ext (hinj h)) (fun u ↦ hadj u.1)
  rw [Finset.card_univ] at hcard
  exact le_antisymm (maxMatchingCard_le_card D S) (hcard ▸ le_maxMatchingCard hM)

/-- Hall's Marriage Theorem equivalence: `(D, S)` is dilation-free if and only if
`auxBipartiteGraph D S` admits a matching covering all `Fintype.card V` right vertices. -/
theorem isDilationFree_iff_maxMatchingCard_eq [Fintype V] (D : Digraph V)
    (S : Finset V) : IsDilationFree D S ↔ maxMatchingCard D S = Fintype.card V := by
  classical
  rw [isDilationFree_iff_card]
  let N : V → Finset (V ⊕ V) := fun u ↦
    Finset.univ.filter fun x : V ⊕ V ↦ (auxBipartiteGraph D S).Adj (.inl x) (rightState u)
  have hN_card : ∀ U : Finset V,
      (U.biUnion N).card = (stateInNeighbors D U).card + (S ∩ U).card := by
    intro U
    have hdisj : Disjoint ((stateInNeighbors D U).image Sum.inl) ((S ∩ U).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨w, -, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨s, -, h⟩
      cases h
    have hunion : U.biUnion N =
        (stateInNeighbors D U).image Sum.inl ∪ (S ∩ U).image Sum.inr := by
      ext x
      simp only [N, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, mem_stateInNeighbors, Finset.mem_inter]
      rcases x with w | s
      · simp only [← leftState_def, auxBipartiteGraph_adj_leftState_rightState, reduceCtorEq,
          and_false, exists_false, Sum.inl.injEq, exists_eq_right, or_false]
      · simp only [← leftAct_def, auxBipartiteGraph_adj_leftAct_rightState, reduceCtorEq,
          and_false, exists_false, Sum.inr.injEq, exists_eq_right, false_or]
        exact ⟨fun ⟨u, hu, hs, hsu⟩ ↦ ⟨hsu ▸ hs, hsu ▸ hu⟩, fun ⟨hs, hu⟩ ↦ ⟨s, hu, hs, rfl⟩⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  constructor
  · intro hdf
    have hhall : ∀ U : Finset V, U.card ≤ (U.biUnion N).card :=
      fun U ↦ (hdf U).trans (hN_card U).ge
    obtain ⟨f, hinj, hmem⟩ := HallMarriageTheorem.hall_hard_inductive hhall
    exact maxMatchingCard_eq_card_of_fn f hinj fun u ↦ (Finset.mem_filter.mp (hmem u)).2
  · intro hmax U
    obtain ⟨f, hinj, hadj⟩ := exists_fn_of_maxMatchingCard_eq hmax
    have hsub : U.image f ⊆ U.biUnion N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj u⟩⟩
    rw [← hN_card U, ← Finset.card_image_of_injective U hinj]
    exact Finset.card_le_card hsub

/-- The family $\mathcal{C}_K$ of `K`-element actuator sets rendering `(D, S)` dilation-free. -/
def DilationFeasible [Fintype V] (D : Digraph V) (K : ℕ) (S : Finset V) : Prop :=
  S.card = K ∧ IsDilationFree D S

/-- Definitional unfolding of `DilationFeasible`. -/
lemma dilationFeasible_def [Fintype V] (D : Digraph V) (K : ℕ) (S : Finset V) :
    DilationFeasible D K S = (S.card = K ∧ IsDilationFree D S) := by
  unfold DilationFeasible; rfl

/-- The family $\tilde{\mathcal{C}}_K$ of subsets `Ω ⊆ V` extensible to some
$S \in \mathcal{C}_K$. -/
def ExtensibleDilationFeasible [Fintype V] (D : Digraph V) (K : ℕ) (Ω : Finset V) : Prop :=
  ∃ S : Finset V, DilationFeasible D K S ∧ Ω ⊆ S

/-- Definitional unfolding of `ExtensibleDilationFeasible`. -/
lemma extensibleDilationFeasible_def [Fintype V] (D : Digraph V) (K : ℕ) (Ω : Finset V) :
    ExtensibleDilationFeasible D K Ω = (∃ S : Finset V, DilationFeasible D K S ∧ Ω ⊆ S) := by
  unfold ExtensibleDilationFeasible; rfl

/-- **Lemma 1(i) (Dilation-freeness check)**: $S \in \mathcal{C}_K$ if and only if $|S| = K$ and
the maximum matching cardinality in $\mathcal{H}_b(S)$ equals $n = |V|$. -/
theorem dilationFeasible_iff_maxMatchingCard_eq [Fintype V] (D : Digraph V)
    (K : ℕ) (S : Finset V) :
    DilationFeasible D K S ↔ S.card = K ∧ maxMatchingCard D S = Fintype.card V := by
  simp only [dilationFeasible_def, isDilationFree_iff_maxMatchingCard_eq]

/-- **Lemma 1(ii) (Dilation-freeness check)**: $\Omega \in \tilde{\mathcal{C}}_K$ if and only if
$|\Omega| \le K \le n$ and $\bar{m}(\Omega) \ge n - K + |\Omega|$. -/
theorem extensibleDilationFeasible_iff_maxMatchingCard_ge [Fintype V]
    (D : Digraph V) (K : ℕ) (Ω : Finset V) :
    ExtensibleDilationFeasible D K Ω ↔
      K ≤ Fintype.card V ∧ Ω.card ≤ K ∧ Fintype.card V - K + Ω.card ≤ maxMatchingCard D Ω := by
  classical
  constructor
  · rintro ⟨S, ⟨hScard, hSdf⟩, hsub⟩
    have hKn : K ≤ Fintype.card V := hScard ▸ Finset.card_le_univ S
    have hΩK : Ω.card ≤ K := hScard ▸ Finset.card_le_card hsub
    obtain ⟨f, hinj, hadj⟩ :=
      exists_fn_of_maxMatchingCard_eq ((isDilationFree_iff_maxMatchingCard_eq D S).mp hSdf)
    let U' : Finset V := Finset.univ.filter fun u ↦ ∀ k ∈ S \ Ω, f u ≠ .inr k
    have hadjU' : ∀ u : U', (auxBipartiteGraph D Ω).Adj (.inl (f u.1)) (rightState u.1) := by
      intro u
      have hu := Finset.mem_filter.mp u.2
      have hadju := hadj u.1
      rcases hfu : f u.1 with w | k <;> rw [hfu] at hadju
      · rw [← leftState_def] at hadju ⊢
        exact (auxBipartiteGraph_adj_leftState_rightState D Ω w u.1).mpr
          ((auxBipartiteGraph_adj_leftState_rightState D S w u.1).mp hadju)
      · rw [← leftAct_def] at hadju ⊢
        obtain ⟨hkS, hku⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S k u.1).mp hadju
        have hkΩ : k ∈ Ω := by
          by_contra hkΩ
          exact hu.2 k (Finset.mem_sdiff.mpr ⟨hkS, hkΩ⟩) hfu
        exact (auxBipartiteGraph_adj_leftAct_rightState D Ω k u.1).mpr ⟨hkΩ, hku⟩
    obtain ⟨M', hM', hM'card⟩ :=
      exists_matching_of_inj D Ω U' (fun u : U' ↦ f u.1) (fun _ _ h ↦ Subtype.ext (hinj h)) hadjU'
    have hcompl_sub : (Finset.univ \ U').image f ⊆ (S \ Ω).image Sum.inr := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      simp only [U', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_forall, Classical.not_not] at hu
      obtain ⟨k, hk, heq⟩ := hu
      exact Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr hk, heq.symm⟩
    have hcompl_card : (Finset.univ \ U').card ≤ K - Ω.card := by
      calc (Finset.univ \ U').card
          = ((Finset.univ \ U').image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((S \ Ω).image Sum.inr).card := Finset.card_le_card hcompl_sub
        _ ≤ (S \ Ω).card := Finset.card_image_le
        _ = K - Ω.card := by rw [Finset.card_sdiff_of_subset hsub, hScard]
    have hU'card : Fintype.card V - K + Ω.card ≤ U'.card := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U')
      rw [Finset.card_univ] at hsum
      omega
    exact ⟨hKn, hΩK, hU'card.trans (hM'card ▸ le_maxMatchingCard hM')⟩
  · rintro ⟨hKn, hΩK, hm⟩
    obtain ⟨M, hM, hMcard⟩ := exists_maxMatching D Ω
    obtain ⟨U, f, -, hUcard, hinj, hadj⟩ := exists_inj_of_matching hM
    rw [← hMcard, ← hUcard] at hm
    let W : Finset V := Finset.univ \ U
    have hWcard : W.card ≤ K - Ω.card := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      rw [Finset.card_univ] at hsum
      change W.card + U.card = Fintype.card V at hsum
      omega
    have hnot_inr : ∀ (u : U) (w : V), w ∈ W → f u ≠ .inr w := by
      intro u w hw hfu
      have hM_adj := M.adj_sub (hadj u)
      rw [hfu, ← leftAct_def] at hM_adj
      obtain ⟨-, hwu⟩ := (auxBipartiteGraph_adj_leftAct_rightState D Ω w u.1).mp hM_adj
      exact (Finset.mem_sdiff.mp hw).2 (hwu ▸ u.2)
    let f' : V → V ⊕ V := fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ else .inr x
    have hf'_inj : Injective f' := by
      intro x₁ x₂ h
      dsimp only [f'] at h
      split_ifs at h with hx₁ hx₂ hx₂
      · exact Subtype.mk.inj (hinj h)
      · exact (hnot_inr ⟨x₁, hx₁⟩ x₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₂⟩) h).elim
      · exact (hnot_inr ⟨x₂, hx₂⟩ x₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₁⟩) h.symm).elim
      · exact Sum.inr.inj h
    let S₁ : Finset V := Ω ∪ W
    have hS₁_card : S₁.card ≤ K := by
      calc S₁.card
          ≤ Ω.card + W.card := Finset.card_union_le Ω W
        _ ≤ Ω.card + (K - Ω.card) := Nat.add_le_add_left hWcard _
        _ = K := Nat.add_sub_of_le hΩK
    have hS₁_df : IsDilationFree D S₁ := by
      rw [isDilationFree_iff_maxMatchingCard_eq]
      refine maxMatchingCard_eq_card_of_fn f' hf'_inj fun x ↦ ?_
      dsimp only [f']
      split_ifs with hx
      · exact auxBipartiteGraph_mono Finset.subset_union_left (M.adj_sub (hadj ⟨x, hx⟩))
      · rw [← leftAct_def]
        exact (auxBipartiteGraph_adj_leftAct_rightState D S₁ x x).mpr
          ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩
    obtain ⟨S, hS₁S, hScard⟩ := Finset.exists_superset_card_eq hS₁_card hKn
    exact ⟨S, ⟨hScard, hS₁_df.mono hS₁S⟩, Finset.subset_union_left.trans hS₁S⟩

/-- **Lemma 1(ii) (Dilation-freeness check, $K \le n$ form)**: under the standing budget bound
$K \le |V|$, $\Omega \in \tilde{\mathcal{C}}_K$ if and only if $|\Omega| \le K$ and
$\bar{m}(\Omega) \ge n - K + |\Omega|$. -/
theorem extensibleDilationFeasible_iff_maxMatchingCard_ge_of_le [Fintype V]
    (D : Digraph V) {K : ℕ} (hKn : K ≤ Fintype.card V) (Ω : Finset V) :
    ExtensibleDilationFeasible D K Ω ↔
      Ω.card ≤ K ∧ Fintype.card V - K + Ω.card ≤ maxMatchingCard D Ω := by
  rw [extensibleDilationFeasible_iff_maxMatchingCard_ge]
  exact and_iff_right hKn

/-- Hereditary (downward-closed) property of $\tilde{\mathcal{C}}_K$: any subset of a set in
$\tilde{\mathcal{C}}_K$ also belongs to $\tilde{\mathcal{C}}_K$. -/
theorem extensibleDilationFeasible_subset [Fintype V] {D : Digraph V} {K : ℕ}
    {Ω₁ Ω₂ : Finset V} (hsub : Ω₁ ⊆ Ω₂) (h : ExtensibleDilationFeasible D K Ω₂) :
    ExtensibleDilationFeasible D K Ω₁ := by
  obtain ⟨S, hS, hΩ₂S⟩ := h
  exact ⟨S, hS, hsub.trans hΩ₂S⟩

/-- Matroid-exchange augmentation property of $\tilde{\mathcal{C}}_K$: if $\Omega \in
\tilde{\mathcal{C}}_K$ has $|\Omega| < K$, there exists $v \in V \setminus \Omega$ such that
$\Omega \cup \{v\} \in \tilde{\mathcal{C}}_K$. -/
theorem exists_insert_extensibleDilationFeasible [Fintype V] [DecidableEq V] {D : Digraph V}
    {K : ℕ} {Ω : Finset V} (h : ExtensibleDilationFeasible D K Ω) (hlt : Ω.card < K) :
    ∃ v ∈ Finset.univ \ Ω, ExtensibleDilationFeasible D K (insert v Ω) := by
  obtain ⟨S, hS, hΩS⟩ := h
  have hnonempty : (S \ Ω).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hΩS, hS.1]
    omega
  obtain ⟨v, hv⟩ := hnonempty
  obtain ⟨hvS, hvΩ⟩ := Finset.mem_sdiff.mp hv
  exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvΩ⟩,
    ⟨S, hS, Finset.insert_subset hvS hΩS⟩⟩

/-- When $|S| = K$, membership in $\mathcal{C}_K$ coincides with membership in
$\tilde{\mathcal{C}}_K$. -/
theorem dilationFeasible_iff_extensible_of_card_eq [Fintype V] {D : Digraph V}
    {K : ℕ} {S : Finset V} (hcard : S.card = K) :
    DilationFeasible D K S ↔ ExtensibleDilationFeasible D K S := by
  constructor
  · intro h
    exact ⟨S, h, Finset.Subset.refl S⟩
  · rintro ⟨S', hS', hsub⟩
    have heq : S = S' := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hS'.1])
    exact heq ▸ hS'

/-- If `(D, S)` is dilation-free, there exists an injective map `f : V → V ⊕ V` assigning to each
vertex `u : V` either an in-neighbor `w` (`f u = .inl w`, `D.Adj w u`) or an actuator copy
(`f u = .inr u`, `u ∈ S`). -/
theorem exists_matching_fn_of_isDilationFree [Fintype V] {D : Digraph V} {S : Finset V}
    (hdf : IsDilationFree D S) :
    ∃ f : V → V ⊕ V, Injective f ∧
      ∀ u : V, (auxBipartiteGraph D S).Adj (.inl (f u)) (rightState u) :=
  exists_fn_of_maxMatchingCard_eq ((isDilationFree_iff_maxMatchingCard_eq D S).mp hdf)

end DilationCheck

end Papers.arxiv_2104_01850
