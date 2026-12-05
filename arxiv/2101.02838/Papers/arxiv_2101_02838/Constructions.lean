module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Feng, Xuanlong Ma, Huiling Xu,
   "Completeness-resolvable graphs", arXiv:2101.02838, https://arxiv.org/abs/2101.02838, DOI:
   https://doi.org/10.1007/s00373-021-02447-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Edge Coverings, Coordinate Slices, and Graph Families $\mathcal{B}_k$ and $\mathcal{C}_k$

This module formalizes the combinatorial building blocks and graph constructions from Section 2 of
Min Feng, Xuanlong Ma, and Huiling Xu, *Completeness-resolvable graphs* (`arXiv:2101.02838`):

1. **Edge coverings**: `IsEdgeCovering` and `edgeCoverings`, characterizing sets of edges
   `E ⊆ G.edgeSet` incident to every vertex in a target subset `S`, with monotonicity and order
   APIs.
2. **Coordinate slices**: `coordSlice`, `coordSliceSingle`, `coordSliceVal`, and
   `coordSliceSingleVal` on `Fin k → Fin m` (where `a : Fin m` represents `a.val + 1 ∈ [m]` and
   `i : Fin k` represents `i.val + 1 ∈ [k]`), together with membership, monotonicity, and exact
   `Finset.card` / `Set.ncard` formulas.
3. **The graph join operation $H_1 \circ H_2$**: `circGraph` on `Fin k ⊕ (Fin k → Fin m)`, linking
   `inl i` to `inr x` whenever `(x i).val = 0`, together with adjacency, decidability,
   monotonicity, supremum, injectivity, and the exact edge-count identity
   `card_edgeFinset_circGraph`.
4. **Construction of $\mathcal{B}_k$**: closed neighborhoods `closedNbr`, the
   coordinate-separating complete bipartite graphs `bipartiteB`, restricted edge sets
   `edgeSubsetL` and `edgeFinsetL`, the family predicates `InFamilyB` and `familyB`, and the
   membership characterization `circGraph_mem_familyB_iff`.
5. **Construction of $\mathcal{C}_k$**: the adjacent-coordinate bipartite graphs `bipartiteC` and
   `bipartiteD`, the slice `topTwoThreeSlice`, restricted edge sets `edgeSubsetM`, `edgeFinsetM`,
   `edgeSubsetN`, `edgeFinsetN`, the family predicates `InFamilyC` and `familyC`, and the
   membership characterization `circGraph_bot_mem_familyC_iff`.

## Main declarations

* `IsEdgeCovering`, `edgeCoverings`, `IsEdgeCovering.mono_left`, `IsEdgeCovering.mono_right`,
  `IsEdgeCovering.of_le`.
* `coordSlice`, `coordSliceSingle`, `coordSliceVal`, `coordSliceSingleVal`,
  `card_coordSlice_finset`, `card_coordSliceVal_finset`, `card_coordSliceSingle_finset`,
  `card_coordSliceSingleVal_finset`, `ncard_coordSlice`, `ncard_coordSliceVal`,
  `ncard_coordSliceSingle`, `ncard_coordSliceSingleVal`.
* `circGraph`, `circGraph_mono`, `circGraph_sup`, `circGraph_inj`, `card_edgeFinset_circGraph`.
* `closedNbr`, `ncard_closedNbr`, `bipartiteB`, `iSup_bipartiteB_eq_top`,
  `iUnion_edgeSet_bipartiteB_eq_top`, `edgeSubsetL`, `edgeFinsetL`, `InFamilyB`, `familyB`,
  `circGraph_mem_familyB_iff`.
* `bipartiteC`, `bipartiteD`, `topTwoThreeSlice`, `ncard_topTwoThreeSlice`, `edgeSubsetM`,
  `edgeFinsetM`, `edgeSubsetN`, `edgeFinsetN`, `InFamilyC`, `familyC`,
  `circGraph_bot_mem_familyC_iff`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`lines 140–252`):
* `lines 143–148`: `IsEdgeCovering`, `edgeCoverings`.
* `lines 150–160`: `coordSlice`, `coordSliceSingle`, `coordSliceVal`, `coordSliceSingleVal`.
* `lines 174–186`, `\label{eh1h2}`: `circGraph`, `card_edgeFinset_circGraph`.
* `\label{constr1}`, `\label{lemmabk}`, `\label{lih2}` (`lines 191–210`): `closedNbr`,
  `bipartiteB`, `edgeSubsetL`, `InFamilyB`, `familyB`, `circGraph_mem_familyB_iff`.
* `\label{constr2}`, `\label{lemmack}`, `\label{mih2}`, `\label{nih2}` (`lines 214–251`):
  `bipartiteC`, `bipartiteD`, `topTwoThreeSlice`, `edgeSubsetM`, `edgeSubsetN`, `InFamilyC`,
  `familyC`, `circGraph_bot_mem_familyC_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02838

open Finset SimpleGraph

/-! ### 1. Edge Coverings -/

section EdgeCoverings

variable {V : Type*}

/-- A set `E : Set (Sym2 V)` of edges is an *edge covering* of a vertex subset `S : Set V` in
`G` (an `S`-covering) if `E ⊆ G.edgeSet` and every `x ∈ S` is incident to some `e ∈ E`. -/
def IsEdgeCovering (G : SimpleGraph V) (S : Set V) (E : Set (Sym2 V)) : Prop :=
  E ⊆ G.edgeSet ∧ ∀ x ∈ S, ∃ e ∈ E, x ∈ e

theorem isEdgeCovering_def (G : SimpleGraph V) (S : Set V) (E : Set (Sym2 V)) :
    IsEdgeCovering G S E = (E ⊆ G.edgeSet ∧ ∀ x ∈ S, ∃ e ∈ E, x ∈ e) := rfl

@[simp, grind =] theorem isEdgeCovering_iff (G : SimpleGraph V) (S : Set V) (E : Set (Sym2 V)) :
    IsEdgeCovering G S E ↔ E ⊆ G.edgeSet ∧ ∀ x ∈ S, ∃ e ∈ E, x ∈ e := Iff.rfl

/-- An edge covering of `S` in `G` consists of edges of `G`. -/
theorem IsEdgeCovering.subset_edgeSet {G : SimpleGraph V} {S : Set V} {E : Set (Sym2 V)}
    (h : IsEdgeCovering G S E) : E ⊆ G.edgeSet := h.1

/-- Every vertex in `S` is covered by at least one edge in an `S`-covering. -/
theorem IsEdgeCovering.exists_mem {G : SimpleGraph V} {S : Set V} {E : Set (Sym2 V)}
    (h : IsEdgeCovering G S E) {x : V} (hx : x ∈ S) : ∃ e ∈ E, x ∈ e := h.2 x hx

/-- Shrinking the target vertex set preserves the edge-covering property. -/
theorem IsEdgeCovering.mono_left {G : SimpleGraph V} {S' S : Set V} {E : Set (Sym2 V)}
    (h : IsEdgeCovering G S E) (hS : S' ⊆ S) : IsEdgeCovering G S' E :=
  ⟨h.1, fun x hx ↦ h.2 x (hS hx)⟩

/-- Enlarging an edge covering within `G.edgeSet` preserves the edge-covering property. -/
theorem IsEdgeCovering.mono_right {G : SimpleGraph V} {S : Set V} {E E' : Set (Sym2 V)}
    (h : IsEdgeCovering G S E) (hE : E ⊆ E') (hE' : E' ⊆ G.edgeSet) : IsEdgeCovering G S E' :=
  ⟨hE', fun x hx ↦ let ⟨e, he, hxe⟩ := h.2 x hx; ⟨e, hE he, hxe⟩⟩

/-- Passing to a supergraph `G ≤ H` preserves edge coverings. -/
theorem IsEdgeCovering.of_le {G H : SimpleGraph V} {S : Set V} {E : Set (Sym2 V)}
    (h : IsEdgeCovering G S E) (hGH : G ≤ H) : IsEdgeCovering H S E :=
  ⟨h.1.trans (edgeSet_mono hGH), h.2⟩

/-- Any subset of `G.edgeSet` covers the empty vertex set. -/
theorem isEdgeCovering_empty_left (G : SimpleGraph V) (E : Set (Sym2 V)) :
    IsEdgeCovering G ∅ E ↔ E ⊆ G.edgeSet := by simp

/-- The family of all `S`-coverings in `G`. -/
def edgeCoverings (G : SimpleGraph V) (S : Set V) : Set (Set (Sym2 V)) :=
  {E | IsEdgeCovering G S E}

theorem edgeCoverings_def (G : SimpleGraph V) (S : Set V) :
    edgeCoverings G S = {E | IsEdgeCovering G S E} := rfl

@[simp, grind =] theorem mem_edgeCoverings (G : SimpleGraph V) (S : Set V) (E : Set (Sym2 V)) :
    E ∈ edgeCoverings G S ↔ IsEdgeCovering G S E := Iff.rfl

end EdgeCoverings

/-! ### 2. Coordinate Slices on `Fin k → Fin m` -/

section CoordinateSlices

/-- The coordinate slice `[m]^k_I(J)` of tuples `x : Fin k → Fin m` with `x i ∈ J` for `i ∈ I`. -/
def coordSlice {k m : ℕ} (I : Set (Fin k)) (J : Set (Fin m)) : Set (Fin k → Fin m) :=
  {x | ∀ i ∈ I, x i ∈ J}

theorem coordSlice_def {k m : ℕ} (I : Set (Fin k)) (J : Set (Fin m)) :
    coordSlice I J = {x | ∀ i ∈ I, x i ∈ J} := rfl

@[simp, grind =] theorem mem_coordSlice {k m : ℕ} {I : Set (Fin k)} {J : Set (Fin m)}
    {x : Fin k → Fin m} : x ∈ coordSlice I J ↔ ∀ i ∈ I, x i ∈ J := Iff.rfl

/-- The single-coordinate slice `[m]^k_i(J)` of tuples with `x i ∈ J`. -/
def coordSliceSingle {k m : ℕ} (i : Fin k) (J : Set (Fin m)) : Set (Fin k → Fin m) :=
  coordSlice {i} J

theorem coordSliceSingle_def {k m : ℕ} (i : Fin k) (J : Set (Fin m)) :
    coordSliceSingle i J = coordSlice {i} J := rfl

@[simp, grind =] theorem mem_coordSliceSingle {k m : ℕ} {i : Fin k} {J : Set (Fin m)}
    {x : Fin k → Fin m} : x ∈ coordSliceSingle i J ↔ x i ∈ J := by simp [coordSliceSingle]

/-- The constant-value coordinate slice `[m]^k_I(j)` of tuples with `x i = j` for `i ∈ I`. -/
def coordSliceVal {k m : ℕ} (I : Set (Fin k)) (j : Fin m) : Set (Fin k → Fin m) :=
  coordSlice I {j}

theorem coordSliceVal_def {k m : ℕ} (I : Set (Fin k)) (j : Fin m) :
    coordSliceVal I j = coordSlice I {j} := rfl

@[simp, grind =] theorem mem_coordSliceVal {k m : ℕ} {I : Set (Fin k)} {j : Fin m}
    {x : Fin k → Fin m} : x ∈ coordSliceVal I j ↔ ∀ i ∈ I, x i = j := by simp [coordSliceVal]

/-- The single-coordinate constant slice `[m]^k_i(j)` of tuples with `x i = j`. -/
def coordSliceSingleVal {k m : ℕ} (i : Fin k) (j : Fin m) : Set (Fin k → Fin m) :=
  coordSlice {i} {j}

theorem coordSliceSingleVal_def {k m : ℕ} (i : Fin k) (j : Fin m) :
    coordSliceSingleVal i j = coordSlice {i} {j} := rfl

@[simp, grind =] theorem mem_coordSliceSingleVal {k m : ℕ} {i : Fin k} {j : Fin m}
    {x : Fin k → Fin m} : x ∈ coordSliceSingleVal i j ↔ x i = j := by simp [coordSliceSingleVal]

/-- `coordSlice` is antitone in the coordinate index set `I`. -/
theorem coordSlice_mono_left {k m : ℕ} {I₁ I₂ : Set (Fin k)} (hI : I₁ ⊆ I₂) (J : Set (Fin m)) :
    coordSlice I₂ J ⊆ coordSlice I₁ J := fun _ hx i hi ↦ hx i (hI hi)

/-- `coordSlice` is monotone in the allowed value set `J`. -/
theorem coordSlice_mono_right {k m : ℕ} (I : Set (Fin k)) {J₁ J₂ : Set (Fin m)} (hJ : J₁ ⊆ J₂) :
    coordSlice I J₁ ⊆ coordSlice I J₂ := fun _ hx i hi ↦ hJ (hx i hi)

/-- `coordSliceVal` is antitone in the coordinate index set `I`. -/
theorem coordSliceVal_mono {k m : ℕ} {I₁ I₂ : Set (Fin k)} (hI : I₁ ⊆ I₂) (j : Fin m) :
    coordSliceVal I₂ j ⊆ coordSliceVal I₁ j := coordSlice_mono_left hI {j}

@[simp] theorem coordSlice_empty_left {k m : ℕ} (J : Set (Fin m)) :
    coordSlice (∅ : Set (Fin k)) J = Set.univ := by ext x; simp

@[simp] theorem coordSlice_univ_right {k m : ℕ} (I : Set (Fin k)) :
    coordSlice I (Set.univ : Set (Fin m)) = Set.univ := by ext x; simp

/-- Taking a union of index constraints intersects the corresponding coordinate slices. -/
theorem coordSlice_union_left {k m : ℕ} (I₁ I₂ : Set (Fin k)) (J : Set (Fin m)) :
    coordSlice (I₁ ∪ I₂) J = coordSlice I₁ J ∩ coordSlice I₂ J := by
  ext x; simp only [mem_coordSlice, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
    fun ⟨h₁, h₂⟩ i hi ↦ hi.elim (h₁ i) (h₂ i)⟩

/-- Intersecting value sets intersects the corresponding coordinate slices. -/
theorem coordSlice_inter_right {k m : ℕ} (I : Set (Fin k)) (J₁ J₂ : Set (Fin m)) :
    coordSlice I (J₁ ∩ J₂) = coordSlice I J₁ ∩ coordSlice I J₂ := by
  ext x; simp only [mem_coordSlice, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
    fun ⟨h₁, h₂⟩ i hi ↦ ⟨h₁ i hi, h₂ i hi⟩⟩

/-- Splitting an inserted coordinate in `coordSliceVal`. -/
theorem coordSliceVal_insert {k m : ℕ} (i : Fin k) (I : Set (Fin k)) (j : Fin m) :
    coordSliceVal (insert i I) j = coordSliceSingleVal i j ∩ coordSliceVal I j := by
  rw [coordSliceVal_def, Set.insert_eq, coordSlice_union_left]; rfl

/-- Every tuple in `coordSliceVal I j` lies in `coordSliceSingleVal i j` when `i ∈ I`. -/
theorem coordSliceSingleVal_subset_coordSliceVal {k m : ℕ} {i : Fin k} {I : Set (Fin k)}
    (hi : i ∈ I) (j : Fin m) : coordSliceVal I j ⊆ coordSliceSingleVal i j :=
  coordSliceVal_mono (Set.singleton_subset_iff.mpr hi) j

/-- Cardinality of a coordinate slice expressed as a filtered `Finset` on `Fin k → Fin m`. -/
theorem card_coordSlice_finset {k m : ℕ} (I : Finset (Fin k)) (J : Finset (Fin m)) :
    (Finset.univ.filter fun x : Fin k → Fin m ↦ ∀ i ∈ I, x i ∈ J).card =
      J.card ^ I.card * m ^ (k - I.card) := by
  have hfilter : (Finset.univ.filter fun x : Fin k → Fin m ↦ ∀ i ∈ I, x i ∈ J) =
      Fintype.piFinset fun i : Fin k ↦ if i ∈ I then J else Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · split_ifs with hi
      · exact h i hi
      · exact Finset.mem_univ _
    · simpa [hi] using h i
  rw [hfilter, Fintype.card_piFinset]
  have hprod : (∏ i : Fin k, (if i ∈ I then J else (Finset.univ : Finset (Fin m))).card) =
      ∏ i : Fin k, if i ∈ I then J.card else m :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff,
    Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]

/-- Cardinality of a constant-value coordinate slice as a filtered `Finset`. -/
theorem card_coordSliceVal_finset {k m : ℕ} (I : Finset (Fin k)) (j : Fin m) :
    (Finset.univ.filter fun x : Fin k → Fin m ↦ ∀ i ∈ I, x i = j).card = m ^ (k - I.card) := by
  simpa using card_coordSlice_finset I {j}

/-- Cardinality of a single-coordinate slice as a filtered `Finset`. -/
theorem card_coordSliceSingle_finset {k m : ℕ} (i : Fin k) (J : Finset (Fin m)) :
    (Finset.univ.filter fun x : Fin k → Fin m ↦ x i ∈ J).card = J.card * m ^ (k - 1) := by
  simpa using card_coordSlice_finset {i} J

/-- Cardinality of a single-coordinate constant slice as a filtered `Finset`. -/
theorem card_coordSliceSingleVal_finset {k m : ℕ} (i : Fin k) (j : Fin m) :
    (Finset.univ.filter fun x : Fin k → Fin m ↦ x i = j).card = m ^ (k - 1) := by
  simpa using card_coordSliceVal_finset {i} j

/-- Exact `Set.ncard` formula for `coordSlice`. -/
theorem ncard_coordSlice {k m : ℕ} (I : Set (Fin k)) (J : Set (Fin m)) :
    (coordSlice I J).ncard = J.ncard ^ I.ncard * m ^ (k - I.ncard) := by
  classical
  let If : Finset (Fin k) := I.toFinset
  let Jf : Finset (Fin m) := J.toFinset
  have hIf : If.card = I.ncard := by rw [← Set.ncard_coe_finset If, Set.coe_toFinset]
  have hJf : Jf.card = J.ncard := by rw [← Set.ncard_coe_finset Jf, Set.coe_toFinset]
  have hset : coordSlice I J =
      ((Finset.univ.filter fun x : Fin k → Fin m ↦ ∀ i ∈ If, x i ∈ Jf) : Set (Fin k → Fin m)) :=
    by ext x; simp [If, Jf]
  rw [hset, Set.ncard_coe_finset, card_coordSlice_finset, hIf, hJf]

/-- Exact `Set.ncard` formula for `coordSliceVal`. -/
theorem ncard_coordSliceVal {k m : ℕ} (I : Set (Fin k)) (j : Fin m) :
    (coordSliceVal I j).ncard = m ^ (k - I.ncard) := by
  rw [coordSliceVal_def, ncard_coordSlice, Set.ncard_singleton, one_pow, one_mul]

/-- Exact `Set.ncard` formula for `coordSliceSingle`. -/
theorem ncard_coordSliceSingle {k m : ℕ} (i : Fin k) (J : Set (Fin m)) :
    (coordSliceSingle i J).ncard = J.ncard * m ^ (k - 1) := by
  rw [coordSliceSingle_def, ncard_coordSlice, Set.ncard_singleton, pow_one]

/-- Exact `Set.ncard` formula for `coordSliceSingleVal`. -/
theorem ncard_coordSliceSingleVal {k m : ℕ} (i : Fin k) (j : Fin m) :
    (coordSliceSingleVal i j).ncard = m ^ (k - 1) := by
  rw [coordSliceSingleVal_def, ncard_coordSlice, Set.ncard_singleton,
    Set.ncard_singleton, one_pow, one_mul]

end CoordinateSlices

/-! ### 3. The Graph Operation `circGraph` ($H_1 \circ H_2$) -/

section CircGraph

/-- The graph `H₁ ∘ H₂` on `Fin k ⊕ (Fin k → Fin m)` whose edges are those of `H₁` on `Fin k`,
those of `H₂` on `Fin k → Fin m`, and cross edges `{inl i, inr x}` whenever `(x i).val = 0`. -/
def circGraph {k m : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin m)) :
    SimpleGraph (Fin k ⊕ (Fin k → Fin m)) where
  Adj
    | .inl i, .inl j => H₁.Adj i j
    | .inr x, .inr y => H₂.Adj x y
    | .inl i, .inr x => (x i).val = 0
    | .inr x, .inl i => (x i).val = 0
  symm := ⟨by rintro (i | x) (j | y) h; exacts [H₁.adj_symm h, h, h, H₂.adj_symm h]⟩
  loopless := ⟨by rintro (i | x) h; exacts [H₁.loopless.irrefl i h, H₂.loopless.irrefl x h]⟩

theorem circGraph_def {k m : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin m)) :
    circGraph H₁ H₂ =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inl j => H₁.Adj i j | .inr x, .inr y => H₂.Adj x y
          | .inl i, .inr x => (x i).val = 0 | .inr x, .inl i => (x i).val = 0
        symm := ⟨by rintro (i | x) (j | y) h; exacts [H₁.adj_symm h, h, h, H₂.adj_symm h]⟩
        loopless := ⟨by
          rintro (i | x) h; exacts [H₁.loopless.irrefl i h, H₂.loopless.irrefl x h]⟩ } := rfl

@[simp, grind =] theorem circGraph_adj_inl_inl {k m : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin m)) (i j : Fin k) :
    (circGraph H₁ H₂).Adj (.inl i) (.inl j) ↔ H₁.Adj i j := Iff.rfl

@[simp, grind =] theorem circGraph_adj_inr_inr {k m : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin m)) (x y : Fin k → Fin m) :
    (circGraph H₁ H₂).Adj (.inr x) (.inr y) ↔ H₂.Adj x y := Iff.rfl

@[simp, grind =] theorem circGraph_adj_inl_inr {k m : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin m)) (i : Fin k) (x : Fin k → Fin m) :
    (circGraph H₁ H₂).Adj (.inl i) (.inr x) ↔ (x i).val = 0 := Iff.rfl

@[simp, grind =] theorem circGraph_adj_inr_inl {k m : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin m)) (x : Fin k → Fin m) (i : Fin k) :
    (circGraph H₁ H₂).Adj (.inr x) (.inl i) ↔ (x i).val = 0 := Iff.rfl

/-- Decidable adjacency instance for `circGraph`. -/
instance instDecidableRelCircGraphAdj {k m : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin m)) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] :
    DecidableRel (circGraph H₁ H₂).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (H₁.Adj i j))
  | .inr x, .inr y => inferInstanceAs (Decidable (H₂.Adj x y))
  | .inl i, .inr x => inferInstanceAs (Decidable ((x i).val = 0))
  | .inr x, .inl i => inferInstanceAs (Decidable ((x i).val = 0))

/-- Spanning subgraph comparison for `circGraph`. -/
@[simp] theorem circGraph_le_iff {k m : ℕ} {H₁ H₁' : SimpleGraph (Fin k)}
    {H₂ H₂' : SimpleGraph (Fin k → Fin m)} :
    circGraph H₁ H₂ ≤ circGraph H₁' H₂' ↔ H₁ ≤ H₁' ∧ H₂ ≤ H₂' := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ @h (.inl i) (.inl j) hij,
      fun x y hxy ↦ @h (.inr x) (.inr y) hxy⟩, fun ⟨h₁, h₂⟩ u v huv ↦ ?_⟩
  rcases u with i | x <;> rcases v with j | y; exacts [h₁ huv, huv, huv, h₂ huv]

/-- Monotonicity of `circGraph` in both factors. -/
@[gcongr, mono] theorem circGraph_mono {k m : ℕ} {H₁ H₁' : SimpleGraph (Fin k)}
    {H₂ H₂' : SimpleGraph (Fin k → Fin m)} (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') :
    circGraph H₁ H₂ ≤ circGraph H₁' H₂' := circGraph_le_iff.mpr ⟨h₁, h₂⟩

/-- `circGraph` distributes over graph unions (`⊔`) in both factors. -/
theorem circGraph_sup {k m : ℕ} (H₁ H₁' : SimpleGraph (Fin k))
    (H₂ H₂' : SimpleGraph (Fin k → Fin m)) :
    circGraph (H₁ ⊔ H₁') (H₂ ⊔ H₂') = circGraph H₁ H₂ ⊔ circGraph H₁' H₂' := by
  ext u v; rcases u with i | x <;> rcases v with j | y <;> simp

/-- Injectivity of `circGraph` in both graph factors. -/
@[simp, grind =] theorem circGraph_inj {k m : ℕ} {H₁ H₁' : SimpleGraph (Fin k)}
    {H₂ H₂' : SimpleGraph (Fin k → Fin m)} :
    circGraph H₁ H₂ = circGraph H₁' H₂' ↔ H₁ = H₁' ∧ H₂ = H₂' := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  have hle := circGraph_le_iff.mp h.le
  have hge := circGraph_le_iff.mp h.ge
  exact ⟨le_antisymm hle.1 hge.1, le_antisymm hle.2 hge.2⟩

private def circCrossEdgeEmb (k m : ℕ) :
    ((_ : Fin k) × (Fin k → Fin m)) ↪ Sym2 (Fin k ⊕ (Fin k → Fin m)) where
  toFun p := s(.inl p.1, .inr p.2)
  inj' p q hpq := by
    rcases p with ⟨i₁, x₁⟩; rcases q with ⟨i₂, x₂⟩
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self, or_false] at hpq
    cases hpq.1; cases hpq.2; rfl

private lemma mem_sym2Map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {s : Set (Sym2 α)} {u v : α} : s(f u, f v) ∈ Sym2.map f '' s ↔ s(u, v) ∈ s := by
  refine ⟨fun ⟨e, he, heq⟩ ↦ ?_, fun h ↦ ⟨s(u, v), h, rfl⟩⟩
  induction e using Sym2.ind with | _ a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← hf ha, ← hf hb]; exact he
    · rw [← hf ha, ← hf hb, Sym2.eq_swap]; exact he

/-- Exact edge-set decomposition of `circGraph`. -/
theorem edgeSet_circGraph {k m : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin m)) :
    (circGraph H₁ H₂).edgeSet =
      Sym2.map Sum.inl '' H₁.edgeSet ∪ Sym2.map Sum.inr '' H₂.edgeSet ∪
        {e | ∃ (i : Fin k) (x : Fin k → Fin m), (x i).val = 0 ∧ e = s(.inl i, .inr x)} := by
  ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, Set.mem_union, Set.mem_ofPred_eq]
    rcases u with i | x <;> rcases v with j | y
    · simp only [circGraph_adj_inl_inl, mem_sym2Map_iff Sum.inl_injective, mem_edgeSet]
      refine ⟨fun h ↦ Or.inl (Or.inl h), ?_⟩
      rintro ((h | ⟨e, -, heq⟩) | ⟨i', x', -, heq⟩)
      · exact h
      · induction e using Sym2.ind with | _ a b => simp at heq
      · simp at heq
    · refine ⟨fun h ↦ Or.inr ⟨i, y, h, rfl⟩, ?_⟩
      rintro ((⟨e, -, heq⟩ | ⟨e, -, heq⟩) | ⟨i', y', h', heq⟩)
      · induction e using Sym2.ind with | _ a b => simp at heq
      · induction e using Sym2.ind with | _ a b => simp at heq
      · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self,
          or_false] at heq
        exact heq.1 ▸ heq.2 ▸ h'
    · refine ⟨fun h ↦ Or.inr ⟨j, x, h, Sym2.eq_swap⟩, ?_⟩
      rintro ((⟨e, -, heq⟩ | ⟨e, -, heq⟩) | ⟨j', x', h', heq⟩)
      · induction e using Sym2.ind with | _ a b => simp at heq
      · induction e using Sym2.ind with | _ a b => simp at heq
      · simp only [Sym2.eq_iff, reduceCtorEq, and_self, Sum.inr.injEq, Sum.inl.injEq,
          false_or] at heq
        exact heq.1 ▸ heq.2 ▸ h'
    · simp only [circGraph_adj_inr_inr, mem_sym2Map_iff Sum.inr_injective, mem_edgeSet]
      refine ⟨fun h ↦ Or.inl (Or.inr h), ?_⟩
      rintro ((⟨e, -, heq⟩ | h) | ⟨i', x', -, heq⟩)
      · induction e using Sym2.ind with | _ a b => simp at heq
      · exact h
      · simp at heq

/-- Exact edge-count identity for `circGraph H₁ H₂` when `0 < m`. -/
theorem card_edgeFinset_circGraph {k m : ℕ} (hm : 0 < m)
    (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin m))
    [Fintype H₁.edgeSet] [Fintype H₂.edgeSet] [Fintype (circGraph H₁ H₂).edgeSet] :
    #(circGraph H₁ H₂).edgeFinset = #H₁.edgeFinset + #H₂.edgeFinset + k * m ^ (k - 1) := by
  classical
  let E₁ : Finset (Sym2 (Fin k ⊕ (Fin k → Fin m))) :=
    H₁.edgeFinset.map (Function.Embedding.inl (β := Fin k → Fin m)).sym2Map
  let E₂ : Finset (Sym2 (Fin k ⊕ (Fin k → Fin m))) :=
    H₂.edgeFinset.map (Function.Embedding.inr (α := Fin k)).sym2Map
  let S : Finset ((_ : Fin k) × (Fin k → Fin m)) :=
    Finset.univ.sigma fun i : Fin k ↦ Finset.univ.filter fun x : Fin k → Fin m ↦ x i = ⟨0, hm⟩
  let E₃ : Finset (Sym2 (Fin k ⊕ (Fin k → Fin m))) := S.map (circCrossEdgeEmb k m)
  have hmem₁ {e} : e ∈ E₁ ↔ ∃ e₁ ∈ H₁.edgeSet, Sym2.map Sum.inl e₁ = e := by simp [E₁]
  have hmem₂ {e} : e ∈ E₂ ↔ ∃ e₂ ∈ H₂.edgeSet, Sym2.map Sum.inr e₂ = e := by simp [E₂]
  have hmem₃ {e} : e ∈ E₃ ↔
      ∃ (i : Fin k) (x : Fin k → Fin m), (x i).val = 0 ∧ e = s(.inl i, .inr x) := by
    simp only [E₃, S, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and, Sigma.exists, circCrossEdgeEmb]
    exact ⟨fun ⟨i, x, hxi, heq⟩ ↦ ⟨i, x, congrArg Fin.val hxi, heq.symm⟩,
      fun ⟨i, x, hxi, heq⟩ ↦ ⟨i, x, Fin.ext (by simpa using hxi), heq.symm⟩⟩
  have heq : (circGraph H₁ H₂).edgeFinset = E₁ ∪ E₂ ∪ E₃ := by
    apply Finset.coe_injective
    rw [coe_edgeFinset, edgeSet_circGraph, Finset.coe_union, Finset.coe_union]
    ext e; simp only [Set.mem_union, Finset.mem_coe, hmem₁, hmem₂, hmem₃, Set.mem_image,
      Set.mem_ofPred_eq]
  have hd₁₂ : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨e₁, -, rfl⟩ := hmem₁.mp he₁; obtain ⟨e₂, -, heq₂⟩ := hmem₂.mp he₂
    induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d => simp at heq₂
  have hd₁₃ : Disjoint E₁ E₃ := Finset.disjoint_left.mpr fun e he₁ he₃ ↦ by
    obtain ⟨e₁, -, rfl⟩ := hmem₁.mp he₁; obtain ⟨i, x, -, heq₃⟩ := hmem₃.mp he₃
    induction e₁ using Sym2.ind with | _ a b => simp at heq₃
  have hd₂₃ : Disjoint E₂ E₃ := Finset.disjoint_left.mpr fun e he₂ he₃ ↦ by
    obtain ⟨e₂, -, rfl⟩ := hmem₂.mp he₂; obtain ⟨i, x, -, heq₃⟩ := hmem₃.mp he₃
    induction e₂ using Sym2.ind with | _ a b => simp at heq₃
  have hS : #S = k * m ^ (k - 1) := by
    simp only [S]; rw [Finset.card_sigma, Finset.sum_congr rfl fun i _ ↦
      card_coordSliceSingleVal_finset i ⟨0, hm⟩, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩),
    Finset.card_union_of_disjoint hd₁₂]
  simp only [E₁, E₂, E₃, Finset.card_map, hS]

end CircGraph

/-! ### 4. Construction of $\mathcal{B}_k$ -/

section FamilyB

/-- The closed neighborhood `H₁(i) = {i} ∪ N_{H₁}(i)` of a vertex `i` in `H`. -/
def closedNbr {V : Type*} (H : SimpleGraph V) (i : V) : Set V := insert i (H.neighborSet i)

theorem closedNbr_def {V : Type*} (H : SimpleGraph V) (i : V) :
    closedNbr H i = insert i (H.neighborSet i) := rfl

@[simp, grind =]
theorem mem_closedNbr {V : Type*} (H : SimpleGraph V) (i j : V) :
    j ∈ closedNbr H i ↔ j = i ∨ H.Adj i j := Iff.rfl

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNbr {V : Type*} (H : SimpleGraph V) (i : V) : i ∈ closedNbr H i := by simp

/-- Closed neighborhoods are monotone with respect to subgraph inclusion. -/
@[gcongr, mono]
theorem closedNbr_mono {V : Type*} {H H' : SimpleGraph V} (h : H ≤ H') (i : V) :
    closedNbr H i ⊆ closedNbr H' i := Set.insert_subset_insert (neighborSet_mono h i)

@[simp] theorem closedNbr_bot {V : Type*} (i : V) :
    closedNbr (⊥ : SimpleGraph V) i = {i} := by
  ext j; simp

@[simp] theorem closedNbr_top {V : Type*} (i : V) :
    closedNbr (⊤ : SimpleGraph V) i = Set.univ := by
  ext j; by_cases hji : j = i <;> simp [hji, Ne.symm]

/-- The cardinality of `closedNbr H i` is `H.degree i + 1`. -/
theorem ncard_closedNbr {V : Type*} (H : SimpleGraph V) (i : V) [Fintype (H.neighborSet i)] :
    (closedNbr H i).ncard = H.degree i + 1 := by
  rw [closedNbr_def, Set.ncard_insert_of_notMem (H.notMem_neighborSet_self) (Set.toFinite _),
    ncard_neighborSet]

/-- The complete bipartite graph `B_i^k` on `Fin k → Fin 2` with parts `[2]^k_i(1)` and
`[2]^k_i(2)`, where `x` and `y` are adjacent iff `x i ≠ y i`. -/
def bipartiteB (k : ℕ) (i : Fin k) : SimpleGraph (Fin k → Fin 2) where
  Adj x y := x i ≠ y i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

theorem bipartiteB_def (k : ℕ) (i : Fin k) :
    bipartiteB k i = { Adj := fun x y ↦ x i ≠ y i, symm := ⟨fun _ _ h ↦ h.symm⟩,
                        loopless := ⟨fun _ h ↦ h rfl⟩ } := rfl

@[simp, grind =] theorem bipartiteB_adj {k : ℕ} {i : Fin k} {x y : Fin k → Fin 2} :
    (bipartiteB k i).Adj x y ↔ x i ≠ y i := Iff.rfl

/-- Decidable adjacency instance for `bipartiteB`. -/
instance instDecidableRelBipartiteBAdj (k : ℕ) (i : Fin k) : DecidableRel (bipartiteB k i).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x i ≠ y i))

/-- Part-membership characterization of adjacency in `bipartiteB`. -/
theorem bipartiteB_adj_iff_parts {k : ℕ} {i : Fin k} {x y : Fin k → Fin 2} :
    (bipartiteB k i).Adj x y ↔
      (x ∈ coordSliceSingleVal i 0 ∧ y ∈ coordSliceSingleVal i 1) ∨
        (y ∈ coordSliceSingleVal i 0 ∧ x ∈ coordSliceSingleVal i 1) := by
  simp only [bipartiteB_adj, mem_coordSliceSingleVal]; omega

/-- The supremum of `bipartiteB k i` over all `i : Fin k` is the complete graph `⊤`. -/
theorem iSup_bipartiteB_eq_top (k : ℕ) : (⨆ i : Fin k, bipartiteB k i) = ⊤ := by
  ext x y; simp only [iSup_adj, bipartiteB_adj, top_adj, ne_eq, funext_iff, not_forall]

/-- The union of the edge sets of `bipartiteB k i` over all `i : Fin k` is `(⊤).edgeSet`. -/
theorem iUnion_edgeSet_bipartiteB_eq_top (k : ℕ) :
    (⋃ i : Fin k, (bipartiteB k i).edgeSet) = (⊤ : SimpleGraph (Fin k → Fin 2)).edgeSet := by
  rw [← edgeSet_iSup, iSup_bipartiteB_eq_top]

/-- The edge subset `L_i(H₂) = E(H₂) ∩ E(B_i^k)`. -/
def edgeSubsetL {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) (i : Fin k) :
    Set (Sym2 (Fin k → Fin 2)) := H₂.edgeSet ∩ (bipartiteB k i).edgeSet

theorem edgeSubsetL_def {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) (i : Fin k) :
    edgeSubsetL H₂ i = H₂.edgeSet ∩ (bipartiteB k i).edgeSet := rfl

@[simp, grind =] theorem mem_edgeSubsetL {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) (i : Fin k)
    (e : Sym2 (Fin k → Fin 2)) :
    e ∈ edgeSubsetL H₂ i ↔ e ∈ H₂.edgeSet ∧ e ∈ (bipartiteB k i).edgeSet := Iff.rfl

theorem mk_mem_edgeSubsetL {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) (i : Fin k)
    (x y : Fin k → Fin 2) : s(x, y) ∈ edgeSubsetL H₂ i ↔ H₂.Adj x y ∧ x i ≠ y i := Iff.rfl

/-- `edgeSubsetL` is monotone in `H₂`. -/
@[gcongr, mono] theorem edgeSubsetL_mono {k : ℕ} {H₂ H₂' : SimpleGraph (Fin k → Fin 2)}
    (h : H₂ ≤ H₂') (i : Fin k) : edgeSubsetL H₂ i ⊆ edgeSubsetL H₂' i :=
  Set.inter_subset_inter_left _ (edgeSet_mono h)

/-- `edgeSubsetL H₂ i` is contained in `H₂.edgeSet`. -/
theorem edgeSubsetL_subset_edgeSet {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) (i : Fin k) :
    edgeSubsetL H₂ i ⊆ H₂.edgeSet := Set.inter_subset_left

/-- `edgeSubsetL H₂ i` is contained in `(bipartiteB k i).edgeSet`. -/
theorem edgeSubsetL_subset_bipartiteB {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) (i : Fin k) :
    edgeSubsetL H₂ i ⊆ (bipartiteB k i).edgeSet := Set.inter_subset_right

/-- The sets `edgeSubsetL H₂ i` cover `H₂.edgeSet` as `i` ranges over `Fin k`. -/
theorem iUnion_edgeSubsetL {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) :
    (⋃ i : Fin k, edgeSubsetL H₂ i) = H₂.edgeSet := by
  simp only [edgeSubsetL_def, ← Set.inter_iUnion, iUnion_edgeSet_bipartiteB_eq_top]
  exact Set.inter_eq_left.mpr (edgeSet_mono le_top)

/-- The finite edge set `L_i(H₂) = E(H₂) ∩ E(B_i^k)` as a `Finset`. -/
def edgeFinsetL {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) [Fintype H₂.edgeSet] (i : Fin k) :
    Finset (Sym2 (Fin k → Fin 2)) := H₂.edgeFinset ∩ (bipartiteB k i).edgeFinset

theorem edgeFinsetL_def {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) [Fintype H₂.edgeSet]
    (i : Fin k) : edgeFinsetL H₂ i = H₂.edgeFinset ∩ (bipartiteB k i).edgeFinset := rfl

@[simp, norm_cast] theorem coe_edgeFinsetL {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2))
    [Fintype H₂.edgeSet] (i : Fin k) :
    (edgeFinsetL H₂ i : Set (Sym2 (Fin k → Fin 2))) = edgeSubsetL H₂ i := by
  simp [edgeFinsetL, edgeSubsetL]

@[simp] theorem mem_edgeFinsetL {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    {i : Fin k} {e : Sym2 (Fin k → Fin 2)} : e ∈ edgeFinsetL H₂ i ↔ e ∈ edgeSubsetL H₂ i := by
  rw [← Finset.mem_coe, coe_edgeFinsetL]

/-- `edgeFinsetL` is monotone in `H₂`. -/
@[gcongr, mono] theorem edgeFinsetL_mono {k : ℕ} {H₂ H₂' : SimpleGraph (Fin k → Fin 2)}
    [Fintype H₂.edgeSet] [Fintype H₂'.edgeSet] (h : H₂ ≤ H₂') (i : Fin k) :
    edgeFinsetL H₂ i ⊆ edgeFinsetL H₂' i := by
  rw [← Finset.coe_subset, coe_edgeFinsetL, coe_edgeFinsetL]; exact edgeSubsetL_mono h i

/-- The finsets `edgeFinsetL H₂ i` cover `H₂.edgeFinset` as `i` ranges over `Fin k`. -/
theorem biUnion_edgeFinsetL {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 2)) [Fintype H₂.edgeSet] :
    Finset.univ.biUnion (edgeFinsetL H₂) = H₂.edgeFinset := by
  apply Finset.coe_injective; simp [iUnion_edgeSubsetL]

/-- Predicate characterizing graphs in the family $\mathcal{B}_k$. -/
def InFamilyB (k : ℕ) (G : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))) : Prop :=
  ∃ (H₁ : SimpleGraph (Fin k)) (E : Fin k → Set (Sym2 (Fin k → Fin 2))),
    (∀ i : Fin k, IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (E i)) ∧
      G = circGraph H₁ (fromEdgeSet (⋃ i : Fin k, E i))

theorem inFamilyB_def (k : ℕ) (G : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))) :
    InFamilyB k G =
      (∃ (H₁ : SimpleGraph (Fin k)) (E : Fin k → Set (Sym2 (Fin k → Fin 2))),
        (∀ i : Fin k, IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (E i)) ∧
          G = circGraph H₁ (fromEdgeSet (⋃ i : Fin k, E i))) := rfl

@[simp, grind =] theorem inFamilyB_iff (k : ℕ) (G : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))) :
    InFamilyB k G ↔
      ∃ (H₁ : SimpleGraph (Fin k)) (E : Fin k → Set (Sym2 (Fin k → Fin 2))),
        (∀ i : Fin k, IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (E i)) ∧
          G = circGraph H₁ (fromEdgeSet (⋃ i : Fin k, E i)) := Iff.rfl

/-- The family $\mathcal{B}_k$ of graphs on `Fin k ⊕ (Fin k → Fin 2)`. -/
def familyB (k : ℕ) : Set (SimpleGraph (Fin k ⊕ (Fin k → Fin 2))) := {G | InFamilyB k G}

theorem familyB_def (k : ℕ) : familyB k = {G | InFamilyB k G} := rfl

@[simp, grind =] theorem mem_familyB_iff {k : ℕ} {G : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} :
    G ∈ familyB k ↔ InFamilyB k G := Iff.rfl

/-- Characterization of when `circGraph H₁ H₂` lies in $\mathcal{B}_k$, valid for all `k : ℕ`
(in particular for `2 ≤ k`). -/
theorem circGraph_mem_familyB_iff {k : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin 2)) :
    circGraph H₁ H₂ ∈ familyB k ↔
      ∀ i : Fin k,
        IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i) := by
  rw [mem_familyB_iff, inFamilyB_iff]
  constructor
  · rintro ⟨H₁', E, hcov, hcirc⟩
    rw [circGraph_inj] at hcirc; rcases hcirc with ⟨rfl, rfl⟩
    have hdisj : Disjoint (⋃ i : Fin k, E i) Sym2.diagSet := by
      rw [Set.disjoint_iUnion_left]
      exact fun i ↦ Set.disjoint_left.mpr fun e heE ↦
        not_isDiag_of_mem_edgeSet _ ((hcov i).subset_edgeSet heE)
    have hedge : (fromEdgeSet (⋃ i : Fin k, E i)).edgeSet = ⋃ i : Fin k, E i := by
      rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    intro i
    refine (hcov i).mono_right ?_ (edgeSubsetL_subset_bipartiteB _ i)
    rw [edgeSubsetL_def, hedge]
    exact Set.subset_inter (Set.subset_iUnion E i) (hcov i).subset_edgeSet
  · intro hcov
    refine ⟨H₁, fun i ↦ edgeSubsetL H₂ i, hcov, ?_⟩
    rw [iUnion_edgeSubsetL, fromEdgeSet_edgeSet]

/-- Non-vacuity witness: `circGraph ⊤ ⊤` belongs to `familyB k` for every `k : ℕ`. -/
theorem circGraph_top_top_mem_familyB (k : ℕ) :
    circGraph (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k → Fin 2)) ∈ familyB k := by
  rw [circGraph_mem_familyB_iff]
  intro i
  refine ⟨edgeSubsetL_subset_bipartiteB _ i, fun x hx ↦ ?_⟩
  refine ⟨s(x, fun _ ↦ 0), ?_, Sym2.mem_mk_left _ _⟩
  rw [mk_mem_edgeSubsetL]
  have hxi : x i = 1 := by simpa using hx i (self_mem_closedNbr ⊤ i)
  refine ⟨fun h ↦ ?_, by simp [hxi]⟩
  have h01 : (1 : Fin 2) = 0 := hxi ▸ congrFun h i
  exact absurd h01 (by decide)

end FamilyB

/-! ### 5. Construction of $\mathcal{C}_k$ -/

section FamilyC

/-- The bipartite graph `C_i^k` on `Fin k → Fin 3` joining vertices whose `i`-th coordinates are
`{0, 1}` (representing `{1, 2}`) and whose remaining coordinates differ by at most `1`. -/
def bipartiteC (k : ℕ) (i : Fin k) : SimpleGraph (Fin k → Fin 3) where
  Adj x y := ((x i = 0 ∧ y i = 1) ∨ (y i = 0 ∧ x i = 1)) ∧
    ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1
  symm := ⟨fun _ _ ⟨hxy, hrest⟩ ↦ ⟨hxy.symm, fun t ht ↦ by
    rw [← Int.natAbs_neg, neg_sub]; exact hrest t ht⟩⟩
  loopless := ⟨fun _ ⟨hxx, _⟩ ↦ by
    rcases hxx with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact absurd (h0.symm.trans h1) (by decide)⟩

theorem bipartiteC_def (k : ℕ) (i : Fin k) :
    bipartiteC k i =
      { Adj := fun x y ↦ ((x i = 0 ∧ y i = 1) ∨ (y i = 0 ∧ x i = 1)) ∧
          ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1
        symm := ⟨fun _ _ ⟨hxy, hrest⟩ ↦ ⟨hxy.symm, fun t ht ↦ by
          rw [← Int.natAbs_neg, neg_sub]; exact hrest t ht⟩⟩
        loopless := ⟨fun _ ⟨hxx, _⟩ ↦ by
          rcases hxx with h | h <;> exact absurd (h.1.symm.trans h.2) (by decide)⟩ } := rfl

@[simp, grind =] theorem bipartiteC_adj {k : ℕ} {i : Fin k} {x y : Fin k → Fin 3} :
    (bipartiteC k i).Adj x y ↔
      ((x i = 0 ∧ y i = 1) ∨ (y i = 0 ∧ x i = 1)) ∧
        ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1 := Iff.rfl

/-- Decidable adjacency instance for `bipartiteC`. -/
instance instDecidableRelBipartiteCAdj (k : ℕ) (i : Fin k) :
    DecidableRel (bipartiteC k i).Adj := fun x y ↦
  inferInstanceAs (Decidable (((x i = 0 ∧ y i = 1) ∨ (y i = 0 ∧ x i = 1)) ∧
    ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1))

/-- Adjacent vertices in `bipartiteC k i` differ by at most `1` in every coordinate. -/
theorem bipartiteC_adj_natAbs_le {k : ℕ} {i : Fin k} {x y : Fin k → Fin 3}
    (h : (bipartiteC k i).Adj x y) (t : Fin k) : Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1 := by
  by_cases ht : t = i
  · subst ht; rcases h.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
  · exact h.2 t ht

/-- The bipartite graph `D_i^k` on `Fin k → Fin 3` joining vertices whose `i`-th coordinates are
`{1, 2}` (representing `{2, 3}`) and whose remaining coordinates differ by at most `1`. -/
def bipartiteD (k : ℕ) (i : Fin k) : SimpleGraph (Fin k → Fin 3) where
  Adj x y := ((x i = 1 ∧ y i = 2) ∨ (y i = 1 ∧ x i = 2)) ∧
    ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1
  symm := ⟨fun _ _ ⟨hxy, hrest⟩ ↦ ⟨hxy.symm, fun t ht ↦ by
    rw [← Int.natAbs_neg, neg_sub]; exact hrest t ht⟩⟩
  loopless := ⟨fun _ ⟨hxx, _⟩ ↦ by
    rcases hxx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)⟩

theorem bipartiteD_def (k : ℕ) (i : Fin k) :
    bipartiteD k i =
      { Adj := fun x y ↦ ((x i = 1 ∧ y i = 2) ∨ (y i = 1 ∧ x i = 2)) ∧
          ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1
        symm := ⟨fun _ _ ⟨hxy, hrest⟩ ↦ ⟨hxy.symm, fun t ht ↦ by
          rw [← Int.natAbs_neg, neg_sub]; exact hrest t ht⟩⟩
        loopless := ⟨fun _ ⟨hxx, _⟩ ↦ by
          rcases hxx with h | h <;> exact absurd (h.1.symm.trans h.2) (by decide)⟩ } := rfl

@[simp, grind =] theorem bipartiteD_adj {k : ℕ} {i : Fin k} {x y : Fin k → Fin 3} :
    (bipartiteD k i).Adj x y ↔
      ((x i = 1 ∧ y i = 2) ∨ (y i = 1 ∧ x i = 2)) ∧
        ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1 := Iff.rfl

/-- Decidable adjacency instance for `bipartiteD`. -/
instance instDecidableRelBipartiteDAdj (k : ℕ) (i : Fin k) :
    DecidableRel (bipartiteD k i).Adj := fun x y ↦
  inferInstanceAs (Decidable (((x i = 1 ∧ y i = 2) ∨ (y i = 1 ∧ x i = 2)) ∧
    ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1))

/-- Adjacent vertices in `bipartiteD k i` differ by at most `1` in every coordinate. -/
theorem bipartiteD_adj_natAbs_le {k : ℕ} {i : Fin k} {x y : Fin k → Fin 3}
    (h : (bipartiteD k i).Adj x y) (t : Fin k) : Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1 := by
  by_cases ht : t = i
  · subst ht; rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · exact h.2 t ht

/-- Characterization of edges in `⋃ i, (E(C_i^k) ∪ E(D_i^k))` as pairs of distinct tuples
differing by at most `1` in every coordinate. -/
theorem mem_iUnion_edgeSet_bipartiteC_union_bipartiteD {k : ℕ} {x y : Fin k → Fin 3} :
    s(x, y) ∈ (⋃ i : Fin k, (bipartiteC k i).edgeSet ∪ (bipartiteD k i).edgeSet) ↔
      x ≠ y ∧ ∀ t : Fin k, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1 := by
  simp only [Set.mem_iUnion, Set.mem_union, mem_edgeSet]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨h.ne, bipartiteC_adj_natAbs_le h⟩
    · exact ⟨h.ne, bipartiteD_adj_natAbs_le h⟩
  · rintro ⟨hne, hle⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, ?_⟩
    have hli : Int.natAbs ((x i : ℤ) - (y i : ℤ)) ≤ 1 := hle i
    have hrest : ∀ t ≠ i, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1 := fun t _ ↦ hle t
    have h012 : (x i = 0 ∧ y i = 1) ∨ (y i = 0 ∧ x i = 1) ∨
        (x i = 1 ∧ y i = 2) ∨ (y i = 1 ∧ x i = 2) := by omega
    rcases h012 with h | h | h | h
    · exact Or.inl ⟨Or.inl h, hrest⟩
    · exact Or.inl ⟨Or.inr h, hrest⟩
    · exact Or.inr ⟨Or.inl h, hrest⟩
    · exact Or.inr ⟨Or.inr h, hrest⟩

/-- The slice `S_i^k = [3]^k_{[k]}({2, 3}) ∩ [3]^k_i(3)` (represented on `Fin 3` by `{1, 2}` and
`2`). -/
def topTwoThreeSlice (k : ℕ) (i : Fin k) : Set (Fin k → Fin 3) :=
  coordSlice Set.univ {1, 2} ∩ coordSliceSingleVal i 2

theorem topTwoThreeSlice_def (k : ℕ) (i : Fin k) :
    topTwoThreeSlice k i = coordSlice Set.univ {1, 2} ∩ coordSliceSingleVal i 2 := rfl

@[simp, grind =] theorem mem_topTwoThreeSlice {k : ℕ} {i : Fin k} {x : Fin k → Fin 3} :
    x ∈ topTwoThreeSlice k i ↔ (∀ t : Fin k, x t = 1 ∨ x t = 2) ∧ x i = 2 := by
  simp [topTwoThreeSlice]

/-- `topTwoThreeSlice k i` is contained in `coordSliceSingleVal i 2`. -/
theorem topTwoThreeSlice_subset_coordSliceSingleVal (k : ℕ) (i : Fin k) :
    topTwoThreeSlice k i ⊆ coordSliceSingleVal i 2 := Set.inter_subset_right

/-- Cardinality of `topTwoThreeSlice k i`: `|S_i^k| = 2 ^ (k - 1)`. -/
theorem ncard_topTwoThreeSlice (k : ℕ) (i : Fin k) :
    (topTwoThreeSlice k i).ncard = 2 ^ (k - 1) := by
  classical
  let T : Finset (Fin k → Fin 3) :=
    Fintype.piFinset fun t : Fin k ↦ if t = i then ({2} : Finset (Fin 3)) else {1, 2}
  have hset : topTwoThreeSlice k i = (T : Set (Fin k → Fin 3)) := by
    ext x; simp only [mem_topTwoThreeSlice, Finset.mem_coe, Fintype.mem_piFinset, T]
    refine ⟨fun ⟨hall, hi⟩ t ↦ ?_, fun ht ↦ ⟨fun t ↦ ?_, ?_⟩⟩
    · split_ifs with hti
      · subst hti; simp [hi]
      · simpa using hall t
    · have hxt := ht t; split_ifs at hxt with hti
      · exact Or.inr (Finset.mem_singleton.mp hxt)
      · simpa using hxt
    · simpa using ht i
  rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset]
  have hprod : (∏ t : Fin k, (if t = i then ({2} : Finset (Fin 3)) else {1, 2}).card) =
      ∏ t : Fin k, if t = i then 1 else 2 :=
    Finset.prod_congr rfl fun t _ ↦ by split_ifs <;> decide
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul,
    show (Finset.univ.filter fun t : Fin k ↦ ¬t = i) = ({i}ᶜ : Finset (Fin k)) from by ext; simp,
    Finset.card_compl, Fintype.card_fin, Finset.card_singleton]

/-- The edge subset `M_i(H₂) = E(H₂) ∩ E(C_i^k)`. -/
def edgeSubsetM {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    Set (Sym2 (Fin k → Fin 3)) := H₂.edgeSet ∩ (bipartiteC k i).edgeSet

theorem edgeSubsetM_def {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    edgeSubsetM H₂ i = H₂.edgeSet ∩ (bipartiteC k i).edgeSet := rfl

@[simp, grind =] theorem mem_edgeSubsetM {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k)
    (e : Sym2 (Fin k → Fin 3)) :
    e ∈ edgeSubsetM H₂ i ↔ e ∈ H₂.edgeSet ∧ e ∈ (bipartiteC k i).edgeSet := Iff.rfl

theorem mk_mem_edgeSubsetM {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k)
    (x y : Fin k → Fin 3) :
    s(x, y) ∈ edgeSubsetM H₂ i ↔ H₂.Adj x y ∧ (bipartiteC k i).Adj x y := Iff.rfl

/-- `edgeSubsetM` is monotone in `H₂`. -/
@[gcongr, mono] theorem edgeSubsetM_mono {k : ℕ} {H₂ H₂' : SimpleGraph (Fin k → Fin 3)}
    (h : H₂ ≤ H₂') (i : Fin k) : edgeSubsetM H₂ i ⊆ edgeSubsetM H₂' i :=
  Set.inter_subset_inter_left _ (edgeSet_mono h)

/-- `edgeSubsetM H₂ i` is contained in `H₂.edgeSet`. -/
theorem edgeSubsetM_subset_edgeSet {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    edgeSubsetM H₂ i ⊆ H₂.edgeSet := Set.inter_subset_left

/-- `edgeSubsetM H₂ i` is contained in `(bipartiteC k i).edgeSet`. -/
theorem edgeSubsetM_subset_bipartiteC {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    edgeSubsetM H₂ i ⊆ (bipartiteC k i).edgeSet := Set.inter_subset_right

/-- The finite edge set `M_i(H₂) = E(H₂) ∩ E(C_i^k)` as a `Finset`. -/
def edgeFinsetM {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) [Fintype H₂.edgeSet] (i : Fin k) :
    Finset (Sym2 (Fin k → Fin 3)) := H₂.edgeFinset ∩ (bipartiteC k i).edgeFinset

theorem edgeFinsetM_def {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) [Fintype H₂.edgeSet]
    (i : Fin k) : edgeFinsetM H₂ i = H₂.edgeFinset ∩ (bipartiteC k i).edgeFinset := rfl

@[simp, norm_cast] theorem coe_edgeFinsetM {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3))
    [Fintype H₂.edgeSet] (i : Fin k) :
    (edgeFinsetM H₂ i : Set (Sym2 (Fin k → Fin 3))) = edgeSubsetM H₂ i := by
  simp [edgeFinsetM, edgeSubsetM]

@[simp] theorem mem_edgeFinsetM {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)} [Fintype H₂.edgeSet]
    {i : Fin k} {e : Sym2 (Fin k → Fin 3)} : e ∈ edgeFinsetM H₂ i ↔ e ∈ edgeSubsetM H₂ i := by
  rw [← Finset.mem_coe, coe_edgeFinsetM]

/-- `edgeFinsetM` is monotone in `H₂`. -/
@[gcongr, mono] theorem edgeFinsetM_mono {k : ℕ} {H₂ H₂' : SimpleGraph (Fin k → Fin 3)}
    [Fintype H₂.edgeSet] [Fintype H₂'.edgeSet] (h : H₂ ≤ H₂') (i : Fin k) :
    edgeFinsetM H₂ i ⊆ edgeFinsetM H₂' i := by
  rw [← Finset.coe_subset, coe_edgeFinsetM, coe_edgeFinsetM]; exact edgeSubsetM_mono h i

/-- The edge subset `N_i(H₂) = E(H₂) ∩ E(D_i^k)`. -/
def edgeSubsetN {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    Set (Sym2 (Fin k → Fin 3)) := H₂.edgeSet ∩ (bipartiteD k i).edgeSet

theorem edgeSubsetN_def {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    edgeSubsetN H₂ i = H₂.edgeSet ∩ (bipartiteD k i).edgeSet := rfl

@[simp, grind =] theorem mem_edgeSubsetN {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k)
    (e : Sym2 (Fin k → Fin 3)) :
    e ∈ edgeSubsetN H₂ i ↔ e ∈ H₂.edgeSet ∧ e ∈ (bipartiteD k i).edgeSet := Iff.rfl

theorem mk_mem_edgeSubsetN {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k)
    (x y : Fin k → Fin 3) :
    s(x, y) ∈ edgeSubsetN H₂ i ↔ H₂.Adj x y ∧ (bipartiteD k i).Adj x y := Iff.rfl

/-- `edgeSubsetN` is monotone in `H₂`. -/
@[gcongr, mono] theorem edgeSubsetN_mono {k : ℕ} {H₂ H₂' : SimpleGraph (Fin k → Fin 3)}
    (h : H₂ ≤ H₂') (i : Fin k) : edgeSubsetN H₂ i ⊆ edgeSubsetN H₂' i :=
  Set.inter_subset_inter_left _ (edgeSet_mono h)

/-- `edgeSubsetN H₂ i` is contained in `H₂.edgeSet`. -/
theorem edgeSubsetN_subset_edgeSet {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    edgeSubsetN H₂ i ⊆ H₂.edgeSet := Set.inter_subset_left

/-- `edgeSubsetN H₂ i` is contained in `(bipartiteD k i).edgeSet`. -/
theorem edgeSubsetN_subset_bipartiteD {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) (i : Fin k) :
    edgeSubsetN H₂ i ⊆ (bipartiteD k i).edgeSet := Set.inter_subset_right

/-- The finite edge set `N_i(H₂) = E(H₂) ∩ E(D_i^k)` as a `Finset`. -/
def edgeFinsetN {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) [Fintype H₂.edgeSet] (i : Fin k) :
    Finset (Sym2 (Fin k → Fin 3)) := H₂.edgeFinset ∩ (bipartiteD k i).edgeFinset

theorem edgeFinsetN_def {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) [Fintype H₂.edgeSet]
    (i : Fin k) : edgeFinsetN H₂ i = H₂.edgeFinset ∩ (bipartiteD k i).edgeFinset := rfl

@[simp, norm_cast] theorem coe_edgeFinsetN {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3))
    [Fintype H₂.edgeSet] (i : Fin k) :
    (edgeFinsetN H₂ i : Set (Sym2 (Fin k → Fin 3))) = edgeSubsetN H₂ i := by
  simp [edgeFinsetN, edgeSubsetN]

@[simp] theorem mem_edgeFinsetN {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)} [Fintype H₂.edgeSet]
    {i : Fin k} {e : Sym2 (Fin k → Fin 3)} : e ∈ edgeFinsetN H₂ i ↔ e ∈ edgeSubsetN H₂ i := by
  rw [← Finset.mem_coe, coe_edgeFinsetN]

/-- `edgeFinsetN` is monotone in `H₂`. -/
@[gcongr, mono] theorem edgeFinsetN_mono {k : ℕ} {H₂ H₂' : SimpleGraph (Fin k → Fin 3)}
    [Fintype H₂.edgeSet] [Fintype H₂'.edgeSet] (h : H₂ ≤ H₂') (i : Fin k) :
    edgeFinsetN H₂ i ⊆ edgeFinsetN H₂' i := by
  rw [← Finset.coe_subset, coe_edgeFinsetN, coe_edgeFinsetN]; exact edgeSubsetN_mono h i

/-- Predicate characterizing graphs in the family $\mathcal{C}_k$. -/
def InFamilyC (k : ℕ) (G : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))) : Prop :=
  ∃ E F : Fin k → Set (Sym2 (Fin k → Fin 3)),
    (∀ i : Fin k, IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (E i)) ∧
      (∀ i : Fin k, IsEdgeCovering (bipartiteD k i) (topTwoThreeSlice k i) (F i)) ∧
      G = circGraph ⊥ (fromEdgeSet (⋃ i : Fin k, E i ∪ F i))

theorem inFamilyC_def (k : ℕ) (G : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))) :
    InFamilyC k G =
      (∃ E F : Fin k → Set (Sym2 (Fin k → Fin 3)),
        (∀ i : Fin k, IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (E i)) ∧
          (∀ i : Fin k, IsEdgeCovering (bipartiteD k i) (topTwoThreeSlice k i) (F i)) ∧
          G = circGraph ⊥ (fromEdgeSet (⋃ i : Fin k, E i ∪ F i))) := rfl

@[simp, grind =] theorem inFamilyC_iff (k : ℕ) (G : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))) :
    InFamilyC k G ↔
      ∃ E F : Fin k → Set (Sym2 (Fin k → Fin 3)),
        (∀ i : Fin k, IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (E i)) ∧
          (∀ i : Fin k, IsEdgeCovering (bipartiteD k i) (topTwoThreeSlice k i) (F i)) ∧
          G = circGraph ⊥ (fromEdgeSet (⋃ i : Fin k, E i ∪ F i)) := Iff.rfl

/-- The family $\mathcal{C}_k$ of graphs on `Fin k ⊕ (Fin k → Fin 3)`. -/
def familyC (k : ℕ) : Set (SimpleGraph (Fin k ⊕ (Fin k → Fin 3))) := {G | InFamilyC k G}

theorem familyC_def (k : ℕ) : familyC k = {G | InFamilyC k G} := rfl

@[simp, grind =] theorem mem_familyC_iff {k : ℕ} {G : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} :
    G ∈ familyC k ↔ InFamilyC k G := Iff.rfl

/-- Characterization of when `circGraph ⊥ H₂` lies in $\mathcal{C}_k$, valid for all `k : ℕ`
(in particular for `2 ≤ k`). -/
theorem circGraph_bot_mem_familyC_iff {k : ℕ} (H₂ : SimpleGraph (Fin k → Fin 3)) :
    circGraph (⊥ : SimpleGraph (Fin k)) H₂ ∈ familyC k ↔
      H₂.edgeSet ⊆ (⋃ i : Fin k, (bipartiteC k i).edgeSet ∪ (bipartiteD k i).edgeSet) ∧
        (∀ i : Fin k,
          IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (edgeSubsetM H₂ i)) ∧
        (∀ i : Fin k,
          IsEdgeCovering (bipartiteD k i) (topTwoThreeSlice k i) (edgeSubsetN H₂ i)) := by
  rw [mem_familyC_iff, inFamilyC_iff]
  constructor
  · rintro ⟨E, F, hcovC, hcovD, hcirc⟩
    rw [circGraph_inj] at hcirc; rcases hcirc with ⟨_, rfl⟩
    have hdisj : Disjoint (⋃ i : Fin k, E i ∪ F i) Sym2.diagSet := by
      rw [Set.disjoint_iUnion_left]
      refine fun i ↦ Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun e h ↦ ?_,
        Set.disjoint_left.mpr fun e h ↦ ?_⟩
      · exact not_isDiag_of_mem_edgeSet _ ((hcovC i).subset_edgeSet h)
      · exact not_isDiag_of_mem_edgeSet _ ((hcovD i).subset_edgeSet h)
    have hedge : (fromEdgeSet (⋃ i : Fin k, E i ∪ F i)).edgeSet = ⋃ i : Fin k, E i ∪ F i := by
      rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hedge]
      exact Set.iUnion_mono fun i ↦ Set.union_subset_union
        (hcovC i).subset_edgeSet (hcovD i).subset_edgeSet
    · refine (hcovC i).mono_right ?_ (edgeSubsetM_subset_bipartiteC _ i)
      rw [edgeSubsetM_def, hedge]
      exact Set.subset_inter (Set.subset_iUnion_of_subset i Set.subset_union_left)
        (hcovC i).subset_edgeSet
    · refine (hcovD i).mono_right ?_ (edgeSubsetN_subset_bipartiteD _ i)
      rw [edgeSubsetN_def, hedge]
      exact Set.subset_inter (Set.subset_iUnion_of_subset i Set.subset_union_right)
        (hcovD i).subset_edgeSet
  · rintro ⟨hsub, hcovC, hcovD⟩
    refine ⟨fun i ↦ edgeSubsetM H₂ i, fun i ↦ edgeSubsetN H₂ i, hcovC, hcovD, ?_⟩
    have hunion : (⋃ i : Fin k, edgeSubsetM H₂ i ∪ edgeSubsetN H₂ i) = H₂.edgeSet := by
      simp only [edgeSubsetM_def, edgeSubsetN_def, ← Set.inter_union_distrib_left,
        ← Set.inter_iUnion]
      exact Set.inter_eq_left.mpr hsub
    rw [hunion, fromEdgeSet_edgeSet]

/-- Non-vacuity witness: `circGraph ⊥ (⨆ i, bipartiteC k i ⊔ bipartiteD k i)` belongs to
`familyC k` for every `k : ℕ`. -/
theorem circGraph_bot_iSup_mem_familyC (k : ℕ) :
    circGraph (⊥ : SimpleGraph (Fin k))
      (⨆ i : Fin k, bipartiteC k i ⊔ bipartiteD k i) ∈ familyC k := by
  rw [circGraph_bot_mem_familyC_iff]
  refine ⟨?_, fun i ↦ ⟨edgeSubsetM_subset_bipartiteC _ i, fun x hx ↦ ?_⟩,
    fun i ↦ ⟨edgeSubsetN_subset_bipartiteD _ i, fun x hx ↦ ?_⟩⟩
  · simp [edgeSet_iSup]
  · have hxi : x i = 1 := by simpa using hx
    let y : Fin k → Fin 3 := Function.update x i 0
    have hC : (bipartiteC k i).Adj x y := ⟨Or.inr ⟨by simp [y], hxi⟩, fun t ht ↦ by simp [y, ht]⟩
    refine ⟨s(x, y), ?_, Sym2.mem_mk_left _ _⟩
    rw [mk_mem_edgeSubsetM]
    exact ⟨iSup_adj.mpr ⟨i, Or.inl hC⟩, hC⟩
  · have hxi : x i = 2 := (mem_topTwoThreeSlice.mp hx).2
    let y : Fin k → Fin 3 := Function.update x i 1
    have hD : (bipartiteD k i).Adj x y := ⟨Or.inr ⟨by simp [y], hxi⟩, fun t ht ↦ by simp [y, ht]⟩
    refine ⟨s(x, y), ?_, Sym2.mem_mk_left _ _⟩
    rw [mk_mem_edgeSubsetN]
    exact ⟨iSup_adj.mpr ⟨i, Or.inr hD⟩, hD⟩

end FamilyC

end Papers.arxiv_2101_02838
