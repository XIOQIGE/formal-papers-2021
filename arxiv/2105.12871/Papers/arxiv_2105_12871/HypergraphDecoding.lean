module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Astudillo, Ekram Hossain, Nelson
   L. S. da Fonseca, "Random Access Based on Maximum Average Distance Code for Massive MTC in
   Cellular IoT Networks", arXiv:2105.12871 (v1), https://arxiv.org/abs/2105.12871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_12871.MadCode
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.PartiteMatching

import Mathlib.Tactic.FinCases

/-!
# Hypergraph Code Representation and CeRA Decoding

This module formalizes Section II-D through Section II-F (including Figure 1) of Astudillo,
Hossain, and da Fonseca, *"Random Access Based on Maximum Average Distance Code for Massive MTC in
Cellular IoT Networks"* (`arXiv:2105.12871v1`):

1. **Hypergraph representation of codes**: `codewordEdge`, `codeUniformHypergraph`, and
   `codeHypergraph`, modeling a code `C ⊆ Fin n → Fin r` as an `n`-partite `n`-uniform hypergraph
   on `Fin n × Fin r` with parts `{x : Fin n × Fin r | x.1 = i}` and one hyperedge per codeword.
2. **Code-expanded random access (CeRA) decoding**: `detectedVertexFinset`, `detectedVertexSet`,
   `inferredCodewords`, induced-subhypergraph membership (`mem_induce_codeUniformHypergraph_iff`,
   `mem_induce_codeHypergraph_edgeSet_iff`), and the decoding bijection and cardinality identities
   (`mem_inferredCodewords_iff_codewordEdge_mem_induce`,
   `mem_inferredCodewords_iff_coe_codewordEdge_mem_induce`, `inferredCodewordsEquivInducedEdges`,
   `card_inferredCodewords_eq_card_inducedEdges`, `card_inferredCodewords_eq_size_induce`).
3. **Superframe transmission and example comparison**: `superframeDetectedPreambles`,
   `superframeInferredCodewords`, `transmitted_mem_superframeInferredCodewords`, the `9`-word
   ambiguity count `card_superframeInferredCodewords_ceraCode_two_four_eight` for sub-alphabet
   CeRA, and `example_section_two_optCeRA_two_eight_two` for `(2, 8, 2)`-OptCeRA (`5` and `3`
   inferred codewords on the concrete transmissions and at most `6` for any `3` transmitted
   codewords).

## Main declarations

- `Papers.arxiv_2105_12871.codewordEdge`, `Papers.arxiv_2105_12871.codewordEdge_def`,
  `Papers.arxiv_2105_12871.mem_codewordEdge_iff`,
  `Papers.arxiv_2105_12871.card_codewordEdge`,
  `Papers.arxiv_2105_12871.codewordEdge_injective`,
  `Papers.arxiv_2105_12871.existsUnique_mem_codewordEdge_fst`.
- `Papers.arxiv_2105_12871.codeUniformHypergraph`,
  `Papers.arxiv_2105_12871.codeUniformHypergraph_def`,
  `Papers.arxiv_2105_12871.mem_codeUniformHypergraph_edges_iff`,
  `Papers.arxiv_2105_12871.card_codeUniformHypergraph_edges`.
- `Papers.arxiv_2105_12871.codeHypergraph`, `Papers.arxiv_2105_12871.codeHypergraph_def`,
  `Papers.arxiv_2105_12871.codeHypergraph_vertexSet`,
  `Papers.arxiv_2105_12871.mem_codeHypergraph_edgeSet_iff`,
  `Papers.arxiv_2105_12871.codeHypergraph_size`,
  `Papers.arxiv_2105_12871.codeHypergraph_isPartite`,
  `Papers.arxiv_2105_12871.codeHypergraph_isUniform`,
  `Papers.arxiv_2105_12871.codeHypergraph_hasNonemptyEdges`.
- `Papers.arxiv_2105_12871.detectedVertexFinset`,
  `Papers.arxiv_2105_12871.detectedVertexFinset_def`,
  `Papers.arxiv_2105_12871.mem_detectedVertexFinset_iff`,
  `Papers.arxiv_2105_12871.detectedVertexSet`,
  `Papers.arxiv_2105_12871.detectedVertexSet_def`,
  `Papers.arxiv_2105_12871.mem_detectedVertexSet_iff`,
  `Papers.arxiv_2105_12871.coe_detectedVertexFinset`.
- `Papers.arxiv_2105_12871.inferredCodewords`,
  `Papers.arxiv_2105_12871.inferredCodewords_def`,
  `Papers.arxiv_2105_12871.mem_inferredCodewords_iff`,
  `Papers.arxiv_2105_12871.mem_induce_codeUniformHypergraph_iff`,
  `Papers.arxiv_2105_12871.mem_induce_codeHypergraph_edgeSet_iff`,
  `Papers.arxiv_2105_12871.mem_inferredCodewords_iff_codewordEdge_mem_induce`,
  `Papers.arxiv_2105_12871.mem_inferredCodewords_iff_coe_codewordEdge_mem_induce`,
  `Papers.arxiv_2105_12871.inferredCodewordsEquivInducedEdges`,
  `Papers.arxiv_2105_12871.card_inferredCodewords_eq_card_inducedEdges`,
  `Papers.arxiv_2105_12871.card_inferredCodewords_eq_size_induce`.
- `Papers.arxiv_2105_12871.superframeDetectedPreambles`,
  `Papers.arxiv_2105_12871.superframeDetectedPreambles_def`,
  `Papers.arxiv_2105_12871.mem_superframeDetectedPreambles_iff`,
  `Papers.arxiv_2105_12871.superframeInferredCodewords`,
  `Papers.arxiv_2105_12871.superframeInferredCodewords_def`,
  `Papers.arxiv_2105_12871.mem_superframeInferredCodewords_iff`,
  `Papers.arxiv_2105_12871.transmitted_mem_superframeInferredCodewords`,
  `Papers.arxiv_2105_12871.card_superframeInferredCodewords_ceraCode_two_four_eight`,
  `Papers.arxiv_2105_12871.example_section_two_optCeRA_two_eight_two`.

## Source correspondence

- Section II-D (Hypergraph representation of codes): `codewordEdge`, `codeUniformHypergraph`,
  `codeHypergraph`, `codeHypergraph_isPartite`, `codeHypergraph_isUniform`.
- Section II-E (Definitions 1–2, Lemma 1): `detectedVertexFinset`, `detectedVertexSet`,
  `inferredCodewords`, `mem_induce_codeUniformHypergraph_iff`,
  `mem_induce_codeHypergraph_edgeSet_iff`, `mem_inferredCodewords_iff_codewordEdge_mem_induce`,
  `mem_inferredCodewords_iff_coe_codewordEdge_mem_induce`, `inferredCodewordsEquivInducedEdges`,
  `card_inferredCodewords_eq_card_inducedEdges`, `card_inferredCodewords_eq_size_induce`.
- Section II-F (Example and Figure 1): `superframeDetectedPreambles`,
  `superframeInferredCodewords`, `transmitted_mem_superframeInferredCodewords`,
  `card_superframeInferredCodewords_ceraCode_two_four_eight`,
  `example_section_two_optCeRA_two_eight_two`.
-/

@[expose] public section

namespace Papers.arxiv_2105_12871

open Finset
open scoped Hypergraph

/-! ### Hypergraph representation of codes -/

section HypergraphRepresentation

variable {n r : ℕ}

/-- The `n`-element hyperedge `{(i, c i) | i : Fin n}` in `Fin n × Fin r` associated with a
codeword `c : Fin n → Fin r`. -/
def codewordEdge (c : Fin n → Fin r) : Finset (Fin n × Fin r) :=
  Finset.univ.image (fun i : Fin n ↦ (i, c i))

/-- Definitional unfolding of `codewordEdge`. -/
lemma codewordEdge_def (c : Fin n → Fin r) :
    codewordEdge c = Finset.univ.image (fun i : Fin n ↦ (i, c i)) := rfl

/-- Membership characterization for `codewordEdge c`. -/
@[simp, grind =]
theorem mem_codewordEdge_iff {c : Fin n → Fin r} {x : Fin n × Fin r} :
    x ∈ codewordEdge c ↔ x.2 = c x.1 := by
  rw [codewordEdge_def, Finset.mem_image]
  exact ⟨fun ⟨_, _, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨x.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩⟩

/-- Every codeword hyperedge `codewordEdge c` has cardinality `n`. -/
@[simp]
theorem card_codewordEdge (c : Fin n → Fin r) : (codewordEdge c).card = n := by
  rw [codewordEdge_def, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

/-- Different codewords yield distinct hyperedges in `Fin n × Fin r`. -/
theorem codewordEdge_injective : Function.Injective (codewordEdge (n := n) (r := r)) := by
  intro c₁ c₂ h
  funext i
  have hi : (i, c₁ i) ∈ codewordEdge c₂ := h ▸ mem_codewordEdge_iff.mpr rfl
  exact mem_codewordEdge_iff.mp hi

/-- Each codeword hyperedge `codewordEdge c` contains a unique vertex in the `i`-th subframe
part `{x : Fin n × Fin r | x.1 = i}`. -/
theorem existsUnique_mem_codewordEdge_fst (c : Fin n → Fin r) (i : Fin n) :
    ∃! x : Fin n × Fin r, x ∈ codewordEdge c ∧ x.1 = i := by
  refine ⟨(i, c i), ⟨mem_codewordEdge_iff.mpr rfl, rfl⟩, ?_⟩
  rintro x ⟨hx, rfl⟩
  exact Prod.ext rfl (mem_codewordEdge_iff.mp hx)

/-- The finite `n`-uniform hypergraph on `Fin n × Fin r` whose hyperedges are `codewordEdge c`
for `c ∈ C`. -/
def codeUniformHypergraph (C : Finset (Fin n → Fin r)) :
    TauCeti.UniformHypergraph n (Fin n × Fin r) where
  edges := C.image codewordEdge
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨c, -, rfl⟩
    exact card_codewordEdge c

/-- Definitional unfolding of `codeUniformHypergraph`. -/
lemma codeUniformHypergraph_def (C : Finset (Fin n → Fin r)) :
    codeUniformHypergraph C =
      ⟨C.image codewordEdge, fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨c, -, rfl⟩
        exact card_codewordEdge c⟩ := rfl

/-- Membership characterization for `(codeUniformHypergraph C).edges`. -/
@[simp, grind =]
theorem mem_codeUniformHypergraph_edges_iff {C : Finset (Fin n → Fin r)}
    {e : Finset (Fin n × Fin r)} :
    e ∈ (codeUniformHypergraph C).edges ↔ ∃ c ∈ C, codewordEdge c = e := by
  rw [codeUniformHypergraph_def, Finset.mem_image]

/-- The uniform hypergraph representation of `C` has `C.card` hyperedges. -/
@[simp]
theorem card_codeUniformHypergraph_edges (C : Finset (Fin n → Fin r)) :
    (codeUniformHypergraph C).edges.card = C.card := by
  rw [codeUniformHypergraph_def, Finset.card_image_of_injective _ codewordEdge_injective]

/-- The set-based hypergraph representation of a code `C ⊆ Fin n → Fin r` on `Fin n × Fin r`. -/
def codeHypergraph (C : Finset (Fin n → Fin r)) : Hypergraph (Fin n × Fin r) :=
  (codeUniformHypergraph C).toHypergraph

/-- Definitional unfolding of `codeHypergraph`. -/
lemma codeHypergraph_def (C : Finset (Fin n → Fin r)) :
    codeHypergraph C = (codeUniformHypergraph C).toHypergraph := rfl

/-- The vertex set of `codeHypergraph C` is `Set.univ` on `Fin n × Fin r`. -/
@[simp]
theorem codeHypergraph_vertexSet (C : Finset (Fin n → Fin r)) :
    V(codeHypergraph C) = Set.univ := by
  rw [codeHypergraph_def, TauCeti.UniformHypergraph.toHypergraph_vertexSet]

/-- Membership characterization for `E(codeHypergraph C)`. -/
@[simp, grind =]
theorem mem_codeHypergraph_edgeSet_iff {C : Finset (Fin n → Fin r)}
    {e : Set (Fin n × Fin r)} :
    e ∈ E(codeHypergraph C) ↔ ∃ c ∈ C, (codewordEdge c : Set (Fin n × Fin r)) = e := by
  rw [codeHypergraph_def, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  simp only [Set.mem_ofPred_eq, mem_codeUniformHypergraph_edges_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨codewordEdge c, ⟨c, hc, rfl⟩, rfl⟩

/-- The hypergraph `codeHypergraph C` has size `C.card`. -/
@[simp]
theorem codeHypergraph_size (C : Finset (Fin n → Fin r)) :
    (codeHypergraph C).size = C.card := by
  rw [codeHypergraph_def, TauCeti.UniformHypergraph.toHypergraph_size,
    card_codeUniformHypergraph_edges]

/-- The hypergraph `codeHypergraph C` is `n`-partite with respect to the canonical subframe
partition `fun i : Fin n ↦ {x : Fin n × Fin r | x.1 = i}`. -/
theorem codeHypergraph_isPartite (C : Finset (Fin n → Fin r)) :
    (codeHypergraph C).IsPartite n := by
  rw [Hypergraph.isPartite_def]
  refine ⟨fun i : Fin n ↦ {x : Fin n × Fin r | x.1 = i}, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  · ext x
    simp
  · rintro e he i
    obtain ⟨c, -, rfl⟩ := mem_codeHypergraph_edgeSet_iff.mp he
    exact existsUnique_mem_codewordEdge_fst c i

/-- The hypergraph `codeHypergraph C` is `n`-uniform. -/
theorem codeHypergraph_isUniform (C : Finset (Fin n → Fin r)) :
    (codeHypergraph C).IsUniform n :=
  (codeHypergraph_isPartite C).isUniform

/-- Whenever `0 < n`, every hyperedge of `codeHypergraph C` is nonempty. -/
theorem codeHypergraph_hasNonemptyEdges (hn : 0 < n) (C : Finset (Fin n → Fin r)) :
    (codeHypergraph C).HasNonemptyEdges :=
  (codeHypergraph_isPartite C).hasNonemptyEdges hn

end HypergraphRepresentation

/-! ### Code-expanded random access decoding -/

section Decoding

variable {n r : ℕ}

/-- The finite vertex subset `{(i, j) | j ∈ Y i}` of `Fin n × Fin r` determined by the detected
preamble sets `Y : Fin n → Finset (Fin r)` across the `n` subframes. -/
def detectedVertexFinset (Y : Fin n → Finset (Fin r)) : Finset (Fin n × Fin r) :=
  Finset.univ.filter (fun x ↦ x.2 ∈ Y x.1)

/-- Definitional unfolding of `detectedVertexFinset`. -/
lemma detectedVertexFinset_def (Y : Fin n → Finset (Fin r)) :
    detectedVertexFinset Y = Finset.univ.filter (fun x ↦ x.2 ∈ Y x.1) := rfl

/-- Membership characterization for `detectedVertexFinset Y`. -/
@[simp, grind =]
theorem mem_detectedVertexFinset_iff {Y : Fin n → Finset (Fin r)} {x : Fin n × Fin r} :
    x ∈ detectedVertexFinset Y ↔ x.2 ∈ Y x.1 := by
  rw [detectedVertexFinset_def, Finset.mem_filter]
  simp

/-- The vertex subset `{x : Fin n × Fin r | x.2 ∈ Y x.1}` determined by the detected preamble
sets `Y : Fin n → Finset (Fin r)`. -/
def detectedVertexSet (Y : Fin n → Finset (Fin r)) : Set (Fin n × Fin r) :=
  {x | x.2 ∈ Y x.1}

/-- Definitional unfolding of `detectedVertexSet`. -/
lemma detectedVertexSet_def (Y : Fin n → Finset (Fin r)) :
    detectedVertexSet Y = {x | x.2 ∈ Y x.1} := rfl

/-- Membership characterization for `detectedVertexSet Y`. -/
@[simp, grind =]
theorem mem_detectedVertexSet_iff {Y : Fin n → Finset (Fin r)} {x : Fin n × Fin r} :
    x ∈ detectedVertexSet Y ↔ x.2 ∈ Y x.1 := Iff.rfl

/-- Coercion of `detectedVertexFinset Y` to `Set (Fin n × Fin r)` equals `detectedVertexSet Y`. -/
@[simp]
theorem coe_detectedVertexFinset (Y : Fin n → Finset (Fin r)) :
    (detectedVertexFinset Y : Set (Fin n × Fin r)) = detectedVertexSet Y := by
  ext x
  simp

/-- The finset of codewords in `C` whose coordinate `c i` lies in the detected preamble set
`Y i` at every subframe `i : Fin n`. -/
def inferredCodewords (C : Finset (Fin n → Fin r)) (Y : Fin n → Finset (Fin r)) :
    Finset (Fin n → Fin r) :=
  C.filter (fun c ↦ ∀ i : Fin n, c i ∈ Y i)

/-- Definitional unfolding of `inferredCodewords`. -/
lemma inferredCodewords_def (C : Finset (Fin n → Fin r)) (Y : Fin n → Finset (Fin r)) :
    inferredCodewords C Y = C.filter (fun c ↦ ∀ i : Fin n, c i ∈ Y i) := rfl

/-- Membership characterization for `inferredCodewords C Y`. -/
@[simp, grind =]
theorem mem_inferredCodewords_iff {C : Finset (Fin n → Fin r)}
    {Y : Fin n → Finset (Fin r)} {c : Fin n → Fin r} :
    c ∈ inferredCodewords C Y ↔ c ∈ C ∧ ∀ i : Fin n, c i ∈ Y i := by
  rw [inferredCodewords_def, Finset.mem_filter]

/-- A hyperedge `e` of `codeUniformHypergraph C` belongs to the subhypergraph induced by `Y` if
and only if `e ⊆ Y`. -/
theorem mem_induce_codeUniformHypergraph_iff {C : Finset (Fin n → Fin r)}
    {Y : Finset (Fin n × Fin r)} {e : Finset (Fin n × Fin r)}
    (he : e ∈ (codeUniformHypergraph C).edges) :
    e ∈ ((codeUniformHypergraph C).induce Y).edges ↔ e ⊆ Y := by
  rw [TauCeti.UniformHypergraph.mem_induce_edges_iff, and_iff_right he]

/-- A hyperedge `e` of `codeHypergraph C` belongs to the subhypergraph induced by `Y` if and only
if `e ⊆ Y`. -/
theorem mem_induce_codeHypergraph_edgeSet_iff {C : Finset (Fin n → Fin r)}
    {Y : Set (Fin n × Fin r)} {e : Set (Fin n × Fin r)}
    (he : e ∈ E(codeHypergraph C)) :
    e ∈ E((codeHypergraph C).induce Y) ↔ e ⊆ Y := by
  rw [Hypergraph.mem_induce_edgeSet_iff, and_iff_right he]

/-- A codeword `c` is inferred from detected preambles `Y` if and only if its hyperedge
`codewordEdge c` lies in `(codeUniformHypergraph C).induce (detectedVertexFinset Y)`. -/
theorem mem_inferredCodewords_iff_codewordEdge_mem_induce {C : Finset (Fin n → Fin r)}
    {Y : Fin n → Finset (Fin r)} {c : Fin n → Fin r} :
    c ∈ inferredCodewords C Y ↔
      codewordEdge c ∈ ((codeUniformHypergraph C).induce (detectedVertexFinset Y)).edges := by
  rw [mem_inferredCodewords_iff]
  constructor
  · rintro ⟨hc, hY⟩
    have he : codewordEdge c ∈ (codeUniformHypergraph C).edges :=
      mem_codeUniformHypergraph_edges_iff.mpr ⟨c, hc, rfl⟩
    refine (mem_induce_codeUniformHypergraph_iff he).mpr fun x hx ↦ ?_
    rw [mem_detectedVertexFinset_iff, mem_codewordEdge_iff.mp hx]
    exact hY x.1
  · intro hind
    obtain ⟨he, hsub⟩ := TauCeti.UniformHypergraph.mem_induce_edges_iff.mp hind
    obtain ⟨c', hc', hcc'⟩ := mem_codeUniformHypergraph_edges_iff.mp he
    refine ⟨codewordEdge_injective hcc' ▸ hc', fun i ↦ ?_⟩
    have hmem : (i, c i) ∈ codewordEdge c := mem_codewordEdge_iff.mpr rfl
    exact mem_detectedVertexFinset_iff.mp (hsub hmem)

/-- Set-hypergraph form of CeRA decoding: `c ∈ inferredCodewords C Y` if and only if
`(codewordEdge c : Set (Fin n × Fin r)) ∈ E((codeHypergraph C).induce (detectedVertexSet Y))`. -/
theorem mem_inferredCodewords_iff_coe_codewordEdge_mem_induce {C : Finset (Fin n → Fin r)}
    {Y : Fin n → Finset (Fin r)} {c : Fin n → Fin r} :
    c ∈ inferredCodewords C Y ↔
      (codewordEdge c : Set (Fin n × Fin r)) ∈
        E((codeHypergraph C).induce (detectedVertexSet Y)) := by
  rw [mem_inferredCodewords_iff_codewordEdge_mem_induce,
    TauCeti.UniformHypergraph.mem_induce_edges_iff, Hypergraph.mem_induce_edgeSet_iff,
    codeHypergraph_def, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
    ← coe_detectedVertexFinset, Finset.coe_subset]

/-- Bijection between the inferred codewords `inferredCodewords C Y` and the hyperedges of
`(codeUniformHypergraph C).induce (detectedVertexFinset Y)`. -/
noncomputable def inferredCodewordsEquivInducedEdges (C : Finset (Fin n → Fin r))
    (Y : Fin n → Finset (Fin r)) :
    {c // c ∈ inferredCodewords C Y} ≃
      {e // e ∈ ((codeUniformHypergraph C).induce (detectedVertexFinset Y)).edges} :=
  Equiv.ofBijective
    (fun c ↦ ⟨codewordEdge c.1, mem_inferredCodewords_iff_codewordEdge_mem_induce.mp c.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (codewordEdge_injective (congrArg Subtype.val h)),
     fun ⟨_, he⟩ ↦ by
       obtain ⟨heC, _⟩ := TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he
       obtain ⟨c, _, rfl⟩ := mem_codeUniformHypergraph_edges_iff.mp heC
       exact ⟨⟨c, mem_inferredCodewords_iff_codewordEdge_mem_induce.mpr he⟩, rfl⟩⟩

/-- The number of inferred codewords equals the number of hyperedges in the induced uniform
subhypergraph `(codeUniformHypergraph C).induce (detectedVertexFinset Y)`. -/
theorem card_inferredCodewords_eq_card_inducedEdges (C : Finset (Fin n → Fin r))
    (Y : Fin n → Finset (Fin r)) :
    (inferredCodewords C Y).card =
      ((codeUniformHypergraph C).induce (detectedVertexFinset Y)).edges.card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (inferredCodewordsEquivInducedEdges C Y)

/-- The number of inferred codewords equals the size of the induced set-hypergraph
`(codeHypergraph C).induce (detectedVertexSet Y)`. -/
theorem card_inferredCodewords_eq_size_induce (C : Finset (Fin n → Fin r))
    (Y : Fin n → Finset (Fin r)) :
    (inferredCodewords C Y).card = ((codeHypergraph C).induce (detectedVertexSet Y)).size := by
  rw [card_inferredCodewords_eq_card_inducedEdges, Hypergraph.size_def]
  have hedge : E((codeHypergraph C).induce (detectedVertexSet Y)) =
      (fun f : Finset (Fin n × Fin r) ↦ (f : Set (Fin n × Fin r))) ''
        (((codeUniformHypergraph C).induce (detectedVertexFinset Y)).edges :
          Set (Finset (Fin n × Fin r))) := by
    ext e
    simp only [Hypergraph.mem_induce_edgeSet_iff, codeHypergraph_def,
      TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq, Set.mem_image,
      Finset.mem_coe, TauCeti.UniformHypergraph.mem_induce_edges_iff, ← coe_detectedVertexFinset]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
      exact ⟨f, ⟨hf, hsub⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hsub⟩, rfl⟩
      exact ⟨⟨f, hf, rfl⟩, hsub⟩
  rw [hedge, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

end Decoding

/-! ### Superframe transmission and example comparison -/

section SuperframeExample

/-- The finset of preambles detected by the base station at subframe `i : Fin n` when `K`
devices transmit the codewords `tx : Fin K → (Fin n → Fin r)`. -/
def superframeDetectedPreambles {K n r : ℕ} (tx : Fin K → (Fin n → Fin r))
    (i : Fin n) : Finset (Fin r) :=
  Finset.univ.image (fun d ↦ tx d i)

/-- Definitional unfolding of `superframeDetectedPreambles`. -/
lemma superframeDetectedPreambles_def {K n r : ℕ} (tx : Fin K → (Fin n → Fin r))
    (i : Fin n) :
    superframeDetectedPreambles tx i = Finset.univ.image (fun d ↦ tx d i) := rfl

/-- Membership characterization for `superframeDetectedPreambles tx i`. -/
@[simp, grind =]
theorem mem_superframeDetectedPreambles_iff {K n r : ℕ}
    {tx : Fin K → (Fin n → Fin r)} {i : Fin n} {j : Fin r} :
    j ∈ superframeDetectedPreambles tx i ↔ ∃ d : Fin K, tx d i = j := by
  rw [superframeDetectedPreambles_def, Finset.mem_image]
  simp

/-- The finset of codewords in `C` inferred by the base station from the superframe preamble
transmissions `tx : Fin K → (Fin n → Fin r)`. -/
def superframeInferredCodewords {K n r : ℕ} (C : Finset (Fin n → Fin r))
    (tx : Fin K → (Fin n → Fin r)) : Finset (Fin n → Fin r) :=
  inferredCodewords C (superframeDetectedPreambles tx)

/-- Definitional unfolding of `superframeInferredCodewords`. -/
lemma superframeInferredCodewords_def {K n r : ℕ} (C : Finset (Fin n → Fin r))
    (tx : Fin K → (Fin n → Fin r)) :
    superframeInferredCodewords C tx =
      inferredCodewords C (superframeDetectedPreambles tx) := rfl

/-- Membership characterization for `superframeInferredCodewords C tx`. -/
@[simp, grind =]
theorem mem_superframeInferredCodewords_iff {K n r : ℕ}
    {C : Finset (Fin n → Fin r)} {tx : Fin K → (Fin n → Fin r)} {c : Fin n → Fin r} :
    c ∈ superframeInferredCodewords C tx ↔
      c ∈ C ∧ ∀ i : Fin n, ∃ d : Fin K, tx d i = c i := by
  rw [superframeInferredCodewords_def, mem_inferredCodewords_iff]
  simp only [mem_superframeDetectedPreambles_iff]

/-- Every codeword transmitted by a device in `C` belongs to `superframeInferredCodewords C tx`. -/
theorem transmitted_mem_superframeInferredCodewords {K n r : ℕ}
    {C : Finset (Fin n → Fin r)} {tx : Fin K → (Fin n → Fin r)}
    (htx : ∀ d : Fin K, tx d ∈ C) (d : Fin K) :
    tx d ∈ superframeInferredCodewords C tx :=
  mem_superframeInferredCodewords_iff.mpr ⟨htx d, fun _ ↦ ⟨d, rfl⟩⟩

private lemma mem_ceraCode_iff {n a q : ℕ} (haq : a ≤ q) (c : Fin n → Fin q) :
    c ∈ ceraCode n a q haq ↔ ∀ i : Fin n, (c i).val < a := by
  rw [ceraCode_def, Finset.mem_image]
  constructor
  · rintro ⟨x, -, rfl⟩ i
    rw [ceraWord_def]
    exact (x i).isLt
  · intro h
    refine ⟨fun i ↦ ⟨(c i).val, h i⟩, Finset.mem_univ _, ?_⟩
    rw [ceraWord_def]

/-- For the sub-alphabet CeRA code with `n = 2`, `a = 4` allowed preambles out of `q = 8`, any `3`
transmitted codewords having distinct coordinates in both subframes induce `9` inferred codewords.
-/
theorem card_superframeInferredCodewords_ceraCode_two_four_eight
    (tx : Fin 3 → (Fin 2 → Fin 8))
    (htx : ∀ d : Fin 3, tx d ∈ ceraCode 2 4 8 (by decide))
    (hinj0 : Function.Injective (fun d : Fin 3 ↦ tx d 0))
    (hinj1 : Function.Injective (fun d : Fin 3 ↦ tx d 1)) :
    (superframeInferredCodewords (ceraCode 2 4 8 (by decide)) tx).card = 9 := by
  set Y₀ := superframeDetectedPreambles tx 0
  set Y₁ := superframeDetectedPreambles tx 1
  have hY₀_lt : ∀ a ∈ Y₀, a.val < 4 := by
    intro a ha
    obtain ⟨d, rfl⟩ := mem_superframeDetectedPreambles_iff.mp ha
    exact (mem_ceraCode_iff (by decide) (tx d)).mp (htx d) 0
  have hY₁_lt : ∀ b ∈ Y₁, b.val < 4 := by
    intro b hb
    obtain ⟨d, rfl⟩ := mem_superframeDetectedPreambles_iff.mp hb
    exact (mem_ceraCode_iff (by decide) (tx d)).mp (htx d) 1
  have hbij :
      (superframeInferredCodewords (ceraCode 2 4 8 (by decide)) tx).card =
        (Y₀ ×ˢ Y₁).card := by
    refine Finset.card_bij (fun c _ ↦ (c 0, c 1)) ?_ ?_ ?_
    · intro c hc
      rw [mem_superframeInferredCodewords_iff] at hc
      exact Finset.mem_product.mpr
        ⟨mem_superframeDetectedPreambles_iff.mpr (hc.2 0),
         mem_superframeDetectedPreambles_iff.mpr (hc.2 1)⟩
    · intro c₁ _ c₂ _ h
      have h0 : c₁ 0 = c₂ 0 := congrArg Prod.fst h
      have h1 : c₁ 1 = c₂ 1 := congrArg Prod.snd h
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · rintro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      refine ⟨![a, b], mem_superframeInferredCodewords_iff.mpr ⟨?_, ?_⟩, rfl⟩
      · refine (mem_ceraCode_iff (by decide) ![a, b]).mpr fun i ↦ ?_
        fin_cases i
        · exact hY₀_lt a ha
        · exact hY₁_lt b hb
      · intro i
        fin_cases i
        · exact mem_superframeDetectedPreambles_iff.mp ha
        · exact mem_superframeDetectedPreambles_iff.mp hb
  have hcard0 : Y₀.card = 3 := by
    dsimp only [Y₀]
    rw [superframeDetectedPreambles_def, Finset.card_image_of_injective _ hinj0,
      Finset.card_univ, Fintype.card_fin]
  have hcard1 : Y₁.card = 3 := by
    dsimp only [Y₁]
    rw [superframeDetectedPreambles_def, Finset.card_image_of_injective _ hinj1,
      Finset.card_univ, Fintype.card_fin]
  rw [hbij, Finset.card_product, hcard0, hcard1]

/-- For the `(2, 8, 2)`-OptCeRA code (`16` codewords), transmitting `(0, 0), (1, 1), (2, 2)`
yields `5` inferred codewords, transmitting `(0, 0), (2, 2), (4, 4)` yields `3` inferred
codewords, and any `3` transmitted codewords yield at most `6` inferred codewords. -/
theorem example_section_two_optCeRA_two_eight_two :
    let C := optCeRACode 2 8 2 (by decide)
    let tx₁ : Fin 3 → (Fin 2 → Fin 8) := ![![0, 0], ![1, 1], ![2, 2]]
    let tx₂ : Fin 3 → (Fin 2 → Fin 8) := ![![0, 0], ![2, 2], ![4, 4]]
    (∀ d : Fin 3, tx₁ d ∈ C) ∧
      (superframeInferredCodewords C tx₁).card = 5 ∧
      (∀ d : Fin 3, tx₂ d ∈ C) ∧
      (superframeInferredCodewords C tx₂).card = 3 ∧
      (∀ tx : Fin 3 → (Fin 2 → Fin 8), (∀ d : Fin 3, tx d ∈ C) →
        (superframeInferredCodewords C tx).card ≤ 6) := by
  intro C tx₁ tx₂
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro tx _
  have hfiber : ∀ a : Fin 8, (C.filter (fun c ↦ c 0 = a)).card ≤ 2 := by decide
  have hsub : superframeInferredCodewords C tx ⊆
      (superframeDetectedPreambles tx 0).biUnion (fun a ↦ C.filter (fun c ↦ c 0 = a)) := by
    intro c hc
    obtain ⟨hcC, hdet⟩ := mem_superframeInferredCodewords_iff.mp hc
    exact Finset.mem_biUnion.mpr
      ⟨c 0, mem_superframeDetectedPreambles_iff.mpr (hdet 0),
       Finset.mem_filter.mpr ⟨hcC, rfl⟩⟩
  calc
    (superframeInferredCodewords C tx).card
      ≤ ((superframeDetectedPreambles tx 0).biUnion
          (fun a ↦ C.filter (fun c ↦ c 0 = a))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a ∈ superframeDetectedPreambles tx 0, (C.filter (fun c ↦ c 0 = a)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ superframeDetectedPreambles tx 0, 2 :=
        Finset.sum_le_sum fun a _ ↦ hfiber a
    _ = (superframeDetectedPreambles tx 0).card * 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * 2 := Nat.mul_le_mul_right 2
        (by rw [superframeDetectedPreambles_def]
            exact Finset.card_image_le.trans (by simp))
    _ = 6 := rfl

end SuperframeExample

end Papers.arxiv_2105_12871
