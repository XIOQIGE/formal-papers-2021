module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Multipartite
public import PaperLib.Combinatorics.Hypergraph.PatternWeakSaturation
public import Mathlib.Order.Sigma

import Mathlib.Tactic.FinCases

/-!
# Multipartite Setup, Elementary Symmetric Sums, and Directed Weak Saturation

This module establishes the foundational definitions and combinatorial APIs for the directed
multipartite weak saturation problem (`arXiv:2109.03703`, Sections 1–2):

1. **Partite vertices and lexicographic order**: `PartiteVertex n = Σ i : Fin d, Fin (n i)`,
   `LexPartiteVertex n = Σₗ i : Fin d, Fin (n i)`, and the subset transport `toLexFinset` /
   `ofLexFinset`.
2. **Symmetric sums and fiber sizes**: `elemSymSum q a`, `powersetCardLeSum q a`, and
   `HasFiberSizes n S r` (`|S ∩ N_i| = r_i` for every `i : Fin d`), together with the induced
   edge-count formula and exact image-edge identification for embedded directed copies.
3. **Directed weak saturation**: `DirectedSaturatingList`, `IsDirectedWeaklySaturated`, and
   `wsatDirected`, together with deduplication, concatenation, transitivity, attainment, and
   non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2109_03703.PartiteVertex`, `LexPartiteVertex`, `toLexFinset`, `ofLexFinset`
- `Papers.arxiv_2109_03703.elemSymSum`, `powersetCardLeSum`, `HasFiberSizes`
- `Papers.arxiv_2109_03703.induced_edges_eq_image_of_isEmbed_hasFiberSizes`
- `Papers.arxiv_2109_03703.DirectedSaturatingList`, `IsDirectedWeaklySaturated`, `wsatDirected`
- `Papers.arxiv_2109_03703.isDirectedWeaklySaturated_of_directedSaturatingList`,
  `IsDirectedWeaklySaturated.trans`, `wsatDirected_le_of_isDirectedWeaklySaturated`,
  `exists_isDirectedWeaklySaturated_card_eq_wsatDirected`, `le_wsatDirected_iff`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`, Section 1):
  - Directed `K^q_r`-saturating sequence, directed weak saturation, and `w(K^q_n, K^q_r)`
    (lines 260–287): `DirectedSaturatingList`, `IsDirectedWeaklySaturated`, `wsatDirected`.
  - Formula quantities `elemSymSum` and `powersetCardLeSum` (Theorem `t:mwsat`, lines 287–296).
-/

@[expose] public section

namespace Papers.arxiv_2109_03703

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Partite Vertices, Lexicographic Transport, and Elementary Symmetric Sums -/

section VerticesAndSums

/-- Vertex type `N = N_0 ⊔ ⋯ ⊔ N_{d-1}` of a `d`-partite hypergraph with part sizes `n`. -/
abbrev PartiteVertex {d : ℕ} (n : Fin d → ℕ) : Type :=
  Σ i : Fin d, Fin (n i)

/-- Lexicographically ordered vertex type on `PartiteVertex n`: vertices are ordered first by part
index `i : Fin d`, then within part `Fin (n i)`. -/
abbrev LexPartiteVertex {d : ℕ} (n : Fin d → ℕ) : Type :=
  Σₗ i : Fin d, Fin (n i)

/-- Transport of a finite subset of `PartiteVertex n` to `LexPartiteVertex n`. -/
def toLexFinset {d : ℕ} {n : Fin d → ℕ} (S : Finset (PartiteVertex n)) :
    Finset (LexPartiteVertex n) :=
  S.map toLex.toEmbedding

/-- Inverse transport of a finite subset of `LexPartiteVertex n` to `PartiteVertex n`. -/
def ofLexFinset {d : ℕ} {n : Fin d → ℕ} (S : Finset (LexPartiteVertex n)) :
    Finset (PartiteVertex n) :=
  S.map ofLex.toEmbedding

/-- Membership in `toLexFinset S`. -/
@[simp, grind =]
lemma mem_toLexFinset {d : ℕ} {n : Fin d → ℕ} {S : Finset (PartiteVertex n)}
    {v : LexPartiteVertex n} : v ∈ toLexFinset S ↔ ofLex v ∈ S := by simp [toLexFinset]

/-- Membership in `ofLexFinset S`. -/
@[simp, grind =]
lemma mem_ofLexFinset {d : ℕ} {n : Fin d → ℕ} {S : Finset (LexPartiteVertex n)}
    {v : PartiteVertex n} : v ∈ ofLexFinset S ↔ toLex v ∈ S := by simp [ofLexFinset]

/-- `ofLexFinset` cancels `toLexFinset`. -/
@[simp, grind =]
lemma ofLexFinset_toLexFinset {d : ℕ} {n : Fin d → ℕ} (S : Finset (PartiteVertex n)) :
    ofLexFinset (toLexFinset S) = S := by ext v; simp

/-- `toLexFinset` cancels `ofLexFinset`. -/
@[simp, grind =]
lemma toLexFinset_ofLexFinset {d : ℕ} {n : Fin d → ℕ} (S : Finset (LexPartiteVertex n)) :
    toLexFinset (ofLexFinset S) = S := by ext v; simp

/-- Cardinality is preserved by `toLexFinset`. -/
@[simp, grind =]
lemma card_toLexFinset {d : ℕ} {n : Fin d → ℕ} (S : Finset (PartiteVertex n)) :
    #(toLexFinset S) = #S := card_map _

/-- `toLexFinset` preserves the empty set. -/
@[simp]
lemma toLexFinset_empty {d : ℕ} {n : Fin d → ℕ} :
    toLexFinset (∅ : Finset (PartiteVertex n)) = ∅ := by simp [toLexFinset]

/-- `toLexFinset` preserves set union. -/
@[simp]
lemma toLexFinset_union {d : ℕ} {n : Fin d → ℕ} (S T : Finset (PartiteVertex n)) :
    toLexFinset (S ∪ T) = toLexFinset S ∪ toLexFinset T := by ext v; simp

/-- `toLexFinset` preserves set difference. -/
@[simp]
lemma toLexFinset_sdiff {d : ℕ} {n : Fin d → ℕ} (S T : Finset (PartiteVertex n)) :
    toLexFinset (S \ T) = toLexFinset S \ toLexFinset T := by
  ext v; simp

/-- `toLexFinset` preserves subset inclusion. -/
@[simp]
lemma toLexFinset_subset_toLexFinset {d : ℕ} {n : Fin d → ℕ} {S T : Finset (PartiteVertex n)} :
    toLexFinset S ⊆ toLexFinset T ↔ S ⊆ T :=
  map_subset_map

/-- `toLexFinset` preserves disjointness. -/
@[simp]
lemma disjoint_toLexFinset {d : ℕ} {n : Fin d → ℕ} {S T : Finset (PartiteVertex n)} :
    Disjoint (toLexFinset S) (toLexFinset T) ↔ Disjoint S T :=
  disjoint_map _

/-- `toLexFinset` is injective. -/
lemma toLexFinset_injective {d : ℕ} {n : Fin d → ℕ} :
    Function.Injective (toLexFinset (n := n)) :=
  map_injective _

/-- Elementary symmetric sum `∑ I ∈ powersetCard q, ∏ i ∈ I, a i`. -/
def elemSymSum (q : ℕ) {d : ℕ} (a : Fin d → ℕ) : ℕ :=
  ∑ I ∈ (univ : Finset (Fin d)).powersetCard q, ∏ i ∈ I, a i

/-- Definitional unfolding of `elemSymSum`. -/
lemma elemSymSum_def (q : ℕ) {d : ℕ} (a : Fin d → ℕ) :
    elemSymSum q a = ∑ I ∈ (univ : Finset (Fin d)).powersetCard q, ∏ i ∈ I, a i := rfl

/-- Sum of products over all subsets of size at most `q`:
`∑ I ⊆ Fin d, |I| ≤ q, ∏ i ∈ I, a i` (with the empty product equal to `1`). -/
def powersetCardLeSum (q : ℕ) {d : ℕ} (a : Fin d → ℕ) : ℕ :=
  ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I ↦ #I ≤ q), ∏ i ∈ I, a i

/-- Definitional unfolding of `powersetCardLeSum`. -/
lemma powersetCardLeSum_def (q : ℕ) {d : ℕ} (a : Fin d → ℕ) :
    powersetCardLeSum q a =
      ∑ I ∈ (univ : Finset (Fin d)).powerset.filter (fun I ↦ #I ≤ q), ∏ i ∈ I, a i := rfl

/-- The number of edges of `partiteComplete q n` equals `elemSymSum q n`. -/
theorem card_edges_partiteComplete_eq_elemSymSum {d : ℕ} (q : ℕ) (n : Fin d → ℕ) :
    #(partiteComplete q n).edges = elemSymSum q n :=
  card_edges_partiteComplete q n

end VerticesAndSums

/-! ### 2. Fiber Sizes and Induced Subhypergraph Identification -/

section FiberSizes

/-- A vertex subset `S : Finset (PartiteVertex n)` has **fiber sizes** `r : Fin d → ℕ` if
`#(S.filter (·.1 = i)) = r i` for every part `i : Fin d`. -/
def HasFiberSizes {d : ℕ} (n : Fin d → ℕ) (S : Finset (PartiteVertex n)) (r : Fin d → ℕ) :
    Prop :=
  ∀ i : Fin d, #(S.filter fun v ↦ v.1 = i) = r i

/-- Definitional unfolding of `HasFiberSizes`. -/
lemma hasFiberSizes_def {d : ℕ} (n : Fin d → ℕ) (S : Finset (PartiteVertex n)) (r : Fin d → ℕ) :
    HasFiberSizes n S r = ∀ i : Fin d, #(S.filter fun v ↦ v.1 = i) = r i := rfl

/-- Characterization of `HasFiberSizes`. -/
@[simp, grind =]
lemma hasFiberSizes_iff {d : ℕ} {n : Fin d → ℕ} {S : Finset (PartiteVertex n)} {r : Fin d → ℕ} :
    HasFiberSizes n S r ↔ ∀ i : Fin d, #(S.filter fun v ↦ v.1 = i) = r i := Iff.rfl

/-- Total cardinality of a subset having fiber sizes `r`. -/
theorem card_of_hasFiberSizes {d : ℕ} {n : Fin d → ℕ} {S : Finset (PartiteVertex n)}
    {r : Fin d → ℕ} (hS : HasFiberSizes n S r) :
    #S = ∑ i : Fin d, r i := by
  rw [card_eq_sum_card_fiberwise (f := Sigma.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
  exact sum_congr rfl fun i _ ↦ hS i

/-- Whenever `r i ≤ n i` for all `i`, there exists a subset `R ⊆ PartiteVertex n` with fiber sizes
`r`. -/
theorem exists_hasFiberSizes {d : ℕ} {n r : Fin d → ℕ} (hrn : ∀ i, r i ≤ n i) :
    ∃ R : Finset (PartiteVertex n), HasFiberSizes n R r := by
  refine ⟨univ.filter fun v ↦ v.2.1 < r v.1, fun i ↦ ?_⟩
  rw [← Fintype.card_fin (r i)]
  refine (card_bij (fun (j : Fin (r i)) _ ↦ (⟨i, ⟨j.1, lt_of_lt_of_le j.2 (hrn i)⟩⟩ :
      PartiteVertex n))
    (fun j _ ↦ by simp)
    (fun j₁ _ j₂ _ hEq ↦ Fin.ext (by
      have := congrArg (fun v : PartiteVertex n ↦ v.2.1) hEq
      simpa using this))
    (fun v hv ↦ by
      rcases v with ⟨k, j⟩
      rcases mem_filter.mp hv with ⟨hmem, hki⟩
      dsimp only at hki
      subst hki
      have hlt : j.1 < r k := (mem_filter.mp hmem).2
      exact ⟨⟨j.1, hlt⟩, mem_univ _, rfl⟩)).symm

/-- Edge count of the induced subhypergraph `(partiteComplete q n).induce R` when `R` has fiber
sizes `r`. -/
theorem card_edges_induce_partiteComplete_of_hasFiberSizes {d q : ℕ} {n r : Fin d → ℕ}
    {R : Finset (PartiteVertex n)} (hR : HasFiberSizes n R r) :
    #((partiteComplete q n).induce R).edges = elemSymSum q r := by
  rw [partiteComplete_def, card_edges_induce_partiteCompleteOn]
  exact sum_congr rfl fun I _ ↦ prod_congr rfl fun i _ ↦ hR i

/-- Whenever `f` embeds `partiteComplete q r` into a subhypergraph `G'` of `partiteComplete q n` and
its image `R = univ.image f` has fiber sizes `r`, the hyperedges of the embedded copy equal the
full edge set of `(partiteComplete q n).induce R`. -/
theorem induced_edges_eq_image_of_isEmbed_hasFiberSizes {d q : ℕ} {n r : Fin d → ℕ}
    {G' : UniformHypergraph q (PartiteVertex n)} (hG' : G'.edges ⊆ (partiteComplete q n).edges)
    {f : PartiteVertex r → PartiteVertex n} (hf : (partiteComplete q r).IsEmbed G' f)
    (hR : HasFiberSizes n (univ.image f) r) :
    (partiteComplete q r).edges.image (·.image f) =
      ((partiteComplete q n).induce (univ.image f)).edges := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine eq_of_subset_of_card_le ?_ ?_
  · intro e he
    rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
    refine mem_induce_edges_iff.mpr ⟨hG' (hfhom.image_mem he₀), ?_⟩
    intro x hx
    rcases mem_image.mp hx with ⟨u, _, rfl⟩
    exact mem_image_of_mem f (mem_univ u)
  · rw [card_edges_induce_partiteComplete_of_hasFiberSizes hR, elemSymSum_def,
      ← card_edges_partiteComplete q r]
    refine le_of_eq (card_image_of_injOn fun e₁ _ e₂ _ hEq ↦ ?_).symm
    ext u
    exact ⟨fun hu ↦ by
      rcases mem_image.mp (hEq ▸ mem_image_of_mem f hu) with ⟨v, hv, hfv⟩
      exact hfinj hfv ▸ hv,
      fun hu ↦ by
        rcases mem_image.mp (hEq.symm ▸ mem_image_of_mem f hu) with ⟨v, hv, hfv⟩
        exact hfinj hfv ▸ hv⟩

end FiberSizes

/-! ### 3. Directed Weak Saturation -/

section DirectedWeakSaturation

/-- Insert a `q`-edge `e` into a `q`-uniform hypergraph `G`. -/
def directedAddEdge {q : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph q V) (e : Finset V) (he : #e = q) : UniformHypergraph q V where
  edges := insert e G.edges
  edge_card e' he' := (mem_insert.mp he').elim (· ▸ he) (G.edge_card e')

/-- The edge set of `directedAddEdge G e he` is `insert e G.edges`. -/
@[simp]
lemma directedAddEdge_edges_eq {q : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph q V) (e : Finset V) (he : #e = q) :
    (directedAddEdge G e he).edges = insert e G.edges := rfl

private lemma directedAddEdge_eq_self_of_mem {q : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph q V} {e : Finset V} (he : #e = q) (hmem : e ∈ G.edges) :
    directedAddEdge G e he = G :=
  UniformHypergraph.ext (insert_eq_of_mem hmem)

private lemma directedAddEdge_mono {q : ℕ} {V : Type*} [DecidableEq V]
    {G₁ G₂ : UniformHypergraph q V} (h : G₁.edges ⊆ G₂.edges) {e : Finset V} (he : #e = q) :
    (directedAddEdge G₁ e he).edges ⊆ (directedAddEdge G₂ e he).edges :=
  insert_subset_insert e h

/-- Recursive validity of a **directed `K^q_r`-saturating sequence** starting from `G`: each step
inserts a `q`-edge `e` creating an embedded copy of `K^q_r` in `G ∪ {e}` whose vertex set `R` has
fiber sizes `r` (`|R ∩ N_i| = r_i`) and contains `e`. -/
def DirectedSaturatingList (q : ℕ) {d : ℕ} (n r : Fin d → ℕ) :
    UniformHypergraph q (PartiteVertex n) → List (Finset (PartiteVertex n)) → Prop
  | _, [] => True
  | G, e :: seq =>
      ∃ he : #e = q,
        (∃ f : PartiteVertex r → PartiteVertex n,
          (partiteComplete q r).IsEmbed (directedAddEdge G e he) f ∧
          (∃ e₀ ∈ (partiteComplete q r).edges, e₀.image f = e) ∧
          HasFiberSizes n (univ.image f) r) ∧
        DirectedSaturatingList q n r (directedAddEdge G e he) seq

/-- The empty edge list is always a directed saturating list. -/
@[simp]
lemma directedSaturatingList_nil (q : ℕ) {d : ℕ} (n r : Fin d → ℕ)
    (G : UniformHypergraph q (PartiteVertex n)) :
    DirectedSaturatingList q n r G [] := trivial

/-- Recursive unfolding of `DirectedSaturatingList` on `e :: seq`. -/
lemma directedSaturatingList_cons_iff {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} {e : Finset (PartiteVertex n)}
    {seq : List (Finset (PartiteVertex n))} :
    DirectedSaturatingList q n r G (e :: seq) ↔
      ∃ he : #e = q,
        (∃ f : PartiteVertex r → PartiteVertex n,
          (partiteComplete q r).IsEmbed (directedAddEdge G e he) f ∧
          (∃ e₀ ∈ (partiteComplete q r).edges, e₀.image f = e) ∧
          HasFiberSizes n (univ.image f) r) ∧
        DirectedSaturatingList q n r (directedAddEdge G e he) seq := Iff.rfl

/-- Every edge appearing in a `DirectedSaturatingList` has cardinality `q`. -/
lemma DirectedSaturatingList.edge_card {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} {seq : List (Finset (PartiteVertex n))}
    (h : DirectedSaturatingList q n r G seq) {e : Finset (PartiteVertex n)} (he : e ∈ seq) :
    #e = q := by
  induction seq generalizing G with
  | nil => simp at he
  | cons x xs ih =>
    rcases directedSaturatingList_cons_iff.mp h with ⟨hx, _, htail⟩
    exact (List.mem_cons.mp he).elim (· ▸ hx) (ih htail)

/-- Monotonicity of `DirectedSaturatingList` under increasing initial edge sets. -/
theorem DirectedSaturatingList.mono_edges {q d : ℕ} {n r : Fin d → ℕ}
    {G₁ G₂ : UniformHypergraph q (PartiteVertex n)} (hG : G₁.edges ⊆ G₂.edges)
    {seq : List (Finset (PartiteVertex n))} (h : DirectedSaturatingList q n r G₁ seq) :
    DirectedSaturatingList q n r G₂ seq := by
  induction seq generalizing G₁ G₂ with
  | nil => exact directedSaturatingList_nil q n r G₂
  | cons e seq ih =>
    rcases directedSaturatingList_cons_iff.mp h with ⟨he, ⟨f, hf, he₀, hfib⟩, htail⟩
    rw [directedSaturatingList_cons_iff]
    refine ⟨he, ⟨f, ?_, he₀, hfib⟩, ih (directedAddEdge_mono hG he) htail⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    exact isEmbed_iff.mpr ⟨hinj, hhom.mono_right (directedAddEdge_mono hG he)⟩

/-- Concatenating directed saturating lists when `seq₂` starts from any hypergraph containing
`G.edges ∪ seq₁.toFinset`. -/
theorem DirectedSaturatingList.append {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} {seq₁ seq₂ : List (Finset (PartiteVertex n))}
    (h₁ : DirectedSaturatingList q n r G seq₁)
    (h₂ : ∀ G' : UniformHypergraph q (PartiteVertex n),
      G.edges ∪ seq₁.toFinset ⊆ G'.edges → DirectedSaturatingList q n r G' seq₂) :
    DirectedSaturatingList q n r G (seq₁ ++ seq₂) := by
  induction seq₁ generalizing G with
  | nil => exact h₂ G (by simp)
  | cons e seq₁ ih =>
    rcases directedSaturatingList_cons_iff.mp h₁ with ⟨he, hstep, htail⟩
    rw [List.cons_append, directedSaturatingList_cons_iff]
    refine ⟨he, hstep, ih htail fun G' hsub ↦ h₂ G' ?_⟩
    simpa [List.toFinset_cons, insert_union, union_insert] using hsub

/-- If every edge in `L` can be added directly on top of `G`, then `L` is a
`DirectedSaturatingList` starting from `G`. -/
theorem directedSaturatingList_of_forall_canAdd {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} {L : List (Finset (PartiteVertex n))}
    (hL : ∀ e ∈ L, ∃ he : #e = q, ∃ f : PartiteVertex r → PartiteVertex n,
      (partiteComplete q r).IsEmbed (directedAddEdge G e he) f ∧
      (∃ e₀ ∈ (partiteComplete q r).edges, e₀.image f = e) ∧
      HasFiberSizes n (univ.image f) r) :
    DirectedSaturatingList q n r G L := by
  have hgen : ∀ (G' : UniformHypergraph q (PartiteVertex n)), G.edges ⊆ G'.edges →
      DirectedSaturatingList q n r G' L := by
    intro G' hsub
    induction L generalizing G' with
    | nil => exact directedSaturatingList_nil q n r G'
    | cons e L ih =>
      rcases hL e (by simp) with ⟨he, f, hf, he₀, hfib⟩
      rw [directedSaturatingList_cons_iff]
      refine ⟨he, ⟨f, ?_, he₀, hfib⟩, ih (fun x hx ↦ hL x (by simp [hx])) _ ?_⟩
      · rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
        exact isEmbed_iff.mpr ⟨hinj, hhom.mono_right (directedAddEdge_mono hsub he)⟩
      · exact hsub.trans (subset_insert e G'.edges)
  exact hgen G Subset.rfl

private def dedupDirList {q d : ℕ} {n : Fin d → ℕ} :
    UniformHypergraph q (PartiteVertex n) → List (Finset (PartiteVertex n)) →
      List (Finset (PartiteVertex n))
  | _, [] => []
  | G, e :: L =>
      if he : #e = q then
        if e ∈ G.edges then dedupDirList G L
        else e :: dedupDirList (directedAddEdge G e he) L
      else []

private lemma notMem_of_mem_dedupDirList {q d : ℕ} {n : Fin d → ℕ}
    (G : UniformHypergraph q (PartiteVertex n)) (L : List (Finset (PartiteVertex n)))
    {x : Finset (PartiteVertex n)} (hx : x ∈ dedupDirList G L) : x ∉ G.edges := by
  induction L generalizing G with
  | nil => simp [dedupDirList] at hx
  | cons e L ih =>
    dsimp [dedupDirList] at hx
    split_ifs at hx with he hmem
    · exact ih G hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hmem
      · exact fun hG ↦ ih (directedAddEdge G e he) hx' (mem_insert_of_mem hG)
    · simp at hx

private lemma nodup_dedupDirList {q d : ℕ} {n : Fin d → ℕ}
    (G : UniformHypergraph q (PartiteVertex n)) (L : List (Finset (PartiteVertex n))) :
    (dedupDirList G L).Nodup := by
  induction L generalizing G with
  | nil => simp [dedupDirList]
  | cons e L ih =>
    dsimp [dedupDirList]
    split_ifs with he hmem
    · exact ih G
    · exact List.nodup_cons.mpr ⟨fun ht ↦
        notMem_of_mem_dedupDirList (directedAddEdge G e he) L ht (mem_insert_self e G.edges),
        ih (directedAddEdge G e he)⟩
    · exact List.nodup_nil

private lemma toFinset_dedupDirList {q d : ℕ} {n : Fin d → ℕ}
    (G : UniformHypergraph q (PartiteVertex n)) (L : List (Finset (PartiteVertex n)))
    (hL : ∀ e ∈ L, #e = q) :
    (dedupDirList G L).toFinset = L.toFinset \ G.edges := by
  induction L generalizing G with
  | nil => simp [dedupDirList]
  | cons e L ih =>
    have he : #e = q := hL e (by simp)
    have hL' : ∀ x ∈ L, #x = q := fun x hx ↦ hL x (by simp [hx])
    dsimp [dedupDirList]
    split_ifs with hmem
    · rw [ih G hL', List.toFinset_cons]
      ext x; simp only [mem_sdiff, mem_insert]
      exact ⟨fun ⟨hxL, hxG⟩ ↦ ⟨Or.inr hxL, hxG⟩,
        fun ⟨hx, hxG⟩ ↦ ⟨hx.elim (fun h ↦ absurd (h ▸ hmem) hxG) id, hxG⟩⟩
    · rw [List.toFinset_cons, ih (directedAddEdge G e he) hL', List.toFinset_cons,
        directedAddEdge_edges_eq]
      ext x; simp only [mem_insert, mem_sdiff]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hxL, hx_ins⟩)
        · exact ⟨Or.inl rfl, hmem⟩
        · exact ⟨Or.inr hxL, fun hxG ↦ hx_ins (Or.inr hxG)⟩
      · rintro ⟨rfl | hxL, hxG⟩
        · exact Or.inl rfl
        · by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hxL, fun h ↦ h.elim hxe hxG⟩

private lemma directedSaturatingList_dedupDirList {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} {L : List (Finset (PartiteVertex n))}
    (hL : DirectedSaturatingList q n r G L) :
    DirectedSaturatingList q n r G (dedupDirList G L) := by
  induction L generalizing G with
  | nil => exact directedSaturatingList_nil q n r G
  | cons e L ih =>
    rcases directedSaturatingList_cons_iff.mp hL with ⟨he, hstep, htail⟩
    dsimp [dedupDirList]
    split_ifs with hmem
    · exact ih (directedAddEdge_eq_self_of_mem he hmem ▸ htail)
    · exact directedSaturatingList_cons_iff.mpr ⟨he, hstep, ih htail⟩

/-- Inductive directed `K^q_r`-saturation reachability closure `DirectedReachable q n r G F`:
`G` reaches `F` via single `q`-edge insertions, each creating an embedded copy of `K^q_r`
covering the inserted edge with fiber sizes `r`. -/
inductive DirectedReachable (q : ℕ) {d : ℕ} (n r : Fin d → ℕ) :
    UniformHypergraph q (PartiteVertex n) → UniformHypergraph q (PartiteVertex n) → Prop
  | refl (G : UniformHypergraph q (PartiteVertex n)) : DirectedReachable q n r G G
  | step {G F : UniformHypergraph q (PartiteVertex n)} (e : Finset (PartiteVertex n))
      (he : #e = q)
      (hcopy : ∃ f : PartiteVertex r → PartiteVertex n,
        (partiteComplete q r).IsEmbed (directedAddEdge G e he) f ∧
        (∃ e₀ ∈ (partiteComplete q r).edges, e₀.image f = e) ∧
        HasFiberSizes n (univ.image f) r)
      (htail : DirectedReachable q n r (directedAddEdge G e he) F) :
      DirectedReachable q n r G F

/-- Transitivity of `DirectedReachable`. -/
theorem DirectedReachable.trans {q d : ℕ} {n r : Fin d → ℕ}
    {G M F : UniformHypergraph q (PartiteVertex n)}
    (h₁ : DirectedReachable q n r G M) (h₂ : DirectedReachable q n r M F) :
    DirectedReachable q n r G F := by
  induction h₁ with
  | refl _ => exact h₂
  | step e he hcopy _ ih => exact DirectedReachable.step e he hcopy (ih h₂)

/-- A subhypergraph `G` is **(directed) weakly `K^q_r`-saturated in `F`** if `G.edges ⊆ F.edges`
and `F.edges \ G.edges` admits a duplicate-free directed `K^q_r`-saturating list from `G`. -/
def IsDirectedSaturatedBetween (q : ℕ) {d : ℕ} (n r : Fin d → ℕ)
    (F G : UniformHypergraph q (PartiteVertex n)) : Prop :=
  G.edges ⊆ F.edges ∧
    ∃ seq : List (Finset (PartiteVertex n)),
      seq.Nodup ∧ seq.toFinset = F.edges \ G.edges ∧ DirectedSaturatingList q n r G seq

/-- A subhypergraph `G` of `K^q_n` is **(directed) weakly `K^q_r`-saturated** in `K^q_n` if
`G.edges ⊆ (partiteComplete q n).edges` and `(partiteComplete q n).edges \ G.edges` can be
ordered as a duplicate-free directed `K^q_r`-saturating list starting from `G`. -/
def IsDirectedWeaklySaturated (q : ℕ) {d : ℕ} (n r : Fin d → ℕ)
    (G : UniformHypergraph q (PartiteVertex n)) : Prop :=
  IsDirectedSaturatedBetween q n r (partiteComplete q n) G

/-- Definitional unfolding of `IsDirectedWeaklySaturated`. -/
lemma isDirectedWeaklySaturated_def (q : ℕ) {d : ℕ} (n r : Fin d → ℕ)
    (G : UniformHypergraph q (PartiteVertex n)) :
    IsDirectedWeaklySaturated q n r G =
      (G.edges ⊆ (partiteComplete q n).edges ∧
        ∃ seq : List (Finset (PartiteVertex n)),
          seq.Nodup ∧ seq.toFinset = (partiteComplete q n).edges \ G.edges ∧
          DirectedSaturatingList q n r G seq) := rfl

/-- Any hypergraph is directed weakly saturated in itself. -/
theorem isDirectedSaturatedBetween_self (q : ℕ) {d : ℕ} (n r : Fin d → ℕ)
    (F : UniformHypergraph q (PartiteVertex n)) :
    IsDirectedSaturatedBetween q n r F F :=
  ⟨Subset.rfl, [], List.nodup_nil, by simp, directedSaturatingList_nil q n r F⟩

/-- Deduplication lemma between arbitrary subhypergraphs `G ⊆ F`: a directed saturating list `L`
whose edges lie in `F` and cover `F \ G` witnesses `IsDirectedSaturatedBetween q n r F G`. -/
theorem isDirectedSaturatedBetween_of_directedSaturatingList {q d : ℕ} {n r : Fin d → ℕ}
    {F G : UniformHypergraph q (PartiteVertex n)} (hGF : G.edges ⊆ F.edges)
    {L : List (Finset (PartiteVertex n))} (hLF : ∀ e ∈ L, e ∈ F.edges)
    (hcov : F.edges \ G.edges ⊆ L.toFinset) (hL : DirectedSaturatingList q n r G L) :
    IsDirectedSaturatedBetween q n r F G := by
  refine ⟨hGF, dedupDirList G L, nodup_dedupDirList G L, ?_,
    directedSaturatingList_dedupDirList hL⟩
  rw [toFinset_dedupDirList G L fun e he ↦ hL.edge_card he]
  refine Subset.antisymm ?_ ?_
  · intro e he
    rcases mem_sdiff.mp he with ⟨heL, heG⟩
    exact mem_sdiff.mpr ⟨hLF e (List.mem_toFinset.mp heL), heG⟩
  · intro e he
    rcases mem_sdiff.mp he with ⟨heF, heG⟩
    exact mem_sdiff.mpr ⟨hcov (mem_sdiff.mpr ⟨heF, heG⟩), heG⟩

/-- Deduplication lemma: a directed saturating list `L` whose edges lie in `K^q_n` and cover
`K^q_n \ G` witnesses `IsDirectedWeaklySaturated q n r G`. -/
theorem isDirectedWeaklySaturated_of_directedSaturatingList {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} (hGF : G.edges ⊆ (partiteComplete q n).edges)
    {L : List (Finset (PartiteVertex n))}
    (hLF : ∀ e ∈ L, e ∈ (partiteComplete q n).edges)
    (hcov : (partiteComplete q n).edges \ G.edges ⊆ L.toFinset)
    (hL : DirectedSaturatingList q n r G L) :
    IsDirectedWeaklySaturated q n r G :=
  isDirectedSaturatedBetween_of_directedSaturatingList hGF hLF hcov hL

private lemma toFinset_tail_eq_sdiff_insert {q d : ℕ} {n : Fin d → ℕ}
    {G F : UniformHypergraph q (PartiteVertex n)} {e : Finset (PartiteVertex n)} (he : #e = q)
    {tail : List (Finset (PartiteVertex n))} (hnot : e ∉ tail)
    (htoFin : (e :: tail).toFinset = F.edges \ G.edges) :
    tail.toFinset = F.edges \ (directedAddEdge G e he).edges := by
  ext x; rw [directedAddEdge_edges_eq, mem_sdiff]
  constructor
  · intro hx
    have hmem : x ∈ (e :: tail).toFinset := by
      rw [List.toFinset_cons]; exact mem_insert_of_mem hx
    rw [htoFin, mem_sdiff] at hmem
    exact ⟨hmem.1, fun hins ↦
      (mem_insert.mp hins).elim (fun h ↦ hnot (h ▸ List.mem_toFinset.mp hx)) hmem.2⟩
  · rintro ⟨hxF, hxins⟩
    have hx_in : x ∈ (e :: tail).toFinset := by
      rw [htoFin]; exact mem_sdiff.mpr ⟨hxF, fun hxG ↦ hxins (mem_insert_of_mem hxG)⟩
    rw [List.toFinset_cons, mem_insert] at hx_in
    exact hx_in.resolve_left fun hxe ↦ hxins (hxe ▸ mem_insert_self e G.edges)

/-- Equivalence between `DirectedReachable q n r G F` and
`IsDirectedSaturatedBetween q n r F G`. -/
theorem directedReachable_iff_isDirectedSaturatedBetween {q d : ℕ} {n r : Fin d → ℕ}
    {F G : UniformHypergraph q (PartiteVertex n)} :
    DirectedReachable q n r G F ↔ IsDirectedSaturatedBetween q n r F G := by
  constructor
  · intro h
    induction h with
    | refl G => exact isDirectedSaturatedBetween_self q n r G
    | @step G' F' e he hcopy _ ih =>
      rcases ih with ⟨hsub, L, _, hLto, hLws⟩
      refine isDirectedSaturatedBetween_of_directedSaturatingList
        ((subset_insert e G'.edges).trans hsub) ?_ ?_
        (directedSaturatingList_cons_iff.mpr ⟨he, hcopy, hLws⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact hsub (mem_insert_self x G'.edges)
        · exact (mem_sdiff.mp (hLto ▸ List.mem_toFinset.mpr hxL)).1
      · intro x hx
        rcases mem_sdiff.mp hx with ⟨hxF, hxG'⟩
        rw [List.toFinset_cons, mem_insert]
        by_cases hxe : x = e
        · exact Or.inl hxe
        · right; rw [hLto]
          exact mem_sdiff.mpr ⟨hxF, fun hmem ↦ (mem_insert.mp hmem).elim hxe hxG'⟩
  · rintro ⟨hGF, seq, hnodup, htoFin, hseq⟩
    induction seq generalizing G with
    | nil =>
      have hFG : F.edges ⊆ G.edges := sdiff_eq_empty_iff_subset.mp (by simpa using htoFin.symm)
      exact UniformHypergraph.ext (Subset.antisymm hGF hFG) ▸ DirectedReachable.refl G
    | cons e tail ih =>
      rcases directedSaturatingList_cons_iff.mp hseq with ⟨he, hcopy, htail⟩
      have hnodup' := List.nodup_cons.mp hnodup
      have he_in : e ∈ F.edges \ G.edges := by
        rw [← htoFin, List.toFinset_cons]; exact mem_insert_self e _
      have hsub' : (directedAddEdge G e he).edges ⊆ F.edges :=
        insert_subset (mem_sdiff.mp he_in).1 hGF
      exact DirectedReachable.step e he hcopy
        (ih hsub' hnodup'.2 (toFinset_tail_eq_sdiff_insert he hnodup'.1 htoFin) htail)

/-- Transitivity of `IsDirectedSaturatedBetween`. -/
theorem IsDirectedSaturatedBetween.trans {q d : ℕ} {n r : Fin d → ℕ}
    {F M G : UniformHypergraph q (PartiteVertex n)}
    (hFM : IsDirectedSaturatedBetween q n r F M)
    (hMG : IsDirectedSaturatedBetween q n r M G) :
    IsDirectedSaturatedBetween q n r F G :=
  directedReachable_iff_isDirectedSaturatedBetween.mp
    ((directedReachable_iff_isDirectedSaturatedBetween.mpr hMG).trans
      (directedReachable_iff_isDirectedSaturatedBetween.mpr hFM))

/-- If every missing edge `e ∈ F.edges \ G.edges` is covered by an induced complete `d`-partite
subhypergraph `(partiteComplete q n).induce R` with fiber sizes `r` inside `insert e G.edges`,
then `G` is directed weakly `K^q_r`-saturated in `F`. -/
theorem isDirectedSaturatedBetween_of_forall_canAdd_induced {q d : ℕ} {n r : Fin d → ℕ}
    {F G : UniformHypergraph q (PartiteVertex n)} (hGF : G.edges ⊆ F.edges)
    (hcan : ∀ e ∈ F.edges \ G.edges, ∃ R : Finset (PartiteVertex n),
      HasFiberSizes n R r ∧ e ∈ ((partiteComplete q n).induce R).edges ∧
      ((partiteComplete q n).induce R).edges ⊆ insert e G.edges) :
    IsDirectedSaturatedBetween q n r F G := by
  classical
  refine isDirectedSaturatedBetween_of_directedSaturatingList hGF
    (fun e he ↦ (mem_sdiff.mp (Finset.mem_toList.mp he)).1)
    (fun e he ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr he))
    (directedSaturatingList_of_forall_canAdd ?_)
  intro e heL
  have he_sdiff : e ∈ F.edges \ G.edges := Finset.mem_toList.mp heL
  rcases hcan e he_sdiff with ⟨R, hRfib, heR, hRsub⟩
  have he_card : #e = q := F.edge_card e (mem_sdiff.mp he_sdiff).1
  let fibEquiv : ∀ i : Fin d, Fin (r i) ≃ {v : PartiteVertex n // v ∈ R.filter fun w ↦ w.1 = i} :=
    fun i ↦ ((R.filter fun w ↦ w.1 = i).equivFinOfCardEq (hRfib i)).symm
  let f : PartiteVertex r → PartiteVertex n := fun x ↦ (fibEquiv x.1 x.2).1
  have hf_mem : ∀ x : PartiteVertex r, f x ∈ R ∧ (f x).1 = x.1 := fun x ↦ by
    have hx := mem_filter.mp (fibEquiv x.1 x.2).2
    exact ⟨hx.1, hx.2⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hfst : x.1 = y.1 := (hf_mem x).2.symm.trans ((congrArg Sigma.fst hxy).trans (hf_mem y).2)
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    dsimp only at hfst
    subst hfst
    have hsub : fibEquiv i a = fibEquiv i b := Subtype.ext hxy
    exact congrArg (Sigma.mk i) ((fibEquiv i).injective hsub)
  have himg_eq : univ.image f = R := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    refine ⟨?_, fun hvR ↦ ?_⟩
    · rintro ⟨x, rfl⟩; exact (hf_mem x).1
    · let v' : {w : PartiteVertex n // w ∈ R.filter fun w ↦ w.1 = v.1} :=
        ⟨v, mem_filter.mpr ⟨hvR, rfl⟩⟩
      refine ⟨⟨v.1, (fibEquiv v.1).symm v'⟩, ?_⟩
      change ((fibEquiv v.1) ((fibEquiv v.1).symm v')).1 = v
      rw [(fibEquiv v.1).apply_symm_apply v']
  let e₀ : Finset (PartiteVertex r) :=
    (univ : Finset (PartiteVertex r)).filter fun x ↦ f x ∈ e
  have he₀_img : e₀.image f = e := by
    ext v
    simp only [e₀, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨x, hfx, rfl⟩; exact hfx
    · have hvR : v ∈ univ.image f := himg_eq ▸ (mem_induce_edges_iff.mp heR).2 hv
      rcases mem_image.mp hvR with ⟨x, _, rfl⟩
      exact ⟨x, hv, rfl⟩
  have he₀_mem : e₀ ∈ (partiteComplete q r).edges := by
    rw [mem_edges_partiteComplete_iff_injOn]
    refine ⟨?_, ?_⟩
    · rw [← card_image_of_injective e₀ hfinj, he₀_img, he_card]
    · intro x hx y hy hxy
      have hfx : f x ∈ e := (mem_filter.mp hx).2
      have hfy : f y ∈ e := (mem_filter.mp hy).2
      have hinj_e := (mem_edges_partiteComplete_iff_injOn.mp
        (mem_induce_edges_iff.mp heR).1).2
      have hfeq : f x = f y := hinj_e hfx hfy (by rw [(hf_mem x).2, (hf_mem y).2, hxy])
      exact hfinj hfeq
  have hf_hom : (partiteComplete q r).IsHom (directedAddEdge G e he_card) f := by
    rw [isHom_iff]
    intro e' he'
    apply hRsub
    refine mem_induce_edges_iff.mpr ⟨mem_edges_partiteComplete_iff_injOn.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [card_image_of_injective e' hfinj, (partiteComplete q r).edge_card e' he']
    · intro u hu v hv huv
      rcases mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases mem_image.mp hv with ⟨y, hy, rfl⟩
      have hinj_e' := (mem_edges_partiteComplete_iff_injOn.mp he').2
      have hxy : x = y := hinj_e' hx hy (by rw [← (hf_mem x).2, ← (hf_mem y).2, huv])
      rw [hxy]
    · intro v hv
      rcases mem_image.mp hv with ⟨x, _, rfl⟩
      exact (hf_mem x).1
  exact ⟨he_card, f, isEmbed_iff.mpr ⟨hfinj, hf_hom⟩, ⟨e₀, he₀_mem, he₀_img⟩, himg_eq ▸ hRfib⟩

/-- The full hypergraph `partiteComplete q n` is trivially directed weakly saturated. -/
theorem isDirectedWeaklySaturated_self (q : ℕ) {d : ℕ} (n r : Fin d → ℕ) :
    IsDirectedWeaklySaturated q n r (partiteComplete q n) :=
  isDirectedSaturatedBetween_self q n r (partiteComplete q n)

/-- Every undirected weak saturation with `K^q_n` forgets part orientation, whereas a directed
`K^q_r`-saturating sequence satisfies the stronger part-size alignment constraint. In particular,
if `G` weakly saturates to `K^q_n` in the directed sense, it also weakly saturates in the undirected
sense. -/
theorem IsDirectedWeaklySaturated.isWeaklySaturatedIn {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} (hG : IsDirectedWeaklySaturated q n r G) :
    (partiteComplete q n).IsWeaklySaturatedIn G (partiteComplete q r) := by
  rcases hG with ⟨hGF, seq, hnodup, htoFin, hseq⟩
  refine ⟨hGF, seq, hnodup, htoFin, ?_⟩
  clear hGF hnodup htoFin
  induction seq generalizing G with
  | nil => exact weakSaturatingList_nil _ _
  | cons e tail ih =>
    rcases directedSaturatingList_cons_iff.mp hseq with ⟨he, ⟨f, hf, he₀, _⟩, htail⟩
    exact weakSaturatingList_cons_iff.mpr ⟨he, ⟨f, hf, he₀⟩, ih htail⟩

/-- The **directed weak saturation number** `w(K^q_n, K^q_r)` (`arXiv:2109.03703`, Section 1):
the minimum number of edges `#G.edges` of a directed weakly `K^q_r`-saturated subhypergraph `G`
of `K^q_n`. -/
noncomputable def wsatDirected (q : ℕ) {d : ℕ} (n r : Fin d → ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : UniformHypergraph q (PartiteVertex n),
    IsDirectedWeaklySaturated q n r G ∧ #G.edges = m}

/-- Definitional unfolding of `wsatDirected`. -/
lemma wsatDirected_def (q : ℕ) {d : ℕ} (n r : Fin d → ℕ) :
    wsatDirected q n r = sInf {m : ℕ | ∃ G : UniformHypergraph q (PartiteVertex n),
      IsDirectedWeaklySaturated q n r G ∧ #G.edges = m} := rfl

/-- Any directed weakly `K^q_r`-saturated subhypergraph `G` upper-bounds `wsatDirected q n r`. -/
theorem wsatDirected_le_of_isDirectedWeaklySaturated {q d : ℕ} {n r : Fin d → ℕ}
    {G : UniformHypergraph q (PartiteVertex n)} (h : IsDirectedWeaklySaturated q n r G) :
    wsatDirected q n r ≤ #G.edges :=
  Nat.sInf_le ⟨G, h, rfl⟩

/-- Attainment of `wsatDirected q n r`. -/
theorem exists_isDirectedWeaklySaturated_card_eq_wsatDirected (q : ℕ) {d : ℕ} (n r : Fin d → ℕ) :
    ∃ G : UniformHypergraph q (PartiteVertex n),
      IsDirectedWeaklySaturated q n r G ∧ #G.edges = wsatDirected q n r :=
  Nat.sInf_mem (s := {m : ℕ | ∃ G : UniformHypergraph q (PartiteVertex n),
    IsDirectedWeaklySaturated q n r G ∧ #G.edges = m})
    ⟨#(partiteComplete q n).edges, partiteComplete q n, isDirectedWeaklySaturated_self q n r, rfl⟩

/-- Universal characterization of lower bounds on `wsatDirected q n r`. -/
theorem le_wsatDirected_iff {q d : ℕ} {n r : Fin d → ℕ} {m : ℕ} :
    m ≤ wsatDirected q n r ↔
      ∀ G : UniformHypergraph q (PartiteVertex n),
        IsDirectedWeaklySaturated q n r G → m ≤ #G.edges := by
  refine ⟨fun hm G hG ↦ hm.trans (wsatDirected_le_of_isDirectedWeaklySaturated hG), fun h ↦ ?_⟩
  obtain ⟨G, hG, hcard⟩ := exists_isDirectedWeaklySaturated_card_eq_wsatDirected q n r
  exact hcard ▸ h G hG

/-- Undirected `wsatNumber` never exceeds directed `wsatDirected`. -/
theorem wsatNumber_partiteComplete_le_wsatDirected (q : ℕ) {d : ℕ} (n r : Fin d → ℕ) :
    (partiteComplete q n).wsatNumber (partiteComplete q r) ≤ wsatDirected q n r := by
  obtain ⟨G, hG, hcard⟩ := exists_isDirectedWeaklySaturated_card_eq_wsatDirected q n r
  exact hcard ▸ wsatNumber_le_of_isWeaklySaturatedIn hG.isWeaklySaturatedIn

end DirectedWeakSaturation

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `d = 2, q = 2, n = ![2, 2], r = ![2, 2]`: the `3`-edge graph
missing `{⟨0, 1⟩, ⟨1, 1⟩}` is directed weakly `K_{2, 2}`-saturated in `K_{2, 2}` (witnessing
`wsatDirected 2 ![2, 2] ![2, 2] ≤ 3`). -/
theorem exists_directedWeaklySaturated_witness :
    let n : Fin 2 → ℕ := ![2, 2]
    let eMiss : Finset (PartiteVertex n) := {⟨0, ⟨1, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩}
    let G : UniformHypergraph 2 (PartiteVertex n) :=
      ⟨(partiteComplete 2 n).edges \ {eMiss}, fun e he ↦
        (partiteComplete 2 n).edge_card e (mem_sdiff.mp he).1⟩
    IsDirectedWeaklySaturated 2 n ![2, 2] G ∧
      wsatDirected 2 n ![2, 2] ≤ 3 ∧ #((partiteComplete 2 n).edges) = 4 := by
  intro n eMiss G
  have heMiss_mem : eMiss ∈ (partiteComplete 2 n).edges := by
    rw [mem_edges_partiteComplete_iff]
    exact ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩
  have hdiff : (partiteComplete 2 n).edges \ G.edges = {eMiss} := by
    ext e; simp only [G, mem_sdiff, mem_singleton]
    exact ⟨fun ⟨he, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨he, hne⟩,
      fun h ↦ ⟨h ▸ heMiss_mem, fun ⟨_, hne⟩ ↦ hne h⟩⟩
  have hbij : (univ.image (id : PartiteVertex n → PartiteVertex n) : Finset (PartiteVertex n)) =
      univ := by ext x; simp
  have hfib : HasFiberSizes n (univ.image (id : PartiteVertex n → PartiteVertex n)) ![2, 2] := by
    intro i; rw [hbij]; fin_cases i <;> decide
  have hws : IsDirectedWeaklySaturated 2 n ![2, 2] G := by
    refine ⟨sdiff_subset, [eMiss], List.nodup_singleton eMiss, by simp [hdiff], ?_⟩
    rw [directedSaturatingList_cons_iff]
    refine ⟨by decide, ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩,
      ⟨eMiss, heMiss_mem, by simp⟩, hfib⟩, directedSaturatingList_nil _ _ _ _⟩
    rw [image_id]
    by_cases heq : e = eMiss
    · subst heq; exact mem_insert_self eMiss _
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨he, by simpa [mem_singleton] using heq⟩)
  have hcardK : #(partiteComplete 2 n).edges = 4 := by
    rw [card_edges_partiteComplete_eq_elemSymSum, elemSymSum_def]; decide
  have hG_card : #G.edges = 3 := by
    rw [show G.edges = (partiteComplete 2 n).edges \ {eMiss} from rfl,
      card_sdiff_of_subset (singleton_subset_iff.mpr heMiss_mem), hcardK, card_singleton]
  exact ⟨hws, hG_card ▸ wsatDirected_le_of_isDirectedWeaklySaturated hws, hcardK⟩

end Witness

end Papers.arxiv_2109_03703
