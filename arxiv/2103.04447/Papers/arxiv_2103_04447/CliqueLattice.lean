module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Latapy, Thi Ha Duong Phan,
   Christophe Crespelle, Thanh Qui Nguyen, "Termination of Multipartite Graph Series Arising
   from Complex Network Modelling", arXiv:2103.04447 (v1), https://arxiv.org/abs/2103.04447, DOI:
   https://doi.org/10.1007/978-3-642-17458-2_1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Closure

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Inf-Semilattice of Maximal Clique Intersections

This module formalizes the Galois-closed families of maximal clique intersections from Section 4
of Latapy, Phan, Crespelle, and Nguyen, *Termination of Multipartite Graph Series Arising from
Complex Network Modelling* (`arXiv:2103.04447v1`):

1. **Intersections of maximal cliques**:
   - `cliqueIntersections` ($\mathcal{O}'$): vertex subsets expressible as the
     intersection of at least two distinct maximal cliques of `G`.
   - `nontrivialCliqueIntersections` ($\mathcal{O}$): elements of $\mathcal{O}'$ of
     cardinality at least $2$.
   - `cliqueClosureFamily` ($\overline{\mathcal{O}}' = \mathcal{O}' \cup
     \mathcal{K}(G)$): vertex subsets expressible as the intersection of a nonempty (size $\ge 1$)
     family of maximal cliques of `G`, and `nontrivialCliqueClosureFamily`
     ($\overline{\mathcal{O}} = \{O \in \overline{\mathcal{O}}' \mid |O| \ge 2\}$). Including single
     maximal cliques in $\overline{\mathcal{O}}'$ is necessary for the characterising sequence
     $S(x)$ to be well-defined at levels $k \ge 4$ when $\bigcap_{y \in V_j(x)} V_1(y)$ is a
     singleton maximal clique.
2. **Galois connection (`containingCliques` $K(O)$ and
   `cliqueSetOfCliques`)**:
   - $K(O) = \{C \in \mathcal{K}(G) \mid O \subseteq C\}$ and
     $\mathcal{C} = \{K(O) \mid O \in \mathcal{O}'\}$ (with its completion
     $\overline{\mathcal{C}} = \{K(O) \mid O \in \overline{\mathcal{O}}'\}$).
   - Closure under finite intersections for $\mathcal{O}'$, $\overline{\mathcal{O}}'$,
     and $\overline{\mathcal{C}} \cup \{\emptyset\}$.
   - Antitone Galois identities: $K(A) \cap K(B) = K(A \cup B)$,
     $\bigcap_{i} K(A_i) = K(\bigcup_i A_i)$, $O = \bigcap_{C \in K(O)} C$ for every
     $O \in \overline{\mathcal{O}}'$, hence injectivity of $K$ on $\overline{\mathcal{O}}'$ and
     order-reversing equivalence $K(A) \subseteq K(B) \iff B \subseteq A$ for
     $A, B \in \overline{\mathcal{O}}'$.
   - Unique inverse `cliqueSetOfCliques`: given a family $Y \subseteq \mathcal{K}(G)$
     of maximal cliques, returns $\bigcap_{C \in Y} C$ if $Y$ is nonempty and `Finset.univ` ($V(G)$)
     if $Y = \emptyset$, matching the characterising-sequence footnote convention.

## Main declarations

- `cliqueIntersections`, `nontrivialCliqueIntersections`
- `cliqueClosureFamily`, `nontrivialCliqueClosureFamily`
- `containingCliques`, `cliqueFamilyOfIntersections`,
  `cliqueFamilyOfClosures`, `cliqueSetOfCliques`
- `containingCliques_union`, `inf_containingCliques`,
  `cliqueSetOfCliques_containingCliques`,
  `containingCliques_subset_iff`
- `cliqueClosureOperator`, `isClosed_cliqueClosureOperator_iff`,
  `cliqueIntersectionsSemilatticeInf`, `cliqueClosureFamilySemilatticeInf`
- `card_containingCliques_singleton_eq_cliqueDegree`,
  `card_maximalCliquesFinset_le_of_cliqueDegree_le`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4,
`\label{DefOK}` and following remark, `arXiv:2103.04447v1`):
- `cliqueIntersections` ↔ $\mathcal{O}'$ (`\label{DefOK}`).
- `nontrivialCliqueIntersections` ↔ $\mathcal{O}$ (`\label{DefOK}`).
- `containingCliques` ↔ $K(O)$ (`\label{DefOK}`).
- `cliqueFamilyOfIntersections` ↔ $\mathcal{C}$ (`\label{DefOK}`).
- `inter_mem_cliqueIntersections`, `inter_mem_cliqueFamilyOfClosures_or_empty` ↔ closure of
  $\mathcal{O}'$ and $\overline{\mathcal{C}} \cup \{\emptyset\}$ under binary intersection.

## Formalization notes

In Section 4 (`\label{DefOK}` and `\label{DefCharSeq}`), $\mathcal{O}'$ is defined using
intersections of at least two distinct maximal cliques, so single maximal cliques
$C \in \mathcal{K}(G)$ are not in $\mathcal{O}'$ (and singleton sets $\{C\}$ are not in
$\mathcal{C}$), and $\mathcal{C}$ itself is not closed under binary intersection (yielding either
$\emptyset$ or $\{C\}$). In the clean factor series at level $k \ge 4$, $\bigcap_{y \in V_j(x)}
V_1(y)$ can be a singleton $\{C\} \subseteq \mathcal{K}(G)$ or empty (giving $O_{k-1}(x) = V(G)$),
so the relevant closure is $\overline{\mathcal{C}} \cup \{\emptyset\}$ where $\overline{\mathcal{C}}
= \{K(O) \mid O \in \mathcal{O}' \cup \mathcal{K}(G)\}$. Both the exact paper family
`cliqueIntersections` ($\mathcal{O}'$) and its completion `cliqueClosureFamily`
($\overline{\mathcal{O}}' = \mathcal{O}' \cup \mathcal{K}(G)$) are formalized here. See
`Papers/arxiv-2103.04447/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section CliqueIntersections

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Intersection of all maximal cliques in a finset `S` of cliques, with the convention that the
empty intersection equals `Finset.univ` (`V(G)`). -/
def cliqueSetOfCliques (S : Finset (Finset V)) : Finset V :=
  S.inf id

/-- Definitional expansion of `cliqueSetOfCliques`. -/
lemma cliqueSetOfCliques_def (S : Finset (Finset V)) :
    cliqueSetOfCliques S = S.inf id := rfl

@[simp]
theorem cliqueSetOfCliques_empty :
    cliqueSetOfCliques (∅ : Finset (Finset V)) = Finset.univ := by
  simp [cliqueSetOfCliques_def]

@[simp, grind =]
theorem mem_cliqueSetOfCliques_iff {S : Finset (Finset V)} {v : V} :
    v ∈ cliqueSetOfCliques S ↔ ∀ C ∈ S, v ∈ C := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cliqueSetOfCliques_def]
  | @insert C S hC ih =>
    simp only [cliqueSetOfCliques_def, Finset.inf_insert, id_eq,
      Finset.mem_inter, Finset.mem_insert, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- `cliqueSetOfCliques` is antitone with respect to inclusion. -/
theorem cliqueSetOfCliques_anti {S T : Finset (Finset V)} (hST : S ⊆ T) :
    cliqueSetOfCliques T ⊆ cliqueSetOfCliques S := by
  intro v hv
  rw [mem_cliqueSetOfCliques_iff] at hv ⊢
  intro C hCS
  exact hv C (hST hCS)

/-- `cliqueSetOfCliques (S ∪ T) = cliqueSetOfCliques S ∩ cliqueSetOfCliques T`. -/
theorem cliqueSetOfCliques_union (S T : Finset (Finset V)) :
    cliqueSetOfCliques (S ∪ T) = cliqueSetOfCliques S ∩ cliqueSetOfCliques T := by
  ext v
  simp [or_imp, forall_and]

/-- `cliqueSetOfCliques {C} = C`. -/
@[simp]
theorem cliqueSetOfCliques_singleton (C : Finset V) :
    cliqueSetOfCliques ({C} : Finset (Finset V)) = C := by
  ext v
  simp

/-- The set `K(O) = {C ∈ K(G) | O ⊆ C}` of maximal cliques of `G` containing `O`. -/
noncomputable def containingCliques (G : SimpleGraph V) (O : Finset V) : Finset (Finset V) :=
  G.maximalCliquesFinset.filter fun C ↦ O ⊆ C

/-- Definitional expansion of `containingCliques`. -/
lemma containingCliques_def (G : SimpleGraph V) (O : Finset V) :
    (containingCliques G) O = G.maximalCliquesFinset.filter fun C ↦ O ⊆ C := rfl

@[simp, grind =]
theorem mem_containingCliques_iff (G : SimpleGraph V) {O C : Finset V} :
    C ∈ (containingCliques G) O ↔ C ∈ G.maximalCliquesFinset ∧ O ⊆ C := by
  simp [containingCliques_def]

/-- `containingCliques` is antitone with respect to inclusion. -/
theorem containingCliques_anti (G : SimpleGraph V) {A B : Finset V} (hAB : A ⊆ B) :
    (containingCliques G) B ⊆ (containingCliques G) A := by
  intro C hC
  rw [mem_containingCliques_iff] at hC ⊢
  exact ⟨hC.1, hAB.trans hC.2⟩

/-- `K(A) ∩ K(B) = K(A ∪ B)`. -/
theorem containingCliques_union (G : SimpleGraph V) (A B : Finset V) :
    (containingCliques G) (A ∪ B) = (containingCliques G) A ∩ (containingCliques G) B := by
  ext C
  simp only [mem_containingCliques_iff, Finset.mem_inter, Finset.union_subset_iff]
  tauto

/-- For any family `f` of vertex sets indexed by `s`, `K(⋃_{i ∈ s} f i) = ⋂_{i ∈ s} K(f i)`
within `K(G)`. -/
theorem inf_containingCliques (G : SimpleGraph V) {ι : Type*} (s : Finset ι) (f : ι → Finset V) :
    (containingCliques G) (s.biUnion f) =
      G.maximalCliquesFinset.filter fun C ↦ ∀ i ∈ s, C ∈ (containingCliques G) (f i) := by
  ext C
  simp only [mem_containingCliques_iff, Finset.mem_filter, Finset.biUnion_subset]
  constructor
  · rintro ⟨hC, hall⟩
    exact ⟨hC, fun i hi ↦ ⟨hC, hall i hi⟩⟩
  · rintro ⟨hC, hall⟩
    exact ⟨hC, fun i hi ↦ (hall i hi).2⟩

/-- For any maximal clique `C ∈ K(G)`, `K(C) = {C}`. -/
@[simp]
theorem containingCliques_of_mem_maximalCliques (G : SimpleGraph V) {C : Finset V}
    (hC : C ∈ G.maximalCliquesFinset) :
    (containingCliques G) C = {C} := by
  ext D
  simp only [mem_containingCliques_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hD, hCD⟩
    have hmax := G.maximal_isClique_of_mem_maximalCliquesFinset hC
    have hDcl := G.isClique_of_mem_maximalCliquesFinset hD
    have hDC : (D : Set V) ⊆ (C : Set V) := hmax.2 hDcl (Finset.coe_subset.mpr hCD)
    exact Finset.Subset.antisymm (Finset.coe_subset.mp hDC) hCD
  · rintro rfl
    exact ⟨hC, Finset.Subset.rfl⟩

/-- Galois adjunction: `O ⊆ cliqueSetOfCliques S ↔ S ⊆ K(O)` for any `S ⊆ K(G)`. -/
theorem subset_cliqueSetOfCliques_iff (G : SimpleGraph V) {O : Finset V}
    {S : Finset (Finset V)} (hS : S ⊆ G.maximalCliquesFinset) :
    O ⊆ cliqueSetOfCliques S ↔ S ⊆ (containingCliques G) O := by
  constructor
  · intro hOS C hCS
    rw [mem_containingCliques_iff]
    exact ⟨hS hCS, fun v hv ↦ (mem_cliqueSetOfCliques_iff.mp (hOS hv)) C hCS⟩
  · intro hSK v hv
    rw [mem_cliqueSetOfCliques_iff]
    intro C hCS
    exact (mem_containingCliques_iff G).mp (hSK hCS) |>.2 hv

/-- Inflation property of the Galois closure: `O ⊆ cliqueSetOfCliques (K(O))`. -/
theorem subset_cliqueSetOfCliques_containingCliques (G : SimpleGraph V) (O : Finset V) :
    O ⊆ cliqueSetOfCliques ((containingCliques G) O) :=
  ((subset_cliqueSetOfCliques_iff G) (Finset.filter_subset _ _)).mpr Finset.Subset.rfl

/-- Inflation property on clique families: `S ⊆ K(cliqueSetOfCliques S)` for `S ⊆ K(G)`. -/
theorem subset_containingCliques_cliqueSetOfCliques (G : SimpleGraph V)
    {S : Finset (Finset V)} (hS : S ⊆ G.maximalCliquesFinset) :
    S ⊆ (containingCliques G) (cliqueSetOfCliques S) :=
  ((subset_cliqueSetOfCliques_iff G) hS).mp Finset.Subset.rfl

/-- Idempotence of the Galois closure on clique families:
`K(cliqueSetOfCliques (K(O))) = K(O)`. -/
theorem containingCliques_cliqueSetOfCliques_containingCliques (G : SimpleGraph V)
    (O : Finset V) :
    (containingCliques G) (cliqueSetOfCliques ((containingCliques G) O)) = (containingCliques G) O
      := by
  apply Finset.Subset.antisymm
  · exact (containingCliques_anti G) ((subset_cliqueSetOfCliques_containingCliques G) O)
  · exact (subset_containingCliques_cliqueSetOfCliques G) (Finset.filter_subset _ _)

/-- Idempotence of the Galois closure on vertex sets:
`cliqueSetOfCliques (K(cliqueSetOfCliques S)) = cliqueSetOfCliques S` for `S ⊆ K(G)`. -/
theorem cliqueSetOfCliques_containingCliques_cliqueSetOfCliques (G : SimpleGraph V)
    {S : Finset (Finset V)} (hS : S ⊆ G.maximalCliquesFinset) :
    cliqueSetOfCliques ((containingCliques G) (cliqueSetOfCliques S)) = cliqueSetOfCliques S := by
  apply Finset.Subset.antisymm
  · exact cliqueSetOfCliques_anti ((subset_containingCliques_cliqueSetOfCliques G) hS)
  · exact (subset_cliqueSetOfCliques_containingCliques G) (cliqueSetOfCliques S)

/-- The set `O'` of vertex subsets expressible as the intersection of at least two distinct
maximal cliques of `G`. -/
noncomputable def cliqueIntersections (G : SimpleGraph V) : Finset (Finset V) :=
  (G.maximalCliquesFinset.powerset.filter fun S ↦ 2 ≤ S.card).image cliqueSetOfCliques

/-- Definitional expansion of `cliqueIntersections`. -/
lemma cliqueIntersections_def (G : SimpleGraph V) :
    (cliqueIntersections G) =
      (G.maximalCliquesFinset.powerset.filter fun S ↦ 2 ≤ S.card).image cliqueSetOfCliques := rfl

@[simp, grind =]
theorem mem_cliqueIntersections_iff (G : SimpleGraph V) {O : Finset V} :
    O ∈ (cliqueIntersections G) ↔
      ∃ S ⊆ G.maximalCliquesFinset, 2 ≤ S.card ∧ O = cliqueSetOfCliques S := by
  simp only [cliqueIntersections_def, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hS, hcard⟩, rfl⟩
    exact ⟨S, hS, hcard, rfl⟩
  · rintro ⟨S, hS, hcard, rfl⟩
    exact ⟨S, ⟨hS, hcard⟩, rfl⟩

/-- The set `O = {O ∈ O' | |O| ≥ 2}` of nontrivial intersections of at least two distinct maximal
cliques of `G`. -/
noncomputable def nontrivialCliqueIntersections (G : SimpleGraph V) : Finset (Finset V) :=
  (cliqueIntersections G).filter fun O ↦ 2 ≤ O.card

/-- Definitional expansion of `nontrivialCliqueIntersections`. -/
lemma nontrivialCliqueIntersections_def (G : SimpleGraph V) :
    (nontrivialCliqueIntersections G) = (cliqueIntersections G).filter fun O ↦ 2 ≤ O.card := rfl

@[simp, grind =]
theorem mem_nontrivialCliqueIntersections_iff (G : SimpleGraph V) {O : Finset V} :
    O ∈ (nontrivialCliqueIntersections G) ↔ O ∈ (cliqueIntersections G) ∧ 2 ≤ O.card := by
  simp [nontrivialCliqueIntersections_def]

/-- The completed closure family `Ō' = O' ∪ K(G)` of intersections of nonempty families of maximal
cliques of `G` (allowing single maximal cliques as well as intersections of `≥ 2` distinct
cliques). -/
noncomputable def cliqueClosureFamily (G : SimpleGraph V) : Finset (Finset V) :=
  (G.maximalCliquesFinset.powerset.filter fun S ↦ S.Nonempty).image cliqueSetOfCliques

/-- Definitional expansion of `cliqueClosureFamily`. -/
lemma cliqueClosureFamily_def (G : SimpleGraph V) :
    (cliqueClosureFamily G) =
      (G.maximalCliquesFinset.powerset.filter fun S ↦ S.Nonempty).image cliqueSetOfCliques := rfl

@[simp, grind =]
theorem mem_cliqueClosureFamily_iff (G : SimpleGraph V) {O : Finset V} :
    O ∈ (cliqueClosureFamily G) ↔
      ∃ S ⊆ G.maximalCliquesFinset, S.Nonempty ∧ O = cliqueSetOfCliques S := by
  simp only [cliqueClosureFamily_def, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hS, hne⟩, rfl⟩
    exact ⟨S, hS, hne, rfl⟩
  · rintro ⟨S, hS, hne, rfl⟩
    exact ⟨S, ⟨hS, hne⟩, rfl⟩

/-- `cliqueClosureFamily` is precisely `cliqueIntersections ∪ maximalCliquesFinset`. -/
theorem cliqueClosureFamily_eq_union (G : SimpleGraph V) :
    (cliqueClosureFamily G) = (cliqueIntersections G) ∪ G.maximalCliquesFinset := by
  ext O
  simp only [mem_cliqueClosureFamily_iff, Finset.mem_union, mem_cliqueIntersections_iff]
  constructor
  · rintro ⟨S, hS, hne, rfl⟩
    by_cases h2 : 2 ≤ S.card
    · exact Or.inl ⟨S, hS, h2, rfl⟩
    · have h1 : S.card = 1 := by
        have := hne.card_pos
        omega
      obtain ⟨C, rfl⟩ := Finset.card_eq_one.mp h1
      right
      simpa using hS (Finset.mem_singleton_self C)
  · rintro (⟨S, hS, h2, rfl⟩ | hC)
    · exact ⟨S, hS, Finset.card_pos.mp (by omega), rfl⟩
    · exact ⟨{O}, Finset.singleton_subset_iff.mpr hC, Finset.singleton_nonempty O, by simp⟩

/-- `O' ⊆ Ō'`. -/
theorem cliqueIntersections_subset_cliqueClosureFamily (G : SimpleGraph V) :
    (cliqueIntersections G) ⊆ (cliqueClosureFamily G) := by
  rw [cliqueClosureFamily_eq_union]
  exact Finset.subset_union_left

/-- `K(G) ⊆ Ō'`. -/
theorem maximalCliquesFinset_subset_cliqueClosureFamily (G : SimpleGraph V) :
    G.maximalCliquesFinset ⊆ (cliqueClosureFamily G) := by
  rw [cliqueClosureFamily_eq_union]
  exact Finset.subset_union_right

/-- The nontrivial elements `Ō = {O ∈ Ō' | |O| ≥ 2}` of `cliqueClosureFamily`. -/
noncomputable def nontrivialCliqueClosureFamily (G : SimpleGraph V) : Finset (Finset V) :=
  (cliqueClosureFamily G).filter fun O ↦ 2 ≤ O.card

/-- Definitional expansion of `nontrivialCliqueClosureFamily`. -/
lemma nontrivialCliqueClosureFamily_def (G : SimpleGraph V) :
    (nontrivialCliqueClosureFamily G) = (cliqueClosureFamily G).filter fun O ↦ 2 ≤ O.card := rfl

@[simp, grind =]
theorem mem_nontrivialCliqueClosureFamily_iff (G : SimpleGraph V) {O : Finset V} :
    O ∈ (nontrivialCliqueClosureFamily G) ↔ O ∈ (cliqueClosureFamily G) ∧ 2 ≤ O.card := by
  simp [nontrivialCliqueClosureFamily_def]

/-- `O ⊆ Ō`. -/
theorem nontrivialCliqueIntersections_subset_nontrivialCliqueClosureFamily (G : SimpleGraph V) :
    (nontrivialCliqueIntersections G) ⊆ (nontrivialCliqueClosureFamily G) := by
  intro O hO
  rw [mem_nontrivialCliqueIntersections_iff] at hO
  rw [mem_nontrivialCliqueClosureFamily_iff]
  exact ⟨(cliqueIntersections_subset_cliqueClosureFamily G) hO.1, hO.2⟩

/-- `O'` is closed under binary intersection. -/
theorem inter_mem_cliqueIntersections (G : SimpleGraph V) {A B : Finset V}
    (hA : A ∈ (cliqueIntersections G)) (hB : B ∈ (cliqueIntersections G)) :
    A ∩ B ∈ (cliqueIntersections G) := by
  rw [mem_cliqueIntersections_iff] at hA hB ⊢
  obtain ⟨S, hS, hSc, rfl⟩ := hA
  obtain ⟨T, hT, _, rfl⟩ := hB
  refine ⟨S ∪ T, Finset.union_subset hS hT, ?_, (cliqueSetOfCliques_union S T).symm⟩
  exact hSc.trans (Finset.card_le_card Finset.subset_union_left)

/-- `Ō'` is closed under binary intersection. -/
theorem inter_mem_cliqueClosureFamily (G : SimpleGraph V) {A B : Finset V}
    (hA : A ∈ (cliqueClosureFamily G)) (hB : B ∈ (cliqueClosureFamily G)) :
    A ∩ B ∈ (cliqueClosureFamily G) := by
  rw [mem_cliqueClosureFamily_iff] at hA hB ⊢
  obtain ⟨S, hS, hSne, rfl⟩ := hA
  obtain ⟨T, hT, _, rfl⟩ := hB
  exact ⟨S ∪ T, Finset.union_subset hS hT, hSne.mono Finset.subset_union_left,
    (cliqueSetOfCliques_union S T).symm⟩

/-- Every `O ∈ Ō'` is recovered as `cliqueSetOfCliques (K(O))`. -/
theorem cliqueSetOfCliques_containingCliques (G : SimpleGraph V) {O : Finset V}
    (hO : O ∈ (cliqueClosureFamily G)) :
    cliqueSetOfCliques ((containingCliques G) O) = O := by
  obtain ⟨S, hS, _, rfl⟩ := (mem_cliqueClosureFamily_iff G).mp hO
  exact (cliqueSetOfCliques_containingCliques_cliqueSetOfCliques G) hS

/-- Lattice converse for clique-containing families: if `A_i, C ∈ Ō'` and
`⋂_{i ∈ s} K(A_i) = K(C)`, then `⋃_{i ∈ s} A_i ⊆ C`. -/
theorem biUnion_subset_of_inf_containingCliques_eq (G : SimpleGraph V) {ι : Type*} (s : Finset ι)
    (f : ι → Finset V) (C : Finset V) (hC : C ∈ cliqueClosureFamily G)
    (heq : G.maximalCliquesFinset.filter (fun D ↦ ∀ i ∈ s, D ∈ containingCliques G (f i)) =
      containingCliques G C) :
    s.biUnion f ⊆ C := by
  rw [← inf_containingCliques] at heq
  intro v hv
  have hv_cl : v ∈ cliqueSetOfCliques (containingCliques G (s.biUnion f)) :=
    subset_cliqueSetOfCliques_containingCliques G (s.biUnion f) hv
  rw [heq, cliqueSetOfCliques_containingCliques G hC] at hv_cl
  exact hv_cl

/-- Characterization of `O ∈ Ō'`: `O` is a clique intersection iff `K(O)` is nonempty and
`O = ⋂_{C ∈ K(O)} C`. -/
theorem mem_cliqueClosureFamily_iff_containingCliques (G : SimpleGraph V) {O : Finset V} :
    O ∈ (cliqueClosureFamily G) ↔
      ((containingCliques G) O).Nonempty ∧ cliqueSetOfCliques ((containingCliques G) O) = O := by
  constructor
  · intro hO
    obtain ⟨S, hS, hSne, rfl⟩ := (mem_cliqueClosureFamily_iff G).mp hO
    exact ⟨hSne.mono ((subset_containingCliques_cliqueSetOfCliques G) hS),
      (cliqueSetOfCliques_containingCliques_cliqueSetOfCliques G) hS⟩
  · rintro ⟨hne, heq⟩
    exact (mem_cliqueClosureFamily_iff G).mpr
      ⟨(containingCliques G) O, Finset.filter_subset _ _, hne, heq.symm⟩

/-- Characterization of `O ∈ O'`: `O ∈ O'` iff `|K(O)| ≥ 2` and `O = ⋂_{C ∈ K(O)} C`. -/
theorem mem_cliqueIntersections_iff_containingCliques (G : SimpleGraph V) {O : Finset V} :
    O ∈ (cliqueIntersections G) ↔
      2 ≤ ((containingCliques G) O).card ∧ cliqueSetOfCliques ((containingCliques G) O) = O := by
  constructor
  · intro hO
    obtain ⟨S, hS, hSc, rfl⟩ := (mem_cliqueIntersections_iff G).mp hO
    exact ⟨hSc.trans (Finset.card_le_card ((subset_containingCliques_cliqueSetOfCliques G) hS)),
      (cliqueSetOfCliques_containingCliques_cliqueSetOfCliques G) hS⟩
  · rintro ⟨hcard, heq⟩
    exact (mem_cliqueIntersections_iff G).mpr
      ⟨(containingCliques G) O, Finset.filter_subset _ _, hcard, heq.symm⟩

/-- For `O ∈ O'`, `|K(O)| ≥ 2`. -/
theorem two_le_card_containingCliques_of_mem_cliqueIntersections (G : SimpleGraph V)
    {O : Finset V} (hO : O ∈ (cliqueIntersections G)) :
    2 ≤ ((containingCliques G) O).card :=
  ((mem_cliqueIntersections_iff_containingCliques G).mp hO).1

/-- For `O ∈ Ō'`, `K(O)` is nonempty. -/
theorem containingCliques_nonempty_of_mem_cliqueClosureFamily (G : SimpleGraph V)
    {O : Finset V} (hO : O ∈ (cliqueClosureFamily G)) :
    ((containingCliques G) O).Nonempty :=
  ((mem_cliqueClosureFamily_iff_containingCliques G).mp hO).1

/-- For any `A` and any `B` in the Galois-closed family `Ō' ∪ {Finset.univ}` (i.e. whenever
`cliqueSetOfCliques (K(B)) = B`), `K(B) ⊆ K(A) ↔ A ⊆ B`. -/
theorem containingCliques_subset_iff_of_closed (G : SimpleGraph V) {A B : Finset V}
    (hB : cliqueSetOfCliques ((containingCliques G) B) = B) :
    (containingCliques G) B ⊆ (containingCliques G) A ↔ A ⊆ B := by
  constructor
  · intro hsub
    calc
      A ⊆ cliqueSetOfCliques ((containingCliques G) A) :=
        (subset_cliqueSetOfCliques_containingCliques G) A
      _ ⊆ cliqueSetOfCliques ((containingCliques G) B) := cliqueSetOfCliques_anti hsub
      _ = B := hB
  · exact (containingCliques_anti G)

/-- For any `A` and any `B ∈ Ō'`, `K(B) ⊆ K(A) ↔ A ⊆ B`. -/
theorem containingCliques_subset_iff (G : SimpleGraph V) {A B : Finset V}
    (hB : B ∈ (cliqueClosureFamily G)) :
    (containingCliques G) B ⊆ (containingCliques G) A ↔ A ⊆ B :=
  (containingCliques_subset_iff_of_closed G) ((cliqueSetOfCliques_containingCliques G) hB)

/-- For any `A` and any `B ∈ Ō' ∪ {Finset.univ}` with `B = Finset.univ` having `K(univ) = ∅`
(or `B ∈ Ō'`), `K(B) ⊆ K(A) ↔ A ⊆ B`. -/
theorem containingCliques_subset_iff_of_mem_insert_univ (G : SimpleGraph V) {A B : Finset V}
    (hB : B ∈ (cliqueClosureFamily G) ∨ B = Finset.univ) :
    (containingCliques G) B ⊆ (containingCliques G) A ↔ A ⊆ B := by
  rcases hB with hB | rfl
  · exact (containingCliques_subset_iff G) hB
  · constructor
    · intro _; exact Finset.subset_univ A
    · exact (containingCliques_anti G)

/-- `K` is injective on `Ō'`. -/
theorem containingCliques_injOn_cliqueClosureFamily (G : SimpleGraph V) :
    Set.InjOn (containingCliques G) ((cliqueClosureFamily G) : Set (Finset V)) := by
  intro A hA B hB hEq
  rw [Finset.mem_coe] at hA hB
  rw [← (cliqueSetOfCliques_containingCliques G) hA, ← (cliqueSetOfCliques_containingCliques G) hB,
    hEq]

/-- `K` is injective on `O'`. -/
theorem containingCliques_injOn_cliqueIntersections (G : SimpleGraph V) :
    Set.InjOn (containingCliques G) ((cliqueIntersections G) : Set (Finset V)) :=
  (containingCliques_injOn_cliqueClosureFamily G).mono
    (Finset.coe_subset.mpr (cliqueIntersections_subset_cliqueClosureFamily G))

/-- The set `C = {K(O) | O ∈ O'}` of clique families arising from intersections of at least two
distinct maximal cliques. -/
noncomputable def cliqueFamilyOfIntersections (G : SimpleGraph V) : Finset (Finset (Finset V)) :=
  (cliqueIntersections G).image (containingCliques G)

/-- Definitional expansion of `cliqueFamilyOfIntersections`. -/
lemma cliqueFamilyOfIntersections_def (G : SimpleGraph V) :
    (cliqueFamilyOfIntersections G) = (cliqueIntersections G).image (containingCliques G) := rfl

@[simp, grind =]
theorem mem_cliqueFamilyOfIntersections_iff (G : SimpleGraph V) {Y : Finset (Finset V)} :
    Y ∈ (cliqueFamilyOfIntersections G) ↔ ∃ O ∈ (cliqueIntersections G), Y = (containingCliques G) O
      := by
  simp [cliqueFamilyOfIntersections_def, eq_comm]

/-- The completed clique-family closure `C̄ = {K(O) | O ∈ Ō'}` (adding singleton `{C}` for maximal
cliques `C ∈ K(G)`). -/
noncomputable def cliqueFamilyOfClosures (G : SimpleGraph V) : Finset (Finset (Finset V)) :=
  (cliqueClosureFamily G).image (containingCliques G)

/-- Definitional expansion of `cliqueFamilyOfClosures`. -/
lemma cliqueFamilyOfClosures_def (G : SimpleGraph V) :
    (cliqueFamilyOfClosures G) = (cliqueClosureFamily G).image (containingCliques G) := rfl

@[simp, grind =]
theorem mem_cliqueFamilyOfClosures_iff (G : SimpleGraph V) {Y : Finset (Finset V)} :
    Y ∈ (cliqueFamilyOfClosures G) ↔ ∃ O ∈ (cliqueClosureFamily G), Y = (containingCliques G) O :=
      by
  simp [cliqueFamilyOfClosures_def, eq_comm]

/-- Every element of `C̄ ∪ {∅}` corresponds to a unique Galois-closed vertex set `O ∈ Ō' ∪ {univ}`
via `cliqueSetOfCliques Y`, and `K(cliqueSetOfCliques Y) = Y` whenever `Y = K(O)` for some
`O ∈ Ō'` or `Y = ∅` (provided `G` is not complete, or via `K(univ)` when `Y = ∅`). -/
theorem containingCliques_cliqueSetOfCliques_of_mem_cliqueFamilyOfClosures (G : SimpleGraph V)
    {Y : Finset (Finset V)} (hY : Y ∈ (cliqueFamilyOfClosures G)) :
    (containingCliques G) (cliqueSetOfCliques Y) = Y := by
  obtain ⟨O, _, rfl⟩ := (mem_cliqueFamilyOfClosures_iff G).mp hY
  exact (containingCliques_cliqueSetOfCliques_containingCliques G) O

/-- `C̄ ∪ {∅}` is closed under binary intersection: if `Y₁ = K(O₁)` and `Y₂ = K(O₂)`, then
`Y₁ ∩ Y₂ = K(O₁ ∪ O₂)` is either empty or in `C̄` (and equals `K(cliqueSetOfCliques (Y₁ ∩ Y₂))`). -/
theorem inter_mem_cliqueFamilyOfClosures_or_empty (G : SimpleGraph V)
    {Y₁ Y₂ : Finset (Finset V)} (h₁ : Y₁ ∈ (cliqueFamilyOfClosures G))
    (h₂ : Y₂ ∈ (cliqueFamilyOfClosures G)) :
    Y₁ ∩ Y₂ = ∅ ∨ Y₁ ∩ Y₂ ∈ (cliqueFamilyOfClosures G) := by
  obtain ⟨O₁, _, rfl⟩ := (mem_cliqueFamilyOfClosures_iff G).mp h₁
  obtain ⟨O₂, _, rfl⟩ := (mem_cliqueFamilyOfClosures_iff G).mp h₂
  rw [← (containingCliques_union G)]
  by_cases hne : ((containingCliques G) (O₁ ∪ O₂)).Nonempty
  · right
    rw [mem_cliqueFamilyOfClosures_iff]
    refine ⟨cliqueSetOfCliques ((containingCliques G) (O₁ ∪ O₂)), ?_, ?_⟩
    · exact (mem_cliqueClosureFamily_iff G).mpr
        ⟨(containingCliques G) (O₁ ∪ O₂), Finset.filter_subset _ _, hne, rfl⟩
    · exact ((containingCliques_cliqueSetOfCliques_containingCliques G) (O₁ ∪ O₂)).symm
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Uniqueness of the representing set `O ∈ Ō'` for `Y ∈ C̄`: if `Y ∈ C̄`, then
`cliqueSetOfCliques Y` is the unique `O ∈ Ō'` satisfying `K(O) = Y`. -/
theorem existsUnique_mem_cliqueClosureFamily_containingCliques_eq (G : SimpleGraph V)
    {Y : Finset (Finset V)} (hY : Y ∈ (cliqueFamilyOfClosures G)) :
    ∃! O, O ∈ (cliqueClosureFamily G) ∧ (containingCliques G) O = Y := by
  obtain ⟨O, hO, rfl⟩ := (mem_cliqueFamilyOfClosures_iff G).mp hY
  refine ⟨O, ⟨hO, rfl⟩, ?_⟩
  rintro O' ⟨hO', hEq⟩
  exact (containingCliques_injOn_cliqueClosureFamily G) hO' hO hEq

/-- The minimal elements of `Ō' \ {∅}` are pairwise disjoint. -/
theorem disjoint_of_minimal_mem_cliqueClosureFamily (G : SimpleGraph V) {A B : Finset V}
    (hA : A ∈ (cliqueClosureFamily G))
    (hAmin : ∀ X ∈ (cliqueClosureFamily G), X.Nonempty → X ⊆ A → X = A)
    (hB : B ∈ (cliqueClosureFamily G))
    (hBmin : ∀ X ∈ (cliqueClosureFamily G), X.Nonempty → X ⊆ B → X = B)
    (hAB : A ≠ B) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  have hAB_mem : A ∩ B ∈ (cliqueClosureFamily G) := (inter_mem_cliqueClosureFamily G) hA hB
  have hAB_ne : (A ∩ B).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩
  have hEqA : A ∩ B = A := hAmin (A ∩ B) hAB_mem hAB_ne Finset.inter_subset_left
  have hEqB : A ∩ B = B := hBmin (A ∩ B) hAB_mem hAB_ne Finset.inter_subset_right
  exact hAB (hEqA.symm.trans hEqB)

/-- Every nonempty `O ∈ Ō'` contains a minimal nonempty element of `Ō'`. -/
theorem exists_minimal_subset_cliqueClosureFamily (G : SimpleGraph V) {O : Finset V}
    (hO : O ∈ (cliqueClosureFamily G)) (hOne : O.Nonempty) :
    ∃ M ∈ (cliqueClosureFamily G), M.Nonempty ∧ M ⊆ O ∧
      ∀ X ∈ (cliqueClosureFamily G), X.Nonempty → X ⊆ M → X = M := by
  obtain ⟨M, hM, hMmin⟩ :=
    ((cliqueClosureFamily G).filter fun X ↦ X.Nonempty ∧ X ⊆ O).exists_min_image Finset.card
      ⟨O, Finset.mem_filter.mpr ⟨hO, hOne, Finset.Subset.rfl⟩⟩
  obtain ⟨hMmem, hMne, hMO⟩ := Finset.mem_filter.mp hM
  refine ⟨M, hMmem, hMne, hMO, fun X hX hXne hXM ↦ ?_⟩
  have hXin : X ∈ (cliqueClosureFamily G).filter fun X ↦ X.Nonempty ∧ X ⊆ O :=
    Finset.mem_filter.mpr ⟨hX, hXne, hXM.trans hMO⟩
  exact Finset.eq_of_subset_of_card_le hXM (hMmin X hXin)

omit [DecidableEq V] in
/-- Every vertex of a finite graph belongs to at least one maximal clique. -/
theorem exists_mem_maximalCliquesFinset_of_mem (G : SimpleGraph V) (v : V) :
    ∃ C ∈ G.maximalCliquesFinset, v ∈ C := by
  obtain ⟨C, hC, hvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique
    (show G.IsClique (({v} : Finset V) : Set V) by simp)
  exact ⟨C, hC, hvC (Finset.mem_singleton_self v)⟩

/-- For any vertex `v`, the number of maximal cliques containing `v` equals `G.cliqueDegree v`
from `PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree`. -/
theorem card_containingCliques_singleton_eq_cliqueDegree (G : SimpleGraph V) (v : V) :
    ((containingCliques G) {v}).card = G.cliqueDegree v := by
  rw [G.cliqueDegree_def]
  congr 1
  ext C
  simp [Finset.singleton_subset_iff]

omit [DecidableEq V] in
/-- If every vertex belongs to at most `k` maximal cliques, then `|K(G)| ≤ k * |V|` for every
nonempty finite graph `G`. -/
theorem card_maximalCliquesFinset_le_of_cliqueDegree_le (G : SimpleGraph V) {k : ℕ}
    (hk : ∀ v : V, G.cliqueDegree v ≤ k) [Nonempty V] :
    G.maximalCliquesFinset.card ≤ k * Fintype.card V := by
  classical
  have hne : ∀ C ∈ G.maximalCliquesFinset, C.Nonempty := by
    intro C hC
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    obtain ⟨v⟩ := ‹Nonempty V›
    have hmax := G.maximal_isClique_of_mem_maximalCliquesFinset hC
    have hsub : (({v} : Finset V) : Set V) ⊆ ((∅ : Finset V) : Set V) :=
      hmax.2 (by simp) (by simp)
    have hmem : v ∈ ((∅ : Finset V) : Set V) := hsub (by simp)
    simp at hmem
  calc
    G.maximalCliquesFinset.card
        = ∑ C ∈ G.maximalCliquesFinset, 1 := by simp
    _ ≤ ∑ C ∈ G.maximalCliquesFinset, C.card := by
        exact Finset.sum_le_sum fun C hC ↦ (hne C hC).card_pos
    _ = ∑ v : V, ((containingCliques G) {v}).card := by
        simp_rw [Finset.card_eq_sum_ones, containingCliques_def, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp
    _ = ∑ v : V, G.cliqueDegree v := by
        simp_rw [card_containingCliques_singleton_eq_cliqueDegree]
    _ ≤ ∑ _v : V, k := Finset.sum_le_sum fun v _ ↦ hk v
    _ = k * Fintype.card V := by simp [mul_comm]

/-- The Galois closure operator `O ↦ cliqueSetOfCliques ((containingCliques G) O)` on
`Finset V`, sending each vertex subset `O` to the intersection of all maximal cliques containing
`O` (or `Finset.univ` if no maximal clique contains `O`). -/
noncomputable def cliqueClosureOperator (G : SimpleGraph V) : ClosureOperator (Finset V) where
  toFun O := cliqueSetOfCliques ((containingCliques G) O)
  monotone' _ _ hAB := cliqueSetOfCliques_anti ((containingCliques_anti G) hAB)
  le_closure' O := subset_cliqueSetOfCliques_containingCliques G O
  idempotent' O :=
    congrArg cliqueSetOfCliques (containingCliques_cliqueSetOfCliques_containingCliques G O)

/-- Definitional expansion of `cliqueClosureOperator`. -/
lemma cliqueClosureOperator_def (G : SimpleGraph V) :
    ⇑(cliqueClosureOperator G) = fun O ↦ cliqueSetOfCliques ((containingCliques G) O) :=
  rfl

/-- Evaluation of `cliqueClosureOperator G` on a vertex subset `O`. -/
@[simp]
theorem cliqueClosureOperator_apply (G : SimpleGraph V) (O : Finset V) :
    cliqueClosureOperator G O = cliqueSetOfCliques ((containingCliques G) O) :=
  rfl

/-- The closed elements of `cliqueClosureOperator G` are precisely `cliqueClosureFamily G`
together with `Finset.univ`. -/
theorem isClosed_cliqueClosureOperator_iff (G : SimpleGraph V) {O : Finset V} :
    (cliqueClosureOperator G).IsClosed O ↔ O ∈ cliqueClosureFamily G ∨ O = Finset.univ := by
  rw [ClosureOperator.isClosed_iff]
  constructor
  · intro hO
    by_cases hne : ((containingCliques G) O).Nonempty
    · left
      exact (mem_cliqueClosureFamily_iff_containingCliques G).mpr ⟨hne, hO⟩
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub : (cliqueClosureOperator G).toFun O = Finset.univ := by
        change cliqueSetOfCliques ((containingCliques G) O) = Finset.univ
        rw [hne, cliqueSetOfCliques_empty]
      exact hO.symm.trans hsub
  · rintro (hO | rfl)
    · exact cliqueSetOfCliques_containingCliques G hO
    · by_cases hne : ((containingCliques G) (Finset.univ : Finset V)).Nonempty
      · obtain ⟨C, hC⟩ := hne
        rw [mem_containingCliques_iff] at hC
        have hCuniv : C = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ C) hC.2
        subst hCuniv
        exact cliqueSetOfCliques_containingCliques G
          (maximalCliquesFinset_subset_cliqueClosureFamily G hC.1)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        change cliqueSetOfCliques ((containingCliques G) Finset.univ) = Finset.univ
        rw [hne, cliqueSetOfCliques_empty]

/-- The inf-semilattice structure on `cliqueIntersections G` (`O'`) induced by binary set
intersection `A ∩ B` (`Multipartis.tex`, Section 4). -/
@[instance_reducible]
noncomputable def cliqueIntersectionsSemilatticeInf (G : SimpleGraph V) :
    SemilatticeInf {O : Finset V // O ∈ cliqueIntersections G} :=
  Subtype.semilatticeInf fun _ _ hA hB ↦ inter_mem_cliqueIntersections G hA hB

/-- Underlying set intersection for `cliqueIntersectionsSemilatticeInf G`. -/
@[simp]
theorem cliqueIntersectionsSemilatticeInf_inf_val (G : SimpleGraph V)
    (A B : {O : Finset V // O ∈ cliqueIntersections G}) :
    (@SemilatticeInf.inf _ (cliqueIntersectionsSemilatticeInf G) A B).1 = A.1 ∩ B.1 :=
  rfl

/-- The inf-semilattice structure on `cliqueClosureFamily G` (`Ō' = O' ∪ K(G)`) induced by
binary set intersection `A ∩ B` (`Multipartis.tex`, Section 4). -/
@[instance_reducible]
noncomputable def cliqueClosureFamilySemilatticeInf (G : SimpleGraph V) :
    SemilatticeInf {O : Finset V // O ∈ cliqueClosureFamily G} :=
  Subtype.semilatticeInf fun _ _ hA hB ↦ inter_mem_cliqueClosureFamily G hA hB

/-- Underlying set intersection for `cliqueClosureFamilySemilatticeInf G`. -/
@[simp]
theorem cliqueClosureFamilySemilatticeInf_inf_val (G : SimpleGraph V)
    (A B : {O : Finset V // O ∈ cliqueClosureFamily G}) :
    (@SemilatticeInf.inf _ (cliqueClosureFamilySemilatticeInf G) A B).1 = A.1 ∩ B.1 :=
  rfl

end CliqueIntersections

end Papers.arxiv_2103_04447
