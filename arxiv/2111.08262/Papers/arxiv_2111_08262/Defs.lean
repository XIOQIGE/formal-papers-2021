module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.Subadditive.PositiveFekete

/-!
# Directed `k`-Uniform Hypergraphs, Strong Products, and Shannon Capacity

This module defines directed `k`-uniform hypergraphs, adjacency tensors and their supports,
hypergraph isomorphisms, binary strong products, `n`-fold strong powers, independent sets,
independence numbers, and Shannon capacity (both as a supremum and as a limit via Fekete's lemma)
following Section 2.1 of Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`).

## Main declarations

* `Papers.arxiv_2111_08262.DirectedHypergraph`: directed `k`-uniform hypergraphs on a vertex
  type `V`.
* `Papers.arxiv_2111_08262.DirectedHypergraph.adjSupport` and
  `Papers.arxiv_2111_08262.DirectedHypergraph.adjTensor`: adjacency support `\Phi_H` and
  `{0, 1}`-valued adjacency tensor `A_H`.
* `Papers.arxiv_2111_08262.DirectedHypergraph.strongProd` and
  `Papers.arxiv_2111_08262.DirectedHypergraph.strongPow`: binary strong product `G \boxtimes H`
  and `n`-fold strong power `H^{\boxtimes n}`.
* `Papers.arxiv_2111_08262.DirectedHypergraph.indepNum` and
  `Papers.arxiv_2111_08262.DirectedHypergraph.shannonCapacity`: independence number `\alpha(H)`
  and Shannon capacity `\Theta(H)`.
* `Papers.arxiv_2111_08262.tendsto_indepNum_strongPow_rpow` and
  `Papers.arxiv_2111_08262.rpow_le_shannonCapacity_and_le_card`: Fekete limit characterization
  of `\Theta(H)` and basic lower and upper bounds.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Definition 9 (`\label{uniformhypegraph}`, L924-938):
  `DirectedHypergraph`, `DirectedHypergraph.IsSymmetric`, `DirectedHypergraph.adjSupport`,
  `DirectedHypergraph.adjTensor`.
* `larger-corner-free-sets-itcs-arxiv.tex`, Definition 10 (L940-947, L956):
  `DirectedHypergraph.strongProd`, `DirectedHypergraph.strongPow`.
* `larger-corner-free-sets-itcs-arxiv.tex`, Definitions 11–12 (`\label{independenset}`,
  `\label{Shannoncapacity}`, L949-965) and Proposition 13 (`\label{basic_property_Shannon_1}`,
  L966-969): `DirectedHypergraph.IsIndepSet`, `DirectedHypergraph.indepNum`,
  `DirectedHypergraph.shannonCapacity`, `tendsto_indepNum_strongPow_rpow`,
  `rpow_le_shannonCapacity_and_le_card`.
-/

public section

namespace Papers.arxiv_2111_08262

open Filter Topology

/-! ### Directed `k`-uniform hypergraphs and adjacency tensors -/

/-- A directed `k`-uniform hypergraph on a vertex type `V`, represented by its set of directed
`k`-tuple hyperedges `Fin k → V`. -/
@[ext]
structure DirectedHypergraph (k : ℕ) (V : Type*) where
  /-- The set of directed `k`-edges of the hypergraph. -/
  edges : Set (Fin k → V)

/-- A directed `k`-uniform hypergraph is symmetric (representing an undirected `k`-uniform
hypergraph) if its edge set is invariant under coordinate permutations. -/
def DirectedHypergraph.IsSymmetric {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) : Prop :=
  ∀ (e : Fin k → V) (σ : Equiv.Perm (Fin k)), e ∈ H.edges → e ∘ σ ∈ H.edges

lemma DirectedHypergraph.isSymmetric_def {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    H.IsSymmetric = ∀ (e : Fin k → V) (σ : Equiv.Perm (Fin k)), e ∈ H.edges → e ∘ σ ∈ H.edges := by
  rfl

@[simp]
lemma DirectedHypergraph.isSymmetric_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V} :
    H.IsSymmetric ↔ ∀ (e : Fin k → V) (σ : Equiv.Perm (Fin k)), e ∈ H.edges → e ∘ σ ∈ H.edges := by
  rfl

/-- The diagonal subset `{(v, ..., v) : v ∈ S}` of `(Fin k → V)` associated to `S ⊆ V`. -/
def diagTuples (k : ℕ) {V : Type*} (S : Set V) : Set (Fin k → V) :=
  {e | ∃ v ∈ S, e = fun _ ↦ v}

lemma diagTuples_def (k : ℕ) {V : Type*} (S : Set V) :
    diagTuples k S = {e | ∃ v ∈ S, e = fun _ ↦ v} := by
  rfl

@[simp]
lemma mem_diagTuples_iff {k : ℕ} {V : Type*} {S : Set V} {e : Fin k → V} :
    e ∈ diagTuples k S ↔ ∃ v ∈ S, e = fun _ ↦ v := by
  rfl

lemma const_mem_diagTuples_iff {k : ℕ} (hk : 1 ≤ k) {V : Type*} {S : Set V} {v : V} :
    (fun _ : Fin k ↦ v) ∈ diagTuples k S ↔ v ∈ S := by
  rw [mem_diagTuples_iff]
  constructor
  · rintro ⟨w, hw, heq⟩
    have h0 : Fin k := ⟨0, hk⟩
    have hvw : v = w := congr_fun heq h0
    exact hvw ▸ hw
  · exact fun hv ↦ ⟨v, hv, rfl⟩

/-- The support `\Phi_H = E \cup \{(v, ..., v) : v \in V\}` of the adjacency tensor of `H`. -/
def DirectedHypergraph.adjSupport {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    Set (Fin k → V) :=
  H.edges ∪ diagTuples k Set.univ

lemma DirectedHypergraph.adjSupport_def {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    H.adjSupport = H.edges ∪ diagTuples k Set.univ := by
  rfl

@[simp]
lemma DirectedHypergraph.mem_adjSupport_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    {e : Fin k → V} :
    e ∈ H.adjSupport ↔ e ∈ H.edges ∨ ∃ v : V, e = fun _ ↦ v := by
  simp [DirectedHypergraph.adjSupport, diagTuples]

/-- The `{0, 1}`-valued adjacency tensor `A_H` of a directed `k`-uniform hypergraph `H` over a
coefficient type `K`, equal to `1` on `H.adjSupport` and `0` elsewhere. -/
noncomputable def DirectedHypergraph.adjTensor (K : Type*) [Zero K] [One K] {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) (e : Fin k → V) : K := by
  classical exact if e ∈ H.adjSupport then 1 else 0

lemma DirectedHypergraph.adjTensor_def (K : Type*) [Zero K] [One K] {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) (e : Fin k → V) :
    H.adjTensor K e = by classical exact if e ∈ H.adjSupport then 1 else 0 := by
  rfl

@[simp]
lemma DirectedHypergraph.adjTensor_of_mem (K : Type*) [Zero K] [One K] {k : ℕ} {V : Type*}
    {H : DirectedHypergraph k V} {e : Fin k → V} (he : e ∈ H.adjSupport) :
    H.adjTensor K e = 1 := by
  classical simp [DirectedHypergraph.adjTensor, he]

@[simp]
lemma DirectedHypergraph.adjTensor_of_notMem (K : Type*) [Zero K] [One K] {k : ℕ} {V : Type*}
    {H : DirectedHypergraph k V} {e : Fin k → V} (he : e ∉ H.adjSupport) :
    H.adjTensor K e = 0 := by
  classical simp [DirectedHypergraph.adjTensor, he]

@[simp]
lemma DirectedHypergraph.support_adjTensor (K : Type*) [Zero K] [One K] [NeZero (1 : K)] {k : ℕ}
    {V : Type*} (H : DirectedHypergraph k V) :
    Function.support (H.adjTensor K) = H.adjSupport := by
  ext e
  by_cases he : e ∈ H.adjSupport <;> simp [he, one_ne_zero]

/-! ### Hypergraph isomorphism, strong products, and strong powers -/

/-- An isomorphism between directed `k`-uniform hypergraphs `G` and `H` is a bijection on vertices
preserving and reflecting `k`-edges. -/
structure DirectedHypergraph.Iso {k : ℕ} {V₁ V₂ : Type*} (G : DirectedHypergraph k V₁)
    (H : DirectedHypergraph k V₂) extends V₁ ≃ V₂ where
  /-- A `k`-tuple is an edge of `H` after applying `toEquiv` iff it is an edge of `G`. -/
  mem_edges_iff : ∀ e : Fin k → V₁, (toEquiv ∘ e) ∈ H.edges ↔ e ∈ G.edges

/-- The strong product `G \boxtimes H` of two directed `k`-uniform hypergraphs. -/
def DirectedHypergraph.strongProd {k : ℕ} {V₁ V₂ : Type*} (G : DirectedHypergraph k V₁)
    (H : DirectedHypergraph k V₂) : DirectedHypergraph k (V₁ × V₂) where
  edges := {e |
    ((∃ g : V₁, (Prod.fst ∘ e) = fun _ ↦ g) ∧ (Prod.snd ∘ e) ∈ H.edges) ∨
    ((Prod.fst ∘ e) ∈ G.edges ∧ (∃ h : V₂, (Prod.snd ∘ e) = fun _ ↦ h)) ∨
    ((Prod.fst ∘ e) ∈ G.edges ∧ (Prod.snd ∘ e) ∈ H.edges)}

lemma DirectedHypergraph.strongProd_edges {k : ℕ} {V₁ V₂ : Type*} (G : DirectedHypergraph k V₁)
    (H : DirectedHypergraph k V₂) :
    (G.strongProd H).edges = {e |
      ((∃ g : V₁, (Prod.fst ∘ e) = fun _ ↦ g) ∧ (Prod.snd ∘ e) ∈ H.edges) ∨
      ((Prod.fst ∘ e) ∈ G.edges ∧ (∃ h : V₂, (Prod.snd ∘ e) = fun _ ↦ h)) ∨
      ((Prod.fst ∘ e) ∈ G.edges ∧ (Prod.snd ∘ e) ∈ H.edges)} := by
  rfl

@[simp]
lemma DirectedHypergraph.mem_strongProd_edges_iff {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} {e : Fin k → V₁ × V₂} :
    e ∈ (G.strongProd H).edges ↔
      ((∃ g : V₁, (Prod.fst ∘ e) = fun _ ↦ g) ∧ (Prod.snd ∘ e) ∈ H.edges) ∨
      ((Prod.fst ∘ e) ∈ G.edges ∧ (∃ h : V₂, (Prod.snd ∘ e) = fun _ ↦ h)) ∨
      ((Prod.fst ∘ e) ∈ G.edges ∧ (Prod.snd ∘ e) ∈ H.edges) := by
  rfl

lemma DirectedHypergraph.mem_strongProd_adjSupport_iff {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} {e : Fin k → V₁ × V₂} :
    e ∈ (G.strongProd H).adjSupport ↔
      (Prod.fst ∘ e) ∈ G.adjSupport ∧ (Prod.snd ∘ e) ∈ H.adjSupport := by
  simp only [mem_adjSupport_iff, mem_strongProd_edges_iff]
  constructor
  · rintro ((⟨⟨g, hg⟩, hH⟩ | ⟨hG, h, hh⟩ | ⟨hG, hH⟩) | ⟨⟨g, h⟩, he⟩)
    · exact ⟨Or.inr ⟨g, hg⟩, Or.inl hH⟩
    · exact ⟨Or.inl hG, Or.inr ⟨h, hh⟩⟩
    · exact ⟨Or.inl hG, Or.inl hH⟩
    · refine ⟨Or.inr ⟨g, ?_⟩, Or.inr ⟨h, ?_⟩⟩
      · ext i
        simpa using congr_arg Prod.fst (congr_fun he i)
      · ext i
        simpa using congr_arg Prod.snd (congr_fun he i)
  · rintro ⟨hG | ⟨g, hg⟩, hH | ⟨h, hh⟩⟩
    · exact Or.inl (Or.inr (Or.inr ⟨hG, hH⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hG, h, hh⟩))
    · exact Or.inl (Or.inl ⟨⟨g, hg⟩, hH⟩)
    · refine Or.inr ⟨(g, h), ?_⟩
      ext i
      · exact congr_fun hg i
      · exact congr_fun hh i

/-- The `n`-fold strong power `H^{\boxtimes n}` of a directed `k`-uniform hypergraph `H` on vertex
type `Fin n → V`. -/
def DirectedHypergraph.strongPow {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) (n : ℕ) :
    DirectedHypergraph k (Fin n → V) where
  edges := {x | (∀ j : Fin n, (fun i ↦ x i j) ∈ H.adjSupport) ∧
    ∃ j : Fin n, (fun i ↦ x i j) ∈ H.edges}

lemma DirectedHypergraph.strongPow_edges {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) (n : ℕ) :
    (H.strongPow n).edges = {x | (∀ j : Fin n, (fun i ↦ x i j) ∈ H.adjSupport) ∧
      ∃ j : Fin n, (fun i ↦ x i j) ∈ H.edges} := by
  rfl

@[simp]
lemma DirectedHypergraph.mem_strongPow_edges_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    {n : ℕ} {x : Fin k → Fin n → V} :
    x ∈ (H.strongPow n).edges ↔
      (∀ j : Fin n, (fun i ↦ x i j) ∈ H.adjSupport) ∧
      ∃ j : Fin n, (fun i ↦ x i j) ∈ H.edges := by
  rfl

lemma DirectedHypergraph.mem_strongPow_adjSupport_iff {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    {H : DirectedHypergraph k V} {n : ℕ} {x : Fin k → Fin n → V} :
    x ∈ (H.strongPow n).adjSupport ↔ ∀ j : Fin n, (fun i ↦ x i j) ∈ H.adjSupport := by
  simp only [mem_adjSupport_iff, mem_strongPow_edges_iff]
  constructor
  · rintro (⟨hall, _⟩ | ⟨f, rfl⟩)
    · exact hall
    · exact fun j ↦ Or.inr ⟨f j, rfl⟩
  · intro hall
    by_cases hex : ∃ j : Fin n, (fun i ↦ x i j) ∈ H.edges
    · exact Or.inl ⟨hall, hex⟩
    · push Not at hex
      have i0 : Fin k := ⟨0, hk⟩
      refine Or.inr ⟨fun j ↦ x i0 j, ?_⟩
      ext i j
      rcases hall j with hj | ⟨v, hv⟩
      · exact False.elim (hex j hj)
      · have hi : x i j = v := congr_fun hv i
        have hi0 : x i0 j = v := congr_fun hv i0
        exact hi.trans hi0.symm

/-- Canonical isomorphism `H^{\boxtimes 1} \cong H`. -/
def DirectedHypergraph.strongPowOneIso {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    (H.strongPow 1).Iso H where
  toEquiv := Equiv.funUnique (Fin 1) V
  mem_edges_iff e := by
    simp only [mem_strongPow_edges_iff, mem_adjSupport_iff, Fin.forall_fin_one, Fin.exists_fin_one]
    exact ⟨fun h ↦ ⟨Or.inl h, h⟩, And.right⟩

/-- Canonical isomorphism `H^{\boxtimes 2} \cong H \boxtimes H`. -/
def DirectedHypergraph.strongPowTwoIso {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    (H.strongPow 2).Iso (H.strongProd H) where
  toEquiv := finTwoArrowEquiv V
  mem_edges_iff e := by
    simp only [mem_strongPow_edges_iff, mem_strongProd_edges_iff, mem_adjSupport_iff,
      Fin.forall_fin_two, Fin.exists_fin_two]
    have h0 : Prod.fst ∘ (finTwoArrowEquiv V ∘ e) = fun i ↦ e i 0 := rfl
    have h1 : Prod.snd ∘ (finTwoArrowEquiv V ∘ e) = fun i ↦ e i 1 := rfl
    rw [h0, h1]
    tauto

/-- Canonical isomorphism
`(H^{\boxtimes m}) \boxtimes (H^{\boxtimes n}) \cong H^{\boxtimes (m + n)}`. -/
def DirectedHypergraph.strongPowAddIso {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    (H : DirectedHypergraph k V) (m n : ℕ) :
    ((H.strongPow m).strongProd (H.strongPow n)).Iso (H.strongPow (m + n)) where
  toEquiv := Fin.appendEquiv m n
  mem_edges_iff e := by
    have hfst : ∀ i (j : Fin m),
        (Fin.appendEquiv m n (e i)) (Fin.castAdd n j) = (e i).1 j := fun i j ↦ by
      simp [Fin.appendEquiv]
    have hsnd : ∀ i (j : Fin n),
        (Fin.appendEquiv m n (e i)) (Fin.natAdd m j) = (e i).2 j := fun i j ↦ by
      simp [Fin.appendEquiv]
    rw [mem_strongPow_edges_iff, mem_strongProd_edges_iff]
    constructor
    · rintro ⟨hall, j, hj⟩
      have hsupp₁ : (Prod.fst ∘ e) ∈ (H.strongPow m).adjSupport := by
        rw [mem_strongPow_adjSupport_iff hk]
        intro j₁
        simpa [hfst] using hall (Fin.castAdd n j₁)
      have hsupp₂ : (Prod.snd ∘ e) ∈ (H.strongPow n).adjSupport := by
        rw [mem_strongPow_adjSupport_iff hk]
        intro j₂
        simpa [hsnd] using hall (Fin.natAdd m j₂)
      refine Fin.addCases (fun j₁ hj₁ ↦ ?_) (fun j₂ hj₂ ↦ ?_) j hj
      · have hm : (Prod.fst ∘ e) ∈ (H.strongPow m).edges := by
          rw [mem_strongPow_edges_iff]
          exact ⟨(mem_strongPow_adjSupport_iff hk).mp hsupp₁, j₁, by simpa [hfst] using hj₁⟩
        rcases (mem_adjSupport_iff).mp hsupp₂ with hn | ⟨h, hh⟩
        · exact Or.inr (Or.inr ⟨hm, hn⟩)
        · exact Or.inr (Or.inl ⟨hm, h, hh⟩)
      · have hn : (Prod.snd ∘ e) ∈ (H.strongPow n).edges := by
          rw [mem_strongPow_edges_iff]
          exact ⟨(mem_strongPow_adjSupport_iff hk).mp hsupp₂, j₂, by simpa [hsnd] using hj₂⟩
        rcases (mem_adjSupport_iff).mp hsupp₁ with hm | ⟨g, hg⟩
        · exact Or.inr (Or.inr ⟨hm, hn⟩)
        · exact Or.inl ⟨⟨g, hg⟩, hn⟩
    · intro h
      have hedge_prod : e ∈ ((H.strongPow m).strongProd (H.strongPow n)).edges := by
        rwa [mem_strongProd_edges_iff]
      have hsupp : (Prod.fst ∘ e) ∈ (H.strongPow m).adjSupport ∧
          (Prod.snd ∘ e) ∈ (H.strongPow n).adjSupport :=
        (mem_strongProd_adjSupport_iff).mp ((mem_adjSupport_iff).mpr (Or.inl hedge_prod))
      rw [mem_strongPow_adjSupport_iff hk, mem_strongPow_adjSupport_iff hk] at hsupp
      refine ⟨fun j ↦ ?_, ?_⟩
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · simpa [hfst] using hsupp.1 j₁
        · simpa [hsnd] using hsupp.2 j₂
      · rcases h with (⟨_, hn⟩ | ⟨hm, _⟩ | ⟨hm, _⟩)
        · obtain ⟨_, j₂, hj₂⟩ := (mem_strongPow_edges_iff).mp hn
          exact ⟨Fin.natAdd m j₂, by simpa [hsnd] using hj₂⟩
        · obtain ⟨_, j₁, hj₁⟩ := (mem_strongPow_edges_iff).mp hm
          exact ⟨Fin.castAdd n j₁, by simpa [hfst] using hj₁⟩
        · obtain ⟨_, j₁, hj₁⟩ := (mem_strongPow_edges_iff).mp hm
          exact ⟨Fin.castAdd n j₁, by simpa [hfst] using hj₁⟩

/-! ### Independent sets, independence number, and Shannon capacity -/

/-- A subset `S ⊆ V` is an independent set of `H` if every hyperedge of `H` has at least one
coordinate outside `S`. -/
def DirectedHypergraph.IsIndepSet {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    (S : Set V) : Prop :=
  ∀ e ∈ H.edges, ∃ i : Fin k, e i ∉ S

lemma DirectedHypergraph.isIndepSet_def {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    (S : Set V) :
    H.IsIndepSet S = ∀ e ∈ H.edges, ∃ i : Fin k, e i ∉ S := by
  rfl

@[simp]
lemma DirectedHypergraph.isIndepSet_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    {S : Set V} :
    H.IsIndepSet S ↔ ∀ e ∈ H.edges, ∃ i : Fin k, e i ∉ S := by
  rfl

lemma DirectedHypergraph.isIndepSet_empty {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    (H : DirectedHypergraph k V) : H.IsIndepSet ∅ :=
  fun _ _ ↦ ⟨⟨0, hk⟩, Set.notMem_empty _⟩

lemma DirectedHypergraph.IsIndepSet.mono {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    {S T : Set V} (hT : H.IsIndepSet T) (hST : S ⊆ T) : H.IsIndepSet S :=
  fun e he ↦ let ⟨i, hi⟩ := hT e he; ⟨i, fun his ↦ hi (hST his)⟩

lemma DirectedHypergraph.Iso.isIndepSet_image_iff {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) {S : Set V₁} :
    H.IsIndepSet (φ.toEquiv '' S) ↔ G.IsIndepSet S := by
  simp only [isIndepSet_iff]
  constructor
  · intro h e he
    obtain ⟨i, hi⟩ := h (φ.toEquiv ∘ e) ((φ.mem_edges_iff e).mpr he)
    exact ⟨i, fun his ↦ hi ⟨e i, his, rfl⟩⟩
  · intro h e' he'
    let e : Fin k → V₁ := φ.toEquiv.symm ∘ e'
    have heq : φ.toEquiv ∘ e = e' := by ext i; simp [e]
    obtain ⟨i, hi⟩ := h e ((φ.mem_edges_iff e).mp (heq ▸ he'))
    refine ⟨i, ?_⟩
    rintro ⟨v, hv, hve⟩
    apply hi
    have hv' : v = e i := φ.toEquiv.injective (by simpa [e] using hve)
    exact hv' ▸ hv

/-- If `S` and `T` are independent sets in `G` and `H`, then `S ×ˢ T` is an independent set in
`G \boxtimes H`. -/
theorem DirectedHypergraph.IsIndepSet.strongProd {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} {S : Set V₁} {T : Set V₂}
    (hS : G.IsIndepSet S) (hT : H.IsIndepSet T) :
    (G.strongProd H).IsIndepSet (S ×ˢ T) := by
  rw [isIndepSet_iff]
  intro e he
  rw [mem_strongProd_edges_iff] at he
  rcases he with (⟨_, hH⟩ | ⟨hG, _⟩ | ⟨hG, _⟩)
  · obtain ⟨i, hi⟩ := hT (Prod.snd ∘ e) hH
    exact ⟨i, fun hmem ↦ hi hmem.2⟩
  · obtain ⟨i, hi⟩ := hS (Prod.fst ∘ e) hG
    exact ⟨i, fun hmem ↦ hi hmem.1⟩
  · obtain ⟨i, hi⟩ := hS (Prod.fst ∘ e) hG
    exact ⟨i, fun hmem ↦ hi hmem.1⟩

/-- The independence number `\alpha(H)` of a directed `k`-uniform hypergraph `H`. -/
noncomputable def DirectedHypergraph.indepNum {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) : ℕ :=
  sSup {s : ℕ | ∃ S : Finset V, S.card = s ∧ H.IsIndepSet (S : Set V)}

lemma DirectedHypergraph.indepNum_def {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) :
    H.indepNum = sSup {s : ℕ | ∃ S : Finset V, S.card = s ∧ H.IsIndepSet (S : Set V)} := by
  rfl

/-- Every finite independent set of `H` has cardinality at most `H.indepNum`. -/
theorem DirectedHypergraph.card_le_indepNum {k : ℕ} {V : Type*} [Finite V]
    {H : DirectedHypergraph k V} {S : Finset V} (hS : H.IsIndepSet (S : Set V)) :
    S.card ≤ H.indepNum := by
  cases nonempty_fintype V
  exact le_csSup ⟨Fintype.card V, fun _ ⟨T, hcard, _⟩ ↦ hcard ▸ T.card_le_univ⟩ ⟨S, rfl, hS⟩

/-- The independence number of a finite directed hypergraph is at most its vertex count. -/
theorem DirectedHypergraph.indepNum_le_card {k : ℕ} {V : Type*} [Fintype V]
    (H : DirectedHypergraph k V) : H.indepNum ≤ Fintype.card V := by
  rw [indepNum_def]
  by_cases hne : {s : ℕ | ∃ S : Finset V, S.card = s ∧ H.IsIndepSet (S : Set V)}.Nonempty
  · exact csSup_le hne fun _ ⟨S, hcard, _⟩ ↦ hcard ▸ S.card_le_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- For `k ≥ 1`, a finite directed `k`-uniform hypergraph attains its independence number on some
independent set. -/
theorem DirectedHypergraph.exists_isIndepSet_card_eq_indepNum {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    [Finite V] (H : DirectedHypergraph k V) :
    ∃ S : Finset V, S.card = H.indepNum ∧ H.IsIndepSet (S : Set V) := by
  cases nonempty_fintype V
  have hne : {s : ℕ | ∃ S : Finset V, S.card = s ∧ H.IsIndepSet (S : Set V)}.Nonempty :=
    ⟨0, ∅, Finset.card_empty, by simpa using H.isIndepSet_empty hk⟩
  exact Nat.sSup_mem hne ⟨Fintype.card V, fun _ ⟨T, hcard, _⟩ ↦ hcard ▸ T.card_le_univ⟩

/-- Isomorphic directed `k`-uniform hypergraphs have equal independence numbers. -/
theorem DirectedHypergraph.Iso.indepNum_eq {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) :
    G.indepNum = H.indepNum := by
  classical
  have hset : {s : ℕ | ∃ S : Finset V₁, S.card = s ∧ G.IsIndepSet (S : Set V₁)} =
      {s : ℕ | ∃ T : Finset V₂, T.card = s ∧ H.IsIndepSet (T : Set V₂)} := by
    ext s
    constructor
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map φ.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
      rw [Finset.coe_map, Equiv.coe_toEmbedding]
      exact φ.isIndepSet_image_iff.mpr hS
    · rintro ⟨T, rfl, hT⟩
      refine ⟨T.map φ.toEquiv.symm.toEmbedding, Finset.card_map _, ?_⟩
      apply φ.isIndepSet_image_iff.mp
      have himg : φ.toEquiv '' ((T.map φ.toEquiv.symm.toEmbedding : Finset V₁) : Set V₁) =
          (T : Set V₂) := by
        ext v
        simp
      exact himg.symm ▸ hT
  simp only [indepNum_def, hset]

@[simp]
lemma DirectedHypergraph.indepNum_strongPow_one {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) : (H.strongPow 1).indepNum = H.indepNum :=
  (H.strongPowOneIso).indepNum_eq

/-- Supermultiplicativity of the independence number under the strong product:
`\alpha(G) \alpha(H) \le \alpha(G \boxtimes H)`. -/
theorem DirectedHypergraph.indepNum_mul_le_strongProd {k : ℕ} (hk : 1 ≤ k) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] (G : DirectedHypergraph k V₁) (H : DirectedHypergraph k V₂) :
    G.indepNum * H.indepNum ≤ (G.strongProd H).indepNum := by
  obtain ⟨S, hScard, hS⟩ := G.exists_isIndepSet_card_eq_indepNum hk
  obtain ⟨T, hTcard, hT⟩ := H.exists_isIndepSet_card_eq_indepNum hk
  have hprod : (G.strongProd H).IsIndepSet ((S ×ˢ T : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    rw [Finset.coe_product]
    exact hS.strongProd hT
  simpa [Finset.card_product, hScard, hTcard] using
    DirectedHypergraph.card_le_indepNum hprod

/-- Supermultiplicativity of independence numbers across strong powers:
`\alpha(H^{\boxtimes m}) \alpha(H^{\boxtimes n}) \le \alpha(H^{\boxtimes (m + n)})`. -/
theorem DirectedHypergraph.indepNum_strongPow_mul_le {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) (m n : ℕ) :
    (H.strongPow m).indepNum * (H.strongPow n).indepNum ≤ (H.strongPow (m + n)).indepNum := by
  rw [← (H.strongPowAddIso hk m n).indepNum_eq]
  exact DirectedHypergraph.indepNum_mul_le_strongProd hk (H.strongPow m) (H.strongPow n)

/-- The Shannon capacity `\Theta(H) = \sup_{n \ge 1} \alpha(H^{\boxtimes n})^{1/n}` of a directed
`k`-uniform hypergraph `H`. By Fekete's lemma (`tendsto_indepNum_strongPow_rpow`), this coincides
with `\lim_{n \to \infty} \alpha(H^{\boxtimes n})^{1/n}` on finite vertex types. -/
noncomputable def DirectedHypergraph.shannonCapacity {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) : ℝ :=
  ⨆ n : {n : ℕ // 1 ≤ n}, ((H.strongPow n.1).indepNum : ℝ) ^ (1 / (n.1 : ℝ))

lemma DirectedHypergraph.shannonCapacity_def {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) :
    H.shannonCapacity =
      ⨆ n : {n : ℕ // 1 ≤ n}, ((H.strongPow n.1).indepNum : ℝ) ^ (1 / (n.1 : ℝ)) := by
  rfl

private lemma DirectedHypergraph.bddAbove_strongPow_rpow {k : ℕ} {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) :
    BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
      ((H.strongPow n.1).indepNum : ℝ) ^ (1 / (n.1 : ℝ))) := by
  cases nonempty_fintype V
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  have hle : ((H.strongPow n).indepNum : ℝ) ≤ (Fintype.card V : ℝ) ^ n := by
    exact_mod_cast (H.strongPow n).indepNum_le_card.trans (by simp)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    ((H.strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ))
      ≤ ((Fintype.card V : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = (Fintype.card V : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_one_div_cancel hn0.ne', Real.rpow_one]

/-- The Shannon capacity of any directed hypergraph is nonnegative. -/
theorem DirectedHypergraph.shannonCapacity_nonneg {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) : 0 ≤ H.shannonCapacity := by
  rw [shannonCapacity_def]
  exact Real.iSup_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Lower bound `\alpha(H^{\boxtimes n})^{1/n} \le \Theta(H)` for every `n ≥ 1`. -/
theorem DirectedHypergraph.rpow_indepNum_strongPow_le_shannonCapacity {k : ℕ} {V : Type*}
    [Finite V] (H : DirectedHypergraph k V) {n : ℕ} (hn : 1 ≤ n) :
    ((H.strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ)) ≤ H.shannonCapacity :=
  le_ciSup H.bddAbove_strongPow_rpow ⟨n, hn⟩

/-- Upper bound `\Theta(H) \le |V|` for every finite directed `k`-uniform hypergraph. -/
theorem DirectedHypergraph.shannonCapacity_le_card {k : ℕ} {V : Type*} [Fintype V]
    (H : DirectedHypergraph k V) : H.shannonCapacity ≤ (Fintype.card V : ℝ) := by
  have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
  refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
  have hle : ((H.strongPow n).indepNum : ℝ) ≤ (Fintype.card V : ℝ) ^ n := by
    exact_mod_cast (H.strongPow n).indepNum_le_card.trans (by simp)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    ((H.strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ))
      ≤ ((Fintype.card V : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = (Fintype.card V : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_one_div_cancel hn0.ne', Real.rpow_one]

/-- Proposition 13 (`\label{basic_property_Shannon_1}`): if `H^{\boxtimes n}` (`n \ge 1`) contains
an independent set of size `s`, then `s^{1/n} \le \Theta(H) \le |V|`. -/
theorem rpow_le_shannonCapacity_and_le_card {k : ℕ} {V : Type*} [Fintype V]
    (H : DirectedHypergraph k V) {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n → V)}
    (hS : (H.strongPow n).IsIndepSet (S : Set (Fin n → V))) :
    (S.card : ℝ) ^ (1 / (n : ℝ)) ≤ H.shannonCapacity ∧
      H.shannonCapacity ≤ (Fintype.card V : ℝ) := by
  refine ⟨?_, H.shannonCapacity_le_card⟩
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (DirectedHypergraph.card_le_indepNum hS)) (by positivity)).trans
    (H.rpow_indepNum_strongPow_le_shannonCapacity hn)

private lemma DirectedHypergraph.indepNum_strongPow_eq_zero_of_indepNum_eq_zero {k : ℕ}
    (hk : 1 ≤ k) {V : Type*} [Finite V] {H : DirectedHypergraph k V} (h0 : H.indepNum = 0)
    {n : ℕ} (hn : 1 ≤ n) : (H.strongPow n).indepNum = 0 := by
  classical
  obtain ⟨S, hScard, hS⟩ := (H.strongPow n).exists_isIndepSet_card_eq_indepNum hk
  rw [← hScard, Finset.card_eq_zero]
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hall_loop : ∀ v : V, (fun _ : Fin k ↦ v) ∈ H.edges := by
    intro v
    by_contra hv
    have hind : H.IsIndepSet (({v} : Finset V) : Set V) := by
      rw [isIndepSet_iff]
      intro e he
      by_contra hall
      push Not at hall
      have heq : e = fun _ ↦ v := by
        ext i
        simpa using hall i
      exact hv (heq ▸ he)
    have h1 : 1 ≤ H.indepNum := by simpa using DirectedHypergraph.card_le_indepNum hind
    omega
  have hxedge : (fun _ : Fin k ↦ x) ∈ (H.strongPow n).edges := by
    rw [mem_strongPow_edges_iff]
    exact ⟨fun j ↦ Or.inl (hall_loop (x j)), ⟨0, hn⟩, hall_loop (x ⟨0, hn⟩)⟩
  obtain ⟨i, hi⟩ := hS (fun _ ↦ x) hxedge
  exact hi hx

/-- Fekete's lemma for hypergraph Shannon capacity (`\label{Shannoncapacity}`):
`\alpha(H^{\boxtimes n})^{1/n}` converges to `\Theta(H)` as `n \to \infty`. -/
theorem tendsto_indepNum_strongPow_rpow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) :
    Tendsto (fun n : ℕ ↦ ((H.strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 H.shannonCapacity) := by
  cases nonempty_fintype V
  by_cases h0 : H.indepNum = 0
  · have hcap : H.shannonCapacity = 0 := by
      rw [DirectedHypergraph.shannonCapacity_def]
      have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨n, hn⟩ ↦ ?_) (Real.iSup_nonneg fun _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hz := H.indepNum_strongPow_eq_zero_of_indepNum_eq_zero hk h0 hn
      have hn0 : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [hz, Nat.cast_zero, Real.zero_rpow hn0]
    rw [hcap]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hz := H.indepNum_strongPow_eq_zero_of_indepNum_eq_zero hk h0 hn
    have hn0 : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [hz, Nat.cast_zero, Real.zero_rpow hn0]
  · have hpos1 : 1 ≤ H.indepNum := Nat.one_le_iff_ne_zero.mpr h0
    have hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ (H.strongPow n).indepNum := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simpa using hpos1
      | succ m hm ih =>
        have hmul := H.indepNum_strongPow_mul_le hk m 1
        rw [DirectedHypergraph.indepNum_strongPow_one] at hmul
        exact (Nat.mul_le_mul ih hpos1).trans hmul
    let a : ℕ → ℝ := fun n ↦ -Real.log ((H.strongPow n).indepNum : ℝ)
    have ha_sub : Subadditive.PosSubadditive a := by
      rw [Subadditive.posSubadditive_iff]
      intro m n hm hn
      have hm0 : (0 : ℝ) < ((H.strongPow m).indepNum : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos m hm))
      have hn0 : (0 : ℝ) < ((H.strongPow n).indepNum : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos n hn))
      have hmn : ((H.strongPow m).indepNum : ℝ) * ((H.strongPow n).indepNum : ℝ) ≤
          ((H.strongPow (m + n)).indepNum : ℝ) := by
        exact_mod_cast H.indepNum_strongPow_mul_le hk m n
      have hlog := Real.log_le_log (mul_pos hm0 hn0) hmn
      rw [Real.log_mul hm0.ne' hn0.ne'] at hlog
      dsimp only [a]
      linarith
    have ha_bdd : ∀ n : ℕ, 1 ≤ n →
        -Real.log (Fintype.card V : ℝ) * (n : ℝ) ≤ a n ∧ a n ≤ 0 * (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < ((H.strongPow n).indepNum : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos n hn))
      have h1 : (1 : ℝ) ≤ ((H.strongPow n).indepNum : ℝ) := Nat.one_le_cast.mpr (hpos n hn)
      have hle : ((H.strongPow n).indepNum : ℝ) ≤ (Fintype.card V : ℝ) ^ n := by
        exact_mod_cast (H.strongPow n).indepNum_le_card.trans (by simp)
      refine ⟨?_, ?_⟩
      · have hlog := Real.log_le_log hn_pos hle
        rw [Real.log_pow] at hlog
        dsimp only [a]
        linarith
      · have hlog := Real.log_nonneg h1
        dsimp only [a]
        linarith
    obtain ⟨L, -, hL_tendsto⟩ := Subadditive.tendsto_div_of_pos_of_bdd ha_sub ha_bdd
    have hexp_tendsto :
        Tendsto (fun n : ℕ ↦ Real.exp (-a n / (n : ℝ))) atTop (𝓝 (Real.exp (-L))) := by
      have hneg : Tendsto (fun n : ℕ ↦ -a n / (n : ℝ)) atTop (𝓝 (-L)) := by
        simpa only [neg_div] using hL_tendsto.neg
      exact (Real.continuous_exp.tendsto (-L)).comp hneg
    have hcongr :
        (fun n : ℕ ↦ Real.exp (-a n / (n : ℝ))) =ᶠ[atTop]
          (fun n : ℕ ↦ ((H.strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < ((H.strongPow n).indepNum : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos n hn))
      dsimp only [a]
      rw [neg_neg, Real.rpow_def_of_pos hn_pos, div_eq_mul_one_div]
    have hrpow_tendsto := hexp_tendsto.congr' hcongr
    have hL_eq : Real.exp (-L) = H.shannonCapacity := by
      refine le_antisymm ?_ ?_
      · exact le_of_tendsto hrpow_tendsto
          ((eventually_ge_atTop 1).mono fun n hn ↦
            H.rpow_indepNum_strongPow_le_shannonCapacity hn)
      · rw [DirectedHypergraph.shannonCapacity_def]
        have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
        refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
        have hn_pos_nat : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
        have hmul_atTop : Tendsto (fun m : ℕ ↦ m * n) atTop atTop :=
          tendsto_id.atTop_mul_const' hn_pos_nat
        have hsubseq : Tendsto (fun m : ℕ ↦ a (m * n) / ((m * n : ℕ) : ℝ)) atTop (𝓝 L) :=
          hL_tendsto.comp hmul_atTop
        have hL_le : L ≤ a n / (n : ℝ) := by
          refine le_of_tendsto hsubseq ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
          have hmn : a (m * n) ≤ (m : ℝ) * a n := ha_sub.apply_mul_le hm hn
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [Nat.cast_mul, div_le_iff₀ (mul_pos hm_pos hn_pos)]
          calc
            a (m * n) ≤ (m : ℝ) * a n := hmn
            _ = a n / (n : ℝ) * ((m : ℝ) * (n : ℝ)) := by field_simp
        have hn_pos : (0 : ℝ) < ((H.strongPow n).indepNum : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos n hn))
        have h_eq : ((H.strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ)) = Real.exp (-a n / (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos]
          congr 1
          dsimp only [a]
          ring
        rw [h_eq]
        exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    exact hL_eq ▸ hrpow_tendsto

/-- Isomorphic directed `k`-uniform hypergraphs have equal Shannon capacities. -/
theorem DirectedHypergraph.Iso.shannonCapacity_eq {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) :
    G.shannonCapacity = H.shannonCapacity := by
  have hpow : ∀ n : ℕ, (G.strongPow n).indepNum = (H.strongPow n).indepNum := fun n ↦ by
    refine DirectedHypergraph.Iso.indepNum_eq
      { toEquiv := Equiv.arrowCongr (Equiv.refl (Fin n)) φ.toEquiv
        mem_edges_iff := fun x ↦ ?_ }
    simp only [mem_strongPow_edges_iff, mem_adjSupport_iff]
    refine and_congr (forall_congr' fun j ↦ ?_) (exists_congr fun j ↦ ?_)
    · refine or_congr (φ.mem_edges_iff (fun i ↦ x i j)) ?_
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨φ.toEquiv.symm w, ?_⟩
        ext i
        exact φ.toEquiv.injective (by simpa using congr_fun hw i)
      · rintro ⟨v, hv⟩
        refine ⟨φ.toEquiv v, ?_⟩
        ext i
        simpa using congr_arg φ.toEquiv (congr_fun hv i)
    · exact φ.mem_edges_iff (fun i ↦ x i j)
  simp only [shannonCapacity_def, hpow]

end Papers.arxiv_2111_08262
