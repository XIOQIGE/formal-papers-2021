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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2111_08262.CombDegeneration
public import Papers.arxiv_2111_08262.CornerDefs

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Acyclic Set Method and Bidamon–Meyniel Characterization

This module formalizes Section 2.4 (`\label{sec:acyclic}`, L1653–1754) of Christandl, Fawzi, Ta,
and Zuiddam (`arXiv:2111.08262v1`): the associated directed graph `G_H` and induced subhypergraph
`H[A]`, acyclic sets (`DirectedHypergraph.IsAcyclicSet`), Lemma 30 constructing a combinatorial
degeneration from any acyclic set, Theorem 29 (`\Theta(H) \ge |A|`), the `\mathbb{F}_2` corner
lower bound `\Theta(H_{\cor,\mathbb{F}_2}) \ge 3`, and Theorem 31 (the `k = 2` Bidamon–Meyniel
characterization `\Theta(G) = |V|` iff `G` is acyclic iff `\Psi \unrhd \Phi`).

## Main declarations

* `Papers.arxiv_2111_08262.DirectedHypergraph.assocDigraph`,
  `Papers.arxiv_2111_08262.DirectedHypergraph.induce`,
  `Papers.arxiv_2111_08262.DirectedHypergraph.IsAcyclicSet`: Definition 28 (`G_H`, `H[A]`, and
  acyclic sets), plus `digraphToHypergraph` for `k = 2`.
* `Papers.arxiv_2111_08262.isCombDegeneration_of_isAcyclicSet`: Lemma 30
  (`\label{Lem:Acyclicset_degeneration}`).
* `Papers.arxiv_2111_08262.shannonCapacity_ge_of_isAcyclicSet`: Theorem 29
  (`\label{thm:lowerbound_acyclic}`).
* `Papers.arxiv_2111_08262.three_le_shannonCapacity_cornerHypergraph_zmod2`: Section 2.4
  application (`\Theta(H_{\cor,\mathbb{F}_2}) \ge 3`).
* `Papers.arxiv_2111_08262.shannonCapacity_eq_card_iff_isCombDegeneration`,
  `Papers.arxiv_2111_08262.shannonCapacity_eq_card_iff_isAcyclic`,
  `Papers.arxiv_2111_08262.tfae_shannonCapacity_eq_card_combDegen_isAcyclic`: Theorem 31 and
  self-contained Bidamon–Meyniel rank-bound proof.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 2.4 (`\label{sec:acyclic}`, L1653–1754):
  Definition 28 (L1661–1675), L1680 (`IsIndepSet.isAcyclicSet`), Theorem 29
  (`\label{thm:lowerbound_acyclic}`, L1683–1686), Lemma 30 (`\label{Lem:Acyclicset_degeneration}`,
  L1690–1706), L1740–1745 (`three_le_shannonCapacity_cornerHypergraph_zmod2`), and Theorem 31
  (L1749–1754).
-/

public section

namespace Papers.arxiv_2111_08262

/-! ### Definition 28: Associated digraph, induced subhypergraph, and acyclic sets -/

/-- The directed graph `G_H` associated to a directed `k`-uniform hypergraph `H` (`k \ge 2`),
whose arcs `(a_1, a_2)` are projections of hyperedges `(a_1, a_2, ..., a_k) \in H.edges`. -/
def DirectedHypergraph.assocDigraph {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    Digraph V where
  Adj a₁ a₂ :=
    ∃ e ∈ H.edges, ∃ (h0 : 0 < k) (h1 : 1 < k), e ⟨0, h0⟩ = a₁ ∧ e ⟨1, h1⟩ = a₂

lemma DirectedHypergraph.assocDigraph_def {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) :
    H.assocDigraph = ⟨fun a₁ a₂ ↦
      ∃ e ∈ H.edges, ∃ (h0 : 0 < k) (h1 : 1 < k), e ⟨0, h0⟩ = a₁ ∧ e ⟨1, h1⟩ = a₂⟩ := by
  rfl

@[simp]
lemma DirectedHypergraph.assocDigraph_adj {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    (a₁ a₂ : V) :
    H.assocDigraph.Adj a₁ a₂ ↔
      ∃ e ∈ H.edges, ∃ (h0 : 0 < k) (h1 : 1 < k), e ⟨0, h0⟩ = a₁ ∧ e ⟨1, h1⟩ = a₂ := by
  rfl

lemma DirectedHypergraph.assocDigraph_adj_iff {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    (H : DirectedHypergraph k V) {a₁ a₂ : V} :
    H.assocDigraph.Adj a₁ a₂ ↔
      ∃ e ∈ H.edges, e ⟨0, by omega⟩ = a₁ ∧ e ⟨1, by omega⟩ = a₂ := by
  rw [assocDigraph_adj]
  exact ⟨fun ⟨e, he, _, _, h0, h1⟩ ↦ ⟨e, he, h0, h1⟩,
    fun ⟨e, he, h0, h1⟩ ↦ ⟨e, he, by omega, by omega, h0, h1⟩⟩

lemma DirectedHypergraph.assocDigraph_two_adj_iff {V : Type*} (G : DirectedHypergraph 2 V)
    {a₁ a₂ : V} :
    G.assocDigraph.Adj a₁ a₂ ↔ ![a₁, a₂] ∈ G.edges := by
  rw [assocDigraph_adj_iff (by decide)]
  constructor
  · rintro ⟨e, he, h0, h1⟩
    have heq : ![a₁, a₂] = e := by
      ext i
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    exact heq ▸ he
  · exact fun h ↦ ⟨![a₁, a₂], h, rfl, rfl⟩

/-- View any `Digraph V` as a directed `2`-uniform hypergraph. -/
def digraphToHypergraph {V : Type*} (D : Digraph V) : DirectedHypergraph 2 V where
  edges := {e | D.Adj (e 0) (e 1)}

lemma digraphToHypergraph_edges {V : Type*} (D : Digraph V) :
    (digraphToHypergraph D).edges = {e | D.Adj (e 0) (e 1)} := by
  rfl

@[simp]
lemma mem_digraphToHypergraph_edges_iff {V : Type*} {D : Digraph V} {e : Fin 2 → V} :
    e ∈ (digraphToHypergraph D).edges ↔ D.Adj (e 0) (e 1) := by
  rfl

@[simp]
lemma assocDigraph_digraphToHypergraph {V : Type*} (D : Digraph V) :
    (digraphToHypergraph D).assocDigraph = D := by
  ext u v
  rw [DirectedHypergraph.assocDigraph_two_adj_iff, mem_digraphToHypergraph_edges_iff]
  simp

@[simp]
lemma digraphToHypergraph_assocDigraph {V : Type*} (G : DirectedHypergraph 2 V) :
    digraphToHypergraph G.assocDigraph = G := by
  ext e
  simp only [mem_digraphToHypergraph_edges_iff, DirectedHypergraph.assocDigraph_two_adj_iff]
  have he : ![e 0, e 1] = e := by
    ext i
    fin_cases i <;> rfl
  rw [he]

lemma isLoopless_digraphToHypergraph_iff {V : Type*} {D : Digraph V} :
    (digraphToHypergraph D).IsLoopless ↔ D.IsLoopless := by
  simp [DirectedHypergraph.isLoopless_iff, Digraph.isLoopless_iff]

lemma isLoopless_assocDigraph_iff {V : Type*} {G : DirectedHypergraph 2 V} :
    G.assocDigraph.IsLoopless ↔ G.IsLoopless := by
  rw [← isLoopless_digraphToHypergraph_iff, digraphToHypergraph_assocDigraph]

/-- The induced subhypergraph `H[A]` on `A \subseteq V` (Definition 28, L1665). -/
def DirectedHypergraph.induce {k : ℕ} {V : Type*} (H : DirectedHypergraph k V) (A : Set V) :
    DirectedHypergraph k A where
  edges := {e | (fun i ↦ (e i).1) ∈ H.edges}

lemma DirectedHypergraph.induce_edges {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    (A : Set V) :
    (H.induce A).edges = {e | (fun i ↦ (e i).1) ∈ H.edges} := by
  rfl

@[simp]
lemma DirectedHypergraph.mem_induce_edges_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    {A : Set V} {e : Fin k → A} :
    e ∈ (H.induce A).edges ↔ (fun i ↦ (e i).1) ∈ H.edges := by
  rfl

lemma DirectedHypergraph.assocDigraph_induce_le {k : ℕ} {V : Type*}
    (H : DirectedHypergraph k V) (A : Set V) :
    (H.induce A).assocDigraph ≤ H.assocDigraph.induce A := by
  rintro a b ⟨e, he, h0, h1, ha, hb⟩
  rw [Digraph.induce_adj]
  exact ⟨fun i ↦ (e i).1, he, h0, h1, congr_arg Subtype.val ha, congr_arg Subtype.val hb⟩

lemma DirectedHypergraph.assocDigraph_induce_two {V : Type*} (G : DirectedHypergraph 2 V)
    (A : Set V) :
    (G.induce A).assocDigraph = G.assocDigraph.induce A := by
  ext a b
  rw [assocDigraph_two_adj_iff, mem_induce_edges_iff, Digraph.induce_adj,
    assocDigraph_two_adj_iff]
  have heq : (fun i : Fin 2 ↦ ((![a, b] i : A) : V)) = ![a.1, b.1] := by
    ext i
    fin_cases i <;> rfl
  rw [heq]

/-- A subset `A \subseteq V` is an acyclic set of `H` if `G_{H[A]}` is a directed acyclic graph
(Definition 28, L1674). -/
def DirectedHypergraph.IsAcyclicSet {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    (A : Set V) : Prop :=
  (H.induce A).assocDigraph.IsAcyclic

lemma DirectedHypergraph.isAcyclicSet_def {k : ℕ} {V : Type*} (H : DirectedHypergraph k V)
    (A : Set V) :
    H.IsAcyclicSet A = (H.induce A).assocDigraph.IsAcyclic := by
  rfl

@[simp]
lemma DirectedHypergraph.isAcyclicSet_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    {A : Set V} :
    H.IsAcyclicSet A ↔ (H.induce A).assocDigraph.IsAcyclic := by
  rfl

lemma DirectedHypergraph.isAcyclicSet_univ_iff {k : ℕ} {V : Type*} {H : DirectedHypergraph k V} :
    H.IsAcyclicSet Set.univ ↔ H.assocDigraph.IsAcyclic := by
  let iso : (H.induce Set.univ).assocDigraph.Iso H.assocDigraph :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := by
        intro a b
        constructor
        · rintro ⟨e, he, h0, h1, ha, hb⟩
          exact ⟨fun i ↦ ⟨e i, trivial⟩, he, h0, h1, Subtype.ext ha, Subtype.ext hb⟩
        · rintro ⟨e, he, h0, h1, ha, hb⟩
          exact ⟨fun i ↦ (e i).1, he, h0, h1,
            congr_arg Subtype.val ha, congr_arg Subtype.val hb⟩ }
  exact Digraph.Iso.isAcyclic_iff iso

/-- When `k \ge 2`, an acyclic set `A` cannot contain a vertex `a` with constant self-loop
`(a, ..., a) \in H.edges`. -/
theorem DirectedHypergraph.IsAcyclicSet.not_const_mem_edges {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    {H : DirectedHypergraph k V} {A : Set V} (hA : H.IsAcyclicSet A) {a : V} (ha : a ∈ A) :
    (fun _ : Fin k ↦ a) ∉ H.edges := by
  intro hloop
  have hadj : (H.induce A).assocDigraph.Adj ⟨a, ha⟩ ⟨a, ha⟩ := by
    rw [assocDigraph_adj_iff hk]
    exact ⟨fun _ ↦ ⟨a, ha⟩, hloop, rfl, rfl⟩
  exact hA.isLoopless ⟨a, ha⟩ hadj

/-- Every independent set of `H` is an acyclic set (L1680). -/
theorem DirectedHypergraph.IsIndepSet.isAcyclicSet {k : ℕ} {V : Type*}
    {H : DirectedHypergraph k V} {A : Set V} (hA : H.IsIndepSet A) : H.IsAcyclicSet A := by
  rw [isAcyclicSet_iff]
  rw [DirectedHypergraph.isIndepSet_iff] at hA
  have hbot : (H.induce A).assocDigraph = ⊥ := by
    ext a b
    simp only [assocDigraph_adj, mem_induce_edges_iff, Digraph.bot_adj, iff_false]
    rintro ⟨e, he, _, _, _, _⟩
    obtain ⟨i, hi⟩ := hA (fun i ↦ (e i).1) he
    exact hi (e i).2
  rw [hbot]
  exact Digraph.isAcyclic_bot

/-- Acyclic sets are downward closed under subset inclusion. -/
theorem DirectedHypergraph.IsAcyclicSet.anti {k : ℕ} {V : Type*} {H : DirectedHypergraph k V}
    {A B : Set V} (hBA : B ⊆ A) (hA : H.IsAcyclicSet A) : H.IsAcyclicSet B := by
  let f : ↥B → ↥A := fun x ↦ ⟨x.1, hBA x.2⟩
  let hom : (H.induce B).assocDigraph.Hom (H.induce A).assocDigraph :=
    { toFun := f
      map_rel' := by
        rintro a b ⟨e, he, h0, h1, ha, hb⟩
        exact ⟨fun i ↦ f (e i), he, h0, h1, congr_arg f ha, congr_arg f hb⟩ }
  exact hom.isAcyclic_of_codomain hA

/-! ### Lemma 30 and Theorem 29: Acyclic set degeneration and capacity lower bound -/

/-- Lemma 30 (`\label{Lem:Acyclicset_degeneration}`, L1690–1706): if `2 \le k` and `A` is a finite
acyclic set of `H`, then `H.adjSupport \unrhd diagTuples k A`. -/
theorem isCombDegeneration_of_isAcyclicSet {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    (H : DirectedHypergraph k V) {A : Finset V} (hA : H.IsAcyclicSet (A : Set V)) :
    IsCombDegeneration H.adjSupport (diagTuples k (A : Set V)) := by
  classical
  have hsub : diagTuples k (A : Set V) ⊆ H.adjSupport := by
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_diagTuples_iff.mp he
    exact (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨a, rfl⟩)
  have hcard : Fintype.card ↥(A : Set V) = A.card := Fintype.card_coe A
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hA
  let σ' : ↥(A : Set V) ≃ Fin A.card := σ.trans (finCongr hcard)
  have hσ' : ∀ ⦃u v : ↥(A : Set V)⦄, (H.induce (A : Set V)).assocDigraph.Adj u v →
      σ' u < σ' v := fun u v huv ↦ by
    simpa [σ'] using hσ huv
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i1 ≠ i0 := Fin.ne_of_val_ne (by simp [i0, i1])
  let M : ℤ := (A.card : ℤ) + 1
  let u : Fin k → V → ℤ := fun i x ↦
    if hx : x ∈ A then
      if i.1 = 0 then -(σ' ⟨x, hx⟩ : ℤ)
      else if i.1 = 1 then (σ' ⟨x, hx⟩ : ℤ)
      else 0
    else M
  have hsum_mem : ∀ x : Fin k → V, (∀ i : Fin k, x i ∈ A) →
      ∑ i : Fin k, u i (x i) =
        u i0 (x i0) + u i1 (x i1) := by
    intro x hxA
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ u i (x i)) (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) (fun i ↦ u i (x i))
        (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, u i (x i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      simp [u, hxA i, hne0, hne1]
    rw [hrest, add_zero]
  rw [isCombDegeneration_iff]
  refine ⟨hsub, u, ?_, ?_⟩
  · rintro e ⟨heΨ, heΦ⟩
    rcases (DirectedHypergraph.mem_adjSupport_iff).mp heΨ with heE | ⟨v, rfl⟩
    · by_cases hall : ∀ i : Fin k, e i ∈ A
      · have he_ind : (fun i ↦ (⟨e i, hall i⟩ : ↥(A : Set V))) ∈ (H.induce (A : Set V)).edges :=
          heE
        have hadj : (H.induce (A : Set V)).assocDigraph.Adj ⟨e i0, hall i0⟩ ⟨e i1, hall i1⟩ := by
          rw [DirectedHypergraph.assocDigraph_adj_iff hk]
          exact ⟨fun i ↦ ⟨e i, hall i⟩, he_ind, rfl, rfl⟩
        have hlt : (σ' ⟨e i0, hall i0⟩ : ℤ) < (σ' ⟨e i1, hall i1⟩ : ℤ) :=
          Int.ofNat_lt.mpr (hσ' hadj)
        rw [hsum_mem e hall]
        have hu0 : u i0 (e i0) = -(σ' ⟨e i0, hall i0⟩ : ℤ) := by simp [u, i0, hall i0]
        have hu1 : u i1 (e i1) = (σ' ⟨e i1, hall i1⟩ : ℤ) := by simp [u, i1, hall i1]
        rw [hu0, hu1]
        omega
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hu_j0 : u j₀ (e j₀) = M := by simp [u, hj₀]
        have hu_i0_ge : -(A.card : ℤ) + 1 ≤ u i0 (e i0) := by
          by_cases h0 : e i0 ∈ A
          · have hlt : (σ' ⟨e i0, h0⟩ : ℕ) < A.card := (σ' ⟨e i0, h0⟩).isLt
            simp only [u, i0, h0, ↓reduceDIte, ↓reduceIte]
            omega
          · simp only [u, h0, ↓reduceDIte, M]
            omega
        have hu_ge_zero : ∀ i : Fin k, i ≠ i0 → 0 ≤ u i (e i) := by
          intro i hi
          have hne0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          by_cases hmem : e i ∈ A
          · simp only [u, hmem, ↓reduceDIte, hne0, ↓reduceIte]
            split_ifs <;> omega
          · simp only [u, hmem, ↓reduceDIte, M]
            omega
        by_cases hj0_eq : j₀ = i0
        · subst hj0_eq
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ u i (e i)) (Finset.mem_univ i0), hu_j0]
          have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i0, u i (e i) :=
            Finset.sum_nonneg fun i hi ↦ hu_ge_zero i (Finset.mem_erase.mp hi).1
          dsimp only [M]
          omega
        · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ u i (e i)) (Finset.mem_univ j₀),
            ← Finset.add_sum_erase (Finset.univ.erase j₀) (fun i ↦ u i (e i))
              (Finset.mem_erase.mpr ⟨Ne.symm hj0_eq, Finset.mem_univ i0⟩),
            hu_j0]
          have hsum_nonneg : 0 ≤ ∑ i ∈ (Finset.univ.erase j₀).erase i0, u i (e i) :=
            Finset.sum_nonneg fun i hi ↦ hu_ge_zero i (Finset.mem_erase.mp hi).1
          dsimp only [M]
          omega
    · have hvA : v ∉ A := fun hv ↦ heΦ (mem_diagTuples_iff.mpr ⟨v, hv, rfl⟩)
      have hterm : ∀ i : Fin k, u i v = M := fun i ↦ by simp [u, hvA]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
      nlinarith
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_diagTuples_iff.mp he
    have ha' : a ∈ A := Finset.mem_coe.mp ha
    rw [hsum_mem (fun _ ↦ a) (fun _ ↦ ha')]
    have hu0 : u i0 a = -(σ' ⟨a, ha'⟩ : ℤ) := by simp [u, i0, ha']
    have hu1 : u i1 a = (σ' ⟨a, ha'⟩ : ℤ) := by simp [u, i1, ha']
    rw [hu0, hu1]
    omega

/-- Consequence of Lemma 30 for `\beta(H)`: every finite acyclic set `A` satisfies
`|A| \le \beta(H)`. -/
theorem card_le_combDegenNum_of_isAcyclicSet {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) {A : Finset V} (hA : H.IsAcyclicSet (A : Set V)) :
    A.card ≤ combDegenNum H :=
  card_le_combDegenNum (isCombDegeneration_of_isAcyclicSet hk H hA)

/-- Theorem 29 (`\label{thm:lowerbound_acyclic}`, L1683–1686): if `2 \le k` and `A` is an acyclic
set of a finite directed `k`-uniform hypergraph `H`, then `\Theta(H) \ge |A|`. -/
theorem shannonCapacity_ge_of_isAcyclicSet {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) {A : Finset V} (hA : H.IsAcyclicSet (A : Set V)) :
    (A.card : ℝ) ≤ H.shannonCapacity :=
  shannonCapacity_ge_of_combDegeneration H
    (fun _ ha ↦ hA.not_const_mem_edges hk ha)
    (isCombDegeneration_of_isAcyclicSet hk H hA)

/-! ### Application to `H_{\cor, \mathbb{F}_2}` (L1740–1745) -/

/-- The `3`-element acyclic set `{0, 1, 2}` of `f2CornerHypergraphFin4` (L1744). -/
def f2AcyclicSet : Finset (Fin 4) := {0, 1, 2}

@[simp]
lemma card_f2AcyclicSet : f2AcyclicSet.card = 3 := by
  decide

/-- Direct verification that `{0, 1, 2}` is an acyclic set of `f2CornerHypergraphFin4` (L1744). -/
theorem isAcyclicSet_f2AcyclicSet :
    f2CornerHypergraphFin4.IsAcyclicSet (f2AcyclicSet : Set (Fin 4)) := by
  rw [DirectedHypergraph.isAcyclicSet_iff, Digraph.isAcyclic_iff]
  have hadj_lt : ∀ {u v : ↥(f2AcyclicSet : Set (Fin 4))},
      (f2CornerHypergraphFin4.induce (f2AcyclicSet : Set (Fin 4))).assocDigraph.Adj u v →
        u.1.1 < v.1.1 := by
    intro u v huv
    rw [DirectedHypergraph.assocDigraph_adj] at huv
    obtain ⟨e, he, _, _, h0, h1⟩ := huv
    rw [DirectedHypergraph.mem_induce_edges_iff, mem_f2CornerHypergraphFin4_edges_iff] at he
    have he2 : (e 2).1 ∈ f2AcyclicSet := (e 2).2
    have he0 : (e 0).1 ∈ f2AcyclicSet := (e 0).2
    have he1 : (e 1).1 ∈ f2AcyclicSet := (e 1).2
    have hu0 : (e 0).1 = u.1 := congr_arg Subtype.val h0
    have hv1 : (e 1).1 = v.1 := congr_arg Subtype.val h1
    rw [← hu0, ← hv1]
    rcases he with he | he | he | he
    · have h0' : (e 0).1 = 0 := congr_fun he 0
      have h1' : (e 1).1 = 2 := congr_fun he 1
      rw [h0', h1']
      decide
    · have h1' : (e 1).1 = 3 := congr_fun he 1
      exact False.elim (by rw [h1'] at he1; revert he1; decide)
    · have h2' : (e 2).1 = 3 := congr_fun he 2
      exact False.elim (by rw [h2'] at he2; revert he2; decide)
    · have h0' : (e 0).1 = 3 := congr_fun he 0
      exact False.elim (by rw [h0'] at he0; revert he0; decide)
  have htrans : ∀ {u v : ↥(f2AcyclicSet : Set (Fin 4))},
      Relation.TransGen
        (f2CornerHypergraphFin4.induce (f2AcyclicSet : Set (Fin 4))).assocDigraph.Adj u v →
        u.1.1 < v.1.1 := by
    intro u v h
    induction h with
    | single huv => exact hadj_lt huv
    | tail _ hxy ih => exact ih.trans (hadj_lt hxy)
  exact fun v hv ↦ lt_irrefl v.1.1 (htrans hv)

/-- Section 2.4 application (L1740–1745): `\Theta(H_{\cor, \mathbb{F}_2}) \ge 3` via
`f2AcyclicSet`. -/
theorem three_le_shannonCapacity_f2CornerHypergraphFin4 :
    (3 : ℝ) ≤ f2CornerHypergraphFin4.shannonCapacity := by
  have h := shannonCapacity_ge_of_isAcyclicSet (by decide) f2CornerHypergraphFin4
    isAcyclicSet_f2AcyclicSet
  simpa using h

/-- Section 2.4 application (L1740–1745): `\Theta(H_{\cor, \mathbb{F}_2}) \ge 3`. -/
theorem three_le_shannonCapacity_cornerHypergraph_zmod2 :
    (3 : ℝ) ≤ (cornerHypergraph (ZMod 2)).shannonCapacity := by
  rw [cornerHypergraphZModTwoIso.shannonCapacity_eq]
  exact three_le_shannonCapacity_f2CornerHypergraphFin4

/-! ### Theorem 31: Bidamon–Meyniel characterization for `k = 2` (L1749–1754) -/

private lemma exists_inj_cycle_of_not_isAcyclic {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) (hnot : ¬ D.IsAcyclic) :
    ∃ (L : ℕ) (v : Fin L → V), 2 ≤ L ∧ Function.Injective v ∧
      ∀ i : Fin L, D.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩) := by
  rw [Digraph.isAcyclic_iff_not_exists_isCycle] at hnot
  push Not at hnot
  obtain ⟨s, c, hc⟩ := hnot
  rcases (TauCeti.ArrowWalk.isCycle_def c).mp hc with ⟨hlen, hnodup⟩
  have hlen2 : 2 ≤ c.length := by
    cases c with
    | nil => simp at hlen
    | @cons u _ p e =>
      cases p with
      | nil => exact False.elim (hloop s e.down)
      | cons _ _ => simp [TauCeti.ArrowWalk.length]
  let l : List V := c.vertices.tail
  have hverts : c.vertices = s :: l := by
    simpa [l] using (TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows c).trans
      (by rw [TauCeti.ArrowWalk.map_target_arrows c])
  have hl_len : l.length = c.length := by
    simp [l, ← TauCeti.ArrowWalk.map_target_arrows c]
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : l[l.length - 1] = s := by
    have hgetLast := c.vertices_getLast?
    rw [hverts, List.getLast?_cons_of_ne_nil hl_ne, List.getLast?_eq_some_getLast hl_ne,
      Option.some_inj, List.getLast_eq_getElem] at hgetLast
    exact hgetLast
  have hchain : (s :: l).IsChain D.Adj := hverts ▸ D.isChain_vertices c
  have hchain_get := (List.isChain_iff_getElem).mp hchain
  let v : Fin l.length → V := fun i ↦ l[i.1]
  refine ⟨l.length, v, by omega, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (congr_arg Fin.val (List.nodup_iff_injective_getElem.mp hnodup hij))
  · intro i
    by_cases hi : i.1 + 1 < l.length
    · have hmod : (i.1 + 1) % l.length = i.1 + 1 := Nat.mod_eq_of_lt hi
      have hstep := hchain_get (i.1 + 1) (by simp; omega)
      simpa [v, hmod] using hstep
    · have hi_eq : i.1 = l.length - 1 := by omega
      have hmod : (i.1 + 1) % l.length = 0 := by
        have heq : i.1 + 1 = l.length := by omega
        rw [heq, Nat.mod_self]
      have hstep := hchain_get 0 (by simp; omega)
      have hvi : v i = s := by
        simp [v, hi_eq, hlast]
      have hvi1 : v ⟨(i.1 + 1) % l.length, Nat.mod_lt _ (Fin.pos i)⟩ = l[0] := by
        simp [v, hmod]
      rw [hvi, hvi1]
      exact hstep

private lemma matrix_rank_le_sub_one_of_not_isAcyclic {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hnot : ¬ D.IsAcyclic) :
    ∃ M : Matrix V V ℚ,
      (∀ u : V, M u u = 1) ∧
      (∀ u w : V, M u w ≠ 0 → u = w ∨ D.Adj u w) ∧
      M.rank ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨L, v, hL2, hinj, hadj⟩ := exists_inj_cycle_of_not_isAcyclic hloop hnot
  have hLpos : 0 < L := by omega
  have : NeZero L := ⟨by omega⟩
  let M : Matrix V V ℚ := fun u w ↦
    (if u = w then (1 : ℚ) else 0) -
      if ∃ k : Fin L, u = v k ∧ w = v (k + 1) then (1 : ℚ) else 0
  have hdiag : ∀ u : V, M u u = 1 := by
    intro u
    have hno : ¬ ∃ k : Fin L, u = v k ∧ u = v (k + 1) := by
      rintro ⟨k, hk1, hk2⟩
      have hkeq : k = k + 1 := hinj (hk1.symm.trans hk2)
      have h10 : (1 : Fin L) = 0 := by
        have := congr_arg (· - k) hkeq
        simpa using this.symm
      have hval := congr_arg Fin.val h10
      have h1lt : 1 < L := by omega
      simp [Nat.mod_eq_of_lt h1lt] at hval
    simp [M, hno]
  have hsupp : ∀ u w : V, M u w ≠ 0 → u = w ∨ D.Adj u w := by
    intro u w hne
    by_cases heq : u = w
    · exact Or.inl heq
    · right
      have hex : ∃ k : Fin L, u = v k ∧ w = v (k + 1) := by
        by_contra hno
        simp [M, heq, hno] at hne
      rcases hex with ⟨k, rfl, rfl⟩
      have hstep : (k + 1) = ⟨(k.1 + 1) % L, Nat.mod_lt _ hLpos⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)]
      rw [hstep]
      exact hadj k
  let c : V → ℚ := fun u ↦ if ∃ i : Fin L, v i = u then 1 else 0
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hv0 := congr_fun hc0 (v ⟨0, hLpos⟩)
    simp [c] at hv0
  have hc_ker : c ∈ LinearMap.ker M.transpose.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext w
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply]
    have hrestrict : (∑ u : V, M u w * c u) = ∑ u ∈ Finset.univ.image v, M u w := by
      rw [← Finset.sum_filter_ne_zero (s := Finset.univ) (f := fun u ↦ M u w * c u)]
      have hsub : Finset.univ.filter (fun u : V ↦ M u w * c u ≠ 0) ⊆ Finset.univ.image v := by
        intro u hu
        have hmul := (Finset.mem_filter.mp hu).2
        have hcu : c u ≠ 0 := fun hz ↦ hmul (by simp [hz])
        have hex : ∃ i : Fin L, v i = u := by
          by_contra hno
          simp [c, hno] at hcu
        obtain ⟨i, rfl⟩ := hex
        exact Finset.mem_image_of_mem v (Finset.mem_univ i)
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        have hex : ∃ k : Fin L, v k = v i := ⟨i, rfl⟩
        simp [c, hex]
      · intro u _ hnot
        by_contra hne0
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne0⟩)
    rw [hrestrict, Finset.sum_image fun a _ b _ hab ↦ hinj hab]
    have hsplit : ∑ i : Fin L, M (v i) w =
        (∑ i : Fin L, if v i = w then (1 : ℚ) else 0) -
          ∑ i : Fin L, if v (i + 1) = w then (1 : ℚ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [M]
      have heq_iff : (∃ k : Fin L, v i = v k ∧ w = v (k + 1)) ↔ v (i + 1) = w := by
        constructor
        · rintro ⟨k, hik, hwk⟩
          have hki : i = k := hinj hik
          subst hki
          exact hwk.symm
        · intro hwi
          exact ⟨i, rfl, hwi.symm⟩
      simp [heq_iff]
    rw [hsplit]
    have hshift : (∑ i : Fin L, if v (i + 1) = w then (1 : ℚ) else 0) =
        ∑ i : Fin L, if v i = w then (1 : ℚ) else 0 := by
      exact Equiv.sum_comp (Equiv.addRight (1 : Fin L)) fun i ↦
        if v i = w then (1 : ℚ) else 0
    rw [hshift, sub_self]
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker M.transpose.mulVecLin) := by
    by_contra h0
    have hbot : LinearMap.ker M.transpose.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    rw [hbot] at hc_ker
    exact hc_ne (by simpa using hc_ker)
  have hrn := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrank_t : M.transpose.rank ≤ Fintype.card V - 1 := by
    rw [Matrix.rank]
    omega
  exact ⟨M, hdiag, hsupp, by simpa using hrank_t⟩

private lemma card_indep_strongPow_le_card_sub_one_pow_of_not_isAcyclic {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hnot : ¬ D.IsAcyclic) (n : ℕ)
    (S : Finset (Fin n → V))
    (hS : ((digraphToHypergraph D).strongPow n).IsIndepSet (S : Set (Fin n → V))) :
    S.card ≤ (Fintype.card V - 1) ^ n := by
  classical
  obtain ⟨M, hdiag, hsupp, hrank_le⟩ := matrix_rank_le_sub_one_of_not_isAcyclic hloop hnot
  set r : ℕ := M.rank
  let W := LinearMap.range M.mulVecLin
  have hdim : Module.finrank ℚ W = r := rfl
  let b : Module.Basis (Fin r) ℚ W :=
    (Module.finBasis ℚ W).reindex (Fintype.equivFinOfCardEq (by simp [hdim]))
  let P : Matrix V (Fin r) ℚ := fun u a ↦ (b a).1 u
  let Q : Matrix (Fin r) V ℚ := fun a v ↦
    b.repr ⟨M.mulVec (Pi.single v 1), ⟨Pi.single v 1, rfl⟩⟩ a
  have hPQ : P * Q = M := by
    ext u v
    rw [Matrix.mul_apply]
    have hcol : M u v = M.mulVec (Pi.single v 1) u := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrepr := congr_fun (congr_arg Subtype.val
      (b.sum_repr ⟨M.mulVec (Pi.single v 1), ⟨Pi.single v 1, rfl⟩⟩)) u
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hrepr
    rw [hcol, ← hrepr]
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  let Pn : Matrix S (Fin n → Fin r) ℚ := fun x f ↦ ∏ j : Fin n, P (x.1 j) (f j)
  let Qn : Matrix (Fin n → Fin r) S ℚ := fun f y ↦ ∏ j : Fin n, Q (f j) (y.1 j)
  have hPnQn : Pn * Qn = (1 : Matrix S S ℚ) := by
    ext x y
    rw [Matrix.mul_apply]
    have hswap : (∑ f : Fin n → Fin r, Pn x f * Qn f y) =
        ∑ f : Fin n → Fin r, ∏ j : Fin n, P (x.1 j) (f j) * Q (f j) (y.1 j) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      dsimp only [Pn, Qn]
      rw [← Finset.prod_mul_distrib]
    have hps := Fintype.prod_sum (fun (j : Fin n) (a : Fin r) ↦ P (x.1 j) a * Q a (y.1 j))
    rw [hswap, ← hps]
    have hprod_eq : (∏ j : Fin n, ∑ a : Fin r, P (x.1 j) a * Q a (y.1 j)) =
        ∏ j : Fin n, M (x.1 j) (y.1 j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have := congr_fun (congr_fun hPQ (x.1 j)) (y.1 j)
      simpa [Matrix.mul_apply] using this
    rw [hprod_eq]
    by_cases hxy : x = y
    · subst hxy
      simp [hdiag]
    · have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have hex_zero : ∃ j : Fin n, M (x.1 j) (y.1 j) = 0 := by
        by_contra hno
        push Not at hno
        have hall_supp : ∀ j : Fin n, (fun i : Fin 2 ↦ ![x.1, y.1] i j) ∈
            (digraphToHypergraph D).adjSupport := by
          intro j
          rcases hsupp (x.1 j) (y.1 j) (hno j) with heq | hadj
          · exact (DirectedHypergraph.mem_adjSupport_iff).mpr
              (Or.inr ⟨x.1 j, by ext i; fin_cases i <;> simp [heq]⟩)
          · exact (DirectedHypergraph.mem_adjSupport_iff).mpr
              (Or.inl (by simpa using hadj))
        have hex_j : ∃ j : Fin n, x.1 j ≠ y.1 j := by
          by_contra hall_eq
          push Not at hall_eq
          exact hxy_val (funext hall_eq)
        obtain ⟨j₀, hj₀⟩ := hex_j
        have hj₀_edge : (fun i : Fin 2 ↦ ![x.1, y.1] i j₀) ∈ (digraphToHypergraph D).edges := by
          rcases hsupp (x.1 j₀) (y.1 j₀) (hno j₀) with heq | hadj
          · exact False.elim (hj₀ heq)
          · simpa using hadj
        have hedge : ![x.1, y.1] ∈ ((digraphToHypergraph D).strongPow n).edges :=
          DirectedHypergraph.mem_strongPow_edges_iff.mpr ⟨hall_supp, j₀, hj₀_edge⟩
        obtain ⟨i, hi⟩ := (DirectedHypergraph.isIndepSet_iff.mp hS) ![x.1, y.1] hedge
        fin_cases i
        · exact hi x.2
        · exact hi y.2
      obtain ⟨j, hj⟩ := hex_zero
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
      simp [hxy]
  have hcardS : S.card = (1 : Matrix S S ℚ).rank := by
    rw [Matrix.rank_one, Fintype.card_coe]
  calc
    S.card = (1 : Matrix S S ℚ).rank := hcardS
    _ = (Pn * Qn).rank := by rw [hPnQn]
    _ ≤ Pn.rank := Matrix.rank_mul_le_left Pn Qn
    _ ≤ Fintype.card (Fin n → Fin r) := Matrix.rank_le_card_width Pn
    _ = r ^ n := by simp
    _ ≤ (Fintype.card V - 1) ^ n := Nat.pow_le_pow_left hrank_le n

/-- Bidamon–Meyniel (1985) upper bound: if a finite loopless digraph `D` is not acyclic, then
`\Theta(D) \le |V| - 1 < |V|`. -/
theorem shannonCapacity_le_card_sub_one_of_not_isAcyclic {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hnot : ¬ D.IsAcyclic) :
    (digraphToHypergraph D).shannonCapacity ≤ ((Fintype.card V - 1 : ℕ) : ℝ) ∧
      (digraphToHypergraph D).shannonCapacity < (Fintype.card V : ℝ) := by
  have hnonempty : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hnot (Digraph.isAcyclic_of_isEmpty D)
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle : (digraphToHypergraph D).shannonCapacity ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [DirectedHypergraph.shannonCapacity_def]
    have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
    refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
    obtain ⟨S, hScard, hS⟩ :=
      ((digraphToHypergraph D).strongPow n).exists_isIndepSet_card_eq_indepNum (by decide)
    have hind_le :
        ((digraphToHypergraph D).strongPow n).indepNum ≤ (Fintype.card V - 1) ^ n := by
      rw [← hScard]
      exact card_indep_strongPow_le_card_sub_one_pow_of_not_isAcyclic hloop hnot n S hS
    have hr_le : (((digraphToHypergraph D).strongPow n).indepNum : ℝ) ≤
        ((Fintype.card V - 1 : ℕ) : ℝ) ^ n := by
      exact_mod_cast hind_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      (((digraphToHypergraph D).strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ))
        ≤ (((Fintype.card V - 1 : ℕ) : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hr_le (by positivity)
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  exact Nat.cast_lt.mpr (by omega)

/-- Theorem 31 (L1749–1754, Bidamon–Meyniel acyclicity form): a finite loopless directed graph `G`
satisfies `\Theta(G) = |V|` if and only if `G.assocDigraph` is acyclic. -/
theorem shannonCapacity_eq_card_iff_isAcyclic {V : Type*} [Fintype V]
    {G : DirectedHypergraph 2 V} (hloop : G.IsLoopless) :
    G.shannonCapacity = (Fintype.card V : ℝ) ↔ G.assocDigraph.IsAcyclic := by
  constructor
  · intro hcap
    by_contra hnot
    have hDloop : G.assocDigraph.IsLoopless := isLoopless_assocDigraph_iff.mpr hloop
    have hlt := (shannonCapacity_le_card_sub_one_of_not_isAcyclic hDloop hnot).2
    rw [digraphToHypergraph_assocDigraph] at hlt
    linarith
  · intro hacyc
    have huniv : G.IsAcyclicSet ((Finset.univ : Finset V) : Set V) := by
      rw [Finset.coe_univ]
      exact DirectedHypergraph.isAcyclicSet_univ_iff.mpr hacyc
    have hge := shannonCapacity_ge_of_isAcyclicSet (by decide) G huniv
    simp only [Finset.card_univ] at hge
    exact le_antisymm G.shannonCapacity_le_card hge

/-- Theorem 31 (L1749–1754): a finite loopless directed graph `G` satisfies `\Theta(G) = |V|` if
and only if `G.adjSupport \unrhd \{(v, v) : v \in V\}`. -/
theorem shannonCapacity_eq_card_iff_isCombDegeneration {V : Type*} [Fintype V]
    {G : DirectedHypergraph 2 V} (hloop : G.IsLoopless) :
    G.shannonCapacity = (Fintype.card V : ℝ) ↔
      IsCombDegeneration G.adjSupport (diagTuples 2 Set.univ) := by
  constructor
  · intro hcap
    have hacyc := (shannonCapacity_eq_card_iff_isAcyclic hloop).mp hcap
    have huniv : G.IsAcyclicSet ((Finset.univ : Finset V) : Set V) := by
      rw [Finset.coe_univ]
      exact DirectedHypergraph.isAcyclicSet_univ_iff.mpr hacyc
    simpa only [Finset.coe_univ] using isCombDegeneration_of_isAcyclicSet (by decide) G huniv
  · intro hdeg
    have hdeg' : IsCombDegeneration G.adjSupport
        (diagTuples 2 ((Finset.univ : Finset V) : Set V)) := by
      simpa only [Finset.coe_univ] using hdeg
    have hge := shannonCapacity_ge_of_combDegeneration G
      (fun v _ ↦ DirectedHypergraph.isLoopless_iff.mp hloop v) hdeg'
    simp only [Finset.card_univ] at hge
    exact le_antisymm G.shannonCapacity_le_card hge

/-- Full `List.TFAE` equivalence for Theorem 31 on any finite loopless directed graph `G`
(`k = 2`). -/
theorem tfae_shannonCapacity_eq_card_combDegen_isAcyclic {V : Type*} [Fintype V]
    {G : DirectedHypergraph 2 V} (hloop : G.IsLoopless) :
    List.TFAE
      [G.shannonCapacity = (Fintype.card V : ℝ),
        IsCombDegeneration G.adjSupport (diagTuples 2 Set.univ),
        G.assocDigraph.IsAcyclic] := by
  tfae_have 1 ↔ 2 := shannonCapacity_eq_card_iff_isCombDegeneration hloop
  tfae_have 1 ↔ 3 := shannonCapacity_eq_card_iff_isAcyclic hloop
  tfae_finish

/-- Counterexample showing `DirectedHypergraph.IsLoopless` cannot be omitted in Theorem 31: on
`Fin 1` with the self-loop `(0, 0) \in E`, `\Psi \unrhd \Phi` trivially holds while
`\Theta(G) = 0 \ne 1`. -/
theorem exists_counterexample_thm27_of_not_isLoopless :
    ∃ G : DirectedHypergraph 2 (Fin 1),
      ¬ G.IsLoopless ∧
      IsCombDegeneration G.adjSupport (diagTuples 2 Set.univ) ∧
      G.shannonCapacity = 0 ∧
      G.shannonCapacity ≠ (Fintype.card (Fin 1) : ℝ) := by
  let G : DirectedHypergraph 2 (Fin 1) := ⟨Set.univ⟩
  have hsupp : G.adjSupport = Set.univ := by
    ext e
    simp [G]
  have hdiag : diagTuples 2 (Set.univ : Set (Fin 1)) = Set.univ := by
    ext e
    simp only [mem_diagTuples_iff, Set.mem_univ, true_and, iff_true]
    exact ⟨0, funext fun i ↦ Subsingleton.elim (e i) 0⟩
  have hdeg : IsCombDegeneration G.adjSupport (diagTuples 2 Set.univ) := by
    rw [hsupp, hdiag]
    exact IsCombDegeneration.refl Set.univ
  have hind0 : ∀ n : ℕ, 1 ≤ n → (G.strongPow n).indepNum = 0 := by
    intro n hn
    obtain ⟨S, hScard, hS⟩ := (G.strongPow n).exists_isIndepSet_card_eq_indepNum (by decide)
    rw [← hScard, Finset.card_eq_zero]
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hedge : (fun _ : Fin 2 ↦ x) ∈ (G.strongPow n).edges :=
      DirectedHypergraph.mem_strongPow_edges_iff.mpr
        ⟨fun _ ↦ (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inl trivial), ⟨0, hn⟩, trivial⟩
    obtain ⟨_, hi⟩ := DirectedHypergraph.isIndepSet_iff.mp hS (fun _ ↦ x) hedge
    exact hi hx
  have hcap : G.shannonCapacity = 0 := by
    refine le_antisymm ?_ G.shannonCapacity_nonneg
    rw [DirectedHypergraph.shannonCapacity_def]
    refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
    have hn0 : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [hind0 n hn, Nat.cast_zero, Real.zero_rpow hn0]
  refine ⟨G, fun h ↦ DirectedHypergraph.isLoopless_iff.mp h 0 trivial, hdeg, hcap, ?_⟩
  simp [hcap]

end Papers.arxiv_2111_08262
