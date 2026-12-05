module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.Rotation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Four Related Graph Parameters

This module formalizes the recursive characterizations and `EPT-sum = DC-value` equivalence of
Section 3 of `arXiv:2105.12093` under standard Lean axioms:

## Main results

* `vptMax_eq_rec`: recursive formula for `VPT-max` (tree-depth / vertex ranking number,
  `main.tex:352`).
* `eptMax_eq_rec`: Theorem (`thm:EPTmax`, `main.tex:364-366`), recursive characterization of
  `EPT-max(G)` for connected graphs with at least one edge (plus `eptMax_of_subsingleton` for `K₁`).
* `eptSum_eq_rec`, `eptSum_eq_dcValue`: Theorem (`thm:eptsum`, `main.tex:394-397`), recursive
  characterization of `EPT-sum(G)` and the equivalence `EPT-sum(G) = DC-value(G)` for every
  connected finite graph `G`.
* `vptSum_eq_rec`: Theorem (`thm:VPTsum`, `main.tex:463-465`), recursive characterization of
  `VPT-sum(G)` for every connected finite graph `G`.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Helper Fintype and Decomposition Lemmas -/

/-- Finite type structure on the connected components of a finite simple graph. -/
@[instance_reducible]
noncomputable def fintypeConnectedComponent {V : Type u} [Finite V] (G : SimpleGraph V) :
    Fintype G.ConnectedComponent := by
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  exact Fintype.ofFinite G.ConnectedComponent

/-- Partitioning a sum over `V` by connected components of a graph `H` on `V`. -/
private lemma sum_over_components {V : Type u} [Fintype V] (H : SimpleGraph V)
    [Fintype H.ConnectedComponent] (f : V → ℕ) :
    ∑ v : V, f v =
      ∑ C : H.ConnectedComponent,
        (have : Fintype C := by classical exact Fintype.ofFinite _
         ∑ x : C, f x.1) := by
  classical
  have h1 : ∀ C : H.ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _
       ∑ x : C, f x.1) =
      ∑ v ∈ Finset.univ.filter (fun v : V => H.connectedComponentMk v = C), f v := by
    intro C
    let _ : Fintype C := Fintype.ofFinite _
    refine Finset.sum_bij (fun (x : C) _ => x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro v hv
      exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  simp_rw [h1]
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm

/-- `eptSum` of a `node` EPT equals `|V|` plus the sum of children's `eptSum`s. -/
theorem EdgePartitionTree.eptSum_node {V : Type u} [Fintype V] {G : SimpleGraph V}
    (e : Sym2 V) (he : e ∈ G.edgeSet) (hconn : G.Connected)
    (children : ∀ C : (G.deleteEdges {e}).ConnectedComponent,
      EdgePartitionTree C.toSimpleGraph)
    [Fintype (G.deleteEdges {e}).ConnectedComponent] :
    (EdgePartitionTree.node e he hconn children).eptSum =
      Fintype.card V +
        ∑ C : (G.deleteEdges {e}).ConnectedComponent,
          (have : Fintype C := by classical exact Fintype.ofFinite _
           (children C).eptSum) := by
  classical
  rw [EdgePartitionTree.eptSum_eq_sum]
  have hdepth : ∀ v : V, (EdgePartitionTree.node e he hconn children).edgeDepth v =
      1 + (children ((G.deleteEdges {e}).connectedComponentMk v)).edgeDepth ⟨v, rfl⟩ :=
    fun _ => rfl
  simp_rw [hdepth, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]
  congr 1
  rw [sum_over_components (G.deleteEdges {e})]
  refine Finset.sum_congr rfl fun C _ => ?_
  let _ : Fintype C := Fintype.ofFinite _
  rw [EdgePartitionTree.eptSum_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (G.deleteEdges {e}).connectedComponentMk x.1 = C := x.2
  have hrec : ∀ {C₁ C₂ : (G.deleteEdges {e}).ConnectedComponent} (h : C₁ = C₂)
      (h₁ : x.1 ∈ C₁.supp) (h₂ : x.1 ∈ C₂.supp),
      (children C₁).edgeDepth ⟨x.1, h₁⟩ = (children C₂).edgeDepth ⟨x.1, h₂⟩ := by
    intro C₁ C₂ h _ _; subst h; rfl
  exact hrec hx rfl x.2

/-- `edgeHeight` of a `node` EPT equals `1` plus the max of children's `edgeHeight`s. -/
theorem EdgePartitionTree.edgeHeight_node {V : Type u} [Fintype V] {G : SimpleGraph V}
    (e : Sym2 V) (he : e ∈ G.edgeSet) (hconn : G.Connected)
    (children : ∀ C : (G.deleteEdges {e}).ConnectedComponent,
      EdgePartitionTree C.toSimpleGraph)
    [Fintype (G.deleteEdges {e}).ConnectedComponent] :
    (EdgePartitionTree.node e he hconn children).edgeHeight =
      1 + Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent =>
        have : Fintype C := by classical exact Fintype.ofFinite _
        (children C).edgeHeight) := by
  classical
  rw [EdgePartitionTree.edgeHeight_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun v _ => ?_
    set C := (G.deleteEdges {e}).connectedComponentMk v
    change 1 + (children C).edgeDepth ⟨v, rfl⟩ ≤ _
    let _ : Fintype C := Fintype.ofFinite _
    have h1 : (children C).edgeDepth ⟨v, rfl⟩ ≤ (children C).edgeHeight := by
      rw [EdgePartitionTree.edgeHeight_eq_sup]
      exact Finset.le_sup (f := (children C).edgeDepth) (Finset.mem_univ (⟨v, rfl⟩ : C))
    have h2 : (children C).edgeHeight ≤
        Finset.univ.sup (fun C' : (G.deleteEdges {e}).ConnectedComponent =>
          have : Fintype C' := Fintype.ofFinite _
          (children C').edgeHeight) :=
      Finset.le_sup (f := fun C' : (G.deleteEdges {e}).ConnectedComponent =>
        have : Fintype C' := Fintype.ofFinite _
        (children C').edgeHeight) (Finset.mem_univ C)
    exact Nat.add_le_add_left (h1.trans h2) 1
  · obtain ⟨v₀⟩ := hconn.nonempty
    have hne : (Finset.univ : Finset (G.deleteEdges {e}).ConnectedComponent).Nonempty :=
      ⟨(G.deleteEdges {e}).connectedComponentMk v₀, Finset.mem_univ _⟩
    have hsup_le : ∀ C : (G.deleteEdges {e}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; 1 + (children C).edgeHeight) ≤
          Finset.univ.sup (EdgePartitionTree.node e he hconn children).edgeDepth := by
      intro C
      let _ : Fintype C := Fintype.ofFinite _
      change 1 + (children C).edgeHeight ≤ _
      rw [EdgePartitionTree.edgeHeight_eq_sup]
      obtain ⟨x₀⟩ := C.connected_toSimpleGraph.nonempty
      have hneC : (Finset.univ : Finset C).Nonempty := ⟨x₀, Finset.mem_univ _⟩
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hneC (children C).edgeDepth
      rw [hx]
      have hle := Finset.le_sup (f := (EdgePartitionTree.node e he hconn children).edgeDepth)
        (Finset.mem_univ x.1)
      change 1 + (children C).edgeDepth x ≤ _
      have hC : (G.deleteEdges {e}).connectedComponentMk x.1 = C := x.2
      have hrec : ∀ {C₁ C₂ : (G.deleteEdges {e}).ConnectedComponent} (h : C₁ = C₂)
          (h₁ : x.1 ∈ C₁.supp) (h₂ : x.1 ∈ C₂.supp),
          (children C₁).edgeDepth ⟨x.1, h₁⟩ = (children C₂).edgeDepth ⟨x.1, h₂⟩ := by
        intro C₁ C₂ h _ _; subst h; rfl
      have hdep : (EdgePartitionTree.node e he hconn children).edgeDepth x.1 =
          1 + (children C).edgeDepth x := by
        change 1 + (children ((G.deleteEdges {e}).connectedComponentMk x.1)).edgeDepth
            ⟨x.1, rfl⟩ = _
        rw [hrec hC rfl x.2]
      omega
    obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun C : (G.deleteEdges {e}).ConnectedComponent =>
        have : Fintype C := Fintype.ofFinite _
        (children C).edgeHeight)
    rw [hC]
    exact hsup_le C

/-- `vptSum` of a `node` VPT equals `|V|` plus the sum of children's `vptSum`s. -/
theorem VertexPartitionTree.vptSum_node {V : Type u} [Fintype V] {G : SimpleGraph V}
    (r : V) (hconn : G.Connected)
    (children : ∀ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
      VertexPartitionTree C.toSimpleGraph)
    [Fintype (G.induce ({r}ᶜ : Set V)).ConnectedComponent] :
    (VertexPartitionTree.node r hconn children).vptSum =
      Fintype.card V +
        ∑ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
          (have : Fintype C := by classical exact Fintype.ofFinite _
           (children C).vptSum) := by
  classical
  rw [VertexPartitionTree.vptSum_eq_sum]
  let f : V → ℕ := fun v =>
    if hv : v = r then 0
    else (children ((G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩)).vertexDepth
      ⟨⟨v, hv⟩, rfl⟩
  have hdepth : ∀ v : V, (VertexPartitionTree.node r hconn children).vertexDepth v = 1 + f v := by
    intro v
    simp only [VertexPartitionTree.vertexDepth_node, f]
    split_ifs <;> omega
  simp_rw [hdepth, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]
  congr 1
  have hsum_compl : ∑ v : V, f v =
      ∑ u : {w : V // w ∈ ({r}ᶜ : Set V)},
        (children ((G.induce ({r}ᶜ : Set V)).connectedComponentMk u)).vertexDepth ⟨u, rfl⟩ := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ r)]
    have hfr : f r = 0 := by simp [f]
    rw [hfr, zero_add]
    refine Finset.sum_bij (fun (v : V) (hv : v ∈ Finset.univ.erase r) =>
        (⟨v, (Finset.mem_erase.mp hv).1⟩ : {w : V // w ∈ ({r}ᶜ : Set V)})) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro u _
      exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
    · intro v hv
      have hne : v ≠ r := (Finset.mem_erase.mp hv).1
      simp [f, hne]
  rw [hsum_compl, sum_over_components (G.induce ({r}ᶜ : Set V))]
  refine Finset.sum_congr rfl fun C _ => ?_
  let _ : Fintype C := Fintype.ofFinite _
  rw [VertexPartitionTree.vptSum_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (G.induce ({r}ᶜ : Set V)).connectedComponentMk x.1 = C := x.2
  have hrec : ∀ {C₁ C₂ : (G.induce ({r}ᶜ : Set V)).ConnectedComponent} (h : C₁ = C₂)
      (h₁ : x.1 ∈ C₁.supp) (h₂ : x.1 ∈ C₂.supp),
      (children C₁).vertexDepth ⟨x.1, h₁⟩ = (children C₂).vertexDepth ⟨x.1, h₂⟩ := by
    intro C₁ C₂ h _ _; subst h; rfl
  exact hrec hx rfl x.2

/-- `vertexHeight` of a `node` VPT equals `1` plus the max of children's `vertexHeight`s. -/
theorem VertexPartitionTree.vertexHeight_node {V : Type u} [Fintype V] {G : SimpleGraph V}
    (r : V) (hconn : G.Connected)
    (children : ∀ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
      VertexPartitionTree C.toSimpleGraph)
    [Fintype (G.induce ({r}ᶜ : Set V)).ConnectedComponent] :
    (VertexPartitionTree.node r hconn children).vertexHeight =
      1 + Finset.univ.sup (fun C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent =>
        have : Fintype C := by classical exact Fintype.ofFinite _
        (children C).vertexHeight) := by
  classical
  rw [VertexPartitionTree.vertexHeight_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun v _ => ?_
    simp only [VertexPartitionTree.vertexDepth_node]
    split_ifs with hv
    · omega
    · set C := (G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩
      change 1 + (children C).vertexDepth ⟨⟨v, hv⟩, rfl⟩ ≤ _
      let _ : Fintype C := Fintype.ofFinite _
      have h1 : (children C).vertexDepth ⟨⟨v, hv⟩, rfl⟩ ≤ (children C).vertexHeight := by
        rw [VertexPartitionTree.vertexHeight_eq_sup]
        exact Finset.le_sup (f := (children C).vertexDepth) (Finset.mem_univ (⟨⟨v, hv⟩, rfl⟩ : C))
      have h2 : (children C).vertexHeight ≤
          Finset.univ.sup (fun C' : (G.induce ({r}ᶜ : Set V)).ConnectedComponent =>
            have : Fintype C' := Fintype.ofFinite _
            (children C').vertexHeight) :=
        Finset.le_sup (f := fun C' : (G.induce ({r}ᶜ : Set V)).ConnectedComponent =>
          have : Fintype C' := Fintype.ofFinite _
          (children C').vertexHeight) (Finset.mem_univ C)
      exact Nat.add_le_add_left (h1.trans h2) 1
  · by_cases hempty : (Finset.univ : Finset (G.induce ({r}ᶜ : Set V)).ConnectedComponent) = ∅
    · rw [hempty, Finset.sup_empty]
      change 1 + 0 ≤ _
      rw [add_zero]
      have h1 : 1 = (VertexPartitionTree.node r hconn children).vertexDepth r := by
        simp [VertexPartitionTree.vertexDepth_node]
      rw [h1]
      exact Finset.le_sup (f := (VertexPartitionTree.node r hconn children).vertexDepth)
        (Finset.mem_univ r)
    · obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_sup Finset.univ
        (Finset.nonempty_iff_ne_empty.mpr hempty)
        (fun C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent =>
          have : Fintype C := Fintype.ofFinite _
          (children C).vertexHeight)
      rw [hC]
      let _ : Fintype C := Fintype.ofFinite _
      rw [VertexPartitionTree.vertexHeight_eq_sup]
      obtain ⟨x₀⟩ := C.connected_toSimpleGraph.nonempty
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩
        (children C).vertexDepth
      rw [hx]
      have hle := Finset.le_sup (f := (VertexPartitionTree.node r hconn children).vertexDepth)
        (Finset.mem_univ x.1.1)
      have hne : x.1.1 ≠ r := x.1.2
      have hC' : (G.induce ({r}ᶜ : Set V)).connectedComponentMk x.1 = C := x.2
      have hrec : ∀ {C₁ C₂ : (G.induce ({r}ᶜ : Set V)).ConnectedComponent} (h : C₁ = C₂)
          (h₁ : x.1 ∈ C₁.supp) (h₂ : x.1 ∈ C₂.supp),
          (children C₁).vertexDepth ⟨x.1, h₁⟩ = (children C₂).vertexDepth ⟨x.1, h₂⟩ := by
        intro C₁ C₂ h _ _; subst h; rfl
      have hdep : (VertexPartitionTree.node r hconn children).vertexDepth x.1.1 =
          1 + (children C).vertexDepth x := by
        simp only [VertexPartitionTree.vertexDepth_node, hne, ↓reduceDIte]
        rw [hrec hC' rfl x.2]
      omega

/-! ### Base Cases on `K₁` (`Subsingleton V`) -/

/-- On a single-vertex graph `K₁`, `EPT-max(K₁) = 0`. -/
theorem eptMax_of_subsingleton {V : Type u} [Fintype V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : eptMax G = 0 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let T : EdgePartitionTree G := .leaf v inferInstance
  have h0 : T.edgeHeight = 0 := by
    rw [EdgePartitionTree.edgeHeight_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  exact Nat.eq_zero_of_le_zero (h0 ▸ eptMax_le T)

/-- On a single-vertex graph `K₁`, `EPT-sum(K₁) = 0`. -/
theorem eptSum_of_subsingleton {V : Type u} [Fintype V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : eptSum G = 0 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let T : EdgePartitionTree G := .leaf v inferInstance
  have h0 : T.eptSum = 0 := by
    rw [EdgePartitionTree.eptSum_eq_sum]
    exact Finset.sum_eq_zero fun _ _ => rfl
  exact Nat.eq_zero_of_le_zero (h0 ▸ eptSum_le T)

/-- On a single-vertex graph `K₁`, `DC-value(K₁) = 0`. -/
theorem dcValue_of_subsingleton {V : Type u} [Fintype V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : dcValue G = 0 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcl : (BinTree.leaf v).IsClusteringTree := by
    rw [BinTree.isClusteringTree_iff]
    exact ⟨List.nodup_singleton v, fun w => by simp [Subsingleton.elim w v]⟩
  have h0 := dcValue_le (G := G) hcl
  rw [dcCost_leaf] at h0
  exact Nat.eq_zero_of_le_zero h0

/-! ### Recursive Formulas (`VPT-max`, `thm:EPTmax`, `thm:eptsum`, `thm:VPTsum`) -/

/-- Recursive characterization of `VPT-max` (`main.tex:352`):
`VPT-max(G) = min_{v ∈ V(G)} (1 + max_{C ∈ cc(G - v)} VPT-max(C))`. -/
theorem vptMax_eq_rec {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    vptMax G =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) (fun v : V =>
        have : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
        1 + Finset.univ.sup (fun C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent =>
          have : Fintype C := by classical exact Fintype.ofFinite _
          vptMax C.toSimpleGraph)) := by
  classical
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun v _ => ?_
    let _ : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
    have hch : ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ∃ T : VertexPartitionTree C.toSimpleGraph,
          (have : Fintype C := Fintype.ofFinite _; T.vertexHeight = vptMax C.toSimpleGraph) :=
      fun C => by
        let _ : Fintype C := Fintype.ofFinite _
        exact exists_vptMax_eq C.connected_toSimpleGraph
    let T : VertexPartitionTree G := .node v hG fun C => (hch C).choose
    calc vptMax G ≤ T.vertexHeight := vptMax_le T
      _ = 1 + Finset.univ.sup (fun C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent =>
            have : Fintype C := Fintype.ofFinite _
            ((hch C).choose).vertexHeight) := VertexPartitionTree.vertexHeight_node v hG _
      _ = 1 + Finset.univ.sup (fun C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent =>
            have : Fintype C := Fintype.ofFinite _
            vptMax C.toSimpleGraph) := by
          congr 1
          refine Finset.sup_congr rfl fun C _ => (hch C).choose_spec
  · obtain ⟨T, hT⟩ := exists_vptMax_eq hG
    cases T with
    | node r _ children =>
      rw [← hT]
      let _ : Fintype (G.induce ({r}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
      calc Finset.univ.inf' _ _
          ≤ 1 + Finset.univ.sup (fun C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent =>
              have : Fintype C := Fintype.ofFinite _
              vptMax C.toSimpleGraph) := Finset.inf'_le _ (Finset.mem_univ r)
        _ ≤ 1 + Finset.univ.sup (fun C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent =>
              have : Fintype C := Fintype.ofFinite _
              (children C).vertexHeight) := by
            refine Nat.add_le_add_left (Finset.sup_mono_fun fun C _ => ?_) 1
            let _ : Fintype C := Fintype.ofFinite _
            exact vptMax_le (children C)
        _ = (VertexPartitionTree.node r hG children).vertexHeight :=
            (VertexPartitionTree.vertexHeight_node r hG children).symm

/-- **Theorem** (`thm:EPTmax`, `main.tex:364-366`):
for any connected finite graph `G` with at least one edge,
`EPT-max(G) = min_{e ∈ E(G)} (1 + max_{C ∈ cc(G - e)} EPT-max(C))`. -/
theorem eptMax_eq_rec {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hne : G.edgeFinset.Nonempty) :
    eptMax G =
      G.edgeFinset.inf' hne (fun e =>
        have : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
        1 + Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent =>
          have : Fintype C := by classical exact Fintype.ofFinite _
          eptMax C.toSimpleGraph)) := by
  classical
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun e he => ?_
    let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
    have hch : ∀ C : (G.deleteEdges {e}).ConnectedComponent,
        ∃ T : EdgePartitionTree C.toSimpleGraph,
          (have : Fintype C := Fintype.ofFinite _; T.edgeHeight = eptMax C.toSimpleGraph) :=
      fun C => by
        let _ : Fintype C := Fintype.ofFinite _
        exact exists_eptMax_eq C.connected_toSimpleGraph
    let T : EdgePartitionTree G := .node e (G.mem_edgeFinset.mp he) hG fun C => (hch C).choose
    calc eptMax G ≤ T.edgeHeight := eptMax_le T
      _ = 1 + Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent =>
            have : Fintype C := Fintype.ofFinite _
            ((hch C).choose).edgeHeight) := EdgePartitionTree.edgeHeight_node e _ hG _
      _ = 1 + Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent =>
            have : Fintype C := Fintype.ofFinite _
            eptMax C.toSimpleGraph) := by
          congr 1
          refine Finset.sup_congr rfl fun C _ => (hch C).choose_spec
  · obtain ⟨T, hT⟩ := exists_eptMax_eq hG
    cases T with
    | leaf v hV =>
      obtain ⟨e, he⟩ := hne
      rcases e with ⟨a, b⟩
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he
      exact absurd (hV.elim a b) hadj.ne
    | node e he _ children =>
      rw [← hT]
      let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
      calc G.edgeFinset.inf' hne _
          ≤ 1 + Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent =>
              have : Fintype C := Fintype.ofFinite _
              eptMax C.toSimpleGraph) := Finset.inf'_le _ (G.mem_edgeFinset.mpr he)
        _ ≤ 1 + Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent =>
              have : Fintype C := Fintype.ofFinite _
              (children C).edgeHeight) := by
            refine Nat.add_le_add_left (Finset.sup_mono_fun fun C _ => ?_) 1
            let _ : Fintype C := Fintype.ofFinite _
            exact eptMax_le (children C)
        _ = (EdgePartitionTree.node e he hG children).edgeHeight :=
            (EdgePartitionTree.edgeHeight_node e he hG children).symm

/-- **Theorem** (`thm:eptsum`, recursive part, `main.tex:394-397`):
for any connected finite graph `G` with at least one edge,
`EPT-sum(G) = min_{e ∈ E(G)} (n(G) + ∑_{C ∈ cc(G - e)} EPT-sum(C))`. -/
theorem eptSum_eq_rec {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hne : G.edgeFinset.Nonempty) :
    eptSum G =
      G.edgeFinset.inf' hne (fun e =>
        have : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
        Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
          (have : Fintype C := by classical exact Fintype.ofFinite _
           eptSum C.toSimpleGraph)) := by
  classical
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun e he => ?_
    let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
    have hch : ∀ C : (G.deleteEdges {e}).ConnectedComponent,
        ∃ T : EdgePartitionTree C.toSimpleGraph,
          (have : Fintype C := Fintype.ofFinite _; T.eptSum = eptSum C.toSimpleGraph) :=
      fun C => by
        let _ : Fintype C := Fintype.ofFinite _
        exact exists_eptSum_eq C.connected_toSimpleGraph
    let T : EdgePartitionTree G := .node e (G.mem_edgeFinset.mp he) hG fun C => (hch C).choose
    calc eptSum G ≤ T.eptSum := eptSum_le T
      _ = Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _
             ((hch C).choose).eptSum) := EdgePartitionTree.eptSum_node e _ hG _
      _ = Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _
             eptSum C.toSimpleGraph) := by
          congr 1
          refine Finset.sum_congr rfl fun C _ => (hch C).choose_spec
  · obtain ⟨T, hT⟩ := exists_eptSum_eq hG
    cases T with
    | leaf v hV =>
      obtain ⟨e, he⟩ := hne
      rcases e with ⟨a, b⟩
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he
      exact absurd (hV.elim a b) hadj.ne
    | node e he _ children =>
      rw [← hT]
      let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
      calc G.edgeFinset.inf' hne _
          ≤ Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
              (have : Fintype C := Fintype.ofFinite _
               eptSum C.toSimpleGraph) := Finset.inf'_le _ (G.mem_edgeFinset.mpr he)
        _ ≤ Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
              (have : Fintype C := Fintype.ofFinite _
               (children C).eptSum) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun C _ => ?_) _
            let _ : Fintype C := Fintype.ofFinite _
            exact eptSum_le (children C)
        _ = (EdgePartitionTree.node e he hG children).eptSum :=
            (EdgePartitionTree.eptSum_node e he hG children).symm

/-- **Theorem** (`thm:VPTsum`, `main.tex:463-465`):
for any connected finite graph `G`,
`VPT-sum(G) = min_{v ∈ V(G)} (n(G) + ∑_{C ∈ cc(G - v)} VPT-sum(C))`. -/
theorem vptSum_eq_rec {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    vptSum G =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) (fun v : V =>
        have : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
        Fintype.card V + ∑ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
          (have : Fintype C := by classical exact Fintype.ofFinite _
           vptSum C.toSimpleGraph)) := by
  classical
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun v _ => ?_
    let _ : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
    have hch : ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ∃ T : VertexPartitionTree C.toSimpleGraph,
          (have : Fintype C := Fintype.ofFinite _; T.vptSum = vptSum C.toSimpleGraph) :=
      fun C => by
        let _ : Fintype C := Fintype.ofFinite _
        exact exists_vptSum_eq C.connected_toSimpleGraph
    let T : VertexPartitionTree G := .node v hG fun C => (hch C).choose
    calc vptSum G ≤ T.vptSum := vptSum_le T
      _ = Fintype.card V + ∑ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _
             ((hch C).choose).vptSum) := VertexPartitionTree.vptSum_node v hG _
      _ = Fintype.card V + ∑ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _
             vptSum C.toSimpleGraph) := by
          congr 1
          refine Finset.sum_congr rfl fun C _ => (hch C).choose_spec
  · obtain ⟨T, hT⟩ := exists_vptSum_eq hG
    cases T with
    | node r _ children =>
      rw [← hT]
      let _ : Fintype (G.induce ({r}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
      calc Finset.univ.inf' _ _
          ≤ Fintype.card V + ∑ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
              (have : Fintype C := Fintype.ofFinite _
               vptSum C.toSimpleGraph) := Finset.inf'_le _ (Finset.mem_univ r)
        _ ≤ Fintype.card V + ∑ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
              (have : Fintype C := Fintype.ofFinite _
               (children C).vptSum) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun C _ => ?_) _
            let _ : Fintype C := Fintype.ofFinite _
            exact vptSum_le (children C)
        _ = (VertexPartitionTree.node r hG children).vptSum :=
            (VertexPartitionTree.vptSum_node r hG children).symm

/-! ### Equivalence `EPT-sum(G) = DC-value(G)` (Theorem `thm:eptsum`) -/

/-- Adding a single edge `e` to a graph increases `dcCost` of any nodup binary tree by at most
`|L(T)|` (and by `0` if both endpoints do not lie in `L(T)`). -/
private lemma dcCost_le_deleteEdges_singleton_add {V : Type u} (G : SimpleGraph V) (e : Sym2 V)
    (T : BinTree V) (hnodup : T.leafList.Nodup) :
    dcCost G T ≤ dcCost (G.deleteEdges {e}) T + T.leafSet.card := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
  induction T with
  | leaf w => simp
  | node l r ihl ihr =>
    have hnodup' := hnodup
    rw [BinTree.leafList_node, List.nodup_append] at hnodup'
    have hdisj : Disjoint l.leafSet r.leafSet := BinTree.disjoint_leafSet_of_nodup hnodup
    have hle_l := ihl hnodup'.1
    have hle_r := ihr hnodup'.2.1
    by_cases hcross : (u ∈ l.leafSet ∧ v ∈ r.leafSet) ∨ (v ∈ l.leafSet ∧ u ∈ r.leafSet)
    · -- `s(u, v)` crosses between `l` and `r`, so it cannot lie inside `l` or inside `r`
      have hsame_l : dcCost G l = dcCost (G.deleteEdges {s(u, v)}) l := by
        have hsub : ∀ t : BinTree V, t.leafSet ⊆ l.leafSet →
            dcCost G t = dcCost (G.deleteEdges {s(u, v)}) t := by
          intro t ht
          induction t with
          | leaf _ => simp
          | node a b iha ihb =>
            have ha : a.leafSet ⊆ l.leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            have hb : b.leafSet ⊆ l.leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            simp only [dcCost_node, iha ha, ihb hb]
            congr 2
            congr 1
            rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
            congr 1
            ext p
            simp only [Finset.mem_filter, Finset.mem_product, deleteEdges_adj,
              Set.mem_singleton_iff]
            refine ⟨fun ⟨hp, hadj⟩ => ⟨hp, hadj, fun heq => ?_⟩, fun ⟨hp, hadj, _⟩ => ⟨hp, hadj⟩⟩
            rcases hcross with ⟨_, hvR⟩ | ⟨_, huR⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Finset.disjoint_left.mp hdisj (hb (h2 ▸ hp.2)) hvR
              · exact Finset.disjoint_left.mp hdisj (ha (h1 ▸ hp.1)) hvR
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp hdisj (ha (h1 ▸ hp.1)) huR
              · exact Finset.disjoint_left.mp hdisj (hb (h2 ▸ hp.2)) huR
        exact hsub l (Finset.Subset.refl _)
      have hsame_r : dcCost G r = dcCost (G.deleteEdges {s(u, v)}) r := by
        have hsub : ∀ t : BinTree V, t.leafSet ⊆ r.leafSet →
            dcCost G t = dcCost (G.deleteEdges {s(u, v)}) t := by
          intro t ht
          induction t with
          | leaf _ => simp
          | node a b iha ihb =>
            have ha : a.leafSet ⊆ r.leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            have hb : b.leafSet ⊆ r.leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            simp only [dcCost_node, iha ha, ihb hb]
            congr 2
            congr 1
            rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
            congr 1
            ext p
            simp only [Finset.mem_filter, Finset.mem_product, deleteEdges_adj,
              Set.mem_singleton_iff]
            refine ⟨fun ⟨hp, hadj⟩ => ⟨hp, hadj, fun heq => ?_⟩, fun ⟨hp, hadj, _⟩ => ⟨hp, hadj⟩⟩
            rcases hcross with ⟨huL, _⟩ | ⟨hvL, _⟩
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp hdisj huL (ha (h1 ▸ hp.1))
              · exact Finset.disjoint_left.mp hdisj huL (hb (h2 ▸ hp.2))
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Finset.disjoint_left.mp hdisj hvL (hb (h2 ▸ hp.2))
              · exact Finset.disjoint_left.mp hdisj hvL (ha (h1 ▸ hp.1))
        exact hsub r (Finset.Subset.refl _)
      have hcut_le : cutEdgeCount G l.leafSet r.leafSet ≤
          cutEdgeCount (G.deleteEdges {s(u, v)}) l.leafSet r.leafSet + 1 := by
        rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
        let A := (l.leafSet ×ˢ r.leafSet).filter (fun p => G.Adj p.1 p.2)
        let B := (l.leafSet ×ˢ r.leafSet).filter (fun p => (G.deleteEdges {s(u, v)}).Adj p.1 p.2)
        let p₀ : V × V := if u ∈ l.leafSet then (u, v) else (v, u)
        have hsub : A ⊆ insert p₀ B := by
          intro p hp
          simp only [A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            deleteEdges_adj, Set.mem_singleton_iff] at hp ⊢
          by_cases heq : s(p.1, p.2) = s(u, v)
          · left
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have huL : u ∈ l.leafSet := h1 ▸ hp.1.1
              have hp_eq : p = (u, v) := Prod.ext h1 h2
              simp [p₀, huL, hp_eq]
            · have huL : u ∉ l.leafSet := fun h => Finset.disjoint_left.mp hdisj h (h2 ▸ hp.1.2)
              have hp_eq : p = (v, u) := Prod.ext h1 h2
              simp [p₀, huL, hp_eq]
          · right
            exact ⟨hp.1, hp.2, heq⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [dcCost_node, dcCost_node, hsame_l, hsame_r, BinTree.leafSet_node]
      have hm := Nat.mul_le_mul_right (l.leafSet ∪ r.leafSet).card hcut_le
      rw [Nat.add_mul, one_mul] at hm
      change _ ≤ _ + (l.leafSet ∪ r.leafSet).card
      omega
    · -- `s(u, v)` does not cross between `l` and `r`, so it sits in at most one child
      have hcut_eq : cutEdgeCount G l.leafSet r.leafSet =
          cutEdgeCount (G.deleteEdges {s(u, v)}) l.leafSet r.leafSet := by
        rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun ⟨hp, hadj⟩ => ⟨hp, hadj, fun heq => hcross ?_⟩, fun ⟨hp, hadj, _⟩ => ⟨hp, hadj⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1 ▸ hp.1, h2 ▸ hp.2⟩
        · exact Or.inr ⟨h1 ▸ hp.1, h2 ▸ hp.2⟩
      have hcard_union : (BinTree.node l r).leafSet.card = l.leafSet.card + r.leafSet.card := by
        rw [BinTree.leafSet_node, Finset.card_union_of_disjoint hdisj]
      by_cases hul : u ∈ l.leafSet ∧ v ∈ l.leafSet
      · have hsame_r : dcCost G r = dcCost (G.deleteEdges {s(u, v)}) r := by
          have hsub : ∀ t : BinTree V, t.leafSet ⊆ r.leafSet →
              dcCost G t = dcCost (G.deleteEdges {s(u, v)}) t := by
            intro t ht
            induction t with
            | leaf _ => simp
            | node a b iha ihb =>
              have ha : a.leafSet ⊆ r.leafSet :=
                Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
              have hb : b.leafSet ⊆ r.leafSet :=
                Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
              simp only [dcCost_node, iha ha, ihb hb]
              congr 2; congr 1; rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]; congr 1; ext p
              simp only [Finset.mem_filter, Finset.mem_product, deleteEdges_adj,
              Set.mem_singleton_iff]
              refine ⟨fun ⟨hp, hadj⟩ => ⟨hp, hadj, fun heq => ?_⟩, fun ⟨hp, hadj, _⟩ => ⟨hp, hadj⟩⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp hdisj hul.1 (ha (h1 ▸ hp.1))
              · exact Finset.disjoint_left.mp hdisj hul.1 (hb (h2 ▸ hp.2))
          exact hsub r (Finset.Subset.refl _)
        rw [dcCost_node, dcCost_node, hcut_eq, hsame_r, hcard_union]
        omega
      · have hsame_l : dcCost G l = dcCost (G.deleteEdges {s(u, v)}) l := by
          have hsub : ∀ t : BinTree V, t.leafSet ⊆ l.leafSet →
              dcCost G t = dcCost (G.deleteEdges {s(u, v)}) t := by
            intro t ht
            induction t with
            | leaf _ => simp
            | node a b iha ihb =>
              have ha : a.leafSet ⊆ l.leafSet :=
                Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
              have hb : b.leafSet ⊆ l.leafSet :=
                Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
              simp only [dcCost_node, iha ha, ihb hb]
              congr 2; congr 1; rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]; congr 1; ext p
              simp only [Finset.mem_filter, Finset.mem_product, deleteEdges_adj,
              Set.mem_singleton_iff]
              refine ⟨fun ⟨hp, hadj⟩ => ⟨hp, hadj, fun heq => ?_⟩, fun ⟨hp, hadj, _⟩ => ⟨hp, hadj⟩⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hul ⟨ha (h1 ▸ hp.1), hb (h2 ▸ hp.2)⟩
              · exact hul ⟨hb (h2 ▸ hp.2), ha (h1 ▸ hp.1)⟩
          exact hsub l (Finset.Subset.refl _)
        rw [dcCost_node, dcCost_node, hcut_eq, hsame_l, hcard_union]
        omega

/-- Every edge-partition tree `E` of `G` satisfies `DC-value(G) ≤ EPT-sum(G, E)`. -/
theorem dcValue_le_eptSum_tree {V : Type u} [Fintype V] {G : SimpleGraph V}
    (E : EdgePartitionTree G) : dcValue G ≤ E.eptSum := by
  classical
  suffices ∀ {W : Type u} {H : SimpleGraph W} (E : EdgePartitionTree H) [Fintype W],
      dcValue H ≤ E.eptSum from this E
  intro W H E
  induction E with
  | @leaf V G v hV =>
    intro _
    have : Nonempty V := ⟨v⟩
    have : Subsingleton V := hV
    rw [dcValue_of_subsingleton]
    exact Nat.zero_le _
  | @node V G e he hconn children ih =>
    intro _
    let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
    rw [EdgePartitionTree.eptSum_node]
    rcases e with ⟨u, v⟩
    have hadj_uv : G.Adj u v := he
    by_cases hreach : (G.deleteEdges {s(u, v)}).Reachable u v
    · -- `G - e` is still connected: single component isomorphic to `G - e`
      have hconn_del : (G.deleteEdges {s(u, v)}).Connected :=
        { preconnected := fun a b => by
            obtain ⟨p⟩ := hconn.preconnected a b
            induction p with
            | nil => exact Reachable.refl _
            | @cons x y z hxy q ihq =>
              by_cases hxye : s(x, y) = s(u, v)
              · rcases Sym2.eq_iff.mp hxye with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hreach.trans ihq
                · exact hreach.symm.trans ihq
              · exact (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨hxy, hxye⟩)).trans ihq
          nonempty := hconn.nonempty }
      set C₀ := (G.deleteEdges {s(u, v)}).connectedComponentMk u
      have huniq : ∀ C : (G.deleteEdges {s(u, v)}).ConnectedComponent, C = C₀ := fun C =>
        C.ind fun w => ConnectedComponent.sound (hconn_del.preconnected w u)
      have hsum : ∑ C : (G.deleteEdges {s(u, v)}).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _; (children C).eptSum) =
          (have : Fintype C₀ := Fintype.ofFinite _; (children C₀).eptSum) := by
        rw [Finset.sum_eq_single C₀]
        · intro C _ hne; exact absurd (huniq C) hne
        · intro h; exact absurd (Finset.mem_univ C₀) h
      rw [hsum]
      let _ : Fintype C₀ := Fintype.ofFinite _
      let φ : C₀.toSimpleGraph ≃g G.deleteEdges {s(u, v)} :=
        { toFun := Subtype.val
          invFun := fun w => ⟨w, ConnectedComponent.sound (hconn_del.preconnected w u)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have hih : dcValue (G.deleteEdges {s(u, v)}) ≤ (children C₀).eptSum := by
        rw [← dcValue_iso φ]
        exact ih C₀
      have : Nonempty V := hconn.nonempty
      obtain ⟨T₀, hT₀⟩ := exists_isOptimalClusteringTree (G.deleteEdges {s(u, v)})
      have hstep := dcCost_le_deleteEdges_singleton_add G s(u, v) T₀ hT₀.isClusteringTree.nodup
      rw [hT₀.dcCost_eq, hT₀.isClusteringTree.leafSet_eq_univ, Finset.card_univ] at hstep
      change dcValue G ≤ Fintype.card V + (children C₀).eptSum
      exact (dcValue_le hT₀.isClusteringTree).trans (hstep.trans (by omega))
    · -- `G - e` has exactly two components: `C₁ = mk u` and `C₂ = mk v`
      set C₁ := (G.deleteEdges {s(u, v)}).connectedComponentMk u
      set C₂ := (G.deleteEdges {s(u, v)}).connectedComponentMk v
      have hne12 : C₁ ≠ C₂ := fun h => hreach (ConnectedComponent.exact h)
      have hall : ∀ C : (G.deleteEdges {s(u, v)}).ConnectedComponent, C = C₁ ∨ C = C₂ := by
        intro C
        refine C.ind fun w => ?_
        obtain ⟨p⟩ := hconn.preconnected w u
        suffices ∀ {x y : V}, G.Walk x y →
            ((G.deleteEdges {s(u, v)}).connectedComponentMk y = C₁ ∨
              (G.deleteEdges {s(u, v)}).connectedComponentMk y = C₂) →
            ((G.deleteEdges {s(u, v)}).connectedComponentMk x = C₁ ∨
              (G.deleteEdges {s(u, v)}).connectedComponentMk x = C₂) from
          this p (Or.inl rfl)
        intro x y q
        induction q with
        | nil => exact id
        | @cons x y z hxy q ihq =>
          intro hz
          by_cases hxye : s(x, y) = s(u, v)
          · rcases Sym2.eq_iff.mp hxye with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact Or.inl (by rw [hx])
            · exact Or.inr (by rw [hx])
          · have hr : (G.deleteEdges {s(u, v)}).Reachable x y :=
              Adj.reachable (by rw [deleteEdges_adj]; exact ⟨hxy, hxye⟩)
            rw [ConnectedComponent.sound hr]
            exact ihq hz
      have hsum : ∑ C : (G.deleteEdges {s(u, v)}).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _; (children C).eptSum) =
          (have : Fintype C₁ := Fintype.ofFinite _; (children C₁).eptSum) +
          (have : Fintype C₂ := Fintype.ofFinite _; (children C₂).eptSum) := by
        have huniv : (Finset.univ : Finset (G.deleteEdges {s(u, v)}).ConnectedComponent) =
            {C₁, C₂} := by
          ext C
          simp [hall C]
        rw [huniv, Finset.sum_pair hne12]
      rw [hsum]
      let _ : Fintype C₁ := Fintype.ofFinite _
      let _ : Fintype C₂ := Fintype.ofFinite _
      have : Nonempty C₁ := C₁.connected_toSimpleGraph.nonempty
      have : Nonempty C₂ := C₂.connected_toSimpleGraph.nonempty
      obtain ⟨T₁, hT₁⟩ := exists_isOptimalClusteringTree C₁.toSimpleGraph
      obtain ⟨T₂, hT₂⟩ := exists_isOptimalClusteringTree C₂.toSimpleGraph
      let T : BinTree V := .node (T₁.map Subtype.val) (T₂.map Subtype.val)
      have hT₁_set : (T₁.map Subtype.val).leafSet = Finset.univ.filter (fun w => w ∈ C₁.supp) := by
        ext w
        simp only [BinTree.leafSet_map, Finset.mem_image, hT₁.isClusteringTree.leafSet_eq_univ,
          Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter]
        exact ⟨fun ⟨a, ha, haw⟩ => haw ▸ ha, fun hw => ⟨w, hw, rfl⟩⟩
      have hT₂_set : (T₂.map Subtype.val).leafSet = Finset.univ.filter (fun w => w ∈ C₂.supp) := by
        ext w
        simp only [BinTree.leafSet_map, Finset.mem_image, hT₂.isClusteringTree.leafSet_eq_univ,
          Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter]
        exact ⟨fun ⟨a, ha, haw⟩ => haw ▸ ha, fun hw => ⟨w, hw, rfl⟩⟩
      have hT_cl : T.IsClusteringTree := by
        rw [BinTree.isClusteringTree_iff]
        refine ⟨?_, ?_⟩
        · rw [BinTree.leafList_node, List.nodup_append]
          refine ⟨by
              rw [BinTree.leafList_map]
              exact hT₁.isClusteringTree.nodup.map Subtype.val_injective,
            by
              rw [BinTree.leafList_map]
              exact hT₂.isClusteringTree.nodup.map Subtype.val_injective,
            fun a ha b hb hab => ?_⟩
          subst hab
          have ha' : a ∈ C₁.supp :=
            (Finset.mem_filter.mp (hT₁_set ▸ BinTree.mem_leafSet.mpr ha)).2
          have hb' : a ∈ C₂.supp :=
            (Finset.mem_filter.mp (hT₂_set ▸ BinTree.mem_leafSet.mpr hb)).2
          exact hne12 (ha'.symm.trans hb')
        · intro w
          rw [BinTree.leafList_node, List.mem_append, ← BinTree.mem_leafSet, ← BinTree.mem_leafSet,
            hT₁_set, hT₂_set]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.mem_supp_iff]
          exact hall ((G.deleteEdges {s(u, v)}).connectedComponentMk w)
      have hcut_one :
          cutEdgeCount G (T₁.map Subtype.val).leafSet (T₂.map Subtype.val).leafSet = 1 := by
        rw [cutEdgeCount_eq_card, hT₁_set, hT₂_set]
        have hfilt : ((Finset.univ.filter (fun w => w ∈ C₁.supp)) ×ˢ
            (Finset.univ.filter (fun w => w ∈ C₂.supp))).filter (fun p => G.Adj p.1 p.2) =
            {(u, v)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_singleton, Prod.mk.injEq, ConnectedComponent.mem_supp_iff]
          constructor
          · rintro ⟨⟨ha, hb⟩, hadj⟩
            by_cases heq : s(a, b) = s(u, v)
            · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1, h2⟩
              · rw [h2] at hb
                exact absurd hb hne12
            · have hr : (G.deleteEdges {s(u, v)}).Reachable a b :=
                Adj.reachable (by rw [deleteEdges_adj]; exact ⟨hadj, heq⟩)
              exact absurd (ha.symm.trans ((ConnectedComponent.sound hr).trans hb)) hne12
          · rintro ⟨rfl, rfl⟩
            exact ⟨⟨rfl, rfl⟩, hadj_uv⟩
        rw [hfilt, Finset.card_singleton]
      have hcost_l : dcCost G (T₁.map Subtype.val) = dcCost C₁.toSimpleGraph T₁ := by
        have hdel : dcCost (G.deleteEdges {s(u, v)}) (T₁.map Subtype.val) =
            dcCost C₁.toSimpleGraph T₁ := (dcCost_induce_map_val _ _ T₁).symm
        rw [← hdel]
        have hsame : ∀ t : BinTree V, t.leafSet ⊆ (T₁.map Subtype.val).leafSet →
            dcCost G t = dcCost (G.deleteEdges {s(u, v)}) t := by
          intro t ht
          induction t with
          | leaf _ => simp
          | node a b iha ihb =>
            have ha : a.leafSet ⊆ (T₁.map Subtype.val).leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            have hb : b.leafSet ⊆ (T₁.map Subtype.val).leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            simp only [dcCost_node, iha ha, ihb hb]
            congr 2; congr 1; rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]; congr 1; ext p
            simp only [Finset.mem_filter, Finset.mem_product, deleteEdges_adj,
              Set.mem_singleton_iff]
            refine ⟨fun ⟨hp, hadj⟩ => ⟨hp, hadj, fun heq => ?_⟩, fun ⟨hp, hadj, _⟩ => ⟨hp, hadj⟩⟩
            have hvC1 : v ∈ C₁.supp := by
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact (Finset.mem_filter.mp (hT₁_set ▸ hb (h2 ▸ hp.2))).2
              · exact (Finset.mem_filter.mp (hT₁_set ▸ ha (h1 ▸ hp.1))).2
            exact hne12 hvC1.symm
        exact hsame _ (Finset.Subset.refl _)
      have hcost_r : dcCost G (T₂.map Subtype.val) = dcCost C₂.toSimpleGraph T₂ := by
        have hdel : dcCost (G.deleteEdges {s(u, v)}) (T₂.map Subtype.val) =
            dcCost C₂.toSimpleGraph T₂ := (dcCost_induce_map_val _ _ T₂).symm
        rw [← hdel]
        have hsame : ∀ t : BinTree V, t.leafSet ⊆ (T₂.map Subtype.val).leafSet →
            dcCost G t = dcCost (G.deleteEdges {s(u, v)}) t := by
          intro t ht
          induction t with
          | leaf _ => simp
          | node a b iha ihb =>
            have ha : a.leafSet ⊆ (T₂.map Subtype.val).leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            have hb : b.leafSet ⊆ (T₂.map Subtype.val).leafSet :=
              Finset.Subset.trans (by simp [BinTree.leafSet_node]) ht
            simp only [dcCost_node, iha ha, ihb hb]
            congr 2; congr 1; rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]; congr 1; ext p
            simp only [Finset.mem_filter, Finset.mem_product, deleteEdges_adj,
              Set.mem_singleton_iff]
            refine ⟨fun ⟨hp, hadj⟩ => ⟨hp, hadj, fun heq => ?_⟩, fun ⟨hp, hadj, _⟩ => ⟨hp, hadj⟩⟩
            have huC2 : u ∈ C₂.supp := by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (Finset.mem_filter.mp (hT₂_set ▸ ha (h1 ▸ hp.1))).2
              · exact (Finset.mem_filter.mp (hT₂_set ▸ hb (h2 ▸ hp.2))).2
            exact hne12 huC2
        exact hsame _ (Finset.Subset.refl _)
      have hcard_union : ((T₁.map Subtype.val).leafSet ∪ (T₂.map Subtype.val).leafSet).card =
          Fintype.card V := by
        rw [← BinTree.leafSet_node, hT_cl.leafSet_eq_univ, Finset.card_univ]
      have hle_T : dcValue G ≤ dcCost G T := dcValue_le hT_cl
      have hcost_T : dcCost G T = Fintype.card V + dcValue C₁.toSimpleGraph +
          dcValue C₂.toSimpleGraph := by
        simp only [T, dcCost_node, hcut_one, hcard_union, one_mul, hcost_l, hcost_r,
          hT₁.dcCost_eq, hT₂.dcCost_eq]
      have hih1 := ih C₁
      have hih2 := ih C₂
      change dcValue G ≤ Fintype.card V + ((children C₁).eptSum + (children C₂).eptSum)
      omega

/-- Helper: building a chain of EPT edge deletions along an inclusion-wise minimal cut
splitting `G` into connected subgraphs `G[A]` and `G[B]`. -/
private lemma exists_ept_of_minimal_cut_chain {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ)
    (hconnA : (G.induce (A : Set V)).Connected) (hconnB : (G.induce (B : Set V)).Connected)
    (E_A : EdgePartitionTree (G.induce (A : Set V)))
    (E_B : EdgePartitionTree (G.induce (B : Set V))) :
    ∀ (L : List (Sym2 V)), L.Nodup → L ≠ [] →
      (∀ e ∈ L, e ∈ G.edgeSet) →
      (∀ e ∈ G.edgeSet, (∃ u ∈ A, ∃ v ∈ B, e = s(u, v)) ↔ e ∈ L) →
      G.Connected →
      ∃ E : EdgePartitionTree G,
        E.eptSum = L.length * Fintype.card V + E_A.eptSum + E_B.eptSum := by
  classical
  intro L
  induction L generalizing G with
  | nil => intro _ hne; exact absurd rfl hne
  | cons e rest ih =>
    intro hnodup _ hsub hcut hconn
    have heG : e ∈ G.edgeSet := hsub e (List.mem_cons_self ..)
    let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
    cases rest with
    | nil =>
      -- Single edge `e` is the entire cut between `A` and `B`
      have he_ab : ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) := (hcut e heG).mpr (List.mem_cons_self ..)
      rcases he_ab with ⟨u₀, hu₀A, v₀, hv₀B, rfl⟩
      have hreachA : ∀ x ∈ A, ∀ y ∈ A, (G.deleteEdges {s(u₀, v₀)}).Reachable x y := by
        intro x hx y hy
        obtain ⟨p⟩ := hconnA.preconnected ⟨x, hx⟩ ⟨y, hy⟩
        let liftA : G.induce (A : Set V) →g G.deleteEdges {s(u₀, v₀)} :=
          { toFun := Subtype.val
            map_rel' := fun {a b} hab => by
              rw [deleteEdges_adj]
              refine ⟨hab, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Finset.disjoint_left.mp hdisj (h2 ▸ b.2) hv₀B
              · exact Finset.disjoint_left.mp hdisj (h1 ▸ a.2) hv₀B }
        exact ⟨p.map liftA⟩
      have hreachB : ∀ x ∈ B, ∀ y ∈ B, (G.deleteEdges {s(u₀, v₀)}).Reachable x y := by
        intro x hx y hy
        obtain ⟨p⟩ := hconnB.preconnected ⟨x, hx⟩ ⟨y, hy⟩
        let liftB : G.induce (B : Set V) →g G.deleteEdges {s(u₀, v₀)} :=
          { toFun := Subtype.val
            map_rel' := fun {a b} hab => by
              rw [deleteEdges_adj]
              refine ⟨hab, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp hdisj hu₀A (h1 ▸ a.2)
              · exact Finset.disjoint_left.mp hdisj hu₀A (h2 ▸ b.2) }
        exact ⟨p.map liftB⟩
      have hnoAB : ∀ x ∈ A, ∀ y ∈ B, ¬ (G.deleteEdges {s(u₀, v₀)}).Adj x y := by
        intro x hx y hy hadj
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
        have hmem := (hcut s(x, y) hadj.1).mp ⟨x, hx, y, hy, rfl⟩
        exact hadj.2 (List.mem_singleton.mp hmem)
      set CA := (G.deleteEdges {s(u₀, v₀)}).connectedComponentMk u₀
      set CB := (G.deleteEdges {s(u₀, v₀)}).connectedComponentMk v₀
      have hneAB : CA ≠ CB := by
        intro heq
        obtain ⟨p⟩ := ConnectedComponent.exact heq
        suffices ∀ {x y : V} (q : (G.deleteEdges {s(u₀, v₀)}).Walk x y),
            x ∈ A → y ∈ B → False from this p hu₀A hv₀B
        intro x y q hx hy
        induction q with
        | nil => exact Finset.disjoint_left.mp hdisj hx hy
        | @cons x z y hadj q ihq =>
          have hz : z ∈ A ∨ z ∈ B := Finset.mem_union.mp (hcov ▸ Finset.mem_univ z)
          rcases hz with hzA | hzB
          · exact ihq hzA hy
          · exact hnoAB x hx z hzB hadj
      have hCA_supp : ∀ w : V, w ∈ CA.supp ↔ w ∈ A := by
        intro w
        simp only [ConnectedComponent.mem_supp_iff]
        constructor
        · intro hw
          have hmem : w ∈ A ∨ w ∈ B := Finset.mem_union.mp (hcov ▸ Finset.mem_univ w)
          rcases hmem with hwA | hwB
          · exact hwA
          · exact absurd (hw.symm.trans (ConnectedComponent.sound (hreachB w hwB v₀ hv₀B))) hneAB
        · intro hwA
          exact ConnectedComponent.sound (hreachA w hwA u₀ hu₀A)
      have hCB_supp : ∀ w : V, w ∈ CB.supp ↔ w ∈ B := by
        intro w
        simp only [ConnectedComponent.mem_supp_iff]
        constructor
        · intro hw
          have hmem : w ∈ A ∨ w ∈ B := Finset.mem_union.mp (hcov ▸ Finset.mem_univ w)
          rcases hmem with hwA | hwB
          · exact absurd ((ConnectedComponent.sound (hreachA w hwA u₀ hu₀A)).symm.trans hw) hneAB
          · exact hwB
        · intro hwB
          exact ConnectedComponent.sound (hreachB w hwB v₀ hv₀B)
      have hall : ∀ C : (G.deleteEdges {s(u₀, v₀)}).ConnectedComponent, C = CA ∨ C = CB := by
        intro C
        refine C.ind fun w => ?_
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with hwA | hwB
        · exact Or.inl ((hCA_supp w).mpr hwA)
        · exact Or.inr ((hCB_supp w).mpr hwB)
      let φA : G.induce (A : Set V) ≃g CA.toSimpleGraph :=
        { toFun := fun x => ⟨x.1, (hCA_supp x.1).mpr x.2⟩
          invFun := fun y => ⟨y.1, (hCA_supp y.1).mp y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {a b} => by
            change (G.deleteEdges {s(u₀, v₀)}).Adj a.1 b.1 ↔ G.Adj a.1 b.1
            rw [deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨And.left, fun hadj => ⟨hadj, fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Finset.disjoint_left.mp hdisj (h2 ▸ b.2) hv₀B
              · exact Finset.disjoint_left.mp hdisj (h1 ▸ a.2) hv₀B⟩⟩ }
      let φB : G.induce (B : Set V) ≃g CB.toSimpleGraph :=
        { toFun := fun x => ⟨x.1, (hCB_supp x.1).mpr x.2⟩
          invFun := fun y => ⟨y.1, (hCB_supp y.1).mp y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {a b} => by
            change (G.deleteEdges {s(u₀, v₀)}).Adj a.1 b.1 ↔ G.Adj a.1 b.1
            rw [deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨And.left, fun hadj => ⟨hadj, fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp hdisj hu₀A (h1 ▸ a.2)
              · exact Finset.disjoint_left.mp hdisj hu₀A (h2 ▸ b.2)⟩⟩ }
      let children : ∀ C : (G.deleteEdges {s(u₀, v₀)}).ConnectedComponent,
          EdgePartitionTree C.toSimpleGraph := fun C =>
        if h1 : C = CA then h1 ▸ E_A.mapIso φA
        else
          have h2 : C = CB := (hall C).resolve_left h1
          h2 ▸ E_B.mapIso φB
      refine ⟨.node s(u₀, v₀) heG hconn children, ?_⟩
      rw [EdgePartitionTree.eptSum_node]
      have huniv : (Finset.univ : Finset (G.deleteEdges {s(u₀, v₀)}).ConnectedComponent) =
          {CA, CB} := by
        ext C; simp [hall C]
      rw [huniv, Finset.sum_pair hneAB]
      have h1 : (have : Fintype CA := Fintype.ofFinite _; (children CA).eptSum) = E_A.eptSum := by
        let _ : Fintype CA := Fintype.ofFinite _
        simp only [children, ↓reduceDIte]
        exact E_A.eptSum_mapIso φA
      have h2 : (have : Fintype CB := Fintype.ofFinite _; (children CB).eptSum) = E_B.eptSum := by
        let _ : Fintype CB := Fintype.ofFinite _
        have hne' : CB ≠ CA := hneAB.symm
        simp only [children, hne', ↓reduceDIte]
        exact E_B.eptSum_mapIso φB
      rw [h1, h2]
      simp only [List.length_singleton, one_mul]
      omega
    | cons e' tail =>
      -- At least two edges remain, so `G - e` is still connected!
      let G' := G.deleteEdges {e}
      have he'_in : e' ∈ G.edgeSet := hsub e' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have he'_ne : e' ≠ e := by
        intro heq
        rw [List.nodup_cons] at hnodup
        exact hnodup.1 (heq ▸ List.mem_cons_self ..)
      have he'_G' : e' ∈ G'.edgeSet := by
        rcases e' with ⟨x, y⟩
        rw [SimpleGraph.mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨he'_in, he'_ne⟩
      have he'_ab : ∃ u ∈ A, ∃ v ∈ B, e' = s(u, v) :=
        (hcut e' he'_in).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rcases he'_ab with ⟨u₁, hu₁A, v₁, hv₁B, he'_eq⟩
      have hG'_indA : G'.induce (A : Set V) = G.induce (A : Set V) := by
        ext a b
        change (G.deleteEdges {e}).Adj a.1 b.1 ↔ G.Adj a.1 b.1
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨And.left, fun hadj => ⟨hadj, fun heq => ?_⟩⟩
        rcases (hcut e heG).mpr (List.mem_cons_self ..) with ⟨x, hxA, y, hyB, rfl⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp hdisj (h2 ▸ b.2) hyB
        · exact Finset.disjoint_left.mp hdisj (h1 ▸ a.2) hyB
      have hG'_indB : G'.induce (B : Set V) = G.induce (B : Set V) := by
        ext a b
        change (G.deleteEdges {e}).Adj a.1 b.1 ↔ G.Adj a.1 b.1
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨And.left, fun hadj => ⟨hadj, fun heq => ?_⟩⟩
        rcases (hcut e heG).mpr (List.mem_cons_self ..) with ⟨x, hxA, y, hyB, rfl⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Finset.disjoint_left.mp hdisj hxA (h1 ▸ a.2)
        · exact Finset.disjoint_left.mp hdisj hxA (h2 ▸ b.2)
      have hconnA' : (G'.induce (A : Set V)).Connected := hG'_indA ▸ hconnA
      have hconnB' : (G'.induce (B : Set V)).Connected := hG'_indB ▸ hconnB
      have hconn' : G'.Connected := by
        have hreachA : ∀ x ∈ A, ∀ y ∈ A, G'.Reachable x y := by
          intro x hx y hy
          obtain ⟨p⟩ := hconnA'.preconnected ⟨x, hx⟩ ⟨y, hy⟩
          exact ⟨p.map (Embedding.induce (A : Set V)).toHom⟩
        have hreachB : ∀ x ∈ B, ∀ y ∈ B, G'.Reachable x y := by
          intro x hx y hy
          obtain ⟨p⟩ := hconnB'.preconnected ⟨x, hx⟩ ⟨y, hy⟩
          exact ⟨p.map (Embedding.induce (B : Set V)).toHom⟩
        have huv : G'.Adj u₁ v₁ := by
          rw [he'_eq] at he'_G'
          exact he'_G'
        exact
          { preconnected := fun x y => by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with hxA | hxB <;>
                rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ y) with hyA | hyB
              · exact hreachA x hxA y hyA
              · exact (hreachA x hxA u₁ hu₁A).trans (huv.reachable.trans (hreachB v₁ hv₁B y hyB))
              · exact (hreachB x hxB v₁ hv₁B).trans
                  (huv.symm.reachable.trans (hreachA u₁ hu₁A y hyA))
              · exact hreachB x hxB y hyB
            nonempty := hconn.nonempty }
      have hsub' : ∀ f ∈ e' :: tail, f ∈ G'.edgeSet := by
        intro f hf
        have hfG : f ∈ G.edgeSet := hsub f (List.mem_cons_of_mem _ hf)
        have hfne : f ≠ e := by
          intro heq
          rw [List.nodup_cons] at hnodup
          exact hnodup.1 (heq ▸ hf)
        rcases f with ⟨a, b⟩
        rw [SimpleGraph.mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hfG, hfne⟩
      have hcut' : ∀ f ∈ G'.edgeSet, (∃ u ∈ A, ∃ v ∈ B, f = s(u, v)) ↔ f ∈ e' :: tail := by
        intro f hf
        rcases f with ⟨a, b⟩
        rw [SimpleGraph.mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hf
        have h1 := hcut s(a, b) hf.1
        rw [List.mem_cons] at h1
        exact h1.trans ⟨fun h => h.resolve_left hf.2, Or.inr⟩
      have hnodup' : (e' :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      let E_A' : EdgePartitionTree (G'.induce (A : Set V)) := hG'_indA.symm ▸ E_A
      let E_B' : EdgePartitionTree (G'.induce (B : Set V)) := hG'_indB.symm ▸ E_B
      obtain ⟨E', hE'⟩ := ih hconnA' hconnB' E_A' E_B' hnodup' (List.cons_ne_nil _ _) hsub' hcut'
        hconn'
      have hcast_sum : ∀ {W : Type u} [Fintype W] {H₁ H₂ : SimpleGraph W} (h : H₁ = H₂)
          (E : EdgePartitionTree H₁), (h ▸ E).eptSum = E.eptSum := by
        intro W _ H₁ H₂ h E; subst h; rfl
      have hEA'_sum : E_A'.eptSum = E_A.eptSum := hcast_sum hG'_indA.symm E_A
      have hEB'_sum : E_B'.eptSum = E_B.eptSum := hcast_sum hG'_indB.symm E_B
      obtain ⟨v₀⟩ := hconn.nonempty
      set C₀ := G'.connectedComponentMk v₀
      have huniq : ∀ C : G'.ConnectedComponent, C = C₀ := fun C =>
        C.ind fun w => ConnectedComponent.sound (hconn'.preconnected w v₀)
      let φC : ∀ C : G'.ConnectedComponent, G' ≃g C.toSimpleGraph := fun C =>
        { toFun := fun w =>
            ⟨w, (huniq C).symm ▸ ConnectedComponent.sound (hconn'.preconnected w v₀)⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨.node e heG hconn (fun C => E'.mapIso (φC C)), ?_⟩
      rw [EdgePartitionTree.eptSum_node]
      have hsum : ∑ C : G'.ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _; (E'.mapIso (φC C)).eptSum) =
          (have : Fintype C₀ := Fintype.ofFinite _; (E'.mapIso (φC C₀)).eptSum) := by
        rw [Finset.sum_eq_single C₀]
        · intro C _ hne; exact absurd (huniq C) hne
        · intro h; exact absurd (Finset.mem_univ C₀) h
      rw [hsum]
      let _ : Fintype C₀ := Fintype.ofFinite _
      change Fintype.card V + (E'.mapIso (φC C₀)).eptSum = _
      rw [E'.eptSum_mapIso (φC C₀), hE', hEA'_sum, hEB'_sum]
      simp only [List.length_cons, Nat.add_mul, one_mul]
      omega

/-- **Theorem** (`thm:eptsum`, equivalence part, `main.tex:394-397`):
for every connected finite graph `G`, `EPT-sum(G) = DC-value(G)`. -/
theorem eptSum_eq_dcValue {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    eptSum G = dcValue G := by
  classical
  apply le_antisymm
  · suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
        H.Connected → Fintype.card W ≤ n → eptSum H ≤ dcValue H from
      this (Fintype.card V) G hG le_rfl
    intro n
    induction n with
    | zero =>
      intro W _ H hH hn
      obtain ⟨w⟩ := hH.nonempty
      have := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
    | succ n ih =>
      intro W _ H hH hn
      have : Nonempty W := hH.nonempty
      obtain ⟨T, hT⟩ := exists_isOptimalClusteringTree H
      rw [← hT.dcCost_eq]
      cases T with
      | leaf v =>
        have : Subsingleton W := ⟨fun a b => by
          have ha := hT.isClusteringTree.mem_leafList a
          have hb := hT.isClusteringTree.mem_leafList b
          simp only [BinTree.leafList_leaf, List.mem_singleton] at ha hb
          exact ha.trans hb.symm⟩
        rw [eptSum_of_subsingleton]
        exact Nat.zero_le _
      | node l r =>
        have hl_conn : (H.induce (l.leafSet : Set W)).Connected :=
          optimal_subtree_connected hH hT (.left .hole r) l rfl
        have hr_conn : (H.induce (r.leafSet : Set W)).Connected :=
          optimal_subtree_connected hH hT (.right l .hole) r rfl
        have hdisj : Disjoint l.leafSet r.leafSet :=
          BinTree.disjoint_leafSet_of_nodup hT.isClusteringTree.nodup
        have hcov : l.leafSet ∪ r.leafSet = Finset.univ := by
          rw [← BinTree.leafSet_node]
          exact hT.isClusteringTree.leafSet_eq_univ
        have hl_card : Fintype.card (l.leafSet : Set W) = l.leafSet.card :=
          Fintype.card_coe l.leafSet
        have hr_card : Fintype.card (r.leafSet : Set W) = r.leafSet.card :=
          Fintype.card_coe r.leafSet
        have hcard_sum : l.leafSet.card + r.leafSet.card = Fintype.card W := by
          rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
        have hl_pos : 0 < l.leafSet.card := Finset.card_pos.mpr l.leafSet_nonempty
        have hr_pos : 0 < r.leafSet.card := Finset.card_pos.mpr r.leafSet_nonempty
        have hih_l := ih (H.induce (l.leafSet : Set W)) hl_conn (by omega)
        have hih_r := ih (H.induce (r.leafSet : Set W)) hr_conn (by omega)
        obtain ⟨E_l, hE_l⟩ := exists_eptSum_eq hl_conn
        obtain ⟨E_r, hE_r⟩ := exists_eptSum_eq hr_conn
        let F : Finset (Sym2 W) := H.edgeFinset.filter (fun e =>
          ∃ u ∈ l.leafSet, ∃ v ∈ r.leafSet, e = s(u, v))
        have hF_card : F.card = cutEdgeCount H l.leafSet r.leafSet := by
          rw [cutEdgeCount_eq_card]
          symm
          refine Finset.card_bij (fun (p : W × W) _ => s(p.1, p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product] at hp
            exact Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exact absurd (h1 ▸ hp₁.1.1) (fun ha => Finset.disjoint_left.mp hdisj ha hp₂.1.2)
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heH, u, hu, v, hv, rfl⟩
            exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
              H.mem_edgeFinset.mp heH⟩, rfl⟩
        have hF_ne : F.Nonempty := by
          rw [← Finset.card_pos, hF_card, cutEdgeCount_pos_iff]
          obtain ⟨a, ha⟩ := l.leafSet_nonempty
          obtain ⟨b, hb⟩ := r.leafSet_nonempty
          obtain ⟨p⟩ := hH.preconnected a b
          suffices ∀ {x y : W} (q : H.Walk x y), x ∈ l.leafSet → y ∈ r.leafSet →
              ∃ u ∈ l.leafSet, ∃ v ∈ r.leafSet, H.Adj u v from this p ha hb
          intro x y q hx hy
          induction q with
          | nil => exact absurd hy (Finset.disjoint_left.mp hdisj hx)
          | @cons x z y hadj q ihq =>
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ z) with hzL | hzR
            · exact ihq hzL hy
            · exact ⟨x, hx, z, hzR, hadj⟩
        let L := F.toList
        have hL_ne : L ≠ [] := by
          intro h
          obtain ⟨e, he⟩ := hF_ne
          have hmem : e ∈ L := Finset.mem_toList.mpr he
          rw [h] at hmem
          exact List.not_mem_nil hmem
        have hL_len : L.length = cutEdgeCount H l.leafSet r.leafSet := by
          rw [Finset.length_toList, hF_card]
        obtain ⟨E, hE⟩ := exists_ept_of_minimal_cut_chain
          hdisj hcov hl_conn hr_conn E_l E_r L (Finset.nodup_toList F) hL_ne
          (fun e he => H.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_toList.mp he)).1)
          (fun e he => by
            simp only [L, Finset.mem_toList, F, Finset.mem_filter, H.mem_edgeFinset.mpr he,
              true_and])
          hH
        have hl_opt := IsOptimalClusteringTree.subtree (C := .left .hole r) (t := l) hT
        have hr_opt := IsOptimalClusteringTree.subtree (C := .right l .hole) (t := r) hT
        have hdl : dcValue (H.induce (l.leafSet : Set W)) = dcCost H l := by
          rw [← hl_opt.dcCost_eq, dcCost_induce_map_val, map_val_liftSubtree]
        have hdr : dcValue (H.induce (r.leafSet : Set W)) = dcCost H r := by
          rw [← hr_opt.dcCost_eq, dcCost_induce_map_val, map_val_liftSubtree]
        have hcard_cov : (l.leafSet ∪ r.leafSet).card = Fintype.card W := by
          rw [hcov, Finset.card_univ]
        calc eptSum H ≤ E.eptSum := eptSum_le E
          _ = L.length * Fintype.card W + E_l.eptSum + E_r.eptSum := hE
          _ = cutEdgeCount H l.leafSet r.leafSet * (l.leafSet ∪ r.leafSet).card +
              eptSum (H.induce (l.leafSet : Set W)) +
              eptSum (H.induce (r.leafSet : Set W)) := by
              rw [hL_len, hcard_cov, hE_l, hE_r]
          _ ≤ cutEdgeCount H l.leafSet r.leafSet * (l.leafSet ∪ r.leafSet).card +
              dcCost H l + dcCost H r := by omega
          _ = dcCost H (.node l r) := (dcCost_node H l r).symm
  · obtain ⟨E, hE⟩ := exists_eptSum_eq hG
    rw [← hE]
    exact dcValue_le_eptSum_tree E

end Papers.arxiv_2105_12093
