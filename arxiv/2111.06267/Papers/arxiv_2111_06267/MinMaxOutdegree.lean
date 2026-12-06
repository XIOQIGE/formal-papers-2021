module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.NeighborhoodDiversity
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Minimum Maximum Outdegree and its W[1]-Hardness by Treewidth

This module formalizes the **Minimum Maximum Outdegree** problem with unary edge weights and
unary bound `r` (`main.tex:683–700`) and proves unconditionally under standard Lean axioms that it
is `W[1]`-hard parameterized by the treewidth of the input graph, by an explicit FPT-reduction from
`Cslib.Complexity.Clique` (`Clique_wHard`).

## Main definitions

* `MinMaxOutdegreeInstance`, `encMinMaxOutdegreeInstance`: graph with unary-encoded edge weights
  and unary target `r`.
* `MinMaxOutdegree`: the language of positively weighted instances admitting an orientation with
  weighted outdegree at most `r` at every vertex.
* `isTree_of_parent_lt`: general lemma showing a parent map `parent i < i` on `Fin (n + 1)` forms
  a tree.
* `cliqueToMMO`: Szeider-style FPT-reduction from `Clique` to `MinMaxOutdegree` with core size and
  treewidth bounded by `3 * m ^ 2 + m + 4`.

## Main results

* `MinMaxOutdegree_wHard`: `WHard 1 encMinMaxOutdegreeInstance (fun x => x.toSimpleGraph.treewidth)
  MinMaxOutdegree`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM Cslib.Complexity

/-! ### Universal finite rooted-tree lemma -/

section ParentTree

/-- A graph on `Fin (N + 1)` induced by edges `{i, parent i}` with `parent 0 = 0` and
`parent i < i` for `i ≠ 0` is a tree. -/
theorem isTree_of_parent_lt {N : ℕ} (parent : Fin (N + 1) → Fin (N + 1))
    (hparent0 : parent 0 = 0)
    (hparent : ∀ i : Fin (N + 1), i ≠ 0 → (parent i).val < i.val) :
    (SimpleGraph.fromRel fun i j : Fin (N + 1) => parent i = j).IsTree := by
  let T : SimpleGraph (Fin (N + 1)) := SimpleGraph.fromRel fun i j => parent i = j
  have hadj_iff : ∀ a b : Fin (N + 1), T.Adj a b ↔ a ≠ b ∧ (parent a = b ∨ parent b = a) := by
    intro a b; exact SimpleGraph.fromRel_adj _ _ _
  have hconn : T.Connected := by
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ k : ℕ, ∀ v : Fin (N + 1), v.val ≤ k → T.Reachable v 0 by
      exact (h0 a.val a le_rfl).trans (h0 b.val b le_rfl).symm
    intro k
    induction k with
    | zero =>
      intro v hv
      have hv0 : v = 0 := Fin.ext (by simp [Nat.le_zero.mp hv])
      subst hv0; exact Reachable.refl _
    | succ k ih =>
      intro v hv
      by_cases hv0 : v = 0
      · subst hv0; exact Reachable.refl _
      · have hp : (parent v).val ≤ k := by have := hparent v hv0; omega
        have hadj : T.Adj v (parent v) := (hadj_iff _ _).mpr ⟨fun h => by
          have := hparent v hv0; have hve := congrArg Fin.val h; omega, Or.inl rfl⟩
        exact hadj.reachable.trans (ih (parent v) hp)
  refine ⟨hconn, fun v c hc => ?_⟩
  let S : Finset ℕ := (c.support.map Fin.val).toFinset
  have hSne : S.Nonempty :=
    ⟨v.val, List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, c.start_mem_support, rfl⟩)⟩
  let M : ℕ := S.max' hSne
  have hM_mem := List.mem_map.mp (List.mem_toFinset.mp (S.max'_mem hSne))
  obtain ⟨vmax, hvmax_mem, hvmax_val⟩ := hM_mem
  have hvmax_le : ∀ w ∈ c.support, w.val ≤ vmax.val := fun w hw => by
    rw [hvmax_val]
    exact Finset.le_max' S w.val (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))
  let c' := c.rotate vmax hvmax_mem
  have hc'_cycle : c'.IsCycle := hc.rotate hvmax_mem
  have hlen : 3 ≤ c'.length := hc'_cycle.three_le_length
  let u₁ := c'.getVert 1
  let u₂ := c'.getVert (c'.length - 1)
  have hu₁_adj : T.Adj vmax u₁ := by
    have h := c'.adj_getVert_succ (i := 0) (by omega)
    simp only [c', Walk.getVert_zero] at h
    exact h
  have hu₂_adj : T.Adj u₂ vmax := by
    have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    have heq : c'.getVert (c'.length - 1 + 1) = vmax := by
      rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length]
    rwa [heq] at h
  have hu₁_mem : u₁ ∈ c.support :=
    (c.mem_support_rotate_iff vmax hvmax_mem).mp (Walk.getVert_mem_support _ _)
  have hu₂_mem : u₂ ∈ c.support :=
    (c.mem_support_rotate_iff vmax hvmax_mem).mp (Walk.getVert_mem_support _ _)
  have hu₁_ne : u₁ ≠ vmax := hu₁_adj.ne.symm
  have hu₂_ne : u₂ ≠ vmax := hu₂_adj.ne
  have hu₁₂_ne : u₁ ≠ u₂ := by
    have htail : c'.support.tail.Nodup := hc'_cycle.support_nodup
    intro h
    have hi1 : 1 ≤ c'.length := by omega
    have hi2 : c'.length - 1 ≤ c'.length := by omega
    have hsupp_len : c'.support.length = c'.length + 1 := Walk.length_support c'
    have hlen_tail : c'.support.tail.length = c'.length := by
      rw [List.length_tail, hsupp_len]; omega
    have ht1 : 0 < c'.support.tail.length := by omega
    have ht2 : c'.length - 2 < c'.support.tail.length := by omega
    have hg1 : c'.support.tail[0]'ht1 = u₁ := by
      rw [List.getElem_tail]
      exact (c'.getVert_eq_support_getElem hi1).symm
    have hg2 : c'.support.tail[c'.length - 2]'ht2 = u₂ := by
      rw [List.getElem_tail]
      have hs : c'.length - 2 + 1 = c'.length - 1 := by omega
      have heq_idx :
          c'.support[c'.length - 2 + 1]'(by omega) = c'.support[c'.length - 1]'(by omega) := by
        congr 1
      rw [heq_idx]
      exact (c'.getVert_eq_support_getElem hi2).symm
    have helem : c'.support.tail[0]'ht1 = c'.support.tail[c'.length - 2]'ht2 := by
      rw [hg1, hg2, h]
    have hinj := (htail.getElem_inj_iff).mp helem
    omega
  have hu₁_lt : u₁.val < vmax.val :=
    lt_of_le_of_ne (hvmax_le u₁ hu₁_mem) (fun heq => hu₁_ne (Fin.ext heq))
  have hu₂_lt : u₂.val < vmax.val :=
    lt_of_le_of_ne (hvmax_le u₂ hu₂_mem) (fun heq => hu₂_ne (Fin.ext heq))
  have hp1 : parent vmax = u₁ := by
    rcases (hadj_iff vmax u₁).mp hu₁_adj with ⟨_, h | h⟩
    · exact h
    · exfalso
      by_cases h0 : u₁ = 0
      · rw [h0] at h hu₁_lt; rw [hparent0] at h; rw [← h] at hu₁_lt; exact Nat.lt_irrefl _ hu₁_lt
      · have := hparent u₁ h0; have := congrArg Fin.val h; omega
  have hp2 : parent vmax = u₂ := by
    rcases (hadj_iff u₂ vmax).mp hu₂_adj with ⟨_, h | h⟩
    · exfalso
      by_cases h0 : u₂ = 0
      · rw [h0] at h hu₂_lt; rw [hparent0] at h; rw [← h] at hu₂_lt; exact Nat.lt_irrefl _ hu₂_lt
      · have := hparent u₂ h0; have := congrArg Fin.val h; omega
    · exact h
  exact hu₁₂_ne (hp1.symm.trans hp2)

end ParentTree

/-! ### Minimum Maximum Outdegree problem and encoding -/

section MinMaxOutdegreeDefs

/-- An instance `(graph, weights, r)` of **Minimum Maximum Outdegree** (`main.tex:684–691`),
with edge weights and outdegree target `r` encoded in unary. -/
@[ext]
structure MinMaxOutdegreeInstance where
  /-- The underlying finite graph. -/
  graph : Cslib.Complexity.Graph
  /-- Edge weights aligned by index with `graph.edges`, encoded in unary. -/
  weights : List ℕ
  /-- Target maximum weighted outdegree, encoded in unary. -/
  r : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `MinMaxOutdegreeInstance` with `weights` and `r` in unary (`encUnary`). -/
enc_structure encMinMaxOutdegreeInstance : MinMaxOutdegreeInstance where
  graph : encGraph,
  weights : (encList encUnary),
  r : encUnary

attribute [local fun_prop] encMinMaxOutdegreeInstance_graph_polyTime
  encMinMaxOutdegreeInstance_weights_polyTime
  encMinMaxOutdegreeInstance_r_polyTime
  encMinMaxOutdegreeInstance_mk_polyTime

/-- The underlying `SimpleGraph` on the declared vertices of a `MinMaxOutdegreeInstance`. -/
@[expose] def MinMaxOutdegreeInstance.toSimpleGraph (x : MinMaxOutdegreeInstance) :
    SimpleGraph {v // v ∈ x.graph.vertices} :=
  x.graph.induced

/-- The `Fin n`-indexed version of `x.toSimpleGraph`. -/
@[expose] def MinMaxOutdegreeInstance.finGraph (x : MinMaxOutdegreeInstance) :
    SimpleGraph (Fin x.graph.distinctVertices.length) :=
  x.graph.induced.comap x.graph.vertexEquiv

/-- Canonical graph isomorphism between `x.finGraph` and `x.toSimpleGraph`. -/
@[expose] def MinMaxOutdegreeInstance.finGraphIso (x : MinMaxOutdegreeInstance) :
    x.finGraph ≃g x.toSimpleGraph :=
  SimpleGraph.Iso.comap x.graph.vertexEquiv x.graph.induced

/-- Weight of the unordered edge `{u, v}` read from `x.graph.edges` and `x.weights`. -/
@[expose] def MinMaxOutdegreeInstance.edgeWeight (x : MinMaxOutdegreeInstance) (u v : ℕ) : ℕ :=
  let idxs := (List.range x.graph.edges.length).filter fun idx =>
    let e := x.graph.edges.getD idx (0, 0)
    decide (e = (u, v) ∨ e = (v, u))
  match idxs.head? with
  | some idx => x.weights.getD idx 0
  | none => 0

theorem MinMaxOutdegreeInstance.edgeWeight_comm (x : MinMaxOutdegreeInstance) (u v : ℕ) :
    x.edgeWeight u v = x.edgeWeight v u := by
  unfold edgeWeight
  have hfilt :
      ((List.range x.graph.edges.length).filter fun idx =>
          decide (x.graph.edges.getD idx (0, 0) = (u, v) ∨
            x.graph.edges.getD idx (0, 0) = (v, u))) =
        ((List.range x.graph.edges.length).filter fun idx =>
          decide (x.graph.edges.getD idx (0, 0) = (v, u) ∨
            x.graph.edges.getD idx (0, 0) = (u, v))) := by
    congr 1; funext idx; simp [or_comm]
  rw [hfilt]

/-- Weight function indexed by `Fin x.graph.distinctVertices.length`. -/
@[expose] def MinMaxOutdegreeInstance.finWeight (x : MinMaxOutdegreeInstance)
    (i j : Fin x.graph.distinctVertices.length) : ℕ :=
  x.edgeWeight (x.finGraphIso i).val (x.finGraphIso j).val

/-- Weighted orientation condition: `dir` chooses one direction per edge, and every vertex has
weighted outdegree at most `r`. -/
@[expose] def IsWeightedOrientation {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℕ)
    (r : ℕ) (dir : V → V → Bool) : Prop :=
  let _ := Classical.decRel G.Adj
  (∀ u v : V, G.Adj u v → dir u v = !dir v u) ∧
  ∀ u : V, (∑ v ∈ Finset.univ.filter (fun v => G.Adj u v ∧ dir u v = true), w u v) ≤ r

/-- Validity of positive integral weights and positive bound `r`. -/
@[expose] def MinMaxOutdegreeInstance.ValidWeights (x : MinMaxOutdegreeInstance) : Prop :=
  1 ≤ x.r ∧ ∀ u v : {v // v ∈ x.graph.vertices},
    x.toSimpleGraph.Adj u v → 1 ≤ x.edgeWeight u.val v.val

/-- The **Minimum Maximum Outdegree** decision problem (`main.tex:684–691`). -/
@[expose] def MinMaxOutdegree : Set MinMaxOutdegreeInstance :=
  {x | x.ValidWeights ∧
    ∃ dir : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → Bool,
      IsWeightedOrientation x.toSimpleGraph (fun u v => x.edgeWeight u.val v.val) x.r dir}

/-- Characterization of `MinMaxOutdegree` on `x.finGraph`. -/
theorem mem_MinMaxOutdegree_iff_finGraph (x : MinMaxOutdegreeInstance) :
    x ∈ MinMaxOutdegree ↔
      (1 ≤ x.r ∧ ∀ i j : Fin x.graph.distinctVertices.length,
        x.finGraph.Adj i j → 1 ≤ x.finWeight i j) ∧
      ∃ dir : Fin x.graph.distinctVertices.length → Fin x.graph.distinctVertices.length → Bool,
        IsWeightedOrientation x.finGraph x.finWeight x.r dir := by
  classical
  have hval : x.ValidWeights ↔
      (1 ≤ x.r ∧ ∀ i j : Fin x.graph.distinctVertices.length,
        x.finGraph.Adj i j → 1 ≤ x.finWeight i j) := by
    refine and_congr_right fun _ =>
      ⟨fun h i j hij => h _ _ (x.finGraphIso.map_adj_iff.mpr hij), ?_⟩
    intro h u v huv
    have hij := h (x.finGraphIso.symm u) (x.finGraphIso.symm v)
      (x.finGraphIso.symm.map_adj_iff.mpr huv)
    simpa [MinMaxOutdegreeInstance.finWeight, x.finGraphIso.apply_symm_apply] using hij
  have hori : (∃ dir, IsWeightedOrientation x.toSimpleGraph
        (fun u v => x.edgeWeight u.val v.val) x.r dir) ↔
      ∃ dir, IsWeightedOrientation x.finGraph x.finWeight x.r dir := by
    constructor
    · rintro ⟨dir, hdir, hdeg⟩
      refine ⟨fun i j => dir (x.finGraphIso i) (x.finGraphIso j),
        fun i j hij => hdir _ _ (x.finGraphIso.map_adj_iff.mpr hij), ?_⟩
      intro i
      have hcard :
          (∑ j ∈ Finset.univ.filter
              (fun j => x.finGraph.Adj i j ∧ dir (x.finGraphIso i) (x.finGraphIso j) = true),
            x.finWeight i j) =
          ∑ v ∈ Finset.univ.filter
              (fun v => x.toSimpleGraph.Adj (x.finGraphIso i) v ∧ dir (x.finGraphIso i) v = true),
            x.edgeWeight (x.finGraphIso i).val v.val := by
        refine Finset.sum_bij (fun j _ => x.finGraphIso j) ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.finGraphIso.map_adj_iff.mpr h1, h2⟩
        · intro a _ b _ hab; exact x.finGraphIso.injective hab
        · intro v hv
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hv
          exact ⟨x.finGraphIso.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using x.finGraphIso.symm.map_adj_iff.mpr h1, by simpa using h2⟩,
            x.finGraphIso.apply_symm_apply v⟩
        · intro j _; rfl
      rw [hcard]; exact hdeg (x.finGraphIso i)
    · rintro ⟨dir, hdir, hdeg⟩
      refine ⟨fun u v => dir (x.finGraphIso.symm u) (x.finGraphIso.symm v),
        fun u v huv => hdir _ _ (x.finGraphIso.symm.map_adj_iff.mpr huv), ?_⟩
      intro u
      have hsum :
          (∑ v ∈ Finset.univ.filter (fun v => x.toSimpleGraph.Adj u v ∧
              dir (x.finGraphIso.symm u) (x.finGraphIso.symm v) = true),
              x.edgeWeight u.val v.val) =
          ∑ j ∈ Finset.univ.filter (fun j => x.finGraph.Adj (x.finGraphIso.symm u) j ∧
              dir (x.finGraphIso.symm u) j = true),
              x.finWeight (x.finGraphIso.symm u) j := by
        refine Finset.sum_bij (fun v _ => x.finGraphIso.symm v) ?_ ?_ ?_ ?_
        · intro v hv
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            x.finGraphIso.symm.map_adj_iff.mpr h1, h2⟩
        · intro a _ b _ hab; exact x.finGraphIso.symm.injective hab
        · intro j hj
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
          exact ⟨x.finGraphIso j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using x.finGraphIso.map_adj_iff.mpr h1, by simpa using h2⟩,
            x.finGraphIso.symm_apply_apply j⟩
        · intro v _
          simp [MinMaxOutdegreeInstance.finWeight, x.finGraphIso.apply_symm_apply]
      rw [hsum]; exact hdeg (x.finGraphIso.symm u)
  exact and_congr hval hori

end MinMaxOutdegreeDefs

/-! ### Explicit reduction from `Clique` to bounded-treewidth `MinMaxOutdegree` -/

section CliqueToMMO

/-- Trivial single-vertex YES instance of `MinMaxOutdegree` with `r = 3` and `treewidth = 0`. -/
@[expose] def mmoYesInstance : MinMaxOutdegreeInstance :=
  ⟨⟨[0], []⟩, [], 3⟩

/-- Fixed 5-vertex `K_5` NO instance of `MinMaxOutdegree` with all edge weights `2` and `r = 3`. -/
@[expose] def mmoNoInstance : MinMaxOutdegreeInstance :=
  ⟨⟨[0, 1, 2, 3, 4],
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]⟩,
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 3⟩

theorem mmoYesInstance_mem : mmoYesInstance ∈ MinMaxOutdegree := by
  refine ⟨⟨by decide, fun u v huv => ?_⟩, fun _ _ => false, ?_, fun u => by simp⟩
  · exfalso
    rw [MinMaxOutdegreeInstance.toSimpleGraph, Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
    simp [mmoYesInstance] at huv
  · intro u v huv
    exfalso
    rw [MinMaxOutdegreeInstance.toSimpleGraph, Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
    simp [mmoYesInstance] at huv

theorem mmoYesInstance_treewidth : mmoYesInstance.toSimpleGraph.treewidth ≤ 0 := by
  have hcard : Nat.card {v // v ∈ mmoYesInstance.graph.vertices} = 1 := by
    simp [mmoYesInstance]
  exact (treewidth_le_natCard_sub_one _).trans (by omega)

theorem mmoNoInstance_not_mem : mmoNoInstance ∉ MinMaxOutdegree := by
  rintro ⟨_, dir, hdir, hdeg⟩
  have hmem_lt : ∀ v : {v // v ∈ mmoNoInstance.graph.vertices}, v.val < 5 := by
    rintro ⟨v, hv⟩
    simp only [mmoNoInstance, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
  have hadj_fin : ∀ a b : Fin 5, a ≠ b →
      (a.val, b.val) ∈ mmoNoInstance.graph.edges ∨
      (b.val, a.val) ∈ mmoNoInstance.graph.edges := by
    decide
  have hadj : ∀ u v : {v // v ∈ mmoNoInstance.graph.vertices},
      u ≠ v → mmoNoInstance.toSimpleGraph.Adj u v := by
    intro u v huv
    rw [MinMaxOutdegreeInstance.toSimpleGraph, Graph.induced_adj, Graph.toSimpleGraph_adj]
    refine ⟨fun h => huv (Subtype.ext h), ?_⟩
    exact hadj_fin ⟨u.val, hmem_lt u⟩ ⟨v.val, hmem_lt v⟩
      (fun h => huv (Subtype.ext (congrArg Fin.val h)))
  have hw2_fin : ∀ a b : Fin 5, a ≠ b → mmoNoInstance.edgeWeight a.val b.val = 2 := by
    decide
  have hw2 : ∀ u v : {v // v ∈ mmoNoInstance.graph.vertices},
      u ≠ v → mmoNoInstance.edgeWeight u.val v.val = 2 := by
    intro u v huv
    exact hw2_fin ⟨u.val, hmem_lt u⟩ ⟨v.val, hmem_lt v⟩
      (fun h => huv (Subtype.ext (congrArg Fin.val h)))
  let eV : {v // v ∈ mmoNoInstance.graph.vertices} ≃ Fin 5 :=
    { toFun := fun v => ⟨v.val, hmem_lt v⟩
      invFun := fun i => ⟨i.val, by
        fin_cases i <;> simp [mmoNoInstance]⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun i => Fin.ext rfl }
  have hcard : Fintype.card {v // v ∈ mmoNoInstance.graph.vertices} = 5 := by
    simpa [Fintype.card_fin] using Fintype.card_congr eV
  let _instAdj := Classical.decRel mmoNoInstance.toSimpleGraph.Adj
  have hsum : ∑ u : {v // v ∈ mmoNoInstance.graph.vertices},
      ∑ v ∈ Finset.univ.filter (fun v => mmoNoInstance.toSimpleGraph.Adj u v ∧ dir u v = true),
        mmoNoInstance.edgeWeight u.val v.val ≤ 15 := by
    calc _ ≤ ∑ _u : {v // v ∈ mmoNoInstance.graph.vertices}, 3 :=
          Finset.sum_le_sum fun u _ => hdeg u
      _ = 15 := by simp [hcard]
  have hdouble : 2 * (∑ u : {v // v ∈ mmoNoInstance.graph.vertices},
      ∑ v ∈ Finset.univ.filter (fun v => mmoNoInstance.toSimpleGraph.Adj u v ∧ dir u v = true),
        mmoNoInstance.edgeWeight u.val v.val) =
      ∑ u : {v // v ∈ mmoNoInstance.graph.vertices},
        ∑ v ∈ Finset.univ.filter (fun v => u ≠ v),
          mmoNoInstance.edgeWeight u.val v.val := by
    let term : {v // v ∈ mmoNoInstance.graph.vertices} →
        {v // v ∈ mmoNoInstance.graph.vertices} → ℕ := fun u v =>
      if u ≠ v then if dir u v then mmoNoInstance.edgeWeight u.val v.val else 0 else 0
    have hsplit : ∀ u,
        (∑ v ∈ Finset.univ.filter (fun v => mmoNoInstance.toSimpleGraph.Adj u v ∧ dir u v = true),
          mmoNoInstance.edgeWeight u.val v.val) = ∑ v, term u v := by
      intro u
      have hf :
          (Finset.univ.filter (fun v => mmoNoInstance.toSimpleGraph.Adj u v ∧ dir u v = true)) =
          Finset.univ.filter (fun v => u ≠ v ∧ dir u v = true) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.ne, h2⟩, fun ⟨h1, h2⟩ => ⟨hadj u v h1, h2⟩⟩
      rw [hf]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [term]
      by_cases huv : u ≠ v <;> by_cases hd : dir u v = true <;> simp [huv, hd]
    simp_rw [hsplit]
    have hswap : (∑ u, ∑ v, term u v) = ∑ u, ∑ v, term v u := Finset.sum_comm
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [term]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : u ≠ v := huv
      have hne' : v ≠ u := Ne.symm huv
      have hd := hdir u v (hadj u v hne)
      rw [mmoNoInstance.edgeWeight_comm v.val u.val]
      cases hduv : dir u v <;> cases hdvu : dir v u <;> simp [hne, hne', hduv, hdvu] at hd ⊢
  have h40 : ∑ u : {v // v ∈ mmoNoInstance.graph.vertices},
      ∑ v ∈ Finset.univ.filter (fun v => u ≠ v), mmoNoInstance.edgeWeight u.val v.val = 40 := by
    have h8 : ∀ u : {v // v ∈ mmoNoInstance.graph.vertices},
        ∑ v ∈ Finset.univ.filter (fun v => u ≠ v), mmoNoInstance.edgeWeight u.val v.val = 8 := by
      intro u
      have hconst : ∑ v ∈ Finset.univ.filter (fun v => u ≠ v),
          mmoNoInstance.edgeWeight u.val v.val =
          ∑ _v ∈ Finset.univ.filter (fun v => u ≠ v), 2 :=
        Finset.sum_congr rfl fun v hv => hw2 u v (Finset.mem_filter.mp hv).2
      rw [hconst, Finset.sum_const, smul_eq_mul]
      have hcard_f : (Finset.univ.filter (fun v : {v // v ∈ mmoNoInstance.graph.vertices} => u ≠
        v)).card = 4 := by
        have hcomp : Finset.univ.filter (fun v : {v // v ∈ mmoNoInstance.graph.vertices} => u ≠ v) =
            Finset.univ.erase u := by
          ext v; simp [ne_comm]
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ u)]
        have h5 : (Finset.univ : Finset {v // v ∈ mmoNoInstance.graph.vertices}).card = 5 := by
          rw [Finset.card_univ]; exact hcard
        omega
      rw [hcard_f]
    simp [h8, hcard]
  omega

theorem mmoNoInstance_treewidth : mmoNoInstance.toSimpleGraph.treewidth ≤ 4 := by
  have hmem_lt : ∀ v : {v // v ∈ mmoNoInstance.graph.vertices}, v.val < 5 := by
    rintro ⟨v, hv⟩
    simp only [mmoNoInstance, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
  let eV : {v // v ∈ mmoNoInstance.graph.vertices} ≃ Fin 5 :=
    { toFun := fun v => ⟨v.val, hmem_lt v⟩
      invFun := fun i => ⟨i.val, by fin_cases i <;> simp [mmoNoInstance]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  have hcard : Nat.card {v // v ∈ mmoNoInstance.graph.vertices} = 5 := by
    simpa [Nat.card_fin] using Nat.card_congr eV
  exact (treewidth_le_natCard_sub_one _).trans (by omega)

/-- Symmetrized mirrored adjacency predicate on `2 * N₀` vertices: copy `0..N₀-1` is `H₀`, and copy
`N₀..2*N₀-1` mirrors `H₀` via `u ↦ 2 * N₀ - 1 - u`. -/
@[expose] def mirrorAdjBool (H₀ : Cslib.Complexity.Graph) (N₀ u v : ℕ) : Bool :=
  if decide (u < N₀ ∧ v < N₀) then
    decide (u ≠ v) && H₀.adjBool (H₀.distinctVertices.getD u 0) (H₀.distinctVertices.getD v 0)
  else if decide (N₀ ≤ u ∧ u < 2 * N₀ ∧ N₀ ≤ v ∧ v < 2 * N₀) then
    decide (u ≠ v) &&
      H₀.adjBool (H₀.distinctVertices.getD (2 * N₀ - 1 - u) 0)
        (H₀.distinctVertices.getD (2 * N₀ - 1 - v) 0)
  else false

/-- All ordered adjacent pairs `(u, v)` of the mirrored graph on `2 * length`. -/
@[expose] def mmoOrdEdges (H₀ : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => mirrorAdjBool H₀ N₀ u v).map fun v => (u, v)

/-- Sum of `(2 * N₀ - u)` over all ordered adjacent pairs `(u, v)` of the mirrored graph. -/
@[expose] def mmoSB (H₀ : Cslib.Complexity.Graph) : ℕ :=
  let n := 2 * H₀.distinctVertices.length
  (mmoOrdEdges H₀).foldl (fun acc uv => acc + (n - uv.1)) 0

/-! #### Main gadget indices and weights when `2 ≤ m ≤ N₀` and `mmoOrdEdges H₀ ≠ []` -/

/-- Total number of core selector and threshold gadget vertices. -/
@[expose] def mmoCoreEnd (m : ℕ) : ℕ := m + 3 * m * m
/-- Vertex ID of the `i`-th selector vertex `s_i`. -/
@[expose] def mmoVS (i : ℕ) : ℕ := i
/-- Vertex ID of the `(i, j)`-th validation vertex `b_{i,j}`. -/
@[expose] def mmoVB (m i j : ℕ) : ℕ := m + (i * m + j)
/-- Vertex ID of the `(i, j)`-th complementary validation vertex `b̄_{i,j}`. -/
@[expose] def mmoVBbar (m i j : ℕ) : ℕ := m + m * m + (i * m + j)
/-- Vertex ID of the `(i, j)`-th edge-pair selector threshold vertex `t_{i,j}`. -/
@[expose] def mmoVT (m i j : ℕ) : ℕ := m + 2 * m * m + (i * m + j)
/-- Vertex ID of vertex-selection gadget node `g_{i,v}`. -/
@[expose] def mmoVG (m n i v : ℕ) : ℕ := mmoCoreEnd m + (i * n + v)
/-- Vertex ID of edge-selection gadget node `h_{i,j,idx}`. -/
@[expose] def mmoVH (m n E₂ i j idx : ℕ) : ℕ :=
  mmoCoreEnd m + m * n + (i * m + j) * E₂ + idx
/-- Total number of base vertices before attaching degree-capping tails. -/
@[expose] def mmoNBase (m n E₂ : ℕ) : ℕ := mmoCoreEnd m + m * n + m * m * E₂
/-- Tail connector vertex `y_z` attached to base vertex `z`. -/
@[expose] def mmoVY (N_base z : ℕ) : ℕ := N_base + 4 * z
/-- Tail apex vertex `u^1_z` attached to `y_z`. -/
@[expose] def mmoVU1 (N_base z : ℕ) : ℕ := N_base + 4 * z + 1
/-- First triangle-leaf vertex `u^2_z` attached to `u^1_z`. -/
@[expose] def mmoVU2 (N_base z : ℕ) : ℕ := N_base + 4 * z + 2
/-- Second triangle-leaf vertex `u^3_z` attached to `u^1_z` and `u^2_z`. -/
@[expose] def mmoVU3 (N_base z : ℕ) : ℕ := N_base + 4 * z + 3

/-- Parameters `(W_g, W_h, K_B, r)` for the `Clique → MinMaxOutdegree` reduction. -/
@[expose] def mmoParams (H₀ : Cslib.Complexity.Graph) (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let Wg := (m - 1) * (n + 1)
  let Wh := 2 * (n + 1)
  let SB := mmoSB H₀
  let KB := n * (n + 1) / 2 + SB - n - 1
  let r := max Wg (max Wh KB) + 1
  (Wg, Wh, KB, r)

/-- Base vertices paired with their intended base outdegree target `c_z`. -/
@[expose] def mmoBaseWithCap (H₀ : Cslib.Complexity.Graph) (m : ℕ) : List (ℕ × ℕ) :=
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let E₂ := (mmoOrdEdges H₀).length
  let ps := mmoParams H₀ m
  let Wg := ps.1
  let Wh := ps.2.1
  let KB := ps.2.2.1
  let lS := (List.range m).map fun i => (mmoVS i, Wg)
  let lB := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i ≠ j)).map fun j => (mmoVB m i j, KB)
  let lBbar := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i ≠ j)).map fun j => (mmoVBbar m i j, KB)
  let lT := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i < j)).map fun j => (mmoVT m i j, Wh)
  let lG := (List.range m).flatMap fun i =>
    (List.range n).map fun v => (mmoVG m n i v, Wg)
  let lH := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
      (List.range E₂).map fun idx => (mmoVH m n E₂ i j idx, Wh)
  (((lS ++ lB) ++ lBbar) ++ lT) ++ (lG ++ lH)

/-- Weighted undirected edge list (every edge `((a, b), w)` satisfies `a < b`) for `cliqueToMMO`. -/
@[expose] def mmoWeightedEdges (H₀ : Cslib.Complexity.Graph) (m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let ordEdges := mmoOrdEdges H₀
  let E₂ := ordEdges.length
  let N_base := mmoNBase m n E₂
  let ps := mmoParams H₀ m
  let Wg := ps.1
  let Wh := ps.2.1
  let r := ps.2.2.2
  let e1 := (List.range m).flatMap fun i =>
    (List.range n).map fun v => ((mmoVS i, mmoVG m n i v), Wg)
  let e2 := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i ≠ j)).flatMap fun j =>
      (List.range n).flatMap fun v =>
        [((mmoVB m i j, mmoVG m n i v), v + 1),
         ((mmoVBbar m i j, mmoVG m n i v), n - v)]
  let e3 := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
      (List.range E₂).map fun idx => ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh)
  let e4 := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
      (List.range E₂).flatMap fun idx =>
        let uv := ordEdges.getD idx (0, 0)
        [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
         ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
         ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
         ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)]
  let e5 := (mmoBaseWithCap H₀ m).flatMap fun zc =>
    let z := zc.1
    let cz := zc.2
    [((z, mmoVY N_base z), r - cz),
     ((mmoVY N_base z, mmoVU1 N_base z), r),
     ((mmoVU1 N_base z, mmoVU2 N_base z), r),
     ((mmoVU1 N_base z, mmoVU3 N_base z), r),
     ((mmoVU2 N_base z, mmoVU3 N_base z), r)]
  (((e1 ++ e2) ++ e3) ++ e4) ++ e5

/-- The main non-degenerate gadget instance when `2 ≤ m ≤ N₀` and `0 < (mmoOrdEdges H₀).length`. -/
@[expose] def cliqueToMMOMain (H₀ : Cslib.Complexity.Graph) (m : ℕ) : MinMaxOutdegreeInstance :=
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let E₂ := (mmoOrdEdges H₀).length
  let N_base := mmoNBase m n E₂
  let r := (mmoParams H₀ m).2.2.2
  let baseVerts := (mmoBaseWithCap H₀ m).map (·.1)
  let verts := baseVerts ++ baseVerts.flatMap fun z =>
    [mmoVY N_base z, mmoVU1 N_base z, mmoVU2 N_base z, mmoVU3 N_base z]
  let wes := mmoWeightedEdges H₀ m
  ⟨⟨verts, wes.map (·.1)⟩, wes.map (·.2), r⟩

/-- FPT-reduction from `Clique` to bounded-treewidth `MinMaxOutdegree`. -/
@[expose] def cliqueToMMO (x : CliqueInstance) : MinMaxOutdegreeInstance :=
  let N₀ := x.graph.distinctVertices.length
  let m := min (N₀ + 2) x.m
  if decide (m = 0) then mmoYesInstance
  else if decide (N₀ < m) then mmoNoInstance
  else if decide (m = 1) then mmoYesInstance
  else if decide ((mmoOrdEdges x.graph).length = 0) then mmoNoInstance
  else cliqueToMMOMain x.graph m

end CliqueToMMO

section MMOStructure

lemma pairCode_inj {B i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < B) (hj₂ : j₂ < B)
    (heq : i₁ * B + j₁ = i₂ * B + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hd := congrArg (· / B) heq
  have hm := congrArg (· % B) heq
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hj₁
  rw [Nat.mul_comm i₁ B, Nat.mul_comm i₂ B] at hd hm
  rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at hd
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hm
  exact ⟨hd, hm⟩

lemma tripleCode_inj {B C i₁ j₁ k₁ i₂ j₂ k₂ : ℕ}
    (hj₁ : j₁ < B) (hj₂ : j₂ < B) (hk₁ : k₁ < C) (hk₂ : k₂ < C)
    (heq : (i₁ * B + j₁) * C + k₁ = (i₂ * B + j₂) * C + k₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  obtain ⟨hij, rfl⟩ := pairCode_inj hk₁ hk₂ heq
  obtain ⟨rfl, rfl⟩ := pairCode_inj hj₁ hj₂ hij
  exact ⟨rfl, rfl, rfl⟩

/-- Exact vertex-lookup lemma for edge lists of strictly ascending, distinct pairs. -/
theorem edgeWeight_eq_of_nodup (verts : List ℕ) (wes : List ((ℕ × ℕ) × ℕ)) (r : ℕ)
    (hlt : ∀ p ∈ wes, p.1.1 < p.1.2)
    (hnodup : (wes.map (·.1)).Nodup)
    {a b w : ℕ} (hmem : ((a, b), w) ∈ wes) :
    ({ graph := ⟨verts, wes.map (·.1)⟩, weights := wes.map (·.2), r := r } :
      MinMaxOutdegreeInstance).edgeWeight a b = w := by
  unfold MinMaxOutdegreeInstance.edgeWeight
  dsimp only
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
  have hmem_iff : ∀ k,
      k ∈ ((List.range (wes.map (·.1)).length).filter fun k =>
          decide ((wes.map (·.1)).getD k (0, 0) = (a, b) ∨
            (wes.map (·.1)).getD k (0, 0) = (b, a))) ↔ k = idx := by
    intro k
    simp only [List.mem_filter, List.mem_range, List.length_map, decide_eq_true_eq]
    constructor
    · rintro ⟨hk, hk_eq⟩
      have hget : (wes.map (·.1)).getD k (0, 0) = wes[k].1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]),
          Option.getD_some, List.getElem_map]
      rw [hget] at hk_eq
      rcases hk_eq with hk_eq | hk_eq
      · have hmap_eq : (wes.map (·.1))[k]'(by simp [hk]) =
            (wes.map (·.1))[idx]'(by simp [hidx_lt]) := by
          simp [List.getElem_map, hk_eq, hidx_eq]
        exact hnodup.getElem_inj_iff.mp hmap_eq
      · exfalso
        have hlt_ab : a < b := hlt ((a, b), w) hmem
        have hba := hlt wes[k] (List.getElem_mem hk)
        rw [hk_eq] at hba
        omega
    · rintro rfl
      refine ⟨hidx_lt, Or.inl ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx_lt]),
        Option.getD_some, List.getElem_map, hidx_eq]
  have hmem_idx : idx ∈ ((List.range (wes.map (·.1)).length).filter fun k =>
      decide ((wes.map (·.1)).getD k (0, 0) = (a, b) ∨
        (wes.map (·.1)).getD k (0, 0) = (b, a))) := (hmem_iff idx).mpr rfl
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem_idx)
  have hx : x = idx := (hmem_iff x).mp (by rw [hxs]; exact List.mem_cons_self ..)
  subst hx
  rw [hxs]
  simp [List.getD_eq_getElem?_getD, hidx_lt, hidx_eq]

lemma mmoVS_lt {m i : ℕ} (hi : i < m) : mmoVS i < m := hi

lemma mmoVB_range {m i j : ℕ} (hi : i < m) (hj : j < m) :
    m ≤ mmoVB m i j ∧ mmoVB m i j < m + m * m := by
  refine ⟨by simp [mmoVB], ?_⟩
  have : i * m + j < m * m := by nlinarith
  simp only [mmoVB]; omega

lemma mmoVBbar_range {m i j : ℕ} (hi : i < m) (hj : j < m) :
    m + m * m ≤ mmoVBbar m i j ∧ mmoVBbar m i j < m + 2 * m * m := by
  refine ⟨by simp [mmoVBbar], ?_⟩
  have h1 : i * m + j < m * m := by nlinarith
  have h2 : m + 2 * m * m = m + m * m + m * m := by ring
  simp only [mmoVBbar]; linarith

lemma mmoVT_range {m i j : ℕ} (hi : i < m) (hj : j < m) :
    m + 2 * m * m ≤ mmoVT m i j ∧ mmoVT m i j < mmoCoreEnd m := by
  refine ⟨by simp only [mmoVT]; exact Nat.le_add_right _ _, ?_⟩
  have h1 : i * m + j < m * m := by nlinarith
  have h2 : mmoCoreEnd m = m + 2 * m * m + m * m := by unfold mmoCoreEnd; ring
  simp only [mmoVT]; linarith

lemma mmoVG_range {m n i v : ℕ} (hi : i < m) (hv : v < n) :
    mmoCoreEnd m ≤ mmoVG m n i v ∧ mmoVG m n i v < mmoCoreEnd m + m * n := by
  refine ⟨by simp [mmoVG], ?_⟩
  have : i * n + v < m * n := by nlinarith
  simp only [mmoVG]; omega

lemma mmoVH_range {m n E₂ i j idx : ℕ} (hi : i < m) (hj : j < m) (hidx : idx < E₂) :
    mmoCoreEnd m + m * n ≤ mmoVH m n E₂ i j idx ∧
      mmoVH m n E₂ i j idx < mmoNBase m n E₂ := by
  refine ⟨by simp only [mmoVH]; omega, ?_⟩
  have h1 : i * m + j < m * m := by nlinarith
  have h2 : (i * m + j) * E₂ + idx < (m * m) * E₂ := by nlinarith
  have h3 : mmoNBase m n E₂ = mmoCoreEnd m + m * n + m * m * E₂ := rfl
  simp only [mmoVH]; linarith

lemma mem_mmoBaseWithCap_lt (H₀ : Cslib.Complexity.Graph) (m : ℕ) {z cz : ℕ}
    (hmem : (z, cz) ∈ mmoBaseWithCap H₀ m) :
    z < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length ∧
    ((z < mmoCoreEnd m ∧
      (z ∈ (List.range m).map mmoVS ∨
       (∃ i < m, ∃ j < m, i ≠ j ∧ (z = mmoVB m i j ∨ z = mmoVBbar m i j)) ∨
       (∃ i < m, ∃ j < m, i < j ∧ z = mmoVT m i j))) ∨
     (mmoCoreEnd m ≤ z ∧
      ((∃ i < m, ∃ v < 2 * H₀.distinctVertices.length, z =
        mmoVG m (2 * H₀.distinctVertices.length) i v) ∨
       (∃ i < m, ∃ j < m, i < j ∧ ∃ idx < (mmoOrdEdges H₀).length,
         z = mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx)))) := by
  unfold mmoBaseWithCap at hmem
  dsimp only at hmem
  set N₀ := H₀.distinctVertices.length
  set n := 2 * N₀
  set E₂ := (mmoOrdEdges H₀).length
  have hcore_ge1 : m ≤ mmoCoreEnd m := by unfold mmoCoreEnd; omega
  have hcore_ge2 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by unfold mmoCoreEnd; ring
    linarith [Nat.zero_le (m * m)]
  have hcore_ge3 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by unfold mmoCoreEnd; ring
    linarith [Nat.zero_le (m * m)]
  have hnbase_ge1 : mmoCoreEnd m ≤ mmoNBase m n E₂ := by unfold mmoNBase; omega
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq] at hmem
  rcases hmem with (((⟨i, hi, rfl, rfl⟩ | ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩) |
      ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩) | ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩) |
      (⟨i, hi, v, hv, rfl, rfl⟩ | ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, rfl, rfl⟩)
  · have h1 : mmoVS i < m := mmoVS_lt hi
    have h2 : mmoVS i < mmoCoreEnd m := lt_of_lt_of_le h1 hcore_ge1
    have h3 : mmoVS i < mmoNBase m n E₂ := lt_of_lt_of_le h2 hnbase_ge1
    exact ⟨h3, Or.inl ⟨h2, Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)⟩⟩
  · have hr := mmoVB_range hi hj
    have h2 : mmoVB m i j < mmoCoreEnd m := lt_of_lt_of_le hr.2 hcore_ge2
    have h3 : mmoVB m i j < mmoNBase m n E₂ := lt_of_lt_of_le h2 hnbase_ge1
    exact ⟨h3, Or.inl ⟨h2, Or.inr (Or.inl ⟨i, hi, j, hj, hij, Or.inl rfl⟩)⟩⟩
  · have hr := mmoVBbar_range hi hj
    have h2 : mmoVBbar m i j < mmoCoreEnd m := lt_of_lt_of_le hr.2 hcore_ge3
    have h3 : mmoVBbar m i j < mmoNBase m n E₂ := lt_of_lt_of_le h2 hnbase_ge1
    exact ⟨h3, Or.inl ⟨h2, Or.inr (Or.inl ⟨i, hi, j, hj, hij, Or.inr rfl⟩)⟩⟩
  · have hr := mmoVT_range hi hj
    have h3 : mmoVT m i j < mmoNBase m n E₂ := lt_of_lt_of_le hr.2 hnbase_ge1
    exact ⟨h3, Or.inl ⟨hr.2, Or.inr (Or.inr ⟨i, hi, j, hj, hij, rfl⟩)⟩⟩
  · have hr := mmoVG_range hi hv
    have h3 : mmoVG m n i v < mmoNBase m n E₂ := by unfold mmoNBase; omega
    exact ⟨h3, Or.inr ⟨hr.1, Or.inl ⟨i, hi, v, hv, rfl⟩⟩⟩
  · have hr := mmoVH_range (n := n) hi hj hidx
    have h2 : mmoCoreEnd m ≤ mmoVH m n E₂ i j idx := by unfold mmoVH; omega
    exact ⟨hr.2, Or.inr ⟨h2, Or.inr ⟨i, hi, j, hj, hij, idx, hidx, rfl⟩⟩⟩

lemma nodup_flatMap_of_inj {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ z ∈ f a, z ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.of_cons (fun x hx => hf x (by simp [hx]))
      (fun x hx y hy => hdisj x (by simp [hx]) y (by simp [hy])), fun z hz1 y hz2 heq => ?_⟩
    subst heq
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hz2
    have hne : a ≠ b := fun h => by subst h; exact hl.notMem hb
    exact hdisj a (by simp) b (by simp [hb]) hne z hz1 hzb

lemma mmoBaseWithCap_nodup (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    ((mmoBaseWithCap H₀ m).map (·.1)).Nodup := by
  unfold mmoBaseWithCap
  dsimp only
  set N₀ := H₀.distinctVertices.length
  set n := 2 * N₀
  set E₂ := (mmoOrdEdges H₀).length
  have ndS : (((List.range m).map fun i => (mmoVS i, (mmoParams H₀ m).1)).map (·.1)).Nodup := by
    rw [List.map_map]
    exact List.nodup_range.map (fun _ _ h => h)
  have ndB : (((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i ≠ j)).map fun j =>
        (mmoVB m i j, (mmoParams H₀ m).2.2.1)).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_map, Function.comp_def]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i _
      exact (List.nodup_range.filter _).map fun j₁ j₂ h => by
        simp only [mmoVB] at h; omega
    · intro i₁ _ i₂ _ hne z hz₁ hz₂
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hz₁ hz₂
      obtain ⟨j₁, ⟨hj₁, _⟩, rfl⟩ := hz₁
      obtain ⟨j₂, ⟨hj₂, _⟩, heq⟩ := hz₂
      unfold mmoVB at heq
      have heq' : i₁ * m + j₁ = i₂ * m + j₂ := by omega
      obtain ⟨hi_eq, _⟩ := pairCode_inj hj₁ hj₂ heq'
      exact hne hi_eq
  have ndBbar : (((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i ≠ j)).map fun j =>
        (mmoVBbar m i j, (mmoParams H₀ m).2.2.1)).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_map, Function.comp_def]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i _
      exact (List.nodup_range.filter _).map fun j₁ j₂ h => by
        simp only [mmoVBbar] at h; omega
    · intro i₁ _ i₂ _ hne z hz₁ hz₂
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hz₁ hz₂
      obtain ⟨j₁, ⟨hj₁, _⟩, rfl⟩ := hz₁
      obtain ⟨j₂, ⟨hj₂, _⟩, heq⟩ := hz₂
      unfold mmoVBbar at heq
      have heq' : i₁ * m + j₁ = i₂ * m + j₂ := by omega
      obtain ⟨hi_eq, _⟩ := pairCode_inj hj₁ hj₂ heq'
      exact hne hi_eq
  have ndT : (((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).map fun j =>
        (mmoVT m i j, (mmoParams H₀ m).2.1)).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_map, Function.comp_def]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i _
      exact (List.nodup_range.filter _).map fun j₁ j₂ h => by
        simp only [mmoVT] at h; omega
    · intro i₁ _ i₂ _ hne z hz₁ hz₂
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hz₁ hz₂
      obtain ⟨j₁, ⟨hj₁, _⟩, rfl⟩ := hz₁
      obtain ⟨j₂, ⟨hj₂, _⟩, heq⟩ := hz₂
      unfold mmoVT at heq
      have heq' : i₁ * m + j₁ = i₂ * m + j₂ := by omega
      obtain ⟨hi_eq, _⟩ := pairCode_inj hj₁ hj₂ heq'
      exact hne hi_eq
  have ndG : (((List.range m).flatMap fun i =>
      (List.range n).map fun v => (mmoVG m n i v, (mmoParams H₀ m).1)).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_map, Function.comp_def]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i _
      exact List.nodup_range.map fun v₁ v₂ h => by
        simp only [mmoVG] at h; omega
    · intro i₁ _ i₂ _ hne z hz₁ hz₂
      simp only [List.mem_map, List.mem_range] at hz₁ hz₂
      obtain ⟨v₁, hv₁, rfl⟩ := hz₁
      obtain ⟨v₂, hv₂, heq⟩ := hz₂
      unfold mmoVG at heq
      have heq' : i₁ * n + v₁ = i₂ * n + v₂ := by omega
      obtain ⟨hi_eq, _⟩ := pairCode_inj hv₁ hv₂ heq'
      exact hne hi_eq
  have ndH : (((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).map fun idx => (mmoVH m n E₂ i j idx, (mmoParams H₀ m).2.1)).map
      (·.1)).Nodup := by
    have heq_list :
        (((List.range m).flatMap fun i =>
            ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
              (List.range E₂).map fun idx => (mmoVH m n E₂ i j idx, (mmoParams H₀ m).2.1)).map
          (·.1)) =
        (List.range m).flatMap fun i =>
          ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
            (List.range E₂).map fun idx => mmoVH m n E₂ i j idx := by
      simp only [List.map_flatMap, List.map_map, Function.comp_def]
    rw [heq_list]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i _
      refine nodup_flatMap_of_inj (List.nodup_range.filter _) ?_ ?_
      · intro j _
        exact List.nodup_range.map fun k₁ k₂ h => by
          dsimp only [mmoVH] at h; omega
      · intro j₁ _ j₂ _ hne z hz₁ hz₂
        simp only [List.mem_map, List.mem_range] at hz₁ hz₂
        obtain ⟨k₁, hk₁, rfl⟩ := hz₁
        obtain ⟨k₂, hk₂, heq⟩ := hz₂
        unfold mmoVH at heq
        have heq' : (i * m + j₁) * E₂ + k₁ = (i * m + j₂) * E₂ + k₂ := by omega
        obtain ⟨hij, _⟩ := pairCode_inj hk₁ hk₂ heq'
        exact hne (by omega)
    · intro i₁ _ i₂ _ hne z hz₁ hz₂
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hz₁ hz₂
      obtain ⟨j₁, ⟨hj₁, _⟩, k₁, hk₁, rfl⟩ := hz₁
      obtain ⟨j₂, ⟨hj₂, _⟩, k₂, hk₂, heq⟩ := hz₂
      unfold mmoVH at heq
      have heq' : (i₁ * m + j₁) * E₂ + k₁ = (i₂ * m + j₂) * E₂ + k₂ := by omega
      obtain ⟨hi_eq, _⟩ := tripleCode_inj hj₁ hj₂ hk₁ hk₂ heq'
      exact hne hi_eq
  have hcore1 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by unfold mmoCoreEnd; ring
    linarith [Nat.zero_le (m * m)]
  have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by unfold mmoCoreEnd; ring
    linarith [Nat.zero_le (m * m)]
  have h0mm : 0 ≤ m * m := Nat.zero_le (m * m)
  simp only [List.map_append]
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append (List.Nodup.append ndS ndB
    (fun z hz1 hz2 => ?_)) ndBbar (fun z hz1 hz2 => ?_)) ndT (fun z hz1 hz2 => ?_))
    (List.Nodup.append ndG ndH (fun z hz1 hz2 => ?_)) (fun z hz1 hz2 => ?_)
  · simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hz1 hz2
    obtain ⟨_, ⟨i, hi, rfl, _⟩, rfl⟩ := hz1
    obtain ⟨_, ⟨i', hi', j', ⟨hj', _⟩, rfl, _⟩, heq⟩ := hz2
    have := mmoVS_lt hi; have := (mmoVB_range hi' hj').1; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hz1 hz2
    obtain ⟨_, ⟨i', hi', j', ⟨hj', _⟩, rfl, _⟩, heq2⟩ := hz2
    have hrb := mmoVBbar_range hi' hj'
    dsimp only at heq2
    rcases hz1 with ⟨_, ⟨i, hi, rfl, _⟩, rfl⟩ | ⟨_, ⟨i, hi, j, ⟨hj, _⟩, rfl, _⟩, rfl⟩
    · have := mmoVS_lt hi; omega
    · have := (mmoVB_range hi hj).2; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hz1 hz2
    obtain ⟨_, ⟨i', hi', j', ⟨hj', _⟩, rfl, _⟩, heq2⟩ := hz2
    have hrt := mmoVT_range hi' hj'
    dsimp only at heq2
    rcases hz1 with (⟨_, ⟨i, hi, rfl, _⟩, rfl⟩ | ⟨_, ⟨i, hi, j, ⟨hj, _⟩, rfl, _⟩, rfl⟩) |
        ⟨_, ⟨i, hi, j, ⟨hj, _⟩, rfl, _⟩, rfl⟩
    · have := mmoVS_lt hi; omega
    · have := (mmoVB_range hi hj).2; linarith
    · have := (mmoVBbar_range hi hj).2; linarith
  · simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hz1 hz2
    obtain ⟨_, ⟨i, hi, v, hv, rfl, _⟩, rfl⟩ := hz1
    obtain ⟨_, ⟨i', hi', j', ⟨hj', _⟩, idx, hidx, rfl, _⟩, heq2⟩ := hz2
    have h1 := (mmoVG_range hi hv).2; have h2 := (mmoVH_range (n := n) hi' hj' hidx).1; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hz1 hz2
    have hlt_core : z < mmoCoreEnd m := by
      rcases hz1 with ((⟨_, ⟨i, hi, rfl, _⟩, rfl⟩ |
          ⟨_, ⟨i, hi, j, ⟨hj, _⟩, rfl, _⟩, rfl⟩) |
          ⟨_, ⟨i, hi, j, ⟨hj, _⟩, rfl, _⟩, rfl⟩) |
          ⟨_, ⟨i, hi, j, ⟨hj, _⟩, rfl, _⟩, rfl⟩
      · have := mmoVS_lt hi; unfold mmoCoreEnd at *; omega
      · have := (mmoVB_range hi hj).2; linarith
      · have := (mmoVBbar_range hi hj).2; linarith
      · exact (mmoVT_range hi hj).2
    have hge_core : mmoCoreEnd m ≤ z := by
      rcases hz2 with ⟨_, ⟨i, hi, v, hv, rfl, _⟩, rfl⟩ |
          ⟨_, ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, rfl, _⟩, rfl⟩
      · exact (mmoVG_range hi hv).1
      · have h := (mmoVH_range (n := n) hi hj hidx).1; omega
    omega

lemma natCard_mem_list_le {α : Type*} [Finite α] (f : α → ℕ)
    (hf : Function.Injective f) (l : List ℕ) : ({a : α | f a ∈ l}).ncard ≤ l.length := by
  classical
  have := Fintype.ofFinite α
  induction l with
  | nil => simp
  | cons x xs ih =>
    let g : {a : α // a ∈ {a : α | f a ∈ x :: xs}} →
        Option {a : α // a ∈ {a : α | f a ∈ xs}} := fun a =>
      if h : f a.1 ∈ xs then some ⟨a.1, h⟩ else none
    have hg : Function.Injective g := fun a b hab => by
      dsimp [g] at hab
      by_cases ha : f a.1 ∈ xs <;> by_cases hb : f b.1 ∈ xs
      · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hab
        exact Subtype.ext hab
      · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at hab
      · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at hab
      · have ha' := (List.mem_cons.mp a.2).resolve_right ha
        have hb' := (List.mem_cons.mp b.2).resolve_right hb
        exact Subtype.ext (hf (ha'.trans hb'.symm))
    have hle := Nat.card_le_card_of_injective g hg
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
    exact hle.trans (Nat.succ_le_succ ih)

private def mmoTDPar (N_base : ℕ) (t : Fin (2 * N_base + 1)) : Fin (2 * N_base + 1) :=
  if t.val = 0 then 0
  else if t.val ≤ N_base then 0
  else ⟨t.val - N_base, by omega⟩

private lemma mmoTDTree_isTree {N_base : ℕ} (hpos : 0 < N_base) :
    (SimpleGraph.fromRel fun i j : Fin (2 * N_base + 1) => mmoTDPar N_base i = j).IsTree := by
  refine isTree_of_parent_lt (mmoTDPar N_base) (Fin.ext (by simp [mmoTDPar])) fun i hi => ?_
  unfold mmoTDPar
  split_ifs with h0 hle
  · exact absurd (Fin.ext h0) hi
  · exact Fin.pos_of_ne_zero hi
  · simp only; omega

private def mmoTDBag (m N_base : ℕ) (x : MinMaxOutdegreeInstance)
    (t : Fin (2 * N_base + 1)) : Set {v : ℕ // v ∈ x.graph.vertices} :=
  if t.val = 0 then {v | v.val < mmoCoreEnd m}
  else if t.val ≤ N_base then
    {v | v.val < mmoCoreEnd m ∨ v.val = t.val - 1}
  else
    let z := t.val - 1 - N_base
    {v | v.val = z ∨ v.val = mmoVY N_base z ∨ v.val = mmoVU1 N_base z ∨
      v.val = mmoVU2 N_base z ∨ v.val = mmoVU3 N_base z}

private lemma mmoTD_cover (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
    (⋃ t, mmoTDBag m N_base (cliqueToMMOMain H₀ m) t) = Set.univ := by
  intro N_base
  ext v
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hv := v.2
  simp only [cliqueToMMOMain, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨zc, hzc, hv_eq⟩ | ⟨z, hz, hv_eq⟩
  · have hlt : zc.1 < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc).1
    let t : Fin (2 * N_base + 1) := ⟨1 + zc.1, by omega⟩
    have ht0 : t.val ≠ 0 := by simp [t]
    have htle : t.val ≤ N_base := by simp [t]; omega
    refine ⟨t, ?_⟩
    dsimp [mmoTDBag]
    simp only [ht0, ↓reduceIte, htle, Set.mem_ofPred_eq]
    right; simp [t, hv_eq]
  · obtain ⟨zc, hzc, rfl⟩ := hz
    have hlt : zc.1 < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc).1
    let t : Fin (2 * N_base + 1) := ⟨1 + N_base + zc.1, by omega⟩
    have ht0 : t.val ≠ 0 := by simp [t]
    have htle : ¬ t.val ≤ N_base := by simp [t]; omega
    have hz_eq : t.val - 1 - N_base = zc.1 := by simp [t]; omega
    have hN : mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length = N_base := rfl
    refine ⟨t, ?_⟩
    simp only [mmoTDBag, ht0, ↓reduceIte, htle, Set.mem_ofPred_eq, hz_eq]
    rcases hv_eq with h | h | h | h <;> simp [h, hN]

private lemma mmoTD_edge_ord (H₀ : Cslib.Complexity.Graph) (m : ℕ)
    {a b : {v : ℕ // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (w : ℕ) (hw : ((a.val, b.val), w) ∈ mmoWeightedEdges H₀ m) :
    let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
    ∃ t, a ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) t ∧
      b ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) t := by
  intro N_base
  set N₀ := H₀.distinctVertices.length
  set n := 2 * N₀
  set E₂ := (mmoOrdEdges H₀).length
  have hNbase_def : N_base = mmoNBase m n E₂ := rfl
  have hN : mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length = N_base := rfl
  have hcore1 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by unfold mmoCoreEnd; ring
    linarith [Nat.zero_le (m * m)]
  have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by unfold mmoCoreEnd; ring
    linarith [Nat.zero_le (m * m)]
  have hvg_le_nb : mmoCoreEnd m + m * n ≤ N_base := by
    rw [hNbase_def]; exact Nat.le_add_right _ _
  have hbase_mem : ∀ {a b : {v : ℕ // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}},
      a.val < mmoCoreEnd m → (hb_lt : b.val < N_base) →
      a ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) ⟨1 + b.val, by omega⟩ ∧
      b ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) ⟨1 + b.val, by omega⟩ := by
    intro a b ha_lt hb_lt
    let t : Fin (2 * N_base + 1) := ⟨1 + b.val, by omega⟩
    have htle : t.val ≤ N_base := by simp [t]; omega
    refine ⟨?_, ?_⟩ <;> simp [mmoTDBag, htle, ha_lt, t]
  unfold mmoWeightedEdges at hw
  dsimp only at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((⟨i, hi, v, hv, hp⟩ | ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp⟩) |
      ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp⟩) |
      ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp⟩) |
      ⟨zc, hzc, hp⟩
  · have ha : a.val = mmoVS i := (congrArg (·.1.1) hp).symm
    have hb : b.val = mmoVG m n i v := (congrArg (·.1.2) hp).symm
    have hcore_m : m ≤ mmoCoreEnd m := by unfold mmoCoreEnd; omega
    have ha_lt : a.val < mmoCoreEnd m := by
      rw [ha]; exact (mmoVS_lt hi).trans_le hcore_m
    have hb_lt : b.val < N_base := by
      rw [hb]; exact (mmoVG_range hi hv).2.trans_le hvg_le_nb
    exact ⟨⟨1 + b.val, by omega⟩, hbase_mem ha_lt hb_lt⟩
  · rcases hp with hp | hp
    · simp only [Prod.mk.injEq] at hp; obtain ⟨⟨ha, hb⟩, _⟩ := hp
      have ha_lt : a.val < mmoCoreEnd m := by
        rw [ha]; exact (mmoVB_range hi hj).2.trans_le hcore1
      have hb_lt : b.val < N_base := by
        rw [hb]; exact (mmoVG_range hi hv).2.trans_le hvg_le_nb
      exact ⟨⟨1 + b.val, by omega⟩, hbase_mem ha_lt hb_lt⟩
    · simp only [Prod.mk.injEq] at hp; obtain ⟨⟨ha, hb⟩, _⟩ := hp
      have ha_lt : a.val < mmoCoreEnd m := by
        rw [ha]; exact (mmoVBbar_range hi hj).2.trans_le hcore2
      have hb_lt : b.val < N_base := by
        rw [hb]; exact (mmoVG_range hi hv).2.trans_le hvg_le_nb
      exact ⟨⟨1 + b.val, by omega⟩, hbase_mem ha_lt hb_lt⟩
  · simp only [Prod.mk.injEq] at hp; obtain ⟨⟨ha, hb⟩, _⟩ := hp
    have ha_lt : a.val < mmoCoreEnd m := by
      rw [← ha]; exact (mmoVT_range hi hj).2
    have hb_lt : b.val < N_base := by
      rw [← hb, hNbase_def]; exact (mmoVH_range (n := n) hi hj hidx).2
    exact ⟨⟨1 + b.val, by omega⟩, hbase_mem ha_lt hb_lt⟩
  · have hb_lt : b.val < N_base := by
      rcases hp with hp | hp | hp | hp <;>
      · simp only [Prod.mk.injEq] at hp
        rw [hp.1.2, hNbase_def]; exact (mmoVH_range (n := n) hi hj hidx).2
    have ha_lt : a.val < mmoCoreEnd m := by
      rcases hp with hp | hp | hp | hp
      · simp only [Prod.mk.injEq] at hp
        rw [hp.1.1]; exact (mmoVB_range hi hj).2.trans_le hcore1
      · simp only [Prod.mk.injEq] at hp
        rw [hp.1.1]; exact (mmoVBbar_range hi hj).2.trans_le hcore2
      · simp only [Prod.mk.injEq] at hp
        rw [hp.1.1]; exact (mmoVB_range hj hi).2.trans_le hcore1
      · simp only [Prod.mk.injEq] at hp
        rw [hp.1.1]; exact (mmoVBbar_range hj hi).2.trans_le hcore2
    exact ⟨⟨1 + b.val, by omega⟩, hbase_mem ha_lt hb_lt⟩
  · have hzc_lt : zc.1 < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc).1
    let t : Fin (2 * N_base + 1) := ⟨1 + N_base + zc.1, by omega⟩
    have ht0 : t.val ≠ 0 := by simp [t]
    have htle : ¬ t.val ≤ N_base := by simp [t]; omega
    have hz_eq : t.val - 1 - N_base = zc.1 := by simp [t]; omega
    refine ⟨t, ?_, ?_⟩ <;>
      · rcases hp with hp | hp | hp | hp | hp <;>
          (simp only [Prod.mk.injEq] at hp; obtain ⟨⟨ha, hb⟩, _⟩ := hp;
           simp only [mmoTDBag, ht0, ↓reduceIte, htle, Set.mem_ofPred_eq, hz_eq];
           try rw [ha];
           try rw [hb];
           simp [hN])

private lemma mmoTD_conn (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
    let T : SimpleGraph (Fin (2 * N_base + 1)) :=
      SimpleGraph.fromRel fun i j => mmoTDPar N_base i = j
    ∀ v : {v : ℕ // v ∈ (cliqueToMMOMain H₀ m).graph.vertices},
      (T.induce {s | v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) s}).Preconnected := by
  intro N_base T v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  have hcore_le_nb : mmoCoreEnd m ≤ N_base :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hadj0 : ∀ t : Fin (2 * N_base + 1), t.val ≠ 0 → t.val ≤ N_base → T.Adj t 0 := by
    intro t hne hle
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl ?_⟩
    dsimp [mmoTDPar]
    simp only [hne, ↓reduceIte, hle]
  have hadjz : ∀ z : ℕ, (hz : z < N_base) →
      T.Adj ⟨1 + N_base + z, by omega⟩ ⟨1 + z, by omega⟩ := by
    intro z hz
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => by
      have := congrArg Fin.val h; simp at this; omega, Or.inl ?_⟩
    dsimp [mmoTDPar]
    have h1 : (1 + N_base + z) ≠ 0 := by omega
    have h2 : ¬ (1 + N_base + z) ≤ N_base := by omega
    simp only [h1, ↓reduceIte, h2]
    ext; simp; omega
  by_cases hcore : v.val < mmoCoreEnd m
  · have h0 : v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) 0 := by simp [mmoTDBag, hcore]
    have hreach : ∀ t : Fin (2 * N_base + 1),
        (ht : v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) t) →
        (T.induce {s | v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) s}).Reachable
          ⟨t, ht⟩ ⟨0, h0⟩ := by
      intro t ht
      by_cases ht0 : t.val = 0
      · have : t = 0 := Fin.ext ht0
        subst this; exact Reachable.refl _
      · by_cases htle : t.val ≤ N_base
        · exact Adj.reachable (show (T.induce _).Adj ⟨t, ht⟩ ⟨0, h0⟩ from hadj0 t ht0 htle)
        · have hv_mem : v.val = t.val - 1 - N_base := by
            dsimp [mmoTDBag] at ht
            simp only [ht0, ↓reduceIte, htle, Set.mem_ofPred_eq] at ht
            rcases ht with h | h | h | h | h
            · exact h
            · exfalso; rw [h] at hcore; simp [mmoVY] at hcore; omega
            · exfalso; rw [h] at hcore; simp [mmoVU1] at hcore; omega
            · exfalso; rw [h] at hcore; simp [mmoVU2] at hcore; omega
            · exfalso; rw [h] at hcore; simp [mmoVU3] at hcore; omega
          have hzv : v.val < N_base := lt_of_lt_of_le hcore hcore_le_nb
          let tm : Fin (2 * N_base + 1) := ⟨1 + v.val, by omega⟩
          have htm0 : tm.val ≠ 0 := by simp [tm]
          have htmle : tm.val ≤ N_base := by simp [tm]; omega
          have htm : v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) tm := by
            simp [mmoTDBag, htm0, htmle, hcore]
          have h1 : (T.induce {s | v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) s}).Adj
              ⟨t, ht⟩ ⟨tm, htm⟩ := by
            have ht_val : t.val = 1 + N_base + v.val := by
              have hlt := Nat.lt_of_not_le htle
              omega
            have ht_eq : t = ⟨1 + N_base + v.val, by omega⟩ := Fin.ext ht_val
            have hadj : T.Adj t tm := by rw [ht_eq]; exact hadjz v.val hzv
            exact hadj
          have h2 : (T.induce {s | v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) s}).Adj
              ⟨tm, htm⟩ ⟨0, h0⟩ :=
            hadj0 tm htm0 htmle
          exact h1.reachable.trans h2.reachable
    exact (hreach t₁ ht₁).trans (hreach t₂ ht₂).symm
  · by_cases hbase : v.val < N_base
    · have hv_eq : ∀ t : Fin (2 * N_base + 1),
          v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) t →
          t = ⟨1 + v.val, by omega⟩ ∨ t = ⟨1 + N_base + v.val, by omega⟩ := by
        intro t ht
        dsimp [mmoTDBag] at ht
        split_ifs at ht with h0 hle
        · exact absurd ht hcore
        · rcases ht with h | h
          · exact absurd h hcore
          · left; ext; simp; omega
        · rcases ht with h | h | h | h | h
          · right; ext; simp; omega
          · exfalso; rw [h] at hbase; simp [mmoVY] at hbase
          · exfalso; rw [h] at hbase; simp [mmoVU1] at hbase; omega
          · exfalso; rw [h] at hbase; simp [mmoVU2] at hbase; omega
          · exfalso; rw [h] at hbase; simp [mmoVU3] at hbase; omega
      let tm : Fin (2 * N_base + 1) := ⟨1 + v.val, by omega⟩
      have htmle : tm.val ≤ N_base := by simp [tm]; omega
      have htm : v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) tm := by
        simp [mmoTDBag, htmle, tm]
      let t_up : Fin (2 * N_base + 1) := ⟨1 + N_base + v.val, by omega⟩
      have htup0 : t_up.val ≠ 0 := by simp [t_up]
      have htuple : ¬ t_up.val ≤ N_base := by simp [t_up]; omega
      have htup_eq : t_up.val - 1 - N_base = v.val := by simp [t_up]; omega
      have htup : v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) t_up := by
        simp [mmoTDBag, htup0, htuple, htup_eq]
      have hadj_tm : (T.induce {s | v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) s}).Adj
          ⟨t_up, htup⟩ ⟨tm, htm⟩ := hadjz v.val hbase
      have hreach : ∀ t : Fin (2 * N_base + 1),
          (ht : v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) t) →
          (T.induce {s | v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) s}).Reachable
            ⟨t, ht⟩ ⟨tm, htm⟩ := by
        intro t ht
        rcases hv_eq t ht with rfl | rfl
        · exact Reachable.refl _
        · exact hadj_tm.reachable
      exact (hreach t₁ ht₁).trans (hreach t₂ ht₂).symm
    · have huniq : ∀ a b : Fin (2 * N_base + 1),
          v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) a →
          v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) b → a = b := by
        have hnb_le : N_base ≤ v.val := Nat.le_of_not_lt hbase
        have hsingle : ∀ t, v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) t →
            ∃ z, N_base ≤ v.val ∧ v.val < N_base + 4 * z + 4 ∧ N_base + 4 * z ≤ v.val ∧
              t.val = 1 + N_base + z := by
          intro t ht
          dsimp [mmoTDBag] at ht
          split_ifs at ht with h0 hle
          · exact absurd (lt_of_lt_of_le ht hcore_le_nb) hbase
          · rcases ht with h | h
            · exact absurd (lt_of_lt_of_le h hcore_le_nb) hbase
            · exfalso; omega
          · rcases ht with h | h | h | h | h
            · exfalso; have := t.isLt; omega
            · exact ⟨t.val - 1 - N_base, hnb_le, by simp [mmoVY] at h; omega,
                by simp [mmoVY] at h; omega, by omega⟩
            · exact ⟨t.val - 1 - N_base, hnb_le, by simp [mmoVU1] at h; omega,
                by simp [mmoVU1] at h; omega, by omega⟩
            · exact ⟨t.val - 1 - N_base, hnb_le, by simp [mmoVU2] at h; omega,
                by simp [mmoVU2] at h; omega, by omega⟩
            · exact ⟨t.val - 1 - N_base, hnb_le, by simp [mmoVU3] at h; omega,
                by simp [mmoVU3] at h; omega, by omega⟩
        intro a b ha hb
        obtain ⟨z₁, _, hlt1, hge1, hta⟩ := hsingle a ha
        obtain ⟨z₂, _, hlt2, hge2, htb⟩ := hsingle b hb
        have hz : z₁ = z₂ := by omega
        exact Fin.ext (by omega)
      have heq : (⟨t₁, ht₁⟩ : {s | v ∈ mmoTDBag m N_base (cliqueToMMOMain H₀ m) s}) =
          ⟨t₂, ht₂⟩ := Subtype.ext (huniq t₁ t₂ ht₁ ht₂)
      rw [heq]

/-- Treewidth upper bound for `cliqueToMMOMain H₀ m`: at most `3 * m ^ 2 + m + 4`. -/
theorem cliqueToMMOMain_treewidth_le (H₀ : Cslib.Complexity.Graph) (m : ℕ) (hm : 2 ≤ m) :
    (cliqueToMMOMain H₀ m).toSimpleGraph.treewidth ≤ 3 * m ^ 2 + m + 4 := by
  let x := cliqueToMMOMain H₀ m
  set N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  have hNbase_pos : 0 < N_base := by
    have hm_le : m ≤ mmoCoreEnd m := by unfold mmoCoreEnd; omega
    have hcore_le : mmoCoreEnd m ≤ N_base :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    omega
  let T : SimpleGraph (Fin (2 * N_base + 1)) := SimpleGraph.fromRel fun i j => mmoTDPar N_base i = j
  let bag := mmoTDBag m N_base x
  have hT : T.IsTree := mmoTDTree_isTree hNbase_pos
  have hTD : x.toSimpleGraph.IsTreeDecomposition T bag := by
    refine ⟨hT, mmoTD_cover H₀ m, ?_, mmoTD_conn H₀ m⟩
    intro a b hab
    rw [MinMaxOutdegreeInstance.toSimpleGraph, Graph.induced_adj, Graph.toSimpleGraph_adj] at hab
    rcases hab with ⟨_, hed | hed⟩
    · simp only [x, cliqueToMMOMain, List.mem_map] at hed
      obtain ⟨p, hp, hpeq⟩ := hed
      have hp' : ((a.val, b.val), p.2) ∈ mmoWeightedEdges H₀ m := by
        rw [← hpeq]; exact hp
      exact mmoTD_edge_ord H₀ m p.2 hp'
    · simp only [x, cliqueToMMOMain, List.mem_map] at hed
      obtain ⟨p, hp, hpeq⟩ := hed
      have hp' : ((b.val, a.val), p.2) ∈ mmoWeightedEdges H₀ m := by
        rw [← hpeq]; exact hp
      obtain ⟨t, ht1, ht2⟩ := mmoTD_edge_ord H₀ m p.2 hp'
      exact ⟨t, ht2, ht1⟩
  have hcore_eq : mmoCoreEnd m = 3 * m ^ 2 + m := by unfold mmoCoreEnd; ring
  have hwidth : x.toSimpleGraph.IsTreeDecompositionOfWidthLe T bag (3 * m ^ 2 + m + 4) := by
    refine ⟨hTD, fun t => ⟨Set.toFinite _, ?_⟩⟩
    dsimp [bag, mmoTDBag]
    split_ifs with h0 hle
    · let f : {v : {v : ℕ // v ∈ x.graph.vertices} // v ∈ {v | v.val < mmoCoreEnd m}} →
          Fin (mmoCoreEnd m) := fun v => ⟨v.1.val, v.2⟩
      have hinj : Function.Injective f := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg Fin.val h))
      have hle1 := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_fin] at hle1
      exact hle1.trans (by rw [hcore_eq]; omega)
    · let f : {v : {v : ℕ // v ∈ x.graph.vertices} //
          v ∈ {v | v.val < mmoCoreEnd m ∨ v.val = t.val - 1}} →
          Option (Fin (mmoCoreEnd m)) := fun v =>
        if hv : v.1.val < mmoCoreEnd m then some ⟨v.1.val, hv⟩ else none
      have hinj : Function.Injective f := fun a b h => by
        dsimp [f] at h
        by_cases ha : a.1.val < mmoCoreEnd m <;> by_cases hb : b.1.val < mmoCoreEnd m
        · simp only [ha, hb, ↓reduceDIte, Option.some.injEq] at h
          exact Subtype.ext (Subtype.ext (congrArg Fin.val h))
        · simp [ha, hb] at h
        · simp [ha, hb] at h
        · have ha' := a.2.resolve_left ha
          have hb' := b.2.resolve_left hb
          exact Subtype.ext (Subtype.ext (ha'.trans hb'.symm))
      have hle1 := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle1
      rw [Fintype.card_option, Fintype.card_fin] at hle1
      exact hle1.trans (by rw [hcore_eq]; omega)
    · let z := t.val - 1 - N_base
      let ls : List ℕ :=
        [z, mmoVY N_base z, mmoVU1 N_base z, mmoVU2 N_base z, mmoVU3 N_base z]
      have hset :
          {v : {v : ℕ // v ∈ x.graph.vertices} | v.val = z ∨ v.val = mmoVY N_base z ∨
            v.val = mmoVU1 N_base z ∨ v.val = mmoVU2 N_base z ∨ v.val = mmoVU3 N_base z} =
          {v : {v : ℕ // v ∈ x.graph.vertices} | v.val ∈ ls} := by
        ext v; simp [ls]
      rw [hset]
      have hle1 := natCard_mem_list_le (fun v : {v : ℕ // v ∈ x.graph.vertices} => v.val)
        (fun a b h => Subtype.ext h) ls
      have hlen5 : ls.length = 5 := rfl
      exact hle1.trans (by omega)
  exact treewidth_le_iff.mpr (HasTreewidthLe.of_finite hwidth)

end MMOStructure

end Papers.arxiv_2111_06267
