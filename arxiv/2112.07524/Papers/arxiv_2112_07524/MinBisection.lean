module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple

import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Section 6 Preliminaries: NP-Completeness of Minimum Bisection

This module defines the `MinBisection` decision problem (`arXiv:2112.07524`, Section 6) on
`Cslib.Complexity.Graph` instances and proves its `NP`-completeness by polynomial-time reduction
from `Cslib.Complexity.SimpleMaxCut` (`SimpleMaxCut_npComplete`):

1. `MinBisectionInstance`, `encMinBisection`, `MinBisection`: deciding whether `G.induced` admits
   a bipartition `(V₁, V₂)` with `||V₁| - |V₂|| ≤ 1` and at most `k` crossing edges.
2. `MinBisection_mem_NP`: `MinBisection ∈ NP encMinBisection` via subset witness verification.
3. `polyTimeReducible_SimpleMaxCut_MinBisection`: adding `n` isolated vertices and complementing
   on `2n` vertices maps `SimpleMaxCut` `(G, k)` (`k ≤ n²`) to `MinBisection` `(H, n² - k)`,
   yielding `MinBisection_npHard` and `MinBisection_npComplete`.
-/

public section

namespace Papers.arxiv_2112_07524

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of the **Min-Bisection** decision problem (`arXiv:2112.07524`, Section 6):
a graph `G` and an integer bound `k`. -/
structure MinBisectionInstance where
  /-- The graph, read as the simple graph `graph.induced` on its declared vertices. -/
  graph : Graph
  /-- Upper bound on the number of edges crossing the bisection. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `MinBisectionInstance`: the graph followed by the bound in binary. -/
enc_structure encMinBisection : MinBisectionInstance where
  graph : encGraph, bound : encNat

attribute [local fun_prop] encMinBisection_graph_polyTime encMinBisection_bound_polyTime
  encMinBisection_mk_polyTime

/-- The **Min-Bisection** decision problem (`arXiv:2112.07524`, Section 6): there exists a
bipartition `(V₁, V₂)` of `V(G)` with `||V₁| - |V₂|| ≤ 1` and `|E_G(V₁, V₂)| ≤ k`. -/
@[expose] def MinBisection : Set MinBisectionInstance :=
  {x | ∃ S : Finset {v // v ∈ x.graph.vertices},
    S.card ≤ Sᶜ.card + 1 ∧ Sᶜ.card ≤ S.card + 1 ∧
    (x.graph.induced.interedges S Sᶜ).card ≤ x.bound}

/-- Characterization of `MinBisection` using a `Finset ℕ` of declared vertices. -/
theorem mem_MinBisection_iff {x : MinBisectionInstance} :
    x ∈ MinBisection ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧
      let T := S.subtype (· ∈ x.graph.vertices)
      T.card ≤ Tᶜ.card + 1 ∧ Tᶜ.card ≤ T.card + 1 ∧
      (x.graph.induced.interedges T Tᶜ).card ≤ x.bound := by
  constructor
  · rintro ⟨T, h1, h2, hcut⟩
    refine ⟨T.map (Function.Embedding.subtype _), fun v hv ↦ ?_, ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
      exact u.2
    · have hT' : (T.map (Function.Embedding.subtype _)).subtype (· ∈ x.graph.vertices) = T := by
        ext u; simp [u.2]
      simpa only [hT'] using ⟨h1, h2, hcut⟩
  · rintro ⟨S, -, h1, h2, hcut⟩
    exact ⟨S.subtype (· ∈ x.graph.vertices), h1, h2, hcut⟩

/-! ### Membership of `MinBisection` in `NP` -/

section MinBisectionNP

private def bisectionCrossingPairs (G : Graph) (S : List ℕ) : List (ℕ × ℕ) :=
  (G.distinctVertices.flatMap fun u ↦ G.distinctVertices.map fun v ↦ (u, v)).filter
    fun p ↦ G.adjBool p.1 p.2 && (decide (p.1 ∈ S) && !decide (p.2 ∈ S))

private def checkMinBisection (x : MinBisectionInstance × List ℕ) : Bool :=
  let vs := x.1.graph.distinctVertices
  let s1 := (vs.filter fun v ↦ decide (v ∈ x.2)).length
  let s2 := (vs.filter fun v ↦ !decide (v ∈ x.2)).length
  decide (s1 ≤ s2 + 1) && decide (s2 ≤ s1 + 1) &&
    decide ((bisectionCrossingPairs x.1.graph x.2).length ≤ x.1.bound)

private theorem computableInPolyTime_checkMinBisection :
    ComputableInPolyTime checkMinBisection
      (encPair encMinBisection (encList encNat)) encBool := by
  unfold checkMinBisection bisectionCrossingPairs
  have hs1 : ComputableInPolyTime
      (fun x : MinBisectionInstance × List ℕ ↦
        (x.1.graph.distinctVertices.filter fun v ↦ decide (v ∈ x.2)).length)
      (encPair encMinBisection (encList encNat)) encUnary := by fun_prop
  have hs2 : ComputableInPolyTime
      (fun x : MinBisectionInstance × List ℕ ↦
        (x.1.graph.distinctVertices.filter fun v ↦ !decide (v ∈ x.2)).length)
      (encPair encMinBisection (encList encNat)) encUnary := by fun_prop
  have hcross : ComputableInPolyTime
      (fun x : MinBisectionInstance × List ℕ ↦
        ((x.1.graph.distinctVertices.flatMap fun u ↦
          x.1.graph.distinctVertices.map fun v ↦ (u, v)).filter
          fun p ↦ x.1.graph.adjBool p.1 p.2 &&
            (decide (p.1 ∈ x.2) && !decide (p.2 ∈ x.2))).length)
      (encPair encMinBisection (encList encNat)) encUnary := by fun_prop
  have hcrossBin := ComputableInPolyTime.unary_to_binary.comp hcross
  have h1 : ComputableInPolyTime
      (fun x : MinBisectionInstance × List ℕ ↦
        decide ((x.1.graph.distinctVertices.filter fun v ↦ decide (v ∈ x.2)).length ≤
          (x.1.graph.distinctVertices.filter fun v ↦ !decide (v ∈ x.2)).length + 1))
      (encPair encMinBisection (encList encNat)) encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun x : MinBisectionInstance × List ℕ ↦
        decide ((x.1.graph.distinctVertices.filter fun v ↦ !decide (v ∈ x.2)).length ≤
          (x.1.graph.distinctVertices.filter fun v ↦ decide (v ∈ x.2)).length + 1))
      (encPair encMinBisection (encList encNat)) encBool := by fun_prop
  have h3 : ComputableInPolyTime
      (fun x : MinBisectionInstance × List ℕ ↦
        decide (((x.1.graph.distinctVertices.flatMap fun u ↦
          x.1.graph.distinctVertices.map fun v ↦ (u, v)).filter
          fun p ↦ x.1.graph.adjBool p.1 p.2 &&
            (decide (p.1 ∈ x.2) && !decide (p.2 ∈ x.2))).length ≤ x.1.bound))
      (encPair encMinBisection (encList encNat)) encBool := by fun_prop
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

private theorem card_subtype_eq_filter_length (G : Graph) (l : List ℕ) :
    (l.toFinset.subtype (· ∈ G.vertices)).card =
      (G.distinctVertices.filter fun v ↦ decide (v ∈ l)).length := by
  have hnd : (G.distinctVertices.filter fun v ↦ decide (v ∈ l)).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd,
    ← Finset.card_map (Function.Embedding.subtype (· ∈ G.vertices))]
  congr 1
  ext v
  simp only [Finset.mem_map, Finset.mem_subtype, List.mem_toFinset, List.mem_filter,
    Graph.mem_distinctVertices, decide_eq_true_eq, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  tauto

private theorem card_compl_subtype_eq_filter_length (G : Graph) (l : List ℕ) :
    (l.toFinset.subtype (· ∈ G.vertices))ᶜ.card =
      (G.distinctVertices.filter fun v ↦ !decide (v ∈ l)).length := by
  have hnd : (G.distinctVertices.filter fun v ↦ !decide (v ∈ l)).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd,
    ← Finset.card_map (Function.Embedding.subtype (· ∈ G.vertices))]
  congr 1
  ext v
  simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_subtype, List.mem_toFinset,
    List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true', decide_eq_false_iff_not,
    Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  tauto

private theorem checkMinBisection_eq_true_iff (x : MinBisectionInstance) (l : List ℕ) :
    checkMinBisection (x, l) = true ↔
      let T := l.toFinset.subtype (· ∈ x.graph.vertices)
      T.card ≤ Tᶜ.card + 1 ∧ Tᶜ.card ≤ T.card + 1 ∧
      (x.graph.induced.interedges T Tᶜ).card ≤ x.bound := by
  have hnd : (bisectionCrossingPairs x.graph l).Nodup :=
    (x.graph.nodup_distinctVertices.product x.graph.nodup_distinctVertices).filter _
  have hcross : (x.graph.induced.interedges
      (l.toFinset.subtype (· ∈ x.graph.vertices))
      (l.toFinset.subtype (· ∈ x.graph.vertices))ᶜ).card =
      (bisectionCrossingPairs x.graph l).length := by
    refine SimpleMaxCut.card_interedges_eq_length x.graph l.toFinset hnd fun p ↦ ?_
    simp only [bisectionCrossingPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
      Graph.mem_distinctVertices, Bool.and_eq_true, Graph.adjBool_eq_true_iff,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_toFinset]
    constructor
    · rintro ⟨⟨u, hu, v, hv, rfl⟩, hadj, h1, h2⟩; exact ⟨hu, hv, hadj, h1, h2⟩
    · rintro ⟨hu, hv, hadj, h1, h2⟩; exact ⟨⟨p.1, hu, p.2, hv, rfl⟩, hadj, h1, h2⟩
  simp only [checkMinBisection, Bool.and_eq_true, decide_eq_true_eq,
    ← card_subtype_eq_filter_length, ← card_compl_subtype_eq_filter_length, hcross]
  tauto

/-- `MinBisection` belongs to `NP`. -/
theorem MinBisection_mem_NP : MinBisection ∈ NP encMinBisection := by
  have hset : MinBisection = {x | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧
      let T := S.subtype (· ∈ x.graph.vertices)
      T.card ≤ Tᶜ.card + 1 ∧ Tᶜ.card ≤ T.card + 1 ∧
      (x.graph.induced.interedges T Tᶜ).card ≤ x.bound} :=
    Set.ext fun _ ↦ mem_MinBisection_iff
  rw [hset]
  exact mem_NP_of_subsetWitness (encγ := encNat) (vs := fun x ↦ x.graph.vertices)
    (P := fun x S ↦
      let T := S.subtype (· ∈ x.graph.vertices)
      T.card ≤ Tᶜ.card + 1 ∧ Tᶜ.card ≤ T.card + 1 ∧
      (x.graph.induced.interedges T Tᶜ).card ≤ x.bound)
    (by fun_prop) computableInPolyTime_checkMinBisection
    fun x l _ _ ↦ checkMinBisection_eq_true_iff x l

end MinBisectionNP

/-! ### Polynomial-time reduction from `SimpleMaxCut` to `MinBisection` -/

section MaxCutToMinBisection

/-- Given `G` with `n` distinct vertices, constructs the `2n`-vertex complement-with-padding graph
`H`: vertices are `0, …, 2n - 1`, and distinct `a, b` are adjacent in `H` iff they are NOT both
`< n` and adjacent in `G`. -/
@[expose] def maxCutToMinBisectionGraph (G : Graph) : Graph :=
  let V := G.distinctVertices
  let n := V.length
  let edges := (List.range (2 * n)).flatMap fun a ↦
    ((List.range (2 * n)).filter fun b ↦
      decide (a < b) &&
        !(decide (a < n) && decide (b < n) && G.adjBool (V.getD a 0) (V.getD b 0))).map
      fun b ↦ (a, b)
  ⟨List.range (2 * n), edges⟩

/-- Reduction from `SimpleMaxCut` to `MinBisection` on valid bounds `k ≤ n²`. -/
@[expose] def maxCutToMinBisection (x : SimpleMaxCutInstance) : MinBisectionInstance :=
  let n := x.graph.distinctVertices.length
  ⟨maxCutToMinBisectionGraph x.graph, n * n - x.bound⟩

/-- Polynomial-time guard `k ≤ n²` for `SimpleMaxCut` instances. -/
@[expose] def maxCutBoundGuard (x : SimpleMaxCutInstance) : Bool :=
  let n := x.graph.distinctVertices.length
  decide (x.bound ≤ n * n)

/-- Fixed NO-instance of `MinBisection`: `K₂` with edge-cut bound `0`. -/
@[expose] def minBisectionNoInstance : MinBisectionInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩

private theorem minBisectionNoInstance_not_mem : minBisectionNoInstance ∉ MinBisection := by
  let K2 : Graph := ⟨[0, 1], [(0, 1)]⟩
  change ¬ ∃ S : Finset {v // v ∈ K2.vertices},
    S.card ≤ Sᶜ.card + 1 ∧ Sᶜ.card ≤ S.card + 1 ∧ (K2.induced.interedges S Sᶜ).card ≤ 0
  rintro ⟨S, h1, h2, hcut⟩
  have hcard_univ : Fintype.card {v // v ∈ K2.vertices} = 2 := by
    rw [Graph.card_vertexSubtype K2]; decide
  have hsum : S.card + Sᶜ.card = 2 := by
    rw [Finset.card_add_card_compl, hcard_univ]
  have hS1 : S.card = 1 := by omega
  have hSc1 : Sᶜ.card = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
  have huv_ne : u ≠ v := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hu)
  have huv_val : u.1 ≠ v.1 := fun h ↦ huv_ne (Subtype.ext h)
  have hu01 : u.1 = 0 ∨ u.1 = 1 := by simpa [K2] using u.2
  have hv01 : v.1 = 0 ∨ v.1 = 1 := by simpa [K2] using v.2
  have hadj : K2.induced.Adj u v := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    refine ⟨huv_val, ?_⟩
    rcases hu01 with h0 | h1 <;> rcases hv01 with h0' | h1'
    · omega
    · left; simp [K2, h0, h1']
    · right; simp [K2, h1, h0']
    · omega
  have hmem : (u, v) ∈ K2.induced.interedges S Sᶜ := by
    rw [SimpleGraph.mem_interedges_iff]
    exact ⟨hu, hv, hadj⟩
  have hpos : 0 < (K2.induced.interedges S Sᶜ).card :=
    Finset.card_pos.mpr ⟨(u, v), hmem⟩
  omega

private theorem range_binary_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (f x)) enc (encList encNat) := by
  have h : ComputableInPolyTime (fun x ↦ (List.range (f x)).map (fun k : ℕ ↦ k))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  simpa using h

private theorem computableInPolyTime_maxCutToMinBisectionGraph :
    ComputableInPolyTime maxCutToMinBisectionGraph encGraph encGraph := by
  have h2n : ComputableInPolyTime (fun G : Graph ↦ 2 * G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hverts : ComputableInPolyTime (fun G : Graph ↦ List.range (2 * G.distinctVertices.length))
      encGraph (encList encNat) := range_binary_polyTime h2n
  have hedges : ComputableInPolyTime (fun G : Graph ↦
      (List.range (2 * G.distinctVertices.length)).flatMap fun a ↦
        ((List.range (2 * G.distinctVertices.length)).filter fun b ↦
          decide (a < b) &&
            !(decide (a < G.distinctVertices.length) && decide (b < G.distinctVertices.length) &&
              G.adjBool (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0))).map
          fun b ↦ (a, b)) encGraph (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp h2n)
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · apply ComputableInPolyTime.filterWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp (h2n.comp (ComputableInPolyTime.fst _ _)))
      have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
      have ha : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hb : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hV : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
          (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
        Graph.computableInPolyTime_distinctVertices.comp hG
      have hn : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hva : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦
          q.1.1.distinctVertices.getD q.1.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hV ha 0
      have hvb : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦
          q.1.1.distinctVertices.getD q.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hV hb 0
      have hadj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0))
          (encPair (encPair encGraph encUnary) encUnary) encBool :=
        Graph.computableInPolyTime_adjBool_comp hG hva hvb
      fun_prop
    · exact (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  exact encGraph_mk_polyTime hverts hedges

private theorem computableInPolyTime_maxCutBoundGuard :
    ComputableInPolyTime maxCutBoundGuard encSimpleMaxCut encBool := by
  unfold maxCutBoundGuard
  have hn : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by fun_prop
  have hnn : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length *
        x.graph.distinctVertices.length)
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mul' hn hn)
  have hbd : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.bound)
      encSimpleMaxCut encNat := by fun_prop
  fun_prop

private theorem computableInPolyTime_maxCutToMinBisection :
    ComputableInPolyTime maxCutToMinBisection encSimpleMaxCut encMinBisection := by
  unfold maxCutToMinBisection
  have hG : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦
      maxCutToMinBisectionGraph x.graph) encSimpleMaxCut encGraph :=
    computableInPolyTime_maxCutToMinBisectionGraph.comp (by fun_prop)
  have hn : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by fun_prop
  have hnn : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length *
        x.graph.distinctVertices.length)
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mul' hn hn)
  have hsub : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        x.graph.distinctVertices.length * x.graph.distinctVertices.length - x.bound)
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.binary_sub' hnn (by fun_prop)
  exact encMinBisection_mk_polyTime hG hsub

private theorem maxCutToMinBisectionGraph_adj_iff (G : Graph) {u v : ℕ}
    (hu : u < 2 * G.distinctVertices.length) (hv : v < 2 * G.distinctVertices.length) :
    (maxCutToMinBisectionGraph G).toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ¬ (u < G.distinctVertices.length ∧ v < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [maxCutToMinBisectionGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Graph.adjBool_eq_false_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, hmem | hmem⟩
    · rcases hmem with ⟨a, _, b, ⟨_, hab, hnot⟩, rfl, rfl⟩
      refine ⟨hne, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
      rcases hnot with (hnot | hnot) | hnot
      · exact hnot h1
      · exact hnot h2
      · exact hnot h3
    · rcases hmem with ⟨a, _, b, ⟨_, hab, hnot⟩, rfl, rfl⟩
      refine ⟨hne, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
      rcases hnot with (hnot | hnot) | hnot
      · exact hnot h2
      · exact hnot h1
      · exact hnot h3.symm
  · rintro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      refine ⟨u, hu, v, ⟨hv, hlt, ?_⟩, rfl, rfl⟩
      by_cases h1 : u < G.distinctVertices.length
      · by_cases h2 : v < G.distinctVertices.length
        · right; exact fun hadj ↦ hnot ⟨h1, h2, hadj⟩
        · left; right; exact h2
      · left; left; exact h1
    · right
      refine ⟨v, hv, u, ⟨hu, hgt, ?_⟩, rfl, rfl⟩
      by_cases h1 : v < G.distinctVertices.length
      · by_cases h2 : u < G.distinctVertices.length
        · right; exact fun hadj ↦ hnot ⟨h2, h1, hadj.symm⟩
        · left; right; exact h2
      · left; left; exact h1

private theorem maxCutToMinBisection_cut_sum (G : Graph)
    (T : Finset {v // v ∈ (maxCutToMinBisectionGraph G).vertices})
    (hTcard : T.card = G.distinctVertices.length) :
    let n := G.distinctVertices.length
    let S : Finset {v // v ∈ G.vertices} :=
      Finset.univ.filter fun w ↦
        (⟨(G.vertexEquiv.symm w).1,
          List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩ :
          {v // v ∈ (maxCutToMinBisectionGraph G).vertices}) ∈ T
    ((maxCutToMinBisectionGraph G).induced.interedges T Tᶜ).card +
      (G.induced.interedges S Sᶜ).card = n * n := by
  intro n S
  have hHcard : Fintype.card {v // v ∈ (maxCutToMinBisectionGraph G).vertices} = 2 * n := by
    rw [Graph.card_vertexSubtype]
    change (List.range (2 * n)).toFinset.card = 2 * n
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hTccard : Tᶜ.card = n := by
    have := Finset.card_add_card_compl T
    rw [hHcard, hTcard] at this; omega
  have hprod : (T ×ˢ Tᶜ).card = n * n := by rw [Finset.card_product, hTcard, hTccard]
  let H := maxCutToMinBisectionGraph G
  have hpart : (H.induced.interedges T Tᶜ).card +
      ((T ×ˢ Tᶜ).filter fun p ↦ ¬ H.induced.Adj p.1 p.2).card = (T ×ˢ Tᶜ).card := by
    have hEq : H.induced.interedges T Tᶜ = (T ×ˢ Tᶜ).filter fun p ↦ H.induced.Adj p.1 p.2 := by
      ext ⟨a, b⟩
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hEq, Finset.card_filter_add_card_filter_not]
  have hbij : ((T ×ˢ Tᶜ).filter fun p ↦ ¬ H.induced.Adj p.1 p.2).card =
      (G.induced.interedges S Sᶜ).card := by
    refine Finset.card_bij
      (fun p hp ↦
        have hnot : ¬ H.induced.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
        have hne : p.1.1 ≠ p.2.1 := fun heq ↦ by
          have hp12 : p.1 = p.2 := Subtype.ext heq
          have ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact (Finset.mem_compl.mp h2) (hp12 ▸ h1)
        have hlt1 : p.1.1 < n := by
          have h1 := List.mem_range.mp p.1.2
          have h2 := List.mem_range.mp p.2.2
          rw [Graph.induced_adj, maxCutToMinBisectionGraph_adj_iff G h1 h2] at hnot
          push Not at hnot; exact (hnot hne).1
        have hlt2 : p.2.1 < n := by
          have h1 := List.mem_range.mp p.1.2
          have h2 := List.mem_range.mp p.2.2
          rw [Graph.induced_adj, maxCutToMinBisectionGraph_adj_iff G h1 h2] at hnot
          push Not at hnot; exact (hnot hne).2.1
        (G.vertexEquiv ⟨p.1.1, hlt1⟩, G.vertexEquiv ⟨p.2.1, hlt2⟩))
      ?_ ?_ ?_
    · intro p hp
      have ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hnot : ¬ H.induced.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hne : p.1.1 ≠ p.2.1 := fun heq ↦
        (Finset.mem_compl.mp hp2) ((Subtype.ext heq) ▸ hp1)
      have h1 := List.mem_range.mp p.1.2
      have h2 := List.mem_range.mp p.2.2
      rw [Graph.induced_adj, maxCutToMinBisectionGraph_adj_iff G h1 h2] at hnot
      push Not at hnot
      obtain ⟨hlt1, hlt2, hadj⟩ := hnot hne
      rw [SimpleGraph.mem_interedges_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hp1
      · simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]
        exact Finset.mem_compl.mp hp2
      · rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
        exact hadj
    · intro p1 hp1 p2 hp2 heq
      have h1 := congrArg (fun q ↦ (G.vertexEquiv.symm q.1).1) heq
      have h2 := congrArg (fun q ↦ (G.vertexEquiv.symm q.2).1) heq
      simp only [Equiv.symm_apply_apply] at h1 h2
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro q hq
      rw [SimpleGraph.mem_interedges_iff] at hq
      obtain ⟨hq1, hq2, hadj⟩ := hq
      let i1 := G.vertexEquiv.symm q.1
      let i2 := G.vertexEquiv.symm q.2
      let v1 : {v // v ∈ H.vertices} :=
        ⟨i1.1, List.mem_range.mpr (by have := i1.isLt; omega)⟩
      let v2 : {v // v ∈ H.vertices} :=
        ⟨i2.1, List.mem_range.mpr (by have := i2.isLt; omega)⟩
      have hv1T : v1 ∈ T := (Finset.mem_filter.mp hq1).2
      have hv2Tc : v2 ∈ Tᶜ := by
        rw [Finset.mem_compl] at hq2 ⊢
        intro hmem; exact hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      have hnot_adj : ¬ H.induced.Adj v1 v2 := by
        rw [Graph.induced_adj, maxCutToMinBisectionGraph_adj_iff G
          (List.mem_range.mp v1.2) (List.mem_range.mp v2.2)]
        rintro ⟨_, hno⟩
        apply hno
        refine ⟨i1.isLt, i2.isLt, ?_⟩
        rw [← Graph.vertexEquiv_apply G i1, ← Graph.vertexEquiv_apply G i2]
        simp only [i1, i2, Equiv.apply_symm_apply]
        exact hadj
      refine ⟨(v1, v2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1T, hv2Tc⟩, hnot_adj⟩, ?_⟩
      exact Prod.ext (G.vertexEquiv.apply_symm_apply q.1) (G.vertexEquiv.apply_symm_apply q.2)
  dsimp only [H] at hpart hbij
  omega

private theorem maxCutToMinBisection_mem_iff (x : SimpleMaxCutInstance) :
    x ∈ SimpleMaxCut ↔ maxCutBoundGuard x = true ∧ maxCutToMinBisection x ∈ MinBisection := by
  let G := x.graph
  let n := G.distinctVertices.length
  let H := maxCutToMinBisectionGraph G
  have hHcard : Fintype.card {v // v ∈ H.vertices} = 2 * n := by
    rw [Graph.card_vertexSubtype]
    change (List.range (2 * n)).toFinset.card = 2 * n
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hGcard : Fintype.card {v // v ∈ G.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  constructor
  · rintro ⟨S, hS⟩
    have hcut_le : (G.induced.interedges S Sᶜ).card ≤ n * n := by
      have hsub : G.induced.interedges S Sᶜ ⊆ S ×ˢ Sᶜ := fun p hp ↦ by
        rw [SimpleGraph.mem_interedges_iff] at hp
        exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
      calc (G.induced.interedges S Sᶜ).card
          ≤ (S ×ˢ Sᶜ).card := Finset.card_le_card hsub
        _ = S.card * Sᶜ.card := Finset.card_product S Sᶜ
        _ ≤ n * n := Nat.mul_le_mul (by rw [← hGcard]; exact Finset.card_le_univ S)
            (by rw [← hGcard]; exact Finset.card_le_univ Sᶜ)
    have hbound : x.bound ≤ n * n := hS.trans hcut_le
    refine ⟨by simp only [maxCutBoundGuard, decide_eq_true_eq]; exact hbound, ?_⟩
    -- Build `T` of size `n`: image of `S` in `0..n-1` plus `n - S.card` vertices from `n..2n-1`.
    let T1 : Finset {v // v ∈ H.vertices} :=
      S.map ⟨fun w ↦ ⟨(G.vertexEquiv.symm w).1,
          List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩,
        fun w1 w2 h ↦ G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val h))⟩
    let T2 : Finset {v // v ∈ H.vertices} :=
      (Finset.univ : Finset (Fin (n - S.card))).map ⟨fun j ↦ ⟨n + j.1,
          List.mem_range.mpr (by have := j.isLt; omega)⟩,
        fun j1 j2 h ↦ Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega)⟩
    have hdisj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_map.mp hv1 with ⟨w, _, hw⟩
      rcases Finset.mem_map.mp hv2 with ⟨j, _, hj⟩
      have h1 : (G.vertexEquiv.symm w).1 = v.1 := congrArg Subtype.val hw
      have h2 : n + j.1 = v.1 := congrArg Subtype.val hj
      have hlt : (G.vertexEquiv.symm w).1 < n := (G.vertexEquiv.symm w).isLt
      omega
    have hS_le_n : S.card ≤ n := by rw [← hGcard]; exact Finset.card_le_univ S
    let T := T1 ∪ T2
    have hTcard : T.card = n := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hTccard : Tᶜ.card = n := by
      have := Finset.card_add_card_compl T; rw [hHcard, hTcard] at this; omega
    have hsum := maxCutToMinBisection_cut_sum G T hTcard
    have hSeq : (Finset.univ.filter fun w : {v // v ∈ G.vertices} ↦
        (⟨(G.vertexEquiv.symm w).1,
          List.mem_range.mpr (by have := (G.vertexEquiv.symm w).isLt; omega)⟩ :
          {v // v ∈ H.vertices}) ∈ T) = S := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_union,
        T1, T2, Finset.mem_map]
      constructor
      · rintro (⟨w', hw', hww'⟩ | ⟨j, hj⟩)
        · have : w' = w := G.vertexEquiv.symm.injective (Fin.ext (congrArg Subtype.val hww'))
          exact this ▸ hw'
        · have hval : n + j.1 = (G.vertexEquiv.symm w).1 := congrArg Subtype.val hj
          have hlt : (G.vertexEquiv.symm w).1 < n := (G.vertexEquiv.symm w).isLt
          omega
      · intro hw; left; exact ⟨w, hw, rfl⟩
    dsimp only at hsum
    rw [hSeq] at hsum
    refine ⟨T, by change T.card ≤ Tᶜ.card + 1; omega, by change Tᶜ.card ≤ T.card + 1; omega, ?_⟩
    change ((maxCutToMinBisectionGraph G).induced.interedges T Tᶜ).card ≤ n * n - x.bound
    have hS' : x.bound ≤ (G.induced.interedges S Sᶜ).card := hS
    change ((maxCutToMinBisectionGraph G).induced.interedges T Tᶜ).card +
      (G.induced.interedges S Sᶜ).card = n * n at hsum
    omega
  · rintro ⟨hguard, ⟨T, h1, h2, hcut⟩⟩
    have hbound : x.bound ≤ n * n := by
      simpa only [maxCutBoundGuard, decide_eq_true_eq] using hguard
    have hsum_card : T.card + Tᶜ.card = 2 * n := by
      rw [Finset.card_add_card_compl]; exact hHcard
    have hTcard : T.card = n := by omega
    let T' : Finset {v // v ∈ (maxCutToMinBisectionGraph G).vertices} := T
    obtain ⟨S, hsum⟩ : ∃ S : Finset {v // v ∈ G.vertices},
        ((maxCutToMinBisectionGraph G).induced.interedges T' T'ᶜ).card +
          (G.induced.interedges S Sᶜ).card =
          G.distinctVertices.length * G.distinctVertices.length :=
      ⟨_, maxCutToMinBisection_cut_sum G T' hTcard⟩
    change ((maxCutToMinBisectionGraph G).induced.interedges T' T'ᶜ).card ≤
      G.distinctVertices.length * G.distinctVertices.length - x.bound at hcut
    refine ⟨S, ?_⟩
    change x.bound ≤ (G.induced.interedges S Sᶜ).card
    dsimp only [n] at hbound
    omega

/-- `SimpleMaxCut` reduces to `MinBisection` in polynomial time. -/
theorem polyTimeReducible_SimpleMaxCut_MinBisection :
    PolyTimeReducible encSimpleMaxCut encMinBisection SimpleMaxCut MinBisection :=
  .of_guard minBisectionNoInstance computableInPolyTime_maxCutBoundGuard
    computableInPolyTime_maxCutToMinBisection minBisectionNoInstance_not_mem
    maxCutToMinBisection_mem_iff

/-- `MinBisection` is `NP`-hard. -/
theorem MinBisection_npHard : NPHard encMinBisection MinBisection :=
  SimpleMaxCut_npHard.trans polyTimeReducible_SimpleMaxCut_MinBisection

/-- `MinBisection` is `NP`-complete. -/
theorem MinBisection_npComplete : NPComplete encMinBisection MinBisection :=
  ⟨MinBisection_mem_NP, MinBisection_npHard⟩

end MaxCutToMinBisection

end Papers.arxiv_2112_07524
