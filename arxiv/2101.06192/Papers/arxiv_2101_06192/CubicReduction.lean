module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2101_06192.CubicGadget
public import Papers.arxiv_2101_06192.GroupHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Group Forest Closeness Centrality (Theorem 2)

This module completes the proof of **Theorem 2** (`thm:GFC-NP-hard`, `main.tex:784-787`)
unconditionally under standard Lean axioms by combining the 3-regular gadget (`CubicGadget.lean`),
the exact 3-regular forest-closeness threshold (`GroupHardness.lean`), and polynomial-time
computability in `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2101_06192.GroupForestClosenessInstance`: input `(graph, k, threshNum, threshDen)`
  with framed binary encoding `encGroupForestClosenessInstance`.
* `Papers.arxiv_2101_06192.GroupForestCloseness`: decision problem asking whether there exists a
  `k`-vertex subset `S` whose unweighted group forest closeness (`α = 1`) is at least
  `threshNum / threshDen`.
* `Papers.arxiv_2101_06192.CubicVertexCover`: Vertex Cover restricted to 3-regular graphs.
* `Papers.arxiv_2101_06192.toCubicVertexCover`,
  `Papers.arxiv_2101_06192.toGroupForestCloseness`: polynomial-time reductions from
  `Cslib.Complexity.IndependentSet`.

## Main results

* `Papers.arxiv_2101_06192.cubicVertexCover_npHard`: Vertex Cover on 3-regular graphs is NP-hard.
* `Papers.arxiv_2101_06192.polyTimeReducible_IndependentSet_groupForestCloseness`:
  polynomial-time reduction from `Cslib.Complexity.IndependentSet` to `GroupForestCloseness`.
* `Papers.arxiv_2101_06192.groupForestCloseness_npHard`: **Theorem 2** (`thm:GFC-NP-hard`):
  `GroupForestCloseness` is NP-hard.
-/

public section

namespace Papers.arxiv_2101_06192

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Decision Problem and Encoding -/

/-- An instance `(graph, k, threshNum, threshDen)` of the **Group Forest Closeness** decision
problem with rational threshold `threshNum / threshDen` (`α = 1`, unweighted graph). -/
@[ext]
structure GroupForestClosenessInstance where
  /-- The input unweighted graph. -/
  graph : Cslib.Complexity.Graph
  /-- The target group size `k`. -/
  k : ℕ
  /-- Numerator of the rational closeness threshold. -/
  threshNum : ℕ
  /-- Denominator of the rational closeness threshold (positive for valid instances). -/
  threshDen : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `GroupForestClosenessInstance`. -/
enc_structure encGroupForestClosenessInstance : GroupForestClosenessInstance where
  graph : encGraph,
  k : encNat,
  threshNum : encNat,
  threshDen : encNat

attribute [local fun_prop] encGroupForestClosenessInstance_graph_polyTime
  encGroupForestClosenessInstance_k_polyTime
  encGroupForestClosenessInstance_threshNum_polyTime
  encGroupForestClosenessInstance_threshDen_polyTime
  encGroupForestClosenessInstance_mk_polyTime

/-- The **Group Forest Closeness** decision problem (`main.tex:776-787`): given a graph `G`,
a cardinality `k`, and a positive-denominator rational threshold `p / q`, decide whether there
exists a subset `S` of `k` declared vertices with unweighted group forest closeness (`α = 1`) at
least `p / q`. -/
def GroupForestCloseness : Set GroupForestClosenessInstance :=
  {x | 0 < x.threshDen ∧ ∃ S : Finset {v // v ∈ x.graph.vertices}, S.card = x.k ∧
    (x.threshNum : ℝ) / (x.threshDen : ℝ) ≤
      (WeightedGraph.ofSimpleGraph x.graph.induced).groupForestCloseness 1 zero_le_one S}

/-- **Cubic Vertex Cover**: the Vertex Cover decision problem restricted to 3-regular graphs. -/
def CubicVertexCover : Set VertexCoverInstance :=
  {x | (∀ v : {v // v ∈ x.graph.vertices}, x.graph.induced.degree v = 3) ∧
    x ∈ Cslib.Complexity.VertexCover}

/-! ### Base 3-Regular Graph `K₄` -/

/-- The complete graph `K₄` on `[0, 1, 2, 3]` as a `Cslib.Complexity.Graph`. -/
def k4Graph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩

/-- Fixed YES instance of `CubicVertexCover` (`K₄` with `k = 3`). -/
def yesCubicVC : VertexCoverInstance := ⟨k4Graph, 3⟩

/-- Fixed NO instance of `CubicVertexCover` (`K₄` with `k = 2`). -/
def noCubicVC : VertexCoverInstance := ⟨k4Graph, 2⟩

/-- Fixed YES instance of `GroupForestCloseness` (`K₄` with `k = 3`, threshold `60 / 32`). -/
def yesGFC : GroupForestClosenessInstance := ⟨k4Graph, 3, 60, 32⟩

/-- Fixed NO instance of `GroupForestCloseness` (`K₄` with `k = 2`, threshold `56 / 46`). -/
def noGFC : GroupForestClosenessInstance := ⟨k4Graph, 2, 56, 46⟩

private theorem k4Graph_adj_iff (u v : {w // w ∈ k4Graph.vertices}) :
    k4Graph.induced.Adj u v ↔ u ≠ v := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  rw [ne_eq, Subtype.mk.injEq]
  simp only [k4Graph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, ne_eq, k4Graph,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> decide

private theorem k4Graph_regular (v : {w // w ∈ k4Graph.vertices}) :
    k4Graph.induced.degree v = 3 := by
  have hcard : Fintype.card {w // w ∈ k4Graph.vertices} = 4 := by
    rw [Graph.card_vertexSubtype]; decide
  have hnbr : k4Graph.induced.neighborFinset v = Finset.univ.erase v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, k4Graph_adj_iff, Finset.mem_erase]
    simp [eq_comm]
  rw [SimpleGraph.degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    hcard]

private theorem yesCubicVC_mem : yesCubicVC ∈ CubicVertexCover := by
  refine ⟨k4Graph_regular, ?_⟩
  rw [Cslib.Complexity.mem_VertexCover_iff]
  refine ⟨{0, 1, 2}, fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [yesCubicVC, k4Graph, List.mem_cons, List.not_mem_nil, or_false]
    tauto, ?_, by decide⟩
  intro u hu v hv hadj
  have hne : u ≠ v := (Graph.toSimpleGraph_adj.mp hadj).1
  simp only [yesCubicVC, k4Graph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem noCubicVC_notMem : noCubicVC ∉ CubicVertexCover := by
  rintro ⟨_, hvc⟩
  rw [Cslib.Complexity.mem_VertexCover_iff] at hvc
  obtain ⟨S, hSV, hcov, hScard⟩ := hvc
  have hsub : S ⊆ ({0, 1, 2, 3} : Finset ℕ) := fun v hv ↦ by
    have hmem := hSV v hv
    simp only [noCubicVC, k4Graph, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hmem
  have hdiff_card : (({0, 1, 2, 3} : Finset ℕ) \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hScard]; decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (({0, 1, 2, 3} : Finset ℕ) \ S).card)
  rw [Finset.mem_sdiff] at hu hv
  have huV : u ∈ k4Graph.vertices := by
    have h1 := hu.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    simp only [k4Graph, List.mem_cons, List.not_mem_nil, or_false]
    exact h1
  have hvV : v ∈ k4Graph.vertices := by
    have h1 := hv.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    simp only [k4Graph, List.mem_cons, List.not_mem_nil, or_false]
    exact h1
  have hadj : k4Graph.toSimpleGraph.Adj u v :=
    (k4Graph_adj_iff ⟨u, huV⟩ ⟨v, hvV⟩).mpr (by simp [huv])
  exact (hcov u huV v hvV hadj).elim hu.2 hv.2

/-- The fixed YES instance belongs to `GroupForestCloseness`. -/
theorem yesGFC_mem : yesGFC ∈ GroupForestCloseness := by
  have hcard : Fintype.card {w // w ∈ k4Graph.vertices} = 4 := by
    rw [Graph.card_vertexSubtype]; decide
  have hiff := cubic_exists_groupForestCloseness_ge_iff_vertexCover
    (V := {w // w ∈ k4Graph.vertices}) k4Graph_regular (k := 3) (by omega) (by omega)
  rw [hcard] at hiff
  refine ⟨by decide, ?_⟩
  obtain ⟨S, hvc, hSc⟩ := yesCubicVC_mem.2
  have h := hiff.mpr ⟨S, hvc, hSc⟩
  simpa [yesGFC] using h

/-- The fixed NO instance does not belong to `GroupForestCloseness`. -/
theorem noGFC_notMem : noGFC ∉ GroupForestCloseness := by
  have hcard : Fintype.card {w // w ∈ k4Graph.vertices} = 4 := by
    rw [Graph.card_vertexSubtype]; decide
  have hiff := cubic_exists_groupForestCloseness_ge_iff_vertexCover
    (V := {w // w ∈ k4Graph.vertices}) k4Graph_regular (k := 2) (by omega) (by omega)
  rw [hcard] at hiff
  rintro ⟨_, S, hSc, hcl⟩
  have h : ∃ S : Finset {w // w ∈ k4Graph.vertices}, S.card = 2 ∧
      ((4 * (3 * 4 + 2) : ℕ) : ℝ) / ((16 + (3 * 4 + 2 + 1) * (4 - 2) : ℕ) : ℝ) ≤
        (WeightedGraph.ofSimpleGraph k4Graph.induced).groupForestCloseness 1 zero_le_one S :=
    ⟨S, hSc, by simpa [noGFC] using hcl⟩
  exact noCubicVC_notMem ⟨k4Graph_regular, hiff.mp h⟩

/-! ### Reductions and Correctness -/

/-- Polynomial-time reduction from `Cslib.Complexity.IndependentSet` to `CubicVertexCover`. -/
def toCubicVertexCover (x : IndependentSetInstance) : VertexCoverInstance :=
  let n := x.graph.distinctVertices.length
  if x.m = 0 then
    yesCubicVC
  else if n < x.m then
    noCubicVC
  else if n ≤ 1 then
    yesCubicVC
  else
    ⟨cubicGraph x.graph, 7 * n * n + 3 * n - x.m⟩

/-- Polynomial-time reduction from `Cslib.Complexity.IndependentSet` to `GroupForestCloseness`. -/
def toGroupForestCloseness (x : IndependentSetInstance) : GroupForestClosenessInstance :=
  let n := x.graph.distinctVertices.length
  if x.m = 0 then
    yesGFC
  else if n < x.m then
    noGFC
  else if n ≤ 1 then
    yesGFC
  else
    let N := cubicNumVerts n
    let K := 7 * n * n + 3 * n - x.m
    ⟨cubicGraph x.graph, K, 4 * (3 * N + K), 16 + (3 * N + K + 1) * (N - K)⟩

private theorem indepSet_zero_mem (G : Cslib.Complexity.Graph) :
    (⟨G, 0⟩ : IndependentSetInstance) ∈ Cslib.Complexity.IndependentSet :=
  ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩

private theorem indepSet_gt_notMem (G : Cslib.Complexity.Graph) {m : ℕ}
    (hm : G.distinctVertices.length < m) :
    (⟨G, m⟩ : IndependentSetInstance) ∉ Cslib.Complexity.IndependentSet := by
  rintro ⟨S, _, hScard⟩
  dsimp only at hScard
  have hle : S.card ≤ Fintype.card {v // v ∈ G.vertices} := Finset.card_le_univ S
  rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hle
  omega

private theorem indepSet_one_mem (G : Cslib.Complexity.Graph)
    (h1 : G.distinctVertices.length = 1) :
    (⟨G, 1⟩ : IndependentSetInstance) ∈ Cslib.Complexity.IndependentSet := by
  have hpos : 0 < G.distinctVertices.length := by omega
  let v := G.vertexEquiv ⟨0, hpos⟩
  exact ⟨{v}, by simp [SimpleGraph.isNIndepSet_iff]⟩

/-- Correctness of the reduction `toCubicVertexCover`:
`toCubicVertexCover x ∈ CubicVertexCover ↔ x ∈ IndependentSet`. -/
theorem toCubicVertexCover_mem_iff (x : IndependentSetInstance) :
    toCubicVertexCover x ∈ CubicVertexCover ↔ x ∈ Cslib.Complexity.IndependentSet := by
  obtain ⟨G, m⟩ := x
  dsimp only [toCubicVertexCover]
  split_ifs with hm0 hgt hn1
  · subst hm0; exact ⟨fun _ ↦ indepSet_zero_mem G, fun _ ↦ yesCubicVC_mem⟩
  · exact ⟨fun h ↦ absurd h noCubicVC_notMem, fun h ↦ absurd h (indepSet_gt_notMem G hgt)⟩
  · have hm1 : m = 1 := by omega
    have hlen1 : G.distinctVertices.length = 1 := by omega
    subst hm1
    exact ⟨fun _ ↦ indepSet_one_mem G hlen1, fun _ ↦ yesCubicVC_mem⟩
  · have hn2 : 2 ≤ G.distinctVertices.length := by omega
    have hmle : m ≤ G.distinctVertices.length := by omega
    constructor
    · intro h; exact (cubicGraph_vc_iff G hn2 hmle).mp h.2
    · intro h; exact ⟨cubicGraph_regular G hn2, (cubicGraph_vc_iff G hn2 hmle).mpr h⟩

/-- Correctness of the reduction `toGroupForestCloseness`:
`toGroupForestCloseness x ∈ GroupForestCloseness ↔ x ∈ IndependentSet`. -/
theorem toGroupForestCloseness_mem_iff (x : IndependentSetInstance) :
    toGroupForestCloseness x ∈ GroupForestCloseness ↔ x ∈ Cslib.Complexity.IndependentSet := by
  obtain ⟨G, m⟩ := x
  dsimp only [toGroupForestCloseness]
  split_ifs with hm0 hgt hn1
  · subst hm0; exact ⟨fun _ ↦ indepSet_zero_mem G, fun _ ↦ yesGFC_mem⟩
  · exact ⟨fun h ↦ absurd h noGFC_notMem, fun h ↦ absurd h (indepSet_gt_notMem G hgt)⟩
  · have hm1 : m = 1 := by omega
    have hlen1 : G.distinctVertices.length = 1 := by omega
    subst hm1
    exact ⟨fun _ ↦ indepSet_one_mem G hlen1, fun _ ↦ yesGFC_mem⟩
  · have hn2 : 2 ≤ G.distinctVertices.length := by omega
    have hmle : m ≤ G.distinctVertices.length := by omega
    let n := G.distinctVertices.length
    let N := cubicNumVerts n
    let K := 7 * n * n + 3 * n - m
    have hK1 : 1 ≤ K := by
      dsimp only [K]
      have : m + 1 ≤ 7 * n * n + 3 * n := by nlinarith
      omega
    have hKN : K ≤ N := by
      dsimp only [K, N]
      rw [cubicNumVerts_eq]
      have : 7 * n * n + 3 * n - m ≤ 7 * n * n + 3 * n := Nat.sub_le _ _
      nlinarith
    have hcard : Fintype.card {v // v ∈ (cubicGraph G).vertices} = N :=
      cubicGraph_card_vertices G
    have hden_pos : 0 < 16 + (3 * N + K + 1) * (N - K) := by omega
    have hiff := cubic_exists_groupForestCloseness_ge_iff_vertexCover
      (V := {v // v ∈ (cubicGraph G).vertices}) (cubicGraph_regular G hn2) (k := K) hK1
      (hcard ▸ hKN)
    rw [hcard] at hiff
    have hgfc : (⟨cubicGraph G, K, 4 * (3 * N + K), 16 + (3 * N + K + 1) * (N - K)⟩ :
        GroupForestClosenessInstance) ∈ GroupForestCloseness ↔
        (⟨cubicGraph G, K⟩ : VertexCoverInstance) ∈ Cslib.Complexity.VertexCover := by
      simp only [GroupForestCloseness, Set.mem_ofPred_eq, hden_pos, true_and]
      exact hiff
    exact hgfc.trans (cubicGraph_vc_iff G hn2 hmle)

/-! ### Polynomial-Time Computability and NP-Hardness (Theorem 2) -/

private theorem computableInPolyTime_range_nat :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have h := mapWithInput (f := fun (_ : ℕ) (k : ℕ) ↦ k) range
    (unary_to_binary.comp (snd encUnary encUnary))
  simpa using h

private theorem computableInPolyTime_pairNat {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (f x, g x)) encIn (encPair encNat encNat) :=
  (unary_to_binary.comp hf).prod (unary_to_binary.comp hg)

private theorem computableInPolyTime_consEdge {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ} {rest : γ → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hrest : ComputableInPolyTime rest encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ (f x, g x) :: rest x) encIn
      (encList (encPair encNat encNat)) :=
  (computableInPolyTime_pairNat hf hg).cons' hrest

private theorem computableInPolyTime_appendEdges {γ : Type} {encIn : γ ↪ List Bool}
    {l₁ l₂ : γ → List (ℕ × ℕ)}
    (h₁ : ComputableInPolyTime l₁ encIn (encList (encPair encNat encNat)))
    (h₂ : ComputableInPolyTime l₂ encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ l₁ x ++ l₂ x) encIn (encList (encPair encNat encNat)) :=
  h₁.listAppend' h₂

private theorem computableInPolyTime_k4PlusEdges :
    ComputableInPolyTime k4PlusEdges encUnary (encList (encPair encNat encNat)) := by
  have hc (c₁ c₂ : ℕ) {rest : ℕ → List (ℕ × ℕ)}
      (hrest : ComputableInPolyTime rest encUnary (encList (encPair encNat encNat))) :
      ComputableInPolyTime (fun b : ℕ ↦ (b + c₁, b + c₂) :: rest b)
        encUnary (encList (encPair encNat encNat)) :=
    computableInPolyTime_consEdge (by fun_prop) (by fun_prop) hrest
  have hbase : k4PlusEdges = fun b ↦
      (b + 0, b + 1) :: (b + 0, b + 2) :: (b + 1, b + 3) :: (b + 1, b + 4) ::
      (b + 2, b + 3) :: (b + 2, b + 4) :: (b + 3, b + 4) :: [] := by
    funext b; rw [k4PlusEdges_eq]; simp
  rw [hbase]
  exact hc 0 1 (hc 0 2 (hc 1 3 (hc 1 4 (hc 2 3 (hc 2 4 (hc 3 4 (const [])))))))

private theorem computableInPolyTime_cubicPathEdges :
    ComputableInPolyTime cubicPathEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show cubicPathEdges = fun n ↦ (List.range n).flatMap fun i ↦
      (List.range (n - 1)).flatMap fun j ↦
        [(idA n i j, idB n i j), (idB n i j, idA n i (j + 1)),
         (idB n i j, idQ n i j 0)] ++ k4PlusEdges (idQ n i j 0) from funext cubicPathEdges_eq]
  refine flatMapWithInput range ?_
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range (p.1 - 1))
      (encPair encUnary encUnary) (encList encUnary) :=
    range.comp (unary_sub' (fst encUnary encUnary) (const 1))
  refine flatMapWithInput hlen ?_
  have hA1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ idA q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    simp_rw [idA_eq]; fun_prop
  have hA2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ idA q.1.1 q.1.2 (q.2 + 1))
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    simp_rw [idA_eq]; fun_prop
  have hB : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ idB q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    simp_rw [idB_eq]; fun_prop
  have hQ : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ idQ q.1.1 q.1.2 q.2 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    simp_rw [idQ_eq]; fun_prop
  exact computableInPolyTime_appendEdges
    (computableInPolyTime_consEdge hA1 hB
      (computableInPolyTime_consEdge hB hA2
        (computableInPolyTime_consEdge hB hQ (const []))))
    (computableInPolyTime_k4PlusEdges.comp hQ)

private theorem computableInPolyTime_cubicEndEdges :
    ComputableInPolyTime cubicEndEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show cubicEndEdges = fun n ↦ (List.range n).flatMap fun i ↦
      [(idA n i 0, idE0 n i 0), (idA n i (n - 1), idE1 n i 0)] ++
        k4PlusEdges (idE0 n i 0) ++ k4PlusEdges (idE1 n i 0) from funext cubicEndEdges_eq]
  refine flatMapWithInput range ?_
  have hA0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ idA p.1 p.2 0)
      (encPair encUnary encUnary) encUnary := by simp_rw [idA_eq]; fun_prop
  have hAn : ComputableInPolyTime (fun p : ℕ × ℕ ↦ idA p.1 p.2 (p.1 - 1))
      (encPair encUnary encUnary) encUnary := by simp_rw [idA_eq]; fun_prop
  have hE0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ idE0 p.1 p.2 0)
      (encPair encUnary encUnary) encUnary := by simp_rw [idE0_eq]; fun_prop
  have hE1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ idE1 p.1 p.2 0)
      (encPair encUnary encUnary) encUnary := by simp_rw [idE1_eq]; fun_prop
  exact computableInPolyTime_appendEdges
    (computableInPolyTime_appendEdges
      (computableInPolyTime_consEdge hA0 hE0
        (computableInPolyTime_consEdge hAn hE1 (const [])))
      (computableInPolyTime_k4PlusEdges.comp hE0))
    (computableInPolyTime_k4PlusEdges.comp hE1)

private theorem computableInPolyTime_cubicCrossEdges :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦
        cubicCrossEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary)
      (encList (encPair encNat encNat)) := by
  simp_rw [cubicCrossEdges_eq]
  let encCtx := encPair (encPair encGraph (encList encNat)) encUnary
  refine flatMapWithInput (range.comp (snd (encPair encGraph (encList encNat)) encUnary)) ?_
  refine flatMapWithInput
    (range.comp ((snd (encPair encGraph (encList encNat)) encUnary).comp (fst encCtx encUnary))) ?_
  let encQ := encPair (encPair encCtx encUnary) encUnary
  have hG : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      q.1.1.1.1) encQ encGraph := by fun_prop
  have hV : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      q.1.1.1.2) encQ (encList encNat) := by fun_prop
  have hi : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      q.1.2) encQ encUnary := by fun_prop
  have hj : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      q.2) encQ encUnary := by fun_prop
  have hcond : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      hasOrigEdge q.1.1.1.1 q.1.1.1.2 q.1.2 q.2) encQ encBool := by
    have hneq : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
        decide (q.1.2 ≠ q.2)) encQ encBool := by
      have heq : (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
          decide (q.1.2 ≠ q.2)) = fun q ↦ !(q.1.2 == q.2) := by
        funext q; cases h : (q.1.2 == q.2) <;> simp at h ⊢ <;> omega
      rw [heq]
      exact bool_not.comp (unary_beq hi hj)
    have hvi : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
        q.1.1.1.2.getD q.1.2 0) encQ encNat := listGetDWithInput hV hi 0
    have hvj : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
        q.1.1.1.2.getD q.2 0) encQ encNat := listGetDWithInput hV hj 0
    have hadj : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
        q.1.1.1.1.adjBool (q.1.1.1.2.getD q.1.2 0) (q.1.1.1.2.getD q.2 0)) encQ encBool :=
      Graph.computableInPolyTime_adjBool_comp hG hvi hvj
    simp_rw [hasOrigEdge_eq]
    exact bool_and.comp (hneq.prod hadj)
  have hAij : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      idA q.1.1.2 q.1.2 q.2) encQ encUnary := by simp_rw [idA_eq]; fun_prop
  have hAji : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      idA q.1.1.2 q.2 q.1.2) encQ encUnary := by simp_rw [idA_eq]; fun_prop
  have hPij : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      idP q.1.1.2 q.1.2 q.2 0) encQ encUnary := by simp_rw [idP_eq]; fun_prop
  have hPji : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦
      idP q.1.1.2 q.2 q.1.2 0) encQ encUnary := by simp_rw [idP_eq]; fun_prop
  have hthen := computableInPolyTime_consEdge hAij hAji
    (computableInPolyTime_consEdge hPij hPji (const []))
  have helse := computableInPolyTime_consEdge hAij hPij (const [])
  exact computableInPolyTime_appendEdges
    (ite hcond hthen helse)
    (computableInPolyTime_k4PlusEdges.comp hPij)

/-- Constructing the 3-regular graph `cubicGraph G` takes polynomial time. -/
theorem computableInPolyTime_cubicGraph :
    ComputableInPolyTime cubicGraph encGraph encGraph := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by
    simpa only [Function.comp_def] using (length_list encNat).comp hV
  have hN : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦
      cubicNumVerts G.distinctVertices.length) encGraph encUnary := by
    simp_rw [cubicNumVerts_eq]
    exact unary_add' (unary_mul' (unary_mul' (const 12) hn) hn) (unary_mul' (const 4) hn)
  have hverts : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦
      List.range (cubicNumVerts G.distinctVertices.length)) encGraph (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_range_nat.comp hN
  have hp : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦
      cubicPathEdges G.distinctVertices.length) encGraph (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_cubicPathEdges.comp hn
  have he : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦
      cubicEndEdges G.distinctVertices.length) encGraph (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_cubicEndEdges.comp hn
  have hc : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦
      cubicCrossEdges G G.distinctVertices G.distinctVertices.length)
      encGraph (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_cubicCrossEdges.comp ((id'.prod hV).prod hn)
  have hedges : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦
      cubicPathEdges G.distinctVertices.length ++ cubicEndEdges G.distinctVertices.length ++
        cubicCrossEdges G G.distinctVertices G.distinctVertices.length)
      encGraph (encList (encPair encNat encNat)) :=
    computableInPolyTime_appendEdges (computableInPolyTime_appendEdges hp he) hc
  rw [show cubicGraph = fun G ↦ ⟨List.range (cubicNumVerts G.distinctVertices.length),
      cubicPathEdges G.distinctVertices.length ++ cubicEndEdges G.distinctVertices.length ++
        cubicCrossEdges G G.distinctVertices G.distinctVertices.length⟩ from funext cubicGraph_eq]
  exact encGraph_mk_polyTime hverts hedges

/-- The reduction `toCubicVertexCover` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toCubicVertexCover :
    ComputableInPolyTime toCubicVertexCover encIndependentSetInstance encVertexCoverInstance := by
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := by fun_prop
  have hmin : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ Cslib.BitString.boundedBinaryValue
        x.graph.distinctVertices.length (encNat x.m).reverse)
      encIndependentSetInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hfn : toCubicVertexCover = fun x : IndependentSetInstance ↦
      let n := x.graph.distinctVertices.length
      let mCap := Cslib.BitString.boundedBinaryValue n (encNat x.m).reverse
      if decide (x.m = 0) then
        yesCubicVC
      else if !decide (mCap = x.m) then
        noCubicVC
      else if decide (n ≤ 1) then
        yesCubicVC
      else
        ⟨cubicGraph x.graph, 7 * n * n + 3 * n - mCap⟩ := by
    funext x
    simp only [toCubicVertexCover, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits, min_eq_right_iff, Bool.decide_iff]
    by_cases h0 : x.m = 0
    · simp [h0]
    · by_cases hlt : x.graph.distinctVertices.length < x.m
      · simp [h0, hlt]
      · have hle : x.m ≤ x.graph.distinctVertices.length := by omega
        have hmin_eq : min x.graph.distinctVertices.length x.m = x.m := min_eq_right hle
        by_cases h1 : x.graph.distinctVertices.length ≤ 1
        · simp [h0, hlt, h1]
        · simp [h0, hlt, h1, hmin_eq]
  rw [hfn]
  have hc0 : ComputableInPolyTime (fun x : IndependentSetInstance ↦ decide (x.m = 0))
      encIndependentSetInstance encBool :=
    (encIndependentSetInstance_m_polyTime id').decide_eq' (const 0)
  have hcgt : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      !decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
        (encNat x.m).reverse = x.m)) encIndependentSetInstance encBool :=
    bool_not.comp ((unary_to_binary.comp hmin).decide_eq' (by fun_prop))
  have hc1 : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      decide (x.graph.distinctVertices.length ≤ 1)) encIndependentSetInstance encBool :=
    unary_le' hn (const 1)
  have hK : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      7 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
        3 * x.graph.distinctVertices.length -
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.m).reverse)
      encIndependentSetInstance encNat :=
    unary_to_binary.comp (by fun_prop)
  have hmain : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      (⟨cubicGraph x.graph,
        7 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          3 * x.graph.distinctVertices.length -
          Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.m).reverse⟩ : VertexCoverInstance))
      encIndependentSetInstance encVertexCoverInstance :=
    encVertexCoverInstance_mk_polyTime
      (computableInPolyTime_cubicGraph.comp (by fun_prop)) hK
  exact ite hc0 (const yesCubicVC) (ite hcgt (const noCubicVC) (ite hc1 (const yesCubicVC) hmain))

/-- The reduction `toGroupForestCloseness` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toGroupForestCloseness :
    ComputableInPolyTime toGroupForestCloseness encIndependentSetInstance
      encGroupForestClosenessInstance := by
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := by fun_prop
  have hmin : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ Cslib.BitString.boundedBinaryValue
        x.graph.distinctVertices.length (encNat x.m).reverse)
      encIndependentSetInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hfn : toGroupForestCloseness = fun x : IndependentSetInstance ↦
      let n := x.graph.distinctVertices.length
      let mCap := Cslib.BitString.boundedBinaryValue n (encNat x.m).reverse
      if decide (x.m = 0) then
        yesGFC
      else if !decide (mCap = x.m) then
        noGFC
      else if decide (n ≤ 1) then
        yesGFC
      else
        let N := cubicNumVerts n
        let K := 7 * n * n + 3 * n - mCap
        ⟨cubicGraph x.graph, K, 4 * (3 * N + K), 16 + (3 * N + K + 1) * (N - K)⟩ := by
    funext x
    simp only [toGroupForestCloseness, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits, min_eq_right_iff, Bool.decide_iff]
    by_cases h0 : x.m = 0
    · simp [h0]
    · by_cases hlt : x.graph.distinctVertices.length < x.m
      · simp [h0, hlt]
      · have hle : x.m ≤ x.graph.distinctVertices.length := by omega
        have hmin_eq : min x.graph.distinctVertices.length x.m = x.m := min_eq_right hle
        by_cases h1 : x.graph.distinctVertices.length ≤ 1
        · simp [h0, hlt, h1]
        · simp [h0, hlt, h1, hmin_eq]
  rw [hfn]
  have hc0 : ComputableInPolyTime (fun x : IndependentSetInstance ↦ decide (x.m = 0))
      encIndependentSetInstance encBool :=
    (encIndependentSetInstance_m_polyTime id').decide_eq' (const 0)
  have hcgt : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      !decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
        (encNat x.m).reverse = x.m)) encIndependentSetInstance encBool :=
    bool_not.comp ((unary_to_binary.comp hmin).decide_eq' (by fun_prop))
  have hc1 : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      decide (x.graph.distinctVertices.length ≤ 1)) encIndependentSetInstance encBool :=
    unary_le' hn (const 1)
  have hN : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      cubicNumVerts x.graph.distinctVertices.length) encIndependentSetInstance encUnary := by
    simp_rw [cubicNumVerts_eq]; fun_prop
  have hKu : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      7 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
        3 * x.graph.distinctVertices.length -
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.m).reverse)
      encIndependentSetInstance encUnary := by fun_prop
  have hNum : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      4 * (3 * cubicNumVerts x.graph.distinctVertices.length +
        (7 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          3 * x.graph.distinctVertices.length -
          Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.m).reverse)))
      encIndependentSetInstance encNat :=
    unary_to_binary.comp (by fun_prop)
  have hDen : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      16 + (3 * cubicNumVerts x.graph.distinctVertices.length +
        (7 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          3 * x.graph.distinctVertices.length -
          Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.m).reverse) + 1) *
        (cubicNumVerts x.graph.distinctVertices.length -
          (7 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
            3 * x.graph.distinctVertices.length -
            Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
              (encNat x.m).reverse)))
      encIndependentSetInstance encNat :=
    unary_to_binary.comp (by fun_prop)
  have hmain : ComputableInPolyTime (fun x : IndependentSetInstance ↦
      let n := x.graph.distinctVertices.length
      let mCap := Cslib.BitString.boundedBinaryValue n (encNat x.m).reverse
      let N := cubicNumVerts n
      let K := 7 * n * n + 3 * n - mCap
      (⟨cubicGraph x.graph, K, 4 * (3 * N + K), 16 + (3 * N + K + 1) * (N - K)⟩ :
        GroupForestClosenessInstance))
      encIndependentSetInstance encGroupForestClosenessInstance :=
    encGroupForestClosenessInstance_mk_polyTime
      (computableInPolyTime_cubicGraph.comp (by fun_prop))
      (unary_to_binary.comp hKu) hNum hDen
  exact ite hc0 (const yesGFC) (ite hcgt (const noGFC) (ite hc1 (const yesGFC) hmain))

/-- `IndependentSet` reduces in polynomial time to `CubicVertexCover`. -/
theorem polyTimeReducible_IndependentSet_cubicVertexCover :
    PolyTimeReducible encIndependentSetInstance encVertexCoverInstance
      Cslib.Complexity.IndependentSet CubicVertexCover :=
  ⟨toCubicVertexCover, computableInPolyTime_toCubicVertexCover,
    fun x ↦ (toCubicVertexCover_mem_iff x).symm⟩

/-- Vertex Cover on 3-regular graphs is NP-hard. -/
theorem cubicVertexCover_npHard :
    NPHard encVertexCoverInstance CubicVertexCover :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_cubicVertexCover

/-- `IndependentSet` reduces in polynomial time to `GroupForestCloseness`. -/
theorem polyTimeReducible_IndependentSet_groupForestCloseness :
    PolyTimeReducible encIndependentSetInstance encGroupForestClosenessInstance
      Cslib.Complexity.IndependentSet GroupForestCloseness :=
  ⟨toGroupForestCloseness, computableInPolyTime_toGroupForestCloseness,
    fun x ↦ (toGroupForestCloseness_mem_iff x).symm⟩

/-- **Theorem 2** (`thm:GFC-NP-hard`, `main.tex:784-787`):
maximizing group forest closeness subject to a cardinality constraint (decision version
`GroupForestCloseness` with rational threshold) is NP-hard. -/
theorem groupForestCloseness_npHard :
    NPHard encGroupForestClosenessInstance GroupForestCloseness :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_groupForestCloseness

end Papers.arxiv_2101_06192
