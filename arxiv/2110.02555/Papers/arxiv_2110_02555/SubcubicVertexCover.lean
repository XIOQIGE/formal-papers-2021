module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Cubic Graph Predicate and Subcubic Expansion for Vertex Cover

Definitions of cubic graphs (`IsCubicGraph`), `CubicVertexCover`, its `NP` membership, and Step 1
of the Garey–Johnson–Stockmeyer reduction (`subcubicGraph`: path expansion to maximum degree `≤ 3`)
with its polynomial-time certificate.

## Main definitions

* `IsCubicGraph`, `CubicVertexCover`, `isCubicGraphBool`, `subcubicGraph`, `completeToCubic`,
  `toCubicVertexCover`.

## Main results

* `isCubicGraphBool_eq_true_iff`, `CubicVertexCover_mem_NP`.
* `subcubicGraph_vc_iff`, `subcubicDeg_le_three`, `computableInPolyTime_subcubicGraph`.
-/

public section

namespace Papers.arxiv_2110_02555

open Cslib.Complexity Turing.MultiTapeTM

theorem poly_congr_cvc {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Cubic graphs and the `CubicVertexCover` decision problem -/

/-- A graph `G` is **cubic** (3-regular) if every declared vertex has degree `3` in `G.induced`. -/
@[expose] def IsCubicGraph (G : Cslib.Complexity.Graph) : Prop :=
  G.induced.IsRegularOfDegree 3

/-- **Cubic Vertex Cover**: `VertexCover` restricted to 3-regular simple graphs. -/
@[expose] def CubicVertexCover : Set VertexCoverInstance :=
  { x | IsCubicGraph x.graph ∧ x ∈ VertexCover }

theorem mem_CubicVertexCover_iff {x : VertexCoverInstance} :
    x ∈ CubicVertexCover ↔ IsCubicGraph x.graph ∧ x ∈ VertexCover := Iff.rfl

/-- Executable list of declared neighbors of `v` in `G` (without duplicates). -/
@[expose] def graphNeighbors (G : Cslib.Complexity.Graph) (v : ℕ) : List ℕ :=
  G.distinctVertices.filter fun w => G.adjBool v w

theorem mem_graphNeighbors_iff {G : Cslib.Complexity.Graph} {v w : ℕ} :
    w ∈ graphNeighbors G v ↔ w ∈ G.distinctVertices ∧ G.toSimpleGraph.Adj v w := by
  unfold graphNeighbors
  rw [List.mem_filter, Graph.adjBool_eq_true_iff]

/-- Executable test for whether `G` is a cubic (3-regular) graph. -/
@[expose] def isCubicGraphBool (G : Cslib.Complexity.Graph) : Bool :=
  G.distinctVertices.all fun v => decide ((graphNeighbors G v).length = 3)

/-- The length of `graphNeighbors G v` equals the degree of `v` in `G.induced`. -/
theorem length_graphNeighbors_eq_degree (G : Cslib.Complexity.Graph)
    (v : { u // u ∈ G.vertices }) :
    (graphNeighbors G v.1).length = G.induced.degree v := by
  have hnodup : (graphNeighbors G v.1).Nodup := G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  unfold SimpleGraph.degree
  symm
  refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun w₁ _ w₂ _ hEq => Subtype.ext hEq)
    (fun w hw => ?_)
  · rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hw
    rw [List.mem_toFinset, graphNeighbors, List.mem_filter]
    exact ⟨Graph.mem_distinctVertices.mpr w.2, (G.adjBool_eq_true_iff v.1 w.1).mpr hw⟩
  · rw [List.mem_toFinset, graphNeighbors, List.mem_filter] at hw
    refine ⟨⟨w, Graph.mem_distinctVertices.mp hw.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    exact (G.adjBool_eq_true_iff v.1 w).mp hw.2

/-- `isCubicGraphBool G = true` iff `G` is cubic. -/
theorem isCubicGraphBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isCubicGraphBool G = true ↔ IsCubicGraph G := by
  unfold isCubicGraphBool IsCubicGraph SimpleGraph.IsRegularOfDegree
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall v
    rw [← length_graphNeighbors_eq_degree G v]
    exact hall v.1 (Graph.mem_distinctVertices.mpr v.2)
  · intro hreg v hv
    have hv' : v ∈ G.vertices := Graph.mem_distinctVertices.mp hv
    rw [length_graphNeighbors_eq_degree G ⟨v, hv'⟩]
    exact hreg ⟨v, hv'⟩

/-- Testing whether a graph is cubic runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isCubicGraphBool :
    ComputableInPolyTime isCubicGraphBool encGraph encBool := by
  unfold isCubicGraphBool graphNeighbors
  have hdv := Graph.computableInPolyTime_distinctVertices
  have hpred : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ =>
        decide ((q.1.distinctVertices.filter fun w => q.1.adjBool q.2 w).length = 3))
      (encPair encGraph encNat) encBool := by
    let E := encPair encGraph encNat
    have hG : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × ℕ => q.1) E encGraph :=
      ComputableInPolyTime.fst _ _
    have hv : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × ℕ => q.2) E encNat :=
      ComputableInPolyTime.snd _ _
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (q : Cslib.Complexity.Graph × ℕ) (w : ℕ) => q.1.adjBool q.2 w)
      (hdv.comp hG)
      (Graph.computableInPolyTime_adjBool_comp
        (hG.comp (ComputableInPolyTime.fst E encNat))
        (hv.comp (ComputableInPolyTime.fst E encNat))
        (ComputableInPolyTime.snd E encNat))
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hfilt))
      (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.allWithInput hdv hpred

/-- `CubicVertexCover` lies in `NP`. -/
theorem CubicVertexCover_mem_NP : CubicVertexCover ∈ NP encVertexCoverInstance := by
  obtain ⟨m, V, hV_poly, hV_ver⟩ := VertexCover.mem_NP
  refine ⟨m, fun p => isCubicGraphBool p.1.graph && V p, ?_, fun x => ?_⟩
  · exact ComputableInPolyTime.bool_and'
      (computableInPolyTime_isCubicGraphBool.comp
        ((encVertexCoverInstance_graph_polyTime .id').comp
          (ComputableInPolyTime.fst encVertexCoverInstance encBits)))
      hV_poly
  · constructor
    · rintro ⟨hcub, hvc⟩
      obtain ⟨c, hclen, hcV⟩ := (hV_ver x).mp hvc
      exact ⟨c, hclen, by simp [(isCubicGraphBool_eq_true_iff x.graph).mpr hcub, hcV]⟩
    · rintro ⟨c, hclen, hboth⟩
      simp only [Bool.and_eq_true] at hboth
      exact ⟨(isCubicGraphBool_eq_true_iff x.graph).mp hboth.1,
        (hV_ver x).mpr ⟨c, hclen, hboth.2⟩⟩

/-! ### Step 1 & Step 2: Reduction from `VertexCover` to `CubicVertexCover` -/

/-- Constant `K₄` cubic graph on `{0, 1, 2, 3}` (vertex cover number `3`). -/
@[expose] def k4Graph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩

/-- Constant YES-instance `(K₄, 3)` of `CubicVertexCover`. -/
@[expose] def k4Yes : VertexCoverInstance := ⟨k4Graph, 3⟩

/-- Constant NO-instance `(K₄, 2)` of `CubicVertexCover`. -/
@[expose] def k4No : VertexCoverInstance := ⟨k4Graph, 2⟩

/-- Neighbor indices of vertex index `i` in `G.distinctVertices`. -/
@[expose] def nbrsIdx (G : Cslib.Complexity.Graph) (i : ℕ) : List ℕ :=
  let V := G.distinctVertices
  (List.range V.length).filter fun j => G.adjBool (V.getD i 0) (V.getD j 0)

/-- Number of even vertices `m(i) = max 1 (deg i)` in the path gadget for vertex index `i`. -/
@[expose] def blockLen (G : Cslib.Complexity.Graph) (i : ℕ) : ℕ :=
  max 1 (nbrsIdx G i).length

/-- Subcubic graph `G₁` obtained by expanding each vertex `i < n` into an odd path `P_{2 m(i) - 1}`
placed in block `[i * (2*n), i * (2*n) + 2*m(i) - 1)`. -/
@[expose] def subcubicGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let n := G.distinctVertices.length
  let S := 2 * n
  let verts := (List.range n).flatMap fun i =>
    (List.range (2 * blockLen G i - 1)).map fun r => i * S + r
  let intEdges := (List.range n).flatMap fun i =>
    (List.range (blockLen G i - 1)).flatMap fun t =>
      [(i * S + 2 * t, i * S + 2 * t + 1), (i * S + 2 * t + 1, i * S + 2 * t + 2)]
  let extEdges := (List.range n).flatMap fun i =>
    (nbrsIdx G i).flatMap fun j =>
      if i < j then
        [(i * S + 2 * (nbrsIdx G i).idxOf j, j * S + 2 * (nbrsIdx G j).idxOf i)]
      else []
  ⟨verts, intEdges ++ extEdges⟩

/-- Budget increase `∑_{i < n} (m(i) - 1)` from `G` to `subcubicGraph G`. -/
@[expose] def subcubicDelta (G : Cslib.Complexity.Graph) : ℕ :=
  ((List.range G.distinctVertices.length).map fun i => blockLen G i - 1).sum

/-- Degree of vertex `w` inside `G₁` (computed over `G₁.vertices`). -/
@[expose] def subcubicDeg (G₁ : Cslib.Complexity.Graph) (w : ℕ) : ℕ :=
  (G₁.vertices.filter fun z => G₁.adjBool w z).length

/-- Cubic completion `G₂` obtained by attaching `3 - deg(w)` disjoint copies of the 5-vertex
3-regular gadget `H⁺` at base addresses `B + 5 * (3 * w + c)` for each `w ∈ G₁.vertices`. -/
@[expose] def completeToCubic (G₁ : Cslib.Complexity.Graph) (B : ℕ) : Cslib.Complexity.Graph :=
  let newVerts := G₁.vertices.flatMap fun w =>
    (List.range (3 - subcubicDeg G₁ w)).flatMap fun c =>
      (List.range 5).map fun q => B + 5 * (3 * w + c) + q
  let newEdges := G₁.vertices.flatMap fun w =>
    (List.range (3 - subcubicDeg G₁ w)).flatMap fun c =>
      let p := B + 5 * (3 * w + c)
      [(w, p), (p, p + 1), (p, p + 2), (p + 1, p + 3), (p + 1, p + 4),
       (p + 2, p + 3), (p + 2, p + 4), (p + 3, p + 4)]
  ⟨G₁.vertices ++ newVerts, G₁.edges ++ newEdges⟩

/-- Number of attached `H⁺` gadgets `∑_{w ∈ G₁.vertices} (3 - deg(w))`. -/
@[expose] def cubicGadgetCount (G₁ : Cslib.Complexity.Graph) : ℕ :=
  (G₁.vertices.map fun w => 3 - subcubicDeg G₁ w).sum

/-- **Polynomial-time reduction from `VertexCover` to `CubicVertexCover`**. -/
@[expose] def toCubicVertexCover (x : VertexCoverInstance) : VertexCoverInstance :=
  let n := x.graph.distinctVertices.length
  if n = 0 then
    if x.k = 0 then k4Yes else k4No
  else if n < x.k then
    k4No
  else
    let G₁ := subcubicGraph x.graph
    let B := 2 * n * n
    let G₂ := completeToCubic G₁ B
    ⟨G₂, x.k + subcubicDelta x.graph + 3 * cubicGadgetCount G₁⟩

theorem subcubicGraph_vertices_eq (G : Cslib.Complexity.Graph) :
    (subcubicGraph G).vertices =
      (List.range G.distinctVertices.length).flatMap fun i =>
        (List.range (2 * blockLen G i - 1)).map fun r =>
          i * (2 * G.distinctVertices.length) + r := rfl

theorem subcubicGraph_edges_eq (G : Cslib.Complexity.Graph) :
    (subcubicGraph G).edges =
      ((List.range G.distinctVertices.length).flatMap fun i =>
        (List.range (blockLen G i - 1)).flatMap fun t =>
          [(i * (2 * G.distinctVertices.length) + 2 * t,
            i * (2 * G.distinctVertices.length) + 2 * t + 1),
           (i * (2 * G.distinctVertices.length) + 2 * t + 1,
            i * (2 * G.distinctVertices.length) + 2 * t + 2)]) ++
      ((List.range G.distinctVertices.length).flatMap fun i =>
        (nbrsIdx G i).flatMap fun j =>
          if i < j then
            [(i * (2 * G.distinctVertices.length) + 2 * (nbrsIdx G i).idxOf j,
              j * (2 * G.distinctVertices.length) + 2 * (nbrsIdx G j).idxOf i)]
          else []) := rfl

theorem subcubicDelta_eq_sum (G : Cslib.Complexity.Graph) :
    subcubicDelta G = ((List.range G.distinctVertices.length).map fun i => blockLen G i - 1).sum :=
  rfl

theorem completeToCubic_vertices_eq (G₁ : Cslib.Complexity.Graph) (B : ℕ) :
    (completeToCubic G₁ B).vertices =
      G₁.vertices ++ (G₁.vertices.flatMap fun w =>
        (List.range (3 - subcubicDeg G₁ w)).flatMap fun c =>
          (List.range 5).map fun q => B + 5 * (3 * w + c) + q) := rfl

theorem completeToCubic_edges_eq (G₁ : Cslib.Complexity.Graph) (B : ℕ) :
    (completeToCubic G₁ B).edges =
      G₁.edges ++ (G₁.vertices.flatMap fun w =>
        (List.range (3 - subcubicDeg G₁ w)).flatMap fun c =>
          let p := B + 5 * (3 * w + c)
          [(w, p), (p, p + 1), (p, p + 2), (p + 1, p + 3), (p + 1, p + 4),
           (p + 2, p + 3), (p + 2, p + 4), (p + 3, p + 4)]) := rfl

theorem cubicGadgetCount_eq_sum (G₁ : Cslib.Complexity.Graph) :
    cubicGadgetCount G₁ = (G₁.vertices.map fun w => 3 - subcubicDeg G₁ w).sum := rfl

theorem toCubicVertexCover_of_empty {x : VertexCoverInstance}
    (h0 : x.graph.distinctVertices.length = 0) :
    toCubicVertexCover x = if x.k = 0 then k4Yes else k4No := by
  unfold toCubicVertexCover; simp [h0]

theorem toCubicVertexCover_of_gt {x : VertexCoverInstance}
    (h0 : x.graph.distinctVertices.length ≠ 0) (hlt : x.graph.distinctVertices.length < x.k) :
    toCubicVertexCover x = k4No := by
  unfold toCubicVertexCover; simp [h0, hlt]

theorem toCubicVertexCover_of_le {x : VertexCoverInstance}
    (h0 : x.graph.distinctVertices.length ≠ 0) (hle : x.k ≤ x.graph.distinctVertices.length) :
    toCubicVertexCover x =
      ⟨completeToCubic (subcubicGraph x.graph)
        (2 * x.graph.distinctVertices.length * x.graph.distinctVertices.length),
       x.k + subcubicDelta x.graph + 3 * cubicGadgetCount (subcubicGraph x.graph)⟩ := by
  unfold toCubicVertexCover; simp [h0, show ¬ x.graph.distinctVertices.length < x.k by omega]

/-! ### Correctness of `k4Yes`, `k4No`, `subcubicGraph`, and `completeToCubic` -/

theorem k4Graph_isCubic : IsCubicGraph k4Graph :=
  (isCubicGraphBool_eq_true_iff k4Graph).mp (by decide)

theorem k4Yes_mem : k4Yes ∈ CubicVertexCover := by
  unfold k4Yes
  refine ⟨k4Graph_isCubic, mem_VertexCover_iff.mpr ?_⟩
  refine ⟨{0, 1, 2}, fun v hv => by simp [k4Graph] at hv ⊢; omega, ?_, by decide⟩
  intro u hu v hv huv
  rw [Graph.toSimpleGraph_adj] at huv
  simp only [k4Graph, List.mem_cons, List.not_mem_nil, or_false] at hu hv huv
  rcases huv with ⟨hne, hmem | hmem⟩ <;>
    simp only [Prod.mk.injEq] at hmem <;>
    rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem k4No_not_mem : k4No ∉ VertexCover := by
  unfold k4No
  intro h
  obtain ⟨S, hSV, hcov, hcard⟩ := mem_VertexCover_iff.mp h
  dsimp only at hSV hcov hcard
  have hsub : S ⊆ {0, 1, 2, 3} := fun v hv => by
    have := hSV v hv; simp [k4Graph] at this; simp [this]
  have hcard4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
  have hmiss : 2 ≤ (({0, 1, 2, 3} : Finset ℕ) \ S).card := by
    have := Finset.card_sdiff_add_card_inter ({0, 1, 2, 3} : Finset ℕ) S
    have hinter : ({0, 1, 2, 3} : Finset ℕ) ∩ S = S := Finset.inter_eq_right.mpr hsub
    rw [hinter, hcard4, hcard] at this
    omega
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (({0, 1, 2, 3} : Finset ℕ) \ S).card)
  rw [Finset.mem_sdiff] at ha hb
  have hadj : k4Graph.toSimpleGraph.Adj a b := by
    rw [Graph.toSimpleGraph_adj]
    refine ⟨hab, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.1 with rfl | rfl | rfl | rfl <;> rcases hb.1 with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | decide
  have haV : a ∈ k4Graph.vertices := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha.1 with rfl | rfl | rfl | rfl <;> simp [k4Graph]
  have hbV : b ∈ k4Graph.vertices := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb.1 with rfl | rfl | rfl | rfl <;> simp [k4Graph]
  rcases hcov a haV b hbV hadj with h1 | h2
  · exact ha.2 h1
  · exact hb.2 h2

theorem mem_nbrsIdx_iff {G : Cslib.Complexity.Graph} {i j : ℕ} :
    j ∈ nbrsIdx G i ↔
      j < G.distinctVertices.length ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp [nbrsIdx, List.mem_filter, List.mem_range, Graph.adjBool_eq_true_iff]

private theorem nbrsIdx_nodup (G : Cslib.Complexity.Graph) (i : ℕ) :
    (nbrsIdx G i).Nodup :=
  List.nodup_range.filter _

private theorem nbrsIdx_length_lt {G : Cslib.Complexity.Graph} {i : ℕ}
    (hi : i < G.distinctVertices.length) :
    (nbrsIdx G i).length < G.distinctVertices.length := by
  have hsub : (nbrsIdx G i).toFinset ⊆ (Finset.range G.distinctVertices.length).erase i := by
    intro j hj
    rw [List.mem_toFinset, mem_nbrsIdx_iff] at hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr hj.1⟩
    intro hEq; subst hEq
    exact G.toSimpleGraph.loopless.irrefl _ hj.2
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (nbrsIdx_nodup G i),
    Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range] at hcard
  omega

private theorem blockLen_le {G : Cslib.Complexity.Graph} {i : ℕ}
    (hi : i < G.distinctVertices.length) :
    blockLen G i ≤ G.distinctVertices.length := by
  unfold blockLen
  have := nbrsIdx_length_lt hi
  omega

theorem mem_subcubicGraph_vertices_iff {G : Cslib.Complexity.Graph} {v : ℕ} :
    v ∈ (subcubicGraph G).vertices ↔
      ∃ i < G.distinctVertices.length, ∃ r < 2 * blockLen G i - 1,
        v = i * (2 * G.distinctVertices.length) + r := by
  simp only [subcubicGraph, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, r, hr, rfl⟩; exact ⟨i, hi, r, hr, rfl⟩
  · rintro ⟨i, hi, r, hr, rfl⟩; exact ⟨i, hi, r, hr, rfl⟩

theorem subcubicGraph_vertices_lt {G : Cslib.Complexity.Graph} {v : ℕ}
    (hv : v ∈ (subcubicGraph G).vertices) :
    v < 2 * G.distinctVertices.length * G.distinctVertices.length := by
  obtain ⟨i, hi, r, hr, rfl⟩ := mem_subcubicGraph_vertices_iff.mp hv
  have hbl := blockLen_le hi
  have h1 : r < 2 * G.distinctVertices.length := by omega
  have h2 : i * (2 * G.distinctVertices.length) + (2 * G.distinctVertices.length) ≤
      G.distinctVertices.length * (2 * G.distinctVertices.length) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  have h3 : G.distinctVertices.length * (2 * G.distinctVertices.length) =
      2 * G.distinctVertices.length * G.distinctVertices.length := by ring
  omega

private theorem stride_inj {S i₁ r₁ i₂ r₂ : ℕ} (hr₁ : r₁ < S) (hr₂ : r₂ < S)
    (h : i₁ * S + r₁ = i₂ * S + r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hS : 0 < S := by omega
  have h1 : (i₁ * S + r₁) / S = i₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hr₁, Nat.zero_add]
  have h2 : (i₂ * S + r₂) / S = i₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hr₂, Nat.zero_add]
  have hi : i₁ = i₂ := by rw [← h1, h, h2]
  exact ⟨hi, by subst hi; omega⟩

theorem subcubicGraph_vertices_nodup (G : Cslib.Complexity.Graph) :
    (subcubicGraph G).vertices.Nodup := by
  unfold subcubicGraph
  dsimp only
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · exact List.nodup_range.map fun a b hEq => by omega
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_range] at ha hb
    simp only [List.getElem_range]
    intro v hv1 hv2
    simp only [List.mem_map, List.mem_range] at hv1 hv2
    obtain ⟨r₁, hr₁, rfl⟩ := hv1
    obtain ⟨r₂, hr₂, hEq⟩ := hv2
    have hbl₁ := blockLen_le ha
    have hbl₂ := blockLen_le hb
    have ⟨hi, _⟩ := stride_inj (by omega : r₁ < 2 * G.distinctVertices.length)
      (by omega : r₂ < 2 * G.distinctVertices.length) hEq.symm
    omega

private theorem subcubicGraph_adj_iff {G : Cslib.Complexity.Graph}
    {i₁ r₁ i₂ r₂ : ℕ} (hi₁ : i₁ < G.distinctVertices.length) (hr₁ : r₁ < 2 * blockLen G i₁ - 1)
    (hi₂ : i₂ < G.distinctVertices.length) (hr₂ : r₂ < 2 * blockLen G i₂ - 1) :
    (subcubicGraph G).toSimpleGraph.Adj
        (i₁ * (2 * G.distinctVertices.length) + r₁)
        (i₂ * (2 * G.distinctVertices.length) + r₂) ↔
      (i₁ = i₂ ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁)) ∨
      (i₂ ∈ nbrsIdx G i₁ ∧ r₁ = 2 * (nbrsIdx G i₁).idxOf i₂ ∧
        r₂ = 2 * (nbrsIdx G i₂).idxOf i₁) := by
  set n := G.distinctVertices.length
  set S := 2 * n
  have hbl₁ := blockLen_le hi₁
  have hbl₂ := blockLen_le hi₂
  have hr₁S : r₁ < S := by omega
  have hr₂S : r₂ < S := by omega
  have hsym_nbr : i₂ ∈ nbrsIdx G i₁ ↔ i₁ ∈ nbrsIdx G i₂ := by
    rw [mem_nbrsIdx_iff, mem_nbrsIdx_iff]
    exact ⟨fun h => ⟨hi₁, h.2.symm⟩, fun h => ⟨hi₂, h.2.symm⟩⟩
  have hne_of_nbr : i₂ ∈ nbrsIdx G i₁ → i₁ ≠ i₂ := by
    intro hm hEq; subst hEq
    exact G.toSimpleGraph.loopless.irrefl _ (mem_nbrsIdx_iff.mp hm).2
  have hmem_edge : ∀ a b, (a, b) ∈ (subcubicGraph G).edges ↔
      (∃ i < n, ∃ t < blockLen G i - 1,
        (a = i * S + 2 * t ∧ b = i * S + 2 * t + 1) ∨
        (a = i * S + 2 * t + 1 ∧ b = i * S + 2 * t + 2)) ∨
      (∃ i < n, ∃ j ∈ nbrsIdx G i, i < j ∧
        a = i * S + 2 * (nbrsIdx G i).idxOf j ∧ b = j * S + 2 * (nbrsIdx G j).idxOf i) := by
    intro a b
    simp only [subcubicGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨i, hi, t, ht, h⟩ | ⟨i, hi, j, hj, h⟩)
      · exact Or.inl ⟨i, hi, t, ht, h⟩
      · split_ifs at h with hij
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          exact Or.inr ⟨i, hi, j, hj, hij, h.1, h.2⟩
        · simp at h
    · rintro (⟨i, hi, t, ht, h⟩ | ⟨i, hi, j, hj, hij, ha, hb⟩)
      · exact Or.inl ⟨i, hi, t, ht, h⟩
      · refine Or.inr ⟨i, hi, j, hj, ?_⟩
        simp only [hij, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
        exact ⟨ha, hb⟩
  rw [Graph.toSimpleGraph_adj, hmem_edge, hmem_edge]
  constructor
  · rintro ⟨hne, (⟨i, hi, t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, hi, j, hj, hij, h1, h2⟩) |
        (⟨i, hi, t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, hi, j, hj, hij, h1, h2⟩)⟩
    · have hbl := blockLen_le hi
      obtain ⟨rfl, rfl⟩ := stride_inj hr₁S (by omega) h1
      obtain ⟨rfl, rfl⟩ :=
        stride_inj hr₂S (by omega) (by omega : i₂ * S + r₂ = i₁ * S + (2 * t + 1))
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · have hbl := blockLen_le hi
      obtain ⟨rfl, rfl⟩ :=
        stride_inj hr₁S (by omega) (by omega : i₁ * S + r₁ = i * S + (2 * t + 1))
      obtain ⟨rfl, rfl⟩ :=
        stride_inj hr₂S (by omega) (by omega : i₂ * S + r₂ = i₁ * S + (2 * t + 2))
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · have hj_lt : j < n := (mem_nbrsIdx_iff.mp hj).1
      have hidx1 : (nbrsIdx G i).idxOf j < (nbrsIdx G i).length := List.idxOf_lt_length_of_mem hj
      have hi_in_j : i ∈ nbrsIdx G j :=
        mem_nbrsIdx_iff.mpr ⟨hi, (mem_nbrsIdx_iff.mp hj).2.symm⟩
      have hidx2 : (nbrsIdx G j).idxOf i < (nbrsIdx G j).length :=
        List.idxOf_lt_length_of_mem hi_in_j
      have hli := nbrsIdx_length_lt hi
      have hlj := nbrsIdx_length_lt hj_lt
      obtain ⟨rfl, rfl⟩ := stride_inj hr₁S (by omega) h1
      obtain ⟨rfl, rfl⟩ := stride_inj hr₂S (by omega) h2
      exact Or.inr ⟨hj, rfl, rfl⟩
    · have hbl := blockLen_le hi
      obtain ⟨rfl, rfl⟩ := stride_inj hr₂S (by omega) h1
      obtain ⟨rfl, rfl⟩ :=
        stride_inj hr₁S (by omega) (by omega : i₁ * S + r₁ = i₂ * S + (2 * t + 1))
      exact Or.inl ⟨rfl, Or.inr rfl⟩
    · have hbl := blockLen_le hi
      obtain ⟨rfl, rfl⟩ :=
        stride_inj hr₂S (by omega) (by omega : i₂ * S + r₂ = i * S + (2 * t + 1))
      obtain ⟨rfl, rfl⟩ :=
        stride_inj hr₁S (by omega) (by omega : i₁ * S + r₁ = i₂ * S + (2 * t + 2))
      exact Or.inl ⟨rfl, Or.inr rfl⟩
    · have hj_lt : j < n := (mem_nbrsIdx_iff.mp hj).1
      have hidx1 : (nbrsIdx G i).idxOf j < (nbrsIdx G i).length := List.idxOf_lt_length_of_mem hj
      have hi_in_j : i ∈ nbrsIdx G j :=
        mem_nbrsIdx_iff.mpr ⟨hi, (mem_nbrsIdx_iff.mp hj).2.symm⟩
      have hidx2 : (nbrsIdx G j).idxOf i < (nbrsIdx G j).length :=
        List.idxOf_lt_length_of_mem hi_in_j
      have hli := nbrsIdx_length_lt hi
      have hlj := nbrsIdx_length_lt hj_lt
      obtain ⟨rfl, rfl⟩ := stride_inj hr₂S (by omega) h1
      obtain ⟨rfl, rfl⟩ := stride_inj hr₁S (by omega) h2
      exact Or.inr ⟨hi_in_j, rfl, rfl⟩
  · rintro (⟨rfl, h1 | h2⟩ | ⟨hj, rfl, rfl⟩)
    · refine ⟨by omega, Or.inl (Or.inl ?_)⟩
      refine ⟨i₁, hi₁, r₁ / 2, by omega, ?_⟩
      rcases Nat.even_or_odd r₁ with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; omega
      · right; omega
    · refine ⟨by omega, Or.inr (Or.inl ?_)⟩
      refine ⟨i₁, hi₁, r₂ / 2, by omega, ?_⟩
      rcases Nat.even_or_odd r₂ with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; omega
      · right; omega
    · have hne_i := hne_of_nbr hj
      have hne_v :
          i₁ * S + 2 * (nbrsIdx G i₁).idxOf i₂ ≠ i₂ * S + 2 * (nbrsIdx G i₂).idxOf i₁ := by
        intro hEq
        exact hne_i (stride_inj hr₁S hr₂S hEq).1
      refine ⟨hne_v, ?_⟩
      rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
      · exact Or.inl (Or.inr ⟨i₁, hi₁, i₂, hj, hlt, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨i₂, hi₂, i₁, hsym_nbr.mp hj, hgt, rfl, rfl⟩)

theorem subcubicDeg_le_three {G : Cslib.Complexity.Graph} {w : ℕ}
    (hw : w ∈ (subcubicGraph G).vertices) :
    subcubicDeg (subcubicGraph G) w ≤ 3 := by
  set n := G.distinctVertices.length
  set S := 2 * n
  obtain ⟨i, hi, r, hr, rfl⟩ := mem_subcubicGraph_vertices_iff.mp hw
  have hnodup : ((subcubicGraph G).vertices.filter
      fun z => (subcubicGraph G).adjBool (i * S + r) z).Nodup :=
    (subcubicGraph_vertices_nodup G).filter _
  unfold subcubicDeg
  rw [← List.toFinset_card_of_nodup hnodup]
  -- Every neighbor lies in `{i*S + (r-1), i*S + (r+1), extPartner}` (at most 3 elements!).
  let extVal : ℕ :=
    if h : r % 2 = 0 ∧ r / 2 < (nbrsIdx G i).length then
      let j := (nbrsIdx G i)[r / 2]'h.2
      j * S + 2 * (nbrsIdx G j).idxOf i
    else i * S + r
  have hsub : ((subcubicGraph G).vertices.filter
      fun z => (subcubicGraph G).adjBool (i * S + r) z).toFinset ⊆
      ({i * S + (r - 1), i * S + (r + 1), extVal} : Finset ℕ) := by
    intro z hz
    rw [List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff] at hz
    obtain ⟨i₂, hi₂, r₂, hr₂, rfl⟩ := mem_subcubicGraph_vertices_iff.mp hz.1
    rcases (subcubicGraph_adj_iff hi hr hi₂ hr₂).mp hz.2 with ⟨rfl, h1 | h2⟩ | ⟨hj, hr1, hr2⟩
    · simp [h1.symm, S, n]
    · have : r₂ = r - 1 := by omega
      simp [this, S, n]
    · have hidx_lt : (nbrsIdx G i).idxOf i₂ < (nbrsIdx G i).length :=
        List.idxOf_lt_length_of_mem hj
      have hcond : r % 2 = 0 ∧ r / 2 < (nbrsIdx G i).length := by omega
      have hdiv : r / 2 = (nbrsIdx G i).idxOf i₂ := by omega
      have hget : (nbrsIdx G i)[r / 2]'hcond.2 = i₂ := by
        convert List.getElem_idxOf hidx_lt
      have hext : extVal = i₂ * S + r₂ := by
        dsimp only [extVal]
        split_ifs
        rw [hget, hr2]
      simp [hext, S, n]
  calc ((subcubicGraph G).vertices.filter
          fun z => (subcubicGraph G).adjBool (i * S + r) z).toFinset.card
      ≤ ({i * S + (r - 1), i * S + (r + 1), extVal} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 3 := by
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))

/-- Path cover lower bound on `P_{2 m - 1}`: every cover has size `≥ m - 1`, and if it contains
any even vertex `2 * t`, it has size `≥ m`. -/
private theorem path_cover_card_bound {m : ℕ} (hm : 1 ≤ m) {C : Finset ℕ}
    (hcov : ∀ r < 2 * m - 2, r ∈ C ∨ r + 1 ∈ C) :
    (m - 1 ≤ (C.filter (· < 2 * m - 1)).card) ∧
    ((∃ t < m, 2 * t ∈ C) → m ≤ (C.filter (· < 2 * m - 1)).card) := by
  let Cf := C.filter (· < 2 * m - 1)
  have hdisj_pairs : ∀ (A : Finset ℕ) (f : ℕ → ℕ),
      (∀ t ∈ A, 2 * f t + 1 < 2 * m - 1) →
      (∀ t ∈ A, f t ∈ Cf ∨ f t + 1 ∈ Cf) →
      (∀ t₁ ∈ A, ∀ t₂ ∈ A, t₁ ≠ t₂ → f t₁ + 1 < f t₂ ∨ f t₂ + 1 < f t₁) →
      A.card ≤ Cf.card := by
    intro A f _ hpair hsep
    let g : ℕ → ℕ := fun t => if f t ∈ Cf then f t else f t + 1
    have hg_mem : ∀ t ∈ A, g t ∈ Cf := by
      intro t ht; dsimp only [g]; split_ifs with h
      · exact h
      · exact (hpair t ht).resolve_left h
    have hg_inj : Set.InjOn g A := by
      intro t₁ ht₁ t₂ ht₂ hEq
      by_contra hne
      have := hsep t₁ ht₁ t₂ ht₂ hne
      dsimp only [g] at hEq
      split_ifs at hEq <;> omega
    calc A.card = (A.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ Cf.card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
  constructor
  · -- Pick the `m - 1` disjoint pairs `(2*t + 1, 2*t + 2)` for `t < m - 1`.
    let g : ℕ → ℕ := fun t => if 2 * t + 1 ∈ Cf then 2 * t + 1 else 2 * t + 2
    have hg_mem : ∀ t ∈ Finset.range (m - 1), g t ∈ Cf := by
      intro t ht
      have ht_lt : t < m - 1 := Finset.mem_range.mp ht
      dsimp only [g]
      split_ifs with h
      · exact h
      · refine Finset.mem_filter.mpr ⟨?_, by omega⟩
        rcases hcov (2 * t + 1) (by omega) with h1 | h2
        · exact absurd (Finset.mem_filter.mpr ⟨h1, by omega⟩) h
        · exact h2
    have hg_inj : Set.InjOn g (Finset.range (m - 1)) := by
      intro t₁ _ t₂ _ hEq
      dsimp only [g] at hEq
      split_ifs at hEq <;> omega
    calc m - 1 = (Finset.range (m - 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (m - 1)).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ Cf.card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
  · rintro ⟨t₀, ht₀, ht₀_mem⟩
    -- Partition into `{2*t₀}`, left pairs `(2*t, 2*t+1)` for `t < t₀`, and right pairs
    -- `(2*t+1, 2*t+2)` for `t₀ ≤ t < m - 1`: `m` disjoint witnesses inside `Cf`!
    let g : ℕ → ℕ := fun t =>
      if t < t₀ then (if 2 * t ∈ Cf then 2 * t else 2 * t + 1)
      else if t = t₀ then 2 * t₀
      else (if 2 * t - 1 ∈ Cf then 2 * t - 1 else 2 * t)
    have hg_mem : ∀ t ∈ Finset.range m, g t ∈ Cf := by
      intro t ht
      have ht_lt : t < m := Finset.mem_range.mp ht
      dsimp only [g]
      split_ifs with h1 h2 h3 h4
      · exact h2
      · refine Finset.mem_filter.mpr ⟨?_, by omega⟩
        rcases hcov (2 * t) (by omega) with ha | hb
        · exact absurd (Finset.mem_filter.mpr ⟨ha, by omega⟩) h2
        · exact hb
      · subst h3; exact Finset.mem_filter.mpr ⟨ht₀_mem, by omega⟩
      · exact h4
      · refine Finset.mem_filter.mpr ⟨?_, by omega⟩
        rcases hcov (2 * t - 1) (by omega) with ha | hb
        · exact absurd (Finset.mem_filter.mpr ⟨ha, by omega⟩) h4
        · simpa [show 2 * t - 1 + 1 = 2 * t by omega] using hb
    have hg_inj : Set.InjOn g (Finset.range m) := by
      intro t₁ _ t₂ _ hEq
      dsimp only [g] at hEq
      split_ifs at hEq <;> omega
    calc m = (Finset.range m).card := (Finset.card_range _).symm
      _ = ((Finset.range m).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ Cf.card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)

private theorem finset_sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

theorem subcubicGraph_vc_iff {G : Cslib.Complexity.Graph} {k : ℕ}
    (hk : k ≤ G.distinctVertices.length) :
    (⟨G, k⟩ : VertexCoverInstance) ∈ VertexCover ↔
      ⟨subcubicGraph G, k + subcubicDelta G⟩ ∈ VertexCover := by
  set n := G.distinctVertices.length
  set S := 2 * n
  have hcard_G : G.vertices.toFinset.card = n := (Graph.length_distinctVertices G).symm
  have hcard_G1 : (subcubicGraph G).vertices.toFinset.card =
      ((List.range n).map fun i => 2 * blockLen G i - 1).sum := by
    rw [List.toFinset_card_of_nodup (subcubicGraph_vertices_nodup G)]
    simp [subcubicGraph, List.length_flatMap, n]
  have hk1_le : k + subcubicDelta G ≤ (subcubicGraph G).vertices.toFinset.card := by
    rw [hcard_G1]
    have hsd_def : subcubicDelta G = ((List.range n).map fun i => blockLen G i - 1).sum := rfl
    rw [hsd_def]
    have hsum_le : n + ((List.range n).map fun i => blockLen G i - 1).sum ≤
        ((List.range n).map fun i => 2 * blockLen G i - 1).sum := by
      have h1 : ∀ m, m + ((List.range m).map fun i => blockLen G i - 1).sum ≤
          ((List.range m).map fun i => 2 * blockLen G i - 1).sum := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
          simp only [List.map_singleton, List.sum_singleton]
          have hbl1 : 1 ≤ blockLen G m := le_max_left 1 _
          omega
      exact h1 n
    have hkn : k ≤ n := hk
    omega
  rw [mem_VertexCover_iff_exists_card_le_mk, mem_VertexCover_iff_exists_card_le_mk]
  constructor
  · rintro ⟨_, C, hCV, hCcov, hCcard⟩
    refine ⟨hk1_le, ?_⟩
    -- Map `C` to indices `Ci ⊆ Finset.range n`.
    let Ci : Finset ℕ := (Finset.range n).filter fun i => G.distinctVertices.getD i 0 ∈ C
    have hCi_card : Ci.card ≤ C.card := by
      let f : ℕ → ℕ := fun i => G.distinctVertices.getD i 0
      have hf_inj : Set.InjOn f Ci := by
        intro i₁ hi₁ i₂ hi₂ hEq
        have h1 : i₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
        have h2 : i₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
        dsimp only [f] at hEq
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hEq
        exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq
      calc Ci.card = (Ci.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ C.card := Finset.card_le_card fun x hx => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hi).2
    let blockC (i : ℕ) : Finset ℕ :=
      if i ∈ Ci then (Finset.range (blockLen G i)).image fun t => i * S + 2 * t
      else (Finset.range (blockLen G i - 1)).image fun t => i * S + 2 * t + 1
    let C₁ : Finset ℕ := (Finset.range n).biUnion blockC
    refine ⟨C₁, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi, hv_b⟩ := Finset.mem_biUnion.mp hv
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hbl1 : 1 ≤ blockLen G i := le_max_left 1 _
      dsimp only [blockC] at hv_b
      split_ifs at hv_b
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv_b
        have ht_lt : t < blockLen G i := Finset.mem_range.mp ht
        exact mem_subcubicGraph_vertices_iff.mpr ⟨i, hi_lt, 2 * t, by omega, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv_b
        have ht_lt : t < blockLen G i - 1 := Finset.mem_range.mp ht
        exact mem_subcubicGraph_vertices_iff.mpr ⟨i, hi_lt, 2 * t + 1, by omega, rfl⟩
    · intro u hu v hv huv
      obtain ⟨i₁, hi₁, r₁, hr₁, rfl⟩ := mem_subcubicGraph_vertices_iff.mp hu
      obtain ⟨i₂, hi₂, r₂, hr₂, rfl⟩ := mem_subcubicGraph_vertices_iff.mp hv
      have hS_def : 2 * G.distinctVertices.length = S := rfl
      rcases (subcubicGraph_adj_iff hi₁ hr₁ hi₂ hr₂).mp huv with ⟨rfl, h1 | h2⟩ | ⟨hj, rfl, rfl⟩
      · have hbl1 : 1 ≤ blockLen G i₁ := le_max_left 1 _
        by_cases hiC : i₁ ∈ Ci
        · rcases Nat.even_or_odd r₁ with ⟨t, ht⟩ | ⟨t, ht⟩
          · left
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t, by omega, by omega⟩
          · right
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t + 1, by omega, by omega⟩
        · rcases Nat.even_or_odd r₁ with ⟨t, ht⟩ | ⟨t, ht⟩
          · right
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t, by omega, by omega⟩
          · left
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t, by omega, by omega⟩
      · have hbl1 : 1 ≤ blockLen G i₁ := le_max_left 1 _
        by_cases hiC : i₁ ∈ Ci
        · rcases Nat.even_or_odd r₂ with ⟨t, ht⟩ | ⟨t, ht⟩
          · right
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t, by omega, by omega⟩
          · left
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t + 1, by omega, by omega⟩
        · rcases Nat.even_or_odd r₂ with ⟨t, ht⟩ | ⟨t, ht⟩
          · left
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t, by omega, by omega⟩
          · right
            refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
            simp only [blockC, hiC, ↓reduceIte, Finset.mem_image, Finset.mem_range, hS_def]
            exact ⟨t, by omega, by omega⟩
      · have hadjG := (mem_nbrsIdx_iff.mp hj).2
        have hv1 : G.distinctVertices.getD i₁ 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem _ _ hi₁]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hi₁)
        have hv2 : G.distinctVertices.getD i₂ 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem _ _ hi₂]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hi₂)
        rcases hCcov _ hv1 _ hv2 hadjG with hc1 | hc2
        · left
          have hi1C : i₁ ∈ Ci := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, hc1⟩
          refine Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_range.mpr hi₁, ?_⟩
          simp only [blockC, hi1C, ↓reduceIte, Finset.mem_image, Finset.mem_range]
          have hlt := List.idxOf_lt_length_of_mem hj
          exact ⟨(nbrsIdx G i₁).idxOf i₂, lt_of_lt_of_le hlt (le_max_right 1 _), rfl⟩
        · right
          have hi2C : i₂ ∈ Ci := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₂, hc2⟩
          refine Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_range.mpr hi₂, ?_⟩
          simp only [blockC, hi2C, ↓reduceIte, Finset.mem_image, Finset.mem_range]
          have hi1_in : i₁ ∈ nbrsIdx G i₂ := mem_nbrsIdx_iff.mpr ⟨hi₁, hadjG.symm⟩
          have hlt := List.idxOf_lt_length_of_mem hi1_in
          exact ⟨(nbrsIdx G i₂).idxOf i₁, lt_of_lt_of_le hlt (le_max_right 1 _), rfl⟩
    · have hcard_le : C₁.card ≤ ∑ i ∈ Finset.range n, (blockC i).card := Finset.card_biUnion_le
      have hbc : ∀ i ∈ Finset.range n,
          (blockC i).card ≤ (blockLen G i - 1) + if i ∈ Ci then 1 else 0 := by
        intro i _
        have hbl1 : 1 ≤ blockLen G i := le_max_left 1 _
        dsimp only [blockC]
        split_ifs
        · calc ((Finset.range (blockLen G i)).image _).card
              ≤ (Finset.range (blockLen G i)).card := Finset.card_image_le
            _ = blockLen G i := Finset.card_range _
            _ = blockLen G i - 1 + 1 := by omega
        · calc ((Finset.range (blockLen G i - 1)).image _).card
              ≤ (Finset.range (blockLen G i - 1)).card := Finset.card_image_le
            _ = blockLen G i - 1 := Finset.card_range _
            _ = blockLen G i - 1 + 0 := by omega
      have hsum_ci : ∑ i ∈ Finset.range n, (if i ∈ Ci then 1 else 0) = Ci.card := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext i
        simp [Ci]
      calc C₁.card ≤ ∑ i ∈ Finset.range n, (blockC i).card := hcard_le
        _ ≤ ∑ i ∈ Finset.range n, ((blockLen G i - 1) + if i ∈ Ci then 1 else 0) :=
            Finset.sum_le_sum hbc
        _ = (∑ i ∈ Finset.range n, (blockLen G i - 1)) +
              (∑ i ∈ Finset.range n, if i ∈ Ci then 1 else 0) := Finset.sum_add_distrib
        _ = subcubicDelta G + Ci.card := by
            have hsd : ∑ i ∈ Finset.range n, (blockLen G i - 1) = subcubicDelta G :=
              finset_sum_range_eq_list_sum n (fun i => blockLen G i - 1)
            rw [hsd, hsum_ci]
        _ ≤ k + subcubicDelta G := by omega
  · rintro ⟨_, C₁, hC₁V, hC₁cov, hC₁card⟩
    refine ⟨by omega, ?_⟩
    let Ci : Finset ℕ := (Finset.range n).filter fun i =>
      ∃ t < blockLen G i, i * S + 2 * t ∈ C₁
    let C : Finset ℕ := Ci.image fun i => G.distinctVertices.getD i 0
    refine ⟨C, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [List.getD_eq_getElem _ _ hi_lt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
    · intro u hu v hv huv
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hu)
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hv)
      have hj : i₂ ∈ nbrsIdx G i₁ := mem_nbrsIdx_iff.mpr
        ⟨hi₂, by rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]; exact huv⟩
      have hi_in : i₁ ∈ nbrsIdx G i₂ := mem_nbrsIdx_iff.mpr
        ⟨hi₁, by rw [List.getD_eq_getElem _ _ hi₂, List.getD_eq_getElem _ _ hi₁]; exact huv.symm⟩
      set t₁ := (nbrsIdx G i₁).idxOf i₂
      set t₂ := (nbrsIdx G i₂).idxOf i₁
      have ht₁ : t₁ < blockLen G i₁ :=
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem hj) (le_max_right 1 _)
      have ht₂ : t₂ < blockLen G i₂ :=
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem hi_in) (le_max_right 1 _)
      have hu1 : i₁ * S + 2 * t₁ ∈ (subcubicGraph G).vertices :=
        mem_subcubicGraph_vertices_iff.mpr ⟨i₁, hi₁, 2 * t₁, by omega, rfl⟩
      have hv1 : i₂ * S + 2 * t₂ ∈ (subcubicGraph G).vertices :=
        mem_subcubicGraph_vertices_iff.mpr ⟨i₂, hi₂, 2 * t₂, by omega, rfl⟩
      have hadj1 : (subcubicGraph G).toSimpleGraph.Adj (i₁ * S + 2 * t₁) (i₂ * S + 2 * t₂) :=
        (subcubicGraph_adj_iff hi₁ (by omega) hi₂ (by omega)).mpr (Or.inr ⟨hj, rfl, rfl⟩)
      rcases hC₁cov _ hu1 _ hv1 hadj1 with h1 | h2
      · left
        refine Finset.mem_image.mpr
          ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, t₁, ht₁, h1⟩, ?_⟩
        exact List.getD_eq_getElem _ _ hi₁
      · right
        refine Finset.mem_image.mpr
          ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₂, t₂, ht₂, h2⟩, ?_⟩
        exact List.getD_eq_getElem _ _ hi₂
    · -- Lower bound `|C₁|` by summing path cover sizes over blocks `i < n`.
      let Bi (i : ℕ) : Finset ℕ := C₁.filter fun v => i * S ≤ v ∧ v < i * S + (2 * blockLen G i - 1)
      have hBi_disj : Set.PairwiseDisjoint (↑(Finset.range n)) Bi := by
        intro i₁ hi₁ i₂ hi₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have hbl₁ := blockLen_le (Finset.mem_range.mp hi₁)
        have hbl₂ := blockLen_le (Finset.mem_range.mp hi₂)
        have hS1 : v - i₁ * S < S := by omega
        have hS2 : v - i₂ * S < S := by omega
        have hEq : i₁ * S + (v - i₁ * S) = i₂ * S + (v - i₂ * S) := by omega
        exact hne (stride_inj hS1 hS2 hEq).1
      have hBi_sub : (Finset.range n).biUnion Bi ⊆ C₁ := by
        intro v hv
        obtain ⟨_, _, hvm⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_filter.mp hvm).1
      have hBi_lb : ∀ i ∈ Finset.range n,
          (blockLen G i - 1) + (if i ∈ Ci then 1 else 0) ≤ (Bi i).card := by
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        let shiftC : Finset ℕ := (Bi i).image (· - i * S)
        have hshift_card : shiftC.card = (Bi i).card := by
          refine Finset.card_image_of_injOn fun x hx y hy hEq => ?_
          have hx1 := (Finset.mem_filter.mp hx).2.1
          have hy1 := (Finset.mem_filter.mp hy).2.1
          omega
        have hshift_filt : shiftC.filter (· < 2 * blockLen G i - 1) = shiftC := by
          refine Finset.filter_eq_self.mpr fun r hr => ?_
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
          have hv2 := (Finset.mem_filter.mp hv).2
          omega
        have hcov_r : ∀ r < 2 * blockLen G i - 2, r ∈ shiftC ∨ r + 1 ∈ shiftC := by
          intro r hr
          have hu : i * S + r ∈ (subcubicGraph G).vertices :=
            mem_subcubicGraph_vertices_iff.mpr ⟨i, hi_lt, r, by omega, rfl⟩
          have hv : i * S + (r + 1) ∈ (subcubicGraph G).vertices :=
            mem_subcubicGraph_vertices_iff.mpr ⟨i, hi_lt, r + 1, by omega, rfl⟩
          have hadj : (subcubicGraph G).toSimpleGraph.Adj (i * S + r) (i * S + (r + 1)) :=
            (subcubicGraph_adj_iff hi_lt (by omega) hi_lt (by omega)).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
          rcases hC₁cov _ hu _ hv hadj with h1 | h2
          · left
            refine Finset.mem_image.mpr ⟨i * S + r, Finset.mem_filter.mpr ⟨h1, by omega⟩, by omega⟩
          · right
            refine Finset.mem_image.mpr
              ⟨i * S + (r + 1), Finset.mem_filter.mpr ⟨h2, by omega⟩, by omega⟩
        have hbnd :=
          path_cover_card_bound (m := blockLen G i) (le_max_left 1 (nbrsIdx G i).length) hcov_r
        rw [hshift_filt, hshift_card] at hbnd
        split_ifs with hiC
        · obtain ⟨t, ht, ht_mem⟩ := (Finset.mem_filter.mp hiC).2
          have ht_sh : 2 * t ∈ shiftC :=
            Finset.mem_image.mpr ⟨i * S + 2 * t, Finset.mem_filter.mpr ⟨ht_mem, by omega⟩, by omega⟩
          have hm := hbnd.2 ⟨t, ht, ht_sh⟩
          have hbl1 : 1 ≤ blockLen G i := le_max_left 1 _
          omega
        · have hm := hbnd.1; omega
      have hsum_lb : subcubicDelta G + Ci.card ≤ C₁.card := by
        have h1 : ((Finset.range n).biUnion Bi).card ≤ C₁.card := Finset.card_le_card hBi_sub
        rw [Finset.card_biUnion hBi_disj] at h1
        have h2 := Finset.sum_le_sum hBi_lb
        rw [Finset.sum_add_distrib] at h2
        have hsd : ∑ i ∈ Finset.range n, (blockLen G i - 1) = subcubicDelta G :=
          finset_sum_range_eq_list_sum n (fun i => blockLen G i - 1)
        have hsc : ∑ i ∈ Finset.range n, (if i ∈ Ci then 1 else 0) = Ci.card := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext i; simp [Ci]
        rw [hsd, hsc] at h2
        exact le_trans h2 h1
      calc C.card ≤ Ci.card := Finset.card_image_le
        _ ≤ k := by omega


/-! ### Polynomial-time certificate and NP-completeness of `CubicVertexCover` -/

theorem computableInPolyTime_listSum_unary :
    ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
  have hrep : ComputableInPolyTime (fun q : List ℕ × ℕ => List.replicate q.2 false)
      (encPair (encList encUnary) encUnary) (encList encBool) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const false)
  have hflat : ComputableInPolyTime (fun l : List ℕ => l.flatMap fun m => List.replicate m false)
      (encList encUnary) (encList encBool) :=
    ComputableInPolyTime.flatMapWith hrep ComputableInPolyTime.id' ComputableInPolyTime.id'
  exact poly_congr_cvc ((ComputableInPolyTime.length_list encBool).comp hflat) fun l => by
    induction l with
    | nil => rfl
    | cons a as ih =>
      dsimp only [Function.comp_def] at ih ⊢
      change a + as.sum =
        (List.replicate a false ++ as.flatMap fun m => List.replicate m false).length
      rw [List.length_append, List.length_replicate, ih]

theorem computableInPolyTime_nbrsIdx :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => nbrsIdx p.1 p.2)
      (encPair encGraph encUnary) (encList encUnary) := by
  unfold nbrsIdx
  let E := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1) E encGraph :=
    ComputableInPolyTime.fst _ _
  have hdv : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
      E (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hr : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => List.range p.1.distinctVertices.length)
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hdv)
  have hvi : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.getD p.2 0) E encNat :=
    ComputableInPolyTime.listGetDWithInput hdv (ComputableInPolyTime.snd _ _) 0
  have htest : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0) (q.1.1.distinctVertices.getD q.2 0))
      (encPair E encUnary) encBool :=
    Graph.computableInPolyTime_adjBool_comp
      (hG.comp (ComputableInPolyTime.fst E encUnary))
      (hvi.comp (ComputableInPolyTime.fst E encUnary))
      (ComputableInPolyTime.listGetDWithInput
        (hdv.comp (ComputableInPolyTime.fst E encUnary)) (ComputableInPolyTime.snd E encUnary) 0)
  exact ComputableInPolyTime.filterWithInput
    (test := fun (p : Cslib.Complexity.Graph × ℕ) (j : ℕ) =>
      p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
    hr htest

private theorem computableInPolyTime_blockLen :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => blockLen p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
  unfold blockLen
  have hlen : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (nbrsIdx p.1 p.2).length)
      (encPair encGraph encUnary) encUnary :=
    poly_congr_cvc ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_nbrsIdx)
      fun _ => by dsimp only [Function.comp_def]
  have hle := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hlen)
  exact poly_congr_cvc (ComputableInPolyTime.ite' hle hlen (ComputableInPolyTime.const 1))
    fun p => by
      dsimp only [Function.comp_def]
      by_cases h : 1 ≤ (nbrsIdx p.1 p.2).length <;> simp [h, max_def]

theorem computableInPolyTime_subcubicGraph :
    ComputableInPolyTime subcubicGraph encGraph encGraph := by
  unfold subcubicGraph
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hrn : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hS : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => 2 * G.distinctVertices.length)
      encGraph encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
  have hverts : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          (List.range (2 * blockLen G i - 1)).map fun r =>
            i * (2 * G.distinctVertices.length) + r)
      encGraph (encList encNat) := by
    have hinner : ComputableInPolyTime
        (fun q : Cslib.Complexity.Graph × ℕ =>
          (List.range (2 * blockLen q.1 q.2 - 1)).map fun r =>
            q.2 * (2 * q.1.distinctVertices.length) + r)
        (encPair encGraph encUnary) (encList encNat) := by
      let E := encPair encGraph encUnary
      have hr2 : ComputableInPolyTime
          (fun q : Cslib.Complexity.Graph × ℕ => List.range (2 * blockLen q.1 q.2 - 1))
          E (encList encUnary) :=
        poly_congr_cvc (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
              computableInPolyTime_blockLen)
            (ComputableInPolyTime.const 1))) fun _ => by dsimp only [Function.comp_def]
      have hmap : ComputableInPolyTime
          (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ =>
            w.1.2 * (2 * w.1.1.distinctVertices.length) + w.2)
          (encPair E encUnary) encNat :=
        ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.unary_to_binary.comp
              ((ComputableInPolyTime.snd encGraph encUnary).comp
                (ComputableInPolyTime.fst E encUnary)))
            (hS.comp ((ComputableInPolyTime.fst encGraph encUnary).comp
              (ComputableInPolyTime.fst E encUnary))))
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd E encUnary))
      exact ComputableInPolyTime.mapWith
        (f := fun w : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          w.1.2 * (2 * w.1.1.distinctVertices.length) + w.2)
        hmap ComputableInPolyTime.id' hr2
    exact ComputableInPolyTime.flatMapWith
      (f := fun q : Cslib.Complexity.Graph × ℕ =>
        (List.range (2 * blockLen q.1 q.2 - 1)).map fun r =>
          q.2 * (2 * q.1.distinctVertices.length) + r)
      hinner ComputableInPolyTime.id' hrn
  have hint : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          (List.range (blockLen G i - 1)).flatMap fun t =>
            [(i * (2 * G.distinctVertices.length) + 2 * t,
              i * (2 * G.distinctVertices.length) + 2 * t + 1),
             (i * (2 * G.distinctVertices.length) + 2 * t + 1,
              i * (2 * G.distinctVertices.length) + 2 * t + 2)])
      encGraph (encList (encPair encNat encNat)) := by
    have hinner : ComputableInPolyTime
        (fun q : Cslib.Complexity.Graph × ℕ =>
          (List.range (blockLen q.1 q.2 - 1)).flatMap fun t =>
            [(q.2 * (2 * q.1.distinctVertices.length) + 2 * t,
              q.2 * (2 * q.1.distinctVertices.length) + 2 * t + 1),
             (q.2 * (2 * q.1.distinctVertices.length) + 2 * t + 1,
              q.2 * (2 * q.1.distinctVertices.length) + 2 * t + 2)])
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
      let E := encPair encGraph encUnary
      have hrt : ComputableInPolyTime
          (fun q : Cslib.Complexity.Graph × ℕ => List.range (blockLen q.1 q.2 - 1))
          E (encList encUnary) :=
        poly_congr_cvc (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_sub' computableInPolyTime_blockLen
            (ComputableInPolyTime.const 1))) fun _ => by dsimp only [Function.comp_def]
      have hpair2 : ComputableInPolyTime
          (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ =>
            [(w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2,
              w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2 + 1),
             (w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2 + 1,
              w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2 + 2)])
          (encPair E encUnary) (encList (encPair encNat encNat)) := by
        let E2 := encPair E encUnary
        have hbase : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ =>
              w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2) E2 encNat :=
          ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul'
              (ComputableInPolyTime.unary_to_binary.comp
                ((ComputableInPolyTime.snd encGraph encUnary).comp
                  (ComputableInPolyTime.fst E encUnary)))
              (hS.comp ((ComputableInPolyTime.fst encGraph encUnary).comp
                (ComputableInPolyTime.fst E encUnary))))
            (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
              (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd E encUnary)))
        have hb1 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 1)
        have hb2 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 2)
        exact ComputableInPolyTime.cons' (hbase.prod hb1)
          (ComputableInPolyTime.cons' (hb1.prod hb2) (ComputableInPolyTime.const []))
      exact ComputableInPolyTime.flatMapWith
        (f := fun w : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          [(w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2,
            w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2 + 1),
           (w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2 + 1,
            w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * w.2 + 2)])
        hpair2 ComputableInPolyTime.id' hrt
    exact ComputableInPolyTime.flatMapWith
      (f := fun q : Cslib.Complexity.Graph × ℕ =>
        (List.range (blockLen q.1 q.2 - 1)).flatMap fun t =>
          [(q.2 * (2 * q.1.distinctVertices.length) + 2 * t,
            q.2 * (2 * q.1.distinctVertices.length) + 2 * t + 1),
           (q.2 * (2 * q.1.distinctVertices.length) + 2 * t + 1,
            q.2 * (2 * q.1.distinctVertices.length) + 2 * t + 2)])
      hinner ComputableInPolyTime.id' hrn
  have hext : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          (nbrsIdx G i).flatMap fun j =>
            if i < j then
              [(i * (2 * G.distinctVertices.length) + 2 * (nbrsIdx G i).idxOf j,
                j * (2 * G.distinctVertices.length) + 2 * (nbrsIdx G j).idxOf i)]
            else [])
      encGraph (encList (encPair encNat encNat)) := by
    have hinner : ComputableInPolyTime
        (fun q : Cslib.Complexity.Graph × ℕ =>
          (nbrsIdx q.1 q.2).flatMap fun j =>
            if q.2 < j then
              [(q.2 * (2 * q.1.distinctVertices.length) + 2 * (nbrsIdx q.1 q.2).idxOf j,
                j * (2 * q.1.distinctVertices.length) + 2 * (nbrsIdx q.1 j).idxOf q.2)]
            else [])
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
      let E := encPair encGraph encUnary
      have hedge : ComputableInPolyTime
          (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ =>
            if w.1.2 < w.2 then
              [(w.1.2 * (2 * w.1.1.distinctVertices.length) +
                  2 * (nbrsIdx w.1.1 w.1.2).idxOf w.2,
                w.2 * (2 * w.1.1.distinctVertices.length) +
                  2 * (nbrsIdx w.1.1 w.2).idxOf w.1.2)]
            else [])
          (encPair E encUnary) (encList (encPair encNat encNat)) := by
        let E2 := encPair E encUnary
        have hG2 : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ => w.1.1) E2 encGraph :=
          (ComputableInPolyTime.fst encGraph encUnary).comp (ComputableInPolyTime.fst E encUnary)
        have hi_u : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ => w.1.2) E2 encUnary :=
          (ComputableInPolyTime.snd encGraph encUnary).comp (ComputableInPolyTime.fst E encUnary)
        have hj_u : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ => w.2) E2 encUnary :=
          ComputableInPolyTime.snd E encUnary
        have hi_b := ComputableInPolyTime.unary_to_binary.comp hi_u
        have hj_b := ComputableInPolyTime.unary_to_binary.comp hj_u
        have hnb1 : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ => nbrsIdx w.1.1 w.1.2)
            E2 (encList encUnary) :=
          poly_congr_cvc (computableInPolyTime_nbrsIdx.comp (ComputableInPolyTime.fst E encUnary))
            fun _ => by dsimp only [Function.comp_def]
        have hnb2 : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ => nbrsIdx w.1.1 w.2)
            E2 (encList encUnary) :=
          poly_congr_cvc (computableInPolyTime_nbrsIdx.comp (hG2.prod hj_u))
            fun _ => by dsimp only [Function.comp_def]
        have hidx1 : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ => (nbrsIdx w.1.1 w.1.2).idxOf w.2)
            E2 encNat :=
          poly_congr_cvc (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.idxOfWithInput hnb1 hj_u))
            fun _ => by dsimp only [Function.comp_def]
        have hidx2 : ComputableInPolyTime
            (fun w : (Cslib.Complexity.Graph × ℕ) × ℕ => (nbrsIdx w.1.1 w.2).idxOf w.1.2)
            E2 encNat :=
          poly_congr_cvc (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.idxOfWithInput hnb2 hi_u))
            fun _ => by dsimp only [Function.comp_def]
        have hl := ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' hi_b (hS.comp hG2))
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hidx1)
        have hr := ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' hj_b (hS.comp hG2))
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hidx2)
        have hsing := ComputableInPolyTime.cons' (hl.prod hr) (ComputableInPolyTime.const [])
        exact poly_congr_cvc (ComputableInPolyTime.ite'
            (ComputableInPolyTime.binary_lt' hi_b hj_b) hsing (ComputableInPolyTime.const []))
          fun w => by by_cases h : w.1.2 < w.2 <;> simp [h]
      exact ComputableInPolyTime.flatMapWith
        (f := fun w : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          if w.1.2 < w.2 then
            [(w.1.2 * (2 * w.1.1.distinctVertices.length) + 2 * (nbrsIdx w.1.1 w.1.2).idxOf w.2,
              w.2 * (2 * w.1.1.distinctVertices.length) + 2 * (nbrsIdx w.1.1 w.2).idxOf w.1.2)]
          else [])
        hedge ComputableInPolyTime.id' computableInPolyTime_nbrsIdx
    exact ComputableInPolyTime.flatMapWith
      (f := fun q : Cslib.Complexity.Graph × ℕ =>
        (nbrsIdx q.1 q.2).flatMap fun j =>
          if q.2 < j then
            [(q.2 * (2 * q.1.distinctVertices.length) + 2 * (nbrsIdx q.1 q.2).idxOf j,
              j * (2 * q.1.distinctVertices.length) + 2 * (nbrsIdx q.1 j).idxOf q.2)]
          else [])
      hinner ComputableInPolyTime.id' hrn
  exact encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' hint hext)

theorem computableInPolyTime_subcubicDelta :
    ComputableInPolyTime subcubicDelta encGraph encUnary := by
  unfold subcubicDelta
  have hrn : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices)
  have hmap := ComputableInPolyTime.mapWith
    (f := fun p : Cslib.Complexity.Graph × ℕ => blockLen p.1 p.2 - 1)
    (ComputableInPolyTime.unary_sub' computableInPolyTime_blockLen (ComputableInPolyTime.const 1))
    ComputableInPolyTime.id' hrn
  exact poly_congr_cvc (computableInPolyTime_listSum_unary.comp hmap)
    fun _ => by dsimp only [Function.comp_def]


end Papers.arxiv_2110_02555
