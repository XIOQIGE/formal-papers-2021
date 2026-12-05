module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Pandey, Vibha Sahlot, "Role
   Coloring Bipartite Graphs", arXiv:2102.01124, https://arxiv.org/abs/2102.01124. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2102_01124.Defs
public import Papers.arxiv_2102_01124.HypergraphHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2102_01124.MembershipNP

/-!
# Section 3 (Part 1): NP-Completeness of $3$- and $4$-Role Coloring on Bipartite Graphs

Formalization of Section 3 (`main.tex:341-525`) of Sukanya Pandey and Vibha Sahlot,
*Role Coloring Bipartite Graphs* (`arXiv:2102.01124`):

* **Lemma 3.1** (`\label{lem:equal3}`, `main.tex:381-407`): $3$-role coloring is `NP`-complete on
  connected bipartite graphs via a reduction from connected $3$-uniform hypergraph $2$-coloring
  attaching a pendant $P_2$ to each vertex in $Q$.
* **Lemma 3.2** (`\label{lem:2}`, `main.tex:411-475`): $4$-role coloring is `NP`-complete on
  (connected) bipartite graphs via a reduction from connected $3$-uniform hypergraph $3$-coloring
  attaching a pendant vertex $p^s$ to each hyperedge vertex $s \in S$.

## Main results

* `Papers.arxiv_2102_01124.ConnectedBipartiteKRoleColoring_three_npComplete` (Lemma 3.1).
* `Papers.arxiv_2102_01124.ConnectedBipartiteKRoleColoring_four_npComplete` and
  `Papers.arxiv_2102_01124.BipartiteKRoleColoring_four_npComplete` (Lemma 3.2).
-/

public section

namespace Papers.arxiv_2102_01124

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared incidence-graph encoding primitives -/

/-- Vertex label for hypergraph vertex `q ∈ Q` (congruent to `0 mod 4`). -/
@[expose] def qVert (q : ℕ) : ℕ := 4 * q

/-- Vertex label for hyperedge index `i ∈ S` (congruent to `1 mod 4`). -/
@[expose] def sVert (i : ℕ) : ℕ := 4 * i + 1

/-- `qVert q` is congruent to `0` modulo `4`. -/
theorem qVert_mod_four (q : ℕ) : qVert q % 4 = 0 := by unfold qVert; omega

/-- `sVert s` is congruent to `1` modulo `4`. -/
theorem sVert_mod_four (s : ℕ) : sVert s % 4 = 1 := by unfold sVert; omega

/-- Integer division by `4` recovers `q` from `qVert q`. -/
theorem qVert_div_four (q : ℕ) : qVert q / 4 = q := by unfold qVert; omega

/-- `qVert` is injective. -/
theorem qVert_injective {q₁ q₂ : ℕ} (h : qVert q₁ = qVert q₂) : q₁ = q₂ := by
  unfold qVert at h; omega

/-- `sVert` is injective. -/
theorem sVert_injective {s₁ s₂ : ℕ} (h : sVert s₁ = sVert s₂) : s₁ = s₂ := by
  unfold sVert at h; omega

/-- `qVert` and `sVert` occupy disjoint residue classes modulo `4`. -/
theorem qVert_ne_sVert (q s : ℕ) : qVert q ≠ sVert s := by
  intro h; have h1 := qVert_mod_four q; have h2 := sVert_mod_four s; omega

private theorem poly_cons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} {l : γ → List α} (ha : ComputableInPolyTime a encIn encA)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x ↦ a x :: l x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (ha.prod hl)

private theorem poly_flatMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f encA (encList encB)) :
    ComputableInPolyTime (fun l : List α ↦ l.flatMap f) (encList encA) (encList encB) :=
  flatMapWithInput id' (hf.comp (snd (encList encA) encA))

/-- Canonical incidence edges of `H`: for each hyperedge `e` at index `i`, edges joining `qVert`
of its three vertices to `sVert i`. -/
@[expose] def incEdges (H : Hypergraph3) : List (ℕ × ℕ) :=
  H.edges.zipIdx.flatMap fun p ↦
    [(qVert p.1.1, sVert p.2), (qVert p.1.2.1, sVert p.2), (qVert p.1.2.2, sVert p.2)]

/-- Computing the incidence edges of a `3`-uniform hypergraph takes polynomial time. -/
theorem computableInPolyTime_incEdges :
    ComputableInPolyTime incEdges encHypergraph3 (encList (encPair encNat encNat)) := by
  let encP := encPair (encPair encNat (encPair encNat encNat)) encUnary
  have hq1 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ qVert p.1.1) encP encNat :=
    binary_mul.comp ((const 4).prod (by fun_prop))
  have hq2 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ qVert p.1.2.1) encP encNat :=
    binary_mul.comp ((const 4).prod (by fun_prop))
  have hq3 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ qVert p.1.2.2) encP encNat :=
    binary_mul.comp ((const 4).prod (by fun_prop))
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ sVert p.2) encP encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 4) (by fun_prop)) (const 1))
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × ℕ ↦
        [(qVert p.1.1, sVert p.2), (qVert p.1.2.1, sVert p.2), (qVert p.1.2.2, sVert p.2)])
      encP (encList (encPair encNat encNat)) :=
    poly_cons (hq1.prod hs) (poly_cons (hq2.prod hs) (poly_cons (hq3.prod hs) (const [])))
  have hzip : ComputableInPolyTime (fun H : Hypergraph3 ↦ H.edges.zipIdx)
      encHypergraph3 (encList encP) :=
    (zipIdx (enc := encPair encNat (encPair encNat encNat))).comp
      computableInPolyTime_hypergraph3_edges
  unfold incEdges
  exact (poly_flatMap hbody).comp hzip

/-- Building a `Graph` whose vertex list consists of the endpoints of a polynomial-time edge
list takes polynomial time. -/
theorem computableInPolyTime_graphOfEdges {γ : Type} {enc : γ ↪ List Bool}
    {E : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ Graph.mk ((E x).flatMap fun e ↦ [e.1, e.2]) (E x))
      enc encGraph := by
  have hV : ComputableInPolyTime (fun x ↦ (E x).flatMap fun e ↦ [e.1, e.2]) enc (encList encNat) :=
    (poly_flatMap (poly_cons (fst encNat encNat) (poly_cons (snd encNat encNat) (const [])))).comp
      hE
  exact encGraph_mk_polyTime hV hE

/-- Membership characterization for `incEdges H`. -/
theorem mem_incEdges_iff {H : Hypergraph3} {e : ℕ × ℕ} :
    e ∈ incEdges H ↔
      ∃ i : ℕ, ∃ hi : i < H.edges.length,
        e = (qVert H.edges[i].1, sVert i) ∨
        e = (qVert H.edges[i].2.1, sVert i) ∨
        e = (qVert H.edges[i].2.2, sVert i) := by
  simp only [incEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨t, i⟩, hmem, hEq⟩
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    obtain ⟨hi, ht⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨i, hi, by simpa [ht] using hEq⟩
  · rintro ⟨i, hi, hEq⟩
    exact ⟨(H.edges[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), hEq⟩

/-- Both endpoints of an edge belong to the flattened endpoint vertex list. -/
theorem mem_endpoints_of_mem_edges {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ E.flatMap (fun e ↦ [e.1, e.2]) ∧ e.2 ∈ E.flatMap (fun e ↦ [e.1, e.2]) :=
  ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

/-- Connectivity of `H.incidenceGraph` transfers to any supergraph containing `incEdges H`. -/
theorem incidence_reachable_to_graph {H : Hypergraph3} (hH : H.WellFormed) {G : Graph}
    (hinc : ∀ e ∈ incEdges H, e ∈ G.edges)
    (hqV : ∀ q ∈ H.vertices, qVert q ∈ G.vertices)
    (hsV : ∀ i : Fin H.edges.length, sVert i.1 ∈ G.vertices) :
    ∀ x y : {q // q ∈ H.vertices} ⊕ Fin H.edges.length,
      let f : {q // q ∈ H.vertices} ⊕ Fin H.edges.length → {v // v ∈ G.vertices} :=
        fun z ↦ match z with
          | Sum.inl q => ⟨qVert q.1, hqV q.1 q.2⟩
          | Sum.inr i => ⟨sVert i.1, hsV i⟩
      G.induced.Reachable (f x) (f y) := by
  intro x y f
  obtain ⟨p⟩ := hH.2.2.preconnected x y
  induction p with
  | nil => exact .refl _
  | @cons a b _ hadj _ ih =>
    have hstep : G.induced.Adj (f a) (f b) := by
      cases a with
      | inl q =>
        cases b with
        | inl _ => exact False.elim hadj
        | inr i =>
          have hmem : (qVert q.1, sVert i.1) ∈ incEdges H := by
            rw [mem_incEdges_iff]
            rcases hadj with h | h | h
            · exact ⟨i.1, i.2, Or.inl (by rw [h])⟩
            · exact ⟨i.1, i.2, Or.inr (Or.inl (by rw [h]))⟩
            · exact ⟨i.1, i.2, Or.inr (Or.inr (by rw [h]))⟩
          exact Graph.toSimpleGraph_adj.mpr
            ⟨by dsimp [f, qVert, sVert]; omega, Or.inl (hinc _ hmem)⟩
      | inr i =>
        cases b with
        | inl q =>
          have hmem : (qVert q.1, sVert i.1) ∈ incEdges H := by
            rw [mem_incEdges_iff]
            rcases hadj with h | h | h
            · exact ⟨i.1, i.2, Or.inl (by rw [h])⟩
            · exact ⟨i.1, i.2, Or.inr (Or.inl (by rw [h]))⟩
            · exact ⟨i.1, i.2, Or.inr (Or.inr (by rw [h]))⟩
          exact Graph.toSimpleGraph_adj.mpr
            ⟨by dsimp [f, qVert, sVert]; omega, Or.inr (hinc _ hmem)⟩
        | inr _ => exact False.elim hadj
    exact hstep.reachable.trans ih

/-! ### Lemma 3.1 (`\label{lem:equal3}`, `main.tex:381-407`): $3$-role coloring -/

namespace Lemma31

/-- Label for vertex `b_q` adjacent to `q ∈ Q` (`main.tex:387`). -/
@[expose] def bVert (q : ℕ) : ℕ := 4 * q + 2

/-- Label for pendant vertex `a_q` adjacent to `b_q` (`main.tex:387`). -/
@[expose] def aVert (q : ℕ) : ℕ := 4 * q + 3

/-- Edge list of the Lemma 3.1 reduction graph `G'`: incidence edges of `H` plus pendant paths
`q - b_q - a_q` for every `q ∈ H.vertices` (`main.tex:386-387`). -/
@[expose] def edges (H : Hypergraph3) : List (ℕ × ℕ) :=
  incEdges H ++ H.vertices.flatMap fun q ↦ [(qVert q, bVert q), (bVert q, aVert q)]

/-- The Lemma 3.1 reduction graph `G'` (`main.tex:386-387`). -/
@[expose] def graph (H : Hypergraph3) : Graph :=
  ⟨(edges H).flatMap fun e ↦ [e.1, e.2], edges H⟩

private theorem computableInPolyTime_graph :
    ComputableInPolyTime graph encHypergraph3 encGraph := by
  have hq : ComputableInPolyTime qVert encNat encNat :=
    binary_mul.comp ((const 4).prod id')
  have hb : ComputableInPolyTime bVert encNat encNat :=
    binary_add' (binary_mul.comp ((const 4).prod id')) (const 2)
  have ha : ComputableInPolyTime aVert encNat encNat :=
    binary_add' (binary_mul.comp ((const 4).prod id')) (const 3)
  have hp : ComputableInPolyTime (fun q ↦ [(qVert q, bVert q), (bVert q, aVert q)])
      encNat (encList (encPair encNat encNat)) :=
    poly_cons (hq.prod hb) (poly_cons (hb.prod ha) (const []))
  have hE : ComputableInPolyTime edges encHypergraph3 (encList (encPair encNat encNat)) := by
    unfold edges
    exact (listAppend (encPair encNat encNat)).comp
      (computableInPolyTime_incEdges.prod
        ((poly_flatMap hp).comp computableInPolyTime_hypergraph3_vertices))
  exact computableInPolyTime_graphOfEdges hE

private theorem mem_edges_iff {H : Hypergraph3} {e : ℕ × ℕ} :
    e ∈ edges H ↔ e ∈ incEdges H ∨ ∃ q ∈ H.vertices, e = (qVert q, bVert q) ∨
      e = (bVert q, aVert q) := by
  simp [edges, List.mem_append, List.mem_flatMap]

private theorem mem_vertices_iff {H : Hypergraph3} (hH : H.WellFormed) {v : ℕ} :
    v ∈ (graph H).vertices ↔
      (∃ q ∈ H.vertices, v = qVert q ∨ v = bVert q ∨ v = aVert q) ∨
      ∃ i : Fin H.edges.length, v = sVert i.1 := by
  simp only [graph, List.mem_flatMap, mem_edges_iff, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he | ⟨q, hq, rfl | rfl⟩, rfl | rfl⟩
    · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
        have hv := hH.2.1 H.edges[i] (List.getElem_mem hi)
      · exact Or.inl ⟨_, hv.1, Or.inl (congrArg Prod.fst hEq)⟩
      · exact Or.inl ⟨_, hv.2.1, Or.inl (congrArg Prod.fst hEq)⟩
      · exact Or.inl ⟨_, hv.2.2.1, Or.inl (congrArg Prod.fst hEq)⟩
    · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
        exact Or.inr ⟨⟨i, hi⟩, congrArg Prod.snd hEq⟩
    · exact Or.inl ⟨q, hq, Or.inl rfl⟩
    · exact Or.inl ⟨q, hq, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨q, hq, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨q, hq, Or.inr (Or.inr rfl)⟩
  · rintro (⟨q, hq, rfl | rfl | rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(qVert q, bVert q), Or.inr ⟨q, hq, Or.inl rfl⟩, Or.inl rfl⟩
    · exact ⟨(qVert q, bVert q), Or.inr ⟨q, hq, Or.inl rfl⟩, Or.inr rfl⟩
    · exact ⟨(bVert q, aVert q), Or.inr ⟨q, hq, Or.inr rfl⟩, Or.inr rfl⟩
    · exact ⟨(qVert H.edges[i.1].1, sVert i.1),
        Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inl rfl⟩), Or.inr rfl⟩

private theorem graph_isBipartite {H : Hypergraph3} : (graph H).induced.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if v.1 % 4 = 0 ∨ v.1 % 4 = 3 then 0 else 1) ?_⟩
  intro u v huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  have hcol : ∀ e ∈ edges H,
      (if e.1 % 4 = 0 ∨ e.1 % 4 = 3 then (0 : Fin 2) else 1) ≠
      (if e.2 % 4 = 0 ∨ e.2 % 4 = 3 then (0 : Fin 2) else 1) := by
    intro e he
    rcases mem_edges_iff.mp he with he | ⟨q, -, rfl | rfl⟩
    · obtain ⟨i, -, rfl | rfl | rfl⟩ := mem_incEdges_iff.mp he <;>
        simp [qVert, sVert]
    · simp [qVert, bVert]
    · simp [bVert, aVert]
  rcases huv.2 with h | h
  · exact hcol (u.1, v.1) h
  · exact (hcol (v.1, u.1) h).symm

private theorem graph_connected {H : Hypergraph3} (hH : H.WellFormed) :
    (graph H).induced.Connected := by
  have hqV : ∀ q ∈ H.vertices, qVert q ∈ (graph H).vertices := fun q hq ↦
    (mem_vertices_iff hH).mpr (Or.inl ⟨q, hq, Or.inl rfl⟩)
  have hsV : ∀ i : Fin H.edges.length, sVert i.1 ∈ (graph H).vertices := fun i ↦
    (mem_vertices_iff hH).mpr (Or.inr ⟨i, rfl⟩)
  have hinc := incidence_reachable_to_graph hH
    (fun e he ↦ mem_edges_iff.mpr (Or.inl he)) hqV hsV
  have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
  let root : {v // v ∈ (graph H).vertices} := ⟨sVert 0, hsV ⟨0, hpos⟩⟩
  have hreach : ∀ v : {v // v ∈ (graph H).vertices}, (graph H).induced.Reachable v root := by
    intro v
    rcases (mem_vertices_iff hH).mp v.2 with ⟨q, hq, hEq | hEq | hEq⟩ | ⟨i, hEq⟩
    · have : v = ⟨qVert q, hqV q hq⟩ := Subtype.ext hEq
      rw [this]
      exact hinc (Sum.inl ⟨q, hq⟩) (Sum.inr ⟨0, hpos⟩)
    · have hb : (graph H).induced.Adj v ⟨qVert q, hqV q hq⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj, hEq]
        exact ⟨by dsimp [bVert, qVert]; omega, Or.inr (mem_edges_iff.mpr (Or.inr ⟨q, hq,
          Or.inl rfl⟩))⟩
      exact hb.reachable.trans (hinc (Sum.inl ⟨q, hq⟩) (Sum.inr ⟨0, hpos⟩))
    · have hbV : bVert q ∈ (graph H).vertices :=
        (mem_vertices_iff hH).mpr (Or.inl ⟨q, hq, Or.inr (Or.inl rfl)⟩)
      have h1 : (graph H).induced.Adj v ⟨bVert q, hbV⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj, hEq]
        exact ⟨by dsimp [aVert, bVert]; omega, Or.inr (mem_edges_iff.mpr (Or.inr ⟨q, hq,
          Or.inr rfl⟩))⟩
      have h2 : (graph H).induced.Adj ⟨bVert q, hbV⟩ ⟨qVert q, hqV q hq⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨by dsimp [bVert, qVert]; omega, Or.inr (mem_edges_iff.mpr (Or.inr ⟨q, hq,
          Or.inl rfl⟩))⟩
      exact h1.reachable.trans (h2.reachable.trans (hinc (Sum.inl ⟨q, hq⟩) (Sum.inr ⟨0, hpos⟩)))
    · have : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
      rw [this]
      exact hinc (Sum.inr i) (Sum.inr ⟨0, hpos⟩)
  exact { preconnected := fun u v ↦ (hreach u).trans (hreach v).symm, nonempty := ⟨root⟩ }

private theorem adj_aVert_iff {H : Hypergraph3} {q v : ℕ} (hq : q ∈ H.vertices) :
    (graph H).toSimpleGraph.Adj (aVert q) v ↔ v = bVert q := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.fst hEq; unfold aVert qVert at this; omega)
      · have := congrArg Prod.fst h1; unfold aVert qVert at this; omega
      · have := congrArg Prod.fst h2; unfold aVert bVert at this; omega
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.snd hEq; unfold aVert sVert at this; omega)
      · have := congrArg Prod.snd h1; unfold aVert bVert at this; omega
      · have hqEq : q' = q := by
          have := congrArg Prod.snd h2; unfold aVert at this; omega
        simpa [hqEq] using congrArg Prod.fst h2
  · rintro rfl
    exact ⟨by dsimp [aVert, bVert]; omega, Or.inr (mem_edges_iff.mpr (Or.inr ⟨q, hq, Or.inr rfl⟩))⟩

private theorem adj_bVert_iff {H : Hypergraph3} {q v : ℕ} (hq : q ∈ H.vertices) :
    (graph H).toSimpleGraph.Adj (bVert q) v ↔ v = aVert q ∨ v = qVert q := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.fst hEq; unfold bVert qVert at this; omega)
      · have := congrArg Prod.fst h1; unfold bVert qVert at this; omega
      · have hqEq : q' = q := by
          have := congrArg Prod.fst h2; unfold bVert at this; omega
        exact Or.inl (by simpa [hqEq] using congrArg Prod.snd h2)
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.snd hEq; unfold bVert sVert at this; omega)
      · have hqEq : q' = q := by
          have := congrArg Prod.snd h1; unfold bVert at this; omega
        exact Or.inr (by simpa [hqEq] using congrArg Prod.fst h1)
      · have := congrArg Prod.snd h2; unfold bVert aVert at this; omega
  · rintro (rfl | rfl)
    · exact ⟨by unfold bVert aVert; omega, Or.inl (mem_edges_iff.mpr (Or.inr ⟨q, hq, Or.inr rfl⟩))⟩
    · exact ⟨by dsimp [bVert, qVert]; omega, Or.inr (mem_edges_iff.mpr (Or.inr ⟨q, hq,
      Or.inl rfl⟩))⟩

private theorem adj_sVert_iff {H : Hypergraph3} {i : Fin H.edges.length} {v : ℕ} :
    (graph H).toSimpleGraph.Adj (sVert i.1) v ↔
      v = qVert H.edges[i.1].1 ∨ v = qVert H.edges[i.1].2.1 ∨ v = qVert H.edges[i.1].2.2 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.fst hEq; unfold sVert qVert at this; omega)
      · have := congrArg Prod.fst h1; unfold sVert qVert at this; omega
      · have := congrArg Prod.fst h2; unfold sVert bVert at this; omega
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he
        · have hij : j = i.1 := by have := congrArg Prod.snd hEq; unfold sVert at this; omega
          subst hij; exact Or.inl (congrArg Prod.fst hEq)
        · have hij : j = i.1 := by have := congrArg Prod.snd hEq; unfold sVert at this; omega
          subst hij; exact Or.inr (Or.inl (congrArg Prod.fst hEq))
        · have hij : j = i.1 := by have := congrArg Prod.snd hEq; unfold sVert at this; omega
          subst hij; exact Or.inr (Or.inr (congrArg Prod.fst hEq))
      · have := congrArg Prod.snd h1; unfold sVert bVert at this; omega
      · have := congrArg Prod.snd h2; unfold sVert aVert at this; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by unfold sVert qVert; omega, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inl rfl⟩)))⟩
    · exact ⟨by unfold sVert qVert; omega, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inr (Or.inl rfl)⟩)))⟩
    · exact ⟨by unfold sVert qVert; omega, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inr (Or.inr rfl)⟩)))⟩

private theorem adj_qVert_iff {H : Hypergraph3} {q v : ℕ} (hq : q ∈ H.vertices) :
    (graph H).toSimpleGraph.Adj (qVert q) v ↔
      v = bVert q ∨ ∃ i : Fin H.edges.length, Hypergraph3.memEdge q H.edges[i.1] ∧
        v = sVert i.1 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he
        · have hq' : q = H.edges[i].1 := by
            have := congrArg Prod.fst hEq; unfold qVert at this; omega
          exact Or.inr ⟨⟨i, hi⟩, Or.inl hq', congrArg Prod.snd hEq⟩
        · have hq' : q = H.edges[i].2.1 := by
            have := congrArg Prod.fst hEq; unfold qVert at this; omega
          exact Or.inr ⟨⟨i, hi⟩, Or.inr (Or.inl hq'), congrArg Prod.snd hEq⟩
        · have hq' : q = H.edges[i].2.2 := by
            have := congrArg Prod.fst hEq; unfold qVert at this; omega
          exact Or.inr ⟨⟨i, hi⟩, Or.inr (Or.inr hq'), congrArg Prod.snd hEq⟩
      · have hq' : q' = q := by have := congrArg Prod.fst h1; unfold qVert at this; omega
        exact Or.inl (by simpa [hq'] using congrArg Prod.snd h1)
      · have := congrArg Prod.fst h2; unfold qVert bVert at this; omega
    · rcases mem_edges_iff.mp h with he | ⟨q', -, h1 | h2⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.snd hEq; unfold qVert sVert at this; omega)
      · have := congrArg Prod.snd h1; unfold qVert bVert at this; omega
      · have := congrArg Prod.snd h2; unfold qVert aVert at this; omega
  · rintro (rfl | ⟨i, hm, rfl⟩)
    · exact ⟨by unfold qVert bVert; omega, Or.inl (mem_edges_iff.mpr (Or.inr ⟨q, hq, Or.inl rfl⟩))⟩
    · refine ⟨by unfold qVert sVert; omega, Or.inl (mem_edges_iff.mpr (Or.inl (mem_incEdges_iff.mpr
        ⟨i.1, i.2, ?_⟩)))⟩
      rcases hm with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]))

/-- **Lemma 3.1 reduction equivalence** (`main.tex:398-406`): for every well-formed connected
$3$-uniform hypergraph `H`,
  `Lemma31.graph H` admits a $3$-role coloring iff `H` is $2$-colorable. -/
theorem hasKRoleColoring_three_iff {H : Hypergraph3} (hH : H.WellFormed) :
    HasKRoleColoring (graph H).induced 3 ↔ H.IsKColorable 2 := by
  classical
  have hqV : ∀ q ∈ H.vertices, qVert q ∈ (graph H).vertices := fun q hq ↦
    (mem_vertices_iff hH).mpr (Or.inl ⟨q, hq, Or.inl rfl⟩)
  have hbV : ∀ q ∈ H.vertices, bVert q ∈ (graph H).vertices := fun q hq ↦
    (mem_vertices_iff hH).mpr (Or.inl ⟨q, hq, Or.inr (Or.inl rfl)⟩)
  have haV : ∀ q ∈ H.vertices, aVert q ∈ (graph H).vertices := fun q hq ↦
    (mem_vertices_iff hH).mpr (Or.inl ⟨q, hq, Or.inr (Or.inr rfl)⟩)
  have hsV : ∀ i : Fin H.edges.length, sVert i.1 ∈ (graph H).vertices := fun i ↦
    (mem_vertices_iff hH).mpr (Or.inr ⟨i, rfl⟩)
  constructor
  · rintro ⟨α, hα⟩
    let R := inducedRoleGraph (graph H).induced α
    have hR : IsRRoleColoring (graph H).induced R α := hα.isRRoleColoring_inducedRoleGraph
    have hRconn : R.Connected := hα.connected_inducedRoleGraph (graph_connected hH)
    have hVne := H.vertices_ne_nil_of_wellFormed hH
    obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ H.vertices := by
      cases hV : H.vertices with
      | nil => exact (hVne hV).elim
      | cons a l => exact ⟨a, by simp⟩
    let c1 : Fin 3 := α ⟨aVert q₀, haV q₀ hq₀⟩
    let c2 : Fin 3 := α ⟨bVert q₀, hbV q₀ hq₀⟩
    let c3 : Fin 3 := α ⟨qVert q₀, hqV q₀ hq₀⟩
    have hNa : ∀ q (hq : q ∈ H.vertices),
        R.neighborSet (α ⟨aVert q, haV q hq⟩) = {α ⟨bVert q, hbV q hq⟩} := by
      intro q hq
      apply hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton
      ext x
      simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_aVert_iff hq,
        Set.mem_singleton_iff, Subtype.ext_iff]
    have hNb : ∀ q (hq : q ∈ H.vertices),
        R.neighborSet (α ⟨bVert q, hbV q hq⟩) =
          {α ⟨aVert q, haV q hq⟩, α ⟨qVert q, hqV q hq⟩} := by
      intro q hq
      apply hR.neighborSet_eq_pair_of_neighborSet_eq_pair
      ext x
      simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_bVert_iff hq,
        Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    have hNc1 : R.neighborSet c1 = {c2} := hNa q₀ hq₀
    have hc12 : c1 ≠ c2 := R.ne_of_neighborSet_eq_singleton hRconn hNc1
    have hNc2 : R.neighborSet c2 = {c1, c3} := hNb q₀ hq₀
    have hc3_ne : c3 ≠ c1 ∧ c3 ≠ c2 := by
      constructor <;> intro hEq
      · have hclosed : ∀ x ∈ ({c1, c2} : Set (Fin 3)), ∀ y, R.Adj x y →
        y ∈ ({c1, c2} : Set (Fin 3)) := by
          intro x hx y hxy
          have hmem : y ∈ R.neighborSet x := hxy
          rcases hx with rfl | rfl
          · rw [hNc1, Set.mem_singleton_iff] at hmem; exact Or.inr hmem
          · rw [hNc2, hEq] at hmem; rcases hmem with rfl | rfl <;> simp
        have huniv := R.eq_univ_of_closed_of_connected hRconn ⟨c1, Or.inl rfl⟩ hclosed
        have hcard : ({c1, c2} : Finset (Fin 3)).card = 3 := by
          have : ({c1, c2} : Finset (Fin 3)) = Finset.univ := by
            ext z; simpa using congrArg (z ∈ ·) huniv
          rw [this, Finset.card_fin]
        have hle : ({c1, c2} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
        omega
      · have hclosed : ∀ x ∈ ({c1, c2} : Set (Fin 3)), ∀ y, R.Adj x y →
        y ∈ ({c1, c2} : Set (Fin 3)) := by
          intro x hx y hxy
          have hmem : y ∈ R.neighborSet x := hxy
          rcases hx with rfl | rfl
          · rw [hNc1, Set.mem_singleton_iff] at hmem; exact Or.inr hmem
          · rw [hNc2, hEq] at hmem; rcases hmem with rfl | rfl <;> simp
        have huniv := R.eq_univ_of_closed_of_connected hRconn ⟨c1, Or.inl rfl⟩ hclosed
        have hcard : ({c1, c2} : Finset (Fin 3)).card = 3 := by
          have : ({c1, c2} : Finset (Fin 3)) = Finset.univ := by
            ext z; simpa using congrArg (z ∈ ·) huniv
          rw [this, Finset.card_fin]
        have hle : ({c1, c2} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
        omega
    have hfin3 : ∀ c : Fin 3, c = c1 ∨ c = c2 ∨ c = c3 := by
      intro c
      have h12 : c1.val ≠ c2.val := fun h ↦ hc12 (Fin.ext h)
      have h31 : c3.val ≠ c1.val := fun h ↦ hc3_ne.1 (Fin.ext h)
      have h32 : c3.val ≠ c2.val := fun h ↦ hc3_ne.2 (Fin.ext h)
      have := c.isLt; have := c1.isLt; have := c2.isLt; have := c3.isLt
      rcases (by omega : c.val = c1.val ∨ c.val = c2.val ∨ c.val = c3.val) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have h23 : R.Adj c3 c2 := R.symm (by
      change c3 ∈ R.neighborSet c2; rw [hNc2]; exact Or.inr rfl)
    have h31 : ¬R.Adj c3 c1 := fun h ↦ by
      have : c3 ∈ R.neighborSet c1 := R.symm h
      rw [hNc1, Set.mem_singleton_iff] at this
      exact hc3_ne.2 this
    by_cases hloop : R.Adj c3 c3
    · -- Case 1: `R.Adj c3 c3` forces every `a_q ↦ c1`, `b_q ↦ c2`, `q ↦ c3`, contradicting `s₀`.
      have hNc3 : R.neighborSet c3 = {c2, c3} := by
        ext x
        simp only [RoleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hfin3 x with rfl | rfl | rfl
        · simp [h31, hc12, hc3_ne.1.symm]
        · simp [h23]
        · simp [hloop]
      have hq_all : ∀ q (hq : q ∈ H.vertices), α ⟨qVert q, hqV q hq⟩ = c3 := by
        intro q hq
        have ha1 : α ⟨aVert q, haV q hq⟩ = c1 := by
          rcases hfin3 (α ⟨aVert q, haV q hq⟩) with h | h | h
          · exact h
          · exfalso
            have hEq := hNa q hq
            rw [h, hNc2] at hEq
            have h1 : c1 = α ⟨bVert q, hbV q hq⟩ := by
              have : c1 ∈ ({c1, c3} : Set (Fin 3)) := Or.inl rfl
              rwa [hEq, Set.mem_singleton_iff] at this
            have h3 : c3 = α ⟨bVert q, hbV q hq⟩ := by
              have : c3 ∈ ({c1, c3} : Set (Fin 3)) := Or.inr rfl
              rwa [hEq, Set.mem_singleton_iff] at this
            exact hc3_ne.1 (h3.trans h1.symm)
          · exfalso
            have hEq := hNa q hq
            rw [h, hNc3] at hEq
            have h2 : c2 = α ⟨bVert q, hbV q hq⟩ := by
              have : c2 ∈ ({c2, c3} : Set (Fin 3)) := Or.inl rfl
              rwa [hEq, Set.mem_singleton_iff] at this
            have h3 : c3 = α ⟨bVert q, hbV q hq⟩ := by
              have : c3 ∈ ({c2, c3} : Set (Fin 3)) := Or.inr rfl
              rwa [hEq, Set.mem_singleton_iff] at this
            exact hc3_ne.2 (h3.trans h2.symm)
        have hb2 : α ⟨bVert q, hbV q hq⟩ = c2 := by
          have hEq := hNa q hq
          rw [ha1, hNc1] at hEq
          have : c2 ∈ ({c2} : Set (Fin 3)) := rfl
          rw [hEq, Set.mem_singleton_iff] at this; exact this.symm
        have hEq := hNb q hq
        rw [hb2, ha1, hNc2] at hEq
        have h3 : c3 ∈ ({c1, α ⟨qVert q, hqV q hq⟩} : Set (Fin 3)) := by
          rw [← hEq]; exact Or.inr rfl
        rcases h3 with h | h
        · exact (hc3_ne.1 h).elim
        · exact h.symm
      have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
      let s₀ : Fin H.edges.length := ⟨0, hpos⟩
      have hNs0 : R.neighborSet (α ⟨sVert s₀.1, hsV s₀⟩) = {c3} := by
        rw [← hR.2 ⟨sVert s₀.1, hsV s₀⟩]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_sVert_iff, Set.mem_singleton_iff]
        have hve := hH.2.1 H.edges[0] (List.getElem_mem hpos)
        constructor
        · rintro ⟨x, hx | hx | hx, rfl⟩
          · have : x = ⟨qVert H.edges[0].1, hqV _ hve.1⟩ := Subtype.ext hx
            rw [this]; exact hq_all _ hve.1
          · have : x = ⟨qVert H.edges[0].2.1, hqV _ hve.2.1⟩ := Subtype.ext hx
            rw [this]; exact hq_all _ hve.2.1
          · have : x = ⟨qVert H.edges[0].2.2, hqV _ hve.2.2.1⟩ := Subtype.ext hx
            rw [this]; exact hq_all _ hve.2.2.1
        · rintro rfl
          exact ⟨⟨qVert H.edges[0].1, hqV _ hve.1⟩, Or.inl rfl, hq_all _ hve.1⟩
      exfalso
      rcases hfin3 (α ⟨sVert s₀.1, hsV s₀⟩) with h | h | h
      · rw [h, hNc1] at hNs0
        have : c2 ∈ ({c3} : Set (Fin 3)) := hNs0 ▸ Set.mem_singleton c2
        exact hc3_ne.2 (Set.mem_singleton_iff.mp this).symm
      · rw [h, hNc2] at hNs0
        have : c1 ∈ ({c3} : Set (Fin 3)) := hNs0 ▸ Or.inl rfl
        exact hc3_ne.1 (Set.mem_singleton_iff.mp this).symm
      · rw [h, hNc3] at hNs0
        have : c2 ∈ ({c3} : Set (Fin 3)) := hNs0 ▸ Or.inl rfl
        exact hc3_ne.2 (Set.mem_singleton_iff.mp this).symm
    · -- Case 2: `¬R.Adj c3 c3`, so `N_R(c3) = {c2}`, forcing `α(b_q) = c2`,
      -- `α(q) ∈ {c1, c3}`, and `α(s) = c2`.
      have hNc3 : R.neighborSet c3 = {c2} := by
        ext x
        simp only [RoleGraph.mem_neighborSet, Set.mem_singleton_iff]
        rcases hfin3 x with rfl | rfl | rfl
        · simp [h31, hc12]
        · simp [h23]
        · simp [hloop, hc3_ne.2]
      have hq_mem : ∀ q (hq : q ∈ H.vertices),
          α ⟨qVert q, hqV q hq⟩ = c1 ∨ α ⟨qVert q, hqV q hq⟩ = c3 := by
        intro q hq
        have ha_ne : α ⟨aVert q, haV q hq⟩ ≠ c2 := by
          intro hEq
          have hS := hNa q hq
          rw [hEq, hNc2] at hS
          have h1 : c1 = α ⟨bVert q, hbV q hq⟩ := by
            have : c1 ∈ ({c1, c3} : Set (Fin 3)) := Or.inl rfl
            rwa [hS, Set.mem_singleton_iff] at this
          have h3 : c3 = α ⟨bVert q, hbV q hq⟩ := by
            have : c3 ∈ ({c1, c3} : Set (Fin 3)) := Or.inr rfl
            rwa [hS, Set.mem_singleton_iff] at this
          exact hc3_ne.1 (h3.trans h1.symm)
        have hb2 : α ⟨bVert q, hbV q hq⟩ = c2 := by
          have hS := hNa q hq
          rcases hfin3 (α ⟨aVert q, haV q hq⟩) with h | h | h
          · rw [h, hNc1] at hS
            have : c2 ∈ ({c2} : Set (Fin 3)) := rfl
            rw [hS, Set.mem_singleton_iff] at this; exact this.symm
          · exact (ha_ne h).elim
          · rw [h, hNc3] at hS
            have : c2 ∈ ({c2} : Set (Fin 3)) := rfl
            rw [hS, Set.mem_singleton_iff] at this; exact this.symm
        have hS := hNb q hq
        rw [hb2, hNc2] at hS
        have hmem : α ⟨qVert q, hqV q hq⟩ ∈ ({c1, c3} : Set (Fin 3)) := by
          rw [hS]; exact Or.inr rfl
        exact hmem
      refine ⟨fun q ↦ if hq : q ∈ H.vertices then
          if α ⟨qVert q, hqV q hq⟩ = c1 then 0 else 1
        else 0, fun e he hmono ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hve := hH.2.1 H.edges[i] (List.getElem_mem hi)
      have hs2 : α ⟨sVert i, hsV ⟨i, hi⟩⟩ = c2 := by
        have hadj : (graph H).induced.Adj ⟨qVert H.edges[i].1, hqV _ hve.1⟩
            ⟨sVert i, hsV ⟨i, hi⟩⟩ := by
          rw [Graph.induced_adj, adj_qVert_iff hve.1]
          exact Or.inr ⟨⟨i, hi⟩, Or.inl rfl, rfl⟩
        have hmem : α ⟨sVert i, hsV ⟨i, hi⟩⟩ ∈ R.neighborSet (α ⟨qVert H.edges[i].1,
          hqV _ hve.1⟩) := by
          rw [← hR.2]
          exact ⟨_, hadj, rfl⟩
        rcases hq_mem _ hve.1 with h | h
        · rw [h, hNc1, Set.mem_singleton_iff] at hmem; exact hmem
        · rw [h, hNc3, Set.mem_singleton_iff] at hmem; exact hmem
      have hhit : ∀ c ∈ ({c1, c3} : Set (Fin 3)),
          α ⟨qVert H.edges[i].1, hqV _ hve.1⟩ = c ∨
          α ⟨qVert H.edges[i].2.1, hqV _ hve.2.1⟩ = c ∨
          α ⟨qVert H.edges[i].2.2, hqV _ hve.2.2.1⟩ = c := by
        intro c hc
        have hmem : c ∈ α '' (graph H).induced.neighborSet ⟨sVert i, hsV ⟨i, hi⟩⟩ := by
          rw [hR.2, hs2, hNc2]; exact hc
        obtain ⟨x, hx, rfl⟩ := hmem
        rw [SimpleGraph.mem_neighborSet, Graph.induced_adj] at hx
        rw [adj_sVert_iff (i := ⟨i, hi⟩)] at hx
        rcases hx with h | h | h
        · exact Or.inl (congrArg α (Subtype.ext h.symm))
        · exact Or.inr (Or.inl (congrArg α (Subtype.ext h.symm)))
        · exact Or.inr (Or.inr (congrArg α (Subtype.ext h.symm)))
      obtain h1 | h1 | h1 := hhit c1 (Or.inl rfl) <;>
        obtain h3 | h3 | h3 := hhit c3 (Or.inr rfl) <;>
        first | exact hc3_ne.1 (h3.symm.trans h1) |
          simp [hve.1, hve.2.1, hve.2.2.1, h1, h3, hc3_ne.1] at hmono
  · -- Forward direction: a hypergraph 2-coloring gives a 3-role coloring.
    rintro ⟨β, hβ⟩
    let α : {v // v ∈ (graph H).vertices} → Fin 3 := fun v ↦
      if v.1 % 4 = 0 then ⟨(β (v.1 / 4)).val, by have := (β (v.1 / 4)).isLt; omega⟩
      else if v.1 % 4 = 3 then ⟨1 - (β (v.1 / 4)).val, by omega⟩
      else 2
    let R : RoleGraph (Fin 3) :=
      { Adj := fun x y ↦ (x = 2 ∧ y ≠ 2) ∨ (y = 2 ∧ x ≠ 2)
        symm := fun _ _ h ↦ h.symm }
    have hαq : ∀ (q : ℕ) (hv : qVert q ∈ (graph H).vertices),
        α ⟨qVert q, hv⟩ = ⟨(β q).val, by have := (β q).isLt; omega⟩ := fun q hv ↦ by
      simp [α, qVert]
    have hαa : ∀ (q : ℕ) (hv : aVert q ∈ (graph H).vertices),
        α ⟨aVert q, hv⟩ = ⟨1 - (β q).val, by omega⟩ := fun q hv ↦ by
      have hm : aVert q % 4 = 3 := by unfold aVert; omega
      have hd : aVert q / 4 = q := by unfold aVert; omega
      simp [α, hm, hd]
    have hαb : ∀ (q : ℕ) (hv : bVert q ∈ (graph H).vertices), α ⟨bVert q, hv⟩ = 2 := fun q hv ↦ by
      have hm : bVert q % 4 = 2 := by unfold bVert; omega
      simp [α, hm]
    have hαs : ∀ (i : ℕ) (hv : sVert i ∈ (graph H).vertices), α ⟨sVert i, hv⟩ = 2 := fun i hv ↦ by
      have hm : sVert i % 4 = 1 := by unfold sVert; omega
      simp [α, hm]
    have hVne := H.vertices_ne_nil_of_wellFormed hH
    obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ H.vertices := by
      cases hV : H.vertices with
      | nil => exact (hVne hV).elim
      | cons a l => exact ⟨a, by simp⟩
    refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
    · have h01 : α ⟨qVert q₀, hqV q₀ hq₀⟩ = 0 ∨ α ⟨aVert q₀, haV q₀ hq₀⟩ = 0 := by
        rw [hαq, hαa]
        have := (β q₀).isLt
        rcases (by omega : (β q₀).val = 0 ∨ (β q₀).val = 1) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by dsimp; omega))
      have h10 : α ⟨qVert q₀, hqV q₀ hq₀⟩ = 1 ∨ α ⟨aVert q₀, haV q₀ hq₀⟩ = 1 := by
        rw [hαq, hαa]
        have := (β q₀).isLt
        rcases (by omega : (β q₀).val = 0 ∨ (β q₀).val = 1) with h | h
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · exact Or.inl (Fin.ext h)
      fin_cases c
      · rcases h01 with h | h
        · exact ⟨⟨qVert q₀, hqV q₀ hq₀⟩, h⟩
        · exact ⟨⟨aVert q₀, haV q₀ hq₀⟩, h⟩
      · rcases h10 with h | h
        · exact ⟨⟨qVert q₀, hqV q₀ hq₀⟩, h⟩
        · exact ⟨⟨aVert q₀, haV q₀ hq₀⟩, h⟩
      · exact ⟨⟨bVert q₀, hbV q₀ hq₀⟩, hαb q₀ (hbV q₀ hq₀)⟩
    · rcases (mem_vertices_iff hH).mp v.2 with ⟨q, hq, hEq | hEq | hEq⟩ | ⟨i, hEq⟩
      · have hv : v = ⟨qVert q, hqV q hq⟩ := Subtype.ext hEq
        rw [hv, hαq]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_qVert_iff hq, RoleGraph.mem_neighborSet]; dsimp only [R]
        have hne2 : (⟨(β q).val, by have := (β q).isLt; omega⟩ : Fin 3) ≠ 2 := by
          have := (β q).isLt; exact fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        constructor
        · rintro ⟨x, hx | ⟨i, -, hx⟩, rfl⟩
          · have : x = ⟨bVert q, hbV q hq⟩ := Subtype.ext hx
            rw [this, hαb]; exact Or.inr ⟨rfl, hne2⟩
          · have : x = ⟨sVert i.1, hsV i⟩ := Subtype.ext hx
            rw [this, hαs]; exact Or.inr ⟨rfl, hne2⟩
        · rintro (⟨h2, -⟩ | ⟨rfl, -⟩)
          · exact (hne2 h2).elim
          · exact ⟨⟨bVert q, hbV q hq⟩, Or.inl rfl, hαb q (hbV q hq)⟩
      · have hv : v = ⟨bVert q, hbV q hq⟩ := Subtype.ext hEq
        rw [hv, hαb]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_bVert_iff hq, RoleGraph.mem_neighborSet]; dsimp only [R]
        constructor
        · rintro ⟨x, hx | hx, rfl⟩
          · have : x = ⟨aVert q, haV q hq⟩ := Subtype.ext hx
            rw [this, hαa]
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · have : x = ⟨qVert q, hqV q hq⟩ := Subtype.ext hx
            rw [this, hαq]
            have := (β q).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
        · rintro (⟨-, hcne⟩ | ⟨rfl, h22⟩)
          · have hc : c.val = 0 ∨ c.val = 1 := by
              have := c.isLt; have : c.val ≠ 2 := fun h ↦ hcne (Fin.ext h); omega
            have hβq := (β q).isLt
            by_cases hmatch : (β q).val = c.val
            · exact ⟨⟨qVert q, hqV q hq⟩, Or.inr rfl, by rw [hαq]; exact Fin.ext hmatch⟩
            · exact ⟨⟨aVert q, haV q hq⟩, Or.inl rfl, by rw [hαa]; exact Fin.ext (by dsimp; omega)⟩
          · exact (h22 rfl).elim
      · have hv : v = ⟨aVert q, haV q hq⟩ := Subtype.ext hEq
        rw [hv, hαa]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_aVert_iff hq, RoleGraph.mem_neighborSet]; dsimp only [R]
        have hne2 : (⟨1 - (β q).val, by omega⟩ : Fin 3) ≠ 2 :=
          fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : x = ⟨bVert q, hbV q hq⟩ := Subtype.ext hx
          rw [this, hαb]; exact Or.inr ⟨rfl, hne2⟩
        · rintro (⟨h2, -⟩ | ⟨rfl, -⟩)
          · exact (hne2 h2).elim
          · exact ⟨⟨bVert q, hbV q hq⟩, rfl, hαb q (hbV q hq)⟩
      · have hv : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
        rw [hv, hαs]
        have hve := hH.2.1 H.edges[i.1] (List.getElem_mem i.2)
        have hnm := hβ H.edges[i.1] (List.getElem_mem i.2)
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_sVert_iff, RoleGraph.mem_neighborSet]; dsimp only [R]
        constructor
        · rintro ⟨x, hx | hx | hx, rfl⟩
          · have : x = ⟨qVert H.edges[i.1].1, hqV _ hve.1⟩ := Subtype.ext hx
            rw [this, hαq]; have := (β H.edges[i.1].1).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · have : x = ⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩ := Subtype.ext hx
            rw [this, hαq]; have := (β H.edges[i.1].2.1).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · have : x = ⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩ := Subtype.ext hx
            rw [this, hαq]; have := (β H.edges[i.1].2.2).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
        · rintro (⟨-, hcne⟩ | ⟨rfl, h22⟩)
          · have hc : c.val = 0 ∨ c.val = 1 := by
              have := c.isLt; have : c.val ≠ 2 := fun h ↦ hcne (Fin.ext h); omega
            have h1 := (β H.edges[i.1].1).isLt
            have h2 := (β H.edges[i.1].2.1).isLt
            have h3 := (β H.edges[i.1].2.2).isLt
            have hnotall : ¬((β H.edges[i.1].1).val = (β H.edges[i.1].2.1).val ∧
                (β H.edges[i.1].1).val = (β H.edges[i.1].2.2).val) :=
              fun ⟨ha, hb⟩ ↦ hnm ⟨Fin.ext ha, Fin.ext hb⟩
            rcases (by omega : (β H.edges[i.1].1).val = c.val ∨
                (β H.edges[i.1].2.1).val = c.val ∨ (β H.edges[i.1].2.2).val = c.val) with
              h | h | h
            · exact ⟨⟨qVert H.edges[i.1].1, hqV _ hve.1⟩, Or.inl rfl, by rw [hαq]; exact Fin.ext h⟩
            · exact ⟨⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩, Or.inr (Or.inl rfl),
                by rw [hαq]; exact Fin.ext h⟩
            · exact ⟨⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩, Or.inr (Or.inr rfl),
                by rw [hαq]; exact Fin.ext h⟩
          · exact (h22 rfl).elim

end Lemma31

/-- **Lemma 3.1** (`\label{lem:equal3}`, `main.tex:381-383`): $3$-role coloring is `NP`-complete on
connected bipartite graphs. -/
theorem ConnectedBipartiteKRoleColoring_three_npComplete :
    NPComplete encGraph (ConnectedBipartiteKRoleColoring 3) := by
  refine ⟨ConnectedBipartiteKRoleColoring.mem_NP 3,
    npHard_of_wellFormed_hypergraph2_reduction Lemma31.graph Lemma31.computableInPolyTime_graph
      fun H hH ↦ ?_⟩
  rw [mem_connectedBipartiteKRoleColoring_iff]
  simp only [Lemma31.graph_connected hH, Lemma31.graph_isBipartite, true_and]
  exact Lemma31.hasKRoleColoring_three_iff hH

/-- $3$-role coloring is `NP`-complete on bipartite graphs. -/
theorem BipartiteKRoleColoring_three_npComplete :
    NPComplete encGraph (BipartiteKRoleColoring 3) := by
  refine ⟨BipartiteKRoleColoring.mem_NP 3,
    npHard_of_wellFormed_hypergraph2_reduction Lemma31.graph Lemma31.computableInPolyTime_graph
      fun H hH ↦ ?_⟩
  rw [mem_bipartiteKRoleColoring_iff]
  simp only [Lemma31.graph_isBipartite, true_and]
  exact Lemma31.hasKRoleColoring_three_iff hH

/-! ### Lemma 3.2 (`\label{lem:2}`, `main.tex:411-475`): $4$-role coloring -/

namespace Lemma32

/-- Label for the pendant vertex `p^s` attached to hyperedge vertex `sVert i` (`main.tex:416`). -/
@[expose] def pVert (i : ℕ) : ℕ := 4 * i + 2

/-- Edge list of the Lemma 3.2 reduction graph `G'` (`main.tex:416`). -/
@[expose] def edges (H : Hypergraph3) : List (ℕ × ℕ) :=
  incEdges H ++ H.edges.zipIdx.map fun p ↦ (sVert p.2, pVert p.2)

/-- The Lemma 3.2 reduction graph `G'` (`main.tex:416`). -/
@[expose] def graph (H : Hypergraph3) : Graph :=
  ⟨(edges H).flatMap fun e ↦ [e.1, e.2], edges H⟩

private theorem computableInPolyTime_graph :
    ComputableInPolyTime graph encHypergraph3 encGraph := by
  let encP := encPair (encPair encNat (encPair encNat encNat)) encUnary
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ sVert p.2) encP encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 4) (by fun_prop)) (const 1))
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ pVert p.2) encP encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 4) (by fun_prop)) (const 2))
  have hzip : ComputableInPolyTime (fun H : Hypergraph3 ↦ H.edges.zipIdx)
      encHypergraph3 (encList encP) :=
    (zipIdx (enc := encPair encNat (encPair encNat encNat))).comp
      computableInPolyTime_hypergraph3_edges
  have hpend : ComputableInPolyTime
      (fun H : Hypergraph3 ↦ H.edges.zipIdx.map fun p ↦ (sVert p.2, pVert p.2))
      encHypergraph3 (encList (encPair encNat encNat)) :=
    (map (hs.prod hp)).comp hzip
  have hE : ComputableInPolyTime edges encHypergraph3 (encList (encPair encNat encNat)) := by
    unfold edges
    exact (listAppend (encPair encNat encNat)).comp (computableInPolyTime_incEdges.prod hpend)
  exact computableInPolyTime_graphOfEdges hE

private theorem mem_edges_iff {H : Hypergraph3} {e : ℕ × ℕ} :
    e ∈ edges H ↔ e ∈ incEdges H ∨ ∃ i : Fin H.edges.length, e = (sVert i.1, pVert i.1) := by
  simp only [edges, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨⟨t, i⟩, hmem, rfl⟩)
    · exact Or.inl h
    · obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
      exact Or.inr ⟨⟨i, hi⟩, rfl⟩
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(H.edges[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]), rfl⟩

private theorem mem_vertices_iff {H : Hypergraph3} (hH : H.WellFormed) {v : ℕ} :
    v ∈ (graph H).vertices ↔
      (∃ q ∈ H.vertices, v = qVert q) ∨
        ∃ i : Fin H.edges.length, v = sVert i.1 ∨ v = pVert i.1 := by
  simp only [graph, List.mem_flatMap, mem_edges_iff, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he | ⟨i, rfl⟩, rfl | rfl⟩
    · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
        have hv := hH.2.1 H.edges[i] (List.getElem_mem hi)
      · exact Or.inl ⟨_, hv.1, congrArg Prod.fst hEq⟩
      · exact Or.inl ⟨_, hv.2.1, congrArg Prod.fst hEq⟩
      · exact Or.inl ⟨_, hv.2.2.1, congrArg Prod.fst hEq⟩
    · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
        exact Or.inr ⟨⟨i, hi⟩, Or.inl (congrArg Prod.snd hEq)⟩
    · exact Or.inr ⟨i, Or.inl rfl⟩
    · exact Or.inr ⟨i, Or.inr rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨i, rfl | rfl⟩)
    · obtain ⟨i, hm⟩ := H.exists_edge_of_mem_vertices hH hq
      refine ⟨(qVert q, sVert i.1), Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, ?_⟩), Or.inl rfl⟩
      rcases hm with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]))
    · exact ⟨(sVert i.1, pVert i.1), Or.inr ⟨i, rfl⟩, Or.inl rfl⟩
    · exact ⟨(sVert i.1, pVert i.1), Or.inr ⟨i, rfl⟩, Or.inr rfl⟩

private theorem graph_isBipartite {H : Hypergraph3} : (graph H).induced.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if v.1 % 4 = 1 then 1 else 0) ?_⟩
  intro u v huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  have hcol : ∀ e ∈ edges H,
      (if e.1 % 4 = 1 then (1 : Fin 2) else 0) ≠ (if e.2 % 4 = 1 then (1 : Fin 2) else 0) := by
    intro e he
    rcases mem_edges_iff.mp he with he | ⟨i, rfl⟩
    · obtain ⟨j, -, rfl | rfl | rfl⟩ := mem_incEdges_iff.mp he <;> simp [qVert, sVert]
    · simp [sVert, pVert]
  rcases huv.2 with h | h
  · exact hcol (u.1, v.1) h
  · exact (hcol (v.1, u.1) h).symm

private theorem graph_connected {H : Hypergraph3} (hH : H.WellFormed) :
    (graph H).induced.Connected := by
  have hqV : ∀ q ∈ H.vertices, qVert q ∈ (graph H).vertices := fun q hq ↦
    (mem_vertices_iff hH).mpr (Or.inl ⟨q, hq, rfl⟩)
  have hsV : ∀ i : Fin H.edges.length, sVert i.1 ∈ (graph H).vertices := fun i ↦
    (mem_vertices_iff hH).mpr (Or.inr ⟨i, Or.inl rfl⟩)
  have hinc := incidence_reachable_to_graph hH
    (fun e he ↦ mem_edges_iff.mpr (Or.inl he)) hqV hsV
  have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
  let root : {v // v ∈ (graph H).vertices} := ⟨sVert 0, hsV ⟨0, hpos⟩⟩
  have hreach : ∀ v : {v // v ∈ (graph H).vertices}, (graph H).induced.Reachable v root := by
    intro v
    rcases (mem_vertices_iff hH).mp v.2 with ⟨q, hq, hEq⟩ | ⟨i, hEq | hEq⟩
    · have : v = ⟨qVert q, hqV q hq⟩ := Subtype.ext hEq
      rw [this]; exact hinc (Sum.inl ⟨q, hq⟩) (Sum.inr ⟨0, hpos⟩)
    · have : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
      rw [this]; exact hinc (Sum.inr i) (Sum.inr ⟨0, hpos⟩)
    · have hp : (graph H).induced.Adj v ⟨sVert i.1, hsV i⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj, hEq]
        exact ⟨by dsimp [pVert, sVert]; omega, Or.inr (mem_edges_iff.mpr (Or.inr ⟨i, rfl⟩))⟩
      exact hp.reachable.trans (hinc (Sum.inr i) (Sum.inr ⟨0, hpos⟩))
  exact { preconnected := fun u v ↦ (hreach u).trans (hreach v).symm, nonempty := ⟨root⟩ }

private theorem adj_pVert_iff {H : Hypergraph3} {i : Fin H.edges.length} {v : ℕ} :
    (graph H).toSimpleGraph.Adj (pVert i.1) v ↔ v = sVert i.1 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.fst hEq; unfold pVert qVert at this; omega)
      · have := congrArg Prod.fst hEq; unfold pVert sVert at this; omega
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.snd hEq; unfold pVert sVert at this; omega)
      · have hij : j.1 = i.1 := by have := congrArg Prod.snd hEq; unfold pVert at this; omega
        simpa [hij] using congrArg Prod.fst hEq
  · rintro rfl
    exact ⟨by dsimp [pVert, sVert]; omega, Or.inr (mem_edges_iff.mpr (Or.inr ⟨i, rfl⟩))⟩

private theorem adj_qVert_iff {H : Hypergraph3} {q v : ℕ} :
    (graph H).toSimpleGraph.Adj (qVert q) v ↔
      ∃ i : Fin H.edges.length, Hypergraph3.memEdge q H.edges[i.1] ∧ v = sVert i.1 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he
        · have hq : q = H.edges[i].1 := by
            have := congrArg Prod.fst hEq; unfold qVert at this; omega
          exact ⟨⟨i, hi⟩, Or.inl hq, congrArg Prod.snd hEq⟩
        · have hq : q = H.edges[i].2.1 := by
            have := congrArg Prod.fst hEq; unfold qVert at this; omega
          exact ⟨⟨i, hi⟩, Or.inr (Or.inl hq), congrArg Prod.snd hEq⟩
        · have hq : q = H.edges[i].2.2 := by
            have := congrArg Prod.fst hEq; unfold qVert at this; omega
          exact ⟨⟨i, hi⟩, Or.inr (Or.inr hq), congrArg Prod.snd hEq⟩
      · have := congrArg Prod.fst hEq; unfold qVert sVert at this; omega
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.snd hEq; unfold qVert sVert at this; omega)
      · have := congrArg Prod.snd hEq; unfold qVert pVert at this; omega
  · rintro ⟨i, hm, rfl⟩
    refine ⟨by unfold qVert sVert; omega, Or.inl (mem_edges_iff.mpr (Or.inl (mem_incEdges_iff.mpr
      ⟨i.1, i.2, ?_⟩)))⟩
    rcases hm with h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h]))

private theorem adj_sVert_iff {H : Hypergraph3} {i : Fin H.edges.length} {v : ℕ} :
    (graph H).toSimpleGraph.Adj (sVert i.1) v ↔
      v = pVert i.1 ∨ v = qVert H.edges[i.1].1 ∨ v = qVert H.edges[i.1].2.1 ∨
        v = qVert H.edges[i.1].2.2 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          (have := congrArg Prod.fst hEq; unfold sVert qVert at this; omega)
      · have hij : j.1 = i.1 := by have := congrArg Prod.fst hEq; unfold sVert at this; omega
        exact Or.inl (by simpa [hij] using congrArg Prod.snd hEq)
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he
        · have hij : j = i.1 := by have := congrArg Prod.snd hEq; unfold sVert at this; omega
          subst hij; exact Or.inr (Or.inl (congrArg Prod.fst hEq))
        · have hij : j = i.1 := by have := congrArg Prod.snd hEq; unfold sVert at this; omega
          subst hij; exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst hEq)))
        · have hij : j = i.1 := by have := congrArg Prod.snd hEq; unfold sVert at this; omega
          subst hij; exact Or.inr (Or.inr (Or.inr (congrArg Prod.fst hEq)))
      · have := congrArg Prod.snd hEq; unfold sVert pVert at this; omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by unfold sVert pVert; omega, Or.inl (mem_edges_iff.mpr (Or.inr ⟨i, rfl⟩))⟩
    · exact ⟨by unfold sVert qVert; omega, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inl rfl⟩)))⟩
    · exact ⟨by unfold sVert qVert; omega, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inr (Or.inl rfl)⟩)))⟩
    · exact ⟨by unfold sVert qVert; omega, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inr (Or.inr rfl)⟩)))⟩

/-- **Lemma 3.2 reduction equivalence** (`main.tex:428-475`): for every well-formed connected
$3$-uniform hypergraph `H`,
  `Lemma32.graph H` admits a $4$-role coloring iff `H` is $3$-colorable. -/
theorem hasKRoleColoring_four_iff {H : Hypergraph3} (hH : H.WellFormed) :
    HasKRoleColoring (graph H).induced 4 ↔ H.IsKColorable 3 := by
  classical
  have hqV : ∀ q ∈ H.vertices, qVert q ∈ (graph H).vertices := fun q hq ↦
    (mem_vertices_iff hH).mpr (Or.inl ⟨q, hq, rfl⟩)
  have hsV : ∀ i : Fin H.edges.length, sVert i.1 ∈ (graph H).vertices := fun i ↦
    (mem_vertices_iff hH).mpr (Or.inr ⟨i, Or.inl rfl⟩)
  have hpV : ∀ i : Fin H.edges.length, pVert i.1 ∈ (graph H).vertices := fun i ↦
    (mem_vertices_iff hH).mpr (Or.inr ⟨i, Or.inr rfl⟩)
  constructor
  · rintro ⟨α, hα⟩
    let R := inducedRoleGraph (graph H).induced α
    have hR : IsRRoleColoring (graph H).induced R α := hα.isRRoleColoring_inducedRoleGraph
    have hRconn : R.Connected := hα.connected_inducedRoleGraph (graph_connected hH)
    have hNp : ∀ i : Fin H.edges.length,
        R.neighborSet (α ⟨pVert i.1, hpV i⟩) = {α ⟨sVert i.1, hsV i⟩} := by
      intro i
      apply hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton
      ext x
      simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_pVert_iff,
        Set.mem_singleton_iff, Subtype.ext_iff]
    -- Claim 1 (`main.tex:433-436`): `α(S) ∩ α(Q) = ∅`.
    have hClaim1 : ∀ (i : Fin H.edges.length) (q : ℕ) (hq : q ∈ H.vertices),
        α ⟨sVert i.1, hsV i⟩ ≠ α ⟨qVert q, hqV q hq⟩ := by
      intro i q hq hEq
      set x := α ⟨sVert i.1, hsV i⟩
      set y := α ⟨pVert i.1, hpV i⟩
      have hNy : R.neighborSet y = {x} := hNp i
      have hyx : y ≠ x := R.ne_of_neighborSet_eq_singleton hRconn hNy
      have hxy : y ∈ R.neighborSet x := R.symm (by change x ∈ R.neighborSet y; rw [hNy]; rfl)
      have hmem : y ∈ α '' (graph H).induced.neighborSet ⟨qVert q, hqV q hq⟩ := by
        rw [hR.2, ← hEq]; exact hxy
      obtain ⟨v, hv, hαv⟩ := hmem
      rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_qVert_iff] at hv
      obtain ⟨j, -, hvEq⟩ := hv
      have hsj : α ⟨sVert j.1, hsV j⟩ = y := by
        have : v = ⟨sVert j.1, hsV j⟩ := Subtype.ext hvEq
        rw [← this]; exact hαv
      have hpj_mem : α ⟨pVert j.1, hpV j⟩ ∈ R.neighborSet y := by
        rw [← hsj, ← hR.2]
        refine ⟨⟨pVert j.1, hpV j⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_sVert_iff]
        exact Or.inl rfl
      rw [hNy, Set.mem_singleton_iff] at hpj_mem
      have hNx : R.neighborSet x = {y} := by
        have h1 := hNp j
        rw [hpj_mem, hsj] at h1
        exact h1
      have hclosed : ∀ a ∈ ({x, y} : Set (Fin 4)), ∀ b, R.Adj a b → b ∈ ({x, y} : Set (Fin 4)) := by
        intro a ha b hab
        have hb : b ∈ R.neighborSet a := hab
        rcases ha with rfl | rfl
        · rw [hNx, Set.mem_singleton_iff] at hb; exact Or.inr hb
        · rw [hNy, Set.mem_singleton_iff] at hb; exact Or.inl hb
      have huniv := R.eq_univ_of_closed_of_connected hRconn ⟨x, Or.inl rfl⟩ hclosed
      have hcard : ({x, y} : Finset (Fin 4)).card = 4 := by
        have : ({x, y} : Finset (Fin 4)) = Finset.univ := by
          ext z; simpa using congrArg (z ∈ ·) huniv
        rw [this, Finset.card_fin]
      have hle : ({x, y} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      omega
    -- Moreover `S` must be monochromatic (`|α(S)| = 1`).
    have hSmono : ∀ i j : Fin H.edges.length, α ⟨sVert i.1, hsV i⟩ = α ⟨sVert j.1, hsV j⟩ := by
      intro i j
      by_contra huv
      set u := α ⟨sVert i.1, hsV i⟩
      set v := α ⟨sVert j.1, hsV j⟩
      set a := α ⟨pVert i.1, hpV i⟩
      set b := α ⟨pVert j.1, hpV j⟩
      have hNa : R.neighborSet a = {u} := hNp i
      have hNb : R.neighborSet b = {v} := hNp j
      have hau : a ≠ u := R.ne_of_neighborSet_eq_singleton hRconn hNa
      have hbv : b ≠ v := R.ne_of_neighborSet_eq_singleton hRconn hNb
      have hab : a ≠ b := fun h ↦ huv (by
        have hEq : ({u} : Set (Fin 4)) = {v} := by rw [← hNa, ← hNb, h]
        exact Set.singleton_eq_singleton_iff.mp hEq)
      have hav : a ≠ v := fun h ↦ by
        have hve := hH.2.1 H.edges[j.1] (List.getElem_mem j.2)
        have hmem : α ⟨qVert H.edges[j.1].1, hqV _ hve.1⟩ ∈ R.neighborSet v := by
          rw [← hR.2 ⟨sVert j.1, hsV j⟩]
          exact ⟨⟨qVert H.edges[j.1].1, hqV _ hve.1⟩, by
            rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_sVert_iff]
            exact Or.inr (Or.inl rfl), rfl⟩
        rw [← h, hNa, Set.mem_singleton_iff] at hmem
        exact hClaim1 i _ hve.1 hmem.symm
      have hbu : b ≠ u := fun h ↦ by
        have hve := hH.2.1 H.edges[i.1] (List.getElem_mem i.2)
        have hmem : α ⟨qVert H.edges[i.1].1, hqV _ hve.1⟩ ∈ R.neighborSet u := by
          rw [← hR.2 ⟨sVert i.1, hsV i⟩]
          exact ⟨⟨qVert H.edges[i.1].1, hqV _ hve.1⟩, by
            rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_sVert_iff]
            exact Or.inr (Or.inl rfl), rfl⟩
        rw [← h, hNb, Set.mem_singleton_iff] at hmem
        exact hClaim1 j _ hve.1 hmem.symm
      -- The subset `{u, a}` is nonempty and proper (`v ∉ {u, a}`), so it has an edge leaving it.
      have hv_not : v ∉ ({u, a} : Set (Fin 4)) := by
        rintro (h | h)
        · exact huv h.symm
        · exact hav h.symm
      obtain ⟨c, hc, d, hd, hcd⟩ :=
        R.exists_adj_outside_of_connected hRconn ⟨u, Or.inl rfl⟩ ⟨v, hv_not⟩
      have hcu : c = u := by
        rcases hc with rfl | rfl
        · rfl
        · have : d ∈ R.neighborSet a := hcd
          rw [hNa, Set.mem_singleton_iff] at this
          exact (hd (Or.inl this)).elim
      subst hcu
      have hdv : d = v := by
        have hne_u : d ≠ u := fun h ↦ hd (Or.inl h)
        have hne_a : d ≠ a := fun h ↦ hd (Or.inr h)
        have hne_b : d ≠ b := fun h ↦ by
          have : u ∈ R.neighborSet b := by rw [← h]; exact R.symm hcd
          rw [hNb, Set.mem_singleton_iff] at this
          exact huv this
        have h1 : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
        have h2 : a.val ≠ u.val := fun h ↦ hau (Fin.ext h)
        have h3 : a.val ≠ v.val := fun h ↦ hav (Fin.ext h)
        have h4 : b.val ≠ u.val := fun h ↦ hbu (Fin.ext h)
        have h5 : b.val ≠ v.val := fun h ↦ hbv (Fin.ext h)
        have h6 : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        have h7 : d.val ≠ u.val := fun h ↦ hne_u (Fin.ext h)
        have h8 : d.val ≠ a.val := fun h ↦ hne_a (Fin.ext h)
        have h9 : d.val ≠ b.val := fun h ↦ hne_b (Fin.ext h)
        have := u.isLt; have := v.isLt; have := a.isLt; have := b.isLt; have := d.isLt
        exact Fin.ext (by omega)
      subst hdv
      have hmem : v ∈ α '' (graph H).induced.neighborSet ⟨sVert i.1, hsV i⟩ := by
        rw [hR.2]; exact hcd
      obtain ⟨w, hw, hαw⟩ := hmem
      rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_sVert_iff] at hw
      have hve := hH.2.1 H.edges[i.1] (List.getElem_mem i.2)
      rcases hw with h | h | h | h
      · have : w = ⟨pVert i.1, hpV i⟩ := Subtype.ext h
        rw [this] at hαw; exact hav hαw
      · have : w = ⟨qVert H.edges[i.1].1, hqV _ hve.1⟩ := Subtype.ext h
        rw [this] at hαw; exact hClaim1 j _ hve.1 hαw.symm
      · have : w = ⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩ := Subtype.ext h
        rw [this] at hαw; exact hClaim1 j _ hve.2.1 hαw.symm
      · have : w = ⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩ := Subtype.ext h
        rw [this] at hαw; exact hClaim1 j _ hve.2.2.1 hαw.symm
    have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
    let cS : Fin 4 := α ⟨sVert 0, hsV ⟨0, hpos⟩⟩
    have hS_eq : ∀ i : Fin H.edges.length, α ⟨sVert i.1, hsV i⟩ = cS := fun i ↦
      hSmono i ⟨0, hpos⟩
    have hAdj_cS : ∀ c : Fin 4, c ≠ cS → R.Adj cS c := by
      intro c hc
      obtain ⟨v, hv⟩ := hα.1 c
      rcases (mem_vertices_iff hH).mp v.2 with ⟨q, hq, hEq⟩ | ⟨i, hEq | hEq⟩
      · obtain ⟨i, hm⟩ := H.exists_edge_of_mem_vertices hH hq
        have hadj : (graph H).induced.Adj ⟨sVert i.1, hsV i⟩ v := by
          rw [Graph.induced_adj, hEq]
          exact (adj_qVert_iff.mpr ⟨i, hm, rfl⟩).symm
        rw [← hS_eq i, ← hv]
        exact ⟨⟨sVert i.1, hsV i⟩, v, hadj, rfl, rfl⟩
      · exfalso
        have : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
        rw [this, hS_eq i] at hv
        exact hc hv.symm
      · have hadj : (graph H).induced.Adj ⟨sVert i.1, hsV i⟩ v := by
          rw [Graph.induced_adj, adj_sVert_iff]
          exact Or.inl hEq
        rw [← hS_eq i, ← hv]
        exact ⟨⟨sVert i.1, hsV i⟩, v, hadj, rfl, rfl⟩
    let dropCS : Fin 4 → Fin 3 := fun c ↦
      if h : c.val < cS.val then ⟨c.val, by have := cS.isLt; omega⟩
      else ⟨(c.val - 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hdrop_inj : ∀ a b : Fin 4, a ≠ cS → b ≠ cS → dropCS a = dropCS b → a = b := by
      intro a b ha hb hEq
      have ha' : a.val ≠ cS.val := fun h ↦ ha (Fin.ext h)
      have hb' : b.val ≠ cS.val := fun h ↦ hb (Fin.ext h)
      have := a.isLt; have := b.isLt; have := cS.isLt
      simp only [dropCS] at hEq
      split_ifs at hEq with h1 h2 h2 <;>
        have hv := congrArg Fin.val hEq <;> dsimp only at hv <;> exact Fin.ext (by omega)
    refine ⟨fun q ↦ if hq : q ∈ H.vertices then dropCS (α ⟨qVert q, hqV q hq⟩) else 0,
      fun e he hmono ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hve := hH.2.1 H.edges[i] (List.getElem_mem hi)
    have hne1 : α ⟨qVert H.edges[i].1, hqV _ hve.1⟩ ≠ cS :=
      (hS_eq ⟨i, hi⟩ ▸ hClaim1 ⟨i, hi⟩ _ hve.1).symm
    have hne2 : α ⟨qVert H.edges[i].2.1, hqV _ hve.2.1⟩ ≠ cS :=
      (hS_eq ⟨i, hi⟩ ▸ hClaim1 ⟨i, hi⟩ _ hve.2.1).symm
    have hne3 : α ⟨qVert H.edges[i].2.2, hqV _ hve.2.2.1⟩ ≠ cS :=
      (hS_eq ⟨i, hi⟩ ▸ hClaim1 ⟨i, hi⟩ _ hve.2.2.1).symm
    simp only [hve.1, hve.2.1, hve.2.2.1, dite_true] at hmono
    have heq12 := hdrop_inj _ _ hne1 hne2 hmono.1
    have heq13 := hdrop_inj _ _ hne1 hne3 hmono.2
    set x := α ⟨qVert H.edges[i].1, hqV _ hve.1⟩
    set y := α ⟨pVert i, hpV ⟨i, hi⟩⟩
    have hex_z : ∃ z : Fin 4, z ≠ cS ∧ z ≠ x ∧ z ≠ y := by
      have hcard : ({cS, x, y} : Finset (Fin 4)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      have hlt : ({cS, x, y} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
        rw [Finset.card_fin]; omega
      obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact ⟨z, hz.1, hz.2.1, hz.2.2⟩
    obtain ⟨z, hzS, hzx, hzy⟩ := hex_z
    have hz_mem : z ∈ α '' (graph H).induced.neighborSet ⟨sVert i, hsV ⟨i, hi⟩⟩ := by
      rw [hR.2, hS_eq ⟨i, hi⟩]
      exact hAdj_cS z hzS
    obtain ⟨w, hw, hαw⟩ := hz_mem
    rw [SimpleGraph.mem_neighborSet, Graph.induced_adj] at hw
    rw [adj_sVert_iff (i := ⟨i, hi⟩)] at hw
    rcases hw with h | h | h | h
    · have : w = ⟨pVert i, hpV ⟨i, hi⟩⟩ := Subtype.ext h
      rw [this] at hαw; exact hzy hαw.symm
    · have : w = ⟨qVert H.edges[i].1, hqV _ hve.1⟩ := Subtype.ext h
      rw [this] at hαw; exact hzx hαw.symm
    · have : w = ⟨qVert H.edges[i].2.1, hqV _ hve.2.1⟩ := Subtype.ext h
      rw [this, ← heq12] at hαw; exact hzx hαw.symm
    · have : w = ⟨qVert H.edges[i].2.2, hqV _ hve.2.2.1⟩ := Subtype.ext h
      rw [this, ← heq13] at hαw; exact hzx hαw.symm
  · -- Forward direction: a hypergraph 3-coloring gives a 4-role coloring (`main.tex:428-430`).
    rintro ⟨β, hβ⟩
    let pColor : ℕ → Fin 3 := fun i ↦
      let e := H.edges[i]?.getD (0, 0, 0)
      if β e.1 ≠ 0 ∧ β e.2.1 ≠ 0 ∧ β e.2.2 ≠ 0 then 0
      else if β e.1 ≠ 1 ∧ β e.2.1 ≠ 1 ∧ β e.2.2 ≠ 1 then 1
      else 2
    let α : {v // v ∈ (graph H).vertices} → Fin 4 := fun v ↦
      if v.1 % 4 = 0 then ⟨(β (v.1 / 4)).val, by have := (β (v.1 / 4)).isLt; omega⟩
      else if v.1 % 4 = 1 then 3
      else ⟨(pColor (v.1 / 4)).val, by have := (pColor (v.1 / 4)).isLt; omega⟩
    let R : RoleGraph (Fin 4) :=
      { Adj := fun x y ↦ (x = 3 ∧ y ≠ 3) ∨ (y = 3 ∧ x ≠ 3)
        symm := fun _ _ h ↦ h.symm }
    have hαq : ∀ (q : ℕ) (hv : qVert q ∈ (graph H).vertices),
        α ⟨qVert q, hv⟩ = ⟨(β q).val, by have := (β q).isLt; omega⟩ := fun q hv ↦ by
      simp [α, qVert]
    have hαs : ∀ (i : ℕ) (hv : sVert i ∈ (graph H).vertices), α ⟨sVert i, hv⟩ = 3 := fun i hv ↦ by
      have hm : sVert i % 4 = 1 := by unfold sVert; omega
      simp [α, hm]
    have hαp : ∀ (i : ℕ) (hv : pVert i ∈ (graph H).vertices),
        α ⟨pVert i, hv⟩ = ⟨(pColor i).val, by have := (pColor i).isLt; omega⟩ := fun i hv ↦ by
      have hm : pVert i % 4 = 2 := by unfold pVert; omega
      have hd : pVert i / 4 = i := by unfold pVert; omega
      simp [α, hm, hd]
    have hhit_s : ∀ (i : Fin H.edges.length) (c : Fin 3),
        β H.edges[i.1].1 = c ∨ β H.edges[i.1].2.1 = c ∨
          β H.edges[i.1].2.2 = c ∨ pColor i.1 = c := by
      intro i c
      have hnm := hβ H.edges[i.1] (List.getElem_mem i.2)
      have hget : H.edges[i.1]?.getD (0, 0, 0) = H.edges[i.1] := by simp [i.2]
      simp only [pColor, hget]
      set b1 := β H.edges[i.1].1
      set b2 := β H.edges[i.1].2.1
      set b3 := β H.edges[i.1].2.2
      have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt; have hc := c.isLt
      have hnotall : ¬(b1.val = b2.val ∧ b1.val = b3.val) :=
        fun ⟨ha, hb⟩ ↦ hnm ⟨Fin.ext ha, Fin.ext hb⟩
      split_ifs with h0 h1'
      · have h01 : b1.val ≠ 0 := fun h ↦ h0.1 (Fin.ext h)
        have h02 : b2.val ≠ 0 := fun h ↦ h0.2.1 (Fin.ext h)
        have h03 : b3.val ≠ 0 := fun h ↦ h0.2.2 (Fin.ext h)
        rcases (by omega : b1.val = c.val ∨ b2.val = c.val ∨ b3.val = c.val ∨ c.val = 0) with
          h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h.symm)))
      · have h11 : b1.val ≠ 1 := fun h ↦ h1'.1 (Fin.ext h)
        have h12 : b2.val ≠ 1 := fun h ↦ h1'.2.1 (Fin.ext h)
        have h13 : b3.val ≠ 1 := fun h ↦ h1'.2.2 (Fin.ext h)
        rcases (by omega : b1.val = c.val ∨ b2.val = c.val ∨ b3.val = c.val ∨ c.val = 1) with
          h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h.symm)))
      · have hhas0 : b1.val = 0 ∨ b2.val = 0 ∨ b3.val = 0 := by
          by_contra h
          push Not at h
          exact h0 ⟨fun e ↦ h.1 (congrArg Fin.val e), fun e ↦ h.2.1 (congrArg Fin.val e),
            fun e ↦ h.2.2 (congrArg Fin.val e)⟩
        have hhas1 : b1.val = 1 ∨ b2.val = 1 ∨ b3.val = 1 := by
          by_contra h
          push Not at h
          exact h1' ⟨fun e ↦ h.1 (congrArg Fin.val e), fun e ↦ h.2.1 (congrArg Fin.val e),
            fun e ↦ h.2.2 (congrArg Fin.val e)⟩
        rcases (by omega : b1.val = c.val ∨ b2.val = c.val ∨ b3.val = c.val ∨ c.val = 2) with
          h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h.symm)))
    have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
    let s₀ : Fin H.edges.length := ⟨0, hpos⟩
    have hve₀ := hH.2.1 H.edges[0] (List.getElem_mem hpos)
    refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
    · by_cases hc : c = 3
      · exact ⟨⟨sVert 0, hsV s₀⟩, by rw [hαs, hc]⟩
      · have hclt : c.val < 3 := by
          have := c.isLt; have : c.val ≠ 3 := fun h ↦ hc (Fin.ext h); omega
        rcases hhit_s s₀ ⟨c.val, hclt⟩ with h | h | h | h
        · exact ⟨⟨qVert H.edges[0].1, hqV _ hve₀.1⟩, Fin.ext (by rw [hαq]; dsimp; rw [h])⟩
        · exact ⟨⟨qVert H.edges[0].2.1, hqV _ hve₀.2.1⟩, Fin.ext (by rw [hαq]; dsimp; rw [h])⟩
        · exact ⟨⟨qVert H.edges[0].2.2, hqV _ hve₀.2.2.1⟩, Fin.ext (by rw [hαq]; dsimp; rw [h])⟩
        · exact ⟨⟨pVert 0, hpV s₀⟩, Fin.ext (by rw [hαp]; dsimp; rw [h])⟩
    · rcases (mem_vertices_iff hH).mp v.2 with ⟨q, hq, hEq⟩ | ⟨i, hEq | hEq⟩
      · have hv : v = ⟨qVert q, hqV q hq⟩ := Subtype.ext hEq
        rw [hv, hαq]
        have hne3 : (⟨(β q).val, by have := (β q).isLt; omega⟩ : Fin 4) ≠ 3 := by
          have := (β q).isLt; exact fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_qVert_iff, RoleGraph.mem_neighborSet]; dsimp only [R]
        constructor
        · rintro ⟨x, ⟨i, -, hx⟩, rfl⟩
          have : x = ⟨sVert i.1, hsV i⟩ := Subtype.ext hx
          rw [this, hαs]; exact Or.inr ⟨rfl, hne3⟩
        · rintro (⟨h3, -⟩ | ⟨rfl, -⟩)
          · exact (hne3 h3).elim
          · obtain ⟨i, hm⟩ := H.exists_edge_of_mem_vertices hH hq
            exact ⟨⟨sVert i.1, hsV i⟩, ⟨i, hm, rfl⟩, hαs i.1 (hsV i)⟩
      · have hv : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
        rw [hv, hαs]
        have hve := hH.2.1 H.edges[i.1] (List.getElem_mem i.2)
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_sVert_iff, RoleGraph.mem_neighborSet]; dsimp only [R]
        constructor
        · rintro ⟨x, hx | hx | hx | hx, rfl⟩
          · have : x = ⟨pVert i.1, hpV i⟩ := Subtype.ext hx
            rw [this, hαp]; have := (pColor i.1).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · have : x = ⟨qVert H.edges[i.1].1, hqV _ hve.1⟩ := Subtype.ext hx
            rw [this, hαq]; have := (β H.edges[i.1].1).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · have : x = ⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩ := Subtype.ext hx
            rw [this, hαq]; have := (β H.edges[i.1].2.1).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
          · have : x = ⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩ := Subtype.ext hx
            rw [this, hαq]; have := (β H.edges[i.1].2.2).isLt
            exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
        · rintro (⟨-, hcne⟩ | ⟨rfl, h33⟩)
          · have hclt : c.val < 3 := by
              have := c.isLt; have : c.val ≠ 3 := fun h ↦ hcne (Fin.ext h); omega
            rcases hhit_s i ⟨c.val, hclt⟩ with h | h | h | h
            · exact ⟨⟨qVert H.edges[i.1].1, hqV _ hve.1⟩, Or.inr (Or.inl rfl),
              Fin.ext (by rw [hαq]; dsimp; rw [h])⟩
            · exact ⟨⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩, Or.inr (Or.inr (Or.inl rfl)),
                Fin.ext (by rw [hαq]; dsimp; rw [h])⟩
            · exact ⟨⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩, Or.inr (Or.inr (Or.inr rfl)),
                Fin.ext (by rw [hαq]; dsimp; rw [h])⟩
            · exact ⟨⟨pVert i.1, hpV i⟩, Or.inl rfl, Fin.ext (by rw [hαp]; dsimp; rw [h])⟩
          · exact (h33 rfl).elim
      · have hv : v = ⟨pVert i.1, hpV i⟩ := Subtype.ext hEq
        rw [hv, hαp]
        have hne3 : (⟨(pColor i.1).val, by have := (pColor i.1).isLt; omega⟩ : Fin 4) ≠ 3 := by
          have := (pColor i.1).isLt
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv; omega
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_pVert_iff, RoleGraph.mem_neighborSet]; dsimp only [R]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : x = ⟨sVert i.1, hsV i⟩ := Subtype.ext hx
          rw [this, hαs]; exact Or.inr ⟨rfl, hne3⟩
        · rintro (⟨h3, -⟩ | ⟨rfl, -⟩)
          · exact (hne3 h3).elim
          · exact ⟨⟨sVert i.1, hsV i⟩, rfl, hαs i.1 (hsV i)⟩

end Lemma32

/-- **Lemma 3.2 (connected version)** (`\label{lem:2}`, `main.tex:411-413`): $4$-role coloring is
`NP`-complete on connected bipartite graphs. -/
theorem ConnectedBipartiteKRoleColoring_four_npComplete :
    NPComplete encGraph (ConnectedBipartiteKRoleColoring 4) := by
  refine ⟨ConnectedBipartiteKRoleColoring.mem_NP 4,
    npHard_of_wellFormed_hypergraph3_reduction Lemma32.graph Lemma32.computableInPolyTime_graph
      fun H hH ↦ ?_⟩
  rw [mem_connectedBipartiteKRoleColoring_iff]
  simp only [Lemma32.graph_connected hH, Lemma32.graph_isBipartite, true_and]
  exact Lemma32.hasKRoleColoring_four_iff hH

/-- **Lemma 3.2** (`\label{lem:2}`, `main.tex:411-413`): $4$-role coloring is `NP`-complete on
bipartite graphs. -/
theorem BipartiteKRoleColoring_four_npComplete :
    NPComplete encGraph (BipartiteKRoleColoring 4) := by
  refine ⟨BipartiteKRoleColoring.mem_NP 4,
    npHard_of_wellFormed_hypergraph3_reduction Lemma32.graph Lemma32.computableInPolyTime_graph
      fun H hH ↦ ?_⟩
  rw [mem_bipartiteKRoleColoring_iff]
  simp only [Lemma32.graph_isBipartite, true_and]
  exact Lemma32.hasKRoleColoring_four_iff hH

end Papers.arxiv_2102_01124
