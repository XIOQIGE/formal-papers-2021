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
public import Papers.arxiv_2102_01124.BipartiteNPCompleteness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2102_01124.MembershipNP

/-!
# Section 3 (Part 2): NP-Completeness of $k$-Role Coloring on Bipartite Graphs ($k \ge 5$ & Main)

Formalization of Lemma 3.3 (`\label{lem:>5rcol}`, `main.tex:480-525`) and Theorem 3.1
(`\label{thm:1}`, `main.tex:371-373`) of Sukanya Pandey and Vibha Sahlot,
*Role Coloring Bipartite Graphs* (`arXiv:2102.01124`):

* **Lemma 3.3** (`\label{lem:>5rcol}`, `main.tex:480-525`): for every fixed $k \ge 5$, $k$-role
  coloring is `NP`-complete on connected bipartite graphs via a reduction from connected
  $3$-uniform hypergraph $2$-coloring attaching a pendant path of length $k - 3$ to each $s \in S$.
* **Theorem 3.1** (`\label{thm:1}`, `main.tex:371-373`): for every fixed $k \ge 3$, $k$-role
  coloring is `NP`-complete on (connected) bipartite graphs.

## Main results

* `Papers.arxiv_2102_01124.ConnectedBipartiteKRoleColoring_ge_five_npComplete` (Lemma 3.3).
* `Papers.arxiv_2102_01124.BipartiteKRoleColoring_ge_five_npComplete`.
* `Papers.arxiv_2102_01124.BipartiteKRoleColoring_npComplete` (Theorem 3.1).
* `Papers.arxiv_2102_01124.ConnectedBipartiteKRoleColoring_npComplete` (Theorem 3.1, connected).
-/

public section

namespace Papers.arxiv_2102_01124

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem poly_cons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} {l : γ → List α} (ha : ComputableInPolyTime a encIn encA)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x ↦ a x :: l x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (ha.prod hl)

private theorem poly_flatMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f encA (encList encB)) :
    ComputableInPolyTime (fun l : List α ↦ l.flatMap f) (encList encA) (encList encB) :=
  flatMapWithInput id' (hf.comp (snd (encList encA) encA))

/-! ### Lemma 3.3 (`\label{lem:>5rcol}`, `main.tex:480-525`): $k$-role coloring for $k \ge 5$ -/

namespace Lemma33

/-- Label for the `j`-th vertex (`0 ≤ j < m`, with `m = k - 3`) of the pendant path attached to
hyperedge index `i`, where `j = 0` is the pendant leaf `p^s_1` and `j = m - 1` is adjacent to
`sVert i` (`main.tex:486`). -/
@[expose] def pPathVert (m i j : ℕ) : ℕ := 4 * (m * i + j) + 2

/-- Edges of the pendant path of length `m` (`m ≥ 2`) attached to hyperedge index `i`. -/
@[expose] def pendantPathEdges (m i : ℕ) : List (ℕ × ℕ) :=
  (pPathVert m i (m - 1), sVert i) ::
    (List.range (m - 1)).map fun j ↦ (pPathVert m i j, pPathVert m i (j + 1))

/-- Edge list of the Lemma 3.3 reduction graph `G''` for fixed `k` (`m = k - 3`,
`main.tex:486`). -/
@[expose] def edges (k : ℕ) (H : Hypergraph3) : List (ℕ × ℕ) :=
  incEdges H ++ H.edges.zipIdx.flatMap fun p ↦ pendantPathEdges (k - 3) p.2

/-- The Lemma 3.3 reduction graph `G''` for fixed `k` (`main.tex:486`). -/
@[expose] def graph (k : ℕ) (H : Hypergraph3) : Graph :=
  ⟨(edges k H).flatMap fun e ↦ [e.1, e.2], edges k H⟩

private theorem computableInPolyTime_graph (k : ℕ) :
    ComputableInPolyTime (graph k) encHypergraph3 encGraph := by
  let m := k - 3
  let encP := encPair (encPair encNat (encPair encNat encNat)) encUnary
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.2) encP encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ sVert p.2) encP encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 4) hi) (const 1))
  have hplast : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ pPathVert m p.2 (m - 1))
      encP encNat := by
    unfold pPathVert
    exact unary_to_binary.comp
      (unary_add' (unary_mul' (const 4) (unary_add' (unary_mul' (const m) hi) (const (m - 1))))
        (const 2))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦ (pPathVert m q.1.2 q.2, pPathVert m q.1.2 (q.2 + 1)))
      (encPair encP encUnary) (encPair encNat encNat) := by
    have hi' : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
        (encPair encP encUnary) encUnary := by fun_prop
    have hj : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair encP encUnary) encUnary := by fun_prop
    have h1 : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦ pPathVert m q.1.2 q.2)
        (encPair encP encUnary) encNat := by
      unfold pPathVert
      exact unary_to_binary.comp
        (unary_add' (unary_mul' (const 4) (unary_add' (unary_mul' (const m) hi') hj)) (const 2))
    have h2 : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦ pPathVert m q.1.2 (q.2 + 1))
        (encPair encP encUnary) encNat := by
      unfold pPathVert
      exact unary_to_binary.comp
        (unary_add' (unary_mul' (const 4)
          (unary_add' (unary_mul' (const m) hi') (unary_add' hj (const 1)))) (const 2))
    exact h1.prod h2
  have hpath : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ pendantPathEdges m p.2)
      encP (encList (encPair encNat encNat)) := by
    unfold pendantPathEdges
    exact poly_cons (hplast.prod hs)
      (mapWithInput (encA := encUnary) (const (List.range (m - 1))) hstep)
  have hzip : ComputableInPolyTime (fun H : Hypergraph3 ↦ H.edges.zipIdx)
      encHypergraph3 (encList encP) :=
    (zipIdx (enc := encPair encNat (encPair encNat encNat))).comp
      computableInPolyTime_hypergraph3_edges
  have hE : ComputableInPolyTime (edges k) encHypergraph3 (encList (encPair encNat encNat)) := by
    unfold edges
    exact (listAppend (encPair encNat encNat)).comp
      (computableInPolyTime_incEdges.prod ((poly_flatMap hpath).comp hzip))
  exact computableInPolyTime_graphOfEdges hE

private theorem pPathVert_inj {m i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < m) (hj₂ : j₂ < m)
    (h : pPathVert m i₁ j₁ = pPathVert m i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm : 0 < m := by omega
  have hEq : m * i₁ + j₁ = m * i₂ + j₂ := by unfold pPathVert at h; omega
  have hdiv : (m * i₁ + j₁) / m = (m * i₂ + j₂) / m := congrArg (· / m) hEq
  have hmod : (m * i₁ + j₁) % m = (m * i₂ + j₂) % m := congrArg (· % m) hEq
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
  exact ⟨by omega, hmod⟩

private theorem mem_edges_iff {k : ℕ} {H : Hypergraph3} {e : ℕ × ℕ} :
    e ∈ edges k H ↔
      e ∈ incEdges H ∨
      ∃ i : Fin H.edges.length,
        e = (pPathVert (k - 3) i.1 (k - 3 - 1), sVert i.1) ∨
        ∃ j < k - 3 - 1, e = (pPathVert (k - 3) i.1 j, pPathVert (k - 3) i.1 (j + 1)) := by
  simp only [edges, pendantPathEdges, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨⟨t, i⟩, hmem, hEq | ⟨j, hj, rfl⟩⟩)
    · exact Or.inl h
    · obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
      exact Or.inr ⟨⟨i, hi⟩, Or.inl hEq⟩
    · obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
      exact Or.inr ⟨⟨i, hi⟩, Or.inr ⟨j, hj, rfl⟩⟩
  · rintro (h | ⟨i, rfl | ⟨j, hj, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(H.edges[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
        Or.inl rfl⟩
    · exact Or.inr ⟨(H.edges[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
        Or.inr ⟨j, hj, rfl⟩⟩

private theorem mem_vertices_iff {k : ℕ} (hk : 5 ≤ k) {H : Hypergraph3} (hH : H.WellFormed)
    {v : ℕ} :
    v ∈ (graph k H).vertices ↔
      (∃ q ∈ H.vertices, v = qVert q) ∨
      (∃ i : Fin H.edges.length, v = sVert i.1) ∨
      ∃ i : Fin H.edges.length, ∃ j < k - 3, v = pPathVert (k - 3) i.1 j := by
  simp only [graph, List.mem_flatMap, mem_edges_iff, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he | ⟨i, rfl | ⟨j, hj, rfl⟩⟩, rfl | rfl⟩
    · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
        have hv := hH.2.1 H.edges[i] (List.getElem_mem hi)
      · exact Or.inl ⟨_, hv.1, congrArg Prod.fst hEq⟩
      · exact Or.inl ⟨_, hv.2.1, congrArg Prod.fst hEq⟩
      · exact Or.inl ⟨_, hv.2.2.1, congrArg Prod.fst hEq⟩
    · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
        exact Or.inr (Or.inl ⟨⟨i, hi⟩, congrArg Prod.snd hEq⟩)
    · exact Or.inr (Or.inr ⟨i, k - 3 - 1, by omega, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j + 1, by omega, rfl⟩)
  · rintro (⟨q, hq, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hj, rfl⟩)
    · obtain ⟨i, hm⟩ := H.exists_edge_of_mem_vertices hH hq
      refine ⟨(qVert q, sVert i.1), Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, ?_⟩), Or.inl rfl⟩
      rcases hm with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]))
    · exact ⟨(pPathVert (k - 3) i.1 (k - 3 - 1), sVert i.1), Or.inr ⟨i, Or.inl rfl⟩, Or.inr rfl⟩
    · by_cases hlast : j = k - 3 - 1
      · subst hlast
        exact ⟨(pPathVert (k - 3) i.1 (k - 3 - 1), sVert i.1), Or.inr ⟨i, Or.inl rfl⟩, Or.inl rfl⟩
      · exact ⟨(pPathVert (k - 3) i.1 j, pPathVert (k - 3) i.1 (j + 1)),
          Or.inr ⟨i, Or.inr ⟨j, by omega, rfl⟩⟩, Or.inl rfl⟩

private theorem graph_isBipartite {k : ℕ} (hk : 5 ≤ k) {H : Hypergraph3} :
    (graph k H).induced.IsBipartite := by
  let m := k - 3
  let col : {v // v ∈ (graph k H).vertices} → Fin 2 := fun v ↦
    if v.1 % 4 = 0 then 0
    else if v.1 % 4 = 1 then 1
    else ⟨(m - 1 - (v.1 / 4) % m) % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  have hcol : ∀ e ∈ edges k H,
      (if e.1 % 4 = 0 then (0 : Fin 2)
        else if e.1 % 4 = 1 then 1
        else ⟨(m - 1 - (e.1 / 4) % m) % 2, Nat.mod_lt _ (by omega)⟩) ≠
      (if e.2 % 4 = 0 then (0 : Fin 2)
        else if e.2 % 4 = 1 then 1
        else ⟨(m - 1 - (e.2 / 4) % m) % 2, Nat.mod_lt _ (by omega)⟩) := by
    intro e he
    rcases mem_edges_iff.mp he with he | ⟨i, rfl | ⟨j, hj, rfl⟩⟩
    · obtain ⟨j, hj, rfl | rfl | rfl⟩ := mem_incEdges_iff.mp he <;>
        simp [qVert_mod_four, sVert_mod_four]
    · have hm4 : pPathVert m i (m - 1) % 4 = 2 := by unfold pPathVert; omega
      have hd4 : pPathVert m i (m - 1) / 4 = m * i + (m - 1) := by unfold pPathVert; omega
      have hmod : (m * i + (m - 1)) % m = m - 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hs4 : sVert i.1 % 4 = 1 := sVert_mod_four i.1
      simp [m, hm4, hd4, hmod, hs4]
    · have hm1 : pPathVert m i j % 4 = 2 := by unfold pPathVert; omega
      have hd1 : pPathVert m i j / 4 = m * i + j := by unfold pPathVert; omega
      have hmod1 : (m * i + j) % m = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hm2 : pPathVert m i (j + 1) % 4 = 2 := by unfold pPathVert; omega
      have hd2 : pPathVert m i (j + 1) / 4 = m * i + (j + 1) := by unfold pPathVert; omega
      have hmod2 : (m * i + (j + 1)) % m = j + 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [m, hm1, hd1, hmod1, hm2, hd2, hmod2, OfNat.ofNat_ne_zero, ↓reduceIte,
        Nat.reduceEqDiff, ne_eq, Fin.ext_iff]
      omega
  rcases huv.2 with h | h
  · exact hcol (u.1, v.1) h
  · exact (hcol (v.1, u.1) h).symm

private theorem graph_connected {k : ℕ} (hk : 5 ≤ k) {H : Hypergraph3} (hH : H.WellFormed) :
    (graph k H).induced.Connected := by
  let m := k - 3
  have hqV : ∀ q ∈ H.vertices, qVert q ∈ (graph k H).vertices := fun q hq ↦
    (mem_vertices_iff hk hH).mpr (Or.inl ⟨q, hq, rfl⟩)
  have hsV : ∀ i : Fin H.edges.length, sVert i.1 ∈ (graph k H).vertices := fun i ↦
    (mem_vertices_iff hk hH).mpr (Or.inr (Or.inl ⟨i, rfl⟩))
  have hpV : ∀ (i : Fin H.edges.length) (j : ℕ) (hj : j < m),
      pPathVert m i.1 j ∈ (graph k H).vertices := fun i j hj ↦
    (mem_vertices_iff hk hH).mpr (Or.inr (Or.inr ⟨i, j, hj, rfl⟩))
  have hinc := incidence_reachable_to_graph hH
    (fun e he ↦ mem_edges_iff.mpr (Or.inl he)) hqV hsV
  have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
  let root : {v // v ∈ (graph k H).vertices} := ⟨sVert 0, hsV ⟨0, hpos⟩⟩
  have hp_reach : ∀ (i : Fin H.edges.length) (d : ℕ) (j : ℕ) (hj : j < m),
      m - 1 - j = d →
        (graph k H).induced.Reachable ⟨pPathVert m i.1 j, hpV i j hj⟩ ⟨sVert i.1, hsV i⟩ := by
    intro i d
    induction d with
    | zero =>
      intro j hj hd
      have hjlast : j = m - 1 := by omega
      subst hjlast
      refine SimpleGraph.Adj.reachable ?_
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      refine ⟨fun hEq ↦ ?_, Or.inl (mem_edges_iff.mpr (Or.inr ⟨i, Or.inl rfl⟩))⟩
      dsimp only at hEq
      have h1 : pPathVert m i.1 (m - 1) % 4 = 2 := by unfold pPathVert; omega
      have h2 := sVert_mod_four i.1
      omega
    | succ d ih =>
      intro j hj hd
      have hj1 : j + 1 < m := by omega
      have hstep : (graph k H).induced.Adj ⟨pPathVert m i.1 j, hpV i j hj⟩
          ⟨pPathVert m i.1 (j + 1), hpV i (j + 1) hj1⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨by dsimp [pPathVert]; omega,
          Or.inl (mem_edges_iff.mpr (Or.inr ⟨i, Or.inr ⟨j, by omega, rfl⟩⟩))⟩
      exact hstep.reachable.trans (ih (j + 1) hj1 (by omega))
  have hreach : ∀ v : {v // v ∈ (graph k H).vertices}, (graph k H).induced.Reachable v root := by
    intro v
    rcases (mem_vertices_iff hk hH).mp v.2 with ⟨q, hq, hEq⟩ | ⟨i, hEq⟩ | ⟨i, j, hj, hEq⟩
    · have : v = ⟨qVert q, hqV q hq⟩ := Subtype.ext hEq
      rw [this]; exact hinc (Sum.inl ⟨q, hq⟩) (Sum.inr ⟨0, hpos⟩)
    · have : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
      rw [this]; exact hinc (Sum.inr i) (Sum.inr ⟨0, hpos⟩)
    · have : v = ⟨pPathVert m i.1 j, hpV i j hj⟩ := Subtype.ext hEq
      rw [this]
      exact (hp_reach i (m - 1 - j) j hj rfl).trans (hinc (Sum.inr i) (Sum.inr ⟨0, hpos⟩))
  exact { preconnected := fun u v ↦ (hreach u).trans (hreach v).symm, nonempty := ⟨root⟩ }

private theorem pPathVert_mod_four (m i j : ℕ) : pPathVert m i j % 4 = 2 := by
  unfold pPathVert; omega

private theorem qVert_ne_pPathVert (q m i j : ℕ) : qVert q ≠ pPathVert m i j := by
  intro h; have h1 := qVert_mod_four q; have h2 := pPathVert_mod_four m i j; omega

private theorem sVert_ne_pPathVert (s m i j : ℕ) : sVert s ≠ pPathVert m i j := by
  intro h; have h1 := sVert_mod_four s; have h2 := pPathVert_mod_four m i j; omega

private theorem adj_qVert_iff {k : ℕ} {H : Hypergraph3} {q v : ℕ} :
    (graph k H).toSimpleGraph.Adj (qVert q) v ↔
      ∃ i : Fin H.edges.length, Hypergraph3.memEdge q H.edges[i.1] ∧ v = sVert i.1 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨i, hEq | ⟨j, -, hEq⟩⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he
        · exact ⟨⟨i, hi⟩, Or.inl (qVert_injective (congrArg Prod.fst hEq)), congrArg Prod.snd hEq⟩
        · exact ⟨⟨i, hi⟩, Or.inr (Or.inl (qVert_injective (congrArg Prod.fst hEq))),
            congrArg Prod.snd hEq⟩
        · exact ⟨⟨i, hi⟩, Or.inr (Or.inr (qVert_injective (congrArg Prod.fst hEq))),
            congrArg Prod.snd hEq⟩
      · exact (qVert_ne_pPathVert _ _ _ _ (congrArg Prod.fst hEq)).elim
      · exact (qVert_ne_pPathVert _ _ _ _ (congrArg Prod.fst hEq)).elim
    · rcases mem_edges_iff.mp h with he | ⟨i, hEq | ⟨j, -, hEq⟩⟩
      · obtain ⟨i, hi, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          exact (qVert_ne_sVert _ _ (congrArg Prod.snd hEq)).elim
      · exact (qVert_ne_sVert _ _ (congrArg Prod.snd hEq)).elim
      · exact (qVert_ne_pPathVert _ _ _ _ (congrArg Prod.snd hEq)).elim
  · rintro ⟨i, hm, rfl⟩
    refine ⟨qVert_ne_sVert q i.1, Or.inl (mem_edges_iff.mpr (Or.inl (mem_incEdges_iff.mpr
      ⟨i.1, i.2, ?_⟩)))⟩
    rcases hm with h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h]))

private theorem adj_sVert_iff {k : ℕ} {H : Hypergraph3} {i : Fin H.edges.length} {v : ℕ} :
    (graph k H).toSimpleGraph.Adj (sVert i.1) v ↔
      v = pPathVert (k - 3) i.1 (k - 3 - 1) ∨
      v = qVert H.edges[i.1].1 ∨ v = qVert H.edges[i.1].2.1 ∨ v = qVert H.edges[i.1].2.2 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq | ⟨r, -, hEq⟩⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          exact (qVert_ne_sVert _ _ (congrArg Prod.fst hEq).symm).elim
      · exact (sVert_ne_pPathVert _ _ _ _ (congrArg Prod.fst hEq)).elim
      · exact (sVert_ne_pPathVert _ _ _ _ (congrArg Prod.fst hEq)).elim
    · rcases mem_edges_iff.mp h with he | ⟨j, hEq | ⟨r, -, hEq⟩⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he
        · have hij : j = i.1 := (sVert_injective (congrArg Prod.snd hEq)).symm
          subst hij; exact Or.inr (Or.inl (congrArg Prod.fst hEq))
        · have hij : j = i.1 := (sVert_injective (congrArg Prod.snd hEq)).symm
          subst hij; exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst hEq)))
        · have hij : j = i.1 := (sVert_injective (congrArg Prod.snd hEq)).symm
          subst hij; exact Or.inr (Or.inr (Or.inr (congrArg Prod.fst hEq)))
      · have hij : j.1 = i.1 := (sVert_injective (congrArg Prod.snd hEq)).symm
        exact Or.inl (by simpa [hij] using congrArg Prod.fst hEq)
      · exact (sVert_ne_pPathVert _ _ _ _ (congrArg Prod.snd hEq)).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨sVert_ne_pPathVert _ _ _ _, Or.inr (mem_edges_iff.mpr (Or.inr ⟨i, Or.inl rfl⟩))⟩
    · exact ⟨(qVert_ne_sVert _ _).symm, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inl rfl⟩)))⟩
    · exact ⟨(qVert_ne_sVert _ _).symm, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inr (Or.inl rfl)⟩)))⟩
    · exact ⟨(qVert_ne_sVert _ _).symm, Or.inr (mem_edges_iff.mpr
        (Or.inl (mem_incEdges_iff.mpr ⟨i.1, i.2, Or.inr (Or.inr rfl)⟩)))⟩

private theorem adj_pPathVert_zero_iff {k : ℕ} (hk : 5 ≤ k) {H : Hypergraph3}
    {i : Fin H.edges.length} {v : ℕ} :
    (graph k H).toSimpleGraph.Adj (pPathVert (k - 3) i.1 0) v ↔
      v = pPathVert (k - 3) i.1 1 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨i', hEq | ⟨j, hj, hEq⟩⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          exact (qVert_ne_pPathVert _ _ _ _ (congrArg Prod.fst hEq).symm).elim
      · have ⟨_, h0⟩ := pPathVert_inj (by omega) (by omega) (congrArg Prod.fst hEq)
        omega
      · have ⟨hi', hj'⟩ := pPathVert_inj (by omega) (by omega) (congrArg Prod.fst hEq)
        simpa [← hi', ← hj'] using congrArg Prod.snd hEq
    · rcases mem_edges_iff.mp h with he | ⟨i', hEq | ⟨j, hj, hEq⟩⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          exact (sVert_ne_pPathVert _ _ _ _ (congrArg Prod.snd hEq).symm).elim
      · exact (sVert_ne_pPathVert _ _ _ _ (congrArg Prod.snd hEq).symm).elim
      · have ⟨_, h0⟩ := pPathVert_inj (by omega) (by omega) (congrArg Prod.snd hEq)
        omega
  · rintro rfl
    exact ⟨by unfold pPathVert; omega,
      Or.inl (mem_edges_iff.mpr (Or.inr ⟨i, Or.inr ⟨0, by omega, rfl⟩⟩))⟩

private theorem adj_pPathVert_mid_iff {k : ℕ} (hk : 5 ≤ k) {H : Hypergraph3}
    {i : Fin H.edges.length} {j v : ℕ} (hj0 : 0 < j) (hjm : j < k - 3) :
    (graph k H).toSimpleGraph.Adj (pPathVert (k - 3) i.1 j) v ↔
      v = pPathVert (k - 3) i.1 (j - 1) ∨
      v = if j + 1 < k - 3 then pPathVert (k - 3) i.1 (j + 1) else sVert i.1 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases mem_edges_iff.mp h with he | ⟨i', hEq | ⟨r, hr, hEq⟩⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          exact (qVert_ne_pPathVert _ _ _ _ (congrArg Prod.fst hEq).symm).elim
      · have ⟨hi', hj'⟩ := pPathVert_inj hjm (by omega) (congrArg Prod.fst hEq)
        have hnot : ¬(j + 1 < k - 3) := by omega
        exact Or.inr (by rw [ite_eq_right hnot]; simpa [← hi'] using congrArg Prod.snd hEq)
      · have ⟨hi', hj'⟩ := pPathVert_inj hjm (by omega) (congrArg Prod.fst hEq)
        have hlt : j + 1 < k - 3 := by omega
        exact Or.inr (by rw [ite_eq_left hlt]; simpa [← hi', ← hj'] using congrArg Prod.snd hEq)
    · rcases mem_edges_iff.mp h with he | ⟨i', hEq | ⟨r, hr, hEq⟩⟩
      · obtain ⟨j, hj, hEq | hEq | hEq⟩ := mem_incEdges_iff.mp he <;>
          exact (sVert_ne_pPathVert _ _ _ _ (congrArg Prod.snd hEq).symm).elim
      · exact (sVert_ne_pPathVert _ _ _ _ (congrArg Prod.snd hEq).symm).elim
      · have ⟨hi', hj'⟩ := pPathVert_inj hjm (by omega) (congrArg Prod.snd hEq)
        have hr' : r = j - 1 := by omega
        exact Or.inl (by simpa [← hi', hr'] using congrArg Prod.fst hEq)
  · rintro (rfl | rfl)
    · have h1 : j - 1 + 1 = j := by omega
      exact ⟨by unfold pPathVert; omega,
        Or.inr (mem_edges_iff.mpr (Or.inr ⟨i, Or.inr ⟨j - 1, by omega, by rw [h1]⟩⟩))⟩
    · split_ifs with hlt
      · exact ⟨by dsimp [pPathVert]; omega,
          Or.inl (mem_edges_iff.mpr (Or.inr ⟨i, Or.inr ⟨j, by omega, rfl⟩⟩))⟩
      · have hlast : j = k - 3 - 1 := by omega
        exact ⟨(sVert_ne_pPathVert _ _ _ _).symm,
          Or.inl (mem_edges_iff.mpr (Or.inr ⟨i, Or.inl (by rw [hlast])⟩))⟩

/-- **Lemma 3.3 reduction equivalence** (`main.tex:497-525`): for every fixed `k ≥ 5` and every
well-formed connected $3$-uniform hypergraph `H`, `Lemma33.graph k H` admits a $k$-role coloring
iff `H` is $2$-colorable. -/
theorem hasKRoleColoring_ge_five_iff {k : ℕ} (hk : 5 ≤ k) {H : Hypergraph3} (hH : H.WellFormed) :
    HasKRoleColoring (graph k H).induced k ↔ H.IsKColorable 2 := by
  classical
  have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  set m := k - 3 with hm_def
  have hm2 : 2 ≤ m := by omega
  have hqV : ∀ q ∈ H.vertices, qVert q ∈ (graph k H).vertices := fun q hq ↦
    (mem_vertices_iff hk hH).mpr (Or.inl ⟨q, hq, rfl⟩)
  have hsV : ∀ i : Fin H.edges.length, sVert i.1 ∈ (graph k H).vertices := fun i ↦
    (mem_vertices_iff hk hH).mpr (Or.inr (Or.inl ⟨i, rfl⟩))
  have hpV : ∀ (i : Fin H.edges.length) (j : ℕ) (hj : j < m),
      pPathVert m i.1 j ∈ (graph k H).vertices := fun i j hj ↦
    (mem_vertices_iff hk hH).mpr (Or.inr (Or.inr ⟨i, j, hj, rfl⟩))
  constructor
  · rintro ⟨α, hα⟩
    let R := inducedRoleGraph (graph k H).induced α
    have hR : IsRRoleColoring (graph k H).induced R α := hα.isRRoleColoring_inducedRoleGraph
    have hRconn : R.Connected := hα.connected_inducedRoleGraph (graph_connected hk hH)
    -- Step 1: For every `i`, the tail `(p^s_0, ..., p^s_{m-1}, s)` has `m + 1` distinct colors
    -- forming a degree-1,2,...,2 induced tail in `R`.
    let pCol (i : Fin H.edges.length) (j : ℕ) : Fin k :=
      if hj : j < m then α ⟨pPathVert m i.1 j, hpV i j hj⟩ else α ⟨sVert i.1, hsV i⟩
    have hN0 : ∀ i, R.neighborSet (pCol i 0) = {pCol i 1} := by
      intro i
      have h0 : 0 < m := by omega
      have h1 : 1 < m := by omega
      simp only [pCol, h0, h1, dite_true]
      apply hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton
      ext x
      simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_pPathVert_zero_iff hk,
        Set.mem_singleton_iff, Subtype.ext_iff, hm_def]
    have hNmid : ∀ i j, 0 < j → j < m →
      R.neighborSet (pCol i j) = {pCol i (j - 1), pCol i (j + 1)} := by
      intro i j hj0 hjm
      have hjm1 : j - 1 < m := by omega
      by_cases hlt : j + 1 < m
      · simp only [pCol, hjm, hjm1, hlt, dite_true]
        apply hR.neighborSet_eq_pair_of_neighborSet_eq_pair
        ext x
        simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_pPathVert_mid_iff hk hj0 hjm, Set.mem_insert_iff, Set.mem_singleton_iff,
          Subtype.ext_iff, hm_def]
        simp [← hm_def, hlt]
      · simp only [pCol, hjm, hjm1, hlt, dite_true, dite_false]
        apply hR.neighborSet_eq_pair_of_neighborSet_eq_pair
        ext x
        simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_pPathVert_mid_iff hk hj0 hjm, Set.mem_insert_iff, Set.mem_singleton_iff,
          Subtype.ext_iff, hm_def]
        simp [← hm_def, hlt]
    have htail : ∀ i : Fin H.edges.length, ∀ r ≤ m,
        ∀ a ≤ r, ∀ b ≤ r, pCol i a = pCol i b → a = b := by
      intro i r hr
      induction r with
      | zero => intro a ha b hb _; omega
      | succ r ih =>
        have hinj_r := ih (by omega)
        have hnew : ∀ t ≤ r, pCol i (r + 1) ≠ pCol i t := by
          intro t ht hEq
          by_cases hr0 : r = 0
          · subst hr0
            have ht0 : t = 0 := by omega
            subst ht0
            exact R.ne_of_neighborSet_eq_singleton hRconn (hN0 i) hEq.symm
          · have hrm : r < m := by omega
            by_cases hcase : t = r ∨ t = r - 1
            · -- `{pCol i 0, ..., pCol i r}` of size `r + 1 ≤ m = k - 3 < k` is closed in `R`!
              let S : Set (Fin k) := {c | ∃ u ≤ r, pCol i u = c}
              have hclosed : ∀ c ∈ S, ∀ d, R.Adj c d → d ∈ S := by
                rintro c ⟨u, hu, rfl⟩ d hcd
                have hd : d ∈ R.neighborSet (pCol i u) := hcd
                by_cases hu0 : u = 0
                · subst hu0
                  rw [hN0 i, Set.mem_singleton_iff] at hd
                  exact ⟨1, by omega, hd.symm⟩
                · rw [hNmid i u (by omega) (by omega)] at hd
                  rcases hd with rfl | rfl
                  · exact ⟨u - 1, by omega, rfl⟩
                  · by_cases hur : u = r
                    · subst hur
                      rcases hcase with rfl | rfl <;> exact ⟨_, by omega, hEq.symm⟩
                    · exact ⟨u + 1, by omega, rfl⟩
              have huniv := R.eq_univ_of_closed_of_connected (S := S) hRconn
                ⟨pCol i 0, 0, by omega, rfl⟩ hclosed
              have hle : ((Finset.range (r + 1)).image (pCol i)).card ≤ r + 1 :=
                Finset.card_image_le.trans (by simp)
              have heq_univ : (Finset.range (r + 1)).image (pCol i) = Finset.univ := by
                ext z
                simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
                have hz : z ∈ S := huniv ▸ Set.mem_univ z
                obtain ⟨u, hu, rfl⟩ := hz
                exact ⟨u, by omega, rfl⟩
              rw [heq_univ, Finset.card_fin] at hle
              omega
            · -- `t ≤ r - 2`: `pCol i r ∈ N_R(pCol i (r + 1)) = N_R(pCol i t)`,
              -- which is `⊆ {pCol i (t-1), pCol i (t+1)}`.
              have htr : t + 2 ≤ r := by omega
              have hmem : pCol i r ∈ R.neighborSet (pCol i t) := by
                rw [← hEq]
                exact R.symm (by change pCol i (r + 1) ∈ R.neighborSet (pCol i r)
                                 rw [hNmid i r (by omega) hrm]; exact Or.inr rfl)
              by_cases ht0 : t = 0
              · subst ht0
                rw [hN0 i, Set.mem_singleton_iff] at hmem
                have := hinj_r r le_rfl 1 (by omega) hmem
                omega
              · rw [hNmid i t (by omega) (by omega)] at hmem
                rcases hmem with hmem | hmem
                · have := hinj_r r le_rfl (t - 1) (by omega) hmem; omega
                · have := hinj_r r le_rfl (t + 1) (by omega) hmem; omega
        intro a ha b hb hEq
        by_cases ha' : a ≤ r <;> by_cases hb' : b ≤ r
        · exact hinj_r a ha' b hb' hEq
        · have hbr : b = r + 1 := by omega
          subst hbr; exact (hnew a ha' hEq.symm).elim
        · have har : a = r + 1 := by omega
          subst har; exact (hnew b hb' hEq).elim
        · omega
    -- Step 2: Fix `s₀ = 0`, set `c j := pCol s₀ j`, and extract the two remaining colors `x ≠ y`.
    have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
    let s₀ : Fin H.edges.length := ⟨0, hpos⟩
    let c : ℕ → Fin k := pCol s₀
    have hc_inj : ∀ a ≤ m, ∀ b ≤ m, c a = c b → a = b := htail s₀ m le_rfl
    let T : Finset (Fin k) := (Finset.range (m + 1)).image c
    have hTcard : T.card = m + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hEq
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact hc_inj a (by omega) b (by omega) hEq
    have hcompl_card : (Finset.univ \ T).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
      omega
    obtain ⟨x, y, hxy, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl_card
    have hx_notT : x ∉ T := by
      have : x ∈ Finset.univ \ T := hcompl_eq ▸ Finset.mem_insert_self x {y}
      exact (Finset.mem_sdiff.mp this).2
    have hy_notT : y ∉ T := by
      have : y ∈ Finset.univ \ T :=
        hcompl_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact (Finset.mem_sdiff.mp this).2
    have hcover : ∀ z : Fin k, z = x ∨ z = y ∨ ∃ j ≤ m, c j = z := by
      intro z
      by_cases hz : z ∈ T
      · simp only [T, Finset.mem_image, Finset.mem_range] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
      · have : z ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
        rw [hcompl_eq, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    have hnot_xy : ∀ j ≤ m, c j ≠ x ∧ c j ≠ y := fun j hj ↦
      ⟨fun h ↦ hx_notT (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩),
       fun h ↦ hy_notT (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)⟩
    -- No vertex `c j` (`j < m`) is adjacent to `x` or `y`, and `c m` has a neighbor in `{x, y}`.
    have hNoXY : ∀ j < m, ∀ w, w = x ∨ w = y → ¬R.Adj (c j) w := by
      intro j hj w hw hAdj
      have hmem : w ∈ R.neighborSet (c j) := hAdj
      by_cases hj0 : j = 0
      · subst hj0
        rw [hN0 s₀, Set.mem_singleton_iff] at hmem
        rcases hw with rfl | rfl
        · exact (hnot_xy 1 (by omega)).1 hmem.symm
        · exact (hnot_xy 1 (by omega)).2 hmem.symm
      · rw [hNmid s₀ j (by omega) hj] at hmem
        rcases hmem with rfl | rfl <;> rcases hw with rfl | rfl
        · exact (hnot_xy (j - 1) (by omega)).1 rfl
        · exact (hnot_xy (j - 1) (by omega)).2 rfl
        · exact (hnot_xy (j + 1) (by omega)).1 rfl
        · exact (hnot_xy (j + 1) (by omega)).2 rfl
    have hcm_out : R.Adj (c m) x ∨ R.Adj (c m) y := by
      obtain ⟨u, hu, w, hw, huw⟩ := R.exists_adj_outside_of_connected hRconn
        ⟨c 0, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)⟩
        ⟨x, Finset.mem_coe.not.mpr hx_notT⟩
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hu hw
      obtain ⟨j, hj, rfl⟩ := hu
      have hw_xy : w = x ∨ w = y := by
        rcases hcover w with rfl | rfl | ⟨t, ht, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hw ⟨t, by omega, rfl⟩).elim
      by_cases hjm : j < m
      · exact (hNoXY j hjm w hw_xy huw).elim
      · have hjeq : j = m := by omega
        subst hjeq
        rcases hw_xy with rfl | rfl
        · exact Or.inl huw
        · exact Or.inr huw
    -- Step 3: Prove every pendant leaf `pCol i 0` equals `c 0`.
    have hleaf_eq : ∀ i : Fin H.edges.length, pCol i 0 = c 0 := by
      intro i
      by_contra hne0
      let d := pCol i
      have hd_inj : ∀ a ≤ m, ∀ b ≤ m, d a = d b → a = b := htail i m le_rfl
      -- `d 0` has singleton neighborhood `{d 1}`, so `d 0 ∉ {c 1, ..., c m}`.
      have hd0_xy : d 0 = x ∨ d 0 = y := by
        rcases hcover (d 0) with h | h | ⟨j, hj, hEq⟩
        · exact Or.inl h
        · exact Or.inr h
        · exfalso
          by_cases hj0 : j = 0
          · subst hj0; exact hne0 hEq.symm
          · by_cases hjm : j < m
            · have hS : R.neighborSet (d 0) = {d 1} := hN0 i
              rw [← hEq, hNmid s₀ j (by omega) hjm] at hS
              have h1 : c (j - 1) = d 1 := by
                have : c (j - 1) ∈ ({c (j - 1), c (j + 1)} : Set (Fin k)) := Or.inl rfl
                rwa [hS, Set.mem_singleton_iff] at this
              have h2 : c (j + 1) = d 1 := by
                have : c (j + 1) ∈ ({c (j - 1), c (j + 1)} : Set (Fin k)) := Or.inr rfl
                rwa [hS, Set.mem_singleton_iff] at this
              have := hc_inj (j - 1) (by omega) (j + 1) (by omega) (h1.trans h2.symm)
              omega
            · have hjeq : j = m := by omega
              subst hjeq
              have hS : R.neighborSet (d 0) = {d 1} := hN0 i
              rw [← hEq] at hS
              have hcm1 : c (m - 1) = d 1 := by
                have : c (m - 1) ∈ R.neighborSet (c m) := R.symm (by
                  change c m ∈ R.neighborSet (c (m - 1))
                  rw [hNmid s₀ (m - 1) (by omega) (by omega)]
                  have : m - 1 + 1 = m := by omega
                  rw [this]; exact Or.inr rfl)
                rwa [hS, Set.mem_singleton_iff] at this
              rcases hcm_out with h | h
              · have hx1 : x = d 1 := by rwa [← Set.mem_singleton_iff, ← hS]
                exact (hnot_xy (m - 1) (by omega)).1 (hcm1.trans hx1.symm)
              · have hy1 : y = d 1 := by rwa [← Set.mem_singleton_iff, ← hS]
                exact (hnot_xy (m - 1) (by omega)).2 (hcm1.trans hy1.symm)
      -- WLOG (symmetrically in `x, y`), handle `d 0 = u` and `other = v` with `{u, v} = {x, y}`.
      have habs : ∀ u v : Fin k, (u = x ∧ v = y ∨ u = y ∧ v = x) → d 0 = u → False := by
        intro u v huv hdu
        have huv_ne : u ≠ v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hxy, hxy.symm]
        have hu_notT : ∀ j ≤ m, c j ≠ u := fun j hj ↦ by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [(hnot_xy j hj).1, (hnot_xy j hj).2]
        have hv_notT : ∀ j ≤ m, c j ≠ v := fun j hj ↦ by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [(hnot_xy j hj).2, (hnot_xy j hj).1]
        have hcover_uv : ∀ z : Fin k, z = u ∨ z = v ∨ ∃ j ≤ m, c j = z := fun z ↦ by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcover z
          · rcases hcover z with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        have hNoUV : ∀ j < m, ¬R.Adj (c j) u ∧ ¬R.Adj (c j) v := fun j hj ↦ by
          rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]; exact ⟨hNoXY j hj x (Or.inl rfl), hNoXY j hj y (Or.inr rfl)⟩
          · rw [hu, hv]; exact ⟨hNoXY j hj y (Or.inr rfl), hNoXY j hj x (Or.inl rfl)⟩
        have hNu : R.neighborSet u = {d 1} := hdu ▸ hN0 i
        have hd1_in : d 1 = v ∨ d 1 = c m := by
          have hadj : R.Adj u (d 1) := by change d 1 ∈ R.neighborSet u; rw [hNu]; rfl
          rcases hcover_uv (d 1) with h | h | ⟨j, hj, hEq⟩
          · exact (R.ne_of_neighborSet_eq_singleton hRconn hNu h.symm).elim
          · exact Or.inl h
          · by_cases hjm : j < m
            · exact ((hNoUV j hjm).1 (R.symm (hEq ▸ hadj))).elim
            · have : j = m := by omega
              subst this; exact Or.inr hEq.symm
        rcases hd1_in with hd1v | hd1cm
        · -- `d 1 = v`, so `N_R(u) = {v}`, `N_R(v) = {u, d 2}`, forcing `d 2 = c m`.
          have hNv : R.neighborSet v = {u, d 2} := by
            have h1 : R.neighborSet (d 1) = {d 0, d 2} := hNmid i 1 (by omega) (by omega)
            rw [hd1v, hdu] at h1
            exact h1
          have hd2cm : d 2 = c m := by
            have hadj : R.Adj v (d 2) := by change d 2 ∈ R.neighborSet v; rw [hNv]; exact Or.inr rfl
            rcases hcover_uv (d 2) with h | h | ⟨j, hj, hEq⟩
            · exfalso; have := hd_inj 2 (by omega) 0 (by omega) (h.trans hdu.symm); omega
            · exfalso; have := hd_inj 2 (by omega) 1 (by omega) (h.trans hd1v.symm); omega
            · by_cases hjm : j < m
              · exact ((hNoUV j hjm).2 (R.symm (hEq ▸ hadj))).elim
              · have : j = m := by omega
                subst this; exact hEq.symm
          -- Now split `m = 2` vs `m ≥ 3`!
          by_cases hm_eq : m = 2
          · -- `m = 2`: `N_R(c 0) = {c 1}`, `N_R(c 1) = {c 0, c 2}`,
            -- `N_R(u) = {v}`, `N_R(v) = {u, c 2}`,
            -- so every `sVert j` gets color `c 2`, contradicting `qVert q` having neighborhood `{c
            -- 2}`.
            have hSall : ∀ j : Fin H.edges.length, pCol j 2 = c 2 := by
              intro j
              have hj0_deg : pCol j 0 = c 0 ∨ pCol j 0 = u := by
                rcases hcover_uv (pCol j 0) with h | h | ⟨t, ht, hEq⟩
                · exact Or.inr h
                · exfalso
                  have hS := hN0 j
                  rw [h, hNv] at hS
                  have h1 : u = pCol j 1 := by
                    have : u ∈ ({u, d 2} : Set (Fin k)) := Or.inl rfl
                    rwa [hS, Set.mem_singleton_iff] at this
                  have h2 : d 2 = pCol j 1 := by
                    have : d 2 ∈ ({u, d 2} : Set (Fin k)) := Or.inr rfl
                    rwa [hS, Set.mem_singleton_iff] at this
                  exact hu_notT m le_rfl (hd2cm.symm.trans (h2.trans h1.symm))
                · by_cases ht0 : t = 0
                  · subst ht0; exact Or.inl hEq.symm
                  · exfalso
                    by_cases ht1 : t = 1
                    · subst ht1
                      have hS := hN0 j
                      rw [← hEq, hNmid s₀ 1 (by omega) (by omega)] at hS
                      have h1 : c 0 = pCol j 1 := by
                        have : c 0 ∈ ({c 0, c 2} : Set (Fin k)) := Or.inl rfl
                        rwa [hS, Set.mem_singleton_iff] at this
                      have h2 : c 2 = pCol j 1 := by
                        have : c 2 ∈ ({c 0, c 2} : Set (Fin k)) := Or.inr rfl
                        rwa [hS, Set.mem_singleton_iff] at this
                      have := hc_inj 0 (by omega) 2 (by omega) (h1.trans h2.symm)
                      omega
                    · have ht2 : t = 2 := by omega
                      subst ht2
                      have hS := hN0 j
                      rw [← hEq] at hS
                      have h1 : c 1 = pCol j 1 := by
                        have : c 1 ∈ R.neighborSet (c 2) := R.symm (by
                          change c 2 ∈ R.neighborSet (c 1)
                          rw [hNmid s₀ 1 (by omega) (by omega)]; exact Or.inr rfl)
                        rwa [hS, Set.mem_singleton_iff] at this
                      have h2 : v = pCol j 1 := by
                        have : v ∈ R.neighborSet (c 2) := R.symm (by
                          change c 2 ∈ R.neighborSet v
                          have h2 : d 2 = c 2 := hd2cm.trans (congrArg c hm_eq)
                          rw [hNv, h2]; exact Or.inr rfl)
                        rwa [hS, Set.mem_singleton_iff] at this
                      exact hv_notT 1 (by omega) (h1.trans h2.symm)
              rcases hj0_deg with h0 | h0
              · have h1 : pCol j 1 = c 1 := by
                  have hS := hN0 j; rw [h0, hN0 s₀] at hS
                  exact (Set.singleton_eq_singleton_iff.mp hS).symm
                have hS := hNmid j 1 (by omega) (by omega)
                rw [h0, h1, hNmid s₀ 1 (by omega) (by omega)] at hS
                have hmem : pCol j 2 ∈ ({c 0, c 2} : Set (Fin k)) := by rw [hS]; exact Or.inr rfl
                rcases hmem with hmem | hmem
                · exfalso
                  have := htail j m le_rfl 2 (by omega) 0 (by omega) (hmem.trans h0.symm)
                  omega
                · exact hmem
              · have h1 : pCol j 1 = v := by
                  have hS := hN0 j; rw [h0, hNu, hd1v] at hS
                  exact (Set.singleton_eq_singleton_iff.mp hS).symm
                have hS := hNmid j 1 (by omega) (by omega)
                rw [h0, h1, hNv, hd2cm, hm_eq] at hS
                have hmem : pCol j 2 ∈ ({u, c 2} : Set (Fin k)) := by rw [hS]; exact Or.inr rfl
                rcases hmem with hmem | hmem
                · exfalso
                  have := htail j m le_rfl 2 (by omega) 0 (by omega) (hmem.trans h0.symm)
                  omega
                · exact hmem
            have hVne := H.vertices_ne_nil_of_wellFormed hH
            obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ H.vertices := by
              cases hV : H.vertices with
              | nil => exact (hVne hV).elim
              | cons a l => exact ⟨a, by simp⟩
            have hNq0 : R.neighborSet (α ⟨qVert q₀, hqV q₀ hq₀⟩) = {c 2} := by
              rw [← hR.2]
              ext z
              simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
                adj_qVert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨w, ⟨j, -, hw⟩, rfl⟩
                have : w = ⟨sVert j.1, hsV j⟩ := Subtype.ext hw
                rw [this]
                simpa [pCol, hm_eq] using hSall j
              · rintro rfl
                obtain ⟨j, hm⟩ := H.exists_edge_of_mem_vertices hH hq₀
                exact ⟨⟨sVert j.1, hsV j⟩, ⟨j, hm, rfl⟩, by simpa [pCol, hm_eq] using hSall j⟩
            rcases hcover_uv (α ⟨qVert q₀, hqV q₀ hq₀⟩) with h | h | ⟨t, ht, hEq⟩
            · rw [h, hNu, hd1v] at hNq0
              exact hv_notT 2 (by omega) (Set.singleton_eq_singleton_iff.mp hNq0).symm
            · rw [h, hNv] at hNq0
              have : u ∈ ({c 2} : Set (Fin k)) := hNq0 ▸ Or.inl rfl
              exact hu_notT 2 (by omega) (Set.mem_singleton_iff.mp this).symm
            · by_cases ht0 : t = 0
              · subst ht0; rw [← hEq, hN0 s₀] at hNq0
                have := hc_inj 1 (by omega) 2 (by omega) (Set.singleton_eq_singleton_iff.mp hNq0)
                omega
              · by_cases ht1 : t = 1
                · subst ht1; rw [← hEq, hNmid s₀ 1 (by omega) (by omega)] at hNq0
                  have : c 0 ∈ ({c 2} : Set (Fin k)) := hNq0 ▸ Or.inl rfl
                  have := hc_inj 0 (by omega) 2 (by omega) (Set.mem_singleton_iff.mp this)
                  omega
                · have ht2 : t = 2 := by omega
                  subst ht2; rw [← hEq] at hNq0
                  have : c 1 ∈ R.neighborSet (c 2) := R.symm (by
                    change c 2 ∈ R.neighborSet (c 1)
                    rw [hNmid s₀ 1 (by omega) (by omega)]; exact Or.inr rfl)
                  rw [hNq0, Set.mem_singleton_iff] at this
                  have := hc_inj 1 (by omega) 2 (by omega) this
                  omega
          · -- `m ≥ 3`: `d 2 = c m` has `2 < m`, so `N_R(c m) = {v, c (m - 1)}` (`R` is a path!).
            have hm3 : 3 ≤ m := by omega
            have hNcm_path : R.neighborSet (c m) = {v, c (m - 1)} := by
              have hS : R.neighborSet (d 2) = {d 1, d 3} := hNmid i 2 (by omega) (by omega)
              rw [hd2cm, hd1v] at hS
              have hd3 : d 3 = c (m - 1) := by
                have hcm1 : c (m - 1) ∈ R.neighborSet (c m) := R.symm (by
                  change c m ∈ R.neighborSet (c (m - 1))
                  rw [hNmid s₀ (m - 1) (by omega) (by omega)]
                  have : m - 1 + 1 = m := by omega
                  rw [this]; exact Or.inr rfl)
                rw [hS] at hcm1
                rcases hcm1 with h | h
                · exact (hv_notT (m - 1) (by omega) h).elim
                · exact h.symm
              rw [hS, hd3]
            -- Then `sVert s₀` (color `c m`) has `p^s_{m-1}` colored `c (m-1)`, so some `q ∈ Q` has
            -- color `v`.
            have hv_in_s0 : v ∈ α '' (graph k H).induced.neighborSet ⟨sVert s₀.1, hsV s₀⟩ := by
              rw [hR.2]
              have hcm_eq : α ⟨sVert s₀.1, hsV s₀⟩ = c m := by simp [c, pCol]
              rw [hcm_eq, hNcm_path]; exact Or.inl rfl
            obtain ⟨w, hw, hαw⟩ := hv_in_s0
            rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_sVert_iff] at hw
            have hve := hH.2.1 H.edges[0] (List.getElem_mem hpos)
            have hq_v : ∃ q, ∃ hq : q ∈ H.vertices, α ⟨qVert q, hqV q hq⟩ = v := by
              rcases hw with h | h | h | h
              · exfalso
                have : w = ⟨pPathVert m 0 (m - 1), hpV s₀ (m - 1) (by omega)⟩ := Subtype.ext h
                rw [this] at hαw
                have h1 : α ⟨pPathVert m 0 (m - 1), hpV s₀ (m - 1) (by omega)⟩ = c (m - 1) := by
                  simp [c, pCol, s₀, show m - 1 < m by omega]
                exact hv_notT (m - 1) (by omega) (h1.symm.trans hαw)
              · exact ⟨H.edges[0].1, hve.1, by rw [← hαw]; exact congrArg α (Subtype.ext h.symm)⟩
              · exact ⟨H.edges[0].2.1, hve.2.1,
                by rw [← hαw]; exact congrArg α (Subtype.ext h.symm)⟩
              · exact ⟨H.edges[0].2.2, hve.2.2.1,
                by rw [← hαw]; exact congrArg α (Subtype.ext h.symm)⟩
            obtain ⟨qv, hqv, hαqv⟩ := hq_v
            -- Since `u ∈ N_R(v)`, `qVert qv` has a neighbor `sVert j` with color `u`!
            have hu_in_qv : u ∈ α '' (graph k H).induced.neighborSet ⟨qVert qv, hqV qv hqv⟩ := by
              rw [hR.2, hαqv, hNv]; exact Or.inl rfl
            obtain ⟨z, hz, hαz⟩ := hu_in_qv
            rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, adj_qVert_iff] at hz
            obtain ⟨js, -, hzEq⟩ := hz
            have hjs_u : pCol js m = u := by
              have : z = ⟨sVert js.1, hsV js⟩ := Subtype.ext hzEq
              simpa [pCol, this] using hαz
            -- But `pCol js (m - 1)` is adjacent to `pCol js m = u`, so `pCol js (m - 1) = v`,
            -- and stepping backwards from `m` along `R` contradicts `pCol js 0` having degree 1!
            have hjs_m1 : pCol js (m - 1) = v := by
              have : pCol js (m - 1) ∈ R.neighborSet u := by
                rw [← hjs_u]
                exact R.symm (by
                  change pCol js m ∈ R.neighborSet (pCol js (m - 1))
                  rw [hNmid js (m - 1) (by omega) (by omega)]
                  have : m - 1 + 1 = m := by omega
                  rw [this]; exact Or.inr rfl)
              rwa [hNu, hd1v, Set.mem_singleton_iff] at this
            have hjs_m2 : pCol js (m - 2) = c m := by
              have : pCol js (m - 2) ∈ R.neighborSet v := by
                rw [← hjs_m1]
                exact R.symm (by
                  change pCol js (m - 1) ∈ R.neighborSet (pCol js (m - 2))
                  rw [hNmid js (m - 2) (by omega) (by omega)]
                  have : m - 2 + 1 = m - 1 := by omega
                  rw [this]; exact Or.inr rfl)
              rw [hNv, hd2cm] at this
              rcases this with h | h
              · exfalso
                have := htail js m le_rfl (m - 2) (by omega) m le_rfl (h.trans hjs_u.symm)
                omega
              · exact h
            -- Actually, let's get a contradiction directly from `t = m - 2` (`pCol js 0 = c 2`),
            -- where `pCol js 0` has degree 1 in `R` while `c 2` has degree 2 (`m ≥ 3` implies `2 <
            -- m` or `2 = m`)!
            have hback2 : ∀ t, t ≤ m - 2 → pCol js (m - 2 - t) = c (m - t) := by
              intro t
              induction t using Nat.strongRecOn with
              | ind t ih =>
                intro ht
                cases t with
                | zero => simpa using hjs_m2
                | succ t =>
                  have hprev := ih t (by omega) (by omega)
                  by_cases ht0 : t = 0
                  · subst ht0
                    have hmem : pCol js (m - 3) ∈ R.neighborSet (c m) := by
                      rw [← hjs_m2]
                      exact R.symm (by
                        change pCol js (m - 2) ∈ R.neighborSet (pCol js (m - 3))
                        have hstep' : m - 3 + 1 = m - 2 := by omega
                        by_cases hm3' : m = 3
                        · rw [hm3', hN0 js]; rfl
                        · rw [hNmid js (m - 3) (by omega) (by omega), hstep']; exact Or.inr rfl)
                    rw [hNcm_path] at hmem
                    rcases hmem with h | h
                    · exfalso
                      have := htail js m le_rfl (m - 3) (by omega) (m - 1) (by omega)
                        (h.trans hjs_m1.symm)
                      omega
                    · exact h
                  · have hprev_prev := ih (t - 1) (by omega) (by omega)
                    have hmem : pCol js (m - 2 - (t + 1)) ∈ R.neighborSet (c (m - t)) := by
                      rw [← hprev]
                      exact R.symm (by
                        change pCol js (m - 2 - t) ∈ R.neighborSet (pCol js (m - 2 - (t + 1)))
                        have hstep' : m - 2 - (t + 1) + 1 = m - 2 - t := by omega
                        by_cases h0' : m - 2 - (t + 1) = 0
                        · simp [h0', hN0 js, show m - 2 - t = 1 by omega]
                        · rw [hNmid js (m - 2 - (t +
                          1)) (by omega) (by omega), hstep']; exact Or.inr rfl)
                    rw [hNmid s₀ (m - t) (by omega) (by omega)] at hmem
                    rcases hmem with h | h
                    · simpa [show m - t - 1 = m - (t + 1) by omega] using h
                    · exfalso
                      have hEq' : m - (t - 1) = m - t + 1 := by omega
                      rw [hEq'] at hprev_prev
                      have := htail js m le_rfl (m - 2 - (t + 1)) (by omega) (m - 2 - (t - 1))
                        (by omega) (h.trans hprev_prev.symm)
                      omega
            have hjs0 : pCol js 0 = c 2 := by
              have := hback2 (m - 2) le_rfl
              simpa [show m - 2 - (m - 2) = 0 by omega, show m - (m - 2) = 2 by omega] using this
            have hS := hN0 js
            rw [hjs0, hNmid s₀ 2 (by omega) (by omega)] at hS
            have h1 : c 1 = pCol js 1 := by
              have : c 1 ∈ ({c 1, c 3} : Set (Fin k)) := Or.inl rfl
              rwa [hS, Set.mem_singleton_iff] at this
            have h3 : c 3 = pCol js 1 := by
              have : c 3 ∈ ({c 1, c 3} : Set (Fin k)) := Or.inr rfl
              rwa [hS, Set.mem_singleton_iff] at this
            have := hc_inj 1 (by omega) 3 (by omega) (h1.trans h3.symm)
            omega
        · -- `d 1 = c m`: then `N_R(c m) = {u, d 2}`, forcing `d 2 = c (m - 1)` and isolating `v`!
          have hNcm2 : R.neighborSet (c m) = {u, d 2} := by
            have h1 : R.neighborSet (d 1) = {d 0, d 2} := hNmid i 1 (by omega) (by omega)
            rw [hd1cm, hdu] at h1
            exact h1
          have hd2 : d 2 = c (m - 1) := by
            have hcm1 : c (m - 1) ∈ R.neighborSet (c m) := R.symm (by
              change c m ∈ R.neighborSet (c (m - 1))
              rw [hNmid s₀ (m - 1) (by omega) (by omega)]
              have : m - 1 + 1 = m := by omega
              rw [this]; exact Or.inr rfl)
            rw [hNcm2] at hcm1
            rcases hcm1 with h | h
            · exact (hu_notT (m - 1) (by omega) h).elim
            · exact h.symm
          let S : Set (Fin k) := insert u (T : Set (Fin k))
          have hclosed : ∀ z ∈ S, ∀ w, R.Adj z w → w ∈ S := by
            intro z hz w hzw
            have hw : w ∈ R.neighborSet z := hzw
            rcases hz with rfl | hz
            · rw [hNu, hd1cm, Set.mem_singleton_iff] at hw
              exact Or.inr (hw ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨m, Finset.mem_range.mpr (by omega), rfl⟩))
            · simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hz
              obtain ⟨j, hj, rfl⟩ := hz
              by_cases hj0 : j = 0
              · subst hj0
                rw [hN0 s₀, Set.mem_singleton_iff] at hw
                exact Or.inr (hw ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨1, Finset.mem_range.mpr (by omega), rfl⟩))
              · by_cases hjm : j < m
                · rw [hNmid s₀ j (by omega) hjm] at hw
                  rcases hw with rfl | rfl
                  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
                      ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩))
                  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
                      ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩))
                · have hjeq : j = m := by omega
                  subst hjeq
                  rw [hNcm2, hd2] at hw
                  rcases hw with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
                      ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩))
          have huniv := R.eq_univ_of_closed_of_connected (S := S) hRconn ⟨u, Or.inl rfl⟩ hclosed
          have hvS : v ∈ S := huniv ▸ Set.mem_univ v
          rcases hvS with hvu | hvT
          · exact huv_ne hvu.symm
          · simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hvT
            obtain ⟨j, hj, hEq⟩ := hvT
            exact hv_notT j (by omega) hEq
      rcases hd0_xy with h | h
      · exact habs x y (Or.inl ⟨rfl, rfl⟩) h
      · exact habs y x (Or.inr ⟨rfl, rfl⟩) h
    -- Step 4: Since `pCol i 0 = c 0`, every pendant path gets the exact same colors `c 0..c m`!
    have hpCol_eq : ∀ (i : Fin H.edges.length) (j : ℕ), j ≤ m → pCol i j = c j := by
      intro i j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hj
        cases j with
        | zero => exact hleaf_eq i
        | succ j =>
          cases j with
          | zero =>
            have hS := hN0 i
            rw [hleaf_eq i, hN0 s₀] at hS
            exact (Set.singleton_eq_singleton_iff.mp hS).symm
          | succ j =>
            have hprev1 := ih (j + 1) (by omega) (by omega)
            have hprev0 := ih j (by omega) (by omega)
            have hS := hNmid i (j + 1) (by omega) (by omega)
            have hj1 : j + 1 - 1 = j := by omega
            rw [hj1, hprev1, hprev0, hNmid s₀ (j + 1) (by omega) (by omega), hj1] at hS
            have hmem : pCol i (j + 2) ∈ ({c j, c (j + 2)} : Set (Fin k)) := by
              rw [hS]; exact Or.inr rfl
            rcases hmem with hmem | hmem
            · exfalso
              have := htail i m le_rfl (j + 2) hj j (by omega) (hmem.trans hprev0.symm)
              omega
            · exact hmem
    -- Step 5: Every `sVert i` has color `c m`, every `qVert q` has color in `{x, y}`, and
    -- every `sVert i` sees both `x` and `y` in `Q`!
    have hs_all : ∀ i : Fin H.edges.length, α ⟨sVert i.1, hsV i⟩ = c m := fun i ↦ by
      simpa [pCol] using hpCol_eq i m le_rfl
    have hq_xy : ∀ q (hq : q ∈ H.vertices),
        α ⟨qVert q, hqV q hq⟩ = x ∨ α ⟨qVert q, hqV q hq⟩ = y := by
      intro q hq
      have hNq : R.neighborSet (α ⟨qVert q, hqV q hq⟩) = {c m} := by
        rw [← hR.2]
        ext z
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_qVert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, ⟨i, -, hw⟩, rfl⟩
          have : w = ⟨sVert i.1, hsV i⟩ := Subtype.ext hw
          rw [this]; exact hs_all i
        · rintro rfl
          obtain ⟨i, hm⟩ := H.exists_edge_of_mem_vertices hH hq
          exact ⟨⟨sVert i.1, hsV i⟩, ⟨i, hm, rfl⟩, hs_all i⟩
      rcases hcover (α ⟨qVert q, hqV q hq⟩) with h | h | ⟨j, hj, hEq⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        by_cases hj0 : j = 0
        · subst hj0
          rw [← hEq, hN0 s₀] at hNq
          have := hc_inj 1 (by omega) m le_rfl (Set.singleton_eq_singleton_iff.mp hNq)
          omega
        · by_cases hjm : j < m
          · rw [← hEq, hNmid s₀ j (by omega) hjm] at hNq
            have : c (j - 1) ∈ ({c m} : Set (Fin k)) := hNq ▸ Or.inl rfl
            have := hc_inj (j - 1) (by omega) m le_rfl (Set.mem_singleton_iff.mp this)
            omega
          · have hjeq : j = m := by omega
            subst hjeq
            rw [← hEq] at hNq
            have : c (m - 1) ∈ R.neighborSet (c m) := R.symm (by
              change c m ∈ R.neighborSet (c (m - 1))
              rw [hNmid s₀ (m - 1) (by omega) (by omega)]
              have : m - 1 + 1 = m := by omega
              rw [this]; exact Or.inr rfl)
            rw [hNq, Set.mem_singleton_iff] at this
            have := hc_inj (m - 1) (by omega) m le_rfl this
            omega
    have hxy_adj : R.Adj (c m) x ∧ R.Adj (c m) y := by
      have aux : ∀ z : Fin k, z = x ∨ z = y → R.Adj (c m) z := by
        intro z hz
        obtain ⟨v, hv⟩ := hα.1 z
        rcases (mem_vertices_iff hk hH).mp v.2 with ⟨q, hq, hEq⟩ | ⟨i, hEq⟩ | ⟨i, j, hj, hEq⟩
        · obtain ⟨i, hm⟩ := H.exists_edge_of_mem_vertices hH hq
          have hadj : (graph k H).induced.Adj ⟨sVert i.1, hsV i⟩ v := by
            rw [Graph.induced_adj, hEq]
            exact (adj_qVert_iff.mpr ⟨i, hm, rfl⟩).symm
          rw [← hs_all i, ← hv]
          exact ⟨⟨sVert i.1, hsV i⟩, v, hadj, rfl, rfl⟩
        · exfalso
          have : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
          rw [this, hs_all i] at hv
          rcases hz with rfl | rfl
          · exact (hnot_xy m le_rfl).1 hv
          · exact (hnot_xy m le_rfl).2 hv
        · exfalso
          have : v = ⟨pPathVert m i.1 j, hpV i j hj⟩ := Subtype.ext hEq
          rw [this] at hv
          have hcj : α ⟨pPathVert m i.1 j, hpV i j hj⟩ = c j := by
            have hjm : j < m := by omega
            simpa [pCol, hjm] using hpCol_eq i j (by omega)
          rw [hcj] at hv
          rcases hz with rfl | rfl
          · exact (hnot_xy j (by omega)).1 hv
          · exact (hnot_xy j (by omega)).2 hv
      exact ⟨aux x (Or.inl rfl), aux y (Or.inr rfl)⟩
    refine ⟨fun q ↦ if hq : q ∈ H.vertices then
        if α ⟨qVert q, hqV q hq⟩ = x then 0 else 1
      else 0, fun e he hmono ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hve := hH.2.1 H.edges[i] (List.getElem_mem hi)
    have hhit : ∀ z : Fin k, z = x ∨ z = y →
        α ⟨qVert H.edges[i].1, hqV _ hve.1⟩ = z ∨
        α ⟨qVert H.edges[i].2.1, hqV _ hve.2.1⟩ = z ∨
        α ⟨qVert H.edges[i].2.2, hqV _ hve.2.2.1⟩ = z := by
      intro z hz
      have hmem : z ∈ α '' (graph k H).induced.neighborSet ⟨sVert i, hsV ⟨i, hi⟩⟩ := by
        rw [hR.2, hs_all ⟨i, hi⟩]
        rcases hz with rfl | rfl
        · exact hxy_adj.1
        · exact hxy_adj.2
      obtain ⟨w, hw, hαw⟩ := hmem
      rw [SimpleGraph.mem_neighborSet, Graph.induced_adj] at hw
      rw [adj_sVert_iff (i := ⟨i, hi⟩)] at hw
      rcases hw with h | h | h | h
      · exfalso
        have : w = ⟨pPathVert m i (m - 1), hpV ⟨i, hi⟩ (m - 1) (by omega)⟩ := Subtype.ext h
        rw [this] at hαw
        have h1 : α ⟨pPathVert m i (m - 1), hpV ⟨i, hi⟩ (m - 1) (by omega)⟩ = c (m - 1) := by
          simpa [pCol, show m - 1 < m by omega] using hpCol_eq ⟨i, hi⟩ (m - 1) (by omega)
        rw [h1] at hαw
        rcases hz with rfl | rfl
        · exact (hnot_xy (m - 1) (by omega)).1 hαw
        · exact (hnot_xy (m - 1) (by omega)).2 hαw
      · exact Or.inl (by rw [← hαw]; exact congrArg α (Subtype.ext h.symm))
      · exact Or.inr (Or.inl (by rw [← hαw]; exact congrArg α (Subtype.ext h.symm)))
      · exact Or.inr (Or.inr (by rw [← hαw]; exact congrArg α (Subtype.ext h.symm)))
    obtain hx1 | hx1 | hx1 := hhit x (Or.inl rfl) <;>
      obtain hy1 | hy1 | hy1 := hhit y (Or.inr rfl) <;>
      first | exact hxy (hx1.symm.trans hy1) |
        simp [hve.1, hve.2.1, hve.2.2.1, hx1, hy1, hxy.symm] at hmono
  · -- Forward direction: a hypergraph 2-coloring gives a `k`-role coloring (`main.tex:497-498`).
    rintro ⟨β, hβ⟩
    let α : {v // v ∈ (graph k H).vertices} → Fin k := fun v ↦
      if v.1 % 4 = 0 then ⟨(β (v.1 / 4)).val, by have := (β (v.1 / 4)).isLt; omega⟩
      else if v.1 % 4 = 1 then ⟨2, by omega⟩
      else ⟨k - 1 - (v.1 / 4) % m, by omega⟩
    let R : RoleGraph (Fin k) :=
      { Adj := fun a b ↦
          (a.val = 2 ∧ (b.val = 0 ∨ b.val = 1 ∨ b.val = 3)) ∨
          (b.val = 2 ∧ (a.val = 0 ∨ a.val = 1 ∨ a.val = 3)) ∨
          (3 ≤ a.val ∧ 3 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
        symm := fun a b h ↦ by
          rcases h with h | h | ⟨h1, h2, h3 | h3⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h2, h1, Or.inr h3⟩)
          · exact Or.inr (Or.inr ⟨h2, h1, Or.inl h3⟩) }
    have hαq : ∀ (q : ℕ) (hv : qVert q ∈ (graph k H).vertices),
        α ⟨qVert q, hv⟩ = ⟨(β q).val, by have := (β q).isLt; omega⟩ := fun q hv ↦ by
      simp [α, qVert_mod_four, qVert_div_four]
    have hαs : ∀ (i : ℕ) (hv : sVert i ∈ (graph k H).vertices),
        α ⟨sVert i, hv⟩ = ⟨2, by omega⟩ := fun i hv ↦ by
      have hm : sVert i % 4 = 1 := sVert_mod_four i
      simp [α, hm]
    have hαp : ∀ (i j : ℕ) (hj : j < m) (hv : pPathVert m i j ∈ (graph k H).vertices),
        α ⟨pPathVert m i j, hv⟩ = ⟨k - 1 - j, by omega⟩ := fun i j hj hv ↦ by
      have hm : pPathVert m i j % 4 = 2 := by unfold pPathVert; omega
      have hd : pPathVert m i j / 4 = m * i + j := by unfold pPathVert; omega
      have hmod : (m * i + j) % m = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp [α, hm, hd, hmod]
    have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
    let s₀ : Fin H.edges.length := ⟨0, hpos⟩
    have hve₀ := hH.2.1 H.edges[0] (List.getElem_mem hpos)
    refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
    · by_cases hc2 : c.val < 2
      · have hnm := hβ H.edges[0] (List.getElem_mem hpos)
        have h1 := (β H.edges[0].1).isLt
        have h2 := (β H.edges[0].2.1).isLt
        have h3 := (β H.edges[0].2.2).isLt
        have hnotall : ¬((β H.edges[0].1).val = (β H.edges[0].2.1).val ∧
            (β H.edges[0].1).val = (β H.edges[0].2.2).val) :=
          fun ⟨ha, hb⟩ ↦ hnm ⟨Fin.ext ha, Fin.ext hb⟩
        rcases (by omega : (β H.edges[0].1).val = c.val ∨
            (β H.edges[0].2.1).val = c.val ∨ (β H.edges[0].2.2).val = c.val) with h | h | h
        · exact ⟨⟨qVert H.edges[0].1, hqV _ hve₀.1⟩, by rw [hαq]; exact Fin.ext h⟩
        · exact ⟨⟨qVert H.edges[0].2.1, hqV _ hve₀.2.1⟩, by rw [hαq]; exact Fin.ext h⟩
        · exact ⟨⟨qVert H.edges[0].2.2, hqV _ hve₀.2.2.1⟩, by rw [hαq]; exact Fin.ext h⟩
      · by_cases hc2' : c.val = 2
        · exact ⟨⟨sVert 0, hsV s₀⟩, by rw [hαs]; exact Fin.ext hc2'.symm⟩
        · have hclt := c.isLt
          have hj : k - 1 - c.val < m := by omega
          exact ⟨⟨pPathVert m 0 (k - 1 - c.val), hpV s₀ _ hj⟩,
            by rw [hαp _ _ (by omega)]; exact Fin.ext (by dsimp; omega)⟩
    · rcases (mem_vertices_iff hk hH).mp v.2 with ⟨q, hq, hEq⟩ | ⟨i, hEq⟩ | ⟨i, j, hj, hEq⟩
      · have hv : v = ⟨qVert q, hqV q hq⟩ := Subtype.ext hEq
        rw [hv, hαq]
        have hβq := (β q).isLt
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_qVert_iff, RoleGraph.mem_neighborSet]; dsimp only [R]
        constructor
        · rintro ⟨w, ⟨i, -, hw⟩, rfl⟩
          have : w = ⟨sVert i.1, hsV i⟩ := Subtype.ext hw
          rw [this, hαs]; exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · rintro (⟨h2, -⟩ | ⟨hc2, -⟩ | ⟨h3, -⟩)
          · omega
          · obtain ⟨i, hm⟩ := H.exists_edge_of_mem_vertices hH hq
            exact ⟨⟨sVert i.1, hsV i⟩, ⟨i, hm, rfl⟩, by rw [hαs]; exact Fin.ext hc2.symm⟩
          · omega
      · have hv : v = ⟨sVert i.1, hsV i⟩ := Subtype.ext hEq
        rw [hv, hαs]
        have hve := hH.2.1 H.edges[i.1] (List.getElem_mem i.2)
        have hnm := hβ H.edges[i.1] (List.getElem_mem i.2)
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
          adj_sVert_iff, RoleGraph.mem_neighborSet]; dsimp only [R]
        constructor
        · rintro ⟨w, hw | hw | hw | hw, rfl⟩
          · have : w = ⟨pPathVert m i.1 (m - 1), hpV i (m - 1) (by omega)⟩ := Subtype.ext hw
            rw [this, hαp _ _ (by omega)]; exact Or.inl ⟨rfl, Or.inr (Or.inr (by dsimp; omega))⟩
          · have : w = ⟨qVert H.edges[i.1].1, hqV _ hve.1⟩ := Subtype.ext hw
            rw [this, hαq]; have := (β H.edges[i.1].1).isLt
            exact Or.inl ⟨rfl, by dsimp; omega⟩
          · have : w = ⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩ := Subtype.ext hw
            rw [this, hαq]; have := (β H.edges[i.1].2.1).isLt
            exact Or.inl ⟨rfl, by dsimp; omega⟩
          · have : w = ⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩ := Subtype.ext hw
            rw [this, hαq]; have := (β H.edges[i.1].2.2).isLt
            exact Or.inl ⟨rfl, by dsimp; omega⟩
        · rintro (⟨-, hc0 | hc1 | hc3⟩ | ⟨-, h2⟩ | ⟨h3, -⟩)
          · have h1 := (β H.edges[i.1].1).isLt; have h2 := (β H.edges[i.1].2.1).isLt
            have h3 := (β H.edges[i.1].2.2).isLt
            have hnotall : ¬((β H.edges[i.1].1).val = (β H.edges[i.1].2.1).val ∧
                (β H.edges[i.1].1).val = (β H.edges[i.1].2.2).val) :=
              fun ⟨ha, hb⟩ ↦ hnm ⟨Fin.ext ha, Fin.ext hb⟩
            rcases (by omega : (β H.edges[i.1].1).val = 0 ∨
                (β H.edges[i.1].2.1).val = 0 ∨ (β H.edges[i.1].2.2).val = 0) with h | h | h
            · exact ⟨⟨qVert H.edges[i.1].1, hqV _ hve.1⟩, Or.inr (Or.inl rfl),
                by rw [hαq]; exact Fin.ext (by dsimp; omega)⟩
            · exact ⟨⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩, Or.inr (Or.inr (Or.inl rfl)),
                by rw [hαq]; exact Fin.ext (by dsimp; omega)⟩
            · exact ⟨⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩, Or.inr (Or.inr (Or.inr rfl)),
                by rw [hαq]; exact Fin.ext (by dsimp; omega)⟩
          · have h1 := (β H.edges[i.1].1).isLt; have h2 := (β H.edges[i.1].2.1).isLt
            have h3 := (β H.edges[i.1].2.2).isLt
            have hnotall : ¬((β H.edges[i.1].1).val = (β H.edges[i.1].2.1).val ∧
                (β H.edges[i.1].1).val = (β H.edges[i.1].2.2).val) :=
              fun ⟨ha, hb⟩ ↦ hnm ⟨Fin.ext ha, Fin.ext hb⟩
            rcases (by omega : (β H.edges[i.1].1).val = 1 ∨
                (β H.edges[i.1].2.1).val = 1 ∨ (β H.edges[i.1].2.2).val = 1) with h | h | h
            · exact ⟨⟨qVert H.edges[i.1].1, hqV _ hve.1⟩, Or.inr (Or.inl rfl),
                by rw [hαq]; exact Fin.ext (by dsimp; omega)⟩
            · exact ⟨⟨qVert H.edges[i.1].2.1, hqV _ hve.2.1⟩, Or.inr (Or.inr (Or.inl rfl)),
                by rw [hαq]; exact Fin.ext (by dsimp; omega)⟩
            · exact ⟨⟨qVert H.edges[i.1].2.2, hqV _ hve.2.2.1⟩, Or.inr (Or.inr (Or.inr rfl)),
                by rw [hαq]; exact Fin.ext (by dsimp; omega)⟩
          · exact ⟨⟨pPathVert m i.1 (m - 1), hpV i (m - 1) (by omega)⟩, Or.inl rfl,
              by rw [hαp _ _ (by omega)]; exact Fin.ext (by dsimp; omega)⟩
          · omega
          · omega
      · have hv : v = ⟨pPathVert m i.1 j, hpV i j hj⟩ := Subtype.ext hEq
        rw [hv, hαp _ _ hj]
        by_cases hj0 : j = 0
        · subst hj0
          ext c
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
            adj_pPathVert_zero_iff hk, RoleGraph.mem_neighborSet, hm_def]; dsimp only [R]
          constructor
          · rintro ⟨w, hw, rfl⟩
            have : w = ⟨pPathVert m i.1 1, hpV i 1 (by omega)⟩ := Subtype.ext hw
            rw [this, hαp _ _ (by omega)]
            exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩)
          · rintro (⟨h2, -⟩ | ⟨hc2, h013⟩ | ⟨-, h3, hstep | hstep⟩)
            · omega
            · omega
            · have := c.isLt; omega
            · exact ⟨⟨pPathVert m i.1 1, hpV i 1 (by omega)⟩, rfl,
                by rw [hαp _ _ (by omega)]; exact Fin.ext (by dsimp; omega)⟩
        · ext c
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
            adj_pPathVert_mid_iff hk (by omega) hj, RoleGraph.mem_neighborSet,
              hm_def]; dsimp only [R]
          constructor
          · rintro ⟨w, hw | hw, rfl⟩
            · have : w = ⟨pPathVert m i.1 (j - 1), hpV i (j - 1) (by omega)⟩ := Subtype.ext hw
              rw [this, hαp _ _ (by omega)]
              exact Or.inr (Or.inr ⟨by omega, by dsimp; omega, Or.inl (by dsimp; omega)⟩)
            · split_ifs at hw with hlt
              · have : w = ⟨pPathVert m i.1 (j + 1), hpV i (j + 1) hlt⟩ := Subtype.ext hw
                rw [this, hαp _ _ hlt]
                exact Or.inr (Or.inr ⟨by omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩)
              · have : w = ⟨sVert i.1, hsV i⟩ := Subtype.ext hw
                rw [this, hαs]
                exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (by omega))⟩)
          · rintro (⟨h2, -⟩ | ⟨hc2, h013⟩ | ⟨-, h3, hstep | hstep⟩)
            · omega
            · have hlast : ¬(j + 1 < k - 3) := by omega
              exact ⟨⟨sVert i.1, hsV i⟩, Or.inr (by rw [ite_eq_right hlast]),
                by rw [hαs]; exact Fin.ext hc2.symm⟩
            · exact ⟨⟨pPathVert m i.1 (j - 1), hpV i (j - 1) (by omega)⟩, Or.inl rfl,
                by rw [hαp _ _ (by omega)]; exact Fin.ext (by dsimp; omega)⟩
            · have hlt : j + 1 < k - 3 := by omega
              exact ⟨⟨pPathVert m i.1 (j + 1), hpV i (j + 1) hlt⟩, Or.inr (by rw [ite_eq_left hlt]),
                by rw [hαp _ _ (by omega)]; exact Fin.ext (by dsimp; omega)⟩

end Lemma33

/-- **Lemma 3.3** (`\label{lem:>5rcol}`, `main.tex:480-482`): for every fixed `k ≥ 5`, $k$-role
coloring is `NP`-complete on connected bipartite graphs. -/
theorem ConnectedBipartiteKRoleColoring_ge_five_npComplete {k : ℕ} (hk : 5 ≤ k) :
    NPComplete encGraph (ConnectedBipartiteKRoleColoring k) := by
  refine ⟨ConnectedBipartiteKRoleColoring.mem_NP k,
    npHard_of_wellFormed_hypergraph2_reduction (Lemma33.graph k)
      (Lemma33.computableInPolyTime_graph k) fun H hH ↦ ?_⟩
  rw [mem_connectedBipartiteKRoleColoring_iff]
  simp only [Lemma33.graph_connected hk hH, Lemma33.graph_isBipartite hk, true_and]
  exact Lemma33.hasKRoleColoring_ge_five_iff hk hH

/-- For every fixed `k ≥ 5`, $k$-role coloring is `NP`-complete on bipartite graphs. -/
theorem BipartiteKRoleColoring_ge_five_npComplete {k : ℕ} (hk : 5 ≤ k) :
    NPComplete encGraph (BipartiteKRoleColoring k) := by
  refine ⟨BipartiteKRoleColoring.mem_NP k,
    npHard_of_wellFormed_hypergraph2_reduction (Lemma33.graph k)
      (Lemma33.computableInPolyTime_graph k) fun H hH ↦ ?_⟩
  rw [mem_bipartiteKRoleColoring_iff]
  simp only [Lemma33.graph_isBipartite hk, true_and]
  exact Lemma33.hasKRoleColoring_ge_five_iff hk hH

/-! ### Theorem 3.1 (`\label{thm:1}`, `main.tex:371-373`) -/

/-- **Theorem 3.1** (`\label{thm:1}`, `main.tex:371-373`): $k$-role coloring is `NP`-complete on
bipartite graphs, for any fixed `k ≥ 3`. -/
theorem BipartiteKRoleColoring_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete encGraph (BipartiteKRoleColoring k) := by
  by_cases h3 : k = 3
  · subst h3; exact BipartiteKRoleColoring_three_npComplete
  · by_cases h4 : k = 4
    · subst h4; exact BipartiteKRoleColoring_four_npComplete
    · exact BipartiteKRoleColoring_ge_five_npComplete (by omega)

/-- **Theorem 3.1 (connected bipartite strengthening)**: $k$-role coloring is `NP`-complete on
connected bipartite graphs, for any fixed `k ≥ 3`. -/
theorem ConnectedBipartiteKRoleColoring_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete encGraph (ConnectedBipartiteKRoleColoring k) := by
  by_cases h3 : k = 3
  · subst h3; exact ConnectedBipartiteKRoleColoring_three_npComplete
  · by_cases h4 : k = 4
    · subst h4; exact ConnectedBipartiteKRoleColoring_four_npComplete
    · exact ConnectedBipartiteKRoleColoring_ge_five_npComplete (by omega)

end Papers.arxiv_2102_01124
