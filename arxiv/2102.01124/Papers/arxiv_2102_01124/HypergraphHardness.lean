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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# NP-Hardness of Connected 3-Uniform Hypergraph 2-Coloring and 3-Coloring

Unconditional proofs under standard Lean axioms that `Hypergraph3Coloring 2` and
`Hypergraph3Coloring 3` on connected $3$-uniform hypergraphs are `NP`-hard (`main.tex:313-321`),
providing the exact source problems reduced in Section 3 (`main.tex:376-525`) without introducing
external axioms.

## Main definitions

* `Papers.arxiv_2102_01124.Hypergraph3`: finite $3$-uniform hypergraph given by vertex and
  triple lists, with binary encoding `encHypergraph3`.
* `Papers.arxiv_2102_01124.Hypergraph3.incidenceGraph`: the canonical bipartite incidence graph
  of a $3$-uniform hypergraph (`main.tex:378-379`).
* `Papers.arxiv_2102_01124.Hypergraph3.WellFormed`, `Hypergraph3.IsKColorable`,
  `Hypergraph3Coloring`: connected $3$-uniform hypergraph $k$-coloring (`main.tex:313-316`).

## Main results

* `Papers.arxiv_2102_01124.Hypergraph3.isKColorable_three_iff_surjective`: equivalence between
  ordinary and surjective $3$-colorings on well-formed $3$-uniform hypergraphs.
* `Papers.arxiv_2102_01124.Hypergraph3Coloring2_npHard`: connected $3$-uniform hypergraph
  $2$-coloring is `NP`-hard (via `PositiveOneInExactThreeSAT_npHard` and `NAEEUThreeSAT`).
* `Papers.arxiv_2102_01124.Hypergraph3Coloring3_npHard`: connected $3$-uniform hypergraph
  $3$-coloring is `NP`-hard (via `ThreeColoring_npHard` and a $K_5^{(3)}$ edge gadget).
-/

public section

namespace Papers.arxiv_2102_01124

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Connected 3-uniform hypergraphs -/

/-- A finite $3$-uniform hypergraph given by its declared vertices and hyperedge triples
(`main.tex:313-316, 378`). -/
@[ext]
structure Hypergraph3 where
  /-- Declared vertices of the hypergraph. -/
  vertices : List ℕ
  /-- Hyperedges, each represented as an ordered triple of three vertices. -/
  edges : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding underlying `encHypergraph3`. -/
abbrev encHypergraph3Tuple :
    (List ℕ × List (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encPair (encList encNat) (encList (encPair encNat (encPair encNat encNat)))

/-- Binary encoding of a $3$-uniform hypergraph as its framed vertex and hyperedge lists. -/
@[expose] def encHypergraph3 : Hypergraph3 ↪ List Bool where
  toFun H := encHypergraph3Tuple (H.vertices, H.edges)
  inj' H₁ H₂ h := by
    have hEq := encHypergraph3Tuple.injective h
    exact Hypergraph3.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2

/-- Projecting `Hypergraph3.vertices` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hypergraph3_vertices :
    ComputableInPolyTime Hypergraph3.vertices encHypergraph3 (encList encNat) :=
  (fst (encList encNat) _).comp
    (ComputableInPolyTime.of_eq (f := fun H : Hypergraph3 ↦ (H.vertices, H.edges))
      (fun _ ↦ rfl))

/-- Projecting `Hypergraph3.edges` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hypergraph3_edges :
    ComputableInPolyTime Hypergraph3.edges encHypergraph3
      (encList (encPair encNat (encPair encNat encNat))) :=
  (snd (encList encNat) _).comp
    (ComputableInPolyTime.of_eq (f := fun H : Hypergraph3 ↦ (H.vertices, H.edges))
      (fun _ ↦ rfl))

/-- Constructing a `Hypergraph3` from polynomial-time vertex and edge lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_hypergraph3_mk {γ : Type} {enc : γ ↪ List Bool}
    {V : γ → List ℕ} {E : γ → List (ℕ × ℕ × ℕ)}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hE : ComputableInPolyTime E enc (encList (encPair encNat (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x ↦ Hypergraph3.mk (V x) (E x)) enc encHypergraph3 :=
  (ComputableInPolyTime.of_eq (f := fun p : List ℕ × List (ℕ × ℕ × ℕ) ↦ Hypergraph3.mk p.1 p.2)
    (fun _ ↦ rfl)).comp (hV.prod hE)

namespace Hypergraph3

/-- Membership of a vertex `v` in a hyperedge triple `e`. -/
@[expose] def memEdge (v : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  v = e.1 ∨ v = e.2.1 ∨ v = e.2.2

/-- A hyperedge triple `e` has three pairwise distinct vertices all belonging to `H.vertices`. -/
@[expose] def ValidEdge (H : Hypergraph3) (e : ℕ × ℕ × ℕ) : Prop :=
  e.1 ∈ H.vertices ∧ e.2.1 ∈ H.vertices ∧ e.2.2 ∈ H.vertices ∧
    e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2

/-- The canonical bipartite incidence graph of a $3$-uniform hypergraph `H` (`main.tex:378-379`),
with vertex side `{q // q ∈ H.vertices}` and hyperedge side `Fin H.edges.length`. -/
@[expose] def incidenceGraph (H : Hypergraph3) :
    SimpleGraph ({q // q ∈ H.vertices} ⊕ Fin H.edges.length) where
  Adj x y := match x, y with
    | Sum.inl q, Sum.inr s => memEdge q.1 H.edges[s.1]
    | Sum.inr s, Sum.inl q => memEdge q.1 H.edges[s.1]
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- `H` is a well-formed connected $3$-uniform hypergraph: nonempty hyperedges, every hyperedge
consists of three distinct declared vertices, and its canonical incidence graph is connected
(`main.tex:313-316, 378-379`). -/
@[expose] def WellFormed (H : Hypergraph3) : Prop :=
  H.edges ≠ [] ∧ (∀ e ∈ H.edges, H.ValidEdge e) ∧ H.incidenceGraph.Connected

/-- In a well-formed hypergraph, the vertex list is nonempty. -/
theorem vertices_ne_nil_of_wellFormed {H : Hypergraph3} (hH : H.WellFormed) :
    H.vertices ≠ [] := by
  cases hE : H.edges with
  | nil => exact (hH.1 hE).elim
  | cons e es =>
    intro hV
    have hmem : e.1 ∈ H.vertices := (hH.2.1 e (hE ▸ List.mem_cons_self)).1
    simp [hV] at hmem

/-- In a well-formed hypergraph, every declared vertex belongs to some hyperedge. -/
theorem exists_edge_of_mem_vertices {H : Hypergraph3} (hH : H.WellFormed) {q : ℕ}
    (hq : q ∈ H.vertices) : ∃ s : Fin H.edges.length, memEdge q H.edges[s.1] := by
  have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
  let s₀ : Fin H.edges.length := ⟨0, hpos⟩
  obtain ⟨p⟩ := hH.2.2.preconnected (Sum.inl ⟨q, hq⟩) (Sum.inr s₀)
  cases p with
  | @cons _ b _ hadj _ =>
    cases b with
    | inl _ => exact False.elim hadj
    | inr s => exact ⟨s, hadj⟩

/-- `H` is $k$-colorable: there is `c : ℕ → Fin k` making no hyperedge monochromatic
(`main.tex:314-316`). -/
@[expose] def IsKColorable (H : Hypergraph3) (k : ℕ) : Prop :=
  ∃ c : ℕ → Fin k, ∀ e ∈ H.edges, ¬(c e.1 = c e.2.1 ∧ c e.1 = c e.2.2)

/-- On a well-formed $3$-uniform hypergraph, existence of a $3$-coloring is equivalent to existence
of a surjective $3$-coloring on the declared vertices (`main.tex:314, 461`). -/
theorem isKColorable_three_iff_surjective {H : Hypergraph3} (hH : H.WellFormed) :
    H.IsKColorable 3 ↔
      ∃ c : {q // q ∈ H.vertices} → Fin 3, Function.Surjective c ∧
        ∀ s : Fin H.edges.length,
          let e := H.edges[s.1]
          let he := hH.2.1 e (List.getElem_mem s.2)
          ¬(c ⟨e.1, he.1⟩ = c ⟨e.2.1, he.2.1⟩ ∧ c ⟨e.1, he.1⟩ = c ⟨e.2.2, he.2.2.1⟩) := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    have hpos : 0 < H.edges.length := List.length_pos_iff.mpr hH.1
    let e₀ := H.edges[0]
    have he₀ := hH.2.1 e₀ (List.getElem_mem hpos)
    have hcard : 3 ≤ Fintype.card {q // q ∈ H.vertices} := by
      let S : Finset {q // q ∈ H.vertices} :=
        {⟨e₀.1, he₀.1⟩, ⟨e₀.2.1, he₀.2.1⟩, ⟨e₀.2.2, he₀.2.2.1⟩}
      have hS : S.card = 3 := by
        simp [S, he₀.2.2.2.1, he₀.2.2.2.2.1, he₀.2.2.2.2.2]
      exact hS ▸ Finset.card_le_univ S
    let c₀ : {q // q ∈ H.vertices} → Fin 3 := fun v ↦ c v.1
    by_cases hsurj : Function.Surjective c₀
    · exact ⟨c₀, hsurj, fun s ↦ hc _ (List.getElem_mem s.2)⟩
    · have hnot := hsurj
      simp only [Function.Surjective, not_forall, not_exists] at hnot
      obtain ⟨r₀, hr₀⟩ := hnot
      have h2vals : ∃ a b : {q // q ∈ H.vertices}, c₀ a ≠ c₀ b := by
        by_contra hall
        push Not at hall
        exact hc e₀ (List.getElem_mem hpos)
          ⟨hall ⟨e₀.1, he₀.1⟩ ⟨e₀.2.1, he₀.2.1⟩, hall ⟨e₀.1, he₀.1⟩ ⟨e₀.2.2, he₀.2.2.1⟩⟩
      have hdup : ∃ x y : {q // q ∈ H.vertices}, x ≠ y ∧ c₀ x = c₀ y := by
        have hlt : Fintype.card {r : Fin 3 // r ≠ r₀} < Fintype.card {q // q ∈ H.vertices} := by
          have hsub : Fintype.card {r : Fin 3 // r ≠ r₀} = 2 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          omega
        obtain ⟨x, y, hxy, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun v : {q // q ∈ H.vertices} ↦ (⟨c₀ v, hr₀ v⟩ : {r : Fin 3 // r ≠ r₀})) hlt
        exact ⟨x, y, hxy, congrArg Subtype.val hEq⟩
      obtain ⟨a, b, hab⟩ := h2vals
      obtain ⟨x, y, hxy, hcxy⟩ := hdup
      let c₁ : {q // q ∈ H.vertices} → Fin 3 := fun v ↦ if v = x then r₀ else c₀ v
      refine ⟨c₁, fun r ↦ ?_, fun s hmono ↦ ?_⟩
      · by_cases hr : r = r₀
        · exact ⟨x, by simp [c₁, hr]⟩
        · by_cases hrx : r = c₀ x
          · exact ⟨y, by simp [c₁, hxy.symm, hrx, hcxy]⟩
          · by_cases ha : c₀ a = r
            · refine ⟨a, ?_⟩
              have hax : a ≠ x := fun h ↦ hrx (ha.symm.trans (congrArg c₀ h))
              simp [c₁, hax, ha]
            · refine ⟨b, ?_⟩
              have hbr : c₀ b = r := by
                have h1 := hr₀ a
                have h2 := hr₀ b
                have hra : r.val ≠ r₀.val := fun h ↦ hr (Fin.ext h)
                have hrx' : r.val ≠ (c₀ x).val := fun h ↦ hrx (Fin.ext h)
                have ha' : (c₀ a).val ≠ r.val := fun h ↦ ha (Fin.ext h)
                have h1' : (c₀ a).val ≠ r₀.val := fun h ↦ h1 (Fin.ext h)
                have h2' : (c₀ b).val ≠ r₀.val := fun h ↦ h2 (Fin.ext h)
                have hab' : (c₀ a).val ≠ (c₀ b).val := fun h ↦ hab (Fin.ext h)
                have := r.isLt; have := r₀.isLt; have := (c₀ a).isLt; have := (c₀ b).isLt
                have := (c₀ x).isLt
                exact Fin.ext (by omega)
              have hbx : b ≠ x := fun h ↦ hrx (hbr.symm.trans (congrArg c₀ h))
              simp [c₁, hbx, hbr]
      · set e := H.edges[s.1]
        have he := hH.2.1 e (List.getElem_mem s.2)
        let v₁ : {q // q ∈ H.vertices} := ⟨e.1, he.1⟩
        let v₂ : {q // q ∈ H.vertices} := ⟨e.2.1, he.2.1⟩
        let v₃ : {q // q ∈ H.vertices} := ⟨e.2.2, he.2.2.1⟩
        have hmono' : c₁ v₁ = c₁ v₂ ∧ c₁ v₁ = c₁ v₃ := hmono
        have hv12 : v₁ ≠ v₂ := fun h ↦ he.2.2.2.1 (congrArg Subtype.val h)
        have hv13 : v₁ ≠ v₃ := fun h ↦ he.2.2.2.2.1 (congrArg Subtype.val h)
        by_cases h1 : v₁ = x
        · have h2 : v₂ ≠ x := h1 ▸ hv12.symm
          have hEq : r₀ = c₀ v₂ := by simpa [c₁, h1, h2] using hmono'.1
          exact hr₀ v₂ hEq.symm
        · by_cases h2 : v₂ = x
          · have hEq : c₀ v₁ = r₀ := by simpa [c₁, h1, h2] using hmono'.1
            exact hr₀ v₁ hEq
          · by_cases h3 : v₃ = x
            · have hEq : c₀ v₁ = r₀ := by simpa [c₁, h1, h3] using hmono'.2
              exact hr₀ v₁ hEq
            · simp only [c₁, h1, h2, h3, ↓reduceIte] at hmono'
              exact hc e (List.getElem_mem s.2) hmono'
  · rintro ⟨c, -, hc⟩
    refine ⟨fun v ↦ if hv : v ∈ H.vertices then c ⟨v, hv⟩ else 0, fun e he ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hve := hH.2.1 H.edges[i] (List.getElem_mem hi)
    simpa only [hve.1, hve.2.1, hve.2.2.1, dite_true] using hc ⟨i, hi⟩

end Hypergraph3

/-- The decision problem **Hypergraph $k$-coloring** on connected $3$-uniform hypergraphs
(`main.tex:314`). -/
@[expose] def Hypergraph3Coloring (k : ℕ) : Set Hypergraph3 :=
  {H | H.WellFormed ∧ H.IsKColorable k}

/-! ### Helper for polynomial-time list cons and fixed gadgets -/

private theorem poly_cons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} {l : γ → List α} (ha : ComputableInPolyTime a encIn encA)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x ↦ a x :: l x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (ha.prod hl)

private theorem poly_flatMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f encA (encList encB)) :
    ComputableInPolyTime (fun l : List α ↦ l.flatMap f) (encList encA) (encList encB) :=
  flatMapWithInput id' (hf.comp (snd (encList encA) encA))

/-- A single $3$-uniform hyperedge `{0, 1, 2}`, which is connected, well-formed, and both $2$- and
$3$-colorable. -/
private def singleEdgeHypergraph : Hypergraph3 :=
  ⟨[0, 1, 2], [(0, 1, 2)]⟩

private theorem singleEdgeHypergraph_wellFormed : singleEdgeHypergraph.WellFormed := by
  refine ⟨by simp [singleEdgeHypergraph], ?_, ?_⟩
  · intro e he
    simp only [singleEdgeHypergraph, List.mem_singleton] at he
    subst he
    simp [Hypergraph3.ValidEdge, singleEdgeHypergraph]
  · let s₀ : Fin singleEdgeHypergraph.edges.length := ⟨0, by simp [singleEdgeHypergraph]⟩
    have hreach : ∀ x, singleEdgeHypergraph.incidenceGraph.Reachable x (Sum.inr s₀) := by
      intro x
      cases x with
      | inl q =>
        refine SimpleGraph.Adj.reachable ?_
        have hq := q.2
        simp only [singleEdgeHypergraph, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h <;>
          simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, singleEdgeHypergraph, s₀, h]
      | inr s =>
        have : s = s₀ := Fin.ext (by have := s.isLt; simp [singleEdgeHypergraph] at this; omega)
        rw [this]
    exact { preconnected := fun x y ↦ (hreach x).trans (hreach y).symm, nonempty := ⟨Sum.inr s₀⟩ }

private theorem singleEdgeHypergraph_isKColorable {k : ℕ} (hk : 2 ≤ k) :
    singleEdgeHypergraph.IsKColorable k := by
  refine ⟨fun v ↦ if v = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun e he ↦ ?_⟩
  simp only [singleEdgeHypergraph, List.mem_singleton] at he
  subst he
  simp [Fin.ext_iff]

/-- Complete $3$-uniform hypergraph $K_5^{(3)}$ on `{0, 1, 2, 3, 4}`: connected, well-formed, and
not $2$-colorable by the pigeonhole principle. -/
private def k5Edges : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
   (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]

private def k5Hypergraph : Hypergraph3 :=
  ⟨[0, 1, 2, 3, 4], k5Edges⟩

private theorem not_isKColorable_two_k5Edges {c : ℕ → Fin 2}
    (hc : ∀ e ∈ k5Edges, ¬(c e.1 = c e.2.1 ∧ c e.1 = c e.2.2)) : False := by
  have h012 := hc (0, 1, 2) (by simp [k5Edges])
  have h013 := hc (0, 1, 3) (by simp [k5Edges])
  have h014 := hc (0, 1, 4) (by simp [k5Edges])
  have h023 := hc (0, 2, 3) (by simp [k5Edges])
  have h024 := hc (0, 2, 4) (by simp [k5Edges])
  have h034 := hc (0, 3, 4) (by simp [k5Edges])
  have h123 := hc (1, 2, 3) (by simp [k5Edges])
  have h124 := hc (1, 2, 4) (by simp [k5Edges])
  have h134 := hc (1, 3, 4) (by simp [k5Edges])
  have h234 := hc (2, 3, 4) (by simp [k5Edges])
  generalize h0 : c 0 = c0 at *
  generalize h1 : c 1 = c1 at *
  generalize h2 : c 2 = c2 at *
  generalize h3 : c 3 = c3 at *
  generalize h4 : c 4 = c4 at *
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> fin_cases c4 <;>
    simp_all

private theorem k5Hypergraph_wellFormed : k5Hypergraph.WellFormed := by
  have hvalid : ∀ e ∈ k5Hypergraph.edges, k5Hypergraph.ValidEdge e := by
    intro e he
    simp only [k5Hypergraph, k5Edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Hypergraph3.ValidEdge, k5Hypergraph]
  refine ⟨by simp [k5Hypergraph, k5Edges], hvalid, ?_⟩
  let s0 : Fin k5Hypergraph.edges.length := ⟨0, by simp [k5Hypergraph, k5Edges]⟩
  have h0_mem : (0 : ℕ) ∈ k5Hypergraph.vertices := by simp [k5Hypergraph]
  let v0 : {q // q ∈ k5Hypergraph.vertices} := ⟨0, h0_mem⟩
  have hv_reach : ∀ q : {q // q ∈ k5Hypergraph.vertices},
      k5Hypergraph.incidenceGraph.Reachable (Sum.inl q) (Sum.inl v0) := by
    intro q
    have hq := q.2
    simp only [k5Hypergraph, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h
    · have : q = v0 := Subtype.ext h
      rw [this]
    · have h1 : k5Hypergraph.incidenceGraph.Adj (Sum.inl q) (Sum.inr s0) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s0, h]
      have h2 : k5Hypergraph.incidenceGraph.Adj (Sum.inr s0) (Sum.inl v0) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s0, v0]
      exact h1.reachable.trans h2.reachable
    · have h1 : k5Hypergraph.incidenceGraph.Adj (Sum.inl q) (Sum.inr s0) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s0, h]
      have h2 : k5Hypergraph.incidenceGraph.Adj (Sum.inr s0) (Sum.inl v0) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s0, v0]
      exact h1.reachable.trans h2.reachable
    · let s1 : Fin k5Hypergraph.edges.length := ⟨1, by simp [k5Hypergraph, k5Edges]⟩
      have h1 : k5Hypergraph.incidenceGraph.Adj (Sum.inl q) (Sum.inr s1) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s1, h]
      have h2 : k5Hypergraph.incidenceGraph.Adj (Sum.inr s1) (Sum.inl v0) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s1, v0]
      exact h1.reachable.trans h2.reachable
    · let s2 : Fin k5Hypergraph.edges.length := ⟨2, by simp [k5Hypergraph, k5Edges]⟩
      have h1 : k5Hypergraph.incidenceGraph.Adj (Sum.inl q) (Sum.inr s2) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s2, h]
      have h2 : k5Hypergraph.incidenceGraph.Adj (Sum.inr s2) (Sum.inl v0) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, k5Hypergraph, k5Edges, s2, v0]
      exact h1.reachable.trans h2.reachable
  have hreach : ∀ x, k5Hypergraph.incidenceGraph.Reachable x (Sum.inl v0) := by
    intro x
    cases x with
    | inl q => exact hv_reach q
    | inr s =>
      have hval := hvalid _ (List.getElem_mem s.2)
      have h1 : k5Hypergraph.incidenceGraph.Adj (Sum.inr s)
          (Sum.inl ⟨k5Hypergraph.edges[s.1].1, hval.1⟩) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge]
      exact h1.reachable.trans (hv_reach _)
  exact { preconnected := fun x y ↦ (hreach x).trans (hreach y).symm
          nonempty := ⟨Sum.inl v0⟩ }

private theorem k5Hypergraph_not_mem : k5Hypergraph ∉ Hypergraph3Coloring 2 := by
  rintro ⟨-, c, hc⟩
  exact not_isKColorable_two_k5Edges hc

/-! ### Reduction 1: `PositiveOneInExactThreeSAT → Hypergraph3Coloring 2` -/

private def clauseToHyperedges (c : Clause ℕ) : List (ℕ × ℕ × ℕ) :=
  let a := (c.getD 0 (0, false)).1 + 1
  let b := (c.getD 1 (0, false)).1 + 1
  let d := (c.getD 2 (0, false)).1 + 1
  [(a, b, d), (a, b, 0), (a, d, 0), (b, d, 0)]

private def toHypergraph2Coloring (φ : CNF ℕ) : Hypergraph3 :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then
    if φ.isEmpty then singleEdgeHypergraph
    else
      let E := φ.flatMap clauseToHyperedges
      ⟨E.flatMap fun e ↦ [e.1, e.2.1, e.2.2], E⟩
  else k5Hypergraph

private theorem computableInPolyTime_clauseToHyperedges :
    ComputableInPolyTime clauseToHyperedges (encClause encNat)
      (encList (encPair encNat (encPair encNat encNat))) := by
  have hlit (i : ℕ) : ComputableInPolyTime (fun c : Clause ℕ ↦ (c.getD i (0, false)).1 + 1)
      (encClause encNat) encNat :=
    binary_add' ((EUThreeSAT.computableInPolyTime_literalAt i).fst') (const 1)
  have ha := hlit 0
  have hb := hlit 1
  have hd := hlit 2
  have h0 : ComputableInPolyTime (fun _ : Clause ℕ ↦ (0 : ℕ)) (encClause encNat) encNat := const 0
  have he1 := ha.prod (hb.prod hd)
  have he2 := ha.prod (hb.prod h0)
  have he3 := ha.prod (hd.prod h0)
  have he4 := hb.prod (hd.prod h0)
  unfold clauseToHyperedges
  exact poly_cons he1 (poly_cons he2 (poly_cons he3 (poly_cons he4 (const []))))

private theorem computableInPolyTime_toHypergraph2Coloring :
    ComputableInPolyTime toHypergraph2Coloring encCNF encHypergraph3 := by
  have hE : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.flatMap clauseToHyperedges)
      encCNF (encList (encPair encNat (encPair encNat encNat))) :=
    poly_flatMap computableInPolyTime_clauseToHyperedges
  have hV : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (φ.flatMap clauseToHyperedges).flatMap fun e ↦ [e.1, e.2.1, e.2.2])
      encCNF (encList encNat) := by
    refine (poly_flatMap ?_).comp hE
    have h1 : ComputableInPolyTime (fun e : ℕ × ℕ × ℕ ↦ e.1)
        (encPair encNat (encPair encNat encNat)) encNat := by fun_prop
    have h2 : ComputableInPolyTime (fun e : ℕ × ℕ × ℕ ↦ e.2.1)
        (encPair encNat (encPair encNat encNat)) encNat := by fun_prop
    have h3 : ComputableInPolyTime (fun e : ℕ × ℕ × ℕ ↦ e.2.2)
        (encPair encNat (encPair encNat encNat)) encNat := by fun_prop
    exact poly_cons h1 (poly_cons h2 (poly_cons h3 (const [])))
  have hisEmpty : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    listIsEmpty' (encClause encNat)
  unfold toHypergraph2Coloring
  exact PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (hisEmpty.ite (const singleEdgeHypergraph) (computableInPolyTime_hypergraph3_mk hV hE))
    (const k5Hypergraph)

private theorem toHypergraph2Coloring_wellFormed {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true) (hne : φ ≠ []) :
    let E := φ.flatMap clauseToHyperedges
    Hypergraph3.WellFormed ⟨E.flatMap fun e ↦ [e.1, e.2.1, e.2.2], E⟩ := by
  intro E
  obtain ⟨hex, _⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn
  let H : Hypergraph3 := ⟨E.flatMap fun e ↦ [e.1, e.2.1, e.2.2], E⟩
  have hEne : E ≠ [] := by
    cases hφ : φ with
    | nil => exact (hne hφ).elim
    | cons c cs => simp [E, hφ, clauseToHyperedges]
  have hvalid : ∀ e ∈ E, H.ValidEdge e := by
    intro e he
    obtain ⟨c, hcφ, hec⟩ := List.mem_flatMap.mp he
    obtain ⟨hlen, hnodup⟩ := hex c hcφ
    have hmemV : e.1 ∈ H.vertices ∧ e.2.1 ∈ H.vertices ∧ e.2.2 ∈ H.vertices :=
      ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩,
        List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
    rcases c with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true] at hnodup
      simp only [clauseToHyperedges, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.mem_cons, List.not_mem_nil,
        or_false] at hec
      rcases hec with rfl | rfl | rfl | rfl <;>
        exact ⟨hmemV.1, hmemV.2.1, hmemV.2.2, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩
    · simp at hlen
  have hzero_mem : (0 : ℕ) ∈ H.vertices := by
    cases hφ : φ with
    | nil => exact (hne hφ).elim
    | cons c cs =>
      have he0 : ((c.getD 0 (0, false)).1 + 1, (c.getD 1 (0, false)).1 + 1, 0) ∈ E :=
        List.mem_flatMap.mpr ⟨c, hφ ▸ List.mem_cons_self, by simp [clauseToHyperedges]⟩
      exact List.mem_flatMap.mpr ⟨_, he0, by simp⟩
  let z : {q // q ∈ H.vertices} := ⟨0, hzero_mem⟩
  have hreach_edge : ∀ s : Fin H.edges.length,
      H.incidenceGraph.Reachable (Sum.inr s) (Sum.inl z) := by
    intro s
    have hmem : H.edges[s.1] ∈ E := List.getElem_mem s.2
    obtain ⟨c, hcφ, hec⟩ := List.mem_flatMap.mp hmem
    simp only [clauseToHyperedges, List.mem_cons, List.not_mem_nil, or_false] at hec
    rcases hec with hEq | hEq | hEq | hEq
    · set a := (c.getD 0 (0, false)).1 + 1
      set b := (c.getD 1 (0, false)).1 + 1
      have he2 : (a, b, 0) ∈ H.edges :=
        List.mem_flatMap.mpr ⟨c, hcφ, by simp [clauseToHyperedges, a, b]⟩
      obtain ⟨j, hj, hEj⟩ := List.getElem_of_mem he2
      have ha_mem : a ∈ H.vertices := List.mem_flatMap.mpr ⟨_, he2, by simp⟩
      have h1 : H.incidenceGraph.Adj (Sum.inr s) (Sum.inl ⟨a, ha_mem⟩) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEq, a]
      have h2 : H.incidenceGraph.Adj (Sum.inl ⟨a, ha_mem⟩) (Sum.inr ⟨j, hj⟩) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEj]
      have h3 : H.incidenceGraph.Adj (Sum.inr ⟨j, hj⟩) (Sum.inl z) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEj, z]
      exact h1.reachable.trans (h2.reachable.trans h3.reachable)
    · exact SimpleGraph.Adj.reachable (by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEq, z])
    · exact SimpleGraph.Adj.reachable (by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEq, z])
    · exact SimpleGraph.Adj.reachable (by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEq, z])
  have hreach_all : ∀ x, H.incidenceGraph.Reachable x (Sum.inl z) := by
    intro x
    cases x with
    | inr s => exact hreach_edge s
    | inl q =>
      obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp q.2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hadj : H.incidenceGraph.Adj (Sum.inl q) (Sum.inr ⟨j, hj⟩) := by
        simp only [Hypergraph3.incidenceGraph, Hypergraph3.memEdge]
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hqe
      exact hadj.reachable.trans (hreach_edge ⟨j, hj⟩)
  exact ⟨hEne, hvalid,
    { preconnected := fun x y ↦ (hreach_all x).trans (hreach_all y).symm
      nonempty := ⟨Sum.inl z⟩ }⟩

private theorem isKColorable_two_iff_naeSatisfiable {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true) :
    let E := φ.flatMap clauseToHyperedges
    (Hypergraph3.mk (E.flatMap fun e ↦ [e.1, e.2.1, e.2.2]) E).IsKColorable 2 ↔
      CNF.NAESatisfiable (φ.flatMap NAEEUThreeSAT.clause) := by
  intro E
  obtain ⟨hex, hpos⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn
  have hpos' := (OneSAT.positiveCheck_iff φ).mp hpos
  have heval : ∀ (σ : ℕ → Bool) (c : Clause ℕ), c ∈ φ →
      ((∀ e ∈ clauseToHyperedges c,
          ¬(decide (σ e.1 = true) = decide (σ e.2.1 = true) ∧
            decide (σ e.1 = true) = decide (σ e.2.2 = true))) ↔
        (NAEEUThreeSAT.clause c).evalNAE σ = true) := by
    intro σ c hc
    obtain ⟨hlen, _⟩ := hex c hc
    rcases c with _ | ⟨⟨a, pa⟩, _ | ⟨⟨b, pb⟩, _ | ⟨⟨d, pd⟩, _ | ⟨l₃, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hpa : pa = true := hpos' _ hc (a, pa) (by simp)
      have hpb : pb = true := hpos' _ hc (b, pb) (by simp)
      have hpd : pd = true := hpos' _ hc (d, pd) (by simp)
      subst hpa; subst hpb; subst hpd
      simp only [clauseToHyperedges, NAEEUThreeSAT.clause, NAEEUThreeSAT.liftLiteral,
        Clause.oneNAEEncoding, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, CNF.evalNAE, CNF.eval, Clause.eval,
        Literal.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true,
        Bool.or_false, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      cases σ (a + 1) <;> cases σ (b + 1) <;> cases σ (d + 1) <;> cases σ 0 <;> decide
    · simp at hlen
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨fun v ↦ decide (col v = 1), ?_⟩
    rw [CNF.evalNAE_flatMap_eq_true_iff]
    intro c hc
    rw [← heval (fun v ↦ decide (col v = 1)) c hc]
    intro e he hEq
    have h1 : col e.1 = col e.2.1 ∧ col e.1 = col e.2.2 := by
      have ha := (col e.1).isLt; have hb := (col e.2.1).isLt; have hd := (col e.2.2).isLt
      simp only [decide_eq_true_eq, decide_eq_decide] at hEq
      constructor <;> apply Fin.ext <;> omega
    exact hcol e (List.mem_flatMap.mpr ⟨c, hc, he⟩) h1
  · rintro ⟨σ, hσ⟩
    rw [CNF.evalNAE_flatMap_eq_true_iff] at hσ
    refine ⟨fun v ↦ if σ v then 1 else 0, fun e he hEq ↦ ?_⟩
    obtain ⟨c, hc, hec⟩ := List.mem_flatMap.mp he
    have hc' := (heval σ c hc).mpr (hσ c hc) e hec
    apply hc'
    cases h1 : σ e.1 <;> cases h2 : σ e.2.1 <;> cases h3 : σ e.2.2 <;> simp_all

private theorem toHypergraph2Coloring_mem_iff (φ : CNF ℕ) :
    toHypergraph2Coloring φ ∈ Hypergraph3Coloring 2 ↔ φ ∈ PositiveOneInExactThreeSAT := by
  unfold toHypergraph2Coloring
  split_ifs with hsyn hempty
  · have hnil : φ = [] := List.isEmpty_iff.mp hempty
    subst hnil
    simp [Hypergraph3Coloring, singleEdgeHypergraph_wellFormed,
      singleEdgeHypergraph_isKColorable (by omega : 2 ≤ 2), PositiveOneInExactThreeSAT,
      OneSAT.positiveCheck, CNF.OneSatisfiable, CNF.evalOne]
  · have hne : φ ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hempty)
    have hwf := toHypergraph2Coloring_wellFormed hsyn hne
    have hmem : (Hypergraph3.mk ((φ.flatMap clauseToHyperedges).flatMap fun e ↦ [e.1, e.2.1, e.2.2])
        (φ.flatMap clauseToHyperedges)) ∈ Hypergraph3Coloring 2 ↔
        CNF.NAESatisfiable (φ.flatMap NAEEUThreeSAT.clause) := by
      simp only [Hypergraph3Coloring, Set.mem_ofPred_eq, hwf, true_and]
      exact isKColorable_two_iff_naeSatisfiable hsyn
    rw [hmem, PositiveOneInExactThreeSAT.mem_iff_syntaxCheck, hsyn]
    simp only [true_and, OneSAT, Set.mem_ofPred_eq]
    obtain ⟨hex, _⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn
    have hE3 : φ.IsExactThreeDistinct := fun c hc ↦ by
      obtain ⟨hlen, hnd⟩ := hex c hc
      exact ⟨hlen, hnd⟩
    exact NAEEUThreeSAT.naeSatisfiable_formula φ hE3
  · rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck]
    simp [hsyn, k5Hypergraph_not_mem]

private theorem polyTimeReducible_PositiveOneInExactThreeSAT_Hypergraph3Coloring2 :
    PolyTimeReducible encCNF encHypergraph3 PositiveOneInExactThreeSAT (Hypergraph3Coloring 2) :=
  ⟨toHypergraph2Coloring, computableInPolyTime_toHypergraph2Coloring,
    fun φ ↦ (toHypergraph2Coloring_mem_iff φ).symm⟩

private theorem toHypergraph2Coloring_wellFormed_all (φ : CNF ℕ) :
    (toHypergraph2Coloring φ).WellFormed := by
  unfold toHypergraph2Coloring
  split_ifs with hsyn hempty
  · exact singleEdgeHypergraph_wellFormed
  · exact toHypergraph2Coloring_wellFormed hsyn
      (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hempty))
  · exact k5Hypergraph_wellFormed

/-- **Connected $3$-uniform hypergraph $2$-coloring is `NP`-hard** (`main.tex:316`). -/
theorem Hypergraph3Coloring2_npHard : NPHard encHypergraph3 (Hypergraph3Coloring 2) :=
  PositiveOneInExactThreeSAT_npHard.trans
    polyTimeReducible_PositiveOneInExactThreeSAT_Hypergraph3Coloring2

/-- Any polynomial-time map `f` from `Hypergraph3` to a language `B` that preserves $2$-colorability
on every well-formed connected $3$-uniform hypergraph establishes `NP`-hardness of `B`. -/
theorem npHard_of_wellFormed_hypergraph2_reduction {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (f : Hypergraph3 → β)
    (hf : ComputableInPolyTime f encHypergraph3 encB)
    (hiff : ∀ H : Hypergraph3, H.WellFormed → (f H ∈ B ↔ H.IsKColorable 2)) :
    NPHard encB B := by
  refine PositiveOneInExactThreeSAT_npHard.trans ⟨f ∘ toHypergraph2Coloring,
    hf.comp computableInPolyTime_toHypergraph2Coloring, fun φ ↦ ?_⟩
  have hwf := toHypergraph2Coloring_wellFormed_all φ
  rw [← toHypergraph2Coloring_mem_iff φ, Function.comp_apply, hiff _ hwf]
  simp [Hypergraph3Coloring, hwf]

/-! ### Reduction 2: `ThreeColoring → Hypergraph3Coloring 3` -/

private def validGraphEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e ↦
    decide (e.1 ≠ e.2) && decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices)

private def k5GadgetVertex (i r : ℕ) : ℕ :=
  4 * (5 * i + r) + 2

private def edgeGadgetTriples (p : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ × ℕ) :=
  let u := 4 * p.1.1
  let v := 4 * p.1.2
  let i := p.2
  let t0 := k5GadgetVertex i 0
  let t1 := k5GadgetVertex i 1
  let t2 := k5GadgetVertex i 2
  let t3 := k5GadgetVertex i 3
  let t4 := k5GadgetVertex i 4
  let w := 4 * i + 3
  [(t0, t1, t2), (t0, t1, t3), (t0, t1, t4), (t0, t2, t3), (t0, t2, t4),
   (t0, t3, t4), (t1, t2, t3), (t1, t2, t4), (t1, t3, t4), (t2, t3, t4),
   (u, v, t0), (u, v, t1), (u, v, t2), (u, v, t3), (u, v, t4),
   (1, t0, w)]

private def toHypergraph3Coloring (G : Graph) : Hypergraph3 :=
  let ve := validGraphEdges G
  if ve.isEmpty then singleEdgeHypergraph
  else
    let E := ve.zipIdx.flatMap edgeGadgetTriples
    ⟨E.flatMap fun e ↦ [e.1, e.2.1, e.2.2], E⟩

private theorem computableInPolyTime_validGraphEdges :
    ComputableInPolyTime validGraphEdges encGraph (encList (encPair encNat encNat)) := by
  unfold validGraphEdges
  have hE : ComputableInPolyTime Graph.edges encGraph (encList (encPair encNat encNat)) := by
    fun_prop
  have hV : ComputableInPolyTime (fun q : Graph × ℕ × ℕ ↦ q.1.vertices)
      (encPair encGraph (encPair encNat encNat)) (encList encNat) := by fun_prop
  have h1 : ComputableInPolyTime (fun q : Graph × ℕ × ℕ ↦ q.2.1)
      (encPair encGraph (encPair encNat encNat)) encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun q : Graph × ℕ × ℕ ↦ q.2.2)
      (encPair encGraph (encPair encNat encNat)) encNat := by fun_prop
  refine filterWithInput hE (bool_and' (bool_and' ?_ ?_) ?_)
  · exact decide_not (h1.decide_eq' h2)
  · exact decide_mem hV h1
  · exact decide_mem hV h2

private theorem computableInPolyTime_edgeGadgetTriples :
    ComputableInPolyTime edgeGadgetTriples (encPair (encPair encNat encNat) encUnary)
      (encList (encPair encNat (encPair encNat encNat))) := by
  let encIn := encPair (encPair encNat encNat) encUnary
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ 4 * p.1.1) encIn encNat :=
    binary_mul.comp ((const 4).prod (by fun_prop))
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ 4 * p.1.2) encIn encNat :=
    binary_mul.comp ((const 4).prod (by fun_prop))
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.2) encIn encUnary := by fun_prop
  have ht (r : ℕ) : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ k5GadgetVertex p.2 r) encIn
      encNat := by
    unfold k5GadgetVertex
    exact unary_to_binary.comp
      (unary_add' (unary_mul' (const 4) (unary_add' (unary_mul' (const 5) hi) (const r))) (const 2))
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ 4 * p.2 + 3) encIn encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 4) hi) (const 3))
  have h1 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ ↦ (1 : ℕ)) encIn encNat := const 1
  have mkT {a b c : (ℕ × ℕ) × ℕ → ℕ}
      (ha : ComputableInPolyTime a encIn encNat)
      (hb : ComputableInPolyTime b encIn encNat)
      (hc : ComputableInPolyTime c encIn encNat) :
      ComputableInPolyTime (fun p ↦ (a p, b p, c p)) encIn
        (encPair encNat (encPair encNat encNat)) :=
    ha.prod (hb.prod hc)
  unfold edgeGadgetTriples
  exact poly_cons (mkT (ht 0) (ht 1) (ht 2)) <|
    poly_cons (mkT (ht 0) (ht 1) (ht 3)) <|
    poly_cons (mkT (ht 0) (ht 1) (ht 4)) <|
    poly_cons (mkT (ht 0) (ht 2) (ht 3)) <|
    poly_cons (mkT (ht 0) (ht 2) (ht 4)) <|
    poly_cons (mkT (ht 0) (ht 3) (ht 4)) <|
    poly_cons (mkT (ht 1) (ht 2) (ht 3)) <|
    poly_cons (mkT (ht 1) (ht 2) (ht 4)) <|
    poly_cons (mkT (ht 1) (ht 3) (ht 4)) <|
    poly_cons (mkT (ht 2) (ht 3) (ht 4)) <|
    poly_cons (mkT hu hv (ht 0)) <|
    poly_cons (mkT hu hv (ht 1)) <|
    poly_cons (mkT hu hv (ht 2)) <|
    poly_cons (mkT hu hv (ht 3)) <|
    poly_cons (mkT hu hv (ht 4)) <|
    poly_cons (mkT h1 (ht 0) hw) (const [])

private theorem computableInPolyTime_toHypergraph3Coloring :
    ComputableInPolyTime toHypergraph3Coloring encGraph encHypergraph3 := by
  have hve := computableInPolyTime_validGraphEdges
  have hzip : ComputableInPolyTime (fun G : Graph ↦ (validGraphEdges G).zipIdx)
      encGraph (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (enc := encPair encNat encNat)).comp hve
  have hE : ComputableInPolyTime
      (fun G : Graph ↦ (validGraphEdges G).zipIdx.flatMap edgeGadgetTriples)
      encGraph (encList (encPair encNat (encPair encNat encNat))) :=
    (poly_flatMap computableInPolyTime_edgeGadgetTriples).comp hzip
  have hV : ComputableInPolyTime
      (fun G : Graph ↦
        ((validGraphEdges G).zipIdx.flatMap edgeGadgetTriples).flatMap fun e ↦ [e.1, e.2.1, e.2.2])
      encGraph (encList encNat) := by
    refine (poly_flatMap ?_).comp hE
    have h1 : ComputableInPolyTime (fun e : ℕ × ℕ × ℕ ↦ e.1)
        (encPair encNat (encPair encNat encNat)) encNat := by fun_prop
    have h2 : ComputableInPolyTime (fun e : ℕ × ℕ × ℕ ↦ e.2.1)
        (encPair encNat (encPair encNat encNat)) encNat := by fun_prop
    have h3 : ComputableInPolyTime (fun e : ℕ × ℕ × ℕ ↦ e.2.2)
        (encPair encNat (encPair encNat encNat)) encNat := by fun_prop
    exact poly_cons h1 (poly_cons h2 (poly_cons h3 (const [])))
  have hisEmpty : ComputableInPolyTime (fun G : Graph ↦ (validGraphEdges G).isEmpty)
      encGraph encBool :=
    (listIsEmpty' (encPair encNat encNat)).comp hve
  unfold toHypergraph3Coloring
  exact hisEmpty.ite (const singleEdgeHypergraph) (computableInPolyTime_hypergraph3_mk hV hE)

private theorem toHypergraph3Coloring_wellFormed {G : Graph} (hne : validGraphEdges G ≠ []) :
    let E := (validGraphEdges G).zipIdx.flatMap edgeGadgetTriples
    Hypergraph3.WellFormed ⟨E.flatMap fun e ↦ [e.1, e.2.1, e.2.2], E⟩ := by
  intro E
  let H : Hypergraph3 := ⟨E.flatMap fun e ↦ [e.1, e.2.1, e.2.2], E⟩
  have hEne : E ≠ [] := by
    cases hve : validGraphEdges G with
    | nil => exact (hne hve).elim
    | cons p ps => simp [E, hve, edgeGadgetTriples]
  have hvalid : ∀ e ∈ E, H.ValidEdge e := by
    intro e he
    obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
    have hp_mem : p.1 ∈ validGraphEdges G := by
      have hget := List.mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨hlt, hEq⟩ := List.getElem?_eq_some_iff.mp hget
      exact hEq ▸ List.getElem_mem hlt
    have hp_ne : p.1.1 ≠ p.1.2 := by
      simp only [validGraphEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp_mem
      exact hp_mem.2.1.1
    have hmemV : e.1 ∈ H.vertices ∧ e.2.1 ∈ H.vertices ∧ e.2.2 ∈ H.vertices :=
      ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩,
        List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
    simp only [edgeGadgetTriples, List.mem_cons, List.not_mem_nil, or_false] at hep
    rcases hep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨hmemV.1, hmemV.2.1, hmemV.2.2, by simp only [k5GadgetVertex]; omega,
        by simp only [k5GadgetVertex]; omega, by simp only [k5GadgetVertex]; omega⟩
  have hone_mem : (1 : ℕ) ∈ H.vertices := by
    cases hve : validGraphEdges G with
    | nil => exact (hne hve).elim
    | cons p ps =>
      have he1 : (1, k5GadgetVertex 0 0, 4 * 0 + 3) ∈ E :=
        List.mem_flatMap.mpr ⟨(p, 0), by simp [hve], by simp [edgeGadgetTriples]⟩
      exact List.mem_flatMap.mpr ⟨_, he1, by simp⟩
  let z : {q // q ∈ H.vertices} := ⟨1, hone_mem⟩
  have hreach_edge : ∀ s : Fin H.edges.length,
      H.incidenceGraph.Reachable (Sum.inr s) (Sum.inl z) := by
    intro s
    have hmem : H.edges[s.1] ∈ E := List.getElem_mem s.2
    obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp hmem
    have hbridge : (1, k5GadgetVertex p.2 0, 4 * p.2 + 3) ∈ H.edges :=
      List.mem_flatMap.mpr ⟨p, hp, by simp [edgeGadgetTriples]⟩
    obtain ⟨jb, hjb, hEjb⟩ := List.getElem_of_mem hbridge
    have ht0_mem : k5GadgetVertex p.2 0 ∈ H.vertices :=
      List.mem_flatMap.mpr ⟨_, hbridge, by simp⟩
    have ht0_reach : H.incidenceGraph.Reachable (Sum.inl ⟨k5GadgetVertex p.2 0, ht0_mem⟩)
        (Sum.inl z) := by
      have h1 : H.incidenceGraph.Adj (Sum.inl ⟨k5GadgetVertex p.2 0, ht0_mem⟩)
          (Sum.inr ⟨jb, hjb⟩) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEjb]
      have h2 : H.incidenceGraph.Adj (Sum.inr ⟨jb, hjb⟩) (Sum.inl z) := by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEjb, z]
      exact h1.reachable.trans h2.reachable
    have htr_reach : ∀ r ∈ [0, 1, 2, 3, 4], ∃ hr : k5GadgetVertex p.2 r ∈ H.vertices,
        H.incidenceGraph.Reachable (Sum.inl ⟨k5GadgetVertex p.2 r, hr⟩) (Sum.inl z) := by
      intro r hr
      have step : ∀ e' ∈ edgeGadgetTriples p,
          Hypergraph3.memEdge (k5GadgetVertex p.2 r) e' →
          Hypergraph3.memEdge (k5GadgetVertex p.2 0) e' →
          ∃ hr' : k5GadgetVertex p.2 r ∈ H.vertices,
            H.incidenceGraph.Reachable (Sum.inl ⟨k5GadgetVertex p.2 r, hr'⟩) (Sum.inl z) := by
        intro e' he' hmr hm0
        have he'E : e' ∈ H.edges := List.mem_flatMap.mpr ⟨p, hp, he'⟩
        obtain ⟨j, hj, hEj⟩ := List.getElem_of_mem he'E
        have hr' : k5GadgetVertex p.2 r ∈ H.vertices := by
          refine List.mem_flatMap.mpr ⟨e', he'E, ?_⟩
          rcases hmr with h | h | h <;> simp [h]
        have h1 : H.incidenceGraph.Adj (Sum.inl ⟨k5GadgetVertex p.2 r, hr'⟩) (Sum.inr ⟨j, hj⟩) := by
          simpa [Hypergraph3.incidenceGraph, hEj] using hmr
        have h2 : H.incidenceGraph.Adj (Sum.inr ⟨j, hj⟩)
            (Sum.inl ⟨k5GadgetVertex p.2 0, ht0_mem⟩) := by
          simpa [Hypergraph3.incidenceGraph, hEj] using hm0
        exact ⟨hr', h1.reachable.trans (h2.reachable.trans ht0_reach)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨ht0_mem, ht0_reach⟩
      · exact step (k5GadgetVertex p.2 0, k5GadgetVertex p.2 1, k5GadgetVertex p.2 2)
          (by simp [edgeGadgetTriples]) (by simp [Hypergraph3.memEdge])
          (by simp [Hypergraph3.memEdge])
      · exact step (k5GadgetVertex p.2 0, k5GadgetVertex p.2 1, k5GadgetVertex p.2 2)
          (by simp [edgeGadgetTriples]) (by simp [Hypergraph3.memEdge])
          (by simp [Hypergraph3.memEdge])
      · exact step (k5GadgetVertex p.2 0, k5GadgetVertex p.2 1, k5GadgetVertex p.2 3)
          (by simp [edgeGadgetTriples]) (by simp [Hypergraph3.memEdge])
          (by simp [Hypergraph3.memEdge])
      · exact step (k5GadgetVertex p.2 0, k5GadgetVertex p.2 1, k5GadgetVertex p.2 4)
          (by simp [edgeGadgetTriples]) (by simp [Hypergraph3.memEdge])
          (by simp [Hypergraph3.memEdge])
    have from_tr : ∀ r ∈ [0, 1, 2, 3, 4],
        Hypergraph3.memEdge (k5GadgetVertex p.2 r) H.edges[s.1] →
        H.incidenceGraph.Reachable (Sum.inr s) (Sum.inl z) := by
      intro r hr hm
      obtain ⟨hr', hrz⟩ := htr_reach r hr
      exact (SimpleGraph.Adj.reachable (show H.incidenceGraph.Adj (Sum.inr s)
        (Sum.inl ⟨k5GadgetVertex p.2 r, hr'⟩) from hm)).trans hrz
    simp only [edgeGadgetTriples, List.mem_cons, List.not_mem_nil, or_false] at hep
    rcases hep with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq |
      hEq | hEq | hEq | hEq | hEq | hEq
    · exact from_tr 0 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 0 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 0 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 0 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 0 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 0 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 1 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 1 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 1 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 2 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 0 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 1 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 2 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 3 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact from_tr 4 (by simp) (by simp [Hypergraph3.memEdge, hEq])
    · exact SimpleGraph.Adj.reachable (by
        simp [Hypergraph3.incidenceGraph, Hypergraph3.memEdge, hEq, z])
  have hreach_all : ∀ x, H.incidenceGraph.Reachable x (Sum.inl z) := by
    intro x
    cases x with
    | inr s => exact hreach_edge s
    | inl q =>
      obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp q.2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hadj : H.incidenceGraph.Adj (Sum.inl q) (Sum.inr ⟨j, hj⟩) := by
        simp only [Hypergraph3.incidenceGraph, Hypergraph3.memEdge]
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hqe
      exact hadj.reachable.trans (hreach_edge ⟨j, hj⟩)
  exact ⟨hEne, hvalid,
    { preconnected := fun x y ↦ (hreach_all x).trans (hreach_all y).symm
      nonempty := ⟨Sum.inl z⟩ }⟩

private theorem k5_pigeonhole_fin3 {a b c d e r : Fin 3}
    (ha : a ≠ r) (hb : b ≠ r) (hc : c ≠ r) (hd : d ≠ r) (he : e ≠ r) :
    (a = b ∧ a = c) ∨ (a = b ∧ a = d) ∨ (a = b ∧ a = e) ∨ (a = c ∧ a = d) ∨ (a = c ∧ a = e) ∨
      (a = d ∧ a = e) ∨ (b = c ∧ b = d) ∨ (b = c ∧ b = e) ∨ (b = d ∧ b = e) ∨ (c = d ∧ c = e) := by
  fin_cases r <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    simp_all

private theorem toHypergraph3Coloring_mem_iff (G : Graph) :
    toHypergraph3Coloring G ∈ Hypergraph3Coloring 3 ↔ G ∈ ThreeColoring := by
  unfold toHypergraph3Coloring
  dsimp only
  split_ifs with hempty
  · have hnil : validGraphEdges G = [] := List.isEmpty_iff.mp hempty
    have hno : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, ¬G.toSimpleGraph.Adj u v := by
      intro u hu v hv huv
      rw [Graph.toSimpleGraph_adj] at huv
      rcases huv.2 with h | h
      · have hmem : (u, v) ∈ validGraphEdges G := by
          simp [validGraphEdges, h, huv.1, hu, hv]
        simp [hnil] at hmem
      · have hmem : (v, u) ∈ validGraphEdges G := by
          simp [validGraphEdges, h, huv.1.symm, hu, hv]
        simp [hnil] at hmem
    have hG : G ∈ ThreeColoring := by
      rw [mem_KColoring_iff]
      exact ⟨fun _ ↦ 0, fun _ _ ↦ by simp, fun u hu v hv huv ↦ (hno u hu v hv huv).elim⟩
    simp [Hypergraph3Coloring, singleEdgeHypergraph_wellFormed,
      singleEdgeHypergraph_isKColorable (by omega : 2 ≤ 3), hG]
  · have hne : validGraphEdges G ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hempty)
    have hwf := toHypergraph3Coloring_wellFormed hne
    simp only [Hypergraph3Coloring, Set.mem_ofPred_eq, hwf, true_and, mem_KColoring_iff]
    constructor
    · rintro ⟨col, hcol⟩
      refine ⟨fun v ↦ (col (4 * v)).val, fun v _ ↦ (col (4 * v)).isLt, fun u hu v hv huv ↦ ?_⟩
      rw [Graph.toSimpleGraph_adj] at huv
      have hpair : ∃ p ∈ (validGraphEdges G).zipIdx,
          (p.1 = (u, v) ∨ p.1 = (v, u)) := by
        rcases huv.2 with h | h
        · have hm : (u, v) ∈ validGraphEdges G := by simp [validGraphEdges, h, huv.1, hu, hv]
          obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hm
          exact ⟨((u, v), i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi, hEq]), Or.inl rfl⟩
        · have hm : (v, u) ∈ validGraphEdges G := by simp [validGraphEdges, h, huv.1.symm, hu, hv]
          obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hm
          exact ⟨((v, u), i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi, hEq]), Or.inr rfl⟩
      obtain ⟨p, hp, hor⟩ := hpair
      intro hEq
      have hcu : col (4 * p.1.1) = col (4 * p.1.2) := by
        rcases hor with h | h <;> rw [h]
        · exact Fin.ext hEq
        · exact Fin.ext hEq.symm
      have hne_t : ∀ r ∈ [0, 1, 2, 3, 4], col (k5GadgetVertex p.2 r) ≠ col (4 * p.1.1) := by
        intro r hr heq
        have hmem : (4 * p.1.1, 4 * p.1.2, k5GadgetVertex p.2 r) ∈
            (validGraphEdges G).zipIdx.flatMap edgeGadgetTriples := by
          refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [edgeGadgetTriples]
        exact hcol _ hmem ⟨hcu, heq.symm⟩
      have hpig := k5_pigeonhole_fin3
        (hne_t 0 (by simp)) (hne_t 1 (by simp)) (hne_t 2 (by simp))
        (hne_t 3 (by simp)) (hne_t 4 (by simp))
      have hmemK5 : ∀ r₁ r₂ r₃, (k5GadgetVertex p.2 r₁, k5GadgetVertex p.2 r₂,
          k5GadgetVertex p.2 r₃) ∈ edgeGadgetTriples p →
          ¬(col (k5GadgetVertex p.2 r₁) = col (k5GadgetVertex p.2 r₂) ∧
            col (k5GadgetVertex p.2 r₁) = col (k5GadgetVertex p.2 r₃)) :=
        fun r₁ r₂ r₃ hm ↦ hcol _ (List.mem_flatMap.mpr ⟨p, hp, hm⟩)
      rcases hpig with h | h | h | h | h | h | h | h | h | h
      · exact hmemK5 0 1 2 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 0 1 3 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 0 1 4 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 0 2 3 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 0 2 4 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 0 3 4 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 1 2 3 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 1 2 4 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 1 3 4 (by simp [edgeGadgetTriples]) h
      · exact hmemK5 2 3 4 (by simp [edgeGadgetTriples]) h
    · rintro ⟨g, hglt, hgad⟩
      let col : ℕ → Fin 3 := fun n ↦
        if n % 4 = 0 then ⟨g (n / 4) % 3, Nat.mod_lt _ (by omega)⟩
        else if n % 4 = 1 then 0
        else if n % 4 = 2 then
          let r := (n / 4) % 5
          if r < 2 then 0 else if r < 4 then 1 else 2
        else 1
      have hcol_orig : ∀ v, col (4 * v) = ⟨g v % 3, Nat.mod_lt _ (by omega)⟩ := fun v ↦ by
        simp [col]
      have hcol_t : ∀ i r, r < 5 →
          col (k5GadgetVertex i r) = if r < 2 then 0 else if r < 4 then 1 else 2 := by
        intro i r hr
        have hmod4 : k5GadgetVertex i r % 4 = 2 := by unfold k5GadgetVertex; omega
        have hdiv4 : k5GadgetVertex i r / 4 = 5 * i + r := by unfold k5GadgetVertex; omega
        have hmod5 : (5 * i + r) % 5 = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp [col, hmod4, hdiv4, hmod5]
      refine ⟨col, fun e he ↦ ?_⟩
      obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
      have hp_mem : p.1 ∈ validGraphEdges G := by
        have hget := List.mem_zipIdx_iff_getElem?.mp hp
        obtain ⟨hlt, hEq⟩ := List.getElem?_eq_some_iff.mp hget
        exact hEq ▸ List.getElem_mem hlt
      simp only [validGraphEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp_mem
      have hadj : G.toSimpleGraph.Adj p.1.1 p.1.2 :=
        Graph.toSimpleGraph_adj.mpr ⟨hp_mem.2.1.1, Or.inl hp_mem.1⟩
      have hne_g : g p.1.1 ≠ g p.1.2 := hgad p.1.1 hp_mem.2.1.2 p.1.2 hp_mem.2.2 hadj
      have hlt1 := hglt p.1.1 hp_mem.2.1.2
      have hlt2 := hglt p.1.2 hp_mem.2.2
      have hne_col : col (4 * p.1.1) ≠ col (4 * p.1.2) := by
        rw [hcol_orig, hcol_orig, ne_eq, Fin.ext_iff]
        simp only [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
        exact hne_g
      simp only [edgeGadgetTriples, List.mem_cons, List.not_mem_nil, or_false] at hep
      rcases hep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · simp [hcol_t]
      · exact fun h ↦ hne_col h.1
      · exact fun h ↦ hne_col h.1
      · exact fun h ↦ hne_col h.1
      · exact fun h ↦ hne_col h.1
      · exact fun h ↦ hne_col h.1
      · have h1 : col 1 = 0 := by simp [col]
        have hw : col (4 * p.2 + 3) = 1 := by
          have : (4 * p.2 + 3) % 4 = 3 := by omega
          simp [col, this]
        simp [h1, hw]

private theorem polyTimeReducible_ThreeColoring_Hypergraph3Coloring3 :
    PolyTimeReducible encGraph encHypergraph3 ThreeColoring (Hypergraph3Coloring 3) :=
  ⟨toHypergraph3Coloring, computableInPolyTime_toHypergraph3Coloring,
    fun G ↦ (toHypergraph3Coloring_mem_iff G).symm⟩

private theorem toHypergraph3Coloring_wellFormed_all (G : Graph) :
    (toHypergraph3Coloring G).WellFormed := by
  unfold toHypergraph3Coloring
  dsimp only
  split_ifs with hempty
  · exact singleEdgeHypergraph_wellFormed
  · exact toHypergraph3Coloring_wellFormed
      (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hempty))

/-- **Connected $3$-uniform hypergraph $3$-coloring is `NP`-hard** (`main.tex:316-321`). -/
theorem Hypergraph3Coloring3_npHard : NPHard encHypergraph3 (Hypergraph3Coloring 3) :=
  ThreeColoring_npHard.trans polyTimeReducible_ThreeColoring_Hypergraph3Coloring3

/-- Any polynomial-time map `f` from `Hypergraph3` to a language `B` that preserves $3$-colorability
on every well-formed connected $3$-uniform hypergraph establishes `NP`-hardness of `B`. -/
theorem npHard_of_wellFormed_hypergraph3_reduction {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (f : Hypergraph3 → β)
    (hf : ComputableInPolyTime f encHypergraph3 encB)
    (hiff : ∀ H : Hypergraph3, H.WellFormed → (f H ∈ B ↔ H.IsKColorable 3)) :
    NPHard encB B := by
  refine ThreeColoring_npHard.trans ⟨f ∘ toHypergraph3Coloring,
    hf.comp computableInPolyTime_toHypergraph3Coloring, fun G ↦ ?_⟩
  have hwf := toHypergraph3Coloring_wellFormed_all G
  rw [← toHypergraph3Coloring_mem_iff G, Function.comp_apply, hiff _ hwf]
  simp [Hypergraph3Coloring, hwf]

end Papers.arxiv_2102_01124
