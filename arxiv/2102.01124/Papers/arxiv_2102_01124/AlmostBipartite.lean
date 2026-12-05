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
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2102_01124.AlmostBipartiteCounterexample
public import Papers.arxiv_2102_01124.Defs
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2102_01124.BipartiteNPCompleteness
import Papers.arxiv_2102_01124.MembershipNP

/-!
# Section 5 (Part 2): NP-Completeness of $2$-Role Coloring on Almost Bipartite Graphs

Formalization of **Theorem 5.1** (`\label{thm:6}`, `main.tex:637-639`) and an unconditional proof
of the cited Fiala–Paulusma (2005) hardness result (`main.tex:641`) for `roleK2Loop`-role coloring
on connected bipartite graphs, using a repaired direct reduction from `CookLevin.SAT_npHard` under
standard Lean axioms.

## Main results

* `Papers.arxiv_2102_01124.ConnectedBipartiteRRoleColoring_roleK2Loop_npComplete`
* `Papers.arxiv_2102_01124.AlmostBipartiteVertexTwoRoleColoring_npComplete` (Theorem 5.1)
* `Papers.arxiv_2102_01124.AlmostBipartiteEdgeTwoRoleColoring_npComplete` (Theorem 5.1)
* `Papers.arxiv_2102_01124.AlmostBipartiteTwoRoleColoring_npComplete` (Theorem 5.1)
* `Papers.arxiv_2102_01124.ConnectedAlmostBipartiteTwoRoleColoring_npComplete` (Theorem 5.1)
* `Papers.arxiv_2102_01124.section5_nonvacuity_witnesses`
-/

public section

namespace Papers.arxiv_2102_01124

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Unconditional SAT reduction for `roleK2Loop` (bipartite & almost bipartite) -/

namespace SatReduction

/-- Anchor vertex `t` (Right, color `0`), connecting every variable gadget. -/
@[expose] def tVert : ℕ := 0

/-- Anchor vertex `a` (Left, color `0`), adjacent to `t`, leaf `c`, and (in the triangle anchor)
vertex `b`. -/
@[expose] def aVert : ℕ := 1

/-- Triangle vertex `b` (present only when `triAnchor = true`), deleting which yields a bipartite
graph. -/
@[expose] def bVert : ℕ := 2

/-- Anchor pendant leaf `c` attached to `a`. -/
@[expose] def cVert : ℕ := 3

/-- Anchor pendant leaf `d` attached to `t`. -/
@[expose] def dVert : ℕ := 4

/-- Label for vertex `r ∈ {0..7}` in the 6-cycle variable gadget for variable `x`:
`0` (`u₀`, positive literal), `1` (`u₁`), `2` (`u₂`), `3` (`u₃`), `4` (`u₄`, negative literal),
`5` (`u₅`), `6` (leaf `ℓ₂` on `u₂`), `7` (leaf `ℓ₅` on `u₅`). -/
@[expose] def vVert (x r : ℕ) : ℕ := 10 * (x + 1) + r

/-- Label for clause vertex `v_i` of clause index `i`. -/
@[expose] def clVert (i : ℕ) : ℕ := 10 * (i + 1) + 8

/-- Label for pendant leaf `ℓ_i` attached to clause vertex `v_i`. -/
@[expose] def clLeaf (i : ℕ) : ℕ := 10 * (i + 1) + 9

/-- Anchor edges: a $P_4$ (`c - a - t - d`) when `triAnchor = false` (bipartite), or the triangle
`a - b - t - a` with leaves `c - a`, `d - t` when `triAnchor = true` (1-almost-bipartite). -/
@[expose] def anchorEdges (triAnchor : Bool) : List (ℕ × ℕ) :=
  if triAnchor then
    [(aVert, tVert), (aVert, bVert), (tVert, bVert), (aVert, cVert), (dVert, tVert)]
  else
    [(aVert, tVert), (aVert, cVert), (dVert, tVert)]

/-- Edges of the variable gadget for variable `x`. -/
@[expose] def varEdges (x : ℕ) : List (ℕ × ℕ) :=
  [(vVert x 0, tVert), (vVert x 0, vVert x 1), (vVert x 2, vVert x 1),
   (vVert x 2, vVert x 3), (vVert x 4, vVert x 3), (vVert x 4, vVert x 5),
   (vVert x 0, vVert x 5), (vVert x 2, vVert x 6), (vVert x 7, vVert x 5)]

/-- Edges of the clause gadget for clause `c` at index `i`. -/
@[expose] def clauseEdges (c : Clause ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (clLeaf i, clVert i) :: c.map fun l ↦ (vVert l.1 (if l.2 then 0 else 4), clVert i)

/-- Complete edge list of the SAT reduction graph for a formula `φ` without empty clauses. -/
@[expose] def satEdges (triAnchor : Bool) (φ : CNF ℕ) : List (ℕ × ℕ) :=
  anchorEdges triAnchor ++
    (φ.flatMap fun c ↦ c.flatMap fun l ↦ varEdges l.1) ++
    (φ.zipIdx.flatMap fun p ↦ clauseEdges p.1 p.2)

/-- The SAT reduction graph for a formula `φ` without empty clauses. -/
@[expose] def satGraph (triAnchor : Bool) (φ : CNF ℕ) : Graph :=
  ⟨(satEdges triAnchor φ).flatMap fun e ↦ [e.1, e.2], satEdges triAnchor φ⟩

/-- Full polynomial-time reduction from `SAT` to `ConnectedBipartiteRRoleColoring roleK2Loop`
(`triAnchor = false`) or `ConnectedAlmostBipartiteKRoleColoring d 2` (`triAnchor = true`). -/
@[expose] def reduceGraph (triAnchor : Bool) (φ : CNF ℕ) : Graph :=
  if φ.any List.isEmpty then (if triAnchor then triNoGraph else k2NoGraph)
  else satGraph triAnchor φ

private theorem poly_cons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} {l : γ → List α} (ha : ComputableInPolyTime a encIn encA)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x ↦ a x :: l x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (ha.prod hl)

private theorem poly_flatMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f encA (encList encB)) :
    ComputableInPolyTime (fun l : List α ↦ l.flatMap f) (encList encA) (encList encB) :=
  flatMapWithInput id' (hf.comp (snd (encList encA) encA))

private theorem computableInPolyTime_reduceGraph (triAnchor : Bool) :
    ComputableInPolyTime (reduceGraph triAnchor) encCNF encGraph := by
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  let encClIdx := encPair encCl encUnary
  let encE := encPair encNat encNat
  have hvVert : ∀ r : ℕ, ComputableInPolyTime (fun x : ℕ ↦ vVert x r) encNat encNat := fun r ↦ by
    unfold vVert
    exact binary_add.comp
      ((binary_mul.comp ((const 10).prod (binary_add.comp (id'.prod (const 1))))).prod (const r))
  have hvarEdges : ComputableInPolyTime varEdges encNat (encList encE) := by
    unfold varEdges
    exact poly_cons ((hvVert 0).prod (const tVert))
      (poly_cons ((hvVert 0).prod (hvVert 1))
      (poly_cons ((hvVert 2).prod (hvVert 1))
      (poly_cons ((hvVert 2).prod (hvVert 3))
      (poly_cons ((hvVert 4).prod (hvVert 3))
      (poly_cons ((hvVert 4).prod (hvVert 5))
      (poly_cons ((hvVert 0).prod (hvVert 5))
      (poly_cons ((hvVert 2).prod (hvVert 6))
      (poly_cons ((hvVert 7).prod (hvVert 5)) (const [])))))))))
  have hvarAll : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.flatMap fun c ↦ c.flatMap fun l ↦ varEdges l.1)
      encCNF (encList encE) :=
    poly_flatMap (encA := encCl) (poly_flatMap (encA := encLit)
      (hvarEdges.comp (fst encNat encBool)))
  have hclVert : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ clVert p.2) encClIdx encNat := by
    unfold clVert
    exact unary_to_binary.comp
      (unary_add' (unary_mul' (const 10) (unary_add' (snd encCl encUnary) (const 1))) (const 8))
  have hclLeaf : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ clLeaf p.2) encClIdx encNat := by
    unfold clLeaf
    exact unary_to_binary.comp
      (unary_add' (unary_mul' (const 10) (unary_add' (snd encCl encUnary) (const 1))) (const 9))
  have hlitEdge : ComputableInPolyTime
      (fun q : (Clause ℕ × ℕ) × Literal ℕ ↦
        (vVert q.2.1 (if q.2.2 then 0 else 4), clVert q.1.2))
      (encPair encClIdx encLit) encE := by
    have hx : ComputableInPolyTime (fun q : (Clause ℕ × ℕ) × Literal ℕ ↦ q.2.1)
        (encPair encClIdx encLit) encNat := (fst encNat encBool).comp (snd encClIdx encLit)
    have hb : ComputableInPolyTime (fun q : (Clause ℕ × ℕ) × Literal ℕ ↦ q.2.2)
        (encPair encClIdx encLit) encBool := (snd encNat encBool).comp (snd encClIdx encLit)
    have hr : ComputableInPolyTime (fun q : (Clause ℕ × ℕ) × Literal ℕ ↦ if q.2.2 then 0 else 4)
        (encPair encClIdx encLit) encNat := hb.ite (const 0) (const 4)
    have hlv : ComputableInPolyTime
        (fun q : (Clause ℕ × ℕ) × Literal ℕ ↦ vVert q.2.1 (if q.2.2 then 0 else 4))
        (encPair encClIdx encLit) encNat := by
      unfold vVert
      exact binary_add.comp
        ((binary_mul.comp ((const 10).prod (binary_add.comp (hx.prod (const 1))))).prod hr)
    exact hlv.prod (hclVert.comp (fst encClIdx encLit))
  have hclMap : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ p.1.map fun l ↦ (vVert l.1 (if l.2 then 0 else 4), clVert p.2))
      encClIdx (encList encE) :=
    mapWithInput (encIn := encClIdx) (encA := encLit) (encB := encE)
      (list := fun p : Clause ℕ × ℕ ↦ p.1)
      (f := fun (p : Clause ℕ × ℕ) (l : Literal ℕ) ↦
        (vVert l.1 (if l.2 then 0 else 4), clVert p.2))
      (fst encCl encUnary) hlitEdge
  have hclEdges : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ clauseEdges p.1 p.2)
      encClIdx (encList encE) := by
    unfold clauseEdges
    exact poly_cons (hclLeaf.prod hclVert) hclMap
  have hclAll : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun p ↦ clauseEdges p.1 p.2)
      encCNF (encList encE) :=
    (poly_flatMap (encA := encClIdx) hclEdges).comp (zipIdx (enc := encCl))
  have hsatEdges : ComputableInPolyTime (satEdges triAnchor) encCNF (encList encE) := by
    unfold satEdges
    exact (listAppend encE).comp
      (((listAppend encE).comp ((const (anchorEdges triAnchor)).prod hvarAll)).prod hclAll)
  have hsatGraph : ComputableInPolyTime (satGraph triAnchor) encCNF encGraph :=
    computableInPolyTime_graphOfEdges hsatEdges
  have hempty : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.any List.isEmpty) encCNF encBool :=
    anyWithInput (encIn := encCNF) (encA := encCl)
      (list := id) (test := fun (_ : CNF ℕ) (c : Clause ℕ) ↦ c.isEmpty)
      id' ((listIsEmpty' encLit).comp (snd encCNF encCl))
  unfold reduceGraph
  exact hempty.ite (const (if triAnchor then triNoGraph else k2NoGraph)) hsatGraph

/-! #### Structural and adjacency lemmas for `satGraph` -/

private theorem mem_satEdges_iff {triAnchor : Bool} {φ : CNF ℕ} {e : ℕ × ℕ} :
    e ∈ satEdges triAnchor φ ↔
      e ∈ anchorEdges triAnchor ∨
      (∃ x ∈ φ.vars, e ∈ varEdges x) ∨
      (∃ i : Fin φ.length, e = (clLeaf i.1, clVert i.1) ∨
        ∃ l ∈ φ[i.1], e = (vVert l.1 (if l.2 then 0 else 4), clVert i.1)) := by
  simp only [satEdges, List.mem_append, List.mem_flatMap, CNF.mem_vars]
  constructor
  · rintro ((he | ⟨c, hc, l, hl, he⟩) | ⟨⟨c, i⟩, hmem, he⟩)
    · exact Or.inl he
    · exact Or.inr (Or.inl ⟨l.1, ⟨c, hc, l.2, hl⟩, he⟩)
    · right; right
      have hget := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
      obtain ⟨hi, hget'⟩ := hget
      dsimp only at hi hget' he
      rw [← hget'] at he
      simp only [clauseEdges, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨l, hl, rfl⟩
      · exact ⟨⟨i, hi⟩, Or.inl rfl⟩
      · exact ⟨⟨i, hi⟩, Or.inr ⟨l, hl, rfl⟩⟩
  · rintro (he | ⟨x, ⟨c, hc, b, hb⟩, he⟩ | ⟨i, rfl | ⟨l, hl, rfl⟩⟩)
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr ⟨c, hc, (x, b), hb, he⟩)
    · exact Or.inr ⟨(φ[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
        by simp [clauseEdges]⟩
    · exact Or.inr ⟨(φ[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
        by simp only [clauseEdges, List.mem_cons, List.mem_map]; exact Or.inr ⟨l, hl, rfl⟩⟩

private theorem mem_satGraph_vertices_iff {triAnchor : Bool} {φ : CNF ℕ} {v : ℕ} :
    v ∈ (satGraph triAnchor φ).vertices ↔
      (v = tVert ∨ v = aVert ∨ (triAnchor = true ∧ v = bVert) ∨ v = cVert ∨ v = dVert) ∨
      (∃ x ∈ φ.vars, ∃ r < 8, v = vVert x r) ∨
      (∃ i : Fin φ.length, v = clVert i.1 ∨ v = clLeaf i.1) := by
  simp only [satGraph, List.mem_flatMap, mem_satEdges_iff, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨e, he | ⟨x, hx, he⟩ | ⟨i, rfl | ⟨l, hl, rfl⟩⟩, rfl | rfl⟩
    · cases triAnchor <;>
        simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at he <;>
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
    · cases triAnchor <;>
        simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at he <;>
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨x, hx, 0, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 0, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 2, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 2, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 4, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 4, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 0, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 2, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 7, by omega, rfl⟩)
    · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl ⟨x, hx, 1, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 1, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 3, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 3, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 5, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 5, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 6, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, 5, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inl rfl⟩)
    · have hlx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨φ[i.1], List.getElem_mem i.2, l.2, hl⟩
      exact Or.inr (Or.inl ⟨l.1, hlx, if l.2 then 0 else 4, by split_ifs <;> omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inl rfl⟩)
  · rintro ((rfl | rfl | ⟨htri, rfl⟩ | rfl | rfl) | ⟨x, hx, r, hr, rfl⟩ | ⟨i, rfl | rfl⟩)
    · exact ⟨(aVert, tVert), Or.inl (by cases triAnchor <;> simp [anchorEdges]), Or.inr rfl⟩
    · exact ⟨(aVert, tVert), Or.inl (by cases triAnchor <;> simp [anchorEdges]), Or.inl rfl⟩
    · subst htri; exact ⟨(aVert, bVert), Or.inl (by simp [anchorEdges]), Or.inr rfl⟩
    · exact ⟨(aVert, cVert), Or.inl (by cases triAnchor <;> simp [anchorEdges]), Or.inr rfl⟩
    · exact ⟨(dVert, tVert), Or.inl (by cases triAnchor <;> simp [anchorEdges]), Or.inl rfl⟩
    · interval_cases r
      · exact ⟨(vVert x 0, tVert), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inl rfl⟩
      · exact ⟨(vVert x 0, vVert x 1), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inr rfl⟩
      · exact ⟨(vVert x 2, vVert x 1), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inl rfl⟩
      · exact ⟨(vVert x 2, vVert x 3), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inr rfl⟩
      · exact ⟨(vVert x 4, vVert x 3), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inl rfl⟩
      · exact ⟨(vVert x 4, vVert x 5), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inr rfl⟩
      · exact ⟨(vVert x 2, vVert x 6), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inr rfl⟩
      · exact ⟨(vVert x 7, vVert x 5), Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩), Or.inl rfl⟩
    · exact ⟨(clLeaf i.1, clVert i.1), Or.inr (Or.inr ⟨i, Or.inl rfl⟩), Or.inr rfl⟩
    · exact ⟨(clLeaf i.1, clVert i.1), Or.inr (Or.inr ⟨i, Or.inl rfl⟩), Or.inl rfl⟩

private def bipartCol (v : ℕ) : Fin 2 :=
  if v = 1 ∨ v = 4 ∨
      (10 ≤ v ∧ (v % 10 = 0 ∨ v % 10 = 2 ∨ v % 10 = 4 ∨ v % 10 = 7 ∨ v % 10 = 9))
  then 0 else 1

private theorem bipartCol_vVert (x r : ℕ) (hr : r < 8) :
    bipartCol (vVert x r) = if r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 7 then 0 else 1 := by
  have hge : 10 ≤ vVert x r := by unfold vVert; omega
  have hne1 : vVert x r ≠ 1 := by omega
  have hne4 : vVert x r ≠ 4 := by omega
  have hmod : vVert x r % 10 = r := by unfold vVert; omega
  have hne9 : r ≠ 9 := by omega
  simp [bipartCol, hge, hne1, hne4, hmod, hne9]

private theorem bipartCol_edge_ne {triAnchor : Bool} {φ : CNF ℕ} {e : ℕ × ℕ}
    (he : e ∈ satEdges triAnchor φ) (hnot : e ≠ (tVert, bVert)) :
    bipartCol e.1 ≠ bipartCol e.2 := by
  rcases mem_satEdges_iff.mp he with hA | ⟨x, -, hV⟩ | ⟨i, rfl | ⟨l, -, rfl⟩⟩
  · cases triAnchor <;>
      simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hA
    · rcases hA with rfl | rfl | rfl <;> decide
    · rcases hA with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact (hnot rfl).elim
      · decide
      · decide
  · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only; rw [bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
    · dsimp only; rw [bipartCol_vVert _ _ (by omega), bipartCol_vVert _ _ (by omega)]; decide
  · dsimp only [bipartCol, clLeaf, clVert]; split_ifs <;> first | decide | omega
  · cases l.2 <;> (dsimp only [bipartCol, vVert, clVert]; split_ifs <;> first | decide | omega)

private theorem satGraph_false_isBipartite (φ : CNF ℕ) :
    (satGraph false φ).induced.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ bipartCol v.1) ?_⟩
  intro u v huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  have hne : ∀ e ∈ satEdges false φ, e ≠ (tVert, bVert) := fun e he hEq ↦ by
    subst hEq
    rcases mem_satEdges_iff.mp he with hA | ⟨x, -, hV⟩ | ⟨i, hC | ⟨l, -, hC⟩⟩
    · simp [anchorEdges, tVert, aVert, bVert, cVert, dVert] at hA
    · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
      rcases hV with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ <;>
        (unfold vVert tVert at h; omega)
    · have := congrArg Prod.fst hC; unfold clLeaf tVert at this; omega
    · have := congrArg Prod.fst hC; unfold vVert tVert at this; omega
  rcases huv.2 with h | h
  · exact bipartCol_edge_ne h (hne _ h)
  · exact (bipartCol_edge_ne h (hne _ h)).symm

private theorem satGraph_true_almostBipartiteVertex {d : ℕ} (hd : 1 ≤ d) (φ : CNF ℕ) :
    IsAlmostBipartiteVertex d (satGraph true φ).induced := by
  have hbV : bVert ∈ (satGraph true φ).vertices :=
    mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  refine ⟨{⟨bVert, hbV⟩}, by simp [hd], ⟨SimpleGraph.Coloring.mk (fun v ↦ bipartCol v.1.1) ?_⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hu' : u.1 ≠ bVert := fun h ↦
    hu (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext h)))
  have hv' : v.1 ≠ bVert := fun h ↦
    hv (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext h)))
  rw [SimpleGraph.induce_adj, Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  rcases huv.2 with h | h
  · exact bipartCol_edge_ne h (fun hEq ↦ hv' (congrArg Prod.snd hEq))
  · exact (bipartCol_edge_ne h (fun hEq ↦ hu' (congrArg Prod.snd hEq))).symm

private theorem satGraph_true_almostBipartiteEdge {d : ℕ} (hd : 1 ≤ d) (φ : CNF ℕ) :
    IsAlmostBipartiteEdge d (satGraph true φ).induced := by
  have htV : tVert ∈ (satGraph true φ).vertices :=
    mem_satGraph_vertices_iff.mpr (Or.inl (Or.inl rfl))
  have hbV : bVert ∈ (satGraph true φ).vertices :=
    mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  refine ⟨{s(⟨tVert, htV⟩, ⟨bVert, hbV⟩)}, by simp [hd],
    ⟨SimpleGraph.Coloring.mk (fun v ↦ bipartCol v.1) ?_⟩⟩
  intro u v huv
  rw [SimpleGraph.deleteEdges_adj] at huv
  obtain ⟨hadj, hnot⟩ := huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
  rcases hadj.2 with h | h
  · refine bipartCol_edge_ne h (fun hEq ↦ hnot ?_)
    have h1 : u = ⟨tVert, htV⟩ := Subtype.ext (congrArg Prod.fst hEq)
    have h2 : v = ⟨bVert, hbV⟩ := Subtype.ext (congrArg Prod.snd hEq)
    simp [h1, h2]
  · refine (bipartCol_edge_ne h (fun hEq ↦ hnot ?_)).symm
    have h1 : v = ⟨tVert, htV⟩ := Subtype.ext (congrArg Prod.fst hEq)
    have h2 : u = ⟨bVert, hbV⟩ := Subtype.ext (congrArg Prod.snd hEq)
    simp [h1, h2, Sym2.eq_swap]

private theorem satGraph_connected {triAnchor : Bool} {φ : CNF ℕ}
    (hne : φ.any List.isEmpty = false) :
    (satGraph triAnchor φ).induced.Connected := by
  have htV : tVert ∈ (satGraph triAnchor φ).vertices :=
    mem_satGraph_vertices_iff.mpr (Or.inl (Or.inl rfl))
  have haV : aVert ∈ (satGraph triAnchor φ).vertices :=
    mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inl rfl)))
  have hedge : ∀ a b : ℕ, (a, b) ∈ satEdges triAnchor φ → a ≠ b →
      ∀ (ha : a ∈ (satGraph triAnchor φ).vertices) (hb : b ∈ (satGraph triAnchor φ).vertices),
        (satGraph triAnchor φ).induced.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun a b h hne' ha hb ↦ by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; exact ⟨hne', Or.inl h⟩
  have hat : (satGraph triAnchor φ).induced.Adj ⟨aVert, haV⟩ ⟨tVert, htV⟩ :=
    hedge aVert tVert (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
      (by decide) haV htV
  have hvarReach : ∀ x (hx : x ∈ φ.vars) (r : ℕ) (hr : r < 8)
      (hv : vVert x r ∈ (satGraph triAnchor φ).vertices),
      (satGraph triAnchor φ).induced.Reachable ⟨vVert x r, hv⟩ ⟨tVert, htV⟩ := by
    intro x hx r hr hv
    have hvM : ∀ k < 8, vVert x k ∈ (satGraph triAnchor φ).vertices := fun k hk ↦
      mem_satGraph_vertices_iff.mpr (Or.inr (Or.inl ⟨x, hx, k, hk, rfl⟩))
    have h0t : (satGraph triAnchor φ).induced.Adj ⟨vVert x 0, hvM 0 (by omega)⟩ ⟨tVert, htV⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert tVert; omega) _ _
    have h01 : (satGraph triAnchor φ).induced.Adj ⟨vVert x 0, hvM 0 (by omega)⟩
        ⟨vVert x 1, hvM 1 (by omega)⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert; omega) _ _
    have h21 : (satGraph triAnchor φ).induced.Adj ⟨vVert x 2, hvM 2 (by omega)⟩
        ⟨vVert x 1, hvM 1 (by omega)⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert; omega) _ _
    have h23 : (satGraph triAnchor φ).induced.Adj ⟨vVert x 2, hvM 2 (by omega)⟩
        ⟨vVert x 3, hvM 3 (by omega)⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert; omega) _ _
    have h45 : (satGraph triAnchor φ).induced.Adj ⟨vVert x 4, hvM 4 (by omega)⟩
        ⟨vVert x 5, hvM 5 (by omega)⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert; omega) _ _
    have h05 : (satGraph triAnchor φ).induced.Adj ⟨vVert x 0, hvM 0 (by omega)⟩
        ⟨vVert x 5, hvM 5 (by omega)⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert; omega) _ _
    have h26 : (satGraph triAnchor φ).induced.Adj ⟨vVert x 2, hvM 2 (by omega)⟩
        ⟨vVert x 6, hvM 6 (by omega)⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert; omega) _ _
    have h75 : (satGraph triAnchor φ).induced.Adj ⟨vVert x 7, hvM 7 (by omega)⟩
        ⟨vVert x 5, hvM 5 (by omega)⟩ :=
      hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
        (by unfold vVert; omega) _ _
    interval_cases r
    · exact h0t.reachable
    · exact h01.symm.reachable.trans h0t.reachable
    · exact h21.reachable.trans (h01.symm.reachable.trans h0t.reachable)
    · exact h23.symm.reachable.trans (h21.reachable.trans (h01.symm.reachable.trans h0t.reachable))
    · exact h45.reachable.trans (h05.symm.reachable.trans h0t.reachable)
    · exact h05.symm.reachable.trans h0t.reachable
    · exact h26.symm.reachable.trans (h21.reachable.trans (h01.symm.reachable.trans h0t.reachable))
    · exact h75.reachable.trans (h05.symm.reachable.trans h0t.reachable)
  have hto : ∀ v : {x // x ∈ (satGraph triAnchor φ).vertices},
      (satGraph triAnchor φ).induced.Reachable v ⟨tVert, htV⟩ := by
    intro v
    rcases mem_satGraph_vertices_iff.mp v.2 with
      (hEq | hEq | ⟨htri, hEq⟩ | hEq | hEq) | ⟨x, hx, r, hr, hEq⟩ | ⟨i, hEq | hEq⟩
    · have : v = ⟨tVert, htV⟩ := Subtype.ext hEq; rw [this]
    · have : v = ⟨aVert, haV⟩ := Subtype.ext hEq; rw [this]; exact hat.reachable
    · have : v = ⟨bVert, hEq ▸ v.2⟩ := Subtype.ext hEq
      rw [this]
      exact (hedge tVert bVert (mem_satEdges_iff.mpr (Or.inl (by subst htri; simp [anchorEdges])))
        (by decide) htV _).symm.reachable
    · have : v = ⟨cVert, hEq ▸ v.2⟩ := Subtype.ext hEq
      rw [this]
      exact (hedge aVert cVert
        (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
        (by decide) haV _).symm.reachable.trans hat.reachable
    · have : v = ⟨dVert, hEq ▸ v.2⟩ := Subtype.ext hEq
      rw [this]
      exact (hedge dVert tVert
        (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
        (by decide) _ htV).reachable
    · have : v = ⟨vVert x r, hEq ▸ v.2⟩ := Subtype.ext hEq
      rw [this]; exact hvarReach x hx r hr _
    · have hnotEmpty : ¬φ[i.1].isEmpty := by
        have h := List.any_eq_false.mp hne φ[i.1] (List.getElem_mem i.2)
        simp [h]
      obtain ⟨l, hl⟩ : ∃ l, l ∈ φ[i.1] := by
        cases hc : φ[i.1] with
        | nil => simp [hc] at hnotEmpty
        | cons a tl => exact ⟨a, by simp⟩
      have hlx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨φ[i.1], List.getElem_mem i.2, l.2, hl⟩
      let r := if l.2 then 0 else 4
      have hr : r < 8 := by dsimp [r]; split_ifs <;> omega
      have hlv : vVert l.1 r ∈ (satGraph triAnchor φ).vertices :=
        mem_satGraph_vertices_iff.mpr (Or.inr (Or.inl ⟨l.1, hlx, r, hr, rfl⟩))
      have : v = ⟨clVert i.1, hEq ▸ v.2⟩ := Subtype.ext hEq
      rw [this]
      have hstep : (satGraph triAnchor φ).induced.Adj ⟨vVert l.1 r, hlv⟩ ⟨clVert i.1, hEq ▸ v.2⟩ :=
        hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inr ⟨i, Or.inr ⟨l, hl, rfl⟩⟩)))
          (by simp only [vVert, clVert]; split_ifs <;> omega) _ _
      exact hstep.symm.reachable.trans (hvarReach l.1 hlx r hr hlv)
    · have hclV : clVert i.1 ∈ (satGraph triAnchor φ).vertices :=
        mem_satGraph_vertices_iff.mpr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      have hnotEmpty : ¬φ[i.1].isEmpty := by
        have h := List.any_eq_false.mp hne φ[i.1] (List.getElem_mem i.2)
        simp [h]
      obtain ⟨l, hl⟩ : ∃ l, l ∈ φ[i.1] := by
        cases hc : φ[i.1] with
        | nil => simp [hc] at hnotEmpty
        | cons a tl => exact ⟨a, by simp⟩
      have hlx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨φ[i.1], List.getElem_mem i.2, l.2, hl⟩
      let r := if l.2 then 0 else 4
      have hr : r < 8 := by dsimp [r]; split_ifs <;> omega
      have hlv : vVert l.1 r ∈ (satGraph triAnchor φ).vertices :=
        mem_satGraph_vertices_iff.mpr (Or.inr (Or.inl ⟨l.1, hlx, r, hr, rfl⟩))
      have : v = ⟨clLeaf i.1, hEq ▸ v.2⟩ := Subtype.ext hEq
      rw [this]
      have h1 : (satGraph triAnchor φ).induced.Adj ⟨clLeaf i.1, hEq ▸ v.2⟩ ⟨clVert i.1, hclV⟩ :=
        hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
          (by unfold clLeaf clVert; omega) _ _
      have h2 : (satGraph triAnchor φ).induced.Adj ⟨vVert l.1 r, hlv⟩ ⟨clVert i.1, hclV⟩ :=
        hedge _ _ (mem_satEdges_iff.mpr (Or.inr (Or.inr ⟨i, Or.inr ⟨l, hl, rfl⟩⟩)))
          (by simp only [vVert, clVert]; split_ifs <;> omega) _ _
      exact h1.reachable.trans (h2.symm.reachable.trans (hvarReach l.1 hlx r hr hlv))
  exact { preconnected := fun u v ↦ (hto u).trans (hto v).symm, nonempty := ⟨⟨tVert, htV⟩⟩ }

private theorem vVert_inj {x₁ r₁ x₂ r₂ : ℕ} (hr₁ : r₁ < 8) (hr₂ : r₂ < 8)
    (h : vVert x₁ r₁ = vVert x₂ r₂) : x₁ = x₂ ∧ r₁ = r₂ := by
  unfold vVert at h; omega

private theorem adj_leaf_of_satEdges {triAnchor : Bool} {φ : CNF ℕ} {v w : ℕ}
    (h : (satGraph triAnchor φ).toSimpleGraph.Adj v w) :
    (v = cVert → w = aVert) ∧
    (v = dVert → w = tVert) ∧
    (∀ x, v = vVert x 6 → w = vVert x 2) ∧
    (∀ x, v = vVert x 7 → w = vVert x 5) ∧
    (∀ x, v = vVert x 1 → w = vVert x 0 ∨ w = vVert x 2) ∧
    (∀ x, v = vVert x 3 → w = vVert x 2 ∨ w = vVert x 4) ∧
    (∀ x, v = vVert x 2 → w = vVert x 1 ∨ w = vVert x 3 ∨ w = vVert x 6) ∧
    (∀ x, v = vVert x 5 → w = vVert x 0 ∨ w = vVert x 4 ∨ w = vVert x 7) ∧
    (∀ i, v = clLeaf i → w = clVert i) ∧
    (∀ i : Fin φ.length, v = clVert i.1 →
      w = clLeaf i.1 ∨ ∃ l ∈ φ[i.1], w = vVert l.1 (if l.2 then 0 else 4)) := by
  rw [Graph.toSimpleGraph_adj] at h
  rcases h with ⟨_, he | he⟩
  · rcases mem_satEdges_iff.mp he with hA | ⟨x', -, hV⟩ | ⟨i', hC | ⟨l, hl, hC⟩⟩
    · cases triAnchor
      · simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hA
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          intro _ h <;> dsimp only [aVert, dVert, vVert, clVert, clLeaf] at h <;> omega
      · simp only [anchorEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hA
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          intro _ h <;> dsimp only [tVert, aVert, dVert, vVert, clVert, clLeaf] at h <;> omega
    · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
      rcases hV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨fun h ↦ by dsimp only [vVert, cVert] at h; omega,
          fun h ↦ by dsimp only [vVert, dVert] at h; omega,
          fun x h ↦ by dsimp only [vVert] at h; omega,
          fun x h ↦ by
            dsimp only [vVert] at h
            first | omega | (have hx : x = x' := (by omega); subst hx; rfl),
          fun x h ↦ by dsimp only [vVert] at h; omega,
          fun x h ↦ by dsimp only [vVert] at h; omega,
          fun x h ↦ by
            dsimp only [vVert] at h
            first | omega | (have hx : x = x' := (by omega); subst hx; simp),
          fun x h ↦ by dsimp only [vVert] at h; omega,
          fun i h ↦ by dsimp only [vVert, clLeaf] at h; omega,
          fun i h ↦ by dsimp only [vVert, clVert] at h; omega⟩
    · rcases Prod.mk.inj hC with ⟨rfl, rfl⟩
      refine ⟨fun h ↦ by dsimp only [clLeaf, cVert] at h; omega,
        fun h ↦ by dsimp only [clLeaf, dVert] at h; omega,
        fun x h ↦ by dsimp only [clLeaf, vVert] at h; omega,
        fun x h ↦ by dsimp only [clLeaf, vVert] at h; omega,
        fun x h ↦ by dsimp only [clLeaf, vVert] at h; omega,
        fun x h ↦ by dsimp only [clLeaf, vVert] at h; omega,
        fun x h ↦ by dsimp only [clLeaf, vVert] at h; omega,
        fun x h ↦ by dsimp only [clLeaf, vVert] at h; omega,
        fun i h ↦ by dsimp only [clLeaf] at h; have hi : i = i'.1 := (by omega); subst hi; rfl,
        fun i h ↦ by dsimp only [clLeaf, clVert] at h; omega⟩
    · rcases Prod.mk.inj hC with ⟨rfl, rfl⟩
      refine ⟨fun h ↦ by dsimp only [vVert, cVert] at h; split_ifs at h <;> omega,
        fun h ↦ by dsimp only [vVert, dVert] at h; split_ifs at h <;> omega,
        fun x h ↦ by dsimp only [vVert] at h; split_ifs at h <;> omega,
        fun x h ↦ by dsimp only [vVert] at h; split_ifs at h <;> omega,
        fun x h ↦ by dsimp only [vVert] at h; split_ifs at h <;> omega,
        fun x h ↦ by dsimp only [vVert] at h; split_ifs at h <;> omega,
        fun x h ↦ by dsimp only [vVert] at h; split_ifs at h <;> omega,
        fun x h ↦ by dsimp only [vVert] at h; split_ifs at h <;> omega,
        fun i h ↦ by dsimp only [vVert, clLeaf] at h; split_ifs at h <;> omega,
        fun i h ↦ by dsimp only [vVert, clVert] at h; split_ifs at h <;> omega⟩
  · rcases mem_satEdges_iff.mp he with hA | ⟨x', -, hV⟩ | ⟨i', hC | ⟨l, hl, hC⟩⟩
    · cases triAnchor
      · simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hA
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          intro _ h <;> dsimp only [tVert, cVert, vVert, clVert, clLeaf] at h <;> omega
      · simp only [anchorEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hA
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          intro _ h <;> dsimp only [tVert, bVert, cVert, vVert, clVert, clLeaf] at h <;> omega
    · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
      rcases hV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨fun h ↦ by dsimp only [vVert, tVert, cVert] at h; omega,
          fun h ↦ by dsimp only [vVert, tVert, dVert] at h; omega,
          fun x h ↦ by
            dsimp only [vVert, tVert] at h
            first | omega | (have hx : x = x' := (by omega); subst hx; rfl),
          fun x h ↦ by dsimp only [vVert, tVert] at h; omega,
          fun x h ↦ by
            dsimp only [vVert, tVert] at h
            first | omega | (have hx : x = x' := (by omega); subst hx; simp),
          fun x h ↦ by
            dsimp only [vVert, tVert] at h
            first | omega | (have hx : x = x' := (by omega); subst hx; simp),
          fun x h ↦ by dsimp only [vVert, tVert] at h; omega,
          fun x h ↦ by
            dsimp only [vVert, tVert] at h
            first | omega | (have hx : x = x' := (by omega); subst hx; simp),
          fun i h ↦ by dsimp only [vVert, tVert, clLeaf] at h; omega,
          fun i h ↦ by dsimp only [vVert, tVert, clVert] at h; omega⟩
    · rcases Prod.mk.inj hC with ⟨rfl, rfl⟩
      refine ⟨fun h ↦ by dsimp only [clVert, cVert] at h; omega,
        fun h ↦ by dsimp only [clVert, dVert] at h; omega,
        fun x h ↦ by dsimp only [clVert, vVert] at h; omega,
        fun x h ↦ by dsimp only [clVert, vVert] at h; omega,
        fun x h ↦ by dsimp only [clVert, vVert] at h; omega,
        fun x h ↦ by dsimp only [clVert, vVert] at h; omega,
        fun x h ↦ by dsimp only [clVert, vVert] at h; omega,
        fun x h ↦ by dsimp only [clVert, vVert] at h; omega,
        fun i h ↦ by dsimp only [clVert, clLeaf] at h; omega,
        fun i h ↦ by
          dsimp only [clVert] at h
          have hi : i.1 = i'.1 := by omega
          left; rw [hi]⟩
    · rcases Prod.mk.inj hC with ⟨rfl, rfl⟩
      refine ⟨fun h ↦ by unfold clVert cVert at h; omega,
        fun h ↦ by unfold clVert dVert at h; omega,
        fun x h ↦ by unfold clVert vVert at h; omega,
        fun x h ↦ by unfold clVert vVert at h; omega,
        fun x h ↦ by unfold clVert vVert at h; omega,
        fun x h ↦ by unfold clVert vVert at h; omega,
        fun x h ↦ by unfold clVert vVert at h; omega,
        fun x h ↦ by unfold clVert vVert at h; omega,
        fun i h ↦ by unfold clVert clLeaf at h; omega,
        fun i h ↦ by
          unfold clVert at h
          have hiEq : i = i' := Fin.ext (by omega)
          subst hiEq; exact Or.inr ⟨l, hl, rfl⟩⟩

private theorem hasKRoleColoring_two_iff_roleK2Loop_satGraph {φ : CNF ℕ}
    (hne : φ.any List.isEmpty = false) :
    HasKRoleColoring (satGraph true φ).induced 2 ↔
      HasRRoleColoring (satGraph true φ).induced roleK2Loop := by
  classical
  constructor
  · rintro ⟨α, hα⟩
    let R := inducedRoleGraph (satGraph true φ).induced α
    have hR : IsRRoleColoring (satGraph true φ).induced R α := hα.isRRoleColoring_inducedRoleGraph
    have hRconn : R.Connected := hα.connected_inducedRoleGraph (satGraph_connected hne)
    have htV : tVert ∈ (satGraph true φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inl rfl))
    have haV : aVert ∈ (satGraph true φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inl rfl)))
    have hbV : bVert ∈ (satGraph true φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hcV : cVert ∈ (satGraph true φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hNc : (satGraph true φ).induced.neighborSet ⟨cVert, hcV⟩ = {⟨aVert, haV⟩} := by
      ext ⟨x, hx⟩
      simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Set.mem_singleton_iff,
        Subtype.ext_iff]
      constructor
      · intro h; exact (adj_leaf_of_satEdges h).1 rfl
      · rintro rfl
        rw [Graph.toSimpleGraph_adj]
        exact ⟨by simp [cVert, aVert],
          Or.inr (mem_satEdges_iff.mpr (Or.inl (by simp [anchorEdges])))⟩
    let c0 := α ⟨aVert, haV⟩
    let c1 := α ⟨cVert, hcV⟩
    have hRN1 : R.neighborSet c1 = {c0} :=
      hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton hNc
    have hne01 : c1 ≠ c0 := R.ne_of_neighborSet_eq_singleton hRconn hRN1
    have h0loop : R.Adj c0 c0 := by
      by_contra hno
      have hloopless : ∀ x : Fin 2, ¬R.Adj x x := fun x ↦ by
        have hx : x = c0 ∨ x = c1 := by
          have := x.isLt; have := c0.isLt; have := c1.isLt
          have : c1.val ≠ c0.val := fun h ↦ hne01 (Fin.ext h)
          rcases (by omega : x.val = c0.val ∨ x.val = c1.val) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hx with rfl | rfl
        · exact hno
        · intro h; exact hne01 (Set.mem_singleton_iff.mp (hRN1 ▸ h))
      have hat : (satGraph true φ).induced.Adj ⟨aVert, haV⟩ ⟨tVert, htV⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨by simp [aVert, tVert],
          Or.inl (mem_satEdges_iff.mpr (Or.inl (by simp [anchorEdges])))⟩
      have hab : (satGraph true φ).induced.Adj ⟨aVert, haV⟩ ⟨bVert, hbV⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨by simp [aVert, bVert],
          Or.inl (mem_satEdges_iff.mpr (Or.inl (by simp [anchorEdges])))⟩
      have htb : (satGraph true φ).induced.Adj ⟨tVert, htV⟩ ⟨bVert, hbV⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨by simp [tVert, bVert],
          Or.inl (mem_satEdges_iff.mpr (Or.inl (by simp [anchorEdges])))⟩
      have e1 : (α ⟨aVert, haV⟩).val ≠ (α ⟨tVert, htV⟩).val :=
        fun h ↦ hloopless _ ⟨_, _, hat, rfl, (Fin.ext h).symm⟩
      have e2 : (α ⟨aVert, haV⟩).val ≠ (α ⟨bVert, hbV⟩).val :=
        fun h ↦ hloopless _ ⟨_, _, hab, rfl, (Fin.ext h).symm⟩
      have e3 : (α ⟨tVert, htV⟩).val ≠ (α ⟨bVert, hbV⟩).val :=
        fun h ↦ hloopless _ ⟨_, _, htb, rfl, (Fin.ext h).symm⟩
      have := (α ⟨aVert, haV⟩).isLt; have := (α ⟨tVert, htV⟩).isLt; have := (α ⟨bVert, hbV⟩).isLt
      omega
    let π : Fin 2 → Fin 2 := fun x ↦ if x = c0 then 0 else 1
    have hπ0 : π c0 = 0 := by simp [π]
    have hπ1 : π c1 = 1 := by simp [π, hne01]
    have hπ_bij : ∀ x : Fin 2, (π x = 0 ↔ x = c0) ∧ (π x = 1 ↔ x = c1) := fun x ↦ by
      have := x.isLt; have := c0.isLt; have := c1.isLt
      have hne' : c1.val ≠ c0.val := fun h ↦ hne01 (Fin.ext h)
      by_cases hx : x = c0
      · subst hx; simp [π, hne01.symm]
      · have hx1 : x = c1 := Fin.ext (by have : x.val ≠ c0.val := fun h ↦ hx (Fin.ext h); omega)
        subst hx1; simp [π, hne01]
    refine ⟨π ∘ α, ?_, ?_⟩
    · intro d
      fin_cases d
      · exact ⟨⟨aVert, haV⟩, hπ0⟩
      · exact ⟨⟨cVert, hcV⟩, hπ1⟩
    · intro v
      ext d
      simp only [Set.mem_image, Function.comp_apply, RoleGraph.mem_neighborSet]
      have hR' := hR.2 v
      by_cases hv : α v = c0
      · have hπv : π (α v) = 0 := by rw [hv, hπ0]
        rw [hπv]
        have h01 : R.Adj c0 c1 := R.symm (by change c0 ∈ R.neighborSet c1; rw [hRN1]; rfl)
        constructor
        · intro _; exact Or.inl rfl
        · intro _
          fin_cases d
          · have hmem : c0 ∈ α '' (satGraph true φ).induced.neighborSet v := by
              rw [hR', hv]; exact h0loop
            obtain ⟨w, hw, hαw⟩ := hmem
            exact ⟨w, hw, by rw [hαw, hπ0]; rfl⟩
          · have hmem : c1 ∈ α '' (satGraph true φ).induced.neighborSet v := by
              rw [hR', hv]; exact h01
            obtain ⟨w, hw, hαw⟩ := hmem
            exact ⟨w, hw, by rw [hαw, hπ1]; rfl⟩
      · have hv1 : α v = c1 := (hπ_bij (α v)).2.mp (by simp [π, hv])
        have hπv : π (α v) = 1 := by rw [hv1, hπ1]
        rw [hπv]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hmem : α w ∈ R.neighborSet c1 := by
            rw [← hv1, ← hR']; exact ⟨w, hw, rfl⟩
          rw [hRN1, Set.mem_singleton_iff] at hmem
          rw [hmem, hπ0]; exact Or.inr rfl
        · rintro (h10 | rfl)
          · exact absurd h10 (by decide)
          · have hmem : c0 ∈ α '' (satGraph true φ).induced.neighborSet v := by
              rw [hR', hv1, hRN1]; rfl
            obtain ⟨w, hw, hαw⟩ := hmem
            exact ⟨w, hw, by rw [hαw, hπ0]⟩
  · exact fun h ↦ h.imp fun _ h' ↦ h'.isKRoleColoring

private theorem satGraph_roleK2Loop_iff {triAnchor : Bool} {φ : CNF ℕ} :
    HasRRoleColoring (satGraph triAnchor φ).induced roleK2Loop ↔ φ ∈ SAT := by
  classical
  have hedge : ∀ a b : ℕ, (a, b) ∈ satEdges triAnchor φ → a ≠ b →
      ∀ (ha : a ∈ (satGraph triAnchor φ).vertices) (hb : b ∈ (satGraph triAnchor φ).vertices),
        (satGraph triAnchor φ).induced.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun a b h hne' ha hb ↦ by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; exact ⟨hne', Or.inl h⟩
  have hvM : ∀ x ∈ φ.vars, ∀ r < 8, vVert x r ∈ (satGraph triAnchor φ).vertices := fun x hx r hr ↦
    mem_satGraph_vertices_iff.mpr (Or.inr (Or.inl ⟨x, hx, r, hr, rfl⟩))
  have hclV : ∀ i : Fin φ.length, clVert i.1 ∈ (satGraph triAnchor φ).vertices := fun i ↦
    mem_satGraph_vertices_iff.mpr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
  have hclL : ∀ i : Fin φ.length, clLeaf i.1 ∈ (satGraph triAnchor φ).vertices := fun i ↦
    mem_satGraph_vertices_iff.mpr (Or.inr (Or.inr ⟨i, Or.inr rfl⟩))
  constructor
  · -- Backward: `roleK2Loop`-role coloring yields a satisfying assignment.
    rintro ⟨α, hR⟩
    have hleaf_force : ∀ (u w : {v // v ∈ (satGraph triAnchor φ).vertices}),
        (satGraph triAnchor φ).induced.neighborSet u = {w} → α u = 1 ∧ α w = 0 := by
      intro u w hNu
      have hS := hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton hNu
      have hu1 : α u = 1 := by
        by_contra hu0
        have : α u = 0 := by
          have := (α u).isLt; have : (α u).val ≠ 1 := fun h ↦ hu0 (Fin.ext h)
          exact Fin.ext (by omega)
        rw [this, roleK2Loop_neighborSet_zero] at hS
        have h0in : (0 : Fin 2) ∈ ({α w} : Set (Fin 2)) := hS ▸ Set.mem_univ 0
        have h1in : (1 : Fin 2) ∈ ({α w} : Set (Fin 2)) := hS ▸ Set.mem_univ 1
        exact absurd ((Set.mem_singleton_iff.mp h0in).trans (Set.mem_singleton_iff.mp h1in).symm)
          (by decide)
      rw [hu1, roleK2Loop_neighborSet_one] at hS
      exact ⟨hu1, (Set.singleton_eq_singleton_iff.mp hS).symm⟩
    have hvar_opp : ∀ x (hx : x ∈ φ.vars),
        α ⟨vVert x 0, hvM x hx 0 (by omega)⟩ ≠ α ⟨vVert x 4, hvM x hx 4 (by omega)⟩ := by
      intro x hx hEq
      have hN6 : (satGraph triAnchor φ).induced.neighborSet ⟨vVert x 6, hvM x hx 6 (by omega)⟩ =
          {⟨vVert x 2, hvM x hx 2 (by omega)⟩} := by
        ext ⟨z, hz⟩
        simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Set.mem_singleton_iff,
          Subtype.ext_iff]
        constructor
        · intro h; exact (adj_leaf_of_satEdges h).2.2.1 x rfl
        · rintro rfl
          rw [Graph.toSimpleGraph_adj]
          exact ⟨by unfold vVert; omega,
            Or.inr (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))⟩
      have hN7 : (satGraph triAnchor φ).induced.neighborSet ⟨vVert x 7, hvM x hx 7 (by omega)⟩ =
          {⟨vVert x 5, hvM x hx 5 (by omega)⟩} := by
        ext ⟨z, hz⟩
        simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Set.mem_singleton_iff,
          Subtype.ext_iff]
        constructor
        · intro h; exact (adj_leaf_of_satEdges h).2.2.2.1 x rfl
        · rintro rfl
          rw [Graph.toSimpleGraph_adj]
          exact ⟨by unfold vVert; omega,
            Or.inl (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))⟩
      have ⟨hα6, hα2⟩ := hleaf_force _ _ hN6
      have ⟨hα7, hα5⟩ := hleaf_force _ _ hN7
      by_cases h0 : α ⟨vVert x 0, hvM x hx 0 (by omega)⟩ = 0
      · -- Both `u₀` and `u₄` have color `0`, forcing `u₁ = u₃ = 1`, starving `u₂` of color `0`!
        have h4 : α ⟨vVert x 4, hvM x hx 4 (by omega)⟩ = 0 := hEq.symm.trans h0
        have hα1 : α ⟨vVert x 1, hvM x hx 1 (by omega)⟩ = 1 := by
          by_contra h10
          have h1 : α ⟨vVert x 1, hvM x hx 1 (by omega)⟩ = 0 := by
            have := (α ⟨vVert x 1, hvM x hx 1 (by omega)⟩).isLt
            have : (α ⟨vVert x 1, hvM x hx 1 (by omega)⟩).val ≠ 1 := fun h ↦ h10 (Fin.ext h)
            exact Fin.ext (by omega)
          have hmem : (1 : Fin 2) ∈
              α '' (satGraph triAnchor φ).induced.neighborSet
                ⟨vVert x 1, hvM x hx 1 (by omega)⟩ := by
            rw [hR.2, h1, roleK2Loop_neighborSet_zero]; trivial
          obtain ⟨w, hw, hαw⟩ := hmem
          rcases (adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.1 x rfl with hw0 | hw2
          · have : w = ⟨vVert x 0, hvM x hx 0 (by omega)⟩ := Subtype.ext hw0
            rw [this, h0] at hαw; exact absurd hαw (by decide)
          · have : w = ⟨vVert x 2, hvM x hx 2 (by omega)⟩ := Subtype.ext hw2
            rw [this, hα2] at hαw; exact absurd hαw (by decide)
        have hα3 : α ⟨vVert x 3, hvM x hx 3 (by omega)⟩ = 1 := by
          by_contra h30
          have h3 : α ⟨vVert x 3, hvM x hx 3 (by omega)⟩ = 0 := by
            have := (α ⟨vVert x 3, hvM x hx 3 (by omega)⟩).isLt
            have : (α ⟨vVert x 3, hvM x hx 3 (by omega)⟩).val ≠ 1 := fun h ↦ h30 (Fin.ext h)
            exact Fin.ext (by omega)
          have hmem : (1 : Fin 2) ∈
              α '' (satGraph triAnchor φ).induced.neighborSet
                ⟨vVert x 3, hvM x hx 3 (by omega)⟩ := by
            rw [hR.2, h3, roleK2Loop_neighborSet_zero]; trivial
          obtain ⟨w, hw, hαw⟩ := hmem
          rcases (adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.2.1 x rfl with hw2 | hw4
          · have : w = ⟨vVert x 2, hvM x hx 2 (by omega)⟩ := Subtype.ext hw2
            rw [this, hα2] at hαw; exact absurd hαw (by decide)
          · have : w = ⟨vVert x 4, hvM x hx 4 (by omega)⟩ := Subtype.ext hw4
            rw [this, h4] at hαw; exact absurd hαw (by decide)
        have hmem : (0 : Fin 2) ∈
            α '' (satGraph triAnchor φ).induced.neighborSet ⟨vVert x 2, hvM x hx 2 (by omega)⟩ := by
          rw [hR.2, hα2, roleK2Loop_neighborSet_zero]; trivial
        obtain ⟨w, hw, hαw⟩ := hmem
        rcases (adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.2.2.1 x rfl with
          hw1 | hw3 | hw6
        · have : w = ⟨vVert x 1, hvM x hx 1 (by omega)⟩ := Subtype.ext hw1
          rw [this, hα1] at hαw; exact absurd hαw (by decide)
        · have : w = ⟨vVert x 3, hvM x hx 3 (by omega)⟩ := Subtype.ext hw3
          rw [this, hα3] at hαw; exact absurd hαw (by decide)
        · have : w = ⟨vVert x 6, hvM x hx 6 (by omega)⟩ := Subtype.ext hw6
          rw [this, hα6] at hαw; exact absurd hαw (by decide)
      · -- Both `u₀` and `u₄` have color `1`, starving `u₅` of color `0`!
        have h01 : α ⟨vVert x 0, hvM x hx 0 (by omega)⟩ = 1 := by
          have := (α ⟨vVert x 0, hvM x hx 0 (by omega)⟩).isLt
          have : (α ⟨vVert x 0, hvM x hx 0 (by omega)⟩).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          exact Fin.ext (by omega)
        have h41 : α ⟨vVert x 4, hvM x hx 4 (by omega)⟩ = 1 := hEq.symm.trans h01
        have hmem : (0 : Fin 2) ∈
            α '' (satGraph triAnchor φ).induced.neighborSet ⟨vVert x 5, hvM x hx 5 (by omega)⟩ := by
          rw [hR.2, hα5, roleK2Loop_neighborSet_zero]; trivial
        obtain ⟨w, hw, hαw⟩ := hmem
        rcases (adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.2.2.2.1 x rfl with
          hw0 | hw4 | hw7
        · have : w = ⟨vVert x 0, hvM x hx 0 (by omega)⟩ := Subtype.ext hw0
          rw [this, h01] at hαw; exact absurd hαw (by decide)
        · have : w = ⟨vVert x 4, hvM x hx 4 (by omega)⟩ := Subtype.ext hw4
          rw [this, h41] at hαw; exact absurd hαw (by decide)
        · have : w = ⟨vVert x 7, hvM x hx 7 (by omega)⟩ := Subtype.ext hw7
          rw [this, hα7] at hαw; exact absurd hαw (by decide)
    let σ : ℕ → Bool := fun x ↦
      if hx : x ∈ φ.vars then decide (α ⟨vVert x 0, hvM x hx 0 (by omega)⟩ = 0) else false
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hNl : (satGraph triAnchor φ).induced.neighborSet ⟨clLeaf i, hclL ⟨i, hi⟩⟩ =
        {⟨clVert i, hclV ⟨i, hi⟩⟩} := by
      ext ⟨z, hz⟩
      simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Set.mem_singleton_iff,
        Subtype.ext_iff]
      constructor
      · intro h; exact (adj_leaf_of_satEdges h).2.2.2.2.2.2.2.2.1 i rfl
      · rintro rfl
        rw [Graph.toSimpleGraph_adj]
        exact ⟨by unfold clLeaf clVert; omega,
          Or.inl (mem_satEdges_iff.mpr (Or.inr (Or.inr ⟨⟨i, hi⟩, Or.inl rfl⟩)))⟩
    have ⟨hαL, hαC⟩ := hleaf_force _ _ hNl
    have hmem : (0 : Fin 2) ∈
        α '' (satGraph triAnchor φ).induced.neighborSet ⟨clVert i, hclV ⟨i, hi⟩⟩ := by
      rw [hR.2, hαC, roleK2Loop_neighborSet_zero]; trivial
    obtain ⟨w, hw, hαw⟩ := hmem
    rcases (adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.2.2.2.2.2 ⟨i, hi⟩ rfl with
      hwL | ⟨l, hl, hwl⟩
    · have : w = ⟨clLeaf i, hclL ⟨i, hi⟩⟩ := Subtype.ext hwL
      rw [this, hαL] at hαw; exact absurd hαw (by decide)
    · rw [Clause.eval_eq_true_iff]
      refine ⟨l, hl, ?_⟩
      have hlx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨φ[i], List.getElem_mem hi, l.2, hl⟩
      cases hsign : l.2
      · simp only [hsign, Bool.false_eq_true, ↓reduceIte] at hwl
        have : w = ⟨vVert l.1 4, hvM l.1 hlx 4 (by omega)⟩ := Subtype.ext hwl
        rw [this] at hαw
        have h0ne : α ⟨vVert l.1 0, hvM l.1 hlx 0 (by omega)⟩ ≠ 0 := fun h0 ↦
          hvar_opp l.1 hlx (h0.trans hαw.symm)
        simp [σ, hlx, h0ne]
      · simp only [hsign, ↓reduceIte] at hwl
        have : w = ⟨vVert l.1 0, hvM l.1 hlx 0 (by omega)⟩ := Subtype.ext hwl
        rw [this] at hαw
        simp [σ, hlx, hαw]
  · -- Forward: a satisfying assignment `σ` yields a valid `roleK2Loop`-role coloring.
    rintro ⟨σ, hσ⟩
    let α : {v // v ∈ (satGraph triAnchor φ).vertices} → Fin 2 := fun v ↦
      if v.1 < 10 then
        if v.1 = 0 ∨ v.1 = 1 then 0 else 1
      else
        let x := v.1 / 10 - 1
        let r := v.1 % 10
        if r = 0 then if σ x then 0 else 1
        else if r = 1 then if σ x then 1 else 0
        else if r = 2 then 0
        else if r = 3 then if σ x then 0 else 1
        else if r = 4 then if σ x then 1 else 0
        else if r = 5 then 0
        else if r = 8 then 0
        else 1
    have htV : tVert ∈ (satGraph triAnchor φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inl rfl))
    have haV : aVert ∈ (satGraph triAnchor φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inl rfl)))
    have hcV : cVert ∈ (satGraph triAnchor φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hdV : dVert ∈ (satGraph triAnchor φ).vertices :=
      mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have hαt : ∀ hv, α ⟨tVert, hv⟩ = 0 := fun hv ↦ by simp [α, tVert]
    have hαa : ∀ hv, α ⟨aVert, hv⟩ = 0 := fun hv ↦ by simp [α, aVert]
    have hαb : ∀ hv, α ⟨bVert, hv⟩ = 1 := fun hv ↦ by simp [α, bVert]
    have hαc : ∀ hv, α ⟨cVert, hv⟩ = 1 := fun hv ↦ by simp [α, cVert]
    have hαd : ∀ hv, α ⟨dVert, hv⟩ = 1 := fun hv ↦ by simp [α, dVert]
    have hαv : ∀ (x r : ℕ) (hr : r < 8) (hv : vVert x r ∈ (satGraph triAnchor φ).vertices),
        α ⟨vVert x r, hv⟩ =
          if r = 0 then if σ x then 0 else 1
          else if r = 1 then if σ x then 1 else 0
          else if r = 2 then 0
          else if r = 3 then if σ x then 0 else 1
          else if r = 4 then if σ x then 1 else 0
          else if r = 5 then 0
          else 1 := fun x r hr hv ↦ by
      have hge : ¬(vVert x r < 10) := by unfold vVert; omega
      have hdiv : vVert x r / 10 - 1 = x := by unfold vVert; omega
      have hmod : vVert x r % 10 = r := by unfold vVert; omega
      have hne8 : r ≠ 8 := by omega
      simp [α, hge, hdiv, hmod, hne8]
    have hαclV : ∀ (i : ℕ) (hv : clVert i ∈ (satGraph triAnchor φ).vertices),
        α ⟨clVert i, hv⟩ = 0 := fun i hv ↦ by
      have hge : ¬(clVert i < 10) := by unfold clVert; omega
      have hmod : clVert i % 10 = 8 := by unfold clVert; omega
      simp [α, hge, hmod]
    have hαclL : ∀ (i : ℕ) (hv : clLeaf i ∈ (satGraph triAnchor φ).vertices),
        α ⟨clLeaf i, hv⟩ = 1 := fun i hv ↦ by
      have hge : ¬(clLeaf i < 10) := by unfold clLeaf; omega
      have hmod : clLeaf i % 10 = 9 := by unfold clLeaf; omega
      simp [α, hge, hmod]
    -- To verify `α '' N(v) = N_R(α v)` when `α v = 0`, exhibit a color-0 and color-1 neighbor.
    have hrole0 : ∀ v : {x // x ∈ (satGraph triAnchor φ).vertices}, α v = 0 →
        (∃ w, (satGraph triAnchor φ).induced.Adj v w ∧ α w = 0) →
        (∃ w, (satGraph triAnchor φ).induced.Adj v w ∧ α w = 1) →
        α '' (satGraph triAnchor φ).induced.neighborSet v = roleK2Loop.neighborSet (α v) := by
      intro v hv0 h0 h1
      rw [hv0, roleK2Loop_neighborSet_zero]
      ext c
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_univ, iff_true]
      fin_cases c
      · exact h0
      · exact h1
    -- To verify `α '' N(v) = N_R(α v)` when `α v = 1`, show `N(v)` nonempty & all color `0`.
    have hrole1 : ∀ v : {x // x ∈ (satGraph triAnchor φ).vertices}, α v = 1 →
        (∃ w, (satGraph triAnchor φ).induced.Adj v w) →
        (∀ w, (satGraph triAnchor φ).induced.Adj v w → α w = 0) →
        α '' (satGraph triAnchor φ).induced.neighborSet v = roleK2Loop.neighborSet (α v) := by
      intro v hv1 ⟨w₀, hw₀⟩ hall
      rw [hv1, roleK2Loop_neighborSet_one]
      ext c
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hall w hw
      · rintro rfl; exact ⟨w₀, hw₀, hall w₀ hw₀⟩
    -- Neighbors of `vVert x 0` or `vVert x 4` outside the variable gadget are `tVert`/`clVert i`.
    have hadj_u0_all : ∀ x (hx : x ∈ φ.vars) (w : {z // z ∈ (satGraph triAnchor φ).vertices}),
        (satGraph triAnchor φ).induced.Adj ⟨vVert x 0, hvM x hx 0 (by omega)⟩ w →
        w.1 = tVert ∨ w.1 = vVert x 1 ∨ w.1 = vVert x 5 ∨ ∃ i, w.1 = clVert i := by
      intro x hx w hw
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hw
      rcases hw.2 with h | h
      · rcases mem_satEdges_iff.mp h with hA | ⟨x', -, hV⟩ | ⟨i, hC | ⟨l, -, hC⟩⟩
        · cases triAnchor
          · simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, Prod.mk.injEq] at hA
            rcases hA with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              (dsimp only [vVert, aVert, dVert] at h1; omega)
          · simp only [anchorEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hA
            rcases hA with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              (dsimp only [vVert, aVert, tVert, dVert] at h1; omega)
        · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
          rcases hV with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (dsimp only [vVert] at h1; try omega)
          · have hx' : x = x' := (by omega); subst hx'; exact Or.inr (Or.inl h2)
          · have hx' : x = x' := (by omega); subst hx'; exact Or.inr (Or.inr (Or.inl h2))
        · have h1 := congrArg Prod.fst hC; dsimp only [vVert, clLeaf] at h1; omega
        · exact Or.inr (Or.inr (Or.inr ⟨i.1, congrArg Prod.snd hC⟩))
      · rcases mem_satEdges_iff.mp h with hA | ⟨x', -, hV⟩ | ⟨i, hC | ⟨l, -, hC⟩⟩
        · cases triAnchor
          · simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, Prod.mk.injEq] at hA
            rcases hA with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              (dsimp only [vVert, tVert, cVert] at h2; omega)
          · simp only [anchorEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hA
            rcases hA with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              (dsimp only [vVert, tVert, bVert, cVert] at h2; omega)
        · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
          rcases hV with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
              ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            (dsimp only [vVert, tVert] at h2; omega)
        · have h2 := congrArg Prod.snd hC; dsimp only [vVert, clVert] at h2; omega
        · have h2 := congrArg Prod.snd hC; dsimp only [vVert, clVert] at h2; omega
    have hadj_u4_all : ∀ x (hx : x ∈ φ.vars) (w : {z // z ∈ (satGraph triAnchor φ).vertices}),
        (satGraph triAnchor φ).induced.Adj ⟨vVert x 4, hvM x hx 4 (by omega)⟩ w →
        w.1 = vVert x 3 ∨ w.1 = vVert x 5 ∨ ∃ i, w.1 = clVert i := by
      intro x hx w hw
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hw
      rcases hw.2 with h | h
      · rcases mem_satEdges_iff.mp h with hA | ⟨x', -, hV⟩ | ⟨i, hC | ⟨l, -, hC⟩⟩
        · cases triAnchor
          · simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, Prod.mk.injEq] at hA
            rcases hA with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              (dsimp only [vVert, aVert, dVert] at h1; omega)
          · simp only [anchorEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hA
            rcases hA with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              (dsimp only [vVert, aVert, tVert, dVert] at h1; omega)
        · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
          rcases hV with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (dsimp only [vVert] at h1; try omega)
          · have hx' : x = x' := (by omega); subst hx'; exact Or.inl h2
          · have hx' : x = x' := (by omega); subst hx'; exact Or.inr (Or.inl h2)
        · have h1 := congrArg Prod.fst hC; dsimp only [vVert, clLeaf] at h1; omega
        · exact Or.inr (Or.inr ⟨i.1, congrArg Prod.snd hC⟩)
      · rcases mem_satEdges_iff.mp h with hA | ⟨x', -, hV⟩ | ⟨i, hC | ⟨l, -, hC⟩⟩
        · cases triAnchor
          · simp only [anchorEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, Prod.mk.injEq] at hA
            rcases hA with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              (dsimp only [vVert, tVert, cVert] at h2; omega)
          · simp only [anchorEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hA
            rcases hA with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              (dsimp only [vVert, tVert, bVert, cVert] at h2; omega)
        · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
          rcases hV with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
              ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            (dsimp only [vVert, tVert] at h2; omega)
        · have h2 := congrArg Prod.snd hC; dsimp only [vVert, clVert] at h2; omega
        · have h2 := congrArg Prod.snd hC; dsimp only [vVert, clVert] at h2; omega
    refine ⟨α, ?_, ?_⟩
    · intro c
      fin_cases c
      · exact ⟨⟨tVert, htV⟩, hαt htV⟩
      · exact ⟨⟨cVert, hcV⟩, hαc hcV⟩
    · intro v
      rcases mem_satGraph_vertices_iff.mp v.2 with
        (hEq | hEq | ⟨htri, hEq⟩ | hEq | hEq) | ⟨x, hx, r, hr, hEq⟩ | ⟨i, hEq | hEq⟩
      · have : v = ⟨tVert, htV⟩ := Subtype.ext hEq; rw [this]
        exact hrole0 _ (hαt htV)
          ⟨⟨aVert, haV⟩, (hedge aVert tVert
            (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
            (by decide) haV htV).symm, hαa haV⟩
          ⟨⟨dVert, hdV⟩, (hedge dVert tVert
            (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
            (by decide) hdV htV).symm, hαd hdV⟩
      · have : v = ⟨aVert, haV⟩ := Subtype.ext hEq; rw [this]
        exact hrole0 _ (hαa haV)
          ⟨⟨tVert, htV⟩, hedge aVert tVert
            (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
            (by decide) haV htV, hαt htV⟩
          ⟨⟨cVert, hcV⟩, hedge aVert cVert
            (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
            (by decide) haV hcV, hαc hcV⟩
      · subst htri
        have hbV : bVert ∈ (satGraph true φ).vertices :=
          mem_satGraph_vertices_iff.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have : v = ⟨bVert, hbV⟩ := Subtype.ext hEq; rw [this]
        refine hrole1 _ (hαb hbV) ⟨⟨tVert, htV⟩, (hedge tVert bVert
          (mem_satEdges_iff.mpr (Or.inl (by simp [anchorEdges]))) (by decide) htV hbV).symm⟩ ?_
        intro w hw
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hw
        rcases hw.2 with h | h
        · rcases mem_satEdges_iff.mp h with hA | ⟨x', -, hV⟩ | ⟨i, hC | ⟨l, -, hC⟩⟩
          · simp [anchorEdges, aVert, tVert, bVert, cVert, dVert] at hA
          · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
            rcases hV with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
                ⟨h1, _⟩ | ⟨h1, _⟩ <;> (unfold bVert vVert at h1; omega)
          · have h1 := congrArg Prod.fst hC; dsimp only [bVert, clLeaf] at h1; omega
          · have h1 := congrArg Prod.fst hC
            dsimp only [bVert, vVert] at h1; split_ifs at h1 <;> omega
        · rcases mem_satEdges_iff.mp h with hA | ⟨x', -, hV⟩ | ⟨i, hC | ⟨l, -, hC⟩⟩
          · simp only [anchorEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hA
            rcases hA with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · simp only [bVert, tVert] at h2; omega
            · have : w = ⟨aVert, haV⟩ := Subtype.ext h1; rw [this, hαa]
            · have : w = ⟨tVert, htV⟩ := Subtype.ext h1; rw [this, hαt]
            · simp only [bVert, cVert] at h2; omega
            · simp only [bVert, tVert] at h2; omega
          · simp only [varEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hV
            rcases hV with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
                ⟨_, h2⟩ | ⟨_, h2⟩ <;> (simp only [bVert, vVert, tVert] at h2; omega)
          · have h2 := congrArg Prod.snd hC; dsimp only [bVert, clVert] at h2; omega
          · have h2 := congrArg Prod.snd hC; dsimp only [bVert, clVert] at h2; omega
      · have : v = ⟨cVert, hcV⟩ := Subtype.ext hEq; rw [this]
        refine hrole1 _ (hαc hcV) ⟨⟨aVert, haV⟩, (hedge aVert cVert
          (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
          (by decide) haV hcV).symm⟩ ?_
        intro w hw
        have : w = ⟨aVert, haV⟩ :=
          Subtype.ext ((adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).1 rfl)
        rw [this, hαa]
      · have : v = ⟨dVert, hdV⟩ := Subtype.ext hEq; rw [this]
        refine hrole1 _ (hαd hdV) ⟨⟨tVert, htV⟩, hedge dVert tVert
          (mem_satEdges_iff.mpr (Or.inl (by cases triAnchor <;> simp [anchorEdges])))
          (by decide) hdV htV⟩ ?_
        intro w hw
        have : w = ⟨tVert, htV⟩ :=
          Subtype.ext ((adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.1 rfl)
        rw [this, hαt]
      · have : v = ⟨vVert x r, hvM x hx r hr⟩ := Subtype.ext hEq; rw [this]
        have h0t := hedge (vVert x 0) tVert
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert tVert; omega) (hvM x hx 0 (by omega)) htV
        have h01 := hedge (vVert x 0) (vVert x 1)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 0 (by omega)) (hvM x hx 1 (by omega))
        have h21 := hedge (vVert x 2) (vVert x 1)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 2 (by omega)) (hvM x hx 1 (by omega))
        have h23 := hedge (vVert x 2) (vVert x 3)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 2 (by omega)) (hvM x hx 3 (by omega))
        have h43 := hedge (vVert x 4) (vVert x 3)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 4 (by omega)) (hvM x hx 3 (by omega))
        have h45 := hedge (vVert x 4) (vVert x 5)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 4 (by omega)) (hvM x hx 5 (by omega))
        have h05 := hedge (vVert x 0) (vVert x 5)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 0 (by omega)) (hvM x hx 5 (by omega))
        have h26 := hedge (vVert x 2) (vVert x 6)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 2 (by omega)) (hvM x hx 6 (by omega))
        have h75 := hedge (vVert x 7) (vVert x 5)
          (mem_satEdges_iff.mpr (Or.inr (Or.inl ⟨x, hx, by simp [varEdges]⟩)))
          (by unfold vVert; omega) (hvM x hx 7 (by omega)) (hvM x hx 5 (by omega))
        interval_cases r
        · cases hσx : σ x
          · refine hrole1 _ (by rw [hαv x 0 (by omega)]; simp [hσx]) ⟨_, h0t⟩ fun w hw ↦ ?_
            rcases hadj_u0_all x hx w hw with hw' | hw' | hw' | ⟨i, hw'⟩
            · have : w = ⟨tVert, htV⟩ := Subtype.ext hw'; rw [this, hαt]
            · have : w = ⟨vVert x 1, hvM x hx 1 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 1 (by omega)]; simp [hσx]
            · have : w = ⟨vVert x 5, hvM x hx 5 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 5 (by omega)]; simp
            · have : w = ⟨clVert i, hw' ▸ w.2⟩ := Subtype.ext hw'; rw [this, hαclV]
          · exact hrole0 _ (by rw [hαv x 0 (by omega)]; simp [hσx])
              ⟨_, h0t, hαt htV⟩
              ⟨_, h01, by rw [hαv x 1 (by omega)]; simp [hσx]⟩
        · cases hσx : σ x
          · exact hrole0 _ (by rw [hαv x 1 (by omega)]; simp [hσx])
              ⟨_, h21.symm, by rw [hαv x 2 (by omega)]; simp⟩
              ⟨_, h01.symm, by rw [hαv x 0 (by omega)]; simp [hσx]⟩
          · refine hrole1 _ (by rw [hαv x 1 (by omega)]; simp [hσx]) ⟨_, h01.symm⟩ fun w hw ↦ ?_
            rcases (adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.1 x rfl with hw' | hw'
            · have : w = ⟨vVert x 0, hvM x hx 0 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 0 (by omega)]; simp [hσx]
            · have : w = ⟨vVert x 2, hvM x hx 2 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 2 (by omega)]; simp
        · cases hσx : σ x
          · exact hrole0 _ (by rw [hαv x 2 (by omega)]; simp)
              ⟨_, h21, by rw [hαv x 1 (by omega)]; simp [hσx]⟩
              ⟨_, h26, by rw [hαv x 6 (by omega)]; simp⟩
          · exact hrole0 _ (by rw [hαv x 2 (by omega)]; simp)
              ⟨_, h23, by rw [hαv x 3 (by omega)]; simp [hσx]⟩
              ⟨_, h26, by rw [hαv x 6 (by omega)]; simp⟩
        · cases hσx : σ x
          · refine hrole1 _ (by rw [hαv x 3 (by omega)]; simp [hσx]) ⟨_, h23.symm⟩ fun w hw ↦ ?_
            rcases (adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.2.1 x rfl with hw' | hw'
            · have : w = ⟨vVert x 2, hvM x hx 2 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 2 (by omega)]; simp
            · have : w = ⟨vVert x 4, hvM x hx 4 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 4 (by omega)]; simp [hσx]
          · exact hrole0 _ (by rw [hαv x 3 (by omega)]; simp [hσx])
              ⟨_, h23.symm, by rw [hαv x 2 (by omega)]; simp⟩
              ⟨_, h43.symm, by rw [hαv x 4 (by omega)]; simp [hσx]⟩
        · cases hσx : σ x
          · exact hrole0 _ (by rw [hαv x 4 (by omega)]; simp [hσx])
              ⟨_, h45, by rw [hαv x 5 (by omega)]; simp⟩
              ⟨_, h43, by rw [hαv x 3 (by omega)]; simp [hσx]⟩
          · refine hrole1 _ (by rw [hαv x 4 (by omega)]; simp [hσx]) ⟨_, h45⟩ fun w hw ↦ ?_
            rcases hadj_u4_all x hx w hw with hw' | hw' | ⟨i, hw'⟩
            · have : w = ⟨vVert x 3, hvM x hx 3 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 3 (by omega)]; simp [hσx]
            · have : w = ⟨vVert x 5, hvM x hx 5 (by omega)⟩ := Subtype.ext hw'
              rw [this, hαv x 5 (by omega)]; simp
            · have : w = ⟨clVert i, hw' ▸ w.2⟩ := Subtype.ext hw'; rw [this, hαclV]
        · cases hσx : σ x
          · exact hrole0 _ (by rw [hαv x 5 (by omega)]; simp)
              ⟨_, h45.symm, by rw [hαv x 4 (by omega)]; simp [hσx]⟩
              ⟨_, h75.symm, by rw [hαv x 7 (by omega)]; simp⟩
          · exact hrole0 _ (by rw [hαv x 5 (by omega)]; simp)
              ⟨_, h05.symm, by rw [hαv x 0 (by omega)]; simp [hσx]⟩
              ⟨_, h75.symm, by rw [hαv x 7 (by omega)]; simp⟩
        · refine hrole1 _ (by rw [hαv x 6 (by omega)]; simp) ⟨_, h26.symm⟩ fun w hw ↦ ?_
          have : w = ⟨vVert x 2, hvM x hx 2 (by omega)⟩ :=
            Subtype.ext ((adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.1 x rfl)
          rw [this, hαv x 2 (by omega)]; simp
        · refine hrole1 _ (by rw [hαv x 7 (by omega)]; simp) ⟨_, h75⟩ fun w hw ↦ ?_
          have : w = ⟨vVert x 5, hvM x hx 5 (by omega)⟩ :=
            Subtype.ext ((adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.1 x rfl)
          rw [this, hαv x 5 (by omega)]; simp
      · have : v = ⟨clVert i.1, hclV i⟩ := Subtype.ext hEq; rw [this]
        have hcl_sat := (Clause.eval_eq_true_iff σ φ[i.1]).mp
          ((CNF.eval_eq_true_iff σ φ).mp hσ φ[i.1] (List.getElem_mem i.2))
        obtain ⟨l, hl, hlsig⟩ := hcl_sat
        have hlx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨φ[i.1], List.getElem_mem i.2, l.2, hl⟩
        let r := if l.2 then 0 else 4
        have hr : r < 8 := by dsimp [r]; split_ifs <;> omega
        have hadjL : (satGraph triAnchor φ).induced.Adj ⟨clVert i.1, hclV i⟩
            ⟨clLeaf i.1, hclL i⟩ :=
          (hedge (clLeaf i.1) (clVert i.1) (mem_satEdges_iff.mpr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
            (by unfold clLeaf clVert; omega) (hclL i) (hclV i)).symm
        have hadjLit : (satGraph triAnchor φ).induced.Adj ⟨clVert i.1, hclV i⟩
            ⟨vVert l.1 r, hvM l.1 hlx r hr⟩ :=
          (hedge (vVert l.1 r) (clVert i.1)
            (mem_satEdges_iff.mpr (Or.inr (Or.inr ⟨i, Or.inr ⟨l, hl, rfl⟩⟩)))
            (by dsimp only [vVert, clVert]; omega) (hvM l.1 hlx r hr) (hclV i)).symm
        have hαLit : α ⟨vVert l.1 r, hvM l.1 hlx r hr⟩ = 0 := by
          cases hsign : l.2
          · simp only [r, hsign, Bool.false_eq_true, ↓reduceIte]
            rw [hαv l.1 4 (by omega)]; simp [hlsig, hsign]
          · simp only [r, hsign, ↓reduceIte]
            rw [hαv l.1 0 (by omega)]; simp [hlsig, hsign]
        exact hrole0 _ (hαclV i.1 (hclV i)) ⟨_, hadjLit, hαLit⟩ ⟨_, hadjL, hαclL i.1 (hclL i)⟩
      · have : v = ⟨clLeaf i.1, hclL i⟩ := Subtype.ext hEq; rw [this]
        refine hrole1 _ (hαclL i.1 (hclL i))
          ⟨⟨clVert i.1, hclV i⟩, hedge (clLeaf i.1) (clVert i.1)
            (mem_satEdges_iff.mpr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
            (by unfold clLeaf clVert; omega) (hclL i) (hclV i)⟩ ?_
        intro w hw
        have : w = ⟨clVert i.1, hclV i⟩ :=
          Subtype.ext ((adj_leaf_of_satEdges (Graph.induced_adj.mp hw)).2.2.2.2.2.2.2.2.1 i.1 rfl)
        rw [this, hαclV]

private theorem sat_not_mem_of_any_isEmpty {φ : CNF ℕ} (h : φ.any List.isEmpty = true) :
    φ ∉ SAT := by
  rintro ⟨σ, hσ⟩
  obtain ⟨c, hc, hemp⟩ := List.any_eq_true.mp h
  have hnil : c = [] := List.isEmpty_iff.mp hemp
  have heval := (CNF.eval_eq_true_iff σ φ).mp hσ c hc
  rw [hnil, Clause.eval_nil] at heval
  exact Bool.false_ne_true heval

private theorem reduceGraph_eq_no {triAnchor : Bool} {φ : CNF ℕ}
    (h : φ.any List.isEmpty = true) :
    reduceGraph triAnchor φ = if triAnchor then triNoGraph else k2NoGraph := by
  simp [reduceGraph, h]

private theorem reduceGraph_eq_sat {triAnchor : Bool} {φ : CNF ℕ}
    (h : φ.any List.isEmpty = false) :
    reduceGraph triAnchor φ = satGraph triAnchor φ := by
  simp [reduceGraph, h]

end SatReduction

/-! ### Unconditional Fiala–Paulusma NP-completeness (`main.tex:641`) -/

/-- **Fiala–Paulusma (2005) (`main.tex:641`, unconditional)**: deciding whether a connected
bipartite graph admits a `roleK2Loop`-role coloring is `NP`-complete. -/
theorem ConnectedBipartiteRRoleColoring_roleK2Loop_npComplete :
    NPComplete encGraph (ConnectedBipartiteRRoleColoring roleK2Loop) := by
  refine ⟨ConnectedBipartiteRRoleColoring.mem_NP roleK2Loop,
    CookLevin.SAT_npHard.trans
      ⟨SatReduction.reduceGraph false, SatReduction.computableInPolyTime_reduceGraph false,
        fun φ ↦ ?_⟩⟩
  by_cases hemp : φ.any List.isEmpty = true
  · rw [SatReduction.reduceGraph_eq_no hemp, mem_connectedBipartiteRRoleColoring_iff]
    have hnoSAT := SatReduction.sat_not_mem_of_any_isEmpty hemp
    simp [hnoSAT, SatReduction.k2NoGraph_not_roleK2Loop]
  · have hemp' : φ.any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
    rw [SatReduction.reduceGraph_eq_sat hemp', mem_connectedBipartiteRRoleColoring_iff]
    simp only [SatReduction.satGraph_connected hemp', SatReduction.satGraph_false_isBipartite,
      true_and]
    exact SatReduction.satGraph_roleK2Loop_iff.symm

/-! ### Theorem 5.1 (`\label{thm:6}`, `main.tex:637-639`): $2$-role coloring -/

private theorem sat_polyTimeReducible_of_satGraph_true {L : Set Graph}
    (hno : SatReduction.triNoGraph ∉ L)
    (hprop : ∀ φ : CNF ℕ, φ.any List.isEmpty = false →
      (SatReduction.satGraph true φ ∈ L ↔
        HasKRoleColoring (SatReduction.satGraph true φ).induced 2)) :
    PolyTimeReducible encCNF encGraph SAT L := by
  refine ⟨SatReduction.reduceGraph true, SatReduction.computableInPolyTime_reduceGraph true,
    fun φ ↦ ?_⟩
  by_cases hemp : φ.any List.isEmpty = true
  · rw [SatReduction.reduceGraph_eq_no hemp]
    have hnoSAT := SatReduction.sat_not_mem_of_any_isEmpty hemp
    simp [hnoSAT, hno]
  · have hemp' : φ.any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
    rw [SatReduction.reduceGraph_eq_sat hemp', hprop φ hemp',
      SatReduction.hasKRoleColoring_two_iff_roleK2Loop_satGraph hemp']
    exact SatReduction.satGraph_roleK2Loop_iff.symm

/-- **Theorem 5.1 (vertex-deletion version)** (`\label{thm:6}`, `main.tex:635-639`): for every
constant `d ≥ 1`, $2$-role coloring is `NP`-complete on `d`-vertex-almost-bipartite graphs. -/
theorem AlmostBipartiteVertexTwoRoleColoring_npComplete {d : ℕ} (hd : 1 ≤ d) :
    NPComplete encGraph (AlmostBipartiteVertexKRoleColoring d 2) :=
  ⟨AlmostBipartiteVertexKRoleColoring.mem_NP d 2,
    CookLevin.SAT_npHard.trans (sat_polyTimeReducible_of_satGraph_true
      (fun h ↦ SatReduction.triNoGraph_not_two_role_colorable
        ((mem_almostBipartiteVertexKRoleColoring_iff.mp h).2))
      fun φ _ ↦ by
        rw [mem_almostBipartiteVertexKRoleColoring_iff]
        simp only [SatReduction.satGraph_true_almostBipartiteVertex hd, true_and])⟩

/-- **Theorem 5.1 (edge-deletion version)** (`\label{thm:6}`, `main.tex:635-639`): for every
constant `d ≥ 1`, $2$-role coloring is `NP`-complete on `d`-edge-almost-bipartite graphs. -/
theorem AlmostBipartiteEdgeTwoRoleColoring_npComplete {d : ℕ} (hd : 1 ≤ d) :
    NPComplete encGraph (AlmostBipartiteEdgeKRoleColoring d 2) :=
  ⟨AlmostBipartiteEdgeKRoleColoring.mem_NP d 2,
    CookLevin.SAT_npHard.trans (sat_polyTimeReducible_of_satGraph_true
      (fun h ↦ SatReduction.triNoGraph_not_two_role_colorable
        ((mem_almostBipartiteEdgeKRoleColoring_iff.mp h).2))
      fun φ _ ↦ by
        rw [mem_almostBipartiteEdgeKRoleColoring_iff]
        simp only [SatReduction.satGraph_true_almostBipartiteEdge hd, true_and])⟩

/-- **Theorem 5.1 (combined almost bipartite graphs)** (`\label{thm:6}`, `main.tex:635-639`): for
every constant `d ≥ 1`, $2$-role coloring is `NP`-complete on `d`-almost-bipartite graphs. -/
theorem AlmostBipartiteTwoRoleColoring_npComplete {d : ℕ} (hd : 1 ≤ d) :
    NPComplete encGraph (AlmostBipartiteKRoleColoring d 2) :=
  ⟨AlmostBipartiteKRoleColoring.mem_NP d 2,
    CookLevin.SAT_npHard.trans (sat_polyTimeReducible_of_satGraph_true
      (fun h ↦ SatReduction.triNoGraph_not_two_role_colorable
        ((mem_almostBipartiteKRoleColoring_iff.mp h).2))
      fun φ _ ↦ by
        rw [mem_almostBipartiteKRoleColoring_iff]
        have hab : IsAlmostBipartite d (SatReduction.satGraph true φ).induced :=
          Or.inl (SatReduction.satGraph_true_almostBipartiteVertex hd φ)
        simp only [hab, true_and])⟩

/-- **Theorem 5.1 (connected almost bipartite graphs)** (`\label{thm:6}`, `main.tex:635-639`): for
every constant `d ≥ 1`, $2$-role coloring is `NP`-complete on connected `d`-almost-bipartite
graphs. -/
theorem ConnectedAlmostBipartiteTwoRoleColoring_npComplete {d : ℕ} (hd : 1 ≤ d) :
    NPComplete encGraph (ConnectedAlmostBipartiteKRoleColoring d 2) :=
  ⟨ConnectedAlmostBipartiteKRoleColoring.mem_NP d 2,
    CookLevin.SAT_npHard.trans (sat_polyTimeReducible_of_satGraph_true
      (fun h ↦ SatReduction.triNoGraph_not_two_role_colorable
        ((mem_connectedAlmostBipartiteKRoleColoring_iff.mp h).2.2))
      fun φ hemp' ↦ by
        rw [mem_connectedAlmostBipartiteKRoleColoring_iff]
        have hab : IsAlmostBipartite d (SatReduction.satGraph true φ).induced :=
          Or.inl (SatReduction.satGraph_true_almostBipartiteVertex hd φ)
        simp only [SatReduction.satGraph_connected hemp', hab, true_and])⟩

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate YES- and NO-instance witness for `ConnectedAlmostBipartiteKRoleColoring 1 2`
and `ConnectedBipartiteRRoleColoring roleK2Loop`: the SAT reduction on the satisfiable formula
`[[(0, true)]]` yields a connected `1`-almost-bipartite $2$-role colorable graph (and a connected
bipartite `roleK2Loop`-role colorable graph), while `triNoGraph` and `k2NoGraph` witness concrete
connected non-members. -/
theorem section5_nonvacuity_witnesses :
    (SatReduction.satGraph true [[(0, true)]] ∈ ConnectedAlmostBipartiteKRoleColoring 1 2) ∧
    (SatReduction.triNoGraph ∉ ConnectedAlmostBipartiteKRoleColoring 1 2) ∧
    (SatReduction.satGraph false [[(0, true)]] ∈ ConnectedBipartiteRRoleColoring roleK2Loop) ∧
    (SatReduction.k2NoGraph ∉ ConnectedBipartiteRRoleColoring roleK2Loop) := by
  have hsat : ([[(0, true)]] : CNF ℕ) ∈ SAT :=
    ⟨fun _ ↦ true, by simp [CNF.eval, Clause.eval, Literal.eval]⟩
  have hne : ([[(0, true)]] : CNF ℕ).any List.isEmpty = false := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨SatReduction.satGraph_connected hne,
      Or.inl (SatReduction.satGraph_true_almostBipartiteVertex le_rfl _), ?_⟩
    rw [SatReduction.hasKRoleColoring_two_iff_roleK2Loop_satGraph hne]
    exact SatReduction.satGraph_roleK2Loop_iff.mpr hsat
  · intro h; exact SatReduction.triNoGraph_not_two_role_colorable h.2.2
  · exact ⟨SatReduction.satGraph_connected hne, SatReduction.satGraph_false_isBipartite _,
      SatReduction.satGraph_roleK2Loop_iff.mpr hsat⟩
  · intro h; exact SatReduction.k2NoGraph_not_roleK2Loop h.2.2

end Papers.arxiv_2102_01124
