module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.UGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Padded Core for Approximate Graph Coloring

Executable implementation and multi-tape Turing-machine polynomial-time certificates for the
padded core of the `k`-consistency approximate graph coloring algorithm from Theorem 7
(`thm:algorithm`) of Albert Atserias and Víctor Dalmau, *Promise Constraint Satisfaction and
Width* (`arXiv:2107.05886`, `main.tex:2224–2269`).

Given a graph `G : Cslib.Complexity.UGraphInstance`, width parameter `k` (in unary), and unary
padding `P`, the core computes:

1. `initPartialCols G k P`: all strictly sorted partial proper `3`-colorings of `G` of size at most
   `min k G.n` (capped at `P` entries);
2. `computeStrategy G k P`: `P` rounds of `k`-strategy closure pruning;
3. `colorClosedNbhd G Y h`: Case (a) `3`-coloring of `S ∪ N_Y(S)` via `Cslib.Complexity.TwoSAT`;
4. `greedyPack G H Y s`: Case (b) greedy packing of disjoint `s`-subsets with no cross-edges;
5. `colorGraphPadded G k P`: iterative `max(|X_A|, |X_B|)` coloring extraction producing a list of
   `G.n` colors;
6. `ratWidth a b n`: polynomial-time unary width schedule `Θ(n^{1 - 2a/b})` for rational
   `a / b ∈ (0, 1/2)`.
-/

public section

namespace Papers.arxiv_2107_05886

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped List

/-! ### Encodings and Graph Accessors -/

/-- A partial coloring represented as a list of `(vertex, color)` pairs. -/
abbrev PartialCol : Type := List (ℕ × ℕ)

/-- Unary pair encoding for `(vertex, color)` entries. -/
abbrev encVertCol : (ℕ × ℕ) ↪ List Bool := encPair encUnary encUnary

/-- Framed unary list encoding for partial colorings. -/
abbrev encPartialCol : PartialCol ↪ List Bool := encList encVertCol

/-- Framed encoding for lists of partial colorings (strategies). -/
abbrev encStrategy : List PartialCol ↪ List Bool := encList encPartialCol

/-- Framed unary list encoding for vertex subsets. -/
abbrev encVertList : List ℕ ↪ List Bool := encList encUnary

private theorem idxOf_false_eq {l : List Bool} {n : ℕ} (hn : l[n]? = some false)
    (hlt : ∀ i < n, l[i]? = some true) : l.idxOf false = n := by
  induction l generalizing n with
  | nil => simp at hn
  | cons b bs ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      simp
    | succ n =>
      have hb : b = true := by simpa using hlt 0 (Nat.succ_pos n)
      subst hb
      rw [List.idxOf_cons_ne _ (by decide : true ≠ false)]
      exact congrArg Nat.succ (ih (by simpa using hn) fun i hi ↦ by
        simpa using hlt (i + 1) (Nat.succ_lt_succ hi))

/-- Reading the vertex count `G.n` of a `UGraphInstance` is polynomial-time into `encUnary`. -/
@[fun_prop]
theorem computableInPolyTime_ugraph_n :
    ComputableInPolyTime (fun G : UGraphInstance ↦ G.n) encUGraph encUnary := by
  have hbits : ComputableInPolyTime (fun G : UGraphInstance ↦ encUGraph G) encUGraph encBits :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hlist :
      ComputableInPolyTime (fun G : UGraphInstance ↦ encUGraph G) encUGraph (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hbits
  have hidx :
      ComputableInPolyTime (fun G : UGraphInstance ↦ (encUGraph G).idxOf false)
        encUGraph encUnary :=
    ComputableInPolyTime.idxOfWithInput hlist (.const false)
  have heq : ∀ G : UGraphInstance, (encUGraph G).idxOf false = G.n := fun G ↦ by
    rw [encUGraph_apply]
    refine idxOf_false_eq ?_ ?_
    · simpa using G.getElem?_encode_n (i := G.n) le_rfl
    · intro i hi
      simpa [hi] using G.getElem?_encode_n (i := i) hi.le
  simpa only [heq] using hidx

/-- Reading `G.n` through an arbitrary polynomial-time graph projection. -/
@[fun_prop]
theorem computableInPolyTime_ugraph_n' {α : Type} {encIn : α ↪ List Bool}
    {f : α → UGraphInstance} (hf : ComputableInPolyTime f encIn encUGraph) :
    ComputableInPolyTime (fun a ↦ (f a).n) encIn encUnary :=
  computableInPolyTime_ugraph_n.comp hf

/-- Querying the extended adjacency matrix `G.adjN u v` is polynomial-time for unary vertices. -/
@[fun_prop]
theorem computableInPolyTime_ugraph_adjN :
    ComputableInPolyTime (fun p : (UGraphInstance × ℕ) × ℕ ↦ p.1.1.adjN p.1.2 p.2)
      (encPair (encPair encUGraph encUnary) encUnary) encBool := by
  have heq : ∀ p : (UGraphInstance × ℕ) × ℕ,
      p.1.1.adjN p.1.2 p.2 =
        (decide (p.1.2 < p.1.1.n) && decide (p.2 < p.1.1.n) &&
          (encUGraph p.1.1).getD (p.1.1.n + 1 + (p.1.2 * p.1.1.n + p.2)) false) := by
    rintro ⟨⟨G, u⟩, v⟩
    unfold UGraphInstance.adjN
    by_cases h : u < G.n ∧ v < G.n
    · rw [dite_eq_left h]
      have hpos : G.n + 1 + (u * G.n + v) < G.encode.length := by
        rw [G.length_encode]
        have h1 : u * G.n + v < G.n * G.n := by
          calc
            u * G.n + v < u * G.n + G.n := Nat.add_lt_add_left h.2 _
            _ = (u + 1) * G.n := by ring
            _ ≤ G.n * G.n := Nat.mul_le_mul_right _ h.1
        omega
      have hget := G.getElem?_encode_matrix h.1 h.2
      simp only [h.1, h.2, decide_true, Bool.true_and, encUGraph_apply,
        List.getD_eq_getElem?_getD, hget, Option.getD_some]
    · rw [dite_eq_right h]
      by_cases hu : u < G.n
      · have hv : ¬ v < G.n := fun hv ↦ h ⟨hu, hv⟩
        simp [hu, hv]
      · simp [hu]
  simp only [heq]
  have hbits : ComputableInPolyTime (fun p : (UGraphInstance × ℕ) × ℕ ↦ encUGraph p.1.1)
      (encPair (encPair encUGraph encUnary) encUnary) encBits :=
    (ComputableInPolyTime.of_eq fun _ ↦ rfl).comp (by fun_prop)
  have hidx : ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × ℕ ↦ p.1.1.n + 1 + (p.1.2 * p.1.1.n + p.2))
      (encPair (encPair encUGraph encUnary) encUnary) encUnary := by fun_prop
  have hget : ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × ℕ ↦
        (encUGraph p.1.1).getD (p.1.1.n + 1 + (p.1.2 * p.1.1.n + p.2)) false)
      (encPair (encPair encUGraph encUnary) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hbits hidx false
  have hlt1 : ComputableInPolyTime (fun p : (UGraphInstance × ℕ) × ℕ ↦ decide (p.1.2 < p.1.1.n))
      (encPair (encPair encUGraph encUnary) encUnary) encBool := by fun_prop
  have hlt2 : ComputableInPolyTime (fun p : (UGraphInstance × ℕ) × ℕ ↦ decide (p.2 < p.1.1.n))
      (encPair (encPair encUGraph encUnary) encUnary) encBool := by fun_prop
  fun_prop

/-- Querying `G.adjN` with computed graph and unary vertex endpoints. -/
@[fun_prop]
theorem computableInPolyTime_ugraph_adjN' {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {u v : α → ℕ}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ (g a).adjN (u a) (v a)) encIn encBool :=
  computableInPolyTime_ugraph_adjN.comp ((hg.prod hu).prod hv)

/-! ### Partial-Coloring Primitives and Enumeration -/

/-- Insert `(v, c)` into a strictly vertex-sorted partial coloring `h`. -/
@[expose] def insertSorted (h : PartialCol) (vc : ℕ × ℕ) : PartialCol :=
  h.filter (fun p ↦ decide (p.1 < vc.1)) ++ [vc] ++ h.filter (fun p ↦ decide (vc.1 < p.1))

/-- Delete vertex `v` from a partial coloring `h`. -/
@[expose] def eraseVertex (h : PartialCol) (v : ℕ) : PartialCol :=
  h.filter (fun p ↦ decide (p.1 ≠ v))

/-- Look up the color assigned to vertex `v` in a partial coloring `h` (default `0`). -/
@[expose] def lookupColor (h : PartialCol) (v : ℕ) : ℕ :=
  ((h.filter (fun p ↦ decide (p.1 = v))).headD (0, 0)).2

/-- Test whether vertex `v` belongs to the domain of `h`. -/
@[expose] def inDom (h : PartialCol) (v : ℕ) : Bool :=
  h.any fun p ↦ decide (p.1 = v)

theorem mem_eraseVertex {h : PartialCol} {v : ℕ} {p : ℕ × ℕ} :
    p ∈ eraseVertex h v ↔ p ∈ h ∧ p.1 ≠ v := by
  simp [eraseVertex]

theorem mem_insertSorted {h : PartialCol} {vc p : ℕ × ℕ} :
    p ∈ insertSorted h vc ↔ (p ∈ h ∧ p.1 < vc.1) ∨ p = vc ∨ (p ∈ h ∧ vc.1 < p.1) := by
  simp [insertSorted]

theorem pairwise_insertSorted {h : PartialCol} (hpw : h.Pairwise (fun p q ↦ p.1 < q.1))
    (vc : ℕ × ℕ) : (insertSorted h vc).Pairwise (fun p q ↦ p.1 < q.1) := by
  unfold insertSorted
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hpw.filter _, ?_, ?_⟩
  · rw [List.singleton_append, List.pairwise_cons]
    refine ⟨fun q hq ↦ of_decide_eq_true (List.mem_filter.mp hq).2, hpw.filter _⟩
  · intro a ha b hb
    have ha' : a.1 < vc.1 := of_decide_eq_true (List.mem_filter.mp ha).2
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha'
    · exact lt_trans ha' (of_decide_eq_true (List.mem_filter.mp hb').2)

theorem inDom_eq_true_iff {h : PartialCol} {v : ℕ} :
    inDom h v = true ↔ ∃ p ∈ h, p.1 = v := by
  simp [inDom]

theorem inDom_eq_false_iff {h : PartialCol} {v : ℕ} :
    inDom h v = false ↔ ∀ p ∈ h, p.1 ≠ v := by
  simp [inDom]

theorem lookupColor_eq_of_mem_of_nodup {h : PartialCol} (hnodup : (h.map Prod.fst).Nodup)
    {p : ℕ × ℕ} (hp : p ∈ h) : lookupColor h p.1 = p.2 := by
  unfold lookupColor
  cases hfilt : h.filter (fun q ↦ decide (q.1 = p.1)) with
  | nil =>
    have : p ∈ h.filter (fun q ↦ decide (q.1 = p.1)) :=
      List.mem_filter.mpr ⟨hp, decide_eq_true rfl⟩
    rw [hfilt] at this; simp at this
  | cons q qs =>
    have hq := List.mem_filter.mp (hfilt ▸ List.mem_cons_self)
    have hq1 : q.1 = p.1 := of_decide_eq_true hq.2
    have huniq : ∀ l : PartialCol, (l.map Prod.fst).Nodup →
        ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := fun l ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        intro hn a ha b hb hab
        rw [List.map_cons, List.nodup_cons] at hn
        rcases hn with ⟨hx, hxs⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;>
          rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (hab.symm ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hx
        · exact absurd (hab ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hx
        · exact ih hxs a ha' b hb' hab
    simp [huniq h hnodup q hq.1 p hp hq1]

theorem pair_lookupColor_mem {h : PartialCol} {v : ℕ} (hex : ∃ p ∈ h, p.1 = v) :
    (v, lookupColor h v) ∈ h := by
  rcases hex with ⟨p, hp, hp1⟩
  unfold lookupColor
  cases hfilt : h.filter (fun q ↦ decide (q.1 = v)) with
  | nil =>
    have : p ∈ h.filter (fun q ↦ decide (q.1 = v)) :=
      List.mem_filter.mpr ⟨hp, decide_eq_true hp1⟩
    rw [hfilt] at this; simp at this
  | cons q qs =>
    have hq := List.mem_filter.mp (hfilt ▸ List.mem_cons_self)
    have hq1 : q.1 = v := of_decide_eq_true hq.2
    simpa [← hq1] using hq.1

@[fun_prop]
theorem computableInPolyTime_insertSorted {α : Type} {encIn : α ↪ List Bool}
    {h : α → PartialCol} {vc : α → ℕ × ℕ}
    (hh : ComputableInPolyTime h encIn encPartialCol)
    (hvc : ComputableInPolyTime vc encIn encVertCol) :
    ComputableInPolyTime (fun a ↦ insertSorted (h a) (vc a)) encIn encPartialCol := by
  unfold insertSorted
  fun_prop

@[fun_prop]
theorem computableInPolyTime_eraseVertex {α : Type} {encIn : α ↪ List Bool}
    {h : α → PartialCol} {v : α → ℕ}
    (hh : ComputableInPolyTime h encIn encPartialCol)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ eraseVertex (h a) (v a)) encIn encPartialCol := by
  unfold eraseVertex
  fun_prop

@[fun_prop]
theorem computableInPolyTime_lookupColor {α : Type} {encIn : α ↪ List Bool}
    {h : α → PartialCol} {v : α → ℕ}
    (hh : ComputableInPolyTime h encIn encPartialCol)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ lookupColor (h a) (v a)) encIn encUnary := by
  unfold lookupColor
  fun_prop

@[fun_prop]
theorem computableInPolyTime_inDom {α : Type} {encIn : α ↪ List Bool}
    {h : α → PartialCol} {v : α → ℕ}
    (hh : ComputableInPolyTime h encIn encPartialCol)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ inDom (h a) (v a)) encIn encBool := by
  unfold inDom
  fun_prop

/-- One breadth-first layer extension generating sorted partial proper `3`-colorings of `G`,
keeping both accumulated layers `st.1` and the current frontier `st.2` capped at length `P`. -/
@[expose] def extendPartialColsStep (G : UGraphInstance) (P : ℕ)
    (st : List PartialCol × List PartialCol) : List PartialCol × List PartialCol :=
  let nextDone := (st.1 ++ st.2).take P
  let nextFrontier :=
    (st.2.flatMap fun h ↦
      ((List.range G.n).filter fun v ↦ h.all fun p ↦ decide (p.1 < v)).flatMap fun v ↦
        (([0, 1, 2] : List ℕ).filter fun c ↦
          h.all fun p ↦ !G.adjN p.1 v || decide (p.2 ≠ c)).map fun c ↦
            h ++ [(v, c)]).take P
  (nextDone, nextFrontier)

/-- Enumerate all strictly sorted partial proper `3`-colorings of `G` of size at most
`min k G.n`, truncated to length `P`. -/
@[expose] def initPartialCols (G : UGraphInstance) (k P : ℕ) : List PartialCol :=
  let st := (extendPartialColsStep G P)^[min k G.n] ([], [[]])
  (st.1 ++ st.2).take P

theorem extendPartialColsStep_fst (G : UGraphInstance) (P : ℕ)
    (st : List PartialCol × List PartialCol) :
    (extendPartialColsStep G P st).1 = (st.1 ++ st.2).take P := rfl

theorem extendPartialColsStep_snd (G : UGraphInstance) (P : ℕ)
    (st : List PartialCol × List PartialCol) :
    (extendPartialColsStep G P st).2 =
      (st.2.flatMap fun h ↦
        ((List.range G.n).filter fun v ↦ h.all fun p ↦ decide (p.1 < v)).flatMap fun v ↦
          (([0, 1, 2] : List ℕ).filter fun c ↦
            h.all fun p ↦ !G.adjN p.1 v || decide (p.2 ≠ c)).map fun c ↦
              h ++ [(v, c)]).take P := rfl

theorem mem_initPartialCols_iff_take (G : UGraphInstance) (k P : ℕ) (h : PartialCol) :
    h ∈ initPartialCols G k P ↔
      h ∈ (((extendPartialColsStep G P)^[min k G.n] ([], [[]])).1 ++
        ((extendPartialColsStep G P)^[min k G.n] ([], [[]])).2).take P :=
  Iff.rfl

private theorem length_encPartialCol_bound {G : UGraphInstance} {h : PartialCol}
    (hlen : h.length ≤ G.n) (hmem : ∀ p ∈ h, p.1 < G.n ∧ p.2 < 3) :
    (encPartialCol h).length ≤ G.n * (4 * G.n + 7) := by
  have helem : ∀ p ∈ h, (encVertCol p).length ≤ 2 * G.n + 3 := fun p hp ↦ by
    have ⟨h1, h2⟩ := hmem p hp
    simp only [encVertCol, length_encPair, encUnary_apply, List.length_replicate]
    omega
  exact (length_encList_le encVertCol h helem).trans
    (Nat.mul_le_mul hlen (by omega))

private theorem extendPartialColsStep_inv (G : UGraphInstance) (P : ℕ) :
    ∀ i, let st := (extendPartialColsStep G P)^[i] ([], [[]])
      st.1.length ≤ P + 1 ∧ st.2.length ≤ P + 1 ∧
      (∀ h ∈ st.1, h.length ≤ i ∧ ∀ p ∈ h, p.1 < G.n ∧ p.2 < 3) ∧
      (∀ h ∈ st.2, h.length ≤ i ∧ ∀ p ∈ h, p.1 < G.n ∧ p.2 < 3) := by
  intro i
  induction i with
  | zero =>
    simp
  | succ i ih =>
    rcases ih with ⟨h1len, h2len, h1inv, h2inv⟩
    simp only [Function.iterate_succ_apply', extendPartialColsStep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (List.length_take_le _ _).trans (Nat.le_succ P)
    · exact (List.length_take_le _ _).trans (Nat.le_succ P)
    · intro h hh
      have hh' := List.mem_append.mp (List.mem_of_mem_take hh)
      rcases hh' with h1 | h2
      · exact ⟨(h1inv h h1).1.trans (Nat.le_succ _), (h1inv h h1).2⟩
      · exact ⟨(h2inv h h2).1.trans (Nat.le_succ _), (h2inv h h2).2⟩
    · intro h' hh'
      have hm := List.mem_of_mem_take hh'
      rw [List.mem_flatMap] at hm
      rcases hm with ⟨h, hh, hm⟩
      rw [List.mem_flatMap] at hm
      rcases hm with ⟨v, hv, hm⟩
      rw [List.mem_map] at hm
      rcases hm with ⟨c, hc, rfl⟩
      have hv_lt : v < G.n := List.mem_range.mp (List.mem_filter.mp hv).1
      have hc_lt : c < 3 := by
        have hc0 := (List.mem_filter.mp hc).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc0
        omega
      refine ⟨by simpa [List.length_append] using Nat.add_le_add_right (h2inv h hh).1 1, ?_⟩
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact (h2inv h hh).2 p hp1
      · simp only [List.mem_singleton] at hp2
        subst hp2
        exact ⟨hv_lt, hc_lt⟩

@[fun_prop]
theorem computableInPolyTime_extendPartialColsStep :
    ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × (List PartialCol × List PartialCol) ↦
        extendPartialColsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUGraph encUnary) (encPair encStrategy encStrategy))
      (encPair encStrategy encStrategy) := by
  unfold extendPartialColsStep
  fun_prop

@[fun_prop]
theorem computableInPolyTime_initPartialCols :
    ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × ℕ ↦ initPartialCols p.1.1 p.1.2 p.2)
      (encPair (encPair encUGraph encUnary) encUnary) encStrategy := by
  unfold initPartialCols
  let par : (UGraphInstance × ℕ) × ℕ → UGraphInstance × ℕ := fun p ↦ (p.1.1, p.2)
  let bound : (UGraphInstance × ℕ) × ℕ → ℕ :=
    fun p ↦ 2 * ((p.2 + 1) * (2 * (p.1.1.n * (4 * p.1.1.n + 7)) + 1)) + 1 +
      (p.2 + 1) * (2 * (p.1.1.n * (4 * p.1.1.n + 7)) + 1)
  have hbound : PolyBounded
      (fun p : (UGraphInstance × ℕ) × ℕ ↦
        (encPair (encPair encUGraph encUnary) encUnary p).length) bound := by
    have hP : PolyBounded
        (fun p : (UGraphInstance × ℕ) × ℕ ↦
          (encPair (encPair encUGraph encUnary) encUnary p).length) (fun p ↦ p.2) :=
      (ComputableInPolyTime.snd (encPair encUGraph encUnary) encUnary).polyBounded
    have hN : PolyBounded
        (fun p : (UGraphInstance × ℕ) × ℕ ↦
          (encPair (encPair encUGraph encUnary) encUnary p).length) (fun p ↦ p.1.1.n) :=
      (computableInPolyTime_ugraph_n'
        (ComputableInPolyTime.fst encUGraph encUnary |>.comp
          (ComputableInPolyTime.fst _ _))).polyBounded
    have hA := ((hN.mul (.const 4)).add (.const 7)).mul hN
    have hB := ((hA.mul (.const 2)).add (.const 1)).mul (hP.add (.const 1))
    exact ((hB.mul (.const 2)).add (.const 1)).add hB |>.mono fun p ↦ by
      dsimp only [bound]; ring_nf; omega
  have hiter : ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × ℕ ↦
        (extendPartialColsStep p.1.1 p.2)^[min p.1.2 p.1.1.n] ([], [[]]))
      (encPair (encPair encUGraph encUnary) encUnary) (encPair encStrategy encStrategy) := by
    refine ComputableInPolyTime.iterateWith (par := par)
      (count := fun p : (UGraphInstance × ℕ) × ℕ ↦ min p.1.2 p.1.1.n)
      (init := fun _ ↦ ([], [[]]))
      (step := fun q ↦ extendPartialColsStep q.1 q.2)
      (by dsimp only [par]; fun_prop) (by fun_prop) (.const ([], [[]]))
      computableInPolyTime_extendPartialColsStep hbound ?_
    intro ⟨⟨G, k⟩, P⟩ i hi
    dsimp only [par] at hi ⊢
    have hinv := extendPartialColsStep_inv G P i
    rcases hinv with ⟨h1len, h2len, h1inv, h2inv⟩
    have hiG : i ≤ G.n := hi.trans (Nat.min_le_right _ _)
    have hs1 : (encStrategy ((extendPartialColsStep G P)^[i] ([], [[]])).1).length ≤
        (P + 1) * (2 * (G.n * (4 * G.n + 7)) + 1) :=
      (length_encList_le encPartialCol _ fun h hh ↦
        length_encPartialCol_bound ((h1inv h hh).1.trans hiG) (h1inv h hh).2).trans
        (Nat.mul_le_mul_right _ h1len)
    have hs2 : (encStrategy ((extendPartialColsStep G P)^[i] ([], [[]])).2).length ≤
        (P + 1) * (2 * (G.n * (4 * G.n + 7)) + 1) :=
      (length_encList_le encPartialCol _ fun h hh ↦
        length_encPartialCol_bound ((h2inv h hh).1.trans hiG) (h2inv h hh).2).trans
        (Nat.mul_le_mul_right _ h2len)
    simp only [length_encPair]
    dsimp only [bound]
    omega
  fun_prop

/-! ### `k`-Strategy Fixed-Point Pruning -/

/-- One pruning step for `k`-strategy closure: keep only partial colorings `h ∈ H` that are closed
under deleting any vertex and under extending by any missing vertex when `h.length < min k G.n`. -/
@[expose] def pruneStrategyStep (G : UGraphInstance) (k : ℕ) (H : List PartialCol) :
    List PartialCol :=
  H.filter fun h ↦
    (h.all fun p ↦ H.contains (eraseVertex h p.1)) &&
    (decide (min k G.n ≤ h.length) ||
      (List.range G.n).all fun v ↦
        inDom h v ||
          ([0, 1, 2] : List ℕ).any fun c ↦ H.contains (insertSorted h (v, c)))

/-- Run `P` pruning rounds starting from `initPartialCols G k P`. -/
@[expose] def computeStrategy (G : UGraphInstance) (k P : ℕ) : List PartialCol :=
  (pruneStrategyStep G k)^[P] (initPartialCols G k P)

theorem mem_pruneStrategyStep {G : UGraphInstance} {k : ℕ} {H : List PartialCol} {h : PartialCol} :
    h ∈ pruneStrategyStep G k H ↔
      h ∈ H ∧
      (∀ p ∈ h, eraseVertex h p.1 ∈ H) ∧
      (min k G.n ≤ h.length ∨
        ∀ v < G.n, inDom h v = true ∨
          ∃ c ∈ ([0, 1, 2] : List ℕ), insertSorted h (v, c) ∈ H) := by
  simp only [pruneStrategyStep, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    List.mem_range]

theorem pruneStrategyStep_sublist (G : UGraphInstance) (k : ℕ) (H : List PartialCol) :
    pruneStrategyStep G k H <+ H :=
  List.filter_sublist

theorem iterate_pruneStrategyStep_sublist (G : UGraphInstance) (k : ℕ) (H : List PartialCol) :
    ∀ i, (pruneStrategyStep G k)^[i] H <+ H := by
  intro i
  induction i with
  | zero => exact List.Sublist.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (pruneStrategyStep_sublist G k _).trans ih

@[fun_prop]
theorem computableInPolyTime_pruneStrategyStep :
    ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × List PartialCol ↦ pruneStrategyStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUGraph encUnary) encStrategy) encStrategy := by
  unfold pruneStrategyStep
  fun_prop

@[fun_prop]
theorem computableInPolyTime_computeStrategy :
    ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × ℕ ↦ computeStrategy p.1.1 p.1.2 p.2)
      (encPair (encPair encUGraph encUnary) encUnary) encStrategy := by
  unfold computeStrategy
  refine ComputableInPolyTime.iterateWith
    (par := fun p : (UGraphInstance × ℕ) × ℕ ↦ p.1)
    (count := fun p : (UGraphInstance × ℕ) × ℕ ↦ p.2)
    (init := fun p : (UGraphInstance × ℕ) × ℕ ↦ initPartialCols p.1.1 p.1.2 p.2)
    (step := fun q H ↦ pruneStrategyStep q.1 q.2 H)
    (by fun_prop) (by fun_prop) computableInPolyTime_initPartialCols
    computableInPolyTime_pruneStrategyStep
    computableInPolyTime_initPartialCols.polyBounded_length ?_
  intro p i _
  exact length_encList_sublist encPartialCol (iterate_pruneStrategyStep_sublist p.1.1 p.1.2 _ i)

/-! ### Candidate A: Closed Neighborhood List-2-Coloring via 2-SAT -/

/-- Vertices of `Y` belonging to `S ∪ N_Y(S)` where `S = dom(h)`. -/
@[expose] def closedNbhd (G : UGraphInstance) (Y : List ℕ) (h : PartialCol) : List ℕ :=
  Y.filter fun v ↦ h.any fun p ↦ decide (p.1 = v) || G.adjN p.1 v

/-- Strict open neighborhood `N_Y(S) = {v ∈ Y \ dom(h) | ∃ u ∈ dom(h), G.Adj u v}`. -/
@[expose] def openNbhd (G : UGraphInstance) (Y : List ℕ) (h : PartialCol) : List ℕ :=
  Y.filter fun v ↦ !(inDom h v) && h.any fun p ↦ G.adjN p.1 v

/-- Colors in `{0, 1, 2}` not forbidden for vertex `v` by any adjacent vertex in `h`. -/
@[expose] def allowedColors (G : UGraphInstance) (h : PartialCol) (v : ℕ) : List ℕ :=
  ([0, 1, 2] : List ℕ).filter fun c ↦ h.all fun p ↦ !G.adjN p.1 v || decide (p.2 ≠ c)

/-- Candidate color for vertex `v` when its Boolean variable is `b`. -/
@[expose] def optColor (G : UGraphInstance) (h : PartialCol) (v : ℕ) (b : Bool) : ℕ :=
  let L := allowedColors G h v
  if b then (L.drop 1).headD (L.headD 0) else L.headD 0

/-- 2-SAT encoding of list-2-coloring on `N = openNbhd G Y h` with lists `allowedColors G h v`. -/
@[expose] def list2ColorCNF (G : UGraphInstance) (h : PartialCol) (N : List ℕ) : CNF ℕ :=
  N.flatMap fun u ↦
    (N.filter fun v ↦ G.adjN u v).flatMap fun v ↦
      ([(false, false), (false, true), (true, false), (true, true)] : List (Bool × Bool)).filter
        (fun bb ↦ decide (optColor G h u bb.1 = optColor G h v bb.2))
      |>.map fun bb ↦ [(u, !bb.1), (v, !bb.2)]

/-- Proper `3`-coloring of `dom(h) ∪ openNbhd G Y h` computed via `TwoSAT.assignment`. -/
@[expose] def colorClosedNbhd (G : UGraphInstance) (Y : List ℕ) (h : PartialCol) : PartialCol :=
  let N := openNbhd G Y h
  let φ := list2ColorCNF G h N
  h ++ N.map fun v ↦ (v, optColor G h v (TwoSAT.assignment φ v))

theorem mem_closedNbhd {G : UGraphInstance} {Y : List ℕ} {h : PartialCol} {v : ℕ} :
    v ∈ closedNbhd G Y h ↔ v ∈ Y ∧ ∃ p ∈ h, p.1 = v ∨ G.adjN p.1 v = true := by
  simp [closedNbhd]

@[simp]
theorem closedNbhd_nil (G : UGraphInstance) (Y : List ℕ) : closedNbhd G Y [] = [] := by
  simp [closedNbhd]

theorem mem_openNbhd {G : UGraphInstance} {Y : List ℕ} {h : PartialCol} {v : ℕ} :
    v ∈ openNbhd G Y h ↔ v ∈ Y ∧ inDom h v = false ∧ ∃ p ∈ h, G.adjN p.1 v = true := by
  simp [openNbhd]

@[simp]
theorem openNbhd_nil (G : UGraphInstance) (Y : List ℕ) : openNbhd G Y [] = [] := by
  simp [openNbhd]

theorem mem_allowedColors {G : UGraphInstance} {h : PartialCol} {v c : ℕ} :
    c ∈ allowedColors G h v ↔
      c ∈ ([0, 1, 2] : List ℕ) ∧ ∀ p ∈ h, G.adjN p.1 v = true → p.2 ≠ c := by
  simp only [allowedColors, List.mem_filter, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨hc, fun p hp hadj ↦ ?_⟩
    rcases hall p hp with hno | hne
    · exact absurd hadj hno
    · exact hne
  · rintro ⟨hc, hall⟩
    refine ⟨hc, fun p hp ↦ ?_⟩
    by_cases hadj : G.adjN p.1 v = true
    · exact Or.inr (hall p hp hadj)
    · exact Or.inl hadj

theorem optColor_eq (G : UGraphInstance) (h : PartialCol) (v : ℕ) (b : Bool) :
    optColor G h v b =
      if b then ((allowedColors G h v).drop 1).headD ((allowedColors G h v).headD 0)
      else (allowedColors G h v).headD 0 :=
  rfl

theorem mem_list2ColorCNF {G : UGraphInstance} {h : PartialCol} {N : List ℕ} {c : Clause ℕ} :
    c ∈ list2ColorCNF G h N ↔
      ∃ u ∈ N, ∃ v ∈ N, G.adjN u v = true ∧
        ∃ b₁ b₂ : Bool, optColor G h u b₁ = optColor G h v b₂ ∧
          c = [(u, !b₁), (v, !b₂)] := by
  simp only [list2ColorCNF, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hadj⟩, ⟨b₁, b₂⟩, ⟨_, heq⟩, rfl⟩
    exact ⟨u, hu, v, hv, hadj, b₁, b₂, heq, rfl⟩
  · rintro ⟨u, hu, v, hv, hadj, b₁, b₂, heq, rfl⟩
    refine ⟨u, hu, v, ⟨hv, hadj⟩, (b₁, b₂), ⟨?_, heq⟩, rfl⟩
    cases b₁ <;> cases b₂ <;> simp

@[simp]
theorem colorClosedNbhd_nil (G : UGraphInstance) (Y : List ℕ) : colorClosedNbhd G Y [] = [] := by
  simp [colorClosedNbhd]

theorem colorClosedNbhd_eq_append (G : UGraphInstance) (Y : List ℕ) (h : PartialCol) :
    colorClosedNbhd G Y h =
      h ++ (openNbhd G Y h).map fun v ↦
        (v, optColor G h v (TwoSAT.assignment (list2ColorCNF G h (openNbhd G Y h)) v)) :=
  rfl

/-- Scan `H` for an `s`-element partial coloring `h` with `dom(h) ⊆ Y` maximizing
`(closedNbhd G Y h).length`. -/
@[expose] def pickBestA (G : UGraphInstance) (H : List PartialCol) (Y : List ℕ) (s : ℕ) :
    PartialCol :=
  H.foldl (fun best h ↦
    if decide (h.length = s) && (h.all fun p ↦ Y.contains p.1) &&
        decide ((closedNbhd G Y best).length < (closedNbhd G Y h).length) then
      h
    else
      best) []

@[fun_prop]
theorem computableInPolyTime_closedNbhd {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {Y : α → List ℕ} {h : α → PartialCol}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hY : ComputableInPolyTime Y encIn encVertList)
    (hh : ComputableInPolyTime h encIn encPartialCol) :
    ComputableInPolyTime (fun a ↦ closedNbhd (g a) (Y a) (h a)) encIn encVertList := by
  unfold closedNbhd
  fun_prop

@[fun_prop]
theorem computableInPolyTime_openNbhd {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {Y : α → List ℕ} {h : α → PartialCol}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hY : ComputableInPolyTime Y encIn encVertList)
    (hh : ComputableInPolyTime h encIn encPartialCol) :
    ComputableInPolyTime (fun a ↦ openNbhd (g a) (Y a) (h a)) encIn encVertList := by
  unfold openNbhd
  fun_prop

@[fun_prop]
theorem computableInPolyTime_allowedColors {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {h : α → PartialCol} {v : α → ℕ}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hh : ComputableInPolyTime h encIn encPartialCol)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ allowedColors (g a) (h a) (v a)) encIn encVertList := by
  unfold allowedColors
  fun_prop

@[fun_prop]
theorem computableInPolyTime_optColor {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {h : α → PartialCol} {v : α → ℕ} {b : α → Bool}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hh : ComputableInPolyTime h encIn encPartialCol)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a ↦ optColor (g a) (h a) (v a) (b a)) encIn encUnary := by
  unfold optColor
  have hL : ComputableInPolyTime (fun a ↦ allowedColors (g a) (h a) (v a)) encIn encVertList :=
    computableInPolyTime_allowedColors hg hh hv
  have h0 : ComputableInPolyTime (fun a ↦ (allowedColors (g a) (h a) (v a)).headD 0)
      encIn encUnary :=
    ComputableInPolyTime.listHeadDWithInput hL (.const 0)
  have h1 : ComputableInPolyTime
      (fun a ↦ ((allowedColors (g a) (h a) (v a)).drop 1).headD
        ((allowedColors (g a) (h a) (v a)).headD 0))
      encIn encUnary :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listDropWithInput hL (.const 1)) h0
  exact ComputableInPolyTime.ite' hb h1 h0

@[fun_prop]
theorem computableInPolyTime_list2ColorCNF {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {h : α → PartialCol} {N : α → List ℕ}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hh : ComputableInPolyTime h encIn encPartialCol)
    (hN : ComputableInPolyTime N encIn encVertList) :
    ComputableInPolyTime (fun a ↦ list2ColorCNF (g a) (h a) (N a)) encIn encCNF := by
  unfold list2ColorCNF
  have hinner : ComputableInPolyTime
      (fun q : ((α × ℕ) × ℕ) ↦
        (([(false, false), (false, true), (true, false), (true, true)] : List (Bool × Bool)).filter
          fun bb ↦ decide (optColor (g q.1.1) (h q.1.1) q.1.2 bb.1 =
            optColor (g q.1.1) (h q.1.1) q.2 bb.2)).map
          fun bb ↦ [(q.1.2, !bb.1), (q.2, !bb.2)])
      (encPair (encPair encIn encUnary) encUnary) encCNF := by
    refine ComputableInPolyTime.mapFilterConst
      ([(false, false), (false, true), (true, false), (true, true)] : List (Bool × Bool))
      (fun bb _ ↦ by fun_prop)
      (fun bb _ ↦ by
        have hl1 : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ ↦ (q.1.2, !bb.1))
            (encPair (encPair encIn encUnary) encUnary) (encPair encNat encBool) := by
          exact (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod (.const (!bb.1))
        have hl2 : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ ↦ (q.2, !bb.2))
            (encPair (encPair encIn encUnary) encUnary) (encPair encNat encBool) := by
          exact (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod (.const (!bb.2))
        fun_prop)
  fun_prop

@[fun_prop]
theorem computableInPolyTime_colorClosedNbhd {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {Y : α → List ℕ} {h : α → PartialCol}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hY : ComputableInPolyTime Y encIn encVertList)
    (hh : ComputableInPolyTime h encIn encPartialCol) :
    ComputableInPolyTime (fun a ↦ colorClosedNbhd (g a) (Y a) (h a)) encIn encPartialCol := by
  unfold colorClosedNbhd
  have hassgn : ComputableInPolyTime
      (fun q : α × ℕ ↦ TwoSAT.assignment (list2ColorCNF (g q.1) (h q.1) (openNbhd (g q.1) (Y q.1)
        (h q.1))) q.2)
      (encPair encIn encUnary) encBool :=
    TwoSAT.computableInPolyTime_assignment.comp
      ((computableInPolyTime_list2ColorCNF (hg.comp (by fun_prop)) (hh.comp (by fun_prop))
        (computableInPolyTime_openNbhd (hg.comp (by fun_prop)) (hY.comp (by fun_prop))
          (hh.comp (by fun_prop)))).prod
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  fun_prop

private theorem pickBestA_prefix_mem (G : UGraphInstance) (H : List PartialCol)
    (Y : List ℕ) (s : ℕ) (i : ℕ) :
    let res := (H.take i).foldl (fun best h ↦
      if decide (h.length = s) && (h.all fun p ↦ Y.contains p.1) &&
          decide ((closedNbhd G Y best).length < (closedNbhd G Y h).length) then
        h
      else
        best) []
    res = [] ∨ res ∈ H := by
  have hgen : ∀ l : List PartialCol, (∀ h ∈ l, h ∈ H) →
      let res := l.foldl (fun best h ↦
        if decide (h.length = s) && (h.all fun p ↦ Y.contains p.1) &&
            decide ((closedNbhd G Y best).length < (closedNbhd G Y h).length) then
          h
        else
          best) []
      res = [] ∨ res ∈ H := by
    intro l
    suffices ∀ init, (init = [] ∨ init ∈ H) → (∀ h ∈ l, h ∈ H) →
        let res := l.foldl (fun best h ↦
          if decide (h.length = s) && (h.all fun p ↦ Y.contains p.1) &&
              decide ((closedNbhd G Y best).length < (closedNbhd G Y h).length) then
            h
          else
            best) init
        res = [] ∨ res ∈ H from this [] (Or.inl rfl)
    induction l with
    | nil => intro init hinit _; exact hinit
    | cons h t ih =>
      intro init hinit hsub
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
      split_ifs
      · exact Or.inr (hsub h List.mem_cons_self)
      · exact hinit
  exact hgen (H.take i) (fun h hh ↦ List.mem_of_mem_take hh)

@[fun_prop]
theorem computableInPolyTime_pickBestA {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {H : α → List PartialCol} {Y : α → List ℕ} {s : α → ℕ}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hH : ComputableInPolyTime H encIn encStrategy)
    (hY : ComputableInPolyTime Y encIn encVertList)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a ↦ pickBestA (g a) (H a) (Y a) (s a)) encIn encPartialCol := by
  unfold pickBestA
  have hstep : ComputableInPolyTime
      (fun q : (((UGraphInstance × List ℕ) × ℕ) × PartialCol) × PartialCol ↦
        if decide (q.2.length = q.1.1.2) && (q.2.all fun p ↦ q.1.1.1.2.contains p.1) &&
            decide ((closedNbhd q.1.1.1.1 q.1.1.1.2 q.1.2).length <
              (closedNbhd q.1.1.1.1 q.1.1.1.2 q.2).length) then
          q.2
        else
          q.1.2)
      (encPair (encPair (encPair (encPair encUGraph encVertList) encUnary) encPartialCol)
        encPartialCol) encPartialCol := by
    have hlen : ComputableInPolyTime
        (fun q : (((UGraphInstance × List ℕ) × ℕ) × PartialCol) × PartialCol ↦
          decide (q.2.length = q.1.1.2))
        (encPair (encPair (encPair (encPair encUGraph encVertList) encUnary) encPartialCol)
          encPartialCol) encBool :=
      ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.length_list encVertCol).comp (by fun_prop)) (by fun_prop)
    have hall : ComputableInPolyTime
        (fun q : (((UGraphInstance × List ℕ) × ℕ) × PartialCol) × PartialCol ↦
          q.2.all fun p ↦ q.1.1.1.2.contains p.1)
        (encPair (encPair (encPair (encPair encUGraph encVertList) encUnary) encPartialCol)
          encPartialCol) encBool := by fun_prop
    have hlt : ComputableInPolyTime
        (fun q : (((UGraphInstance × List ℕ) × ℕ) × PartialCol) × PartialCol ↦
          decide ((closedNbhd q.1.1.1.1 q.1.1.1.2 q.1.2).length <
            (closedNbhd q.1.1.1.1 q.1.1.1.2 q.2).length))
        (encPair (encPair (encPair (encPair encUGraph encVertList) encUnary) encPartialCol)
          encPartialCol) encBool :=
      ComputableInPolyTime.unary_lt'
        ((ComputableInPolyTime.length_list encUnary).comp (by fun_prop))
        ((ComputableInPolyTime.length_list encUnary).comp (by fun_prop))
    have hcond : ComputableInPolyTime
        (fun q : (((UGraphInstance × List ℕ) × ℕ) × PartialCol) × PartialCol ↦
          decide (q.2.length = q.1.1.2) && (q.2.all fun p ↦ q.1.1.1.2.contains p.1) &&
            decide ((closedNbhd q.1.1.1.1 q.1.1.1.2 q.1.2).length <
              (closedNbhd q.1.1.1.1 q.1.1.1.2 q.2).length))
        (encPair (encPair (encPair (encPair encUGraph encVertList) encUnary) encPartialCol)
          encPartialCol) encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hlen.prod hall)).prod hlt)
    exact ComputableInPolyTime.ite' hcond (by fun_prop) (by fun_prop)
  refine ComputableInPolyTime.foldlWith
    (par := fun a ↦ ((g a, Y a), s a))
    (step := fun par best h ↦
      if decide (h.length = par.2) && (h.all fun p ↦ par.1.2.contains p.1) &&
          decide ((closedNbhd par.1.1 par.1.2 best).length <
            (closedNbhd par.1.1 par.1.2 h).length) then
        h
      else
        best)
    (by fun_prop) hH (.const [])
    hstep
    hH.polyBounded_length ?_
  intro a i _
  rcases pickBestA_prefix_mem (g a) (H a) (Y a) (s a) i with heq | hmem
  · simp [heq]
  · exact SizedListEncoding.length_elem_le (encA := encPartialCol) (encL := encStrategy) _ _ hmem

/-! ### Candidate B: Greedy Disjoint Packing -/

/-- One greedy packing step: find the first `h ∈ H` of length `s` supported inside `Yrem` (with
`acc.length + h.length ≤ G.n`), remove `closedNbhd G Yrem h` from `Yrem`, and append `h` to
`acc`. -/
@[expose] def greedyPackStep (G : UGraphInstance) (H : List PartialCol) (s : ℕ)
    (st : List ℕ × PartialCol) : List ℕ × PartialCol :=
  match H.find? fun h ↦
      decide (h.length = s) && (h.all fun p ↦ st.1.contains p.1) &&
      decide (st.2.length + h.length ≤ G.n) with
  | none => st
  | some h =>
    let kill := closedNbhd G st.1 h
    (st.1.filter fun v ↦ !kill.contains v, st.2 ++ h)

/-- Greedily pack disjoint `s`-element partial colorings from `H` inside `Y` with no cross-edges. -/
@[expose] def greedyPack (G : UGraphInstance) (H : List PartialCol) (Y : List ℕ) (s : ℕ) :
    PartialCol :=
  ((greedyPackStep G H s)^[G.n] (Y, [])).2

theorem greedyPackStep_of_find?_none {G : UGraphInstance} {H : List PartialCol} {s : ℕ}
    {st : List ℕ × PartialCol}
    (hfind : H.find? (fun h ↦ decide (h.length = s) && (h.all fun p ↦ st.1.contains p.1) &&
      decide (st.2.length + h.length ≤ G.n)) = none) :
    greedyPackStep G H s st = st := by
  unfold greedyPackStep
  rw [hfind]

theorem greedyPackStep_of_find?_some {G : UGraphInstance} {H : List PartialCol} {s : ℕ}
    {st : List ℕ × PartialCol} {h : PartialCol}
    (hfind : H.find? (fun h ↦ decide (h.length = s) && (h.all fun p ↦ st.1.contains p.1) &&
      decide (st.2.length + h.length ≤ G.n)) = some h) :
    greedyPackStep G H s st =
      (st.1.filter fun v ↦ !(closedNbhd G st.1 h).contains v, st.2 ++ h) := by
  unfold greedyPackStep
  rw [hfind]

@[simp]
theorem greedyPack_zero (G : UGraphInstance) (H : List PartialCol) (Y : List ℕ) :
    greedyPack G H Y 0 = [] := by
  have hnil : ∀ i, ((greedyPackStep G H 0)^[i] (Y, [])).2 = [] := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [Function.iterate_succ_apply', greedyPackStep]
      cases hfind : H.find? _ with
      | none => exact ih
      | some h =>
        have hp := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        rw [ih, List.eq_nil_of_length_eq_zero hp.1.1]; rfl
  exact hnil G.n

private theorem greedyPackStep_inv (G : UGraphInstance) (H : List PartialCol) (s : ℕ)
    (Y : List ℕ) (i : ℕ) :
    let st := (greedyPackStep G H s)^[i] (Y, [])
    st.1 <+ Y ∧ st.2.length ≤ G.n ∧
      ∀ p ∈ st.2, ∃ h ∈ H, p ∈ h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases ih with ⟨hsub, hlen, hmem⟩
    simp only [Function.iterate_succ_apply', greedyPackStep]
    cases hfind : H.find? (fun h ↦ decide (h.length = s) &&
        (h.all fun p ↦ ((greedyPackStep G H s)^[i] (Y, [])).1.contains p.1) &&
        decide (((greedyPackStep G H s)^[i] (Y, [])).2.length + h.length ≤ G.n)) with
    | none => exact ⟨hsub, hlen, hmem⟩
    | some h =>
      have hHmem : h ∈ H := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      refine ⟨List.filter_sublist.trans hsub, by simpa [List.length_append] using hpred.2, ?_⟩
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hmem p hp1
      · exact ⟨h, hHmem, hp2⟩

@[fun_prop]
theorem computableInPolyTime_greedyPackStep :
    ComputableInPolyTime
      (fun p : ((UGraphInstance × List PartialCol) × ℕ) × (List ℕ × PartialCol) ↦
        greedyPackStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUGraph encStrategy) encUnary)
        (encPair encVertList encPartialCol))
      (encPair encVertList encPartialCol) := by
  have heq : ∀ p : ((UGraphInstance × List PartialCol) × ℕ) × (List ℕ × PartialCol),
      greedyPackStep p.1.1.1 p.1.1.2 p.1.2 p.2 =
        Option.elim (p.1.1.2.find? fun h ↦
            decide (h.length = p.1.2) && (h.all fun q ↦ p.2.1.contains q.1) &&
            decide (p.2.2.length + h.length ≤ p.1.1.1.n))
          p.2
          (fun h ↦
            let kill := closedNbhd p.1.1.1 p.2.1 h
            (p.2.1.filter fun v ↦ !kill.contains v, p.2.2 ++ h)) := by
    intro p
    unfold greedyPackStep
    cases p.1.1.2.find? _ <;> rfl
  simp only [heq]
  refine ComputableInPolyTime.optionElimWithInput (by fun_prop) (by fun_prop) ?_
  fun_prop

@[fun_prop]
theorem computableInPolyTime_greedyPack {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {H : α → List PartialCol} {Y : α → List ℕ} {s : α → ℕ}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hH : ComputableInPolyTime H encIn encStrategy)
    (hY : ComputableInPolyTime Y encIn encVertList)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a ↦ greedyPack (g a) (H a) (Y a) (s a)) encIn encPartialCol := by
  unfold greedyPack
  let bound : α → ℕ := fun a ↦
    2 * (encVertList (Y a)).length + 1 +
      (g a).n * (2 * (encStrategy (H a)).length + 1)
  have hbound : PolyBounded (fun a ↦ (encIn a).length) bound := by
    have hlenY : PolyBounded (fun a ↦ (encIn a).length)
        (fun a ↦ (encVertList (Y a)).length) :=
      ((ComputableInPolyTime.encoding_length encVertList).comp hY).polyBounded
    have hlenH : PolyBounded (fun a ↦ (encIn a).length)
        (fun a ↦ (encStrategy (H a)).length) :=
      ((ComputableInPolyTime.encoding_length encStrategy).comp hH).polyBounded
    have hN : PolyBounded (fun a ↦ (encIn a).length) (fun a ↦ (g a).n) :=
      (computableInPolyTime_ugraph_n' hg).polyBounded
    exact (((hlenY.mul (.const 2)).add (.const 1)).add
      (hN.mul ((hlenH.mul (.const 2)).add (.const 1)))).mono fun a ↦ by
        dsimp only [bound]; ring_nf; omega
  have hiter : ComputableInPolyTime
      (fun a ↦ (greedyPackStep (g a) (H a) (s a))^[(g a).n] (Y a, []))
      encIn (encPair encVertList encPartialCol) := by
    refine ComputableInPolyTime.iterateWith
      (par := fun a ↦ ((g a, H a), s a))
      (count := fun a ↦ (g a).n)
      (init := fun a ↦ (Y a, []))
      (step := fun q ↦ greedyPackStep q.1.1 q.1.2 q.2)
      ((hg.prod hH).prod hs) (computableInPolyTime_ugraph_n' hg) (hY.prod (.const []))
      computableInPolyTime_greedyPackStep hbound ?_
    intro a i _
    rcases greedyPackStep_inv (g a) (H a) (s a) (Y a) i with ⟨hsub, hlen, hmem⟩
    have h1 : (encVertList ((greedyPackStep (g a) (H a) (s a))^[i] (Y a, [])).1).length ≤
        (encVertList (Y a)).length :=
      length_encList_sublist encUnary hsub
    have h2 : (encPartialCol ((greedyPackStep (g a) (H a) (s a))^[i] (Y a, [])).2).length ≤
        (g a).n * (2 * (encStrategy (H a)).length + 1) := by
      refine (length_encList_le encVertCol _ fun p hp ↦ ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      rcases hmem p hp with ⟨h, hh, hph⟩
      exact (SizedListEncoding.length_elem_le (encA := encVertCol) (encL := encPartialCol)
        h p hph).trans
        (SizedListEncoding.length_elem_le (encA := encPartialCol) (encL := encStrategy)
          (H a) h hh)
    simp only [length_encPair]
    dsimp only [bound]
    omega
  exact hiter.snd'

/-! ### Main Iterative Coloring Loop -/

/-- Select the next `3`-colorable partial coloring `part` from `Y` during a coloring round. -/
@[expose] def selectRoundPart (G : UGraphInstance) (k : ℕ) (H : List PartialCol)
    (Y : List ℕ) : PartialCol :=
  let rawPart : PartialCol :=
    if decide (Y.length ≤ k) then
      (H.find? fun h ↦ decide (h.length = Y.length) && h.all fun p ↦ Y.contains p.1).getD []
    else if decide (3 ≤ k) then
      let s := k - 3
      let bestA := pickBestA G H Y s
      let partA := colorClosedNbhd G Y bestA
      let partB := greedyPack G H Y s
      if decide (partB.length ≤ partA.length) then partA else partB
    else
      [(Y.headD 0, 0)]
  if rawPart.isEmpty then [(Y.headD 0, 0)] else rawPart

/-- One round of the iterative coloring algorithm: peel a `3`-colorable subset `part` from `Y`
using `selectRoundPart`, shift its colors by `offset`, and increment `offset` by `3`. -/
@[expose] def colorRoundStep (G : UGraphInstance) (k : ℕ) (H : List PartialCol)
    (st : (List ℕ × PartialCol) × ℕ) : (List ℕ × PartialCol) × ℕ :=
  let Y := st.1.1
  let col := st.1.2
  let offset := st.2
  if Y.isEmpty then
    st
  else
    let part := selectRoundPart G k H Y
    let shifted : PartialCol :=
      (part.filter fun p ↦ Y.contains p.1).map fun p ↦ (p.1, offset + (p.2 % 3))
    let Y' := Y.filter fun v ↦ !(shifted.any fun p ↦ decide (p.1 = v))
    ((Y', (col ++ shifted).take G.n), offset + 3)

/-- Padded approximate graph coloring algorithm: compute a `k`-strategy `H` (using unary pad `P`),
iteratively peel `3`-colorable subsets for `G.n` rounds, and read off the resulting color list of
length `G.n`. -/
@[expose] def colorGraphPadded (G : UGraphInstance) (k P : ℕ) : List ℕ :=
  let H := computeStrategy G k P
  let finalSt := (colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)
  (List.range G.n).map fun v ↦ lookupColor finalSt.1.2 v

theorem selectRoundPart_of_le_of_find?_some {G : UGraphInstance} {k : ℕ} {H : List PartialCol}
    {Y : List ℕ} {h : PartialCol} (hYk : Y.length ≤ k) (hne : h ≠ [])
    (hfind : H.find? (fun h ↦ decide (h.length = Y.length) && h.all fun p ↦ Y.contains p.1) =
      some h) :
    selectRoundPart G k H Y = h := by
  have hise : h.isEmpty = false := by cases h <;> simp_all
  unfold selectRoundPart
  simp only [hYk, decide_true, ite_true, hfind, Option.getD_some, hise, Bool.false_eq_true,
    ite_false]

theorem selectRoundPart_of_gt_ge_three {G : UGraphInstance} {k : ℕ} {H : List PartialCol}
    {Y : List ℕ} (hYk : k < Y.length) (hk3 : 3 ≤ k) :
    selectRoundPart G k H Y =
      let s := k - 3
      let partA := colorClosedNbhd G Y (pickBestA G H Y s)
      let partB := greedyPack G H Y s
      let rawPart := if decide (partB.length ≤ partA.length) then partA else partB
      if rawPart.isEmpty then [(Y.headD 0, 0)] else rawPart := by
  have hnotk : ¬ Y.length ≤ k := by omega
  simp [selectRoundPart, hnotk, hk3]

theorem selectRoundPart_of_gt_lt_three {G : UGraphInstance} {k : ℕ} {H : List PartialCol}
    {Y : List ℕ} (hYk : k < Y.length) (hk3 : k < 3) :
    selectRoundPart G k H Y = [(Y.headD 0, 0)] := by
  have hnotk : ¬ Y.length ≤ k := by omega
  have hnot3 : ¬ 3 ≤ k := by omega
  simp [selectRoundPart, hnotk, hnot3]

@[simp]
theorem colorRoundStep_nil (G : UGraphInstance) (k : ℕ) (H : List PartialCol)
    (col : PartialCol) (offset : ℕ) :
    colorRoundStep G k H (([], col), offset) = (([], col), offset) := by
  simp [colorRoundStep]

theorem colorRoundStep_of_ne_nil (G : UGraphInstance) (k : ℕ) (H : List PartialCol)
    {Y : List ℕ} (hYne : Y ≠ []) (col : PartialCol) (offset : ℕ) :
    colorRoundStep G k H ((Y, col), offset) =
      let part := selectRoundPart G k H Y
      let shifted : PartialCol :=
        (part.filter fun p ↦ Y.contains p.1).map fun p ↦ (p.1, offset + (p.2 % 3))
      let Y' := Y.filter fun v ↦ !(shifted.any fun p ↦ decide (p.1 = v))
      ((Y', (col ++ shifted).take G.n), offset + 3) := by
  have hE : Y.isEmpty = false := by cases Y <;> simp_all
  simp [colorRoundStep, hE]

@[simp]
theorem length_colorGraphPadded (G : UGraphInstance) (k P : ℕ) :
    (colorGraphPadded G k P).length = G.n := by
  simp [colorGraphPadded]

theorem getD_colorGraphPadded (G : UGraphInstance) (k P : ℕ) {v : ℕ} (hv : v < G.n) :
    (colorGraphPadded G k P).getD v 0 =
      lookupColor ((colorRoundStep G k (computeStrategy G k P))^[G.n]
        ((List.range G.n, []), 0)).1.2 v := by
  simp [colorGraphPadded, List.getD_eq_getElem?_getD, hv]

private theorem colorRoundStep_inv (G : UGraphInstance) (k : ℕ) (H : List PartialCol) (i : ℕ) :
    let st := (colorRoundStep G k H)^[i] ((List.range G.n, []), 0)
    st.1.1 <+ List.range G.n ∧
    st.1.2.length ≤ G.n ∧
    st.2 ≤ 3 * i ∧
    ∀ p ∈ st.1.2, p.1 < G.n ∧ p.2 < 3 * i + 3 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases ih with ⟨hYsub, hcolLen, hoff, hcolMem⟩
    simp only [Function.iterate_succ_apply', colorRoundStep]
    split_ifs with hE
    · refine ⟨hYsub, hcolLen, by omega, fun p hp ↦ ?_⟩
      have ⟨h1, h2⟩ := hcolMem p hp
      exact ⟨h1, by omega⟩
    · refine ⟨List.filter_sublist.trans hYsub, List.length_take_le _ _, by omega, ?_⟩
      intro p hp
      rcases List.mem_append.mp (List.mem_of_mem_take hp) with hp1 | hp2
      · have ⟨h1, h2⟩ := hcolMem p hp1
        exact ⟨h1, by omega⟩
      · rw [List.mem_map] at hp2
        rcases hp2 with ⟨q, hq, rfl⟩
        have hqY : q.1 ∈ ((colorRoundStep G k H)^[i] ((List.range G.n, []), 0)).1.1 :=
          List.contains_iff_mem.mp (List.mem_filter.mp hq).2
        have hqR : q.1 < G.n := List.mem_range.mp (hYsub.subset hqY)
        have hmod : q.2 % 3 < 3 := Nat.mod_lt _ (by omega)
        exact ⟨hqR, by omega⟩

@[fun_prop]
theorem computableInPolyTime_modThree {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a ↦ f a % 3) encIn encUnary := by
  have hmod : ComputableInPolyTime (fun n : ℕ ↦ n % 3) encUnary encUnary := by
    let step : ℕ → ℕ := fun r ↦ if r = 2 then 0 else r + 1
    have hstep : ComputableInPolyTime step encUnary encUnary := by unfold step; fun_prop
    have hiter : ComputableInPolyTime (fun n : ℕ ↦ step^[n] 0) encUnary encUnary := by
      refine ComputableInPolyTime.iterate ComputableInPolyTime.id' (.const 0) hstep
        (bound := fun _ ↦ 2) (.const 2) ?_
      intro n i _
      have hle : step^[i] 0 ≤ 2 := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          change (if step^[i] 0 = 2 then 0 else step^[i] 0 + 1) ≤ 2
          split_ifs <;> omega
      simpa only [encUnary_apply, List.length_replicate] using hle
    have heq : ∀ n : ℕ, step^[n] 0 = n % 3 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp only [step]
        split_ifs <;> omega
    simpa only [heq] using hiter
  exact hmod.comp hf

@[fun_prop]
theorem computableInPolyTime_selectRoundPart {α : Type} {encIn : α ↪ List Bool}
    {g : α → UGraphInstance} {k : α → ℕ} {H : α → List PartialCol} {Y : α → List ℕ}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hH : ComputableInPolyTime H encIn encStrategy)
    (hY : ComputableInPolyTime Y encIn encVertList) :
    ComputableInPolyTime (fun a ↦ selectRoundPart (g a) (k a) (H a) (Y a))
      encIn encPartialCol := by
  unfold selectRoundPart
  have hsmall : ComputableInPolyTime
      (fun a ↦ ((H a).find? fun h ↦
        decide (h.length = (Y a).length) && h.all fun p ↦ (Y a).contains p.1).getD [])
      encIn encPartialCol := by fun_prop
  have hpartA : ComputableInPolyTime
      (fun a ↦ colorClosedNbhd (g a) (Y a) (pickBestA (g a) (H a) (Y a) (k a - 3)))
      encIn encPartialCol := by fun_prop
  have hpartB : ComputableInPolyTime
      (fun a ↦ greedyPack (g a) (H a) (Y a) (k a - 3))
      encIn encPartialCol := by fun_prop
  have hbranchAB : ComputableInPolyTime
      (fun a ↦
        let partA := colorClosedNbhd (g a) (Y a) (pickBestA (g a) (H a) (Y a) (k a - 3))
        let partB := greedyPack (g a) (H a) (Y a) (k a - 3)
        if decide (partB.length ≤ partA.length) then partA else partB)
      encIn encPartialCol :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le'
        ((ComputableInPolyTime.length_list encVertCol).comp hpartB)
        ((ComputableInPolyTime.length_list encVertCol).comp hpartA))
      hpartA hpartB
  have hfallback : ComputableInPolyTime (fun a ↦ [((Y a).headD 0, 0)]) encIn encPartialCol := by
    fun_prop
  have hraw : ComputableInPolyTime
      (fun a ↦
        if decide ((Y a).length ≤ k a) then
          ((H a).find? fun h ↦
            decide (h.length = (Y a).length) && h.all fun p ↦ (Y a).contains p.1).getD []
        else if decide (3 ≤ k a) then
          let partA := colorClosedNbhd (g a) (Y a) (pickBestA (g a) (H a) (Y a) (k a - 3))
          let partB := greedyPack (g a) (H a) (Y a) (k a - 3)
          if decide (partB.length ≤ partA.length) then partA else partB
        else
          [((Y a).headD 0, 0)])
      encIn encPartialCol :=
    ComputableInPolyTime.ite' (by fun_prop) hsmall
      (ComputableInPolyTime.ite' (by fun_prop) hbranchAB hfallback)
  exact ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' encVertCol).comp hraw) hfallback hraw

@[fun_prop]
theorem computableInPolyTime_colorRoundStep :
    ComputableInPolyTime
      (fun p : ((UGraphInstance × ℕ) × List PartialCol) × ((List ℕ × PartialCol) × ℕ) ↦
        colorRoundStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUGraph encUnary) encStrategy)
        (encPair (encPair encVertList encPartialCol) encUnary))
      (encPair (encPair encVertList encPartialCol) encUnary) := by
  unfold colorRoundStep
  have hpart : ComputableInPolyTime
      (fun p : ((UGraphInstance × ℕ) × List PartialCol) × ((List ℕ × PartialCol) × ℕ) ↦
        selectRoundPart p.1.1.1 p.1.1.2 p.1.2 p.2.1.1)
      (encPair (encPair (encPair encUGraph encUnary) encStrategy)
        (encPair (encPair encVertList encPartialCol) encUnary))
      encPartialCol := by fun_prop
  have hshifted : ComputableInPolyTime
      (fun p : ((UGraphInstance × ℕ) × List PartialCol) × ((List ℕ × PartialCol) × ℕ) ↦
        ((selectRoundPart p.1.1.1 p.1.1.2 p.1.2 p.2.1.1).filter fun q ↦
          p.2.1.1.contains q.1).map fun q ↦ (q.1, p.2.2 + (q.2 % 3)))
      (encPair (encPair (encPair encUGraph encUnary) encStrategy)
        (encPair (encPair encVertList encPartialCol) encUnary))
      encPartialCol := by
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun p q ↦ p.2.1.1.contains q.1) hpart (by fun_prop)
    exact ComputableInPolyTime.mapWithInput (encB := encVertCol)
      (f := fun p q ↦ (q.1, p.2.2 + (q.2 % 3))) hfilt (by fun_prop)
  have hY' : ComputableInPolyTime
      (fun p : ((UGraphInstance × ℕ) × List PartialCol) × ((List ℕ × PartialCol) × ℕ) ↦
        let shifted := ((selectRoundPart p.1.1.1 p.1.1.2 p.1.2 p.2.1.1).filter fun q ↦
          p.2.1.1.contains q.1).map fun q ↦ (q.1, p.2.2 + (q.2 % 3))
        p.2.1.1.filter fun v ↦ !(shifted.any fun q ↦ decide (q.1 = v)))
      (encPair (encPair (encPair encUGraph encUnary) encStrategy)
        (encPair (encPair encVertList encPartialCol) encUnary))
      encVertList := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWithInput (hshifted.comp (by fun_prop)) (by fun_prop))
  have hcol0 : ComputableInPolyTime
      (fun p : ((UGraphInstance × ℕ) × List PartialCol) × ((List ℕ × PartialCol) × ℕ) ↦ p.2.1.2)
      (encPair (encPair (encPair encUGraph encUnary) encStrategy)
        (encPair (encPair encVertList encPartialCol) encUnary))
      encPartialCol := by fun_prop
  have hcol' : ComputableInPolyTime
      (fun p : ((UGraphInstance × ℕ) × List PartialCol) × ((List ℕ × PartialCol) × ℕ) ↦
        let shifted := ((selectRoundPart p.1.1.1 p.1.1.2 p.1.2 p.2.1.1).filter fun q ↦
          p.2.1.1.contains q.1).map fun q ↦ (q.1, p.2.2 + (q.2 % 3))
        (p.2.1.2 ++ shifted).take p.1.1.1.n)
      (encPair (encPair (encPair encUGraph encUnary) encStrategy)
        (encPair (encPair encVertList encPartialCol) encUnary))
      encPartialCol :=
    ComputableInPolyTime.listTakeWithInput
      ((ComputableInPolyTime.listAppend encVertCol).comp (hcol0.prod hshifted))
      (by fun_prop)
  have hoff' : ComputableInPolyTime
      (fun p : ((UGraphInstance × ℕ) × List PartialCol) × ((List ℕ × PartialCol) × ℕ) ↦
        p.2.2 + 3)
      (encPair (encPair (encPair encUGraph encUnary) encStrategy)
        (encPair (encPair encVertList encPartialCol) encUnary))
      encUnary := by fun_prop
  exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) ((hY'.prod hcol').prod hoff')

/-- **Master polynomial-time certificate**: the padded `k`-consistency approximate graph coloring
algorithm runs in polynomial time on `(G, k, P)` with `k` and `P` in unary. -/
theorem computableInPolyTime_colorGraphPadded :
    ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × ℕ ↦ colorGraphPadded p.1.1 p.1.2 p.2)
      (encPair (encPair encUGraph encUnary) encUnary) (encList encNat) := by
  unfold colorGraphPadded
  let bound : (UGraphInstance × ℕ) × ℕ → ℕ := fun p ↦
    let n := p.1.1.n
    2 * (2 * (encVertList (List.range n)).length + 1 +
      n * (2 * (2 * n + 1 + (3 * n + 3)) + 1)) + 1 + 3 * n
  have hbound : PolyBounded
      (fun p : (UGraphInstance × ℕ) × ℕ ↦
        (encPair (encPair encUGraph encUnary) encUnary p).length) bound := by
    have hlenR : PolyBounded
        (fun p : (UGraphInstance × ℕ) × ℕ ↦
          (encPair (encPair encUGraph encUnary) encUnary p).length)
        (fun p ↦ (encVertList (List.range p.1.1.n)).length) :=
      ((ComputableInPolyTime.encoding_length encVertList).comp (by fun_prop)).polyBounded
    have hN : PolyBounded
        (fun p : (UGraphInstance × ℕ) × ℕ ↦
          (encPair (encPair encUGraph encUnary) encUnary p).length) (fun p ↦ p.1.1.n) :=
      (computableInPolyTime_ugraph_n'
        (ComputableInPolyTime.fst encUGraph encUnary |>.comp
          (ComputableInPolyTime.fst _ _))).polyBounded
    have hinner := (((hN.mul (.const 5)).add (.const 4)).mul (.const 2)).add (.const 1)
    have hmid := (((hlenR.mul (.const 2)).add (.const 1)).add (hN.mul hinner))
    exact (((hmid.mul (.const 2)).add (.const 1)).add (hN.mul (.const 3))).mono fun p ↦ by
      dsimp only [bound]; ring_nf; omega
  have hiter : ComputableInPolyTime
      (fun p : (UGraphInstance × ℕ) × ℕ ↦
        (colorRoundStep p.1.1 p.1.2 (computeStrategy p.1.1 p.1.2 p.2))^[p.1.1.n]
          ((List.range p.1.1.n, []), 0))
      (encPair (encPair encUGraph encUnary) encUnary)
      (encPair (encPair encVertList encPartialCol) encUnary) := by
    refine ComputableInPolyTime.iterateWith
      (par := fun p : (UGraphInstance × ℕ) × ℕ ↦ (p.1, computeStrategy p.1.1 p.1.2 p.2))
      (count := fun p : (UGraphInstance × ℕ) × ℕ ↦ p.1.1.n)
      (init := fun p : (UGraphInstance × ℕ) × ℕ ↦ ((List.range p.1.1.n, []), 0))
      (step := fun q ↦ colorRoundStep q.1.1 q.1.2 q.2)
      ((ComputableInPolyTime.fst _ _).prod computableInPolyTime_computeStrategy)
      (by fun_prop) (by fun_prop)
      computableInPolyTime_colorRoundStep hbound ?_
    intro ⟨⟨G, k⟩, P⟩ i hi
    dsimp only at hi ⊢
    rcases colorRoundStep_inv G k (computeStrategy G k P) i with
      ⟨hYsub, hcolLen, hoff, hcolMem⟩
    have hYlen :
        (encVertList ((colorRoundStep G k (computeStrategy G k P))^[i]
          ((List.range G.n, []), 0)).1.1).length ≤ (encVertList (List.range G.n)).length :=
      length_encList_sublist encUnary hYsub
    have hcolEnc :
        (encPartialCol ((colorRoundStep G k (computeStrategy G k P))^[i]
          ((List.range G.n, []), 0)).1.2).length ≤
        G.n * (2 * (2 * G.n + 1 + (3 * G.n + 3)) + 1) := by
      refine (length_encList_le encVertCol _ fun q hq ↦ ?_).trans
        (Nat.mul_le_mul_right _ hcolLen)
      have ⟨h1, h2⟩ := hcolMem q hq
      simp only [encVertCol, length_encPair, encUnary_apply, List.length_replicate]
      omega
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    dsimp only [bound]
    omega
  have hlkp : ComputableInPolyTime
      (fun q : ((UGraphInstance × ℕ) × ℕ) × ℕ ↦
        lookupColor ((colorRoundStep q.1.1.1 q.1.1.2 (computeStrategy q.1.1.1 q.1.1.2 q.1.2))^[
          q.1.1.1.n] ((List.range q.1.1.1.n, []), 0)).1.2 q.2)
      (encPair (encPair (encPair encUGraph encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_lookupColor ((hiter.comp (by fun_prop)).fst'.snd') (by fun_prop))
  exact ComputableInPolyTime.mapWithInput (by fun_prop) hlkp

/-! ### Polynomial-Time Unary Width Schedule for Rational Exponents -/

/-- Exact integer width schedule `⌊n^{(b - 2a)/b}⌋ + 1` for rational `ε = a / b ∈ (0, 1/2)`. -/
@[expose] def ratWidth (a b n : ℕ) : ℕ :=
  (((List.range (n + 1)).filter fun m ↦ decide (m ^ b ≤ n ^ (b - 2 * a))).reverse.headD 0) + 1

/-- Computing `ratWidth a b n` in unary is polynomial-time for every fixed `a, b : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_ratWidth (a b : ℕ) :
    ComputableInPolyTime (ratWidth a b) encUnary encUnary := by
  unfold ratWidth
  have hpred : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ decide (p.2 ^ b ≤ p.1 ^ (b - 2 * a)))
      (encPair encUnary encUnary) encBool := by
    have hL : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 ^ b)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) (.const b)
    have hR : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 ^ (b - 2 * a))
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) (.const (b - 2 * a))
    exact ComputableInPolyTime.binary_le' hL hR
  fun_prop

/-- For `0 < a`, `2 * a < b`, and `n ≥ 1`, `n^{1 - 2a/b} ≤ ratWidth a b n ≤ 2 * n^{1 - 2a/b}`. -/
theorem ratWidth_bounds {a b n : ℕ} (ha : 0 < a) (hab : 2 * a < b) (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) ≤ (ratWidth a b n : ℝ) ∧
    (ratWidth a b n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set L := (List.range (n + 1)).filter fun m ↦ decide (m ^ b ≤ n ^ (b - 2 * a)) with hLdef
  have h0mem : 0 ∈ L := by
    simp only [hLdef, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, by simp [zero_pow (show b ≠ 0 by omega)]⟩
  have hLne : L ≠ [] := List.ne_nil_of_mem h0mem
  set m₀ := L.reverse.headD 0 with hm₀def
  have hm₀_mem : m₀ ∈ L := by
    rcases hrev : L.reverse with _ | ⟨x, xs⟩
    · exact absurd (List.reverse_eq_nil_iff.mp hrev) hLne
    · have hx : m₀ = x := by simp [hm₀def, hrev]
      rw [hx]
      exact List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)
  have hm₀_le : m₀ ≤ n ∧ m₀ ^ b ≤ n ^ (b - 2 * a) := by
    have h := List.mem_filter.mp hm₀_mem
    exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp h.1), of_decide_eq_true h.2⟩
  have hm₀_max : ∀ m ∈ L, m ≤ m₀ := by
    intro m hm
    have hsort : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    rcases hrev : L.reverse with _ | ⟨x, xs⟩
    · exact absurd (List.reverse_eq_nil_iff.mp hrev) hLne
    · have hrev_gt : L.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hsort
      rw [hrev] at hrev_gt
      have hmx : m ∈ x :: xs := hrev ▸ List.mem_reverse.mpr hm
      have hx : m₀ = x := by simp [hm₀def, hrev]
      rw [hx]
      rcases List.mem_cons.mp hmx with rfl | hxs
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hrev_gt).1 m hxs)
  have hexp_eq : 1 - 2 * ((a : ℝ) / (b : ℝ)) = ((b - 2 * a : ℕ) : ℝ) / (b : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * a ≤ b), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hbpos.ne']
  have hlower : (n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) ≤ ((m₀ + 1 : ℕ) : ℝ) := by
    by_cases hmn : m₀ = n
    · rw [hmn]
      have hle1 : 1 - 2 * ((a : ℝ) / (b : ℝ)) ≤ 1 := by
        have : 0 ≤ 2 * ((a : ℝ) / (b : ℝ)) := by positivity
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc
        (n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hle1
        _ = (n : ℝ) := Real.rpow_one _
        _ ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    · have hsucc_le_n : m₀ + 1 ≤ n := by omega
      have hsucc_not : m₀ + 1 ∉ L := fun hmem ↦ by
        have := hm₀_max (m₀ + 1) hmem; omega
      have hgt : n ^ (b - 2 * a) < (m₀ + 1) ^ b := by
        by_contra hle
        push Not at hle
        exact hsucc_not (List.mem_filter.mpr
          ⟨List.mem_range.mpr (by omega), decide_eq_true hle⟩)
      have hgtR : ((n : ℝ) ^ (b - 2 * a)) ≤ (((m₀ + 1 : ℕ) : ℝ) ^ b) := by
        exact_mod_cast hgt.le
      rw [hexp_eq]
      have hpow := Real.rpow_le_rpow (by positivity) hgtR (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
      rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hnpos.le,
        ← Real.rpow_natCast ((m₀ + 1 : ℕ) : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div, mul_one_div_cancel hbpos.ne', Real.rpow_one] at hpow
      exact hpow
  have hupper : ((m₀ + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) := by
    have hm₀_bound : (m₀ : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) := by
      have hleR : ((m₀ : ℝ) ^ b) ≤ ((n : ℝ) ^ (b - 2 * a)) := by exact_mod_cast hm₀_le.2
      rw [hexp_eq]
      have hpow := Real.rpow_le_rpow (by positivity) hleR (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
      rw [← Real.rpow_natCast (m₀ : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hnpos.le,
        mul_one_div_cancel hbpos.ne', Real.rpow_one, mul_one_div] at hpow
      exact hpow
    have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) := by
      rw [hexp_eq]
      exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    push_cast
    linarith
  exact ⟨by simpa [ratWidth, hLdef, hm₀def] using hlower,
    by simpa [ratWidth, hLdef, hm₀def] using hupper⟩

end Papers.arxiv_2107_05886
