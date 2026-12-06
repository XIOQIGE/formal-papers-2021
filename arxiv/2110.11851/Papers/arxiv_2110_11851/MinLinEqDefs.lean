module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.HardnessDefs
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Graph `\minLinEqQ` Definitions & Poly-Time Reduction (`arXiv:2110.11851`)

Defines the polynomial-time-encoded decision problem `MinLinEq q` for general-graph `\minLinEqQ`,
the deterministic reduction `maxCutToMinLinEq q : SimpleMaxCutInstance → MinLinEqInstance`, its
polynomial-time computability `computableInPolyTime_maxCutToMinLinEq`, and shared graph/assignment
helper lemmas used by `MinLinEqBranch3.lean`, `MinLinEqGeneral.lean`, and `HardnessRandom.lean`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section GeneralMinLinEq

/-- An instance of general-graph `\minLinEqQ`: `n` vertices, an `n × n` adjacency table `adjTable`
(symmetrized without self-loops), an `n × n` constraint table `cTable` (upper triangle `u < v`
defines `c u v mod q`), and a target upper bound `bound` on unsatisfied equations. -/
@[ext]
structure MinLinEqInstance where
  /-- Number of vertices `n` of the underlying graph. -/
  n : ℕ
  /-- Boolean adjacency table (symmetrized without self-loops in `toGraph`). -/
  adjTable : List (List Bool)
  /-- Constraint offset matrix; upper triangle `u < v` defines `c u v mod q`. -/
  cTable : List (List ℕ)
  /-- Target upper bound on the number of unsatisfied linear equations. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Standard dense encoding of `MinLinEqInstance`. -/
enc_structure encMinLinEq : MinLinEqInstance where
  n : encUnary,
  adjTable : (encList (encList encBool)),
  cTable : (encList (encList encNat)),
  bound : encNat

/-- Executable symmetrized loopless adjacency test on a `MinLinEqInstance`. -/
def MinLinEqInstance.hasEdge (x : MinLinEqInstance) (u v : ℕ) : Bool :=
  (u != v) && ((x.adjTable.getD u []).getD v false || (x.adjTable.getD v []).getD u false)

theorem MinLinEqInstance.hasEdge_symm (x : MinLinEqInstance) (u v : ℕ) :
    x.hasEdge u v = x.hasEdge v u := by
  unfold hasEdge
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [h1, h2, Bool.or_comm]

theorem MinLinEqInstance.hasEdge_eq (x : MinLinEqInstance) (u v : ℕ) :
    x.hasEdge u v =
      ((u != v) &&
        ((x.adjTable.getD u []).getD v false || (x.adjTable.getD v []).getD u false)) := by
  unfold hasEdge; rfl

/-- Underlying `SimpleGraph (Fin x.n)` of a `MinLinEqInstance`. -/
def MinLinEqInstance.toGraph (x : MinLinEqInstance) : SimpleGraph (Fin x.n) where
  Adj u v := x.hasEdge u.val v.val = true
  symm := ⟨fun u v h => by rw [x.hasEdge_symm]; exact h⟩
  loopless := ⟨fun u h => by simp [MinLinEqInstance.hasEdge] at h⟩

theorem MinLinEqInstance.toGraph_adj (x : MinLinEqInstance) (u v : Fin x.n) :
    x.toGraph.Adj u v ↔ x.hasEdge u.val v.val = true :=
  Iff.rfl

instance instDecidableRelMinLinEqToGraph (x : MinLinEqInstance) :
    DecidableRel x.toGraph.Adj := fun u v =>
  decidable_of_iff _ (x.toGraph_adj u v).symm

/-- Canonical decoding of `MinLinEqInstance` into `LinearEqInstance (Fin x.n) x.toGraph q`. -/
def MinLinEqInstance.toLinearEq (q : ℕ) (x : MinLinEqInstance) :
    LinearEqInstance (Fin x.n) x.toGraph q where
  c u v :=
    if u = v then 0
    else if u.val < v.val then ((x.cTable.getD u.val []).getD v.val 0 : ZMod q)
    else -((x.cTable.getD v.val []).getD u.val 0 : ZMod q)
  c_skew u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      by_cases hlt : u.val < v.val
      · have hngt : ¬ v.val < u.val := by omega
        simp [huv, hvu, hlt, hngt]
      · have hgt : v.val < u.val := by
          have : u.val ≠ v.val := fun h => huv (Fin.ext h)
          omega
        simp [huv, hvu, hlt, hgt]
  c_diag u := by simp

theorem MinLinEqInstance.toLinearEq_c (q : ℕ) (x : MinLinEqInstance) (u v : Fin x.n) :
    (x.toLinearEq q).c u v =
      if u = v then 0
      else if u.val < v.val then ((x.cTable.getD u.val []).getD v.val 0 : ZMod q)
      else -((x.cTable.getD v.val []).getD u.val 0 : ZMod q) := by
  unfold toLinearEq; rfl

/-- Decision set for general-graph `\minLinEqQ`: optimal unsatisfied count `≤ x.bound`. -/
def MinLinEq (q : ℕ) : Set MinLinEqInstance :=
  { x | (x.toLinearEq q).toUG.optVal ≤ x.bound }

theorem mem_MinLinEq_iff {q : ℕ} {x : MinLinEqInstance} :
    x ∈ MinLinEq q ↔ (x.toLinearEq q).toUG.optVal ≤ x.bound := by
  unfold MinLinEq; rfl

end GeneralMinLinEq

section ReductionDefs

/-- Number of edges of `simpleMaxCutFinGraph G` computed as a list filter length. -/
def graphEdgeCount (G : Graph) (vs : List ℕ) (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun u => (List.range n).map fun v => (u, v)).filter
    fun p => decide (p.1 < p.2) && G.adjBool (vs.getD p.1 0) (vs.getD p.2 0)).length

/-- Midpoint-gadget adjacency predicate for left endpoint `(a, w^+_{a,b})`. -/
def isMidPlusLeft (G : Graph) (vs : List ℕ) (n M u v : ℕ) : Bool :=
  (List.range n).any fun b =>
    decide (u < b) && G.adjBool (vs.getD u 0) (vs.getD b 0) &&
      (v == n + 2 * M + 2 * (u * n + b))

/-- Midpoint-gadget adjacency predicate for left endpoint `(a, w^-_{a,b})`. -/
def isMidMinusLeft (G : Graph) (vs : List ℕ) (n M u v : ℕ) : Bool :=
  (List.range n).any fun b =>
    decide (u < b) && G.adjBool (vs.getD u 0) (vs.getD b 0) &&
      (v == n + 2 * M + 2 * (u * n + b) + 1)

/-- Midpoint-gadget adjacency predicate for right endpoint `(b, w^+_{a,b})`. -/
def isMidPlusRight (G : Graph) (vs : List ℕ) (n M u v : ℕ) : Bool :=
  (List.range n).any fun a =>
    decide (a < u) && G.adjBool (vs.getD a 0) (vs.getD u 0) &&
      (v == n + 2 * M + 2 * (a * n + u))

/-- Midpoint-gadget adjacency predicate for right endpoint `(b, w^-_{a,b})`. -/
def isMidMinusRight (G : Graph) (vs : List ℕ) (n M u v : ℕ) : Bool :=
  (List.range n).any fun a =>
    decide (a < u) && G.adjBool (vs.getD a 0) (vs.getD u 0) &&
      (v == n + 2 * M + 2 * (a * n + u) + 1)

/-- Upper-triangular adjacency entry (`u < v`) for the `q ≥ 3` reduction gadget. -/
def linEq3Adj (G : Graph) (vs : List ℕ) (n M u v : ℕ) : Bool :=
  if !(decide (u < v)) then false
  else if decide (u < n) && decide (n ≤ v) && decide (v < n + 2 * M) then true
  else if decide (n ≤ u) && decide (u < n + 2 * M) &&
      decide (n ≤ v) && decide (v < n + 2 * M) then true
  else if decide (u < n) && decide (n + 2 * M ≤ v) then
    isMidPlusLeft G vs n M u v || isMidMinusLeft G vs n M u v ||
      isMidPlusRight G vs n M u v || isMidMinusRight G vs n M u v
  else false

/-- Upper-triangular constraint entry (`u < v`) for the `q ≥ 3` reduction gadget. -/
def linEq3C (G : Graph) (vs : List ℕ) (n M q u v : ℕ) : ℕ :=
  if !(decide (u < v)) then 0
  else if decide (n ≤ u) && decide (u < n + M) &&
      decide (n + M ≤ v) && decide (v < n + 2 * M) then q - 1
  else if decide (u < n) && decide (n + 2 * M ≤ v) then
    if isMidPlusRight G vs n M u v then q - 1
    else if isMidMinusRight G vs n M u v then 1
    else 0
  else 0

theorem isMidPlusLeft_iff (G : Graph) (vs : List ℕ) (n M u v : ℕ) :
    isMidPlusLeft G vs n M u v = true ↔
      ∃ b : Fin n, u < b.val ∧ G.adjBool (vs.getD u 0) (vs.getD b.val 0) = true ∧
        v = n + 2 * M + 2 * (u * n + b.val) := by
  unfold isMidPlusLeft
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨b, hb, ⟨h1, h2⟩, h3⟩ => ⟨⟨b, hb⟩, h1, h2, h3⟩,
    fun ⟨b, h1, h2, h3⟩ => ⟨b.val, b.isLt, ⟨h1, h2⟩, h3⟩⟩

theorem isMidMinusLeft_iff (G : Graph) (vs : List ℕ) (n M u v : ℕ) :
    isMidMinusLeft G vs n M u v = true ↔
      ∃ b : Fin n, u < b.val ∧ G.adjBool (vs.getD u 0) (vs.getD b.val 0) = true ∧
        v = n + 2 * M + 2 * (u * n + b.val) + 1 := by
  unfold isMidMinusLeft
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨b, hb, ⟨h1, h2⟩, h3⟩ => ⟨⟨b, hb⟩, h1, h2, h3⟩,
    fun ⟨b, h1, h2, h3⟩ => ⟨b.val, b.isLt, ⟨h1, h2⟩, h3⟩⟩

theorem isMidPlusRight_iff (G : Graph) (vs : List ℕ) (n M u v : ℕ) :
    isMidPlusRight G vs n M u v = true ↔
      ∃ a : Fin n, a.val < u ∧ G.adjBool (vs.getD a.val 0) (vs.getD u 0) = true ∧
        v = n + 2 * M + 2 * (a.val * n + u) := by
  unfold isMidPlusRight
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨a, ha, ⟨h1, h2⟩, h3⟩ => ⟨⟨a, ha⟩, h1, h2, h3⟩,
    fun ⟨a, h1, h2, h3⟩ => ⟨a.val, a.isLt, ⟨h1, h2⟩, h3⟩⟩

theorem isMidMinusRight_iff (G : Graph) (vs : List ℕ) (n M u v : ℕ) :
    isMidMinusRight G vs n M u v = true ↔
      ∃ a : Fin n, a.val < u ∧ G.adjBool (vs.getD a.val 0) (vs.getD u 0) = true ∧
        v = n + 2 * M + 2 * (a.val * n + u) + 1 := by
  unfold isMidMinusRight
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨a, ha, ⟨h1, h2⟩, h3⟩ => ⟨⟨a, ha⟩, h1, h2, h3⟩,
    fun ⟨a, h1, h2, h3⟩ => ⟨a.val, a.isLt, ⟨h1, h2⟩, h3⟩⟩

theorem linEq3Adj_eq (G : Graph) (vs : List ℕ) (n M u v : ℕ) :
    linEq3Adj G vs n M u v =
      (if !(decide (u < v)) then false
       else if decide (u < n) && decide (n ≤ v) && decide (v < n + 2 * M) then true
       else if decide (n ≤ u) && decide (u < n + 2 * M) &&
           decide (n ≤ v) && decide (v < n + 2 * M) then true
       else if decide (u < n) && decide (n + 2 * M ≤ v) then
         isMidPlusLeft G vs n M u v || isMidMinusLeft G vs n M u v ||
           isMidPlusRight G vs n M u v || isMidMinusRight G vs n M u v
       else false) := by
  unfold linEq3Adj; rfl

theorem linEq3C_eq (G : Graph) (vs : List ℕ) (n M q u v : ℕ) :
    linEq3C G vs n M q u v =
      (if !(decide (u < v)) then 0
       else if decide (n ≤ u) && decide (u < n + M) &&
           decide (n + M ≤ v) && decide (v < n + 2 * M) then q - 1
       else if decide (u < n) && decide (n + 2 * M ≤ v) then
         if isMidPlusRight G vs n M u v then q - 1
         else if isMidMinusRight G vs n M u v then 1
         else 0
       else 0) := by
  unfold linEq3C; rfl

/-- Deterministic polynomial-time reduction `SimpleMaxCut → MinLinEq q` for any `q ≥ 2`:
- `q = 2`: direct identity on `G` with all constraints `c = 1` and threshold `|E(G)| - K`;
- `q ≥ 3`: attaches two `M`-cliques `Z_0, Z_1` (`M = n^2 + 2n + 2`) forcing `V` into `{0, 1}`,
  and replaces each edge `{a, b}` (`a < b`) by two 2-edge midpoint gadgets `w^+_{a,b}, w^-_{a,b}`
  contributing `1` if `f(a) ≠ f(b)` and `2` if `f(a) = f(b)`. -/
def maxCutToMinLinEq (q : ℕ) (x : SimpleMaxCutInstance) : MinLinEqInstance :=
  let G := x.graph
  let vs := G.distinctVertices
  let n := vs.length
  let K := x.bound
  let mG := graphEdgeCount G vs n
  if K == 0 then
    ⟨1, [[false]], [[0]], 0⟩
  else if decide (n < 2) || decide (mG < K) then
    ⟨3, [[false, true, true], [true, false, true], [true, true, false]],
      [[0, 0, 1], [0, 0, 0], [0, 0, 0]], 0⟩
  else if q == 2 then
    let adj := (List.range n).map fun u =>
      (List.range n).map fun v => G.adjBool (vs.getD u 0) (vs.getD v 0)
    let cTab := (List.range n).map fun _ => (List.range n).map fun _ => 1
    ⟨n, adj, cTab, mG - K⟩
  else
    let M := n * n + 2 * n + 2
    let N := n + 2 * M + 2 * n * n
    let adj := (List.range N).map fun u =>
      (List.range N).map fun v => linEq3Adj G vs n M u v
    let cTab := (List.range N).map fun u =>
      (List.range N).map fun v => linEq3C G vs n M q u v
    ⟨N, adj, cTab, n * M + 2 * mG - K⟩

theorem maxCutToMinLinEq_eq (q : ℕ) (x : SimpleMaxCutInstance) :
    maxCutToMinLinEq q x =
      (let G := x.graph
       let vs := G.distinctVertices
       let n := vs.length
       let K := x.bound
       let mG := graphEdgeCount G vs n
       if K == 0 then
         ⟨1, [[false]], [[0]], 0⟩
       else if decide (n < 2) || decide (mG < K) then
         ⟨3, [[false, true, true], [true, false, true], [true, true, false]],
           [[0, 0, 1], [0, 0, 0], [0, 0, 0]], 0⟩
       else if q == 2 then
         let adj := (List.range n).map fun u =>
           (List.range n).map fun v => G.adjBool (vs.getD u 0) (vs.getD v 0)
         let cTab := (List.range n).map fun _ => (List.range n).map fun _ => 1
         ⟨n, adj, cTab, mG - K⟩
       else
         let M := n * n + 2 * n + 2
         let N := n + 2 * M + 2 * n * n
         let adj := (List.range N).map fun u =>
           (List.range N).map fun v => linEq3Adj G vs n M u v
         let cTab := (List.range N).map fun u =>
           (List.range N).map fun v => linEq3C G vs n M q u v
         ⟨N, adj, cTab, n * M + 2 * mG - K⟩) := by
  unfold maxCutToMinLinEq; rfl

private theorem computableInPolyTime_midPred (isMinus isRight : Bool) :
    ComputableInPolyTime
      (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
        let G := p.1.1.graph
        let vs := G.distinctVertices
        let n := vs.length
        let M := n * n + 2 * n + 2
        let u := p.1.2
        let v := p.2
        match isMinus, isRight with
        | false, false => isMidPlusLeft G vs n M u v
        | true, false => isMidMinusLeft G vs n M u v
        | false, true => isMidPlusRight G vs n M u v
        | true, true => isMidMinusRight G vs n M u v)
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) encBool := by
  let encP := encPair (encPair encSimpleMaxCut encUnary) encUnary
  let encQ := encPair encP encUnary
  have hvs0 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) := by fun_prop
  have hn0 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := (ComputableInPolyTime.length encNat).comp hvs0
  have hG0 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph)
      encSimpleMaxCut encGraph := by fun_prop
  have hxP : ComputableInPolyTime (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.1.1)
      encP encSimpleMaxCut := (fst _ _).comp' (fst _ _)
  have hnP : ComputableInPolyTime
      (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.length)
      encP encUnary := hn0.comp' hxP
  have hfstQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.1) encQ encP := fst _ _
  have hxQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.1.1.1) encQ encSimpleMaxCut :=
    hxP.comp' hfstQ
  have hGQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.1.1.1.graph) encQ encGraph :=
    hG0.comp' hxQ
  have hvsQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.1.1.1.graph.distinctVertices)
      encQ (encList encNat) := hvs0.comp' hxQ
  have hnQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.1.1.1.graph.distinctVertices.length)
      encQ encUnary := hn0.comp' hxQ
  have huQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.1.1.2) encQ encUnary :=
    ((snd _ _).comp' (fst _ _)).comp' hfstQ
  have hvQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (snd _ _).comp' hfstQ
  have htQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => q.2) encQ encUnary := snd _ _
  have hMQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
        q.1.1.1.graph.distinctVertices.length * q.1.1.1.graph.distinctVertices.length +
          2 * q.1.1.1.graph.distinctVertices.length + 2) encQ encUnary :=
    unary_add.comp' ((unary_add.comp' ((unary_mul.comp' (hnQ.prod hnQ)).prod
      (unary_mul.comp' ((const 2).prod hnQ)))).prod (const 2))
  have hbaseQ : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
        q.1.1.1.graph.distinctVertices.length +
          2 * (q.1.1.1.graph.distinctVertices.length * q.1.1.1.graph.distinctVertices.length +
            2 * q.1.1.1.graph.distinctVertices.length + 2)) encQ encUnary :=
    unary_add.comp' (hnQ.prod (unary_mul.comp' ((const 2).prod hMQ)))
  have hgetu : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
        q.1.1.1.graph.distinctVertices.getD q.1.1.2 0) encQ encNat :=
    listGetDWithInput hvsQ huQ 0
  have hgett : ComputableInPolyTime
      (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
        q.1.1.1.graph.distinctVertices.getD q.2 0) encQ encNat :=
    listGetDWithInput hvsQ htQ 0
  have hrange : ComputableInPolyTime
      (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
        List.range p.1.1.graph.distinctVertices.length) encP (encList encUnary) :=
    unary_range' hnP
  cases isMinus <;> cases isRight
  · dsimp only; unfold isMidPlusLeft; refine anyWithInput hrange ?_
    have hlt : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => decide (q.1.1.2 < q.2)) encQ encBool :=
      unary_lt.comp' (huQ.prod htQ)
    have hadj : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.adjBool (q.1.1.1.graph.distinctVertices.getD q.1.1.2 0)
            (q.1.1.1.graph.distinctVertices.getD q.2 0)) encQ encBool :=
      Graph.computableInPolyTime_adjBool_comp hGQ hgetu hgett
    have hpos : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.distinctVertices.length +
            2 * (q.1.1.1.graph.distinctVertices.length * q.1.1.1.graph.distinctVertices.length +
              2 * q.1.1.1.graph.distinctVertices.length + 2) +
            2 * (q.1.1.2 * q.1.1.1.graph.distinctVertices.length + q.2)) encQ encUnary :=
      unary_add.comp' (hbaseQ.prod (unary_mul.comp' ((const 2).prod
        (unary_add.comp' ((unary_mul.comp' (huQ.prod hnQ)).prod htQ)))))
    exact bool_and.comp' ((bool_and.comp' (hlt.prod hadj)).prod (ComputableInPolyTime.beq hvQ hpos))
  · dsimp only; unfold isMidPlusRight; refine anyWithInput hrange ?_
    have hlt : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => decide (q.2 < q.1.1.2)) encQ encBool :=
      unary_lt.comp' (htQ.prod huQ)
    have hadj : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.adjBool (q.1.1.1.graph.distinctVertices.getD q.2 0)
            (q.1.1.1.graph.distinctVertices.getD q.1.1.2 0)) encQ encBool :=
      Graph.computableInPolyTime_adjBool_comp hGQ hgett hgetu
    have hpos : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.distinctVertices.length +
            2 * (q.1.1.1.graph.distinctVertices.length * q.1.1.1.graph.distinctVertices.length +
              2 * q.1.1.1.graph.distinctVertices.length + 2) +
            2 * (q.2 * q.1.1.1.graph.distinctVertices.length + q.1.1.2)) encQ encUnary :=
      unary_add.comp' (hbaseQ.prod (unary_mul.comp' ((const 2).prod
        (unary_add.comp' ((unary_mul.comp' (htQ.prod hnQ)).prod huQ)))))
    exact bool_and.comp' ((bool_and.comp' (hlt.prod hadj)).prod (ComputableInPolyTime.beq hvQ hpos))
  · dsimp only; unfold isMidMinusLeft; refine anyWithInput hrange ?_
    have hlt : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => decide (q.1.1.2 < q.2)) encQ encBool :=
      unary_lt.comp' (huQ.prod htQ)
    have hadj : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.adjBool (q.1.1.1.graph.distinctVertices.getD q.1.1.2 0)
            (q.1.1.1.graph.distinctVertices.getD q.2 0)) encQ encBool :=
      Graph.computableInPolyTime_adjBool_comp hGQ hgetu hgett
    have hpos : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.distinctVertices.length +
            2 * (q.1.1.1.graph.distinctVertices.length * q.1.1.1.graph.distinctVertices.length +
              2 * q.1.1.1.graph.distinctVertices.length + 2) +
            2 * (q.1.1.2 * q.1.1.1.graph.distinctVertices.length + q.2) + 1) encQ encUnary :=
      unary_add.comp' ((unary_add.comp' (hbaseQ.prod (unary_mul.comp' ((const 2).prod
        (unary_add.comp' ((unary_mul.comp' (huQ.prod hnQ)).prod htQ)))))).prod (const 1))
    exact bool_and.comp' ((bool_and.comp' (hlt.prod hadj)).prod (ComputableInPolyTime.beq hvQ hpos))
  · dsimp only; unfold isMidMinusRight; refine anyWithInput hrange ?_
    have hlt : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => decide (q.2 < q.1.1.2)) encQ encBool :=
      unary_lt.comp' (htQ.prod huQ)
    have hadj : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.adjBool (q.1.1.1.graph.distinctVertices.getD q.2 0)
            (q.1.1.1.graph.distinctVertices.getD q.1.1.2 0)) encQ encBool :=
      Graph.computableInPolyTime_adjBool_comp hGQ hgett hgetu
    have hpos : ComputableInPolyTime
        (fun q : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.graph.distinctVertices.length +
            2 * (q.1.1.1.graph.distinctVertices.length * q.1.1.1.graph.distinctVertices.length +
              2 * q.1.1.1.graph.distinctVertices.length + 2) +
            2 * (q.2 * q.1.1.1.graph.distinctVertices.length + q.1.1.2) + 1) encQ encUnary :=
      unary_add.comp' ((unary_add.comp' (hbaseQ.prod (unary_mul.comp' ((const 2).prod
        (unary_add.comp' ((unary_mul.comp' (htQ.prod hnQ)).prod huQ)))))).prod (const 1))
    exact bool_and.comp' ((bool_and.comp' (hlt.prod hadj)).prod (ComputableInPolyTime.beq hvQ hpos))

/-- `maxCutToMinLinEq q` is computable in polynomial time for every fixed `q : ℕ`. -/
theorem computableInPolyTime_maxCutToMinLinEq (q : ℕ) :
    ComputableInPolyTime (maxCutToMinLinEq q) encSimpleMaxCut encMinLinEq := by
  have hvs : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) := by fun_prop
  have hnU : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := (ComputableInPolyTime.length encNat).comp hvs
  have hnB : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := unary_to_binary.comp hnU
  have hG : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph)
      encSimpleMaxCut encGraph := by fun_prop
  have hK : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
      encSimpleMaxCut encNat := by fun_prop
  have hmGU : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        graphEdgeCount x.graph x.graph.distinctVertices x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by
    unfold graphEdgeCount
    have hpairs : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          ((List.range x.graph.distinctVertices.length).flatMap fun u =>
            (List.range x.graph.distinctVertices.length).map fun v => (u, v)).filter
            fun p => decide (p.1 < p.2) &&
              x.graph.adjBool (x.graph.distinctVertices.getD p.1 0)
                (x.graph.distinctVertices.getD p.2 0))
        encSimpleMaxCut (encList (encPair encUnary encUnary)) := by
      refine filterWithInput ?_ ?_
      · refine flatMapWithInput (unary_range' hnU) ?_
        refine mapWithInput (unary_range' (hnU.comp' (fst _ _))) ?_
        exact ((snd _ _).comp' (fst _ _)).prod (snd _ _)
      · let encP := encPair encSimpleMaxCut (encPair encUnary encUnary)
        have hfst : ComputableInPolyTime (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1)
            encP encSimpleMaxCut := fst _ _
        have hu : ComputableInPolyTime (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.1)
            encP encUnary := (fst _ _).comp' (snd _ _)
        have hv : ComputableInPolyTime (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.2)
            encP encUnary := (snd _ _).comp' (snd _ _)
        have hlt : ComputableInPolyTime
            (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => decide (p.2.1 < p.2.2)) encP encBool :=
          unary_lt.comp' (hu.prod hv)
        have hadj : ComputableInPolyTime
            (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
              p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2.1 0)
                (p.1.graph.distinctVertices.getD p.2.2 0)) encP encBool :=
          Graph.computableInPolyTime_adjBool_comp (hG.comp' hfst)
            (listGetDWithInput (hvs.comp' hfst) hu 0) (listGetDWithInput (hvs.comp' hfst) hv 0)
        exact bool_and.comp' (hlt.prod hadj)
    exact (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hpairs
  have hmGB : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        graphEdgeCount x.graph x.graph.distinctVertices x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := unary_to_binary.comp hmGU
  have hMU : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          2 * x.graph.distinctVertices.length + 2) encSimpleMaxCut encUnary :=
    unary_add.comp' ((unary_add.comp' ((unary_mul.comp' (hnU.prod hnU)).prod
      (unary_mul.comp' ((const 2).prod hnU)))).prod (const 2))
  have hMB : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          2 * x.graph.distinctVertices.length + 2) encSimpleMaxCut encNat :=
    unary_to_binary.comp hMU
  have hNU : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        let M := n * n + 2 * n + 2
        n + 2 * M + 2 * n * n) encSimpleMaxCut encUnary :=
    unary_add.comp' ((unary_add.comp' (hnU.prod (unary_mul.comp' ((const 2).prod hMU)))).prod
      (unary_mul.comp' ((unary_mul.comp' ((const 2).prod hnU)).prod hnU)))
  -- Branch 3 (`q = 2`) output table computability.
  have hbr2 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let G := x.graph
        let vs := G.distinctVertices
        let n := vs.length
        let mG := graphEdgeCount G vs n
        let adj := (List.range n).map fun u =>
          (List.range n).map fun v => G.adjBool (vs.getD u 0) (vs.getD v 0)
        let cTab := (List.range n).map fun _ => (List.range n).map fun _ => 1
        ({ n := n, adjTable := adj, cTable := cTab, bound := mG - x.bound } : MinLinEqInstance))
      encSimpleMaxCut encMinLinEq := by
    have hadj2 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          (List.range x.graph.distinctVertices.length).map fun u =>
            (List.range x.graph.distinctVertices.length).map fun v =>
              x.graph.adjBool (x.graph.distinctVertices.getD u 0)
                (x.graph.distinctVertices.getD v 0))
        encSimpleMaxCut (encList (encList encBool)) := by
      refine mapWithInput (unary_range' hnU) ?_
      refine mapWithInput (unary_range' (hnU.comp' (fst _ _))) ?_
      let encP := encPair (encPair encSimpleMaxCut encUnary) encUnary
      have hx : ComputableInPolyTime (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.1.1)
          encP encSimpleMaxCut := (fst _ _).comp' (fst _ _)
      have hu : ComputableInPolyTime (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.1.2)
          encP encUnary := (snd _ _).comp' (fst _ _)
      have hv : ComputableInPolyTime (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.2)
          encP encUnary := snd _ _
      exact Graph.computableInPolyTime_adjBool_comp (hG.comp' hx)
        (listGetDWithInput (hvs.comp' hx) hu 0) (listGetDWithInput (hvs.comp' hx) hv 0)
    have hc2 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          (List.range x.graph.distinctVertices.length).map fun _ =>
            (List.range x.graph.distinctVertices.length).map fun _ => (1 : ℕ))
        encSimpleMaxCut (encList (encList encNat)) := by
      refine mapWithInput (unary_range' hnU) ?_
      refine mapWithInput (unary_range' (hnU.comp' (fst _ _))) (const 1)
    have hb2 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          graphEdgeCount x.graph x.graph.distinctVertices x.graph.distinctVertices.length - x.bound)
        encSimpleMaxCut encNat := binary_sub' hmGB hK
    exact encMinLinEq_mk_polyTime hnU hadj2 hc2 hb2
  -- Branch 4 (`q ≥ 3`) output table computability.
  have hbr3 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let G := x.graph
        let vs := G.distinctVertices
        let n := vs.length
        let mG := graphEdgeCount G vs n
        let M := n * n + 2 * n + 2
        let N := n + 2 * M + 2 * n * n
        let adj := (List.range N).map fun u =>
          (List.range N).map fun v => linEq3Adj G vs n M u v
        let cTab := (List.range N).map fun u =>
          (List.range N).map fun v => linEq3C G vs n M q u v
        ({ n := N, adjTable := adj, cTable := cTab, bound := n * M + 2 * mG - x.bound } :
          MinLinEqInstance))
      encSimpleMaxCut encMinLinEq := by
    let encP := encPair (encPair encSimpleMaxCut encUnary) encUnary
    have hxP : ComputableInPolyTime (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.1.1)
        encP encSimpleMaxCut := (fst _ _).comp' (fst _ _)
    have huP : ComputableInPolyTime (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.1.2)
        encP encUnary := (snd _ _).comp' (fst _ _)
    have hvP : ComputableInPolyTime (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.2)
        encP encUnary := snd _ _
    have hnP : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.length)
        encP encUnary := hnU.comp' hxP
    have hMP : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          n * n + 2 * n + 2) encP encUnary := hMU.comp' hxP
    have hnM : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          n + (n * n + 2 * n + 2)) encP encUnary := unary_add.comp' (hnP.prod hMP)
    have hn2M : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          n + 2 * (n * n + 2 * n + 2)) encP encUnary :=
      unary_add.comp' (hnP.prod (unary_mul.comp' ((const 2).prod hMP)))
    have hlt_uv : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ => decide (p.1.2 < p.2)) encP encBool :=
      unary_lt.comp' (huP.prod hvP)
    have hlt_un : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          decide (p.1.2 < p.1.1.graph.distinctVertices.length)) encP encBool :=
      unary_lt.comp' (huP.prod hnP)
    have hle_nu : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          decide (p.1.1.graph.distinctVertices.length ≤ p.1.2)) encP encBool :=
      unary_le.comp' (hnP.prod huP)
    have hle_nv : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          decide (p.1.1.graph.distinctVertices.length ≤ p.2)) encP encBool :=
      unary_le.comp' (hnP.prod hvP)
    have hlt_unM : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          decide (p.1.2 < n + (n * n + 2 * n + 2))) encP encBool :=
      unary_lt.comp' (huP.prod hnM)
    have hle_nMv : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          decide (n + (n * n + 2 * n + 2) ≤ p.2)) encP encBool :=
      unary_le.comp' (hnM.prod hvP)
    have hlt_un2M : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          decide (p.1.2 < n + 2 * (n * n + 2 * n + 2))) encP encBool :=
      unary_lt.comp' (huP.prod hn2M)
    have hlt_vn2M : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          decide (p.2 < n + 2 * (n * n + 2 * n + 2))) encP encBool :=
      unary_lt.comp' (hvP.prod hn2M)
    have hle_n2Mv : ComputableInPolyTime
        (fun p : (SimpleMaxCutInstance × ℕ) × ℕ =>
          let n := p.1.1.graph.distinctVertices.length
          decide (n + 2 * (n * n + 2 * n + 2) ≤ p.2)) encP encBool :=
      unary_le.comp' (hn2M.prod hvP)
    have hmpl := computableInPolyTime_midPred false false
    have hmml := computableInPolyTime_midPred true false
    have hmpr := computableInPolyTime_midPred false true
    have hmmr := computableInPolyTime_midPred true true
    have hadj3 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          let G := x.graph
          let vs := G.distinctVertices
          let n := vs.length
          let M := n * n + 2 * n + 2
          let N := n + 2 * M + 2 * n * n
          (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v)
        encSimpleMaxCut (encList (encList encBool)) := by
      refine mapWithInput (unary_range' hNU) ?_
      refine mapWithInput (unary_range' (hNU.comp' (fst _ _))) ?_
      unfold linEq3Adj
      exact (bool_not.comp' hlt_uv).ite' (const false)
        ((bool_and.comp' ((bool_and.comp' (hlt_un.prod hle_nv)).prod hlt_vn2M)).ite' (const true)
          ((bool_and.comp' ((bool_and.comp'
            ((bool_and.comp' (hle_nu.prod hlt_un2M)).prod hle_nv)).prod hlt_vn2M)).ite' (const true)
            ((bool_and.comp' (hlt_un.prod hle_n2Mv)).ite'
              (bool_or.comp' ((bool_or.comp' ((bool_or.comp' (hmpl.prod hmml)).prod hmpr)).prod
                hmmr))
              (const false))))
    have hc3 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          let G := x.graph
          let vs := G.distinctVertices
          let n := vs.length
          let M := n * n + 2 * n + 2
          let N := n + 2 * M + 2 * n * n
          (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v)
        encSimpleMaxCut (encList (encList encNat)) := by
      refine mapWithInput (unary_range' hNU) ?_
      refine mapWithInput (unary_range' (hNU.comp' (fst _ _))) ?_
      unfold linEq3C
      exact (bool_not.comp' hlt_uv).ite' (const 0)
        ((bool_and.comp' ((bool_and.comp' ((bool_and.comp' (hle_nu.prod hlt_unM)).prod
          hle_nMv)).prod hlt_vn2M)).ite' (const (q - 1))
          ((bool_and.comp' (hlt_un.prod hle_n2Mv)).ite'
            (hmpr.ite' (const (q - 1)) (hmmr.ite' (const 1) (const 0)))
            (const 0)))
    have hb3 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          let n := x.graph.distinctVertices.length
          let M := n * n + 2 * n + 2
          let mG := graphEdgeCount x.graph x.graph.distinctVertices n
          n * M + 2 * mG - x.bound) encSimpleMaxCut encNat :=
      binary_sub' (binary_add' (binary_mul' hnB hMB) (binary_mul' (const 2) hmGB)) hK
    exact encMinLinEq_mk_polyTime hNU hadj3 hc3 hb3
  unfold maxCutToMinLinEq
  have hc1 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound == 0)
      encSimpleMaxCut encBool := ComputableInPolyTime.beq hK (const 0)
  have hc2 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        decide (x.graph.distinctVertices.length < 2) ||
          decide (graphEdgeCount x.graph x.graph.distinctVertices
            x.graph.distinctVertices.length < x.bound))
      encSimpleMaxCut encBool :=
    bool_or.comp' ((binary_lt' hnB (const 2)).prod (binary_lt' hmGB hK))
  have hc3 : ComputableInPolyTime (fun _ : SimpleMaxCutInstance => q == 2)
      encSimpleMaxCut encBool := const (q == 2)
  exact hc1.ite' (const (⟨1, [[false]], [[0]], 0⟩ : MinLinEqInstance))
    (hc2.ite'
      (const (⟨3, [[false, true, true], [true, false, true], [true, true, false]],
        [[0, 0, 1], [0, 0, 0], [0, 0, 0]], 0⟩ : MinLinEqInstance))
      (hc3.ite' hbr2 hbr3))

end ReductionDefs

section SharedHelpers

theorem graphEdgeCount_eq_card_edgeFinset (G : Graph) :
    graphEdgeCount G G.distinctVertices G.distinctVertices.length =
      (simpleMaxCutFinGraph G).edgeFinset.card := by
  classical
  let vs := G.distinctVertices
  let n := vs.length
  let Gfin := simpleMaxCutFinGraph G
  have hnodup : ((List.range n).flatMap fun u => (List.range n).map fun v => (u, v)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun u _ v _ hne => by
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  unfold graphEdgeCount
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_bij
    (fun p hp =>
      have hmem : p ∈ ((List.range n).flatMap fun u => (List.range n).map fun v => (u, v)).filter
          (fun p => decide (p.1 < p.2) && G.adjBool (vs.getD p.1 0) (vs.getD p.2 0)) :=
        List.mem_toFinset.mp hp
      have hlt : p.1 < n ∧ p.2 < n := by
        simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
        obtain ⟨⟨a, ha, b, hb, hpe⟩, _⟩ := hmem
        rcases Prod.mk.inj hpe with ⟨rfl, rfl⟩
        exact ⟨ha, hb⟩
      s((⟨p.1, hlt.1⟩ : Fin n), ⟨p.2, hlt.2⟩)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    have hmem := List.mem_toFinset.mp hp
    simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
      Bool.and_eq_true, decide_eq_true_eq] at hmem
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, simpleMaxCutFinGraph_adj]
    exact hmem.2.2
  · intro ⟨u₁, v₁⟩ hp1 ⟨u₂, v₂⟩ hp2 heq
    have h1 := List.mem_toFinset.mp hp1
    have h2 := List.mem_toFinset.mp hp2
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
    · have hfa := congrArg Fin.val ha; have hfb := congrArg Fin.val hb
      dsimp only at hfa hfb; omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, simpleMaxCutFinGraph_adj] at he
      have hne : u.val ≠ v.val := fun h => by
        have : u = v := Fin.ext h
        subst this
        exact G.toSimpleGraph.loopless.irrefl _ ((Graph.adjBool_eq_true_iff ..).mp he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u.val, v.val), ?_, rfl⟩
        rw [List.mem_toFinset, List.mem_filter, List.mem_flatMap]
        refine ⟨⟨u.val, List.mem_range.mpr u.isLt,
          List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, rfl⟩⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt, he⟩
      · refine ⟨(v.val, u.val), ?_, Sym2.eq_swap⟩
        rw [List.mem_toFinset, List.mem_filter, List.mem_flatMap]
        have he' : G.adjBool (vs.getD v.val 0) (vs.getD u.val 0) = true :=
          (Graph.adjBool_eq_true_iff ..).mpr ((Graph.adjBool_eq_true_iff ..).mp he).symm
        refine ⟨⟨v.val, List.mem_range.mpr v.isLt,
          List.mem_map.mpr ⟨u.val, List.mem_range.mpr u.isLt, rfl⟩⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hgt, he'⟩

/-- Updating a single vertex's assignment in a `LinearEqInstance` changes `unsatCount` by the
difference in unsatisfied incident edges at that vertex. -/
theorem unsatCount_update_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (I : LinearEqInstance V G q) (f : V → ZMod q) (v : V) (c : ZMod q) :
    I.toUG.unsatCount (Function.update f v c) +
      ((G.neighborFinset v).filter fun w => f w ≠ f v - I.c v w).card =
    I.toUG.unsatCount f +
      ((G.neighborFinset v).filter fun w => f w ≠ c - I.c v w).card := by
  classical
  let f' := Function.update f v c
  have hsplit : ∀ g : V → ZMod q,
      I.toUG.unsatCount g =
        ((I.toUG.unsatEdges g).filter fun e => v ∉ e).card +
          ((G.neighborFinset v).filter fun w => g w ≠ g v - I.c v w).card := by
    intro g
    rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
    let eOut := (I.toUG.unsatEdges g).filter fun e => v ∉ e
    let eIn := (I.toUG.unsatEdges g).filter fun e => v ∈ e
    have hdisj : Disjoint eOut eIn := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : eOut ∪ eIn = I.toUG.unsatEdges g := by
      ext e; simp only [Finset.mem_union, eOut, eIn, Finset.mem_filter]; tauto
    have hcard_u : (I.toUG.unsatEdges g).card = eOut.card + eIn.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [hcard_u]
    congr 1
    refine (Finset.card_bij (fun (w : V) _ => s(v, w)) ?_ ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      change s(v, w) ∈ (I.toUG.unsatEdges g).filter (fun e => v ∈ e)
      rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, UniqueGamesInstance.satisfiesSym2_mk,
        LinearEqInstance.toUG_π_apply]
      exact ⟨⟨hw.1, hw.2⟩, Sym2.mem_mk_left v w⟩
    · intro w₁ _ w₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        change s(a, b) ∈ (I.toUG.unsatEdges g).filter (fun e => v ∈ e) at he
        rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, UniqueGamesInstance.satisfiesSym2_mk,
          LinearEqInstance.toUG_π_apply] at he
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr he.1.1, he.1.2⟩,
            rfl⟩
        · refine ⟨a,
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr he.1.1.symm, ?_⟩,
            Sym2.eq_swap⟩
          intro hsat; apply he.1.2
          rw [I.c_skew a v] at hsat
          have := congrArg (fun z => z - I.c a v) hsat
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this.symm
  have hout : ((I.toUG.unsatEdges f').filter fun e => v ∉ e) =
      ((I.toUG.unsatEdges f).filter fun e => v ∉ e) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_filter, Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
        UniqueGamesInstance.mem_unsatEdges, UniqueGamesInstance.satisfiesSym2_mk,
        UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply,
        LinearEqInstance.toUG_π_apply]
      refine and_congr_left fun hnv => ?_
      have hav : a ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_left a b)
      have hbv : b ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_right a b)
      simp [f', Function.update_of_ne hav, Function.update_of_ne hbv]
  have hnb : ((G.neighborFinset v).filter fun w => f' w ≠ f' v - I.c v w) =
      ((G.neighborFinset v).filter fun w => f w ≠ c - I.c v w) := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine and_congr_right fun hadj => ?_
    have hwv : w ≠ v := (G.ne_of_adj hadj).symm
    simp [f', Function.update_of_ne hwv]
  have h1 := hsplit f'
  have h2 := hsplit f
  rw [hout, hnb] at h1
  dsimp only [f'] at h1
  omega

/-- Global shift invariance of `unsatCount` for `LinearEqInstance`: shifting every vertex by a
constant `δ : ZMod q` leaves `unsatCount` unchanged. -/
theorem unsatCount_shift {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (I : LinearEqInstance V G q) (f : V → ZMod q) (δ : ZMod q) :
    I.toUG.unsatCount (fun u => f u - δ) = I.toUG.unsatCount f := by
  classical
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges,
    UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  congr 1; ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [UniqueGamesInstance.mem_unsatEdges, UniqueGamesInstance.mem_unsatEdges,
      UniqueGamesInstance.satisfiesSym2_mk, UniqueGamesInstance.satisfiesSym2_mk,
      LinearEqInstance.toUG_π_apply, LinearEqInstance.toUG_π_apply]
    refine and_congr_right fun _ => not_congr ?_
    constructor <;> intro h
    · have h1 := congrArg (· + δ) h
      rw [sub_add_cancel] at h1
      rw [h1]; ring
    · rw [h]; ring

/-- Lower bound on unsatisfied edges inside a `2M`-clique colored by `g : Fin (2 * M) → ZMod q`:
if every color class has size at most `m_max`, then at least `M * (2 * M - m_max)` pairs are
bichromatic. -/
theorem clique_bichromatic_ge {M q : ℕ} (g : Fin (2 * M) → ZMod q)
    (m_max : ℕ)
    (hmax : ∀ c : ZMod q, (Finset.univ.filter fun i : Fin (2 * M) => g i = c).card ≤ m_max) :
    M * (2 * M - m_max) ≤
      ((⊤ : SimpleGraph (Fin (2 * M))).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun a b => decide (g a ≠ g b),
          fun a b => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
  classical
  let H : SimpleGraph (Fin (2 * M)) :=
    { Adj := fun a b => g a ≠ g b
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hedge : H.edgeFinset.card =
      ((⊤ : SimpleGraph (Fin (2 * M))).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun a b => decide (g a ≠ g b),
          fun a b => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
    congr 1; ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      simp only [H, Sym2.lift_mk, decide_eq_true_eq]
      exact ⟨fun h => ⟨fun hab => h (congrArg g hab), h⟩, fun h => h.2⟩
  have hdeg : ∀ a : Fin (2 * M), 2 * M - m_max ≤ H.degree a := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : H.neighborFinset a = (Finset.univ.filter fun b : Fin (2 * M) => g b = g a)ᶜ := by
      ext b; simp [H, SimpleGraph.mem_neighborFinset, eq_comm]
    rw [hnb, Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left (hmax (g a)) (2 * M)
  have hsum : 2 * M * (2 * M - m_max) ≤ ∑ a : Fin (2 * M), H.degree a := by
    calc 2 * M * (2 * M - m_max)
        = ∑ _a : Fin (2 * M), (2 * M - m_max) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ a : Fin (2 * M), H.degree a := Finset.sum_le_sum fun a _ => hdeg a
  rw [H.sum_degrees_eq_twice_card_edges, hedge, mul_assoc] at hsum
  omega

/-- Trivial NO-instance gadget: an odd-constraint `K_3` (`c(0,1)=0, c(1,2)=0, c(0,2)=1`) has
`optVal ≥ 1` for every `q ≥ 2`. -/
theorem noGadget_not_mem_MinLinEq {q : ℕ} (hq : 2 ≤ q) :
    (⟨3, [[false, true, true], [true, false, true], [true, true, false]],
      [[0, 0, 1], [0, 0, 0], [0, 0, 0]], 0⟩ : MinLinEqInstance) ∉ MinLinEq q := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [mem_MinLinEq_iff]
  let y : MinLinEqInstance :=
    ⟨3, [[false, true, true], [true, false, true], [true, true, false]],
      [[0, 0, 1], [0, 0, 0], [0, 0, 0]], 0⟩
  change ¬ (y.toLinearEq q).toUG.optVal ≤ 0
  intro hopt
  obtain ⟨f, hf⟩ := (y.toLinearEq q).toUG.exists_optimal
  have h0 : (y.toLinearEq q).toUG.unsatCount f = 0 := Nat.eq_zero_of_le_zero (hf.le.trans hopt)
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem] at h0
  have hsat : ∀ u v : Fin 3, u.val < v.val →
      f (⟨v.val, v.isLt⟩ : Fin y.n) =
        f (⟨u.val, u.isLt⟩ : Fin y.n) - (y.toLinearEq q).c ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩ := by
    intro u v hlt
    let u' : Fin y.n := ⟨u.val, u.isLt⟩
    let v' : Fin y.n := ⟨v.val, v.isLt⟩
    have hnot := h0 s(u', v')
    rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      y.toGraph_adj, UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply] at hnot
    have hedge : y.hasEdge u'.val v'.val = true := by
      rw [MinLinEqInstance.hasEdge_eq]
      dsimp only [u', v']
      fin_cases u <;> fin_cases v <;> simp_all [y]
    push Not at hnot
    exact hnot hedge
  let v0 : Fin y.n := ⟨0, by dsimp only [y]; omega⟩
  let v1 : Fin y.n := ⟨1, by dsimp only [y]; omega⟩
  let v2 : Fin y.n := ⟨2, by dsimp only [y]; omega⟩
  have h01 : f v1 = f v0 - (y.toLinearEq q).c v0 v1 :=
    hsat ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
  have h12 : f v2 = f v1 - (y.toLinearEq q).c v1 v2 :=
    hsat ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
  have h02 : f v2 = f v0 - (y.toLinearEq q).c v0 v2 :=
    hsat ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
  have hc01 : f v1 = f v0 := by rw [h01, MinLinEqInstance.toLinearEq_c]; simp [y, v0, v1]
  have hc12 : f v2 = f v1 := by rw [h12, MinLinEqInstance.toLinearEq_c]; simp [y, v1, v2]
  have hc02 : f v2 = f v0 - 1 := by rw [h02, MinLinEqInstance.toLinearEq_c]; simp [y, v0, v2]
  have h10 : (1 : ZMod q) = 0 := by
    have htmp : f v0 = f v0 - 1 := by
      calc f v0 = f v1 := hc01.symm
        _ = f v2 := hc12.symm
        _ = f v0 - 1 := hc02
    have := congrArg (fun z => f v0 - z) htmp
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this.symm
  have hv := congrArg ZMod.val h10
  have : Fact (1 < q) := ⟨by omega⟩
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

/-- Counting identity relating ordered edge pairs `(a, b)` (`a < b`) of `Gfin` to `cut(T)`. -/
theorem edgePairs_cut_sum {n : ℕ} (Gfin : SimpleGraph (Fin n)) [DecidableRel Gfin.Adj]
    (T : Finset (Fin n)) :
    let edgePairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p => p.1.val < p.2.val ∧ Gfin.Adj p.1 p.2
    let cutT : ℕ := (Gfin.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
        fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
    edgePairs.card = Gfin.edgeFinset.card ∧
      ∑ p ∈ edgePairs, (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2) =
        2 * Gfin.edgeFinset.card - cutT := by
  classical
  intro edgePairs cutT
  have hedgePairs_card : edgePairs.card = Gfin.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact SimpleGraph.mem_edgeFinset.mpr hp.2
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · have := h1.1; have := h2.1; dsimp only at *; omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : Gfin.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have hne : a ≠ b := Gfin.ne_of_adj hadj
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩
  refine ⟨hedgePairs_card, ?_⟩
  have hcut_eq : (edgePairs.filter fun p => (p.1 ∈ T) ≠ (p.2 ∈ T)).card = cutT := by
    dsimp only [cutT]
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hp.1.2, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact hp.2⟩
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · have := h1.1.1; have := h2.1.1; dsimp only at *; omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he
        have hne : a ≠ b := Gfin.ne_of_adj he.1
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt, he.1⟩, he.2⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hgt, he.1.symm⟩, he.2.symm⟩, Sym2.eq_swap⟩
  have hcut_le : cutT ≤ edgePairs.card := by
    rw [← hcut_eq]; exact Finset.card_filter_le _ _
  have hadd : (∑ p ∈ edgePairs, (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2)) + cutT =
      2 * edgePairs.card := by
    rw [← hcut_eq, Finset.card_filter, ← Finset.sum_add_distrib]
    have h2 : ∀ p ∈ edgePairs,
        (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2) +
          (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 0) = 2 := fun p _ => by split_ifs <;> rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hedgePairs_card] at hadd hcut_le
  omega

end SharedHelpers

end Papers.arxiv_2110_11851
