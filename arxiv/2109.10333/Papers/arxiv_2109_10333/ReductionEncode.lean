module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.ReductionFormulas
public import Papers.arxiv_2109_10333.Algorithms
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Concrete Graph Encoding of `H(G)` and Isomorphism Bridge

This module bridges the abstract Section 4 graph construction `redGraph` (`ReductionGraph.lean`)
to concrete `Cslib.Complexity.Graph` objects used in the fine-grained lower bounds
(`LowerBounds.lean`) of Lampis and Mitsou (`arXiv:2109.10333`, LMCS 2024). The polynomial-time
certificate `computableInPolyTime_redGraphOfGraph` lives in `ReductionEncodeTime.lean`.

## Main definitions

* `padPowTwo`: next power of `2` at least `max 4 n`, ensuring `NoSepDegOne` unconditionally while
  increasing `n` by less than a factor of `2` (and preserving `q`-Clique for `q ≥ 2` and
  3-Coloring for all graphs).
* `graphEdgePairs`, `redVertToNat`, `redNatAdjDir`, `redGraphOfGraph`: concrete
  `Cslib.Complexity.Graph` encoding of `H(G)` (padded to `padPowTwo`) together with its separator
  `S_H = List.range (2 * k)`.
* `paddedEdgesOfGraph`: extraction of the `Fin m → Fin n × Fin n` edge function of `G`.

## Main results

* `redGraphOfGraphIso`, `redGraphOfGraph_iso`:
  `(redGraphOfGraph G).1.induced ≃g redGraph (paddedEdgesOfGraph G)`.
* `redGraphOfGraph_sepBudget_le`:
  `sepBudget (redGraphOfGraph G).1 (redGraphOfGraph G).2 ≤ 9 * k + 5`.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity
open PaperLib.SimpleGraph Triplet MSOFormula PrenexMSO

/-! ### Power-of-Two Padding and Concrete `Cslib.Complexity.Graph` Encoding of `H(G)` -/

/-- Smallest exponent `r ≥ 2` with `n ≤ 2 ^ r`. -/
@[expose] def padPowTwoExp (n : ℕ) : ℕ :=
  max 2 (Nat.clog 2 (max 4 n))

/-- Power-of-two padded vertex count `2 ^ padPowTwoExp n ≥ max 4 n`. -/
@[expose] def padPowTwo (n : ℕ) : ℕ :=
  2 ^ padPowTwoExp n

theorem padPowTwoExp_ge_two (n : ℕ) : 2 ≤ padPowTwoExp n := le_max_left _ _

theorem le_padPowTwo (n : ℕ) : n ≤ padPowTwo n := by
  unfold padPowTwo padPowTwoExp
  calc n ≤ max 4 n := le_max_right _ _
    _ ≤ 2 ^ Nat.clog 2 (max 4 n) := Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ max 2 (Nat.clog 2 (max 4 n)) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

theorem four_le_padPowTwo (n : ℕ) : 4 ≤ padPowTwo n := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ padPowTwoExp n := Nat.pow_le_pow_right (by norm_num) (padPowTwoExp_ge_two n)

theorem padPowTwo_lt (n : ℕ) : padPowTwo n < 2 * max 4 n := by
  unfold padPowTwo padPowTwoExp
  by_cases h : Nat.clog 2 (max 4 n) ≤ 2
  · rw [max_eq_left h]
    have : 4 ≤ max 4 n := le_max_left _ _
    omega
  · rw [max_eq_right (by omega)]
    have hpos : 0 < Nat.clog 2 (max 4 n) := by omega
    have hlt' : 2 ^ (Nat.clog 2 (max 4 n) - 1) < max 4 n := by
      by_contra hge
      have h1 : Nat.clog 2 (max 4 n) ≤ Nat.clog 2 (max 4 n) - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hge)
      omega
    have hpow : 2 ^ Nat.clog 2 (max 4 n) = 2 * 2 ^ (Nat.clog 2 (max 4 n) - 1) := by
      have : Nat.clog 2 (max 4 n) = (Nat.clog 2 (max 4 n) - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    omega

/-- Direct executable edge list of a `Cslib.Complexity.Graph` on its distinct vertices `V`:
pairs `(i, j)` with `i < j < V.length` and `G.adjBool V[i] V[j]`. -/
@[expose] def graphEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  (List.range V.length).flatMap fun i =>
    ((List.range V.length).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

/-- Concrete `RedVert n m k → ℕ` bijection into `0 .. |RedVert n m k| - 1`. -/
@[expose] def redVertToNat (n m k : ℕ) : RedVert n m k → ℕ
  | .sep idx => idx.1
  | .wVert i β => 2 * k + i.1 * k + β.1
  | .wLeaf i β => 2 * k + n * k + i.1 * k + β.1
  | .y1Vert j β => 2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1
  | .y1Leaf j β t => 2 * k + 2 * n * k + j.1 * (7 * k + 5) + k + β.1 * 2 + t.1
  | .y2Vert j β => 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 3 * k + β.1
  | .y2Leaf j β t => 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 4 * k + β.1 * 3 + t.1
  | .yApex j => 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k
  | .yApexLeaf j t => 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k + 1 + t.1

theorem redVertToNat_lt (n m k : ℕ) (v : RedVert n m k) :
    redVertToNat n m k v < 2 * k + 2 * k * n + (7 * k + 5) * m := by
  cases v with
  | sep idx =>
    simp only [redVertToNat]; omega
  | wVert i β =>
    simp only [redVertToNat]
    have h1 : i.1 * k + β.1 < n * k := by
      have : i.1 + 1 ≤ n := i.2
      nlinarith [β.2]
    nlinarith
  | wLeaf i β =>
    simp only [redVertToNat]
    have h1 : i.1 * k + β.1 < n * k := by
      have : i.1 + 1 ≤ n := i.2
      nlinarith [β.2]
    nlinarith
  | y1Vert j β =>
    simp only [redVertToNat]
    have h1 : j.1 * (7 * k + 5) + β.1 < (7 * k + 5) * m := by
      have : j.1 + 1 ≤ m := j.2
      nlinarith [β.2]
    nlinarith
  | y1Leaf j β t =>
    simp only [redVertToNat]
    have h1 : β.1 * 2 + t.1 < 2 * k := by
      have : β.1 + 1 ≤ k := β.2
      nlinarith [t.2]
    have h2 : j.1 * (7 * k + 5) + (k + (β.1 * 2 + t.1)) < (7 * k + 5) * m := by
      have : j.1 + 1 ≤ m := j.2
      nlinarith
    nlinarith
  | y2Vert j β =>
    simp only [redVertToNat]
    have h1 : j.1 * (7 * k + 5) + (3 * k + β.1) < (7 * k + 5) * m := by
      have : j.1 + 1 ≤ m := j.2
      nlinarith [β.2]
    nlinarith
  | y2Leaf j β t =>
    simp only [redVertToNat]
    have h1 : β.1 * 3 + t.1 < 3 * k := by
      have : β.1 + 1 ≤ k := β.2
      nlinarith [t.2]
    have h2 : j.1 * (7 * k + 5) + (4 * k + (β.1 * 3 + t.1)) < (7 * k + 5) * m := by
      have : j.1 + 1 ≤ m := j.2
      nlinarith
    nlinarith
  | yApex j =>
    simp only [redVertToNat]
    have h1 : j.1 * (7 * k + 5) + 7 * k < (7 * k + 5) * m := by
      have : j.1 + 1 ≤ m := j.2
      nlinarith
    nlinarith
  | yApexLeaf j t =>
    simp only [redVertToNat]
    have h1 : j.1 * (7 * k + 5) + (7 * k + 1 + t.1) < (7 * k + 5) * m := by
      have : j.1 + 1 ≤ m := j.2
      nlinarith [t.2]
    nlinarith

/-- Executable adjacency predicate on `0 .. |RedVert n m k| - 1` corresponding to `redAdjDir`
on `RedVert n m k`. -/
@[expose] def redNatAdjDir (n k : ℕ) (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  let sepEnd := 2 * k
  let wEnd := sepEnd + n * k
  let wlEnd := wEnd + n * k
  let stride := 7 * k + 5
  let sepW (s i β : ℕ) : Bool :=
    if s < k then decide (s = β)
    else Nat.testBit i (β * k + (s - k))
  -- Case 1: `u` is a separator vertex, `v` is `wVert`, `y1Vert`, or `y2Vert`
  if u < sepEnd then
    if wEnd ≤ v ∧ v < wlEnd then
      false
    else if sepEnd ≤ v ∧ v < wEnd then
      let off := v - sepEnd
      sepW u (off / k) (off % k)
    else if wlEnd ≤ v then
      let jOff := (v - wlEnd) / stride
      let loc := (v - wlEnd) % stride
      let e := edges.getD jOff (0, 0)
      if loc < k then sepW u e.1 loc
      else if 3 * k ≤ loc ∧ loc < 4 * k then sepW u e.2 (loc - 3 * k)
      else false
    else false
  -- Case 2: `u` is `wVert i β`
  else if u < wEnd then
    let off := u - sepEnd
    let i := off / k
    let β := off % k
    if sepEnd ≤ v ∧ v < wEnd then
      let off2 := v - sepEnd
      decide (off2 / k = i ∧ off2 % k ≠ β)
    else if wEnd ≤ v ∧ v < wlEnd then
      decide (v - wEnd = off)
    else false
  -- Case 3: `u` is `wLeaf`
  else if u < wlEnd then false
  -- Case 4: `u` is inside edge gadget `j`
  else
    let jOff := (u - wlEnd) / stride
    let loc := (u - wlEnd) % stride
    if wlEnd ≤ v ∧ (v - wlEnd) / stride = jOff then
      let loc2 := (v - wlEnd) % stride
      if loc < k then
        -- `y1Vert j β`
        (decide (loc2 < k ∧ loc2 ≠ loc)) ||
        (decide (k ≤ loc2 ∧ loc2 < 3 * k ∧ (loc2 - k) / 2 = loc)) ||
        decide (loc2 = 7 * k)
      else if 3 * k ≤ loc ∧ loc < 4 * k then
        -- `y2Vert j β`
        let β := loc - 3 * k
        (decide (3 * k ≤ loc2 ∧ loc2 < 4 * k ∧ loc2 ≠ loc)) ||
        (decide (4 * k ≤ loc2 ∧ loc2 < 7 * k ∧ (loc2 - 4 * k) / 3 = β)) ||
        decide (loc2 = 7 * k)
      else if loc = 7 * k then
        -- `yApex j`
        decide (7 * k + 1 ≤ loc2 ∧ loc2 < 7 * k + 5)
      else false
    else false

/-- Concrete `Cslib.Complexity.Graph` encoding of `H(G)` (for padded `n = padPowTwo |V|`)
together with its separator `List.range (2 * k)`. -/
@[expose] def redGraphOfGraph (G : Graph) : Graph × List ℕ :=
  let n := padPowTwo G.distinctVertices.length
  let edges := graphEdgePairs G
  let m := edges.length
  let k := redParam n
  let N := 2 * k + 2 * k * n + (7 * k + 5) * m
  let adj (u v : ℕ) : Bool := redNatAdjDir n k edges u v || redNatAdjDir n k edges v u
  let verts := List.range N
  let Hedges := verts.flatMap fun u =>
    (verts.filter fun v => decide (u < v) && adj u v).map fun v => (u, v)
  (⟨verts, Hedges⟩, List.range (2 * k))

/-- Extract the `Fin m → Fin n × Fin n` edge function of `G` (padded to `n = padPowTwo |V|`). -/
@[expose] def paddedEdgesOfGraph (G : Graph) :
    Fin (graphEdgePairs G).length →
      Fin (padPowTwo G.distinctVertices.length) × Fin (padPowTwo G.distinctVertices.length) :=
  fun j =>
    let e := (graphEdgePairs G)[j.1]'j.2
    have hmem : e ∈ graphEdgePairs G := List.getElem_mem j.2
    have hbounds : e.1 < G.distinctVertices.length ∧ e.2 < G.distinctVertices.length := by
      simp only [graphEdgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq] at hmem
      obtain ⟨i, hi, j', ⟨hj', _, _⟩, heq⟩ := hmem
      have h1 : e.1 = i := congrArg Prod.fst heq.symm
      have h2 : e.2 = j' := congrArg Prod.snd heq.symm
      omega
    have hle := le_padPowTwo G.distinctVertices.length
    (⟨e.1, by omega⟩, ⟨e.2, by omega⟩)

theorem padPowTwo_eq (n : ℕ) : padPowTwo n = 2 ^ padPowTwoExp n := rfl
theorem graphEdgePairs_eq (G : Graph) :
    graphEdgePairs G =
      let V := G.distinctVertices
      (List.range V.length).flatMap fun i =>
        ((List.range V.length).filter fun j =>
          decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j) := rfl
theorem redNatAdjDir_eq (n k : ℕ) (edges : List (ℕ × ℕ)) (u v : ℕ) :
    redNatAdjDir n k edges u v =
      let sepEnd := 2 * k; let wEnd := sepEnd + n * k; let wlEnd := wEnd + n * k
      let stride := 7 * k + 5
      let sepW (s i β : ℕ) : Bool :=
        if s < k then decide (s = β) else Nat.testBit i (β * k + (s - k))
      if u < sepEnd then
        if wEnd ≤ v ∧ v < wlEnd then false
        else if sepEnd ≤ v ∧ v < wEnd then
          let off := v - sepEnd; sepW u (off / k) (off % k)
        else if wlEnd ≤ v then
          let jOff := (v - wlEnd) / stride; let loc := (v - wlEnd) % stride
          let e := edges.getD jOff (0, 0)
          if loc < k then sepW u e.1 loc
          else if 3 * k ≤ loc ∧ loc < 4 * k then sepW u e.2 (loc - 3 * k)
          else false
        else false
      else if u < wEnd then
        let off := u - sepEnd; let i := off / k; let β := off % k
        if sepEnd ≤ v ∧ v < wEnd then
          let off2 := v - sepEnd; decide (off2 / k = i ∧ off2 % k ≠ β)
        else if wEnd ≤ v ∧ v < wlEnd then decide (v - wEnd = off)
        else false
      else if u < wlEnd then false
      else
        let jOff := (u - wlEnd) / stride; let loc := (u - wlEnd) % stride
        if wlEnd ≤ v ∧ (v - wlEnd) / stride = jOff then
          let loc2 := (v - wlEnd) % stride
          if loc < k then
            (decide (loc2 < k ∧ loc2 ≠ loc)) ||
            (decide (k ≤ loc2 ∧ loc2 < 3 * k ∧ (loc2 - k) / 2 = loc)) ||
            decide (loc2 = 7 * k)
          else if 3 * k ≤ loc ∧ loc < 4 * k then
            let β := loc - 3 * k
            (decide (3 * k ≤ loc2 ∧ loc2 < 4 * k ∧ loc2 ≠ loc)) ||
            (decide (4 * k ≤ loc2 ∧ loc2 < 7 * k ∧ (loc2 - 4 * k) / 3 = β)) ||
            decide (loc2 = 7 * k)
          else if loc = 7 * k then decide (7 * k + 1 ≤ loc2 ∧ loc2 < 7 * k + 5)
          else false
        else false := rfl
theorem redGraphOfGraph_eq (G : Graph) :
    redGraphOfGraph G =
      let n := padPowTwo G.distinctVertices.length; let edges := graphEdgePairs G
      let m := edges.length; let k := redParam n
      let N := 2 * k + 2 * k * n + (7 * k + 5) * m
      let adj (u v : ℕ) : Bool := redNatAdjDir n k edges u v || redNatAdjDir n k edges v u
      let verts := List.range N
      (⟨verts, verts.flatMap fun u =>
        (verts.filter fun v => decide (u < v) && adj u v).map fun v => (u, v)⟩,
        List.range (2 * k)) := rfl
theorem paddedEdgesOfGraph_lt (G : Graph) (j : Fin (graphEdgePairs G).length) :
    (paddedEdgesOfGraph G j).1.1 < G.distinctVertices.length ∧
    (paddedEdgesOfGraph G j).2.1 < G.distinctVertices.length ∧
    (paddedEdgesOfGraph G j).1.1 < (paddedEdgesOfGraph G j).2.1 := by
  let e := (graphEdgePairs G)[j.1]'j.2
  have hm : e ∈ graphEdgePairs G := List.getElem_mem j.2
  simp only [graphEdgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨u, _, v, ⟨hv, huv, _⟩, heq⟩ := hm
  dsimp [paddedEdgesOfGraph]
  change e.1 < _ ∧ e.2 < _ ∧ e.1 < e.2
  rw [← heq]; exact ⟨by omega, hv, huv⟩

/-- Every edge of `paddedEdgesOfGraph G` corresponds to an edge of `G.induced` (and conversely). -/
theorem paddedEdgesOfGraph_iff (G : Graph) (a b : Fin G.distinctVertices.length) :
    (G.toSimpleGraph.Adj (G.distinctVertices[a.1]'a.2) (G.distinctVertices[b.1]'b.2)) ↔
      ∃ j : Fin (graphEdgePairs G).length,
        ((paddedEdgesOfGraph G j).1.1 = a.1 ∧ (paddedEdgesOfGraph G j).2.1 = b.1) ∨
        ((paddedEdgesOfGraph G j).1.1 = b.1 ∧ (paddedEdgesOfGraph G j).2.1 = a.1) := by
  have hmem : ∀ i j, (i, j) ∈ graphEdgePairs G ↔
      ∃ (hi : i < G.distinctVertices.length) (hj : j < G.distinctVertices.length),
        i < j ∧ G.toSimpleGraph.Adj (G.distinctVertices[i]'hi) (G.distinctVertices[j]'hj) := by
    intro i j
    simp only [graphEdgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨i', hi', j', ⟨hj', hij, hadj⟩, rfl, rfl⟩
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hadj
      exact ⟨hi', hj', hij, hadj⟩
    · rintro ⟨hi, hj, hij, hadj⟩
      refine ⟨i, hi, j, ⟨hj, hij, ?_⟩, rfl, rfl⟩
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact hadj
  constructor
  · intro hadj
    have hne : a.1 ≠ b.1 := by
      intro h
      exact G.toSimpleGraph.loopless.irrefl _ (by rwa [show a = b from Fin.ext h] at hadj)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (a.1, b.1) ∈ graphEdgePairs G := (hmem a.1 b.1).mpr ⟨a.2, b.2, hlt, hadj⟩
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hm
      exact ⟨⟨j, hj⟩, Or.inl ⟨by simp [paddedEdgesOfGraph, heq], by simp [paddedEdgesOfGraph, heq]⟩⟩
    · have hm : (b.1, a.1) ∈ graphEdgePairs G := (hmem b.1 a.1).mpr ⟨b.2, a.2, hgt, hadj.symm⟩
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hm
      exact ⟨⟨j, hj⟩, Or.inr ⟨by simp [paddedEdgesOfGraph, heq], by simp [paddedEdgesOfGraph, heq]⟩⟩
  · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hm : ((graphEdgePairs G)[j.1]'j.2) ∈ graphEdgePairs G := List.getElem_mem j.2
      have hpair : (a.1, b.1) ∈ graphEdgePairs G := by
        have : (graphEdgePairs G)[j.1]'j.2 = (a.1, b.1) := Prod.ext h1 h2
        rwa [← this]
      exact ((hmem a.1 b.1).mp hpair).2.2.2
    · have hm : ((graphEdgePairs G)[j.1]'j.2) ∈ graphEdgePairs G := List.getElem_mem j.2
      have hpair : (b.1, a.1) ∈ graphEdgePairs G := by
        have : (graphEdgePairs G)[j.1]'j.2 = (b.1, a.1) := Prod.ext h1 h2
        rwa [← this]
      exact ((hmem b.1 a.1).mp hpair).2.2.2.symm

/-- Concrete inverse of `redVertToNat n m k` on `0 .. 2*k + 2*k*n + (7*k+5)*m - 1`. -/
private def redVertInv (n m k : ℕ) (hk : 1 ≤ k) (v : ℕ)
    (hv : v < 2 * k + 2 * k * n + (7 * k + 5) * m) : RedVert n m k :=
  let sepEnd := 2 * k
  let wEnd := sepEnd + n * k
  let wlEnd := wEnd + n * k
  let stride := 7 * k + 5
  if h1 : v < sepEnd then .sep ⟨v, h1⟩
  else if h2 : v < wEnd then
    let off := v - sepEnd
    .wVert ⟨off / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ⟨off % k, Nat.mod_lt _ (by omega)⟩
  else if h3 : v < wlEnd then
    let off := v - wEnd
    .wLeaf ⟨off / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ⟨off % k, Nat.mod_lt _ (by omega)⟩
  else
    let j := (v - wlEnd) / stride
    let loc := (v - wlEnd) % stride
    have hj : j < m := by
      have hN : 2 * k + 2 * k * n + (7 * k + 5) * m =
          2 * k + n * k + n * k + (7 * k + 5) * m := by ring
      have hsub : v - wlEnd < stride * m := by
        change v - (2 * k + n * k + n * k) < (7 * k + 5) * m; omega
      exact Nat.div_lt_of_lt_mul hsub
    if h4 : loc < k then .y1Vert ⟨j, hj⟩ ⟨loc, h4⟩
    else if h5 : loc < 3 * k then
      let o := loc - k
      .y1Leaf ⟨j, hj⟩ ⟨o / 2, by omega⟩ ⟨o % 2, by omega⟩
    else if h6 : loc < 4 * k then .y2Vert ⟨j, hj⟩ ⟨loc - 3 * k, by omega⟩
    else if h7 : loc < 7 * k then
      let o := loc - 4 * k
      .y2Leaf ⟨j, hj⟩ ⟨o / 3, by omega⟩ ⟨o % 3, by omega⟩
    else if h8 : loc = 7 * k then .yApex ⟨j, hj⟩
    else .yApexLeaf ⟨j, hj⟩
      ⟨loc - (7 * k + 1), by have : loc < stride := Nat.mod_lt _ (by omega); omega⟩

private theorem redVertInv_toNat (n m k : ℕ) (hk : 1 ≤ k) (v : RedVert n m k) :
    redVertInv n m k hk (redVertToNat n m k v) (redVertToNat_lt n m k v) = v := by
  have h2nk : 2 * n * k = n * k + n * k := by ring
  have hdivmod_y : ∀ (j : Fin m) (loc : ℕ), loc < 7 * k + 5 →
      (2 * k + 2 * n * k + j.1 * (7 * k + 5) + loc - (2 * k + n * k + n * k)) / (7 * k + 5) = j.1 ∧
      (2 * k + 2 * n * k + j.1 * (7 * k + 5) + loc - (2 * k + n * k + n * k)) % (7 * k + 5) =
        loc := by
    intro j loc hloc
    have hsub : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + loc - (2 * k + n * k + n * k) =
        loc + (7 * k + 5) * j.1 := by rw [Nat.mul_comm j.1 (7 * k + 5), h2nk]; omega
    rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hloc, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloc]
    exact ⟨rfl, rfl⟩
  cases v with
  | sep idx => simp [redVertInv, redVertToNat, idx.2]
  | wVert i β =>
    have h1 : ¬ (2 * k + i.1 * k + β.1 < 2 * k) := by omega
    have h2 : 2 * k + i.1 * k + β.1 < 2 * k + n * k := by
      have : i.1 + 1 ≤ n := i.2; nlinarith [β.2]
    have hsub : 2 * k + i.1 * k + β.1 - 2 * k = β.1 + k * i.1 := by
      rw [Nat.mul_comm i.1 k]; omega
    have hdiv : (2 * k + i.1 * k + β.1 - 2 * k) / k = i.1 := by
      rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt β.2, zero_add]
    have hmod : (2 * k + i.1 * k + β.1 - 2 * k) % k = β.1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt β.2]
    simp [redVertInv, redVertToNat, h1, h2, hdiv, hmod]
  | wLeaf i β =>
    have h1 : ¬ (2 * k + n * k + i.1 * k + β.1 < 2 * k) := by omega
    have h2 : ¬ (2 * k + n * k + i.1 * k + β.1 < 2 * k + n * k) := by omega
    have h3 : 2 * k + n * k + i.1 * k + β.1 < 2 * k + n * k + n * k := by
      have : i.1 + 1 ≤ n := i.2; nlinarith [β.2]
    have hsub : 2 * k + n * k + i.1 * k + β.1 - (2 * k + n * k) = β.1 + k * i.1 := by
      rw [Nat.mul_comm i.1 k]; omega
    have hdiv : (2 * k + n * k + i.1 * k + β.1 - (2 * k + n * k)) / k = i.1 := by
      rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt β.2, zero_add]
    have hmod : (2 * k + n * k + i.1 * k + β.1 - (2 * k + n * k)) % k = β.1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt β.2]
    simp [redVertInv, redVertToNat, h1, h2, h3, hdiv, hmod]
  | y1Vert j β =>
    have ⟨hd, hm⟩ := hdivmod_y j β.1 (by have := β.2; omega)
    have h1 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) := by omega
    have h2 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) := by omega
    have h3 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) := by omega
    simp only [redVertInv, redVertToNat, h1, h2, h3, dite_false, hd, hm, β.2, dite_true]
  | y1Leaf j β t =>
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + k + β.1 * 2 + t.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) := by ring
    have ⟨hd, hm⟩ := hdivmod_y j (k + β.1 * 2 + t.1) (by have := β.2; have := t.2; omega)
    have h1 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) < 2 * k) := by omega
    have h2 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) <
        2 * k + n * k) := by omega
    have h3 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) <
        2 * k + n * k + n * k) := by omega
    have h4 : ¬ (k + β.1 * 2 + t.1 < k) := by omega
    have h5 : k + β.1 * 2 + t.1 < 3 * k := by have := β.2; have := t.2; omega
    have ho : k + β.1 * 2 + t.1 - k = t.1 + 2 * β.1 := by omega
    simp only [redVertInv, redVertToNat, hloc, h1, h2, h3, dite_false, hd, hm, h4, h5, dite_true,
      ho, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.div_eq_of_lt t.2, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
  | y2Vert j β =>
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 3 * k + β.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) := by ring
    have ⟨hd, hm⟩ := hdivmod_y j (3 * k + β.1) (by have := β.2; omega)
    have h1 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) := by omega
    have h2 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k) := by omega
    have h3 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) := by omega
    have h4 : ¬ (3 * k + β.1 < k) := by omega
    have h5 : ¬ (3 * k + β.1 < 3 * k) := by omega
    have h6 : 3 * k + β.1 < 4 * k := by have := β.2; omega
    simp only [redVertInv, redVertToNat, hloc, h1, h2, h3, dite_false, hd, hm, h4, h5, h6,
      dite_true, Nat.add_sub_cancel_left]
  | y2Leaf j β t =>
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 4 * k + β.1 * 3 + t.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) := by ring
    have ⟨hd, hm⟩ := hdivmod_y j (4 * k + β.1 * 3 + t.1) (by have := β.2; have := t.2; omega)
    have h1 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) < 2 * k) := by
      omega
    have h2 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) <
        2 * k + n * k) := by omega
    have h3 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) <
        2 * k + n * k + n * k) := by omega
    have h4 : ¬ (4 * k + β.1 * 3 + t.1 < k) := by omega
    have h5 : ¬ (4 * k + β.1 * 3 + t.1 < 3 * k) := by omega
    have h6 : ¬ (4 * k + β.1 * 3 + t.1 < 4 * k) := by omega
    have h7 : 4 * k + β.1 * 3 + t.1 < 7 * k := by have := β.2; have := t.2; omega
    have ho : 4 * k + β.1 * 3 + t.1 - 4 * k = t.1 + 3 * β.1 := by omega
    simp only [redVertInv, redVertToNat, hloc, h1, h2, h3, dite_false, hd, hm, h4, h5, h6, h7,
      dite_true, ho, Nat.add_mul_div_left _ _ (by norm_num : 0 < 3), Nat.div_eq_of_lt t.2, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
  | yApex j =>
    have ⟨hd, hm⟩ := hdivmod_y j (7 * k) (by omega)
    have h1 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) := by omega
    have h2 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) := by omega
    have h3 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) := by omega
    have h4 : ¬ (7 * k < k) := by omega
    have h5 : ¬ (7 * k < 3 * k) := by omega
    have h6 : ¬ (7 * k < 4 * k) := by omega
    have h7 : ¬ (7 * k < 7 * k) := by omega
    simp only [redVertInv, redVertToNat, h1, h2, h3, dite_false, hd, hm, h4, h5, h6, h7, dite_true]
  | yApexLeaf j t =>
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k + 1 + t.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) := by ring
    have ⟨hd, hm⟩ := hdivmod_y j (7 * k + 1 + t.1) (by have := t.2; omega)
    have h1 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) < 2 * k) := by omega
    have h2 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) <
        2 * k + n * k) := by omega
    have h3 : ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) <
        2 * k + n * k + n * k) := by omega
    have h4 : ¬ (7 * k + 1 + t.1 < k) := by omega
    have h5 : ¬ (7 * k + 1 + t.1 < 3 * k) := by omega
    have h6 : ¬ (7 * k + 1 + t.1 < 4 * k) := by omega
    have h7 : ¬ (7 * k + 1 + t.1 < 7 * k) := by omega
    have h8 : ¬ (7 * k + 1 + t.1 = 7 * k) := by omega
    have hsub : 7 * k + 1 + t.1 - (7 * k + 1) = t.1 := by omega
    simp only [redVertInv, redVertToNat, hloc, h1, h2, h3, dite_false, hd, hm, h4, h5, h6, h7, h8,
      hsub]

private theorem redVertToNat_inv (n m k : ℕ) (hk : 1 ≤ k) (v : ℕ)
    (hv : v < 2 * k + 2 * k * n + (7 * k + 5) * m) :
    redVertToNat n m k (redVertInv n m k hk v hv) = v := by
  have h2nk : 2 * n * k = n * k + n * k := by ring
  unfold redVertInv
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · rfl
  · simp only [redVertToNat]
    have hdm : (v - 2 * k) / k * k + (v - 2 * k) % k = v - 2 * k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega
  · simp only [redVertToNat]
    have hdm : (v - (2 * k + n * k)) / k * k + (v - (2 * k + n * k)) % k =
        v - (2 * k + n * k) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega
  · simp only [redVertToNat]
    have hdm : (v - (2 * k + n * k + n * k)) / (7 * k + 5) * (7 * k + 5) +
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) = v - (2 * k + n * k + n * k) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega
  · simp only [redVertToNat]
    have hdm : (v - (2 * k + n * k + n * k)) / (7 * k + 5) * (7 * k + 5) +
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) = v - (2 * k + n * k + n * k) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hdm2 : ((v - (2 * k + n * k + n * k)) % (7 * k + 5) - k) / 2 * 2 +
        ((v - (2 * k + n * k + n * k)) % (7 * k + 5) - k) % 2 =
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) - k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega
  · simp only [redVertToNat]
    have hdm : (v - (2 * k + n * k + n * k)) / (7 * k + 5) * (7 * k + 5) +
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) = v - (2 * k + n * k + n * k) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega
  · simp only [redVertToNat]
    have hdm : (v - (2 * k + n * k + n * k)) / (7 * k + 5) * (7 * k + 5) +
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) = v - (2 * k + n * k + n * k) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hdm2 : ((v - (2 * k + n * k + n * k)) % (7 * k + 5) - 4 * k) / 3 * 3 +
        ((v - (2 * k + n * k + n * k)) % (7 * k + 5) - 4 * k) % 3 =
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) - 4 * k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega
  · simp only [redVertToNat]
    have hdm : (v - (2 * k + n * k + n * k)) / (7 * k + 5) * (7 * k + 5) +
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) = v - (2 * k + n * k + n * k) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega
  · simp only [redVertToNat]
    have hdm : (v - (2 * k + n * k + n * k)) / (7 * k + 5) * (7 * k + 5) +
        (v - (2 * k + n * k + n * k)) % (7 * k + 5) = v - (2 * k + n * k + n * k) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    omega

private theorem redVertToNat_divmod_y {n m k : ℕ} (hk : 1 ≤ k) (j : Fin m) (loc : ℕ)
    (hloc : loc < 7 * k + 5) :
    (2 * k + 2 * n * k + j.1 * (7 * k + 5) + loc - (2 * k + n * k + n * k)) / (7 * k + 5) = j.1 ∧
    (2 * k + 2 * n * k + j.1 * (7 * k + 5) + loc - (2 * k + n * k + n * k)) % (7 * k + 5) =
      loc := by
  have h2nk : 2 * n * k = n * k + n * k := by ring
  have hsub : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + loc - (2 * k + n * k + n * k) =
      loc + (7 * k + 5) * j.1 := by rw [Nat.mul_comm j.1 (7 * k + 5), h2nk]; omega
  rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hloc, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloc]
  exact ⟨rfl, rfl⟩

private theorem redVertToNat_hy_ge {n m k : ℕ} (w : RedVert n m k)
    (hw : match w with | .sep _ | .wVert _ _ | .wLeaf _ _ => False | _ => True) :
    2 * k + n * k + n * k ≤ redVertToNat n m k w := by
  have h2nk : 2 * n * k = n * k + n * k := by ring
  cases w <;> simp at hw <;> simp only [redVertToNat] <;> omega

private theorem sepWAdj_bool_iff {n k : ℕ} (idx : Fin (2 * k)) (i : Fin n) (β : Fin k) :
    (if idx.1 < k then decide (idx.1 = β.1)
      else Nat.testBit i.1 (β.1 * k + (idx.1 - k))) = true ↔ sepWAdj i β idx := by
  simp only [sepWAdj_eq_ite]; split_ifs <;> simp

private theorem redNatAdjDir_sep_iff {n m k : ℕ} (hk : 1 ≤ k) (edges : List (ℕ × ℕ))
    (eFn : Fin m → Fin n × Fin n)
    (hgetD : ∀ j : Fin m, edges.getD j.1 (0, 0) = ((eFn j).1.1, (eFn j).2.1))
    (idx : Fin (2 * k)) (v : RedVert n m k) :
    redNatAdjDir n k edges (redVertToNat n m k (.sep idx)) (redVertToNat n m k v) = true ↔
      redAdjDir eFn v (.sep idx) := by
  have hk0 : 0 < k := by omega
  have h2nk : 2 * n * k = n * k + n * k := by ring
  have h1 : idx.1 < 2 * k := idx.2
  cases v with
  | sep idx2 =>
    have h2 := idx2.2
    simp [redNatAdjDir, redVertToNat, h1, show ¬ (2 * k + n * k ≤ idx2.1) by omega,
      show ¬ (2 * k ≤ idx2.1) by omega, show ¬ (2 * k + n * k + n * k ≤ idx2.1) by omega]
  | wVert i β =>
    have h2a : 2 * k ≤ 2 * k + i.1 * k + β.1 := by omega
    have h2b : 2 * k + i.1 * k + β.1 < 2 * k + n * k := by
      have : i.1 + 1 ≤ n := i.2; nlinarith [β.2]
    have hsub : 2 * k + i.1 * k + β.1 - 2 * k = β.1 + k * i.1 := by rw [Nat.mul_comm i.1 k]; omega
    simp only [redNatAdjDir, redAdjDir_wVert_sep, redVertToNat, h1, ite_true,
      show ¬ (2 * k + n * k ≤ 2 * k + i.1 * k + β.1 ∧
        2 * k + i.1 * k + β.1 < 2 * k + n * k + n * k) by omega, ite_false,
      h2a, h2b, and_self, hsub, Nat.add_mul_div_left _ _ hk0,
      Nat.div_eq_of_lt β.2, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt β.2]
    exact sepWAdj_bool_iff idx i β
  | wLeaf i β =>
    have h2a : 2 * k + n * k ≤ 2 * k + n * k + i.1 * k + β.1 := by omega
    have h2b : 2 * k + n * k + i.1 * k + β.1 < 2 * k + n * k + n * k := by
      have : i.1 + 1 ≤ n := i.2; nlinarith [β.2]
    simp [redNatAdjDir, redVertToNat, h1, h2a, h2b]
  | y1Vert j β =>
    have hge := redVertToNat_hy_ge (n := n) (.y1Vert j β) trivial
    have ⟨hd, hm⟩ := redVertToNat_divmod_y (n := n) hk j β.1 (by have := β.2; omega)
    simp only [redNatAdjDir, redAdjDir_y1Vert_sep,
      redVertToNat, h1, ite_true,
      show ¬ (2 * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      ite_false, show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 from hge,
      hd, hm, hgetD, β.2]
    exact sepWAdj_bool_iff idx (eFn j).1 β
  | y1Leaf j β t =>
    have ⟨hd, hm⟩ := redVertToNat_divmod_y (n := n) hk j (k + β.1 * 2 + t.1)
      (by have := β.2; have := t.2; omega)
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + k + β.1 * 2 + t.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) := by ring
    simp only [redNatAdjDir, redAdjDir_y1Leaf,
      redVertToNat, h1, ite_true, hloc, hd, hm,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) by omega,
      show ¬ (2 * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) <
          2 * k + n * k + n * k) by omega,
      show ¬ (2 * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) < 2 * k + n * k) by omega,
      show ¬ (k + β.1 * 2 + t.1 < k) by omega,
      show ¬ (3 * k ≤ k + β.1 * 2 + t.1 ∧ k + β.1 * 2 + t.1 < 4 * k) by
        have := β.2; have := t.2; omega,
      ite_false, Bool.false_eq_true]
  | y2Vert j β =>
    have ⟨hd, hm⟩ := redVertToNat_divmod_y (n := n) hk j (3 * k + β.1) (by have := β.2; omega)
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 3 * k + β.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) := by ring
    simp only [redNatAdjDir,
      redAdjDir_y2Vert_sep,
        redVertToNat, h1, ite_true, hloc, hd, hm,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) by omega,
      show ¬ (2 * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (3 * k + β.1 < k) by omega,
      show 3 * k ≤ 3 * k + β.1 ∧ 3 * k + β.1 < 4 * k by have := β.2; omega,
      and_self, ite_false, hgetD, Nat.add_sub_cancel_left]
    exact sepWAdj_bool_iff idx (eFn j).2 β
  | y2Leaf j β t =>
    have ⟨hd, hm⟩ := redVertToNat_divmod_y (n := n) hk j (4 * k + β.1 * 3 + t.1)
      (by have := β.2; have := t.2; omega)
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 4 * k + β.1 * 3 + t.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) := by ring
    simp only [redNatAdjDir, redAdjDir_y2Leaf, redVertToNat, h1, ite_true, hloc, hd, hm,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) by omega,
      show ¬ (2 * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) <
          2 * k + n * k + n * k) by omega,
      show ¬ (2 * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) < 2 * k + n * k) by omega,
      show ¬ (4 * k + β.1 * 3 + t.1 < k) by omega,
      show ¬ (3 * k ≤ 4 * k + β.1 * 3 + t.1 ∧ 4 * k + β.1 * 3 + t.1 < 4 * k) by omega,
      ite_false, Bool.false_eq_true]
  | yApex j =>
    have ⟨hd, hm⟩ := redVertToNat_divmod_y (n := n) hk j (7 * k) (by omega)
    simp only [redNatAdjDir,
      redAdjDir_yApex_sep,
        redVertToNat, h1, ite_true, hd, hm,
      show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k by omega,
      show ¬ (2 * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (7 * k < k) by omega, show ¬ (3 * k ≤ 7 * k ∧ 7 * k < 4 * k) by omega,
      ite_false, Bool.false_eq_true]
  | yApexLeaf j t =>
    have ⟨hd, hm⟩ := redVertToNat_divmod_y (n := n) hk j (7 * k + 1 + t.1) (by have := t.2; omega)
    have hloc : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k + 1 + t.1 =
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) := by ring
    simp only [redNatAdjDir, redAdjDir_yApexLeaf,
      redVertToNat, h1, ite_true, hloc, hd, hm,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) by omega,
      show ¬ (2 * k + n * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) <
          2 * k + n * k + n * k) by omega,
      show ¬ (2 * k ≤ 2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) ∧
        2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) < 2 * k + n * k) by omega,
      show ¬ (7 * k + 1 + t.1 < k) by omega,
      show ¬ (3 * k ≤ 7 * k + 1 + t.1 ∧ 7 * k + 1 + t.1 < 4 * k) by omega,
      ite_false, Bool.false_eq_true]

private theorem redNatAdjDir_wVert_iff {n m k : ℕ} (hk : 1 ≤ k) (edges : List (ℕ × ℕ))
    (eFn : Fin m → Fin n × Fin n) (i : Fin n) (β : Fin k) (v : RedVert n m k) :
    redNatAdjDir n k edges (redVertToNat n m k (.wVert i β)) (redVertToNat n m k v) = true ↔
      (match v with | .sep _ => False | _ => redAdjDir eFn (.wVert i β) v) := by
  have hk0 : 0 < k := by omega
  have h1a : 2 * k ≤ 2 * k + i.1 * k + β.1 := by omega
  have h1b : 2 * k + i.1 * k + β.1 < 2 * k + n * k := by have : i.1 + 1 ≤ n := i.2; nlinarith [β.2]
  have hsub1 : 2 * k + i.1 * k + β.1 - 2 * k = β.1 + k * i.1 := by rw [Nat.mul_comm i.1 k]; omega
  cases v with
  | sep idx =>
    have h2 := idx.2
    simp [redNatAdjDir, redVertToNat, show ¬ (2 * k + i.1 * k + β.1 < 2 * k) by omega,
      h1b, show ¬ (2 * k ≤ idx.1) by omega, show ¬ (2 * k + n * k ≤ idx.1) by omega]
  | wVert i2 β2 =>
    have h2a : 2 * k ≤ 2 * k + i2.1 * k + β2.1 := by omega
    have h2b : 2 * k + i2.1 * k + β2.1 < 2 * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    have hsub2 : 2 * k + i2.1 * k + β2.1 - 2 * k = β2.1 + k * i2.1 := by
      rw [Nat.mul_comm i2.1 k]; omega
    simp only [redNatAdjDir, redAdjDir_wVert_wVert,
      redVertToNat,
      show ¬ (2 * k + i.1 * k + β.1 < 2 * k) by omega, h1b, h2a, h2b, and_self, ite_true,
      ite_false, hsub1, hsub2, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt β.2,
      Nat.div_eq_of_lt β2.2, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt β.2,
      Nat.mod_eq_of_lt β2.2, decide_eq_true_eq, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (congrArg Fin.val h).symm⟩,
      fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (Fin.ext h.symm)⟩⟩
  | wLeaf i2 β2 =>
    have h2a : 2 * k + n * k ≤ 2 * k + n * k + i2.1 * k + β2.1 := by omega
    have h2b : 2 * k + n * k + i2.1 * k + β2.1 < 2 * k + n * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    have hsub2 : 2 * k + n * k + i2.1 * k + β2.1 - (2 * k + n * k) = β2.1 + k * i2.1 := by
      rw [Nat.mul_comm i2.1 k]; omega
    simp only [redNatAdjDir, redAdjDir_wVert_wLeaf,
      redVertToNat,
      show ¬ (2 * k + i.1 * k + β.1 < 2 * k) by omega, h1b,
      show ¬ (2 * k ≤ 2 * k + n * k + i2.1 * k + β2.1 ∧
        2 * k + n * k + i2.1 * k + β2.1 < 2 * k + n * k) by omega,
      h2a, h2b, and_self, ite_true, ite_false, hsub1, hsub2, decide_eq_true_eq]
    constructor
    · intro heq
      have hd : (β2.1 + k * i2.1) / k = (β.1 + k * i.1) / k := congrArg (· / k) heq
      have hm : (β2.1 + k * i2.1) % k = (β.1 + k * i.1) % k := congrArg (· % k) heq
      simp only [Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt β.2,
        Nat.div_eq_of_lt β2.2, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt β.2,
        Nat.mod_eq_of_lt β2.2] at hd hm
      exact ⟨Fin.ext hd.symm, Fin.ext hm.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  | y1Vert j2 β2 =>
    have hge := redVertToNat_hy_ge (n := n) (.y1Vert j2 β2) trivial
    simp [redNatAdjDir, show ¬ (redVertToNat n m k (.wVert i β) < 2 * k) by
        simp [redVertToNat]; omega,
      show redVertToNat n m k (.wVert i β) < 2 * k + n * k by simp [redVertToNat]; omega,
      show ¬ (2 * k ≤ redVertToNat n m k (.y1Vert j2 β2) ∧
        redVertToNat n m k (.y1Vert j2 β2) < 2 * k + n * k) by omega,
      show ¬ (2 * k + n * k ≤ redVertToNat n m k (.y1Vert j2 β2) ∧
        redVertToNat n m k (.y1Vert j2 β2) < 2 * k + n * k + n * k) by omega]
  | y1Leaf j2 β2 t2 =>
    have hge := redVertToNat_hy_ge (n := n) (.y1Leaf j2 β2 t2) trivial
    simp [redNatAdjDir, show ¬ (redVertToNat n m k (.wVert i β) < 2 * k) by
        simp [redVertToNat]; omega,
      show redVertToNat n m k (.wVert i β) < 2 * k + n * k by simp [redVertToNat]; omega,
      show ¬ (2 * k ≤ redVertToNat n m k (.y1Leaf j2 β2 t2) ∧
        redVertToNat n m k (.y1Leaf j2 β2 t2) < 2 * k + n * k) by omega,
      show ¬ (2 * k + n * k ≤ redVertToNat n m k (.y1Leaf j2 β2 t2) ∧
        redVertToNat n m k (.y1Leaf j2 β2 t2) < 2 * k + n * k + n * k) by omega]
  | y2Vert j2 β2 =>
    have hge := redVertToNat_hy_ge (n := n) (.y2Vert j2 β2) trivial
    simp [redNatAdjDir, show ¬ (redVertToNat n m k (.wVert i β) < 2 * k) by
        simp [redVertToNat]; omega,
      show redVertToNat n m k (.wVert i β) < 2 * k + n * k by simp [redVertToNat]; omega,
      show ¬ (2 * k ≤ redVertToNat n m k (.y2Vert j2 β2) ∧
        redVertToNat n m k (.y2Vert j2 β2) < 2 * k + n * k) by omega,
      show ¬ (2 * k + n * k ≤ redVertToNat n m k (.y2Vert j2 β2) ∧
        redVertToNat n m k (.y2Vert j2 β2) < 2 * k + n * k + n * k) by omega]
  | y2Leaf j2 β2 t2 =>
    have hge := redVertToNat_hy_ge (n := n) (.y2Leaf j2 β2 t2) trivial
    simp [redNatAdjDir, show ¬ (redVertToNat n m k (.wVert i β) < 2 * k) by
        simp [redVertToNat]; omega,
      show redVertToNat n m k (.wVert i β) < 2 * k + n * k by simp [redVertToNat]; omega,
      show ¬ (2 * k ≤ redVertToNat n m k (.y2Leaf j2 β2 t2) ∧
        redVertToNat n m k (.y2Leaf j2 β2 t2) < 2 * k + n * k) by omega,
      show ¬ (2 * k + n * k ≤ redVertToNat n m k (.y2Leaf j2 β2 t2) ∧
        redVertToNat n m k (.y2Leaf j2 β2 t2) < 2 * k + n * k + n * k) by omega]
  | yApex j2 =>
    have hge := redVertToNat_hy_ge (n := n) (k := k) (.yApex j2) trivial
    simp [redNatAdjDir, show ¬ (redVertToNat n m k (.wVert i β) < 2 * k) by
        simp [redVertToNat]; omega,
      show redVertToNat n m k (.wVert i β) < 2 * k + n * k by simp [redVertToNat]; omega,
      show ¬ (2 * k ≤ redVertToNat n m k (.yApex j2) ∧
        redVertToNat n m k (.yApex j2) < 2 * k + n * k) by omega,
      show ¬ (2 * k + n * k ≤ redVertToNat n m k (.yApex j2) ∧
        redVertToNat n m k (.yApex j2) < 2 * k + n * k + n * k) by omega]
  | yApexLeaf j2 t2 =>
    have hge := redVertToNat_hy_ge (n := n) (k := k) (.yApexLeaf j2 t2) trivial
    simp [redNatAdjDir, show ¬ (redVertToNat n m k (.wVert i β) < 2 * k) by
        simp [redVertToNat]; omega,
      show redVertToNat n m k (.wVert i β) < 2 * k + n * k by simp [redVertToNat]; omega,
      show ¬ (2 * k ≤ redVertToNat n m k (.yApexLeaf j2 t2) ∧
        redVertToNat n m k (.yApexLeaf j2 t2) < 2 * k + n * k) by omega,
      show ¬ (2 * k + n * k ≤ redVertToNat n m k (.yApexLeaf j2 t2) ∧
        redVertToNat n m k (.yApexLeaf j2 t2) < 2 * k + n * k + n * k) by omega]

private theorem redNatAdjDir_y1Vert_iff {n m k : ℕ} (hk : 1 ≤ k) (edges : List (ℕ × ℕ))
    (eFn : Fin m → Fin n × Fin n) (j : Fin m) (β : Fin k) (v : RedVert n m k) :
    redNatAdjDir n k edges (redVertToNat n m k (.y1Vert j β)) (redVertToNat n m k v) = true ↔
      (match v with | .sep _ => False | _ => redAdjDir eFn (.y1Vert j β) v) := by
  have h2nk : 2 * n * k = n * k + n * k := by ring
  have ⟨hd1, hm1⟩ := redVertToNat_divmod_y (n := n) hk j β.1 (by have := β.2; omega)
  cases v with
  | sep idx =>
    have h := idx.2
    simp [redNatAdjDir, redVertToNat,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ idx.1) by omega]
  | wVert i2 β2 =>
    have h : 2 * k + i2.1 * k + β2.1 < 2 * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    simp [redNatAdjDir, redVertToNat,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ 2 * k + i2.1 * k + β2.1) by omega]
  | wLeaf i2 β2 =>
    have h : 2 * k + n * k + i2.1 * k + β2.1 < 2 * k + n * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    simp [redNatAdjDir, redVertToNat,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ 2 * k + n * k + i2.1 * k + β2.1) by omega]
  | y1Vert j2 β2 =>
    have hge2 := redVertToNat_hy_ge (n := n) (.y1Vert j2 β2) trivial
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 β2.1 (by have := β2.2; omega)
    simp only [redNatAdjDir, redAdjDir_y1Vert_y1Vert,
      redVertToNat,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      ite_false, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + β2.1 from hge2,
      β.2, β2.2, true_and, ite_true]
    by_cases hjj : j2.1 = j.1
    · simp only [hjj, show ¬ (β2.1 = 7 * k) by have := β2.2; omega,
        show ¬ (k ≤ β2.1) by have := β2.2; omega,
        false_and, true_and, decide_false, Bool.or_false, ite_true, decide_eq_true_eq, Fin.ext_iff]
      exact ⟨fun h heq => h (congrArg Fin.val heq.symm), fun h heq => h (Fin.ext heq.symm)⟩
    · simp [hjj, Fin.ext_iff, Ne.symm]
  | y1Leaf j2 β2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (k + β2.1 * 2 + t2.1)
      (by have := β2.2; have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + k + β2.1 * 2 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (k + β2.1 * 2 + t2.1) := by ring
    simp only [redNatAdjDir, redAdjDir_y1Vert_y1Leaf,
      redVertToNat, hloc2,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      ite_false, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (k + β2.1 * 2 + t2.1) by omega,
      β.2, true_and, ite_true]
    have hdiv2 : (k + β2.1 * 2 + t2.1 - k) / 2 = β2.1 := by
      rw [show k + β2.1 * 2 + t2.1 - k = t2.1 + 2 * β2.1 by omega,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt t2.2, zero_add]
    by_cases hjj : j2.1 = j.1
    · simp [hjj, hdiv2, show ¬ (k + β2.1 * 2 + t2.1 < k) by omega,
        show k ≤ k + β2.1 * 2 + t2.1 ∧ k + β2.1 * 2 + t2.1 < 3 * k by
          have := β2.2; have := t2.2; omega,
        show ¬ (k + β2.1 * 2 + t2.1 = 7 * k) by have := β2.2; have := t2.2; omega,
        Fin.ext_iff, eq_comm]
    · simp only [hjj, ite_false, Bool.false_eq_true, false_iff, Fin.ext_iff]
      intro h; exact hjj h.1.symm
  | y2Vert j2 β2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (3 * k + β2.1) (by have := β2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 3 * k + β2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (3 * k + β2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (3 * k + β2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      β.2, show ¬ (3 * k + β2.1 < k) by omega, show ¬ (3 * k + β2.1 < 3 * k) by omega,
      show ¬ (3 * k + β2.1 = 7 * k) by have := β2.2; omega]
  | y2Leaf j2 β2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (4 * k + β2.1 * 3 + t2.1)
      (by have := β2.2; have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 4 * k + β2.1 * 3 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (4 * k + β2.1 * 3 + t2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (4 * k + β2.1 * 3 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      β.2, show ¬ (4 * k + β2.1 * 3 + t2.1 < k) by omega,
      show ¬ (4 * k + β2.1 * 3 + t2.1 < 3 * k) by omega,
      show ¬ (4 * k + β2.1 * 3 + t2.1 = 7 * k) by have := β2.2; have := t2.2; omega]
  | yApex j2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (7 * k) (by omega)
    simp [redNatAdjDir, redVertToNat, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 7 * k by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      β.2, show ¬ (7 * k < k) by omega, show ¬ (7 * k < 3 * k) by omega, Fin.ext_iff, eq_comm]
  | yApexLeaf j2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (7 * k + 1 + t2.1)
      (by have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 7 * k + 1 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (7 * k + 1 + t2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (7 * k + 1 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + β.1 < 2 * k + n * k + n * k) by omega,
      β.2, show ¬ (7 * k + 1 + t2.1 < k) by omega, show ¬ (7 * k + 1 + t2.1 < 3 * k) by omega,
      show ¬ (7 * k + 1 + t2.1 = 7 * k) by omega]

private theorem redNatAdjDir_y2Vert_iff {n m k : ℕ} (hk : 1 ≤ k) (edges : List (ℕ × ℕ))
    (eFn : Fin m → Fin n × Fin n) (j : Fin m) (β : Fin k) (v : RedVert n m k) :
    redNatAdjDir n k edges (redVertToNat n m k (.y2Vert j β)) (redVertToNat n m k v) = true ↔
      (match v with | .sep _ => False | _ => redAdjDir eFn (.y2Vert j β) v) := by
  have h2nk : 2 * n * k = n * k + n * k := by ring
  have ⟨hd1, hm1⟩ := redVertToNat_divmod_y (n := n) hk j (3 * k + β.1) (by have := β.2; omega)
  have hloc1 : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 3 * k + β.1 =
      2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) := by ring
  cases v with
  | sep idx =>
    have h := idx.2
    simp [redNatAdjDir, redVertToNat, hloc1,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ idx.1) by omega]
  | wVert i2 β2 =>
    have h : 2 * k + i2.1 * k + β2.1 < 2 * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    simp [redNatAdjDir, redVertToNat, hloc1,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ 2 * k + i2.1 * k + β2.1) by omega]
  | wLeaf i2 β2 =>
    have h : 2 * k + n * k + i2.1 * k + β2.1 < 2 * k + n * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    simp [redNatAdjDir, redVertToNat, hloc1,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ 2 * k + n * k + i2.1 * k + β2.1) by omega]
  | y1Vert j2 β2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 β2.1 (by have := β2.2; omega)
    simp [redNatAdjDir, redVertToNat, hloc1, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + β2.1 by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (3 * k + β.1 < k) by omega,
      show 3 * k ≤ 3 * k + β.1 ∧ 3 * k + β.1 < 4 * k by have := β.2; omega,
      show ¬ (3 * k ≤ β2.1) by have := β2.2; omega,
      show ¬ (4 * k ≤ β2.1) by have := β2.2; omega,
      show ¬ (β2.1 = 7 * k) by have := β2.2; omega]
  | y1Leaf j2 β2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (k + β2.1 * 2 + t2.1)
      (by have := β2.2; have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + k + β2.1 * 2 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (k + β2.1 * 2 + t2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc1, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (k + β2.1 * 2 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (3 * k + β.1 < k) by omega,
      show 3 * k ≤ 3 * k + β.1 ∧ 3 * k + β.1 < 4 * k by have := β.2; omega,
      show ¬ (3 * k ≤ k + β2.1 * 2 + t2.1) by have := β2.2; have := t2.2; omega,
      show ¬ (4 * k ≤ k + β2.1 * 2 + t2.1) by have := β2.2; have := t2.2; omega,
      show ¬ (k + β2.1 * 2 + t2.1 = 7 * k) by have := β2.2; have := t2.2; omega]
  | y2Vert j2 β2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (3 * k + β2.1) (by have := β2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 3 * k + β2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (3 * k + β2.1) := by ring
    simp only [redNatAdjDir, redAdjDir_y2Vert_y2Vert, redVertToNat, hloc1, hloc2, hd1, hm1, hd2,
      hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (3 * k + β2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (3 * k + β.1 < k) by omega,
      show 3 * k ≤ 3 * k + β.1 ∧ 3 * k + β.1 < 4 * k by have := β.2; omega,
      and_self, ite_false, ite_true, true_and]
    by_cases hjj : j2.1 = j.1
    · simp only [hjj, show 3 * k ≤ 3 * k + β2.1 by omega,
        show 3 * k + β2.1 < 4 * k by have := β2.2; omega,
        show ¬ (4 * k ≤ 3 * k + β2.1) by have := β2.2; omega,
        show ¬ (3 * k + β2.1 = 7 * k) by have := β2.2; omega,
        true_and, false_and, decide_false, Bool.or_false, ite_true, decide_eq_true_eq, Fin.ext_iff]
      exact ⟨fun h heq => h (congrArg (fun x : Fin k => 3 * k + x.1) heq.symm),
        fun h heq => h (Fin.ext (by omega))⟩
    · simp [hjj, Fin.ext_iff, Ne.symm]
  | y2Leaf j2 β2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (4 * k + β2.1 * 3 + t2.1)
      (by have := β2.2; have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 4 * k + β2.1 * 3 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (4 * k + β2.1 * 3 + t2.1) := by ring
    have hdiv3 : (4 * k + β2.1 * 3 + t2.1 - 4 * k) / 3 = β2.1 := by
      rw [show 4 * k + β2.1 * 3 + t2.1 - 4 * k = t2.1 + 3 * β2.1 by omega,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt t2.2, zero_add]
    simp only [redNatAdjDir, redAdjDir_y2Vert_y2Leaf, redVertToNat, hloc1, hloc2, hd1, hm1, hd2,
      hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (4 * k + β2.1 * 3 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (3 * k + β.1 < k) by omega,
      show 3 * k ≤ 3 * k + β.1 ∧ 3 * k + β.1 < 4 * k by have := β.2; omega,
      and_self, ite_false, ite_true, true_and, Nat.add_sub_cancel_left]
    by_cases hjj : j2.1 = j.1
    · simp only [hjj, hdiv3,
        show ¬ (4 * k + β2.1 * 3 + t2.1 < 4 * k) by omega,
        show 4 * k ≤ 4 * k + β2.1 * 3 + t2.1 by omega,
        show 4 * k + β2.1 * 3 + t2.1 < 7 * k by have := β2.2; have := t2.2; omega,
        show ¬ (4 * k + β2.1 * 3 + t2.1 = 7 * k) by have := β2.2; have := t2.2; omega,
        and_false, false_and, true_and, decide_false, Bool.false_or, Bool.or_false,
        ite_true, decide_eq_true_eq, Fin.ext_iff]
      exact eq_comm
    · simp only [hjj, ite_false, Bool.false_eq_true, false_iff, Fin.ext_iff]
      intro h; exact hjj h.1.symm
  | yApex j2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (7 * k) (by omega)
    simp [redNatAdjDir, redVertToNat, hloc1, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 7 * k by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (3 * k + β.1 < k) by omega,
      show 3 * k ≤ 3 * k + β.1 ∧ 3 * k + β.1 < 4 * k by have := β.2; omega,
      show ¬ (7 * k < 4 * k) by omega, Fin.ext_iff, eq_comm]
  | yApexLeaf j2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (7 * k + 1 + t2.1)
      (by have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 7 * k + 1 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (7 * k + 1 + t2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc1, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (7 * k + 1 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (3 * k + β.1) <
        2 * k + n * k + n * k) by omega,
      show ¬ (3 * k + β.1 < k) by omega,
      show 3 * k ≤ 3 * k + β.1 ∧ 3 * k + β.1 < 4 * k by have := β.2; omega,
      show ¬ (7 * k + 1 + t2.1 < 4 * k) by omega, show ¬ (7 * k + 1 + t2.1 < 7 * k) by omega,
      show ¬ (7 * k + 1 + t2.1 = 7 * k) by omega]

private theorem redNatAdjDir_yApex_iff {n m k : ℕ} (hk : 1 ≤ k) (edges : List (ℕ × ℕ))
    (eFn : Fin m → Fin n × Fin n) (j : Fin m) (v : RedVert n m k) :
    redNatAdjDir n k edges (redVertToNat n m k (.yApex j)) (redVertToNat n m k v) = true ↔
      redAdjDir eFn (.yApex j) v := by
  have h2nk : 2 * n * k = n * k + n * k := by ring
  have ⟨hd1, hm1⟩ := redVertToNat_divmod_y (n := n) hk j (7 * k) (by omega)
  cases v with
  | sep idx =>
    have h := idx.2
    simp [redNatAdjDir, redVertToNat,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ idx.1) by omega]
  | wVert i2 β2 =>
    have h : 2 * k + i2.1 * k + β2.1 < 2 * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    simp [redNatAdjDir, redVertToNat,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ 2 * k + i2.1 * k + β2.1) by omega]
  | wLeaf i2 β2 =>
    have h : 2 * k + n * k + i2.1 * k + β2.1 < 2 * k + n * k + n * k := by
      have : i2.1 + 1 ≤ n := i2.2; nlinarith [β2.2]
    simp [redNatAdjDir, redVertToNat,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (2 * k + n * k + n * k ≤ 2 * k + n * k + i2.1 * k + β2.1) by omega]
  | y1Vert j2 β2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 β2.1 (by have := β2.2; omega)
    simp [redNatAdjDir, redVertToNat, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + β2.1 by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (7 * k < k) by omega, show ¬ (3 * k ≤ 7 * k ∧ 7 * k < 4 * k) by omega,
      show ¬ (7 * k + 1 ≤ β2.1) by have := β2.2; omega]
  | y1Leaf j2 β2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (k + β2.1 * 2 + t2.1)
      (by have := β2.2; have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + k + β2.1 * 2 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (k + β2.1 * 2 + t2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (k + β2.1 * 2 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (7 * k < k) by omega, show ¬ (3 * k ≤ 7 * k ∧ 7 * k < 4 * k) by omega,
      show ¬ (7 * k + 1 ≤ k + β2.1 * 2 + t2.1) by have := β2.2; have := t2.2; omega]
  | y2Vert j2 β2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (3 * k + β2.1) (by have := β2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 3 * k + β2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (3 * k + β2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (3 * k + β2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (7 * k < k) by omega, show ¬ (3 * k ≤ 7 * k ∧ 7 * k < 4 * k) by omega,
      show ¬ (7 * k + 1 ≤ 3 * k + β2.1) by have := β2.2; omega]
  | y2Leaf j2 β2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (4 * k + β2.1 * 3 + t2.1)
      (by have := β2.2; have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 4 * k + β2.1 * 3 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (4 * k + β2.1 * 3 + t2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (4 * k + β2.1 * 3 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (7 * k < k) by omega, show ¬ (3 * k ≤ 7 * k ∧ 7 * k < 4 * k) by omega,
      show ¬ (7 * k + 1 ≤ 4 * k + β2.1 * 3 + t2.1) by have := β2.2; have := t2.2; omega]
  | yApex j2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (7 * k) (by omega)
    simp [redNatAdjDir, redVertToNat, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤ 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 7 * k by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (7 * k < k) by omega, show ¬ (3 * k ≤ 7 * k ∧ 7 * k < 4 * k) by omega,
      show ¬ (7 * k + 1 ≤ 7 * k) by omega]
  | yApexLeaf j2 t2 =>
    have ⟨hd2, hm2⟩ := redVertToNat_divmod_y (n := n) hk j2 (7 * k + 1 + t2.1)
      (by have := t2.2; omega)
    have hloc2 : 2 * k + 2 * n * k + j2.1 * (7 * k + 5) + 7 * k + 1 + t2.1 =
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (7 * k + 1 + t2.1) := by ring
    simp [redNatAdjDir, redVertToNat, hloc2, hd1, hm1, hd2, hm2,
      show 2 * k + n * k + n * k ≤
        2 * k + 2 * n * k + j2.1 * (7 * k + 5) + (7 * k + 1 + t2.1) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k) by omega,
      show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k < 2 * k + n * k + n * k) by omega,
      show ¬ (7 * k < k) by omega, show ¬ (3 * k ≤ 7 * k ∧ 7 * k < 4 * k) by omega,
      show 7 * k + 1 ≤ 7 * k + 1 + t2.1 ∧ 7 * k + 1 + t2.1 < 7 * k + 5 by have := t2.2; omega,
      Fin.ext_iff, eq_comm]

private theorem redNatAdjDir_symm_iff {n m k : ℕ} (hk : 1 ≤ k) (edges : List (ℕ × ℕ))
    (eFn : Fin m → Fin n × Fin n)
    (hgetD : ∀ j : Fin m, edges.getD j.1 (0, 0) = ((eFn j).1.1, (eFn j).2.1))
    (u v : RedVert n m k) :
    (redNatAdjDir n k edges (redVertToNat n m k u) (redVertToNat n m k v) = true ∨
      redNatAdjDir n k edges (redVertToNat n m k v) (redVertToNat n m k u) = true) ↔
      (redAdjDir eFn u v ∨ redAdjDir eFn v u) := by
  have h1 : ∀ a b : RedVert n m k,
      redNatAdjDir n k edges (redVertToNat n m k a) (redVertToNat n m k b) = true ↔
        (match a, b with
         | .sep idx, b => redAdjDir eFn b (.sep idx)
         | _, .sep _ => False
         | a, b => redAdjDir eFn a b) := by
    intro a b
    have h2nk : 2 * n * k = n * k + n * k := by ring
    cases a with
    | sep idx => exact redNatAdjDir_sep_iff hk edges eFn hgetD idx b
    | wVert i β =>
      have hR := redNatAdjDir_wVert_iff hk edges eFn i β b
      cases b <;> simpa using hR
    | wLeaf i β =>
      have h1b : 2 * k + n * k + i.1 * k + β.1 < 2 * k + n * k + n * k := by
        have : i.1 + 1 ≤ n := i.2; nlinarith [β.2]
      have hL : redNatAdjDir n k edges (redVertToNat n m k (.wLeaf i β))
          (redVertToNat n m k b) = false := by
        simp [redNatAdjDir, redVertToNat,
          show ¬ (2 * k + n * k + i.1 * k + β.1 < 2 * k) by omega,
          show ¬ (2 * k + n * k + i.1 * k + β.1 < 2 * k + n * k) by omega, h1b]
      cases b <;> simp [hL]
    | y1Vert j β =>
      have hR := redNatAdjDir_y1Vert_iff hk edges eFn j β b
      cases b <;> simpa using hR
    | y1Leaf j β t =>
      have ⟨hd1, hm1⟩ := redVertToNat_divmod_y (n := n) hk j (k + β.1 * 2 + t.1)
        (by have := β.2; have := t.2; omega)
      have hloc1 : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + k + β.1 * 2 + t.1 =
          2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) := by ring
      have hL : redNatAdjDir n k edges (redVertToNat n m k (.y1Leaf j β t))
          (redVertToNat n m k b) = false := by
        simp [redNatAdjDir, redVertToNat, hloc1, hd1, hm1,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) < 2 * k) by omega,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) <
            2 * k + n * k) by omega,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (k + β.1 * 2 + t.1) <
            2 * k + n * k + n * k) by omega,
          show ¬ (k + β.1 * 2 + t.1 < k) by omega,
          show ¬ (3 * k ≤ k + β.1 * 2 + t.1 ∧ k + β.1 * 2 + t.1 < 4 * k) by
            have := β.2; have := t.2; omega,
          show ¬ (k + β.1 * 2 + t.1 = 7 * k) by have := β.2; have := t.2; omega]
      cases b <;> simp [hL]
    | y2Vert j β =>
      have hR := redNatAdjDir_y2Vert_iff hk edges eFn j β b
      cases b <;> simpa using hR
    | y2Leaf j β t =>
      have ⟨hd1, hm1⟩ := redVertToNat_divmod_y (n := n) hk j (4 * k + β.1 * 3 + t.1)
        (by have := β.2; have := t.2; omega)
      have hloc1 : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 4 * k + β.1 * 3 + t.1 =
          2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) := by ring
      have hL : redNatAdjDir n k edges (redVertToNat n m k (.y2Leaf j β t))
          (redVertToNat n m k b) = false := by
        simp [redNatAdjDir, redVertToNat, hloc1, hd1, hm1,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) <
            2 * k) by omega,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) <
            2 * k + n * k) by omega,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (4 * k + β.1 * 3 + t.1) <
            2 * k + n * k + n * k) by omega,
          show ¬ (4 * k + β.1 * 3 + t.1 < k) by omega,
          show ¬ (3 * k ≤ 4 * k + β.1 * 3 + t.1 ∧ 4 * k + β.1 * 3 + t.1 < 4 * k) by omega,
          show ¬ (4 * k + β.1 * 3 + t.1 = 7 * k) by have := β.2; have := t.2; omega]
      cases b <;> simp [hL]
    | yApex j =>
      have hR := redNatAdjDir_yApex_iff (eFn := eFn) hk edges j b
      cases b <;> simpa using hR
    | yApexLeaf j t =>
      have ⟨hd1, hm1⟩ := redVertToNat_divmod_y (n := n) hk j (7 * k + 1 + t.1)
        (by have := t.2; omega)
      have hloc1 : 2 * k + 2 * n * k + j.1 * (7 * k + 5) + 7 * k + 1 + t.1 =
          2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) := by ring
      have hL : redNatAdjDir n k edges (redVertToNat n m k (.yApexLeaf j t))
          (redVertToNat n m k b) = false := by
        simp [redNatAdjDir, redVertToNat, hloc1, hd1, hm1,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) < 2 * k) by omega,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) <
            2 * k + n * k) by omega,
          show ¬ (2 * k + 2 * n * k + j.1 * (7 * k + 5) + (7 * k + 1 + t.1) <
            2 * k + n * k + n * k) by omega,
          show ¬ (7 * k + 1 + t.1 < k) by omega,
          show ¬ (3 * k ≤ 7 * k + 1 + t.1 ∧ 7 * k + 1 + t.1 < 4 * k) by omega,
          show ¬ (7 * k + 1 + t.1 = 7 * k) by omega]
      cases b <;> simp [hL]
  rw [h1 u v, h1 v u]
  cases u <;> cases v <;> simp [ or_comm]

private theorem mem_redGraph_edges_aux (n k : ℕ) (edges : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ ((List.range (2 * k + 2 * k * n + (7 * k + 5) * edges.length)).flatMap fun a =>
      ((List.range (2 * k + 2 * k * n + (7 * k + 5) * edges.length)).filter fun b =>
        decide (a < b) && (redNatAdjDir n k edges a b || redNatAdjDir n k edges b a)).map
        fun b => (a, b)) ↔
      u < 2 * k + 2 * k * n + (7 * k + 5) * edges.length ∧
      v < 2 * k + 2 * k * n + (7 * k + 5) * edges.length ∧
      u < v ∧ (redNatAdjDir n k edges u v = true ∨ redNatAdjDir n k edges v u = true) := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hlt, hadj⟩, rfl, rfl⟩; exact ⟨ha, hb, hlt, hadj⟩
  · rintro ⟨hu, hv, hlt, hadj⟩; exact ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl, rfl⟩

private theorem redGraphOfGraph_mem_edges_iff (G : Graph)
    (a b : RedVert (padPowTwo G.distinctVertices.length) (graphEdgePairs G).length
      (redParam (padPowTwo G.distinctVertices.length))) :
    (redVertToNat _ _ _ a, redVertToNat _ _ _ b) ∈ (redGraphOfGraph G).1.edges ↔
      redVertToNat _ _ _ a < redVertToNat _ _ _ b ∧
        (redAdjDir (paddedEdgesOfGraph G) a b ∨ redAdjDir (paddedEdgesOfGraph G) b a) := by
  have hgetD : ∀ j : Fin (graphEdgePairs G).length,
      (graphEdgePairs G).getD j.1 (0, 0) =
        ((paddedEdgesOfGraph G j).1.1, (paddedEdgesOfGraph G j).2.1) := by
    intro j
    rw [List.getD_eq_getElem _ _ j.2]
    rfl
  have hsymm := redNatAdjDir_symm_iff (one_le_redParam (padPowTwo G.distinctVertices.length))
    (graphEdgePairs G) (paddedEdgesOfGraph G) hgetD a b
  have hmem : (redVertToNat _ _ _ a, redVertToNat _ _ _ b) ∈ (redGraphOfGraph G).1.edges ↔
      redVertToNat _ _ _ a < _ ∧ redVertToNat _ _ _ b < _ ∧
      redVertToNat _ _ _ a < redVertToNat _ _ _ b ∧
      (redNatAdjDir _ _ _ (redVertToNat _ _ _ a) (redVertToNat _ _ _ b) = true ∨
       redNatAdjDir _ _ _ (redVertToNat _ _ _ b) (redVertToNat _ _ _ a) = true) :=
    mem_redGraph_edges_aux _ _ _ _ _
  rw [hmem, hsymm]
  exact ⟨fun ⟨_, _, hlt, hadj⟩ => ⟨hlt, hadj⟩,
    fun ⟨hlt, hadj⟩ => ⟨redVertToNat_lt _ _ _ a, redVertToNat_lt _ _ _ b, hlt, hadj⟩⟩

private theorem redGraphOfGraph_adj_iff (G : Graph)
    (u v : RedVert (padPowTwo G.distinctVertices.length) (graphEdgePairs G).length
      (redParam (padPowTwo G.distinctVertices.length))) :
    (redGraph (paddedEdgesOfGraph G)).Adj u v ↔
      (redGraphOfGraph G).1.induced.Adj
        ⟨redVertToNat _ _ _ u, List.mem_range.mpr (redVertToNat_lt _ _ _ u)⟩
        ⟨redVertToNat _ _ _ v, List.mem_range.mpr (redVertToNat_lt _ _ _ v)⟩ := by
  let n := padPowTwo G.distinctVertices.length
  let m := (graphEdgePairs G).length
  let k := redParam n
  have hkpos : 1 ≤ k := one_le_redParam n
  rw [redGraph_adj_iff]
  simp only [Graph.induced_adj, Graph.toSimpleGraph_adj]
  have hne_iff : u ≠ v ↔ redVertToNat n m k u ≠ redVertToNat n m k v :=
    ⟨fun h heq => h (by
      have h1 := redVertInv_toNat n m k hkpos u
      have h2 := redVertInv_toNat n m k hkpos v
      have h3 : redVertInv n m k hkpos (redVertToNat n m k u) (redVertToNat_lt n m k u) =
          redVertInv n m k hkpos (redVertToNat n m k v) (redVertToNat_lt n m k v) := by
        simp_rw [heq]
      exact h1.symm.trans (h3.trans h2)),
     fun h heq => h (congrArg (redVertToNat n m k) heq)⟩
  rw [hne_iff, redGraphOfGraph_mem_edges_iff G u v, redGraphOfGraph_mem_edges_iff G v u]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, h.symm⟩
  · rintro ⟨hne, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, h.symm⟩

private theorem mem_redGraphOfGraph_vertices (G : Graph) (v : ℕ) :
    v ∈ (redGraphOfGraph G).1.vertices ↔
      v < 2 * redParam (padPowTwo G.distinctVertices.length) +
          2 * redParam (padPowTwo G.distinctVertices.length) *
            padPowTwo G.distinctVertices.length +
          (7 * redParam (padPowTwo G.distinctVertices.length) + 5) *
            (graphEdgePairs G).length :=
  List.mem_range

/-- `redVertToNat` induces a graph isomorphism between `redGraph` and
`(redGraphOfGraph G).1.induced`, mapping `.sep idx` to `⟨idx.1, _⟩`. -/
def redGraphOfGraphIso (G : Graph) :
    (redGraph (k := redParam (padPowTwo G.distinctVertices.length))
        (paddedEdgesOfGraph G)) ≃g (redGraphOfGraph G).1.induced :=
  let n := padPowTwo G.distinctVertices.length
  let m := (graphEdgePairs G).length
  let k := redParam n
  let hkpos : 1 ≤ k := one_le_redParam n
  let toF (v : RedVert n m k) : {x // x ∈ (redGraphOfGraph G).1.vertices} :=
    ⟨redVertToNat n m k v, (mem_redGraphOfGraph_vertices G _).mpr (redVertToNat_lt n m k v)⟩
  let invF (x : {v // v ∈ (redGraphOfGraph G).1.vertices}) : RedVert n m k :=
    redVertInv n m k hkpos x.1 ((mem_redGraphOfGraph_vertices G _).mp x.2)
  RelIso.mk
    ⟨toF, invF,
      fun v => redVertInv_toNat n m k hkpos v,
      fun x => by
        rcases x with ⟨v, hv⟩
        apply Subtype.ext
        dsimp only [toF, invF]
        exact redVertToNat_inv n m k hkpos v ((mem_redGraphOfGraph_vertices G v).mp hv)⟩
    (fun {u v} => by
      have h := (redGraphOfGraph_adj_iff G u v).symm
      exact h)

theorem redGraphOfGraphIso_apply_sep (G : Graph)
    (idx : Fin (2 * redParam (padPowTwo G.distinctVertices.length))) :
    (redGraphOfGraphIso G (.sep idx)).1 = idx.1 := by
  rfl

theorem redGraphOfGraph_iso (G : Graph) :
    Nonempty ((redGraph (k := redParam (padPowTwo G.distinctVertices.length))
        (paddedEdgesOfGraph G)) ≃g (redGraphOfGraph G).1.induced) :=
  ⟨redGraphOfGraphIso G⟩

/-- Helper: graph isomorphisms preserve `IsVertexIntegritySeparator` on the image of `S`. -/
private theorem isVertexIntegritySeparator_map_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {S : Set V} {k : ℕ} (h : IsVertexIntegritySeparator G S k) (e : G ≃g H) :
    IsVertexIntegritySeparator H (e '' S) k := by
  classical
  refine ⟨h.1.image e, ?_, fun C => ?_⟩
  · rw [Set.ncard_image_of_injective S e.injective]; exact h.2.1
  · have himg : ∀ x, e x ∈ (e '' S)ᶜ ↔ x ∈ Sᶜ := by
      intro x; simp [Set.mem_image, e.injective.eq_iff]
    let eC : G.induce Sᶜ ≃g H.induce (e '' S)ᶜ :=
      RelIso.mk
        ⟨fun x => ⟨e x.1, (himg x.1).mpr x.2⟩,
         fun y => ⟨e.symm y.1, (himg (e.symm y.1)).mp (by rw [e.apply_symm_apply]; exact y.2)⟩,
         fun x => Subtype.ext (e.symm_apply_apply x.1),
         fun y => Subtype.ext (e.apply_symm_apply y.1)⟩
        (fun {a b} => e.map_rel_iff)
    let C₀ : (G.induce Sᶜ).ConnectedComponent := (G.induce Sᶜ).connectedComponentMk (eC.symm C.out)
    have hfin := (h.2.2 C₀).1
    have hbd := (h.2.2 C₀).2
    let homSymm : H.induce (e '' S)ᶜ →g G.induce Sᶜ :=
      ⟨eC.symm, fun ha => eC.symm.map_rel_iff.mpr ha⟩
    let homFwd : G.induce Sᶜ →g H.induce (e '' S)ᶜ := ⟨eC, fun ha => eC.map_rel_iff.mpr ha⟩
    have hsupp : C.supp = eC '' C₀.supp := by
      ext y
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
      constructor
      · intro hy
        refine ⟨eC.symm y, ?_, eC.apply_symm_apply y⟩
        rw [show C₀ = (G.induce Sᶜ).connectedComponentMk (eC.symm C.out) from rfl,
          SimpleGraph.ConnectedComponent.eq]
        have hmk : (H.induce (e '' S)ᶜ).connectedComponentMk C.out = C := Quot.out_eq C
        have hr : (H.induce (e '' S)ᶜ).Reachable C.out y :=
          SimpleGraph.ConnectedComponent.eq.mp (hmk.trans hy.symm)
        obtain ⟨p⟩ := hr
        exact ⟨(p.map homSymm).reverse⟩
      · rintro ⟨x, hx, rfl⟩
        rw [show C₀ = (G.induce Sᶜ).connectedComponentMk (eC.symm C.out) from rfl,
          SimpleGraph.ConnectedComponent.eq] at hx
        obtain ⟨p⟩ := hx
        have hr : (H.induce (e '' S)ᶜ).Reachable (eC (eC.symm C.out)) (eC x) :=
          ⟨(p.map homFwd).reverse⟩
        rw [eC.apply_symm_apply] at hr
        exact (SimpleGraph.ConnectedComponent.eq.mpr hr).symm.trans (Quot.out_eq C)
    refine ⟨hsupp ▸ hfin.image eC, ?_⟩
    rw [Set.ncard_image_of_injective S e.injective, hsupp,
      Set.ncard_image_of_injective C₀.supp eC.injective]
    exact hbd

/-- The separator `S_H = List.range (2 * k)` returned by `redGraphOfGraph G` has vertex-integrity
budget at most `9 * k + 5` (Property 1 of Lemma `lem:reduction`). -/
theorem redGraphOfGraph_sepBudget_le (G : Graph) :
    sepBudget (redGraphOfGraph G).1 (redGraphOfGraph G).2 ≤
      9 * redParam (padPowTwo G.distinctVertices.length) + 5 := by
  refine sepBudget_le_of_validSeparator ?_
  classical
  set n := padPowTwo G.distinctVertices.length
  set k := redParam n
  let eIso := redGraphOfGraphIso G
  have hS_img : eIso '' (sepSet n (graphEdgePairs G).length k) =
      {x : {v // v ∈ (redGraphOfGraph G).1.vertices} | x.1 ∈ (redGraphOfGraph G).2} := by
    ext ⟨x, hx⟩
    simp only [redGraphOfGraph, List.mem_range]
    constructor
    · rintro ⟨_, ⟨idx, rfl⟩, heq⟩
      have h1 : (eIso (.sep idx)).1 = x := congrArg Subtype.val heq
      rw [redGraphOfGraphIso_apply_sep] at h1
      exact h1 ▸ idx.2
    · intro hlt
      refine ⟨.sep ⟨x, hlt⟩, ⟨⟨x, hlt⟩, rfl⟩, ?_⟩
      apply Subtype.ext
      exact redGraphOfGraphIso_apply_sep G ⟨x, hlt⟩
  have hS_pre := redGraph_sep_isVertexIntegritySeparator (k := k) (paddedEdgesOfGraph G)
  have h := isVertexIntegritySeparator_map_iso hS_pre eIso
  rwa [hS_img] at h

end Papers.arxiv_2109_10333
