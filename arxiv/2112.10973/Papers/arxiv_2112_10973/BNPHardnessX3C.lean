module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import Papers.arxiv_2112_10973.BNPProblem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 11 (`main.tex:688-717`): NP-Hardness of `BNP` with `max_{v ∈ V} d(v, L) = 2`

Formalizes the first half of Theorem `thm:hardness-bnp` (`main.tex:669-717`) of *Minimizing
Congestion for Balanced Dominators* (`arXiv:2112.10973`) unconditionally under standard Lean
axioms:

1. Proves the equal-piece Cauchy–Schwarz characterization `pieceSquareSum_le_mul_sq_iff`.
2. Implements the polynomial-time reduction `x3cToBNP` from `Cslib.Complexity.ThreeExactCover` to
   `BNPMaxDistEqTwo` (always producing graphs with `maxDistToLandmarks = 2`).
3. Proves `BNPMaxDistEqTwo_npHard`, `BNPMaxDistLeTwo_npHard`, and `BNP_npHard` from
   `Cslib.Complexity.ThreeExactCover_npHard`.
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fixed Distance-2 YES/NO Instances -/

/-- Path graph `0 - 1 - 2` used for fixed `maxDist = 2` boundary instances. -/
private def distTwoPath : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

/-- Fixed YES-instance of `BNPMaxDistEqTwo` (`P₃`, landmark `0`, bound `9`). -/
private def bnpYesDistTwo : BNPInstance := ⟨distTwoPath, [0], 9⟩

/-- Fixed NO-instance of `BNPMaxDistEqTwo` (`P₃`, landmark `0`, bound `0`). -/
private def bnpNoDistTwo : BNPInstance := ⟨distTwoPath, [0], 0⟩

private theorem distTwoPath_adj_01 :
    distTwoPath.induced.Adj ⟨0, by simp [distTwoPath]⟩ ⟨1, by simp [distTwoPath]⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  exact ⟨by decide, Or.inl (by simp [distTwoPath])⟩

private theorem distTwoPath_adj_12 :
    distTwoPath.induced.Adj ⟨1, by simp [distTwoPath]⟩ ⟨2, by simp [distTwoPath]⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  exact ⟨by decide, Or.inl (by simp [distTwoPath])⟩

private theorem distTwoPath_not_adj_02 :
    ¬ distTwoPath.induced.Adj ⟨0, by simp [distTwoPath]⟩ ⟨2, by simp [distTwoPath]⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp [distTwoPath]

private theorem distTwoPath_landmark_and_maxDist (B : ℕ) :
    let x : BNPInstance := ⟨distTwoPath, [0], B⟩
    IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) ∧
      maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) = 2 := by
  classical
  intro x
  let v0 : {v // v ∈ x.graph.vertices} := ⟨0, by simp [x, distTwoPath]⟩
  let v1 : {v // v ∈ x.graph.vertices} := ⟨1, by simp [x, distTwoPath]⟩
  let v2 : {v // v ∈ x.graph.vertices} := ⟨2, by simp [x, distTwoPath]⟩
  have hv0L : v0 ∈ bnpLandmarkFinset x := by rw [mem_bnpLandmarkFinset]; simp [x, v0]
  have hL_eq : bnpLandmarkFinset x = {v0} := by
    ext ⟨v, hv⟩
    rw [mem_bnpLandmarkFinset]
    simp [x, v0, Subtype.ext_iff]
  have ha01 : x.graph.induced.Adj v0 v1 := distTwoPath_adj_01
  have ha12 : x.graph.induced.Adj v1 v2 := distTwoPath_adj_12
  have hL : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) := by
    rw [isLandmarkSet_iff]
    intro ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [x, distTwoPath] using hv
    rcases hv' with rfl | rfl | rfl
    · exact ⟨v0, hv0L, SimpleGraph.Reachable.refl _⟩
    · exact ⟨v0, hv0L, ha01.symm.reachable⟩
    · exact ⟨v0, hv0L, ha12.symm.reachable.trans ha01.symm.reachable⟩
  have hle2 : maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) ≤ 2 := by
    rw [maxDistToLandmarks_le_iff_isRDominatingSet hL 2, isRDominatingSet_iff]
    intro ⟨v, hv⟩
    refine ⟨v0, hv0L, ?_⟩
    rw [mem_closedBall]
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [x, distTwoPath] using hv
    rcases hv' with rfl | rfl | rfl
    · simp [v0]
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr ha01.symm).le.trans (by norm_num)
    · let hwalk : x.graph.induced.Walk v2 v0 :=
        SimpleGraph.Walk.cons ha12.symm (SimpleGraph.Walk.cons ha01.symm SimpleGraph.Walk.nil)
      exact (SimpleGraph.edist_le hwalk).trans (by simp [hwalk])
  have hge2 : 2 ≤ maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) := by
    have h2 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v2 ≤
        maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) :=
      natDistToLandmarks_le_maxDist _ _ v2
    have hne0 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v2 ≠ 0 := by
      intro h0
      have hv2L : v2 ∈ bnpLandmarkFinset x := (natDistToLandmarks_eq_zero_iff hL).mp h0
      rw [mem_bnpLandmarkFinset] at hv2L
      simp [x, v2] at hv2L
    have hne1 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v2 ≠ 1 := by
      intro h1
      have hed : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v2 = 1 := by
        rw [← coe_natDistToLandmarks hL v2, h1]; rfl
      obtain ⟨u, hu, hueq⟩ := exists_mem_distToLandmarks_eq ⟨v0, hv0L⟩ v2
      rw [hL_eq, Finset.mem_singleton] at hu
      subst hu; rw [hed] at hueq
      exact distTwoPath_not_adj_02 (SimpleGraph.edist_eq_one_iff_adj.mp hueq).symm
    omega
  exact ⟨hL, le_antisymm hle2 hge2⟩

private theorem bnpYesDistTwo_mem : bnpYesDistTwo ∈ BNP := by
  classical
  have hL : IsLandmarkSet bnpYesDistTwo.graph.induced (bnpLandmarkFinset bnpYesDistTwo) :=
    (distTwoPath_landmark_and_maxDist 9).1
  obtain ⟨assign, hpart⟩ := exists_isNeighborhoodPartition hL
  let v0 : {v // v ∈ bnpYesDistTwo.graph.vertices} := ⟨0, by simp [bnpYesDistTwo, distTwoPath]⟩
  have hv0L : v0 ∈ bnpLandmarkFinset bnpYesDistTwo := by
    rw [mem_bnpLandmarkFinset]; simp [bnpYesDistTwo, v0]
  have hL_eq : bnpLandmarkFinset bnpYesDistTwo = {v0} := by
    ext ⟨v, hv⟩
    rw [mem_bnpLandmarkFinset, Finset.mem_singleton]
    simp only [bnpYesDistTwo, List.mem_singleton, v0]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [mem_BNP_iff]
  refine ⟨by simp [bnpYesDistTwo, distTwoPath], by simp [bnpYesDistTwo, distTwoPath], ⟨v0, hv0L⟩,
    hL, assign, hpart, ?_⟩
  rw [pieceSquareSum_eq_sum, hL_eq, Finset.sum_singleton]
  have hcard : (piece assign v0).card ≤ 3 := by
    have hV : Fintype.card {v // v ∈ bnpYesDistTwo.graph.vertices} = 3 := by
      rw [Graph.card_vertexSubtype]; decide
    exact (Finset.card_le_univ _).trans (by simpa using hV.le)
  have hsq : (piece assign v0).card ^ 2 ≤ 9 := by nlinarith
  exact hsq

private theorem bnpNoDistTwo_notMem : bnpNoDistTwo ∉ BNP := by
  classical
  intro hmem
  obtain ⟨_, _, ⟨u, hu⟩, _, assign, hvalid, hsq⟩ := mem_BNP_iff.mp hmem
  have hpos : 1 ≤ (piece assign u).card :=
    Finset.card_pos.mpr ⟨u, mem_piece.mpr (hvalid.assign_self hu)⟩
  have hle :
      (piece assign u).card ^ 2 ≤ pieceSquareSum (bnpLandmarkFinset bnpNoDistTwo) assign := by
    rw [pieceSquareSum_eq_sum]
    exact Finset.single_le_sum (f := fun w ↦ (piece assign w).card ^ 2)
      (fun _ _ ↦ Nat.zero_le _) hu
  have h0 : pieceSquareSum (bnpLandmarkFinset bnpNoDistTwo) assign ≤ 0 := hsq
  nlinarith

/-! ### Polynomial-Time Reduction `x3cToBNP` (`main.tex:688-717`) -/

/-- Executable check that a list of natural numbers is a 3-element set
(length 3, pairwise distinct). -/
private def isTripleBool (S : List ℕ) : Bool :=
  (S.length == 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

private theorem isTripleBool_iff (S : List ℕ) :
    isTripleBool S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  all_goals simp [isTripleBool, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

/-- Deduplicated ground universe `X` of a `ThreeExactCover` instance `C`. -/
private def x3cUniv (C : List (List ℕ)) : List ℕ :=
  (Graph.mk C.flatten []).distinctVertices

private theorem mem_x3cUniv (C : List (List ℕ)) (a : ℕ) :
    a ∈ x3cUniv C ↔ a ∈ C.flatten :=
  Graph.mem_distinctVertices

private theorem nodup_x3cUniv (C : List (List ℕ)) : (x3cUniv C).Nodup :=
  Graph.nodup_distinctVertices _

/-- Executable syntactic validity check for non-empty `ThreeExactCover` instances. -/
private def x3cValidBool (C : List (List ℕ)) : Bool :=
  let X := x3cUniv C
  let n := C.length
  let mX := X.length
  !C.isEmpty && C.all isTripleBool && (mX % 3 == 0) && decide (mX / 3 ≤ n) && decide (0 < mX)

/-- The `5n`-vertex graph constructed in Lemma 11 (`main.tex:695-702`) for a valid non-empty
3-Exact Cover instance `C` with `n = |C|` and `3q = |X|`. -/
private def x3cGraph (C : List (List ℕ)) : Graph :=
  let X := x3cUniv C
  let n := C.length
  let mX := X.length
  let q := mX / 3
  let verts := List.range (5 * n)
  let e1 := (List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ (i, n + j)
  let e2 := (List.range n).flatMap fun j ↦
    ((List.range mX).filter fun t ↦ decide (X.getD t 0 ∈ C.getD j [])).map fun t ↦
      (n + j, 2 * n + t)
  let e3 := (List.range (n - q)).flatMap fun k ↦
    (List.range 3).map fun s ↦ (q + k, 2 * n + 3 * q + 3 * k + s)
  ⟨verts, e1 ++ e2 ++ e3⟩

/-- **Polynomial-time reduction from `ThreeExactCover` to `BNPMaxDistEqTwo`**
(Lemma 11, `main.tex:688-717`). -/
def x3cToBNP (C : List (List ℕ)) : BNPInstance :=
  if C.isEmpty then
    bnpYesDistTwo
  else if x3cValidBool C then
    ⟨x3cGraph C, List.range C.length, 25 * C.length⟩
  else
    bnpNoDistTwo

/-! #### Structural Adjacency, Distances, and Correctness of `x3cToBNP` -/

private theorem x3cGraph_adj_iff (C : List (List ℕ))
    (hmod : (x3cUniv C).length % 3 = 0) (hqn : (x3cUniv C).length / 3 ≤ C.length)
    {u v : ℕ} (hu : u < 5 * C.length) (hv : v < 5 * C.length) :
    let n := C.length
    let q := (x3cUniv C).length / 3
    (x3cGraph C).toSimpleGraph.Adj u v ↔
      (u < n ∧ n ≤ v ∧ v < 2 * n) ∨ (v < n ∧ n ≤ u ∧ u < 2 * n) ∨
      (n ≤ u ∧ u < 2 * n ∧ 2 * n ≤ v ∧ v < 2 * n + 3 * q ∧
        (x3cUniv C).getD (v - 2 * n) 0 ∈ C.getD (u - n) []) ∨
      (n ≤ v ∧ v < 2 * n ∧ 2 * n ≤ u ∧ u < 2 * n + 3 * q ∧
        (x3cUniv C).getD (u - 2 * n) 0 ∈ C.getD (v - n) []) ∨
      (q ≤ u ∧ u < n ∧ 2 * n + 3 * q ≤ v ∧ (v - (2 * n + 3 * q)) / 3 = u - q) ∨
      (q ≤ v ∧ v < n ∧ 2 * n + 3 * q ≤ u ∧ (u - (2 * n + 3 * q)) / 3 = v - q) := by
  intro n q
  have hmX : (x3cUniv C).length = 3 * q := by omega
  have hmem_edges : ∀ a b : ℕ, a < 5 * n → b < 5 * n →
      ((a, b) ∈ (x3cGraph C).edges ↔
        (a < n ∧ n ≤ b ∧ b < 2 * n) ∨
        (n ≤ a ∧ a < 2 * n ∧ 2 * n ≤ b ∧ b < 2 * n + 3 * q ∧
          (x3cUniv C).getD (b - 2 * n) 0 ∈ C.getD (a - n) []) ∨
        (q ≤ a ∧ a < n ∧ 2 * n + 3 * q ≤ b ∧ (b - (2 * n + 3 * q)) / 3 = a - q)) := by
    intro a b ha hb
    simp only [x3cGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ((⟨i, hi, j, hj, rfl, rfl⟩ | ⟨j, hj, t, ⟨ht, hmem⟩, rfl, rfl⟩) |
        ⟨k, hk, s, hs, rfl, rfl⟩)
      · exact Or.inl ⟨hi, by omega, by omega⟩
      · refine Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, ?_⟩)
        have h1 : 2 * C.length + t - 2 * n = t := by dsimp [n]; omega
        have h2 : C.length + j - n = j := by dsimp [n]; omega
        rw [h1, h2]; exact hmem
      · refine Or.inr (Or.inr ⟨by omega, by omega, by omega, ?_⟩)
        have hsub : 2 * C.length + 3 * ((x3cUniv C).length / 3) + 3 * k + s -
            (2 * n + 3 * q) = 3 * k + s := by dsimp [n, q]; omega
        rw [hsub]; dsimp [q]; omega
    · rintro (⟨ha1, hb1, hb2⟩ | ⟨ha1, ha2, hb1, hb2, hmem⟩ | ⟨ha1, ha2, hb1, hdiv⟩)
      · exact Or.inl (Or.inl ⟨a, ha1, b - n, by omega, rfl, by omega⟩)
      · refine Or.inl (Or.inr ⟨a - n, by omega, b - 2 * n, ⟨by omega, hmem⟩, by omega, by omega⟩)
      · refine Or.inr ⟨a - q, by omega, (b - (2 * n + 3 * q)) % 3, by omega, by omega, by omega⟩
  rw [Graph.toSimpleGraph_adj, hmem_edges u v hu hv, hmem_edges v u hv hu]
  constructor
  · rintro ⟨_, (h | h | h) | (h | h | h)⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨by omega, Or.inl (Or.inl h)⟩
    · exact ⟨by omega, Or.inr (Or.inl h)⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inl h))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr h))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr h))⟩

private theorem x3cGraph_dists (C : List (List ℕ)) (hval : x3cValidBool C = true) :
    let x : BNPInstance := ⟨x3cGraph C, List.range C.length, 25 * C.length⟩
    let n := C.length
    let q := (x3cUniv C).length / 3
    IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) ∧
      maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) = 2 ∧
      (∀ v : {u // u ∈ x.graph.vertices},
        (v.1 < n → natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 0) ∧
        (n ≤ v.1 ∧ v.1 < 2 * n →
          natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) ∧
        (2 * n ≤ v.1 ∧ v.1 < 2 * n + 3 * q →
          natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 2) ∧
        (2 * n + 3 * q ≤ v.1 →
          natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1)) := by
  classical
  intro x n q
  simp only [x3cValidBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  obtain ⟨⟨⟨⟨hneC, hallT⟩, hmod⟩, hqn⟩, hmXpos⟩ := hval
  have hmX : (x3cUniv C).length = 3 * q := by omega
  have hqpos : 0 < q := by omega
  have hnpos : 0 < n := by omega
  have hmemV : ∀ u, u ∈ x.graph.vertices ↔ u < 5 * n := fun u ↦ by
    simp [x, x3cGraph, n]
  let l0 : {u // u ∈ x.graph.vertices} := ⟨0, (hmemV 0).mpr (by omega)⟩
  have hmemL : ∀ v : {u // u ∈ x.graph.vertices}, v ∈ bnpLandmarkFinset x ↔ v.1 < n := by
    intro v; rw [mem_bnpLandmarkFinset]; simp [x, n]
  have hl0L : l0 ∈ bnpLandmarkFinset x := (hmemL l0).mpr hnpos
  have hadj_iff : ∀ u v : {w // w ∈ x.graph.vertices},
      x.graph.induced.Adj u v ↔
        (u.1 < n ∧ n ≤ v.1 ∧ v.1 < 2 * n) ∨ (v.1 < n ∧ n ≤ u.1 ∧ u.1 < 2 * n) ∨
        (n ≤ u.1 ∧ u.1 < 2 * n ∧ 2 * n ≤ v.1 ∧ v.1 < 2 * n + 3 * q ∧
          (x3cUniv C).getD (v.1 - 2 * n) 0 ∈ C.getD (u.1 - n) []) ∨
        (n ≤ v.1 ∧ v.1 < 2 * n ∧ 2 * n ≤ u.1 ∧ u.1 < 2 * n + 3 * q ∧
          (x3cUniv C).getD (u.1 - 2 * n) 0 ∈ C.getD (v.1 - n) []) ∨
        (q ≤ u.1 ∧ u.1 < n ∧ 2 * n + 3 * q ≤ v.1 ∧ (v.1 - (2 * n + 3 * q)) / 3 = u.1 - q) ∨
        (q ≤ v.1 ∧ v.1 < n ∧ 2 * n + 3 * q ≤ u.1 ∧ (u.1 - (2 * n + 3 * q)) / 3 = v.1 - q) :=
    fun u v ↦ by
      rw [Graph.induced_adj]
      exact x3cGraph_adj_iff C hmod hqn ((hmemV u.1).mp u.2) ((hmemV v.1).mp v.2)
  have hL : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) := by
    rw [isLandmarkSet_iff]
    intro v
    have hvlt : v.1 < 5 * n := (hmemV v.1).mp v.2
    by_cases h1 : v.1 < n
    · exact ⟨v, (hmemL v).mpr h1, SimpleGraph.Reachable.refl v⟩
    · by_cases h2 : v.1 < 2 * n
      · refine ⟨l0, hl0L, ((hadj_iff l0 v).mpr (Or.inl ⟨hnpos, by omega, h2⟩)).symm.reachable⟩
      · by_cases h3 : v.1 < 2 * n + 3 * q
        · have ht : v.1 - 2 * n < (x3cUniv C).length := by omega
          have hxmem : (x3cUniv C).getD (v.1 - 2 * n) 0 ∈ C.flatten := by
            rw [List.getD_eq_getElem _ _ ht]
            exact (mem_x3cUniv C _).mp (List.getElem_mem ht)
          obtain ⟨S, hSC, hxS⟩ := List.mem_flatten.mp hxmem
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hSC
          let cj : {u // u ∈ x.graph.vertices} := ⟨n + j, (hmemV _).mpr (by omega)⟩
          have hadj1 : x.graph.induced.Adj l0 cj :=
            (hadj_iff l0 cj).mpr (Or.inl ⟨hnpos, by dsimp [cj]; omega, by dsimp [cj]; omega⟩)
          have hadj2 : x.graph.induced.Adj cj v := by
            refine (hadj_iff cj v).mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp [cj]; omega,
              by dsimp [cj]; omega, by omega, h3, ?_⟩)))
            dsimp [cj]
            have hsub : n + j - n = j := by omega
            rw [hsub, List.getD_eq_getElem C [] hj]
            exact hxS
          exact ⟨l0, hl0L, hadj2.symm.reachable.trans hadj1.symm.reachable⟩
        · let lk : {u // u ∈ x.graph.vertices} :=
            ⟨q + (v.1 - (2 * n + 3 * q)) / 3, (hmemV _).mpr (by omega)⟩
          have hlkL : lk ∈ bnpLandmarkFinset x := (hmemL lk).mpr (by dsimp [lk]; omega)
          have hadj : x.graph.induced.Adj lk v :=
            (hadj_iff lk v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by dsimp [lk]; omega, by dsimp [lk]; omega, by omega, by dsimp [lk]; omega⟩)))))
          exact ⟨lk, hlkL, hadj.symm.reachable⟩
  have hdists : ∀ v : {u // u ∈ x.graph.vertices},
      (v.1 < n → natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 0) ∧
      (n ≤ v.1 ∧ v.1 < 2 * n →
        natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) ∧
      (2 * n ≤ v.1 ∧ v.1 < 2 * n + 3 * q →
        natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 2) ∧
      (2 * n + 3 * q ≤ v.1 →
        natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) := by
    intro v
    have hvlt : v.1 < 5 * n := (hmemV v.1).mp v.2
    refine ⟨fun h1 ↦ (natDistToLandmarks_eq_zero_iff hL).mpr ((hmemL v).mpr h1), ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hne0 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≠ 0 := by
        intro h0; have := (hmemL v).mp ((natDistToLandmarks_eq_zero_iff hL).mp h0); omega
      have hle1 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 1 := by
        have hadj0 : x.graph.induced.Adj v l0 :=
          ((hadj_iff l0 v).mpr (Or.inl ⟨hnpos, h1, h2⟩)).symm
        have hed : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 1 :=
          (distToLandmarks_le_edist hl0L).trans (SimpleGraph.edist_eq_one_iff_adj.mpr hadj0).le
        rw [← coe_natDistToLandmarks hL v] at hed; exact_mod_cast hed
      omega
    · rintro ⟨h1, h2⟩
      have hne0 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≠ 0 := by
        intro h0; have := (hmemL v).mp ((natDistToLandmarks_eq_zero_iff hL).mp h0); omega
      have hne1 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≠ 1 := by
        intro hd1
        obtain ⟨u, huL, hueq⟩ := exists_mem_distToLandmarks_eq ⟨l0, hl0L⟩ v
        have hed : x.graph.induced.edist v u = 1 := by
          rw [hueq, ← coe_natDistToLandmarks hL v, hd1]; rfl
        have hadj := SimpleGraph.edist_eq_one_iff_adj.mp hed
        have hu_lt : u.1 < n := (hmemL u).mp huL
        rw [hadj_iff] at hadj; omega
      have hle2 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 2 := by
        have ht : v.1 - 2 * n < (x3cUniv C).length := by omega
        have hxmem : (x3cUniv C).getD (v.1 - 2 * n) 0 ∈ C.flatten := by
          rw [List.getD_eq_getElem _ _ ht]
          exact (mem_x3cUniv C _).mp (List.getElem_mem ht)
        obtain ⟨S, hSC, hxS⟩ := List.mem_flatten.mp hxmem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hSC
        let cj : {u // u ∈ x.graph.vertices} := ⟨n + j, (hmemV _).mpr (by omega)⟩
        have hadj1 : x.graph.induced.Adj l0 cj :=
          (hadj_iff l0 cj).mpr (Or.inl ⟨hnpos, by dsimp [cj]; omega, by dsimp [cj]; omega⟩)
        have hadj2 : x.graph.induced.Adj cj v := by
          refine (hadj_iff cj v).mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp [cj]; omega,
            by dsimp [cj]; omega, h1, h2, ?_⟩)))
          dsimp [cj]
          have hsub : n + j - n = j := by omega
          rw [hsub, List.getD_eq_getElem C [] hj]; exact hxS
        let hwalk : x.graph.induced.Walk v l0 :=
          SimpleGraph.Walk.cons hadj2.symm (SimpleGraph.Walk.cons hadj1.symm SimpleGraph.Walk.nil)
        have hed : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 2 :=
          (distToLandmarks_le_edist hl0L).trans ((SimpleGraph.edist_le hwalk).trans
            (by simp [hwalk]))
        rw [← coe_natDistToLandmarks hL v] at hed; exact_mod_cast hed
      omega
    · intro h1
      have hne0 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≠ 0 := by
        intro h0; have := (hmemL v).mp ((natDistToLandmarks_eq_zero_iff hL).mp h0); omega
      let lk : {u // u ∈ x.graph.vertices} :=
        ⟨q + (v.1 - (2 * n + 3 * q)) / 3, (hmemV _).mpr (by omega)⟩
      have hlkL : lk ∈ bnpLandmarkFinset x := (hmemL lk).mpr (by dsimp [lk]; omega)
      have hadj : x.graph.induced.Adj v lk :=
        ((hadj_iff lk v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by dsimp [lk]; omega, by dsimp [lk]; omega, h1, by dsimp [lk]; omega⟩)))))).symm
      have hle1 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 1 := by
        have hed : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 1 :=
          (distToLandmarks_le_edist hlkL).trans (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
        rw [← coe_natDistToLandmarks hL v] at hed; exact_mod_cast hed
      omega
  have hmax_le : maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) ≤ 2 := by
    rw [maxDistToLandmarks_le_iff_isRDominatingSet hL 2, isRDominatingSet_iff]
    intro v
    obtain ⟨u, hu, hueq⟩ := exists_mem_distToLandmarks_eq ⟨l0, hl0L⟩ v
    refine ⟨u, hu, ?_⟩
    rw [mem_closedBall, hueq, ← coe_natDistToLandmarks hL v]
    have hvlt : v.1 < 5 * n := (hmemV v.1).mp v.2
    have hdv : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 2 := by
      by_cases h1 : v.1 < n
      · rw [(hdists v).1 h1]; omega
      · by_cases h2 : v.1 < 2 * n
        · rw [(hdists v).2.1 ⟨by omega, h2⟩]; omega
        · by_cases h3 : v.1 < 2 * n + 3 * q
          · rw [(hdists v).2.2.1 ⟨by omega, h3⟩]
          · rw [(hdists v).2.2.2 (by omega)]; omega
    exact_mod_cast hdv
  have hmax_ge : 2 ≤ maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) := by
    let e0 : {u // u ∈ x.graph.vertices} := ⟨2 * n, (hmemV _).mpr (by omega)⟩
    have he0 := (hdists e0).2.2.1 ⟨le_rfl, by dsimp [e0]; omega⟩
    rw [← he0]
    exact natDistToLandmarks_le_maxDist _ _ e0
  exact ⟨hL, le_antisymm hmax_le hmax_ge, hdists⟩

/-- `x3cToBNP` always produces an instance with `maxDistToLandmarks = 2`. -/
theorem x3cToBNP_maxDist (C : List (List ℕ)) :
    maxDistToLandmarks (x3cToBNP C).graph.induced (bnpLandmarkFinset (x3cToBNP C)) = 2 := by
  by_cases h1 : C.isEmpty = true
  · have hEq : x3cToBNP C = bnpYesDistTwo := by simp [x3cToBNP, h1]
    rw [hEq]; exact (distTwoPath_landmark_and_maxDist 9).2
  · by_cases h2 : x3cValidBool C = true
    · have hEq : x3cToBNP C = ⟨x3cGraph C, List.range C.length, 25 * C.length⟩ := by
        simp [x3cToBNP, h1, h2]
      rw [hEq]; exact (x3cGraph_dists C h2).2.1
    · have hEq : x3cToBNP C = bnpNoDistTwo := by simp [x3cToBNP, h1, h2]
      rw [hEq]; exact (distTwoPath_landmark_and_maxDist 0).2

/-- **Correctness of `x3cToBNP`** (Lemma 11, `main.tex:688-717`):
`x3cToBNP C ∈ BNP ↔ C ∈ ThreeExactCover`. -/
theorem x3cToBNP_mem_iff (C : List (List ℕ)) :
    x3cToBNP C ∈ BNP ↔ C ∈ ThreeExactCover := by
  classical
  by_cases hemp : C.isEmpty = true
  · have hCnil : C = [] := List.isEmpty_iff.mp hemp
    subst hCnil
    simp only [x3cToBNP, List.isEmpty_nil, ↓reduceIte]
    refine ⟨fun _ ↦ ⟨(fun _ h ↦ by cases h), ∅, (fun _ h ↦ by cases h),
      (fun _ h ↦ by simp at h)⟩, fun _ ↦ bnpYesDistTwo_mem⟩
  · have hneC : C ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)
    by_cases hval : x3cValidBool C = true
    · simp only [x3cToBNP, hemp, Bool.false_eq_true, ↓reduceIte, hval]
      set x : BNPInstance := ⟨x3cGraph C, List.range C.length, 25 * C.length⟩
      set n := C.length
      set q := (x3cUniv C).length / 3
      have hval' := hval
      simp only [x3cValidBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hval'
      obtain ⟨⟨⟨⟨_, hallT⟩, hmod⟩, hqn⟩, hmXpos⟩ := hval'
      have hall3 : ∀ S ∈ C, S.length = 3 ∧ S.Nodup := fun S hS ↦
        (isTripleBool_iff S).mp (hallT S hS)
      have hmX : (x3cUniv C).length = 3 * q := by omega
      have hqpos : 0 < q := by omega
      have hnpos : 0 < n := by omega
      obtain ⟨hL, _, hdists⟩ := x3cGraph_dists C hval
      have hmemV : ∀ u, u ∈ x.graph.vertices ↔ u < 5 * n := fun u ↦ by simp [x, x3cGraph, n]
      have hmemL : ∀ v : {u // u ∈ x.graph.vertices}, v ∈ bnpLandmarkFinset x ↔ v.1 < n :=
        fun v ↦ by rw [mem_bnpLandmarkFinset]; simp [x, n]
      have hcardV : Fintype.card {u // u ∈ x.graph.vertices} = 5 * n := by
        rw [Graph.card_vertexSubtype]
        simp [x, x3cGraph, n, List.toFinset_card_of_nodup List.nodup_range]
      have hcardL : (bnpLandmarkFinset x).card = n := by
        have hEq : bnpLandmarkFinset x = (Finset.range n).attach.image
            fun i ↦ ⟨i.1, (hmemV i.1).mpr (by have := Finset.mem_range.mp i.2; omega)⟩ := by
          ext ⟨u, hu⟩
          rw [mem_bnpLandmarkFinset]
          simp only [x, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range,
            List.mem_range, true_and, Subtype.mk.injEq]
          exact ⟨fun h ↦ ⟨u, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩
        have hinj : Function.Injective (fun i : {k // k ∈ Finset.range n} ↦
            (⟨i.1, (hmemV i.1).mpr (by have := Finset.mem_range.mp i.2; omega)⟩ :
              {u // u ∈ x.graph.vertices})) :=
          fun _ _ h ↦ Subtype.ext (congrArg (fun p : {u // u ∈ x.graph.vertices} ↦ p.1) h)
        rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
      have hadj_iff : ∀ u v : {w // w ∈ x.graph.vertices},
          x.graph.induced.Adj u v ↔
            (u.1 < n ∧ n ≤ v.1 ∧ v.1 < 2 * n) ∨ (v.1 < n ∧ n ≤ u.1 ∧ u.1 < 2 * n) ∨
            (n ≤ u.1 ∧ u.1 < 2 * n ∧ 2 * n ≤ v.1 ∧ v.1 < 2 * n + 3 * q ∧
              (x3cUniv C).getD (v.1 - 2 * n) 0 ∈ C.getD (u.1 - n) []) ∨
            (n ≤ v.1 ∧ v.1 < 2 * n ∧ 2 * n ≤ u.1 ∧ u.1 < 2 * n + 3 * q ∧
              (x3cUniv C).getD (u.1 - 2 * n) 0 ∈ C.getD (v.1 - n) []) ∨
            (q ≤ u.1 ∧ u.1 < n ∧ 2 * n + 3 * q ≤ v.1 ∧ (v.1 - (2 * n + 3 * q)) / 3 = u.1 - q) ∨
            (q ≤ v.1 ∧ v.1 < n ∧ 2 * n + 3 * q ≤ u.1 ∧ (u.1 - (2 * n + 3 * q)) / 3 = v.1 - q) :=
        fun u v ↦ by
          rw [Graph.induced_adj]
          exact x3cGraph_adj_iff C hmod hqn ((hmemV u.1).mp u.2) ((hmemV v.1).mp v.2)
      -- Each triple `C[j]` contains exactly 3 element indices `t < 3q`.
      have hcard_elem_of_set : ∀ j < n,
          ((Finset.range (3 * q)).filter fun t ↦
            (x3cUniv C).getD t 0 ∈ C.getD j []).card = 3 := by
        intro j hj
        have hSj : C[j] ∈ C := List.getElem_mem hj
        obtain ⟨hlen3, hnd3⟩ := hall3 C[j] hSj
        have hbij : ((Finset.range (3 * q)).filter fun t ↦
            (x3cUniv C).getD t 0 ∈ C.getD j []).image (fun t ↦ (x3cUniv C).getD t 0) =
            C[j].toFinset := by
          ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
          constructor
          · rintro ⟨t, ⟨_, hmem⟩, rfl⟩
            rwa [List.getD_eq_getElem C [] hj] at hmem
          · intro ha
            have hflat : a ∈ C.flatten := List.mem_flatten.mpr ⟨C[j], hSj, ha⟩
            have hmemX : a ∈ x3cUniv C := (mem_x3cUniv C a).mpr hflat
            obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmemX
            refine ⟨t, ⟨by omega, ?_⟩, List.getD_eq_getElem (x3cUniv C) 0 ht⟩
            rw [List.getD_eq_getElem (x3cUniv C) 0 ht, List.getD_eq_getElem C [] hj]
            exact ha
        have hinj : Set.InjOn (fun t ↦ (x3cUniv C).getD t 0)
            (((Finset.range (3 * q)).filter fun t ↦
              (x3cUniv C).getD t 0 ∈ C.getD j []) : Set ℕ) := by
          intro t1 ht1 t2 ht2 heq
          have ht1' : t1 < (x3cUniv C).length := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1; omega
          have ht2' : t2 < (x3cUniv C).length := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1; omega
          dsimp only at heq
          rw [List.getD_eq_getElem _ _ ht1', List.getD_eq_getElem _ _ ht2'] at heq
          exact (List.Nodup.getElem_inj_iff (nodup_x3cUniv C)).mp heq
        rw [← Finset.card_image_of_injOn hinj, hbij, List.toFinset_card_of_nodup hnd3, hlen3]
      constructor
      · -- Backward: `x ∈ BNP → C ∈ ThreeExactCover`.
        intro hxBNP
        obtain ⟨_, _, _, _, assign, hpart, hsq⟩ := mem_BNP_iff.mp hxBNP
        have hEq5 : ∀ u ∈ bnpLandmarkFinset x, (piece assign u).card = 5 :=
          (pieceSquareSum_le_mul_sq_iff hpart.assign_mem (c := 5)
            (by rw [hcardV, hcardL]; omega)).mp (by
              have h25 : 25 * n = n * 5 ^ 2 := by ring
              simpa [x, hcardL, n, h25] using hsq)
        have hkern := (isNeighborhoodPartition_iff_kernelInNeighbor hL).mp hpart
        -- Helper: every leaf of `q + k` is assigned to `q + k`.
        have hleaf_assign : ∀ (k : ℕ) (hk : k < n - q) (s : ℕ) (hs : s < 3),
            (assign ⟨2 * n + 3 * q + 3 * k + s, (hmemV _).mpr (by omega)⟩).1 = q + k := by
          intro k hk s hs
          let lv : {u // u ∈ x.graph.vertices} :=
            ⟨2 * n + 3 * q + 3 * k + s, (hmemV _).mpr (by omega)⟩
          have hlv_notL : lv ∉ bnpLandmarkFinset x := by rw [hmemL]; dsimp [lv]; omega
          obtain ⟨w, hkw, hw_eq⟩ := hkern.2.2 lv hlv_notL
          have hw0 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) w = 0 := by
            have h1 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) w + 1 =
                natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) lv :=
              neighborhoodKernelAdj_natDist hL hkw
            have h2 : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) lv = 1 :=
              (hdists lv).2.2.2 (by dsimp [lv, n, q]; omega)
            omega
          have hwL : w ∈ bnpLandmarkFinset x := (natDistToLandmarks_eq_zero_iff hL).mp hw0
          have hwadj := (hadj_iff w lv).mp (neighborhoodKernelAdj_iff.mp hkw).1
          have hw_val : w.1 = q + k := by
            have hw_lt : w.1 < n := (hmemL w).mp hwL
            dsimp [lv] at hwadj
            have hsub : 2 * n + 3 * q + 3 * k + s - (2 * n + 3 * q) = 3 * k + s := by omega
            omega
          rw [← hw_eq, hpart.assign_self hwL, hw_val]
        -- Helper: for any element vertex `2n + t`, its kernel in-neighbor is a set vertex `n + j`
        -- with `X[t] ∈ C[j]` in the same piece!
        have helem_parent : ∀ (t : ℕ) (ht : t < 3 * q),
            ∃ (j : ℕ) (_ : j < n), (x3cUniv C).getD t 0 ∈ C.getD j [] ∧
              assign ⟨n + j, (hmemV _).mpr (by omega)⟩ =
                assign ⟨2 * n + t, (hmemV _).mpr (by omega)⟩ := by
          intro t ht
          let ev : {u // u ∈ x.graph.vertices} := ⟨2 * n + t, (hmemV _).mpr (by omega)⟩
          have hev_notL : ev ∉ bnpLandmarkFinset x := by rw [hmemL]; dsimp [ev]; omega
          obtain ⟨w, hkw, hw_eq⟩ := hkern.2.2 ev hev_notL
          have hwadj := (hadj_iff w ev).mp (neighborhoodKernelAdj_iff.mp hkw).1
          have hw_band : n ≤ w.1 ∧ w.1 < 2 * n ∧
              (x3cUniv C).getD t 0 ∈ C.getD (w.1 - n) [] := by
            dsimp [ev] at hwadj
            rcases hwadj with h | h | ⟨h1, h2, _, _, hm⟩ | h | h | h
            · omega
            · omega
            · exact ⟨h1, h2, by simpa [Nat.add_sub_cancel_left] using hm⟩
            · omega
            · omega
            · omega
          have hw1 : n ≤ w.1 := hw_band.1
          have hw2 : w.1 < 2 * n := hw_band.2.1
          refine ⟨w.1 - n, by omega, hw_band.2.2, ?_⟩
          have hw_eq' : (⟨n + (w.1 - n), (hmemV _).mpr (by omega)⟩ :
              {u // u ∈ x.graph.vertices}) = w := Subtype.ext (by dsimp; omega)
          rw [hw_eq', hw_eq]
        -- Define per-landmark counts of set vertices `sCnt i` and element vertices `eCnt i`.
        let setOf (i : ℕ) : Finset ℕ := (Finset.range n).filter fun j ↦
          ∃ hj : n + j ∈ x.graph.vertices, (assign ⟨n + j, hj⟩).1 = i
        let elemOf (i : ℕ) : Finset ℕ := (Finset.range (3 * q)).filter fun t ↦
          ∃ ht : 2 * n + t ∈ x.graph.vertices, (assign ⟨2 * n + t, ht⟩).1 = i
        -- Every landmark `i < n` satisfies the bound via disjoint subsets of `piece assign ⟨i, _⟩`.
        have hpiece_decomp : ∀ (i : ℕ) (hi : i < n),
            1 + (if q ≤ i then 3 else 0) + (setOf i).card + (elemOf i).card ≤ 5 := by
          intro i hi
          let ui : {u // u ∈ x.graph.vertices} := ⟨i, (hmemV i).mpr (by omega)⟩
          have huiL : ui ∈ bnpLandmarkFinset x := (hmemL ui).mpr hi
          let P := piece assign ui
          let P0 : Finset {u // u ∈ x.graph.vertices} := {ui}
          let P1 : Finset {u // u ∈ x.graph.vertices} :=
            (setOf i).attach.image fun j ↦
              ⟨n + j.1, (hmemV _).mpr
                (by have := Finset.mem_range.mp (Finset.mem_filter.mp j.2).1; omega)⟩
          let P2 : Finset {u // u ∈ x.graph.vertices} :=
            (elemOf i).attach.image fun t ↦
              ⟨2 * n + t.1, (hmemV _).mpr
                (by have := Finset.mem_range.mp (Finset.mem_filter.mp t.2).1; omega)⟩
          let P3 : Finset {u // u ∈ x.graph.vertices} :=
            if hqi : q ≤ i then
              (Finset.range 3).attach.image fun s ↦
                ⟨2 * n + 3 * q + 3 * (i - q) + s.1,
                  (hmemV _).mpr (by have := Finset.mem_range.mp s.2; omega)⟩
            else ∅
          have hsub0 : P0 ⊆ P := by
            intro v hv; rw [Finset.mem_singleton] at hv; subst hv
            exact mem_piece.mpr (hpart.assign_self huiL)
          have hsub1 : P1 ⊆ P := by
            intro v hv
            obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hv
            obtain ⟨_, hjV, heq⟩ := Finset.mem_filter.mp hj
            exact mem_piece.mpr (Subtype.ext heq)
          have hsub2 : P2 ⊆ P := by
            intro v hv
            obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hv
            obtain ⟨_, htV, heq⟩ := Finset.mem_filter.mp ht
            exact mem_piece.mpr (Subtype.ext heq)
          have hsub3 : P3 ⊆ P := by
            intro v hv
            dsimp only [P3] at hv
            split_ifs at hv with hqi
            · obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hv
              have heq := hleaf_assign (i - q) (by omega) s (Finset.mem_range.mp hs)
              exact mem_piece.mpr (Subtype.ext (by
                simpa [Nat.add_sub_of_le hqi] using heq))
            · simp at hv
          have hval0 : ∀ v ∈ P0, v.1 < n := fun v hv ↦ by
            rw [Finset.mem_singleton] at hv; subst hv; exact hi
          have hval1 : ∀ v ∈ P1, n ≤ v.1 ∧ v.1 < 2 * n := fun v hv ↦ by
            obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hv
            have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; dsimp; omega
          have hval2 : ∀ v ∈ P2, 2 * n ≤ v.1 ∧ v.1 < 2 * n + 3 * q := fun v hv ↦ by
            obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hv
            have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; dsimp; omega
          have hval3 : ∀ v ∈ P3, 2 * n + 3 * q ≤ v.1 := fun v hv ↦ by
            dsimp only [P3] at hv; split_ifs at hv with hqi
            · obtain ⟨⟨s, _⟩, _, rfl⟩ := Finset.mem_image.mp hv; dsimp; omega
            · simp at hv
          have hdisj01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
            have := hval0 v h1; have := hval1 v h2; omega
          have hdisj01_2 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
            rcases Finset.mem_union.mp h1 with h | h
            · have := hval0 v h; have := hval2 v h2; omega
            · have := hval1 v h; have := hval2 v h2; omega
          have hdisj012_3 : Disjoint (P0 ∪ P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
            rcases Finset.mem_union.mp h1 with h | h
            · rcases Finset.mem_union.mp h with h' | h'
              · have := hval0 v h'; have := hval3 v h2; omega
              · have := hval1 v h'; have := hval3 v h2; omega
            · have := hval2 v h; have := hval3 v h2; omega
          have hcard0 : P0.card = 1 := Finset.card_singleton _
          have hcard1 : P1.card = (setOf i).card := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
              have := congrArg Subtype.val h; dsimp at this; omega)), Finset.card_attach]
          have hcard2 : P2.card = (elemOf i).card := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
              have := congrArg Subtype.val h; dsimp at this; omega)), Finset.card_attach]
          have hcard3 : P3.card = if q ≤ i then 3 else 0 := by
            dsimp only [P3]; split_ifs with hqi
            · rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
                have := congrArg Subtype.val h; dsimp at this; omega)),
                Finset.card_attach, Finset.card_range]
            · rfl
          have hle : (P0 ∪ P1 ∪ P2 ∪ P3).card ≤ P.card :=
            Finset.card_le_card (Finset.union_subset (Finset.union_subset
              (Finset.union_subset hsub0 hsub1) hsub2) hsub3)
          rw [Finset.card_union_of_disjoint hdisj012_3, Finset.card_union_of_disjoint hdisj01_2,
            Finset.card_union_of_disjoint hdisj01, hcard0, hcard1, hcard2, hcard3,
            hEq5 ui huiL] at hle
          omega
        -- Bound `elemOf i ≤ 3 * setOf i` for every landmark `i < n`.
        have helem_le_3set : ∀ i < n, (elemOf i).card ≤ 3 * (setOf i).card := by
          intro i _
          have hsub : elemOf i ⊆ (setOf i).biUnion fun j ↦
              (Finset.range (3 * q)).filter fun t ↦ (x3cUniv C).getD t 0 ∈ C.getD j [] := by
            intro t ht
            obtain ⟨htr, htV, hta⟩ := Finset.mem_filter.mp ht
            obtain ⟨j, hj, hmem, hja⟩ := helem_parent t (Finset.mem_range.mp htr)
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hj, (hmemV _).mpr (by omega), by rw [hja, hta]⟩,
              Finset.mem_filter.mpr ⟨htr, hmem⟩⟩
          calc (elemOf i).card
              ≤ ((setOf i).biUnion fun j ↦ (Finset.range (3 * q)).filter fun t ↦
                  (x3cUniv C).getD t 0 ∈ C.getD j []).card := Finset.card_le_card hsub
            _ ≤ ∑ j ∈ setOf i, ((Finset.range (3 * q)).filter fun t ↦
                  (x3cUniv C).getD t 0 ∈ C.getD j []).card := Finset.card_biUnion_le
            _ = ∑ _j ∈ setOf i, 3 := Finset.sum_congr rfl fun j hj ↦
                  hcard_elem_of_set j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
            _ = 3 * (setOf i).card := by simp [mul_comm]
        -- Every leaf landmark `i ∈ [q, n)` has `(elemOf i).card = 0` and `(setOf i).card ≤ 1`.
        have hleaf_no_elem : ∀ i, q ≤ i → i < n → (elemOf i).card = 0 ∧ (setOf i).card ≤ 1 := by
          intro i hqi hin
          have hdec := hpiece_decomp i hin
          simp only [hqi, ↓reduceIte] at hdec
          have h3 := helem_le_3set i hin
          by_cases hs : (setOf i).card = 0
          · omega
          · omega
        -- Total counts across all `n` landmarks: `∑ setOf = n` and `∑ elemOf = 3 * q`.
        have hsum_set : ∑ i ∈ Finset.range n, (setOf i).card = n := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (s := Finset.range n) (t := Finset.range n)
            (f := fun j ↦ if hj : n + j < 5 * n then (assign ⟨n + j, (hmemV _).mpr hj⟩).1 else 0)
            (fun j hj ↦ by
              have hj' : j < n := Finset.mem_range.mp hj
              have hlt : n + j < 5 * n := by omega
              simp only [hlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
              exact (hmemL _).mp (hpart.assign_mem _))
          rw [Finset.card_range] at hfib
          conv_rhs => rw [hfib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; ext j
          simp only [setOf, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj, _, heq⟩
            have hlt : n + j < 5 * n := by omega
            exact ⟨hj, by simp [hlt, heq]⟩
          · rintro ⟨hj, heq⟩
            have hlt : n + j < 5 * n := by omega
            simp only [hlt, ↓reduceDIte] at heq
            exact ⟨hj, (hmemV _).mpr hlt, heq⟩
        have hsum_elem : ∑ i ∈ Finset.range n, (elemOf i).card = 3 * q := by
          have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.range (3 * q))
            (t := Finset.range n)
            (f := fun t ↦ if ht : 2 * n + t < 5 * n then
              (assign ⟨2 * n + t, (hmemV _).mpr ht⟩).1 else 0)
            (fun t ht ↦ by
              have ht' : t < 3 * q := Finset.mem_range.mp ht
              have hlt : 2 * n + t < 5 * n := by omega
              simp only [hlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
              exact (hmemL _).mp (hpart.assign_mem _))
          rw [Finset.card_range] at hfib
          conv_rhs => rw [hfib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; ext t
          simp only [elemOf, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨ht, _, heq⟩
            have hlt : 2 * n + t < 5 * n := by omega
            exact ⟨ht, by simp [hlt, heq]⟩
          · rintro ⟨ht, heq⟩
            have hlt : 2 * n + t < 5 * n := by omega
            simp only [hlt, ↓reduceDIte] at heq
            exact ⟨ht, (hmemV _).mpr hlt, heq⟩
        -- Split `Finset.range n` into `Finset.range q` and `Finset.Ico q n`.
        have hrange_split : Finset.range n = Finset.range q ∪ Finset.Ico q n := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj_q : Disjoint (Finset.range q) (Finset.Ico q n) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        have hsum_elem_q : ∑ i ∈ Finset.range q, (elemOf i).card = 3 * q := by
          rw [hrange_split, Finset.sum_union hdisj_q] at hsum_elem
          have h0 : ∑ i ∈ Finset.Ico q n, (elemOf i).card = 0 :=
            Finset.sum_eq_zero fun i hi ↦
              (hleaf_no_elem i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2).1
          omega
        have hsum_set_q_ge : q ≤ ∑ i ∈ Finset.range q, (setOf i).card := by
          rw [hrange_split, Finset.sum_union hdisj_q] at hsum_set
          have hle_tail : ∑ i ∈ Finset.Ico q n, (setOf i).card ≤ n - q := by
            calc ∑ i ∈ Finset.Ico q n, (setOf i).card
                ≤ ∑ _i ∈ Finset.Ico q n, 1 := Finset.sum_le_sum fun i hi ↦
                  (hleaf_no_elem i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2).2
              _ = n - q := by simp
          omega
        have hsum_set_q_le : ∑ i ∈ Finset.range q, (setOf i).card ≤ q := by
          have h1 : ∀ i ∈ Finset.range q, (setOf i).card + (elemOf i).card ≤ 4 := by
            intro i hi
            have hiq : i < q := Finset.mem_range.mp hi
            have hdec := hpiece_decomp i (by omega)
            have hnot : ¬ q ≤ i := by omega
            simp only [hnot, ↓reduceIte] at hdec; omega
          have htot : ∑ i ∈ Finset.range q, ((setOf i).card + (elemOf i).card) ≤ 4 * q := by
            calc ∑ i ∈ Finset.range q, ((setOf i).card + (elemOf i).card)
                ≤ ∑ _i ∈ Finset.range q, 4 := Finset.sum_le_sum h1
              _ = 4 * q := by simp [mul_comm]
          rw [Finset.sum_add_distrib, hsum_elem_q] at htot; omega
        have hsum_set_q : ∑ i ∈ Finset.range q, (setOf i).card = q :=
          le_antisymm hsum_set_q_le hsum_set_q_ge
        -- Every `i < q` has `(setOf i).card = 1` and `(elemOf i).card = 3`!
        have hbare_exact : ∀ i < q, (setOf i).card = 1 ∧ (elemOf i).card = 3 := by
          have hbound : ∀ i ∈ Finset.range q, (elemOf i).card ≤ 3 * (setOf i).card :=
            fun i hi ↦ helem_le_3set i (by have := Finset.mem_range.mp hi; omega)
          have hsum_eq : ∑ i ∈ Finset.range q, (elemOf i).card =
              ∑ i ∈ Finset.range q, (3 * (setOf i).card) := by
            rw [hsum_elem_q, ← Finset.mul_sum, hsum_set_q]
          have h3eq : ∀ i ∈ Finset.range q, (elemOf i).card = 3 * (setOf i).card :=
            (Finset.sum_eq_sum_iff_of_le hbound).mp hsum_eq
          have hsum4 : ∑ i ∈ Finset.range q, ((setOf i).card + (elemOf i).card) =
              ∑ _i ∈ Finset.range q, 4 := by
            rw [Finset.sum_add_distrib, hsum_set_q, hsum_elem_q]; simp; omega
          have hle4 : ∀ i ∈ Finset.range q, (setOf i).card + (elemOf i).card ≤ 4 := fun i hi ↦ by
            have hiq : i < q := Finset.mem_range.mp hi
            have hdec := hpiece_decomp i (by omega)
            have hnot : ¬ q ≤ i := by omega
            simp only [hnot, ↓reduceIte] at hdec; omega
          have h4eq : ∀ i ∈ Finset.range q, (setOf i).card + (elemOf i).card = 4 :=
            (Finset.sum_eq_sum_iff_of_le hle4).mp hsum4
          intro i hi
          have ha := h3eq i (Finset.mem_range.mpr hi)
          have hb := h4eq i (Finset.mem_range.mpr hi)
          omega
        -- Extract the unique selected triple `jOf i` for each `i < q` and form an exact cover.
        have hex_j : ∀ i < q, ∃ j < n, setOf i = {j} := fun i hi ↦ by
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hbare_exact i hi).1
          have hj_mem : j ∈ setOf i := by rw [hj]; exact Finset.mem_singleton_self j
          exact ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1, hj⟩
        choose jOf hjOf_lt hjOf_eq using hex_j
        -- For every `i < q` and `t < 3q`: `t ∈ elemOf i ↔ X[t] ∈ C[jOf i]`.
        have helem_iff : ∀ (i : ℕ) (hi : i < q) (t : ℕ) (ht : t < 3 * q),
            t ∈ elemOf i ↔ (x3cUniv C).getD t 0 ∈ C.getD (jOf i hi) [] := by
          intro i hi
          have hsub : elemOf i ⊆ (Finset.range (3 * q)).filter fun t ↦
              (x3cUniv C).getD t 0 ∈ C.getD (jOf i hi) [] := by
            intro t ht
            obtain ⟨htr, htV, hta⟩ := Finset.mem_filter.mp ht
            obtain ⟨j, hj, hmem, hja⟩ := helem_parent t (Finset.mem_range.mp htr)
            have hj_in : j ∈ setOf i := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hj, (hmemV _).mpr (by omega), by rw [hja, hta]⟩
            rw [hjOf_eq i hi, Finset.mem_singleton] at hj_in
            subst hj_in
            exact Finset.mem_filter.mpr ⟨htr, hmem⟩
          have hEq : elemOf i = (Finset.range (3 * q)).filter fun t ↦
              (x3cUniv C).getD t 0 ∈ C.getD (jOf i hi) [] :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [(hbare_exact i hi).2, hcard_elem_of_set (jOf i hi) (hjOf_lt i hi)])
          intro t ht
          rw [hEq, Finset.mem_filter, Finset.mem_range]
          simp [ht]
        -- Build the cover `D : Finset (List ℕ)` from `jOf`.
        let D : Finset (List ℕ) := (Finset.range q).attach.image fun i ↦
          C.getD (jOf i.1 (Finset.mem_range.mp i.2)) []
        refine ⟨hall3, D, ?_, ?_⟩
        · intro S hS
          obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hS
          have hjlt := hjOf_lt i (Finset.mem_range.mp hi)
          rw [List.getD_eq_getElem C [] hjlt]
          exact List.getElem_mem hjlt
        · intro a ha
          have haX : a ∈ x3cUniv C := (mem_x3cUniv C a).mpr ha
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem haX
          have ht3q : t < 3 * q := by omega
          have htget : (x3cUniv C).getD t 0 = (x3cUniv C)[t] := List.getD_eq_getElem _ _ ht
          let i0 := (assign ⟨2 * n + t, (hmemV _).mpr (by omega)⟩).1
          have hi0_lt : i0 < n := (hmemL _).mp (hpart.assign_mem _)
          have ht_in_i0 : t ∈ elemOf i0 := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ht3q, (hmemV _).mpr (by omega), rfl⟩
          have hi0_q : i0 < q := by
            by_contra hge
            have h0 := (hleaf_no_elem i0 (by omega) hi0_lt).1
            exact Finset.notMem_empty t (Finset.card_eq_zero.mp h0 ▸ ht_in_i0)
          have hfilt : D.filter ((x3cUniv C)[t] ∈ ·) = {C.getD (jOf i0 hi0_q) []} := by
            ext S
            simp only [D, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨i, hi, rfl⟩, haS⟩
              have ht_in_i : t ∈ elemOf i := (helem_iff i hi t ht3q).mpr (htget.symm ▸ haS)
              have hia := (Finset.mem_filter.mp ht_in_i).2.2
              have heqi : i0 = i := hia
              subst heqi; rfl
            · rintro rfl
              exact ⟨⟨i0, hi0_q, rfl⟩, htget ▸ (helem_iff i0 hi0_q t ht3q).mp ht_in_i0⟩
          rw [hfilt, Finset.card_singleton]
      · -- Forward: `C ∈ ThreeExactCover → x ∈ BNP`.
        rintro ⟨_, D, hDC, hDcov⟩
        -- Prove `D.card = q`.
        have hDcard : D.card = q := by
          have hsum3 : ∑ S ∈ D, S.toFinset.card = (x3cUniv C).length := by
            have hpart : (x3cUniv C).toFinset = D.biUnion List.toFinset := by
              ext a
              simp only [List.mem_toFinset, mem_x3cUniv, Finset.mem_biUnion]
              constructor
              · intro ha
                obtain ⟨S, hS⟩ := Finset.card_pos.mp (by rw [hDcov a ha]; omega)
                exact ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
              · rintro ⟨S, hSD, haS⟩
                exact List.mem_flatten.mpr ⟨S, hDC S hSD, haS⟩
            have hdisj : Set.PairwiseDisjoint (D : Set (List ℕ)) List.toFinset := by
              intro S1 hS1 S2 hS2 hne
              change Disjoint S1.toFinset S2.toFinset
              rw [Finset.disjoint_left]
              intro a ha1 ha2
              have ha1' : a ∈ S1 := List.mem_toFinset.mp ha1
              have ha2' : a ∈ S2 := List.mem_toFinset.mp ha2
              have hafl : a ∈ C.flatten := List.mem_flatten.mpr ⟨S1, hDC S1 hS1, ha1'⟩
              have h1 := hDcov a hafl
              have h1m : S1 ∈ D.filter (a ∈ ·) := Finset.mem_filter.mpr ⟨hS1, ha1'⟩
              have h2m : S2 ∈ D.filter (a ∈ ·) := Finset.mem_filter.mpr ⟨hS2, ha2'⟩
              obtain ⟨S0, hS0⟩ := Finset.card_eq_one.mp h1
              rw [hS0, Finset.mem_singleton] at h1m h2m
              exact hne (h1m.trans h2m.symm)
            rw [← List.toFinset_card_of_nodup (nodup_x3cUniv C), hpart, Finset.card_biUnion hdisj]
          have heach3 : ∑ S ∈ D, S.toFinset.card = 3 * D.card := by
            calc ∑ S ∈ D, S.toFinset.card
                = ∑ _S ∈ D, 3 := Finset.sum_congr rfl fun S hS ↦ by
                    obtain ⟨hl3, hnd⟩ := hall3 S (hDC S hS)
                    rw [List.toFinset_card_of_nodup hnd, hl3]
              _ = 3 * D.card := by simp [mul_comm]
          omega
        -- Enumerate `D` via `eD : Fin q ≃ D` and map each `r` to its first index `idx r < n`.
        let eD : Fin q ≃ D := (Fintype.equivFinOfCardEq (by simp [hDcard])).symm
        let idx : Fin q → ℕ := fun r ↦ C.idxOf (eD r).1
        have hidx_lt : ∀ r : Fin q, idx r < n := fun r ↦
          List.idxOf_lt_length_iff.mpr (hDC (eD r).1 (eD r).2)
        have hidx_get : ∀ r : Fin q, C.getD (idx r) [] = (eD r).1 := fun r ↦ by
          rw [List.getD_eq_getElem C [] (hidx_lt r), List.getElem_idxOf]
        have hidx_inj : Function.Injective idx := by
          intro r1 r2 heq
          have h1 := hidx_get r1
          have h2 := hidx_get r2
          rw [heq] at h1
          exact eD.injective (Subtype.ext (h1.symm.trans h2))
        let selSet : Finset ℕ := Finset.univ.image idx
        have hsel_sub : selSet ⊆ Finset.range n := fun j hj ↦ by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (hidx_lt r)
        have hsel_card : selSet.card = q := by
          rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
        let unsel : Finset ℕ := Finset.range n \ selSet
        have hunsel_card : unsel.card = n - q := by
          rw [Finset.card_sdiff_of_subset hsel_sub, Finset.card_range, hsel_card]
        let eU : Fin (n - q) ≃ unsel :=
          (Fintype.equivFinOfCardEq (by simp [hunsel_card])).symm
        -- Map each set index `j < n` to its assigned landmark `< n` (bijection `Fin n → Fin n`!).
        let setLand : ℕ → ℕ := fun j ↦
          if h1 : ∃ r : Fin q, idx r = j then (Classical.choose h1).1
          else if h2 : j ∈ unsel then q + (eU.symm ⟨j, h2⟩).1
          else 0
        have hsetLand_sel : ∀ r : Fin q, setLand (idx r) = r.1 := fun r ↦ by
          have hex : ∃ r' : Fin q, idx r' = idx r := ⟨r, rfl⟩
          simp only [setLand, hex, ↓reduceDIte]
          exact congrArg Fin.val (hidx_inj (Classical.choose_spec hex))
        have hsetLand_unsel : ∀ k : Fin (n - q), setLand (eU k).1 = q + k.1 := fun k ↦ by
          have hnot : ¬ ∃ r : Fin q, idx r = (eU k).1 := by
            rintro ⟨r, hr⟩
            exact (Finset.mem_sdiff.mp (eU k).2).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
          simp only [setLand, hnot, ↓reduceDIte, (eU k).2]
          exact congrArg (q + Fin.val ·) (by simp)
        have hsetLand_lt : ∀ j < n, setLand j < n := fun j hj ↦ by
          by_cases h1 : ∃ r : Fin q, idx r = j
          · obtain ⟨r, rfl⟩ := h1; rw [hsetLand_sel]; omega
          · have hmem : j ∈ unsel := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, fun hs ↦ by
              obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hs; exact h1 ⟨r, hr⟩⟩
            have heq : j = (eU (eU.symm ⟨j, hmem⟩)).1 := by simp
            rw [heq, hsetLand_unsel]; omega
        -- For each element `t < 3q`, unique `rOf t : Fin q` whose triple contains `X[t]`.
        have hex_r : ∀ t < 3 * q, ∃ r : Fin q, (x3cUniv C).getD t 0 ∈ (eD r).1 := by
          intro t ht
          have hfl : (x3cUniv C).getD t 0 ∈ C.flatten := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact (mem_x3cUniv C _).mp (List.getElem_mem (by omega))
          obtain ⟨S, hS⟩ := Finset.card_pos.mp (by rw [hDcov _ hfl]; omega)
          obtain ⟨hSD, hmem⟩ := Finset.mem_filter.mp hS
          refine ⟨eD.symm ⟨S, hSD⟩, ?_⟩
          simpa using hmem
        let elemLand : ℕ → ℕ := fun t ↦
          if ht : t < 3 * q then (Classical.choose (hex_r t ht)).1 else 0
        have helemLand_mem : ∀ (t : ℕ) (ht : t < 3 * q),
            (x3cUniv C).getD t 0 ∈ (eD ⟨elemLand t, by
              simp only [elemLand, ht, ↓reduceDIte]; exact (Classical.choose (hex_r t ht)).2⟩).1 :=
          fun t ht ↦ by
            simp only [elemLand, ht, ↓reduceDIte]
            exact Classical.choose_spec (hex_r t ht)
        have helemLand_eq : ∀ (r : Fin q) (t : ℕ) (ht : t < 3 * q),
            (x3cUniv C).getD t 0 ∈ (eD r).1 → elemLand t = r.1 := by
          intro r t ht hmem
          have hfl : (x3cUniv C).getD t 0 ∈ C.flatten := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact (mem_x3cUniv C _).mp (List.getElem_mem (by omega))
          have h1 := hDcov _ hfl
          let r' : Fin q := ⟨elemLand t, by
            simp only [elemLand, ht, ↓reduceDIte]; exact (Classical.choose (hex_r t ht)).2⟩
          have hmem' : (x3cUniv C).getD t 0 ∈ (eD r').1 := helemLand_mem t ht
          obtain ⟨S0, hS0⟩ := Finset.card_eq_one.mp h1
          have hm1 : (eD r).1 ∈ D.filter ((x3cUniv C).getD t 0 ∈ ·) :=
            Finset.mem_filter.mpr ⟨(eD r).2, hmem⟩
          have hm2 : (eD r').1 ∈ D.filter ((x3cUniv C).getD t 0 ∈ ·) :=
            Finset.mem_filter.mpr ⟨(eD r').2, hmem'⟩
          rw [hS0, Finset.mem_singleton] at hm1 hm2
          have hreq : r' = r := eD.injective (Subtype.ext (hm2.trans hm1.symm))
          exact congrArg Fin.val hreq
        -- Assemble `assign`!
        let assignVal : ℕ → ℕ := fun u ↦
          if u < n then u
          else if u < 2 * n then setLand (u - n)
          else if u < 2 * n + 3 * q then elemLand (u - 2 * n)
          else q + (u - (2 * n + 3 * q)) / 3
        have hassignVal_lt : ∀ u < 5 * n, assignVal u < n := fun u hu ↦ by
          dsimp only [assignVal]
          split_ifs with h1 h2 h3
          · exact h1
          · exact hsetLand_lt (u - n) (by omega)
          · have ht : u - 2 * n < 3 * q := by omega
            simp only [elemLand, ht, ↓reduceDIte]
            exact lt_of_lt_of_le (Classical.choose (hex_r (u - 2 * n) ht)).2 hqn
          · omega
        let assign : {u // u ∈ x.graph.vertices} → {u // u ∈ x.graph.vertices} :=
          fun v ↦ ⟨assignVal v.1, (hmemV _).mpr (by
            have := hassignVal_lt v.1 ((hmemV v.1).mp v.2); omega)⟩
        rw [mem_BNP_iff]
        refine ⟨by simp [x, x3cGraph]; omega,
          fun u hu ↦ (hmemV u).mpr (by simp [x] at hu; omega),
          ⟨⟨0, (hmemV 0).mpr (by omega)⟩, by rw [mem_bnpLandmarkFinset]; simpa [x] using hnpos⟩,
          hL, assign, ?_, ?_⟩
        · rw [isNeighborhoodPartition_iff_kernelInNeighbor hL]
          refine ⟨fun v ↦ (hmemL _).mpr (hassignVal_lt v.1 ((hmemV v.1).mp v.2)),
            fun u hu ↦ Subtype.ext (by simp [assign, assignVal, (hmemL u).mp hu]),
            fun v hv ↦ ?_⟩
          have hvlt : v.1 < 5 * n := (hmemV v.1).mp v.2
          have hvge : n ≤ v.1 := by
            have := mt (hmemL v).mpr hv; omega
          by_cases h2 : v.1 < 2 * n
          · -- Set vertex: in-neighbor is `assign v` itself!
            refine ⟨assign v, ?_, ?_⟩
            · rw [neighborhoodKernelAdj_iff]
              have hal : (assign v).1 < n := hassignVal_lt v.1 hvlt
              refine ⟨(hadj_iff _ v).mpr (Or.inl ⟨hal, hvge, h2⟩), ?_⟩
              rw [← coe_natDistToLandmarks hL, ← coe_natDistToLandmarks hL,
                (hdists (assign v)).1 hal, (hdists v).2.1 ⟨hvge, h2⟩]; rfl
            · exact Subtype.ext (by
                have hal : (assign v).1 < n := hassignVal_lt v.1 hvlt
                simp [assign, assignVal, hal])
          · by_cases h3 : v.1 < 2 * n + 3 * q
            · -- Element vertex `2n + t`: in-neighbor is `n + idx r`!
              have ht : v.1 - 2 * n < 3 * q := by omega
              let r : Fin q := ⟨elemLand (v.1 - 2 * n), by
                simp only [elemLand, ht, ↓reduceDIte]
                exact (Classical.choose (hex_r (v.1 - 2 * n) ht)).2⟩
              let w : {u // u ∈ x.graph.vertices} :=
                ⟨n + idx r, (hmemV _).mpr (by have := hidx_lt r; omega)⟩
              refine ⟨w, ?_, ?_⟩
              · rw [neighborhoodKernelAdj_iff]
                refine ⟨(hadj_iff w v).mpr (Or.inr (Or.inr (Or.inl
                  ⟨by dsimp [w]; omega, by dsimp [w]; have := hidx_lt r; omega,
                    by omega, h3, ?_⟩))), ?_⟩
                · dsimp [w]
                  rw [Nat.add_sub_cancel_left, hidx_get r]
                  exact helemLand_mem (v.1 - 2 * n) ht
                · rw [← coe_natDistToLandmarks hL, ← coe_natDistToLandmarks hL,
                    (hdists w).2.1 ⟨by dsimp [w]; omega, by dsimp [w]; have := hidx_lt r; omega⟩,
                    (hdists v).2.2.1 ⟨by omega, h3⟩]; rfl
              · apply Subtype.ext
                have hnot1 : ¬ v.1 < n := by omega
                have hnot2 : ¬ v.1 < 2 * n := h2
                have hwn1 : ¬ w.1 < n := by dsimp [w]; omega
                have hwn2 : w.1 < 2 * n := by dsimp [w]; have := hidx_lt r; omega
                simp only [assign, assignVal, hwn1, hwn2, hnot1, hnot2, h3, ↓reduceIte]
                dsimp [w]
                rw [Nat.add_sub_cancel_left, hsetLand_sel r]
            · -- Leaf vertex: in-neighbor is `q + (v.1 - (2n + 3q)) / 3`!
              let lk : {u // u ∈ x.graph.vertices} :=
                ⟨q + (v.1 - (2 * n + 3 * q)) / 3, (hmemV _).mpr (by omega)⟩
              refine ⟨lk, ?_, ?_⟩
              · rw [neighborhoodKernelAdj_iff]
                refine ⟨(hadj_iff lk v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨by dsimp [lk]; omega, by dsimp [lk]; omega, by omega,
                    by dsimp [lk]; omega⟩))))), ?_⟩
                rw [← coe_natDistToLandmarks hL, ← coe_natDistToLandmarks hL,
                  (hdists lk).1 (by dsimp [lk]; omega), (hdists v).2.2.2 (by omega)]; rfl
              · apply Subtype.ext
                have hnot1 : ¬ v.1 < n := by omega
                have hnot2 : ¬ v.1 < 2 * n := h2
                have hnot3 : ¬ v.1 < 2 * n + 3 * q := h3
                have hlk : lk.1 < n := by dsimp [lk]; omega
                simp [assign, assignVal, hlk, hnot1, hnot2, hnot3, lk]
        · -- Bound `pieceSquareSum ≤ 25 * n`: prove every piece has card `= 5`!
          have hcard5 : ∀ u ∈ bnpLandmarkFinset x, (piece assign u).card = 5 := by
            intro u hu
            have hult : u.1 < n := (hmemL u).mp hu
            by_cases huq : u.1 < q
            · -- Bare landmark `r = ⟨u.1, huq⟩`: piece = `{u, n + idx r}` ∪ 3 elements of `eD r`.
              let r : Fin q := ⟨u.1, huq⟩
              let S_elem : Finset ℕ := (Finset.range (3 * q)).filter fun t ↦
                (x3cUniv C).getD t 0 ∈ C.getD (idx r) []
              have hP : piece assign u =
                  insert u (insert ⟨n + idx r, (hmemV _).mpr (by have := hidx_lt r; omega)⟩
                    (S_elem.attach.image fun t ↦
                      ⟨2 * n + t.1, (hmemV _).mpr (by
                        have := Finset.mem_range.mp (Finset.mem_filter.mp t.2).1; omega)⟩)) := by
                ext v
                have hvlt : v.1 < 5 * n := (hmemV v.1).mp v.2
                simp only [mem_piece, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
                  true_and, Subtype.exists, S_elem, Finset.mem_filter, Finset.mem_range,
                  Subtype.ext_iff]
                constructor
                · intro heq
                  dsimp [assign, assignVal] at heq
                  split_ifs at heq with h1 h2 h3
                  · exact Or.inl heq
                  · right; left
                    have hjlt : v.1 - n < n := by omega
                    by_cases hsel : ∃ r' : Fin q, idx r' = v.1 - n
                    · obtain ⟨r', hr'⟩ := hsel
                      rw [← hr', hsetLand_sel r'] at heq
                      have hrr : r' = r := Fin.ext heq
                      subst hrr; omega
                    · have hmemU : v.1 - n ∈ unsel := Finset.mem_sdiff.mpr
                        ⟨Finset.mem_range.mpr hjlt, fun hs ↦ by
                          obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hs; exact hsel ⟨r', hr'⟩⟩
                      have heqU : v.1 - n = (eU (eU.symm ⟨v.1 - n, hmemU⟩)).1 := by simp
                      rw [heqU, hsetLand_unsel] at heq; omega
                  · right; right
                    refine ⟨v.1 - 2 * n, ⟨by omega, ?_⟩, by omega⟩
                    rw [hidx_get r]
                    have hm := helemLand_mem (v.1 - 2 * n) (by omega)
                    have hreq : (⟨elemLand (v.1 - 2 * n), by
                        have ht : v.1 - 2 * n < 3 * q := by omega
                        simp only [elemLand, ht, ↓reduceDIte]
                        exact (Classical.choose (hex_r (v.1 - 2 * n) ht)).2⟩ : Fin q) = r :=
                      Fin.ext heq
                    simpa [hreq] using hm
                  · omega
                · rintro (h0 | h1 | ⟨t, ⟨ht, hmem⟩, hvt⟩)
                  · simp [assign, assignVal, h0, hult]
                  · have hnot1 : ¬ v.1 < n := by omega
                    have hlt2 : v.1 < 2 * n := by have := hidx_lt r; omega
                    simp only [assign, assignVal, hnot1, hlt2, ↓reduceIte]
                    have hsub : v.1 - n = idx r := by omega
                    rw [hsub, hsetLand_sel r]
                  · have hnot1 : ¬ v.1 < n := by omega
                    have hnot2 : ¬ v.1 < 2 * n := by omega
                    have hlt3 : v.1 < 2 * n + 3 * q := by omega
                    simp only [assign, assignVal, hnot1, hnot2, hlt3, ↓reduceIte]
                    have hsub : v.1 - 2 * n = t := by omega
                    rw [hsub]
                    exact helemLand_eq r t ht (hidx_get r ▸ hmem)
              rw [hP]
              have hne1 : u ∉ insert
                  (⟨n + idx r, (hmemV _).mpr (by have := hidx_lt r; omega)⟩ :
                    {w // w ∈ x.graph.vertices})
                  (S_elem.attach.image fun t ↦
                    ⟨2 * n + t.1, (hmemV _).mpr (by
                      have := Finset.mem_range.mp (Finset.mem_filter.mp t.2).1; omega)⟩) := by
                simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
                  Subtype.exists, Subtype.ext_iff, not_or, not_exists]
                exact ⟨by omega, fun t _ ↦ by omega⟩
              have hne2 : (⟨n + idx r, (hmemV _).mpr (by have := hidx_lt r; omega)⟩ :
                    {w // w ∈ x.graph.vertices}) ∉
                  S_elem.attach.image fun t ↦
                    ⟨2 * n + t.1, (hmemV _).mpr (by
                      have := Finset.mem_range.mp (Finset.mem_filter.mp t.2).1; omega)⟩ := by
                simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
                  Subtype.ext_iff, not_exists]
                intro t _; have := hidx_lt r; omega
              rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
                Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
                  have := congrArg Subtype.val h; dsimp at this; omega)),
                Finset.card_attach, hcard_elem_of_set (idx r) (hidx_lt r)]
            · -- Leaf landmark `k = ⟨u.1 - q, _⟩`: piece = `{u, n + eU k}` ∪ its 3 leaves.
              let k : Fin (n - q) := ⟨u.1 - q, by omega⟩
              have hj_lt : (eU k).1 < n := Finset.mem_range.mp (Finset.mem_sdiff.mp (eU k).2).1
              have hP : piece assign u =
                  insert u (insert ⟨n + (eU k).1, (hmemV _).mpr (by omega)⟩
                    ((Finset.range 3).attach.image fun s ↦
                      ⟨2 * n + 3 * q + 3 * k.1 + s.1,
                        (hmemV _).mpr (by have := Finset.mem_range.mp s.2; omega)⟩)) := by
                ext v
                have hvlt : v.1 < 5 * n := (hmemV v.1).mp v.2
                simp only [mem_piece, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
                  true_and, Subtype.exists, Finset.mem_range, Subtype.ext_iff]
                constructor
                · intro heq
                  dsimp [assign, assignVal] at heq
                  split_ifs at heq with h1 h2 h3
                  · exact Or.inl heq
                  · right; left
                    have hvn : v.1 - n < n := by omega
                    by_cases hsel : ∃ r' : Fin q, idx r' = v.1 - n
                    · obtain ⟨r', hr'⟩ := hsel
                      rw [← hr', hsetLand_sel r'] at heq; omega
                    · have hmemU : v.1 - n ∈ unsel := Finset.mem_sdiff.mpr
                        ⟨Finset.mem_range.mpr hvn, fun hs ↦ by
                          obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hs; exact hsel ⟨r', hr'⟩⟩
                      have heqU : v.1 - n = (eU (eU.symm ⟨v.1 - n, hmemU⟩)).1 := by simp
                      rw [heqU, hsetLand_unsel] at heq
                      have hkeq : eU.symm ⟨v.1 - n, hmemU⟩ = k := Fin.ext (by dsimp [k]; omega)
                      have hveq : v.1 - n = (eU k).1 := by
                        rw [← hkeq]; simp
                      omega
                  · have ht : v.1 - 2 * n < 3 * q := by omega
                    simp only [elemLand, ht, ↓reduceDIte] at heq
                    have := (Classical.choose (hex_r (v.1 - 2 * n) ht)).2; omega
                  · right; right
                    refine ⟨(v.1 - (2 * n + 3 * q)) % 3, by omega, ?_⟩
                    dsimp [k]; omega
                · rintro (h0 | h1 | ⟨s, hs, hvs⟩)
                  · simp [assign, assignVal, h0, hult]
                  · have hnot1 : ¬ v.1 < n := by omega
                    have hlt2 : v.1 < 2 * n := by omega
                    simp only [assign, assignVal, hnot1, hlt2, ↓reduceIte]
                    have hsub : v.1 - n = (eU k).1 := by omega
                    rw [hsub, hsetLand_unsel k]; dsimp [k]; omega
                  · have hnot1 : ¬ v.1 < n := by omega
                    have hnot2 : ¬ v.1 < 2 * n := by omega
                    have hnot3 : ¬ v.1 < 2 * n + 3 * q := by omega
                    simp only [assign, assignVal, hnot1, hnot2, hnot3, ↓reduceIte]
                    dsimp [k] at hvs; omega
              rw [hP]
              have hne1 : u ∉ insert
                  (⟨n + (eU k).1, (hmemV _).mpr (by omega)⟩ : {w // w ∈ x.graph.vertices})
                  ((Finset.range 3).attach.image fun s ↦
                    ⟨2 * n + 3 * q + 3 * k.1 + s.1,
                      (hmemV _).mpr (by have := Finset.mem_range.mp s.2; omega)⟩) := by
                simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
                  Subtype.exists, Subtype.ext_iff, not_or, not_exists]
                exact ⟨by omega, fun s _ ↦ by omega⟩
              have hne2 : (⟨n + (eU k).1, (hmemV _).mpr (by omega)⟩ :
                    {w // w ∈ x.graph.vertices}) ∉
                  (Finset.range 3).attach.image fun s ↦
                    ⟨2 * n + 3 * q + 3 * k.1 + s.1,
                      (hmemV _).mpr (by have := Finset.mem_range.mp s.2; omega)⟩ := by
                simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
                  Subtype.ext_iff, not_exists]
                intro s _; omega
              rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
                Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
                  have := congrArg Subtype.val h; dsimp at this; omega)),
                Finset.card_attach, Finset.card_range]
          have hle := (pieceSquareSum_le_mul_sq_iff (L := bnpLandmarkFinset x)
            (assign := assign) (c := 5)
            (fun v ↦ (hmemL _).mpr (hassignVal_lt v.1 ((hmemV v.1).mp v.2)))
            (by rw [hcardV, hcardL]; omega)).mpr hcard5
          simpa [x, hcardL, mul_comm] using hle
    · -- Invalid non-empty `C`: maps to `bnpNoDistTwo ∉ BNP`, and `C ∉ ThreeExactCover`!
      simp only [x3cToBNP, hemp, Bool.false_eq_true, ↓reduceIte, hval]
      refine ⟨fun h ↦ absurd h bnpNoDistTwo_notMem, fun h3xc ↦ ?_⟩
      exfalso
      obtain ⟨hall3, D, hDC, hDcov⟩ := h3xc
      have hallT : C.all isTripleBool = true :=
        List.all_eq_true.mpr fun S hS ↦ (isTripleBool_iff S).mpr (hall3 S hS)
      have hX_pos : 0 < (x3cUniv C).length := by
        cases hC : C with
        | nil => exact absurd hC hneC
        | cons S _ =>
          have hS3 := (hall3 S (hC ▸ List.mem_cons_self)).1
          cases hS : S with
          | nil => simp [hS] at hS3
          | cons a _ =>
            have hmem : a ∈ x3cUniv C := (mem_x3cUniv C a).mpr
              (List.mem_flatten.mpr ⟨S, hC ▸ List.mem_cons_self, hS ▸ List.mem_cons_self⟩)
            rw [hC, hS] at hmem; exact List.length_pos_of_mem hmem
      have hsum3 : (x3cUniv C).length = 3 * D.card := by
        have hpart : (x3cUniv C).toFinset = D.biUnion List.toFinset := by
          ext a
          simp only [List.mem_toFinset, mem_x3cUniv, Finset.mem_biUnion]
          constructor
          · intro ha
            obtain ⟨S, hS⟩ := Finset.card_pos.mp (by rw [hDcov a ha]; omega)
            exact ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
          · rintro ⟨S, hSD, haS⟩
            exact List.mem_flatten.mpr ⟨S, hDC S hSD, haS⟩
        have hdisj : Set.PairwiseDisjoint (D : Set (List ℕ)) List.toFinset := by
          intro S1 hS1 S2 hS2 hne
          change Disjoint S1.toFinset S2.toFinset
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          have ha1' : a ∈ S1 := List.mem_toFinset.mp ha1
          have ha2' : a ∈ S2 := List.mem_toFinset.mp ha2
          have hafl : a ∈ C.flatten := List.mem_flatten.mpr ⟨S1, hDC S1 hS1, ha1'⟩
          obtain ⟨S0, hS0⟩ := Finset.card_eq_one.mp (hDcov a hafl)
          have h1m : S1 ∈ D.filter (a ∈ ·) := Finset.mem_filter.mpr ⟨hS1, ha1'⟩
          have h2m : S2 ∈ D.filter (a ∈ ·) := Finset.mem_filter.mpr ⟨hS2, ha2'⟩
          rw [hS0, Finset.mem_singleton] at h1m h2m
          exact hne (h1m.trans h2m.symm)
        rw [← List.toFinset_card_of_nodup (nodup_x3cUniv C), hpart, Finset.card_biUnion hdisj]
        calc ∑ S ∈ D, S.toFinset.card
            = ∑ _S ∈ D, 3 := Finset.sum_congr rfl fun S hS ↦ by
                obtain ⟨hl3, hnd⟩ := hall3 S (hDC S hS)
                rw [List.toFinset_card_of_nodup hnd, hl3]
          _ = 3 * D.card := by simp [mul_comm]
      have hDle : D.card ≤ C.length := by
        calc D.card ≤ C.toFinset.card := Finset.card_le_card fun S hS ↦
                List.mem_toFinset.mpr (hDC S hS)
          _ ≤ C.length := List.toFinset_card_le C
      have hvalid_true : x3cValidBool C = true := by
        simp only [x3cValidBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hneC, hallT⟩, by omega⟩, by omega⟩, hX_pos⟩
      exact hval hvalid_true

/-! #### Polynomial-Time Computability of `x3cToBNP` -/

private theorem computableInPolyTime_isTripleBool :
    ComputableInPolyTime isTripleBool (encList encNat) encBool := by
  unfold isTripleBool
  have hlen : ComputableInPolyTime (fun S : List ℕ ↦ S.length) (encList encNat) encUnary :=
    length_list encNat
  have hg0 : ComputableInPolyTime (fun S : List ℕ ↦ S.getD 0 0) (encList encNat) encNat :=
    listGetDWithInput (id' (encIn := encList encNat)) (const 0) 0
  have hg1 : ComputableInPolyTime (fun S : List ℕ ↦ S.getD 1 0) (encList encNat) encNat :=
    listGetDWithInput (id' (encIn := encList encNat)) (const 1) 0
  have hg2 : ComputableInPolyTime (fun S : List ℕ ↦ S.getD 2 0) (encList encNat) encNat :=
    listGetDWithInput (id' (encIn := encList encNat)) (const 2) 0
  fun_prop

private theorem computableInPolyTime_x3cUniv :
    ComputableInPolyTime x3cUniv encNatSetList (encList encNat) := by
  unfold x3cUniv
  have hflat : ComputableInPolyTime List.flatten encNatSetList (encList encNat) :=
    flatten encNat
  have hg : ComputableInPolyTime (fun C : List (List ℕ) ↦ Graph.mk C.flatten [])
      encNatSetList encGraph :=
    encGraph_mk_polyTime hflat (const [])
  exact Graph.computableInPolyTime_distinctVertices.comp hg

private theorem computableInPolyTime_x3cValidBool :
    ComputableInPolyTime x3cValidBool encNatSetList encBool := by
  unfold x3cValidBool
  have hX := computableInPolyTime_x3cUniv
  have hn : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encUnary :=
    length_list (encList encNat)
  have hmX : ComputableInPolyTime (fun C : List (List ℕ) ↦ (x3cUniv C).length)
      encNatSetList encUnary := (length_list encNat).comp hX
  have hne : ComputableInPolyTime (fun C : List (List ℕ) ↦ !C.isEmpty) encNatSetList encBool := by
    have h1 := (listIsEmpty' (encList encNat)).comp (id' (encIn := encNatSetList)); fun_prop
  have hall : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.all isTripleBool)
      encNatSetList encBool :=
    allWithInput (id' (encIn := encNatSetList))
      (computableInPolyTime_isTripleBool.comp (by fun_prop))
  have hmod0 : ComputableInPolyTime (fun C : List (List ℕ) ↦ (x3cUniv C).length % 3 == 0)
      encNatSetList encBool := by have hmod := unary_mod' hmX (const 3); fun_prop
  have hqn : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ decide ((x3cUniv C).length / 3 ≤ C.length))
      encNatSetList encBool := by have hq := (unary_div_const 3).comp hmX; fun_prop
  have hpos : ComputableInPolyTime (fun C : List (List ℕ) ↦ decide (0 < (x3cUniv C).length))
      encNatSetList encBool := by fun_prop
  exact bool_and.comp ((bool_and.comp ((bool_and.comp
    ((bool_and.comp (hne.prod hall)).prod hmod0)).prod hqn)).prod hpos)

private theorem computableInPolyTime_x3cGraph :
    ComputableInPolyTime x3cGraph encNatSetList encGraph := by
  have hX := computableInPolyTime_x3cUniv
  have hn : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encUnary :=
    length_list (encList encNat)
  have hmX : ComputableInPolyTime (fun C : List (List ℕ) ↦ (x3cUniv C).length)
      encNatSetList encUnary := (length_list encNat).comp hX
  have hq : ComputableInPolyTime (fun C : List (List ℕ) ↦ (x3cUniv C).length / 3)
      encNatSetList encUnary := (unary_div_const 3).comp hmX
  have h5n : ComputableInPolyTime (fun C : List (List ℕ) ↦ 5 * C.length)
      encNatSetList encUnary := by fun_prop
  have hverts : ComputableInPolyTime (fun C : List (List ℕ) ↦ List.range (5 * C.length))
      encNatSetList (encList encNat) := by
    simpa [Function.comp_def] using (map unary_to_binary).comp (range.comp h5n)
  have he1 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ (List.range C.length).flatMap fun i ↦
        (List.range C.length).map fun j ↦ (i, C.length + j))
      encNatSetList (encList (encPair encNat encNat)) := by
    have hn1 : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ p.1.length)
        (encPair encNatSetList encUnary) encUnary := hn.comp (by fun_prop)
    have hn2 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1.length)
        (encPair (encPair encNatSetList encUnary) encUnary) encUnary := hn1.comp (by fun_prop)
    have hpair : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦ (q.1.2, q.1.1.length + q.2))
        (encPair (encPair encNatSetList encUnary) encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact flatMapWithInput (range.comp hn) (mapWithInput (range.comp hn1) hpair)
  have he2 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ (List.range C.length).flatMap fun j ↦
        ((List.range (x3cUniv C).length).filter fun t ↦
          decide ((x3cUniv C).getD t 0 ∈ C.getD j [])).map fun t ↦
            (C.length + j, 2 * C.length + t))
      encNatSetList (encList (encPair encNat encNat)) := by
    have hmX1 : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ (x3cUniv p.1).length)
        (encPair encNatSetList encUnary) encUnary := hmX.comp (by fun_prop)
    have hpred : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦
          decide ((x3cUniv q.1.1).getD q.2 0 ∈ q.1.1.getD q.1.2 []))
        (encPair (encPair encNatSetList encUnary) encUnary) encBool := by
      have hXq : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ x3cUniv q.1.1)
          (encPair (encPair encNatSetList encUnary) encUnary) (encList encNat) :=
        hX.comp (by fun_prop)
      have hq2 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encNatSetList encUnary) encUnary) encUnary := by fun_prop
      have hq12 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encNatSetList encUnary) encUnary) encUnary := by fun_prop
      have hXt := listGetDWithInput hXq hq2 0
      have hCj := listGetDWithInput (by fun_prop :
        ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encNatSetList encUnary) encUnary) encNatSetList) hq12 []
      exact decide_mem hCj hXt
    have hn2 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1.length)
        (encPair (encPair encNatSetList encUnary) encUnary) encUnary := hn.comp (by fun_prop)
    have hpair : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦ (q.1.1.length + q.1.2, 2 * q.1.1.length + q.2))
        (encPair (encPair encNatSetList encUnary) encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact flatMapWithInput (range.comp hn)
      (mapWithInput (filterWithInput (range.comp hmX1) hpred) hpair)
  have he3 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ (List.range (C.length - (x3cUniv C).length / 3)).flatMap fun k ↦
        (List.range 3).map fun s ↦
          ((x3cUniv C).length / 3 + k,
            2 * C.length + 3 * ((x3cUniv C).length / 3) + 3 * k + s))
      encNatSetList (encList (encPair encNat encNat)) := by
    have hnq : ComputableInPolyTime
        (fun C : List (List ℕ) ↦ C.length - (x3cUniv C).length / 3)
        encNatSetList encUnary := by fun_prop
    have hn2 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1.length)
        (encPair (encPair encNatSetList encUnary) encUnary) encUnary := hn.comp (by fun_prop)
    have hq2 : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ (x3cUniv q.1.1).length / 3)
        (encPair (encPair encNatSetList encUnary) encUnary) encUnary := hq.comp (by fun_prop)
    have hpair : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦
          ((x3cUniv q.1.1).length / 3 + q.1.2,
            2 * q.1.1.length + 3 * ((x3cUniv q.1.1).length / 3) + 3 * q.1.2 + q.2))
        (encPair (encPair encNatSetList encUnary) encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact flatMapWithInput (range.comp hnq) (mapWithInput (range.comp (const 3)) hpair)
  exact encGraph_mk_polyTime hverts (listAppend' (listAppend' he1 he2) he3)

/-- Polynomial-time computability of `x3cToBNP`. -/
theorem computableInPolyTime_x3cToBNP :
    ComputableInPolyTime x3cToBNP encNatSetList encBNPInstance := by
  have hn : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encUnary :=
    length_list (encList encNat)
  have hrng : ComputableInPolyTime (fun C : List (List ℕ) ↦ List.range C.length)
      encNatSetList (encList encNat) := by
    simpa [Function.comp_def] using (map unary_to_binary).comp (range.comp hn)
  have hmain : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ BNPInstance.mk (x3cGraph C) (List.range C.length) (25 * C.length))
      encNatSetList encBNPInstance :=
    computableInPolyTime_bnpMk computableInPolyTime_x3cGraph hrng
      (unary_to_binary.comp (by fun_prop))
  have hemp : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.isEmpty) encNatSetList encBool :=
    (listIsEmpty' (encList encNat)).comp (id' (encIn := encNatSetList))
  exact ite hemp (const bnpYesDistTwo)
    (ite computableInPolyTime_x3cValidBool hmain (const bnpNoDistTwo))

/-! #### NP-Hardness Theorems (Lemma 11 & Theorem `thm:hardness-bnp` part 1) -/

/-- Polynomial-time reduction from `ThreeExactCover` to `BNPMaxDistEqTwo`. -/
theorem polyTimeReducible_ThreeExactCover_BNPMaxDistEqTwo :
    PolyTimeReducible encNatSetList encBNPInstance ThreeExactCover BNPMaxDistEqTwo :=
  ⟨x3cToBNP, computableInPolyTime_x3cToBNP, fun C ↦ by
    rw [mem_BNPMaxDistEqTwo_iff, x3cToBNP_maxDist]; simp [x3cToBNP_mem_iff]⟩

/-- **Theorem `thm:hardness-bnp` (`max_{v ∈ V} d(v, L) = 2`)** (`main.tex:669-672`, `688-717`):
`BNP` is NP-hard even when `max_{v ∈ V} d(v, L) = 2`. -/
theorem BNPMaxDistEqTwo_npHard : NPHard encBNPInstance BNPMaxDistEqTwo :=
  ThreeExactCover_npHard.trans polyTimeReducible_ThreeExactCover_BNPMaxDistEqTwo

/-- **Lemma 11 (`main.tex:688-690`)**:
`BNP` is NP-hard even when the landmarks are at distance at most `2` from all vertices. -/
theorem BNPMaxDistLeTwo_npHard : NPHard encBNPInstance BNPMaxDistLeTwo :=
  ThreeExactCover_npHard.trans ⟨x3cToBNP, computableInPolyTime_x3cToBNP, fun C ↦ by
    rw [mem_BNPMaxDistLeTwo_iff, x3cToBNP_maxDist]; simp [x3cToBNP_mem_iff]⟩

/-- **Theorem `thm:hardness-bnp` (general `BNP`)** (`main.tex:669-672`):
`BNP` is NP-hard. -/
theorem BNP_npHard : NPHard encBNPInstance BNP :=
  ThreeExactCover_npHard.trans
    ⟨x3cToBNP, computableInPolyTime_x3cToBNP, fun C ↦ (x3cToBNP_mem_iff C).symm⟩

end Papers.arxiv_2112_10973
