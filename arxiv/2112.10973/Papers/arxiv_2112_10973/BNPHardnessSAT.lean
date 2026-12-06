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

public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import Papers.arxiv_2112_10973.BNPHardnessX3C
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 12 & Theorem `thm:hardness-bnp`: NP-Hardness of `BNP` with `|L| = 2`

Formalizes the second half of Theorem `thm:hardness-bnp` (`main.tex:669-672`, `722-759`) of
*Minimizing Congestion for Balanced Dominators* (`arXiv:2112.10973`) unconditionally under standard
Lean axioms:

1. Implements the polynomial-time reduction `satToBNP` from `Cslib.Complexity.SAT` to
   `BNPTwoLandmarks` (always producing instances with `|L| = 2`).
2. Proves `BNPTwoLandmarks_npHard` from `Cslib.Complexity.CookLevin.SAT_npHard`.
3. Combines Lemma 11 (`BNPMaxDistEqTwo_npHard`, `BNP_npHard`) and Lemma 12
   (`BNPTwoLandmarks_npHard`) into Theorem `thm:hardness-bnp` (`bnp_npHard_suite`).
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fixed Two-Landmark YES/NO Instances -/

/-- Disconnected two-vertex graph on `{0, 1}` with both vertices as landmarks. -/
private def twoLandmarksGraph : Graph := ⟨[0, 1], []⟩

/-- Fixed YES-instance of `BNPTwoLandmarks`: `V = L = {0, 1}`, bound `2`. -/
private def bnpYesTwoLandmarks : BNPInstance := ⟨twoLandmarksGraph, [0, 1], 2⟩

/-- Fixed NO-instance of `BNPTwoLandmarks`: `V = L = {0, 1}`, bound `0`. -/
private def bnpNoTwoLandmarks : BNPInstance := ⟨twoLandmarksGraph, [0, 1], 0⟩

private theorem twoLandmarks_card (B : ℕ) :
    (bnpLandmarkFinset ⟨twoLandmarksGraph, [0, 1], B⟩).card = 2 := by
  classical
  have hEq : bnpLandmarkFinset ⟨twoLandmarksGraph, [0, 1], B⟩ = Finset.univ := by
    ext ⟨v, hv⟩
    rw [mem_bnpLandmarkFinset]
    exact iff_of_true hv (Finset.mem_univ _)
  rw [hEq, Finset.card_univ, Graph.card_vertexSubtype]
  dsimp [twoLandmarksGraph]
  decide

private theorem bnpYesTwoLandmarks_mem : bnpYesTwoLandmarks ∈ BNP := by
  classical
  rw [mem_BNP_iff]
  have hmemAll : ∀ v : {u // u ∈ bnpYesTwoLandmarks.graph.vertices},
      v ∈ bnpLandmarkFinset bnpYesTwoLandmarks := fun v ↦ by
    rw [mem_bnpLandmarkFinset]
    simpa [bnpYesTwoLandmarks, twoLandmarksGraph] using v.2
  have hL : IsLandmarkSet bnpYesTwoLandmarks.graph.induced
      (bnpLandmarkFinset bnpYesTwoLandmarks) := by
    rw [isLandmarkSet_iff]
    exact fun v ↦ ⟨v, hmemAll v, SimpleGraph.Reachable.refl v⟩
  refine ⟨by simp [bnpYesTwoLandmarks, twoLandmarksGraph],
    by simp [bnpYesTwoLandmarks, twoLandmarksGraph],
    ⟨⟨0, by simp [bnpYesTwoLandmarks, twoLandmarksGraph]⟩, hmemAll _⟩,
    hL, id, ?_, ?_⟩
  · rw [isNeighborhoodPartition_iff_kernelInNeighbor hL]
    exact ⟨hmemAll, fun _ _ ↦ rfl, fun v hv ↦ absurd (hmemAll v) hv⟩
  · rw [pieceSquareSum_eq_sum]
    have h1 : ∀ u ∈ bnpLandmarkFinset bnpYesTwoLandmarks, (piece id u).card = 1 := fun u _ ↦ by
      have hEq : piece id u = {u} := by ext v; simp [mem_piece]
      rw [hEq, Finset.card_singleton]
    have hEq : ∑ u ∈ bnpLandmarkFinset bnpYesTwoLandmarks, (piece id u).card ^ 2 = 2 := by
      calc ∑ u ∈ bnpLandmarkFinset bnpYesTwoLandmarks, (piece id u).card ^ 2
          = ∑ _u ∈ bnpLandmarkFinset bnpYesTwoLandmarks, 1 :=
            Finset.sum_congr rfl fun u hu ↦ by rw [h1 u hu]; norm_num
        _ = (bnpLandmarkFinset bnpYesTwoLandmarks).card := by simp
        _ = 2 := twoLandmarks_card 2
    exact hEq.le

private theorem bnpNoTwoLandmarks_notMem : bnpNoTwoLandmarks ∉ BNP := by
  classical
  intro hmem
  obtain ⟨_, _, ⟨u, hu⟩, _, assign, hvalid, hsq⟩ := mem_BNP_iff.mp hmem
  have hpos : 1 ≤ (piece assign u).card :=
    Finset.card_pos.mpr ⟨u, mem_piece.mpr (hvalid.assign_self hu)⟩
  have hle : (piece assign u).card ^ 2 ≤
      pieceSquareSum (bnpLandmarkFinset bnpNoTwoLandmarks) assign := by
    rw [pieceSquareSum_eq_sum]
    exact Finset.single_le_sum (f := fun w ↦ (piece assign w).card ^ 2)
      (fun _ _ ↦ Nat.zero_le _) hu
  have h0 : pieceSquareSum (bnpLandmarkFinset bnpNoTwoLandmarks) assign ≤ 0 := hsq
  nlinarith

/-! ### Polynomial-Time Reduction `satToBNP` (`main.tex:722-759`) -/

/-- Deduplicated list of variables appearing in a CNF formula `φ`. -/
private def satVars (φ : CNF ℕ) : List ℕ :=
  (Graph.mk (φ.flatten.map Prod.fst) []).distinctVertices

private theorem mem_satVars (φ : CNF ℕ) (v : ℕ) :
    v ∈ satVars φ ↔ ∃ c ∈ φ, ∃ b : Bool, (v, b) ∈ c := by
  rw [satVars, Graph.mem_distinctVertices, List.mem_map]
  constructor
  · rintro ⟨⟨v', b⟩, hmem, rfl⟩
    obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hmem
    exact ⟨c, hc, b, hlc⟩
  · rintro ⟨c, hc, b, hlc⟩
    exact ⟨(v, b), List.mem_flatten.mpr ⟨c, hc, hlc⟩, rfl⟩

private theorem nodup_satVars (φ : CNF ℕ) : (satVars φ).Nodup :=
  Graph.nodup_distinctVertices _

/-- The `2 * (1 + n + n * (n + m))`-vertex graph constructed in Lemma 12 (`main.tex:729-743`)
for a non-empty-clause CNF formula `φ` with `n = |satVars φ| ≥ 1` and `m = φ.length`. -/
private def satGraph (φ : CNF ℕ) : Graph :=
  let vs := satVars φ
  let n := vs.length
  let m := φ.length
  let B := 1 + n + n * (n + m)
  let verts := List.range (2 * B)
  -- `e1`: biclique `{0, 1} × [2, 2 + 2n)` (landmarks × literals)
  let e1 := (List.range 2).flatMap fun u ↦ (List.range (2 * n)).map fun k ↦ (u, 2 + k)
  -- `e2`: each variable vertex `y_i = 2 + 2n + i` connected to `2 + 2i` and `2 + 2i + 1`
  let e2 := (List.range n).flatMap fun i ↦ [(2 + 2 * i, 2 + 2 * n + i),
    (2 + 2 * i + 1, 2 + 2 * n + i)]
  -- `e3`: each clause vertex `ϕ_j = 2 + 3n + j` connected to its literals
  let e3 := (List.range m).flatMap fun j ↦
    ((List.range n).flatMap fun i ↦
      (if (vs.getD i 0, true) ∈ φ.getD j [] then [(2 + 2 * i, 2 + 3 * n + j)] else []) ++
      (if (vs.getD i 0, false) ∈ φ.getD j [] then [(2 + 2 * i + 1, 2 + 3 * n + j)] else []))
  -- `e4`: `n - 1` attached leaves on each of the `n + m` vertices `Y ∪ Φ`
  let e4 := (List.range (n + m)).flatMap fun r ↦
    (List.range (n - 1)).map fun s ↦ (2 + 2 * n + r, 2 + 3 * n + m + (n - 1) * r + s)
  -- `e5`: `n * (n + m)` attached leaves on landmark `u₂ = 1`
  let e5 := (List.range (n * (n + m))).map fun t ↦ (1, 2 + 2 * n + n * (n + m) + t)
  ⟨verts, e1 ++ e2 ++ e3 ++ e4 ++ e5⟩

/-- **Polynomial-time reduction from `SAT` to `BNPTwoLandmarks`** (Lemma 12, `main.tex:722-759`). -/
def satToBNP (φ : CNF ℕ) : BNPInstance :=
  if φ.any List.isEmpty then
    bnpNoTwoLandmarks
  else if (satVars φ).isEmpty then
    bnpYesTwoLandmarks
  else
    let n := (satVars φ).length
    let m := φ.length
    let B := 1 + n + n * (n + m)
    ⟨satGraph φ, [0, 1], 2 * B * B⟩

/-! #### Structural Adjacency, Distances, and Correctness of `satToBNP` -/

private lemma satBase_eq {n m : ℕ} (hn : 0 < n) :
    2 + 3 * n + m + (n - 1) * (n + m) = 2 + 2 * n + n * (n + m) := by
  have hmul : (n - 1) * (n + m) + (n + m) = n * (n + m) := by
    calc (n - 1) * (n + m) + (n + m) = (n - 1 + 1) * (n + m) := by ring
      _ = n * (n + m) := by rw [Nat.sub_add_cancel hn]
  omega

private theorem satGraph_adj_iff (φ : CNF ℕ) (hnpos : 0 < (satVars φ).length)
    {u v : ℕ} (hu : u < 2 * (1 + (satVars φ).length + (satVars φ).length *
      ((satVars φ).length + φ.length)))
    (hv : v < 2 * (1 + (satVars φ).length + (satVars φ).length *
      ((satVars φ).length + φ.length))) :
    let vs := satVars φ
    let n := vs.length
    let m := φ.length
    let baseU2 := 2 + 2 * n + n * (n + m)
    (satGraph φ).toSimpleGraph.Adj u v ↔
      (u < 2 ∧ 2 ≤ v ∧ v < 2 + 2 * n) ∨ (v < 2 ∧ 2 ≤ u ∧ u < 2 + 2 * n) ∨
      (2 ≤ u ∧ u < 2 + 2 * n ∧ 2 + 2 * n ≤ v ∧ v < 2 + 3 * n ∧
        (u - 2) / 2 = v - (2 + 2 * n)) ∨
      (2 ≤ v ∧ v < 2 + 2 * n ∧ 2 + 2 * n ≤ u ∧ u < 2 + 3 * n ∧
        (v - 2) / 2 = u - (2 + 2 * n)) ∨
      (2 ≤ u ∧ u < 2 + 2 * n ∧ 2 + 3 * n ≤ v ∧ v < 2 + 3 * n + m ∧
        (vs.getD ((u - 2) / 2) 0, decide ((u - 2) % 2 = 0)) ∈ φ.getD (v - (2 + 3 * n)) []) ∨
      (2 ≤ v ∧ v < 2 + 2 * n ∧ 2 + 3 * n ≤ u ∧ u < 2 + 3 * n + m ∧
        (vs.getD ((v - 2) / 2) 0, decide ((v - 2) % 2 = 0)) ∈ φ.getD (u - (2 + 3 * n)) []) ∨
      (2 + 2 * n ≤ u ∧ u < 2 + 3 * n + m ∧ 2 + 3 * n + m ≤ v ∧ v < baseU2 ∧
        1 < n ∧ (v - (2 + 3 * n + m)) / (n - 1) = u - (2 + 2 * n)) ∨
      (2 + 2 * n ≤ v ∧ v < 2 + 3 * n + m ∧ 2 + 3 * n + m ≤ u ∧ u < baseU2 ∧
        1 < n ∧ (u - (2 + 3 * n + m)) / (n - 1) = v - (2 + 2 * n)) ∨
      (u = 1 ∧ baseU2 ≤ v) ∨ (v = 1 ∧ baseU2 ≤ u) := by
  intro vs n m baseU2
  have hbase_eq : 2 + 3 * n + m + (n - 1) * (n + m) = baseU2 := satBase_eq hnpos
  have htot : 2 * (1 + n + n * (n + m)) = baseU2 + n * (n + m) := by dsimp [baseU2]; omega
  have hmem_edges : ∀ a b : ℕ, a < 2 * (1 + n + n * (n + m)) → b < 2 * (1 + n + n * (n + m)) →
      ((a, b) ∈ (satGraph φ).edges ↔
        (a < 2 ∧ 2 ≤ b ∧ b < 2 + 2 * n) ∨
        (2 ≤ a ∧ a < 2 + 2 * n ∧ 2 + 2 * n ≤ b ∧ b < 2 + 3 * n ∧
          (a - 2) / 2 = b - (2 + 2 * n)) ∨
        (2 ≤ a ∧ a < 2 + 2 * n ∧ 2 + 3 * n ≤ b ∧ b < 2 + 3 * n + m ∧
          (vs.getD ((a - 2) / 2) 0, decide ((a - 2) % 2 = 0)) ∈ φ.getD (b - (2 + 3 * n)) []) ∨
        (2 + 2 * n ≤ a ∧ a < 2 + 3 * n + m ∧ 2 + 3 * n + m ≤ b ∧ b < baseU2 ∧
          1 < n ∧ (b - (2 + 3 * n + m)) / (n - 1) = a - (2 + 2 * n)) ∨
        (a = 1 ∧ baseU2 ≤ b)) := by
    intro a b ha hb
    simp only [satGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    have hvs : satVars φ = vs := rfl
    have hn' : vs.length = n := rfl
    have hm' : φ.length = m := rfl
    simp only [hvs, hn', hm']
    constructor
    · rintro ((((⟨u1, hu1, k, hk, rfl, rfl⟩ |
          ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
          ⟨j, hj, i, hi, hite⟩) |
          ⟨r, hr, s, hs, rfl, rfl⟩) |
          ⟨t, ht, rfl, rfl⟩)
      · exact Or.inl ⟨hu1, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)
      · rcases hite with hpos | hneg
        · split_ifs at hpos with hmem
          · simp only [List.mem_singleton, Prod.mk.injEq] at hpos
            obtain ⟨rfl, rfl⟩ := hpos
            refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, ?_⟩))
            have h1 : (2 + 2 * i - 2) / 2 = i := by omega
            have h2 : (2 + 2 * i - 2) % 2 = 0 := by omega
            have h3 : 2 + 3 * n + j - (2 + 3 * n) = j := by omega
            simp only [h1, h2, h3, decide_true]; exact hmem
          · simp at hpos
        · split_ifs at hneg with hmem
          · simp only [List.mem_singleton, Prod.mk.injEq] at hneg
            obtain ⟨rfl, rfl⟩ := hneg
            refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, ?_⟩))
            have h1 : (2 + 2 * i + 1 - 2) / 2 = i := by omega
            have h2 : ¬ (2 + 2 * i + 1 - 2) % 2 = 0 := by omega
            have h3 : 2 + 3 * n + j - (2 + 3 * n) = j := by omega
            simp only [h1, h2, h3, decide_false]; exact hmem
          · simp at hneg
      · have hn1 : 1 < n := by omega
        have hlt_base : 2 + 3 * n + m + (n - 1) * r + s < baseU2 := by
          have h1 : (n - 1) * r + s < (n - 1) * (n + m) := by nlinarith
          omega
        have hdiv : (2 + 3 * n + m + (n - 1) * r + s - (2 + 3 * n + m)) / (n - 1) = r := by
          have hsub : 2 + 3 * n + m + (n - 1) * r + s - (2 + 3 * n + m) = (n - 1) * r + s := by
            omega
          rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hlt_base, hn1,
          by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp [baseU2]; omega⟩)))
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, hmem⟩ |
        ⟨h1, h2, h3, h4, hn1, hdiv⟩ | ⟨rfl, h1⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a, h1, b - 2, by omega, rfl, by omega⟩)))
      · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨(a - 2) / 2, by omega, ?_⟩)))
        by_cases hev : (a - 2) % 2 = 0
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · refine Or.inl (Or.inl (Or.inr ⟨b - (2 + 3 * n), by omega, (a - 2) / 2, by omega, ?_⟩))
        by_cases hev : (a - 2) % 2 = 0
        · left
          simp only [hev, decide_true] at hmem
          simp only [hmem, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
          omega
        · right
          simp only [hev, decide_false] at hmem
          simp only [hmem, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
          omega
      · refine Or.inl (Or.inr ⟨a - (2 + 2 * n), by omega, (b - (2 + 3 * n + m)) % (n - 1),
          Nat.mod_lt _ (by omega), by omega, ?_⟩)
        have hdm := Nat.div_add_mod (b - (2 + 3 * n + m)) (n - 1)
        rw [hdiv] at hdm; omega
      · exact Or.inr ⟨b - baseU2, by omega, rfl, by dsimp [baseU2]; omega⟩
  rw [Graph.toSimpleGraph_adj, hmem_edges u v hu hv, hmem_edges v u hv hu]
  constructor
  · rintro ⟨_, (h | h | h | h | h) | (h | h | h | h | h)⟩
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  · rintro (h | h | h | h | h | h | h | h | h | h)
    all_goals refine ⟨by dsimp [baseU2] at h ⊢; omega, ?_⟩
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

/-- `satToBNP` always produces an instance with exactly `2` landmarks. -/
theorem satToBNP_card_landmarks (φ : CNF ℕ) :
    (bnpLandmarkFinset (satToBNP φ)).card = 2 := by
  classical
  by_cases h1 : φ.any List.isEmpty = true
  · have hEq : satToBNP φ = bnpNoTwoLandmarks := by simp [satToBNP, h1]
    rw [hEq]; exact twoLandmarks_card 0
  · by_cases h2 : (satVars φ).isEmpty = true
    · have hEq : satToBNP φ = bnpYesTwoLandmarks := by simp [satToBNP, h1, h2]
      rw [hEq]; exact twoLandmarks_card 2
    · set n := (satVars φ).length
      set m := φ.length
      set B := 1 + n + n * (n + m)
      set x : BNPInstance := ⟨satGraph φ, [0, 1], 2 * B * B⟩
      have hEqX : satToBNP φ = x := by simp [satToBNP, h1, h2, x, B, n, m]
      rw [hEqX]
      have hmemV : ∀ u, u ∈ x.graph.vertices ↔ u < 2 * B := fun u ↦ by simp [x, satGraph, n, m, B]
      have hB : 2 ≤ 2 * B := by dsimp [B]; omega
      let v0 : {u // u ∈ x.graph.vertices} := ⟨0, (hmemV 0).mpr (by omega)⟩
      let v1 : {u // u ∈ x.graph.vertices} := ⟨1, (hmemV 1).mpr (by omega)⟩
      have hEq : bnpLandmarkFinset x = {v0, v1} := by
        ext ⟨u, hu⟩
        rw [mem_bnpLandmarkFinset]
        simp [x, v0, v1, Subtype.ext_iff]
      rw [hEq, Finset.card_pair (by intro h; have := congrArg Subtype.val h; simp [v0, v1] at this)]

private theorem satGraph_dists (φ : CNF ℕ) (hnoEmpty : ∀ c ∈ φ, c ≠ [])
    (hnpos : 0 < (satVars φ).length) :
    let vs := satVars φ; let n := vs.length; let m := φ.length
    let B := 1 + n + n * (n + m); let baseU2 := 2 + 2 * n + n * (n + m)
    let x : BNPInstance := ⟨satGraph φ, [0, 1], 2 * B * B⟩
    IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) ∧
    ∀ v : {u // u ∈ x.graph.vertices},
      (v.1 < 2 → distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 0) ∧
      (2 ≤ v.1 ∧ v.1 < 2 + 2 * n →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) ∧
      (2 + 2 * n ≤ v.1 ∧ v.1 < 2 + 3 * n + m →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 2) ∧
      (2 + 3 * n + m ≤ v.1 ∧ v.1 < baseU2 →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 3) ∧
      (baseU2 ≤ v.1 →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) := by
  classical
  intro vs n m B baseU2 x
  have hbase_eq : 2 + 3 * n + m + (n - 1) * (n + m) = baseU2 := satBase_eq hnpos
  have htot : 2 * B = baseU2 + n * (n + m) := by dsimp [B, baseU2]; omega
  have hmemV : ∀ u, u ∈ x.graph.vertices ↔ u < 2 * B := fun u ↦ by
    simp [x, satGraph, vs, n, m, B]
  let u1 : {u // u ∈ x.graph.vertices} := ⟨0, (hmemV 0).mpr (by dsimp [B]; omega)⟩
  let u2 : {u // u ∈ x.graph.vertices} := ⟨1, (hmemV 1).mpr (by dsimp [B]; omega)⟩
  have hmemL : ∀ v : {u // u ∈ x.graph.vertices}, v ∈ bnpLandmarkFinset x ↔ v.1 < 2 := by
    intro v; rw [mem_bnpLandmarkFinset]
    simp only [x, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hu1L : u1 ∈ bnpLandmarkFinset x := (hmemL u1).mpr (by dsimp [u1]; omega)
  have hu2L : u2 ∈ bnpLandmarkFinset x := (hmemL u2).mpr (by dsimp [u2]; omega)
  have hadj_iff : ∀ a b : {u // u ∈ x.graph.vertices},
      x.graph.induced.Adj a b ↔
        (a.1 < 2 ∧ 2 ≤ b.1 ∧ b.1 < 2 + 2 * n) ∨ (b.1 < 2 ∧ 2 ≤ a.1 ∧ a.1 < 2 + 2 * n) ∨
        (2 ≤ a.1 ∧ a.1 < 2 + 2 * n ∧ 2 + 2 * n ≤ b.1 ∧ b.1 < 2 + 3 * n ∧
          (a.1 - 2) / 2 = b.1 - (2 + 2 * n)) ∨
        (2 ≤ b.1 ∧ b.1 < 2 + 2 * n ∧ 2 + 2 * n ≤ a.1 ∧ a.1 < 2 + 3 * n ∧
          (b.1 - 2) / 2 = a.1 - (2 + 2 * n)) ∨
        (2 ≤ a.1 ∧ a.1 < 2 + 2 * n ∧ 2 + 3 * n ≤ b.1 ∧ b.1 < 2 + 3 * n + m ∧
          (vs.getD ((a.1 - 2) / 2) 0, decide ((a.1 - 2) % 2 = 0)) ∈
            φ.getD (b.1 - (2 + 3 * n)) []) ∨
        (2 ≤ b.1 ∧ b.1 < 2 + 2 * n ∧ 2 + 3 * n ≤ a.1 ∧ a.1 < 2 + 3 * n + m ∧
          (vs.getD ((b.1 - 2) / 2) 0, decide ((b.1 - 2) % 2 = 0)) ∈
            φ.getD (a.1 - (2 + 3 * n)) []) ∨
        (2 + 2 * n ≤ a.1 ∧ a.1 < 2 + 3 * n + m ∧ 2 + 3 * n + m ≤ b.1 ∧ b.1 < baseU2 ∧
          1 < n ∧ (b.1 - (2 + 3 * n + m)) / (n - 1) = a.1 - (2 + 2 * n)) ∨
        (2 + 2 * n ≤ b.1 ∧ b.1 < 2 + 3 * n + m ∧ 2 + 3 * n + m ≤ a.1 ∧ a.1 < baseU2 ∧
          1 < n ∧ (a.1 - (2 + 3 * n + m)) / (n - 1) = b.1 - (2 + 2 * n)) ∨
        (a.1 = 1 ∧ baseU2 ≤ b.1) ∨ (b.1 = 1 ∧ baseU2 ≤ a.1) :=
    fun a b ↦ by
      rw [Graph.induced_adj]
      exact satGraph_adj_iff φ hnpos ((hmemV a.1).mp a.2) ((hmemV b.1).mp b.2)
  have hclause_lit : ∀ (j : ℕ) (hj : j < m),
      ∃ i < n, ∃ b : Bool, (vs.getD i 0, b) ∈ φ.getD j [] := by
    intro j hj
    have hcj : φ[j] ≠ [] := hnoEmpty φ[j] (List.getElem_mem hj)
    cases hc : φ[j] with
    | nil => exact absurd hc hcj
    | cons lit _ =>
      have hmem : lit.1 ∈ vs := (mem_satVars φ lit.1).mpr
        ⟨φ[j], List.getElem_mem hj, lit.2, hc ▸ List.mem_cons_self⟩
      obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hmem
      refine ⟨i, hi, lit.2, ?_⟩
      rw [List.getD_eq_getElem vs 0 hi, hvi, List.getD_eq_getElem φ [] hj, hc]
      exact List.mem_cons_self
  have hreach_band : ∀ v : {u // u ∈ x.graph.vertices},
      (v.1 < 2 → distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 0) ∧
      (2 ≤ v.1 ∧ v.1 < 2 + 2 * n →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) ∧
      (2 + 2 * n ≤ v.1 ∧ v.1 < 2 + 3 * n + m →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 2) ∧
      (2 + 3 * n + m ≤ v.1 ∧ v.1 < baseU2 →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 3) ∧
      (baseU2 ≤ v.1 →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) := by
    intro v
    have hvlt : v.1 < 2 * B := (hmemV v.1).mp v.2
    have hdist_le2 : ∀ w : {u // u ∈ x.graph.vertices},
        2 + 2 * n ≤ w.1 ∧ w.1 < 2 + 3 * n + m →
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) w ≤ 2 := by
      rintro w ⟨hw1, hw2⟩
      by_cases hwy : w.1 < 2 + 3 * n
      · let lit : {u // u ∈ x.graph.vertices} :=
          ⟨2 + 2 * (w.1 - (2 + 2 * n)), (hmemV _).mpr (by dsimp [B]; omega)⟩
        have ha1 : x.graph.induced.Adj u1 lit :=
          (hadj_iff u1 lit).mpr (Or.inl ⟨by dsimp [u1]; omega, by dsimp [lit]; omega,
            by dsimp [lit]; omega⟩)
        have ha2 : x.graph.induced.Adj lit w :=
          (hadj_iff lit w).mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp [lit]; omega,
            by dsimp [lit]; omega, hw1, hwy, by dsimp [lit]; omega⟩)))
        let hwalk : x.graph.induced.Walk w u1 :=
          SimpleGraph.Walk.cons ha2.symm (SimpleGraph.Walk.cons ha1.symm SimpleGraph.Walk.nil)
        exact (distToLandmarks_le_edist hu1L).trans ((SimpleGraph.edist_le hwalk).trans
          (by simp [hwalk]))
      · obtain ⟨i, hi, b, hmem⟩ := hclause_lit (w.1 - (2 + 3 * n)) (by omega)
        let lit : {u // u ∈ x.graph.vertices} :=
          ⟨2 + 2 * i + if b then 0 else 1, (hmemV _).mpr (by dsimp [B]; split_ifs <;> omega)⟩
        have ha1 : x.graph.induced.Adj u1 lit :=
          (hadj_iff u1 lit).mpr (Or.inl ⟨by dsimp [u1]; omega,
            by dsimp [lit]; split_ifs <;> omega, by dsimp [lit]; split_ifs <;> omega⟩)
        have ha2 : x.graph.induced.Adj lit w := by
          refine (hadj_iff lit w).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by dsimp [lit]; split_ifs <;> omega, by dsimp [lit]; split_ifs <;> omega,
              by omega, hw2, ?_⟩)))))
          cases b <;> dsimp [lit]
          · have h1 : (2 + 2 * i + 1 - 2) / 2 = i := by omega
            have h2 : ¬ (2 + 2 * i + 1 - 2) % 2 = 0 := by omega
            simp only [h1, h2, decide_false]; exact hmem
          · have h1 : (2 + 2 * i - 2) / 2 = i := by omega
            have h2 : (2 + 2 * i - 2) % 2 = 0 := by omega
            simp only [h1, h2, decide_true]; exact hmem
        let hwalk : x.graph.induced.Walk w u1 :=
          SimpleGraph.Walk.cons ha2.symm (SimpleGraph.Walk.cons ha1.symm SimpleGraph.Walk.nil)
        exact (distToLandmarks_le_edist hu1L).trans ((SimpleGraph.edist_le hwalk).trans
          (by simp [hwalk]))
    have hdist_ge2 : ∀ w : {u // u ∈ x.graph.vertices},
        2 + 2 * n ≤ w.1 ∧ w.1 < baseU2 →
        2 ≤ distToLandmarks x.graph.induced (bnpLandmarkFinset x) w := by
      rintro w ⟨hw1, hw2⟩
      obtain ⟨u, huL, hueq⟩ := exists_mem_distToLandmarks_eq ⟨u1, hu1L⟩ w
      rw [← hueq]
      have hult : u.1 < 2 := (hmemL u).mp huL
      by_contra hlt; push Not at hlt
      have hle1 : x.graph.induced.edist w u ≤ 1 := by
        cases hd : x.graph.induced.edist w u with
        | top => simp [hd] at hlt
        | coe k =>
          rw [hd] at hlt; have hk : k < 2 := by exact_mod_cast hlt
          exact_mod_cast (by omega : k ≤ 1)
      rcases eq_or_lt_of_le hle1 with h1 | h0
      · have hadj := SimpleGraph.edist_eq_one_iff_adj.mp h1
        rw [hadj_iff] at hadj; omega
      · have hw0 : x.graph.induced.edist w u = 0 := by
          cases hd : x.graph.induced.edist w u with
          | top => simp [hd] at h0
          | coe k =>
            rw [hd] at h0; have hk : k < 1 := by exact_mod_cast h0
            simp [show k = 0 by omega]
        have := congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp hw0); omega
    refine ⟨fun h0 ↦ distToLandmarks_eq_zero_iff.mpr ((hmemL v).mpr h0), ?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hadj1 : x.graph.induced.Adj v u1 :=
        ((hadj_iff u1 v).mpr (Or.inl ⟨by dsimp [u1]; omega, h1, h2⟩)).symm
      have hle : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 1 :=
        (distToLandmarks_le_edist hu1L).trans (SimpleGraph.edist_eq_one_iff_adj.mpr hadj1).le
      have hne0 : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≠ 0 := fun h0 ↦ by
        have := (hmemL v).mp (distToLandmarks_eq_zero_iff.mp h0); omega
      cases hd : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v with
      | top => simp [hd] at hle
      | coe k =>
        rw [hd] at hle hne0; have hk : k ≤ 1 := by exact_mod_cast hle
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        simp [show k = 1 by omega]
    · rintro ⟨h1, h2⟩
      exact le_antisymm (hdist_le2 v ⟨h1, h2⟩) (hdist_ge2 v ⟨h1, by omega⟩)
    · rintro ⟨h1, h2⟩
      have hn1 : 1 < n := by
        by_contra hle1; have hn1' : n = 1 := by dsimp [n, vs] at hle1 ⊢; omega
        have : baseU2 = 2 + 3 * n + m := by rw [← hbase_eq, hn1']; simp
        omega
      set d := (v.1 - (2 + 3 * n + m)) / (n - 1)
      have hdiv_lt : d < n + m := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : (n - 1) * (n + m) = (n + m) * (n - 1) := mul_comm _ _
        omega
      let par : {u // u ∈ x.graph.vertices} :=
        ⟨2 + 2 * n + d, (hmemV _).mpr (by
          have : n + m ≤ n * (n + m) := Nat.le_mul_of_pos_left _ hnpos
          dsimp [B]; omega)⟩
      have hpar_band : 2 + 2 * n ≤ par.1 ∧ par.1 < 2 + 3 * n + m :=
        ⟨by dsimp [par]; exact Nat.le_add_right _ _,
         by dsimp [par]; exact (Nat.add_lt_add_left hdiv_lt (2 + 2 * n)).trans_eq (by ring)⟩
      have hadj_par : x.graph.induced.Adj par v :=
        (hadj_iff par v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hpar_band.1, hpar_band.2, h1, h2, hn1,
            by dsimp [par]; exact (Nat.add_sub_cancel_left (2 + 2 * n) d).symm⟩)))))))
      have hle3 : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 3 :=
        (distToLandmarks_le_add_one_of_adj hadj_par.symm).trans
          (add_le_add (hdist_le2 par hpar_band) le_rfl)
      have hge3 : 3 ≤ distToLandmarks x.graph.induced (bnpLandmarkFinset x) v := by
        obtain ⟨u, huL, hueq⟩ := exists_mem_distToLandmarks_eq ⟨u1, hu1L⟩ v
        rw [← hueq]
        have hge2 := hdist_ge2 v ⟨by omega, h2⟩; rw [← hueq] at hge2
        by_contra hlt; push Not at hlt
        have hed2 : x.graph.induced.edist v u = 2 := by
          cases hd : x.graph.induced.edist v u with
          | top => simp [hd] at hlt
          | coe k =>
            rw [hd] at hlt hge2
            have hk1 : k < 3 := by exact_mod_cast hlt
            have hk2 : 2 ≤ k := by exact_mod_cast hge2
            simp [show k = 2 by omega]
        rw [SimpleGraph.edist_comm] at hed2
        obtain ⟨w, hwu, hdw⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one
          (show x.graph.induced.edist u v = (1 : ℕ) + 1 by rw [hed2]; norm_num)
        have hvw_adj : x.graph.induced.Adj w v := hwu; rw [hadj_iff] at hvw_adj
        have hw_par : 2 + 2 * n ≤ w.1 ∧ w.1 < 2 + 3 * n + m := by omega
        have hw_ge2 := (hdist_ge2 w ⟨hw_par.1, by omega⟩).trans (distToLandmarks_le_edist huL)
        rw [SimpleGraph.edist_comm, hdw] at hw_ge2; norm_num at hw_ge2
      exact le_antisymm hle3 hge3
    · intro h1
      have hadj2 : x.graph.induced.Adj v u2 :=
        ((hadj_iff u2 v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨rfl, h1⟩)))))))))).symm
      have hle : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≤ 1 :=
        (distToLandmarks_le_edist hu2L).trans (SimpleGraph.edist_eq_one_iff_adj.mpr hadj2).le
      have hne0 : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≠ 0 := fun h0 ↦ by
        have := (hmemL v).mp (distToLandmarks_eq_zero_iff.mp h0); dsimp [baseU2] at h1; omega
      cases hd : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v with
      | top => simp [hd] at hle
      | coe k =>
        rw [hd] at hle hne0; have hk : k ≤ 1 := by exact_mod_cast hle
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h]); simp [show k = 1 by omega]
  have hL : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) := by
    rw [isLandmarkSet_iff]
    intro v
    obtain ⟨u, huL, hueq⟩ := exists_mem_distToLandmarks_eq ⟨u1, hu1L⟩ v
    refine ⟨u, huL, SimpleGraph.edist_ne_top_iff_reachable.mp ?_⟩
    rw [hueq]; have hr := hreach_band v
    by_cases h1 : v.1 < 2
    · rw [hr.1 h1]; simp
    · by_cases h2 : v.1 < 2 + 2 * n
      · rw [hr.2.1 ⟨by omega, h2⟩]; simp
      · by_cases h3 : v.1 < 2 + 3 * n + m
        · rw [hr.2.2.1 ⟨by omega, h3⟩]; simp
        · by_cases h4 : v.1 < baseU2
          · rw [hr.2.2.2.1 ⟨by omega, h4⟩]; simp
          · rw [hr.2.2.2.2 (by omega)]; simp
  exact ⟨hL, hreach_band⟩

/-- **Correctness of `satToBNP`** (Lemma 12, `main.tex:722-759`):
`satToBNP φ ∈ BNP ↔ φ ∈ SAT`. -/
theorem satToBNP_mem_iff (φ : CNF ℕ) :
    satToBNP φ ∈ BNP ↔ φ ∈ SAT := by
  classical
  by_cases hempC : φ.any List.isEmpty = true
  · simp only [satToBNP, hempC, ↓reduceIte]
    refine ⟨fun h ↦ absurd h bnpNoTwoLandmarks_notMem, fun hsat ↦ ?_⟩
    exfalso
    obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hempC
    have hcnil : c = [] := List.isEmpty_iff.mp hce
    obtain ⟨σ, hσ⟩ := hsat
    have h1 := List.all_eq_true.mp hσ c hc
    simp [hcnil] at h1
  · have hnoEmpty : ∀ c ∈ φ, c ≠ [] := by
      intro c hc hnil
      apply hempC
      exact List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩
    by_cases hnoVars : (satVars φ).isEmpty = true
    · simp only [satToBNP, hempC, Bool.false_eq_true, ↓reduceIte, hnoVars]
      have hφnil : φ = [] := by
        cases hφ : φ with
        | nil => rfl
        | cons c cs =>
          have hcne : c ≠ [] := hnoEmpty c (hφ ▸ List.mem_cons_self)
          cases hc : c with
          | nil => exact absurd hc hcne
          | cons l ls =>
            have hvmem : l.1 ∈ satVars φ := (mem_satVars φ l.1).mpr
              ⟨c, hφ ▸ List.mem_cons_self, l.2, hc ▸ List.mem_cons_self⟩
            have hvnil : satVars φ = [] := List.isEmpty_iff.mp hnoVars
            rw [hvnil] at hvmem; cases hvmem
      subst hφnil
      exact ⟨fun _ ↦ ⟨fun _ ↦ false, rfl⟩, fun _ ↦ bnpYesTwoLandmarks_mem⟩
    · simp only [satToBNP, hempC, Bool.false_eq_true, ↓reduceIte, hnoVars]
      set vs := satVars φ
      set n := vs.length
      set m := φ.length
      set B := 1 + n + n * (n + m)
      set baseU2 := 2 + 2 * n + n * (n + m)
      set x : BNPInstance := ⟨satGraph φ, [0, 1], 2 * B * B⟩
      have hnpos : 0 < n := by
        have hne : vs ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hnoVars)
        exact List.length_pos_of_ne_nil hne
      have hbase_eq : 2 + 3 * n + m + (n - 1) * (n + m) = baseU2 := satBase_eq hnpos
      have htot : 2 * B = baseU2 + n * (n + m) := by dsimp [B, baseU2]; omega
      have hmemV : ∀ u, u ∈ x.graph.vertices ↔ u < 2 * B := fun u ↦ by
        simp [x, satGraph, vs, n, m, B]
      let u1 : {u // u ∈ x.graph.vertices} := ⟨0, (hmemV 0).mpr (by dsimp [B]; omega)⟩
      let u2 : {u // u ∈ x.graph.vertices} := ⟨1, (hmemV 1).mpr (by dsimp [B]; omega)⟩
      have hmemL : ∀ v : {u // u ∈ x.graph.vertices}, v ∈ bnpLandmarkFinset x ↔ v.1 < 2 := by
        intro v
        rw [mem_bnpLandmarkFinset]
        simp only [x, List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hu1L : u1 ∈ bnpLandmarkFinset x := (hmemL u1).mpr (by dsimp [u1]; omega)
      have hu2L : u2 ∈ bnpLandmarkFinset x := (hmemL u2).mpr (by dsimp [u2]; omega)
      have hcardV : Fintype.card {u // u ∈ x.graph.vertices} = 2 * B := by
        rw [Graph.card_vertexSubtype]
        simp [x, satGraph, vs, n, m, B, List.toFinset_card_of_nodup List.nodup_range]
      have hL_pair : bnpLandmarkFinset x = {u1, u2} := by
        ext ⟨v, hv⟩; rw [mem_bnpLandmarkFinset]; simp [x, u1, u2]
      have hu12 : u1 ≠ u2 := by
        intro h; have := congrArg Subtype.val h; simp [u1, u2] at this
      have hcardL : (bnpLandmarkFinset x).card = 2 := by rw [hL_pair, Finset.card_pair hu12]
      have hadj_iff : ∀ a b : {u // u ∈ x.graph.vertices},
          x.graph.induced.Adj a b ↔
            (a.1 < 2 ∧ 2 ≤ b.1 ∧ b.1 < 2 + 2 * n) ∨ (b.1 < 2 ∧ 2 ≤ a.1 ∧ a.1 < 2 + 2 * n) ∨
            (2 ≤ a.1 ∧ a.1 < 2 + 2 * n ∧ 2 + 2 * n ≤ b.1 ∧ b.1 < 2 + 3 * n ∧
              (a.1 - 2) / 2 = b.1 - (2 + 2 * n)) ∨
            (2 ≤ b.1 ∧ b.1 < 2 + 2 * n ∧ 2 + 2 * n ≤ a.1 ∧ a.1 < 2 + 3 * n ∧
              (b.1 - 2) / 2 = a.1 - (2 + 2 * n)) ∨
            (2 ≤ a.1 ∧ a.1 < 2 + 2 * n ∧ 2 + 3 * n ≤ b.1 ∧ b.1 < 2 + 3 * n + m ∧
              (vs.getD ((a.1 - 2) / 2) 0, decide ((a.1 - 2) % 2 = 0)) ∈
                φ.getD (b.1 - (2 + 3 * n)) []) ∨
            (2 ≤ b.1 ∧ b.1 < 2 + 2 * n ∧ 2 + 3 * n ≤ a.1 ∧ a.1 < 2 + 3 * n + m ∧
              (vs.getD ((b.1 - 2) / 2) 0, decide ((b.1 - 2) % 2 = 0)) ∈
                φ.getD (a.1 - (2 + 3 * n)) []) ∨
            (2 + 2 * n ≤ a.1 ∧ a.1 < 2 + 3 * n + m ∧ 2 + 3 * n + m ≤ b.1 ∧ b.1 < baseU2 ∧
              1 < n ∧ (b.1 - (2 + 3 * n + m)) / (n - 1) = a.1 - (2 + 2 * n)) ∨
            (2 + 2 * n ≤ b.1 ∧ b.1 < 2 + 3 * n + m ∧ 2 + 3 * n + m ≤ a.1 ∧ a.1 < baseU2 ∧
              1 < n ∧ (a.1 - (2 + 3 * n + m)) / (n - 1) = b.1 - (2 + 2 * n)) ∨
            (a.1 = 1 ∧ baseU2 ≤ b.1) ∨ (b.1 = 1 ∧ baseU2 ≤ a.1) :=
        fun a b ↦ by
          rw [Graph.induced_adj]
          exact satGraph_adj_iff φ hnpos ((hmemV a.1).mp a.2) ((hmemV b.1).mp b.2)
      obtain ⟨hL, hreach_band_raw⟩ := satGraph_dists φ hnoEmpty hnpos
      have hreach_band : ∀ v : {u // u ∈ x.graph.vertices},
          (v.1 < 2 → distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 0) ∧
          (2 ≤ v.1 ∧ v.1 < 2 + 2 * n →
            distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) ∧
          (2 + 2 * n ≤ v.1 ∧ v.1 < 2 + 3 * n + m →
            distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 2) ∧
          (2 + 3 * n + m ≤ v.1 ∧ v.1 < baseU2 →
            distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 3) ∧
          (baseU2 ≤ v.1 →
            distToLandmarks x.graph.induced (bnpLandmarkFinset x) v = 1) := hreach_band_raw
      have hd1_of_d2 : ∀ {w v : {u // u ∈ x.graph.vertices}},
          neighborhoodKernelAdj x.graph.induced (bnpLandmarkFinset x) w v →
          2 + 2 * n ≤ v.1 ∧ v.1 < 2 + 3 * n + m →
          distToLandmarks x.graph.induced (bnpLandmarkFinset x) w = 1 := by
        intro w v hkw hv
        have h1 := (neighborhoodKernelAdj_iff.mp hkw).2
        rw [(hreach_band v).2.2.1 hv] at h1
        cases hd : distToLandmarks x.graph.induced (bnpLandmarkFinset x) w with
        | top => simp [hd] at h1
        | coe k =>
          rw [hd] at h1; have hk : k + 1 = 2 := by exact_mod_cast h1
          simp [show k = 1 by omega]
      constructor
      · -- Backward: `x ∈ BNP → φ ∈ SAT`.
        intro hxBNP
        obtain ⟨_, _, _, _, assign, hpart, hsq⟩ := mem_BNP_iff.mp hxBNP
        have hEqB : ∀ u ∈ bnpLandmarkFinset x, (piece assign u).card = B :=
          (pieceSquareSum_le_mul_sq_iff hpart.assign_mem (c := B)
            (by rw [hcardV, hcardL])).mp (by
              have : 2 * B ^ 2 = 2 * B * B := by ring
              simpa [x, hcardL, this] using hsq)
        have hkern := (isNeighborhoodPartition_iff_kernelInNeighbor hL).mp hpart
        -- Step 1: Every leaf of `u₂` (`baseU2 ≤ v.1`) is assigned to `u₂`.
        have hu2_leaves : ∀ v : {u // u ∈ x.graph.vertices}, baseU2 ≤ v.1 → assign v = u2 := by
          intro v hv
          have hv_notL : v ∉ bnpLandmarkFinset x := by
            rw [hmemL]; dsimp [baseU2] at hv; omega
          obtain ⟨w, hkw, hw_eq⟩ := hkern.2.2 v hv_notL
          have hwadj := (hadj_iff w v).mp (neighborhoodKernelAdj_iff.mp hkw).1
          have hw1 : w = u2 := Subtype.ext (by dsimp [u2]; dsimp [baseU2] at hv hwadj; omega)
          rw [← hw_eq, hw1, hpart.assign_self hu2L]
        -- Step 2: Every `Y ∪ Φ` leaf (`2 + 3n + m ≤ v.1 < baseU2`) matches its parent's landmark.
        have hyf_leaves : ∀ (r : ℕ) (hr : r < n + m) (s : ℕ) (hs : s < n - 1),
            assign ⟨2 + 3 * n + m + (n - 1) * r + s, (hmemV _).mpr (by
              have h1 : (n - 1) * r + s < (n - 1) * (n + m) := by nlinarith
              omega)⟩ =
            assign ⟨2 + 2 * n + r, (hmemV _).mpr (by dsimp [B]; omega)⟩ := by
          intro r hr s hs
          have hn1 : 1 < n := by omega
          have hlt_base : 2 + 3 * n + m + (n - 1) * r + s < baseU2 := by
            have h1 : (n - 1) * r + s < (n - 1) * (n + m) := by nlinarith
            omega
          let lv : {u // u ∈ x.graph.vertices} :=
            ⟨2 + 3 * n + m + (n - 1) * r + s, (hmemV _).mpr (by omega)⟩
          have hlv_notL : lv ∉ bnpLandmarkFinset x := by rw [hmemL]; dsimp [lv]; omega
          obtain ⟨w, hkw, hw_eq⟩ := hkern.2.2 lv hlv_notL
          have hwadj := (hadj_iff w lv).mp (neighborhoodKernelAdj_iff.mp hkw).1
          have hdiv : (lv.1 - (2 + 3 * n + m)) / (n - 1) = r := by
            dsimp [lv]
            have hsub : 2 + 3 * n + m + (n - 1) * r + s - (2 + 3 * n + m) = (n - 1) * r + s := by
              omega
            rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
          have hw_eq_par : w = ⟨2 + 2 * n + r, (hmemV _).mpr (by dsimp [B]; omega)⟩ := by
            apply Subtype.ext; dsimp [lv] at hwadj hdiv ⊢; omega
          rw [← hw_eq, hw_eq_par]
        -- Step 3: No vertex `2 + 2n + r` (`r < n + m`) can be assigned to `u₂`!
        have hYF_in_u1 : ∀ (r : ℕ) (hr : r < n + m),
            assign ⟨2 + 2 * n + r, (hmemV _).mpr (by dsimp [B]; omega)⟩ = u1 := by
          intro r hr
          let yv : {u // u ∈ x.graph.vertices} :=
            ⟨2 + 2 * n + r, (hmemV _).mpr (by dsimp [B]; omega)⟩
          have hmem_a : assign yv ∈ bnpLandmarkFinset x := hpart.assign_mem yv
          have hlt2 : (assign yv).1 < 2 := (hmemL _).mp hmem_a
          by_contra hne
          have hy_u2 : assign yv = u2 := Subtype.ext (by
            have : (assign yv).1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
            dsimp [u2]; omega)
          -- Find a literal kernel in-neighbor `lit` of `yv` with `assign lit = u2`.
          have hyv_notL : yv ∉ bnpLandmarkFinset x := by rw [hmemL]; dsimp [yv]; omega
          obtain ⟨lit, hklit, hlit_eq⟩ := hkern.2.2 yv hyv_notL
          have hlit_adj := (hadj_iff lit yv).mp (neighborhoodKernelAdj_iff.mp hklit).1
          have hlit_d1 := hd1_of_d2 hklit ⟨by dsimp [yv]; omega, by dsimp [yv]; omega⟩
          have hlit_band : 2 ≤ lit.1 ∧ lit.1 < 2 + 2 * n := by
            by_contra hnot
            have hleaf : 2 + 3 * n + m ≤ lit.1 ∧ lit.1 < baseU2 := by dsimp [yv] at hlit_adj; omega
            have h3 := (hreach_band lit).2.2.2.1 hleaf
            rw [hlit_d1] at h3; norm_num at h3
          -- Now `piece assign u2` holds `{u2, lit, yv}`, `(n - 1)` leaves of `yv`, and `u2` leaves,
          -- totaling `1 + 1 + 1 + (n - 1) + n*(n+m) = B + 1 > B`!
          let S_u2 : Finset {u // u ∈ x.graph.vertices} :=
            (Finset.range (n * (n + m))).attach.image fun t ↦
              ⟨baseU2 + t.1, (hmemV _).mpr (by have := Finset.mem_range.mp t.2; omega)⟩
          let S_yv : Finset {u // u ∈ x.graph.vertices} :=
            (Finset.range (n - 1)).attach.image fun s ↦
              ⟨2 + 3 * n + m + (n - 1) * r + s.1, (hmemV _).mpr (by
                have := Finset.mem_range.mp s.2
                have h1 : (n - 1) * r + s.1 < (n - 1) * (n + m) := by nlinarith
                omega)⟩
          let S_big := insert u2 (insert lit (insert yv (S_yv ∪ S_u2)))
          have hsub : S_big ⊆ piece assign u2 := by
            intro w hw
            simp only [S_big, Finset.mem_insert, Finset.mem_union, S_yv, S_u2, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range] at hw
            rw [mem_piece]
            rcases hw with rfl | rfl | rfl | ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩
            · exact hpart.assign_self hu2L
            · exact hlit_eq.trans hy_u2
            · exact hy_u2
            · exact (hyf_leaves r hr s hs).trans hy_u2
            · exact hu2_leaves _ (by dsimp; omega)
          have hdisj_s : Disjoint S_yv S_u2 := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨t, _⟩, _, heq⟩ := Finset.mem_image.mp h2
            have hval := congrArg Subtype.val heq
            have hs' := Finset.mem_range.mp hs
            have hlt : (n - 1) * r + s < (n - 1) * (n + m) := by nlinarith
            dsimp at hval; omega
          have hnot_yv : yv ∉ S_yv ∪ S_u2 := by
            simp only [Finset.mem_union, S_yv, S_u2, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists, Subtype.ext_iff, not_or, not_exists]
            exact ⟨fun s _ ↦ by dsimp [yv]; omega, fun t _ ↦ by dsimp [yv, baseU2]; omega⟩
          have hnot_lit : lit ∉ insert yv (S_yv ∪ S_u2) := by
            simp only [Finset.mem_insert, Finset.mem_union, S_yv, S_u2, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Subtype.ext_iff, not_or, not_exists]
            exact ⟨by dsimp [yv]; omega, fun s _ ↦ by omega, fun t _ ↦ by dsimp [baseU2]; omega⟩
          have hnot_u2 : u2 ∉ insert lit (insert yv (S_yv ∪ S_u2)) := by
            simp only [Finset.mem_insert, Finset.mem_union, S_yv, S_u2, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Subtype.ext_iff, not_or, not_exists]
            exact ⟨by dsimp [u2]; omega, by dsimp [u2, yv]; omega,
              fun s _ ↦ by dsimp [u2]; omega, fun t _ ↦ by dsimp [u2, baseU2]; omega⟩
          have hcard_big : S_big.card = B + 1 := by
            dsimp only [S_big]
            rw [Finset.card_insert_of_notMem hnot_u2, Finset.card_insert_of_notMem hnot_lit,
              Finset.card_insert_of_notMem hnot_yv, Finset.card_union_of_disjoint hdisj_s]
            have hc1 : S_yv.card = n - 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
                have := congrArg Subtype.val h; dsimp at this; omega)),
                Finset.card_attach, Finset.card_range]
            have hc2 : S_u2.card = n * (n + m) := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
                have := congrArg Subtype.val h; dsimp at this; omega)),
                Finset.card_attach, Finset.card_range]
            rw [hc1, hc2]; dsimp [B]; omega
          have hle := Finset.card_le_card hsub
          rw [hcard_big, hEqB u2 hu2L] at hle
          omega
        -- Step 4: Count literals in `piece assign u1` — at most `n` (since `u1`, `Y ∪ Φ`, and
        -- their leaves already give `1 + n * (n + m)` vertices in `piece assign u1`).
        let litInA : Finset ℕ := (Finset.range (2 * n)).filter fun k ↦
          ∃ hk : 2 + k ∈ x.graph.vertices, assign ⟨2 + k, hk⟩ = u1
        have hlitInA_le : litInA.card ≤ n := by
          let P_lits : Finset {u // u ∈ x.graph.vertices} :=
            litInA.attach.image fun k ↦
              ⟨2 + k.1, (hmemV _).mpr (by
                have := Finset.mem_range.mp (Finset.mem_filter.mp k.2).1
                dsimp [B]; omega)⟩
          let P_yf : Finset {u // u ∈ x.graph.vertices} :=
            (Finset.range (n + m)).attach.image fun r ↦
              ⟨2 + 2 * n + r.1,
                (hmemV _).mpr (by have := Finset.mem_range.mp r.2; dsimp [B]; omega)⟩
          let P_yfl : Finset {u // u ∈ x.graph.vertices} :=
            ((Finset.range (n + m)) ×ˢ (Finset.range (n - 1))).attach.image fun rs ↦
              ⟨2 + 3 * n + m + (n - 1) * rs.1.1 + rs.1.2, (hmemV _).mpr (by
                obtain ⟨hr, hs⟩ := Finset.mem_product.mp rs.2
                have hr' := Finset.mem_range.mp hr; have hs' := Finset.mem_range.mp hs
                have h1 : (n - 1) * rs.1.1 + rs.1.2 < (n - 1) * (n + m) := by nlinarith
                omega)⟩
          have hsub : insert u1 (P_lits ∪ P_yf ∪ P_yfl) ⊆ piece assign u1 := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_union, P_lits, P_yf, P_yfl, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, litInA, Finset.mem_filter,
              Finset.mem_product, Finset.mem_range] at hw
            rw [mem_piece]
            rcases hw with rfl | ((⟨k, ⟨_, _, ha⟩, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩)
            · exact hpart.assign_self hu1L
            · exact ha
            · exact hYF_in_u1 r hr
            · exact (hyf_leaves r hr s hs).trans (hYF_in_u1 r hr)
          have hdisj1 : Disjoint P_lits P_yf := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨r, _⟩, _, heq⟩ := Finset.mem_image.mp h2
            have hval := congrArg Subtype.val heq
            have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; dsimp at hval; omega
          have hdisj2 : Disjoint (P_lits ∪ P_yf) P_yfl := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
            obtain ⟨⟨⟨r, s⟩, _⟩, _, rfl⟩ := Finset.mem_image.mp h2
            rcases Finset.mem_union.mp h1 with h | h
            · obtain ⟨⟨k, hk⟩, _, heq⟩ := Finset.mem_image.mp h
              have hval := congrArg Subtype.val heq
              have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; dsimp at hval; omega
            · obtain ⟨⟨r', hr'⟩, _, heq⟩ := Finset.mem_image.mp h
              have hval := congrArg Subtype.val heq
              have := Finset.mem_range.mp hr'; dsimp at hval; omega
          have hnot_u1 : u1 ∉ P_lits ∪ P_yf ∪ P_yfl := by
            simp only [Finset.mem_union, P_lits, P_yf, P_yfl, Finset.mem_image, Finset.mem_attach,
              true_and, Subtype.exists, Subtype.ext_iff, not_or, not_exists]
            exact ⟨⟨fun k _ ↦ by dsimp [u1]; omega, fun r _ ↦ by dsimp [u1]; omega⟩,
              fun rs _ ↦ by dsimp [u1]; omega⟩
          have hc_lits : P_lits.card = litInA.card := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
              have := congrArg Subtype.val h; dsimp at this; omega)), Finset.card_attach]
          have hc_yf : P_yf.card = n + m := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
              have := congrArg Subtype.val h; dsimp at this; omega)),
              Finset.card_attach, Finset.card_range]
          have hc_yfl : P_yfl.card = (n + m) * (n - 1) := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
              have hval := congrArg Subtype.val h; dsimp at hval
              obtain ⟨_, hs1⟩ := Finset.mem_product.mp a.2
              obtain ⟨_, hs2⟩ := Finset.mem_product.mp b.2
              have hs1' := Finset.mem_range.mp hs1
              have hs2' := Finset.mem_range.mp hs2
              have hn1 : 0 < n - 1 := by omega
              have hEq : (n - 1) * a.1.1 + a.1.2 = (n - 1) * b.1.1 + b.1.2 := by omega
              have hq : a.1.1 = b.1.1 := by
                have hq1 := congrArg (· / (n - 1)) hEq
                simp only [Nat.mul_add_div hn1, Nat.div_eq_of_lt hs1',
                  Nat.div_eq_of_lt hs2', add_zero] at hq1
                exact hq1
              exact Prod.ext hq (by rw [hq] at hEq; omega))),
              Finset.card_attach, Finset.card_product, Finset.card_range, Finset.card_range]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_u1, Finset.card_union_of_disjoint hdisj2,
            Finset.card_union_of_disjoint hdisj1, hc_lits, hc_yf, hc_yfl, hEqB u1 hu1L] at hle
          have hmul : (n + m) + (n + m) * (n - 1) = n * (n + m) := by
            calc (n + m) + (n + m) * (n - 1) = (n + m) * (1 + (n - 1)) := by ring
              _ = (n + m) * n := by rw [Nat.add_sub_of_le hnpos]
              _ = n * (n + m) := mul_comm _ _
          dsimp [B] at hle; omega
        -- Step 5: For every `i < n`, at least one of `2*i`, `2*i+1` is in `litInA`!
        have hpair_ge1 : ∀ i < n, 2 * i ∈ litInA ∨ 2 * i + 1 ∈ litInA := by
          intro i hi
          let yi : {u // u ∈ x.graph.vertices} :=
            ⟨2 + 2 * n + i, (hmemV _).mpr (by dsimp [B]; omega)⟩
          have hyi_notL : yi ∉ bnpLandmarkFinset x := by rw [hmemL]; dsimp [yi]; omega
          obtain ⟨w, hkw, hw_eq⟩ := hkern.2.2 yi hyi_notL
          have hwu1 : assign w = u1 := hw_eq.trans (hYF_in_u1 i (by omega))
          have hwadj := (hadj_iff w yi).mp (neighborhoodKernelAdj_iff.mp hkw).1
          have hwd1 := hd1_of_d2 hkw ⟨by dsimp [yi]; omega, by dsimp [yi]; omega⟩
          have hw_val : w.1 = 2 + 2 * i ∨ w.1 = 2 + 2 * i + 1 := by
            have hw_lit : 2 ≤ w.1 ∧ w.1 < 2 + 2 * n := by
              by_contra hnot
              have hleaf : 2 + 3 * n + m ≤ w.1 ∧ w.1 < baseU2 := by dsimp [yi] at hwadj; omega
              have h3 := (hreach_band w).2.2.2.1 hleaf
              rw [hwd1] at h3; norm_num at h3
            dsimp [yi] at hwadj; omega
          rcases hw_val with h0 | h1
          · left
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hmemV _).mpr (by
              dsimp [B]; omega), ?_⟩
            have : (⟨2 + 2 * i, (hmemV _).mpr (by dsimp [B]; omega)⟩ :
                {u // u ∈ x.graph.vertices}) = w := Subtype.ext h0.symm
            rw [this, hwu1]
          · right
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hmemV _).mpr (by
              dsimp [B]; omega), ?_⟩
            have : (⟨2 + (2 * i + 1), (hmemV _).mpr (by dsimp [B]; omega)⟩ :
                {u // u ∈ x.graph.vertices}) = w := Subtype.ext (by dsimp; omega)
            rw [this, hwu1]
        -- Since `|litInA| ≤ n` and each of the `n` disjoint pairs `{2i, 2i+1}` intersects `litInA`,
        -- NO pair can have BOTH `2i` and `2i+1` in `litInA`!
        have hnot_both : ∀ i < n, ¬ (2 * i ∈ litInA ∧ 2 * i + 1 ∈ litInA) := by
          intro i0 hi0 ⟨h0, h1⟩
          have hge : n + 1 ≤ litInA.card := by
            let f : ℕ → Finset ℕ := fun i ↦ litInA ∩ {2 * i, 2 * i + 1}
            have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) f := by
              intro a _ b _ hne
              change Disjoint (f a) (f b)
              rw [Finset.disjoint_left]; intro k hk1 hk2
              simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
              omega
            have hsub : (Finset.range n).biUnion f ⊆ litInA :=
              Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
            have hsum_ge : n + 1 ≤ ∑ i ∈ Finset.range n, (f i).card := by
              have hterm : ∀ i ∈ Finset.range n,
                  (1 + if i = i0 then 1 else 0) ≤ (f i).card := by
                intro i hi
                have hi' := Finset.mem_range.mp hi
                by_cases hEq : i = i0
                · subst hEq
                  have hsub2 : ({2 * i, 2 * i + 1} : Finset ℕ) ⊆ f i := by
                    intro k hk
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                    rcases hk with rfl | rfl
                    · exact Finset.mem_inter.mpr ⟨h0, by simp⟩
                    · exact Finset.mem_inter.mpr ⟨h1, by simp⟩
                  have hc := Finset.card_le_card hsub2
                  rw [Finset.card_pair (by omega)] at hc
                  simp [hc]
                · simp only [hEq, ↓reduceIte, add_zero]
                  rcases hpair_ge1 i hi' with hm | hm
                  · exact Finset.card_pos.mpr ⟨2 * i, Finset.mem_inter.mpr ⟨hm, by simp⟩⟩
                  · exact Finset.card_pos.mpr ⟨2 * i + 1, Finset.mem_inter.mpr ⟨hm, by simp⟩⟩
              calc n + 1 = ∑ i ∈ Finset.range n, (1 + if i = i0 then 1 else 0) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
                      mul_one, Finset.sum_ite_eq']
                    simp [Finset.mem_range.mpr hi0]
                _ ≤ ∑ i ∈ Finset.range n, (f i).card := Finset.sum_le_sum hterm
            have hcard_u := Finset.card_biUnion hdisj
            exact hsum_ge.trans (hcard_u ▸ Finset.card_le_card hsub)
          omega
        -- Construct satisfying assignment `σ : ℕ → Bool`!
        let σ : ℕ → Bool := fun v ↦
          decide (∃ i < n, vs.getD i 0 = v ∧ 2 * i ∈ litInA)
        refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        let cj : {u // u ∈ x.graph.vertices} := ⟨2 + 3 * n + j, (hmemV _).mpr (by dsimp [B]; omega)⟩
        have hcj_notL : cj ∉ bnpLandmarkFinset x := by rw [hmemL]; dsimp [cj]; omega
        obtain ⟨w, hkw, hw_eq⟩ := hkern.2.2 cj hcj_notL
        have hwu1 : assign w = u1 := hw_eq.trans (by
          have := hYF_in_u1 (n + j) (by omega)
          have hEq : (⟨2 + 2 * n + (n + j), (hmemV _).mpr (by dsimp [B]; omega)⟩ :
              {u // u ∈ x.graph.vertices}) = cj := Subtype.ext (by dsimp [cj]; omega)
          rwa [hEq] at this)
        have hwadj := (hadj_iff w cj).mp (neighborhoodKernelAdj_iff.mp hkw).1
        have hwd1 := hd1_of_d2 hkw ⟨by dsimp [cj]; omega, by dsimp [cj]; omega⟩
        have hw_spec : 2 ≤ w.1 ∧ w.1 < 2 + 2 * n ∧
            (vs.getD ((w.1 - 2) / 2) 0, decide ((w.1 - 2) % 2 = 0)) ∈ φ.getD j [] := by
          have hw_lit : 2 ≤ w.1 ∧ w.1 < 2 + 2 * n := by
            by_contra hnot
            have hleaf : 2 + 3 * n + m ≤ w.1 ∧ w.1 < baseU2 := by dsimp [cj] at hwadj; omega
            have h3 := (hreach_band w).2.2.2.1 hleaf
            rw [hwd1] at h3; norm_num at h3
          dsimp [cj] at hwadj
          rcases hwadj with h | h | h | h | ⟨h1, h2, _, _, hm⟩ | h | h | h | h | h
          all_goals try omega
          have hsub : 2 + 3 * n + j - (2 + 3 * n) = j := by omega
          exact ⟨h1, h2, by simpa [hsub] using hm⟩
        set i := (w.1 - 2) / 2
        have hi : i < n := by omega
        have hmem_c : (vs.getD i 0, decide ((w.1 - 2) % 2 = 0)) ∈ φ[j] := by
          rw [← List.getD_eq_getElem φ [] hj]; exact hw_spec.2.2
        rw [Clause.eval_eq_true_iff]
        refine ⟨(vs.getD i 0, decide ((w.1 - 2) % 2 = 0)), hmem_c, ?_⟩
        by_cases hev : (w.1 - 2) % 2 = 0
        · simp only [hev, decide_true, σ, decide_eq_true_eq]
          refine ⟨i, hi, rfl, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            (hmemV _).mpr (by dsimp [B]; omega), ?_⟩⟩
          have hEq : (⟨2 + 2 * i, (hmemV _).mpr (by dsimp [B]; omega)⟩ :
              {u // u ∈ x.graph.vertices}) = w := Subtype.ext (by dsimp; omega)
          rw [hEq, hwu1]
        · simp only [hev, decide_false, σ, decide_eq_false_iff_not, not_exists, not_and]
          intro i' hi' hveq h2i'
          have hi_eq : i' = i := by
            rw [List.getD_eq_getElem vs 0 hi', List.getD_eq_getElem vs 0 hi] at hveq
            exact (List.Nodup.getElem_inj_iff (nodup_satVars φ)).mp hveq
          subst hi_eq
          have h2i1 : 2 * i + 1 ∈ litInA := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              (hmemV _).mpr (by dsimp [B]; omega), ?_⟩
            have hEq : (⟨2 + (2 * i + 1), (hmemV _).mpr (by dsimp [B]; omega)⟩ :
                {u // u ∈ x.graph.vertices}) = w := Subtype.ext (by dsimp; omega)
            rw [hEq, hwu1]
          exact hnot_both i hi ⟨h2i', h2i1⟩
      · -- Forward: `φ ∈ SAT → x ∈ BNP`.
        rintro ⟨σ, hσ⟩
        let assignVal : ℕ → ℕ := fun u ↦
          if u = 0 then 0
          else if u = 1 then 1
          else if u < 2 + 2 * n then
            if σ (vs.getD ((u - 2) / 2) 0) == decide ((u - 2) % 2 = 0) then 0 else 1
          else if u < baseU2 then 0
          else 1
        have hassignVal_lt : ∀ u, assignVal u < 2 := fun u ↦ by
          dsimp only [assignVal]; split_ifs <;> omega
        let assign : {u // u ∈ x.graph.vertices} → {u // u ∈ x.graph.vertices} :=
          fun v ↦ ⟨assignVal v.1, (hmemV _).mpr (by have := hassignVal_lt v.1; dsimp [B]; omega)⟩
        rw [mem_BNP_iff]
        refine ⟨by simp [x, satGraph],
          fun u hu ↦ (hmemV u).mpr (by simp [x] at hu; dsimp [B]; omega),
          ⟨u1, hu1L⟩, hL, assign, ?_, ?_⟩
        · rw [isNeighborhoodPartition_iff_kernelInNeighbor hL]
          refine ⟨fun v ↦ (hmemL _).mpr (hassignVal_lt v.1),
            fun u hu ↦ Subtype.ext (by
              have hult := (hmemL u).mp hu
              dsimp [assign, assignVal]; split_ifs <;> omega),
            fun v hv ↦ ?_⟩
          have hvlt : v.1 < 2 * B := (hmemV v.1).mp v.2
          have hvge2 : 2 ≤ v.1 := by have := mt (hmemL v).mpr hv; omega
          have hv0 : v.1 ≠ 0 := by omega
          have hv1 : v.1 ≠ 1 := by omega
          by_cases hlit : v.1 < 2 + 2 * n
          · -- Literal vertex: in-neighbor is `assign v` (`u1` or `u2`)!
            refine ⟨assign v, ?_, ?_⟩
            · rw [neighborhoodKernelAdj_iff]
              have hal : (assign v).1 < 2 := hassignVal_lt v.1
              refine ⟨(hadj_iff _ v).mpr (Or.inl ⟨hal, hvge2, hlit⟩), ?_⟩
              rw [(hreach_band (assign v)).1 hal, (hreach_band v).2.1 ⟨hvge2, hlit⟩]; rfl
            · apply Subtype.ext
              have hal : assignVal v.1 < 2 := hassignVal_lt v.1
              change assignVal (assignVal v.1) = assignVal v.1
              by_cases h0 : assignVal v.1 = 0
              · rw [h0]; rfl
              · rw [show assignVal v.1 = 1 by omega]; rfl
          · by_cases hy : v.1 < 2 + 3 * n
            · -- Variable vertex `y_i`: in-neighbor is its true literal!
              set i := v.1 - (2 + 2 * n)
              let w : {u // u ∈ x.graph.vertices} :=
                ⟨2 + 2 * i + if σ (vs.getD i 0) then 0 else 1,
                  (hmemV _).mpr (by split_ifs <;> dsimp [B] <;> omega)⟩
              refine ⟨w, ?_, ?_⟩
              · rw [neighborhoodKernelAdj_iff]
                refine ⟨(hadj_iff w v).mpr (Or.inr (Or.inr (Or.inl
                  ⟨by dsimp [w]; split_ifs <;> omega, by dsimp [w]; split_ifs <;> omega,
                    by omega, hy, by dsimp [w]; split_ifs <;> omega⟩))), ?_⟩
                rw [(hreach_band w).2.1 ⟨by dsimp [w]; split_ifs <;> omega,
                    by dsimp [w]; split_ifs <;> omega⟩,
                  (hreach_band v).2.2.1 ⟨by omega, by omega⟩]; rfl
              · apply Subtype.ext
                have hv_ltb : v.1 < baseU2 := by
                  have h1 : n ≤ n * (n + m) := Nat.le_mul_of_pos_right _ (by omega)
                  rw [show baseU2 = 2 + 2 * n + n * (n + m) from rfl]; omega
                have hw0 : w.1 ≠ 0 := by change 2 + 2 * i + _ ≠ 0; omega
                have hw1 : w.1 ≠ 1 := by change 2 + 2 * i + _ ≠ 1; omega
                have hw_lt : w.1 < 2 + 2 * n := by dsimp [w]; split_ifs <;> omega
                simp only [assign, assignVal, hv0, hv1, hlit, hv_ltb, hw0, hw1, hw_lt, ↓reduceIte]
                cases hσi : σ (vs.getD i 0) <;>
                  simp only [w, hσi, Bool.false_eq_true, ↓reduceIte]
                · rw [show (2 + 2 * i + 1 - 2) / 2 = i by omega, hσi]; simp
                · rw [show (2 + 2 * i + 0 - 2) / 2 = i by omega, hσi]; simp
            · by_cases hcl : v.1 < 2 + 3 * n + m
              · -- Clause vertex `ϕ_j`: in-neighbor is a true literal of clause `φ[j]`!
                set j := v.1 - (2 + 3 * n)
                have hj : j < m := by omega
                have hc_true := List.all_eq_true.mp hσ φ[j] (List.getElem_mem hj)
                obtain ⟨⟨var, pol⟩, hlit_in, hval_true⟩ :=
                  (Clause.eval_eq_true_iff σ φ[j]).mp hc_true
                have hvar_in : var ∈ vs := (mem_satVars φ var).mpr
                  ⟨φ[j], List.getElem_mem hj, pol, hlit_in⟩
                obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvar_in
                have hget_i : vs.getD i 0 = var := by rw [List.getD_eq_getElem vs 0 hi, hvi]
                let w : {u // u ∈ x.graph.vertices} :=
                  ⟨2 + 2 * i + if pol then 0 else 1,
                    (hmemV _).mpr (by split_ifs <;> dsimp [B] <;> omega)⟩
                refine ⟨w, ?_, ?_⟩
                · rw [neighborhoodKernelAdj_iff]
                  refine ⟨(hadj_iff w v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨by dsimp [w]; split_ifs <;> omega, by dsimp [w]; split_ifs <;> omega,
                      by omega, hcl, ?_⟩))))), ?_⟩
                  · rw [List.getD_eq_getElem φ [] hj]
                    cases pol <;> dsimp [w]
                    · simp only [show (2 + 2 * i + 1 - 2) / 2 = i by omega,
                        show ¬ (2 + 2 * i + 1 - 2) % 2 = 0 by omega, hget_i, decide_false]
                      exact hlit_in
                    · simp only [show (2 + 2 * i - 2) / 2 = i by omega,
                        show (2 + 2 * i - 2) % 2 = 0 by omega, hget_i, decide_true]
                      exact hlit_in
                  · rw [(hreach_band w).2.1 ⟨by dsimp [w]; split_ifs <;> omega,
                        by dsimp [w]; split_ifs <;> omega⟩,
                      (hreach_band v).2.2.1 ⟨by omega, hcl⟩]; rfl
                · apply Subtype.ext
                  have hv_ltb : v.1 < baseU2 := by
                    have h1 : n + m ≤ n * (n + m) := Nat.le_mul_of_pos_left _ hnpos
                    rw [show baseU2 = 2 + 2 * n + n * (n + m) from rfl]; omega
                  have hw0 : w.1 ≠ 0 := by change 2 + 2 * i + _ ≠ 0; omega
                  have hw1 : w.1 ≠ 1 := by change 2 + 2 * i + _ ≠ 1; omega
                  have hw_lt : w.1 < 2 + 2 * n := by dsimp [w]; split_ifs <;> omega
                  simp only [assign, assignVal, hv0, hv1, hlit, hv_ltb, hw0, hw1, hw_lt, ↓reduceIte]
                  cases pol <;> simp only [w, Bool.false_eq_true, ↓reduceIte]
                  · rw [show (2 + 2 * i + 1 - 2) / 2 = i by omega, hget_i]; simp [hval_true]
                  · rw [show (2 + 2 * i + 0 - 2) / 2 = i by omega, hget_i]; simp [hval_true]
              · by_cases hyfl : v.1 < baseU2
                · -- Leaf of `Y ∪ Φ`: in-neighbor is its parent in `Y ∪ Φ`!
                  have hn1 : 1 < n := by
                    by_contra hle1; have hn1' : n = 1 := by omega
                    have : baseU2 = 2 + 3 * n + m := by rw [← hbase_eq, hn1']; simp
                    omega
                  set d := (v.1 - (2 + 3 * n + m)) / (n - 1)
                  have hdiv_lt : d < n + m := by
                    rw [Nat.div_lt_iff_lt_mul (by omega)]
                    have : (n - 1) * (n + m) = (n + m) * (n - 1) := mul_comm _ _
                    omega
                  let par : {u // u ∈ x.graph.vertices} :=
                    ⟨2 + 2 * n + d, (hmemV _).mpr (by
                      have : n + m ≤ n * (n + m) := Nat.le_mul_of_pos_left _ hnpos
                      dsimp [B]; omega)⟩
                  have hpar_band : 2 + 2 * n ≤ par.1 ∧ par.1 < 2 + 3 * n + m :=
                    ⟨by dsimp [par]; exact Nat.le_add_right _ _,
                     by dsimp [par]; exact (Nat.add_lt_add_left hdiv_lt (2 + 2 * n)).trans_eq
                          (by ring)⟩
                  refine ⟨par, ?_, ?_⟩
                  · rw [neighborhoodKernelAdj_iff]
                    refine ⟨(hadj_iff par v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl ⟨hpar_band.1, hpar_band.2, by omega, hyfl, hn1,
                        by dsimp [par]; exact (Nat.add_sub_cancel_left (2 + 2 * n) d).symm⟩))))))),
                      ?_⟩
                    rw [(hreach_band par).2.2.1 hpar_band,
                      (hreach_band v).2.2.2.1 ⟨by omega, hyfl⟩]; rfl
                  · apply Subtype.ext
                    have hp0 : par.1 ≠ 0 := by omega
                    have hp1 : par.1 ≠ 1 := by omega
                    have hpn : ¬ par.1 < 2 + 2 * n := by omega
                    have hpb : par.1 < baseU2 := by
                      have h1 : n + m ≤ n * (n + m) := Nat.le_mul_of_pos_left _ hnpos
                      have h2 : baseU2 = 2 + 2 * n + n * (n + m) := rfl
                      omega
                    simp [assign, assignVal, hv0, hv1, hlit, hyfl, hp0, hp1, hpn, hpb]
                · -- Leaf of `u₂`: in-neighbor is `u₂`!
                  refine ⟨u2, ?_, ?_⟩
                  · rw [neighborhoodKernelAdj_iff]
                    refine ⟨(hadj_iff u2 v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))))))), ?_⟩
                    rw [(hreach_band u2).1 (by dsimp [u2]; omega),
                      (hreach_band v).2.2.2.2 (by omega)]; rfl
                  · apply Subtype.ext
                    simp [assign, assignVal, hv0, hv1, hlit, hyfl, u2]
        · -- Compute exact piece sizes `|piece assign u1| = B` and `|piece assign u2| = B`!
          have hcard_u2 : (piece assign u2).card = B := by
            let S_lits : Finset {u // u ∈ x.graph.vertices} :=
              (Finset.range n).attach.image fun i ↦
                ⟨2 + 2 * i.1 + if σ (vs.getD i.1 0) then 1 else 0,
                  (hmemV _).mpr (by
                    have := Finset.mem_range.mp i.2; split_ifs <;> dsimp [B] <;> omega)⟩
            let S_leaves : Finset {u // u ∈ x.graph.vertices} :=
              (Finset.range (n * (n + m))).attach.image fun t ↦
                ⟨baseU2 + t.1, (hmemV _).mpr (by have := Finset.mem_range.mp t.2; omega)⟩
            have hP : piece assign u2 = insert u2 (S_lits ∪ S_leaves) := by
              ext v
              have hvlt : v.1 < 2 * B := (hmemV v.1).mp v.2
              simp only [mem_piece, Finset.mem_insert, Finset.mem_union, S_lits, S_leaves,
                Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
                Subtype.ext_iff]
              constructor
              · intro heq
                dsimp only [assign, assignVal, u2] at heq
                by_cases h0 : v.1 = 0
                · simp [h0] at heq
                · by_cases h1 : v.1 = 1
                  · exact Or.inl h1
                  · by_cases hlit : v.1 < 2 + 2 * n
                    · simp only [h0, h1, hlit, ↓reduceIte] at heq
                      right; left
                      have hdm := Nat.div_add_mod (v.1 - 2) 2
                      have hml : (v.1 - 2) % 2 < 2 := Nat.mod_lt _ (by omega)
                      refine ⟨(v.1 - 2) / 2, by omega, ?_⟩
                      by_cases hev : (v.1 - 2) % 2 = 0
                      · by_cases hσ : σ (vs.getD ((v.1 - 2) / 2) 0) = true
                        · rw [hσ] at heq; simp [hev] at heq
                        · rw [ite_eq_right hσ]; omega
                      · by_cases hσ : σ (vs.getD ((v.1 - 2) / 2) 0) = true
                        · rw [ite_eq_left hσ]; omega
                        · rw [Bool.eq_false_iff.mpr hσ] at heq; simp [hev] at heq
                    · by_cases hyb : v.1 < baseU2
                      · simp [h0, h1, hlit, hyb] at heq
                      · right; right; exact ⟨v.1 - baseU2, by omega, by omega⟩
              · rintro (h1 | ⟨i, hi, hv_eq⟩ | ⟨t, ht, hv_eq⟩)
                · simp [assign, assignVal, u2, h1]
                · have hv0 : v.1 ≠ 0 := by rw [← hv_eq]; split_ifs <;> omega
                  have hv1 : v.1 ≠ 1 := by rw [← hv_eq]; split_ifs <;> omega
                  have hlit : v.1 < 2 + 2 * n := by rw [← hv_eq]; split_ifs <;> omega
                  simp only [assign, assignVal, u2, hv0, hv1, hlit, ↓reduceIte]
                  cases hσi : σ (vs.getD i 0) <;>
                    simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hv_eq
                  · have h1 : (v.1 - 2) / 2 = i := by omega
                    have h2 : (v.1 - 2) % 2 = 0 := by omega
                    rw [h1, hσi]; simp [h2]
                  · have h1 : (v.1 - 2) / 2 = i := by omega
                    have h2 : ¬ (v.1 - 2) % 2 = 0 := by omega
                    rw [h1, hσi]; simp [h2]
                · have hv0 : v.1 ≠ 0 := by dsimp [baseU2] at hv_eq; omega
                  have hv1 : v.1 ≠ 1 := by dsimp [baseU2] at hv_eq; omega
                  have hlit : ¬ v.1 < 2 + 2 * n := by dsimp [baseU2] at hv_eq; omega
                  have hbase : ¬ v.1 < baseU2 := by omega
                  simp [assign, assignVal, u2, hv0, hv1, hlit, hbase]
            have hdisj : Disjoint S_lits S_leaves := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
              obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨⟨t, _⟩, _, heq⟩ := Finset.mem_image.mp h2
              have hval := congrArg Subtype.val heq
              have := Finset.mem_range.mp hi; dsimp [baseU2] at hval; split_ifs at hval <;> omega
            have hnot_u2 : u2 ∉ S_lits ∪ S_leaves := by
              simp only [Finset.mem_union, S_lits, S_leaves, Finset.mem_image, Finset.mem_attach,
                true_and, Subtype.exists, Subtype.ext_iff, not_or, not_exists]
              exact ⟨fun i _ ↦ by dsimp [u2]; split_ifs <;> omega,
                fun t _ ↦ by dsimp [u2, baseU2]; omega⟩
            have hc1 : S_lits.card = n := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
                have hval := congrArg Subtype.val h; dsimp at hval
                split_ifs at hval <;> omega)), Finset.card_attach, Finset.card_range]
            have hc2 : S_leaves.card = n * (n + m) := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
                have := congrArg Subtype.val h; dsimp at this; omega)),
                Finset.card_attach, Finset.card_range]
            rw [hP, Finset.card_insert_of_notMem hnot_u2, Finset.card_union_of_disjoint hdisj,
              hc1, hc2]; dsimp [B]; omega
          have hsum := sum_card_piece (L := bnpLandmarkFinset x) (assign := assign)
            (fun v ↦ (hmemL _).mpr (hassignVal_lt v.1))
          rw [hL_pair, Finset.sum_pair hu12, hcardV, hcard_u2] at hsum
          have hcard_u1 : (piece assign u1).card = B := by omega
          rw [pieceSquareSum_eq_sum, hL_pair, Finset.sum_pair hu12, hcard_u1, hcard_u2]
          dsimp [x]; ring_nf; exact le_rfl

/-! #### Polynomial-Time Computability of `satToBNP` -/

private theorem computableInPolyTime_satVars :
    ComputableInPolyTime satVars encCNF (encList encNat) := by
  unfold satVars
  have hfst : ComputableInPolyTime (fun l : List (ℕ × Bool) ↦ l.map Prod.fst)
      (encList (encPair encNat encBool)) (encList encNat) := ComputableInPolyTime.map (by fun_prop)
  exact Graph.computableInPolyTime_distinctVertices.comp
    (encGraph_mk_polyTime (hfst.comp (flatten (encPair encNat encBool))) (const []))

private theorem computableInPolyTime_satGraph_e4 :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range ((satVars φ).length + φ.length)).flatMap fun r ↦
        (List.range ((satVars φ).length - 1)).map fun s ↦
          (2 + 2 * (satVars φ).length + r,
            2 + 3 * (satVars φ).length + φ.length + ((satVars φ).length - 1) * r + s))
      encCNF (encList (encPair encNat encNat)) := by
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ (satVars φ).length) encCNF encUnary :=
    (length_list encNat).comp computableInPolyTime_satVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    length_list (encList (encPair encNat encBool))
  have hnm := unary_add' hn hm
  have hn_sub := unary_sub' hn (const 1)
  have hn1_sub : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (satVars p.1).length - 1)
      (encPair encCNF encUnary) encUnary := hn_sub.comp (fst encCNF encUnary)
  have hp1 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encCNF encUnary) encUnary) encCNF :=
    (fst encCNF encUnary).comp (fst (encPair encCNF encUnary) encUnary)
  have hn2 := hn.comp hp1
  have hn2_sub := hn_sub.comp hp1
  have hm2 := hm.comp hp1
  have hq12 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary :=
    (snd encCNF encUnary).comp (fst (encPair encCNF encUnary) encUnary)
  have hq2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary :=
    snd (encPair encCNF encUnary) encUnary
  have hfst_b : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ ↦ 2 + 2 * (satVars q.1.1).length + q.1.2)
      (encPair (encPair encCNF encUnary) encUnary) encNat :=
    unary_to_binary.comp (unary_add' (unary_add' (const 2) (unary_mul' (const 2) hn2)) hq12)
  have hsnd_b : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ ↦
        2 + 3 * (satVars q.1.1).length + q.1.1.length +
          ((satVars q.1.1).length - 1) * q.1.2 + q.2)
      (encPair (encPair encCNF encUnary) encUnary) encNat :=
    unary_to_binary.comp (unary_add'
      (unary_add' (unary_add' (unary_add' (const 2) (unary_mul' (const 3) hn2)) hm2)
        (unary_mul' hn2_sub hq12)) hq2)
  exact flatMapWithInput (range.comp hnm) (mapWithInput (range.comp hn1_sub) (hfst_b.prod hsnd_b))

private theorem computableInPolyTime_satGraph_e5 :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range ((satVars φ).length * ((satVars φ).length + φ.length))).map
        fun t ↦ (1, 2 + 2 * (satVars φ).length +
          (satVars φ).length * ((satVars φ).length + φ.length) + t))
      encCNF (encList (encPair encNat encNat)) := by
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ (satVars φ).length) encCNF encUnary :=
    (length_list encNat).comp computableInPolyTime_satVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    length_list (encList (encPair encNat encBool))
  have hcnt := unary_mul' hn (unary_add' hn hm)
  have hn1 := hn.comp (fst encCNF encUnary)
  have hcnt1 := hcnt.comp (fst encCNF encUnary)
  have hp2 := snd encCNF encUnary
  have hsnd_b : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ 2 + 2 * (satVars p.1).length +
        (satVars p.1).length * ((satVars p.1).length + p.1.length) + p.2)
      (encPair encCNF encUnary) encNat :=
    unary_to_binary.comp (unary_add'
      (unary_add' (unary_add' (const 2) (unary_mul' (const 2) hn1)) hcnt1) hp2)
  exact mapWithInput (range.comp hcnt) ((const 1).prod hsnd_b)

private theorem computableInPolyTime_satGraph :
    ComputableInPolyTime satGraph encCNF encGraph := by
  have hvs := computableInPolyTime_satVars
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ (satVars φ).length) encCNF encUnary :=
    (length_list encNat).comp hvs
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    length_list (encList (encPair encNat encBool))
  have hB : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 1 + (satVars φ).length +
        (satVars φ).length * ((satVars φ).length + φ.length))
      encCNF encUnary := by fun_prop
  have h2B : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 2 * (1 + (satVars φ).length +
        (satVars φ).length * ((satVars φ).length + φ.length)))
      encCNF encUnary := by fun_prop
  have hverts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ List.range (2 * (1 + (satVars φ).length +
        (satVars φ).length * ((satVars φ).length + φ.length))))
      encCNF (encList encNat) := by
    simpa [Function.comp_def] using (map unary_to_binary).comp (range.comp h2B)
  have he1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range 2).flatMap fun u ↦
        (List.range (2 * (satVars φ).length)).map fun k ↦ (u, 2 + k))
      encCNF (encList (encPair encNat encNat)) := by
    have hn1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 2 * (satVars p.1).length)
        (encPair encCNF encUnary) encUnary := (by fun_prop :
          ComputableInPolyTime (fun φ : CNF ℕ ↦ 2 * (satVars φ).length) encCNF encUnary).comp
            (by fun_prop)
    have hpair : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ (q.1.2, 2 + q.2))
        (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact flatMapWithInput (range.comp (const 2)) (mapWithInput (range.comp hn1) hpair)
  have he2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range (satVars φ).length).flatMap fun i ↦
        [(2 + 2 * i, 2 + 2 * (satVars φ).length + i),
         (2 + 2 * i + 1, 2 + 2 * (satVars φ).length + i)])
      encCNF (encList (encPair encNat encNat)) := by
    have hn1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (satVars p.1).length)
        (encPair encCNF encUnary) encUnary := hn.comp (by fun_prop)
    have hp1 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ (2 + 2 * p.2, 2 + 2 * (satVars p.1).length + p.2))
        (encPair encCNF encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    have hp2 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ (2 + 2 * p.2 + 1, 2 + 2 * (satVars p.1).length + p.2))
        (encPair encCNF encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    have hlist : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          [(2 + 2 * p.2, 2 + 2 * (satVars p.1).length + p.2),
           (2 + 2 * p.2 + 1, 2 + 2 * (satVars p.1).length + p.2)])
        (encPair encCNF encUnary) (encList (encPair encNat encNat)) :=
      cons' hp1 (cons' hp2 (const []))
    exact flatMapWithInput (range.comp hn) hlist
  have he3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun j ↦
        ((List.range (satVars φ).length).flatMap fun i ↦
          (if ((satVars φ).getD i 0, true) ∈ φ.getD j [] then
            [(2 + 2 * i, 2 + 3 * (satVars φ).length + j)] else []) ++
          (if ((satVars φ).getD i 0, false) ∈ φ.getD j [] then
            [(2 + 2 * i + 1, 2 + 3 * (satVars φ).length + j)] else [])))
      encCNF (encList (encPair encNat encNat)) := by
    have hn1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (satVars p.1).length)
        (encPair encCNF encUnary) encUnary := hn.comp (by fun_prop)
    have hn2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ (satVars q.1.1).length)
        (encPair (encPair encCNF encUnary) encUnary) encUnary := hn1.comp (by fun_prop)
    have hq2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary := by fun_prop
    have hq12 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary := by fun_prop
    have hvsi : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ (satVars q.1.1).getD q.2 0)
        (encPair (encPair encCNF encUnary) encUnary) encNat :=
      listGetDWithInput (hvs.comp (by fun_prop)) hq2 0
    have hcl : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.1.getD q.1.2 [])
        (encPair (encPair encCNF encUnary) encUnary) (encList (encPair encNat encBool)) :=
      listGetDWithInput (by fun_prop :
        ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encCNF encUnary) encUnary) encCNF) hq12 []
    have hmemT : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ ↦
          decide (((satVars q.1.1).getD q.2 0, true) ∈ q.1.1.getD q.1.2 []))
        (encPair (encPair encCNF encUnary) encUnary) encBool :=
      decide_mem hcl (hvsi.prod (const true))
    have hmemF : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ ↦
          decide (((satVars q.1.1).getD q.2 0, false) ∈ q.1.1.getD q.1.2 []))
        (encPair (encPair encCNF encUnary) encUnary) encBool :=
      decide_mem hcl (hvsi.prod (const false))
    have hpT : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ ↦ (2 + 2 * q.2, 2 + 3 * (satVars q.1.1).length + q.1.2))
        (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    have hpF : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ ↦ (2 + 2 * q.2 + 1, 2 + 3 * (satVars q.1.1).length + q.1.2))
        (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encNat) :=
      (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    have hpartT : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ ↦
          if ((satVars q.1.1).getD q.2 0, true) ∈ q.1.1.getD q.1.2 [] then
            [(2 + 2 * q.2, 2 + 3 * (satVars q.1.1).length + q.1.2)] else [])
        (encPair (encPair encCNF encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hite := ite hmemT (cons' hpT (const [])) (const [])
      simpa using hite
    have hpartF : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ ↦
          if ((satVars q.1.1).getD q.2 0, false) ∈ q.1.1.getD q.1.2 [] then
            [(2 + 2 * q.2 + 1, 2 + 3 * (satVars q.1.1).length + q.1.2)] else [])
        (encPair (encPair encCNF encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hite := ite hmemF (cons' hpF (const [])) (const [])
      simpa using hite
    exact flatMapWithInput (range.comp hm)
      (flatMapWithInput (range.comp hn1) (listAppend' hpartT hpartF))
  have hedges := listAppend' (listAppend' (listAppend'
    (listAppend' he1 he2) he3) computableInPolyTime_satGraph_e4) computableInPolyTime_satGraph_e5
  unfold satGraph
  exact encGraph_mk_polyTime hverts hedges

/-- Polynomial-time computability of `satToBNP`. -/
theorem computableInPolyTime_satToBNP :
    ComputableInPolyTime satToBNP encCNF encBNPInstance := by
  have hvs := computableInPolyTime_satVars
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ (satVars φ).length) encCNF encUnary :=
    (length_list encNat).comp hvs
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    length_list (encList (encPair encNat encBool))
  have hB : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 1 + (satVars φ).length +
        (satVars φ).length * ((satVars φ).length + φ.length))
      encCNF encUnary := by fun_prop
  have hbound : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let B := 1 + (satVars φ).length + (satVars φ).length * ((satVars φ).length + φ.length)
        2 * B * B) encCNF encNat := by
    have hBbin : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ 1 + (satVars φ).length +
          (satVars φ).length * ((satVars φ).length + φ.length))
        encCNF encNat := unary_to_binary.comp hB
    fun_prop
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let B := 1 + (satVars φ).length + (satVars φ).length * ((satVars φ).length + φ.length)
        BNPInstance.mk (satGraph φ) [0, 1] (2 * B * B))
      encCNF encBNPInstance :=
    computableInPolyTime_bnpMk computableInPolyTime_satGraph (const [0, 1]) hbound
  have hempC : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.any List.isEmpty) encCNF encBool :=
    anyWithInput (id' (encIn := encCNF))
      ((listIsEmpty' (encPair encNat encBool)).comp (by fun_prop))
  have hnoV : ComputableInPolyTime (fun φ : CNF ℕ ↦ (satVars φ).isEmpty) encCNF encBool :=
    (listIsEmpty' encNat).comp hvs
  unfold satToBNP
  exact ite hempC (const bnpNoTwoLandmarks) (ite hnoV (const bnpYesTwoLandmarks) hmain)

/-! #### NP-Hardness Theorems (Lemma 12 & Full Theorem `thm:hardness-bnp`) -/

/-- Polynomial-time reduction from `SAT` to `BNPTwoLandmarks`. -/
theorem polyTimeReducible_SAT_BNPTwoLandmarks :
    PolyTimeReducible encCNF encBNPInstance SAT BNPTwoLandmarks :=
  ⟨satToBNP, computableInPolyTime_satToBNP, fun φ ↦ by
    rw [mem_BNPTwoLandmarks_iff, satToBNP_card_landmarks]
    simp only [and_true]
    exact (satToBNP_mem_iff φ).symm⟩

/-- **Lemma 12 & Theorem `thm:hardness-bnp` (`|L| = 2`)** (`main.tex:669-672`, `722-759`):
`BNP` is NP-hard even when there are only two landmarks. -/
theorem BNPTwoLandmarks_npHard : NPHard encBNPInstance BNPTwoLandmarks :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_BNPTwoLandmarks

/-- **Theorem `thm:hardness-bnp`** (`main.tex:669-672`): `BNP` is NP-hard in general, and remains
NP-hard even if `max_{v ∈ V} d(v, L) = 2` (or `≤ 2`) or if `|L| = 2`. -/
theorem bnp_npHard_suite :
    NPHard encBNPInstance BNP ∧
      NPHard encBNPInstance BNPMaxDistEqTwo ∧
      NPHard encBNPInstance BNPMaxDistLeTwo ∧
      NPHard encBNPInstance BNPTwoLandmarks :=
  ⟨BNP_npHard, BNPMaxDistEqTwo_npHard, BNPMaxDistLeTwo_npHard, BNPTwoLandmarks_npHard⟩

end Papers.arxiv_2112_10973
