module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.PathsSearch

/-!
# Verified Search Engine and Kernel Slices for $\mathrm{spum}(P_9) = 19$

Executable backtracking search engine (reusing `hasMem`, `adjTo`, `deadOrTooManyLeaves`, and
`updDegs` from `PathsSearch` plus an 8-step BFS connectedness filter) and exhaustive
`decide +kernel` verification ruling out `1`-isolated positive sum labelings of
`SimpleGraph.pathGraph 9` of range `16 ≤ r ≤ 18` (used for Example 7.5 in Section 7 of
`arXiv:2107.09025`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

/-- One BFS expansion step along sum-graph adjacency in `insert b xs`. -/
def stepReach9 (b : ℕ) (xs acc : List ℕ) : List ℕ :=
  xs.filter (fun w ↦ hasMem acc w || acc.any (fun u ↦ adjTo b xs u w))

/-- Iterated BFS expansion in `insert b xs`. -/
def reachIn9 (b : ℕ) (xs : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc => reachIn9 b xs k (stepReach9 b xs acc)

/-- Connectedness check for a `9`-vertex sum graph induced by `insert b xs` on `xs`. -/
def isConnected9 (b : ℕ) (xs : List ℕ) : Bool :=
  match xs with
  | [] => true
  | x0 :: _ => xs.all (hasMem (reachIn9 b xs 8 [x0]))

/-- Backtracking verifier proving no `1`-isolated `r`-range labeling of `P_9` starts at `a1`. -/
def searchLoop9 (b maxV : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, pref, degs, nextV, rem =>
      if rem == 0 then
        !(degs.all (fun d ↦ decide (1 ≤ d ∧ d ≤ 2)) && decide (degs.sum = 16) &&
          isConnected9 b pref)
      else if maxV + 1 < nextV + rem then true
      else if deadOrTooManyLeaves b maxV nextV rem pref pref degs 0 then true
      else
        let skipOk :=
          if nextV + rem ≤ maxV then searchLoop9 b maxV fuel pref degs (nextV + 1) rem
          else true
        if !skipOk then false
        else
          match updDegs b nextV pref pref degs 0 with
          | none => true
          | some ndegs =>
              searchLoop9 b maxV fuel (pref ++ [nextV]) ndegs (nextV + 1) (rem - 1)

/-- Definitional equation for `stepReach9`. -/
lemma stepReach9_def (b : ℕ) (xs acc : List ℕ) :
    stepReach9 b xs acc =
      xs.filter (fun w ↦ hasMem acc w || acc.any (fun u ↦ adjTo b xs u w)) := rfl

/-- Base case equation for `searchLoop9`. -/
lemma searchLoop9_zero (b maxV : ℕ) (pref degs : List ℕ) (nextV rem : ℕ) :
    searchLoop9 b maxV 0 pref degs nextV rem = true := rfl

/-- Recursive step equation for `searchLoop9`. -/
lemma searchLoop9_succ (b maxV fuel : ℕ) (pref degs : List ℕ) (nextV rem : ℕ) :
    searchLoop9 b maxV (fuel + 1) pref degs nextV rem =
      if rem == 0 then
        !(degs.all (fun d ↦ decide (1 ≤ d ∧ d ≤ 2)) && decide (degs.sum = 16) &&
          isConnected9 b pref)
      else if maxV + 1 < nextV + rem then true
      else if deadOrTooManyLeaves b maxV nextV rem pref pref degs 0 then true
      else
        let skipOk :=
          if nextV + rem ≤ maxV then searchLoop9 b maxV fuel pref degs (nextV + 1) rem
          else true
        if !skipOk then false
        else
          match updDegs b nextV pref pref degs 0 with
          | none => true
          | some ndegs =>
              searchLoop9 b maxV fuel (pref ++ [nextV]) ndegs (nextV + 1) (rem - 1) := rfl

/-- Entry point for the verified `P_9` check at range `r` and minimum label `a1`. -/
def checkPair9 (r a1 : ℕ) : Bool :=
  searchLoop9 (a1 + r) r 20 [a1] [0] (a1 + 1) 8

private lemma checkPath9_r16 :
    [1, 2, 3, 4, 5, 6, 7, 8].all (checkPair9 16) = true := by decide +kernel

private lemma checkPath9_r17a : [1, 2].all (checkPair9 17) = true := by decide +kernel

private lemma checkPath9_r17b :
    [3, 4, 5, 6, 7, 8, 9].all (checkPair9 17) = true := by decide +kernel

private lemma checkPath9_r18a : checkPair9 18 1 = true := by decide +kernel

private lemma checkPath9_r18b : checkPair9 18 2 = true := by decide +kernel

private lemma checkPath9_r18c : checkPair9 18 3 = true := by decide +kernel

private lemma checkPath9_r18d :
    [4, 5, 6, 7, 8, 9, 10].all (checkPair9 18) = true := by decide +kernel

/-- Exhaustive verification of all valid `(r, a1)` pairs for `P_9` (`16 ≤ r ≤ 18`,
`1 ≤ a1 ≤ r - 8`). -/
lemma checkPair9_all {r a1 : ℕ} (hr16 : 16 ≤ r) (hr18 : r ≤ 18) (ha1 : 1 ≤ a1)
    (ha1_ub : a1 + 8 ≤ r) : checkPair9 r a1 = true := by
  have hmem : ∀ {x : ℕ} {xs : List ℕ}, xs.all (checkPair9 r) = true → x ∈ xs →
      checkPair9 r x = true := fun hall hx ↦ List.all_eq_true.mp hall _ hx
  rcases (by omega : r = 16 ∨ r = 17 ∨ r = 18) with rfl | rfl | rfl
  · exact hmem checkPath9_r16 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · by_cases h3 : a1 < 3
    · exact hmem checkPath9_r17a (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · exact hmem checkPath9_r17b (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · rcases (by omega : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ 4 ≤ a1) with rfl | rfl | rfl | h4
    · exact checkPath9_r18a
    · exact checkPath9_r18b
    · exact checkPath9_r18c
    · exact hmem checkPath9_r18d (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end Papers.arxiv_2107_09025
