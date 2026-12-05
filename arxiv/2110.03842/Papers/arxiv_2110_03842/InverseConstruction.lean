module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.ForwardBijection
public import Papers.arxiv_2110_03842.ReconstructedDAG

/-!
# Inverse Tree-Child Network Reconstruction Verification and Quotient Map

This module proves the incoming- and outgoing-adjacency characterizations for `reconstructedDAG`,
verifies `isOneComponentTreeChildDAG_reconstructedDAG`, and defines the inverse quotient map
`inverseMap` for Theorem 1 (Section 2, lines 170–194 and Figures 2–3) of Michael Fuchs,
Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child Networks"*
(`arXiv:2110.03842v1`).

## Main declarations

- `reconstructedDAG_adj_root_iff`, `reconstructedDAG_adj_binary_iff`,
  `reconstructedDAG_adj_unary_iff`, `reconstructedDAG_adj_ret_iff`, `reconstructedDAG_adj_leaf_iff`
- `succOfIdx`, `reconstructedDAG_adj_root_out_iff`, `reconstructedDAG_adj_binary_out_iff`,
  `reconstructedDAG_adj_unary_out_iff`, `reconstructedDAG_adj_ret_out_iff`,
  `reconstructedDAG_adj_leaf_out_iff`
- `isOneComponentTreeChildDAG_reconstructedDAG`, `inverseMap`, `inverseMap_def`

## Source correspondence

- `bij-OTCs.tex`: Section 2, *"From
  $\mathcal{H}_{n-1,k}\times\{1,\ldots,n\}^{\underline{k}}$ to $\mathcal{OTC}_{n,k}$"*
  (lines 170–194 and Figures 2–3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph

section ReconstructedAPI

variable {n k : ℕ} (hk : k < n) (w₀ : CWord (n - 1) 0)
  (A : {A : Finset (Fin (n - 1)) // A.card = k}) (τ : KTuple n k)

private theorem count_eq_two' (c : Fin (n - 1)) : w₀.1.count c = 2 :=
  (isCWord_zero_iff.mp w₀.2).1 c

private theorem posVert_of_not_mem' {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∉ A.1) :
    posVert w₀ A idx hidx = .binary (binaryIndex A hc) := by
  rw [posVert_def]; dsimp only; rw [dite_eq_right hc]

private theorem posVert_of_mem_first' {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∈ A.1) (hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)) :
    posVert w₀ A idx hidx = .unary (unaryIndex A hc) false := by
  rw [posVert_def]; dsimp only; rw [dite_eq_left hc, ite_eq_left hf]

private theorem posVert_of_mem_second' {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∈ A.1) (hf : idx ≠ firstOccIdx w₀.1 (w₀.1[idx]'hidx)) :
    posVert w₀ A idx hidx = .unary (unaryIndex A hc) true := by
  rw [posVert_def]; dsimp only; rw [dite_eq_left hc, ite_eq_right hf]

private theorem posVert_ne_leaf {idx : ℕ} (hidx : idx < w₀.1.length) (x : Finset.Icc 1 n) :
    posVert w₀ A idx hidx ≠ .leaf x := by
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first' w₀ A hidx hc hf]; simp
    · rw [posVert_of_mem_second' w₀ A hidx hc hf]; simp
  · rw [posVert_of_not_mem' w₀ A hidx hc]; simp

private theorem posVert_ne_ret {idx : ℕ} (hidx : idx < w₀.1.length) (i : Fin k) :
    posVert w₀ A idx hidx ≠ .ret i := by
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first' w₀ A hidx hc hf]; simp
    · rw [posVert_of_mem_second' w₀ A hidx hc hf]; simp
  · rw [posVert_of_not_mem' w₀ A hidx hc]; simp

private theorem posVert_ne_root {idx : ℕ} (hidx : idx < w₀.1.length) :
    posVert w₀ A idx hidx ≠ .root := by
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first' w₀ A hidx hc hf]; simp
    · rw [posVert_of_mem_second' w₀ A hidx hc hf]; simp
  · rw [posVert_of_not_mem' w₀ A hidx hc]; simp

private theorem posVert_rCut_of_pos' {r : Fin (n - k)} (hr : 0 < r.1) :
    ∃ hidx : rCut w₀ A r.1 < w₀.1.length,
      posVert w₀ A (rCut w₀ A r.1) hidx = .binary ⟨r.1 - 1, by omega⟩ := by
  have hr2 := r.2
  have hlt := rCut_lt_succ w₀ A hr (by omega)
  have hidx : rCut w₀ A r.1 < w₀.1.length :=
    hlt.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega))
  refine ⟨hidx, ?_⟩
  have hcut_eq : rCut w₀ A r.1 = secondOccIdx w₀.1 (binaryLetter A ⟨r.1 - 1, by omega⟩) :=
    rCut_of_pos w₀ A hr (by omega)
  have hget : w₀.1[rCut w₀ A r.1]'hidx = binaryLetter A ⟨r.1 - 1, by omega⟩ := by
    simp only [hcut_eq]
    exact getElem_secondOccIdx (by rw [count_eq_two'])
  have hnot : w₀.1[rCut w₀ A r.1]'hidx ∉ A.1 := by
    rw [hget]; exact binaryLetter_not_mem A ⟨r.1 - 1, by omega⟩
  rw [posVert_of_not_mem' w₀ A hidx hnot]
  congr 1
  simp only [hget, binaryIndex_binaryLetter]

/-- If `w₀.1[idx] ∉ A.1`, `posVert` is `.binary (binaryIndex A hc)`. -/
theorem posVert_of_not_mem_set {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∉ A.1) :
    posVert w₀ A idx hidx = .binary (binaryIndex A hc) :=
  posVert_of_not_mem' w₀ A hidx hc

/-- If `w₀.1[idx] ∈ A.1` at its first occurrence, `posVert` is `.unary _ false`. -/
theorem posVert_of_mem_first_occ {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∈ A.1) (hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)) :
    posVert w₀ A idx hidx = .unary (unaryIndex A hc) false :=
  posVert_of_mem_first' w₀ A hidx hc hf

/-- If `w₀.1[idx] ∈ A.1` at its second occurrence, `posVert` is `.unary _ true`. -/
theorem posVert_of_mem_second_occ {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∈ A.1) (hf : idx ≠ firstOccIdx w₀.1 (w₀.1[idx]'hidx)) :
    posVert w₀ A idx hidx = .unary (unaryIndex A hc) true :=
  posVert_of_mem_second' w₀ A hidx hc hf

/-- At `rCut w₀ A r.1` for `0 < r.1`, `posVert` is `.binary ⟨r.1 - 1, _⟩`. -/
theorem posVert_rCut_eq_binary {r : Fin (n - k)} (hr : 0 < r.1) :
    ∃ hidx : rCut w₀ A r.1 < w₀.1.length,
      posVert w₀ A (rCut w₀ A r.1) hidx = .binary ⟨r.1 - 1, by omega⟩ :=
  posVert_rCut_of_pos' hk w₀ A hr

/-- Characterization of positions mapping to `.binary j`. -/
theorem posVert_eq_binary_iff (j : Fin (n - 1 - k)) (idx : ℕ) (hidx : idx < w₀.1.length) :
    posVert w₀ A idx hidx = .binary j ↔
      idx = firstOccIdx w₀.1 (binaryLetter A j) ∨
        idx = secondOccIdx w₀.1 (binaryLetter A j) := by
  let b := binaryLetter A j
  have hb2 : w₀.1.count b = 2 := count_eq_two' w₀ b
  have hb1 : 1 ≤ w₀.1.count b := by omega
  have hb2' : 2 ≤ w₀.1.count b := by omega
  have hlt1 : firstOccIdx w₀.1 b < w₀.1.length := firstOccIdx_lt_length hb1
  have hlt2 : secondOccIdx w₀.1 b < w₀.1.length := secondOccIdx_lt_length hb2'
  have hlt12 : firstOccIdx w₀.1 b < secondOccIdx w₀.1 b := firstOccIdx_lt_secondOccIdx
  constructor
  · intro hpv
    by_cases hc : w₀.1[idx]'hidx ∈ A.1
    · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
      · rw [posVert_of_mem_first' w₀ A hidx hc hf] at hpv; cases hpv
      · rw [posVert_of_mem_second' w₀ A hidx hc hf] at hpv; cases hpv
    · rw [posVert_of_not_mem' w₀ A hidx hc] at hpv
      have hj_eq : binaryIndex A hc = j := ReconstructedVert.binary.inj hpv
      have hb_eq : w₀.1[idx]'hidx = b := by
        rw [← binaryLetter_binaryIndex A hc, hj_eq]
      exact eq_firstOccIdx_or_secondOccIdx_of_count_eq_two hb2 hidx hb_eq
  · rintro (rfl | rfl)
    · have hg : w₀.1[firstOccIdx w₀.1 b]'hlt1 = b := getElem_firstOccIdx hb1
      have hnot : w₀.1[firstOccIdx w₀.1 b]'hlt1 ∉ A.1 := by rw [hg]; exact binaryLetter_not_mem A j
      rw [posVert_of_not_mem' w₀ A hlt1 hnot]; congr 1; simp only [hg, binaryIndex_binaryLetter]
    · have hg : w₀.1[secondOccIdx w₀.1 b]'hlt2 = b := getElem_secondOccIdx hb2'
      have hnot : w₀.1[secondOccIdx w₀.1 b]'hlt2 ∉ A.1 := by
        rw [hg]; exact binaryLetter_not_mem A j
      rw [posVert_of_not_mem' w₀ A hlt2 hnot]; congr 1; simp only [hg, binaryIndex_binaryLetter]

/-- Characterization of positions mapping to `.unary i occ`. -/
theorem posVert_eq_unary_iff (i : Fin k) (occ : Bool) (idx : ℕ) (hidx : idx < w₀.1.length) :
    posVert w₀ A idx hidx = .unary i occ ↔
      idx = if occ then secondOccIdx w₀.1 (unaryLetter A i)
            else firstOccIdx w₀.1 (unaryLetter A i) := by
  let a := unaryLetter A i
  have ha2 : w₀.1.count a = 2 := count_eq_two' w₀ a
  have ha1 : 1 ≤ w₀.1.count a := by omega
  have ha2' : 2 ≤ w₀.1.count a := by omega
  have hlt1 : firstOccIdx w₀.1 a < w₀.1.length := firstOccIdx_lt_length ha1
  have hlt2 : secondOccIdx w₀.1 a < w₀.1.length := secondOccIdx_lt_length ha2'
  have hlt12 : firstOccIdx w₀.1 a < secondOccIdx w₀.1 a := firstOccIdx_lt_secondOccIdx
  constructor
  · intro hpv
    by_cases hc : w₀.1[idx]'hidx ∈ A.1
    · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
      · rw [posVert_of_mem_first' w₀ A hidx hc hf] at hpv
        obtain ⟨hi_eq, rfl⟩ := ReconstructedVert.unary.inj hpv
        have ha_eq : w₀.1[idx]'hidx = a := by rw [← unaryLetter_unaryIndex A hc, hi_eq]
        dsimp only [a] at hf ha_eq
        rw [ite_eq_right Bool.false_ne_true, hf, ha_eq]
      · rw [posVert_of_mem_second' w₀ A hidx hc hf] at hpv
        obtain ⟨hi_eq, rfl⟩ := ReconstructedVert.unary.inj hpv
        have ha_eq : w₀.1[idx]'hidx = a := by rw [← unaryLetter_unaryIndex A hc, hi_eq]
        have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two ha2 hidx ha_eq
        have hs : idx = secondOccIdx w₀.1 a := hor.resolve_left (by rwa [← ha_eq])
        dsimp only [a] at hs
        rw [ite_eq_left rfl, hs]
    · rw [posVert_of_not_mem' w₀ A hidx hc] at hpv; cases hpv
  · intro h
    cases occ
    · have h_eq : idx = firstOccIdx w₀.1 a := h
      subst h_eq
      have hg : w₀.1[firstOccIdx w₀.1 a]'hlt1 = a := getElem_firstOccIdx ha1
      have hmem : w₀.1[firstOccIdx w₀.1 a]'hlt1 ∈ A.1 := by rw [hg]; exact unaryLetter_mem A i
      rw [posVert_of_mem_first' w₀ A hlt1 hmem (by simp [hg])]
      congr 1; simp only [hg, unaryIndex_unaryLetter]
    · have h_eq : idx = secondOccIdx w₀.1 a := h
      subst h_eq
      have hg : w₀.1[secondOccIdx w₀.1 a]'hlt2 = a := getElem_secondOccIdx ha2'
      have hmem : w₀.1[secondOccIdx w₀.1 a]'hlt2 ∈ A.1 := by rw [hg]; exact unaryLetter_mem A i
      have hne : secondOccIdx w₀.1 a ≠ firstOccIdx w₀.1 (w₀.1[secondOccIdx w₀.1 a]'hlt2) := by
        simp only [hg]; exact hlt12.ne'
      rw [posVert_of_mem_second' w₀ A hlt2 hmem hne]
      congr 1; simp only [hg, unaryIndex_unaryLetter]

private theorem firstOccIdx_binary_ne_rCut_of_pos {r : Fin (n - k)} (hr : 0 < r.1)
    (j : Fin (n - 1 - k)) :
    firstOccIdx w₀.1 (binaryLetter A j) ≠ rCut w₀ A r.1 := by
  intro heq
  have hr2 := r.2
  have hb2 : 2 ≤ w₀.1.count (binaryLetter A j) := by rw [count_eq_two']
  have hb1 : 1 ≤ w₀.1.count (binaryLetter A j) := by omega
  have hlt1 : firstOccIdx w₀.1 (binaryLetter A j) < w₀.1.length := firstOccIdx_lt_length hb1
  have hcut : rCut w₀ A r.1 = secondOccIdx w₀.1 (binaryLetter A ⟨r.1 - 1, by omega⟩) :=
    rCut_of_pos w₀ A hr (by omega)
  have hget1 := getElem_firstOccIdx (w := w₀.1) (x := binaryLetter A j) hb1
  have hget2 := getElem_secondOccIdx (w := w₀.1)
    (x := binaryLetter A ⟨r.1 - 1, by omega⟩) (by rw [count_eq_two'])
  have hidx_eq : firstOccIdx w₀.1 (binaryLetter A j) =
      secondOccIdx w₀.1 (binaryLetter A ⟨r.1 - 1, by omega⟩) := heq.trans hcut
  have hlet_eq : binaryLetter A j = binaryLetter A ⟨r.1 - 1, by omega⟩ := by
    rw [← hget1]
    simp only [hidx_eq]
    exact hget2
  have hj_eq : j = ⟨r.1 - 1, by omega⟩ := binaryLetter_injective A hlet_eq
  have hlt12 : firstOccIdx w₀.1 (binaryLetter A j) < secondOccIdx w₀.1 (binaryLetter A j) :=
    firstOccIdx_lt_secondOccIdx
  have hsec_eq : secondOccIdx w₀.1 (binaryLetter A j) =
      secondOccIdx w₀.1 (binaryLetter A ⟨r.1 - 1, by omega⟩) := congrArg _ (congrArg _ hj_eq)
  omega

private theorem idx_ne_secondOcc_binary_of_lt_rCut_succ {r : Fin (n - k)} {idx : ℕ}
    (h1 : rCut w₀ A r.1 ≤ idx) (h2 : idx + 1 < rCut w₀ A (r.1 + 1))
    (j : Fin (n - 1 - k)) :
    idx + 1 ≠ secondOccIdx w₀.1 (binaryLetter A j) := by
  intro heq
  have hj2 := j.2
  have hr2 := r.2
  have hcut_j : rCut w₀ A (j.1 + 1) = idx + 1 := by
    rw [rCut_of_pos w₀ A (by omega) (by omega), heq]
    have hj1 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1 - k)) = j := Fin.ext (by simp)
    simp only [hj1]
  by_cases hrj : j.1 + 1 ≤ r.1
  · have := rCut_mono w₀ A hrj; omega
  · have := rCut_mono w₀ A (show r.1 + 1 ≤ j.1 + 1 by omega); omega

/-- For `k < n` and `(r.1, rCut w₀ A 1) ≠ (0, 0)`, `rCut w₀ A (r.1 + 1) - 1 < w₀.1.length`. -/
theorem rCut_succ_sub_one_lt_length (hk : k < n) {r : Fin (n - k)}
    (hr : ¬ (r.1 = 0 ∧ rCut w₀ A 1 = 0)) :
    rCut w₀ A (r.1 + 1) - 1 < w₀.1.length := by
  have hr2 : r.1 < n - k := r.2
  have hle : rCut w₀ A (r.1 + 1) ≤ w₀.1.length :=
    rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)
  have hpos : 0 < rCut w₀ A (r.1 + 1) := by
    by_cases hr0 : r.1 = 0
    · have h1 : rCut w₀ A 1 ≠ 0 := fun h ↦ hr ⟨hr0, h⟩
      have heq : rCut w₀ A (r.1 + 1) = rCut w₀ A 1 := by simp [hr0]
      omega
    · have hsub : r.1 ≤ n - 1 - k := by
        rw [Nat.sub_right_comm]
        exact Nat.le_sub_one_of_lt r.2
      have hlt := rCut_lt_succ w₀ A (by omega) hsub
      have h1 := rCut_mono w₀ A (show 1 ≤ r.1 by omega)
      omega
  omega

private theorem zero_lt_rCut_one (hk : k < n) (hlen : 0 < w₀.1.length) :
    0 < rCut w₀ A 1 := by
  by_cases hnk : 1 ≤ n - 1 - k
  · rw [rCut_of_pos w₀ A le_rfl hnk]
    have hlt : firstOccIdx w₀.1 (binaryLetter A ⟨0, hnk⟩) <
        secondOccIdx w₀.1 (binaryLetter A ⟨0, hnk⟩) := firstOccIdx_lt_secondOccIdx
    exact lt_of_le_of_lt (Nat.zero_le _) hlt
  · have heq : 1 = n - k := by omega
    rw [heq, rCut_end hk]
    exact hlen

/-- `.root` has no incoming edges in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_root_iff (u : ReconstructedVert n k) :
    ¬ (reconstructedDAG hk w₀ A τ).Adj u .root := by
  intro hadj
  rw [reconstructedDAG_adj] at hadj
  rcases hadj with ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, h⟩
  · exact posVert_ne_root w₀ A _ h.symm
  · exact posVert_ne_root w₀ A _ h.symm
  · cases h
  · cases h
  · cases h
  · cases h

/-- Incoming edge characterization for `.binary j` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_binary_iff (j : Fin (n - 1 - k)) (u : ReconstructedVert n k) :
    let a₁ := firstOccIdx w₀.1 (binaryLetter A j)
    have ha₁ : a₁ < w₀.1.length :=
      firstOccIdx_lt_length (by have := count_eq_two' w₀ (binaryLetter A j); omega)
    (reconstructedDAG hk w₀ A τ).Adj u (.binary j) ↔
      u = if _h0 : a₁ = 0 then .root else posVert w₀ A (a₁ - 1) (by omega) := by
  intro a₁ ha₁
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨r, idx, h1, h2, rfl, hpv⟩ | ⟨_, rfl, hpv⟩ | ⟨_, _, hpv⟩ |
        ⟨_, _, _, hpv⟩ | ⟨_, _, _, hpv⟩ | ⟨_, _, hpv⟩
    · have hor := (posVert_eq_binary_iff w₀ A j (idx + 1) _).mp hpv.symm
      have hne2 := idx_ne_secondOcc_binary_of_lt_rCut_succ w₀ A h1 h2 j
      have hidx1 : idx + 1 = a₁ := hor.resolve_right hne2
      have hne0 : a₁ ≠ 0 := by omega
      rw [dite_eq_right hne0]; congr 1; omega
    · have hor := (posVert_eq_binary_iff w₀ A j 0 _).mp hpv.symm
      have h0_eq : 0 = a₁ := hor.resolve_right (by
        have : a₁ < secondOccIdx w₀.1 (binaryLetter A j) := firstOccIdx_lt_secondOccIdx
        omega)
      rw [dite_eq_left h0_eq.symm]
    · cases hpv
    · cases hpv
    · cases hpv
    · cases hpv
  · rintro rfl
    rw [reconstructedDAG_adj]
    by_cases h0 : a₁ = 0
    · rw [dite_eq_left h0]
      have h0_lt : 0 < rCut w₀ A 1 := zero_lt_rCut_one w₀ A hk (by omega)
      refine Or.inr (Or.inl ⟨h0_lt, rfl, ?_⟩)
      have hpv0 : posVert w₀ A 0 (by omega) = .binary j :=
        (posVert_eq_binary_iff w₀ A j 0 (by omega)).mpr (Or.inl h0.symm)
      exact hpv0.symm
    · rw [dite_eq_right h0]
      obtain ⟨r, ⟨hr1, hr2⟩, _⟩ := existsUnique_slice hk w₀ A ha₁
      have hne_cut : a₁ ≠ rCut w₀ A r.1 := by
        by_cases hr_pos : 0 < r.1
        · exact firstOccIdx_binary_ne_rCut_of_pos w₀ A hr_pos j
        · have hr0 : r.1 = 0 := by omega
          rw [hr0, rCut_zero]; exact h0
      have h1' : rCut w₀ A r.1 ≤ a₁ - 1 := by omega
      have h2' : (a₁ - 1) + 1 < rCut w₀ A (r.1 + 1) := by omega
      refine Or.inl ⟨r, a₁ - 1, h1', h2', rfl, ?_⟩
      have hpva : posVert w₀ A ((a₁ - 1) + 1) (by omega) = .binary j :=
        (posVert_eq_binary_iff w₀ A j ((a₁ - 1) + 1) (by omega)).mpr (Or.inl (by omega))
      exact hpva.symm

/-- Incoming edge characterization for `.unary i occ` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_unary_iff (i : Fin k) (occ : Bool) (u : ReconstructedVert n k) :
    let idx := if occ then secondOccIdx w₀.1 (unaryLetter A i)
               else firstOccIdx w₀.1 (unaryLetter A i)
    have hidx : idx < w₀.1.length := by
      have ha2 := count_eq_two' w₀ (unaryLetter A i)
      cases occ
      · exact firstOccIdx_lt_length (by omega)
      · exact secondOccIdx_lt_length (by omega)
    (reconstructedDAG hk w₀ A τ).Adj u (.unary i occ) ↔
      u = if _h0 : idx = 0 then .root else posVert w₀ A (idx - 1) (by omega) := by
  intro idx hidx
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨_, m, _, _, rfl, hpv⟩ | ⟨_, rfl, hpv⟩ | ⟨_, _, hpv⟩ |
        ⟨_, _, _, hpv⟩ | ⟨_, _, _, hpv⟩ | ⟨_, _, hpv⟩
    · have hm1 : m + 1 = idx := (posVert_eq_unary_iff w₀ A i occ (m + 1) _).mp hpv.symm
      have hne0 : idx ≠ 0 := by omega
      rw [dite_eq_right hne0]; congr 1; omega
    · have h0_eq : 0 = idx := (posVert_eq_unary_iff w₀ A i occ 0 _).mp hpv.symm
      rw [dite_eq_left h0_eq.symm]
    · cases hpv
    · cases hpv
    · cases hpv
    · cases hpv
  · rintro rfl
    rw [reconstructedDAG_adj]
    have hpv_idx : posVert w₀ A idx hidx = .unary i occ :=
      (posVert_eq_unary_iff w₀ A i occ idx hidx).mpr rfl
    by_cases h0 : idx = 0
    · rw [dite_eq_left h0]
      have h0_lt : 0 < rCut w₀ A 1 := zero_lt_rCut_one w₀ A hk (by omega)
      refine Or.inr (Or.inl ⟨h0_lt, rfl, ?_⟩)
      simp only [← h0]; exact hpv_idx.symm
    · rw [dite_eq_right h0]
      obtain ⟨r, ⟨hr1, hr2⟩, _⟩ := existsUnique_slice hk w₀ A hidx
      have hne_cut : idx ≠ rCut w₀ A r.1 := by
        by_cases hr_pos : 0 < r.1
        · intro heq
          obtain ⟨hcut_lt, hpv_cut⟩ := posVert_rCut_of_pos' hk w₀ A hr_pos
          have hpv_cut' : posVert w₀ A idx hidx = .binary ⟨r.1 - 1, by omega⟩ := by
            have heq' : rCut w₀ A r.1 = idx := heq.symm
            generalize rCut w₀ A r.1 = m at hcut_lt hpv_cut heq'
            subst heq'
            exact hpv_cut
          rw [hpv_idx] at hpv_cut'; cases hpv_cut'
        · have hr0 : r.1 = 0 := by omega
          rw [hr0, rCut_zero]; exact h0
      have h1' : rCut w₀ A r.1 ≤ idx - 1 := by omega
      have h2' : (idx - 1) + 1 < rCut w₀ A (r.1 + 1) := by omega
      refine Or.inl ⟨r, idx - 1, h1', h2', rfl, ?_⟩
      have hidx_eq : (idx - 1) + 1 = idx := by omega
      simp only [hidx_eq]; exact hpv_idx.symm

/-- Incoming edge characterization for `.ret i` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_ret_iff (i : Fin k) (u : ReconstructedVert n k) :
    (reconstructedDAG hk w₀ A τ).Adj u (.ret i) ↔
      u = .unary i false ∨ u = .unary i true := by
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨_, _, _, _, _, hpv⟩ | ⟨_, _, hpv⟩ | ⟨_, _, hpv⟩ |
        ⟨_, _, _, hpv⟩ | ⟨i', occ, rfl, hret⟩ | ⟨_, _, hret⟩
    · exact (posVert_ne_ret w₀ A _ i hpv.symm).elim
    · exact (posVert_ne_ret w₀ A _ i hpv.symm).elim
    · cases hpv
    · cases hpv
    · obtain rfl := ReconstructedVert.ret.inj hret
      cases occ <;> simp
    · cases hret
  · rintro (rfl | rfl)
    · rw [reconstructedDAG_adj]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, false, rfl, rfl⟩))))
    · rw [reconstructedDAG_adj]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, true, rfl, rfl⟩))))

/-- Incoming edge characterization for `.leaf x` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_leaf_iff (x : Finset.Icc 1 n) (u : ReconstructedVert n k) :
    (reconstructedDAG hk w₀ A τ).Adj u (.leaf x) ↔
      (∃ i : Fin k, τ i = x ∧ u = .ret i) ∨
      (∃ r : Fin (n - k), treeLeafAt hk τ r = x ∧
        u = if hr : r.1 = 0 ∧ rCut w₀ A 1 = 0 then .root
            else posVert w₀ A (rCut w₀ A (r.1 + 1) - 1)
              (rCut_succ_sub_one_lt_length w₀ A hk hr)) := by
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨_, _, _, _, _, hpv⟩ | ⟨_, _, hpv⟩ | ⟨hc1, rfl, hleaf⟩ |
        ⟨r, hpos, rfl, hleaf⟩ | ⟨_, _, _, hleaf⟩ | ⟨i, rfl, hleaf⟩
    · exact (posVert_ne_leaf w₀ A _ x hpv.symm).elim
    · exact (posVert_ne_leaf w₀ A _ x hpv.symm).elim
    · obtain rfl := ReconstructedVert.leaf.inj hleaf
      right; refine ⟨⟨0, by omega⟩, rfl, ?_⟩; simp [hc1]
    · obtain rfl := ReconstructedVert.leaf.inj hleaf
      right; refine ⟨r, rfl, ?_⟩
      by_cases hr0 : r.1 = 0 ∧ rCut w₀ A 1 = 0
      · exfalso; rw [hr0.1] at hpos; simp only [zero_add] at hpos; omega
      · rw [dite_eq_right hr0]
    · cases hleaf
    · obtain rfl := ReconstructedVert.leaf.inj hleaf
      left; exact ⟨i, rfl, rfl⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨r, rfl, hu⟩)
    · rw [reconstructedDAG_adj]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))))
    · rw [hu]
      rw [reconstructedDAG_adj]
      by_cases hr0 : r.1 = 0 ∧ rCut w₀ A 1 = 0
      · rw [dite_eq_left hr0]
        have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0.1
        rw [hr_eq]
        exact Or.inr (Or.inr (Or.inl ⟨hr0.2, rfl, rfl⟩))
      · rw [dite_eq_right hr0]
        have hr2 : r.1 < n - k := r.2
        have hpos : 0 < rCut w₀ A (r.1 + 1) := by
          by_cases hr_zero : r.1 = 0
          · have h1 : rCut w₀ A 1 ≠ 0 := fun h ↦ hr0 ⟨hr_zero, h⟩
            have heq : rCut w₀ A (r.1 + 1) = rCut w₀ A 1 := by simp [hr_zero]
            omega
          · have hsub : r.1 ≤ n - 1 - k := by
              rw [Nat.sub_right_comm]
              exact Nat.le_sub_one_of_lt r.2
            have hlt := rCut_lt_succ w₀ A (by omega) hsub
            have h1 := rCut_mono w₀ A (show 1 ≤ r.1 by omega)
            omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hpos, rfl, rfl⟩)))

/-- Outgoing edge characterization for `.root` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_root_out_iff (v : ReconstructedVert n k) :
    (reconstructedDAG hk w₀ A τ).Adj .root v ↔
      v = if h0 : 0 < rCut w₀ A 1 then
            posVert w₀ A 0 (h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega)))
          else .leaf (treeLeafAt hk τ ⟨0, by omega⟩) := by
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨_, _, _, _, hpv, _⟩ | ⟨h0, _, rfl⟩ | ⟨hc1, _, rfl⟩ |
        ⟨_, _, hpv, _⟩ | ⟨_, _, hpv, _⟩ | ⟨_, hpv, _⟩
    · exact (posVert_ne_root w₀ A _ hpv.symm).elim
    · rw [dite_eq_left h0]
    · rw [dite_eq_right (by omega)]
    · exact (posVert_ne_root w₀ A _ hpv.symm).elim
    · cases hpv
    · cases hpv
  · rintro rfl
    rw [reconstructedDAG_adj]
    by_cases h0 : 0 < rCut w₀ A 1
    · rw [dite_eq_left h0]
      exact Or.inr (Or.inl ⟨h0, rfl, rfl⟩)
    · rw [dite_eq_right h0]
      exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩))

/-- The tree-path successor of position `idx < w₀.1.length` in `reconstructedDAG`. -/
noncomputable def succOfIdx {idx : ℕ} (hidx : idx < w₀.1.length) : ReconstructedVert n k :=
  let r := (existsUnique_slice hk w₀ A hidx).choose
  if h2 : idx + 1 < rCut w₀ A (r.1 + 1) then
    posVert w₀ A (idx + 1)
      (h2.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)))
  else
    .leaf (treeLeafAt hk τ r)

private theorem succOfIdx_eq_of_slice {r : Fin (n - k)} {idx : ℕ}
    (hidx : idx < w₀.1.length) (hr1 : rCut w₀ A r.1 ≤ idx)
    (hr2 : idx < rCut w₀ A (r.1 + 1)) :
    succOfIdx hk w₀ A τ hidx =
      if h2 : idx + 1 < rCut w₀ A (r.1 + 1) then
        posVert w₀ A (idx + 1)
          (h2.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)))
      else .leaf (treeLeafAt hk τ r) := by
  have huniq := existsUnique_slice hk w₀ A hidx
  have hch : huniq.choose = r := huniq.unique huniq.choose_spec.1 ⟨hr1, hr2⟩
  dsimp only [succOfIdx]
  by_cases h2 : idx + 1 < rCut w₀ A (r.1 + 1)
  · have h2' : idx + 1 < rCut w₀ A (huniq.choose.1 + 1) := by rwa [hch]
    rw [dite_eq_left h2', dite_eq_left h2]
  · have h2' : ¬ (idx + 1 < rCut w₀ A (huniq.choose.1 + 1)) := by rwa [hch]
    rw [dite_eq_right h2', dite_eq_right h2, hch]

private theorem succOfIdx_ne_ret {idx : ℕ} (hidx : idx < w₀.1.length) (i : Fin k) :
    succOfIdx hk w₀ A τ hidx ≠ .ret i := by
  dsimp only [succOfIdx]
  split_ifs
  · exact posVert_ne_ret w₀ A _ i
  · simp

private theorem succOfIdx_adj {idx : ℕ} (hidx : idx < w₀.1.length) :
    (reconstructedDAG hk w₀ A τ).Adj (posVert w₀ A idx hidx) (succOfIdx hk w₀ A τ hidx) := by
  obtain ⟨r, ⟨hr1, hr2⟩, _⟩ := existsUnique_slice hk w₀ A hidx
  rw [succOfIdx_eq_of_slice hk w₀ A τ hidx hr1 hr2]
  rw [reconstructedDAG_adj]
  by_cases h2 : idx + 1 < rCut w₀ A (r.1 + 1)
  · rw [dite_eq_left h2]
    exact Or.inl ⟨r, idx, hr1, h2, rfl, rfl⟩
  · rw [dite_eq_right h2]
    have hpos : 0 < rCut w₀ A (r.1 + 1) := by omega
    have hidx_eq : idx = rCut w₀ A (r.1 + 1) - 1 := by omega
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hpos, ?_, rfl⟩)))
    congr 1

/-- `firstOccIdx w₀.1 (binaryLetter A j) < w₀.1.length`. -/
theorem firstOccIdx_binary_lt (j : Fin (n - 1 - k)) :
    firstOccIdx w₀.1 (binaryLetter A j) < w₀.1.length :=
  firstOccIdx_lt_length (by have := count_eq_two' w₀ (binaryLetter A j); omega)

/-- `secondOccIdx w₀.1 (binaryLetter A j) < w₀.1.length`. -/
theorem secondOccIdx_binary_lt (j : Fin (n - 1 - k)) :
    secondOccIdx w₀.1 (binaryLetter A j) < w₀.1.length :=
  secondOccIdx_lt_length (by have := count_eq_two' w₀ (binaryLetter A j); omega)

/-- Outgoing edge characterization for `.binary j` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_binary_out_iff (j : Fin (n - 1 - k)) (v : ReconstructedVert n k) :
    (reconstructedDAG hk w₀ A τ).Adj (.binary j) v ↔
      v = succOfIdx hk w₀ A τ (firstOccIdx_binary_lt w₀ A j) ∨
        v = succOfIdx hk w₀ A τ (secondOccIdx_binary_lt w₀ A j) := by
  let a₁ := firstOccIdx w₀.1 (binaryLetter A j)
  let a₂ := secondOccIdx w₀.1 (binaryLetter A j)
  have ha₁ : a₁ < w₀.1.length := firstOccIdx_binary_lt w₀ A j
  have ha₂ : a₂ < w₀.1.length := secondOccIdx_binary_lt w₀ A j
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨r, idx, h1, h2, hpv, rfl⟩ | ⟨_, hpv, _⟩ | ⟨_, hpv, _⟩ |
        ⟨r, hpos, hpv, rfl⟩ | ⟨_, _, hpv, _⟩ | ⟨_, hpv, _⟩
    · have hor := (posVert_eq_binary_iff w₀ A j idx _).mp hpv.symm
      rcases hor with rfl | rfl
      · left
        rw [succOfIdx_eq_of_slice hk w₀ A τ ha₁ h1 (by omega), dite_eq_left h2]
      · right
        rw [succOfIdx_eq_of_slice hk w₀ A τ ha₂ h1 (by omega), dite_eq_left h2]
    · cases hpv
    · cases hpv
    · have hcut_lt : rCut w₀ A r.1 < rCut w₀ A (r.1 + 1) := by
        by_cases hr0 : r.1 = 0
        · have h0' : rCut w₀ A r.1 = 0 := by rw [hr0, rCut_zero]
          omega
        · exact rCut_lt_succ w₀ A (by omega) (by omega)
      have hr2' := r.2
      have hr1 : rCut w₀ A r.1 ≤ rCut w₀ A (r.1 + 1) - 1 := by omega
      have hr2 : rCut w₀ A (r.1 + 1) - 1 < rCut w₀ A (r.1 + 1) := by omega
      have hnot2 : ¬ ((rCut w₀ A (r.1 + 1) - 1) + 1 < rCut w₀ A (r.1 + 1)) := by omega
      have hidx' : rCut w₀ A (r.1 + 1) - 1 < w₀.1.length :=
        hr2.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega))
      have hsucc : succOfIdx hk w₀ A τ hidx' = .leaf (treeLeafAt hk τ r) := by
        rw [succOfIdx_eq_of_slice hk w₀ A τ hidx' hr1 hr2, dite_eq_right hnot2]
      have hor := (posVert_eq_binary_iff w₀ A j (rCut w₀ A (r.1 + 1) - 1) hidx').mp hpv.symm
      rcases hor with h_eq | h_eq
      · left
        have heq_s : succOfIdx hk w₀ A τ ha₁ = succOfIdx hk w₀ A τ hidx' := by
          congr 1; exact h_eq.symm
        rw [heq_s, hsucc]
      · right
        have heq_s : succOfIdx hk w₀ A τ ha₂ = succOfIdx hk w₀ A τ hidx' := by
          congr 1; exact h_eq.symm
        rw [heq_s, hsucc]
    · cases hpv
    · cases hpv
  · rintro (rfl | rfl)
    · have hpv : posVert w₀ A a₁ ha₁ = .binary j :=
        (posVert_eq_binary_iff w₀ A j a₁ ha₁).mpr (Or.inl rfl)
      rw [← hpv]
      exact succOfIdx_adj hk w₀ A τ ha₁
    · have hpv : posVert w₀ A a₂ ha₂ = .binary j :=
        (posVert_eq_binary_iff w₀ A j a₂ ha₂).mpr (Or.inr rfl)
      rw [← hpv]
      exact succOfIdx_adj hk w₀ A τ ha₂

private theorem binary_succOfIdx_ne (j : Fin (n - 1 - k)) :
    succOfIdx hk w₀ A τ (firstOccIdx_binary_lt w₀ A j) ≠
      succOfIdx hk w₀ A τ (secondOccIdx_binary_lt w₀ A j) := by
  let a₁ := firstOccIdx w₀.1 (binaryLetter A j)
  let a₂ := secondOccIdx w₀.1 (binaryLetter A j)
  have ha₁ : a₁ < w₀.1.length := firstOccIdx_binary_lt w₀ A j
  have ha₂ : a₂ < w₀.1.length := secondOccIdx_binary_lt w₀ A j
  intro heq
  have hj2 : j.1 < n - 1 - k := j.2
  have ha₁_lt_a₂ : a₁ < a₂ := firstOccIdx_lt_secondOccIdx
  have hj1 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1 - k)) = j := Fin.ext (by simp)
  have ha₂_cut : a₂ = rCut w₀ A (j.1 + 1) := by
    rw [rCut_of_pos w₀ A (by omega) (Nat.lt_iff_add_one_le.mp j.2), hj1]
  have hr₂_lt_nk : j.1 + 1 < n - k := by
    have hsub : n - 1 - k = n - k - 1 := Nat.sub_right_comm n 1 k
    omega
  let r₂ : Fin (n - k) := ⟨j.1 + 1, hr₂_lt_nk⟩
  have hr₂_1 : rCut w₀ A r₂.1 ≤ a₂ := le_of_eq ha₂_cut.symm
  have hr₂_2 : a₂ < rCut w₀ A (r₂.1 + 1) := by
    rw [ha₂_cut]
    exact rCut_lt_succ w₀ A (by omega) (Nat.lt_iff_add_one_le.mp j.2)
  obtain ⟨r₁, ⟨hr₁_1, hr₁_2⟩, _⟩ := existsUnique_slice hk w₀ A ha₁
  have hr₁_lt : r₁.1 < j.1 + 1 := by
    by_contra hnot
    have := rCut_mono w₀ A (show j.1 + 1 ≤ r₁.1 by omega)
    omega
  by_cases h2₁ : a₁ + 1 < rCut w₀ A (r₁.1 + 1)
  · have hlen1 : a₁ + 1 < w₀.1.length :=
      h2₁.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A r₁.2)
    have hs1 : succOfIdx hk w₀ A τ ha₁ = posVert w₀ A (a₁ + 1) hlen1 := by
      rw [succOfIdx_eq_of_slice hk w₀ A τ ha₁ hr₁_1 hr₁_2, dite_eq_left h2₁]
    by_cases h2₂ : a₂ + 1 < rCut w₀ A (r₂.1 + 1)
    · have hlen2 : a₂ + 1 < w₀.1.length :=
        h2₂.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A r₂.2)
      have hs2 : succOfIdx hk w₀ A τ ha₂ = posVert w₀ A (a₂ + 1) hlen2 := by
        rw [succOfIdx_eq_of_slice hk w₀ A τ ha₂ hr₂_1 hr₂_2, dite_eq_left h2₂]
      have heq' : posVert w₀ A (a₁ + 1) hlen1 = posVert w₀ A (a₂ + 1) hlen2 :=
        hs1.symm.trans (heq.trans hs2)
      have hrk1 := vertRank_posVert_eq_succ_of_strict_slice (r := r₁) w₀ A
        (Nat.lt_succ_of_le hr₁_1) h2₁ hlen1
      have hrk2 := vertRank_posVert_eq_succ_of_strict_slice (r := r₂) w₀ A
        (Nat.lt_succ_of_le hr₂_1) h2₂ hlen2
      have hcongr := congrArg (vertRank w₀ A) heq'
      have hsucc2 : (a₁ + 1) + 1 = (a₂ + 1) + 1 := hrk1.symm.trans (hcongr.trans hrk2)
      exact absurd (Nat.succ.inj (Nat.succ.inj hsucc2)) (ne_of_lt ha₁_lt_a₂)
    · have hs2 : succOfIdx hk w₀ A τ ha₂ = .leaf (treeLeafAt hk τ r₂) := by
        rw [succOfIdx_eq_of_slice hk w₀ A τ ha₂ hr₂_1 hr₂_2, dite_eq_right h2₂]
      exact posVert_ne_leaf w₀ A hlen1 (treeLeafAt hk τ r₂) (hs1.symm.trans (heq.trans hs2))
  · have hs1 : succOfIdx hk w₀ A τ ha₁ = .leaf (treeLeafAt hk τ r₁) := by
      rw [succOfIdx_eq_of_slice hk w₀ A τ ha₁ hr₁_1 hr₁_2, dite_eq_right h2₁]
    by_cases h2₂ : a₂ + 1 < rCut w₀ A (r₂.1 + 1)
    · have hlen2 : a₂ + 1 < w₀.1.length :=
        h2₂.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A r₂.2)
      have hs2 : succOfIdx hk w₀ A τ ha₂ = posVert w₀ A (a₂ + 1) hlen2 := by
        rw [succOfIdx_eq_of_slice hk w₀ A τ ha₂ hr₂_1 hr₂_2, dite_eq_left h2₂]
      exact posVert_ne_leaf w₀ A hlen2 (treeLeafAt hk τ r₁) ((hs1.symm.trans (heq.trans hs2)).symm)
    · have hs2 : succOfIdx hk w₀ A τ ha₂ = .leaf (treeLeafAt hk τ r₂) := by
        rw [succOfIdx_eq_of_slice hk w₀ A τ ha₂ hr₂_1 hr₂_2, dite_eq_right h2₂]
      have heq' := hs1.symm.trans (heq.trans hs2)
      obtain hleaf_eq := ReconstructedVert.leaf.inj heq'
      have hr_eq := treeLeafAt_injective hk τ hleaf_eq
      exact absurd (congrArg Fin.val hr_eq) (ne_of_lt hr₁_lt)

/-- Outgoing edge characterization for `.unary i occ` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_unary_out_iff (i : Fin k) (occ : Bool) (v : ReconstructedVert n k) :
    let idx := if occ then secondOccIdx w₀.1 (unaryLetter A i)
               else firstOccIdx w₀.1 (unaryLetter A i)
    have hidx : idx < w₀.1.length := by
      have ha2 := count_eq_two' w₀ (unaryLetter A i)
      cases occ
      · exact firstOccIdx_lt_length (by omega)
      · exact secondOccIdx_lt_length (by omega)
    (reconstructedDAG hk w₀ A τ).Adj (.unary i occ) v ↔
      v = succOfIdx hk w₀ A τ hidx ∨ v = .ret i := by
  intro idx hidx
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨r, m, h1, h2, hpv, rfl⟩ | ⟨_, hpv, _⟩ | ⟨_, hpv, _⟩ |
        ⟨r, hpos, hpv, rfl⟩ | ⟨i', _, hpv, rfl⟩ | ⟨_, hpv, _⟩
    · have hm : m = idx := (posVert_eq_unary_iff w₀ A i occ m _).mp hpv.symm
      subst hm
      left
      rw [succOfIdx_eq_of_slice hk w₀ A τ hidx h1 (by omega), dite_eq_left h2]
    · cases hpv
    · cases hpv
    · let m := rCut w₀ A (r.1 + 1) - 1
      have hr2' := r.2
      have hcut_lt : rCut w₀ A r.1 < rCut w₀ A (r.1 + 1) := by
        by_cases hr0 : r.1 = 0
        · have h0' : rCut w₀ A r.1 = 0 := by rw [hr0, rCut_zero]
          omega
        · exact rCut_lt_succ w₀ A (by omega) (by omega)
      have hr1 : rCut w₀ A r.1 ≤ m := by omega
      have hr2 : m < rCut w₀ A (r.1 + 1) := by omega
      have hnot2 : ¬ (m + 1 < rCut w₀ A (r.1 + 1)) := by omega
      have hm : m = idx := (posVert_eq_unary_iff w₀ A i occ m _).mp hpv.symm
      rw [hm] at hr1 hr2 hnot2
      left
      rw [succOfIdx_eq_of_slice hk w₀ A τ hidx hr1 hr2, dite_eq_right hnot2]
    · obtain ⟨rfl, _⟩ := ReconstructedVert.unary.inj hpv
      exact Or.inr rfl
    · cases hpv
  · rintro (rfl | rfl)
    · have hpv : posVert w₀ A idx hidx = .unary i occ :=
        (posVert_eq_unary_iff w₀ A i occ idx hidx).mpr rfl
      rw [← hpv]
      exact succOfIdx_adj hk w₀ A τ hidx
    · rw [reconstructedDAG_adj]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, occ, rfl, rfl⟩))))

/-- Outgoing edge characterization for `.ret i` in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_ret_out_iff (i : Fin k) (v : ReconstructedVert n k) :
    (reconstructedDAG hk w₀ A τ).Adj (.ret i) v ↔ v = .leaf (τ i) := by
  constructor
  · intro hadj
    rw [reconstructedDAG_adj] at hadj
    rcases hadj with ⟨_, _, _, _, hpv, _⟩ | ⟨_, hpv, _⟩ | ⟨_, hpv, _⟩ |
        ⟨_, _, hpv, _⟩ | ⟨_, _, hpv, _⟩ | ⟨i', hret, rfl⟩
    · exact (posVert_ne_ret w₀ A _ i hpv.symm).elim
    · cases hpv
    · cases hpv
    · exact (posVert_ne_ret w₀ A _ i hpv.symm).elim
    · cases hpv
    · obtain rfl := ReconstructedVert.ret.inj hret; rfl
  · rintro rfl
    rw [reconstructedDAG_adj]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))))

/-- `.leaf x` has no outgoing edges in `reconstructedDAG`. -/
theorem reconstructedDAG_adj_leaf_out_iff (x : Finset.Icc 1 n) (v : ReconstructedVert n k) :
    ¬ (reconstructedDAG hk w₀ A τ).Adj (.leaf x) v := by
  intro hadj
  rw [reconstructedDAG_adj] at hadj
  rcases hadj with ⟨_, _, _, _, hpv, _⟩ | ⟨_, hpv, _⟩ | ⟨_, hpv, _⟩ |
      ⟨_, _, hpv, _⟩ | ⟨_, _, hpv, _⟩ | ⟨_, hpv, _⟩
  · exact posVert_ne_leaf w₀ A _ x hpv.symm
  · cases hpv
  · cases hpv
  · exact posVert_ne_leaf w₀ A _ x hpv.symm
  · cases hpv
  · cases hpv

/-- `ReconstructedVert.root` is a root node of `reconstructedDAG`. -/
theorem isRootNode_reconstructedDAG_root :
    IsRootNode (reconstructedDAG hk w₀ A τ) .root := by
  rw [isRootNode_iff, inDegree_def, outDegree_def]
  have hin : (reconstructedDAG hk w₀ A τ).inNeighborSet .root = ∅ := by
    ext u; simp only [mem_inNeighborSet_iff, reconstructedDAG_adj_root_iff, Set.mem_empty_iff_false]
  have hout : (reconstructedDAG hk w₀ A τ).outNeighborSet .root =
      {if h0 : 0 < rCut w₀ A 1 then
        posVert w₀ A 0 (h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega)))
      else .leaf (treeLeafAt hk τ ⟨0, by omega⟩)} := by
    ext v; simp only [mem_outNeighborSet_iff, reconstructedDAG_adj_root_out_iff,
      Set.mem_singleton_iff]
  rw [hin, hout, Set.ncard_empty, Set.ncard_singleton]
  exact ⟨rfl, rfl⟩

/-- `ReconstructedVert.binary j` is a tree node of `reconstructedDAG`. -/
theorem isTreeNode_reconstructedDAG_binary (j : Fin (n - 1 - k)) :
    IsTreeNode (reconstructedDAG hk w₀ A τ) (.binary j) := by
  rw [isTreeNode_iff, inDegree_def, outDegree_def]
  let a₁ := firstOccIdx w₀.1 (binaryLetter A j)
  have ha₁ : a₁ < w₀.1.length := firstOccIdx_binary_lt w₀ A j
  have hin : (reconstructedDAG hk w₀ A τ).inNeighborSet (.binary j) =
      {if h0 : a₁ = 0 then .root else posVert w₀ A (a₁ - 1) (by omega)} := by
    ext u
    simp only [mem_inNeighborSet_iff, Set.mem_singleton_iff]
    exact reconstructedDAG_adj_binary_iff hk w₀ A τ j u
  have hout : (reconstructedDAG hk w₀ A τ).outNeighborSet (.binary j) =
      {succOfIdx hk w₀ A τ (firstOccIdx_binary_lt w₀ A j),
        succOfIdx hk w₀ A τ (secondOccIdx_binary_lt w₀ A j)} := by
    ext v
    simp only [mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact reconstructedDAG_adj_binary_out_iff hk w₀ A τ j v
  rw [hin, hout, Set.ncard_singleton, Set.ncard_pair (binary_succOfIdx_ne hk w₀ A τ j)]
  exact ⟨rfl, rfl⟩

/-- `ReconstructedVert.unary i occ` is a tree node of `reconstructedDAG`. -/
theorem isTreeNode_reconstructedDAG_unary (i : Fin k) (occ : Bool) :
    IsTreeNode (reconstructedDAG hk w₀ A τ) (.unary i occ) := by
  rw [isTreeNode_iff, inDegree_def, outDegree_def]
  let idx := if occ then secondOccIdx w₀.1 (unaryLetter A i)
             else firstOccIdx w₀.1 (unaryLetter A i)
  have hidx : idx < w₀.1.length := by
    have ha2 := count_eq_two' w₀ (unaryLetter A i)
    cases occ
    · exact firstOccIdx_lt_length (by omega)
    · exact secondOccIdx_lt_length (by omega)
  have hin : (reconstructedDAG hk w₀ A τ).inNeighborSet (.unary i occ) =
      {if h0 : idx = 0 then .root else posVert w₀ A (idx - 1) (by omega)} := by
    ext u
    simp only [mem_inNeighborSet_iff, Set.mem_singleton_iff]
    exact reconstructedDAG_adj_unary_iff hk w₀ A τ i occ u
  have hout : (reconstructedDAG hk w₀ A τ).outNeighborSet (.unary i occ) =
      {succOfIdx hk w₀ A τ hidx, .ret i} := by
    ext v
    simp only [mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact reconstructedDAG_adj_unary_out_iff hk w₀ A τ i occ v
  rw [hin, hout, Set.ncard_singleton, Set.ncard_pair (succOfIdx_ne_ret hk w₀ A τ hidx i)]
  exact ⟨rfl, rfl⟩

/-- `ReconstructedVert.ret i` is a reticulation node of `reconstructedDAG`. -/
theorem isReticulationNode_reconstructedDAG_ret (i : Fin k) :
    IsReticulationNode (reconstructedDAG hk w₀ A τ) (.ret i) := by
  rw [isReticulationNode_iff, inDegree_def, outDegree_def]
  have hin : (reconstructedDAG hk w₀ A τ).inNeighborSet (.ret i) =
      {.unary i false, .unary i true} := by
    ext u; simp [mem_inNeighborSet_iff, reconstructedDAG_adj_ret_iff]
  have hout : (reconstructedDAG hk w₀ A τ).outNeighborSet (.ret i) = {.leaf (τ i)} := by
    ext v; simp [mem_outNeighborSet_iff, reconstructedDAG_adj_ret_out_iff]
  rw [hin, hout, Set.ncard_pair (by simp), Set.ncard_singleton]
  exact ⟨rfl, rfl⟩

/-- `ReconstructedVert.leaf x` is a leaf node of `reconstructedDAG`. -/
theorem isLeafNode_reconstructedDAG_leaf (x : Finset.Icc 1 n) :
    IsLeafNode (reconstructedDAG hk w₀ A τ) (.leaf x) := by
  rw [isLeafNode_iff, inDegree_def, outDegree_def]
  have hout : (reconstructedDAG hk w₀ A τ).outNeighborSet (.leaf x) = ∅ := by
    ext v; simp [mem_outNeighborSet_iff, reconstructedDAG_adj_leaf_out_iff]
  rw [hout, Set.ncard_empty]
  refine ⟨?_, rfl⟩
  by_cases hx : x ∈ τ.retLeaves
  · obtain ⟨i, hi⟩ := KTuple.mem_retLeaves.mp hx
    have hin : (reconstructedDAG hk w₀ A τ).inNeighborSet (.leaf x) = {.ret i} := by
      ext u
      simp only [mem_inNeighborSet_iff, reconstructedDAG_adj_leaf_iff hk w₀ A τ,
        Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ Or.inl ⟨i, hi, h⟩⟩
      rintro (⟨i', hi', rfl⟩ | ⟨r, hr, _⟩)
      · rw [τ.injective (hi'.trans hi.symm)]
      · exfalso
        have hmem := treeLeafAt_mem_treeLeaves hk τ r
        rw [hr, KTuple.treeLeaves_def, Finset.mem_sdiff] at hmem
        exact hmem.2 hx
    rw [hin, Set.ncard_singleton]
  · have hx_tree : x ∈ τ.treeLeaves := by
      rw [KTuple.treeLeaves_def, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, hx⟩
    obtain ⟨r, hr, huniq_r⟩ := existsUnique_treeLeafAt_eq hk τ hx_tree
    have hin : (reconstructedDAG hk w₀ A τ).inNeighborSet (.leaf x) =
        {if h0 : r.1 = 0 ∧ rCut w₀ A 1 = 0 then .root
         else posVert w₀ A (rCut w₀ A (r.1 + 1) - 1)
           (rCut_succ_sub_one_lt_length w₀ A hk h0)} := by
      ext u
      simp only [mem_inNeighborSet_iff, reconstructedDAG_adj_leaf_iff hk w₀ A τ,
        Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ Or.inr ⟨r, hr, h⟩⟩
      rintro (⟨i, hi, _⟩ | ⟨r', hr', rfl⟩)
      · exfalso
        exact hx (KTuple.mem_retLeaves.mpr ⟨i, hi⟩)
      · obtain rfl := huniq_r r' hr'
        rfl
    rw [hin, Set.ncard_singleton]

private theorem not_isReticulationNode_posVert {idx : ℕ} (hidx : idx < w₀.1.length) :
    ¬ IsReticulationNode (reconstructedDAG hk w₀ A τ) (posVert w₀ A idx hidx) := by
  intro hret
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first' w₀ A hidx hc hf] at hret
      have := (isTreeNode_reconstructedDAG_unary hk w₀ A τ (unaryIndex A hc) false).1
      have := hret.1; omega
    · rw [posVert_of_mem_second' w₀ A hidx hc hf] at hret
      have := (isTreeNode_reconstructedDAG_unary hk w₀ A τ (unaryIndex A hc) true).1
      have := hret.1; omega
  · rw [posVert_of_not_mem' w₀ A hidx hc] at hret
    have := (isTreeNode_reconstructedDAG_binary hk w₀ A τ (binaryIndex A hc)).1
    have := hret.1; omega

private theorem not_isReticulationNode_succOfIdx {idx : ℕ} (hidx : idx < w₀.1.length) :
    ¬ IsReticulationNode (reconstructedDAG hk w₀ A τ) (succOfIdx hk w₀ A τ hidx) := by
  dsimp only [succOfIdx]
  split_ifs
  · exact not_isReticulationNode_posVert hk w₀ A τ _
  · intro hret
    have hleaf := isLeafNode_reconstructedDAG_leaf hk w₀ A τ
      (treeLeafAt hk τ (existsUnique_slice hk w₀ A hidx).choose)
    have := hleaf.1; have := hret.1; omega

end ReconstructedAPI

/-- The reconstructed digraph `reconstructedDAG hk w₀ A τ` with leaf labeling
`reconstructedLeafEmb n k` is a one-component tree-child DAG with `n` leaves and `k`
reticulation nodes. -/
theorem isOneComponentTreeChildDAG_reconstructedDAG {n k : ℕ} (hk : k < n)
    (w₀ : CWord (n - 1) 0) (A : {A : Finset (Fin (n - 1)) // A.card = k}) (τ : KTuple n k) :
    IsOneComponentTreeChildDAG (reconstructedDAG hk w₀ A τ) n k (reconstructedLeafEmb n k) := by
  refine ⟨⟨isAcyclic_reconstructedDAG hk w₀ A τ, fun v ↦ ?_, ?_, ?_, fun v hv ↦ ?_, ?_⟩,
    fun v w hv hvw ↦ ?_⟩
  · cases v with
    | root => exact Or.inl (isRootNode_reconstructedDAG_root hk w₀ A τ)
    | binary j => exact Or.inr (Or.inr (Or.inl (isTreeNode_reconstructedDAG_binary hk w₀ A τ j)))
    | unary i occ =>
        exact Or.inr (Or.inr (Or.inl (isTreeNode_reconstructedDAG_unary hk w₀ A τ i occ)))
    | ret i => exact Or.inr (Or.inr (Or.inr (isReticulationNode_reconstructedDAG_ret hk w₀ A τ i)))
    | leaf x => exact Or.inr (Or.inl (isLeafNode_reconstructedDAG_leaf hk w₀ A τ x))
  · refine ⟨.root, isRootNode_reconstructedDAG_root hk w₀ A τ, fun v hv ↦ ?_⟩
    cases v with
    | root => rfl
    | binary j => have := (isTreeNode_reconstructedDAG_binary hk w₀ A τ j).1; have := hv.1; omega
    | unary i occ =>
        have := (isTreeNode_reconstructedDAG_unary hk w₀ A τ i occ).1; have := hv.1; omega
    | ret i => have := (isReticulationNode_reconstructedDAG_ret hk w₀ A τ i).1; have := hv.1; omega
    | leaf x => have := (isLeafNode_reconstructedDAG_leaf hk w₀ A τ x).1; have := hv.1; omega
  · ext v
    simp only [Set.mem_range, reconstructedLeafEmb_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact isLeafNode_reconstructedDAG_leaf hk w₀ A τ x
    · intro hv
      cases v with
      | root => have := (isRootNode_reconstructedDAG_root hk w₀ A τ).2; have := hv.2; omega
      | binary j => have := (isTreeNode_reconstructedDAG_binary hk w₀ A τ j).2; have := hv.2; omega
      | unary i occ =>
          have := (isTreeNode_reconstructedDAG_unary hk w₀ A τ i occ).2; have := hv.2; omega
      | ret i =>
          have := (isReticulationNode_reconstructedDAG_ret hk w₀ A τ i).2; have := hv.2; omega
      | leaf x => exact ⟨x, rfl⟩
  · cases v with
    | root =>
        refine ⟨if h0 : 0 < rCut w₀ A 1 then
            posVert w₀ A 0 (h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega)))
          else .leaf (treeLeafAt hk τ ⟨0, by omega⟩),
          (reconstructedDAG_adj_root_out_iff hk w₀ A τ _).mpr rfl, fun hret ↦ ?_⟩
        by_cases h0 : 0 < rCut w₀ A 1
        · rw [dite_eq_left h0] at hret
          exact not_isReticulationNode_posVert hk w₀ A τ _ hret
        · rw [dite_eq_right h0] at hret
          have hleaf := isLeafNode_reconstructedDAG_leaf hk w₀ A τ (treeLeafAt hk τ ⟨0, by omega⟩)
          have := hleaf.1; have := hret.1; omega
    | binary j =>
        let a₁ := firstOccIdx w₀.1 (binaryLetter A j)
        have ha₁ : a₁ < w₀.1.length :=
          firstOccIdx_lt_length (by have := count_eq_two' w₀ (binaryLetter A j); omega)
        exact ⟨succOfIdx hk w₀ A τ ha₁,
          (reconstructedDAG_adj_binary_out_iff hk w₀ A τ j _).mpr (Or.inl rfl),
          not_isReticulationNode_succOfIdx hk w₀ A τ ha₁⟩
    | unary i occ =>
        let idx := if occ then secondOccIdx w₀.1 (unaryLetter A i)
                   else firstOccIdx w₀.1 (unaryLetter A i)
        have hidx : idx < w₀.1.length := by
          have ha2 := count_eq_two' w₀ (unaryLetter A i)
          cases occ
          · exact firstOccIdx_lt_length (by omega)
          · exact secondOccIdx_lt_length (by omega)
        exact ⟨succOfIdx hk w₀ A τ hidx,
          (reconstructedDAG_adj_unary_out_iff hk w₀ A τ i occ _).mpr (Or.inl rfl),
          not_isReticulationNode_succOfIdx hk w₀ A τ hidx⟩
    | ret i =>
        refine ⟨.leaf (τ i),
          (reconstructedDAG_adj_ret_out_iff hk w₀ A τ i _).mpr rfl, fun hret ↦ ?_⟩
        have := (isLeafNode_reconstructedDAG_leaf hk w₀ A τ (τ i)).1; have := hret.1; omega
    | leaf x => exact (hv (isLeafNode_reconstructedDAG_leaf hk w₀ A τ x)).elim
  · have hset : {v : ReconstructedVert n k | IsReticulationNode (reconstructedDAG hk w₀ A τ) v} =
        Set.range ReconstructedVert.ret := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro hv
        cases v with
        | root => have := (isRootNode_reconstructedDAG_root hk w₀ A τ).1; have := hv.1; omega
        | binary j =>
            have := (isTreeNode_reconstructedDAG_binary hk w₀ A τ j).1; have := hv.1; omega
        | unary i occ =>
            have := (isTreeNode_reconstructedDAG_unary hk w₀ A τ i occ).1; have := hv.1; omega
        | ret i => exact ⟨i, rfl⟩
        | leaf x => have := (isLeafNode_reconstructedDAG_leaf hk w₀ A τ x).1; have := hv.1; omega
      · rintro ⟨i, rfl⟩
        exact isReticulationNode_reconstructedDAG_ret hk w₀ A τ i
    rw [hset, Set.ncard_range_of_injective (fun _ _ h ↦ ReconstructedVert.ret.inj h),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · cases v with
    | root => have := (isRootNode_reconstructedDAG_root hk w₀ A τ).1; have := hv.1; omega
    | binary j => have := (isTreeNode_reconstructedDAG_binary hk w₀ A τ j).1; have := hv.1; omega
    | unary i occ =>
        have := (isTreeNode_reconstructedDAG_unary hk w₀ A τ i occ).1; have := hv.1; omega
    | ret i =>
        rw [reconstructedDAG_adj_ret_out_iff] at hvw
        subst hvw
        exact isLeafNode_reconstructedDAG_leaf hk w₀ A τ (τ i)
    | leaf x => have := (isLeafNode_reconstructedDAG_leaf hk w₀ A τ x).1; have := hv.1; omega

/-- The inverse map
$\mathcal{H}_{n-1,k}\times\{1,\ldots,n\}^{\underline{k}} \to \mathcal{OTC}_{n,k}$
of Theorem 1 (`arXiv:2110.03842v1`, Section 2, lines 170–194). -/
noncomputable def inverseMap {n k : ℕ} (hk : k < n)
    (p : HWord (n - 1) k × KTuple n k) : OneComponentTreeChildNetwork n k :=
  let q := hWordEquivCWordZeroProdPowersetCard (n - 1) k p.1
  OneComponentTreeChildNetwork.ofDAG (reconstructedDAG hk q.1 q.2 p.2)
    (reconstructedLeafEmb n k) (isOneComponentTreeChildDAG_reconstructedDAG hk q.1 q.2 p.2)

/-- Definitional expansion of `inverseMap`. -/
theorem inverseMap_def {n k : ℕ} (hk : k < n) (p : HWord (n - 1) k × KTuple n k) :
    inverseMap hk p =
      OneComponentTreeChildNetwork.ofDAG
        (reconstructedDAG hk (hWordEquivCWordZeroProdPowersetCard (n - 1) k p.1).1
          (hWordEquivCWordZeroProdPowersetCard (n - 1) k p.1).2 p.2)
        (reconstructedLeafEmb n k)
        (isOneComponentTreeChildDAG_reconstructedDAG hk
          (hWordEquivCWordZeroProdPowersetCard (n - 1) k p.1).1
          (hWordEquivCWordZeroProdPowersetCard (n - 1) k p.1).2 p.2) := rfl

end Papers.arxiv_2110_03842
