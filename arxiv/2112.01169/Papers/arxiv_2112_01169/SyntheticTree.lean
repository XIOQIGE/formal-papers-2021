module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.CriticalSets
public import Papers.arxiv_2112_01169.NetworkConstructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal Perfect Critical Sets and Minimum Leader Sets of the Synthetic Tree

This module formalizes Section 4.1 of Li Dai's *Minimum leader selection for Structural
Controllability of Undirected Graphs with Leader-follower Framework* (`arXiv:2112.01169`),
completely classifying the minimal perfect critical sets (MPCS) and minimum leader sets of the
15-vertex synthetic tree `syntheticTree` (Figure 6 and Table 1). All results are proved using only
the standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_01169.syntheticTwinMPCS`, `syntheticCore`, `syntheticMPCS5`, and
  `syntheticMPCS6`: the three minimal perfect critical sets of `syntheticTree`.
- `Papers.arxiv_2112_01169.syntheticTree_eigenvector_one_eq`,
  `not_exists_eigenvector_vanish_5_6`, and `syntheticTree_mpcs_iff`: uniqueness of the
  eigenvalue-`1` eigenvector (up to scale and `{5, 6}` splitting), nonexistence of eigenvectors
  vanishing on `{5, 6}`, and complete classification of all MPCSs of `syntheticTree`.
- `Papers.arxiv_2112_01169.isLeaderControllable_syntheticTree_iff`,
  `two_le_card_of_isLeaderControllable_syntheticTree`, `isMinimumLeaderSet_syntheticTree_iff`,
  `min_leader_count_syntheticTree`, and `card_minimumLeaderSets_syntheticTree`: exact
  characterization and enumeration of all `15` minimum leader sets of cardinality `2`.

## Source correspondence

- `main.tex` §4.1 (L746–865, Fig. 6 `\label{Example}`,
  Table 1 `\label{tableForExample}`): 1-based vertex labels `v_1, ..., v_15` correspond to
  0-based indices `0, ..., 14 : Fin 15`.
-/

public section

namespace Papers.arxiv_2112_01169

open scoped Matrix

section MPCSDefinitions

/-- The twin minimal perfect critical 2-set `{5, 6}` (`{v_6, v_7}`) of `syntheticTree`. -/
def syntheticTwinMPCS : Finset (Fin 15) := {5, 6}

/-- Definitional formula for `syntheticTwinMPCS`. -/
theorem syntheticTwinMPCS_def : syntheticTwinMPCS = ({5, 6} : Finset (Fin 15)) := by
  rw [syntheticTwinMPCS]

/-- Membership characterization for `syntheticTwinMPCS`. -/
@[simp]
theorem mem_syntheticTwinMPCS_iff (v : Fin 15) :
    v ∈ syntheticTwinMPCS ↔ v = 5 ∨ v = 6 := by
  rw [syntheticTwinMPCS_def, Finset.mem_insert, Finset.mem_singleton]

/-- Cardinality of `syntheticTwinMPCS`. -/
@[simp]
theorem card_syntheticTwinMPCS : syntheticTwinMPCS.card = 2 := by
  decide

/-- The 7-vertex core `S' = {0, 2, 3, 8, 9, 11, 13}` (`{v_1, v_3, v_4, v_9, v_10, v_12, v_14}`)
common to the two 8-vertex MPCSs of `syntheticTree`. -/
def syntheticCore : Finset (Fin 15) := {0, 2, 3, 8, 9, 11, 13}

/-- Definitional formula for `syntheticCore`. -/
theorem syntheticCore_def :
    syntheticCore = ({0, 2, 3, 8, 9, 11, 13} : Finset (Fin 15)) := by
  rw [syntheticCore]

/-- Membership characterization for `syntheticCore`. -/
@[simp]
theorem mem_syntheticCore_iff (v : Fin 15) :
    v ∈ syntheticCore ↔
      v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 8 ∨ v = 9 ∨ v = 11 ∨ v = 13 := by
  rw [syntheticCore_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Cardinality of `syntheticCore`. -/
@[simp]
theorem card_syntheticCore : syntheticCore.card = 7 := by
  decide

/-- The minimal perfect critical 8-set `{5} ∪ syntheticCore` of `syntheticTree`. -/
def syntheticMPCS5 : Finset (Fin 15) := insert 5 syntheticCore

/-- Definitional formula for `syntheticMPCS5`. -/
theorem syntheticMPCS5_def : syntheticMPCS5 = insert 5 syntheticCore := by
  rw [syntheticMPCS5]

/-- Membership characterization for `syntheticMPCS5`. -/
@[simp]
theorem mem_syntheticMPCS5_iff (v : Fin 15) :
    v ∈ syntheticMPCS5 ↔
      v = 5 ∨ v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 8 ∨ v = 9 ∨ v = 11 ∨ v = 13 := by
  rw [syntheticMPCS5_def, Finset.mem_insert, mem_syntheticCore_iff]

/-- Cardinality of `syntheticMPCS5`. -/
@[simp]
theorem card_syntheticMPCS5 : syntheticMPCS5.card = 8 := by
  decide

/-- The minimal perfect critical 8-set `{6} ∪ syntheticCore` of `syntheticTree`. -/
def syntheticMPCS6 : Finset (Fin 15) := insert 6 syntheticCore

/-- Definitional formula for `syntheticMPCS6`. -/
theorem syntheticMPCS6_def : syntheticMPCS6 = insert 6 syntheticCore := by
  rw [syntheticMPCS6]

/-- Membership characterization for `syntheticMPCS6`. -/
@[simp]
theorem mem_syntheticMPCS6_iff (v : Fin 15) :
    v ∈ syntheticMPCS6 ↔
      v = 6 ∨ v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 8 ∨ v = 9 ∨ v = 11 ∨ v = 13 := by
  rw [syntheticMPCS6_def, Finset.mem_insert, mem_syntheticCore_iff]

/-- Cardinality of `syntheticMPCS6`. -/
@[simp]
theorem card_syntheticMPCS6 : syntheticMPCS6.card = 8 := by
  decide

end MPCSDefinitions

section SpectralAnalysis

private lemma syntheticTree_apply_eq {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) (v : Fin 15) :
    (syntheticTree.degree v : ℝ) * y v - ∑ u ∈ syntheticTree.neighborFinset v, y u =
      μ * y v := by
  have hv := congrFun h v
  rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hv
  exact hv

private lemma syntheticTree_row_deg1 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) {v a : Fin 15}
    (hd : syntheticTree.degree v = 1) (hN : syntheticTree.neighborFinset v = {a}) :
    y v - y a = μ * y v := by
  have hv := syntheticTree_apply_eq h v
  rw [hd, hN, Nat.cast_one, one_mul, Finset.sum_singleton] at hv
  exact hv

private lemma syntheticTree_row_deg2 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) {v a b : Fin 15}
    (hd : syntheticTree.degree v = 2) (hN : syntheticTree.neighborFinset v = {a, b})
    (hab : a ≠ b) : 2 * y v - (y a + y b) = μ * y v := by
  have hv := syntheticTree_apply_eq h v
  rw [hd, hN, Nat.cast_ofNat, Finset.sum_pair hab] at hv
  linarith

private lemma syntheticTree_row_deg3 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) {v a b c : Fin 15}
    (hd : syntheticTree.degree v = 3) (hN : syntheticTree.neighborFinset v = {a, b, c})
    (hab : a ∉ ({b, c} : Finset (Fin 15))) (hbc : b ≠ c) :
    3 * y v - (y a + y b + y c) = μ * y v := by
  have hv := syntheticTree_apply_eq h v
  rw [hd, hN, Nat.cast_ofNat, Finset.sum_insert hab, Finset.sum_pair hbc] at hv
  linarith

private lemma syntheticTree_row_0 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) : y 0 - y 1 = μ * y 0 :=
  syntheticTree_row_deg1 h
    (by rw [syntheticTree_degree_eq]; decide) (by rw [syntheticTree_neighborFinset_eq]; decide)

private lemma syntheticTree_row_1 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    3 * y 1 - (y 0 + y 2 + y 7) = μ * y 1 :=
  syntheticTree_row_deg3 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide) (by decide)

private lemma syntheticTree_row_2 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    3 * y 2 - (y 1 + y 3 + y 8) = μ * y 2 :=
  syntheticTree_row_deg3 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide) (by decide)

private lemma syntheticTree_row_3 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    2 * y 3 - (y 2 + y 4) = μ * y 3 :=
  syntheticTree_row_deg2 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide)

private lemma syntheticTree_row_4 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    3 * y 4 - (y 3 + y 5 + y 6) = μ * y 4 :=
  syntheticTree_row_deg3 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide) (by decide)

private lemma syntheticTree_row_5 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) : y 5 - y 4 = μ * y 5 :=
  syntheticTree_row_deg1 h
    (by rw [syntheticTree_degree_eq]; decide) (by rw [syntheticTree_neighborFinset_eq]; decide)

private lemma syntheticTree_row_6 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) : y 6 - y 4 = μ * y 6 :=
  syntheticTree_row_deg1 h
    (by rw [syntheticTree_degree_eq]; decide) (by rw [syntheticTree_neighborFinset_eq]; decide)

private lemma syntheticTree_row_7 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    2 * y 7 - (y 1 + y 14) = μ * y 7 :=
  syntheticTree_row_deg2 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide)

private lemma syntheticTree_row_8 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    3 * y 8 - (y 2 + y 9 + y 12) = μ * y 8 :=
  syntheticTree_row_deg3 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide) (by decide)

private lemma syntheticTree_row_9 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    2 * y 9 - (y 8 + y 10) = μ * y 9 :=
  syntheticTree_row_deg2 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide)

private lemma syntheticTree_row_10 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    2 * y 10 - (y 9 + y 11) = μ * y 10 :=
  syntheticTree_row_deg2 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide)

private lemma syntheticTree_row_11 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) : y 11 - y 10 = μ * y 11 :=
  syntheticTree_row_deg1 h
    (by rw [syntheticTree_degree_eq]; decide) (by rw [syntheticTree_neighborFinset_eq]; decide)

private lemma syntheticTree_row_12 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) :
    2 * y 12 - (y 8 + y 13) = μ * y 12 :=
  syntheticTree_row_deg2 h (by rw [syntheticTree_degree_eq]; decide)
    (by rw [syntheticTree_neighborFinset_eq]; decide) (by decide)

private lemma syntheticTree_row_13 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) : y 13 - y 12 = μ * y 13 :=
  syntheticTree_row_deg1 h
    (by rw [syntheticTree_degree_eq]; decide) (by rw [syntheticTree_neighborFinset_eq]; decide)

private lemma syntheticTree_row_14 {μ : ℝ} {y : Fin 15 → ℝ}
    (h : syntheticTree.lapMatrix ℝ *ᵥ y = μ • y) : y 14 - y 7 = μ * y 14 :=
  syntheticTree_row_deg1 h
    (by rw [syntheticTree_degree_eq]; decide) (by rw [syntheticTree_neighborFinset_eq]; decide)

/-- The twin pair `{5, 6}` (`{v_6, v_7}`) is a minimal perfect critical set of
`syntheticTree`. -/
theorem isMinimalPerfectCriticalSet_syntheticTwinMPCS :
    IsMinimalPerfectCriticalSet syntheticTree syntheticTwinMPCS := by
  refine ((isMinimalPerfectCriticalKSet_iff syntheticTree syntheticTwinMPCS 2).mp
    ((isMinimalPerfectCriticalKSet_two_iff syntheticTree_connected
      card_syntheticTwinMPCS).mpr ?_)).1
  intro v _
  by_cases hv4 : v = 4
  · right
    subst hv4
    rw [neighborsIn_def, syntheticTree_neighborFinset_eq, syntheticTwinMPCS_def]
    decide
  · left
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_neighborsIn_iff, mem_syntheticTwinMPCS_iff] at hu
    have hadj : syntheticTree.Adj u v := hu.1.symm
    have hmem : v ∈ syntheticTree.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset syntheticTree u v).mpr hadj
    rcases hu.2 with rfl | rfl
    · rw [syntheticTree_neighborFinset_eq] at hmem
      simp only [Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hmem
      exact hv4 hmem
    · rw [syntheticTree_neighborFinset_eq] at hmem
      simp only [Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hmem
      exact hv4 hmem

private def syntheticEigenvec5 (v : Fin 15) : ℝ :=
  if v = 0 ∨ v = 5 ∨ v = 11 ∨ v = 13 then 1
  else if v = 2 ∨ v = 3 ∨ v = 8 ∨ v = 9 then -1
  else 0

private def syntheticEigenvec6 (v : Fin 15) : ℝ :=
  if v = 0 ∨ v = 6 ∨ v = 11 ∨ v = 13 then 1
  else if v = 2 ∨ v = 3 ∨ v = 8 ∨ v = 9 then -1
  else 0

/-- The 8-vertex set `syntheticMPCS5` is a perfect critical set of `syntheticTree`, induced by
an explicit Laplacian eigenvector with eigenvalue `1`. -/
theorem isPerfectCriticalSet_syntheticMPCS5 :
    IsPerfectCriticalSet syntheticTree syntheticMPCS5 := by
  rw [isPerfectCriticalSet_iff]
  refine ⟨⟨5, by decide⟩, 1, syntheticEigenvec5, ?_, ?_, ?_⟩
  · rw [isLaplacianEigenvector_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have hv0 := congrFun h0 0
      simp [syntheticEigenvec5] at hv0
    · funext v
      rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      fin_cases v <;>
        rw [syntheticTree_degree_eq, syntheticTree_neighborFinset_eq] <;>
        simp [syntheticEigenvec5] <;>
        norm_num
  · intro v hv
    fin_cases v <;> first
      | (exfalso; apply hv; decide)
      | simp [syntheticEigenvec5]
  · intro v hv
    fin_cases v <;> first
      | (exfalso; revert hv; decide)
      | simp [syntheticEigenvec5]

/-- The 8-vertex set `syntheticMPCS6` is a perfect critical set of `syntheticTree`, induced by
an explicit Laplacian eigenvector with eigenvalue `1`. -/
theorem isPerfectCriticalSet_syntheticMPCS6 :
    IsPerfectCriticalSet syntheticTree syntheticMPCS6 := by
  rw [isPerfectCriticalSet_iff]
  refine ⟨⟨6, by decide⟩, 1, syntheticEigenvec6, ?_, ?_, ?_⟩
  · rw [isLaplacianEigenvector_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have hv0 := congrFun h0 0
      simp [syntheticEigenvec6] at hv0
    · funext v
      rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      fin_cases v <;>
        rw [syntheticTree_degree_eq, syntheticTree_neighborFinset_eq] <;>
        simp [syntheticEigenvec6] <;>
        norm_num
  · intro v hv
    fin_cases v <;> first
      | (exfalso; apply hv; decide)
      | simp [syntheticEigenvec6]
  · intro v hv
    fin_cases v <;> first
      | (exfalso; revert hv; decide)
      | simp [syntheticEigenvec6]

/-- Any vector `y : Fin 15 → ℝ` satisfying `L *ᵥ y = 1 • y` for `syntheticTree` is uniquely
determined up to `y 0` and the splitting `y 5 + y 6 = y 0`. -/
theorem syntheticTree_eigenvector_one_eq {y : Fin 15 → ℝ}
    (hy : syntheticTree.lapMatrix ℝ *ᵥ y = (1 : ℝ) • y) :
    (y 1 = 0 ∧ y 4 = 0 ∧ y 7 = 0 ∧ y 10 = 0 ∧ y 12 = 0 ∧ y 14 = 0) ∧
    (y 2 = -y 0 ∧ y 3 = -y 0 ∧ y 8 = -y 0 ∧ y 9 = -y 0) ∧
    (y 11 = y 0 ∧ y 13 = y 0) ∧
    y 5 + y 6 = y 0 := by
  have r0 := syntheticTree_row_0 hy
  have r1 := syntheticTree_row_1 hy
  have r2 := syntheticTree_row_2 hy
  have r3 := syntheticTree_row_3 hy
  have r4 := syntheticTree_row_4 hy
  have r5 := syntheticTree_row_5 hy
  have r7 := syntheticTree_row_7 hy
  have r9 := syntheticTree_row_9 hy
  have r10 := syntheticTree_row_10 hy
  have r11 := syntheticTree_row_11 hy
  have r12 := syntheticTree_row_12 hy
  have r13 := syntheticTree_row_13 hy
  have r14 := syntheticTree_row_14 hy
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- `syntheticTree` admits no real Laplacian eigenvector vanishing at both `5` (`v_6`) and `6`
(`v_7`). -/
theorem not_exists_eigenvector_vanish_5_6 {μ : ℝ} {y : Fin 15 → ℝ}
    (hy : IsLaplacianEigenvector syntheticTree μ y) (hy5 : y 5 = 0) (hy6 : y 6 = 0) : False := by
  have h := hy.mulVec_eq
  have hy4 : y 4 = 0 := by
    have r5 := syntheticTree_row_5 h
    rw [hy5] at r5
    linarith
  have hy3 : y 3 = 0 := by
    have r4 := syntheticTree_row_4 h
    rw [hy4, hy5, hy6] at r4
    linarith
  have hy2 : y 2 = 0 := by
    have r3 := syntheticTree_row_3 h
    rw [hy3, hy4] at r3
    linarith
  have hy8 : y 8 = -y 1 := by
    have r2 := syntheticTree_row_2 h
    rw [hy2, hy3] at r2
    linarith
  let p₂ : ℝ := μ ^ 2 - 3 * μ + 1
  let charA : ℝ := μ ^ 4 - 7 * μ ^ 3 + 14 * μ ^ 2 - 8 * μ + 1
  let charB : ℝ :=
    μ ^ 6 - 11 * μ ^ 5 + 44 * μ ^ 4 - 78 * μ ^ 3 + 59 * μ ^ 2 - 15 * μ + 1
  have hy7 : y 7 = (1 - μ) * y 14 := by linarith [syntheticTree_row_14 h]
  have hy1_eq : y 1 = (2 - μ) * y 7 - y 14 := by linarith [syntheticTree_row_7 h]
  have hy1 : y 1 = p₂ * y 14 := by
    rw [hy1_eq, hy7]
    simp only [p₂]
    ring
  have h0 : (1 - μ) * y 0 = y 1 := by linarith [syntheticTree_row_0 h]
  have h1 : y 0 = (3 - μ) * y 1 - y 7 := by linarith [syntheticTree_row_1 h, hy2]
  have hcharA_mul : charA * y 14 = 0 := by
    calc
      charA * y 14
          = ((1 - μ) * (3 - μ) - 1) * (p₂ * y 14) - (1 - μ) * ((1 - μ) * y 14) := by
            simp only [charA, p₂]
            ring
      _ = ((1 - μ) * (3 - μ) - 1) * y 1 - (1 - μ) * y 7 := by rw [← hy1, ← hy7]
      _ = (1 - μ) * ((3 - μ) * y 1 - y 7) - y 1 := by ring
      _ = (1 - μ) * y 0 - y 1 := by rw [← h1]
      _ = 0 := by linarith [h0]
  by_cases hy14 : y 14 = 0
  · have hy7_0 : y 7 = 0 := by rw [hy7, hy14, mul_zero]
    have hy1_0 : y 1 = 0 := by rw [hy1, hy14, mul_zero]
    have hy8_0 : y 8 = 0 := by linarith
    have hy0_0 : y 0 = 0 := by rw [h1, hy1_0, hy7_0]; ring
    have hy9_12 : y 9 + y 12 = 0 := by
      have r8 := syntheticTree_row_8 h
      rw [hy8_0, hy2] at r8
      linarith
    have hy12 : y 12 = (1 - μ) * y 13 := by linarith [syntheticTree_row_13 h]
    have h12_eq : (2 - μ) * y 12 - y 13 = 0 := by linarith [syntheticTree_row_12 h, hy8_0]
    have hp13 : p₂ * y 13 = 0 := by
      calc
        p₂ * y 13 = (2 - μ) * ((1 - μ) * y 13) - y 13 := by simp only [p₂]; ring
        _ = (2 - μ) * y 12 - y 13 := by rw [← hy12]
        _ = 0 := h12_eq
    have hy10 : y 10 = (1 - μ) * y 11 := by linarith [syntheticTree_row_11 h]
    have h10_eq : y 9 = (2 - μ) * y 10 - y 11 := by linarith [syntheticTree_row_10 h]
    have hy9_eq : y 9 = p₂ * y 11 := by
      rw [h10_eq, hy10]
      simp only [p₂]
      ring
    have h9_eq : y 10 = (2 - μ) * y 9 := by linarith [syntheticTree_row_9 h, hy8_0]
    by_cases hp2 : p₂ = 0
    · have hy9_0 : y 9 = 0 := by rw [hy9_eq, hp2, zero_mul]
      have hy12_0 : y 12 = 0 := by linarith
      have hy13_0 : y 13 = 0 := by
        rw [hy12_0, mul_zero, zero_sub, neg_eq_zero] at h12_eq
        exact h12_eq
      have hy10_0 : y 10 = 0 := by rw [h9_eq, hy9_0, mul_zero]
      have hy11_0 : y 11 = 0 := by
        rw [hy9_0, hy10_0] at h10_eq
        linarith
      apply hy.ne_zero
      funext v
      fin_cases v <;>
        simp [hy0_0, hy1_0, hy2, hy3, hy4, hy5, hy6, hy7_0, hy8_0,
          hy9_0, hy10_0, hy11_0, hy12_0, hy13_0, hy14]
    · have hy13_0 : y 13 = 0 := (mul_eq_zero.mp hp13).resolve_left hp2
      have hy12_0 : y 12 = 0 := by rw [hy12, hy13_0, mul_zero]
      have hy9_0 : y 9 = 0 := by linarith
      have hp11 : p₂ * y 11 = 0 := by rw [← hy9_eq, hy9_0]
      have hy11_0 : y 11 = 0 := (mul_eq_zero.mp hp11).resolve_left hp2
      have hy10_0 : y 10 = 0 := by rw [hy10, hy11_0, mul_zero]
      apply hy.ne_zero
      funext v
      fin_cases v <;>
        simp [hy0_0, hy1_0, hy2, hy3, hy4, hy5, hy6, hy7_0, hy8_0,
          hy9_0, hy10_0, hy11_0, hy12_0, hy13_0, hy14]
  · have hcharA : charA = 0 := (mul_eq_zero.mp hcharA_mul).resolve_right hy14
    have hbez1 :
        (μ - 3) * charA + (-μ ^ 3 + 7 * μ ^ 2 - 13 * μ + 4) * p₂ = 1 := by
      simp only [charA, p₂]
      ring
    have hp2_ne : p₂ ≠ 0 := by
      intro hp2
      rw [hcharA, hp2] at hbez1
      norm_num at hbez1
    have hy8_ne : y 8 ≠ 0 := by
      rw [hy8, hy1]
      exact neg_ne_zero.mpr (mul_ne_zero hp2_ne hy14)
    have hy12 : y 12 = (1 - μ) * y 13 := by linarith [syntheticTree_row_13 h]
    have h12_eq : y 8 = (2 - μ) * y 12 - y 13 := by linarith [syntheticTree_row_12 h]
    have hy8_13 : y 8 = p₂ * y 13 := by
      rw [h12_eq, hy12]
      simp only [p₂]
      ring
    have hy13_ne : y 13 ≠ 0 := by
      intro h13
      apply hy8_ne
      rw [hy8_13, h13, mul_zero]
    let q₃ : ℝ := -μ ^ 3 + 5 * μ ^ 2 - 6 * μ + 1
    have hy10 : y 10 = (1 - μ) * y 11 := by linarith [syntheticTree_row_11 h]
    have hy9_eq : y 9 = (2 - μ) * y 10 - y 11 := by linarith [syntheticTree_row_10 h]
    have hy9 : y 9 = p₂ * y 11 := by
      rw [hy9_eq, hy10]
      simp only [p₂]
      ring
    have hy8_eq : y 8 = (2 - μ) * y 9 - y 10 := by linarith [syntheticTree_row_9 h]
    have hy8_11 : y 8 = q₃ * y 11 := by
      rw [hy8_eq, hy9, hy10]
      simp only [q₃, p₂]
      ring
    have h8_eq : y 9 = (3 - μ) * y 8 - y 12 := by linarith [syntheticTree_row_8 h, hy2]
    have hcharB_mul : charB * y 13 = 0 := by
      calc
        charB * y 13
            = (q₃ * ((3 - μ) * p₂ - (1 - μ)) - p₂ ^ 2) * y 13 := by
              simp only [charB, q₃, p₂]
              ring
        _ = q₃ * ((3 - μ) * (p₂ * y 13) - (1 - μ) * y 13) - p₂ * (p₂ * y 13) := by ring
        _ = q₃ * ((3 - μ) * y 8 - y 12) - p₂ * y 8 := by rw [← hy8_13, ← hy12]
        _ = q₃ * y 9 - p₂ * y 8 := by rw [← h8_eq]
        _ = q₃ * (p₂ * y 11) - p₂ * (q₃ * y 11) := by rw [hy9, hy8_11]
        _ = 0 := by ring
    have hcharB : charB = 0 := (mul_eq_zero.mp hcharB_mul).resolve_right hy13_ne
    have hbez2 :
        (μ ^ 5 - 12 * μ ^ 4 + 52 * μ ^ 3 - 96 * μ ^ 2 + 66 * μ - 9) * charA +
          (-μ ^ 3 + 8 * μ ^ 2 - 18 * μ + 8) * charB = -1 := by
      simp only [charA, charB]
      ring
    rw [hcharA, hcharB] at hbez2
    norm_num at hbez2

end SpectralAnalysis

section MPCSClassification

private lemma notMem_four_of_isPerfectCriticalSet_of_pendant {T : Finset (Fin 15)}
    (hT : IsPerfectCriticalSet syntheticTree T) {p : Fin 15} (hp : p = 5 ∨ p = 6)
    (hpT : p ∉ T) : (4 : Fin 15) ∉ T := by
  intro h4T
  have hcard := card_neighborsIn_ne_one_of_isPerfectCriticalSet hT hpT
  have hN : neighborsIn syntheticTree T p = {4} := by
    ext u
    rw [mem_neighborsIn_iff, Finset.mem_singleton]
    have hadj_iff : syntheticTree.Adj p u ↔ u = 4 := by
      rw [← SimpleGraph.mem_neighborFinset]
      rcases hp with rfl | rfl <;>
        · rw [syntheticTree_neighborFinset_eq]
          simp [Fin.reduceEq]
    constructor
    · intro hu
      exact hadj_iff.mp hu.1
    · rintro rfl
      exact ⟨hadj_iff.mpr rfl, h4T⟩
  rw [hN, Finset.card_singleton] at hcard
  exact hcard rfl

private lemma syntheticTree_pcs_eq_insert_core {T : Finset (Fin 15)}
    (hT : IsPerfectCriticalSet syntheticTree T) {p q : Fin 15}
    (hpq : (p = 5 ∧ q = 6) ∨ (p = 6 ∧ q = 5)) (hpT : p ∈ T) (hqT : q ∉ T) :
    T = insert p syntheticCore := by
  obtain ⟨_, μ, y, hy, h0, hnz⟩ := (isPerfectCriticalSet_iff syntheticTree T).mp hT
  have h4 : (4 : Fin 15) ∉ T :=
    notMem_four_of_isPerfectCriticalSet_of_pendant hT
      (by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]) hqT
  have hy4 : y 4 = 0 := h0 4 h4
  have hyq : y q = 0 := h0 q hqT
  have hyp : y p ≠ 0 := hnz p hpT
  have hp_row : y p - y 4 = μ * y p := by
    rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact syntheticTree_row_5 hy.mulVec_eq
    · exact syntheticTree_row_6 hy.mulVec_eq
  have h1m : (1 - μ) * y p = 0 := by linarith
  have hμ : μ = 1 := by
    have h0' := (mul_eq_zero.mp h1m).resolve_right hyp
    linarith
  have hy1 : syntheticTree.lapMatrix ℝ *ᵥ y = (1 : ℝ) • y := hμ ▸ hy.mulVec_eq
  obtain ⟨⟨z1, z4, z7, z10, z12, z14⟩, ⟨e2, e3, e8, e9⟩, ⟨e11, e13⟩, e56⟩ :=
    syntheticTree_eigenvector_one_eq hy1
  have hyp0 : y p = y 0 := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hy0 : y 0 ≠ 0 := hyp0 ▸ hyp
  have hy2 : y 2 ≠ 0 := by rw [e2]; exact neg_ne_zero.mpr hy0
  have hy3 : y 3 ≠ 0 := by rw [e3]; exact neg_ne_zero.mpr hy0
  have hy8 : y 8 ≠ 0 := by rw [e8]; exact neg_ne_zero.mpr hy0
  have hy9 : y 9 ≠ 0 := by rw [e9]; exact neg_ne_zero.mpr hy0
  have hy11 : y 11 ≠ 0 := e11 ▸ hy0
  have hy13 : y 13 ≠ 0 := e13 ▸ hy0
  have mem_of_ne : ∀ {v : Fin 15}, y v ≠ 0 → v ∈ T := fun hne ↦ by
    by_contra hnot
    exact hne (h0 _ hnot)
  have hcov :
      ∀ v : Fin 15,
        v = p ∨ v ∈ syntheticCore ∨ v = q ∨ v ∈ ({1, 4, 7, 10, 12, 14} : Finset (Fin 15)) := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  ext v
  rw [Finset.mem_insert]
  constructor
  · intro hvT
    rcases hcov v with rfl | hcore | rfl | hz
    · exact Or.inl rfl
    · exact Or.inr hcore
    · exact absurd hvT hqT
    · exfalso
      have hyz : y v = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact hnz v hvT hyz
  · rintro (rfl | hcore)
    · exact hpT
    · rw [mem_syntheticCore_iff] at hcore
      rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_of_ne hy0
      · exact mem_of_ne hy2
      · exact mem_of_ne hy3
      · exact mem_of_ne hy8
      · exact mem_of_ne hy9
      · exact mem_of_ne hy11
      · exact mem_of_ne hy13

private lemma syntheticTree_pcs_cases {T : Finset (Fin 15)}
    (hT : IsPerfectCriticalSet syntheticTree T) :
    syntheticTwinMPCS ⊆ T ∨ T = syntheticMPCS5 ∨ T = syntheticMPCS6 := by
  by_cases h5 : (5 : Fin 15) ∈ T <;> by_cases h6 : (6 : Fin 15) ∈ T
  · left
    intro v hv
    rw [mem_syntheticTwinMPCS_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  · right
    left
    rw [syntheticMPCS5_def]
    exact syntheticTree_pcs_eq_insert_core hT (Or.inl ⟨rfl, rfl⟩) h5 h6
  · right
    right
    rw [syntheticMPCS6_def]
    exact syntheticTree_pcs_eq_insert_core hT (Or.inr ⟨rfl, rfl⟩) h6 h5
  · exfalso
    obtain ⟨_, μ, y, hy, h0, _⟩ := (isPerfectCriticalSet_iff syntheticTree T).mp hT
    exact not_exists_eigenvector_vanish_5_6 hy (h0 5 h5) (h0 6 h6)

/-- The 8-vertex set `syntheticMPCS5` is a minimal perfect critical set of `syntheticTree`. -/
theorem isMinimalPerfectCriticalSet_syntheticMPCS5 :
    IsMinimalPerfectCriticalSet syntheticTree syntheticMPCS5 := by
  rw [isMinimalPerfectCriticalSet_iff]
  refine ⟨isPerfectCriticalSet_syntheticMPCS5, fun T hTS hTPCS ↦ ?_⟩
  have h6_not : (6 : Fin 15) ∉ T := by
    intro h6
    have h6_mem : (6 : Fin 15) ∈ syntheticMPCS5 := hTS.subset h6
    revert h6_mem
    decide
  rcases syntheticTree_pcs_cases hTPCS with hsub | rfl | rfl
  · exact h6_not (hsub (by simp))
  · exact hTS.ne rfl
  · exact h6_not (by simp)

/-- The 8-vertex set `syntheticMPCS6` is a minimal perfect critical set of `syntheticTree`. -/
theorem isMinimalPerfectCriticalSet_syntheticMPCS6 :
    IsMinimalPerfectCriticalSet syntheticTree syntheticMPCS6 := by
  rw [isMinimalPerfectCriticalSet_iff]
  refine ⟨isPerfectCriticalSet_syntheticMPCS6, fun T hTS hTPCS ↦ ?_⟩
  have h5_not : (5 : Fin 15) ∉ T := by
    intro h5
    have h5_mem : (5 : Fin 15) ∈ syntheticMPCS6 := hTS.subset h5
    revert h5_mem
    decide
  rcases syntheticTree_pcs_cases hTPCS with hsub | rfl | rfl
  · exact h5_not (hsub (by simp))
  · exact h5_not (by simp)
  · exact hTS.ne rfl

/-- **Complete MPCS classification of `syntheticTree`** (§4.1, Table 1): `syntheticTree` has
precisely three minimal perfect critical sets, namely `syntheticTwinMPCS`, `syntheticMPCS5`, and
`syntheticMPCS6`. -/
theorem syntheticTree_mpcs_iff (S : Finset (Fin 15)) :
    IsMinimalPerfectCriticalSet syntheticTree S ↔
      S = syntheticTwinMPCS ∨ S = syntheticMPCS5 ∨ S = syntheticMPCS6 := by
  constructor
  · intro hS
    have hPCS : IsPerfectCriticalSet syntheticTree S :=
      (isMinimalPerfectCriticalSet_iff syntheticTree S).mp hS |>.1
    rcases syntheticTree_pcs_cases hPCS with hsub | rfl | rfl
    · left
      by_contra hne
      have hssub : syntheticTwinMPCS ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
      have hmin := (isMinimalPerfectCriticalSet_iff syntheticTree S).mp hS |>.2
      exact hmin syntheticTwinMPCS hssub
        ((isMinimalPerfectCriticalSet_iff syntheticTree syntheticTwinMPCS).mp
          isMinimalPerfectCriticalSet_syntheticTwinMPCS).1
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact isMinimalPerfectCriticalSet_syntheticTwinMPCS
    · exact isMinimalPerfectCriticalSet_syntheticMPCS5
    · exact isMinimalPerfectCriticalSet_syntheticMPCS6

end MPCSClassification

section MinimumLeaderSets

/-- **Controllability characterization of `syntheticTree`** (§4.1): `syntheticTree` is
controllable under follower set `F` (leader set `Fᶜ`) if and only if `Fᶜ` intersects each of the
three MPCSs `syntheticTwinMPCS`, `syntheticMPCS5`, and `syntheticMPCS6`. -/
theorem isLeaderControllable_syntheticTree_iff (F : Finset (Fin 15)) :
    IsLeaderControllable syntheticTree F ↔
      (syntheticTwinMPCS ∩ Fᶜ).Nonempty ∧
      (syntheticMPCS5 ∩ Fᶜ).Nonempty ∧
      (syntheticMPCS6 ∩ Fᶜ).Nonempty := by
  rw [isLeaderControllable_iff_forall_mpcs]
  constructor
  · intro h
    exact ⟨h syntheticTwinMPCS isMinimalPerfectCriticalSet_syntheticTwinMPCS,
      h syntheticMPCS5 isMinimalPerfectCriticalSet_syntheticMPCS5,
      h syntheticMPCS6 isMinimalPerfectCriticalSet_syntheticMPCS6⟩
  · rintro ⟨h1, h2, h3⟩ S hS
    rcases (syntheticTree_mpcs_iff S).mp hS with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

/-- Every controllable leader set `L` of `syntheticTree` has cardinality at least `2`. -/
theorem two_le_card_of_isLeaderControllable_syntheticTree (L : Finset (Fin 15))
    (hL : IsLeaderControllable syntheticTree Lᶜ) : 2 ≤ L.card := by
  obtain ⟨htwin, h5, h6⟩ := (isLeaderControllable_syntheticTree_iff Lᶜ).mp hL
  rw [compl_compl] at htwin h5 h6
  by_contra hlt
  have hle : L.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hemp : L = ∅ := Finset.card_eq_zero.mp h0
    subst hemp
    simp at htwin
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨w, hw⟩ := htwin
    rw [Finset.mem_inter, Finset.mem_singleton, mem_syntheticTwinMPCS_iff] at hw
    rcases hw with ⟨rfl | rfl, rfl⟩
    · obtain ⟨u, hu⟩ := h6
      rw [Finset.mem_inter, Finset.mem_singleton] at hu
      have hu6 : (5 : Fin 15) ∈ syntheticMPCS6 := hu.2 ▸ hu.1
      revert hu6
      decide
    · obtain ⟨u, hu⟩ := h5
      rw [Finset.mem_inter, Finset.mem_singleton] at hu
      have hu5 : (6 : Fin 15) ∈ syntheticMPCS5 := hu.2 ▸ hu.1
      revert hu5
      decide

/-- **Minimum leader set characterization of `syntheticTree`** (§4.1, L811–813): `L` is a
minimum leader set of `syntheticTree` if and only if `L = {5, 6}` or `L = {i, k}` with
`i ∈ {5, 6}` and `k ∈ syntheticCore`. -/
theorem isMinimumLeaderSet_syntheticTree_iff (L : Finset (Fin 15)) :
    IsMinimumLeaderSet syntheticTree L ↔
      L = {5, 6} ∨
        ∃ i ∈ ({5, 6} : Finset (Fin 15)), ∃ k ∈ syntheticCore, L = {i, k} := by
  rw [isMinimumLeaderSet_iff]
  constructor
  · rintro ⟨hctrl, hmin⟩
    have hge : 2 ≤ L.card := two_le_card_of_isLeaderControllable_syntheticTree L hctrl
    have hpair_ctrl : IsLeaderControllable syntheticTree ({5, 6} : Finset (Fin 15))ᶜ := by
      rw [isLeaderControllable_syntheticTree_iff, compl_compl]
      refine ⟨⟨5, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩⟩
    have hle : L.card ≤ ({5, 6} : Finset (Fin 15)).card := hmin {5, 6} hpair_ctrl
    have hcard_pair : ({5, 6} : Finset (Fin 15)).card = 2 := by decide
    have hcard : L.card = 2 := by omega
    obtain ⟨htwin, h5, h6⟩ := (isLeaderControllable_syntheticTree_iff Lᶜ).mp hctrl
    rw [compl_compl] at htwin h5 h6
    by_cases h5L : (5 : Fin 15) ∈ L <;> by_cases h6L : (6 : Fin 15) ∈ L
    · left
      refine (Finset.eq_of_subset_of_card_le ?_ (by omega)).symm
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · right
      obtain ⟨k, hk⟩ := h6
      rw [Finset.mem_inter, mem_syntheticMPCS6_iff] at hk
      have hk_core : k ∈ syntheticCore := by
        rw [mem_syntheticCore_iff]
        rcases hk.1 with rfl | hrest
        · exact absurd hk.2 h6L
        · exact hrest
      have hne5 : (5 : Fin 15) ≠ k := by
        rintro rfl
        revert hk_core
        decide
      refine ⟨5, by decide, k, hk_core, ?_⟩
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact h5L
        · exact hk.2
      · rw [Finset.card_pair hne5, hcard]
    · right
      obtain ⟨k, hk⟩ := h5
      rw [Finset.mem_inter, mem_syntheticMPCS5_iff] at hk
      have hk_core : k ∈ syntheticCore := by
        rw [mem_syntheticCore_iff]
        rcases hk.1 with rfl | hrest
        · exact absurd hk.2 h5L
        · exact hrest
      have hne6 : (6 : Fin 15) ≠ k := by
        rintro rfl
        revert hk_core
        decide
      refine ⟨6, by decide, k, hk_core, ?_⟩
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact h6L
        · exact hk.2
      · rw [Finset.card_pair hne6, hcard]
    · exfalso
      obtain ⟨w, hw⟩ := htwin
      rw [Finset.mem_inter, mem_syntheticTwinMPCS_iff] at hw
      rcases hw.1 with rfl | rfl
      · exact h5L hw.2
      · exact h6L hw.2
  · rintro (rfl | ⟨i, hi, k, hk, rfl⟩)
    · refine ⟨?_, fun L' hL' ↦ ?_⟩
      · rw [isLeaderControllable_syntheticTree_iff, compl_compl]
        exact ⟨⟨5, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩⟩
      · have h2 := two_le_card_of_isLeaderControllable_syntheticTree L' hL'
        have hc : ({5, 6} : Finset (Fin 15)).card = 2 := by decide
        omega
    · have hk5 : k ∈ syntheticMPCS5 := by
        rw [syntheticMPCS5_def]
        exact Finset.mem_insert_of_mem hk
      have hk6 : k ∈ syntheticMPCS6 := by
        rw [syntheticMPCS6_def]
        exact Finset.mem_insert_of_mem hk
      have hit : i ∈ syntheticTwinMPCS := by
        rw [syntheticTwinMPCS_def]
        exact hi
      have hne : i ≠ k := by
        intro hik
        subst hik
        have hinter : i ∈ ({5, 6} : Finset (Fin 15)) ∩ syntheticCore :=
          Finset.mem_inter.mpr ⟨hi, hk⟩
        have hemp : ({5, 6} : Finset (Fin 15)) ∩ syntheticCore = ∅ := by decide
        rw [hemp] at hinter
        exact Finset.notMem_empty i hinter
      refine ⟨?_, fun L' hL' ↦ ?_⟩
      · rw [isLeaderControllable_syntheticTree_iff, compl_compl]
        refine ⟨⟨i, Finset.mem_inter.mpr ⟨hit, by simp⟩⟩,
          ⟨k, Finset.mem_inter.mpr ⟨hk5, by simp⟩⟩,
          ⟨k, Finset.mem_inter.mpr ⟨hk6, by simp⟩⟩⟩
      · have h2 := two_le_card_of_isLeaderControllable_syntheticTree L' hL'
        rw [Finset.card_pair hne]
        exact h2

/-- The minimum number of leaders needed to render `syntheticTree` controllable is `2`. -/
theorem min_leader_count_syntheticTree :
    ∃ L : Finset (Fin 15), IsMinimumLeaderSet syntheticTree L ∧ L.card = 2 := by
  refine ⟨{5, 6}, (isMinimumLeaderSet_syntheticTree_iff {5, 6}).mpr (Or.inl rfl), by decide⟩

/-- **Exact count of minimum leader sets of `syntheticTree`** (§4.1, L811–813): there are
precisely `15` distinct minimum leader sets of `syntheticTree`. -/
theorem card_minimumLeaderSets_syntheticTree :
    {L : Finset (Fin 15) | IsMinimumLeaderSet syntheticTree L}.ncard = 15 := by
  classical
  rw [show {L : Finset (Fin 15) | IsMinimumLeaderSet syntheticTree L} =
    ↑(Finset.univ.filter (IsMinimumLeaderSet syntheticTree)) from by ext; simp,
    Set.ncard_coe_finset]
  let S : Finset (Finset (Fin 15)) :=
    insert ({5, 6} : Finset (Fin 15))
      (({5, 6} : Finset (Fin 15)).biUnion fun i ↦
        syntheticCore.image fun k ↦ ({i, k} : Finset (Fin 15)))
  have hEq : Finset.univ.filter (IsMinimumLeaderSet syntheticTree) = S := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isMinimumLeaderSet_syntheticTree_iff, S, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro (rfl | ⟨i, hi, k, hk, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, k, hk, rfl⟩
    · rintro (rfl | ⟨i, hi, k, hk, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, k, hk, rfl⟩
  rw [hEq]
  decide

end MinimumLeaderSets

end Papers.arxiv_2112_01169
