module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02403.Topology

import Mathlib.Tactic

/-!
# Concrete Cyber-Physical System Topology Examples (Examples 1 and 2)

This module formalizes Examples 1 and 2 (``, ``, ``,
``) from Sections II-B and VI-A of Nandini Negi and Aranya Chakrabortty, *Optimal
Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical Systems*
(`arXiv:2102.02403v1`), verifying both the binary masks `(I_d, I_o)` in eqs. `(3)`–`(4)` and the
outgoing intra-layer link counts `n_off` before and after topology reassignment (`14` down to `9`).

## Main declarations

- `Papers.arxiv_2102_02403.example1GainNat`, `Papers.arxiv_2102_02403.example1Gain`: `6 × 7`
  feedback gain matrix `K` with distinct nonzero entries `1, 2, ..., 19`.
- `Papers.arxiv_2102_02403.example1Topology`, `Papers.arxiv_2102_02403.example2Topology`:
  `6`-CN cyber-physical topologies before and after reassignment.
- `Papers.arxiv_2102_02403.example1_interLayerMask`,
  `Papers.arxiv_2102_02403.example1_intraLayerMask`: explicit matrix verification of binary masks
  `I_d` and `I_o`.
- `Papers.arxiv_2102_02403.example1_noff`, `Papers.arxiv_2102_02403.example2_noff`:
  outgoing intra-layer link vectors `[0, 2, 4, 2, 3, 3]` (sum `14`) and `[0, 0, 1, 2, 2, 4]`
  (sum `9`).

## Source correspondence

- `` (``, eq. `(9)`) and binary masks `(3)`–`(4)`
- `` (``, eq. `(43)`)

## Formalization Notes

None in these examples.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

section Examples1And2

/-- Underlying integer gain lookup for the 6-input, 7-state example gain matrix. -/
def example1GainNat (i : Fin 6) (j : Fin 7) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 1   -- a
  | 0, 3 => 2   -- b
  | 0, 5 => 3   -- c
  | 0, 6 => 4   -- d
  | 1, 1 => 5   -- e
  | 1, 2 => 6   -- f
  | 1, 4 => 7   -- g
  | 1, 6 => 8   -- h
  | 2, 2 => 9   -- i
  | 2, 3 => 10  -- j
  | 2, 5 => 11  -- k
  | 3, 2 => 12  -- l
  | 3, 3 => 13  -- m
  | 3, 6 => 14  -- n
  | 4, 3 => 15  -- o
  | 4, 4 => 16  -- p
  | 4, 5 => 17  -- q
  | 5, 3 => 18  -- r
  | 5, 5 => 19  -- s
  | _, _ => 0

/-- Feedback gain matrix `K \in \mathbb{R}^{6 \times 7}` for the 6-CN example system, assigning
distinct positive integer entries `1, 2, ..., 19` to the 19 nonzero links. -/
def example1Gain : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ (example1GainNat i j : ℝ)

/-- Initial 6-CN topology on `n = 7` states and `m = 6` inputs with identity orderings, state
partition `[1, 2, 1, 1, 1, 1]`, and input partition `[1, 1, 1, 1, 1, 1]`. -/
def example1Topology : CyberTopology 7 6 6 where
  two_le_ncn := by decide
  statePerm := Equiv.refl (Fin 7)
  inputPerm := Equiv.refl (Fin 6)
  nVec := ![1, 2, 1, 1, 1, 1]
  mVec := ![1, 1, 1, 1, 1, 1]
  nVec_pos := fun i ↦ by fin_cases i <;> decide
  mVec_pos := fun i ↦ by fin_cases i <;> decide
  sum_nVec := by decide
  sum_mVec := by decide

/-- State permutation `X = (2, 1, 5, 7, 3, 4, 6)` (0-indexed `[1, 0, 4, 6, 2, 3, 5]`) for the
reassigned 6-CN topology. -/
def perm7Example2 : Equiv.Perm (Fin 7) :=
  { toFun := ![1, 0, 4, 6, 2, 3, 5]
    invFun := ![1, 0, 4, 5, 2, 6, 3]
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun i ↦ by fin_cases i <;> rfl }

/-- Input permutation `U = (2, 1, 5, 4, 3, 6)` (0-indexed `[1, 0, 4, 3, 2, 5]`) for the
reassigned 6-CN topology. -/
def perm6Example2 : Equiv.Perm (Fin 6) :=
  { toFun := ![1, 0, 4, 3, 2, 5]
    invFun := ![1, 0, 4, 3, 2, 5]
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun i ↦ by fin_cases i <;> rfl }

/-- Reassigned 6-CN topology with state permutation `perm7Example2`, input permutation
`perm6Example2`, state group sizes `[1, 1, 1, 1, 1, 2]`, and input group sizes `[1, 1, 1, 1, 1, 1]`.
-/
def example2Topology : CyberTopology 7 6 6 where
  two_le_ncn := by decide
  statePerm := perm7Example2
  inputPerm := perm6Example2
  nVec := ![1, 1, 1, 1, 1, 2]
  mVec := ![1, 1, 1, 1, 1, 1]
  nVec_pos := fun i ↦ by fin_cases i <;> decide
  mVec_pos := fun i ↦ by fin_cases i <;> decide
  sum_nVec := by decide
  sum_mVec := by decide

private def ex1RowOf (r : Fin 6) : Fin 6 := r
private def ex1ColOf (c : Fin 7) : Fin 6 :=
  match c with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5

private lemma ex1Row_bounds (p r : Fin 6) :
    (groupPrefix example1Topology.mVec p ≤ r.val ∧
      r.val < groupPrefix example1Topology.mVec p + example1Topology.mVec p) ↔
      p = ex1RowOf r := by
  rw [groupPrefix_def]
  fin_cases p <;> fin_cases r <;> decide

private lemma ex1Col_bounds (q : Fin 6) (c : Fin 7) :
    (groupPrefix example1Topology.nVec q ≤ c.val ∧
      c.val < groupPrefix example1Topology.nVec q + example1Topology.nVec q) ↔
      q = ex1ColOf c := by
  rw [groupPrefix_def]
  fin_cases q <;> fin_cases c <;> decide

private lemma example1Topology_inputOwner (i : Fin 6) :
    example1Topology.inputOwner i = ex1RowOf i := by
  symm
  apply example1Topology.eq_inputOwner_of_inputMem
  rw [CyberTopology.inputMem_def]
  exact (ex1Row_bounds (ex1RowOf i) i).mpr rfl

private lemma example1Topology_stateOwner (j : Fin 7) :
    example1Topology.stateOwner j = ex1ColOf j := by
  symm
  apply example1Topology.eq_stateOwner_of_stateMem
  rw [CyberTopology.stateMem_def]
  exact (ex1Col_bounds (ex1ColOf j) j).mpr rfl

/-- Explicit entrywise verification of the inter-layer binary mask `I_d` for `example1Topology`.
-/
theorem example1_interLayerMask :
    interLayerMask example1Topology = Matrix.of fun (i : Fin 6) (j : Fin 7) ↦
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ (j.val = 1 ∨ j.val = 2)) ∨
          (2 ≤ i.val ∧ i.val + 1 = j.val)
      then (1 : ℝ) else 0 := by
  ext i j
  rw [interLayerMask_apply, Matrix.of_apply, example1Topology_inputOwner,
    example1Topology_stateOwner]
  have hiff : (ex1RowOf i = ex1ColOf j) ↔
      ((i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ (j.val = 1 ∨ j.val = 2)) ∨
        (2 ≤ i.val ∧ i.val + 1 = j.val)) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Explicit entrywise verification of the intra-layer binary mask `I_o` for `example1Topology`.
-/
theorem example1_intraLayerMask :
    intraLayerMask example1Topology = Matrix.of fun (i : Fin 6) (j : Fin 7) ↦
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ (j.val = 1 ∨ j.val = 2)) ∨
          (2 ≤ i.val ∧ i.val + 1 = j.val)
      then (0 : ℝ) else 1 := by
  ext i j
  rw [intraLayerMask_apply, Matrix.of_apply, example1Topology_inputOwner,
    example1Topology_stateOwner]
  have hiff : (ex1RowOf i = ex1ColOf j) ↔
      ((i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ (j.val = 1 ∨ j.val = 2)) ∨
        (2 ≤ i.val ∧ i.val + 1 = j.val)) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

private lemma example1_blockPermutedGain_ne_zero (r : Fin 6) (c : Fin 7) :
    blockPermutedGain example1Topology example1Gain r c ≠ 0 ↔
      example1GainNat (example1Topology.inputPerm r) (example1Topology.statePerm c) ≠ 0 := by
  rw [blockPermutedGain_apply]
  change (example1GainNat (example1Topology.inputPerm r) (example1Topology.statePerm c) : ℝ) ≠ 0 ↔
    _
  rw [ne_eq, Nat.cast_eq_zero, ← ne_eq]

private def ex1BlockPred (p q : Fin 6) : Bool :=
  (p == 0 && (q == 0 || q == 2 || q == 4 || q == 5)) ||
  (p == 1 && (q == 1 || q == 3 || q == 5)) ||
  (p == 2 && (q == 1 || q == 2 || q == 4)) ||
  (p == 3 && (q == 1 || q == 2 || q == 5)) ||
  (p == 4 && (q == 2 || q == 3 || q == 4)) ||
  (p == 5 && (q == 2 || q == 4))

private lemma example1_blockNonzero_eq_bool (p q : Fin 6) :
    blockNonzero example1Topology example1Gain p q ↔ ex1BlockPred p q = true := by
  rw [blockNonzero_iff_submatrix]
  have hiff :
      (∃ r c, groupPrefix example1Topology.mVec p ≤ r.val ∧
        r.val < groupPrefix example1Topology.mVec p + example1Topology.mVec p ∧
        groupPrefix example1Topology.nVec q ≤ c.val ∧
        c.val < groupPrefix example1Topology.nVec q + example1Topology.nVec q ∧
        blockPermutedGain example1Topology example1Gain r c ≠ 0) ↔
      (∃ r c, p = ex1RowOf r ∧ q = ex1ColOf c ∧
        example1GainNat (example1Topology.inputPerm r)
          (example1Topology.statePerm c) ≠ 0) := by
    refine exists_congr fun r ↦ exists_congr fun c ↦ ?_
    have hr := ex1Row_bounds p r
    have hc := ex1Col_bounds q c
    have hg := example1_blockPermutedGain_ne_zero r c
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨hr.mp ⟨h1, h2⟩, hc.mp ⟨h3, h4⟩, hg.mp h5⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨(hr.mpr h1).1, (hr.mpr h1).2, (hc.mpr h2).1, (hc.mpr h2).2, hg.mpr h3⟩⟩
  rw [hiff]
  fin_cases p <;> fin_cases q <;> decide

/-- Outgoing intra-layer link counts for the initial 6-CN topology equal `[0, 2, 4, 2, 3, 3]`
with sum `14`. -/
theorem example1_noff :
    (fun q : Fin 6 ↦ outgoingIntraLinks example1Topology example1Gain q) = ![0, 2, 4, 2, 3, 3] ∧
      ∑ q : Fin 6, outgoingIntraLinks example1Topology example1Gain q = 14 := by
  have hcol : ∀ q : Fin 6, outgoingIntraLinks example1Topology example1Gain q =
      (![0, 2, 4, 2, 3, 3] : Fin 6 → ℕ) q := by
    intro q
    rw [outgoingIntraLinks_def]
    have hcard :
        @Finset.card (Fin 6)
          (@Finset.filter (Fin 6) (fun p ↦ p ≠ q ∧ blockNonzero example1Topology example1Gain p q)
            (Classical.decPred _) Finset.univ) =
        (Finset.univ.filter fun p : Fin 6 ↦ p ≠ q ∧ ex1BlockPred p q = true).card := by
      refine congrArg Finset.card ?_
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, example1_blockNonzero_eq_bool]
    rw [hcard]
    fin_cases q <;> decide
  refine ⟨funext hcol, ?_⟩
  simp_rw [hcol]
  decide

private def ex2RowOf (r : Fin 6) : Fin 6 := r
private def ex2ColOf (c : Fin 7) : Fin 6 :=
  match c with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 5

private lemma ex2Row_bounds (p r : Fin 6) :
    (groupPrefix example2Topology.mVec p ≤ r.val ∧
      r.val < groupPrefix example2Topology.mVec p + example2Topology.mVec p) ↔
      p = ex2RowOf r := by
  rw [groupPrefix_def]
  fin_cases p <;> fin_cases r <;> decide

private lemma ex2Col_bounds (q : Fin 6) (c : Fin 7) :
    (groupPrefix example2Topology.nVec q ≤ c.val ∧
      c.val < groupPrefix example2Topology.nVec q + example2Topology.nVec q) ↔
      q = ex2ColOf c := by
  rw [groupPrefix_def]
  fin_cases q <;> fin_cases c <;> decide

private lemma example2_blockPermutedGain_ne_zero (r : Fin 6) (c : Fin 7) :
    blockPermutedGain example2Topology example1Gain r c ≠ 0 ↔
      example1GainNat (example2Topology.inputPerm r) (example2Topology.statePerm c) ≠ 0 := by
  rw [blockPermutedGain_apply]
  change (example1GainNat (example2Topology.inputPerm r) (example2Topology.statePerm c) : ℝ) ≠ 0 ↔
    _
  rw [ne_eq, Nat.cast_eq_zero, ← ne_eq]

private def ex2BlockPred (p q : Fin 6) : Bool :=
  (p == 0 && (q == 0 || q == 2 || q == 3 || q == 4)) ||
  (p == 1 && (q == 1 || q == 3 || q == 5)) ||
  (p == 2 && (q == 2 || q == 5)) ||
  (p == 3 && (q == 3 || q == 4 || q == 5)) ||
  (p == 4 && (q == 4 || q == 5)) ||
  (p == 5 && q == 5)

private lemma example2_blockNonzero_iff (p q : Fin 6) :
    blockNonzero example2Topology example1Gain p q ↔ ex2BlockPred p q = true := by
  rw [blockNonzero_iff_submatrix]
  have hiff :
      (∃ r c, groupPrefix example2Topology.mVec p ≤ r.val ∧
        r.val < groupPrefix example2Topology.mVec p + example2Topology.mVec p ∧
        groupPrefix example2Topology.nVec q ≤ c.val ∧
        c.val < groupPrefix example2Topology.nVec q + example2Topology.nVec q ∧
        blockPermutedGain example2Topology example1Gain r c ≠ 0) ↔
      (∃ r c, p = ex2RowOf r ∧ q = ex2ColOf c ∧
        example1GainNat (example2Topology.inputPerm r)
          (example2Topology.statePerm c) ≠ 0) := by
    refine exists_congr fun r ↦ exists_congr fun c ↦ ?_
    have hr := ex2Row_bounds p r
    have hc := ex2Col_bounds q c
    have hg := example2_blockPermutedGain_ne_zero r c
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨hr.mp ⟨h1, h2⟩, hc.mp ⟨h3, h4⟩, hg.mp h5⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨(hr.mpr h1).1, (hr.mpr h1).2, (hc.mpr h2).1, (hc.mpr h2).2, hg.mpr h3⟩⟩
  rw [hiff]
  fin_cases p <;> fin_cases q <;> decide

/-- Outgoing intra-layer link counts after reassigning the topology equal `[0, 0, 1, 2, 2, 4]`
with total links reduced from `14` to `9` while preserving the gain matrix. -/
theorem example2_noff :
    (fun q : Fin 6 ↦ outgoingIntraLinks example2Topology example1Gain q) = ![0, 0, 1, 2, 2, 4] ∧
      ∑ q : Fin 6, outgoingIntraLinks example2Topology example1Gain q = 9 := by
  have hcol : ∀ q : Fin 6, outgoingIntraLinks example2Topology example1Gain q =
      (![0, 0, 1, 2, 2, 4] : Fin 6 → ℕ) q := by
    intro q
    rw [outgoingIntraLinks_def]
    have hcard :
        @Finset.card (Fin 6)
          (@Finset.filter (Fin 6) (fun p ↦ p ≠ q ∧ blockNonzero example2Topology example1Gain p q)
            (Classical.decPred _) Finset.univ) =
        (Finset.univ.filter fun p : Fin 6 ↦ p ≠ q ∧ ex2BlockPred p q = true).card := by
      refine congrArg Finset.card ?_
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, example2_blockNonzero_iff]
    rw [hcard]
    fin_cases q <;> decide
  refine ⟨funext hcol, ?_⟩
  simp_rw [hcol]
  decide

end Examples1And2

end Papers.arxiv_2102_02403
