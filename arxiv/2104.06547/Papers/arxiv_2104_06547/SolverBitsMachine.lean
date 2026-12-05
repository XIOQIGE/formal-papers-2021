module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverDFS
public import Papers.arxiv_2104_06547.SolverBitsStep

import Mathlib.Tactic.Linarith

/-!
# Full Bit-Array State Machine, Exact `SolverState` Simulation, and Input Reductions

This module assembles the fixed-width `(4 * n + 6)^2`-bit solver state encoding (`sliceBits`,
`assembleStateBits`, `stateDone`, `stateAns`, `stateSlot`, `stateC4*`), defines the full bit-level
transition machine (`solverInitBits`, `solverStepBits`), proves exact step-by-step simulation of
`(solverInit, solverStep)` under `StateRel` (yielding `solverRunBits_rel`), and provides bit-level
input validation (`checkMinDegGe6Bits`, `checkLowDegList2Bits`) and Corollary 2 maximum-degree
fixing (`fixVertexMaxDegBits`).

## Main declarations

- **Bit-state assembly and readers**: `sliceBits`, `emptyFrameBits`, `assembleC4Flat`,
  `assembleStateBits`, `stateDone`, `stateAns`, `stateC4Active`, `stateAdj`, `stateStkFlat`,
  `stateSlot`, `stateC4Flat`, `stateC4S`, `stateC4L`, `stateC4X1`, `stateC4Y1`, `stateC4Y2`,
  `stateC4Mask`.
- **Simulation**: `StateRel`, `solverInitBits`, `solverInitBits_rel`, `solverStepBits`,
  `length_solverStepBits_le`, `solverStepBits_rel`, `solverRunBits_rel`.
- **Corollary 2 and validators**: `degBits`, `maxDegVertexBits`, `fixVertexListBits`,
  `fixVertexMaxDegBits`, `fixVertexMaxDegBits_spec`, `checkMinDegGe6Bits`,
  `checkMinDegGe6Bits_iff`, `checkLowDegList2Bits`, `checkLowDegList2Bits_iff`.

## Source correspondence

Supports the `Turing.FinTM2` bit-array execution of the branching algorithm in
`main.tex` (`arXiv:2104.06547v1`, Section 2, `main.tex:200--534`)
and input reductions for Theorem 1, Corollary 2, and Theorem 3 (`main.tex:178--192`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph Computability
open scoped Finset

/-! ### 1. Bit-Array Slicing, State Assembly, and Field Readers -/

section BitStateAssembly

/-- Fixed-length `len` slice of `xs` starting at `off`, zero-padded with `false`. -/
def sliceBits (xs : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ xs.getD (off + i) false

lemma sliceBits_def (xs : List Bool) (off len : ℕ) :
    sliceBits xs off len = (List.range len).map fun i ↦ xs.getD (off + i) false := by rfl

@[simp] theorem length_sliceBits (xs : List Bool) (off len : ℕ) :
    (sliceBits xs off len).length = len := by
  simp [sliceBits]

theorem getD_sliceBits (xs : List Bool) (off len i : ℕ) :
    (sliceBits xs off len).getD i false = if i < len then xs.getD (off + i) false else false := by
  rw [List.getD_eq_getElem?_getD (l := sliceBits xs off len)]
  dsimp only [sliceBits]
  by_cases h : i < len
  · rw [List.getElem?_map, List.getElem?_range h]
    simp [h, List.getD_eq_getElem?_getD]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [h]

theorem sliceBits_zero_of_length_eq {xs : List Bool} {len : ℕ} (h : xs.length = len) :
    sliceBits xs 0 len = xs := by
  refine List.ext_getElem (by simp [h]) fun i hi1 hi2 ↦ ?_
  simp only [sliceBits, List.getElem_map, List.getElem_range, zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

theorem sliceBits_sliceBits (xs : List Bool) {off₁ len₁ off₂ len₂ : ℕ}
    (hle : off₂ + len₂ ≤ len₁) :
    sliceBits (sliceBits xs off₁ len₁) off₂ len₂ = sliceBits xs (off₁ + off₂) len₂ := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi_len : i < len₂ := by simpa using hi
  have hi_rhs : i < (sliceBits xs (off₁ + off₂) len₂).length := by simpa using hi_len
  have hL : (sliceBits (sliceBits xs off₁ len₁) off₂ len₂)[i] =
      (sliceBits (sliceBits xs off₁ len₁) off₂ len₂).getD i false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hR : (sliceBits xs (off₁ + off₂) len₂)[i] =
      (sliceBits xs (off₁ + off₂) len₂).getD i false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_rhs, Option.getD_some]
  rw [hL, hR, getD_sliceBits, getD_sliceBits, getD_sliceBits]
  simp only [hi_len, ↓reduceIte, show off₂ + i < len₁ by omega, add_assoc]

theorem sliceBits_append_left {xs ys : List Bool} {off len : ℕ} (h : off + len ≤ xs.length) :
    sliceBits (xs ++ ys) off len = sliceBits xs off len := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi_len : i < len := by simpa using hi
  simp only [sliceBits, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]

theorem sliceBits_append_right {xs ys : List Bool} {off len : ℕ} (h : xs.length ≤ off) :
    sliceBits (xs ++ ys) off len = sliceBits ys (off - xs.length) len := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [sliceBits, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    List.getD_eq_getElem?_getD]
  congr 2; omega

theorem sliceBits_replicate_false (k off len : ℕ) :
    sliceBits (List.replicate k false) off len = List.replicate len false := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi_len : i < len := by simpa using hi
  simp only [sliceBits, List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- Empty inactive stack frame of width `frameLen n`. -/
def emptyFrameBits (n : ℕ) : List Bool :=
  List.replicate (frameLen n) false

lemma emptyFrameBits_def (n : ℕ) : emptyFrameBits n = List.replicate (frameLen n) false := by rfl

@[simp] theorem length_emptyFrameBits (n : ℕ) : (emptyFrameBits n).length = frameLen n := by
  simp [emptyFrameBits]

theorem frameBitsRel_none_emptyFrameBits (n : ℕ) :
    FrameBitsRel (n := n) none (emptyFrameBits n) := by
  refine FrameBitsRel.of_none (by simp [emptyFrameBits, frameLen_def]) ?_
  dsimp only [emptyFrameBits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp [frameLen_def]

/-- Packed `(8 * n + 1)`-bit Case 4 cursor payload `[S, L, X₁, Y₁, Y₂, mask]`. -/
def assembleC4Flat (c4S c4L c4X1 c4Y1 c4Y2 c4Mask : List Bool) (n : ℕ) : List Bool :=
  sliceBits c4S 0 n ++ sliceBits c4L 0 (3 * n) ++ sliceBits c4X1 0 n ++
    sliceBits c4Y1 0 n ++ sliceBits c4Y2 0 n ++ sliceBits c4Mask 0 (n + 1)

lemma assembleC4Flat_def (c4S c4L c4X1 c4Y1 c4Y2 c4Mask : List Bool) (n : ℕ) :
    assembleC4Flat c4S c4L c4X1 c4Y1 c4Y2 c4Mask n =
      sliceBits c4S 0 n ++ sliceBits c4L 0 (3 * n) ++ sliceBits c4X1 0 n ++
        sliceBits c4Y1 0 n ++ sliceBits c4Y2 0 n ++ sliceBits c4Mask 0 (n + 1) := by rfl

@[simp] theorem length_assembleC4Flat (c4S c4L c4X1 c4Y1 c4Y2 c4Mask : List Bool) (n : ℕ) :
    (assembleC4Flat c4S c4L c4X1 c4Y1 c4Y2 c4Mask n).length = 8 * n + 1 := by
  simp only [assembleC4Flat, List.length_append, length_sliceBits]; omega

/-- Fixed-width `(4 * n + 6)^2`-bit solver state packet `[b0, b1, b2] ++ adj ++ stk ++ c4 ++ pad`.
-/
def assembleStateBits (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) (n : ℕ) : List Bool :=
  [b0, b1, b2] ++ sliceBits adj 0 (n * n) ++ sliceBits stkFlat 0 (stkSlots n * frameLen n) ++
    sliceBits c4Flat 0 (8 * n + 1) ++ List.replicate (stateTotalLen n - stateUsedLen n) false

lemma assembleStateBits_def (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) (n : ℕ) :
    assembleStateBits b0 b1 b2 adj stkFlat c4Flat n =
      [b0, b1, b2] ++ sliceBits adj 0 (n * n) ++ sliceBits stkFlat 0 (stkSlots n * frameLen n) ++
        sliceBits c4Flat 0 (8 * n + 1) ++
        List.replicate (stateTotalLen n - stateUsedLen n) false := by
  rfl

@[simp] theorem length_assembleStateBits (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool)
    (n : ℕ) : (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n).length = stateTotalLen n := by
  have hle := stateUsedLen_le_stateTotalLen n
  simp only [assembleStateBits, List.length_append, List.length_cons, List.length_nil,
    length_sliceBits, List.length_replicate]
  rw [stateUsedLen_def, c4Off_def, stkOff_def] at hle ⊢
  omega

theorem nOfStateBits_assembleStateBits (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool)
    (n : ℕ) : nOfStateBits (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) = n := by
  rw [nOfStateBits_def, length_assembleStateBits, stateTotalLen_def, sq, Nat.sqrt_eq]
  omega

/-- Reads the `done` flag (bit `0`) from an encoded solver state. -/
def stateDone (st : List Bool) : Bool := st.getD 0 false
/-- Reads the `ans` flag (bit `1`) from an encoded solver state. -/
def stateAns (st : List Bool) : Bool := st.getD 1 false
/-- Reads the `case4.isSome` flag (bit `2`) from an encoded solver state. -/
def stateC4Active (st : List Bool) : Bool := st.getD 2 false
/-- Reads the `n * n` adjacency bit-matrix from an encoded solver state. -/
def stateAdj (st : List Bool) (n : ℕ) : List Bool := sliceBits st adjOff (n * n)
/-- Reads the flat stack-buffer bits from an encoded solver state. -/
def stateStkFlat (st : List Bool) (n : ℕ) : List Bool :=
  sliceBits st (stkOff n) (stkSlots n * frameLen n)
/-- Reads stack frame slot `i` (`< stkSlots n`) from an encoded solver state. -/
def stateSlot (st : List Bool) (n i : ℕ) : List Bool := sliceBits st (slotOff n i) (frameLen n)
/-- Reads the flat `(8 * n + 1)`-bit Case 4 cursor segment from an encoded solver state. -/
def stateC4Flat (st : List Bool) (n : ℕ) : List Bool := sliceBits st (c4Off n) (8 * n + 1)
/-- Reads `c4.S` (`n` bits) from an encoded solver state. -/
def stateC4S (st : List Bool) (n : ℕ) : List Bool := sliceBits st (c4SOff n) n
/-- Reads `c4.L` (`3 * n` bits) from an encoded solver state. -/
def stateC4L (st : List Bool) (n : ℕ) : List Bool := sliceBits st (c4LOff n) (3 * n)
/-- Reads `c4.X₁` (`n` bits) from an encoded solver state. -/
def stateC4X1 (st : List Bool) (n : ℕ) : List Bool := sliceBits st (c4X1Off n) n
/-- Reads `c4.Y₁` (`n` bits) from an encoded solver state. -/
def stateC4Y1 (st : List Bool) (n : ℕ) : List Bool := sliceBits st (c4Y1Off n) n
/-- Reads `c4.Y₂` (`n` bits) from an encoded solver state. -/
def stateC4Y2 (st : List Bool) (n : ℕ) : List Bool := sliceBits st (c4Y2Off n) n
/-- Reads `c4.mask` (`n + 1` bits) from an encoded solver state. -/
def stateC4Mask (st : List Bool) (n : ℕ) : List Bool := sliceBits st (c4MaskOff n) (n + 1)

lemma stateDone_def (st : List Bool) : stateDone st = st.getD 0 false := by rfl
lemma stateAns_def (st : List Bool) : stateAns st = st.getD 1 false := by rfl
lemma stateC4Active_def (st : List Bool) : stateC4Active st = st.getD 2 false := by rfl
lemma stateAdj_def (st : List Bool) (n : ℕ) :
    stateAdj st n = sliceBits st adjOff (n * n) := by rfl
lemma stateStkFlat_def (st : List Bool) (n : ℕ) :
    stateStkFlat st n = sliceBits st (stkOff n) (stkSlots n * frameLen n) := by rfl
lemma stateSlot_def (st : List Bool) (n i : ℕ) :
    stateSlot st n i = sliceBits st (slotOff n i) (frameLen n) := by rfl
lemma stateC4Flat_def (st : List Bool) (n : ℕ) :
    stateC4Flat st n = sliceBits st (c4Off n) (8 * n + 1) := by rfl
lemma stateC4S_def (st : List Bool) (n : ℕ) :
    stateC4S st n = sliceBits st (c4SOff n) n := by rfl
lemma stateC4L_def (st : List Bool) (n : ℕ) :
    stateC4L st n = sliceBits st (c4LOff n) (3 * n) := by rfl
lemma stateC4X1_def (st : List Bool) (n : ℕ) :
    stateC4X1 st n = sliceBits st (c4X1Off n) n := by rfl
lemma stateC4Y1_def (st : List Bool) (n : ℕ) :
    stateC4Y1 st n = sliceBits st (c4Y1Off n) n := by rfl
lemma stateC4Y2_def (st : List Bool) (n : ℕ) :
    stateC4Y2 st n = sliceBits st (c4Y2Off n) n := by rfl
lemma stateC4Mask_def (st : List Bool) (n : ℕ) :
    stateC4Mask st n = sliceBits st (c4MaskOff n) (n + 1) := by rfl

@[simp] theorem stateDone_assemble (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) (n : ℕ) :
    stateDone (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) = b0 := by
  simp [stateDone_def, assembleStateBits_def, List.append_assoc]

@[simp] theorem stateAns_assemble (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) (n : ℕ) :
    stateAns (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) = b1 := by
  simp [stateAns_def, assembleStateBits_def, List.append_assoc]

@[simp] theorem stateC4Active_assemble (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool)
    (n : ℕ) : stateC4Active (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) = b2 := by
  simp [stateC4Active_def, assembleStateBits_def, List.append_assoc]

theorem stateAdj_assemble (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) (n : ℕ) :
    stateAdj (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) n = sliceBits adj 0 (n * n) := by
  rw [stateAdj_def, assembleStateBits_def, adjOff_def,
    sliceBits_append_left (by simp; omega), sliceBits_append_left (by simp; omega),
    sliceBits_append_left (by simp; omega), sliceBits_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.sub_self]
  exact sliceBits_sliceBits _ (by simp)

theorem stateStkFlat_assemble (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) (n : ℕ) :
    stateStkFlat (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) n =
      sliceBits stkFlat 0 (stkSlots n * frameLen n) := by
  rw [stateStkFlat_def, assembleStateBits_def, stkOff_def,
    sliceBits_append_left (by simp; omega), sliceBits_append_left (by simp; omega),
    sliceBits_append_right (by simp; omega)]
  have hzero : 3 + n * n - ([b0, b1, b2] ++ sliceBits adj 0 (n * n)).length = 0 := by
    simp; omega
  rw [hzero]
  exact sliceBits_sliceBits _ (by simp)

theorem stateSlot_assemble (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) {n i : ℕ}
    (hi : i < stkSlots n) :
    stateSlot (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) n i =
      sliceBits stkFlat (i * frameLen n) (frameLen n) := by
  have hle : (i + 1) * frameLen n ≤ stkSlots n * frameLen n :=
    Nat.mul_le_mul_right _ hi
  have hsum : i * frameLen n + frameLen n = (i + 1) * frameLen n := by ring
  rw [stateSlot_def, slotOff_def, stkOff_def, assembleStateBits_def,
    sliceBits_append_left (by simp; omega), sliceBits_append_left (by simp; omega),
    sliceBits_append_right (by simp; omega)]
  have hzero : 3 + n * n + i * frameLen n -
      ([b0, b1, b2] ++ sliceBits adj 0 (n * n)).length = i * frameLen n := by
    simp; omega
  rw [hzero]
  exact (sliceBits_sliceBits stkFlat (by rw [hsum]; exact hle)).trans (by rw [Nat.zero_add])

theorem stateC4Flat_assemble (b0 b1 b2 : Bool) (adj stkFlat c4Flat : List Bool) (n : ℕ) :
    stateC4Flat (assembleStateBits b0 b1 b2 adj stkFlat c4Flat n) n =
      sliceBits c4Flat 0 (8 * n + 1) := by
  rw [stateC4Flat_def, assembleStateBits_def, c4Off_def, stkOff_def,
    sliceBits_append_left (by simp; omega), sliceBits_append_right (by simp; omega)]
  have hzero : 3 + n * n + stkSlots n * frameLen n -
      ([b0, b1, b2] ++ sliceBits adj 0 (n * n) ++
        sliceBits stkFlat 0 (stkSlots n * frameLen n)).length = 0 := by
    simp; omega
  rw [hzero]
  exact sliceBits_sliceBits _ (by simp)

theorem stateC4_slices_assemble (b0 b1 b2 : Bool) (adj stkFlat c4S c4L c4X1 c4Y1 c4Y2 c4Mask :
    List Bool) (n : ℕ) :
    let st := assembleStateBits b0 b1 b2 adj stkFlat
      (assembleC4Flat c4S c4L c4X1 c4Y1 c4Y2 c4Mask n) n
    stateC4S st n = sliceBits c4S 0 n ∧
    stateC4L st n = sliceBits c4L 0 (3 * n) ∧
    stateC4X1 st n = sliceBits c4X1 0 n ∧
    stateC4Y1 st n = sliceBits c4Y1 0 n ∧
    stateC4Y2 st n = sliceBits c4Y2 0 n ∧
    stateC4Mask st n = sliceBits c4Mask 0 (n + 1) := by
  intro st
  have hflat : stateC4Flat st n = assembleC4Flat c4S c4L c4X1 c4Y1 c4Y2 c4Mask n := by
    rw [stateC4Flat_assemble, sliceBits_zero_of_length_eq (length_assembleC4Flat _ _ _ _ _ _ n)]
  have hsub : ∀ {off len : ℕ}, off + len ≤ 8 * n + 1 →
      sliceBits st (c4Off n + off) len = sliceBits (stateC4Flat st n) off len := by
    intro off len hle
    rw [stateC4Flat_def, sliceBits_sliceBits st hle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stateC4S_def, c4SOff_def]
    refine ((by simpa only [Nat.add_zero] using hsub (off := 0) (len := n) (by omega) :
      sliceBits st (c4Off n) n = sliceBits (stateC4Flat st n) 0 n)).trans ?_
    rw [hflat, assembleC4Flat_def,
      sliceBits_append_left (by simp), sliceBits_append_left (by simp),
      sliceBits_append_left (by simp), sliceBits_append_left (by simp),
      sliceBits_append_left (by simp)]
    exact sliceBits_sliceBits _ (by simp)
  · rw [stateC4L_def, c4LOff_def]
    refine (hsub (off := n) (len := 3 * n) (by omega)).trans ?_
    rw [hflat, assembleC4Flat_def,
      sliceBits_append_left (by simp), sliceBits_append_left (by simp),
      sliceBits_append_left (by simp), sliceBits_append_left (by simp),
      sliceBits_append_right (by simp)]
    simp only [length_sliceBits, Nat.sub_self]
    exact sliceBits_sliceBits _ (by simp)
  · rw [stateC4X1_def, c4X1Off_def]
    refine (hsub (off := 4 * n) (len := n) (by omega)).trans ?_
    rw [hflat, assembleC4Flat_def,
      sliceBits_append_left (by simp; omega), sliceBits_append_left (by simp; omega),
      sliceBits_append_left (by simp; omega), sliceBits_append_right (by simp; omega)]
    simp only [List.length_append, length_sliceBits, show 4 * n - (n + 3 * n) = 0 by omega]
    exact sliceBits_sliceBits _ (by simp)
  · rw [stateC4Y1_def, c4Y1Off_def]
    refine (hsub (off := 5 * n) (len := n) (by omega)).trans ?_
    rw [hflat, assembleC4Flat_def,
      sliceBits_append_left (by simp; omega), sliceBits_append_left (by simp; omega),
      sliceBits_append_right (by simp; omega)]
    simp only [List.length_append, length_sliceBits, show 5 * n - (n + 3 * n + n) = 0 by omega]
    exact sliceBits_sliceBits _ (by simp)
  · rw [stateC4Y2_def, c4Y2Off_def]
    refine (hsub (off := 6 * n) (len := n) (by omega)).trans ?_
    rw [hflat, assembleC4Flat_def,
      sliceBits_append_left (by simp; omega), sliceBits_append_right (by simp; omega)]
    simp only [List.length_append, length_sliceBits,
      show 6 * n - (n + 3 * n + n + n) = 0 by omega]
    exact sliceBits_sliceBits _ (by simp)
  · rw [stateC4Mask_def, c4MaskOff_def]
    refine (hsub (off := 7 * n) (len := n + 1) (by omega)).trans ?_
    rw [hflat, assembleC4Flat_def, sliceBits_append_right (by simp; omega)]
    simp only [List.length_append, length_sliceBits,
      show 7 * n - (n + 3 * n + n + n + n) = 0 by omega]
    exact sliceBits_sliceBits _ (by simp)

end BitStateAssembly

/-! ### 2. Full Bit-Array State Machine and Step-by-Step DFS Simulation -/

section SolverBitsTransition

/-- Simulation invariant connecting a `SolverState n` and its fixed-width bit-array packet `st`. -/
def StateRel {n : ℕ} (G : SimpleGraph (Fin n)) (stDFS : SolverState n) (stBits : List Bool) :
    Prop :=
  stBits.length = stateTotalLen n ∧
  AdjBitsRel G (stateAdj stBits n) ∧
  stDFS.stack.length ≤ stkSlots n ∧
  (∀ i < stkSlots n, FrameBitsRel stDFS.stack[i]? (stateSlot stBits n i)) ∧
  (match stDFS.case4 with
  | none => stateC4Active stBits = false
  | some c =>
    stateC4Active stBits = true ∧
      c.X₁.card + c.Y₂.card ≤ n ∧
      c.mask ≤ 2 ^ (c.X₁.card + c.Y₂.card) ∧
      SetBitsRel c.S (stateC4S stBits n) ∧
      ListBitsRel c.L (stateC4L stBits n) ∧
      SetBitsRel c.X₁ (stateC4X1 stBits n) ∧
      SetBitsRel c.Y₁ (stateC4Y1 stBits n) ∧
      SetBitsRel c.Y₂ (stateC4Y2 stBits n) ∧
      MaskBitsRel n c.mask (stateC4Mask stBits n)) ∧
  (match stDFS.done with
  | none => stateDone stBits = false
  | some b => stateDone stBits = true ∧ stateAns stBits = b)

/-- Initializes the bit-array solver state from `(encodeFinGraph G, encodeFinListBits L)`. -/
def solverInitBits (p : List Bool × List Bool) : List Bool :=
  let adj := p.1
  let lBits := p.2
  let n := Nat.sqrt adj.length
  let rawFr := mkFrameBits true n (fun _ ↦ true) (fun v c ↦ lBits.getD (v * 3 + c) false)
  let fr := postSimplifyBits adj n rawFr
  let emptyStk := List.replicate (stkSlots n * frameLen n) false
  let emptyC4 := List.replicate (8 * n + 1) false
  if !(fr.getD 0 false) then
    assembleStateBits true false false adj emptyStk emptyC4 n
  else if !((List.range n).any fun v ↦ frameS fr v) then
    assembleStateBits true true false adj emptyStk emptyC4 n
  else
    let stk := sliceBits fr 0 (frameLen n) ++
      List.replicate ((stkSlots n - 1) * frameLen n) false
    assembleStateBits false false false adj stk emptyC4 n

lemma solverInitBits_def (p : List Bool × List Bool) :
    solverInitBits p =
      let adj := p.1
      let lBits := p.2
      let n := Nat.sqrt adj.length
      let rawFr := mkFrameBits true n (fun _ ↦ true) (fun v c ↦ lBits.getD (v * 3 + c) false)
      let fr := postSimplifyBits adj n rawFr
      let emptyStk := List.replicate (stkSlots n * frameLen n) false
      let emptyC4 := List.replicate (8 * n + 1) false
      if !(fr.getD 0 false) then
        assembleStateBits true false false adj emptyStk emptyC4 n
      else if !((List.range n).any fun v ↦ frameS fr v) then
        assembleStateBits true true false adj emptyStk emptyC4 n
      else
        let stk := sliceBits fr 0 (frameLen n) ++
          List.replicate ((stkSlots n - 1) * frameLen n) false
        assembleStateBits false false false adj stk emptyC4 n := by rfl

theorem length_solverInitBits (p : List Bool × List Bool) :
    (solverInitBits p).length = stateTotalLen (Nat.sqrt p.1.length) := by
  dsimp only [solverInitBits]
  split_ifs <;> simp

theorem solverInitBits_rel {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin 3)) :
    StateRel G (solverInit G Finset.univ L)
      (solverInitBits (encodeFinGraph ⟨n, G⟩, encodeFinListBits L)) := by
  have hadj : AdjBitsRel G (encodeFinGraph ⟨n, G⟩) := adjBitsRel_encodeFinGraph G
  have hsqrt : Nat.sqrt (encodeFinGraph ⟨n, G⟩).length = n := by
    rw [hadj.length_eq, Nat.sqrt_eq]
  have hraw : FrameBitsRel (some (Finset.univ, L))
      (mkFrameBits true n (fun _ ↦ true)
        (fun v c ↦ (encodeFinListBits L).getD (v * 3 + c) false)) := by
    refine FrameBitsRel.of_some (length_mkFrameBits _ _ _ _)
      (getD_mkFrameBits_zero _ _ _ _) (fun v ↦ ?_) (fun v c ↦ ?_)
    · rw [getD_mkFrameBits_S _ _ _ _ v.2]; simp
    · rw [getD_mkFrameBits_L _ _ _ _ v.2 c.2, getD_encodeFinListBits]
  have hfr := postSimplifyBits_spec hadj Finset.univ L hraw
  have hadj_slice : ∀ (b0 b1 b2 : Bool) (stk c4 : List Bool),
      AdjBitsRel G (stateAdj (assembleStateBits b0 b1 b2 (encodeFinGraph ⟨n, G⟩) stk c4 n) n) := by
    intro b0 b1 b2 stk c4
    rw [stateAdj_assemble, sliceBits_zero_of_length_eq hadj.length_eq]
    exact hadj
  have hslot_empty : ∀ (b0 b1 b2 : Bool) (c4 : List Bool) {i : ℕ}, i < stkSlots n →
      FrameBitsRel (n := n) none (stateSlot (assembleStateBits b0 b1 b2 (encodeFinGraph ⟨n, G⟩)
        (List.replicate (stkSlots n * frameLen n) false) c4 n) n i) := by
    intro b0 b1 b2 c4 i hi
    rw [stateSlot_assemble _ _ _ _ _ _ hi, sliceBits_replicate_false]
    exact frameBitsRel_none_emptyFrameBits n
  rw [solverInit_def, solverInitBits_def]
  dsimp only
  rw [hsqrt]
  cases hp : postSimplifyFin G Finset.univ L with
  | none =>
    rw [hp] at hfr
    have h0 : (postSimplifyBits (encodeFinGraph ⟨n, G⟩) n
        (mkFrameBits true n (fun _ ↦ true)
          (fun v c ↦ (encodeFinListBits L).getD (v * 3 + c) false))).getD 0 false = false :=
      hfr.getD_zero_none
    simp only [h0, Bool.not_false, ↓reduceIte]
    refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_slice _ _ _ _ _, by simp,
      fun i hi ↦ ?_, by simp, by simp, by simp⟩
    simpa using hslot_empty true false false _ hi
  | some q =>
    rcases q with ⟨S', L'⟩
    rw [hp] at hfr
    have h0 : (postSimplifyBits (encodeFinGraph ⟨n, G⟩) n
        (mkFrameBits true n (fun _ ↦ true)
          (fun v c ↦ (encodeFinListBits L).getD (v * 3 + c) false))).getD 0 false = true :=
      hfr.getD_zero_some
    have hany_iff : ((List.range n).any fun v ↦
        frameS (postSimplifyBits (encodeFinGraph ⟨n, G⟩) n
          (mkFrameBits true n (fun _ ↦ true)
            (fun v c ↦ (encodeFinListBits L).getD (v * 3 + c) false))) v) = false ↔ S' = ∅ := by
      rw [Bool.eq_false_iff, Finset.eq_empty_iff_forall_notMem]
      simp only [ne_eq, List.any_eq_true, List.mem_range, not_exists, not_and]
      constructor
      · intro h v hv
        have h1 := h v.1 v.2
        rw [hfr.frameS_eq v, decide_eq_true hv] at h1
        exact h1 rfl
      · intro h v hv hS
        apply h ⟨v, hv⟩
        rw [← decide_eq_true_iff (p := ⟨v, hv⟩ ∈ S'), ← hfr.frameS_eq ⟨v, hv⟩]
        exact hS
    by_cases hEmpty : S' = ∅
    · have hany_f := hany_iff.mpr hEmpty
      simp only [hEmpty, ↓reduceIte, h0, Bool.not_true, Bool.false_eq_true, hany_f, Bool.not_false]
      refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_slice _ _ _ _ _, by simp,
        fun i hi ↦ ?_, by simp, by simp, by simp⟩
      simpa using hslot_empty true true false _ hi
    · have hany_t : ((List.range n).any fun v ↦
          frameS (postSimplifyBits (encodeFinGraph ⟨n, G⟩) n
            (mkFrameBits true n (fun _ ↦ true)
              (fun v c ↦ (encodeFinListBits L).getD (v * 3 + c) false))) v) = true :=
        Bool.eq_true_of_not_eq_false (mt hany_iff.mp hEmpty)
      simp only [hEmpty, ↓reduceIte, h0, Bool.not_true, Bool.false_eq_true, hany_t]
      have hstk_le : [(S', L')].length ≤ stkSlots n := by simp [stkSlots_def]
      refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_slice _ _ _ _ _, hstk_le,
        fun i hi ↦ ?_, by simp, by simp⟩
      rw [stateSlot_assemble _ _ _ _ _ _ hi]
      cases i with
      | zero =>
        rw [Nat.zero_mul, sliceBits_append_left (by simp), sliceBits_sliceBits _ (by simp),
          Nat.zero_add,
          sliceBits_zero_of_length_eq (hfr.length_eq.trans (frameLen_def n).symm)]
        exact hfr
      | succ k =>
        rw [sliceBits_append_right (by simp [Nat.succ_mul]), sliceBits_replicate_false]
        exact frameBitsRel_none_emptyFrameBits n

/-- Single deterministic step of the bit-array solver machine on an encoded state `st`. -/
def solverStepBits (st : List Bool) : List Bool :=
  if stateDone st then st
  else
    let n := nOfStateBits st
    let adj := stateAdj st n
    let stkFlat := stateStkFlat st n
    let c4Flat := stateC4Flat st n
    if stateC4Active st then
      let c4S := stateC4S st n
      let c4L := stateC4L st n
      let c4X1 := stateC4X1 st n
      let c4Y1 := stateC4Y1 st n
      let c4Y2 := stateC4Y2 st n
      let c4Mask := stateC4Mask st n
      let K := ((List.range n).filter fun a ↦ c4X1.getD a false).length +
        ((List.range n).filter fun a ↦ c4Y2.getD a false).length
      if !(c4Mask.getD K false) then
        if decideAtMostTwoListBits 3
            (maskAdjBits adj c4S n, padTwoListBits adj c4S c4L c4X1 c4Y1 c4Y2 c4Mask n) then
          assembleStateBits true true false adj stkFlat c4Flat n
        else
          assembleStateBits false false true adj stkFlat
            (assembleC4Flat c4S c4L c4X1 c4Y1 c4Y2 (incMaskBits c4Mask) n) n
      else
        assembleStateBits false false false adj stkFlat c4Flat n
    else
      let fr0 := stateSlot st n 0
      if !(fr0.getD 0 false) then
        assembleStateBits true false false adj (List.replicate (stkSlots n * frameLen n) false)
          c4Flat n
      else if !((List.range n).any fun v ↦ frameS fr0 v) then
        assembleStateBits true true false adj (List.replicate (stkSlots n * frameLen n) false)
          c4Flat n
      else
        let v := pickBranchBits adj fr0 n
        let restTail := sliceBits st (slotOff n 1) ((stkSlots n - 1) * frameLen n) ++
          emptyFrameBits n
        if v < n then
          let c0 := branchChildBits adj fr0 n v 0
          let c1 := branchChildBits adj fr0 n v 1
          let c2 := branchChildBits adj fr0 n v 2
          let p0 := if c0.getD 0 false then sliceBits c0 0 (frameLen n) else []
          let p1 := if c1.getD 0 false then sliceBits c1 0 (frameLen n) else []
          let p2 := if c2.getD 0 false then sliceBits c2 0 (frameLen n) else []
          assembleStateBits false false false adj
            (sliceBits (p0 ++ p1 ++ p2 ++ restTail) 0 (stkSlots n * frameLen n)) c4Flat n
        else
          let x1 := greedyExtendBits adj fr0 n
          let y1 := case4Y1Bits adj fr0 x1 n
          let y2 := case4Y2Bits fr0 y1 n
          let newC4 := assembleC4Flat (sliceBits fr0 1 n) (sliceBits fr0 (1 + n) (3 * n))
            x1 y1 y2 (List.replicate (n + 1) false) n
          assembleStateBits false false true adj restTail newC4 n

lemma solverStepBits_def (st : List Bool) :
    solverStepBits st =
      if stateDone st then st
      else
        let n := nOfStateBits st
        let adj := stateAdj st n
        let stkFlat := stateStkFlat st n
        let c4Flat := stateC4Flat st n
        if stateC4Active st then
          let c4S := stateC4S st n
          let c4L := stateC4L st n
          let c4X1 := stateC4X1 st n
          let c4Y1 := stateC4Y1 st n
          let c4Y2 := stateC4Y2 st n
          let c4Mask := stateC4Mask st n
          let K := ((List.range n).filter fun a ↦ c4X1.getD a false).length +
            ((List.range n).filter fun a ↦ c4Y2.getD a false).length
          if !(c4Mask.getD K false) then
            if decideAtMostTwoListBits 3
                (maskAdjBits adj c4S n, padTwoListBits adj c4S c4L c4X1 c4Y1 c4Y2 c4Mask n) then
              assembleStateBits true true false adj stkFlat c4Flat n
            else
              assembleStateBits false false true adj stkFlat
                (assembleC4Flat c4S c4L c4X1 c4Y1 c4Y2 (incMaskBits c4Mask) n) n
          else
            assembleStateBits false false false adj stkFlat c4Flat n
        else
          let fr0 := stateSlot st n 0
          if !(fr0.getD 0 false) then
            assembleStateBits true false false adj
              (List.replicate (stkSlots n * frameLen n) false) c4Flat n
          else if !((List.range n).any fun v ↦ frameS fr0 v) then
            assembleStateBits true true false adj
              (List.replicate (stkSlots n * frameLen n) false) c4Flat n
          else
            let v := pickBranchBits adj fr0 n
            let restTail := sliceBits st (slotOff n 1) ((stkSlots n - 1) * frameLen n) ++
              emptyFrameBits n
            if v < n then
              let c0 := branchChildBits adj fr0 n v 0
              let c1 := branchChildBits adj fr0 n v 1
              let c2 := branchChildBits adj fr0 n v 2
              let p0 := if c0.getD 0 false then sliceBits c0 0 (frameLen n) else []
              let p1 := if c1.getD 0 false then sliceBits c1 0 (frameLen n) else []
              let p2 := if c2.getD 0 false then sliceBits c2 0 (frameLen n) else []
              assembleStateBits false false false adj
                (sliceBits (p0 ++ p1 ++ p2 ++ restTail) 0 (stkSlots n * frameLen n)) c4Flat n
            else
              let x1 := greedyExtendBits adj fr0 n
              let y1 := case4Y1Bits adj fr0 x1 n
              let y2 := case4Y2Bits fr0 y1 n
              let newC4 := assembleC4Flat (sliceBits fr0 1 n) (sliceBits fr0 (1 + n) (3 * n))
                x1 y1 y2 (List.replicate (n + 1) false) n
              assembleStateBits false false true adj restTail newC4 n := by
  rfl

private lemma stateTotalLen_nOfStateBits_le (st : List Bool) :
    stateTotalLen (nOfStateBits st) ≤ max st.length 36 := by
  let s := Nat.sqrt st.length
  by_cases hs : s < 6
  · have hn : nOfStateBits st = 0 := by
      rw [nOfStateBits_def]; change (s - 6) / 4 = 0; omega
    rw [hn, stateTotalLen_def]
    exact le_max_of_le_right (by decide)
  · have hn : 4 * nOfStateBits st + 6 ≤ s := by
      rw [nOfStateBits_def]; change 4 * ((s - 6) / 4) + 6 ≤ s; omega
    have hsq : s * s ≤ st.length := by simpa [sq] using Nat.sqrt_le' st.length
    rw [stateTotalLen_def]
    calc (4 * nOfStateBits st + 6) ^ 2
        ≤ s ^ 2 := Nat.pow_le_pow_left hn 2
      _ = s * s := sq s
      _ ≤ st.length := hsq
      _ ≤ max st.length 36 := le_max_left _ _

theorem length_solverStepBits_le (st : List Bool) :
    (solverStepBits st).length ≤ max st.length 36 := by
  dsimp only [solverStepBits]
  by_cases hd : stateDone st = true
  · simp only [hd, ↓reduceIte]; exact le_max_left _ _
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rw [length_assembleStateBits] <;> exact stateTotalLen_nOfStateBits_le st

theorem length_iterate_solverStepBits_le (st : List Bool) (k : ℕ) :
    ((solverStepBits)^[k] st).length ≤ max st.length 36 := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (length_solverStepBits_le _).trans (max_le ih (le_max_right _ _))

private lemma branchFrames_flat_spec {n : ℕ}
    (opt : Fin 3 → Option (Finset (Fin n) × (Fin n → Finset (Fin 3))))
    (c : Fin 3 → List Bool) (hc : ∀ d, FrameBitsRel (opt d) (c d)) (ds : List (Fin 3)) :
    let ch := ds.filterMap opt
    let flat := (ds.map fun d ↦
      if (c d).getD 0 false then sliceBits (c d) 0 (frameLen n) else []).flatten
    flat.length = ch.length * frameLen n ∧
      ∀ j (hj : j < ch.length),
        FrameBitsRel (some ch[j]) (sliceBits flat (j * frameLen n) (frameLen n)) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rcases ih with ⟨hlen, hslot⟩
    dsimp only
    cases hd : opt d with
    | none =>
      have hc0 : (c d).getD 0 false = false := (hd ▸ hc d).getD_zero_none
      simp only [List.filterMap_cons, hd, List.map_cons, hc0, Bool.false_eq_true, ↓reduceIte,
        List.flatten_cons, List.nil_append]
      exact ⟨hlen, hslot⟩
    | some fr =>
      have hcd := hd ▸ hc d
      have hc0 : (c d).getD 0 false = true := hcd.getD_zero_some
      have hslice : sliceBits (c d) 0 (frameLen n) = c d :=
        sliceBits_zero_of_length_eq (hcd.length_eq.trans (frameLen_def n).symm)
      simp only [List.filterMap_cons, hd, List.map_cons, hc0, ↓reduceIte, List.flatten_cons,
        List.length_append, List.length_cons, hslice, hcd.length_eq, ← frameLen_def, hlen]
      refine ⟨by ring, fun j hj ↦ ?_⟩
      cases j with
      | zero =>
        rw [Nat.zero_mul, sliceBits_append_left (by simp [hcd.length_eq, frameLen_def]),
          hslice]
        exact hcd
      | succ k =>
        rw [sliceBits_append_right (by
          rw [hcd.length_eq, ← frameLen_def, Nat.succ_mul]; exact Nat.le_add_left _ _),
          show (k + 1) * frameLen n - (c d).length = k * frameLen n by
            rw [hcd.length_eq, ← frameLen_def, Nat.succ_mul, Nat.add_sub_cancel]]
        exact hslot k (by simpa using hj)

theorem solverStepBits_rel {n : ℕ} {G : SimpleGraph (Fin n)} {S₀ : Finset (Fin n)}
    {L₀ : Fin n → Finset (Fin 3)} {stDFS : SolverState n} {stBits : List Bool}
    (hInv : SolverInvariant G S₀ L₀ stDFS) (hRel : StateRel G stDFS stBits) :
    StateRel G (solverStep G stDFS) (solverStepBits stBits) := by
  rcases hRel with ⟨hlen, hadj, hstk_len, hslots, hc4, hdone⟩
  have hnOf : nOfStateBits stBits = n := by
    rw [nOfStateBits_def, hlen, stateTotalLen_def, sq, Nat.sqrt_eq]; omega
  cases hdn : stDFS.done with
  | some b =>
    rw [hdn] at hdone
    rw [solverStep_of_done G hdn]
    have hsb : solverStepBits stBits = stBits := by
      dsimp only [solverStepBits]
      simp [hdone.1]
    rw [hsb]
    exact ⟨hlen, hadj, hstk_len, hslots, hc4, by rw [hdn]; exact hdone⟩
  | none =>
    rw [hdn] at hdone
    have hinv_next := (solverStep_invariant_and_drop hInv).1
    rw [solverStep_def, solverStepBits_def]
    rw [hdn, hdone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change StateRel G _ (let n' := nOfStateBits stBits; _)
    dsimp only
    rw [hnOf]
    have hadj_pres : ∀ (b0 b1 b2 : Bool) (stk c4 : List Bool),
        AdjBitsRel G (stateAdj (assembleStateBits b0 b1 b2 (stateAdj stBits n) stk c4 n) n) := by
      intro b0 b1 b2 stk c4
      rw [stateAdj_assemble, sliceBits_zero_of_length_eq hadj.length_eq]
      exact hadj
    have hslot_pres : ∀ (b0 b1 b2 : Bool) (c4 : List Bool) {i : ℕ}, i < stkSlots n →
        stateSlot
          (assembleStateBits b0 b1 b2 (stateAdj stBits n) (stateStkFlat stBits n) c4 n) n i =
            stateSlot stBits n i := by
      intro b0 b1 b2 c4 i hi
      have hle : i * frameLen n + frameLen n ≤ stkSlots n * frameLen n := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (frameLen n) (by omega : i + 1 ≤ stkSlots n)
      rw [stateSlot_assemble _ _ _ _ _ _ hi, stateStkFlat_def, sliceBits_sliceBits _ hle,
        stateSlot_def, slotOff_def]
    cases hc4_eq : stDFS.case4 with
    | some c =>
      rw [hc4_eq] at hc4
      rcases hc4 with ⟨hc4_act, hXY_le, hmask_le, hS, hL, hX1, hY1, hY2, hM⟩
      have hK_eq : ((List.range n).filter fun a ↦ (stateC4X1 stBits n).getD a false).length +
          ((List.range n).filter fun a ↦ (stateC4Y2 stBits n).getD a false).length =
          c.X₁.card + c.Y₂.card := by
        rw [hX1.card_eq, hY2.card_eq]
      have hlt_iff : (!(stateC4Mask stBits n).getD (c.X₁.card + c.Y₂.card) false) = true ↔
          c.mask < 2 ^ (c.X₁.card + c.Y₂.card) :=
        maskBits_lt_two_pow_iff hXY_le hmask_le hM
      simp only [hc4_act, ↓reduceIte, hK_eq]
      by_cases hlt : c.mask < 2 ^ (c.X₁.card + c.Y₂.card)
      · have hbit_t := hlt_iff.mpr hlt
        simp only [hlt, ↓reduceIte, hbit_t]
        have hpad_eq := padTwoListBits_eq c hadj hS hL hX1 hY1 hY2 hM hXY_le
        have hmadj_eq := maskAdjBits_eq hadj hS
        rw [hmadj_eq, hpad_eq]
        by_cases hdec : decideAtMostTwoListBits 3
            (encodeFinGraph ⟨n, maskGraph G c.S⟩,
              encodeFinListBits (padTwoList c.S (assignOfMask G c))) = true
        · simp only [hdec, ↓reduceIte]
          refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_pres _ _ _ _ _, hstk_len,
            fun i hi ↦ ?_, by simp, by simp⟩
          rw [hslot_pres _ _ _ _ hi]; exact hslots i hi
        · have hdec_f : decideAtMostTwoListBits 3
              (encodeFinGraph ⟨n, maskGraph G c.S⟩,
                encodeFinListBits (padTwoList c.S (assignOfMask G c))) = false :=
            Bool.eq_false_iff.mpr hdec
          simp only [hdec_f, Bool.false_eq_true, ↓reduceIte]
          have hc4_slices := stateC4_slices_assemble false false true (stateAdj stBits n)
            (stateStkFlat stBits n) (stateC4S stBits n) (stateC4L stBits n) (stateC4X1 stBits n)
            (stateC4Y1 stBits n) (stateC4Y2 stBits n) (incMaskBits (stateC4Mask stBits n)) n
          dsimp only at hc4_slices
          have hinc_lt : c.mask + 1 < 2 ^ (n + 1) := by
            have hp : 2 ^ (c.X₁.card + c.Y₂.card) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hXY_le
            have hp2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
            omega
          have hM_inc := hM.inc hinc_lt
          refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_pres _ _ _ _ _, hstk_len,
            fun i hi ↦ ?_, ?_, by simp⟩
          · rw [hslot_pres _ _ _ _ hi]; exact hslots i hi
          · refine ⟨by simp, hXY_le, hlt, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hc4_slices.1, sliceBits_zero_of_length_eq hS.length_eq]; exact hS
            · rw [hc4_slices.2.1, sliceBits_zero_of_length_eq hL.length_eq]; exact hL
            · rw [hc4_slices.2.2.1, sliceBits_zero_of_length_eq hX1.length_eq]; exact hX1
            · rw [hc4_slices.2.2.2.1, sliceBits_zero_of_length_eq hY1.length_eq]; exact hY1
            · rw [hc4_slices.2.2.2.2.1, sliceBits_zero_of_length_eq hY2.length_eq]; exact hY2
            · rw [hc4_slices.2.2.2.2.2, sliceBits_zero_of_length_eq hM_inc.length_eq]; exact hM_inc
      · have hbit_f : (!(stateC4Mask stBits n).getD (c.X₁.card + c.Y₂.card) false) = false :=
          Bool.eq_false_iff.mpr (mt hlt_iff.mp hlt)
        simp only [hlt, ↓reduceIte, hbit_f, Bool.false_eq_true]
        refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_pres _ _ _ _ _, hstk_len,
          fun i hi ↦ ?_, by simp, by simp⟩
        rw [hslot_pres _ _ _ _ hi]; exact hslots i hi
    | none =>
      rw [hc4_eq] at hc4
      simp only [hc4, Bool.false_eq_true, ↓reduceIte]
      have h0_pos : 0 < stkSlots n := by rw [stkSlots_def]; omega
      have hfr0 := hslots 0 h0_pos
      cases hstk_eq : stDFS.stack with
      | nil =>
        rw [hstk_eq] at hfr0
        have hfr0_0 : (stateSlot stBits n 0).getD 0 false = false := hfr0.getD_zero_none
        simp only [hfr0_0, Bool.not_false, ↓reduceIte]
        refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_pres _ _ _ _ _, by simp,
          fun i hi ↦ ?_, by simp, by simp⟩
        rw [stateSlot_assemble _ _ _ _ _ _ hi, sliceBits_replicate_false]
        exact frameBitsRel_none_emptyFrameBits n
      | cons hd rest =>
        rcases hd with ⟨S, L⟩
        rw [hstk_eq] at hfr0
        have hfr0_0 : (stateSlot stBits n 0).getD 0 false = true := hfr0.getD_zero_some
        have hany_iff : ((List.range n).any fun v ↦ frameS (stateSlot stBits n 0) v) = false ↔
            S = ∅ := by
          rw [Bool.eq_false_iff, Finset.eq_empty_iff_forall_notMem]
          simp only [ne_eq, List.any_eq_true, List.mem_range, not_exists, not_and]
          constructor
          · intro h v hv
            have h1 := h v.1 v.2
            rw [hfr0.frameS_eq v, decide_eq_true hv] at h1
            exact h1 rfl
          · intro h v hv hS
            exact h ⟨v, hv⟩ (by simpa [hfr0.frameS_eq ⟨v, hv⟩] using hS)
        by_cases hEmpty : S = ∅
        · have hany_f := hany_iff.mpr hEmpty
          simp only [hEmpty, ↓reduceIte, hfr0_0, Bool.not_true, Bool.false_eq_true, hany_f,
            Bool.not_false]
          refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_pres _ _ _ _ _, by simp,
            fun i hi ↦ ?_, by simp, by simp⟩
          rw [stateSlot_assemble _ _ _ _ _ _ hi, sliceBits_replicate_false]
          exact frameBitsRel_none_emptyFrameBits n
        · have hany_t : ((List.range n).any fun v ↦ frameS (stateSlot stBits n 0) v) = true :=
            Bool.eq_true_of_not_eq_false (mt hany_iff.mp hEmpty)
          simp only [hEmpty, ↓reduceIte, hfr0_0, Bool.not_true, Bool.false_eq_true, hany_t]
          have hpick := pickBranchBits_spec hadj hfr0
          let restTail := sliceBits stBits (slotOff n 1) ((stkSlots n - 1) * frameLen n) ++
            emptyFrameBits n
          have hrestTail_len : restTail.length = stkSlots n * frameLen n := by
            simp only [restTail, List.length_append, length_sliceBits, length_emptyFrameBits]
            rw [stkSlots_def]
            have hsub1 : 3 * n + 6 - 1 = 3 * n + 5 := by omega
            rw [hsub1]
            ring
          have hrestTail_slot : ∀ j < stkSlots n,
              FrameBitsRel rest[j]? (sliceBits restTail (j * frameLen n) (frameLen n)) := by
            intro j hj
            rcases Nat.lt_or_eq_of_le (show j ≤ stkSlots n - 1 by omega) with hj1 | hj1
            · have hslot_eq : sliceBits restTail (j * frameLen n) (frameLen n) =
                  stateSlot stBits n (j + 1) := by
                have hle_j : j * frameLen n + frameLen n ≤ (stkSlots n - 1) * frameLen n := by
                  simpa [Nat.succ_mul] using
                    Nat.mul_le_mul_right (frameLen n) (by omega : j + 1 ≤ stkSlots n - 1)
                rw [sliceBits_append_left (by rw [length_sliceBits]; exact hle_j),
                  sliceBits_sliceBits _ hle_j, stateSlot_def, slotOff_def]
                rw [slotOff_def, show stkOff n + 1 * frameLen n + j * frameLen n =
                  stkOff n + (j + 1) * frameLen n by ring]
              rw [hslot_eq]
              have hj1_lt : j + 1 < stkSlots n := by omega
              have h_sl := hslots (j + 1) hj1_lt
              rwa [hstk_eq] at h_sl
            · have hj_last : j = stkSlots n - 1 := by omega
              rw [hj_last, sliceBits_append_right (by simp), length_sliceBits, Nat.sub_self,
                sliceBits_zero_of_length_eq (length_emptyFrameBits n)]
              have hrest_lt : rest.length < stkSlots n := by
                rw [hstk_eq, List.length_cons] at hstk_len; omega
              have hnone : rest[stkSlots n - 1]? = none := List.getElem?_eq_none (by omega)
              rw [hnone]
              exact frameBitsRel_none_emptyFrameBits n
          cases hpv : pickBranchVertex G S L with
          | some v =>
            rw [hpv] at hpick
            dsimp only at hpick
            simp only [hpick, v.2, ↓reduceIte]
            have hstk_new_le : (postBranchChildren G S L v ++ rest).length ≤ stkSlots n := by
              have hb := ((solverInvariant_def G S₀ L₀ (solverStep G stDFS)).mp hinv_next).1
              rw [solverStep_def, hdn, hc4_eq, hstk_eq] at hb
              simp only [hEmpty, ↓reduceIte, hpv] at hb
              rcases hb with ⟨k', hsb⟩
              exact hsb.length_le.trans (by rw [stkSlots_def])
            let opt : Fin 3 → Option (Finset (Fin n) × (Fin n → Finset (Fin 3))) :=
              fun d ↦ postSimplifyFin G (S.erase v) (colorUpdate G v d L)
            let c : Fin 3 → List Bool :=
              fun d ↦ branchChildBits (stateAdj stBits n) (stateSlot stBits n 0) n v.1 d.1
            have hc_rel : ∀ d : Fin 3, FrameBitsRel (opt d) (c d) := fun d ↦
              branchChildBits_spec hadj hfr0 v d
            have hbf := branchFrames_flat_spec opt c hc_rel ([0, 1, 2] : List (Fin 3))
            rcases hbf with ⟨hflat_len, hflat_slot⟩
            have hch_eq : (([0, 1, 2] : List (Fin 3)).filterMap opt) = postBranchChildren G S L v :=
              by rw [postBranchChildren_def]
            let p0 := if (c 0).getD 0 false then sliceBits (c 0) 0 (frameLen n) else []
            let p1 := if (c 1).getD 0 false then sliceBits (c 1) 0 (frameLen n) else []
            let p2 := if (c 2).getD 0 false then sliceBits (c 2) 0 (frameLen n) else []
            have hp_eq : p0 ++ p1 ++ p2 = (([0, 1, 2] : List (Fin 3)).map fun d ↦
                if (c d).getD 0 false then sliceBits (c d) 0 (frameLen n) else []).flatten := by
              simp only [p0, p1, p2, List.map_cons, List.map_nil, List.flatten_cons,
                List.flatten_nil, List.append_nil, List.append_assoc]
            rw [hch_eq, ← hp_eq] at hflat_len hflat_slot
            refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_pres _ _ _ _ _, hstk_new_le,
              fun i hi ↦ ?_, by simp, by simp⟩
            have hi_slot : i * frameLen n + frameLen n ≤ stkSlots n * frameLen n := by
              simpa [Nat.succ_mul] using
                Nat.mul_le_mul_right (frameLen n) (by omega : i + 1 ≤ stkSlots n)
            rw [stateSlot_assemble _ _ _ _ _ _ hi, sliceBits_sliceBits _ hi_slot, Nat.zero_add]
            change FrameBitsRel (postBranchChildren G S L v ++ rest)[i]?
              (sliceBits ((p0 ++ p1 ++ p2) ++ restTail) (i * frameLen n) (frameLen n))
            by_cases hi_ch : i < (postBranchChildren G S L v).length
            · have hi_le : i * frameLen n + frameLen n ≤ (p0 ++ p1 ++ p2).length := by
                rw [hflat_len]
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right (frameLen n)
                  (by omega : i + 1 ≤ (postBranchChildren G S L v).length)
              rw [sliceBits_append_left hi_le, List.getElem?_append_left hi_ch,
                List.getElem?_eq_getElem hi_ch]
              exact hflat_slot i hi_ch
            · have hi_ge : (postBranchChildren G S L v).length ≤ i := Nat.le_of_not_lt hi_ch
              have hp_le : (p0 ++ p1 ++ p2).length ≤ i * frameLen n := by
                rw [hflat_len]; exact Nat.mul_le_mul_right _ hi_ge
              rw [sliceBits_append_right hp_le, hflat_len,
                show i * frameLen n - (postBranchChildren G S L v).length * frameLen n =
                  (i - (postBranchChildren G S L v).length) * frameLen n by
                  rw [Nat.mul_sub_right_distrib],
                List.getElem?_append_right hi_ge]
              exact hrestTail_slot (i - (postBranchChildren G S L v).length) (by omega)
          | none =>
            rw [hpv] at hpick
            dsimp only at hpick
            simp only [hpick, lt_self_iff_false, ↓reduceIte]
            have hrest_le : rest.length ≤ stkSlots n := by
              rw [hstk_eq, List.length_cons] at hstk_len; omega
            have hS_fr0 : SetBitsRel S (sliceBits (stateSlot stBits n 0) 1 n) := by
              refine SetBitsRel.of_spec (length_sliceBits _ _ _) fun x ↦ ?_
              simp only [getD_sliceBits, x.2, ↓reduceIte, ← frameS_def]
              exact hfr0.frameS_eq x
            have hL_fr0 : ListBitsRel L (sliceBits (stateSlot stBits n 0) (1 + n) (3 * n)) := by
              refine ListBitsRel.of_spec (length_sliceBits _ _ _) fun x c ↦ ?_
              simp only [getD_sliceBits, show x.1 * 3 + c.1 < 3 * n by omega, ↓reduceIte]
              have hfrL := hfr0.frameL_eq x c
              rw [frameL_def] at hfrL
              rw [show 1 + n + (x.1 * 3 + c.1) = 1 + n + x.1 * 3 + c.1 by omega]
              exact hfrL
            have hX1 : SetBitsRel (case4PartitionFin G S L).1
                (greedyExtendBits (stateAdj stBits n) (stateSlot stBits n 0) n) := by
              rw [case4PartitionFin_def]
              exact greedyExtendBits_spec hadj hfr0
            have hY1 := case4Y1Bits_spec hadj hfr0 hX1
            have hY2 := case4Y2Bits_spec G hfr0 hY1
            have h4 : HasCase4Condition G S L := by
              have hinv_head := ((solverInvariant_def G S₀ L₀ stDFS).mp hInv).2.1 (S, L)
                (by rw [hstk_eq]; exact List.mem_cons_self)
              exact hasCase4Condition_of_pickBranchVertex_none hinv_head.1 hinv_head.2.2 hpv
            have hpart := case4PartitionFin_spec h4
            have hdisj : Disjoint (case4PartitionFin G S L).1 (case4PartitionFin G S L).2.2.2 :=
              (disjoint_subListSizeFinset (S := S) (L := L) (by decide)).mono hpart.1
                (hpart.2.2.2.1 ▸ Finset.sdiff_subset)
            have hXY_le : (case4PartitionFin G S L).1.card +
                (case4PartitionFin G S L).2.2.2.card ≤ n := by
              rw [← Finset.card_union_of_disjoint hdisj]
              simpa using Finset.card_le_univ
                ((case4PartitionFin G S L).1 ∪ (case4PartitionFin G S L).2.2.2)
            have hc4_slices := stateC4_slices_assemble false false true (stateAdj stBits n) restTail
              (sliceBits (stateSlot stBits n 0) 1 n)
              (sliceBits (stateSlot stBits n 0) (1 + n) (3 * n))
              (greedyExtendBits (stateAdj stBits n) (stateSlot stBits n 0) n)
              (case4Y1Bits (stateAdj stBits n) (stateSlot stBits n 0)
                (greedyExtendBits (stateAdj stBits n) (stateSlot stBits n 0) n) n)
              (case4Y2Bits (stateSlot stBits n 0)
                (case4Y1Bits (stateAdj stBits n) (stateSlot stBits n 0)
                  (greedyExtendBits (stateAdj stBits n) (stateSlot stBits n 0) n) n) n)
              (List.replicate (n + 1) false) n
            dsimp only at hc4_slices
            have hM0 := MaskBitsRel.zero n
            refine ⟨length_assembleStateBits _ _ _ _ _ _ _, hadj_pres _ _ _ _ _, hrest_le,
              fun i hi ↦ ?_, ?_, by simp⟩
            · rw [stateSlot_assemble _ _ _ _ _ _ hi]
              exact hrestTail_slot i hi
            · refine ⟨by simp, hXY_le, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hc4_slices.1, sliceBits_zero_of_length_eq hS_fr0.length_eq]; exact hS_fr0
              · rw [hc4_slices.2.1, sliceBits_zero_of_length_eq hL_fr0.length_eq]; exact hL_fr0
              · rw [hc4_slices.2.2.1, sliceBits_zero_of_length_eq hX1.length_eq]; exact hX1
              · rw [hc4_slices.2.2.2.1, sliceBits_zero_of_length_eq hY1.length_eq]; exact hY1
              · rw [hc4_slices.2.2.2.2.1, sliceBits_zero_of_length_eq hY2.length_eq]; exact hY2
              · rw [hc4_slices.2.2.2.2.2, sliceBits_zero_of_length_eq hM0.length_eq]; exact hM0

/-- Full iterated bit-array execution theorem: after any `T ≥ ⌊250 * br^{subScaledMeasure}⌋ + 2`,
the bit-array solver halts with `stateDone = true` and `stateAns = true ↔ G.HasListColoring L`.
-/
theorem solverRunBits_rel {n : ℕ} {G : SimpleGraph (Fin n)} {L : Fin n → Finset (Fin 3)}
    (hInv : HasRelaxedLowDegreeCondition G L) {T : ℕ}
    (hT : Nat.floor (250 * branchingRoot ^ subScaledMeasure Finset.univ L) + 2 ≤ T) :
    let stT := (solverStepBits)^[T]
      (solverInitBits (encodeFinGraph ⟨n, G⟩, encodeFinListBits L))
    stateDone stT = true ∧ (stateAns stT = true ↔ G.HasListColoring L) := by
  have hsubInv : HasSubgraphRelaxedCondition G Finset.univ L :=
    (hasSubgraphRelaxedCondition_univ_iff (G := G) (L := L)).mpr hInv
  have hrel0 := solverInitBits_rel G L
  have hinv0 := (solverInit_invariant (G := G) hsubInv).1
  have hiter : ∀ t, SolverInvariant G Finset.univ L
      ((solverStep G)^[t] (solverInit G Finset.univ L)) ∧
      StateRel G ((solverStep G)^[t] (solverInit G Finset.univ L))
        ((solverStepBits)^[t] (solverInitBits (encodeFinGraph ⟨n, G⟩, encodeFinListBits L))) := by
    intro t
    induction t with
    | zero => exact ⟨hinv0, hrel0⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(solverStep_invariant_and_drop ih.1).1, solverStepBits_rel ih.1 ih.2⟩
  obtain ⟨_, ans, hdone_eq, hcol⟩ := solverRun_done_of_ge hsubInv hT
  have hrelT := (hiter T).2
  have hdoneT := hrelT.2.2.2.2.2
  rw [hdone_eq] at hdoneT
  refine ⟨hdoneT.1, ?_⟩
  rw [hdoneT.2]
  exact hcol.trans (hasSubgraphListColoring_univ_iff (G := G) (L := L))

end SolverBitsTransition

/-! ### 3. Bit-Level Maximum-Degree Neighbor Fixing and Input Validators -/

section InputReductionAndValidation

/-- Induced degree of vertex `v` in an adjacency bit-matrix `adj` of size `n * n`. -/
def degBits (adj : List Bool) (n v : ℕ) : ℕ :=
  ((List.range n).filter fun w ↦ adj.getD (v * n + w) false).length

lemma degBits_def (adj : List Bool) (n v : ℕ) :
    degBits adj n v = ((List.range n).filter fun w ↦ adj.getD (v * n + w) false).length := by rfl

theorem degBits_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) (v : Fin n) :
    degBits adj n v.1 = Nat.card (G.neighborSet v) := by
  classical
  have hmap : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  dsimp only [degBits]
  rw [← hmap, List.filter_map, List.length_map]
  have hcongr : (List.finRange n).filter ((fun w ↦ adj.getD (v.1 * n + w) false) ∘ Fin.val) =
      (List.finRange n).filter (fun w : Fin n ↦ decide (w ∈ G.neighborFinset v)) := by
    refine List.filter_congr fun w _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hadj.getD_eq v w]
    by_cases h : G.Adj v w
    · have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr h
      simp [decideAdj_eq_true.mpr h, hw]
    · have hw : w ∉ G.neighborFinset v := fun hm ↦ h ((mem_neighborFinset G v w).mp hm)
      have hf : decideAdj G v w = false :=
        Bool.eq_false_iff.mpr fun hd ↦ h (decideAdj_eq_true.mp hd)
      simp [hf, hw]
  rw [hcongr]
  have hnd : ((List.finRange n).filter fun w : Fin n ↦ decide (w ∈ G.neighborFinset v)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, natCard_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree]
  congr 1; ext w; simp

/-- Least-index maximum-degree vertex in an adjacency matrix `adj` of order `n`. -/
def maxDegVertexBits (adj : List Bool) (n : ℕ) : ℕ :=
  firstIdx n fun v ↦ (List.range n).all fun w ↦ decide (degBits adj n w ≤ degBits adj n v)

lemma maxDegVertexBits_def (adj : List Bool) (n : ℕ) :
    maxDegVertexBits adj n = firstIdx n fun v ↦
      (List.range n).all fun w ↦ decide (degBits adj n w ≤ degBits adj n v) := by
  rfl

theorem maxDegVertexBits_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) :
    ∃ v₀ : Fin n, maxDegVertexBits adj n = v₀.1 ∧
      ∀ w : Fin n, Nat.card (G.neighborSet w) ≤ Nat.card (G.neighborSet v₀) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨vMax, _, hvMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun v ↦ Nat.card (G.neighborSet v)) hne
  let P : ℕ → Bool := fun v ↦
    (List.range n).all fun w ↦ decide (degBits adj n w ≤ degBits adj n v)
  have hPvMax : P vMax.1 = true := by
    simp only [P, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro w hw
    rw [degBits_eq hadj ⟨w, hw⟩, degBits_eq hadj vMax]
    exact hvMax ⟨w, hw⟩ (Finset.mem_univ _)
  have hlt : maxDegVertexBits adj n < n :=
    (firstIdx_lt_iff n P).mpr ⟨vMax.1, vMax.2, hPvMax⟩
  let v₀ : Fin n := ⟨maxDegVertexBits adj n, hlt⟩
  refine ⟨v₀, rfl, fun w ↦ ?_⟩
  have hP0 := P_firstIdx hlt
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hP0
  rw [← degBits_eq hadj w, ← degBits_eq hadj v₀]
  exact hP0 w.1 w.2

/-- Bit-encoded list assignment corresponding to `fixVertexList G v₀`. -/
def fixVertexListBits (adj : List Bool) (n v₀ : ℕ) : List Bool :=
  (List.range (3 * n)).map fun idx ↦
    let u := idx / 3
    let c := idx % 3
    if u = v₀ then decide (c = 0)
    else if adj.getD (v₀ * n + u) false then decide (c = 1 ∨ c = 2)
    else true

lemma fixVertexListBits_def (adj : List Bool) (n v₀ : ℕ) :
    fixVertexListBits adj n v₀ = (List.range (3 * n)).map fun idx ↦
      let u := idx / 3
      let c := idx % 3
      if u = v₀ then decide (c = 0)
      else if adj.getD (v₀ * n + u) false then decide (c = 1 ∨ c = 2)
      else true := by
  rfl

theorem fixVertexListBits_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) (v₀ : Fin n) :
    fixVertexListBits adj n v₀.1 = encodeFinListBits (fixVertexList G v₀) := by
  refine List.ext_getElem (by simp [fixVertexListBits, length_encodeFinListBits]; ring)
    fun idx h1 h2 ↦ ?_
  have hlt : idx < 3 * n := by simpa [fixVertexListBits] using h1
  let u : Fin n := ⟨idx / 3, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
  let c : Fin 3 := ⟨idx % 3, Nat.mod_lt idx (by decide)⟩
  have hidx_eq : u.1 * 3 + c.1 = idx := by dsimp only [u, c]; omega
  have hR := getD_encodeFinListBits (fixVertexList G v₀) u c
  rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hR
  rw [hR, ← Option.some_inj, ← List.getElem?_eq_getElem h1]
  dsimp only [fixVertexListBits]
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq]
  change (if u.1 = v₀.1 then decide (c.1 = 0) else
    if adj.getD (v₀.1 * n + u.1) false then decide (c.1 = 1 ∨ c.1 = 2) else true) = _
  rw [hadj.getD_eq v₀ u]
  have hdec0 : ∀ x : Fin 3, decide (x.1 = 0) = decide (x = (0 : Fin 3)) := by decide
  have hdec12 : ∀ x : Fin 3, decide (x.1 = 1 ∨ x.1 = 2) = decide (x = 1 ∨ x = 2) := by decide
  by_cases huv : u = v₀
  · rw [huv, fixVertexList_self]
    simp only [↓reduceIte, Finset.mem_singleton]
    exact hdec0 c
  · have huv_val : u.1 ≠ v₀.1 := fun h ↦ huv (Fin.ext h)
    classical
    by_cases hadj_vu : G.Adj v₀ u
    · simp only [huv_val, ↓reduceIte, decideAdj_eq_true.mpr hadj_vu,
        fixVertexList_of_adj hadj_vu, Finset.mem_insert, Finset.mem_singleton]
      exact hdec12 c
    · have hf : decideAdj G v₀ u = false :=
        Bool.eq_false_iff.mpr fun hd ↦ hadj_vu (decideAdj_eq_true.mp hd)
      simp only [huv_val, ↓reduceIte, hf, Bool.false_eq_true,
        fixVertexList_of_ne_of_not_adj huv hadj_vu, Finset.mem_univ, decide_true]

/-- Bit-level Corollary 2 reduction mapping `adj` to `(adj, fixVertexListBits ...)` at the
maximum-degree vertex. -/
def fixVertexMaxDegBits (adj : List Bool) : List Bool × List Bool :=
  let n := Nat.sqrt adj.length
  (adj, fixVertexListBits adj n (maxDegVertexBits adj n))

lemma fixVertexMaxDegBits_def (adj : List Bool) :
    fixVertexMaxDegBits adj =
      (let n := Nat.sqrt adj.length; (adj, fixVertexListBits adj n (maxDegVertexBits adj n))) := by
  rfl

theorem fixVertexMaxDegBits_spec {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∃ v₀ : Fin n,
      (∀ w : Fin n, Nat.card (G.neighborSet w) ≤ Nat.card (G.neighborSet v₀)) ∧
      fixVertexMaxDegBits (encodeFinGraph ⟨n, G⟩) =
        (encodeFinGraph ⟨n, G⟩, encodeFinListBits (fixVertexList G v₀)) := by
  have hadj := adjBitsRel_encodeFinGraph G
  have hsqrt : Nat.sqrt (encodeFinGraph ⟨n, G⟩).length = n := by
    rw [hadj.length_eq, Nat.sqrt_eq]
  obtain ⟨v₀, hv₀_eq, hv₀_max⟩ := maxDegVertexBits_spec hn hadj
  refine ⟨v₀, hv₀_max, ?_⟩
  rw [fixVertexMaxDegBits_def]
  dsimp only
  rw [hsqrt, hv₀_eq, fixVertexListBits_eq hadj v₀]

/-- Bit-level check verifying `adj` encodes an `n * n` adjacency matrix of minimum degree `≥ 6`.
-/
def checkMinDegGe6Bits (adj : List Bool) : Bool :=
  let n := Nat.sqrt adj.length
  decide (adj.length = n * n) &&
    (List.range n).all fun v ↦ decide (6 ≤ degBits adj n v)

lemma checkMinDegGe6Bits_def (adj : List Bool) :
    checkMinDegGe6Bits adj =
      (let n := Nat.sqrt adj.length
       decide (adj.length = n * n) &&
         (List.range n).all fun v ↦ decide (6 ≤ degBits adj n v)) := by rfl

theorem checkMinDegGe6Bits_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    checkMinDegGe6Bits (encodeFinGraph ⟨n, G⟩) = true ↔
      ∀ v : Fin n, 6 ≤ Nat.card (G.neighborSet v) := by
  have hadj := adjBitsRel_encodeFinGraph G
  have hsqrt : Nat.sqrt (encodeFinGraph ⟨n, G⟩).length = n := by
    rw [hadj.length_eq, Nat.sqrt_eq]
  rw [checkMinDegGe6Bits_def]
  dsimp only
  rw [hsqrt, hadj.length_eq, decide_eq_true rfl, Bool.true_and, List.all_eq_true]
  constructor
  · intro h v
    rw [← degBits_eq hadj v]
    exact decide_eq_true_eq.mp (h v.1 (List.mem_range.mpr v.2))
  · intro h v hv
    rw [decide_eq_true_eq, degBits_eq hadj ⟨v, List.mem_range.mp hv⟩]
    exact h ⟨v, List.mem_range.mp hv⟩

/-- Bit-level check verifying `HasLowDegreeListTwoCondition` for `(adj, lBits)`. -/
def checkLowDegList2Bits (adj lBits : List Bool) : Bool :=
  let n := Nat.sqrt adj.length
  decide (adj.length = n * n) && decide (lBits.length = 3 * n) &&
    (List.range n).all fun v ↦
      let deg := degBits adj n v
      let lv := ((List.range 3).filter fun c ↦ lBits.getD (v * 3 + c) false).length
      !(decide (deg ≤ 5) && decide (lv = 3)) ||
        decide (3 ≤ ((List.range n).filter fun w ↦
          adj.getD (v * n + w) false &&
            decide (((List.range 3).filter fun c ↦
              lBits.getD (w * 3 + c) false).length = 2)).length)

lemma checkLowDegList2Bits_def (adj lBits : List Bool) :
    checkLowDegList2Bits adj lBits =
      (let n := Nat.sqrt adj.length
       decide (adj.length = n * n) && decide (lBits.length = 3 * n) &&
         (List.range n).all fun v ↦
           let deg := degBits adj n v
           let lv := ((List.range 3).filter fun c ↦ lBits.getD (v * 3 + c) false).length
           !(decide (deg ≤ 5) && decide (lv = 3)) ||
             decide (3 ≤ ((List.range n).filter fun w ↦
               adj.getD (v * n + w) false &&
                 decide (((List.range 3).filter fun c ↦
                   lBits.getD (w * 3 + c) false).length = 2)).length)) := by
  rfl

theorem checkLowDegList2Bits_iff {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin 3)) :
    checkLowDegList2Bits (encodeFinGraph ⟨n, G⟩) (encodeFinListBits L) = true ↔
      HasLowDegreeListTwoCondition G L := by
  classical
  have hadj := adjBitsRel_encodeFinGraph G
  have hL := listBitsRel_encodeFinListBits L
  have hsqrt : Nat.sqrt (encodeFinGraph ⟨n, G⟩).length = n := by
    rw [hadj.length_eq, Nat.sqrt_eq]
  have hcard : ∀ u : Fin n,
      ((List.range 3).filter fun c ↦ (encodeFinListBits L).getD (u.1 * 3 + c) false).length =
        (L u).card := fun u ↦ by
    have hmap : (List.finRange 3).map Fin.val = List.range 3 :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [← hmap, List.filter_map, List.length_map]
    have hcongr : (List.finRange 3).filter
          ((fun c ↦ (encodeFinListBits L).getD (u.1 * 3 + c) false) ∘ Fin.val) =
        (List.finRange 3).filter fun c : Fin 3 ↦ decide (c ∈ L u) := by
      refine List.filter_congr fun c _ ↦ ?_
      dsimp only [Function.comp_apply]
      exact hL.getD_eq u c
    rw [hcongr]
    have hnd : ((List.finRange 3).filter fun c : Fin 3 ↦ decide (c ∈ L u)).Nodup :=
      (List.nodup_finRange 3).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext c; simp
  have hnbr2 : ∀ v : Fin n,
      ((List.range n).filter fun w ↦
        (encodeFinGraph ⟨n, G⟩).getD (v.1 * n + w) false &&
          decide (((List.range 3).filter fun c ↦
            (encodeFinListBits L).getD (w * 3 + c) false).length = 2)).length =
        (listSizeNeighbors G L 2 v).card := fun v ↦ by
    have hmap : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [← hmap, List.filter_map, List.length_map]
    have hcongr : (List.finRange n).filter
          ((fun w ↦ (encodeFinGraph ⟨n, G⟩).getD (v.1 * n + w) false &&
            decide (((List.range 3).filter fun c ↦
              (encodeFinListBits L).getD (w * 3 + c) false).length = 2)) ∘ Fin.val) =
        (List.finRange n).filter fun w : Fin n ↦ decide (w ∈ listSizeNeighbors G L 2 v) := by
      refine List.filter_congr fun w _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hadj.getD_eq v w, hcard w]
      by_cases h : G.Adj v w
      · have hw_iff : w ∈ listSizeNeighbors G L 2 v ↔ (L w).card = 2 := by
          rw [mem_listSizeNeighbors]; simp [h]
        by_cases h2 : (L w).card = 2
        · have hw : w ∈ listSizeNeighbors G L 2 v := hw_iff.mpr h2
          simp [decideAdj_eq_true.mpr h, h2, hw]
        · have hw : w ∉ listSizeNeighbors G L 2 v := fun hm ↦ h2 (hw_iff.mp hm)
          simp [decideAdj_eq_true.mpr h, h2, hw]
      · have hw : w ∉ listSizeNeighbors G L 2 v := fun hm ↦
          h (mem_listSizeNeighbors.mp hm).1
        have hf : decideAdj G v w = false :=
          Bool.eq_false_iff.mpr fun hd ↦ h (decideAdj_eq_true.mp hd)
        simp [hf, hw]
    rw [hcongr]
    have hnd : ((List.finRange n).filter fun w : Fin n ↦
        decide (w ∈ listSizeNeighbors G L 2 v)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext w; simp
  rw [checkLowDegList2Bits_def, hasLowDegreeListTwoCondition_iff]
  dsimp only
  rw [hsqrt, hadj.length_eq, hL.length_eq, show 3 * n = n * 3 from mul_comm 3 n,
    decide_eq_true rfl, decide_eq_true rfl, Bool.true_and, Bool.true_and, List.all_eq_true]
  constructor
  · intro h v hdeg hLv
    have hv := h v.1 (List.mem_range.mpr v.2)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
      decide_eq_false_iff_not, decide_eq_true_eq, degBits_eq hadj v, hcard v, hnbr2 v] at hv
    rcases hv with (hgt | hne) | hok
    · exact absurd hdeg hgt
    · exact absurd hLv hne
    · exact hok
  · intro h v hv
    let v' : Fin n := ⟨v, List.mem_range.mp hv⟩
    have hd := degBits_eq hadj v'
    have hc := hcard v'
    have hn2 := hnbr2 v'
    dsimp only [v'] at hd hc hn2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
      decide_eq_false_iff_not, decide_eq_true_eq]
    rw [hd, hc, hn2]
    by_cases hdeg : Nat.card (G.neighborSet v') ≤ 5
    · by_cases hLv : (L v').card = 3
      · exact Or.inr (h v' hdeg hLv)
      · exact Or.inl (Or.inr hLv)
    · exact Or.inl (Or.inl hdeg)

end InputReductionAndValidation

end Papers.arxiv_2104_06547
