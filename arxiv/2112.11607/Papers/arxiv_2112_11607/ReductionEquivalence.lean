module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.ReductionBase

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Section 3 (core): Functional Reductions and Turing-to-Many-One Equivalence

This module proves **Lemma 5 (`lem:reduction-equivalence`)** of David Eppstein, *The Complexity of
Iterated Reversible Computation* (`arXiv:2112.11607`): any polynomial-time functional Turing
reduction to iterating a polynomial-time bijection (or invertible bijection) `g` can be converted
into a polynomial-time functional many-one reduction to iterating a polynomial-time bijection
(respectively, invertible bijection) `h`.
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeMachine Cslib.Turing

section ReductionEquivalenceCore
private theorem length_simBodyStep {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (g : List Bool → List Bool)
    (cf c d L : ℕ) {w : List Bool} (hw : w.length = simTotalLen cf c d L) :
    (simBodyStep machine g cf c d L w).length = w.length := by
  simp only [simBodyStep_def]
  set T := simClock c d L
  set W := simSlotW cf c d L
  have htot : w.length = 2 * (T + 1) + (T + 1) * (W + 1) + T * (T + 1) := by
    simpa [simTotalLen_def, T, W] using hw
  split_ifs with hj hq ht0 htq htnq ht0'
  · have h1 : simOrcOff T W (ofBits ((w.drop simC1Off).take (T + 1))) + (T + 1) ≤ w.length := by
      simp only [simOrcOff_def]
      have hmul : (ofBits ((w.drop simC1Off).take (T + 1)) + 1) * (T + 1) ≤ T * (T + 1) :=
        Nat.mul_le_mul_right _ hj
      have hadd : ofBits ((w.drop simC1Off).take (T + 1)) * (T + 1) + (T + 1) =
          (ofBits ((w.drop simC1Off).take (T + 1)) + 1) * (T + 1) := by ring
      omega
    rw [length_spliceSlice (by
      rw [length_xorBits (by rw [length_padSentinel, List.length_take_of_le (by simp; omega)]),
        List.length_take_of_le (by simp; omega)]; exact h1)]
  · have h1 : simOrcOff T W (ofBits ((w.drop simC1Off).take (T + 1))) + (T + 1) ≤ w.length := by
      simp only [simOrcOff_def]
      have hmul : (ofBits ((w.drop simC1Off).take (T + 1)) + 1) * (T + 1) ≤ T * (T + 1) :=
        Nat.mul_le_mul_right _ hj
      have hadd : ofBits ((w.drop simC1Off).take (T + 1)) * (T + 1) + (T + 1) =
          (ofBits ((w.drop simC1Off).take (T + 1)) + 1) * (T + 1) := by ring
      omega
    rw [length_spliceSlice (by rw [length_liftPadSentinel,
      List.length_take_of_le (by simp; omega)]; exact h1)]
  · have h1 : simSlotOff T W (ofBits ((w.drop simC1Off).take (T + 1)) + 1) + (W + 1) ≤
      w.length := by
      simp only [simSlotOff_def]
      have hmul : (ofBits ((w.drop simC1Off).take (T + 1)) + 2) * (W + 1) ≤ (T + 1) * (W + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hadd : (ofBits ((w.drop simC1Off).take (T + 1)) + 1) * (W + 1) + (W + 1) =
          (ofBits ((w.drop simC1Off).take (T + 1)) + 2) * (W + 1) := by ring
      omega
    rw [length_spliceSlice (by
      rw [length_xorBits (by rw [length_padSentinel, List.length_take_of_le (by simp; omega)]),
        List.length_take_of_le (by simp; omega)]; exact h1)]
  · rfl
  · have h1 : simSlotOff T W (ofBits ((w.drop simC1Off).take (T + 1)) + 1) + (W + 1) ≤
      w.length := by
      simp only [simSlotOff_def]
      have hmul : (ofBits ((w.drop simC1Off).take (T + 1)) + 2) * (W + 1) ≤ (T + 1) * (W + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hadd : (ofBits ((w.drop simC1Off).take (T + 1)) + 1) * (W + 1) + (W + 1) =
          (ofBits ((w.drop simC1Off).take (T + 1)) + 2) * (W + 1) := by ring
      omega
    rw [length_spliceSlice (by
      rw [length_xorBits (by rw [length_padSentinel, List.length_take_of_le (by simp; omega)]),
        List.length_take_of_le (by simp; omega)]; exact h1)]
  · rfl
  · rfl

private theorem length_simClockStep {T : ℕ} {w : List Bool} (hw : 2 * (T + 1) ≤ w.length) :
    (simClockStep T w).length = w.length := by
  simp only [simClockStep_def]
  have hc1 : ((w.drop simC1Off).take (T + 1)).length = T + 1 := by simp [simC1Off_def]; omega
  have hc2 : ((w.drop (simC2Off T)).take (T + 1)).length = T + 1 := by simp [simC2Off_def]; omega
  have hl1 : (if (incBits ((w.drop (simC2Off T)).take (T + 1))).any id then
      (w.drop simC1Off).take (T + 1) else incBits ((w.drop simC1Off).take (T + 1))).length =
        T + 1 := by
    split_ifs <;> simp [hc1]
  have hmid : (spliceSlice w simC1Off _).length = w.length :=
    length_spliceSlice (by rw [hl1]; simp [simC1Off_def]; omega)
  rw [length_spliceSlice (by rw [length_incBits, hc2, hmid]; simp [simC2Off_def]; omega), hmid]

private theorem length_simClockInv {T : ℕ} {w : List Bool} (hw : 2 * (T + 1) ≤ w.length) :
    (simClockInv T w).length = w.length := by
  simp only [simClockInv_def]
  have hc1 : ((w.drop simC1Off).take (T + 1)).length = T + 1 := by simp [simC1Off_def]; omega
  have hc2 : ((w.drop (simC2Off T)).take (T + 1)).length = T + 1 := by simp [simC2Off_def]; omega
  have hl1 : (if ((w.drop (simC2Off T)).take (T + 1)).any id then
      (w.drop simC1Off).take (T + 1) else decBits ((w.drop simC1Off).take (T + 1))).length =
        T + 1 := by
    split_ifs <;> simp [hc1]
  have hmid : (spliceSlice w simC1Off _).length = w.length :=
    length_spliceSlice (by rw [hl1]; simp [simC1Off_def]; omega)
  rw [length_spliceSlice (by rw [length_decBits, hc2, hmid]; simp [simC2Off_def]; omega), hmid]

private theorem spliceSlice_clock_back {T : ℕ} {w c1' c2' : List Bool}
    (hw : 2 * (T + 1) ≤ w.length) (hc1' : c1'.length = T + 1) (hc2' : c2'.length = T + 1) :
    let c1 := (w.drop simC1Off).take (T + 1)
    let c2 := (w.drop (simC2Off T)).take (T + 1)
    let w2 := spliceSlice (spliceSlice w simC1Off c1') (simC2Off T) c2'
    spliceSlice (spliceSlice w2 simC1Off c1) (simC2Off T) c2 = w := by
  intro c1 c2 w2
  have hc1 : c1.length = T + 1 := by simp [c1, simC1Off_def]; omega
  have hc2 : c2.length = T + 1 := by simp [c2, simC2Off_def]; omega
  set w1 := spliceSlice w simC1Off c1'
  have hw1 : w1.length = w.length := length_spliceSlice (by rw [hc1']; simp [simC1Off_def]; omega)
  have hw2 : w2.length = w.length := by
    rw [length_spliceSlice (by rw [hw1, hc2']; simp [simC2Off_def]; omega), hw1]
  have h1 : (spliceSlice w2 simC1Off c1).length = w.length := by
    rw [length_spliceSlice (by rw [hw2, hc1]; simp [simC1Off_def]; omega), hw2]
  set lhs := spliceSlice (spliceSlice w2 simC1Off c1) (simC2Off T) c2
  have hlhs_len : lhs.length = w.length := by
    rw [length_spliceSlice (by rw [h1, hc2]; simp [simC2Off_def]; omega), h1]
  refine List.ext_getElem hlhs_len fun i hi₁ hi₂ => ?_
  by_cases hi1 : i < T + 1
  · have hslice : (lhs.drop simC1Off).take (T + 1) = c1 := by
      rw [slice_spliceSlice_disjoint_left (by simp [simC1Off_def, simC2Off_def])
        (by rw [h1, hc2]; simp [simC2Off_def]; omega)]
      simpa [hc1] using slice_spliceSlice_eq (w := w2) (seg := c1) (off := simC1Off)
        (by rw [hw2, hc1]; simp [simC1Off_def]; omega)
    have h := congrArg (fun l => l[i]?) hslice
    rw [List.getElem?_take_of_lt hi1, List.getElem?_drop,
      show simC1Off + i = i by simp [simC1Off_def]] at h
    have hc1i : c1[i]? = w[i]? := by
      dsimp only [c1]
      rw [List.getElem?_take_of_lt hi1, List.getElem?_drop,
        show simC1Off + i = i by simp [simC1Off_def]]
    rw [hc1i, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at h
    exact Option.some.inj h
  · by_cases hi2 : i < 2 * (T + 1)
    · have hslice : (lhs.drop (simC2Off T)).take (T + 1) = c2 := by
        simpa [hc2] using slice_spliceSlice_eq (w := spliceSlice w2 simC1Off c1) (seg := c2)
          (off := simC2Off T) (by rw [h1, hc2]; simp [simC2Off_def]; omega)
      have hidx : i - (T + 1) < T + 1 := by omega
      have h := congrArg (fun l => l[i - (T + 1)]?) hslice
      rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
        show simC2Off T + (i - (T + 1)) = i by simp [simC2Off_def]; omega] at h
      have hc2i : c2[i - (T + 1)]? = w[i]? := by
        dsimp only [c2]
        rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
          show simC2Off T + (i - (T + 1)) = i by simp [simC2Off_def]; omega]
      rw [hc2i, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at h
      exact Option.some.inj h
    · have hslice := slice_spliceSlice_disjoint_right
        (w := spliceSlice w2 simC1Off c1) (seg := c2) (off := simC2Off T)
        (off' := i) (len' := 1) (by rw [hc2]; simp [simC2Off_def]; omega)
        (by rw [h1, hc2]; simp [simC2Off_def]; omega)
      rw [slice_spliceSlice_disjoint_right (off := simC1Off) (off' := i) (len' := 1)
        (by rw [hc1]; simp [simC1Off_def]; omega) (by rw [hw2, hc1]; simp [simC1Off_def]; omega)]
        at hslice
      rw [slice_spliceSlice_disjoint_right (w := w1) (seg := c2') (off := simC2Off T)
        (off' := i) (len' := 1) (by rw [hc2']; simp [simC2Off_def]; omega)
        (by rw [hw1, hc2']; simp [simC2Off_def]; omega)] at hslice
      rw [slice_spliceSlice_disjoint_right (w := w) (seg := c1') (off := simC1Off)
        (off' := i) (len' := 1) (by rw [hc1']; simp [simC1Off_def]; omega)
        (by rw [hc1']; simp [simC1Off_def]; omega)] at hslice
      have h := congrArg (fun l => l[0]?) hslice
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at h
      exact Option.some.inj h

private theorem simClockInv_simClockStep {T : ℕ} {w : List Bool} (hw : 2 * (T + 1) ≤ w.length) :
    simClockInv T (simClockStep T w) = w := by
  simp only [simClockInv_def, simClockStep_def]
  set c1 := (w.drop simC1Off).take (T + 1)
  set c2 := (w.drop (simC2Off T)).take (T + 1)
  have hc1 : c1.length = T + 1 := by simp [c1, simC1Off_def]; omega
  have hc2 : c2.length = T + 1 := by simp [c2, simC2Off_def]; omega
  set c2' := incBits c2
  set c1' := if c2'.any id then c1 else incBits c1
  have hc2' : c2'.length = T + 1 := by simp [c2', hc2]
  have hc1' : c1'.length = T + 1 := by dsimp [c1']; split_ifs <;> simp [hc1]
  set w1 := spliceSlice w simC1Off c1'
  have hw1 : w1.length = w.length := length_spliceSlice (by rw [hc1']; simp [simC1Off_def]; omega)
  set w2 := spliceSlice w1 (simC2Off T) c2'
  have hget2 : (w2.drop (simC2Off T)).take (T + 1) = c2' := by
    simpa [hc2'] using slice_spliceSlice_eq (w := w1) (seg := c2') (off := simC2Off T)
      (by rw [hw1, hc2']; simp [simC2Off_def]; omega)
  have hget1 : (w2.drop simC1Off).take (T + 1) = c1' := by
    have hdisj : simC1Off + (T + 1) ≤ simC2Off T := by simp [simC1Off_def, simC2Off_def]
    rw [slice_spliceSlice_disjoint_left hdisj (by rw [hw1, hc2']; simp [simC2Off_def]; omega)]
    simpa [hc1'] using slice_spliceSlice_eq (w := w) (seg := c1') (off := simC1Off)
      (by rw [hc1']; simp [simC1Off_def]; omega)
  rw [hget2, hget1]
  have hback1 : (if c2'.any id then c1' else decBits c1') = c1 := by
    dsimp only [c1']; split_ifs with h <;> simp
  rw [hback1, decBits_incBits c2]
  exact spliceSlice_clock_back hw hc1' hc2'

private theorem simClockStep_simClockInv {T : ℕ} {w : List Bool} (hw : 2 * (T + 1) ≤ w.length) :
    simClockStep T (simClockInv T w) = w := by
  simp only [simClockStep_def, simClockInv_def]
  set c1 := (w.drop simC1Off).take (T + 1)
  set c2 := (w.drop (simC2Off T)).take (T + 1)
  have hc1 : c1.length = T + 1 := by simp [c1, simC1Off_def]; omega
  have hc2 : c2.length = T + 1 := by simp [c2, simC2Off_def]; omega
  set c1' := if c2.any id then c1 else decBits c1
  set c2' := decBits c2
  have hc2' : c2'.length = T + 1 := by simp [c2', hc2]
  have hc1' : c1'.length = T + 1 := by dsimp [c1']; split_ifs <;> simp [hc1]
  set w1 := spliceSlice w simC1Off c1'
  have hw1 : w1.length = w.length := length_spliceSlice (by rw [hc1']; simp [simC1Off_def]; omega)
  set w2 := spliceSlice w1 (simC2Off T) c2'
  have hget2 : (w2.drop (simC2Off T)).take (T + 1) = c2' := by
    simpa [hc2'] using slice_spliceSlice_eq (w := w1) (seg := c2') (off := simC2Off T)
      (by rw [hw1, hc2']; simp [simC2Off_def]; omega)
  have hget1 : (w2.drop simC1Off).take (T + 1) = c1' := by
    have hdisj : simC1Off + (T + 1) ≤ simC2Off T := by simp [simC1Off_def, simC2Off_def]
    rw [slice_spliceSlice_disjoint_left hdisj (by rw [hw1, hc2']; simp [simC2Off_def]; omega)]
    simpa [hc1'] using slice_spliceSlice_eq (w := w) (seg := c1') (off := simC1Off)
      (by rw [hc1']; simp [simC1Off_def]; omega)
  rw [hget2, hget1, incBits_decBits c2]
  have hback1 : (if c2.any id then c1' else incBits c1') = c1 := by
    dsimp only [c1']; split_ifs with h <;> simp
  rw [hback1]
  exact spliceSlice_clock_back hw hc1' hc2'

private theorem simBodyStep_inv {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {g ginv : List Bool → List Bool}
    (hg_len : ∀ x, (g x).length = x.length) (hinv : ∀ x, ginv (g x) = x)
    (cf c d L : ℕ) {w : List Bool} (hw : w.length = simTotalLen cf c d L) :
    simBodyStep machine ginv cf c d L (simBodyStep machine g cf c d L w) = w := by
  set T := simClock c d L
  set W := simSlotW cf c d L
  have htot : w.length = 2 * (T + 1) + (T + 1) * (W + 1) + T * (T + 1) := by
    simpa [simTotalLen_def, T, W] using hw
  set c1 := (w.drop simC1Off).take (T + 1)
  set c2 := (w.drop (simC2Off T)).take (T + 1)
  set j := ofBits c1
  set t := ofBits c2
  by_cases hj : j < T
  · set sOff := simSlotOff T W j
    set nextOff := simSlotOff T W (j + 1)
    set oOff := simOrcOff T W j
    have hsOff : sOff + (W + 1) ≤ nextOff := by
      simp only [sOff, nextOff, simSlotOff_def]
      have : j * (W + 1) + (W + 1) = (j + 1) * (W + 1) := by ring
      omega
    have hnextOff : nextOff + (W + 1) ≤ oOff := by
      simp only [nextOff, oOff, simSlotOff_def, simOrcOff_def]
      have h1 : (j + 2) * (W + 1) ≤ (T + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j + 1) * (W + 1) + (W + 1) = (j + 2) * (W + 1) := by ring
      omega
    have hoOff : oOff + (T + 1) ≤ w.length := by
      simp only [oOff, simOrcOff_def]
      have h1 : (j + 1) * (T + 1) ≤ T * (T + 1) := Nat.mul_le_mul_right _ hj
      have h2 : j * (T + 1) + (T + 1) = (j + 1) * (T + 1) := by ring
      omega
    have hnextOff_le : nextOff + (W + 1) ≤ w.length := by omega
    have hc_disj_s : simC2Off T + (T + 1) ≤ sOff := by
      simp only [simC2Off_def, sOff, simSlotOff_def]; omega
    have hc1_disj_s : simC1Off + (T + 1) ≤ sOff := by
      simp only [simC1Off_def, sOff, simSlotOff_def]; omega
    -- Helper: splicing at `off ≥ nextOff` preserves `c1`, `c2`, and `slotJ`!
    have hpres : ∀ {off : ℕ} {seg : List Bool}, nextOff ≤ off → off + seg.length ≤ w.length →
        let w' := spliceSlice w off seg
        (w'.drop simC1Off).take (T + 1) = c1 ∧
        (w'.drop (simC2Off T)).take (T + 1) = c2 ∧
        (w'.drop sOff).take (W + 1) = (w.drop sOff).take (W + 1) := by
      intro off seg hoff hle
      refine ⟨slice_spliceSlice_disjoint_left (by omega) hle,
        slice_spliceSlice_disjoint_left (by omega) hle,
        slice_spliceSlice_disjoint_left (by omega) hle⟩
    set slotJ := (w.drop sOff).take (W + 1)
    set cfg := decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit) (unpadSentinel slotJ)
    by_cases hq : (machine.pendingQuery cfg).isSome = true
    · set qp := decodeIterInput (machine.pendingRequest cfg)
      set nq := min qp.1 (2 ^ T - 1)
      by_cases ht0 : t = 0
      · -- XOR `orcJ` with `padSentinel T qp.2`
        set orcJ := (w.drop oOff).take (T + 1)
        have horcLen : orcJ.length = T + 1 := by simp [orcJ]; omega
        set mask := padSentinel T qp.2
        have hmaskLen : mask.length = T + 1 := length_padSentinel T qp.2
        set seg := xorBits orcJ mask
        have hsegLen : seg.length = T + 1 :=
          (length_xorBits (horcLen.trans hmaskLen.symm)).trans horcLen
        have hstep1 : simBodyStep machine g cf c d L w = spliceSlice w oOff seg := by
          simp only [simBodyStep_def, T, W, c1, c2, j, t, hj, ↓reduceIte, sOff, oOff, slotJ, cfg,
            hq,
            qp, ht0, orcJ, mask, seg]
        rw [hstep1]
        obtain ⟨h1, h2, h3⟩ := hpres (off := oOff) (seg := seg) (by omega) (by rw [hsegLen]; omega)
        have horc' : ((spliceSlice w oOff seg).drop oOff).take (T + 1) = seg := by
          simpa [hsegLen] using slice_spliceSlice_eq (w := w) (seg := seg) (off := oOff)
            (by rw [hsegLen]; omega)
        simp only [simBodyStep_def, T, W, h1, h2, j, t, hj, ↓reduceIte, sOff, oOff, h3, slotJ, cfg,
          hq,
          ht0, horc']
        rw [xorBits_xorBits_right (horcLen.trans hmaskLen.symm),
          spliceSlice_spliceSlice_same (hsegLen.trans horcLen.symm) (by rw [hsegLen]; omega)]
        exact spliceSlice_self hoOff
      · by_cases htq : t ≤ nq
        · -- `liftPadSentinel g` on `orcJ`
          set orcJ := (w.drop oOff).take (T + 1)
          have horcLen : orcJ.length = T + 1 := by simp [orcJ]; omega
          set seg := liftPadSentinel g orcJ
          have hsegLen : seg.length = T + 1 := by rw [length_liftPadSentinel, horcLen]
          have hstep1 : simBodyStep machine g cf c d L w = spliceSlice w oOff seg := by
            simp only [simBodyStep_def, T, W, c1, c2, j, t, hj, ↓reduceIte, sOff, oOff, slotJ, cfg,
              hq,
              qp, nq, ht0, htq, orcJ, seg]
          rw [hstep1]
          obtain ⟨h1, h2, h3⟩ := hpres (off := oOff) (seg := seg)
            (by omega) (by rw [hsegLen]; omega)
          have horc' : ((spliceSlice w oOff seg).drop oOff).take (T + 1) = seg := by
            simpa [hsegLen] using slice_spliceSlice_eq (w := w) (seg := seg) (off := oOff)
              (by rw [hsegLen]; omega)
          simp only [simBodyStep_def, T, W, h1, h2, j, t, hj, ↓reduceIte, sOff, oOff, h3, slotJ,
            cfg,
            hq, qp, nq, ht0, htq, horc']
          have hlinv : liftPadSentinel ginv seg = orcJ := by
            rw [liftPadSentinel_comp hg_len]
            have hfun : (fun x => ginv (g x)) = id := funext hinv
            rw [hfun, liftPadSentinel_id]
          rw [hlinv, spliceSlice_spliceSlice_same (hsegLen.trans horcLen.symm)
            (by rw [hsegLen]; omega)]
          exact spliceSlice_self hoOff
        · by_cases htnq : t = nq + 1
          · -- XOR `nextSlot` with `padSentinel W (encFiniteConfig (receiveWord (cfg, ans)))`
            set orcJ := (w.drop oOff).take (T + 1)
            set nextSlot := (w.drop nextOff).take (W + 1)
            have hnsLen : nextSlot.length = W + 1 := by simp [nextSlot]; omega
            set mask := padSentinel W (encFiniteConfig (machine.receiveWord (cfg,
              unpadSentinel orcJ)))
            have hmaskLen : mask.length = W + 1 := length_padSentinel W _
            set seg := xorBits nextSlot mask
            have hsegLen : seg.length = W + 1 :=
              (length_xorBits (hnsLen.trans hmaskLen.symm)).trans hnsLen
            have hstep1 : simBodyStep machine g cf c d L w = spliceSlice w nextOff seg := by
              simp only [simBodyStep_def, T, W, c1, c2, j, t, hj, ↓reduceIte, sOff, nextOff, oOff,
                slotJ, cfg, hq, qp, nq, htnq, Nat.succ_ne_zero, Nat.not_succ_le_self, orcJ,
                nextSlot, mask, seg]
            rw [hstep1]
            obtain ⟨h1, h2, h3⟩ := hpres (off := nextOff) (seg := seg) le_rfl
              (by rw [hsegLen]; omega)
            have horc' : ((spliceSlice w nextOff seg).drop oOff).take (T + 1) = orcJ :=
              slice_spliceSlice_disjoint_right (by rw [hsegLen]; omega) (by rw [hsegLen]; omega)
            have hns' : ((spliceSlice w nextOff seg).drop nextOff).take (W + 1) = seg := by
              simpa [hsegLen] using slice_spliceSlice_eq (w := w) (seg := seg) (off := nextOff)
                (by rw [hsegLen]; omega)
            simp only [simBodyStep_def, T, W, h1, h2, j, t, hj, ↓reduceIte, sOff, nextOff, oOff, h3,
              slotJ, cfg, hq, qp, nq, htnq, Nat.succ_ne_zero, Nat.not_succ_le_self, horc', hns']
            rw [xorBits_xorBits_right (hnsLen.trans hmaskLen.symm),
              spliceSlice_spliceSlice_same (hsegLen.trans hnsLen.symm) (by rw [hsegLen]; omega)]
            exact spliceSlice_self hnextOff_le
          · simp only [simBodyStep_def, T, W, c1, c2, j, t, hj, ↓reduceIte, sOff, slotJ, cfg, hq,
            qp,
              nq, ht0, htq, htnq]
    · have hqf : (machine.pendingQuery cfg).isSome = false := Bool.eq_false_iff.mpr hq
      by_cases ht0 : t = 0
      · set nextSlot := (w.drop nextOff).take (W + 1)
        have hnsLen : nextSlot.length = W + 1 := by simp [nextSlot]; omega
        set mask := padSentinel W (encFiniteConfig (machine.localStep cfg))
        have hmaskLen : mask.length = W + 1 := length_padSentinel W _
        set seg := xorBits nextSlot mask
        have hsegLen : seg.length = W + 1 :=
          (length_xorBits (hnsLen.trans hmaskLen.symm)).trans hnsLen
        have hstep1 : simBodyStep machine g cf c d L w = spliceSlice w nextOff seg := by
          simp only [simBodyStep_def, T, W, c1, c2, j, t, hj, ↓reduceIte, sOff, nextOff, slotJ, cfg,
            hqf, Bool.false_eq_true, ht0, nextSlot, mask, seg]
        rw [hstep1]
        obtain ⟨h1, h2, h3⟩ := hpres (off := nextOff) (seg := seg) le_rfl
          (by rw [hsegLen]; omega)
        have hns' : ((spliceSlice w nextOff seg).drop nextOff).take (W + 1) = seg := by
          simpa [hsegLen] using slice_spliceSlice_eq (w := w) (seg := seg) (off := nextOff)
            (by rw [hsegLen]; omega)
        simp only [simBodyStep_def, T, W, h1, h2, j, t, hj, ↓reduceIte, sOff, nextOff, h3, slotJ,
          cfg,
          hqf, Bool.false_eq_true, ht0, hns']
        rw [xorBits_xorBits_right (hnsLen.trans hmaskLen.symm),
          spliceSlice_spliceSlice_same (hsegLen.trans hnsLen.symm) (by rw [hsegLen]; omega)]
        exact spliceSlice_self hnextOff_le
      · simp only [simBodyStep_def, T, W, c1, c2, j, t, hj, ↓reduceIte, sOff, slotJ, cfg, hqf,
          Bool.false_eq_true, ht0]
  · simp only [simBodyStep_def, T, c1, j, hj, ↓reduceIte]

private theorem simStep_bijective {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {g ginv : List Bool → List Bool}
    (hg_len : ∀ x, (g x).length = x.length) (hginv_len : ∀ x, (ginv x).length = x.length)
    (hleft : ∀ x, ginv (g x) = x) (hright : ∀ x, g (ginv x) = x)
    (cf c d : ℕ) :
    (∀ w, (simStep machine g cf c d w).length = w.length) ∧
    (∀ w, simStepInv machine ginv cf c d (simStep machine g cf c d w) = w) ∧
    (∀ w, simStep machine g cf c d (simStepInv machine ginv cf c d w) = w) := by
  have hlen_fwd : ∀ w, (simStep machine g cf c d w).length = w.length := by
    intro w
    simp only [simStep_def]
    cases hr : recoverSimLen cf c d w.length with
    | none => rfl
    | some L =>
      have hw := (recoverSimLen_eq_some_iff cf c d w.length L).mp hr
      have h1 := length_simBodyStep machine g cf c d L hw.symm
      rw [length_simClockStep (by rw [h1, ← hw]; simp only [simTotalLen_def]; omega), h1]
  have hlen_bwd : ∀ w, (simStepInv machine ginv cf c d w).length = w.length := by
    intro w
    simp only [simStepInv_def]
    cases hr : recoverSimLen cf c d w.length with
    | none => rfl
    | some L =>
      have hw := (recoverSimLen_eq_some_iff cf c d w.length L).mp hr
      have h1 := length_simClockInv (T := simClock c d L) (w := w)
        (by rw [← hw]; simp only [simTotalLen_def]; omega)
      rw [length_simBodyStep machine ginv cf c d L (h1.trans hw.symm), h1]
  refine ⟨hlen_fwd, ?_, ?_⟩
  · intro w
    have hlw := hlen_fwd w
    simp only [simStepInv_def]
    rw [hlw]
    simp only [simStep_def]
    cases hr : recoverSimLen cf c d w.length with
    | none => rfl
    | some L =>
      dsimp only
      have hw := (recoverSimLen_eq_some_iff cf c d w.length L).mp hr
      have hb := length_simBodyStep machine g cf c d L hw.symm
      rw [simClockInv_simClockStep (by rw [hb, ← hw]; simp only [simTotalLen_def]; omega)]
      exact simBodyStep_inv machine hg_len hleft cf c d L hw.symm
  · intro w
    have hlw := hlen_bwd w
    simp only [simStep_def]
    rw [hlw]
    simp only [simStepInv_def]
    cases hr : recoverSimLen cf c d w.length with
    | none => rfl
    | some L =>
      dsimp only
      have hw := (recoverSimLen_eq_some_iff cf c d w.length L).mp hr
      have hc := length_simClockInv (T := simClock c d L) (w := w)
        (by rw [← hw]; simp only [simTotalLen_def]; omega)
      rw [simBodyStep_inv machine hginv_len hright cf c d L (hc.trans hw.symm)]
      exact simClockStep_simClockInv (by rw [← hw]; simp only [simTotalLen_def]; omega)

private theorem computableInPolyTime_simT1 (c d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => simClock c d p.1 + 1)
      (encPair encUnary encBits) encUnary :=
  ComputableInPolyTime.unary_add.comp
    (((computableInPolyTime_simClock c d).comp (.fst _ _)).prod
      (ComputableInPolyTime.const (encOut := encUnary) 1))

private theorem computableInPolyTime_simC1 (c d : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.2.drop simC1Off).take (simClock c d p.1 + 1))
      (encPair encUnary encBits) encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput (.snd _ _)
      (ComputableInPolyTime.const (encOut := encUnary) simC1Off)) (computableInPolyTime_simT1 c d)

private theorem computableInPolyTime_simC2 (c d : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (p.2.drop (simC2Off (simClock c d p.1))).take (simClock c d p.1 + 1))
      (encPair encUnary encBits) encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput (.snd _ _) (computableInPolyTime_simT1 c d))
    (computableInPolyTime_simT1 c d)

private theorem computableInPolyTime_simBodyStep {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) (cf c d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => simBodyStep machine g cf c d p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hT_lw : ComputableInPolyTime (fun p : ℕ × List Bool => simClock c d p.1)
      (encPair encUnary encBits) encUnary :=
    (computableInPolyTime_simClock c d).comp (.fst _ _)
  have hW_lw : ComputableInPolyTime (fun p : ℕ × List Bool => simSlotW cf c d p.1)
      (encPair encUnary encBits) encUnary :=
    (computableInPolyTime_simSlotW cf c d).comp (.fst _ _)
  have hT1_lw := computableInPolyTime_simT1 c d
  have hW1_lw : ComputableInPolyTime (fun p : ℕ × List Bool => simSlotW cf c d p.1 + 1)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add.comp
      (hW_lw.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hc1_lw := computableInPolyTime_simC1 c d
  have hc2_lw := computableInPolyTime_simC2 c d
  have hj_bin : ComputableInPolyTime
      (fun p : ℕ × List Bool => ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1)))
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp hc1_lw
  have ht_bin : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ofBits ((p.2.drop (simC2Off (simClock c d p.1))).take (simClock c d p.1 + 1)))
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp hc2_lw
  have hT_bin : ComputableInPolyTime (fun p : ℕ × List Bool => simClock c d p.1)
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hT_lw
  have hj_lt : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        decide (ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1)) < simClock c d p.1))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.binary_lt' hj_bin hT_bin
  have hj_clamped : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        min (ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1))) (simClock c d p.1))
      (encPair encUnary encBits) encUnary := by
    have hmin_bin : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          min (ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1))) (simClock c d p.1))
        (encPair encUnary encBits) encNat :=
      (ComputableInPolyTime.ite hj_lt hj_bin hT_bin).of_enc_eq fun p => by
        by_cases h : ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1)) < simClock c d p.1 <;>
          simp [h, Nat.le_of_lt, Nat.le_of_not_lt]
    exact ComputableInPolyTime.binary_to_unary_bounded hmin_bin hT_lw
      (fun _ => Nat.min_le_right _ _)
  have hsOff_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool => simSlotOff (simClock c d p.1) (simSlotW cf c d p.1)
        (min (ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1))) (simClock c d p.1)))
      (encPair encUnary encBits) encUnary := by
    simp only [simSlotOff_def]
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hT1_lw)).prod
        (ComputableInPolyTime.unary_mul.comp (hj_clamped.prod hW1_lw)))
  have hnextOff_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool => simSlotOff (simClock c d p.1) (simSlotW cf c d p.1)
        (min (ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1))) (simClock c d p.1) + 1))
      (encPair encUnary encBits) encUnary := by
    simp only [simSlotOff_def]
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hT1_lw)).prod
        (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.unary_add.comp
            (hj_clamped.prod (ComputableInPolyTime.const (encOut := encUnary) 1))).prod hW1_lw)))
  have hoOff_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool => simOrcOff (simClock c d p.1) (simSlotW cf c d p.1)
        (min (ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1))) (simClock c d p.1)))
      (encPair encUnary encBits) encUnary := by
    simp only [simOrcOff_def]
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hT1_lw)).prod
          (ComputableInPolyTime.unary_mul.comp (hT1_lw.prod hW1_lw)))).prod
        (ComputableInPolyTime.unary_mul.comp (hj_clamped.prod hT1_lw)))
  have hslotJ_lw := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput (.snd encUnary encBits) hsOff_lw) hW1_lw
  have hcfg_lw :=
    (computableInPolyTime_decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit)).comp
      (computableInPolyTime_unpadSentinel.comp hslotJ_lw)
  have horcJ_lw := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput (.snd encUnary encBits) hoOff_lw) hT1_lw
  have hnextSlot_lw := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput (.snd encUnary encBits) hnextOff_lw) hW1_lw
  have hq_isSome : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (machine.pendingQuery _).isSome) (encPair encUnary encBits) encBool :=
    ((ComputableInPolyTime.of_finite (encOut := encBool) Option.isSome).comp
      machine.pendingQuery_pt).comp hcfg_lw
  have hreq_lw := machine.pendingRequest_pt.comp hcfg_lw
  have hqp1_lw := computableInPolyTime_decodeIterInput_fst.comp hreq_lw
  have hqp2_lw := computableInPolyTime_decodeIterInput_snd.comp hreq_lw
  have htwoPowMinus1 : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ simClock c d p.1 - 1)
      (encPair encUnary encBits) encNat := by
    have hrep : ComputableInPolyTime
        (fun p : ℕ × List Bool => List.replicate (simClock c d p.1) true)
        (encPair encUnary encBits) encBits :=
      (ComputableInPolyTime.bitsReplicate true).comp hT_lw
    exact (ComputableInPolyTime.bitsToNat.comp hrep).of_enc_eq fun p => by
      congr 1
      have h : ∀ n, ofBits (List.replicate n true) = 2 ^ n - 1 := by
        intro n; induction n with
        | zero => simp [ofBits]
        | succ n ih =>
          rw [List.replicate_succ, ofBits_cons_val, ih]
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; simp [pow_succ']; omega
      exact (h _).symm
  have hnq_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        min (decodeIterInput (machine.pendingRequest _)).1 (2 ^ simClock c d p.1 - 1))
      (encPair encUnary encBits) encNat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hqp1_lw htwoPowMinus1)
      hqp1_lw htwoPowMinus1).of_enc_eq fun p => by
      congr 1; split_ifs with h
      · exact Nat.min_eq_left (Nat.le_of_lt (of_decide_eq_true h))
      · exact Nat.min_eq_right (Nat.le_of_not_lt (of_decide_eq_false (Bool.eq_false_iff.mpr h)))
  have hbin_eq : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool :=
    (ComputableInPolyTime.bool_and.comp
      (ComputableInPolyTime.binary_le.prod
        (ComputableInPolyTime.binary_le.comp
          ((ComputableInPolyTime.snd encNat encNat).prod
            (ComputableInPolyTime.fst encNat encNat))))).of_enc_eq fun p => by
      congr 1; rcases p with ⟨a, b⟩
      by_cases h : a = b
      · subst h; simp
      · simp only [h, decide_false]
        by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp_all
        omega
  have ht0_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        decide (ofBits ((p.2.drop (simC2Off (simClock c d p.1))).take (simClock c d p.1 + 1)) = 0))
      (encPair encUnary encBits) encBool :=
    hbin_eq.comp (ht_bin.prod (ComputableInPolyTime.const (encOut := encNat) 0))
  have htq_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        decide (ofBits ((p.2.drop (simC2Off (simClock c d p.1))).take (simClock c d p.1 + 1)) ≤
          min (decodeIterInput (machine.pendingRequest _)).1 (2 ^ simClock c d p.1 - 1)))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.binary_le.comp (ht_bin.prod hnq_lw)
  have htnq_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        decide (ofBits ((p.2.drop (simC2Off (simClock c d p.1))).take (simClock c d p.1 + 1)) =
          min (decodeIterInput (machine.pendingRequest _)).1 (2 ^ simClock c d p.1 - 1) + 1))
      (encPair encUnary encBits) encBool :=
    hbin_eq.comp
      (ht_bin.prod (ComputableInPolyTime.binary_add' hnq_lw
        (ComputableInPolyTime.const (encOut := encNat) 1)))
  have hbr_q0 := computableInPolyTime_spliceSlice (.snd _ _) hoOff_lw
    (computableInPolyTime_xorBits.comp (horcJ_lw.prod
      (computableInPolyTime_padSentinel.comp (hT_lw.prod hqp2_lw))))
  have hbr_qg := computableInPolyTime_spliceSlice (.snd _ _) hoOff_lw
    ((computableInPolyTime_liftPadSentinel hg).comp horcJ_lw)
  have hrecv_enc : ComputableInPolyTime
      (fun p : ℕ × List Bool => encFiniteConfig (machine.receiveWord (_, unpadSentinel _)))
      (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.of_eq (f := encFiniteConfig) (encOut := encBits) fun _ => rfl).comp
      (machine.receiveWord_pt.comp
        (hcfg_lw.prod (computableInPolyTime_unpadSentinel.comp horcJ_lw)))
  have hbr_qend := computableInPolyTime_spliceSlice (.snd _ _) hnextOff_lw
    (computableInPolyTime_xorBits.comp (hnextSlot_lw.prod
      (computableInPolyTime_padSentinel.comp (hW_lw.prod hrecv_enc))))
  have hlocal_enc : ComputableInPolyTime
      (fun p : ℕ × List Bool => encFiniteConfig (machine.localStep _))
      (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.of_eq (f := encFiniteConfig) (encOut := encBits) fun _ => rfl).comp
      (machine.localStep_pt.comp hcfg_lw)
  have hbr_loc := computableInPolyTime_spliceSlice (.snd _ _) hnextOff_lw
    (computableInPolyTime_xorBits.comp (hnextSlot_lw.prod
      (computableInPolyTime_padSentinel.comp (hW_lw.prod hlocal_enc))))
  refine (ComputableInPolyTime.ite hj_lt
    (ComputableInPolyTime.ite hq_isSome
      (ComputableInPolyTime.ite ht0_lw hbr_q0
        (ComputableInPolyTime.ite htq_lw hbr_qg
          (ComputableInPolyTime.ite htnq_lw hbr_qend (.snd _ _))))
      (ComputableInPolyTime.ite ht0_lw hbr_loc (.snd _ _)))
    (.snd _ _)).of_enc_eq fun p => ?_
  congr 1
  simp only [simBodyStep_def]
  by_cases hj : ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1)) < simClock c d p.1
  · have hmin : min (ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1))) (simClock c d p.1) =
        ofBits ((p.2.drop simC1Off).take (simClock c d p.1 + 1)) :=
      Nat.min_eq_left (Nat.le_of_lt hj)
    simp only [Function.comp_apply, hj, decide_true, ↓reduceIte, decide_eq_true_eq, hmin]
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_simStep {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) (cf c d : ℕ) :
    ComputableInPolyTime (simStep machine g cf c d) encBits encBits := by
  have hrec : ComputableInPolyTime (fun w : List Bool => recoverSimLen cf c d w.length)
      encBits (encOption encUnary) :=
    (computableInPolyTime_recoverSimLen cf c d).comp ComputableInPolyTime.length_bits
  have hT1_lw := computableInPolyTime_simT1 c d
  have hc1_lw := computableInPolyTime_simC1 c d
  have hc2_lw := computableInPolyTime_simC2 c d
  have hclock_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool => simClockStep (simClock c d p.1) p.2)
      (encPair encUnary encBits) encBits := by
    have hc2'_lw := computableInPolyTime_incBits.comp hc2_lw
    have hany_lw : ComputableInPolyTime
        (fun p : ℕ × List Bool => (incBits ((p.2.drop (simC2Off (simClock c d p.1))).take
          (simClock c d p.1 + 1))).any id)
        (encPair encUnary encBits) encBool :=
      ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hc2'_lw
        (ComputableInPolyTime.snd (encPair encUnary encBits) encBool)
    have hc1'_lw := ComputableInPolyTime.ite hany_lw hc1_lw
      (computableInPolyTime_incBits.comp hc1_lw)
    exact (computableInPolyTime_spliceSlice
      (computableInPolyTime_spliceSlice (.snd _ _)
        (ComputableInPolyTime.const (encOut := encUnary) simC1Off) hc1'_lw)
      hT1_lw hc2'_lw).of_enc_eq fun p => by
        simp only [simClockStep_def, simC2Off_def, Function.comp_apply]
  have hfull_lw := hclock_lw.comp
    ((ComputableInPolyTime.fst encUnary encBits).prod
      (computableInPolyTime_simBodyStep machine hg cf c d))
  have hL_opt : ComputableInPolyTime
      (fun w : List Bool => (recoverSimLen cf c d w.length).getD 0) encBits encUnary :=
    (ComputableInPolyTime.optionGetD (enc := encUnary)).comp
      (hrec.prod (ComputableInPolyTime.const (encOut := encUnary) 0))
  have hisSome : ComputableInPolyTime
      (fun w : List Bool => (recoverSimLen cf c d w.length).isSome) encBits encBool :=
    ComputableInPolyTime.optionIsSome hrec
  exact (ComputableInPolyTime.ite hisSome
    (hfull_lw.comp (hL_opt.prod .id')) .id').of_enc_eq fun w => by
      rw [simStep_def]
      cases hr : recoverSimLen cf c d w.length <;>
        simp only [hr, Option.isSome_none, Option.isSome_some, Option.getD_some,
          Bool.false_eq_true, ↓reduceIte, Function.comp_apply]

private theorem computableInPolyTime_simStepInv {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {ginv : List Bool → List Bool}
    (hginv : ComputableInPolyTime ginv encBits encBits) (cf c d : ℕ) :
    ComputableInPolyTime (simStepInv machine ginv cf c d) encBits encBits := by
  have hrec : ComputableInPolyTime (fun w : List Bool => recoverSimLen cf c d w.length)
      encBits (encOption encUnary) :=
    (computableInPolyTime_recoverSimLen cf c d).comp ComputableInPolyTime.length_bits
  have hT1_lw := computableInPolyTime_simT1 c d
  have hc1_lw := computableInPolyTime_simC1 c d
  have hc2_lw := computableInPolyTime_simC2 c d
  have hclkInv_lw : ComputableInPolyTime
      (fun p : ℕ × List Bool => simClockInv (simClock c d p.1) p.2)
      (encPair encUnary encBits) encBits := by
    have hany_lw : ComputableInPolyTime
        (fun p : ℕ × List Bool => ((p.2.drop (simC2Off (simClock c d p.1))).take
          (simClock c d p.1 + 1)).any id)
        (encPair encUnary encBits) encBool :=
      ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hc2_lw
        (ComputableInPolyTime.snd (encPair encUnary encBits) encBool)
    have hc1'_lw := ComputableInPolyTime.ite hany_lw hc1_lw
      (computableInPolyTime_decBits.comp hc1_lw)
    have hc2'_lw := computableInPolyTime_decBits.comp hc2_lw
    exact (computableInPolyTime_spliceSlice
      (computableInPolyTime_spliceSlice (.snd _ _)
        (ComputableInPolyTime.const (encOut := encUnary) simC1Off) hc1'_lw)
      hT1_lw hc2'_lw).of_enc_eq fun p => by
        simp only [simClockInv_def, simC2Off_def, Function.comp_apply]
  have hstep_ginv := computableInPolyTime_simStep machine hginv cf c d
  have hbody_from_step : ∀ w,
      simStepInv machine ginv cf c d w =
        match recoverSimLen cf c d w.length with
        | none => w
        | some L =>
          simClockInv (simClock c d L)
            (simStep machine ginv cf c d (simClockInv (simClock c d L) w)) := by
    intro w; simp only [simStepInv_def]
    cases hr : recoverSimLen cf c d w.length with
    | none => rfl
    | some L =>
      have hw := (recoverSimLen_eq_some_iff cf c d w.length L).mp hr
      have hci := length_simClockInv (T := simClock c d L) (w := w)
        (by rw [← hw]; simp only [simTotalLen_def]; omega)
      have hr' : recoverSimLen cf c d (simClockInv (simClock c d L) w).length = some L := by
        rw [hci, hr]
      have hb := length_simBodyStep machine ginv cf c d L (hci.trans hw.symm)
      simp only [simStep_def, hr']
      rw [simClockInv_simClockStep (by rw [hb, hci, ← hw]; simp only [simTotalLen_def]; omega)]
  have hL_opt : ComputableInPolyTime
      (fun w : List Bool => (recoverSimLen cf c d w.length).getD 0) encBits encUnary :=
    (ComputableInPolyTime.optionGetD (enc := encUnary)).comp
      (hrec.prod (ComputableInPolyTime.const (encOut := encUnary) 0))
  have hisSome : ComputableInPolyTime
      (fun w : List Bool => (recoverSimLen cf c d w.length).isSome) encBits encBool :=
    ComputableInPolyTime.optionIsSome hrec
  exact (ComputableInPolyTime.ite hisSome
    (hclkInv_lw.comp (hL_opt.prod (hstep_ginv.comp (hclkInv_lw.comp (hL_opt.prod .id')))))
    .id').of_enc_eq fun w => by
      rw [hbody_from_step w]
      cases hr : recoverSimLen cf c d w.length <;>
        simp only [hr, Option.isSome_none, Option.isSome_some, Option.getD_some,
          Bool.false_eq_true, ↓reduceIte, Function.comp_apply]

/-- Initial state of the big-hand little-hand simulation of `machine` on input `x`. -/
private noncomputable def simInitState {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (cf c d : ℕ) (x : List Bool) : List Bool :=
  let L := x.length
  let T := simClock c d L
  let W := simSlotW cf c d L
  let initSlot := padSentinel W
    (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)
      (FiniteConfig.init machine.initial x))
  List.replicate (2 * (T + 1)) false ++ initSlot ++
    List.replicate (T * (W + 1) + T * (T + 1)) false

private theorem length_simInitState {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (cf c d : ℕ) (x : List Bool) :
    (simInitState machine cf c d x).length = simTotalLen cf c d x.length := by
  unfold simInitState; rw [simTotalLen_def]
  dsimp only
  simp only [List.length_append, List.length_replicate, length_padSentinel]
  ring

/-- Core simulation theorem (**Lemma 5**, `lem:reduction-equivalence`):
Any function `f` with a polynomial-time functional Turing reduction to `iterFunc g` (for a
polynomial-time bijection `g`) admits a polynomial-time many-one reduction to `iterFunc h` for a
polynomial-time bijection `h`; moreover, if `g` is polynomial-time invertible, then so is `h`. -/
theorem lem_reduction_equivalence_core {f g : List Bool → List Bool}
    (hg : IsPolyTimeBijection g) (hred : PolyTimeTuringFuncRed f (iterFunc g)) :
    ∃ h : List Bool → List Bool,
      IsPolyTimeBijection h ∧
      (IsPolyTimeInvertibleBijection g → IsPolyTimeInvertibleBijection h) ∧
      PolyTimeManyOneFuncRed f (iterFunc h) := by
  classical
  rcases hred with ⟨R⟩
  obtain ⟨k, m, machine, c, d, hrun⟩ := R.isOraclePPTOn.exists_fin_run_pure_false
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  rcases hg with ⟨⟨hg_len, hg_bij⟩, hg_pt⟩
  let ginv : List Bool → List Bool := Function.invFun g
  have hleft : ∀ x, ginv (g x) = x := Function.leftInverse_invFun hg_bij.injective
  have hright : ∀ x, g (ginv x) = x := Function.rightInverse_invFun hg_bij.surjective
  have hginv_len : ∀ x, (ginv x).length = x.length := fun x => by
    have := hg_len (ginv x)
    rw [hright x] at this
    exact this.symm
  let h : List Bool → List Bool := simStep machine g cf c d
  have hbij_props := simStep_bijective machine hg_len hginv_len hleft hright cf c d
  have hh_pt : ComputableInPolyTime h encBits encBits :=
    computableInPolyTime_simStep machine hg_pt cf c d
  have hh_bij : IsPolyTimeBijection h :=
    ⟨⟨hbij_props.1, Function.bijective_iff_has_inverse.mpr
      ⟨simStepInv machine ginv cf c d, hbij_props.2.1, hbij_props.2.2⟩⟩, hh_pt⟩
  have hh_inv : IsPolyTimeInvertibleBijection g → IsPolyTimeInvertibleBijection h := by
    rintro ⟨_, ginv', hl', hr', hginv'_pt⟩
    have hginv'_len : ∀ x, (ginv' x).length = x.length := fun x => by
      have := hg_len (ginv' x); rw [hr' x] at this; exact this.symm
    have hprops' := simStep_bijective machine hg_len hginv'_len hl' hr' cf c d
    exact ⟨hh_bij, simStepInv machine ginv' cf c d, hprops'.2.1, hprops'.2.2,
      computableInPolyTime_simStepInv machine hginv'_pt cf c d⟩
  refine ⟨h, hh_bij, hh_inv, ?_⟩
  -- Build many-one reduction `(r₁, r₂)` simulating `machine` for `T = simClock c d x.length` steps
  let r₂ : List Bool → List Bool := fun x =>
    let T := simClock c d x.length
    let steps := ofBits (List.replicate (T + 1) false ++ encNat (c * (x.length + 1) ^ d))
    encPair encNat encBits (steps, simInitState machine cf c d x)
  let r₁ : List Bool → List Bool := fun u =>
    match recoverSimLen cf c d u.length with
    | none => []
    | some L =>
      let T := simClock c d L
      let W := simSlotW cf c d L
      let slot := (u.drop (simSlotOff T W (c * (L + 1) ^ d))).take (W + 1)
      (decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit)
        (unpadSentinel slot)).tapes.output
  -- Polynomial-time certificates for `r₂` and `r₁`
  have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
    have hL := ComputableInPolyTime.length_bits
    have hT := (computableInPolyTime_simClock c d).comp hL
    have hW := (computableInPolyTime_simSlotW cf c d).comp hL
    have hT1 := ComputableInPolyTime.unary_add.comp
      (hT.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hW1 := ComputableInPolyTime.unary_add.comp
      (hW.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hclk : ComputableInPolyTime (fun x : List Bool => c * (x.length + 1) ^ d)
        encBits encUnary :=
      ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X +
        1) ^ d)).comp hL).of_enc_eq
        fun x => by simp
    have hsteps : ComputableInPolyTime
        (fun x : List Bool =>
          ofBits (List.replicate (simClock c d x.length + 1) false ++
            encNat (c * (x.length + 1) ^ d)))
        encBits encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.bitsReplicate false).comp hT1)
          ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp
            (ComputableInPolyTime.unary_to_binary.comp hclk)))
    have hinitCfg : ComputableInPolyTime
        (fun x : List Bool =>
          encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)
            (FiniteConfig.init machine.initial x))
        encBits encBits :=
      (ComputableInPolyTime.of_eq
        (f := encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit))
        (encOut := encBits) fun _ => rfl).comp
        (ComputableInPolyTime.finiteConfig_init .id' machine.initial)
    have hinitState : ComputableInPolyTime (simInitState machine cf c d) encBits encBits := by
      unfold simInitState
      exact ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.bitsReplicate false).comp
            (ComputableInPolyTime.unary_mul.comp
              ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hT1)))
          (computableInPolyTime_padSentinel.comp (hW.prod hinitCfg)))
        ((ComputableInPolyTime.bitsReplicate false).comp
          (ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.unary_mul.comp (hT.prod hW1)).prod
              (ComputableInPolyTime.unary_mul.comp (hT.prod hT1)))))
    exact (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
      fun _ => rfl).comp (hsteps.prod hinitState)
  have hr₁_pt : ComputableInPolyTime r₁ encBits encBits := by
    have hrec := (computableInPolyTime_recoverSimLen cf c d).comp ComputableInPolyTime.length_bits
    have hL := (ComputableInPolyTime.optionGetD (enc := encUnary)).comp
      (hrec.prod (ComputableInPolyTime.const (encOut := encUnary) 0))
    have hisSome := ComputableInPolyTime.optionIsSome hrec
    have hT := (computableInPolyTime_simClock c d).comp hL
    have hW := (computableInPolyTime_simSlotW cf c d).comp hL
    have hT1 := ComputableInPolyTime.unary_add.comp
      (hT.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hW1 := ComputableInPolyTime.unary_add.comp
      (hW.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hclk : ComputableInPolyTime (fun u : List Bool =>
        c * ((recoverSimLen cf c d u.length).getD 0 + 1) ^ d) encBits encUnary :=
      ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X +
        1) ^ d)).comp hL).of_enc_eq
        fun u => by simp
    have hoff : ComputableInPolyTime (fun u : List Bool =>
        simSlotOff (simClock c d ((recoverSimLen cf c d u.length).getD 0))
          (simSlotW cf c d ((recoverSimLen cf c d u.length).getD 0))
          (c * ((recoverSimLen cf c d u.length).getD 0 + 1) ^ d)) encBits encUnary := by
      simp only [simSlotOff_def]
      exact ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hT1)).prod
          (ComputableInPolyTime.unary_mul.comp (hclk.prod hW1)))
    have hslot := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput .id' hoff) hW1
    have hout := (ComputableInPolyTime.finiteCfg_output.comp
      ComputableInPolyTime.finiteConfig_tapes).comp
      ((computableInPolyTime_decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit)).comp
        (computableInPolyTime_unpadSentinel.comp hslot))
    exact (ComputableInPolyTime.ite hisSome hout (.const [])).of_enc_eq fun u => by
      unfold r₁
      cases hr : recoverSimLen cf c d u.length <;> simp [hr]
  refine ⟨r₁, r₂, hr₁_pt, hr₂_pt, fun x => ?_⟩
  -- Correctness of the simulation on input `x`
  set L := x.length
  set T := simClock c d L
  set W := simSlotW cf c d L
  set K := c * (L + 1) ^ d
  have hKT : K < T := by dsimp [K, T, simClock_def]; omega
  let cfgAt (j : ℕ) : FiniteConfig k Bool (Fin m) Unit :=
    (machine.answerStep fun q => iterFunc g q.2)^[j] (FiniteConfig.init machine.initial x)
  have hspace : ∀ j ≤ K, FiniteConfig.SpaceBound L j K (cfgAt j) := by
    intro j hj
    induction j with
    | zero => exact (FiniteConfig.spaceBound_init _ _ 0).mono le_rfl le_rfl (Nat.zero_le _)
    | succ j ih =>
      have hprev := ih (by omega)
      dsimp only [cfgAt]
      rw [Function.iterate_succ_apply']
      exact machine.spaceBound_answerStep_word (iterFunc g) hprev fun u hu =>
        (length_iterFunc_le hg_len u).trans (hu.trans (by omega))
  have hcfgLen : ∀ j ≤ K, (encFiniteConfig (cfgAt j)).length ≤ W := fun j hj => by
    have h1 := hcf L j K (cfgAt j) (hspace j hj)
    have h2 : L + j + K + 1 ≤ L + 2 * T + 1 := by omega
    have h3 : cf * (L + j + K + 1) ≤ (cf + 1) * (L + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.le_succ cf) h2
    have hW : (cf + 1) * (L + 2 * T + 1) ≤ W := by
      change (cf + 1) * (L + 2 * simClock c d L + 1) ≤ (cf + 1) * (L + 2 * simClock c d L + 1) + 1
      omega
    omega
  -- Key invariant after `j * 2 ^ (T + 1)` iterations of `h` (for `j ≤ K`):
  let Inv (j : ℕ) (w : List Bool) : Prop :=
    w.length = simTotalLen cf c d L ∧
    (w.drop simC1Off).take (T + 1) = Cslib.BitString.lowBits (T + 1) j ∧
    (w.drop (simC2Off T)).take (T + 1) = List.replicate (T + 1) false ∧
    (w.drop (simSlotOff T W j)).take (W + 1) = padSentinel W (encFiniteConfig (cfgAt j)) ∧
    (∀ i, j < i → i ≤ T → (w.drop (simSlotOff T W i)).take (W + 1) = List.replicate (W + 1) false) ∧
    (∀ i, j ≤ i → i < T → (w.drop (simOrcOff T W i)).take (T + 1) = List.replicate (T + 1) false)
  have hT_eq : simClock c d x.length = T := rfl
  have hW_eq : simSlotW cf c d x.length = W := rfl
  have hInv0 : Inv 0 (simInitState machine cf c d x) := by
    refine ⟨length_simInitState machine cf c d x, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [simInitState, hT_eq, hW_eq, simC1Off_def, List.drop_zero,
      lowBits_zero_eq_replicate,
        List.append_assoc]
      rw [List.take_append_of_le_length (by simp), List.take_replicate, Nat.min_eq_left (by omega)]
    · simp only [simInitState, hT_eq, hW_eq, simC2Off_def, List.append_assoc]
      rw [List.drop_append_of_le_length (by simp), List.drop_replicate,
        show 2 * (T + 1) - (T + 1) = T + 1 by omega,
        List.take_append_of_le_length (by simp), List.take_replicate, Nat.min_self]
    · simp only [simInitState, hT_eq, hW_eq, simSlotOff_def, zero_mul, add_zero]
      rw [List.append_assoc, List.drop_append_of_le_length (by simp), List.drop_replicate,
        Nat.sub_self, List.replicate_zero, List.nil_append,
        List.take_append_of_le_length (by rw [length_padSentinel]),
        List.take_of_length_le (by rw [length_padSentinel])]
      rfl
    · intro i hi1 hi2
      simp only [simInitState, hT_eq, hW_eq, simSlotOff_def]
      have hinit : FiniteConfig.init (k := k) (Oracle := Unit) machine.initial x = cfgAt 0 := rfl
      rw [hinit]
      have hpre : (List.replicate (2 * (T + 1)) false ++
          padSentinel W (encFiniteConfig (cfgAt 0))).length = 2 * (T + 1) + (W + 1) := by simp
      have hge : (List.replicate (2 * (T + 1)) false ++
          padSentinel W (encFiniteConfig (cfgAt 0))).length ≤ 2 * (T + 1) + i * (W + 1) := by
        rw [hpre]; have : W + 1 ≤ i * (W + 1) := by simpa using Nat.mul_le_mul_right (W + 1) hi1
        omega
      rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append, hpre, List.drop_replicate,
        List.take_replicate, Nat.min_eq_left]
      have : i * (W + 1) ≤ T * (W + 1) := Nat.mul_le_mul_right _ hi2
      omega
    · intro i _ hi2
      simp only [simInitState, hT_eq, hW_eq, simOrcOff_def]
      have hinit : FiniteConfig.init (k := k) (Oracle := Unit) machine.initial x = cfgAt 0 := rfl
      rw [hinit]
      have hpre : (List.replicate (2 * (T + 1)) false ++
          padSentinel W (encFiniteConfig (cfgAt 0))).length = 2 * (T + 1) + (W + 1) := by simp
      have hpre_le : (List.replicate (2 * (T + 1)) false ++
          padSentinel W (encFiniteConfig (cfgAt 0))).length ≤
          2 * (T + 1) + (T + 1) * (W + 1) + i * (T + 1) := by
        rw [hpre]; have : W + 1 ≤ (T + 1) * (W + 1) := by nlinarith
        omega
      rw [List.drop_append, List.drop_eq_nil_of_le hpre_le, List.nil_append, hpre,
        List.drop_replicate, List.take_replicate, Nat.min_eq_left]
      have h1 : (T + 1) * (W + 1) = T * (W + 1) + (W + 1) := by ring
      have h2 : (i + 1) * (T + 1) ≤ T * (T + 1) := Nat.mul_le_mul_right _ hi2
      have h3 : i * (T + 1) + (T + 1) = (i + 1) * (T + 1) := by ring
      omega
  -- One outer block of `2 ^ (T + 1)` steps advances `Inv j` to `Inv (j + 1)` for `j < K`:
  have hBlock : ∀ j < K, ∀ w, Inv j w → Inv (j + 1) (h^[2 ^ (T + 1)] w) := by
    intro j hjK w ⟨hw_len, hc1, hc2, hslot, hzeros_slot, hzeros_orc⟩
    have hjT : j < T := by omega
    have hlt_pow : j < 2 ^ (T + 1) := lt_of_lt_of_le hjT (le_of_lt (Nat.lt_two_pow_self.trans
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self T))))
    have hofC1 : ofBits (Cslib.BitString.lowBits (T + 1) j) = j := by
      rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt hlt_pow]
    -- Shared offset-disjointness bounds for block `j`
    have hsOff_le : simSlotOff T W j + (W + 1) ≤ simSlotOff T W (j + 1) := by
      simp only [simSlotOff_def]
      have : j * (W + 1) + (W + 1) = (j + 1) * (W + 1) := by ring
      omega
    have hnextOff_le : simSlotOff T W (j + 1) + (W + 1) ≤ simOrcOff T W j := by
      simp only [simSlotOff_def, simOrcOff_def]
      have h1 : (j + 2) * (W + 1) ≤ (T + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j + 1) * (W + 1) + (W + 1) = (j + 2) * (W + 1) := by ring
      omega
    have hoOff_le : simOrcOff T W j + (T + 1) ≤ simTotalLen cf c d L := by
      change 2 * (T + 1) + (T + 1) * (W + 1) + j * (T + 1) + (T + 1) ≤
        2 * (T + 1) + (T + 1) * (W + 1) + T * (T + 1)
      have h1 : (j + 1) * (T + 1) ≤ T * (T + 1) := Nat.mul_le_mul_right _ hjT
      have h2 : j * (T + 1) + (T + 1) = (j + 1) * (T + 1) := by ring
      omega
    have hslot_lt_orc : ∀ i, i ≤ T → simSlotOff T W i + (W + 1) ≤ simOrcOff T W j := fun i hi => by
      simp only [simSlotOff_def, simOrcOff_def]
      have h1 : (i + 1) * (W + 1) ≤ (T + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : i * (W + 1) + (W + 1) = (i + 1) * (W + 1) := by ring
      omega
    have horc_lt_orc : ∀ i, j < i → simOrcOff T W j + (T + 1) ≤ simOrcOff T W i := fun i hi => by
      simp only [simOrcOff_def]
      have h1 : (j + 1) * (T + 1) ≤ i * (T + 1) := Nat.mul_le_mul_right _ hi
      have h2 : j * (T + 1) + (T + 1) = (j + 1) * (T + 1) := by ring
      omega
    have hnext_lt_slot : ∀ i, j + 1 < i → simSlotOff T W (j + 1) + (W + 1) ≤ simSlotOff T W i :=
      fun i hi => by
        simp only [simSlotOff_def]
        have h1 : (j + 2) * (W + 1) ≤ i * (W + 1) := Nat.mul_le_mul_right _ hi
        have h2 : (j + 1) * (W + 1) + (W + 1) = (j + 2) * (W + 1) := by ring
        omega
    have hnext_lt_orc : ∀ i, j < i → simSlotOff T W (j + 1) + (W + 1) ≤ simOrcOff T W i :=
      fun i hi => by
        have : simOrcOff T W j ≤ simOrcOff T W i := by
          simp only [simOrcOff_def]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) _
        omega
    have hclk_update : ∀ (u : List Bool) (t : ℕ), u.length = simTotalLen cf c d L →
        (u.drop simC1Off).take (T + 1) = Cslib.BitString.lowBits (T + 1) j →
        (u.drop (simC2Off T)).take (T + 1) = Cslib.BitString.lowBits (T + 1) t →
        t < 2 ^ (T + 1) →
        let u' := simClockStep T u
        u'.length = simTotalLen cf c d L ∧
        (u'.drop (simC2Off T)).take (T + 1) = Cslib.BitString.lowBits (T + 1) (t + 1) ∧
        (u'.drop simC1Off).take (T + 1) =
          (if t + 1 < 2 ^ (T + 1) then Cslib.BitString.lowBits (T + 1) j
           else Cslib.BitString.lowBits (T + 1) (j + 1)) ∧
        (∀ off len, 2 * (T + 1) ≤ off → (u'.drop off).take len = (u.drop off).take len) := by
      intro u t hu huc1 huc2 ht
      have hge2 : 2 * (T + 1) ≤ u.length := by
        rw [hu]; simp only [simTotalLen_def]; omega
      simp only [simClockStep_def]
      rw [huc1, huc2, incBits_lowBits]
      set c2' := Cslib.BitString.lowBits (T + 1) (t + 1)
      have hc2'_len : c2'.length = T + 1 := Cslib.BitString.length_lowBits _ _
      have hany_iff : c2'.any id = true ↔ t + 1 < 2 ^ (T + 1) := by
        constructor
        · intro hany; by_contra hge
          have heq : t + 1 = 2 ^ (T + 1) := by omega
          dsimp only [c2'] at hany
          rw [heq, lowBits_two_pow] at hany; simp at hany
        · intro hlt; by_contra hf
          have hfalse : c2'.any id = false := Bool.eq_false_iff.mpr hf
          have hall : ∀ b ∈ c2', b = false := fun b hb => by
            by_contra hb'
            have : c2'.any id = true :=
              List.any_eq_true.mpr ⟨b, hb, by simp [Bool.eq_true_of_not_eq_false hb']⟩
            rw [this] at hfalse; exact Bool.noConfusion hfalse
          have h0 : ofBits c2' = 0 := by
            rw [List.eq_replicate_iff.mpr ⟨hc2'_len, hall⟩, ofBits_replicate_false]
          rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt hlt] at h0; omega
      set c1' := if c2'.any id then Cslib.BitString.lowBits (T + 1) j
        else incBits (Cslib.BitString.lowBits (T + 1) j)
      have hc1'_eq : c1' = if t + 1 < 2 ^ (T + 1) then Cslib.BitString.lowBits (T + 1) j
          else Cslib.BitString.lowBits (T + 1) (j + 1) := by
        dsimp only [c1']
        by_cases hlt : t + 1 < 2 ^ (T + 1)
        · simp only [hany_iff.mpr hlt, hlt, ↓reduceIte]
        · have hf : c2'.any id = false := Bool.eq_false_iff.mpr (fun ha => hlt (hany_iff.mp ha))
          simp only [hf, Bool.false_eq_true, hlt, ↓reduceIte, incBits_lowBits]
      have hc1'_len : c1'.length = T + 1 := by
        rw [hc1'_eq]; split_ifs <;> exact Cslib.BitString.length_lowBits _ _
      set u1 := spliceSlice u simC1Off c1'
      have hu1 : u1.length = u.length :=
        length_spliceSlice (by rw [hc1'_len]; simp [simC1Off_def]; omega)
      have hlen' : (spliceSlice u1 (simC2Off T) c2').length = simTotalLen cf c d L := by
        rw [length_spliceSlice (by rw [hu1, hc2'_len]; simp [simC2Off_def]; omega), hu1, hu]
      refine ⟨hlen', ?_, ?_, ?_⟩
      · simpa [hc2'_len] using slice_spliceSlice_eq (w := u1) (seg := c2') (off := simC2Off T)
          (by rw [hu1, hc2'_len]; simp [simC2Off_def]; omega)
      · rw [slice_spliceSlice_disjoint_left (by simp [simC1Off_def, simC2Off_def])
          (by rw [hu1, hc2'_len]; simp [simC2Off_def]; omega), ← hc1'_eq]
        simpa [hc1'_len] using slice_spliceSlice_eq (w := u) (seg := c1') (off := simC1Off)
          (by rw [hc1'_len]; simp [simC1Off_def]; omega)
      · intro off len hoff
        rw [slice_spliceSlice_disjoint_right (w := u1) (seg := c2') (off := simC2Off T)
          (by rw [hc2'_len]; simp [simC2Off_def]; omega)
          (by rw [hu1, hc2'_len]; simp [simC2Off_def]; omega)]
        exact slice_spliceSlice_disjoint_right (w := u) (seg := c1') (off := simC1Off)
          (by rw [hc1'_len]; simp [simC1Off_def]; omega)
          (by rw [hc1'_len]; simp [simC1Off_def]; omega)
    -- Split into local step vs oracle query step at `cfgAt j`
    by_cases hq : (machine.pendingQuery (cfgAt j)).isSome = true
    · set q := machine.pendingRequest (cfgAt j)
      have hq_len : q.length ≤ T := by
        have hsp := hspace j (by omega)
        have hqle : q.length ≤ j := by
          dsimp only [q, MultiTapePTM.pendingRequest]
          cases hpq : machine.pendingQuery (cfgAt j) with
          | none => simp [hpq] at hq
          | some p => exact hsp.query p.1
        omega
      set qp := decodeIterInput q
      have hqp1_lt : qp.1 < 2 ^ T := lt_of_lt_of_le (fst_decodeIterInput_lt q)
        (Nat.pow_le_pow_right (by decide) hq_len)
      have hqp2_le : qp.2.length ≤ T := (length_snd_decodeIterInput_le q).trans hq_len
      have hnq_eq : min qp.1 (2 ^ T - 1) = qp.1 := Nat.min_eq_left (by omega)
      have hnq_lt : qp.1 + 2 ≤ 2 ^ (T + 1) := by
        have : 2 ^ (T + 1) = 2 * 2 ^ T := by rw [pow_succ']
        have : 1 ≤ 2 ^ T := Nat.one_le_two_pow
        omega
      let SubInv (t : ℕ) (u : List Bool) : Prop :=
        u.length = simTotalLen cf c d L ∧
        (u.drop simC1Off).take (T + 1) =
          (if t < 2 ^ (T + 1) then Cslib.BitString.lowBits (T + 1) j
           else Cslib.BitString.lowBits (T + 1) (j + 1)) ∧
        (u.drop (simC2Off T)).take (T + 1) = Cslib.BitString.lowBits (T + 1) t ∧
        (u.drop (simSlotOff T W j)).take (W + 1) = padSentinel W (encFiniteConfig (cfgAt j)) ∧
        (u.drop (simOrcOff T W j)).take (T + 1) =
          (if t = 0 then List.replicate (T + 1) false
           else padSentinel T (g^[min (t - 1) qp.1] qp.2)) ∧
        (u.drop (simSlotOff T W (j + 1))).take (W + 1) =
          (if t ≤ qp.1 + 1 then List.replicate (W + 1) false
           else padSentinel W (encFiniteConfig (cfgAt (j + 1)))) ∧
        (∀ i, j + 1 < i → i ≤ T →
          (u.drop (simSlotOff T W i)).take (W + 1) = List.replicate (W + 1) false) ∧
        (∀ i, j < i → i < T →
          (u.drop (simOrcOff T W i)).take (T + 1) = List.replicate (T + 1) false)
      have hSub : ∀ t ≤ 2 ^ (T + 1), SubInv t (h^[t] w) := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨hw_len, by simp [hc1], by simp [hc2, lowBits_zero_eq_replicate],
            hslot, by simp [hzeros_orc j le_rfl hjT],
            by simp [hzeros_slot (j + 1) (by omega) (by omega)],
            fun i hi1 hi2 => hzeros_slot i (by omega) hi2,
            fun i hi1 hi2 => hzeros_orc i (by omega) hi2⟩
        | succ t ih =>
          have ht_lt : t < 2 ^ (T + 1) := by omega
          obtain ⟨hu_len, huc1, huc2, huslot, huorc, hunext, huzs, huzo⟩ := ih (by omega)
          simp only [ht_lt, ↓reduceIte] at huc1
          rw [Function.iterate_succ_apply']
          set u := h^[t] w
          have hr : recoverSimLen cf c d u.length = some L := by
            rw [hu_len]; exact recoverSimLen_spec cf c d L
          have hstep_eq : h u = simClockStep T (simBodyStep machine g cf c d L u) := by
            simp [h, simStep_def, hr, T]
          rw [hstep_eq]
          have hofC2 : ofBits ((u.drop (simC2Off T)).take (T + 1)) = t := by
            rw [huc2, ofBits_lowBits_mod, Nat.mod_eq_of_lt ht_lt]
          have hcfg_u : decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit)
              (unpadSentinel ((u.drop (simSlotOff T W j)).take (W + 1))) = cfgAt j := by
            rw [huslot, unpadSentinel_padSentinel (hcfgLen j (by omega)), decodeFiniteConfig_enc]
          have hbody_len : (simBodyStep machine g cf c d L u).length = simTotalLen cf c d L :=
            (length_simBodyStep machine g cf c d L hu_len).trans hu_len
          set b := simBodyStep machine g cf c d L u
          have hoOff_u : simOrcOff T W j + (T + 1) ≤ u.length := hu_len ▸ hoOff_le
          have hb_props :
              (b.drop simC1Off).take (T + 1) = Cslib.BitString.lowBits (T + 1) j ∧
              (b.drop (simC2Off T)).take (T + 1) = Cslib.BitString.lowBits (T + 1) t ∧
              (b.drop (simSlotOff T W j)).take (W + 1) = padSentinel W (encFiniteConfig (cfgAt j)) ∧
              (b.drop (simOrcOff T W j)).take (T + 1) =
                padSentinel T (g^[min t qp.1] qp.2) ∧
              (b.drop (simSlotOff T W (j + 1))).take (W + 1) =
                (if t + 1 ≤ qp.1 + 1 then List.replicate (W + 1) false
                 else padSentinel W (encFiniteConfig (cfgAt (j + 1)))) ∧
              (∀ i, j + 1 < i → i ≤ T →
                (b.drop (simSlotOff T W i)).take (W + 1) = List.replicate (W + 1) false) ∧
              (∀ i, j < i → i < T →
                (b.drop (simOrcOff T W i)).take (T + 1) = List.replicate (T + 1) false) := by
            by_cases ht0 : t = 0
            · subst ht0
              have hb_eq : b = spliceSlice u (simOrcOff T W j) (padSentinel T qp.2) := by
                simp only [b, simBodyStep_def, T, W, huc1, hofC1, hjT, ↓reduceIte, hcfg_u, hq, q,
                  qp,
                  huc2, lowBits_zero_eq_replicate, ofBits_replicate_false, huorc]
                have hzero : xorBits (List.replicate (T + 1) false) (padSentinel T qp.2) =
                    padSentinel T qp.2 := by
                  simpa [length_padSentinel] using xorBits_zero_left (u := padSentinel T qp.2)
                rw [hzero]
              rw [hb_eq]
              have hsegL : (padSentinel T qp.2).length = T + 1 := length_padSentinel T qp.2
              have hle_u : simOrcOff T W j + (padSentinel T qp.2).length ≤ u.length := by
                rw [hsegL]; exact hoOff_u
              have horc_eq := slice_spliceSlice_eq (w := u) (seg := padSentinel T qp.2)
                (off := simOrcOff T W j) hle_u
              refine ⟨by rw [slice_spliceSlice_disjoint_left
                    (by simp [simC1Off_def, simOrcOff_def]; omega) hle_u, huc1],
                by rw [slice_spliceSlice_disjoint_left
                    (by simp [simC2Off_def, simOrcOff_def]; omega) hle_u, huc2],
                by rw [slice_spliceSlice_disjoint_left (by omega) hle_u, huslot],
                by simpa [hsegL] using horc_eq,
                by rw [slice_spliceSlice_disjoint_left hnextOff_le hle_u, hunext]; simp,
                fun i hi1 hi2 => by
                  rw [slice_spliceSlice_disjoint_left (hslot_lt_orc i hi2) hle_u, huzs i hi1 hi2],
                fun i hi1 hi2 => by
                  rw [slice_spliceSlice_disjoint_right (by rw [hsegL]; exact horc_lt_orc i hi1)
                    hle_u, huzo i hi1 hi2]⟩
            · by_cases htq : t ≤ qp.1
              · have hmin_prev : min (t - 1) qp.1 = t - 1 := Nat.min_eq_left (by omega)
                have hmin_curr : min t qp.1 = t := Nat.min_eq_left htq
                have huorc' : (u.drop (simOrcOff T W j)).take (T + 1) =
                    padSentinel T (g^[t - 1] qp.2) := by simpa [ht0, hmin_prev] using huorc
                have hglen : (g^[t - 1] qp.2).length ≤ T := by
                  rw [length_iterate_of_len_eq hg_len]; exact hqp2_le
                have hlift : liftPadSentinel g (padSentinel T (g^[t - 1] qp.2)) =
                    padSentinel T (g^[t] qp.2) := by
                  rw [liftPadSentinel_padSentinel hg_len hglen,
                    ← Function.iterate_succ_apply' g (t - 1) qp.2, Nat.succ_eq_add_one,
                    Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
                have hb_eq : b = spliceSlice u (simOrcOff T W j) (padSentinel T (g^[t] qp.2)) := by
                  simp only [b, simBodyStep_def, T, W, huc1, hofC1, hjT, ↓reduceIte, hcfg_u, hq, q,
                    qp,
                    hnq_eq, hofC2, ht0, htq, huorc', hlift]
                rw [hb_eq]
                have hsegL : (padSentinel T (g^[t] qp.2)).length = T + 1 := length_padSentinel T _
                have hle_u : simOrcOff T W j + (padSentinel T (g^[t] qp.2)).length ≤ u.length := by
                  rw [hsegL]; exact hoOff_u
                have horc_eq := slice_spliceSlice_eq (w := u) (seg := padSentinel T (g^[t] qp.2))
                  (off := simOrcOff T W j) hle_u
                refine ⟨by rw [slice_spliceSlice_disjoint_left
                      (by simp [simC1Off_def, simOrcOff_def]; omega) hle_u, huc1],
                  by rw [slice_spliceSlice_disjoint_left
                      (by simp [simC2Off_def, simOrcOff_def]; omega) hle_u, huc2],
                  by rw [slice_spliceSlice_disjoint_left (by omega) hle_u, huslot],
                  by rw [hmin_curr]; simpa [hsegL] using horc_eq,
                  by rw [slice_spliceSlice_disjoint_left hnextOff_le hle_u, hunext]
                     simp [show t ≤ qp.1 + 1 by omega, show t + 1 ≤ qp.1 + 1 by omega],
                  fun i hi1 hi2 => by
                    rw [slice_spliceSlice_disjoint_left (hslot_lt_orc i hi2) hle_u, huzs i hi1 hi2],
                  fun i hi1 hi2 => by
                    rw [slice_spliceSlice_disjoint_right (by rw [hsegL]; exact horc_lt_orc i hi1)
                      hle_u, huzo i hi1 hi2]⟩
              · by_cases htnq : t = qp.1 + 1
                · have hmin_prev : min (t - 1) qp.1 = qp.1 := by omega
                  have hmin_curr : min t qp.1 = qp.1 := by omega
                  have huorc' : (u.drop (simOrcOff T W j)).take (T + 1) =
                      padSentinel T (g^[qp.1] qp.2) := by simpa [ht0, hmin_prev] using huorc
                  have hunext' : (u.drop (simSlotOff T W (j + 1))).take (W + 1) =
                      List.replicate (W + 1) false := by simpa [htnq] using hunext
                  have hglen : (g^[qp.1] qp.2).length ≤ T := by
                    rw [length_iterate_of_len_eq hg_len]; exact hqp2_le
                  have hnext_cfg : machine.receiveWord (cfgAt j, g^[qp.1] qp.2) =
                      cfgAt (j + 1) := by
                    rw [show cfgAt (j + 1) = machine.answerStep (fun q => iterFunc g q.2) (cfgAt j)
                      from Function.iterate_succ_apply' _ j _, machine.answerStep_word]
                    simp only [hq, ↓reduceIte]; rfl
                  have hb_eq : b = spliceSlice u (simSlotOff T W (j + 1))
                      (padSentinel W (encFiniteConfig (cfgAt (j + 1)))) := by
                    simp only [b, simBodyStep_def, T, W, huc1, hofC1, hjT, ↓reduceIte, hcfg_u, hq,
                      q,
                      qp, hnq_eq, hofC2, htnq, Nat.succ_ne_zero, Nat.not_succ_le_self, huorc',
                      unpadSentinel_padSentinel hglen, hnext_cfg, hunext']
                    have hzero : xorBits (List.replicate (W + 1) false)
                        (padSentinel W (encFiniteConfig (cfgAt (j + 1)))) =
                        padSentinel W (encFiniteConfig (cfgAt (j + 1))) := by
                      simpa [length_padSentinel] using
                        xorBits_zero_left (u := padSentinel W (encFiniteConfig (cfgAt (j + 1))))
                    rw [hzero]
                  rw [hb_eq]
                  have hsegL : (padSentinel W (encFiniteConfig (cfgAt (j + 1)))).length = W + 1 :=
                    length_padSentinel W _
                  have hle_u : simSlotOff T W (j + 1) +
                      (padSentinel W (encFiniteConfig (cfgAt (j + 1)))).length ≤ u.length := by
                    rw [hsegL]; omega
                  have hns_eq := slice_spliceSlice_eq (w := u)
                    (seg := padSentinel W (encFiniteConfig (cfgAt (j + 1))))
                    (off := simSlotOff T W (j + 1)) hle_u
                  refine ⟨by rw [slice_spliceSlice_disjoint_left
                        (by simp [simC1Off_def, simSlotOff_def]; omega) hle_u, huc1],
                    by rw [slice_spliceSlice_disjoint_left
                        (by simp [simC2Off_def, simSlotOff_def]; omega) hle_u, huc2],
                    by rw [slice_spliceSlice_disjoint_left hsOff_le hle_u, huslot],
                    by rw [hmin_curr,
                      slice_spliceSlice_disjoint_right (by rw [hsegL]; exact hnextOff_le) hle_u,
                      huorc'],
                    by simp only [show ¬ t + 1 ≤ qp.1 + 1 by omega, ↓reduceIte]
                       simpa [hsegL] using hns_eq,
                    fun i hi1 hi2 => by
                      rw [slice_spliceSlice_disjoint_right
                        (hsegL.symm ▸ hnext_lt_slot i hi1) hle_u, huzs i hi1 hi2],
                    fun i hi1 hi2 => by
                      rw [slice_spliceSlice_disjoint_right
                        (hsegL.symm ▸ hnext_lt_orc i hi1) hle_u, huzo i hi1 hi2]⟩
                · have hb_eq : b = u := by
                    simp [b, simBodyStep_def, T, W, huc1, hofC1, hjT, hcfg_u, hq, q, qp, hnq_eq,
                      hofC2, ht0, htq, htnq]
                  rw [hb_eq]
                  have hm1 : min (t - 1) qp.1 = qp.1 := by omega
                  have hm2 : min t qp.1 = qp.1 := by omega
                  refine ⟨huc1, huc2, huslot, by simpa [ht0, hm1, hm2] using huorc,
                    by rw [hunext]; simp only [show ¬ t ≤ qp.1 + 1 by omega,
                      show ¬ t + 1 ≤ qp.1 + 1 by omega, ↓reduceIte], huzs, huzo⟩
          obtain ⟨hbc1, hbc2, hbslot, hborc, hbnext, hbzs, hbzo⟩ := hb_props
          obtain ⟨hfin_len, hfin_c2, hfin_c1, hfin_pres⟩ :=
            hclk_update b t hbody_len hbc1 hbc2 ht_lt
          refine ⟨hfin_len, hfin_c1, hfin_c2,
            (hfin_pres _ _ (by simp [simSlotOff_def])).trans hbslot,
            (hfin_pres _ _ (by simp [simOrcOff_def]; omega)).trans (by simpa using hborc),
            (hfin_pres _ _ (by simp [simSlotOff_def])).trans hbnext,
            fun i hi1 hi2 => (hfin_pres _ _ (by simp [simSlotOff_def])).trans (hbzs i hi1 hi2),
            fun i hi1 hi2 =>
              (hfin_pres _ _ (by simp [simOrcOff_def]; omega)).trans (hbzo i hi1 hi2)⟩
      obtain ⟨hL', hc1', hc2', _, _, hnext', hzs', hzo'⟩ := hSub (2 ^ (T + 1)) le_rfl
      simp only [lt_irrefl, ↓reduceIte] at hc1'
      rw [lowBits_two_pow] at hc2'
      simp only [show ¬ 2 ^ (T + 1) ≤ qp.1 + 1 by omega, ↓reduceIte] at hnext'
      exact ⟨hL', hc1', hc2', hnext', hzs', fun i hi1 hi2 => hzo' i (by omega) hi2⟩
    · -- Local step case!
      have hqf : (machine.pendingQuery (cfgAt j)).isSome = false := Bool.eq_false_iff.mpr hq
      have hnext_cfg : machine.localStep (cfgAt j) = cfgAt (j + 1) := by
        rw [show cfgAt (j + 1) = machine.answerStep (fun q => iterFunc g q.2) (cfgAt j)
          from Function.iterate_succ_apply' _ j _, machine.answerStep_word, hqf]; rfl
      let SubInv (t : ℕ) (u : List Bool) : Prop :=
        u.length = simTotalLen cf c d L ∧
        (u.drop simC1Off).take (T + 1) =
          (if t < 2 ^ (T + 1) then Cslib.BitString.lowBits (T + 1) j
           else Cslib.BitString.lowBits (T + 1) (j + 1)) ∧
        (u.drop (simC2Off T)).take (T + 1) = Cslib.BitString.lowBits (T + 1) t ∧
        (u.drop (simSlotOff T W j)).take (W + 1) = padSentinel W (encFiniteConfig (cfgAt j)) ∧
        (u.drop (simSlotOff T W (j + 1))).take (W + 1) =
          (if t = 0 then List.replicate (W + 1) false
           else padSentinel W (encFiniteConfig (cfgAt (j + 1)))) ∧
        (∀ i, j + 1 < i → i ≤ T →
          (u.drop (simSlotOff T W i)).take (W + 1) = List.replicate (W + 1) false) ∧
        (∀ i, j < i → i < T →
          (u.drop (simOrcOff T W i)).take (T + 1) = List.replicate (T + 1) false)
      have hSub : ∀ t ≤ 2 ^ (T + 1), SubInv t (h^[t] w) := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨hw_len, by simp [hc1], by simp [hc2, lowBits_zero_eq_replicate],
            hslot, by simp [hzeros_slot (j + 1) (by omega) (by omega)],
            fun i hi1 hi2 => hzeros_slot i (by omega) hi2,
            fun i hi1 hi2 => hzeros_orc i (by omega) hi2⟩
        | succ t ih =>
          have ht_lt : t < 2 ^ (T + 1) := by omega
          obtain ⟨hu_len, huc1, huc2, huslot, hunext, huzs, huzo⟩ := ih (by omega)
          simp only [ht_lt, ↓reduceIte] at huc1
          rw [Function.iterate_succ_apply']
          set u := h^[t] w
          have hr : recoverSimLen cf c d u.length = some L := by
            rw [hu_len]; exact recoverSimLen_spec cf c d L
          have hstep_eq : h u = simClockStep T (simBodyStep machine g cf c d L u) := by
            simp [h, simStep_def, hr, T]
          rw [hstep_eq]
          have hofC2 : ofBits ((u.drop (simC2Off T)).take (T + 1)) = t := by
            rw [huc2, ofBits_lowBits_mod, Nat.mod_eq_of_lt ht_lt]
          have hcfg_u : decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit)
              (unpadSentinel ((u.drop (simSlotOff T W j)).take (W + 1))) = cfgAt j := by
            rw [huslot, unpadSentinel_padSentinel (hcfgLen j (by omega)), decodeFiniteConfig_enc]
          have hbody_len : (simBodyStep machine g cf c d L u).length = simTotalLen cf c d L :=
            (length_simBodyStep machine g cf c d L hu_len).trans hu_len
          set b := simBodyStep machine g cf c d L u
          have hb_props :
              (b.drop simC1Off).take (T + 1) = Cslib.BitString.lowBits (T + 1) j ∧
              (b.drop (simC2Off T)).take (T + 1) = Cslib.BitString.lowBits (T + 1) t ∧
              (b.drop (simSlotOff T W j)).take (W + 1) = padSentinel W (encFiniteConfig (cfgAt j)) ∧
              (b.drop (simSlotOff T W (j + 1))).take (W + 1) =
                padSentinel W (encFiniteConfig (cfgAt (j + 1))) ∧
              (∀ i, j + 1 < i → i ≤ T →
                (b.drop (simSlotOff T W i)).take (W + 1) = List.replicate (W + 1) false) ∧
              (∀ i, j < i → i < T →
                (b.drop (simOrcOff T W i)).take (T + 1) = List.replicate (T + 1) false) := by
            by_cases ht0 : t = 0
            · subst ht0
              have hb_eq : b = spliceSlice u (simSlotOff T W (j + 1))
                  (padSentinel W (encFiniteConfig (cfgAt (j + 1)))) := by
                simp only [b, simBodyStep_def, T, W, huc1, hofC1, hjT, ↓reduceIte, hcfg_u, hqf,
                  Bool.false_eq_true, huc2, lowBits_zero_eq_replicate, ofBits_replicate_false,
                  hnext_cfg, hunext]
                have hzero : xorBits (List.replicate (W + 1) false)
                    (padSentinel W (encFiniteConfig (cfgAt (j + 1)))) =
                    padSentinel W (encFiniteConfig (cfgAt (j + 1))) := by
                  simpa [length_padSentinel] using
                    xorBits_zero_left (u := padSentinel W (encFiniteConfig (cfgAt (j + 1))))
                rw [hzero]
              rw [hb_eq]
              have hsegL : (padSentinel W (encFiniteConfig (cfgAt (j + 1)))).length = W + 1 :=
                length_padSentinel W _
              have hle_u : simSlotOff T W (j + 1) +
                  (padSentinel W (encFiniteConfig (cfgAt (j + 1)))).length ≤ u.length := by
                rw [hsegL, hu_len]; omega
              have hns_eq := slice_spliceSlice_eq (w := u)
                (seg := padSentinel W (encFiniteConfig (cfgAt (j + 1))))
                (off := simSlotOff T W (j + 1)) hle_u
              refine ⟨by rw [slice_spliceSlice_disjoint_left
                    (by simp [simC1Off_def, simSlotOff_def]; omega) hle_u, huc1],
                by rw [slice_spliceSlice_disjoint_left
                    (by simp [simC2Off_def, simSlotOff_def]; omega) hle_u, huc2],
                by rw [slice_spliceSlice_disjoint_left hsOff_le hle_u, huslot],
                by simpa [hsegL] using hns_eq,
                fun i hi1 hi2 => by
                  rw [slice_spliceSlice_disjoint_right (by rw [hsegL]; exact hnext_lt_slot i hi1)
                    hle_u, huzs i hi1 hi2],
                fun i hi1 hi2 => by
                  rw [slice_spliceSlice_disjoint_right (by rw [hsegL]; exact hnext_lt_orc i hi1)
                    hle_u, huzo i hi1 hi2]⟩
            · have hb_eq : b = u := by
                simp [b, simBodyStep_def, T, W, huc1, hofC1, hjT, hcfg_u, hqf, hofC2, ht0]
              rw [hb_eq]
              refine ⟨huc1, huc2, huslot, by simpa [ht0] using hunext, huzs, huzo⟩
          obtain ⟨hbc1, hbc2, hbslot, hbnext, hbzs, hbzo⟩ := hb_props
          obtain ⟨hfin_len, hfin_c2, hfin_c1, hfin_pres⟩ :=
            hclk_update b t hbody_len hbc1 hbc2 ht_lt
          refine ⟨hfin_len, hfin_c1, hfin_c2,
            (hfin_pres _ _ (by simp [simSlotOff_def])).trans hbslot,
            (hfin_pres _ _ (by simp [simSlotOff_def])).trans (by simpa using hbnext),
            fun i hi1 hi2 => (hfin_pres _ _ (by simp [simSlotOff_def])).trans (hbzs i hi1 hi2),
            fun i hi1 hi2 =>
              (hfin_pres _ _ (by simp [simOrcOff_def]; omega)).trans (hbzo i hi1 hi2)⟩
      obtain ⟨hL', hc1', hc2', _, hnext', hzs', hzo'⟩ := hSub (2 ^ (T + 1)) le_rfl
      simp only [lt_irrefl, ↓reduceIte] at hc1'
      rw [lowBits_two_pow] at hc2'
      simp only [Nat.ne_of_gt (Nat.two_pow_pos _), ↓reduceIte] at hnext'
      exact ⟨hL', hc1', hc2', hnext', hzs', fun i hi1 hi2 => hzo' i (by omega) hi2⟩
  -- Induct `j` from `0` to `K`
  have hInvK : Inv K (h^[K * 2 ^ (T + 1)] (simInitState machine cf c d x)) := by
    have hind : ∀ j ≤ K, Inv j (h^[j * 2 ^ (T + 1)] (simInitState machine cf c d x)) := by
      intro j hj; induction j with
      | zero => simpa using hInv0
      | succ j ih =>
        rw [Nat.add_mul, one_mul, Nat.add_comm (j * _), Function.iterate_add_apply]
        exact hBlock j (by omega) _ (ih (by omega))
    exact hind K le_rfl
  -- Match `r₁ (iterFunc h (r₂ x))` with `f x`
  have hsteps_eq : ofBits (List.replicate (T + 1) false ++ encNat K) = K * 2 ^ (T + 1) := by
    rw [ofBits_replicate_false_append, ofBits_encNat, Nat.mul_comm]
  have hiter_eq : iterFunc h (r₂ x) = h^[K * 2 ^ (T + 1)] (simInitState machine cf c d x) := by
    dsimp only [r₂]; rw [iterFunc_encPair, hsteps_eq]
  rw [hiter_eq]
  set wfin := h^[K * 2 ^ (T + 1)] (simInitState machine cf c d x)
  obtain ⟨hfin_len, _, _, hfin_slot, _, _⟩ := hInvK
  have hrec_fin : recoverSimLen cf c d wfin.length = some L := by
    rw [hfin_len]; exact recoverSimLen_spec cf c d L
  have hr1_eq : r₁ wfin = (cfgAt K).tapes.output := by
    simp only [r₁, hrec_fin]
    change (decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit)
      (unpadSentinel ((wfin.drop (simSlotOff T W K)).take (W + 1)))).tapes.output = _
    rw [hfin_slot, unpadSentinel_padSentinel (hcfgLen K le_rfl), decodeFiniteConfig_enc]
  rw [hr1_eq]
  have hrun_x := hrun x (fun q => iterFunc g q.2)
  rw [R.eval_eq x] at hrun_x; simp only [encBits_apply] at hrun_x; rw [← hrun_x]
  exact machine.interpret_run_pure_false (fun q => iterFunc g q.2) K x

end ReductionEquivalenceCore

end Papers.arxiv_2112_11607
