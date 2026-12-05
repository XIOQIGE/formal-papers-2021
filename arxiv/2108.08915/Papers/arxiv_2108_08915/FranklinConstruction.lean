module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Mohsin Ahmed, "Namaste Franklin, from
   the magic squares of Narayana Pandita", arXiv:2108.08915 (v1),
   https://arxiv.org/abs/2108.08915. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08915.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructions of Franklin Squares

This module formalizes the two constructions of `n × n` Franklin squares (`n = 2 ^ r`, `r ≥ 3`)
from Section 2 of Maya Mohsin Ahmed, *Namaste Franklin, from the magic squares of Narayana
Pandita*, `arXiv:2108.08915v1`, and proves their equivalence and entry bijectivity.

## Main declarations

- `Papers.arxiv_2108_08915.franklinLeftHalfEntry`,
  `Papers.arxiv_2108_08915.franklinLeftPartial`,
  `Papers.arxiv_2108_08915.franklinLeftSide`,
  `Papers.arxiv_2108_08915.franklinSquareAlgo1`: Algorithm 2.1 (`N - i` construction),
  building the left side outward from the middle two columns, completing by `N - i`, and
  deriving the right side by swapping the first and last `n / 4` columns with `± n ^ 2 / 4`.
- `Papers.arxiv_2108_08915.franklinRightPartial`,
  `Papers.arxiv_2108_08915.franklinRightDirect`,
  `Papers.arxiv_2108_08915.franklinRightDirect_eq_right_side`: direct inward construction
  of the right side and proof that it agrees with Step 3 of Algorithm 2.1.
- `Papers.arxiv_2108_08915.franklinSeedCol`,
  `Papers.arxiv_2108_08915.franklinChadya`,
  `Papers.arxiv_2108_08915.franklinBlockIdx`,
  `Papers.arxiv_2108_08915.franklinFlippedChadaka`,
  `Papers.arxiv_2108_08915.franklinChadaka`,
  `Papers.arxiv_2108_08915.franklinSquare`: Algorithm 2.2 (Namaste Chadya + Flipped Chadaka
  superimposition).
- `Papers.arxiv_2108_08915.franklinSquareAlgo1_eq_franklinSquare`,
  `Papers.arxiv_2108_08915.franklinSquare_entry_bounds`,
  `Papers.arxiv_2108_08915.franklinSquare_isEntryBijection`: equivalence of Algorithms 2.1
  and 2.2, entry bounds `{1, ..., n ^ 2}`, and entry bijectivity.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 2
  (``): Algorithm 2.1 (``), direct right-side
  equivalence (``, ``,
  ``), and Algorithm 2.2 (``).

## Formalization Notes

None in this module (constructions and bijectivity).
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Algorithm 2.1: Direct `N - i` Construction -/

section Algorithm1

/-- Entry placed in row `i` at distance `d` from the left-side center during the partial pass of
the `N - i` Franklin construction. -/
def franklinLeftHalfEntry (n d : ℕ) (i : Fin n) : ℕ :=
  if Even d then
    if 3 * n / 4 ≤ i.val then
      (n * d + 1) + (n - 1 - i.val)
    else if i.val < n / 4 then
      (n * d + 1 + n / 4) + (n / 4 - 1 - i.val)
    else
      (n * d + 1 + n / 2) + (i.val - n / 4)
  else
    if n / 4 ≤ i.val ∧ i.val < 3 * n / 4 then
      (n * d + 1) + (3 * n / 4 - 1 - i.val)
    else if i.val < n / 4 then
      (n * d + 1 + n / 2) + i.val
    else
      (n * d + 1 + 3 * n / 4) + (i.val - 3 * n / 4)

/-- Definitional expansion of `franklinLeftHalfEntry`. -/
lemma franklinLeftHalfEntry_def (n d : ℕ) (i : Fin n) :
    franklinLeftHalfEntry n d i =
      if Even d then
        if 3 * n / 4 ≤ i.val then
          (n * d + 1) + (n - 1 - i.val)
        else if i.val < n / 4 then
          (n * d + 1 + n / 4) + (n / 4 - 1 - i.val)
        else
          (n * d + 1 + n / 2) + (i.val - n / 4)
      else
        if n / 4 ≤ i.val ∧ i.val < 3 * n / 4 then
          (n * d + 1) + (3 * n / 4 - 1 - i.val)
        else if i.val < n / 4 then
          (n * d + 1 + n / 2) + i.val
        else
          (n * d + 1 + 3 * n / 4) + (i.val - 3 * n / 4) := by
  unfold franklinLeftHalfEntry; rfl

/-- Partial left side of the `N - i` Franklin construction (`some v` in populated cells, `none`
in empty cells and on the right half). -/
def franklinLeftPartial (n : ℕ) : Matrix (Fin n) (Fin n) (Option ℕ) :=
  fun i j ↦
    if j.val < n / 2 then
      let d := if j.val < n / 4 then n / 4 - 1 - j.val else j.val - n / 4
      if (j.val < n / 4 ↔ Odd i.val) then some (franklinLeftHalfEntry n d i) else none
    else
      none

/-- Definitional expansion of `franklinLeftPartial`. -/
lemma franklinLeftPartial_def (n : ℕ) (i j : Fin n) :
    franklinLeftPartial n i j =
      if j.val < n / 2 then
        let d := if j.val < n / 4 then n / 4 - 1 - j.val else j.val - n / 4
        if (j.val < n / 4 ↔ Odd i.val) then some (franklinLeftHalfEntry n d i) else none
      else
        none := by
  unfold franklinLeftPartial; rfl

/-- Completed left side of the `N - i` Franklin construction after filling empty cells with
`magicPairSum n - x` from the equidistant column of the left side. -/
def franklinLeftSide (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦
    if hj : j.val < n / 2 then
      match franklinLeftPartial n i j with
      | some v => v
      | none =>
          magicPairSum n -
            (franklinLeftPartial n i ⟨n / 2 - 1 - j.val, by have := j.isLt; omega⟩).getD 0
    else
      0

/-- Definitional expansion of `franklinLeftSide`. -/
lemma franklinLeftSide_def (n : ℕ) (i j : Fin n) :
    franklinLeftSide n i j =
      if hj : j.val < n / 2 then
        match franklinLeftPartial n i j with
        | some v => v
        | none =>
            magicPairSum n -
              (franklinLeftPartial n i ⟨n / 2 - 1 - j.val, by have := j.isLt; omega⟩).getD 0
      else
        0 := by
  unfold franklinLeftSide; rfl

/-- Full `n × n` Franklin square constructed by the `N - i` algorithm (deriving the right side
from the left side by swapping its first and last `n / 4` columns and adding/subtracting
`n ^ 2 / 4`). -/
def franklinSquareAlgo1 (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦
    if hj : j.val < n / 2 then
      franklinLeftSide n i j
    else
      let j' := j.val - n / 2
      let jswap := if j' < n / 4 then j' + n / 4 else j' - n / 4
      let leftVal := franklinLeftSide n i
        ⟨jswap, by dsimp only [jswap, j']; have := j.isLt; split_ifs <;> omega⟩
      if (Even i.val ↔ j' < n / 4) then
        leftVal + n ^ 2 / 4
      else
        leftVal - n ^ 2 / 4

/-- Definitional expansion of `franklinSquareAlgo1`. -/
lemma franklinSquareAlgo1_def (n : ℕ) (i j : Fin n) :
    franklinSquareAlgo1 n i j =
      if hj : j.val < n / 2 then
        franklinLeftSide n i j
      else
        let j' := j.val - n / 2
        let jswap := if j' < n / 4 then j' + n / 4 else j' - n / 4
        let leftVal := franklinLeftSide n i
          ⟨jswap, by dsimp only [jswap, j']; have := j.isLt; split_ifs <;> omega⟩
        if (Even i.val ↔ j' < n / 4) then
          leftVal + n ^ 2 / 4
        else
          leftVal - n ^ 2 / 4 := by
  unfold franklinSquareAlgo1; rfl

/-- Direct partial pass on the right side (`n / 2 ≤ j.val`), working inward from the outer
columns of the right side with starting offset `n ^ 2 / 4`. -/
def franklinRightPartial (n : ℕ) : Matrix (Fin n) (Fin n) (Option ℕ) :=
  fun i j ↦
    if n / 2 ≤ j.val then
      let j' := j.val - n / 2
      let dR := if j' < n / 4 then n / 4 - 1 - j' else j' - n / 4
      let d := (n / 4 - 1) - dR
      if (j' < n / 4 ↔ Even i.val) then
        some (franklinLeftHalfEntry n d i + n ^ 2 / 4)
      else
        none
    else
      none

/-- Definitional expansion of `franklinRightPartial`. -/
lemma franklinRightPartial_def (n : ℕ) (i j : Fin n) :
    franklinRightPartial n i j =
      if n / 2 ≤ j.val then
        let j' := j.val - n / 2
        let dR := if j' < n / 4 then n / 4 - 1 - j' else j' - n / 4
        let d := (n / 4 - 1) - dR
        if (j' < n / 4 ↔ Even i.val) then
          some (franklinLeftHalfEntry n d i + n ^ 2 / 4)
        else
          none
      else
        none := by
  unfold franklinRightPartial; rfl

/-- Direct completed right side obtained by filling empty right-side cells with
`magicPairSum n - x` from the equidistant right-side column. -/
def franklinRightDirect (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦
    if hj : n / 2 ≤ j.val then
      let j' := j.val - n / 2
      match franklinRightPartial n i j with
      | some v => v
      | none =>
          magicPairSum n -
            (franklinRightPartial n i ⟨n / 2 + (n / 2 - 1 - j'), by have := j.isLt; omega⟩).getD 0
    else
      0

/-- Definitional expansion of `franklinRightDirect`. -/
lemma franklinRightDirect_def (n : ℕ) (i j : Fin n) :
    franklinRightDirect n i j =
      if hj : n / 2 ≤ j.val then
        let j' := j.val - n / 2
        match franklinRightPartial n i j with
        | some v => v
        | none =>
            magicPairSum n -
              (franklinRightPartial n i ⟨n / 2 + (n / 2 - 1 - j'), by have := j.isLt; omega⟩).getD 0
      else
        0 := by
  unfold franklinRightDirect; rfl

private lemma franklinLeftSide_eval {n : ℕ} (hn : 4 ∣ n) (i j : Fin n) (hj : j.val < n / 2) :
    let d := if j.val < n / 4 then n / 4 - 1 - j.val else j.val - n / 4
    franklinLeftSide n i j =
      if (j.val < n / 4 ↔ Odd i.val) then
        franklinLeftHalfEntry n d i
      else
        magicPairSum n - franklinLeftHalfEntry n d i := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinLeftSide_def, dite_eq_left hj, franklinLeftPartial_def, ite_eq_left hj]
  dsimp only
  by_cases h1 : (j.val < 4 * k / 4 ↔ Odd i.val)
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1, franklinLeftPartial_def]
    have hj' : 4 * k / 2 - 1 - j.val < 4 * k / 2 := by omega
    rw [ite_eq_left hj']
    dsimp only
    have h2 : (4 * k / 2 - 1 - j.val < 4 * k / 4 ↔ Odd i.val) := by
      rw [Nat.odd_iff] at h1 ⊢; constructor <;> intro _ <;> omega
    have hd :
        (if 4 * k / 2 - 1 - j.val < 4 * k / 4 then
          4 * k / 4 - 1 - (4 * k / 2 - 1 - j.val)
        else
          (4 * k / 2 - 1 - j.val) - 4 * k / 4) =
        (if j.val < 4 * k / 4 then 4 * k / 4 - 1 - j.val else j.val - 4 * k / 4) := by
      split_ifs <;> omega
    rw [ite_eq_left h2, hd]
    rfl

private lemma two_pow_decomp {r : ℕ} (hr : 3 ≤ r) : ∃ m : ℕ, 1 ≤ m ∧ 2 ^ r = 8 * m := by
  rcases eight_dvd_two_pow hr with ⟨m, hnm⟩
  have hpos : 0 < 2 ^ r := pow_pos (by decide) r
  exact ⟨m, by omega, hnm⟩

/-- The direct inward right-side construction agrees with Step 3 of Algorithm 2.1 for all
`n = 2 ^ r` (`r ≥ 3`). -/
theorem franklinRightDirect_eq_right_side {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hj : (2 ^ r) / 2 ≤ j.val) :
    franklinRightDirect (2 ^ r) i j = franklinSquareAlgo1 (2 ^ r) i j := by
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  rcases two_pow_decomp hr with ⟨m, hm, hnm⟩
  have hnot : ¬ (j.val < 2 ^ r / 2) := by omega
  rw [franklinRightDirect_def, dite_eq_left hj, franklinSquareAlgo1_def, dite_eq_right hnot,
    franklinRightPartial_def, ite_eq_left hj]
  dsimp only
  set j' := j.val - 2 ^ r / 2
  set dR := if j' < 2 ^ r / 4 then 2 ^ r / 4 - 1 - j' else j' - 2 ^ r / 4
  set d := 2 ^ r / 4 - 1 - dR
  set jswap := if j' < 2 ^ r / 4 then j' + 2 ^ r / 4 else j' - 2 ^ r / 4
  have hjswapLt : jswap < 2 ^ r / 2 := by dsimp only [jswap, j']; split_ifs <;> omega
  rw [franklinLeftSide_eval hn4 i ⟨jswap, by omega⟩ hjswapLt]
  dsimp only
  have hdEq :
      (if jswap < 2 ^ r / 4 then 2 ^ r / 4 - 1 - jswap else jswap - 2 ^ r / 4) = d := by
    dsimp only [d, dR, jswap]; split_ifs <;> omega
  rw [hdEq]
  have hCond1 : (jswap < 2 ^ r / 4 ↔ Odd i.val) ↔ (j' < 2 ^ r / 4 ↔ Even i.val) := by
    dsimp only [jswap]; rw [Nat.odd_iff, Nat.even_iff]; split_ifs <;> omega
  have hCond2 : (Even i.val ↔ j' < 2 ^ r / 4) ↔ (j' < 2 ^ r / 4 ↔ Even i.val) := Iff.comm
  by_cases h1 : (j' < 2 ^ r / 4 ↔ Even i.val)
  · rw [ite_eq_left h1, ite_eq_left (hCond1.mpr h1), ite_eq_left (hCond2.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hCond1.mp h1), ite_eq_right (mt hCond2.mp h1),
      franklinRightPartial_def]
    have hj2 : 2 ^ r / 2 ≤ 2 ^ r / 2 + (2 ^ r / 2 - 1 - j') := by omega
    rw [ite_eq_left hj2]
    dsimp only
    have hltEquiv :
        (2 ^ r / 2 + (2 ^ r / 2 - 1 - j')) - 2 ^ r / 2 < 2 ^ r / 4 ↔ ¬ (j' < 2 ^ r / 4) := by
      omega
    have h1' :
        ((2 ^ r / 2 + (2 ^ r / 2 - 1 - j')) - 2 ^ r / 2 < 2 ^ r / 4 ↔ Even i.val) := by
      rw [hltEquiv]
      exact ⟨fun hn ↦ Classical.not_not.mp fun he ↦ h1 ⟨fun hlt ↦ False.elim (hn hlt),
        fun he' ↦ False.elim (he he')⟩,
        fun he hlt ↦ h1 ⟨fun _ ↦ he, fun _ ↦ hlt⟩⟩
    have hd2 :
        2 ^ r / 4 - 1 -
          (if (2 ^ r / 2 + (2 ^ r / 2 - 1 - j')) - 2 ^ r / 2 < 2 ^ r / 4 then
            2 ^ r / 4 - 1 - ((2 ^ r / 2 + (2 ^ r / 2 - 1 - j')) - 2 ^ r / 2)
          else
            ((2 ^ r / 2 + (2 ^ r / 2 - 1 - j')) - 2 ^ r / 2) - 2 ^ r / 4) = d := by
      dsimp only [d, dR]; rw [hnm]; split_ifs <;> omega
    rw [ite_eq_left h1', hd2]
    dsimp only [Option.getD]
    omega

end Algorithm1

/-! ### Algorithm 2.2: Chadya and Chadaka Superimposition -/

section Algorithm2

/-- Seed column sequence of length `n` (`n = 2 ^ r`, `r ≥ 3`) generated by Step 1 of the
Chadya-Chadaka Franklin algorithm. -/
def franklinSeedCol (n : ℕ) (i : Fin n) : ℕ :=
  if i.val < n / 4 then
    n / 2 - i.val
  else if i.val < 3 * n / 4 then
    n / 4 + 1 + i.val
  else
    n - i.val

/-- Definitional expansion of `franklinSeedCol`. -/
lemma franklinSeedCol_def (n : ℕ) (i : Fin n) :
    franklinSeedCol n i =
      if i.val < n / 4 then
        n / 2 - i.val
      else if i.val < 3 * n / 4 then
        n / 4 + 1 + i.val
      else
        n - i.val := by
  unfold franklinSeedCol; rfl

/-- The Chadya square of the Franklin construction, alternating `franklinSeedCol n i` and
`n + 1 - franklinSeedCol n i` across columns according to row-column parity. -/
def franklinChadya (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦
    if i.val % 2 = j.val % 2 then
      franklinSeedCol n i
    else
      n + 1 - franklinSeedCol n i

/-- Definitional expansion of `franklinChadya`. -/
lemma franklinChadya_def (n : ℕ) :
    franklinChadya n = fun i j ↦
      if i.val % 2 = j.val % 2 then
        franklinSeedCol n i
      else
        n + 1 - franklinSeedCol n i := by
  unfold franklinChadya; rfl

/-- Entry evaluation of `franklinChadya`. -/
@[simp, grind =]
lemma franklinChadya_apply (n : ℕ) (i j : Fin n) :
    franklinChadya n i j =
      if i.val % 2 = j.val % 2 then
        franklinSeedCol n i
      else
        n + 1 - franklinSeedCol n i := by
  unfold franklinChadya; rfl

/-- Column block index `(j + 3 * (n / 4)) % n` used in the flipped Chadaka of a Franklin square. -/
def franklinBlockIdx (n j : ℕ) : ℕ := (j + 3 * (n / 4)) % n

/-- Definitional expansion of `franklinBlockIdx`. -/
lemma franklinBlockIdx_def (n j : ℕ) :
    franklinBlockIdx n j = (j + 3 * (n / 4)) % n := by
  unfold franklinBlockIdx; rfl

/-- The flipped Chadaka square of the Franklin construction. -/
def franklinFlippedChadaka (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦
    if Even i.val then
      franklinBlockIdx n j.val * n
    else
      (n - 1 - franklinBlockIdx n j.val) * n

/-- Definitional expansion of `franklinFlippedChadaka`. -/
lemma franklinFlippedChadaka_def (n : ℕ) :
    franklinFlippedChadaka n = fun i j ↦
      if Even i.val then
        franklinBlockIdx n j.val * n
      else
        (n - 1 - franklinBlockIdx n j.val) * n := by
  unfold franklinFlippedChadaka; rfl

/-- Entry evaluation of `franklinFlippedChadaka`. -/
@[simp, grind =]
lemma franklinFlippedChadaka_apply (n : ℕ) (i j : Fin n) :
    franklinFlippedChadaka n i j =
      if Even i.val then
        franklinBlockIdx n j.val * n
      else
        (n - 1 - franklinBlockIdx n j.val) * n := by
  unfold franklinFlippedChadaka; rfl

/-- The Chadaka square of the Franklin construction, obtained by horizontally reversing
`franklinFlippedChadaka`. -/
def franklinChadaka (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦ franklinFlippedChadaka n i (Fin.rev j)

/-- Definitional expansion of `franklinChadaka`. -/
lemma franklinChadaka_def (n : ℕ) :
    franklinChadaka n = fun i j ↦ franklinFlippedChadaka n i (Fin.rev j) := by
  unfold franklinChadaka; rfl

/-- Entry evaluation of `franklinChadaka`. -/
@[simp, grind =]
lemma franklinChadaka_apply (n : ℕ) (i j : Fin n) :
    franklinChadaka n i j = franklinFlippedChadaka n i (Fin.rev j) := by
  unfold franklinChadaka; rfl

/-- The `n × n` Franklin square constructed via Algorithm 2.2 as the superimposition
`franklinChadya n + franklinFlippedChadaka n`. -/
def franklinSquare (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  franklinChadya n + franklinFlippedChadaka n

/-- Definitional expansion of `franklinSquare`. -/
lemma franklinSquare_def (n : ℕ) :
    franklinSquare n = franklinChadya n + franklinFlippedChadaka n := by
  unfold franklinSquare; rfl

/-- Entry evaluation of `franklinSquare`. -/
@[simp, grind =]
lemma franklinSquare_apply (n : ℕ) (i j : Fin n) :
    franklinSquare n i j = franklinChadya n i j + franklinFlippedChadaka n i j := by
  unfold franklinSquare; rfl

end Algorithm2

/-! ### Equivalence of Algorithms 2.1 and 2.2 and Entry Bijectivity -/

section EquivalenceAndBijectivity

private lemma franklinLeftHalfEntry_eq_seedCol {n : ℕ} (hn : 4 ∣ n) (d : ℕ) (i : Fin n) :
    franklinLeftHalfEntry n d i =
      if Even d then
        d * n + franklinSeedCol n i
      else
        d * n + (n + 1 - franklinSeedCol n i) := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinLeftHalfEntry_def, franklinSeedCol_def]
  have hi : i.val < 4 * k := i.isLt
  have hmul : 4 * k * d = d * (4 * k) := Nat.mul_comm _ _
  rw [hmul]
  split_ifs <;> omega

private lemma franklinBlockIdx_eq {n : ℕ} (hn : 4 ∣ n) {j : ℕ} (hj : j < n) :
    franklinBlockIdx n j = if j < n / 4 then j + 3 * (n / 4) else j - n / 4 := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinBlockIdx_def]
  split_ifs with h
  · have hlt : j + 3 * (4 * k / 4) < 4 * k := by omega
    exact Nat.mod_eq_of_lt hlt
  · have heq : j + 3 * (4 * k / 4) = (j - 4 * k / 4) + 1 * (4 * k) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Bounds `1 ≤ franklinSeedCol n i ≤ n` whenever `4 ∣ n` and `0 < n`. -/
lemma franklinSeedCol_bounds {n : ℕ} (hn : 4 ∣ n) (hn0 : 0 < n) (i : Fin n) :
    1 ≤ franklinSeedCol n i ∧ franklinSeedCol n i ≤ n := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinSeedCol_def]
  have hi : i.val < 4 * k := i.isLt
  split_ifs <;> omega

private lemma franklinLeftSide_eq_franklinSquare_aux {m : ℕ} (hm : 1 ≤ m) (i j : Fin (8 * m))
    (hj : j.val < (8 * m) / 2) :
    franklinLeftSide (8 * m) i j = franklinSquare (8 * m) i j := by
  have hn4 : 4 ∣ 8 * m := ⟨2 * m, by ring⟩
  rw [franklinLeftSide_eval hn4 i j hj, franklinSquare_apply, franklinChadya_apply,
    franklinFlippedChadaka_apply]
  set d := if j.val < 8 * m / 4 then 8 * m / 4 - 1 - j.val else j.val - 8 * m / 4
  rw [franklinLeftHalfEntry_eq_seedCol hn4 d i, franklinBlockIdx_eq hn4 j.isLt, magicPairSum_def]
  have hs := franklinSeedCol_bounds hn4 (by omega) i
  have hjlt : j.val < 8 * m := j.isLt
  have hN : (8 * m) ^ 2 + 1 = (8 * m - 1) * (8 * m) + (8 * m + 1) := by
    zify [show 1 ≤ 8 * m by omega]; ring
  have hdBound : d ≤ 8 * m - 1 := by dsimp only [d]; split_ifs <;> omega
  have hdAdd : 8 * m - 1 - d + d = 8 * m - 1 := Nat.sub_add_cancel hdBound
  have hsAdd :
      8 * m + 1 - franklinSeedCol (8 * m) i + franklinSeedCol (8 * m) i = 8 * m + 1 :=
    Nat.sub_add_cancel (by omega)
  have hsub1 : (8 * m - 1) * (8 * m) + (8 * m + 1) -
      (d * (8 * m) + (8 * m + 1 - franklinSeedCol (8 * m) i)) =
      (8 * m - 1 - d) * (8 * m) + franklinSeedCol (8 * m) i := by
    conv_lhs => arg 1; rw [← hdAdd, ← hsAdd]
    have hring :
        (8 * m - 1 - d + d) * (8 * m) +
            (8 * m + 1 - franklinSeedCol (8 * m) i + franklinSeedCol (8 * m) i) =
          ((8 * m - 1 - d) * (8 * m) + franklinSeedCol (8 * m) i) +
            (d * (8 * m) + (8 * m + 1 - franklinSeedCol (8 * m) i)) := by ring
    rw [hring]; exact Nat.add_sub_cancel _ _
  have hsub2 : (8 * m - 1) * (8 * m) + (8 * m + 1) -
      (d * (8 * m) + franklinSeedCol (8 * m) i) =
      (8 * m - 1 - d) * (8 * m) + (8 * m + 1 - franklinSeedCol (8 * m) i) := by
    conv_lhs => arg 1; rw [← hdAdd, ← hsAdd]
    have hring :
        (8 * m - 1 - d + d) * (8 * m) +
            (8 * m + 1 - franklinSeedCol (8 * m) i + franklinSeedCol (8 * m) i) =
          ((8 * m - 1 - d) * (8 * m) + (8 * m + 1 - franklinSeedCol (8 * m) i)) +
            (d * (8 * m) + franklinSeedCol (8 * m) i) := by ring
    rw [hring]; exact Nat.add_sub_cancel _ _
  simp only [Nat.even_iff, Nat.odd_iff]
  by_cases hj4 : j.val < 8 * m / 4
  · simp only [hj4, ↓reduceIte, true_iff]
    have hd : d = 8 * m / 4 - 1 - j.val := ite_eq_left hj4
    split_ifs <;>
      (try rw [hN, hsub1]) <;>
      (try rw [hN, hsub2]) <;>
      rw [hd] at * <;>
      clear hsub1 hsub2 hdBound hdAdd hN hd d <;>
      first
      | omega
      | (rw [add_comm]; congr 1; congr 1; omega)
  · simp only [hj4, ↓reduceIte, false_iff]
    have hd : d = j.val - 8 * m / 4 := ite_eq_right hj4
    split_ifs <;>
      (try rw [hN, hsub1]) <;>
      (try rw [hN, hsub2]) <;>
      rw [hd] at * <;>
      clear hsub1 hsub2 hdBound hdAdd hN hd d <;>
      omega

private lemma franklinSquareAlgo1_eq_franklinSquare_aux {m : ℕ} (hm : 1 ≤ m) :
    franklinSquareAlgo1 (8 * m) = franklinSquare (8 * m) := by
  have hn4 : 4 ∣ 8 * m := ⟨2 * m, by ring⟩
  ext i j
  rw [franklinSquareAlgo1_def]
  by_cases hj : j.val < 8 * m / 2
  · rw [dite_eq_left hj]
    exact franklinLeftSide_eq_franklinSquare_aux hm i j hj
  · rw [dite_eq_right hj]
    dsimp only
    set j' := j.val - 8 * m / 2
    set jswap := if j' < 8 * m / 4 then j' + 8 * m / 4 else j' - 8 * m / 4
    have hjswapLt : jswap < 8 * m / 2 := by dsimp only [jswap, j']; split_ifs <;> omega
    rw [franklinLeftSide_eq_franklinSquare_aux hm i ⟨jswap, by omega⟩ hjswapLt]
    simp only [franklinSquare_apply, franklinChadya_apply, franklinFlippedChadaka_apply]
    rw [franklinBlockIdx_eq hn4 (by omega), franklinBlockIdx_eq hn4 j.isLt]
    have hjlt : j.val < 8 * m := j.isLt
    have hEvenI : Even i.val ↔ i.val % 2 = 0 := Nat.even_iff
    have hQuarter : (8 * m) ^ 2 / 4 = (2 * m) * (8 * m) := by
      have : (8 * m) ^ 2 = 4 * ((2 * m) * (8 * m)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hQuarter]
    by_cases hj'4 : j' < 8 * m / 4
    · have hjs : jswap = j' + 8 * m / 4 := ite_eq_left hj'4
      have hswapGe : ¬ (jswap < 8 * m / 4) := by omega
      have hjGe : ¬ (j.val < 8 * m / 4) := by omega
      have hpar : jswap % 2 = j.val % 2 := by omega
      have hj'4' : j.val - 8 * m / 2 < 8 * m / 4 := hj'4
      by_cases hi2 : i.val % 2 = 0
      · simp only [hEvenI, hswapGe, hjGe, hpar, hj'4', hi2, ↓reduceIte]
        have hb : (jswap - 8 * m / 4) + 2 * m = j.val - 8 * m / 4 := by omega
        rw [← hb]; ring
      · simp only [hEvenI, hswapGe, hjGe, hpar, hj'4', hi2, ↓reduceIte, false_iff,
          not_true_eq_false]
        have hb : 8 * m - 1 - (jswap - 8 * m / 4) = (8 * m - 1 - (j.val - 8 * m / 4)) + 2 * m := by
          omega
        have hdist : ((8 * m - 1 - (j.val - 8 * m / 4)) + 2 * m) * (8 * m) =
            (8 * m - 1 - (j.val - 8 * m / 4)) * (8 * m) + 2 * m * (8 * m) := by ring
        rw [hb, hdist, ← add_assoc, Nat.add_sub_cancel]
    · have hjs : jswap = j' - 8 * m / 4 := ite_eq_right hj'4
      have hswapLt : jswap < 8 * m / 4 := by omega
      have hjGe : ¬ (j.val < 8 * m / 4) := by omega
      have hpar : jswap % 2 = j.val % 2 := by omega
      have hj'4' : ¬ (j.val - 8 * m / 2 < 8 * m / 4) := hj'4
      by_cases hi2 : i.val % 2 = 0
      · simp only [hEvenI, hswapLt, hjGe, hpar, hj'4', hi2, ↓reduceIte, true_iff]
        have hb : jswap + 3 * (8 * m / 4) = (j.val - 8 * m / 4) + 2 * m := by omega
        have hdist : ((j.val - 8 * m / 4) + 2 * m) * (8 * m) =
            (j.val - 8 * m / 4) * (8 * m) + 2 * m * (8 * m) := by ring
        rw [hb, hdist, ← add_assoc, Nat.add_sub_cancel]
      · simp only [hEvenI, hswapLt, hjGe, hpar, hj'4', hi2, ↓reduceIte]
        have hb : (8 * m - 1 - (jswap + 3 * (8 * m / 4))) + 2 * m =
            8 * m - 1 - (j.val - 8 * m / 4) := by omega
        rw [← hb]; ring

/-- Algorithm 2.1 (`franklinSquareAlgo1`) and Algorithm 2.2 (`franklinSquare`) produce the exact
same `n × n` matrix for every `n = 2 ^ r` (`r ≥ 3`). -/
theorem franklinSquareAlgo1_eq_franklinSquare {r : ℕ} (hr : 3 ≤ r) :
    franklinSquareAlgo1 (2 ^ r) = franklinSquare (2 ^ r) := by
  rcases two_pow_decomp hr with ⟨m, hm, hnm⟩
  rw [hnm]
  exact franklinSquareAlgo1_eq_franklinSquare_aux hm

/-- Injectivity of `franklinSeedCol n` whenever `4 ∣ n`. -/
lemma franklinSeedCol_injective {n : ℕ} (hn : 4 ∣ n) :
    Function.Injective (franklinSeedCol n) := by
  rcases hn with ⟨k, rfl⟩
  intro i₁ i₂ hEq
  rw [franklinSeedCol_def, franklinSeedCol_def] at hEq
  have h1 : i₁.val < 4 * k := i₁.isLt
  have h2 : i₂.val < 4 * k := i₂.isLt
  ext
  split_ifs at hEq <;> omega

/-- Bounds `1 ≤ franklinChadya n i j ≤ n` whenever `4 ∣ n` and `0 < n`. -/
lemma franklinChadya_bounds {n : ℕ} (hn : 4 ∣ n) (hn0 : 0 < n) (i j : Fin n) :
    1 ≤ franklinChadya n i j ∧ franklinChadya n i j ≤ n := by
  have hb := franklinSeedCol_bounds hn hn0 i
  rw [franklinChadya_apply]
  split_ifs <;> omega

/-- Upper bound `franklinBlockIdx n j < n` whenever `0 < n`. -/
lemma franklinBlockIdx_lt {n : ℕ} (hn0 : 0 < n) (j : ℕ) :
    franklinBlockIdx n j < n :=
  Nat.mod_lt _ hn0

/-- Every entry of `franklinSquare (2 ^ r)` (`r ≥ 3`) lies in `{1, ..., (2 ^ r) ^ 2}`. -/
theorem franklinSquare_entry_bounds {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r)) :
    1 ≤ franklinSquare (2 ^ r) i j ∧ franklinSquare (2 ^ r) i j ≤ (2 ^ r) ^ 2 := by
  have hn0 : 0 < 2 ^ r := pow_pos (by decide) r
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hc := franklinChadya_bounds hn4 hn0 i j
  have hb := franklinBlockIdx_lt hn0 j.val
  have hsq : (2 ^ r) ^ 2 = 2 ^ r + (2 ^ r - 1) * 2 ^ r := by
    cases h : 2 ^ r with
    | zero => omega
    | succ m => simp [sq]; ring
  rw [franklinSquare_apply, franklinFlippedChadaka_apply]
  split_ifs
  · have hmul := Nat.mul_le_mul_right (2 ^ r)
      (show franklinBlockIdx (2 ^ r) j.val ≤ 2 ^ r - 1 by omega)
    omega
  · have hmul := Nat.mul_le_mul_right (2 ^ r)
      (show 2 ^ r - 1 - franklinBlockIdx (2 ^ r) j.val ≤ 2 ^ r - 1 by omega)
    omega

/-- Every integer in `{1, ..., (2 ^ r) ^ 2}` appears exactly once in `franklinSquare (2 ^ r)`
(`r ≥ 3`). -/
theorem franklinSquare_isEntryBijection {r : ℕ} (hr : 3 ≤ r) :
    IsEntryBijection (franklinSquare (2 ^ r)) := by
  rw [isEntryBijection_iff_bounds_injective]
  refine ⟨franklinSquare_entry_bounds hr, ?_⟩
  have hn0 : 0 < 2 ^ r := pow_pos (by decide) r
  have hn8 : 8 ∣ 2 ^ r := eight_dvd_two_pow hr
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  dsimp only at hEq
  rw [franklinSquare_apply, franklinSquare_apply] at hEq
  have hc1 := franklinChadya_bounds hn4 hn0 i₁ j₁
  have hc2 := franklinChadya_bounds hn4 hn0 i₂ j₂
  set b₁ := if Even i₁.val then franklinBlockIdx (2 ^ r) j₁.val
    else 2 ^ r - 1 - franklinBlockIdx (2 ^ r) j₁.val
  set b₂ := if Even i₂.val then franklinBlockIdx (2 ^ r) j₂.val
    else 2 ^ r - 1 - franklinBlockIdx (2 ^ r) j₂.val
  have hMod : (franklinChadya (2 ^ r) i₁ j₁ - 1) + b₁ * 2 ^ r =
      (franklinChadya (2 ^ r) i₂ j₂ - 1) + b₂ * 2 ^ r := by
    have h1 : franklinFlippedChadaka (2 ^ r) i₁ j₁ = b₁ * 2 ^ r := by
      dsimp only [b₁]; rw [franklinFlippedChadaka_apply]; split_ifs <;> rfl
    have h2 : franklinFlippedChadaka (2 ^ r) i₂ j₂ = b₂ * 2 ^ r := by
      dsimp only [b₂]; rw [franklinFlippedChadaka_apply]; split_ifs <;> rfl
    omega
  have hcEq : franklinChadya (2 ^ r) i₁ j₁ = franklinChadya (2 ^ r) i₂ j₂ := by
    have hDiv := congrArg (· % 2 ^ r) hMod
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hDiv
    omega
  have hbEq : b₁ = b₂ := Nat.mul_right_cancel hn0 (by omega)
  have hBlkParity : ∀ (i j : Fin (2 ^ r)),
      (if Even i.val then franklinBlockIdx (2 ^ r) j.val
        else 2 ^ r - 1 - franklinBlockIdx (2 ^ r) j.val) % 2 = (i.val + j.val) % 2 := by
    intro i j
    rcases hn8 with ⟨m, hnm⟩
    rw [franklinBlockIdx_eq hn4 j.isLt]
    have hEvenI : Even i.val ↔ i.val % 2 = 0 := Nat.even_iff
    by_cases hi2 : i.val % 2 = 0 <;> simp only [hEvenI, hi2, ↓reduceIte] <;>
      split_ifs <;> omega
  have hParSum : (i₁.val + j₁.val) % 2 = (i₂.val + j₂.val) % 2 := by
    have h1 := hBlkParity i₁ j₁
    have h2 := hBlkParity i₂ j₂
    dsimp only [b₁, b₂] at hbEq
    omega
  have hSeedEq : franklinSeedCol (2 ^ r) i₁ = franklinSeedCol (2 ^ r) i₂ := by
    rw [franklinChadya_apply, franklinChadya_apply] at hcEq
    have hs1 := franklinSeedCol_bounds hn4 hn0 i₁
    have hs2 := franklinSeedCol_bounds hn4 hn0 i₂
    split_ifs at hcEq <;> omega
  have hiEq : i₁ = i₂ := franklinSeedCol_injective hn4 hSeedEq
  subst hiEq
  have hBlkIdxEq : franklinBlockIdx (2 ^ r) j₁.val = franklinBlockIdx (2 ^ r) j₂.val := by
    have hlt1 := franklinBlockIdx_lt hn0 j₁.val
    have hlt2 := franklinBlockIdx_lt hn0 j₂.val
    dsimp only [b₁, b₂] at hbEq
    split_ifs at hbEq <;> omega
  have hjEq : j₁ = j₂ := by
    ext
    rw [franklinBlockIdx_eq hn4 j₁.isLt, franklinBlockIdx_eq hn4 j₂.isLt] at hBlkIdxEq
    have h1 : j₁.val < 2 ^ r := j₁.isLt
    have h2 : j₂.val < 2 ^ r := j₂.isLt
    split_ifs at hBlkIdxEq <;> omega
  subst hjEq
  rfl

end EquivalenceAndBijectivity

/-! ### Symmetry and Pair-Sum Identities for Chadya, Chadaka, and Franklin Squares -/

section SymmetryIdentities

/-- Horizontal reflection identity for `franklinBlockIdx`. -/
lemma franklinBlockIdx_rev {n : ℕ} (hn : 4 ∣ n) {j : ℕ} (hj : j < n) :
    franklinBlockIdx n (n - (j + 1)) =
      if j < n / 4 ∨ 3 * n / 4 ≤ j then
        (n - 1 + n / 2) - franklinBlockIdx n j
      else
        (n / 2 - 1) - franklinBlockIdx n j := by
  rw [franklinBlockIdx_eq hn (by omega), franklinBlockIdx_eq hn hj]
  rcases hn with ⟨k, rfl⟩
  split_ifs <;> omega

/-- Horizontal pair sum across `Fin.rev j` in `franklinChadya`. -/
lemma franklinChadya_horizontal_pair {n : ℕ} (hn : 2 ∣ n) (hn0 : 0 < n) (i j : Fin n) :
    franklinChadya n i j + franklinChadya n i (Fin.rev j) = n + 1 := by
  rcases hn with ⟨k, rfl⟩
  have hb : franklinSeedCol (2 * k) i ≤ 2 * k := by
    rw [franklinSeedCol_def]
    have hi : i.val < 2 * k := i.isLt
    split_ifs <;> omega
  rw [franklinChadya_apply, franklinChadya_apply, Fin.val_rev]
  have hj : j.val < 2 * k := j.isLt
  split_ifs <;> omega

/-- Vertical pair sum across `Fin.rev i` in `franklinChadya`. -/
lemma franklinChadya_vertical_pair {n : ℕ} (hn : 4 ∣ n) (hn0 : 0 < n) (i j : Fin n) :
    franklinChadya n i j + franklinChadya n (Fin.rev i) j =
      if i.val % 2 = j.val % 2 then
        n + 1 + franklinSeedCol n i - franklinSeedCol n (Fin.rev i)
      else
        n + 1 + franklinSeedCol n (Fin.rev i) - franklinSeedCol n i := by
  have hb1 := franklinSeedCol_bounds hn hn0 i
  have hb2 := franklinSeedCol_bounds hn hn0 (Fin.rev i)
  rcases hn with ⟨k, rfl⟩
  rw [franklinChadya_apply, franklinChadya_apply, Fin.val_rev]
  have hi : i.val < 4 * k := i.isLt
  split_ifs <;> omega

/-- Horizontal pair sum across `Fin.rev j` in `franklinFlippedChadaka`. -/
lemma franklinFlippedChadaka_horizontal_pair {n : ℕ} (hn : 4 ∣ n) (hn0 : 0 < n) (i j : Fin n) :
    franklinFlippedChadaka n i j + franklinFlippedChadaka n i (Fin.rev j) =
      if (Even i.val ↔ (j.val < n / 4 ∨ 3 * n / 4 ≤ j.val)) then
        (n - 1) * n + n ^ 2 / 2
      else
        (n - 1) * n - n ^ 2 / 2 := by
  have hb1 := franklinBlockIdx_lt hn0 j.val
  have hbEq := franklinBlockIdx_eq hn j.isLt
  rw [franklinFlippedChadaka_apply, franklinFlippedChadaka_apply, Fin.val_rev,
    franklinBlockIdx_rev hn j.isLt]
  rcases hn with ⟨k, rfl⟩
  have hsq : (4 * k) ^ 2 / 2 = 2 * k * (4 * k) := by
    have : (4 * k) ^ 2 = 2 * (2 * k * (4 * k)) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  have hdiv2 : 4 * k / 2 = 2 * k := by omega
  rw [hsq, hdiv2]
  have hle : 2 * k * (4 * k) ≤ (4 * k - 1) * (4 * k) := Nat.mul_le_mul_right _ (by omega)
  have hjlt : j.val < 4 * k := j.isLt
  by_cases hEven : Even i.val <;>
    by_cases hOuter : (j.val < 4 * k / 4 ∨ 3 * (4 * k) / 4 ≤ j.val)
  · simp only [hOuter, ↓reduceIte, hEven, iff_self]
    zify [show 1 ≤ 4 * k by omega, show franklinBlockIdx (4 * k) j.val ≤ 4 * k - 1 + 2 * k by omega]
    ring
  · have hbMid : franklinBlockIdx (4 * k) j.val ≤ 2 * k - 1 := by split_ifs at hbEq <;> omega
    simp only [hOuter, ↓reduceIte, hEven, true_iff]
    zify [hle, show 1 ≤ 2 * k by omega, show 1 ≤ 4 * k by omega, hbMid]; ring
  · have hbOuter : (4 * k - 1 + 2 * k) - franklinBlockIdx (4 * k) j.val ≤ 4 * k - 1 := by
      split_ifs at hbEq <;> omega
    simp only [hOuter, ↓reduceIte, hEven, false_iff, not_true_eq_false]
    zify [hle, show 1 ≤ 2 * k by omega, show 1 ≤ 4 * k by omega, hbOuter,
      show franklinBlockIdx (4 * k) j.val ≤ 4 * k - 1 by omega,
      show franklinBlockIdx (4 * k) j.val ≤ 4 * k - 1 + 2 * k by omega]; ring
  · have hbMid : franklinBlockIdx (4 * k) j.val ≤ 2 * k - 1 := by split_ifs at hbEq <;> omega
    simp only [hOuter, ↓reduceIte, hEven, iff_self]
    zify [show 1 ≤ 2 * k by omega, show 1 ≤ 4 * k by omega, hbMid,
      show franklinBlockIdx (4 * k) j.val ≤ 4 * k - 1 by omega,
      show 2 * k - 1 - franklinBlockIdx (4 * k) j.val ≤ 4 * k - 1 by omega]; ring

/-- Vertical pair sum across `Fin.rev i` in `franklinFlippedChadaka`. -/
lemma franklinFlippedChadaka_vertical_pair {n : ℕ} (hn : 2 ∣ n) (hn0 : 0 < n) (i j : Fin n) :
    franklinFlippedChadaka n i j + franklinFlippedChadaka n (Fin.rev i) j = (n - 1) * n := by
  have hb := franklinBlockIdx_lt hn0 j.val
  rcases hn with ⟨k, rfl⟩
  rw [franklinFlippedChadaka_apply, franklinFlippedChadaka_apply, Fin.val_rev]
  have hi : i.val < 2 * k := i.isLt
  have hEvenRev : Even (2 * k - (i.val + 1)) ↔ ¬ Even i.val := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  by_cases hEven : Even i.val
  · rw [ite_eq_left hEven, ite_eq_right (fun h ↦ hEvenRev.mp h hEven)]
    zify [show 1 ≤ 2 * k by omega, show franklinBlockIdx (2 * k) j.val ≤ 2 * k - 1 by omega]; ring
  · rw [ite_eq_right hEven, ite_eq_left (hEvenRev.mpr hEven)]
    zify [show 1 ≤ 2 * k by omega, show franklinBlockIdx (2 * k) j.val ≤ 2 * k - 1 by omega]; ring

/-- Horizontal pair sum across `Fin.rev j` in `franklinSquare`. -/
lemma franklinSquare_horizontal_pair {n : ℕ} (hn : 4 ∣ n) (hn0 : 0 < n) (i j : Fin n) :
    franklinSquare n i j + franklinSquare n i (Fin.rev j) =
      if (Even i.val ↔ (j.val < n / 4 ∨ 3 * n / 4 ≤ j.val)) then
        2 * magicPairSum n - halfSquarePlusOne n
      else
        halfSquarePlusOne n := by
  have h1 := franklinChadya_horizontal_pair (dvd_trans ⟨2, rfl⟩ hn) hn0 i j
  have h2 := franklinFlippedChadaka_horizontal_pair hn hn0 i j
  rw [franklinSquare_apply, franklinSquare_apply]
  have hRearrange :
      (franklinChadya n i j + franklinFlippedChadaka n i j) +
        (franklinChadya n i (Fin.rev j) + franklinFlippedChadaka n i (Fin.rev j)) =
      (franklinChadya n i j + franklinChadya n i (Fin.rev j)) +
        (franklinFlippedChadaka n i j + franklinFlippedChadaka n i (Fin.rev j)) := by ring
  rw [hRearrange, h1, h2, magicPairSum_def, halfSquarePlusOne_def]
  rcases hn with ⟨k, rfl⟩
  have hsq : (4 * k) ^ 2 / 2 = 2 * k * (4 * k) := by
    have : (4 * k) ^ 2 = 2 * (2 * k * (4 * k)) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [hsq]
  split_ifs <;>
    (zify [show 1 ≤ 4 * k by omega,
      show 2 * k * (4 * k) ≤ (4 * k - 1) * (4 * k) by exact Nat.mul_le_mul_right _ (by omega),
      show 2 * k * (4 * k) + 1 ≤ 2 * ((4 * k) ^ 2 + 1) by nlinarith]; ring)

/-- Vertical pair sum across `Fin.rev i` in `franklinSquare`. -/
lemma franklinSquare_vertical_pair {n : ℕ} (hn : 4 ∣ n) (hn0 : 0 < n) (i j : Fin n) :
    franklinSquare n i j + franklinSquare n (Fin.rev i) j =
      if i.val % 2 = j.val % 2 then
        magicPairSum n + franklinSeedCol n i - franklinSeedCol n (Fin.rev i)
      else
        magicPairSum n + franklinSeedCol n (Fin.rev i) - franklinSeedCol n i := by
  have hb1 := franklinSeedCol_bounds hn hn0 i
  have hb2 := franklinSeedCol_bounds hn hn0 (Fin.rev i)
  have h1 := franklinChadya_vertical_pair hn hn0 i j
  have h2 := franklinFlippedChadaka_vertical_pair (dvd_trans ⟨2, rfl⟩ hn) hn0 i j
  rw [franklinSquare_apply, franklinSquare_apply]
  have hRearrange :
      (franklinChadya n i j + franklinFlippedChadaka n i j) +
        (franklinChadya n (Fin.rev i) j + franklinFlippedChadaka n (Fin.rev i) j) =
      (franklinChadya n i j + franklinChadya n (Fin.rev i) j) +
        (franklinFlippedChadaka n i j + franklinFlippedChadaka n (Fin.rev i) j) := by ring
  rw [hRearrange, h1, h2, magicPairSum_def]
  have hId : (n + 1) + (n - 1) * n = n ^ 2 + 1 := by
    zify [show 1 ≤ n by omega]; ring
  split_ifs <;> omega

end SymmetryIdentities

end Papers.arxiv_2108_08915
