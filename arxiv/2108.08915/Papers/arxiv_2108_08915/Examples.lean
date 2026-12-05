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

public import Papers.arxiv_2108_08915.FranklinConstruction
public import Papers.arxiv_2108_08915.NarayanaProperties
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Concrete Square Examples and Errata Counterexamples

This module formalizes the named concrete squares (`N1`, `N2`, `F1`, `F2`, `F3`) from Section 1
and Example 3.2 (`newNarayana8`) from Section 3 of Maya Mohsin Ahmed, *Namaste Franklin, from the
magic squares of Narayana Pandita*, `arXiv:2108.08915v1`, together with genuine-carrier
counterexamples for statement discrepancies in the paper, all proved under standard Lean axioms.

## Main declarations

- Named squares from Section 1 (Tables 1–2, Examples 1.1, 1.2, 2.1, 3.1):
  `Papers.arxiv_2108_08915.narayanaN1`, `Papers.arxiv_2108_08915.narayanaN2`,
  `Papers.arxiv_2108_08915.franklinF1`, `Papers.arxiv_2108_08915.franklinF3`,
  `Papers.arxiv_2108_08915.franklinF2`, along with their Narayana, magic, Franklin,
  entry-bijection, algorithm-equivalence, and pandiagonal properties.
- Example 3.2: `Papers.arxiv_2108_08915.newNarayanaPartial8`,
  `Papers.arxiv_2108_08915.newNarayana8`, `Papers.arxiv_2108_08915.newNarayana8_eq_table`,
  and verification that `newNarayana8` is a Narayana square distinct from `N1` satisfying the
  additional half-row, half-column, and bend-diagonal properties.
- Genuine-carrier errata counterexamples:
  - `Papers.arxiv_2108_08915.franklinF2_refutes_pandiag_halfSq`: `F2` is a Franklin square whose
    pandiagonals sum to `M ± 8` (`252` and `268`), not `M ± n^2 / 2` (`228` and `292`).
  - `Papers.arxiv_2108_08915.panmagicFranklin8` and
    `Papers.arxiv_2108_08915.panmagicFranklin8_refutes_pandiag_halfSq`: an `8 × 8` matrix that is
    simultaneously a Franklin square, a Narayana square, and a traditional magic square
    (`leftPandiagSum = M`).
  - `Papers.arxiv_2108_08915.narayanaTranspose8`: the transpose of `N1`, which is a Narayana
    square failing all four additional properties of Corollary 3.1 and Lemma 3.2.
  - Pointwise Section 2–3 counterexamples: `Papers.arxiv_2108_08915.errata_franklin_adjRow_row5`,
    `Papers.arxiv_2108_08915.errata_franklin_equidist_horiz_row3`,
    `Papers.arxiv_2108_08915.errata_franklin_flippedChadaka_pair`,
    `Papers.arxiv_2108_08915.errata_narayana_adjRow_bottom_row5`,
    `Papers.arxiv_2108_08915.errata_narayana_halfRow_right_naive`,
    `Papers.arxiv_2108_08915.errata_narayana_equidist_horiz_q2`, and
    `Papers.arxiv_2108_08915.errata_narayana_equidist_vert_q2`.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`):
  - Section 1 (``): Tables 1–2 (``,
    ``), Examples 1.1–1.2 (``,
    ``), Definition 1.1, Definition 1.2, Proposition 1.1
    (``).
  - Section 2 (``): Lemma 2.1 (``),
    Lemma 2.2 (``), and the `F2` pandiagonal claim.
  - Section 3 (``): Lemma 3.1 (``),
    Corollary 3.1 (``), Lemma 3.2, and Example 3.2 (new `8 × 8` Narayana
    square).

## Formalization Notes

- Table 1 / Example 1.1 (`N1`): entry `(3, 6)` (1-indexed; `0`-indexed `(2, 5)`) is printed as `5`
  instead of `7 + 8 = 15` (`narayanaN1_row2_col5`).
- `F2` and Lemma 2.2: `F2` is a valid Franklin square whose pandiagonal sums equal `252` and `268`
  (`M ± 8`), refuting both the universal Lemma 2.2 claim (`M ± n^2 / 2`) and the specific claim
  about `F2` (`franklinF2_refutes_pandiag_halfSq`).
- Definition 1.1 vs non-magic claim: `panmagicFranklin8` satisfies `IsFranklinSquare`,
  `IsNarayanaSquare`, and `IsMagicSquare`.
- Corollary 3.1 and Lemma 3.2: `narayanaTranspose8` satisfies `IsNarayanaSquare` while failing all
  four half-line and bend-diagonal properties (`narayanaTranspose8_counterexample`).
- Lemma 2.1, Lemma 2.2 proof, and Lemma 3.1: pointwise sign, index, and offset discrepancies
  exhibited in `errata_franklin_*` and `errata_narayana_*`.
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Finite-Image Entry Bijection and Concrete Square Verification Helpers -/

section Helpers

private lemma isEntryBijection_of_finset_image {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : Finset.univ.image (fun p : Fin n × Fin n ↦ A p.1 p.2) = Finset.Icc 1 (n ^ 2)) :
    IsEntryBijection A := by
  rw [isEntryBijection_iff_bounds_injective]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hmem : A i j ∈ Finset.univ.image (fun p : Fin n × Fin n ↦ A p.1 p.2) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
    rw [h, Finset.mem_Icc] at hmem
    exact hmem
  · have hcard : (Finset.univ.image (fun p : Fin n × Fin n ↦ A p.1 p.2)).card =
        (Finset.univ : Finset (Fin n × Fin n)).card := by
      rw [h, Nat.card_Icc, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      omega
    have hinjOn : Set.InjOn (fun p : Fin n × Fin n ↦ A p.1 p.2)
        (Finset.univ : Finset (Fin n × Fin n)) :=
      Finset.card_image_iff.mp hcard
    intro p q hpq
    exact hinjOn (Finset.mem_univ p) (Finset.mem_univ q) hpq

private def findEntry8 (A : Matrix (Fin 8) (Fin 8) ℕ) (v : Fin 64) : Fin 8 × Fin 8 :=
  let coords : List (Fin 8 × Fin 8) :=
    (List.finRange 8).flatMap fun i ↦ (List.finRange 8).map fun j ↦ (i, j)
  (coords.find? fun p ↦ A p.1 p.2 == v.val + 1).getD (0, 0)

private lemma finset_image_eq_Icc_eight {A : Matrix (Fin 8) (Fin 8) ℕ}
    (hRange : ∀ p : Fin 8 × Fin 8, 1 ≤ A p.1 p.2 ∧ A p.1 p.2 ≤ 64)
    (hSurj : ∀ v : Fin 64, A (findEntry8 A v).1 (findEntry8 A v).2 = v.val + 1) :
    Finset.univ.image (fun p : Fin 8 × Fin 8 ↦ A p.1 p.2) = Finset.Icc 1 64 := by
  apply Finset.Subset.antisymm
  · rw [Finset.image_subset_iff]
    intro p _
    exact Finset.mem_Icc.mpr (hRange p)
  · intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx64⟩
    let v : Fin 64 := ⟨x - 1, by omega⟩
    have hv := hSurj v
    refine Finset.mem_image.mpr ⟨findEntry8 A v, Finset.mem_univ _, ?_⟩
    rw [hv]
    dsimp [v]
    omega

private lemma isFranklinSquare_eight_of {A : Matrix (Fin 8) (Fin 8) ℕ}
    (hRange : ∀ p : Fin 8 × Fin 8, 1 ≤ A p.1 p.2 ∧ A p.1 p.2 ≤ 64)
    (hSurj : ∀ v : Fin 64, A (findEntry8 A v).1 (findEntry8 A v).2 = v.val + 1)
    (hRow : ∀ i : Fin 8,
      leftHalfRowSum A i = magicSum 8 / 2 ∧ rightHalfRowSum A i = magicSum 8 / 2)
    (hCol : ∀ j : Fin 8,
      topHalfColSum A j = magicSum 8 / 2 ∧ bottomHalfColSum A j = magicSum 8 / 2)
    (hLR : ∀ c : Fin 8, leftBendDiagSum A c = magicSum 8 ∧ rightBendDiagSum A c = magicSum 8)
    (hTB : ∀ r : Fin 8, topBendDiagSum A r = magicSum 8 ∧ bottomBendDiagSum A r = magicSum 8)
    (hSub : ∀ i j : Fin 8, subSquare2x2Sum A i j = 2 * magicPairSum 8) :
    IsFranklinSquare A :=
  ⟨⟨3, le_rfl, rfl⟩,
    isEntryBijection_of_finset_image (finset_image_eq_Icc_eight hRange hSurj),
    hRow, hCol, hLR, hTB, hSub⟩

private lemma isNarayanaSquare_eight_of {A : Matrix (Fin 8) (Fin 8) ℕ}
    (hRange : ∀ p : Fin 8 × Fin 8, 1 ≤ A p.1 p.2 ∧ A p.1 p.2 ≤ 64)
    (hSurj : ∀ v : Fin 64, A (findEntry8 A v).1 (findEntry8 A v).2 = v.val + 1)
    (hRow : ∀ i : Fin 8, rowSum A i = magicSum 8)
    (hCol : ∀ j : Fin 8, colSum A j = magicSum 8)
    (hPan : ∀ c : Fin 8, leftPandiagSum A c = magicSum 8 ∧ rightPandiagSum A c = magicSum 8)
    (hSub : ∀ i j : Fin 8, subSquare2x2Sum A i j = 2 * magicPairSum 8) :
    IsNarayanaSquare A :=
  ⟨⟨3, le_rfl, rfl⟩,
    isEntryBijection_of_finset_image (finset_image_eq_Icc_eight hRange hSurj),
    hRow, hCol, hPan, hSub⟩

end Helpers

/-! ### Named Paper Squares (`Section 1`: Tables 1–2, Examples 1.1, 1.2, 2.1, 3.1) -/

section NamedSquares

/-- The `8 × 8` Narayana square `N1` constructed by the Chadya-Chadaka method. -/
def narayanaN1 : Matrix (Fin 8) (Fin 8) ℕ := narayanaSquare 8

/-- Definitional expansion of `narayanaN1`. -/
lemma narayanaN1_def : narayanaN1 = narayanaSquare 8 := by
  unfold narayanaN1; rfl

/-- `narayanaN1` satisfies the defining conditions of a Narayana square. -/
theorem narayanaN1_isNarayanaSquare : IsNarayanaSquare narayanaN1 := by
  rw [narayanaN1_def]
  exact narayanaSquare_isNarayanaSquare (r := 3) (n := 8) (by decide) rfl

/-- `narayanaN1` is a traditional magic square. -/
theorem narayanaN1_isMagicSquare : IsMagicSquare narayanaN1 :=
  narayanaN1_isNarayanaSquare.isMagicSquare

/-- The two-step `N - i` construction agrees with `narayanaN1` at order `8`. -/
theorem narayanaSquareAlgo1_eight_eq_narayanaN1 : narayanaSquareAlgo1 8 = narayanaN1 := by
  rw [narayanaN1_def]
  exact narayanaSquareAlgo1_eq_narayanaSquare (r := 3) (n := 8) (by decide) rfl

/-- At zero-indexed position `(2, 5)` (one-indexed `(3, 6)`), the Chadya entry `7` and flipped
Chadaka entry `8` sum to `15`, correcting the printed entry `5` in the source square display. -/
theorem narayanaN1_row2_col5 :
    narayanaChadya 8 2 5 + narayanaFlippedChadaka 8 2 5 = 15 ∧ narayanaN1 2 5 = 15 := by
  rw [narayanaN1_def]
  simp only [narayanaSquare_apply, narayanaChadya_apply, narayanaFlippedChadaka_apply,
    narayanaChadaka_apply]
  decide

/-- The `16 × 16` Narayana square `N2` constructed by the Chadya-Chadaka method. -/
def narayanaN2 : Matrix (Fin 16) (Fin 16) ℕ := narayanaSquare 16

/-- Definitional expansion of `narayanaN2`. -/
lemma narayanaN2_def : narayanaN2 = narayanaSquare 16 := by
  unfold narayanaN2; rfl

/-- `narayanaN2` satisfies the defining conditions of a Narayana square. -/
theorem narayanaN2_isNarayanaSquare : IsNarayanaSquare narayanaN2 := by
  rw [narayanaN2_def]
  exact narayanaSquare_isNarayanaSquare (r := 4) (n := 16) (by decide) rfl

/-- `narayanaN2` is a traditional magic square. -/
theorem narayanaN2_isMagicSquare : IsMagicSquare narayanaN2 :=
  narayanaN2_isNarayanaSquare.isMagicSquare

/-- The two-step `N - i` construction agrees with `narayanaN2` at order `16`. -/
theorem narayanaSquareAlgo1_sixteen_eq_narayanaN2 : narayanaSquareAlgo1 16 = narayanaN2 := by
  rw [narayanaN2_def]
  exact narayanaSquareAlgo1_eq_narayanaSquare (r := 4) (n := 16) (by decide) rfl

/-- Franklin's `8 × 8` square `F1` constructed by the Chadya-Chadaka Franklin construction. -/
def franklinF1 : Matrix (Fin 8) (Fin 8) ℕ := franklinSquare 8

/-- Definitional expansion of `franklinF1`. -/
lemma franklinF1_def : franklinF1 = franklinSquare 8 := by
  unfold franklinF1; rfl

/-- The `N - i` Franklin construction agrees with `franklinF1` at order `8`. -/
theorem franklinSquareAlgo1_eight_eq_franklinF1 : franklinSquareAlgo1 8 = franklinF1 := by
  rw [franklinF1_def]
  exact franklinSquareAlgo1_eq_franklinSquare (r := 3) (by decide)

/-- Every integer in `{1, ..., 64}` occurs exactly once in `franklinF1`. -/
theorem franklinF1_isEntryBijection : IsEntryBijection franklinF1 := by
  rw [franklinF1_def]
  exact franklinSquare_isEntryBijection (r := 3) (by decide)

/-- Franklin's `16 × 16` square `F3` constructed by the Chadya-Chadaka Franklin construction. -/
def franklinF3 : Matrix (Fin 16) (Fin 16) ℕ := franklinSquare 16

/-- Definitional expansion of `franklinF3`. -/
lemma franklinF3_def : franklinF3 = franklinSquare 16 := by
  unfold franklinF3; rfl

/-- The `N - i` Franklin construction agrees with `franklinF3` at order `16`. -/
theorem franklinSquareAlgo1_sixteen_eq_franklinF3 : franklinSquareAlgo1 16 = franklinF3 := by
  rw [franklinF3_def]
  exact franklinSquareAlgo1_eq_franklinSquare (r := 4) (by decide)

/-- Every integer in `{1, ..., 256}` occurs exactly once in `franklinF3`. -/
theorem franklinF3_isEntryBijection : IsEntryBijection franklinF3 := by
  rw [franklinF3_def]
  exact franklinSquare_isEntryBijection (r := 4) (by decide)

/-- Benjamin Franklin's other `8 × 8` square `F2`. -/
def franklinF2 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![17, 47, 30, 36, 21, 43, 26, 40],
      ![32, 34, 19, 45, 28, 38, 23, 41],
      ![33, 31, 46, 20, 37, 27, 42, 24],
      ![48, 18, 35, 29, 44, 22, 39, 25],
      ![49, 15, 62, 4, 53, 11, 58, 8],
      ![64, 2, 51, 13, 60, 6, 55, 9],
      ![1, 63, 14, 52, 5, 59, 10, 56],
      ![16, 50, 3, 61, 12, 54, 7, 57]]

/-- Definitional expansion of `franklinF2`. -/
lemma franklinF2_def :
    franklinF2 =
      Matrix.of
        ![![17, 47, 30, 36, 21, 43, 26, 40],
          ![32, 34, 19, 45, 28, 38, 23, 41],
          ![33, 31, 46, 20, 37, 27, 42, 24],
          ![48, 18, 35, 29, 44, 22, 39, 25],
          ![49, 15, 62, 4, 53, 11, 58, 8],
          ![64, 2, 51, 13, 60, 6, 55, 9],
          ![1, 63, 14, 52, 5, 59, 10, 56],
          ![16, 50, 3, 61, 12, 54, 7, 57]] := by
  unfold franklinF2; rfl

/-- `franklinF2` satisfies all defining conditions of an `8 × 8` Franklin square. -/
theorem franklinF2_isFranklinSquare : IsFranklinSquare franklinF2 := by
  rw [franklinF2_def]
  exact isFranklinSquare_eight_of (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `franklinF2` is distinct from `franklinF1`. -/
theorem franklinF2_ne_franklinF1 : franklinF2 ≠ franklinF1 := by
  intro h
  have h00 : franklinF2 0 0 = franklinF1 0 0 := congrFun (congrFun h 0) 0
  rw [franklinF2_def, franklinF1_def, franklinSquare_apply, franklinChadya_apply,
    franklinFlippedChadaka_apply, franklinSeedCol_def, franklinBlockIdx_def] at h00
  revert h00
  decide

/-- The main diagonal sum of `franklinF2` equals `252`. -/
theorem franklinF2_mainDiagSum : mainDiagSum franklinF2 = 252 := by
  rw [franklinF2_def]
  decide

/-- The anti-diagonal sum of `franklinF2` equals `268`. -/
theorem franklinF2_antiDiagSum : antiDiagSum franklinF2 = 268 := by
  rw [franklinF2_def]
  decide

/-- `franklinF2` is not a traditional magic square because its main diagonal sum `252` differs
from its row sum `260`. -/
theorem franklinF2_not_isMagicSquare : ¬ IsMagicSquare franklinF2 := by
  rintro ⟨M, hRow, _, hMain, _⟩
  have hr0 : rowSum franklinF2 0 = 260 := by
    rw [franklinF2_def]
    decide
  have h0 := hRow 0
  have hd := franklinF2_mainDiagSum
  omega

/-- Every left and right pandiagonal of `franklinF2` sums to `magicSum 8 - 8` (`252`) or
`magicSum 8 + 8` (`268`). -/
theorem franklinF2_pandiagSums :
    ∀ c : Fin 8,
      (leftPandiagSum franklinF2 c = magicSum 8 - 8 ∨
          leftPandiagSum franklinF2 c = magicSum 8 + 8) ∧
        (rightPandiagSum franklinF2 c = magicSum 8 - 8 ∨
          rightPandiagSum franklinF2 c = magicSum 8 + 8) := by
  rw [franklinF2_def]
  decide

/-- `franklinF2` is a Franklin square whose `0`-th left pandiagonal sums to `252`, refuting the
claim that every Franklin square (and `F2` specifically) has pandiagonal sums `M ± n ^ 2 / 2`. -/
theorem franklinF2_refutes_pandiag_halfSq :
    IsFranklinSquare franklinF2 ∧
      leftPandiagSum franklinF2 0 ≠ magicSum 8 - 8 ^ 2 / 2 ∧
      leftPandiagSum franklinF2 0 ≠ magicSum 8 + 8 ^ 2 / 2 := by
  refine ⟨franklinF2_isFranklinSquare, ?_, ?_⟩
  · rw [franklinF2_def]; decide
  · rw [franklinF2_def]; decide

end NamedSquares

/-! ### Example 3.2: New `8 × 8` Narayana Square -/

section NewNarayanaExample

/-- Step 1 partial `8 × 8` grid containing `{1, ..., 32}` for the modified `N - i` construction
starting at column `1` (one-indexed second column) of the last row. -/
def newNarayanaPartial8 : Matrix (Fin 8) (Fin 8) (Option ℕ) :=
  Matrix.of
    ![![none, none, none, none, some 28, some 5, some 12, some 21],
      ![some 27, some 6, some 11, some 22, none, none, none, none],
      ![none, none, none, none, some 26, some 7, some 10, some 23],
      ![some 25, some 8, some 9, some 24, none, none, none, none],
      ![none, none, none, none, some 29, some 4, some 13, some 20],
      ![some 30, some 3, some 14, some 19, none, none, none, none],
      ![none, none, none, none, some 31, some 2, some 15, some 18],
      ![some 32, some 1, some 16, some 17, none, none, none, none]]

/-- Definitional expansion of `newNarayanaPartial8`. -/
lemma newNarayanaPartial8_def :
    newNarayanaPartial8 =
      Matrix.of
        ![![none, none, none, none, some 28, some 5, some 12, some 21],
          ![some 27, some 6, some 11, some 22, none, none, none, none],
          ![none, none, none, none, some 26, some 7, some 10, some 23],
          ![some 25, some 8, some 9, some 24, none, none, none, none],
          ![none, none, none, none, some 29, some 4, some 13, some 20],
          ![some 30, some 3, some 14, some 19, none, none, none, none],
          ![none, none, none, none, some 31, some 2, some 15, some 18],
          ![some 32, some 1, some 16, some 17, none, none, none, none]] := by
  unfold newNarayanaPartial8; rfl

/-- Completed `8 × 8` Narayana square obtained from `newNarayanaPartial8` by filling empty cells
with `magicPairSum 8 - x` from the diagonally opposite quadrant cell `(i + 4, j + 4)`. -/
def newNarayana8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of fun i j ↦
    match newNarayanaPartial8 i j with
    | some v => v
    | none => magicPairSum 8 - (newNarayanaPartial8 (i + 4) (j + 4)).getD 0

/-- Definitional expansion of `newNarayana8`. -/
lemma newNarayana8_def :
    newNarayana8 =
      Matrix.of fun i j ↦
        match newNarayanaPartial8 i j with
        | some v => v
        | none => magicPairSum 8 - (newNarayanaPartial8 (i + 4) (j + 4)).getD 0 := by
  unfold newNarayana8; rfl

/-- `newNarayana8` agrees entrywise with the explicit `8 × 8` table after subtraction from `65`. -/
theorem newNarayana8_eq_table :
    newNarayana8 =
      Matrix.of
        ![![36, 61, 52, 45, 28, 5, 12, 21],
          ![27, 6, 11, 22, 35, 62, 51, 46],
          ![34, 63, 50, 47, 26, 7, 10, 23],
          ![25, 8, 9, 24, 33, 64, 49, 48],
          ![37, 60, 53, 44, 29, 4, 13, 20],
          ![30, 3, 14, 19, 38, 59, 54, 43],
          ![39, 58, 55, 42, 31, 2, 15, 18],
          ![32, 1, 16, 17, 40, 57, 56, 41]] := by
  ext i j
  rw [newNarayana8_def, newNarayanaPartial8_def]
  simp only [Matrix.of_apply]
  revert i j
  decide

/-- `newNarayana8` satisfies all defining conditions of an `8 × 8` Narayana square. -/
theorem newNarayana8_isNarayanaSquare : IsNarayanaSquare newNarayana8 := by
  rw [newNarayana8_eq_table]
  exact isNarayanaSquare_eight_of (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- `newNarayana8` is a traditional magic square. -/
theorem newNarayana8_isMagicSquare : IsMagicSquare newNarayana8 :=
  newNarayana8_isNarayanaSquare.isMagicSquare

/-- `newNarayana8` is distinct from `narayanaN1`. -/
theorem newNarayana8_ne_narayanaN1 : newNarayana8 ≠ narayanaN1 := by
  intro h
  have h00 : newNarayana8 0 0 = narayanaN1 0 0 := congrFun (congrFun h 0) 0
  rw [newNarayana8_eq_table, narayanaN1_def, narayanaSquare_apply, narayanaChadya_apply,
    narayanaFlippedChadaka_apply, narayanaChadaka_apply] at h00
  revert h00
  decide

/-- Half-row sums of `newNarayana8` equal either `(8 / 4) * halfSquarePlusOne 8` (`66`) or
`magicSum 8 - (8 / 4) * halfSquarePlusOne 8` (`194`). -/
theorem newNarayana8_halfRowSums :
    ∀ i : Fin 8,
      (leftHalfRowSum newNarayana8 i = (8 / 4) * halfSquarePlusOne 8 ∨
          leftHalfRowSum newNarayana8 i = magicSum 8 - (8 / 4) * halfSquarePlusOne 8) ∧
        (rightHalfRowSum newNarayana8 i = (8 / 4) * halfSquarePlusOne 8 ∨
          rightHalfRowSum newNarayana8 i = magicSum 8 - (8 / 4) * halfSquarePlusOne 8) := by
  rw [newNarayana8_eq_table]
  decide

/-- Half-column sums of `newNarayana8` equal `magicSum 8 / 2 ± 8 ^ 2 / 8` (`122` or `138`). -/
theorem newNarayana8_halfColSums :
    ∀ j : Fin 8,
      (topHalfColSum newNarayana8 j = magicSum 8 / 2 - 8 ^ 2 / 8 ∨
          topHalfColSum newNarayana8 j = magicSum 8 / 2 + 8 ^ 2 / 8) ∧
        (bottomHalfColSum newNarayana8 j = magicSum 8 / 2 - 8 ^ 2 / 8 ∨
          bottomHalfColSum newNarayana8 j = magicSum 8 / 2 + 8 ^ 2 / 8) := by
  rw [newNarayana8_eq_table]
  decide

/-- Left and right bend-diagonal sums of `newNarayana8` equal `magicSum 8 ± 8 / 2` (`256` or
`264`). -/
theorem newNarayana8_leftRightBendDiagSums :
    ∀ c : Fin 8,
      (leftBendDiagSum newNarayana8 c = magicSum 8 - 8 / 2 ∨
          leftBendDiagSum newNarayana8 c = magicSum 8 + 8 / 2) ∧
        (rightBendDiagSum newNarayana8 c = magicSum 8 - 8 / 2 ∨
          rightBendDiagSum newNarayana8 c = magicSum 8 + 8 / 2) := by
  rw [newNarayana8_eq_table]
  decide

/-- Top and bottom bend-diagonal sums of `newNarayana8` equal `magicSum 8 ± 8 ^ 2 / 2` (`228` or
`292`). -/
theorem newNarayana8_topBottomBendDiagSums :
    ∀ r : Fin 8,
      (topBendDiagSum newNarayana8 r = magicSum 8 - 8 ^ 2 / 2 ∨
          topBendDiagSum newNarayana8 r = magicSum 8 + 8 ^ 2 / 2) ∧
        (bottomBendDiagSum newNarayana8 r = magicSum 8 - 8 ^ 2 / 2 ∨
          bottomBendDiagSum newNarayana8 r = magicSum 8 + 8 ^ 2 / 2) := by
  rw [newNarayana8_eq_table]
  decide

end NewNarayanaExample

/-! ### Genuine-Carrier Errata Counterexamples (`Sections 1–3`) -/

section ErrataCounterexamples

/-- An `8 × 8` panmagic Franklin square serving as a genuine-carrier counterexample showing that
the defining conditions of a Franklin square neither exclude traditional magic squares nor force
pandiagonal sums to equal `M ± n ^ 2 / 2`. -/
def panmagicFranklin8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![10, 47, 50, 23, 26, 63, 34, 7],
      ![54, 19, 14, 43, 38, 3, 30, 59],
      ![15, 42, 55, 18, 31, 58, 39, 2],
      ![51, 22, 11, 46, 35, 6, 27, 62],
      ![12, 45, 52, 21, 28, 61, 36, 5],
      ![56, 17, 16, 41, 40, 1, 32, 57],
      ![13, 44, 53, 20, 29, 60, 37, 4],
      ![49, 24, 9, 48, 33, 8, 25, 64]]

/-- Definitional expansion of `panmagicFranklin8`. -/
lemma panmagicFranklin8_def :
    panmagicFranklin8 =
      Matrix.of
        ![![10, 47, 50, 23, 26, 63, 34, 7],
          ![54, 19, 14, 43, 38, 3, 30, 59],
          ![15, 42, 55, 18, 31, 58, 39, 2],
          ![51, 22, 11, 46, 35, 6, 27, 62],
          ![12, 45, 52, 21, 28, 61, 36, 5],
          ![56, 17, 16, 41, 40, 1, 32, 57],
          ![13, 44, 53, 20, 29, 60, 37, 4],
          ![49, 24, 9, 48, 33, 8, 25, 64]] := by
  unfold panmagicFranklin8; rfl

/-- `panmagicFranklin8` satisfies all defining conditions of an `8 × 8` Franklin square. -/
theorem panmagicFranklin8_isFranklinSquare : IsFranklinSquare panmagicFranklin8 := by
  rw [panmagicFranklin8_def]
  exact isFranklinSquare_eight_of (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `panmagicFranklin8` is also an `8 × 8` Narayana square. -/
theorem panmagicFranklin8_isNarayanaSquare : IsNarayanaSquare panmagicFranklin8 := by
  rw [panmagicFranklin8_def]
  exact isNarayanaSquare_eight_of (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- `panmagicFranklin8` is a traditional magic square, showing that the defining conditions of a
Franklin square do not exclude traditional magic squares. -/
theorem panmagicFranklin8_isMagicSquare : IsMagicSquare panmagicFranklin8 :=
  panmagicFranklin8_isNarayanaSquare.isMagicSquare

/-- `panmagicFranklin8` is a Franklin square whose `0`-th left pandiagonal sums to `magicSum 8`
(`260`), differing from `magicSum 8 ± 8 ^ 2 / 2` (`228` and `292`). -/
theorem panmagicFranklin8_refutes_pandiag_halfSq :
    IsFranklinSquare panmagicFranklin8 ∧
      leftPandiagSum panmagicFranklin8 0 = magicSum 8 ∧
      leftPandiagSum panmagicFranklin8 0 ≠ magicSum 8 - 8 ^ 2 / 2 ∧
      leftPandiagSum panmagicFranklin8 0 ≠ magicSum 8 + 8 ^ 2 / 2 := by
  refine ⟨panmagicFranklin8_isFranklinSquare, ?_, ?_, ?_⟩
  · rw [panmagicFranklin8_def]; decide
  · rw [panmagicFranklin8_def]; decide
  · rw [panmagicFranklin8_def]; decide

/-- Transpose of the `8 × 8` Narayana square `N1`. -/
def narayanaTranspose8 : Matrix (Fin 8) (Fin 8) ℕ := (narayanaSquare 8).transpose

/-- Definitional expansion of `narayanaTranspose8`. -/
lemma narayanaTranspose8_def : narayanaTranspose8 = (narayanaSquare 8).transpose := by
  unfold narayanaTranspose8; rfl

private lemma narayanaTranspose8_eq_table :
    narayanaTranspose8 =
      Matrix.of
        ![![60, 3, 58, 1, 61, 6, 63, 8],
          ![53, 14, 55, 16, 52, 11, 50, 9],
          ![44, 19, 42, 17, 45, 22, 47, 24],
          ![37, 30, 39, 32, 36, 27, 34, 25],
          ![4, 59, 2, 57, 5, 62, 7, 64],
          ![13, 54, 15, 56, 12, 51, 10, 49],
          ![20, 43, 18, 41, 21, 46, 23, 48],
          ![29, 38, 31, 40, 28, 35, 26, 33]] := by
  ext i j
  rw [narayanaTranspose8_def, Matrix.transpose_apply, narayanaSquare_apply, narayanaChadya_apply,
    narayanaFlippedChadaka_apply, narayanaChadaka_apply, Matrix.of_apply]
  revert i j
  decide

/-- `narayanaTranspose8` is an `8 × 8` Narayana square. -/
theorem narayanaTranspose8_isNarayanaSquare : IsNarayanaSquare narayanaTranspose8 := by
  rw [narayanaTranspose8_eq_table]
  exact isNarayanaSquare_eight_of (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- `narayanaTranspose8` is a Narayana square whose `0`-th left half-row sum, top half-column
sum, left bend-diagonal sum, and top bend-diagonal sum fail the formulas `(8 / 4) * m` /
`M - (8 / 4) * m`, `M / 2 ± 8 ^ 2 / 8`, `M ± 8 / 2`, and `M ± 8 ^ 2 / 2`. -/
theorem narayanaTranspose8_counterexample :
    IsNarayanaSquare narayanaTranspose8 ∧
      (leftHalfRowSum narayanaTranspose8 0 ≠ (8 / 4) * halfSquarePlusOne 8 ∧
        leftHalfRowSum narayanaTranspose8 0 ≠ magicSum 8 - (8 / 4) * halfSquarePlusOne 8) ∧
      (topHalfColSum narayanaTranspose8 0 ≠ magicSum 8 / 2 - 8 ^ 2 / 8 ∧
        topHalfColSum narayanaTranspose8 0 ≠ magicSum 8 / 2 + 8 ^ 2 / 8) ∧
      (leftBendDiagSum narayanaTranspose8 0 ≠ magicSum 8 - 8 / 2 ∧
        leftBendDiagSum narayanaTranspose8 0 ≠ magicSum 8 + 8 / 2) ∧
      (topBendDiagSum narayanaTranspose8 0 ≠ magicSum 8 - 8 ^ 2 / 2 ∧
        topBendDiagSum narayanaTranspose8 0 ≠ magicSum 8 + 8 ^ 2 / 2) := by
  refine ⟨narayanaTranspose8_isNarayanaSquare, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    rw [narayanaTranspose8_eq_table]
    decide

/-- Pointwise counterexample to the unadjusted adjacent-row parity band (`n / 2 < i < n` vs
`3 * n / 4 < i < n`) at one-indexed row `5` (`0`-indexed `i = 4`), column `1` (`j = 0`) of
`franklinSquare 8`: `55 + 9 = 64 = N - 1`, refuting `N + 1`. -/
theorem errata_franklin_adjRow_row5 :
    franklinSquare 8 4 0 + franklinSquare 8 5 0 = magicPairSum 8 - 1 ∧
      franklinSquare 8 4 0 + franklinSquare 8 5 0 ≠ magicPairSum 8 + 1 := by
  simp only [franklinSquare_apply, franklinChadya_apply, franklinFlippedChadaka_apply,
    franklinSeedCol_def, franklinBlockIdx_def]
  decide

/-- Pointwise counterexample to the unadjusted equidistant horizontal-axis formula at one-indexed
row `3` (`0`-indexed `i = 2`), column `1` (`j = 0`) of `franklinSquare 8`: `53 + 9 = 62 = N - 3`,
refuting `N + m_2` (`64`) where `m_2 = 8 / 2 - 1 - 2 * 2 = -1`. -/
theorem errata_franklin_equidist_horiz_row3 :
    let m₂ : ℤ := (8 / 2 : ℤ) - 1 - 2 * (2 : ℤ)
    (franklinSquare 8 2 0 : ℤ) + franklinSquare 8 (Fin.rev 2) 0 = (magicPairSum 8 : ℤ) - 3 ∧
      (franklinSquare 8 2 0 : ℤ) + franklinSquare 8 (Fin.rev 2) 0 ≠
        (magicPairSum 8 : ℤ) + m₂ := by
  simp only [franklinSquare_apply, franklinChadya_apply, franklinFlippedChadaka_apply,
    franklinSeedCol_def, franklinBlockIdx_def]
  decide

/-- Pointwise counterexample to the flipped-Chadaka pandiagonal pair formula at order `8`: for
even one-indexed row `i = 2` (`0`-indexed `1`) and `j = 1` (`col = 8 / 4 = 2`), the paired
flipped-Chadaka sum is `56 + 24 = 80 = 8 ^ 2 + (8 / 2 - 2 * 1) * 8` rather than
`8 ^ 2 + (8 / 2 - 2 * (1 - 1)) * 8` (`96`), and unflipped Chadaka pairs differ from
flipped-Chadaka pairs (`40 + 8 ≠ 48 + 16`). -/
theorem errata_franklin_flippedChadaka_pair :
    franklinFlippedChadaka 8 1 2 + franklinFlippedChadaka 8 5 6 =
        8 ^ 2 + (8 / 2 - 2 * 1) * 8 ∧
      franklinFlippedChadaka 8 1 2 + franklinFlippedChadaka 8 5 6 ≠
        8 ^ 2 + (8 / 2 - 2 * (1 - 1)) * 8 ∧
      franklinChadaka 8 0 0 + franklinChadaka 8 4 4 ≠
        franklinFlippedChadaka 8 0 0 + franklinFlippedChadaka 8 4 4 := by
  simp only [franklinChadaka_apply, franklinFlippedChadaka_apply, franklinBlockIdx_def]
  decide

/-- Pointwise counterexample to the bottom-half adjacent-row offset (`N + 2 * i` vs repaired
`N + 2 * (i - n / 2 + 1)`) at one-indexed row `5` (`0`-indexed `i = 4`), column `1` (`j = 0`)
of `narayanaSquare 8`: `61 + 6 = 67 ≠ 65 + 2 * 5`. -/
theorem errata_narayana_adjRow_bottom_row5 :
    (narayanaSquare 8 4 0 : ℤ) + narayanaSquare 8 5 0 =
        (magicPairSum 8 : ℤ) + 2 * ((4 : ℤ) - (8 : ℤ) / 2 + 1) ∧
      (narayanaSquare 8 4 0 : ℤ) + narayanaSquare 8 5 0 ≠ (magicPairSum 8 : ℤ) + 2 * 5 := by
  simp only [narayanaSquare_apply, narayanaChadya_apply, narayanaFlippedChadaka_apply,
    narayanaChadaka_apply]
  decide

/-- Pointwise counterexample to the naive right half-row reflection `n + 1 - j` (`Fin.rev`) at
`(0, 4)` of `narayanaSquare 8`: the repaired pairing with `8 + 8 / 2 - 1 - 4 = 7` sums to
`4 + 29 = 33 = halfSquarePlusOne 8`, whereas pairing with `Fin.rev 4 = 3` gives `4 + 37 = 41`. -/
theorem errata_narayana_halfRow_right_naive :
    narayanaSquare 8 0 4 + narayanaSquare 8 0 ⟨8 + 8 / 2 - 1 - 4, by decide⟩ =
        halfSquarePlusOne 8 ∧
      narayanaSquare 8 0 4 + narayanaSquare 8 0 (Fin.rev 4) ≠ halfSquarePlusOne 8 ∧
      narayanaSquare 8 0 4 + narayanaSquare 8 0 (Fin.rev 4) ≠
        2 * magicPairSum 8 - halfSquarePlusOne 8 := by
  simp only [narayanaSquare_apply, narayanaChadya_apply, narayanaFlippedChadaka_apply,
    narayanaChadaka_apply]
  decide

/-- Pointwise witness to the bottom-half column reflection discrepancy in Lemma 3.1(3): for
one-indexed row `i = 5` (`0`-indexed `4`) of `narayanaSquare 8`, the source formula `n / 2 + 1 - i`
gives `0 ∉ {1, ..., 8}` (and even the wrapped row `0` gives `61 + 60 = 121 ≠ 65 ± 4`), whereas
the repaired reflection `8 + 8 / 2 - 1 - 4 = 7` gives `61 + 8 = 69 = magicPairSum 8 + 8 / 2`. -/
theorem errata_narayana_halfCol_bottom_naive :
    narayanaSquare 8 4 0 + narayanaSquare 8 ⟨8 + 8 / 2 - 1 - 4, by decide⟩ 0 =
        magicPairSum 8 + 8 / 2 ∧
      ((8 : ℤ) / 2 + 1 - 5 ≤ 0) ∧
      (narayanaSquare 8 4 0 : ℤ) + narayanaSquare 8 0 0 ≠ (magicPairSum 8 : ℤ) - (8 / 2 : ℤ) ∧
      (narayanaSquare 8 4 0 : ℤ) + narayanaSquare 8 0 0 ≠ (magicPairSum 8 : ℤ) + (8 / 2 : ℤ) := by
  simp only [narayanaSquare_apply, narayanaChadya_apply, narayanaFlippedChadaka_apply,
    narayanaChadaka_apply]
  decide

/-- Pointwise counterexample to the second-quarter (`n / 4 < i ≤ n / 2`) sign reversal across the
horizontal axis at one-indexed row `3` (`0`-indexed `i = 2`), column `1` (`j = 0`) of
`narayanaSquare 8`: `58 + 6 = 64 = N + m_2`, refuting `N - m_2` (`66`). -/
theorem errata_narayana_equidist_horiz_q2 :
    let m₂ : ℤ := (8 / 2 : ℤ) - 1 - 2 * (2 : ℤ)
    (narayanaSquare 8 2 0 : ℤ) + narayanaSquare 8 (Fin.rev 2) 0 = (magicPairSum 8 : ℤ) + m₂ ∧
      (narayanaSquare 8 2 0 : ℤ) + narayanaSquare 8 (Fin.rev 2) 0 ≠
        (magicPairSum 8 : ℤ) - m₂ := by
  simp only [narayanaSquare_apply, narayanaChadya_apply, narayanaFlippedChadaka_apply,
    narayanaChadaka_apply]
  decide

/-- Pointwise counterexample to the second-quarter (`n / 4 < j ≤ n / 2`) sign reversal across the
vertical axis at row `1` (`0`-indexed `i = 0`), column `3` (`j = 2`) of `narayanaSquare 8`:
`44 + 13 = 57 = N + m_2 * 8`, refuting `N - m_2 * 8` (`73`). -/
theorem errata_narayana_equidist_vert_q2 :
    let m₂ : ℤ := (8 / 2 : ℤ) - 1 - 2 * (2 : ℤ)
    (narayanaSquare 8 0 2 : ℤ) + narayanaSquare 8 0 (Fin.rev 2) =
        (magicPairSum 8 : ℤ) + m₂ * (8 : ℤ) ∧
      (narayanaSquare 8 0 2 : ℤ) + narayanaSquare 8 0 (Fin.rev 2) ≠
        (magicPairSum 8 : ℤ) - m₂ * (8 : ℤ) := by
  simp only [narayanaSquare_apply, narayanaChadya_apply, narayanaFlippedChadaka_apply,
    narayanaChadaka_apply]
  decide

end ErrataCounterexamples

end Papers.arxiv_2108_08915
