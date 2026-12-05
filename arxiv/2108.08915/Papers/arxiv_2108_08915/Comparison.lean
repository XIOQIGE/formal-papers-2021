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

public import Papers.arxiv_2108_08915.FranklinPandiagonals
public import Papers.arxiv_2108_08915.Examples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Comparison of Franklin and Narayana Squares and Named Square Corollaries

This module formalizes Proposition 1.1 (``) of Maya Mohsin Ahmed,
*Namaste Franklin, from the magic squares of Narayana Pandita*, `arXiv:2108.08915v1`, together
with the Section 1–2 consequences for Benjamin Franklin's constructed squares `F1` (`franklinF1`)
and `F3` (`franklinF3`).

## Main declarations

- `Papers.arxiv_2108_08915.franklinF1_isFranklinSquare`,
  `Papers.arxiv_2108_08915.franklinF3_isFranklinSquare`: `F1` and `F3` satisfy all defining
  conditions of Franklin squares (`8 × 8` and `16 × 16`).
- `Papers.arxiv_2108_08915.franklinF1_not_isMagicSquare`,
  `Papers.arxiv_2108_08915.franklinF3_not_isMagicSquare`: `F1` and `F3` are not traditional
  magic squares (`mainDiagSum = M - n ^ 2 / 2`, `antiDiagSum = M + n ^ 2 / 2`).
- `Papers.arxiv_2108_08915.franklinF1_pandiagSums`,
  `Papers.arxiv_2108_08915.franklinF3_pandiagSums`: explicit pandiagonal sums for `F1` and `F3`.
- `Papers.arxiv_2108_08915.proposition_1_1_defining_properties`: the defining comparison rows
  (Rows 1–3 shared by arbitrary `IsFranklinSquare`/`IsNarayanaSquare`, Rows 4–6 defining clauses
  for arbitrary Franklin squares, and Row 7 defining pandiagonals for arbitrary Narayana squares).
- `Papers.arxiv_2108_08915.proposition_1_1_constructed_families`: the complete 7-row comparison
  table of Proposition 1.1 for the constructed families `franklinSquare (2 ^ r)` and
  `narayanaSquare (2 ^ r)` (`r ≥ 3`), and for `franklinF1`/`narayanaN1` and
  `franklinF3`/`narayanaN2`.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 1
  (``): Proposition 1.1 (``), Table 2 (`F1`, `F3`),
  and the non-magic observation after Definition 1.1.

## Formalization Notes

- Proposition 1.1 (``) describes Rows 1–7 as properties in "defining
  properties of Franklin and Narayana squares", whereas Rows 4–6 for Narayana squares (half-row
  sums, half-column sums, and bend-diagonal sums) and Row 7 for Franklin squares (pandiagonal sums
  `M ± n^2 / 2`) hold for the constructed families `narayanaSquare (2 ^ r)` and
  `franklinSquare (2 ^ r)` (`proposition_1_1_constructed_families`), rather than every arbitrary
  matrix satisfying `IsNarayanaSquare` or `IsFranklinSquare` (`franklinF2`, `panmagicFranklin8`,
  and `narayanaTranspose8` in `Papers/arxiv_2108_08915/Examples.lean`).
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Corollaries for Benjamin Franklin's Squares `F1` and `F3` -/

section NamedFranklinCorollaries

/-- Franklin's `8 × 8` square `F1` satisfies all defining conditions of `IsFranklinSquare`. -/
theorem franklinF1_isFranklinSquare : IsFranklinSquare franklinF1 := by
  rw [franklinF1_def]
  exact franklinSquare_isFranklinSquare (r := 3) (by decide)

/-- Every row sum of `franklinF1` equals `magicSum 8` (`260`). -/
theorem franklinF1_rowSum (i : Fin 8) : rowSum franklinF1 i = magicSum 8 := by
  rw [franklinF1_def]
  exact franklinSquare_rowSum (r := 3) (by decide) i

/-- Every column sum of `franklinF1` equals `magicSum 8` (`260`). -/
theorem franklinF1_colSum (j : Fin 8) : colSum franklinF1 j = magicSum 8 := by
  rw [franklinF1_def]
  exact franklinSquare_colSum (r := 3) (by decide) j

/-- Every left and right pandiagonal of `franklinF1` sums to `260 - 32 = 228` when `Even c.val`
and `260 + 32 = 292` otherwise. -/
theorem franklinF1_pandiagSums (c : Fin 8) :
    leftPandiagSum franklinF1 c =
        (if Even c.val then magicSum 8 - 8 ^ 2 / 2 else magicSum 8 + 8 ^ 2 / 2) ∧
      rightPandiagSum franklinF1 c =
        (if Even c.val then magicSum 8 - 8 ^ 2 / 2 else magicSum 8 + 8 ^ 2 / 2) := by
  rw [franklinF1_def]
  exact ⟨franklinSquare_leftPandiagSum (r := 3) (by decide) c,
    franklinSquare_rightPandiagSum (r := 3) (by decide) c⟩

/-- `franklinF1` is not a traditional magic square (`mainDiagSum = 228`, `antiDiagSum = 292`). -/
theorem franklinF1_not_isMagicSquare : ¬ IsMagicSquare franklinF1 := by
  rw [franklinF1_def]
  exact franklinSquare_not_isMagicSquare (r := 3) (by decide)

/-- Franklin's `16 × 16` square `F3` satisfies all defining conditions of `IsFranklinSquare`. -/
theorem franklinF3_isFranklinSquare : IsFranklinSquare franklinF3 := by
  rw [franklinF3_def]
  exact franklinSquare_isFranklinSquare (r := 4) (by decide)

/-- Every row sum of `franklinF3` equals `magicSum 16` (`2056`). -/
theorem franklinF3_rowSum (i : Fin 16) : rowSum franklinF3 i = magicSum 16 := by
  rw [franklinF3_def]
  exact franklinSquare_rowSum (r := 4) (by decide) i

/-- Every column sum of `franklinF3` equals `magicSum 16` (`2056`). -/
theorem franklinF3_colSum (j : Fin 16) : colSum franklinF3 j = magicSum 16 := by
  rw [franklinF3_def]
  exact franklinSquare_colSum (r := 4) (by decide) j

/-- Every left and right pandiagonal of `franklinF3` sums to `2056 - 128 = 1928` when `Even c.val`
and `2056 + 128 = 2184` otherwise. -/
theorem franklinF3_pandiagSums (c : Fin 16) :
    leftPandiagSum franklinF3 c =
        (if Even c.val then magicSum 16 - 16 ^ 2 / 2 else magicSum 16 + 16 ^ 2 / 2) ∧
      rightPandiagSum franklinF3 c =
        (if Even c.val then magicSum 16 - 16 ^ 2 / 2 else magicSum 16 + 16 ^ 2 / 2) := by
  rw [franklinF3_def]
  exact ⟨franklinSquare_leftPandiagSum (r := 4) (by decide) c,
    franklinSquare_rightPandiagSum (r := 4) (by decide) c⟩

/-- `franklinF3` is not a traditional magic square (`mainDiagSum = 1928`, `antiDiagSum = 2184`). -/
theorem franklinF3_not_isMagicSquare : ¬ IsMagicSquare franklinF3 := by
  rw [franklinF3_def]
  exact franklinSquare_not_isMagicSquare (r := 4) (by decide)

end NamedFranklinCorollaries

/-! ### Proposition 1.1: Comparison of Defining Properties and Constructed Families -/

section Proposition1_1

/-- Defining-property comparison (Proposition 1.1) for arbitrary matrices `F` and `Nsq` satisfying
`IsFranklinSquare F` and `IsNarayanaSquare Nsq` of order `n = 2 ^ r` (`r ≥ 3`). This covers all
properties forced directly by Definitions 1.1 and 1.2 (Rows 1–3 for both, Rows 4–6 for Franklin
squares, and Row 7 for Narayana squares). -/
theorem proposition_1_1_defining_properties {r : ℕ} (hr : 3 ≤ r)
    {F Nsq : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℕ}
    (hF : IsFranklinSquare F) (hN : IsNarayanaSquare Nsq) :
    magicSum (2 ^ r) = (2 ^ r / 2) * magicPairSum (2 ^ r) ∧
      ((∀ i, rowSum F i = magicSum (2 ^ r)) ∧ (∀ j, colSum F j = magicSum (2 ^ r))) ∧
      ((∀ i, rowSum Nsq i = magicSum (2 ^ r)) ∧ (∀ j, colSum Nsq j = magicSum (2 ^ r))) ∧
      (∀ i j, subSquare2x2Sum F i j = 2 * magicPairSum (2 ^ r)) ∧
      (∀ i j, subSquare2x2Sum Nsq i j = 2 * magicPairSum (2 ^ r)) ∧
      (∀ i, leftHalfRowSum F i = magicSum (2 ^ r) / 2 ∧
        rightHalfRowSum F i = magicSum (2 ^ r) / 2) ∧
      (∀ j, topHalfColSum F j = magicSum (2 ^ r) / 2 ∧
        bottomHalfColSum F j = magicSum (2 ^ r) / 2) ∧
      ((∀ c, leftBendDiagSum F c = magicSum (2 ^ r) ∧
          rightBendDiagSum F c = magicSum (2 ^ r)) ∧
        (∀ r0, topBendDiagSum F r0 = magicSum (2 ^ r) ∧
          bottomBendDiagSum F r0 = magicSum (2 ^ r))) ∧
      (∀ c, leftPandiagSum Nsq c = magicSum (2 ^ r) ∧
        rightPandiagSum Nsq c = magicSum (2 ^ r)) := by
  rcases (magicSum_div_two_of_four_dvd (four_dvd_two_pow hr)).1 with ⟨k, hk⟩
  rcases hF with ⟨_, _, hFHR, hFHC, hFLR, hFTB, hFSub⟩
  rcases hN with ⟨_, _, hNRow, hNCol, hNPan, hNSub⟩
  refine ⟨magicSum_eq (2 ^ r), ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ⟨hNRow, hNCol⟩, hFSub, hNSub,
    hFHR, hFHC, ⟨hFLR, hFTB⟩, hNPan⟩
  · rw [← leftHalfRowSum_add_rightHalfRowSum, (hFHR i).1, (hFHR i).2, hk]
    omega
  · rw [← topHalfColSum_add_bottomHalfColSum, (hFHC j).1, (hFHC j).2, hk]
    omega

/-- Complete 7-row comparison table of Proposition 1.1 (``) for the
Chadya–Chadaka constructed Franklin and Narayana squares `franklinSquare (2 ^ r)` and
`narayanaSquare (2 ^ r)` (`r ≥ 3`). -/
theorem proposition_1_1_constructed_families {r : ℕ} (hr : 3 ≤ r) :
    let n := 2 ^ r
    let M := magicSum n
    let N := magicPairSum n
    let m := halfSquarePlusOne n
    let F := franklinSquare n
    let Nsq := narayanaSquare n
    -- Row 1: Magic sum formula M = (n / 2) * N for both F and Nsq
    (IsFranklinSquare F ∧ IsNarayanaSquare Nsq ∧ M = (n / 2) * N) ∧
    -- Row 2: All rows and columns sum to M
    ((∀ i, rowSum F i = M) ∧ (∀ j, colSum F j = M) ∧
      (∀ i, rowSum Nsq i = M) ∧ (∀ j, colSum Nsq j = M)) ∧
    -- Row 3: All continuous 2 × 2 sub-squares sum to 2 * N
    ((∀ i j, subSquare2x2Sum F i j = 2 * N) ∧
      (∀ i j, subSquare2x2Sum Nsq i j = 2 * N)) ∧
    -- Row 4: Half-row sums equal M / 2 for F, and (n / 4) * m or M - (n / 4) * m for Nsq
    ((∀ i, leftHalfRowSum F i = M / 2 ∧ rightHalfRowSum F i = M / 2) ∧
      (∀ i,
        (leftHalfRowSum Nsq i = (n / 4) * m ∨ leftHalfRowSum Nsq i = M - (n / 4) * m) ∧
        (rightHalfRowSum Nsq i = (n / 4) * m ∨ rightHalfRowSum Nsq i = M - (n / 4) * m))) ∧
    -- Row 5: Half-column sums equal M / 2 for F, and M / 2 ± n ^ 2 / 8 for Nsq
    ((∀ j, topHalfColSum F j = M / 2 ∧ bottomHalfColSum F j = M / 2) ∧
      (∀ j,
        ((topHalfColSum Nsq j : ℤ) = (M / 2 : ℤ) - (n ^ 2 / 8 : ℤ) ∨
          (topHalfColSum Nsq j : ℤ) = (M / 2 : ℤ) + (n ^ 2 / 8 : ℤ)) ∧
        ((bottomHalfColSum Nsq j : ℤ) = (M / 2 : ℤ) - (n ^ 2 / 8 : ℤ) ∨
          (bottomHalfColSum Nsq j : ℤ) = (M / 2 : ℤ) + (n ^ 2 / 8 : ℤ)))) ∧
    -- Row 6: Bend diagonals equal M for F; L/R = M ± n / 2 and T/B = M ± n ^ 2 / 2 for Nsq
    (((∀ c, leftBendDiagSum F c = M ∧ rightBendDiagSum F c = M) ∧
        (∀ r0, topBendDiagSum F r0 = M ∧ bottomBendDiagSum F r0 = M)) ∧
      ((∀ c,
          ((leftBendDiagSum Nsq c : ℤ) = (M : ℤ) - (n / 2 : ℤ) ∨
            (leftBendDiagSum Nsq c : ℤ) = (M : ℤ) + (n / 2 : ℤ)) ∧
          ((rightBendDiagSum Nsq c : ℤ) = (M : ℤ) - (n / 2 : ℤ) ∨
            (rightBendDiagSum Nsq c : ℤ) = (M : ℤ) + (n / 2 : ℤ))) ∧
        (∀ r0,
          ((topBendDiagSum Nsq r0 : ℤ) = (M : ℤ) - (n ^ 2 / 2 : ℤ) ∨
            (topBendDiagSum Nsq r0 : ℤ) = (M : ℤ) + (n ^ 2 / 2 : ℤ)) ∧
          ((bottomBendDiagSum Nsq r0 : ℤ) = (M : ℤ) - (n ^ 2 / 2 : ℤ) ∨
            (bottomBendDiagSum Nsq r0 : ℤ) = (M : ℤ) + (n ^ 2 / 2 : ℤ))))) ∧
    -- Row 7: Pandiagonal sums equal M ± n ^ 2 / 2 for F, and M for Nsq
    ((∀ c,
        (leftPandiagSum F c = M - n ^ 2 / 2 ∨ leftPandiagSum F c = M + n ^ 2 / 2) ∧
        (rightPandiagSum F c = M - n ^ 2 / 2 ∨ rightPandiagSum F c = M + n ^ 2 / 2)) ∧
      (∀ c, leftPandiagSum Nsq c = M ∧ rightPandiagSum Nsq c = M)) := by
  dsimp only
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hF := franklinSquare_isFranklinSquare hr
  have hN := narayanaSquare_isNarayanaSquare hr rfl
  refine ⟨⟨hF, hN, magicSum_eq (2 ^ r)⟩,
    ⟨franklinSquare_rowSum hr, franklinSquare_colSum hr,
      narayanaSquare_rowSum hn4, narayanaSquare_colSum hn4⟩,
    ⟨franklinSquare_subSquare2x2Sum hr, narayanaSquare_subSquare2x2Sum hn4⟩,
    ⟨fun i ↦ ⟨franklinSquare_leftHalfRowSum hr i, franklinSquare_rightHalfRowSum hr i⟩,
      fun i ↦ ?_⟩,
    ⟨fun j ↦ ⟨franklinSquare_topHalfColSum hr j, franklinSquare_bottomHalfColSum hr j⟩,
      fun j ↦ ?_⟩,
    ⟨⟨fun c ↦ ⟨franklinSquare_leftBendDiagSum hr c, franklinSquare_rightBendDiagSum hr c⟩,
        fun r0 ↦ ⟨franklinSquare_topBendDiagSum hr r0, franklinSquare_bottomBendDiagSum hr r0⟩⟩,
      ⟨fun c ↦ ?_, fun r0 ↦ ?_⟩⟩,
    ⟨fun c ↦ ?_, fun c ↦
      ⟨narayanaSquare_leftPandiagSum hn4 c, narayanaSquare_rightPandiagSum hn4 c⟩⟩⟩
  · have hL := narayanaSquare_leftHalfRowSum hn4 i
    have hR := narayanaSquare_rightHalfRowSum hn4 i
    by_cases hi : Even i.val <;> simp only [hi, ↓reduceIte] at hL hR <;>
      exact ⟨by tauto, by tauto⟩
  · have hT := narayanaSquare_topHalfColSum hn4 j
    have hB := narayanaSquare_bottomHalfColSum hn4 j
    by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] at hT hB <;>
      exact ⟨by tauto, by tauto⟩
  · have hL := narayanaSquare_leftBendDiagSum hn4 c
    have hR := narayanaSquare_rightBendDiagSum hn4 c
    by_cases hc : Even c.val <;> simp only [hc, ↓reduceIte] at hL hR <;>
      exact ⟨by tauto, by tauto⟩
  · have hT := narayanaSquare_topBendDiagSum hn4 r0
    have hB := narayanaSquare_bottomBendDiagSum hn4 r0
    by_cases hr0 : Even r0.val <;> simp only [hr0, ↓reduceIte] at hT hB <;>
      exact ⟨by tauto, by tauto⟩
  · have hL := franklinSquare_leftPandiagSum hr c
    have hR := franklinSquare_rightPandiagSum hr c
    by_cases hc : Even c.val <;> simp only [hc, ↓reduceIte] at hL hR <;>
      exact ⟨by tauto, by tauto⟩

end Proposition1_1

end Papers.arxiv_2108_08915
