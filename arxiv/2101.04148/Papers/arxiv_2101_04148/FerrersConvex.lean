module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04148.Defs
public import PaperLib.Order.Monotone.UnimodalSequence
public import PaperLib.Combinatorics.GaleRyser.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Ferrers Matrices and Ferrers-Convex Matrices

Formalization under standard Lean axioms of the Ferrers matrix remark in Section 1 (`main.tex`
line 151) and the Ferrers-convex block subclass in Section 3 of Richard A. Brualdi and Geir Dahl,
*Convex $(0,1)$-Matrices and Their Epitopes* (`arXiv:2101.04148v1`, lines 797–877).

## Main declarations

* `Papers.arxiv_2101_04148.IsFerrersMatrix`,
  `Papers.arxiv_2101_04148.isFerrersMatrix_iff_exists_ferrersMatrix`: Ferrers `{0, 1}`-matrices
  and exact equivalence with `Matrix.ferrersMatrix`.
* `Papers.arxiv_2101_04148.isConvex_ferrersMatrix_of_antitone`,
  `Papers.arxiv_2101_04148.isConvex_ferrersMatrix_of_monotone`: convexity of Ferrers matrices for
  antitone and monotone column-count vectors (`main.tex` line 151).
* `Papers.arxiv_2101_04148.rot90CCW`, `Papers.arxiv_2101_04148.rot180CCW`,
  `Papers.arxiv_2101_04148.rot270CCW`, `Papers.arxiv_2101_04148.block11`,
  `Papers.arxiv_2101_04148.block12`, `Papers.arxiv_2101_04148.block21`,
  `Papers.arxiv_2101_04148.block22`, `Papers.arxiv_2101_04148.IsFerrersConvex`,
  `Papers.arxiv_2101_04148.isFerrersConvex_iff_rotCCW`: counterclockwise rotations, `2 × 2` block
  Ferrers-convex matrices (`\ref{eq:Ferrer-convex}`), and block row/column-sum formulas.
* `Papers.arxiv_2101_04148.IsFerrersConvex.isConvex`,
  `Papers.arxiv_2101_04148.IsFerrersConvex.isUnimodalFin_rowSum`,
  `Papers.arxiv_2101_04148.IsFerrersConvex.isUnimodalFin_colSum`: Lemma `\ref{lem:Ferrers-convex}`
  on canonical `IsUnimodalFin`.
* `Papers.arxiv_2101_04148.exFerrersMatrix`,
  `Papers.arxiv_2101_04148.exFerrersMatrix_isFerrersConvex`: Example `\ref{ex:Ferrers}` (`7 × 9`).
* `Papers.arxiv_2101_04148.superdiagDiagMatrix`,
  `Papers.arxiv_2101_04148.isPolyomino_superdiagDiagMatrix`,
  `Papers.arxiv_2101_04148.superdiagDiagMatrix_one_isFerrersConvex`,
  `Papers.arxiv_2101_04148.superdiagDiagMatrix_two_isFerrersConvex`,
  `Papers.arxiv_2101_04148.superdiagDiagMatrix_three_isFerrersConvex`,
  `Papers.arxiv_2101_04148.superdiagDiagMatrix_not_isFerrersConvex_of_four_le`,
  `Papers.arxiv_2101_04148.ferrersNonUnique_pair`: counterexample analysis for Example
  `\ref{ex:Ferrers2}` and non-uniqueness of Ferrers-convex matrices from line sums.

## Source correspondence

Corresponds to `main.tex` line 151 and Section 3 lines 797–877 (`\ref{eq:Ferrer-convex}`,
`\ref{ex:Ferrers}`, `\ref{lem:Ferrers-convex}`, `\ref{ex:Ferrers2}`) in
`main.tex` (`arXiv:2101.04148v1`).

## Formalization notes

1. In `main.tex` line 811, the prose lists the blocks `A_{22}, A_{12}, A_{21}, A_{11}` alongside
   `0°, 90°, 180°, 270°` counterclockwise rotations, respectively, swapping `A_{21}` and `A_{11}`
   relative to the subsequent properties and examples (`main.tex` line 812, Example
   `\ref{ex:Ferrers}` lines 825–835, and Lemma `\ref{lem:Ferrers-convex}` line 848), where `A_{22}`
   is `0°`, `A_{12}` is `90°` CCW (`flipRows` of a transposed Ferrers matrix), `A_{11}` is `180°`
   CCW (`flipBoth` of a Ferrers matrix), and `A_{21}` is `270°` CCW (`flipCols` of a transposed
   Ferrers matrix). `IsFerrersConvex` and `isFerrersConvex_iff_rotCCW` follow the intended geometry
   from lines 812, 825–835, and 848.
2. In the column-sum display (`main.tex` line 817), the second block column sum repeats
   $R'(A_{21})$ in place of $R'(A_{12})$; the corresponding formula is $(R'(A_{11}) + R'(A_{21}),
   R'(A_{12}) + R'(A_{22}))$ (`block_colSum_natAdd`, `IsFerrersConvex.colSum_natAdd`).
3. In Example `\ref{ex:Ferrers}` (`main.tex` line 822), the prose states size "$9 \times 7$",
   whereas the displayed matrix has `7` rows and `9` columns (`4 + 3` by `4 + 5`).
4. In Example `\ref{ex:Ferrers2}` (`main.tex` line 868), the text states that $A_n$ is never
   Ferrers-convex for any $n$; in fact $A_1, A_2, A_3$ are Ferrers-convex (`(1,0,1,0)`,
   `(1,1,1,1)`, `(1,2,2,1)`), while $A_n$ fails to be Ferrers-convex for every $n \ge 4$.
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 1. Ferrers matrices and connection to `Matrix.ferrersMatrix` -/

/-- A `{0, 1}`-valued matrix `F : Matrix (Fin m) (Fin n) ℕ` is a *Ferrers matrix* (top-left
justified) if its `1`-entries form a downward-closed set in the northwest order: whenever
`F i j = 1`, `i' ≤ i`, and `j' ≤ j`, we also have `F i' j' = 1`. -/
@[expose] def IsFerrersMatrix (F : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  F.IsZeroOneValued ∧
    ∀ i' i : Fin m, ∀ j' j : Fin n, i' ≤ i → j' ≤ j → F i j = 1 → F i' j' = 1

lemma isFerrersMatrix_def (F : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix F ↔ F.IsZeroOneValued ∧
      ∀ i' i : Fin m, ∀ j' j : Fin n, i' ≤ i → j' ≤ j → F i j = 1 → F i' j' = 1 := Iff.rfl

lemma isFerrersMatrix_iff (F : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix F ↔ F.IsZeroOneValued ∧
      ∀ i' i : Fin m, ∀ j' j : Fin n, i' ≤ i → j' ≤ j → F i j = 1 → F i' j' = 1 := Iff.rfl

/-- Decidability of `IsFerrersMatrix`. -/
instance instDecidableIsFerrersMatrix (F : Matrix (Fin m) (Fin n) ℕ) :
    Decidable (IsFerrersMatrix F) :=
  @decidable_of_iff
    (F.IsZeroOneValued ∧
      ∀ i' i : Fin m, ∀ j' j : Fin n, i' ≤ i → j' ≤ j → F i j = 1 → F i' j' = 1)
    _ (isFerrersMatrix_iff F).symm
    (@instDecidableAnd _ _ (Matrix.decidableIsZeroOneValued F)
      (@Fintype.decidableForallFintype (Fin m) _ (fun _ ↦
        @Fintype.decidableForallFintype (Fin m) _ (fun _ ↦
          @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦
            @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _) _) _) _))

lemma IsFerrersMatrix.isZeroOneValued {F : Matrix (Fin m) (Fin n) ℕ} (hF : IsFerrersMatrix F) :
    F.IsZeroOneValued := hF.1

lemma IsFerrersMatrix.entry_eq_one {F : Matrix (Fin m) (Fin n) ℕ} (hF : IsFerrersMatrix F)
    {i' i : Fin m} {j' j : Fin n} (hi : i' ≤ i) (hj : j' ≤ j) (h : F i j = 1) :
    F i' j' = 1 := hF.2 i' i j' j hi hj h

/-- Transposition preserves `IsFerrersMatrix`. -/
@[simp, grind =]
lemma isFerrersMatrix_transpose_iff (F : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix Fᵀ ↔ IsFerrersMatrix F := by
  simp only [isFerrersMatrix_iff, Matrix.isZeroOneValued_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i j ↦ h0 j i, fun i' i j' j hi hj h ↦ h1 j' j i' i hj hi h⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun j i ↦ h0 i j, fun j' j i' i hj hi h ↦ h1 i' i j' j hi hj h⟩⟩

/-- Every Ferrers matrix has nonincreasing (`Antitone`) row sums. -/
theorem IsFerrersMatrix.antitone_rowSum {F : Matrix (Fin m) (Fin n) ℕ} (hF : IsFerrersMatrix F) :
    Antitone F.rowSum := by
  intro i₁ i₂ hle
  simp only [Matrix.rowSum_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases hF.isZeroOneValued i₂ j with h0 | h1
  · omega
  · rw [h1, hF.entry_eq_one hle le_rfl h1]

/-- Every Ferrers matrix has nonincreasing (`Antitone`) column sums. -/
theorem IsFerrersMatrix.antitone_colSum {F : Matrix (Fin m) (Fin n) ℕ} (hF : IsFerrersMatrix F) :
    Antitone F.colSum := by
  have hFT : IsFerrersMatrix Fᵀ := (isFerrersMatrix_transpose_iff F).mpr hF
  simpa only [Matrix.rowSum_transpose] using hFT.antitone_rowSum

/-- Any Ferrers matrix equals `Matrix.ferrersMatrix m F.colSum`. -/
theorem IsFerrersMatrix.eq_ferrersMatrix_colSum {F : Matrix (Fin m) (Fin n) ℕ}
    (hF : IsFerrersMatrix F) : F = Matrix.ferrersMatrix m F.colSum := by
  ext i j
  rw [Matrix.ferrersMatrix_apply]
  have hcard : F.colSum j = (univ.filter fun r : Fin m ↦ F r j = 1).card :=
    colSum_eq_card_filter hF.isZeroOneValued j
  rcases hF.isZeroOneValued i j with h0 | h1
  · have hsub : (univ.filter fun r : Fin m ↦ F r j = 1) ⊆
        univ.filter fun r : Fin m ↦ r.1 < i.1 := by
      intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      by_contra hge
      have h1' : F i j = 1 := hF.entry_eq_one (not_lt.mp hge) le_rfl hr
      omega
    have hle_card : F.colSum j ≤ (univ.filter fun r : Fin m ↦ r.1 < i.1).card :=
      hcard ▸ Finset.card_le_card hsub
    have hlt_eq : (univ.filter fun r : Fin m ↦ r.1 < i.1).card = i.1 := by
      have hbij : (univ.filter fun r : Fin m ↦ r.1 < i.1) =
          univ.map (Fin.castLEEmb (le_of_lt i.2)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
      rw [hbij, card_map, card_fin]
    have hnot : ¬ i.1 < F.colSum j := by omega
    simp [h0, hnot]
  · have hsub : (univ.filter fun r : Fin m ↦ r.1 ≤ i.1) ⊆
        univ.filter fun r : Fin m ↦ F r j = 1 := by
      intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact hF.entry_eq_one hr le_rfl h1
    have hle_card : (univ.filter fun r : Fin m ↦ r.1 ≤ i.1).card ≤ F.colSum j :=
      hcard ▸ Finset.card_le_card hsub
    have hle_eq : (univ.filter fun r : Fin m ↦ r.1 ≤ i.1).card = i.1 + 1 := by
      have hbij : (univ.filter fun r : Fin m ↦ r.1 ≤ i.1) =
          univ.map (Fin.castLEEmb (Nat.succ_le_of_lt i.2)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun hr ↦ ⟨⟨r.1, Nat.lt_succ_of_le hr⟩, rfl⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ Nat.lt_succ_iff.mp k.2⟩
      rw [hbij, card_map, card_fin]
    have hlt : i.1 < F.colSum j := by omega
    simp [h1, hlt]

/-- A matrix is a Ferrers matrix if and only if it is `Matrix.ferrersMatrix m c` for some
antitone column-count tuple `c` bounded by `m`. -/
theorem isFerrersMatrix_iff_exists_ferrersMatrix (F : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix F ↔
      ∃ c : Fin n → ℕ, Antitone c ∧ (∀ j, c j ≤ m) ∧ F = Matrix.ferrersMatrix m c := by
  constructor
  · intro hF
    exact ⟨F.colSum, hF.antitone_colSum, fun j ↦ colSum_le hF.isZeroOneValued j,
      hF.eq_ferrersMatrix_colSum⟩
  · rintro ⟨c, hc_anti, _, rfl⟩
    refine ⟨Matrix.isZeroOneValued_ferrersMatrix m c, fun i' i j' j hi hj h ↦ ?_⟩
    simp only [Matrix.ferrersMatrix_apply] at h ⊢
    split_ifs at h with hic
    have hlt : i'.1 < c j' := lt_of_le_of_lt hi (lt_of_lt_of_le hic (hc_anti hj))
    simp [hlt]

/-- The row-sum vector of a Ferrers matrix equals the conjugate of its column-sum vector. -/
theorem IsFerrersMatrix.rowSum_eq_conjugateTuple_colSum {F : Matrix (Fin m) (Fin n) ℕ}
    (hF : IsFerrersMatrix F) : F.rowSum = Matrix.conjugateTuple m F.colSum := by
  conv_lhs => rw [hF.eq_ferrersMatrix_colSum]
  exact Matrix.rowSum_ferrersMatrix m F.colSum

/-- The column-sum vector of a Ferrers matrix equals the conjugate of its row-sum vector. -/
theorem IsFerrersMatrix.colSum_eq_conjugateTuple_rowSum {F : Matrix (Fin m) (Fin n) ℕ}
    (hF : IsFerrersMatrix F) : F.colSum = Matrix.conjugateTuple n F.rowSum := by
  rw [hF.rowSum_eq_conjugateTuple_colSum,
    Matrix.conjugateTuple_conjugateTuple hF.antitone_colSum
      (fun j ↦ colSum_le hF.isZeroOneValued j)]

/-- Remark (`main.tex` line 151): `Matrix.ferrersMatrix m c` is convex for any antitone `c`. -/
theorem isConvex_ferrersMatrix_of_antitone {c : Fin n → ℕ} (hc : Antitone c) :
    IsConvex (Matrix.ferrersMatrix m c) := by
  have hzo := Matrix.isZeroOneValued_ferrersMatrix m c
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ _ h23 _ h3 ↦ ?_) (fun j i₁ i₂ i₃ _ h23 _ h3 ↦ ?_)
  · simp only [Matrix.ferrersMatrix_apply] at h3 ⊢
    split_ifs at h3 with hic3
    have hlt : i.1 < c j₂ := lt_of_lt_of_le hic3 (hc h23)
    simp [hlt]
  · simp only [Matrix.ferrersMatrix_apply] at h3 ⊢
    split_ifs at h3 with hic3
    have hlt : i₂.1 < c j := lt_of_le_of_lt h23 hic3
    simp [hlt]

/-- Remark (`main.tex` line 151): `Matrix.ferrersMatrix m c` is also convex for any monotone
(nondecreasing) `c`. -/
theorem isConvex_ferrersMatrix_of_monotone {c : Fin n → ℕ} (hc : Monotone c) :
    IsConvex (Matrix.ferrersMatrix m c) := by
  have hzo := Matrix.isZeroOneValued_ferrersMatrix m c
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 _ h1 _ ↦ ?_) (fun j i₁ i₂ i₃ _ h23 _ h3 ↦ ?_)
  · simp only [Matrix.ferrersMatrix_apply] at h1 ⊢
    split_ifs at h1 with hic1
    have hlt : i.1 < c j₂ := lt_of_lt_of_le hic1 (hc h12)
    simp [hlt]
  · simp only [Matrix.ferrersMatrix_apply] at h3 ⊢
    split_ifs at h3 with hic3
    have hlt : i₂.1 < c j := lt_of_le_of_lt h23 hic3
    simp [hlt]

/-- Every Ferrers matrix is convex. -/
theorem IsFerrersMatrix.isConvex {F : Matrix (Fin m) (Fin n) ℕ} (hF : IsFerrersMatrix F) :
    IsConvex F := by
  rw [hF.eq_ferrersMatrix_colSum]
  exact isConvex_ferrersMatrix_of_antitone hF.antitone_colSum

/-! ### 2. Counterclockwise rotations, `2 × 2` block decomposition,
  and Ferrers-convex matrices (`\ref{eq:Ferrer-convex}`) -/

/-- `90°` counterclockwise rotation of an `m × n` matrix, producing an `n × m` matrix via
`(rot90CCW A) i j = A j i.rev`. -/
@[expose] def rot90CCW (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin n) (Fin m) ℕ :=
  Matrix.of fun i j ↦ A j i.rev

/-- `180°` counterclockwise rotation of an `m × n` matrix, equal to `flipBoth A`. -/
@[expose] def rot180CCW (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  flipBoth A

/-- `270°` counterclockwise rotation of an `m × n` matrix, producing an `n × m` matrix via
`(rot270CCW A) i j = A j.rev i`. -/
@[expose] def rot270CCW (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin n) (Fin m) ℕ :=
  Matrix.of fun i j ↦ A j.rev i

lemma rot90CCW_def (A : Matrix (Fin m) (Fin n) ℕ) :
    rot90CCW A = Matrix.of fun i j ↦ A j i.rev := rfl

lemma rot180CCW_def (A : Matrix (Fin m) (Fin n) ℕ) :
    rot180CCW A = flipBoth A := rfl

lemma rot270CCW_def (A : Matrix (Fin m) (Fin n) ℕ) :
    rot270CCW A = Matrix.of fun i j ↦ A j.rev i := rfl

@[simp, grind =] lemma rot90CCW_apply (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin n) (j : Fin m) :
    rot90CCW A i j = A j i.rev := rfl

@[simp, grind =] lemma rot180CCW_apply (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    rot180CCW A i j = A i.rev j.rev := rfl

@[simp, grind =] lemma rot270CCW_apply (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin n) (j : Fin m) :
    rot270CCW A i j = A j.rev i := rfl

@[simp, grind =] lemma rot90CCW_rot90CCW (A : Matrix (Fin m) (Fin n) ℕ) :
    rot90CCW (rot90CCW A) = rot180CCW A := rfl

@[simp, grind =] lemma rot90CCW_rot180CCW (A : Matrix (Fin m) (Fin n) ℕ) :
    rot90CCW (rot180CCW A) = rot270CCW A := by
  ext i j; simp

@[simp, grind =] lemma rot90CCW_rot270CCW (A : Matrix (Fin m) (Fin n) ℕ) :
    rot90CCW (rot270CCW A) = A := by
  ext i j; simp

@[simp, grind =] lemma rot270CCW_rot90CCW (A : Matrix (Fin m) (Fin n) ℕ) :
    rot270CCW (rot90CCW A) = A := by
  ext i j; simp

@[simp, grind =] lemma rot180CCW_rot180CCW (A : Matrix (Fin m) (Fin n) ℕ) :
    rot180CCW (rot180CCW A) = A := by
  ext i j; simp

lemma rot90CCW_eq_flipRows_transpose (A : Matrix (Fin m) (Fin n) ℕ) :
    rot90CCW A = flipRows Aᵀ := rfl

lemma rot180CCW_eq_flipBoth (A : Matrix (Fin m) (Fin n) ℕ) :
    rot180CCW A = flipBoth A := rfl

lemma rot270CCW_eq_flipCols_transpose (A : Matrix (Fin m) (Fin n) ℕ) :
    rot270CCW A = flipCols Aᵀ := rfl

lemma flipRows_eq_transpose_rot270CCW (A : Matrix (Fin m) (Fin n) ℕ) :
    flipRows A = (rot270CCW A)ᵀ := rfl

lemma flipCols_eq_transpose_rot90CCW (A : Matrix (Fin m) (Fin n) ℕ) :
    flipCols A = (rot90CCW A)ᵀ := rfl

/-- `flipRows B` is a Ferrers matrix iff `rot270CCW B` is a Ferrers matrix. -/
lemma isFerrersMatrix_flipRows_iff_rot270CCW (B : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix (flipRows B) ↔ IsFerrersMatrix (rot270CCW B) := by
  rw [flipRows_eq_transpose_rot270CCW, isFerrersMatrix_transpose_iff]

/-- `flipCols B` is a Ferrers matrix iff `rot90CCW B` is a Ferrers matrix. -/
lemma isFerrersMatrix_flipCols_iff_rot90CCW (B : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix (flipCols B) ↔ IsFerrersMatrix (rot90CCW B) := by
  rw [flipCols_eq_transpose_rot90CCW, isFerrersMatrix_transpose_iff]

/-- `flipBoth B` is a Ferrers matrix iff `rot180CCW B` is a Ferrers matrix. -/
lemma isFerrersMatrix_flipBoth_iff_rot180CCW_self (B : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix (flipBoth B) ↔ IsFerrersMatrix (rot180CCW B) := Iff.rfl

/-- `flipRows B` is a Ferrers matrix iff `B` is a `90°` counterclockwise rotation of a Ferrers
matrix `F` (with `F = (flipRows B)ᵀ`). -/
theorem isFerrersMatrix_flipRows_iff_rot90CCW (B : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix (flipRows B) ↔
      ∃ F : Matrix (Fin n) (Fin m) ℕ, IsFerrersMatrix F ∧ B = rot90CCW F := by
  constructor
  · intro hB
    refine ⟨(flipRows B)ᵀ, (isFerrersMatrix_transpose_iff (flipRows B)).mpr hB, ?_⟩
    ext i j; simp
  · rintro ⟨F, hF, rfl⟩
    rw [rot90CCW_eq_flipRows_transpose, flipRows_flipRows]
    exact (isFerrersMatrix_transpose_iff F).mpr hF

/-- `flipCols B` is a Ferrers matrix iff `B` is a `270°` counterclockwise rotation of a Ferrers
matrix `F` (with `F = (flipCols B)ᵀ`). -/
theorem isFerrersMatrix_flipCols_iff_rot270CCW (B : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix (flipCols B) ↔
      ∃ F : Matrix (Fin n) (Fin m) ℕ, IsFerrersMatrix F ∧ B = rot270CCW F := by
  constructor
  · intro hB
    refine ⟨(flipCols B)ᵀ, (isFerrersMatrix_transpose_iff (flipCols B)).mpr hB, ?_⟩
    ext i j; simp
  · rintro ⟨F, hF, rfl⟩
    rw [rot270CCW_eq_flipCols_transpose, flipCols_flipCols]
    exact (isFerrersMatrix_transpose_iff F).mpr hF

/-- `flipBoth B` is a Ferrers matrix iff `B` is a `180°` counterclockwise rotation of a Ferrers
matrix `F` (with `F = flipBoth B`). -/
theorem isFerrersMatrix_flipBoth_iff_rot180CCW (B : Matrix (Fin m) (Fin n) ℕ) :
    IsFerrersMatrix (flipBoth B) ↔
      ∃ F : Matrix (Fin m) (Fin n) ℕ, IsFerrersMatrix F ∧ B = rot180CCW F := by
  constructor
  · intro hB
    exact ⟨flipBoth B, hB, by simp [rot180CCW_eq_flipBoth]⟩
  · rintro ⟨F, hF, rfl⟩
    simpa [rot180CCW_eq_flipBoth] using hF

/-- Northwest `m₁ × n₁` block of an `(m₁ + m₂) × (n₁ + n₂)` matrix. -/
@[expose] def block11 (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    Matrix (Fin m₁) (Fin n₁) ℕ :=
  Matrix.of fun i j ↦ A (Fin.castAdd m₂ i) (Fin.castAdd n₂ j)

/-- Northeast `m₁ × n₂` block of an `(m₁ + m₂) × (n₁ + n₂)` matrix. -/
@[expose] def block12 (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    Matrix (Fin m₁) (Fin n₂) ℕ :=
  Matrix.of fun i j ↦ A (Fin.castAdd m₂ i) (Fin.natAdd n₁ j)

/-- Southwest `m₂ × n₁` block of an `(m₁ + m₂) × (n₁ + n₂)` matrix. -/
@[expose] def block21 (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    Matrix (Fin m₂) (Fin n₁) ℕ :=
  Matrix.of fun i j ↦ A (Fin.natAdd m₁ i) (Fin.castAdd n₂ j)

/-- Southeast `m₂ × n₂` block of an `(m₁ + m₂) × (n₁ + n₂)` matrix. -/
@[expose] def block22 (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    Matrix (Fin m₂) (Fin n₂) ℕ :=
  Matrix.of fun i j ↦ A (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)

lemma block11_def (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block11 m₁ m₂ n₁ n₂ A = Matrix.of fun i j ↦ A (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) := rfl

lemma block12_def (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block12 m₁ m₂ n₁ n₂ A = Matrix.of fun i j ↦ A (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) := rfl

lemma block21_def (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block21 m₁ m₂ n₁ n₂ A = Matrix.of fun i j ↦ A (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) := rfl

lemma block22_def (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block22 m₁ m₂ n₁ n₂ A = Matrix.of fun i j ↦ A (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) := rfl

@[simp, grind =]
lemma block11_apply (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (i : Fin m₁) (j : Fin n₁) :
    block11 m₁ m₂ n₁ n₂ A i j = A (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) := rfl

@[simp, grind =]
lemma block12_apply (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (i : Fin m₁) (j : Fin n₂) :
    block12 m₁ m₂ n₁ n₂ A i j = A (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) := rfl

@[simp, grind =]
lemma block21_apply (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (i : Fin m₂) (j : Fin n₁) :
    block21 m₁ m₂ n₁ n₂ A i j = A (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) := rfl

@[simp, grind =]
lemma block22_apply (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (i : Fin m₂) (j : Fin n₂) :
    block22 m₁ m₂ n₁ n₂ A i j = A (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) := rfl

@[simp]
lemma block11_transpose (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block11 n₁ n₂ m₁ m₂ Aᵀ = (block11 m₁ m₂ n₁ n₂ A)ᵀ := rfl

@[simp]
lemma block12_transpose (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block12 n₁ n₂ m₁ m₂ Aᵀ = (block21 m₁ m₂ n₁ n₂ A)ᵀ := rfl

@[simp]
lemma block21_transpose (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block21 n₁ n₂ m₁ m₂ Aᵀ = (block12 m₁ m₂ n₁ n₂ A)ᵀ := rfl

@[simp]
lemma block22_transpose (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    block22 n₁ n₂ m₁ m₂ Aᵀ = (block22 m₁ m₂ n₁ n₂ A)ᵀ := rfl

/-- First `m₁` row sums of a `2 × 2` block matrix (`main.tex` line 816). -/
theorem block_rowSum_castAdd (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (i : Fin m₁) :
    A.rowSum (Fin.castAdd m₂ i) =
      (block11 m₁ m₂ n₁ n₂ A).rowSum i + (block12 m₁ m₂ n₁ n₂ A).rowSum i := by
  simp only [Matrix.rowSum_apply, Fin.sum_univ_add, block11_apply, block12_apply]

/-- Last `m₂` row sums of a `2 × 2` block matrix (`main.tex` line 816). -/
theorem block_rowSum_natAdd (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (i : Fin m₂) :
    A.rowSum (Fin.natAdd m₁ i) =
      (block21 m₁ m₂ n₁ n₂ A).rowSum i + (block22 m₁ m₂ n₁ n₂ A).rowSum i := by
  simp only [Matrix.rowSum_apply, Fin.sum_univ_add, block21_apply, block22_apply]

/-- First `n₁` column sums of a `2 × 2` block matrix (`main.tex` line 817). -/
theorem block_colSum_castAdd (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (j : Fin n₁) :
    A.colSum (Fin.castAdd n₂ j) =
      (block11 m₁ m₂ n₁ n₂ A).colSum j + (block21 m₁ m₂ n₁ n₂ A).colSum j := by
  simp only [Matrix.colSum_apply, Fin.sum_univ_add, block11_apply, block21_apply]

/-- Last `n₂` column sums of a `2 × 2` block matrix (`main.tex` line 817, using `block12` in place
of `A₂₁` as noted in the header). -/
theorem block_colSum_natAdd (m₁ m₂ n₁ n₂ : ℕ) (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ)
    (j : Fin n₂) :
    A.colSum (Fin.natAdd n₁ j) =
      (block12 m₁ m₂ n₁ n₂ A).colSum j + (block22 m₁ m₂ n₁ n₂ A).colSum j := by
  simp only [Matrix.colSum_apply, Fin.sum_univ_add, block12_apply, block22_apply]

/-- A `(0,1)`-matrix `A` of size `(m₁ + m₂) × (n₁ + n₂)` is *Ferrers-convex*
(`\ref{eq:Ferrer-convex}`) if its four blocks `A₁₁, A₁₂, A₂₁, A₂₂` satisfy that `flipBoth A₁₁`
(`180°`), `flipRows A₁₂` (`90°` CCW), `flipCols A₂₁` (`270°` CCW), and `A₂₂` (`0°` CCW) are
Ferrers matrices. -/
@[expose] def IsFerrersConvex (m₁ m₂ n₁ n₂ : ℕ)
    (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) : Prop :=
  IsFerrersMatrix (flipBoth (block11 m₁ m₂ n₁ n₂ A)) ∧
    IsFerrersMatrix (flipRows (block12 m₁ m₂ n₁ n₂ A)) ∧
    IsFerrersMatrix (flipCols (block21 m₁ m₂ n₁ n₂ A)) ∧
    IsFerrersMatrix (block22 m₁ m₂ n₁ n₂ A)

lemma isFerrersConvex_def (m₁ m₂ n₁ n₂ : ℕ)
    (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    IsFerrersConvex m₁ m₂ n₁ n₂ A ↔
      IsFerrersMatrix (flipBoth (block11 m₁ m₂ n₁ n₂ A)) ∧
        IsFerrersMatrix (flipRows (block12 m₁ m₂ n₁ n₂ A)) ∧
        IsFerrersMatrix (flipCols (block21 m₁ m₂ n₁ n₂ A)) ∧
        IsFerrersMatrix (block22 m₁ m₂ n₁ n₂ A) := Iff.rfl

lemma isFerrersConvex_iff (m₁ m₂ n₁ n₂ : ℕ)
    (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    IsFerrersConvex m₁ m₂ n₁ n₂ A ↔
      IsFerrersMatrix (flipBoth (block11 m₁ m₂ n₁ n₂ A)) ∧
        IsFerrersMatrix (flipRows (block12 m₁ m₂ n₁ n₂ A)) ∧
        IsFerrersMatrix (flipCols (block21 m₁ m₂ n₁ n₂ A)) ∧
        IsFerrersMatrix (block22 m₁ m₂ n₁ n₂ A) := Iff.rfl

/-- Characterization of `IsFerrersConvex` directly via counterclockwise rotations of Ferrers
matrices: `A₁₁` is a `180°` CCW rotation, `A₁₂` is a `90°` CCW rotation, `A₂₁` is a `270°` CCW
rotation, and `A₂₂` is a `0°` rotation (an unrotated Ferrers matrix). -/
theorem isFerrersConvex_iff_rotCCW (m₁ m₂ n₁ n₂ : ℕ)
    (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    IsFerrersConvex m₁ m₂ n₁ n₂ A ↔
      (∃ F₁₁ : Matrix (Fin m₁) (Fin n₁) ℕ,
        IsFerrersMatrix F₁₁ ∧ block11 m₁ m₂ n₁ n₂ A = rot180CCW F₁₁) ∧
      (∃ F₁₂ : Matrix (Fin n₂) (Fin m₁) ℕ,
        IsFerrersMatrix F₁₂ ∧ block12 m₁ m₂ n₁ n₂ A = rot90CCW F₁₂) ∧
      (∃ F₂₁ : Matrix (Fin n₁) (Fin m₂) ℕ,
        IsFerrersMatrix F₂₁ ∧ block21 m₁ m₂ n₁ n₂ A = rot270CCW F₂₁) ∧
      IsFerrersMatrix (block22 m₁ m₂ n₁ n₂ A) := by
  rw [isFerrersConvex_iff, isFerrersMatrix_flipBoth_iff_rot180CCW,
    isFerrersMatrix_flipRows_iff_rot90CCW, isFerrersMatrix_flipCols_iff_rot270CCW]

/-- Decidability of `IsFerrersConvex`. -/
instance instDecidableIsFerrersConvex (m₁ m₂ n₁ n₂ : ℕ)
    (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    Decidable (IsFerrersConvex m₁ m₂ n₁ n₂ A) :=
  @decidable_of_iff
    (IsFerrersMatrix (flipBoth (block11 m₁ m₂ n₁ n₂ A)) ∧
      IsFerrersMatrix (flipRows (block12 m₁ m₂ n₁ n₂ A)) ∧
      IsFerrersMatrix (flipCols (block21 m₁ m₂ n₁ n₂ A)) ∧
      IsFerrersMatrix (block22 m₁ m₂ n₁ n₂ A))
    _ (isFerrersConvex_iff m₁ m₂ n₁ n₂ A).symm inferInstance

private lemma flipBoth_transpose (B : Matrix (Fin m) (Fin n) ℕ) :
    flipBoth Bᵀ = (flipBoth B)ᵀ := rfl

private lemma flipRows_transpose (B : Matrix (Fin m) (Fin n) ℕ) :
    flipRows Bᵀ = (flipCols B)ᵀ := rfl

private lemma flipCols_transpose (B : Matrix (Fin m) (Fin n) ℕ) :
    flipCols Bᵀ = (flipRows B)ᵀ := rfl

/-- Transposition preserves `IsFerrersConvex` (swapping the off-diagonal block dimensions). -/
@[simp, grind =]
theorem isFerrersConvex_transpose_iff (m₁ m₂ n₁ n₂ : ℕ)
    (A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ) :
    IsFerrersConvex n₁ n₂ m₁ m₂ Aᵀ ↔ IsFerrersConvex m₁ m₂ n₁ n₂ A := by
  simp only [isFerrersConvex_iff, block11_transpose, block12_transpose, block21_transpose,
    block22_transpose, flipBoth_transpose, flipRows_transpose, flipCols_transpose,
    isFerrersMatrix_transpose_iff]
  tauto

lemma IsFerrersConvex.transpose {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ} (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) :
    IsFerrersConvex n₁ n₂ m₁ m₂ Aᵀ :=
  (isFerrersConvex_transpose_iff m₁ m₂ n₁ n₂ A).mpr hA

/-- First `m₁` row sums of a Ferrers-convex matrix via conjugate tuples (`main.tex` lines
812–816). -/
theorem IsFerrersConvex.rowSum_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ}
    (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) (i : Fin m₁) :
    A.rowSum (Fin.castAdd m₂ i) =
      Matrix.conjugateTuple m₁ (block11 m₁ m₂ n₁ n₂ A).colSum i.rev +
        Matrix.conjugateTuple m₁ (block12 m₁ m₂ n₁ n₂ A).colSum i.rev := by
  rw [block_rowSum_castAdd m₁ m₂ n₁ n₂ A i]
  have h11r : (block11 m₁ m₂ n₁ n₂ A).rowSum i =
      (flipBoth (block11 m₁ m₂ n₁ n₂ A)).rowSum i.rev := by
    rw [rowSum_flipBoth, Fin.rev_rev]
  have h12r : (block12 m₁ m₂ n₁ n₂ A).rowSum i =
      (flipRows (block12 m₁ m₂ n₁ n₂ A)).rowSum i.rev := by
    rw [rowSum_flipRows, Fin.rev_rev]
  rw [h11r, h12r, hA.1.rowSum_eq_conjugateTuple_colSum, hA.2.1.rowSum_eq_conjugateTuple_colSum]
  have h11 : (flipBoth (block11 m₁ m₂ n₁ n₂ A)).colSum =
      (block11 m₁ m₂ n₁ n₂ A).colSum ∘ Fin.revPerm := by
    ext j; exact colSum_flipBoth (block11 m₁ m₂ n₁ n₂ A) j
  have h12 : (flipRows (block12 m₁ m₂ n₁ n₂ A)).colSum =
      (block12 m₁ m₂ n₁ n₂ A).colSum := by
    ext j; exact colSum_flipRows (block12 m₁ m₂ n₁ n₂ A) j
  rw [h11, Matrix.conjugateTuple_comp_perm, h12]

/-- Last `m₂` row sums of a Ferrers-convex matrix via conjugate tuples (`main.tex` lines
812–816). -/
theorem IsFerrersConvex.rowSum_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ}
    (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) (i : Fin m₂) :
    A.rowSum (Fin.natAdd m₁ i) =
      Matrix.conjugateTuple m₂ (block21 m₁ m₂ n₁ n₂ A).colSum i +
        Matrix.conjugateTuple m₂ (block22 m₁ m₂ n₁ n₂ A).colSum i := by
  rw [block_rowSum_natAdd m₁ m₂ n₁ n₂ A i,
    ← rowSum_flipCols (block21 m₁ m₂ n₁ n₂ A) i,
    hA.2.2.1.rowSum_eq_conjugateTuple_colSum, hA.2.2.2.rowSum_eq_conjugateTuple_colSum]
  have h21 : (flipCols (block21 m₁ m₂ n₁ n₂ A)).colSum =
      (block21 m₁ m₂ n₁ n₂ A).colSum ∘ Fin.revPerm := by
    ext j; exact colSum_flipCols (block21 m₁ m₂ n₁ n₂ A) j
  rw [h21, Matrix.conjugateTuple_comp_perm]

/-- First `n₁` column sums of a Ferrers-convex matrix via conjugate tuples (`main.tex` lines
812–817). -/
theorem IsFerrersConvex.colSum_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ}
    (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) (j : Fin n₁) :
    A.colSum (Fin.castAdd n₂ j) =
      Matrix.conjugateTuple n₁ (block11 m₁ m₂ n₁ n₂ A).rowSum j.rev +
        Matrix.conjugateTuple n₁ (block21 m₁ m₂ n₁ n₂ A).rowSum j.rev := by
  simpa only [Matrix.rowSum_transpose, block11_transpose, block12_transpose,
    Matrix.colSum_transpose] using hA.transpose.rowSum_castAdd j

/-- Last `n₂` column sums of a Ferrers-convex matrix via conjugate tuples (repaired `main.tex`
lines 812–817, with `block12` in place of the source typo `A₂₁`). -/
theorem IsFerrersConvex.colSum_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ}
    (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) (j : Fin n₂) :
    A.colSum (Fin.natAdd n₁ j) =
      Matrix.conjugateTuple n₂ (block12 m₁ m₂ n₁ n₂ A).rowSum j +
        Matrix.conjugateTuple n₂ (block22 m₁ m₂ n₁ n₂ A).rowSum j := by
  simpa only [Matrix.rowSum_transpose, block21_transpose, block22_transpose,
    Matrix.colSum_transpose] using hA.transpose.rowSum_natAdd j

/-! ### 3. Lemma `\ref{lem:Ferrers-convex}`: convexity and unimodality -/

private lemma castAdd_lt_mk {a b : ℕ} (i : Fin (a + b)) (hi : i.1 < a) :
    Fin.castAdd b ⟨i.1, hi⟩ = i := Fin.ext rfl

private lemma natAdd_ge_mk {a b : ℕ} (i : Fin (a + b)) (hi : a ≤ i.1) :
    Fin.natAdd a ⟨i.1 - a, by omega⟩ = i := Fin.ext (by simp [Nat.add_sub_cancel' hi])

/-- **Lemma (`\ref{lem:Ferrers-convex}`):** Every Ferrers-convex matrix is convex. -/
theorem IsFerrersConvex.isConvex {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ} (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) :
    IsConvex A := by
  obtain ⟨h11, h12, h21, h22⟩ := hA
  have hzo : A.IsZeroOneValued := by
    intro i j
    rcases lt_or_ge i.1 m₁ with hi | hi <;> rcases lt_or_ge j.1 n₁ with hj | hj
    · have h := h11.isZeroOneValued (⟨i.1, hi⟩ : Fin m₁).rev (⟨j.1, hj⟩ : Fin n₁).rev
      simpa [flipBoth_apply, block11_apply, Fin.rev_rev,
        castAdd_lt_mk i hi, castAdd_lt_mk j hj] using h
    · have h := h12.isZeroOneValued (⟨i.1, hi⟩ : Fin m₁).rev ⟨j.1 - n₁, by omega⟩
      simpa [flipRows_apply, block12_apply, Fin.rev_rev,
        castAdd_lt_mk i hi, natAdd_ge_mk j hj] using h
    · have h := h21.isZeroOneValued ⟨i.1 - m₁, by omega⟩ (⟨j.1, hj⟩ : Fin n₁).rev
      simpa [flipCols_apply, block21_apply, Fin.rev_rev,
        natAdd_ge_mk i hi, castAdd_lt_mk j hj] using h
    · have h := h22.isZeroOneValued ⟨i.1 - m₁, by omega⟩ ⟨j.1 - n₁, by omega⟩
      simpa [block22_apply, natAdd_ge_mk i hi, natAdd_ge_mk j hj] using h
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12' h23' h1 h3 ↦ ?_)
    (fun j i₁ i₂ i₃ h12' h23' h1 h3 ↦ ?_)
  · rcases lt_or_ge i.1 m₁ with hi | hi
    · let i' : Fin m₁ := ⟨i.1, hi⟩
      by_cases hj2 : j₂.1 < n₁
      · have hj1 : j₁.1 < n₁ := lt_of_le_of_lt h12' hj2
        have h1' : flipBoth (block11 m₁ m₂ n₁ n₂ A) i'.rev
            (⟨j₁.1, hj1⟩ : Fin n₁).rev = 1 := by
          simpa [flipBoth_apply, block11_apply, Fin.rev_rev, i',
            castAdd_lt_mk i hi, castAdd_lt_mk j₁ hj1] using h1
        have hle : (⟨j₂.1, hj2⟩ : Fin n₁).rev ≤ (⟨j₁.1, hj1⟩ : Fin n₁).rev :=
          Fin.rev_le_rev.mpr (Fin.le_iff_val_le_val.mpr h12')
        have hres := h11.entry_eq_one le_rfl hle h1'
        simpa [flipBoth_apply, block11_apply, Fin.rev_rev, i',
          castAdd_lt_mk i hi, castAdd_lt_mk j₂ hj2] using hres
      · have hj2' : n₁ ≤ j₂.1 := not_lt.mp hj2
        have hj3 : n₁ ≤ j₃.1 := le_trans hj2' h23'
        have h3' : flipRows (block12 m₁ m₂ n₁ n₂ A) i'.rev ⟨j₃.1 - n₁, by omega⟩ = 1 := by
          simpa [flipRows_apply, block12_apply, Fin.rev_rev, i',
            castAdd_lt_mk i hi, natAdd_ge_mk j₃ hj3] using h3
        have hle : (⟨j₂.1 - n₁, by omega⟩ : Fin n₂) ≤ ⟨j₃.1 - n₁, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (by simp only; omega)
        have hres := h12.entry_eq_one le_rfl hle h3'
        simpa [flipRows_apply, block12_apply, Fin.rev_rev, i',
          castAdd_lt_mk i hi, natAdd_ge_mk j₂ hj2'] using hres
    · let i' : Fin m₂ := ⟨i.1 - m₁, by omega⟩
      by_cases hj2 : j₂.1 < n₁
      · have hj1 : j₁.1 < n₁ := lt_of_le_of_lt h12' hj2
        have h1' : flipCols (block21 m₁ m₂ n₁ n₂ A) i' (⟨j₁.1, hj1⟩ : Fin n₁).rev = 1 := by
          simpa [flipCols_apply, block21_apply, Fin.rev_rev, i',
            natAdd_ge_mk i hi, castAdd_lt_mk j₁ hj1] using h1
        have hle : (⟨j₂.1, hj2⟩ : Fin n₁).rev ≤ (⟨j₁.1, hj1⟩ : Fin n₁).rev :=
          Fin.rev_le_rev.mpr (Fin.le_iff_val_le_val.mpr h12')
        have hres := h21.entry_eq_one le_rfl hle h1'
        simpa [flipCols_apply, block21_apply, Fin.rev_rev, i',
          natAdd_ge_mk i hi, castAdd_lt_mk j₂ hj2] using hres
      · have hj2' : n₁ ≤ j₂.1 := not_lt.mp hj2
        have hj3 : n₁ ≤ j₃.1 := le_trans hj2' h23'
        have h3' : block22 m₁ m₂ n₁ n₂ A i' ⟨j₃.1 - n₁, by omega⟩ = 1 := by
          simpa [block22_apply, i', natAdd_ge_mk i hi, natAdd_ge_mk j₃ hj3] using h3
        have hle : (⟨j₂.1 - n₁, by omega⟩ : Fin n₂) ≤ ⟨j₃.1 - n₁, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (by simp only; omega)
        have hres := h22.entry_eq_one le_rfl hle h3'
        simpa [block22_apply, i', natAdd_ge_mk i hi, natAdd_ge_mk j₂ hj2'] using hres
  · rcases lt_or_ge j.1 n₁ with hj | hj
    · let j' : Fin n₁ := ⟨j.1, hj⟩
      by_cases hi2 : i₂.1 < m₁
      · have hi1 : i₁.1 < m₁ := lt_of_le_of_lt h12' hi2
        have h1' : flipBoth (block11 m₁ m₂ n₁ n₂ A) (⟨i₁.1, hi1⟩ : Fin m₁).rev j'.rev = 1 := by
          simpa [flipBoth_apply, block11_apply, Fin.rev_rev, j',
            castAdd_lt_mk i₁ hi1, castAdd_lt_mk j hj] using h1
        have hle : (⟨i₂.1, hi2⟩ : Fin m₁).rev ≤ (⟨i₁.1, hi1⟩ : Fin m₁).rev :=
          Fin.rev_le_rev.mpr (Fin.le_iff_val_le_val.mpr h12')
        have hres := h11.entry_eq_one hle le_rfl h1'
        simpa [flipBoth_apply, block11_apply, Fin.rev_rev, j',
          castAdd_lt_mk i₂ hi2, castAdd_lt_mk j hj] using hres
      · have hi2' : m₁ ≤ i₂.1 := not_lt.mp hi2
        have hi3 : m₁ ≤ i₃.1 := le_trans hi2' h23'
        have h3' : flipCols (block21 m₁ m₂ n₁ n₂ A) ⟨i₃.1 - m₁, by omega⟩ j'.rev = 1 := by
          simpa [flipCols_apply, block21_apply, Fin.rev_rev, j',
            natAdd_ge_mk i₃ hi3, castAdd_lt_mk j hj] using h3
        have hle : (⟨i₂.1 - m₁, by omega⟩ : Fin m₂) ≤ ⟨i₃.1 - m₁, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (by simp only; omega)
        have hres := h21.entry_eq_one hle le_rfl h3'
        simpa [flipCols_apply, block21_apply, Fin.rev_rev, j',
          natAdd_ge_mk i₂ hi2', castAdd_lt_mk j hj] using hres
    · let j' : Fin n₂ := ⟨j.1 - n₁, by omega⟩
      by_cases hi2 : i₂.1 < m₁
      · have hi1 : i₁.1 < m₁ := lt_of_le_of_lt h12' hi2
        have h1' : flipRows (block12 m₁ m₂ n₁ n₂ A) (⟨i₁.1, hi1⟩ : Fin m₁).rev j' = 1 := by
          simpa [flipRows_apply, block12_apply, Fin.rev_rev, j',
            castAdd_lt_mk i₁ hi1, natAdd_ge_mk j hj] using h1
        have hle : (⟨i₂.1, hi2⟩ : Fin m₁).rev ≤ (⟨i₁.1, hi1⟩ : Fin m₁).rev :=
          Fin.rev_le_rev.mpr (Fin.le_iff_val_le_val.mpr h12')
        have hres := h12.entry_eq_one hle le_rfl h1'
        simpa [flipRows_apply, block12_apply, Fin.rev_rev, j',
          castAdd_lt_mk i₂ hi2, natAdd_ge_mk j hj] using hres
      · have hi2' : m₁ ≤ i₂.1 := not_lt.mp hi2
        have hi3 : m₁ ≤ i₃.1 := le_trans hi2' h23'
        have h3' : block22 m₁ m₂ n₁ n₂ A ⟨i₃.1 - m₁, by omega⟩ j' = 1 := by
          simpa [block22_apply, j', natAdd_ge_mk i₃ hi3, natAdd_ge_mk j hj] using h3
        have hle : (⟨i₂.1 - m₁, by omega⟩ : Fin m₂) ≤ ⟨i₃.1 - m₁, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (by simp only; omega)
        have hres := h22.entry_eq_one hle le_rfl h3'
        simpa [block22_apply, j', natAdd_ge_mk i₂ hi2', natAdd_ge_mk j hj] using hres

private lemma isUnimodalFin_of_mono_anti_split {m₁ m₂ : ℕ} (hm : 0 < m₁ + m₂)
    (a : Fin (m₁ + m₂) → ℕ)
    (hmono : ∀ i₁ i₂ : Fin (m₁ + m₂), i₁ ≤ i₂ → i₂.1 < m₁ → a i₁ ≤ a i₂)
    (hanti : ∀ i₁ i₂ : Fin (m₁ + m₂), m₁ ≤ i₁.1 → i₁ ≤ i₂ → a i₂ ≤ a i₁) :
    IsUnimodalFin a := by
  by_cases hm1 : m₁ = 0
  · refine ⟨⟨0, hm⟩, fun i j hij hjk ↦ ?_, fun i j _ hij ↦ hanti i j (by omega) hij⟩
    have hij' : i.1 ≤ j.1 := hij
    have hjk' : j.1 ≤ 0 := hjk
    have hij_eq : i = j := Fin.ext (by omega)
    rw [hij_eq]
  · by_cases hm2 : m₂ = 0
    · refine ⟨⟨m₁ - 1, by omega⟩,
        fun i j hij hjk ↦ hmono i j hij (by have h : j.1 ≤ m₁ - 1 := hjk; omega),
        fun i j hki hij ↦ ?_⟩
      have hki' : m₁ - 1 ≤ i.1 := hki
      have hij' : i.1 ≤ j.1 := hij
      have hjlt : j.1 < m₁ + m₂ := j.2
      have hji_eq : j = i := Fin.ext (by omega)
      rw [hji_eq]
    · let p₀ : Fin (m₁ + m₂) := ⟨m₁ - 1, by omega⟩
      let p₁ : Fin (m₁ + m₂) := ⟨m₁, by omega⟩
      rcases le_total (a p₀) (a p₁) with hp | hp
      · refine ⟨p₁, fun i j hij hjp ↦ ?_, fun i j hpi hij ↦ hanti i j hpi hij⟩
        by_cases hjlt : j.1 < m₁
        · exact hmono i j hij hjlt
        · have hjp' : j.1 ≤ m₁ := hjp
          have hij' : i.1 ≤ j.1 := hij
          have hj_eq : j = p₁ := Fin.ext (by dsimp [p₁]; omega)
          rw [hj_eq]
          by_cases hilt : i.1 < m₁
          · have hip0 : i ≤ p₀ := Fin.le_iff_val_le_val.mpr (by dsimp [p₀]; omega)
            exact le_trans (hmono i p₀ hip0 (by dsimp [p₀]; omega)) hp
          · have hi_eq : i = p₁ := Fin.ext (by dsimp [p₁]; omega)
            rw [hi_eq]
      · refine ⟨p₀, fun i j hij hjp ↦ hmono i j hij (by have h : j.1 ≤ m₁ - 1 := hjp; omega),
          fun i j hpi hij ↦ ?_⟩
        by_cases him1 : m₁ ≤ i.1
        · exact hanti i j him1 hij
        · have hpi' : m₁ - 1 ≤ i.1 := hpi
          have hi_eq : i = p₀ := Fin.ext (by dsimp [p₀]; omega)
          rw [hi_eq]
          by_cases hjm1 : m₁ ≤ j.1
          · have hp1j : p₁ ≤ j := Fin.le_iff_val_le_val.mpr hjm1
            exact le_trans (hanti p₁ j le_rfl hp1j) hp
          · have hij' : i.1 ≤ j.1 := hij
            have hj_eq : j = p₀ := Fin.ext (by dsimp [p₀]; omega)
            rw [hj_eq]

/-- **Lemma (`\ref{lem:Ferrers-convex}`):** Every Ferrers-convex matrix with at least one row
has a unimodal row-sum vector (`IsUnimodalFin A.rowSum`). -/
theorem IsFerrersConvex.isUnimodalFin_rowSum {m₁ m₂ n₁ n₂ : ℕ} (hm : 0 < m₁ + m₂)
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ} (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) :
    IsUnimodalFin A.rowSum := by
  refine isUnimodalFin_of_mono_anti_split hm A.rowSum ?_ ?_
  · intro i₁ i₂ hle hi2
    have hi1 : i₁.1 < m₁ := lt_of_le_of_lt hle hi2
    have hb11 : ∀ k (hk : k < m₁), (block11 m₁ m₂ n₁ n₂ A).rowSum ⟨k, hk⟩ =
        (flipBoth (block11 m₁ m₂ n₁ n₂ A)).rowSum (⟨k, hk⟩ : Fin m₁).rev := fun k hk ↦ by
      rw [rowSum_flipBoth, Fin.rev_rev]
    have hb12 : ∀ k (hk : k < m₁), (block12 m₁ m₂ n₁ n₂ A).rowSum ⟨k, hk⟩ =
        (flipRows (block12 m₁ m₂ n₁ n₂ A)).rowSum (⟨k, hk⟩ : Fin m₁).rev := fun k hk ↦ by
      rw [rowSum_flipRows, Fin.rev_rev]
    rw [← castAdd_lt_mk i₁ hi1, ← castAdd_lt_mk i₂ hi2,
      block_rowSum_castAdd m₁ m₂ n₁ n₂ A, block_rowSum_castAdd m₁ m₂ n₁ n₂ A,
      hb11 i₁.1 hi1, hb11 i₂.1 hi2, hb12 i₁.1 hi1, hb12 i₂.1 hi2]
    have hrev : (⟨i₂.1, hi2⟩ : Fin m₁).rev ≤ (⟨i₁.1, hi1⟩ : Fin m₁).rev :=
      Fin.rev_le_rev.mpr hle
    exact add_le_add (hA.1.antitone_rowSum hrev) (hA.2.1.antitone_rowSum hrev)
  · intro i₁ i₂ hi1 hle
    have hi2 : m₁ ≤ i₂.1 := le_trans hi1 hle
    rw [← natAdd_ge_mk i₁ hi1, ← natAdd_ge_mk i₂ hi2,
      block_rowSum_natAdd m₁ m₂ n₁ n₂ A, block_rowSum_natAdd m₁ m₂ n₁ n₂ A,
      ← rowSum_flipCols (block21 m₁ m₂ n₁ n₂ A) ⟨i₁.1 - m₁, by omega⟩,
      ← rowSum_flipCols (block21 m₁ m₂ n₁ n₂ A) ⟨i₂.1 - m₁, by omega⟩]
    have hsub : (⟨i₁.1 - m₁, by omega⟩ : Fin m₂) ≤ ⟨i₂.1 - m₁, by omega⟩ :=
      Fin.le_iff_val_le_val.mpr (by simp only; omega)
    exact add_le_add (hA.2.2.1.antitone_rowSum hsub) (hA.2.2.2.antitone_rowSum hsub)

/-- **Lemma (`\ref{lem:Ferrers-convex}`):** Every Ferrers-convex matrix with at least one column
has a unimodal column-sum vector (`IsUnimodalFin A.colSum`). -/
theorem IsFerrersConvex.isUnimodalFin_colSum {m₁ m₂ n₁ n₂ : ℕ} (hn : 0 < n₁ + n₂)
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ} (hA : IsFerrersConvex m₁ m₂ n₁ n₂ A) :
    IsUnimodalFin A.colSum := by
  simpa only [Matrix.rowSum_transpose] using hA.transpose.isUnimodalFin_rowSum hn

/-! ### 4. Example `\ref{ex:Ferrers}` (`7 × 9` Ferrers-convex matrix) -/

/-- Explicit `7 × 9` matrix from Example `\ref{ex:Ferrers}` (`main.tex` lines 825–835; note the
prose typo "$9 \times 7$" on line 822). -/
@[expose] def exFerrersMatrix : Matrix (Fin 7) (Fin 9) ℕ :=
  Matrix.of ![
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 1, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 0, 0],
    ![0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0]
  ]

lemma exFerrersMatrix_def :
    exFerrersMatrix = Matrix.of ![
      ![0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 1, 0, 0, 0],
      ![1, 1, 1, 1, 1, 1, 1, 0, 0],
      ![0, 1, 1, 1, 1, 1, 1, 1, 1],
      ![0, 0, 0, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0]
    ] := rfl

@[simp, grind =]
lemma exFerrersMatrix_apply (i : Fin 7) (j : Fin 9) :
    exFerrersMatrix i j = (![
      ![0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 1, 0, 0, 0],
      ![1, 1, 1, 1, 1, 1, 1, 0, 0],
      ![0, 1, 1, 1, 1, 1, 1, 1, 1],
      ![0, 0, 0, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0]
    ] : Fin 7 → Fin 9 → ℕ) i j := rfl

/-- Example `\ref{ex:Ferrers}`: `exFerrersMatrix` is Ferrers-convex with block dimensions
`m₁ = 4, m₂ = 3, n₁ = 4, n₂ = 5`. -/
theorem exFerrersMatrix_isFerrersConvex :
    IsFerrersConvex 4 3 4 5 exFerrersMatrix := by
  decide

/-- Line sums and convexity/unimodality of `exFerrersMatrix` (`\ref{ex:Ferrers}`). -/
theorem exFerrersMatrix_lineSums_and_convex :
    exFerrersMatrix.rowSum = ![1, 3, 4, 7, 8, 2, 1] ∧
      exFerrersMatrix.colSum = ![1, 2, 4, 7, 5, 3, 2, 1, 1] ∧
      IsConvex exFerrersMatrix ∧
      IsUnimodalFin exFerrersMatrix.rowSum ∧
      IsUnimodalFin exFerrersMatrix.colSum :=
  ⟨funext_iff.mpr (by decide), funext_iff.mpr (by decide),
    exFerrersMatrix_isFerrersConvex.isConvex,
    exFerrersMatrix_isFerrersConvex.isUnimodalFin_rowSum (by decide),
    exFerrersMatrix_isFerrersConvex.isUnimodalFin_colSum (by decide)⟩

/-! ### 5. Example `\ref{ex:Ferrers2}` (repaired) and non-uniqueness from line sums -/

/-- The `n × n` `{0, 1}`-matrix `A_n` from Example `\ref{ex:Ferrers2}` with `1`s on the main
diagonal and superdiagonal (`a_{ij} = 1` iff `i ≤ j ≤ i + 1`). -/
@[expose] def superdiagDiagMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 1 then 1 else 0

lemma superdiagDiagMatrix_def (n : ℕ) :
    superdiagDiagMatrix n =
      Matrix.of fun i j ↦ if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 1 then 1 else 0 := rfl

@[simp, grind =]
lemma superdiagDiagMatrix_apply (n : ℕ) (i j : Fin n) :
    superdiagDiagMatrix n i j = if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 1 then 1 else 0 := rfl

theorem isZeroOneValued_superdiagDiagMatrix (n : ℕ) :
    (superdiagDiagMatrix n).IsZeroOneValued := by
  intro i j
  simp only [superdiagDiagMatrix_apply]
  split_ifs <;> simp

theorem isConvex_superdiagDiagMatrix (n : ℕ) : IsConvex (superdiagDiagMatrix n) := by
  have hzo := isZeroOneValued_superdiagDiagMatrix n
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_)
    (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
  · simp only [superdiagDiagMatrix_apply] at h1 h3 ⊢
    split_ifs at h1 h3 with hc1 hc3
    have hmid : i.1 ≤ j₂.1 ∧ j₂.1 ≤ i.1 + 1 :=
      ⟨le_trans hc1.1 (Fin.le_def.mp h12), le_trans (Fin.le_def.mp h23) hc3.2⟩
    simp [hmid]
  · simp only [superdiagDiagMatrix_apply] at h1 h3 ⊢
    split_ifs at h1 h3 with hc1 hc3
    have hmid : i₂.1 ≤ j.1 ∧ j.1 ≤ i₂.1 + 1 :=
      ⟨le_trans (Fin.le_def.mp h23) hc3.1,
        le_trans hc1.2 (Nat.add_le_add_right (Fin.le_def.mp h12) 1)⟩
    simp [hmid]

theorem rowSum_superdiagDiagMatrix (n : ℕ) (i : Fin n) :
    (superdiagDiagMatrix n).rowSum i = if i.1 + 1 < n then 2 else 1 := by
  rw [rowSum_eq_card_filter (isZeroOneValued_superdiagDiagMatrix n)]
  have hmem : ∀ j : Fin n, superdiagDiagMatrix n i j = 1 ↔ i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 1 := by
    intro j; simp [superdiagDiagMatrix_apply]
  by_cases hi : i.1 + 1 < n
  · have hfilt : (univ.filter fun j : Fin n ↦ superdiagDiagMatrix n i j = 1) =
        {i, ⟨i.1 + 1, hi⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, hmem, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    simp [hi]
  · have hfilt : (univ.filter fun j : Fin n ↦ superdiagDiagMatrix n i j = 1) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, hmem, mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, card_singleton]
    simp [hi]

theorem colSum_superdiagDiagMatrix (n : ℕ) (j : Fin n) :
    (superdiagDiagMatrix n).colSum j = if j.1 = 0 then 1 else 2 := by
  rw [colSum_eq_card_filter (isZeroOneValued_superdiagDiagMatrix n)]
  have hmem : ∀ i : Fin n, superdiagDiagMatrix n i j = 1 ↔ i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 1 := by
    intro i; simp [superdiagDiagMatrix_apply]
  by_cases hj : j.1 = 0
  · have hfilt : (univ.filter fun i : Fin n ↦ superdiagDiagMatrix n i j = 1) = {j} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, hmem, mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, card_singleton]
    simp [hj]
  · have hfilt : (univ.filter fun i : Fin n ↦ superdiagDiagMatrix n i j = 1) =
        {⟨j.1 - 1, by omega⟩, j} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, hmem, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, card_pair (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    simp [hj]

theorem hasNoZeroLines_superdiagDiagMatrix (n : ℕ) :
    HasNoZeroLines (superdiagDiagMatrix n) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [rowSum_superdiagDiagMatrix]; split_ifs <;> omega
  · rw [colSum_superdiagDiagMatrix]; split_ifs <;> omega

theorem isSESource_zero_superdiagDiagMatrix {n : ℕ} (hn : 0 < n) :
    IsSESource (superdiagDiagMatrix n) (⟨0, hn⟩, ⟨0, hn⟩) := by
  refine ⟨by simp [superdiagDiagMatrix_apply], fun p hp ↦ ?_⟩
  simp only [superdiagDiagMatrix_apply] at hp
  split_ifs at hp with hband
  have hdiag : ∀ k : ℕ, ∀ hk : k < n,
      Relation.ReflTransGen (seStep (superdiagDiagMatrix n))
        (⟨0, hn⟩, ⟨0, hn⟩) (⟨k, hk⟩, ⟨k, hk⟩) := by
    intro k hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ r ih =>
      have hr : r < n := Nat.lt_of_succ_lt hk
      have h1 : Relation.ReflTransGen (seStep (superdiagDiagMatrix n))
          (⟨r, hr⟩, ⟨r, hr⟩) (⟨r, hr⟩, ⟨r + 1, hk⟩) :=
        Relation.ReflTransGen.single ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩
      have h2 : Relation.ReflTransGen (seStep (superdiagDiagMatrix n))
          (⟨r, hr⟩, ⟨r + 1, hk⟩) (⟨r + 1, hk⟩, ⟨r + 1, hk⟩) :=
        Relation.ReflTransGen.single ⟨by simp, by simp, Or.inr ⟨rfl, rfl⟩⟩
      exact (ih hr).trans (h1.trans h2)
  have hbase := hdiag p.1.1 p.1.2
  by_cases heq : p.2.1 = p.1.1
  · have hp_eq : p = (⟨p.1.1, p.1.2⟩, ⟨p.1.1, p.1.2⟩) := Prod.ext rfl (Fin.ext heq)
    rwa [hp_eq]
  · have hsucc : p.2.1 = p.1.1 + 1 := by omega
    have hstep : seStep (superdiagDiagMatrix n) (⟨p.1.1, p.1.2⟩, ⟨p.1.1, p.1.2⟩) p :=
      ⟨by simp, by simp [hband], Or.inl ⟨rfl, by simp [hsucc]⟩⟩
    exact hbase.tail hstep

theorem isRookConnected_superdiagDiagMatrix {n : ℕ} (hn : 0 < n) :
    IsRookConnected (superdiagDiagMatrix n) :=
  (isSESource_zero_superdiagDiagMatrix hn).isRookConnected
    (isZeroOneValued_superdiagDiagMatrix n) (hasNoZeroLines_superdiagDiagMatrix n)

/-- For every `n > 0`, `superdiagDiagMatrix n` is a polyomino (hence connected and convex). -/
theorem isPolyomino_superdiagDiagMatrix {n : ℕ} (hn : 0 < n) :
    IsPolyomino (superdiagDiagMatrix n) :=
  ⟨isConvex_superdiagDiagMatrix n, isRookConnected_superdiagDiagMatrix hn⟩

/-- For every `n > 0`, the row-sum vector `(2, ..., 2, 1)` of `superdiagDiagMatrix n` is
unimodal. -/
theorem isUnimodalFin_rowSum_superdiagDiagMatrix {n : ℕ} (hn : 0 < n) :
    IsUnimodalFin (superdiagDiagMatrix n).rowSum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine IsUnimodalFin.of_antitone fun i j hij ↦ ?_
  simp only [rowSum_superdiagDiagMatrix]
  split_ifs <;> omega

/-- For every `n > 0`, the column-sum vector `(1, 2, ..., 2)` of `superdiagDiagMatrix n` is
unimodal. -/
theorem isUnimodalFin_colSum_superdiagDiagMatrix {n : ℕ} (hn : 0 < n) :
    IsUnimodalFin (superdiagDiagMatrix n).colSum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine IsUnimodalFin.of_monotone fun i j hij ↦ ?_
  simp only [colSum_superdiagDiagMatrix]
  split_ifs <;> omega

/-- Counterexample witness for `\ref{ex:Ferrers2}` (`n = 1`): `superdiagDiagMatrix 1` is
Ferrers-convex with degenerate split `(1, 0, 1, 0)`. -/
theorem superdiagDiagMatrix_one_isFerrersConvex :
    IsFerrersConvex 1 0 1 0 (superdiagDiagMatrix 1) := by
  decide

/-- For `n = 1`, no split with all four block dimensions positive exists since `1 < 2`. -/
theorem superdiagDiagMatrix_one_no_pos_split :
    ¬ ∃ m₁ m₂ n₁ n₂ : ℕ, 0 < m₁ ∧ 0 < m₂ ∧ 0 < n₁ ∧ 0 < n₂ ∧ m₁ + m₂ = 1 ∧ n₁ + n₂ = 1 := by
  rintro ⟨m₁, m₂, _, _, hm1, hm2, _, _, hm, _⟩
  omega

/-- Counterexample witness for `\ref{ex:Ferrers2}` (`n = 2`): `superdiagDiagMatrix 2` is
Ferrers-convex with positive block dimensions `(1, 1, 1, 1)`. -/
theorem superdiagDiagMatrix_two_isFerrersConvex :
    IsFerrersConvex 1 1 1 1 (superdiagDiagMatrix 2) := by
  decide

/-- Counterexample witness for `\ref{ex:Ferrers2}` (`n = 3`): `superdiagDiagMatrix 3` is
Ferrers-convex with positive block dimensions `(1, 2, 2, 1)`. -/
theorem superdiagDiagMatrix_three_isFerrersConvex :
    IsFerrersConvex 1 2 2 1 (superdiagDiagMatrix 3) := by
  decide

private theorem not_isFerrersConvex_superdiag_entries {m₁ m₂ n₁ n₂ : ℕ}
    (hm4 : 4 ≤ m₁ + m₂) (hmn : m₁ + m₂ = n₁ + n₂)
    {A : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℕ}
    (hA_eq : ∀ i j, A i j = if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 1 then 1 else 0) :
    ¬ IsFerrersConvex m₁ m₂ n₁ n₂ A := by
  rintro ⟨h11, h12, h21, h22⟩
  have hm1 : m₁ ≤ 1 := by
    by_contra hm1_gt
    have hm1_ge : 2 ≤ m₁ := not_le.mp hm1_gt
    by_cases hn1 : 1 ≤ n₁
    · have h00 : flipBoth (block11 m₁ m₂ n₁ n₂ A)
          (⟨0, by omega⟩ : Fin m₁).rev (⟨0, hn1⟩ : Fin n₁).rev = 1 := by
        simp [flipBoth_apply, block11_apply, Fin.rev_rev, hA_eq]
      have h10 := h11.entry_eq_one (i' := (⟨1, by omega⟩ : Fin m₁).rev)
        (Fin.rev_le_rev.mpr (Fin.le_iff_val_le_val.mpr (by simp))) le_rfl h00
      simp [flipBoth_apply, block11_apply, Fin.rev_rev, hA_eq] at h10
    · have hn1_eq : n₁ = 0 := by omega
      have hn2_ge : 2 ≤ n₂ := by omega
      have h01 : flipRows (block12 m₁ m₂ n₁ n₂ A)
          (⟨0, by omega⟩ : Fin m₁).rev ⟨1, by omega⟩ = 1 := by
        simp [flipRows_apply, block12_apply, Fin.rev_rev, hA_eq, hn1_eq]
      have h10 := h12.entry_eq_one (i' := (⟨1, by omega⟩ : Fin m₁).rev)
        (j' := (⟨0, by omega⟩ : Fin n₂))
        (Fin.rev_le_rev.mpr (Fin.le_iff_val_le_val.mpr (by simp)))
        (Fin.le_iff_val_le_val.mpr (by simp)) h01
      simp [flipRows_apply, block12_apply, Fin.rev_rev, hA_eq, hn1_eq] at h10
  by_cases hn1 : n₁ ≤ 3
  · have h23 : block22 m₁ m₂ n₁ n₂ A ⟨2 - m₁, by omega⟩ ⟨3 - n₁, by omega⟩ = 1 := by
      simp [block22_apply, hA_eq]; omega
    have h13 := h22.entry_eq_one (i' := (⟨1 - m₁, by omega⟩ : Fin m₂))
      (Fin.le_iff_val_le_val.mpr (by simp; omega)) le_rfl h23
    simp [block22_apply, hA_eq] at h13
    omega
  · have hn1_ge : 4 ≤ n₁ := not_le.mp hn1
    have h33 : flipCols (block21 m₁ m₂ n₁ n₂ A)
        ⟨3 - m₁, by omega⟩ (⟨3, by omega⟩ : Fin n₁).rev = 1 := by
      simp [flipCols_apply, block21_apply, Fin.rev_rev, hA_eq]; omega
    have h13 := h21.entry_eq_one (i' := (⟨1 - m₁, by omega⟩ : Fin m₂))
      (Fin.le_iff_val_le_val.mpr (by simp; omega)) le_rfl h33
    simp [flipCols_apply, block21_apply, Fin.rev_rev, hA_eq] at h13
    omega

/-- Sharp characterization for Example `\ref{ex:Ferrers2}`: for every `n ≥ 4` and every block
split `m₁ + m₂ = n`, `n₁ + n₂ = n`, `superdiagDiagMatrix n` is not Ferrers-convex. -/
theorem superdiagDiagMatrix_not_isFerrersConvex_of_four_le {n : ℕ} (hn4 : 4 ≤ n)
    (m₁ m₂ n₁ n₂ : ℕ) (hm : m₁ + m₂ = n) (hn : n₁ + n₂ = n) :
    ¬ IsFerrersConvex m₁ m₂ n₁ n₂
      (Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) (superdiagDiagMatrix n)) := by
  refine not_isFerrersConvex_superdiag_entries (by omega) (by omega) fun i j ↦ ?_
  simp [Matrix.reindex_apply, superdiagDiagMatrix_apply]

/-- Concrete `n = 4` instance (`A₄` in `\ref{ex:Ferrers2}`, `main.tex` lines 857–866): for all
block splits `m₁ + m₂ = 4`, `n₁ + n₂ = 4`, `superdiagDiagMatrix 4` is not Ferrers-convex. -/
theorem superdiagDiagMatrix_four_not_isFerrersConvex (m₁ m₂ n₁ n₂ : ℕ)
    (hm : m₁ + m₂ = 4) (hn : n₁ + n₂ = 4) :
    ¬ IsFerrersConvex m₁ m₂ n₁ n₂
      (Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) (superdiagDiagMatrix 4)) :=
  superdiagDiagMatrix_not_isFerrersConvex_of_four_le le_rfl m₁ m₂ n₁ n₂ hm hn

/-- First `3 × 2` matrix of the non-uniqueness pair in Example `\ref{ex:Ferrers2}` (`main.tex`
lines 870–875). -/
@[expose] def ferrersNonUniqueA : Matrix (Fin 3) (Fin 2) ℕ :=
  Matrix.of ![ ![1, 0], ![1, 1], ![0, 1] ]

/-- Second `3 × 2` matrix of the non-uniqueness pair in Example `\ref{ex:Ferrers2}` (`main.tex`
lines 870–875). -/
@[expose] def ferrersNonUniqueB : Matrix (Fin 3) (Fin 2) ℕ :=
  Matrix.of ![ ![0, 1], ![1, 1], ![1, 0] ]

lemma ferrersNonUniqueA_def :
    ferrersNonUniqueA = Matrix.of ![ ![1, 0], ![1, 1], ![0, 1] ] := rfl

lemma ferrersNonUniqueB_def :
    ferrersNonUniqueB = Matrix.of ![ ![0, 1], ![1, 1], ![1, 0] ] := rfl

@[simp, grind =]
lemma ferrersNonUniqueA_apply (i : Fin 3) (j : Fin 2) :
    ferrersNonUniqueA i j = (![ ![1, 0], ![1, 1], ![0, 1] ] : Fin 3 → Fin 2 → ℕ) i j := rfl

@[simp, grind =]
lemma ferrersNonUniqueB_apply (i : Fin 3) (j : Fin 2) :
    ferrersNonUniqueB i j = (![ ![0, 1], ![1, 1], ![1, 0] ] : Fin 3 → Fin 2 → ℕ) i j := rfl

/-- Non-uniqueness example (`main.tex` lines 870–875): `ferrersNonUniqueA` and
`ferrersNonUniqueB` are distinct `3 × 2` Ferrers-convex matrices sharing row sums `R = (1, 2, 1)`
and column sums `S = (2, 2)`. -/
theorem ferrersNonUnique_pair :
    ferrersNonUniqueA ≠ ferrersNonUniqueB ∧
      IsFerrersConvex 2 1 1 1 ferrersNonUniqueA ∧
      IsFerrersConvex 1 2 1 1 ferrersNonUniqueA ∧
      IsFerrersConvex 2 1 1 1 ferrersNonUniqueB ∧
      IsFerrersConvex 1 2 1 1 ferrersNonUniqueB ∧
      ferrersNonUniqueA.rowSum = ![1, 2, 1] ∧
      ferrersNonUniqueB.rowSum = ![1, 2, 1] ∧
      ferrersNonUniqueA.colSum = ![2, 2] ∧
      ferrersNonUniqueB.colSum = ![2, 2] :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    funext_iff.mpr (by decide), funext_iff.mpr (by decide),
    funext_iff.mpr (by decide), funext_iff.mpr (by decide)⟩

end Papers.arxiv_2101_04148
