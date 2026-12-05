module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2101_04148.Defs

/-!
# Interchanges Preserving Convexity and Ryser's Interchange Theorem

Formalization of Ryser's interchange connectedness theorem (Section 1) and the block
characterization of convexity-preserving interchanges (Section 4, `\ref{pr:convex-interchange}`)
from Richard A. Brualdi and Geir Dahl, *Convex $(0,1)$-Matrices and Their Epitopes*
(`arXiv:2101.04148v1`).

## Main declarations

* `Papers.arxiv_2101_04148.J1`, `Papers.arxiv_2101_04148.J2`: the near-all-ones blocks
  $J^1_{k,l}$ and $J^2_{k,l}$.
* `Papers.arxiv_2101_04148.HasConvexInterchangeBlock`: the $3 \times 3$ block structure
  `\ref{eq:A-form}` characterizing convexity-preserving interchanges.
* `Papers.arxiv_2101_04148.interval_shift_of_interchange_lines`,
  `Papers.arxiv_2101_04148.exists_interval_shift_of_convex_interchange`: line-interval shift
  lemmas showing each modified line shifts its support interval by `1`.
* `Papers.arxiv_2101_04148.exists_convex_interchange_iff_blockForm`:
  proposition `\ref{pr:convex-interchange}`.
* `Papers.arxiv_2101_04148.zeroOneClass_interchange_connected`: Ryser's interchange theorem
  showing every Ryser class $\mathcal{A}(R, S)$ is connected under `2 × 2` interchanges.

## Source correspondence

Corresponds to Section 1 ($\mathcal{A}(R, S)$ interchange connectivity) and Section 4
(`\ref{pr:convex-interchange}`, `\ref{eq:A-form}`) of `main.tex`
(`arXiv:2101.04148v1`).

## Formalization notes

None. (Note that the bottom-left block label `A_{11}` in `\ref{eq:A-form}` of `arXiv:2101.04148v1`
is a minor typographical label for `A_{31}`; `\ref{pr:convex-interchange}` itself is unaffected.)
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 1. Transpose and reflection symmetries for interchanges and supports -/

@[simp, grind =] lemma applyInterchange_transpose (A : Matrix (Fin m) (Fin n) ℕ)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (applyInterchange A i₁ i₂ j₁ j₂)ᵀ = applyInterchange Aᵀ j₁ j₂ i₁ i₂ := by
  ext j i; simp only [Matrix.transpose_apply, applyInterchange_apply, and_comm]

/-- Transposition preserves the `2 × 2` interchange relation. -/
@[simp, grind =] lemma isInterchange_transpose_iff (A B : Matrix (Fin m) (Fin n) ℕ) :
    IsInterchange Aᵀ Bᵀ ↔ IsInterchange A B := by
  have hfwd : ∀ {p q : ℕ} {X Y : Matrix (Fin p) (Fin q) ℕ},
      IsInterchange X Y → IsInterchange Xᵀ Yᵀ := by
    rintro p q X Y ⟨i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩
    refine ⟨j₁, j₂, i₁, i₂, hj, hi, ?_, fun j i hji ↦ hout i j hji.symm⟩
    rcases hswap with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact Or.inl ⟨h1, h3, h2, h4, h5, h7, h6, h8⟩
    · exact Or.inr ⟨h1, h3, h2, h4, h5, h7, h6, h8⟩
  exact ⟨fun h ↦ by simpa using hfwd h, hfwd⟩

/-- Horizontal reflection preserves the `2 × 2` interchange relation. -/
@[simp, grind =] lemma isInterchange_flipCols_iff (A B : Matrix (Fin m) (Fin n) ℕ) :
    IsInterchange (flipCols A) (flipCols B) ↔ IsInterchange A B := by
  have hfwd : ∀ X Y : Matrix (Fin m) (Fin n) ℕ,
      IsInterchange X Y → IsInterchange (flipCols X) (flipCols Y) := by
    rintro X Y ⟨i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩
    refine ⟨i₁, i₂, j₂.rev, j₁.rev, hi, Fin.rev_lt_rev.mpr hj, ?_, fun i j hij ↦ ?_⟩
    · simp only [flipCols_apply, Fin.rev_rev]
      rcases hswap with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
        [exact Or.inr ⟨h2, h1, h4, h3, h6, h5, h8, h7⟩;
          exact Or.inl ⟨h2, h1, h4, h3, h6, h5, h8, h7⟩]
    · apply hout; rcases hij with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr
          ⟨fun h ↦ hb (h ▸ (Fin.rev_rev j).symm), fun h ↦ ha (h ▸ (Fin.rev_rev j).symm)⟩
  exact ⟨fun h ↦ by simpa using hfwd (flipCols A) (flipCols B) h, hfwd A B⟩

@[simp, grind =] lemma rowSupport_transpose (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    rowSupport Aᵀ j = colSupport A j := by ext i; simp [Matrix.transpose_apply]

@[simp, grind =] lemma colSupport_transpose (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    colSupport Aᵀ i = rowSupport A i := by ext j; simp [Matrix.transpose_apply]

/-! ### 2. Near-all-ones blocks `J1`, `J2`, and block structure `\ref{eq:A-form}` -/

/-- The `k × l` matrix $J^1_{k,l}$ obtained from $J_{k,l}$ by changing `(0, 0)` and `(k-1, l-1)`
to `0` (for `k, l ≥ 2`). -/
def J1 (k l : ℕ) : Matrix (Fin k) (Fin l) ℕ :=
  Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 + 1 = k ∧ j.1 + 1 = l) then 0 else 1

/-- The `k × l` matrix $J^2_{k,l}$ obtained from $J_{k,l}$ by changing `(0, l-1)` and `(k-1, 0)`
to `0` (for `k, l ≥ 2`). -/
def J2 (k l : ℕ) : Matrix (Fin k) (Fin l) ℕ :=
  Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 + 1 = l) ∨ (i.1 + 1 = k ∧ j.1 = 0) then 0 else 1

lemma J1_def (k l : ℕ) : J1 k l =
    Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 + 1 = k ∧ j.1 + 1 = l) then 0 else 1 := by rfl

lemma J2_def (k l : ℕ) : J2 k l =
    Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 + 1 = l) ∨ (i.1 + 1 = k ∧ j.1 = 0) then 0 else 1 := by rfl

@[simp, grind =] lemma J1_apply (k l : ℕ) (i : Fin k) (j : Fin l) :
    J1 k l i j = if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 + 1 = k ∧ j.1 + 1 = l) then 0 else 1 := by rfl

@[simp, grind =] lemma J2_apply (k l : ℕ) (i : Fin k) (j : Fin l) :
    J2 k l i j = if (i.1 = 0 ∧ j.1 + 1 = l) ∨ (i.1 + 1 = k ∧ j.1 = 0) then 0 else 1 := by rfl

@[simp, grind =] lemma flipCols_J1 (k l : ℕ) : flipCols (J1 k l) = J2 k l := by
  ext i j; simp only [flipCols_apply, J1_apply, J2_apply, Fin.val_rev]
  have hj : j.1 < l := j.isLt; refine if_congr ?_ rfl rfl; omega

@[simp, grind =] lemma flipCols_J2 (k l : ℕ) : flipCols (J2 k l) = J1 k l := by
  rw [← flipCols_J1, flipCols_flipCols]

/-- `HasConvexInterchangeBlock A` holds when `A` decomposes as a $3 \times 3$ contiguous block
matrix around rows `[i₁..i₂]` and columns `[j₁..j₂]` (`i₁ < i₂`, `j₁ < j₂`) such that the
middle block on `[i₁..i₂] × [j₁..j₂]` is either $J^1_{k,l}$ or $J^2_{k,l}$ (`k = i₂ - i₁ + 1`,
`l = j₂ - j₁ + 1`), the outer entries of rows `i₁` and `i₂` (`j < j₁` or `j > j₂`) are `0`, and
the outer entries of columns `j₁` and `j₂` (`i < i₁` or `i > i₂`) are `0`. -/
def HasConvexInterchangeBlock (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  ∃ i₁ i₂ : Fin m, ∃ j₁ j₂ : Fin n, i₁ < i₂ ∧ j₁ < j₂ ∧
    ((∀ i : Fin m, ∀ j : Fin n,
        i₁ ≤ i → ∀ hi2 : i ≤ i₂, j₁ ≤ j → ∀ hj2 : j ≤ j₂,
        A i j = J1 (i₂.1 - i₁.1 + 1) (j₂.1 - j₁.1 + 1)
          ⟨i.1 - i₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hi2 i₁.1)⟩
          ⟨j.1 - j₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hj2 j₁.1)⟩) ∨
     (∀ i : Fin m, ∀ j : Fin n,
        i₁ ≤ i → ∀ hi2 : i ≤ i₂, j₁ ≤ j → ∀ hj2 : j ≤ j₂,
        A i j = J2 (i₂.1 - i₁.1 + 1) (j₂.1 - j₁.1 + 1)
          ⟨i.1 - i₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hi2 i₁.1)⟩
          ⟨j.1 - j₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hj2 j₁.1)⟩)) ∧
    (∀ j : Fin n, j < j₁ ∨ j₂ < j → A i₁ j = 0 ∧ A i₂ j = 0) ∧
    (∀ i : Fin m, i < i₁ ∨ i₂ < i → A i j₁ = 0 ∧ A i j₂ = 0)

lemma hasConvexInterchangeBlock_def (A : Matrix (Fin m) (Fin n) ℕ) :
    HasConvexInterchangeBlock A ↔
      ∃ i₁ i₂ : Fin m, ∃ j₁ j₂ : Fin n, i₁ < i₂ ∧ j₁ < j₂ ∧
        ((∀ i : Fin m, ∀ j : Fin n,
            i₁ ≤ i → ∀ hi2 : i ≤ i₂, j₁ ≤ j → ∀ hj2 : j ≤ j₂,
            A i j = J1 (i₂.1 - i₁.1 + 1) (j₂.1 - j₁.1 + 1)
              ⟨i.1 - i₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hi2 i₁.1)⟩
              ⟨j.1 - j₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hj2 j₁.1)⟩) ∨
         (∀ i : Fin m, ∀ j : Fin n,
            i₁ ≤ i → ∀ hi2 : i ≤ i₂, j₁ ≤ j → ∀ hj2 : j ≤ j₂,
            A i j = J2 (i₂.1 - i₁.1 + 1) (j₂.1 - j₁.1 + 1)
              ⟨i.1 - i₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hi2 i₁.1)⟩
              ⟨j.1 - j₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hj2 j₁.1)⟩)) ∧
        (∀ j : Fin n, j < j₁ ∨ j₂ < j → A i₁ j = 0 ∧ A i₂ j = 0) ∧
        (∀ i : Fin m, i < i₁ ∨ i₂ < i → A i j₁ = 0 ∧ A i j₂ = 0) := by rfl

private lemma j1_block_eval_iff {A : Matrix (Fin m) (Fin n) ℕ}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    (∀ i : Fin m, ∀ j : Fin n,
      i₁ ≤ i → ∀ hi2 : i ≤ i₂, j₁ ≤ j → ∀ hj2 : j ≤ j₂,
      A i j = J1 (i₂.1 - i₁.1 + 1) (j₂.1 - j₁.1 + 1)
        ⟨i.1 - i₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hi2 i₁.1)⟩
        ⟨j.1 - j₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hj2 j₁.1)⟩) ↔
    (∀ i : Fin m, ∀ j : Fin n, i₁ ≤ i → i ≤ i₂ → j₁ ≤ j → j ≤ j₂ →
      A i j = if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then 0 else 1) := by
  constructor <;> intro h i j hi1 hi2 hj1 hj2
  · rw [h i j hi1 hi2 hj1 hj2, J1_apply]; refine if_congr ?_ rfl rfl; simp only [Fin.ext_iff]; omega
  · rw [J1_apply, h i j hi1 hi2 hj1 hj2]; refine if_congr ?_ rfl rfl; simp only [Fin.ext_iff]; omega

private lemma j2_block_eval_iff {A : Matrix (Fin m) (Fin n) ℕ}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    (∀ i : Fin m, ∀ j : Fin n,
      i₁ ≤ i → ∀ hi2 : i ≤ i₂, j₁ ≤ j → ∀ hj2 : j ≤ j₂,
      A i j = J2 (i₂.1 - i₁.1 + 1) (j₂.1 - j₁.1 + 1)
        ⟨i.1 - i₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hi2 i₁.1)⟩
        ⟨j.1 - j₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hj2 j₁.1)⟩) ↔
    (∀ i : Fin m, ∀ j : Fin n, i₁ ≤ i → i ≤ i₂ → j₁ ≤ j → j ≤ j₂ →
      A i j = if (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁) then 0 else 1) := by
  constructor <;> intro h i j hi1 hi2 hj1 hj2
  · rw [h i j hi1 hi2 hj1 hj2, J2_apply]; refine if_congr ?_ rfl rfl; simp only [Fin.ext_iff]; omega
  · rw [J2_apply, h i j hi1 hi2 hj1 hj2]; refine if_congr ?_ rfl rfl; simp only [Fin.ext_iff]; omega

/-! ### 3. Line-interval shift lemma and `pr:convex-interchange` -/

private lemma row_interval_shift_aux {X Y : Matrix (Fin m) (Fin n) ℕ}
    (hX : IsRowConvex X) (hY : IsRowConvex Y) {i : Fin m} (hR : 2 ≤ X.rowSum i)
    {j₁ j₂ : Fin n} (hj : j₁ < j₂) (hX1 : X i j₁ = 1) (hX0 : X i j₂ = 0)
    (hY0 : Y i j₁ = 0) (hY1 : Y i j₂ = 1)
    (hout : ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → Y i j = X i j) :
    (∀ j : Fin n, j < j₁ ∨ j₂ < j → X i j = 0) ∧
    (∀ j : Fin n, j₁ < j → j < j₂ → X i j = 1) ∧
    j₁.1 + 1 < j₂.1 ∧ IsOneShiftPair (rowSupport X i) (rowSupport Y i) := by
  have h_out : ∀ j : Fin n, j < j₁ ∨ j₂ < j → X i j = 0 := fun j hjj ↦ by
    apply eq_zero_of_ne_one hX.isZeroOneValued; intro h1
    rcases hjj with hlt | hgt
    · have hY1' : Y i j = 1 := by rw [hout j (ne_of_lt hlt) (ne_of_lt (hlt.trans hj))]; exact h1
      have hmid := hY.eq_one_of_le_of_le i hlt.le hj.le hY1' hY1; omega
    · have hmid := hX.eq_one_of_le_of_le i hj.le hgt.le hX1 h1; omega
  have h_ex : ∃ j₀ : Fin n, j₁ < j₀ ∧ j₀ < j₂ ∧ X i j₀ = 1 := by
    have hcard : 2 ≤ (rowSupport X i).card := by
      rw [card_rowSupport hX.isZeroOneValued]; exact hR
    have hsub : rowSupport X i ⊆
        insert j₁ (univ.filter fun j : Fin n ↦ j₁ < j ∧ j < j₂ ∧ X i j = 1) := by
      intro j hjmem; rw [mem_rowSupport] at hjmem; rw [mem_insert, mem_filter]
      by_cases hj1 : j = j₁
      · exact Or.inl hj1
      · refine Or.inr ⟨mem_univ _, ?_, ?_, hjmem⟩
        · by_contra hnot; have := h_out j (Or.inl (lt_of_le_of_ne (not_lt.mp hnot) hj1)); omega
        · by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hgt
          · omega
          · have := h_out j (Or.inr hgt); omega
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    obtain ⟨j₀, hj₀⟩ := card_pos.mp (by omega :
      0 < (univ.filter fun j : Fin n ↦ j₁ < j ∧ j < j₂ ∧ X i j = 1).card)
    rw [mem_filter] at hj₀; exact ⟨j₀, hj₀.2⟩
  obtain ⟨j₀, hj₀1, hj₀2, hXj₀⟩ := h_ex
  have h_gap : j₁.1 + 1 < j₂.1 := by
    have h1 : j₁.1 < j₀.1 := hj₀1; have h2 : j₀.1 < j₂.1 := hj₀2; omega
  have h_mid : ∀ j : Fin n, j₁ < j → j < j₂ → X i j = 1 := fun j h1 h2 ↦ by
    rcases le_total j j₀ with hle | hge
    · exact hX.eq_one_of_le_of_le i h1.le hle hX1 hXj₀
    · have hYj₀ : Y i j₀ = 1 := by rw [hout j₀ (ne_of_gt hj₀1) (ne_of_lt hj₀2)]; exact hXj₀
      have hYj := hY.eq_one_of_le_of_le i hge h2.le hYj₀ hY1
      rwa [hout j (ne_of_gt h1) (ne_of_lt h2)] at hYj
  have hbounds : ∀ {j : Fin n}, X i j = 1 → j₁.1 ≤ j.1 ∧ j.1 ≤ j₂.1 := fun {j} hj1 ↦
    ⟨not_lt.mp fun h ↦ by have := h_out j (Or.inl h); omega,
      not_lt.mp fun h ↦ by have := h_out j (Or.inr h); omega⟩
  let b : Fin n := ⟨j₂.1 - 1, by omega⟩
  refine ⟨h_out, h_mid, h_gap, j₁, b, by dsimp [b]; omega, by have := j₂.isLt; dsimp [b]; omega,
    Or.inl ⟨?_, ?_⟩⟩
  · ext j; simp only [mem_rowSupport, Finset.mem_Icc, Fin.le_def, b]
    refine ⟨fun hj1 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have := hbounds hj1; have : j.1 ≠ j₂.1 := fun h ↦ by rw [Fin.ext h] at hj1; omega
      omega
    · by_cases hj1 : j = j₁
      · rwa [hj1]
      · have hne : j.1 ≠ j₁.1 := fun h ↦ hj1 (Fin.ext h)
        exact h_mid j (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
  · ext j; simp only [mem_rowSupport, Finset.mem_Icc, Fin.le_def, b]
    refine ⟨fun hj1 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hjne1 : j ≠ j₁ := fun h ↦ by rw [h] at hj1; omega
      by_cases hj2 : j = j₂
      · rw [hj2]; omega
      · have := hbounds (by rwa [hout j hjne1 hj2] at hj1 : X i j = 1)
        have : j.1 ≠ j₁.1 := fun h ↦ hjne1 (Fin.ext h); omega
    · by_cases hj2 : j = j₂
      · rwa [hj2]
      · have hne2 : j.1 ≠ j₂.1 := fun h ↦ hj2 (Fin.ext h)
        have hgt : j₁ < j := Fin.lt_def.mpr (by omega)
        have hlt : j < j₂ := Fin.lt_def.mpr (by omega)
        rw [hout j (ne_of_gt hgt) (ne_of_lt hlt)]; exact h_mid j hgt hlt

private lemma row_interval_shift_either {X Y : Matrix (Fin m) (Fin n) ℕ}
    (hX : IsRowConvex X) (hY : IsRowConvex Y) {i : Fin m}
    (hRX : 2 ≤ X.rowSum i) (hRY : 2 ≤ Y.rowSum i) {j₁ j₂ : Fin n} (hj : j₁ < j₂)
    (h1 : X i j₁ = 1 ∧ X i j₂ = 0 ∧ Y i j₁ = 0 ∧ Y i j₂ = 1 ∨
      X i j₁ = 0 ∧ X i j₂ = 1 ∧ Y i j₁ = 1 ∧ Y i j₂ = 0)
    (hout : ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → Y i j = X i j) :
    IsOneShiftPair (rowSupport X i) (rowSupport Y i) := by
  rcases h1 with ⟨hX1, hX0, hY0, hY1⟩ | ⟨hX0, hX1, hY1, hY0⟩
  · exact (row_interval_shift_aux hX hY hRX hj hX1 hX0 hY0 hY1 hout).2.2.2
  · exact (row_interval_shift_aux hY hX hRY hj hY1 hY0 hX0 hX1
      fun j h1 h2 ↦ (hout j h1 h2).symm).2.2.2.symm

/-- **Line-interval shift lemma (`\ref{pr:convex-interchange}`, observation):** if `A` and `B` are
convex matrices with all row and column sums at least `2`, and `B` arises from `A` by an
interchange on rows `i₁ < i₂` and columns `j₁ < j₂`, then on each of the four modified lines
`i₁`, `i₂`, `j₁`, `j₂`, the support interval of `1`s shifts by `1` (`IsOneShiftPair`). -/
theorem interval_shift_of_interchange_lines {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsConvex A) (hB : IsConvex B)
    (hR : ∀ i : Fin m, 2 ≤ A.rowSum i) (hC : ∀ j : Fin n, 2 ≤ A.colSum j)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂)
    (hswap : (A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1 ∧
        B i₁ j₁ = 0 ∧ B i₁ j₂ = 1 ∧ B i₂ j₁ = 1 ∧ B i₂ j₂ = 0) ∨
      (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0 ∧
        B i₁ j₁ = 1 ∧ B i₁ j₂ = 0 ∧ B i₂ j₁ = 0 ∧ B i₂ j₂ = 1))
    (hout : ∀ i : Fin m, ∀ j : Fin n,
      (i ≠ i₁ ∧ i ≠ i₂) ∨ (j ≠ j₁ ∧ j ≠ j₂) → B i j = A i j) :
    IsOneShiftPair (rowSupport A i₁) (rowSupport B i₁) ∧
    IsOneShiftPair (rowSupport A i₂) (rowSupport B i₂) ∧
    IsOneShiftPair (colSupport A j₁) (colSupport B j₁) ∧
    IsOneShiftPair (colSupport A j₂) (colSupport B j₂) := by
  have hAB : IsInterchange A B := ⟨i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩
  have hRB : ∀ i : Fin m, 2 ≤ B.rowSum i := fun i ↦ by rw [hAB.rowSum_eq]; exact hR i
  have hCB : ∀ j : Fin n, 2 ≤ B.colSum j := fun j ↦ by rw [hAB.colSum_eq]; exact hC j
  have hAT : IsRowConvex Aᵀ := (isRowConvex_transpose_iff A).mpr hA.2
  have hBT : IsRowConvex Bᵀ := (isRowConvex_transpose_iff B).mpr hB.2
  refine ⟨row_interval_shift_either hA.1 hB.1 (hR i₁) (hRB i₁) hj
      (by rcases hswap with h | h <;> [exact Or.inl ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩;
        exact Or.inr ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩])
      (fun j hj1 hj2 ↦ hout i₁ j (Or.inr ⟨hj1, hj2⟩)),
    row_interval_shift_either hA.1 hB.1 (hR i₂) (hRB i₂) hj
      (by rcases hswap with h | h <;>
        [exact Or.inr ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩;
         exact Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩])
      (fun j hj1 hj2 ↦ hout i₂ j (Or.inr ⟨hj1, hj2⟩)), ?_, ?_⟩
  · rw [← rowSupport_transpose A j₁, ← rowSupport_transpose B j₁]
    exact row_interval_shift_either hAT hBT (by simpa using hC j₁) (by simpa using hCB j₁) hi
      (by rcases hswap with h | h <;> [exact Or.inl ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩;
        exact Or.inr ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩])
      fun i hi1 hi2 ↦ hout i j₁ (Or.inl ⟨hi1, hi2⟩)
  · rw [← rowSupport_transpose A j₂, ← rowSupport_transpose B j₂]
    exact row_interval_shift_either hAT hBT (by simpa using hC j₂) (by simpa using hCB j₂) hi
      (by rcases hswap with h | h <;>
        [exact Or.inr ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩;
         exact Or.inl ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩])
      fun i hi1 hi2 ↦ hout i j₂ (Or.inl ⟨hi1, hi2⟩)

/-- Existential form of the line-interval shift lemma for any `IsInterchange A B`. -/
theorem exists_interval_shift_of_convex_interchange {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsConvex A) (hB : IsConvex B)
    (hR : ∀ i : Fin m, 2 ≤ A.rowSum i) (hC : ∀ j : Fin n, 2 ≤ A.colSum j)
    (hAB : IsInterchange A B) :
    ∃ i₁ i₂ : Fin m, ∃ j₁ j₂ : Fin n, i₁ < i₂ ∧ j₁ < j₂ ∧
      (∀ i : Fin m, ∀ j : Fin n, (i ≠ i₁ ∧ i ≠ i₂) ∨ (j ≠ j₁ ∧ j ≠ j₂) → B i j = A i j) ∧
      IsOneShiftPair (rowSupport A i₁) (rowSupport B i₁) ∧
      IsOneShiftPair (rowSupport A i₂) (rowSupport B i₂) ∧
      IsOneShiftPair (colSupport A j₁) (colSupport B j₁) ∧
      IsOneShiftPair (colSupport A j₂) (colSupport B j₂) := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩ := hAB
  exact ⟨i₁, i₂, j₁, j₂, hi, hj, hout,
    interval_shift_of_interchange_lines hA hB hR hC hi hj hswap hout⟩

private lemma rowConvex_applyInterchange_of_j1 {X : Matrix (Fin m) (Fin n) ℕ}
    (hX : IsRowConvex X) {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂)
    (hJ1 : ∀ i : Fin m, ∀ j : Fin n, i₁ ≤ i → i ≤ i₂ → j₁ ≤ j → j ≤ j₂ →
      X i j = if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then 0 else 1)
    (hout : ∀ j : Fin n, j < j₁ ∨ j₂ < j → X i₁ j = 0 ∧ X i₂ j = 0) :
    IsRowConvex (applyInterchange X i₁ i₂ j₁ j₂) := by
  let Y := applyInterchange X i₁ i₂ j₁ j₂
  have hYzo : Y.IsZeroOneValued := fun i j ↦ by
    simp only [Y, applyInterchange_apply]
    split_ifs
    · rcases hX.isZeroOneValued i j with h | h <;> simp [h]
    · exact hX.isZeroOneValued i j
  have hine : i₁ ≠ i₂ := ne_of_lt hi; have hjne : j₁ ≠ j₂ := ne_of_lt hj
  have hrow1 : ∀ j : Fin n, Y i₁ j = 1 ↔ j₁ ≤ j ∧ j < j₂ := fun j ↦ by
    simp only [Y, applyInterchange_apply]
    by_cases h1 : j < j₁ ∨ j₂ < j
    · simp [(hout j h1).1]; omega
    · have hj1 : j₁ ≤ j := not_lt.mp fun h ↦ h1 (Or.inl h)
      have hj2 : j ≤ j₂ := not_lt.mp fun h ↦ h1 (Or.inr h)
      rw [hJ1 i₁ j le_rfl hi.le hj1 hj2]
      by_cases he1 : j = j₁
      · subst he1; simp [hj, hjne]
      · by_cases he2 : j = j₂
        · subst he2; simp [hjne.symm, hine]
        · simp [he1, he2, hj1, lt_of_le_of_ne hj2 he2]
  have hrow2 : ∀ j : Fin n, Y i₂ j = 1 ↔ j₁ < j ∧ j ≤ j₂ := fun j ↦ by
    simp only [Y, applyInterchange_apply]
    by_cases h1 : j < j₁ ∨ j₂ < j
    · simp [(hout j h1).2]; omega
    · have hj1 : j₁ ≤ j := not_lt.mp fun h ↦ h1 (Or.inl h)
      have hj2 : j ≤ j₂ := not_lt.mp fun h ↦ h1 (Or.inr h)
      rw [hJ1 i₂ j hi.le le_rfl hj1 hj2]
      by_cases he1 : j = j₁
      · subst he1; simp [hine.symm, hjne]
      · by_cases he2 : j = j₂
        · subst he2; simp [hjne.symm, hine.symm, hj]
        · simp [he1, he2, lt_of_le_of_ne hj1 (Ne.symm he1), hj2]
  refine isRowConvex_mk hYzo fun i k₁ k₂ k₃ h12 h23 h1 h3 ↦ ?_
  by_cases hi1 : i = i₁
  · rw [hi1] at h1 h3 ⊢; rw [hrow1] at h1 h3 ⊢; exact ⟨h1.1.trans h12, lt_of_le_of_lt h23 h3.2⟩
  · by_cases hi2 : i = i₂
    · rw [hi2] at h1 h3 ⊢; rw [hrow2] at h1 h3 ⊢; exact ⟨lt_of_lt_of_le h1.1 h12, h23.trans h3.2⟩
    · have hfix : ∀ j : Fin n, Y i j = X i j := fun j ↦ by
        simp [Y, applyInterchange_apply, hi1, hi2]
      dsimp only [Y] at hfix; rw [hfix] at h1 h3 ⊢
      exact hX.eq_one_of_le_of_le i h12 h23 h1 h3

private lemma isConvex_applyInterchange_of_j1 {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂)
    (hJ1 : ∀ i : Fin m, ∀ j : Fin n, i₁ ≤ i → i ≤ i₂ → j₁ ≤ j → j ≤ j₂ →
      A i j = if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then 0 else 1)
    (hout_row : ∀ j : Fin n, j < j₁ ∨ j₂ < j → A i₁ j = 0 ∧ A i₂ j = 0)
    (hout_col : ∀ i : Fin m, i < i₁ ∨ i₂ < i → A i j₁ = 0 ∧ A i j₂ = 0) :
    IsConvex (applyInterchange A i₁ i₂ j₁ j₂) := by
  refine ⟨rowConvex_applyInterchange_of_j1 hA.1 hi hj hJ1 hout_row, ?_⟩
  rw [← isRowConvex_transpose_iff, applyInterchange_transpose]
  refine rowConvex_applyInterchange_of_j1 ((isRowConvex_transpose_iff A).mpr hA.2) hj hi
    (fun j i hj1 hj2 hi1 hi2 ↦ ?_) hout_col
  rw [Matrix.transpose_apply, hJ1 i j hi1 hi2 hj1 hj2]; simp only [and_comm]

private lemma blockForm_of_j1_interchange {X Y : Matrix (Fin m) (Fin n) ℕ}
    (hXC : IsConvex X) (hYC : IsConvex Y)
    (hXR : ∀ i : Fin m, 2 ≤ X.rowSum i) (hXC_col : ∀ j : Fin n, 2 ≤ X.colSum j)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂)
    (hX00 : X i₁ j₁ = 0) (hX01 : X i₁ j₂ = 1) (hX10 : X i₂ j₁ = 1) (hX11 : X i₂ j₂ = 0)
    (hY00 : Y i₁ j₁ = 1) (hY01 : Y i₁ j₂ = 0) (hY10 : Y i₂ j₁ = 0) (hY11 : Y i₂ j₂ = 1)
    (hYout : ∀ i : Fin m, ∀ j : Fin n,
      (i ≠ i₁ ∧ i ≠ i₂) ∨ (j ≠ j₁ ∧ j ≠ j₂) → Y i j = X i j) :
    (∀ j : Fin n, j < j₁ ∨ j₂ < j → X i₁ j = 0 ∧ X i₂ j = 0) ∧
    (∀ i : Fin m, i < i₁ ∨ i₂ < i → X i j₁ = 0 ∧ X i j₂ = 0) ∧
    (∀ i : Fin m, ∀ j : Fin n, i₁ ≤ i → ∀ hi2 : i ≤ i₂, j₁ ≤ j → ∀ hj2 : j ≤ j₂,
      X i j = J1 (i₂.1 - i₁.1 + 1) (j₂.1 - j₁.1 + 1)
        ⟨i.1 - i₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hi2 i₁.1)⟩
        ⟨j.1 - j₁.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hj2 j₁.1)⟩) := by
  have hXY : IsInterchange X Y :=
    ⟨i₁, i₂, j₁, j₂, hi, hj, Or.inr ⟨hX00, hX01, hX10, hX11, hY00, hY01, hY10, hY11⟩, hYout⟩
  have hYR : ∀ i : Fin m, 2 ≤ Y.rowSum i := fun i ↦ by rw [hXY.rowSum_eq]; exact hXR i
  have hYC_col : ∀ j : Fin n, 2 ≤ Y.colSum j := fun j ↦ by rw [hXY.colSum_eq]; exact hXC_col j
  have hr1 := row_interval_shift_aux hYC.1 hXC.1 (hYR i₁) hj hY00 hY01 hX00 hX01
    fun j hj1 hj2 ↦ (hYout i₁ j (Or.inr ⟨hj1, hj2⟩)).symm
  have hr2 := row_interval_shift_aux hXC.1 hYC.1 (hXR i₂) hj hX10 hX11 hY10 hY11
    fun j hj1 hj2 ↦ hYout i₂ j (Or.inr ⟨hj1, hj2⟩)
  have hc1 := row_interval_shift_aux ((isRowConvex_transpose_iff Y).mpr hYC.2)
    ((isRowConvex_transpose_iff X).mpr hXC.2) (by simpa using hYC_col j₁) hi hY00 hY10 hX00 hX10
    fun i hi1 hi2 ↦ (hYout i j₁ (Or.inl ⟨hi1, hi2⟩)).symm
  have hc2 := row_interval_shift_aux ((isRowConvex_transpose_iff X).mpr hXC.2)
    ((isRowConvex_transpose_iff Y).mpr hYC.2) (by simpa using hXC_col j₂) hi hX01 hX11 hY01 hY11
    fun i hi1 hi2 ↦ hYout i j₂ (Or.inl ⟨hi1, hi2⟩)
  refine ⟨fun j hj' ↦ ⟨by rw [← hYout i₁ j (Or.inr ⟨by omega, by omega⟩)]; exact hr1.1 j hj',
      hr2.1 j hj'⟩,
    fun i hi' ↦ ⟨by rw [← hYout i j₁ (Or.inl ⟨by omega, by omega⟩)]; exact hc1.1 i hi',
      hc2.1 i hi'⟩,
    (j1_block_eval_iff hi hj).mpr fun i j hi1 hi2 hj1 hj2 ↦ ?_⟩
  by_cases hi_e1 : i = i₁
  · rw [hi_e1]; by_cases hj_e1 : j = j₁
    · rw [hj_e1]; simpa [hi_e1, hj_e1] using hX00
    · by_cases hj_e2 : j = j₂
      · rw [hj_e2]; simpa [hi_e1, hj_e2, ne_of_lt hi, (ne_of_lt hj).symm] using hX01
      · have hjlt : j₁ < j ∧ j < j₂ :=
          ⟨lt_of_le_of_ne hj1 (Ne.symm hj_e1), lt_of_le_of_ne hj2 hj_e2⟩
        have h1 := hr1.2.1 j hjlt.1 hjlt.2
        rw [hYout i₁ j (Or.inr ⟨ne_of_gt hjlt.1, ne_of_lt hjlt.2⟩)] at h1
        simpa [hi_e1, hj_e1, hj_e2] using h1
  · by_cases hi_e2 : i = i₂
    · rw [hi_e2]; by_cases hj_e1 : j = j₁
      · rw [hj_e1]; simpa [hi_e2, hj_e1, (ne_of_lt hi).symm, ne_of_lt hj] using hX10
      · by_cases hj_e2 : j = j₂
        · rw [hj_e2]; simpa [hi_e2, hj_e2] using hX11
        · simpa [hi_e2, hj_e1, hj_e2] using
            hr2.2.1 j (lt_of_le_of_ne hj1 (Ne.symm hj_e1)) (lt_of_le_of_ne hj2 hj_e2)
    · have hilt : i₁ < i ∧ i < i₂ := ⟨lt_of_le_of_ne hi1 (Ne.symm hi_e1), lt_of_le_of_ne hi2 hi_e2⟩
      have hc1_one : X i j₁ = 1 := by
        rw [← hYout i j₁ (Or.inl ⟨ne_of_gt hilt.1, ne_of_lt hilt.2⟩)]
        exact hc1.2.1 i hilt.1 hilt.2
      simpa [hi_e1, hi_e2] using
        hXC.row_eq_one_of_le_of_le i hj1 hj2 hc1_one (hc2.2.1 i hilt.1 hilt.2)

/-- **Proposition (`\ref{pr:convex-interchange}`):** Let `A` be a convex matrix whose row sums
and column sums are all at least `2`. Then `A` permits an interchange into another convex matrix
`B` if and only if `A` has the $3 \times 3$ block form `HasConvexInterchangeBlock A`. -/
theorem exists_convex_interchange_iff_blockForm {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsConvex A) (hR : ∀ i : Fin m, 2 ≤ A.rowSum i) (hC : ∀ j : Fin n, 2 ≤ A.colSum j) :
    (∃ B : Matrix (Fin m) (Fin n) ℕ, IsConvex B ∧ IsInterchange A B) ↔
      HasConvexInterchangeBlock A := by
  constructor
  · rintro ⟨B, hBC, i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩
    rcases hswap with ⟨hA00, hA01, hA10, hA11, hB00, hB01, hB10, hB11⟩ |
        ⟨hA00, hA01, hA10, hA11, hB00, hB01, hB10, hB11⟩
    · have h' := blockForm_of_j1_interchange ((isConvex_flipCols_iff A).mpr hA)
        ((isConvex_flipCols_iff B).mpr hBC) (fun i ↦ by rw [rowSum_flipCols]; exact hR i)
        (fun j ↦ by rw [colSum_flipCols]; exact hC j.rev) hi (Fin.rev_lt_rev.mpr hj)
        (by simp [hA01]) (by simp [hA00]) (by simp [hA11]) (by simp [hA10])
        (by simp [hB01]) (by simp [hB00]) (by simp [hB11]) (by simp [hB10]) fun i j hij ↦ by
          simp only [flipCols_apply]; apply hout
          rcases hij with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr ⟨fun h ↦ hb (h ▸ (Fin.rev_rev j).symm),
              fun h ↦ ha (h ▸ (Fin.rev_rev j).symm)⟩
      have hif := (j1_block_eval_iff hi (Fin.rev_lt_rev.mpr hj)).mp h'.2.2
      refine ⟨i₁, i₂, j₁, j₂, hi, hj,
        Or.inr ((j2_block_eval_iff hi hj).mpr fun i j hi1 hi2 hj1 hj2 ↦ ?_),
        fun j hjj ↦ ?_, fun i hii ↦ ?_⟩
      · have heq := hif i j.rev hi1 hi2 (Fin.rev_le_rev.mpr hj2) (Fin.rev_le_rev.mpr hj1)
        simp only [flipCols_apply, Fin.rev_rev, Fin.rev_inj] at heq; simpa only [or_comm] using heq
      · simpa only [flipCols_apply, Fin.rev_rev] using h'.1 j.rev (by
          rcases hjj with hlt | hgt <;> [exact Or.inr (Fin.rev_lt_rev.mpr hlt);
            exact Or.inl (Fin.rev_lt_rev.mpr hgt)])
      · exact ⟨by simpa using (h'.2.1 i hii).2, by simpa using (h'.2.1 i hii).1⟩
    · obtain ⟨hr, hc, hmid⟩ := blockForm_of_j1_interchange hA hBC hR hC hi hj
        hA00 hA01 hA10 hA11 hB00 hB01 hB10 hB11 hout
      exact ⟨i₁, i₂, j₁, j₂, hi, hj, Or.inl hmid, hr, hc⟩
  · rintro ⟨i₁, i₂, j₁, j₂, hi, hj, hmid, hout_row, hout_col⟩
    have hj1_of_block : ∀ {X : Matrix (Fin m) (Fin n) ℕ} {a₁ a₂ : Fin m} {b₁ b₂ : Fin n},
        IsConvex X → a₁ < a₂ → b₁ < b₂ →
        (∀ i j, a₁ ≤ i → i ≤ a₂ → b₁ ≤ j → j ≤ b₂ →
          X i j = if (i = a₁ ∧ j = b₁) ∨ (i = a₂ ∧ j = b₂) then 0 else 1) →
        (∀ j, j < b₁ ∨ b₂ < j → X a₁ j = 0 ∧ X a₂ j = 0) →
        (∀ i, i < a₁ ∨ a₂ < i → X i b₁ = 0 ∧ X i b₂ = 0) →
        ∃ Y : Matrix (Fin m) (Fin n) ℕ, IsConvex Y ∧ IsInterchange X Y := by
      intro X a₁ a₂ b₁ b₂ hX ha hb hif houtR houtC
      refine ⟨applyInterchange X a₁ a₂ b₁ b₂,
        isConvex_applyInterchange_of_j1 hX ha hb hif houtR houtC,
        isInterchange_applyInterchange ha hb (Or.inr ⟨?_, ?_, ?_, ?_⟩)⟩
      · rw [hif a₁ b₁ le_rfl ha.le le_rfl hb.le]; simp
      · rw [hif a₁ b₂ le_rfl ha.le hb.le le_rfl]; simp [ne_of_lt ha, (ne_of_lt hb).symm]
      · rw [hif a₂ b₁ ha.le le_rfl le_rfl hb.le]; simp [(ne_of_lt ha).symm, ne_of_lt hb]
      · rw [hif a₂ b₂ ha.le le_rfl hb.le le_rfl]; simp
    rcases hmid with hJ1 | hJ2
    · exact hj1_of_block hA hi hj ((j1_block_eval_iff hi hj).mp hJ1) hout_row hout_col
    · have hJ2_if := (j2_block_eval_iff hi hj).mp hJ2
      obtain ⟨B', hB'C, hB'int⟩ := hj1_of_block ((isConvex_flipCols_iff A).mpr hA) hi
        (Fin.rev_lt_rev.mpr hj) (fun i j hi1 hi2 hj1 hj2 ↦ by
          rw [flipCols_apply]
          have heq := hJ2_if i j.rev hi1 hi2 (by simpa using Fin.rev_le_rev.mpr hj2)
            (by simpa using Fin.rev_le_rev.mpr hj1)
          have h1 : j.rev = j₂ ↔ j = j₂.rev := by simpa using Fin.rev_inj (i := j) (j := j₂.rev)
          have h2 : j.rev = j₁ ↔ j = j₁.rev := by simpa using Fin.rev_inj (i := j) (j := j₁.rev)
          simpa only [h1, h2, or_comm] using heq)
        (fun j hjj ↦ hout_row j.rev (by
          rcases hjj with hlt | hgt <;> [exact Or.inr (by simpa using Fin.rev_lt_rev.mpr hlt);
            exact Or.inl (by simpa using Fin.rev_lt_rev.mpr hgt)]))
        (fun i hii ↦ ⟨by simpa using (hout_col i hii).2, by simpa using (hout_col i hii).1⟩)
      refine ⟨flipCols B', (isConvex_flipCols_iff B').mpr hB'C, ?_⟩
      rw [← isInterchange_flipCols_iff]; simpa using hB'int

/-! ### 4. Ryser's Interchange Theorem (`zeroOneClass_interchange_connected`) -/

private def diffPositions (A B : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ B p.1 p.2

private lemma mem_diffPositions {A B : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ diffPositions A B ↔ A p.1 p.2 ≠ B p.1 p.2 := by simp [diffPositions]

private lemma diffPositions_comm (A B : Matrix (Fin m) (Fin n) ℕ) :
    diffPositions A B = diffPositions B A := by ext p; simp [diffPositions, ne_comm]

private lemma diffPositions_card_lt_of_three {X X' Y : Matrix (Fin m) (Fin n) ℕ}
    {p₁ p₂ p₃ p₄ : Fin m × Fin n} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp1 : p₁ ∈ diffPositions X Y) (hp2 : p₂ ∈ diffPositions X Y) (hp3 : p₃ ∈ diffPositions X Y)
    (hp1' : p₁ ∉ diffPositions X' Y) (hp2' : p₂ ∉ diffPositions X' Y)
    (hp3' : p₃ ∉ diffPositions X' Y)
    (hout : ∀ p : Fin m × Fin n, p ∈ diffPositions X' Y → p ∈ diffPositions X Y ∨ p = p₄) :
    (diffPositions X' Y).card < (diffPositions X Y).card := by
  classical
  let T : Finset (Fin m × Fin n) := {p₁, p₂, p₃}
  have hT_sub : T ⊆ diffPositions X Y := fun p hp ↦ by
    simp only [T, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
  have hT_card : T.card = 3 := by
    dsimp [T]; rw [card_insert_of_notMem, card_pair h23]; simp [h12, h13]
  have hsub : diffPositions X' Y ⊆ insert p₄ (diffPositions X Y \ T) := fun p hp ↦ by
    rw [mem_insert, mem_sdiff]
    rcases hout p hp with hmem | rfl
    · refine Or.inr ⟨hmem, fun hpT ↦ ?_⟩
      simp only [T, mem_insert, mem_singleton] at hpT
      rcases hpT with rfl | rfl | rfl <;> contradiction
    · exact Or.inl rfl
  have hle1 := (card_le_card hsub).trans (card_insert_le p₄ (diffPositions X Y \ T))
  have hle2 : 3 ≤ (diffPositions X Y).card := hT_card ▸ card_le_card hT_sub
  rw [card_sdiff_of_subset hT_sub, hT_card] at hle1; omega

private lemma exists_swap_diff_in_row {X Y : Matrix (Fin m) (Fin n) ℕ}
    (hX : X.IsZeroOneValued) (hY : Y.IsZeroOneValued) (hR : X.rowSum = Y.rowSum)
    {i : Fin m} {j₀ : Fin n} (h1 : X i j₀ = 1) (h0 : Y i j₀ = 0) :
    ∃ j₁ : Fin n, X i j₁ = 0 ∧ Y i j₁ = 1 := by
  by_contra hnot; push Not at hnot
  have hle : ∀ j ∈ (univ : Finset (Fin n)), Y i j ≤ X i j := fun j _ ↦ by
    rcases hX i j with hXj | hXj <;> rcases hY i j with hYj | hYj <;>
      first | omega | exact False.elim (hnot j hXj hYj)
  have hlt := sum_lt_sum hle ⟨j₀, mem_univ _, by omega⟩
  have heq : X.rowSum i = Y.rowSum i := congr_fun hR i
  rw [Matrix.rowSum_apply, Matrix.rowSum_apply] at heq; omega

private def IsAltCycle (A B : Matrix (Fin m) (Fin n) ℕ) (k : ℕ) : Prop :=
  ∃ hk : 2 ≤ k, ∃ (r : Fin k → Fin m) (c : Fin k → Fin n),
    (∀ t : Fin k, A (r t) (c t) = 1 ∧ B (r t) (c t) = 0) ∧
    (∀ t : Fin k,
      A (r t) (c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = 0 ∧
      B (r t) (c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = 1)

private lemma exists_isAltCycle {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued)
    (hR : A.rowSum = B.rowSum) (hC : A.colSum = B.colSum) (hne : A ≠ B) :
    ∃ k : ℕ, IsAltCycle A B k := by
  classical
  obtain ⟨i₀, j₀, h_init⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra hnot; push Not at hnot; exact hne (Matrix.ext hnot)
  have hstart : ∃ p : Fin m × Fin n, A p.1 p.2 = 1 ∧ B p.1 p.2 = 0 := by
    rcases hA i₀ j₀ with hA0 | hA1 <;> rcases hB i₀ j₀ with hB0 | hB1
    · exact False.elim (h_init (hA0.trans hB0.symm))
    · obtain ⟨j', hj'⟩ := exists_swap_diff_in_row hB hA hR.symm hB1 hA0
      exact ⟨(i₀, j'), hj'.2, hj'.1⟩
    · exact ⟨(i₀, j₀), hA1, hB0⟩
    · exact False.elim (h_init (hA1.trans hB1.symm))
  obtain ⟨p₀, hp₀1, hp₀0⟩ := hstart
  have hAT : Aᵀ.IsZeroOneValued := fun j i ↦ hA i j
  have hBT : Bᵀ.IsZeroOneValued := fun j i ↦ hB i j
  have hCT : Bᵀ.rowSum = Aᵀ.rowSum := by simpa [Matrix.rowSum_transpose] using hC.symm
  let P := {p : Fin m × Fin n // A p.1 p.2 = 1 ∧ B p.1 p.2 = 0}
  let nextP : P → P := fun p ↦ by
    have hj' := exists_swap_diff_in_row hA hB hR p.2.1 p.2.2
    have hc' := Classical.choose_spec hj'
    have hi' := exists_swap_diff_in_row hBT hAT hCT hc'.2 hc'.1
    exact ⟨(Classical.choose hi', Classical.choose hj'),
      (Classical.choose_spec hi').2, (Classical.choose_spec hi').1⟩
  have hnext_bridge : ∀ p : P, A p.1.1 (nextP p).1.2 = 0 ∧ B p.1.1 (nextP p).1.2 = 1 := fun p ↦
    Classical.choose_spec (exists_swap_diff_in_row hA hB hR p.2.1 p.2.2)
  let seq : ℕ → P := Nat.rec ⟨p₀, hp₀1, hp₀0⟩ fun _ cur ↦ nextP cur
  have hseq : ∀ s, seq (s + 1) = nextP (seq s) := fun _ ↦ rfl
  let f : Fin (n + 1) → Fin n := fun t ↦ (seq t.1).1.2
  obtain ⟨x, y, hxy_ne, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hlt_pair : ∃ u v : Fin (n + 1), u < v ∧ f u = f v := by
    rcases lt_or_gt_of_ne hxy_ne with h | h <;> [exact ⟨x, y, h, hfxy⟩; exact ⟨y, x, h, hfxy.symm⟩]
  obtain ⟨u, v, huv, hfuv⟩ := hlt_pair
  have hk_ne1 : v.1 ≠ u.1 + 1 := fun heq ↦ by
    have hc_eq : (seq u.1).1.2 = (seq (u.1 + 1)).1.2 := by simpa [f, heq] using hfuv
    have h1 := (seq u.1).2.1
    have h0 : A (seq u.1).1.1 (seq (u.1 + 1)).1.2 = 0 := by rw [hseq]; exact (hnext_bridge _).1
    rw [← hc_eq] at h0; omega
  have hk2 : 2 ≤ v.1 - u.1 := by have h1 : u.1 < v.1 := huv; omega
  let k := v.1 - u.1
  refine ⟨k, hk2, fun t ↦ (seq (u.1 + t.1)).1.1, fun t ↦ (seq (u.1 + t.1)).1.2,
    fun t ↦ (seq (u.1 + t.1)).2, fun t ↦ ?_⟩
  dsimp only
  by_cases hlast : t.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlast, ← Nat.add_assoc, hseq]; exact hnext_bridge (seq (u.1 + t.1))
  · have ht_eq : t.1 + 1 = k := by have := t.isLt; omega
    have hv : u.1 + t.1 + 1 = v.1 := by omega
    rw [ht_eq, Nat.mod_self, add_zero, show (seq u.1).1.2 = (seq v.1).1.2 from hfuv,
      ← hv, hseq]
    exact hnext_bridge (seq (u.1 + t.1))

private lemma interchange_step_aux {X Y : Matrix (Fin m) (Fin n) ℕ}
    (hX : X.IsZeroOneValued) (hY : Y.IsZeroOneValued)
    {r₀ r₁ : Fin m} {c₀ c₁ : Fin n} (hr : r₀ ≠ r₁) (hc : c₀ ≠ c₁)
    (hpat : (X r₀ c₀ = 1 ∧ X r₀ c₁ = 0 ∧ X r₁ c₀ = 0 ∧ X r₁ c₁ = 1) ∨
      (X r₀ c₀ = 0 ∧ X r₀ c₁ = 1 ∧ X r₁ c₀ = 1 ∧ X r₁ c₁ = 0))
    (hd1 : X r₀ c₀ ≠ Y r₀ c₀) (hd2 : X r₀ c₁ ≠ Y r₀ c₁) (hd3 : X r₁ c₁ ≠ Y r₁ c₁) :
    ∃ X' : Matrix (Fin m) (Fin n) ℕ,
      IsInterchange X X' ∧ (diffPositions X' Y).card < (diffPositions X Y).card := by
  let i₁ := min r₀ r₁; let i₂ := max r₀ r₁; let j₁ := min c₀ c₁; let j₂ := max c₀ c₁
  have hi : i₁ < i₂ := min_lt_max.mpr hr; have hj : j₁ < j₂ := min_lt_max.mpr hc
  let X' := applyInterchange X i₁ i₂ j₁ j₂
  have hXX' : IsInterchange X X' := by
    rcases lt_or_gt_of_ne hr with hr' | hr' <;> rcases lt_or_gt_of_ne hc with hc' | hc' <;>
      refine isInterchange_applyInterchange hi hj ?_ <;>
      simp only [i₁, i₂, j₁, j₂, min_eq_left, max_eq_right, min_eq_right, max_eq_left,
        hr'.le, hc'.le]
    · exact hpat
    · rcases hpat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        [exact Or.inr ⟨h2, h1, h4, h3⟩; exact Or.inl ⟨h2, h1, h4, h3⟩]
    · rcases hpat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        [exact Or.inr ⟨h3, h4, h1, h2⟩; exact Or.inl ⟨h3, h4, h1, h2⟩]
    · rcases hpat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        [exact Or.inl ⟨h4, h3, h2, h1⟩; exact Or.inr ⟨h4, h3, h2, h1⟩]
  have hrow_iff : ∀ i : Fin m, (i = i₁ ∨ i = i₂) ↔ (i = r₀ ∨ i = r₁) := fun i ↦ by
    rcases le_total r₀ r₁ with h | h <;> simp [i₁, i₂, h, or_comm]
  have hcol_iff : ∀ j : Fin n, (j = j₁ ∨ j = j₂) ↔ (j = c₀ ∨ j = c₁) := fun j ↦ by
    rcases le_total c₀ c₁ with h | h <;> simp [j₁, j₂, h, or_comm]
  have hX'_eq : ∀ i j, X' i j =
      if (i = r₀ ∨ i = r₁) ∧ (j = c₀ ∨ j = c₁) then 1 - X i j else X i j := fun i j ↦ by
    simp only [X', applyInterchange_apply, hrow_iff, hcol_iff]
  have hfix : ∀ i j, (i = r₀ ∨ i = r₁) → (j = c₀ ∨ j = c₁) → X i j ≠ Y i j →
      (i, j) ∉ diffPositions X' Y := fun i j hi' hj' hne ↦ by
    rw [mem_diffPositions, hX'_eq]; simp only [hi', hj', and_self, ↓reduceIte]
    rcases hX i j with h1 | h1 <;> rcases hY i j with h2 | h2 <;> omega
  have hp1' := hfix r₀ c₀ (Or.inl rfl) (Or.inl rfl) hd1
  have hp2' := hfix r₀ c₁ (Or.inl rfl) (Or.inr rfl) hd2
  have hp3' := hfix r₁ c₁ (Or.inr rfl) (Or.inr rfl) hd3
  have hout_diff : ∀ p : Fin m × Fin n, p ∈ diffPositions X' Y →
      p ∈ diffPositions X Y ∨ p = (r₁, c₀) := fun p hp ↦ by
    have hp_orig := mem_diffPositions.mp hp
    rw [mem_diffPositions, hX'_eq] at hp
    split_ifs at hp with hbox
    · rcases hbox.1 with hrp | hrp <;> rcases hbox.2 with hcp | hcp
      · exact False.elim (hp1' (mem_diffPositions.mpr (hrp ▸ hcp ▸ hp_orig)))
      · exact False.elim (hp2' (mem_diffPositions.mpr (hrp ▸ hcp ▸ hp_orig)))
      · exact Or.inr (Prod.ext hrp hcp)
      · exact False.elim (hp3' (mem_diffPositions.mpr (hrp ▸ hcp ▸ hp_orig)))
    · exact Or.inl (mem_diffPositions.mpr hp)
  exact ⟨X', hXX', diffPositions_card_lt_of_three (by simp [hc]) (by simp [hr]) (by simp [hr])
    (mem_diffPositions.mpr hd1) (mem_diffPositions.mpr hd2) (mem_diffPositions.mpr hd3)
    hp1' hp2' hp3' hout_diff⟩

private lemma interchange_step_of_altCycle {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued)
    {k : ℕ} (hk : IsAltCycle A B k) (hmin : ∀ k' < k, ¬ IsAltCycle A B k') :
    (∃ A' : Matrix (Fin m) (Fin n) ℕ,
        IsInterchange A A' ∧ (diffPositions A' B).card < (diffPositions A B).card) ∨
      (∃ B' : Matrix (Fin m) (Fin n) ℕ,
        IsInterchange B B' ∧ (diffPositions A B').card < (diffPositions A B).card) := by
  rcases hk with ⟨hk2, r, c, h10, h01⟩
  let t₀ : Fin k := ⟨0, by omega⟩; let t₁ : Fin k := ⟨1, by omega⟩
  let r₀ := r t₀; let r₁ := r t₁; let c₀ := c t₀; let c₁ := c t₁
  have h_r0c0 : A r₀ c₀ = 1 ∧ B r₀ c₀ = 0 := h10 t₀
  have h_r0c1 : A r₀ c₁ = 0 ∧ B r₀ c₁ = 1 := by
    simpa [r₀, c₁, t₀, t₁, Nat.mod_eq_of_lt hk2] using h01 t₀
  have h_r1c1 : A r₁ c₁ = 1 ∧ B r₁ c₁ = 0 := h10 t₁
  have hr_ne : r₀ ≠ r₁ := fun h ↦ by have h0 := h_r0c1.1; rw [h] at h0; omega
  have hc_ne : c₀ ≠ c₁ := fun h ↦ by have h1 := h_r0c0.1; rw [h] at h1; omega
  rcases hA r₁ c₀ with hAr1c0 | hAr1c0
  · exact Or.inl (interchange_step_aux hA hB hr_ne hc_ne
      (Or.inl ⟨h_r0c0.1, h_r0c1.1, hAr1c0, h_r1c1.1⟩) (by omega) (by omega) (by omega))
  · rcases hB r₁ c₀ with hBr1c0 | hBr1c0
    · exfalso
      have hk3 : 3 ≤ k := by
        by_contra hlt; have hk_eq2 : k = 2 := by omega
        have h0 := (h01 t₁).1
        have hmod : (t₁.1 + 1) % k = 0 := by dsimp [t₁]; rw [hk_eq2]
        simp only [hmod] at h0; change A r₁ c₀ = 0 at h0; omega
      refine hmin (k - 1) (by omega) ⟨by omega, fun s ↦ r ⟨s.1 + 1, by omega⟩,
        fun s ↦ if s.1 = 0 then c₀ else c ⟨s.1 + 1, by omega⟩, fun s ↦ ?_, fun s ↦ ?_⟩
      · by_cases hs0 : s.1 = 0
        · simp only [hs0, ↓reduceIte]
          rw [show (⟨0 + 1, by omega⟩ : Fin k) = t₁ from Fin.ext (by dsimp [t₁])]
          exact ⟨hAr1c0, hBr1c0⟩
        · simp only [hs0, ↓reduceIte]; exact h10 ⟨s.1 + 1, by omega⟩
      · dsimp only
        by_cases hlast : s.1 + 1 < k - 1
        · have hmodk : (s.1 + 1 + 1) % k = s.1 + 2 := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.mod_eq_of_lt hlast, (by omega : s.1 + 1 ≠ 0), hmodk] using
            h01 ⟨s.1 + 1, by omega⟩
        · have hmod : (s.1 + 1) % (k - 1) = 0 := by
            have := s.isLt; rw [show s.1 + 1 = k - 1 by omega, Nat.mod_self]
          have hmodk : (s.1 + 1 + 1) % k = 0 := by
            have := s.isLt; rw [show s.1 + 1 + 1 = k by omega, Nat.mod_self]
          have h01s := h01 ⟨s.1 + 1, by omega⟩
          simp only [hmod, ↓reduceIte]; simpa [c₀, t₀, hmodk] using h01s
    · obtain ⟨B', hBB', hlt⟩ := interchange_step_aux hB hA hr_ne hc_ne
        (Or.inr ⟨h_r0c0.2, h_r0c1.2, hBr1c0, h_r1c1.2⟩) (by omega) (by omega) (by omega)
      rw [diffPositions_comm B' A, diffPositions_comm B A] at hlt
      exact Or.inr ⟨B', hBB', hlt⟩

/-- **Ryser's Interchange Theorem (`\ref{sec:int-convex}`, Section 1):** any two `{0, 1}`-matrices
in the same Ryser class $\mathcal{A}(R, S)$ can be obtained from one another by a finite sequence
of `2 × 2` interchanges. -/
theorem zeroOneClass_interchange_connected {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A B : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S) (hB : B ∈ zeroOneClass R S) :
    Relation.ReflTransGen IsInterchange A B := by
  classical
  have hmain : ∀ d : ℕ, ∀ A B : Matrix (Fin m) (Fin n) ℕ,
      A ∈ zeroOneClass R S → B ∈ zeroOneClass R S → (diffPositions A B).card = d →
      Relation.ReflTransGen IsInterchange A B := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro A B hA hB hd
      by_cases heq : A = B
      · subst heq; exact Relation.ReflTransGen.refl
      · have h_ex := exists_isAltCycle hA.1 hB.1 (hA.2.1.trans hB.2.1.symm)
          (hA.2.2.trans hB.2.2.symm) heq
        rcases interchange_step_of_altCycle hA.1 hB.1 (Nat.find_spec h_ex)
          (fun k' hk' ↦ Nat.find_min h_ex hk') with ⟨A', hAA', hlt⟩ | ⟨B', hBB', hlt⟩
        · exact Relation.ReflTransGen.head hAA'
            (ih _ (hd ▸ hlt) A' B (hAA'.mem_zeroOneClass hA) hB rfl)
        · exact Relation.ReflTransGen.tail
            (ih _ (hd ▸ hlt) A B' hA (hBB'.mem_zeroOneClass hB) rfl) hBB'.symm
  exact hmain (diffPositions A B).card A B hA hB rfl

/-! ### 5. Concrete joint-hypothesis and negative witnesses -/

/-- A `6 × 6` convex `(0,1)`-matrix with all line sums at least `2` and nontrivial entries in all
outer blocks of the $3 \times 3$ decomposition `\ref{eq:A-form}` around `[1..4] × [1..4]`. -/
def exConvexInterchangeA : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of ![
    ![0, 0, 1, 1, 0, 0],
    ![0, 0, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 1, 0, 0],
    ![0, 0, 1, 1, 0, 0]
  ]

lemma exConvexInterchangeA_def :
    exConvexInterchangeA = Matrix.of ![
      ![0, 0, 1, 1, 0, 0],
      ![0, 0, 1, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 1, 0, 0],
      ![0, 0, 1, 1, 0, 0]
    ] := by rfl

@[simp, grind =] lemma exConvexInterchangeA_apply (i j : Fin 6) :
    exConvexInterchangeA i j =
      (![
        ![0, 0, 1, 1, 0, 0],
        ![0, 0, 1, 1, 1, 0],
        ![1, 1, 1, 1, 1, 1],
        ![1, 1, 1, 1, 1, 1],
        ![0, 1, 1, 1, 0, 0],
        ![0, 0, 1, 1, 0, 0]
      ] : Fin 6 → Fin 6 → ℕ) i j := by rfl

/-- The `6 × 6` convex matrix obtained from `exConvexInterchangeA` by the `(1, 4, 1, 4)`
interchange. -/
def exConvexInterchangeB : Matrix (Fin 6) (Fin 6) ℕ :=
  applyInterchange exConvexInterchangeA ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩

lemma exConvexInterchangeB_def :
    exConvexInterchangeB =
      applyInterchange exConvexInterchangeA
        ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ := by rfl

@[simp, grind =] lemma exConvexInterchangeB_apply (i j : Fin 6) :
    exConvexInterchangeB i j =
      applyInterchange exConvexInterchangeA
        ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ i j := by rfl

/-- Concrete `4 × 4` joint-hypothesis witness on `J1 4 4` and `J2 4 4` for
`interval_shift_of_interchange_lines`, `exists_interval_shift_of_convex_interchange`,
`exists_convex_interchange_iff_blockForm`, and `HasConvexInterchangeBlock`. -/
theorem j1_four_interchange_witness :
    IsConvex (J1 4 4) ∧ IsConvex (J2 4 4) ∧
      (∀ i : Fin 4, 2 ≤ (J1 4 4).rowSum i) ∧
      (∀ j : Fin 4, 2 ≤ (J1 4 4).colSum j) ∧
      IsInterchange (J1 4 4) (J2 4 4) ∧
      HasConvexInterchangeBlock (J1 4 4) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩,
      by decide, by decide, Or.inr (by decide), fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [J1_apply, J2_apply]
  · refine ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩,
      by decide, by decide, Or.inl ((j1_block_eval_iff (by decide) (by decide)).mpr ?_),
      by decide, by decide⟩
    intro i j hi1 hi2 hj1 hj2
    fin_cases i <;> fin_cases j <;> simp_all [J1_apply]

/-- Concrete `6 × 6` joint-hypothesis witness with nontrivial entries across the outer blocks of
`\ref{eq:A-form}` for `interval_shift_of_interchange_lines`,
`exists_interval_shift_of_convex_interchange`, `exists_convex_interchange_iff_blockForm`, and
`HasConvexInterchangeBlock`. -/
theorem convexInterchange_six_witness :
    IsConvex exConvexInterchangeA ∧ IsConvex exConvexInterchangeB ∧
      (∀ i : Fin 6, 2 ≤ exConvexInterchangeA.rowSum i) ∧
      (∀ j : Fin 6, 2 ≤ exConvexInterchangeA.colSum j) ∧
      IsInterchange exConvexInterchangeA exConvexInterchangeB ∧
      HasConvexInterchangeBlock exConvexInterchangeA := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact isInterchange_applyInterchange (i₁ := ⟨1, by decide⟩) (i₂ := ⟨4, by decide⟩)
      (j₁ := ⟨1, by decide⟩) (j₂ := ⟨4, by decide⟩) (by decide) (by decide) (Or.inr (by decide))
  · refine ⟨⟨1, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩,
      by decide, by decide, Or.inl ((j1_block_eval_iff (by decide) (by decide)).mpr ?_),
      by decide, by decide⟩
    intro i j hi1 hi2 hj1 hj2
    fin_cases i <;> fin_cases j <;> simp_all [exConvexInterchangeA_apply]

/-- Negative sharpness witness: the `3 × 3` all-ones matrix `allOnes 3 3` does not admit a
convex-interchange block decomposition. -/
theorem not_hasConvexInterchangeBlock_allOnes : ¬ HasConvexInterchangeBlock (allOnes 3 3) := by
  rintro ⟨i₁, i₂, j₁, j₂, hi, hj, hJ1 | hJ2, -, -⟩
  · have h0 := ((j1_block_eval_iff hi hj).mp hJ1) i₁ j₁ le_rfl hi.le le_rfl hj.le
    simp at h0
  · have h0 := ((j2_block_eval_iff hi hj).mp hJ2) i₁ j₂ le_rfl hi.le hj.le le_rfl
    simp at h0

end Papers.arxiv_2101_04148
