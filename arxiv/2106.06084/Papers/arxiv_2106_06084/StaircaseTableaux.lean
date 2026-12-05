module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06084.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Staircase Young Tableaux and the Gluing Bijection

This module formalizes Section 2 (`\section{Young Tableaux}`, lines 165–265) of Matthew Schmidt,
*A determinant of the Artin-Hasse exponential coefficients*, `arXiv:2106.06084v1`, on the canonical
staircase diagram `YoungDiagram.staircase`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_06084.mem_staircase`, `Papers.arxiv_2106_06084.rowLen_staircase`,
  `Papers.arxiv_2106_06084.transpose_staircase`, `Papers.arxiv_2106_06084.colLen_staircase`,
  `Papers.arxiv_2106_06084.staircase_zero`, `Papers.arxiv_2106_06084.card_staircase_eq_sum_Icc`:
  basic combinatorial API for `YoungDiagram.staircase n`.
- `Papers.arxiv_2106_06084.blockEntry_of_pos`, `Papers.arxiv_2106_06084.threeByThreeTableau`,
  `Papers.arxiv_2106_06084.staircaseThreeExample`,
  `Papers.arxiv_2106_06084.isStaircaseTableau_iff_blockEntry`: 1-indexed block lookup and
  characterization of staircase tableaux `T_n`.
- `Papers.arxiv_2106_06084.IsStaircaseTableau.sum_range_col_le`,
  `Papers.arxiv_2106_06084.IsStaircaseTableau.entry_bounds`,
  `Papers.arxiv_2106_06084.instFintypeStaircaseTableau`,
  `Papers.arxiv_2106_06084.instUniqueStaircaseTableauZero`: telescoping column-sum bound, entry
  bounds `1 ≤ T i j ≤ n * p`, and finiteness of `StaircaseTableau p n`.
- `Papers.arxiv_2106_06084.glueTableau_col_succ`,
  `Papers.arxiv_2106_06084.glueTableau_bottom_left`,
  `Papers.arxiv_2106_06084.glueTableau_col_zero_of_lt`,
  `Papers.arxiv_2106_06084.glueThreeExample_eq`: gluing lemmas for `G(S, T, u)`.
- `Papers.arxiv_2106_06084.truncFirst`, `Papers.arxiv_2106_06084.truncLast`,
  `Papers.arxiv_2106_06084.truncFirst_truncLast`: row-truncation maps `F` and `L`.
- `Papers.arxiv_2106_06084.isStaircaseTableau_glueTableau`,
  `Papers.arxiv_2106_06084.isAdmissibleTriple_truncLast_truncFirst`,
  `Papers.arxiv_2106_06084.glueEquiv`, `Papers.arxiv_2106_06084.bijective_glueEquiv`:
  Proposition 2.7.
-/

public section

namespace Papers.arxiv_2106_06084

open scoped Papers.arxiv_2106_06084

/-! ### 1. Staircase Young diagram API -/

/-- A 0-indexed cell `(i, j)` lies in `YoungDiagram.staircase n` if and only if `i + j < n`. -/
@[scoped simp, scoped grind =]
theorem mem_staircase {n i j : ℕ} : (i, j) ∈ YoungDiagram.staircase n ↔ i + j < n := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.staircase_def,
    YoungDiagram.rowLen_shiftedStaircase]
  split_ifs <;> omega

/-- Row `i` of `YoungDiagram.staircase n` has length `n - i`. -/
@[scoped simp, scoped grind =]
theorem rowLen_staircase (n i : ℕ) : (YoungDiagram.staircase n).rowLen i = n - i := by
  rw [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase]
  split_ifs <;> omega

/-- `YoungDiagram.staircase n` is self-conjugate under diagram transposition. -/
@[scoped simp]
theorem transpose_staircase (n : ℕ) :
    (YoungDiagram.staircase n).transpose = YoungDiagram.staircase n := by
  ext ⟨i, j⟩; simp [add_comm]

/-- Column `j` of `YoungDiagram.staircase n` has length `n - j`. -/
@[scoped simp, scoped grind =]
theorem colLen_staircase (n j : ℕ) : (YoungDiagram.staircase n).colLen j = n - j := by
  rw [← YoungDiagram.rowLen_transpose, transpose_staircase, rowLen_staircase]

/-- The `0`-th staircase diagram is empty. -/
theorem staircase_zero : YoungDiagram.staircase 0 = ⊥ := YoungDiagram.staircase_zero

/-- The total number of cells in `YoungDiagram.staircase n` is `∑ k ∈ Finset.Icc 1 n, k`. -/
theorem card_staircase_eq_sum_Icc (n : ℕ) :
    (YoungDiagram.staircase n).card = ∑ k ∈ Finset.Icc 1 n, k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [YoungDiagram.card_staircase, Nat.choose_succ_succ', Nat.choose_one_right,
      ← YoungDiagram.card_staircase, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), add_comm]

/-! ### 2. 1-indexed block lookups and concrete staircase tableaux -/

/-- Positive 1-indexed block lookup `(T)_{i,j}` equals `T (i - 1) (j - 1)`. -/
theorem blockEntry_of_pos {μ : YoungDiagram} (T : IntTableau μ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) : blockEntry T i j = T (i - 1) (j - 1) := by
  rw [blockEntry_def, ite_eq_left ⟨hi, hj⟩]

/-- Build an integer tableau of staircase shape `(3, 2, 1)` from its six entries. -/
def threeByThreeTableau (a b c d e f : ℤ) : IntTableau (YoungDiagram.staircase 3) :=
  staircaseOfFn 3 fun i j ↦
    match i, j with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c | 1, 0 => d | 1, 1 => e | 2, 0 => f | _, _ => 0

/-- Unfolding equation for `threeByThreeTableau`. -/
theorem threeByThreeTableau_def (a b c d e f : ℤ) :
    threeByThreeTableau a b c d e f =
      staircaseOfFn 3 fun i j ↦
        match i, j with
        | 0, 0 => a | 0, 1 => b | 0, 2 => c | 1, 0 => d | 1, 1 => e | 2, 0 => f | _, _ => 0 := by
  ext i j; rw [threeByThreeTableau, staircaseOfFn_apply, staircaseOfFn_apply]; rfl

@[simp, grind =]
theorem threeByThreeTableau_apply (a b c d e f : ℤ) (i j : ℕ) :
    threeByThreeTableau a b c d e f i j =
      if i + j < 3 then
        match i, j with
        | 0, 0 => a | 0, 1 => b | 0, 2 => c | 1, 0 => d | 1, 1 => e | 2, 0 => f | _, _ => 0
      else 0 := by
  rw [threeByThreeTableau_def, staircaseOfFn_apply]

/-- Concrete integer tableau of staircase shape `(3, 2, 1)` with rows `[1, 2, 3]`, `[4, 5]`,
and `[6]`. -/
def staircaseThreeExample : IntTableau (YoungDiagram.staircase 3) := threeByThreeTableau 1 2 3 4 5 6

/-- Unfolding equation for `staircaseThreeExample`. -/
theorem staircaseThreeExample_def :
    staircaseThreeExample = threeByThreeTableau 1 2 3 4 5 6 := by
  rw [staircaseThreeExample]

@[simp]
theorem staircaseThreeExample_apply (i j : ℕ) :
    staircaseThreeExample i j = threeByThreeTableau 1 2 3 4 5 6 i j := by
  rw [staircaseThreeExample_def]

/-- Verification of row lengths and 1-indexed block lookups on `staircaseThreeExample`. -/
theorem staircaseThreeExample_entries :
    (YoungDiagram.staircase 3).rowLen 0 = 3 ∧ (YoungDiagram.staircase 3).rowLen 1 = 2 ∧
      (YoungDiagram.staircase 3).rowLen 2 = 1 ∧ blockEntry staircaseThreeExample 1 2 = 2 ∧
      blockEntry staircaseThreeExample 2 2 = 5 := by
  simp

/-! ### 3. Staircase tableaux `T_n`, telescoping bounds, and finiteness -/

private lemma sum_Icc_blockEntry_diff {μ : YoungDiagram} (T : IntTableau μ) (m : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 m, (blockEntry T k (j + 1) - blockEntry T k j) =
      ∑ k ∈ Finset.range m, (T k (j - 1 + 1) - T k (j - 1)) := by
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih,
      blockEntry_succ, hsub, blockEntry_of_pos T (Nat.le_add_left 1 m) hj]
    simp

/-- 1-indexed characterization of `IsStaircaseTableau p n T` via `blockEntry`. -/
theorem isStaircaseTableau_iff_blockEntry {p n : ℕ} (T : IntTableau (YoungDiagram.staircase n)) :
    IsStaircaseTableau p n T ↔
      ∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n + 1 - i →
        1 ≤ blockEntry T i j ∧
          blockEntry T i j ≤
            (p : ℤ) + ∑ k ∈ Finset.Icc 1 (i - 1), (blockEntry T k (j + 1) - blockEntry T k j) := by
  rw [isStaircaseTableau_def]
  constructor
  · intro hT i j hi hin hj hjn
    rw [blockEntry_of_pos T hi hj, sum_Icc_blockEntry_diff T (i - 1) hj]
    exact hT (mem_staircase.mpr (by omega))
  · intro h i j hij
    rw [mem_staircase] at hij
    have hcell := h (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
    rw [blockEntry_succ, Nat.add_sub_cancel,
      sum_Icc_blockEntry_diff T i (Nat.le_add_left 1 j)] at hcell
    simpa using hcell

/-- Telescoping column-sum bound: for `(i, j) ∈ YoungDiagram.staircase n`,
`∑ k ∈ Finset.range (i + 1), T k j ≤ (i + 1) * p`. -/
theorem IsStaircaseTableau.sum_range_col_le {p n : ℕ}
    {T : IntTableau (YoungDiagram.staircase n)}
    (hT : IsStaircaseTableau p n T) {i j : ℕ} (hij : (i, j) ∈ YoungDiagram.staircase n) :
    ∑ k ∈ Finset.range (i + 1), T k j ≤ ((i + 1 : ℕ) : ℤ) * (p : ℤ) := by
  rw [isStaircaseTableau_def] at hT
  induction i generalizing j with
  | zero => simpa using (hT hij).2
  | succ i ih =>
    rw [mem_staircase] at hij
    have hbound := (hT (mem_staircase.mpr hij)).2
    rw [Finset.sum_sub_distrib] at hbound
    have hnext := ih (mem_staircase.mpr (by omega : i + (j + 1) < n))
    rw [Finset.sum_range_succ]
    push_cast at hnext ⊢
    have hmul : ((i : ℤ) + 1 + 1) * (p : ℤ) = ((i : ℤ) + 1) * (p : ℤ) + (p : ℤ) := by ring
    linarith

/-- Every active cell `(i, j) ∈ YoungDiagram.staircase n` of a staircase tableau satisfies
`1 ≤ T i j ≤ n * p`. -/
theorem IsStaircaseTableau.entry_bounds {p n : ℕ} {T : IntTableau (YoungDiagram.staircase n)}
    (hT : IsStaircaseTableau p n T) {i j : ℕ} (hij : (i, j) ∈ YoungDiagram.staircase n) :
    1 ≤ T i j ∧ T i j ≤ ((n * p : ℕ) : ℤ) := by
  have hT' := (isStaircaseTableau_def p n T).mp hT
  refine ⟨(hT' hij).1, ?_⟩
  have hcol := hT.sum_range_col_le hij
  rw [Finset.sum_range_succ] at hcol
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range i, T k j :=
    Finset.sum_nonneg fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [mem_staircase] at hij
      linarith [(hT' (mem_staircase.mpr (by omega : k + j < n))).1]
  have hle : ((i + 1 : ℕ) : ℤ) * (p : ℤ) ≤ ((n * p : ℕ) : ℤ) := by
    rw [mem_staircase] at hij
    exact_mod_cast Nat.mul_le_mul_right p (by omega : i + 1 ≤ n)
  linarith

instance instFintypeStaircaseTableau (p n : ℕ) : Fintype (StaircaseTableau p n) :=
  let toTab : ((YoungDiagram.staircase n).cells → Finset.Icc (1 : ℤ) ((n * p : ℕ) : ℤ)) →
      IntTableau (YoungDiagram.staircase n) := fun g ↦
    { entry := fun i j ↦
        if h : (i, j) ∈ (YoungDiagram.staircase n).cells then (g ⟨(i, j), h⟩).1 else 0
      zeros' := fun h ↦ dite_eq_right (by simpa using h) }
  Fintype.ofEquiv
    {g : (YoungDiagram.staircase n).cells → Finset.Icc (1 : ℤ) ((n * p : ℕ) : ℤ) //
      IsStaircaseTableau p n (toTab g)}
    { toFun := fun g ↦ ⟨toTab g.1, g.2⟩
      invFun := fun T ↦
        ⟨fun c ↦ ⟨T.1 c.1.1 c.1.2,
            Finset.mem_Icc.mpr (T.2.entry_bounds ((YoungDiagram.mem_cells _).mp c.2))⟩,
          by
            have hEq : toTab (fun c : (YoungDiagram.staircase n).cells ↦
                ⟨T.1 c.1.1 c.1.2, Finset.mem_Icc.mpr
                  (T.2.entry_bounds ((YoungDiagram.mem_cells _).mp c.2))⟩) = T.1 :=
              IntTableau.ext_on_mem fun _ _ hij ↦ dite_eq_left ((YoungDiagram.mem_cells _).mpr hij)
            rw [hEq]; exact T.2⟩
      left_inv := fun g ↦ by ext c; exact dite_eq_left c.2
      right_inv := fun T ↦ Subtype.ext <|
        IntTableau.ext_on_mem fun _ _ hij ↦ dite_eq_left ((YoungDiagram.mem_cells _).mpr hij) }

instance instUniqueStaircaseTableauZero (p : ℕ) : Unique (StaircaseTableau p 0) where
  default := ⟨default, (isStaircaseTableau_def p 0 _).mpr fun i j h ↦ by simp at h⟩
  uniq T := by ext i j; rw [T.1.zeros (by simp), IntTableau.default_apply]

/-! ### 4. Gluing lemmas for `G(S, T, u)` -/

theorem glueTableau_col_succ {n : ℕ} (S T : IntTableau (YoungDiagram.staircase (n - 1))) (u : ℤ)
    (i j : ℕ) : glueTableau S T u i (j + 1) = T i j := by
  by_cases h : i + (j + 1) < n
  · simp [glueTableau_apply, h]
  · rw [glueTableau_apply, ite_eq_right h, T.zeros]; rw [mem_staircase]; omega

theorem glueTableau_bottom_left {n : ℕ} (hn : 1 ≤ n)
    (S T : IntTableau (YoungDiagram.staircase (n - 1))) (u : ℤ) :
    glueTableau S T u (n - 1) 0 = u := by
  have hlt : n - 1 < n := by omega
  simp [glueTableau_apply, hlt]

theorem glueTableau_col_zero_of_lt {n : ℕ} (S T : IntTableau (YoungDiagram.staircase (n - 1)))
    (u : ℤ) {i : ℕ} (hi : i < n - 1) : glueTableau S T u i 0 = S i 0 := by
  have hlt : i < n := by omega
  have hne : i ≠ n - 1 := by omega
  simp [glueTableau_apply, hlt, hne]

/-- Gluing two `(3, 2, 1)` tableaux with bottom entry `m` yields the `(4, 3, 2, 1)` tableau. -/
theorem glueThreeExample_eq (a b c d e f g h i j k l m : ℤ) :
    glueTableau (n := 4) (threeByThreeTableau a b c d e f)
        (threeByThreeTableau g h i j k l) m =
      staircaseOfFn 4 fun r s ↦
        match r, s with
        | 0, 0 => a | 0, 1 => g | 0, 2 => h | 0, 3 => i
        | 1, 0 => d | 1, 1 => j | 1, 2 => k
        | 2, 0 => f | 2, 1 => l | 3, 0 => m | _, _ => 0 := by
  refine IntTableau.ext_on_mem fun r s hrs ↦ ?_
  rw [mem_staircase] at hrs
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s <;>
    first | omega | simp [glueTableau_apply]

/-! ### 5. Row-truncation maps `F` (`truncFirst`) and `L` (`truncLast`) -/

/-- Truncating the first block of every row shifts columns left by `1`. -/
def truncFirstTableau {n : ℕ} (P : IntTableau (YoungDiagram.staircase n)) :
    IntTableau (YoungDiagram.staircase (n - 1)) where
  entry i j := P i (j + 1)
  zeros' {i j} h := by apply P.zeros; rw [mem_staircase] at h ⊢; omega

/-- Unfolding equation for `truncFirstTableau`. -/
theorem truncFirstTableau_def {n : ℕ} (P : IntTableau (YoungDiagram.staircase n)) :
    truncFirstTableau P =
      { entry := fun i j ↦ P i (j + 1)
        zeros' := fun {i j} h ↦ by apply P.zeros; rw [mem_staircase] at h ⊢; omega } := by
  rw [truncFirstTableau]

@[simp, grind =]
theorem truncFirstTableau_apply {n : ℕ} (P : IntTableau (YoungDiagram.staircase n)) (i j : ℕ) :
    truncFirstTableau P i j = P i (j + 1) := by
  rw [truncFirstTableau]; rfl

/-- Truncating the last block of every row restricts `P` to `YoungDiagram.staircase (n - 1)`. -/
def truncLastTableau {n : ℕ} (P : IntTableau (YoungDiagram.staircase n)) :
    IntTableau (YoungDiagram.staircase (n - 1)) := staircaseOfFn (n - 1) P

/-- Unfolding equation for `truncLastTableau`. -/
theorem truncLastTableau_def {n : ℕ} (P : IntTableau (YoungDiagram.staircase n)) :
    truncLastTableau P = staircaseOfFn (n - 1) P := by
  rw [truncLastTableau]

@[simp, grind =]
theorem truncLastTableau_apply {n : ℕ} (P : IntTableau (YoungDiagram.staircase n)) (i j : ℕ) :
    truncLastTableau P i j = if i + j < n - 1 then P i j else 0 := by
  rw [truncLastTableau_def, staircaseOfFn_apply]

/-- Verification of `truncFirstTableau` and `truncLastTableau` on a `(3, 2, 1)` tableau. -/
theorem truncThreeExample_eq (a b c d e f : ℤ) :
    truncFirstTableau (threeByThreeTableau a b c d e f) =
        staircaseOfFn 2
          (fun i j ↦ match i, j with | 0, 0 => b | 0, 1 => c | 1, 0 => e | _, _ => 0) ∧
      truncLastTableau (threeByThreeTableau a b c d e f) =
        staircaseOfFn 2
          (fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => d | _, _ => 0) := by
  constructor
  · refine IntTableau.ext_on_mem fun i j hij ↦ ?_
    rw [mem_staircase] at hij
    rw [truncFirstTableau_apply (n := 3)]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | omega | simp
  · refine IntTableau.ext_on_mem fun i j hij ↦ ?_
    rw [mem_staircase] at hij
    rw [truncLastTableau_apply (n := 3)]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | omega | simp

/-- First-block row-truncation map `F : T_n → T_{n-1}`. -/
def truncFirst {p n : ℕ} (P : StaircaseTableau p n) : StaircaseTableau p (n - 1) :=
  ⟨truncFirstTableau P.1, (isStaircaseTableau_def p (n - 1) _).mpr fun i j hij ↦ by
    rw [mem_staircase] at hij
    exact (isStaircaseTableau_def p n P.1).mp P.2 (mem_staircase.mpr (by omega : i + (j + 1) < n))⟩

/-- Unfolding equation for `truncFirst`. -/
theorem truncFirst_def {p n : ℕ} (P : StaircaseTableau p n) :
    truncFirst P =
      ⟨truncFirstTableau P.1, (isStaircaseTableau_def p (n - 1) _).mpr fun i j hij ↦ by
        rw [mem_staircase] at hij
        exact (isStaircaseTableau_def p n P.1).mp P.2
          (mem_staircase.mpr (by omega : i + (j + 1) < n))⟩ := by
  rw [truncFirst]

@[simp, grind =]
theorem truncFirst_coe_apply {p n : ℕ} (P : StaircaseTableau p n) (i j : ℕ) :
    (truncFirst P).1 i j = P.1 i (j + 1) := by
  rw [truncFirst_def, truncFirstTableau_apply]

/-- Last-block row-truncation map `L : T_n → T_{n-1}`. -/
def truncLast {p n : ℕ} (P : StaircaseTableau p n) : StaircaseTableau p (n - 1) :=
  ⟨truncLastTableau P.1, (isStaircaseTableau_def p (n - 1) _).mpr fun i j hij ↦ by
    rw [mem_staircase] at hij
    have hP := (isStaircaseTableau_def p n P.1).mp P.2 (mem_staircase.mpr (by omega : i + j < n))
    have hsum :
        ∑ k ∈ Finset.range i, (truncLastTableau P.1 k (j + 1) - truncLastTableau P.1 k j) =
          ∑ k ∈ Finset.range i, (P.1 k (j + 1) - P.1 k j) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [truncLastTableau_apply, truncLastTableau_apply,
          ite_eq_left (by omega : k + (j + 1) < n - 1), ite_eq_left (by omega : k + j < n - 1)]
    rwa [truncLastTableau_apply, ite_eq_left hij, hsum]⟩

/-- Unfolding equation for `truncLast`. -/
theorem truncLast_def {p n : ℕ} (P : StaircaseTableau p n) :
    truncLast P =
      ⟨truncLastTableau P.1, (isStaircaseTableau_def p (n - 1) _).mpr fun i j hij ↦ by
        rw [mem_staircase] at hij
        have hP := (isStaircaseTableau_def p n P.1).mp P.2 (mem_staircase.mpr (by omega : i +
          j < n))
        have hsum :
            ∑ k ∈ Finset.range i, (truncLastTableau P.1 k (j + 1) - truncLastTableau P.1 k j) =
              ∑ k ∈ Finset.range i, (P.1 k (j + 1) - P.1 k j) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [truncLastTableau_apply, truncLastTableau_apply,
              ite_eq_left (by omega : k + (j + 1) < n - 1), ite_eq_left (by omega : k + j < n - 1)]
        rwa [truncLastTableau_apply, ite_eq_left hij, hsum]⟩ := by
  rw [truncLast]

@[simp, grind =]
theorem truncLast_coe_apply {p n : ℕ} (P : StaircaseTableau p n) (i j : ℕ) :
    (truncLast P).1 i j = if i + j < n - 1 then P.1 i j else 0 := by
  rw [truncLast_def, truncLastTableau_apply]

/-- The row-truncation operators `F` and `L` commute on every staircase tableau. -/
@[simp]
theorem truncFirst_truncLast {p n : ℕ} (P : StaircaseTableau p n) :
    truncFirst (truncLast P) = truncLast (truncFirst P) := by
  ext i j
  simp only [truncFirst_coe_apply, truncLast_coe_apply]
  split_ifs <;> first | rfl | omega

/-! ### 6. Proposition 2.7: the gluing bijection -/

/-- For an `n`-admissible triple `(S, T, u)` (`1 ≤ n`) with `F(S) = L(T)`, `G(S, T, u) ∈ T_n`. -/
theorem isStaircaseTableau_glueTableau {p n : ℕ} (hn : 1 ≤ n)
    {S T : StaircaseTableau p (n - 1)} {u : ℤ}
    (hadm : IsAdmissibleTriple p n S T u) (hFL : truncFirst S = truncLast T) :
    IsStaircaseTableau p n (glueTableau S.1 T.1 u) := by
  rw [isStaircaseTableau_def]
  intro i j hij; rw [mem_staircase] at hij
  rcases j with _ | j
  · by_cases hi : i = n - 1
    · subst hi; rw [glueTableau_bottom_left hn]
      have hsum : ∑ k ∈ Finset.range (n - 1),
          (glueTableau S.1 T.1 u k 1 - glueTableau S.1 T.1 u k 0) =
            ∑ k ∈ Finset.range (n - 1), (T.1 k 0 - S.1 k 0) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [glueTableau_col_succ, glueTableau_col_zero_of_lt _ _ _ hk]
      rw [isAdmissibleTriple_iff, admissibleUpperBound_def] at hadm
      rwa [hsum]
    · rw [glueTableau_col_zero_of_lt _ _ _ (by omega)]
      have hsum : ∑ k ∈ Finset.range i,
          (glueTableau S.1 T.1 u k 1 - glueTableau S.1 T.1 u k 0) =
            ∑ k ∈ Finset.range i, (S.1 k 1 - S.1 k 0) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk
          have hk2 : k + 0 < n - 1 - 1 := by omega
          have hEq := congr_arg (fun X : StaircaseTableau p (n - 1 - 1) ↦ X.1 k 0) hFL
          simp only [truncFirst_coe_apply, truncLast_coe_apply, ite_eq_left hk2] at hEq
          rw [glueTableau_col_succ, glueTableau_col_zero_of_lt _ _ _ (by omega), hEq]
      rw [hsum]; exact (isStaircaseTableau_def p (n - 1) S.1).mp S.2 (mem_staircase.mpr (by omega))
  · rw [glueTableau_col_succ]
    have hsum : ∑ k ∈ Finset.range i,
        (glueTableau S.1 T.1 u k (j + 2) - glueTableau S.1 T.1 u k (j + 1)) =
          ∑ k ∈ Finset.range i, (T.1 k (j + 1) - T.1 k j) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [glueTableau_col_succ, glueTableau_col_succ]
    rw [hsum]; exact (isStaircaseTableau_def p (n - 1) T.1).mp T.2 (mem_staircase.mpr (by omega))

/-- For `1 ≤ n` and `P ∈ T_n`, `(truncLast P, truncFirst P, P (n - 1) 0)` is `n`-admissible. -/
theorem isAdmissibleTriple_truncLast_truncFirst {p n : ℕ} (hn : 1 ≤ n)
    (P : StaircaseTableau p n) :
    IsAdmissibleTriple p n (truncLast P) (truncFirst P) (P.1 (n - 1) 0) := by
  have hP := (isStaircaseTableau_def p n P.1).mp P.2 (mem_staircase.mpr (by omega : n - 1 + 0 < n))
  rw [isAdmissibleTriple_iff, admissibleUpperBound_def]
  have hsum : ∑ k ∈ Finset.range (n - 1), ((truncFirst P).1 k 0 - (truncLast P).1 k 0) =
      ∑ k ∈ Finset.range (n - 1), (P.1 k 1 - P.1 k 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [truncFirst_coe_apply, truncLast_coe_apply, ite_eq_left (by omega : k + 0 < n - 1)]
  rwa [hsum]

/-- Equivalence between `n`-admissible triples `(S, T, u)` with `F(S) = L(T)` and `T_n` (`1 ≤ n`),
sending `(S, T, u) ↦ G(S, T, u)` with inverse `P ↦ (L(P), F(P), P (n - 1) 0)`. -/
def glueEquiv (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {x : AdmissibleTriple p n // truncFirst x.1.1 = truncLast x.1.2.1} ≃
      StaircaseTableau p n where
  toFun x := ⟨glueTableau x.1.1.1.1 x.1.1.2.1.1 x.1.1.2.2,
    isStaircaseTableau_glueTableau hn x.1.2 x.2⟩
  invFun P := ⟨⟨(truncLast P, truncFirst P, P.1 (n - 1) 0),
    isAdmissibleTriple_truncLast_truncFirst hn P⟩, truncFirst_truncLast P⟩
  left_inv x := by
    rcases x with ⟨⟨⟨S, T, u⟩, hadm⟩, hFL⟩
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · refine Subtype.ext (IntTableau.ext_on_mem fun i j hij ↦ ?_)
      rw [mem_staircase] at hij; rw [truncLast_coe_apply, ite_eq_left hij]
      rcases j with _ | j
      · exact glueTableau_col_zero_of_lt S.1 T.1 u (by omega)
      · rw [glueTableau_col_succ]
        have hj : i + j < n - 1 - 1 := by omega
        have hEq := congr_arg (fun X : StaircaseTableau p (n - 1 - 1) ↦ X.1 i j) hFL
        simp only [truncFirst_coe_apply, truncLast_coe_apply, ite_eq_left hj] at hEq
        exact hEq.symm
    · exact Subtype.ext <|
        IntTableau.ext fun i j ↦ by rw [truncFirst_coe_apply, glueTableau_col_succ]
    · exact glueTableau_bottom_left hn S.1 T.1 u
  right_inv P := by
    refine Subtype.ext (IntTableau.ext_on_mem fun i j hij ↦ ?_)
    rw [mem_staircase] at hij
    rcases j with _ | j
    · by_cases hi : i = n - 1
      · subst hi; exact glueTableau_bottom_left hn _ _ _
      · rw [glueTableau_col_zero_of_lt _ _ _ (by omega), truncLast_coe_apply,
          ite_eq_left (by omega : i + 0 < n - 1)]
    · rw [glueTableau_col_succ, truncFirst_coe_apply]

@[simp]
theorem glueEquiv_coe_apply (p : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : {x : AdmissibleTriple p n // truncFirst x.1.1 = truncLast x.1.2.1}) :
    (glueEquiv p hn x).1 = glueTableau x.1.1.1.1 x.1.1.2.1.1 x.1.1.2.2 := by
  rw [glueEquiv]; rfl

@[simp]
theorem glueEquiv_symm_apply (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (P : StaircaseTableau p n) :
    (glueEquiv p hn).symm P =
      ⟨⟨(truncLast P, truncFirst P, P.1 (n - 1) 0),
          isAdmissibleTriple_truncLast_truncFirst hn P⟩, truncFirst_truncLast P⟩ := by
  rw [glueEquiv]; rfl

/-- Bijectivity of the gluing map from `{x : AdmissibleTriple p n // F S = L T}` onto `T_n`. -/
theorem bijective_glueEquiv (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (glueEquiv p hn) := (glueEquiv p hn).bijective

end Papers.arxiv_2106_06084
end
