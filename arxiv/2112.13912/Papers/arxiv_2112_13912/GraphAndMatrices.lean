module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.HamiltonianWalks

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Difference Matrices, Distance Conjugation, and Row Products

Lean 4 formalization of Section 2.3 of Omar Aceval Garcia, *On the Number of Maximum Inner Distance
Latin Squares* (`arXiv:2112.13912v1`):

- Difference-matrix reconstruction and compatibility criteria (`horizDiff_vertDiff_compatible`,
  `fromDiffMatrices_zero_zero`, `horizDiff_fromDiffMatrices`, `vertDiff_fromDiffMatrices`,
  `fromDiffMatrices_diffMatrices`, `isCompatibleDiffMatrices_iff_exists_matrix`,
  `isLatinRectangle_fromDiffMatrices_iff`, `horizVertDiff_eq_iff_addEquiv`).
- Distance conjugation and the `2n` divisibility theorem `2 * n ∣ |LS(n, k)|`
  (`horizDiff_distConjugate`, `vertDiff_distConjugate`, `distConjugate_not_addEquiv`,
  `even_mul_dvd_natCard_LS`).
- Row-product characterizations (`vertDiff_row_const_of_horizDiff_eq`,
  `horizDiff_col_const_of_vertDiff_eq`, `isRowProduct_iff_vertDiff_col_eq`), circulant and
  back-circulant difference-matrix shift characterizations (`horizDiff_circulant`,
  `vertDiff_circulant`, `horizDiff_backCirculant`, `vertDiff_backCirculant`,
  `isCirculant_iff_horizDiff_vertDiff`, `isBackCirculant_iff_horizDiff_vertDiff`),
  constant-difference characterizations for row products (`isCirculant_isRowProduct_iff`,
  `isBackCirculant_isRowProduct_iff`), and counterexamples to both sentences of Lemma 2.11
  (`lemma_circulant_horizDiff_wrap_counterexample`, `lemma_circulant_rowProduct_counterexample`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `horizDiff_vertDiff_compatible`, `fromDiffMatrices_zero_zero`, `horizDiff_fromDiffMatrices`,
  `vertDiff_fromDiffMatrices`, `fromDiffMatrices_diffMatrices`,
  `isCompatibleDiffMatrices_iff_exists_matrix`, `isLatinRectangle_fromDiffMatrices_iff`,
  `horizVertDiff_eq_iff_addEquiv`.
- `horizDiff_distConjugate`, `vertDiff_distConjugate`, `distConjugate_not_addEquiv`,
  `even_mul_dvd_natCard_LS`.
- `vertDiff_row_const_of_horizDiff_eq`, `horizDiff_col_const_of_vertDiff_eq`,
  `isRowProduct_iff_vertDiff_col_eq`, `horizDiff_circulant`, `vertDiff_circulant`,
  `horizDiff_backCirculant`, `vertDiff_backCirculant`, `isCirculant_iff_horizDiff_vertDiff`,
  `isBackCirculant_iff_horizDiff_vertDiff`, `lemma_circulant_horizDiff_wrap_counterexample`,
  `isCirculant_isRowProduct_iff`, `isBackCirculant_isRowProduct_iff`,
  `lemma_circulant_rowProduct_counterexample`.

## Source correspondence

- Section 2.3 (`main.tex`, lines 360–483, Lemma 2.7
  `\label{H V conditions}`, Lemma 2.8, Theorem 2.9, Lemma 2.10 `\label{row prod equivalent}`,
  Lemma 2.11 `\label{circulants cap products}`):
  `isCompatibleDiffMatrices_iff_exists_matrix`, `isLatinRectangle_fromDiffMatrices_iff`,
  `horizVertDiff_eq_iff_addEquiv`, `distConjugate_not_addEquiv`, `even_mul_dvd_natCard_LS`,
  `vertDiff_row_const_of_horizDiff_eq`, `isRowProduct_iff_vertDiff_col_eq`,
  `horizDiff_circulant`, `vertDiff_circulant`, `horizDiff_backCirculant`,
  `vertDiff_backCirculant`, `isCirculant_iff_horizDiff_vertDiff`,
  `isBackCirculant_iff_horizDiff_vertDiff`, `isCirculant_isRowProduct_iff`,
  `isBackCirculant_isRowProduct_iff`.

## Formalization Notes

- Lemma 2.11, Sentence 1 (`\label{circulants cap products}`, `main.tex:477`, `arXiv:2112.13912v1`)
  asserts that if `L = ℓ(1, H, V)` is circulant (or back-circulant), then `H` and `V` are both
  circulant (or back-circulant), and its proof (`main.tex:480`) claims an equivalence. While `V`
  is indeed cyclically shifted (`vertDiff_circulant`, `vertDiff_backCirculant`), `H` has `n - 1`
  columns and satisfies only the non-wrapping diagonal shift (`horizDiff_circulant`,
  `horizDiff_backCirculant`), failing cyclic row-shift across the column wrap (counterexample
  `lemma_circulant_horizDiff_wrap_counterexample` at order `6`); moreover, the equivalence needs
  the initial relation `h_{0,0} + v_{0,1} ≡ 0` or `v_{0,0} = h_{0,0}`
  (`isCirculant_iff_horizDiff_vertDiff`, `isBackCirculant_iff_horizDiff_vertDiff`).
- Lemma 2.11, Sentence 2 (`\label{circulants cap products}`, `main.tex:477`, `arXiv:2112.13912v1`)
  asserts that a Latin square is both a circulant (or back-circulant) and a row product iff `H`
  and `V` are constant matrices; the converse fails (e.g. `L(i, j) = (i + 2j) mod 5` has constant
  `H = 2` and `V = 1` yet is neither circulant nor back-circulant). Repaired sharp equivalences
  are `isCirculant_isRowProduct_iff` and `isBackCirculant_isRowProduct_iff`, with counterexample
  `lemma_circulant_rowProduct_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Section 2.3: Difference Matrices, Distance Conjugation, and Row Products -/

section DifferenceMatrices

private lemma mod_sub_add_step' (n a b : ℕ) (hn : 0 < n) (hb : b < n) :
    ((a + b) % n + n - a % n) % n = b := by
  have ha : a % n < n := Nat.mod_lt a hn
  have h1 : (a + b) % n + n - a % n = (a + b) % n + (n - a % n) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : a + b + (n - a % n) = b + n * (a / n + 1) := by
    have hdiv := Nat.div_add_mod a n
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private lemma finFilter_lt_succ_gen {m : ℕ} (k : ℕ) (hk : k < m - 1) :
    Finset.univ.filter (fun t : Fin (m - 1) ↦ t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin (m - 1) ↦ t.val < k)) := by
  ext t
  have ht := t.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma finSubMod_trans_add' {n : ℕ} (a b c : Fin n) :
    finSubMod n c a = finAddMod n (finSubMod n b a) (finSubMod n c b) := by
  apply finAddMod_right_cancel (c := a)
  rw [finAddMod_finSubMod_cancel, finAddMod_assoc, finAddMod_comm n (finSubMod n c b) a,
    ← finAddMod_assoc, finAddMod_finSubMod_cancel, finAddMod_comm, finAddMod_finSubMod_cancel]

/-- The horizontal and vertical difference matrices of any `m × n` matrix are compatible. -/
theorem horizDiff_vertDiff_compatible {m n : ℕ} (M : Fin m → Fin n → Fin n) :
    IsCompatibleDiffMatrices (horizDiff M) (vertDiff M) := by
  intro i j
  simp only [horizDiff_apply, vertDiff_apply]
  have h1 := finSubMod_trans_add' (M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (M ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩)
    (M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
  have h2 := finSubMod_trans_add' (M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (M ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩)
    (M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
  exact h1.symm.trans h2

/-- Reconstructing `fromDiffMatrices` yields `s` at cell `(0, 0)`. -/
@[simp] lemma fromDiffMatrices_zero_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Fin n)
    (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n) :
    fromDiffMatrices hn s H V ⟨0, hm⟩ ⟨0, hn⟩ = s := by
  ext; simp [fromDiffMatrices_val, Nat.mod_eq_of_lt s.isLt]

/-- Horizontal difference matrix of `fromDiffMatrices hn s H V` equals `H`. -/
theorem horizDiff_fromDiffMatrices {m n : ℕ} (hn : 0 < n) (s : Fin n)
    (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n) :
    horizDiff (fromDiffMatrices hn s H V) = H := by
  ext i j
  simp only [horizDiff_apply, finSubMod_val, fromDiffMatrices_val]
  rw [finFilter_lt_succ_gen j.val j.isLt, Finset.sum_insert (by simp)]
  set A := s.val + ∑ k ∈ Finset.univ.filter (fun k : Fin (m - 1) ↦ k.val < i.val),
    (V k ⟨0, hn⟩).val
  set B := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < j.val), (H i k).val
  rw [show A + ((H i j).val + B) = (A + B) + (H i j).val by ring]
  exact mod_sub_add_step' n (A + B) (H i j).val hn (H i j).isLt

/-- Vertical difference matrix of `fromDiffMatrices hn s H V` equals `V` whenever `(H, V)` is
compatible. -/
theorem vertDiff_fromDiffMatrices {m n : ℕ} (hn : 0 < n) (s : Fin n)
    (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n)
    (hcomp : IsCompatibleDiffMatrices H V) :
    vertDiff (fromDiffMatrices hn s H V) = V := by
  have hrow0 : ∀ (k : Fin (m - 1)) (c : ℕ) (hc : c < n),
      finSubMod n (fromDiffMatrices hn s H V ⟨k.val + 1, by omega⟩ ⟨c, hc⟩)
        (fromDiffMatrices hn s H V ⟨k.val, by omega⟩ ⟨c, hc⟩) = V k ⟨c, hc⟩ := by
    intro k c hc
    induction c with
    | zero =>
      ext
      simp only [finSubMod_val, fromDiffMatrices_val]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < 0),
          (H ⟨k.val + 1, by omega⟩ t).val = 0 := by simp
      have h0' : ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < 0),
          (H ⟨k.val, by omega⟩ t).val = 0 := by simp
      rw [h0, h0', add_zero, add_zero, finFilter_lt_succ_gen k.val k.isLt,
        Finset.sum_insert (by simp)]
      set A := ∑ k' ∈ Finset.univ.filter (fun k' : Fin (m - 1) ↦ k'.val < k.val),
        (V k' ⟨0, hn⟩).val
      rw [show s.val + ((V k ⟨0, hn⟩).val + A) = (s.val + A) + (V k ⟨0, hn⟩).val by ring]
      exact mod_sub_add_step' n (s.val + A) (V k ⟨0, hn⟩).val hn (V k ⟨0, hn⟩).isLt
    | succ t ih =>
      have ht : t < n - 1 := by omega
      have hcomp_t := hcomp k ⟨t, ht⟩
      have hM_comp := horizDiff_vertDiff_compatible (fromDiffMatrices hn s H V) k ⟨t, ht⟩
      have hH := congrFun (congrFun (horizDiff_fromDiffMatrices hn s H V) ⟨k.val, by omega⟩)
        ⟨t, ht⟩
      have hH' := congrFun (congrFun (horizDiff_fromDiffMatrices hn s H V) ⟨k.val + 1, by omega⟩)
        ⟨t, ht⟩
      simp only [horizDiff_apply] at hM_comp hH hH'
      rw [hH, hH'] at hM_comp
      have ih_t := ih (by omega)
      have hM_val : finAddMod n (H ⟨k.val, by omega⟩ ⟨t, ht⟩)
          (finSubMod n (fromDiffMatrices hn s H V ⟨k.val + 1, by omega⟩ ⟨t + 1, hc⟩)
            (fromDiffMatrices hn s H V ⟨k.val, by omega⟩ ⟨t + 1, hc⟩)) =
          finAddMod n (V k ⟨t, by omega⟩) (H ⟨k.val + 1, by omega⟩ ⟨t, ht⟩) := by
        simpa [ih_t] using hM_comp
      rw [← hcomp_t] at hM_val
      exact finAddMod_left_cancel hM_val
  ext i j
  have h1 := congrArg Fin.val (hrow0 i j.val j.isLt)
  simpa only [vertDiff_apply, Fin.eta] using h1

/-- Reconstructing an `m × n` matrix from its top-left entry and difference matrices recovers the
matrix. -/
theorem fromDiffMatrices_diffMatrices {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (M : Fin m → Fin n → Fin n) :
    fromDiffMatrices hn (M ⟨0, hm⟩ ⟨0, hn⟩) (horizDiff M) (vertDiff M) = M := by
  funext i j
  have hcol0 : ∀ (iv : ℕ) (hiv : iv < m),
      fromDiffMatrices hn (M ⟨0, hm⟩ ⟨0, hn⟩) (horizDiff M) (vertDiff M) ⟨iv, hiv⟩ ⟨0, hn⟩ =
        M ⟨iv, hiv⟩ ⟨0, hn⟩ := by
    intro iv hiv
    induction iv with
    | zero => exact fromDiffMatrices_zero_zero hm hn _ _ _
    | succ k ih =>
      have hk : k < m - 1 := by omega
      have hv := congrFun (congrFun (vertDiff_fromDiffMatrices hn (M ⟨0, hm⟩ ⟨0, hn⟩)
        (horizDiff M) (vertDiff M) (horizDiff_vertDiff_compatible M)) ⟨k, hk⟩) ⟨0, hn⟩
      simp only [vertDiff_apply] at hv
      rw [ih (by omega)] at hv
      have hadd := congrArg (fun x ↦ finAddMod n x (M ⟨k, by omega⟩ ⟨0, hn⟩)) hv
      simpa [finAddMod_finSubMod_cancel] using hadd
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => exact hcol0 i.val i.isLt
  | succ k ih =>
    have hk : k < n - 1 := by omega
    have hh := congrFun (congrFun (horizDiff_fromDiffMatrices hn (M ⟨0, hm⟩ ⟨0, hn⟩)
      (horizDiff M) (vertDiff M)) i) ⟨k, hk⟩
    simp only [horizDiff_apply] at hh
    rw [ih (by omega)] at hh
    have hadd := congrArg (fun x ↦ finAddMod n x (M i ⟨k, by omega⟩)) hh
    simpa [finAddMod_finSubMod_cancel] using hadd

/-- Matrices `H` and `V` arise as `(horizDiff M, vertDiff M)` of a unique matrix `M` with
`M 0 0 = s` iff `IsCompatibleDiffMatrices H V`. -/
theorem isCompatibleDiffMatrices_iff_exists_matrix {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : Fin n) (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n) :
    IsCompatibleDiffMatrices H V ↔
      ∃! M : Fin m → Fin n → Fin n,
        M ⟨0, hm⟩ ⟨0, hn⟩ = s ∧ horizDiff M = H ∧ vertDiff M = V := by
  constructor
  · intro hcomp
    refine ⟨fromDiffMatrices hn s H V,
      ⟨fromDiffMatrices_zero_zero hm hn s H V, horizDiff_fromDiffMatrices hn s H V,
        vertDiff_fromDiffMatrices hn s H V hcomp⟩, ?_⟩
    rintro M ⟨rfl, rfl, rfl⟩
    exact (fromDiffMatrices_diffMatrices hm hn M).symm
  · rintro ⟨M, ⟨_, rfl, rfl⟩, _⟩
    exact horizDiff_vertDiff_compatible M

/-- Under compatibility `IsCompatibleDiffMatrices H V`, `fromDiffMatrices hn s H V` is an
`m × n` Latin rectangle iff every row of `H` is a valid difference row and every column of `V`
is a valid difference row. -/
theorem isLatinRectangle_fromDiffMatrices_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Fin n)
    (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n)
    (hcomp : IsCompatibleDiffMatrices H V) :
    IsLatinRectangle (fromDiffMatrices hn s H V) ↔
      (∀ i : Fin m, IsValidDiffRow (H i)) ∧
        (∀ (j : Fin n) (i₁ i₂ : Fin (m - 1)), i₁.val ≤ i₂.val →
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m - 1) ↦ i₁.val ≤ i.val ∧ i.val ≤ i₂.val),
            (V i j).val) % n ≠ 0) := by
  set M := fromDiffMatrices hn s H V
  have hH : horizDiff M = H := horizDiff_fromDiffMatrices hn s H V
  have hV : vertDiff M = V := vertDiff_fromDiffMatrices hn s H V hcomp
  have hcol_sum : ∀ (j : Fin n) (a k : ℕ) (ha : a ≤ k) (hk : k < m),
      finSubMod n (M ⟨k, hk⟩ j) (M ⟨a, by omega⟩ j) =
        ⟨(∑ i ∈ Finset.univ.filter (fun i : Fin (m - 1) ↦ a ≤ i.val ∧ i.val < k),
          (V i j).val) % n, Nat.mod_lt _ hn⟩ := by
    intro j a k ha hk
    induction k with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      ext
      rw [finSubMod_self]
      have hflt : Finset.univ.filter (fun i : Fin (m - 1) ↦ 0 ≤ i.val ∧ i.val < 0) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [Finset.mem_filter] at hx; omega
      dsimp only
      rw [hflt, Finset.sum_empty, Nat.zero_mod]
    | succ t ih =>
      by_cases hteq : a = t + 1
      · subst hteq
        ext
        rw [finSubMod_self]
        have hflt : Finset.univ.filter
            (fun i : Fin (m - 1) ↦ t + 1 ≤ i.val ∧ i.val < t + 1) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun x hx ↦ by
            simp only [Finset.mem_filter] at hx; omega
        dsimp only
        rw [hflt, Finset.sum_empty, Nat.zero_mod]
      · have iht := ih (by omega) (by omega)
        have htrans := finSubMod_trans_add' (M ⟨a, by omega⟩ j) (M ⟨t, by omega⟩ j)
          (M ⟨t + 1, hk⟩ j)
        have hvt : finSubMod n (M ⟨t + 1, hk⟩ j) (M ⟨t, by omega⟩ j) = V ⟨t, by omega⟩ j := by
          have := congrFun (congrFun hV ⟨t, by omega⟩) j
          simpa [vertDiff_apply] using this
        rw [htrans, iht, hvt]
        ext
        simp only [finAddMod_val]
        have hflt : Finset.univ.filter
            (fun i : Fin (m - 1) ↦ a ≤ i.val ∧ i.val < t + 1) =
            insert ⟨t, by omega⟩
              (Finset.univ.filter (fun i : Fin (m - 1) ↦ a ≤ i.val ∧ i.val < t)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hflt, Finset.sum_insert (by simp)]
        rw [Nat.add_comm (V ⟨t, by omega⟩ j).val, Nat.mod_add_mod]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i ↦ ?_, fun j i₁ i₂ hle hzero ↦ ?_⟩
    · rw [← hH]
      have hlat : IsLatinRow (M i) := (Finite.injective_iff_bijective).mp (hrow i)
      exact (isLatinRow_iff_isValidDiffRow hn (M i)).mp hlat
    · have hi₂ : i₂.val + 1 < m := by omega
      have hf := congrArg Fin.val (hcol_sum j i₁.val (i₂.val + 1) (by omega) hi₂)
      have hflt : Finset.univ.filter
          (fun i : Fin (m - 1) ↦ i₁.val ≤ i.val ∧ i.val < i₂.val + 1) =
          Finset.univ.filter (fun i : Fin (m - 1) ↦ i₁.val ≤ i.val ∧ i.val ≤ i₂.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      dsimp only at hf
      rw [hflt, hzero] at hf
      rw [finSubMod_val_eq_zero_iff] at hf
      have hinj := congrArg Fin.val ((hcol j) hf)
      dsimp only at hinj
      omega
  · rintro ⟨hHvalid, hVvalid⟩
    refine ⟨fun i ↦ ?_, fun j i₁ i₂ hij ↦ ?_⟩
    · have hlat : IsLatinRow (fromDiffRow hn (M i ⟨0, hn⟩) (H i)) :=
        (isLatinRow_fromDiffRow_iff hn _ _).mpr (hHvalid i)
      have heq : M i = fromDiffRow hn (M i ⟨0, hn⟩) (H i) := by
        rw [← hH]
        exact (fromDiffRow_diffRow hn (M i)).symm
      rw [heq]; exact hlat.injective
    · suffices key : ∀ a b : Fin m, M a j = M b j → a.val ≤ b.val → a = b by
        rcases Nat.le_total i₁.val i₂.val with h | h
        · exact key i₁ i₂ hij h
        · exact (key i₂ i₁ hij.symm h).symm
      intro a b hab hle
      by_cases heq : a.val = b.val
      · exact Fin.ext heq
      · have hlt : a.val < b.val := by omega
        have hf := congrArg Fin.val (hcol_sum j a.val b.val hle b.isLt)
        have hb_eq : (⟨b.val, b.isLt⟩ : Fin m) = b := Fin.eta b b.isLt
        have ha_eq : (⟨a.val, by omega⟩ : Fin m) = a := Fin.eta a a.isLt
        rw [hb_eq, ha_eq, hab, finSubMod_self] at hf
        have hbad := hVvalid j ⟨a.val, by omega⟩ ⟨b.val - 1, by omega⟩ (by dsimp; omega)
        have hflt : Finset.univ.filter
            (fun i : Fin (m - 1) ↦ a.val ≤ i.val ∧ i.val ≤ b.val - 1) =
            Finset.univ.filter (fun i : Fin (m - 1) ↦ a.val ≤ i.val ∧ i.val < b.val) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hflt] at hbad
        exact False.elim (hbad hf.symm)

/-- Two Latin squares of order `n > 0` have the same horizontal and vertical difference matrices iff
one is an addition shift `L₂ = addShift L₁ s` of the other. -/
theorem horizVertDiff_eq_iff_addEquiv {n : ℕ} (hn : 0 < n) (L₁ L₂ : LatinSquare (Fin n)) :
    (horizDiff L₁.toFun = horizDiff L₂.toFun ∧ vertDiff L₁.toFun = vertDiff L₂.toFun) ↔
      addEquiv L₁ L₂ := by
  constructor
  · rintro ⟨hH, hV⟩
    refine ⟨finSubMod n (L₂ ⟨0, hn⟩ ⟨0, hn⟩) (L₁ ⟨0, hn⟩ ⟨0, hn⟩), ?_⟩
    apply LatinSquare.ext
    intro i j
    have hrec₁ := fromDiffMatrices_diffMatrices hn hn L₁.toFun
    have hrec₂ := fromDiffMatrices_diffMatrices hn hn L₂.toFun
    have h1 := congrFun (congrFun hrec₁ i) j
    have h2 := congrFun (congrFun hrec₂ i) j
    simp only [addShift_apply]
    change L₂.toFun i j = finAddMod n (L₁.toFun i j) _
    rw [← h1, ← h2, hH, hV]
    ext
    simp only [fromDiffMatrices_val, finAddMod_val, finSubMod_val]
    set A1 := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < i.val),
      (vertDiff L₂.toFun k ⟨0, hn⟩).val
    set A2 := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < j.val),
      (horizDiff L₂.toFun i k).val
    rw [Nat.add_assoc (L₂ ⟨0, hn⟩ ⟨0, hn⟩).val A1 A2,
      Nat.add_assoc (L₁ ⟨0, hn⟩ ⟨0, hn⟩).val A1 A2]
    set A := A1 + A2
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have hs1 : (L₁ ⟨0, hn⟩ ⟨0, hn⟩).val ≤ n := (L₁ ⟨0, hn⟩ ⟨0, hn⟩).isLt.le
    rw [show (L₁ ⟨0, hn⟩ ⟨0, hn⟩).val + A +
        ((L₂ ⟨0, hn⟩ ⟨0, hn⟩).val + n - (L₁ ⟨0, hn⟩ ⟨0, hn⟩).val) =
        ((L₂ ⟨0, hn⟩ ⟨0, hn⟩).val + A) + n by omega]
    rw [Nat.add_mod_right]
  · rintro ⟨s, rfl⟩
    constructor
    · ext i j; simp [horizDiff_apply, addShift_apply]
    · ext i j; simp [vertDiff_apply, addShift_apply]

private lemma finSubMod_const_sub {n : ℕ} (c a b : Fin n) :
    finSubMod n (finSubMod n c a) (finSubMod n c b) = finNegMod n (finSubMod n a b) := by
  rw [finNegMod_finSubMod]
  apply finAddMod_left_cancel (c := finSubMod n c b)
  rw [finAddMod_comm, finAddMod_finSubMod_cancel]
  apply finAddMod_right_cancel (c := a)
  rw [finAddMod_assoc n]
  simp only [finAddMod_finSubMod_cancel]

/-- Distance conjugation negates the horizontal difference matrix. -/
theorem horizDiff_distConjugate {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) (i : Fin n)
    (j : Fin (n - 1)) :
    horizDiff (distConjugate hn L).toFun i j = finNegMod n (horizDiff L.toFun i j) := by
  simp only [horizDiff_apply, distConjugate_apply]
  exact finSubMod_const_sub _ (L i ⟨j.val + 1, by omega⟩) (L i ⟨j.val, by omega⟩)

/-- Distance conjugation negates the vertical difference matrix. -/
theorem vertDiff_distConjugate {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) (i : Fin (n - 1))
    (j : Fin n) :
    vertDiff (distConjugate hn L).toFun i j = finNegMod n (vertDiff L.toFun i j) := by
  simp only [vertDiff_apply, distConjugate_apply]
  exact finSubMod_const_sub _ (L ⟨i.val + 1, by omega⟩ j) (L ⟨i.val, by omega⟩ j)

/-- Distance conjugation commutes with addition shifts. -/
theorem distConjugate_addShift {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) (s : Fin n) :
    distConjugate hn (addShift L s) = addShift (distConjugate hn L) s := by
  apply LatinSquare.ext
  intro i j
  simp only [distConjugate_apply, addShift_apply]
  have h1 : finAddMod n (finAddMod n (L ⟨0, hn⟩ ⟨0, hn⟩) s)
      (finAddMod n (L ⟨0, hn⟩ ⟨0, hn⟩) s) =
      finAddMod n (finAddMod n (L ⟨0, hn⟩ ⟨0, hn⟩) (L ⟨0, hn⟩ ⟨0, hn⟩))
        (finAddMod n s s) := by
    rw [finAddMod_assoc n (L ⟨0, hn⟩ ⟨0, hn⟩) s (finAddMod n (L ⟨0, hn⟩ ⟨0, hn⟩) s),
      finAddMod_comm n s (finAddMod n (L ⟨0, hn⟩ ⟨0, hn⟩) s),
      finAddMod_assoc n (L ⟨0, hn⟩ ⟨0, hn⟩) s s,
      ← finAddMod_assoc n (L ⟨0, hn⟩ ⟨0, hn⟩) (L ⟨0, hn⟩ ⟨0, hn⟩) (finAddMod n s s)]
  rw [h1, finSubMod_eq_finAddMod_finNegMod n, finSubMod_eq_finAddMod_finNegMod n]
  have hz : ∀ x : Fin n, finAddMod n (finNegMod n x) x = ⟨0, hn⟩ := fun x ↦ by
    rw [finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]; ext; exact finSubMod_self x
  have hneg : finNegMod n (finAddMod n (L i j) s) =
      finAddMod n (finNegMod n (L i j)) (finNegMod n s) := by
    apply finAddMod_right_cancel (c := finAddMod n (L i j) s)
    rw [hz]
    rw [finAddMod_assoc n, finAddMod_comm n (finNegMod n s) (finAddMod n (L i j) s),
      finAddMod_assoc n, finAddMod_comm n s (finNegMod n s), hz s, finAddMod_zero, hz]
  rw [hneg, finAddMod_assoc n, finAddMod_comm n (finAddMod n s s),
    finAddMod_assoc n (finNegMod n (L i j)), ← finAddMod_assoc n (finNegMod n s) s s,
    hz s, zero_finAddMod, ← finAddMod_assoc n]

/-- For `n ≥ 3` and any Latin square `L` of order `n`, `distConjugate _ L` is never
addition-equivalent to `L`. -/
theorem distConjugate_not_addEquiv {n : ℕ} (hn : 3 ≤ n) (L : LatinSquare (Fin n)) :
    ¬ addEquiv L (distConjugate (by omega) L) := by
  intro heq
  have hdiff := (horizVertDiff_eq_iff_addEquiv (by omega) L (distConjugate (by omega) L)).mpr heq
  have h0 : horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩ =
      finNegMod n (horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    have h := congrFun (congrFun hdiff.1 ⟨0, by omega⟩) ⟨0, by omega⟩
    rwa [horizDiff_distConjugate] at h
  set d := horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩
  have hne0 : d.val ≠ 0 := by
    intro h0d
    have hsub := congrArg Fin.val (Fin.ext h0d : d = ⟨0, by omega⟩)
    simp only [d, horizDiff_apply] at hsub
    rw [finSubMod_val_eq_zero_iff] at hsub
    have hinj := (L.row_bijective ⟨0, by omega⟩).injective hsub
    simp only [Fin.ext_iff] at hinj
    omega
  have h2d : finAddMod n d d = ⟨0, by omega⟩ := by
    calc finAddMod n d d
      _ = finAddMod n (finNegMod n d) d := by rw [← h0]
      _ = ⟨0, by omega⟩ := by
        rw [finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]; ext; exact finSubMod_self d
  have hd_half : 2 * d.val = n := by
    have hval := congrArg Fin.val h2d
    simp only [finAddMod_val] at hval
    have hdlt := d.isLt
    have hpos : 0 < d.val := Nat.pos_of_ne_zero hne0
    have hdvd : n ∣ d.val + d.val := Nat.dvd_of_mod_eq_zero hval
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk; omega
    have hk_lt : k < 2 := by
      by_contra hge
      push Not at hge
      have hmul := Nat.mul_le_mul_left n hge
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    rw [mul_one] at hk
    omega
  have h1 : horizDiff L.toFun ⟨0, by omega⟩ ⟨1, by omega⟩ =
      finNegMod n (horizDiff L.toFun ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    have h := congrFun (congrFun hdiff.1 ⟨0, by omega⟩) ⟨1, by omega⟩
    rwa [horizDiff_distConjugate] at h
  set d₁ := horizDiff L.toFun ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne1 : d₁.val ≠ 0 := by
    intro h0d
    have hsub := congrArg Fin.val (Fin.ext h0d : d₁ = ⟨0, by omega⟩)
    simp only [d₁, horizDiff_apply] at hsub
    rw [finSubMod_val_eq_zero_iff] at hsub
    have hinj := (L.row_bijective ⟨0, by omega⟩).injective hsub
    simp only [Fin.ext_iff] at hinj
    omega
  have h2d₁ : finAddMod n d₁ d₁ = ⟨0, by omega⟩ := by
    calc finAddMod n d₁ d₁
      _ = finAddMod n (finNegMod n d₁) d₁ := by rw [← h1]
      _ = ⟨0, by omega⟩ := by
        rw [finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]; ext; exact finSubMod_self d₁
  have hd₁_half : 2 * d₁.val = n := by
    have hval := congrArg Fin.val h2d₁
    simp only [finAddMod_val] at hval
    have hdlt := d₁.isLt
    have hpos : 0 < d₁.val := Nat.pos_of_ne_zero hne1
    have hdvd : n ∣ d₁.val + d₁.val := Nat.dvd_of_mod_eq_zero hval
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk; omega
    have hk_lt : k < 2 := by
      by_contra hge
      push Not at hge
      have hmul := Nat.mul_le_mul_left n hge
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    rw [mul_one] at hk
    omega
  have hd_eq : d = d₁ := Fin.ext (by omega)
  have h02 : L ⟨0, by omega⟩ ⟨2, by omega⟩ = L ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    rw [← finSubMod_val_eq_zero_iff n]
    rw [finSubMod_trans_add' (L ⟨0, by omega⟩ ⟨0, by omega⟩) (L ⟨0, by omega⟩ ⟨1, by omega⟩)
      (L ⟨0, by omega⟩ ⟨2, by omega⟩)]
    change (finAddMod n d d₁).val = 0
    rw [← hd_eq, h2d]
  have hinj := (L.row_bijective ⟨0, by omega⟩).injective h02
  simp only [Fin.ext_iff] at hinj
  omega

/-- For every `n ≥ 3` and every `k`, distance conjugation pairs addition classes of normalized
squares in `LS(n, k)` into `2`-element orbits, so `2 * n ∣ Nat.card (LS n k)`. -/
theorem even_mul_dvd_natCard_LS {n k : ℕ} (hn : 3 ≤ n) : 2 * n ∣ Nat.card (LS n k) := by
  let S := {L : LatinSquare (Fin n) // L ∈ LS n k ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩}
  let f : S → S := fun ⟨L, hLk, hL0⟩ ↦
    ⟨distConjugate (by omega) L, by
      rw [mem_LS_iff, innerDist_distConjugate]; exact hLk,
      by rw [distConjugate_topLeft]; exact hL0⟩
  have hf_inv : Function.Involutive f := fun ⟨L, _, _⟩ ↦ by
    apply Subtype.ext; exact distConjugate_distConjugate (by omega) L
  have hf_ne : ∀ x : S, f x ≠ x := by
    rintro ⟨L, _, _⟩ hx
    have hL : distConjugate (by omega) L = L := congrArg Subtype.val hx
    exact distConjugate_not_addEquiv hn L ⟨⟨0, by omega⟩, by rw [hL, addShift_zero]⟩
  have h2dvd : 2 ∣ Nat.card S := by
    classical
    let R : S → S → Prop := fun x y ↦ x = y ∨ x = f y
    have hR : Equivalence R :=
      { refl := fun x ↦ Or.inl rfl
        symm := fun {x y} h ↦ h.elim (fun e ↦ Or.inl e.symm) fun e ↦
          Or.inr (by rw [e, hf_inv y])
        trans := fun {x y z} hxy hyz ↦ by
          rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl (hf_inv z) }
    let sset : Setoid S := ⟨R, hR⟩
    let Q := Quotient sset
    have hbij : Q × Bool ≃ S :=
      { toFun := fun ⟨q, b⟩ ↦ if b then Quotient.out q else f (Quotient.out q)
        invFun := fun x ↦
          (Quotient.mk sset x, decide (x = Quotient.out (Quotient.mk sset x)))
        left_inv := fun ⟨q, b⟩ ↦ by
          rcases b with _ | _
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmk : Quotient.mk sset (f (Quotient.out q)) = q := by
              rw [Quotient.eq_iff_equiv.mpr (Or.inr rfl)]
              exact Quotient.out_eq q
            refine Prod.ext hmk ?_
            rw [hmk]
            simp only [decide_eq_false_iff_not]
            exact hf_ne (Quotient.out q)
          · simp only [↓reduceIte]
            have hmk : Quotient.mk sset (Quotient.out q) = q := Quotient.out_eq q
            refine Prod.ext hmk ?_
            rw [hmk]
            simp
        right_inv := fun x ↦ by
          by_cases hx : x = Quotient.out (Quotient.mk sset x)
          · simp only [decide_eq_true hx, ↓reduceIte]
            exact hx.symm
          · have hrel : R x (Quotient.out (Quotient.mk sset x)) :=
              Quotient.exact (Quotient.out_eq (Quotient.mk sset x)).symm
            rcases hrel with h1 | h2
            · exact False.elim (hx h1)
            · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
              exact h2.symm }
    rw [← Nat.card_congr hbij, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
    exact dvd_mul_left 2 _
  rw [natCard_LS_eq_mul_normal (by omega)]
  rcases h2dvd with ⟨c, hc⟩
  exact ⟨c, by rw [hc]; ring⟩

/-- If rows `i` and `i + 1` of `horizDiff L` are equal, then row `i` of `vertDiff L` is constant.
-/
theorem vertDiff_row_const_of_horizDiff_eq {n : ℕ} (L : LatinSquare (Fin n)) (i : Fin (n - 1))
    (h : horizDiff L.toFun ⟨i.val, by omega⟩ = horizDiff L.toFun ⟨i.val + 1, by omega⟩) :
    ∀ j : Fin n, vertDiff L.toFun i j = vertDiff L.toFun i ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := by
  intro j
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => rfl
  | succ k ih =>
    have hk : k < n - 1 := by omega
    have hcomp := horizDiff_vertDiff_compatible L.toFun i ⟨k, hk⟩
    dsimp only at hcomp
    have hrowk := congrFun h ⟨k, hk⟩
    rw [hrowk, finAddMod_comm n (vertDiff L.toFun i ⟨k, by omega⟩) _] at hcomp
    have heq : vertDiff L.toFun i ⟨k + 1, hjv⟩ = vertDiff L.toFun i ⟨k, by omega⟩ :=
      finAddMod_left_cancel hcomp
    exact heq.trans (ih (by omega))

/-- If columns `j` and `j + 1` of `vertDiff L` are equal, then column `j` of `horizDiff L` is
constant. -/
theorem horizDiff_col_const_of_vertDiff_eq {n : ℕ} (L : LatinSquare (Fin n)) (j : Fin (n - 1))
    (h : ∀ i : Fin (n - 1), vertDiff L.toFun i ⟨j.val, by omega⟩ =
      vertDiff L.toFun i ⟨j.val + 1, by omega⟩) :
    ∀ i : Fin n, horizDiff L.toFun i j =
      horizDiff L.toFun ⟨0, Nat.zero_lt_of_lt i.isLt⟩ j := by
  intro i
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero => rfl
  | succ k ih =>
    have hk : k < n - 1 := by omega
    have hcomp := horizDiff_vertDiff_compatible L.toFun ⟨k, hk⟩ j
    dsimp only at hcomp
    rw [h ⟨k, hk⟩, finAddMod_comm n (vertDiff L.toFun ⟨k, hk⟩ ⟨j.val + 1, by omega⟩)] at hcomp
    have heq : horizDiff L.toFun ⟨k + 1, hiv⟩ j = horizDiff L.toFun ⟨k, by omega⟩ j :=
      (finAddMod_right_cancel hcomp).symm
    exact heq.trans (ih (by omega))

/-- `IsRowProduct L` (all rows of `horizDiff L` equal) holds iff every column of `vertDiff L`
equals the first column. -/
theorem isRowProduct_iff_vertDiff_col_eq {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    IsRowProduct L ↔
      ∀ (i : Fin (n - 1)) (j : Fin n), vertDiff L.toFun i j = vertDiff L.toFun i ⟨0, hn⟩ := by
  constructor
  · intro hL i j
    have h0 := hL ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
    exact vertDiff_row_const_of_horizDiff_eq L i h0 j
  · intro hV i₁ i₂
    ext j
    have hcol : ∀ k : Fin n, horizDiff L.toFun k j = horizDiff L.toFun ⟨0, hn⟩ j := by
      have hadj : ∀ (j₀ : Fin (n - 1)) (k : Fin (n - 1)),
          vertDiff L.toFun k ⟨j₀.val, by omega⟩ = vertDiff L.toFun k ⟨j₀.val + 1, by omega⟩ :=
        fun j₀ k ↦ (hV k ⟨j₀.val, by omega⟩).trans (hV k ⟨j₀.val + 1, by omega⟩).symm
      exact horizDiff_col_const_of_vertDiff_eq L j (hadj j)
    rw [hcol i₁, hcol i₂]

/-- If `L` is circulant, then `horizDiff L` satisfies the non-wrapping diagonal shift identity
`H (i + 1) (j + 1) = H i j` for all `i < n - 1` and `j < n - 2`. -/
theorem horizDiff_circulant {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsCirculant L)
    (i : Fin (n - 1)) (j : Fin (n - 2)) :
    horizDiff L.toFun ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      horizDiff L.toFun ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
  have hj1 : j.val + 1 < n := by omega
  have hj2 : j.val + 2 < n := by omega
  have h1 : L ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      L ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt hj1] using hL i ⟨j.val, by omega⟩
  have h2 : L ⟨i.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩ =
      L ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
    simpa [show j.val + 1 + 1 = j.val + 2 by omega, Nat.mod_eq_of_lt hj2] using
      hL i ⟨j.val + 1, by omega⟩
  simp only [horizDiff_apply]
  rw [h1, h2]

/-- If `L` is circulant, then `vertDiff L` is circulant (each row `i + 1` is row `i` shifted
right cyclically by `1`). -/
theorem vertDiff_circulant {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsCirculant L)
    (i : Fin (n - 2)) (j : Fin n) :
    vertDiff L.toFun ⟨i.val + 1, by omega⟩
        ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ =
      vertDiff L.toFun ⟨i.val, by omega⟩ j := by
  have h1 := hL ⟨i.val, by omega⟩ j
  have h2 := hL ⟨i.val + 1, by omega⟩ j
  simp only [vertDiff_apply]
  rw [h1, h2]

/-- If `L` is back-circulant, then `horizDiff L` satisfies the non-wrapping anti-diagonal shift
identity `H (i + 1) j = H i (j + 1)` for all `i < n - 1` and `j < n - 2`. -/
theorem horizDiff_backCirculant {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsBackCirculant L)
    (i : Fin (n - 1)) (j : Fin (n - 2)) :
    horizDiff L.toFun ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ =
      horizDiff L.toFun ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  have hj1 : j.val + 1 < n := by omega
  have hj2 : j.val + 2 < n := by omega
  have h1 : L ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ =
      L ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt hj1] using hL i ⟨j.val, by omega⟩
  have h2 : L ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      L ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ := by
    simpa [show j.val + 1 + 1 = j.val + 2 by omega, Nat.mod_eq_of_lt hj2] using
      hL i ⟨j.val + 1, by omega⟩
  simp only [horizDiff_apply]
  rw [h1, h2]

/-- If `L` is back-circulant, then `vertDiff L` is back-circulant (each row `i + 1` is row `i`
shifted left cyclically by `1`). -/
theorem vertDiff_backCirculant {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsBackCirculant L)
    (i : Fin (n - 2)) (j : Fin n) :
    vertDiff L.toFun ⟨i.val + 1, by omega⟩ j =
      vertDiff L.toFun ⟨i.val, by omega⟩
        ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := by
  have h1 := hL ⟨i.val, by omega⟩ j
  have h2 := hL ⟨i.val + 1, by omega⟩ j
  simp only [vertDiff_apply]
  rw [h1, h2]

/-- Sharp difference-matrix characterization of circulant Latin squares (`n ≥ 2`), repairing the
incomplete converse in the proof of Lemma 2.11 (`main.tex:480`): `L` is circulant iff
`h_{0, 0} + v_{0, 1} ≡ 0 (mod n)`, `horizDiff L` satisfies the diagonal shift identity, and
`vertDiff L` is cyclically shifted right by `1`. -/
theorem isCirculant_iff_horizDiff_vertDiff {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n)) :
    IsCirculant L ↔
      finAddMod n (horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩)
        (vertDiff L.toFun ⟨0, by omega⟩ ⟨1, by omega⟩) = ⟨0, by omega⟩ ∧
      (∀ (i : Fin (n - 1)) (j : Fin (n - 2)),
        horizDiff L.toFun ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
          horizDiff L.toFun ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) ∧
      (∀ (i : Fin (n - 2)) (j : Fin n),
        vertDiff L.toFun ⟨i.val + 1, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
          vertDiff L.toFun ⟨i.val, by omega⟩ j) := by
  constructor
  · intro hL
    refine ⟨?_, horizDiff_circulant hL, vertDiff_circulant hL⟩
    have h11 : L ⟨1, by omega⟩ ⟨1, by omega⟩ = L ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hL ⟨0, by omega⟩ ⟨0, by omega⟩
    have hsum := finSubMod_trans_add' (L ⟨0, by omega⟩ ⟨0, by omega⟩)
      (L ⟨0, by omega⟩ ⟨1, by omega⟩) (L ⟨1, by omega⟩ ⟨1, by omega⟩)
    simp only [horizDiff_apply, vertDiff_apply]
    rw [← hsum, h11]
    ext; exact finSubMod_self _
  · rintro ⟨h00, hH, hV⟩
    have h11 : L ⟨1, by omega⟩ ⟨1, by omega⟩ = L ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      have hsum := finSubMod_trans_add' (L ⟨0, by omega⟩ ⟨0, by omega⟩)
        (L ⟨0, by omega⟩ ⟨1, by omega⟩) (L ⟨1, by omega⟩ ⟨1, by omega⟩)
      simp only [horizDiff_apply, vertDiff_apply] at h00
      rw [← hsum] at h00
      rw [← finSubMod_val_eq_zero_iff n]
      exact congrArg Fin.val h00
    have hrow1_lt : ∀ (k : ℕ) (hk : k < n - 1),
        L ⟨1, by omega⟩ ⟨k + 1, by omega⟩ = L ⟨0, by omega⟩ ⟨k, by omega⟩ := by
      intro k hk
      induction k with
      | zero => exact h11
      | succ t ih =>
        have hstep := hH ⟨0, by omega⟩ ⟨t, by omega⟩
        simp only [horizDiff_apply] at hstep
        rw [ih (by omega)] at hstep
        have hadd := congrArg (fun x ↦ finAddMod n x (L ⟨0, by omega⟩ ⟨t, by omega⟩)) hstep
        simpa [finAddMod_finSubMod_cancel] using hadd
    have hrow1_zero : L ⟨1, by omega⟩ ⟨0, by omega⟩ = L ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
      obtain ⟨t, ht⟩ := (L.row_bijective ⟨0, by omega⟩).surjective (L ⟨1, by omega⟩ ⟨0, by omega⟩)
      by_cases ht_lt : t.val < n - 1
      · have hdup := ht.symm.trans (hrow1_lt t.val ht_lt).symm
        have hinj := congrArg Fin.val ((L.row_bijective ⟨1, by omega⟩).injective hdup)
        dsimp only at hinj
        omega
      · have hteq : t = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
        rw [← ht, hteq]
    have hrow1 : ∀ j : Fin n,
        L ⟨1, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = L ⟨0, by omega⟩ j := by
      intro j
      by_cases hj : j.val < n - 1
      · simpa [Nat.mod_eq_of_lt (by omega : j.val + 1 < n), Fin.eta] using hrow1_lt j.val hj
      · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        rw [hjeq]
        simpa [show n - 1 + 1 = n by omega, Nat.mod_self] using hrow1_zero
    have hrows : ∀ (iv : ℕ) (hiv : iv < n - 1) (j : Fin n),
        L ⟨iv + 1, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
          L ⟨iv, by omega⟩ j := by
      intro iv hiv
      induction iv with
      | zero => exact hrow1
      | succ k ih =>
        intro j
        have hstep := hV ⟨k, by omega⟩ j
        simp only [vertDiff_apply] at hstep
        rw [ih (by omega) j] at hstep
        have hadd := congrArg (fun x ↦ finAddMod n x (L ⟨k, by omega⟩ j)) hstep
        simpa [finAddMod_finSubMod_cancel] using hadd
    intro i j
    exact hrows i.val i.isLt j

/-- Sharp difference-matrix characterization of back-circulant Latin squares (`n ≥ 2`), repairing
the incomplete converse in the proof of Lemma 2.11 (`main.tex:480`): `L` is back-circulant iff
`v_{0, 0} = h_{0, 0}`, `horizDiff L` satisfies the anti-diagonal shift identity, and
`vertDiff L` is cyclically shifted left by `1`. -/
theorem isBackCirculant_iff_horizDiff_vertDiff {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n)) :
    IsBackCirculant L ↔
      vertDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩ =
        horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      (∀ (i : Fin (n - 1)) (j : Fin (n - 2)),
        horizDiff L.toFun ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ =
          horizDiff L.toFun ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩) ∧
      (∀ (i : Fin (n - 2)) (j : Fin n),
        vertDiff L.toFun ⟨i.val + 1, by omega⟩ j =
          vertDiff L.toFun ⟨i.val, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  constructor
  · intro hL
    refine ⟨?_, horizDiff_backCirculant hL, vertDiff_backCirculant hL⟩
    have h10 : L ⟨1, by omega⟩ ⟨0, by omega⟩ = L ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hL ⟨0, by omega⟩ ⟨0, by omega⟩
    simp only [vertDiff_apply, horizDiff_apply, h10]
  · rintro ⟨h00, hH, hV⟩
    have h10 : L ⟨1, by omega⟩ ⟨0, by omega⟩ = L ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp only [vertDiff_apply, horizDiff_apply] at h00
      have hadd := congrArg (fun x ↦ finAddMod n x (L ⟨0, by omega⟩ ⟨0, by omega⟩)) h00
      simpa [finAddMod_finSubMod_cancel] using hadd
    have hrow1_lt : ∀ (k : ℕ) (hk : k < n - 1),
        L ⟨1, by omega⟩ ⟨k, by omega⟩ = L ⟨0, by omega⟩ ⟨k + 1, by omega⟩ := by
      intro k hk
      induction k with
      | zero => exact h10
      | succ t ih =>
        have hstep := hH ⟨0, by omega⟩ ⟨t, by omega⟩
        simp only [horizDiff_apply] at hstep
        rw [ih (by omega)] at hstep
        have hadd := congrArg (fun x ↦ finAddMod n x (L ⟨0, by omega⟩ ⟨t + 1, by omega⟩)) hstep
        simpa [finAddMod_finSubMod_cancel] using hadd
    have hrow1_last : L ⟨1, by omega⟩ ⟨n - 1, by omega⟩ = L ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      obtain ⟨t, ht⟩ := (L.row_bijective ⟨0, by omega⟩).surjective
        (L ⟨1, by omega⟩ ⟨n - 1, by omega⟩)
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [← ht, hteq]
      · have hpred := hrow1_lt (t.val - 1) (by omega)
        have hteq : (⟨t.val - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        rw [hteq] at hpred
        have hdup := ht.symm.trans hpred.symm
        have hinj := congrArg Fin.val ((L.row_bijective ⟨1, by omega⟩).injective hdup)
        dsimp only at hinj
        omega
    have hrow1 : ∀ j : Fin n,
        L ⟨1, by omega⟩ j = L ⟨0, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro j
      by_cases hj : j.val < n - 1
      · simpa [Nat.mod_eq_of_lt (by omega : j.val + 1 < n), Fin.eta] using hrow1_lt j.val hj
      · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        rw [hjeq]
        simpa [show n - 1 + 1 = n by omega, Nat.mod_self] using hrow1_last
    have hrows : ∀ (iv : ℕ) (hiv : iv < n - 1) (j : Fin n),
        L ⟨iv + 1, by omega⟩ j =
          L ⟨iv, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro iv hiv
      induction iv with
      | zero => exact hrow1
      | succ k ih =>
        intro j
        have hstep := hV ⟨k, by omega⟩ j
        simp only [vertDiff_apply] at hstep
        rw [← ih (by omega) j] at hstep
        have hadd := congrArg (fun x ↦ finAddMod n x (L ⟨k + 1, by omega⟩ j)) hstep
        simpa [finAddMod_finSubMod_cancel] using hadd
    intro i j
    exact hrows i.val i.isLt j

/-- Counterexample refuting the literal cyclic row-shift of `H` in Lemma 2.11 Sentence 1
(`main.tex:477`): for `r = ![0, 2, 4, 1, 5, 3]` (Figure 5 left, `main.tex:315`),
`circulantOfRow r hr ∈ MiD 6` satisfies `horizDiff_circulant` yet fails cyclic row-shift across the
column wrap `4 → 0` (`horizDiff L 1 0 = 3 ≠ 4 = horizDiff L 0 4`), and analogously
`backCirculantOfRow r hr ∈ MiD 6` fails left cyclic wrap (`horizDiff L' 1 4 ≠ horizDiff L' 0 0`).
-/
theorem lemma_circulant_horizDiff_wrap_counterexample :
    (∃ L : LatinSquare (Fin 6),
      IsCirculant L ∧ L ∈ MiD 6 ∧
      horizDiff L.toFun ⟨1, by omega⟩ ⟨0, by omega⟩ ≠
        horizDiff L.toFun ⟨0, by omega⟩ ⟨4, by omega⟩) ∧
    (∃ L : LatinSquare (Fin 6),
      IsBackCirculant L ∧ L ∈ MiD 6 ∧
      horizDiff L.toFun ⟨1, by omega⟩ ⟨4, by omega⟩ ≠
        horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  let r : Fin 6 → Fin 6 := ![0, 2, 4, 1, 5, 3]
  have hr_inj : ∀ a b : Fin 6, r a = r b → a = b := by decide
  have hr : IsLatinRow r := by
    rw [isLatinRow_iff, Fintype.bijective_iff_injective_and_card]
    exact ⟨hr_inj, rfl⟩
  have hcyc_row : ∀ j : Fin (6 - 1),
      2 ≤ cyclicDist 6 (r ⟨j.val, by omega⟩) (r ⟨j.val + 1, by omega⟩) := by decide
  have hcyc_wrap : 2 ≤ cyclicDist 6 (r ⟨6 - 1, by omega⟩) (r ⟨0, by omega⟩) := by decide
  have hcyc : IsCyclicRow r 2 := ⟨hr, hcyc_row, fun _ ↦ hcyc_wrap⟩
  constructor
  · refine ⟨circulantOfRow r hr, isCirculant_circulantOfRow r hr, ?_, ?_⟩
    · rw [mem_MiD_iff]
      have hge := (circulantOfRow_innerDist_ge_iff (by omega) r hr).mpr hcyc
      have hle := innerDist_le_max (by omega : 3 ≤ 6) (circulantOfRow r hr)
      omega
    · simp only [horizDiff_apply, circulantOfRow_apply, r]
      decide
  · refine ⟨backCirculantOfRow r hr, isBackCirculant_backCirculantOfRow r hr, ?_, ?_⟩
    · rw [mem_MiD_iff]
      have hge := (backCirculantOfRow_innerDist_ge_iff (by omega) r hr).mpr hcyc
      have hle := innerDist_le_max (by omega : 3 ≤ 6) (backCirculantOfRow r hr)
      omega
    · simp only [horizDiff_apply, backCirculantOfRow_apply, r]
      decide

/-- A Latin square `L` of order `n ≥ 2` is both circulant and a row product iff `horizDiff L` and
`vertDiff L` are constant with `ch + cv ≡ 0 (mod n)`. -/
theorem isCirculant_isRowProduct_iff {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n)) :
    (IsCirculant L ∧ IsRowProduct L) ↔
      ∃ ch cv : Fin n,
        finAddMod n ch cv = ⟨0, by omega⟩ ∧
        (∀ i j, horizDiff L.toFun i j = ch) ∧
        (∀ i j, vertDiff L.toFun i j = cv) := by
  constructor
  · rintro ⟨hcirc, hprod⟩
    have hV_const_row : ∀ i j, vertDiff L.toFun i j = vertDiff L.toFun i ⟨0, by omega⟩ :=
      (isRowProduct_iff_vertDiff_col_eq (by omega) L).mp hprod
    set ch := horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩
    set cv := vertDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩
    have hch_cv : finAddMod n ch cv = ⟨0, by omega⟩ := by
      have h1 : L ⟨1, by omega⟩ ⟨1, by omega⟩ = L ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hcirc ⟨0, by omega⟩ ⟨0, by omega⟩
      have h00 : finSubMod n (L ⟨1, by omega⟩ ⟨1, by omega⟩) (L ⟨0, by omega⟩ ⟨0, by omega⟩) =
          ⟨0, by omega⟩ := by
        rw [h1]; ext; exact finSubMod_self _
      have hsum := finSubMod_trans_add' (L ⟨0, by omega⟩ ⟨0, by omega⟩)
        (L ⟨0, by omega⟩ ⟨1, by omega⟩) (L ⟨1, by omega⟩ ⟨1, by omega⟩)
      have hv01 : vertDiff L.toFun ⟨0, by omega⟩ ⟨1, by omega⟩ = cv :=
        hV_const_row ⟨0, by omega⟩ ⟨1, by omega⟩
      have hsum' : finAddMod n ch cv =
          finSubMod n (L ⟨1, by omega⟩ ⟨1, by omega⟩) (L ⟨0, by omega⟩ ⟨0, by omega⟩) := by
        calc finAddMod n ch cv
          _ = finAddMod n (finSubMod n (L ⟨0, by omega⟩ ⟨1, by omega⟩)
                (L ⟨0, by omega⟩ ⟨0, by omega⟩))
              (finSubMod n (L ⟨1, by omega⟩ ⟨1, by omega⟩) (L ⟨0, by omega⟩ ⟨1, by omega⟩)) := by
            rw [← hv01]; rfl
          _ = finSubMod n (L ⟨1, by omega⟩ ⟨1, by omega⟩) (L ⟨0, by omega⟩ ⟨0, by omega⟩) :=
            hsum.symm
      exact hsum'.trans h00
    have hH_const : ∀ i j, horizDiff L.toFun i j = ch := by
      intro i j
      rw [hprod i ⟨0, by omega⟩]
      rcases j with ⟨jv, hjv⟩
      induction jv with
      | zero => rfl
      | succ k ih =>
        have hk : k < n - 1 := by omega
        have h1 : L ⟨1, by omega⟩ ⟨k + 1, by omega⟩ = L ⟨0, by omega⟩ ⟨k, by omega⟩ := by
          simpa [Nat.mod_eq_of_lt (by omega : k + 1 < n)] using hcirc ⟨0, by omega⟩ ⟨k, by omega⟩
        have h2 : L ⟨1, by omega⟩ ⟨k + 2, by omega⟩ = L ⟨0, by omega⟩ ⟨k + 1, by omega⟩ := by
          simpa [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < n)] using
            hcirc ⟨0, by omega⟩ ⟨k + 1, by omega⟩
        have heq : horizDiff L.toFun ⟨1, by omega⟩ ⟨k + 1, hjv⟩ =
            horizDiff L.toFun ⟨0, by omega⟩ ⟨k, hk⟩ := by
          simp only [horizDiff_apply]
          rw [h1, h2]
        rw [hprod ⟨1, by omega⟩ ⟨0, by omega⟩] at heq
        exact heq.trans (ih hk)
    have hV_const : ∀ i j, vertDiff L.toFun i j = cv := by
      intro i j
      rw [hV_const_row i j]
      rcases i with ⟨iv, hiv⟩
      induction iv with
      | zero => rfl
      | succ k ih =>
        have hk : k < n - 1 := by omega
        have h1 : L ⟨k + 1, by omega⟩ ⟨1, by omega⟩ = L ⟨k, by omega⟩ ⟨0, by omega⟩ := by
          simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hcirc ⟨k, hk⟩ ⟨0, by omega⟩
        have h2 : L ⟨k + 2, by omega⟩ ⟨1, by omega⟩ = L ⟨k + 1, by omega⟩ ⟨0, by omega⟩ := by
          simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hcirc ⟨k + 1, hiv⟩ ⟨0, by omega⟩
        have heq : vertDiff L.toFun ⟨k + 1, hiv⟩ ⟨1, by omega⟩ =
            vertDiff L.toFun ⟨k, hk⟩ ⟨0, by omega⟩ := by
          simp only [vertDiff_apply]
          rw [h1, h2]
        rw [hV_const_row ⟨k + 1, hiv⟩ ⟨1, by omega⟩] at heq
        exact heq.trans (ih hk)
    exact ⟨ch, cv, hch_cv, hH_const, hV_const⟩
  · rintro ⟨ch, cv, hzero, hH, hV⟩
    refine ⟨?_, fun i₁ i₂ ↦ ?_⟩
    · have hrow_diff : ∀ (i₀ : Fin n) (t : ℕ) (ht : t < n),
          L i₀ ⟨t, ht⟩ = finAddMod n (L i₀ ⟨0, by omega⟩)
            ⟨(ch.val * t) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro i₀ t ht
        induction t with
        | zero => simp
        | succ m ihm =>
          have hm_diff := hH i₀ ⟨m, by omega⟩
          simp only [horizDiff_apply] at hm_diff
          have hstep := congrArg (fun x ↦ finAddMod n x (L i₀ ⟨m, by omega⟩)) hm_diff
          rw [finAddMod_finSubMod_cancel] at hstep
          rw [hstep, ihm (by omega)]
          ext
          simp only [finAddMod_val]
          rw [Nat.add_mod_mod, Nat.add_comm ch.val, Nat.add_assoc,
            Nat.add_mod (L i₀ ⟨0, by omega⟩).val, Nat.add_mod (ch.val * m % n), Nat.mod_mod,
            ← Nat.add_mod (ch.val * m), ← Nat.add_mod, Nat.mul_add, Nat.mul_one, Nat.add_mod_mod]
      have hcol_diff : ∀ (k : ℕ) (hk : k < n),
          L ⟨k, hk⟩ ⟨0, by omega⟩ = finAddMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩)
            ⟨(cv.val * k) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro k hk
        induction k with
        | zero => simp
        | succ m ihm =>
          have hm_diff := hV ⟨m, by omega⟩ ⟨0, by omega⟩
          simp only [vertDiff_apply] at hm_diff
          have hstep := congrArg (fun x ↦ finAddMod n x (L ⟨m, by omega⟩ ⟨0, by omega⟩)) hm_diff
          rw [finAddMod_finSubMod_cancel] at hstep
          rw [hstep, ihm (by omega)]
          ext
          simp only [finAddMod_val]
          rw [Nat.add_mod_mod, Nat.add_comm cv.val, Nat.add_assoc,
            Nat.add_mod (L ⟨0, by omega⟩ ⟨0, by omega⟩).val, Nat.add_mod (cv.val * m % n),
            Nat.mod_mod, ← Nat.add_mod (cv.val * m), ← Nat.add_mod, Nat.mul_add, Nat.mul_one,
            Nat.add_mod_mod]
      have hL_eq : ∀ a b : Fin n,
          L a b = finAddMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩)
            ⟨(cv.val * a.val + ch.val * b.val) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro a b
        rw [hrow_diff a b.val b.isLt, hcol_diff a.val a.isLt, finAddMod_assoc]
        congr 1
        ext
        simp only [finAddMod_val]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
      have hcv_neg : cv = finNegMod n ch := by
        apply finAddMod_left_cancel (c := ch)
        rw [hzero, ← finSubMod_eq_finAddMod_finNegMod]
        ext; exact (finSubMod_self ch).symm
      intro i j
      rw [hL_eq ⟨i.val + 1, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩,
        hL_eq ⟨i.val, by omega⟩ j]
      congr 1
      ext
      simp only [hcv_neg, finNegMod_val]
      have hch_lt := ch.isLt
      by_cases hch0 : ch.val = 0
      · simp [hch0]
      · have h1 : (n - ch.val) % n = n - ch.val := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have hstep1 : ((n - ch.val) * (i.val + 1) + ch.val * ((j.val + 1) % n)) % n =
            ((n - ch.val) * (i.val + 1) + ch.val * (j.val + 1)) % n := by
          rw [Nat.add_mod _ (ch.val * ((j.val + 1) % n)), Nat.mul_mod ch.val, Nat.mod_mod,
            ← Nat.mul_mod ch.val (j.val + 1), ← Nat.add_mod]
        rw [hstep1]
        have hd1 : (n - ch.val) * i.val = n * i.val - ch.val * i.val :=
          Nat.mul_sub_right_distrib n ch.val i.val
        have hd2 : (n - ch.val) * (i.val + 1) = n * (i.val + 1) - ch.val * (i.val + 1) :=
          Nat.mul_sub_right_distrib n ch.val (i.val + 1)
        have hle1 : ch.val * i.val ≤ n * i.val := Nat.mul_le_mul_right i.val hch_lt.le
        have hle2 : ch.val * (i.val + 1) ≤ n * (i.val + 1) :=
          Nat.mul_le_mul_right (i.val + 1) hch_lt.le
        have hsum_eq : (n - ch.val) * i.val + ch.val * j.val + n * (i.val + 1) =
            ((n - ch.val) * (i.val + 1) + ch.val * (j.val + 1)) + n * i.val := by
          rw [hd1, hd2]
          simp only [Nat.mul_add, Nat.mul_one] at hle2 ⊢
          omega
        have hmod1 := congrArg (· % n) hsum_eq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod1
        exact hmod1.symm
    · ext j; rw [hH i₁ j, hH i₂ j]

/-- A Latin square `L` of order `n ≥ 2` is both back-circulant and a row product iff `horizDiff L`
and `vertDiff L` are constant and equal. -/
theorem isBackCirculant_isRowProduct_iff {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n)) :
    (IsBackCirculant L ∧ IsRowProduct L) ↔
      ∃ c : Fin n,
        (∀ i j, horizDiff L.toFun i j = c) ∧
        (∀ i j, vertDiff L.toFun i j = c) := by
  constructor
  · rintro ⟨hbc, hprod⟩
    have hV_const_row : ∀ i j, vertDiff L.toFun i j = vertDiff L.toFun i ⟨0, by omega⟩ :=
      (isRowProduct_iff_vertDiff_col_eq (by omega) L).mp hprod
    set c := horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩
    have hv00 : vertDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩ = c := by
      have h1 : L ⟨1, by omega⟩ ⟨0, by omega⟩ = L ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hbc ⟨0, by omega⟩ ⟨0, by omega⟩
      simp only [c, vertDiff_apply, horizDiff_apply, h1]
    have hv_row0 : ∀ j : Fin n, vertDiff L.toFun ⟨0, by omega⟩ j = c := fun j ↦ by
      rw [hV_const_row ⟨0, by omega⟩ j, hv00]
    have hH_const : ∀ i j, horizDiff L.toFun i j = c := by
      intro i j
      rw [hprod i ⟨0, by omega⟩]
      rcases j with ⟨jv, hjv⟩
      induction jv with
      | zero => rfl
      | succ k ih =>
        have hk : k < n - 1 := by omega
        have hlt : k + 2 < n := by omega
        have h1 : L ⟨1, by omega⟩ ⟨k, by omega⟩ = L ⟨0, by omega⟩ ⟨k + 1, by omega⟩ := by
          simpa [Nat.mod_eq_of_lt (by omega : k + 1 < n)] using hbc ⟨0, by omega⟩ ⟨k, by omega⟩
        have h2 : L ⟨1, by omega⟩ ⟨k + 1, by omega⟩ = L ⟨0, by omega⟩ ⟨k + 2, hlt⟩ := by
          simpa [show k + 1 + 1 = k + 2 by omega, Nat.mod_eq_of_lt hlt] using
            hbc ⟨0, by omega⟩ ⟨k + 1, by omega⟩
        have heq : horizDiff L.toFun ⟨1, by omega⟩ ⟨k, hk⟩ =
            horizDiff L.toFun ⟨0, by omega⟩ ⟨k + 1, hjv⟩ := by
          simp only [horizDiff_apply]
          rw [h1, h2]
        rw [hprod ⟨1, by omega⟩ ⟨0, by omega⟩] at heq
        exact heq.symm.trans (ih hk)
    have hV_const : ∀ i j, vertDiff L.toFun i j = c := by
      intro i j
      rw [hV_const_row i j]
      have h1 : L ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = L ⟨i.val, by omega⟩ ⟨1, by omega⟩ := by
        simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hbc i ⟨0, by omega⟩
      simp only [vertDiff_apply, h1]
      exact hH_const ⟨i.val, by omega⟩ ⟨0, by omega⟩
    exact ⟨c, hH_const, hV_const⟩
  · rintro ⟨c, hH, hV⟩
    refine ⟨?_, fun i₁ i₂ ↦ ?_⟩
    · have hrow_diff : ∀ (i₀ : Fin n) (t : ℕ) (ht : t < n),
          L i₀ ⟨t, ht⟩ = finAddMod n (L i₀ ⟨0, by omega⟩)
            ⟨(c.val * t) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro i₀ t ht
        induction t with
        | zero => simp
        | succ m ihm =>
          have hm_diff := hH i₀ ⟨m, by omega⟩
          simp only [horizDiff_apply] at hm_diff
          have hstep := congrArg (fun x ↦ finAddMod n x (L i₀ ⟨m, by omega⟩)) hm_diff
          rw [finAddMod_finSubMod_cancel] at hstep
          rw [hstep, ihm (by omega)]
          ext; simp only [finAddMod_val]
          rw [Nat.add_mod_mod, Nat.add_comm c.val, Nat.add_assoc,
            Nat.add_mod (L i₀ ⟨0, by omega⟩).val, Nat.add_mod (c.val * m % n), Nat.mod_mod,
            ← Nat.add_mod (c.val * m), ← Nat.add_mod, Nat.mul_add, Nat.mul_one, Nat.add_mod_mod]
      have hcol_diff : ∀ (k : ℕ) (hk : k < n),
          L ⟨k, hk⟩ ⟨0, by omega⟩ = finAddMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩)
            ⟨(c.val * k) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro k hk
        induction k with
        | zero => simp
        | succ m ihm =>
          have hm_diff := hV ⟨m, by omega⟩ ⟨0, by omega⟩
          simp only [vertDiff_apply] at hm_diff
          have hstep := congrArg (fun x ↦ finAddMod n x (L ⟨m, by omega⟩ ⟨0, by omega⟩)) hm_diff
          rw [finAddMod_finSubMod_cancel] at hstep
          rw [hstep, ihm (by omega)]
          ext; simp only [finAddMod_val]
          rw [Nat.add_mod_mod, Nat.add_comm c.val, Nat.add_assoc,
            Nat.add_mod (L ⟨0, by omega⟩ ⟨0, by omega⟩).val, Nat.add_mod (c.val * m % n),
            Nat.mod_mod, ← Nat.add_mod (c.val * m), ← Nat.add_mod, Nat.mul_add, Nat.mul_one,
            Nat.add_mod_mod]
      have hL_eq : ∀ a b : Fin n,
          L a b = finAddMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩)
            ⟨(c.val * (a.val + b.val)) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro a b
        rw [hrow_diff a b.val b.isLt, hcol_diff a.val a.isLt, finAddMod_assoc]
        congr 1
        ext; simp only [finAddMod_val]
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]
      intro i j
      rw [hL_eq ⟨i.val + 1, by omega⟩ j,
        hL_eq ⟨i.val, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩]
      congr 1
      ext
      simp only
      rw [Nat.mul_mod c.val (i.val + (j.val + 1) % n), Nat.add_mod i.val ((j.val + 1) % n),
        Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod,
        show i.val + 1 + j.val = i.val + (j.val + 1) by omega]
    · ext j; rw [hH i₁ j, hH i₂ j]

/-- Counterexample showing that a Latin square can have constant horizontal and vertical
difference matrices (and hence be a row product) without being circulant or back-circulant: at
`n = 5`, `L(i, j) = (i + 2j) mod 5` has constant horizontal difference `2` and constant vertical
difference `1`, yet is neither circulant nor back-circulant. -/
theorem lemma_circulant_rowProduct_counterexample :
    ∃ L : LatinSquare (Fin 5),
      (∀ i j, horizDiff L.toFun i j = (2 : Fin 5)) ∧
      (∀ i j, vertDiff L.toFun i j = (1 : Fin 5)) ∧
      IsRowProduct L ∧
      ¬ IsCirculant L ∧ ¬ IsBackCirculant L := by
  have hrow_inj : ∀ a < 5, ∀ b₁ < 5, ∀ b₂ < 5,
      (a + 2 * b₁) % 5 = (a + 2 * b₂) % 5 → b₁ = b₂ := by decide
  have hcol_inj : ∀ b < 5, ∀ a₁ < 5, ∀ a₂ < 5,
      (a₁ + 2 * b) % 5 = (a₂ + 2 * b) % 5 → a₁ = a₂ := by decide
  let L : LatinSquare (Fin 5) :=
    { toFun := fun i j ↦ ⟨(i.val + 2 * j.val) % 5, Nat.mod_lt _ (by omega)⟩
      row_bijective := fun i ↦ by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨fun a b hab ↦ Fin.ext (hrow_inj i.val i.isLt a.val a.isLt b.val b.isLt
          (congrArg Fin.val hab)), rfl⟩
      col_bijective := fun j ↦ by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨fun a b hab ↦ Fin.ext (hcol_inj j.val j.isLt a.val a.isLt b.val b.isLt
          (congrArg Fin.val hab)), rfl⟩ }
  have hH_nat : ∀ i < 5, ∀ j < 4, ((i + 2 * (j + 1)) % 5 + 5 - (i + 2 * j) % 5) % 5 = 2 := by
    decide
  have hV_nat : ∀ i < 4, ∀ j < 5, (((i + 1) + 2 * j) % 5 + 5 - (i + 2 * j) % 5) % 5 = 1 := by
    decide
  have hH : ∀ i j, horizDiff L.toFun i j = (2 : Fin 5) := fun i j ↦
    Fin.ext (hH_nat i.val i.isLt j.val j.isLt)
  have hV : ∀ i j, vertDiff L.toFun i j = (1 : Fin 5) := fun i j ↦
    Fin.ext (hV_nat i.val i.isLt j.val j.isLt)
  refine ⟨L, hH, hV, fun i₁ i₂ ↦ by ext j; rw [hH i₁ j, hH i₂ j], ?_, ?_⟩
  · intro hc
    have h := congrArg Fin.val (hc 0 0)
    dsimp only [L] at h
    revert h; decide
  · intro hbc
    have h := congrArg Fin.val (hbc 0 0)
    dsimp only [L] at h
    revert h; decide

end DifferenceMatrices

end Papers.arxiv_2112_13912
