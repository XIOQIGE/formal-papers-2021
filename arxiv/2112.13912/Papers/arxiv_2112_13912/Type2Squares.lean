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

public import Papers.arxiv_2112_13912.Type1Squares

import Mathlib.Tactic.Ring

/-!
# Classification of Maximum-Inner-Distance Squares Containing Row C or Type 2 Rows

Lean 4 formalization of Theorem 3.16 (Row C and non-cyclic Type 2 squares) and the structural
classification half of Theorem 3.17 from Section 3.4 of Omar Aceval Garcia, *On the Number of
Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `circulant_or_backCirculant_or_rowProduct_of_contains_rowC`: Theorem 3.16 (Part 1), showing any
  `L ∈ MiD (2 * m)` (`m ≥ 3`) containing `rowC (2 * m)` as an extended difference row is
  circulant, back-circulant, or a row product.
- `mem_MiD_even_classification`: structural half of Theorem 3.17, showing every `L ∈ MiD (2 * m)`
  (`m ≥ 3`) is circulant, back-circulant, or a row product.
- `isRowProduct_of_contains_noncyclic_type2`: Theorem 3.16 (Part 2), showing any
  `L ∈ MiD (2 * m)` (`m ≥ 3`) containing a non-cyclic Type 2 extended difference row is a row
  product.

## Source correspondence

- Section 3.4 (`main.tex`, lines 1053–1128):
  - Theorem 3.16 (`\label{row prod with type 2}`, lines 1053–1115):
    `circulant_or_backCirculant_or_rowProduct_of_contains_rowC`,
    `isRowProduct_of_contains_noncyclic_type2`.
  - Theorem 3.17 (`\label{main result}`, line 1118): `mem_MiD_even_classification`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Symmetry, Rotation, and Vertical Difference Helpers -/

section Helpers

private lemma extDiffRotate_add {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) (a b : ℕ) :
    extDiffRotate (extDiffRotate d a) b = extDiffRotate d (a + b) := by
  ext j
  simp only [extDiffRotate_apply]
  congr 1; ext; dsimp only
  have ha := Nat.mod_lt a hn
  have hb := Nat.mod_lt b hn
  have hj := j.isLt
  have h1 : (j.val + n - b % n) % n + n - a % n =
      (j.val + n - b % n) % n + (n - a % n) := by omega
  rw [h1, Nat.mod_add_mod]
  have hmod1 : (a % n + b % n) % n = (a + b) % n := (Nat.add_mod a b n).symm
  rcases lt_or_ge (a % n + b % n) n with hlt | hge
  · have hEq : a % n + b % n = (a + b) % n := by rw [← hmod1, Nat.mod_eq_of_lt hlt]
    have h3 : j.val + n - b % n + (n - a % n) = (j.val + n - (a + b) % n) + n := by
      have := Nat.mod_lt (a + b) hn; omega
    rw [h3, Nat.add_mod_right]
  · have hq1 : a % n + b % n = (a + b) % n + n := by
      have hm : (a % n + b % n) % n = (a % n + b % n) - n := by
        conv_lhs => rw [show a % n + b % n = (a % n + b % n - n) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [← hmod1, hm]; omega
    congr 1; omega

private lemma extDiffNeg_extDiffRotate {n : ℕ} (d : Fin n → ℤ) (k : ℕ) :
    extDiffNeg (extDiffRotate d k) = extDiffRotate (extDiffNeg d) k := rfl

private lemma extDiffRotate_mod {n : ℕ} (d : Fin n → ℤ) (k : ℕ) :
    extDiffRotate d (k % n) = extDiffRotate d k := by
  ext j; simp only [extDiffRotate_apply, Nat.mod_mod]

private lemma extDiffRotate_sub1_apply {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) (c : ℕ)
    (j : Fin n) :
    extDiffRotate d ((c + n - 1) % n) j =
      extDiffRotate d c ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ := by
  simp only [extDiffRotate_apply, Nat.mod_mod]
  congr 1; ext; dsimp only
  have hj := j.isLt
  have hc_lt : c % n < n := Nat.mod_lt c hn
  have h1 : (j.val + 1) % n + n - c % n = (j.val + 1) % n + (n - c % n) := by omega
  rw [h1, Nat.mod_add_mod]
  have hn1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
  have hc1 : (c + n - 1) % n = (c % n + (n - 1)) % n := by
    rw [show c + n - 1 = c + (n - 1) by omega, Nat.add_mod, hn1]
  rw [hc1]
  rcases Nat.eq_zero_or_pos (c % n) with hz | hpos
  · rw [hz, zero_add, hn1, Nat.sub_zero,
      show j.val + n - (n - 1) = j.val + 1 by omega,
      show j.val + 1 + n = (j.val + 1) + n by rfl, Nat.add_mod_right]
  · have hm : (c % n + (n - 1)) % n = c % n - 1 := by
      rw [show c % n + (n - 1) = (c % n - 1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    congr 1; omega

private lemma extDiffRev_extDiffNeg {n : ℕ} (d : Fin n → ℤ) :
    extDiffRev (extDiffNeg d) = extDiffNeg (extDiffRev d) := by
  ext j
  by_cases hj : j.val < n - 1
  · rw [extDiffRev_of_lt _ _ hj, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_of_lt _ _ hj]
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last hn, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_last hn]

private lemma extDiffNeg_extDiffRev_rowC {m : ℕ} (hm : 2 ≤ m) :
    extDiffNeg (extDiffRev (rowC (2 * m))) = rowC (2 * m) := by
  rw [extDiffRev_rowC hm, extDiffNeg_extDiffNeg]

private lemma extDiffNeg_extDiffRev_rowC_rot1 {m : ℕ} (hm : 3 ≤ m) :
    extDiffNeg (extDiffRev (extDiffRotate (rowC (2 * m)) 1)) =
      extDiffRotate (rowC (2 * m)) (2 * m - 1) := by
  ext j
  have hhalf : (2 * m : ℕ) / 2 = m := by omega
  by_cases hj : j.val < 2 * m - 1
  · rw [extDiffNeg_apply, extDiffRev_of_lt _ _ hj]
    simp only [extDiffRotate_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
      Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    have h2 : (⟨(j.val + 2 * m - (2 * m - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * m)) = ⟨j.val + 1, by omega⟩ := by
      ext; dsimp only
      rw [show j.val + 2 * m - (2 * m - 1) = j.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    by_cases hjm : j.val = 2 * m - 2
    · have h1 : (⟨(2 * m - 2 - j.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ := by
        ext; dsimp only
        rw [hjm, show 2 * m - 2 - (2 * m - 2) + 2 * m - 1 = 2 * m - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, rowC_apply, rowC_apply, hhalf]
      dsimp only
      split_ifs <;> omega
    · have h1 : (⟨(2 * m - 2 - j.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m)) = ⟨2 * m - 3 - j.val, by omega⟩ := by
        ext; dsimp only
        rw [show 2 * m - 2 - j.val + 2 * m - 1 = (2 * m - 3 - j.val) + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, rowC_apply, rowC_apply, hhalf]
      dsimp only
      split_ifs <;> omega
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffNeg_apply, extDiffRev_last (by omega)]
    simp only [extDiffRotate_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
      Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    have h1 : (⟨(2 * m - 1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨2 * m - 2, by omega⟩ := by
      ext; dsimp only
      rw [show 2 * m - 1 + 2 * m - 1 = (2 * m - 2) + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (⟨(2 * m - 1 + 2 * m - (2 * m - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * m)) = ⟨0, by omega⟩ := by
      ext; dsimp only; rw [show 2 * m - 1 + 2 * m - (2 * m - 1) = 2 * m by omega, Nat.mod_self]
    rw [h1, h2, rowC_apply, rowC_apply, hhalf]
    dsimp only
    split_ifs <;> omega

private lemma vertExtDiff_eq_of_witness {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    (δ : Fin (2 * m) → ℤ) (hbd : ∀ j, |δ j| ≤ 1)
    (hstep : ∀ j : Fin (2 * m - 1),
      δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ =
        extDiffRow (L ⟨i.val + 1, by omega⟩) ⟨j.val, by omega⟩ -
          extDiffRow (L ⟨i.val, by omega⟩) ⟨j.val, by omega⟩)
    {j₁ j₂ : Fin (2 * m)} (hdiff : |δ j₂ - δ j₁| = 2) :
    vertExtDiff L i = δ := by
  have hconst : ∀ (k : ℕ) (hk : k < 2 * m),
      vertExtDiff L i ⟨k, hk⟩ - δ ⟨k, hk⟩ =
        vertExtDiff L i ⟨0, by omega⟩ - δ ⟨0, by omega⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ t ih =>
      have hv := vertExtDiff_step hm hL i ⟨t, by omega⟩
      have hst := hstep ⟨t, by omega⟩
      dsimp only at hv hst
      have iht := ih (by omega)
      omega
  set c : ℤ := vertExtDiff L i ⟨0, by omega⟩ - δ ⟨0, by omega⟩
  have hshift : ∀ j : Fin (2 * m), vertExtDiff L i j = δ j + c := fun j ↦ by
    have hj := hconst j.val j.isLt; rw [Fin.eta] at hj; omega
  have hc : c = 0 := by
    have hδ1 := abs_le.mp (hbd j₁)
    have hδ2 := abs_le.mp (hbd j₂)
    have hv1 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i j₁)
    have hv2 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i j₂)
    rw [hshift j₁] at hv1; rw [hshift j₂] at hv2
    rcases eq_or_eq_neg_of_abs_eq hdiff with hpos | hneg <;> omega
  ext j; rw [hshift j, hc, add_zero]

private lemma vertExtDiff_distConjugate {m : ℕ} (L : LatinSquare (Fin (2 * m)))
    (i : Fin (2 * m - 1)) (j : Fin (2 * m)) :
    vertExtDiff (distConjugate (by have := i.isLt; omega) L) i j = - vertExtDiff L i j := by
  have hm : 0 < 2 * m := by have := i.isLt; omega
  rw [vertExtDiff_apply, vertExtDiff_apply, vertDiff_distConjugate, finNegMod_val]
  have hne : L ⟨i.val + 1, by omega⟩ j ≠ L ⟨i.val, by omega⟩ j := by
    intro heq
    have := congrArg Fin.val ((L.col_bijective j).injective heq)
    dsimp only at this; omega
  have hnz : (vertDiff L.toFun i j).val ≠ 0 := by
    rw [vertDiff_apply]; exact mt (finSubMod_val_eq_zero_iff (2 * m) _ _).mp hne
  have hlt := (vertDiff L.toFun i j).isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma vertExtDiff_flipRows {m : ℕ} (L : LatinSquare (Fin (2 * m)))
    (i : Fin (2 * m - 1)) (j : Fin (2 * m)) :
    vertExtDiff (flipRows L) i j =
      - vertExtDiff L ⟨2 * m - 2 - i.val, by omega⟩ j := by
  have hi := i.isLt
  rw [vertExtDiff_apply, vertExtDiff_apply, vertDiff_apply, vertDiff_apply,
    flipRows_apply, flipRows_apply]
  have h1 : (⟨2 * m - 1 - (i.val + 1), by omega⟩ : Fin (2 * m)) =
      ⟨2 * m - 2 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨2 * m - 1 - i.val, by omega⟩ : Fin (2 * m)) =
      ⟨(2 * m - 2 - i.val) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, h2, ← finNegMod_finSubMod, finNegMod_val]
  dsimp only
  have hne : L ⟨(2 * m - 2 - i.val) + 1, by omega⟩ j ≠
      L ⟨2 * m - 2 - i.val, by omega⟩ j := by
    intro heq
    have := congrArg Fin.val ((L.col_bijective j).injective heq)
    dsimp only at this; omega
  have hnz : (finSubMod (2 * m) (L ⟨(2 * m - 2 - i.val) + 1, by omega⟩ j)
      (L ⟨2 * m - 2 - i.val, by omega⟩ j)).val ≠ 0 :=
    mt (finSubMod_val_eq_zero_iff (2 * m) _ _).mp hne
  have hlt := (finSubMod (2 * m) (L ⟨(2 * m - 2 - i.val) + 1, by omega⟩ j)
    (L ⟨2 * m - 2 - i.val, by omega⟩ j)).isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma vertExtDiff_flipCols {m : ℕ} (L : LatinSquare (Fin (2 * m)))
    (i : Fin (2 * m - 1)) (j : Fin (2 * m)) :
    vertExtDiff (flipCols L) i j = vertExtDiff L i ⟨2 * m - 1 - j.val, by omega⟩ := by
  rw [vertExtDiff_apply, vertExtDiff_apply, vertDiff_apply, vertDiff_apply,
    flipCols_apply, flipCols_apply]

private lemma row_succ_eq_left_shift_of_vertExtDiff_eq {m : ℕ} (hm : 1 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (k : Fin (2 * m - 1))
    (hv : vertExtDiff L k = extDiffRow (L ⟨k.val, by omega⟩)) (j : Fin (2 * m)) :
    L ⟨k.val + 1, by omega⟩ j =
      L ⟨k.val, by omega⟩ ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
  have hjv := congrFun hv j
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  rw [vertExtDiff_apply, vertDiff_apply] at hjv
  have hsub : finSubMod (2 * m) (L ⟨k.val + 1, by omega⟩ j) (L ⟨k.val, by omega⟩ j) =
      finSubMod (2 * m)
        (L ⟨k.val, by omega⟩ ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩)
        (L ⟨k.val, by omega⟩ j) := by
    ext
    by_cases hj : j.val < 2 * m - 1
    · rw [extDiffRow_of_lt _ _ hj, diffRow_apply, hhalf] at hjv
      have heq1 : (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val, by dsimp; omega⟩ : Fin (2 * m)) = j :=
        Fin.ext rfl
      have heq2 : (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val + 1, by dsimp; omega⟩ : Fin (2 * m)) =
          ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)
      rw [heq1, heq2] at hjv; omega
    · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      have hjv' := congrFun hv ⟨2 * m - 1, by omega⟩
      rw [vertExtDiff_apply, vertDiff_apply, extDiffRow_last (by omega), hhalf] at hjv'
      have heq : (⟨0, by omega⟩ : Fin (2 * m)) =
          ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; have := j.isLt; rw [show j.val + 1 = 2 * m by omega, Nat.mod_self])
      have hL1 : L ⟨k.val + 1, by omega⟩ j = L ⟨k.val + 1, by omega⟩ ⟨2 * m - 1, by omega⟩ :=
        congrArg _ hjeq
      have hL0 : L ⟨k.val, by omega⟩ j = L ⟨k.val, by omega⟩ ⟨2 * m - 1, by omega⟩ :=
        congrArg _ hjeq
      rw [hL1, hL0, ← heq]
      omega
  have hadd := congrArg (fun x ↦ finAddMod (2 * m) x (L ⟨k.val, by omega⟩ j)) hsub
  simpa only [finAddMod_finSubMod_cancel] using hadd

private lemma vertExtDiff_eq_of_extDiffRotate_rowC_sub1 {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (k : Fin (2 * m - 1)) (c : ℕ)
    (hk0 : extDiffRow (L ⟨k.val, by omega⟩) = extDiffRotate (rowC (2 * m)) c)
    (hk1 : extDiffRow (L ⟨k.val + 1, by omega⟩) =
      extDiffRotate (rowC (2 * m)) ((c + 2 * m - 1) % (2 * m))) :
    vertExtDiff L k = extDiffRotate (rowC (2 * m)) c := by
  let δ := extDiffRotate (rowC (2 * m)) c
  refine vertExtDiff_eq_of_witness hm hL k δ (fun j ↦ ?_) (fun j ↦ ?_)
    (j₁ := ⟨c % (2 * m), Nat.mod_lt _ (by omega)⟩)
    (j₂ := ⟨(m + c) % (2 * m), Nat.mod_lt _ (by omega)⟩) ?_
  · dsimp only [δ]; rw [extDiffRotate_apply, rowC_apply]; split_ifs <;> norm_num
  · rw [hk0, hk1]
    have hs := extDiffRotate_sub1_apply (by omega : 0 < 2 * m) (rowC (2 * m)) c ⟨j.val, by omega⟩
    have hidx : (⟨((⟨j.val, by omega⟩ : Fin (2 * m)).val + 1) % (2 * m),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
    rw [hidx] at hs
    change δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ =
      extDiffRotate (rowC (2 * m)) ((c + 2 * m - 1) % (2 * m)) ⟨j.val, by omega⟩ -
        δ ⟨j.val, by omega⟩
    rw [hs]
  · dsimp only [δ]
    have h1 : δ ⟨c % (2 * m), Nat.mod_lt _ (by omega)⟩ = 1 := by
      dsimp only [δ]; rw [extDiffRotate_apply]
      have hidx : (⟨(c % (2 * m) + 2 * m - c % (2 * m)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m)) = ⟨0, by omega⟩ := by
        ext; dsimp; rw [show c % (2 * m) + 2 * m - c % (2 * m) = 2 * m by omega, Nat.mod_self]
      rw [hidx, rowC_apply]; simp [show (2 * m : ℕ) / 2 = m by omega, show 0 < m - 1 by omega]
    have h2 : δ ⟨(m + c) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -1 := by
      dsimp only [δ]; rw [extDiffRotate_apply]
      have hidx : (⟨((m + c) % (2 * m) + 2 * m - c % (2 * m)) % (2 * m),
          Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨m, by omega⟩ := by
        ext; dsimp
        have hc := Nat.mod_lt c (by omega : 0 < 2 * m)
        have hm_mod : m % (2 * m) = m := Nat.mod_eq_of_lt (by omega)
        have hm1 : (m + c) % (2 * m) = (m + c % (2 * m)) % (2 * m) := by
          rw [Nat.add_mod, hm_mod]
        rw [hm1]
        rcases lt_or_ge (c % (2 * m)) m with hlt | hge
        · have hmc : (m + c % (2 * m)) % (2 * m) = m + c % (2 * m) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmc, show m + c % (2 * m) + 2 * m - c % (2 * m) = m + 2 * m by omega,
            Nat.add_mod_right, hm_mod]
        · have hsub : (m + c % (2 * m)) % (2 * m) = m + c % (2 * m) - 2 * m := by
            conv_lhs => rw [show m + c % (2 * m) = (m + c % (2 * m) - 2 * m) + 2 * m by omega,
              Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub, show m + c % (2 * m) - 2 * m + 2 * m - c % (2 * m) = m by omega,
            Nat.mod_eq_of_lt (by omega)]
      rw [hidx, rowC_apply]
      simp [show (2 * m : ℕ) / 2 = m by omega, show ¬ (m < m - 1) by omega,
        show ¬ (m = m - 1) by omega, show m < 2 * m - 1 by omega]
    dsimp only [δ] at h1 h2; rw [h1, h2]; norm_num

end Helpers

/-! ### Part 1 of Theorem 3.16: Squares Containing `rowC` -/

section RowCSquares

private lemma rowC_rot_step_zero {m : ℕ} (hm : 3 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L) {k : ℕ} (hk : k + 2 < 2 * m)
    (hdk : extDiffRow (L ⟨k, by omega⟩) = extDiffRotate (rowC (2 * m)) 1)
    (hvk : vertExtDiff L ⟨k, by omega⟩ = extDiffRotate (rowC (2 * m)) 1)
    (hdk1 : extDiffRow (L ⟨k + 1, by omega⟩) = rowC (2 * m)) :
    extDiffRow (L ⟨k + 2, hk⟩) = extDiffRotate (rowC (2 * m)) (2 * m - 1) := by
  have hadj : AreNeighbors (rowC (2 * m)) (extDiffRow (L ⟨k + 2, hk⟩)) := by
    simpa [hdk1] using areNeighbors_row_succ (by omega) hL ⟨k + 1, by omega⟩
  have hne : rowC (2 * m) ≠ extDiffRow (L ⟨k + 2, hk⟩) := fun heq ↦
    hnrp ((isRowProduct_iff_exists_adj_extDiffRow_eq hm L hL).mpr
      ⟨⟨k + 1, by omega⟩, by simpa [hdk1] using heq⟩)
  rcases (areNeighbors_rowC_iff hm _).mp hadj with h | h | h
  · exact False.elim (hne h.symm)
  · exfalso
    have hconst : ∀ (t : ℕ) (ht : t < 2 * m),
        vertExtDiff L ⟨k, by omega⟩ ⟨t, ht⟩ + vertExtDiff L ⟨k + 1, by omega⟩ ⟨t, ht⟩ =
          vertExtDiff L ⟨k, by omega⟩ ⟨0, by omega⟩ +
            vertExtDiff L ⟨k + 1, by omega⟩ ⟨0, by omega⟩ := by
      intro t ht
      induction t with
      | zero => rfl
      | succ s ih =>
        have hv0 := vertExtDiff_step hm hL ⟨k, by omega⟩ ⟨s, by omega⟩
        have hv1 := vertExtDiff_step hm hL ⟨k + 1, by omega⟩ ⟨s, by omega⟩
        have heq0 : (⟨(⟨k, by omega⟩ : Fin (2 * m - 1)).val, by dsimp; omega⟩ :
            Fin (2 * m)) = ⟨k, by omega⟩ := rfl
        have heq1 : (⟨(⟨k, by omega⟩ : Fin (2 * m - 1)).val + 1, by dsimp; omega⟩ :
            Fin (2 * m)) = ⟨k + 1, by omega⟩ := rfl
        have heq1' : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val, by dsimp; omega⟩ :
            Fin (2 * m)) = ⟨k + 1, by omega⟩ := rfl
        have heq2 : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by dsimp; omega⟩ :
            Fin (2 * m)) = ⟨k + 2, hk⟩ := rfl
        rw [heq0, heq1, hdk, hdk1] at hv0
        rw [heq1', heq2, hdk1, h] at hv1
        have ihs := ih (by omega)
        dsimp only at hv0 hv1
        omega
    have h1 : vertExtDiff L ⟨k, by omega⟩ ⟨1, by omega⟩ = 1 := by
      rw [hvk, extDiffRotate_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
      have hidx : (⟨(1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show 1 + 2 * m - 1 = 2 * m by omega, Nat.mod_self])
      rw [hidx, rowC_apply]; simp [show (2 * m : ℕ) / 2 = m by omega, show 0 < m - 1 by omega]
    have hm1 : vertExtDiff L ⟨k, by omega⟩ ⟨m + 1, by omega⟩ = -1 := by
      rw [hvk, extDiffRotate_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
      have hidx : (⟨(m + 1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨m, by omega⟩ := Fin.ext (by
        dsimp; rw [show m + 1 + 2 * m - 1 = m + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      rw [hidx, rowC_apply]
      simp [show (2 * m : ℕ) / 2 = m by omega, show ¬ (m < m - 1) by omega,
        show ¬ (m = m - 1) by omega, show m < 2 * m - 1 by omega]
    have hc1 := hconst 1 (by omega)
    have hcm := hconst (m + 1) (by omega)
    have hb1 := abs_le.mp
      (vertExtDiff_abs_le_one (by omega) hL ⟨k + 1, by omega⟩ ⟨1, by omega⟩)
    have hbm := abs_le.mp
      (vertExtDiff_abs_le_one (by omega) hL ⟨k + 1, by omega⟩ ⟨m + 1, by omega⟩)
    have hnz := vertExtDiff_add_succ_ne_zero (by omega) hL hk ⟨0, by omega⟩
    omega
  · exact h

private lemma rowC_rot_step_gt {m : ℕ} (hm : 3 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L) {k c : ℕ} (hk : k + 2 < 2 * m)
    (hcm : m < c) (hc : c < 2 * m)
    (hvk : vertExtDiff L ⟨k, by omega⟩ = extDiffRotate (rowC (2 * m)) ((c + 1) % (2 * m)))
    (hdk1 : extDiffRow (L ⟨k + 1, by omega⟩) = extDiffRotate (rowC (2 * m)) c) :
    extDiffRow (L ⟨k + 2, hk⟩) = extDiffRotate (rowC (2 * m)) ((c + 2 * m - 1) % (2 * m)) := by
  set l : ℕ := c - (m + 1)
  have hl_le : l ≤ m - 2 := by omega
  have hc_eq : c = m + 1 + l := by omega
  have hdk1_t2 : extDiffRow (L ⟨k + 1, by omega⟩) = type2Pos m 1 l := by
    rw [hdk1, hc_eq, extDiffRotate_rowC_eq_type2Pos hm hl_le]
  have hvk_val : ∀ j : Fin (2 * m),
      vertExtDiff L ⟨k, by omega⟩ j =
        if j.val ≤ l then 1
        else if j.val = l + 1 then 0
        else if j.val ≤ m + l then -1
        else if j.val = m + l + 1 then 0
        else 1 := by
    intro j
    rw [hvk, extDiffRotate_apply, Nat.mod_mod, rowC_apply, show (2 * m : ℕ) / 2 = m by omega]
    have hj := j.isLt
    by_cases hfull : c + 1 = 2 * m
    · have hl_eq : l = m - 2 := by omega
      have hidx : (⟨(j.val + 2 * m - (c + 1) % (2 * m)) % (2 * m),
          Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = j := by
        ext; dsimp only
        rw [show (c + 1) % (2 * m) = 0 from by rw [hfull, Nat.mod_self],
          Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [hidx]; split_ifs <;> omega
    · have hmod : (c + 1) % (2 * m) = m + 2 + l := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod]
      by_cases hjlt : j.val < m + 2 + l
      · have hidx : (⟨(j.val + 2 * m - (m + 2 + l)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
            Fin (2 * m)) = ⟨j.val + m - 2 - l, by omega⟩ := by
          ext; dsimp; rw [show j.val + 2 * m - (m + 2 + l) = j.val + m - 2 - l by omega,
            Nat.mod_eq_of_lt (by omega)]
        rw [hidx]; dsimp only; split_ifs <;> omega
      · have hidx : (⟨(j.val + 2 * m - (m + 2 + l)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
            Fin (2 * m)) = ⟨j.val - (m + 2 + l), by omega⟩ := by
          ext; dsimp
          rw [show j.val + 2 * m - (m + 2 + l) = (j.val - (m + 2 + l)) + 2 * m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hidx]; dsimp only; split_ifs <;> omega
  have hadj12 : AreNeighbors (type2Pos m 1 l) (extDiffRow (L ⟨k + 2, hk⟩)) := by
    simpa [hdk1_t2] using areNeighbors_row_succ (by omega) hL ⟨k + 1, by omega⟩
  have hne12 : type2Pos m 1 l ≠ extDiffRow (L ⟨k + 2, hk⟩) := fun heq ↦
    hnrp ((isRowProduct_iff_exists_adj_extDiffRow_eq hm L hL).mpr
      ⟨⟨k + 1, by omega⟩, by simpa [hdk1_t2] using heq⟩)
  have hvk_l : vertExtDiff L ⟨k, by omega⟩ ⟨l, by omega⟩ = 1 := by
    rw [hvk_val]; simp
  have hvk_l1 : vertExtDiff L ⟨k, by omega⟩ ⟨l + 1, by omega⟩ = 0 := by
    rw [hvk_val]; simp [show ¬ (l + 1 ≤ l) by omega]
  have hvk_l2 : vertExtDiff L ⟨k, by omega⟩ ⟨l + 2, by omega⟩ = -1 := by
    rw [hvk_val]
    simp [show ¬ (l + 2 ≤ l) by omega, show l + 2 ≤ m + l by omega]
  have hvk_ml1 : vertExtDiff L ⟨k, by omega⟩ ⟨m + l + 1, by omega⟩ = 0 := by
    rw [hvk_val]
    simp [show ¬ (m + l + 1 ≤ l) by omega, show ¬ (m + l + 1 ≤ m + l) by omega]
  have hv1_l1 : vertExtDiff L ⟨k + 1, by omega⟩ ⟨l + 1, by omega⟩ = -1 := by
    have hnz1 := vertExtDiff_add_succ_ne_zero (by omega) hL hk ⟨l + 1, by omega⟩
    have hnz2 := vertExtDiff_add_succ_ne_zero (by omega) hL hk ⟨l + 2, by omega⟩
    have hb1 := abs_le.mp
      (vertExtDiff_abs_le_one (by omega) hL ⟨k + 1, by omega⟩ ⟨l + 1, by omega⟩)
    have hb2 := abs_le.mp
      (vertExtDiff_abs_le_one (by omega) hL ⟨k + 1, by omega⟩ ⟨l + 2, by omega⟩)
    have hst := vertExtDiff_step hm hL ⟨k + 1, by omega⟩ ⟨l + 1, by omega⟩
    have hd1 : type2Pos m 1 l ⟨l + 1, by omega⟩ = -1 := by
      rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
    have hd2 := abs_le.mp (extDiff_abs_le_one (by omega) hadj12.isExtDiffRowMiD_right
      ⟨l + 1, by omega⟩)
    have hr0 : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) =
        ⟨k + 1, by omega⟩ := rfl
    have hr1 : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
        ⟨k + 2, hk⟩ := rfl
    have hc1 : (⟨(⟨l + 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
        ⟨l + 2, by omega⟩ := rfl
    rw [hr0, hr1, hc1, hdk1_t2] at hst
    dsimp only at hst hd1 hd2
    omega
  have hd2_l : extDiffRow (L ⟨k + 2, hk⟩) ⟨l, by omega⟩ = -1 := by
    have hnz := vertExtDiff_add_succ_ne_zero (by omega) hL hk ⟨l, by omega⟩
    have hb := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL ⟨k + 1, by omega⟩ ⟨l, by omega⟩)
    have hst := vertExtDiff_step hm hL ⟨k + 1, by omega⟩ ⟨l, by omega⟩
    have hd1 : type2Pos m 1 l ⟨l, by omega⟩ = 0 := by
      rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
    have hd2 := abs_le.mp (extDiff_abs_le_one (by omega) hadj12.isExtDiffRowMiD_right
      ⟨l, by omega⟩)
    have hr0 : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) =
        ⟨k + 1, by omega⟩ := rfl
    have hr1 : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
        ⟨k + 2, hk⟩ := rfl
    have hc1 : (⟨(⟨l, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
        ⟨l + 1, by omega⟩ := rfl
    rw [hr0, hr1, hc1, hdk1_t2] at hst
    dsimp only at hst hd1 hd2
    omega
  rcases (isExtDiffRowMiD_classification (by omega) _).mp hadj12.isExtDiffRowMiD_right with
    hrC | hrCn | ht1 | ht2
  · exfalso; rw [hrC, rowC_apply, show (2 * m : ℕ) / 2 = m by omega] at hd2_l
    simp [show l < m - 1 by omega] at hd2_l
  · have hl0 : l = 0 := by
      by_contra hlpos
      have hno := (neighbors_no_one_over_neg_one hm hadj12 ⟨0, by omega⟩).1
      dsimp only at hno
      apply hno
      · rw [type2Pos_of_lt (by dsimp; omega)]; simp [show 0 < l by omega]
      · rw [hrCn, extDiffNeg_apply, rowC_apply]
        simp [show (2 * m : ℕ) / 2 = m by omega, show 0 < m - 1 by omega]
    have hmod : (c + 2 * m - 1) % (2 * m) = m := by
      rw [hc_eq, hl0, Nat.add_zero, show m + 1 + 2 * m - 1 = m + 2 * m by omega,
        Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrCn, hmod, extDiffNeg_rowC (by omega)]
  · exact False.elim (hnrp (isRowProduct_of_isType1ExtDiff hm hL ⟨k + 2, hk⟩ ht1))
  · rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2
    rcases ht2 with ⟨h', l', hh1', hh2', hl', hd2_eq⟩ | ⟨h', l', hh1', hh2', hl', hneg⟩
    · rw [hd2_eq] at hadj12 hd2_l hne12
      have hclose := type2_neighbors_lead_sub_abs_le_one hm (by omega) (by omega) hl_le
        hh1' hh2' hl' hadj12
      rw [abs_le] at hclose
      have hl'_eq : l' + 1 = l := by
        by_cases hc1 : l' = l + 1
        · subst hc1; rw [type2Pos_of_lt (by dsimp; omega)] at hd2_l
          simp [show l < l + 1 by omega] at hd2_l
        · by_cases hc2 : l' = l
          · subst hc2; rw [type2Pos_of_lt (by dsimp; omega)] at hd2_l
            simp only at hd2_l; split_ifs at hd2_l
          · omega
      have htail := adj_tail_diff hm hadj12
      rw [type2Pos_last (by omega), type2Pos_last (by omega)] at htail
      have hh'_le : h' ≤ 3 := by
        rcases htail with hle | ⟨habs, hneg⟩
        · rw [abs_le] at hle; omega
        · omega
      have hh'_eq : h' = 1 := by
        by_contra hne1
        have h23 : h' = 2 ∨ h' = 3 := by omega
        have htel := vertExtDiff_telescoping hm hL ⟨k + 1, by omega⟩
          (j₁ := ⟨l + 1, by omega⟩) (j₂ := ⟨m + l + 1, by omega⟩) (by dsimp; omega)
        have hr0 : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) =
            ⟨k + 1, by omega⟩ := rfl
        have hr1 : (⟨(⟨k + 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
            ⟨k + 2, hk⟩ := rfl
        rw [hr0, hr1, hdk1_t2, hd2_eq] at htel
        set S := Finset.univ.filter (fun j : Fin (2 * m) ↦ l + 1 ≤ j.val ∧ j.val < m + l + 1)
        have h1_on_S : ∀ j ∈ S,
            type2Pos m 1 l j = if j.val = m + l then (0 : ℤ) else -1 := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          rw [type2Pos_of_lt (by omega)]
          split_ifs <;> omega
        have hsum_eq1 :
            ∑ j ∈ S, (type2Pos m h' l' j - type2Pos m 1 l j) = 1 := by
          have hmem2l : (⟨2 * l, by omega⟩ : Fin (2 * m)) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rcases h23 with rfl | rfl
          · have hpt : ∀ j ∈ S,
                type2Pos m 2 l' j - type2Pos m 1 l j =
                  if j = ⟨2 * l, by omega⟩ then (1 : ℤ) else 0 := by
              intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              rw [h1_on_S j hj, type2Pos_of_lt (by omega)]
              by_cases h2l : j = ⟨2 * l, by omega⟩
              · simp only [h2l, ↓reduceIte]
                have heven : (2 * l) % 2 = 0 := by omega
                simp only [show ¬(2 * l < l') by omega, show 2 * l ≠ l' by omega,
                  show ¬(2 * l < 2 * l' + 2) by omega, show 2 * l < 2 * l' + 2 * 2 by omega,
                  show 2 * l ≠ m + l by omega, heven, ↓reduceIte]
                norm_num
              · have hne : j.val ≠ 2 * l := fun h ↦ h2l (Fin.ext h)
                simp only [h2l, ↓reduceIte, show ¬(j.val < l') by omega,
                  show j.val ≠ l' by omega]
                by_cases hlt2l : j.val < 2 * l
                · simp only [show j.val < 2 * l' + 2 by omega,
                    show j.val ≠ m + l by omega, ↓reduceIte]
                  norm_num
                · by_cases hlt2l2 : j.val < 2 * l + 2
                  · have hmod : j.val % 2 ≠ 0 := by omega
                    simp only [show ¬(j.val < 2 * l' + 2) by omega,
                      show j.val < 2 * l' + 2 * 2 by omega, hmod,
                      show j.val ≠ m + l by omega, ↓reduceIte]
                    norm_num
                  · simp only [show ¬(j.val < 2 * l' + 2) by omega,
                      show ¬(j.val < 2 * l' + 2 * 2) by omega, ↓reduceIte]
                    by_cases heq_ml : j.val = m + l
                    · simp only [heq_ml, show m + l = m + 2 + l' - 1 by omega, ↓reduceIte]
                      norm_num
                    · simp only [heq_ml, show j.val < m + 2 + l' - 1 by omega, ↓reduceIte]
                      norm_num
            rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
            simp only [hmem2l, ↓reduceIte]
          · have hmem2l2 : (⟨2 * l + 2, by omega⟩ : Fin (2 * m)) ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hmemml : (⟨m + l, by omega⟩ : Fin (2 * m)) ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hpt : ∀ j ∈ S,
                type2Pos m 3 l' j - type2Pos m 1 l j =
                  (if j = ⟨2 * l, by omega⟩ then (1 : ℤ) else 0) +
                  (if j = ⟨2 * l + 2, by omega⟩ then (1 : ℤ) else 0) +
                  (if j = ⟨m + l, by omega⟩ then (-1 : ℤ) else 0) := by
              intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              rw [h1_on_S j hj, type2Pos_of_lt (by omega)]
              by_cases h1 : j = ⟨2 * l, by omega⟩
              · have hne1 : (⟨2 * l, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * l + 2, by omega⟩ :=
                  fun h ↦ by have hv : 2 * l = 2 * l + 2 := congrArg Fin.val h; omega
                have hne2 : (⟨2 * l, by omega⟩ : Fin (2 * m)) ≠ ⟨m + l, by omega⟩ :=
                  fun h ↦ by have hv : 2 * l = m + l := congrArg Fin.val h; omega
                have heven : (2 * l) % 2 = 0 := by omega
                simp only [h1, hne1, hne2, show ¬(2 * l < l') by omega, show 2 * l ≠ l' by omega,
                  show ¬(2 * l < 2 * l' + 2) by omega, show 2 * l < 2 * l' + 2 * 3 by omega,
                  show 2 * l ≠ m + l by omega, heven, ↓reduceIte]
                norm_num
              · by_cases h2 : j = ⟨2 * l + 2, by omega⟩
                · have hne2 : (⟨2 * l + 2, by omega⟩ : Fin (2 * m)) ≠ ⟨m + l, by omega⟩ :=
                    fun h ↦ by have hv : 2 * l + 2 = m + l := congrArg Fin.val h; omega
                  have heven : (2 * l + 2) % 2 = 0 := by omega
                  simp only [h2, hne2, show ¬(2 * l + 2 < l') by omega,
                    show 2 * l + 2 ≠ l' by omega, show ¬(2 * l + 2 < 2 * l' + 2) by omega,
                    show 2 * l + 2 < 2 * l' + 2 * 3 by omega, show 2 * l + 2 ≠ m + l by omega,
                    heven, ↓reduceIte]
                  norm_num
                · by_cases h3 : j = ⟨m + l, by omega⟩
                  · have hne1 : (⟨m + l, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * l, by omega⟩ :=
                      fun h ↦ by have hv : m + l = 2 * l := congrArg Fin.val h; omega
                    have hne2 : (⟨m + l, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * l + 2, by omega⟩ :=
                      fun h ↦ by have hv : m + l = 2 * l + 2 := congrArg Fin.val h; omega
                    simp only [h3, hne1, hne2, show ¬(m + l < l') by omega,
                      show m + l ≠ l' by omega, show ¬(m + l < 2 * l' + 2) by omega,
                      show m + l < m + 3 + l' - 1 by omega, ↓reduceIte]
                    by_cases hlt4 : m + l < 2 * l + 4
                    · have hmod : (m + l) % 2 ≠ 0 := by omega
                      simp only [show m + l < 2 * l' + 2 * 3 by omega, hmod, ↓reduceIte]
                      norm_num
                    · simp only [show ¬(m + l < 2 * l' + 2 * 3) by omega, ↓reduceIte]
                      norm_num
                  · have hne1 : j.val ≠ 2 * l := fun h ↦ h1 (Fin.ext h)
                    have hne2 : j.val ≠ 2 * l + 2 := fun h ↦ h2 (Fin.ext h)
                    have hne3 : j.val ≠ m + l := fun h ↦ h3 (Fin.ext h)
                    simp only [h1, h2, h3, hne3, show ¬(j.val < l') by omega,
                      show j.val ≠ l' by omega, show j.val < m + 3 + l' - 1 by omega, ↓reduceIte]
                    by_cases hlt2l : j.val < 2 * l
                    · simp only [show j.val < 2 * l' + 2 by omega, ↓reduceIte]; norm_num
                    · by_cases hlt4 : j.val < 2 * l + 4
                      · have hmod : j.val % 2 ≠ 0 := by omega
                        simp only [show ¬(j.val < 2 * l' + 2) by omega,
                          show j.val < 2 * l' + 2 * 3 by omega, hmod, ↓reduceIte]
                        norm_num
                      · simp only [show ¬(j.val < 2 * l' + 2) by omega,
                          show ¬(j.val < 2 * l' + 2 * 3) by omega, ↓reduceIte]
                        norm_num
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp only [hmem2l, hmem2l2, hmemml, ↓reduceIte]
            norm_num
        rw [hsum_eq1, hv1_l1] at htel
        have hv1_ml1 : vertExtDiff L ⟨k + 1, by omega⟩ ⟨m + l + 1, by omega⟩ = 0 := by omega
        exact vertExtDiff_add_succ_ne_zero (by omega) hL hk ⟨m + l + 1, by omega⟩
          (by change vertExtDiff L ⟨k, by omega⟩ ⟨m + l + 1, by omega⟩ +
                vertExtDiff L ⟨k + 1, by omega⟩ ⟨m + l + 1, by omega⟩ = 0; omega)
      subst hh'_eq
      have hmod : (c + 2 * m - 1) % (2 * m) = m + 1 + l' := by
        rw [hc_eq, show m + 1 + l + 2 * m - 1 = (m + 1 + l') + 2 * m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hd2_eq, hmod, extDiffRotate_rowC_eq_type2Pos hm (by omega)]
    · exfalso
      have hd2_neg : extDiffRow (L ⟨k + 2, hk⟩) = extDiffNeg (type2Pos m h' l') := by
        simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg hneg
      rw [hd2_neg] at hadj12
      exact not_areNeighbors_type2Pos_neg hm (by omega) (by omega) hl_le hh1' hh2' hl' hadj12

private lemma rowC_rot_step {m : ℕ} (hm : 3 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L) {k c : ℕ} (hk : k + 2 < 2 * m)
    (hc : c < 2 * m)
    (hdk : extDiffRow (L ⟨k, by omega⟩) = extDiffRotate (rowC (2 * m)) ((c + 1) % (2 * m)))
    (hvk : vertExtDiff L ⟨k, by omega⟩ = extDiffRotate (rowC (2 * m)) ((c + 1) % (2 * m)))
    (hdk1 : extDiffRow (L ⟨k + 1, by omega⟩) = extDiffRotate (rowC (2 * m)) c) :
    extDiffRow (L ⟨k + 2, hk⟩) = extDiffRotate (rowC (2 * m)) ((c + 2 * m - 1) % (2 * m)) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), extDiffRotate_zero]
      at hdk hvk hdk1 ⊢
    rw [show (2 * m - 1) % (2 * m) = 2 * m - 1 from Nat.mod_eq_of_lt (by omega)]
    exact rowC_rot_step_zero hm hL hnrp hk hdk hvk hdk1
  · by_cases hcm : c = m
    · rw [hcm] at hdk hvk hdk1 ⊢
      let M := distConjugate (by omega : 0 < 2 * m) L
      have hM : M ∈ MiD (2 * m) := (mem_MiD_distConjugate_iff (by omega)).mpr hL
      have hnrpM : ¬ IsRowProduct M := fun h ↦
        hnrp ((isRowProduct_distConjugate_iff (by omega)).mp h)
      have hMdk : extDiffRow (M ⟨k, by omega⟩) = extDiffRotate (rowC (2 * m)) 1 := by
        dsimp only [M]
        rw [extDiffRow_distConjugate (by omega), hdk, extDiffNeg_extDiffRotate,
          extDiffNeg_rowC (by omega), extDiffRotate_add (by omega),
          Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m), ← extDiffRotate_mod]
        congr 1
        rw [show m + (m + 1) = 1 + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hMvk : vertExtDiff M ⟨k, by omega⟩ = extDiffRotate (rowC (2 * m)) 1 := by
        dsimp only [M]
        have hneg : vertExtDiff (distConjugate (by omega) L) ⟨k, by omega⟩ =
            extDiffNeg (vertExtDiff L ⟨k, by omega⟩) := by
          ext j; exact vertExtDiff_distConjugate L ⟨k, by omega⟩ j
        rw [hneg, hvk, extDiffNeg_extDiffRotate, extDiffNeg_rowC (by omega),
          extDiffRotate_add (by omega), Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m),
          ← extDiffRotate_mod]
        congr 1
        rw [show m + (m + 1) = 1 + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hMdk1 : extDiffRow (M ⟨k + 1, by omega⟩) = rowC (2 * m) := by
        dsimp only [M]
        rw [extDiffRow_distConjugate (by omega), hdk1, extDiffNeg_extDiffRotate,
          extDiffNeg_rowC (by omega), extDiffRotate_add (by omega), ← extDiffRotate_mod,
          show (m + m) % (2 * m) = 0 from by rw [show m + m = 2 * m by omega, Nat.mod_self],
          extDiffRotate_zero]
      have hM2 := rowC_rot_step_zero hm hM hnrpM hk hMdk hMvk hMdk1
      have hL2 := congrArg extDiffNeg hM2
      dsimp only [M] at hL2
      rw [extDiffRow_distConjugate (by omega), extDiffNeg_extDiffNeg, extDiffNeg_extDiffRotate,
        extDiffNeg_rowC (by omega), extDiffRotate_add (by omega), ← extDiffRotate_mod] at hL2
      have h1 : (m + (2 * m - 1)) % (2 * m) = m - 1 := by
        rw [show m + (2 * m - 1) = (m - 1) + 2 * m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : (m + 2 * m - 1) % (2 * m) = m - 1 := by
        rw [show m + 2 * m - 1 = (m - 1) + 2 * m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hL2, h1, h2]
    · by_cases hgt : m < c
      · exact rowC_rot_step_gt hm hL hnrp hk hgt hc hvk hdk1
      · have hlt : c < m := by omega
        let M := distConjugate (by omega : 0 < 2 * m) L
        have hM : M ∈ MiD (2 * m) := (mem_MiD_distConjugate_iff (by omega)).mpr hL
        have hnrpM : ¬ IsRowProduct M := fun h ↦
          hnrp ((isRowProduct_distConjugate_iff (by omega)).mp h)
        have hc1_mod : (c + 1) % (2 * m) = c + 1 := Nat.mod_eq_of_lt (by omega)
        have hMvk : vertExtDiff M ⟨k, by omega⟩ =
            extDiffRotate (rowC (2 * m)) (((c + m) + 1) % (2 * m)) := by
          dsimp only [M]
          have hneg : vertExtDiff (distConjugate (by omega) L) ⟨k, by omega⟩ =
              extDiffNeg (vertExtDiff L ⟨k, by omega⟩) := by
            ext j; exact vertExtDiff_distConjugate L ⟨k, by omega⟩ j
          rw [hneg, hvk, hc1_mod, extDiffNeg_extDiffRotate, extDiffNeg_rowC (by omega),
            extDiffRotate_add (by omega), ← extDiffRotate_mod]
          congr 2; ring
        have hMdk1 : extDiffRow (M ⟨k + 1, by omega⟩) = extDiffRotate (rowC (2 * m)) (c + m) := by
          dsimp only [M]
          rw [extDiffRow_distConjugate (by omega), hdk1, extDiffNeg_extDiffRotate,
            extDiffNeg_rowC (by omega), extDiffRotate_add (by omega)]
          congr 1; ring
        have hM2 := rowC_rot_step_gt hm hM hnrpM hk (by omega) (by omega) hMvk hMdk1
        have hL2 := congrArg extDiffNeg hM2
        dsimp only [M] at hL2
        rw [extDiffRow_distConjugate (by omega), extDiffNeg_extDiffNeg, extDiffNeg_extDiffRotate,
          extDiffNeg_rowC (by omega), extDiffRotate_add (by omega), ← extDiffRotate_mod] at hL2
        have hm1 : (c + m + 2 * m - 1) % (2 * m) = c + m - 1 := by
          rw [show c + m + 2 * m - 1 = (c + m - 1) + 2 * m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (m + (c + m - 1)) % (2 * m) = c - 1 := by
          rw [show m + (c + m - 1) = (c - 1) + 2 * m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hm3 : (c + 2 * m - 1) % (2 * m) = c - 1 := by
          rw [show c + 2 * m - 1 = (c - 1) + 2 * m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2] at hL2
        rw [hL2, hm3]

private lemma left_shift_ge_of_rowC_and_rot_sub1 {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    (i : Fin (2 * m - 1))
    (hi0 : extDiffRow (L ⟨i.val, by omega⟩) = rowC (2 * m))
    (hi1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffRotate (rowC (2 * m)) (2 * m - 1)) :
    ∀ k : Fin (2 * m - 1), i.val ≤ k.val → ∀ j : Fin (2 * m),
      L ⟨k.val + 1, by omega⟩ j =
        L ⟨k.val, by omega⟩ ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
  have hchain : ∀ (t : ℕ) (ht : i.val + t + 1 < 2 * m),
      extDiffRow (L ⟨i.val + t, by omega⟩) =
        extDiffRotate (rowC (2 * m)) ((2 * m - t) % (2 * m)) ∧
      extDiffRow (L ⟨i.val + t + 1, ht⟩) = extDiffRotate (rowC (2 * m)) (2 * m - (t + 1)) ∧
      vertExtDiff L ⟨i.val + t, by omega⟩ =
        extDiffRotate (rowC (2 * m)) ((2 * m - t) % (2 * m)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 : extDiffRow (L ⟨i.val + 0, by omega⟩) =
          extDiffRotate (rowC (2 * m)) ((2 * m - 0) % (2 * m)) := by
        simpa [Nat.mod_self] using hi0
      have h1 : extDiffRow (L ⟨i.val + 0 + 1, ht⟩) = extDiffRotate (rowC (2 * m)) (2 * m - 1) :=
        hi1
      refine ⟨h0, h1, ?_⟩
      have hv := vertExtDiff_eq_of_extDiffRotate_rowC_sub1 hm hL ⟨i.val, by omega⟩ 0
        (by simpa using hi0)
        (by simpa [Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)] using hi1)
      simpa [Nat.mod_self] using hv
    | succ s ih =>
      intro ht
      obtain ⟨hds, hds1, hvs⟩ := ih (by omega)
      have hc_lt : 2 * m - (s + 1) < 2 * m := by omega
      have hmod1 : (2 * m - (s + 1) + 1) % (2 * m) = (2 * m - s) % (2 * m) := by
        by_cases hs0 : s = 0
        · subst hs0
          rw [show 2 * m - (0 + 1) + 1 = 2 * m by omega, Nat.mod_self, Nat.sub_zero,
            Nat.mod_self]
        · rw [show 2 * m - (s + 1) + 1 = 2 * m - s by omega]
      have hd_next : extDiffRow (L ⟨i.val + (s + 1) + 1, ht⟩) =
          extDiffRotate (rowC (2 * m)) (2 * m - (s + 1 + 1)) := by
        have hstep := rowC_rot_step hm hL hnrp (k := i.val + s) (c := 2 * m - (s + 1))
          ht hc_lt (by rwa [hmod1]) (by rwa [hmod1]) hds1
        have hmod2 : (2 * m - (s + 1) + 2 * m - 1) % (2 * m) = 2 * m - (s + 1 + 1) := by
          rw [show 2 * m - (s + 1) + 2 * m - 1 = (2 * m - (s + 1 + 1)) + 2 * m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rwa [hmod2] at hstep
      have hmod_cur : (2 * m - (s + 1)) % (2 * m) = 2 * m - (s + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hv_next : vertExtDiff L ⟨i.val + (s + 1), by omega⟩ =
          extDiffRotate (rowC (2 * m)) (2 * m - (s + 1)) := by
        refine vertExtDiff_eq_of_extDiffRotate_rowC_sub1 hm hL ⟨i.val + (s + 1), by omega⟩
          (2 * m - (s + 1)) hds1 ?_
        rw [show (2 * m - (s + 1) + 2 * m - 1) % (2 * m) = 2 * m - (s + 1 + 1) by
          rw [show 2 * m - (s + 1) + 2 * m - 1 = (2 * m - (s + 1 + 1)) + 2 * m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        exact hd_next
      exact ⟨by rwa [hmod_cur], hd_next, by rwa [hmod_cur]⟩
  intro k hik j
  obtain ⟨t, hkt⟩ := Nat.exists_eq_add_of_le hik
  have ht : i.val + t + 1 < 2 * m := by have := k.isLt; omega
  obtain ⟨hdt, _, hvt⟩ := hchain t ht
  have hk_eq : k = ⟨i.val + t, by omega⟩ := Fin.ext hkt
  rw [hk_eq]
  exact row_succ_eq_left_shift_of_vertExtDiff_eq (by omega) ⟨i.val + t, by omega⟩
    (by rw [hvt, ← hdt]) j

private lemma isBackCirculant_of_rowC_and_rot_sub1 {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    (i : Fin (2 * m - 1))
    (hi0 : extDiffRow (L ⟨i.val, by omega⟩) = rowC (2 * m))
    (hi1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffRotate (rowC (2 * m)) (2 * m - 1)) :
    IsBackCirculant L := by
  have hge := left_shift_ge_of_rowC_and_rot_sub1 hm hL hnrp i hi0 hi1
  intro k j
  by_cases hik : i.val ≤ k.val
  · exact hge k hik j
  · have hi_pos : 0 < i.val := by omega
    have hvi : vertExtDiff L ⟨i.val, by omega⟩ = rowC (2 * m) := by
      simpa using vertExtDiff_eq_of_extDiffRotate_rowC_sub1 hm hL ⟨i.val, by omega⟩ 0
        (by simpa using hi0)
        (by simpa [Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)] using hi1)
    have hadj_prev : AreNeighbors (rowC (2 * m)) (extDiffRow (L ⟨i.val - 1, by omega⟩)) := by
      have h := areNeighbors_symm (areNeighbors_row_succ (by omega) hL ⟨i.val - 1, by omega⟩)
      have heq : (⟨(⟨i.val - 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
          ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq, hi0] at h
    have hne_prev : rowC (2 * m) ≠ extDiffRow (L ⟨i.val - 1, by omega⟩) := by
      intro heq
      apply hnrp
      rw [isRowProduct_iff_exists_adj_extDiffRow_eq hm L hL]
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      have heq1 : (⟨(⟨i.val - 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
          ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, hi0, heq]
    have hprev : extDiffRow (L ⟨i.val - 1, by omega⟩) = extDiffRotate (rowC (2 * m)) 1 := by
      rcases (areNeighbors_rowC_iff hm _).mp hadj_prev with h | h | h
      · exact False.elim (hne_prev h.symm)
      · exact h
      · exfalso
        have hF : flipRows L ∈ MiD (2 * m) := mem_MiD_flipRows_iff.mpr hL
        let rF : Fin (2 * m - 1) := ⟨2 * m - 1 - i.val, by omega⟩
        have hrF0 : extDiffRow (flipRows L ⟨rF.val, by omega⟩) = rowC (2 * m) := by
          rw [extDiffRow_flipRows]
          have heq : (⟨2 * m - 1 - rF.val, by omega⟩ : Fin (2 * m)) = ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp [rF]; omega)
          rw [heq, hi0]
        have hrF1 : extDiffRow (flipRows L ⟨rF.val + 1, by omega⟩) =
            extDiffRotate (rowC (2 * m)) (2 * m - 1) := by
          rw [extDiffRow_flipRows]
          have heq : (⟨2 * m - 1 - (rF.val + 1), by omega⟩ : Fin (2 * m)) =
              ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp [rF]; omega)
          rw [heq, h]
        have hvF := vertExtDiff_eq_of_extDiffRotate_rowC_sub1 hm hF rF 0 (by simpa using hrF0)
          (by simpa [Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)] using hrF1)
        have hvi1 : vertExtDiff L ⟨i.val - 1, by omega⟩ ⟨0, by omega⟩ = -1 := by
          have hfl := vertExtDiff_flipRows L rF ⟨0, by omega⟩
          have heq_r : (⟨2 * m - 2 - rF.val, by omega⟩ : Fin (2 * m - 1)) =
              ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp [rF]; omega)
          have hvF0 := congrFun hvF ⟨0, by omega⟩
          rw [extDiffRotate_zero, rowC_apply] at hvF0
          simp only [show (2 * m : ℕ) / 2 = m by omega, show 0 < m - 1 by omega, ↓reduceIte]
            at hvF0
          rw [hvF0, heq_r] at hfl
          omega
        have hvi0 : vertExtDiff L ⟨(i.val - 1) + 1, by omega⟩ ⟨0, by omega⟩ = 1 := by
          have heq_i : (⟨(i.val - 1) + 1, by omega⟩ : Fin (2 * m - 1)) = ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_i, hvi, rowC_apply]
          simp [show (2 * m : ℕ) / 2 = m by omega, show 0 < m - 1 by omega]
        exact vertExtDiff_add_succ_ne_zero (by omega) hL (i := i.val - 1) (by omega) ⟨0, by omega⟩
          (by omega)
    let M := flipCols (flipRows L)
    have hM : M ∈ MiD (2 * m) := mem_MiD_flipCols_iff.mpr (mem_MiD_flipRows_iff.mpr hL)
    have hnrpM : ¬ IsRowProduct M := fun h ↦
      hnrp (isRowProduct_flipRows_iff.mp (isRowProduct_flipCols_iff.mp h))
    let i' : Fin (2 * m - 1) := ⟨2 * m - 1 - i.val, by omega⟩
    have hi'0 : extDiffRow (M ⟨i'.val, by omega⟩) = rowC (2 * m) := by
      dsimp only [M, i']
      rw [extDiffRow_flipCols (by omega), extDiffRow_flipRows]
      have heq : (⟨2 * m - 1 - (2 * m - 1 - i.val), by omega⟩ : Fin (2 * m)) =
          ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hi0, extDiffNeg_extDiffRev_rowC (by omega)]
    have hi'1 : extDiffRow (M ⟨i'.val + 1, by omega⟩) =
        extDiffRotate (rowC (2 * m)) (2 * m - 1) := by
      dsimp only [M, i']
      rw [extDiffRow_flipCols (by omega), extDiffRow_flipRows]
      have heq : (⟨2 * m - 1 - (2 * m - 1 - i.val + 1), by omega⟩ : Fin (2 * m)) =
          ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hprev, extDiffNeg_extDiffRev_rowC_rot1 hm]
    have hMge := left_shift_ge_of_rowC_and_rot_sub1 hm hM hnrpM i' hi'0 hi'1
    let k' : Fin (2 * m - 1) := ⟨2 * m - 2 - k.val, by omega⟩
    let j' : Fin (2 * m) := ⟨2 * m - 1 - (j.val + 1) % (2 * m),
      by have := Nat.mod_lt (j.val + 1) (by omega : 0 < 2 * m); omega⟩
    have hMj := hMge k' (by dsimp [i', k']; omega) j'
    dsimp only [M, k', j'] at hMj
    simp only [flipCols_apply, flipRows_apply] at hMj
    have hk_eq1 : (⟨2 * m - 1 - (2 * m - 2 - k.val + 1), by omega⟩ : Fin (2 * m)) =
        ⟨k.val, by omega⟩ := Fin.ext (by dsimp; omega)
    have hk_eq2 : (⟨2 * m - 1 - (2 * m - 2 - k.val), by omega⟩ : Fin (2 * m)) =
        ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj_eq1 : (⟨2 * m - 1 - (2 * m - 1 - (j.val + 1) % (2 * m)), by omega⟩ : Fin (2 * m)) =
        ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
      dsimp; have := Nat.mod_lt (j.val + 1) (by omega : 0 < 2 * m); omega)
    have hj_eq2 : (⟨2 * m - 1 - ((2 * m - 1 - (j.val + 1) % (2 * m) + 1) % (2 * m)),
        by omega⟩ : Fin (2 * m)) = j := Fin.ext (by
      dsimp; have hj := j.isLt
      by_cases hlast : j.val + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hlast,
          show 2 * m - 1 - (j.val + 1) + 1 = 2 * m - 1 - j.val by omega,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · have hjm : j.val + 1 = 2 * m := by omega
        rw [hjm, Nat.mod_self, Nat.sub_zero, show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
        omega)
    rw [hk_eq1, hk_eq2, hj_eq1, hj_eq2] at hMj
    exact hMj.symm

/-- Theorem 3.16 (Part 1): any `L ∈ MiD (2 * m)` (`m ≥ 3`) having a row with extended difference
row `rowC (2 * m)` is circulant, back-circulant, or a row product. -/
theorem circulant_or_backCirculant_or_rowProduct_of_contains_rowC {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m))
    (hC : ∃ i : Fin (2 * m), extDiffRow (L i) = rowC (2 * m)) :
    IsCirculant L ∨ IsBackCirculant L ∨ IsRowProduct L := by
  by_cases hrp : IsRowProduct L
  · exact Or.inr (Or.inr hrp)
  · have hlt_case : ∀ (M : LatinSquare (Fin (2 * m))), M ∈ MiD (2 * m) → ¬ IsRowProduct M →
        ∀ i : Fin (2 * m - 1), extDiffRow (M ⟨i.val, by omega⟩) = rowC (2 * m) →
        IsCirculant M ∨ IsBackCirculant M := by
      intro M hM hnrpM i hiM
      have hadj : AreNeighbors (rowC (2 * m)) (extDiffRow (M ⟨i.val + 1, by omega⟩)) := by
        simpa [hiM] using areNeighbors_row_succ (by omega) hM i
      have hne : rowC (2 * m) ≠ extDiffRow (M ⟨i.val + 1, by omega⟩) := fun heq ↦
        hnrpM ((isRowProduct_iff_exists_adj_extDiffRow_eq hm M hM).mpr
          ⟨i, by simpa [hiM] using heq⟩)
      rcases (areNeighbors_rowC_iff hm _).mp hadj with h | h | h
      · exact False.elim (hne h.symm)
      · left
        rw [← isBackCirculant_flipCols_iff_isCirculant]
        refine isBackCirculant_of_rowC_and_rot_sub1 hm (mem_MiD_flipCols_iff.mpr hM)
          (fun hr ↦ hnrpM (isRowProduct_flipCols_iff.mp hr)) i ?_ ?_
        · rw [extDiffRow_flipCols (by omega), hiM, extDiffNeg_extDiffRev_rowC (by omega)]
        · rw [extDiffRow_flipCols (by omega), h, extDiffNeg_extDiffRev_rowC_rot1 hm]
      · exact Or.inr (isBackCirculant_of_rowC_and_rot_sub1 hm hM hnrpM i hiM h)
    obtain ⟨i, hi⟩ := hC
    by_cases hilt : i.val < 2 * m - 1
    · rcases hlt_case L hL hrp ⟨i.val, hilt⟩ (by simpa [Fin.eta] using hi) with hc | hbc
      · exact Or.inl hc
      · exact Or.inr (Or.inl hbc)
    · have hi' : extDiffRow (flipRows L ⟨0, by omega⟩) = rowC (2 * m) := by
        rw [extDiffRow_flipRows]
        have heq : (⟨2 * m - 1 - 0, by omega⟩ : Fin (2 * m)) = i :=
          Fin.ext (by dsimp; have := i.isLt; omega)
        rwa [heq]
      rcases hlt_case (flipRows L) (mem_MiD_flipRows_iff.mpr hL)
          (fun hr ↦ hrp (isRowProduct_flipRows_iff.mp hr)) ⟨0, by omega⟩ hi' with hc | hbc
      · exact Or.inr (Or.inl (isCirculant_flipRows_iff_isBackCirculant.mp hc))
      · exact Or.inl (isBackCirculant_flipRows_iff_isCirculant.mp hbc)

end RowCSquares

/-! ### Part 2 of Theorem 3.16: Monotonicity and Exclusion of All-Type-2 Squares -/

section Type2Squares

private lemma type2Pos_vertExtDiff_lead_succ {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {h₁ h₂ l : ℕ} (hl : l + 2 < 2 * m)
    (hc : (extDiffRow (L ⟨i.val, by omega⟩) = type2Pos m h₁ l ∧
        extDiffRow (L ⟨i.val + 1, by omega⟩) = type2Pos m h₂ (l + 1)) ∨
      (extDiffRow (L ⟨i.val, by omega⟩) = type2Pos m h₁ (l + 1) ∧
        extDiffRow (L ⟨i.val + 1, by omega⟩) = type2Pos m h₂ l)) :
    vertExtDiff L i ⟨l + 1, by omega⟩ = 0 := by
  let j₁ : Fin (2 * m) := ⟨l, by omega⟩
  let j₂ : Fin (2 * m) := ⟨l + 2, hl⟩
  have hlt : j₁.val < j₂.val := by dsimp [j₁, j₂]; omega
  have hmid : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (L ⟨i.val, by omega⟩) j = extDiffRow (L ⟨i.val + 1, by omega⟩) j := fun j h1 h2 ↦
    False.elim (by dsimp [j₁, j₂] at h1 h2; omega)
  have ht_l : ∀ ha, type2Pos m ha (l + 1) j₁ = 1 ∧ type2Pos m ha l j₁ = 0 := fun ha ↦ by
    refine ⟨?_, ?_⟩
    · rw [type2Pos_of_lt (by dsimp [j₁]; omega)]; dsimp only [j₁]; split_ifs <;> omega
    · rw [type2Pos_of_lt (by dsimp [j₁]; omega)]; dsimp only [j₁]; split_ifs <;> omega
  have ht_l1 : ∀ ha, type2Pos m ha (l + 1) ⟨l + 1, by omega⟩ = 0 ∧
      type2Pos m ha l ⟨l + 1, by omega⟩ = -1 := fun ha ↦ by
    refine ⟨?_, ?_⟩
    · rw [type2Pos_of_lt (by dsimp; omega)]; dsimp only; split_ifs <;> omega
    · rw [type2Pos_of_lt (by dsimp; omega)]; dsimp only; split_ifs <;> omega
  have hsum : |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (extDiffRow (L ⟨i.val + 1, by omega⟩) j -
        extDiffRow (L ⟨i.val, by omega⟩) j) : ℤ)| = 2 := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val) =
        {j₁, ⟨l + 1, by omega⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
      omega
    have hne : j₁ ≠ ⟨l + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₁] at this; omega
    rw [hflt, Finset.sum_pair hne]
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, (ht_l h₂).1, (ht_l h₁).2, (ht_l1 h₂).1, (ht_l1 h₁).2]; norm_num
    · rw [h0, h1, (ht_l h₂).2, (ht_l h₁).1, (ht_l1 h₂).2, (ht_l1 h₁).1]; norm_num
  obtain ⟨_, _, _, _, _, hvmid⟩ := unequal_neighbors_vertExt hm hL i hlt hsum hmid
  exact hvmid ⟨l + 1, by omega⟩ (by dsimp [j₁]; omega) (by dsimp [j₂]; omega)

private lemma type2Pos_vertExtDiff_lead_eq_step1 {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {h l : ℕ} (hh1 : 1 ≤ h) (hh2 : h + 1 ≤ m - 2) (hl : l ≤ m - 1 - (h + 1))
    (h0 : extDiffRow (L ⟨i.val, by omega⟩) = type2Pos m h l)
    (h1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = type2Pos m (h + 1) l) :
    ∀ j : Fin (2 * m), j.val ≤ 2 * l + 2 * h → vertExtDiff L i j = 0 := by
  have hr0 : (⟨i.val, by omega⟩ : Fin (2 * m)) = ⟨i.val, by omega⟩ := rfl
  have hs1 := vertExtDiff_step hm hL i ⟨m + h + l - 1, by omega⟩
  have hs2 := vertExtDiff_step hm hL i ⟨m + h + l, by omega⟩
  rw [h0, h1] at hs1 hs2
  have hd_a1 : type2Pos m h l ⟨m + h + l - 1, by omega⟩ = 0 := by
    rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
  have hd_a2 : type2Pos m (h + 1) l ⟨m + h + l - 1, by omega⟩ = -1 := by
    rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
  have hd_b1 : type2Pos m h l ⟨m + h + l, by omega⟩ = 1 := by
    rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
  have hd_b2 : type2Pos m (h + 1) l ⟨m + h + l, by omega⟩ = 0 := by
    rw [type2Pos_of_lt (by dsimp; omega)]; simp only; split_ifs <;> omega
  dsimp only at hs1 hs2 hd_a1 hd_a2 hd_b1 hd_b2
  have heq_mhl : (⟨m + h + l - 1 + 1, by omega⟩ : Fin (2 * m)) = ⟨m + h + l, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq_mhl] at hs1
  have hb_lo := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i ⟨m + h + l - 1, by omega⟩)
  have hb_hi := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i ⟨m + h + l + 1, by omega⟩)
  have hva : vertExtDiff L i ⟨m + h + l - 1, by omega⟩ = 1 := by omega
  have htel1 := vertExtDiff_telescoping hm hL i
    (j₁ := ⟨2 * l + 2 * h, by omega⟩) (j₂ := ⟨m + h + l - 1, by omega⟩) (by dsimp; omega)
  rw [h0, h1] at htel1
  have hsum1 : ∑ j ∈ Finset.univ.filter
      (fun j : Fin (2 * m) ↦ 2 * l + 2 * h ≤ j.val ∧ j.val < m + h + l - 1),
      (type2Pos m (h + 1) l j - type2Pos m h l j) = 1 := by
    set S := Finset.univ.filter
      (fun j : Fin (2 * m) ↦ 2 * l + 2 * h ≤ j.val ∧ j.val < m + h + l - 1)
    have hmem : (⟨2 * l + 2 * h, by omega⟩ : Fin (2 * m)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hpt : ∀ j ∈ S,
        type2Pos m (h + 1) l j - type2Pos m h l j =
          if j = ⟨2 * l + 2 * h, by omega⟩ then (1 : ℤ) else 0 := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      rw [type2Pos_of_lt (by omega), type2Pos_of_lt (by omega)]
      by_cases hj0 : j = ⟨2 * l + 2 * h, by omega⟩
      · simp only [hj0, ↓reduceIte]
        have heven : (2 * l + 2 * h) % 2 = 0 := by omega
        simp only [show ¬(2 * l + 2 * h < l) by omega, show 2 * l + 2 * h ≠ l by omega,
          show ¬(2 * l + 2 * h < 2 * l + 2) by omega,
          show 2 * l + 2 * h < 2 * l + 2 * (h + 1) by omega,
          show ¬(2 * l + 2 * h < 2 * l + 2 * h) by omega,
          show 2 * l + 2 * h < m + h + l - 1 by omega, heven, ↓reduceIte]
        norm_num
      · have hne : j.val ≠ 2 * l + 2 * h := fun h ↦ hj0 (Fin.ext h)
        simp only [hj0, ↓reduceIte, show ¬(j.val < l) by omega, show j.val ≠ l by omega,
          show ¬(j.val < 2 * l + 2) by omega, show ¬(j.val < 2 * l + 2 * h) by omega,
          show j.val < m + h + l - 1 by omega]
        by_cases hlt_mid : j.val < 2 * l + 2 * (h + 1)
        · have hmod : j.val % 2 ≠ 0 := by omega
          simp only [hlt_mid, hmod, ↓reduceIte]; norm_num
        · simp only [hlt_mid, show j.val < m + (h + 1) + l - 1 by omega, ↓reduceIte]; norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
    simp only [hmem, ↓reduceIte]
  rw [hsum1, hva] at htel1
  have hv_mid : vertExtDiff L i ⟨2 * l + 2 * h, by omega⟩ = 0 := by omega
  intro j hj
  have htel2 := vertExtDiff_telescoping hm hL i (j₁ := j) (j₂ := ⟨2 * l + 2 * h, by omega⟩) hj
  rw [h0, h1] at htel2
  have hzero : ∑ x ∈ Finset.univ.filter
      (fun x : Fin (2 * m) ↦ j.val ≤ x.val ∧ x.val < 2 * l + 2 * h),
      (type2Pos m (h + 1) l x - type2Pos m h l x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := (Finset.mem_filter.mp hx).2
    rw [type2Pos_of_lt (by omega), type2Pos_of_lt (by omega)]
    split_ifs <;> omega
  rw [hzero, hv_mid] at htel2
  omega

private lemma type2Pos_vertExtDiff_lead_eq {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    (i : Fin (2 * m - 1)) {h₁ h₂ l : ℕ} (hh1_1 : 1 ≤ h₁) (hh1_2 : h₁ ≤ m - 2)
    (hl1 : l ≤ m - 1 - h₁) (hh2_1 : 1 ≤ h₂) (hh2_2 : h₂ ≤ m - 2) (hl2 : l ≤ m - 1 - h₂)
    (h0 : extDiffRow (L ⟨i.val, by omega⟩) = type2Pos m h₁ l)
    (h1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = type2Pos m h₂ l) :
    ∀ j : Fin (2 * m), j.val ≤ 2 * l + 2 → vertExtDiff L i j = 0 := by
  have hne : h₁ ≠ h₂ := by
    intro heq; subst heq
    exact hnrp ((isRowProduct_iff_exists_adj_extDiffRow_eq hm L hL).mpr
      ⟨i, by rw [h0, h1]⟩)
  have hadj := areNeighbors_row_succ (by omega) hL i
  rw [h0, h1] at hadj
  have hrev := areNeighbors_extDiffRev (by omega) hadj
  rw [extDiffRev_type2Pos hm hh1_1 hh1_2 hl1, extDiffRev_type2Pos hm hh2_1 hh2_2 hl2] at hrev
  have hclose := type2_neighbors_lead_sub_abs_le_one hm hh1_1 hh1_2 (by omega)
    hh2_1 hh2_2 (by omega) hrev
  rw [abs_le] at hclose
  have hstep : h₂ = h₁ + 1 ∨ h₁ = h₂ + 1 := by omega
  intro j hj
  rcases hstep with rfl | rfl
  · exact type2Pos_vertExtDiff_lead_eq_step1 hm hL i hh1_1 hh2_2 hl2 h0 h1 j (by omega)
  · have hF := mem_MiD_flipRows_iff.mpr hL
    let i' : Fin (2 * m - 1) := ⟨2 * m - 2 - i.val, by omega⟩
    have hi'0 : extDiffRow (flipRows L ⟨i'.val, by omega⟩) = type2Pos m h₂ l := by
      rw [extDiffRow_flipRows]
      have heq : (⟨2 * m - 1 - i'.val, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp [i']; omega)
      rwa [heq]
    have hi'1 : extDiffRow (flipRows L ⟨i'.val + 1, by omega⟩) = type2Pos m (h₂ + 1) l := by
      rw [extDiffRow_flipRows]
      have heq : (⟨2 * m - 1 - (i'.val + 1), by omega⟩ : Fin (2 * m)) = ⟨i.val, by omega⟩ :=
        Fin.ext (by dsimp [i']; omega)
      rwa [heq]
    have hv := type2Pos_vertExtDiff_lead_eq_step1 hm hF i' hh2_1 hh1_2 hl1 hi'0 hi'1 j (by omega)
    have hfl := vertExtDiff_flipRows L i' j
    have heq_i : (⟨2 * m - 2 - i'.val, by omega⟩ : Fin (2 * m - 1)) = i :=
      Fin.ext (by dsimp [i']; omega)
    rw [heq_i] at hfl
    omega

private lemma type2Pos_triple_lead_step {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    {k : ℕ} (hk : k + 2 < 2 * m)
    {h₀ h₁ h₂ l₀ l₁ l₂ : ℕ}
    (hh0_1 : 1 ≤ h₀) (hh0_2 : h₀ ≤ m - 2) (hl0 : l₀ ≤ m - 1 - h₀)
    (hh1_1 : 1 ≤ h₁) (hh1_2 : h₁ ≤ m - 2) (hl1 : l₁ ≤ m - 1 - h₁)
    (hh2_1 : 1 ≤ h₂) (hh2_2 : h₂ ≤ m - 2) (hl2 : l₂ ≤ m - 1 - h₂)
    (hd0 : extDiffRow (L ⟨k, by omega⟩) = type2Pos m h₀ l₀)
    (hd1 : extDiffRow (L ⟨k + 1, by omega⟩) = type2Pos m h₁ l₁)
    (hd2 : extDiffRow (L ⟨k + 2, hk⟩) = type2Pos m h₂ l₂) :
    (l₁ = l₀ + 1 ∧ l₂ = l₁ + 1) ∨ (l₀ = l₁ + 1 ∧ l₁ = l₂ + 1) := by
  have hadj01 : AreNeighbors (type2Pos m h₀ l₀) (type2Pos m h₁ l₁) := by
    simpa [hd0, hd1] using areNeighbors_row_succ (by omega) hL ⟨k, by omega⟩
  have hadj12 : AreNeighbors (type2Pos m h₁ l₁) (type2Pos m h₂ l₂) := by
    simpa [hd1, hd2] using areNeighbors_row_succ (by omega) hL ⟨k + 1, by omega⟩
  have hc01 := abs_le.mp (type2_neighbors_lead_sub_abs_le_one hm hh0_1 hh0_2 hl0 hh1_1 hh1_2 hl1
    hadj01)
  have hc12 := abs_le.mp (type2_neighbors_lead_sub_abs_le_one hm hh1_1 hh1_2 hl1 hh2_1 hh2_2 hl2
    hadj12)
  have hcontra : ∀ j : Fin (2 * m),
      vertExtDiff L ⟨k, by omega⟩ j = 0 → vertExtDiff L ⟨k + 1, by omega⟩ j = 0 → False :=
    fun j hv0 hv1 ↦ vertExtDiff_add_succ_ne_zero (by omega) hL hk j (by omega)
  rcases (by omega : l₀ = l₁ ∨ l₁ = l₀ + 1 ∨ l₀ = l₁ + 1) with h01_eq | h01_inc | h01_dec <;>
    rcases (by omega : l₁ = l₂ ∨ l₂ = l₁ + 1 ∨ l₁ = l₂ + 1) with h12_eq | h12_inc | h12_dec
  · exfalso
    have hv0 := type2Pos_vertExtDiff_lead_eq hm hL hnrp ⟨k, by omega⟩ hh0_1 hh0_2 hl0 hh1_1 hh1_2
      (by omega) hd0 (by rwa [← h01_eq] at hd1) ⟨0, by omega⟩ (by dsimp; omega)
    have hv1 := type2Pos_vertExtDiff_lead_eq hm hL hnrp ⟨k + 1, by omega⟩ hh1_1 hh1_2 hl1 hh2_1
      hh2_2 (by omega) hd1 (by rwa [← h12_eq] at hd2) ⟨0, by omega⟩ (by dsimp; omega)
    exact hcontra ⟨0, by omega⟩ hv0 hv1
  · exfalso
    have hv0 := type2Pos_vertExtDiff_lead_eq hm hL hnrp ⟨k, by omega⟩ hh0_1 hh0_2 hl0 hh1_1 hh1_2
      (by omega) hd0 (by rwa [← h01_eq] at hd1) ⟨l₀ + 1, by omega⟩ (by dsimp; omega)
    have hv1 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k + 1, by omega⟩ (h₁ := h₁) (h₂ := h₂)
      (l := l₁) (by omega) (Or.inl ⟨hd1, by rwa [h12_inc] at hd2⟩)
    have heq : (⟨l₁ + 1, by omega⟩ : Fin (2 * m)) = ⟨l₀ + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq] at hv1
    exact hcontra ⟨l₀ + 1, by omega⟩ hv0 hv1
  · exfalso
    have hv0 := type2Pos_vertExtDiff_lead_eq hm hL hnrp ⟨k, by omega⟩ hh0_1 hh0_2 hl0 hh1_1 hh1_2
      (by omega) hd0 (by rwa [← h01_eq] at hd1) ⟨l₀, by omega⟩ (by dsimp; omega)
    have hv1 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k + 1, by omega⟩ (h₁ := h₁) (h₂ := h₂)
      (l := l₂) (by omega) (Or.inr ⟨by rwa [h12_dec] at hd1, hd2⟩)
    have heq : (⟨l₂ + 1, by omega⟩ : Fin (2 * m)) = ⟨l₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq] at hv1
    exact hcontra ⟨l₀, by omega⟩ hv0 hv1
  · exfalso
    have hv0 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k, by omega⟩ (h₁ := h₀) (h₂ := h₁)
      (l := l₀) (by omega) (Or.inl ⟨hd0, by rwa [h01_inc] at hd1⟩)
    have hv1 := type2Pos_vertExtDiff_lead_eq hm hL hnrp ⟨k + 1, by omega⟩ hh1_1 hh1_2 hl1 hh2_1
      hh2_2 (by omega) hd1 (by rwa [← h12_eq] at hd2) ⟨l₀ + 1, by omega⟩ (by dsimp; omega)
    exact hcontra ⟨l₀ + 1, by omega⟩ hv0 hv1
  · exact Or.inl ⟨h01_inc, h12_inc⟩
  · exfalso
    have hv0 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k, by omega⟩ (h₁ := h₀) (h₂ := h₁)
      (l := l₀) (by omega) (Or.inl ⟨hd0, by rwa [h01_inc] at hd1⟩)
    have hv1 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k + 1, by omega⟩ (h₁ := h₁) (h₂ := h₂)
      (l := l₂) (by omega) (Or.inr ⟨by rwa [h12_dec] at hd1, hd2⟩)
    have heq : (⟨l₂ + 1, by omega⟩ : Fin (2 * m)) = ⟨l₀ + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq] at hv1
    exact hcontra ⟨l₀ + 1, by omega⟩ hv0 hv1
  · exfalso
    have hv0 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k, by omega⟩ (h₁ := h₀) (h₂ := h₁)
      (l := l₁) (by omega) (Or.inr ⟨by rwa [h01_dec] at hd0, hd1⟩)
    have hv1 := type2Pos_vertExtDiff_lead_eq hm hL hnrp ⟨k + 1, by omega⟩ hh1_1 hh1_2 hl1 hh2_1
      hh2_2 (by omega) hd1 (by rwa [← h12_eq] at hd2) ⟨l₁ + 1, by omega⟩ (by dsimp; omega)
    exact hcontra ⟨l₁ + 1, by omega⟩ hv0 hv1
  · exfalso
    have hv0 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k, by omega⟩ (h₁ := h₀) (h₂ := h₁)
      (l := l₁) (by omega) (Or.inr ⟨by rwa [h01_dec] at hd0, hd1⟩)
    have hv1 := type2Pos_vertExtDiff_lead_succ hm hL ⟨k + 1, by omega⟩ (h₁ := h₁) (h₂ := h₂)
      (l := l₁) (by omega) (Or.inl ⟨hd1, by rwa [h12_inc] at hd2⟩)
    exact hcontra ⟨l₁ + 1, by omega⟩ hv0 hv1
  · exact Or.inr ⟨h01_dec, h12_dec⟩

private lemma not_all_rows_type2_of_mem_MiD_not_rowProduct {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    (ht2 : ∀ i : Fin (2 * m), IsType2ExtDiff m (extDiffRow (L i))) : False := by
  have all_pos_absurd : ∀ (M : LatinSquare (Fin (2 * m))), M ∈ MiD (2 * m) → ¬ IsRowProduct M →
      (∀ i : Fin (2 * m), IsType2PosExtDiff m (extDiffRow (M i))) → False := by
    intro M hM hnrpM hpos
    choose h l hh1 hh2 hl hd using fun i ↦ (isType2PosExtDiff_iff).mp (hpos i)
    have hstep0 := type2Pos_triple_lead_step hm hM hnrpM (k := 0) (by omega)
      (hh0_1 := hh1 ⟨0, by omega⟩) (hh0_2 := hh2 ⟨0, by omega⟩) (hl0 := hl ⟨0, by omega⟩)
      (hh1_1 := hh1 ⟨1, by omega⟩) (hh1_2 := hh2 ⟨1, by omega⟩) (hl1 := hl ⟨1, by omega⟩)
      (hh2_1 := hh1 ⟨2, by omega⟩) (hh2_2 := hh2 ⟨2, by omega⟩) (hl2 := hl ⟨2, by omega⟩)
      (hd ⟨0, by omega⟩) (hd ⟨1, by omega⟩) (hd ⟨2, by omega⟩)
    rcases hstep0 with ⟨h01, _⟩ | ⟨h01, _⟩
    · have hinc : ∀ (t : ℕ) (ht : t + 1 < 2 * m),
          l ⟨t + 1, ht⟩ = l ⟨t, by omega⟩ + 1 := by
        intro t
        induction t with
        | zero => intro _; exact h01
        | succ s ih =>
          intro hs
          have ihs := ih (by omega)
          have hst := type2Pos_triple_lead_step hm hM hnrpM (k := s) hs
            (hh0_1 := hh1 ⟨s, by omega⟩) (hh0_2 := hh2 ⟨s, by omega⟩) (hl0 := hl ⟨s, by omega⟩)
            (hh1_1 := hh1 ⟨s + 1, by omega⟩) (hh1_2 := hh2 ⟨s + 1, by omega⟩)
            (hl1 := hl ⟨s + 1, by omega⟩)
            (hh2_1 := hh1 ⟨s + 2, hs⟩) (hh2_2 := hh2 ⟨s + 2, hs⟩) (hl2 := hl ⟨s + 2, hs⟩)
            (hd ⟨s, by omega⟩) (hd ⟨s + 1, by omega⟩) (hd ⟨s + 2, hs⟩)
          have hfin : (⟨s + 1 + 1, hs⟩ : Fin (2 * m)) = ⟨s + 2, hs⟩ := rfl
          rw [hfin]
          rcases hst with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exfalso; omega
      have hlin : ∀ (t : ℕ) (ht : t < 2 * m),
          l ⟨t, ht⟩ = l ⟨0, by omega⟩ + t := by
        intro t
        induction t with
        | zero => intro _; omega
        | succ s ih => intro hs; rw [hinc s hs, ih (by omega)]; ring
      have hlast := hlin (2 * m - 1) (by omega)
      have hbd := hl ⟨2 * m - 1, by omega⟩
      have h1 := hh1 ⟨2 * m - 1, by omega⟩
      omega
    · have hdec : ∀ (t : ℕ) (ht : t + 1 < 2 * m),
          l ⟨t, by omega⟩ = l ⟨t + 1, ht⟩ + 1 := by
        intro t
        induction t with
        | zero => intro _; exact h01
        | succ s ih =>
          intro hs
          have ihs := ih (by omega)
          have hst := type2Pos_triple_lead_step hm hM hnrpM (k := s) hs
            (hh0_1 := hh1 ⟨s, by omega⟩) (hh0_2 := hh2 ⟨s, by omega⟩) (hl0 := hl ⟨s, by omega⟩)
            (hh1_1 := hh1 ⟨s + 1, by omega⟩) (hh1_2 := hh2 ⟨s + 1, by omega⟩)
            (hl1 := hl ⟨s + 1, by omega⟩)
            (hh2_1 := hh1 ⟨s + 2, hs⟩) (hh2_2 := hh2 ⟨s + 2, hs⟩) (hl2 := hl ⟨s + 2, hs⟩)
            (hd ⟨s, by omega⟩) (hd ⟨s + 1, by omega⟩) (hd ⟨s + 2, hs⟩)
          have hfin : (⟨s + 1 + 1, hs⟩ : Fin (2 * m)) = ⟨s + 2, hs⟩ := rfl
          rw [hfin]
          rcases hst with ⟨h1, _⟩ | ⟨_, h2⟩
          · exfalso; omega
          · exact h2
      have hlin : ∀ (t : ℕ) (ht : t < 2 * m),
          l ⟨0, by omega⟩ = l ⟨t, ht⟩ + t := by
        intro t
        induction t with
        | zero => intro _; omega
        | succ s ih => intro hs; have := hdec s hs; have := ih (by omega); omega
      have hlast := hlin (2 * m - 1) (by omega)
      have hbd := hl ⟨0, by omega⟩
      have h1 := hh1 ⟨0, by omega⟩
      omega
  have hadj_sign : ∀ i : Fin (2 * m - 1),
      (IsType2PosExtDiff m (extDiffRow (L ⟨i.val, by omega⟩)) →
        IsType2PosExtDiff m (extDiffRow (L ⟨i.val + 1, by omega⟩))) ∧
      (IsType2PosExtDiff m (extDiffNeg (extDiffRow (L ⟨i.val, by omega⟩))) →
        IsType2PosExtDiff m (extDiffNeg (extDiffRow (L ⟨i.val + 1, by omega⟩)))) := by
    intro i
    have hadj := areNeighbors_row_succ (by omega) hL i
    constructor
    · intro hp
      rcases (isType2ExtDiff_iff).mp (ht2 ⟨i.val + 1, by omega⟩) with hp2 | hn2
      · exact hp2
      · exfalso
        rcases (isType2PosExtDiff_iff).mp hp with ⟨h₁, l₁, hh1_1, hh1_2, hl1, heq1⟩
        rcases (isType2PosExtDiff_iff).mp hn2 with ⟨h₂, l₂, hh2_1, hh2_2, hl2, heq2⟩
        have h2 : extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffNeg (type2Pos m h₂ l₂) := by
          simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq2
        rw [heq1, h2] at hadj
        exact not_areNeighbors_type2Pos_neg hm hh1_1 hh1_2 hl1 hh2_1 hh2_2 hl2 hadj
    · intro hn
      rcases (isType2ExtDiff_iff).mp (ht2 ⟨i.val + 1, by omega⟩) with hp2 | hn2
      · exfalso
        rcases (isType2PosExtDiff_iff).mp hn with ⟨h₁, l₁, hh1_1, hh1_2, hl1, heq1⟩
        rcases (isType2PosExtDiff_iff).mp hp2 with ⟨h₂, l₂, hh2_1, hh2_2, hl2, heq2⟩
        have h1 : extDiffRow (L ⟨i.val, by omega⟩) = extDiffNeg (type2Pos m h₁ l₁) := by
          simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq1
        rw [h1, heq2] at hadj
        exact not_areNeighbors_type2Pos_neg hm hh2_1 hh2_2 hl2 hh1_1 hh1_2 hl1
          (areNeighbors_symm hadj)
      · exact hn2
  rcases (isType2ExtDiff_iff).mp (ht2 ⟨0, by omega⟩) with hp0 | hn0
  · refine all_pos_absurd L hL hnrp fun i ↦ ?_
    rcases i with ⟨iv, hiv⟩
    induction iv with
    | zero => exact hp0
    | succ t ih => exact (hadj_sign ⟨t, by omega⟩).1 (ih (by omega))
  · let M := distConjugate (by omega : 0 < 2 * m) L
    have hM : M ∈ MiD (2 * m) := (mem_MiD_distConjugate_iff (by omega)).mpr hL
    have hnrpM : ¬ IsRowProduct M := fun h ↦
      hnrp ((isRowProduct_distConjugate_iff (by omega)).mp h)
    refine all_pos_absurd M hM hnrpM fun i ↦ ?_
    dsimp only [M]; rw [extDiffRow_distConjugate (by omega)]
    rcases i with ⟨iv, hiv⟩
    induction iv with
    | zero => exact hn0
    | succ t ih => exact (hadj_sign ⟨t, by omega⟩).2 (ih (by omega))

end Type2Squares

/-! ### Main Classification and Type 2 Rigidity Theorems -/

section MainTheorems

/-- Structural half of Theorem 3.17: every Latin square `L ∈ MiD (2 * m)` (`m ≥ 3`) is circulant,
back-circulant, or a row product. -/
theorem mem_MiD_even_classification {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) :
    IsCirculant L ∨ IsBackCirculant L ∨ IsRowProduct L := by
  by_cases hrp : IsRowProduct L
  · exact Or.inr (Or.inr hrp)
  · by_cases hC : ∃ i : Fin (2 * m), extDiffRow (L i) = rowC (2 * m)
    · exact circulant_or_backCirculant_or_rowProduct_of_contains_rowC hm hL hC
    · by_cases hCn : ∃ i : Fin (2 * m), extDiffRow (L i) = extDiffNeg (rowC (2 * m))
      · obtain ⟨i, hi⟩ := hCn
        let M := distConjugate (by omega : 0 < 2 * m) L
        have hM : M ∈ MiD (2 * m) := (mem_MiD_distConjugate_iff (by omega)).mpr hL
        have hMC : extDiffRow (M i) = rowC (2 * m) := by
          dsimp only [M]; rw [extDiffRow_distConjugate (by omega), hi, extDiffNeg_extDiffNeg]
        rcases circulant_or_backCirculant_or_rowProduct_of_contains_rowC hm hM ⟨i, hMC⟩ with
          hc | hbc | hrpM
        · exact Or.inl ((isCirculant_distConjugate_iff (by omega)).mp hc)
        · exact Or.inr (Or.inl ((isBackCirculant_distConjugate_iff (by omega)).mp hbc))
        · exact Or.inr (Or.inr ((isRowProduct_distConjugate_iff (by omega)).mp hrpM))
      · exfalso
        push Not at hC hCn
        refine not_all_rows_type2_of_mem_MiD_not_rowProduct hm hL hrp fun i ↦ ?_
        have hmid := isExtDiffRowMiD_row_of_mem_MiD (by omega) hL i
        rcases (isExtDiffRowMiD_classification (by omega) _).mp hmid with
          hrC | hrCn | ht1 | ht2
        · exact False.elim (hC i hrC)
        · exact False.elim (hCn i hrCn)
        · exact False.elim (hrp (isRowProduct_of_isType1ExtDiff hm hL i ht1))
        · exact ht2

private lemma circulant_extDiffRow_last_abs_le_one {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hcirc : IsCirculant L)
    (i : Fin (2 * m)) :
    |extDiffRow (L i) ⟨2 * m - 1, by omega⟩| ≤ 1 := by
  have hdist : m - 1 ≤ innerDist L := by
    rw [mem_MiD_iff.mp hL]; omega
  obtain ⟨r, hr, hL_eq⟩ := (circulant_innerDist_ge_iff (by omega) L).mp ⟨hcirc, hdist⟩
  obtain ⟨hnorm', hcyc'⟩ := isCyclicRow_rowCyclicShift (by omega) hr i.val
  have hrow_eq : L i = fun j ↦ r (finSubMod (2 * m) j i) := by
    ext j; rw [hL_eq, circulantOfRow_apply]
  let s : Fin (2 * m) := finNegMod (2 * m) (r ⟨(2 * m - i.val % (2 * m)) % (2 * m),
    Nat.mod_lt _ (by omega)⟩)
  have hshift : rowCyclicShift (by omega) r i.val = rowAddShift (L i) s := by
    ext j
    rw [rowCyclicShift_apply, rowAddShift_apply, hrow_eq, finSubMod_eq_finAddMod_finNegMod]
    have harg : (⟨(j.val + 2 * m - i.val % (2 * m)) % (2 * m),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = finSubMod (2 * m) j i := by
      ext; dsimp only; rw [Nat.mod_eq_of_lt i.isLt, finSubMod_val]
    rw [harg]
  have htail := (isCyclicRow_iff_extDiffTail_le (by omega) hnorm').mp hcyc'
  have hle := htail.2
  rw [extDiffTail_def, hshift, extDiffRow_rowAddShift] at hle
  omega

/-- Theorem 3.16 (Part 2): any `L ∈ MiD (2 * m)` (`m ≥ 3`) containing a non-cyclic Type 2 extended
difference row is a row product. -/
theorem isRowProduct_of_contains_noncyclic_type2 {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m))
    (ht2 : ∃ i : Fin (2 * m),
      IsType2ExtDiff m (extDiffRow (L i)) ∧
        2 ≤ |extDiffRow (L i) ⟨2 * m - 1, by omega⟩|) :
    IsRowProduct L := by
  obtain ⟨i, _, hnoncyc⟩ := ht2
  rcases mem_MiD_even_classification hm hL with hcirc | hbc | hrp
  · exfalso
    have hle := circulant_extDiffRow_last_abs_le_one hm hL hcirc i
    omega
  · exfalso
    have hle := circulant_extDiffRow_last_abs_le_one hm (mem_MiD_flipRows_iff.mpr hL)
      (isCirculant_flipRows_iff_isBackCirculant.mpr hbc) ⟨2 * m - 1 - i.val, by omega⟩
    rw [extDiffRow_flipRows] at hle
    have heq : (⟨2 * m - 1 - (2 * m - 1 - i.val), by omega⟩ : Fin (2 * m)) = i :=
      Fin.ext (by dsimp; omega)
    rw [heq] at hle
    omega
  · exact hrp

end MainTheorems

end Papers.arxiv_2112_13912
