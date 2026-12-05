module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Lattice paths with
   infinitely many down steps -- the negative boundary model", arXiv:2108.12797 (v1),
   https://arxiv.org/abs/2108.12797. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Strip Matrix, Tridiagonalization, Cramer Determinants, and Explicit Solution

Formalization of the linear-algebraic machinery in Section 3 of Helmut Prodinger,
*Lattice paths with infinitely many down steps -- the negative boundary model*
(`arXiv:2108.12797v1`, `main.tex`, lines 169–280):

1. **Strip matrix and tridiagonalization**: defines `deutschStripMatrix m z`, the upper
   unitriangular row-difference matrix `stripRowDiff m R` and its inverse `stripRowDiffInv m R`,
   and the tridiagonalized matrix `deutschTridiagMatrix m z`.
2. **Determinant $D_m$**: establishes `det_deutschStripMatrix_zero`, `det_deutschStripMatrix_one`,
   `det_deutschStripMatrix_two`, the three-term recurrence `det_deutschStripMatrix_add_two`, and
   under $z (1 + v + v^2) = v$ the parametrized recurrence, division-free closed form, units form,
   and field fraction form for $D_m$.
3. **Explicit strip solution $\varphi_j$ and Cramer determinants $D(m; t, j)$**: defines
   `deutschStripSolUnits` and `deutschStripSolDiv`, proves they solve both the tridiagonalized and
   original strip linear systems and are unique, and derives $D(m; t, j)$ for $j < t$ and
   $j \ge t$ via `Matrix.cramer_eq_adjugate_mulVec` and `Matrix.adjugate_mul`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2108_12797`:
* `deutschStripMatrix`, `deutschStripMatrix_def`, `deutschStripMatrix_apply`,
  `deutschStripMatrix_diag`, `deutschStripMatrix_subdiag`, `deutschStripMatrix_upper`,
  `deutschStripMatrix_lower`.
* `stripRowDiff`, `stripRowDiff_def`, `stripRowDiff_apply`, `stripRowDiffInv`,
  `stripRowDiffInv_def`, `stripRowDiffInv_apply`, `stripRowDiffInv_mul_stripRowDiff`,
  `stripRowDiff_mul_stripRowDiffInv`, `det_stripRowDiff`, `deutschTridiagMatrix`,
  `deutschTridiagMatrix_def`, `deutschTridiagMatrix_apply`, `stripRowDiff_mul_deutschStripMatrix`,
  `map_deutschStripMatrix`.
* `det_deutschStripMatrix_eq_det_deutschTridiagMatrix`, `det_deutschStripMatrix_zero`,
  `det_deutschStripMatrix_one`, `det_deutschStripMatrix_two`, `det_deutschStripMatrix_add_two`,
  `det_deutschStripMatrix_rec_param`, `det_deutschStripMatrix_mul_param`,
  `det_deutschStripMatrix_units`, `det_deutschStripMatrix_div`.
* `deutschStripSolUnits`, `deutschStripSolUnits_def`, `deutschStripSolUnits_lt`,
  `deutschStripSolUnits_ge`, `deutschTridiagMatrix_mulVec_deutschStripSolUnits`,
  `deutschStripMatrix_mulVec_deutschStripSolUnits`, `eq_deutschStripSolUnits_of_mulVec_eq`,
  `det_updateCol_deutschStripMatrix_eq_det_mul_deutschStripSolUnits`,
  `deutschStripSolDiv`, `deutschStripSolDiv_def`, `deutschStripSolDiv_lt`,
  `deutschStripSolDiv_ge`, `deutschStripMatrix_mulVec_deutschStripSolDiv`,
  `eq_deutschStripSolDiv_of_mulVec_eq`, `det_updateCol_deutschStripMatrix_mul_param_lt`,
  `det_updateCol_deutschStripMatrix_mul_param_ge`,
  `det_updateCol_deutschStripMatrix_units_lt`, `det_updateCol_deutschStripMatrix_units_ge`,
  `det_updateCol_deutschStripMatrix_div_lt`, `det_updateCol_deutschStripMatrix_div_ge`.

## Source correspondence

* `main.tex` (Section 3):
  * Strip linear system (lines 174–209): `deutschStripMatrix`,
    `deutschStripMatrix_mulVec_deutschStripSolUnits`,
    `deutschStripMatrix_mulVec_deutschStripSolDiv`.
  * Determinant $D_m$ (lines 214–222): `det_deutschStripMatrix_rec_param`,
    `det_deutschStripMatrix_mul_param`, `det_deutschStripMatrix_units`,
    `det_deutschStripMatrix_div`.
  * Cramer determinants $D(m; t, j)$ (lines 254–265):
    `det_updateCol_deutschStripMatrix_units_lt`, `det_updateCol_deutschStripMatrix_units_ge`,
    `det_updateCol_deutschStripMatrix_div_lt`, `det_updateCol_deutschStripMatrix_div_ge`.
  * Explicit solution $\varphi_j$ (lines 266–280): `deutschStripSolUnits`, `deutschStripSolDiv`.

## Formalization Notes

* In `main.tex` (v1, line 217), the determinant recurrence is
  printed as $(1 + v + v^2)^2 m_{n+2} - (1 + v + v^2)(1 + v)^2 D_{m+1} + v(1 + v)^2 D_m = 0$,
  where $m_{n+2}$ is a typographical slip for $D_{m+2}$ (`det_deutschStripMatrix_rec_param`).
-/

@[expose] public section

namespace Papers.arxiv_2108_12797

open Matrix

private lemma sum_univ_eq_add {M : Type*} [AddCommMonoid M] {m : ℕ} {f : Fin m → M}
    {a b : Fin m} (hab : a ≠ b) (hzero : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin m, f k = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← add_assoc]
  have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      hzero k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  rw [hrest, add_zero]

private lemma sum_univ_eq_add_three {M : Type*} [AddCommMonoid M] {m : ℕ} {f : Fin m → M}
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hzero : ∀ k, k ≠ a → k ≠ b → k ≠ c → f k = 0) :
    ∑ k : Fin m, f k = f a + f b + f c := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase ((Finset.univ.erase a).erase b) f
      (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
    ← add_assoc, ← add_assoc]
  have hrest : ∑ k ∈ ((Finset.univ.erase a).erase b).erase c, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      hzero k
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        (Finset.mem_erase.mp hk).1
  rw [hrest, add_zero]

/-! ### 1. Strip Matrix, Row-Difference Operators, and Tridiagonalization -/

section StripDef

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The `m × m` strip transition matrix for Deutsch paths bounded in `{0, …, m - 1}`: diagonal
entries are `1`, subdiagonal (`i.1 = j.1 + 1`) and strict upper-triangular (`i.1 < j.1`) entries
are `-z`, and all remaining entries below the subdiagonal are `0`. -/
def deutschStripMatrix (m : ℕ) (z : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    if (i : ℕ) = j then 1
    else if (i : ℕ) = (j : ℕ) + 1 then -z
    else if (i : ℕ) < j then -z
    else 0

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschStripMatrix`. -/
theorem deutschStripMatrix_def (m : ℕ) (z : R) :
    deutschStripMatrix m z =
      Matrix.of fun i j : Fin m ↦
        if (i : ℕ) = j then 1
        else if (i : ℕ) = (j : ℕ) + 1 then -z
        else if (i : ℕ) < j then -z
        else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2108_12797.deutschStripMatrix`. -/
@[simp, grind =]
theorem deutschStripMatrix_apply (m : ℕ) (z : R) (i j : Fin m) :
    deutschStripMatrix m z i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then -z
      else if (i : ℕ) < j then -z
      else 0 := rfl

/-- Diagonal entries of `deutschStripMatrix m z` equal `1`. -/
theorem deutschStripMatrix_diag (m : ℕ) (z : R) (i : Fin m) :
    deutschStripMatrix m z i i = 1 := by simp

/-- Subdiagonal entries (`i.1 = j.1 + 1`) of `deutschStripMatrix m z` equal `-z`. -/
theorem deutschStripMatrix_subdiag {m : ℕ} (z : R) {i j : Fin m} (h : (i : ℕ) = (j : ℕ) + 1) :
    deutschStripMatrix m z i j = -z := by
  rw [deutschStripMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Strict upper-triangular entries (`i.1 < j.1`) of `deutschStripMatrix m z` equal `-z`. -/
theorem deutschStripMatrix_upper {m : ℕ} (z : R) {i j : Fin m} (h : (i : ℕ) < j) :
    deutschStripMatrix m z i j = -z := by
  rw [deutschStripMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Entries strictly below the subdiagonal (`j.1 + 1 < i.1`) of `deutschStripMatrix m z`
equal `0`. -/
theorem deutschStripMatrix_lower {m : ℕ} (z : R) {i j : Fin m} (h : (j : ℕ) + 1 < i) :
    deutschStripMatrix m z i j = 0 := by
  rw [deutschStripMatrix_apply]; split_ifs <;> first | rfl | omega

end StripDef

section RowDiff

/-- The `m × m` upper-unitriangular backward row-difference matrix with `1` on the diagonal, `-1`
on the superdiagonal (`j.1 = i.1 + 1`), and `0` elsewhere. -/
def stripRowDiff (m : ℕ) (R : Type*) [Ring R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    if (i : ℕ) = j then 1 else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0

/-- Definitional equation for `Papers.arxiv_2108_12797.stripRowDiff`. -/
theorem stripRowDiff_def (m : ℕ) (R : Type*) [Ring R] :
    stripRowDiff m R =
      Matrix.of fun i j : Fin m ↦
        if (i : ℕ) = j then 1 else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2108_12797.stripRowDiff`. -/
@[simp, grind =]
theorem stripRowDiff_apply (m : ℕ) (R : Type*) [Ring R] (i j : Fin m) :
    stripRowDiff m R i j =
      if (i : ℕ) = j then 1 else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 := rfl

/-- The `m × m` upper-triangular suffix-sum matrix (`1` if `i ≤ j`, else `0`), inverse to
`stripRowDiff m R`. -/
def stripRowDiffInv (m : ℕ) (R : Type*) [Ring R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦ if i ≤ j then 1 else 0

/-- Definitional equation for `Papers.arxiv_2108_12797.stripRowDiffInv`. -/
theorem stripRowDiffInv_def (m : ℕ) (R : Type*) [Ring R] :
    stripRowDiffInv m R = Matrix.of fun i j : Fin m ↦ if i ≤ j then 1 else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2108_12797.stripRowDiffInv`. -/
@[simp, grind =]
theorem stripRowDiffInv_apply (m : ℕ) (R : Type*) [Ring R] (i j : Fin m) :
    stripRowDiffInv m R i j = if i ≤ j then 1 else 0 := rfl

/-- `stripRowDiffInv m R` is a left inverse of `stripRowDiff m R`. -/
theorem stripRowDiffInv_mul_stripRowDiff (m : ℕ) (R : Type*) [Ring R] :
    stripRowDiffInv m R * stripRowDiff m R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hij_val : (i : ℕ) < (j : ℕ) := hij
    let j' : Fin m := ⟨(j : ℕ) - 1, by omega⟩
    have hjj' : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; simp only [j'] at this; omega
    rw [sum_univ_eq_add hjj']
    · have hij' : i ≤ j' := by change (i : ℕ) ≤ (j : ℕ) - 1; omega
      have h1 : stripRowDiffInv m R i j = 1 := by
        rw [stripRowDiffInv_apply, ite_eq_left hij.le]
      have h2 : stripRowDiff m R j j = 1 := by
        rw [stripRowDiff_apply, ite_eq_left rfl]
      have h3 : stripRowDiffInv m R i j' = 1 := by
        rw [stripRowDiffInv_apply, ite_eq_left hij']
      have h4 : stripRowDiff m R j' j = -1 := by
        rw [stripRowDiff_apply, ite_eq_right (by change (j : ℕ) - 1 ≠ j; omega),
          ite_eq_left (by change (j : ℕ) = (j : ℕ) - 1 + 1; omega)]
      rw [ite_eq_right (fun h ↦ absurd h hij.ne), h1, h2, h3, h4]
      simp
    · intro k hkj hkj'
      simp [stripRowDiff_apply, show (k : ℕ) ≠ (j : ℕ) from fun h ↦ hkj (Fin.ext h),
        show (j : ℕ) ≠ (k : ℕ) + 1 from fun h ↦ hkj' (Fin.ext (by simp only [j']; omega))]
  · rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [stripRowDiffInv_apply, ite_eq_left le_rfl, stripRowDiff_apply, ite_eq_left rfl, mul_one]
    · intro k _ hki
      by_cases hik : i ≤ k
      · have hik_val : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne hik hki.symm)
        simp [stripRowDiff_apply, show (k : ℕ) ≠ (i : ℕ) from fun h ↦ hki (Fin.ext h),
          show (i : ℕ) ≠ (k : ℕ) + 1 from by omega]
      · simp [stripRowDiffInv_apply, hik]
    · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem
  · rw [ite_eq_right (fun h ↦ absurd h hij.ne')]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i ≤ k
    · have hkgt : (j : ℕ) < (k : ℕ) := lt_of_lt_of_le hij hik
      simp [stripRowDiff_apply, show (k : ℕ) ≠ (j : ℕ) from by omega,
        show (j : ℕ) ≠ (k : ℕ) + 1 from by omega]
    · simp [stripRowDiffInv_apply, hik]

/-- `stripRowDiffInv m R` is a right inverse of `stripRowDiff m R`. -/
theorem stripRowDiff_mul_stripRowDiffInv (m : ℕ) (R : Type*) [Ring R] :
    stripRowDiff m R * stripRowDiffInv m R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hij_val : (i : ℕ) < (j : ℕ) := hij
    have him : (i : ℕ) + 1 < m := by have := j.isLt; omega
    let i' : Fin m := ⟨(i : ℕ) + 1, him⟩
    have hii' : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; simp only [i'] at this; omega
    rw [sum_univ_eq_add hii']
    · have hi'j : i' ≤ j := hij
      have h1 : stripRowDiff m R i i = 1 := by
        rw [stripRowDiff_apply, ite_eq_left rfl]
      have h2 : stripRowDiffInv m R i j = 1 := by
        rw [stripRowDiffInv_apply, ite_eq_left hij.le]
      have h3 : stripRowDiff m R i i' = -1 := by
        rw [stripRowDiff_apply, ite_eq_right (by change (i : ℕ) ≠ (i : ℕ) + 1; omega),
          ite_eq_left (by change (i : ℕ) + 1 = (i : ℕ) + 1; rfl)]
      have h4 : stripRowDiffInv m R i' j = 1 := by
        rw [stripRowDiffInv_apply, ite_eq_left hi'j]
      rw [ite_eq_right (fun h ↦ absurd h hij.ne), h1, h2, h3, h4]
      simp
    · intro k hki hki'
      simp [stripRowDiff_apply, show (i : ℕ) ≠ (k : ℕ) from fun h ↦ hki (Fin.ext h.symm),
        show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hki' (Fin.ext h)]
  · rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [stripRowDiff_apply, ite_eq_left rfl, stripRowDiffInv_apply, ite_eq_left le_rfl, mul_one]
    · intro k _ hki
      by_cases hki_le : k ≤ i
      · have hklt : (k : ℕ) < (i : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne hki_le hki)
        simp [stripRowDiff_apply, show (i : ℕ) ≠ (k : ℕ) from fun h ↦ hki (Fin.ext h.symm),
          show (k : ℕ) ≠ (i : ℕ) + 1 from by omega]
      · simp [stripRowDiffInv_apply, hki_le]
    · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem
  · rw [ite_eq_right (fun h ↦ absurd h hij.ne')]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k ≤ j
    · have hklt : (k : ℕ) < (i : ℕ) := lt_of_le_of_lt hkj hij
      simp [stripRowDiff_apply, show (i : ℕ) ≠ (k : ℕ) from by omega,
        show (k : ℕ) ≠ (i : ℕ) + 1 from by omega]
    · simp [stripRowDiffInv_apply, hkj]

private lemma isUpperTriangular_stripRowDiff (m : ℕ) (R : Type*) [Ring R] :
    (stripRowDiff m R).IsUpperTriangular := by
  intro i j hij
  have hlt : (j : ℕ) < (i : ℕ) := hij
  rw [stripRowDiff_apply]; split_ifs <;> first | rfl | omega

/-- The row-difference operator `stripRowDiff m R` has determinant `1`. -/
theorem det_stripRowDiff (m : ℕ) (R : Type*) [CommRing R] :
    (stripRowDiff m R).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_stripRowDiff m R)]
  exact Finset.prod_eq_one fun i _ ↦ by simp

end RowDiff

section TridiagDef

variable {R : Type*} [Ring R]

/-- The `m × m` tridiagonalized strip matrix obtained by multiplying `deutschStripMatrix m z` on
the left by `stripRowDiff m R`: diagonal `1 + z` on rows `0, …, m - 2` and `1` on row `m - 1`,
superdiagonal `-(1 + z)`, subdiagonal `-z`, and `0` elsewhere. -/
def deutschTridiagMatrix (m : ℕ) (z : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    if (i : ℕ) = j then if (i : ℕ) + 1 < m then 1 + z else 1
    else if (j : ℕ) = (i : ℕ) + 1 then -(1 + z)
    else if (i : ℕ) = (j : ℕ) + 1 then -z
    else 0

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschTridiagMatrix`. -/
theorem deutschTridiagMatrix_def (m : ℕ) (z : R) :
    deutschTridiagMatrix m z =
      Matrix.of fun i j : Fin m ↦
        if (i : ℕ) = j then if (i : ℕ) + 1 < m then 1 + z else 1
        else if (j : ℕ) = (i : ℕ) + 1 then -(1 + z)
        else if (i : ℕ) = (j : ℕ) + 1 then -z
        else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2108_12797.deutschTridiagMatrix`. -/
@[simp, grind =]
theorem deutschTridiagMatrix_apply (m : ℕ) (z : R) (i j : Fin m) :
    deutschTridiagMatrix m z i j =
      if (i : ℕ) = j then if (i : ℕ) + 1 < m then 1 + z else 1
      else if (j : ℕ) = (i : ℕ) + 1 then -(1 + z)
      else if (i : ℕ) = (j : ℕ) + 1 then -z
      else 0 := rfl

/-- Left multiplication by `stripRowDiff m R` tridiagonalizes `deutschStripMatrix m z` into
`deutschTridiagMatrix m z`. -/
theorem stripRowDiff_mul_deutschStripMatrix (m : ℕ) (z : R) :
    stripRowDiff m R * deutschStripMatrix m z = deutschTridiagMatrix m z := by
  ext i j
  rw [Matrix.mul_apply, deutschTridiagMatrix_apply]
  by_cases hi : (i : ℕ) + 1 < m
  · let i' : Fin m := ⟨(i : ℕ) + 1, hi⟩
    have hii' : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; simp only [i'] at this; omega
    rw [sum_univ_eq_add hii']
    · have h1 : stripRowDiff m R i i = 1 := by rw [stripRowDiff_apply, ite_eq_left rfl]
      have h2 : stripRowDiff m R i i' = -1 := by
        rw [stripRowDiff_apply, ite_eq_right (by change (i : ℕ) ≠ (i : ℕ) + 1; omega),
          ite_eq_left (by change (i : ℕ) + 1 = (i : ℕ) + 1; rfl)]
      rw [h1, h2, one_mul, neg_one_mul, ite_eq_left hi]
      rw [deutschStripMatrix_apply, deutschStripMatrix_apply]
      have hi'_val : (i' : ℕ) = (i : ℕ) + 1 := rfl
      rw [hi'_val]
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
      · by_cases hij1 : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hij,
            ite_eq_left hij1.symm, ite_eq_right (by omega), ite_eq_left hij1]
          simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hij,
            ite_eq_right (Ne.symm hij1), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_right hij1, ite_eq_right (by omega)]
          simp
      · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_right (by omega), ite_eq_left (by omega)]
        simp
      · by_cases hij1 : (i : ℕ) = (j : ℕ) + 1
        · rw [ite_eq_right (by omega), ite_eq_left hij1, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left hij1]
          simp
        · rw [ite_eq_right (by omega), ite_eq_right hij1, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hij1]
          simp
    · intro k hki hki'
      simp [stripRowDiff_apply, show (i : ℕ) ≠ (k : ℕ) from fun h ↦ hki (Fin.ext h.symm),
        show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hki' (Fin.ext h)]
  · rw [Finset.sum_eq_single i]
    · simp only [stripRowDiff_apply, ↓reduceIte, one_mul, hi, deutschStripMatrix_apply]
      split_ifs <;> first | rfl | omega
    · intro k _ hki
      simp [stripRowDiff_apply, show (i : ℕ) ≠ (k : ℕ) from fun h ↦ hki (Fin.ext h.symm),
        show (k : ℕ) ≠ (i : ℕ) + 1 from by omega]
    · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem

/-- Entrywise ring-homomorphism naturality for `deutschStripMatrix`. -/
@[simp]
theorem map_deutschStripMatrix {S : Type*} [Ring S] (f : R →+* S) (m : ℕ) (z : R) :
    (deutschStripMatrix m z).map f = deutschStripMatrix m (f z) := by
  ext i j; rw [Matrix.map_apply, deutschStripMatrix_apply, deutschStripMatrix_apply]
  split_ifs <;> simp

end TridiagDef

/-! ### 2. Determinant $D_m$: Base Cases, Recurrence, and Closed Forms -/

section StripDet

variable {R : Type*} [CommRing R]

/-- `deutschStripMatrix m z` and its tridiagonalization `deutschTridiagMatrix m z` have the same
determinant. -/
theorem det_deutschStripMatrix_eq_det_deutschTridiagMatrix (m : ℕ) (z : R) :
    (deutschStripMatrix m z).det = (deutschTridiagMatrix m z).det := by
  rw [← stripRowDiff_mul_deutschStripMatrix, Matrix.det_mul, det_stripRowDiff, one_mul]

/-- Determinant of the `0 × 0` strip matrix (`D_0 = 1`). -/
theorem det_deutschStripMatrix_zero (z : R) : (deutschStripMatrix 0 z).det = 1 :=
  Matrix.det_fin_zero

/-- Determinant of the `1 × 1` strip matrix (`D_1 = 1`). -/
theorem det_deutschStripMatrix_one (z : R) : (deutschStripMatrix 1 z).det = 1 := by
  rw [Matrix.det_fin_one, deutschStripMatrix_diag]

/-- Determinant of the `2 × 2` strip matrix (`D_2 = 1 - z ^ 2`). -/
theorem det_deutschStripMatrix_two (z : R) : (deutschStripMatrix 2 z).det = 1 - z ^ 2 := by
  rw [Matrix.det_fin_two]; simp [deutschStripMatrix_apply]; ring

private lemma submatrix_succ_zero_deutschTridiagMatrix (m : ℕ) (z : R) :
    (deutschTridiagMatrix (m + 2) z).submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
      deutschTridiagMatrix (m + 1) z := by
  ext i j
  rw [Matrix.submatrix_apply, Fin.zero_succAbove, deutschTridiagMatrix_apply,
    deutschTridiagMatrix_apply]
  simp only [Fin.val_succ]; split_ifs <;> first | rfl | omega

private lemma submatrix_succ_one_submatrix_deutschTridiagMatrix (m : ℕ) (z : R) :
    ((deutschTridiagMatrix (m + 2) z).submatrix Fin.succ
        (1 : Fin (m + 2)).succAbove).submatrix (0 : Fin (m + 1)).succAbove Fin.succ =
      deutschTridiagMatrix m z := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.zero_succAbove,
    deutschTridiagMatrix_apply, deutschTridiagMatrix_apply]
  have hsucc : ((1 : Fin (m + 2)).succAbove j.succ : ℕ) = (j : ℕ) + 2 := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by change 1 ≤ (j : ℕ) + 1; omega)]; simp
  simp only [Fin.val_succ, hsucc]; split_ifs <;> first | rfl | omega

/-- Three-term recurrence for the strip matrix determinant:
`D_{m + 2} = (1 + z) * D_{m + 1} - z * (1 + z) * D_m`. -/
theorem det_deutschStripMatrix_add_two (m : ℕ) (z : R) :
    (deutschStripMatrix (m + 2) z).det =
      (1 + z) * (deutschStripMatrix (m + 1) z).det -
        z * (1 + z) * (deutschStripMatrix m z).det := by
  rw [det_deutschStripMatrix_eq_det_deutschTridiagMatrix (m + 2),
    det_deutschStripMatrix_eq_det_deutschTridiagMatrix (m + 1),
    det_deutschStripMatrix_eq_det_deutschTridiagMatrix m,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail :
      (∑ x : Fin m, (-1 : R) ^ ((x.succ.succ : Fin (m + 2)) : ℕ) *
          deutschTridiagMatrix (m + 2) z 0 x.succ.succ *
          ((deutschTridiagMatrix (m + 2) z).submatrix Fin.succ x.succ.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hx : deutschTridiagMatrix (m + 2) z 0 x.succ.succ = 0 := by
        rw [deutschTridiagMatrix_apply,
          ite_eq_right (by change ((0 : Fin (m + 2)) : ℕ) ≠ (x : ℕ) + 2; simp),
          ite_eq_right (by change (x.succ.succ : ℕ) ≠ ((0 : Fin (m + 2)) : ℕ) + 1; simp),
          ite_eq_right (by change ((0 : Fin (m + 2)) : ℕ) ≠ (x.succ.succ : ℕ) + 1; simp)]
      rw [hx, mul_zero, zero_mul]
  have h00 : deutschTridiagMatrix (m + 2) z 0 0 = 1 + z := by
    rw [deutschTridiagMatrix_apply]; simp
  have h01 : deutschTridiagMatrix (m + 2) z 0 (0 : Fin (m + 1)).succ = -(1 + z) := by
    rw [deutschTridiagMatrix_apply]; simp
  have h10 : (1 : Fin (m + 2)).succAbove 0 = 0 := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change (0 : ℕ) < 1; omega)]; simp
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (deutschTridiagMatrix (m + 2) z).submatrix Fin.succ (1 : Fin (m + 2)).succAbove
  have hB : B.det = -z * (deutschTridiagMatrix m z).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hBtail :
        (∑ i : Fin m, (-1 : R) ^ (i.succ : ℕ) * B i.succ 0 *
          (B.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hi : B i.succ 0 = 0 := by
          simp only [B, Matrix.submatrix_apply, h10, deutschTridiagMatrix_apply]
          rw [ite_eq_right (by change (i.succ.succ : ℕ) ≠ ((0 : Fin (m + 2)) : ℕ); simp),
            ite_eq_right (by change ((0 : Fin (m + 2)) : ℕ) ≠ (i.succ.succ : ℕ) + 1; simp),
            ite_eq_right (by change (i.succ.succ : ℕ) ≠ ((0 : Fin (m + 2)) : ℕ) + 1; simp)]
        rw [hi, mul_zero, zero_mul]
    have hB0 : B 0 0 = -z := by
      simp only [B, Matrix.submatrix_apply, h10, deutschTridiagMatrix_apply]; simp
    rw [hBtail, add_zero, hB0, submatrix_succ_one_submatrix_deutschTridiagMatrix]; simp
  rw [htail, add_zero, h00, h01, submatrix_succ_zero_deutschTridiagMatrix]
  change (-1 : R) ^ (0 : ℕ) * (1 + z) * (deutschTridiagMatrix (m + 1) z).det +
      (-1 : R) ^ ((0 : Fin (m + 1)).succ : ℕ) * (-(1 + z)) * B.det = _
  rw [hB]; simp only [pow_zero, one_mul, Fin.succ_zero_eq_one, Fin.val_one, pow_one]; ring

/-- Parametrized three-term recurrence for `D_m` under `z * (1 + v + v ^ 2) = v`:
`(1 + v + v ^ 2) ^ 2 * D_{m + 2} - (1 + v + v ^ 2) * (1 + v) ^ 2 * D_{m + 1} +
v * (1 + v) ^ 2 * D_m = 0`. -/
theorem det_deutschStripMatrix_rec_param (m : ℕ) {v z : R} (hz : z * (1 + v + v ^ 2) = v) :
    (1 + v + v ^ 2) ^ 2 * (deutschStripMatrix (m + 2) z).det -
        (1 + v + v ^ 2) * (1 + v) ^ 2 * (deutschStripMatrix (m + 1) z).det +
        v * (1 + v) ^ 2 * (deutschStripMatrix m z).det = 0 := by
  rw [det_deutschStripMatrix_add_two]
  have h1 : (1 + z) * (1 + v + v ^ 2) = (1 + v) ^ 2 := by
    calc (1 + z) * (1 + v + v ^ 2) = (1 + v + v ^ 2) + z * (1 + v + v ^ 2) := by ring
      _ = (1 + v) ^ 2 := by rw [hz]; ring
  calc
    (1 + v + v ^ 2) ^ 2 *
        ((1 + z) * (deutschStripMatrix (m + 1) z).det -
          z * (1 + z) * (deutschStripMatrix m z).det) -
        (1 + v + v ^ 2) * (1 + v) ^ 2 * (deutschStripMatrix (m + 1) z).det +
        v * (1 + v) ^ 2 * (deutschStripMatrix m z).det
      = (1 + v + v ^ 2) * ((1 + z) * (1 + v + v ^ 2) - (1 + v) ^ 2) *
          (deutschStripMatrix (m + 1) z).det -
          ((z * (1 + v + v ^ 2)) * ((1 + z) * (1 + v + v ^ 2)) - v * (1 + v) ^ 2) *
          (deutschStripMatrix m z).det := by ring
    _ = 0 := by rw [h1, hz]; ring

/-- Division-free closed form for `D_m` over any commutative ring `R` satisfying
`z * (1 + v + v ^ 2) = v`. -/
theorem det_deutschStripMatrix_mul_param (m : ℕ) {v z : R} (hz : z * (1 + v + v ^ 2) = v) :
    (1 + v) * (1 + v + v ^ 2) ^ m * (1 - v) * (deutschStripMatrix m z).det =
      (1 + v) ^ m * (1 - v ^ (m + 2)) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [det_deutschStripMatrix_zero]; ring
  | one => rw [det_deutschStripMatrix_one]; ring
  | more k ih0 ih1 =>
    have hrec := det_deutschStripMatrix_rec_param k hz
    have hstep :
        (1 + v + v ^ 2) ^ 2 * (deutschStripMatrix (k + 2) z).det =
          (1 + v + v ^ 2) * (1 + v) ^ 2 * (deutschStripMatrix (k + 1) z).det -
            v * (1 + v) ^ 2 * (deutschStripMatrix k z).det := by
      calc (1 + v + v ^ 2) ^ 2 * (deutschStripMatrix (k + 2) z).det
          = ((1 + v + v ^ 2) ^ 2 * (deutschStripMatrix (k + 2) z).det -
              (1 + v + v ^ 2) * (1 + v) ^ 2 * (deutschStripMatrix (k + 1) z).det +
              v * (1 + v) ^ 2 * (deutschStripMatrix k z).det) +
              (1 + v + v ^ 2) * (1 + v) ^ 2 * (deutschStripMatrix (k + 1) z).det -
              v * (1 + v) ^ 2 * (deutschStripMatrix k z).det := by ring
        _ = _ := by rw [hrec]; ring
    calc
      (1 + v) * (1 + v + v ^ 2) ^ (k + 2) * (1 - v) * (deutschStripMatrix (k + 2) z).det
        = (1 + v) * (1 + v + v ^ 2) ^ k * (1 - v) *
            ((1 + v + v ^ 2) ^ 2 * (deutschStripMatrix (k + 2) z).det) := by ring
      _ = (1 + v) ^ 2 *
            ((1 + v) * (1 + v + v ^ 2) ^ (k + 1) * (1 - v) *
              (deutschStripMatrix (k + 1) z).det) -
            v * (1 + v) ^ 2 *
            ((1 + v) * (1 + v + v ^ 2) ^ k * (1 - v) * (deutschStripMatrix k z).det) := by
          rw [hstep]; ring
      _ = (1 + v) ^ 2 * ((1 + v) ^ (k + 1) * (1 - v ^ (k + 3))) -
            v * (1 + v) ^ 2 * ((1 + v) ^ k * (1 - v ^ (k + 2))) := by rw [ih1, ih0]
      _ = (1 + v) ^ (k + 2) * (1 - v ^ (k + 4)) := by ring

/-- Units form of `D_m` over any commutative ring `R` where `1 + v`, `1 - v`, and `1 + v + v ^ 2`
are units. -/
theorem det_deutschStripMatrix_units (m : ℕ) {v z : R} (hz : z * (1 + v + v ^ 2) = v)
    {uAdd uSub uTri : Rˣ} (huAdd : (uAdd : R) = 1 + v) (huSub : (uSub : R) = 1 - v)
    (huTri : (uTri : R) = 1 + v + v ^ 2) :
    (deutschStripMatrix m z).det =
      ((uAdd ^ ((m : ℤ) - 1) : Rˣ) : R) * ((uTri ^ (-(m : ℤ)) : Rˣ) : R) *
        (1 - v ^ (m + 2)) * (↑uSub⁻¹ : R) := by
  have hu : ((uAdd : R) * (uTri : R) ^ m * (uSub : R)) * (deutschStripMatrix m z).det =
      (uAdd : R) ^ m * (1 - v ^ (m + 2)) := by
    simpa [huAdd, huSub, huTri] using det_deutschStripMatrix_mul_param m hz
  have htri_inv : (↑(uTri ^ m)⁻¹ : R) * (uTri : R) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcancel :
      (deutschStripMatrix m z).det =
        (↑uAdd⁻¹ : R) * (↑(uTri ^ m)⁻¹ : R) * (↑uSub⁻¹ : R) *
          ((uAdd : R) ^ m * (1 - v ^ (m + 2))) := by
    calc (deutschStripMatrix m z).det
        = ((↑uAdd⁻¹ : R) * (uAdd : R)) * ((↑(uTri ^ m)⁻¹ : R) * (uTri : R) ^ m) *
            ((↑uSub⁻¹ : R) * (uSub : R)) * (deutschStripMatrix m z).det := by
          rw [htri_inv]; simp
      _ = (↑uAdd⁻¹ : R) * (↑(uTri ^ m)⁻¹ : R) * (↑uSub⁻¹ : R) *
            (((uAdd : R) * (uTri : R) ^ m * (uSub : R)) * (deutschStripMatrix m z).det) := by
          ring
      _ = (↑uAdd⁻¹ : R) * (↑(uTri ^ m)⁻¹ : R) * (↑uSub⁻¹ : R) *
            ((uAdd : R) ^ m * (1 - v ^ (m + 2))) := by rw [hu]
  rw [hcancel]
  have hadd : (↑uAdd⁻¹ : R) * (uAdd : R) ^ m = ((uAdd ^ ((m : ℤ) - 1) : Rˣ) : R) := by
    have hzadd : (uAdd⁻¹ * uAdd ^ (m : ℤ) : Rˣ) = uAdd ^ ((m : ℤ) - 1) := by
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
    simpa [Units.val_mul] using congrArg (fun x : Rˣ ↦ (x : R)) hzadd
  have htri : (↑(uTri ^ m)⁻¹ : R) = ((uTri ^ (-(m : ℤ)) : Rˣ) : R) := by simp [zpow_neg]
  rw [← hadd, ← htri]; ring

/-- Field fraction form of `D_m` (`main.tex`, Section 3):
`D_m = ((1 + v) ^ (m - 1) / (1 + v + v ^ 2) ^ m) * ((1 - v ^ (m + 2)) / (1 - v))`. -/
theorem det_deutschStripMatrix_div {K : Type*} [Field K] (m : ℕ) {v z : K}
    (hv1 : 1 - v ≠ 0) (hv2 : 1 + v ≠ 0) (hv3 : 1 + v + v ^ 2 ≠ 0)
    (hz : z = v / (1 + v + v ^ 2)) :
    (deutschStripMatrix m z).det =
      (1 + v) ^ ((m : ℤ) - 1) / (1 + v + v ^ 2) ^ m * ((1 - v ^ (m + 2)) / (1 - v)) := by
  have hz' : z * (1 + v + v ^ 2) = v := by rw [hz, div_mul_cancel₀ _ hv3]
  have h := det_deutschStripMatrix_units m hz'
    (uAdd := Units.mk0 (1 + v) hv2) (uSub := Units.mk0 (1 - v) hv1)
    (uTri := Units.mk0 (1 + v + v ^ 2) hv3) rfl rfl rfl
  rw [h]; simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_neg, zpow_natCast,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, div_eq_mul_inv]; ring

end StripDet

/-! ### 3. Explicit Strip Solution $\varphi_j$ and Cramer Determinants $D(m; t, j)$ -/

section StripSolUnits

variable {R : Type*} [CommRing R]

/-- Explicit units-form solution vector `φ_j` to `deutschStripMatrix m z *ᵥ φ = Pi.single ⟨t, ht⟩ 1`
under `z * (1 + v + v ^ 2) = v`, with `uAdd = 1 + v`, `uSub = 1 - v`, and
`uCyc = 1 - v ^ (m + 2)`. -/
def deutschStripSolUnits (m t : ℕ) (v : R) (uAdd uSub uCyc : Rˣ) (j : Fin m) : R :=
  if (j : ℕ) < t then
    ((uAdd ^ ((t : ℤ) - j - 2) : Rˣ) : R) * (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) *
      (1 + v + v ^ 2) * (↑uSub⁻¹ : R) * (↑uCyc⁻¹ : R)
  else
    v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) *
      (↑uSub⁻¹ : R) * ((uAdd ^ (-((j : ℤ) - t + 2)) : Rˣ) : R) * (↑uCyc⁻¹ : R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschStripSolUnits`. -/
theorem deutschStripSolUnits_def (m t : ℕ) (v : R) (uAdd uSub uCyc : Rˣ) (j : Fin m) :
    deutschStripSolUnits m t v uAdd uSub uCyc j =
      if (j : ℕ) < t then
        ((uAdd ^ ((t : ℤ) - j - 2) : Rˣ) : R) * (1 - v ^ ((j : ℕ) + 1)) * v *
          (1 - v ^ (m - t)) * (1 + v + v ^ 2) * (↑uSub⁻¹ : R) * (↑uCyc⁻¹ : R)
      else
        v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) *
          (↑uSub⁻¹ : R) * ((uAdd ^ (-((j : ℤ) - t + 2)) : Rˣ) : R) * (↑uCyc⁻¹ : R) := rfl

/-- Evaluation of `deutschStripSolUnits` for `j.1 < t`. -/
theorem deutschStripSolUnits_lt {m : ℕ} (t : ℕ) (v : R) (uAdd uSub uCyc : Rˣ)
    {j : Fin m} (hj : (j : ℕ) < t) :
    deutschStripSolUnits m t v uAdd uSub uCyc j =
      ((uAdd ^ ((t : ℤ) - j - 2) : Rˣ) : R) * (1 - v ^ ((j : ℕ) + 1)) * v *
        (1 - v ^ (m - t)) * (1 + v + v ^ 2) * (↑uSub⁻¹ : R) * (↑uCyc⁻¹ : R) := by
  rw [deutschStripSolUnits_def, ite_eq_left hj]

/-- Evaluation of `deutschStripSolUnits` for `t ≤ j.1`. -/
theorem deutschStripSolUnits_ge {m : ℕ} (t : ℕ) (v : R) (uAdd uSub uCyc : Rˣ)
    {j : Fin m} (hj : t ≤ (j : ℕ)) :
    deutschStripSolUnits m t v uAdd uSub uCyc j =
      v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) *
        (↑uSub⁻¹ : R) * ((uAdd ^ (-((j : ℤ) - t + 2)) : Rˣ) : R) * (↑uCyc⁻¹ : R) := by
  rw [deutschStripSolUnits_def, ite_eq_right (Nat.not_lt.mpr hj)]

private lemma deutschTridiagMatrix_eq_zero {m : ℕ} (z : R) {i j : Fin m}
    (h1 : (i : ℕ) ≠ j) (h2 : (j : ℕ) ≠ (i : ℕ) + 1) (h3 : (i : ℕ) ≠ (j : ℕ) + 1) :
    deutschTridiagMatrix m z i j = 0 := by
  rw [deutschTridiagMatrix_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma deutschTridiagMatrix_mulVec_apply (m : ℕ) (z : R) (x : Fin m → R) (i : Fin m) :
    (deutschTridiagMatrix m z *ᵥ x) i =
      (if h0 : 0 < (i : ℕ) then -z * x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      (if h1 : (i : ℕ) + 1 < m then (1 + z) * x i - (1 + z) * x ⟨(i : ℕ) + 1, h1⟩ else x i) := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h0 : 0 < (i : ℕ) <;> by_cases h1 : (i : ℕ) + 1 < m
  · let im1 : Fin m := ⟨(i : ℕ) - 1, by omega⟩
    let ip1 : Fin m := ⟨(i : ℕ) + 1, h1⟩
    have hi1 : i ≠ im1 := fun h ↦ by have := congrArg Fin.val h; simp only [im1] at this; omega
    have hi2 : i ≠ ip1 := fun h ↦ by have := congrArg Fin.val h; simp only [ip1] at this; omega
    have h12 : im1 ≠ ip1 := fun h ↦ by
      have := congrArg Fin.val h; simp only [im1, ip1] at this; omega
    rw [sum_univ_eq_add_three hi1.symm h12 hi2, dite_eq_left h0, dite_eq_left h1]
    · have e1 : deutschTridiagMatrix m z i im1 = -z := by
        rw [deutschTridiagMatrix_apply, ite_eq_right (by change (i : ℕ) ≠ (i : ℕ) - 1; omega),
          ite_eq_right (by change (i : ℕ) - 1 ≠ (i : ℕ) + 1; omega),
          ite_eq_left (by change (i : ℕ) = (i : ℕ) - 1 + 1; omega)]
      have e2 : deutschTridiagMatrix m z i i = 1 + z := by
        rw [deutschTridiagMatrix_apply, ite_eq_left rfl, ite_eq_left h1]
      have e3 : deutschTridiagMatrix m z i ip1 = -(1 + z) := by
        rw [deutschTridiagMatrix_apply, ite_eq_right (by change (i : ℕ) ≠ (i : ℕ) + 1; omega),
          ite_eq_left (by change (i : ℕ) + 1 = (i : ℕ) + 1; rfl)]
      rw [e1, e2, e3]; ring
    · intro j hj1 hj2 hj3
      rw [deutschTridiagMatrix_eq_zero z (fun h ↦ hj2 (Fin.ext h.symm))
        (fun h ↦ hj3 (Fin.ext h)) (fun h ↦ hj1 (Fin.ext (by simp [im1]; omega))), zero_mul]
  · let im1 : Fin m := ⟨(i : ℕ) - 1, by omega⟩
    have hi1 : i ≠ im1 := fun h ↦ by have := congrArg Fin.val h; simp only [im1] at this; omega
    rw [sum_univ_eq_add hi1.symm, dite_eq_left h0, dite_eq_right h1]
    · have e1 : deutschTridiagMatrix m z i im1 = -z := by
        rw [deutschTridiagMatrix_apply, ite_eq_right (by change (i : ℕ) ≠ (i : ℕ) - 1; omega),
          ite_eq_right (by change (i : ℕ) - 1 ≠ (i : ℕ) + 1; omega),
          ite_eq_left (by change (i : ℕ) = (i : ℕ) - 1 + 1; omega)]
      have e2 : deutschTridiagMatrix m z i i = 1 := by
        rw [deutschTridiagMatrix_apply, ite_eq_left rfl, ite_eq_right h1]
      rw [e1, e2]; ring
    · intro j hj1 hj2
      rw [deutschTridiagMatrix_eq_zero z (fun h ↦ hj2 (Fin.ext h.symm))
        (by omega) (fun h ↦ hj1 (Fin.ext (by simp [im1]; omega))), zero_mul]
  · let ip1 : Fin m := ⟨(i : ℕ) + 1, h1⟩
    have hi2 : i ≠ ip1 := fun h ↦ by have := congrArg Fin.val h; simp only [ip1] at this; omega
    rw [sum_univ_eq_add hi2, dite_eq_right h0, dite_eq_left h1]
    · have e2 : deutschTridiagMatrix m z i i = 1 + z := by
        rw [deutschTridiagMatrix_apply, ite_eq_left rfl, ite_eq_left h1]
      have e3 : deutschTridiagMatrix m z i ip1 = -(1 + z) := by
        rw [deutschTridiagMatrix_apply, ite_eq_right (by change (i : ℕ) ≠ (i : ℕ) + 1; omega),
          ite_eq_left (by change (i : ℕ) + 1 = (i : ℕ) + 1; rfl)]
      rw [e2, e3]; ring
    · intro j hj2 hj3
      rw [deutschTridiagMatrix_eq_zero z (fun h ↦ hj2 (Fin.ext h.symm))
        (fun h ↦ hj3 (Fin.ext h)) (by omega), zero_mul]
  · rw [Finset.sum_eq_single i, dite_eq_right h0, dite_eq_right h1]
    · rw [deutschTridiagMatrix_apply, ite_eq_left rfl, ite_eq_right h1, zero_add, one_mul]
    · intro j _ hji
      rw [deutschTridiagMatrix_eq_zero z (fun h ↦ hji (Fin.ext h.symm)) (by omega) (by omega),
        zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem

private def stripSolPoly (m t : ℕ) (v : R) (j : ℕ) : R :=
  if j < t then
    (1 + v) ^ (m + t - j) * (1 - v ^ (j + 1)) * v * (1 - v ^ (m - t)) * (1 + v + v ^ 2)
  else
    (1 + v) ^ (m + t - j) * v ^ (j - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) *
      (1 + v + v ^ 2)

private lemma stripSolUnits_eq_scale (m t : ℕ) (v : R) {uAdd uSub uCyc : Rˣ}
    (huAdd : (uAdd : R) = 1 + v) (j : Fin m) :
    ((uAdd ^ (m + 2) * uSub * uCyc : Rˣ) : R) * deutschStripSolUnits m t v uAdd uSub uCyc j =
      stripSolPoly m t v j := by
  have hj_lt : (j : ℕ) < m := j.isLt
  have hsub : (uSub : R) * (↑uSub⁻¹ : R) = 1 := by simp
  have hcyc : (uCyc : R) * (↑uCyc⁻¹ : R) = 1 := by simp
  by_cases hjt : (j : ℕ) < t
  · rw [deutschStripSolUnits_lt t v uAdd uSub uCyc hjt, stripSolPoly, ite_eq_left hjt]
    have hadd : ((uAdd ^ (m + 2) : Rˣ) : R) * ((uAdd ^ ((t : ℤ) - j - 2) : Rˣ) : R) =
        (1 + v) ^ (m + t - (j : ℕ)) := by
      rw [← zpow_natCast uAdd (m + 2), ← Units.val_mul, ← zpow_add,
        show ((m + 2 : ℕ) : ℤ) + ((t : ℤ) - j - 2) = ((m + t - (j : ℕ) : ℕ) : ℤ) by omega,
        zpow_natCast, Units.val_pow_eq_pow_val, huAdd]
    calc ((uAdd ^ (m + 2) * uSub * uCyc : Rˣ) : R) *
          (((uAdd ^ ((t : ℤ) - j - 2) : Rˣ) : R) * (1 - v ^ ((j : ℕ) + 1)) * v *
            (1 - v ^ (m - t)) * (1 + v + v ^ 2) * (↑uSub⁻¹ : R) * (↑uCyc⁻¹ : R))
        = (((uAdd ^ (m + 2) : Rˣ) : R) * ((uAdd ^ ((t : ℤ) - j - 2) : Rˣ) : R)) *
            ((uSub : R) * (↑uSub⁻¹ : R)) * ((uCyc : R) * (↑uCyc⁻¹ : R)) *
            (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) * (1 + v + v ^ 2) := by
          simp only [Units.val_mul]; ring
      _ = _ := by rw [hadd, hsub, hcyc, mul_one, mul_one]
  · have htj : t ≤ (j : ℕ) := Nat.not_lt.mp hjt
    rw [deutschStripSolUnits_ge t v uAdd uSub uCyc htj, stripSolPoly, ite_eq_right hjt]
    have hadd : ((uAdd ^ (m + 2) : Rˣ) : R) * ((uAdd ^ (-((j : ℤ) - t + 2)) : Rˣ) : R) =
        (1 + v) ^ (m + t - (j : ℕ)) := by
      rw [← zpow_natCast uAdd (m + 2), ← Units.val_mul, ← zpow_add,
        show ((m + 2 : ℕ) : ℤ) + -((j : ℤ) - t + 2) = ((m + t - (j : ℕ) : ℕ) : ℤ) by omega,
        zpow_natCast, Units.val_pow_eq_pow_val, huAdd]
    calc ((uAdd ^ (m + 2) * uSub * uCyc : Rˣ) : R) *
          (v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) *
            (↑uSub⁻¹ : R) * ((uAdd ^ (-((j : ℤ) - t + 2)) : Rˣ) : R) * (↑uCyc⁻¹ : R))
        = (((uAdd ^ (m + 2) : Rˣ) : R) * ((uAdd ^ (-((j : ℤ) - t + 2)) : Rˣ) : R)) *
            ((uSub : R) * (↑uSub⁻¹ : R)) * ((uCyc : R) * (↑uCyc⁻¹ : R)) *
            v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) *
            (1 + v + v ^ 2) := by
          simp only [Units.val_mul]; ring
      _ = _ := by rw [hadd, hsub, hcyc, mul_one, mul_one]

private lemma stripSolPoly_prev_le {m t : ℕ} {v z : R} (hz : z * (1 + v + v ^ 2) = v)
    {n : ℕ} (hn : n ≤ t) :
    (if 0 < n then -z * stripSolPoly m t v (n - 1) else 0) =
      -(1 + v) ^ (m + t - n + 1) * v ^ 2 * (1 - v ^ n) * (1 - v ^ (m - t)) := by
  by_cases h0 : 0 < n
  · rw [ite_eq_left h0, stripSolPoly, ite_eq_left (by omega),
      show m + t - (n - 1) = m + t - n + 1 from by omega,
      show n - 1 + 1 = n from by omega]
    calc -z * ((1 + v) ^ (m + t - n + 1) * (1 - v ^ n) * v * (1 - v ^ (m - t)) *
          (1 + v + v ^ 2))
        = -(z * (1 + v + v ^ 2)) * (1 + v) ^ (m + t - n + 1) *
            (1 - v ^ n) * v * (1 - v ^ (m - t)) := by ring
      _ = _ := by rw [hz]; ring
  · rw [ite_eq_right h0, show n = 0 from by omega]; simp

private lemma stripSolPoly_mulVec_lt {m t : ℕ} {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) {i : ℕ} (hit : i + 1 < t) :
    (if 0 < i then -z * stripSolPoly m t v (i - 1) else 0) +
        ((1 + z) * stripSolPoly m t v i - (1 + z) * stripSolPoly m t v (i + 1)) = 0 := by
  have h1z : (1 + z) * (1 + v + v ^ 2) = (1 + v) ^ 2 := by
    calc (1 + z) * (1 + v + v ^ 2) = (1 + v + v ^ 2) + z * (1 + v + v ^ 2) := by ring
      _ = (1 + v) ^ 2 := by rw [hz]; ring
  rw [stripSolPoly_prev_le hz (by omega)]
  simp only [stripSolPoly, ite_eq_left (by omega : i < t), ite_eq_left hit]
  let p := m + t - i - 1
  have hex0 : m + t - (i + 1) = p := by simp only [p]; omega
  have hex1 : m + t - i = p + 1 := by simp only [p]; omega
  have hex2 : m + t - i + 1 = p + 2 := by simp only [p]; omega
  calc
    -(1 + v) ^ (m + t - i + 1) * v ^ 2 * (1 - v ^ i) * (1 - v ^ (m - t)) +
        ((1 + z) * ((1 + v) ^ (m + t - i) * (1 - v ^ (i + 1)) * v * (1 - v ^ (m - t)) *
            (1 + v + v ^ 2)) -
          (1 + z) * ((1 + v) ^ (m + t - (i + 1)) * (1 - v ^ (i + 1 + 1)) * v *
            (1 - v ^ (m - t)) * (1 + v + v ^ 2)))
      = -(1 + v) ^ (m + t - i + 1) * v ^ 2 * (1 - v ^ i) * (1 - v ^ (m - t)) +
          ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ (m + t - i) * (1 - v ^ (i + 1)) * v *
            (1 - v ^ (m - t)) -
          ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ (m + t - (i + 1)) *
            (1 - v ^ (i + 2)) * v * (1 - v ^ (m - t)) := by ring
    _ = 0 := by
        rw [h1z, hex2, hex1, hex0, pow_add _ p 1, pow_add _ p 2, pow_add _ i 1, pow_add _ i 2]
        ring

private lemma stripSolPoly_mulVec_pred {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) {i : ℕ} (heq1 : i + 1 = t) :
    (if 0 < i then -z * stripSolPoly m t v (i - 1) else 0) +
        ((1 + z) * stripSolPoly m t v i - (1 + z) * stripSolPoly m t v (i + 1)) =
      -((1 + v) ^ (m + 2) * (1 - v) * (1 - v ^ (m + 2))) := by
  have h1z : (1 + z) * (1 + v + v ^ 2) = (1 + v) ^ 2 := by
    calc (1 + z) * (1 + v + v ^ 2) = (1 + v + v ^ 2) + z * (1 + v + v ^ 2) := by ring
      _ = (1 + v) ^ 2 := by rw [hz]; ring
  rw [stripSolPoly_prev_le hz (by omega), show m + t - i + 1 = m + 2 from by omega]
  simp only [stripSolPoly, ite_eq_left (by omega : i < t), heq1,
    ite_eq_right (show ¬t < t by omega), Nat.sub_self, pow_zero, mul_one]
  have hm_eq : m + 2 = i + 3 + (m - t) := by omega
  calc
    -(1 + v) ^ (m + 2) * v ^ 2 * (1 - v ^ i) * (1 - v ^ (m - t)) +
        ((1 + z) * ((1 + v) ^ (m + t - i) * (1 - v ^ t) * v * (1 - v ^ (m - t)) *
            (1 + v + v ^ 2)) -
          (1 + z) * ((1 + v) ^ (m + t - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - t)) *
            (1 + v + v ^ 2)))
      = -(1 + v) ^ (m + 2) * v ^ 2 * (1 - v ^ i) * (1 - v ^ (m - t)) +
          ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ (m + 1) * (1 - v ^ (i + 1)) * v *
            (1 - v ^ (m - t)) -
          ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ m * (1 - v ^ (i + 3)) *
            (1 - v ^ (m - t + 1)) := by
        rw [← heq1, show m + (i + 1) - i = m + 1 from by omega,
          show m + (i + 1) - (i + 1) = m from by omega, show i + 1 + 2 = i + 3 from by omega,
          show 1 + m - (i + 1) = m - (i + 1) + 1 from by omega]; ring
    _ = -((1 + v) ^ (m + 2) * (1 - v) * (1 - v ^ (m + 2))) := by
        rw [h1z, pow_add _ m 2, pow_add _ m 1, pow_add _ i 3, pow_add _ i 1,
          pow_add _ (m - t) 1, show v ^ (m + 2) = v ^ i * v ^ 3 * v ^ (m - t) from by
            rw [hm_eq, pow_add, pow_add]]
        ring

private lemma stripSolPoly_mulVec_eq {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) :
    (if 0 < t then -z * stripSolPoly m t v (t - 1) else 0) +
        (if t + 1 < m then (1 + z) * stripSolPoly m t v t - (1 + z) * stripSolPoly m t v (t + 1)
         else stripSolPoly m t v t) =
      (1 + v) ^ (m + 2) * (1 - v) * (1 - v ^ (m + 2)) := by
  have h1z : (1 + z) * (1 + v + v ^ 2) = (1 + v) ^ 2 := by
    calc (1 + z) * (1 + v + v ^ 2) = (1 + v + v ^ 2) + z * (1 + v + v ^ 2) := by ring
      _ = (1 + v) ^ 2 := by rw [hz]; ring
  rw [stripSolPoly_prev_le hz le_rfl, show m + t - t + 1 = m + 1 from by omega]
  by_cases h1 : t + 1 < m
  · rw [ite_eq_left h1]
    simp only [stripSolPoly, ite_eq_right (show ¬t < t by omega),
      ite_eq_right (show ¬t + 1 < t by omega), Nat.sub_self, pow_zero,
      show t + 1 - t = 1 from by omega, pow_one, mul_one]
    let q := m - 1
    have hmq : m = q + 1 := by simp only [q]; omega
    calc
      -(1 + v) ^ (m + 1) * v ^ 2 * (1 - v ^ t) * (1 - v ^ (m - t)) +
          ((1 + z) * ((1 + v) ^ (m + t - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - t)) *
              (1 + v + v ^ 2)) -
            (1 + z) * ((1 + v) ^ (m + t - (t + 1)) * v * (1 - v ^ (t + 2)) *
              (1 - v ^ (1 + m - (t + 1))) * (1 + v + v ^ 2)))
        = -(1 + v) ^ (q + 2) * v ^ 2 * (1 - v ^ t) * (1 - v ^ (m - t)) +
            ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ (q + 1) * (1 - v ^ (t + 2)) *
              (1 - v ^ (m - t + 1)) -
            ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ q * v * (1 - v ^ (t + 2)) *
              (1 - v ^ (m - t)) := by
          rw [show m + t - t = m from by omega, show m + t - (t + 1) = q from by omega,
            show 1 + m - t = m - t + 1 from by omega,
            show 1 + m - (t + 1) = m - t from by omega, hmq]; ring
      _ = (1 + v) ^ (m + 2) * (1 - v) * (1 - v ^ (m + 2)) := by
          rw [h1z, show m + 2 = t + 2 + (m - t) from by omega,
            show t + 2 + (m - t) = q + 3 from by omega,
            pow_add _ q 1, pow_add _ q 2, pow_add _ q 3, pow_add _ (m - t) 1, pow_add _ t 2,
            show v ^ (q + 3) = v ^ (t + 2) * v ^ (m - t) from by
              rw [← pow_add, show t + 2 + (m - t) = q + 3 from by omega]]; ring
  · have hm : m = t + 1 := by omega
    rw [ite_eq_right h1]
    simp only [stripSolPoly, ite_eq_right (show ¬t < t by omega), Nat.sub_self, pow_zero,
      mul_one, hm, show t + 1 - t = 1 from by omega, show t + 1 + t - t = t + 1 from by omega,
      show 1 + (t + 1) - t = 2 from by omega, pow_one]
    rw [show (t + 1) + 2 = t + 3 from by omega, pow_add _ t 3, pow_add _ t 2,
      pow_add _ (t + 1) 1]
    ring

private lemma stripSolPoly_mulVec_gt {m t : ℕ} {v z : R} (hz : z * (1 + v + v ^ 2) = v)
    {i : ℕ} (hi_lt : i < m) (hti : t < i) :
    (if 0 < i then -z * stripSolPoly m t v (i - 1) else 0) +
        (if i + 1 < m then (1 + z) * stripSolPoly m t v i - (1 + z) * stripSolPoly m t v (i + 1)
         else stripSolPoly m t v i) = 0 := by
  have h1z : (1 + z) * (1 + v + v ^ 2) = (1 + v) ^ 2 := by
    calc (1 + z) * (1 + v + v ^ 2) = (1 + v + v ^ 2) + z * (1 + v + v ^ 2) := by ring
      _ = (1 + v) ^ 2 := by rw [hz]; ring
  have h0 : 0 < i := by omega
  have hprev : (if 0 < i then -z * stripSolPoly m t v (i - 1) else 0) =
      -(1 + v) ^ (m + t - i + 1) * v ^ (i - t) * (1 - v ^ (t + 2)) * (1 - v ^ (2 + m - i)) := by
    rw [ite_eq_left h0, stripSolPoly, ite_eq_right (by omega),
      show m + t - (i - 1) = m + t - i + 1 from by omega,
      show i - 1 - t = i - t - 1 from by omega,
      show 1 + m - (i - 1) = 2 + m - i from by omega]
    calc -z * ((1 + v) ^ (m + t - i + 1) * v ^ (i - t - 1) * (1 - v ^ (t + 2)) *
          (1 - v ^ (2 + m - i)) * (1 + v + v ^ 2))
        = -(z * (1 + v + v ^ 2)) * (1 + v) ^ (m + t - i + 1) * v ^ (i - t - 1) *
            (1 - v ^ (t + 2)) * (1 - v ^ (2 + m - i)) := by ring
      _ = -(1 + v) ^ (m + t - i + 1) * (v ^ (i - t - 1) * v) *
            (1 - v ^ (t + 2)) * (1 - v ^ (2 + m - i)) := by rw [hz]; ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i - t)]
  rw [hprev]
  by_cases h1 : i + 1 < m
  · rw [ite_eq_left h1]
    simp only [stripSolPoly, ite_eq_right (show ¬i < t by omega),
      ite_eq_right (show ¬i + 1 < t by omega)]
    let p := m + t - i - 1
    have hex0 : m + t - (i + 1) = p := by simp only [p]; omega
    have hex1 : m + t - i = p + 1 := by simp only [p]; omega
    have hex2 : m + t - i + 1 = p + 2 := by simp only [p]; omega
    calc
      -(1 + v) ^ (m + t - i + 1) * v ^ (i - t) * (1 - v ^ (t + 2)) * (1 - v ^ (2 + m - i)) +
          ((1 + z) * ((1 + v) ^ (m + t - i) * v ^ (i - t) * (1 - v ^ (t + 2)) *
              (1 - v ^ (1 + m - i)) * (1 + v + v ^ 2)) -
            (1 + z) * ((1 + v) ^ (m + t - (i + 1)) * v ^ (i + 1 - t) *
              (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - (i + 1))) * (1 + v + v ^ 2)))
        = -(1 + v) ^ (m + t - i + 1) * v ^ (i - t) * (1 - v ^ (t + 2)) *
            (1 - v ^ (2 + m - i)) +
            ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ (m + t - i) * v ^ (i - t) *
              (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - i)) -
            ((1 + z) * (1 + v + v ^ 2)) * (1 + v) ^ (m + t - (i + 1)) *
              v ^ (i + 1 - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - (i + 1))) := by ring
      _ = 0 := by
          rw [h1z, hex2, hex1, hex0, show i + 1 - t = (i - t) + 1 from by omega,
            show 2 + m - i = (m - i) + 2 from by omega,
            show 1 + m - i = (m - i) + 1 from by omega,
            show 1 + m - (i + 1) = m - i from by omega,
            pow_add _ p 1, pow_add _ p 2, pow_add _ (m - i) 2, pow_add _ (m - i) 1,
            pow_add _ (i - t) 1]
          ring
  · have hm : m = i + 1 := by omega
    rw [ite_eq_right h1]
    simp only [stripSolPoly, ite_eq_right (show ¬i < t by omega), hm,
      show i + 1 + t - i = t + 1 from by omega, show 1 + (i + 1) - i = 2 from by omega,
      show 2 + (i + 1) - i = 3 from by omega]
    rw [show t + 1 + 1 = t + 2 from rfl, pow_add _ (t + 1) 1]
    ring

private lemma deutschTridiagMatrix_mulVec_stripSolPoly {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) (i : Fin m) :
    (deutschTridiagMatrix m z *ᵥ fun k : Fin m ↦ stripSolPoly m t v k) i =
      (1 + v) ^ (m + 2) * (1 - v) * (1 - v ^ (m + 2)) *
        (stripRowDiff m R *ᵥ Pi.single ⟨t, ht⟩ 1) i := by
  rw [deutschTridiagMatrix_mulVec_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    stripRowDiff_apply]
  change (if 0 < (i : ℕ) then -z * stripSolPoly m t v ((i : ℕ) - 1) else 0) +
      (if (i : ℕ) + 1 < m then (1 + z) * stripSolPoly m t v i -
          (1 + z) * stripSolPoly m t v ((i : ℕ) + 1)
       else stripSolPoly m t v i) = _
  have hi_lt : (i : ℕ) < m := i.isLt
  by_cases hit : (i : ℕ) + 1 < t
  · have h1 : (i : ℕ) + 1 < m := by omega
    rw [ite_eq_left h1, ite_eq_right (show (i : ℕ) ≠ t by omega),
      ite_eq_right (show t ≠ (i : ℕ) + 1 by omega), mul_zero]
    exact stripSolPoly_mulVec_lt hz hit
  · by_cases heq1 : (i : ℕ) + 1 = t
    · have h1 : (i : ℕ) + 1 < m := by omega
      rw [ite_eq_left h1, ite_eq_right (show (i : ℕ) ≠ t by omega), ite_eq_left heq1.symm]
      simpa [mul_neg_one] using stripSolPoly_mulVec_pred ht hz heq1
    · by_cases heq : (i : ℕ) = t
      · rw [ite_eq_left heq, mul_one]
        simpa only [heq] using stripSolPoly_mulVec_eq ht hz
      · have hti : t < (i : ℕ) := by omega
        rw [ite_eq_right (show (i : ℕ) ≠ t by omega),
          ite_eq_right (show t ≠ (i : ℕ) + 1 by omega), mul_zero]
        exact stripSolPoly_mulVec_gt hz hi_lt hti

/-- `deutschStripSolUnits` satisfies the tridiagonalized strip equation
`deutschTridiagMatrix m z *ᵥ φ = stripRowDiff m R *ᵥ Pi.single ⟨t, ht⟩ 1`. -/
theorem deutschTridiagMatrix_mulVec_deutschStripSolUnits {m t : ℕ} (ht : t < m)
    {v z : R} (hz : z * (1 + v + v ^ 2) = v) {uAdd uSub uCyc : Rˣ}
    (huAdd : (uAdd : R) = 1 + v) (huSub : (uSub : R) = 1 - v)
    (huCyc : (uCyc : R) = 1 - v ^ (m + 2)) :
    deutschTridiagMatrix m z *ᵥ deutschStripSolUnits m t v uAdd uSub uCyc =
      stripRowDiff m R *ᵥ Pi.single ⟨t, ht⟩ 1 := by
  let U : Rˣ := uAdd ^ (m + 2) * uSub * uCyc
  have hscaled :
      (U : R) • (deutschTridiagMatrix m z *ᵥ deutschStripSolUnits m t v uAdd uSub uCyc) =
        (U : R) • (stripRowDiff m R *ᵥ Pi.single ⟨t, ht⟩ 1) := by
    rw [← Matrix.mulVec_smul]
    ext i
    have hvec : ((U : R) • deutschStripSolUnits m t v uAdd uSub uCyc) =
        fun k : Fin m ↦ stripSolPoly m t v k := by
      ext k; exact stripSolUnits_eq_scale m t v huAdd k
    rw [hvec, deutschTridiagMatrix_mulVec_stripSolPoly ht hz i, Pi.smul_apply, smul_eq_mul]
    simp only [U, Units.val_mul, Units.val_pow_eq_pow_val, huAdd, huSub, huCyc]
  have hinv := congrArg ((↑U⁻¹ : R) • ·) hscaled
  simpa [smul_smul] using hinv

/-- `deutschStripSolUnits` solves the strip matrix equation
`deutschStripMatrix m z *ᵥ φ = Pi.single ⟨t, ht⟩ 1`. -/
theorem deutschStripMatrix_mulVec_deutschStripSolUnits {m t : ℕ} (ht : t < m)
    {v z : R} (hz : z * (1 + v + v ^ 2) = v) {uAdd uSub uCyc : Rˣ}
    (huAdd : (uAdd : R) = 1 + v) (huSub : (uSub : R) = 1 - v)
    (huCyc : (uCyc : R) = 1 - v ^ (m + 2)) :
    deutschStripMatrix m z *ᵥ deutschStripSolUnits m t v uAdd uSub uCyc =
      Pi.single ⟨t, ht⟩ 1 := by
  have htri := deutschTridiagMatrix_mulVec_deutschStripSolUnits ht hz huAdd huSub huCyc
  rw [← stripRowDiff_mul_deutschStripMatrix, ← Matrix.mulVec_mulVec] at htri
  have h := congrArg (stripRowDiffInv m R *ᵥ ·) htri
  rw [Matrix.mulVec_mulVec, stripRowDiffInv_mul_stripRowDiff, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, stripRowDiffInv_mul_stripRowDiff, Matrix.one_mulVec] at h
  exact h

/-- Uniqueness of the strip system solution in the units regime. -/
theorem eq_deutschStripSolUnits_of_mulVec_eq {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) {uAdd uSub uCyc : Rˣ}
    (huAdd : (uAdd : R) = 1 + v) (huSub : (uSub : R) = 1 - v)
    (huCyc : (uCyc : R) = 1 - v ^ (m + 2)) {x : Fin m → R}
    (hx : deutschStripMatrix m z *ᵥ x = Pi.single ⟨t, ht⟩ 1) :
    x = deutschStripSolUnits m t v uAdd uSub uCyc := by
  have hdiff : deutschStripMatrix m z *ᵥ (x - deutschStripSolUnits m t v uAdd uSub uCyc) = 0 := by
    rw [Matrix.mulVec_sub, hx,
      deutschStripMatrix_mulVec_deutschStripSolUnits ht hz huAdd huSub huCyc, sub_self]
  have hadj := congrArg ((deutschStripMatrix m z).adjugate *ᵥ ·) hdiff
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj
  have hdet :
      ((1 + v) * (1 + v + v ^ 2) ^ m * (1 - v)) * (deutschStripMatrix m z).det =
        ((uAdd ^ m * uCyc : Rˣ) : R) := by
    simpa [huAdd, huCyc] using det_deutschStripMatrix_mul_param m hz
  have hdet_inv :
      ((1 + v) * (1 + v + v ^ 2) ^ m * (1 - v) * (↑(uAdd ^ m * uCyc)⁻¹ : R)) *
          (deutschStripMatrix m z).det = 1 := by
    calc ((1 + v) * (1 + v + v ^ 2) ^ m * (1 - v) * (↑(uAdd ^ m * uCyc)⁻¹ : R)) *
            (deutschStripMatrix m z).det
        = (((1 + v) * (1 + v + v ^ 2) ^ m * (1 - v)) * (deutschStripMatrix m z).det) *
            (↑(uAdd ^ m * uCyc)⁻¹ : R) := by ring
      _ = ((uAdd ^ m * uCyc : Rˣ) : R) * (↑(uAdd ^ m * uCyc)⁻¹ : R) := by rw [hdet]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hscale := congrArg (((1 + v) * (1 + v + v ^ 2) ^ m * (1 - v) *
    (↑(uAdd ^ m * uCyc)⁻¹ : R)) • ·) hadj
  rw [smul_smul, hdet_inv, one_smul, smul_zero] at hscale
  exact sub_eq_zero.mp hscale

/-- Cramer determinant product formula via `Matrix.cramer_eq_adjugate_mulVec` and
`Matrix.adjugate_mul`: `det (A.updateCol j e_t) = det A * φ_j`. -/
theorem det_updateCol_deutschStripMatrix_eq_det_mul_deutschStripSolUnits {m t : ℕ}
    (ht : t < m) {v z : R} (hz : z * (1 + v + v ^ 2) = v) {uAdd uSub uCyc : Rˣ}
    (huAdd : (uAdd : R) = 1 + v) (huSub : (uSub : R) = 1 - v)
    (huCyc : (uCyc : R) = 1 - v ^ (m + 2)) (j : Fin m) :
    ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
      (deutschStripMatrix m z).det * deutschStripSolUnits m t v uAdd uSub uCyc j := by
  have hcr :
      Matrix.cramer (deutschStripMatrix m z) (Pi.single ⟨t, ht⟩ 1) =
        (deutschStripMatrix m z).det • deutschStripSolUnits m t v uAdd uSub uCyc := by
    rw [Matrix.cramer_eq_adjugate_mulVec,
      ← deutschStripMatrix_mulVec_deutschStripSolUnits ht hz huAdd huSub huCyc,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [Matrix.cramer_apply, smul_eq_mul] using congrFun hcr j

end StripSolUnits

section StripSolDiv

variable {K : Type*} [Field K]

/-- Explicit field-division solution vector `φ_j` to
`deutschStripMatrix m z *ᵥ φ = Pi.single ⟨t, ht⟩ 1` under `z = v / (1 + v + v ^ 2)`
(`main.tex`, Section 3). -/
def deutschStripSolDiv (m t : ℕ) (v : K) (j : Fin m) : K :=
  if (j : ℕ) < t then
    (1 + v) ^ ((t : ℤ) - j - 2) * (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) *
      (1 + v + v ^ 2) / ((1 - v) * (1 - v ^ (m + 2)))
  else
    v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) /
      ((1 - v) * (1 + v) ^ ((j : ℕ) - t + 2) * (1 - v ^ (m + 2)))

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschStripSolDiv`. -/
theorem deutschStripSolDiv_def (m t : ℕ) (v : K) (j : Fin m) :
    deutschStripSolDiv m t v j =
      if (j : ℕ) < t then
        (1 + v) ^ ((t : ℤ) - j - 2) * (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) *
          (1 + v + v ^ 2) / ((1 - v) * (1 - v ^ (m + 2)))
      else
        v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) /
          ((1 - v) * (1 + v) ^ ((j : ℕ) - t + 2) * (1 - v ^ (m + 2))) := rfl

/-- Evaluation of `deutschStripSolDiv` for `j.1 < t`. -/
theorem deutschStripSolDiv_lt {m : ℕ} (t : ℕ) (v : K) {j : Fin m} (hj : (j : ℕ) < t) :
    deutschStripSolDiv m t v j =
      (1 + v) ^ ((t : ℤ) - j - 2) * (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) *
        (1 + v + v ^ 2) / ((1 - v) * (1 - v ^ (m + 2))) := by
  rw [deutschStripSolDiv_def, ite_eq_left hj]

/-- Evaluation of `deutschStripSolDiv` for `t ≤ j.1`. -/
theorem deutschStripSolDiv_ge {m : ℕ} (t : ℕ) (v : K) {j : Fin m} (hj : t ≤ (j : ℕ)) :
    deutschStripSolDiv m t v j =
      v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) /
        ((1 - v) * (1 + v) ^ ((j : ℕ) - t + 2) * (1 - v ^ (m + 2))) := by
  rw [deutschStripSolDiv_def, ite_eq_right (Nat.not_lt.mpr hj)]

private lemma deutschStripSolDiv_eq_units {m : ℕ} (t : ℕ) {v : K}
    (hv1 : 1 - v ≠ 0) (hv2 : 1 + v ≠ 0) (hv4 : 1 - v ^ (m + 2) ≠ 0) :
    deutschStripSolDiv m t v =
      deutschStripSolUnits m t v
        (Units.mk0 (1 + v) hv2) (Units.mk0 (1 - v) hv1) (Units.mk0 (1 - v ^ (m + 2)) hv4) := by
  ext j
  by_cases hj : (j : ℕ) < t
  · rw [deutschStripSolDiv_lt t v hj, deutschStripSolUnits_lt t v _ _ _ hj]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val,
      div_eq_mul_inv, mul_inv]; ring
  · have hj' : t ≤ (j : ℕ) := Nat.not_lt.mp hj
    rw [deutschStripSolDiv_ge t v hj', deutschStripSolUnits_ge t v _ _ _ hj']
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val,
      div_eq_mul_inv, mul_inv, zpow_neg]
    rw [show ((j : ℤ) - t + 2) = (((j : ℕ) - t + 2 : ℕ) : ℤ) from by omega, zpow_natCast]; ring

/-- Over any field `K` with nonvanishing denominators, `deutschStripSolDiv m t v` solves the strip
system `deutschStripMatrix m z *ᵥ φ = Pi.single ⟨t, ht⟩ 1`. -/
theorem deutschStripMatrix_mulVec_deutschStripSolDiv {m t : ℕ} (ht : t < m) {v z : K}
    (hv1 : 1 - v ≠ 0) (hv2 : 1 + v ≠ 0) (hv3 : 1 + v + v ^ 2 ≠ 0)
    (hv4 : 1 - v ^ (m + 2) ≠ 0) (hz : z = v / (1 + v + v ^ 2)) :
    deutschStripMatrix m z *ᵥ deutschStripSolDiv m t v = Pi.single ⟨t, ht⟩ 1 := by
  have hz' : z * (1 + v + v ^ 2) = v := by rw [hz, div_mul_cancel₀ _ hv3]
  rw [deutschStripSolDiv_eq_units t hv1 hv2 hv4]
  exact deutschStripMatrix_mulVec_deutschStripSolUnits ht hz' rfl rfl rfl

/-- Uniqueness of the strip system solution over a field `K`. -/
theorem eq_deutschStripSolDiv_of_mulVec_eq {m t : ℕ} (ht : t < m) {v z : K}
    (hv1 : 1 - v ≠ 0) (hv2 : 1 + v ≠ 0) (hv3 : 1 + v + v ^ 2 ≠ 0)
    (hv4 : 1 - v ^ (m + 2) ≠ 0) (hz : z = v / (1 + v + v ^ 2)) {x : Fin m → K}
    (hx : deutschStripMatrix m z *ᵥ x = Pi.single ⟨t, ht⟩ 1) :
    x = deutschStripSolDiv m t v := by
  have hz' : z * (1 + v + v ^ 2) = v := by rw [hz, div_mul_cancel₀ _ hv3]
  rw [deutschStripSolDiv_eq_units t hv1 hv2 hv4]
  exact eq_deutschStripSolUnits_of_mulVec_eq ht hz' rfl rfl rfl hx

end StripSolDiv

section CramerDets

variable {R : Type*} [CommRing R]

private lemma prod_scale_col (m : ℕ) (j : Fin m) (a : R) :
    (∏ k : Fin m, (if k = j then (1 : R) else a)) = a ^ (m - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, one_mul]
  have hprod : (∏ k ∈ Finset.univ.erase j, (if k = j then (1 : R) else a)) =
      ∏ _k ∈ Finset.univ.erase j, a :=
    Finset.prod_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_erase.mp hk).1
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

private def scaledUpdateColStripMatrix (m t : ℕ) (ht : t < m) (j : Fin m) (v : R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c : Fin m ↦
    if c = j then (Pi.single ⟨t, ht⟩ (1 : R) : Fin m → R) r
    else if (r : ℕ) = c then 1 + v + v ^ 2
    else if (r : ℕ) = (c : ℕ) + 1 ∨ (r : ℕ) < c then -v
    else 0

private lemma updateCol_deutschStripMatrix_mul_diag {m t : ℕ} (ht : t < m) (j : Fin m)
    {v z : R} (hz : z * (1 + v + v ^ 2) = v) :
    ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)) *
        Matrix.diagonal (fun k ↦ if k = j then 1 else 1 + v + v ^ 2) =
      scaledUpdateColStripMatrix m t ht j v := by
  ext r c
  rw [Matrix.mul_diagonal, scaledUpdateColStripMatrix, Matrix.of_apply]
  by_cases hcj : c = j
  · simp [hcj]
  · simp only [hcj, ↓reduceIte, Matrix.updateCol_ne hcj, deutschStripMatrix_apply]
    by_cases h1 : (r : ℕ) = c
    · simp [h1]
    · by_cases h2 : (r : ℕ) = (c : ℕ) + 1
      · simp [h2, neg_mul, hz]
      · by_cases h3 : (r : ℕ) < c
        · simp [h2, h3, neg_mul, hz]
        · simp [h2, h3]

private lemma map_scaledUpdateColStripMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (m t : ℕ) (ht : t < m) (j : Fin m) (v : R) :
    (scaledUpdateColStripMatrix m t ht j v).map f = scaledUpdateColStripMatrix m t ht j (f v) := by
  ext r c; simp only [Matrix.map_apply, scaledUpdateColStripMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · simp only [Pi.single_apply]; split_ifs <;> simp
  · simp
  · simp
  · simp

private lemma fracRing_poly_ne_zero (m : ℕ) :
    let ι : Polynomial ℤ →+* FractionRing (Polynomial ℤ) := algebraMap _ _
    let X_F : FractionRing (Polynomial ℤ) := ι Polynomial.X
    1 + X_F ≠ 0 ∧ 1 - X_F ≠ 0 ∧ 1 + X_F + X_F ^ 2 ≠ 0 ∧ 1 - X_F ^ (m + 2) ≠ 0 := by
  let P := Polynomial ℤ
  let F := FractionRing P
  let ι : P →+* F := algebraMap P F
  have hinj : Function.Injective ι := IsFractionRing.injective P F
  have hne_eval2 {p : P} (hp : p.eval 2 ≠ 0) : ι p ≠ 0 := fun h0 ↦
    hp (by rw [hinj (h0.trans (RingHom.map_zero ι).symm), Polynomial.eval_zero])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hev : (1 + Polynomial.X : P).eval 2 ≠ 0 := by
      rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]; decide
    simpa using hne_eval2 hev
  · have hev : (1 - Polynomial.X : P).eval 2 ≠ 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]; decide
    simpa using hne_eval2 hev
  · have hev : (1 + Polynomial.X + Polynomial.X ^ 2 : P).eval 2 ≠ 0 := by
      rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X]
      decide
    simpa using hne_eval2 hev
  · have hpow : (4 : ℤ) ≤ 2 ^ (m + 2) := by
      rw [pow_add]; have h1 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); linarith
    have hev : (1 - Polynomial.X ^ (m + 2) : P).eval 2 ≠ 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
      omega
    simpa using hne_eval2 hev

private lemma fracRing_det_scaled_eq {m t : ℕ} (ht : t < m) (j : Fin m) :
    let F := FractionRing (Polynomial ℤ)
    let ι : Polynomial ℤ →+* F := algebraMap _ _
    let X_F : F := ι Polynomial.X
    let z_F : F := X_F / (1 + X_F + X_F ^ 2)
    ι ((scaledUpdateColStripMatrix m t ht j Polynomial.X).det) =
      (deutschStripMatrix m z_F).det * deutschStripSolDiv m t X_F j *
        (1 + X_F + X_F ^ 2) ^ (m - 1) := by
  let P := Polynomial ℤ
  let F := FractionRing P
  let ι : P →+* F := algebraMap P F
  let X_F : F := ι Polynomial.X
  obtain ⟨hvAdd, hvSub, hvTri, hvCyc⟩ := fracRing_poly_ne_zero m
  let z_F : F := X_F / (1 + X_F + X_F ^ 2)
  have hz_F : z_F * (1 + X_F + X_F ^ 2) = X_F := div_mul_cancel₀ _ hvTri
  have hcr :
      ((deutschStripMatrix m z_F).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
        (deutschStripMatrix m z_F).det * deutschStripSolDiv m t X_F j := by
    rw [deutschStripSolDiv_eq_units t hvSub hvAdd hvCyc]
    exact det_updateCol_deutschStripMatrix_eq_det_mul_deutschStripSolUnits ht hz_F rfl rfl rfl j
  have hscale := congrArg Matrix.det (updateCol_deutschStripMatrix_mul_diag ht j hz_F)
  rw [Matrix.det_mul, Matrix.det_diagonal, prod_scale_col] at hscale
  have hmap : ι ((scaledUpdateColStripMatrix m t ht j Polynomial.X).det) =
      (scaledUpdateColStripMatrix m t ht j X_F).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_scaledUpdateColStripMatrix]
  dsimp only
  rw [hmap, ← hscale, hcr]

private lemma det_scaledUpdateColStripMatrix_lt_poly {m t : ℕ} (ht : t < m) {j : Fin m}
    (hj : (j : ℕ) < t) :
    (1 - Polynomial.X : Polynomial ℤ) ^ 2 *
        (scaledUpdateColStripMatrix m t ht j Polynomial.X).det =
      (1 + Polynomial.X) ^ (t + m - (j : ℕ) - 3) * (1 - Polynomial.X ^ ((j : ℕ) + 1)) *
        Polynomial.X * (1 - Polynomial.X ^ (m - t)) := by
  let P := Polynomial ℤ
  let F := FractionRing P
  let ι : P →+* F := algebraMap P F
  apply IsFractionRing.injective P F
  let X_F : F := ι Polynomial.X
  obtain ⟨hvAdd0, hvSub0, hvTri0, hvCyc0⟩ := fracRing_poly_ne_zero m
  have hvAdd : 1 + X_F ≠ 0 := hvAdd0
  have hvSub : 1 - X_F ≠ 0 := hvSub0
  have hvTri : 1 + X_F + X_F ^ 2 ≠ 0 := hvTri0
  have hvCyc : 1 - X_F ^ (m + 2) ≠ 0 := hvCyc0
  let z_F : F := X_F / (1 + X_F + X_F ^ 2)
  have hdet := det_deutschStripMatrix_div m hvSub hvAdd hvTri (rfl : z_F = _)
  have hsol := deutschStripSolDiv_lt t X_F hj
  have hscaled := fracRing_det_scaled_eq ht j
  have hadd : (1 + X_F) ^ ((m : ℤ) - 1) * (1 + X_F) ^ ((t : ℤ) - j - 2) =
      (1 + X_F) ^ (t + m - (j : ℕ) - 3) := by
    rw [← zpow_add₀ hvAdd,
      show ((m : ℤ) - 1) + ((t : ℤ) - j - 2) = ((t + m - (j : ℕ) - 3 : ℕ) : ℤ) by omega,
      zpow_natCast]
  have htri : (1 + X_F + X_F ^ 2) ^ m =
      (1 + X_F + X_F ^ 2) * (1 + X_F + X_F ^ 2) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [map_mul, map_pow, map_sub, map_one, hscaled, hdet, hsol]
  calc
    (1 - X_F) ^ 2 *
        ((((1 + X_F) ^ ((m : ℤ) - 1) / (1 + X_F + X_F ^ 2) ^ m *
            ((1 - X_F ^ (m + 2)) / (1 - X_F))) *
          ((1 + X_F) ^ ((t : ℤ) - j - 2) * (1 - X_F ^ ((j : ℕ) + 1)) * X_F *
            (1 - X_F ^ (m - t)) * (1 + X_F + X_F ^ 2) / ((1 - X_F) * (1 - X_F ^ (m + 2))))) *
          (1 + X_F + X_F ^ 2) ^ (m - 1))
      = ((1 + X_F) ^ ((m : ℤ) - 1) * (1 + X_F) ^ ((t : ℤ) - j - 2)) *
          (1 - X_F ^ ((j : ℕ) + 1)) * X_F * (1 - X_F ^ (m - t)) := by
        rw [htri]; field_simp [hvSub, hvTri, hvCyc]
    _ = ι ((1 + Polynomial.X) ^ (t + m - (j : ℕ) - 3) * (1 - Polynomial.X ^ ((j : ℕ) + 1)) *
          Polynomial.X * (1 - Polynomial.X ^ (m - t))) := by
        rw [hadd]; simp [X_F]

private lemma det_scaledUpdateColStripMatrix_ge_poly {m t : ℕ} (ht : t < m) {j : Fin m}
    (hj : t ≤ (j : ℕ)) :
    (1 - Polynomial.X : Polynomial ℤ) ^ 2 * (1 + Polynomial.X) ^ 2 *
        (scaledUpdateColStripMatrix m t ht j Polynomial.X).det =
      Polynomial.X ^ ((j : ℕ) - t) * (1 - Polynomial.X ^ (t + 2)) *
        (1 - Polynomial.X ^ (1 + m - j)) * (1 + Polynomial.X) ^ (m - 1 + t - j) := by
  let P := Polynomial ℤ
  let F := FractionRing P
  let ι : P →+* F := algebraMap P F
  apply IsFractionRing.injective P F
  let X_F : F := ι Polynomial.X
  obtain ⟨hvAdd0, hvSub0, hvTri0, hvCyc0⟩ := fracRing_poly_ne_zero m
  have hvAdd : 1 + X_F ≠ 0 := hvAdd0
  have hvSub : 1 - X_F ≠ 0 := hvSub0
  have hvTri : 1 + X_F + X_F ^ 2 ≠ 0 := hvTri0
  have hvCyc : 1 - X_F ^ (m + 2) ≠ 0 := hvCyc0
  let z_F : F := X_F / (1 + X_F + X_F ^ 2)
  have hdet := det_deutschStripMatrix_div m hvSub hvAdd hvTri (rfl : z_F = _)
  have hsol := deutschStripSolDiv_ge t X_F hj
  have hscaled := fracRing_det_scaled_eq ht j
  have hadd : (1 + X_F) ^ (2 : ℕ) * (1 + X_F) ^ ((m : ℤ) - 1) / (1 + X_F) ^ ((j : ℕ) - t + 2) =
      (1 + X_F) ^ (m - 1 + t - j) := by
    have hj_le : (j : ℕ) ≤ m - 1 := by omega
    rw [← zpow_natCast (1 + X_F) 2, ← zpow_natCast (1 + X_F) ((j : ℕ) - t + 2),
      ← zpow_add₀ hvAdd, ← zpow_sub₀ hvAdd,
      show ((2 : ℕ) : ℤ) + ((m : ℤ) - 1) - (((j : ℕ) - t + 2 : ℕ) : ℤ) =
        ((m - 1 + t - (j : ℕ) : ℕ) : ℤ) by omega,
      zpow_natCast]
  have htri : (1 + X_F + X_F ^ 2) ^ m =
      (1 + X_F + X_F ^ 2) * (1 + X_F + X_F ^ 2) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_add, map_one, hscaled, hdet, hsol]
  calc
    (1 - X_F) ^ 2 * (1 + X_F) ^ 2 *
        ((((1 + X_F) ^ ((m : ℤ) - 1) / (1 + X_F + X_F ^ 2) ^ m *
            ((1 - X_F ^ (m + 2)) / (1 - X_F))) *
          (X_F ^ ((j : ℕ) - t) * (1 - X_F ^ (t + 2)) * (1 - X_F ^ (1 + m - j)) *
            (1 + X_F + X_F ^ 2) /
            ((1 - X_F) * (1 + X_F) ^ ((j : ℕ) - t + 2) * (1 - X_F ^ (m + 2))))) *
          (1 + X_F + X_F ^ 2) ^ (m - 1))
      = X_F ^ ((j : ℕ) - t) * (1 - X_F ^ (t + 2)) * (1 - X_F ^ (1 + m - j)) *
          ((1 + X_F) ^ 2 * (1 + X_F) ^ ((m : ℤ) - 1) / (1 + X_F) ^ ((j : ℕ) - t + 2)) := by
        rw [htri]; field_simp [hvAdd, hvSub, hvTri, hvCyc]
    _ = ι (Polynomial.X ^ ((j : ℕ) - t) * (1 - Polynomial.X ^ (t + 2)) *
          (1 - Polynomial.X ^ (1 + m - j)) * (1 + Polynomial.X) ^ (m - 1 + t - j)) := by
        rw [hadd]; simp [X_F]

/-- Division-free Cramer determinant `D(m; t, j)` for `j.1 < t` over any commutative ring `R`
satisfying `z * (1 + v + v ^ 2) = v`. -/
theorem det_updateCol_deutschStripMatrix_mul_param_lt {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) {j : Fin m} (hj : (j : ℕ) < t) :
    (1 - v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1) *
        ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
      (1 + v) ^ (t + m - (j : ℕ) - 3) * (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) := by
  let ev : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) v
  have hpoly := congrArg ev (det_scaledUpdateColStripMatrix_lt_poly ht hj)
  have hmap : ev ((scaledUpdateColStripMatrix m t ht j Polynomial.X).det) =
      (scaledUpdateColStripMatrix m t ht j v).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_scaledUpdateColStripMatrix]; simp [ev]
  have hscale := congrArg Matrix.det (updateCol_deutschStripMatrix_mul_diag ht j hz)
  rw [Matrix.det_mul, Matrix.det_diagonal, prod_scale_col] at hscale
  simp only [map_mul, map_pow, map_sub, map_add, map_one, hmap, ← hscale] at hpoly
  calc (1 - v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1) *
        ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det
      = (1 - v) ^ 2 *
          (((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det *
            (1 + v + v ^ 2) ^ (m - 1)) := by ring
    _ = (1 + v) ^ (t + m - (j : ℕ) - 3) * (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) := by
        simpa [ev, mul_assoc] using hpoly

/-- Division-free Cramer determinant `D(m; t, j)` for `t ≤ j.1` over any commutative ring `R`
satisfying `z * (1 + v + v ^ 2) = v`. -/
theorem det_updateCol_deutschStripMatrix_mul_param_ge {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) {j : Fin m} (hj : t ≤ (j : ℕ)) :
    (1 - v) ^ 2 * (1 + v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1) *
        ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
      v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) *
        (1 + v) ^ (m - 1 + t - j) := by
  let ev : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) v
  have hpoly := congrArg ev (det_scaledUpdateColStripMatrix_ge_poly ht hj)
  have hmap : ev ((scaledUpdateColStripMatrix m t ht j Polynomial.X).det) =
      (scaledUpdateColStripMatrix m t ht j v).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_scaledUpdateColStripMatrix]; simp [ev]
  have hscale := congrArg Matrix.det (updateCol_deutschStripMatrix_mul_diag ht j hz)
  rw [Matrix.det_mul, Matrix.det_diagonal, prod_scale_col] at hscale
  simp only [map_mul, map_pow, map_sub, map_add, map_one, hmap, ← hscale] at hpoly
  calc (1 - v) ^ 2 * (1 + v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1) *
        ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det
      = (1 - v) ^ 2 * ((1 + v) ^ 2 *
          (((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det *
            (1 + v + v ^ 2) ^ (m - 1))) := by ring
    _ = v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) *
          (1 + v) ^ (m - 1 + t - j) := by
        simpa [ev, mul_assoc] using hpoly

private lemma units_pow_inv_mul_eq_one {u : Rˣ} {a : R} (h : (u : R) = a) (n : ℕ) :
    a ^ n * (↑u⁻¹ : R) ^ n = 1 := by
  rw [← mul_pow, ← h]; simp

/-- Units form of the Cramer determinant `D(m; t, j)` for `j.1 < t` (`main.tex`, Section 3). -/
theorem det_updateCol_deutschStripMatrix_units_lt {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) {uAdd uSub uTri : Rˣ}
    (huAdd : (uAdd : R) = 1 + v) (huSub : (uSub : R) = 1 - v)
    (huTri : (uTri : R) = 1 + v + v ^ 2) {j : Fin m} (hj : (j : ℕ) < t) :
    ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
      ((uAdd ^ ((t : ℤ) - j - 3 + m) : Rˣ) : R) * (1 - v ^ ((j : ℕ) + 1)) * v *
        (1 - v ^ (m - t)) * (↑uSub⁻¹ : R) ^ 2 * (↑uTri⁻¹ : R) ^ (m - 1) := by
  have hmul := det_updateCol_deutschStripMatrix_mul_param_lt ht hz hj
  have hsub := units_pow_inv_mul_eq_one huSub 2
  have htri := units_pow_inv_mul_eq_one huTri (m - 1)
  have hadd : (1 + v) ^ (t + m - (j : ℕ) - 3) =
      ((uAdd ^ ((t : ℤ) - j - 3 + m) : Rˣ) : R) := by
    rw [show (t : ℤ) - j - 3 + m = ((t + m - (j : ℕ) - 3 : ℕ) : ℤ) from by omega,
      zpow_natCast, Units.val_pow_eq_pow_val, huAdd]
  calc ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det
      = ((1 - v) ^ 2 * (↑uSub⁻¹ : R) ^ 2) *
          ((1 + v + v ^ 2) ^ (m - 1) * (↑uTri⁻¹ : R) ^ (m - 1)) *
          ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det := by
        rw [hsub, htri, one_mul, one_mul]
    _ = ((1 - v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1) *
            ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det) *
          (↑uSub⁻¹ : R) ^ 2 * (↑uTri⁻¹ : R) ^ (m - 1) := by ring
    _ = _ := by rw [hmul, hadd]

/-- Units form of the Cramer determinant `D(m; t, j)` for `t ≤ j.1` (`main.tex`, Section 3). -/
theorem det_updateCol_deutschStripMatrix_units_ge {m t : ℕ} (ht : t < m) {v z : R}
    (hz : z * (1 + v + v ^ 2) = v) {uAdd uSub uTri : Rˣ}
    (huAdd : (uAdd : R) = 1 + v) (huSub : (uSub : R) = 1 - v)
    (huTri : (uTri : R) = 1 + v + v ^ 2) {j : Fin m} (hj : t ≤ (j : ℕ)) :
    ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
      v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) *
        (↑uSub⁻¹ : R) ^ 2 * (↑uTri⁻¹ : R) ^ (m - 1) *
        ((uAdd ^ (-((j : ℤ) - t + 3 - m)) : Rˣ) : R) := by
  have hmul := det_updateCol_deutschStripMatrix_mul_param_ge ht hz hj
  have hsub := units_pow_inv_mul_eq_one huSub 2
  have hadd1 := units_pow_inv_mul_eq_one huAdd 2
  have htri := units_pow_inv_mul_eq_one huTri (m - 1)
  have hadd_pow : (1 + v) ^ (m - 1 + t - j) * (↑uAdd⁻¹ : R) ^ 2 =
      ((uAdd ^ (-((j : ℤ) - t + 3 - m)) : Rˣ) : R) := by
    have hpow : (1 + v) ^ (m - 1 + t - j) = ((uAdd ^ ((m - 1 + t - j : ℕ) : ℤ) : Rˣ) : R) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, huAdd]
    have hinv : (↑uAdd⁻¹ : R) ^ 2 = ((uAdd ^ (-2 : ℤ) : Rˣ) : R) := by simp [zpow_neg]
    rw [hpow, hinv, ← Units.val_mul, ← zpow_add]
    have hj_le : (j : ℕ) ≤ m - 1 := by omega
    rw [show ((m - 1 + t - (j : ℕ) : ℕ) : ℤ) + -2 = -((j : ℤ) - t + 3 - m) from by omega]
  calc ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det
      = ((1 - v) ^ 2 * (↑uSub⁻¹ : R) ^ 2) * ((1 + v) ^ 2 * (↑uAdd⁻¹ : R) ^ 2) *
          ((1 + v + v ^ 2) ^ (m - 1) * (↑uTri⁻¹ : R) ^ (m - 1)) *
          ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det := by
        rw [hsub, hadd1, htri, one_mul, one_mul, one_mul]
    _ = ((1 - v) ^ 2 * (1 + v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1) *
            ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det) *
          (↑uSub⁻¹ : R) ^ 2 * (↑uTri⁻¹ : R) ^ (m - 1) * (↑uAdd⁻¹ : R) ^ 2 := by ring
    _ = (v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) *
            (1 + v) ^ (m - 1 + t - j)) *
          (↑uSub⁻¹ : R) ^ 2 * (↑uTri⁻¹ : R) ^ (m - 1) * (↑uAdd⁻¹ : R) ^ 2 := by rw [hmul]
    _ = _ := by rw [← hadd_pow]; ring

/-- Field division form of the Cramer determinant `D(m; t, j)` for `j.1 < t` (`main.tex`,
Section 3). -/
theorem det_updateCol_deutschStripMatrix_div_lt {K : Type*} [Field K] {m t : ℕ} (ht : t < m)
    {v z : K} (hv1 : 1 - v ≠ 0) (hv2 : 1 + v ≠ 0) (hv3 : 1 + v + v ^ 2 ≠ 0)
    (hz : z = v / (1 + v + v ^ 2)) {j : Fin m} (hj : (j : ℕ) < t) :
    ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
      (1 + v) ^ ((t : ℤ) - j - 3 + m) * (1 - v ^ ((j : ℕ) + 1)) * v * (1 - v ^ (m - t)) /
        ((1 - v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1)) := by
  have hz' : z * (1 + v + v ^ 2) = v := by rw [hz, div_mul_cancel₀ _ hv3]
  have h := det_updateCol_deutschStripMatrix_units_lt ht hz'
    (uAdd := Units.mk0 (1 + v) hv2) (uSub := Units.mk0 (1 - v) hv1)
    (uTri := Units.mk0 (1 + v + v ^ 2) hv3) rfl rfl rfl hj
  rw [h]; simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val,
    div_eq_mul_inv, mul_inv, inv_pow]; ring

/-- Field division form of the Cramer determinant `D(m; t, j)` for `t ≤ j.1` (`main.tex`,
Section 3). -/
theorem det_updateCol_deutschStripMatrix_div_ge {K : Type*} [Field K] {m t : ℕ} (ht : t < m)
    {v z : K} (hv1 : 1 - v ≠ 0) (hv2 : 1 + v ≠ 0) (hv3 : 1 + v + v ^ 2 ≠ 0)
    (hz : z = v / (1 + v + v ^ 2)) {j : Fin m} (hj : t ≤ (j : ℕ)) :
    ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det =
      v ^ ((j : ℕ) - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) /
        ((1 - v) ^ 2 * (1 + v + v ^ 2) ^ (m - 1) * (1 + v) ^ ((j : ℤ) - t + 3 - m)) := by
  have hz' : z * (1 + v + v ^ 2) = v := by rw [hz, div_mul_cancel₀ _ hv3]
  have h := det_updateCol_deutschStripMatrix_units_ge ht hz'
    (uAdd := Units.mk0 (1 + v) hv2) (uSub := Units.mk0 (1 - v) hv1)
    (uTri := Units.mk0 (1 + v + v ^ 2) hv3) rfl rfl rfl hj
  rw [h]; simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val,
    div_eq_mul_inv, mul_inv, inv_pow, zpow_neg]; ring

end CramerDets

end Papers.arxiv_2108_12797
