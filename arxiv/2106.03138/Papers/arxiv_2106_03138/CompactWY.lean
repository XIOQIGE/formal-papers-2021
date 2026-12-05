module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Fabio Marcuzzi, "Deviation
   Maximization for Rank-Revealing QR Factorizations", arXiv:2106.03138 (v1),
   https://arxiv.org/abs/2106.03138, DOI: https://doi.org/10.1007/s11075-022-01291-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import Mathlib.Data.List.OfFn

/-!
# Block Householder Compact WY Representation, Modified Panel QR, and Swap-Chain Permutations

This module formalizes the block Householder and column-permutation infrastructure used in the
Deviation Maximization rank-revealing QR algorithms (`QRDM` and `QRDM2`) under standard Lean axioms
inside `namespace Papers.arxiv_2106_03138`: Schreiber–Van Loan compact WY representation
(`1 - Y * W * Yᵀ`), constructive full and early-break panel Householder triangularization, and
swap-chain column permutations of length at most `k`.

## Main declarations

* `householderBeta`, `householder_eq_one_sub_householderBeta`, `transpose_householder`,
  `householder_mem_orthogonalGroup`: real Householder scaling coefficient `β(u)` and
  orthogonal-group membership.
* `compactWYY`, `compactWYW`, `compactWYMatrix`, `isUpperTriangular_compactWYW`,
  `householderListProd_eq_compactWY`, `householderListProd_transpose_eq_compactWY`,
  `compactWYMatrix_mem_orthogonalGroup`, `compactWYMatrix_transpose`,
  `compactWYMatrix_transpose_mul`, `compactWYY_eq_zero_of_lt`: Schreiber–Van Loan compact WY
  factors and block updates.
* `panelHouseholderVecs`, `panelHouseholderVecs_eq_zero_of_lt`,
  `isUpperTrapezoidal_compactWYMatrix_transpose_mul`, `panelUpperT`,
  `isUpperTriangular_panelUpperT`, `compactWYMatrix_transpose_mul_panel_eq_zero_of_le`,
  `eq_submatrix_compactWYMatrix_mul_panelUpperT`, `abs_panelUpperT_zero_zero`: constructive full
  panel Householder triangularization.
* `panelBreakCount`, `panelBreakCount_le`, `panelBreakCount_le_rows_of_pos`, `panelBreakVecs`,
  `panelBreakVecs_eq_zero_of_lt`, `compactWYMatrix_panelBreakVecs_transpose_mul_eq_zero_of_lt`,
  `one_le_panelBreakCount`, `le_abs_compactWYMatrix_panelBreakVecs_diag_of_le`,
  `le_abs_compactWYMatrix_panelBreakVecs_diag`, `subcol_norm_lt_of_panelBreakCount_lt`,
  `panelBreakCount_eq_or_subcol_norm_lt`, `panelBreak_spec`: constructive early-break modified
  panel Householder reduction.
* `swapLeadingPerm`, `swapLeadingPerm_castLE`, `exists_swap_list_swapLeadingPerm`,
  `colPermMatrix`, `mul_colPermMatrix_apply`, `colPermMatrix_mem_orthogonalGroup`,
  `colPermMatrix_one`, `colPermMatrix_mul`, `mul_colPermMatrix_swapLeadingPerm_castLE`:
  transposition swap-chain permutations and right-multiplying column-permutation matrices.

## Source correspondence

Anchored to Monica Dessole and Fabio Marcuzzi, *Deviation Maximization for Rank-Revealing QR
Factorizations* (`arXiv:2106.03138v1`,
`Deviation_Maximization_for_Rank-Revealing_QR_Factorizations.tex`):
- Section 3.2 (`\label{eq:QR_of_C}`, lines 365–442): `compactWYY`, `compactWYW`, `compactWYMatrix`,
  `isUpperTriangular_compactWYW`, `householderListProd_eq_compactWY`,
  `householderListProd_transpose_eq_compactWY`, `compactWYMatrix_transpose_mul`,
  `compactWYY_eq_zero_of_lt`, `panelHouseholderVecs`, `panelUpperT`,
  `isUpperTriangular_panelUpperT`, `abs_panelUpperT_zero_zero`.
- Section 4 (`\label{alg:QRDM_mod}`, lines 696–732): `panelBreakCount`,
  `panelBreakCount_le_rows_of_pos`,
  `panelBreakVecs`, `le_abs_compactWYMatrix_panelBreakVecs_diag_of_le`, `panelBreak_spec`,
  `swapLeadingPerm`, `exists_swap_list_swapLeadingPerm`, `colPermMatrix`,
  `mul_colPermMatrix_swapLeadingPerm_castLE`.
-/

public section

namespace Papers.arxiv_2106_03138

open Matrix
open scoped Matrix

/-! ### 1. Schreiber–Van Loan compact WY representation -/

section CompactWY
variable {m k : ℕ}

/-- Real Householder rank-one coefficient `β(u)`, equal to `0` when `u = 0` and `2 / ‖u‖²` when
`u ≠ 0`, so that `Matrix.householder u = 1 - householderBeta u • vecMulVec u u` uniformly. -/
noncomputable def householderBeta (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if u = 0 then 0 else 2 / ‖u‖ ^ 2

/-- Definitional formula for `householderBeta`. -/
theorem householderBeta_def (u : EuclideanSpace ℝ (Fin m)) :
    householderBeta u = if u = 0 then 0 else 2 / ‖u‖ ^ 2 := by rfl

@[simp, grind =] theorem householderBeta_zero :
    householderBeta (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [householderBeta]

/-- Nonzero formula for `householderBeta`. -/
theorem householderBeta_of_ne_zero {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    householderBeta u = 2 / ‖u‖ ^ 2 := by simp [householderBeta, hu]

/-- The real Householder coefficient `householderBeta u` is always nonnegative. -/
theorem householderBeta_nonneg (u : EuclideanSpace ℝ (Fin m)) : 0 ≤ householderBeta u := by
  unfold householderBeta; split_ifs; · exact le_refl 0
  positivity

/-- Uniform rank-one representation `H(u) = 1 - β(u) u uᵀ` of a real Householder matrix. -/
theorem householder_eq_one_sub_householderBeta (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.householder u = 1 - householderBeta u • vecMulVec (fun i ↦ u i) (fun i ↦ u i) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [householder_of_ne_zero hu, householderBeta_of_ne_zero hu]; ext i j; simp [vecMulVec_apply]

/-- Every real Householder reflection matrix is symmetric. -/
@[scoped simp] theorem transpose_householder (u : EuclideanSpace ℝ (Fin m)) :
    (Matrix.householder u)ᵀ = Matrix.householder u := by
  rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_householder]

/-- Every real Householder reflection matrix belongs to `Matrix.orthogonalGroup (Fin m) ℝ`. -/
theorem householder_mem_orthogonalGroup (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.householder u ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_householder, householder_mul_self]

/-- The `m × k` column matrix `Y = [v₀ | ⋯ | v_{k-1}]` in the compact WY representation of a
family of `k` Householder vectors `v : Fin k → EuclideanSpace ℝ (Fin m)`. -/
def compactWYY (v : Fin k → EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i l ↦ v l i

/-- Definitional formula for `Matrix.compactWYY`. -/
theorem compactWYY_def (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    compactWYY v = Matrix.of fun i l ↦ v l i := by rfl

@[simp, grind =] theorem compactWYY_apply (v : Fin k → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (l : Fin k) : compactWYY v i l = v l i := by rfl

/-- If each vector `v l` vanishes at rows `i < l`, then `compactWYY v` is lower trapezoidal. -/
theorem compactWYY_eq_zero_of_lt {v : Fin k → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ (l : Fin k) (i : Fin m), (i : ℕ) < (l : ℕ) → v l i = 0)
    (i : Fin m) (l : Fin k) (hil : (i : ℕ) < (l : ℕ)) : compactWYY v i l = 0 := by
  rw [compactWYY_apply]; exact hv l i hil

/-- The `k × k` upper-triangular coupling factor `W` in the Schreiber–Van Loan compact WY
representation `H(v₀) ⋯ H(v_{k-1}) = 1 - Y * W * Yᵀ`, defined recursively by
`W_{k+1} = [[W_k, -β (W_k *ᵥ (Y_kᵀ *ᵥ y))]; [0, β]]` with `y = v (Fin.last k)` and
`β = householderBeta y`. -/
noncomputable def compactWYW :
    {k : ℕ} → (Fin k → EuclideanSpace ℝ (Fin m)) → Matrix (Fin k) (Fin k) ℝ
  | 0, _ => 0
  | k + 1, v =>
    let v₀ : Fin k → EuclideanSpace ℝ (Fin m) := v ∘ Fin.castSucc
    let y : EuclideanSpace ℝ (Fin m) := v (Fin.last k)
    let β : ℝ := householderBeta y
    let W₀ : Matrix (Fin k) (Fin k) ℝ := compactWYW v₀
    let z : Fin k → ℝ := -β • (W₀ *ᵥ ((compactWYY v₀)ᵀ *ᵥ fun i ↦ y i))
    Matrix.of fun p q ↦
      Fin.lastCases (Fin.lastCases β (fun _ ↦ 0) q)
        (fun p' ↦ Fin.lastCases (z p') (fun q' ↦ W₀ p' q') q) p

@[simp, grind =] theorem compactWYW_zero (v : Fin 0 → EuclideanSpace ℝ (Fin m)) :
    compactWYW v = 0 := by rfl

@[simp, grind =] theorem compactWYW_castSucc_castSucc
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) (p q : Fin k) :
    compactWYW v p.castSucc q.castSucc = compactWYW (v ∘ Fin.castSucc) p q := by simp [compactWYW]

@[simp, grind =] theorem compactWYW_castSucc_last
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) (p : Fin k) :
    compactWYW v p.castSucc (Fin.last k) = -householderBeta (v (Fin.last k)) *
      (compactWYW (v ∘ Fin.castSucc) *ᵥ
        ((compactWYY (v ∘ Fin.castSucc))ᵀ *ᵥ fun i ↦ v (Fin.last k) i)) p := by simp [compactWYW]

@[simp, grind =] theorem compactWYW_last_castSucc
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) (q : Fin k) :
    compactWYW v (Fin.last k) q.castSucc = 0 := by simp [compactWYW]

@[simp, grind =] theorem compactWYW_last_last (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) :
    compactWYW v (Fin.last k) (Fin.last k) = householderBeta (v (Fin.last k)) := by
  simp [compactWYW]

/-- The compact WY coupling matrix `compactWYW v` is upper triangular. -/
theorem isUpperTriangular_compactWYW (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    (compactWYW v).IsUpperTriangular := by
  induction k with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ k ih =>
    intro p q
    cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · exact fun h ↦ (lt_irrefl _ h).elim
    · exact fun _ ↦ compactWYW_last_castSucc v _
    · exact fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _))
    · intro h; rw [compactWYW_castSucc_castSucc]
      exact ih (v ∘ Fin.castSucc) (Fin.castSucc_lt_castSucc_iff.mp h)

/-- **Schreiber–Van Loan compact WY representation**: the ordered product of `k` real Householder
reflections equals `1 - compactWYY v * compactWYW v * (compactWYY v)ᵀ`. -/
theorem householderListProd_eq_compactWY (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    (List.ofFn fun l ↦ Matrix.householder (v l)).prod =
      1 - compactWYY v * compactWYW v * (compactWYY v)ᵀ := by
  induction k with
  | zero => ext i j; simp
  | succ k ih =>
    have hih : (List.ofFn fun l : Fin k ↦ Matrix.householder (v l.castSucc)).prod =
        1 - compactWYY (v ∘ Fin.castSucc) * compactWYW (v ∘ Fin.castSucc) *
          (compactWYY (v ∘ Fin.castSucc))ᵀ := ih (v ∘ Fin.castSucc)
    rw [List.ofFn_succ', List.prod_concat, hih,
      householder_eq_one_sub_householderBeta (v (Fin.last k))]
    set v₀ : Fin k → EuclideanSpace ℝ (Fin m) := v ∘ Fin.castSucc
    set y : EuclideanSpace ℝ (Fin m) := v (Fin.last k)
    set yvec : Fin m → ℝ := fun i ↦ y i
    set β : ℝ := householderBeta y
    set Y₀ : Matrix (Fin m) (Fin k) ℝ := compactWYY v₀
    set W₀ : Matrix (Fin k) (Fin k) ℝ := compactWYW v₀
    set A : Matrix (Fin m) (Fin m) ℝ := Y₀ * W₀ * Y₀ᵀ
    have hAB : ∀ i j : Fin m,
        (A * (β • vecMulVec yvec yvec)) i j = β * (A *ᵥ yvec) i * yvec j := fun i j ↦ by
      rw [Matrix.mul_apply]
      calc ∑ r : Fin m, A i r * ((β • vecMulVec yvec yvec) r j)
          = β * (∑ r : Fin m, A i r * yvec r) * yvec j := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; ring
        _ = β * (A *ᵥ yvec) i * yvec j := rfl
    have hYWY : ∀ i j : Fin m, (compactWYY v * compactWYW v * (compactWYY v)ᵀ) i j =
        A i j + β * yvec i * yvec j - β * (A *ᵥ yvec) i * yvec j := fun i j ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hleft_cast : ∀ q : Fin k,
          (compactWYY v * compactWYW v) i q.castSucc = (Y₀ * W₀) i q := fun q ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [Y₀, W₀, v₀, Matrix.mul_apply]
      have hleft_last : (compactWYY v * compactWYW v) i (Fin.last k) =
          -β * (A *ᵥ yvec) i + yvec i * β := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, compactWYW_last_last]
        simp only [compactWYY_apply, compactWYW_castSucc_last]
        change (∑ p : Fin k, v₀ p i * (-β * (W₀ *ᵥ (Y₀ᵀ *ᵥ yvec)) p)) + yvec i * β = _
        have hsum : ∑ p : Fin k, v₀ p i * (-β * (W₀ *ᵥ (Y₀ᵀ *ᵥ yvec)) p) =
            -β * (Y₀ *ᵥ (W₀ *ᵥ (Y₀ᵀ *ᵥ yvec))) i := by
          rw [mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Y₀, compactWYY_apply]; ring
        rw [hsum, mulVec_mulVec, mulVec_mulVec]
      simp only [hleft_cast, hleft_last, transpose_apply, compactWYY_apply]
      have hA : ∑ q : Fin k, (Y₀ * W₀) i q * v q.castSucc j = A i j := by
        rw [show A = (Y₀ * W₀) * Y₀ᵀ from rfl, Matrix.mul_apply]; simp [Y₀, v₀]
      rw [hA]
      change A i j + (-β * (A *ᵥ yvec) i + yvec i * β) * yvec j = _
      ring
    have hprod : (1 - A) * (1 - β • vecMulVec yvec yvec) =
        1 - (A + β • vecMulVec yvec yvec - A * (β • vecMulVec yvec yvec)) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul]; abel
    rw [hprod]; congr 1
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      hAB i j, hYWY i j]
    ring

/-- Transpose of a Householder product in compact WY form:
`(H(v₀) ⋯ H(v_{k-1}))ᵀ = 1 - Y * Wᵀ * Yᵀ`. -/
theorem householderListProd_transpose_eq_compactWY (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    ((List.ofFn fun l ↦ Matrix.householder (v l)).prod)ᵀ =
      1 - compactWYY v * (compactWYW v)ᵀ * (compactWYY v)ᵀ := by
  rw [householderListProd_eq_compactWY, transpose_sub, transpose_one, transpose_mul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

/-- The `m × m` orthogonal block reflector `1 - compactWYY v * compactWYW v * (compactWYY v)ᵀ`
associated with `v : Fin k → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def compactWYMatrix (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  1 - compactWYY v * compactWYW v * (compactWYY v)ᵀ

/-- Definitional formula for `Matrix.compactWYMatrix`. -/
theorem compactWYMatrix_def (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    compactWYMatrix v = 1 - compactWYY v * compactWYW v * (compactWYY v)ᵀ := by rfl

/-- `compactWYMatrix v` equals the ordered product of the `k` Householder reflections. -/
theorem compactWYMatrix_eq_householderListProd (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    compactWYMatrix v = (List.ofFn fun l ↦ Matrix.householder (v l)).prod :=
  (householderListProd_eq_compactWY v).symm

/-- Every compact WY matrix belongs to `Matrix.orthogonalGroup (Fin m) ℝ`. -/
theorem compactWYMatrix_mem_orthogonalGroup (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    compactWYMatrix v ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [compactWYMatrix_eq_householderListProd]
  refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hM
  exact householder_mem_orthogonalGroup (v l)

/-- Transpose formula `(compactWYMatrix v)ᵀ = 1 - Y * Wᵀ * Yᵀ` used for block trailing updates. -/
theorem compactWYMatrix_transpose (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    (compactWYMatrix v)ᵀ = 1 - compactWYY v * (compactWYW v)ᵀ * (compactWYY v)ᵀ := by
  rw [compactWYMatrix_eq_householderListProd, householderListProd_transpose_eq_compactWY]

/-- Block trailing-matrix update identity
`(compactWYMatrix v)ᵀ * B = B - Y * Wᵀ * (Yᵀ * B)` for any `B : Matrix (Fin m) c ℝ`. -/
theorem compactWYMatrix_transpose_mul {c : Type*} (v : Fin k → EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) c ℝ) :
    (compactWYMatrix v)ᵀ * B = B - compactWYY v * (compactWYW v)ᵀ * ((compactWYY v)ᵀ * B) := by
  rw [compactWYMatrix_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

end CompactWY

/-! ### 2. Panel Householder triangularization and early-break modified panel reduction -/

section PanelQR
variable {m k : ℕ}

private def embedTail (l : ℕ) (w : EuclideanSpace ℝ (Fin (m - l))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ if h : l ≤ (i : ℕ) then w ⟨(i : ℕ) - l, by omega⟩ else 0

private lemma embedTail_apply_of_lt {l : ℕ} (w : EuclideanSpace ℝ (Fin (m - l)))
    {i : Fin m} (hil : (i : ℕ) < l) : embedTail l w i = 0 := by simp [embedTail, not_le.mpr hil]

private lemma embedTail_apply_add {l : ℕ} (w : EuclideanSpace ℝ (Fin (m - l)))
    (r : Fin (m - l)) (hr : l + (r : ℕ) < m) : embedTail l w ⟨l + r, hr⟩ = w r := by
  simp only [embedTail, PiLp.toLp_apply, Nat.le_add_right, ↓reduceDIte]
  exact congrArg w.ofLp (Fin.ext (Nat.add_sub_cancel_left l r))

private def tailIndexEmb (l : ℕ) : Fin (m - l) ↪ Fin m :=
  ⟨fun r ↦ ⟨l + r, by omega⟩, fun a b hab ↦ Fin.ext (by simp only [Fin.mk.injEq] at hab; omega)⟩

@[simp] private lemma val_tailIndexEmb (l : ℕ) (r : Fin (m - l)) :
    (tailIndexEmb l r : ℕ) = l + r := rfl

@[simp] private lemma embedTail_tailIndexEmb (l : ℕ) (w : EuclideanSpace ℝ (Fin (m - l)))
    (r : Fin (m - l)) : embedTail l w (tailIndexEmb l r) = w r := embedTail_apply_add w r _

private lemma lt_of_not_mem_map_tailIndexEmb {l : ℕ} {i : Fin m}
    (hi : i ∉ Finset.univ.map (tailIndexEmb l)) : (i : ℕ) < l := by
  by_contra hle; replace hle := Nat.le_of_not_lt hle
  refine hi (Finset.mem_map.mpr ⟨⟨(i : ℕ) - l, by omega⟩, Finset.mem_univ _, ?_⟩)
  apply Fin.ext; simp only [val_tailIndexEmb]; omega

private lemma norm_embedTail (l : ℕ) (w : EuclideanSpace ℝ (Fin (m - l))) :
    ‖embedTail l w‖ = ‖w‖ := by
  have hsq : ‖embedTail l w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hmap : ∑ r : Fin (m - l), ‖w r‖ ^ 2 =
        ∑ i ∈ Finset.univ.map (tailIndexEmb l), ‖embedTail l w i‖ ^ 2 := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun r _ ↦ by rw [embedTail_tailIndexEmb]
    rw [hmap]; refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [embedTail_apply_of_lt w (lt_of_not_mem_map_tailIndexEmb hi)]; simp
  nlinarith [norm_nonneg (embedTail l w), norm_nonneg w]

@[simp] private lemma embedTail_eq_zero_iff {l : ℕ} (w : EuclideanSpace ℝ (Fin (m - l))) :
    embedTail l w = 0 ↔ w = 0 := by rw [← norm_eq_zero, norm_embedTail, norm_eq_zero]

private lemma householder_embedTail_mulVec_add {l : ℕ} (w : EuclideanSpace ℝ (Fin (m - l)))
    (x : Fin m → ℝ) (r : Fin (m - l)) (hr : l + (r : ℕ) < m) :
    (Matrix.householder (embedTail l w) *ᵥ x) ⟨l + r, hr⟩ =
      (Matrix.householder w *ᵥ fun s : Fin (m - l) ↦ x ⟨l + s, by omega⟩) r := by
  simp only [mulVec, dotProduct]
  have hsub : ∑ s : Fin (m - l), Matrix.householder w r s * x ⟨l + s, by omega⟩ =
      ∑ j ∈ Finset.univ.map (tailIndexEmb l),
        Matrix.householder (embedTail l w) (tailIndexEmb l r) j * x j := by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; rw [householder_apply, householder_apply]
    simp [norm_embedTail, Matrix.one_apply, (tailIndexEmb l).injective.eq_iff]
  have hzero : ∀ j : Fin m, j ∉ Finset.univ.map (tailIndexEmb l) →
      Matrix.householder (embedTail l w) (tailIndexEmb l r) j * x j = 0 := fun j hj ↦ by
    have hjl : (j : ℕ) < l := lt_of_not_mem_map_tailIndexEmb hj
    have hne : tailIndexEmb l r ≠ j := fun heq ↦ by
      have hval := congrArg Fin.val heq; rw [val_tailIndexEmb] at hval; omega
    rw [householder_apply]; split_ifs
    · simp [hne]
    · change ((1 : Matrix (Fin m) (Fin m) ℝ) (tailIndexEmb l r) j -
        (2 / ‖embedTail l w‖ ^ 2 : ℝ) •
          (embedTail l w (tailIndexEmb l r) * star (embedTail l w j))) * x j = 0
      rw [embedTail_apply_of_lt w hjl, Matrix.one_apply_ne hne]; simp
  rw [show (⟨l + r, hr⟩ : Fin m) = tailIndexEmb l r from rfl, hsub]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hzero j hj).symm

private def panelSubcol (M : Matrix (Fin m) (Fin k) ℝ) (l : ℕ) (hlk : l < k) :
    EuclideanSpace ℝ (Fin (m - l)) :=
  WithLp.toLp 2 fun r : Fin (m - l) ↦ M ⟨l + r, by omega⟩ ⟨l, hlk⟩

private noncomputable def panelVecOfState (l : ℕ) (M : Matrix (Fin m) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  if hlk : l < k then
    if hlm : l < m then embedTail l (Matrix.householderElimVec ⟨0, by omega⟩ (panelSubcol M l hlk))
    else 0
  else 0

private noncomputable def panelState (C : Matrix (Fin m) (Fin k) ℝ) : ℕ → Matrix (Fin m) (Fin k) ℝ
  | 0 => C
  | r + 1 => Matrix.householder (panelVecOfState r (panelState C r)) * panelState C r

private noncomputable def panelStepVec (C : Matrix (Fin m) (Fin k) ℝ) (r : ℕ) :
    EuclideanSpace ℝ (Fin m) := panelVecOfState r (panelState C r)

private lemma panelState_succ (C : Matrix (Fin m) (Fin k) ℝ) (r : ℕ) :
    panelState C (r + 1) = Matrix.householder (panelStepVec C r) * panelState C r := rfl

private lemma panelStepVec_eq_zero_of_lt (C : Matrix (Fin m) (Fin k) ℝ) {r : ℕ} {i : Fin m}
    (hir : (i : ℕ) < r) : panelStepVec C r i = 0 := by
  unfold panelStepVec panelVecOfState; split_ifs
  · exact embedTail_apply_of_lt _ hir
  · rfl
  · rfl

private lemma panelState_succ_mulVec_col (C : Matrix (Fin m) (Fin k) ℝ) {p : ℕ} (hpk : p < k)
    (hpm : p < m) (r : Fin (m - p)) :
    panelState C (p + 1) ⟨p + r, by omega⟩ ⟨p, hpk⟩ =
      ((Matrix.householder (Matrix.householderElimVec ⟨0, by omega⟩
        (panelSubcol (panelState C p) p hpk))).toEuclideanLin
          (panelSubcol (panelState C p) p hpk)).ofLp r := by
  rw [panelState_succ]
  have hmul : (Matrix.householder (panelStepVec C p) * panelState C p) ⟨p + r, by omega⟩ ⟨p, hpk⟩ =
      (Matrix.householder (panelStepVec C p) *ᵥ fun q ↦ panelState C p q ⟨p, hpk⟩)
        ⟨p + r, by omega⟩ := by simp [Matrix.mul_apply, mulVec, dotProduct]
  have hv : panelStepVec C p = embedTail p
      (Matrix.householderElimVec ⟨0, by omega⟩ (panelSubcol (panelState C p) p hpk)) := by
    simp [panelStepVec, panelVecOfState, hpk, hpm]
  rw [hmul, hv, householder_embedTail_mulVec_add]; rfl

private lemma panelState_succ_apply_eq_zero_of_lt (C : Matrix (Fin m) (Fin k) ℝ)
    {p : ℕ} (hpk : p < k) {i : Fin m} (hpi : p < (i : ℕ)) :
    panelState C (p + 1) i ⟨p, hpk⟩ = 0 := by
  have hpm : p < m := lt_trans hpi i.isLt
  let r : Fin (m - p) := ⟨(i : ℕ) - p, by omega⟩
  have hi_eq : i = ⟨p + r, by omega⟩ := Fin.ext (by simp only [r]; omega)
  have hr_ne : r ≠ ⟨0, by omega⟩ := fun h ↦ by
    have hv0 := congrArg Fin.val h; simp only [r] at hv0; omega
  rw [hi_eq, panelState_succ_mulVec_col C hpk hpm r]
  exact householder_householderElimVec_apply_of_ne hr_ne (panelSubcol (panelState C p) p hpk)

private lemma abs_panelState_succ_diag (C : Matrix (Fin m) (Fin k) ℝ)
    {p : ℕ} (hpk : p < k) (hpm : p < m) :
    |panelState C (p + 1) ⟨p, hpm⟩ ⟨p, hpk⟩| = ‖panelSubcol (panelState C p) p hpk‖ := by
  let r0 : Fin (m - p) := ⟨0, by omega⟩
  have hp_eq : (⟨p, hpm⟩ : Fin m) = ⟨p + r0, by omega⟩ := Fin.ext (by simp [r0])
  rw [hp_eq, panelState_succ_mulVec_col C hpk hpm r0, ← Real.norm_eq_abs]
  exact norm_householder_householderElimVec_apply_self r0 (panelSubcol (panelState C p) p hpk)

private lemma panelState_col_eq_of_lt (C : Matrix (Fin m) (Fin k) ℝ)
    {p r : ℕ} (hpk : p < k) (hpr : p + 1 ≤ r) (i : Fin m) :
    panelState C r i ⟨p, hpk⟩ = panelState C (p + 1) i ⟨p, hpk⟩ := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hpr with heq | hlt
    · rw [heq]
    · have hpr' : p + 1 ≤ r := by omega
      rw [panelState_succ]
      let colL : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun q ↦ panelState C r q ⟨p, hpk⟩
      have hmul : (Matrix.householder (panelStepVec C r) * panelState C r) i ⟨p, hpk⟩ =
          ((Matrix.householder (panelStepVec C r)).toEuclideanLin colL) i := by
        simp [toLpLin_apply, colL, Matrix.mul_apply, mulVec, dotProduct]
      have horth : @inner ℝ _ _ (panelStepVec C r) colL = 0 := by
        rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hqr : (q : ℕ) < r
        · simp [panelStepVec_eq_zero_of_lt C hqr]
        · have hq0 : colL q = 0 := by
            change panelState C r q ⟨p, hpk⟩ = 0
            rw [ih hpr' q, panelState_succ_apply_eq_zero_of_lt C hpk (by omega)]
          simp [hq0]
      rw [hmul, householder_toEuclideanLin_of_inner_eq_zero horth]; exact ih hpr' i

private lemma compactWYMatrix_panelStepVec_transpose_mul (C : Matrix (Fin m) (Fin k) ℝ) (r : ℕ) :
    (compactWYMatrix (fun l : Fin r ↦ panelStepVec C l))ᵀ * C = panelState C r := by
  induction r with
  | zero => rw [compactWYMatrix_eq_householderListProd]; simp [panelState]
  | succ r ih =>
    rw [compactWYMatrix_eq_householderListProd, List.ofFn_succ', List.prod_concat,
      transpose_mul, transpose_householder, Fin.val_last, ← compactWYMatrix_eq_householderListProd]
    change (Matrix.householder (panelStepVec C r) *
      (compactWYMatrix fun l : Fin r ↦ panelStepVec C l)ᵀ) * C = panelState C (r + 1)
    rw [Matrix.mul_assoc, ih, panelState_succ]

/-- Constructive sequence of `k` Householder vectors reducing an `m × k` panel matrix `C` to
upper-trapezoidal form. -/
noncomputable def panelHouseholderVecs (C : Matrix (Fin m) (Fin k) ℝ) :
    Fin k → EuclideanSpace ℝ (Fin m) := fun l ↦ panelStepVec C l

private lemma panelHouseholderVecs_eq (C : Matrix (Fin m) (Fin k) ℝ) :
    panelHouseholderVecs C = fun l : Fin k ↦ panelStepVec C l := rfl

/-- At step `l : Fin k`, `panelHouseholderVecs C l` vanishes strictly above row `l`. -/
theorem panelHouseholderVecs_eq_zero_of_lt (C : Matrix (Fin m) (Fin k) ℝ)
    (l : Fin k) (i : Fin m) (hil : (i : ℕ) < (l : ℕ)) : panelHouseholderVecs C l i = 0 :=
  panelStepVec_eq_zero_of_lt C hil

/-- The compact WY factor `compactWYY (panelHouseholderVecs C)` is lower trapezoidal. -/
theorem compactWYY_panelHouseholderVecs_eq_zero_of_lt (C : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (l : Fin k) (hil : (i : ℕ) < (l : ℕ)) :
    compactWYY (panelHouseholderVecs C) i l = 0 :=
  compactWYY_eq_zero_of_lt (panelHouseholderVecs_eq_zero_of_lt C) i l hil

/-- Left-multiplying `C` by `(compactWYMatrix (panelHouseholderVecs C))ᵀ` produces an
upper-trapezoidal matrix. -/
theorem isUpperTrapezoidal_compactWYMatrix_transpose_mul (C : Matrix (Fin m) (Fin k) ℝ) :
    ((compactWYMatrix (panelHouseholderVecs C))ᵀ * C).IsUpperTrapezoidal := by
  rw [isUpperTrapezoidal_iff]; intro i j hji
  rw [panelHouseholderVecs_eq, compactWYMatrix_panelStepVec_transpose_mul,
    panelState_col_eq_of_lt C j.isLt (by omega) i]
  exact panelState_succ_apply_eq_zero_of_lt C j.isLt hji

/-- The top `k × k` upper-triangular block `T` of `(compactWYMatrix (panelHouseholderVecs C))ᵀ * C`
when `k ≤ m`. -/
noncomputable def panelUpperT (C : Matrix (Fin m) (Fin k) ℝ) (hkm : k ≤ m) :
    Matrix (Fin k) (Fin k) ℝ :=
  ((compactWYMatrix (panelHouseholderVecs C))ᵀ * C).submatrix (Fin.castLE hkm) id

/-- Definitional formula for `Matrix.panelUpperT`. -/
theorem panelUpperT_def (C : Matrix (Fin m) (Fin k) ℝ) (hkm : k ≤ m) :
    panelUpperT C hkm =
      ((compactWYMatrix (panelHouseholderVecs C))ᵀ * C).submatrix (Fin.castLE hkm) id := by rfl

@[simp, grind =] theorem panelUpperT_apply (C : Matrix (Fin m) (Fin k) ℝ) (hkm : k ≤ m)
    (i j : Fin k) : panelUpperT C hkm i j =
      ((compactWYMatrix (panelHouseholderVecs C))ᵀ * C) (Fin.castLE hkm i) j := by rfl

/-- `panelUpperT C hkm` is upper triangular. -/
theorem isUpperTriangular_panelUpperT (C : Matrix (Fin m) (Fin k) ℝ) (hkm : k ≤ m) :
    (panelUpperT C hkm).IsUpperTriangular := fun i j hji ↦ by
  rw [panelUpperT_apply]
  exact isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_compactWYMatrix_transpose_mul C)
    (Fin.castLE hkm i) j (by simpa using hji)

/-- Every row `i : Fin m` with `k ≤ (i : ℕ)` of `(compactWYMatrix (panelHouseholderVecs C))ᵀ * C`
is identically zero. -/
theorem compactWYMatrix_transpose_mul_panel_eq_zero_of_le (C : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (hi : k ≤ (i : ℕ)) (j : Fin k) :
    ((compactWYMatrix (panelHouseholderVecs C))ᵀ * C) i j = 0 :=
  isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_compactWYMatrix_transpose_mul C)
    i j (lt_of_lt_of_le j.isLt hi)

/-- Thin reconstruction identity `C = Q₁ * panelUpperT C hkm`, where `Q₁` consists of the leading
`k` columns of `compactWYMatrix (panelHouseholderVecs C)`. -/
theorem eq_submatrix_compactWYMatrix_mul_panelUpperT (C : Matrix (Fin m) (Fin k) ℝ)
    (hkm : k ≤ m) :
    C = (compactWYMatrix (panelHouseholderVecs C)).submatrix id (Fin.castLE hkm) *
      panelUpperT C hkm := by
  set Q := compactWYMatrix (panelHouseholderVecs C)
  have hQC : C = Q * (Qᵀ * C) := by
    rw [← Matrix.mul_assoc,
      (mem_orthogonalGroup_iff _ _).mp (compactWYMatrix_mem_orthogonalGroup _), Matrix.one_mul]
  nth_rw 1 [hQC]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [submatrix_apply, id_eq, panelUpperT_apply]
  have hmap : ∑ r ∈ Finset.univ.image (Fin.castLE hkm), Q i r * (Qᵀ * C) r j =
      ∑ p : Fin k, Q i (Fin.castLE hkm p) * (Qᵀ * C) (Fin.castLE hkm p) j :=
    Finset.sum_image (f := fun r ↦ Q i r * (Qᵀ * C) r j)
      fun a _ b _ hab ↦ Fin.castLE_injective hkm hab
  rw [← hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
  have hkr : k ≤ (r : ℕ) := by
    by_contra hlt
    exact hr (Finset.mem_image.mpr ⟨⟨r, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [compactWYMatrix_transpose_mul_panel_eq_zero_of_le C r hkr j, mul_zero]

private lemma norm_panelSubcol_zero (C : Matrix (Fin m) (Fin k) ℝ) (hk : 0 < k) :
    ‖panelSubcol C 0 hk‖ = ‖WithLp.toLp 2 (fun i ↦ C i ⟨0, hk⟩)‖ := by
  have hsq : ‖panelSubcol C 0 hk‖ ^ 2 = ‖WithLp.toLp 2 (fun i ↦ C i ⟨0, hk⟩)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv (finCongr (Nat.sub_zero m)) _ _ fun r ↦ ?_
    simp [panelSubcol, finCongr]
  nlinarith [norm_nonneg (panelSubcol C 0 hk), norm_nonneg (WithLp.toLp 2 (fun i ↦ C i ⟨0, hk⟩))]

/-- When `0 < k` and `k ≤ m`, the modulus of the leading `(0, 0)` entry of `panelUpperT C hkm`
equals the Euclidean norm of the first column of `C`. -/
theorem abs_panelUpperT_zero_zero (C : Matrix (Fin m) (Fin k) ℝ) (hkm : k ≤ m) (hk : 0 < k) :
    |panelUpperT C hkm ⟨0, hk⟩ ⟨0, hk⟩| = ‖WithLp.toLp 2 (fun i ↦ C i ⟨0, hk⟩)‖ := by
  rw [panelUpperT_apply, panelHouseholderVecs_eq, compactWYMatrix_panelStepVec_transpose_mul]
  have hm0 : 0 < m := lt_of_lt_of_le hk hkm
  have hcast : Fin.castLE hkm ⟨0, hk⟩ = ⟨0, hm0⟩ := rfl
  rw [hcast, panelState_col_eq_of_lt C hk (by omega), abs_panelState_succ_diag C hk hm0]
  exact norm_panelSubcol_zero C hk

private noncomputable def panelBreakAux (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) :
    ∀ s : ℕ, s ≤ k → ℕ
  | 0, _ => k
  | s + 1, hs =>
    let r := k - (s + 1)
    if ‖panelSubcol (panelState C r) r (by omega)‖ < ε then r else panelBreakAux C ε s (by omega)

private lemma panelBreakAux_zero (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) (hs : 0 ≤ k) :
    panelBreakAux C ε 0 hs = k := rfl

private lemma panelBreakAux_succ (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (s : ℕ) (hs : s + 1 ≤ k) : panelBreakAux C ε (s + 1) hs =
      if ‖panelSubcol (panelState C (k - (s + 1))) (k - (s + 1)) (by omega)‖ < ε then k - (s + 1)
      else panelBreakAux C ε s (by omega) := rfl

private lemma panelBreakAux_bounds (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (s : ℕ) (hs : s ≤ k) : k - s ≤ panelBreakAux C ε s hs ∧ panelBreakAux C ε s hs ≤ k := by
  induction s with
  | zero => rw [panelBreakAux_zero]; omega
  | succ s ih =>
    rw [panelBreakAux_succ]; split_ifs
    · omega
    · obtain ⟨hlo, hhi⟩ := ih (by omega); omega

private lemma panelBreakAux_accepted (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (s : ℕ) (hs : s ≤ k) {p : ℕ} (hp : p < panelBreakAux C ε s hs) (hge : k - s ≤ p) :
    ε ≤ ‖panelSubcol (panelState C p) p
      (lt_of_lt_of_le hp (panelBreakAux_bounds C ε s hs).2)‖ := by
  induction s with
  | zero => rw [panelBreakAux_zero] at hp; omega
  | succ s ih =>
    rw [panelBreakAux_succ] at hp; split_ifs at hp with hlt
    · omega
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact not_lt.mp hlt
      · exact ih (by omega) hp (by omega)

private lemma panelBreakAux_lt_aux (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (s : ℕ) (hs : s ≤ k) {l : ℕ} (hl_eq : panelBreakAux C ε s hs = l) (hl : l < k) :
    ‖panelSubcol (panelState C l) l hl‖ < ε := by
  induction s generalizing l with
  | zero => rw [panelBreakAux_zero] at hl_eq; omega
  | succ s ih =>
    rw [panelBreakAux_succ] at hl_eq; split_ifs at hl_eq with hlt
    · subst hl_eq; exact hlt
    · exact ih (by omega) hl_eq hl

private lemma panelBreakAux_lt (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (s : ℕ) (hs : s ≤ k) (hl : panelBreakAux C ε s hs < k) :
    ‖panelSubcol (panelState C (panelBreakAux C ε s hs)) (panelBreakAux C ε s hs) hl‖ < ε :=
  panelBreakAux_lt_aux C ε s hs rfl hl

/-- Number of accepted Householder steps in the early-break modified panel reduction (`QRDM2`)
before the active trailing subcolumn norm drops below `ε` (or `k` if no early break occurs). -/
noncomputable def panelBreakCount (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) : ℕ :=
  panelBreakAux C ε k (le_refl k)

/-- The early-break step count `panelBreakCount C ε` never exceeds `k`. -/
theorem panelBreakCount_le (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) : panelBreakCount C ε ≤ k :=
  (panelBreakAux_bounds C ε k (le_refl k)).2

/-- The `panelBreakCount C ε` Householder vectors generated before early termination in `QRDM2`. -/
noncomputable def panelBreakVecs (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) :
    Fin (panelBreakCount C ε) → EuclideanSpace ℝ (Fin m) :=
  fun p ↦ panelHouseholderVecs C (Fin.castLE (panelBreakCount_le C ε) p)

/-- Definitional formula for `Matrix.panelBreakVecs`. -/
theorem panelBreakVecs_def (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) :
    panelBreakVecs C ε =
      fun p ↦ panelHouseholderVecs C (Fin.castLE (panelBreakCount_le C ε) p) := by rfl

@[simp, grind =] theorem panelBreakVecs_apply (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (p : Fin (panelBreakCount C ε)) :
    panelBreakVecs C ε p = panelHouseholderVecs C (Fin.castLE (panelBreakCount_le C ε) p) := by rfl

/-- Each early-break Householder vector `panelBreakVecs C ε p` vanishes strictly above row `p`, so
`compactWYY (panelBreakVecs C ε)` is lower trapezoidal. -/
theorem panelBreakVecs_eq_zero_of_lt (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (p : Fin (panelBreakCount C ε)) (i : Fin m) (hip : (i : ℕ) < (p : ℕ)) :
    panelBreakVecs C ε p i = 0 := by
  rw [panelBreakVecs_apply]
  exact panelHouseholderVecs_eq_zero_of_lt C (Fin.castLE (panelBreakCount_le C ε) p) i hip

private lemma compactWYMatrix_panelBreakVecs_transpose_mul_eq_panelState
    (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) :
    (compactWYMatrix (panelBreakVecs C ε))ᵀ * C = panelState C (panelBreakCount C ε) :=
  compactWYMatrix_panelStepVec_transpose_mul C (panelBreakCount C ε)

/-- Applying `(compactWYMatrix (panelBreakVecs C ε))ᵀ` to `C` renders the leading
`panelBreakCount C ε` columns upper trapezoidal. -/
theorem compactWYMatrix_panelBreakVecs_transpose_mul_eq_zero_of_lt
    (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (i : Fin m) (j : Fin (panelBreakCount C ε)) (hji : (j : ℕ) < (i : ℕ)) :
    ((compactWYMatrix (panelBreakVecs C ε))ᵀ * C) i
      (Fin.castLE (panelBreakCount_le C ε) j) = 0 := by
  rw [compactWYMatrix_panelBreakVecs_transpose_mul_eq_panelState]
  have hjk : (j : ℕ) < k := lt_of_lt_of_le j.isLt (panelBreakCount_le C ε)
  change panelState C (panelBreakCount C ε) i ⟨j, hjk⟩ = 0
  rw [panelState_col_eq_of_lt C hjk (by omega) i]
  exact panelState_succ_apply_eq_zero_of_lt C hjk hji

/-- If `0 < k` and the first column of `C` has Euclidean norm at least `ε`, the early-break loop
accepts at least the first column (`1 ≤ panelBreakCount C ε`). -/
theorem one_le_panelBreakCount (C : Matrix (Fin m) (Fin k) ℝ) {ε : ℝ}
    (hk : 0 < k) (hε : ε ≤ ‖WithLp.toLp 2 (fun i ↦ C i ⟨0, hk⟩)‖) :
    1 ≤ panelBreakCount C ε := by
  by_contra hlt
  have hzero : panelBreakAux C ε k (le_refl k) = 0 := by change panelBreakCount C ε = 0; omega
  have hsub : ‖panelSubcol C 0 hk‖ < ε := panelBreakAux_lt_aux C ε k (le_refl k) hzero hk
  linarith [norm_panelSubcol_zero C hk]

/-- Whenever `0 < ε`, the early-break step count `panelBreakCount C ε` never exceeds the row count
`m` of `C : Matrix (Fin m) (Fin k) ℝ`. -/
theorem panelBreakCount_le_rows_of_pos (C : Matrix (Fin m) (Fin k) ℝ) {ε : ℝ} (hε : 0 < ε) :
    panelBreakCount C ε ≤ m := by
  by_contra hgt
  have hlt : m < panelBreakCount C ε := Nat.lt_of_not_le hgt
  have hacc := panelBreakAux_accepted C ε k (le_refl k) hlt (by simp)
  have hsub0 : panelSubcol (panelState C m) m
      (lt_of_lt_of_le hlt (panelBreakCount_le C ε)) = 0 := by
    ext r; exact Fin.elim0 (Fin.cast (Nat.sub_self m) r)
  rw [hsub0, norm_zero] at hacc
  linarith

/-- Every accepted diagonal entry `p : Fin (panelBreakCount C ε)` (when `panelBreakCount C ε ≤ m`)
has modulus at least `ε`. -/
theorem le_abs_compactWYMatrix_panelBreakVecs_diag_of_le (C : Matrix (Fin m) (Fin k) ℝ) {ε : ℝ}
    (hlm : panelBreakCount C ε ≤ m) (p : Fin (panelBreakCount C ε)) :
    ε ≤ |((compactWYMatrix (panelBreakVecs C ε))ᵀ * C)
      (Fin.castLE hlm p) (Fin.castLE (panelBreakCount_le C ε) p)| := by
  rw [compactWYMatrix_panelBreakVecs_transpose_mul_eq_panelState]
  have hpk : (p : ℕ) < k := lt_of_lt_of_le p.isLt (panelBreakCount_le C ε)
  have hpm : (p : ℕ) < m := lt_of_lt_of_le p.isLt hlm
  change ε ≤ |panelState C (panelBreakCount C ε) ⟨p, hpm⟩ ⟨p, hpk⟩|
  rw [panelState_col_eq_of_lt C hpk (by omega), abs_panelState_succ_diag C hpk hpm]
  exact panelBreakAux_accepted C ε k (le_refl k) p.isLt (by simp)

/-- Every accepted diagonal entry `p : Fin (panelBreakCount C ε)` (when `k ≤ m`) has modulus at
least `ε`. -/
theorem le_abs_compactWYMatrix_panelBreakVecs_diag (C : Matrix (Fin m) (Fin k) ℝ)
    (hkm : k ≤ m) (ε : ℝ) (p : Fin (panelBreakCount C ε)) :
    ε ≤ |((compactWYMatrix (panelBreakVecs C ε))ᵀ * C)
      (Fin.castLE ((panelBreakCount_le C ε).trans hkm) p)
      (Fin.castLE (panelBreakCount_le C ε) p)| :=
  le_abs_compactWYMatrix_panelBreakVecs_diag_of_le C ((panelBreakCount_le C ε).trans hkm) p

/-- Whenever `panelBreakCount C ε < k`, the active trailing subcolumn at index
`l = panelBreakCount C ε` of `(compactWYMatrix (panelBreakVecs C ε))ᵀ * C` has Euclidean norm
strictly below `ε`. -/
theorem subcol_norm_lt_of_panelBreakCount_lt (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ)
    (hl : panelBreakCount C ε < k) :
    ‖WithLp.toLp 2 (fun r : Fin (m - panelBreakCount C ε) ↦
      ((compactWYMatrix (panelBreakVecs C ε))ᵀ * C)
        ⟨panelBreakCount C ε + r, by omega⟩ ⟨panelBreakCount C ε, hl⟩)‖ < ε := by
  rw [compactWYMatrix_panelBreakVecs_transpose_mul_eq_panelState]
  exact panelBreakAux_lt C ε k (le_refl k) hl

/-- Either `panelBreakCount C ε = k` (no break occurred) or `panelBreakCount C ε < k` and the
active trailing subcolumn norm at `panelBreakCount C ε` is strictly less than `ε`. -/
theorem panelBreakCount_eq_or_subcol_norm_lt (C : Matrix (Fin m) (Fin k) ℝ) (ε : ℝ) :
    panelBreakCount C ε = k ∨ ∃ hl : panelBreakCount C ε < k,
      ‖WithLp.toLp 2 (fun r : Fin (m - panelBreakCount C ε) ↦
        ((compactWYMatrix (panelBreakVecs C ε))ᵀ * C)
          ⟨panelBreakCount C ε + r, by omega⟩ ⟨panelBreakCount C ε, hl⟩)‖ < ε := by
  rcases eq_or_lt_of_le (panelBreakCount_le C ε) with heq | hlt
  · exact Or.inl heq
  · exact Or.inr ⟨hlt, subcol_norm_lt_of_panelBreakCount_lt C ε hlt⟩

/-- Complete specification of the `QRDM2` early-break modified panel reduction when `k ≤ m`,
`0 < k`, and the leading column norm is at least `ε`. -/
theorem panelBreak_spec (C : Matrix (Fin m) (Fin k) ℝ) (hkm : k ≤ m) {ε : ℝ}
    (hk : 0 < k) (hε : ε ≤ ‖WithLp.toLp 2 (fun i ↦ C i ⟨0, hk⟩)‖) :
    1 ≤ panelBreakCount C ε ∧
      (∀ p : Fin (panelBreakCount C ε),
        ε ≤ |((compactWYMatrix (panelBreakVecs C ε))ᵀ * C)
          (Fin.castLE ((panelBreakCount_le C ε).trans hkm) p)
          (Fin.castLE (panelBreakCount_le C ε) p)|) ∧
      (panelBreakCount C ε = k ∨ ∃ hl : panelBreakCount C ε < k,
        ‖WithLp.toLp 2 (fun r : Fin (m - panelBreakCount C ε) ↦
          ((compactWYMatrix (panelBreakVecs C ε))ᵀ * C)
            ⟨panelBreakCount C ε + r, by omega⟩ ⟨panelBreakCount C ε, hl⟩)‖ < ε) :=
  ⟨one_le_panelBreakCount C hk hε, le_abs_compactWYMatrix_panelBreakVecs_diag C hkm ε,
    panelBreakCount_eq_or_subcol_norm_lt C ε⟩

end PanelQR

/-! ### 3. Transposition swap-chain column permutations -/

section SwapChainPerm

/-- Permutation of `Fin n` constructed as a chain of `k` transpositions moving an injective column
selection `sel : Fin k ↪ Fin n` (`k ≤ n`) into the leading positions `0, …, k - 1`. -/
def swapLeadingPerm : {k n : ℕ} → k ≤ n → (Fin k ↪ Fin n) → Equiv.Perm (Fin n)
  | 0, _, _, _ => 1
  | k + 1, _, hkn, sel =>
    let σ₀ := swapLeadingPerm (Nat.le_of_succ_le hkn) (Fin.castSuccEmb.trans sel)
    σ₀ * Equiv.swap ⟨k, hkn⟩ (σ₀⁻¹ (sel (Fin.last k)))

@[simp, grind =] theorem swapLeadingPerm_zero {n : ℕ} (h : 0 ≤ n) (sel : Fin 0 ↪ Fin n) :
    swapLeadingPerm h sel = 1 := by rfl

/-- Step recurrence for `Matrix.swapLeadingPerm` on `k + 1` selected columns. -/
theorem swapLeadingPerm_succ {k n : ℕ} (hkn : k + 1 ≤ n) (sel : Fin (k + 1) ↪ Fin n) :
    swapLeadingPerm hkn sel =
      let σ₀ := swapLeadingPerm (Nat.le_of_succ_le hkn) (Fin.castSuccEmb.trans sel)
      σ₀ * Equiv.swap ⟨k, hkn⟩ (σ₀⁻¹ (sel (Fin.last k))) := by rfl

/-- `swapLeadingPerm hkn sel` maps every leading index `Fin.castLE hkn p` (`p : Fin k`) to
`sel p`. -/
@[simp, grind =] theorem swapLeadingPerm_castLE {k n : ℕ} (hkn : k ≤ n) (sel : Fin k ↪ Fin n)
    (p : Fin k) : swapLeadingPerm hkn sel (Fin.castLE hkn p) = sel p := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    rw [swapLeadingPerm_succ]
    set hkn₀ : k ≤ n := Nat.le_of_succ_le hkn
    set sel₀ : Fin k ↪ Fin n := Fin.castSuccEmb.trans sel
    set σ₀ : Equiv.Perm (Fin n) := swapLeadingPerm hkn₀ sel₀
    refine Fin.lastCases ?_ (fun q ↦ ?_) p
    · have hcast : Fin.castLE hkn (Fin.last k) = ⟨k, hkn⟩ := rfl
      rw [hcast, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.inv_def,
        σ₀.apply_symm_apply]
    · have hcast : Fin.castLE hkn q.castSucc = Fin.castLE hkn₀ q := rfl
      have hne₁ : Fin.castLE hkn₀ q ≠ ⟨k, hkn⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [Fin.val_castLE] at hv; omega
      have hne₂ : Fin.castLE hkn₀ q ≠ σ₀⁻¹ (sel (Fin.last k)) := fun h ↦ by
        have happly : σ₀ (Fin.castLE hkn₀ q) = sel (Fin.last k) := by
          rw [h, Equiv.Perm.inv_def, σ₀.apply_symm_apply]
        rw [ih hkn₀ sel₀ q] at happly
        have hq : q.castSucc = Fin.last k := sel.injective happly
        have hv := congrArg Fin.val hq; simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
      rw [hcast, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]
      exact ih hkn₀ sel₀ q

/-- `swapLeadingPerm hkn sel` factors as the product of a list of at most `k` transpositions
`Equiv.swap`. -/
theorem exists_swap_list_swapLeadingPerm {k n : ℕ} (hkn : k ≤ n) (sel : Fin k ↪ Fin n) :
    ∃ L : List (Fin n × Fin n),
      L.length ≤ k ∧ swapLeadingPerm hkn sel = (L.map fun p ↦ Equiv.swap p.1 p.2).prod := by
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih =>
    set hkn₀ : k ≤ n := Nat.le_of_succ_le hkn
    set sel₀ : Fin k ↪ Fin n := Fin.castSuccEmb.trans sel
    obtain ⟨L₀, hlen₀, hprod₀⟩ := ih hkn₀ sel₀
    let pair : Fin n × Fin n := (⟨k, hkn⟩, (swapLeadingPerm hkn₀ sel₀)⁻¹ (sel (Fin.last k)))
    refine ⟨L₀ ++ [pair], by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [swapLeadingPerm_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← hprod₀]

/-- Right-multiplying column-permutation matrix `Π_σ ∈ M_{n × n}(ℝ)` with entries
`Π_σ i j = 1` if `i = σ j` and `0` otherwise, satisfying `(A * colPermMatrix σ) i j = A i (σ j)`. -/
def colPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

/-- Definitional formula for `Matrix.colPermMatrix`. -/
theorem colPermMatrix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    colPermMatrix σ = Matrix.of fun i j ↦ if i = σ j then 1 else 0 := by rfl

@[simp, grind =] theorem colPermMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    colPermMatrix σ i j = if i = σ j then 1 else 0 := by rfl

/-- Right-multiplying `A` by `colPermMatrix σ` permutes columns via `j ↦ σ j`. -/
@[simp, grind =] theorem mul_colPermMatrix_apply {m : Type*} {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (i : m) (j : Fin n) :
    (A * colPermMatrix σ) i j = A i (σ j) := by rw [Matrix.mul_apply]; simp [colPermMatrix]

/-- The column-permutation matrix of the identity permutation is `1`. -/
@[simp, grind =] theorem colPermMatrix_one {n : ℕ} :
    colPermMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [colPermMatrix_apply, Matrix.one_apply, hij]

/-- `colPermMatrix` is covariant under permutation multiplication:
`colPermMatrix (σ * τ) = colPermMatrix σ * colPermMatrix τ`. -/
theorem colPermMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    colPermMatrix (σ * τ) = colPermMatrix σ * colPermMatrix τ := by
  ext i j
  rw [mul_colPermMatrix_apply, colPermMatrix_apply, colPermMatrix_apply, Equiv.Perm.mul_apply]

/-- Transpose of a column-permutation matrix equals the column-permutation matrix of `σ⁻¹`. -/
@[simp, grind =] theorem transpose_colPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (colPermMatrix σ)ᵀ = colPermMatrix σ⁻¹ := by
  ext i j; rw [transpose_apply, colPermMatrix_apply, colPermMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [h1, Equiv.Perm.inv_def, σ.symm_apply_apply]) h2
  · exact absurd (by rw [h2, Equiv.Perm.inv_def, σ.apply_symm_apply]) h1
  · rfl

/-- Every column-permutation matrix belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem colPermMatrix_mem_orthogonalGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    colPermMatrix σ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_colPermMatrix, ← colPermMatrix_mul, mul_inv_cancel,
    colPermMatrix_one]

/-- Right-multiplying `A` by `colPermMatrix (swapLeadingPerm hkn sel)` places column `sel p` at
leading index `Fin.castLE hkn p` for every `p : Fin k`. -/
@[grind =] theorem mul_colPermMatrix_swapLeadingPerm_castLE {m : Type*} {k n : ℕ}
    (A : Matrix m (Fin n) ℝ) (hkn : k ≤ n) (sel : Fin k ↪ Fin n) (i : m) (p : Fin k) :
    (A * colPermMatrix (swapLeadingPerm hkn sel)) i (Fin.castLE hkn p) = A i (sel p) := by
  rw [mul_colPermMatrix_apply, swapLeadingPerm_castLE]

end SwapChainPerm

end Papers.arxiv_2106_03138
