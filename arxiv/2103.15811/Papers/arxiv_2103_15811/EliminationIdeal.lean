module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_15811.Defs

/-!
# Elimination Ideal Polynomials and SOS Optimization Remark for `λ(S^{4,2})`

Formalizes the quadratic matrix identity `X * X = 3 • X + 4 • 1` for real symmetric `4 × 4`
matrices with eigenvalues `(4, 4, -1, -1)`, the linear and quartic polynomials `L` and `F` from
the elimination ideal `J`, the direct algebraic link showing that the `2 × 2` principal minors
of any such matrix satisfy `L = 0` and `(m_{01} - m_{23})^2 * F = 0`, the strict negativity of
`F` on the unit `5`-simplex `Δ`, the nonexistence of common nonnegative zeros of `L` and `F`,
and the nonnegative root witness `(0, 0, 0, 0, 16/5)` of `F`.

## Main declarations

- `Papers.arxiv_2103_15811.trace_eq_six_of_charpoly`,
  `Papers.arxiv_2103_15811.sq_eq_three_mul_add_four`: trace and quadratic identity for
  real symmetric `4 × 4` matrices with spectrum `(4, 4, -1, -1)`.
- `Papers.arxiv_2103_15811.paperIdealPolyL`, `Papers.arxiv_2103_15811.paperIdealPolyF`:
  linear and quartic polynomials `L` and `F` from the elimination ideal `J`.
- `Papers.arxiv_2103_15811.paperIdealPolyL_eq_zero_of_charpoly`,
  `Papers.arxiv_2103_15811.sq_mul_paperIdealPolyF_eq_zero_of_charpoly`,
  `Papers.arxiv_2103_15811.paperIdealPolyF_eq_zero_of_charpoly_of_ne`: algebraic link from
  symmetric matrices with spectrum `(4, 4, -1, -1)` to the elimination polynomials `L` and `F`.
- `Papers.arxiv_2103_15811.paperIdealPolyF_neg_on_unitSimplex`,
  `Papers.arxiv_2103_15811.one_lt_sum_of_paperIdealPolyF_eq_zero`,
  `Papers.arxiv_2103_15811.no_nonneg_common_zero_paperIdealPolyL_paperIdealPolyF`,
  `Papers.arxiv_2103_15811.paperIdealPolyF_witness_sixteen_fifths`: unit-simplex bound,
  absence of common nonnegative zeros, and boundary witness `(0, 0, 0, 0, 16/5)`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`), Section 4 (lines 180–375
and ``, lines 410–412).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial

section MatrixIdentities

/-- Any `4 × 4` real matrix with characteristic polynomial `(X - 4)^2 (X + 1)^2` has trace `6`. -/
theorem trace_eq_six_of_charpoly {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hcp : X.charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((![4, 4, -1, -1] : Fin 4 → ℝ) i))) :
    X.trace = 6 := by
  have htr := Matrix.trace_eq_neg_charpoly_coeff X
  rw [Fintype.card_fin] at htr
  have hcp_exp : X.charpoly =
      Polynomial.X ^ 4 - Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 2 +
        Polynomial.C 24 * Polynomial.X + Polynomial.C 16 := by
    rw [hcp, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_neg, map_one, map_ofNat]
    ring
  rw [htr, hcp_exp]
  simp only [show (4 - 1 : ℕ) = 3 from rfl, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul,
    coeff_X, coeff_C]
  norm_num

/-- Any real symmetric `4 × 4` matrix with characteristic polynomial `(X - 4)^2 (X + 1)^2`
satisfies `X * X = 3 • X + 4 • 1`. -/
theorem sq_eq_three_mul_add_four {X : Matrix (Fin 4) (Fin 4) ℝ} (hXh : X.IsHermitian)
    (hcp : X.charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((![4, 4, -1, -1] : Fin 4 → ℝ) i))) :
    X * X = (3 : ℝ) • X + (4 : ℝ) • 1 := by
  have hcp' :
      X.charpoly = (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X - Polynomial.C 4) ^ 2 := by
    rw [hcp, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_neg, map_one, map_ofNat]
    ring
  have hch := Matrix.aeval_self_charpoly X
  rw [hcp', map_pow] at hch
  let Y : Matrix (Fin 4) (Fin 4) ℝ := X ^ 2 - (3 : ℝ) • X - (4 : ℝ) • 1
  have hYeq :
      Polynomial.aeval X
          (Polynomial.X ^ 2 - Polynomial.C (3 : ℝ) * Polynomial.X -
            Polynomial.C (4 : ℝ) : ℝ[X]) = Y := by
    simp only [Y, map_sub, map_pow, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  rw [hYeq, sq] at hch
  have hYh : Y.IsHermitian := by
    have hX2 : (X ^ 2).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hXh.eq]
    have h3 : ((3 : ℝ) • X).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hXh.eq]
    have h4 : ((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, isHermitian_one.eq]
    exact (hX2.sub h3).sub h4
  have htr0 : (Y * Y).trace = 0 := by rw [hch, Matrix.trace_zero]
  have htr_sum : (Y * Y).trace = ∑ i : Fin 4, ∑ j : Fin 4, Y i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hYji : Y j i = Y i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hYh.eq i) j
    rw [hYji, sq]
  rw [htr_sum] at htr0
  have htr_zero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp htr0
  have hY0 : Y = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (htr_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hi
  have hsub : X ^ 2 = (3 : ℝ) • X + (4 : ℝ) • 1 := by
    rw [← sub_eq_zero, sub_add_eq_sub_sub]
    exact hY0
  rw [← sq]
  exact hsub

end MatrixIdentities

section EliminationPolynomials

/-- The linear polynomial `L(m_12, m_13, m_14, m_23, m_24, m_34) = ∑ m_ij - 1` from the
elimination ideal `J`. -/
def paperIdealPolyL (m12 m13 m14 m23 m24 m34 : ℝ) : ℝ :=
  m12 + m13 + m14 + m23 + m24 + m34 - 1

/-- Definitional unfolding of `paperIdealPolyL`. -/
theorem paperIdealPolyL_def (m12 m13 m14 m23 m24 m34 : ℝ) :
    paperIdealPolyL m12 m13 m14 m23 m24 m34 = m12 + m13 + m14 + m23 + m24 + m34 - 1 := by
  rfl

/-- The degree-`4` polynomial `F(m_13, m_14, m_23, m_24, m_34)` from the elimination ideal `J`. -/
def paperIdealPolyF (m13 m14 m23 m24 m34 : ℝ) : ℝ :=
  -2816 - 256 * (m13 + m14 + m23 + m24 + m34) - 50 * m34 ^ 3 - 7 * m34 ^ 2 + 32 * m34 +
    192 * (m14 * m24 + m13 * m14 + m13 * m23 + m23 * m24) +
    256 * (m13 ^ 2 + m14 ^ 2 + m23 ^ 2 + m24 ^ 2 + m34 ^ 2) +
    160 * (m14 * m23 + m13 * m24) + 96 * (m13 * m34 + m14 * m34 + m23 * m34 + m24 * m34) +
    64 * (m13 ^ 2 * m14 + m13 * m14 ^ 2 + m13 ^ 2 * m23 + m13 * m23 ^ 2 +
      m14 ^ 2 * m24 + m23 ^ 2 * m24 + m14 * m24 ^ 2 + m23 * m24 ^ 2) +
    112 * (m13 * m14 * m23 + m13 * m14 * m24 + m13 * m23 * m24 + m14 * m23 * m24) +
    128 * (m14 ^ 2 * m23 + m14 * m23 ^ 2 + m13 ^ 2 * m24 + m13 * m24 ^ 2 +
      m13 ^ 2 * m34 + m14 ^ 2 * m34 + m23 ^ 2 * m34 + m24 ^ 2 * m34) +
    240 * (m13 * m14 * m34 + m13 * m23 * m34 + m14 * m24 * m34 + m23 * m24 * m34) +
    206 * (m14 * m23 * m34 + m13 * m24 * m34) +
    78 * (m13 * m34 ^ 2 + m14 * m34 ^ 2 + m23 * m34 ^ 2 + m24 * m34 ^ 2) +
    16 * (m13 ^ 2 * m14 * m23 + m13 * m14 ^ 2 * m23 + m13 * m14 * m23 ^ 2 +
      m13 ^ 2 * m14 * m24 + m13 * m14 ^ 2 * m24 + m13 ^ 2 * m23 * m24 +
      m14 ^ 2 * m23 * m24 + m13 * m23 ^ 2 * m24 + m14 * m23 ^ 2 * m24 +
      m13 * m14 * m24 ^ 2 + m13 * m23 * m24 ^ 2 + m14 * m23 * m24 ^ 2 +
      m13 ^ 2 * m14 * m34 + m13 * m14 ^ 2 * m34 + m13 ^ 2 * m23 * m34 +
      m13 * m23 ^ 2 * m34 + m14 ^ 2 * m24 * m34 + m23 ^ 2 * m24 * m34 +
      m14 * m24 ^ 2 * m34 + m23 * m24 ^ 2 * m34) +
    25 * (m14 ^ 2 * m23 ^ 2 + m13 ^ 2 * m24 ^ 2 + m13 ^ 2 * m34 ^ 2 +
      m14 ^ 2 * m34 ^ 2 + m23 ^ 2 * m34 ^ 2 + m24 ^ 2 * m34 ^ 2 + m34 ^ 4) +
    82 * (m13 * m14 * m23 * m34 + m13 * m14 * m24 * m34 +
      m13 * m23 * m24 * m34 + m14 * m23 * m24 * m34) +
    14 * m13 * m14 * m23 * m24 +
    50 * (m14 ^ 2 * m23 * m34 + m14 * m23 ^ 2 * m34 + m13 ^ 2 * m24 * m34 +
      m13 * m24 ^ 2 * m34 + m13 * m34 ^ 3 + m14 * m34 ^ 3 +
      m23 * m34 ^ 3 + m24 * m34 ^ 3) +
    66 * (m13 * m14 * m34 ^ 2 + m13 * m23 * m34 ^ 2 +
      m14 * m24 * m34 ^ 2 + m23 * m24 * m34 ^ 2) +
    100 * (m14 * m23 * m34 ^ 2 + m13 * m24 * m34 ^ 2)

/-- Definitional unfolding of `paperIdealPolyF`. -/
theorem paperIdealPolyF_def (m13 m14 m23 m24 m34 : ℝ) :
    paperIdealPolyF m13 m14 m23 m24 m34 =
      -2816 - 256 * (m13 + m14 + m23 + m24 + m34) - 50 * m34 ^ 3 - 7 * m34 ^ 2 + 32 * m34 +
        192 * (m14 * m24 + m13 * m14 + m13 * m23 + m23 * m24) +
        256 * (m13 ^ 2 + m14 ^ 2 + m23 ^ 2 + m24 ^ 2 + m34 ^ 2) +
        160 * (m14 * m23 + m13 * m24) + 96 * (m13 * m34 + m14 * m34 + m23 * m34 + m24 * m34) +
        64 * (m13 ^ 2 * m14 + m13 * m14 ^ 2 + m13 ^ 2 * m23 + m13 * m23 ^ 2 +
          m14 ^ 2 * m24 + m23 ^ 2 * m24 + m14 * m24 ^ 2 + m23 * m24 ^ 2) +
        112 * (m13 * m14 * m23 + m13 * m14 * m24 + m13 * m23 * m24 + m14 * m23 * m24) +
        128 * (m14 ^ 2 * m23 + m14 * m23 ^ 2 + m13 ^ 2 * m24 + m13 * m24 ^ 2 +
          m13 ^ 2 * m34 + m14 ^ 2 * m34 + m23 ^ 2 * m34 + m24 ^ 2 * m34) +
        240 * (m13 * m14 * m34 + m13 * m23 * m34 + m14 * m24 * m34 + m23 * m24 * m34) +
        206 * (m14 * m23 * m34 + m13 * m24 * m34) +
        78 * (m13 * m34 ^ 2 + m14 * m34 ^ 2 + m23 * m34 ^ 2 + m24 * m34 ^ 2) +
        16 * (m13 ^ 2 * m14 * m23 + m13 * m14 ^ 2 * m23 + m13 * m14 * m23 ^ 2 +
          m13 ^ 2 * m14 * m24 + m13 * m14 ^ 2 * m24 + m13 ^ 2 * m23 * m24 +
          m14 ^ 2 * m23 * m24 + m13 * m23 ^ 2 * m24 + m14 * m23 ^ 2 * m24 +
          m13 * m14 * m24 ^ 2 + m13 * m23 * m24 ^ 2 + m14 * m23 * m24 ^ 2 +
          m13 ^ 2 * m14 * m34 + m13 * m14 ^ 2 * m34 + m13 ^ 2 * m23 * m34 +
          m13 * m23 ^ 2 * m34 + m14 ^ 2 * m24 * m34 + m23 ^ 2 * m24 * m34 +
          m14 * m24 ^ 2 * m34 + m23 * m24 ^ 2 * m34) +
        25 * (m14 ^ 2 * m23 ^ 2 + m13 ^ 2 * m24 ^ 2 + m13 ^ 2 * m34 ^ 2 +
          m14 ^ 2 * m34 ^ 2 + m23 ^ 2 * m34 ^ 2 + m24 ^ 2 * m34 ^ 2 + m34 ^ 4) +
        82 * (m13 * m14 * m23 * m34 + m13 * m14 * m24 * m34 +
          m13 * m23 * m24 * m34 + m14 * m23 * m24 * m34) +
        14 * m13 * m14 * m23 * m24 +
        50 * (m14 ^ 2 * m23 * m34 + m14 * m23 ^ 2 * m34 + m13 ^ 2 * m24 * m34 +
          m13 * m24 ^ 2 * m34 + m13 * m34 ^ 3 + m14 * m34 ^ 3 +
          m23 * m34 ^ 3 + m24 * m34 ^ 3) +
        66 * (m13 * m14 * m34 ^ 2 + m13 * m23 * m34 ^ 2 +
          m14 * m24 * m34 ^ 2 + m23 * m24 * m34 ^ 2) +
        100 * (m14 * m23 * m34 ^ 2 + m13 * m24 * m34 ^ 2) := by
  rfl

private lemma diag_minor_equations {X : Matrix (Fin 4) (Fin 4) ℝ} (hXh : X.IsHermitian)
    (hcp : X.charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((![4, 4, -1, -1] : Fin 4 → ℝ) i))) :
    let m01 := X 0 0 * X 1 1 - X 0 1 ^ 2
    let m02 := X 0 0 * X 2 2 - X 0 2 ^ 2
    let m03 := X 0 0 * X 3 3 - X 0 3 ^ 2
    let m12 := X 1 1 * X 2 2 - X 1 2 ^ 2
    let m13 := X 1 1 * X 3 3 - X 1 3 ^ 2
    let m23 := X 2 2 * X 3 3 - X 2 3 ^ 2
    3 * X 0 0 = 4 + m01 + m02 + m03 ∧
      3 * X 1 1 = 4 + m01 + m12 + m13 ∧
      3 * X 2 2 = 4 + m02 + m12 + m23 ∧
      3 * X 3 3 = 4 + m03 + m13 + m23 ∧
      m01 + m02 + m03 + m12 + m13 + m23 = 1 := by
  have htr : X.trace = 6 := trace_eq_six_of_charpoly hcp
  have hsq : X * X = (3 : ℝ) • X + (4 : ℝ) • 1 := sq_eq_three_mul_add_four hXh hcp
  have hsym : ∀ i j : Fin 4, X j i = X i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hXh.eq i) j
  have htr4 : X 0 0 + X 1 1 + X 2 2 + X 3 3 = 6 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using htr
  have hdiag (i : Fin 4) : (X * X) i i = 3 * X i i + 4 := by
    simpa using congr_fun (congr_fun hsq i) i
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  have hd2 := hdiag 2
  have hd3 := hdiag 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2,
    hsym 1 3, hsym 2 3] at hd0 hd1 hd2 hd3
  have h0 : 3 * X 0 0 = 4 + (X 0 0 * X 1 1 - X 0 1 ^ 2) + (X 0 0 * X 2 2 - X 0 2 ^ 2) +
      (X 0 0 * X 3 3 - X 0 3 ^ 2) := by
    linear_combination hd0 - X 0 0 * htr4
  have h1 : 3 * X 1 1 = 4 + (X 0 0 * X 1 1 - X 0 1 ^ 2) + (X 1 1 * X 2 2 - X 1 2 ^ 2) +
      (X 1 1 * X 3 3 - X 1 3 ^ 2) := by
    linear_combination hd1 - X 1 1 * htr4
  have h2 : 3 * X 2 2 = 4 + (X 0 0 * X 2 2 - X 0 2 ^ 2) + (X 1 1 * X 2 2 - X 1 2 ^ 2) +
      (X 2 2 * X 3 3 - X 2 3 ^ 2) := by
    linear_combination hd2 - X 2 2 * htr4
  have h3 : 3 * X 3 3 = 4 + (X 0 0 * X 3 3 - X 0 3 ^ 2) + (X 1 1 * X 3 3 - X 1 3 ^ 2) +
      (X 2 2 * X 3 3 - X 2 3 ^ 2) := by
    linear_combination hd3 - X 3 3 * htr4
  exact ⟨h0, h1, h2, h3, by linarith only [htr4, h0, h1, h2, h3]⟩

/-- The six `2 × 2` principal minors of any real symmetric `4 × 4` matrix with characteristic
polynomial `(X - 4)^2 (X + 1)^2` satisfy the linear elimination equation `L = 0`. -/
theorem paperIdealPolyL_eq_zero_of_charpoly {X : Matrix (Fin 4) (Fin 4) ℝ} (hXh : X.IsHermitian)
    (hcp : X.charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((![4, 4, -1, -1] : Fin 4 → ℝ) i))) :
    paperIdealPolyL
      (X 0 0 * X 1 1 - X 0 1 ^ 2) (X 0 0 * X 2 2 - X 0 2 ^ 2) (X 0 0 * X 3 3 - X 0 3 ^ 2)
      (X 1 1 * X 2 2 - X 1 2 ^ 2) (X 1 1 * X 3 3 - X 1 3 ^ 2)
      (X 2 2 * X 3 3 - X 2 3 ^ 2) = 0 := by
  have hsum := (diag_minor_equations hXh hcp).2.2.2.2
  rw [paperIdealPolyL_def]
  linarith only [hsum]

private lemma resultant_algebra_step (d a01 a02 a03 a12 a13 u2 u3 R S2 S3 T F : ℝ)
    (hdiff : a02 * a12 - a03 * a13 = d * (-a01 * (u2 - u3) + 9 * R))
    (hprod2 : a02 * a12 = a01 * u2 ^ 2 + 9 * S2)
    (hprod3 : a03 * a13 = a01 * u3 ^ 2 + 9 * S3)
    (hquad : (u2 - u3) ^ 2 - 2 * (u2 ^ 2 + u3 ^ 2) + d ^ 2 = 9 * (2 * d - 9))
    (hT : a01 * (2 * d - 9) - 2 * (R * (u2 - u3) + S2 + S3) = T)
    (hF : a01 * T + 9 * R ^ 2 = F) :
    (d ^ 2 * a01 - a02 * a12 - a03 * a13) ^ 2 - 4 * a02 * a12 * a03 * a13 =
      9 * d ^ 2 * F := by
  calc
    (d ^ 2 * a01 - a02 * a12 - a03 * a13) ^ 2 - 4 * a02 * a12 * a03 * a13
      = (a02 * a12 - a03 * a13) ^ 2 - 2 * d ^ 2 * a01 * (a02 * a12 + a03 * a13) +
          d ^ 4 * a01 ^ 2 := by ring
    _ = (d * (-a01 * (u2 - u3) + 9 * R)) ^ 2 -
          2 * d ^ 2 * a01 * (a01 * (u2 ^ 2 + u3 ^ 2) + 9 * (S2 + S3)) +
          d ^ 4 * a01 ^ 2 := by rw [hdiff, hprod2, hprod3]; ring
    _ = d ^ 2 * (a01 ^ 2 * ((u2 - u3) ^ 2 - 2 * (u2 ^ 2 + u3 ^ 2) + d ^ 2) -
          18 * a01 * (R * (u2 - u3) + S2 + S3) + 81 * R ^ 2) := by ring
    _ = 9 * d ^ 2 * (a01 * (a01 * (2 * d - 9) - 2 * (R * (u2 - u3) + S2 + S3)) +
          9 * R ^ 2) := by rw [hquad]; ring
    _ = 9 * d ^ 2 * (a01 * T + 9 * R ^ 2) := by rw [hT]
    _ = 9 * d ^ 2 * F := by rw [hF]

private lemma paperIdealPolyF_eq_a01_mul_T_add_sq (m02 m03 m12 m13 m23 : ℝ) :
    let m01 := 1 - m02 - m03 - m12 - m13 - m23
    let a01 := (4 + m01 + m02 + m03) * (4 + m01 + m12 + m13) - 9 * m01
    let R := m02 * m12 - m03 * m13 + 4 * (m02 + m12 - m03 - m13)
    let T := 16 * (m02 * m03 + m12 * m13) - 9 * (m02 * m12 + m03 * m13) +
      25 * (m02 * m13 + m03 * m12) + (25 * m23 + 28) * (m02 + m03 + m12 + m13) +
      25 * m23 ^ 2 - 25 * m23 - 176
    a01 * T + 9 * R ^ 2 = paperIdealPolyF m02 m03 m12 m13 m23 := by
  intro m01 a01 R T
  rw [paperIdealPolyF_def]
  dsimp [a01, m01, R, T]
  ring

private lemma resultant_eq_nine_mul_sq_mul_paperIdealPolyF
    (m02 m03 m12 m13 m23 : ℝ) :
    let m01 := 1 - m02 - m03 - m12 - m13 - m23
    let u0 := 4 + m01 + m02 + m03
    let u1 := 4 + m01 + m12 + m13
    let u2 := 4 + m02 + m12 + m23
    let u3 := 4 + m03 + m13 + m23
    let d := m01 - m23
    let a01 := u0 * u1 - 9 * m01
    let a02 := u0 * u2 - 9 * m02
    let a03 := u0 * u3 - 9 * m03
    let a12 := u1 * u2 - 9 * m12
    let a13 := u1 * u3 - 9 * m13
    (d ^ 2 * a01 - a02 * a12 - a03 * a13) ^ 2 - 4 * a02 * a12 * a03 * a13 =
      9 * d ^ 2 * paperIdealPolyF m02 m03 m12 m13 m23 := by
  intro m01 u0 u1 u2 u3 d a01 a02 a03 a12 a13
  let R := m02 * m12 - m03 * m13 + 4 * (m02 + m12 - m03 - m13)
  let S2 := m01 * u2 ^ 2 - u2 * (m12 * u0 + m02 * u1) + 9 * m02 * m12
  let S3 := m01 * u3 ^ 2 - u3 * (m13 * u0 + m03 * u1) + 9 * m03 * m13
  let T := 16 * (m02 * m03 + m12 * m13) - 9 * (m02 * m12 + m03 * m13) +
    25 * (m02 * m13 + m03 * m12) + (25 * m23 + 28) * (m02 + m03 + m12 + m13) +
    25 * m23 ^ 2 - 25 * m23 - 176
  refine resultant_algebra_step d a01 a02 a03 a12 a13 u2 u3 R S2 S3 T
    (paperIdealPolyF m02 m03 m12 m13 m23) ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [a02, a12, a03, a13, d, a01, u0, u1, u2, u3, m01, R]; ring
  · dsimp [a02, a12, a01, S2]; ring
  · dsimp [a03, a13, a01, S3]; ring
  · dsimp [u2, u3, d, m01]; ring
  · dsimp [a01, d, R, u2, u3, S2, S3, u0, u1, m01, T]; ring
  · exact paperIdealPolyF_eq_a01_mul_T_add_sq m02 m03 m12 m13 m23

/-- For any real symmetric `4 × 4` matrix with characteristic polynomial `(X - 4)^2 (X + 1)^2`,
its `2 × 2` principal minors satisfy
`(m_{01} - m_{23})^2 * F(m_{02}, m_{03}, m_{12}, m_{13}, m_{23}) = 0`. -/
theorem sq_mul_paperIdealPolyF_eq_zero_of_charpoly {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hXh : X.IsHermitian)
    (hcp : X.charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((![4, 4, -1, -1] : Fin 4 → ℝ) i))) :
    ((X 0 0 * X 1 1 - X 0 1 ^ 2) - (X 2 2 * X 3 3 - X 2 3 ^ 2)) ^ 2 *
      paperIdealPolyF
        (X 0 0 * X 2 2 - X 0 2 ^ 2) (X 0 0 * X 3 3 - X 0 3 ^ 2)
        (X 1 1 * X 2 2 - X 1 2 ^ 2) (X 1 1 * X 3 3 - X 1 3 ^ 2)
        (X 2 2 * X 3 3 - X 2 3 ^ 2) = 0 := by
  have hsq : X * X = (3 : ℝ) • X + (4 : ℝ) • 1 := sq_eq_three_mul_add_four hXh hcp
  have hsym : ∀ i j : Fin 4, X j i = X i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hXh.eq i) j
  obtain ⟨heq0, heq1, heq2, heq3, hmsum⟩ := diag_minor_equations hXh hcp
  let m01 := X 0 0 * X 1 1 - X 0 1 ^ 2
  let m02 := X 0 0 * X 2 2 - X 0 2 ^ 2
  let m03 := X 0 0 * X 3 3 - X 0 3 ^ 2
  let m12 := X 1 1 * X 2 2 - X 1 2 ^ 2
  let m13 := X 1 1 * X 3 3 - X 1 3 ^ 2
  let m23 := X 2 2 * X 3 3 - X 2 3 ^ 2
  have hm01_eq : m01 = 1 - m02 - m03 - m12 - m13 - m23 := by
    dsimp [m01, m02, m03, m12, m13, m23]
    linarith only [hmsum]
  have h01_entry : (X * X) 0 1 = 3 * X 0 1 := by
    have h := congr_fun (congr_fun hsq 0) 1
    simpa using h
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hsym 1 2, hsym 1 3] at h01_entry
  have hd_lin : 3 * (X 0 0 + X 1 1 - 3) = m01 - m23 := by
    dsimp [m01, m23]
    linarith only [heq0, heq1, hmsum]
  have hrel : (m01 - m23) * (3 * X 0 1) =
      -((3 * X 0 2) * (3 * X 1 2) + (3 * X 0 3) * (3 * X 1 3)) := by
    rw [← hd_lin]
    linear_combination 9 * h01_entry
  have hres0 :
      ((m01 - m23) ^ 2 * (9 * X 0 1 ^ 2) - (9 * X 0 2 ^ 2) * (9 * X 1 2 ^ 2) -
          (9 * X 0 3 ^ 2) * (9 * X 1 3 ^ 2)) ^ 2 -
        4 * (9 * X 0 2 ^ 2) * (9 * X 1 2 ^ 2) * (9 * X 0 3 ^ 2) * (9 * X 1 3 ^ 2) = 0 := by
    have hsq1 : (m01 - m23) ^ 2 * (9 * X 0 1 ^ 2) - (9 * X 0 2 ^ 2) * (9 * X 1 2 ^ 2) -
        (9 * X 0 3 ^ 2) * (9 * X 1 3 ^ 2) =
        2 * ((3 * X 0 2) * (3 * X 1 2)) * ((3 * X 0 3) * (3 * X 1 3)) := by
      have hsq' := congrArg (fun t : ℝ ↦ t ^ 2) hrel
      linear_combination hsq'
    rw [hsq1]
    ring
  have ha01 : 9 * X 0 1 ^ 2 = (4 + m01 + m02 + m03) * (4 + m01 + m12 + m13) - 9 * m01 := by
    rw [← heq0, ← heq1]; dsimp [m01]; ring
  have ha02 : 9 * X 0 2 ^ 2 = (4 + m01 + m02 + m03) * (4 + m02 + m12 + m23) - 9 * m02 := by
    rw [← heq0, ← heq2]; dsimp [m02]; ring
  have ha03 : 9 * X 0 3 ^ 2 = (4 + m01 + m02 + m03) * (4 + m03 + m13 + m23) - 9 * m03 := by
    rw [← heq0, ← heq3]; dsimp [m03]; ring
  have ha12 : 9 * X 1 2 ^ 2 = (4 + m01 + m12 + m13) * (4 + m02 + m12 + m23) - 9 * m12 := by
    rw [← heq1, ← heq2]; dsimp [m12]; ring
  have ha13 : 9 * X 1 3 ^ 2 = (4 + m01 + m12 + m13) * (4 + m03 + m13 + m23) - 9 * m13 := by
    rw [← heq1, ← heq3]; dsimp [m13]; ring
  rw [ha01, ha02, ha03, ha12, ha13, hm01_eq] at hres0
  have hid := resultant_eq_nine_mul_sq_mul_paperIdealPolyF m02 m03 m12 m13 m23
  dsimp only at hid
  rw [hid, ← hm01_eq] at hres0
  linarith only [hres0]

/-- Whenever the opposite `2 × 2` principal minors `m_{01}` and `m_{23}` are distinct, the
remaining five `2 × 2` principal minors of a real symmetric `4 × 4` matrix with characteristic
polynomial `(X - 4)^2 (X + 1)^2` satisfy `F(m_{02}, m_{03}, m_{12}, m_{13}, m_{23}) = 0`. -/
theorem paperIdealPolyF_eq_zero_of_charpoly_of_ne {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hXh : X.IsHermitian)
    (hcp : X.charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((![4, 4, -1, -1] : Fin 4 → ℝ) i)))
    (hne : X 0 0 * X 1 1 - X 0 1 ^ 2 ≠ X 2 2 * X 3 3 - X 2 3 ^ 2) :
    paperIdealPolyF
      (X 0 0 * X 2 2 - X 0 2 ^ 2) (X 0 0 * X 3 3 - X 0 3 ^ 2)
      (X 1 1 * X 2 2 - X 1 2 ^ 2) (X 1 1 * X 3 3 - X 1 3 ^ 2)
      (X 2 2 * X 3 3 - X 2 3 ^ 2) = 0 := by
  have h := sq_mul_paperIdealPolyF_eq_zero_of_charpoly hXh hcp
  rcases mul_eq_zero.mp h with hsq | hF
  · exact False.elim (hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  · exact hF

end EliminationPolynomials

section SimplexBoundAndWitness

/-- On the unit `5`-simplex `Δ`, the polynomial `F` is strictly negative (`≤ -1155 < 0`). -/
theorem paperIdealPolyF_neg_on_unitSimplex {m13 m14 m23 m24 m34 : ℝ}
    (h13 : 0 ≤ m13) (h14 : 0 ≤ m14) (h23 : 0 ≤ m23) (h24 : 0 ≤ m24) (h34 : 0 ≤ m34)
    (hsum : m13 + m14 + m23 + m24 + m34 ≤ 1) :
    paperIdealPolyF m13 m14 m23 m24 m34 ≤ -1155 := by
  rw [paperIdealPolyF_def]
  have h13_le : m13 ≤ 1 := by linarith only [h14, h23, h24, h34, hsum]
  have h14_le : m14 ≤ 1 := by linarith only [h13, h23, h24, h34, hsum]
  have h23_le : m23 ≤ 1 := by linarith only [h13, h14, h24, h34, hsum]
  have h24_le : m24 ≤ 1 := by linarith only [h13, h14, h23, h34, hsum]
  have h34_le : m34 ≤ 1 := by linarith only [h13, h14, h23, h24, hsum]
  have hsq13 : m13 ^ 2 ≤ m13 := by nlinarith only [h13, h13_le]
  have hsq14 : m14 ^ 2 ≤ m14 := by nlinarith only [h14, h14_le]
  have hsq23 : m23 ^ 2 ≤ m23 := by nlinarith only [h23, h23_le]
  have hsq24 : m24 ^ 2 ≤ m24 := by nlinarith only [h24, h24_le]
  have hsq34 : m34 ^ 2 ≤ m34 := by nlinarith only [h34, h34_le]
  have hsq34_le1 : m34 ^ 2 ≤ 1 := hsq34.trans h34_le
  have hm4_le1 : m13 + m14 + m23 + m24 ≤ 1 := by linarith only [h34, hsum]
  have hq4_le1 : m13 ^ 2 + m14 ^ 2 + m23 ^ 2 + m24 ^ 2 ≤ 1 := by
    linarith only [hsq13, hsq14, hsq23, hsq24, hm4_le1]
  have hq5_le1 : m13 ^ 2 + m14 ^ 2 + m23 ^ 2 + m24 ^ 2 + m34 ^ 2 ≤ 1 := by
    linarith only [hsq13, hsq14, hsq23, hsq24, hsq34, hsum]
  have hm14_23 : m14 * m23 ≤ 1 := by nlinarith only [h14, h23, h14_le, h23_le]
  have hm13_24 : m13 * m24 ≤ 1 := by nlinarith only [h13, h24, h13_le, h24_le]
  have hm13_34 : m13 * m34 ≤ 1 := by nlinarith only [h13, h34, h13_le, h34_le]
  have hm14_34 : m14 * m34 ≤ 1 := by nlinarith only [h14, h34, h14_le, h34_le]
  have hm23_34 : m23 * m34 ≤ 1 := by nlinarith only [h23, h34, h23_le, h34_le]
  have hm24_34 : m24 * m34 ≤ 1 := by nlinarith only [h24, h34, h24_le, h34_le]
  have hb_quad :
      m13 ^ 2 + m14 ^ 2 + m23 ^ 2 + m24 ^ 2 + m34 ^ 2 ≤ m13 + m14 + m23 + m24 + m34 := by
    linarith only [hsq13, hsq14, hsq23, hsq24, hsq34]
  have hm34_neg : -50 * m34 ^ 3 - 7 * m34 ^ 2 ≤ 0 := by
    have : 0 ≤ m34 ^ 3 := by positivity
    have : 0 ≤ m34 ^ 2 := by positivity
    linarith only [‹0 ≤ m34 ^ 3›, ‹0 ≤ m34 ^ 2›]
  have hb_192 : m14 * m24 + m13 * m14 + m13 * m23 + m23 * m24 ≤ 1 / 4 := by
    have hsq := sq_nonneg ((m13 + m24) - (m14 + m23))
    nlinarith only [hm4_le1, h13, h14, h23, h24, hsq]
  have hb_160 : m14 * m23 + m13 * m24 ≤ 1 := by
    nlinarith only [h13, h14, h23, h24, h23_le, h24_le, hm4_le1]
  have hb_96 : m13 * m34 + m14 * m34 + m23 * m34 + m24 * m34 ≤ 1 := by
    nlinarith only [h13, h14, h23, h24, h34_le, hm4_le1]
  have hb_64 : m13 ^ 2 * m14 + m13 * m14 ^ 2 + m13 ^ 2 * m23 + m13 * m23 ^ 2 +
      m14 ^ 2 * m24 + m23 ^ 2 * m24 + m14 * m24 ^ 2 + m23 * m24 ^ 2 ≤ 1 := by
    have h1 : m13 ^ 2 * (m14 + m23) ≤ m13 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h13, h24, h34, hsum])
    have h2 : m14 ^ 2 * (m13 + m24) ≤ m14 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h14, h23, h34, hsum])
    have h3 : m23 ^ 2 * (m13 + m24) ≤ m23 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h14, h23, h34, hsum])
    have h4 : m24 ^ 2 * (m14 + m23) ≤ m24 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h13, h24, h34, hsum])
    linarith only [h1, h2, h3, h4, hq4_le1]
  have hb_112 : m13 * m14 * m23 + m13 * m14 * m24 + m13 * m23 * m24 + m14 * m23 * m24 ≤ 1 := by
    have h1 : m13 * (m14 * m23) ≤ m13 := mul_le_of_le_one_right h13 hm14_23
    have h2 : m14 * (m13 * m24) ≤ m14 := mul_le_of_le_one_right h14 hm13_24
    have h3 : m23 * (m13 * m24) ≤ m23 := mul_le_of_le_one_right h23 hm13_24
    have h4 : m24 * (m14 * m23) ≤ m24 := mul_le_of_le_one_right h24 hm14_23
    linarith only [h1, h2, h3, h4, hm4_le1]
  have hb_128 : m14 ^ 2 * m23 + m14 * m23 ^ 2 + m13 ^ 2 * m24 + m13 * m24 ^ 2 +
      m13 ^ 2 * m34 + m14 ^ 2 * m34 + m23 ^ 2 * m34 + m24 ^ 2 * m34 ≤ 1 := by
    have h1 : m14 ^ 2 * (m23 + m34) ≤ m14 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h13, h14, h24, hsum])
    have h2 : m23 ^ 2 * (m14 + m34) ≤ m23 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h13, h23, h24, hsum])
    have h3 : m13 ^ 2 * (m24 + m34) ≤ m13 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h13, h14, h23, hsum])
    have h4 : m24 ^ 2 * (m13 + m34) ≤ m24 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h14, h23, h24, hsum])
    linarith only [h1, h2, h3, h4, hq4_le1]
  have hb_240 : m13 * m14 * m34 + m13 * m23 * m34 + m14 * m24 * m34 + m23 * m24 * m34 ≤ 1 := by
    have h : (m14 * m24 + m13 * m14 + m13 * m23 + m23 * m24) * m34 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) h34_le).trans (by linarith only [hb_192])
    linarith only [h]
  have hb_206 : m14 * m23 * m34 + m13 * m24 * m34 ≤ 1 := by
    have h : (m14 * m23 + m13 * m24) * m34 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) h34_le).trans hb_160
    linarith only [h]
  have hb_78 : m13 * m34 ^ 2 + m14 * m34 ^ 2 + m23 * m34 ^ 2 + m24 * m34 ^ 2 ≤ 1 := by
    have h : (m13 + m14 + m23 + m24) * m34 ^ 2 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hsq34_le1).trans hm4_le1
    linarith only [h]
  have hb_16 : m13 ^ 2 * m14 * m23 + m13 * m14 ^ 2 * m23 + m13 * m14 * m23 ^ 2 +
      m13 ^ 2 * m14 * m24 + m13 * m14 ^ 2 * m24 + m13 ^ 2 * m23 * m24 +
      m14 ^ 2 * m23 * m24 + m13 * m23 ^ 2 * m24 + m14 * m23 ^ 2 * m24 +
      m13 * m14 * m24 ^ 2 + m13 * m23 * m24 ^ 2 + m14 * m23 * m24 ^ 2 +
      m13 ^ 2 * m14 * m34 + m13 * m14 ^ 2 * m34 + m13 ^ 2 * m23 * m34 +
      m13 * m23 ^ 2 * m34 + m14 ^ 2 * m24 * m34 + m23 ^ 2 * m24 * m34 +
      m14 * m24 ^ 2 * m34 + m23 * m24 ^ 2 * m34 ≤ 2 := by
    have k1 : (m13 * m14 * m23) * (m13 + m14 + m23) ≤ m13 * m14 * m23 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h24, h34, hsum])
    have k2 : (m13 * m14 * m24) * (m13 + m14 + m24) ≤ m13 * m14 * m24 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h23, h34, hsum])
    have k3 : (m13 * m23 * m24) * (m13 + m23 + m24) ≤ m13 * m23 * m24 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h14, h34, hsum])
    have k4 : (m14 * m23 * m24) * (m14 + m23 + m24) ≤ m14 * m23 * m24 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h13, h34, hsum])
    have k5 : (m13 * m14 * m34) * (m13 + m14) ≤ m13 * m14 * m34 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h23, h24, h34, hsum])
    have k6 : (m13 * m23 * m34) * (m13 + m23) ≤ m13 * m23 * m34 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h14, h24, h34, hsum])
    have k7 : (m14 * m24 * m34) * (m14 + m24) ≤ m14 * m24 * m34 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h13, h23, h34, hsum])
    have k8 : (m23 * m24 * m34) * (m23 + m24) ≤ m23 * m24 * m34 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [h13, h14, h34, hsum])
    linarith only [k1, k2, k3, k4, k5, k6, k7, k8, hb_112, hb_240]
  have hb_25 : m14 ^ 2 * m23 ^ 2 + m13 ^ 2 * m24 ^ 2 + m13 ^ 2 * m34 ^ 2 +
      m14 ^ 2 * m34 ^ 2 + m23 ^ 2 * m34 ^ 2 + m24 ^ 2 * m34 ^ 2 + m34 ^ 4 ≤ 1 := by
    have h1 : m14 ^ 2 * (m23 ^ 2 + m34 ^ 2) ≤ m14 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hsq23, hsq34, h13, h14, h24, hsum])
    have h2 : m13 ^ 2 * (m24 ^ 2 + m34 ^ 2) ≤ m13 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hsq24, hsq34, h13, h14, h23, hsum])
    have h3 : m23 ^ 2 * m34 ^ 2 ≤ m23 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hsq34_le1
    have h4 : m24 ^ 2 * m34 ^ 2 ≤ m24 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hsq34_le1
    have h5 : m34 ^ 4 ≤ m34 ^ 2 := by nlinarith only [hsq34_le1, sq_nonneg m34]
    linarith only [h1, h2, h3, h4, h5, hq5_le1]
  have hb_82 : m13 * m14 * m23 * m34 + m13 * m14 * m24 * m34 +
      m13 * m23 * m24 * m34 + m14 * m23 * m24 * m34 ≤ 1 := by
    have h : (m13 * m14 * m23 + m13 * m14 * m24 + m13 * m23 * m24 + m14 * m23 * m24) * m34 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) h34_le).trans hb_112
    linarith only [h]
  have hb_14 : m13 * m14 * m23 * m24 ≤ 1 := by
    have : (m13 * m24) * (m14 * m23) ≤ 1 * 1 :=
      mul_le_mul hm13_24 hm14_23 (mul_nonneg h14 h23) zero_le_one
    linarith only [this]
  have hb_50 : m14 ^ 2 * m23 * m34 + m14 * m23 ^ 2 * m34 + m13 ^ 2 * m24 * m34 +
      m13 * m24 ^ 2 * m34 + m13 * m34 ^ 3 + m14 * m34 ^ 3 +
      m23 * m34 ^ 3 + m24 * m34 ^ 3 ≤ 1 := by
    have h1 : m14 ^ 2 * (m23 * m34) ≤ m14 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hm23_34
    have h2 : m23 ^ 2 * (m14 * m34) ≤ m23 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hm14_34
    have h3 : m13 ^ 2 * (m24 * m34) ≤ m13 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hm24_34
    have h4 : m24 ^ 2 * (m13 * m34) ≤ m24 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hm13_34
    have h5 : (m13 + m14 + m23 + m24) * m34 ^ 3 ≤ m34 ^ 2 := by
      have hb : m34 ^ 3 ≤ m34 ^ 2 := by nlinarith only [h34_le, sq_nonneg m34]
      nlinarith only [hm4_le1, hb, h13, h14, h23, h24, sq_nonneg m34, h34]
    linarith only [h1, h2, h3, h4, h5, hq5_le1]
  have hb_66 : m13 * m14 * m34 ^ 2 + m13 * m23 * m34 ^ 2 +
      m14 * m24 * m34 ^ 2 + m23 * m24 * m34 ^ 2 ≤ 1 := by
    have h : (m14 * m24 + m13 * m14 + m13 * m23 + m23 * m24) * m34 ^ 2 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hsq34_le1).trans (by linarith only [hb_192])
    linarith only [h]
  have hb_100 : m14 * m23 * m34 ^ 2 + m13 * m24 * m34 ^ 2 ≤ 1 := by
    have h : (m14 * m23 + m13 * m24) * m34 ^ 2 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hsq34_le1).trans hb_160
    linarith only [h]
  linarith only [hb_quad, hm34_neg, h34_le, hb_192, hb_160, hb_96, hb_64, hb_112, hb_128, hb_240,
    hb_206, hb_78, hb_16, hb_25, hb_82, hb_14, hb_50, hb_66, hb_100]

/-- Any nonnegative root of `F` has coordinate sum strictly exceeding `1`. -/
theorem one_lt_sum_of_paperIdealPolyF_eq_zero {m13 m14 m23 m24 m34 : ℝ}
    (h13 : 0 ≤ m13) (h14 : 0 ≤ m14) (h23 : 0 ≤ m23) (h24 : 0 ≤ m24) (h34 : 0 ≤ m34)
    (hF : paperIdealPolyF m13 m14 m23 m24 m34 = 0) :
    1 < m13 + m14 + m23 + m24 + m34 := by
  by_contra hle
  push Not at hle
  have hneg := paperIdealPolyF_neg_on_unitSimplex h13 h14 h23 h24 h34 hle
  linarith

/-- The elimination ideal polynomials `L` and `F` have no common nonnegative zero. -/
theorem no_nonneg_common_zero_paperIdealPolyL_paperIdealPolyF
    {m12 m13 m14 m23 m24 m34 : ℝ}
    (h12 : 0 ≤ m12) (h13 : 0 ≤ m13) (h14 : 0 ≤ m14) (h23 : 0 ≤ m23) (h24 : 0 ≤ m24)
    (h34 : 0 ≤ m34)
    (hL : paperIdealPolyL m12 m13 m14 m23 m24 m34 = 0)
    (hF : paperIdealPolyF m13 m14 m23 m24 m34 = 0) : False := by
  have hsum : 1 < m13 + m14 + m23 + m24 + m34 :=
    one_lt_sum_of_paperIdealPolyF_eq_zero h13 h14 h23 h24 h34 hF
  rw [paperIdealPolyL_def] at hL
  linarith

/-- The point `(0, 0, 0, 0, 16/5)` is a nonnegative zero of `F` with objective value `16/5`. -/
theorem paperIdealPolyF_witness_sixteen_fifths :
    paperIdealPolyF 0 0 0 0 (16 / 5) = 0 := by
  rw [paperIdealPolyF_def]
  norm_num

end SimplexBoundAndWitness

end Papers.arxiv_2103_15811

end
