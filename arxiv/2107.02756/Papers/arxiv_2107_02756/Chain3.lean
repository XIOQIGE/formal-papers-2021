module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Narkuziyev, U. A. Rozikov,
   "Classification in chains of three-dimensional real evolution algebras", arXiv:2107.02756,
   https://arxiv.org/abs/2107.02756. Original paper copyright (c) 2021 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02756.Foundations

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Rank-One Evolution Algebras (Lemma 3) and Chain 3 (`E₃^{[s,t]}`)

Complete classification of the five-parameter rank-one evolution algebra family
`matrixRankOne α β γ λ μ` (Lemma 3, Parts I, II, and III) and the resulting time-domain
classification of the third chain of evolution algebras `E₃^{[s,t]}` (Theorem 3).

## Main declarations

- **Lemma 3 Part I (`α ≠ 0`, `α² + λ β² + μ γ² = 0`)**:
  `Papers.arxiv_2107_02756.matrixRankOne_equiv_E1_partI`,
  `matrixRankOne_equiv_E2_partI`, `matrixRankOne_equiv_E3_partI`.
- **Lemma 3 Part II (`α ≠ 0`, `α² + λ β² + μ γ² ≠ 0`)**:
  `matrixRankOne_equiv_E4_partII`, `matrixRankOne_equiv_E5_partII`,
  `matrixRankOne_equiv_E6_partII`, `matrixRankOne_equiv_E7_partII`,
  `matrixRankOne_equiv_E8_partII`, `matrixRankOne_equiv_E9_partII`.
- **Lemma 3 Part III (`α = 0`, `β ≠ 0`)**:
  `matrixRankOne_equiv_E2_partIII`, `matrixRankOne_equiv_E3_partIII`,
  `matrixRankOne_equiv_E5_partIII`, `matrixRankOne_equiv_E6_partIII`,
  `matrixRankOne_equiv_E7_partIII`, `matrixRankOne_equiv_E8_partIII`,
  `matrixRankOne_equiv_E9_partIII`, `matrixRankOne_equiv_E10_partIII`,
  `matrixRankOne_equiv_E11_partIII`, `matrixRankOne_equiv_E12_partIII`.
- **Theorem 3 (`E₃^{[s,t]}`)**:
  `algChain3_equiv_E1` through `algChain3_equiv_E12_partIII`.

## Source correspondence

- `NR-FlowAlg.tex` (`arXiv:2107.02756`, Section 2.3):
  - Lemma 3 (Parts I, II, III): `matrixRankOne_equiv_E1_partI` through
    `matrixRankOne_equiv_E12_partIII`.
  - Theorem 3 (items (a)–(s)): `algChain3_equiv_E1` through
    `algChain3_equiv_E12_partIII`.
  - Note: `E₂ ≃ₙₐ[ℝ] E₃` is documented in `Foundations.lean` and
    `README.md#formalization-notes`; all individual isomorphism claims in Lemma 3 and Theorem 3
    hold as stated.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2107_02756

open EvolutionAlgebra

open scoped Matrix

/-! ### 1. Basis-change helpers for `matrixRankOne` -/

/-- Explicit 3×3 matrix built from its 9 entries. -/
private def rMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

private theorem rMat3_00 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := rfl
private theorem rMat3_01 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := rfl
private theorem rMat3_02 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := rfl
private theorem rMat3_10 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := rfl
private theorem rMat3_11 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := rfl
private theorem rMat3_12 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := rfl
private theorem rMat3_20 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := rfl
private theorem rMat3_21 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := rfl
private theorem rMat3_22 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    rMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := rfl

/-- Helper constructing an isomorphism `OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] OfMatrix M'`
from an invertible 3×3 change-of-basis matrix `P`. -/
private noncomputable def rankOneEquivOfMatrix {α β γ lam mu : ℝ} {M' : Matrix (Fin 3) (Fin 3) ℝ}
    (P : Matrix (Fin 3) (Fin 3) ℝ) (hdet : P.det ≠ 0)
    (hmul : ∀ a b j : Fin 3,
      (P a 0 * P b 0 + lam * (P a 1 * P b 1) + mu * (P a 2 * P b 2)) *
        (match j with | 0 => α | 1 => β | 2 => γ) =
        if a = b then M' a 0 * P 0 j + M' a 1 * P 1 j + M' a 2 * P 2 j else 0) :
    OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] OfMatrix M' :=
  equivOfBasisChange P (isUnit_iff_ne_zero.mpr hdet) fun a b j ↦ by
    rw [Fin.sum_univ_three]
    have hlhs :
        matrixRankOne α β γ lam mu 0 j * (P a 0 * P b 0) +
        matrixRankOne α β γ lam mu 1 j * (P a 1 * P b 1) +
        matrixRankOne α β γ lam mu 2 j * (P a 2 * P b 2) =
        (P a 0 * P b 0 + lam * (P a 1 * P b 1) + mu * (P a 2 * P b 2)) *
          (match j with | 0 => α | 1 => β | 2 => γ) := by
      fin_cases j <;> simp only [matrixRankOne_apply] <;> ring
    rw [hlhs, hmul a b j]
    by_cases hab : a = b
    · simp [hab, Fin.sum_univ_three]
    · simp [hab]

/-- Explicit 3×3 determinant expansion. -/
private theorem det_fin3_rankOne (P : Matrix (Fin 3) (Fin 3) ℝ) :
    P.det =
      P 0 0 * (P 1 1 * P 2 2 - P 1 2 * P 2 1) -
      P 0 1 * (P 1 0 * P 2 2 - P 1 2 * P 2 0) +
      P 0 2 * (P 1 0 * P 2 1 - P 1 1 * P 2 0) := by
  rw [Matrix.det_fin_three]; ring

/-- Reindexing `matrixRankOne α β γ lam mu` by swapping coordinates `1` and `2` gives
`matrixRankOne α γ β mu lam`. -/
private noncomputable def rankOneSwap12 (α β γ lam mu : ℝ) :
    OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] OfMatrix (matrixRankOne α γ β mu lam) := by
  have hsub : (matrixRankOne α β γ lam mu).submatrix (Equiv.swap (1 : Fin 3) 2)
      (Equiv.swap (1 : Fin 3) 2) = matrixRankOne α γ β mu lam := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact hsub ▸ equivOfPerm (matrixRankOne α β γ lam mu) (Equiv.swap 1 2)

/-- Helper reducing the 27 multiplication checks for a general 3×3 change-of-basis matrix
`rMat3 x0 x1 x2 y0 y1 y2 z0 z1 z2` on `matrixRankOne α β γ lam mu` into any target matrix `M'`. -/
private noncomputable def rankOneEquivOfRows {α β γ lam mu : ℝ}
    {M' : Matrix (Fin 3) (Fin 3) ℝ}
    (x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ)
    (hdet : x0 * (y1 * z2 - y2 * z1) - x1 * (y0 * z2 - y2 * z0) +
      x2 * (y0 * z1 - y1 * z0) ≠ 0)
    (h01 : x0 * y0 + lam * (x1 * y1) + mu * (x2 * y2) = 0)
    (h02 : x0 * z0 + lam * (x1 * z1) + mu * (x2 * z2) = 0)
    (h12 : y0 * z0 + lam * (y1 * z1) + mu * (y2 * z2) = 0)
    (h00_0 : (x0 * x0 + lam * (x1 * x1) + mu * (x2 * x2)) * α =
      M' 0 0 * x0 + M' 0 1 * y0 + M' 0 2 * z0)
    (h00_1 : (x0 * x0 + lam * (x1 * x1) + mu * (x2 * x2)) * β =
      M' 0 0 * x1 + M' 0 1 * y1 + M' 0 2 * z1)
    (h00_2 : (x0 * x0 + lam * (x1 * x1) + mu * (x2 * x2)) * γ =
      M' 0 0 * x2 + M' 0 1 * y2 + M' 0 2 * z2)
    (h11_0 : (y0 * y0 + lam * (y1 * y1) + mu * (y2 * y2)) * α =
      M' 1 0 * x0 + M' 1 1 * y0 + M' 1 2 * z0)
    (h11_1 : (y0 * y0 + lam * (y1 * y1) + mu * (y2 * y2)) * β =
      M' 1 0 * x1 + M' 1 1 * y1 + M' 1 2 * z1)
    (h11_2 : (y0 * y0 + lam * (y1 * y1) + mu * (y2 * y2)) * γ =
      M' 1 0 * x2 + M' 1 1 * y2 + M' 1 2 * z2)
    (h22_0 : (z0 * z0 + lam * (z1 * z1) + mu * (z2 * z2)) * α =
      M' 2 0 * x0 + M' 2 1 * y0 + M' 2 2 * z0)
    (h22_1 : (z0 * z0 + lam * (z1 * z1) + mu * (z2 * z2)) * β =
      M' 2 0 * x1 + M' 2 1 * y1 + M' 2 2 * z1)
    (h22_2 : (z0 * z0 + lam * (z1 * z1) + mu * (z2 * z2)) * γ =
      M' 2 0 * x2 + M' 2 1 * y2 + M' 2 2 * z2) :
    OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] OfMatrix M' := by
  let P := rMat3 x0 x1 x2 y0 y1 y2 z0 z1 z2
  refine rankOneEquivOfMatrix P ?_ ?_
  · rw [det_fin3_rankOne]
    simpa only [P, rMat3_00, rMat3_01, rMat3_02, rMat3_10, rMat3_11, rMat3_12,
      rMat3_20, rMat3_21, rMat3_22] using hdet
  · intro a b j
    have h10 : y0 * x0 + lam * (y1 * x1) + mu * (y2 * x2) = 0 := by linarith [h01]
    have h20 : z0 * x0 + lam * (z1 * x1) + mu * (z2 * x2) = 0 := by linarith [h02]
    have h21 : z0 * y0 + lam * (z1 * y1) + mu * (z2 * y2) = 0 := by linarith [h12]
    fin_cases a <;> fin_cases b <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, P,
        rMat3_00, rMat3_01, rMat3_02, rMat3_10, rMat3_11, rMat3_12,
        rMat3_20, rMat3_21, rMat3_22]
    · exact h00_0
    · exact h00_1
    · exact h00_2
    · rw [h01, zero_mul]
    · rw [h01, zero_mul]
    · rw [h01, zero_mul]
    · rw [h02, zero_mul]
    · rw [h02, zero_mul]
    · rw [h02, zero_mul]
    · rw [h10, zero_mul]
    · rw [h10, zero_mul]
    · rw [h10, zero_mul]
    · exact h11_0
    · exact h11_1
    · exact h11_2
    · rw [h12, zero_mul]
    · rw [h12, zero_mul]
    · rw [h12, zero_mul]
    · rw [h20, zero_mul]
    · rw [h20, zero_mul]
    · rw [h20, zero_mul]
    · rw [h21, zero_mul]
    · rw [h21, zero_mul]
    · rw [h21, zero_mul]
    · exact h22_0
    · exact h22_1
    · exact h22_2

/-- Unified diagonalization of `OfMatrix (matrixRankOne α β γ lam mu)` when
`q = α² + λ β² + μ γ² ≠ 0`: reduces directly to a diagonal-first-column matrix
`rMat3 1 0 0 s2 0 0 s3 0 0`. -/
private noncomputable def rankOneEquivDiagFirstCol {α β γ lam mu s2 s3 : ℝ}
    (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (y0 y1 y2 z0 z1 z2 : ℝ)
    (hdet : α * (y1 * z2 - y2 * z1) - β * (y0 * z2 - y2 * z0) + γ * (y0 * z1 - y1 * z0) ≠ 0)
    (hvy : α * y0 + lam * β * y1 + mu * γ * y2 = 0)
    (hvz : α * z0 + lam * β * z1 + mu * γ * z2 = 0)
    (hyz : y0 * z0 + lam * (y1 * z1) + mu * (y2 * z2) = 0)
    (hy2 : y0 * y0 + lam * (y1 * y1) + mu * (y2 * y2) = s2 / (α ^ 2 + lam * β ^ 2 + mu * γ ^ 2))
    (hz2 : z0 * z0 + lam * (z1 * z1) + mu * (z2 * z2) = s3 / (α ^ 2 + lam * β ^ 2 + mu * γ ^ 2)) :
    OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ]
      OfMatrix (rMat3 1 0 0 s2 0 0 s3 0 0) := by
  let q := α ^ 2 + lam * β ^ 2 + mu * γ ^ 2
  have h00 : α / q * (α / q) + lam * (β / q * (β / q)) + mu * (γ / q * (γ / q)) = 1 / q := by
    dsimp only [q]; field_simp [hq]
  refine rankOneEquivOfRows (M' := rMat3 1 0 0 s2 0 0 s3 0 0)
    (α / q) (β / q) (γ / q) y0 y1 y2 z0 z1 z2 ?_ ?_ ?_ hyz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hEq :
        α / q * (y1 * z2 - y2 * z1) - β / q * (y0 * z2 - y2 * z0) +
          γ / q * (y0 * z1 - y1 * z0) =
        (α * (y1 * z2 - y2 * z1) - β * (y0 * z2 - y2 * z0) +
          γ * (y0 * z1 - y1 * z0)) / q := by ring
    rw [hEq]; exact div_ne_zero hdet hq
  · have h1 : α / q * y0 + lam * (β / q * y1) + mu * (γ / q * y2) =
        (α * y0 + lam * β * y1 + mu * γ * y2) / q := by ring
    rw [h1, hvy, zero_div]
  · have h1 : α / q * z0 + lam * (β / q * z1) + mu * (γ / q * z2) =
        (α * z0 + lam * β * z1 + mu * γ * z2) / q := by ring
    rw [h1, hvz, zero_div]
  · rw [h00, rMat3_00, rMat3_01, rMat3_02]; ring
  · rw [h00, rMat3_00, rMat3_01, rMat3_02]; ring
  · rw [h00, rMat3_00, rMat3_01, rMat3_02]; ring
  · rw [hy2, rMat3_10, rMat3_11, rMat3_12]; dsimp only [q]; ring
  · rw [hy2, rMat3_10, rMat3_11, rMat3_12]; dsimp only [q]; ring
  · rw [hy2, rMat3_10, rMat3_11, rMat3_12]; dsimp only [q]; ring
  · rw [hz2, rMat3_20, rMat3_21, rMat3_22]; dsimp only [q]; ring
  · rw [hz2, rMat3_20, rMat3_21, rMat3_22]; dsimp only [q]; ring
  · rw [hz2, rMat3_20, rMat3_21, rMat3_22]; dsimp only [q]; ring

/-- Helper: when `q = α² + λ β² + μ γ² ≠ 0` and `λ ≠ 0, μ ≠ 0, S = α² + λ β² ≠ 0`,
`rankOneEquivDiagFirstCol` directly diagonalizes `OfMatrix (matrixRankOne α β γ lam mu)` to
`rMat3 1 0 0 s2 0 0 s3 0 0` where `s₂ = sign(λ S q)` and `s₃ = sign(μ S)`. -/
private theorem rankOne_diag_of_S_ne_zero {α β γ lam mu s2 s3 : ℝ}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hS : α ^ 2 + lam * β ^ 2 ≠ 0) (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1)
    (hpos2 : 0 < s2 * (lam * (α ^ 2 + lam * β ^ 2) * (α ^ 2 + lam * β ^ 2 + mu * γ ^ 2)))
    (hpos3 : 0 < s3 * (mu * (α ^ 2 + lam * β ^ 2))) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ]
      OfMatrix (rMat3 1 0 0 s2 0 0 s3 0 0)) := by
  let S := α ^ 2 + lam * β ^ 2
  let q := α ^ 2 + lam * β ^ 2 + mu * γ ^ 2
  let r2 := Real.sqrt (s2 * (lam * S * q))
  let r3 := Real.sqrt (s3 * (mu * S))
  have hr2_ne : r2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos2)
  have hr3_ne : r3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos3)
  have hr2_sq : r2 ^ 2 = s2 * (lam * S * q) := Real.sq_sqrt (le_of_lt hpos2)
  have hr3_sq : r3 ^ 2 = s3 * (mu * S) := Real.sq_sqrt (le_of_lt hpos3)
  have hs2_ne : s2 ≠ 0 := by intro h0; rw [h0] at hs2; norm_num at hs2
  have hs3_ne : s3 ≠ 0 := by intro h0; rw [h0] at hs3; norm_num at hs3
  refine ⟨rankOneEquivDiagFirstCol hq
    (-lam * β / r2) (α / r2) 0
    (-mu * α * γ / (r3 * q)) (-mu * β * γ / (r3 * q)) (S / (r3 * q))
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet_eq :
        α * (α / r2 * (S / (r3 * q)) - 0 * (-mu * β * γ / (r3 * q))) -
        β * (-lam * β / r2 * (S / (r3 * q)) - 0 * (-mu * α * γ / (r3 * q))) +
        γ * (-lam * β / r2 * (-mu * β * γ / (r3 * q)) - α / r2 * (-mu * α * γ / (r3 * q))) =
        S / (r2 * r3) := by
      dsimp only [S, q]
      field_simp [hr2_ne, hr3_ne, hq]
      ring
    rw [hdet_eq]
    exact div_ne_zero hS (mul_ne_zero hr2_ne hr3_ne)
  · ring
  · dsimp only [S, q]; field_simp [hr3_ne, hq]; ring
  · dsimp only [S, q]; field_simp [hr2_ne, hr3_ne, hq]; ring
  · have h1 : -lam * β / r2 * (-lam * β / r2) + lam * (α / r2 * (α / r2)) + mu * (0 * 0) =
        lam * S / r2 ^ 2 := by dsimp only [S]; field_simp [hr2_ne]; ring
    rw [h1, hr2_sq]
    change lam * S / (s2 * (lam * S * q)) = s2 / q
    have hS' : S ≠ 0 := hS
    have hq' : q ≠ 0 := hq
    have h2 : lam * S / (s2 * (lam * S * q)) = 1 / (s2 * q) := by
      field_simp [hlam, hS', hq', hs2_ne]
    rw [h2]
    have h3 : s2 / q = s2 ^ 2 / (s2 * q) := by field_simp [hq', hs2_ne]
    rw [h3, hs2]
  · have h1 : -mu * α * γ / (r3 * q) * (-mu * α * γ / (r3 * q)) +
        lam * (-mu * β * γ / (r3 * q) * (-mu * β * γ / (r3 * q))) +
        mu * (S / (r3 * q) * (S / (r3 * q))) =
        mu * S * q / (r3 ^ 2 * q ^ 2) := by
      dsimp only [S, q]; field_simp [hr3_ne, hq]; ring
    rw [h1, hr3_sq]
    change mu * S * q / (s3 * (mu * S) * q ^ 2) = s3 / q
    have hS' : S ≠ 0 := hS
    have hq' : q ≠ 0 := hq
    have h2 : mu * S * q / (s3 * (mu * S) * q ^ 2) = 1 / (s3 * q) := by
      field_simp [hmu, hS', hq', hs3_ne]
    rw [h2]
    have h3 : s3 / q = s3 ^ 2 / (s3 * q) := by field_simp [hq', hs3_ne]
    rw [h3, hs3]

/-- Helper: swapping coordinates `1` and `2` maps `rMat3 1 0 0 (-1) 0 0 1 0 0` to `matrixE8`. -/
private noncomputable def rankOneSwap12ToE8 :
    OfMatrix (rMat3 1 0 0 (-1) 0 0 1 0 0) ≃ₙₐ[ℝ] algE8 := by
  have hsub : (rMat3 1 0 0 (-1) 0 0 1 0 0).submatrix
      (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2) = matrixE8 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact hsub ▸ equivOfPerm _ (Equiv.swap 1 2)

/-! ### 2. Lemma 3 Part I (`α ≠ 0`, `α² + λ β² + μ γ² = 0`) -/

/-- Rank-one isomorphism helper: `α ≠ 0`, `μ = 0`, `λ β ≠ 0`, `α² + λ β² = 0` yields `E₁`. -/
private theorem rankOne_equiv_E1_of_mu_zero {α β γ lam : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hq : α ^ 2 + lam * β ^ 2 = 0) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam 0) ≃ₙₐ[ℝ] algE1) := by
  have hlam_eq : lam = -(α ^ 2 / β ^ 2) := by field_simp [hβ]; linarith
  refine ⟨rankOneEquivOfRows (M' := matrixE1)
    (1 / α) 0 0
    0 (β / α ^ 2) (γ / α ^ 2)
    0 0 1
    ?_ (by ring) (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet : 1 / α * (β / α ^ 2 * 1 - γ / α ^ 2 * 0) - 0 * (0 * 1 - γ / α ^ 2 * 0) +
        0 * (0 * 0 - β / α ^ 2 * 0) = β / α ^ 3 := by field_simp [hα]; ring
    rw [hdet]
    exact div_ne_zero hβ (pow_ne_zero 3 hα)
  · simp only [matrixE1_apply]; field_simp [hα]; ring
  · simp only [matrixE1_apply]; field_simp [hα]; ring
  · simp only [matrixE1_apply]; field_simp [hα]; ring
  · simp only [matrixE1_apply]; rw [hlam_eq]; field_simp [hα, hβ]; ring
  · simp only [matrixE1_apply]; rw [hlam_eq]; field_simp [hα, hβ]; ring
  · simp only [matrixE1_apply]; rw [hlam_eq]; field_simp [hα, hβ]; ring
  · simp only [matrixE1_apply]; ring
  · simp only [matrixE1_apply]; ring
  · simp only [matrixE1_apply]; ring

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₁` when `α ≠ 0`, `α² + λ β² + μ γ² = 0`, and
at most one of `(β, λ)` or `(γ, μ)` vanishes in the remaining nonzero configurations. -/
theorem matrixRankOne_equiv_E1_partI {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 = 0)
    (h : (mu = 0 ∧ lam * β * γ ≠ 0) ∨
         (lam = 0 ∧ β * γ * mu ≠ 0) ∨
         (γ = 0 ∧ mu = 0 ∧ lam * β ≠ 0) ∨
         (lam = 0 ∧ β = 0 ∧ γ * mu ≠ 0)) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE1) := by
  rcases h with ⟨rfl, hnz⟩ | ⟨rfl, hnz⟩ | ⟨rfl, rfl, hnz⟩ | ⟨rfl, rfl, hnz⟩
  · exact rankOne_equiv_E1_of_mu_zero hα
      (right_ne_zero_of_mul (left_ne_zero_of_mul hnz)) (by linarith)
  · obtain ⟨e⟩ := rankOne_equiv_E1_of_mu_zero (α := α) (β := γ) (γ := β) (lam := mu) hα
      (right_ne_zero_of_mul (left_ne_zero_of_mul hnz)) (by linarith)
    exact ⟨(rankOneSwap12 α β γ 0 mu).trans e⟩
  · exact rankOne_equiv_E1_of_mu_zero hα (right_ne_zero_of_mul hnz) (by linarith)
  · obtain ⟨e⟩ := rankOne_equiv_E1_of_mu_zero (α := α) (β := γ) (γ := 0) (lam := mu) hα
      (left_ne_zero_of_mul hnz) (by linarith)
    exact ⟨(rankOneSwap12 α 0 γ 0 mu).trans e⟩

/-- Rank-one isomorphism helper: `α ≠ 0`, `γ = 0`, `λ β μ ≠ 0`, `α² + λ β² = 0`, `μ > 0` yields
`E₂`. -/
private theorem rankOne_equiv_E2_of_gam_zero {α β lam mu : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hmu : 0 < mu) (hq : α ^ 2 + lam * β ^ 2 = 0) :
    Nonempty (OfMatrix (matrixRankOne α β 0 lam mu) ≃ₙₐ[ℝ] algE2) := by
  have hlam_eq : lam = -(α ^ 2 / β ^ 2) := by field_simp [hβ]; linarith
  let s := Real.sqrt mu
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmu)
  have hs_sq : s ^ 2 = mu := Real.sq_sqrt (le_of_lt hmu)
  refine ⟨rankOneEquivOfRows (M' := matrixE2)
    (1 / α) 0 0
    0 (β / α ^ 2) 0
    0 0 (1 / (α * s))
    ?_ (by ring) (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet : 1 / α * (β / α ^ 2 * (1 / (α * s)) - 0 * 0) - 0 * (0 * (1 / (α * s)) - 0 * 0) +
        0 * (0 * 0 - β / α ^ 2 * 0) = β / (α ^ 4 * s) := by field_simp [hα, hs_ne]; ring
    rw [hdet]
    exact div_ne_zero hβ (mul_ne_zero (pow_ne_zero 4 hα) hs_ne)
  · simp only [matrixE2_apply]; field_simp [hα]; ring
  · simp only [matrixE2_apply]; field_simp [hα]; ring
  · simp only [matrixE2_apply]; ring
  · simp only [matrixE2_apply]; rw [hlam_eq]; field_simp [hα, hβ]; ring
  · simp only [matrixE2_apply]; rw [hlam_eq]; field_simp [hα, hβ]; ring
  · simp only [matrixE2_apply]; ring
  · simp only [matrixE2_apply]
    have h1 : (0 * 0 + lam * (0 * 0) + mu * (1 / (α * s) * (1 / (α * s)))) * α =
        mu / (α * s ^ 2) := by field_simp [hα, hs_ne]; ring
    rw [h1, hs_sq]; field_simp [hα, ne_of_gt hmu]; ring
  · simp only [matrixE2_apply]
    have h1 : (0 * 0 + lam * (0 * 0) + mu * (1 / (α * s) * (1 / (α * s)))) * β =
        mu * β / (α ^ 2 * s ^ 2) := by field_simp [hα, hs_ne]; ring
    rw [h1, hs_sq]; field_simp [hα, ne_of_gt hmu]; ring
  · simp only [matrixE2_apply]; ring

/-- Rank-one isomorphism helper: `α ≠ 0`, `λ β γ μ ≠ 0`, `α² + λ β² + μ γ² = 0` yields `E₂`. -/
private theorem rankOne_equiv_E2_of_all_nonzero {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hlam : lam ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hmu : mu ≠ 0)
    (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 = 0) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE2) := by
  let t : ℝ := mu * γ ^ 2 / α ^ 2
  have ht_ne : t ≠ 0 := div_ne_zero (mul_ne_zero hmu (pow_ne_zero 2 hγ)) (pow_ne_zero 2 hα)
  have h1t_eq : 1 + t = -(lam * β ^ 2 / α ^ 2) := by
    dsimp only [t]; field_simp [hα]; linarith
  have h1t_ne : 1 + t ≠ 0 := by
    rw [h1t_eq]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hlam (pow_ne_zero 2 hβ))
      (pow_ne_zero 2 hα))
  let K : ℝ := t * (1 + t) ^ 2
  let a : ℝ := (K + 1) / (2 * (1 + t))
  let b : ℝ := (K - 1) / (2 * (1 + t))
  have hab_add : a + b = t * (1 + t) := by
    dsimp only [a, b, K]; field_simp [h1t_ne]; ring
  have hab_sub : a - b = 1 / (1 + t) := by
    dsimp only [a, b]; field_simp [h1t_ne]; ring
  have ha2b2 : (1 + t) * (a ^ 2 - b ^ 2) = t * (1 + t) := by
    have hdiff : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
    rw [hdiff, hab_add, hab_sub]; field_simp [h1t_ne]
  have hlam_val : lam * β ^ 2 = -(1 + t) * α ^ 2 := by
    dsimp only [t]; field_simp [hα]; linarith
  have hmu_val : mu * γ ^ 2 = t * α ^ 2 := by
    dsimp only [t]; field_simp [hα]
  have hB00 : a / α * (a / α) + lam * (b * β / α ^ 2 * (b * β / α ^ 2)) +
      mu * (a * γ / α ^ 2 * (a * γ / α ^ 2)) = (a + b) / α ^ 2 := by
    have h1 : a / α * (a / α) + lam * (b * β / α ^ 2 * (b * β / α ^ 2)) +
        mu * (a * γ / α ^ 2 * (a * γ / α ^ 2)) =
        (a ^ 2 * α ^ 2 + b ^ 2 * (lam * β ^ 2) + a ^ 2 * (mu * γ ^ 2)) / α ^ 4 := by
      field_simp [hα]
    rw [h1, hlam_val, hmu_val]
    have h2 : (a ^ 2 * α ^ 2 + b ^ 2 * (-(1 + t) * α ^ 2) + a ^ 2 * (t * α ^ 2)) / α ^ 4 =
        ((1 + t) * (a ^ 2 - b ^ 2)) / α ^ 2 := by field_simp [hα]; ring
    rw [h2, ha2b2, ← hab_add]
  have hB11 : b / α * (b / α) + lam * (a * β / α ^ 2 * (a * β / α ^ 2)) +
      mu * (b * γ / α ^ 2 * (b * γ / α ^ 2)) = -(a + b) / α ^ 2 := by
    have h1 : b / α * (b / α) + lam * (a * β / α ^ 2 * (a * β / α ^ 2)) +
        mu * (b * γ / α ^ 2 * (b * γ / α ^ 2)) =
        (b ^ 2 * α ^ 2 + a ^ 2 * (lam * β ^ 2) + b ^ 2 * (mu * γ ^ 2)) / α ^ 4 := by
      field_simp [hα]
    rw [h1, hlam_val, hmu_val]
    have h2 : (b ^ 2 * α ^ 2 + a ^ 2 * (-(1 + t) * α ^ 2) + b ^ 2 * (t * α ^ 2)) / α ^ 4 =
        -((1 + t) * (a ^ 2 - b ^ 2)) / α ^ 2 := by field_simp [hα]; ring
    rw [h2, ha2b2, ← hab_add]
  have hB22 : -t / α * (-t / α) + lam * (0 * 0) + mu * (γ / α ^ 2 * (γ / α ^ 2)) =
      (a + b) / α ^ 2 := by
    have h1 : -t / α * (-t / α) + lam * (0 * 0) + mu * (γ / α ^ 2 * (γ / α ^ 2)) =
        (t ^ 2 * α ^ 2 + mu * γ ^ 2) / α ^ 4 := by field_simp [hα]; ring
    rw [h1, hmu_val]
    have h2 : (t ^ 2 * α ^ 2 + t * α ^ 2) / α ^ 4 = (t * (1 + t)) / α ^ 2 := by
      field_simp [hα]; ring
    rw [h2, ← hab_add]
  refine ⟨rankOneEquivOfRows (M' := matrixE2)
    (a / α) (b * β / α ^ 2) (a * γ / α ^ 2)
    (b / α) (a * β / α ^ 2) (b * γ / α ^ 2)
    (-t / α) 0 (γ / α ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet :
        a / α * (a * β / α ^ 2 * (γ / α ^ 2) - b * γ / α ^ 2 * 0) -
        b * β / α ^ 2 * (b / α * (γ / α ^ 2) - b * γ / α ^ 2 * (-t / α)) +
        a * γ / α ^ 2 * (b / α * 0 - a * β / α ^ 2 * (-t / α)) =
        ((1 + t) * (a ^ 2 - b ^ 2)) * (β * γ / α ^ 5) := by
      field_simp [hα]; ring
    rw [hdet, ha2b2]
    exact mul_ne_zero (mul_ne_zero ht_ne h1t_ne)
      (div_ne_zero (mul_ne_zero hβ hγ) (pow_ne_zero 5 hα))
  · have h1 : a / α * (b / α) + lam * (b * β / α ^ 2 * (a * β / α ^ 2)) +
        mu * (a * γ / α ^ 2 * (b * γ / α ^ 2)) =
        (a * b * α ^ 2 + a * b * (lam * β ^ 2) + a * b * (mu * γ ^ 2)) / α ^ 4 := by
      field_simp [hα]
    rw [h1, hlam_val, hmu_val]; ring
  · have h1 : a / α * (-t / α) + lam * (b * β / α ^ 2 * 0) +
        mu * (a * γ / α ^ 2 * (γ / α ^ 2)) =
        (-a * t * α ^ 2 + a * (mu * γ ^ 2)) / α ^ 4 := by field_simp [hα]; ring
    rw [h1, hmu_val]; ring
  · have h1 : b / α * (-t / α) + lam * (a * β / α ^ 2 * 0) +
        mu * (b * γ / α ^ 2 * (γ / α ^ 2)) =
        (-b * t * α ^ 2 + b * (mu * γ ^ 2)) / α ^ 4 := by field_simp [hα]; ring
    rw [h1, hmu_val]; ring
  · rw [hB00]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB00]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB00]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB11]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB11]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB11]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB22]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB22]; simp only [matrixE2_apply]; field_simp [hα]; ring
  · rw [hB22]; simp only [matrixE2_apply]; field_simp [hα]; ring

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₂` when `α ≠ 0` and `α² + λ β² + μ γ² = 0`
in the positive-multiplier and all-nonzero cases. -/
theorem matrixRankOne_equiv_E2_partI {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 = 0)
    (h : (γ = 0 ∧ lam * β * mu ≠ 0 ∧ 0 < mu) ∨
         (β = 0 ∧ lam * γ * mu ≠ 0 ∧ 0 < lam) ∨
         (lam * β * γ * mu ≠ 0)) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE2) := by
  rcases h with ⟨rfl, hnz, hmu⟩ | ⟨rfl, hnz, hlam⟩ | hnz
  · exact rankOne_equiv_E2_of_gam_zero hα
      (right_ne_zero_of_mul (left_ne_zero_of_mul hnz)) hmu (by linarith)
  · obtain ⟨e⟩ := rankOne_equiv_E2_of_gam_zero (α := α) (β := γ) (lam := mu) (mu := lam) hα
      (right_ne_zero_of_mul (left_ne_zero_of_mul hnz)) hlam (by linarith)
    exact ⟨(rankOneSwap12 α 0 γ lam mu).trans e⟩
  · have hlam : lam ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
    have hβ : β ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
    have hγ : γ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hmu : mu ≠ 0 := right_ne_zero_of_mul hnz
    exact rankOne_equiv_E2_of_all_nonzero hα hlam hβ hγ hmu hq

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₃` when `α ≠ 0`, `α² + λ β² + μ γ² = 0`, and
either `γ = 0, μ < 0` or `β = 0, λ < 0`. -/
theorem matrixRankOne_equiv_E3_partI {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 = 0)
    (h : (γ = 0 ∧ lam * β * mu ≠ 0 ∧ mu < 0) ∨
         (β = 0 ∧ lam * γ * mu ≠ 0 ∧ lam < 0)) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE3) := by
  have haux : ∀ {b l m : ℝ}, b ≠ 0 → m < 0 → α ^ 2 + l * b ^ 2 = 0 →
      Nonempty (OfMatrix (matrixRankOne α b 0 l m) ≃ₙₐ[ℝ] algE3) := by
    intro b l m hb hm hql
    have hl_eq : l = -(α ^ 2 / b ^ 2) := by field_simp [hb]; linarith
    let s := Real.sqrt (-m)
    have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hm))
    have hs_sq : s ^ 2 = -m := Real.sq_sqrt (le_of_lt (neg_pos.mpr hm))
    refine ⟨rankOneEquivOfRows (M' := matrixE3)
      (1 / α) 0 0
      0 (b / α ^ 2) 0
      0 0 (1 / (α * s))
      ?_ (by ring) (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · have hdet : 1 / α * (b / α ^ 2 * (1 / (α * s)) - 0 * 0) - 0 * (0 * (1 / (α * s)) - 0 * 0) +
          0 * (0 * 0 - b / α ^ 2 * 0) = b / (α ^ 4 * s) := by field_simp [hα, hs_ne]; ring
      rw [hdet]
      exact div_ne_zero hb (mul_ne_zero (pow_ne_zero 4 hα) hs_ne)
    · simp only [matrixE3_apply]; field_simp [hα]; ring
    · simp only [matrixE3_apply]; field_simp [hα]; ring
    · simp only [matrixE3_apply]; ring
    · simp only [matrixE3_apply]; rw [hl_eq]; field_simp [hα, hb]; ring
    · simp only [matrixE3_apply]; rw [hl_eq]; field_simp [hα, hb]; ring
    · simp only [matrixE3_apply]; ring
    · simp only [matrixE3_apply]
      have h1 : (0 * 0 + l * (0 * 0) + m * (1 / (α * s) * (1 / (α * s)))) * α =
          m / (α * s ^ 2) := by field_simp [hα, hs_ne]; ring
      rw [h1, hs_sq]; field_simp [hα, ne_of_lt hm]; ring
    · simp only [matrixE3_apply]
      have h1 : (0 * 0 + l * (0 * 0) + m * (1 / (α * s) * (1 / (α * s)))) * b =
          m * b / (α ^ 2 * s ^ 2) := by field_simp [hα, hs_ne]; ring
      rw [h1, hs_sq]; field_simp [hα, ne_of_lt hm]; ring
    · simp only [matrixE3_apply]; ring
  rcases h with ⟨rfl, hnz, hmu⟩ | ⟨rfl, hnz, hlam⟩
  · exact haux (right_ne_zero_of_mul (left_ne_zero_of_mul hnz)) hmu (by linarith)
  · obtain ⟨e⟩ := haux (b := γ) (l := mu) (m := lam)
      (right_ne_zero_of_mul (left_ne_zero_of_mul hnz)) hlam (by linarith)
    exact ⟨(rankOneSwap12 α 0 γ lam mu).trans e⟩

/-! ### 3. Lemma 3 Part II (`α ≠ 0`, `α² + λ β² + μ γ² ≠ 0`) -/

/-- `OfMatrix (matrixRankOne α β γ 0 0) ≃ₙₐ[ℝ] E₄` when `α ≠ 0`. -/
theorem matrixRankOne_equiv_E4_partII {α β γ : ℝ} (hα : α ≠ 0) :
    Nonempty (OfMatrix (matrixRankOne α β γ 0 0) ≃ₙₐ[ℝ] algE4) := by
  have hq : α ^ 2 + 0 * β ^ 2 + 0 * γ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hα
  have hM : rMat3 1 0 0 0 0 0 0 0 0 = matrixE4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  exact ⟨rankOneEquivDiagFirstCol hq 0 1 0 0 0 1 (by simpa using hα)
    (by ring) (by ring) (by ring) (by ring) (by ring)⟩

/-- Rank-one helper: `λ = 0`, `α² + μ γ² ≠ 0`, `μ > 0` (resp. `μ < 0`) yields `E₅` (resp.
`E₆`). -/
private theorem rankOne_equiv_E5_E6_of_lam_zero {α β γ mu s3 : ℝ}
    (hq : α ^ 2 + 0 * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (hs3 : s3 ^ 2 = 1) (hpos : 0 < s3 * mu) :
    Nonempty (OfMatrix (matrixRankOne α β γ 0 mu) ≃ₙₐ[ℝ]
      OfMatrix (rMat3 1 0 0 0 0 0 s3 0 0)) := by
  let q := α ^ 2 + mu * γ ^ 2
  have hq' : q ≠ 0 := by intro h0; apply hq; dsimp only [q] at h0; linarith
  have hmu : mu ≠ 0 := right_ne_zero_of_mul (ne_of_gt hpos)
  have hs3_ne : s3 ≠ 0 := by intro h0; rw [h0] at hs3; norm_num at hs3
  let r := Real.sqrt (s3 * mu)
  have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hr_sq : r ^ 2 = s3 * mu := Real.sq_sqrt (le_of_lt hpos)
  refine ⟨rankOneEquivDiagFirstCol hq
    0 1 0
    (-mu * γ / (r * q)) 0 (α / (r * q))
    ?_ (by ring) (by ring) (by ring) (by ring) ?_⟩
  · have hdet : α * (1 * (α / (r * q)) - 0 * 0) -
        β * (0 * (α / (r * q)) - 0 * (-mu * γ / (r * q))) +
        γ * (0 * 0 - 1 * (-mu * γ / (r * q))) = 1 / r := by
      have h1 : α * (1 * (α / (r * q)) - 0 * 0) -
          β * (0 * (α / (r * q)) - 0 * (-mu * γ / (r * q))) +
          γ * (0 * 0 - 1 * (-mu * γ / (r * q))) = q / (r * q) := by
        dsimp only [q]; ring
      rw [h1]; field_simp [hr_ne, hq']
    rw [hdet]
    exact one_div_ne_zero hr_ne
  · have h1 : -mu * γ / (r * q) * (-mu * γ / (r * q)) + 0 * (0 * 0) +
        mu * (α / (r * q) * (α / (r * q))) = mu * q / (r ^ 2 * q ^ 2) := by
      have h2 : -mu * γ / (r * q) * (-mu * γ / (r * q)) + 0 * (0 * 0) +
          mu * (α / (r * q) * (α / (r * q))) =
          mu * (α ^ 2 + mu * γ ^ 2) / (r ^ 2 * q ^ 2) := by ring
      exact h2
    rw [h1, hr_sq]
    have hqeq : α ^ 2 + 0 * β ^ 2 + mu * γ ^ 2 = q := by dsimp only [q]; ring
    rw [hqeq]
    have h3 : mu * q / (s3 * mu * q ^ 2) = 1 / (s3 * q) := by field_simp [hmu, hq', hs3_ne]
    rw [h3]
    have h4 : s3 / q = s3 ^ 2 / (s3 * q) := by field_simp [hq', hs3_ne]
    rw [h4, hs3]

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₅` when `α² + λ β² + μ γ² ≠ 0` and
`(λ = 0 ∧ μ > 0) ∨ (μ = 0 ∧ λ > 0)`. -/
theorem matrixRankOne_equiv_E5_partII {α β γ lam mu : ℝ}
    (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (h : (lam = 0 ∧ 0 < mu) ∨ (mu = 0 ∧ 0 < lam)) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE5) := by
  have hM : rMat3 1 0 0 0 0 0 1 0 0 = matrixE5 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rcases h with ⟨rfl, hmu⟩ | ⟨rfl, hlam⟩
  · rw [← hM]
    exact rankOne_equiv_E5_E6_of_lam_zero hq (by norm_num) (by linarith)
  · obtain ⟨e⟩ := rankOne_equiv_E5_E6_of_lam_zero (α := α) (β := γ) (γ := β) (mu := lam)
      (by intro h0; apply hq; linarith) (s3 := 1) (by norm_num) (by linarith)
    rw [hM] at e
    exact ⟨(rankOneSwap12 α β γ lam 0).trans e⟩

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₆` when `α² + λ β² + μ γ² ≠ 0` and
`(λ = 0 ∧ μ < 0) ∨ (μ = 0 ∧ λ < 0)`. -/
theorem matrixRankOne_equiv_E6_partII {α β γ lam mu : ℝ}
    (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (h : (lam = 0 ∧ mu < 0) ∨ (mu = 0 ∧ lam < 0)) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE6) := by
  have hM : rMat3 1 0 0 0 0 0 (-1) 0 0 = matrixE6 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rcases h with ⟨rfl, hmu⟩ | ⟨rfl, hlam⟩
  · rw [← hM]
    exact rankOne_equiv_E5_E6_of_lam_zero hq (by norm_num) (by linarith)
  · obtain ⟨e⟩ := rankOne_equiv_E5_E6_of_lam_zero (α := α) (β := γ) (γ := β) (mu := lam)
      (by intro h0; apply hq; linarith) (s3 := -1) (by norm_num) (by linarith)
    rw [hM] at e
    exact ⟨(rankOneSwap12 α β γ lam 0).trans e⟩

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₇` when `α ≠ 0`, `λ > 0`, `μ > 0`. -/
theorem matrixRankOne_equiv_E7_partII {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hlam : 0 < lam) (hmu : 0 < mu) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE7) := by
  have hS_pos : 0 < α ^ 2 + lam * β ^ 2 := by
    have : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have : 0 ≤ lam * β ^ 2 := mul_nonneg (le_of_lt hlam) (sq_nonneg β)
    linarith
  have hq_pos : 0 < α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 := by
    have : 0 ≤ mu * γ ^ 2 := mul_nonneg (le_of_lt hmu) (sq_nonneg γ)
    linarith
  have hM : rMat3 1 0 0 1 0 0 1 0 0 = matrixE7 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  exact rankOne_diag_of_S_ne_zero (ne_of_gt hlam) (ne_of_gt hmu)
    (ne_of_gt hS_pos) (ne_of_gt hq_pos) (by norm_num) (by norm_num)
    (by positivity) (by positivity)

/-- Rank-one helper: `α ≠ 0`, `α² + λ β² + μ γ² ≠ 0`, `μ ≠ 0`, `α² + λ β² = 0` yields `E₈`. -/
private theorem rankOne_equiv_E8_of_S_zero {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (hmu : mu ≠ 0) (hS : α ^ 2 + lam * β ^ 2 = 0) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE8) := by
  have hβ : β ≠ 0 := by intro hb; rw [hb] at hS; nlinarith [sq_pos_of_ne_zero hα]
  have hγ : γ ≠ 0 := by intro hc; rw [hc] at hq; apply hq; linarith
  have hlam_eq : lam = -(α ^ 2 / β ^ 2) := by field_simp [hβ]; linarith
  let q := mu * γ ^ 2
  have hq_eq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 = q := by dsimp only [q]; linarith
  have hM : rMat3 1 0 0 1 0 0 (-1) 0 0 = matrixE8 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  refine ⟨rankOneEquivDiagFirstCol hq
    (1 / (2 * α)) (-β / (2 * α ^ 2)) (-1 / (mu * γ))
    (1 / (2 * α) - α / q) (-β / (2 * α ^ 2) - β / q) (-1 / (mu * γ))
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet :
        α * (-β / (2 * α ^ 2) * (-1 / (mu * γ)) -
          -1 / (mu * γ) * (-β / (2 * α ^ 2) - β / q)) -
        β * (1 / (2 * α) * (-1 / (mu * γ)) -
          -1 / (mu * γ) * (1 / (2 * α) - α / q)) +
        γ * (1 / (2 * α) * (-β / (2 * α ^ 2) - β / q) -
          -β / (2 * α ^ 2) * (1 / (2 * α) - α / q)) =
        -(β / (α * mu * γ)) := by
      dsimp only [q]; field_simp [hα, hmu, hγ]; ring
    rw [hdet]
    exact neg_ne_zero.mpr (div_ne_zero hβ (mul_ne_zero (mul_ne_zero hα hmu) hγ))
  · rw [hlam_eq]; field_simp [hα, hβ, hmu, hγ]; ring
  · rw [hlam_eq]; dsimp only [q]; field_simp [hα, hβ, hmu, hγ]; ring
  · rw [hlam_eq]; dsimp only [q]; field_simp [hα, hβ, hmu, hγ]; ring
  · rw [hq_eq, hlam_eq]; dsimp only [q]; field_simp [hα, hβ, hmu, hγ]; ring
  · rw [hq_eq, hlam_eq]; dsimp only [q]; field_simp [hα, hβ, hmu, hγ]; ring

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₈` when `α ≠ 0`, `α² + λ β² + μ γ² ≠ 0`, and
the quadratic form `(1, λ, μ)` has signature `(2, 1)`. -/
theorem matrixRankOne_equiv_E8_partII {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (h : (0 < lam ∧ mu < 0 ∧ 0 < α ^ 2 + lam * β ^ 2 + mu * γ ^ 2) ∨
         (lam < 0 ∧ 0 < mu ∧ α ^ 2 + lam * β ^ 2 < 0 ∧ 0 < α ^ 2 + lam * β ^ 2 + mu * γ ^ 2) ∨
         (lam < 0 ∧ 0 < mu ∧ 0 < α ^ 2 + lam * β ^ 2) ∨
         (lam < 0 ∧ mu < 0 ∧ 0 < α ^ 2 + lam * β ^ 2 ∧ α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 < 0) ∨
         (lam < 0 ∧ mu < 0 ∧ α ^ 2 + lam * β ^ 2 < 0) ∨
         (lam ≠ 0 ∧ mu ≠ 0 ∧ α ^ 2 + lam * β ^ 2 = 0)) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE8) := by
  have hM8 : rMat3 1 0 0 1 0 0 (-1) 0 0 = matrixE8 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rcases h with ⟨hlam, hmu, hqpos⟩ | ⟨hlam, hmu, hSneg, hqpos⟩ | ⟨hlam, hmu, hSpos⟩ |
      ⟨hlam, hmu, hSpos, hqneg⟩ | ⟨hlam, hmu, hSneg⟩ | ⟨_, hmu, hS0⟩
  · have hSpos : 0 < α ^ 2 + lam * β ^ 2 := by
      have : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      have : 0 ≤ lam * β ^ 2 := mul_nonneg (le_of_lt hlam) (sq_nonneg β)
      linarith
    rw [← hM8]
    exact rankOne_diag_of_S_ne_zero (ne_of_gt hlam) (ne_of_lt hmu)
      (ne_of_gt hSpos) hq (by norm_num) (by norm_num)
      (by nlinarith [mul_pos hlam hSpos]) (by nlinarith)
  · rw [← hM8]
    exact rankOne_diag_of_S_ne_zero (ne_of_lt hlam) (ne_of_gt hmu)
      (ne_of_lt hSneg) hq (by norm_num) (by norm_num)
      (by have : 0 < lam * (α ^ 2 + lam * β ^ 2) := mul_pos_of_neg_of_neg hlam hSneg
          nlinarith)
      (by nlinarith)
  · have hqpos : 0 < α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 := by
      have : 0 ≤ mu * γ ^ 2 := mul_nonneg (le_of_lt hmu) (sq_nonneg γ)
      linarith
    obtain ⟨e⟩ := rankOne_diag_of_S_ne_zero (ne_of_lt hlam) (ne_of_gt hmu)
      (ne_of_gt hSpos) hq (s2 := -1) (s3 := 1) (by norm_num) (by norm_num)
      (by have : lam * (α ^ 2 + lam * β ^ 2) < 0 := mul_neg_of_neg_of_pos hlam hSpos
          nlinarith)
      (by nlinarith)
    exact ⟨e.trans rankOneSwap12ToE8⟩
  · rw [← hM8]
    exact rankOne_diag_of_S_ne_zero (ne_of_lt hlam) (ne_of_lt hmu)
      (ne_of_gt hSpos) hq (by norm_num) (by norm_num)
      (by have : lam * (α ^ 2 + lam * β ^ 2) < 0 := mul_neg_of_neg_of_pos hlam hSpos
          nlinarith)
      (by nlinarith)
  · have hqneg : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 < 0 := by
      have : mu * γ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hmu) (sq_nonneg γ)
      linarith
    obtain ⟨e⟩ := rankOne_diag_of_S_ne_zero (ne_of_lt hlam) (ne_of_lt hmu)
      (ne_of_lt hSneg) hq (s2 := -1) (s3 := 1) (by norm_num) (by norm_num)
      (by have : 0 < lam * (α ^ 2 + lam * β ^ 2) := mul_pos_of_neg_of_neg hlam hSneg
          nlinarith)
      (by have : 0 < mu * (α ^ 2 + lam * β ^ 2) := mul_pos_of_neg_of_neg hmu hSneg
          linarith)
    exact ⟨e.trans rankOneSwap12ToE8⟩
  · exact rankOne_equiv_E8_of_S_zero hα hq hmu hS0

/-- `OfMatrix (matrixRankOne α β γ λ μ) ≃ₙₐ[ℝ] E₉` when `α ≠ 0`, `α² + λ β² + μ γ² ≠ 0`, and
the quadratic form `(1, λ, μ)` has signature `(1, 2)`. -/
theorem matrixRankOne_equiv_E9_partII {α β γ lam mu : ℝ}
    (hα : α ≠ 0) (hq : α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 ≠ 0)
    (h : (0 < lam ∧ mu < 0 ∧ α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 < 0) ∨
         (lam < 0 ∧ 0 < mu ∧ α ^ 2 + lam * β ^ 2 < 0 ∧ α ^ 2 + lam * β ^ 2 + mu * γ ^ 2 < 0) ∨
         (lam < 0 ∧ mu < 0 ∧ 0 < α ^ 2 + lam * β ^ 2 ∧ 0 < α ^ 2 + lam * β ^ 2 + mu * γ ^ 2)) :
    Nonempty (OfMatrix (matrixRankOne α β γ lam mu) ≃ₙₐ[ℝ] algE9) := by
  have hM9 : rMat3 1 0 0 (-1) 0 0 (-1) 0 0 = matrixE9 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM9]
  rcases h with ⟨hlam, hmu, hqneg⟩ | ⟨hlam, hmu, hSneg, hqneg⟩ | ⟨hlam, hmu, hSpos, hqpos⟩
  · have hSpos : 0 < α ^ 2 + lam * β ^ 2 := by
      have : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      have : 0 ≤ lam * β ^ 2 := mul_nonneg (le_of_lt hlam) (sq_nonneg β)
      linarith
    exact rankOne_diag_of_S_ne_zero (ne_of_gt hlam) (ne_of_lt hmu)
      (ne_of_gt hSpos) hq (by norm_num) (by norm_num)
      (by have : 0 < lam * (α ^ 2 + lam * β ^ 2) := mul_pos hlam hSpos
          nlinarith)
      (by nlinarith)
  · exact rankOne_diag_of_S_ne_zero (ne_of_lt hlam) (ne_of_gt hmu)
      (ne_of_lt hSneg) hq (by norm_num) (by norm_num)
      (by have : 0 < lam * (α ^ 2 + lam * β ^ 2) := mul_pos_of_neg_of_neg hlam hSneg
          nlinarith)
      (by nlinarith)
  · exact rankOne_diag_of_S_ne_zero (ne_of_lt hlam) (ne_of_lt hmu)
      (ne_of_gt hSpos) hq (by norm_num) (by norm_num)
      (by have : lam * (α ^ 2 + lam * β ^ 2) < 0 := mul_neg_of_neg_of_pos hlam hSpos
          nlinarith)
      (by nlinarith)

/-! ### 4. Lemma 3 Part III (`α = 0`, `β ≠ 0`) -/

/-- Cyclic permutation `(0 1 2)` sending `matrixRankOne 0 β γ lam mu` to
`lam • matrixRankOne β γ 0 (mu / lam) (1 / lam)` when `lam ≠ 0`. -/
private noncomputable def rankOneCyclePartIII {β γ lam mu : ℝ} (hlam : lam ≠ 0) :
    OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ]
      OfMatrix (matrixRankOne β γ 0 (mu / lam) (1 / lam)) := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
      invFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hsub : (matrixRankOne 0 β γ lam mu).submatrix σ σ =
      lam • matrixRankOne β γ 0 (mu / lam) (1 / lam) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ, matrixRankOne_apply] <;> field_simp [hlam]
  let e1 : OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ]
      OfMatrix (lam • matrixRankOne β γ 0 (mu / lam) (1 / lam)) :=
    hsub ▸ equivOfPerm (matrixRankOne 0 β γ lam mu) σ
  exact e1.trans (equivOfMatrixScale (matrixRankOne β γ 0 (mu / lam) (1 / lam)) hlam)

/-- `OfMatrix (matrixRankOne 0 β γ λ μ) ≃ₙₐ[ℝ] E₂` when `β ≠ 0`, `μ ≠ 0`, `γ ≠ 0`, `λ > 0`, and
`λ β² + μ γ² = 0`. -/
theorem matrixRankOne_equiv_E2_partIII {β γ lam mu : ℝ}
    (hβ : β ≠ 0) (hmu : mu ≠ 0) (hγ : γ ≠ 0) (hlam : 0 < lam)
    (hq : lam * β ^ 2 + mu * γ ^ 2 = 0) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ] algE2) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hq' : β ^ 2 + (mu / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 = 0 := by
    field_simp [hlam_ne]; linarith
  obtain ⟨e⟩ := matrixRankOne_equiv_E2_partI (α := β) (β := γ) (γ := 0)
    (lam := mu / lam) (mu := 1 / lam) hβ hq'
    (Or.inl ⟨rfl,
      mul_ne_zero (mul_ne_zero (div_ne_zero hmu hlam_ne) hγ) (one_div_ne_zero hlam_ne),
      one_div_pos.mpr hlam⟩)
  exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩

/-- `OfMatrix (matrixRankOne 0 β γ λ μ) ≃ₙₐ[ℝ] E₃` when `β ≠ 0`, `μ ≠ 0`, `γ ≠ 0`, `λ < 0`, and
`λ β² + μ γ² = 0`. -/
theorem matrixRankOne_equiv_E3_partIII {β γ lam mu : ℝ}
    (hβ : β ≠ 0) (hmu : mu ≠ 0) (hγ : γ ≠ 0) (hlam : lam < 0)
    (hq : lam * β ^ 2 + mu * γ ^ 2 = 0) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ] algE3) := by
  have hlam_ne : lam ≠ 0 := ne_of_lt hlam
  have hq' : β ^ 2 + (mu / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 = 0 := by
    field_simp [hlam_ne]; linarith
  obtain ⟨e⟩ := matrixRankOne_equiv_E3_partI (α := β) (β := γ) (γ := 0)
    (lam := mu / lam) (mu := 1 / lam) hβ hq'
    (Or.inl ⟨rfl,
      mul_ne_zero (mul_ne_zero (div_ne_zero hmu hlam_ne) hγ) (one_div_ne_zero hlam_ne),
      div_neg_of_pos_of_neg one_pos hlam⟩)
  exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩

/-- Swap `0 ↔ 2` reduces `matrixRankOne 0 β γ 0 mu` (with `μ ≠ 0, γ ≠ 0`) to
`mu • matrixRankOne γ β 0 0 (1 / mu)`. -/
private noncomputable def rankOneSwap02PartIII {β γ mu : ℝ} (hmu : mu ≠ 0) :
    OfMatrix (matrixRankOne 0 β γ 0 mu) ≃ₙₐ[ℝ]
      OfMatrix (matrixRankOne γ β 0 0 (1 / mu)) := by
  have hswap1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hsub : (matrixRankOne 0 β γ 0 mu).submatrix (Equiv.swap (0 : Fin 3) 2)
      (Equiv.swap (0 : Fin 3) 2) = mu • matrixRankOne γ β 0 0 (1 / mu) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixRankOne_apply, hswap1] <;>
      field_simp [hmu]
  let e1 : OfMatrix (matrixRankOne 0 β γ 0 mu) ≃ₙₐ[ℝ]
      OfMatrix (mu • matrixRankOne γ β 0 0 (1 / mu)) :=
    hsub ▸ equivOfPerm (matrixRankOne 0 β γ 0 mu) (Equiv.swap 0 2)
  exact e1.trans (equivOfMatrixScale (matrixRankOne γ β 0 0 (1 / mu)) hmu)

/-- `OfMatrix (matrixRankOne 0 β γ λ μ) ≃ₙₐ[ℝ] E₅` when `β ≠ 0` and
`(μ = 0 ∧ λ > 0) ∨ (λ = 0 ∧ γ ≠ 0 ∧ μ > 0)`. -/
theorem matrixRankOne_equiv_E5_partIII {β γ lam mu : ℝ} (hβ : β ≠ 0)
    (h : (mu = 0 ∧ 0 < lam) ∨ (lam = 0 ∧ γ ≠ 0 ∧ 0 < mu)) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ] algE5) := by
  rcases h with ⟨rfl, hlam⟩ | ⟨rfl, hγ, hmu⟩
  · have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hq' : β ^ 2 + (0 / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 hβ
    obtain ⟨e⟩ := matrixRankOne_equiv_E5_partII (α := β) (β := γ) (γ := 0)
      (lam := 0 / lam) (mu := 1 / lam) hq'
      (Or.inl ⟨zero_div lam, one_div_pos.mpr hlam⟩)
    exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩
  · have hmu_ne : mu ≠ 0 := ne_of_gt hmu
    have hq' : γ ^ 2 + 0 * β ^ 2 + (1 / mu) * 0 ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 hγ
    obtain ⟨e⟩ := matrixRankOne_equiv_E5_partII (α := γ) (β := β) (γ := 0)
      (lam := 0) (mu := 1 / mu) hq'
      (Or.inl ⟨rfl, one_div_pos.mpr hmu⟩)
    exact ⟨(rankOneSwap02PartIII hmu_ne).trans e⟩

/-- `OfMatrix (matrixRankOne 0 β γ λ μ) ≃ₙₐ[ℝ] E₆` when `β ≠ 0` and
`(μ = 0 ∧ λ < 0) ∨ (λ = 0 ∧ γ ≠ 0 ∧ μ < 0)`. -/
theorem matrixRankOne_equiv_E6_partIII {β γ lam mu : ℝ} (hβ : β ≠ 0)
    (h : (mu = 0 ∧ lam < 0) ∨ (lam = 0 ∧ γ ≠ 0 ∧ mu < 0)) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ] algE6) := by
  rcases h with ⟨rfl, hlam⟩ | ⟨rfl, hγ, hmu⟩
  · have hlam_ne : lam ≠ 0 := ne_of_lt hlam
    have hq' : β ^ 2 + (0 / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 hβ
    obtain ⟨e⟩ := matrixRankOne_equiv_E6_partII (α := β) (β := γ) (γ := 0)
      (lam := 0 / lam) (mu := 1 / lam) hq'
      (Or.inl ⟨zero_div lam, div_neg_of_pos_of_neg one_pos hlam⟩)
    exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩
  · have hmu_ne : mu ≠ 0 := ne_of_lt hmu
    have hq' : γ ^ 2 + 0 * β ^ 2 + (1 / mu) * 0 ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 hγ
    obtain ⟨e⟩ := matrixRankOne_equiv_E6_partII (α := γ) (β := β) (γ := 0)
      (lam := 0) (mu := 1 / mu) hq'
      (Or.inl ⟨rfl, div_neg_of_pos_of_neg one_pos hmu⟩)
    exact ⟨(rankOneSwap02PartIII hmu_ne).trans e⟩

/-- `OfMatrix (matrixRankOne 0 β γ λ μ) ≃ₙₐ[ℝ] E₇` when `β ≠ 0`, `λ > 0`, `μ > 0`. -/
theorem matrixRankOne_equiv_E7_partIII {β γ lam mu : ℝ}
    (hβ : β ≠ 0) (hlam : 0 < lam) (hmu : 0 < mu) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ] algE7) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  obtain ⟨e⟩ := matrixRankOne_equiv_E7_partII (α := β) (β := γ) (γ := 0)
    (lam := mu / lam) (mu := 1 / lam) hβ (div_pos hmu hlam) (one_div_pos.mpr hlam)
  exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩

/-- `OfMatrix (matrixRankOne 0 β γ λ μ) ≃ₙₐ[ℝ] E₈` when `β ≠ 0` and
`(λ < 0 ∧ μ < 0) ∨ (λ β² + μ γ² > 0 ∧ λ μ < 0)`. -/
theorem matrixRankOne_equiv_E8_partIII {β γ lam mu : ℝ} (hβ : β ≠ 0)
    (h : (lam < 0 ∧ mu < 0) ∨ (0 < lam * β ^ 2 + mu * γ ^ 2 ∧ lam * mu < 0)) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ] algE8) := by
  rcases h with ⟨hlam, hmu⟩ | ⟨hqpos, hlm⟩
  · have hlam_ne : lam ≠ 0 := ne_of_lt hlam
    have hml_pos : 0 < mu / lam := div_pos_of_neg_of_neg hmu hlam
    have h1l_neg : 1 / lam < 0 := div_neg_of_pos_of_neg one_pos hlam
    have hq' : 0 < β ^ 2 + (mu / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 := by
      have : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
      have : 0 ≤ (mu / lam) * γ ^ 2 := mul_nonneg (le_of_lt hml_pos) (sq_nonneg γ)
      linarith
    obtain ⟨e⟩ := matrixRankOne_equiv_E8_partII (α := β) (β := γ) (γ := 0)
      (lam := mu / lam) (mu := 1 / lam) hβ (ne_of_gt hq')
      (Or.inl ⟨hml_pos, h1l_neg, hq'⟩)
    exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩
  · rcases mul_neg_iff.mp hlm with ⟨hlam, hmu⟩ | ⟨hlam, hmu⟩
    · have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      have hS' : 0 < β ^ 2 + (mu / lam) * γ ^ 2 := by
        have : β ^ 2 + (mu / lam) * γ ^ 2 = (lam * β ^ 2 + mu * γ ^ 2) / lam := by
          field_simp [hlam_ne]
        rw [this]; exact div_pos hqpos hlam
      have hq' : β ^ 2 + (mu / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 ≠ 0 := by linarith
      obtain ⟨e⟩ := matrixRankOne_equiv_E8_partII (α := β) (β := γ) (γ := 0)
        (lam := mu / lam) (mu := 1 / lam) hβ hq'
        (Or.inr (Or.inr (Or.inl ⟨div_neg_of_neg_of_pos hmu hlam, one_div_pos.mpr hlam, hS'⟩)))
      exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩
    · have hlam_ne : lam ≠ 0 := ne_of_lt hlam
      have hS' : β ^ 2 + (mu / lam) * γ ^ 2 < 0 := by
        have : β ^ 2 + (mu / lam) * γ ^ 2 = (lam * β ^ 2 + mu * γ ^ 2) / lam := by
          field_simp [hlam_ne]
        rw [this]; exact div_neg_of_pos_of_neg hqpos hlam
      have hq' : β ^ 2 + (mu / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 ≠ 0 := by linarith
      obtain ⟨e⟩ := matrixRankOne_equiv_E8_partII (α := β) (β := γ) (γ := 0)
        (lam := mu / lam) (mu := 1 / lam) hβ hq'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨div_neg_of_pos_of_neg hmu hlam, div_neg_of_pos_of_neg one_pos hlam, hS'⟩)))))
      exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩

/-- `OfMatrix (matrixRankOne 0 β γ λ μ) ≃ₙₐ[ℝ] E₉` when `β ≠ 0`, `λ β² + μ γ² < 0`, and
`λ μ < 0`. -/
theorem matrixRankOne_equiv_E9_partIII {β γ lam mu : ℝ} (hβ : β ≠ 0)
    (hqneg : lam * β ^ 2 + mu * γ ^ 2 < 0) (hlm : lam * mu < 0) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ lam mu) ≃ₙₐ[ℝ] algE9) := by
  rcases mul_neg_iff.mp hlm with ⟨hlam, hmu⟩ | ⟨hlam, hmu⟩
  · have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hS' : β ^ 2 + (mu / lam) * γ ^ 2 < 0 := by
      have : β ^ 2 + (mu / lam) * γ ^ 2 = (lam * β ^ 2 + mu * γ ^ 2) / lam := by
        field_simp [hlam_ne]
      rw [this]; exact div_neg_of_neg_of_pos hqneg hlam
    have hq' : β ^ 2 + (mu / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 < 0 := by linarith
    obtain ⟨e⟩ := matrixRankOne_equiv_E9_partII (α := β) (β := γ) (γ := 0)
      (lam := mu / lam) (mu := 1 / lam) hβ (ne_of_lt hq')
      (Or.inr (Or.inl ⟨div_neg_of_neg_of_pos hmu hlam, one_div_pos.mpr hlam, hS', hq'⟩))
    exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩
  · have hlam_ne : lam ≠ 0 := ne_of_lt hlam
    have hS' : 0 < β ^ 2 + (mu / lam) * γ ^ 2 := by
      have : β ^ 2 + (mu / lam) * γ ^ 2 = (lam * β ^ 2 + mu * γ ^ 2) / lam := by
        field_simp [hlam_ne]
      rw [this]; exact div_pos_of_neg_of_neg hqneg hlam
    have hq' : 0 < β ^ 2 + (mu / lam) * γ ^ 2 + (1 / lam) * 0 ^ 2 := by linarith
    obtain ⟨e⟩ := matrixRankOne_equiv_E9_partII (α := β) (β := γ) (γ := 0)
      (lam := mu / lam) (mu := 1 / lam) hβ (ne_of_gt hq')
      (Or.inr (Or.inr ⟨div_neg_of_pos_of_neg hmu hlam,
        div_neg_of_pos_of_neg one_pos hlam, hS', hq'⟩))
    exact ⟨(rankOneCyclePartIII hlam_ne).trans e⟩

/-- `OfMatrix (matrixRankOne 0 β γ 0 0) ≃ₙₐ[ℝ] E₁₀` when `β ≠ 0`. -/
theorem matrixRankOne_equiv_E10_partIII {β γ : ℝ} (hβ : β ≠ 0) :
    Nonempty (OfMatrix (matrixRankOne 0 β γ 0 0) ≃ₙₐ[ℝ] algE10) := by
  refine ⟨rankOneEquivOfRows (M' := matrixE10)
    0 β γ
    0 0 (1 / β)
    1 0 0
    ?_ (by ring) (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet : 0 * (0 * 0 - 1 / β * 0) - β * (0 * 0 - 1 / β * 1) + γ * (0 * 0 - 0 * 1) = 1 := by
      field_simp [hβ]; ring
    rw [hdet]; norm_num
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring
  · simp only [matrixE10_apply]; ring

/-- `OfMatrix (matrixRankOne 0 β 0 0 μ) ≃ₙₐ[ℝ] E₁₁` when `β ≠ 0` and `μ > 0`. -/
theorem matrixRankOne_equiv_E11_partIII {β mu : ℝ} (hβ : β ≠ 0) (hmu : 0 < mu) :
    Nonempty (OfMatrix (matrixRankOne 0 β 0 0 mu) ≃ₙₐ[ℝ] algE11) := by
  let s := Real.sqrt mu
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmu)
  have hs_sq : s ^ 2 = mu := Real.sq_sqrt (le_of_lt hmu)
  refine ⟨rankOneEquivOfRows (M' := matrixE11)
    0 β 0
    1 0 0
    0 0 (1 / s)
    ?_ (by ring) (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet : 0 * (0 * (1 / s) - 0 * 0) - β * (1 * (1 / s) - 0 * 0) + 0 * (1 * 0 - 0 * 0) =
        -(β / s) := by ring
    rw [hdet]
    exact neg_ne_zero.mpr (div_ne_zero hβ hs_ne)
  · simp only [matrixE11_apply]; ring
  · simp only [matrixE11_apply]; ring
  · simp only [matrixE11_apply]; ring
  · simp only [matrixE11_apply]; ring
  · simp only [matrixE11_apply]; ring
  · simp only [matrixE11_apply]; ring
  · simp only [matrixE11_apply]; ring
  · simp only [matrixE11_apply]
    have h1 : (0 * 0 + 0 * (0 * 0) + mu * (1 / s * (1 / s))) * β = mu * β / s ^ 2 := by
      field_simp [hs_ne]; ring
    rw [h1, hs_sq]; field_simp [ne_of_gt hmu]; ring
  · simp only [matrixE11_apply]; ring

/-- `OfMatrix (matrixRankOne 0 β 0 0 μ) ≃ₙₐ[ℝ] E₁₂` when `β ≠ 0` and `μ < 0`. -/
theorem matrixRankOne_equiv_E12_partIII {β mu : ℝ} (hβ : β ≠ 0) (hmu : mu < 0) :
    Nonempty (OfMatrix (matrixRankOne 0 β 0 0 mu) ≃ₙₐ[ℝ] algE12) := by
  let s := Real.sqrt (-mu)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hmu))
  have hs_sq : s ^ 2 = -mu := Real.sq_sqrt (le_of_lt (neg_pos.mpr hmu))
  refine ⟨rankOneEquivOfRows (M' := matrixE12)
    0 β 0
    1 0 0
    0 0 (1 / s)
    ?_ (by ring) (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hdet : 0 * (0 * (1 / s) - 0 * 0) - β * (1 * (1 / s) - 0 * 0) + 0 * (1 * 0 - 0 * 0) =
        -(β / s) := by ring
    rw [hdet]
    exact neg_ne_zero.mpr (div_ne_zero hβ hs_ne)
  · simp only [matrixE12_apply]; ring
  · simp only [matrixE12_apply]; ring
  · simp only [matrixE12_apply]; ring
  · simp only [matrixE12_apply]; ring
  · simp only [matrixE12_apply]; ring
  · simp only [matrixE12_apply]; ring
  · simp only [matrixE12_apply]; ring
  · simp only [matrixE12_apply]
    have h1 : (0 * 0 + 0 * (0 * 0) + mu * (1 / s * (1 / s))) * β = mu * β / s ^ 2 := by
      field_simp [hs_ne]; ring
    rw [h1, hs_sq]; field_simp [ne_of_lt hmu]; ring
  · simp only [matrixE12_apply]; ring

/-! ### 5. Theorem 3: Classification of `E₃^{[s,t]}` -/

/-- Helper: `θ(s) = (η(s) + φ₁(s) ϑ(s) + φ₂(s) κ(s))⁻¹ ≠ 0`, so `algChain3` is isomorphic to
`OfMatrix (matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s))` via `equivOfMatrixScale`. -/
private noncomputable def chain3EquivRankOne {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0) :
    algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ]
      OfMatrix (matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s)) :=
  matrixChain3_eq_smul η ϑ κ φ₁ φ₂ s t ▸
    equivOfMatrixScale (matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s)) (inv_ne_zero hdenom)

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₁` when `η(t) ≠ 0` and
`η(t)² + φ₁(s) ϑ(t)² + φ₂(s) κ(t)² = 0`. -/
theorem algChain3_equiv_E1 {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t ≠ 0) (hq : η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 = 0)
    (h : (φ₂ s = 0 ∧ φ₁ s * ϑ t * κ t ≠ 0) ∨
         (φ₁ s = 0 ∧ φ₂ s * ϑ t * κ t ≠ 0) ∨
         (κ t = 0 ∧ φ₂ s = 0 ∧ φ₁ s * ϑ t ≠ 0) ∨
         (φ₁ s = 0 ∧ ϑ t = 0 ∧ κ t * φ₂ s ≠ 0)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE1) := by
  have h' : (φ₂ s = 0 ∧ φ₁ s * ϑ t * κ t ≠ 0) ∨
      (φ₁ s = 0 ∧ ϑ t * κ t * φ₂ s ≠ 0) ∨
      (κ t = 0 ∧ φ₂ s = 0 ∧ φ₁ s * ϑ t ≠ 0) ∨
      (φ₁ s = 0 ∧ ϑ t = 0 ∧ κ t * φ₂ s ≠ 0) := by
    rcases h with h1 | ⟨h1, h2⟩ | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, by convert h2 using 1; ring⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  obtain ⟨e⟩ := matrixRankOne_equiv_E1_partI hη hq h'
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₂` when `η(t) ≠ 0` and
`η(t)² + φ₁(s) ϑ(t)² + φ₂(s) κ(t)² = 0`. -/
theorem algChain3_equiv_E2_partI {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t ≠ 0) (hq : η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 = 0)
    (h : (κ t = 0 ∧ φ₁ s * φ₂ s * ϑ t ≠ 0 ∧ 0 < φ₂ s) ∨
         (ϑ t = 0 ∧ φ₁ s * φ₂ s * κ t ≠ 0 ∧ 0 < φ₁ s) ∨
         (φ₁ s * φ₂ s * ϑ t * κ t ≠ 0)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE2) := by
  have h' : (κ t = 0 ∧ φ₁ s * ϑ t * φ₂ s ≠ 0 ∧ 0 < φ₂ s) ∨
      (ϑ t = 0 ∧ φ₁ s * κ t * φ₂ s ≠ 0 ∧ 0 < φ₁ s) ∨
      (φ₁ s * ϑ t * κ t * φ₂ s ≠ 0) := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h3
    · exact Or.inl ⟨h1, by convert h2 using 1; ring, h3⟩
    · exact Or.inr (Or.inl ⟨h1, by convert h2 using 1; ring, h3⟩)
    · exact Or.inr (Or.inr (by convert h3 using 1; ring))
  obtain ⟨e⟩ := matrixRankOne_equiv_E2_partI hη hq h'
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₃` when `η(t) ≠ 0` and
`η(t)² + φ₁(s) ϑ(t)² + φ₂(s) κ(t)² = 0`. -/
theorem algChain3_equiv_E3_partI {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t ≠ 0) (hq : η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 = 0)
    (h : (κ t = 0 ∧ φ₁ s * φ₂ s * ϑ t ≠ 0 ∧ φ₂ s < 0) ∨
         (ϑ t = 0 ∧ φ₁ s * φ₂ s * κ t ≠ 0 ∧ φ₁ s < 0)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE3) := by
  have h' : (κ t = 0 ∧ φ₁ s * ϑ t * φ₂ s ≠ 0 ∧ φ₂ s < 0) ∨
      (ϑ t = 0 ∧ φ₁ s * κ t * φ₂ s ≠ 0 ∧ φ₁ s < 0) := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, by convert h2 using 1; ring, h3⟩
    · exact Or.inr ⟨h1, by convert h2 using 1; ring, h3⟩
  obtain ⟨e⟩ := matrixRankOne_equiv_E3_partI hη hq h'
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₄` when `η(t) ≠ 0` and `φ₁(s) = φ₂(s) = 0`.
-/
theorem algChain3_equiv_E4 {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t ≠ 0) (h1 : φ₁ s = 0) (h2 : φ₂ s = 0) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE4) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E4_partII (β := ϑ t) (γ := κ t) hη
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne (η t) (ϑ t) (κ t) 0 0 := by rw [h1, h2]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₅` when
`η(t)² + φ₁(s) ϑ(t)² + φ₂(s) κ(t)² ≠ 0` and `(φ₁(s) = 0 ∧ φ₂(s) > 0) ∨ (φ₂(s) = 0 ∧ φ₁(s) > 0)`. -/
theorem algChain3_equiv_E5_partII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hq : η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 ≠ 0)
    (h : (φ₁ s = 0 ∧ 0 < φ₂ s) ∨ (φ₂ s = 0 ∧ 0 < φ₁ s)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE5) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E5_partII hq h
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₆` when
`η(t)² + φ₁(s) ϑ(t)² + φ₂(s) κ(t)² ≠ 0` and `(φ₁(s) = 0 ∧ φ₂(s) < 0) ∨ (φ₂(s) = 0 ∧ φ₁(s) < 0)`. -/
theorem algChain3_equiv_E6_partII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hq : η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 ≠ 0)
    (h : (φ₁ s = 0 ∧ φ₂ s < 0) ∨ (φ₂ s = 0 ∧ φ₁ s < 0)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE6) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E6_partII hq h
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₇` when `η(t) ≠ 0`, `φ₁(s) > 0`, and
`φ₂(s) > 0`. -/
theorem algChain3_equiv_E7_partII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t ≠ 0) (h1 : 0 < φ₁ s) (h2 : 0 < φ₂ s) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE7) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E7_partII (β := ϑ t) (γ := κ t) hη h1 h2
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₈` when `η(t) ≠ 0` and
`η(t)² + φ₁(s) ϑ(t)² + φ₂(s) κ(t)² ≠ 0`. -/
theorem algChain3_equiv_E8_partII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t ≠ 0) (hq : η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 ≠ 0)
    (h : (0 < φ₁ s ∧ φ₂ s < 0 ∧ 0 < η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2) ∨
         (φ₁ s < 0 ∧ 0 < φ₂ s ∧ η t ^ 2 + φ₁ s * ϑ t ^ 2 < 0 ∧
            0 < η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2) ∨
         (φ₁ s < 0 ∧ 0 < φ₂ s ∧ 0 < η t ^ 2 + φ₁ s * ϑ t ^ 2) ∨
         (φ₁ s < 0 ∧ φ₂ s < 0 ∧ 0 < η t ^ 2 + φ₁ s * ϑ t ^ 2 ∧
            η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 < 0) ∨
         (φ₁ s < 0 ∧ φ₂ s < 0 ∧ η t ^ 2 + φ₁ s * ϑ t ^ 2 < 0) ∨
         (φ₁ s ≠ 0 ∧ φ₂ s ≠ 0 ∧ η t ^ 2 + φ₁ s * ϑ t ^ 2 = 0)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE8) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E8_partII hη hq h
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₉` when `η(t) ≠ 0` and
`η(t)² + φ₁(s) ϑ(t)² + φ₂(s) κ(t)² ≠ 0`. -/
theorem algChain3_equiv_E9_partII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t ≠ 0) (hq : η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 ≠ 0)
    (h : (0 < φ₁ s ∧ φ₂ s < 0 ∧ η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 < 0) ∨
         (φ₁ s < 0 ∧ 0 < φ₂ s ∧ η t ^ 2 + φ₁ s * ϑ t ^ 2 < 0 ∧
            η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 < 0) ∨
         (φ₁ s < 0 ∧ φ₂ s < 0 ∧ 0 < η t ^ 2 + φ₁ s * ϑ t ^ 2 ∧
            0 < η t ^ 2 + φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE9) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E9_partII hη hq h
  exact ⟨(chain3EquivRankOne hdenom).trans e⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₂` when `η(t) = 0`, `ϑ(t) ≠ 0`, `φ₂(s) ≠ 0`,
`κ(t) ≠ 0`, `φ₁(s) > 0`, and `φ₁(s) ϑ(t)² + φ₂(s) κ(t)² = 0`. -/
theorem algChain3_equiv_E2_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0)
    (hφ₂ : φ₂ s ≠ 0) (hκ : κ t ≠ 0) (hφ₁ : 0 < φ₁ s)
    (hq : φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 = 0) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE2) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E2_partIII hϑ hφ₂ hκ hφ₁ hq
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by rw [hη]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₃` when `η(t) = 0`, `ϑ(t) ≠ 0`, `φ₂(s) ≠ 0`,
`κ(t) ≠ 0`, `φ₁(s) < 0`, and `φ₁(s) ϑ(t)² + φ₂(s) κ(t)² = 0`. -/
theorem algChain3_equiv_E3_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0)
    (hφ₂ : φ₂ s ≠ 0) (hκ : κ t ≠ 0) (hφ₁ : φ₁ s < 0)
    (hq : φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 = 0) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE3) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E3_partIII hϑ hφ₂ hκ hφ₁ hq
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by rw [hη]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₅` when `η(t) = 0`, `ϑ(t) ≠ 0`, and
`(φ₂(s) = 0 ∧ φ₁(s) > 0) ∨ (φ₁(s) = 0 ∧ κ(t) ≠ 0 ∧ φ₂(s) > 0)`. -/
theorem algChain3_equiv_E5_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0)
    (h : (φ₂ s = 0 ∧ 0 < φ₁ s) ∨ (φ₁ s = 0 ∧ κ t ≠ 0 ∧ 0 < φ₂ s)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE5) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E5_partIII hϑ h
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by rw [hη]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₆` when `η(t) = 0`, `ϑ(t) ≠ 0`, and
`(φ₂(s) = 0 ∧ φ₁(s) < 0) ∨ (φ₁(s) = 0 ∧ κ(t) ≠ 0 ∧ φ₂(s) < 0)`. -/
theorem algChain3_equiv_E6_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0)
    (h : (φ₂ s = 0 ∧ φ₁ s < 0) ∨ (φ₁ s = 0 ∧ κ t ≠ 0 ∧ φ₂ s < 0)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE6) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E6_partIII hϑ h
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by rw [hη]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₇` when `η(t) = 0`, `ϑ(t) ≠ 0`, `φ₁(s) > 0`,
and `φ₂(s) > 0`. -/
theorem algChain3_equiv_E7_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0) (h1 : 0 < φ₁ s) (h2 : 0 < φ₂ s) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE7) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E7_partIII (γ := κ t) hϑ h1 h2
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by rw [hη]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₈` when `η(t) = 0`, `ϑ(t) ≠ 0`, and
`(φ₁(s) < 0 ∧ φ₂(s) < 0) ∨ (φ₁(s) ϑ(t)² + φ₂(s) κ(t)² > 0 ∧ φ₁(s) φ₂(s) < 0)`. -/
theorem algChain3_equiv_E8_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0)
    (h : (φ₁ s < 0 ∧ φ₂ s < 0) ∨
         (0 < φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 ∧ φ₁ s * φ₂ s < 0)) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE8) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E8_partIII hϑ h
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by rw [hη]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₉` when `η(t) = 0`, `ϑ(t) ≠ 0`,
`φ₁(s) ϑ(t)² + φ₂(s) κ(t)² < 0`, and `φ₁(s) φ₂(s) < 0`. -/
theorem algChain3_equiv_E9_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0)
    (hq : φ₁ s * ϑ t ^ 2 + φ₂ s * κ t ^ 2 < 0) (hprod : φ₁ s * φ₂ s < 0) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE9) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E9_partIII hϑ hq hprod
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by rw [hη]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₁₀` when `η(t) = 0`, `ϑ(t) ≠ 0`, and
`φ₁(s) = φ₂(s) = 0`. -/
theorem algChain3_equiv_E10_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0) (h1 : φ₁ s = 0) (h2 : φ₂ s = 0) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE10) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E10_partIII (γ := κ t) hϑ
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) (κ t) 0 0 := by rw [hη, h1, h2]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₁₁` when `η(t) = 0`, `ϑ(t) ≠ 0`, `φ₁(s) = 0`,
`κ(t) = 0`, and `φ₂(s) > 0`. -/
theorem algChain3_equiv_E11_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0) (h1 : φ₁ s = 0) (hκ : κ t = 0) (h2 : 0 < φ₂ s) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE11) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E11_partIII hϑ h2
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) 0 0 (φ₂ s) := by rw [hη, h1, hκ]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

/-- Classification of `E₃^{[s,t]}` isomorphic to `E₁₂` when `η(t) = 0`, `ϑ(t) ≠ 0`, `φ₁(s) = 0`,
`κ(t) = 0`, and `φ₂(s) < 0`. -/
theorem algChain3_equiv_E12_partIII {η ϑ κ φ₁ φ₂ : ℝ → ℝ} {s t : ℝ}
    (hdenom : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0)
    (hη : η t = 0) (hϑ : ϑ t ≠ 0) (h1 : φ₁ s = 0) (hκ : κ t = 0) (h2 : φ₂ s < 0) :
    Nonempty (algChain3 η ϑ κ φ₁ φ₂ s t ≃ₙₐ[ℝ] algE12) := by
  obtain ⟨e⟩ := matrixRankOne_equiv_E12_partIII hϑ h2
  have hEq : matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) =
      matrixRankOne 0 (ϑ t) 0 0 (φ₂ s) := by rw [hη, h1, hκ]
  exact ⟨(chain3EquivRankOne hdenom).trans (hEq ▸ e)⟩

end Papers.arxiv_2107_02756
