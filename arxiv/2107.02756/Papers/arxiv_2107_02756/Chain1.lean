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
# Classification of Constant-Row Evolution Algebras and Chain 1 (`E₁^{[s,t]}`)

Complete classification of three-dimensional real evolution algebras with constant-row structure
matrix `matrixConstRow λ μ γ` under `λ + μ + γ ≠ 0`, together with the resulting classification
of the first chain of evolution algebras `E₁^{[s,t]}`, the non-isomorphism remark excluding
`E₁, E₂, E₃, E₁₀, E₁₁, E₁₂`, and the concrete polynomial/rational example partitioning
`{(s, t) : 0 ≤ s ≤ t}` into six isomorphism classes.

## Main declarations

- **Constant-row classification (Lemma 1)**:
  `Papers.arxiv_2107_02756.matrixConstRow_equiv_E4`,
  `matrixConstRow_equiv_E5`, `matrixConstRow_equiv_E6`,
  `matrixConstRow_equiv_E7`, `matrixConstRow_equiv_E8`, `matrixConstRow_equiv_E9`,
  `matrixConstRow_classification`.
- **Classification of `E₁^{[s,t]}` (Theorem 1 & Remark 1)**:
  `algChain1_equiv_E4`, `algChain1_equiv_E5`, `algChain1_equiv_E6`,
  `algChain1_equiv_E7`, `algChain1_equiv_E8`, `algChain1_equiv_E9`,
  `algChain1_not_equiv_E1_E2_E3_E10_E11_E12`.
- **Example 1**: `example1H`, `example1G`, `example1F`, `example1_classification`.

## Source correspondence

- `NR-FlowAlg.tex` (`arXiv:2107.02756`, Section 2.1):
  - Lemma 1: `matrixConstRow_equiv_E4` through `matrixConstRow_equiv_E9`,
    `matrixConstRow_classification`, and `not_equiv_E1_of_matrixConstRow` through
    `not_equiv_E12_of_matrixConstRow` in `Foundations.lean`.
  - Theorem 1: `algChain1_equiv_E4` through `algChain1_equiv_E9`.
  - Remark 1: `algChain1_not_equiv_E1_E2_E3_E10_E11_E12`.
  - Example 1: `example1_classification`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2107_02756

open EvolutionAlgebra

open scoped Matrix

/-! ### 1. Basis-change helper for `matrixConstRow` -/

/-- Helper constructing an isomorphism `OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] OfMatrix M'`
from a 3×3 change-of-basis matrix `P` whose determinant is nonzero and whose rows satisfy the
quadratic multiplication relations for `M'`. -/
private noncomputable def constRowEquivOfMatrix {lam mu gam : ℝ} {M' : Matrix (Fin 3) (Fin 3) ℝ}
    (P : Matrix (Fin 3) (Fin 3) ℝ) (hdet : P.det ≠ 0)
    (hmul : ∀ a b j : Fin 3,
      lam * (P a 0 * P b 0) + mu * (P a 1 * P b 1) + gam * (P a 2 * P b 2) =
        if a = b then M' a 0 * P 0 j + M' a 1 * P 1 j + M' a 2 * P 2 j else 0) :
    OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] OfMatrix M' :=
  equivOfBasisChange P (isUnit_iff_ne_zero.mpr hdet) fun a b j ↦ by
    rw [Fin.sum_univ_three, matrixConstRow_apply, matrixConstRow_apply, matrixConstRow_apply]
    simpa [Fin.sum_univ_three] using hmul a b j

/-- Reindexing `matrixConstRow lam mu gam` by swapping coordinates `0` and `1` produces
`matrixConstRow mu lam gam`. -/
private noncomputable def constRowSwap01 (lam mu gam : ℝ) :
    OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] OfMatrix (matrixConstRow mu lam gam) := by
  have hsub : (matrixConstRow lam mu gam).submatrix (Equiv.swap (0 : Fin 3) 1)
      (Equiv.swap (0 : Fin 3) 1) = matrixConstRow mu lam gam := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact hsub ▸ equivOfPerm (matrixConstRow lam mu gam) (Equiv.swap 0 1)

/-- Reindexing `matrixConstRow lam mu gam` by swapping coordinates `0` and `2` produces
`matrixConstRow gam mu lam`. -/
private noncomputable def constRowSwap02 (lam mu gam : ℝ) :
    OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] OfMatrix (matrixConstRow gam mu lam) := by
  have hsub : (matrixConstRow lam mu gam).submatrix (Equiv.swap (0 : Fin 3) 2)
      (Equiv.swap (0 : Fin 3) 2) = matrixConstRow gam mu lam := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact hsub ▸ equivOfPerm (matrixConstRow lam mu gam) (Equiv.swap 0 2)

/-- Helper: determinant of a 3×3 matrix written explicitly in terms of its entries. -/
private theorem det_fin3 (P : Matrix (Fin 3) (Fin 3) ℝ) :
    P.det =
      P 0 0 * (P 1 1 * P 2 2 - P 1 2 * P 2 1) -
      P 0 1 * (P 1 0 * P 2 2 - P 1 2 * P 2 0) +
      P 0 2 * (P 1 0 * P 2 1 - P 1 1 * P 2 0) := by
  rw [Matrix.det_fin_three]; ring

/-! ### 2. Lemma 1: Classification of `matrixConstRow lam mu gam` -/

/-- Explicit 3×3 matrix built from its 9 entries without nested `!![...]` notation. -/
private def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

private theorem mat3_00 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := rfl
private theorem mat3_01 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := rfl
private theorem mat3_02 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := rfl
private theorem mat3_10 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := rfl
private theorem mat3_11 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := rfl
private theorem mat3_12 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := rfl
private theorem mat3_20 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := rfl
private theorem mat3_21 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := rfl
private theorem mat3_22 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := rfl

/-- Helper reducing the 27 multiplication checks for a diagonal-first-column matrix
`diag_0(1, s2, s3)` on `matrixConstRow lam mu gam` (with row 0 equal to `(c, c, c)`) to 6 scalar
equalities. -/
private noncomputable def constRowEquivDiag {lam mu gam s2 s3 c y0 y1 y2 z0 z1 z2 : ℝ}
    (hdet : c * (y1 * z2 - y2 * z1) - c * (y0 * z2 - y2 * z0) + c * (y0 * z1 - y1 * z0) ≠ 0)
    (h00 : lam * (c * c) + mu * (c * c) + gam * (c * c) = c)
    (h11 : lam * (y0 * y0) + mu * (y1 * y1) + gam * (y2 * y2) = s2 * c)
    (h22 : lam * (z0 * z0) + mu * (z1 * z1) + gam * (z2 * z2) = s3 * c)
    (h01 : lam * (c * y0) + mu * (c * y1) + gam * (c * y2) = 0)
    (h02 : lam * (c * z0) + mu * (c * z1) + gam * (c * z2) = 0)
    (h12 : lam * (y0 * z0) + mu * (y1 * z1) + gam * (y2 * z2) = 0) :
    OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ]
      OfMatrix (mat3 1 0 0 s2 0 0 s3 0 0) := by
  let P := mat3 c c c y0 y1 y2 z0 z1 z2
  refine constRowEquivOfMatrix P ?_ ?_
  · rw [det_fin3]
    simpa only [P, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
      mat3_20, mat3_21, mat3_22] using hdet
  · intro a b j
    fin_cases a <;> fin_cases b <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, P,
        mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22,
        one_mul, zero_mul, add_zero]
    · exact h00
    · exact h00
    · exact h00
    · exact h01
    · exact h01
    · exact h01
    · exact h02
    · exact h02
    · exact h02
    · linarith [h01]
    · linarith [h01]
    · linarith [h01]
    · exact h11
    · exact h11
    · exact h11
    · exact h12
    · exact h12
    · exact h12
    · linarith [h02]
    · linarith [h02]
    · linarith [h02]
    · linarith [h12]
    · linarith [h12]
    · linarith [h12]
    · exact h22
    · exact h22
    · exact h22

/-- Constant-row classification helper: `λ ≠ 0, μ = 0, γ = 0` yields `E₄`. -/
private theorem matrixConstRow_equiv_E4_aux {lam : ℝ} (hlam : lam ≠ 0) :
    Nonempty (OfMatrix (matrixConstRow lam 0 0) ≃ₙₐ[ℝ] algE4) := by
  have hM : mat3 1 0 0 0 0 0 0 0 0 = matrixE4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  refine ⟨constRowEquivDiag (c := 1 / lam) (y0 := 0) (y1 := 1) (y2 := 0)
    (z0 := 0) (z1 := 0) (z2 := 1) ?_ ?_ (by ring) (by ring) (by ring) (by ring) (by ring)⟩
  · simpa using one_div_ne_zero hlam
  · field_simp [hlam]; ring

/-- `OfMatrix (matrixConstRow λ μ γ) ≃ₙₐ[ℝ] E₄` when exactly one of `λ, μ, γ` is nonzero. -/
theorem matrixConstRow_equiv_E4 {lam mu gam : ℝ}
    (h : (lam ≠ 0 ∧ mu = 0 ∧ gam = 0) ∨
         (mu ≠ 0 ∧ lam = 0 ∧ gam = 0) ∨
         (gam ≠ 0 ∧ lam = 0 ∧ mu = 0)) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE4) := by
  rcases h with ⟨hlam, rfl, rfl⟩ | ⟨hmu, rfl, rfl⟩ | ⟨hgam, rfl, rfl⟩
  · exact matrixConstRow_equiv_E4_aux hlam
  · obtain ⟨e⟩ := matrixConstRow_equiv_E4_aux hmu
    exact ⟨(constRowSwap01 0 mu 0).trans e⟩
  · obtain ⟨e⟩ := matrixConstRow_equiv_E4_aux hgam
    exact ⟨(constRowSwap02 0 0 gam).trans e⟩

/-- Constant-row classification helper: `λ = 0`, `μ + γ ≠ 0`, `μ γ > 0` yields `E₅`. -/
private theorem matrixConstRow_equiv_E5_aux {mu gam : ℝ}
    (hsum : mu + gam ≠ 0) (hmg : 0 < mu * gam) :
    Nonempty (OfMatrix (matrixConstRow 0 mu gam) ≃ₙₐ[ℝ] algE5) := by
  have hmu : mu ≠ 0 := left_ne_zero_of_mul (ne_of_gt hmg)
  have hgam : gam ≠ 0 := right_ne_zero_of_mul (ne_of_gt hmg)
  have hgm : 0 < gam * mu := by linarith
  have hgm_pos : 0 < gam / mu := div_pos_iff.mpr (mul_pos_iff.mp hgm)
  have hmg_pos : 0 < mu / gam := div_pos_iff.mpr (mul_pos_iff.mp hmg)
  let s1 := Real.sqrt (gam / mu)
  let s2 := Real.sqrt (mu / gam)
  have hs1_sq : s1 ^ 2 = gam / mu := Real.sq_sqrt (le_of_lt hgm_pos)
  have hs2_sq : s2 ^ 2 = mu / gam := Real.sq_sqrt (le_of_lt hmg_pos)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hgm_pos
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hmg_pos
  have hs1s2 : s1 * s2 = 1 := by
    have hmul : s1 * s2 = Real.sqrt ((gam / mu) * (mu / gam)) :=
      (Real.sqrt_mul (le_of_lt hgm_pos) (mu / gam)).symm
    have h1 : (gam / mu) * (mu / gam) = 1 := by field_simp [hmu, hgam]
    rw [hmul, h1, Real.sqrt_one]
  let invS := 1 / (mu + gam)
  have hM : mat3 1 0 0 0 0 0 1 0 0 = matrixE5 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  refine ⟨constRowEquivDiag (c := invS) (y0 := 1) (y1 := 0) (y2 := 0)
    (z0 := 0) (z1 := s1 * invS) (z2 := -s2 * invS) ?_ ?_ (by ring) ?_ (by ring) ?_ (by ring)⟩
  · have hval : invS * (0 * (-s2 * invS) - 0 * (s1 * invS)) -
        invS * (1 * (-s2 * invS) - 0 * 0) +
        invS * (1 * (s1 * invS) - 0 * 0) = invS ^ 2 * (s1 + s2) := by ring
    rw [hval]
    exact mul_ne_zero (pow_ne_zero 2 (one_div_ne_zero hsum)) (ne_of_gt (add_pos hs1_pos hs2_pos))
  · dsimp only [invS]; field_simp [hsum]; ring
  · have h1 : 0 * (0 * 0) + mu * (s1 * invS * (s1 * invS)) +
        gam * (-s2 * invS * (-s2 * invS)) = (mu * s1 ^ 2 + gam * s2 ^ 2) * invS ^ 2 := by ring
    rw [h1, hs1_sq, hs2_sq]; dsimp only [invS]; field_simp [hmu, hgam, hsum]; ring
  · have h2 : 0 * (invS * 0) + mu * (invS * (s1 * invS)) + gam * (invS * (-s2 * invS)) =
        invS ^ 2 * (mu * s1 - gam * s2) := by ring
    have h3 : mu * s1 - gam * s2 = 0 := by
      have : mu * s1 ^ 2 = gam := by rw [hs1_sq]; field_simp [hmu]
      have h4 : (mu * s1 - gam * s2) * s1 = 0 := by
        calc (mu * s1 - gam * s2) * s1 = mu * s1 ^ 2 - gam * (s1 * s2) := by ring
          _ = gam - gam * 1 := by rw [this, hs1s2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h4).resolve_right (ne_of_gt hs1_pos)
    rw [h2, h3, mul_zero]

/-- `OfMatrix (matrixConstRow λ μ γ) ≃ₙₐ[ℝ] E₅` when one of `λ, μ, γ` is zero and
the remaining two have positive product (with `λ + μ + γ ≠ 0`). -/
theorem matrixConstRow_equiv_E5 {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0)
    (h : (lam = 0 ∧ 0 < mu * gam) ∨
         (mu = 0 ∧ 0 < lam * gam) ∨
         (gam = 0 ∧ 0 < lam * mu)) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE5) := by
  rcases h with ⟨rfl, hmg⟩ | ⟨rfl, hlg⟩ | ⟨rfl, hlm⟩
  · exact matrixConstRow_equiv_E5_aux (by simpa using hsum) hmg
  · obtain ⟨e⟩ := matrixConstRow_equiv_E5_aux (mu := lam) (gam := gam)
      (by intro h; apply hsum; linarith) hlg
    exact ⟨(constRowSwap01 lam 0 gam).trans e⟩
  · obtain ⟨e⟩ := matrixConstRow_equiv_E5_aux (mu := mu) (gam := lam)
      (by intro h; apply hsum; linarith) (by rwa [mul_comm])
    exact ⟨(constRowSwap02 lam mu 0).trans e⟩

/-- Constant-row classification helper: `λ = 0`, `μ + γ ≠ 0`, `μ γ < 0` yields `E₆`. -/
private theorem matrixConstRow_equiv_E6_aux {mu gam : ℝ}
    (hsum : mu + gam ≠ 0) (hmg : mu * gam < 0) :
    Nonempty (OfMatrix (matrixConstRow 0 mu gam) ≃ₙₐ[ℝ] algE6) := by
  have hmu : mu ≠ 0 := left_ne_zero_of_mul (ne_of_lt hmg)
  have hgam : gam ≠ 0 := right_ne_zero_of_mul (ne_of_lt hmg)
  have hgm : gam * mu < 0 := by linarith
  have hgm_pos : 0 < -(gam / mu) := by
    have : gam / mu < 0 := div_neg_iff.mpr (mul_neg_iff.mp hgm)
    linarith
  have hmg_pos : 0 < -(mu / gam) := by
    have : mu / gam < 0 := div_neg_iff.mpr (mul_neg_iff.mp hmg)
    linarith
  let s1 := Real.sqrt (-(gam / mu))
  let s2 := Real.sqrt (-(mu / gam))
  have hs1_sq : s1 ^ 2 = -(gam / mu) := Real.sq_sqrt (le_of_lt hgm_pos)
  have hs2_sq : s2 ^ 2 = -(mu / gam) := Real.sq_sqrt (le_of_lt hmg_pos)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hgm_pos
  have hs1s2 : s1 * s2 = 1 := by
    have hmul : s1 * s2 = Real.sqrt ((-(gam / mu)) * (-(mu / gam))) :=
      (Real.sqrt_mul (le_of_lt hgm_pos) (-(mu / gam))).symm
    have h1 : (-(gam / mu)) * (-(mu / gam)) = 1 := by field_simp [hmu, hgam]
    rw [hmul, h1, Real.sqrt_one]
  let invS := 1 / (mu + gam)
  have hM : mat3 1 0 0 0 0 0 (-1) 0 0 = matrixE6 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  refine ⟨constRowEquivDiag (c := invS) (y0 := 1) (y1 := 0) (y2 := 0)
    (z0 := 0) (z1 := s1 * invS) (z2 := s2 * invS) ?_ ?_ (by ring) ?_ (by ring) ?_ (by ring)⟩
  · have hval : invS * (0 * (s2 * invS) - 0 * (s1 * invS)) -
        invS * (1 * (s2 * invS) - 0 * 0) +
        invS * (1 * (s1 * invS) - 0 * 0) = invS ^ 2 * (s1 - s2) := by ring
    rw [hval]
    have hs1_ne_s2 : s1 - s2 ≠ 0 := by
      intro heq
      have hsq : s1 ^ 2 = s2 ^ 2 := by rw [sub_eq_zero.mp heq]
      rw [hs1_sq, hs2_sq] at hsq
      have h2 : gam ^ 2 = mu ^ 2 := by
        have := congrArg (fun x ↦ x * (mu * gam)) hsq
        field_simp [hmu, hgam] at this
        linarith
      have h3 : (gam + mu) * (gam - mu) = 0 := by nlinarith
      rcases mul_eq_zero.mp h3 with hplus | hminus
      · exact hsum (by linarith)
      · have hgm_eq : gam = mu := sub_eq_zero.mp hminus
        rw [hgm_eq] at hmg
        nlinarith [sq_nonneg mu]
    exact mul_ne_zero (pow_ne_zero 2 (one_div_ne_zero hsum)) hs1_ne_s2
  · dsimp only [invS]; field_simp [hsum]; ring
  · have h1 : 0 * (0 * 0) + mu * (s1 * invS * (s1 * invS)) +
        gam * (s2 * invS * (s2 * invS)) = (mu * s1 ^ 2 + gam * s2 ^ 2) * invS ^ 2 := by ring
    rw [h1, hs1_sq, hs2_sq]; dsimp only [invS]; field_simp [hmu, hgam, hsum]; ring
  · have h2 : 0 * (invS * 0) + mu * (invS * (s1 * invS)) + gam * (invS * (s2 * invS)) =
        invS ^ 2 * (mu * s1 + gam * s2) := by ring
    have h3 : mu * s1 + gam * s2 = 0 := by
      have : mu * s1 ^ 2 = -gam := by rw [hs1_sq]; field_simp [hmu]
      have h4 : (mu * s1 + gam * s2) * s1 = 0 := by
        calc (mu * s1 + gam * s2) * s1 = mu * s1 ^ 2 + gam * (s1 * s2) := by ring
          _ = -gam + gam * 1 := by rw [this, hs1s2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h4).resolve_right (ne_of_gt hs1_pos)
    rw [h2, h3, mul_zero]

/-- `OfMatrix (matrixConstRow λ μ γ) ≃ₙₐ[ℝ] E₆` when one of `λ, μ, γ` is zero and
the remaining two have negative product (with `λ + μ + γ ≠ 0`). -/
theorem matrixConstRow_equiv_E6 {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0)
    (h : (lam = 0 ∧ mu * gam < 0) ∨
         (mu = 0 ∧ lam * gam < 0) ∨
         (gam = 0 ∧ lam * mu < 0)) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE6) := by
  rcases h with ⟨rfl, hmg⟩ | ⟨rfl, hlg⟩ | ⟨rfl, hlm⟩
  · exact matrixConstRow_equiv_E6_aux (by simpa using hsum) hmg
  · obtain ⟨e⟩ := matrixConstRow_equiv_E6_aux (mu := lam) (gam := gam)
      (by intro h; apply hsum; linarith) hlg
    exact ⟨(constRowSwap01 lam 0 gam).trans e⟩
  · obtain ⟨e⟩ := matrixConstRow_equiv_E6_aux (mu := mu) (gam := lam)
      (by intro h; apply hsum; linarith) (by rwa [mul_comm])
    exact ⟨(constRowSwap02 lam mu 0).trans e⟩

/-- Unified diagonalization helper for `matrixConstRow` when `λ, μ, γ ≠ 0`, `λ + μ + γ ≠ 0`,
and `λ + μ ≠ 0`. Produces a basis change to `mat3 1 0 0 s2 0 0 s3 0 0` where `s₂ = ±1` is the sign
of `λ μ (λ + μ) (λ + μ + γ)` and `s₃ = ±1` is the sign of `γ (λ + μ)`. -/
private theorem constRow_diag_of_add_ne_zero {lam mu gam : ℝ}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hgam : gam ≠ 0)
    (hlm : lam + mu ≠ 0) (hsum : lam + mu + gam ≠ 0)
    (s2 s3 : ℝ) (hs2_sq : s2 ^ 2 = 1) (hs3_sq : s3 ^ 2 = 1)
    (hpos2 : 0 < s2 * (lam * mu * (lam + mu) * (lam + mu + gam)))
    (hpos3 : 0 < s3 * (gam * (lam + mu))) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ]
      OfMatrix (mat3 1 0 0 s2 0 0 s3 0 0)) := by
  let r2 := Real.sqrt (s2 * (lam * mu * (lam + mu) * (lam + mu + gam)))
  let r3 := Real.sqrt (s3 * (gam * (lam + mu)))
  have hr2_ne : r2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos2)
  have hr3_ne : r3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos3)
  have hr2_sq : r2 ^ 2 = s2 * (lam * mu * (lam + mu) * (lam + mu + gam)) :=
    Real.sq_sqrt (le_of_lt hpos2)
  have hr3_sq : r3 ^ 2 = s3 * (gam * (lam + mu)) := Real.sq_sqrt (le_of_lt hpos3)
  have hs2_ne : s2 ≠ 0 := by intro h0; rw [h0] at hs2_sq; norm_num at hs2_sq
  have hs3_ne : s3 ≠ 0 := by intro h0; rw [h0] at hs3_sq; norm_num at hs3_sq
  let S := lam + mu + gam
  refine ⟨constRowEquivDiag (c := 1 / S)
    (y0 := -mu / r2) (y1 := lam / r2) (y2 := 0)
    (z0 := gam / (r3 * S)) (z1 := gam / (r3 * S)) (z2 := -(lam + mu) / (r3 * S))
    ?_ ?_ ?_ ?_ (by ring) (by ring) (by ring)⟩
  · have hdet_eq :
        1 / S * (lam / r2 * (-(lam + mu) / (r3 * S)) - 0 * (gam / (r3 * S))) -
        1 / S * (-mu / r2 * (-(lam + mu) / (r3 * S)) - 0 * (gam / (r3 * S))) +
        1 / S * (-mu / r2 * (gam / (r3 * S)) - lam / r2 * (gam / (r3 * S))) =
        -(lam + mu) / (r2 * r3 * S) := by
      dsimp only [S]; field_simp [hsum, hr2_ne, hr3_ne]; ring
    rw [hdet_eq]
    exact div_ne_zero (neg_ne_zero.mpr hlm) (mul_ne_zero (mul_ne_zero hr2_ne hr3_ne) hsum)
  · dsimp only [S]; field_simp [hsum]
  · have hq : lam * (-mu / r2 * (-mu / r2)) + mu * (lam / r2 * (lam / r2)) + gam * (0 * 0) =
        lam * mu * (lam + mu) / r2 ^ 2 := by field_simp [hr2_ne]; ring
    rw [hq, hr2_sq]; dsimp only [S]; field_simp [hlam, hmu, hlm, hsum, hs2_ne]
    nlinarith [hs2_sq]
  · have hq : lam * (gam / (r3 * S) * (gam / (r3 * S))) +
        mu * (gam / (r3 * S) * (gam / (r3 * S))) +
        gam * (-(lam + mu) / (r3 * S) * (-(lam + mu) / (r3 * S))) =
        gam * (lam + mu) * S / (r3 ^ 2 * S ^ 2) := by
      dsimp only [S]; field_simp [hr3_ne, hsum]; ring
    rw [hq, hr3_sq]; dsimp only [S]; field_simp [hgam, hlm, hsum, hs3_ne]
    nlinarith [hs3_sq]

/-- Helper: swapping coordinates `1` and `2` converts `mat3 1 0 0 (-1) 0 0 1 0 0` into
`matrixE8`. -/
private noncomputable def equivSwap12_to_E8 :
    OfMatrix (mat3 1 0 0 (-1) 0 0 1 0 0) ≃ₙₐ[ℝ] algE8 := by
  have hsub : (mat3 1 0 0 (-1) 0 0 1 0 0).submatrix
      (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2) = matrixE8 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact hsub ▸ equivOfPerm _ (Equiv.swap 1 2)

/-- `OfMatrix (matrixConstRow λ μ γ) ≃ₙₐ[ℝ] E₇` when `λ μ γ ≠ 0`,
`λ μ (λ + μ) (λ + μ + γ) > 0`, and `γ (λ + μ) > 0`. -/
theorem matrixConstRow_equiv_E7 {lam mu gam : ℝ}
    (hnz : lam * mu * gam ≠ 0)
    (h1 : 0 < lam * mu * (lam + mu) * (lam + mu + gam))
    (h2 : 0 < gam * (lam + mu)) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE7) := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have hmu : mu ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have hgam : gam ≠ 0 := right_ne_zero_of_mul hnz
  have hlm : lam + mu ≠ 0 := right_ne_zero_of_mul (ne_of_gt h2)
  have hsum : lam + mu + gam ≠ 0 := right_ne_zero_of_mul (ne_of_gt h1)
  have hM : mat3 1 0 0 1 0 0 1 0 0 = matrixE7 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  exact constRow_diag_of_add_ne_zero hlam hmu hgam hlm hsum 1 1 (by norm_num) (by norm_num)
    (by simpa using h1) (by simpa using h2)

/-- Constant-row classification helper: `λ μ γ ≠ 0` and `λ + μ = 0` yields `E₈`. -/
private theorem matrixConstRow_equiv_E8_of_add_eq_zero {lam mu gam : ℝ}
    (hnz : lam * mu * gam ≠ 0) (hlm : lam + mu = 0) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE8) := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have hgam : gam ≠ 0 := right_ne_zero_of_mul hnz
  have hmu_eq : mu = -lam := by linarith
  subst hmu_eq
  by_cases hlg : lam + gam = 0
  · have hgam_eq : gam = -lam := by linarith
    subst hgam_eq
    have hM : mat3 1 0 0 1 0 0 (-1) 0 0 = matrixE8 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    obtain ⟨e⟩ := constRow_diag_of_add_ne_zero (lam := -lam) (mu := -lam) (gam := lam)
      (neg_ne_zero.mpr hlam) (neg_ne_zero.mpr hlam) hlam
      (by intro h; apply hlam; linarith) (by intro h; apply hlam; linarith)
      1 (-1) (by norm_num) (by norm_num)
      (by have hpos : 0 < lam ^ 4 := by positivity
          nlinarith)
      (by have hpos : 0 < lam ^ 2 := by positivity
          nlinarith)
    rw [hM] at e
    exact ⟨(constRowSwap02 lam (-lam) (-lam)).trans e⟩
  · have hsub : (matrixConstRow lam (-lam) gam).submatrix (Equiv.swap (1 : Fin 3) 2)
        (Equiv.swap (1 : Fin 3) 2) = matrixConstRow lam gam (-lam) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    let eSwap : OfMatrix (matrixConstRow lam (-lam) gam) ≃ₙₐ[ℝ]
        OfMatrix (matrixConstRow lam gam (-lam)) :=
      hsub ▸ equivOfPerm (matrixConstRow lam (-lam) gam) (Equiv.swap 1 2)
    have hgam_sq : 0 < gam ^ 2 := sq_pos_of_ne_zero hgam
    rcases lt_or_gt_of_ne (mul_ne_zero hlam hlg) with hneg | hpos
    · obtain ⟨e⟩ := constRow_diag_of_add_ne_zero (lam := lam) (mu := gam) (gam := -lam)
        hlam hgam (neg_ne_zero.mpr hlam) hlg (by ring_nf; exact hgam)
        (-1) 1 (by norm_num) (by norm_num)
        (by
          have : -1 * (lam * gam * (lam + gam) * (lam + gam + -lam)) =
              gam ^ 2 * (-(lam * (lam + gam))) := by ring
          rw [this]; exact mul_pos hgam_sq (neg_pos.mpr hneg))
        (by
          have : 1 * (-lam * (lam + gam)) = -(lam * (lam + gam)) := by ring
          rw [this]; exact neg_pos.mpr hneg)
      exact ⟨eSwap.trans (e.trans equivSwap12_to_E8)⟩
    · have hM : mat3 1 0 0 1 0 0 (-1) 0 0 = matrixE8 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      obtain ⟨e⟩ := constRow_diag_of_add_ne_zero (lam := lam) (mu := gam) (gam := -lam)
        hlam hgam (neg_ne_zero.mpr hlam) hlg (by ring_nf; exact hgam)
        1 (-1) (by norm_num) (by norm_num)
        (by
          have : 1 * (lam * gam * (lam + gam) * (lam + gam + -lam)) =
              gam ^ 2 * (lam * (lam + gam)) := by ring
          rw [this]; exact mul_pos hgam_sq hpos)
        (by
          have : -1 * (-lam * (lam + gam)) = lam * (lam + gam) := by ring
          rw [this]; exact hpos)
      rw [hM] at e
      exact ⟨eSwap.trans e⟩

/-- `OfMatrix (matrixConstRow λ μ γ) ≃ₙₐ[ℝ] E₈` when `λ μ γ ≠ 0` and either the sign pair
`((λ μ (λ + μ) (λ + μ + γ)), γ (λ + μ))` has mixed signs or `λ + μ = 0`. -/
theorem matrixConstRow_equiv_E8 {lam mu gam : ℝ}
    (h : (lam * mu * gam ≠ 0 ∧ 0 < lam * mu * (lam + mu) * (lam + mu + gam) ∧
            gam * (lam + mu) < 0) ∨
         (lam * mu * gam ≠ 0 ∧ lam * mu * (lam + mu) * (lam + mu + gam) < 0 ∧
            0 < gam * (lam + mu)) ∨
         (lam * mu * gam ≠ 0 ∧ lam + mu = 0)) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE8) := by
  rcases h with ⟨hnz, h1, h2⟩ | ⟨hnz, h1, h2⟩ | ⟨hnz, hlm⟩
  · have hlam : lam ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hmu : mu ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hgam : gam ≠ 0 := right_ne_zero_of_mul hnz
    have hlm : lam + mu ≠ 0 := right_ne_zero_of_mul (ne_of_lt h2)
    have hsum : lam + mu + gam ≠ 0 := right_ne_zero_of_mul (ne_of_gt h1)
    have hM : mat3 1 0 0 1 0 0 (-1) 0 0 = matrixE8 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [← hM]
    exact constRow_diag_of_add_ne_zero hlam hmu hgam hlm hsum 1 (-1) (by norm_num) (by norm_num)
      (by simpa using h1) (by linarith)
  · have hlam : lam ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hmu : mu ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hgam : gam ≠ 0 := right_ne_zero_of_mul hnz
    have hlm : lam + mu ≠ 0 := right_ne_zero_of_mul (ne_of_gt h2)
    have hsum : lam + mu + gam ≠ 0 := right_ne_zero_of_mul (ne_of_lt h1)
    obtain ⟨e⟩ := constRow_diag_of_add_ne_zero hlam hmu hgam hlm hsum (-1) 1 (by norm_num)
      (by norm_num) (by linarith) (by simpa using h2)
    exact ⟨e.trans equivSwap12_to_E8⟩
  · exact matrixConstRow_equiv_E8_of_add_eq_zero hnz hlm

/-- `OfMatrix (matrixConstRow λ μ γ) ≃ₙₐ[ℝ] E₉` when `λ μ γ ≠ 0`,
`λ μ (λ + μ) (λ + μ + γ) < 0`, and `γ (λ + μ) < 0`. -/
theorem matrixConstRow_equiv_E9 {lam mu gam : ℝ}
    (hnz : lam * mu * gam ≠ 0)
    (h1 : lam * mu * (lam + mu) * (lam + mu + gam) < 0)
    (h2 : gam * (lam + mu) < 0) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE9) := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have hmu : mu ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have hgam : gam ≠ 0 := right_ne_zero_of_mul hnz
  have hlm : lam + mu ≠ 0 := right_ne_zero_of_mul (ne_of_lt h2)
  have hsum : lam + mu + gam ≠ 0 := right_ne_zero_of_mul (ne_of_lt h1)
  have hM : mat3 1 0 0 (-1) 0 0 (-1) 0 0 = matrixE9 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hM]
  exact constRow_diag_of_add_ne_zero hlam hmu hgam hlm hsum (-1) (-1) (by norm_num) (by norm_num)
    (by linarith) (by linarith)

/-- Exhaustive constant-row classification: whenever `λ + μ + γ ≠ 0`,
`OfMatrix (matrixConstRow λ μ γ)` is isomorphic to one of `E₄, E₅, E₆, E₇, E₈, E₉`. -/
theorem matrixConstRow_classification {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0) :
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE4) ∨
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE5) ∨
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE6) ∨
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE7) ∨
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE8) ∨
    Nonempty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE9) := by
  by_cases hlam : lam = 0
  · by_cases hmu : mu = 0
    · have hgam : gam ≠ 0 := by intro hg; apply hsum; linarith
      exact Or.inl (matrixConstRow_equiv_E4 (Or.inr (Or.inr ⟨hgam, hlam, hmu⟩)))
    · by_cases hgam : gam = 0
      · exact Or.inl (matrixConstRow_equiv_E4 (Or.inr (Or.inl ⟨hmu, hlam, hgam⟩)))
      · rcases lt_or_gt_of_ne (mul_ne_zero hmu hgam) with hneg | hpos
        · exact Or.inr (Or.inr (Or.inl (matrixConstRow_equiv_E6 hsum (Or.inl ⟨hlam, hneg⟩))))
        · exact Or.inr (Or.inl (matrixConstRow_equiv_E5 hsum (Or.inl ⟨hlam, hpos⟩)))
  · by_cases hmu : mu = 0
    · by_cases hgam : gam = 0
      · exact Or.inl (matrixConstRow_equiv_E4 (Or.inl ⟨hlam, hmu, hgam⟩))
      · rcases lt_or_gt_of_ne (mul_ne_zero hlam hgam) with hneg | hpos
        · exact Or.inr (Or.inr (Or.inl
            (matrixConstRow_equiv_E6 hsum (Or.inr (Or.inl ⟨hmu, hneg⟩)))))
        · exact Or.inr (Or.inl (matrixConstRow_equiv_E5 hsum (Or.inr (Or.inl ⟨hmu, hpos⟩))))
    · by_cases hgam : gam = 0
      · rcases lt_or_gt_of_ne (mul_ne_zero hlam hmu) with hneg | hpos
        · exact Or.inr (Or.inr (Or.inl
            (matrixConstRow_equiv_E6 hsum (Or.inr (Or.inr ⟨hgam, hneg⟩)))))
        · exact Or.inr (Or.inl (matrixConstRow_equiv_E5 hsum (Or.inr (Or.inr ⟨hgam, hpos⟩))))
      · have hnz : lam * mu * gam ≠ 0 := mul_ne_zero (mul_ne_zero hlam hmu) hgam
        by_cases hlm : lam + mu = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (matrixConstRow_equiv_E8 (Or.inr (Or.inr ⟨hnz, hlm⟩)))))))
        · have hA_ne : lam * mu * (lam + mu) * (lam + mu + gam) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hlam hmu) hlm) hsum
          have hB_ne : gam * (lam + mu) ≠ 0 := mul_ne_zero hgam hlm
          rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos <;>
            rcases lt_or_gt_of_ne hB_ne with hB_neg | hB_pos
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (matrixConstRow_equiv_E9 hnz hA_neg hB_neg)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (matrixConstRow_equiv_E8 (Or.inr (Or.inl ⟨hnz, hA_neg, hB_pos⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (matrixConstRow_equiv_E8 (Or.inl ⟨hnz, hA_pos, hB_neg⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (matrixConstRow_equiv_E7 hnz hA_pos hB_pos))))

/-! ### 3. Theorem 1 and Remark 1: Classification of `E₁^{[s,t]}` -/

private theorem chain1_row_sum {h g f : ℝ → ℝ} {s t : ℝ} (hhs : h s ≠ 0) (hht : h t ≠ 0) :
    h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s) + h t / 2 * (g s - f s) ≠ 0 := by
  have heq : h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s) +
      h t / 2 * (g s - f s) = h t / h s := by ring
  rw [heq]
  exact div_ne_zero hht hhs

/-- Classification of `E₁^{[s,t]}` isomorphic to `E₄` when `h(s) ≠ 0`, `h(t) ≠ 0`, and two of the
row entries vanish. -/
theorem algChain1_equiv_E4 {h g f : ℝ → ℝ} {s t : ℝ} (hhs : h s ≠ 0) (hht : h t ≠ 0)
    (hc : (g s = f s ∧ f s = 1 / h s) ∨
          (g s = f s ∧ f s = -(1 / h s)) ∨
          (g s = -f s ∧ -f s = 1 / h s)) :
    Nonempty (algChain1 h g f s t ≃ₙₐ[ℝ] algE4) := by
  apply matrixConstRow_equiv_E4
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · have : h t / 2 * (1 / h s + f s) = h t / h s := by rw [h2]; ring
      rw [this]; exact div_ne_zero hht hhs
    · rw [h1, h2]; ring
    · rw [h1]; ring
  · right; left
    refine ⟨?_, ?_, ?_⟩
    · have : h t / 2 * (1 / h s - g s) = h t / h s := by rw [h1, h2]; ring
      rw [this]; exact div_ne_zero hht hhs
    · rw [h2]; ring
    · rw [h1]; ring
  · right; right
    refine ⟨?_, ?_, ?_⟩
    · have hf : f s = -(1 / h s) := by linarith
      have hg : g s = 1 / h s := by linarith
      have : h t / 2 * (g s - f s) = h t / h s := by rw [hf, hg]; ring
      rw [this]; exact div_ne_zero hht hhs
    · have : f s = -(1 / h s) := by linarith
      rw [this]; ring
    · rw [h1, h2]; ring

/-- Classification of `E₁^{[s,t]}` isomorphic to `E₅` when `h(s) ≠ 0`, `h(t) ≠ 0`, one row
entry vanishes, and the remaining two have equal signs. -/
theorem algChain1_equiv_E5 {h g f : ℝ → ℝ} {s t : ℝ} (hhs : h s ≠ 0) (hht : h t ≠ 0)
    (hc : (f s = -(1 / h s) ∧ f s ^ 2 > g s ^ 2) ∨
          (g s = 1 / h s ∧ g s ^ 2 > f s ^ 2) ∨
          (g s = f s ∧ 1 / h s ^ 2 > f s ^ 2)) :
    Nonempty (algChain1 h g f s t ≃ₙₐ[ℝ] algE5) := by
  apply matrixConstRow_equiv_E5 (chain1_row_sum hhs hht)
  have hht2 : 0 < h t ^ 2 := sq_pos_of_ne_zero hht
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by rw [h1]; ring, ?_⟩
    have : h t / 2 * (1 / h s - g s) * (h t / 2 * (g s - f s)) =
        (h t ^ 2 / 4) * (f s ^ 2 - g s ^ 2) := by
      have h1' : 1 / h s = -f s := by linarith
      rw [h1']; ring
    rw [this]; nlinarith
  · right; left
    refine ⟨by rw [h1]; ring, ?_⟩
    have : h t / 2 * (1 / h s + f s) * (h t / 2 * (g s - f s)) =
        (h t ^ 2 / 4) * (g s ^ 2 - f s ^ 2) := by
      rw [← h1]; ring
    rw [this]; nlinarith
  · right; right
    refine ⟨by rw [h1]; ring, ?_⟩
    have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) =
        (h t ^ 2 / 4) * (1 / h s ^ 2 - f s ^ 2) := by
      rw [h1]; field_simp [hhs]; ring
    rw [this]; nlinarith

/-- Classification of `E₁^{[s,t]}` isomorphic to `E₆` when `h(s) ≠ 0`, `h(t) ≠ 0`, one row
entry vanishes, and the remaining two have opposite signs. -/
theorem algChain1_equiv_E6 {h g f : ℝ → ℝ} {s t : ℝ} (hhs : h s ≠ 0) (hht : h t ≠ 0)
    (hc : (f s = -(1 / h s) ∧ f s ^ 2 < g s ^ 2) ∨
          (g s = 1 / h s ∧ g s ^ 2 < f s ^ 2) ∨
          (g s = f s ∧ 1 / h s ^ 2 < f s ^ 2)) :
    Nonempty (algChain1 h g f s t ≃ₙₐ[ℝ] algE6) := by
  apply matrixConstRow_equiv_E6 (chain1_row_sum hhs hht)
  have hht2 : 0 < h t ^ 2 := sq_pos_of_ne_zero hht
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by rw [h1]; ring, ?_⟩
    have : h t / 2 * (1 / h s - g s) * (h t / 2 * (g s - f s)) =
        (h t ^ 2 / 4) * (f s ^ 2 - g s ^ 2) := by
      have h1' : 1 / h s = -f s := by linarith
      rw [h1']; ring
    rw [this]; nlinarith
  · right; left
    refine ⟨by rw [h1]; ring, ?_⟩
    have : h t / 2 * (1 / h s + f s) * (h t / 2 * (g s - f s)) =
        (h t ^ 2 / 4) * (g s ^ 2 - f s ^ 2) := by
      rw [← h1]; ring
    rw [this]; nlinarith
  · right; right
    refine ⟨by rw [h1]; ring, ?_⟩
    have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) =
        (h t ^ 2 / 4) * (1 / h s ^ 2 - f s ^ 2) := by
      rw [h1]; field_simp [hhs]; ring
    rw [this]; nlinarith

/-- Classification of `E₁^{[s,t]}` isomorphic to `E₇` when `h(t) ≠ 0`, all three factors
`1 / h(s) + f(s)`, `1 / h(s) - g(s)`, `g(s) - f(s)` are nonzero, and both sign conditions hold
positively. -/
theorem algChain1_equiv_E7 {h g f : ℝ → ℝ} {s t : ℝ} (hht : h t ≠ 0)
    (hnz : (1 / h s + f s) * (1 / h s - g s) * (g s - f s) ≠ 0)
    (h1 : 0 < (g s - f s) * (2 / h s + f s - g s))
    (h2 : 0 < 2 / h s * (1 / h s + f s) * (1 / h s - g s) * (2 / h s + f s - g s)) :
    Nonempty (algChain1 h g f s t ≃ₙₐ[ℝ] algE7) := by
  have hht2 : 0 < h t ^ 2 := sq_pos_of_ne_zero hht
  have hht4 : 0 < h t ^ 4 := by positivity
  apply matrixConstRow_equiv_E7
  · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
        (h t / 2 * (g s - f s)) =
        (h t ^ 3 / 8) * ((1 / h s + f s) * (1 / h s - g s) * (g s - f s)) := by ring
    rw [this]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hht) (by norm_num)) hnz
  · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
        (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) *
        (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s) + h t / 2 * (g s - f s)) =
        (h t ^ 4 / 16) * (2 / h s * (1 / h s + f s) * (1 / h s - g s) *
          (2 / h s + f s - g s)) := by ring
    rw [this]; positivity
  · have : h t / 2 * (g s - f s) * (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) =
        (h t ^ 2 / 4) * ((g s - f s) * (2 / h s + f s - g s)) := by ring
    rw [this]; positivity

/-- Classification of `E₁^{[s,t]}` isomorphic to `E₈` when `h(t) ≠ 0`, all three factors
are nonzero, and either the two sign products have opposite signs or `2 / h(s) + f(s) - g(s) = 0`.
-/
theorem algChain1_equiv_E8 {h g f : ℝ → ℝ} {s t : ℝ} (hht : h t ≠ 0)
    (hc : ((1 / h s + f s) * (1 / h s - g s) * (g s - f s) ≠ 0 ∧
            (g s - f s) * (2 / h s + f s - g s) < 0 ∧
            0 < 2 / h s * (1 / h s + f s) * (1 / h s - g s) * (2 / h s + f s - g s)) ∨
          ((1 / h s + f s) * (1 / h s - g s) * (g s - f s) ≠ 0 ∧
            0 < (g s - f s) * (2 / h s + f s - g s) ∧
            2 / h s * (1 / h s + f s) * (1 / h s - g s) * (2 / h s + f s - g s) < 0) ∨
          ((1 / h s + f s) * (1 / h s - g s) * (g s - f s) ≠ 0 ∧
            2 / h s + f s - g s = 0)) :
    Nonempty (algChain1 h g f s t ≃ₙₐ[ℝ] algE8) := by
  have hht2 : 0 < h t ^ 2 := sq_pos_of_ne_zero hht
  have hht4 : 0 < h t ^ 4 := by positivity
  apply matrixConstRow_equiv_E8
  rcases hc with ⟨hnz, h1, h2⟩ | ⟨hnz, h1, h2⟩ | ⟨hnz, h0⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
          (h t / 2 * (g s - f s)) =
          (h t ^ 3 / 8) * ((1 / h s + f s) * (1 / h s - g s) * (g s - f s)) := by ring
      rw [this]; exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hht) (by norm_num)) hnz
    · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
          (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) *
          (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s) + h t / 2 * (g s - f s)) =
          (h t ^ 4 / 16) * (2 / h s * (1 / h s + f s) * (1 / h s - g s) *
            (2 / h s + f s - g s)) := by ring
      rw [this]; positivity
    · have : h t / 2 * (g s - f s) * (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) =
          (h t ^ 2 / 4) * ((g s - f s) * (2 / h s + f s - g s)) := by ring
      rw [this]; nlinarith
  · right; left
    refine ⟨?_, ?_, ?_⟩
    · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
          (h t / 2 * (g s - f s)) =
          (h t ^ 3 / 8) * ((1 / h s + f s) * (1 / h s - g s) * (g s - f s)) := by ring
      rw [this]; exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hht) (by norm_num)) hnz
    · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
          (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) *
          (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s) + h t / 2 * (g s - f s)) =
          (h t ^ 4 / 16) * (2 / h s * (1 / h s + f s) * (1 / h s - g s) *
            (2 / h s + f s - g s)) := by ring
      rw [this]; nlinarith
    · have : h t / 2 * (g s - f s) * (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) =
          (h t ^ 2 / 4) * ((g s - f s) * (2 / h s + f s - g s)) := by ring
      rw [this]; positivity
  · right; right
    refine ⟨?_, ?_⟩
    · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
          (h t / 2 * (g s - f s)) =
          (h t ^ 3 / 8) * ((1 / h s + f s) * (1 / h s - g s) * (g s - f s)) := by ring
      rw [this]; exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hht) (by norm_num)) hnz
    · have : h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s) =
          h t / 2 * (2 / h s + f s - g s) := by ring
      rw [this, h0, mul_zero]

/-- Classification of `E₁^{[s,t]}` isomorphic to `E₉` when `h(t) ≠ 0`, all three factors
are nonzero, and both sign conditions are strictly negative. -/
theorem algChain1_equiv_E9 {h g f : ℝ → ℝ} {s t : ℝ} (hht : h t ≠ 0)
    (hnz : (1 / h s + f s) * (1 / h s - g s) * (g s - f s) ≠ 0)
    (h1 : (g s - f s) * (2 / h s + f s - g s) < 0)
    (h2 : 2 / h s * (1 / h s + f s) * (1 / h s - g s) * (2 / h s + f s - g s) < 0) :
    Nonempty (algChain1 h g f s t ≃ₙₐ[ℝ] algE9) := by
  have hht2 : 0 < h t ^ 2 := sq_pos_of_ne_zero hht
  have hht4 : 0 < h t ^ 4 := by positivity
  apply matrixConstRow_equiv_E9
  · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
        (h t / 2 * (g s - f s)) =
        (h t ^ 3 / 8) * ((1 / h s + f s) * (1 / h s - g s) * (g s - f s)) := by ring
    rw [this]; exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hht) (by norm_num)) hnz
  · have : h t / 2 * (1 / h s + f s) * (h t / 2 * (1 / h s - g s)) *
        (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) *
        (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s) + h t / 2 * (g s - f s)) =
        (h t ^ 4 / 16) * (2 / h s * (1 / h s + f s) * (1 / h s - g s) *
          (2 / h s + f s - g s)) := by ring
    rw [this]; nlinarith
  · have : h t / 2 * (g s - f s) * (h t / 2 * (1 / h s + f s) + h t / 2 * (1 / h s - g s)) =
        (h t ^ 2 / 4) * ((g s - f s) * (2 / h s + f s - g s)) := by ring
    rw [this]; nlinarith

/-- For any `s, t` with `h(s) ≠ 0` and `h(t) ≠ 0`, `E₁^{[s,t]}` is not isomorphic to
`E₁, E₂, E₃, E₁₀, E₁₁`, or `E₁₂`. -/
theorem algChain1_not_equiv_E1_E2_E3_E10_E11_E12 {h g f : ℝ → ℝ} {s t : ℝ}
    (hhs : h s ≠ 0) (hht : h t ≠ 0) :
    IsEmpty (algChain1 h g f s t ≃ₙₐ[ℝ] algE1) ∧
    IsEmpty (algChain1 h g f s t ≃ₙₐ[ℝ] algE2) ∧
    IsEmpty (algChain1 h g f s t ≃ₙₐ[ℝ] algE3) ∧
    IsEmpty (algChain1 h g f s t ≃ₙₐ[ℝ] algE10) ∧
    IsEmpty (algChain1 h g f s t ≃ₙₐ[ℝ] algE11) ∧
    IsEmpty (algChain1 h g f s t ≃ₙₐ[ℝ] algE12) := by
  have hsum := chain1_row_sum (h := h) (g := g) (f := f) hhs hht
  exact ⟨not_equiv_E1_of_matrixConstRow hsum,
    not_equiv_E2_of_matrixConstRow hsum,
    not_equiv_E3_of_matrixConstRow hsum,
    not_equiv_E10_of_matrixConstRow hsum,
    not_equiv_E11_of_matrixConstRow hsum,
    not_equiv_E12_of_matrixConstRow hsum⟩

/-! ### 4. Example 1 -/

/-- Parameter function `h(s) = (s + 1)⁻¹` for the explicit `E₁^{[s,t]}` time-partition. -/
noncomputable def example1H (s : ℝ) : ℝ := (s + 1)⁻¹

theorem example1H_def (s : ℝ) : example1H s = (s + 1)⁻¹ := rfl

@[simp, grind =] theorem example1H_apply (s : ℝ) : example1H s = (s + 1)⁻¹ := rfl

/-- Parameter function `g(s) = 4s - 16` for the explicit `E₁^{[s,t]}` time-partition. -/
def example1G (s : ℝ) : ℝ := 4 * s - 16

theorem example1G_def (s : ℝ) : example1G s = 4 * s - 16 := rfl

@[simp, grind =] theorem example1G_apply (s : ℝ) : example1G s = 4 * s - 16 := rfl

/-- Parameter function `f(s) = 4s² - 24s + 32` for the explicit `E₁^{[s,t]}` time-partition. -/
def example1F (s : ℝ) : ℝ := 4 * s ^ 2 - 24 * s + 32

theorem example1F_def (s : ℝ) : example1F s = 4 * s ^ 2 - 24 * s + 32 := rfl

@[simp, grind =] theorem example1F_apply (s : ℝ) :
    example1F s = 4 * s ^ 2 - 24 * s + 32 := rfl

private theorem example1H_ne_zero {x : ℝ} (hx : 0 ≤ x) : example1H x ≠ 0 :=
  inv_ne_zero (by linarith)

private theorem example1_one_div_h (s : ℝ) : 1 / example1H s = s + 1 := by
  simp [example1H]

private theorem example1_quad_pos (s : ℝ) :
    0 < 2 / example1H s + example1F s - example1G s := by
  have h1 : 2 / example1H s = 2 * (s + 1) := by simp [example1H, div_eq_mul_inv]
  rw [h1]
  dsimp only [example1F, example1G]
  nlinarith [sq_nonneg (2 * s - 13 / 2)]

/-- Complete time-domain classification of `E₁^{[s,t]}` for
`g(s) = 4s - 16`, `f(s) = 4s² - 24s + 32`, `1/h(s) = s + 1` on `0 ≤ s ≤ t`. -/
theorem example1_classification {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (s = 3 → Nonempty (algChain1 example1H example1G example1F s t ≃ₙₐ[ℝ] algE4)) ∧
    (s = 4 → Nonempty (algChain1 example1H example1G example1F s t ≃ₙₐ[ℝ] algE5)) ∧
    ((s = 11 / 4 ∨ s = 17 / 3) →
      Nonempty (algChain1 example1H example1G example1F s t ≃ₙₐ[ℝ] algE6)) ∧
    ((3 < s ∧ s < 4) →
      Nonempty (algChain1 example1H example1G example1F s t ≃ₙₐ[ℝ] algE7)) ∧
    (((0 ≤ s ∧ s < 11 / 4) ∨ (4 < s ∧ s < 17 / 3)) →
      Nonempty (algChain1 example1H example1G example1F s t ≃ₙₐ[ℝ] algE8)) ∧
    (((11 / 4 < s ∧ s < 3) ∨ 17 / 3 < s) →
      Nonempty (algChain1 example1H example1G example1F s t ≃ₙₐ[ℝ] algE9)) := by
  have hhs : example1H s ≠ 0 := example1H_ne_zero hs
  have hht : example1H t ≠ 0 := example1H_ne_zero (le_trans hs hst)
  have h1h : 1 / example1H s = s + 1 := example1_one_div_h s
  have h2h : 2 / example1H s = 2 * (s + 1) := by simp [example1H, div_eq_mul_inv]
  have hq : 0 < 2 / example1H s + example1F s - example1G s := example1_quad_pos s
  have hf1 : 1 / example1H s + example1F s = (4 * s - 11) * (s - 3) := by
    rw [h1h]; dsimp only [example1F]; ring
  have hf2 : 1 / example1H s - example1G s = 17 - 3 * s := by
    rw [h1h]; dsimp only [example1G]; ring
  have hf3 : example1G s - example1F s = -4 * (s - 3) * (s - 4) := by
    dsimp only [example1G, example1F]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rfl
    exact algChain1_equiv_E4 hhs hht (Or.inr (Or.inl ⟨by norm_num [example1G, example1F],
      by norm_num [example1F, example1H]⟩))
  · intro rfl
    exact algChain1_equiv_E5 hhs hht (Or.inr (Or.inr ⟨by norm_num [example1G, example1F],
      by norm_num [example1F, example1H]⟩))
  · rintro (rfl | rfl)
    · exact algChain1_equiv_E6 hhs hht (Or.inl ⟨by norm_num [example1F, example1H],
        by norm_num [example1G, example1F]⟩)
    · exact algChain1_equiv_E6 hhs hht (Or.inr (Or.inl ⟨by norm_num [example1G, example1H],
        by norm_num [example1G, example1F]⟩))
  · rintro ⟨h3, h4⟩
    have hf1_pos : 0 < 1 / example1H s + example1F s := by rw [hf1]; nlinarith
    have hf2_pos : 0 < 1 / example1H s - example1G s := by rw [hf2]; linarith
    have hf3_pos : 0 < example1G s - example1F s := by rw [hf3]; nlinarith
    have h2h_pos : 0 < 2 / example1H s := by rw [h2h]; linarith
    exact algChain1_equiv_E7 hht
      (mul_ne_zero (mul_ne_zero (ne_of_gt hf1_pos) (ne_of_gt hf2_pos)) (ne_of_gt hf3_pos))
      (mul_pos hf3_pos hq)
      (mul_pos (mul_pos (mul_pos h2h_pos hf1_pos) hf2_pos) hq)
  · rintro (⟨_, h11⟩ | ⟨h4, h17⟩)
    · have hf1_pos : 0 < 1 / example1H s + example1F s := by rw [hf1]; nlinarith
      have hf2_pos : 0 < 1 / example1H s - example1G s := by rw [hf2]; linarith
      have hf3_neg : example1G s - example1F s < 0 := by rw [hf3]; nlinarith
      have h2h_pos : 0 < 2 / example1H s := by rw [h2h]; linarith
      exact algChain1_equiv_E8 hht (Or.inl
        ⟨mul_ne_zero (mul_ne_zero (ne_of_gt hf1_pos) (ne_of_gt hf2_pos)) (ne_of_lt hf3_neg),
         mul_neg_of_neg_of_pos hf3_neg hq,
         mul_pos (mul_pos (mul_pos h2h_pos hf1_pos) hf2_pos) hq⟩)
    · have hf1_pos : 0 < 1 / example1H s + example1F s := by rw [hf1]; nlinarith
      have hf2_pos : 0 < 1 / example1H s - example1G s := by rw [hf2]; linarith
      have hf3_neg : example1G s - example1F s < 0 := by rw [hf3]; nlinarith
      have h2h_pos : 0 < 2 / example1H s := by rw [h2h]; linarith
      exact algChain1_equiv_E8 hht (Or.inl
        ⟨mul_ne_zero (mul_ne_zero (ne_of_gt hf1_pos) (ne_of_gt hf2_pos)) (ne_of_lt hf3_neg),
         mul_neg_of_neg_of_pos hf3_neg hq,
         mul_pos (mul_pos (mul_pos h2h_pos hf1_pos) hf2_pos) hq⟩)
  · rintro (⟨h11, h3⟩ | h17)
    · have hf1_neg : 1 / example1H s + example1F s < 0 := by rw [hf1]; nlinarith
      have hf2_pos : 0 < 1 / example1H s - example1G s := by rw [hf2]; linarith
      have hf3_neg : example1G s - example1F s < 0 := by rw [hf3]; nlinarith
      have h2h_pos : 0 < 2 / example1H s := by rw [h2h]; linarith
      exact algChain1_equiv_E9 hht
        (mul_ne_zero (mul_ne_zero (ne_of_lt hf1_neg) (ne_of_gt hf2_pos)) (ne_of_lt hf3_neg))
        (mul_neg_of_neg_of_pos hf3_neg hq)
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2h_pos hf1_neg)
          hf2_pos) hq)
    · have hf1_pos : 0 < 1 / example1H s + example1F s := by rw [hf1]; nlinarith
      have hf2_neg : 1 / example1H s - example1G s < 0 := by rw [hf2]; linarith
      have hf3_neg : example1G s - example1F s < 0 := by rw [hf3]; nlinarith
      have h2h_pos : 0 < 2 / example1H s := by rw [h2h]; linarith
      exact algChain1_equiv_E9 hht
        (mul_ne_zero (mul_ne_zero (ne_of_gt hf1_pos) (ne_of_lt hf2_neg)) (ne_of_lt hf3_neg))
        (mul_neg_of_neg_of_pos hf3_neg hq)
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h2h_pos hf1_pos) hf2_neg) hq)

end Papers.arxiv_2107_02756
