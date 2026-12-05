module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Yuejian Peng, "An Oppenheim type inequality for positive definite block matrices",
arXiv:2109.02819, https://arxiv.org/abs/2109.02819 (Linear and Multilinear Algebra 70 (19)
(2022) 4455-4466, DOI 10.1080/03081087.2021.1882370). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2109_02819.BlockMatrix

import PaperLib.Analysis.Matrix.DetSupermodularity
import PaperLib.Analysis.Matrix.Fischer
import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Section 2: Base Case $m = 2$ of the Block Oppenheim Inequality

Formalization of Section 2 ("The base case $m = 2$") and Chen's scalar inequality (`\eqref{eq4}`)
from Yongtao Li and Yuejian Peng, "An Oppenheim type inequality for positive definite block
matrices", arXiv:2109.02819.

## Main declarations

- `Papers.arxiv_2109_02819.scalar_hadamard_det_ratio_ineq` (Lemma 2.1): scalar leading-minor
  Hadamard ratio inequality for two positive definite matrices.
- `Papers.arxiv_2109_02819.lin_det_add_ineq` (Lemma 2.2): Lin's four-matrix determinant
  inequality under Loewner box and sum bounds.
- `Papers.arxiv_2109_02819.prod_add_prod_le_of_box` (Corollary 2.3): nonnegative real
  finite-product specialization of Lemma 2.2.
- `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sum` (Eq. `\eqref{eq6}`),
  `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sandwich_left` (Eq. `\eqref{eq7}`),
  `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sandwich_right` (Eq.
  `\eqref{eq8}`), and `Papers.arxiv_2109_02819.block_schur_hadamard_det_ineq` (Proposition 2.4):
  Loewner and determinant inequalities for leading block Schur complements under Hadamard products.
- `Papers.arxiv_2109_02819.fischer_block_ineq` (Lemma 2.5): Fischer's block determinant
  inequality coupled with Hadamard's diagonal product bound.
- `Papers.arxiv_2109_02819.block_hadamard_det_ratio_ineq` (Lemma 2.6): block leading-minor
  Hadamard ratio inequality.
- `Papers.arxiv_2109_02819.oppenheim_block_two` (Theorem 2.7): base case $m = 2$ of the block
  Oppenheim-type determinant inequality.
- `Papers.arxiv_2109_02819.chen_hadamard_det_ineq` (Eq. `\eqref{eq4}`): Chen's scalar Hadamard
  determinant inequality as the $k = 1$ specialization of Theorem 2.7.

## Source correspondence

Corresponds to Section 2 (lines 291–533) and Eq. `\eqref{eq4}` (lines 168–178) of
`main.tex`:
- ``: `Papers.arxiv_2109_02819.scalar_hadamard_det_ratio_ineq`.
- ``: `Papers.arxiv_2109_02819.lin_det_add_ineq`.
- ``: `Papers.arxiv_2109_02819.prod_add_prod_le_of_box`.
- ``: `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sum`.
- ``: `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sandwich_left`.
- ``: `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sandwich_right`.
- ``: `Papers.arxiv_2109_02819.block_schur_hadamard_det_ineq`.
- ``: `Papers.arxiv_2109_02819.fischer_block_ineq`.
- ``: `Papers.arxiv_2109_02819.block_hadamard_det_ratio_ineq`.
- ``: `Papers.arxiv_2109_02819.oppenheim_block_two`.
- ``: `Papers.arxiv_2109_02819.chen_hadamard_det_ineq`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2109_02819

noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Auxiliary Helpers -/

private lemma fromBlocks_hadamard {m n R : Type*} [Mul R]
    (A₁₁ B₁₁ : Matrix m m R) (A₁₂ B₁₂ : Matrix m n R)
    (A₂₁ B₂₁ : Matrix n m R) (A₂₂ B₂₂ : Matrix n n R) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ⊙ fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromBlocks (A₁₁ ⊙ B₁₁) (A₁₂ ⊙ B₁₂) (A₂₁ ⊙ B₂₁) (A₂₂ ⊙ B₂₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma sub_hadamard {m n R : Type*} [NonUnitalNonAssocRing R]
    (A B C : Matrix m n R) : (A - B) ⊙ C = A ⊙ C - B ⊙ C :=
  Matrix.ext fun _ _ ↦ sub_mul _ _ _

private lemma hadamard_sub {m n R : Type*} [NonUnitalNonAssocRing R]
    (A B C : Matrix m n R) : A ⊙ (B - C) = A ⊙ B - A ⊙ C :=
  Matrix.ext fun _ _ ↦ mul_sub _ _ _

private lemma det_leadingSubmatrix_div_eq_sub_quadOverLin {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (p : ℕ) (hp : p + 1 ≤ n) :
    (leadingSubmatrix A (p + 1) hp).det /
        (leadingSubmatrix A p (Nat.le_of_succ_le hp)).det =
      A ⟨p, hp⟩ ⟨p, hp⟩ -
        quadOverLin (leadingOffDiag A p hp) (leadingSubmatrix A p (Nat.le_of_succ_le hp)) 0 0 := by
  have hp0 : p ≤ n := Nat.le_of_succ_le hp
  have hpos : (leadingSubmatrix A p hp0).det ≠ 0 := (leadingSubmatrix_det_pos hA p hp0).ne'
  rw [leadingSubmatrix_det_succ hA p hp, mul_div_cancel_left₀ _ hpos, quadOverLin_def]

/-! ### 1. Lemma 2.1: Scalar Leading-Minor Hadamard Ratio Inequality -/

/-- Scalar leading-minor Hadamard ratio inequality: for positive definite
`A, B : Matrix (Fin n) (Fin n) 𝕜` and `p + 1 ≤ n`,
$$\frac{a_{p,p}\det B_{p+1}}{\det B_p} + \frac{b_{p,p}\det A_{p+1}}{\det A_p} \le
  \frac{\det(A_{p+1} \circ B_{p+1})}{\det(A_p \circ B_p)} +
  \frac{\det(A_{p+1} B_{p+1})}{\det(A_p B_p)}.$$ -/
theorem scalar_hadamard_det_ratio_ineq {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (p : ℕ) (hp : p + 1 ≤ n) :
    A ⟨p, hp⟩ ⟨p, hp⟩ * (leadingSubmatrix B (p + 1) hp).det /
        (leadingSubmatrix B p (Nat.le_of_succ_le hp)).det +
      B ⟨p, hp⟩ ⟨p, hp⟩ * (leadingSubmatrix A (p + 1) hp).det /
        (leadingSubmatrix A p (Nat.le_of_succ_le hp)).det ≤
      (leadingSubmatrix (A ⊙ B) (p + 1) hp).det /
        (leadingSubmatrix (A ⊙ B) p (Nat.le_of_succ_le hp)).det +
      (leadingSubmatrix A (p + 1) hp * leadingSubmatrix B (p + 1) hp).det /
        (leadingSubmatrix A p (Nat.le_of_succ_le hp) *
          leadingSubmatrix B p (Nat.le_of_succ_le hp)).det := by
  have hp0 : p ≤ n := Nat.le_of_succ_le hp
  have hAp : (leadingSubmatrix A p hp0).PosDef := posDef_leadingSubmatrix hA p hp0
  have hBp : (leadingSubmatrix B p hp0).PosDef := posDef_leadingSubmatrix hB p hp0
  have hAB : (A ⊙ B).PosDef := hA.hadamard hB
  have hABp : (leadingSubmatrix (A ⊙ B) p hp0).PosDef := posDef_leadingSubmatrix hAB p hp0
  set α : Matrix (Fin p) (Fin 1) 𝕜 := leadingOffDiag A p hp
  set β : Matrix (Fin p) (Fin 1) 𝕜 := leadingOffDiag B p hp
  set qA : Matrix (Fin 1) (Fin 1) 𝕜 := quadOverLin α (leadingSubmatrix A p hp0)
  set qB : Matrix (Fin 1) (Fin 1) 𝕜 := quadOverLin β (leadingSubmatrix B p hp0)
  set qAB : Matrix (Fin 1) (Fin 1) 𝕜 :=
    quadOverLin (leadingOffDiag (A ⊙ B) p hp) (leadingSubmatrix (A ⊙ B) p hp0)
  have hAhat : (fromBlocks (leadingSubmatrix A p hp0) α αᴴ qA).PosSemidef :=
    (hAp.posSemidef_fromBlocks_iff_quadOverLin_le α qA).mpr le_rfl
  have hBhat : (fromBlocks (leadingSubmatrix B p hp0) β βᴴ qB).PosSemidef :=
    (hBp.posSemidef_fromBlocks_iff_quadOverLin_le β qB).mpr le_rfl
  have hABhat :
      (fromBlocks (leadingSubmatrix (A ⊙ B) p hp0) (leadingOffDiag (A ⊙ B) p hp)
        (leadingOffDiag (A ⊙ B) p hp)ᴴ (qA ⊙ qB)).PosSemidef := by
    have hEq :
        fromBlocks (leadingSubmatrix A p hp0) α αᴴ qA ⊙
            fromBlocks (leadingSubmatrix B p hp0) β βᴴ qB =
          fromBlocks (leadingSubmatrix (A ⊙ B) p hp0) (leadingOffDiag (A ⊙ B) p hp)
            (leadingOffDiag (A ⊙ B) p hp)ᴴ (qA ⊙ qB) := by
      rw [fromBlocks_hadamard, leadingSubmatrix_hadamard, leadingOffDiag_hadamard,
        conjTranspose_hadamard, hadamard_comm (leadingOffDiag B p hp)ᴴ (leadingOffDiag A p hp)ᴴ]
    exact hEq ▸ hAhat.hadamard hBhat
  have hle : qAB ≤ qA ⊙ qB :=
    (hABp.posSemidef_fromBlocks_iff_quadOverLin_le (leadingOffDiag (A ⊙ B) p hp) (qA ⊙ qB)).mp
      hABhat
  have hle0 : qAB 0 0 ≤ qA 0 0 * qB 0 0 := by
    have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := (0 : Fin 1))
    simpa [Matrix.sub_apply, hadamard_apply, sub_nonneg] using hdiag
  have hrA := det_leadingSubmatrix_div_eq_sub_quadOverLin hA p hp
  have hrB := det_leadingSubmatrix_div_eq_sub_quadOverLin hB p hp
  have hrAB := det_leadingSubmatrix_div_eq_sub_quadOverLin hAB p hp
  set rA : 𝕜 := (leadingSubmatrix A (p + 1) hp).det / (leadingSubmatrix A p hp0).det
  set rB : 𝕜 := (leadingSubmatrix B (p + 1) hp).det / (leadingSubmatrix B p hp0).det
  set rAB : 𝕜 := (leadingSubmatrix (A ⊙ B) (p + 1) hp).det / (leadingSubmatrix (A ⊙ B) p hp0).det
  have hqA_eq : qA 0 0 = A ⟨p, hp⟩ ⟨p, hp⟩ - rA := by
    change quadOverLin α (leadingSubmatrix A p hp0) 0 0 = A ⟨p, hp⟩ ⟨p, hp⟩ - rA
    rw [hrA, sub_sub_cancel]
  have hqB_eq : qB 0 0 = B ⟨p, hp⟩ ⟨p, hp⟩ - rB := by
    change quadOverLin β (leadingSubmatrix B p hp0) 0 0 = B ⟨p, hp⟩ ⟨p, hp⟩ - rB
    rw [hrB, sub_sub_cancel]
  have hqAB_eq : qAB 0 0 = A ⟨p, hp⟩ ⟨p, hp⟩ * B ⟨p, hp⟩ ⟨p, hp⟩ - rAB := by
    change quadOverLin (leadingOffDiag (A ⊙ B) p hp) (leadingSubmatrix (A ⊙ B) p hp0) 0 0 = _
    rw [hrAB, hadamard_apply, sub_sub_cancel]
  rw [hqA_eq, hqB_eq, hqAB_eq] at hle0
  have hdet_mul_ratio :
      (leadingSubmatrix A (p + 1) hp * leadingSubmatrix B (p + 1) hp).det /
          (leadingSubmatrix A p hp0 * leadingSubmatrix B p hp0).det =
        rA * rB := by
    rw [det_mul, det_mul, mul_div_mul_comm]
  rw [hdet_mul_ratio, mul_div_assoc, mul_div_assoc]
  have hsub : 0 ≤ (rAB + rA * rB) - (A ⟨p, hp⟩ ⟨p, hp⟩ * rB + B ⟨p, hp⟩ ⟨p, hp⟩ * rA) := by
    have hid :
        (rAB + rA * rB) - (A ⟨p, hp⟩ ⟨p, hp⟩ * rB + B ⟨p, hp⟩ ⟨p, hp⟩ * rA) =
          (A ⟨p, hp⟩ ⟨p, hp⟩ - rA) * (B ⟨p, hp⟩ ⟨p, hp⟩ - rB) -
            (A ⟨p, hp⟩ ⟨p, hp⟩ * B ⟨p, hp⟩ ⟨p, hp⟩ - rAB) := by ring
    rw [hid]
    exact sub_nonneg.mpr hle0
  exact sub_nonneg.mp hsub

/-! ### 2. Lemma 2.2 (Lin's Four-Matrix Inequality) and Corollary 2.3 -/

/-- **Lin's four-matrix determinant inequality**: if `Y` is positive semidefinite with `Y ≤ W`,
`Y ≤ Z`, and `W + Z ≤ X + Y` in the Loewner order, then `W.det + Z.det ≤ X.det + Y.det`. -/
theorem lin_det_add_ineq {m : Type*} [Fintype m] [DecidableEq m]
    {X Y W Z : Matrix m m 𝕜} (hY : Y.PosSemidef)
    (hYW : Y ≤ W) (hYZ : Y ≤ Z) (hsum : W + Z ≤ X + Y) :
    W.det + Z.det ≤ X.det + Y.det :=
  hY.det_add_det_le_det_add_det hYW hYZ hsum

/-- **Nonnegative real finite-product supermodularity** over `Fin n`: if `0 ≤ y i`, `y i ≤ w i`,
`y i ≤ z i`, and `w i + z i ≤ x i + y i` for every `i : Fin n`, then
`(∏ i, w i) + (∏ i, z i) ≤ (∏ i, x i) + (∏ i, y i)`. -/
theorem prod_add_prod_le_of_box {n : ℕ} {x y w z : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hyw : ∀ i, y i ≤ w i) (hyz : ∀ i, y i ≤ z i)
    (hsum : ∀ i, w i + z i ≤ x i + y i) :
    (∏ i : Fin n, w i) + (∏ i : Fin n, z i) ≤ (∏ i : Fin n, x i) + (∏ i : Fin n, y i) :=
  prod_add_prod_le_prod_add_prod (fun i _ ↦ hy i) (fun i _ ↦ hyw i) (fun i _ ↦ hyz i)
    (fun i _ ↦ hsum i)

/-! ### 3. Eqs. `\eqref{eq6}`–`\eqref{eq8}` and Proposition 2.4 -/

/-- Loewner sum inequality for leading block Schur complements under the Hadamard product:
for positive definite `A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` and `μ + 1 ≤ n`,
$$A_{\mu\mu} \circ (\mathbf{B}_{\mu+1}/\mathbf{B}_\mu) +
  B_{\mu\mu} \circ (\mathbf{A}_{\mu+1}/\mathbf{A}_\mu) \le
  (\mathbf{A}_{\mu+1} \circ \mathbf{B}_{\mu+1})/(\mathbf{A}_\mu \circ \mathbf{B}_\mu) +
  (\mathbf{A}_{\mu+1}/\mathbf{A}_\mu) \circ (\mathbf{B}_{\mu+1}/\mathbf{B}_\mu).$$ -/
theorem leadingBlockSchur_hadamard_loewner_sum {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ +
      block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ ≤
    leadingBlockSchur (A ⊙ B) μ hμ +
      leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ := by
  have hμ0 : μ ≤ n := Nat.le_of_succ_le hμ
  have hAμ : (leadingBlockSubmatrix A μ hμ0).PosDef := posDef_leadingBlockSubmatrix hA μ hμ0
  have hBμ : (leadingBlockSubmatrix B μ hμ0).PosDef := posDef_leadingBlockSubmatrix hB μ hμ0
  have hAB : (A ⊙ B).PosDef := hA.hadamard hB
  have hABμ : (leadingBlockSubmatrix (A ⊙ B) μ hμ0).PosDef := posDef_leadingBlockSubmatrix hAB μ hμ0
  set X : Matrix (Fin μ × Fin k) (Fin k) 𝕜 := leadingBlockOffDiag A μ hμ
  set Y : Matrix (Fin μ × Fin k) (Fin k) 𝕜 := leadingBlockOffDiag B μ hμ
  set qA : Matrix (Fin k) (Fin k) 𝕜 := quadOverLin X (leadingBlockSubmatrix A μ hμ0)
  set qB : Matrix (Fin k) (Fin k) 𝕜 := quadOverLin Y (leadingBlockSubmatrix B μ hμ0)
  set qAB : Matrix (Fin k) (Fin k) 𝕜 :=
    quadOverLin (leadingBlockOffDiag (A ⊙ B) μ hμ) (leadingBlockSubmatrix (A ⊙ B) μ hμ0)
  have hAhat : (fromBlocks (leadingBlockSubmatrix A μ hμ0) X Xᴴ qA).PosSemidef :=
    (hAμ.posSemidef_fromBlocks_iff_quadOverLin_le X qA).mpr le_rfl
  have hBhat : (fromBlocks (leadingBlockSubmatrix B μ hμ0) Y Yᴴ qB).PosSemidef :=
    (hBμ.posSemidef_fromBlocks_iff_quadOverLin_le Y qB).mpr le_rfl
  have hABhat :
      (fromBlocks (leadingBlockSubmatrix (A ⊙ B) μ hμ0) (leadingBlockOffDiag (A ⊙ B) μ hμ)
        (leadingBlockOffDiag (A ⊙ B) μ hμ)ᴴ (qA ⊙ qB)).PosSemidef := by
    have hEq :
        fromBlocks (leadingBlockSubmatrix A μ hμ0) X Xᴴ qA ⊙
            fromBlocks (leadingBlockSubmatrix B μ hμ0) Y Yᴴ qB =
          fromBlocks (leadingBlockSubmatrix (A ⊙ B) μ hμ0) (leadingBlockOffDiag (A ⊙ B) μ hμ)
            (leadingBlockOffDiag (A ⊙ B) μ hμ)ᴴ (qA ⊙ qB) := by
      rw [fromBlocks_hadamard, leadingBlockSubmatrix_hadamard, leadingBlockOffDiag_hadamard,
        conjTranspose_hadamard,
        hadamard_comm (leadingBlockOffDiag B μ hμ)ᴴ (leadingBlockOffDiag A μ hμ)ᴴ]
    exact hEq ▸ hAhat.hadamard hBhat
  have hq : qAB ≤ qA ⊙ qB :=
    (hABμ.posSemidef_fromBlocks_iff_quadOverLin_le (leadingBlockOffDiag (A ⊙ B) μ hμ)
       (qA ⊙ qB)).mp hABhat
  have hqA_eq : qA = block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur A μ hμ := by
    change quadOverLin X (leadingBlockSubmatrix A μ hμ0) = _
    rw [leadingBlockSchur_def, quadOverLin_def, sub_sub_cancel]
  have hqB_eq : qB = block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur B μ hμ := by
    change quadOverLin Y (leadingBlockSubmatrix B μ hμ0) = _
    rw [leadingBlockSchur_def, quadOverLin_def, sub_sub_cancel]
  have hqAB_eq :
      qAB = block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur (A ⊙ B) μ hμ := by
    change quadOverLin (leadingBlockOffDiag (A ⊙ B) μ hμ)
      (leadingBlockSubmatrix (A ⊙ B) μ hμ0) = _
    rw [leadingBlockSchur_def, quadOverLin_def, block_hadamard, sub_sub_cancel]
  rw [hqA_eq, hqB_eq, hqAB_eq] at hq
  rw [Matrix.le_iff] at hq ⊢
  have hid :
      (leadingBlockSchur (A ⊙ B) μ hμ +
          leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ) -
        (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ +
          block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ) =
        (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur A μ hμ) ⊙
            (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur B μ hμ) -
          (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ -
            leadingBlockSchur (A ⊙ B) μ hμ) := by
    rw [sub_hadamard, hadamard_sub, hadamard_sub, hadamard_comm (leadingBlockSchur A μ hμ)
      (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩)]
    abel
  rwa [hid]

/-- Left Loewner sandwich for leading block Schur complements under the Hadamard product:
for positive definite `A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` and `μ + 1 ≤ n`,
$$(\mathbf{A}_{\mu+1}/\mathbf{A}_\mu) \circ (\mathbf{B}_{\mu+1}/\mathbf{B}_\mu) \le
  A_{\mu\mu} \circ (\mathbf{B}_{\mu+1}/\mathbf{B}_\mu) \le
  (\mathbf{A}_{\mu+1} \circ \mathbf{B}_{\mu+1})/(\mathbf{A}_\mu \circ \mathbf{B}_\mu).$$ -/
theorem leadingBlockSchur_hadamard_loewner_sandwich_left {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ ≤
      block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ ∧
    block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ ≤
      leadingBlockSchur (A ⊙ B) μ hμ := by
  have hSA : 0 ≤ leadingBlockSchur A μ hμ := (posDef_leadingBlockSchur hA μ hμ).posSemidef.nonneg
  have hSB : 0 ≤ leadingBlockSchur B μ hμ := (posDef_leadingBlockSchur hB μ hμ).posSemidef.nonneg
  have hleA : leadingBlockSchur A μ hμ ≤ block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ :=
    leadingBlockSchur_le_block hA μ hμ
  have hleB : leadingBlockSchur B μ hμ ≤ block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ :=
    leadingBlockSchur_le_block hB μ hμ
  have hleft :
      leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ ≤
        block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ :=
    hadamard_mono_of_nonneg hSA hleA hSB le_rfl
  have hdiffB :
      0 ≤ block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ -
        leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ := by
    rw [hadamard_comm (leadingBlockSchur A μ hμ) (leadingBlockSchur B μ hμ), ← sub_hadamard]
    exact hadamard_nonneg (sub_nonneg.mpr hleB) hSA
  have hsum := leadingBlockSchur_hadamard_loewner_sum hA hB μ hμ
  have hright :
      block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ ≤
        leadingBlockSchur (A ⊙ B) μ hμ := by
    have hstep := sub_le_sub_right hsum (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ +
      leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ)
    have h1 :
        block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ -
            leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ ≤
          leadingBlockSchur (A ⊙ B) μ hμ -
            block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ := by
      have hl :
          block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ +
              block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ -
            (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ +
              leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ) =
            block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ -
              leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ := by abel
      have hr :
          leadingBlockSchur (A ⊙ B) μ hμ +
              leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ -
            (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ +
              leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ) =
            leadingBlockSchur (A ⊙ B) μ hμ -
              block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ := by abel
      rwa [hl, hr] at hstep
    exact sub_nonneg.mp (hdiffB.trans h1)
  exact ⟨hleft, hright⟩

/-- Right Loewner sandwich for leading block Schur complements under the Hadamard product:
for positive definite `A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` and `μ + 1 ≤ n`,
$$(\mathbf{A}_{\mu+1}/\mathbf{A}_\mu) \circ (\mathbf{B}_{\mu+1}/\mathbf{B}_\mu) \le
  B_{\mu\mu} \circ (\mathbf{A}_{\mu+1}/\mathbf{A}_\mu) \le
  (\mathbf{A}_{\mu+1} \circ \mathbf{B}_{\mu+1})/(\mathbf{A}_\mu \circ \mathbf{B}_\mu).$$ -/
theorem leadingBlockSchur_hadamard_loewner_sandwich_right {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ ≤
      block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ ∧
    block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ ≤
      leadingBlockSchur (A ⊙ B) μ hμ := by
  have h := leadingBlockSchur_hadamard_loewner_sandwich_left hB hA μ hμ
  rwa [hadamard_comm (leadingBlockSchur B μ hμ) (leadingBlockSchur A μ hμ),
    hadamard_comm B A] at h

/-- Block Schur complement Hadamard determinant inequality: for positive definite block matrices
`A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` and `μ + 1 ≤ n`,
$$\det(A_{\mu\mu} \circ (\mathbf{B}_{\mu+1}/\mathbf{B}_\mu)) +
  \det(B_{\mu\mu} \circ (\mathbf{A}_{\mu+1}/\mathbf{A}_\mu)) \le
  \det((\mathbf{A}_{\mu+1} \circ \mathbf{B}_{\mu+1})/(\mathbf{A}_\mu \circ \mathbf{B}_\mu)) +
  \det((\mathbf{A}_{\mu+1}/\mathbf{A}_\mu) \circ (\mathbf{B}_{\mu+1}/\mathbf{B}_\mu)).$$ -/
theorem block_schur_hadamard_det_ineq {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur B μ hμ).det +
      (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⊙ leadingBlockSchur A μ hμ).det ≤
    (leadingBlockSchur (A ⊙ B) μ hμ).det +
      (leadingBlockSchur A μ hμ ⊙ leadingBlockSchur B μ hμ).det := by
  have hSA : (leadingBlockSchur A μ hμ).PosSemidef :=
    (posDef_leadingBlockSchur hA μ hμ).posSemidef
  have hSB : (leadingBlockSchur B μ hμ).PosSemidef :=
    (posDef_leadingBlockSchur hB μ hμ).posSemidef
  have h7 := leadingBlockSchur_hadamard_loewner_sandwich_left hA hB μ hμ
  have h8 := leadingBlockSchur_hadamard_loewner_sandwich_right hA hB μ hμ
  have h6 := leadingBlockSchur_hadamard_loewner_sum hA hB μ hμ
  exact lin_det_add_ineq (hSA.hadamard hSB) h7.1 h8.1 h6

/-! ### 4. Fischer's Inequality -/

/-- **Fischer's inequality** coupled with Hadamard's diagonal product bound: for a positive
semidefinite block matrix `M : Matrix (m ⊕ n) (m ⊕ n) 𝕜`,
$$\det M \le \det M_{11}\,\det M_{22} \le \prod_{i \in m \oplus n} M_{ii}.$$ -/
theorem fischer_block_ineq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hM : M.PosSemidef) :
    M.det ≤ M.toBlocks₁₁.det * M.toBlocks₂₂.det ∧
      M.toBlocks₁₁.det * M.toBlocks₂₂.det ≤ ∏ i : m ⊕ n, M i i := by
  refine ⟨hM.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂, ?_⟩
  have hM11 : M.toBlocks₁₁.PosSemidef := hM.submatrix Sum.inl
  have hM22 : M.toBlocks₂₂.PosSemidef := hM.submatrix Sum.inr
  have h1 : M.toBlocks₁₁.det ≤ ∏ i : m, M.toBlocks₁₁ i i := hM11.det_le_prod_diag
  have h2 : M.toBlocks₂₂.det ≤ ∏ j : n, M.toBlocks₂₂ j j := hM22.det_le_prod_diag
  have hprod :
      (∏ i : m, M.toBlocks₁₁ i i) * (∏ j : n, M.toBlocks₂₂ j j) = ∏ i : m ⊕ n, M i i := by
    rw [Fintype.prod_sum_type]; rfl
  rw [← hprod]
  exact mul_le_mul h1 h2 hM22.det_nonneg
    (Finset.prod_nonneg fun i _ ↦ hM11.diag_nonneg)

/-! ### 5. Lemma 2.6: Block Leading-Minor Hadamard Ratio Inequality -/

private lemma scalar_hadamard_det_ratio_sandwich_left {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (p : ℕ) (hp : p + 1 ≤ n) :
    (leadingSubmatrix A (p + 1) hp * leadingSubmatrix B (p + 1) hp).det /
        (leadingSubmatrix A p (Nat.le_of_succ_le hp) *
          leadingSubmatrix B p (Nat.le_of_succ_le hp)).det ≤
      A ⟨p, hp⟩ ⟨p, hp⟩ * (leadingSubmatrix B (p + 1) hp).det /
        (leadingSubmatrix B p (Nat.le_of_succ_le hp)).det ∧
    A ⟨p, hp⟩ ⟨p, hp⟩ * (leadingSubmatrix B (p + 1) hp).det /
        (leadingSubmatrix B p (Nat.le_of_succ_le hp)).det ≤
      (leadingSubmatrix (A ⊙ B) (p + 1) hp).det /
        (leadingSubmatrix (A ⊙ B) p (Nat.le_of_succ_le hp)).det := by
  have hp0 : p ≤ n := Nat.le_of_succ_le hp
  have hAB : (A ⊙ B).PosDef := hA.hadamard hB
  have hAp : (leadingSubmatrix A p hp0).PosDef := posDef_leadingSubmatrix hA p hp0
  have hBp : (leadingSubmatrix B p hp0).PosDef := posDef_leadingSubmatrix hB p hp0
  set rA : 𝕜 := (leadingSubmatrix A (p + 1) hp).det / (leadingSubmatrix A p hp0).det
  set rB : 𝕜 := (leadingSubmatrix B (p + 1) hp).det / (leadingSubmatrix B p hp0).det
  set rAB : 𝕜 := (leadingSubmatrix (A ⊙ B) (p + 1) hp).det / (leadingSubmatrix (A ⊙ B) p hp0).det
  have hrA_pos : 0 < rA :=
    div_pos (leadingSubmatrix_det_pos hA (p + 1) hp) (leadingSubmatrix_det_pos hA p hp0)
  have hrB_pos : 0 < rB :=
    div_pos (leadingSubmatrix_det_pos hB (p + 1) hp) (leadingSubmatrix_det_pos hB p hp0)
  have hrA_le : rA ≤ A ⟨p, hp⟩ ⟨p, hp⟩ := by
    change (leadingSubmatrix A (p + 1) hp).det / (leadingSubmatrix A p hp0).det ≤ _
    rw [det_leadingSubmatrix_div_eq_sub_quadOverLin hA p hp, sub_le_self_iff]
    exact (posSemidef_quadOverLin (leadingOffDiag A p hp) hAp.posSemidef).diag_nonneg
  have hrB_le : rB ≤ B ⟨p, hp⟩ ⟨p, hp⟩ := by
    change (leadingSubmatrix B (p + 1) hp).det / (leadingSubmatrix B p hp0).det ≤ _
    rw [det_leadingSubmatrix_div_eq_sub_quadOverLin hB p hp, sub_le_self_iff]
    exact (posSemidef_quadOverLin (leadingOffDiag B p hp) hBp.posSemidef).diag_nonneg
  have hdet_mul_ratio :
      (leadingSubmatrix A (p + 1) hp * leadingSubmatrix B (p + 1) hp).det /
          (leadingSubmatrix A p hp0 * leadingSubmatrix B p hp0).det = rA * rB := by
    rw [det_mul, det_mul, mul_div_mul_comm]
  rw [hdet_mul_ratio, mul_div_assoc]
  refine ⟨mul_le_mul_of_nonneg_right hrA_le hrB_pos.le, ?_⟩
  have hsum := scalar_hadamard_det_ratio_ineq hA hB p hp
  rw [hdet_mul_ratio, mul_div_assoc, mul_div_assoc] at hsum
  have hdiffB : 0 ≤ B ⟨p, hp⟩ ⟨p, hp⟩ * rA - rA * rB := by
    have : B ⟨p, hp⟩ ⟨p, hp⟩ * rA - rA * rB = (B ⟨p, hp⟩ ⟨p, hp⟩ - rB) * rA := by ring
    rw [this]
    exact mul_nonneg (sub_nonneg.mpr hrB_le) hrA_pos.le
  have hsub :
      B ⟨p, hp⟩ ⟨p, hp⟩ * rA - rA * rB ≤ rAB - A ⟨p, hp⟩ ⟨p, hp⟩ * rB := by
    have hstep := sub_le_sub_right hsum (A ⟨p, hp⟩ ⟨p, hp⟩ * rB + rA * rB)
    have hl :
        A ⟨p, hp⟩ ⟨p, hp⟩ * rB + B ⟨p, hp⟩ ⟨p, hp⟩ * rA -
          (A ⟨p, hp⟩ ⟨p, hp⟩ * rB + rA * rB) = B ⟨p, hp⟩ ⟨p, hp⟩ * rA - rA * rB := by ring
    have hr :
        rAB + rA * rB - (A ⟨p, hp⟩ ⟨p, hp⟩ * rB + rA * rB) =
          rAB - A ⟨p, hp⟩ ⟨p, hp⟩ * rB := by ring
    rwa [hl, hr] at hstep
  exact sub_nonneg.mp (hdiffB.trans hsub)

private lemma scalar_hadamard_det_ratio_sandwich_right {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (p : ℕ) (hp : p + 1 ≤ n) :
    (leadingSubmatrix A (p + 1) hp * leadingSubmatrix B (p + 1) hp).det /
        (leadingSubmatrix A p (Nat.le_of_succ_le hp) *
          leadingSubmatrix B p (Nat.le_of_succ_le hp)).det ≤
      B ⟨p, hp⟩ ⟨p, hp⟩ * (leadingSubmatrix A (p + 1) hp).det /
        (leadingSubmatrix A p (Nat.le_of_succ_le hp)).det ∧
    B ⟨p, hp⟩ ⟨p, hp⟩ * (leadingSubmatrix A (p + 1) hp).det /
        (leadingSubmatrix A p (Nat.le_of_succ_le hp)).det ≤
      (leadingSubmatrix (A ⊙ B) (p + 1) hp).det /
        (leadingSubmatrix (A ⊙ B) p (Nat.le_of_succ_le hp)).det := by
  have h := scalar_hadamard_det_ratio_sandwich_left hB hA p hp
  have hmul_comm1 :
      (leadingSubmatrix B (p + 1) hp * leadingSubmatrix A (p + 1) hp).det =
        (leadingSubmatrix A (p + 1) hp * leadingSubmatrix B (p + 1) hp).det := by
    rw [det_mul, det_mul, mul_comm]
  have hmul_comm0 :
      (leadingSubmatrix B p (Nat.le_of_succ_le hp) *
          leadingSubmatrix A p (Nat.le_of_succ_le hp)).det =
        (leadingSubmatrix A p (Nat.le_of_succ_le hp) *
          leadingSubmatrix B p (Nat.le_of_succ_le hp)).det := by
    rw [det_mul, det_mul, mul_comm]
  rwa [hmul_comm1, hmul_comm0, hadamard_comm B A] at h

private lemma prod_ratio_telescope {R : Type*} [Field R] (f : ℕ → R) (m k : ℕ)
    (hf : ∀ j ≤ k, f (m + j) ≠ 0) :
    (∏ i : Fin k, f (m + i.1 + 1) / f (m + i.1)) = f (m + k) / f m := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, add_zero]
    exact (div_self (by simpa using hf 0 le_rfl)).symm
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun j hj ↦ hf j (Nat.le_succ_of_le hj))]
    have hfk : f (m + k) ≠ 0 := hf k (Nat.le_succ k)
    rw [div_mul_div_comm, mul_comm (f (m + k)), mul_div_mul_right _ _ hfk, add_assoc]

private lemma ofReal_re_eq_self_of_nonneg {x : 𝕜} (hx : 0 ≤ x) :
    ((RCLike.re x : ℝ) : 𝕜) = x :=
  RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp hx).2)

private lemma prod_leadingSubmatrix_ratio_flatten {n k : ℕ}
    {M : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hM : M.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n)
    (hbound : ∀ i : Fin k, μ * k + i.1 + 1 ≤ n * k) :
    (∏ i : Fin k,
      (leadingSubmatrix (flattenBlock M) (μ * k + i.1 + 1) (hbound i)).det /
        (leadingSubmatrix (flattenBlock M) (μ * k + i.1)
          (Nat.le_of_succ_le (hbound i))).det) =
      (leadingBlockSubmatrix M (μ + 1) hμ).det /
        (leadingBlockSubmatrix M μ (Nat.le_of_succ_le hμ)).det := by
  have hμ0 : μ ≤ n := Nat.le_of_succ_le hμ
  have hMf : (flattenBlock M).PosDef := posDef_flattenBlock hM
  let dM (j : ℕ) : 𝕜 :=
    if hj : j ≤ n * k then (leadingSubmatrix (flattenBlock M) j hj).det else 1
  have hdM_eq {j : ℕ} (hj : j ≤ n * k) :
      dM j = (leadingSubmatrix (flattenBlock M) j hj).det := by simp [dM, hj]
  have hdM_ne : ∀ j ≤ k, dM (μ * k + j) ≠ 0 := fun j hj ↦ by
    have hle : μ * k + j ≤ n * k := by
      calc μ * k + j ≤ μ * k + k := Nat.add_le_add_left hj _
        _ = (μ + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k hμ
    rw [hdM_eq hle]
    exact (leadingSubmatrix_det_pos hMf _ hle).ne'
  have h1 :
      (∏ i : Fin k,
        (leadingSubmatrix (flattenBlock M) (μ * k + i.1 + 1) (hbound i)).det /
          (leadingSubmatrix (flattenBlock M) (μ * k + i.1)
            (Nat.le_of_succ_le (hbound i))).det) =
        ∏ i : Fin k, dM (μ * k + i.1 + 1) / dM (μ * k + i.1) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [hdM_eq (hbound i), hdM_eq (Nat.le_of_succ_le (hbound i))]
  have hmul_eq : μ * k + k = (μ + 1) * k := by ring
  rw [h1, prod_ratio_telescope dM (μ * k) k hdM_ne, hdM_eq (Nat.mul_le_mul_right k hμ0)]
  rw [hmul_eq, hdM_eq (Nat.mul_le_mul_right k hμ),
    det_leadingSubmatrix_flattenBlock_mul M (μ + 1) hμ,
    det_leadingSubmatrix_flattenBlock_mul M μ hμ0]

private lemma prod_diag_mul_leadingSubmatrix_ratio_flatten {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hB : B.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n)
    (hbound : ∀ i : Fin k, μ * k + i.1 + 1 ≤ n * k) :
    (∏ i : Fin k,
      flattenBlock A ⟨μ * k + i.1, hbound i⟩ ⟨μ * k + i.1, hbound i⟩ *
        (leadingSubmatrix (flattenBlock B) (μ * k + i.1 + 1) (hbound i)).det /
        (leadingSubmatrix (flattenBlock B) (μ * k + i.1)
          (Nat.le_of_succ_le (hbound i))).det) =
      (∏ i : Fin k, block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ i i) *
        ((leadingBlockSubmatrix B (μ + 1) hμ).det /
          (leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ)).det) := by
  have hsplit :
      (∏ i : Fin k,
        flattenBlock A ⟨μ * k + i.1, hbound i⟩ ⟨μ * k + i.1, hbound i⟩ *
          (leadingSubmatrix (flattenBlock B) (μ * k + i.1 + 1) (hbound i)).det /
          (leadingSubmatrix (flattenBlock B) (μ * k + i.1)
            (Nat.le_of_succ_le (hbound i))).det) =
        (∏ i : Fin k, flattenBlock A ⟨μ * k + i.1, hbound i⟩ ⟨μ * k + i.1, hbound i⟩) *
        (∏ i : Fin k,
          (leadingSubmatrix (flattenBlock B) (μ * k + i.1 + 1) (hbound i)).det /
            (leadingSubmatrix (flattenBlock B) (μ * k + i.1)
              (Nat.le_of_succ_le (hbound i))).det) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  rw [hsplit, prod_diag_flattenBlock_block A μ hμ,
    prod_leadingSubmatrix_ratio_flatten hB μ hμ hbound]

private lemma prod_leadingSubmatrix_mul_ratio_flatten {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (μ : ℕ) (hμ : μ + 1 ≤ n) (hbound : ∀ i : Fin k, μ * k + i.1 + 1 ≤ n * k) :
    (∏ i : Fin k,
      (leadingSubmatrix (flattenBlock A) (μ * k + i.1 + 1) (hbound i) *
          leadingSubmatrix (flattenBlock B) (μ * k + i.1 + 1) (hbound i)).det /
        (leadingSubmatrix (flattenBlock A) (μ * k + i.1) (Nat.le_of_succ_le (hbound i)) *
          leadingSubmatrix (flattenBlock B) (μ * k + i.1)
            (Nat.le_of_succ_le (hbound i))).det) =
      (leadingBlockSubmatrix A (μ + 1) hμ * leadingBlockSubmatrix B (μ + 1) hμ).det /
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ) *
          leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ)).det := by
  have hsplit :
      (∏ i : Fin k,
        (leadingSubmatrix (flattenBlock A) (μ * k + i.1 + 1) (hbound i) *
            leadingSubmatrix (flattenBlock B) (μ * k + i.1 + 1) (hbound i)).det /
          (leadingSubmatrix (flattenBlock A) (μ * k + i.1) (Nat.le_of_succ_le (hbound i)) *
            leadingSubmatrix (flattenBlock B) (μ * k + i.1)
              (Nat.le_of_succ_le (hbound i))).det) =
        (∏ i : Fin k,
          (leadingSubmatrix (flattenBlock A) (μ * k + i.1 + 1) (hbound i)).det /
            (leadingSubmatrix (flattenBlock A) (μ * k + i.1)
              (Nat.le_of_succ_le (hbound i))).det) *
        (∏ i : Fin k,
          (leadingSubmatrix (flattenBlock B) (μ * k + i.1 + 1) (hbound i)).det /
            (leadingSubmatrix (flattenBlock B) (μ * k + i.1)
              (Nat.le_of_succ_le (hbound i))).det) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [det_mul, det_mul, mul_div_mul_comm]
  rw [hsplit, prod_leadingSubmatrix_ratio_flatten hA μ hμ hbound,
    prod_leadingSubmatrix_ratio_flatten hB μ hμ hbound, det_mul, det_mul, mul_div_mul_comm]

/-- Block leading-minor Hadamard ratio inequality: for positive definite block matrices
`A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` and `μ + 1 ≤ n`,
$$\frac{\det A_{\mu\mu}\det \mathbf{B}_{\mu+1}}{\det \mathbf{B}_\mu} +
  \frac{\det B_{\mu\mu}\det \mathbf{A}_{\mu+1}}{\det \mathbf{A}_\mu} \le
  \frac{\det(\mathbf{A}_{\mu+1} \circ \mathbf{B}_{\mu+1})}{
    \det(\mathbf{A}_\mu \circ \mathbf{B}_\mu)} +
  \frac{\det(\mathbf{A}_{\mu+1} \mathbf{B}_{\mu+1})}{\det(\mathbf{A}_\mu \mathbf{B}_\mu)}.$$ -/
theorem block_hadamard_det_ratio_ineq {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩).det * (leadingBlockSubmatrix B (μ + 1) hμ).det /
        (leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ)).det +
      (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩).det * (leadingBlockSubmatrix A (μ + 1) hμ).det /
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det ≤
      (leadingBlockSubmatrix (A ⊙ B) (μ + 1) hμ).det /
        (leadingBlockSubmatrix (A ⊙ B) μ (Nat.le_of_succ_le hμ)).det +
      (leadingBlockSubmatrix A (μ + 1) hμ * leadingBlockSubmatrix B (μ + 1) hμ).det /
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ) *
          leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ)).det := by
  have hμ0 : μ ≤ n := Nat.le_of_succ_le hμ
  set Af : Matrix (Fin (n * k)) (Fin (n * k)) 𝕜 := flattenBlock A
  set Bf : Matrix (Fin (n * k)) (Fin (n * k)) 𝕜 := flattenBlock B
  have hAf : Af.PosDef := posDef_flattenBlock hA
  have hBf : Bf.PosDef := posDef_flattenBlock hB
  have hbound : ∀ i : Fin k, μ * k + i.1 + 1 ≤ n * k := fun i ↦ by
    have h1 : μ * k + i.1 + 1 ≤ μ * k + k := by omega
    have h2 : μ * k + k = (μ + 1) * k := by ring
    exact h1.trans (h2 ▸ Nat.mul_le_mul_right k hμ)
  let xK : Fin k → 𝕜 := fun i ↦
    (leadingSubmatrix (Af ⊙ Bf) (μ * k + i.1 + 1) (hbound i)).det /
      (leadingSubmatrix (Af ⊙ Bf) (μ * k + i.1) (Nat.le_of_succ_le (hbound i))).det
  let yK : Fin k → 𝕜 := fun i ↦
    (leadingSubmatrix Af (μ * k + i.1 + 1) (hbound i) *
        leadingSubmatrix Bf (μ * k + i.1 + 1) (hbound i)).det /
      (leadingSubmatrix Af (μ * k + i.1) (Nat.le_of_succ_le (hbound i)) *
        leadingSubmatrix Bf (μ * k + i.1) (Nat.le_of_succ_le (hbound i))).det
  let wK : Fin k → 𝕜 := fun i ↦
    Af ⟨μ * k + i.1, hbound i⟩ ⟨μ * k + i.1, hbound i⟩ *
      (leadingSubmatrix Bf (μ * k + i.1 + 1) (hbound i)).det /
      (leadingSubmatrix Bf (μ * k + i.1) (Nat.le_of_succ_le (hbound i))).det
  let zK : Fin k → 𝕜 := fun i ↦
    Bf ⟨μ * k + i.1, hbound i⟩ ⟨μ * k + i.1, hbound i⟩ *
      (leadingSubmatrix Af (μ * k + i.1 + 1) (hbound i)).det /
      (leadingSubmatrix Af (μ * k + i.1) (Nat.le_of_succ_le (hbound i))).det
  have hyK_pos : ∀ i : Fin k, 0 < yK i := fun i ↦ by
    dsimp only [yK]
    rw [det_mul, det_mul]
    exact div_pos
      (mul_pos (leadingSubmatrix_det_pos hAf _ _) (leadingSubmatrix_det_pos hBf _ _))
      (mul_pos (leadingSubmatrix_det_pos hAf _ _) (leadingSubmatrix_det_pos hBf _ _))
  have hsL : ∀ i : Fin k, yK i ≤ wK i ∧ wK i ≤ xK i := fun i ↦
    scalar_hadamard_det_ratio_sandwich_left hAf hBf (μ * k + i.1) (hbound i)
  have hsR : ∀ i : Fin k, yK i ≤ zK i ∧ zK i ≤ xK i := fun i ↦
    scalar_hadamard_det_ratio_sandwich_right hAf hBf (μ * k + i.1) (hbound i)
  have hsumK : ∀ i : Fin k, wK i + zK i ≤ xK i + yK i := fun i ↦
    scalar_hadamard_det_ratio_ineq hAf hBf (μ * k + i.1) (hbound i)
  have hre_ineq :
      (∏ i : Fin k, RCLike.re (wK i)) + (∏ i : Fin k, RCLike.re (zK i)) ≤
        (∏ i : Fin k, RCLike.re (xK i)) + (∏ i : Fin k, RCLike.re (yK i)) :=
    prod_add_prod_le_of_box
      (fun i ↦ (RCLike.nonneg_iff.mp (hyK_pos i).le).1)
      (fun i ↦ RCLike.re_le_re (hsL i).1)
      (fun i ↦ RCLike.re_le_re (hsR i).1)
      (fun i ↦ by simpa only [map_add] using RCLike.re_le_re (hsumK i))
  have hprodK :
      (∏ i : Fin k, wK i) + (∏ i : Fin k, zK i) ≤ (∏ i : Fin k, xK i) + (∏ i : Fin k, yK i) := by
    have hcast :
        (((∏ i : Fin k, RCLike.re (wK i)) + (∏ i : Fin k, RCLike.re (zK i)) : ℝ) : 𝕜) ≤
          (((∏ i : Fin k, RCLike.re (xK i)) + (∏ i : Fin k, RCLike.re (yK i)) : ℝ) : 𝕜) :=
      RCLike.ofReal_le_ofReal.mpr hre_ineq
    have hlift (g : Fin k → 𝕜) (hg : ∀ i, 0 ≤ g i) :
        ((∏ i : Fin k, RCLike.re (g i) : ℝ) : 𝕜) = ∏ i : Fin k, g i := by
      rw [RCLike.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ ofReal_re_eq_self_of_nonneg (hg i)
    simpa only [RCLike.ofReal_add,
      hlift wK (fun i ↦ (hyK_pos i).le.trans (hsL i).1),
      hlift zK (fun i ↦ (hyK_pos i).le.trans (hsR i).1),
      hlift xK (fun i ↦ (hyK_pos i).le.trans ((hsL i).1.trans (hsL i).2)),
      hlift yK (fun i ↦ (hyK_pos i).le)] using hcast
  have hprod_x :
      (∏ i : Fin k, xK i) =
        (leadingBlockSubmatrix (A ⊙ B) (μ + 1) hμ).det /
          (leadingBlockSubmatrix (A ⊙ B) μ hμ0).det := by
    dsimp only [xK, Af, Bf]
    rw [← flattenBlock_hadamard]
    exact prod_leadingSubmatrix_ratio_flatten (hA.hadamard hB) μ hμ hbound
  rw [hprod_x, prod_leadingSubmatrix_mul_ratio_flatten hA hB μ hμ hbound,
    prod_diag_mul_leadingSubmatrix_ratio_flatten hB μ hμ hbound,
    prod_diag_mul_leadingSubmatrix_ratio_flatten hA μ hμ hbound] at hprodK
  have hhadA : (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩).det ≤ ∏ i : Fin k, block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ i i :=
    (posDef_block_diag hA ⟨μ, hμ⟩).posSemidef.det_le_prod_diag
  have hhadB : (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩).det ≤ ∏ i : Fin k, block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ i i :=
    (posDef_block_diag hB ⟨μ, hμ⟩).posSemidef.det_le_prod_diag
  have hrA_nn :
      0 ≤ (leadingBlockSubmatrix A (μ + 1) hμ).det / (leadingBlockSubmatrix A μ hμ0).det :=
    (div_pos (leadingBlockSubmatrix_det_pos hA (μ + 1) hμ)
      (leadingBlockSubmatrix_det_pos hA μ hμ0)).le
  have hrB_nn :
      0 ≤ (leadingBlockSubmatrix B (μ + 1) hμ).det / (leadingBlockSubmatrix B μ hμ0).det :=
    (div_pos (leadingBlockSubmatrix_det_pos hB (μ + 1) hμ)
      (leadingBlockSubmatrix_det_pos hB μ hμ0)).le
  have hstep :
      (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩).det *
          ((leadingBlockSubmatrix B (μ + 1) hμ).det / (leadingBlockSubmatrix B μ hμ0).det) +
        (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩).det *
          ((leadingBlockSubmatrix A (μ + 1) hμ).det / (leadingBlockSubmatrix A μ hμ0).det) ≤
      (∏ i : Fin k, block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ i i) *
          ((leadingBlockSubmatrix B (μ + 1) hμ).det / (leadingBlockSubmatrix B μ hμ0).det) +
        (∏ i : Fin k, block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ i i) *
          ((leadingBlockSubmatrix A (μ + 1) hμ).det / (leadingBlockSubmatrix A μ hμ0).det) :=
    add_le_add (mul_le_mul_of_nonneg_right hhadA hrB_nn) (mul_le_mul_of_nonneg_right hhadB hrA_nn)
  rw [mul_div_assoc, mul_div_assoc]
  exact hstep.trans hprodK

/-! ### 6. Two-Matrix Block Oppenheim Inequality and Chen's Inequality -/

private lemma prod_leadingBlockSubmatrix_ratio_eq {n k : ℕ}
    {M : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hM : M.PosDef) (hn1 : 1 ≤ n) :
    (∏ μ : Fin (n - 1),
      (leadingBlockSubmatrix M (μ.1 + 2) (by omega)).det /
        (leadingBlockSubmatrix M (μ.1 + 1) (by omega)).det) =
      M.det / (leadingBlockSubmatrix M 1 hn1).det := by
  let dBlk (j : ℕ) : 𝕜 :=
    if hj : j ≤ n then (leadingBlockSubmatrix M j hj).det else 1
  have hdBlk_eq {j : ℕ} (hj : j ≤ n) : dBlk j = (leadingBlockSubmatrix M j hj).det := by
    simp [dBlk, hj]
  have hdBlk_ne : ∀ j ≤ n - 1, dBlk (1 + j) ≠ 0 := fun j hj ↦ by
    have hle : 1 + j ≤ n := by omega
    rw [hdBlk_eq hle]
    exact (leadingBlockSubmatrix_det_pos hM _ hle).ne'
  have h1 :
      (∏ μ : Fin (n - 1),
        (leadingBlockSubmatrix M (μ.1 + 2) (by omega)).det /
          (leadingBlockSubmatrix M (μ.1 + 1) (by omega)).det) =
        ∏ μ : Fin (n - 1), dBlk (1 + μ.1 + 1) / dBlk (1 + μ.1) :=
    Finset.prod_congr rfl fun μ _ ↦ by
      have h3 : 1 + μ.1 = μ.1 + 1 := by omega
      simp only [h3, hdBlk_eq (show μ.1 + 2 ≤ n by omega),
        hdBlk_eq (show μ.1 + 1 ≤ n by omega)]
  rw [h1, prod_ratio_telescope dBlk 1 (n - 1) hdBlk_ne,
    show 1 + (n - 1) = n by omega, hdBlk_eq le_rfl, hdBlk_eq hn1,
    leadingBlockSubmatrix_full]

private lemma oppenheim_block_two_step {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (μ : Fin (n - 1)) :
    let F : 𝕜 :=
      (block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
        (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1
    0 ≤ F ∧
      ((leadingBlockSubmatrix A (μ.1 + 2) (by omega) *
          leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det /
        (leadingBlockSubmatrix A (μ.1 + 1) (by omega) *
          leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det) * F ≤
        (leadingBlockSubmatrix (A ⊙ B) (μ.1 + 2) (by omega)).det /
          (leadingBlockSubmatrix (A ⊙ B) (μ.1 + 1) (by omega)).det := by
  intro F
  have h1 : 1 ≤ (block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
      (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
      (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det :=
    one_le_fischer_block_ratio hA (μ.1 + 1) (by omega)
  have h2 : 1 ≤ (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
      (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
      (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det :=
    one_le_fischer_block_ratio hB (μ.1 + 1) (by omega)
  have hsum : (1 : 𝕜) + 1 ≤
      (block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
        (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det := add_le_add h1 h2
  have hF_nn : 0 ≤ F :=
    sub_nonneg.mpr ((le_add_of_nonneg_right (zero_le_one (α := 𝕜))).trans hsum)
  refine ⟨hF_nn, ?_⟩
  have h26 := block_hadamard_det_ratio_ineq hA hB (μ.1 + 1) (by omega)
  have hA_succ_ne : (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det ≠ 0 :=
    (leadingBlockSubmatrix_det_pos hA (μ.1 + 2) (by omega)).ne'
  have hA_prev_ne : (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det ≠ 0 :=
    (leadingBlockSubmatrix_det_pos hA (μ.1 + 1) (by omega)).ne'
  have hB_succ_ne : (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det ≠ 0 :=
    (leadingBlockSubmatrix_det_pos hB (μ.1 + 2) (by omega)).ne'
  have hB_prev_ne : (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det ≠ 0 :=
    (leadingBlockSubmatrix_det_pos hB (μ.1 + 1) (by omega)).ne'
  have hfactor :
      ((leadingBlockSubmatrix A (μ.1 + 2) (by omega) *
          leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det /
        (leadingBlockSubmatrix A (μ.1 + 1) (by omega) *
          leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det) * F =
        (block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
            (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det /
            (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det +
          (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
            (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det /
            (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det -
          (leadingBlockSubmatrix A (μ.1 + 2) (by omega) *
              leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det /
            (leadingBlockSubmatrix A (μ.1 + 1) (by omega) *
              leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det := by
    dsimp only [F]
    rw [det_mul, det_mul]
    field_simp [hA_succ_ne, hA_prev_ne, hB_succ_ne, hB_prev_ne]
  rw [hfactor]
  exact sub_le_iff_le_add.mpr h26

/-- **Two-matrix block Oppenheim-type determinant inequality**: for positive definite block
matrices `A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜`,
$$\det(\mathbf{A}\mathbf{B}) \prod_{\mu=2}^n
  \left(\frac{\det A_{\mu\mu}\det \mathbf{A}_{\mu-1}}{\det \mathbf{A}_\mu} +
    \frac{\det B_{\mu\mu}\det \mathbf{B}_{\mu-1}}{\det \mathbf{B}_\mu} - 1\right)
  \le \det(\mathbf{A} \circ \mathbf{B}).$$ -/
theorem oppenheim_block_two {n k : ℕ} {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    (A * B).det *
      ∏ μ : Fin (n - 1),
        ((block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
            (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
            (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
          (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
            (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
            (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1) ≤
      (A ⊙ B).det := by
  by_cases hn : n ≤ 1
  · have hprod_one :
        (∏ μ : Fin (n - 1),
          ((block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
            (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1)) = 1 :=
      Finset.prod_eq_one fun μ _ ↦ absurd μ.2 (by omega)
    rw [hprod_one, mul_one, det_mul]
    exact hA.posSemidef.det_mul_det_le_det_hadamard hB.posSemidef
  · have hn1 : 1 ≤ n := by omega
    have hAB : (A ⊙ B).PosDef := hA.hadamard hB
    let F : Fin (n - 1) → 𝕜 := fun μ ↦
      (block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
        (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1
    let rAB : Fin (n - 1) → 𝕜 := fun μ ↦
      (leadingBlockSubmatrix (A ⊙ B) (μ.1 + 2) (by omega)).det /
        (leadingBlockSubmatrix (A ⊙ B) (μ.1 + 1) (by omega)).det
    let rMul : Fin (n - 1) → 𝕜 := fun μ ↦
      (leadingBlockSubmatrix A (μ.1 + 2) (by omega) *
          leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det /
        (leadingBlockSubmatrix A (μ.1 + 1) (by omega) *
          leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det
    have hF_nn : ∀ μ : Fin (n - 1), 0 ≤ F μ := fun μ ↦ (oppenheim_block_two_step hA hB μ).1
    have hstep : ∀ μ : Fin (n - 1), rMul μ * F μ ≤ rAB μ :=
      fun μ ↦ (oppenheim_block_two_step hA hB μ).2
    have hrMul_pos : ∀ μ : Fin (n - 1), 0 < rMul μ := fun μ ↦ by
      dsimp only [rMul]
      rw [det_mul, det_mul]
      exact div_pos
        (mul_pos (leadingBlockSubmatrix_det_pos hA _ _) (leadingBlockSubmatrix_det_pos hB _ _))
        (mul_pos (leadingBlockSubmatrix_det_pos hA _ _) (leadingBlockSubmatrix_det_pos hB _ _))
    have hprod_le : (∏ μ : Fin (n - 1), rMul μ * F μ) ≤ ∏ μ : Fin (n - 1), rAB μ := by
      have hre :
          (∏ μ : Fin (n - 1), RCLike.re (rMul μ * F μ)) ≤
            ∏ μ : Fin (n - 1), RCLike.re (rAB μ) :=
        Finset.prod_le_prod₀
          (fun μ _ ↦ (RCLike.nonneg_iff.mp (mul_nonneg (hrMul_pos μ).le (hF_nn μ))).1)
          (fun μ _ ↦ RCLike.re_le_re (hstep μ))
      have hcast :
          ((∏ μ : Fin (n - 1), RCLike.re (rMul μ * F μ) : ℝ) : 𝕜) ≤
            ((∏ μ : Fin (n - 1), RCLike.re (rAB μ) : ℝ) : 𝕜) :=
        RCLike.ofReal_le_ofReal.mpr hre
      have hlift (g : Fin (n - 1) → 𝕜) (hg : ∀ μ, 0 ≤ g μ) :
          ((∏ μ : Fin (n - 1), RCLike.re (g μ) : ℝ) : 𝕜) = ∏ μ : Fin (n - 1), g μ := by
        rw [RCLike.ofReal_prod]
        exact Finset.prod_congr rfl fun μ _ ↦ ofReal_re_eq_self_of_nonneg (hg μ)
      rwa [hlift _ (fun μ ↦ mul_nonneg (hrMul_pos μ).le (hF_nn μ)),
        hlift _ (fun μ ↦ (mul_nonneg (hrMul_pos μ).le (hF_nn μ)).trans (hstep μ))] at hcast
    rw [Finset.prod_mul_distrib] at hprod_le
    have hprod_rAB :
        (∏ μ : Fin (n - 1), rAB μ) =
          (A ⊙ B).det / (leadingBlockSubmatrix (A ⊙ B) 1 hn1).det :=
      prod_leadingBlockSubmatrix_ratio_eq hAB hn1
    have hprod_rMul :
        (∏ μ : Fin (n - 1), rMul μ) =
          (A * B).det / (leadingBlockSubmatrix A 1 hn1 * leadingBlockSubmatrix B 1 hn1).det := by
      have hsplit :
          (∏ μ : Fin (n - 1), rMul μ) =
            (∏ μ : Fin (n - 1),
              (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det /
                (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det) *
            (∏ μ : Fin (n - 1),
              (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det /
                (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun μ _ ↦ by
          dsimp only [rMul]; rw [det_mul, det_mul, mul_div_mul_comm]
      rw [hsplit, prod_leadingBlockSubmatrix_ratio_eq hA hn1,
        prod_leadingBlockSubmatrix_ratio_eq hB hn1, det_mul, det_mul, mul_div_mul_comm]
    rw [hprod_rAB, hprod_rMul] at hprod_le
    have h1_schur :
        (leadingBlockSubmatrix A 1 hn1 * leadingBlockSubmatrix B 1 hn1).det ≤
          (leadingBlockSubmatrix (A ⊙ B) 1 hn1).det := by
      rw [det_mul, leadingBlockSubmatrix_hadamard]
      exact (posDef_leadingBlockSubmatrix hA 1 hn1).posSemidef.det_mul_det_le_det_hadamard
        (posDef_leadingBlockSubmatrix hB 1 hn1).posSemidef
    have h1_mul_pos : 0 < (leadingBlockSubmatrix A 1 hn1 * leadingBlockSubmatrix B 1 hn1).det := by
      rw [det_mul]
      exact mul_pos (leadingBlockSubmatrix_det_pos hA 1 hn1)
        (leadingBlockSubmatrix_det_pos hB 1 hn1)
    have h1_had_pos : 0 < (leadingBlockSubmatrix (A ⊙ B) 1 hn1).det :=
      leadingBlockSubmatrix_det_pos hAB 1 hn1
    have hAB_det_pos : 0 < (A * B).det := by rw [det_mul]; exact mul_pos hA.det_pos hB.det_pos
    have hmul_lhs_nn :
        0 ≤ (A * B).det / (leadingBlockSubmatrix A 1 hn1 * leadingBlockSubmatrix B 1 hn1).det *
          ∏ μ : Fin (n - 1), F μ :=
      mul_nonneg (div_pos hAB_det_pos h1_mul_pos).le
        (Finset.prod_nonneg fun μ _ ↦ hF_nn μ)
    calc (A * B).det * ∏ μ : Fin (n - 1), F μ
        = (leadingBlockSubmatrix A 1 hn1 * leadingBlockSubmatrix B 1 hn1).det *
            ((A * B).det / (leadingBlockSubmatrix A 1 hn1 * leadingBlockSubmatrix B 1 hn1).det *
              ∏ μ : Fin (n - 1), F μ) := by
            rw [← mul_assoc, mul_div_cancel₀ _ h1_mul_pos.ne']
      _ ≤ (leadingBlockSubmatrix (A ⊙ B) 1 hn1).det *
            ((A * B).det / (leadingBlockSubmatrix A 1 hn1 * leadingBlockSubmatrix B 1 hn1).det *
              ∏ μ : Fin (n - 1), F μ) :=
            mul_le_mul_of_nonneg_right h1_schur hmul_lhs_nn
      _ ≤ (leadingBlockSubmatrix (A ⊙ B) 1 hn1).det *
            ((A ⊙ B).det / (leadingBlockSubmatrix (A ⊙ B) 1 hn1).det) :=
            mul_le_mul_of_nonneg_left hprod_le h1_had_pos.le
      _ = (A ⊙ B).det := mul_div_cancel₀ _ h1_had_pos.ne'

/-- **Chen's inequality**: the scalar ($k = 1$) specialization of `oppenheim_block_two`.
For positive definite `A, B : Matrix (Fin n) (Fin n) 𝕜`,
$$\det(AB) \prod_{\mu=2}^n
  \left(\frac{a_{\mu\mu}\det A_{\mu-1}}{\det A_\mu} +
    \frac{b_{\mu\mu}\det B_{\mu-1}}{\det B_\mu} - 1\right)
  \le \det(A \circ B).$$ -/
theorem chen_hadamard_det_ineq {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    (A * B).det *
      ∏ μ : Fin (n - 1),
        (A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩ *
            (leadingSubmatrix A (μ.1 + 1) (by omega)).det /
            (leadingSubmatrix A (μ.1 + 2) (by omega)).det +
          B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩ *
            (leadingSubmatrix B (μ.1 + 1) (by omega)).det /
            (leadingSubmatrix B (μ.1 + 2) (by omega)).det - 1) ≤
      (A ⊙ B).det := by
  let e (m : ℕ) : Fin m × Fin 1 ≃ Fin m :=
    ⟨Prod.fst, fun i ↦ (i, 0), fun p ↦ Prod.ext rfl (Subsingleton.elim _ _), fun _ ↦ rfl⟩
  let A' : Matrix (Fin n × Fin 1) (Fin n × Fin 1) 𝕜 := A.submatrix (e n) (e n)
  let B' : Matrix (Fin n × Fin 1) (Fin n × Fin 1) 𝕜 := B.submatrix (e n) (e n)
  have hA' : A'.PosDef := hA.submatrix (e n).injective
  have hB' : B'.PosDef := hB.submatrix (e n).injective
  have hblk := oppenheim_block_two hA' hB'
  have hdet_sub (M : Matrix (Fin n) (Fin n) 𝕜) (m : ℕ) (hm : m ≤ n) :
      (leadingBlockSubmatrix (M.submatrix (e n) (e n)) m hm).det =
        (leadingSubmatrix M m hm).det := by
    have hEq :
        leadingBlockSubmatrix (M.submatrix (e n) (e n)) m hm =
          (leadingSubmatrix M m hm).submatrix (e m) (e m) := by
      ext ⟨r, a⟩ ⟨s, b⟩
      simp [e]
    rw [hEq, det_submatrix_equiv_self]
  have hdet_diag (M : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
      (block (M.submatrix (e n) (e n)) r r).det = M r r := by
    rw [det_fin_one]
    simp [e]
  have hdet_AB : (A' * B').det = (A * B).det := by
    rw [det_mul, det_mul, det_submatrix_equiv_self, det_submatrix_equiv_self]
  have hdet_had : (A' ⊙ B').det = (A ⊙ B).det := by
    have hEq : A' ⊙ B' = (A ⊙ B).submatrix (e n) (e n) := by ext p q; rfl
    rw [hEq, det_submatrix_equiv_self]
  rw [hdet_AB, hdet_had] at hblk
  refine (le_of_eq ?_).trans hblk
  congr 1
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [hdet_diag A, hdet_diag B, hdet_sub A, hdet_sub A, hdet_sub B, hdet_sub B]

end

end Papers.arxiv_2109_02819
