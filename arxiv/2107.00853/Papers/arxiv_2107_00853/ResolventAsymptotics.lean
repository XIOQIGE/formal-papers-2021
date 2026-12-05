module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2107_00853.PowerConstraints

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Neumann Resolvent Expansion and Power-Normalization Lipschitz Bounds

Formalization of the second-order Neumann-series resolvent expansion with sharp `‖A⁻¹‖²`
remainder bounds (Lemma 2.11 `\label{lem_as}`, lines 748–763) and local Lipschitz and `O(·)`
stability bounds for total-power and per-antenna precoder normalizations, following Section 2.3.2
of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Frobenius submultiplicativity and Neumann resolvent expansion**:
  `Papers.arxiv_2107_00853.frobenius_norm_mul_le`,
  `Papers.arxiv_2107_00853.resolventLeftRem` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.resolventRightRem` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.isUnit_add_smul_of_norm_lt`,
  `Papers.arxiv_2107_00853.resolvent_add_smul_eq`,
  `Papers.arxiv_2107_00853.norm_resolventLeftRem_le`,
  `Papers.arxiv_2107_00853.norm_resolventRightRem_le`,
  `Papers.arxiv_2107_00853.resolventLeftRem_isBigO`,
  `Papers.arxiv_2107_00853.resolventRightRem_isBigO`,
  `Papers.arxiv_2107_00853.tendsto_inv_sq_smul_resolventLeftRem`,
  `Papers.arxiv_2107_00853.tendsto_inv_sq_smul_resolventRightRem`.
- **Power-normalization Lipschitz and asymptotic composition bounds**:
  `Papers.arxiv_2107_00853.totalPowerNormalize_lipschitzOnWith`,
  `Papers.arxiv_2107_00853.perAntennaNormalize_lipschitzOnWith`,
  `Papers.arxiv_2107_00853.totalPowerNormalize_comp_sub_isBigO`,
  `Papers.arxiv_2107_00853.perAntennaNormalize_comp_sub_isBigO`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`), Section 2.3.2, Lemma 2.11 (`\label{lem_as}`, lines 749–763):
- Perturbation invertibility of `A + ε B`: `isUnit_add_smul_of_norm_lt`.
- Second-order left and right resolvent factorizations: `resolventLeftRem`, `resolventRightRem`,
  and `resolvent_add_smul_eq`.
- Sharp `O(ε²)` remainder bounds and rescaled limits: `norm_resolventLeftRem_le`,
  `norm_resolventRightRem_le`, `resolventLeftRem_isBigO`, `resolventRightRem_isBigO`,
  `tendsto_inv_sq_smul_resolventLeftRem`, and `tendsto_inv_sq_smul_resolventRightRem`.

## Formalization notes

In Lemma 2.11 (`\label{lem_as}`, lines 749–763), the source states
`‖Ξ₁‖ ~ ‖Ξ₂‖ ~ ε² ‖B‖² ‖A‖⁻²` as `ε → 0` (and assumes `A, B` Hermitian and full rank). Although
`v6` fixed the proof coefficient sign `A₁ = -A⁻¹ B A⁻¹` at line 761, line 754 retains `‖A‖⁻²`.
For non-scalar invertible `A`, `(ε⁻¹)² Ξ₁ → (B A⁻¹)²` has norm bounded by `‖B‖² ‖A⁻¹‖²` rather
than `‖B‖² ‖A‖⁻²`, and only invertibility of `A` is needed. Replacing `‖A‖⁻²` by `‖A⁻¹‖²`
yields the sharp bound `‖Ξ₁‖ ≤ ε² ‖B‖² ‖A⁻¹‖² / (1 - |ε| ‖B‖ ‖A⁻¹‖)` for
`|ε| ‖B‖ ‖A⁻¹‖ < 1`. See `Papers/arxiv_2107_00853/README.md` (`## Formalization Notes`) and
`AsymptoticErrata.lean` for counterexamples in both the Frobenius norm and the `ℓ²` operator norm.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open Asymptotics Filter
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius NNReal Topology

/-! ### Frobenius submultiplicativity and Neumann resolvent expansion -/

section Resolvent

/-- Submultiplicativity of the Frobenius norm for complex matrices: `‖X * Y‖ ≤ ‖X‖ * ‖Y‖`. -/
theorem frobenius_norm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix m n ℂ) (Y : Matrix n p ℂ) :
    ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ :=
  Matrix.frobenius_norm_mul X Y

/-- Left-factored second-order Neumann remainder `Ξ₁(A, B, ε) = ε² (B A⁻¹)² (I + ε B A⁻¹)⁻¹`
for `(A + ε B)⁻¹ = A⁻¹ (I - ε B A⁻¹ + Ξ₁(A, B, ε))`. -/
noncomputable def resolventLeftRem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ε : ℝ) : Matrix ι ι ℂ :=
  (ε : ℂ) ^ 2 • ((B * A⁻¹) ^ 2 * (1 + (ε : ℂ) • (B * A⁻¹))⁻¹)

/-- Definitional equality for `resolventLeftRem`. -/
theorem resolventLeftRem_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ε : ℝ) :
    resolventLeftRem A B ε =
      (ε : ℂ) ^ 2 • ((B * A⁻¹) ^ 2 * (1 + (ε : ℂ) • (B * A⁻¹))⁻¹) := rfl

/-- Entrywise evaluation of `resolventLeftRem`. -/
@[simp, grind =]
theorem resolventLeftRem_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ε : ℝ) (i j : ι) :
    resolventLeftRem A B ε i j =
      ((ε : ℂ) ^ 2 • ((B * A⁻¹) ^ 2 * (1 + (ε : ℂ) • (B * A⁻¹))⁻¹)) i j := rfl

/-- Right-factored second-order Neumann remainder `Ξ₂(A, B, ε) = ε² (A⁻¹ B)² (I + ε A⁻¹ B)⁻¹`
for `(A + ε B)⁻¹ = (I - ε A⁻¹ B + Ξ₂(A, B, ε)) A⁻¹`. -/
noncomputable def resolventRightRem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ε : ℝ) : Matrix ι ι ℂ :=
  (ε : ℂ) ^ 2 • ((A⁻¹ * B) ^ 2 * (1 + (ε : ℂ) • (A⁻¹ * B))⁻¹)

/-- Definitional equality for `resolventRightRem`. -/
theorem resolventRightRem_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ε : ℝ) :
    resolventRightRem A B ε =
      (ε : ℂ) ^ 2 • ((A⁻¹ * B) ^ 2 * (1 + (ε : ℂ) • (A⁻¹ * B))⁻¹) := rfl

/-- Entrywise evaluation of `resolventRightRem`. -/
@[simp, grind =]
theorem resolventRightRem_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ε : ℝ) (i j : ι) :
    resolventRightRem A B ε i j =
      ((ε : ℂ) ^ 2 • ((A⁻¹ * B) ^ 2 * (1 + (ε : ℂ) • (A⁻¹ * B))⁻¹)) i j := rfl

private lemma isUnit_one_add_of_norm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : ‖X‖ < 1) :
    IsUnit (1 + X) := by
  have hneg : ‖-X‖ < 1 := by simpa only [norm_neg] using hX
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg

private lemma norm_smul_mul_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) {ε : ℝ} (hε : |ε| * ‖X‖ * ‖Y‖ < 1) :
    ‖(ε : ℂ) • (X * Y)‖ < 1 := by
  calc ‖(ε : ℂ) • (X * Y)‖
      = ‖(ε : ℂ)‖ * ‖X * Y‖ := norm_smul _ _
    _ = |ε| * ‖X * Y‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |ε| * (‖X‖ * ‖Y‖) :=
      mul_le_mul_of_nonneg_left (frobenius_norm_mul_le X Y) (abs_nonneg ε)
    _ = |ε| * ‖X‖ * ‖Y‖ := (mul_assoc _ _ _).symm
    _ < 1 := hε

private lemma one_sub_add_sq_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (t : ℂ) (hU : IsUnit (1 + t • M)) :
    1 - t • M + t ^ 2 • (M ^ 2 * (1 + t • M)⁻¹) = (1 + t • M)⁻¹ := by
  set U : Matrix ι ι ℂ := (1 + t • M)⁻¹
  have hDet : IsUnit (1 + t • M).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hMul : (1 + t • M) * U = 1 := Matrix.mul_nonsing_inv _ hDet
  have hDiff : (1 - t • M) * (1 + t • M) = 1 - t ^ 2 • M ^ 2 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul M t M, smul_smul, ← sq, ← sq]
    abel
  calc 1 - t • M + t ^ 2 • (M ^ 2 * U)
      = (1 - t • M) * ((1 + t • M) * U) + t ^ 2 • (M ^ 2 * U) := by
        rw [hMul, Matrix.mul_one]
    _ = ((1 - t • M) * (1 + t • M)) * U + t ^ 2 • (M ^ 2 * U) := by
        rw [Matrix.mul_assoc]
    _ = (1 - t ^ 2 • M ^ 2) * U + t ^ 2 • (M ^ 2 * U) := by
        rw [hDiff]
    _ = U - t ^ 2 • (M ^ 2 * U) + t ^ 2 • (M ^ 2 * U) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = U := sub_add_cancel _ _

/-- Perturbation invertibility: if `A` is invertible and `|ε| ‖B‖ ‖A⁻¹‖ < 1`,
then `A + ε B` is invertible. -/
theorem isUnit_add_smul_of_norm_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) (B : Matrix ι ι ℂ)
    {ε : ℝ} (hε : |ε| * ‖B‖ * ‖A⁻¹‖ < 1) :
    IsUnit (A + (ε : ℂ) • B) := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hU : IsUnit (1 + (ε : ℂ) • (B * A⁻¹)) :=
    isUnit_one_add_of_norm_lt_one (norm_smul_mul_lt_one B A⁻¹ hε)
  have hEq : A + (ε : ℂ) • B = (1 + (ε : ℂ) • (B * A⁻¹)) * A := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A hA_det, Matrix.mul_one]
  rw [hEq]
  exact hU.mul hA

/-- Second-order Neumann resolvent expansions: for invertible `A` and
`|ε| ‖B‖ ‖A⁻¹‖ < 1`, `(A + ε B)⁻¹` equals both
`A⁻¹ * (1 - ε • (B * A⁻¹) + resolventLeftRem A B ε)` and
`(1 - ε • (A⁻¹ * B) + resolventRightRem A B ε) * A⁻¹`. -/
theorem resolvent_add_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) (B : Matrix ι ι ℂ)
    {ε : ℝ} (hε : |ε| * ‖B‖ * ‖A⁻¹‖ < 1) :
    (A + (ε : ℂ) • B)⁻¹ =
        A⁻¹ * (1 - (ε : ℂ) • (B * A⁻¹) + resolventLeftRem A B ε) ∧
      (A + (ε : ℂ) • B)⁻¹ =
        (1 - (ε : ℂ) • (A⁻¹ * B) + resolventRightRem A B ε) * A⁻¹ := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hU₁ : IsUnit (1 + (ε : ℂ) • (B * A⁻¹)) :=
    isUnit_one_add_of_norm_lt_one (norm_smul_mul_lt_one B A⁻¹ hε)
  have hε₂ : |ε| * ‖A⁻¹‖ * ‖B‖ < 1 := by
    simpa only [mul_right_comm] using hε
  have hU₂ : IsUnit (1 + (ε : ℂ) • (A⁻¹ * B)) :=
    isUnit_one_add_of_norm_lt_one (norm_smul_mul_lt_one A⁻¹ B hε₂)
  have hLeftFact : A + (ε : ℂ) • B = (1 + (ε : ℂ) • (B * A⁻¹)) * A := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A hA_det, Matrix.mul_one]
  have hRightFact : A + (ε : ℂ) • B = A * (1 + (ε : ℂ) • (A⁻¹ * B)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hA_det, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [hLeftFact, Matrix.mul_inv_rev, resolventLeftRem_def,
      one_sub_add_sq_mul_inv (B * A⁻¹) (ε : ℂ) hU₁]
  · rw [hRightFact, Matrix.mul_inv_rev, resolventRightRem_def,
      one_sub_add_sq_mul_inv (A⁻¹ * B) (ε : ℂ) hU₂]

private lemma norm_sq_mul_inv_one_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (t : ℂ) (ht : ‖t • M‖ < 1) :
    ‖M ^ 2 * (1 + t • M)⁻¹‖ ≤ ‖M‖ ^ 2 / (1 - ‖t • M‖) := by
  set U : Matrix ι ι ℂ := (1 + t • M)⁻¹
  have hU : IsUnit (1 + t • M) := isUnit_one_add_of_norm_lt_one ht
  have hDet : IsUnit (1 + t • M).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hMul : U * (1 + t • M) = 1 := Matrix.nonsing_inv_mul _ hDet
  have hId : M * U = M - (M * U) * (t • M) := by
    refine eq_sub_of_add_eq ?_
    calc M * U + (M * U) * (t • M)
        = (M * U) * (1 + t • M) := by rw [Matrix.mul_add, Matrix.mul_one]
      _ = M * (U * (1 + t • M)) := Matrix.mul_assoc _ _ _
      _ = M := by rw [hMul, Matrix.mul_one]
  have hNorm1 : ‖M * U‖ ≤ ‖M‖ + ‖M * U‖ * ‖t • M‖ := by
    calc ‖M * U‖
        = ‖M - (M * U) * (t • M)‖ := congrArg norm hId
      _ ≤ ‖M‖ + ‖(M * U) * (t • M)‖ := norm_sub_le _ _
      _ ≤ ‖M‖ + ‖M * U‖ * ‖t • M‖ :=
        add_le_add le_rfl (frobenius_norm_mul_le (M * U) (t • M))
  have hPos : 0 < 1 - ‖t • M‖ := sub_pos.mpr ht
  have hMU : ‖M * U‖ ≤ ‖M‖ / (1 - ‖t • M‖) := by
    rw [le_div_iff₀ hPos]
    linarith
  calc ‖M ^ 2 * U‖
      = ‖M * (M * U)‖ := by rw [sq, Matrix.mul_assoc]
    _ ≤ ‖M‖ * ‖M * U‖ := frobenius_norm_mul_le M (M * U)
    _ ≤ ‖M‖ * (‖M‖ / (1 - ‖t • M‖)) := mul_le_mul_of_nonneg_left hMU (norm_nonneg M)
    _ = ‖M‖ ^ 2 / (1 - ‖t • M‖) := by ring

private lemma norm_smul_sq_mul_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) {ε : ℝ} (hε : |ε| * ‖X‖ * ‖Y‖ < 1) :
    ‖(ε : ℂ) ^ 2 • ((X * Y) ^ 2 * (1 + (ε : ℂ) • (X * Y))⁻¹)‖ ≤
      ε ^ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 / (1 - |ε| * ‖X‖ * ‖Y‖) := by
  have hXY : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := frobenius_norm_mul_le X Y
  have ht_le : ‖(ε : ℂ) • (X * Y)‖ ≤ |ε| * ‖X‖ * ‖Y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hXY (abs_nonneg ε)
  have ht : ‖(ε : ℂ) • (X * Y)‖ < 1 := ht_le.trans_lt hε
  have hCore := norm_sq_mul_inv_one_add_le (X * Y) (ε : ℂ) ht
  have hDiv : ‖X * Y‖ ^ 2 / (1 - ‖(ε : ℂ) • (X * Y)‖) ≤
      (‖X‖ * ‖Y‖) ^ 2 / (1 - |ε| * ‖X‖ * ‖Y‖) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hXY 2)
      (sub_pos.mpr hε) (sub_le_sub_left ht_le 1)
  calc ‖(ε : ℂ) ^ 2 • ((X * Y) ^ 2 * (1 + (ε : ℂ) • (X * Y))⁻¹)‖
      = ‖(ε : ℂ) ^ 2‖ * ‖(X * Y) ^ 2 * (1 + (ε : ℂ) • (X * Y))⁻¹‖ := norm_smul _ _
    _ = ε ^ 2 * ‖(X * Y) ^ 2 * (1 + (ε : ℂ) • (X * Y))⁻¹‖ := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ ε ^ 2 * ((‖X‖ * ‖Y‖) ^ 2 / (1 - |ε| * ‖X‖ * ‖Y‖)) :=
      mul_le_mul_of_nonneg_left (hCore.trans hDiv) (sq_nonneg ε)
    _ = ε ^ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 / (1 - |ε| * ‖X‖ * ‖Y‖) := by ring

/-- Sharp Frobenius norm bound on `resolventLeftRem`: for `|ε| ‖B‖ ‖A⁻¹‖ < 1`,
`‖resolventLeftRem A B ε‖ ≤ ε² ‖B‖² ‖A⁻¹‖² / (1 - |ε| ‖B‖ ‖A⁻¹‖)`. -/
theorem norm_resolventLeftRem_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) {ε : ℝ} (hε : |ε| * ‖B‖ * ‖A⁻¹‖ < 1) :
    ‖resolventLeftRem A B ε‖ ≤
      ε ^ 2 * ‖B‖ ^ 2 * ‖A⁻¹‖ ^ 2 / (1 - |ε| * ‖B‖ * ‖A⁻¹‖) := by
  rw [resolventLeftRem_def]
  exact norm_smul_sq_mul_inv_le B A⁻¹ hε

/-- Sharp Frobenius norm bound on `resolventRightRem`: for `|ε| ‖B‖ ‖A⁻¹‖ < 1`,
`‖resolventRightRem A B ε‖ ≤ ε² ‖B‖² ‖A⁻¹‖² / (1 - |ε| ‖B‖ ‖A⁻¹‖)`. -/
theorem norm_resolventRightRem_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) {ε : ℝ} (hε : |ε| * ‖B‖ * ‖A⁻¹‖ < 1) :
    ‖resolventRightRem A B ε‖ ≤
      ε ^ 2 * ‖B‖ ^ 2 * ‖A⁻¹‖ ^ 2 / (1 - |ε| * ‖B‖ * ‖A⁻¹‖) := by
  rw [resolventRightRem_def]
  have hε' : |ε| * ‖A⁻¹‖ * ‖B‖ < 1 := by simpa only [mul_right_comm] using hε
  simpa only [mul_comm ‖A⁻¹‖ ‖B‖, mul_comm (‖A⁻¹‖ ^ 2) (‖B‖ ^ 2), mul_assoc] using
    norm_smul_sq_mul_inv_le A⁻¹ B hε'

private lemma isBigO_sq_of_bound {E : Type*} [Norm E] (f : ℝ → E) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ ε : ℝ, |ε| * D < 1 → ‖f ε‖ ≤ ε ^ 2 * C / (1 - |ε| * D)) :
    f =O[nhds 0] fun ε : ℝ ↦ ε ^ 2 := by
  rw [isBigO_iff]
  refine ⟨2 * C, Metric.eventually_nhds_iff.mpr ⟨(2 * (D + 1))⁻¹, by positivity, fun ε hε ↦ ?_⟩⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hε
  have hD1 : 0 < D + 1 := by positivity
  have hεD1 : |ε| * (D + 1) < 1 / 2 := by
    calc |ε| * (D + 1)
        < (2 * (D + 1))⁻¹ * (D + 1) := mul_lt_mul_of_pos_right hε hD1
      _ = 1 / 2 := by field_simp
  have hεD : |ε| * D ≤ |ε| * (D + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg ε)
  have hlt : |ε| * D < 1 := (hεD.trans_lt hεD1).trans (by norm_num)
  have hHalf : (1 / 2 : ℝ) ≤ 1 - |ε| * D := by linarith
  have hInv : (1 - |ε| * D)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc ‖f ε‖
      ≤ ε ^ 2 * C / (1 - |ε| * D) := hf ε hlt
    _ = ε ^ 2 * C * (1 - |ε| * D)⁻¹ := div_eq_mul_inv _ _
    _ ≤ ε ^ 2 * C * 2 :=
      mul_le_mul_of_nonneg_left hInv (mul_nonneg (sq_nonneg ε) hC)
    _ = (2 * C) * ‖ε ^ 2‖ := by
      rw [Real.norm_eq_abs, abs_sq]
      ring

/-- Second-order asymptotic bound `resolventLeftRem A B ε = O(ε²)` as `ε → 0`. -/
theorem resolventLeftRem_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    resolventLeftRem A B =O[nhds 0] fun ε : ℝ ↦ ε ^ 2 :=
  isBigO_sq_of_bound (resolventLeftRem A B) (‖B‖ ^ 2 * ‖A⁻¹‖ ^ 2) (‖B‖ * ‖A⁻¹‖)
    (by positivity) (by positivity) fun ε hε ↦ by
      have hε' : |ε| * ‖B‖ * ‖A⁻¹‖ < 1 := by simpa only [mul_assoc] using hε
      simpa only [mul_assoc] using norm_resolventLeftRem_le A B hε'

/-- Second-order asymptotic bound `resolventRightRem A B ε = O(ε²)` as `ε → 0`. -/
theorem resolventRightRem_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    resolventRightRem A B =O[nhds 0] fun ε : ℝ ↦ ε ^ 2 :=
  isBigO_sq_of_bound (resolventRightRem A B) (‖B‖ ^ 2 * ‖A⁻¹‖ ^ 2) (‖B‖ * ‖A⁻¹‖)
    (by positivity) (by positivity) fun ε hε ↦ by
      have hε' : |ε| * ‖B‖ * ‖A⁻¹‖ < 1 := by simpa only [mul_assoc] using hε
      simpa only [mul_assoc] using norm_resolventRightRem_le A B hε'

/-- Rescaled remainder limit: `(ε⁻¹)² • resolventLeftRem A B ε → (B * A⁻¹)²` as `ε → 0`,
`ε ≠ 0`. -/
theorem tendsto_inv_sq_smul_resolventLeftRem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Tendsto (fun ε : ℝ ↦ ((ε⁻¹ ^ 2 : ℝ) : ℂ) • resolventLeftRem A B ε)
      (nhdsWithin 0 {0}ᶜ) (nhds ((B * A⁻¹) ^ 2)) := by
  have hInvCont : ContinuousAt (fun X : Matrix ι ι ℂ ↦ X⁻¹) 1 := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact NormedRing.inverse_continuousAt (1 : (Matrix ι ι ℂ)ˣ)
  have hArg : Tendsto (fun ε : ℝ ↦ (1 : Matrix ι ι ℂ) + (ε : ℂ) • (B * A⁻¹))
      (nhds 0) (nhds 1) := by
    have hC : Continuous (fun ε : ℝ ↦ (1 : Matrix ι ι ℂ) + (ε : ℂ) • (B * A⁻¹)) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hC.tendsto 0
  have hTend : Tendsto (fun ε : ℝ ↦ (B * A⁻¹) ^ 2 * (1 + (ε : ℂ) • (B * A⁻¹))⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds ((B * A⁻¹) ^ 2)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (B * A⁻¹) ^ 2 * (1 + (ε : ℂ) • (B * A⁻¹))⁻¹)
        (nhds 0) (nhds ((B * A⁻¹) ^ 2 * (1 : Matrix ι ι ℂ)⁻¹)) :=
      tendsto_const_nhds.mul (hInvCont.tendsto.comp hArg)
    rw [inv_one, Matrix.mul_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine hTend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  rw [resolventLeftRem_def, smul_smul]
  push_cast
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hε0), one_smul]

/-- Rescaled right-remainder limit: `(ε⁻¹)² • resolventRightRem A B ε → (A⁻¹ * B)²` as `ε → 0`,
`ε ≠ 0`. -/
theorem tendsto_inv_sq_smul_resolventRightRem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Tendsto (fun ε : ℝ ↦ ((ε⁻¹ ^ 2 : ℝ) : ℂ) • resolventRightRem A B ε)
      (nhdsWithin 0 {0}ᶜ) (nhds ((A⁻¹ * B) ^ 2)) := by
  have hInvCont : ContinuousAt (fun X : Matrix ι ι ℂ ↦ X⁻¹) 1 := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact NormedRing.inverse_continuousAt (1 : (Matrix ι ι ℂ)ˣ)
  have hArg : Tendsto (fun ε : ℝ ↦ (1 : Matrix ι ι ℂ) + (ε : ℂ) • (A⁻¹ * B))
      (nhds 0) (nhds 1) := by
    have hC : Continuous (fun ε : ℝ ↦ (1 : Matrix ι ι ℂ) + (ε : ℂ) • (A⁻¹ * B)) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hC.tendsto 0
  have hTend : Tendsto (fun ε : ℝ ↦ (A⁻¹ * B) ^ 2 * (1 + (ε : ℂ) • (A⁻¹ * B))⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds ((A⁻¹ * B) ^ 2)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (A⁻¹ * B) ^ 2 * (1 + (ε : ℂ) • (A⁻¹ * B))⁻¹)
        (nhds 0) (nhds ((A⁻¹ * B) ^ 2 * (1 : Matrix ι ι ℂ)⁻¹)) :=
      tendsto_const_nhds.mul (hInvCont.tendsto.comp hArg)
    rw [inv_one, Matrix.mul_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine hTend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  rw [resolventRightRem_def, smul_smul]
  push_cast
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hε0), one_smul]

end Resolvent

/-! ### Power-normalization Lipschitz and asymptotic composition bounds -/

section NormalizationLipschitz

private lemma real_smul_sub_real_smul {ιL : Type*} {T : ℕ}
    (a b : ℝ) (W₁ W₂ : Matrix (Fin T) ιL ℂ) :
    (a : ℂ) • W₁ - (b : ℂ) • W₂ =
      (a : ℂ) • (W₁ - W₂) + ((a - b : ℝ) : ℂ) • W₂ := by
  ext t l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sub]
  ring

private lemma norm_real_smul_sub_real_smul_le {ιL : Type*} [Fintype ιL] {T : ℕ}
    (a b : ℝ) (W₁ W₂ : Matrix (Fin T) ιL ℂ) :
    ‖(a : ℂ) • W₁ - (b : ℂ) • W₂‖ ≤
      |a| * ‖W₁ - W₂‖ + |a - b| * ‖W₂‖ := by
  rw [real_smul_sub_real_smul]
  calc ‖(a : ℂ) • (W₁ - W₂) + ((a - b : ℝ) : ℂ) • W₂‖
      ≤ ‖(a : ℂ) • (W₁ - W₂)‖ + ‖((a - b : ℝ) : ℂ) • W₂‖ := norm_add_le _ _
    _ = |a| * ‖W₁ - W₂‖ + |a - b| * ‖W₂‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]

/-- For `0 ≤ r < ‖W₀‖`, `Metric.closedBall W₀ r` is nonempty and `totalPowerNormalize (·) P` is
Lipschitz continuous on `Metric.closedBall W₀ r`. -/
theorem totalPowerNormalize_lipschitzOnWith {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ‖W₀‖) :
    (Metric.closedBall W₀ r).Nonempty ∧
      LipschitzOnWith
        (Real.toNNReal (2 * Real.sqrt P / (‖W₀‖ - r)))
        (fun W ↦ totalPowerNormalize W P)
        (Metric.closedBall W₀ r) := by
  refine ⟨⟨W₀, Metric.mem_closedBall_self hr₀⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro W₁ hW₁ W₂ hW₂
  rw [Metric.mem_closedBall, dist_eq_norm] at hW₁ hW₂
  set m : ℝ := ‖W₀‖ - r
  have hm : 0 < m := sub_pos.mpr hr
  have hW₁_ge : m ≤ ‖W₁‖ := by
    have h := norm_sub_norm_le W₀ W₁
    rw [norm_sub_rev W₀ W₁] at h
    linarith
  have hW₂_ge : m ≤ ‖W₂‖ := by
    have h := norm_sub_norm_le W₀ W₂
    rw [norm_sub_rev W₀ W₂] at h
    linarith
  have hW₁_pos : 0 < ‖W₁‖ := hm.trans_le hW₁_ge
  have hW₂_pos : 0 < ‖W₂‖ := hm.trans_le hW₂_ge
  set c : ℝ := Real.sqrt P
  have hc : 0 ≤ c := Real.sqrt_nonneg P
  simp only [dist_eq_norm]
  rw [Real.coe_toNNReal _ (by positivity), totalPowerNormalize_def, totalPowerNormalize_def,
    totalPowerScale_eq_div_frobenius, totalPowerScale_eq_div_frobenius]
  have hEst := norm_real_smul_sub_real_smul_le (c / ‖W₁‖) (c / ‖W₂‖) W₁ W₂
  have hTerm1 : |c / ‖W₁‖| * ‖W₁ - W₂‖ ≤ (c / m) * ‖W₁ - W₂‖ := by
    rw [abs_of_nonneg (div_nonneg hc hW₁_pos.le)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hc hm hW₁_ge) (norm_nonneg _)
  have hTerm2 : |c / ‖W₁‖ - c / ‖W₂‖| * ‖W₂‖ ≤ (c / m) * ‖W₁ - W₂‖ := by
    have hEq : c / ‖W₁‖ - c / ‖W₂‖ = c * ((‖W₂‖ - ‖W₁‖) / (‖W₁‖ * ‖W₂‖)) := by
      field_simp
    rw [hEq, abs_mul, abs_of_nonneg hc, abs_div,
      abs_of_pos (mul_pos hW₁_pos hW₂_pos)]
    have hCancel : c * (|‖W₂‖ - ‖W₁‖| / (‖W₁‖ * ‖W₂‖)) * ‖W₂‖ =
        (c / ‖W₁‖) * |‖W₂‖ - ‖W₁‖| := by
      field_simp
    rw [hCancel]
    have hNormDiff : |‖W₂‖ - ‖W₁‖| ≤ ‖W₁ - W₂‖ := by
      simpa only [norm_sub_rev] using abs_norm_sub_norm_le W₂ W₁
    exact mul_le_mul (div_le_div_of_nonneg_left hc hm hW₁_ge) hNormDiff
      (abs_nonneg _) (div_nonneg hc hm.le)
  calc ‖((c / ‖W₁‖ : ℝ) : ℂ) • W₁ - ((c / ‖W₂‖ : ℝ) : ℂ) • W₂‖
      ≤ |c / ‖W₁‖| * ‖W₁ - W₂‖ + |c / ‖W₁‖ - c / ‖W₂‖| * ‖W₂‖ := hEst
    _ ≤ (c / m) * ‖W₁ - W₂‖ + (c / m) * ‖W₁ - W₂‖ := add_le_add hTerm1 hTerm2
    _ = (2 * c / m) * ‖W₁ - W₂‖ := by ring

private lemma rowNormSq_le_frobenius_sq {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (t : Fin T) :
    antennaPowerSq W t ≤ ‖W‖ ^ 2 := by
  rw [← sum_antennaPowerSq_eq_frobenius_sq]
  exact Finset.single_le_sum (fun t' _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    (Finset.mem_univ t)

private lemma sqrt_antennaPowerSq_sub_le {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₁ W₂ : Matrix (Fin T) ιL ℂ) (t : Fin T) :
    Real.sqrt (antennaPowerSq W₁ t) ≤
      Real.sqrt (antennaPowerSq W₂ t) + ‖W₁ - W₂‖ := by
  let rowVec : Matrix (Fin T) ιL ℂ → PiLp 2 (fun _ : ιL ↦ ℂ) :=
    fun W ↦ WithLp.toLp 2 (W t)
  have hNorm : ∀ W, ‖rowVec W‖ = Real.sqrt (antennaPowerSq W t) := by
    intro W
    rw [PiLp.norm_eq_of_L2]
    simp only [rowVec, antennaPowerSq_apply, Complex.normSq_eq_norm_sq]
  have hLin : rowVec W₁ = rowVec W₂ + rowVec (W₁ - W₂) := by
    ext l
    simp [rowVec]
  have hTri : ‖rowVec W₁‖ ≤ ‖rowVec W₂‖ + ‖rowVec (W₁ - W₂)‖ := by
    rw [hLin]
    exact norm_add_le _ _
  have hLe : ‖rowVec (W₁ - W₂)‖ ≤ ‖W₁ - W₂‖ := by
    rw [hNorm]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, rowNormSq_le_frobenius_sq (W₁ - W₂) t⟩
  rw [hNorm, hNorm] at hTri
  linarith

private lemma abs_sqrt_maxAntennaPowerSq_sub_le {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₁ W₂ : Matrix (Fin T) ιL ℂ) :
    |Real.sqrt (maxAntennaPowerSq W₁) - Real.sqrt (maxAntennaPowerSq W₂)| ≤ ‖W₁ - W₂‖ := by
  have hOne : ∀ A B : Matrix (Fin T) ιL ℂ,
      Real.sqrt (maxAntennaPowerSq A) ≤ Real.sqrt (maxAntennaPowerSq B) + ‖A - B‖ := by
    intro A B
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (antennaPowerSq A)
    have hMaxA : maxAntennaPowerSq A = antennaPowerSq A t := ht
    have hLeB : Real.sqrt (antennaPowerSq B t) ≤ Real.sqrt (maxAntennaPowerSq B) :=
      Real.sqrt_le_sqrt (antennaPowerSq_le_maxAntennaPowerSq B t)
    rw [hMaxA]
    linarith [sqrt_antennaPowerSq_sub_le A B t]
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [hOne W₁ W₂]
  · have h21 := hOne W₂ W₁
    rw [norm_sub_rev] at h21
    linarith

private lemma frobenius_norm_le_sqrt_card_mul_max {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W : Matrix (Fin T) ιL ℂ) :
    ‖W‖ ≤ Real.sqrt T * Real.sqrt (maxAntennaPowerSq W) := by
  have hMax_nn : 0 ≤ maxAntennaPowerSq W :=
    (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).trans
      (antennaPowerSq_le_maxAntennaPowerSq W 0)
  have hSq : ‖W‖ ^ 2 ≤ (Real.sqrt T * Real.sqrt (maxAntennaPowerSq W)) ^ 2 := by
    calc ‖W‖ ^ 2
        = ∑ t : Fin T, antennaPowerSq W t := (sum_antennaPowerSq_eq_frobenius_sq W).symm
      _ ≤ ∑ _t : Fin T, maxAntennaPowerSq W :=
        Finset.sum_le_sum fun t _ ↦ antennaPowerSq_le_maxAntennaPowerSq W t
      _ = (T : ℝ) * maxAntennaPowerSq W := by simp
      _ = (Real.sqrt T * Real.sqrt (maxAntennaPowerSq W)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T), Real.sq_sqrt hMax_nn]
  calc ‖W‖
      = Real.sqrt (‖W‖ ^ 2) := (Real.sqrt_sq (norm_nonneg W)).symm
    _ ≤ Real.sqrt ((Real.sqrt T * Real.sqrt (maxAntennaPowerSq W)) ^ 2) :=
      Real.sqrt_le_sqrt hSq
    _ = Real.sqrt T * Real.sqrt (maxAntennaPowerSq W) := Real.sqrt_sq (by positivity)

/-- For `0 ≤ r < Real.sqrt (maxAntennaPowerSq W₀)`, `Metric.closedBall W₀ r` is nonempty and
`perAntennaNormalize (·) P` is Lipschitz continuous on `Metric.closedBall W₀ r`. -/
theorem perAntennaNormalize_lipschitzOnWith {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < Real.sqrt (maxAntennaPowerSq W₀)) :
    (Metric.closedBall W₀ r).Nonempty ∧
      LipschitzOnWith
        (Real.toNNReal ((1 + Real.sqrt T) * Real.sqrt (P / (T : ℝ)) /
          (Real.sqrt (maxAntennaPowerSq W₀) - r)))
        (fun W ↦ perAntennaNormalize W P)
        (Metric.closedBall W₀ r) := by
  refine ⟨⟨W₀, Metric.mem_closedBall_self hr₀⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro W₁ hW₁ W₂ hW₂
  rw [Metric.mem_closedBall, dist_eq_norm] at hW₁ hW₂
  set M₀ : ℝ := Real.sqrt (maxAntennaPowerSq W₀)
  set M₁ : ℝ := Real.sqrt (maxAntennaPowerSq W₁)
  set M₂ : ℝ := Real.sqrt (maxAntennaPowerSq W₂)
  set m : ℝ := M₀ - r
  have hm : 0 < m := sub_pos.mpr hr
  have hM₁_ge : m ≤ M₁ := by
    have h := (abs_sub_le_iff.mp (abs_sqrt_maxAntennaPowerSq_sub_le W₀ W₁)).1
    rw [norm_sub_rev] at h
    linarith
  have hM₂_ge : m ≤ M₂ := by
    have h := (abs_sub_le_iff.mp (abs_sqrt_maxAntennaPowerSq_sub_le W₀ W₂)).1
    rw [norm_sub_rev] at h
    linarith
  have hM₁_pos : 0 < M₁ := hm.trans_le hM₁_ge
  have hM₂_pos : 0 < M₂ := hm.trans_le hM₂_ge
  set c : ℝ := Real.sqrt (P / (T : ℝ))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  simp only [dist_eq_norm]
  rw [Real.coe_toNNReal _ (by positivity), perAntennaNormalize_def, perAntennaNormalize_def,
    perAntennaScale_def, perAntennaScale_def]
  change ‖((c / M₁ : ℝ) : ℂ) • W₁ - ((c / M₂ : ℝ) : ℂ) • W₂‖ ≤ _
  have hEst := norm_real_smul_sub_real_smul_le (c / M₁) (c / M₂) W₁ W₂
  have hTerm1 : |c / M₁| * ‖W₁ - W₂‖ ≤ (c / m) * ‖W₁ - W₂‖ := by
    rw [abs_of_nonneg (div_nonneg hc hM₁_pos.le)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hc hm hM₁_ge) (norm_nonneg _)
  have hTerm2 : |c / M₁ - c / M₂| * ‖W₂‖ ≤ (Real.sqrt T * c / m) * ‖W₁ - W₂‖ := by
    have hEq : c / M₁ - c / M₂ = c * ((M₂ - M₁) / (M₁ * M₂)) := by field_simp
    rw [hEq, abs_mul, abs_of_nonneg hc, abs_div, abs_of_pos (mul_pos hM₁_pos hM₂_pos)]
    have hW₂_le : ‖W₂‖ ≤ Real.sqrt T * M₂ := frobenius_norm_le_sqrt_card_mul_max W₂
    have hProd : c * (|M₂ - M₁| / (M₁ * M₂)) * ‖W₂‖ ≤
        c * (|M₂ - M₁| / (M₁ * M₂)) * (Real.sqrt T * M₂) :=
      mul_le_mul_of_nonneg_left hW₂_le (by positivity)
    have hCancel : c * (|M₂ - M₁| / (M₁ * M₂)) * (Real.sqrt T * M₂) =
        Real.sqrt T * (c / M₁) * |M₂ - M₁| := by
      field_simp
    rw [hCancel] at hProd
    have hMDiff : |M₂ - M₁| ≤ ‖W₁ - W₂‖ := by
      simpa only [norm_sub_rev] using abs_sqrt_maxAntennaPowerSq_sub_le W₂ W₁
    have hBound : Real.sqrt T * (c / M₁) * |M₂ - M₁| ≤
        Real.sqrt T * (c / m) * ‖W₁ - W₂‖ :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc hm hM₁_ge)
          (Real.sqrt_nonneg T))
        hMDiff (abs_nonneg _) (by positivity)
    exact hProd.trans (hBound.trans_eq (by ring))
  calc ‖((c / M₁ : ℝ) : ℂ) • W₁ - ((c / M₂ : ℝ) : ℂ) • W₂‖
      ≤ |c / M₁| * ‖W₁ - W₂‖ + |c / M₁ - c / M₂| * ‖W₂‖ := hEst
    _ ≤ (c / m) * ‖W₁ - W₂‖ + (Real.sqrt T * c / m) * ‖W₁ - W₂‖ :=
      add_le_add hTerm1 hTerm2
    _ = ((1 + Real.sqrt T) * c / m) * ‖W₁ - W₂‖ := by ring

/-- Preservation of `=O[l] g` under `totalPowerNormalize (·) P` near a nonzero limit `W₀`. -/
theorem totalPowerNormalize_comp_sub_isBigO {α : Type*} {l : Filter α}
    {ιL : Type*} [Fintype ιL] {T : ℕ}
    {W : α → Matrix (Fin T) ιL ℂ} {W₀ : Matrix (Fin T) ιL ℂ} (hW₀ : W₀ ≠ 0)
    {P : ℝ} (hP : 0 ≤ P) {g : α → ℝ}
    (hO : (fun x ↦ W x - W₀) =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun x ↦ totalPowerNormalize (W x) P - totalPowerNormalize W₀ P) =O[l] g := by
  have hLim : Tendsto W l (𝓝 W₀) :=
    tendsto_sub_nhds_zero_iff.mp (hO.trans_tendsto hg)
  have hNormPos : 0 < ‖W₀‖ := norm_pos_iff.mpr hW₀
  have hLip := (totalPowerNormalize_lipschitzOnWith W₀ P
    (half_pos hNormPos).le (half_lt_self hNormPos)).2
  have hBall : ∀ᶠ x in l, W x ∈ Metric.closedBall W₀ (‖W₀‖ / 2) :=
    hLim (Metric.closedBall_mem_nhds W₀ (half_pos hNormPos))
  have hW₀_mem : W₀ ∈ Metric.closedBall W₀ (‖W₀‖ / 2) :=
    Metric.mem_closedBall_self (half_pos hNormPos).le
  have hPow : ‖totalPowerNormalize W₀ P‖ ^ 2 = P := by
    rw [totalPowerNormalize_def]
    exact totalPowerScale_smul_normSq_eq hW₀ hP
  have hSqrtP : Real.sqrt P = ‖totalPowerNormalize W₀ P‖ := by
    conv_lhs => rw [← hPow, Real.sqrt_sq (norm_nonneg _)]
  have hSubO : (fun x ↦ totalPowerNormalize (W x) P - totalPowerNormalize W₀ P) =O[l]
      fun x ↦ W x - W₀ := by
    rw [isBigO_iff]
    have hDen : 0 < ‖W₀‖ - ‖W₀‖ / 2 := sub_pos.mpr (half_lt_self hNormPos)
    refine ⟨2 * ‖totalPowerNormalize W₀ P‖ / (‖W₀‖ - ‖W₀‖ / 2), ?_⟩
    filter_upwards [hBall] with x hx
    have hDist := hLip.dist_le_mul (W x) hx W₀ hW₀_mem
    simp only [dist_eq_norm] at hDist
    rw [Real.coe_toNNReal _ (div_nonneg (by positivity) hDen.le), hSqrtP] at hDist
    exact hDist
  exact hSubO.trans hO

/-- Preservation of `=O[l] g` under `perAntennaNormalize (·) P` near a nonzero limit `W₀`. -/
theorem perAntennaNormalize_comp_sub_isBigO {α : Type*} {l : Filter α}
    {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    {W : α → Matrix (Fin T) ιL ℂ} {W₀ : Matrix (Fin T) ιL ℂ} (hW₀ : W₀ ≠ 0)
    {P : ℝ} (hP : 0 ≤ P) {g : α → ℝ}
    (hO : (fun x ↦ W x - W₀) =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun x ↦ perAntennaNormalize (W x) P - perAntennaNormalize W₀ P) =O[l] g := by
  have hLim : Tendsto W l (𝓝 W₀) :=
    tendsto_sub_nhds_zero_iff.mp (hO.trans_tendsto hg)
  have hMPos : 0 < Real.sqrt (maxAntennaPowerSq W₀) :=
    Real.sqrt_pos.mpr ((maxAntennaPowerSq_pos_iff W₀).mpr hW₀)
  have hLip := (perAntennaNormalize_lipschitzOnWith W₀ P
    (half_pos hMPos).le (half_lt_self hMPos)).2
  have hBall : ∀ᶠ x in l, W x ∈ Metric.closedBall W₀ (Real.sqrt (maxAntennaPowerSq W₀) / 2) :=
    hLim (Metric.closedBall_mem_nhds W₀ (half_pos hMPos))
  have hW₀_mem : W₀ ∈ Metric.closedBall W₀ (Real.sqrt (maxAntennaPowerSq W₀) / 2) :=
    Metric.mem_closedBall_self (half_pos hMPos).le
  have hMaxEq : maxAntennaPowerSq (perAntennaNormalize W₀ P) = P / (T : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [maxAntennaPowerSq_def, Finset.sup'_le_iff]
      intro t _
      exact (hasPerAntennaPower_iff (perAntennaNormalize W₀ P) P).mp
        (hasPerAntennaPower_perAntennaNormalize W₀ hP) t
    · obtain ⟨t, ht⟩ := exists_antennaPowerSq_perAntennaScale_smul_eq hW₀ hP
      rw [← perAntennaNormalize_def] at ht
      exact ht ▸ antennaPowerSq_le_maxAntennaPowerSq (perAntennaNormalize W₀ P) t
  have hSqrtPT : Real.sqrt (P / (T : ℝ)) =
      Real.sqrt (maxAntennaPowerSq (perAntennaNormalize W₀ P)) := by
    conv_lhs => rw [← hMaxEq]
  have hSubO : (fun x ↦ perAntennaNormalize (W x) P - perAntennaNormalize W₀ P) =O[l]
      fun x ↦ W x - W₀ := by
    rw [isBigO_iff]
    have hDen : 0 < Real.sqrt (maxAntennaPowerSq W₀) - Real.sqrt (maxAntennaPowerSq W₀) / 2 :=
      sub_pos.mpr (half_lt_self hMPos)
    refine ⟨(1 + Real.sqrt T) * Real.sqrt (maxAntennaPowerSq (perAntennaNormalize W₀ P)) /
      (Real.sqrt (maxAntennaPowerSq W₀) - Real.sqrt (maxAntennaPowerSq W₀) / 2), ?_⟩
    filter_upwards [hBall] with x hx
    have hDist := hLip.dist_le_mul (W x) hx W₀ hW₀_mem
    simp only [dist_eq_norm] at hDist
    rw [Real.coe_toNNReal _ (div_nonneg (by positivity) hDen.le), hSqrtPT] at hDist
    exact hDist
  exact hSubO.trans hO

end NormalizationLipschitz

end Papers.arxiv_2107_00853
