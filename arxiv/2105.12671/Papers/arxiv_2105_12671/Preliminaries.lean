module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candice Marshall, Asamoah Nkwanta,
   "Constructing Pseudo-involutions in the Riordan Group", arXiv:2105.12671,
   https://arxiv.org/abs/2105.12671. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2105_12671.Defs

import Mathlib.Tactic.FinCases

/-!
# Preliminaries on Riordan Matrices and Pseudo-Involutions

This module formalizes Section 2 of Marshall and Nkwanta (`arXiv:2105.12671`), covering the
column-generating-function characterization of Riordan matrices, Pascal's matrix, the Fundamental
Theorem of the Riordan Group, Riordan multiplication and inversion, the `A`- and `Z`-sequence
characterization (including counterexamples to both directions of the literal statement and the
sharp repair), the production matrix, and the inverse formula for pseudo-involutions.

## Main declarations

- **Definition 1 & Example 2**: `definition1_riordanArray`, `pascalMatrix`,
  `example2_pascal_g`, `example2_pascal_f`, `example2_pascal_entry`.
- **Theorems 3 & 4**: `theorem3_fundamental`, `theorem4_mul_toMatrix`, `theorem4_mul_g`,
  `theorem4_mul_f`, `theorem4_one`, `theorem4_inv_g`, `theorem4_inv_f`.
- **Theorem 5 & production matrix**: `tsum_aSeq_recurrence_eq_sum`, `tsum_zSeq_recurrence_eq_sum`,
  `theorem5_forward_counterexample`, `theorem5_backward_counterexample`, `theorem5_repaired`,
  `rowShift`, `productionMatrix`, `productionMatrix_col_zero`, `productionMatrix_col_succ`.
- **Proposition 9 & Example 10**: `signMatrix_mul_entry`, `mul_signMatrix_entry`,
  `proposition9_inv_eq`, `proposition9_inv_entry`, `pascal_isPseudoInvolution`,
  `example10_inv_pascal_entry`, `example10_inv_pascal_leadPrincipal`.
-/

public section

namespace Papers.arxiv_2105_12671

open Combinatorics PowerSeries
open scoped BigOperators

/-! ### 1. Definition 1 and Example 2 -/

/-- The constant coefficient of `D.g` is nonzero for any complex Riordan matrix `D`. -/
theorem definition1_constantCoeff_g_ne_zero (D : RiordanArray ℂ) :
    PowerSeries.constantCoeff D.g ≠ 0 :=
  D.isUnit_constantCoeff_g.ne_zero

/-- The constant coefficient of `D.f` vanishes for any complex Riordan matrix `D`. -/
theorem definition1_constantCoeff_f (D : RiordanArray ℂ) :
    PowerSeries.constantCoeff D.f = 0 :=
  D.constantCoeff_f

/-- The linear coefficient of `D.f` is nonzero for any complex Riordan matrix `D`. -/
theorem definition1_coeff_one_f_ne_zero (D : RiordanArray ℂ) :
    PowerSeries.coeff 1 D.f ≠ 0 :=
  D.isUnit_coeff_one_f.ne_zero

/-- The generating function of the `k`-th column of a complex Riordan matrix `D` is
`D.g * D.f ^ k`. -/
theorem definition1_column_gf (D : RiordanArray ℂ) (k : ℕ) :
    PowerSeries.mk (fun n ↦ D.entry n k) = D.g * D.f ^ k := by
  ext n
  rw [PowerSeries.coeff_mk, RiordanArray.entry_def]

/-- Combined statement of the defining properties of a complex Riordan matrix. -/
theorem definition1_riordanArray (D : RiordanArray ℂ) :
    PowerSeries.constantCoeff D.g ≠ 0 ∧
      PowerSeries.constantCoeff D.f = 0 ∧
      PowerSeries.coeff 1 D.f ≠ 0 ∧
      ∀ k : ℕ, PowerSeries.mk (fun n ↦ D.entry n k) = D.g * D.f ^ k :=
  ⟨definition1_constantCoeff_g_ne_zero D, definition1_constantCoeff_f D,
    definition1_coeff_one_f_ne_zero D, definition1_column_gf D⟩

/-- The complex Pascal Riordan matrix `P = (1 / (1 - z), z / (1 - z))`. -/
noncomputable def pascalMatrix : RiordanArray ℂ :=
  RiordanArray.pascal ℂ

/-- Unfolding identity for `pascalMatrix`. -/
theorem pascalMatrix_def : pascalMatrix = RiordanArray.pascal ℂ := by
  rfl

/-- First generating series of the Pascal Riordan matrix. -/
theorem example2_pascal_g : pascalMatrix.g = invOneSubX ℂ := by
  rw [pascalMatrix_def, RiordanArray.pascal_g]

/-- Generating series identity `g(z) * (1 - z) = 1` for the Pascal Riordan matrix. -/
theorem example2_pascal_g_mul : pascalMatrix.g * (1 - X) = 1 := by
  rw [example2_pascal_g, invOneSubX_mul_one_sub_X]

/-- Second generating series of the Pascal Riordan matrix. -/
theorem example2_pascal_f : pascalMatrix.f = X * invOneSubX ℂ := by
  rw [pascalMatrix_def, RiordanArray.pascal_f]

/-- Generating series identity `f(z) * (1 - z) = z` for the Pascal Riordan matrix. -/
theorem example2_pascal_f_mul : pascalMatrix.f * (1 - X) = X := by
  rw [example2_pascal_f, mul_assoc, invOneSubX_mul_one_sub_X, mul_one]

/-- The `(n, k)` entry of the Pascal Riordan matrix is the binomial coefficient `C(n, k)`. -/
theorem example2_pascal_entry (n k : ℕ) : pascalMatrix.entry n k = (n.choose k : ℂ) := by
  rw [pascalMatrix_def, RiordanArray.pascal_entry]

/-! ### 2. Theorems 3 and 4: Fundamental Theorem and Riordan Group Operations -/

/-- Fundamental Theorem of the Riordan Group: applying `L = (g, f)` to the coefficient sequence
of `h(z)` yields the generating function `g(z) * h(f(z))`. -/
theorem theorem3_fundamental (L : RiordanArray ℂ) (h : ℂ⟦X⟧) :
    L.g * h.subst L.f =
      PowerSeries.mk (fun n ↦ ∑ k ∈ Finset.range (n + 1), L.entry n k * PowerSeries.coeff k h) := by
  rw [← L.mk_ltMulVec_toMatrix h]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Matrix.ltMulVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RiordanArray.toMatrix_apply]

/-- Matrix representation of the product of two complex Riordan matrices. -/
theorem theorem4_mul_toMatrix (L N : RiordanArray ℂ) :
    (L * N).toMatrix = L.toMatrix.ltMul N.toMatrix :=
  RiordanArray.toMatrix_mul L N

/-- Entrywise row-by-column product formula for two complex Riordan matrices. -/
theorem theorem4_mul_entry (L N : RiordanArray ℂ) (n k : ℕ) :
    (L * N).entry n k = ∑ j ∈ Finset.range (n + 1), L.entry n j * N.entry j k := by
  rw [← RiordanArray.toMatrix_apply, theorem4_mul_toMatrix, Matrix.ltMul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RiordanArray.toMatrix_apply, RiordanArray.toMatrix_apply]

/-- First generating series of the product `L * N`. -/
theorem theorem4_mul_g (L N : RiordanArray ℂ) :
    (L * N).g = L.g * N.g.subst L.f :=
  RiordanArray.mul_g L N

/-- Second generating series of the product `L * N`. -/
theorem theorem4_mul_f (L N : RiordanArray ℂ) :
    (L * N).f = N.f.subst L.f :=
  RiordanArray.mul_f L N

/-- Generating pair `(1, z)` of the identity element of the Riordan group. -/
theorem theorem4_one : (1 : RiordanArray ℂ).g = 1 ∧ (1 : RiordanArray ℂ).f = X :=
  ⟨RiordanArray.one_g, RiordanArray.one_f⟩

/-- First generating series of the inverse `L⁻¹` in the Riordan group. -/
theorem theorem4_inv_g (L : RiordanArray ℂ) :
    L⁻¹.g = Ring.inverse (L.g.subst L⁻¹.f) := by
  have hu : IsUnit (L.g.subst L⁻¹.f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RiordanArray.inv_f]
    exact L.isUnit_constantCoeff_g_subst_inv
  have h1 : L⁻¹.g * L.g.subst L⁻¹.f = 1 := L.inv_g_mul_subst_inv
  exact hu.mul_right_cancel (h1.trans (Ring.inverse_mul_cancel _ hu).symm)

/-- Second generating series of the inverse `L⁻¹` in the Riordan group. -/
theorem theorem4_inv_f (L : RiordanArray ℂ) :
    L⁻¹.f = L.f.substInvOfIsUnit L.isUnit_coeff_one_f :=
  RiordanArray.inv_f L

/-! ### 3. Theorem 5: `A`- and `Z`-Sequences (Erratum Counterexamples & Repair) -/

/-- For a lower-triangular matrix `L`, the infinite `A`-sequence sum collapses to a finite sum
over `j ∈ Finset.range (n - k + 1)`. -/
theorem tsum_aSeq_recurrence_eq_sum {L : Matrix ℕ ℕ ℂ} (hL : L.IsLowerTriangular)
    (A : ℕ → ℂ) (n k : ℕ) :
    (∑' j : ℕ, A j * L n (k + j)) = ∑ j ∈ Finset.range (n - k + 1), A j * L n (k + j) := by
  refine tsum_eq_sum fun j hj ↦ ?_
  simp only [Finset.mem_range, not_lt] at hj
  have hlt : n < k + j := by omega
  rw [hL (OrderDual.toDual_lt_toDual.mpr hlt), mul_zero]

/-- For a lower-triangular matrix `L`, the infinite `Z`-sequence sum collapses to a finite sum
over `j ∈ Finset.range (n + 1)`. -/
theorem tsum_zSeq_recurrence_eq_sum {L : Matrix ℕ ℕ ℂ} (hL : L.IsLowerTriangular)
    (Z : ℕ → ℂ) (n : ℕ) :
    (∑' j : ℕ, Z j * L n j) = ∑ j ∈ Finset.range (n + 1), Z j * L n j := by
  refine tsum_eq_sum fun j hj ↦ ?_
  simp only [Finset.mem_range, not_lt] at hj
  rw [hL (OrderDual.toDual_lt_toDual.mpr hj), mul_zero]

/-- Counterexample to the forward direction of the literal Theorem 5 statement: the identity
Riordan matrix `I = (1, z)` is a Riordan matrix, yet no sequences `A, Z` with `A 0 ≠ 0` and
`Z 0 ≠ 0` satisfy both recurrences (since `l_{1,0} = 0` and `l_{0,0} = 1` force `z_0 = 0`). -/
theorem theorem5_forward_counterexample :
    let L : Matrix ℕ ℕ ℂ := (1 : RiordanArray ℂ).toMatrix
    (∃ D : RiordanArray ℂ, D.toMatrix = L) ∧
      ¬ ∃ A Z : ℕ → ℂ, A 0 ≠ 0 ∧ Z 0 ≠ 0 ∧
        (∀ n k : ℕ, L (n + 1) (k + 1) = ∑' j : ℕ, A j * L n (k + j)) ∧
        (∀ n : ℕ, L (n + 1) 0 = ∑' j : ℕ, Z j * L n j) := by
  refine ⟨⟨1, rfl⟩, ?_⟩
  rintro ⟨A, Z, _, hZ0, _, hZrec⟩
  have h0 := hZrec 0
  rw [tsum_zSeq_recurrence_eq_sum (1 : RiordanArray ℂ).isLowerTriangular_toMatrix,
    Finset.sum_range_succ, Finset.sum_range_zero, RiordanArray.toMatrix_one] at h0
  have h10 : (1 : Matrix ℕ ℕ ℂ) 1 0 = 0 := by simp
  have h00 : (1 : Matrix ℕ ℕ ℂ) 0 0 = 1 := by simp
  rw [h10, h00, mul_one, zero_add] at h0
  exact hZ0 h0.symm

/-- Counterexample to the backward direction of the literal Theorem 5 statement: the zero matrix
is lower triangular and satisfies both recurrences with `A = Z = 1` (`A 0 ≠ 0`, `Z 0 ≠ 0`), yet
is not a Riordan matrix because `l_{0,0} = 0`. -/
theorem theorem5_backward_counterexample :
    let L : Matrix ℕ ℕ ℂ := 0
    L.IsLowerTriangular ∧
      (∃ A Z : ℕ → ℂ, A 0 ≠ 0 ∧ Z 0 ≠ 0 ∧
        (∀ n k : ℕ, L (n + 1) (k + 1) = ∑' j : ℕ, A j * L n (k + j)) ∧
        (∀ n : ℕ, L (n + 1) 0 = ∑' j : ℕ, Z j * L n j)) ∧
      ¬ ∃ D : RiordanArray ℂ, D.toMatrix = L := by
  refine ⟨?_, ⟨fun _ ↦ 1, fun _ ↦ 1, one_ne_zero, one_ne_zero, ?_, ?_⟩, ?_⟩
  · intro i j _
    rfl
  · intro n k
    simp
  · intro n
    simp
  · rintro ⟨D, hD⟩
    have h00 : D.entry 0 0 = 0 := by
      have := congrFun (congrFun hD 0) 0
      simpa [RiordanArray.toMatrix_apply] using this
    exact (D.isUnit_entry_diag 0).ne_zero h00

/-- Sharp repaired characterization of complex Riordan matrices via `A`- and `Z`-sequences:
a lower-triangular matrix `L` is a Riordan matrix if and only if `L 0 0 ≠ 0` and there exist
sequences `A, Z` with `A 0 ≠ 0` (without requiring `Z 0 ≠ 0`) satisfying the two recurrences. -/
theorem theorem5_repaired {L : Matrix ℕ ℕ ℂ} (hL : L.IsLowerTriangular) :
    (∃ D : RiordanArray ℂ, D.toMatrix = L) ↔
      L 0 0 ≠ 0 ∧ ∃ A Z : ℕ → ℂ, A 0 ≠ 0 ∧
        (∀ n k : ℕ, L (n + 1) (k + 1) = ∑' j : ℕ, A j * L n (k + j)) ∧
        (∀ n : ℕ, L (n + 1) 0 = ∑' j : ℕ, Z j * L n j) := by
  constructor
  · rintro ⟨D, rfl⟩
    have hc : PowerSeries.constantCoeff D.g ≠ 0 := D.isUnit_constantCoeff_g.ne_zero
    have hL0 : D.toMatrix 0 0 ≠ 0 := by
      rw [RiordanArray.toMatrix_apply, D.entry_diag 0, pow_zero, mul_one]
      exact hc
    let c : ℂ := PowerSeries.constantCoeff D.g
    let D₀ : RiordanArray ℂ :=
      { g := PowerSeries.C c⁻¹ * D.g
        f := D.f
        isUnit_constantCoeff_g := by
          simp [c, inv_mul_cancel₀ hc]
        constantCoeff_f := D.constantCoeff_f
        isUnit_coeff_one_f := D.isUnit_coeff_one_f }
    have hD₀_norm : D₀.IsNormalized := by
      rw [RiordanArray.isNormalized_iff]
      simp [D₀, c, inv_mul_cancel₀ hc]
    have hD_entry : ∀ n k : ℕ, D.entry n k = c * D₀.entry n k := by
      intro n k
      rw [RiordanArray.entry_def, RiordanArray.entry_def]
      change PowerSeries.coeff n (D.g * D.f ^ k) =
        c * PowerSeries.coeff n (PowerSeries.C c⁻¹ * D.g * D.f ^ k)
      rw [mul_assoc, PowerSeries.coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    refine ⟨hL0, D.aSeq, D₀.zSeq hD₀_norm, ?_, ?_, ?_⟩
    · rw [D.aSeq_zero]
      exact D.isUnit_coeff_one_f.ne_zero
    · intro n k
      rw [tsum_aSeq_recurrence_eq_sum D.isLowerTriangular_toMatrix]
      simpa only [RiordanArray.toMatrix_apply] using D.entry_succ_succ_eq_sum_aSeq n k
    · intro n
      rw [tsum_zSeq_recurrence_eq_sum D.isLowerTriangular_toMatrix]
      simp only [RiordanArray.toMatrix_apply]
      rw [hD_entry (n + 1) 0, D₀.entry_succ_zero_eq_sum_zSeq hD₀_norm n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hD_entry n j]
      ring
  · rintro ⟨hL0, A, Z, hA0, hArec, hZrec⟩
    let M : Matrix ℕ ℕ ℂ := (L 0 0)⁻¹ • L
    have hM_lt : M.IsLowerTriangular := by
      intro i j hij
      simp [M, hL hij]
    have hM0 : M 0 0 = 1 := by
      simp [M, inv_mul_cancel₀ hL0]
    have hMA : ∀ n k : ℕ,
        M (n + 1) (k + 1) = ∑ j ∈ Finset.range (n - k + 1), A j * M n (k + j) := by
      intro n k
      have h := hArec n k
      rw [tsum_aSeq_recurrence_eq_sum hL] at h
      simp only [M, Matrix.smul_apply, smul_eq_mul, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hMZ : ∀ n : ℕ, M (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), Z j * M n j := by
      intro n
      have h := hZrec n
      rw [tsum_zSeq_recurrence_eq_sum hL] at h
      simp only [M, Matrix.smul_apply, smul_eq_mul, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    obtain ⟨D₀, ⟨hD₀_mat, _⟩, _⟩ :=
      RiordanArray.existsUnique_normalized_of_aSeq_zSeq_recurrence hM_lt hM0
        (isUnit_iff_ne_zero.mpr hA0) hMZ hMA
    let D : RiordanArray ℂ :=
      { g := PowerSeries.C (L 0 0) * D₀.g
        f := D₀.f
        isUnit_constantCoeff_g := by
          rw [map_mul, PowerSeries.constantCoeff_C]
          exact (isUnit_iff_ne_zero.mpr hL0).mul D₀.isUnit_constantCoeff_g
        constantCoeff_f := D₀.constantCoeff_f
        isUnit_coeff_one_f := D₀.isUnit_coeff_one_f }
    refine ⟨D, ?_⟩
    ext n k
    rw [RiordanArray.toMatrix_apply, RiordanArray.entry_def]
    change PowerSeries.coeff n (PowerSeries.C (L 0 0) * D₀.g * D₀.f ^ k) = L n k
    rw [mul_assoc, PowerSeries.coeff_C_mul, ← RiordanArray.entry_def, ← RiordanArray.toMatrix_apply,
      hD₀_mat]
    simp [M, mul_inv_cancel_left₀ hL0]

/-! ### 4. Production Matrix of a Riordan Array -/

/-- Matrix obtained by deleting the first row (`n = 0`) of an infinite matrix `M`. -/
def rowShift {R : Type*} (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ M (n + 1) k

/-- Unfolding identity for `rowShift`. -/
theorem rowShift_def {R : Type*} (M : Matrix ℕ ℕ R) :
    rowShift M = Matrix.of fun n k ↦ M (n + 1) k := by
  rfl

/-- Entry evaluation for `rowShift`. -/
@[simp]
theorem rowShift_apply {R : Type*} (M : Matrix ℕ ℕ R) (n k : ℕ) :
    rowShift M n k = M (n + 1) k := by
  rfl

/-- The production matrix `P = D⁻¹ * \bar{D}` of a complex Riordan matrix `D`, where `\bar{D}`
is `D` with its first row removed. -/
noncomputable def productionMatrix (D : RiordanArray ℂ) : Matrix ℕ ℕ ℂ :=
  D⁻¹.toMatrix.ltMul (rowShift D.toMatrix)

/-- Unfolding identity for `productionMatrix`. -/
theorem productionMatrix_def (D : RiordanArray ℂ) :
    productionMatrix D = D⁻¹.toMatrix.ltMul (rowShift D.toMatrix) := by
  rfl

/-- Defining relation `D * P = \bar{D}` for the production matrix `P = productionMatrix D`. -/
theorem toMatrix_ltMul_productionMatrix (D : RiordanArray ℂ) :
    D.toMatrix.ltMul (productionMatrix D) = rowShift D.toMatrix := by
  rw [productionMatrix_def, ← Matrix.IsLowerTriangular.ltMul_assoc D⁻¹.isLowerTriangular_toMatrix,
    RiordanArray.toMatrix_mul_inv, Matrix.IsLowerTriangular.one_ltMul]

private theorem productionMatrix_eq_explicit (D : RiordanArray ℂ) (hD : D.IsNormalized) :
    productionMatrix D =
      Matrix.of fun n k ↦
        match k with
        | 0 => D.zSeq hD n
        | k + 1 => if k ≤ n then D.aSeq (n - k) else 0 := by
  let Q : Matrix ℕ ℕ ℂ :=
    Matrix.of fun n k ↦
      match k with
      | 0 => D.zSeq hD n
      | k + 1 => if k ≤ n then D.aSeq (n - k) else 0
  have hDQ : D.toMatrix.ltMul Q = rowShift D.toMatrix := by
    ext n k
    rw [Matrix.ltMul_apply, rowShift_apply, RiordanArray.toMatrix_apply]
    cases k with
    | zero =>
      rw [D.entry_succ_zero_eq_sum_zSeq hD n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Q, RiordanArray.toMatrix_apply, mul_comm]
    | succ k =>
      by_cases hkn : k ≤ n
      · rw [D.entry_succ_succ_eq_sum_aSeq n k]
        have hsplit :
            ∑ j ∈ Finset.range (n + 1), D.toMatrix n j * Q j (k + 1) =
              ∑ j ∈ Finset.Ico k (n + 1), D.entry n j * D.aSeq (j - k) := by
          have hsub : Finset.Ico k (n + 1) ⊆ Finset.range (n + 1) := by
            intro j hj
            simp only [Finset.mem_Ico] at hj
            exact Finset.mem_range.mpr hj.2
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_Ico] at hj
            simp [Q, hj.1, RiordanArray.toMatrix_apply]
          · intro j hj1 hj2
            simp only [Finset.mem_range] at hj1
            simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj2
            have hlt : ¬ k ≤ j := by omega
            simp [Q, hlt]
        rw [hsplit]
        refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          simp only [Finset.mem_Ico] at ha hb
          omega
        · intro m hm
          simp only [Finset.mem_range] at hm
          exact ⟨k + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          rw [show k + (j - k) = j by omega, mul_comm]
      · have hlt : n + 1 < k + 1 := by omega
        rw [D.entry_eq_zero_of_lt hlt]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_range] at hj
        have hkj : ¬ k ≤ j := by omega
        simp [Q, hkj]
  rw [productionMatrix_def, ← hDQ,
    ← Matrix.IsLowerTriangular.ltMul_assoc D.isLowerTriangular_toMatrix,
    RiordanArray.toMatrix_inv_mul, Matrix.IsLowerTriangular.one_ltMul]

/-- Column `0` of the production matrix of a normalized Riordan array `D` is its `Z`-sequence. -/
theorem productionMatrix_col_zero (D : RiordanArray ℂ) (hD : D.IsNormalized) (n : ℕ) :
    productionMatrix D n 0 = D.zSeq hD n := by
  rw [productionMatrix_eq_explicit D hD]
  rfl

/-- Column `k + 1` of the production matrix of a normalized Riordan array `D` is the shifted
`A`-sequence `a_{n - k}` for `k ≤ n` and `0` for `n < k`. -/
theorem productionMatrix_col_succ (D : RiordanArray ℂ) (hD : D.IsNormalized) (n k : ℕ) :
    productionMatrix D n (k + 1) = if k ≤ n then D.aSeq (n - k) else 0 := by
  rw [productionMatrix_eq_explicit D hD]
  rfl

/-! ### 5. Proposition 9 and Example 10: Inverse of a Pseudo-Involution -/

section PseudoInvolutionInverse

variable {R : Type*} [CommRing R]

/-- Left multiplication by `M = (1, -z)` multiplies row `n` by `(-1)^n`. -/
theorem signMatrix_mul_entry (A : RiordanArray R) (n k : ℕ) :
    (signMatrix R * A).entry n k = (-1 : R) ^ n * A.entry n k := by
  rw [← RiordanArray.toMatrix_apply, RiordanArray.toMatrix_mul, Matrix.ltMul_apply]
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  rw [Finset.sum_eq_single n]
  · simp [RiordanArray.toMatrix_apply]
  · intro j _ hne
    have hne' : n ≠ j := hne.symm
    simp [RiordanArray.toMatrix_apply, hne']
  · intro hn
    exact absurd hmem hn

/-- Right multiplication by `M = (1, -z)` multiplies column `k` by `(-1)^k`. -/
theorem mul_signMatrix_entry (A : RiordanArray R) (n k : ℕ) :
    (A * signMatrix R).entry n k = (-1 : R) ^ k * A.entry n k := by
  rw [RiordanArray.entry_def, mul_signMatrix_g, mul_signMatrix_f]
  have hpow : (-A.f) ^ k = PowerSeries.C ((-1 : R) ^ k) * A.f ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
  rw [hpow, ← mul_assoc, mul_comm A.g, mul_assoc, PowerSeries.coeff_C_mul, RiordanArray.entry_def]

/-- Proposition 9: if `A` is a pseudo-involution in the Riordan group, then `A⁻¹ = M * A * M`. -/
theorem proposition9_inv_eq {A : RiordanArray R} (hA : IsPseudoInvolution A) :
    A⁻¹ = signMatrix R * A * signMatrix R := by
  rw [isPseudoInvolution_iff] at hA
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    A * (signMatrix R * A * signMatrix R)
        = (A * signMatrix R) * (A * signMatrix R) := by simp only [mul_assoc]
    _ = 1 := hA

/-- Entrywise form of Proposition 9: for any pseudo-involution `A`, the `(n, k)` entry of `A⁻¹`
is `(-1)^(n + k) * A.entry n k`. -/
theorem proposition9_inv_entry {A : RiordanArray R} (hA : IsPseudoInvolution A) (n k : ℕ) :
    A⁻¹.entry n k = (-1 : R) ^ (n + k) * A.entry n k := by
  rw [proposition9_inv_eq hA, mul_signMatrix_entry, signMatrix_mul_entry, pow_add]
  ring

end PseudoInvolutionInverse

/-- The Pascal Riordan matrix is a pseudo-involution over any commutative ring `R`. -/
theorem pascal_isPseudoInvolution_ring (R : Type*) [CommRing R] :
    IsPseudoInvolution (RiordanArray.pascal R) := by
  have hinv : (RiordanArray.pascal R)⁻¹ =
      signMatrix R * RiordanArray.pascal R * signMatrix R := by
    apply RiordanArray.toMatrix_injective
    ext n k
    rw [RiordanArray.toMatrix_apply, RiordanArray.toMatrix_apply,
      RiordanArray.inv_pascal_entry, mul_signMatrix_entry, signMatrix_mul_entry,
      RiordanArray.pascal_entry]
    by_cases hkn : k ≤ n
    · have hadd : (-1 : R) ^ k * ((-1 : R) ^ n * (n.choose k : R)) =
          (-1 : R) ^ (n - k) * (n.choose k : R) := by
        have hpow : (-1 : R) ^ k * (-1 : R) ^ n = (-1 : R) ^ (n - k) := by
          rw [← pow_add, show k + n = (n - k) + 2 * k by omega, pow_add, pow_mul]
          simp
        rw [← mul_assoc, hpow]
      exact hadd.symm
    · have hlt : n < k := Nat.lt_of_not_ge hkn
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero, mul_zero]
  rw [isPseudoInvolution_iff]
  calc
    (RiordanArray.pascal R * signMatrix R) * (RiordanArray.pascal R * signMatrix R)
        = RiordanArray.pascal R * (signMatrix R * RiordanArray.pascal R * signMatrix R) := by
          simp only [mul_assoc]
    _ = RiordanArray.pascal R * (RiordanArray.pascal R)⁻¹ := by rw [← hinv]
    _ = 1 := mul_inv_cancel _

/-- Example 10: the complex Pascal Riordan matrix is a pseudo-involution. -/
theorem pascal_isPseudoInvolution : IsPseudoInvolution (RiordanArray.pascal ℂ) :=
  pascal_isPseudoInvolution_ring ℂ

/-- Example 10: explicit entry formula for the inverse Pascal matrix `P⁻¹`. -/
theorem example10_inv_pascal_entry (n k : ℕ) :
    (RiordanArray.pascal ℂ)⁻¹.entry n k = (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) :=
  RiordanArray.inv_pascal_entry ℂ n k

/-- Example 10: verification of the displayed `7 × 7` leading principal block of `P⁻¹`
(rows and columns `0` through `6`). -/
theorem example10_inv_pascal_leadPrincipal :
    (RiordanArray.pascal ℂ)⁻¹.leadPrincipal 6 =
      !![ 1,  0,   0,   0,  0,  0, 0;
         -1,  1,   0,   0,  0,  0, 0;
          1, -2,   1,   0,  0,  0, 0;
         -1,  3,  -3,   1,  0,  0, 0;
          1, -4,   6,  -4,  1,  0, 0;
         -1,  5, -10,  10, -5,  1, 0;
          1, -6,  15, -20, 15, -6, 1] := by
  ext i j
  rw [RiordanArray.leadPrincipal_apply, RiordanArray.inv_pascal_entry]
  fin_cases i <;> fin_cases j <;> simp [Nat.choose] <;> norm_num

end Papers.arxiv_2105_12671
