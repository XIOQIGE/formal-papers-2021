module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04100.Preliminaries

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevExterior
import PaperLib.Optimization.Qubo.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Symmetric Helper Polynomials and Chebyshev Multipliers for Direct Set Cover Certification

First part of the Appendix A (``) direct Set Cover sum-of-squares
construction from Kurpisz, Potechin, and Wirth (`arXiv:2107.04100`):

1. **Symmetric helper polynomials (`scUniH1`, `scPolyH1`, `scUniH2`, `scPolyH2`)**:
   the symmetric polynomials `h_1(x) = |x| - 1` and `h_2(x) = |x|(|x| - 2)` satisfy
   `IsConstrainedHypercubeSOS (scConstraints σ) 0 (scPolyH1 σ)` (for `[Nonempty σ]`, sharp on
   `Empty` via `not_isConstrainedHypercubeSOS_scPolyH1_empty`) and
   `IsConstrainedHypercubeSOS (scConstraints σ) 1 (scPolyH2 σ)` by exploiting the asymmetric
   Set Cover constraints `∑_{i ≠ j} x_i - 1 ≥ 0`.
2. **Explicit Chebyshev multipliers (`scAppendixDeg`, `scAppendixC1`, `scAppendixC2`,
   `scAppendixP1`, `scAppendixP2`)**: univariate sum-of-squares polynomials `p_1` and `p_2` of
   half-degrees `⌈2 √n log n⌉ + 1` and `⌈2 √n log n⌉` normalized so that `p_1(1) = 1` and
   `p_2(2) = 1 / 2`.

## Main declarations

- **Symmetric helper polynomials**: `Papers.arxiv_2107_04100.scUniH1`,
  `Papers.arxiv_2107_04100.scPolyH1`, `Papers.arxiv_2107_04100.aeval_scUniH1`,
  `Papers.arxiv_2107_04100.scUniH2`, `Papers.arxiv_2107_04100.scPolyH2`,
  `Papers.arxiv_2107_04100.aeval_scUniH2`,
  `Papers.arxiv_2107_04100.isConstrainedHypercubeSOS_scPolyH1`,
  `Papers.arxiv_2107_04100.not_isConstrainedHypercubeSOS_scPolyH1_empty`,
  `Papers.arxiv_2107_04100.isConstrainedHypercubeSOS_scPolyH2`.
- **Chebyshev multiplier polynomials**: `Papers.arxiv_2107_04100.scAppendixDeg`,
  `Papers.arxiv_2107_04100.scAppendixC1`, `Papers.arxiv_2107_04100.scAppendixC2`,
  `Papers.arxiv_2107_04100.scAppendixP1`, `Papers.arxiv_2107_04100.scAppendixP2`,
  `Papers.arxiv_2107_04100.isUniBoundedSOS_scAppendixP1`,
  `Papers.arxiv_2107_04100.isUniBoundedSOS_scAppendixP2`,
  `Papers.arxiv_2107_04100.eval_one_scAppendixP1`,
  `Papers.arxiv_2107_04100.eval_two_scAppendixP2`.

## Source correspondence

Corresponds to `arxiv.tex`, Appendix A
(``, lines 995–1033):
- `` (lines 995–1018): `scUniH1`, `scPolyH1`, `scUniH2`,
  `scPolyH2`, `isConstrainedHypercubeSOS_scPolyH1`, `not_isConstrainedHypercubeSOS_scPolyH1_empty`,
  `isConstrainedHypercubeSOS_scPolyH2`.
- `\eqref{eq:Cheby_1}` (lines 1028–1033): `scAppendixDeg`, `scAppendixC1`, `scAppendixC2`,
  `scAppendixP1`, `scAppendixP2`, `isUniBoundedSOS_scAppendixP1`, `isUniBoundedSOS_scAppendixP2`,
  `eval_one_scAppendixP1`, `eval_two_scAppendixP2`.

## Formalization Notes

None (note that line 1010 of `arxiv.tex` divides by `n - 1` when certifying `h_1`, which
degenerates at `|σ| = 1`, whereas at `|σ| = 1` we still have
`h_1(x) = x_{i_0} - 1 = x_{i_0}^2 + (x_{i_0} - x_{i_0} - 1) - (x_{i_0}^2 - x_{i_0}) ∈ Σ_{1,0}^G`,
so `isConstrainedHypercubeSOS_scPolyH1` holds for every `[Nonempty σ]`; the Chebyshev index
`2 √n log n` in `\eqref{eq:Cheby_1}` is formalized as `Nat.ceil (2 * Real.sqrt n * Real.log n)`).
-/

public section

open MvPolynomial Polynomial Polynomial.Chebyshev Optimization.SumOfSquares PaperLib
open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### 1. Symmetric Helper Polynomials `h₁, h₂` and Set Cover Cone Membership -/

section SymmetricHelpers

/-- The univariate linear polynomial `X - 1` representing `h₁` in terms of Hamming weight. -/
noncomputable def scUniH1 : ℝ[X] :=
  Polynomial.X - 1

theorem scUniH1_def : scUniH1 = Polynomial.X - 1 := by
  rfl

@[simp, grind =]
theorem eval_scUniH1 (x : ℝ) : scUniH1.eval x = x - 1 := by
  simp [scUniH1_def]

/-- The multivariate symmetric polynomial `h₁(x) = (∑ i, X_i) - 1`. -/
noncomputable def scPolyH1 (σ : Type*) [Fintype σ] : MvPolynomial σ ℝ :=
  hammingWeightPoly σ - 1

theorem scPolyH1_def (σ : Type*) [Fintype σ] :
    scPolyH1 σ = hammingWeightPoly σ - 1 := by
  rfl

@[simp, grind =]
theorem eval_scPolyH1 {σ : Type*} [Fintype σ] (x : σ → ℝ) :
    MvPolynomial.eval x (scPolyH1 σ) = (∑ i : σ, x i) - 1 := by
  simp [scPolyH1_def]

/-- Evaluating `scUniH1` at `hammingWeightPoly σ` yields `scPolyH1 σ`. -/
@[simp, grind =]
theorem aeval_scUniH1 (σ : Type*) [Fintype σ] :
    Polynomial.aeval (hammingWeightPoly σ) scUniH1 = scPolyH1 σ := by
  simp [scUniH1_def, scPolyH1_def]

/-- `scPolyH1 σ` is symmetric on the Boolean hypercube `{0, 1}^σ`. -/
theorem isHypercubeSymmetric_scPolyH1 (σ : Type*) [Fintype σ] :
    IsHypercubeSymmetric (scPolyH1 σ) := by
  rw [← aeval_scUniH1]
  exact isHypercubeSymmetric_aeval_hammingWeightPoly scUniH1

/-- The univariate quadratic polynomial `X * (X - 2)` representing `h₂` in terms of Hamming
weight. -/
noncomputable def scUniH2 : ℝ[X] :=
  Polynomial.X * (Polynomial.X - 2)

theorem scUniH2_def : scUniH2 = Polynomial.X * (Polynomial.X - 2) := by
  rfl

@[simp, grind =]
theorem eval_scUniH2 (x : ℝ) : scUniH2.eval x = x * (x - 2) := by
  simp [scUniH2_def]

/-- The multivariate symmetric polynomial `h₂(x) = (∑ i, X_i) * ((∑ i, X_i) - 2)`. -/
noncomputable def scPolyH2 (σ : Type*) [Fintype σ] : MvPolynomial σ ℝ :=
  hammingWeightPoly σ * (hammingWeightPoly σ - 2)

theorem scPolyH2_def (σ : Type*) [Fintype σ] :
    scPolyH2 σ = hammingWeightPoly σ * (hammingWeightPoly σ - 2) := by
  rfl

@[simp, grind =]
theorem eval_scPolyH2 {σ : Type*} [Fintype σ] (x : σ → ℝ) :
    MvPolynomial.eval x (scPolyH2 σ) = (∑ i : σ, x i) * ((∑ i : σ, x i) - 2) := by
  simp [scPolyH2_def]

/-- Evaluating `scUniH2` at `hammingWeightPoly σ` yields `scPolyH2 σ`. -/
@[simp, grind =]
theorem aeval_scUniH2 (σ : Type*) [Fintype σ] :
    Polynomial.aeval (hammingWeightPoly σ) scUniH2 = scPolyH2 σ := by
  simp [scUniH2_def, scPolyH2_def, map_ofNat]

/-- `scPolyH2 σ` is symmetric on the Boolean hypercube `{0, 1}^σ`. -/
theorem isHypercubeSymmetric_scPolyH2 (σ : Type*) [Fintype σ] :
    IsHypercubeSymmetric (scPolyH2 σ) := by
  rw [← aeval_scUniH2]
  exact isHypercubeSymmetric_aeval_hammingWeightPoly scUniH2

/-- Over any nonempty finite index type `σ`, `scPolyH1 σ = (∑ i, X_i) - 1` admits a degree-`0`
constrained Boolean hypercube sum-of-squares certificate over `scConstraints σ`. -/
theorem isConstrainedHypercubeSOS_scPolyH1 {σ : Type*} [Fintype σ] [Nonempty σ] :
    IsConstrainedHypercubeSOS (scConstraints σ) 0 (scPolyH1 σ) := by
  rcases le_or_gt 2 (Fintype.card σ) with hcard | hlt
  · let n : ℝ := Fintype.card σ
    have hn1_pos : 0 < n - 1 := by
      have hn2 : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
      dsimp [n]
      linarith
    have hinv_nn : 0 ≤ (n - 1)⁻¹ := inv_nonneg.mpr hn1_pos.le
    have hsum_eq : ∑ g ∈ scConstraints σ, g =
        MvPolynomial.C (n - 1) * hammingWeightPoly σ - MvPolynomial.C n := by
      rw [sum_scConstraints fun g ↦ g]
      simp_rw [scConstraintPoly_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hammingWeightPoly_def]
      simp only [n, map_sub, map_one, mul_one, ← map_natCast MvPolynomial.C (Fintype.card σ)]
      ring
    have hid : scPolyH1 σ =
        (n - 1)⁻¹ • (∑ g ∈ scConstraints σ, g) + MvPolynomial.C ((n - 1)⁻¹) := by
      rw [scPolyH1_def, hsum_eq, MvPolynomial.smul_eq_C_mul]
      have hmul1 :
          MvPolynomial.C (σ := σ) ((n - 1)⁻¹) * MvPolynomial.C (n - 1) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hn1_pos.ne', map_one]
      have hmul2 :
          MvPolynomial.C (σ := σ) ((n - 1)⁻¹) * MvPolynomial.C n -
            MvPolynomial.C ((n - 1)⁻¹) = 1 := by
        rw [← map_mul, ← map_sub,
          show (n - 1)⁻¹ * n - (n - 1)⁻¹ = (n - 1)⁻¹ * (n - 1) by ring,
          inv_mul_cancel₀ hn1_pos.ne', map_one]
      linear_combination -hammingWeightPoly σ * hmul1 + hmul2
    rw [hid]
    exact ((IsConstrainedHypercubeSOS.sum fun g hg ↦ isConstrainedHypercubeSOS_of_mem 0 hg).smul
      hinv_nn).add (isConstrainedHypercubeSOS_C_of_nonneg (scConstraints σ) 0 hinv_nn)
  · have hcard1 : Fintype.card σ = 1 := by
      have hpos : 0 < Fintype.card σ := Fintype.card_pos
      omega
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
    have hhw : hammingWeightPoly σ = MvPolynomial.X i₀ := by
      rw [hammingWeightPoly_def,
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i₀, fun j _ ↦ hi₀ j⟩,
        Finset.sum_singleton]
    have hid : scPolyH1 σ = hammingWeightPoly σ + scConstraintPoly σ i₀ := by
      rw [scPolyH1_def, scConstraintPoly_def, hhw]
      ring
    rw [hid]
    exact (isConstrainedHypercubeSOS_of_isHypercubeIdealSOS (scConstraints σ)
      (isHypercubeIdealSOS_hammingWeightPoly σ)).add
      (isConstrainedHypercubeSOS_of_mem 0 (mem_scConstraints_iff.mpr ⟨i₀, rfl⟩))

/-- Sharpness of `[Nonempty σ]` in `isConstrainedHypercubeSOS_scPolyH1`: over `Empty`,
`scPolyH1 Empty = -1` does not belong to `IsConstrainedHypercubeSOS (scConstraints Empty) 0`. -/
theorem not_isConstrainedHypercubeSOS_scPolyH1_empty :
    ¬ IsConstrainedHypercubeSOS (scConstraints Empty) 0 (scPolyH1 Empty) := by
  intro hsos
  have hnn := hsos.eval_nonneg ((UnitCommitment.isBinaryVec_iff Empty.elim).mpr fun i ↦ i.elim)
    fun g hg ↦ by
      obtain ⟨j, _⟩ := mem_scConstraints_iff.mp hg
      exact j.elim
  rw [eval_scPolyH1] at hnn
  norm_num at hnn

/-- For every finite index type `σ`, `scPolyH2 σ = (∑ i, X_i) * ((∑ i, X_i) - 2)` admits a
degree-`1` constrained Boolean hypercube sum-of-squares certificate over `scConstraints σ`. -/
theorem isConstrainedHypercubeSOS_scPolyH2 (σ : Type*) [Fintype σ] :
    IsConstrainedHypercubeSOS (scConstraints σ) 1 (scPolyH2 σ) := by
  have hid : scPolyH2 σ = ∑ j : σ,
      (scConstraintPoly σ j * MvPolynomial.X j ^ 2 +
        (1 - scConstraintPoly σ j) * (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
    have hterm : ∀ j : σ,
        scConstraintPoly σ j * MvPolynomial.X j ^ 2 +
          (1 - scConstraintPoly σ j) * (MvPolynomial.X j ^ 2 - MvPolynomial.X j) =
        MvPolynomial.X j * (hammingWeightPoly σ - 2) := fun j ↦ by
      rw [scConstraintPoly_def]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← hammingWeightPoly_def, ← scPolyH2_def]
  rw [hid]
  refine IsConstrainedHypercubeSOS.sum fun j _ ↦ ?_
  have h1 : IsConstrainedHypercubeSOS (scConstraints σ) 1
      (scConstraintPoly σ j * MvPolynomial.X j ^ 2) := by
    have hmem : scConstraintPoly σ j ∈ scConstraints σ := mem_scConstraints_iff.mpr ⟨j, rfl⟩
    simpa only [Nat.zero_add] using
      (isConstrainedHypercubeSOS_of_mem 0 hmem).mul_isBoundedDegreeSOS
        (isBoundedDegreeSOS_sq (by simp [totalDegree_X] : (MvPolynomial.X j).totalDegree ≤ 1))
  have hdeg : (1 - scConstraintPoly σ j).totalDegree ≤ 2 * 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) ((totalDegree_scConstraintPoly_le σ j).trans (by omega)))
  have h2 : IsConstrainedHypercubeSOS (scConstraints σ) 1
      ((1 - scConstraintPoly σ j) * (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) :=
    isConstrainedHypercubeSOS_of_isHypercubeIdealSOS (scConstraints σ)
      (isHypercubeIdealSOS_ideal_mul hdeg j)
  exact h1.add h2

end SymmetricHelpers

/-! ### 2. Explicit Chebyshev Multiplier Polynomials `p₁, p₂` -/

section ChebyshevConstruction

/-- Integer Chebyshev degree `⌈2 * √n * log n⌉` used in the direct Set Cover construction. -/
noncomputable def scAppendixDeg (n : ℕ) : ℕ :=
  Nat.ceil (2 * Real.sqrt n * Real.log n)

theorem scAppendixDeg_def (n : ℕ) :
    scAppendixDeg n = Nat.ceil (2 * Real.sqrt n * Real.log n) := by
  rfl

@[simp, grind =]
theorem scAppendixDeg_zero : scAppendixDeg 0 = 0 := by
  simp [scAppendixDeg_def]

@[simp, grind =]
theorem scAppendixDeg_one : scAppendixDeg 1 = 0 := by
  simp [scAppendixDeg_def]

/-- Normalization constant `c₁ = (1 / (2 n^2)) * T_{scAppendixDeg n}(-2 / n - 1)^2` chosen so that
`scAppendixP1 n` evaluates to `1` at `x = 1`. -/
noncomputable def scAppendixC1 (n : ℕ) : ℝ :=
  (1 / (2 * (n : ℝ) ^ 2)) *
    ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2

theorem scAppendixC1_def (n : ℕ) :
    scAppendixC1 n =
      (1 / (2 * (n : ℝ) ^ 2)) *
        ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
  rfl

/-- Normalization constant `c₂ = (1 / n) * T_{scAppendixDeg n}(-2 / n - 1)^2` chosen so that
`scAppendixP2 n` evaluates to `1 / 2` at `x = 2`. -/
noncomputable def scAppendixC2 (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2

theorem scAppendixC2_def (n : ℕ) :
    scAppendixC2 n =
      (1 / (n : ℝ)) *
        ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
  rfl

/-- Exterior positivity `0 < T_d(-2 / n - 1)^2` for `1 ≤ n` and any degree `d : ℕ`. -/
theorem eval_T_neg_two_div_sub_one_sq_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    0 < ((T ℝ d).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring]
  have hge := eval_T_neg_one_sub_div_sq_ge (d := d) (by norm_num : (0 : ℝ) ≤ 2) hn_pos
  have heq : (-1 - Real.sqrt (2 * 2 / (n : ℝ))) ^ (2 * d) =
      (1 + Real.sqrt (2 * 2 / (n : ℝ))) ^ (2 * d) := by
    rw [show -1 - Real.sqrt (2 * 2 / (n : ℝ)) = -(1 + Real.sqrt (2 * 2 / (n : ℝ))) by ring,
      pow_mul, neg_sq, ← pow_mul]
  have hpow : (1 : ℝ) ≤ (1 + Real.sqrt (2 * 2 / (n : ℝ))) ^ (2 * d) :=
    one_le_pow₀ (by linarith [Real.sqrt_nonneg (2 * 2 / (n : ℝ))])
  linarith

/-- For `1 ≤ n`, `scAppendixC1 n` is strictly positive. -/
theorem scAppendixC1_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scAppendixC1 n := by
  rw [scAppendixC1_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact mul_pos (by positivity) (eval_T_neg_two_div_sub_one_sq_pos hn (scAppendixDeg n))

/-- For `1 ≤ n`, `scAppendixC2 n` is strictly positive. -/
theorem scAppendixC2_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scAppendixC2 n := by
  rw [scAppendixC2_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact mul_pos (by positivity) (eval_T_neg_two_div_sub_one_sq_pos hn (scAppendixDeg n))

/-- For `1 ≤ n`, `2 * n^2 * scAppendixC1 n` simplifies to `T_{scAppendixDeg n}(-2 / n - 1)^2`. -/
theorem two_mul_sq_mul_scAppendixC1 {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) ^ 2 * scAppendixC1 n =
      ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scAppendixC1_def]
  field_simp [hn0]

/-- For `1 ≤ n`, `2 * n * scAppendixC2 n` simplifies to `2 * T_{scAppendixDeg n}(-2 / n - 1)^2`. -/
theorem two_mul_scAppendixC2 {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * scAppendixC2 n =
      2 * ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scAppendixC2_def]
  field_simp [hn0]

/-- The first Chebyshev multiplier polynomial
`p₁(X) = (1 / (2 n^2 c₁)) * (X - 2)^2 * T_{scAppendixDeg n}((2 / n) * (X - 2) - 1)^2`. -/
noncomputable def scAppendixP1 (n : ℕ) : ℝ[X] :=
  Polynomial.C (1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n)) * (Polynomial.X - 2) ^ 2 *
    ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).comp
      (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 2) - 1)) ^ 2

theorem scAppendixP1_def (n : ℕ) :
    scAppendixP1 n =
      Polynomial.C (1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n)) * (Polynomial.X - 2) ^ 2 *
        ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).comp
          (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 2) - 1)) ^ 2 := by
  rfl

@[simp, grind =]
theorem eval_scAppendixP1 (n : ℕ) (x : ℝ) :
    (scAppendixP1 n).eval x =
      1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n) * (x - 2) ^ 2 *
        ((T ℝ (scAppendixDeg n)).eval (2 / (n : ℝ) * (x - 2) - 1)) ^ 2 := by
  simp [scAppendixP1_def, eval_comp]

/-- The second Chebyshev multiplier polynomial
`p₂(X) = (1 / (2 n c₂)) * T_{scAppendixDeg n}((2 / n) * (X - 3) - 1)^2`. -/
noncomputable def scAppendixP2 (n : ℕ) : ℝ[X] :=
  Polynomial.C (1 / (2 * (n : ℝ) * scAppendixC2 n)) *
    ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).comp
      (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 3) - 1)) ^ 2

theorem scAppendixP2_def (n : ℕ) :
    scAppendixP2 n =
      Polynomial.C (1 / (2 * (n : ℝ) * scAppendixC2 n)) *
        ((Polynomial.Chebyshev.T ℝ (scAppendixDeg n)).comp
          (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 3) - 1)) ^ 2 := by
  rfl

@[simp, grind =]
theorem eval_scAppendixP2 (n : ℕ) (x : ℝ) :
    (scAppendixP2 n).eval x =
      1 / (2 * (n : ℝ) * scAppendixC2 n) *
        ((T ℝ (scAppendixDeg n)).eval (2 / (n : ℝ) * (x - 3) - 1)) ^ 2 := by
  simp [scAppendixP2_def, eval_comp]

private lemma natDegree_affine_arg_le (a : ℝ) {b : ℝ[X]} (hb : b.natDegree = 0) :
    (Polynomial.C a * (Polynomial.X - b) - 1).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp [hb]))

/-- For `1 ≤ n`, `scAppendixP1 n` is a degree-bounded univariate sum of squares of half-degree
`scAppendixDeg n + 1`. -/
theorem isUniBoundedSOS_scAppendixP1 {n : ℕ} (hn : 1 ≤ n) :
    IsUniBoundedSOS (scAppendixDeg n + 1) (scAppendixP1 n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc1_pos : 0 < scAppendixC1 n := scAppendixC1_pos hn
  have hcoef_nn : 0 ≤ 1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n) := by positivity
  let q : ℝ[X] := (Polynomial.X - 2) *
    (T ℝ (scAppendixDeg n)).comp (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 2) - 1)
  have heq : scAppendixP1 n = (1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n)) • (q ^ 2) := by
    rw [scAppendixP1_def, Polynomial.smul_eq_C_mul]
    dsimp [q]
    ring
  have hlin : (Polynomial.X - (2 : ℝ[X])).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have harg : (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 2) - 1).natDegree ≤ 1 :=
    natDegree_affine_arg_le (2 / (n : ℝ)) (by simp)
  have hcomp :
      ((T ℝ (scAppendixDeg n)).comp
        (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 2) - 1)).natDegree ≤ scAppendixDeg n := by
    calc
      ((T ℝ (scAppendixDeg n)).comp
          (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 2) - 1)).natDegree
          ≤ (T ℝ (scAppendixDeg n)).natDegree *
              (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 2) - 1).natDegree := natDegree_comp_le
      _ ≤ scAppendixDeg n * 1 := Nat.mul_le_mul (by simp [natDegree_T]) harg
      _ = scAppendixDeg n := mul_one _
  have hq : q.natDegree ≤ scAppendixDeg n + 1 := by
    refine natDegree_mul_le.trans ?_
    omega
  rw [heq]
  exact (IsUniBoundedSOS.sq hq).smul_of_nonneg hcoef_nn

/-- For `1 ≤ n`, `scAppendixP2 n` is a degree-bounded univariate sum of squares of half-degree
`scAppendixDeg n`. -/
theorem isUniBoundedSOS_scAppendixP2 {n : ℕ} (hn : 1 ≤ n) :
    IsUniBoundedSOS (scAppendixDeg n) (scAppendixP2 n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2_pos : 0 < scAppendixC2 n := scAppendixC2_pos hn
  have hcoef_nn : 0 ≤ 1 / (2 * (n : ℝ) * scAppendixC2 n) := by positivity
  let q : ℝ[X] :=
    (T ℝ (scAppendixDeg n)).comp (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 3) - 1)
  have heq : scAppendixP2 n = (1 / (2 * (n : ℝ) * scAppendixC2 n)) • (q ^ 2) := by
    rw [scAppendixP2_def, Polynomial.smul_eq_C_mul]
  have harg : (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 3) - 1).natDegree ≤ 1 :=
    natDegree_affine_arg_le (2 / (n : ℝ)) (by simp)
  have hq : q.natDegree ≤ scAppendixDeg n := by
    calc
      q.natDegree ≤ (T ℝ (scAppendixDeg n)).natDegree *
          (Polynomial.C (2 / (n : ℝ)) * (Polynomial.X - 3) - 1).natDegree := natDegree_comp_le
      _ ≤ scAppendixDeg n * 1 := Nat.mul_le_mul (by simp [natDegree_T]) harg
      _ = scAppendixDeg n := mul_one _
  rw [heq]
  exact (IsUniBoundedSOS.sq hq).smul_of_nonneg hcoef_nn

/-- For `1 ≤ n`, `scAppendixP1 n` evaluates to `1` at `x = 1`. -/
theorem eval_one_scAppendixP1 {n : ℕ} (hn : 1 ≤ n) :
    (scAppendixP1 n).eval 1 = 1 := by
  have hpos := eval_T_neg_two_div_sub_one_sq_pos hn (scAppendixDeg n)
  rw [eval_scAppendixP1, two_mul_sq_mul_scAppendixC1 hn,
    show (1 : ℝ) - 2 = -1 by ring, show 2 / (n : ℝ) * -1 - 1 = -2 / (n : ℝ) - 1 by ring]
  set t := ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2
  have ht : t ≠ 0 := hpos.ne'
  field_simp [ht]

/-- For `1 ≤ n`, `scAppendixP2 n` evaluates to `1 / 2` at `x = 2`. -/
theorem eval_two_scAppendixP2 {n : ℕ} (hn : 1 ≤ n) :
    (scAppendixP2 n).eval 2 = 1 / 2 := by
  have hpos := eval_T_neg_two_div_sub_one_sq_pos hn (scAppendixDeg n)
  rw [eval_scAppendixP2, two_mul_scAppendixC2 hn,
    show (2 : ℝ) - 3 = -1 by ring, show 2 / (n : ℝ) * -1 - 1 = -2 / (n : ℝ) - 1 by ring]
  set t := ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2
  have ht : t ≠ 0 := hpos.ne'
  field_simp [ht]

end ChebyshevConstruction

end Papers.arxiv_2107_04100
