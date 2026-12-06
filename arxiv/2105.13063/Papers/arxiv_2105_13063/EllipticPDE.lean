module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Skew-Symmetric Strongly Elliptic Systems and Canonical Reduction

Formalization of the foundational setup of Astamur Bagapsh, *The perturbation method for the
skew-symmetric strongly elliptic systems of PDEs* (`arXiv:2105.13063v1`, Section 1): skew-symmetric
real `2 × 2` matrix representation, ellipticity and strong ellipticity root criteria, canonical
reduction to `∂ (conj ∂ f) + τ ∂² f = 0` (`0 ≤ τ < 1`), classical/Dirichlet/distributional solution
predicates, and explicit non-holomorphic polynomial solution witnesses. (Weyl's regularity lemma
for distributional solutions is in `Papers.arxiv-2105.13063.EllipticWeyl`.)

## Main declarations

* **Skew-symmetric matrix representation & ellipticity** (`Papers.«arxiv-2105.13063»`):
  - `skewSymmMatrix`, `skewSymmMatrix_det`, `skewSymmMatrix_mulVec`: real `2 × 2` matrix
    representation of complex multiplication.
  - `complexSecondOrderMatrixOp`, `IsEllipticCoeffs`, `IsStronglyEllipticCoeffs`,
    `isEllipticCoeffs_iff_no_real_roots`, `isStronglyEllipticCoeffs_iff_opposite_halfPlanes`:
    characteristic polynomial and root-location criteria for ellipticity and strong ellipticity.
  - `isStronglyEllipticCoeffs_laplacian`, `laplacian_not_forall_le_sq`: counterexample to the
    misprinted inequality `α ≤ β ^ 2` in the source.
* **Differential operators & canonical reduction**:
  - `secondOrderComplexPDE`, `secondOrderComplexPDE_re_im_eq`,
    `secondOrderComplexPDE_eq_zero_iff_skewSymmMatrix`: equivalence between the complex
    second-order PDE and the real `2 × 2` skew-symmetric system.
  - `perturbationEllipticOp`, `four_mul_perturbationEllipticOp_eq`,
    `four_mul_perturbationEllipticOp_zero_eq`,
    `exists_canonical_reduction_of_isStronglyEllipticCoeffs`: canonical reduction of every
    constant-coefficient skew-symmetric strongly elliptic PDE to `∂ (conj ∂ f) + τ ∂² f = 0`
    with `0 ≤ τ < 1`.
  - `IsClassicalEllipticSol`, `IsDirichletProblemSol`, `IsDistributionalEllipticSol`: classical,
    Dirichlet, and distributional solution predicates.
  - `isClassicalEllipticSol_sub_tau_conj_sq`, `isDirichletProblemSol_sub_tau_conj_sq`:
    explicit non-holomorphic classical and Dirichlet solution witnesses `z ↦ (z - τ * conj z) ^ 2`.

## Source correspondence

* Section 1 (`arXiv:2105.13063v1`), `\eqref{el-eq}`, `\eqref{el-sys}`, `\eqref{matr}`
  (`secondOrderComplexPDE`, `skewSymmMatrix`, `IsEllipticCoeffs`, `IsStronglyEllipticCoeffs`,
  `isEllipticCoeffs_iff_no_real_roots`, `isStronglyEllipticCoeffs_iff_opposite_halfPlanes`).
* Section 1, `\eqref{L}` (`perturbationEllipticOp`, `four_mul_perturbationEllipticOp_eq`,
  `exists_canonical_reduction_of_isStronglyEllipticCoeffs`).
* Section 1, `\ref{dirprob}` (`IsDirichletProblemSol`).

## Formalization Notes

* Line 118 of `main.tex` (`arXiv:2105.13063v1`) states strong
  ellipticity as `\det(A + 2\alpha B + \beta C) \ne 0` for `\alpha \le \beta^2`, a typographical
  transposition of `\alpha^2 \le \beta`. Even for the Laplacian (`a = 1, b = 0, c = 1`), the
  condition `\alpha \le \beta^2` fails at `\alpha = 0, \beta = -1` (`laplacian_not_forall_le_sq`),
  whereas `\alpha^2 \le \beta` characterizes opposite-half-plane roots
  (`isStronglyEllipticCoeffs_iff_opposite_halfPlanes`).
-/

@[expose] public section

namespace Papers.arxiv_2105_13063

open Complex MeasureTheory Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff Real Matrix ComplexConjugate

/-! ### 1. Skew-symmetric matrix representation and ellipticity -/

/-- The real `2 × 2` skew-symmetric matrix representing complex multiplication by `a : ℂ` on
`ℝ² ≃ ℂ`. -/
def skewSymmMatrix (a : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a.re
    | 0, 1 => -a.im
    | 1, 0 => a.im
    | 1, 1 => a.re

/-- Unfolding lemma for `skewSymmMatrix`. -/
theorem skewSymmMatrix_def (a : ℂ) :
    skewSymmMatrix a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a.re
      | 0, 1 => -a.im
      | 1, 0 => a.im
      | 1, 1 => a.re := rfl

@[simp] theorem skewSymmMatrix_zero_zero (a : ℂ) : skewSymmMatrix a 0 0 = a.re := rfl
@[simp] theorem skewSymmMatrix_zero_one (a : ℂ) : skewSymmMatrix a 0 1 = -a.im := rfl
@[simp] theorem skewSymmMatrix_one_zero (a : ℂ) : skewSymmMatrix a 1 0 = a.im := rfl
@[simp] theorem skewSymmMatrix_one_one (a : ℂ) : skewSymmMatrix a 1 1 = a.re := rfl

@[simp]
theorem skewSymmMatrix_zero : skewSymmMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem skewSymmMatrix_one : skewSymmMatrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem skewSymmMatrix_add (a b : ℂ) :
    skewSymmMatrix (a + b) = skewSymmMatrix a + skewSymmMatrix b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

@[simp]
theorem skewSymmMatrix_neg (a : ℂ) : skewSymmMatrix (-a) = -skewSymmMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem skewSymmMatrix_sub (a b : ℂ) :
    skewSymmMatrix (a - b) = skewSymmMatrix a - skewSymmMatrix b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Scalar multiplication by `r : ℝ` commutes with `skewSymmMatrix`. -/
theorem skewSymmMatrix_smul (r : ℝ) (a : ℂ) :
    skewSymmMatrix (r • a) = r • skewSymmMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem skewSymmMatrix_mul (a b : ℂ) :
    skewSymmMatrix (a * b) = skewSymmMatrix a * skewSymmMatrix b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The determinant of `skewSymmMatrix a` is the squared modulus `Complex.normSq a`. -/
@[simp]
theorem skewSymmMatrix_det (a : ℂ) : (skewSymmMatrix a).det = Complex.normSq a := by
  rw [Matrix.det_fin_two, Complex.normSq_apply]; simp

/-- `skewSymmMatrix a` has nonzero determinant if and only if `a ≠ 0`. -/
theorem skewSymmMatrix_det_ne_zero_iff (a : ℂ) : (skewSymmMatrix a).det ≠ 0 ↔ a ≠ 0 := by
  rw [skewSymmMatrix_det, ne_eq, Complex.normSq_eq_zero]

/-- Multiplying `![z.re, z.im]` on the left by `skewSymmMatrix a` computes `a * z`. -/
@[simp]
theorem skewSymmMatrix_mulVec (a z : ℂ) :
    (skewSymmMatrix a).mulVec ![z.re, z.im] = ![(a * z).re, (a * z).im] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The real `2 × 2` symbol matrix `ξ² A + 2 ξ η B + η² C` of the constant-coefficient second-order
operator `a ∂_x² + 2 b ∂_x ∂_y + c ∂_y²`. -/
def complexSecondOrderMatrixOp (a b c : ℂ) (ξ η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ξ ^ 2 • skewSymmMatrix a + (2 * ξ * η) • skewSymmMatrix b + η ^ 2 • skewSymmMatrix c

/-- Unfolding lemma for `complexSecondOrderMatrixOp`. -/
theorem complexSecondOrderMatrixOp_def (a b c : ℂ) (ξ η : ℝ) :
    complexSecondOrderMatrixOp a b c ξ η =
      ξ ^ 2 • skewSymmMatrix a + (2 * ξ * η) • skewSymmMatrix b + η ^ 2 • skewSymmMatrix c := rfl

/-- `complexSecondOrderMatrixOp` is the skew-symmetric matrix of the complex symbol
`a ξ² + 2 b ξ η + c η²`. -/
@[simp]
theorem complexSecondOrderMatrixOp_eq_skewSymmMatrix (a b c : ℂ) (ξ η : ℝ) :
    complexSecondOrderMatrixOp a b c ξ η =
      skewSymmMatrix (a * (ξ : ℂ) ^ 2 + 2 * b * (ξ : ℂ) * (η : ℂ) + c * (η : ℂ) ^ 2) := by
  rw [complexSecondOrderMatrixOp_def, ← skewSymmMatrix_smul, ← skewSymmMatrix_smul,
    ← skewSymmMatrix_smul, ← skewSymmMatrix_add, ← skewSymmMatrix_add]
  congr 1; simp [Complex.real_smul]; ring

/-- Ellipticity of `(a, b, c)`: the `2 × 2` symbol matrix has nonzero determinant for all
`(ξ, η) ≠ (0, 0)`. -/
def IsEllipticCoeffs (a b c : ℂ) : Prop :=
  ∀ ξ η : ℝ, 0 < ξ ^ 2 + η ^ 2 → (complexSecondOrderMatrixOp a b c ξ η).det ≠ 0

/-- Unfolding lemma for `IsEllipticCoeffs`. -/
theorem isEllipticCoeffs_iff (a b c : ℂ) :
    IsEllipticCoeffs a b c ↔
      ∀ ξ η : ℝ, 0 < ξ ^ 2 + η ^ 2 → (complexSecondOrderMatrixOp a b c ξ η).det ≠ 0 := Iff.rfl

/-- Strong ellipticity of `(a, b, c)`: ellipticity together with nonvanishing of
`det(A + 2 α B + β C)` for all `α, β ∈ ℝ` satisfying `α² ≤ β`. -/
def IsStronglyEllipticCoeffs (a b c : ℂ) : Prop :=
  IsEllipticCoeffs a b c ∧
    ∀ α β : ℝ, α ^ 2 ≤ β →
      (skewSymmMatrix a + (2 * α) • skewSymmMatrix b + β • skewSymmMatrix c).det ≠ 0

/-- Unfolding lemma for `IsStronglyEllipticCoeffs`. -/
theorem isStronglyEllipticCoeffs_iff (a b c : ℂ) :
    IsStronglyEllipticCoeffs a b c ↔
      IsEllipticCoeffs a b c ∧
        ∀ α β : ℝ, α ^ 2 ≤ β →
          (skewSymmMatrix a + (2 * α) • skewSymmMatrix b + β • skewSymmMatrix c).det ≠ 0 := Iff.rfl

/-- Every strongly elliptic triple is elliptic. -/
theorem IsStronglyEllipticCoeffs.isEllipticCoeffs {a b c : ℂ}
    (h : IsStronglyEllipticCoeffs a b c) : IsEllipticCoeffs a b c := h.1

/-- Ellipticity holds if and only if `a ≠ 0` and the characteristic quadratic
`a t² + 2 b t + c` has no real roots. -/
theorem isEllipticCoeffs_iff_no_real_roots (a b c : ℂ) :
    IsEllipticCoeffs a b c ↔ a ≠ 0 ∧ ∀ t : ℝ, a * (t : ℂ) ^ 2 + 2 * b * (t : ℂ) + c ≠ 0 := by
  rw [isEllipticCoeffs_iff]
  constructor
  · intro h
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simpa [skewSymmMatrix_det_ne_zero_iff] using h 1 0 (by norm_num)
    · have ht1 := h t 1 (by positivity)
      rw [complexSecondOrderMatrixOp_eq_skewSymmMatrix, skewSymmMatrix_det_ne_zero_iff] at ht1
      exact ht1 (by simpa using ht)
  · rintro ⟨ha, hroots⟩ ξ η hpos
    rw [complexSecondOrderMatrixOp_eq_skewSymmMatrix, skewSymmMatrix_det_ne_zero_iff]
    by_cases hη : η = 0
    · subst hη
      have hξ : ξ ≠ 0 := fun h0 ↦ by subst h0; linarith
      simpa using mul_ne_zero ha (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hξ))
    · intro hzero
      apply hroots (ξ / η)
      have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
      have hid : a * ((ξ / η : ℝ) : ℂ) ^ 2 + 2 * b * ((ξ / η : ℝ) : ℂ) + c =
          (a * (ξ : ℂ) ^ 2 + 2 * b * (ξ : ℂ) * (η : ℂ) + c * (η : ℂ) ^ 2) / (η : ℂ) ^ 2 := by
        push_cast; field_simp [hηC]
      rw [hid, hzero, zero_div]

private theorem skewSymmMatrix_comb_det_ne_zero_iff (a b c : ℂ) (α β : ℝ) :
    (skewSymmMatrix a + (2 * α) • skewSymmMatrix b + β • skewSymmMatrix c).det ≠ 0 ↔
      a + (2 * α : ℝ) * b + (β : ℝ) * c ≠ 0 := by
  rw [← skewSymmMatrix_smul, ← skewSymmMatrix_smul, ← skewSymmMatrix_add,
    ← skewSymmMatrix_add, skewSymmMatrix_det_ne_zero_iff]
  simp [Complex.real_smul]

private theorem coeffs_of_split {a b c l₁ l₂ : ℂ}
    (hsplit : ∀ t : ℂ, a * t ^ 2 + 2 * b * t + c = a * (t - l₁) * (t - l₂)) :
    c = a * l₁ * l₂ ∧ 2 * b = -a * (l₁ + l₂) := by
  have h0 := hsplit 0; have h1 := hsplit 1; have hm1 := hsplit (-1)
  exact ⟨by linear_combination h0, by linear_combination (h1 - hm1) / 2⟩

private theorem im_inv_mul_im_inv_lt_zero {z₁ z₂ : ℂ} (h : z₁.im * z₂.im < 0) :
    (z₁⁻¹).im * (z₂⁻¹).im < 0 := by
  have hz₁ : z₁ ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hz₂ : z₂ ≠ 0 := fun h0 ↦ by simp [h0] at h
  rw [Complex.inv_im, Complex.inv_im, show (-z₁.im / Complex.normSq z₁) *
    (-z₂.im / Complex.normSq z₂) = (z₁.im * z₂.im) / (Complex.normSq z₁ * Complex.normSq z₂)
    by ring]
  exact div_neg_of_neg_of_pos h (mul_pos (Complex.normSq_pos.mpr hz₁) (Complex.normSq_pos.mpr hz₂))

/-- When the characteristic quadratic splits as `a (t - l₁) (t - l₂)`, strong ellipticity holds
if and only if `l₁` and `l₂` lie in opposite open half-planes (`l₁.im * l₂.im < 0`). -/
theorem isStronglyEllipticCoeffs_iff_opposite_halfPlanes {a b c l₁ l₂ : ℂ} (ha : a ≠ 0)
    (hsplit : ∀ t : ℂ, a * t ^ 2 + 2 * b * t + c = a * (t - l₁) * (t - l₂)) :
    IsStronglyEllipticCoeffs a b c ↔ l₁.im * l₂.im < 0 := by
  obtain ⟨hc, h2b⟩ := coeffs_of_split hsplit
  have hP (α β : ℝ) : a + (2 * α : ℝ) * b + (β : ℝ) * c =
      a * (1 - (α : ℂ) * (l₁ + l₂) + (β : ℂ) * l₁ * l₂) := by
    calc a + ((2 * α : ℝ) : ℂ) * b + (β : ℂ) * c
        = a + (α : ℂ) * (2 * b) + (β : ℂ) * c := by push_cast; ring
      _ = a * (1 - (α : ℂ) * (l₁ + l₂) + (β : ℂ) * l₁ * l₂) := by rw [h2b, hc]; ring
  constructor
  · intro ⟨hell, hstrong⟩
    have hroots := ((isEllipticCoeffs_iff_no_real_roots a b c).mp hell).2
    have hl₁im : l₁.im ≠ 0 := fun him ↦ hroots l₁.re (by
      rw [hsplit, show (l₁.re : ℂ) = l₁ from Complex.ext rfl (by simp [him])]; simp)
    have hl₂im : l₂.im ≠ 0 := fun him ↦ hroots l₂.re (by
      rw [hsplit, show (l₂.re : ℂ) = l₂ from Complex.ext rfl (by simp [him])]; simp)
    have hl₁ : l₁ ≠ 0 := fun h0 ↦ by simp [h0] at hl₁im
    have hl₂ : l₂ ≠ 0 := fun h0 ↦ by simp [h0] at hl₂im
    by_contra hnot
    have hpos : 0 < l₁.im * l₂.im :=
      lt_of_le_of_ne (le_of_not_gt hnot) (mul_ne_zero hl₁im hl₂im).symm
    set z₁ := l₁⁻¹; set z₂ := l₂⁻¹
    have hzpos : 0 < z₁.im * z₂.im := by
      rw [Complex.inv_im, Complex.inv_im, show (-l₁.im / Complex.normSq l₁) *
        (-l₂.im / Complex.normSq l₂) = (l₁.im * l₂.im) / (Complex.normSq l₁ * Complex.normSq l₂)
        by ring]
      exact div_pos hpos (mul_pos (Complex.normSq_pos.mpr hl₁) (Complex.normSq_pos.mpr hl₂))
    have hvsum : z₁.im + z₂.im ≠ 0 := fun hsum ↦ by
      rw [eq_neg_of_add_eq_zero_right hsum] at hzpos; nlinarith [sq_nonneg z₁.im]
    set α : ℝ := (z₁.re * z₂.im + z₂.re * z₁.im) / (z₁.im + z₂.im)
    set δ : ℝ := z₁.im * z₂.im * (1 + (z₁.re - z₂.re) ^ 2 / (z₁.im + z₂.im) ^ 2)
    set β : ℝ := α ^ 2 + δ
    have hquad : (z₁ - (α : ℂ)) * (z₂ - (α : ℂ)) = (-δ : ℂ) := by
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.neg_re,
        Complex.neg_im, neg_zero] <;> dsimp [α, δ] <;> field_simp [hvsum] <;> ring
    have hzero : 1 - (α : ℂ) * (l₁ + l₂) + (β : ℂ) * l₁ * l₂ = 0 := by
      have hid : 1 - (α : ℂ) * (l₁ + l₂) + (β : ℂ) * l₁ * l₂ =
          l₁ * l₂ * ((z₁ - (α : ℂ)) * (z₂ - (α : ℂ)) + (δ : ℂ)) := by
        simp only [z₁, z₂, β]; push_cast; field_simp [hl₁, hl₂]; ring
      rw [hid, hquad]; simp
    have hne := (skewSymmMatrix_comb_det_ne_zero_iff a b c α β).mp
      (hstrong α β (le_add_of_nonneg_right (mul_nonneg hzpos.le (by positivity))))
    rw [hP α β, hzero, mul_zero] at hne
    exact hne rfl
  · intro him
    have hl₁im : l₁.im ≠ 0 := fun h0 ↦ by simp [h0] at him
    have hl₂im : l₂.im ≠ 0 := fun h0 ↦ by simp [h0] at him
    have hl₁ : l₁ ≠ 0 := fun h0 ↦ by simp [h0] at him
    have hl₂ : l₂ ≠ 0 := fun h0 ↦ by simp [h0] at him
    refine ⟨(isEllipticCoeffs_iff_no_real_roots a b c).mpr ⟨ha, fun t ht ↦ ?_⟩, fun α β hαβ ↦ ?_⟩
    · rw [hsplit] at ht
      rcases mul_eq_zero.mp ht with (ht₁ | hroot₂)
      · rcases mul_eq_zero.mp ht₁ with ha0 | hroot₁
        · exact ha ha0
        · have him1 := congrArg Complex.im hroot₁
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at him1
          exact hl₁im (by linarith)
      · have him2 := congrArg Complex.im hroot₂
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at him2
        exact hl₂im (by linarith)
    · rw [skewSymmMatrix_comb_det_ne_zero_iff, hP α β]
      intro hzero; rcases mul_eq_zero.mp hzero with ha0 | hP0
      · exact ha ha0
      · set w₁ : ℂ := l₁⁻¹ - (α : ℂ); set w₂ : ℂ := l₂⁻¹ - (α : ℂ); set δ : ℝ := β - α ^ 2
        have hwmul : w₁ * w₂ = -(δ : ℂ) := by
          have hid : w₁ * w₂ + (δ : ℂ) =
              (1 - (α : ℂ) * (l₁ + l₂) + (β : ℂ) * l₁ * l₂) / (l₁ * l₂) := by
            simp only [w₁, w₂, δ]; push_cast; field_simp [hl₁, hl₂]; ring
          rw [hP0, zero_div] at hid; exact eq_neg_of_add_eq_zero_left hid
        have hwim : w₁.im * w₂.im < 0 := by simpa [w₁, w₂] using im_inv_mul_im_inv_lt_zero him
        have hconj := congrArg (fun z : ℂ ↦ (conj w₁ * z).im) hwmul
        have hnorm : conj w₁ * w₁ = (Complex.normSq w₁ : ℂ) := by
          rw [Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [← mul_assoc, hnorm, Complex.im_ofReal_mul, show (conj w₁ * (-(δ : ℂ))).im = δ * w₁.im
          by simp [mul_comm]] at hconj
        have hsign : Complex.normSq w₁ * (w₁.im * w₂.im) = δ * w₁.im ^ 2 := by
          calc Complex.normSq w₁ * (w₁.im * w₂.im) = w₁.im * (Complex.normSq w₁ * w₂.im) := by ring
            _ = δ * w₁.im ^ 2 := by rw [hconj]; ring
        have hneg := mul_neg_of_pos_of_neg
          (Complex.normSq_pos.mpr (show w₁ ≠ 0 from fun h0 ↦ by rw [h0] at hwim; simp at hwim))
          hwim
        have hnonneg : 0 ≤ δ * w₁.im ^ 2 := mul_nonneg (sub_nonneg.mpr hαβ) (sq_nonneg _)
        linarith

/-- When the characteristic quadratic splits as `a (t - l₁) (t - l₂)` (`a ≠ 0`), ellipticity
holds if and only if both roots `l₁` and `l₂` have nonzero imaginary part
(`main.tex` line 121). -/
theorem isEllipticCoeffs_iff_not_real_roots {a b c l₁ l₂ : ℂ} (ha : a ≠ 0)
    (hsplit : ∀ t : ℂ, a * t ^ 2 + 2 * b * t + c = a * (t - l₁) * (t - l₂)) :
    IsEllipticCoeffs a b c ↔ l₁.im ≠ 0 ∧ l₂.im ≠ 0 := by
  rw [isEllipticCoeffs_iff_no_real_roots]
  constructor
  · rintro ⟨-, hroots⟩
    refine ⟨fun him ↦ hroots l₁.re ?_, fun him ↦ hroots l₂.re ?_⟩
    · rw [hsplit, show (l₁.re : ℂ) = l₁ from Complex.ext rfl (by simp [him])]; simp
    · rw [hsplit, show (l₂.re : ℂ) = l₂ from Complex.ext rfl (by simp [him])]; simp
  · rintro ⟨hl₁im, hl₂im⟩
    refine ⟨ha, fun t ht ↦ ?_⟩
    rw [hsplit] at ht
    rcases mul_eq_zero.mp ht with (ht₁ | hroot₂)
    · rcases mul_eq_zero.mp ht₁ with ha0 | hroot₁
      · exact ha ha0
      · have him1 := congrArg Complex.im hroot₁
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at him1
        exact hl₁im (by linarith)
    · have him2 := congrArg Complex.im hroot₂
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at him2
      exact hl₂im (by linarith)

/-- When `c ≠ 0`, the strong ellipticity inequality `det(A + 2 α B + β C) ≠ 0` for all
`α² ≤ β` automatically implies ellipticity (`IsEllipticCoeffs a b c`). -/
theorem isStronglyEllipticCoeffs_iff_c_ne_zero_and_forall_sq_le {a b c : ℂ} :
    IsStronglyEllipticCoeffs a b c ↔
      c ≠ 0 ∧ ∀ α β : ℝ, α ^ 2 ≤ β →
        (skewSymmMatrix a + (2 * α) • skewSymmMatrix b + β • skewSymmMatrix c).det ≠ 0 := by
  rw [isStronglyEllipticCoeffs_iff]
  constructor
  · rintro ⟨hell, hstrong⟩
    refine ⟨?_, hstrong⟩
    have hc := ((isEllipticCoeffs_iff_no_real_roots a b c).mp hell).2 0
    simpa using hc
  · rintro ⟨hc, hstrong⟩
    refine ⟨(isEllipticCoeffs_iff_no_real_roots a b c).mpr ⟨?_, fun t ht ↦ ?_⟩, hstrong⟩
    · have ha := (skewSymmMatrix_comb_det_ne_zero_iff a b c 0 0).mp (hstrong 0 0 (by norm_num))
      simpa using ha
    · by_cases ht0 : t = 0
      · subst ht0; apply hc; simpa using ht
      · have hα := (skewSymmMatrix_comb_det_ne_zero_iff a b c t⁻¹ (t⁻¹ ^ 2)).mp
          (hstrong t⁻¹ (t⁻¹ ^ 2) le_rfl)
        apply hα
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        have hid : a + ((2 * t⁻¹ : ℝ) : ℂ) * b + ((t⁻¹ ^ 2 : ℝ) : ℂ) * c =
            (a * (t : ℂ) ^ 2 + 2 * b * (t : ℂ) + c) / (t : ℂ) ^ 2 := by
          push_cast; field_simp [htC]
        rw [hid, ht, zero_div]

/-- The Laplacian `(a, b, c) = (1, 0, 1)` is strongly elliptic. -/
theorem isStronglyEllipticCoeffs_laplacian : IsStronglyEllipticCoeffs 1 0 1 := by
  have hsplit : ∀ t : ℂ,
      (1 : ℂ) * t ^ 2 + 2 * 0 * t + 1 = 1 * (t - Complex.I) * (t - (-Complex.I)) := fun t ↦ by
    ring_nf; simp only [Complex.I_sq]; ring
  rw [isStronglyEllipticCoeffs_iff_opposite_halfPlanes one_ne_zero hsplit]; norm_num

/-- Counterexample showing that the misprinted inequality `α ≤ β ^ 2` in
`main.tex` (line 118) fails even for the Laplacian
`a = 1, b = 0, c = 1` at `α = 0, β = -1`. -/
theorem laplacian_not_forall_le_sq :
    ¬ (∀ α β : ℝ, α ≤ β ^ 2 →
      (skewSymmMatrix (1 : ℂ) + (2 * α) • skewSymmMatrix 0 +
        β • skewSymmMatrix 1).det ≠ 0) := fun h ↦ h 0 (-1) (by norm_num) (by simp)

/-! ### 2. Differential operators and canonical reduction -/

/-- Second-order constant-coefficient complex PDE operator
`a ∂_x² f + 2 b ∂_x ∂_y f + c ∂_y² f`. -/
noncomputable def secondOrderComplexPDE (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 +
    2 * b * fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 +
    c * fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I

/-- Unfolding lemma for `secondOrderComplexPDE`. -/
theorem secondOrderComplexPDE_def (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    secondOrderComplexPDE a b c f z =
      a * fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 +
        2 * b * fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 +
        c * fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I := rfl

private theorem fderiv_re_im_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ f z v =
      (fderiv ℝ (fun w ↦ (f w).re) z v : ℂ) +
        Complex.I * (fderiv ℝ (fun w ↦ (f w).im) z v : ℂ) := by
  have hre : fderiv ℝ (fun w ↦ (f w).re) z = Complex.reCLM.comp (fderiv ℝ f z) :=
    (Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun w ↦ (f w).im) z = Complex.imCLM.comp (fderiv ℝ f z) :=
    (Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [hre, him]; simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]
  rw [mul_comm]; exact (Complex.re_add_im (fderiv ℝ f z v)).symm

private theorem fderiv_fderiv_re_im_apply {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (v₁ v₂ : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w v₁) z v₂ =
      (fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w v₁) z v₂ : ℂ) +
        Complex.I * (fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w v₁) z v₂ : ℂ) := by
  have hDv₁ : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v₁) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt two_ne_zero
  have hre_ev : (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w v₁) =ᶠ[𝓝 z]
      fun w ↦ (fderiv ℝ f w v₁).re := hev.mono fun _ hw ↦ by simp [fderiv_re_im_apply hw v₁]
  have him_ev : (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w v₁) =ᶠ[𝓝 z]
      fun w ↦ (fderiv ℝ f w v₁).im := hev.mono fun _ hw ↦ by simp [fderiv_re_im_apply hw v₁]
  rw [hre_ev.fderiv_eq, him_ev.fderiv_eq]; exact fderiv_re_im_apply hDv₁ v₂

/-- For a `C²` function `f` at `z`, splitting `secondOrderComplexPDE a b c f z` into real and
imaginary parts gives the `2 × 2` real skew-symmetric system on `(re ∘ f, im ∘ f)`. -/
theorem secondOrderComplexPDE_re_im_eq {a b c : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    ![(secondOrderComplexPDE a b c f z).re, (secondOrderComplexPDE a b c f z).im] =
      (skewSymmMatrix a).mulVec
          ![fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w 1) z 1,
            fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w 1) z 1] +
        (2 : ℝ) • (skewSymmMatrix b).mulVec
          ![fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w Complex.I) z 1,
            fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w Complex.I) z 1] +
        (skewSymmMatrix c).mulVec
          ![fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w Complex.I) z Complex.I,
            fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w Complex.I) z Complex.I] := by
  have hxx := fderiv_fderiv_re_im_apply hf 1 1
  have hxy := fderiv_fderiv_re_im_apply hf Complex.I 1
  have hyy := fderiv_fderiv_re_im_apply hf Complex.I Complex.I
  rw [show fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w 1) z 1 =
      (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1).re by rw [hxx]; simp,
    show fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w 1) z 1 =
      (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1).im by rw [hxx]; simp,
    show fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w Complex.I) z 1 =
      (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1).re by rw [hxy]; simp,
    show fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w Complex.I) z 1 =
      (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1).im by rw [hxy]; simp,
    show fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w Complex.I) z Complex.I =
      (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I).re by rw [hyy]; simp,
    show fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w Complex.I) z Complex.I =
      (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I).im by rw [hyy]; simp,
    skewSymmMatrix_mulVec, skewSymmMatrix_mulVec, skewSymmMatrix_mulVec]
  ext i; fin_cases i <;> simp [secondOrderComplexPDE_def] <;> ring

/-- Equivalence on `C²` functions between `secondOrderComplexPDE a b c f z = 0` and the real
`2 × 2` skew-symmetric PDE system on `(re ∘ f, im ∘ f)`. -/
theorem secondOrderComplexPDE_eq_zero_iff_skewSymmMatrix {a b c : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    secondOrderComplexPDE a b c f z = 0 ↔
      (skewSymmMatrix a).mulVec
          ![fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w 1) z 1,
            fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w 1) z 1] +
        (2 : ℝ) • (skewSymmMatrix b).mulVec
          ![fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w Complex.I) z 1,
            fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w Complex.I) z 1] +
        (skewSymmMatrix c).mulVec
          ![fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).re) w Complex.I) z Complex.I,
            fderiv ℝ (fun w ↦ fderiv ℝ (fun t ↦ (f t).im) w Complex.I) z Complex.I] = 0 := by
  rw [← secondOrderComplexPDE_re_im_eq hf]
  exact ⟨fun h ↦ by simp [h], fun h ↦ Complex.ext (congrFun h 0) (congrFun h 1)⟩

/-- The canonical perturbation elliptic operator `∂ (conj ∂ f) + τ ∂² f`. -/
noncomputable def perturbationEllipticOp (τ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv f w 1) z 1 +
    (τ : ℂ) * TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv f w 1) z 1

/-- Unfolding lemma for `perturbationEllipticOp`. -/
theorem perturbationEllipticOp_def (τ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    perturbationEllipticOp τ f z =
      TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv f w 1) z 1 +
        (τ : ℂ) * TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv f w 1) z 1 := rfl

private noncomputable def dirComb (s : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + s * fderiv ℝ f w Complex.I)

private theorem dirComb_neg_I (f : ℂ → ℂ) (w : ℂ) :
    dirComb (-Complex.I) f w = TauCeti.wirtingerDeriv f w 1 := by
  rw [dirComb, TauCeti.wirtingerDeriv_apply]; simp [smul_eq_mul, sub_eq_add_neg, neg_mul]

private theorem dirComb_I (f : ℂ → ℂ) (w : ℂ) :
    dirComb Complex.I f w = TauCeti.conjWirtingerDeriv f w 1 := by
  rw [dirComb, TauCeti.conjWirtingerDeriv_apply]; simp [smul_eq_mul]

private theorem fderiv_dirComb_apply_one (s : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (v : ℂ) :
    fderiv ℝ (dirComb s f) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z v +
        s * fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z v) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd : HasFDerivAt (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + s * fderiv ℝ f w Complex.I))
      ((2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z +
        s • fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z)) z :=
    ((hD.clm_apply (differentiableAt_const _)).hasFDerivAt.add
      ((hD.clm_apply (differentiableAt_const _)).hasFDerivAt.const_mul s)).const_mul (2 : ℂ)⁻¹
  change fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + s * fderiv ℝ f w Complex.I)) z v = _
  rw [hd.fderiv]; simp only [smul_apply, add_apply, smul_eq_mul]

private theorem sndFDeriv_symm_one_I {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hD (differentiableAt_const _),
    fderiv_clm_apply hD (differentiableAt_const _)]
  simpa using ((hf.isSymmSndFDerivAt (by simp)).eq 1 Complex.I).symm

/-- On `C²` functions, `4 * perturbationEllipticOp τ f z` equals
`secondOrderComplexPDE (1 + τ) (-I * τ) (1 - τ) f z`. -/
theorem four_mul_perturbationEllipticOp_eq (τ : ℝ) {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    4 * perturbationEllipticOp τ f z =
      secondOrderComplexPDE (1 + (τ : ℂ)) (-Complex.I * (τ : ℂ)) (1 - (τ : ℂ)) f z := by
  rw [perturbationEllipticOp_def, TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one]
  simp_rw [← dirComb_I, ← dirComb_neg_I]
  rw [fderiv_dirComb_apply_one Complex.I hf 1, fderiv_dirComb_apply_one Complex.I hf Complex.I,
    fderiv_dirComb_apply_one (-Complex.I) hf 1, fderiv_dirComb_apply_one (-Complex.I) hf Complex.I,
    sndFDeriv_symm_one_I hf, secondOrderComplexPDE_def]
  ring_nf; simp only [Complex.I_sq]; ring

/-- At `τ = 0`, `4 * perturbationEllipticOp 0 f z` is the Laplacian of `f`. -/
theorem four_mul_perturbationEllipticOp_zero_eq_laplacian {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    4 * perturbationEllipticOp 0 f z = Δ f z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [four_mul_perturbationEllipticOp_eq 0 hf, secondOrderComplexPDE_def,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD]
  simp

/-- At `τ = 0`, `4 * perturbationEllipticOp 0 f z` equals
`(Δ (re ∘ f) z : ℂ) + I * (Δ (im ∘ f) z : ℂ)`. -/
theorem four_mul_perturbationEllipticOp_zero_eq {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    4 * perturbationEllipticOp 0 f z =
      (Δ (fun w ↦ (f w).re) z : ℂ) + Complex.I * (Δ (fun w ↦ (f w).im) z : ℂ) := by
  rw [four_mul_perturbationEllipticOp_zero_eq_laplacian hf]
  have hre : Δ (fun w ↦ (f w).re) z = (Δ f z).re := by
    simpa [Function.comp_def] using hf.laplacian_CLM_comp_left (l := Complex.reCLM)
  have him : Δ (fun w ↦ (f w).im) z = (Δ f z).im := by
    simpa [Function.comp_def] using hf.laplacian_CLM_comp_left (l := Complex.imCLM)
  rw [hre, him, mul_comm]; exact (Complex.re_add_im (Δ f z)).symm

private theorem exists_complex_sq_eq (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  have hre := abs_le.mp (Complex.abs_re_le_norm w)
  have hx0 : 0 ≤ (‖w‖ + w.re) / 2 := by linarith
  have hy0 : 0 ≤ (‖w‖ - w.re) / 2 := by linarith
  set x := Real.sqrt ((‖w‖ + w.re) / 2); set y := Real.sqrt ((‖w‖ - w.re) / 2)
  have hxy : 2 * x * y = |w.im| := by
    have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq : (2 * x * y) ^ 2 = |w.im| ^ 2 := by
      calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
        _ = 4 * ((‖w‖ + w.re) / 2) * ((‖w‖ - w.re) / 2) := by
            rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
        _ = ‖w‖ ^ 2 - w.re ^ 2 := by ring
        _ = |w.im| ^ 2 := by rw [hnorm, sq_abs]; ring
    exact (sq_eq_sq₀ (by positivity) (abs_nonneg w.im)).mp hsq
  refine ⟨(x : ℂ) + Complex.I * ((if 0 ≤ w.im then y else -y : ℝ) : ℂ), ?_⟩
  apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero, add_zero, one_mul]
  · split_ifs <;> linarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  · split_ifs with him
    · linarith [abs_of_nonneg him, hxy]
    · linarith [abs_of_neg (lt_of_not_ge him), hxy]

private noncomputable def basisLinearEquiv (u₁ u₂ : ℂ)
    (hdet : u₁.re * u₂.im - u₁.im * u₂.re ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  let d : ℝ := u₁.re * u₂.im - u₁.im * u₂.re
  let F : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ z.re • u₁ + z.im • u₂
      map_add' := fun z w ↦ by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
      map_smul' := fun r z ↦ by
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply, mul_smul,
          smul_add] }
  let G : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦
        Complex.ofReal ((w.re * u₂.im - w.im * u₂.re) / d) +
          Complex.I * Complex.ofReal ((u₁.re * w.im - u₁.im * w.re) / d)
      map_add' := fun w₁ w₂ ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r w ↦ by apply Complex.ext <;> simp <;> ring }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := F, invFun := G
      left_inv := fun z ↦ by
        have hdet1 : u₁.re * u₂.im - u₂.re * u₁.im ≠ 0 := by rwa [mul_comm u₂.re u₁.im]
        apply Complex.ext <;> simp only [F, G, d, LinearMap.coe_mk, AddHom.coe_mk,
          Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, add_zero, one_mul] <;> field_simp [hdet1] <;> ring
      right_inv := fun w ↦ by
        have hdet2 : u₂.im * u₁.re - u₂.re * u₁.im ≠ 0 := by
          rwa [mul_comm u₂.im u₁.re, mul_comm u₂.re u₁.im]
        apply Complex.ext <;> simp only [F, G, d, LinearMap.coe_mk, AddHom.coe_mk,
          Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, add_zero, one_mul] <;> field_simp [hdet2] <;> ring }

private theorem fderiv_fderiv_comp_CLE {f : ℂ → ℂ} (T : ℂ ≃L[ℝ] ℂ) {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (T z)) (v₁ v₂ : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (f ∘ T) w v₁) z v₂ =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (T v₁)) (T z) (T v₂) := by
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (T w) :=
    T.continuous.continuousAt.eventually
      ((hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero)
  have h1 : (fun w ↦ fderiv ℝ (f ∘ T) w v₁) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ f (T w) (T v₁) :=
    hev.mono fun w hw ↦ by
      have hc := (hw.hasFDerivAt.comp w T.hasFDerivAt).fderiv
      change fderiv ℝ (f ∘ T) w v₁ = _; rw [hc]; simp
  have hDv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (T v₁)) (T z) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  rw [h1.fderiv_eq]
  change fderiv ℝ ((fun y ↦ fderiv ℝ f y (T v₁)) ∘ T) z v₂ = _
  rw [(hDv.hasFDerivAt.comp z T.hasFDerivAt).fderiv]; simp

/-- **Canonical reduction of strongly elliptic constant-coefficient PDEs**: every strongly elliptic
operator `a ∂_x² + 2 b ∂_x ∂_y + c ∂_y²` reduces via a real-linear change of variables `T` and a
nonzero complex factor `κ` to `κ * (∂ (conj ∂ f) + τ ∂² f)` with `0 ≤ τ < 1`. -/
theorem exists_canonical_reduction_of_isStronglyEllipticCoeffs {a b c : ℂ}
    (h : IsStronglyEllipticCoeffs a b c) :
    ∃ (T : ℂ ≃L[ℝ] ℂ) (κ : ℂ) (τ : ℝ), κ ≠ 0 ∧ 0 ≤ τ ∧ τ < 1 ∧
      ∀ (f : ℂ → ℂ) (z : ℂ), ContDiffAt ℝ 2 f (T z) →
        secondOrderComplexPDE a b c (f ∘ T) z = κ * perturbationEllipticOp τ f (T z) := by
  have ha : a ≠ 0 := ((isEllipticCoeffs_iff_no_real_roots a b c).mp h.isEllipticCoeffs).1
  obtain ⟨s, hs⟩ := exists_complex_sq_eq (b ^ 2 - a * c)
  set l₁ : ℂ := (-b + s) / a; set l₂ : ℂ := (-b - s) / a
  have hsplit : ∀ t : ℂ, a * t ^ 2 + 2 * b * t + c = a * (t - l₁) * (t - l₂) := fun t ↦ by
    dsimp [l₁, l₂]; rw [show a * t ^ 2 + 2 * b * t + c = a * t ^ 2 + 2 * b * t +
      (b ^ 2 - s ^ 2) / a by rw [hs]; field_simp [ha]; ring]; field_simp [ha]; ring
  have him : l₁.im * l₂.im < 0 := (isStronglyEllipticCoeffs_iff_opposite_halfPlanes ha hsplit).mp h
  have hl₁im : l₁.im ≠ 0 := fun h0 ↦ by simp [h0] at him
  have hl₁₂ : l₁ ≠ l₂ := fun heq ↦ by rw [heq] at him; nlinarith [sq_nonneg l₂.im]
  obtain ⟨hc, h2b⟩ := coeffs_of_split hsplit
  set q : ℂ := (conj l₁ - l₂) / (l₁ - l₂)
  have hqnorm_lt : ‖q‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg q), ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
      div_lt_one (Complex.normSq_pos.mpr (sub_ne_zero.mpr hl₁₂)),
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im]; nlinarith
  obtain ⟨ζ, hζnorm, hζq⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ^ 2 * q = (‖q‖ : ℂ) := by
    by_cases hq0 : q = 0
    · exact ⟨1, by simp, by simp [hq0]⟩
    · obtain ⟨ζ, hζ⟩ := exists_complex_sq_eq ((‖q‖ : ℂ) / q)
      have hnorm : ‖ζ‖ ^ 2 = 1 := by
        rw [← norm_pow, hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q),
          div_self (norm_ne_zero_iff.mpr hq0)]
      exact ⟨ζ, by nlinarith [norm_nonneg ζ], by rw [hζ, div_mul_cancel₀ _ hq0]⟩
  have hζmul : conj ζ * ζ = 1 := by rw [Complex.conj_mul', hζnorm]; norm_num
  set u₁ : ℂ := ζ * conj l₁; set u₂ : ℂ := ζ
  have hdet : u₁.re * u₂.im - u₁.im * u₂.re ≠ 0 := by
    have hval : u₁.re * u₂.im - u₁.im * u₂.re = (conj u₁ * u₂).im := by simp; ring
    have hprod : conj u₁ * u₂ = l₁ := by
      dsimp [u₁, u₂]; rw [map_mul, conj_conj]
      calc conj ζ * l₁ * ζ = l₁ * (conj ζ * ζ) := by ring
        _ = l₁ := by rw [hζmul, mul_one]
    rw [hval, hprod]; exact hl₁im
  let T : ℂ ≃L[ℝ] ℂ := basisLinearEquiv u₁ u₂ hdet
  set τ : ℝ := ‖q‖; set κ : ℂ := a * (l₁ - l₂) * (conj l₁ - l₁)
  have hκ0 : κ ≠ 0 := by
    have h1 : conj l₁ - l₁ ≠ 0 := fun h0 ↦ by
      have him0 := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him0
      exact hl₁im (by linarith)
    exact mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hl₁₂)) h1
  refine ⟨T, κ, τ, hκ0, norm_nonneg q, hqnorm_lt, fun f z hf ↦ ?_⟩
  have hT1 : T 1 = u₁ := by change (1 : ℂ).re • u₁ + (1 : ℂ).im • u₂ = u₁; simp
  have hTI : T Complex.I = u₂ := by change Complex.I.re • u₁ + Complex.I.im • u₂ = u₂; simp
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (T z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set H : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ f) (T z)
  have hHsymm : H 1 Complex.I = H Complex.I 1 := (hf.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have hH_eval (v₁ v₂ : ℂ) : fderiv ℝ (fun y ↦ fderiv ℝ f y v₁) (T z) v₂ = H v₂ v₁ := by
    rw [fderiv_clm_apply hD (differentiableAt_const _)]; simp [H]
  have hH_exp (u v : ℂ) : H u v = (u.re * v.re : ℝ) • H 1 1 +
      (u.re * v.im + u.im * v.re : ℝ) • H Complex.I 1 +
      (u.im * v.im : ℝ) • H Complex.I Complex.I := by
    have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hu, hv]
    simp only [map_add, map_smul, add_apply, smul_apply, hHsymm]; module
  have hζq' : ζ ^ 2 * (conj l₁ - l₂) = (τ : ℂ) * (l₁ - l₂) := by
    have hm := congrArg (· * (l₁ - l₂)) hζq; dsimp [q] at hm
    rw [mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hl₁₂)] at hm; simpa [τ] using hm
  have hst1 : conj u₁ = conj ζ * l₁ := by simp [u₁, mul_comm]
  have hst2 : conj u₂ = conj ζ := rfl
  have hzero : a * l₁ ^ 2 + 2 * b * l₁ + c = 0 := by rw [hsplit l₁]; simp
  have hA : a * u₁ ^ 2 + 2 * b * u₁ * u₂ + c * u₂ ^ 2 = κ * (τ : ℂ) := by
    rw [h2b, hc]; dsimp [u₁, u₂, κ]; linear_combination a * (conj l₁ - l₁) * hζq'
  have hB : a * conj u₁ ^ 2 + 2 * b * conj u₁ * conj u₂ + c * conj u₂ ^ 2 = 0 := by
    rw [hst1, hst2, show a * (conj ζ * l₁) ^ 2 + 2 * b * (conj ζ * l₁) * conj ζ + c * conj ζ ^ 2 =
      (conj ζ) ^ 2 * (a * l₁ ^ 2 + 2 * b * l₁ + c) by ring, hzero, mul_zero]
  have hC : 2 * a * u₁ * conj u₁ + 2 * b * (u₁ * conj u₂ + conj u₁ * u₂) +
      2 * c * u₂ * conj u₂ = κ := by
    rw [h2b, hc, hst1, hst2]; dsimp [u₁, u₂, κ]
    calc _ = (conj ζ * ζ) * (a * (l₁ - l₂) * (conj l₁ - l₁)) := by ring
      _ = _ := by rw [hζmul, one_mul]
  have hre_coe (w : ℂ) : (w.re : ℂ) = (w + conj w) / 2 := by apply Complex.ext <;> simp
  have him_coe (w : ℂ) : (w.im : ℂ) = -Complex.I * (w - conj w) / 2 := by apply Complex.ext <;> simp
  have hc11 : a * (u₁.re : ℂ) ^ 2 + 2 * b * (u₁.re : ℂ) * (u₂.re : ℂ) +
      c * (u₂.re : ℂ) ^ 2 = (κ / 4) * (1 + (τ : ℂ)) := by
    rw [hre_coe u₁, hre_coe u₂]; linear_combination (hA + hB + hC) / 4
  have hc12 : 2 * (a * (u₁.re : ℂ) * (u₁.im : ℂ) +
      b * ((u₁.re : ℂ) * (u₂.im : ℂ) + (u₂.re : ℂ) * (u₁.im : ℂ)) +
      c * (u₂.re : ℂ) * (u₂.im : ℂ)) = (κ / 4) * (2 * (-Complex.I * (τ : ℂ))) := by
    rw [hre_coe u₁, hre_coe u₂, him_coe u₁, him_coe u₂]
    linear_combination (-Complex.I / 2) * (hA - hB)
  have hc22 : a * (u₁.im : ℂ) ^ 2 + 2 * b * (u₁.im : ℂ) * (u₂.im : ℂ) +
      c * (u₂.im : ℂ) ^ 2 = (κ / 4) * (1 - (τ : ℂ)) := by
    rw [him_coe u₁, him_coe u₂]
    have hcalc : a * (-Complex.I * (u₁ - conj u₁) / 2) ^ 2 +
        2 * b * (-Complex.I * (u₁ - conj u₁) / 2) * (-Complex.I * (u₂ - conj u₂) / 2) +
        c * (-Complex.I * (u₂ - conj u₂) / 2) ^ 2 = (-Complex.I) ^ 2 * ((a * (u₁ - conj u₁) ^ 2 +
          2 * b * (u₁ - conj u₁) * (u₂ - conj u₂) + c * (u₂ - conj u₂) ^ 2) / 4) := by ring
    rw [hcalc, neg_sq, Complex.I_sq]; linear_combination (-1 / 4 : ℂ) * (hA + hB - hC)
  rw [show κ * perturbationEllipticOp τ f (T z) =
      (κ / 4) * secondOrderComplexPDE (1 + (τ : ℂ)) (-Complex.I * (τ : ℂ)) (1 - (τ : ℂ))
        f (T z) by rw [← four_mul_perturbationEllipticOp_eq τ hf]; ring,
    secondOrderComplexPDE_def, fderiv_fderiv_comp_CLE T hf, fderiv_fderiv_comp_CLE T hf,
    fderiv_fderiv_comp_CLE T hf, hT1, hTI, hH_eval, hH_eval, hH_eval,
    hH_exp u₁ u₁, hH_exp u₁ u₂, hH_exp u₂ u₂, secondOrderComplexPDE_def,
    hH_eval 1 1, (by rw [hH_eval Complex.I 1, hHsymm] :
      fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) (T z) 1 = H Complex.I 1),
    hH_eval Complex.I Complex.I]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add]
  linear_combination H 1 1 * hc11 + H Complex.I 1 * hc12 + H Complex.I Complex.I * hc22

/-- A function `f : ℂ → ℂ` is a classical solution of `perturbationEllipticOp τ f = 0` on `Ω`
if it is `C²` on `Ω` and `perturbationEllipticOp τ f z = 0` for all `z ∈ Ω`. -/
def IsClassicalEllipticSol (τ : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ContDiffOn ℝ 2 f Ω ∧ ∀ z ∈ Ω, perturbationEllipticOp τ f z = 0

/-- Unfolding lemma for `IsClassicalEllipticSol`. -/
theorem isClassicalEllipticSol_iff (τ : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsClassicalEllipticSol τ f Ω ↔
      ContDiffOn ℝ 2 f Ω ∧ ∀ z ∈ Ω, perturbationEllipticOp τ f z = 0 := Iff.rfl

/-- A function `f : ℂ → ℂ` solves the Dirichlet problem for `perturbationEllipticOp τ` on `Ω`
with boundary data `h` if `f` is continuous on `closure Ω`, solves `perturbationEllipticOp τ f = 0`
classically on `Ω`, and agrees with `h` on `frontier Ω`. -/
def IsDirichletProblemSol (τ : ℝ) (Ω : Set ℂ) (h f : ℂ → ℂ) : Prop :=
  ContinuousOn f (closure Ω) ∧ IsClassicalEllipticSol τ f Ω ∧ Set.EqOn f h (frontier Ω)

/-- Unfolding lemma for `IsDirichletProblemSol`. -/
theorem isDirichletProblemSol_iff (τ : ℝ) (Ω : Set ℂ) (h f : ℂ → ℂ) :
    IsDirichletProblemSol τ Ω h f ↔
      ContinuousOn f (closure Ω) ∧ IsClassicalEllipticSol τ f Ω ∧ Set.EqOn f h (frontier Ω) :=
  Iff.rfl

/-- A function `f : ℂ → ℂ` is a distributional solution of `perturbationEllipticOp τ f = 0` on `Ω`
if it is locally integrable on `Ω` and `∫ z in Ω, f z * perturbationEllipticOp τ φ z = 0` for
every compactly supported `C²` test function `φ : ℂ → ℂ` with `tsupport φ ⊆ Ω`. -/
def IsDistributionalEllipticSol (τ : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  LocallyIntegrableOn f Ω volume ∧
    ∀ φ : ℂ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, f z * perturbationEllipticOp τ φ z = 0

/-- Unfolding lemma for `IsDistributionalEllipticSol`. -/
theorem isDistributionalEllipticSol_iff (τ : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsDistributionalEllipticSol τ f Ω ↔
      LocallyIntegrableOn f Ω volume ∧
        ∀ φ : ℂ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ z in Ω, f z * perturbationEllipticOp τ φ z = 0 := Iff.rfl

/-- Explicit non-holomorphic classical solution witness: `z ↦ (z - τ * conj z) ^ 2` solves
`perturbationEllipticOp τ f = 0` on every set `Ω`. -/
theorem isClassicalEllipticSol_sub_tau_conj_sq (τ : ℝ) (Ω : Set ℂ) :
    IsClassicalEllipticSol τ (fun z ↦ (z - (τ : ℂ) * conj z) ^ 2) Ω := by
  let f : ℂ → ℂ := fun z ↦ (z - (τ : ℂ) * conj z) ^ 2
  have hf_smooth : ContDiff ℝ 2 f :=
    ((contDiff_id.sub (contDiff_const.mul Complex.conjCLE.contDiff)).pow 2).of_le le_top
  refine ⟨hf_smooth.contDiffOn, fun z _ ↦ ?_⟩
  have hL : ∀ w, HasFDerivAt (fun t : ℂ ↦ t - (τ : ℂ) * conj t)
      (ContinuousLinearMap.id ℝ ℂ - (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap) w :=
    fun w ↦ (hasFDerivAt_id w).sub ((Complex.conjCLE.hasFDerivAt (x := w)).const_mul (τ : ℂ))
  have hfderiv (w : ℂ) : fderiv ℝ f w = (2 * (w - (τ : ℂ) * conj w)) •
      (ContinuousLinearMap.id ℝ ℂ - (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap) := by
    rw [((hL w).pow 2).fderiv]; ext v; simp [smul_eq_mul]
  have hL1 : (ContinuousLinearMap.id ℝ ℂ -
      (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap) 1 = 1 - (τ : ℂ) := by simp
  have hLI : (ContinuousLinearMap.id ℝ ℂ -
      (τ : ℂ) • Complex.conjCLE.toContinuousLinearMap) Complex.I = (1 + (τ : ℂ)) * Complex.I := by
    simp; ring
  have hdbar : (fun w ↦ TauCeti.conjWirtingerDeriv f w 1) =
      fun w ↦ -2 * (τ : ℂ) * (w - (τ : ℂ) * conj w) := funext fun w ↦ by
    rw [TauCeti.conjWirtingerDeriv_apply, hfderiv w]
    simp only [smul_eq_mul, mul_one, smul_apply, hL1, hLI]
    linear_combination ((w - (τ : ℂ) * conj w) * (1 + (τ : ℂ))) * Complex.I_sq
  have hdz : (fun w ↦ TauCeti.wirtingerDeriv f w 1) =
      fun w ↦ 2 * (w - (τ : ℂ) * conj w) := funext fun w ↦ by
    rw [TauCeti.wirtingerDeriv_apply, hfderiv w]
    simp only [smul_eq_mul, mul_one, smul_apply, hL1, hLI]
    linear_combination -((w - (τ : ℂ) * conj w) * (1 + (τ : ℂ))) * Complex.I_sq
  have hd_lin (c w : ℂ) :
      TauCeti.wirtingerDeriv (fun t ↦ c * (t - (τ : ℂ) * conj t)) w 1 = c := by
    rw [TauCeti.wirtingerDeriv_apply, ((hL w).const_mul c).fderiv]
    simp only [smul_eq_mul, mul_one, smul_apply, hL1, hLI]
    linear_combination -(c * (1 + (τ : ℂ)) / 2) * Complex.I_sq
  rw [perturbationEllipticOp_def, hdbar, hdz, hd_lin (-2 * (τ : ℂ)) z, hd_lin 2 z]; ring

/-- Non-holomorphic Dirichlet problem witness: `z ↦ (z - τ * conj z) ^ 2` solves the Dirichlet
problem for `perturbationEllipticOp τ` on `Ω` with its own boundary values. -/
theorem isDirichletProblemSol_sub_tau_conj_sq (τ : ℝ) (Ω : Set ℂ) :
    IsDirichletProblemSol τ Ω (fun z ↦ (z - (τ : ℂ) * conj z) ^ 2)
      (fun z ↦ (z - (τ : ℂ) * conj z) ^ 2) :=
  ⟨((continuous_id.sub (continuous_const.mul Complex.continuous_conj)).pow 2).continuousOn,
    isClassicalEllipticSol_sub_tau_conj_sq τ Ω, fun _ _ ↦ rfl⟩

end Papers.arxiv_2105_13063
