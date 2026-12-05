module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A closed-form
   multigrid smoothing factor for an additive Vanka-type smoother applied to the Poisson
   equation", arXiv:2111.03190, https://arxiv.org/abs/2111.03190. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03190.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Additive Vanka Smoothers and Local Fourier Analysis

Local Fourier analysis (LFA) symbols, patch matrices and inverses, stencil representations, and
closed-form optimal smoothing factors for point-wise damped Jacobi, element-wise additive Vanka,
and vertex-wise additive Vanka smoothers applied to the 1D finite-difference Poisson equation.

## Main declarations

* `Papers.arxiv_2111_03190.laplaceStencil1D`, `Papers.arxiv_2111_03190.laplaceSymbol1D`, and
  `Papers.arxiv_2111_03190.laplaceStencil1D_fourier_sum`: the 3-point finite-difference Laplacian
  stencil `h⁻² [-1, 2, -1]` and its Fourier symbol `2 h⁻² (1 - cos θ)`.
* `Papers.arxiv_2111_03190.jacobiSymbol1D` and
  `Papers.arxiv_2111_03190.jacobi1D_opt_smoothing_factor`: the 1D damped Jacobi smoother symbol
  `h² / 2` and its optimal smoothing factor `μ_opt = 1 / 3` uniquely attained at `ω = 2 / 3`.
* `Papers.arxiv_2111_03190.vankaElemPatchMat1D`, `Papers.arxiv_2111_03190.vankaElemPatchInv1D`,
  `Papers.arxiv_2111_03190.vankaElemSymbol1D`, `Papers.arxiv_2111_03190.vankaElemStencil1D`,
  `Papers.arxiv_2111_03190.femMassStencil1D`, and
  `Papers.arxiv_2111_03190.vankaElem1D_opt_smoothing_factor`: 1D element-wise additive Vanka
  patch matrix/inverse, relative Fourier symbol `(h² / 3)(2 + cos θ)`, equivalence `M_e = h M_fe`
  with the 1D linear finite-element mass stencil, and optimal smoothing factor `μ_{e,opt} = 1 / 17`
  uniquely attained at `ω = 12 / 17` (Theorem 3.1).
* `Papers.arxiv_2111_03190.vankaVertPatchMat1D`, `Papers.arxiv_2111_03190.vankaVertPatchInv1D`,
  `Papers.arxiv_2111_03190.vankaVertSymbol1D`, `Papers.arxiv_2111_03190.vankaVertStencil1D`,
  and `Papers.arxiv_2111_03190.vankaVert1D_opt_smoothing_factor`: 1D vertex-wise additive Vanka
  patch matrix/inverse, relative Fourier symbol `(h² / 6)(5 + 4 cos θ + cos 2θ)`, 5-point stencil
  `(h² / 12)[1, 4, 10, 4, 1]`, and optimal smoothing factor `μ_{v,opt} = 1 / 26` uniquely attained
  at `ω = 81 / 104` (Theorem 3.2).

## Source correspondence

`mass_Vanka.tex` (`arXiv:2111.03190`):
* Section 1, eq. ``, and Section 3.1.1, eq. ``:
  `laplaceStencil1D`, `laplaceSymbol1D`, `laplaceStencil1D_fourier_sum`.
* Section 3, Table 1 (``) and Section 3.1.1: `jacobiSymbol1D`,
  `jacobi1D_opt_smoothing_factor`.
* Section 3.1.1, eqs. ``, ``, and
  Theorem 3.1 (``): `vankaElemPatchMat1D`, `vankaElemPatchInv1D`,
  `vankaElemPhi1D`, `vankaElemV1D`, `vankaElemW1D`, `vankaElemSymbol1D`,
  `vankaElemSymbol1D_eq_quadForm`, `vankaElemStencil1D`, `femMassStencil1D`,
  `vankaElemStencil1D_eq_smul_femMassStencil1D`, `vankaElem1D_opt_smoothing_factor`.
* Section 3.1.2, eqs. ``, ``,
  Theorem 3.2 (``): `vankaVertPatchMat1D`, `vankaVertPatchInv1D`,
  `vankaVertPhi1D`, `vankaVertV1D`, `vankaVertW1D`, `vankaVertSymbol1D`,
  `vankaVertSymbol1D_eq_quadForm`, `vankaVertStencil1D`, `vankaVert1D_opt_smoothing_factor`.

## Formalization Notes

* Section 3.1.2, eq. ``: the displayed expansion prints
  `4 e^{-\iota 2\theta}` in place of `e^{-\iota 2\theta}`; `vankaVertSymbol1D` and
  `vankaVertSymbol1D_eq_quadForm` formalize the exact quadratic-form and stencil symbol
  `(h² / 6)(5 + 4 cos θ + cos 2θ)`.
-/

public section

namespace Papers.arxiv_2111_03190

open scoped BigOperators Matrix

noncomputable section

private lemma exp_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I) = 2 * (Real.cos θ : ℂ) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.cos θ + Complex.sin θ * Complex.I :=
    Complex.exp_mul_I θ
  have h2 : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.cos θ - Complex.sin θ * Complex.I := by
    have heq : (-(θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, Complex.ofReal_cos]
  ring

private lemma exp_two_add_exp_neg_two_mul_I (θ : ℝ) :
    Complex.exp (2 * θ * Complex.I) + Complex.exp (-2 * θ * Complex.I) =
      2 * (Real.cos (2 * θ) : ℂ) := by
  have h1 : (2 * θ * Complex.I : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : (-2 * θ * Complex.I : ℂ) = (-(2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, exp_add_exp_neg_mul_I]

private lemma conj_exp_mul_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma conj_exp_neg_mul_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-((θ : ℂ) * Complex.I))) = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-! ### 1. 1D Discrete Laplacian Stencil, Symbol, and Damped Jacobi -/

section LaplaceAndJacobi1D

/-- The 3-point finite-difference discretization stencil `h⁻² [-1, 2, -1]` of the 1D negative
Laplacian `-d²/dx²` on a uniform grid of meshsize `h`. -/
@[expose] def laplaceStencil1D (h : ℝ) : Fin 3 → ℝ :=
  (1 / h ^ 2) • ![-1, 2, -1]

/-- Definitional expansion of `laplaceStencil1D`. -/
theorem laplaceStencil1D_def (h : ℝ) :
    laplaceStencil1D h = (1 / h ^ 2) • ![-1, 2, -1] :=
  rfl

/-- Entrywise evaluation of `laplaceStencil1D`. -/
@[simp]
theorem laplaceStencil1D_apply (h : ℝ) (k : Fin 3) :
    laplaceStencil1D h k = (1 / h ^ 2) * (![-1, 2, -1] : Fin 3 → ℝ) k :=
  rfl

/-- The Fourier symbol `Ã_h(θ) = (1 / h²) * 2 * (1 - cos θ)` of the 1D 3-point discrete
Laplacian. -/
@[expose] def laplaceSymbol1D (h θ : ℝ) : ℝ :=
  (1 / h ^ 2) * (2 * (1 - Real.cos θ))

/-- Definitional expansion of `laplaceSymbol1D`. -/
theorem laplaceSymbol1D_def (h θ : ℝ) :
    laplaceSymbol1D h θ = (1 / h ^ 2) * (2 * (1 - Real.cos θ)) :=
  rfl

/-- The Fourier transform of `laplaceStencil1D h` equals `laplaceSymbol1D h θ`. -/
theorem laplaceStencil1D_fourier_sum (h θ : ℝ) :
    ∑ k : Fin 3, (laplaceStencil1D h k : ℂ) * Complex.exp (((k : ℤ) - 1) * θ * Complex.I) =
      (laplaceSymbol1D h θ : ℂ) := by
  rw [Fin.sum_univ_three]
  simp only [laplaceStencil1D_apply, laplaceSymbol1D_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num
  simp only [← neg_mul]
  have hsum :
      -((h : ℂ) ^ 2)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I) + ((h : ℂ) ^ 2)⁻¹ * 2 +
          -((h : ℂ) ^ 2)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) =
        ((h : ℂ) ^ 2)⁻¹ *
          (2 - (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I))) := by
    ring
  rw [hsum, exp_add_exp_neg_mul_I, Complex.ofReal_cos]
  ring

/-- The diagonal inverse preconditioner symbol `M̃_J(θ) = h² / 2` for 1D point-wise damped
Jacobi relaxation. -/
@[expose] def jacobiSymbol1D (h : ℝ) : ℝ :=
  h ^ 2 / 2

/-- Definitional expansion of `jacobiSymbol1D`. -/
theorem jacobiSymbol1D_def (h : ℝ) :
    jacobiSymbol1D h = h ^ 2 / 2 :=
  rfl

private lemma jacobiSymbol1D_mul_laplaceSymbol1D {h : ℝ} (hh : h ≠ 0) (θ : ℝ) :
    jacobiSymbol1D h * laplaceSymbol1D h θ = 1 - Real.cos θ := by
  rw [jacobiSymbol1D_def, laplaceSymbol1D_def]
  field_simp [hh]

/-- Optimal LFA smoothing factor for 1D point-wise damped Jacobi relaxation: for `h ≠ 0`,
`μ_opt = 1 / 3` uniquely attained at `ω = 2 / 3`. -/
theorem jacobi1D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor
        (lfaScalarSmoothingFactor 1 (fun θ ↦ jacobiSymbol1D h * laplaceSymbol1D h (θ 0))) =
      1 / 3 ∧
    lfaScalarSmoothingFactor 1
        (fun θ ↦ jacobiSymbol1D h * laplaceSymbol1D h (θ 0)) (2 / 3) = 1 / 3 ∧
    ∀ ω : ℝ, ω ≠ 2 / 3 →
      1 / 3 <
        lfaScalarSmoothingFactor 1
          (fun θ ↦ jacobiSymbol1D h * laplaceSymbol1D h (θ 0)) ω := by
  have hopt := lfaScalarSmoothingFactor_opt (d := 1)
    (σ := fun θ ↦ jacobiSymbol1D h * laplaceSymbol1D h (θ 0))
    (a := 1) (b := 2) (by norm_num) (by norm_num)
    (fun θ hθ ↦ by
      rw [mem_lfaHighFreq1_iff] at hθ
      have hcos := cos_mem_Icc_neg_one_zero_of_mem_Ico hθ.1 hθ.2
      rw [jacobiSymbol1D_mul_laplaceSymbol1D hh]
      exact ⟨by linarith [hcos.2], by linarith [hcos.1]⟩)
    ⟨fun _ ↦ Real.pi / 2,
      (mem_lfaHighFreq1_iff _).mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩, by
      rw [jacobiSymbol1D_mul_laplaceSymbol1D hh, Real.cos_pi_div_two]; norm_num⟩
    ⟨fun _ ↦ Real.pi,
      (mem_lfaHighFreq1_iff _).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
      rw [jacobiSymbol1D_mul_laplaceSymbol1D hh, Real.cos_pi]; norm_num⟩
  norm_num at hopt
  exact hopt

end LaplaceAndJacobi1D

/-! ### 2. 1D Element-Wise Additive Vanka Smoother (Subsection 3.1.1 & Theorem 3.1) -/

section ElementVanka1D

/-- Local `2 × 2` patch matrix `A_i = h⁻² [[2, -1], [-1, 2]]` for the 1D element-wise Vanka
patch. -/
@[expose] def vankaElemPatchMat1D (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / h ^ 2) • !![2, -1; -1, 2]

/-- Definitional expansion of `vankaElemPatchMat1D`. -/
theorem vankaElemPatchMat1D_def (h : ℝ) :
    vankaElemPatchMat1D h = (1 / h ^ 2) • !![2, -1; -1, 2] :=
  rfl

/-- Entrywise evaluation of `vankaElemPatchMat1D`. -/
@[simp]
theorem vankaElemPatchMat1D_apply (h : ℝ) (i j : Fin 2) :
    vankaElemPatchMat1D h i j =
      (1 / h ^ 2) * (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  rfl

/-- Exact inverse `A_i⁻¹ = (h² / 3) [[2, 1], [1, 2]]` of the 1D element-wise Vanka patch
matrix. -/
@[expose] def vankaElemPatchInv1D (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (h ^ 2 / 3) • !![2, 1; 1, 2]

/-- Definitional expansion of `vankaElemPatchInv1D`. -/
theorem vankaElemPatchInv1D_def (h : ℝ) :
    vankaElemPatchInv1D h = (h ^ 2 / 3) • !![2, 1; 1, 2] :=
  rfl

/-- Entrywise evaluation of `vankaElemPatchInv1D`. -/
@[simp]
theorem vankaElemPatchInv1D_apply (h : ℝ) (i j : Fin 2) :
    vankaElemPatchInv1D h i j =
      (h ^ 2 / 3) * (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  rfl

/-- Right-inverse verification `A_i * A_i⁻¹ = I₂` for `h ≠ 0`. -/
theorem vankaElemPatchMat1D_mul_inv {h : ℝ} (hh : h ≠ 0) :
    vankaElemPatchMat1D h * vankaElemPatchInv1D h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hh] <;> ring

/-- Left-inverse verification `A_i⁻¹ * A_i = I₂` for `h ≠ 0`. -/
theorem vankaElemPatchInv1D_mul {h : ℝ} (hh : h ≠ 0) :
    vankaElemPatchInv1D h * vankaElemPatchMat1D h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hh] <;> ring

/-- Relative Fourier matrix `Φ(θ) = diag(1, e^{iθ})` for the 1D element-wise Vanka patch. -/
@[expose] def vankaElemPhi1D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.exp (θ * Complex.I)]

/-- Definitional expansion of `vankaElemPhi1D`. -/
theorem vankaElemPhi1D_def (θ : ℝ) :
    vankaElemPhi1D θ = Matrix.diagonal ![1, Complex.exp (θ * Complex.I)] :=
  rfl

/-- Entrywise evaluation of `vankaElemPhi1D`. -/
@[simp]
theorem vankaElemPhi1D_apply (θ : ℝ) (i j : Fin 2) :
    vankaElemPhi1D θ i j = Matrix.diagonal ![1, Complex.exp (θ * Complex.I)] i j :=
  rfl

/-- Patch restriction symbol vector `Ṽ = [1, 1]ᵀ` for the 1D element-wise Vanka patch. -/
@[expose] def vankaElemV1D : Matrix (Fin 2) (Fin 1) ℂ :=
  !![1; 1]

/-- Definitional expansion of `vankaElemV1D`. -/
theorem vankaElemV1D_def :
    vankaElemV1D = !![1; 1] :=
  rfl

/-- Entrywise evaluation of `vankaElemV1D`. -/
@[simp]
theorem vankaElemV1D_apply (i : Fin 2) (j : Fin 1) :
    vankaElemV1D i j = (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ) i j :=
  rfl

/-- Natural patch weighting matrix `W̃ = (1 / 2) I₂` for the 1D element-wise Vanka patch. -/
@[expose] def vankaElemW1D : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional expansion of `vankaElemW1D`. -/
theorem vankaElemW1D_def :
    vankaElemW1D = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- Entrywise evaluation of `vankaElemW1D`. -/
@[simp]
theorem vankaElemW1D_apply (i j : Fin 2) :
    vankaElemW1D i j = ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j :=
  rfl

/-- Closed-form LFA symbol `M̃_e(θ) = (h² / 3)(2 + cos θ)` of the 1D element-wise additive Vanka
preconditioner. -/
@[expose] def vankaElemSymbol1D (h θ : ℝ) : ℝ :=
  (h ^ 2 / 3) * (2 + Real.cos θ)

/-- Definitional expansion of `vankaElemSymbol1D`. -/
theorem vankaElemSymbol1D_def (h θ : ℝ) :
    vankaElemSymbol1D h θ = (h ^ 2 / 3) * (2 + Real.cos θ) :=
  rfl

/-- Quadratic-form derivation of the 1D element-wise Vanka symbol:
`Ṽᵀ W̃ Φ(θ)ᴴ A_i⁻¹ Φ(θ) Ṽ = (h² / 6)(4 + e^{iθ} + e^{-iθ}) = (h² / 3)(2 + cos θ)`. -/
theorem vankaElemSymbol1D_eq_quadForm (h θ : ℝ) :
    ((vankaElemV1D)ᵀ * vankaElemW1D * (vankaElemPhi1D θ)ᴴ *
        (vankaElemPatchInv1D h).map Complex.ofReal * vankaElemPhi1D θ * vankaElemV1D) 0 0 =
      (vankaElemSymbol1D h θ : ℂ) ∧
    (vankaElemSymbol1D h θ : ℂ) =
      (h ^ 2 / 6 : ℂ) * (4 + Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I)) := by
  have hcos_exp :
      (vankaElemSymbol1D h θ : ℂ) =
        (h ^ 2 / 6 : ℂ) * (4 + Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I)) := by
    rw [vankaElemSymbol1D_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_ofNat]
    have hsum :
        (4 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
          4 + (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
    rw [hsum, exp_add_exp_neg_mul_I]
    ring
  refine ⟨?_, hcos_exp⟩
  rw [hcos_exp]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, vankaElemV1D_apply, vankaElemW1D_apply,
    vankaElemPhi1D_apply, vankaElemPatchInv1D_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hexp_mul :
      Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  rw [conj_exp_mul_I]
  simp only [← neg_mul]
  linear_combination ((h : ℂ) ^ 2 / 3) * hexp_mul

/-- The 3-point stencil `(h² / 6) [1, 4, 1]` of the 1D element-wise Vanka operator `M_e`. -/
@[expose] def vankaElemStencil1D (h : ℝ) : Fin 3 → ℝ :=
  (h ^ 2 / 6) • ![1, 4, 1]

/-- Definitional expansion of `vankaElemStencil1D`. -/
theorem vankaElemStencil1D_def (h : ℝ) :
    vankaElemStencil1D h = (h ^ 2 / 6) • ![1, 4, 1] :=
  rfl

/-- Entrywise evaluation of `vankaElemStencil1D`. -/
@[simp]
theorem vankaElemStencil1D_apply (h : ℝ) (k : Fin 3) :
    vankaElemStencil1D h k = (h ^ 2 / 6) * (![1, 4, 1] : Fin 3 → ℝ) k :=
  rfl

/-- The 3-point linear finite-element mass stencil `M_fe = (h / 6) [1, 4, 1]` in 1D. -/
@[expose] def femMassStencil1D (h : ℝ) : Fin 3 → ℝ :=
  (h / 6) • ![1, 4, 1]

/-- Definitional expansion of `femMassStencil1D`. -/
theorem femMassStencil1D_def (h : ℝ) :
    femMassStencil1D h = (h / 6) • ![1, 4, 1] :=
  rfl

/-- Entrywise evaluation of `femMassStencil1D`. -/
@[simp]
theorem femMassStencil1D_apply (h : ℝ) (k : Fin 3) :
    femMassStencil1D h k = (h / 6) * (![1, 4, 1] : Fin 3 → ℝ) k :=
  rfl

/-- Equivalence `M_e = h M_fe` between the 1D element-wise Vanka stencil and the scaled linear
finite-element mass stencil. -/
theorem vankaElemStencil1D_eq_smul_femMassStencil1D (h : ℝ) :
    vankaElemStencil1D h = h • femMassStencil1D h := by
  ext k
  fin_cases k <;> simp <;> ring

/-- The Fourier transform of `vankaElemStencil1D h` equals `vankaElemSymbol1D h θ`. -/
theorem vankaElemStencil1D_fourier_sum (h θ : ℝ) :
    ∑ k : Fin 3, (vankaElemStencil1D h k : ℂ) * Complex.exp (((k : ℤ) - 1) * θ * Complex.I) =
      (vankaElemSymbol1D h θ : ℂ) := by
  rw [Fin.sum_univ_three, (vankaElemSymbol1D_eq_quadForm h θ).2]
  simp only [vankaElemStencil1D_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  norm_num
  simp only [← neg_mul]
  ring

private lemma vankaElemSymbol1D_mul_laplaceSymbol1D {h : ℝ} (hh : h ≠ 0) (θ : ℝ) :
    vankaElemSymbol1D h θ * laplaceSymbol1D h θ =
      (2 / 3) * (2 + Real.cos θ) * (1 - Real.cos θ) := by
  rw [vankaElemSymbol1D_def, laplaceSymbol1D_def]
  field_simp [hh]

private lemma elem_poly_bounds {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 0) :
    (4 / 3 : ℝ) ≤ (2 / 3) * (2 + x) * (1 - x) ∧ (2 / 3) * (2 + x) * (1 - x) ≤ 3 / 2 := by
  have hsq : (x + 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq_nonneg : 0 ≤ (x + 1 / 2) ^ 2 := sq_nonneg (x + 1 / 2)
  have hid : (2 / 3 : ℝ) * (2 + x) * (1 - x) = 3 / 2 - (2 / 3) * (x + 1 / 2) ^ 2 := by ring
  rw [hid]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3.1**: For `h ≠ 0`, the optimal LFA smoothing factor of the 1D element-wise
additive Vanka smoother `S_e = I - ω M_e A_h` is `μ_{e,opt} = 1 / 17`, uniquely attained at
`ω_opt = 12 / 17`. -/
theorem vankaElem1D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor
        (lfaScalarSmoothingFactor 1
          (fun θ ↦ vankaElemSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0))) = 1 / 17 ∧
    lfaScalarSmoothingFactor 1
        (fun θ ↦ vankaElemSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0)) (12 / 17) = 1 / 17 ∧
    ∀ ω : ℝ, ω ≠ 12 / 17 →
      1 / 17 <
        lfaScalarSmoothingFactor 1
          (fun θ ↦ vankaElemSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0)) ω := by
  have hopt := lfaScalarSmoothingFactor_opt (d := 1)
    (σ := fun θ ↦ vankaElemSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0))
    (a := 4 / 3) (b := 3 / 2) (by norm_num) (by norm_num)
    (fun θ hθ ↦ by
      rw [mem_lfaHighFreq1_iff] at hθ
      have hcos := cos_mem_Icc_neg_one_zero_of_mem_Ico hθ.1 hθ.2
      rw [vankaElemSymbol1D_mul_laplaceSymbol1D hh]
      exact elem_poly_bounds hcos.1 hcos.2)
    ⟨fun _ ↦ Real.pi / 2,
      (mem_lfaHighFreq1_iff _).mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩, by
      rw [vankaElemSymbol1D_mul_laplaceSymbol1D hh, Real.cos_pi_div_two]; norm_num⟩
    ⟨fun _ ↦ 2 * Real.pi / 3,
      (mem_lfaHighFreq1_iff _).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
      have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
        norm_num
      rw [vankaElemSymbol1D_mul_laplaceSymbol1D hh, hcos]
      norm_num⟩
  norm_num at hopt
  exact hopt

end ElementVanka1D

/-! ### 3. 1D Vertex-Wise Additive Vanka Smoother (Subsection 3.1.2 & Theorem 3.2) -/

section VertexVanka1D

/-- Local `3 × 3` patch matrix `A_i = h⁻² [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]` for the 1D
vertex-wise Vanka patch. -/
@[expose] def vankaVertPatchMat1D (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / h ^ 2) • !![2, -1, 0; -1, 2, -1; 0, -1, 2]

/-- Definitional expansion of `vankaVertPatchMat1D`. -/
theorem vankaVertPatchMat1D_def (h : ℝ) :
    vankaVertPatchMat1D h = (1 / h ^ 2) • !![2, -1, 0; -1, 2, -1; 0, -1, 2] :=
  rfl

/-- Entrywise evaluation of `vankaVertPatchMat1D`. -/
@[simp]
theorem vankaVertPatchMat1D_apply (h : ℝ) (i j : Fin 3) :
    vankaVertPatchMat1D h i j =
      (1 / h ^ 2) * (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ) i j :=
  rfl

/-- Exact inverse `A_i⁻¹ = (h² / 4) [[3, 2, 1], [2, 4, 2], [1, 2, 3]]` of the 1D vertex-wise
Vanka patch matrix. -/
@[expose] def vankaVertPatchInv1D (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (h ^ 2 / 4) • !![3, 2, 1; 2, 4, 2; 1, 2, 3]

/-- Definitional expansion of `vankaVertPatchInv1D`. -/
theorem vankaVertPatchInv1D_def (h : ℝ) :
    vankaVertPatchInv1D h = (h ^ 2 / 4) • !![3, 2, 1; 2, 4, 2; 1, 2, 3] :=
  rfl

/-- Entrywise evaluation of `vankaVertPatchInv1D`. -/
@[simp]
theorem vankaVertPatchInv1D_apply (h : ℝ) (i j : Fin 3) :
    vankaVertPatchInv1D h i j =
      (h ^ 2 / 4) * (!![3, 2, 1; 2, 4, 2; 1, 2, 3] : Matrix (Fin 3) (Fin 3) ℝ) i j :=
  rfl

/-- Right-inverse verification `A_i * A_i⁻¹ = I₃` for `h ≠ 0`. -/
theorem vankaVertPatchMat1D_mul_inv {h : ℝ} (hh : h ≠ 0) :
    vankaVertPatchMat1D h * vankaVertPatchInv1D h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hh] <;> ring

/-- Left-inverse verification `A_i⁻¹ * A_i = I₃` for `h ≠ 0`. -/
theorem vankaVertPatchInv1D_mul {h : ℝ} (hh : h ≠ 0) :
    vankaVertPatchInv1D h * vankaVertPatchMat1D h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hh] <;> ring

/-- Relative Fourier matrix `Φ(θ) = diag(e^{-iθ}, 1, e^{iθ})` for the 1D vertex-wise Vanka
patch. -/
@[expose] def vankaVertPhi1D (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.exp (-θ * Complex.I), 1, Complex.exp (θ * Complex.I)]

/-- Definitional expansion of `vankaVertPhi1D`. -/
theorem vankaVertPhi1D_def (θ : ℝ) :
    vankaVertPhi1D θ =
      Matrix.diagonal ![Complex.exp (-θ * Complex.I), 1, Complex.exp (θ * Complex.I)] :=
  rfl

/-- Entrywise evaluation of `vankaVertPhi1D`. -/
@[simp]
theorem vankaVertPhi1D_apply (θ : ℝ) (i j : Fin 3) :
    vankaVertPhi1D θ i j =
      Matrix.diagonal ![Complex.exp (-θ * Complex.I), 1, Complex.exp (θ * Complex.I)] i j :=
  rfl

/-- Patch restriction symbol vector `Ṽ = [1, 1, 1]ᵀ` for the 1D vertex-wise Vanka patch. -/
@[expose] def vankaVertV1D : Matrix (Fin 3) (Fin 1) ℂ :=
  !![1; 1; 1]

/-- Definitional expansion of `vankaVertV1D`. -/
theorem vankaVertV1D_def :
    vankaVertV1D = !![1; 1; 1] :=
  rfl

/-- Entrywise evaluation of `vankaVertV1D`. -/
@[simp]
theorem vankaVertV1D_apply (i : Fin 3) (j : Fin 1) :
    vankaVertV1D i j = (!![1; 1; 1] : Matrix (Fin 3) (Fin 1) ℂ) i j :=
  rfl

/-- Natural patch weighting matrix `W̃ = (1 / 3) I₃` for the 1D vertex-wise Vanka patch. -/
@[expose] def vankaVertW1D : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- Definitional expansion of `vankaVertW1D`. -/
theorem vankaVertW1D_def :
    vankaVertW1D = (1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  rfl

/-- Entrywise evaluation of `vankaVertW1D`. -/
@[simp]
theorem vankaVertW1D_apply (i j : Fin 3) :
    vankaVertW1D i j = ((1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j :=
  rfl

/-- Closed-form LFA symbol `M̃_v(θ) = (h² / 6)(5 + 4 cos θ + cos(2θ))` of the 1D vertex-wise
additive Vanka preconditioner. -/
@[expose] def vankaVertSymbol1D (h θ : ℝ) : ℝ :=
  (h ^ 2 / 6) * (5 + 4 * Real.cos θ + Real.cos (2 * θ))

/-- Definitional expansion of `vankaVertSymbol1D`. -/
theorem vankaVertSymbol1D_def (h θ : ℝ) :
    vankaVertSymbol1D h θ = (h ^ 2 / 6) * (5 + 4 * Real.cos θ + Real.cos (2 * θ)) :=
  rfl

/-- Quadratic-form derivation of the 1D vertex-wise Vanka symbol:
`Ṽᵀ W̃ Φ(θ)ᴴ A_i⁻¹ Φ(θ) Ṽ = (h² / 12)(10 + 4 e^{iθ} + 4 e^{-iθ} + e^{2iθ} + e^{-2iθ})
= (h² / 6)(5 + 4 cos θ + cos(2θ))`. -/
theorem vankaVertSymbol1D_eq_quadForm (h θ : ℝ) :
    ((vankaVertV1D)ᵀ * vankaVertW1D * (vankaVertPhi1D θ)ᴴ *
        (vankaVertPatchInv1D h).map Complex.ofReal * vankaVertPhi1D θ * vankaVertV1D) 0 0 =
      (vankaVertSymbol1D h θ : ℂ) ∧
    (vankaVertSymbol1D h θ : ℂ) =
      (h ^ 2 / 12 : ℂ) *
        (10 + 4 * Complex.exp (θ * Complex.I) + 4 * Complex.exp (-θ * Complex.I) +
          Complex.exp (2 * θ * Complex.I) + Complex.exp (-2 * θ * Complex.I)) := by
  have hcos_exp :
      (vankaVertSymbol1D h θ : ℂ) =
        (h ^ 2 / 12 : ℂ) *
          (10 + 4 * Complex.exp (θ * Complex.I) + 4 * Complex.exp (-θ * Complex.I) +
            Complex.exp (2 * θ * Complex.I) + Complex.exp (-2 * θ * Complex.I)) := by
    rw [vankaVertSymbol1D_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hsum :
        (10 : ℂ) + 4 * Complex.exp ((θ : ℂ) * Complex.I) + 4 * Complex.exp (-(θ : ℂ) * Complex.I) +
            Complex.exp (2 * (θ : ℂ) * Complex.I) + Complex.exp (-2 * (θ : ℂ) * Complex.I) =
          10 + 4 * (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) +
            (Complex.exp (2 * (θ : ℂ) * Complex.I) + Complex.exp (-2 * (θ : ℂ) * Complex.I)) := by
      ring
    rw [hsum, exp_add_exp_neg_mul_I, exp_two_add_exp_neg_two_mul_I]
    ring
  refine ⟨?_, hcos_exp⟩
  rw [hcos_exp]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, vankaVertV1D_apply, vankaVertW1D_apply,
    vankaVertPhi1D_apply, vankaVertPatchInv1D_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hexp_pm :
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hexp_mp :
      Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [mul_comm, hexp_pm]
  have hexp_pp :
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_mm :
      Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) =
        Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [conj_exp_mul_I, conj_exp_neg_mul_I]
  simp only [← neg_mul]
  linear_combination ((h : ℂ) ^ 2 / 4) * hexp_pm + ((h : ℂ) ^ 2 / 4) * hexp_mp +
    ((h : ℂ) ^ 2 / 12) * hexp_pp + ((h : ℂ) ^ 2 / 12) * hexp_mm

/-- The 5-point stencil `(h² / 12) [1, 4, 10, 4, 1]` of the 1D vertex-wise Vanka operator
`M_v`. -/
@[expose] def vankaVertStencil1D (h : ℝ) : Fin 5 → ℝ :=
  (h ^ 2 / 12) • ![1, 4, 10, 4, 1]

/-- Definitional expansion of `vankaVertStencil1D`. -/
theorem vankaVertStencil1D_def (h : ℝ) :
    vankaVertStencil1D h = (h ^ 2 / 12) • ![1, 4, 10, 4, 1] :=
  rfl

/-- Entrywise evaluation of `vankaVertStencil1D`. -/
@[simp]
theorem vankaVertStencil1D_apply (h : ℝ) (k : Fin 5) :
    vankaVertStencil1D h k = (h ^ 2 / 12) * (![1, 4, 10, 4, 1] : Fin 5 → ℝ) k :=
  rfl

/-- The Fourier transform of `vankaVertStencil1D h` equals `vankaVertSymbol1D h θ`. -/
theorem vankaVertStencil1D_fourier_sum (h θ : ℝ) :
    ∑ k : Fin 5, (vankaVertStencil1D h k : ℂ) * Complex.exp (((k : ℤ) - 2) * θ * Complex.I) =
      (vankaVertSymbol1D h θ : ℂ) := by
  rw [Fin.sum_univ_five, (vankaVertSymbol1D_eq_quadForm h θ).2]
  simp only [vankaVertStencil1D_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  norm_num
  simp only [← neg_mul]
  ring

private lemma vankaVertSymbol1D_mul_laplaceSymbol1D {h : ℝ} (hh : h ≠ 0) (θ : ℝ) :
    vankaVertSymbol1D h θ * laplaceSymbol1D h θ =
      (2 / 3) * (1 - Real.cos θ) * ((Real.cos θ + 1) ^ 2 + 1) := by
  rw [vankaVertSymbol1D_def, laplaceSymbol1D_def, Real.cos_two_mul]
  field_simp [hh]
  ring

private lemma vert_poly_bounds {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 0) :
    ((10 / 9 : ℝ) ^ 2) ≤ (2 / 3) * (1 - x) * ((x + 1) ^ 2 + 1) ∧
      (2 / 3) * (1 - x) * ((x + 1) ^ 2 + 1) ≤ 4 / 3 := by
  refine ⟨?_, ?_⟩
  · have h1 : 0 ≤ (3 * x + 2) ^ 2 := sq_nonneg (3 * x + 2)
    have h2 : 0 ≤ 1 - 3 * x := by linarith
    have hdiff :
        (2 / 3 : ℝ) * (1 - x) * ((x + 1) ^ 2 + 1) - (10 / 9) ^ 2 =
          (2 / 81) * (3 * x + 2) ^ 2 * (1 - 3 * x) := by ring
    have hprod : 0 ≤ (2 / 81 : ℝ) * (3 * x + 2) ^ 2 * (1 - 3 * x) := by positivity
    linarith
  · have h1 : 0 ≤ x ^ 2 := sq_nonneg x
    have h2 : 0 ≤ 1 + x := by linarith
    have hdiff :
        (4 / 3 : ℝ) - (2 / 3) * (1 - x) * ((x + 1) ^ 2 + 1) =
          (2 / 3) * x ^ 2 * (1 + x) := by ring
    have hprod : 0 ≤ (2 / 3 : ℝ) * x ^ 2 * (1 + x) := by positivity
    linarith

/-- **Theorem 3.2**: For `h ≠ 0`, the optimal LFA smoothing factor of the 1D vertex-wise
additive Vanka smoother `S_v = I - ω M_v A_h` is `μ_{v,opt} = 1 / 26`, uniquely attained at
`ω_opt = 81 / 104`. -/
theorem vankaVert1D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor
        (lfaScalarSmoothingFactor 1
          (fun θ ↦ vankaVertSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0))) = 1 / 26 ∧
    lfaScalarSmoothingFactor 1
        (fun θ ↦ vankaVertSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0)) (81 / 104) = 1 / 26 ∧
    ∀ ω : ℝ, ω ≠ 81 / 104 →
      1 / 26 <
        lfaScalarSmoothingFactor 1
          (fun θ ↦ vankaVertSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0)) ω := by
  have hopt := lfaScalarSmoothingFactor_opt (d := 1)
    (σ := fun θ ↦ vankaVertSymbol1D h (θ 0) * laplaceSymbol1D h (θ 0))
    (a := (10 / 9) ^ 2) (b := 4 / 3) (by norm_num) (by norm_num)
    (fun θ hθ ↦ by
      rw [mem_lfaHighFreq1_iff] at hθ
      have hcos := cos_mem_Icc_neg_one_zero_of_mem_Ico hθ.1 hθ.2
      rw [vankaVertSymbol1D_mul_laplaceSymbol1D hh]
      exact vert_poly_bounds hcos.1 hcos.2)
    (by
      obtain ⟨t, ht, hcos⟩ :=
        exists_mem_Ico_pi_div_two_cos_eq (x := -2 / 3) ⟨by norm_num, by norm_num⟩
      refine ⟨fun _ ↦ t, (mem_lfaHighFreq1_iff _).mpr ⟨ht.1, ht.2⟩, ?_⟩
      rw [vankaVertSymbol1D_mul_laplaceSymbol1D hh, hcos]
      norm_num)
    ⟨fun _ ↦ Real.pi / 2,
      (mem_lfaHighFreq1_iff _).mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩, by
      rw [vankaVertSymbol1D_mul_laplaceSymbol1D hh, Real.cos_pi_div_two]; norm_num⟩
  norm_num at hopt
  exact hopt

end VertexVanka1D

end

end Papers.arxiv_2111_03190
