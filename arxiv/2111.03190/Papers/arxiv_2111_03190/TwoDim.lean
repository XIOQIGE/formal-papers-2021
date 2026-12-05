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

/-!
# Two-Dimensional Additive Vanka and Bilinear Mass LFA Smoothing Factors

Local Fourier analysis (LFA) symbols, patch matrices and inverses, finite-difference stencils, and
closed-form optimal multigrid smoothing factors in two dimensions (`d = 2`) for point-wise damped
Jacobi, element-wise additive Vanka, bilinear finite-element mass relaxation, and vertex-wise
additive Vanka smoothers applied to the five-point discrete Laplacian.

## Main declarations

* `Papers.arxiv_2111_03190.laplaceStencil2D` and `Papers.arxiv_2111_03190.laplaceSymbol2D`:
  five-point discrete Laplacian stencil `(1/h^2) [0 -1 0; -1 4 -1; 0 -1 0]` and symbol
  `(1/h^2)(4 - 2 cos θ₁ - 2 cos θ₂)`.
* `Papers.arxiv_2111_03190.elemPatchNodes2D` and `Papers.arxiv_2111_03190.vertPatchNodes2D`:
  4-node element-wise cell patch and 5-node vertex-wise star patch node offsets.
* `Papers.arxiv_2111_03190.jacobiSymbol2D` and
  `Papers.arxiv_2111_03190.jacobi2D_opt_smoothing_factor`: 2D point-wise damped Jacobi symbol
  `h^2 / 4` and optimal smoothing factor `3 / 5` uniquely attained at `ω = 4 / 5`.
* `Papers.arxiv_2111_03190.vankaElemPatchMat2D`, `Papers.arxiv_2111_03190.vankaElemPatchInv2D`,
  `Papers.arxiv_2111_03190.vankaElemSymbol2D`,
  `Papers.arxiv_2111_03190.vankaElemSymbol2D_eq_quadForm`, and
  `Papers.arxiv_2111_03190.vankaElem2D_opt_smoothing_factor`: 2D element-wise Vanka patch
  matrices, LFA symbol `(h^2/24)(7 + 2(cos θ₁ + cos θ₂) + cos θ₁ cos θ₂)`, and optimal smoothing
  factor `7 / 25` uniquely attained at `ω = 24 / 25`.
* `Papers.arxiv_2111_03190.vankaElemStencil2D`, `Papers.arxiv_2111_03190.femMassStencil2D`,
  `Papers.arxiv_2111_03190.vankaElemStencil2D_eq`,
  `Papers.arxiv_2111_03190.femMassSymbol2D`, and
  `Papers.arxiv_2111_03190.femMass2D_opt_smoothing_factor`: stencil identity
  `M_e = (3/8) M_fe + (h^2/8) I` and optimal bilinear mass smoothing factor `1 / 3` uniquely
  attained at `ω = 3 / 4`.
* `Papers.arxiv_2111_03190.vankaVertPatchMat2D`, `Papers.arxiv_2111_03190.vankaVertPatchInv2D`,
  `Papers.arxiv_2111_03190.vankaVertSymbol2D`,
  `Papers.arxiv_2111_03190.vankaVertSymbol2D_eq_quadForm`,
  `Papers.arxiv_2111_03190.vankaVertStencil2D`, and
  `Papers.arxiv_2111_03190.vankaVert2D_opt_smoothing_factor`: 2D vertex-wise Vanka patch
  matrices, LFA symbol `(h^2/120)((cos θ₁ + cos θ₂ + 4)^2 + (cos θ₁ + cos θ₂)^2 + 16)`,
  five-row stencil, and optimal smoothing factor `9 / 23` uniquely attained at `ω = 20 / 23`.
* `Papers.arxiv_2111_03190.remark_2d_elem_vs_vert_comparison`: comparison showing element-wise
  Vanka outperforms vertex-wise Vanka in 2D (`7/25 < 9/23`), reversing the 1D ordering
  (`1/26 < 1/17`).

## Source correspondence

`mass_Vanka.tex` (`arXiv:2111.03190`):
* Section 1, eq. ``: `laplaceStencil2D`.
* Section 2 (``), Figure 1 (``):
  `elemPatchNodes2D`, `vertPatchNodes2D`.
* Section 3 (``), Table 1 (``) & line 580:
  `jacobiSymbol2D`, `jacobi2D_opt_smoothing_factor`.
* Subsection 3.2.1, eqs. ``, ``, Theorem 3.3
  (``), eqs. ``, ``,
  ``, Theorem 3.4 (``,
  ``): `laplaceSymbol2D`, `vankaElemPatchMat2D`,
  `vankaElemPatchInv2D`, `vankaElemPhi2D`, `vankaElemV2D`, `vankaElemW2D`,
  `vankaElemSymbol2D`, `vankaElem2D_opt_smoothing_factor`, `vankaElemStencil2D`,
  `femMassStencil2D`, `idStencil2D`, `vankaElemStencil2D_eq`, `femMassSymbol2D`,
  `vankaElemSymbol2D_eq_femMassSymbol2D`, `femMass2D_opt_smoothing_factor`.
* Subsection 3.2.2, eqs. ``, ``,
  ``, ``, Theorem 3.5
  (``), and Remark 3.1: `vankaVertPatchMat2D`,
  `vankaVertPatchInv2D`, `vankaVertPhi2D`, `vankaVertV2D`, `vankaVertW2D`,
  `vankaVertSymbol2D`, `vankaVertStencil2D`, `vankaVert2D_opt_smoothing_factor`,
  `remark_2d_elem_vs_vert_comparison`.

## Formalization Notes

None in this module (standard Lean axioms only).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_03190

open scoped BigOperators Matrix

/-! ### 1. Five-Point Discrete Laplacian and Patch Geometry in 2D -/

section Setup2D

/-- Five-point finite-difference stencil `A_h` for the 2D negative Laplacian on a uniform mesh of
spacing `h`. -/
def laplaceStencil2D (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / h ^ 2) • !![0, -1, 0; -1, 4, -1; 0, -1, 0]

/-- Definitional expansion of `laplaceStencil2D`. -/
theorem laplaceStencil2D_def (h : ℝ) :
    laplaceStencil2D h = (1 / h ^ 2) • !![0, -1, 0; -1, 4, -1; 0, -1, 0] := by
  unfold laplaceStencil2D
  rfl

/-- Fourier symbol `Ã_h(θ₁, θ₂) = (1/h^2)(4 - 2 cos θ₁ - 2 cos θ₂)` of the 2D five-point
Laplacian. -/
def laplaceSymbol2D (h θ₁ θ₂ : ℝ) : ℝ :=
  (1 / h ^ 2) * (4 - 2 * Real.cos θ₁ - 2 * Real.cos θ₂)

/-- Definitional expansion of `laplaceSymbol2D`. -/
theorem laplaceSymbol2D_def (h θ₁ θ₂ : ℝ) :
    laplaceSymbol2D h θ₁ θ₂ = (1 / h ^ 2) * (4 - 2 * Real.cos θ₁ - 2 * Real.cos θ₂) := by
  unfold laplaceSymbol2D
  rfl

private lemma exp_I_add_exp_neg_I_eq_two_cos (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-Complex.I * (t : ℂ)) =
      2 * Complex.cos (t : ℂ) := by
  have hcos :
      Complex.cos (t : ℂ) =
        (Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I)) / 2 :=
    rfl
  rw [hcos]
  have h1 : (t : ℂ) * Complex.I = Complex.I * (t : ℂ) := mul_comm _ _
  have h2 : -(t : ℂ) * Complex.I = -Complex.I * (t : ℂ) := by ring
  rw [h1, h2]
  ring

/-- Complex-exponential form `(1/h^2)(4 - e^{i θ₁} - e^{i θ₂} - e^{-i θ₁} - e^{-i θ₂})` of
`laplaceSymbol2D`. -/
theorem laplaceSymbol2D_eq_exp (h θ₁ θ₂ : ℝ) :
    (laplaceSymbol2D h θ₁ θ₂ : ℂ) =
      (1 / (h : ℂ) ^ 2) *
        (4 - Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂) -
          Complex.exp (-Complex.I * θ₁) - Complex.exp (-Complex.I * θ₂)) := by
  rw [laplaceSymbol2D_def]
  have hcos1 := exp_I_add_exp_neg_I_eq_two_cos θ₁
  have hcos2 := exp_I_add_exp_neg_I_eq_two_cos θ₂
  push_cast
  linear_combination (1 / (h : ℂ) ^ 2) * (hcos1 + hcos2)

/-- Lattice offsets `[(0, 0), (1, 0), (0, 1), (1, 1)]` of the 4 degrees of freedom in a 2D
element-wise cell patch. -/
def elemPatchNodes2D : Fin 4 → ℤ × ℤ :=
  ![(0, 0), (1, 0), (0, 1), (1, 1)]

/-- Definitional expansion of `elemPatchNodes2D`. -/
theorem elemPatchNodes2D_def :
    elemPatchNodes2D = ![(0, 0), (1, 0), (0, 1), (1, 1)] := by
  unfold elemPatchNodes2D
  rfl

/-- Lattice offsets `[(0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)]` of the 5 degrees of freedom in a
2D vertex-wise star patch. -/
def vertPatchNodes2D : Fin 5 → ℤ × ℤ :=
  ![(0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)]

/-- Definitional expansion of `vertPatchNodes2D`. -/
theorem vertPatchNodes2D_def :
    vertPatchNodes2D = ![(0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)] := by
  unfold vertPatchNodes2D
  rfl

end Setup2D

/-! ### 2. High-Frequency Cosine Region and 2D Point-Wise Damped Jacobi -/

section Jacobi2D

private lemma highFreq2D_cos_cases {θ : Fin 2 → ℝ} (hθ : θ ∈ lfaHighFreq 2) :
    (Real.cos (θ 0) ∈ Set.Icc (-1 : ℝ) 0 ∧ Real.cos (θ 1) ∈ Set.Icc (-1 : ℝ) 1) ∨
      (Real.cos (θ 1) ∈ Set.Icc (-1 : ℝ) 0 ∧ Real.cos (θ 0) ∈ Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨hbox, hnotpos⟩ := cos_mem_lfaHighFreq_domain hθ
  rw [Fin.forall_fin_two] at hbox hnotpos
  push Not at hnotpos
  by_cases h0 : Real.cos (θ 0) ≤ 0
  · exact Or.inl ⟨⟨hbox.1.1, h0⟩, hbox.2⟩
  · push Not at h0
    exact Or.inr ⟨⟨hbox.2.1, hnotpos h0⟩, hbox.1⟩

private lemma exists_highFreq2D_cos_eq (x₁ x₂ : ℝ)
    (hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hnot : ¬(0 < x₁ ∧ 0 < x₂)) :
    ∃ θ ∈ lfaHighFreq 2, Real.cos (θ 0) = x₁ ∧ Real.cos (θ 1) = x₂ := by
  have hbox : ∀ i : Fin 2, (![x₁, x₂] i) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> assumption
  have hnot' : ¬(∀ i : Fin 2, 0 < ![x₁, x₂] i) := by
    rw [Fin.forall_fin_two]
    exact hnot
  obtain ⟨θ, hθ, hcos⟩ := exists_mem_lfaHighFreq_cos_eq hbox hnot'
  exact ⟨θ, hθ, hcos 0, hcos 1⟩

/-- Point-wise Jacobi preconditioner symbol `M̃_J = h^2 / 4` for the 2D five-point Laplacian. -/
def jacobiSymbol2D (h : ℝ) : ℝ :=
  h ^ 2 / 4

/-- Definitional expansion of `jacobiSymbol2D`. -/
theorem jacobiSymbol2D_def (h : ℝ) : jacobiSymbol2D h = h ^ 2 / 4 := by
  unfold jacobiSymbol2D
  rfl

private lemma jacobiSymbol2D_mul_laplaceSymbol2D {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ : ℝ) :
    jacobiSymbol2D h * laplaceSymbol2D h θ₁ θ₂ = (2 - Real.cos θ₁ - Real.cos θ₂) / 2 := by
  rw [jacobiSymbol2D_def, laplaceSymbol2D_def]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp
  ring

/-- Optimal LFA smoothing factor for 2D point-wise damped Jacobi relaxation:
`μ_opt = 3 / 5`, uniquely achieved at `ω_opt = 4 / 5`. -/
theorem jacobi2D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor
        (lfaScalarSmoothingFactor 2
          (fun θ ↦ jacobiSymbol2D h * laplaceSymbol2D h (θ 0) (θ 1))) = 3 / 5 ∧
      lfaScalarSmoothingFactor 2
        (fun θ ↦ jacobiSymbol2D h * laplaceSymbol2D h (θ 0) (θ 1)) (4 / 5) = 3 / 5 ∧
      ∀ ω : ℝ, ω ≠ 4 / 5 →
        (3 / 5 : ℝ) <
          lfaScalarSmoothingFactor 2
            (fun θ ↦ jacobiSymbol2D h * laplaceSymbol2D h (θ 0) (θ 1)) ω := by
  have hopt := lfaScalarSmoothingFactor_opt (d := 2)
    (σ := fun θ ↦ jacobiSymbol2D h * laplaceSymbol2D h (θ 0) (θ 1))
    (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    (fun θ hθ ↦ by
      rw [jacobiSymbol2D_mul_laplaceSymbol2D hh]
      rcases highFreq2D_cos_cases hθ with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ | ⟨⟨h2a, h2b⟩, ⟨h1a, h1b⟩⟩
      · constructor <;> linarith
      · constructor <;> linarith)
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq 1 0
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [jacobiSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq (-1) (-1)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [jacobiSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
  norm_num at hopt
  exact hopt

end Jacobi2D

/-! ### 3. Element-Wise Additive Vanka and Bilinear FEM Mass Relaxation in 2D -/

section ElementVanka2D

/-- Local `4 × 4` subproblem matrix `A_i = V_i A_h V_iᵀ` for a 2D element-wise Vanka patch. -/
def vankaElemPatchMat2D (h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / h ^ 2) • !![4, -1, -1, 0; -1, 4, 0, -1; -1, 0, 4, -1; 0, -1, -1, 4]

/-- Definitional expansion of `vankaElemPatchMat2D`. -/
theorem vankaElemPatchMat2D_def (h : ℝ) :
    vankaElemPatchMat2D h =
      (1 / h ^ 2) • !![4, -1, -1, 0; -1, 4, 0, -1; -1, 0, 4, -1; 0, -1, -1, 4] := by
  unfold vankaElemPatchMat2D
  rfl

/-- Explicit inverse `A_i⁻¹` of the 2D element-wise Vanka patch matrix. -/
def vankaElemPatchInv2D (h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h ^ 2 •
    !![7 / 24, 1 / 12, 1 / 12, 1 / 24;
       1 / 12, 7 / 24, 1 / 24, 1 / 12;
       1 / 12, 1 / 24, 7 / 24, 1 / 12;
       1 / 24, 1 / 12, 1 / 12, 7 / 24]

/-- Definitional expansion of `vankaElemPatchInv2D`. -/
theorem vankaElemPatchInv2D_def (h : ℝ) :
    vankaElemPatchInv2D h =
      h ^ 2 •
        !![7 / 24, 1 / 12, 1 / 12, 1 / 24;
           1 / 12, 7 / 24, 1 / 24, 1 / 12;
           1 / 12, 1 / 24, 7 / 24, 1 / 12;
           1 / 24, 1 / 12, 1 / 12, 7 / 24] := by
  unfold vankaElemPatchInv2D
  rfl

/-- Right-inverse verification `vankaElemPatchMat2D h * vankaElemPatchInv2D h = 1` for `h ≠ 0`. -/
theorem vankaElemPatchMat2D_mul_inv {h : ℝ} (hh : h ≠ 0) :
    vankaElemPatchMat2D h * vankaElemPatchInv2D h = 1 := by
  rw [vankaElemPatchMat2D_def, vankaElemPatchInv2D_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, one_div_mul_cancel (pow_ne_zero 2 hh), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Left-inverse verification `vankaElemPatchInv2D h * vankaElemPatchMat2D h = 1` for `h ≠ 0`. -/
theorem vankaElemPatchInv2D_mul {h : ℝ} (hh : h ≠ 0) :
    vankaElemPatchInv2D h * vankaElemPatchMat2D h = 1 := by
  rw [vankaElemPatchMat2D_def, vankaElemPatchInv2D_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_one_div_cancel (pow_ne_zero 2 hh), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Relative Fourier matrix `Φ(θ₁, θ₂) = diag(1, e^{i θ₁}, e^{i θ₂}, e^{i(θ₁ + θ₂)})` for the
2D element-wise Vanka patch. -/
def vankaElemPhi2D (θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal
    ![1, Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂),
      Complex.exp (Complex.I * (θ₁ + θ₂))]

/-- Definitional expansion of `vankaElemPhi2D`. -/
theorem vankaElemPhi2D_def (θ₁ θ₂ : ℝ) :
    vankaElemPhi2D θ₁ θ₂ =
      Matrix.diagonal
        ![1, Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂),
          Complex.exp (Complex.I * (θ₁ + θ₂))] := by
  unfold vankaElemPhi2D
  rfl

/-- Consistency of `vankaElemPhi2D` diagonal entries with the patch offsets `elemPatchNodes2D`. -/
theorem vankaElemPhi2D_diag_eq_nodes (θ₁ θ₂ : ℝ) (k : Fin 4) :
    vankaElemPhi2D θ₁ θ₂ k k =
      Complex.exp
        (Complex.I *
          ((elemPatchNodes2D k).1 * (θ₁ : ℂ) + (elemPatchNodes2D k).2 * (θ₂ : ℂ))) := by
  rw [vankaElemPhi2D_def, elemPatchNodes2D_def]
  fin_cases k <;> simp [mul_add]

/-- Symbol restriction vector `Ṽ = (1, 1, 1, 1)ᵀ` for the 2D element-wise Vanka patch. -/
def vankaElemV2D : Matrix (Fin 4) (Fin 1) ℂ :=
  !![1; 1; 1; 1]

/-- Definitional expansion of `vankaElemV2D`. -/
theorem vankaElemV2D_def : vankaElemV2D = !![1; 1; 1; 1] := by
  unfold vankaElemV2D
  rfl

/-- Natural overlap weight matrix `W̃ = (1/4) I₄` for the 2D element-wise Vanka patch (each vertex
belongs to 4 elements). -/
def vankaElemW2D : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- Definitional expansion of `vankaElemW2D`. -/
theorem vankaElemW2D_def :
    vankaElemW2D = (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold vankaElemW2D
  rfl

/-- Closed-form LFA symbol
`M̃_e(θ₁, θ₂) = (h^2 / 24)(7 + 2(cos θ₁ + cos θ₂) + cos θ₁ cos θ₂)` of the 2D element-wise
additive Vanka preconditioner. -/
def vankaElemSymbol2D (h θ₁ θ₂ : ℝ) : ℝ :=
  (h ^ 2 / 24) * (7 + 2 * (Real.cos θ₁ + Real.cos θ₂) + Real.cos θ₁ * Real.cos θ₂)

/-- Definitional expansion of `vankaElemSymbol2D`. -/
theorem vankaElemSymbol2D_def (h θ₁ θ₂ : ℝ) :
    vankaElemSymbol2D h θ₁ θ₂ =
      (h ^ 2 / 24) * (7 + 2 * (Real.cos θ₁ + Real.cos θ₂) + Real.cos θ₁ * Real.cos θ₂) := by
  unfold vankaElemSymbol2D
  rfl

/-- Derivation of `vankaElemSymbol2D` from the symbol quadratic form
`Ṽᵀ W̃ Φᴴ A_i⁻¹ Φ Ṽ`. -/
theorem vankaElemSymbol2D_eq_quadForm (h θ₁ θ₂ : ℝ) :
    ((vankaElemV2D)ᵀ * vankaElemW2D * (vankaElemPhi2D θ₁ θ₂)ᴴ *
        (vankaElemPatchInv2D h).map Complex.ofReal * vankaElemPhi2D θ₁ θ₂ *
        vankaElemV2D) 0 0 =
      (vankaElemSymbol2D h θ₁ θ₂ : ℂ) := by
  have h1 : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ₁ : ℂ)) := by
    rw [mul_comm]
  have h2 : Complex.exp ((θ₂ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    rw [mul_comm]
  have h3 : Complex.exp (-((θ₁ : ℂ) * Complex.I)) = Complex.exp (-(Complex.I * (θ₁ : ℂ))) := by
    rw [mul_comm]
  have h4 : Complex.exp (-((θ₂ : ℂ) * Complex.I)) = Complex.exp (-(Complex.I * (θ₂ : ℂ))) := by
    rw [mul_comm]
  have hadd1 :
      Complex.exp (Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) =
        Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    rw [mul_add, Complex.exp_add]
  have hinv1 :
      Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (-(Complex.I * (θ₁ : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hinv2 :
      Complex.exp (Complex.I * (θ₂ : ℂ)) * Complex.exp (-(Complex.I * (θ₂ : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [vankaElemV2D_def, vankaElemW2D_def, vankaElemPhi2D_def, vankaElemPatchInv2D_def,
    vankaElemSymbol2D_def]
  simp [Matrix.mul_apply, Fin.sum_univ_four, ← Complex.exp_conj, Complex.cos,
    h1, h2, h3, h4, hadd1]
  linear_combination
    ((h : ℂ) ^ 2 / 48) *
        ((Complex.exp (Complex.I * (θ₂ : ℂ)) + Complex.exp (-(Complex.I * (θ₂ : ℂ)))) * hinv1 +
          (Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (-(Complex.I * (θ₁ : ℂ)))) * hinv2) +
      ((h : ℂ) ^ 2 * 7 / 96) *
        ((Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (-(Complex.I * (θ₁ : ℂ)))) * hinv2 +
          2 * hinv1 + hinv2)

private lemma vankaElemSymbol2D_mul_laplaceSymbol2D {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ : ℝ) :
    vankaElemSymbol2D h θ₁ θ₂ * laplaceSymbol2D h θ₁ θ₂ =
      (1 / 12) * (7 + 2 * (Real.cos θ₁ + Real.cos θ₂) + Real.cos θ₁ * Real.cos θ₂) *
        (2 - Real.cos θ₁ - Real.cos θ₂) := by
  rw [vankaElemSymbol2D_def, laplaceSymbol2D_def]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp
  ring

private lemma vankaElem2D_symbol_prod_bounds {x₁ x₂ : ℝ}
    (hx₁_lo : -1 ≤ x₁) (hx₁_hi : x₁ ≤ 0) (hx₂_lo : -1 ≤ x₂) (hx₂_hi : x₂ ≤ 1) :
    3 / 4 ≤ (1 / 12) * (7 + 2 * (x₁ + x₂) + x₁ * x₂) * (2 - x₁ - x₂) ∧
      (1 / 12) * (7 + 2 * (x₁ + x₂) + x₁ * x₂) * (2 - x₁ - x₂) ≤ 4 / 3 := by
  constructor
  · have hconc :
        (1 / 12) * (7 + 2 * (x₁ + x₂) + x₁ * x₂) * (2 - x₁ - x₂) -
            (((1 - x₂) / 2) * ((1 / 12) * (7 + 2 * (x₁ + (-1)) + x₁ * (-1)) * (2 - x₁ - (-1))) +
              ((1 + x₂) / 2) * ((1 / 12) * (7 + 2 * (x₁ + 1) + x₁ * 1) * (2 - x₁ - 1))) =
          ((2 + x₁) / 12) * ((1 - x₂) * (1 + x₂)) := by ring
    have hend_neg :
        (1 / 12) * (7 + 2 * (x₁ + (-1)) + x₁ * (-1)) * (2 - x₁ - (-1)) - 3 / 4 =
          (6 - 2 * x₁ - x₁ ^ 2) / 12 := by ring
    have hend_pos :
        (1 / 12) * (7 + 2 * (x₁ + 1) + x₁ * 1) * (2 - x₁ - 1) - 3 / 4 =
          (-x₁) * (2 + x₁) / 4 := by ring
    have hx₂_sq : 0 ≤ (1 - x₂) * (1 + x₂) := by nlinarith
    have hc_nonneg : 0 ≤ ((2 + x₁) / 12) * ((1 - x₂) * (1 + x₂)) := by nlinarith
    have he1 : 3 / 4 ≤ (1 / 12) * (7 + 2 * (x₁ + (-1)) + x₁ * (-1)) * (2 - x₁ - (-1)) := by
      nlinarith
    have he2 : 3 / 4 ≤ (1 / 12) * (7 + 2 * (x₁ + 1) + x₁ * 1) * (2 - x₁ - 1) := by
      nlinarith
    have hconv : ((1 - x₂) / 2) + ((1 + x₂) / 2) = 1 := by ring
    nlinarith
  · have hup :
        4 / 3 - (1 / 12) * (7 + 2 * (x₁ + x₂) + x₁ * x₂) * (2 - x₁ - x₂) =
          (1 / 48) * ((x₁ + x₂ + 2) ^ 3 + (2 - x₁ - x₂) * (x₁ - x₂) ^ 2) := by ring
    have hs_nonneg : 0 ≤ (x₁ + x₂ + 2) ^ 3 := by nlinarith [sq_nonneg (x₁ + x₂ + 2)]
    have hq_nonneg : 0 ≤ (2 - x₁ - x₂) * (x₁ - x₂) ^ 2 := by nlinarith [sq_nonneg (x₁ - x₂)]
    linarith

/-- **Theorem 3.3**: The optimal LFA smoothing factor of the 2D element-wise additive Vanka
smoother `S_e = I - ω M_e A_h` is `μ_{e,opt} = 7 / 25`, uniquely achieved at `ω_opt = 24 / 25`. -/
theorem vankaElem2D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor
        (lfaScalarSmoothingFactor 2
          (fun θ ↦ vankaElemSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1))) = 7 / 25 ∧
      lfaScalarSmoothingFactor 2
        (fun θ ↦ vankaElemSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1)) (24 / 25) =
          7 / 25 ∧
      ∀ ω : ℝ, ω ≠ 24 / 25 →
        (7 / 25 : ℝ) <
          lfaScalarSmoothingFactor 2
            (fun θ ↦ vankaElemSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1)) ω := by
  have hopt := lfaScalarSmoothingFactor_opt (d := 2)
    (σ := fun θ ↦ vankaElemSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1))
    (a := 3 / 4) (b := 4 / 3) (by norm_num) (by norm_num)
    (fun θ hθ ↦ by
      rw [vankaElemSymbol2D_mul_laplaceSymbol2D hh]
      rcases highFreq2D_cos_cases hθ with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ | ⟨⟨h2a, h2b⟩, ⟨h1a, h1b⟩⟩
      · exact vankaElem2D_symbol_prod_bounds h1a h1b h2a h2b
      · have hsym :
            (1 / 12) * (7 + 2 * (Real.cos (θ 0) + Real.cos (θ 1)) +
                Real.cos (θ 0) * Real.cos (θ 1)) * (2 - Real.cos (θ 0) - Real.cos (θ 1)) =
              (1 / 12) * (7 + 2 * (Real.cos (θ 1) + Real.cos (θ 0)) +
                Real.cos (θ 1) * Real.cos (θ 0)) * (2 - Real.cos (θ 1) - Real.cos (θ 0)) := by
          ring
        rw [hsym]
        exact vankaElem2D_symbol_prod_bounds h2a h2b h1a h1b)
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq 1 0
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [vankaElemSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq (-1) (-1)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [vankaElemSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
  norm_num at hopt
  exact hopt

/-- Compact 9-point finite-difference stencil `(h^2 / 96) [1 4 1; 4 28 4; 1 4 1]` of the 2D
element-wise additive Vanka operator `M_e`. -/
def vankaElemStencil2D (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (h ^ 2 / 96) • !![1, 4, 1; 4, 28, 4; 1, 4, 1]

/-- Definitional expansion of `vankaElemStencil2D`. -/
theorem vankaElemStencil2D_def (h : ℝ) :
    vankaElemStencil2D h = (h ^ 2 / 96) • !![1, 4, 1; 4, 28, 4; 1, 4, 1] := by
  unfold vankaElemStencil2D
  rfl

/-- Bilinear `Q₁` finite-element mass matrix stencil `(h^2 / 36) [1 4 1; 4 16 4; 1 4 1]` in 2D. -/
def femMassStencil2D (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (h ^ 2 / 36) • !![1, 4, 1; 4, 16, 4; 1, 4, 1]

/-- Definitional expansion of `femMassStencil2D`. -/
theorem femMassStencil2D_def (h : ℝ) :
    femMassStencil2D h = (h ^ 2 / 36) • !![1, 4, 1; 4, 16, 4; 1, 4, 1] := by
  unfold femMassStencil2D
  rfl

/-- Identity stencil `[0 0 0; 0 1 0; 0 0 0]` on a `3 × 3` 2D stencil grid. -/
def idStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 1, 0; 0, 0, 0]

/-- Definitional expansion of `idStencil2D`. -/
theorem idStencil2D_def : idStencil2D = !![0, 0, 0; 0, 1, 0; 0, 0, 0] := by
  unfold idStencil2D
  rfl

/-- Exact stencil relation `M_e = (3/8) M_{fe} + (h^2 / 8) I` connecting the 2D element-wise
Vanka stencil and the bilinear finite-element mass stencil. -/
theorem vankaElemStencil2D_eq (h : ℝ) :
    vankaElemStencil2D h = (3 / 8 : ℝ) • femMassStencil2D h + (h ^ 2 / 8) • idStencil2D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vankaElemStencil2D, femMassStencil2D, idStencil2D] <;> ring

/-- Fourier symbol `M̃_{fe}(θ₁, θ₂) = (h^2 / 9)(2 + cos θ₁)(2 + cos θ₂)` of the 2D bilinear
finite-element mass matrix. -/
def femMassSymbol2D (h θ₁ θ₂ : ℝ) : ℝ :=
  (h ^ 2 / 9) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂)

/-- Definitional expansion of `femMassSymbol2D`. -/
theorem femMassSymbol2D_def (h θ₁ θ₂ : ℝ) :
    femMassSymbol2D h θ₁ θ₂ = (h ^ 2 / 9) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) := by
  unfold femMassSymbol2D
  rfl

/-- Fourier symbol counterpart `M̃_e(θ₁, θ₂) = (3/8) M̃_{fe}(θ₁, θ₂) + h^2 / 8` of
`vankaElemStencil2D_eq`. -/
theorem vankaElemSymbol2D_eq_femMassSymbol2D (h θ₁ θ₂ : ℝ) :
    vankaElemSymbol2D h θ₁ θ₂ = (3 / 8 : ℝ) * femMassSymbol2D h θ₁ θ₂ + h ^ 2 / 8 := by
  rw [vankaElemSymbol2D_def, femMassSymbol2D_def]
  ring

private lemma femMassSymbol2D_mul_laplaceSymbol2D {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ : ℝ) :
    femMassSymbol2D h θ₁ θ₂ * laplaceSymbol2D h θ₁ θ₂ =
      (2 / 9) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) * (2 - Real.cos θ₁ - Real.cos θ₂) := by
  rw [femMassSymbol2D_def, laplaceSymbol2D_def]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp
  ring

private lemma femMass2D_symbol_prod_bounds {x₁ x₂ : ℝ}
    (hx₁_lo : -1 ≤ x₁) (hx₁_hi : x₁ ≤ 0) (hx₂_lo : -1 ≤ x₂) (hx₂_hi : x₂ ≤ 1) :
    8 / 9 ≤ (2 / 9) * (2 + x₁) * (2 + x₂) * (2 - x₁ - x₂) ∧
      (2 / 9) * (2 + x₁) * (2 + x₂) * (2 - x₁ - x₂) ≤ 16 / 9 := by
  constructor
  · have hconc :
        (2 / 9) * (2 + x₁) * (2 + x₂) * (2 - x₁ - x₂) -
            (((1 - x₂) / 2) * ((2 / 9) * (2 + x₁) * (2 + (-1)) * (2 - x₁ - (-1))) +
              ((1 + x₂) / 2) * ((2 / 9) * (2 + x₁) * (2 + 1) * (2 - x₁ - 1))) =
          ((2 / 9) * (2 + x₁)) * ((1 - x₂) * (1 + x₂)) := by ring
    have hend_neg :
        (2 / 9) * (2 + x₁) * (2 + (-1)) * (2 - x₁ - (-1)) - 8 / 9 =
          (2 / 9) * (1 + x₁) * (2 - x₁) := by ring
    have hend_pos :
        (2 / 9) * (2 + x₁) * (2 + 1) * (2 - x₁ - 1) - 8 / 9 =
          (2 / 9) * (2 + (-x₁) * (3 + 3 * x₁)) := by ring
    have hx₂_sq : 0 ≤ (1 - x₂) * (1 + x₂) := by nlinarith
    have hc_nonneg : 0 ≤ ((2 / 9) * (2 + x₁)) * ((1 - x₂) * (1 + x₂)) := by nlinarith
    have he1 : 8 / 9 ≤ (2 / 9) * (2 + x₁) * (2 + (-1)) * (2 - x₁ - (-1)) := by nlinarith
    have he2 : 8 / 9 ≤ (2 / 9) * (2 + x₁) * (2 + 1) * (2 - x₁ - 1) := by nlinarith
    have hconv : ((1 - x₂) / 2) + ((1 + x₂) / 2) = 1 := by ring
    nlinarith
  · have hup :
        16 / 9 - (2 / 9) * (2 + x₁) * (2 + x₂) * (2 - x₁ - x₂) =
          (1 / 18) * (x₁ ^ 2 * (6 - x₁) + (2 + x₁) * (2 * x₂ + x₁) ^ 2) := by ring
    have h1 : 0 ≤ x₁ ^ 2 * (6 - x₁) := by nlinarith [sq_nonneg x₁]
    have h2 : 0 ≤ (2 + x₁) * (2 * x₂ + x₁) ^ 2 := by nlinarith [sq_nonneg (2 * x₂ + x₁)]
    linarith

/-- **Theorem 3.4**: Given the 2D bilinear finite-element mass stencil `M_{fe}`, the optimal LFA
smoothing factor of `S_{fe} = I - ω M_{fe} A_h` is `μ_{fe,opt} = 1 / 3`, uniquely achieved at
`ω_opt = 3 / 4`. -/
theorem femMass2D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor
        (lfaScalarSmoothingFactor 2
          (fun θ ↦ femMassSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1))) = 1 / 3 ∧
      lfaScalarSmoothingFactor 2
        (fun θ ↦ femMassSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1)) (3 / 4) = 1 / 3 ∧
      ∀ ω : ℝ, ω ≠ 3 / 4 →
        (1 / 3 : ℝ) <
          lfaScalarSmoothingFactor 2
            (fun θ ↦ femMassSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1)) ω := by
  have hopt := lfaScalarSmoothingFactor_opt (d := 2)
    (σ := fun θ ↦ femMassSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1))
    (a := 8 / 9) (b := 16 / 9) (by norm_num) (by norm_num)
    (fun θ hθ ↦ by
      rw [femMassSymbol2D_mul_laplaceSymbol2D hh]
      rcases highFreq2D_cos_cases hθ with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ | ⟨⟨h2a, h2b⟩, ⟨h1a, h1b⟩⟩
      · exact femMass2D_symbol_prod_bounds h1a h1b h2a h2b
      · have hsym :
            (2 / 9) * (2 + Real.cos (θ 0)) * (2 + Real.cos (θ 1)) *
                (2 - Real.cos (θ 0) - Real.cos (θ 1)) =
              (2 / 9) * (2 + Real.cos (θ 1)) * (2 + Real.cos (θ 0)) *
                (2 - Real.cos (θ 1) - Real.cos (θ 0)) := by
          ring
        rw [hsym]
        exact femMass2D_symbol_prod_bounds h2a h2b h1a h1b)
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq (-1) (-1)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [femMassSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq 0 0
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [femMassSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
  norm_num at hopt
  exact hopt

end ElementVanka2D

/-! ### 4. Vertex-Wise Additive Vanka in 2D and Dimension Comparison -/

section VertexVanka2D

/-- Local `5 × 5` subproblem matrix `A_i = V_i A_h V_iᵀ` for a 2D vertex-wise star Vanka patch. -/
def vankaVertPatchMat2D (h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / h ^ 2) •
    !![4, 0, -1, 0, 0;
       0, 4, -1, 0, 0;
       -1, -1, 4, -1, -1;
       0, 0, -1, 4, 0;
       0, 0, -1, 0, 4]

/-- Definitional expansion of `vankaVertPatchMat2D`. -/
theorem vankaVertPatchMat2D_def (h : ℝ) :
    vankaVertPatchMat2D h =
      (1 / h ^ 2) •
        !![4, 0, -1, 0, 0;
           0, 4, -1, 0, 0;
           -1, -1, 4, -1, -1;
           0, 0, -1, 4, 0;
           0, 0, -1, 0, 4] := by
  unfold vankaVertPatchMat2D
  rfl

/-- Explicit inverse `A_i⁻¹` of the 2D vertex-wise Vanka patch matrix. -/
def vankaVertPatchInv2D (h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  h ^ 2 •
    !![13 / 48, 1 / 48, 1 / 12, 1 / 48, 1 / 48;
       1 / 48, 13 / 48, 1 / 12, 1 / 48, 1 / 48;
       1 / 12, 1 / 12, 1 / 3, 1 / 12, 1 / 12;
       1 / 48, 1 / 48, 1 / 12, 13 / 48, 1 / 48;
       1 / 48, 1 / 48, 1 / 12, 1 / 48, 13 / 48]

/-- Definitional expansion of `vankaVertPatchInv2D`. -/
theorem vankaVertPatchInv2D_def (h : ℝ) :
    vankaVertPatchInv2D h =
      h ^ 2 •
        !![13 / 48, 1 / 48, 1 / 12, 1 / 48, 1 / 48;
           1 / 48, 13 / 48, 1 / 12, 1 / 48, 1 / 48;
           1 / 12, 1 / 12, 1 / 3, 1 / 12, 1 / 12;
           1 / 48, 1 / 48, 1 / 12, 13 / 48, 1 / 48;
           1 / 48, 1 / 48, 1 / 12, 1 / 48, 13 / 48] := by
  unfold vankaVertPatchInv2D
  rfl

/-- Right-inverse verification `vankaVertPatchMat2D h * vankaVertPatchInv2D h = 1` for `h ≠ 0`. -/
theorem vankaVertPatchMat2D_mul_inv {h : ℝ} (hh : h ≠ 0) :
    vankaVertPatchMat2D h * vankaVertPatchInv2D h = 1 := by
  rw [vankaVertPatchMat2D_def, vankaVertPatchInv2D_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, one_div_mul_cancel (pow_ne_zero 2 hh), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_five]

/-- Left-inverse verification `vankaVertPatchInv2D h * vankaVertPatchMat2D h = 1` for `h ≠ 0`. -/
theorem vankaVertPatchInv2D_mul {h : ℝ} (hh : h ≠ 0) :
    vankaVertPatchInv2D h * vankaVertPatchMat2D h = 1 := by
  rw [vankaVertPatchMat2D_def, vankaVertPatchInv2D_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_one_div_cancel (pow_ne_zero 2 hh), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_five]

/-- Relative Fourier matrix `Φ(θ₁, θ₂) = diag(e^{-i θ₂}, e^{-i θ₁}, 1, e^{i θ₁}, e^{i θ₂})`
for the 2D vertex-wise Vanka patch. -/
def vankaVertPhi2D (θ₁ θ₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal
    ![Complex.exp (-Complex.I * θ₂), Complex.exp (-Complex.I * θ₁), 1,
      Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂)]

/-- Definitional expansion of `vankaVertPhi2D`. -/
theorem vankaVertPhi2D_def (θ₁ θ₂ : ℝ) :
    vankaVertPhi2D θ₁ θ₂ =
      Matrix.diagonal
        ![Complex.exp (-Complex.I * θ₂), Complex.exp (-Complex.I * θ₁), 1,
          Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂)] := by
  unfold vankaVertPhi2D
  rfl

/-- Consistency of `vankaVertPhi2D` diagonal entries with the patch offsets `vertPatchNodes2D`. -/
theorem vankaVertPhi2D_diag_eq_nodes (θ₁ θ₂ : ℝ) (k : Fin 5) :
    vankaVertPhi2D θ₁ θ₂ k k =
      Complex.exp
        (Complex.I *
          ((vertPatchNodes2D k).1 * (θ₁ : ℂ) + (vertPatchNodes2D k).2 * (θ₂ : ℂ))) := by
  rw [vankaVertPhi2D_def, vertPatchNodes2D_def]
  fin_cases k <;> simp [neg_mul]

/-- Symbol restriction vector `Ṽ = (1, 1, 1, 1, 1)ᵀ` for the 2D vertex-wise Vanka patch. -/
def vankaVertV2D : Matrix (Fin 5) (Fin 1) ℂ :=
  !![1; 1; 1; 1; 1]

/-- Definitional expansion of `vankaVertV2D`. -/
theorem vankaVertV2D_def : vankaVertV2D = !![1; 1; 1; 1; 1] := by
  unfold vankaVertV2D
  rfl

/-- Natural overlap weight matrix `W̃ = (1/5) I₅` for the 2D vertex-wise Vanka patch (each vertex
belongs to 5 star patches). -/
def vankaVertW2D : Matrix (Fin 5) (Fin 5) ℂ :=
  (1 / 5 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)

/-- Definitional expansion of `vankaVertW2D`. -/
theorem vankaVertW2D_def :
    vankaVertW2D = (1 / 5 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  unfold vankaVertW2D
  rfl

/-- Closed-form LFA symbol
`M̃_v(θ₁, θ₂) = (h^2 / 120)((cos θ₁ + cos θ₂ + 4)^2 + (cos θ₁ + cos θ₂)^2 + 16)` of the 2D
vertex-wise additive Vanka preconditioner. -/
def vankaVertSymbol2D (h θ₁ θ₂ : ℝ) : ℝ :=
  (h ^ 2 / 120) * ((Real.cos θ₁ + Real.cos θ₂ + 4) ^ 2 + (Real.cos θ₁ + Real.cos θ₂) ^ 2 + 16)

/-- Definitional expansion of `vankaVertSymbol2D`. -/
theorem vankaVertSymbol2D_def (h θ₁ θ₂ : ℝ) :
    vankaVertSymbol2D h θ₁ θ₂ =
      (h ^ 2 / 120) *
        ((Real.cos θ₁ + Real.cos θ₂ + 4) ^ 2 + (Real.cos θ₁ + Real.cos θ₂) ^ 2 + 16) := by
  unfold vankaVertSymbol2D
  rfl

/-- Derivation of `vankaVertSymbol2D` from the symbol quadratic form
`Ṽᵀ W̃ Φᴴ A_i⁻¹ Φ Ṽ`. -/
theorem vankaVertSymbol2D_eq_quadForm (h θ₁ θ₂ : ℝ) :
    ((vankaVertV2D)ᵀ * vankaVertW2D * (vankaVertPhi2D θ₁ θ₂)ᴴ *
        (vankaVertPatchInv2D h).map Complex.ofReal * vankaVertPhi2D θ₁ θ₂ *
        vankaVertV2D) 0 0 =
      (vankaVertSymbol2D h θ₁ θ₂ : ℂ) := by
  have h1 : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ₁ : ℂ)) := by
    rw [mul_comm]
  have h2 : Complex.exp ((θ₂ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    rw [mul_comm]
  have h3 : Complex.exp (-((θ₁ : ℂ) * Complex.I)) = Complex.exp (-(Complex.I * (θ₁ : ℂ))) := by
    rw [mul_comm]
  have h4 : Complex.exp (-((θ₂ : ℂ) * Complex.I)) = Complex.exp (-(Complex.I * (θ₂ : ℂ))) := by
    rw [mul_comm]
  have hinv1 :
      Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (-(Complex.I * (θ₁ : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hinv2 :
      Complex.exp (Complex.I * (θ₂ : ℂ)) * Complex.exp (-(Complex.I * (θ₂ : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [vankaVertV2D_def, vankaVertW2D_def, vankaVertPhi2D_def, vankaVertPatchInv2D_def,
    vankaVertSymbol2D_def]
  simp [Matrix.mul_apply, Fin.sum_univ_five, ← Complex.exp_conj, Complex.cos, h1, h2, h3, h4]
  linear_combination ((h : ℂ) ^ 2 / 10) * (hinv1 + hinv2)

/-- 13-point star-shaped finite-difference stencil of the 2D vertex-wise additive Vanka operator
`M_v`. -/
def vankaVertStencil2D (h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (h ^ 2 / 240) •
    !![0, 0, 1, 0, 0;
       0, 2, 8, 2, 0;
       1, 8, 68, 8, 1;
       0, 2, 8, 2, 0;
       0, 0, 1, 0, 0]

/-- Definitional expansion of `vankaVertStencil2D`. -/
theorem vankaVertStencil2D_def (h : ℝ) :
    vankaVertStencil2D h =
      (h ^ 2 / 240) •
        !![0, 0, 1, 0, 0;
           0, 2, 8, 2, 0;
           1, 8, 68, 8, 1;
           0, 2, 8, 2, 0;
           0, 0, 1, 0, 0] := by
  unfold vankaVertStencil2D
  rfl

private lemma vankaVertSymbol2D_mul_laplaceSymbol2D {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ : ℝ) :
    vankaVertSymbol2D h θ₁ θ₂ * laplaceSymbol2D h θ₁ θ₂ =
      (1 / 60) * ((4 + (Real.cos θ₁ + Real.cos θ₂)) ^ 2 + (Real.cos θ₁ + Real.cos θ₂) ^ 2 + 16) *
        (2 - (Real.cos θ₁ + Real.cos θ₂)) := by
  rw [vankaVertSymbol2D_def, laplaceSymbol2D_def]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp
  ring

private lemma vankaVert2D_symbol_prod_bounds {η : ℝ} (hη_lo : -2 ≤ η) (hη_hi : η ≤ 1) :
    7 / 10 ≤ (1 / 60) * ((4 + η) ^ 2 + η ^ 2 + 16) * (2 - η) ∧
      (1 / 60) * ((4 + η) ^ 2 + η ^ 2 + 16) * (2 - η) ≤ 8 / 5 := by
  constructor
  · have hlow :
        (1 / 60) * ((4 + η) ^ 2 + η ^ 2 + 16) * (2 - η) - 7 / 10 =
          (1 / 30) * (1 - η) * ((η + 3 / 2) ^ 2 + 35 / 4) := by ring
    have hpos : 0 ≤ (1 - η) * ((η + 3 / 2) ^ 2 + 35 / 4) := by
      nlinarith [sq_nonneg (η + 3 / 2)]
    linarith
  · have hup :
        8 / 5 - (1 / 60) * ((4 + η) ^ 2 + η ^ 2 + 16) * (2 - η) =
          (1 / 30) * (η + 2) * (η ^ 2 + 8) := by ring
    have hpos : 0 ≤ (η + 2) * (η ^ 2 + 8) := by
      nlinarith [sq_nonneg η]
    linarith

/-- **Theorem 3.5**: The optimal LFA smoothing factor of the 2D vertex-wise additive Vanka
smoother `S_v = I - ω M_v A_h` is `μ_{v,opt} = 9 / 23`, uniquely achieved at `ω_opt = 20 / 23`. -/
theorem vankaVert2D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor
        (lfaScalarSmoothingFactor 2
          (fun θ ↦ vankaVertSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1))) = 9 / 23 ∧
      lfaScalarSmoothingFactor 2
        (fun θ ↦ vankaVertSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1)) (20 / 23) =
          9 / 23 ∧
      ∀ ω : ℝ, ω ≠ 20 / 23 →
        (9 / 23 : ℝ) <
          lfaScalarSmoothingFactor 2
            (fun θ ↦ vankaVertSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1)) ω := by
  have hopt := lfaScalarSmoothingFactor_opt (d := 2)
    (σ := fun θ ↦ vankaVertSymbol2D h (θ 0) (θ 1) * laplaceSymbol2D h (θ 0) (θ 1))
    (a := 7 / 10) (b := 8 / 5) (by norm_num) (by norm_num)
    (fun θ hθ ↦ by
      rw [vankaVertSymbol2D_mul_laplaceSymbol2D hh]
      rcases highFreq2D_cos_cases hθ with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ | ⟨⟨h2a, h2b⟩, ⟨h1a, h1b⟩⟩
      · exact vankaVert2D_symbol_prod_bounds (by linarith) (by linarith)
      · exact vankaVert2D_symbol_prod_bounds (by linarith) (by linarith))
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq 1 0
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [vankaVertSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
    (by
      obtain ⟨θ, hθ, hc0, hc1⟩ := exists_highFreq2D_cos_eq (-1) (-1)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      refine ⟨θ, hθ, ?_⟩
      rw [vankaVertSymbol2D_mul_laplaceSymbol2D hh, hc0, hc1]
      norm_num)
  norm_num at hopt
  exact hopt

/-- **Remark 3.1**: In 2D, element-wise Vanka has a smaller optimal smoothing factor than
vertex-wise Vanka (`7/25 < 9/23`), reversing the 1D comparison (`1/26 < 1/17`). -/
theorem remark_2d_elem_vs_vert_comparison :
    (7 / 25 : ℝ) < 9 / 23 ∧ (1 / 26 : ℝ) < 1 / 17 := by
  norm_num

end VertexVanka2D

end Papers.arxiv_2111_03190
