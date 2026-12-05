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

/-!
# 3D Mass-Based and Damped Jacobi LFA Smoothing Analysis

Formalization of Section 3.3 ("Extension to the 3D case") of Greif and He,
*A closed-form multigrid smoothing factor for an additive Vanka-type smoother applied to the
Poisson equation* (`arXiv:2111.03190`), establishing the exact optimal local Fourier analysis
(LFA) smoothing factors for 3D point-wise damped Jacobi relaxation and 3D tensor-product scaled
mass relaxation.

## Main declarations

* `Papers.arxiv_2111_03190.laplaceSymbol3D`: LFA symbol
  `\widetilde{A}_h(\theta_1,\theta_2,\theta_3)` of the 7-point 3D finite-difference Laplacian.
* `Papers.arxiv_2111_03190.massStencil3D`, `Papers.arxiv_2111_03190.massSymbol3D`, and
  `Papers.arxiv_2111_03190.massStencil3D_fourierSymbol`: 3D tensor-product scaled mass stencil
  `M_3 = h^{-4} M_e \otimes M_e \otimes M_e`, its Fourier symbol `\widetilde{M}_3`, and proof that
  the 3D discrete Fourier transform of `massStencil3D h` equals `massSymbol3D h`.
* `Papers.arxiv_2111_03190.jacobiSymbol3D` and
  `Papers.arxiv_2111_03190.jacobi3D_opt_smoothing_factor`: 3D damped Jacobi symbol `h^2 / 6` and
  proof that `\mu_{J,\mathrm{opt}} = 5/7` is uniquely attained at `\omega_{\mathrm{opt}} = 6/7`.
* `Papers.arxiv_2111_03190.mass3D_opt_smoothing_factor`: proof that the 3D mass-based smoother
  achieves optimal LFA smoothing factor `\mu_{m,\mathrm{opt}} = 131/212` uniquely attained at
  `\omega_{\mathrm{opt}} = 729/848`.
* `Papers.arxiv_2111_03190.tensorVertStencil3D`, `Papers.arxiv_2111_03190.tensorVertSymbol3D`,
  `Papers.arxiv_2111_03190.tensorVertStencil3D_fourierSymbol`, and
  `Papers.arxiv_2111_03190.remark_3d_tensor_vert_vs_mass`: tensor-product vertex stencil
  `M_{v,3} = h^{-4} M_v \otimes M_v \otimes M_v`, its symbol, and comparison `131/212 < 4/5`.

## Source correspondence

`mass_Vanka.tex` (`arXiv:2111.03190`), Section 3.3
(``):
* Stencil `` and symbol ``:
  `massStencil3D`, `massSymbol3D`, `massStencil3D_fourierSymbol`.
* Symbol ``: `laplaceSymbol3D`.
* Theorem 3.6 (``, ``):
  `jacobiSymbol3D`, `jacobi3D_opt_smoothing_factor`.
* Theorem 3.7 (``,
  ``): `mass3D_opt_smoothing_factor`.
* Remark 3.2: `tensorVertStencil3D`, `tensorVertSymbol3D`,
  `tensorVertStencil3D_fourierSymbol`, `remark_3d_tensor_vert_vs_mass`.

## Formalization Notes

* In Section 3.3 of `mass_Vanka.tex` (eq. immediately preceding
  ``), the 3D Jacobi preconditioner is written as
  `M_J = \frac{6}{h^2} I` instead of `M_J = \frac{h^2}{6} I = (\mathrm{diag}(A_h))^{-1}`; the
  subsequent proof uses `\widetilde{M}_J \widetilde{A}_h = \frac{1}{3}(3 - \cos\theta_1 -
  \cos\theta_2 - \cos\theta_3)`, which requires `M_J = \frac{h^2}{6} I`. See
  `README.md#formalization-notes`.
* Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2111_03190

open scoped BigOperators

/-! ### 1. 3D Laplacian and Tensor-Product Scaled Mass Stencil -/

section Stencils3D

/-- Fourier symbol `\widetilde{A}_h(\theta_1, \theta_2, \theta_3)` of the 7-point
finite-difference Laplacian in 3D on a grid of spacing `h`. -/
noncomputable def laplaceSymbol3D (h θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  (1 / h ^ 2) * (2 * (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃))

/-- Definitional expansion of `laplaceSymbol3D`. -/
theorem laplaceSymbol3D_def :
    laplaceSymbol3D = fun h θ₁ θ₂ θ₃ ↦
      (1 / h ^ 2) * (2 * (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃)) := by
  ext h θ₁ θ₂ θ₃
  rw [laplaceSymbol3D]

/-- Pointwise evaluation of `laplaceSymbol3D`. -/
@[simp]
theorem laplaceSymbol3D_apply (h θ₁ θ₂ θ₃ : ℝ) :
    laplaceSymbol3D h θ₁ θ₂ θ₃ =
      (1 / h ^ 2) * (2 * (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃)) := by
  rw [laplaceSymbol3D]

/-- 3D tensor-product scaled mass stencil `M_3 = h^{-4} M_e \otimes M_e \otimes M_e` built from
the 1D stencil `M_e = (h^2 / 6) [1, 4, 1]`. -/
noncomputable def massStencil3D (h : ℝ) (i : Fin 3 × Fin 3 × Fin 3) : ℝ :=
  h⁻¹ ^ 4 * ((h ^ 2 / 6) * (![1, 4, 1] i.1)) *
    ((h ^ 2 / 6) * (![1, 4, 1] i.2.1)) *
    ((h ^ 2 / 6) * (![1, 4, 1] i.2.2))

/-- Definitional expansion of `massStencil3D`. -/
theorem massStencil3D_def (h : ℝ) :
    massStencil3D h = fun i ↦
      h⁻¹ ^ 4 * ((h ^ 2 / 6) * (![1, 4, 1] i.1)) *
        ((h ^ 2 / 6) * (![1, 4, 1] i.2.1)) *
        ((h ^ 2 / 6) * (![1, 4, 1] i.2.2)) := by
  ext i
  rw [massStencil3D]

/-- Pointwise evaluation of `massStencil3D`. -/
@[simp]
theorem massStencil3D_apply (h : ℝ) (i : Fin 3 × Fin 3 × Fin 3) :
    massStencil3D h i =
      h⁻¹ ^ 4 * ((h ^ 2 / 6) * (![1, 4, 1] i.1)) *
        ((h ^ 2 / 6) * (![1, 4, 1] i.2.1)) *
        ((h ^ 2 / 6) * (![1, 4, 1] i.2.2)) := by
  rw [massStencil3D]

/-- Fourier symbol `\widetilde{M}_3(\theta_1, \theta_2, \theta_3)` of the 3D scaled mass matrix
`M_3`. -/
noncomputable def massSymbol3D (h θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  (h ^ 2 / 27) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) * (2 + Real.cos θ₃)

/-- Definitional expansion of `massSymbol3D`. -/
theorem massSymbol3D_def :
    massSymbol3D = fun h θ₁ θ₂ θ₃ ↦
      (h ^ 2 / 27) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) * (2 + Real.cos θ₃) := by
  ext h θ₁ θ₂ θ₃
  rw [massSymbol3D]

/-- Pointwise evaluation of `massSymbol3D`. -/
@[simp]
theorem massSymbol3D_apply (h θ₁ θ₂ θ₃ : ℝ) :
    massSymbol3D h θ₁ θ₂ θ₃ =
      (h ^ 2 / 27) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) * (2 + Real.cos θ₃) := by
  rw [massSymbol3D]

private lemma massStencil1D_fourierSymbol (θ : ℝ) :
    (∑ j : Fin 3, ((![1, 4, 1] j : ℝ) : ℂ) * Complex.exp (((j : ℤ) - 1) * θ * Complex.I)) =
      (2 * (2 + Real.cos θ) : ℂ) := by
  rw [Fin.sum_univ_three]
  have h0 : Complex.exp (((((0 : Fin 3) : ℤ) - 1) * θ * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; simp only [Fin.val_zero, Nat.cast_zero]; push_cast; ring
  have h1 : Complex.exp (((((1 : Fin 3) : ℤ) - 1) * θ * Complex.I)) = 1 := by
    have harg : ((((1 : Fin 3) : ℤ) - 1) * (θ : ℂ) * Complex.I) = 0 := by
      simp only [Fin.val_one, Nat.cast_one]; push_cast; ring
    rw [harg, Complex.exp_zero]
  have h2 : Complex.exp (((((2 : Fin 3) : ℤ) - 1) * θ * Complex.I)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1; simp only [Fin.val_two, Nat.cast_ofNat]; push_cast; ring
  have hv0 : (![1, 4, 1] 0 : ℝ) = 1 := rfl
  have hv1 : (![1, 4, 1] 1 : ℝ) = 4 := rfl
  have hv2 : (![1, 4, 1] 2 : ℝ) = 1 := rfl
  rw [h0, h1, h2, hv0, hv1, hv2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

private lemma triple_sum_factor {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (c : ℂ) (f₁ : α → ℂ) (f₂ : β → ℂ) (f₃ : γ → ℂ) :
    (∑ i : α × β × γ, c * (f₁ i.1 * f₂ i.2.1 * f₃ i.2.2)) =
      c * ((∑ i₁ : α, f₁ i₁) * (∑ i₂ : β, f₂ i₂) * (∑ i₃ : γ, f₃ i₃)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    (∑ i₁ : α, ∑ i₂ : β, ∑ i₃ : γ, c * (f₁ i₁ * f₂ i₂ * f₃ i₃))
      = c * ∑ i₁ : α, ∑ i₂ : β, ∑ i₃ : γ, f₁ i₁ * f₂ i₂ * f₃ i₃ := by
          simp_rw [← Finset.mul_sum]
    _ = c * ∑ i₁ : α, ∑ i₂ : β, (f₁ i₁ * f₂ i₂) * ∑ i₃ : γ, f₃ i₃ := by
          congr 1
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = c * ∑ i₁ : α, (f₁ i₁ * ∑ i₂ : β, f₂ i₂) * ∑ i₃ : γ, f₃ i₃ := by
          congr 1
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = c * ((∑ i₁ : α, f₁ i₁) * (∑ i₂ : β, f₂ i₂) * (∑ i₃ : γ, f₃ i₃)) := by
          congr 1
          rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- The 3D discrete Fourier transform of the scaled mass stencil `massStencil3D h` equals
`massSymbol3D h` for any nonzero grid spacing `h ≠ 0`. -/
theorem massStencil3D_fourierSymbol {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ θ₃ : ℝ) :
    (∑ i : Fin 3 × Fin 3 × Fin 3,
      (massStencil3D h i : ℂ) *
        Complex.exp ((((i.1 : ℤ) - 1) * θ₁ + ((i.2.1 : ℤ) - 1) * θ₂ +
          ((i.2.2 : ℤ) - 1) * θ₃) * Complex.I)) =
      (massSymbol3D h θ₁ θ₂ θ₃ : ℂ) := by
  have hsummand : ∀ i : Fin 3 × Fin 3 × Fin 3,
      (massStencil3D h i : ℂ) *
        Complex.exp ((((i.1 : ℤ) - 1) * θ₁ + ((i.2.1 : ℤ) - 1) * θ₂ +
          ((i.2.2 : ℤ) - 1) * θ₃) * Complex.I) =
      ((h⁻¹ ^ 4 * (h ^ 2 / 6) ^ 3 : ℝ) : ℂ) *
        ((![1, 4, 1] i.1 : ℝ) * Complex.exp (((i.1 : ℤ) - 1) * θ₁ * Complex.I) *
         ((![1, 4, 1] i.2.1 : ℝ) * Complex.exp (((i.2.1 : ℤ) - 1) * θ₂ * Complex.I)) *
         ((![1, 4, 1] i.2.2 : ℝ) * Complex.exp (((i.2.2 : ℤ) - 1) * θ₃ * Complex.I))) := by
    intro i
    simp only [massStencil3D_apply]
    have hexp : Complex.exp ((((i.1 : ℤ) - 1) * θ₁ + ((i.2.1 : ℤ) - 1) * θ₂ +
          ((i.2.2 : ℤ) - 1) * θ₃) * Complex.I) =
        Complex.exp (((i.1 : ℤ) - 1) * θ₁ * Complex.I) *
          Complex.exp (((i.2.1 : ℤ) - 1) * θ₂ * Complex.I) *
          Complex.exp (((i.2.2 : ℤ) - 1) * θ₃ * Complex.I) := by
      rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    rw [hexp]
    push_cast
    ring
  simp_rw [hsummand]
  rw [triple_sum_factor ((h⁻¹ ^ 4 * (h ^ 2 / 6) ^ 3 : ℝ) : ℂ)
      (fun i₁ : Fin 3 ↦ ((![1, 4, 1] i₁ : ℝ) : ℂ) * Complex.exp (((i₁ : ℤ) - 1) * θ₁ * Complex.I))
      (fun i₂ : Fin 3 ↦ ((![1, 4, 1] i₂ : ℝ) : ℂ) * Complex.exp (((i₂ : ℤ) - 1) * θ₂ * Complex.I))
      (fun i₃ : Fin 3 ↦ ((![1, 4, 1] i₃ : ℝ) : ℂ) * Complex.exp (((i₃ : ℤ) - 1) * θ₃ * Complex.I)),
    massStencil1D_fourierSymbol, massStencil1D_fourierSymbol, massStencil1D_fourierSymbol]
  have hreal : h⁻¹ ^ 4 * (h ^ 2 / 6) ^ 3 *
      ((2 * (2 + Real.cos θ₁)) * (2 * (2 + Real.cos θ₂)) * (2 * (2 + Real.cos θ₃))) =
      massSymbol3D h θ₁ θ₂ θ₃ := by
    simp only [massSymbol3D_apply]
    field_simp
    ring
  exact_mod_cast hreal

end Stencils3D

/-! ### 2. 3D Point-Wise Damped Jacobi Smoothing Analysis (Theorem 3.6) -/

section Jacobi3D

/-- Fourier symbol `\widetilde{M}_J = h^2 / 6` of the 3D point-wise Jacobi preconditioner
`(\mathrm{diag}(A_h))^{-1}`. -/
noncomputable def jacobiSymbol3D (h : ℝ) : ℝ :=
  h ^ 2 / 6

/-- Definitional expansion of `jacobiSymbol3D`. -/
theorem jacobiSymbol3D_def :
    jacobiSymbol3D = fun h ↦ h ^ 2 / 6 := by
  ext h
  rw [jacobiSymbol3D]

/-- Pointwise evaluation of `jacobiSymbol3D`. -/
@[simp]
theorem jacobiSymbol3D_apply (h : ℝ) :
    jacobiSymbol3D h = h ^ 2 / 6 := by
  rw [jacobiSymbol3D]

/-- Simplification of the 3D Jacobi symbol product `\widetilde{M}_J \widetilde{A}_h` for
`h ≠ 0`. -/
theorem jacobiSymbol3D_mul_laplaceSymbol3D {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ θ₃ : ℝ) :
    jacobiSymbol3D h * laplaceSymbol3D h θ₁ θ₂ θ₃ =
      (1 / 3) * (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃) := by
  simp only [jacobiSymbol3D_apply, laplaceSymbol3D_apply]
  field_simp
  ring

private lemma jacobi3D_poly_bounds {x y z : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (hnot : ¬(0 < x ∧ 0 < y ∧ 0 < z)) :
    1 / 3 ≤ (1 / 3) * (3 - x - y - z) ∧ (1 / 3) * (3 - x - y - z) ≤ 2 := by
  refine ⟨?_, by linarith [hx.1, hy.1, hz.1]⟩
  by_cases hx0 : x ≤ 0
  · linarith [hx0, hy.2, hz.2]
  · by_cases hy0 : y ≤ 0
    · linarith [hx.2, hy0, hz.2]
    · push Not at hx0 hy0
      have hz0 : z ≤ 0 := by
        by_contra hzg
        push Not at hzg
        exact hnot ⟨hx0, hy0, hzg⟩
      linarith [hx.2, hy.2, hz0]

/-- **Theorem 3.6** (``): For the 3D point-wise damped
Jacobi smoother `S = I - \omega M_J A_h` with `h ≠ 0`, the optimal LFA smoothing factor is
`\mu_{J,\mathrm{opt}} = 5/7`, uniquely attained at `\omega_{\mathrm{opt}} = 6/7`. -/
theorem jacobi3D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor (lfaScalarSmoothingFactor 3
        (fun θ ↦ jacobiSymbol3D h * laplaceSymbol3D h (θ 0) (θ 1) (θ 2))) = 5 / 7 ∧
      lfaScalarSmoothingFactor 3
        (fun θ ↦ jacobiSymbol3D h * laplaceSymbol3D h (θ 0) (θ 1) (θ 2)) (6 / 7) = 5 / 7 ∧
      ∀ ω : ℝ, ω ≠ 6 / 7 →
        5 / 7 < lfaScalarSmoothingFactor 3
          (fun θ ↦ jacobiSymbol3D h * laplaceSymbol3D h (θ 0) (θ 1) (θ 2)) ω := by
  have ha : (0 : ℝ) < 1 / 3 := by norm_num
  have hab : (1 / 3 : ℝ) < 2 := by norm_num
  have hω_eq : (2 : ℝ) / (1 / 3 + 2) = 6 / 7 := by norm_num
  have hμ_eq : ((2 : ℝ) - 1 / 3) / (2 + 1 / 3) = 5 / 7 := by norm_num
  have h_range : ∀ θ ∈ lfaHighFreq 3,
      (1 / 3 : ℝ) ≤ jacobiSymbol3D h * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) ∧
        jacobiSymbol3D h * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) ≤ 2 := by
    intro θ hθ
    rw [jacobiSymbol3D_mul_laplaceSymbol3D hh]
    obtain ⟨hbox, hnot⟩ := cos_mem_lfaHighFreq_domain hθ
    have hnot' : ¬(0 < Real.cos (θ 0) ∧ 0 < Real.cos (θ 1) ∧ 0 < Real.cos (θ 2)) :=
      fun ⟨h0, h1, h2⟩ ↦ hnot (Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
        Fin.forall_fin_one.mpr h2⟩⟩)
    exact jacobi3D_poly_bounds (hbox 0) (hbox 1) (hbox 2) hnot'
  have h_min : ∃ θ ∈ lfaHighFreq 3,
      jacobiSymbol3D h * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) = 1 / 3 := by
    let x : Fin 3 → ℝ := ![0, 1, 1]
    have hbox : ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i; fin_cases i <;> simp [x]
    have hnot : ¬(∀ i : Fin 3, 0 < x i) := by
      intro hall
      have h0 := hall 0
      simp only [x, Matrix.cons_val_zero] at h0
      linarith
    obtain ⟨θ, hθ, hcos⟩ := exists_mem_lfaHighFreq_cos_eq hbox hnot
    refine ⟨θ, hθ, ?_⟩
    rw [jacobiSymbol3D_mul_laplaceSymbol3D hh, hcos 0, hcos 1, hcos 2]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have h_max : ∃ θ ∈ lfaHighFreq 3,
      jacobiSymbol3D h * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) = 2 := by
    let x : Fin 3 → ℝ := ![-1, -1, -1]
    have hbox : ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i; fin_cases i <;> simp [x]
    have hnot : ¬(∀ i : Fin 3, 0 < x i) := by
      intro hall
      have h0 := hall 0
      simp only [x, Matrix.cons_val_zero] at h0
      linarith
    obtain ⟨θ, hθ, hcos⟩ := exists_mem_lfaHighFreq_cos_eq hbox hnot
    refine ⟨θ, hθ, ?_⟩
    rw [jacobiSymbol3D_mul_laplaceSymbol3D hh, hcos 0, hcos 1, hcos 2]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hopt := lfaScalarSmoothingFactor_opt ha hab h_range h_min h_max
  rw [hω_eq, hμ_eq] at hopt
  exact hopt

end Jacobi3D

/-! ### 3. 3D Mass-Based Relaxation Smoothing Analysis (Theorem 3.7) -/

section Mass3D

/-- Simplification of the 3D mass-preconditioned Laplacian symbol product
`\widetilde{M}_3 \widetilde{A}_h` for `h ≠ 0`. -/
theorem massSymbol3D_mul_laplaceSymbol3D {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ θ₃ : ℝ) :
    massSymbol3D h θ₁ θ₂ θ₃ * laplaceSymbol3D h θ₁ θ₂ θ₃ =
      (2 / 27) * (2 + Real.cos θ₁) * (2 + Real.cos θ₂) * (2 + Real.cos θ₃) *
        (3 - Real.cos θ₁ - Real.cos θ₂ - Real.cos θ₃) := by
  simp only [massSymbol3D_apply, laplaceSymbol3D_apply]
  field_simp

private noncomputable def mass3DPoly (x y z : ℝ) : ℝ :=
  (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z)

private lemma mass3DPoly_swap_xy (x y z : ℝ) :
    mass3DPoly x y z = mass3DPoly y x z := by
  dsimp [mass3DPoly]; ring

private lemma mass3DPoly_swap_xz (x y z : ℝ) :
    mass3DPoly x y z = mass3DPoly z y x := by
  dsimp [mass3DPoly]; ring

private lemma mass3DPoly_lower_of_nonpos {x y z : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 0) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    4 / 9 ≤ mass3DPoly x y z := by
  dsimp [mass3DPoly]
  set s := y + z
  have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
  have hx0 : 0 ≤ -x := by linarith [hx.2]
  have h2x : 0 ≤ 2 + x := by linarith [hx.1]
  by_cases hs : s ≤ 0
  · have hyz : 3 + s ≤ (2 + y) * (2 + z) := by
      have hfac : 0 ≤ (1 + y) * (1 + z) :=
        mul_nonneg (by linarith [hy.1]) (by linarith [hz.1])
      nlinarith
    have hs_lo : 0 ≤ s + 2 := by linarith [hy.1, hz.1]
    have h3s : 0 ≤ 3 + s := by linarith
    have h3xs : 0 ≤ 3 - x - s := by linarith [hx.2]
    have hcore : 6 ≤ (2 + x) * (3 + s) * (3 - x - s) := by
      have hid : (2 + x) * (3 + s) * (3 - x - s) =
          (1 + x) * ((3 + s) * (2 * (3 - s))) + (-x) * ((3 + s) * (4 - s)) +
            (3 + s) * ((-x) * (1 + x)) := by ring
      have h1 : 6 ≤ (3 + s) * (2 * (3 - s)) := by nlinarith
      have h2 : 6 ≤ (3 + s) * (4 - s) := by nlinarith
      have h3 : 0 ≤ (3 + s) * ((-x) * (1 + x)) := mul_nonneg h3s (mul_nonneg hx0 hx1)
      nlinarith
    have hprod : 6 ≤ (2 + x) * ((2 + y) * (2 + z)) * (3 - x - s) := by
      have hmul : (2 + x) * (3 + s) * (3 - x - s) ≤
          (2 + x) * ((2 + y) * (2 + z)) * (3 - x - s) := by
        have hstep : (2 + x) * (3 + s) ≤ (2 + x) * ((2 + y) * (2 + z)) :=
          mul_le_mul_of_nonneg_left hyz h2x
        exact mul_le_mul_of_nonneg_right hstep h3xs
      linarith
    have hrewrite : (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z) =
        (2 / 27) * ((2 + x) * ((2 + y) * (2 + z)) * (3 - x - s)) := by
      simp only [s]; ring
    linarith
  · push Not at hs
    have hs_hi : s ≤ 2 := by linarith [hy.2, hz.2]
    have hyz : 3 * (1 + s) ≤ (2 + y) * (2 + z) := by
      have hfac : 0 ≤ (1 - y) * (1 - z) :=
        mul_nonneg (by linarith [hy.2]) (by linarith [hz.2])
      nlinarith
    have h1s : 0 ≤ 1 + s := by linarith
    have h3xs : 0 ≤ 3 - x - s := by linarith [hx.2]
    have hcore : 6 ≤ 3 * (2 + x) * (1 + s) * (3 - x - s) := by
      have hid : 3 * (2 + x) * (1 + s) * (3 - x - s) =
          (1 + x) * (3 * (1 + s) * (2 * (3 - s))) + (-x) * (3 * (1 + s) * (4 - s)) +
            3 * (1 + s) * ((-x) * (1 + x)) := by ring
      have h1 : 6 ≤ 3 * (1 + s) * (2 * (3 - s)) := by nlinarith
      have h2 : 6 ≤ 3 * (1 + s) * (4 - s) := by nlinarith
      have h3 : 0 ≤ 3 * (1 + s) * ((-x) * (1 + x)) :=
        mul_nonneg (by linarith) (mul_nonneg hx0 hx1)
      nlinarith
    have hprod : 6 ≤ (2 + x) * ((2 + y) * (2 + z)) * (3 - x - s) := by
      have hmul : 3 * (2 + x) * (1 + s) * (3 - x - s) ≤
          (2 + x) * ((2 + y) * (2 + z)) * (3 - x - s) := by
        have hstep : 3 * (2 + x) * (1 + s) ≤ (2 + x) * ((2 + y) * (2 + z)) := by
          have := mul_le_mul_of_nonneg_left hyz h2x
          linarith
        exact mul_le_mul_of_nonneg_right hstep h3xs
      linarith
    have hrewrite : (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z) =
        (2 / 27) * ((2 + x) * ((2 + y) * (2 + z)) * (3 - x - s)) := by
      simp only [s]; ring
    linarith

private lemma mass3DPoly_upper_of_nonpos {x y z : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 0) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    mass3DPoly x y z ≤ 4 * 7 ^ 3 / 3 ^ 6 := by
  dsimp [mass3DPoly]
  set s := y + z
  have h2x : 0 ≤ 2 + x := by linarith [hx.1]
  have hyz_nonneg : 0 ≤ (2 + y) * (2 + z) :=
    mul_nonneg (by linarith [hy.1]) (by linarith [hz.1])
  have hyz_ub : (2 + y) * (2 + z) ≤ (1 / 4) * (4 + s) ^ 2 := by
    have hsq : 0 ≤ (y - z) ^ 2 := sq_nonneg _
    nlinarith
  by_cases hs : s ≤ 1
  · have h3s : 0 ≤ 3 - s := by linarith
    have hx_ub : (2 + x) * (3 - x - s) ≤ 2 * (3 - s) := by
      have hdiff : 2 * (3 - s) - (2 + x) * (3 - x - s) = (-x) * (1 - s - x) := by ring
      have hnonneg : 0 ≤ (-x) * (1 - s - x) :=
        mul_nonneg (by linarith [hx.2]) (by linarith [hx.2, hs])
      linarith
    have hprod : (2 + x) * ((2 + y) * (2 + z)) * (3 - x - s) ≤
        (1 / 2) * (4 + s) ^ 2 * (3 - s) := by
      have h1 : (2 + x) * (3 - x - s) * ((2 + y) * (2 + z)) ≤
          (2 * (3 - s)) * ((1 / 4) * (4 + s) ^ 2) :=
        mul_le_mul hx_ub hyz_ub hyz_nonneg (by linarith)
      linarith
    have hs_lo : 0 ≤ 3 * s + 19 := by linarith [hy.1, hz.1]
    have hpoly : (1 / 2) * (4 + s) ^ 2 * (3 - s) ≤ 686 / 27 := by
      have hdiff : 686 / 27 - (1 / 2) * (4 + s) ^ 2 * (3 - s) =
          (1 / 54) * (3 * s - 2) ^ 2 * (3 * s + 19) := by ring
      have hsq : 0 ≤ (3 * s - 2) ^ 2 := sq_nonneg _
      nlinarith
    have hrewrite : (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z) =
        (2 / 27) * ((2 + x) * ((2 + y) * (2 + z)) * (3 - x - s)) := by
      simp only [s]; ring
    linarith
  · push Not at hs
    have hs_hi : s ≤ 2 := by linarith [hy.2, hz.2]
    by_cases h3xs : 3 - x - s ≤ 0
    · have hcoeff : 0 ≤ (2 / 27) * (2 + x) * (2 + y) * (2 + z) := by
        have h2y : 0 ≤ 2 + y := by linarith [hy.1]
        have h2z : 0 ≤ 2 + z := by linarith [hz.1]
        positivity
      have hnonpos : (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoeff h3xs
      have hrewrite : (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z) =
          (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - s) := by
        simp only [s]; ring
      linarith
    · push Not at h3xs
      have hx_ub : (2 + x) * (3 - x - s) ≤ (1 / 4) * (5 - s) ^ 2 := by
        have hsq : 0 ≤ ((2 + x) - (3 - x - s)) ^ 2 := sq_nonneg _
        nlinarith
      have hx_nonneg : 0 ≤ (2 + x) * (3 - x - s) := mul_nonneg h2x h3xs.le
      have hprod : (2 + x) * (3 - x - s) * ((2 + y) * (2 + z)) ≤
          (1 / 16) * (20 + s - s ^ 2) ^ 2 := by
        have h1 : (2 + x) * (3 - x - s) * ((2 + y) * (2 + z)) ≤
            ((1 / 4) * (5 - s) ^ 2) * ((1 / 4) * (4 + s) ^ 2) :=
          mul_le_mul hx_ub hyz_ub hyz_nonneg (by positivity)
        have hid : ((1 / 4) * (5 - s) ^ 2) * ((1 / 4) * (4 + s) ^ 2) =
            (1 / 16) * (20 + s - s ^ 2) ^ 2 := by ring
        linarith
      have hquad_lo : 0 ≤ 20 + s - s ^ 2 := by nlinarith
      have hquad_hi : 20 + s - s ^ 2 ≤ 20 := by nlinarith
      have hquad_sq : (20 + s - s ^ 2) ^ 2 ≤ 400 := by nlinarith
      have hrewrite : (2 / 27) * (2 + x) * (2 + y) * (2 + z) * (3 - x - y - z) =
          (2 / 27) * ((2 + x) * (3 - x - s) * ((2 + y) * (2 + z))) := by
        simp only [s]; ring
      linarith

private lemma mass3DPoly_bounds {x y z : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (hnot : ¬(0 < x ∧ 0 < y ∧ 0 < z)) :
    4 / 9 ≤ mass3DPoly x y z ∧ mass3DPoly x y z ≤ 4 * 7 ^ 3 / 3 ^ 6 := by
  by_cases hx0 : x ≤ 0
  · exact ⟨mass3DPoly_lower_of_nonpos ⟨hx.1, hx0⟩ hy hz,
      mass3DPoly_upper_of_nonpos ⟨hx.1, hx0⟩ hy hz⟩
  · by_cases hy0 : y ≤ 0
    · rw [mass3DPoly_swap_xy]
      exact ⟨mass3DPoly_lower_of_nonpos ⟨hy.1, hy0⟩ hx hz,
        mass3DPoly_upper_of_nonpos ⟨hy.1, hy0⟩ hx hz⟩
    · push Not at hx0 hy0
      have hz0 : z ≤ 0 := by
        by_contra hzg
        push Not at hzg
        exact hnot ⟨hx0, hy0, hzg⟩
      rw [mass3DPoly_swap_xz]
      exact ⟨mass3DPoly_lower_of_nonpos ⟨hz.1, hz0⟩ hy hx,
        mass3DPoly_upper_of_nonpos ⟨hz.1, hz0⟩ hy hx⟩

/-- **Theorem 3.7** (``): For the 3D mass-based
relaxation scheme `S_m = I - \omega M_3 A_h` with `h ≠ 0`, the optimal LFA smoothing factor is
`\mu_{m,\mathrm{opt}} = 131/212`, uniquely attained at `\omega_{\mathrm{opt}} = 729/848`. -/
theorem mass3D_opt_smoothing_factor {h : ℝ} (hh : h ≠ 0) :
    lfaOptSmoothingFactor (lfaScalarSmoothingFactor 3
        (fun θ ↦ massSymbol3D h (θ 0) (θ 1) (θ 2) * laplaceSymbol3D h (θ 0) (θ 1) (θ 2))) =
        131 / 212 ∧
      lfaScalarSmoothingFactor 3
        (fun θ ↦ massSymbol3D h (θ 0) (θ 1) (θ 2) * laplaceSymbol3D h (θ 0) (θ 1) (θ 2))
        (729 / 848) = 131 / 212 ∧
      ∀ ω : ℝ, ω ≠ 729 / 848 →
        131 / 212 < lfaScalarSmoothingFactor 3
          (fun θ ↦ massSymbol3D h (θ 0) (θ 1) (θ 2) * laplaceSymbol3D h (θ 0) (θ 1) (θ 2)) ω := by
  have ha : (0 : ℝ) < 4 / 9 := by norm_num
  have hab : (4 / 9 : ℝ) < 4 * 7 ^ 3 / 3 ^ 6 := by norm_num
  have hω_eq : (2 : ℝ) / (4 / 9 + 4 * 7 ^ 3 / 3 ^ 6) = 729 / 848 := by norm_num
  have hμ_eq : ((4 * 7 ^ 3 / 3 ^ 6 : ℝ) - 4 / 9) / (4 * 7 ^ 3 / 3 ^ 6 + 4 / 9) = 131 / 212 := by
    norm_num
  have h_range : ∀ θ ∈ lfaHighFreq 3,
      (4 / 9 : ℝ) ≤ massSymbol3D h (θ 0) (θ 1) (θ 2) * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) ∧
        massSymbol3D h (θ 0) (θ 1) (θ 2) * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) ≤
          4 * 7 ^ 3 / 3 ^ 6 := by
    intro θ hθ
    rw [massSymbol3D_mul_laplaceSymbol3D hh]
    obtain ⟨hbox, hnot⟩ := cos_mem_lfaHighFreq_domain hθ
    have hnot' : ¬(0 < Real.cos (θ 0) ∧ 0 < Real.cos (θ 1) ∧ 0 < Real.cos (θ 2)) :=
      fun ⟨h0, h1, h2⟩ ↦ hnot (Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1,
        Fin.forall_fin_one.mpr h2⟩⟩)
    exact mass3DPoly_bounds (hbox 0) (hbox 1) (hbox 2) hnot'
  have h_min : ∃ θ ∈ lfaHighFreq 3,
      massSymbol3D h (θ 0) (θ 1) (θ 2) * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) = 4 / 9 := by
    let x : Fin 3 → ℝ := ![-1, -1, -1]
    have hbox : ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i; fin_cases i <;> simp [x]
    have hnot : ¬(∀ i : Fin 3, 0 < x i) := by
      intro hall
      have h0 := hall 0
      simp only [x, Matrix.cons_val_zero] at h0
      linarith
    obtain ⟨θ, hθ, hcos⟩ := exists_mem_lfaHighFreq_cos_eq hbox hnot
    refine ⟨θ, hθ, ?_⟩
    rw [massSymbol3D_mul_laplaceSymbol3D hh, hcos 0, hcos 1, hcos 2]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have h_max : ∃ θ ∈ lfaHighFreq 3,
      massSymbol3D h (θ 0) (θ 1) (θ 2) * laplaceSymbol3D h (θ 0) (θ 1) (θ 2) =
        4 * 7 ^ 3 / 3 ^ 6 := by
    let x : Fin 3 → ℝ := ![0, 1 / 3, 1 / 3]
    have hbox : ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i; fin_cases i <;> simp [x] <;> norm_num
    have hnot : ¬(∀ i : Fin 3, 0 < x i) := by
      intro hall
      have h0 := hall 0
      simp only [x, Matrix.cons_val_zero] at h0
      linarith
    obtain ⟨θ, hθ, hcos⟩ := exists_mem_lfaHighFreq_cos_eq hbox hnot
    refine ⟨θ, hθ, ?_⟩
    rw [massSymbol3D_mul_laplaceSymbol3D hh, hcos 0, hcos 1, hcos 2]
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 / 3 := rfl
    have hx2 : x 2 = 1 / 3 := rfl
    rw [hx0, hx1, hx2]
    norm_num
  have hopt := lfaScalarSmoothingFactor_opt ha hab h_range h_min h_max
  rw [hω_eq, hμ_eq] at hopt
  exact hopt

end Mass3D

/-! ### 4. Tensor-Product Vertex Stencil Comparison in 3D (Remark 3.2) -/

section Remark3D

/-- 3D tensor-product vertex-based stencil `M_{v,3} = h^{-4} M_v \otimes M_v \otimes M_v`
built from the 1D vertex-wise Vanka stencil `M_v = (h^2 / 12) [1, 4, 10, 4, 1]`. -/
noncomputable def tensorVertStencil3D (h : ℝ) (i : Fin 5 × Fin 5 × Fin 5) : ℝ :=
  h⁻¹ ^ 4 * ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.1)) *
    ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.2.1)) *
    ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.2.2))

/-- Definitional expansion of `tensorVertStencil3D`. -/
theorem tensorVertStencil3D_def (h : ℝ) :
    tensorVertStencil3D h = fun i ↦
      h⁻¹ ^ 4 * ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.1)) *
        ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.2.1)) *
        ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.2.2)) := by
  ext i
  rw [tensorVertStencil3D]

/-- Pointwise evaluation of `tensorVertStencil3D`. -/
@[simp]
theorem tensorVertStencil3D_apply (h : ℝ) (i : Fin 5 × Fin 5 × Fin 5) :
    tensorVertStencil3D h i =
      h⁻¹ ^ 4 * ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.1)) *
        ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.2.1)) *
        ((h ^ 2 / 12) * (![1, 4, 10, 4, 1] i.2.2)) := by
  rw [tensorVertStencil3D]

/-- Fourier symbol `\widetilde{M}_{v,3}(\theta_1, \theta_2, \theta_3)` of the 3D tensor-product
vertex stencil `M_{v,3}`. -/
noncomputable def tensorVertSymbol3D (h θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  (h ^ 2 / 27) * ((Real.cos θ₁ + 1) ^ 2 + 1) * ((Real.cos θ₂ + 1) ^ 2 + 1) *
    ((Real.cos θ₃ + 1) ^ 2 + 1)

/-- Definitional expansion of `tensorVertSymbol3D`. -/
theorem tensorVertSymbol3D_def :
    tensorVertSymbol3D = fun h θ₁ θ₂ θ₃ ↦
      (h ^ 2 / 27) * ((Real.cos θ₁ + 1) ^ 2 + 1) * ((Real.cos θ₂ + 1) ^ 2 + 1) *
        ((Real.cos θ₃ + 1) ^ 2 + 1) := by
  ext h θ₁ θ₂ θ₃
  rw [tensorVertSymbol3D]

/-- Pointwise evaluation of `tensorVertSymbol3D`. -/
@[simp]
theorem tensorVertSymbol3D_apply (h θ₁ θ₂ θ₃ : ℝ) :
    tensorVertSymbol3D h θ₁ θ₂ θ₃ =
      (h ^ 2 / 27) * ((Real.cos θ₁ + 1) ^ 2 + 1) * ((Real.cos θ₂ + 1) ^ 2 + 1) *
        ((Real.cos θ₃ + 1) ^ 2 + 1) := by
  rw [tensorVertSymbol3D]

private lemma tensorVertStencil1D_fourierSymbol (θ : ℝ) :
    (∑ j : Fin 5, ((![1, 4, 10, 4, 1] j : ℝ) : ℂ) * Complex.exp (((j : ℤ) - 2) * θ * Complex.I)) =
      (4 * ((Real.cos θ + 1) ^ 2 + 1) : ℂ) := by
  rw [Fin.sum_univ_five]
  have hn3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hn4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have h0 : Complex.exp (((((0 : Fin 5) : ℤ) - 2) * θ * Complex.I)) =
      Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) := by
    congr 1; simp only [Fin.val_zero, Nat.cast_zero]; push_cast; ring
  have h1 : Complex.exp (((((1 : Fin 5) : ℤ) - 2) * θ * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; simp only [Fin.val_one, Nat.cast_one]; push_cast; ring
  have h2 : Complex.exp (((((2 : Fin 5) : ℤ) - 2) * θ * Complex.I)) = 1 := by
    have harg : ((((2 : Fin 5) : ℤ) - 2) * (θ : ℂ) * Complex.I) = 0 := by
      simp only [Fin.val_two, Nat.cast_ofNat]; push_cast; ring
    rw [harg, Complex.exp_zero]
  have h3 : Complex.exp (((((3 : Fin 5) : ℤ) - 2) * θ * Complex.I)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1; simp only [hn3, Nat.cast_ofNat]; push_cast; ring
  have h4 : Complex.exp (((((4 : Fin 5) : ℤ) - 2) * θ * Complex.I)) =
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; simp only [hn4, Nat.cast_ofNat]; push_cast; ring
  have hv0 : (![1, 4, 10, 4, 1] 0 : ℝ) = 1 := rfl
  have hv1 : (![1, 4, 10, 4, 1] 1 : ℝ) = 4 := rfl
  have hv2 : (![1, 4, 10, 4, 1] 2 : ℝ) = 10 := rfl
  have hv3 : (![1, 4, 10, 4, 1] 3 : ℝ) = 4 := rfl
  have hv4 : (![1, 4, 10, 4, 1] 4 : ℝ) = 1 := rfl
  rw [h0, h1, h2, h3, h4, hv0, hv1, hv2, hv3, hv4, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_neg, Complex.sin_neg, Complex.cos_two_mul]
  ring

/-- The 3D discrete Fourier transform of the tensor-product vertex stencil
`tensorVertStencil3D h` equals `tensorVertSymbol3D h` for any nonzero grid spacing `h ≠ 0`. -/
theorem tensorVertStencil3D_fourierSymbol {h : ℝ} (hh : h ≠ 0) (θ₁ θ₂ θ₃ : ℝ) :
    (∑ i : Fin 5 × Fin 5 × Fin 5,
      (tensorVertStencil3D h i : ℂ) *
        Complex.exp ((((i.1 : ℤ) - 2) * θ₁ + ((i.2.1 : ℤ) - 2) * θ₂ +
          ((i.2.2 : ℤ) - 2) * θ₃) * Complex.I)) =
      (tensorVertSymbol3D h θ₁ θ₂ θ₃ : ℂ) := by
  have hsummand : ∀ i : Fin 5 × Fin 5 × Fin 5,
      (tensorVertStencil3D h i : ℂ) *
        Complex.exp ((((i.1 : ℤ) - 2) * θ₁ + ((i.2.1 : ℤ) - 2) * θ₂ +
          ((i.2.2 : ℤ) - 2) * θ₃) * Complex.I) =
      ((h⁻¹ ^ 4 * (h ^ 2 / 12) ^ 3 : ℝ) : ℂ) *
        ((![1, 4, 10, 4, 1] i.1 : ℝ) * Complex.exp (((i.1 : ℤ) - 2) * θ₁ * Complex.I) *
         ((![1, 4, 10, 4, 1] i.2.1 : ℝ) * Complex.exp (((i.2.1 : ℤ) - 2) * θ₂ * Complex.I)) *
         ((![1, 4, 10, 4, 1] i.2.2 : ℝ) * Complex.exp (((i.2.2 : ℤ) - 2) * θ₃ * Complex.I))) := by
    intro i
    simp only [tensorVertStencil3D_apply]
    have hexp : Complex.exp ((((i.1 : ℤ) - 2) * θ₁ + ((i.2.1 : ℤ) - 2) * θ₂ +
          ((i.2.2 : ℤ) - 2) * θ₃) * Complex.I) =
        Complex.exp (((i.1 : ℤ) - 2) * θ₁ * Complex.I) *
          Complex.exp (((i.2.1 : ℤ) - 2) * θ₂ * Complex.I) *
          Complex.exp (((i.2.2 : ℤ) - 2) * θ₃ * Complex.I) := by
      rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    rw [hexp]
    push_cast
    ring
  simp_rw [hsummand]
  rw [triple_sum_factor ((h⁻¹ ^ 4 * (h ^ 2 / 12) ^ 3 : ℝ) : ℂ)
      (fun i₁ : Fin 5 ↦
        ((![1, 4, 10, 4, 1] i₁ : ℝ) : ℂ) * Complex.exp (((i₁ : ℤ) - 2) * θ₁ * Complex.I))
      (fun i₂ : Fin 5 ↦
        ((![1, 4, 10, 4, 1] i₂ : ℝ) : ℂ) * Complex.exp (((i₂ : ℤ) - 2) * θ₂ * Complex.I))
      (fun i₃ : Fin 5 ↦
        ((![1, 4, 10, 4, 1] i₃ : ℝ) : ℂ) * Complex.exp (((i₃ : ℤ) - 2) * θ₃ * Complex.I)),
    tensorVertStencil1D_fourierSymbol, tensorVertStencil1D_fourierSymbol,
    tensorVertStencil1D_fourierSymbol]
  have hreal : h⁻¹ ^ 4 * (h ^ 2 / 12) ^ 3 *
      ((4 * ((Real.cos θ₁ + 1) ^ 2 + 1)) * (4 * ((Real.cos θ₂ + 1) ^ 2 + 1)) *
      (4 * ((Real.cos θ₃ + 1) ^ 2 + 1))) =
      tensorVertSymbol3D h θ₁ θ₂ θ₃ := by
    simp only [tensorVertSymbol3D_apply]
    field_simp
    ring
  exact_mod_cast hreal

/-- **Remark 3.2**: In 3D, the optimal LFA smoothing factor `\mu_{m,\mathrm{opt}} = 131/212`
of the scaled mass smoother `M_3` is strictly smaller than the numerically observed smoothing
factor `0.800 = 4/5` of the tensor-product vertex stencil `M_{v,3}`. -/
theorem remark_3d_tensor_vert_vs_mass :
    (131 / 212 : ℝ) < 4 / 5 := by
  norm_num

end Remark3D

end Papers.arxiv_2111_03190
