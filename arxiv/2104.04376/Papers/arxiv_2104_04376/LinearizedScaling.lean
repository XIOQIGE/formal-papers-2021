module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao,
"Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter",
arXiv:2104.04376 (v1), https://arxiv.org/abs/2104.04376.
Original paper copyright (c) 2021 Stefan Bilbao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_04376.LinearizedEnergy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linearised Moog VCF: Diagonal State Scaling and Full-Range Stability (`arXiv:2104.04376v1`)

This module formalizes the scaled linearised Moog VCF system from Section 2 (lines 127–152) of
Stefan Bilbao, *Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter*
(`arXiv:2104.04376v1`), introducing the diagonal state scaling
$\mathbf{D} = \mathrm{diag}(1, \alpha, \alpha^2, \alpha^3)$, the scaled system matrix
$\mathbf{B}$ satisfying $\mathbf{D}\mathbf{A} = \mathbf{B}\mathbf{D}$, its symmetric part
$\mathbf{B}_s = \frac{1}{2}(\mathbf{B} + \mathbf{B}^T)$, and the scaled quadratic Lyapunov
function $V(\mathbf{w}) = \frac{1}{2}\mathbf{w}^T\mathbf{w} =
\frac{1}{2}\mathbf{x}^T\mathbf{D}^2\mathbf{x}$.

## Main declarations

- `Papers.arxiv_2104_04376.linearScaleMatrix`,
  `Papers.arxiv_2104_04376.scaledLinearMoogMatrix`,
  `Papers.arxiv_2104_04376.linearScaleMatrix_mul_linearMoogMatrix`, and
  `Papers.arxiv_2104_04376.linearScaleMatrix_mul_linearMoogMatrix_mul_inv`: diagonal scaling
  $\mathbf{D} = \mathrm{diag}(1, \alpha, \alpha^2, \alpha^3)$, scaled system matrix $\mathbf{B}$,
  and similarity relations $\mathbf{D}\mathbf{A} = \mathbf{B}\mathbf{D}$ and
  $\mathbf{D}\mathbf{A}\mathbf{D}^{-1} = \mathbf{B}$ ($\alpha \ne 0$).
- `Papers.arxiv_2104_04376.scaledLinearMoogSymmMatrix`,
  `Papers.arxiv_2104_04376.neg_dotProduct_scaledLinearMoogSymmMatrix_eq`,
  `Papers.arxiv_2104_04376.posDef_neg_scaledLinearMoogSymmMatrix_iff`, and
  `Papers.arxiv_2104_04376.posSemidef_neg_scaledLinearMoogSymmMatrix_iff`: symmetric matrix
  $\mathbf{B}_s = \frac{1}{2}(\mathbf{B} + \mathbf{B}^T)$, exact sum-of-squares decomposition of
  $-\mathbf{v}^T\mathbf{B}_s\mathbf{v}$, and sharp negative-definiteness (`r < 1`) and
  negative-semidefiniteness (`r ≤ 1`) characterizations.
- `Papers.arxiv_2104_04376.scaledLinearEnergy`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_eq_linearEnergy_comp`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_isLyapunovC1`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_isLyapunovC2`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_isLyapunovC4`,
  `Papers.arxiv_2104_04376.hasDerivAt_linearScaleMatrix_comp`,
  `Papers.arxiv_2104_04376.hasDerivAt_scaledLinearEnergy_comp`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_isLyapunovC3Prime_iff`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_isLyapunovC3_iff`,
  `Papers.arxiv_2104_04376.scaledLinearMoogMatrix_isLyapunovC3Prime_iff`, and
  `Papers.arxiv_2104_04376.scaledLinearMoogMatrix_isLyapunovC3_iff`: scaled quadratic Lyapunov
  energy in both original $\mathbf{x}$-coordinates and scaled $\mathbf{w}$-coordinates,
  recovering `(C3)' ↔ r < 1` and `(C3) ↔ r ≤ 1` for $0 < r$.
- `Papers.arxiv_2104_04376.antitone_scaledLinearEnergy_comp`,
  `Papers.arxiv_2104_04376.norm_linearSolution_bounded_of_le_one`,
  `Papers.arxiv_2104_04376.lyapunovStable_linearMoogVCF_of_le_one`,
  `Papers.arxiv_2104_04376.isLyapunovStable_linearMoogVCF_of_le_one`,
  `Papers.arxiv_2104_04376.globallyAsymptoticallyStable_linearMoogVCF_of_lt_one`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_linearMoogVCF_of_lt_one`, and
  `Papers.arxiv_2104_04376.not_tendsto_zero_linearMoogVCF_at_one`: full-range Lyapunov stability
  over $0 \le r \le 1$, global asymptotic stability over $0 \le r < 1$, and non-convergence of
  oscillatory modes to `0` at $r = 1$.

## Source correspondence

From `arxiv_techreport_vcf.tex` (Section 2, lines 127–152):
- Diagonal scaling $\mathbf{w} = \mathbf{D}\mathbf{x}$ and scaled system matrix $\mathbf{B}$
  (lines 127–142): `Papers.arxiv_2104_04376.linearScaleMatrix`,
  `Papers.arxiv_2104_04376.scaledLinearMoogMatrix`,
  `Papers.arxiv_2104_04376.det_linearScaleMatrix`,
  `Papers.arxiv_2104_04376.linearScaleMatrix_mul_linearMoogMatrix`,
  `Papers.arxiv_2104_04376.linearScaleMatrix_mul_linearMoogMatrix_mul_inv`.
- Scaled quadratic Lyapunov energy $V(\mathbf{w}) = \frac{1}{2}\mathbf{w}^T\mathbf{w} =
  \frac{1}{2}\mathbf{x}^T\mathbf{D}^2\mathbf{x}$ and symmetric matrix $\mathbf{B}_s$
  (lines 143–151): `Papers.arxiv_2104_04376.scaledLinearMoogSymmMatrix`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_eq_linearEnergy_comp`,
  `Papers.arxiv_2104_04376.hasDerivAt_linearScaleMatrix_comp`,
  `Papers.arxiv_2104_04376.hasDerivAt_scaledLinearEnergy_comp`,
  `Papers.arxiv_2104_04376.posDef_neg_scaledLinearMoogSymmMatrix_iff`,
  `Papers.arxiv_2104_04376.posSemidef_neg_scaledLinearMoogSymmMatrix_iff`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_isLyapunovC3Prime_iff`,
  `Papers.arxiv_2104_04376.scaledLinearEnergy_isLyapunovC3_iff`,
  `Papers.arxiv_2104_04376.scaledLinearMoogMatrix_isLyapunovC3Prime_iff`,
  `Papers.arxiv_2104_04376.scaledLinearMoogMatrix_isLyapunovC3_iff`,
  `Papers.arxiv_2104_04376.norm_linearSolution_bounded_of_le_one`,
  `Papers.arxiv_2104_04376.lyapunovStable_linearMoogVCF_of_le_one`,
  `Papers.arxiv_2104_04376.isLyapunovStable_linearMoogVCF_of_le_one`,
  `Papers.arxiv_2104_04376.globallyAsymptoticallyStable_linearMoogVCF_of_lt_one`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_linearMoogVCF_of_lt_one`,
  `Papers.arxiv_2104_04376.not_tendsto_zero_linearMoogVCF_at_one`.

## Formalization notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2104_04376

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Scaled Linear System (`D`, `B`, `B_s`) and Scaled Quadratic Lyapunov Energy -/

section ScaledLinearSystem

/-- The diagonal scaling matrix $\mathbf{D} = \mathrm{diag}(1, \alpha, \alpha^2, \alpha^3)$. -/
noncomputable def linearScaleMatrix (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, α, α ^ 2, α ^ 3]

/-- Definitional equation for `Papers.arxiv_2104_04376.linearScaleMatrix`. -/
theorem linearScaleMatrix_def (α : ℝ) :
    linearScaleMatrix α = Matrix.diagonal ![1, α, α ^ 2, α ^ 3] := by rfl

@[simp, grind =]
theorem linearScaleMatrix_apply (α : ℝ) (i j : Fin 4) :
    linearScaleMatrix α i j = if i = j then ![1, α, α ^ 2, α ^ 3] i else 0 := by rfl

/-- `Papers.arxiv_2104_04376.linearScaleMatrix α` is symmetric (`ᵀ = self`). -/
theorem linearScaleMatrix_transpose (α : ℝ) :
    (linearScaleMatrix α)ᵀ = linearScaleMatrix α := by
  rw [linearScaleMatrix_def, Matrix.diagonal_transpose]

/-- `Papers.arxiv_2104_04376.linearScaleMatrix α` is real Hermitian (symmetric). -/
theorem isHermitian_linearScaleMatrix (α : ℝ) :
    (linearScaleMatrix α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (linearScaleMatrix_transpose α)

/-- Determinant of `Papers.arxiv_2104_04376.linearScaleMatrix α`:
`(linearScaleMatrix α).det = α ^ 6`. -/
@[simp, grind =]
theorem det_linearScaleMatrix (α : ℝ) : (linearScaleMatrix α).det = α ^ 6 := by
  rw [linearScaleMatrix_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp
  ring

@[simp, grind =]
theorem linearScaleMatrix_mulVec_zero (α : ℝ) (v : Fin 4 → ℝ) :
    (linearScaleMatrix α *ᵥ v) 0 = v 0 := by
  simp [linearScaleMatrix_def, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem linearScaleMatrix_mulVec_one (α : ℝ) (v : Fin 4 → ℝ) :
    (linearScaleMatrix α *ᵥ v) 1 = α * v 1 := by
  simp [linearScaleMatrix_def, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem linearScaleMatrix_mulVec_two (α : ℝ) (v : Fin 4 → ℝ) :
    (linearScaleMatrix α *ᵥ v) 2 = α ^ 2 * v 2 := by
  simp [linearScaleMatrix_def, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem linearScaleMatrix_mulVec_three (α : ℝ) (v : Fin 4 → ℝ) :
    (linearScaleMatrix α *ᵥ v) 3 = α ^ 3 * v 3 := by
  simp [linearScaleMatrix_def, Matrix.mulVec_diagonal]

/-- The scaled linearised system matrix $\mathbf{B}$ satisfying $\mathbf{D}\mathbf{A} =
\mathbf{B}\mathbf{D}$. -/
noncomputable def scaledLinearMoogMatrix (ω₀ α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then -ω₀ else if j = 3 then -ω₀ * α else 0
    else if i = 1 then if j = 0 then ω₀ * α else if j = 1 then -ω₀ else 0
    else if i = 2 then if j = 1 then ω₀ * α else if j = 2 then -ω₀ else 0
    else if j = 2 then ω₀ * α else if j = 3 then -ω₀ else 0

/-- Definitional equation for `Papers.arxiv_2104_04376.scaledLinearMoogMatrix`. -/
theorem scaledLinearMoogMatrix_def (ω₀ α : ℝ) :
    scaledLinearMoogMatrix ω₀ α =
      Matrix.of fun i j ↦
        if i = 0 then if j = 0 then -ω₀ else if j = 3 then -ω₀ * α else 0
        else if i = 1 then if j = 0 then ω₀ * α else if j = 1 then -ω₀ else 0
        else if i = 2 then if j = 1 then ω₀ * α else if j = 2 then -ω₀ else 0
        else if j = 2 then ω₀ * α else if j = 3 then -ω₀ else 0 := by rfl

@[simp, grind =]
theorem scaledLinearMoogMatrix_apply (ω₀ α : ℝ) (i j : Fin 4) :
    scaledLinearMoogMatrix ω₀ α i j =
      if i = 0 then if j = 0 then -ω₀ else if j = 3 then -ω₀ * α else 0
      else if i = 1 then if j = 0 then ω₀ * α else if j = 1 then -ω₀ else 0
      else if i = 2 then if j = 1 then ω₀ * α else if j = 2 then -ω₀ else 0
      else if j = 2 then ω₀ * α else if j = 3 then -ω₀ else 0 := by rfl

@[simp, grind =]
theorem scaledLinearMoogMatrix_mulVec_zero (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (scaledLinearMoogMatrix ω₀ α *ᵥ v) 0 = ω₀ * (-v 0 - α * v 3) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, scaledLinearMoogMatrix_apply]
  norm_num; ring

@[simp, grind =]
theorem scaledLinearMoogMatrix_mulVec_one (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (scaledLinearMoogMatrix ω₀ α *ᵥ v) 1 = ω₀ * (-v 1 + α * v 0) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, scaledLinearMoogMatrix_apply]
  norm_num; ring

@[simp, grind =]
theorem scaledLinearMoogMatrix_mulVec_two (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (scaledLinearMoogMatrix ω₀ α *ᵥ v) 2 = ω₀ * (-v 2 + α * v 1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, scaledLinearMoogMatrix_apply]
  norm_num; ring

@[simp, grind =]
theorem scaledLinearMoogMatrix_mulVec_three (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (scaledLinearMoogMatrix ω₀ α *ᵥ v) 3 = ω₀ * (-v 3 + α * v 2) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, scaledLinearMoogMatrix_apply]
  norm_num; ring

/-- Similarity relation `D * A = B * D` between `Papers.arxiv_2104_04376.linearMoogMatrix` and
`Papers.arxiv_2104_04376.scaledLinearMoogMatrix`. -/
theorem linearScaleMatrix_mul_linearMoogMatrix (ω₀ α : ℝ) :
    linearScaleMatrix α * linearMoogMatrix ω₀ α =
      scaledLinearMoogMatrix ω₀ α * linearScaleMatrix α := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Similarity conjugation `D * A * D⁻¹ = B` when `α ≠ 0`. -/
theorem linearScaleMatrix_mul_linearMoogMatrix_mul_inv {ω₀ α : ℝ} (hα : α ≠ 0) :
    linearScaleMatrix α * linearMoogMatrix ω₀ α * (linearScaleMatrix α)⁻¹ =
      scaledLinearMoogMatrix ω₀ α := by
  have hunit : IsUnit (linearScaleMatrix α).det := by
    rw [det_linearScaleMatrix]; exact (pow_ne_zero 6 hα).isUnit
  rw [linearScaleMatrix_mul_linearMoogMatrix, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit,
    Matrix.mul_one]

/-- The symmetric part $\mathbf{B}_s = \frac{1}{2}(\mathbf{B} + \mathbf{B}^T)$ of
`Papers.arxiv_2104_04376.scaledLinearMoogMatrix ω₀ α`. -/
noncomputable def scaledLinearMoogSymmMatrix (ω₀ α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (scaledLinearMoogMatrix ω₀ α + (scaledLinearMoogMatrix ω₀ α)ᵀ)

/-- Definitional equation for `Papers.arxiv_2104_04376.scaledLinearMoogSymmMatrix`. -/
theorem scaledLinearMoogSymmMatrix_def (ω₀ α : ℝ) :
    scaledLinearMoogSymmMatrix ω₀ α =
      (1 / 2 : ℝ) • (scaledLinearMoogMatrix ω₀ α + (scaledLinearMoogMatrix ω₀ α)ᵀ) := by rfl

/-- Entrywise formula for `Papers.arxiv_2104_04376.scaledLinearMoogSymmMatrix`. -/
theorem scaledLinearMoogSymmMatrix_apply (ω₀ α : ℝ) (i j : Fin 4) :
    scaledLinearMoogSymmMatrix ω₀ α i j =
      (1 / 2 : ℝ) * (scaledLinearMoogMatrix ω₀ α i j + scaledLinearMoogMatrix ω₀ α j i) := by
  simp [scaledLinearMoogSymmMatrix_def]

/-- `Papers.arxiv_2104_04376.scaledLinearMoogSymmMatrix ω₀ α` is symmetric (`ᵀ = self`). -/
theorem scaledLinearMoogSymmMatrix_transpose (ω₀ α : ℝ) :
    (scaledLinearMoogSymmMatrix ω₀ α)ᵀ = scaledLinearMoogSymmMatrix ω₀ α := by
  rw [scaledLinearMoogSymmMatrix_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- `Papers.arxiv_2104_04376.scaledLinearMoogSymmMatrix ω₀ α` is real Hermitian (symmetric). -/
theorem isHermitian_scaledLinearMoogSymmMatrix (ω₀ α : ℝ) :
    (scaledLinearMoogSymmMatrix ω₀ α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (scaledLinearMoogSymmMatrix_transpose ω₀ α)

/-- Exact sum-of-squares identity for `-vᵀ B_s v`, showing the exact threshold `α² = 2`. -/
theorem neg_dotProduct_scaledLinearMoogSymmMatrix_eq (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    -(v ⬝ᵥ (scaledLinearMoogSymmMatrix ω₀ α) *ᵥ v) =
      ω₀ * ((v 1 - (α / 2) * (v 0 + v 2)) ^ 2 +
        (v 3 - (α / 2) * (v 2 - v 0)) ^ 2 +
        (1 - α ^ 2 / 2) * (v 0 ^ 2 + v 2 ^ 2)) := by
  rw [scaledLinearMoogSymmMatrix_def, dotProduct_symmPart_mulVec]
  simp only [dotProduct, Fin.sum_univ_four, scaledLinearMoogMatrix_mulVec_zero,
    scaledLinearMoogMatrix_mulVec_one, scaledLinearMoogMatrix_mulVec_two,
    scaledLinearMoogMatrix_mulVec_three]
  ring

private noncomputable def scaledSymmTestVec (α : ℝ) : Fin 4 → ℝ :=
  ![1, α / 2, 0, -(α / 2)]

private lemma scaledSymmTestVec_ne_zero (α : ℝ) : scaledSymmTestVec α ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [scaledSymmTestVec] at h0

private lemma neg_dotProduct_scaledLinearMoogSymmMatrix_testVec (ω₀ α : ℝ) :
    -(scaledSymmTestVec α ⬝ᵥ (scaledLinearMoogSymmMatrix ω₀ α) *ᵥ scaledSymmTestVec α) =
      ω₀ * (1 - α ^ 2 / 2) := by
  rw [neg_dotProduct_scaledLinearMoogSymmMatrix_eq]
  simp [scaledSymmTestVec]

/-- Sharp negative-definiteness characterization for `B_s`: for `ω₀ > 0` and `0 < r`,
`(-scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).PosDef ↔ r < 1`. -/
theorem posDef_neg_scaledLinearMoogSymmMatrix_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 < r) :
    (-scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).PosDef ↔ r < 1 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hα_nonneg : 0 ≤ moogAlpha r := moogAlpha_nonneg hr.le
  constructor
  · intro ⟨_, hpos⟩
    have htest := hpos (scaledSymmTestVec_ne_zero (moogAlpha r))
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at htest
    rw [neg_dotProduct_scaledLinearMoogSymmMatrix_testVec] at htest
    have hlt2 : moogAlpha r ^ 2 < 2 := by nlinarith
    have hα_lt : moogAlpha r < Real.sqrt 2 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rwa [Real.sq_sqrt zero_le_two])
    exact (moogAlpha_lt_sqrt_two_iff hr.le).1 hα_lt
  · intro hr1
    have hα_lt : moogAlpha r < Real.sqrt 2 := (moogAlpha_lt_sqrt_two_iff hr.le).2 hr1
    have hα_sq : moogAlpha r ^ 2 < 2 := by
      calc
        moogAlpha r ^ 2 < Real.sqrt 2 ^ 2 := by gcongr
        _ = 2 := Real.sq_sqrt zero_le_two
    have hc : 0 < 1 - moogAlpha r ^ 2 / 2 := by linarith
    refine ⟨(isHermitian_scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v hv ↦ ?_⟩
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    rw [neg_dotProduct_scaledLinearMoogSymmMatrix_eq]
    have hs1 : 0 ≤ (v 1 - (moogAlpha r / 2) * (v 0 + v 2)) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (v 3 - (moogAlpha r / 2) * (v 2 - v 0)) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (1 - moogAlpha r ^ 2 / 2) * (v 0 ^ 2 + v 2 ^ 2) := by positivity
    have hnn : 0 ≤ (v 1 - (moogAlpha r / 2) * (v 0 + v 2)) ^ 2 +
        (v 3 - (moogAlpha r / 2) * (v 2 - v 0)) ^ 2 +
        (1 - moogAlpha r ^ 2 / 2) * (v 0 ^ 2 + v 2 ^ 2) := by linarith
    refine mul_pos hω (lt_of_le_of_ne hnn fun heq ↦ hv ?_)
    have hprod : (1 - moogAlpha r ^ 2 / 2) * (v 0 ^ 2 + v 2 ^ 2) = 0 := by linarith
    have hv02 : v 0 ^ 2 + v 2 ^ 2 = 0 := (mul_eq_zero.1 hprod).resolve_left hc.ne'
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    rw [hv02, mul_zero, add_zero] at heq
    have hv1 : v 1 = 0 := by
      have hsq : (v 1 - (moogAlpha r / 2) * (v 0 + v 2)) ^ 2 = 0 := by linarith
      simpa [hv0, hv2] using sq_eq_zero_iff.1 hsq
    have hv3 : v 3 = 0 := by
      have hsq : (v 3 - (moogAlpha r / 2) * (v 2 - v 0)) ^ 2 = 0 := by linarith
      simpa [hv0, hv2] using sq_eq_zero_iff.1 hsq
    ext i
    fin_cases i <;> assumption

/-- Sharp negative-semidefiniteness characterization for `B_s`: for `ω₀ > 0` and `0 < r`,
`(-scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).PosSemidef ↔ r ≤ 1`. -/
theorem posSemidef_neg_scaledLinearMoogSymmMatrix_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 < r) :
    (-scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).PosSemidef ↔ r ≤ 1 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hα_nonneg : 0 ≤ moogAlpha r := moogAlpha_nonneg hr.le
  constructor
  · intro ⟨_, hnn⟩
    have htest := hnn (scaledSymmTestVec (moogAlpha r))
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at htest
    rw [neg_dotProduct_scaledLinearMoogSymmMatrix_testVec] at htest
    have hle2 : moogAlpha r ^ 2 ≤ 2 := by nlinarith
    have hα_le : moogAlpha r ≤ Real.sqrt 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg 2)
        (by rwa [Real.sq_sqrt zero_le_two])
    exact (moogAlpha_le_sqrt_two_iff hr.le).1 hα_le
  · intro hr1
    have hα_le : moogAlpha r ≤ Real.sqrt 2 := (moogAlpha_le_sqrt_two_iff hr.le).2 hr1
    have hα_sq : moogAlpha r ^ 2 ≤ 2 := by
      calc
        moogAlpha r ^ 2 ≤ Real.sqrt 2 ^ 2 := by gcongr
        _ = 2 := Real.sq_sqrt zero_le_two
    have hc : 0 ≤ 1 - moogAlpha r ^ 2 / 2 := by linarith
    refine ⟨(isHermitian_scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v ↦ ?_⟩
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    rw [neg_dotProduct_scaledLinearMoogSymmMatrix_eq]
    refine mul_nonneg hω.le ?_
    positivity

/-- The scaled quadratic Lyapunov energy
$V(\mathbf{x}) = \frac{1}{2} \|\mathbf{D}\mathbf{x}\|^2 =
\frac{1}{2} \mathbf{x}^T\mathbf{D}^2\mathbf{x}$ on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def scaledLinearEnergy (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / 2 : ℝ) * ‖(linearScaleMatrix α).toEuclideanLin x‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2104_04376.scaledLinearEnergy`. -/
theorem scaledLinearEnergy_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    scaledLinearEnergy α x = (1 / 2 : ℝ) * ‖(linearScaleMatrix α).toEuclideanLin x‖ ^ 2 := by rfl

/-- Coordinate-change identity `scaledLinearEnergy α x = linearEnergy (D.toEuclideanLin x)`. -/
theorem scaledLinearEnergy_eq_linearEnergy_comp (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    scaledLinearEnergy α x = linearEnergy ((linearScaleMatrix α).toEuclideanLin x) := by
  rw [scaledLinearEnergy_def, linearEnergy_def]

@[simp, grind =]
theorem scaledLinearEnergy_zero (α : ℝ) : scaledLinearEnergy α 0 = 0 := by
  simp [scaledLinearEnergy_def]

/-- Nonnegativity of `Papers.arxiv_2104_04376.scaledLinearEnergy`. -/
theorem scaledLinearEnergy_nonneg (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ scaledLinearEnergy α x := by
  rw [scaledLinearEnergy_def]
  positivity

/-- Quadratic-form identity
`scaledLinearEnergy α x = (1 / 2) * (x.ofLp ⬝ᵥ (linearScaleMatrix α ^ 2) *ᵥ x.ofLp)`. -/
theorem scaledLinearEnergy_eq_half_dotProduct (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    scaledLinearEnergy α x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (linearScaleMatrix α ^ 2) *ᵥ x.ofLp) := by
  rw [scaledLinearEnergy_def, ← real_inner_self_eq_norm_sq]
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin ((linearScaleMatrix α).toEuclideanLin x) =
      (linearScaleMatrix α).toEuclideanLin x := by
    simp
  have hsq := Matrix.inner_toEuclideanLin_toEuclideanLin (linearScaleMatrix α)
    (1 : Matrix (Fin 4) (Fin 4) ℝ) x
  rw [h1] at hsq
  rw [hsq]
  have hD : (linearScaleMatrix α)ᴴ * (1 : Matrix (Fin 4) (Fin 4) ℝ) * linearScaleMatrix α =
      linearScaleMatrix α ^ 2 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, linearScaleMatrix_transpose, Matrix.mul_one,
      sq]
  rw [hD, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

/-- Coordinate sum formula for `Papers.arxiv_2104_04376.scaledLinearEnergy`. -/
theorem scaledLinearEnergy_eq_sum (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    scaledLinearEnergy α x =
      (1 / 2 : ℝ) * (x 0 ^ 2 + α ^ 2 * x 1 ^ 2 + α ^ 4 * x 2 ^ 2 + α ^ 6 * x 3 ^ 2) := by
  rw [scaledLinearEnergy_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
    linearScaleMatrix_mulVec_zero, linearScaleMatrix_mulVec_one, linearScaleMatrix_mulVec_two,
    linearScaleMatrix_mulVec_three]
  ring

/-- `Papers.arxiv_2104_04376.scaledLinearEnergy α` satisfies Lyapunov condition `(C1)`. -/
theorem scaledLinearEnergy_isLyapunovC1 (α : ℝ) : IsLyapunovC1 (scaledLinearEnergy α) := by
  rw [isLyapunovC1_iff]
  exact scaledLinearEnergy_zero α

/-- `Papers.arxiv_2104_04376.scaledLinearEnergy α` satisfies Lyapunov condition `(C2)` whenever
`α ≠ 0`. -/
theorem scaledLinearEnergy_isLyapunovC2 {α : ℝ} (hα : α ≠ 0) :
    IsLyapunovC2 (scaledLinearEnergy α) := by
  rw [isLyapunovC2_iff]
  intro x hx
  rw [scaledLinearEnergy_eq_sum]
  have hnorm : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hpos : 0 < x 0 ^ 2 + α ^ 2 * x 1 ^ 2 + α ^ 4 * x 2 ^ 2 + α ^ 6 * x 3 ^ 2 := by
    by_contra hnot
    have hle : x 0 ^ 2 + α ^ 2 * x 1 ^ 2 + α ^ 4 * x 2 ^ 2 + α ^ 6 * x 3 ^ 2 ≤ 0 := not_lt.1 hnot
    have h0nn : 0 ≤ x 0 ^ 2 := by positivity
    have h1nn : 0 ≤ α ^ 2 * x 1 ^ 2 := by positivity
    have h2nn : 0 ≤ α ^ 4 * x 2 ^ 2 := by positivity
    have h3nn : 0 ≤ α ^ 6 * x 3 ^ 2 := by positivity
    have hx0 : x 0 = 0 := sq_eq_zero_iff.1 (by linarith)
    have hx1 : x 1 = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith)).resolve_left
      (pow_ne_zero 2 hα))
    have hx2 : x 2 = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith)).resolve_left
      (pow_ne_zero 4 hα))
    have hx3 : x 3 = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith)).resolve_left
      (pow_ne_zero 6 hα))
    simp [hx0, hx1, hx2, hx3] at hnorm
  positivity

private lemma scaledLinearEnergy_lower_bound (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (1 / 2 : ℝ) * min 1 (min (α ^ 2) (min (α ^ 4) (α ^ 6))) * ‖x‖ ^ 2 ≤
      scaledLinearEnergy α x := by
  let c : ℝ := min 1 (min (α ^ 2) (min (α ^ 4) (α ^ 6)))
  have hc0 : c ≤ 1 := min_le_left _ _
  have hc1 : c ≤ α ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : c ≤ α ^ 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : c ≤ α ^ 6 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [scaledLinearEnergy_eq_sum, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma scaledLinearEnergy_upper_bound (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    scaledLinearEnergy α x ≤
      (1 / 2 : ℝ) * max 1 (max (α ^ 2) (max (α ^ 4) (α ^ 6))) * ‖x‖ ^ 2 := by
  let C : ℝ := max 1 (max (α ^ 2) (max (α ^ 4) (α ^ 6)))
  have hC0 : 1 ≤ C := le_max_left _ _
  have hC1 : α ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : α ^ 4 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3 : α ^ 6 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  rw [scaledLinearEnergy_eq_sum, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- `Papers.arxiv_2104_04376.scaledLinearEnergy α` satisfies radial unboundedness `(C4)`
whenever `α ≠ 0`. -/
theorem scaledLinearEnergy_isLyapunovC4 {α : ℝ} (hα : α ≠ 0) :
    IsLyapunovC4 (scaledLinearEnergy α) := by
  rw [isLyapunovC4_iff_forall_exists_norm_le]
  intro M
  let c : ℝ := (1 / 2 : ℝ) * min 1 (min (α ^ 2) (min (α ^ 4) (α ^ 6)))
  have hc_pos : 0 < c := by
    have h2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have h4 : 0 < α ^ 4 := by positivity
    have h6 : 0 < α ^ 6 := by positivity
    dsimp [c]
    positivity
  refine ⟨Real.sqrt (max M 0 / c), fun x hx ↦ ?_⟩
  have hsq : max M 0 / c ≤ ‖x‖ ^ 2 := by
    calc
      max M 0 / c = Real.sqrt (max M 0 / c) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  have hc_le : max M 0 ≤ c * ‖x‖ ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hc_pos).1 hsq
  exact (le_max_left M 0).trans (hc_le.trans (scaledLinearEnergy_lower_bound α x))

/-- Smoothness (`C^∞`) of `Papers.arxiv_2104_04376.scaledLinearEnergy α`. -/
theorem contDiff_scaledLinearEnergy {n : WithTop ℕ∞} (α : ℝ) :
    ContDiff ℝ n (scaledLinearEnergy α) := by
  have hfn : scaledLinearEnergy α =
      linearEnergy ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α) := by
    funext x
    rw [Function.comp_apply, scaledLinearEnergy_eq_linearEnergy_comp, Matrix.toEuclideanCLM_apply]
  rw [hfn]
  exact contDiff_linearEnergy.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α)).contDiff

/-- Exact Fréchet derivative of `Papers.arxiv_2104_04376.scaledLinearEnergy α` at `x`. -/
theorem hasFDerivAt_scaledLinearEnergy (α : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (scaledLinearEnergy α)
      ((innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α) x)).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α))) x := by
  have hfn : scaledLinearEnergy α =
      linearEnergy ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α) := by
    funext y
    rw [Function.comp_apply, scaledLinearEnergy_eq_linearEnergy_comp, Matrix.toEuclideanCLM_apply]
  rw [hfn]
  exact (hasFDerivAt_linearEnergy (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α) x)).comp x
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α)).hasFDerivAt

private lemma fderiv_scaledLinearEnergy_linearMoogMatrix (ω₀ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (fderiv ℝ (scaledLinearEnergy α) x)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) x) =
      ((linearScaleMatrix α).toEuclideanLin x).ofLp ⬝ᵥ
        (scaledLinearMoogSymmMatrix ω₀ α) *ᵥ ((linearScaleMatrix α).toEuclideanLin x).ofLp := by
  rw [(hasFDerivAt_scaledLinearEnergy α x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hDA : Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) x) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ α)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α) x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      linearScaleMatrix_mul_linearMoogMatrix]
  rw [hDA, Matrix.inner_toEuclideanCLM, scaledLinearMoogSymmMatrix_def, dotProduct_symmPart_mulVec,
    Matrix.toEuclideanCLM_apply]

/-- **Scaled state trajectory equation**: if `x` satisfies `\dot{x} = A x` at `t`, then the
scaled state `w(s) = D.toEuclideanLin (x s)` satisfies `\dot{w} = B w` at `t`. -/
theorem hasDerivAt_linearScaleMatrix_comp {ω₀ α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hx : HasDerivAt x (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) (x t)) t) :
    HasDerivAt (fun s ↦ (linearScaleMatrix α).toEuclideanLin (x s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ α)
        ((linearScaleMatrix α).toEuclideanLin (x t))) t := by
  have hDx : HasDerivAt (fun s ↦ (linearScaleMatrix α).toEuclideanLin (x s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) (x t))) t := by
    simpa [Function.comp_def, Matrix.toEuclideanCLM_apply] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearScaleMatrix α)).hasFDerivAt.comp_hasDerivAt t hx
  refine hDx.congr_deriv ?_
  rw [← mul_apply_eq_comp, ← map_mul, linearScaleMatrix_mul_linearMoogMatrix, map_mul,
    mul_apply_eq_comp]
  simp only [Matrix.toEuclideanCLM_apply]

/-- **Scaled energy dissipation identity**: along any curve `x` with derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) (x t)` at `t`, the time derivative of
`scaledLinearEnergy α (x s)` at `t` equals
`w.ofLp ⬝ᵥ scaledLinearMoogSymmMatrix ω₀ α *ᵥ w.ofLp` where `w = D.toEuclideanLin (x t)`. -/
theorem hasDerivAt_scaledLinearEnergy_comp {ω₀ α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    {t : ℝ} (hx : HasDerivAt x
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) (x t)) t) :
    HasDerivAt (fun s ↦ scaledLinearEnergy α (x s))
      (((linearScaleMatrix α).toEuclideanLin (x t)).ofLp ⬝ᵥ
        (scaledLinearMoogSymmMatrix ω₀ α) *ᵥ
        ((linearScaleMatrix α).toEuclideanLin (x t)).ofLp) t := by
  have hsq : HasDerivAt (fun s ↦ scaledLinearEnergy α (x s))
      ((1 / 2 : ℝ) * (2 * ⟪(linearScaleMatrix α).toEuclideanLin (x t),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ α)
          ((linearScaleMatrix α).toEuclideanLin (x t))⟫_ℝ)) t := by
    simpa only [scaledLinearEnergy_def] using
      (hasDerivAt_linearScaleMatrix_comp hx).norm_sq.const_mul (1 / 2 : ℝ)
  refine hsq.congr_deriv ?_
  rw [show (1 / 2 : ℝ) * (2 * ⟪(linearScaleMatrix α).toEuclideanLin (x t),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ α)
        ((linearScaleMatrix α).toEuclideanLin (x t))⟫_ℝ) =
      ⟪(linearScaleMatrix α).toEuclideanLin (x t),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ α)
          ((linearScaleMatrix α).toEuclideanLin (x t))⟫_ℝ by ring,
    Matrix.inner_toEuclideanCLM, scaledLinearMoogSymmMatrix_def, dotProduct_symmPart_mulVec]

private lemma toEuclideanLin_linearScaleMatrix_bijective {α : ℝ} (hα : α ≠ 0) :
    Function.Bijective (linearScaleMatrix α).toEuclideanLin := by
  have hdet : (linearScaleMatrix α).det ≠ 0 := by
    rw [det_linearScaleMatrix]
    exact pow_ne_zero 6 hα
  let e := (linearScaleMatrix α).toEuclideanCLE hdet
  refine ⟨fun x y h ↦ e.injective ?_, fun y ↦ ⟨e.symm y, ?_⟩⟩
  · simpa [e] using h
  · simpa [e] using e.apply_symm_apply y

/-- Sharp `(C3)'` characterization for `Papers.arxiv_2104_04376.scaledLinearEnergy`: for
`ω₀ > 0` and `0 < r`,
`IsLyapunovC3Prime (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)))
  (scaledLinearEnergy (moogAlpha r)) ↔ r < 1`. -/
theorem scaledLinearEnergy_isLyapunovC3Prime_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 < r) :
    IsLyapunovC3Prime (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)))
      (scaledLinearEnergy (moogAlpha r)) ↔ r < 1 := by
  have hα : moogAlpha r ≠ 0 := (moogAlpha_pos hr).ne'
  have hbij := toEuclideanLin_linearScaleMatrix_bijective hα
  rw [isLyapunovC3Prime_iff, ← posDef_neg_scaledLinearMoogSymmMatrix_iff hω hr,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨(isHermitian_scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v hv ↦ ?_⟩,
    fun ⟨_, hpos⟩ x hx ↦ ?_⟩
  · obtain ⟨x, hx_eq⟩ := hbij.surjective (WithLp.toLp 2 v)
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, map_zero] at hx_eq
      exact hv (congrArg WithLp.ofLp hx_eq.symm)
    have hlt := h x hx_ne
    rw [fderiv_scaledLinearEnergy_linearMoogMatrix, hx_eq] at hlt
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hlt
  · have hw0 : ((linearScaleMatrix (moogAlpha r)).toEuclideanLin x).ofLp ≠ 0 := by
      intro hw
      have h0 : (linearScaleMatrix (moogAlpha r)).toEuclideanLin x = 0 :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).injective hw
      exact hx (hbij.injective (by simpa using h0))
    have hlt := hpos hw0
    rw [fderiv_scaledLinearEnergy_linearMoogMatrix]
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hlt

/-- Sharp `(C3)` characterization for `Papers.arxiv_2104_04376.scaledLinearEnergy`: for
`ω₀ > 0` and `0 < r`,
`IsLyapunovC3 (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)))
  (scaledLinearEnergy (moogAlpha r)) ↔ r ≤ 1`. -/
theorem scaledLinearEnergy_isLyapunovC3_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 < r) :
    IsLyapunovC3 (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)))
      (scaledLinearEnergy (moogAlpha r)) ↔ r ≤ 1 := by
  have hα : moogAlpha r ≠ 0 := (moogAlpha_pos hr).ne'
  have hbij := toEuclideanLin_linearScaleMatrix_bijective hα
  rw [isLyapunovC3_iff, ← posSemidef_neg_scaledLinearMoogSymmMatrix_iff hω hr,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨(isHermitian_scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v ↦ ?_⟩,
    fun ⟨_, hnn⟩ x _ ↦ ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨x, hx_eq⟩ := hbij.surjective (WithLp.toLp 2 v)
      have hx_ne : x ≠ 0 := by
        intro hx0
        rw [hx0, map_zero] at hx_eq
        exact hv (congrArg WithLp.ofLp hx_eq.symm)
      have hle := h x hx_ne
      rw [fderiv_scaledLinearEnergy_linearMoogMatrix, hx_eq] at hle
      simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hle
  · have hle := hnn ((linearScaleMatrix (moogAlpha r)).toEuclideanLin x).ofLp
    rw [fderiv_scaledLinearEnergy_linearMoogMatrix]
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hle

private lemma fderiv_linearEnergy_scaledLinearMoogMatrix (ω₀ α : ℝ)
    (w : EuclideanSpace ℝ (Fin 4)) :
    (fderiv ℝ linearEnergy w)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ α) w) =
      w.ofLp ⬝ᵥ (scaledLinearMoogSymmMatrix ω₀ α) *ᵥ w.ofLp := by
  rw [(hasFDerivAt_linearEnergy w).fderiv, innerSL_apply_apply, Matrix.inner_toEuclideanCLM,
    scaledLinearMoogSymmMatrix_def, dotProduct_symmPart_mulVec]

/-- Sharp `(C3)'` characterization in the scaled `w`-coordinates (`\dot{w} = B w`) for
`Papers.arxiv_2104_04376.linearEnergy`: for `ω₀ > 0` and `0 < r`,
`IsLyapunovC3Prime (Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ (moogAlpha r)))
  linearEnergy ↔ r < 1`. -/
theorem scaledLinearMoogMatrix_isLyapunovC3Prime_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 < r) :
    IsLyapunovC3Prime (Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ (moogAlpha r)))
      linearEnergy ↔ r < 1 := by
  rw [isLyapunovC3Prime_iff, ← posDef_neg_scaledLinearMoogSymmMatrix_iff hω hr,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨(isHermitian_scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v hv ↦ ?_⟩,
    fun ⟨_, hpos⟩ w hw ↦ ?_⟩
  · have hw0 : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦
      hv (congrArg WithLp.ofLp h0)
    have hlt := h (WithLp.toLp 2 v) hw0
    rw [fderiv_linearEnergy_scaledLinearMoogMatrix] at hlt
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hlt
  · have hv0 : w.ofLp ≠ 0 := fun h0 ↦ hw ((WithLp.equiv 2 (Fin 4 → ℝ)).injective h0)
    have hlt := hpos hv0
    rw [fderiv_linearEnergy_scaledLinearMoogMatrix]
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hlt

/-- Sharp `(C3)` characterization in the scaled `w`-coordinates (`\dot{w} = B w`) for
`Papers.arxiv_2104_04376.linearEnergy`: for `ω₀ > 0` and `0 < r`,
`IsLyapunovC3 (Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ (moogAlpha r)))
  linearEnergy ↔ r ≤ 1`. -/
theorem scaledLinearMoogMatrix_isLyapunovC3_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr : 0 < r) :
    IsLyapunovC3 (Matrix.toEuclideanCLM (𝕜 := ℝ) (scaledLinearMoogMatrix ω₀ (moogAlpha r)))
      linearEnergy ↔ r ≤ 1 := by
  rw [isLyapunovC3_iff, ← posSemidef_neg_scaledLinearMoogSymmMatrix_iff hω hr,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨(isHermitian_scaledLinearMoogSymmMatrix ω₀ (moogAlpha r)).neg, fun v ↦ ?_⟩,
    fun ⟨_, hnn⟩ w _ ↦ ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · have hw0 : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦
        hv (congrArg WithLp.ofLp h0)
      have hle := h (WithLp.toLp 2 v) hw0
      rw [fderiv_linearEnergy_scaledLinearMoogMatrix] at hle
      simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hle
  · have hle := hnn w.ofLp
    rw [fderiv_linearEnergy_scaledLinearMoogMatrix]
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hle

/-- Monotonicity of `Papers.arxiv_2104_04376.scaledLinearEnergy`: for `ω₀ > 0` and
`0 < r ≤ 1`, the scaled quadratic energy is antitone on `ℝ` along every global solution of
`x' = Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) x`. -/
theorem antitone_scaledLinearEnergy_comp {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t, HasDerivAt x
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x t)) t) :
    Antitone (fun t ↦ scaledLinearEnergy (moogAlpha r) (x t)) := by
  have hpsd := (posSemidef_neg_scaledLinearMoogSymmMatrix_iff hω hr0).2 hr1
  refine antitone_of_hasDerivAt_nonpos (fun t ↦ hasDerivAt_scaledLinearEnergy_comp (hx t))
    fun t ↦ ?_
  have hnn := hpsd.dotProduct_mulVec_nonneg
    ((linearScaleMatrix (moogAlpha r)).toEuclideanLin (x t)).ofLp
  simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hnn

/-- **Uniform norm boundedness across the entire stable range `0 ≤ r ≤ 1`**: for `ω₀ > 0` and
`0 ≤ r ≤ 1`, every global solution of
`x' = Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) x` satisfies
`‖x t‖ ≤ C * ‖x 0‖` for all `t ≥ 0` and some constant `C ≥ 0`. -/
theorem norm_linearSolution_bounded_of_le_one {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ t, HasDerivAt x
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x t)) t) :
    ∃ C ≥ 0, ∀ t ≥ 0, ‖x t‖ ≤ C * ‖x 0‖ := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · obtain ⟨K, β, hK, hβ, hdecay⟩ :=
      exists_exp_decay_linearMoogVCF hω le_rfl (by norm_num : (0 : ℝ) < 1)
    refine ⟨K, hK.le, fun t ht ↦ ?_⟩
    have hexp : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc
      ‖x t‖ ≤ K * Real.exp (-β * t) * ‖x 0‖ := hdecay t ht x hx
      _ ≤ K * 1 * ‖x 0‖ := by gcongr
      _ = K * ‖x 0‖ := by ring
  · set α : ℝ := moogAlpha r
    have hα : α ≠ 0 := (moogAlpha_pos hr_pos).ne'
    let c₁ : ℝ := (1 / 2 : ℝ) * min 1 (min (α ^ 2) (min (α ^ 4) (α ^ 6)))
    let c₂ : ℝ := (1 / 2 : ℝ) * max 1 (max (α ^ 2) (max (α ^ 4) (α ^ 6)))
    have hc₁ : 0 < c₁ := by
      have h2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      have h4 : 0 < α ^ 4 := by positivity
      have h6 : 0 < α ^ 6 := by positivity
      dsimp [c₁]; positivity
    have hc₂ : 0 < c₂ := by
      have h1 : (1 : ℝ) ≤ max 1 (max (α ^ 2) (max (α ^ 4) (α ^ 6))) := le_max_left _ _
      dsimp [c₂]; linarith
    have hant := antitone_scaledLinearEnergy_comp hω hr_pos hr1 hx
    refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq : c₁ * ‖x t‖ ^ 2 ≤ c₂ * ‖x 0‖ ^ 2 :=
      (scaledLinearEnergy_lower_bound α (x t)).trans
        ((hant ht).trans (scaledLinearEnergy_upper_bound α (x 0)))
    have hdiv : ‖x t‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
    calc
      ‖x t‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0‖ ^ 2 := hdiv
      _ = (Real.sqrt (c₂ / c₁) * ‖x 0‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le]

/-- **Lyapunov stability of the linearised Moog VCF over the full parameter range `0 ≤ r ≤ 1`**:
established via `Papers.arxiv_2104_04376.linearEnergy` at `r = 0` and
`Papers.arxiv_2104_04376.scaledLinearEnergy` for `0 < r ≤ 1`. -/
theorem lyapunovStable_linearMoogVCF_of_le_one {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x t)) t) →
        ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact lyapunovStable_of_isLyapunov (contDiff_linearEnergy (n := 1)).continuous
      ((contDiff_linearEnergy (n := 1)).differentiable one_ne_zero)
      linearEnergy_isLyapunovC1 linearEnergy_isLyapunovC2 (map_zero _)
      ((linearEnergy_isLyapunovC3_iff hω le_rfl).2 (by norm_num))
  · have hα : moogAlpha r ≠ 0 := (moogAlpha_pos hr_pos).ne'
    exact lyapunovStable_of_isLyapunov
      (contDiff_scaledLinearEnergy (n := 1) (moogAlpha r)).continuous
      ((contDiff_scaledLinearEnergy (n := 1) (moogAlpha r)).differentiable one_ne_zero)
      (scaledLinearEnergy_isLyapunovC1 _) (scaledLinearEnergy_isLyapunovC2 hα) (map_zero _)
      ((scaledLinearEnergy_isLyapunovC3_iff hω hr_pos).2 hr1)

/-- **Canonical Lyapunov stability (`ODE.IsLyapunovStable`) of the linearised Moog VCF over the
full parameter range `0 ≤ r ≤ 1`**: established via `Papers.arxiv_2104_04376.linearEnergy` at
`r = 0` and `Papers.arxiv_2104_04376.scaledLinearEnergy` for `0 < r ≤ 1`. -/
theorem isLyapunovStable_linearMoogVCF_of_le_one {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ODE.IsLyapunovStable
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r))) 0 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact isLyapunovStable_of_isLyapunov (contDiff_linearEnergy (n := 1)).continuous
      ((contDiff_linearEnergy (n := 1)).differentiable one_ne_zero)
      linearEnergy_isLyapunovC1 linearEnergy_isLyapunovC2 (map_zero _)
      ((linearEnergy_isLyapunovC3_iff hω le_rfl).2 (by norm_num))
  · have hα : moogAlpha r ≠ 0 := (moogAlpha_pos hr_pos).ne'
    exact isLyapunovStable_of_isLyapunov
      (contDiff_scaledLinearEnergy (n := 1) (moogAlpha r)).continuous
      ((contDiff_scaledLinearEnergy (n := 1) (moogAlpha r)).differentiable one_ne_zero)
      (scaledLinearEnergy_isLyapunovC1 _) (scaledLinearEnergy_isLyapunovC2 hα) (map_zero _)
      ((scaledLinearEnergy_isLyapunovC3_iff hω hr_pos).2 hr1)

/-- **Global asymptotic stability of the linearised Moog VCF over `0 ≤ r < 1`** via
`(C1)`, `(C2)`, `(C3)'`, and `(C4)`. -/
theorem globallyAsymptoticallyStable_linearMoogVCF_of_lt_one {ω₀ r : ℝ} (hω : 0 < ω₀)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x t)) t) →
        ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x t)) t) →
        Tendsto x atTop (𝓝 0)) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact globallyAsymptoticallyStable_of_isLyapunovC3Prime
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha 0))).continuous
      (contDiff_linearEnergy (n := 1)) linearEnergy_isLyapunovC1 linearEnergy_isLyapunovC2
      (map_zero _) ((linearEnergy_isLyapunovC3Prime_iff hω le_rfl).2 (by norm_num))
      linearEnergy_isLyapunovC4
  · have hα : moogAlpha r ≠ 0 := (moogAlpha_pos hr_pos).ne'
    exact globallyAsymptoticallyStable_of_isLyapunovC3Prime
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r))).continuous
      (contDiff_scaledLinearEnergy (n := 1) (moogAlpha r))
      (scaledLinearEnergy_isLyapunovC1 _) (scaledLinearEnergy_isLyapunovC2 hα) (map_zero _)
      ((scaledLinearEnergy_isLyapunovC3Prime_iff hω hr_pos).2 hr1)
      (scaledLinearEnergy_isLyapunovC4 hα)

/-- **Canonical global asymptotic stability (`ODE.IsGloballyAsymptoticallyStableIn`) of the
linearised Moog VCF over `0 ≤ r < 1`** via `(C1)`, `(C2)`, `(C3)'`, and `(C4)`. -/
theorem isGloballyAsymptoticallyStableIn_linearMoogVCF_of_lt_one {ω₀ r : ℝ} (hω : 0 < ω₀)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ODE.IsGloballyAsymptoticallyStableIn
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r))) Set.univ 0 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3Prime
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (linearMoogMatrix ω₀ (moogAlpha 0))).lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (contDiff_linearEnergy (n := 1)) linearEnergy_isLyapunovC1 linearEnergy_isLyapunovC2
      (map_zero _) ((linearEnergy_isLyapunovC3Prime_iff hω le_rfl).2 (by norm_num))
      linearEnergy_isLyapunovC4
  · have hα : moogAlpha r ≠ 0 := (moogAlpha_pos hr_pos).ne'
    exact isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3Prime
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (linearMoogMatrix ω₀ (moogAlpha r))).lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (contDiff_scaledLinearEnergy (n := 1) (moogAlpha r))
      (scaledLinearEnergy_isLyapunovC1 _) (scaledLinearEnergy_isLyapunovC2 hα) (map_zero _)
      ((scaledLinearEnergy_isLyapunovC3Prime_iff hω hr_pos).2 hr1)
      (scaledLinearEnergy_isLyapunovC4 hα)

private noncomputable def oscillatoryModeAtOne (ω₀ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![Real.cos (ω₀ * t),
      (1 / Real.sqrt 2) * Real.cos (ω₀ * t - Real.pi / 4),
      (1 / 2) * Real.sin (ω₀ * t),
      (1 / (2 * Real.sqrt 2)) * Real.sin (ω₀ * t - Real.pi / 4)]

private lemma hasDerivAt_oscillatoryModeAtOne (ω₀ t : ℝ) :
    HasDerivAt (oscillatoryModeAtOne ω₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (linearMoogMatrix ω₀ (moogAlpha 1)) (oscillatoryModeAtOne ω₀ t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω₀ * s) ω₀ t := by
    simpa using (hasDerivAt_id t).const_mul ω₀
  have hlin_shift : HasDerivAt (fun s : ℝ ↦ ω₀ * s - Real.pi / 4) ω₀ t :=
    hlin.sub_const (Real.pi / 4)
  have hd0 : HasDerivAt (fun s : ℝ ↦ Real.cos (ω₀ * s)) (-Real.sin (ω₀ * t) * ω₀) t :=
    (Real.hasDerivAt_cos (ω₀ * t)).comp t hlin
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / Real.sqrt 2) * Real.cos (ω₀ * s - Real.pi / 4))
      ((1 / Real.sqrt 2) * (-Real.sin (ω₀ * t - Real.pi / 4) * ω₀)) t :=
    ((Real.hasDerivAt_cos (ω₀ * t - Real.pi / 4)).comp t hlin_shift).const_mul (1 / Real.sqrt 2)
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin (ω₀ * s))
      ((1 / 2 : ℝ) * (Real.cos (ω₀ * t) * ω₀)) t :=
    ((Real.hasDerivAt_sin (ω₀ * t)).comp t hlin).const_mul (1 / 2 : ℝ)
  have hd3 : HasDerivAt (fun s : ℝ ↦ (1 / (2 * Real.sqrt 2)) * Real.sin (ω₀ * s - Real.pi / 4))
      ((1 / (2 * Real.sqrt 2)) * (Real.cos (ω₀ * t - Real.pi / 4) * ω₀)) t :=
    ((Real.hasDerivAt_sin (ω₀ * t - Real.pi / 4)).comp t hlin_shift).const_mul
      (1 / (2 * Real.sqrt 2))
  let f : Fin 4 → ℝ → ℝ := fun i s ↦
    match i with
    | 0 => Real.cos (ω₀ * s)
    | 1 => (1 / Real.sqrt 2) * Real.cos (ω₀ * s - Real.pi / 4)
    | 2 => (1 / 2) * Real.sin (ω₀ * s)
    | 3 => (1 / (2 * Real.sqrt 2)) * Real.sin (ω₀ * s - Real.pi / 4)
  let f' : Fin 4 → ℝ := fun i ↦
    match i with
    | 0 => -Real.sin (ω₀ * t) * ω₀
    | 1 => (1 / Real.sqrt 2) * (-Real.sin (ω₀ * t - Real.pi / 4) * ω₀)
    | 2 => (1 / 2 : ℝ) * (Real.cos (ω₀ * t) * ω₀)
    | 3 => (1 / (2 * Real.sqrt 2)) * (Real.cos (ω₀ * t - Real.pi / 4) * ω₀)
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin 4, f i s • EuclideanSpace.single i (1 : ℝ))
      (∑ i : Fin 4, f' i • EuclideanSpace.single i (1 : ℝ)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    fin_cases i
    · exact hd0.smul_const _
    · exact hd1.smul_const _
    · exact hd2.smul_const _
    · exact hd3.smul_const _
  have hfun_eq :
      (fun s : ℝ ↦ ∑ i : Fin 4, f i s • EuclideanSpace.single i (1 : ℝ)) =
        oscillatoryModeAtOne ω₀ := by
    ext s j
    fin_cases j <;> simp [f, oscillatoryModeAtOne, Fin.sum_univ_four]
  rw [hfun_eq] at hsum
  refine hsum.congr_deriv ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcos_sub : Real.cos (ω₀ * t - Real.pi / 4) =
      (Real.cos (ω₀ * t) + Real.sin (ω₀ * t)) / Real.sqrt 2 := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp
    rw [hsq2]
  have hsin_sub : Real.sin (ω₀ * t - Real.pi / 4) =
      (Real.sin (ω₀ * t) - Real.cos (ω₀ * t)) / Real.sqrt 2 := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    field_simp
    rw [hsq2]
  ext j
  fin_cases j
  · simp [Fin.sum_univ_four, f', Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      oscillatoryModeAtOne, hsin_sub]
    field_simp
    rw [hsq2]
    ring
  · simp [Fin.sum_univ_four, f', Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      oscillatoryModeAtOne, hsin_sub, hcos_sub]
    field_simp
    rw [hsq2]
    ring
  · simp [Fin.sum_univ_four, f', Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      oscillatoryModeAtOne, hcos_sub]
    field_simp
    rw [hsq2]
    ring
  · simp [Fin.sum_univ_four, f', Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      oscillatoryModeAtOne, hcos_sub, hsin_sub]
    field_simp
    rw [hsq2]
    ring

/-- **Non-convergence of oscillatory modes at the resonant threshold `r = 1`**: for any `ω₀ : ℝ`,
there exists a global solution of
`x' = Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha 1)) x` that does not converge
to `0` as `t → ∞`, explicitly witnessed by the undamped oscillatory mode
`t ↦ (cos(ω₀ t), (1/√2) cos(ω₀ t - π/4), (1/2) sin(ω₀ t), (1/(2√2)) sin(ω₀ t - π/4))`. -/
theorem not_tendsto_zero_linearMoogVCF_at_one (ω₀ : ℝ) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t, HasDerivAt x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha 1)) (x t)) t) ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  refine ⟨oscillatoryModeAtOne ω₀, hasDerivAt_oscillatoryModeAtOne ω₀, fun htend ↦ ?_⟩
  have hcoord : Tendsto (fun t : ℝ ↦ oscillatoryModeAtOne ω₀ t 0) atTop (𝓝 0) := by
    have hinner : Tendsto (fun t : ℝ ↦ ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        oscillatoryModeAtOne ω₀ t⟫_ℝ) atTop (𝓝 ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), 0⟫_ℝ) :=
      Filter.Tendsto.inner tendsto_const_nhds htend
    simpa [EuclideanSpace.inner_single_left] using hinner
  have hev : ∀ᶠ t : ℝ in atTop, oscillatoryModeAtOne ω₀ t 0 < 1 / 2 :=
    hcoord.eventually (gt_mem_nhds (by norm_num))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  by_cases hω : ω₀ = 0
  · have hlt := hN (max N 0) (le_max_left _ _)
    simp [oscillatoryModeAtOne, hω] at hlt
    norm_num at hlt
  · have habs_pos : 0 < |ω₀| := abs_pos.2 hω
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    obtain ⟨k, hk⟩ := exists_nat_ge (max N 0 * |ω₀| / (2 * Real.pi))
    let t : ℝ := 2 * Real.pi * (k : ℝ) / |ω₀|
    have ht_ge : N ≤ t := by
      have h1 : max N 0 * |ω₀| ≤ 2 * Real.pi * (k : ℝ) := by
        linarith [(div_le_iff₀ h2pi_pos).1 hk]
      have h2 : max N 0 ≤ t := (le_div_iff₀ habs_pos).2 h1
      exact (le_max_left N 0).trans h2
    have hlt := hN t ht_ge
    have hcos1 : Real.cos (ω₀ * t) = 1 := by
      rw [Real.cos_eq_one_iff]
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · refine ⟨-(k : ℤ), ?_⟩
        have habs : |ω₀| = -ω₀ := abs_of_neg hneg
        dsimp [t]
        rw [habs]
        push_cast
        field_simp [hω]
      · refine ⟨(k : ℤ), ?_⟩
        have habs : |ω₀| = ω₀ := abs_of_pos hpos
        dsimp [t]
        rw [habs]
        push_cast
        field_simp [hω]
    simp only [oscillatoryModeAtOne, WithLp.ofLp_toLp, Matrix.cons_val_zero, hcos1] at hlt
    norm_num at hlt

end ScaledLinearSystem

end Papers.arxiv_2104_04376
