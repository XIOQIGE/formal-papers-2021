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

public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2104_04376.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Linearised Moog VCF: Matrix `A`, Spectrum, and Hurwitz Stability (`arXiv:2104.04376v1`)

This module formalizes the first part of Section 2 (lines 94–115: linearised system matrix,
characteristic polynomial, eigenvalues, Hurwitz stability, and exponential decay) of Stefan Bilbao,
*Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter* (`arXiv:2104.04376v1`),
analyzing the linearisation of `Papers.arxiv_2104_04376.moogVCF` at the origin
`0 : EuclideanSpace ℝ (Fin 4)`.

## Main declarations

- `Papers.arxiv_2104_04376.linearMoogMatrix`: the $4 \times 4$ linearised system matrix
  $\mathbf{A}$, with Fréchet-derivative theorems
  `Papers.arxiv_2104_04376.hasFDerivAt_moogVCFOfAlpha_zero`,
  `Papers.arxiv_2104_04376.hasFDerivAt_moogVCF_zero`,
  `Papers.arxiv_2104_04376.fderiv_moogVCFOfAlpha_zero`, and
  `Papers.arxiv_2104_04376.fderiv_moogVCF_zero`.
- `Papers.arxiv_2104_04376.charpoly_linearMoogMatrix`,
  `Papers.arxiv_2104_04376.linearMoogEigenvalue`,
  `Papers.arxiv_2104_04376.aeval_charpoly_linearMoogMatrix_eq_zero_iff`,
  `Papers.arxiv_2104_04376.re_linearMoogEigenvalue_le_zero`,
  `Papers.arxiv_2104_04376.max_re_linearMoogEigenvalue_eq`,
  `Papers.arxiv_2104_04376.max_re_linearMoogEigenvalue_le_zero`,
  `Papers.arxiv_2104_04376.max_re_linearMoogEigenvalue_lt_zero_iff`,
  `Papers.arxiv_2104_04376.isHurwitzStable_linearMoogMatrix`, and
  `Papers.arxiv_2104_04376.not_isHurwitzStable_linearMoogMatrix_one`: characteristic polynomial
  $(X + \omega_0)^4 + \omega_0^4 \alpha^4$, exact eigenvalues
  $-\omega_0 + \omega_0 \alpha e^{i(2k+1)\pi/4}$, spectral abscissa formula
  $\max_k \mathrm{Re}(\lambda_k) = \omega_0(r^{1/4} - 1)$, Hurwitz stability for $0 \le r < 1$,
  and non-Hurwitz threshold at $r = 1$.
- `Papers.arxiv_2104_04376.exists_exp_decay_linearMoogMatrix`,
  `Papers.arxiv_2104_04376.tendsto_zero_linearMoogMatrix`,
  `Papers.arxiv_2104_04376.exists_exp_decay_linearMoogVCF`, and
  `Papers.arxiv_2104_04376.tendsto_zero_linearMoogVCF`: uniform exponential decay and asymptotic
  convergence to `0` of linearised solutions for $\omega_0 > 0$ and $0 \le r < 1$.

## Source correspondence

From `arxiv_techreport_vcf.tex` (Section 2, lines 94–115):
- Linearised matrix $\mathbf{A}$ (lines 96–105): `Papers.arxiv_2104_04376.linearMoogMatrix`,
  `Papers.arxiv_2104_04376.hasFDerivAt_moogVCFOfAlpha_zero`,
  `Papers.arxiv_2104_04376.hasFDerivAt_moogVCF_zero`,
  `Papers.arxiv_2104_04376.fderiv_moogVCFOfAlpha_zero`,
  `Papers.arxiv_2104_04376.fderiv_moogVCF_zero`.
- Eigenvalues, Hurwitz stability, and exponential decay (lines 107–115):
  `Papers.arxiv_2104_04376.charpoly_linearMoogMatrix`,
  `Papers.arxiv_2104_04376.linearMoogEigenvalue`,
  `Papers.arxiv_2104_04376.aeval_charpoly_linearMoogMatrix_eq_zero_iff`,
  `Papers.arxiv_2104_04376.re_linearMoogEigenvalue_le_zero`,
  `Papers.arxiv_2104_04376.max_re_linearMoogEigenvalue_eq`,
  `Papers.arxiv_2104_04376.max_re_linearMoogEigenvalue_le_zero`,
  `Papers.arxiv_2104_04376.max_re_linearMoogEigenvalue_lt_zero_iff`,
  `Papers.arxiv_2104_04376.isHurwitzStable_linearMoogMatrix_iff`,
  `Papers.arxiv_2104_04376.isHurwitzStable_linearMoogMatrix`,
  `Papers.arxiv_2104_04376.not_isHurwitzStable_linearMoogMatrix_one`,
  `Papers.arxiv_2104_04376.exists_exp_decay_linearMoogVCF`.

## Formalization notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2104_04376

open Filter Matrix Metric Polynomial Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Linearised Matrix `A` and Fréchet Derivative at `0` -/

section LinearizedMatrix

/-- The $4 \times 4$ linearised Moog VCF system matrix $\mathbf{A}$ parametrized by cutoff
frequency `ω₀` and resonance scaling `α`. -/
noncomputable def linearMoogMatrix (ω₀ α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then -ω₀ else if j = 3 then -ω₀ * α ^ 4 else 0
    else if i = 1 then if j = 0 then ω₀ else if j = 1 then -ω₀ else 0
    else if i = 2 then if j = 1 then ω₀ else if j = 2 then -ω₀ else 0
    else if j = 2 then ω₀ else if j = 3 then -ω₀ else 0

/-- Definitional equation for `Papers.arxiv_2104_04376.linearMoogMatrix`. -/
theorem linearMoogMatrix_def (ω₀ α : ℝ) :
    linearMoogMatrix ω₀ α =
      Matrix.of fun i j ↦
        if i = 0 then if j = 0 then -ω₀ else if j = 3 then -ω₀ * α ^ 4 else 0
        else if i = 1 then if j = 0 then ω₀ else if j = 1 then -ω₀ else 0
        else if i = 2 then if j = 1 then ω₀ else if j = 2 then -ω₀ else 0
        else if j = 2 then ω₀ else if j = 3 then -ω₀ else 0 := by rfl

@[simp, grind =]
theorem linearMoogMatrix_apply (ω₀ α : ℝ) (i j : Fin 4) :
    linearMoogMatrix ω₀ α i j =
      if i = 0 then if j = 0 then -ω₀ else if j = 3 then -ω₀ * α ^ 4 else 0
      else if i = 1 then if j = 0 then ω₀ else if j = 1 then -ω₀ else 0
      else if i = 2 then if j = 1 then ω₀ else if j = 2 then -ω₀ else 0
      else if j = 2 then ω₀ else if j = 3 then -ω₀ else 0 := by rfl

@[simp, grind =]
theorem linearMoogMatrix_mulVec_zero (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (linearMoogMatrix ω₀ α *ᵥ v) 0 = ω₀ * (-v 0 - α ^ 4 * v 3) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, linearMoogMatrix_apply]; norm_num; ring

@[simp, grind =]
theorem linearMoogMatrix_mulVec_one (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (linearMoogMatrix ω₀ α *ᵥ v) 1 = ω₀ * (-v 1 + v 0) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, linearMoogMatrix_apply]; norm_num; ring

@[simp, grind =]
theorem linearMoogMatrix_mulVec_two (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (linearMoogMatrix ω₀ α *ᵥ v) 2 = ω₀ * (-v 2 + v 1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, linearMoogMatrix_apply]; norm_num; ring

@[simp, grind =]
theorem linearMoogMatrix_mulVec_three (ω₀ α : ℝ) (v : Fin 4 → ℝ) :
    (linearMoogMatrix ω₀ α *ᵥ v) 3 = ω₀ * (-v 3 + v 2) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, linearMoogMatrix_apply]; norm_num; ring

private def coordCLM (j : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ where
  toFun v := v j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ j

private lemma coordCLM_apply (j : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) :
    coordCLM j v = v j := rfl

private lemma hasFDerivAt_tanh_coord (c : ℝ) (j : Fin 4) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.tanh (c * x j))
      (c • coordCLM j) 0 := by
  have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ c * x j)
      (c • coordCLM j) 0 := (coordCLM j).hasFDerivAt.const_mul c
  have ht : HasDerivAt Real.tanh 1 (c * (0 : EuclideanSpace ℝ (Fin 4)) j) := by
    simpa using Real.hasDerivAt_tanh 0
  refine (ht.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 4)) hc).congr_fderiv ?_
  ext v
  simp

private lemma hasFDerivAt_tanh_one_coord (j : Fin 4) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.tanh (x j)) (coordCLM j) 0 := by
  simpa using hasFDerivAt_tanh_coord 1 j

/-- **Linearisation of `Papers.arxiv_2104_04376.moogVCFOfAlpha` at the origin**: the Fréchet
derivative of `moogVCFOfAlpha ω₀ α` at `0` is
`Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α)`. -/
theorem hasFDerivAt_moogVCFOfAlpha_zero (ω₀ α : ℝ) :
    HasFDerivAt (moogVCFOfAlpha ω₀ α)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α)) 0 := by
  have hfn : moogVCFOfAlpha ω₀ α =
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap ∘
        fun x : EuclideanSpace ℝ (Fin 4) ↦
          ![ω₀ * (-Real.tanh (x 0) - Real.tanh (α ^ 4 * x 3)),
            ω₀ * (-Real.tanh (x 1) + Real.tanh (x 0)),
            ω₀ * (-Real.tanh (x 2) + Real.tanh (x 1)),
            ω₀ * (-Real.tanh (x 3) + Real.tanh (x 2))] :=
    funext (moogVCFOfAlpha_def ω₀ α)
  rw [hfn]
  have h0 := ((hasFDerivAt_tanh_one_coord 0).neg.sub
    (hasFDerivAt_tanh_coord (α ^ 4) 3)).const_mul ω₀
  have h1 := ((hasFDerivAt_tanh_one_coord 1).neg.add (hasFDerivAt_tanh_one_coord 0)).const_mul ω₀
  have h2 := ((hasFDerivAt_tanh_one_coord 2).neg.add (hasFDerivAt_tanh_one_coord 1)).const_mul ω₀
  have h3 := ((hasFDerivAt_tanh_one_coord 3).neg.add (hasFDerivAt_tanh_one_coord 2)).const_mul ω₀
  have hpi : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        ![ω₀ * (-Real.tanh (x 0) - Real.tanh (α ^ 4 * x 3)),
          ω₀ * (-Real.tanh (x 1) + Real.tanh (x 0)),
          ω₀ * (-Real.tanh (x 2) + Real.tanh (x 1)),
          ω₀ * (-Real.tanh (x 3) + Real.tanh (x 2))])
      (ContinuousLinearMap.pi
        ![ω₀ • (-coordCLM 0 - α ^ 4 • coordCLM 3),
          ω₀ • (-coordCLM 1 + coordCLM 0),
          ω₀ • (-coordCLM 2 + coordCLM 1),
          ω₀ • (-coordCLM 3 + coordCLM 2)]) 0 := by
    refine hasFDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hcomp :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i
  · change ω₀ * (-v 0 - α ^ 4 * v 3) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) v) 0
    simp [Matrix.toEuclideanCLM_apply]
  · change ω₀ * (-v 1 + v 0) = (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) v) 1
    simp [Matrix.toEuclideanCLM_apply]
  · change ω₀ * (-v 2 + v 1) = (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) v) 2
    simp [Matrix.toEuclideanCLM_apply]
  · change ω₀ * (-v 3 + v 2) = (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) v) 3
    simp [Matrix.toEuclideanCLM_apply]

/-- **Linearisation of `Papers.arxiv_2104_04376.moogVCF` at the origin**: the Fréchet
derivative of `moogVCF ω₀ r` at `0` is
`Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r))`. -/
theorem hasFDerivAt_moogVCF_zero (ω₀ r : ℝ) :
    HasFDerivAt (moogVCF ω₀ r)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r))) 0 := by
  simpa only [show moogVCF ω₀ r = moogVCFOfAlpha ω₀ (moogAlpha r) from
    funext (moogVCF_def ω₀ r)] using hasFDerivAt_moogVCFOfAlpha_zero ω₀ (moogAlpha r)

/-- Fréchet derivative of `Papers.arxiv_2104_04376.moogVCFOfAlpha ω₀ α` at the origin `0`. -/
theorem fderiv_moogVCFOfAlpha_zero (ω₀ α : ℝ) :
    fderiv ℝ (moogVCFOfAlpha ω₀ α) 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ α) :=
  (hasFDerivAt_moogVCFOfAlpha_zero ω₀ α).fderiv

/-- Fréchet derivative of `Papers.arxiv_2104_04376.moogVCF ω₀ r` at the origin `0`. -/
theorem fderiv_moogVCF_zero (ω₀ r : ℝ) :
    fderiv ℝ (moogVCF ω₀ r) 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) :=
  (hasFDerivAt_moogVCF_zero ω₀ r).fderiv

end LinearizedMatrix

/-! ### Characteristic Polynomial, Eigenvalues, and Hurwitz Stability -/

section SpectrumAndHurwitz

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
        M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 -
        M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 -
        M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 -
        M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]
  norm_num
  ring

/-- Exact formula for the characteristic polynomial of
`Papers.arxiv_2104_04376.linearMoogMatrix ω₀ α`: `(X + ω₀) ^ 4 + ω₀ ^ 4 * α ^ 4`. -/
theorem charpoly_linearMoogMatrix (ω₀ α : ℝ) :
    (linearMoogMatrix ω₀ α).charpoly =
      (Polynomial.X + Polynomial.C ω₀) ^ 4 + Polynomial.C (ω₀ ^ 4 * α ^ 4) := by
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.charmatrix_apply, linearMoogMatrix_apply]
  norm_num
  ring

/-- The `k`-th eigenvalue ($k \in \{0, 1, 2, 3\}$) of
`Papers.arxiv_2104_04376.linearMoogMatrix ω₀ α`:
$-\omega_0 + \omega_0 \alpha \exp(i(2k+1)\pi/4)$. -/
noncomputable def linearMoogEigenvalue (ω₀ α : ℝ) (k : Fin 4) : ℂ :=
  -ω₀ + ω₀ * α * Complex.exp (Complex.I * ((2 * (k : ℕ) + 1 : ℕ) : ℂ) * Real.pi / 4)

/-- Definitional equation for `Papers.arxiv_2104_04376.linearMoogEigenvalue`. -/
theorem linearMoogEigenvalue_def (ω₀ α : ℝ) (k : Fin 4) :
    linearMoogEigenvalue ω₀ α k =
      -ω₀ + ω₀ * α * Complex.exp (Complex.I * ((2 * (k : ℕ) + 1 : ℕ) : ℂ) * Real.pi / 4) := by rfl

private lemma exp_pi_div_four_mul_I_sq :
    Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  have harg : ((2 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma exp_odd_pi_div_four_eq (k : Fin 4) :
    Complex.exp (Complex.I * ((2 * (k : ℕ) + 1 : ℕ) : ℂ) * Real.pi / 4) =
      Complex.exp (Complex.I * Real.pi / 4) ^ (2 * (k : ℕ) + 1) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Real part of `Papers.arxiv_2104_04376.linearMoogEigenvalue ω₀ α k`:
`-\omega_0 + \omega_0 \alpha \cos((2k + 1)\pi / 4)`. -/
theorem linearMoogEigenvalue_re (ω₀ α : ℝ) (k : Fin 4) :
    (linearMoogEigenvalue ω₀ α k).re =
      -ω₀ + ω₀ * α * Real.cos (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / 4) := by
  rw [linearMoogEigenvalue_def]
  have harg : Complex.I * ((2 * (k : ℕ) + 1 : ℕ) : ℂ) * Real.pi / 4 =
      ((((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]

/-- Imaginary part of `Papers.arxiv_2104_04376.linearMoogEigenvalue ω₀ α k`:
`\omega_0 \alpha \sin((2k + 1)\pi / 4)`. -/
theorem linearMoogEigenvalue_im (ω₀ α : ℝ) (k : Fin 4) :
    (linearMoogEigenvalue ω₀ α k).im =
      ω₀ * α * Real.sin (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / 4) := by
  rw [linearMoogEigenvalue_def]
  have harg : Complex.I * ((2 * (k : ℕ) + 1 : ℕ) : ℂ) * Real.pi / 4 =
      ((((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
  simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, neg_zero]

/-- Complex linear factorization of `(linearMoogMatrix ω₀ α).charpoly` over `ℂ` into the four
eigenvalue factors `X - C (linearMoogEigenvalue ω₀ α k)`. -/
theorem map_charpoly_linearMoogMatrix_eq_prod (ω₀ α : ℝ) :
    (linearMoogMatrix ω₀ α).charpoly.map (algebraMap ℝ ℂ) =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (linearMoogEigenvalue ω₀ α k)) := by
  rw [charpoly_linearMoogMatrix]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Complex.coe_algebraMap, Polynomial.C_mul, Polynomial.C_pow]
  rw [Fin.prod_univ_four]
  let ξ : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  have hξ2 : ξ ^ 2 = Complex.I := exp_pi_div_four_mul_I_sq
  have h0 : linearMoogEigenvalue ω₀ α 0 = -ω₀ + ω₀ * α * ξ := by
    rw [linearMoogEigenvalue_def, exp_odd_pi_div_four_eq]
    simp [ξ]
  have h1 : linearMoogEigenvalue ω₀ α 1 = -ω₀ + ω₀ * α * (Complex.I * ξ) := by
    rw [linearMoogEigenvalue_def, exp_odd_pi_div_four_eq]
    change -↑ω₀ + ↑ω₀ * ↑α * ξ ^ 3 = _
    rw [show ξ ^ 3 = ξ ^ 2 * ξ by ring, hξ2]
  have h2 : linearMoogEigenvalue ω₀ α 2 = -ω₀ - ω₀ * α * ξ := by
    rw [linearMoogEigenvalue_def, exp_odd_pi_div_four_eq]
    change -↑ω₀ + ↑ω₀ * ↑α * ξ ^ 5 = _
    rw [show ξ ^ 5 = (ξ ^ 2) ^ 2 * ξ by ring, hξ2, Complex.I_sq]
    ring
  have h3 : linearMoogEigenvalue ω₀ α 3 = -ω₀ - ω₀ * α * (Complex.I * ξ) := by
    rw [linearMoogEigenvalue_def, exp_odd_pi_div_four_eq]
    change -↑ω₀ + ↑ω₀ * ↑α * ξ ^ 7 = _
    rw [show ξ ^ 7 = (ξ ^ 2) ^ 3 * ξ by ring, hξ2,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  rw [h0, h1, h2, h3]
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_mul]
  let Y : ℂ[X] := Polynomial.X + Polynomial.C (ω₀ : ℂ)
  let c : ℂ[X] := Polynomial.C (ω₀ : ℂ) * Polynomial.C (α : ℂ)
  have hξ_p : Polynomial.C ξ ^ 2 = Polynomial.C Complex.I := by
    rw [← Polynomial.C_pow, hξ2]
  have hI_p : Polynomial.C Complex.I ^ 2 = -1 := by
    rw [← Polynomial.C_pow, Complex.I_sq, Polynomial.C_neg, Polynomial.C_1]
  have hfact :
      (Y - c * Polynomial.C ξ) * (Y - c * (Polynomial.C Complex.I * Polynomial.C ξ)) *
          (Y + c * Polynomial.C ξ) * (Y + c * (Polynomial.C Complex.I * Polynomial.C ξ)) =
        Y ^ 4 + c ^ 4 := by
    calc
      (Y - c * Polynomial.C ξ) * (Y - c * (Polynomial.C Complex.I * Polynomial.C ξ)) *
            (Y + c * Polynomial.C ξ) * (Y + c * (Polynomial.C Complex.I * Polynomial.C ξ)) =
          (Y ^ 2 - c ^ 2 * Polynomial.C ξ ^ 2) *
            (Y ^ 2 - c ^ 2 * (Polynomial.C Complex.I ^ 2 * Polynomial.C ξ ^ 2)) := by ring
      _ = (Y ^ 2 - c ^ 2 * Polynomial.C Complex.I) *
            (Y ^ 2 + c ^ 2 * Polynomial.C Complex.I) := by rw [hξ_p, hI_p]; ring
      _ = Y ^ 4 - c ^ 4 * Polynomial.C Complex.I ^ 2 := by ring
      _ = Y ^ 4 + c ^ 4 := by rw [hI_p]; ring
  calc
    (Polynomial.X + Polynomial.C (ω₀ : ℂ)) ^ 4 +
        Polynomial.map (algebraMap ℝ ℂ) (Polynomial.C ω₀ ^ 4 * Polynomial.C α ^ 4) =
        Y ^ 4 + c ^ 4 := by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Complex.coe_algebraMap]
      dsimp [Y, c]
      ring
    _ = (Y - c * Polynomial.C ξ) * (Y - c * (Polynomial.C Complex.I * Polynomial.C ξ)) *
          (Y + c * Polynomial.C ξ) * (Y + c * (Polynomial.C Complex.I * Polynomial.C ξ)) :=
      hfact.symm
    _ = _ := by
      dsimp [Y, c]
      ring

/-- Characterization of the complex roots of `(linearMoogMatrix ω₀ α).charpoly`:
`Polynomial.aeval z (linearMoogMatrix ω₀ α).charpoly = 0` holds if and only if
`z = linearMoogEigenvalue ω₀ α k` for some `k : Fin 4`. -/
theorem aeval_charpoly_linearMoogMatrix_eq_zero_iff (ω₀ α : ℝ) (z : ℂ) :
    Polynomial.aeval z (linearMoogMatrix ω₀ α).charpoly = 0 ↔
      ∃ k : Fin 4, z = linearMoogEigenvalue ω₀ α k := by
  have haeval : Polynomial.aeval z (linearMoogMatrix ω₀ α).charpoly =
      ((linearMoogMatrix ω₀ α).charpoly.map (algebraMap ℝ ℂ)).eval z := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [haeval, map_charpoly_linearMoogMatrix_eq_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private lemma cos_odd_pi_div_four (k : Fin 4) :
    Real.cos (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / 4) =
      if k = 0 ∨ k = 3 then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2) := by
  fin_cases k
  · simp [Real.cos_pi_div_four]
  · change Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2)
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  · change Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2)
    rw [show 5 * Real.pi / 4 = Real.pi + Real.pi / 4 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four]
    ring
  · change Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2
    rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_four]
    ring

private lemma sin_odd_pi_div_four (k : Fin 4) :
    Real.sin (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / 4) =
      if k = 0 ∨ k = 1 then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2) := by
  fin_cases k
  · simp [Real.sin_pi_div_four]
  · change Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  · change Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2)
    rw [show 5 * Real.pi / 4 = Real.pi + Real.pi / 4 by ring,
      Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_four]
    ring
  · change Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2)
    rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi, Real.sin_pi_div_four]
    ring

private lemma linearMoogEigenvalue_re_eq (ω₀ α : ℝ) (k : Fin 4) :
    (linearMoogEigenvalue ω₀ α k).re =
      if k = 0 ∨ k = 3 then -ω₀ + ω₀ * (α * (Real.sqrt 2 / 2))
      else -ω₀ - ω₀ * (α * (Real.sqrt 2 / 2)) := by
  rw [linearMoogEigenvalue_re, cos_odd_pi_div_four]
  split_ifs <;> ring

private lemma sqrt_two_mul_half_eq_one : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
  rw [show Real.sqrt 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 2 by ring,
    Real.sq_sqrt zero_le_two]
  norm_num

/-- For `ω₀ > 0` and `0 ≤ r ≤ 1`, every complex root `z` of
`(linearMoogMatrix ω₀ (moogAlpha r)).charpoly` satisfies `z.re ≤ 0`. -/
theorem re_linearMoogEigenvalue_le_zero {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {z : ℂ} (hz : Polynomial.aeval z (linearMoogMatrix ω₀ (moogAlpha r)).charpoly = 0) :
    z.re ≤ 0 := by
  obtain ⟨k, rfl⟩ := (aeval_charpoly_linearMoogMatrix_eq_zero_iff ω₀ (moogAlpha r) z).1 hz
  rw [linearMoogEigenvalue_re_eq]
  have hα_nonneg : 0 ≤ moogAlpha r := moogAlpha_nonneg hr0
  have hα_le : moogAlpha r ≤ Real.sqrt 2 := (moogAlpha_le_sqrt_two_iff hr0).2 hr1
  have hprod_nonneg : 0 ≤ moogAlpha r * (Real.sqrt 2 / 2) := by positivity
  have hprod_le_one : moogAlpha r * (Real.sqrt 2 / 2) ≤ 1 := by
    calc
      moogAlpha r * (Real.sqrt 2 / 2) ≤ Real.sqrt 2 * (Real.sqrt 2 / 2) := by gcongr
      _ = 1 := sqrt_two_mul_half_eq_one
  split_ifs <;> nlinarith

/-- Spectral abscissa formula for `Papers.arxiv_2104_04376.linearMoogMatrix`: for `0 ≤ ω₀` and
`0 ≤ r`, the maximum real part of the four eigenvalues equals `ω₀ * (r ^ (1 / 4) - 1)`. -/
theorem max_re_linearMoogEigenvalue_eq {ω₀ r : ℝ} (hω : 0 ≤ ω₀) (hr : 0 ≤ r) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 4 ↦ (linearMoogEigenvalue ω₀ (moogAlpha r) k).re) =
        ω₀ * (r ^ ((1 : ℝ) / 4) - 1) := by
  have hprod : moogAlpha r * (Real.sqrt 2 / 2) = r ^ ((1 : ℝ) / 4) := by
    rw [moogAlpha_def, mul_comm (Real.sqrt 2), mul_assoc, sqrt_two_mul_half_eq_one, mul_one]
  have hk0 : (linearMoogEigenvalue ω₀ (moogAlpha r) 0).re = ω₀ * (r ^ ((1 : ℝ) / 4) - 1) := by
    rw [linearMoogEigenvalue_re_eq, hprod]
    simp only [true_or, ↓reduceIte]
    ring
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [linearMoogEigenvalue_re_eq, hprod]
    have hrpow : 0 ≤ r ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hr _
    split_ifs <;> nlinarith
  · exact hk0 ▸ Finset.le_sup' (fun k : Fin 4 ↦ (linearMoogEigenvalue ω₀ (moogAlpha r) k).re)
      (Finset.mem_univ (0 : Fin 4))

/-- Non-positivity of the spectral abscissa for `0 ≤ ω₀` and `0 ≤ r ≤ 1`. -/
theorem max_re_linearMoogEigenvalue_le_zero {ω₀ r : ℝ} (hω : 0 ≤ ω₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 4 ↦ (linearMoogEigenvalue ω₀ (moogAlpha r) k).re) ≤ 0 := by
  rw [max_re_linearMoogEigenvalue_eq hω hr0]
  have hrpow : r ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hr0 hr1 (by norm_num)
  nlinarith

/-- Strict negativity of the spectral abscissa for `0 < ω₀` and `0 ≤ r` holds if and only if
`r < 1`. -/
theorem max_re_linearMoogEigenvalue_lt_zero_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 4 ↦ (linearMoogEigenvalue ω₀ (moogAlpha r) k).re) < 0 ↔ r < 1 := by
  rw [max_re_linearMoogEigenvalue_eq hω.le hr0, mul_neg_iff]
  have hr4 : (r ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    norm_num
  have hrpow : r ^ ((1 : ℝ) / 4) < 1 ↔ r < 1 := by
    rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg hr0 _) zero_le_one (by norm_num : 4 ≠ 0),
      hr4, one_pow]
  constructor
  · rintro (⟨_, hsub⟩ | ⟨hneg, _⟩)
    · exact hrpow.1 (sub_lt_zero.1 hsub)
    · linarith
  · intro hr1
    exact Or.inl ⟨hω, sub_lt_zero.2 (hrpow.2 hr1)⟩

/-- Exact Hurwitz stability criterion for `Papers.arxiv_2104_04376.linearMoogMatrix`: for
`ω₀ > 0` and `0 ≤ r`, `linearMoogMatrix ω₀ (moogAlpha r)` is Hurwitz stable if and only if
`r < 1`. -/
theorem isHurwitzStable_linearMoogMatrix_iff {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) :
    (linearMoogMatrix ω₀ (moogAlpha r)).IsHurwitzStable ↔ r < 1 := by
  rw [Matrix.isHurwitzStable_iff]
  constructor
  · intro hH
    have hz0 : Polynomial.aeval (linearMoogEigenvalue ω₀ (moogAlpha r) 0)
        (linearMoogMatrix ω₀ (moogAlpha r)).charpoly = 0 :=
      (aeval_charpoly_linearMoogMatrix_eq_zero_iff _ _ _).2 ⟨0, rfl⟩
    have hre := hH _ hz0
    rw [linearMoogEigenvalue_re_eq] at hre
    simp only [true_or, ↓reduceIte] at hre
    have hmul : moogAlpha r * (Real.sqrt 2 / 2) < 1 := by nlinarith
    have hα_lt : moogAlpha r < Real.sqrt 2 := by
      nlinarith [sqrt_two_mul_half_eq_one, Real.sqrt_pos.mpr two_pos]
    exact (moogAlpha_lt_sqrt_two_iff hr0).1 hα_lt
  · intro hr1 z hz
    obtain ⟨k, rfl⟩ := (aeval_charpoly_linearMoogMatrix_eq_zero_iff ω₀ (moogAlpha r) z).1 hz
    rw [linearMoogEigenvalue_re_eq]
    have hα_nonneg : 0 ≤ moogAlpha r := moogAlpha_nonneg hr0
    have hα_lt : moogAlpha r < Real.sqrt 2 := (moogAlpha_lt_sqrt_two_iff hr0).2 hr1
    have hprod_nonneg : 0 ≤ moogAlpha r * (Real.sqrt 2 / 2) := by positivity
    have hprod_lt_one : moogAlpha r * (Real.sqrt 2 / 2) < 1 := by
      calc
        moogAlpha r * (Real.sqrt 2 / 2) < Real.sqrt 2 * (Real.sqrt 2 / 2) := by gcongr
        _ = 1 := sqrt_two_mul_half_eq_one
    split_ifs <;> nlinarith

/-- **Hurwitz stability of the linearised Moog VCF**: for `ω₀ > 0` and `0 ≤ r < 1`, the
linearised matrix `linearMoogMatrix ω₀ (moogAlpha r)` is Hurwitz stable. -/
theorem isHurwitzStable_linearMoogMatrix {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (linearMoogMatrix ω₀ (moogAlpha r)).IsHurwitzStable :=
  (isHurwitzStable_linearMoogMatrix_iff hω hr0).2 hr1

/-- At the critical resonance parameter `r = 1` (`α = √2`), the `k = 0` eigenvalue is `i * ω₀`. -/
theorem linearMoogEigenvalue_one_zero (ω₀ : ℝ) :
    linearMoogEigenvalue ω₀ (moogAlpha 1) 0 = Complex.I * ω₀ := by
  apply Complex.ext
  · rw [linearMoogEigenvalue_re_eq]
    simp only [true_or, ↓reduceIte, moogAlpha_one, sqrt_two_mul_half_eq_one, mul_one,
      neg_add_cancel, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self]
  · rw [linearMoogEigenvalue_im, sin_odd_pi_div_four]
    simp only [true_or, ↓reduceIte, moogAlpha_one, Complex.mul_im, Complex.I_re, Complex.ofReal_im,
      mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    rw [mul_assoc, sqrt_two_mul_half_eq_one, mul_one]

/-- At the critical resonance parameter `r = 1` (`α = √2`), the `k = 3` eigenvalue is `-i * ω₀`. -/
theorem linearMoogEigenvalue_one_three (ω₀ : ℝ) :
    linearMoogEigenvalue ω₀ (moogAlpha 1) 3 = -(Complex.I * ω₀) := by
  apply Complex.ext
  · rw [linearMoogEigenvalue_re_eq]
    simp only [or_true, ↓reduceIte, moogAlpha_one, sqrt_two_mul_half_eq_one, mul_one,
      neg_add_cancel, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, neg_zero]
  · rw [linearMoogEigenvalue_im, sin_odd_pi_div_four]
    simp only [Fin.reduceEq, or_self, ↓reduceIte, moogAlpha_one, Complex.neg_im, Complex.mul_im,
      Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add]
    rw [show ω₀ * Real.sqrt 2 * -(Real.sqrt 2 / 2) = -(ω₀ * (Real.sqrt 2 * (Real.sqrt 2 / 2)))
      by ring, sqrt_two_mul_half_eq_one, mul_one]

/-- At `r = 1`, `Papers.arxiv_2104_04376.linearMoogMatrix ω₀ (moogAlpha 1)` has purely
imaginary eigenvalues `±i * ω₀` and is therefore not Hurwitz stable. -/
theorem not_isHurwitzStable_linearMoogMatrix_one {ω₀ : ℝ} (hω : 0 < ω₀) :
    ¬ (linearMoogMatrix ω₀ (moogAlpha 1)).IsHurwitzStable := by
  rw [isHurwitzStable_linearMoogMatrix_iff hω zero_le_one]
  exact lt_irrefl 1

/-- **Uniform exponential decay of coordinate-space solutions**: for `ω₀ > 0` and `0 ≤ r < 1`,
every global solution of `x' = linearMoogMatrix ω₀ (moogAlpha r) *ᵥ x` decays exponentially at
a uniform rate. -/
theorem exists_exp_decay_linearMoogMatrix {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ → Fin 4 → ℝ,
      (∀ s, HasDerivAt x ((linearMoogMatrix ω₀ (moogAlpha r)) *ᵥ x s) s) →
        ‖x t‖ ≤ K * Real.exp (-β * t) * ‖x 0‖ :=
  (isHurwitzStable_linearMoogMatrix hω hr0 hr1).exists_exp_decay

/-- Asymptotic convergence to `0` of coordinate-space solutions for `ω₀ > 0` and `0 ≤ r < 1`. -/
theorem tendsto_zero_linearMoogMatrix {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x : ℝ → Fin 4 → ℝ}
    (hx : ∀ s, HasDerivAt x ((linearMoogMatrix ω₀ (moogAlpha r)) *ᵥ x s) s) :
    Tendsto x atTop (𝓝 0) :=
  (isHurwitzStable_linearMoogMatrix hω hr0 hr1).tendsto_atTop_zero hx

private lemma norm_ofLp_le_norm (y : EuclideanSpace ℝ (Fin 4)) : ‖y.ofLp‖ ≤ ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  intro i
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i

private lemma norm_le_two_mul_norm_ofLp (y : EuclideanSpace ℝ (Fin 4)) : ‖y‖ ≤ 2 * ‖y.ofLp‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have hi : ∀ i : Fin 4, ‖y i‖ ^ 2 ≤ ‖y.ofLp‖ ^ 2 := fun i ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y.ofLp i) 2
  calc
    ∑ i : Fin 4, ‖y i‖ ^ 2 ≤ ∑ _i : Fin 4, ‖y.ofLp‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hi i
    _ = 4 * ‖y.ofLp‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * ‖y.ofLp‖) ^ 2 := by ring

/-- **Uniform exponential decay of Euclidean-space linearised solutions**: for `ω₀ > 0` and
`0 ≤ r < 1`, every global solution of
`x' = Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) x` on
`EuclideanSpace ℝ (Fin 4)` decays exponentially at a uniform rate. -/
theorem exists_exp_decay_linearMoogVCF {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ s, HasDerivAt x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x s)) s) →
        ‖x t‖ ≤ K * Real.exp (-β * t) * ‖x 0‖ := by
  obtain ⟨K, β, hK, hβ, hdecay⟩ := exists_exp_decay_linearMoogMatrix hω hr0 hr1
  refine ⟨2 * K, β, by positivity, hβ, fun t ht x hx ↦ ?_⟩
  have hofLp : ∀ s, HasDerivAt (fun u ↦ (x u).ofLp)
      ((linearMoogMatrix ω₀ (moogAlpha r)) *ᵥ (x s).ofLp) s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have hinner : HasDerivAt (fun u ↦ ⟪EuclideanSpace.single i (1 : ℝ), x u⟫_ℝ)
        ⟪EuclideanSpace.single i (1 : ℝ),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x s)⟫_ℝ s :=
      ((hasDerivAt_const s (EuclideanSpace.single i (1 : ℝ))).inner ℝ (hx s)).congr_deriv
        (by simp)
    simpa [EuclideanSpace.inner_single_left] using hinner
  have hbound := hdecay t ht (fun s ↦ (x s).ofLp) hofLp
  calc
    ‖x t‖ ≤ 2 * ‖(x t).ofLp‖ := norm_le_two_mul_norm_ofLp (x t)
    _ ≤ 2 * (K * Real.exp (-β * t) * ‖(x 0).ofLp‖) := by gcongr
    _ ≤ 2 * (K * Real.exp (-β * t) * ‖x 0‖) := by gcongr; exact norm_ofLp_le_norm (x 0)
    _ = (2 * K) * Real.exp (-β * t) * ‖x 0‖ := by ring

/-- Asymptotic convergence to `0` on `EuclideanSpace ℝ (Fin 4)` for `ω₀ > 0` and `0 ≤ r < 1`. -/
theorem tendsto_zero_linearMoogVCF {ω₀ r : ℝ} (hω : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ s, HasDerivAt x
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearMoogMatrix ω₀ (moogAlpha r)) (x s)) s) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨K, β, _, hβ, hdecay⟩ := exists_exp_decay_linearMoogVCF hω hr0 hr1
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-β * t) * ‖x 0‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdecay t ht x hx
  · have harg : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hβ)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0‖

end SpectrumAndHurwitz

end Papers.arxiv_2104_04376
