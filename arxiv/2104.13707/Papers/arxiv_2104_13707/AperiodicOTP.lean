module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Zorzi, "Optimal Transport between
   Gaussian random fields", arXiv:2104.13707, https://arxiv.org/abs/2104.13707. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13707.Defs
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Optimal Transport between Aperiodic Gaussian Random Fields

This module formalizes Section I of `arXiv:2104.13707` (*Optimal Transport between Gaussian
random fields* by Mattia Zorzi), proving the matrix variational optimization theorem for the
unweighted and $\Omega$-weighted Hellinger distance and lifting it to multivariate
multidimensional power spectral densities on $\mathbb{T}^d = [0, 2\pi]^d$.

## Main declarations

* `Papers.arxiv_2104_13707.weightedSandwich`:
  the positive-definite sandwich matrix $\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2}$.
* `Papers.arxiv_2104_13707.optimalCrossMatrix` and
  `Papers.arxiv_2104_13707.unweightedOptimalCrossMatrix`:
  the minimizing cross-power-spectral-density matrix
  $\Phi_{xy}^\star = \Omega^{-1}\Phi_y^{-1/2}(\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2})^{1/2}
  \Phi_y^{1/2}$ and its unweighted specialization ($\Omega = I$).
* `Papers.arxiv_2104_13707.isLeast_matrixWeightedOtpCost` and
  `Papers.arxiv_2104_13707.sInf_matrixWeightedOtpCost_eq`:
  pointwise variational characterization of the weighted matrix Hellinger distance.
* `Papers.arxiv_2104_13707.isLeast_matrixOtpCost` and
  `Papers.arxiv_2104_13707.sInf_matrixOtpCost_eq`:
  pointwise variational characterization of the unweighted matrix Hellinger distance.
* `Papers.arxiv_2104_13707.torusIntegral_fourierSeriesZd_trace_re` and
  `Papers.arxiv_2104_13707.aperiodic_discrepancy_variance_eq_aperiodicOtpCost`:
  lag-zero Fourier inversion and discrepancy variance identity on $\mathbb{T}^d$.
* `Papers.arxiv_2104_13707.paper_literal_filter_weight_counterexample`:
  concrete $2 \times 2$ counterexample to the literal filter weight $\Omega = H H^*$ in
  `optMEDF.tex:226, 286`, proving that left filtering yields $\Omega = H^* H$.
* `Papers.arxiv_2104_13707.prop_1_hellinger_classical` and
  `Papers.arxiv_2104_13707.isLeast_aperiodicOtpCost`:
  classical Hellinger distance solution of the optimal transport problem between Gaussian
  stationary random fields on $\mathbb{T}^d$.
* `Papers.arxiv_2104_13707.prop_2_hellinger_weighted` and
  `Papers.arxiv_2104_13707.isLeast_aperiodicWeightedOtpCost`:
  weighted Hellinger distance solution of the filtered optimal transport problem between
  Gaussian stationary random fields on $\mathbb{T}^d$.

## Source correspondence

* Section I (``, `optMEDF.tex:184-237`):
  - Equation (5) (`optMEDF.tex:209-210`): `discrepancy_trace_eq_matrixOtpCost`,
    `torusIntegral_fourierSeriesZd_trace_re`, and
    `aperiodic_discrepancy_variance_eq_aperiodicOtpCost`.
  - Equation (6) (``, `optMEDF.tex:212`) and Schur-complement reduction
    (`optMEDF.tex:217`): `isAdmissibleAperiodicCrossPSD_iff_schur` and
    `aperiodicOtpCost_sInf_eq_schur_sInf`.
  - Proposition 1 (``, ``, `optMEDF.tex:214-218`):
    `prop_1_hellinger_classical` and `isLeast_aperiodicOtpCost`.
  - Equations (8)–(10) (``, `optMEDF.tex:220-227`):
    `filtered_discrepancy_trace_eq_matrixWeightedOtpCost`,
    `paper_literal_filter_weight_counterexample`, and
    `aperiodicWeightedOtpCost_sInf_eq_schur_sInf`.
  - Proposition 2 (``, `optMEDF.tex:229-233`):
    `prop_2_hellinger_weighted` and `isLeast_aperiodicWeightedOtpCost`.

## Formalization Notes

See `README.md#formalization-notes` for the matrix-order discrepancy $\Omega = H H^*$ versus
$\Omega = H^* H$ in `optMEDF.tex:226, 286` (witnessed by
`paper_literal_filter_weight_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_13707

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Weighted Sandwich Matrix and Core Trace-Square-Root Inequality -/

section MatrixVariational

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The $\Omega$-weighted sandwich matrix
$\Phi_y^{1/2} \Omega \Phi_x \Omega \Phi_y^{1/2}$. -/
def weightedSandwich (Ω Φx Φy : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  CFC.sqrt Φy * Ω * Φx * Ω * CFC.sqrt Φy

/-- Definitional expansion of `weightedSandwich`. -/
theorem weightedSandwich_def (Ω Φx Φy : Matrix m m 𝕜) :
    weightedSandwich Ω Φx Φy = CFC.sqrt Φy * Ω * Φx * Ω * CFC.sqrt Φy := by rfl

/-- With weight `Ω = 1`, `weightedSandwich 1 Φx Φy` simplifies to
`CFC.sqrt Φy * Φx * CFC.sqrt Φy`. -/
@[simp, grind =]
theorem weightedSandwich_one (Φx Φy : Matrix m m 𝕜) :
    weightedSandwich 1 Φx Φy = CFC.sqrt Φy * Φx * CFC.sqrt Φy := by
  simp [weightedSandwich_def]

/-- For Hermitian `Ω`, `weightedSandwich Ω Φx Φy` is the congruence
$(\Omega \Phi_y^{1/2})^* \Phi_x (\Omega \Phi_y^{1/2})$. -/
theorem weightedSandwich_eq_conjTranspose_mul_mul {Ω : Matrix m m 𝕜} (hΩ : Ω.IsHermitian)
    (Φx Φy : Matrix m m 𝕜) :
    weightedSandwich Ω Φx Φy = (Ω * CFC.sqrt Φy)ᴴ * Φx * (Ω * CFC.sqrt Φy) := by
  rw [weightedSandwich_def, Matrix.conjTranspose_mul, conjTranspose_cfc_sqrt, hΩ.eq]
  simp only [Matrix.mul_assoc]

/-- For Hermitian `Ω` and positive-semidefinite `Φx`, `weightedSandwich Ω Φx Φy` is positive
semidefinite. -/
theorem posSemidef_weightedSandwich {Ω Φx : Matrix m m 𝕜} (hΩ : Ω.IsHermitian)
    (hΦx : Φx.PosSemidef) (Φy : Matrix m m 𝕜) :
    (weightedSandwich Ω Φx Φy).PosSemidef := by
  rw [weightedSandwich_eq_conjTranspose_mul_mul hΩ]
  exact hΦx.conjTranspose_mul_mul_same (Ω * CFC.sqrt Φy)

/-- For Hermitian `Ω` and positive-semidefinite `Φx`, `weightedSandwich Ω Φx Φy` is Hermitian. -/
theorem isHermitian_weightedSandwich {Ω Φx : Matrix m m 𝕜} (hΩ : Ω.IsHermitian)
    (hΦx : Φx.PosSemidef) (Φy : Matrix m m 𝕜) :
    (weightedSandwich Ω Φx Φy).IsHermitian :=
  (posSemidef_weightedSandwich hΩ hΦx Φy).isHermitian

/-- For positive-definite `Ω`, `Φx`, and `Φy`, `weightedSandwich Ω Φx Φy` is invertible
(`IsUnit`). -/
theorem isUnit_weightedSandwich {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    IsUnit (weightedSandwich Ω Φx Φy) := by
  rw [weightedSandwich_def]
  exact ((((isUnit_cfc_sqrt_of_posDef hΦy).mul hΩ.isUnit).mul hΦx.isUnit).mul hΩ.isUnit).mul
    (isUnit_cfc_sqrt_of_posDef hΦy)

/-- For positive-definite `Ω`, `Φx`, and `Φy`, `weightedSandwich Ω Φx Φy` is positive definite. -/
theorem posDef_weightedSandwich {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    (weightedSandwich Ω Φx Φy).PosDef :=
  (posSemidef_weightedSandwich hΩ.isHermitian hΦx.posSemidef Φy).posDef_iff_isUnit.mpr
    (isUnit_weightedSandwich hΩ hΦx hΦy)

/-- `matrixWeightedHellingerIntegrand Ω Φx Φy` expressed via `weightedSandwich Ω Φx Φy`. -/
theorem matrixWeightedHellingerIntegrand_eq_sub_weightedSandwich (Ω Φx Φy : Matrix m m 𝕜) :
    matrixWeightedHellingerIntegrand Ω Φx Φy =
      Ω * Φx + Ω * Φy - (2 : 𝕜) • CFC.sqrt (weightedSandwich Ω Φx Φy) := by
  rw [matrixWeightedHellingerIntegrand_def, weightedSandwich_def]

/-- If $I - K K^* \ge 0$, then $2I - K - K^* = (I - K)(I - K)^* + (I - K K^*) \ge 0$. -/
theorem posSemidef_two_sub_add_conjTranspose_of_posSemidef_one_sub {K : Matrix m m 𝕜}
    (hK : (1 - K * Kᴴ).PosSemidef) :
    ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ).PosSemidef := by
  have hid : (1 : Matrix m m 𝕜) + 1 - K - Kᴴ = (1 - K) * (1 - K)ᴴ + (1 - K * Kᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    noncomm_ring
  rw [hid]
  exact (Matrix.posSemidef_self_mul_conjTranspose (1 - K)).add hK

end MatrixVariational

section TraceSqrtBound

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

attribute [local instance] Classical.decEq

/-- **Trace-square-root variational bound.** If $P > 0$ and $P - Z Z^* \ge 0$, then
$\mathrm{Re}\,\mathrm{tr}(Z + Z^*) \le 2\,\mathrm{Re}\,\mathrm{tr}(P^{1/2})$. -/
theorem re_trace_add_conjTranspose_le_two_re_trace_cfc_sqrt {P : Matrix m m 𝕜}
    (hP : P.PosDef) {Z : Matrix m m 𝕜} (hZ : (P - Z * Zᴴ).PosSemidef) :
    RCLike.re (Z + Zᴴ).trace ≤ 2 * RCLike.re (CFC.sqrt P).trace := by
  let S : Matrix m m 𝕜 := CFC.sqrt P
  let K : Matrix m m 𝕜 := S⁻¹ * Z
  have hS_psd : S.PosSemidef := posSemidef_cfc_sqrt P
  have hSK : S * K = Z := by
    dsimp [S, K]
    rw [← Matrix.mul_assoc, cfc_sqrt_mul_inv_of_posDef hP, Matrix.one_mul]
  have hKSH : Kᴴ * S = Zᴴ := by
    have h1 : (S * K)ᴴ = Zᴴ := congrArg Matrix.conjTranspose hSK
    rwa [Matrix.conjTranspose_mul, show Sᴴ = S from conjTranspose_cfc_sqrt P] at h1
  have h1KK_eq : 1 - K * Kᴴ = S⁻¹ * (P - Z * Zᴴ) * (S⁻¹)ᴴ := by
    have hSinvH : (S⁻¹)ᴴ = S⁻¹ := conjTranspose_inv_cfc_sqrt_of_posDef hP
    have hKK : K * Kᴴ = S⁻¹ * (Z * Zᴴ) * (S⁻¹)ᴴ := by
      dsimp [K]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, hKK, hSinvH]
    have hSPS : S⁻¹ * P * S⁻¹ = 1 := inv_cfc_sqrt_mul_mul_inv_cfc_sqrt_of_posDef hP
    rw [hSPS]
  have h1KK_psd : (1 - K * Kᴴ).PosSemidef := by
    rw [h1KK_eq]
    exact hZ.mul_mul_conjTranspose_same S⁻¹
  have hM_psd : ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ).PosSemidef :=
    posSemidef_two_sub_add_conjTranspose_of_posSemidef_one_sub h1KK_psd
  have hN_psd :
      (CFC.sqrt S * ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ) * CFC.sqrt S).PosSemidef := by
    have hN_eq :
        CFC.sqrt S * ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ) * CFC.sqrt S =
          CFC.sqrt S * ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ) * (CFC.sqrt S)ᴴ := by
      rw [conjTranspose_cfc_sqrt]
    rw [hN_eq]
    exact hM_psd.mul_mul_conjTranspose_same (CFC.sqrt S)
  have htr_nonneg :
      0 ≤ RCLike.re (CFC.sqrt S * ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ) * CFC.sqrt S).trace :=
    (RCLike.nonneg_iff.mp hN_psd.trace_nonneg).1
  rw [hS_psd.trace_sqrt_mul_mul_sqrt ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ)] at htr_nonneg
  have hMS_trace :
      (((1 : Matrix m m 𝕜) + 1 - K - Kᴴ) * S).trace =
        S.trace + S.trace - (Z + Zᴴ).trace := by
    have hexp : ((1 : Matrix m m 𝕜) + 1 - K - Kᴴ) * S = S + S - K * S - Kᴴ * S := by
      noncomm_ring
    rw [hexp, hKSH, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_comm K S, hSK, Matrix.trace_add, sub_sub]
  rw [hMS_trace, map_sub, map_add] at htr_nonneg
  linarith

end TraceSqrtBound

section MatrixVariational

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-! ### 2. Optimal Cross-Power-Spectral-Density Witness and Matrix Variational Theorem -/

/-- The optimal cross-power-spectral-density matrix
$\Phi_{xy}^\star = \Omega^{-1} \Phi_y^{-1/2} (\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2})^{1/2}
\Phi_y^{1/2}$ solving the $\Omega$-weighted matrix optimal transport problem. -/
def optimalCrossMatrix (Ω Φx Φy : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * CFC.sqrt (weightedSandwich Ω Φx Φy) * CFC.sqrt Φy

/-- Definitional expansion of `optimalCrossMatrix`. -/
theorem optimalCrossMatrix_def (Ω Φx Φy : Matrix m m 𝕜) :
    optimalCrossMatrix Ω Φx Φy =
      Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * CFC.sqrt (weightedSandwich Ω Φx Φy) * CFC.sqrt Φy := by rfl

/-- The optimal cross-power-spectral-density matrix
$\Phi_{xy}^\star = \Phi_y^{-1/2} (\Phi_y^{1/2}\Phi_x\Phi_y^{1/2})^{1/2} \Phi_y^{1/2}$ for the
unweighted optimal transport problem ($\Omega = I$). -/
def unweightedOptimalCrossMatrix (Φx Φy : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  (CFC.sqrt Φy)⁻¹ * CFC.sqrt (CFC.sqrt Φy * Φx * CFC.sqrt Φy) * CFC.sqrt Φy

/-- Definitional expansion of `unweightedOptimalCrossMatrix`. -/
theorem unweightedOptimalCrossMatrix_def (Φx Φy : Matrix m m 𝕜) :
    unweightedOptimalCrossMatrix Φx Φy =
      (CFC.sqrt Φy)⁻¹ * CFC.sqrt (CFC.sqrt Φy * Φx * CFC.sqrt Φy) * CFC.sqrt Φy := by rfl

/-- With weight `Ω = 1`, `optimalCrossMatrix 1 Φx Φy` coincides with
`unweightedOptimalCrossMatrix Φx Φy`. -/
@[simp, grind =]
theorem optimalCrossMatrix_one (Φx Φy : Matrix m m 𝕜) :
    optimalCrossMatrix 1 Φx Φy = unweightedOptimalCrossMatrix Φx Φy := by
  simp [optimalCrossMatrix_def, unweightedOptimalCrossMatrix_def]

/-- Congruence identity relating the Schur complement $\Phi_x - \Phi_{xy} \Phi_y^{-1} \Phi_{xy}^*$
to the transformed matrix $P - Z Z^*$ where $P = \Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2}$ and
$Z = \Phi_y^{1/2}\Omega\Phi_{xy}\Phi_y^{-1/2}$. -/
theorem weightedSandwich_sub_transformed_mul_conjTranspose {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦy : Φy.PosDef) (Φxy : Matrix m m 𝕜) :
    let Z := CFC.sqrt Φy * Ω * Φxy * (CFC.sqrt Φy)⁻¹
    weightedSandwich Ω Φx Φy - Z * Zᴴ =
      (CFC.sqrt Φy * Ω) * (Φx - Φxy * Φy⁻¹ * Φxyᴴ) * (CFC.sqrt Φy * Ω)ᴴ := by
  intro Z
  have hZ :
      Z * Zᴴ =
        (CFC.sqrt Φy * Ω) * (Φxy * Φy⁻¹ * Φxyᴴ) * (CFC.sqrt Φy * Ω)ᴴ := by
    dsimp [Z]
    have hinv : (CFC.sqrt Φy)⁻¹ * (CFC.sqrt Φy)⁻¹ = Φy⁻¹ :=
      inv_cfc_sqrt_mul_self_of_posDef hΦy
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_inv_cfc_sqrt_of_posDef hΦy, hΩ.isHermitian.eq, conjTranspose_cfc_sqrt]
    calc
      CFC.sqrt Φy * Ω * Φxy * (CFC.sqrt Φy)⁻¹ *
          ((CFC.sqrt Φy)⁻¹ * (Φxyᴴ * (Ω * CFC.sqrt Φy)))
        = CFC.sqrt Φy * Ω * (Φxy * ((CFC.sqrt Φy)⁻¹ * (CFC.sqrt Φy)⁻¹) * Φxyᴴ) *
            (Ω * CFC.sqrt Φy) := by
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt Φy * Ω) * (Φxy * Φy⁻¹ * Φxyᴴ) * (Ω * CFC.sqrt Φy) := by
          rw [hinv]
  rw [hZ, Matrix.mul_sub, Matrix.sub_mul, weightedSandwich_def,
    Matrix.conjTranspose_mul, hΩ.isHermitian.eq, conjTranspose_cfc_sqrt]
  simp only [Matrix.mul_assoc]

/-- Trace invariance under the change of variables $Z = \Phi_y^{1/2}\Omega\Phi_{xy}\Phi_y^{-1/2}$:
$\mathrm{tr}(Z + Z^*) = \mathrm{tr}(\Omega(\Phi_{xy} + \Phi_{xy}^*))$. -/
theorem trace_transformed_add_conjTranspose {Ω Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦy : Φy.PosDef) (Φxy : Matrix m m 𝕜) :
    let Z := CFC.sqrt Φy * Ω * Φxy * (CFC.sqrt Φy)⁻¹
    (Z + Zᴴ).trace = (Ω * (Φxy + Φxyᴴ)).trace := by
  intro Z
  have htrZ : Z.trace = (Ω * Φxy).trace := by
    dsimp [Z]
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc ((CFC.sqrt Φy)⁻¹),
      inv_mul_cfc_sqrt_of_posDef hΦy, Matrix.one_mul]
  have htrZH : Zᴴ.trace = (Ω * Φxyᴴ).trace := by
    dsimp [Z]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_inv_cfc_sqrt_of_posDef hΦy, hΩ.isHermitian.eq, conjTranspose_cfc_sqrt]
    calc
      ((CFC.sqrt Φy)⁻¹ * (Φxyᴴ * (Ω * CFC.sqrt Φy))).trace
        = (CFC.sqrt Φy * (CFC.sqrt Φy)⁻¹ * (Φxyᴴ * Ω)).trace := by
          rw [← Matrix.mul_assoc (Φxyᴴ), ← Matrix.mul_assoc ((CFC.sqrt Φy)⁻¹),
            Matrix.trace_mul_cycle]
      _ = (Φxyᴴ * Ω).trace := by
          rw [cfc_sqrt_mul_inv_of_posDef hΦy, Matrix.one_mul]
      _ = (Ω * Φxyᴴ).trace := Matrix.trace_mul_comm _ _
  rw [Matrix.trace_add, htrZ, htrZH, ← Matrix.trace_add, Matrix.mul_add]

/-- The Schur complement $\Phi_x - \Phi_{xy}^\star \Phi_y^{-1} (\Phi_{xy}^\star)^*$ vanishes at
$\Phi_{xy}^\star = \mathrm{optimalCrossMatrix}\,\Omega\,\Phi_x\,\Phi_y$. -/
theorem schur_optimalCrossMatrix_eq_zero {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    Φx - optimalCrossMatrix Ω Φx Φy * Φy⁻¹ * (optimalCrossMatrix Ω Φx Φy)ᴴ = 0 := by
  let P := weightedSandwich Ω Φx Φy
  have hP_psd : P.PosSemidef := posSemidef_weightedSandwich hΩ.isHermitian hΦx.posSemidef Φy
  have hΩ_inv : Ω⁻¹ * Ω = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hΩ_inv_r : Ω * Ω⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hΩinvH : (Ω⁻¹)ᴴ = Ω⁻¹ := hΩ.inv.isHermitian.eq
  have hprod :
      optimalCrossMatrix Ω Φx Φy * Φy⁻¹ * (optimalCrossMatrix Ω Φx Φy)ᴴ = Φx := by
    rw [optimalCrossMatrix_def]
    change (Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * CFC.sqrt P * CFC.sqrt Φy) * Φy⁻¹ *
      (Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * CFC.sqrt P * CFC.sqrt Φy)ᴴ = Φx
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_cfc_sqrt, conjTranspose_cfc_sqrt,
      conjTranspose_inv_cfc_sqrt_of_posDef hΦy, hΩinvH]
    have hmid1 :
        (Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * CFC.sqrt P * CFC.sqrt Φy) * Φy⁻¹ *
            (CFC.sqrt Φy * (CFC.sqrt P * ((CFC.sqrt Φy)⁻¹ * Ω⁻¹))) =
          Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * (CFC.sqrt P * (CFC.sqrt Φy * Φy⁻¹ * CFC.sqrt Φy) * CFC.sqrt P) *
            (CFC.sqrt Φy)⁻¹ * Ω⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hmid1, cfc_sqrt_mul_inv_mul_cfc_sqrt_of_posDef hΦy, Matrix.mul_one,
      cfc_sqrt_mul_self_of_posSemidef hP_psd]
    dsimp [P, weightedSandwich]
    calc
      Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * (CFC.sqrt Φy * Ω * Φx * Ω * CFC.sqrt Φy) *
          (CFC.sqrt Φy)⁻¹ * Ω⁻¹
        = Ω⁻¹ * ((CFC.sqrt Φy)⁻¹ * CFC.sqrt Φy) * Ω * Φx * Ω *
            (CFC.sqrt Φy * (CFC.sqrt Φy)⁻¹) * Ω⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (Ω⁻¹ * Ω) * Φx * (Ω * Ω⁻¹) := by
          rw [inv_mul_cfc_sqrt_of_posDef hΦy, cfc_sqrt_mul_inv_of_posDef hΦy]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Φx := by
          rw [hΩ_inv, hΩ_inv_r, Matrix.one_mul, Matrix.mul_one]
  rw [hprod, sub_self]

/-- The optimal cross-spectral density `optimalCrossMatrix Ω Φx Φy` satisfies
`IsAdmissibleCrossPSD Φx Φy`. -/
theorem isAdmissibleCrossPSD_optimalCrossMatrix {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    IsAdmissibleCrossPSD Φx Φy (optimalCrossMatrix Ω Φx Φy) := by
  rw [isAdmissibleCrossPSD_iff_schur Φx hΦy, schur_optimalCrossMatrix_eq_zero hΩ hΦx hΦy]
  exact Matrix.PosSemidef.zero

/-- The unweighted optimal cross-spectral density `unweightedOptimalCrossMatrix Φx Φy` satisfies
`IsAdmissibleCrossPSD Φx Φy`. -/
theorem isAdmissibleCrossPSD_unweightedOptimalCrossMatrix {Φx Φy : Matrix m m 𝕜}
    (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    IsAdmissibleCrossPSD Φx Φy (unweightedOptimalCrossMatrix Φx Φy) := by
  rw [← optimalCrossMatrix_one]
  exact isAdmissibleCrossPSD_optimalCrossMatrix Matrix.PosDef.one hΦx hΦy

/-- Evaluating `matrixWeightedOtpCost Ω Φx Φy` at `optimalCrossMatrix Ω Φx Φy` yields
`matrixWeightedHellingerDistSq Ω Φx Φy`. -/
theorem matrixWeightedOtpCost_optimalCrossMatrix {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦy : Φy.PosDef) :
    matrixWeightedOtpCost Ω Φx Φy (optimalCrossMatrix Ω Φx Φy) =
      matrixWeightedHellingerDistSq Ω Φx Φy := by
  let P := weightedSandwich Ω Φx Φy
  have hΩ_mul_inv : Ω * Ω⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hZ :
      CFC.sqrt Φy * Ω * optimalCrossMatrix Ω Φx Φy * (CFC.sqrt Φy)⁻¹ = CFC.sqrt P := by
    rw [optimalCrossMatrix_def]
    change CFC.sqrt Φy * Ω * (Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * CFC.sqrt P * CFC.sqrt Φy) *
      (CFC.sqrt Φy)⁻¹ = CFC.sqrt P
    calc
      CFC.sqrt Φy * Ω * (Ω⁻¹ * (CFC.sqrt Φy)⁻¹ * CFC.sqrt P * CFC.sqrt Φy) * (CFC.sqrt Φy)⁻¹
        = CFC.sqrt Φy * (Ω * Ω⁻¹) * (CFC.sqrt Φy)⁻¹ * CFC.sqrt P *
            (CFC.sqrt Φy * (CFC.sqrt Φy)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt P := by
          rw [hΩ_mul_inv, Matrix.mul_one, cfc_sqrt_mul_inv_of_posDef hΦy,
            Matrix.one_mul, Matrix.mul_one]
  have htr := trace_transformed_add_conjTranspose hΩ hΦy (optimalCrossMatrix Ω Φx Φy)
  dsimp only at htr
  rw [hZ, conjTranspose_cfc_sqrt] at htr
  rw [matrixWeightedOtpCost_def, matrixWeightedHellingerDistSq_def,
    matrixWeightedHellingerIntegrand_def, ← weightedSandwich_def]
  change RCLike.re (Ω * (Φx + Φy - optimalCrossMatrix Ω Φx Φy -
    (optimalCrossMatrix Ω Φx Φy)ᴴ)).trace =
    RCLike.re (Ω * Φx + Ω * Φy - (2 : 𝕜) • CFC.sqrt P).trace
  have hsplit :
      Ω * (Φx + Φy - optimalCrossMatrix Ω Φx Φy - (optimalCrossMatrix Ω Φx Φy)ᴴ) =
        (Ω * Φx + Ω * Φy) - Ω * (optimalCrossMatrix Ω Φx Φy + (optimalCrossMatrix Ω Φx Φy)ᴴ) := by
    noncomm_ring
  rw [hsplit, Matrix.trace_sub, Matrix.trace_sub, ← htr, two_smul]

/-- Evaluating `matrixOtpCost Φx Φy` at `unweightedOptimalCrossMatrix Φx Φy` yields
`matrixHellingerDistSq Φx Φy`. -/
theorem matrixOtpCost_unweightedOptimalCrossMatrix {Φx Φy : Matrix m m 𝕜}
    (hΦy : Φy.PosDef) :
    matrixOtpCost Φx Φy (unweightedOptimalCrossMatrix Φx Φy) =
      matrixHellingerDistSq Φx Φy := by
  rw [← matrixWeightedOtpCost_one, ← optimalCrossMatrix_one,
    matrixWeightedOtpCost_optimalCrossMatrix Matrix.PosDef.one hΦy,
    matrixWeightedHellingerDistSq_one]

/-- **Pointwise weighted Hellinger lower bound.** For any positive-definite `Ω`, `Φx`, `Φy` and
any admissible cross-spectral density `Φxy`,
`matrixWeightedHellingerDistSq Ω Φx Φy ≤ matrixWeightedOtpCost Ω Φx Φy Φxy`. -/
theorem matrixWeightedHellingerDistSq_le_matrixWeightedOtpCost {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef)
    {Φxy : Matrix m m 𝕜} (hAdm : IsAdmissibleCrossPSD Φx Φy Φxy) :
    matrixWeightedHellingerDistSq Ω Φx Φy ≤ matrixWeightedOtpCost Ω Φx Φy Φxy := by
  have hSchur : (Φx - Φxy * Φy⁻¹ * Φxyᴴ).PosSemidef :=
    (isAdmissibleCrossPSD_iff_schur Φx hΦy Φxy).mp hAdm
  let P := weightedSandwich Ω Φx Φy
  let Z := CFC.sqrt Φy * Ω * Φxy * (CFC.sqrt Φy)⁻¹
  have hP_pos : P.PosDef := posDef_weightedSandwich hΩ hΦx hΦy
  have hPZ_psd : (P - Z * Zᴴ).PosSemidef := by
    dsimp [P, Z]
    rw [weightedSandwich_sub_transformed_mul_conjTranspose hΩ hΦy Φxy]
    exact hSchur.mul_mul_conjTranspose_same (CFC.sqrt Φy * Ω)
  have hbound := re_trace_add_conjTranspose_le_two_re_trace_cfc_sqrt hP_pos hPZ_psd
  have htr := trace_transformed_add_conjTranspose hΩ hΦy Φxy
  dsimp [Z] at htr
  rw [htr] at hbound
  rw [matrixWeightedHellingerDistSq_def, matrixWeightedHellingerIntegrand_def,
    ← weightedSandwich_def, matrixWeightedOtpCost_def]
  have hsplit :
      Ω * (Φx + Φy - Φxy - Φxyᴴ) = (Ω * Φx + Ω * Φy) - Ω * (Φxy + Φxyᴴ) := by
    noncomm_ring
  rw [hsplit, two_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
    map_sub, map_sub, map_add, map_add]
  linarith

/-- **Pointwise unweighted Hellinger lower bound.** For any positive-definite `Φx`, `Φy` and any
admissible cross-spectral density `Φxy`,
`matrixHellingerDistSq Φx Φy ≤ matrixOtpCost Φx Φy Φxy`. -/
theorem matrixHellingerDistSq_le_matrixOtpCost {Φx Φy : Matrix m m 𝕜}
    (hΦx : Φx.PosDef) (hΦy : Φy.PosDef)
    {Φxy : Matrix m m 𝕜} (hAdm : IsAdmissibleCrossPSD Φx Φy Φxy) :
    matrixHellingerDistSq Φx Φy ≤ matrixOtpCost Φx Φy Φxy := by
  rw [← matrixWeightedHellingerDistSq_one, ← matrixWeightedOtpCost_one]
  exact matrixWeightedHellingerDistSq_le_matrixWeightedOtpCost Matrix.PosDef.one hΦx hΦy hAdm

/-- **Variational `IsLeast` characterization of the pointwise $\Omega$-weighted matrix Hellinger
distance.** -/
theorem isLeast_matrixWeightedOtpCost {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    IsLeast
      {r : ℝ | ∃ Φxy : Matrix m m 𝕜,
        IsAdmissibleCrossPSD Φx Φy Φxy ∧ r = matrixWeightedOtpCost Ω Φx Φy Φxy}
      (matrixWeightedHellingerDistSq Ω Φx Φy) := by
  refine ⟨⟨optimalCrossMatrix Ω Φx Φy,
    isAdmissibleCrossPSD_optimalCrossMatrix hΩ hΦx hΦy,
    (matrixWeightedOtpCost_optimalCrossMatrix hΩ hΦy).symm⟩, ?_⟩
  rintro r ⟨Φxy, hAdm, rfl⟩
  exact matrixWeightedHellingerDistSq_le_matrixWeightedOtpCost hΩ hΦx hΦy hAdm

/-- **Infimum formula for the pointwise $\Omega$-weighted matrix optimal transport problem.** -/
theorem sInf_matrixWeightedOtpCost_eq {Ω Φx Φy : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    sInf
      {r : ℝ | ∃ Φxy : Matrix m m 𝕜,
        IsAdmissibleCrossPSD Φx Φy Φxy ∧ r = matrixWeightedOtpCost Ω Φx Φy Φxy} =
      matrixWeightedHellingerDistSq Ω Φx Φy :=
  (isLeast_matrixWeightedOtpCost hΩ hΦx hΦy).csInf_eq

/-- **Variational `IsLeast` characterization of the pointwise unweighted matrix Hellinger
distance.** -/
theorem isLeast_matrixOtpCost {Φx Φy : Matrix m m 𝕜}
    (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    IsLeast
      {r : ℝ | ∃ Φxy : Matrix m m 𝕜,
        IsAdmissibleCrossPSD Φx Φy Φxy ∧ r = matrixOtpCost Φx Φy Φxy}
      (matrixHellingerDistSq Φx Φy) := by
  refine ⟨⟨unweightedOptimalCrossMatrix Φx Φy,
    isAdmissibleCrossPSD_unweightedOptimalCrossMatrix hΦx hΦy,
    (matrixOtpCost_unweightedOptimalCrossMatrix hΦy).symm⟩, ?_⟩
  rintro r ⟨Φxy, hAdm, rfl⟩
  exact matrixHellingerDistSq_le_matrixOtpCost hΦx hΦy hAdm

/-- **Infimum formula for the pointwise unweighted matrix optimal transport problem.** -/
theorem sInf_matrixOtpCost_eq {Φx Φy : Matrix m m 𝕜}
    (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    sInf
      {r : ℝ | ∃ Φxy : Matrix m m 𝕜,
        IsAdmissibleCrossPSD Φx Φy Φxy ∧ r = matrixOtpCost Φx Φy Φxy} =
      matrixHellingerDistSq Φx Φy :=
  (isLeast_matrixOtpCost hΦx hΦy).csInf_eq

end MatrixVariational

/-! ### 3. Section I: Optimal Transport between Aperiodic Random Fields on $\mathbb{T}^d$ -/

section AperiodicRandomFields

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem integral_Icc_fourierChar1D (k : ℤ) :
    (∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  split_ifs with hk
  · subst hk
    simp [intervalIntegral.integral_const]
  · have hc : (-Complex.I * (k : ℂ)) ≠ 0 := by
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hfun :
        (fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ))) =
          fun θ : ℝ ↦ Complex.exp ((-Complex.I * (k : ℂ)) * (θ : ℂ)) := by
      funext θ
      congr 1
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have hexp :
        Complex.exp ((-Complex.I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-k, ?_⟩
      push_cast
      ring
    rw [hexp]
    simp

/-- **Multidimensional Fourier character orthogonality on $\mathbb{T}^d = [0, 2\pi]^d$.**
For any integer lag $t \in \mathbb{Z}^d$,
$\int_{\mathbb{T}^d} e^{-j\langle \vartheta, t \rangle}\,\mathrm{d}\vartheta = (2\pi)^d$ if
$t = 0$ and $0$ otherwise. -/
theorem integral_torusBox_fourierChar {d : ℕ} (t : Fin d → ℤ) :
    (∫ θ in TorusBox d,
        Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ))) =
      if t = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  have hprod :
      (fun θ : Fin d → ℝ ↦
          Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ))) =
        fun θ : Fin d → ℝ ↦
          ∏ l : Fin d, Complex.exp (-Complex.I * (θ l : ℂ) * (t l : ℂ)) := by
    funext θ
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    congr 1
    ring
  rw [hprod, torusBox_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (l : Fin d) (x : ℝ) ↦ Complex.exp (-Complex.I * (x : ℂ) * (t l : ℂ)))]
  simp_rw [integral_Icc_fourierChar1D]
  split_ifs with ht
  · subst ht
    simp
  · have hex : ∃ l : Fin d, t l ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (funext h)
    rcases hex with ⟨l, hl⟩
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    simp [hl]

omit [DecidableEq m] in
/-- **Aperiodic lag-zero Fourier inversion on $\mathbb{T}^d$** (`optMEDF.tex:203, 209-210`):
for any $\ell_1$-summable covariance sequence $R : \mathbb{Z}^d \to \mathbb{C}^{m \times m}$,
the normalized torus integral of $\mathrm{Re}\,\mathrm{tr}(\Phi(e^{j\vartheta}))$ recovers
$\mathrm{Re}\,\mathrm{tr}(R_0)$. -/
theorem torusIntegral_fourierSeriesZd_trace_re {d : ℕ}
    (R : (Fin d → ℤ) → Matrix m m ℂ)
    (hR : ∀ i j : m, Summable (fun t : Fin d → ℤ ↦ ‖R t i j‖)) :
    torusIntegral d (fun θ ↦ (fourierSeriesZd R θ).trace.re) = (R 0).trace.re := by
  have hvol_pos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hnorm_exp : ∀ (θ : Fin d → ℝ) (t : Fin d → ℤ),
      ‖Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ))‖ = 1 := by
    intro θ t
    have harg :
        -Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ) =
          ((-∑ l : Fin d, θ l * (t l : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hsum_entry : ∀ (θ : Fin d → ℝ) (i j : m),
      Summable (fun t : Fin d → ℤ ↦
        Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i j) := by
    intro θ i j
    refine Summable.of_norm ?_
    simpa only [norm_mul, hnorm_exp, one_mul] using hR i j
  have hdiag_eq : ∀ (θ : Fin d → ℝ) (i : m),
      fourierSeriesZd R θ i i =
        ∑' t : Fin d → ℤ,
          Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i := by
    intro θ i
    rw [fourierSeriesZd_def]
    have hsum_mat :
        Summable (fun t : Fin d → ℤ ↦
          Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t) := by
      change Summable (fun t : Fin d → ℤ ↦
        fun a b : m ↦ Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t a b)
      rw [Pi.summable]
      intro a
      rw [Pi.summable]
      intro b
      exact hsum_entry θ a b
    have h1 :
        HasSum (fun t : Fin d → ℤ ↦
          (Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t) i)
          ((∑' t : Fin d → ℤ,
            Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t) i) :=
      Pi.hasSum.mp hsum_mat.hasSum i
    have h2 :
        HasSum (fun t : Fin d → ℤ ↦
          (Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t) i i)
          ((∑' t : Fin d → ℤ,
            Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t) i i) :=
      Pi.hasSum.mp h1 i
    simpa only [Matrix.smul_apply, smul_eq_mul] using h2.tsum_eq.symm
  have hdiag_int : ∀ i : m,
      (∫ θ in TorusBox d, fourierSeriesZd R θ i i) = ((2 * Real.pi) ^ d : ℂ) * R 0 i i := by
    intro i
    simp_rw [hdiag_eq _ i]
    have hF_int : ∀ t : Fin d → ℤ,
        IntegrableOn
          (fun θ : Fin d → ℝ ↦
            Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i)
          (TorusBox d) := by
      intro t
      exact (by fun_prop : Continuous fun θ : Fin d → ℝ ↦
        Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i).continuousOn
        |>.integrableOn_compact (isCompact_torusBox d)
    have hF_sum :
        Summable (fun t : Fin d → ℤ ↦
          ∫ θ in TorusBox d,
            ‖Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i‖) := by
      have hterm : ∀ t : Fin d → ℤ,
          (∫ θ in TorusBox d,
            ‖Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i‖) =
            (2 * Real.pi) ^ d * ‖R t i i‖ := by
        intro t
        simp only [norm_mul, hnorm_exp, one_mul, MeasureTheory.setIntegral_const, smul_eq_mul,
          volume_real_torusBox]
      simp_rw [hterm]
      exact (hR i i).mul_left _
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm_int : ∀ t : Fin d → ℤ,
        (∫ θ in TorusBox d,
          Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i) =
          if t = 0 then ((2 * Real.pi) ^ d : ℂ) * R 0 i i else 0 := by
      intro t
      rw [MeasureTheory.integral_mul_const, integral_torusBox_fourierChar]
      split_ifs with ht
      · subst ht; rfl
      · simp
    simp_rw [hterm_int]
    simp
  have hdiag_comp_integrable : ∀ i : m,
      IntegrableOn (fun θ : Fin d → ℝ ↦ fourierSeriesZd R θ i i) (TorusBox d) := by
    intro i
    refine IntegrableOn.of_bound
      (by rw [volume_torusBox]; exact ENNReal.ofReal_lt_top) ?_ (∑' t, ‖R t i i‖) ?_
    · have hfn :
          (fun θ : Fin d → ℝ ↦ fourierSeriesZd R θ i i) =
            fun θ ↦ ∑' t : Fin d → ℤ,
              Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i :=
        funext fun θ ↦ hdiag_eq θ i
      rw [hfn]
      exact AEStronglyMeasurable.tsum fun t ↦ (Continuous.aestronglyMeasurable (by fun_prop))
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      rw [hdiag_eq θ i]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
      · simpa only [norm_mul, hnorm_exp, one_mul] using hR i i
      · simp only [norm_mul, hnorm_exp, one_mul]
  have hdiag_integrable : ∀ i : m,
      IntegrableOn (fun θ : Fin d → ℝ ↦ (fourierSeriesZd R θ i i).re) (TorusBox d) :=
    fun i ↦ Complex.reCLM.integrable_comp (hdiag_comp_integrable i)
  rw [torusIntegral_def]
  have htr_re : ∀ θ : Fin d → ℝ,
      (fourierSeriesZd R θ).trace.re = ∑ i : m, (fourierSeriesZd R θ i i).re := by
    intro θ
    simp [Matrix.trace]
  simp_rw [htr_re]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hdiag_integrable i]
  have hre_int : ∀ i : m,
      (∫ θ in TorusBox d, (fourierSeriesZd R θ i i).re) =
        ((2 * Real.pi) ^ d) * (R 0 i i).re := by
    intro i
    have h := congrArg Complex.re (hdiag_int i)
    rw [← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hdiag_comp_integrable i)] at h
    have hcast : ((2 * (Real.pi : ℂ)) ^ d) = (((2 * Real.pi) ^ d : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul] at h
    simpa [Complex.reCLM_apply] using h
  simp_rw [hre_int, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
  simp [Matrix.trace]

omit [DecidableEq m] in
/-- Discrepancy covariance trace identity: for any joint covariance blocks $R_x, R_y, R_{xy}$ with
$R_{yx} = R_{xy}^*$,
$\mathrm{Re}\,\mathrm{tr}(R_x + R_y - R_{xy} - R_{yx}) =
\mathrm{matrixOtpCost}\,R_x\,R_y\,R_{xy}$. -/
theorem discrepancy_trace_eq_matrixOtpCost (Rx Ry Rxy : Matrix m m ℂ) :
    (Rx + Ry - Rxy - Rxyᴴ).trace.re = matrixOtpCost Rx Ry Rxy := by
  rw [matrixOtpCost_def, RCLike.re_eq_complex_re]

omit [DecidableEq m] in
/-- Repaired filtered discrepancy covariance trace identity: for a left-acting filter transfer
matrix $H$ with true spectral weight $\Omega = H^* H$ (`filterWeightMatrix H`),
$\mathrm{Re}\,\mathrm{tr}(H (\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*) H^*) =
\mathrm{matrixWeightedOtpCost}\,\Omega\,\Phi_x\,\Phi_y\,\Phi_{xy}$. -/
theorem filtered_discrepancy_trace_eq_matrixWeightedOtpCost (H Φx Φy Φxy : Matrix m m ℂ) :
    (H * (Φx + Φy - Φxy - Φxyᴴ) * Hᴴ).trace.re =
      matrixWeightedOtpCost (filterWeightMatrix H) Φx Φy Φxy := by
  rw [matrixWeightedOtpCost_def, filterWeightMatrix_def,
    Matrix.trace_mul_cycle H (Φx + Φy - Φxy - Φxyᴴ) Hᴴ, RCLike.re_eq_complex_re]

/-- Case-1 counterexample to the literal filter weight $\Omega = H H^*$ in the source paper.
There exist an invertible real filter matrix $H \in \mathbb{C}^{2 \times 2}$ and positive-definite
marginal spectral densities $\Phi_x, \Phi_y \in \mathbb{C}^{2 \times 2}$ with admissible
cross-spectral density $\Phi_{xy} = 0$ such that the filtered discrepancy trace
$\mathrm{Re}\,\mathrm{tr}(H (\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*) H^*)$ differs from
$\mathrm{Re}\,\mathrm{tr}((H H^*)(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*))$ ($7 \neq 8$),
showing that the correct weight for left filtering is $\Omega = H^* H$. -/
theorem paper_literal_filter_weight_counterexample :
    ∃ (H Φx Φy Φxy : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit H ∧ Φx.PosDef ∧ Φy.PosDef ∧ IsAdmissibleCrossPSD Φx Φy Φxy ∧
      (H * (Φx + Φy - Φxy - Φxyᴴ) * Hᴴ).trace.re ≠
        matrixWeightedOtpCost (H * Hᴴ) Φx Φy Φxy := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
  let Φx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 1]
  let Φy : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Φxy : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hH : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : H.det = 1 := by simp [H, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  have hΦx : Φx.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hΦy : Φy.PosDef := Matrix.PosDef.one
  have hAdm : IsAdmissibleCrossPSD Φx Φy Φxy :=
    isAdmissibleCrossPSD_zero hΦx.posSemidef hΦy.posSemidef
  refine ⟨H, Φx, Φy, Φxy, hH, hΦx, hΦy, hAdm, ?_⟩
  have hlhs : (H * (Φx + Φy - Φxy - Φxyᴴ) * Hᴴ).trace.re = 7 := by
    simp [H, Φx, Φy, Φxy, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hrhs : matrixWeightedOtpCost (H * Hᴴ) Φx Φy Φxy = 8 := by
    simp [matrixWeightedOtpCost_def, H, Φx, Φy, Φxy, Matrix.trace, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- Admissibility of an aperiodic cross-power-spectral-density field
$\Phi_{xy} : \mathbb{T}^d \to \mathbb{C}^{m \times m}$ with respect to marginal spectral densities
$\Phi_x, \Phi_y$ and weight $\Omega$ on $\mathbb{T}^d = [0, 2\pi]^d$. -/
def IsAdmissibleAperiodicCrossPSD (d : ℕ)
    (Ω Φx Φy Φxy : (Fin d → ℝ) → Matrix m m ℂ) : Prop :=
  (∀ θ ∈ TorusBox d, IsAdmissibleCrossPSD (Φx θ) (Φy θ) (Φxy θ)) ∧
    IntegrableOn (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy θ)) (TorusBox d)

omit [DecidableEq m] in
/-- Definitional expansion of `IsAdmissibleAperiodicCrossPSD`. -/
theorem isAdmissibleAperiodicCrossPSD_def (d : ℕ)
    (Ω Φx Φy Φxy : (Fin d → ℝ) → Matrix m m ℂ) :
    IsAdmissibleAperiodicCrossPSD d Ω Φx Φy Φxy =
      ((∀ θ ∈ TorusBox d, IsAdmissibleCrossPSD (Φx θ) (Φy θ) (Φxy θ)) ∧
        IntegrableOn (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy θ))
          (TorusBox d)) := by rfl

/-- Aperiodic unweighted spectral transport cost on $\mathbb{T}^d$:
$\mathrm{tr}\int_{\mathbb{T}^d} (\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*)\,\mathrm{d}\mu$. -/
def aperiodicOtpCost (d : ℕ) (Φx Φy Φxy : (Fin d → ℝ) → Matrix m m ℂ) : ℝ :=
  torusIntegral d (fun θ ↦ matrixOtpCost (Φx θ) (Φy θ) (Φxy θ))

omit [DecidableEq m] in
/-- Definitional expansion of `aperiodicOtpCost`. -/
theorem aperiodicOtpCost_def (d : ℕ) (Φx Φy Φxy : (Fin d → ℝ) → Matrix m m ℂ) :
    aperiodicOtpCost d Φx Φy Φxy =
      torusIntegral d (fun θ ↦ matrixOtpCost (Φx θ) (Φy θ) (Φxy θ)) := by rfl

/-- Aperiodic $\Omega$-weighted spectral transport cost on $\mathbb{T}^d$:
$\mathrm{tr}\int_{\mathbb{T}^d} \Omega(\Phi_x + \Phi_y - \Phi_{xy} - \Phi_{xy}^*)\,\mathrm{d}\mu$.
-/
def aperiodicWeightedOtpCost (d : ℕ)
    (Ω Φx Φy Φxy : (Fin d → ℝ) → Matrix m m ℂ) : ℝ :=
  torusIntegral d (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy θ))

omit [DecidableEq m] in
/-- Definitional expansion of `aperiodicWeightedOtpCost`. -/
theorem aperiodicWeightedOtpCost_def (d : ℕ)
    (Ω Φx Φy Φxy : (Fin d → ℝ) → Matrix m m ℂ) :
    aperiodicWeightedOtpCost d Ω Φx Φy Φxy =
      torusIntegral d (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy θ)) := by rfl

/-- With constant unit weight $\Omega(\vartheta) = I$, `aperiodicWeightedOtpCost` reduces to
`aperiodicOtpCost`. -/
@[simp, grind =]
theorem aperiodicWeightedOtpCost_one (d : ℕ)
    (Φx Φy Φxy : (Fin d → ℝ) → Matrix m m ℂ) :
    aperiodicWeightedOtpCost d (fun _ ↦ 1) Φx Φy Φxy = aperiodicOtpCost d Φx Φy Φxy := by
  simp [aperiodicWeightedOtpCost_def, aperiodicOtpCost_def]

/-- Squared classical Hellinger distance between multivariate multidimensional spectral densities
on $\mathbb{T}^d$:
$\mathrm{tr}\int_{\mathbb{T}^d}
(\Phi_x + \Phi_y - 2(\Phi_y^{1/2}\Phi_x\Phi_y^{1/2})^{1/2})\,\mathrm{d}\mu$. -/
def aperiodicHellingerDistSq (d : ℕ) (Φx Φy : (Fin d → ℝ) → Matrix m m ℂ) : ℝ :=
  torusIntegral d (fun θ ↦ matrixHellingerDistSq (Φx θ) (Φy θ))

/-- Definitional expansion of `aperiodicHellingerDistSq`. -/
theorem aperiodicHellingerDistSq_def (d : ℕ) (Φx Φy : (Fin d → ℝ) → Matrix m m ℂ) :
    aperiodicHellingerDistSq d Φx Φy =
      torusIntegral d (fun θ ↦ matrixHellingerDistSq (Φx θ) (Φy θ)) := by rfl

/-- Squared $\Omega$-weighted Hellinger distance between multivariate multidimensional spectral
densities on $\mathbb{T}^d$:
$\mathrm{tr}\int_{\mathbb{T}^d}
(\Omega\Phi_x + \Omega\Phi_y - 2(\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2})^{1/2})\,\mathrm{d}\mu$.
-/
def aperiodicWeightedHellingerDistSq (d : ℕ)
    (Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ) : ℝ :=
  torusIntegral d (fun θ ↦ matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ))

/-- Definitional expansion of `aperiodicWeightedHellingerDistSq`. -/
theorem aperiodicWeightedHellingerDistSq_def (d : ℕ)
    (Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ) :
    aperiodicWeightedHellingerDistSq d Ω Φx Φy =
      torusIntegral d (fun θ ↦ matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ)) := by rfl

/-- With constant unit weight $\Omega(\vartheta) = I$, `aperiodicWeightedHellingerDistSq` reduces
to `aperiodicHellingerDistSq`. -/
@[simp, grind =]
theorem aperiodicWeightedHellingerDistSq_one (d : ℕ)
    (Φx Φy : (Fin d → ℝ) → Matrix m m ℂ) :
    aperiodicWeightedHellingerDistSq d (fun _ ↦ 1) Φx Φy =
      aperiodicHellingerDistSq d Φx Φy := by
  simp [aperiodicWeightedHellingerDistSq_def, aperiodicHellingerDistSq_def]

/-- Schur-complement equivalence for the aperiodic weighted optimal transport problem on
$\mathbb{T}^d$ (`optMEDF.tex:217, 227`): when $\Phi_y(\vartheta) > 0$ on $\mathbb{T}^d$,
block positive-semidefiniteness $\begin{bmatrix} \Phi_x & \Phi_{xy} \\ \Phi_{xy}^* & \Phi_y
\end{bmatrix} \ge 0$ on $\mathbb{T}^d$ is equivalent to the Schur-complement constraint
$\Phi_x(\vartheta) - \Phi_{xy}(\vartheta)\Phi_y(\vartheta)^{-1}\Phi_{xy}(\vartheta)^* \ge 0$ on
$\mathbb{T}^d$. -/
theorem isAdmissibleAperiodicCrossPSD_iff_schur {d : ℕ}
    (Ω Φx : (Fin d → ℝ) → Matrix m m ℂ)
    {Φy : (Fin d → ℝ) → Matrix m m ℂ} (hΦy : ∀ θ ∈ TorusBox d, (Φy θ).PosDef)
    (Φxy : (Fin d → ℝ) → Matrix m m ℂ) :
    IsAdmissibleAperiodicCrossPSD d Ω Φx Φy Φxy ↔
      (∀ θ ∈ TorusBox d, (Φx θ - Φxy θ * (Φy θ)⁻¹ * (Φxy θ)ᴴ).PosSemidef) ∧
        IntegrableOn (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy θ))
          (TorusBox d) := by
  rw [isAdmissibleAperiodicCrossPSD_def]
  refine and_congr_left fun _ ↦ ?_
  exact ⟨fun h θ hθ ↦ (isAdmissibleCrossPSD_iff_schur (Φx θ) (hΦy θ hθ) (Φxy θ)).mp (h θ hθ),
    fun h θ hθ ↦ (isAdmissibleCrossPSD_iff_schur (Φx θ) (hΦy θ hθ) (Φxy θ)).mpr (h θ hθ)⟩

omit [Fintype m] [DecidableEq m] in
private theorem summable_fourierSeriesZd_term {d : ℕ}
    (R : (Fin d → ℤ) → Matrix m m ℂ)
    (hR : ∀ i j : m, Summable (fun t : Fin d → ℤ ↦ ‖R t i j‖))
    (θ : Fin d → ℝ) :
    Summable (fun t : Fin d → ℤ ↦
      Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • R t) := by
  have hnorm_exp : ∀ t : Fin d → ℤ,
      ‖Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ))‖ = 1 := by
    intro t
    have harg :
        -Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ) =
          ((-∑ l : Fin d, θ l * (t l : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  change Summable (fun t : Fin d → ℤ ↦
    fun a b : m ↦ Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t a b)
  rw [Pi.summable]; intro a
  rw [Pi.summable]; intro b
  refine Summable.of_norm ?_
  simpa only [norm_mul, hnorm_exp, one_mul] using hR a b

omit [DecidableEq m] in
private theorem integrableOn_fourierSeriesZd_trace_re {d : ℕ}
    (R : (Fin d → ℤ) → Matrix m m ℂ)
    (hR : ∀ i j : m, Summable (fun t : Fin d → ℤ ↦ ‖R t i j‖)) :
    IntegrableOn (fun θ : Fin d → ℝ ↦ (fourierSeriesZd R θ).trace.re) (TorusBox d) := by
  have hnorm_exp : ∀ (θ : Fin d → ℝ) (t : Fin d → ℤ),
      ‖Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ))‖ = 1 := by
    intro θ t
    have harg :
        -Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ) =
          ((-∑ l : Fin d, θ l * (t l : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hdiag_eq : ∀ (θ : Fin d → ℝ) (i : m),
      fourierSeriesZd R θ i i =
        ∑' t : Fin d → ℤ,
          Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i := by
    intro θ i
    rw [fourierSeriesZd_def]
    have h1 := Pi.hasSum.mp (summable_fourierSeriesZd_term R hR θ).hasSum i
    have h2 := Pi.hasSum.mp h1 i
    simpa only [Matrix.smul_apply, smul_eq_mul] using h2.tsum_eq.symm
  have htr_eq :
      (fun θ : Fin d → ℝ ↦ (fourierSeriesZd R θ).trace.re) =
        fun θ ↦ ∑ i : m, (fourierSeriesZd R θ i i).re := by
    funext θ; simp [Matrix.trace]
  rw [htr_eq]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ ?_
  refine Complex.reCLM.integrable_comp ?_
  refine IntegrableOn.of_bound
    (by rw [volume_torusBox]; exact ENNReal.ofReal_lt_top) ?_ (∑' t, ‖R t i i‖) ?_
  · rw [show (fun θ : Fin d → ℝ ↦ fourierSeriesZd R θ i i) =
        fun θ ↦ ∑' t : Fin d → ℤ,
          Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) * R t i i
      from funext fun θ ↦ hdiag_eq θ i]
    exact AEStronglyMeasurable.tsum fun t ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [hdiag_eq θ i]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · simpa only [norm_mul, hnorm_exp, one_mul] using hR i i
    · simp only [norm_mul, hnorm_exp, one_mul]

omit [DecidableEq m] in
/-- Aperiodic discrepancy variance Parseval identity: for $\ell_1$-summable covariance fields
$R_x, R_y, R_{xy}$ on $\mathbb{Z}^d$,
$\mathrm{Re}\,\mathrm{tr}(R_{x,0} + R_{y,0} - R_{xy,0} - R_{xy,0}^*) =
\mathrm{aperiodicOtpCost}\,d\,(\mathrm{fourierSeriesZd}\,R_x)\,(\mathrm{fourierSeriesZd}\,R_y)\,
(\mathrm{fourierSeriesZd}\,R_{xy})$. -/
theorem aperiodic_discrepancy_variance_eq_aperiodicOtpCost {d : ℕ}
    (Rx Ry Rxy : (Fin d → ℤ) → Matrix m m ℂ)
    (hRx : ∀ i j : m, Summable (fun t : Fin d → ℤ ↦ ‖Rx t i j‖))
    (hRy : ∀ i j : m, Summable (fun t : Fin d → ℤ ↦ ‖Ry t i j‖))
    (hRxy : ∀ i j : m, Summable (fun t : Fin d → ℤ ↦ ‖Rxy t i j‖)) :
    (Rx 0 + Ry 0 - Rxy 0 - (Rxy 0)ᴴ).trace.re =
      aperiodicOtpCost d (fourierSeriesZd Rx) (fourierSeriesZd Ry) (fourierSeriesZd Rxy) := by
  let Rlin : (Fin d → ℤ) → Matrix m m ℂ := fun t ↦ Rx t + Ry t - Rxy t
  have hRlin : ∀ i j : m, Summable (fun t : Fin d → ℤ ↦ ‖Rlin t i j‖) := by
    intro i j
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (((hRx i j).add (hRy i j)).add (hRxy i j))
    dsimp [Rlin]
    linarith [norm_sub_le (Rx t i j + Ry t i j) (Rxy t i j), norm_add_le (Rx t i j) (Ry t i j)]
  have h0 : (Rxy 0)ᴴ.trace.re = (Rxy 0).trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have h1 :
      (Rx 0 + Ry 0 - Rxy 0 - (Rxy 0)ᴴ).trace.re = (Rlin 0).trace.re - (Rxy 0).trace.re := by
    dsimp [Rlin]
    rw [Matrix.trace_sub, Complex.sub_re, h0]
  rw [h1, ← torusIntegral_fourierSeriesZd_trace_re Rlin hRlin,
    ← torusIntegral_fourierSeriesZd_trace_re Rxy hRxy,
    ← torusIntegral_sub (integrableOn_fourierSeriesZd_trace_re Rlin hRlin)
      (integrableOn_fourierSeriesZd_trace_re Rxy hRxy),
    aperiodicOtpCost_def]
  congr 1
  funext θ
  have hlin :
      fourierSeriesZd Rlin θ =
        fourierSeriesZd Rx θ + fourierSeriesZd Ry θ - fourierSeriesZd Rxy θ := by
    rw [fourierSeriesZd_def, fourierSeriesZd_def, fourierSeriesZd_def, fourierSeriesZd_def]
    have hsmul :
        (fun t : Fin d → ℤ ↦
          Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • Rlin t) =
          fun t ↦
            (Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • Rx t +
              Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • Ry t) -
              Complex.exp (-Complex.I * ∑ l : Fin d, (θ l : ℂ) * (t l : ℂ)) • Rxy t := by
      funext t; dsimp [Rlin]; rw [smul_sub, smul_add]
    rw [hsmul, Summable.tsum_sub
        ((summable_fourierSeriesZd_term Rx hRx θ).add (summable_fourierSeriesZd_term Ry hRy θ))
        (summable_fourierSeriesZd_term Rxy hRxy θ),
      Summable.tsum_add (summable_fourierSeriesZd_term Rx hRx θ)
        (summable_fourierSeriesZd_term Ry hRy θ)]
  have hconj : ((fourierSeriesZd Rxy θ)ᴴ).trace.re = (fourierSeriesZd Rxy θ).trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  simp only [hlin, matrixOtpCost_def, RCLike.re_eq_complex_re, Matrix.trace_sub, Complex.sub_re,
    hconj]

/-- Schur-complement reformulation of the aperiodic $\Omega$-weighted optimal transport problem:
replacing block positive-semidefiniteness with the pointwise Schur-complement constraint preserves
the optimal transport infimum. -/
theorem aperiodicWeightedOtpCost_sInf_eq_schur_sInf {d : ℕ}
    (Ω Φx : (Fin d → ℝ) → Matrix m m ℂ)
    {Φy : (Fin d → ℝ) → Matrix m m ℂ} (hΦy : ∀ θ ∈ TorusBox d, (Φy θ).PosDef) :
    sInf
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        IsAdmissibleAperiodicCrossPSD d Ω Φx Φy Φxy ∧
          r = aperiodicWeightedOtpCost d Ω Φx Φy Φxy} =
    sInf
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        (∀ θ ∈ TorusBox d, (Φx θ - Φxy θ * (Φy θ)⁻¹ * (Φxy θ)ᴴ).PosSemidef) ∧
        IntegrableOn (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy θ)) (TorusBox d) ∧
          r = aperiodicWeightedOtpCost d Ω Φx Φy Φxy} := by
  congr 1
  ext r
  constructor
  · rintro ⟨Φxy, h, rfl⟩
    rcases (isAdmissibleAperiodicCrossPSD_iff_schur Ω Φx hΦy Φxy).mp h with ⟨hS, hI⟩
    exact ⟨Φxy, hS, hI, rfl⟩
  · rintro ⟨Φxy, hS, hI, rfl⟩
    exact ⟨Φxy, (isAdmissibleAperiodicCrossPSD_iff_schur Ω Φx hΦy Φxy).mpr ⟨hS, hI⟩, rfl⟩

/-- Schur-complement reformulation of the unweighted aperiodic optimal transport problem. -/
theorem aperiodicOtpCost_sInf_eq_schur_sInf {d : ℕ}
    (Φx : (Fin d → ℝ) → Matrix m m ℂ)
    {Φy : (Fin d → ℝ) → Matrix m m ℂ} (hΦy : ∀ θ ∈ TorusBox d, (Φy θ).PosDef) :
    sInf
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        IsAdmissibleAperiodicCrossPSD d (fun _ ↦ 1) Φx Φy Φxy ∧
          r = aperiodicOtpCost d Φx Φy Φxy} =
    sInf
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        (∀ θ ∈ TorusBox d, (Φx θ - Φxy θ * (Φy θ)⁻¹ * (Φxy θ)ᴴ).PosSemidef) ∧
        IntegrableOn (fun θ ↦ matrixOtpCost (Φx θ) (Φy θ) (Φxy θ)) (TorusBox d) ∧
          r = aperiodicOtpCost d Φx Φy Φxy} := by
  simpa only [aperiodicWeightedOtpCost_one, matrixWeightedOtpCost_one] using
    aperiodicWeightedOtpCost_sInf_eq_schur_sInf (fun _ ↦ 1) Φx hΦy

omit [Fintype m] [DecidableEq m] in
private theorem posSemidef_discrepancy_of_isAdmissibleCrossPSD [Finite m]
    {Φx Φy Φxy : Matrix m m ℂ} (hAdm : IsAdmissibleCrossPSD Φx Φy Φxy) :
    (Φx + Φy - Φxy - Φxyᴴ).PosSemidef := by
  cases nonempty_fintype m
  have hM : (Matrix.fromBlocks Φx Φxy Φxyᴴ Φy).PosSemidef :=
    (isAdmissibleCrossPSD_iff _ _ _).mp hAdm
  have hH : (Φx + Φy - Φxy - Φxyᴴ).IsHermitian := by
    have hHerm := hM.isHermitian
    rw [Matrix.isHermitian_fromBlocks_iff] at hHerm
    change (Φx + Φy - Φxy - Φxyᴴ)ᴴ = Φx + Φy - Φxy - Φxyᴴ
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hHerm.1.eq, hHerm.2.2.2.eq]
    abel
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v ↦ ?_⟩
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Sum.elim v (-v))
  rw [Matrix.star_sumElim_dotProduct_fromBlocks_mulVec] at hquad
  have heq :
      star v ⬝ᵥ Φx.mulVec v + star v ⬝ᵥ Φxy.mulVec (-v) +
          star (-v) ⬝ᵥ Φxyᴴ.mulVec v + star (-v) ⬝ᵥ Φy.mulVec (-v) =
        star v ⬝ᵥ (Φx + Φy - Φxy - Φxyᴴ).mulVec v := by
    simp only [Matrix.mulVec_neg, dotProduct_neg, star_neg, neg_dotProduct, neg_neg,
      Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
    ring
  rwa [heq] at hquad

omit [DecidableEq m] in
private theorem trace_re_nonneg_of_posSemidef {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := hA.diag_nonneg (i := i)
  exact (RCLike.nonneg_iff.mp h).1

omit [DecidableEq m] in
private theorem matrixWeightedOtpCost_nonneg
    {Ω Φx Φy Φxy : Matrix m m ℂ}
    (hΩ : Ω.PosDef) (hAdm : IsAdmissibleCrossPSD Φx Φy Φxy) :
    0 ≤ matrixWeightedOtpCost Ω Φx Φy Φxy := by
  classical
  have hD : (Φx + Φy - Φxy - Φxyᴴ).PosSemidef :=
    posSemidef_discrepancy_of_isAdmissibleCrossPSD hAdm
  have hS : (CFC.sqrt Ω * (Φx + Φy - Φxy - Φxyᴴ) * CFC.sqrt Ω).PosSemidef := by
    simpa only [conjTranspose_cfc_sqrt] using hD.mul_mul_conjTranspose_same (CFC.sqrt Ω)
  have htr : (CFC.sqrt Ω * (Φx + Φy - Φxy - Φxyᴴ) * CFC.sqrt Ω).trace =
      (Ω * (Φx + Φy - Φxy - Φxyᴴ)).trace := by
    rw [Matrix.trace_mul_cycle, cfc_sqrt_mul_self_of_posDef hΩ]
  rw [matrixWeightedOtpCost_def, RCLike.re_eq_complex_re, ← htr]
  exact trace_re_nonneg_of_posSemidef hS

private theorem matrixWeightedHellingerDistSq_nonneg
    {Ω Φx Φy : Matrix m m ℂ}
    (hΩ : Ω.PosDef) (hΦx : Φx.PosDef) (hΦy : Φy.PosDef) :
    0 ≤ matrixWeightedHellingerDistSq Ω Φx Φy := by
  rw [← matrixWeightedOtpCost_optimalCrossMatrix hΩ hΦy]
  exact matrixWeightedOtpCost_nonneg hΩ (isAdmissibleCrossPSD_optimalCrossMatrix hΩ hΦx hΦy)

private theorem trace_re_mul_le_of_le_smul_one
    {A B : Matrix m m ℂ} {C : ℝ}
    (hA : A.PosSemidef) (hB : B ≤ (C : ℂ) • (1 : Matrix m m ℂ)) :
    (A * B).trace.re ≤ C * A.trace.re := by
  have hsub : ((C : ℂ) • (1 : Matrix m m ℂ) - B).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hB)
  have hcong : (CFC.sqrt A * ((C : ℂ) • (1 : Matrix m m ℂ) - B) * CFC.sqrt A).PosSemidef := by
    simpa only [conjTranspose_cfc_sqrt] using hsub.mul_mul_conjTranspose_same (CFC.sqrt A)
  have hnonneg : 0 ≤ (CFC.sqrt A * ((C : ℂ) • (1 : Matrix m m ℂ) - B) * CFC.sqrt A).trace.re :=
    trace_re_nonneg_of_posSemidef hcong
  have htr : (CFC.sqrt A * ((C : ℂ) • (1 : Matrix m m ℂ) - B) * CFC.sqrt A).trace =
      (C : ℂ) * A.trace - (A * B).trace := by
    rw [Matrix.trace_mul_cycle, cfc_sqrt_mul_self_of_posSemidef hA, mul_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [htr, Complex.sub_re, Complex.re_ofReal_mul] at hnonneg
  linarith

private theorem trace_re_le_of_le_smul_one
    {A : Matrix m m ℂ} {C : ℝ} (hA : A ≤ (C : ℂ) • (1 : Matrix m m ℂ)) :
    A.trace.re ≤ C * (Fintype.card m : ℝ) := by
  have h := trace_re_mul_le_of_le_smul_one (A := (1 : Matrix m m ℂ)) Matrix.PosSemidef.one hA
  rw [Matrix.one_mul, Matrix.trace_one] at h
  simpa using h

omit [DecidableEq m] in
private theorem aemeasurable_matrix_mul {d : ℕ} {A B : (Fin d → ℝ) → Matrix m m ℂ}
    (hA : AEMeasurable A (volume.restrict (TorusBox d)))
    (hB : AEMeasurable B (volume.restrict (TorusBox d))) :
    AEMeasurable (fun θ ↦ A θ * B θ) (volume.restrict (TorusBox d)) := by
  refine AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ ?_
  have heq : (fun θ ↦ (A θ * B θ) i j) = fun θ ↦ ∑ k : m, A θ i k * B θ k j := by
    funext θ; simp [Matrix.mul_apply]
  rw [heq]
  exact Finset.aemeasurable_fun_sum _ fun k _ ↦
    (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp_aemeasurable hA).mul
      (((measurable_pi_apply j).comp (measurable_pi_apply k)).comp_aemeasurable hB)

omit [Fintype m] [DecidableEq m] in
private theorem aemeasurable_matrix_add [Countable m] {d : ℕ} {A B : (Fin d → ℝ) → Matrix m m ℂ}
    (hA : AEMeasurable A (volume.restrict (TorusBox d)))
    (hB : AEMeasurable B (volume.restrict (TorusBox d))) :
    AEMeasurable (fun θ ↦ A θ + B θ) (volume.restrict (TorusBox d)) :=
  AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable hA).add
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable hB)

omit [Fintype m] [DecidableEq m] in
private theorem aemeasurable_matrix_sub [Countable m] {d : ℕ} {A B : (Fin d → ℝ) → Matrix m m ℂ}
    (hA : AEMeasurable A (volume.restrict (TorusBox d)))
    (hB : AEMeasurable B (volume.restrict (TorusBox d))) :
    AEMeasurable (fun θ ↦ A θ - B θ) (volume.restrict (TorusBox d)) :=
  AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable hA).sub
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable hB)

omit [Fintype m] [DecidableEq m] in
private theorem aemeasurable_matrix_const_smul [Countable m] {d : ℕ} (c : ℂ)
    {A : (Fin d → ℝ) → Matrix m m ℂ}
    (hA : AEMeasurable A (volume.restrict (TorusBox d))) :
    AEMeasurable (fun θ ↦ c • A θ) (volume.restrict (TorusBox d)) :=
  AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable hA).const_mul c

/-- For bounded coercive spectral densities $\Omega, \Phi_x, \Phi_y \in
\mathcal{S}_m^+(\mathbb{T}^d)$, the weighted Hellinger integrand
$\vartheta \mapsto d_\Omega(\Phi_x(\vartheta), \Phi_y(\vartheta))^2$ is integrable on
$\mathbb{T}^d$. -/
theorem integrableOn_matrixWeightedHellingerDistSq_of_isBoundedCoercivePSD {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΩ : IsBoundedCoercivePSD d Ω)
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    IntegrableOn
      (fun θ ↦ matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ)) (TorusBox d) := by
  have hΩ_def := (isBoundedCoercivePSD_def d Ω).mp hΩ
  have hΦx_def := (isBoundedCoercivePSD_def d Φx).mp hΦx
  have hΦy_def := (isBoundedCoercivePSD_def d Φy).mp hΦy
  have hmeas_mat : ∀ A : (Fin d → ℝ) → Matrix m m ℂ,
      (∀ i j : m, IntegrableOn (fun θ ↦ A θ i j) (TorusBox d)) →
      AEMeasurable A (volume.restrict (TorusBox d)) := fun A hA ↦
    AEMeasurable.of_eval fun i ↦
      AEMeasurable.of_eval fun j ↦ (hA i j).aestronglyMeasurable.aemeasurable
  have hmeas_Ω : AEMeasurable Ω (volume.restrict (TorusBox d)) := hmeas_mat Ω hΩ_def.1
  have hmeas_Φx : AEMeasurable Φx (volume.restrict (TorusBox d)) := hmeas_mat Φx hΦx_def.1
  have hmeas_Φy : AEMeasurable Φy (volume.restrict (TorusBox d)) := hmeas_mat Φy hΦy_def.1
  have hmeas_sqrtΦy :
      AEMeasurable (fun θ ↦ CFC.sqrt (Φy θ)) (volume.restrict (TorusBox d)) :=
    Matrix.measurable_cfc_sqrt.comp_aemeasurable hmeas_Φy
  have hmeas_sw :
      AEMeasurable (fun θ ↦ weightedSandwich (Ω θ) (Φx θ) (Φy θ))
        (volume.restrict (TorusBox d)) := by
    have h1 := aemeasurable_matrix_mul hmeas_sqrtΦy hmeas_Ω
    have h2 := aemeasurable_matrix_mul h1 hmeas_Φx
    have h3 := aemeasurable_matrix_mul h2 hmeas_Ω
    simpa only [weightedSandwich_def] using aemeasurable_matrix_mul h3 hmeas_sqrtΦy
  have hmeas_int :
      AEMeasurable (fun θ ↦ matrixWeightedHellingerIntegrand (Ω θ) (Φx θ) (Φy θ))
        (volume.restrict (TorusBox d)) := by
    have hsum := aemeasurable_matrix_add
      (aemeasurable_matrix_mul hmeas_Ω hmeas_Φx)
      (aemeasurable_matrix_mul hmeas_Ω hmeas_Φy)
    have hsq := aemeasurable_matrix_const_smul (2 : ℂ)
      (Matrix.measurable_cfc_sqrt.comp_aemeasurable hmeas_sw)
    simpa only [matrixWeightedHellingerIntegrand_def, weightedSandwich_def,
      Function.comp_apply] using aemeasurable_matrix_sub hsum hsq
  have hmeas_dist :
      AEStronglyMeasurable (fun θ ↦ matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ))
        (volume.restrict (TorusBox d)) := by
    have htr : Measurable (fun M : Matrix m m ℂ ↦ M.trace.re) :=
      Complex.continuous_re.measurable.comp <|
        Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply i)
    have hcomp : AEMeasurable
        (fun θ ↦ (matrixWeightedHellingerIntegrand (Ω θ) (Φx θ) (Φy θ)).trace.re)
        (volume.restrict (TorusBox d)) := htr.comp_aemeasurable hmeas_int
    simpa only [matrixWeightedHellingerDistSq_def, RCLike.re_eq_complex_re] using
      hcomp.aestronglyMeasurable
  rcases hΩ_def.2.2 with ⟨cΩ, CΩ, hcΩ, hleΩ, hbdΩ⟩
  rcases hΦx_def.2.2 with ⟨cx, Cx, hcx, hlex, hbdx⟩
  rcases hΦy_def.2.2 with ⟨cy, Cy, hcy, hley, hbdy⟩
  have : IsFiniteMeasure (volume.restrict (TorusBox d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_torusBox_lt_top d⟩
  refine MeasureTheory.Integrable.of_bound hmeas_dist (CΩ * (Cx + Cy) * Fintype.card m) ?_
  filter_upwards [ae_restrict_mem (measurableSet_torusBox d)] with θ hθ
  have h0 : 0 ≤ matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ) :=
    matrixWeightedHellingerDistSq_nonneg (hΩ.posDef hθ) (hΦx.posDef hθ) (hΦy.posDef hθ)
  have hle_sum :
      matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ) ≤
        (Ω θ * Φx θ).trace.re + (Ω θ * Φy θ).trace.re := by
    let S : Matrix m m ℂ := CFC.sqrt (Φy θ) * Ω θ * Φx θ * Ω θ * CFC.sqrt (Φy θ)
    rw [matrixWeightedHellingerDistSq_def, matrixWeightedHellingerIntegrand_def,
      RCLike.re_eq_complex_re, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.add_re]
    have h2 : ((2 : ℂ) * (CFC.sqrt S).trace).re = 2 * (CFC.sqrt S).trace.re := by
      have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.re_ofReal_mul]
    rw [show (2 : ℂ) * (CFC.sqrt (CFC.sqrt (Φy θ) * Ω θ * Φx θ * Ω θ * CFC.sqrt (Φy θ))).trace =
        (2 : ℂ) * (CFC.sqrt S).trace from rfl, h2]
    have hsq_nn : 0 ≤ (CFC.sqrt S).trace.re := trace_re_nonneg_of_posSemidef (posSemidef_cfc_sqrt S)
    linarith
  have htrΩ : (Ω θ).trace.re ≤ CΩ * Fintype.card m :=
    trace_re_le_of_le_smul_one (hbdΩ θ hθ).2
  have hΩx : (Ω θ * Φx θ).trace.re ≤ Cx * (Ω θ).trace.re :=
    trace_re_mul_le_of_le_smul_one (hΩ.posDef hθ).posSemidef (hbdx θ hθ).2
  have hΩy : (Ω θ * Φy θ).trace.re ≤ Cy * (Ω θ).trace.re :=
    trace_re_mul_le_of_le_smul_one (hΩ.posDef hθ).posSemidef (hbdy θ hθ).2
  have hCx_nn : 0 ≤ Cx := le_trans hcx.le hlex
  have hCy_nn : 0 ≤ Cy := le_trans hcy.le hley
  rw [Real.norm_of_nonneg h0]
  have h1 : (Ω θ * Φx θ).trace.re + (Ω θ * Φy θ).trace.re ≤ (Cx + Cy) * (Ω θ).trace.re := by
    linarith
  have h2 : (Cx + Cy) * (Ω θ).trace.re ≤ (Cx + Cy) * (CΩ * Fintype.card m) :=
    mul_le_mul_of_nonneg_left htrΩ (add_nonneg hCx_nn hCy_nn)
  linarith

/-- For bounded coercive spectral densities $\Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$,
the classical Hellinger integrand $\vartheta \mapsto d(\Phi_x(\vartheta), \Phi_y(\vartheta))^2$ is
integrable on $\mathbb{T}^d$. -/
theorem integrableOn_matrixHellingerDistSq_of_isBoundedCoercivePSD {d : ℕ}
    {Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    IntegrableOn
      (fun θ ↦ matrixHellingerDistSq (Φx θ) (Φy θ)) (TorusBox d) := by
  simpa only [matrixWeightedHellingerDistSq_one] using
    integrableOn_matrixWeightedHellingerDistSq_of_isBoundedCoercivePSD
      (isBoundedCoercivePSD_one d) hΦx hΦy

/-- Variational `IsLeast` characterization for the aperiodic $\Omega$-weighted optimal transport
problem under pointwise positive definiteness and explicit integrability of the weighted Hellinger
integrand. -/
theorem isLeast_aperiodicWeightedOtpCost_of_integrable {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΩ : ∀ θ ∈ TorusBox d, (Ω θ).PosDef)
    (hΦx : ∀ θ ∈ TorusBox d, (Φx θ).PosDef)
    (hΦy : ∀ θ ∈ TorusBox d, (Φy θ).PosDef)
    (hInt : IntegrableOn
      (fun θ ↦ matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ)) (TorusBox d)) :
    IsLeast
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        IsAdmissibleAperiodicCrossPSD d Ω Φx Φy Φxy ∧
          r = aperiodicWeightedOtpCost d Ω Φx Φy Φxy}
      (aperiodicWeightedHellingerDistSq d Ω Φx Φy) := by
  let Φxy_star : (Fin d → ℝ) → Matrix m m ℂ :=
    fun θ ↦ optimalCrossMatrix (Ω θ) (Φx θ) (Φy θ)
  have hpoint_eq : ∀ θ ∈ TorusBox d,
      matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy_star θ) =
        matrixWeightedHellingerDistSq (Ω θ) (Φx θ) (Φy θ) :=
    fun θ hθ ↦ matrixWeightedOtpCost_optimalCrossMatrix (hΩ θ hθ) (hΦy θ hθ)
  have hInt_star :
      IntegrableOn
        (fun θ ↦ matrixWeightedOtpCost (Ω θ) (Φx θ) (Φy θ) (Φxy_star θ)) (TorusBox d) :=
    hInt.congr_fun (fun θ hθ ↦ (hpoint_eq θ hθ).symm) (measurableSet_torusBox d)
  have hAdm_star : IsAdmissibleAperiodicCrossPSD d Ω Φx Φy Φxy_star :=
    ⟨fun θ hθ ↦ isAdmissibleCrossPSD_optimalCrossMatrix (hΩ θ hθ) (hΦx θ hθ) (hΦy θ hθ),
      hInt_star⟩
  have hCost_star :
      aperiodicWeightedOtpCost d Ω Φx Φy Φxy_star =
        aperiodicWeightedHellingerDistSq d Ω Φx Φy := by
    rw [aperiodicWeightedOtpCost_def, aperiodicWeightedHellingerDistSq_def,
      torusIntegral_def, torusIntegral_def]
    congr 1
    exact setIntegral_congr_fun (measurableSet_torusBox d) hpoint_eq
  refine ⟨⟨Φxy_star, hAdm_star, hCost_star.symm⟩, ?_⟩
  rintro r ⟨Φxy, ⟨hAdm, hInt_xy⟩, rfl⟩
  rw [aperiodicWeightedHellingerDistSq_def, aperiodicWeightedOtpCost_def]
  exact torusIntegral_mono hInt hInt_xy fun θ hθ ↦
    matrixWeightedHellingerDistSq_le_matrixWeightedOtpCost
      (hΩ θ hθ) (hΦx θ hθ) (hΦy θ hθ) (hAdm θ hθ)

/-- Variational `IsLeast` characterization for the aperiodic $\Omega$-weighted optimal transport
problem on $\mathbb{T}^d$ for bounded coercive spectral densities
$\Omega, \Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$. -/
theorem isLeast_aperiodicWeightedOtpCost {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΩ : IsBoundedCoercivePSD d Ω)
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    IsLeast
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        IsAdmissibleAperiodicCrossPSD d Ω Φx Φy Φxy ∧
          r = aperiodicWeightedOtpCost d Ω Φx Φy Φxy}
      (aperiodicWeightedHellingerDistSq d Ω Φx Φy) :=
  isLeast_aperiodicWeightedOtpCost_of_integrable
    (fun _ hθ ↦ hΩ.posDef hθ) (fun _ hθ ↦ hΦx.posDef hθ) (fun _ hθ ↦ hΦy.posDef hθ)
    (integrableOn_matrixWeightedHellingerDistSq_of_isBoundedCoercivePSD hΩ hΦx hΦy)

/-- Weighted Hellinger distance solution for aperiodic Gaussian random fields:
for bounded coercive spectral densities $\Omega, \Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$,
the optimal transport distance $d_\Omega(p_x, p_y)^2$ equals the weighted Hellinger distance
$\mathrm{tr}\int_{\mathbb{T}^d}
(\Omega\Phi_x + \Omega\Phi_y - 2(\Phi_y^{1/2}\Omega\Phi_x\Omega\Phi_y^{1/2})^{1/2})\,\mathrm{d}\mu$.
-/
theorem prop_2_hellinger_weighted {d : ℕ}
    {Ω Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΩ : IsBoundedCoercivePSD d Ω)
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    sInf
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        IsAdmissibleAperiodicCrossPSD d Ω Φx Φy Φxy ∧
          r = aperiodicWeightedOtpCost d Ω Φx Φy Φxy} =
      aperiodicWeightedHellingerDistSq d Ω Φx Φy :=
  (isLeast_aperiodicWeightedOtpCost hΩ hΦx hΦy).csInf_eq

/-- Variational `IsLeast` characterization for the unweighted aperiodic optimal transport problem
on $\mathbb{T}^d$ for bounded coercive spectral densities
$\Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$. -/
theorem isLeast_aperiodicOtpCost {d : ℕ}
    {Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    IsLeast
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        IsAdmissibleAperiodicCrossPSD d (fun _ ↦ 1) Φx Φy Φxy ∧
          r = aperiodicOtpCost d Φx Φy Φxy}
      (aperiodicHellingerDistSq d Φx Φy) := by
  simpa only [aperiodicWeightedOtpCost_one, aperiodicWeightedHellingerDistSq_one] using
    isLeast_aperiodicWeightedOtpCost (isBoundedCoercivePSD_one d) hΦx hΦy

/-- Classical Hellinger distance solution for aperiodic Gaussian random fields:
for bounded coercive spectral densities $\Phi_x, \Phi_y \in \mathcal{S}_m^+(\mathbb{T}^d)$, the
optimal transport distance $d(p_x, p_y)^2$ equals the Hellinger distance
$\mathrm{tr}\int_{\mathbb{T}^d}
(\Phi_x + \Phi_y - 2(\Phi_y^{1/2}\Phi_x\Phi_y^{1/2})^{1/2})\,\mathrm{d}\mu$. -/
theorem prop_1_hellinger_classical {d : ℕ}
    {Φx Φy : (Fin d → ℝ) → Matrix m m ℂ}
    (hΦx : IsBoundedCoercivePSD d Φx)
    (hΦy : IsBoundedCoercivePSD d Φy) :
    sInf
      {r : ℝ | ∃ Φxy : (Fin d → ℝ) → Matrix m m ℂ,
        IsAdmissibleAperiodicCrossPSD d (fun _ ↦ 1) Φx Φy Φxy ∧
          r = aperiodicOtpCost d Φx Φy Φxy} =
      aperiodicHellingerDistSq d Φx Φy :=
  (isLeast_aperiodicOtpCost hΦx hΦy).csInf_eq

end AperiodicRandomFields

end Papers.arxiv_2104_13707
