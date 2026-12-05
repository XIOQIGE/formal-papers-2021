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

public import Papers.arxiv_2104_13707.PeriodicOTP

/-!
# Spectral Morphing and Geodesics on the Manifold of Power Spectral Densities

This module formalizes Section III (``, `optMEDF.tex:294-312`) of `arXiv:2104.13707`
(*Optimal Transport between Gaussian random fields* by Mattia Zorzi):
1. The all-pass unitary factor $U_\Omega = \Phi_1^{-1/2}\Omega^{-1}\Phi_0^{-1/2}
   (\Phi_0^{1/2}\Omega\Phi_1\Omega\Phi_0^{1/2})^{1/2}$ and its unweighted specialization $U_I$.
2. Unitarity (the all-pass property $U_\Omega U_\Omega^* = I$ and $U_\Omega^* U_\Omega = I$).
3. The weighted Euclidean representation
   $d_\Omega(\Phi_0, \Phi_1)^2 = \mathrm{tr}\int_{\mathbb{T}^d}
   \|\Phi_0^{1/2} - \Phi_1^{1/2} U_\Omega\|_\Omega^2\,\mathrm{d}\mu$ (``) in both
   the aperiodic and periodic settings.
4. The spectral morphing geodesic
   $\Phi_\tau = [(1-\tau)\Phi_0^{1/2} + \tau\Phi_1^{1/2}U_\Omega]
   [(1-\tau)\Phi_0^{1/2} + \tau\Phi_1^{1/2}U_\Omega]^*$ (``) connecting $\Phi_0$ at
   $\tau = 0$ and $\Phi_1$ at $\tau = 1$.
5. The univariate ($m = 1$) invariance theorem $U_\Omega = U_I = I$, proving that the weighted
   and unweighted Hellinger distances define the same geodesic when $m = 1$.

## Main declarations

* `Papers.arxiv_2104_13707.allPassFactor` and
  `Papers.arxiv_2104_13707.unweightedAllPassFactor`:
  the all-pass matrix $U_\Omega = \Phi_1^{-1/2}\Omega^{-1}\Phi_0^{-1/2}
  (\Phi_0^{1/2}\Omega\Phi_1\Omega\Phi_0^{1/2})^{1/2}$ and its unweighted specialization $U_I$.
* `Papers.arxiv_2104_13707.allPassFactor_mul_conjTranspose` and
  `Papers.arxiv_2104_13707.allPassFactor_mem_unitaryGroup`:
  unitarity (all-pass property) $U_\Omega U_\Omega^* = I$ and $U_\Omega^* U_\Omega = I$.
* `Papers.arxiv_2104_13707.matrixWeightedNormSq_sub_mul_allPassFactor`,
  `Papers.arxiv_2104_13707.aperiodicWeightedHellingerDistSq_eq_torusIntegral_normSq`, and
  `Papers.arxiv_2104_13707.periodicWeightedHellingerDistSq_eq_periodicAverage_normSq`:
  weighted Euclidean representation of the weighted Hellinger distance (``).
* `Papers.arxiv_2104_13707.spectralGeodesicFactor` and
  `Papers.arxiv_2104_13707.spectralGeodesic`:
  the spectral morphing geodesic $\Phi_\tau$ connecting $\Phi_0$ and $\Phi_1$ (``).
* `Papers.arxiv_2104_13707.allPassFactor_fin_one_eq_unweightedAllPassFactor` and
  `Papers.arxiv_2104_13707.spectralGeodesic_fin_one_eq_unweighted`:
  univariate ($m = 1$) invariance $U_\Omega = U_I$ and equality of weighted and unweighted
  geodesics.

## Source correspondence

* Section III (``, `optMEDF.tex:294-312`):
  - Equation (20) (``, `optMEDF.tex:296-297`):
    `matrixWeightedNormSq_sub_mul_allPassFactor` and
    `aperiodicWeightedHellingerDistSq_eq_torusIntegral_normSq`.
  - Equation (21) (`optMEDF.tex:298-299`): `allPassFactor` and
    `allPassFactor_mul_conjTranspose`.
  - Equation (22) (``, `optMEDF.tex:300-301`): `spectralGeodesic`,
    `spectralGeodesic_zero`, `spectralGeodesic_one`, and
    `matrixWeightedNorm_spectralGeodesicFactor_sub`.
  - Equation (23) (`optMEDF.tex:303-304`): `unweightedAllPassFactor`,
    `allPassFactor_fin_one_eq_unweightedAllPassFactor`, and
    `spectralGeodesic_fin_one_eq_unweighted`.
  - Equations (24)–(25) (`optMEDF.tex:308-312`):
    `periodicWeightedHellingerDistSq_eq_periodicAverage_normSq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_13707

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Symmetry of the Weighted Hellinger Distance and All-Pass Unitary Factor $U_\Omega$ -/

section AllPassAndGeodesic

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
/-- Adjoint symmetry of `IsAdmissibleCrossPSD`:
`IsAdmissibleCrossPSD Φ₀ Φ₁ Φxy ↔ IsAdmissibleCrossPSD Φ₁ Φ₀ Φxyᴴ`. -/
theorem isAdmissibleCrossPSD_conjTranspose_iff (Φ₀ Φ₁ Φxy : Matrix m m 𝕜) :
    IsAdmissibleCrossPSD Φ₁ Φ₀ Φxyᴴ ↔ IsAdmissibleCrossPSD Φ₀ Φ₁ Φxy := by
  rw [isAdmissibleCrossPSD_iff, isAdmissibleCrossPSD_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := Matrix.PosSemidef.fromBlocks_swap h
    rwa [Matrix.conjTranspose_conjTranspose] at h'
  · rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.PosSemidef.fromBlocks_swap h

omit [DecidableEq m] in
/-- Symmetry of `matrixWeightedOtpCost`:
`matrixWeightedOtpCost Ω Φ₁ Φ₀ Φxyᴴ = matrixWeightedOtpCost Ω Φ₀ Φ₁ Φxy`. -/
theorem matrixWeightedOtpCost_conjTranspose (Ω Φ₀ Φ₁ Φxy : Matrix m m 𝕜) :
    matrixWeightedOtpCost Ω Φ₁ Φ₀ Φxyᴴ = matrixWeightedOtpCost Ω Φ₀ Φ₁ Φxy := by
  rw [matrixWeightedOtpCost_def, matrixWeightedOtpCost_def, Matrix.conjTranspose_conjTranspose]
  have h1 : Φ₁ + Φ₀ - Φxyᴴ - Φxy = Φ₀ + Φ₁ - Φxy - Φxyᴴ := by abel
  rw [h1]

/-- **Symmetry of `matrixWeightedHellingerDistSq`.** For positive-definite `Ω`, `Φ₀`, and `Φ₁`,
`matrixWeightedHellingerDistSq Ω Φ₀ Φ₁ = matrixWeightedHellingerDistSq Ω Φ₁ Φ₀`. -/
theorem matrixWeightedHellingerDistSq_comm {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    matrixWeightedHellingerDistSq Ω Φ₀ Φ₁ = matrixWeightedHellingerDistSq Ω Φ₁ Φ₀ := by
  rw [← sInf_matrixWeightedOtpCost_eq hΩ hΦ₀ hΦ₁, ← sInf_matrixWeightedOtpCost_eq hΩ hΦ₁ hΦ₀]
  congr 1
  ext r
  constructor
  · rintro ⟨Φxy, hAdm, rfl⟩
    exact ⟨Φxyᴴ, (isAdmissibleCrossPSD_conjTranspose_iff Φ₀ Φ₁ Φxy).mpr hAdm,
      (matrixWeightedOtpCost_conjTranspose Ω Φ₀ Φ₁ Φxy).symm⟩
  · rintro ⟨Φyx, hAdm, rfl⟩
    exact ⟨Φyxᴴ, (isAdmissibleCrossPSD_conjTranspose_iff Φ₁ Φ₀ Φyx).mpr hAdm,
      (matrixWeightedOtpCost_conjTranspose Ω Φ₁ Φ₀ Φyx).symm⟩

/-- The all-pass unitary matrix factor
$U_\Omega = \Phi_1^{-1/2} \Omega^{-1} \Phi_0^{-1/2}
(\Phi_0^{1/2}\Omega\Phi_1\Omega\Phi_0^{1/2})^{1/2}$
from Section III (`optMEDF.tex:298, 312`). -/
def allPassFactor (Ω Φ₀ Φ₁ : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  (CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt (weightedSandwich Ω Φ₁ Φ₀)

/-- Definitional expansion of `allPassFactor`. -/
theorem allPassFactor_def (Ω Φ₀ Φ₁ : Matrix m m 𝕜) :
    allPassFactor Ω Φ₀ Φ₁ =
      (CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt (weightedSandwich Ω Φ₁ Φ₀) := by rfl

/-- The unweighted all-pass unitary matrix factor
$U_I = \Phi_1^{-1/2} \Phi_0^{-1/2} (\Phi_0^{1/2}\Phi_1\Phi_0^{1/2})^{1/2}$
corresponding to $\Omega = I$ (`optMEDF.tex:303`). -/
def unweightedAllPassFactor (Φ₀ Φ₁ : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  (CFC.sqrt Φ₁)⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt (CFC.sqrt Φ₀ * Φ₁ * CFC.sqrt Φ₀)

/-- Definitional expansion of `unweightedAllPassFactor`. -/
theorem unweightedAllPassFactor_def (Φ₀ Φ₁ : Matrix m m 𝕜) :
    unweightedAllPassFactor Φ₀ Φ₁ =
      (CFC.sqrt Φ₁)⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt (CFC.sqrt Φ₀ * Φ₁ * CFC.sqrt Φ₀) := by rfl

/-- With weight `Ω = 1`, `allPassFactor 1 Φ₀ Φ₁` reduces to `unweightedAllPassFactor Φ₀ Φ₁`. -/
@[simp, grind =]
theorem allPassFactor_one (Φ₀ Φ₁ : Matrix m m 𝕜) :
    allPassFactor 1 Φ₀ Φ₁ = unweightedAllPassFactor Φ₀ Φ₁ := by
  simp [allPassFactor_def, unweightedAllPassFactor_def]

/-- **All-pass property $U_\Omega U_\Omega^* = I$** (`optMEDF.tex:299, 311`):
for positive-definite `Ω`, `Φ₀`, and `Φ₁`,
`allPassFactor Ω Φ₀ Φ₁ * (allPassFactor Ω Φ₀ Φ₁)ᴴ = 1`. -/
theorem allPassFactor_mul_conjTranspose {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    allPassFactor Ω Φ₀ Φ₁ * (allPassFactor Ω Φ₀ Φ₁)ᴴ = 1 := by
  let P := weightedSandwich Ω Φ₁ Φ₀
  have hP_psd : P.PosSemidef := posSemidef_weightedSandwich hΩ.isHermitian hΦ₁.posSemidef Φ₀
  have hΩ_inv : Ω⁻¹ * Ω = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hΩ_inv_r : Ω * Ω⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hΩinvH : (Ω⁻¹)ᴴ = Ω⁻¹ := hΩ.inv.isHermitian.eq
  rw [allPassFactor_def]
  change ((CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt P) *
    ((CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt P)ᴴ = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_cfc_sqrt, conjTranspose_inv_cfc_sqrt_of_posDef hΦ₀, hΩinvH,
    conjTranspose_inv_cfc_sqrt_of_posDef hΦ₁]
  have hmid :
      ((CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt P) *
          (CFC.sqrt P * ((CFC.sqrt Φ₀)⁻¹ * (Ω⁻¹ * (CFC.sqrt Φ₁)⁻¹))) =
        (CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * (CFC.sqrt P * CFC.sqrt P) *
          (CFC.sqrt Φ₀)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₁)⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hmid, cfc_sqrt_mul_self_of_posSemidef hP_psd]
  dsimp [P]
  rw [weightedSandwich_def]
  calc
    (CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ *
        (CFC.sqrt Φ₀ * Ω * Φ₁ * Ω * CFC.sqrt Φ₀) *
        (CFC.sqrt Φ₀)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₁)⁻¹
      = (CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * ((CFC.sqrt Φ₀)⁻¹ * CFC.sqrt Φ₀) * Ω * Φ₁ * Ω *
          (CFC.sqrt Φ₀ * (CFC.sqrt Φ₀)⁻¹) * Ω⁻¹ * (CFC.sqrt Φ₁)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt Φ₁)⁻¹ * (Ω⁻¹ * Ω) * Φ₁ * (Ω * Ω⁻¹) * (CFC.sqrt Φ₁)⁻¹ := by
        rw [inv_mul_cfc_sqrt_of_posDef hΦ₀, cfc_sqrt_mul_inv_of_posDef hΦ₀]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (CFC.sqrt Φ₁)⁻¹ * Φ₁ * (CFC.sqrt Φ₁)⁻¹ := by
        rw [hΩ_inv, hΩ_inv_r, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := inv_cfc_sqrt_mul_mul_inv_cfc_sqrt_of_posDef hΦ₁

/-- Left unitarity $U_\Omega^* U_\Omega = I$ for positive-definite `Ω`, `Φ₀`, and `Φ₁`. -/
theorem conjTranspose_mul_allPassFactor {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    (allPassFactor Ω Φ₀ Φ₁)ᴴ * allPassFactor Ω Φ₀ Φ₁ = 1 := by
  have h1 := allPassFactor_mul_conjTranspose hΩ hΦ₀ hΦ₁
  have hdet : IsUnit (allPassFactor Ω Φ₀ Φ₁).det := by
    have hmul : (allPassFactor Ω Φ₀ Φ₁).det * (allPassFactor Ω Φ₀ Φ₁)ᴴ.det = 1 := by
      rw [← Matrix.det_mul, h1, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)
  have hinv : (allPassFactor Ω Φ₀ Φ₁)ᴴ = (allPassFactor Ω Φ₀ Φ₁)⁻¹ := by
    calc
      (allPassFactor Ω Φ₀ Φ₁)ᴴ
        = (allPassFactor Ω Φ₀ Φ₁)⁻¹ * allPassFactor Ω Φ₀ Φ₁ * (allPassFactor Ω Φ₀ Φ₁)ᴴ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (allPassFactor Ω Φ₀ Φ₁)⁻¹ := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [hinv, Matrix.nonsing_inv_mul _ hdet]

/-- `allPassFactor Ω Φ₀ Φ₁` belongs to `Matrix.unitaryGroup m 𝕜` for positive-definite
`Ω`, `Φ₀`, and `Φ₁`. -/
theorem allPassFactor_mem_unitaryGroup {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    allPassFactor Ω Φ₀ Φ₁ ∈ Matrix.unitaryGroup m 𝕜 :=
  ⟨conjTranspose_mul_allPassFactor hΩ hΦ₀ hΦ₁, allPassFactor_mul_conjTranspose hΩ hΦ₀ hΦ₁⟩

/-- Weighted Euclidean norm identity: for positive-definite `Ω`, `Φ₀`, and `Φ₁`,
$\|\Phi_0^{1/2} - \Phi_1^{1/2} U_\Omega\|_\Omega^2 =
\mathrm{Re}\,\mathrm{tr}(\Omega\Phi_0 + \Omega\Phi_1 -
2(\Phi_0^{1/2}\Omega\Phi_1\Omega\Phi_0^{1/2})^{1/2})$. -/
theorem matrixWeightedNormSq_sub_mul_allPassFactor {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    matrixWeightedNormSq Ω (CFC.sqrt Φ₀ - CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁) =
      matrixWeightedHellingerDistSq Ω Φ₁ Φ₀ := by
  let U := allPassFactor Ω Φ₀ Φ₁
  let P := weightedSandwich Ω Φ₁ Φ₀
  have hU : U * Uᴴ = 1 := allPassFactor_mul_conjTranspose hΩ hΦ₀ hΦ₁
  have hΩ_mul_inv : Ω * Ω⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hΩinvH : (Ω⁻¹)ᴴ = Ω⁻¹ := hΩ.inv.isHermitian.eq
  rw [matrixWeightedNormSq_eq_trace_mul_conjTranspose]
  have hexp :
      (CFC.sqrt Φ₀ - CFC.sqrt Φ₁ * U) * (CFC.sqrt Φ₀ - CFC.sqrt Φ₁ * U)ᴴ =
        Φ₀ + Φ₁ - CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀ - CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      conjTranspose_cfc_sqrt, conjTranspose_cfc_sqrt]
    calc
      (CFC.sqrt Φ₀ - CFC.sqrt Φ₁ * U) * (CFC.sqrt Φ₀ - Uᴴ * CFC.sqrt Φ₁)
        = CFC.sqrt Φ₀ * CFC.sqrt Φ₀ + CFC.sqrt Φ₁ * (U * Uᴴ) * CFC.sqrt Φ₁ -
            CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀ - CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁ := by
          noncomm_ring
      _ = Φ₀ + Φ₁ - CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀ - CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁ := by
          rw [hU, Matrix.mul_one, cfc_sqrt_mul_self_of_posDef hΦ₀,
            cfc_sqrt_mul_self_of_posDef hΦ₁]
  have htr1 :
      (Ω * (CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀)).trace = (CFC.sqrt P).trace := by
    dsimp [U, allPassFactor]
    change (Ω * (CFC.sqrt Φ₁ * ((CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt P) *
      CFC.sqrt Φ₀)).trace = (CFC.sqrt P).trace
    have h1 :
        Ω * (CFC.sqrt Φ₁ * ((CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt P) * CFC.sqrt Φ₀) =
          (Ω * (CFC.sqrt Φ₁ * (CFC.sqrt Φ₁)⁻¹) * Ω⁻¹) *
            ((CFC.sqrt Φ₀)⁻¹ * CFC.sqrt P * CFC.sqrt Φ₀) := by
      simp only [Matrix.mul_assoc]
    rw [h1, cfc_sqrt_mul_inv_of_posDef hΦ₁, Matrix.mul_one, hΩ_mul_inv, Matrix.one_mul,
      Matrix.trace_mul_cycle, cfc_sqrt_mul_inv_of_posDef hΦ₀, Matrix.one_mul]
  have htr2 :
      (Ω * (CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁)).trace = (CFC.sqrt P).trace := by
    have hconj :
        (Ω * (CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁))ᴴ =
          CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀ * Ω := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, conjTranspose_cfc_sqrt, conjTranspose_cfc_sqrt,
        hΩ.isHermitian.eq]
      simp only [Matrix.mul_assoc]
    have htr_conj :
        (Ω * (CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁)).trace =
          star (CFC.sqrt P).trace := by
      calc
        (Ω * (CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁)).trace
          = star ((Ω * (CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁))ᴴ).trace := by
            rw [Matrix.trace_conjTranspose, star_star]
        _ = star (CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀ * Ω).trace := by rw [hconj]
        _ = star (Ω * (CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀)).trace := by
            rw [Matrix.trace_mul_comm]
        _ = star (CFC.sqrt P).trace := by rw [htr1]
    have hP_real : star (CFC.sqrt P).trace = (CFC.sqrt P).trace := by
      rw [← Matrix.trace_conjTranspose, conjTranspose_cfc_sqrt]
    rw [htr_conj, hP_real]
  rw [hexp]
  have hmul :
      Ω * (Φ₀ + Φ₁ - CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀ - CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁) =
        Ω * Φ₀ + Ω * Φ₁ - Ω * (CFC.sqrt Φ₁ * U * CFC.sqrt Φ₀) -
          Ω * (CFC.sqrt Φ₀ * Uᴴ * CFC.sqrt Φ₁) := by
    noncomm_ring
  rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, htr1, htr2,
    matrixWeightedHellingerDistSq_def, matrixWeightedHellingerIntegrand_def,
    ← weightedSandwich_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    two_smul, sub_sub, add_comm (Ω * Φ₁).trace (Ω * Φ₀).trace]

/-- Symmetry-combined weighted Euclidean norm identity:
$\|\Phi_0^{1/2} - \Phi_1^{1/2} U_\Omega\|_\Omega^2 =
\mathrm{matrixWeightedHellingerDistSq}\,\Omega\,\Phi_0\,\Phi_1$. -/
theorem matrixWeightedHellingerDistSq_eq_matrixWeightedNormSq {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    matrixWeightedHellingerDistSq Ω Φ₀ Φ₁ =
      matrixWeightedNormSq Ω (CFC.sqrt Φ₀ - CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁) := by
  rw [matrixWeightedNormSq_sub_mul_allPassFactor hΩ hΦ₀ hΦ₁,
    matrixWeightedHellingerDistSq_comm hΩ hΦ₀ hΦ₁]

/-- Aperiodic weighted Hellinger distance as a weighted Euclidean distance between spectral
factors on $\mathbb{T}^d$. -/
theorem aperiodicWeightedHellingerDistSq_eq_torusIntegral_normSq {d : ℕ}
    {Ω Φ₀ Φ₁ : (Fin d → ℝ) → Matrix m m ℂ}
    (hΩ : ∀ θ ∈ TorusBox d, (Ω θ).PosDef)
    (hΦ₀ : ∀ θ ∈ TorusBox d, (Φ₀ θ).PosDef)
    (hΦ₁ : ∀ θ ∈ TorusBox d, (Φ₁ θ).PosDef) :
    aperiodicWeightedHellingerDistSq d Ω Φ₀ Φ₁ =
      torusIntegral d
        (fun θ ↦ matrixWeightedNormSq (Ω θ)
          (CFC.sqrt (Φ₀ θ) - CFC.sqrt (Φ₁ θ) * allPassFactor (Ω θ) (Φ₀ θ) (Φ₁ θ))) := by
  rw [aperiodicWeightedHellingerDistSq_def, torusIntegral_def, torusIntegral_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_torusBox d) fun θ hθ ↦ ?_
  exact matrixWeightedHellingerDistSq_eq_matrixWeightedNormSq
    (hΩ θ hθ) (hΦ₀ θ hθ) (hΦ₁ θ hθ)

/-- Periodic weighted Hellinger distance as a weighted Euclidean distance between spectral
factors on $\mathbb{Z}_{\mathbf{N}}^d$. -/
theorem periodicWeightedHellingerDistSq_eq_periodicAverage_normSq {d : ℕ}
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    {Ω Φ₀ Φ₁ : PeriodicGrid N → Matrix m m ℂ}
    (hΩ : ∀ ℓ : PeriodicGrid N, (Ω ℓ).PosDef)
    (hΦ₀ : ∀ ℓ : PeriodicGrid N, (Φ₀ ℓ).PosDef)
    (hΦ₁ : ∀ ℓ : PeriodicGrid N, (Φ₁ ℓ).PosDef) :
    periodicWeightedHellingerDistSq N Ω Φ₀ Φ₁ =
      periodicAverage N
        (fun ℓ ↦ matrixWeightedNormSq (Ω ℓ)
          (CFC.sqrt (Φ₀ ℓ) - CFC.sqrt (Φ₁ ℓ) * allPassFactor (Ω ℓ) (Φ₀ ℓ) (Φ₁ ℓ))) := by
  rw [periodicWeightedHellingerDistSq_def]
  congr 1
  ext ℓ
  exact matrixWeightedHellingerDistSq_eq_matrixWeightedNormSq (hΩ ℓ) (hΦ₀ ℓ) (hΦ₁ ℓ)

/-! ### 2. Spectral Morphing Geodesic $\Phi_\tau$ (`optMEDF.tex:300-312`) -/

/-- Spectral factor interpolation along the line segment connecting $\Phi_0^{1/2}$ and
$\Phi_1^{1/2} U_\Omega$:
$L_\tau = (1 - \tau)\Phi_0^{1/2} + \tau \Phi_1^{1/2} U_\Omega$. -/
def spectralGeodesicFactor (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ : ℝ) : Matrix m m 𝕜 :=
  (1 - τ) • CFC.sqrt Φ₀ + τ • (CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁)

/-- Definitional expansion of `spectralGeodesicFactor`. -/
theorem spectralGeodesicFactor_def (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ : ℝ) :
    spectralGeodesicFactor Ω Φ₀ Φ₁ τ =
      (1 - τ) • CFC.sqrt Φ₀ + τ • (CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁) := by rfl

/-- At $\tau = 0$, `spectralGeodesicFactor Ω Φ₀ Φ₁ 0 = CFC.sqrt Φ₀`. -/
@[simp, grind =]
theorem spectralGeodesicFactor_zero (Ω Φ₀ Φ₁ : Matrix m m 𝕜) :
    spectralGeodesicFactor Ω Φ₀ Φ₁ 0 = CFC.sqrt Φ₀ := by
  simp [spectralGeodesicFactor_def]

/-- At $\tau = 1$, `spectralGeodesicFactor Ω Φ₀ Φ₁ 1 = CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁`. -/
@[simp, grind =]
theorem spectralGeodesicFactor_one (Ω Φ₀ Φ₁ : Matrix m m 𝕜) :
    spectralGeodesicFactor Ω Φ₀ Φ₁ 1 = CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁ := by
  simp [spectralGeodesicFactor_def]

/-- Difference of spectral geodesic factors at parameters $\tau_1, \tau_2 \in \mathbb{R}$:
$L_{\tau_1} - L_{\tau_2} = (\tau_2 - \tau_1)(\Phi_0^{1/2} - \Phi_1^{1/2} U_\Omega)$. -/
theorem spectralGeodesicFactor_sub (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ₁ τ₂ : ℝ) :
    spectralGeodesicFactor Ω Φ₀ Φ₁ τ₁ - spectralGeodesicFactor Ω Φ₀ Φ₁ τ₂ =
      (τ₂ - τ₁) • (CFC.sqrt Φ₀ - CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁) := by
  rw [spectralGeodesicFactor_def, spectralGeodesicFactor_def]
  module

/-- Constant-speed geodesic property of `spectralGeodesicFactor` in the $\Omega$-weighted matrix
norm:
$\|L_{\tau_1} - L_{\tau_2}\|_\Omega =
|\tau_1 - \tau_2| \cdot \|\Phi_0^{1/2} - \Phi_1^{1/2} U_\Omega\|_\Omega$. -/
theorem matrixWeightedNorm_spectralGeodesicFactor_sub
    (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ₁ τ₂ : ℝ) :
    matrixWeightedNorm Ω
        (spectralGeodesicFactor Ω Φ₀ Φ₁ τ₁ - spectralGeodesicFactor Ω Φ₀ Φ₁ τ₂) =
      |τ₁ - τ₂| *
        matrixWeightedNorm Ω (CFC.sqrt Φ₀ - CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁) := by
  rw [spectralGeodesicFactor_sub, matrixWeightedNorm_smul, abs_sub_comm]

/-- The spectral morphing geodesic
$\Phi_\tau = [(1 - \tau)\Phi_0^{1/2} + \tau \Phi_1^{1/2} U_\Omega]
[(1 - \tau)\Phi_0^{1/2} + \tau \Phi_1^{1/2} U_\Omega]^*$
connecting $\Phi_0$ and $\Phi_1$ (`optMEDF.tex:300, 310`, ``). -/
def spectralGeodesic (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ : ℝ) : Matrix m m 𝕜 :=
  spectralGeodesicFactor Ω Φ₀ Φ₁ τ * (spectralGeodesicFactor Ω Φ₀ Φ₁ τ)ᴴ

/-- Definitional expansion of `spectralGeodesic`. -/
theorem spectralGeodesic_def (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ : ℝ) :
    spectralGeodesic Ω Φ₀ Φ₁ τ =
      spectralGeodesicFactor Ω Φ₀ Φ₁ τ * (spectralGeodesicFactor Ω Φ₀ Φ₁ τ)ᴴ := by rfl

/-- Every point $\Phi_\tau$ along the spectral morphing geodesic is positive semidefinite. -/
theorem posSemidef_spectralGeodesic (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ : ℝ) :
    (spectralGeodesic Ω Φ₀ Φ₁ τ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (spectralGeodesicFactor Ω Φ₀ Φ₁ τ)

/-- Every point $\Phi_\tau$ along the spectral morphing geodesic is Hermitian. -/
theorem isHermitian_spectralGeodesic (Ω Φ₀ Φ₁ : Matrix m m 𝕜) (τ : ℝ) :
    (spectralGeodesic Ω Φ₀ Φ₁ τ).IsHermitian :=
  (posSemidef_spectralGeodesic Ω Φ₀ Φ₁ τ).isHermitian

/-- At $\tau = 0$, the spectral morphing geodesic starts at $\Phi_0$ for positive-semidefinite
$\Phi_0$. -/
theorem spectralGeodesic_zero (Ω : Matrix m m 𝕜) {Φ₀ : Matrix m m 𝕜}
    (hΦ₀ : Φ₀.PosSemidef) (Φ₁ : Matrix m m 𝕜) :
    spectralGeodesic Ω Φ₀ Φ₁ 0 = Φ₀ := by
  rw [spectralGeodesic_def, spectralGeodesicFactor_zero, conjTranspose_cfc_sqrt,
    cfc_sqrt_mul_self_of_posSemidef hΦ₀]

/-- At $\tau = 1$, the spectral morphing geodesic reaches $\Phi_1$ for positive-definite
$\Omega, \Phi_0, \Phi_1$. -/
theorem spectralGeodesic_one {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    spectralGeodesic Ω Φ₀ Φ₁ 1 = Φ₁ := by
  rw [spectralGeodesic_def, spectralGeodesicFactor_one, Matrix.conjTranspose_mul,
    conjTranspose_cfc_sqrt]
  calc
    CFC.sqrt Φ₁ * allPassFactor Ω Φ₀ Φ₁ * ((allPassFactor Ω Φ₀ Φ₁)ᴴ * CFC.sqrt Φ₁)
      = CFC.sqrt Φ₁ * (allPassFactor Ω Φ₀ Φ₁ * (allPassFactor Ω Φ₀ Φ₁)ᴴ) * CFC.sqrt Φ₁ := by
        simp only [Matrix.mul_assoc]
    _ = Φ₁ := by
        rw [allPassFactor_mul_conjTranspose hΩ hΦ₀ hΦ₁, Matrix.mul_one,
          cfc_sqrt_mul_self_of_posDef hΦ₁]

/-- **Positive definiteness along the spectral morphing geodesic** (`optMEDF.tex:300-301`,
``): for positive-definite $\Omega, \Phi_0, \Phi_1$ and every $\tau \in [0, 1]$,
$\Phi_\tau$ lies in the open cone of positive-definite matrices. -/
theorem posDef_spectralGeodesic {Ω Φ₀ Φ₁ : Matrix m m 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (spectralGeodesic Ω Φ₀ Φ₁ τ).PosDef := by
  let L := spectralGeodesicFactor Ω Φ₀ Φ₁ τ
  have hΩ_mul_inv : Ω * Ω⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hΩ_inv_mul : Ω⁻¹ * Ω = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit)
  have hM_eq :
      CFC.sqrt Φ₀ * Ω * L =
        (1 - τ) • (CFC.sqrt Φ₀ * Ω * CFC.sqrt Φ₀) +
          τ • CFC.sqrt (weightedSandwich Ω Φ₁ Φ₀) := by
    dsimp [L]
    rw [spectralGeodesicFactor_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    congr 1
    congr 1
    rw [allPassFactor_def]
    calc
      CFC.sqrt Φ₀ * Ω *
          (CFC.sqrt Φ₁ * ((CFC.sqrt Φ₁)⁻¹ * Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ *
            CFC.sqrt (weightedSandwich Ω Φ₁ Φ₀)))
        = CFC.sqrt Φ₀ * (Ω * (CFC.sqrt Φ₁ * (CFC.sqrt Φ₁)⁻¹) * Ω⁻¹) *
            (CFC.sqrt Φ₀)⁻¹ * CFC.sqrt (weightedSandwich Ω Φ₁ Φ₀) := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt (weightedSandwich Ω Φ₁ Φ₀) := by
          rw [cfc_sqrt_mul_inv_of_posDef hΦ₁, Matrix.mul_one, hΩ_mul_inv, Matrix.mul_one,
            cfc_sqrt_mul_inv_of_posDef hΦ₀, Matrix.one_mul]
  have hA : (CFC.sqrt Φ₀ * Ω * CFC.sqrt Φ₀).PosDef := by
    have hpsd : (CFC.sqrt Φ₀ * Ω * CFC.sqrt Φ₀).PosSemidef := by
      have h1 : CFC.sqrt Φ₀ * Ω * CFC.sqrt Φ₀ = (CFC.sqrt Φ₀)ᴴ * Ω * CFC.sqrt Φ₀ := by
        rw [conjTranspose_cfc_sqrt]
      rw [h1]
      exact hΩ.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt Φ₀)
    refine hpsd.posDef_iff_isUnit.mpr ?_
    exact ((isUnit_cfc_sqrt_of_posDef hΦ₀).mul hΩ.isUnit).mul (isUnit_cfc_sqrt_of_posDef hΦ₀)
  have hB : (CFC.sqrt (weightedSandwich Ω Φ₁ Φ₀)).PosDef :=
    posDef_cfc_sqrt_of_posDef (posDef_weightedSandwich hΩ hΦ₁ hΦ₀)
  have hM_pos : (CFC.sqrt Φ₀ * Ω * L).PosDef := by
    rw [hM_eq]
    rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
    · simpa using hA
    · rw [add_comm]
      exact (hB.smul hτ_pos).add_posSemidef (hA.posSemidef.smul (sub_nonneg.mpr hτ1))
  have hL_eq : L = Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * (CFC.sqrt Φ₀ * Ω * L) := by
    calc
      L = 1 * L := (Matrix.one_mul L).symm
      _ = (Ω⁻¹ * Ω) * L := by rw [hΩ_inv_mul]
      _ = (Ω⁻¹ * (1 * Ω)) * L := by rw [Matrix.one_mul]
      _ = (Ω⁻¹ * (((CFC.sqrt Φ₀)⁻¹ * CFC.sqrt Φ₀) * Ω)) * L := by
          rw [inv_mul_cfc_sqrt_of_posDef hΦ₀]
      _ = Ω⁻¹ * (CFC.sqrt Φ₀)⁻¹ * (CFC.sqrt Φ₀ * Ω * L) := by simp only [Matrix.mul_assoc]
  have hL_unit : IsUnit L := by
    rw [hL_eq]
    exact (hΩ.inv.isUnit.mul (posDef_inv_cfc_sqrt_of_posDef hΦ₀).isUnit).mul hM_pos.isUnit
  rw [spectralGeodesic_def, ← spectralFactorDensity_def]
  exact posDef_spectralFactorDensity hL_unit

end AllPassAndGeodesic

/-! ### 3. Univariate ($m = 1$) Geodesic Invariance (`optMEDF.tex:304`) -/

section UnivariateGeodesicInvariance

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Any two $1 \times 1$ matrices over a commutative ring commute. -/
theorem matrix_fin_one_mul_comm (A B : Matrix (Fin 1) (Fin 1) 𝕜) :
    A * B = B * A := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- The product of two $1 \times 1$ positive-semidefinite matrices is positive semidefinite. -/
theorem posSemidef_mul_fin_one {A B : Matrix (Fin 1) (Fin 1) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).PosSemidef := by
  have h1 : A * B = (CFC.sqrt A)ᴴ * B * CFC.sqrt A := by
    rw [conjTranspose_cfc_sqrt, Matrix.mul_assoc, matrix_fin_one_mul_comm B (CFC.sqrt A),
      ← Matrix.mul_assoc, cfc_sqrt_mul_self_of_posSemidef hA]
  rw [h1]
  exact hB.conjTranspose_mul_mul_same (CFC.sqrt A)

/-- **Univariate all-pass identity $U_\Omega = I$** (`optMEDF.tex:304`):
when $m = 1$ (`Fin 1`), for any positive-definite $1 \times 1$ matrices $\Omega, \Phi_0, \Phi_1$,
the all-pass factor `allPassFactor Ω Φ₀ Φ₁` equals `1`. -/
theorem allPassFactor_fin_one_eq_one {Ω Φ₀ Φ₁ : Matrix (Fin 1) (Fin 1) 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    allPassFactor Ω Φ₀ Φ₁ = 1 := by
  let U := allPassFactor Ω Φ₀ Φ₁
  have hU_psd : U.PosSemidef := by
    dsimp [U, allPassFactor]
    refine posSemidef_mul_fin_one
      (posSemidef_mul_fin_one
        (posSemidef_mul_fin_one
          (posDef_inv_cfc_sqrt_of_posDef hΦ₁).posSemidef
          hΩ.inv.posSemidef)
        (posDef_inv_cfc_sqrt_of_posDef hΦ₀).posSemidef)
      (posSemidef_cfc_sqrt (weightedSandwich Ω Φ₁ Φ₀))
  have hUU : U * U = 1 * 1 := by
    calc
      U * U = U * Uᴴ := by rw [hU_psd.isHermitian.eq]
      _ = 1 := allPassFactor_mul_conjTranspose hΩ hΦ₀ hΦ₁
      _ = 1 * 1 := (Matrix.mul_one 1).symm
  exact hU_psd.sq_inj Matrix.PosSemidef.one hUU

/-- **Univariate invariance $U_\Omega = U_I$** (`optMEDF.tex:304`):
when $m = 1$ (`Fin 1`), `allPassFactor Ω Φ₀ Φ₁ = unweightedAllPassFactor Φ₀ Φ₁`. -/
theorem allPassFactor_fin_one_eq_unweightedAllPassFactor
    {Ω Φ₀ Φ₁ : Matrix (Fin 1) (Fin 1) 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) :
    allPassFactor Ω Φ₀ Φ₁ = unweightedAllPassFactor Φ₀ Φ₁ := by
  rw [← allPassFactor_one, allPassFactor_fin_one_eq_one hΩ hΦ₀ hΦ₁,
    allPassFactor_fin_one_eq_one Matrix.PosDef.one hΦ₀ hΦ₁]

/-- **Univariate geodesic invariance** (`optMEDF.tex:304`):
when $m = 1$ (`Fin 1`), the $\Omega$-weighted Hellinger distance and the classical unweighted
Hellinger distance define the exact same geodesic $\Phi_\tau$. -/
theorem spectralGeodesic_fin_one_eq_unweighted
    {Ω Φ₀ Φ₁ : Matrix (Fin 1) (Fin 1) 𝕜}
    (hΩ : Ω.PosDef) (hΦ₀ : Φ₀.PosDef) (hΦ₁ : Φ₁.PosDef) (τ : ℝ) :
    spectralGeodesic Ω Φ₀ Φ₁ τ = spectralGeodesic 1 Φ₀ Φ₁ τ := by
  simp only [spectralGeodesic_def, spectralGeodesicFactor_def,
    allPassFactor_fin_one_eq_one hΩ hΦ₀ hΦ₁,
    allPassFactor_fin_one_eq_one Matrix.PosDef.one hΦ₀ hΦ₁]

end UnivariateGeodesicInvariance

end Papers.arxiv_2104_13707
