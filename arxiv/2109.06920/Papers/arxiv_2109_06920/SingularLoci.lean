module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06920.PowerCovering
public import Papers.arxiv_2109_06920.QPolynomialRoots
public import Papers.arxiv_2109_06920.SliceDecomposition

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Papers.arxiv_2109_06920.CoveringHelpers

/-!
# Power Formula for Slice Functions, Singular Loci, and Slice Consequences

Section 4 (`\label{secpower}`, Remark `\label{remAMPA}`, lines 657--667; Remark
`\label{remomegaslice}`; singular cones, Proposition `\label{propsing}`,
Remark 4.5, and Corollary 4.6) of A. Altavilla and S. Mongodi, *Slice regular
functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`):

* Stem and slice representations of $k$-th $\star$-powers via `p0Poly` and `p1Poly` (`stemP0`,
  `stemP1`, `sliceStarPow_eq_p0Poly_add_p1Poly_mul_vec`, `sliceSymmetrize_sliceStarPow_eq_pow`).
* Slice-function characterizations of membership in `omegaPrime`, `omegaPrimeK`, `omegaTilde`, and
  `omegaPaper` (`mem_omegaPrime_iff_vecSymmetrize_ne_zero`, `mem_omegaPrimeK_iff_slice`,
  `mem_omegaTilde_iff_slice`, `mem_omegaPaper_iff_slice`).
* Singular cones $V_\alpha$ (`locusV`) and $V_\infty$ (`locusVInf`) and exact complement
  decompositions of `omegaTilde`, `omegaPaper`, `omegaPaperK`, and `omegaTildeK`.
* Action of $\sigma_k$ on the singular loci (Proposition `\label{propsing}`), repaired explicit
  formulas on $V_{-1}$ and $V_\infty$ with $k$-to-$1$ fiber counts on the punctured cones
  ($z_0 \ne 0$), and the slice-function consequences (Corollary 4.6).

## Source correspondence

`main_revised__2_.tex` (Section 4, `\label{secpower}`).

## Formalization notes

1. Remark 4.4 (`\label{remomegaslice}`) bullet 3 (`main_revised__2_.tex` line 900) characterizes
   $F(z) \in \Omega$ by $f^{\mathsf{s}}(\pi(z, I)) \ne 0$ and $f_0(\pi(z, I)) \ne 0$, omitting the
   standing requirement $f_v^{\mathsf{s}}(\pi(z, I)) \ne 0$ from $F(z) \in \Omega'$. The constant
   stem function $F \equiv 1$ gives a counterexample (`not_mem_omegaPaper_const_one_witness`).
2. Remark 4.5 (`main_revised__2_.tex` lines 992--994) states $p_0^k(z_0, \underline{z}^2) = z_0^k$,
   $p_1^{k-1}(z_0, \underline{z}^2) = z_0^{k-1}$, and $\sigma_k(z_0, \underline{z}) =
   z_0^{k-1}(z_0, \underline{z})$ on $V_{-1}$ and $V_\infty$. The exact formulas carry factors
   $2^{k-1}$ on $V_{-1}$ (`sigmaMap_eq_smul_of_mem_locusV_neg_one`) and $k$ on the vector
   coordinates on $V_\infty$ (`sigmaMap_eq_of_mem_locusVInf`), witnessed at $k = 2$ by
   `sigmaMap_locusV_neg_one_factor_witness` and `sigmaMap_locusVInf_factor_witness`. Moreover,
   the $k$-to-$1$ fiber count holds on the punctured cones $\{z_0 \ne 0\}$.
-/

public section

open Set
open scoped Polynomial Quaternion

namespace Papers.arxiv_2109_06920

/-! ### 1. Polynomial representation of $k$-th $\star$-powers on stem and slice functions -/

section StarPowerRepresentation

/-- Coordinate image of `stemPow F k z` under `phiLinearEquiv` equals
`sigmaMap k (phiLinearEquiv (F z))`. -/
theorem phiLinearEquiv_stemPow_eq_sigmaMap (k : ℕ) (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    phiLinearEquiv (stemPow F k z) = sigmaMap k (phiLinearEquiv (F z)) := by
  simpa only [stemPow_apply, phiLinearEquiv_def] using coords_pow_eq_sigmaMap k (F z)

/-- Scalar coefficient stem function
$z \mapsto p_0^k(F_0(z), \underline{F(z)}^2) \in \mathbb{H}[\mathbb{C}]$. -/
def stemP0 (k : ℕ) (F : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ ((p0Poly k (F z).re (vecSq (phiLinearEquiv (F z))) : ℂ) : ℍ[ℂ])

/-- Definitional unfolding of `stemP0`. -/
theorem stemP0_def (k : ℕ) (F : ℂ → ℍ[ℂ]) :
    stemP0 k F = fun z ↦ ((p0Poly k (F z).re (vecSq (phiLinearEquiv (F z))) : ℂ) : ℍ[ℂ]) := by rfl

@[simp, grind =]
theorem stemP0_apply (k : ℕ) (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemP0 k F z = ((p0Poly k (F z).re (vecSq (phiLinearEquiv (F z))) : ℂ) : ℍ[ℂ]) := by rfl

/-- Vector coefficient stem function
$z \mapsto p_1^{k-1}(F_0(z), \underline{F(z)}^2) \in \mathbb{H}[\mathbb{C}]$. -/
def stemP1 (k : ℕ) (F : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ ((p1Poly k (F z).re (vecSq (phiLinearEquiv (F z))) : ℂ) : ℍ[ℂ])

/-- Definitional unfolding of `stemP1`. -/
theorem stemP1_def (k : ℕ) (F : ℂ → ℍ[ℂ]) :
    stemP1 k F = fun z ↦ ((p1Poly k (F z).re (vecSq (phiLinearEquiv (F z))) : ℂ) : ℍ[ℂ]) := by rfl

@[simp, grind =]
theorem stemP1_apply (k : ℕ) (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemP1 k F z = ((p1Poly k (F z).re (vecSq (phiLinearEquiv (F z))) : ℂ) : ℍ[ℂ]) := by rfl

/-- `stemP0 k F` is a stem function whenever `F` is. -/
theorem isStemFunction_stemP0 (k : ℕ) {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (stemP0 k F) := fun z hz ↦ by
  rw [stemP0_apply, hF hz, Quaternion.re_complexConj, phiLinearEquiv_complexConj, vecSq_star,
    stemP0_apply]
  have hstar : p0Poly k ((starRingEnd ℂ) (F z).re)
      ((starRingEnd ℂ) (vecSq (phiLinearEquiv (F z)))) =
      (starRingEnd ℂ) (p0Poly k (F z).re (vecSq (phiLinearEquiv (F z)))) :=
    (map_p0Poly (starRingEnd ℂ) k _ _).symm
  rw [show star (F z).re = (starRingEnd ℂ) (F z).re from rfl,
    show star (vecSq (phiLinearEquiv (F z))) =
      (starRingEnd ℂ) (vecSq (phiLinearEquiv (F z))) from rfl, hstar]
  ext <;> simp

/-- `stemP1 k F` is a stem function whenever `F` is. -/
theorem isStemFunction_stemP1 (k : ℕ) {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (stemP1 k F) := fun z hz ↦ by
  rw [stemP1_apply, hF hz, Quaternion.re_complexConj, phiLinearEquiv_complexConj, vecSq_star,
    stemP1_apply]
  have hstar : p1Poly k ((starRingEnd ℂ) (F z).re)
      ((starRingEnd ℂ) (vecSq (phiLinearEquiv (F z)))) =
      (starRingEnd ℂ) (p1Poly k (F z).re (vecSq (phiLinearEquiv (F z)))) :=
    (map_p1Poly (starRingEnd ℂ) k _ _).symm
  rw [show star (F z).re = (starRingEnd ℂ) (F z).re from rfl,
    show star (vecSq (phiLinearEquiv (F z))) =
      (starRingEnd ℂ) (vecSq (phiLinearEquiv (F z))) from rfl, hstar]
  ext <;> simp

/-- `stemP0 k F` is slice-preserving on any set `U₀`. -/
theorem isSlicePreservingStem_stemP0 (k : ℕ) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    IsSlicePreservingStem U₀ (stemP0 k F) := fun z _ ↦
  ⟨p0Poly k (F z).re (vecSq (phiLinearEquiv (F z))), by rw [stemP0_apply]; rfl⟩

/-- `stemP1 k F` is slice-preserving on any set `U₀`. -/
theorem isSlicePreservingStem_stemP1 (k : ℕ) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    IsSlicePreservingStem U₀ (stemP1 k F) := fun z _ ↦
  ⟨p1Poly k (F z).re (vecSq (phiLinearEquiv (F z))), by rw [stemP1_apply]; rfl⟩

/-- Stem-level polynomial expansion $F(z)^k = p_0^k(F_0(z), \underline{F(z)}^2) +
p_1^{k-1}(F_0(z), \underline{F(z)}^2)\, F_v(z)$. -/
theorem stemPow_eq_stemP0_add_stemP1_mul_vec (k : ℕ) (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemPow F k z = stemP0 k F z + stemP1 k F z * stemVecPart F z := by
  have h := phiLinearEquiv_stemPow_eq_sigmaMap k F z
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [phiLinearEquiv_apply_zero, phiLinearEquiv_apply_one, phiLinearEquiv_apply_two,
    phiLinearEquiv_apply_three, sigmaMap_zero_coord, sigmaMap_one_coord, sigmaMap_two_coord,
    sigmaMap_three_coord] at h0 h1 h2 h3
  ext
  · simpa [stemP0_apply, stemP1_apply, stemVecPart_apply] using h0
  · simpa [stemP0_apply, stemP1_apply, stemVecPart_apply, mul_comm] using h1
  · simpa [stemP0_apply, stemP1_apply, stemVecPart_apply, mul_comm] using h2
  · simpa [stemP0_apply, stemP1_apply, stemVecPart_apply, mul_comm] using h3

/-- Scalar part of `stemPow F k` equals `stemP0 k F`. -/
theorem stemScalarPart_stemPow (k : ℕ) (F : ℂ → ℍ[ℂ]) :
    stemScalarPart (stemPow F k) = stemP0 k F := by
  funext z
  have h := congrFun (phiLinearEquiv_stemPow_eq_sigmaMap k F z) 0
  simp only [phiLinearEquiv_apply_zero, sigmaMap_zero_coord] at h
  rw [stemScalarPart_apply, stemP0_apply, h]

/-- Vector part of `stemPow F k` equals `stemMul (stemP1 k F) (stemVecPart F)`. -/
theorem stemVecPart_stemPow (k : ℕ) (F : ℂ → ℍ[ℂ]) :
    stemVecPart (stemPow F k) = stemMul (stemP1 k F) (stemVecPart F) := by
  funext z
  have hre : (stemPow F k z).re = p0Poly k (F z).re (vecSq (phiLinearEquiv (F z))) := by
    simpa [phiLinearEquiv_apply_zero, sigmaMap_zero_coord] using
      congrFun (phiLinearEquiv_stemPow_eq_sigmaMap k F z) 0
  rw [stemVecPart_apply, hre, ← stemP0_apply, stemPow_eq_stemP0_add_stemP1_mul_vec, stemMul_apply,
    add_sub_cancel_left]

/-- Symmetrization of a stem function `F` equals the scalar `quadNormSq (phiLinearEquiv (F z))`. -/
theorem stemSymmetrize_apply_eq_quadNormSq (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemSymmetrize F z = (quadNormSq (phiLinearEquiv (F z)) : ℍ[ℂ]) := by
  rw [stemSymmetrize_apply, Quaternion.self_mul_star, Quaternion.normSq_def', quadNormSq_def,
    vecSq_def]
  simp only [phiLinearEquiv_apply_zero, phiLinearEquiv_apply_one, phiLinearEquiv_apply_two,
    phiLinearEquiv_apply_three]
  congr 1
  ring

/-- Symmetrization of `stemVecPart F` equals the scalar `vecSq (phiLinearEquiv (F z))`. -/
theorem stemSymmetrize_stemVecPart_apply_eq_vecSq (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemSymmetrize (stemVecPart F) z = (vecSq (phiLinearEquiv (F z)) : ℍ[ℂ]) := by
  rw [stemSymmetrize_apply, Quaternion.self_mul_star, Quaternion.normSq_def', vecSq_def]
  simp only [stemVecPart_apply, Quaternion.re_sub, Quaternion.re_coe, sub_self,
    Quaternion.imI_sub, Quaternion.imI_coe, sub_zero, Quaternion.imJ_sub, Quaternion.imJ_coe,
    Quaternion.imK_sub, Quaternion.imK_coe, phiLinearEquiv_apply_one, phiLinearEquiv_apply_two,
    phiLinearEquiv_apply_three]
  congr 1
  ring

/-- Symmetrization of `stemPow F k` equals `quadNormSq (phiLinearEquiv (F z)) ^ k`. -/
theorem stemSymmetrize_stemPow (k : ℕ) (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemSymmetrize (stemPow F k) z = ((quadNormSq (phiLinearEquiv (F z)) ^ k : ℂ) : ℍ[ℂ]) := by
  rw [stemSymmetrize_apply_eq_quadNormSq, phiLinearEquiv_stemPow_eq_sigmaMap, quadNormSq_sigmaMap]

/-- Symmetrization of the vector part of `stemPow F k`. -/
theorem stemSymmetrize_stemVecPart_stemPow (k : ℕ) (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemSymmetrize (stemVecPart (stemPow F k)) z =
      ((p1Poly k (F z).re (vecSq (phiLinearEquiv (F z))) ^ 2 *
        vecSq (phiLinearEquiv (F z)) : ℂ) : ℍ[ℂ]) := by
  rw [stemSymmetrize_stemVecPart_apply_eq_vecSq, phiLinearEquiv_stemPow_eq_sigmaMap,
    vecSq_sigmaMap, phiLinearEquiv_apply_zero]

/-- Slice evaluation of `induceSlice (stemP0 k F)` at $\pi(z, I)$. -/
theorem induceSlice_stemP0_sliceEvalC (k : ℕ) {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    induceSlice (stemP0 k F) (sliceEvalC z I) =
      Quaternion.sliceEmbed I (p0Poly k (F z).re (vecSq (phiLinearEquiv (F z)))) := by
  rw [induceSlice_sliceEvalC (isStemFunction_stemP0 k hF) hz hI, stemP0_apply,
    biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]

/-- Slice evaluation of `induceSlice (stemP1 k F)` at $\pi(z, I)$. -/
theorem induceSlice_stemP1_sliceEvalC (k : ℕ) {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    induceSlice (stemP1 k F) (sliceEvalC z I) =
      Quaternion.sliceEmbed I (p1Poly k (F z).re (vecSq (phiLinearEquiv (F z)))) := by
  rw [induceSlice_sliceEvalC (isStemFunction_stemP1 k hF) hz hI, stemP1_apply,
    biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]

/-- Slice evaluation of `induceSlice (stemScalarPart F)` at $\pi(z, I)$. -/
theorem induceSlice_stemScalarPart_sliceEvalC {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    induceSlice (stemScalarPart F) (sliceEvalC z I) = Quaternion.sliceEmbed I (F z).re := by
  rw [induceSlice_sliceEvalC (isStemFunction_stemScalarPart hF) hz hI, stemScalarPart_apply,
    biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]

/-- Slice evaluation of `Quaternion.sliceSymmetrize (induceSlice F)` at $\pi(z, I)$. -/
theorem sliceSymmetrize_sliceEvalC {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    Quaternion.sliceSymmetrize (induceSlice F) (sliceEvalC z I) =
      Quaternion.sliceEmbed I (quadNormSq (phiLinearEquiv (F z))) := by
  have hq : sliceEvalC z I ∈ axialDomain U₀ := ⟨z, hz, I, hI, rfl⟩
  rw [← induceSlice_stemSymmetrize_eq_sliceSymmetrize hsym hF hq,
    induceSlice_sliceEvalC (isStemFunction_stemSymmetrize hF) hz hI,
    stemSymmetrize_apply_eq_quadNormSq, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]

/-- Slice evaluation of $f_v^{\mathsf{s}} = \mathrm{sliceSymmetrize}(\mathcal{I}(F_v))$ at
$\pi(z, I)$. -/
theorem sliceSymmetrize_vecPart_sliceEvalC {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) (sliceEvalC z I) =
      Quaternion.sliceEmbed I (vecSq (phiLinearEquiv (F z))) := by
  have hq : sliceEvalC z I ∈ axialDomain U₀ := ⟨z, hz, I, hI, rfl⟩
  rw [← induceSlice_stemSymmetrize_eq_sliceSymmetrize hsym (isStemFunction_stemVecPart hF) hq,
    induceSlice_sliceEvalC (isStemFunction_stemSymmetrize (isStemFunction_stemVecPart hF)) hz hI,
    stemSymmetrize_stemVecPart_apply_eq_vecSq, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]

/-- Slice-level polynomial expansion $f^{\star k} = p_0^k(f_0, f_v^{\mathsf{s}}) +
p_1^{k-1}(f_0, f_v^{\mathsf{s}})\,f_v$ on $\mathrm{axialDomain}(U_0)$. -/
theorem sliceStarPow_eq_p0Poly_add_p1Poly_mul_vec {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (k : ℕ) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    sliceStarPow (induceSlice F) k q =
      induceSlice (stemP0 k F) q + induceSlice (stemP1 k F) q * induceSlice (stemVecPart F) q := by
  have hsplit : stemPow F k = fun z ↦ stemP0 k F z + stemMul (stemP1 k F) (stemVecPart F) z :=
    funext fun z ↦ stemPow_eq_stemP0_add_stemP1_mul_vec k F z
  rw [← induceSlice_pow_eq_sliceStarPow hsym hF k hq, hsplit, induceSlice_add,
    induceSlice_mul_eq_sliceMul hsym (isStemFunction_stemP1 k hF)
      (isStemFunction_stemVecPart hF) hq,
    sliceMul_eq_mul_of_isSlicePreservingStem_left hsym (isStemFunction_stemP1 k hF)
      (isStemFunction_stemVecPart hF) (isSlicePreservingStem_stemP1 k U₀ F) hq]

/-- Four-component slice-level polynomial expansion
$f^{\star k} = p_0^k(f_0, f_v^{\mathsf{s}}) + p_1^{k-1}(f_0, f_v^{\mathsf{s}})
(f_1 i + f_2 j + f_3 k)$ on $\mathrm{axialDomain}(U_0)$. -/
theorem sliceStarPow_eq_p0Poly_add_p1Poly_mul_sum {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (k : ℕ) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    sliceStarPow (induceSlice F) k q =
      induceSlice (stemP0 k F) q +
        induceSlice (stemP1 k F) q *
          (sliceCoord 1 F q * ⟨0, 1, 0, 0⟩ + sliceCoord 2 F q * ⟨0, 0, 1, 0⟩ +
            sliceCoord 3 F q * ⟨0, 0, 0, 1⟩) := by
  rw [sliceStarPow_eq_p0Poly_add_p1Poly_mul_vec hsym hF k hq, induceSlice_stemVecPart_eq_sum]

/-- Explicit slice-coordinate form of `sliceStarPow_eq_p0Poly_add_p1Poly_mul_vec` at $\pi(z, I)$. -/
theorem sliceStarPow_sliceEvalC_eq {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) (k : ℕ) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    sliceStarPow (induceSlice F) k (sliceEvalC z I) =
      Quaternion.sliceEmbed I (p0Poly k (F z).re (vecSq (phiLinearEquiv (F z)))) +
        Quaternion.sliceEmbed I (p1Poly k (F z).re (vecSq (phiLinearEquiv (F z)))) *
          induceSlice (stemVecPart F) (sliceEvalC z I) := by
  have hq : sliceEvalC z I ∈ axialDomain U₀ := ⟨z, hz, I, hI, rfl⟩
  rw [sliceStarPow_eq_p0Poly_add_p1Poly_mul_vec hsym hF k hq,
    induceSlice_stemP0_sliceEvalC k hF hz hI, induceSlice_stemP1_sliceEvalC k hF hz hI]

private lemma regularConj_congr_axialDomain {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {f g : ℍ → ℍ} (hfg : EqOn f g (axialDomain U₀)) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.regularConj f q = Quaternion.regularConj g q := by
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
  have hp1 : Quaternion.sliceEmbed ⟨0, 1, 0, 0⟩ ⟨q.re, ‖q.im‖⟩ ∈ axialDomain U₀ :=
    ⟨⟨q.re, ‖q.im‖⟩, hz, ⟨0, 1, 0, 0⟩, hI₀, rfl⟩
  have hp2 : Quaternion.sliceEmbed ⟨0, 1, 0, 0⟩ (star ⟨q.re, ‖q.im‖⟩) ∈ axialDomain U₀ :=
    ⟨star ⟨q.re, ‖q.im‖⟩, hsym hz, ⟨0, 1, 0, 0⟩, hI₀, rfl⟩
  rw [Quaternion.regularConj_def, Quaternion.regularConj_def, hfg hp1, hfg hp2]

private lemma sliceSymmetrize_congr_axialDomain {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {f g : ℍ → ℍ} (hfg : EqOn f g (axialDomain U₀)) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceSymmetrize f q = Quaternion.sliceSymmetrize g q := by
  rw [Quaternion.sliceSymmetrize_def, Quaternion.sliceSymmetrize_def,
    Quaternion.sliceMul_def, Quaternion.sliceMul_def, hfg hq]
  by_cases hgq : g q = 0
  · simp [hgq]
  · have hconj : (g q)⁻¹ * q * g q ∈ axialDomain U₀ :=
      isAxiallySymmetric_axialDomain U₀ hq
        (Quaternion.mem_sAxialSphere_iff_exists_isUnit_conj.mpr
          ⟨(Units.mk0 _ hgq)⁻¹, by simp [Units.val_inv_eq_inv_val]⟩)
    rw [regularConj_congr_axialDomain hsym hfg hconj]

/-- Regular conjugate of `sliceStarPow (induceSlice F) k` agrees with
`induceSlice (stemConj (stemPow F k))` on $\mathrm{axialDomain}(U_0)$. -/
theorem regularConj_sliceStarPow_eq {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) (k : ℕ) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.regularConj (sliceStarPow (induceSlice F) k) q =
      induceSlice (stemConj (stemPow F k)) q := by
  rw [induceSlice_stemConj_eq_regularConj hsym (isStemFunction_stemPow hF k) hq]
  exact regularConj_congr_axialDomain hsym
    (fun _ hp ↦ (induceSlice_pow_eq_sliceStarPow hsym hF k hp).symm) hq

/-- Symmetrization of `sliceStarPow (induceSlice F) k` agrees with
`induceSlice (stemSymmetrize (stemPow F k))` on $\mathrm{axialDomain}(U_0)$. -/
theorem sliceSymmetrize_sliceStarPow_eq {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) (k : ℕ) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceSymmetrize (sliceStarPow (induceSlice F) k) q =
      induceSlice (stemSymmetrize (stemPow F k)) q := by
  rw [induceSlice_stemSymmetrize_eq_sliceSymmetrize hsym (isStemFunction_stemPow hF k) hq]
  exact sliceSymmetrize_congr_axialDomain hsym
    (fun _ hp ↦ (induceSlice_pow_eq_sliceStarPow hsym hF k hp).symm) hq

/-- Multiplicativity of symmetrization on $\star$-powers:
$(f^{\star k})^{\mathsf{s}} = (f^{\mathsf{s}})^k$ on $\mathrm{axialDomain}(U_0)$. -/
theorem sliceSymmetrize_sliceStarPow_eq_pow {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (k : ℕ) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceSymmetrize (sliceStarPow (induceSlice F) k) q =
      Quaternion.sliceSymmetrize (induceSlice F) q ^ k := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  rw [sliceSymmetrize_sliceStarPow_eq hsym hF k hq, ← hIq, ← sliceEvalC_eq_sliceEmbed,
    induceSlice_sliceEvalC (isStemFunction_stemSymmetrize (isStemFunction_stemPow hF k)) hz hI,
    stemSymmetrize_stemPow, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed,
    sliceSymmetrize_sliceEvalC hsym hF hz hI, Quaternion.sliceEmbed_pow hI]

end StarPowerRepresentation

/-! ### 2. Slice-function characterizations of $\Omega'$, $\Omega'_k$, $\widetilde{\Omega}$,
$\Omega$ -/

section SliceDomainCharacterizations

private lemma sliceEmbed_ne_zero_iff {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) {c : ℂ} :
    Quaternion.sliceEmbed I c ≠ 0 ↔ c ≠ 0 := by
  rw [← Quaternion.sliceEmbed_zero I, (Quaternion.sliceEmbed_injective hI).ne_iff]

/-- Membership $F(z) \in \Omega'$ holds iff $f_v^{\mathsf{s}}(\pi(z, I)) \ne 0$. -/
theorem mem_omegaPrime_iff_vecSymmetrize_ne_zero {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    phiLinearEquiv (F z) ∈ omegaPrime ↔
      Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) (sliceEvalC z I) ≠ 0 := by
  rw [mem_omegaPrime_iff, sliceSymmetrize_vecPart_sliceEvalC hsym hF hz hI,
    sliceEmbed_ne_zero_iff hI]

/-- Membership $F(z) \in \Omega'_k$ holds iff $f_v^{\mathsf{s}}(\pi(z, I)) \ne 0$ and
$\mathcal{I}(p_1^{k-1}(F_0, F_v^{\mathsf{s}}))(\pi(z, I)) \ne 0$. -/
theorem mem_omegaPrimeK_iff_slice {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) (k : ℕ) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    phiLinearEquiv (F z) ∈ omegaPrimeK k ↔
      Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) (sliceEvalC z I) ≠ 0 ∧
        induceSlice (stemP1 k F) (sliceEvalC z I) ≠ 0 := by
  rw [mem_omegaPrimeK_iff, phiLinearEquiv_apply_zero,
    sliceSymmetrize_vecPart_sliceEvalC hsym hF hz hI, induceSlice_stemP1_sliceEvalC k hF hz hI,
    sliceEmbed_ne_zero_iff hI, sliceEmbed_ne_zero_iff hI]

/-- Membership $F(z) \in \widetilde{\Omega}$ holds iff $f_v^{\mathsf{s}}(\pi(z, I)) \ne 0$ and
$f^{\mathsf{s}}(\pi(z, I)) \ne 0$. -/
theorem mem_omegaTilde_iff_slice {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    phiLinearEquiv (F z) ∈ omegaTilde ↔
      Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) (sliceEvalC z I) ≠ 0 ∧
        Quaternion.sliceSymmetrize (induceSlice F) (sliceEvalC z I) ≠ 0 := by
  rw [mem_omegaTilde_iff, sliceSymmetrize_vecPart_sliceEvalC hsym hF hz hI,
    sliceSymmetrize_sliceEvalC hsym hF hz hI, sliceEmbed_ne_zero_iff hI, sliceEmbed_ne_zero_iff hI]

/-- Exact slice characterization of $F(z) \in \Omega$:
$f_v^{\mathsf{s}}(\pi(z, I)) \ne 0$, $f^{\mathsf{s}}(\pi(z, I)) \ne 0$, and
$f_0(\pi(z, I)) \ne 0$. -/
theorem mem_omegaPaper_iff_slice {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    phiLinearEquiv (F z) ∈ omegaPaper ↔
      Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) (sliceEvalC z I) ≠ 0 ∧
        Quaternion.sliceSymmetrize (induceSlice F) (sliceEvalC z I) ≠ 0 ∧
        induceSlice (stemScalarPart F) (sliceEvalC z I) ≠ 0 := by
  rw [mem_omegaPaper_iff, phiLinearEquiv_apply_zero,
    sliceSymmetrize_vecPart_sliceEvalC hsym hF hz hI, sliceSymmetrize_sliceEvalC hsym hF hz hI,
    induceSlice_stemScalarPart_sliceEvalC hF hz hI, sliceEmbed_ne_zero_iff hI,
    sliceEmbed_ne_zero_iff hI, sliceEmbed_ne_zero_iff hI]

/-- Counterexample showing $f^{\mathsf{s}} \ne 0 \land f_0 \ne 0$ does not imply
$F(z) \in \Omega$ without $f_v^{\mathsf{s}} \ne 0$: the constant stem function $F \equiv 1$
satisfies $f^{\mathsf{s}}(\pi(z, I)) \ne 0$ and $f_0(\pi(z, I)) \ne 0$, yet
$\phi(F(z)) \notin \Omega$. -/
theorem not_mem_omegaPaper_const_one_witness (z : ℂ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    let F : ℂ → ℍ[ℂ] := fun _ ↦ 1
    IsStemFunction Set.univ F ∧
      Quaternion.sliceSymmetrize (induceSlice F) (sliceEvalC z I) ≠ 0 ∧
      induceSlice (stemScalarPart F) (sliceEvalC z I) ≠ 0 ∧
      phiLinearEquiv (F z) ∉ omegaPaper := by
  intro F
  have hF : IsStemFunction Set.univ F := fun _ _ ↦ by simp [F]
  have hsym : IsConjSymmetric (Set.univ : Set ℂ) := fun _ _ ↦ trivial
  have hq : quadNormSq (phiLinearEquiv (F z)) = 1 := by
    simp [F, quadNormSq_def, vecSq_def]
  have hv : vecSq (phiLinearEquiv (F z)) = 0 := by simp [F, vecSq_def]
  refine ⟨hF, ?_, ?_, ?_⟩
  · rw [sliceSymmetrize_sliceEvalC hsym hF (mem_univ z) hI, hq, sliceEmbed_ne_zero_iff hI]
    exact one_ne_zero
  · rw [induceSlice_stemScalarPart_sliceEvalC hF (mem_univ z) hI, sliceEmbed_ne_zero_iff hI]
    simp [F]
  · rw [mem_omegaPaper_iff, hv]
    exact fun h ↦ h.1 rfl

end SliceDomainCharacterizations

/-! ### 3. Singular cones $V_\alpha$, $V_\infty$, and complement decompositions -/

section SingularCones

/-- The complex quadratic cone $V_\alpha = \{z \in \mathbb{C}^4 : z_0^2 = \alpha \underline{z}^2\}$.
-/
def locusV (α : ℂ) : Set (Fin 4 → ℂ) :=
  {z | z 0 ^ 2 = α * vecSq z}

/-- Definitional unfolding of `locusV`. -/
theorem locusV_def (α : ℂ) : locusV α = {z : Fin 4 → ℂ | z 0 ^ 2 = α * vecSq z} := by rfl

@[simp, grind =]
theorem mem_locusV_iff {α : ℂ} {z : Fin 4 → ℂ} : z ∈ locusV α ↔ z 0 ^ 2 = α * vecSq z := by rfl

/-- The degenerate vector cone $V_\infty = \{z \in \mathbb{C}^4 : \underline{z}^2 = 0\}$. -/
def locusVInf : Set (Fin 4 → ℂ) :=
  {z | vecSq z = 0}

/-- Definitional unfolding of `locusVInf`. -/
theorem locusVInf_def : locusVInf = {z : Fin 4 → ℂ | vecSq z = 0} := by rfl

@[simp, grind =]
theorem mem_locusVInf_iff {z : Fin 4 → ℂ} : z ∈ locusVInf ↔ vecSq z = 0 := by rfl

/-- Membership in $V_{-1}$ is equivalent to $N(z)^2 = 0$. -/
theorem mem_locusV_neg_one_iff {z : Fin 4 → ℂ} : z ∈ locusV (-1) ↔ quadNormSq z = 0 := by
  rw [mem_locusV_iff, quadNormSq_def]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- Membership in $V_0$ is equivalent to $z_0 = 0$. -/
theorem mem_locusV_zero_iff {z : Fin 4 → ℂ} : z ∈ locusV 0 ↔ z 0 = 0 := by
  simp [mem_locusV_iff]

/-- Every cone `locusV α` is closed in `Fin 4 → ℂ`. -/
theorem isClosed_locusV (α : ℂ) : IsClosed (locusV α) := by
  have hvec : Continuous vecSq := by
    rw [show vecSq = fun z : Fin 4 → ℂ ↦ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 from funext vecSq_def]
    exact (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2)
  exact isClosed_eq ((continuous_apply 0).pow 2) (continuous_const.mul hvec)

/-- The cone `locusVInf` is closed in `Fin 4 → ℂ`. -/
theorem isClosed_locusVInf : IsClosed locusVInf := by
  have hvec : Continuous vecSq := by
    rw [show vecSq = fun z : Fin 4 → ℂ ↦ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 from funext vecSq_def]
    exact (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2)
  exact isClosed_eq hvec continuous_const

private lemma exists_sq_eq_complex (w : ℂ) : ∃ r : ℂ, r ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · exact ⟨Complex.exp (Complex.log w / 2), by
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]⟩

/-- On any root cone $V_{r^2}$ with $r \in R_k$, the polynomial $p_1^{k-1}(z_0, \underline{z}^2)$
vanishes. -/
theorem p1Poly_eq_zero_of_mem_locusV_sq {k : ℕ} {r : ℝ} (hr : r ∈ posRootsQ k) {z : Fin 4 → ℂ}
    (hz : z ∈ locusV ((r : ℂ) ^ 2)) : p1Poly k (z 0) (vecSq z) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hQr : p1Poly k (r : ℂ) 1 = 0 := by
      have hreal : p1Poly k r 1 = 0 := by simpa [eval_QPoly] using hr.2
      have hmap := map_p1Poly (algebraMap ℝ ℂ) k r 1
      simpa [hreal] using hmap.symm
    obtain ⟨w, hw⟩ := exists_sq_eq_complex (vecSq z)
    have hsq : z 0 ^ 2 = (w * (r : ℂ)) ^ 2 := by
      rw [mem_locusV_iff.mp hz, ← hw]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
    · rw [h0, show vecSq z = w ^ 2 * 1 by rw [hw, mul_one], p1Poly_mul_sq hk1, hQr, mul_zero]
    · rw [h0, show -(w * (r : ℂ)) = (-w) * (r : ℂ) by ring,
        show vecSq z = (-w) ^ 2 * 1 by rw [neg_sq, hw, mul_one],
        p1Poly_mul_sq hk1, hQr, mul_zero]

/-- Exact vanishing characterization of $p_1^{k-1}(z_0, \underline{z}^2)$ on $\Omega'$ for `1 ≤ k`.
-/
theorem p1Poly_eq_zero_iff_of_vecSq_ne_zero {k : ℕ} (hk : 1 ≤ k) {z : Fin 4 → ℂ}
    (hv : vecSq z ≠ 0) :
    p1Poly k (z 0) (vecSq z) = 0 ↔
      (Even k ∧ z ∈ locusV 0) ∨ ∃ r ∈ posRootsQ k, z ∈ locusV ((r : ℂ) ^ 2) := by
  constructor
  · intro hp1
    obtain ⟨w, hw⟩ := exists_sq_eq_complex (vecSq z)
    have hw0 : w ≠ 0 := fun h ↦ hv (by rw [← hw, h, zero_pow two_ne_zero])
    set t : ℂ := z 0 / w
    have hz0 : z 0 = w * t := (mul_div_cancel₀ (z 0) hw0).symm
    have hQt : (QPolyC k).eval t = 0 := by
      rw [eval_QPolyC]
      have hhom : p1Poly k (z 0) (vecSq z) = w ^ (k - 1) * p1Poly k t 1 := by
        rw [hz0, show vecSq z = w ^ 2 * 1 by rw [hw, mul_one], p1Poly_mul_sq hk]
      rw [hhom, mul_eq_zero] at hp1
      exact hp1.resolve_left (pow_ne_zero (k - 1) hw0)
    have htim : t.im = 0 := im_eq_zero_of_eval_QPolyC_eq_zero hk hQt
    set a : ℝ := t.re
    have ht_eq : t = (a : ℂ) := Complex.ext rfl (by simp [htim])
    have hQreal : (QPoly k).eval a = 0 := by
      rw [eval_QPoly]
      have h0 : p1Poly k (a : ℂ) 1 = 0 := by rwa [eval_QPolyC, ht_eq] at hQt
      have hmap : (algebraMap ℝ ℂ) (p1Poly k a 1) = 0 := by
        rw [map_p1Poly, map_one]; exact h0
      exact Complex.ofReal_eq_zero.mp hmap
    rcases lt_trichotomy a 0 with hneg | hzero | hpos
    · right
      refine ⟨-a, ?_, ?_⟩
      · rw [mem_posRootsQ_iff]
        refine ⟨neg_pos.mpr hneg, ?_⟩
        rw [eval_QPoly] at hQreal ⊢
        have hneg_r : p1Poly k (-a) 1 = (-1) ^ (k - 1) * p1Poly k a 1 := by
          simpa using p1Poly_mul_sq hk (-1 : ℝ) a 1
        rw [hneg_r, hQreal, mul_zero]
      · rw [mem_locusV_iff, hz0, ht_eq, ← hw]
        push_cast; ring
    · left
      have ht0 : t = 0 := by rw [ht_eq, hzero, Complex.ofReal_zero]
      have hz00 : z 0 = 0 := by rw [hz0, ht0, mul_zero]
      refine ⟨?_, mem_locusV_zero_iff.mpr hz00⟩
      by_contra hneven
      have hodd : Odd k := Nat.not_even_iff_odd.mp hneven
      have h1 := p1Poly_zero_left_odd hodd (1 : ℂ)
      rw [eval_QPolyC, ht0, h1] at hQt
      exact pow_ne_zero (k / 2) (by norm_num : (-1 : ℂ) ≠ 0) hQt
    · right
      refine ⟨a, mem_posRootsQ_iff.mpr ⟨hpos, hQreal⟩, ?_⟩
      rw [mem_locusV_iff, hz0, ht_eq, ← hw]; ring
  · rintro (⟨heven, hz0⟩ | ⟨r, hr, hzr⟩)
    · rw [mem_locusV_zero_iff.mp hz0]
      exact p1Poly_zero_left_even heven (vecSq z)
    · exact p1Poly_eq_zero_of_mem_locusV_sq hr hzr

/-- Complement decomposition of $\widetilde{\Omega}$:
$\widetilde{\Omega}^c = V_{-1} \cup V_\infty$. -/
theorem compl_omegaTilde_eq : omegaTildeᶜ = locusV (-1) ∪ locusVInf := by
  ext z
  simp only [mem_compl_iff, mem_omegaTilde_iff, not_and_or, not_not, mem_union,
    mem_locusV_neg_one_iff, mem_locusVInf_iff]
  exact or_comm

/-- Complement decomposition of $\Omega$:
$\Omega^c = V_{-1} \cup V_0 \cup V_\infty$. -/
theorem compl_omegaPaper_eq : omegaPaperᶜ = locusV (-1) ∪ locusV 0 ∪ locusVInf := by
  ext z
  simp only [mem_compl_iff, mem_omegaPaper_iff, not_and_or, not_not, mem_union,
    mem_locusV_neg_one_iff, mem_locusV_zero_iff, mem_locusVInf_iff]
  tauto

/-- Complement decomposition of $\Omega_k$ for `1 ≤ k`:
$\Omega_k^c = V_{-1} \cup V_0 \cup V_\infty \cup \bigcup_{r \in R_k} V_{r^2}$. -/
theorem compl_omegaPaperK_eq {k : ℕ} (hk : 1 ≤ k) :
    (omegaPaperK k)ᶜ =
      locusV (-1) ∪ locusV 0 ∪ locusVInf ∪ ⋃ r ∈ posRootsQ k, locusV ((r : ℂ) ^ 2) := by
  ext z
  simp only [mem_compl_iff, mem_omegaPaperK_iff, mem_omegaPrimeK_iff, mem_omegaPaper_iff,
    mem_union, mem_iUnion, mem_locusV_neg_one_iff, mem_locusV_zero_iff, mem_locusVInf_iff,
    exists_prop]
  by_cases hv : vecSq z = 0
  · simp [hv]
  · simp only [hv, ne_eq, not_false_eq_true, true_and, or_false]
    rw [not_and_or, not_and_or, not_not, not_not, not_not,
      p1Poly_eq_zero_iff_of_vecSq_ne_zero hk hv]
    simp only [mem_locusV_zero_iff]
    exact ⟨fun h ↦ by
        rcases h with (⟨_, h⟩ | h) | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl h,
      fun h ↦ by rcases h with h | h; exacts [Or.inr h, Or.inl (Or.inr h)]⟩

/-- Complement decomposition of $\widetilde{\Omega}_k$ for odd `k`:
$\widetilde{\Omega}_k^c = V_{-1} \cup V_\infty \cup \bigcup_{r \in R_k} V_{r^2}$. -/
theorem compl_omegaTildeK_eq_of_odd {k : ℕ} (hk : Odd k) :
    (omegaTildeK k)ᶜ = locusV (-1) ∪ locusVInf ∪ ⋃ r ∈ posRootsQ k, locusV ((r : ℂ) ^ 2) := by
  have hk1 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
  have hneven : ¬Even k := Nat.not_even_iff_odd.mpr hk
  ext z
  simp only [mem_compl_iff, mem_omegaTildeK_iff, mem_union, mem_iUnion, mem_locusV_neg_one_iff,
    mem_locusVInf_iff, exists_prop]
  by_cases hv : vecSq z = 0
  · simp [hv]
  · simp only [hv, ne_eq, not_false_eq_true, true_and, or_false]
    rw [not_and_or, not_not, not_not, p1Poly_eq_zero_iff_of_vecSq_ne_zero hk1 hv]
    simp only [hneven, false_and, false_or]

/-- Complement decomposition of $\widetilde{\Omega}_k$ for even `k` with `1 ≤ k`:
$\widetilde{\Omega}_k^c = V_{-1} \cup V_0 \cup V_\infty \cup \bigcup_{r \in R_k} V_{r^2}$. -/
theorem compl_omegaTildeK_eq_of_even {k : ℕ} (hk : Even k) (hk1 : 1 ≤ k) :
    (omegaTildeK k)ᶜ =
      locusV (-1) ∪ locusV 0 ∪ locusVInf ∪ ⋃ r ∈ posRootsQ k, locusV ((r : ℂ) ^ 2) := by
  ext z
  simp only [mem_compl_iff, mem_omegaTildeK_iff, mem_union, mem_iUnion, mem_locusV_neg_one_iff,
    mem_locusV_zero_iff, mem_locusVInf_iff, exists_prop]
  by_cases hv : vecSq z = 0
  · simp [hv]
  · simp only [hv, ne_eq, not_false_eq_true, true_and, or_false]
    rw [not_and_or, not_not, not_not, p1Poly_eq_zero_iff_of_vecSq_ne_zero hk1 hv]
    simp only [hk, true_and, mem_locusV_zero_iff]
    tauto

end SingularCones

/-! ### 4. Action of $\sigma_k$ on the singular loci -/

section SingularAction

/-- For `1 ≤ k`, $\sigma_k$ maps $V_{-1}$ into $V_{-1}$. -/
theorem sigmaMap_mem_locusV_neg_one {k : ℕ} (hk : 1 ≤ k) {z : Fin 4 → ℂ}
    (hz : z ∈ locusV (-1)) : sigmaMap k z ∈ locusV (-1) := by
  rw [mem_locusV_neg_one_iff, quadNormSq_sigmaMap, mem_locusV_neg_one_iff.mp hz,
    zero_pow (Nat.ne_of_gt hk)]

/-- For odd `k`, $\sigma_k$ maps $V_0$ into $V_0$. -/
theorem sigmaMap_mem_locusV_zero_of_odd {k : ℕ} (hk : Odd k) {z : Fin 4 → ℂ}
    (hz : z ∈ locusV 0) : sigmaMap k z ∈ locusV 0 := by
  rw [mem_locusV_zero_iff, sigmaMap_zero_coord, mem_locusV_zero_iff.mp hz,
    p0Poly_zero_left_odd hk]

/-- For even `k`, $\sigma_k$ annihilates all vector coordinates on $V_0$. -/
theorem sigmaMap_vec_eq_zero_of_mem_locusV_zero_of_even {k : ℕ} (hk : Even k) {z : Fin 4 → ℂ}
    (hz : z ∈ locusV 0) {j : Fin 4} (hj : j ≠ 0) : sigmaMap k z j = 0 := by
  have hp1 : p1Poly k (z 0) (vecSq z) = 0 := by
    rw [mem_locusV_zero_iff.mp hz, p1Poly_zero_left_even hk]
  fin_cases j
  · exact absurd rfl hj
  · simp [sigmaMap_one_coord, hp1]
  · simp [sigmaMap_two_coord, hp1]
  · simp [sigmaMap_three_coord, hp1]

/-- For even `k`, $\sigma_k$ maps $V_0$ into $V_\infty$. -/
theorem sigmaMap_mem_locusVInf_of_even {k : ℕ} (hk : Even k) {z : Fin 4 → ℂ}
    (hz : z ∈ locusV 0) : sigmaMap k z ∈ locusVInf := by
  rw [mem_locusVInf_iff, vecSq_sigmaMap, mem_locusV_zero_iff.mp hz, p1Poly_zero_left_even hk]
  ring

/-- For every `k`, $\sigma_k$ maps $V_\infty$ into $V_\infty$. -/
theorem sigmaMap_mem_locusVInf (k : ℕ) {z : Fin 4 → ℂ} (hz : z ∈ locusVInf) :
    sigmaMap k z ∈ locusVInf := by
  rw [mem_locusVInf_iff, vecSq_sigmaMap, mem_locusVInf_iff.mp hz, mul_zero]

/-- On any root cone $V_{r^2}$ with $r \in R_k$, the vector part of $\sigma_k(z)$ vanishes and
$\sigma_k(z) \in V_\infty$. -/
theorem sigmaMap_vec_eq_zero_of_mem_locusV_sq {k : ℕ} {r : ℝ} (hr : r ∈ posRootsQ k)
    {z : Fin 4 → ℂ} (hz : z ∈ locusV ((r : ℂ) ^ 2)) :
    (∀ j : Fin 4, j ≠ 0 → sigmaMap k z j = 0) ∧ sigmaMap k z ∈ locusVInf := by
  have hp1 : p1Poly k (z 0) (vecSq z) = 0 := p1Poly_eq_zero_of_mem_locusV_sq hr hz
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · fin_cases j
    · exact absurd rfl hj
    · simp [sigmaMap_one_coord, hp1]
    · simp [sigmaMap_two_coord, hp1]
    · simp [sigmaMap_three_coord, hp1]
  · rw [mem_locusVInf_iff, vecSq_sigmaMap, hp1]; ring

/-- Explicit action of $\sigma_k$ on $V_{-1}$ for `1 ≤ k`:
$\sigma_k(z) = (2^{k-1} z_0^{k-1}) \cdot z$. -/
theorem sigmaMap_eq_smul_of_mem_locusV_neg_one {k : ℕ} (hk : 1 ≤ k) {z : Fin 4 → ℂ}
    (hz : z ∈ locusV (-1)) :
    sigmaMap k z = ((2 : ℂ) ^ (k - 1) * z 0 ^ (k - 1)) • z := by
  have hvec : vecSq z = -(z 0 ^ 2) := by
    have h := mem_locusV_neg_one_iff.mp hz
    rw [quadNormSq_def] at h
    linear_combination h
  have hpow : z 0 ^ (k - 1) * z 0 = z 0 ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  ext j
  fin_cases j
  · change p0Poly k (z 0) (vecSq z) = (2 : ℂ) ^ (k - 1) * z 0 ^ (k - 1) * z 0
    rw [hvec, p0Poly_neg_sq hk, mul_assoc, hpow]
  · change z 1 * p1Poly k (z 0) (vecSq z) = (2 : ℂ) ^ (k - 1) * z 0 ^ (k - 1) * z 1
    rw [hvec, p1Poly_neg_sq hk, mul_comm]
  · change z 2 * p1Poly k (z 0) (vecSq z) = (2 : ℂ) ^ (k - 1) * z 0 ^ (k - 1) * z 2
    rw [hvec, p1Poly_neg_sq hk, mul_comm]
  · change z 3 * p1Poly k (z 0) (vecSq z) = (2 : ℂ) ^ (k - 1) * z 0 ^ (k - 1) * z 3
    rw [hvec, p1Poly_neg_sq hk, mul_comm]

/-- Explicit action of $\sigma_k$ on $V_\infty$ for `1 ≤ k`:
$\sigma_k(z_0, \underline{z}) = (z_0^k, k z_0^{k-1} \underline{z})$. -/
theorem sigmaMap_eq_of_mem_locusVInf {k : ℕ} (hk : 1 ≤ k) {z : Fin 4 → ℂ}
    (hz : z ∈ locusVInf) :
    sigmaMap k z =
      ![z 0 ^ k, (k : ℂ) * z 0 ^ (k - 1) * z 1,
        (k : ℂ) * z 0 ^ (k - 1) * z 2, (k : ℂ) * z 0 ^ (k - 1) * z 3] := by
  have hvec : vecSq z = 0 := mem_locusVInf_iff.mp hz
  ext j
  fin_cases j
  · change p0Poly k (z 0) (vecSq z) = z 0 ^ k
    rw [hvec, p0Poly_zero_right]
  · change z 1 * p1Poly k (z 0) (vecSq z) = (k : ℂ) * z 0 ^ (k - 1) * z 1
    rw [hvec, p1Poly_zero_right hk, mul_comm]
  · change z 2 * p1Poly k (z 0) (vecSq z) = (k : ℂ) * z 0 ^ (k - 1) * z 2
    rw [hvec, p1Poly_zero_right hk, mul_comm]
  · change z 3 * p1Poly k (z 0) (vecSq z) = (k : ℂ) * z 0 ^ (k - 1) * z 3
    rw [hvec, p1Poly_zero_right hk, mul_comm]

/-- Concrete witness at $k = 2$ on $V_{-1}$ demonstrating the factor $2^{k-1}$ in
`sigmaMap_eq_smul_of_mem_locusV_neg_one`: for $z = (1, i, 0, 0) \in V_{-1}$,
$\sigma_2(z) = (2, 2i, 0, 0) \ne z_0^{2-1} \cdot z$. -/
theorem sigmaMap_locusV_neg_one_factor_witness :
    let z : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
    z ∈ locusV (-1) ∧ sigmaMap 2 z = (2 : ℂ) • z ∧ sigmaMap 2 z ≠ (z 0 ^ (2 - 1)) • z := by
  intro z
  have hz : z ∈ locusV (-1) := by
    rw [mem_locusV_neg_one_iff, quadNormSq_def, vecSq_def]
    simp [z]
  have hsig : sigmaMap 2 z = (2 : ℂ) • z := by
    simpa [z] using sigmaMap_eq_smul_of_mem_locusV_neg_one (k := 2) (by omega) hz
  refine ⟨hz, hsig, fun h ↦ ?_⟩
  have h0 := congrFun (hsig.symm.trans h) 0
  simp [z] at h0

/-- Concrete witness at $k = 2$ on $V_\infty$ demonstrating the factor $k$ on vector coordinates in
`sigmaMap_eq_of_mem_locusVInf`: for $z = (1, 1, i, 0) \in V_\infty$,
$\sigma_2(z) = (1, 2, 2i, 0) \ne z_0^{2-1} \cdot z$. -/
theorem sigmaMap_locusVInf_factor_witness :
    let z : Fin 4 → ℂ := ![1, 1, Complex.I, 0]
    z ∈ locusVInf ∧ sigmaMap 2 z = ![1, 2, 2 * Complex.I, 0] ∧
      sigmaMap 2 z ≠ (z 0 ^ (2 - 1)) • z := by
  intro z
  have hz : z ∈ locusVInf := by
    rw [mem_locusVInf_iff, vecSq_def]
    simp [z]
  have hsig : sigmaMap 2 z = ![1, 2, 2 * Complex.I, 0] := by
    have h := sigmaMap_eq_of_mem_locusVInf (k := 2) (by omega) hz
    simpa [z] using h
  refine ⟨hz, hsig, fun h ↦ ?_⟩
  have h1 := congrFun (hsig.symm.trans h) 1
  simp [z] at h1

/-- Exact $k$-to-$1$ fiber cardinality of $\sigma_k$ on the punctured cone $V_{-1} \setminus
\{z_0 = 0\}$ for `1 ≤ k`. -/
theorem natCard_fiber_sigmaMap_locusV_neg_one_punctured {k : ℕ} (hk : 1 ≤ k) {w : Fin 4 → ℂ}
    (hw : w ∈ locusV (-1)) (hw0 : w 0 ≠ 0) :
    Nat.card {z : Fin 4 → ℂ | z ∈ locusV (-1) ∧ sigmaMap k z = w} = k := by
  have h2k : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) two_ne_zero
  have hpow (a : ℂ) : a ^ (k - 1) * a = a ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  let S := {a : ℂ | a ^ k = w 0 / (2 : ℂ) ^ (k - 1)}
  let e : {z : Fin 4 → ℂ | z ∈ locusV (-1) ∧ sigmaMap k z = w} ≃ S :=
    { toFun := fun z ↦ ⟨z.1 0, by
        have h0 := congrFun (z.2.2.symm.trans (sigmaMap_eq_smul_of_mem_locusV_neg_one hk z.2.1)) 0
        change w 0 = (2 : ℂ) ^ (k - 1) * z.1 0 ^ (k - 1) * z.1 0 at h0
        rw [mul_assoc, hpow] at h0
        exact (eq_div_iff h2k).mpr (by rw [mul_comm, ← h0])⟩
      invFun := fun a ↦
        have ha : a.1 ^ k = w 0 / (2 : ℂ) ^ (k - 1) := a.2
        have hmem : (a.1 / w 0) • w ∈ locusV (-1) := by
          rw [mem_locusV_neg_one_iff, quadNormSq_smul, mem_locusV_neg_one_iff.mp hw, mul_zero]
        have hsig : sigmaMap k ((a.1 / w 0) • w) = w := by
          rw [sigmaMap_eq_smul_of_mem_locusV_neg_one hk hmem, Pi.smul_apply, smul_eq_mul,
            div_mul_cancel₀ _ hw0, smul_smul]
          have hc : (2 : ℂ) ^ (k - 1) * a.1 ^ (k - 1) * (a.1 / w 0) = 1 := by
            rw [mul_div_assoc', mul_assoc, hpow, ha, mul_div_cancel₀ _ h2k, div_self hw0]
          rw [hc, one_smul]
        ⟨(a.1 / w 0) • w, hmem, hsig⟩
      left_inv := fun z ↦ Subtype.ext <| by
        have hsig := (sigmaMap_eq_smul_of_mem_locusV_neg_one hk z.2.1).symm.trans z.2.2
        have h0 := congrFun hsig 0
        change (2 : ℂ) ^ (k - 1) * z.1 0 ^ (k - 1) * z.1 0 = w 0 at h0
        have hcoeff : z.1 0 / w 0 * ((2 : ℂ) ^ (k - 1) * z.1 0 ^ (k - 1)) = 1 := by
          rw [div_mul_eq_mul_div, mul_comm, h0, div_self hw0]
        change (z.1 0 / w 0) • w = z.1
        exact (congrArg ((z.1 0 / w 0) • ·) hsig.symm).trans (by rw [smul_smul, hcoeff, one_smul])
      right_inv := fun a ↦ Subtype.ext <| by
        change (a.1 / w 0) * w 0 = a.1
        exact div_mul_cancel₀ a.1 hw0 }
  rw [Nat.card_congr e]
  exact natCard_pow_eq_of_ne_zero hk (div_ne_zero hw0 h2k)

/-- Exact $k$-to-$1$ fiber cardinality of $\sigma_k$ on the punctured cone $V_\infty \setminus
\{z_0 = 0\}$ for `1 ≤ k`. -/
theorem natCard_fiber_sigmaMap_locusVInf_punctured {k : ℕ} (hk : 1 ≤ k) {w : Fin 4 → ℂ}
    (hw : w ∈ locusVInf) (hw0 : w 0 ≠ 0) :
    Nat.card {z : Fin 4 → ℂ | z ∈ locusVInf ∧ sigmaMap k z = w} = k := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  let S := {a : ℂ | a ^ k = w 0}
  let e : {z : Fin 4 → ℂ | z ∈ locusVInf ∧ sigmaMap k z = w} ≃ S :=
    { toFun := fun z ↦ ⟨z.1 0, by
        have h0 := congrFun ((sigmaMap_eq_of_mem_locusVInf hk z.2.1).symm.trans z.2.2) 0
        exact h0⟩
      invFun := fun a ↦
        have ha : a.1 ^ k = w 0 := a.2
        have ha0 : a.1 ≠ 0 := fun h ↦ hw0 (by rw [← ha, h, zero_pow (Nat.ne_of_gt hk)])
        have hfac : (k : ℂ) * a.1 ^ (k - 1) ≠ 0 := mul_ne_zero hkC (pow_ne_zero (k - 1) ha0)
        let z : Fin 4 → ℂ := ![a.1, w 1 / ((k : ℂ) * a.1 ^ (k - 1)),
          w 2 / ((k : ℂ) * a.1 ^ (k - 1)), w 3 / ((k : ℂ) * a.1 ^ (k - 1))]
        have hz : z ∈ locusVInf := by
          rw [mem_locusVInf_iff, vecSq_def]
          have hwv : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by simpa [vecSq_def] using hw
          change (w 1 / ((k : ℂ) * a.1 ^ (k - 1))) ^ 2 +
            (w 2 / ((k : ℂ) * a.1 ^ (k - 1))) ^ 2 +
            (w 3 / ((k : ℂ) * a.1 ^ (k - 1))) ^ 2 = 0
          rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hwv, zero_div]
        have hsig : sigmaMap k z = w := by
          rw [sigmaMap_eq_of_mem_locusVInf hk hz]
          ext j; fin_cases j
          · exact ha
          · exact mul_div_cancel₀ (w 1) hfac
          · exact mul_div_cancel₀ (w 2) hfac
          · exact mul_div_cancel₀ (w 3) hfac
        ⟨z, hz, hsig⟩
      left_inv := fun z ↦ Subtype.ext <| by
        have hsig := (sigmaMap_eq_of_mem_locusVInf hk z.2.1).symm.trans z.2.2
        have h0 : z.1 0 ^ k = w 0 := congrFun hsig 0
        have hz0 : z.1 0 ≠ 0 := fun h ↦ hw0 (by rw [← h0, h, zero_pow (Nat.ne_of_gt hk)])
        have hfac : (k : ℂ) * z.1 0 ^ (k - 1) ≠ 0 := mul_ne_zero hkC (pow_ne_zero (k - 1) hz0)
        ext j; fin_cases j
        · rfl
        · have hj : (k : ℂ) * z.1 0 ^ (k - 1) * z.1 1 = w 1 := congrFun hsig 1
          change w 1 / ((k : ℂ) * z.1 0 ^ (k - 1)) = z.1 1
          rw [← hj, mul_div_cancel_left₀ _ hfac]
        · have hj : (k : ℂ) * z.1 0 ^ (k - 1) * z.1 2 = w 2 := congrFun hsig 2
          change w 2 / ((k : ℂ) * z.1 0 ^ (k - 1)) = z.1 2
          rw [← hj, mul_div_cancel_left₀ _ hfac]
        · have hj : (k : ℂ) * z.1 0 ^ (k - 1) * z.1 3 = w 3 := congrFun hsig 3
          change w 3 / ((k : ℂ) * z.1 0 ^ (k - 1)) = z.1 3
          rw [← hj, mul_div_cancel_left₀ _ hfac]
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e]
  exact natCard_pow_eq_of_ne_zero hk hw0

end SingularAction

/-! ### 5. Slice-function consequences on singular loci -/

section SliceConsequences

/-- If $f^{\mathsf{s}}(q) = 0$ and `1 ≤ k`, then $(f^{\star k})^{\mathsf{s}}(q) = 0$. -/
theorem sliceStarPow_symmetrize_eq_zero {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {k : ℕ} (hk : 1 ≤ k) {q : ℍ}
    (hq : q ∈ axialDomain U₀) (hfs : Quaternion.sliceSymmetrize (induceSlice F) q = 0) :
    Quaternion.sliceSymmetrize (sliceStarPow (induceSlice F) k) q = 0 := by
  rw [sliceSymmetrize_sliceStarPow_eq_pow hsym hF k hq, hfs, zero_pow (Nat.ne_of_gt hk)]

/-- If $f_0(q) = 0$ and `k` is odd, then $(f^{\star k})_0(q) = 0$. -/
theorem sliceStarPow_scalarPart_eq_zero_of_odd {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {k : ℕ} (hk : Odd k) {q : ℍ}
    (hq : q ∈ axialDomain U₀) (hf0 : induceSlice (stemScalarPart F) q = 0) :
    induceSlice (stemScalarPart (stemPow F k)) q = 0 := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  rw [← hIq, ← sliceEvalC_eq_sliceEmbed] at hf0 ⊢
  rw [induceSlice_stemScalarPart_sliceEvalC hF hz hI, ← Quaternion.sliceEmbed_zero I,
    (Quaternion.sliceEmbed_injective hI).eq_iff] at hf0
  have hmem : phiLinearEquiv (F ⟨q.re, ‖q.im‖⟩) ∈ locusV 0 := mem_locusV_zero_iff.mpr hf0
  have h0 : (stemPow F k ⟨q.re, ‖q.im‖⟩).re = 0 := by
    rw [← phiLinearEquiv_apply_zero, phiLinearEquiv_stemPow_eq_sigmaMap]
    exact mem_locusV_zero_iff.mp (sigmaMap_mem_locusV_zero_of_odd hk hmem)
  rw [induceSlice_stemScalarPart_sliceEvalC (isStemFunction_stemPow hF k) hz hI, h0,
    Quaternion.sliceEmbed_zero]

/-- If $f_0(q) = 0$ and `k` is even, then $(f^{\star k})_v^{\mathsf{s}}(q) = 0$. -/
theorem sliceStarPow_vecSymmetrize_eq_zero_of_even {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {k : ℕ} (hk : Even k) {q : ℍ}
    (hq : q ∈ axialDomain U₀) (hf0 : induceSlice (stemScalarPart F) q = 0) :
    Quaternion.sliceSymmetrize (induceSlice (stemVecPart (stemPow F k))) q = 0 := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  rw [← hIq, ← sliceEvalC_eq_sliceEmbed] at hf0 ⊢
  rw [induceSlice_stemScalarPart_sliceEvalC hF hz hI, ← Quaternion.sliceEmbed_zero I,
    (Quaternion.sliceEmbed_injective hI).eq_iff] at hf0
  have hmem : phiLinearEquiv (F ⟨q.re, ‖q.im‖⟩) ∈ locusV 0 := mem_locusV_zero_iff.mpr hf0
  have hinf := mem_locusVInf_iff.mp (sigmaMap_mem_locusVInf_of_even hk hmem)
  rw [sliceSymmetrize_vecPart_sliceEvalC hsym (isStemFunction_stemPow hF k) hz hI,
    phiLinearEquiv_stemPow_eq_sigmaMap, hinf, Quaternion.sliceEmbed_zero]

/-- If $f_v^{\mathsf{s}}(q) = 0$, then $(f^{\star k})_v^{\mathsf{s}}(q) = 0$. -/
theorem sliceStarPow_vecSymmetrize_eq_zero {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (k : ℕ) {q : ℍ} (hq : q ∈ axialDomain U₀)
    (hfv : Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) q = 0) :
    Quaternion.sliceSymmetrize (induceSlice (stemVecPart (stemPow F k))) q = 0 := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  rw [← hIq, ← sliceEvalC_eq_sliceEmbed] at hfv ⊢
  rw [sliceSymmetrize_vecPart_sliceEvalC hsym hF hz hI, ← Quaternion.sliceEmbed_zero I,
    (Quaternion.sliceEmbed_injective hI).eq_iff] at hfv
  have hinf := mem_locusVInf_iff.mp (sigmaMap_mem_locusVInf k (mem_locusVInf_iff.mpr hfv))
  rw [sliceSymmetrize_vecPart_sliceEvalC hsym (isStemFunction_stemPow hF k) hz hI,
    phiLinearEquiv_stemPow_eq_sigmaMap, hinf, Quaternion.sliceEmbed_zero]

/-- If $f_0(q)^2 = r^2 f_v^{\mathsf{s}}(q)$ with $r \in R_k$, then
$(f^{\star k})_v(q) = 0$ and $(f^{\star k})_v^{\mathsf{s}}(q) = 0$. -/
theorem sliceStarPow_vecPart_eq_zero_of_posRootsQ {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {k : ℕ} {r : ℝ} (hr : r ∈ posRootsQ k) {q : ℍ}
    (hq : q ∈ axialDomain U₀)
    (hrel : induceSlice (stemScalarPart F) q ^ 2 =
      (r ^ 2 : ℝ) • Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) q) :
    induceSlice (stemVecPart (stemPow F k)) q = 0 ∧
      Quaternion.sliceSymmetrize (induceSlice (stemVecPart (stemPow F k))) q = 0 := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  rw [← hIq, ← sliceEvalC_eq_sliceEmbed] at hrel ⊢
  rw [induceSlice_stemScalarPart_sliceEvalC hF hz hI,
    sliceSymmetrize_vecPart_sliceEvalC hsym hF hz hI,
    ← Quaternion.sliceEmbed_pow hI, ← Quaternion.sliceEmbed_smul I,
    Complex.real_smul, Complex.ofReal_pow,
    (Quaternion.sliceEmbed_injective hI).eq_iff] at hrel
  have hmem : phiLinearEquiv (F ⟨q.re, ‖q.im‖⟩) ∈ locusV ((r : ℂ) ^ 2) := by
    simpa [mem_locusV_iff, phiLinearEquiv_apply_zero] using hrel
  have hp1 : p1Poly k (F ⟨q.re, ‖q.im‖⟩).re (vecSq (phiLinearEquiv (F ⟨q.re, ‖q.im‖⟩))) = 0 := by
    simpa [phiLinearEquiv_apply_zero] using p1Poly_eq_zero_of_mem_locusV_sq hr hmem
  have hvec_zero : stemVecPart (stemPow F k) ⟨q.re, ‖q.im‖⟩ = 0 := by
    rw [stemVecPart_stemPow, stemMul_apply, stemP1_apply, hp1, Quaternion.coe_zero, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [induceSlice_sliceEvalC (isStemFunction_stemVecPart (isStemFunction_stemPow hF k)) hz hI,
      hvec_zero, biquatEval_zero]
  · have hinf := mem_locusVInf_iff.mp (sigmaMap_vec_eq_zero_of_mem_locusV_sq hr hmem).2
    rw [sliceSymmetrize_vecPart_sliceEvalC hsym (isStemFunction_stemPow hF k) hz hI,
      phiLinearEquiv_stemPow_eq_sigmaMap, hinf, Quaternion.sliceEmbed_zero]

end SliceConsequences

end Papers.arxiv_2109_06920
