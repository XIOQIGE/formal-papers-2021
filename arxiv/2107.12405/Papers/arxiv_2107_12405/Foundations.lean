module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Caldararu, Yunfan He, Shengyuan Huang, "Moonshine at Landau-Ginzburg points",
arXiv:2107.12405v1, https://arxiv.org/abs/2107.12405 (DOI: https://doi.org/10.1090/proc/16667).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.EllipticCurve.HesseAutomorphisms
public import PaperLib.NumberTheory.ModularForms.MaassOperator
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Foundations for Elliptic Expansions at Landau–Ginzburg Points

Analytic, modular, and hypergeometric foundations for elliptic expansions of Klein's
$j$-invariant around the hexagonal point $\tau_{\mathrm{hex}} = e^{\pi i / 3}$ ($j = 0$) and
the square point $\tau_{\mathrm{sq}} = i$ ($j = 1728$):

1. Special elliptic points (`tauHex`, `tauSq`, `tauHexAlt`) and their `SL₂(ℤ)` relation.
2. Uniformizing Cayley coordinate (`cayleyMap`, `cayleyInvComplex`, `cayleyInv`), disc bijection,
   analyticity, and real-ray specializations.
3. Elliptic stabilizer actions (`hexStabMat`, `ModularGroup.S`) and quotient invariances of `j`.
4. Chowla–Selberg periods (`omegaHex`, `omegaSq`) and rescaled uniformizers (`rescaledMapHex`,
   `rescaledMapSq`, `rescaledMapHexAlt`).
5. Zagier's modular derivative Taylor expansion of holomorphic functions and `j` via
   `ModularForm.iterNormMaassRaising`.
6. Multifactorials, Tu's cubic and quartic hypergeometric power series (`gHex`, `hHex`, `gSq`,
   `hSq`), and the Hesse/quartic `j`-invariants (`hesseJ`, `quarticJ`).

## Main declarations

- `Papers.arxiv_2107_12405.tauHex`, `Papers.arxiv_2107_12405.tauSq`,
  `Papers.arxiv_2107_12405.tauHexAlt`
- `Papers.arxiv_2107_12405.cayleyMap`,
  `Papers.arxiv_2107_12405.cayleyInvComplex`,
  `Papers.arxiv_2107_12405.cayleyInv`
- `Papers.arxiv_2107_12405.hexStabMat`,
  `Papers.arxiv_2107_12405.j_cayleyInv_tauHex_mul_cubeRoot`,
  `Papers.arxiv_2107_12405.j_cayleyInv_tauHexAlt_eq_j_cayleyInv_tauHex_neg`,
  `Papers.arxiv_2107_12405.j_cayleyInv_tauSq_neg`
- `Papers.arxiv_2107_12405.omegaHex`, `Papers.arxiv_2107_12405.omegaSq`,
  `Papers.arxiv_2107_12405.scaleHex`, `Papers.arxiv_2107_12405.scaleSq`,
  `Papers.arxiv_2107_12405.rescaledMapHex`,
  `Papers.arxiv_2107_12405.rescaledMapSq`,
  `Papers.arxiv_2107_12405.rescaledInvHex`,
  `Papers.arxiv_2107_12405.rescaledInvSq`
- `Papers.arxiv_2107_12405.zagierDeriv`,
  `Papers.arxiv_2107_12405.iterZagierDeriv`,
  `Papers.arxiv_2107_12405.iteratedDeriv_comp_cayleyInvComplex_zero`,
  `Papers.arxiv_2107_12405.hasSum_j_cayleyInv`
- `Papers.arxiv_2107_12405.multiFactorial`,
  `Papers.arxiv_2107_12405.gHex`, `Papers.arxiv_2107_12405.hHex`,
  `Papers.arxiv_2107_12405.gSq`, `Papers.arxiv_2107_12405.hSq`,
  `Papers.arxiv_2107_12405.hesseJ`, `Papers.arxiv_2107_12405.quarticJ`

## Source correspondence

- `main.tex` (arXiv:2107.12405v1):
  - Elliptic points and Cayley map `S`, `S⁻¹` (Section 1): `tauHex`, `tauSq`, `cayleyMap`,
    `cayleyInvComplex`, `cayleyInv`.
  - Zagier Taylor formula (Section 1): `zagierDeriv`, `iterZagierDeriv`,
    `iteratedDeriv_comp_cayleyInvComplex_zero`, `hasSum_j_cayleyInv`.
  - Chowla–Selberg periods and rescaling: `omegaHex`, `omegaSq`,
    `scaleHex`, `scaleSq`, `rescaledMapHex`, `rescaledMapSq`, `rescaledInvHex`, `rescaledInvSq`.
  - Tu's cubic and quartic series: `multiFactorial`, `gHex`, `hHex`,
    `gSq`, `hSq`, and hypergeometric identifications.
  - Elliptic stabilizer quotients and Hesse `j`-invariant (Section 2): `hexStabMat`,
    `cayleyMap_hexStabMat_smul_pow_three`,
    `j_cayleyInv_tauHex_mul_cubeRoot`, `j_cayleyInv_tauSq_neg`, `hesseJ`,
    `hesseCurve_jInvariant_neg`, `quarticJ`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_12405

open Complex ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups

/-! ### 1. Special Elliptic Points -/

/-- The hexagonal elliptic point `τ_hex = 1 + ρ = e^{π i / 3} = 1/2 + i √3 / 2` in `ℍ`. -/
def tauHex : ℍ := (1 : ℝ) +ᵥ UpperHalfPlane.ρ
/-- Definitional unfolding of `tauHex`. -/
theorem tauHex_def : tauHex = (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by rfl
private lemma tauHex_coe_eq_rho_add_one : (tauHex : ℂ) = (UpperHalfPlane.ρ : ℂ) + 1 := by
  rw [tauHex_def, UpperHalfPlane.coe_vadd_one_ρ]
/-- Complex value `τ_hex = exp ((π / 3) * i)`. -/
theorem tauHex_coe : (tauHex : ℂ) = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  rw [tauHex_coe_eq_rho_add_one, UpperHalfPlane.ρ_add_one_eq_exp]
/-- Real part `Re τ_hex = 1 / 2`. -/
@[simp] theorem tauHex_re : tauHex.re = 1 / 2 := by
  rw [tauHex_def, UpperHalfPlane.vadd_re, UpperHalfPlane.re_ρ]; norm_num
/-- Imaginary part `Im τ_hex = √3 / 2`. -/
@[simp] theorem tauHex_im : tauHex.im = Real.sqrt 3 / 2 := by
  rw [tauHex_def, UpperHalfPlane.vadd_im]; rfl
/-- Klein's `j`-invariant vanishes at `tauHex`. -/
@[simp] theorem j_tauHex : TauCeti.ModularForm.j tauHex = 0 := by
  have hT : ModularGroup.T • UpperHalfPlane.ρ = tauHex := by
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_T_smul, tauHex_coe_eq_rho_add_one]
  rw [← hT, TauCeti.ModularForm.j_smul_SL2Z, TauCeti.ModularForm.j_ρ]

/-- The square elliptic point `τ_sq = i` in `ℍ`. -/
def tauSq : ℍ := UpperHalfPlane.I
/-- Definitional unfolding of `tauSq`. -/
theorem tauSq_def : tauSq = UpperHalfPlane.I := by rfl
/-- Complex value `τ_sq = i`. -/
@[simp] theorem tauSq_coe : (tauSq : ℂ) = Complex.I := by rfl
/-- Real part `Re τ_sq = 0`. -/
@[simp] theorem tauSq_re : tauSq.re = 0 := by rw [tauSq_def, UpperHalfPlane.I_re]
/-- Imaginary part `Im τ_sq = 1`. -/
@[simp] theorem tauSq_im : tauSq.im = 1 := by rw [tauSq_def, UpperHalfPlane.I_im]
/-- Klein's `j`-invariant takes the value `1728` at `tauSq`. -/
@[simp] theorem j_tauSq : TauCeti.ModularForm.j tauSq = 1728 := by
  rw [tauSq_def, TauCeti.ModularForm.j_I]

/-- The `SL₂(ℤ)` matrix `[[1, 0], [1, 1]]` relating `tauHex` and `tauHexAlt`. -/
def hexAltMat : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 0 else 1, by simp [Matrix.det_fin_two]⟩
/-- Definitional unfolding of `hexAltMat`. -/
theorem hexAltMat_def :
    hexAltMat =
      ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 0 else 1, by
        simp [Matrix.det_fin_two]⟩ := by rfl
private lemma hexAltMat_coe_entries :
    (hexAltMat : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (hexAltMat : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧
      (hexAltMat : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 ∧
      (hexAltMat : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
/-- The `SL₂(ℤ)`-equivalent hexagonal point `1/2 + (√3 / 6) * i` in `ℍ`. -/
def tauHexAlt : ℍ :=
  ⟨1 / 2 + (Real.sqrt 3 / 6) * Complex.I, by
    simp only [Complex.add_im, Complex.div_ofNat, Complex.one_im, zero_div, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero, zero_add]
    positivity⟩
/-- Definitional unfolding of `tauHexAlt`. -/
theorem tauHexAlt_def :
    tauHexAlt =
      ⟨1 / 2 + (Real.sqrt 3 / 6) * Complex.I, by
        simp only [Complex.add_im, Complex.div_ofNat, Complex.one_im, zero_div, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
          add_zero, zero_add]
        positivity⟩ := by rfl

/-- Complex coordinate of `tauHexAlt`. -/
theorem tauHexAlt_coe : (tauHexAlt : ℂ) = 1 / 2 + (Real.sqrt 3 / 6) * Complex.I := by rfl

/-- Real part `Re τ_hex^alt = 1 / 2`. -/
@[simp] theorem tauHexAlt_re : tauHexAlt.re = 1 / 2 := by
  rw [← UpperHalfPlane.coe_re, tauHexAlt_coe]; simp

/-- Imaginary part `Im τ_hex^alt = √3 / 6`. -/
@[simp] theorem tauHexAlt_im : tauHexAlt.im = Real.sqrt 3 / 6 := by
  rw [← UpperHalfPlane.coe_im, tauHexAlt_coe]; simp

/-- `tauHexAlt` is the `SL₂(ℤ)` image `hexAltMat • tauHex`. -/
theorem tauHexAlt_eq_smul_tauHex : tauHexAlt = hexAltMat • tauHex := by
  symm
  apply UpperHalfPlane.ext
  have hden : (tauHex : ℂ) + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [tauHex_im] at him
  have hsmul : ((hexAltMat • tauHex : ℍ) : ℂ) = (tauHex : ℂ) / ((tauHex : ℂ) + 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    rcases hexAltMat_coe_entries with ⟨h00, h01, h10, h11⟩
    simp [h00, h01, h10, h11]
  have htau : (tauHex : ℂ) = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (tauHex : ℂ), UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      tauHex_re, tauHex_im]
    push_cast; ring
  rw [hsmul, tauHexAlt_coe, div_eq_iff hden, htau]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    norm_num; nlinarith [hsq]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    norm_num; ring

/-- Klein's `j`-invariant vanishes at `tauHexAlt`. -/
@[simp] theorem j_tauHexAlt : TauCeti.ModularForm.j tauHexAlt = 0 := by
  rw [tauHexAlt_eq_smul_tauHex, TauCeti.ModularForm.j_smul_SL2Z, j_tauHex]

/-! ### 2. Uniformizing Cayley Map and Inverse -/

/-- The uniformizing Cayley coordinate `S_{τ₀}(τ) = (τ - τ₀) / (τ - conj τ₀)` mapping `ℍ`
bijectively onto the open unit disc with `S_{τ₀}(τ₀) = 0`. -/
def cayleyMap (τ₀ τ : ℍ) : ℂ :=
  ((τ : ℂ) - (τ₀ : ℂ)) / ((τ : ℂ) - starRingEnd ℂ (τ₀ : ℂ))

/-- Definitional unfolding of `cayleyMap`. -/
theorem cayleyMap_def (τ₀ τ : ℍ) :
    cayleyMap τ₀ τ = ((τ : ℂ) - (τ₀ : ℂ)) / ((τ : ℂ) - starRingEnd ℂ (τ₀ : ℂ)) := by rfl

/-- Complex-valued formula `S_{τ₀}⁻¹(w) = (τ₀ - conj τ₀ * w) / (1 - w)` for the inverse
Cayley transform. -/
def cayleyInvComplex (τ₀ : ℍ) (w : ℂ) : ℂ :=
  ((τ₀ : ℂ) - starRingEnd ℂ (τ₀ : ℂ) * w) / (1 - w)

/-- Definitional unfolding of `cayleyInvComplex`. -/
theorem cayleyInvComplex_def (τ₀ : ℍ) (w : ℂ) :
    cayleyInvComplex τ₀ w = ((τ₀ : ℂ) - starRingEnd ℂ (τ₀ : ℂ) * w) / (1 - w) := by rfl

/-- The Cayley coordinate takes values in the open unit disc. -/
theorem cayleyMap_norm_lt_one (τ₀ τ : ℍ) : ‖cayleyMap τ₀ τ‖ < 1 := by
  rw [cayleyMap_def, ← UpperHalfPlane.discCoordinate_def]
  exact UpperHalfPlane.norm_discCoordinate_lt_one τ₀ τ

/-- The Cayley coordinate centered at `τ₀` vanishes at `τ₀`. -/
@[simp] theorem cayleyMap_self (τ₀ : ℍ) : cayleyMap τ₀ τ₀ = 0 := by
  rw [cayleyMap_def, sub_self, zero_div]

/-- For `‖w‖ < 1`, `cayleyInvComplex τ₀ w` lies in the upper half-plane. -/
theorem im_cayleyInvComplex_pos (τ₀ : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (cayleyInvComplex τ₀ w).im := by
  let u : Complex.UnitDisc := Complex.UnitDisc.mk w hw
  have him := ((UpperHalfPlane.discCoordinateHomeomorph τ₀).symm u).im_pos
  rwa [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply] at him

/-- The inverse Cayley map `S_{τ₀}⁻¹ : {w : ℂ | ‖w‖ < 1} → ℍ`. -/
def cayleyInv (τ₀ : ℍ) (w : ℂ) (hw : ‖w‖ < 1) : ℍ :=
  ⟨cayleyInvComplex τ₀ w, im_cayleyInvComplex_pos τ₀ hw⟩

/-- Definitional unfolding of `cayleyInv`. -/
theorem cayleyInv_def (τ₀ : ℍ) (w : ℂ) (hw : ‖w‖ < 1) :
    cayleyInv τ₀ w hw = ⟨cayleyInvComplex τ₀ w, im_cayleyInvComplex_pos τ₀ hw⟩ := by rfl

/-- Complex coercion of `cayleyInv τ₀ w hw`. -/
@[simp, grind =] theorem coe_cayleyInv (τ₀ : ℍ) (w : ℂ) (hw : ‖w‖ < 1) :
    (cayleyInv τ₀ w hw : ℂ) = cayleyInvComplex τ₀ w := by rfl

/-- Left-inverse property `S_{τ₀}⁻¹(S_{τ₀}(τ)) = τ`. -/
@[simp] theorem cayleyInv_cayleyMap (τ₀ τ : ℍ) :
    cayleyInv τ₀ (cayleyMap τ₀ τ) (cayleyMap_norm_lt_one τ₀ τ) = τ := by
  have hden := UpperHalfPlane.coe_sub_conj_ne_zero τ₀ τ
  have hτ₀ := UpperHalfPlane.coe_sub_conj_ne_zero τ₀ τ₀
  have h1 : 1 - cayleyMap τ₀ τ ≠ 0 := by
    rw [cayleyMap_def, one_sub_div hden]; exact div_ne_zero (by simpa using hτ₀) hden
  apply UpperHalfPlane.ext
  rw [coe_cayleyInv, cayleyInvComplex_def, div_eq_iff h1, cayleyMap_def]
  field_simp; ring

/-- Right-inverse property `S_{τ₀}(S_{τ₀}⁻¹(w)) = w` on the open unit disc. -/
@[simp] theorem cayleyMap_cayleyInv (τ₀ : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    cayleyMap τ₀ (cayleyInv τ₀ w hw) = w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hw; exact lt_irrefl 1 hw
  have hden := UpperHalfPlane.coe_sub_conj_ne_zero τ₀ (cayleyInv τ₀ w hw)
  rw [cayleyMap_def, div_eq_iff hden, coe_cayleyInv, cayleyInvComplex_def]
  field_simp [h1]; ring

/-- The inverse Cayley map sends `0` to the basepoint `τ₀`. -/
@[simp] theorem cayleyInv_zero (τ₀ : ℍ) : cayleyInv τ₀ 0 (by simp) = τ₀ := by
  apply UpperHalfPlane.ext; simp [cayleyInvComplex_def]

/-- `cayleyInvComplex τ₀` is complex analytic away from `w = 1`. -/
theorem analyticAt_cayleyInvComplex (τ₀ : ℍ) {w : ℂ} (hw : w ≠ 1) :
    AnalyticAt ℂ (cayleyInvComplex τ₀) w := by
  have hfun : cayleyInvComplex τ₀ =
      fun u ↦ ((τ₀ : ℂ) - starRingEnd ℂ (τ₀ : ℂ) * u) / (1 - u) := by
    ext u; rw [cayleyInvComplex_def]
  rw [hfun]
  exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hw.symm)

/-- Real-ray formula for `cayleyInv tauSq` on `(-1, 1)`. -/
theorem cayleyInv_tauSq_ofReal {w : ℝ} (hw : |w| < 1) :
    (cayleyInv tauSq (w : ℂ) (by simpa using hw) : ℂ) =
      (((1 + w) / (1 - w) : ℝ) : ℂ) * Complex.I := by
  have h1c : (1 - (w : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (ne_of_gt (lt_of_abs_lt hw))
  rw [coe_cayleyInv, cayleyInvComplex_def, tauSq_coe, Complex.conj_I]
  push_cast; field_simp [h1c]; ring

/-- Real-ray formula for `cayleyInv tauHex` on `(-1, 1)`. -/
theorem cayleyInv_tauHex_ofReal {w : ℝ} (hw : |w| < 1) :
    (cayleyInv tauHex (w : ℂ) (by simpa using hw) : ℂ) =
      (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 * ((1 + w) / (1 - w)) : ℝ) : ℂ) * Complex.I := by
  have h1c : (1 - (w : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (ne_of_gt (lt_of_abs_lt hw))
  have htau : (tauHex : ℂ) = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (tauHex : ℂ), UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      tauHex_re, tauHex_im]
    push_cast; ring
  have hconj : starRingEnd ℂ (tauHex : ℂ) =
      (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [htau]
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [coe_cayleyInv, cayleyInvComplex_def, hconj, htau]
  push_cast; field_simp [h1c]; ring

/-! ### 3. Order-3 and Order-2 Elliptic Quotient Invariance -/

/-- The order-3 stabilizer matrix `[[1, -1], [1, 0]]` in `SL₂(ℤ)` fixing `tauHex`, acting by
`τ ↦ (τ - 1) / τ`. -/
def hexStabMat : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else 0),
    by simp [Matrix.det_fin_two]⟩

/-- Definitional unfolding of `hexStabMat`. -/
theorem hexStabMat_def :
    hexStabMat =
      ⟨Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else 0),
        by simp [Matrix.det_fin_two]⟩ := by rfl

private lemma hexStabMat_coe_entries :
    (hexStabMat : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (hexStabMat : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 ∧
      (hexStabMat : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 ∧
      (hexStabMat : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit Möbius action `hexStabMat • τ = (τ - 1) / τ`. -/
theorem hexStabMat_smul_coe (τ : ℍ) :
    ((hexStabMat • τ : ℍ) : ℂ) = ((τ : ℂ) - 1) / (τ : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rcases hexStabMat_coe_entries with ⟨h00, h01, h10, h11⟩
  simp [h00, h01, h10, h11, sub_eq_add_neg]

/-- `hexStabMat` fixes `tauHex`. -/
theorem hexStabMat_smul_tauHex : hexStabMat • tauHex = tauHex := by
  apply UpperHalfPlane.ext
  rw [hexStabMat_smul_coe, div_eq_iff (UpperHalfPlane.ne_zero tauHex),
    tauHex_coe_eq_rho_add_one]
  linear_combination -UpperHalfPlane.ρ_sq

/-- `hexStabMat ^ 3 = -1` in `SL₂(ℤ)` (order `3` in `PSL₂(ℤ)`). -/
theorem hexStabMat_pow_three : hexStabMat ^ 3 = -1 := by
  apply Subtype.ext
  rcases hexStabMat_coe_entries with ⟨h00, h01, h10, h11⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      h00, h01, h10, h11]

private lemma rho_cube : (UpperHalfPlane.ρ : ℂ) ^ 3 = 1 := by
  linear_combination ((UpperHalfPlane.ρ : ℂ) - 1) * UpperHalfPlane.ρ_sq

private lemma conj_tauHex_div_tauHex :
    starRingEnd ℂ (tauHex : ℂ) / (tauHex : ℂ) = (UpperHalfPlane.ρ : ℂ) ^ 2 := by
  have htau : (tauHex : ℂ) = (UpperHalfPlane.ρ : ℂ) + 1 := tauHex_coe_eq_rho_add_one
  have hne : (UpperHalfPlane.ρ : ℂ) + 1 ≠ 0 := htau ▸ UpperHalfPlane.ne_zero tauHex
  have hconj : starRingEnd ℂ (tauHex : ℂ) = -(UpperHalfPlane.ρ : ℂ) := by
    rw [htau, map_add, map_one]
    apply Complex.ext <;> [ (simp [UpperHalfPlane.re_ρ]; norm_num); simp [UpperHalfPlane.ρ] ]
  rw [hconj, htau, div_eq_iff hne]
  linear_combination -(UpperHalfPlane.ρ : ℂ) * UpperHalfPlane.ρ_sq

private lemma cayleyMap_hexStabMat_smul (τ : ℍ) :
    cayleyMap tauHex (hexStabMat • τ) = (UpperHalfPlane.ρ : ℂ) ^ 2 * cayleyMap tauHex τ := by
  have hfix : (hexStabMat : GL (Fin 2) ℝ) • tauHex = tauHex := by
    rw [← ModularGroup.sl_moeb, hexStabMat_smul_tauHex]
  have hden : UpperHalfPlane.denom (hexStabMat : GL (Fin 2) ℝ) tauHex = (tauHex : ℂ) := by
    rcases hexStabMat_coe_entries with ⟨_, _, h10, h11⟩
    rw [ModularGroup.denom_apply]; simp [h10, h11]
  rw [cayleyMap_def, cayleyMap_def, ← UpperHalfPlane.discCoordinate_def,
    ← UpperHalfPlane.discCoordinate_def, ModularGroup.sl_moeb,
    UpperHalfPlane.discCoordinate_smul_of_smul_eq_self (by simp) hfix τ, hden,
    conj_tauHex_div_tauHex]

/-- Order-3 quotient invariance of the Cayley coordinate around `tauHex`:
`S(hexStabMat • τ)^3 = S(τ)^3`. -/
theorem cayleyMap_hexStabMat_smul_pow_three (τ : ℍ) :
    (cayleyMap tauHex (hexStabMat • τ)) ^ 3 = (cayleyMap tauHex τ) ^ 3 := by
  rw [cayleyMap_hexStabMat_smul, mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, rho_cube,
    one_pow, one_mul]

/-- The modular invariant `j ∘ S⁻¹` around `tauHex` is invariant under multiplication by cube
roots of unity. -/
theorem j_cayleyInv_tauHex_mul_cubeRoot {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ζ ^ 3 = 1)
    (hζw : ‖ζ * w‖ < 1) :
    TauCeti.ModularForm.j (cayleyInv tauHex (ζ * w) hζw) =
      TauCeti.ModularForm.j (cayleyInv tauHex w hw) := by
  set τ : ℍ := cayleyInv tauHex w hw
  set μ : ℂ := (UpperHalfPlane.ρ : ℂ) ^ 2
  have hμ3 : μ ^ 3 = 1 := by dsimp [μ]; rw [← pow_mul, mul_comm 2 3, pow_mul, rho_cube, one_pow]
  have hμ1 : 1 + μ + μ ^ 2 = 0 := by
    dsimp [μ]
    have h4 : (UpperHalfPlane.ρ : ℂ) ^ 4 = (UpperHalfPlane.ρ : ℂ) := by
      linear_combination (UpperHalfPlane.ρ : ℂ) * rho_cube
    linear_combination h4 + UpperHalfPlane.ρ_sq
  have hfac : (ζ - 1) * (ζ - μ) * (ζ - μ ^ 2) = 0 := by
    linear_combination hζ - (ζ ^ 2 - ζ) * hμ1 + (ζ - 1) * hμ3
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hζ1 : ζ = 1 := sub_eq_zero.mp h1; subst hζ1
      congr 1; apply UpperHalfPlane.ext; simp [τ]
    · have hζμ : ζ = μ := sub_eq_zero.mp h2; subst hζμ
      have heq : cayleyInv tauHex (μ * w) hζw = hexStabMat • τ := by
        rw [← cayleyInv_cayleyMap tauHex (hexStabMat • τ)]
        congr 1; rw [cayleyMap_hexStabMat_smul τ, cayleyMap_cayleyInv]
      rw [heq, TauCeti.ModularForm.j_smul_SL2Z]
  · have hζμ2 : ζ = μ ^ 2 := sub_eq_zero.mp h3; subst hζμ2
    have heq : cayleyInv tauHex (μ ^ 2 * w) hζw = hexStabMat • (hexStabMat • τ) := by
      rw [← cayleyInv_cayleyMap tauHex (hexStabMat • (hexStabMat • τ))]
      congr 1
      rw [cayleyMap_hexStabMat_smul (hexStabMat • τ), cayleyMap_hexStabMat_smul τ,
        cayleyMap_cayleyInv, pow_two, mul_assoc]
    rw [heq, TauCeti.ModularForm.j_smul_SL2Z, TauCeti.ModularForm.j_smul_SL2Z]

/-- `SL₂(ℤ)`-orbit relation between the Cayley coordinates around `tauHexAlt` and `tauHex`:
`j(S_{tauHexAlt}⁻¹(w)) = j(S_{tauHex}⁻¹(-w))`. -/
theorem j_cayleyInv_tauHexAlt_eq_j_cayleyInv_tauHex_neg {w : ℂ} (hw : ‖w‖ < 1) :
    TauCeti.ModularForm.j (cayleyInv tauHexAlt w hw) =
      TauCeti.ModularForm.j (cayleyInv tauHex (-w) (by simpa using hw)) := by
  set τ' : ℍ := cayleyInv tauHexAlt w hw
  set τ : ℍ := hexAltMat⁻¹ • τ'
  have hsmul : hexAltMat • τ = τ' := smul_inv_smul hexAltMat τ'
  have hden : UpperHalfPlane.denom (hexAltMat : GL (Fin 2) ℝ) tauHex =
      (UpperHalfPlane.ρ : ℂ) + 2 := by
    rcases hexAltMat_coe_entries with ⟨_, _, h10, h11⟩
    rw [ModularGroup.denom_apply]; simp [h10, h11, tauHex_coe_eq_rho_add_one]; ring
  have hden_ne : (UpperHalfPlane.ρ : ℂ) + 2 ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp [UpperHalfPlane.ρ] at him
  have hmult :
      starRingEnd ℂ (UpperHalfPlane.denom (hexAltMat : GL (Fin 2) ℝ) tauHex) /
          UpperHalfPlane.denom (hexAltMat : GL (Fin 2) ℝ) tauHex =
        -(UpperHalfPlane.ρ : ℂ) := by
    rw [hden, div_eq_iff hden_ne]
    have hconj : starRingEnd ℂ (UpperHalfPlane.ρ : ℂ) = -1 - (UpperHalfPlane.ρ : ℂ) := by
      apply Complex.ext
      · simp [UpperHalfPlane.ρ]; norm_num
      · simp [UpperHalfPlane.ρ]
    rw [map_add, map_ofNat, hconj]
    linear_combination UpperHalfPlane.ρ_sq
  have hmap : w = -(UpperHalfPlane.ρ : ℂ) * cayleyMap tauHex τ := by
    calc
      w = cayleyMap tauHexAlt τ' := (cayleyMap_cayleyInv tauHexAlt hw).symm
      _ = cayleyMap ((hexAltMat : GL (Fin 2) ℝ) • tauHex) ((hexAltMat : GL (Fin 2) ℝ) • τ) := by
          rw [← ModularGroup.sl_moeb, ← ModularGroup.sl_moeb, tauHexAlt_eq_smul_tauHex, hsmul]
      _ = -(UpperHalfPlane.ρ : ℂ) * cayleyMap tauHex τ := by
          rw [cayleyMap_def, cayleyMap_def, ← UpperHalfPlane.discCoordinate_def,
            ← UpperHalfPlane.discCoordinate_def, UpperHalfPlane.discCoordinate_smul (by simp),
            hmult]
  have hζ : ((UpperHalfPlane.ρ : ℂ) ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, rho_cube, one_pow]
  have hnorm_neg : ‖-w‖ < 1 := by simpa using hw
  have hnorm_rot : ‖(UpperHalfPlane.ρ : ℂ) ^ 2 * (-w)‖ < 1 := by
    simpa [norm_mul, norm_pow, UpperHalfPlane.norm_ρ] using hw
  have hτ : τ = cayleyInv tauHex ((UpperHalfPlane.ρ : ℂ) ^ 2 * (-w)) hnorm_rot := by
    rw [← cayleyInv_cayleyMap tauHex τ]
    congr 1
    calc
      cayleyMap tauHex τ = (UpperHalfPlane.ρ : ℂ) ^ 3 * cayleyMap tauHex τ := by
        rw [rho_cube, one_mul]
      _ = (UpperHalfPlane.ρ : ℂ) ^ 2 * (-w) := by rw [hmap]; ring
  calc
    TauCeti.ModularForm.j τ' = TauCeti.ModularForm.j (hexAltMat • τ) := by rw [hsmul]
    _ = TauCeti.ModularForm.j τ := TauCeti.ModularForm.j_smul_SL2Z hexAltMat τ
    _ = TauCeti.ModularForm.j (cayleyInv tauHex ((UpperHalfPlane.ρ : ℂ) ^ 2 * (-w)) hnorm_rot) :=
        by rw [hτ]
    _ = TauCeti.ModularForm.j (cayleyInv tauHex (-w) hnorm_neg) :=
        j_cayleyInv_tauHex_mul_cubeRoot hnorm_neg hζ hnorm_rot

/-- Order-2 equivariance of the Cayley coordinate around `tauSq = i` under `S : τ ↦ -1/τ`. -/
theorem cayleyMap_S_smul_tauSq (τ : ℍ) :
    cayleyMap tauSq (ModularGroup.S • τ) = -cayleyMap tauSq τ := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hden1 := UpperHalfPlane.coe_sub_conj_ne_zero tauSq τ
  have hden2 := UpperHalfPlane.coe_sub_conj_ne_zero tauSq (ModularGroup.S • τ)
  simp only [tauSq_coe, Complex.conj_I, sub_neg_eq_add] at hden1 hden2
  rw [ModularGroup.coe_S_smul] at hden2
  rw [cayleyMap_def, cayleyMap_def]
  simp only [tauSq_coe, Complex.conj_I, sub_neg_eq_add, ModularGroup.coe_S_smul]
  rw [← neg_div, div_eq_div_iff hden2 hden1]
  field_simp [hτ]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Order-2 quotient invariance of the Cayley coordinate around `tauSq = i`:
`S(S • τ)^2 = S(τ)^2`. -/
theorem cayleyMap_S_smul_tauSq_sq (τ : ℍ) :
    (cayleyMap tauSq (ModularGroup.S • τ)) ^ 2 = (cayleyMap tauSq τ) ^ 2 := by
  rw [cayleyMap_S_smul_tauSq, neg_sq]

/-- The modular invariant `j ∘ S⁻¹` around `tauSq` is an even function on the unit disc. -/
theorem j_cayleyInv_tauSq_neg {w : ℂ} (hw : ‖w‖ < 1) :
    TauCeti.ModularForm.j (cayleyInv tauSq (-w) (by simpa using hw)) =
      TauCeti.ModularForm.j (cayleyInv tauSq w hw) := by
  set τ : ℍ := cayleyInv tauSq w hw
  have heq : cayleyInv tauSq (-w) (by simpa using hw) = ModularGroup.S • τ := by
    rw [← cayleyInv_cayleyMap tauSq (ModularGroup.S • τ)]
    congr 1; rw [cayleyMap_S_smul_tauSq, cayleyMap_cayleyInv]
  rw [heq, TauCeti.ModularForm.j_smul_SL2Z]

/-! ### 4. Chowla–Selberg Periods and Rescaled Maps -/

/-- The Chowla–Selberg period `Ω_hex = (6π)^(-1/2) (Γ(1/3) / Γ(2/3))^(3/2)` at `tauHex`. -/
def omegaHex : ℝ :=
  (Real.sqrt (6 * Real.pi))⁻¹ * (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `omegaHex`. -/
theorem omegaHex_def :
    omegaHex =
      (Real.sqrt (6 * Real.pi))⁻¹ * (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ ((3 : ℝ) / 2) :=
  by rfl

/-- The Chowla–Selberg period `Ω_sq = (8π)^(-1/2) (Γ(1/4) / Γ(3/4))` at `tauSq`. -/
def omegaSq : ℝ :=
  (Real.sqrt (8 * Real.pi))⁻¹ * (Real.Gamma (1 / 4) / Real.Gamma (3 / 4))

/-- Definitional unfolding of `omegaSq`. -/
theorem omegaSq_def :
    omegaSq = (Real.sqrt (8 * Real.pi))⁻¹ * (Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) := by rfl

/-- The hexagonal rescaling factor `2π Ω_hex²`. -/
def scaleHex : ℝ := 2 * Real.pi * omegaHex ^ 2

/-- Definitional unfolding of `scaleHex`. -/
theorem scaleHex_def : scaleHex = 2 * Real.pi * omegaHex ^ 2 := by rfl

/-- The square rescaling factor `2π Ω_sq²`. -/
def scaleSq : ℝ := 2 * Real.pi * omegaSq ^ 2

/-- Definitional unfolding of `scaleSq`. -/
theorem scaleSq_def : scaleSq = 2 * Real.pi * omegaSq ^ 2 := by rfl

/-- Positivity of `omegaHex`. -/
theorem omegaHex_pos : 0 < omegaHex := by have := Real.pi_pos; rw [omegaHex_def]; positivity

/-- Positivity of `omegaSq`. -/
theorem omegaSq_pos : 0 < omegaSq := by have := Real.pi_pos; rw [omegaSq_def]; positivity

/-- Positivity of `scaleHex`. -/
theorem scaleHex_pos : 0 < scaleHex := by
  have := Real.pi_pos; have := omegaHex_pos; rw [scaleHex_def]; positivity

/-- Positivity of `scaleSq`. -/
theorem scaleSq_pos : 0 < scaleSq := by
  have := Real.pi_pos; have := omegaSq_pos; rw [scaleSq_def]; positivity

/-- Closed-form simplification `scaleHex = (1 / 3) * (Γ(1/3) / Γ(2/3))^3`. -/
theorem scaleHex_eq : scaleHex = (1 / 3 : ℝ) * (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ 3 := by
  set r : ℝ := Real.Gamma (1 / 3) / Real.Gamma (2 / 3)
  have hr : 0 ≤ r := by positivity
  have hpi := Real.pi_pos
  have hsq : (Real.sqrt (6 * Real.pi))⁻¹ ^ 2 = (6 * Real.pi)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hr3 : (r ^ ((3 : ℝ) / 2)) ^ 2 = r ^ 3 := by
    calc (r ^ ((3 : ℝ) / 2)) ^ 2 = (r ^ ((3 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) :=
            (Real.rpow_natCast _ 2).symm
      _ = r ^ (((3 : ℝ) / 2) * 2) := (Real.rpow_mul hr _ _).symm
      _ = r ^ ((3 : ℕ) : ℝ) := by norm_num
      _ = r ^ 3 := Real.rpow_natCast r 3
  rw [scaleHex_def, omegaHex_def, mul_pow, hsq, hr3]; field_simp [hpi.ne']; ring

/-- Closed-form simplification `scaleSq = (1 / 4) * (Γ(1/4) / Γ(3/4))^2`. -/
theorem scaleSq_eq : scaleSq = (1 / 4 : ℝ) * (Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) ^ 2 := by
  have hpi := Real.pi_pos
  have hsq : (Real.sqrt (8 * Real.pi))⁻¹ ^ 2 = (8 * Real.pi)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [scaleSq_def, omegaSq_def, mul_pow, hsq]; field_simp [hpi.ne']; ring

private lemma norm_div_ofReal_lt_one {w : ℂ} {c : ℝ} (hc : 0 < c) (hw : ‖w‖ < c) :
    ‖w / (c : ℂ)‖ < 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_lt_one hc]; exact hw

/-- Rescaled Cayley map `s_hex(τ) = scaleHex * S_{tauHex}(τ)` around `tauHex`. -/
def rescaledMapHex (τ : ℍ) : ℂ := (scaleHex : ℂ) * cayleyMap tauHex τ

/-- Definitional unfolding of `rescaledMapHex`. -/
theorem rescaledMapHex_def (τ : ℍ) : rescaledMapHex τ = (scaleHex : ℂ) * cayleyMap tauHex τ := by
  rfl

/-- Rescaled Cayley map `s_sq(τ) = scaleSq * S_{tauSq}(τ)` around `tauSq`. -/
def rescaledMapSq (τ : ℍ) : ℂ := (scaleSq : ℂ) * cayleyMap tauSq τ

/-- Definitional unfolding of `rescaledMapSq`. -/
theorem rescaledMapSq_def (τ : ℍ) : rescaledMapSq τ = (scaleSq : ℂ) * cayleyMap tauSq τ := by rfl

/-- Rescaled Cayley map `s_hex^alt(τ) = scaleHex * S_{tauHexAlt}(τ)` around `tauHexAlt`. -/
def rescaledMapHexAlt (τ : ℍ) : ℂ := (scaleHex : ℂ) * cayleyMap tauHexAlt τ

/-- Definitional unfolding of `rescaledMapHexAlt`. -/
theorem rescaledMapHexAlt_def (τ : ℍ) :
    rescaledMapHexAlt τ = (scaleHex : ℂ) * cayleyMap tauHexAlt τ := by rfl

/-- `‖rescaledMapHex τ‖ < scaleHex` for every `τ ∈ ℍ`. -/
theorem rescaledMapHex_norm_lt (τ : ℍ) : ‖rescaledMapHex τ‖ < scaleHex := by
  rw [rescaledMapHex_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le]
  simpa using mul_lt_mul_of_pos_left (cayleyMap_norm_lt_one tauHex τ) scaleHex_pos

/-- `‖rescaledMapSq τ‖ < scaleSq` for every `τ ∈ ℍ`. -/
theorem rescaledMapSq_norm_lt (τ : ℍ) : ‖rescaledMapSq τ‖ < scaleSq := by
  rw [rescaledMapSq_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le]
  simpa using mul_lt_mul_of_pos_left (cayleyMap_norm_lt_one tauSq τ) scaleSq_pos

/-- `‖rescaledMapHexAlt τ‖ < scaleHex` for every `τ ∈ ℍ`. -/
theorem rescaledMapHexAlt_norm_lt (τ : ℍ) : ‖rescaledMapHexAlt τ‖ < scaleHex := by
  rw [rescaledMapHexAlt_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le]
  simpa using mul_lt_mul_of_pos_left (cayleyMap_norm_lt_one tauHexAlt τ) scaleHex_pos

/-- Inverse of `rescaledMapHex` on the disc `{w : ℂ | ‖w‖ < scaleHex}`. -/
def rescaledInvHex (w : ℂ) (hw : ‖w‖ < scaleHex) : ℍ :=
  cayleyInv tauHex (w / (scaleHex : ℂ)) (norm_div_ofReal_lt_one scaleHex_pos hw)

/-- Complex coercion of `rescaledInvHex`. -/
@[simp, grind =] theorem coe_rescaledInvHex (w : ℂ) (hw : ‖w‖ < scaleHex) :
    (rescaledInvHex w hw : ℂ) = cayleyInvComplex tauHex (w / (scaleHex : ℂ)) := by rfl

/-- Definitional unfolding of `rescaledInvHex`. -/
theorem rescaledInvHex_def (w : ℂ) (hw : ‖w‖ < scaleHex) :
    rescaledInvHex w hw = cayleyInv tauHex (w / (scaleHex : ℂ))
      (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le,
        div_lt_one scaleHex_pos]; exact hw) := by rfl

/-- Inverse of `rescaledMapSq` on the disc `{w : ℂ | ‖w‖ < scaleSq}`. -/
def rescaledInvSq (w : ℂ) (hw : ‖w‖ < scaleSq) : ℍ :=
  cayleyInv tauSq (w / (scaleSq : ℂ)) (norm_div_ofReal_lt_one scaleSq_pos hw)

/-- Complex coercion of `rescaledInvSq`. -/
@[simp, grind =] theorem coe_rescaledInvSq (w : ℂ) (hw : ‖w‖ < scaleSq) :
    (rescaledInvSq w hw : ℂ) = cayleyInvComplex tauSq (w / (scaleSq : ℂ)) := by rfl

/-- Definitional unfolding of `rescaledInvSq`. -/
theorem rescaledInvSq_def (w : ℂ) (hw : ‖w‖ < scaleSq) :
    rescaledInvSq w hw = cayleyInv tauSq (w / (scaleSq : ℂ))
      (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le,
        div_lt_one scaleSq_pos]; exact hw) := by rfl

/-- Inverse of `rescaledMapHexAlt` on the disc `{w : ℂ | ‖w‖ < scaleHex}`. -/
def rescaledInvHexAlt (w : ℂ) (hw : ‖w‖ < scaleHex) : ℍ :=
  cayleyInv tauHexAlt (w / (scaleHex : ℂ)) (norm_div_ofReal_lt_one scaleHex_pos hw)

/-- Complex coercion of `rescaledInvHexAlt`. -/
@[simp, grind =] theorem coe_rescaledInvHexAlt (w : ℂ) (hw : ‖w‖ < scaleHex) :
    (rescaledInvHexAlt w hw : ℂ) = cayleyInvComplex tauHexAlt (w / (scaleHex : ℂ)) := by rfl

/-- Definitional unfolding of `rescaledInvHexAlt`. -/
theorem rescaledInvHexAlt_def (w : ℂ) (hw : ‖w‖ < scaleHex) :
    rescaledInvHexAlt w hw = cayleyInv tauHexAlt (w / (scaleHex : ℂ))
      (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le,
        div_lt_one scaleHex_pos]; exact hw) := by rfl

/-- Order-3 stabilizer invariance of the rescaled hexagonal map:
`s_hex(hexStabMat • τ)^3 = s_hex(τ)^3`. -/
theorem rescaledMapHex_hexStabMat_pow_three (τ : ℍ) :
    (rescaledMapHex (hexStabMat • τ)) ^ 3 = (rescaledMapHex τ) ^ 3 := by
  rw [rescaledMapHex_def, rescaledMapHex_def, mul_pow, mul_pow,
    cayleyMap_hexStabMat_smul_pow_three]

/-- Right-inverse identity `s_hex(s_hex⁻¹(w)) = w`. -/
@[simp] theorem rescaledMapHex_rescaledInvHex {w : ℂ} (hw : ‖w‖ < scaleHex) :
    rescaledMapHex (rescaledInvHex w hw) = w := by
  rw [rescaledMapHex_def, rescaledInvHex_def, cayleyMap_cayleyInv]
  exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr scaleHex_pos.ne')

/-- Left-inverse identity `s_hex⁻¹(s_hex(τ)) = τ`. -/
@[simp] theorem rescaledInvHex_rescaledMapHex (τ : ℍ) :
    rescaledInvHex (rescaledMapHex τ) (rescaledMapHex_norm_lt τ) = τ := by
  apply UpperHalfPlane.ext
  have h1 : rescaledMapHex τ / (scaleHex : ℂ) = cayleyMap tauHex τ := by
    rw [rescaledMapHex_def]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr scaleHex_pos.ne')
  rw [coe_rescaledInvHex, h1, ← coe_cayleyInv tauHex (cayleyMap tauHex τ)
    (cayleyMap_norm_lt_one tauHex τ), cayleyInv_cayleyMap]

/-- Right-inverse identity `s_sq(s_sq⁻¹(w)) = w`. -/
@[simp] theorem rescaledMapSq_rescaledInvSq {w : ℂ} (hw : ‖w‖ < scaleSq) :
    rescaledMapSq (rescaledInvSq w hw) = w := by
  rw [rescaledMapSq_def, rescaledInvSq_def, cayleyMap_cayleyInv]
  exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr scaleSq_pos.ne')

/-- Left-inverse identity `s_sq⁻¹(s_sq(τ)) = τ`. -/
@[simp] theorem rescaledInvSq_rescaledMapSq (τ : ℍ) :
    rescaledInvSq (rescaledMapSq τ) (rescaledMapSq_norm_lt τ) = τ := by
  apply UpperHalfPlane.ext
  have h1 : rescaledMapSq τ / (scaleSq : ℂ) = cayleyMap tauSq τ := by
    rw [rescaledMapSq_def]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr scaleSq_pos.ne')
  rw [coe_rescaledInvSq, h1, ← coe_cayleyInv tauSq (cayleyMap tauSq τ)
    (cayleyMap_norm_lt_one tauSq τ), cayleyInv_cayleyMap]

/-- Right-inverse identity `s_hex^alt((s_hex^alt)⁻¹(w)) = w`. -/
@[simp] theorem rescaledMapHexAlt_rescaledInvHexAlt {w : ℂ} (hw : ‖w‖ < scaleHex) :
    rescaledMapHexAlt (rescaledInvHexAlt w hw) = w := by
  rw [rescaledMapHexAlt_def, rescaledInvHexAlt_def, cayleyMap_cayleyInv]
  exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr scaleHex_pos.ne')

/-- Left-inverse identity `(s_hex^alt)⁻¹(s_hex^alt(τ)) = τ`. -/
@[simp] theorem rescaledInvHexAlt_rescaledMapHexAlt (τ : ℍ) :
    rescaledInvHexAlt (rescaledMapHexAlt τ) (rescaledMapHexAlt_norm_lt τ) = τ := by
  apply UpperHalfPlane.ext
  have h1 : rescaledMapHexAlt τ / (scaleHex : ℂ) = cayleyMap tauHexAlt τ := by
    rw [rescaledMapHexAlt_def]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr scaleHex_pos.ne')
  rw [coe_rescaledInvHexAlt, h1, ← coe_cayleyInv tauHexAlt (cayleyMap tauHexAlt τ)
    (cayleyMap_norm_lt_one tauHexAlt τ), cayleyInv_cayleyMap]

/-- `j(s_hex^alt⁻¹(w)) = j(s_hex⁻¹(-w))` for all `‖w‖ < scaleHex`. -/
theorem j_rescaledInvHexAlt_eq_j_rescaledInvHex_neg {w : ℂ} (hw : ‖w‖ < scaleHex) :
    TauCeti.ModularForm.j (rescaledInvHexAlt w hw) =
      TauCeti.ModularForm.j (rescaledInvHex (-w) (by simpa using hw)) := by
  rw [rescaledInvHexAlt_def, rescaledInvHex_def,
    j_cayleyInv_tauHexAlt_eq_j_cayleyInv_tauHex_neg (norm_div_ofReal_lt_one scaleHex_pos hw)]
  congr 1; apply UpperHalfPlane.ext; rw [coe_cayleyInv, coe_cayleyInv, neg_div]

/-! ### 5. Elliptic Taylor Expansion and Zagier's Modular Derivative Formula -/

/-- Zagier's weight-`k` modular derivative `∂_k f = -R̃_{τ, k} f`. -/
def zagierDeriv (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) : ℂ := -ModularForm.normMaassRaising k f τ

/-- Definitional unfolding of `zagierDeriv`. -/
theorem zagierDeriv_def (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    zagierDeriv k f τ = -ModularForm.normMaassRaising k f τ := by rfl

/-- Pointwise evaluation of `zagierDeriv`. -/
@[simp, grind =] theorem zagierDeriv_apply (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    zagierDeriv k f τ = -ModularForm.normMaassRaising k f τ := by rfl

/-- The `n`-th iterated Zagier modular derivative `∂^n f = (-1)^n R̃^n_{τ, k} f`. -/
def iterZagierDeriv (k : ℂ) (n : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (-1 : ℂ) ^ n * ModularForm.iterNormMaassRaising k n f τ

/-- Definitional unfolding of `iterZagierDeriv`. -/
theorem iterZagierDeriv_def (k : ℂ) (n : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    iterZagierDeriv k n f τ = (-1 : ℂ) ^ n * ModularForm.iterNormMaassRaising k n f τ := by rfl

/-- Pointwise evaluation of `iterZagierDeriv`. -/
@[simp, grind =] theorem iterZagierDeriv_apply (k : ℂ) (n : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    iterZagierDeriv k n f τ = (-1 : ℂ) ^ n * ModularForm.iterNormMaassRaising k n f τ := by rfl

/-- Zero-th iterated Zagier derivative is the identity. -/
theorem iterZagierDeriv_zero (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    iterZagierDeriv k 0 f τ = f τ := by simp

/-- First iterated Zagier derivative equals `zagierDeriv`. -/
theorem iterZagierDeriv_one (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    iterZagierDeriv k 1 f τ = zagierDeriv k f τ := by simp

private lemma mdifferentiable_dUpperHalfPlane {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (ModularForm.dUpperHalfPlane f) := by
  have hhol := (ModularForm.isHolomorphicOnUpperHalfPlane_iff f).mpr hf
  have hderiv := (UpperHalfPlane.mdifferentiable_iff.mp hf).deriv
    UpperHalfPlane.isOpen_upperHalfPlaneSet
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine hderiv.congr fun w hw ↦ ?_
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact ModularForm.dUpperHalfPlane_eq_deriv_of_holomorphic hhol ⟨w, hw⟩

private lemma iterate_dUpperHalfPlane_eq_iteratedDeriv {f : ℍ → ℂ} (hf : MDiff f) (j : ℕ)
    (τ : ℍ) :
    (ModularForm.dUpperHalfPlane^[j] f) τ =
      iteratedDeriv j (f ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
  induction j generalizing f with
  | zero => simp [UpperHalfPlane.ofComplex_apply]
  | succ j ih =>
    have hhol := (ModularForm.isHolomorphicOnUpperHalfPlane_iff f).mpr hf
    have hev : (ModularForm.dUpperHalfPlane f ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds (τ : ℂ)]
        deriv (f ∘ UpperHalfPlane.ofComplex) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      exact ModularForm.dUpperHalfPlane_eq_deriv_of_holomorphic hhol ⟨w, hw⟩
    rw [Function.iterate_succ_apply, ih (mdifferentiable_dUpperHalfPlane hf),
      hev.iteratedDeriv_eq, ← iteratedDeriv_succ']

private lemma iteratedDeriv_comp_add_const_mul_zero (j : ℕ) {F : ℂ → ℂ} {a c : ℂ}
    (hF : AnalyticAt ℂ F a) :
    iteratedDeriv j (fun u : ℂ ↦ F (a + c * u)) 0 = c ^ j * iteratedDeriv j F a := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    have hevF : ∀ᶠ w in nhds a, DifferentiableAt ℂ F w :=
      hF.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt
    have hcont : Continuous (fun u : ℂ ↦ a + c * u) := by fun_prop
    have hevD : deriv (fun v : ℂ ↦ F (a + c * v)) =ᶠ[nhds (0 : ℂ)]
        fun u : ℂ ↦ c * deriv F (a + c * u) := by
      filter_upwards [(hcont.tendsto 0).eventually (by simpa using hevF)] with u hu
      have hlin : HasDerivAt (fun v : ℂ ↦ a + c * v) c u := by
        simpa using ((hasDerivAt_id u).const_mul c).const_add a
      change deriv (F ∘ fun v : ℂ ↦ a + c * v) u = _
      rw [(hu.hasDerivAt.comp u hlin).deriv]; ring
    rw [iteratedDeriv_succ', hevD.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih hF.deriv,
      ← iteratedDeriv_succ', pow_succ']
    ring

private lemma mul_ringChoose_succ (x : ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * Ring.choose x (n + 1) = (x - (n : ℂ)) * Ring.choose x n := by
  have h := Ring.choose_smul_choose x (Nat.le_succ n)
  simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h
  linear_combination h

private lemma iteratedDeriv_inv_sub_mul_comp (m k : ℕ) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    iteratedDeriv m (fun w : ℂ ↦ (1 - w) ^ (-(k : ℤ)) * G (w / (1 - w))) 0 =
      ∑ j ∈ Finset.range (m + 1),
        ((m.factorial : ℂ) / (j.factorial : ℂ)) *
          Ring.choose ((k : ℂ) + (m : ℂ) - 1) (m - j) *
          iteratedDeriv j G 0 := by
  induction m generalizing k G with
  | zero => simp
  | succ m ih =>
    have hpow_an (n : ℕ) : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (-(n : ℤ))) 0 := by
      have heq : (fun w : ℂ ↦ (1 - w) ^ (-(n : ℤ))) = fun w : ℂ ↦ ((1 - w)⁻¹) ^ n := by
        ext w; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [heq]
      exact ((analyticAt_const.sub analyticAt_id).inv (by norm_num)).pow n
    have hfrac_an : AnalyticAt ℂ (fun w : ℂ ↦ w / (1 - w)) 0 :=
      analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by norm_num)
    have hcomp_an (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) :
        AnalyticAt ℂ (fun w : ℂ ↦ H (w / (1 - w))) 0 := hH.comp_of_eq hfrac_an (by simp)
    let H1 : ℂ → ℂ := fun w ↦ (1 - w) ^ (-((k + 1 : ℕ) : ℤ)) * G (w / (1 - w))
    let H2 : ℂ → ℂ := fun w ↦ (1 - w) ^ (-((k + 2 : ℕ) : ℤ)) * deriv G (w / (1 - w))
    have hH1_an : AnalyticAt ℂ H1 0 := (hpow_an (k + 1)).mul (hcomp_an G hG)
    have hH2_an : AnalyticAt ℂ H2 0 := (hpow_an (k + 2)).mul (hcomp_an (deriv G) hG.deriv)
    have hevG : ∀ᶠ u in nhds (0 : ℂ), DifferentiableAt ℂ G u :=
      hG.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt
    have hev_deriv : deriv (fun w : ℂ ↦ (1 - w) ^ (-(k : ℤ)) * G (w / (1 - w))) =ᶠ[nhds (0 : ℂ)]
        fun w ↦ (k : ℂ) * H1 w + H2 w := by
      have h1w : ∀ᶠ w in nhds (0 : ℂ), (1 - w : ℂ) ≠ 0 :=
        (continuousAt_const.sub continuousAt_id).eventually_ne (by simp)
      filter_upwards [h1w, hfrac_an.continuousAt.eventually (by simpa using hevG)] with w hw1 hwG
      have hd_sub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
      have hd_pow : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (-(k : ℤ)))
          ((k : ℂ) * (1 - w) ^ (-((k + 1 : ℕ) : ℤ))) w := by
        refine ((hasDerivAt_zpow (-(k : ℤ)) (1 - w) (Or.inl hw1)).comp w hd_sub).congr_deriv ?_
        rw [show (-(k : ℤ) - 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring]; push_cast; ring
      have hd_frac : HasDerivAt (fun u : ℂ ↦ u / (1 - u)) ((1 - w) ^ (-2 : ℤ)) w := by
        refine ((hasDerivAt_id w).fun_div hd_sub hw1).congr_deriv ?_
        simp only [id_eq, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
        field_simp [hw1]; ring
      have hd_prod : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (-(k : ℤ)) * G (u / (1 - u)))
          ((k : ℂ) * (1 - w) ^ (-((k + 1 : ℕ) : ℤ)) * G (w / (1 - w)) +
            (1 - w) ^ (-(k : ℤ)) * (deriv G (w / (1 - w)) * (1 - w) ^ (-2 : ℤ))) w :=
        hd_pow.fun_mul (hwG.hasDerivAt.comp w hd_frac)
      rw [hd_prod.deriv]
      dsimp only [H1, H2]
      have hzadd : (1 - w) ^ (-(k : ℤ)) * (1 - w) ^ (-2 : ℤ) =
          (1 - w) ^ (-((k + 2 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hw1]; congr 1; push_cast; ring
      linear_combination deriv G (w / (1 - w)) * hzadd
    rw [iteratedDeriv_succ', hev_deriv.iteratedDeriv_eq,
      iteratedDeriv_fun_add (f := fun w ↦ (k : ℂ) * H1 w) (g := H2)
        (analyticAt_const.mul hH1_an).contDiffAt hH2_an.contDiffAt,
      iteratedDeriv_const_mul_field, ih (k + 1) hG, ih (k + 2) hG.deriv]
    simp_rw [← iteratedDeriv_succ']
    rw [Finset.mul_sum, Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m,
      Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    have hx1 : ((k + 1 : ℕ) : ℂ) + (m : ℂ) - 1 = (k : ℂ) + (m : ℂ) := by push_cast; ring
    have hx2 : ((k + 2 : ℕ) : ℂ) + (m : ℂ) - 1 = (k : ℂ) + (m : ℂ) + 1 := by push_cast; ring
    have hxR : (k : ℂ) + ((m + 1 : ℕ) : ℂ) - 1 = (k : ℂ) + (m : ℂ) := by push_cast; ring
    simp only [hx1, hx2, hxR, Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
      div_one, Ring.choose_zero_right, mul_one]
    have hbot : (k : ℂ) * (m.factorial : ℂ) * Ring.choose ((k : ℂ) + (m : ℂ)) m =
        ((m + 1).factorial : ℂ) * Ring.choose ((k : ℂ) + (m : ℂ)) (m + 1) := by
      have hc := mul_ringChoose_succ ((k : ℂ) + (m : ℂ)) m
      rw [Nat.factorial_succ, Nat.cast_mul]
      linear_combination -(m.factorial : ℂ) * hc
    have htop : (m.factorial : ℂ) / (m.factorial : ℂ) = 1 :=
      div_self (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    have hmid :
        (∑ j ∈ Finset.range m,
          (k : ℂ) * (((m.factorial : ℂ) / ((j + 1).factorial : ℂ)) *
            Ring.choose ((k : ℂ) + (m : ℂ)) (m - (j + 1)) * iteratedDeriv (j + 1) G 0)) +
        (∑ j ∈ Finset.range m,
          ((m.factorial : ℂ) / (j.factorial : ℂ)) *
            Ring.choose ((k : ℂ) + (m : ℂ) + 1) (m - j) * iteratedDeriv (j + 1) G 0) =
        ∑ j ∈ Finset.range m,
          (((m + 1).factorial : ℂ) / ((j + 1).factorial : ℂ)) *
            Ring.choose ((k : ℂ) + (m : ℂ)) (m + 1 - (j + 1)) * iteratedDeriv (j + 1) G 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      set x : ℂ := (k : ℂ) + (m : ℂ); set r : ℕ := m - (j + 1)
      have hmj : m - j = r + 1 := by omega
      have hm1j : m + 1 - (j + 1) = r + 1 := by omega
      have hrj : (r : ℂ) + (j : ℂ) + 2 = (m : ℂ) + 1 := by
        exact_mod_cast (by omega : r + j + 2 = m + 1)
      have hc := mul_ringChoose_succ x r; have hp := Ring.choose_succ_succ x r
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hfact : (m.factorial : ℂ) / (j.factorial : ℂ) =
          ((j + 1 : ℕ) : ℂ) * ((m.factorial : ℂ) / ((j + 1).factorial : ℂ)) := by
        rw [Nat.factorial_succ j, Nat.cast_mul]; field_simp [hjf, hj1]
      rw [hmj, hm1j, hp, hfact, Nat.factorial_succ m, Nat.cast_mul, mul_div_assoc]
      have hxr : x - (r : ℂ) = (k : ℂ) + ((j + 1 : ℕ) : ℂ) := by
        dsimp only [x]; push_cast; linear_combination -hrj
      rw [hxr] at hc; push_cast at hc hrj ⊢
      linear_combination ((m.factorial : ℂ) / ((j + 1).factorial : ℂ)) *
        iteratedDeriv (j + 1) G 0 * (-hc + Ring.choose x (r + 1) * hrj)
    have htop1 : ((m + 1).factorial : ℂ) / ((m + 1).factorial : ℂ) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero)
    rw [htop, htop1, one_mul]
    linear_combination hmid + iteratedDeriv 0 G 0 * hbot

/-- **Zagier's elliptic Taylor coefficient formula**: for any holomorphic function `f : ℍ → ℂ`,
the `n`-th derivative at `w = 0` of `w ↦ f(S_{τ₀}⁻¹(w))` equals
`(4π Im τ₀)ⁿ R̃^n_{τ, 0} f(τ₀)`. -/
theorem iteratedDeriv_comp_cayleyInvComplex_zero {f : ℍ → ℂ} (hf : MDiff f) (τ₀ : ℍ) (n : ℕ) :
    iteratedDeriv n (fun w ↦ f (UpperHalfPlane.ofComplex (cayleyInvComplex τ₀ w))) 0 =
      (4 * Real.pi * τ₀.im : ℂ) ^ n * ModularForm.iterNormMaassRaising 0 n f τ₀ := by
  have hhol := (ModularForm.isHolomorphicOnUpperHalfPlane_iff f).mpr hf
  set c : ℂ := (τ₀ : ℂ) - starRingEnd ℂ (τ₀ : ℂ)
  have hc_eq : c = 2 * Complex.I * (τ₀.im : ℂ) := by
    dsimp only [c]
    rw [← Complex.re_add_im (τ₀ : ℂ), UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hc_ne : c ≠ 0 := by
    rw [hc_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr τ₀.im_ne_zero)
  let G : ℂ → ℂ := fun u ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ₀ : ℂ) + c * u)
  have hF_an := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hf τ₀.im_pos
  have hG_an : AnalyticAt ℂ G 0 := by
    refine hF_an.comp_of_eq (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) ?_; simp
  have hev_comp : (fun w ↦ f (UpperHalfPlane.ofComplex (cayleyInvComplex τ₀ w))) =ᶠ[nhds (0 : ℂ)]
      fun w ↦ (1 - w) ^ (-(0 : ℕ) : ℤ) * G (w / (1 - w)) := by
    have h1w : ∀ᶠ w in nhds (0 : ℂ), (1 - w : ℂ) ≠ 0 :=
      (continuousAt_const.sub continuousAt_id).eventually_ne (by simp)
    filter_upwards [h1w] with w hw1
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, G, Function.comp_apply,
      cayleyInvComplex_def]
    congr 2; dsimp only [c]; field_simp [hw1]; ring
  rw [hev_comp.iteratedDeriv_eq, iteratedDeriv_inv_sub_mul_comp n 0 hG_an,
    ModularForm.iterNormMaassRaising_eq_sum_dUpperHalfPlane 0 n hhol.isSmooth τ₀]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : (4 * Real.pi * (τ₀.im : ℂ)) * (-(2 * Real.pi * Complex.I)⁻¹) = c := by
    rw [hc_eq]; field_simp [hpi, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [← mul_assoc, ← mul_pow, hfac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hG_deriv : iteratedDeriv j G 0 = c ^ j * (ModularForm.dUpperHalfPlane^[j] f) τ₀ := by
    rw [iteratedDeriv_comp_add_const_mul_zero j hF_an,
      iterate_dUpperHalfPlane_eq_iteratedDeriv hf j τ₀]
  rw [hG_deriv, zero_add, Nat.cast_zero, zero_add, ← hc_eq]
  have hcpow : c ^ n * c ^ (-(n - j : ℤ)) = c ^ j := by
    rw [← zpow_natCast c n, ← zpow_natCast c j, ← zpow_add₀ hc_ne]
    congr 1; ring
  rw [← hcpow]; ring

/-- Zagier-derivative variant of `iteratedDeriv_comp_cayleyInvComplex_zero`. -/
theorem iteratedDeriv_comp_cayleyInvComplex_zero_zagier {f : ℍ → ℂ} (hf : MDiff f) (τ₀ : ℍ)
    (n : ℕ) :
    iteratedDeriv n (fun w ↦ f (UpperHalfPlane.ofComplex (cayleyInvComplex τ₀ w))) 0 =
      (-4 * Real.pi * τ₀.im : ℂ) ^ n * iterZagierDeriv 0 n f τ₀ := by
  rw [iteratedDeriv_comp_cayleyInvComplex_zero hf τ₀ n, iterZagierDeriv_apply]
  have hpow : (-4 * Real.pi * τ₀.im : ℂ) ^ n =
      (-1 : ℂ) ^ n * (4 * Real.pi * τ₀.im : ℂ) ^ n := by
    rw [← mul_pow]; congr 1; ring
  have hm1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * (-1) = 1 by ring, one_pow]
  calc
    (4 * Real.pi * τ₀.im : ℂ) ^ n * ModularForm.iterNormMaassRaising 0 n f τ₀
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            ((4 * Real.pi * τ₀.im : ℂ) ^ n * ModularForm.iterNormMaassRaising 0 n f τ₀) := by
          rw [hm1, one_mul]
    _ = ((-1 : ℂ) ^ n * (4 * Real.pi * τ₀.im : ℂ) ^ n) *
          ((-1 : ℂ) ^ n * ModularForm.iterNormMaassRaising 0 n f τ₀) := by ring
    _ = (-4 * Real.pi * τ₀.im : ℂ) ^ n *
          ((-1 : ℂ) ^ n * ModularForm.iterNormMaassRaising 0 n f τ₀) := by rw [← hpow]

/-- **Elliptic Taylor expansion of `j`** around any `τ₀ ∈ ℍ` via `iterNormMaassRaising`:
for all `‖w‖ < 1`,
`j(S_{τ₀}⁻¹(w)) = ∑_{n=0}^∞ ((4π Im τ₀)^n R̃^n_{τ, 0} j(τ₀) / n!) w^n`. -/
theorem hasSum_j_cayleyInv (τ₀ : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        ((4 * Real.pi * τ₀.im : ℂ) ^ n *
          ModularForm.iterNormMaassRaising 0 n TauCeti.ModularForm.j τ₀ /
          (n.factorial : ℂ)) * w ^ n)
      (TauCeti.ModularForm.j (cayleyInv τ₀ w hw)) := by
  let F : ℂ → ℂ := fun u ↦ TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex τ₀ u))
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro u hu
    have hu_norm : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hu1 : u ≠ 1 := fun h ↦ by rw [h, norm_one] at hu_norm; exact lt_irrefl 1 hu_norm
    have h1 := (analyticAt_cayleyInvComplex τ₀ hu1).differentiableAt
    have h2 := (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable (im_cayleyInvComplex_pos τ₀ hu_norm)).differentiableAt
    exact (h2.comp u h1).differentiableWithinAt
  have hts := Complex.hasSum_taylorSeries_on_ball hF_diff
    (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hFw : F w = TauCeti.ModularForm.j (cayleyInv τ₀ w hw) := by
    dsimp only [F]; rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos τ₀ hw)]
    rfl
  rw [hFw] at hts
  refine hts.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul,
    iteratedDeriv_comp_cayleyInvComplex_zero TauCeti.ModularForm.j_mdifferentiable τ₀ n]
  ring

/-- Zagier-derivative form of `hasSum_j_cayleyInv`. -/
theorem hasSum_j_cayleyInv_zagier (τ₀ : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        ((-4 * Real.pi * τ₀.im : ℂ) ^ n *
          iterZagierDeriv 0 n TauCeti.ModularForm.j τ₀ / (n.factorial : ℂ)) * w ^ n)
      (TauCeti.ModularForm.j (cayleyInv τ₀ w hw)) := by
  refine (hasSum_j_cayleyInv τ₀ hw).congr_fun fun n ↦ ?_
  have h1 : (-4 * Real.pi * (τ₀.im : ℂ)) ^ n * iterZagierDeriv 0 n TauCeti.ModularForm.j τ₀ =
      (4 * Real.pi * (τ₀.im : ℂ)) ^ n *
        ModularForm.iterNormMaassRaising 0 n TauCeti.ModularForm.j τ₀ := by
    rw [← iteratedDeriv_comp_cayleyInvComplex_zero TauCeti.ModularForm.j_mdifferentiable τ₀ n,
      iteratedDeriv_comp_cayleyInvComplex_zero_zagier TauCeti.ModularForm.j_mdifferentiable τ₀ n]
  rw [h1]

/-! ### 6. Multifactorials, Tu's Power Series, and Hesse / Quartic `j`-Invariants -/

/-- Step-`k` multifactorial `m!_k`: equals `1` if `k = 0` or `m ≤ 0`, and
`m.toNat * multiFactorial k (m - k)` otherwise. -/
def multiFactorial (k : ℕ) (m : ℤ) : ℕ :=
  if k = 0 then 1 else if m ≤ 0 then 1 else m.toNat * multiFactorial k (m - k)
termination_by m.toNat
decreasing_by
  omega

/-- Definitional equation for `multiFactorial`. -/
theorem multiFactorial_def (k : ℕ) (m : ℤ) :
    multiFactorial k m =
      if k = 0 then 1 else if m ≤ 0 then 1 else m.toNat * multiFactorial k (m - k) := by
  rw [multiFactorial]

/-- Step-`0` multifactorial is identically `1`. -/
@[simp] theorem multiFactorial_zero_step (m : ℤ) : multiFactorial 0 m = 1 := by
  rw [multiFactorial_def]; simp

/-- Multifactorial equals `1` at non-positive arguments. -/
@[simp] theorem multiFactorial_nonpos (k : ℕ) {m : ℤ} (hm : m ≤ 0) : multiFactorial k m = 1 := by
  rw [multiFactorial_def]; split_ifs <;> rfl

/-- Step recurrence for `multiFactorial` at positive step `k` and positive argument `m`. -/
theorem multiFactorial_pos {k : ℕ} (hk : 0 < k) {m : ℤ} (hm : 0 < m) :
    multiFactorial k m = m.toNat * multiFactorial k (m - k) := by
  rw [multiFactorial_def]; simp [hk.ne', hm.not_ge]

private lemma multiFactorial_linear_prod (k c : ℕ) (hk : 0 < k) (hc : c < k) (n : ℕ) :
    multiFactorial k ((k : ℤ) * (n : ℤ) - (c : ℤ)) =
      ∏ i ∈ Finset.range n, (k * i + (k - c)) := by
  induction n with
  | zero =>
    have hm : (k : ℤ) * ((0 : ℕ) : ℤ) - (c : ℤ) ≤ 0 := by simp
    rw [multiFactorial_nonpos k hm]; simp
  | succ n ih =>
    have hkn : (k : ℤ) ≤ (k : ℤ) * ((n + 1 : ℕ) : ℤ) := by
      push_cast; nlinarith [show (0 : ℤ) ≤ (n : ℤ) by positivity]
    have hm : 0 < (k : ℤ) * ((n + 1 : ℕ) : ℤ) - (c : ℤ) := by
      have hck : (c : ℤ) < (k : ℤ) := by exact_mod_cast hc
      linarith
    have hsub : (k : ℤ) * ((n + 1 : ℕ) : ℤ) - (c : ℤ) - (k : ℤ) =
        (k : ℤ) * (n : ℤ) - (c : ℤ) := by push_cast; ring
    have hnat : ((k : ℤ) * ((n + 1 : ℕ) : ℤ) - (c : ℤ)).toNat = k * n + (k - c) := by
      rw [← Int.ofNat_inj, Int.toNat_of_nonneg hm.le]
      push_cast; rw [Nat.cast_sub hc.le]; ring
    rw [multiFactorial_pos hk hm, hsub, hnat, ih, Finset.prod_range_succ, mul_comm]

/-- `(3n - 2)!!! = ∏ i ∈ Finset.range n, (3 * i + 1)`. -/
theorem multiFactorial_three_sub_two (n : ℕ) :
    multiFactorial 3 (3 * (n : ℤ) - 2) = ∏ i ∈ Finset.range n, (3 * i + 1) := by
  simpa using multiFactorial_linear_prod 3 2 (by omega) (by omega) n

/-- `(3n - 1)!!! = ∏ i ∈ Finset.range n, (3 * i + 2)`. -/
theorem multiFactorial_three_sub_one (n : ℕ) :
    multiFactorial 3 (3 * (n : ℤ) - 1) = ∏ i ∈ Finset.range n, (3 * i + 2) := by
  simpa using multiFactorial_linear_prod 3 1 (by omega) (by omega) n

/-- `(4n - 3)!!!! = ∏ i ∈ Finset.range n, (4 * i + 1)`. -/
theorem multiFactorial_four_sub_three (n : ℕ) :
    multiFactorial 4 (4 * (n : ℤ) - 3) = ∏ i ∈ Finset.range n, (4 * i + 1) := by
  simpa using multiFactorial_linear_prod 4 3 (by omega) (by omega) n

/-- `(4n - 1)!!!! = ∏ i ∈ Finset.range n, (4 * i + 3)`. -/
theorem multiFactorial_four_sub_one (n : ℕ) :
    multiFactorial 4 (4 * (n : ℤ) - 1) = ∏ i ∈ Finset.range n, (4 * i + 3) := by
  simpa using multiFactorial_linear_prod 4 1 (by omega) (by omega) n

/-- Rational coefficient `(-1)^n ((3n - 2)!!!)^3 / (3n)!` of Tu's cubic series `gHex`. -/
def gHexCoeff (n : ℕ) : ℚ :=
  (-1) ^ n * (multiFactorial 3 (3 * (n : ℤ) - 2) : ℚ) ^ 3 / ((3 * n).factorial : ℚ)

/-- Definitional unfolding of `gHexCoeff`. -/
theorem gHexCoeff_def (n : ℕ) :
    gHexCoeff n =
      (-1) ^ n * (multiFactorial 3 (3 * (n : ℤ) - 2) : ℚ) ^ 3 / ((3 * n).factorial : ℚ) := by
  rfl

/-- Rational coefficient `(-1)^n ((3n - 1)!!!)^3 / (3n + 1)!` of Tu's cubic series `hHex`. -/
def hHexCoeff (n : ℕ) : ℚ :=
  (-1) ^ n * (multiFactorial 3 (3 * (n : ℤ) - 1) : ℚ) ^ 3 / ((3 * n + 1).factorial : ℚ)

/-- Definitional unfolding of `hHexCoeff`. -/
theorem hHexCoeff_def (n : ℕ) :
    hHexCoeff n =
      (-1) ^ n * (multiFactorial 3 (3 * (n : ℤ) - 1) : ℚ) ^ 3 / ((3 * n + 1).factorial : ℚ) := by
  rfl

/-- Rational coefficient `((4n - 3)!!!!)^2 / (2n)!` of the quartic series `gSq`. -/
def gSqCoeff (n : ℕ) : ℚ :=
  (multiFactorial 4 (4 * (n : ℤ) - 3) : ℚ) ^ 2 / ((2 * n).factorial : ℚ)

/-- Definitional unfolding of `gSqCoeff`. -/
theorem gSqCoeff_def (n : ℕ) :
    gSqCoeff n = (multiFactorial 4 (4 * (n : ℤ) - 3) : ℚ) ^ 2 / ((2 * n).factorial : ℚ) := by rfl

/-- Rational coefficient `((4n - 1)!!!!)^2 / (2n + 1)!` of the quartic series `hSq`. -/
def hSqCoeff (n : ℕ) : ℚ :=
  (multiFactorial 4 (4 * (n : ℤ) - 1) : ℚ) ^ 2 / ((2 * n + 1).factorial : ℚ)

/-- Definitional unfolding of `hSqCoeff`. -/
theorem hSqCoeff_def (n : ℕ) :
    hSqCoeff n = (multiFactorial 4 (4 * (n : ℤ) - 1) : ℚ) ^ 2 / ((2 * n + 1).factorial : ℚ) := by
  rfl

@[simp] theorem gHexCoeff_zero : gHexCoeff 0 = 1 := by simp [gHexCoeff_def]
@[simp] theorem hHexCoeff_zero : hHexCoeff 0 = 1 := by simp [hHexCoeff_def]
@[simp] theorem gSqCoeff_zero : gSqCoeff 0 = 1 := by simp [gSqCoeff_def]
@[simp] theorem hSqCoeff_zero : hSqCoeff 0 = 1 := by simp [hSqCoeff_def]

/-- Tu's cubic period power series `g_hex(t) = ∑' n, gHexCoeff n * t^(3n)`. -/
def gHex (t : ℂ) : ℂ := ∑' n : ℕ, (gHexCoeff n : ℂ) * t ^ (3 * n)

/-- Definitional unfolding of `gHex`. -/
theorem gHex_def (t : ℂ) : gHex t = ∑' n : ℕ, (gHexCoeff n : ℂ) * t ^ (3 * n) := by rfl

/-- Tu's cubic period power series `h_hex(t) = ∑' n, hHexCoeff n * t^(3n + 1)`. -/
def hHex (t : ℂ) : ℂ := ∑' n : ℕ, (hHexCoeff n : ℂ) * t ^ (3 * n + 1)

/-- Definitional unfolding of `hHex`. -/
theorem hHex_def (t : ℂ) : hHex t = ∑' n : ℕ, (hHexCoeff n : ℂ) * t ^ (3 * n + 1) := by rfl

/-- Quartic period power series `g_sq(t) = ∑' n, gSqCoeff n * t^(2n)`. -/
def gSq (t : ℂ) : ℂ := ∑' n : ℕ, (gSqCoeff n : ℂ) * t ^ (2 * n)

/-- Definitional unfolding of `gSq`. -/
theorem gSq_def (t : ℂ) : gSq t = ∑' n : ℕ, (gSqCoeff n : ℂ) * t ^ (2 * n) := by rfl

/-- Quartic period power series `h_sq(t) = ∑' n, hSqCoeff n * t^(2n + 1)`. -/
def hSq (t : ℂ) : ℂ := ∑' n : ℕ, (hSqCoeff n : ℂ) * t ^ (2 * n + 1)

/-- Definitional unfolding of `hSq`. -/
theorem hSq_def (t : ℂ) : hSq t = ∑' n : ℕ, (hSqCoeff n : ℂ) * t ^ (2 * n + 1) := by rfl

@[simp] theorem gHex_zero : gHex 0 = 1 := by
  rw [gHex_def]
  have h0 : (fun n : ℕ ↦ (gHexCoeff n : ℂ) * (0 : ℂ) ^ (3 * n)) = fun n ↦ if n = 0 then 1 else 0 :=
    funext fun n ↦ by cases n <;> simp [gHexCoeff_zero]
  rw [h0, tsum_ite_eq]

@[simp] theorem hHex_zero : hHex 0 = 0 := by rw [hHex_def]; simp

@[simp] theorem gSq_zero : gSq 0 = 1 := by
  rw [gSq_def]
  have h0 : (fun n : ℕ ↦ (gSqCoeff n : ℂ) * (0 : ℂ) ^ (2 * n)) = fun n ↦ if n = 0 then 1 else 0 :=
    funext fun n ↦ by cases n <;> simp [gSqCoeff_zero]
  rw [h0, tsum_ite_eq]

@[simp] theorem hSq_zero : hSq 0 = 0 := by rw [hSq_def]; simp

private lemma ascPochhammer_eval_ne_zero_of_re_pos (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    (ascPochhammer ℂ n).eval a ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  have hre := congrArg Complex.re hk
  simp only [Complex.natCast_re, Complex.neg_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma complex_add_nat_ne_zero {d : ℂ} (hd : 0 < d.re) (n : ℕ) : d + (n : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma coeff_eq_hypergeometric_of_step {c : ℕ → ℂ} {a b d s : ℂ} (hd : 0 < d.re)
    (hc0 : c 0 = 1)
    (hstep : ∀ n : ℕ, c (n + 1) = s * ((a + n) * (b + n) / ((d + n) * (1 + n))) * c n)
    (n : ℕ) :
    c n = s ^ n * ordinaryHypergeometricCoefficient a b d n := by
  induction n with
  | zero => simp [hc0, ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have hpoch := ascPochhammer_eval_ne_zero_of_re_pos n hd
    have hdn := complex_add_nat_ne_zero hd n
    have h1n : (1 + (n : ℂ)) ≠ 0 := by
      rw [add_comm]
      exact_mod_cast Nat.succ_ne_zero n
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hstep n, ih]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    push_cast
    field_simp [hpoch, hdn, h1n, hnf]
    ring

private lemma gHexCoeff_eq_hypergeometric (n : ℕ) :
    (gHexCoeff n : ℂ) =
      (-1 : ℂ) ^ n * ordinaryHypergeometricCoefficient (1 / 3 : ℂ) (1 / 3) (2 / 3) n := by
  refine coeff_eq_hypergeometric_of_step (c := fun k ↦ (gHexCoeff k : ℂ)) (a := 1 / 3)
    (b := 1 / 3) (d := 2 / 3) (s := -1) (by norm_num) (by simp) (fun m ↦ ?_) n
  have hstep : gHexCoeff (m + 1) =
      (-1 : ℚ) * (((1 / 3 : ℚ) + m) * ((1 / 3 : ℚ) + m) / (((2 / 3 : ℚ) + m) * (1 + m))) *
        gHexCoeff m := by
    have hmf : multiFactorial 3 (3 * ((m + 1 : ℕ) : ℤ) - 2) =
        (3 * m + 1) * multiFactorial 3 (3 * (m : ℤ) - 2) := by
      rw [multiFactorial_pos (by omega) (by omega),
        show 3 * ((m + 1 : ℕ) : ℤ) - 2 - (3 : ℕ) = 3 * (m : ℤ) - 2 by omega,
        show (3 * ((m + 1 : ℕ) : ℤ) - 2).toNat = 3 * m + 1 by omega]
    rw [gHexCoeff_def, gHexCoeff_def, hmf, show 3 * (m + 1) = 3 * m + 2 + 1 by omega,
      Nat.factorial_succ (3 * m + 2), Nat.factorial_succ (3 * m + 1), Nat.factorial_succ (3 * m)]
    push_cast; rw [pow_succ]
    have h1 : (3 * (m : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (3 * (m : ℚ) + 2) ≠ 0 := by positivity
    have h3 : (3 * (m : ℚ) + 3) ≠ 0 := by positivity
    have h23 : ((2 / 3 : ℚ) + m) ≠ 0 := by positivity
    have h1m : (1 + (m : ℚ)) ≠ 0 := by positivity
    have hf : ((3 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2, h3, h23, h1m, hf]; ring
  have hc := congrArg ((↑) : ℚ → ℂ) hstep; push_cast at hc; exact hc

private lemma hHexCoeff_eq_hypergeometric (n : ℕ) :
    (hHexCoeff n : ℂ) =
      (-1 : ℂ) ^ n * ordinaryHypergeometricCoefficient (2 / 3 : ℂ) (2 / 3) (4 / 3) n := by
  refine coeff_eq_hypergeometric_of_step (c := fun k ↦ (hHexCoeff k : ℂ)) (a := 2 / 3)
    (b := 2 / 3) (d := 4 / 3) (s := -1) (by norm_num) (by simp) (fun m ↦ ?_) n
  have hstep : hHexCoeff (m + 1) =
      (-1 : ℚ) * (((2 / 3 : ℚ) + m) * ((2 / 3 : ℚ) + m) / (((4 / 3 : ℚ) + m) * (1 + m))) *
        hHexCoeff m := by
    have hmf : multiFactorial 3 (3 * ((m + 1 : ℕ) : ℤ) - 1) =
        (3 * m + 2) * multiFactorial 3 (3 * (m : ℤ) - 1) := by
      rw [multiFactorial_pos (by omega) (by omega),
        show 3 * ((m + 1 : ℕ) : ℤ) - 1 - (3 : ℕ) = 3 * (m : ℤ) - 1 by omega,
        show (3 * ((m + 1 : ℕ) : ℤ) - 1).toNat = 3 * m + 2 by omega]
    rw [hHexCoeff_def, hHexCoeff_def, hmf, show 3 * (m + 1) + 1 = 3 * m + 3 + 1 by omega,
      Nat.factorial_succ (3 * m + 3), Nat.factorial_succ (3 * m + 2),
      Nat.factorial_succ (3 * m + 1)]
    push_cast; rw [pow_succ]
    have h2 : (3 * (m : ℚ) + 2) ≠ 0 := by positivity
    have h3 : (3 * (m : ℚ) + 3) ≠ 0 := by positivity
    have h4 : (3 * (m : ℚ) + 4) ≠ 0 := by positivity
    have h43 : ((4 / 3 : ℚ) + m) ≠ 0 := by positivity
    have h1m : (1 + (m : ℚ)) ≠ 0 := by positivity
    have hf : ((3 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2, h3, h4, h43, h1m, hf]; ring
  have hc := congrArg ((↑) : ℚ → ℂ) hstep; push_cast at hc; exact hc

private lemma gSqCoeff_eq_hypergeometric (n : ℕ) :
    (gSqCoeff n : ℂ) =
      (4 : ℂ) ^ n * ordinaryHypergeometricCoefficient (1 / 4 : ℂ) (1 / 4) (1 / 2) n := by
  refine coeff_eq_hypergeometric_of_step (c := fun k ↦ (gSqCoeff k : ℂ)) (a := 1 / 4)
    (b := 1 / 4) (d := 1 / 2) (s := 4) (by norm_num) (by simp) (fun m ↦ ?_) n
  have hstep : gSqCoeff (m + 1) =
      (4 : ℚ) * (((1 / 4 : ℚ) + m) * ((1 / 4 : ℚ) + m) / (((1 / 2 : ℚ) + m) * (1 + m))) *
        gSqCoeff m := by
    have hmf : multiFactorial 4 (4 * ((m + 1 : ℕ) : ℤ) - 3) =
        (4 * m + 1) * multiFactorial 4 (4 * (m : ℤ) - 3) := by
      rw [multiFactorial_pos (by omega) (by omega),
        show 4 * ((m + 1 : ℕ) : ℤ) - 3 - (4 : ℕ) = 4 * (m : ℤ) - 3 by omega,
        show (4 * ((m + 1 : ℕ) : ℤ) - 3).toNat = 4 * m + 1 by omega]
    rw [gSqCoeff_def, gSqCoeff_def, hmf, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
    push_cast
    have h1 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
    have h12 : ((1 / 2 : ℚ) + m) ≠ 0 := by positivity
    have h1m : (1 + (m : ℚ)) ≠ 0 := by positivity
    have hf : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2, h12, h1m, hf]; ring
  have hc := congrArg ((↑) : ℚ → ℂ) hstep; push_cast at hc; exact hc

private lemma hSqCoeff_eq_hypergeometric (n : ℕ) :
    (hSqCoeff n : ℂ) =
      (4 : ℂ) ^ n * ordinaryHypergeometricCoefficient (3 / 4 : ℂ) (3 / 4) (3 / 2) n := by
  refine coeff_eq_hypergeometric_of_step (c := fun k ↦ (hSqCoeff k : ℂ)) (a := 3 / 4)
    (b := 3 / 4) (d := 3 / 2) (s := 4) (by norm_num) (by simp) (fun m ↦ ?_) n
  have hstep : hSqCoeff (m + 1) =
      (4 : ℚ) * (((3 / 4 : ℚ) + m) * ((3 / 4 : ℚ) + m) / (((3 / 2 : ℚ) + m) * (1 + m))) *
        hSqCoeff m := by
    have hmf : multiFactorial 4 (4 * ((m + 1 : ℕ) : ℤ) - 1) =
        (4 * m + 3) * multiFactorial 4 (4 * (m : ℤ) - 1) := by
      rw [multiFactorial_pos (by omega) (by omega),
        show 4 * ((m + 1 : ℕ) : ℤ) - 1 - (4 : ℕ) = 4 * (m : ℤ) - 1 by omega,
        show (4 * ((m + 1 : ℕ) : ℤ) - 1).toNat = 4 * m + 3 by omega]
    rw [hSqCoeff_def, hSqCoeff_def, hmf, show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega,
      Nat.factorial_succ (2 * m + 2), Nat.factorial_succ (2 * m + 1)]
    push_cast
    have h2 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
    have h3 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
    have h32 : ((3 / 2 : ℚ) + m) ≠ 0 := by positivity
    have h1m : (1 + (m : ℚ)) ≠ 0 := by positivity
    have hf : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2, h3, h32, h1m, hf]; ring
  have hc := congrArg ((↑) : ℚ → ℂ) hstep; push_cast at hc; exact hc

private lemma hasSum_ordinaryHypergeometric (a b c : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * x ^ n)
      (ordinaryHypergeometric a b c x) := by
  have hr := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c
  have hx' : x ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball hr
      (by simpa [Metric.mem_eball, edist_dist, dist_zero_right, ← ofReal_norm] using
        ENNReal.ofReal_lt_one.mpr hx)
  have hs := ((ordinaryHypergeometricSeries ℂ a b c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hr)).hasSum hx'
  rw [zero_add] at hs
  exact hs.congr_fun fun n ↦ by rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma norm_neg_cube_lt_one {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    -t ^ 3 ∈ Metric.ball (0 : ℂ) 1 := by
  have h : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have h1 : ‖t‖ ^ 3 < 1 := by nlinarith [norm_nonneg t, sq_nonneg ‖t‖]
  simpa [Metric.mem_ball, dist_zero_right, norm_neg, norm_pow] using h1

private lemma norm_four_mul_sq_lt_one {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    4 * t ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
  have h : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have h1 : 4 * ‖t‖ ^ 2 < 1 := by nlinarith [norm_nonneg t]
  simpa [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow] using h1

/-- Hypergeometric representation `gHex t = ₂F₁(1/3, 1/3; 2/3; -t³)` on `{t : ℂ | ‖t‖ < 1}`. -/
theorem gHex_eq_ordinaryHypergeometric {t : ℂ} (ht : ‖t‖ < 1) :
    gHex t = ordinaryHypergeometric (1 / 3 : ℂ) (1 / 3) (2 / 3) (-t ^ 3) := by
  have hx : ‖-t ^ 3‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      norm_neg_cube_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  rw [gHex_def, ← (hasSum_ordinaryHypergeometric (1 / 3 : ℂ) (1 / 3) (2 / 3) hx).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [gHexCoeff_eq_hypergeometric, neg_pow (t ^ 3) n, ← pow_mul, mul_comm 3 n]; ring

/-- Hypergeometric representation `hHex t = t * ₂F₁(2/3, 2/3; 4/3; -t³)` on `{t : ℂ | ‖t‖ < 1}`. -/
theorem hHex_eq_ordinaryHypergeometric {t : ℂ} (ht : ‖t‖ < 1) :
    hHex t = t * ordinaryHypergeometric (2 / 3 : ℂ) (2 / 3) (4 / 3) (-t ^ 3) := by
  have hx : ‖-t ^ 3‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      norm_neg_cube_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  rw [hHex_def,
    ← ((hasSum_ordinaryHypergeometric (2 / 3 : ℂ) (2 / 3) (4 / 3) hx).mul_left t).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [hHexCoeff_eq_hypergeometric, neg_pow (t ^ 3) n, pow_add, pow_one, ← pow_mul, mul_comm 3 n]
  ring

/-- Hypergeometric representation `gSq t = ₂F₁(1/4, 1/4; 1/2; 4t²)` on `{t : ℂ | ‖t‖ < 1/2}`. -/
theorem gSq_eq_ordinaryHypergeometric {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    gSq t = ordinaryHypergeometric (1 / 4 : ℂ) (1 / 4) (1 / 2) (4 * t ^ 2) := by
  have hx : ‖4 * t ^ 2‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      norm_four_mul_sq_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  rw [gSq_def, ← (hasSum_ordinaryHypergeometric (1 / 4 : ℂ) (1 / 4) (1 / 2) hx).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [gSqCoeff_eq_hypergeometric, mul_pow, ← pow_mul, mul_comm 2 n]; ring

/-- Hypergeometric representation `hSq t = t * ₂F₁(3/4, 3/4; 3/2; 4t²)` on `{t : ℂ | ‖t‖ < 1/2}`. -/
theorem hSq_eq_ordinaryHypergeometric {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    hSq t = t * ordinaryHypergeometric (3 / 4 : ℂ) (3 / 4) (3 / 2) (4 * t ^ 2) := by
  have hx : ‖4 * t ^ 2‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      norm_four_mul_sq_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  rw [hSq_def,
    ← ((hasSum_ordinaryHypergeometric (3 / 4 : ℂ) (3 / 4) (3 / 2) hx).mul_left t).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [hSqCoeff_eq_hypergeometric, mul_pow, pow_add, pow_one, ← pow_mul, mul_comm 2 n]; ring

/-- `gHex` is complex analytic on the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_gHex : AnalyticOnNhd ℂ gHex (Metric.ball 0 1) := fun t ht ↦ by
  have hp : AnalyticAt ℂ (fun u : ℂ ↦ -u ^ 3) t := by fun_prop
  have ha : AnalyticAt ℂ (fun u ↦ ordinaryHypergeometric (1 / 3 : ℂ) (1 / 3) (2 / 3) (-u ^ 3))
      t :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 3 : ℂ) (1 / 3) (2 / 3)
      (-t ^ 3) (norm_neg_cube_lt_one ht)).comp (f := fun u : ℂ ↦ -u ^ 3) hp
  refine ha.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
  exact (gHex_eq_ordinaryHypergeometric (by simpa [Metric.mem_ball, dist_zero_right] using hu)).symm

/-- `hHex` is complex analytic on the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_hHex : AnalyticOnNhd ℂ hHex (Metric.ball 0 1) := fun t ht ↦ by
  have hp : AnalyticAt ℂ (fun u : ℂ ↦ -u ^ 3) t := by fun_prop
  have ha : AnalyticAt ℂ
      (fun u ↦ u * ordinaryHypergeometric (2 / 3 : ℂ) (2 / 3) (4 / 3) (-u ^ 3)) t :=
    analyticAt_id.mul
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (2 / 3 : ℂ) (2 / 3) (4 / 3)
        (-t ^ 3) (norm_neg_cube_lt_one ht)).comp (f := fun u : ℂ ↦ -u ^ 3) hp)
  refine ha.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
  exact (hHex_eq_ordinaryHypergeometric (by simpa [Metric.mem_ball, dist_zero_right] using hu)).symm

/-- `gSq` is complex analytic on `Metric.ball 0 (1 / 2)`. -/
theorem analyticOnNhd_gSq : AnalyticOnNhd ℂ gSq (Metric.ball 0 (1 / 2)) := fun t ht ↦ by
  have hp : AnalyticAt ℂ (fun u : ℂ ↦ 4 * u ^ 2) t := by fun_prop
  have ha : AnalyticAt ℂ (fun u ↦ ordinaryHypergeometric (1 / 4 : ℂ) (1 / 4) (1 / 2) (4 * u ^ 2))
      t :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 4 : ℂ) (1 / 4) (1 / 2)
      (4 * t ^ 2) (norm_four_mul_sq_lt_one ht)).comp (f := fun u : ℂ ↦ 4 * u ^ 2) hp
  refine ha.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
  exact (gSq_eq_ordinaryHypergeometric (by simpa [Metric.mem_ball, dist_zero_right] using hu)).symm

/-- `hSq` is complex analytic on `Metric.ball 0 (1 / 2)`. -/
theorem analyticOnNhd_hSq : AnalyticOnNhd ℂ hSq (Metric.ball 0 (1 / 2)) := fun t ht ↦ by
  have hp : AnalyticAt ℂ (fun u : ℂ ↦ 4 * u ^ 2) t := by fun_prop
  have ha : AnalyticAt ℂ
      (fun u ↦ u * ordinaryHypergeometric (3 / 4 : ℂ) (3 / 4) (3 / 2) (4 * u ^ 2)) t :=
    analyticAt_id.mul
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (3 / 4 : ℂ) (3 / 4) (3 / 2)
        (4 * t ^ 2) (norm_four_mul_sq_lt_one ht)).comp (f := fun u : ℂ ↦ 4 * u ^ 2) hp)
  refine ha.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
  exact (hSq_eq_ordinaryHypergeometric (by simpa [Metric.mem_ball, dist_zero_right] using hu)).symm

/-- Real specialization of `gHex`: `gHex (t : ℂ)` equals the real series cast to `ℂ`. -/
theorem gHex_ofReal (t : ℝ) :
    gHex (t : ℂ) = ((∑' n : ℕ, (gHexCoeff n : ℝ) * t ^ (3 * n) : ℝ) : ℂ) := by
  rw [gHex_def, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; push_cast; rfl

/-- Real specialization of `hHex`: `hHex (t : ℂ)` equals the real series cast to `ℂ`. -/
theorem hHex_ofReal (t : ℝ) :
    hHex (t : ℂ) = ((∑' n : ℕ, (hHexCoeff n : ℝ) * t ^ (3 * n + 1) : ℝ) : ℂ) := by
  rw [hHex_def, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; push_cast; rfl

/-- Real specialization of `gSq`: `gSq (t : ℂ)` equals the real series cast to `ℂ`. -/
theorem gSq_ofReal (t : ℝ) :
    gSq (t : ℂ) = ((∑' n : ℕ, (gSqCoeff n : ℝ) * t ^ (2 * n) : ℝ) : ℂ) := by
  rw [gSq_def, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; push_cast; rfl

/-- Real specialization of `hSq`: `hSq (t : ℂ)` equals the real series cast to `ℂ`. -/
theorem hSq_ofReal (t : ℝ) :
    hSq (t : ℂ) = ((∑' n : ℕ, (hSqCoeff n : ℝ) * t ^ (2 * n + 1) : ℝ) : ℂ) := by
  rw [hSq_def, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; push_cast; rfl

/-- `gSq` is an even function: `gSq (-t) = gSq t`. -/
@[simp] theorem gSq_neg (t : ℂ) : gSq (-t) = gSq t := by
  rw [gSq_def, gSq_def]; refine tsum_congr fun n ↦ ?_; rw [pow_mul, neg_sq, ← pow_mul]

/-- `hSq` is an odd function: `hSq (-t) = -hSq t`. -/
@[simp] theorem hSq_neg (t : ℂ) : hSq (-t) = -hSq t := by
  rw [hSq_def, hSq_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_; rw [pow_add, pow_one, pow_mul, neg_sq, ← pow_mul]; ring

/-- Rotational invariance of `gHex` under cube roots of unity: `gHex (ζ * t) = gHex t`. -/
theorem gHex_mul_cubeRoot {ζ : ℂ} (hζ : ζ ^ 3 = 1) (t : ℂ) : gHex (ζ * t) = gHex t := by
  rw [gHex_def, gHex_def]
  refine tsum_congr fun n ↦ ?_; rw [mul_pow, pow_mul ζ 3 n, hζ, one_pow, one_mul]

/-- Rotational equivariance of `hHex` under cube roots of unity: `hHex (ζ * t) = ζ * hHex t`. -/
theorem hHex_mul_cubeRoot {ζ : ℂ} (hζ : ζ ^ 3 = 1) (t : ℂ) : hHex (ζ * t) = ζ * hHex t := by
  rw [hHex_def, hHex_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_; rw [pow_add, pow_one, mul_pow, pow_mul ζ 3 n, hζ, one_pow, one_mul]
  ring

/-- The `j`-invariant of the Hesse cubic family `x³ + y³ + z³ + 3txyz = 0`:
`27 t³ ((8 - t³) / (1 + t³))³`. -/
def hesseJ (t : ℂ) : ℂ := 27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3

/-- Definitional unfolding of `hesseJ`. -/
theorem hesseJ_def (t : ℂ) : hesseJ t = 27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3 := by rfl

/-- Bridge to `HesseCurve.jInvariant`: `HesseCurve.jInvariant (-t) = hesseJ t` whenever
`1 + t³ ≠ 0`. -/
theorem hesseCurve_jInvariant_neg {t : ℂ} (ht : 1 + t ^ 3 ≠ 0) :
    HesseCurve.jInvariant (-t) = hesseJ t := by
  have hden : ((-t) ^ 3 - 1) ^ 3 ≠ 0 := pow_ne_zero 3 fun h ↦ ht (by linear_combination -h)
  rw [HesseCurve.jInvariant_def, HesseCurve.jNum_def, HesseCurve.jDen_def, hesseJ_def,
    div_pow, ← mul_div_assoc, div_eq_div_iff hden (pow_ne_zero 3 ht)]
  ring

/-- The `j`-invariant of the elliptic quartic family:
`(192 + 256 t²) ((3 + 4 t²) / (1 - 4 t²))²`. -/
def quarticJ (t : ℂ) : ℂ := (192 + 256 * t ^ 2) * ((3 + 4 * t ^ 2) / (1 - 4 * t ^ 2)) ^ 2

/-- Definitional unfolding of `quarticJ`. -/
theorem quarticJ_def (t : ℂ) :
    quarticJ t = (192 + 256 * t ^ 2) * ((3 + 4 * t ^ 2) / (1 - 4 * t ^ 2)) ^ 2 := by rfl

/-- Simplified rational form `64 (3 + 4 t²)³ / (1 - 4 t²)²` of `quarticJ`. -/
theorem quarticJ_eq (t : ℂ) : quarticJ t = 64 * (3 + 4 * t ^ 2) ^ 3 / (1 - 4 * t ^ 2) ^ 2 := by
  rw [quarticJ_def, div_pow]; ring

end Papers.arxiv_2107_12405

end
