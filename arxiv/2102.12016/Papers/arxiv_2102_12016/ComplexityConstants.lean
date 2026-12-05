module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.ModelAndParams
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# RSDFO Complexity Constants and Parameter Witness

Formalization of the iteration-complexity constants `φ(Δ, ε)`, `C₁`, `C₂(Δ)`, `C₃`, `C₄`,
`Δ_min(ε)`, and `ψ(ε)` from Section 2.3 of Cartis and Roberts, *Scalable Subspace Methods for
Derivative-Free Nonlinear Least-Squares Optimization* (`arXiv:2102.12016`), together with basic
positivity, monotonicity, and non-vacuity parameter bounds.

## Main declarations

- **Complexity constants**: `phiConst`, `C1Const`, `C2Const`, `C3Const`, `C4Const`, `deltaMin`,
  `psiConst`, together with `_def` unfolding lemmas, positivity/nonnegativity lemmas,
  monotonicity/antitonicity lemmas, `C3Const_lt_half_iff`, `C3Const_lt_half`,
  `C1Const_le_C4Const`, `four_mul_C3Const_div_le_C4Const`, `C4Const_div_one_add_pos`,
  `C4Const_div_one_add_lt_one`, and `deltaMin_le_*`.
- **Non-vacuity parameter witness**: `exists_admissible_rsdfoParams`.

## Source correspondence

`dfbgn.tex` (``, Section 2.3, lines 499–631):
`` (`phiConst`), `` (`C1Const`, `C2Const`),
`` (`C3Const`), and ``
(`C4Const`, `deltaMin`, `psiConst`).

## Formalization Notes

In `` (`dfbgn.tex` lines 625–641), `C₂` is evaluated at
`γ̄_inc Δ_min(ε)`, so `psiConst` passes `P.γincBar * deltaMin P ε` to `C2Const`; the resulting
small-`ε` logarithmic growth is documented in `SmallEpsAsymptotics`.
-/

namespace Papers.arxiv_2102_12016

/-! ### Complexity Constants and Basic Properties -/

section ComplexityConstants
@[expose] public section

/-- Complexity bound `φ(Δ, ε)` (``). -/
noncomputable def phiConst (P : RSDFOParams) (f₀ flow Δ ε : ℝ) : ℝ :=
  (f₀ - flow) / (P.η₁ * P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ)

theorem phiConst_def (P : RSDFOParams) (f₀ flow Δ ε : ℝ) :
    phiConst P f₀ flow Δ ε =
      (f₀ - flow) / (P.η₁ * P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ) := rfl

theorem phiConst_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) {f₀ flow Δ ε : ℝ}
    (hf₀ : flow ≤ f₀) (hΔ : 0 < Δ) (hε : 0 < ε) : 0 ≤ phiConst P f₀ flow Δ ε := by
  rw [phiConst_def]
  have h1 := epsG_pos hP hε
  exact div_nonneg (sub_nonneg.mpr hf₀)
    (mul_pos (mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) h1) (lt_min (div_pos h1 hP.κH_pos) hΔ)).le

theorem phiConst_pos {P : RSDFOParams} (hP : P.IsAdmissible) {f₀ flow Δ ε : ℝ}
    (hf₀ : flow < f₀) (hΔ : 0 < Δ) (hε : 0 < ε) : 0 < phiConst P f₀ flow Δ ε := by
  rw [phiConst_def]
  have h1 := epsG_pos hP hε
  exact div_pos (sub_pos.mpr hf₀)
    (mul_pos (mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) h1) (lt_min (div_pos h1 hP.κH_pos) hΔ))

theorem phiConst_antitone_delta {P : RSDFOParams} (hP : P.IsAdmissible) {f₀ flow Δ₁ Δ₂ ε : ℝ}
    (hf₀ : flow ≤ f₀) (hΔ₁ : 0 < Δ₁) (hΔ : Δ₁ ≤ Δ₂) (hε : 0 < ε) :
    phiConst P f₀ flow Δ₂ ε ≤ phiConst P f₀ flow Δ₁ ε := by
  rw [phiConst_def, phiConst_def]
  have h1 := epsG_pos hP hε
  have hc : 0 < P.η₁ * P.c₁ * epsG P ε := mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) h1
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hf₀)
    (mul_pos hc (lt_min (div_pos h1 hP.κH_pos) hΔ₁))
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl hΔ) hc.le)

theorem phiConst_antitone_eps {P : RSDFOParams} (hP : P.IsAdmissible) {f₀ flow Δ ε₁ ε₂ : ℝ}
    (hf₀ : flow ≤ f₀) (hΔ : 0 < Δ) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    phiConst P f₀ flow Δ ε₂ ≤ phiConst P f₀ flow Δ ε₁ := by
  rw [phiConst_def, phiConst_def]
  have h1 := epsG_pos hP hε₁
  have h12 := epsG_mono hP hε
  have hmin1 := lt_min (div_pos h1 hP.κH_pos) hΔ
  have hmin12 := min_le_min (div_le_div_of_nonneg_right h12 hP.κH_pos.le) (le_refl Δ)
  have hc1 : 0 < P.η₁ * P.c₁ * epsG P ε₁ := mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) h1
  have hc12 : P.η₁ * P.c₁ * epsG P ε₁ ≤ P.η₁ * P.c₁ * epsG P ε₂ :=
    mul_le_mul_of_nonneg_left h12 (mul_pos hP.η₁_pos hP.c₁_pos).le
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hf₀) (mul_pos hc1 hmin1)
    (mul_le_mul hc12 hmin12 hmin1.le (hc1.le.trans hc12))

private lemma log_one_div_γmax_pos {P : RSDFOParams} (hP : P.IsAdmissible) :
    0 < Real.log (1 / P.γmax) :=
  Real.log_pos ((one_lt_div hP.γmax_pos).mpr hP.γmax_lt_one)

/-- Constant `C₁ := log(γ̄_inc) / log(1 / γ_max)` (``). -/
noncomputable def C1Const (P : RSDFOParams) : ℝ := Real.log P.γincBar / Real.log (1 / P.γmax)

theorem C1Const_def (P : RSDFOParams) :
    C1Const P = Real.log P.γincBar / Real.log (1 / P.γmax) := rfl

theorem C1Const_pos {P : RSDFOParams} (hP : P.IsAdmissible) : 0 < C1Const P :=
  div_pos (Real.log_pos hP.one_lt_γincBar) (log_one_div_γmax_pos hP)

theorem C1Const_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) : 0 ≤ C1Const P :=
  (C1Const_pos hP).le

/-- Constant `C₂(Δ) := log(Δ₀ / Δ) / log(1 / γ_max)` (``). -/
noncomputable def C2Const (P : RSDFOParams) (Δ : ℝ) : ℝ :=
  Real.log (P.Δ₀ / Δ) / Real.log (1 / P.γmax)

theorem C2Const_def (P : RSDFOParams) (Δ : ℝ) :
    C2Const P Δ = Real.log (P.Δ₀ / Δ) / Real.log (1 / P.γmax) := rfl

theorem C2Const_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) {Δ : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ P.Δ₀) : 0 ≤ C2Const P Δ :=
  div_nonneg (Real.log_nonneg ((one_le_div hΔ_pos).mpr hΔ_le)) (log_one_div_γmax_pos hP).le

theorem C2Const_pos {P : RSDFOParams} (hP : P.IsAdmissible) {Δ : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < P.Δ₀) : 0 < C2Const P Δ :=
  div_pos (Real.log_pos ((one_lt_div hΔ_pos).mpr hΔ_lt)) (log_one_div_γmax_pos hP)

theorem C2Const_antitone {P : RSDFOParams} (hP : P.IsAdmissible) {Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ : Δ₁ ≤ Δ₂) : C2Const P Δ₂ ≤ C2Const P Δ₁ :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hP.Δ₀_pos (lt_of_lt_of_le hΔ₁ hΔ))
      (div_le_div_of_nonneg_left hP.Δ₀_pos.le hΔ₁ hΔ))
    (log_one_div_γmax_pos hP).le

/-- Constant `C₃ := log(1 / γ_min) / log(γ_inc)` (``). -/
noncomputable def C3Const (P : RSDFOParams) : ℝ := Real.log (1 / P.γmin) / Real.log P.γinc

theorem C3Const_def (P : RSDFOParams) :
    C3Const P = Real.log (1 / P.γmin) / Real.log P.γinc := rfl

theorem C3Const_pos {P : RSDFOParams} (hP : P.IsAdmissible) : 0 < C3Const P :=
  div_pos (Real.log_pos ((one_lt_div hP.γmin_pos).mpr hP.γmin_lt_one))
    (Real.log_pos hP.one_lt_γinc)

theorem C3Const_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) : 0 ≤ C3Const P :=
  (C3Const_pos hP).le

theorem C3Const_lt_half_iff {P : RSDFOParams} (hP : P.IsAdmissible) :
    C3Const P < 1 / 2 ↔ (P.γmin ^ 2)⁻¹ < P.γinc := by
  rw [C3Const_def]
  have hlog_inc := Real.log_pos hP.one_lt_γinc
  have hsq : (P.γmin ^ 2)⁻¹ = (1 / P.γmin) ^ 2 := by field_simp [hP.γmin_pos.ne']
  rw [div_lt_div_iff₀ hlog_inc two_pos, one_mul, hsq]
  have h2 : 2 * Real.log (1 / P.γmin) = Real.log ((1 / P.γmin) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [mul_comm, h2]
  exact Real.log_lt_log_iff (sq_pos_of_pos (one_div_pos.mpr hP.γmin_pos)) hP.γinc_pos

theorem C3Const_lt_half {P : RSDFOParams} (hP : P.IsAdmissible)
    (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) : C3Const P < 1 / 2 :=
  (C3Const_lt_half_iff hP).mpr hγ

/-- Constant `C₄ := max C₁ (4 C₃ / (1 - 2 C₃))` (``). -/
noncomputable def C4Const (P : RSDFOParams) : ℝ :=
  max (C1Const P) (4 * C3Const P / (1 - 2 * C3Const P))

theorem C4Const_def (P : RSDFOParams) :
    C4Const P = max (C1Const P) (4 * C3Const P / (1 - 2 * C3Const P)) := rfl

theorem C1Const_le_C4Const (P : RSDFOParams) : C1Const P ≤ C4Const P := le_max_left _ _

theorem four_mul_C3Const_div_le_C4Const (P : RSDFOParams) :
    4 * C3Const P / (1 - 2 * C3Const P) ≤ C4Const P := le_max_right _ _

theorem C4Const_pos {P : RSDFOParams} (hP : P.IsAdmissible) : 0 < C4Const P :=
  lt_of_lt_of_le (C1Const_pos hP) (C1Const_le_C4Const P)

theorem C4Const_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) : 0 ≤ C4Const P :=
  (C4Const_pos hP).le

theorem C4Const_div_one_add_pos {P : RSDFOParams} (hP : P.IsAdmissible) :
    0 < C4Const P / (1 + C4Const P) :=
  div_pos (C4Const_pos hP) (by linarith [C4Const_pos hP])

theorem C4Const_div_one_add_lt_one {P : RSDFOParams} (hP : P.IsAdmissible) :
    C4Const P / (1 + C4Const P) < 1 :=
  (div_lt_one (by linarith [C4Const_pos hP])).mpr (by linarith)

/-- Threshold radius `Δ_min(ε) := min (γ̄_inc⁻¹ Δ₀) (min(γ_C, γ_F, γ_dec) γ̄_inc⁻¹ Δ*(ε))`
(``). -/
noncomputable def deltaMin (P : RSDFOParams) (ε : ℝ) : ℝ :=
  min (P.γincBar⁻¹ * P.Δ₀) (min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ * deltaStar P ε)

theorem deltaMin_def (P : RSDFOParams) (ε : ℝ) :
    deltaMin P ε = min (P.γincBar⁻¹ * P.Δ₀)
      (min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ * deltaStar P ε) := rfl

private lemma deltaStar_nonneg_of_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ}
    (hε : 0 ≤ ε) : 0 ≤ deltaStar P ε := by
  rw [deltaStar_def]
  exact le_min (mul_nonneg (c0Const_pos hP).le (epsG_nonneg hP hε))
    (div_nonneg (mul_nonneg hP.αQ_pos.le hε)
      (add_nonneg hP.κeg_nonneg (inv_pos.mpr hP.μ_pos).le))

theorem deltaMin_pos {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ} (hε : 0 < ε) :
    0 < deltaMin P ε :=
  lt_min (mul_pos (inv_pos.mpr hP.γincBar_pos) hP.Δ₀_pos)
    (mul_pos (mul_pos (lt_min hP.γC_pos (lt_min hP.γF_pos hP.γdec_pos))
      (inv_pos.mpr hP.γincBar_pos)) (deltaStar_pos hP hε))

theorem deltaMin_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ deltaMin P ε :=
  le_min (mul_nonneg (inv_pos.mpr hP.γincBar_pos).le hP.Δ₀_pos.le)
    (mul_nonneg (mul_nonneg (le_min hP.γC_pos.le (le_min hP.γF_pos.le hP.γdec_pos.le))
      (inv_pos.mpr hP.γincBar_pos).le) (deltaStar_nonneg_of_nonneg hP hε))

theorem deltaMin_mono {P : RSDFOParams} (hP : P.IsAdmissible) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    deltaMin P ε₁ ≤ deltaMin P ε₂ :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (deltaStar_mono hP hε)
    (mul_nonneg (le_min hP.γC_pos.le (le_min hP.γF_pos.le hP.γdec_pos.le))
      (inv_pos.mpr hP.γincBar_pos).le))

theorem deltaMin_le_inv_γincBar_mul_Δ₀ (P : RSDFOParams) (ε : ℝ) :
    deltaMin P ε ≤ P.γincBar⁻¹ * P.Δ₀ := min_le_left _ _

theorem deltaMin_le_contraction_mul_deltaStar (P : RSDFOParams) (ε : ℝ) :
    deltaMin P ε ≤ min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ * deltaStar P ε := min_le_right _ _

theorem deltaMin_le_γmax_mul_inv_γincBar_mul_deltaStar {P : RSDFOParams} (hP : P.IsAdmissible)
    {ε : ℝ} (hε : 0 ≤ ε) : deltaMin P ε ≤ P.γmax * P.γincBar⁻¹ * deltaStar P ε :=
  (deltaMin_le_contraction_mul_deltaStar P ε).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (min_le_left _ _) P.γC_le_γmax) (inv_pos.mpr hP.γincBar_pos).le)
      (deltaStar_nonneg_of_nonneg hP hε))

theorem deltaMin_le_deltaStar {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ} (hε : 0 ≤ ε) :
    deltaMin P ε ≤ deltaStar P ε := by
  have hfac : P.γmax * P.γincBar⁻¹ ≤ 1 := by
    have hinv : P.γincBar⁻¹ ≤ 1 := (inv_le_one₀ hP.γincBar_pos).mpr hP.one_lt_γincBar.le
    calc P.γmax * P.γincBar⁻¹ ≤ 1 * 1 :=
        mul_le_mul hP.γmax_lt_one.le hinv (inv_pos.mpr hP.γincBar_pos).le zero_le_one
      _ = 1 := one_mul 1
  exact (deltaMin_le_γmax_mul_inv_γincBar_mul_deltaStar hP hε).trans
    (by simpa using mul_le_mul_of_nonneg_right hfac (deltaStar_nonneg_of_nonneg hP hε))

private lemma γincBar_mul_deltaMin_le_Δ₀ {P : RSDFOParams} (hP : P.IsAdmissible) (ε : ℝ) :
    P.γincBar * deltaMin P ε ≤ P.Δ₀ := by
  calc P.γincBar * deltaMin P ε ≤ P.γincBar * (P.γincBar⁻¹ * P.Δ₀) :=
      mul_le_mul_of_nonneg_left (deltaMin_le_inv_γincBar_mul_Δ₀ P ε) hP.γincBar_pos.le
    _ = P.Δ₀ := by field_simp [hP.γincBar_pos.ne']

/-- Complexity function `ψ(ε)` (``), with `C₂`
evaluated at `γ̄_inc Δ_min(ε)` as in ``. -/
noncomputable def psiConst (P : RSDFOParams) (f₀ flow ε : ℝ) : ℝ :=
  (1 / (1 + C4Const P)) *
    ((C1Const P + 2) * phiConst P f₀ flow (deltaMin P ε) ε +
      4 * phiConst P f₀ flow (P.γinc⁻¹ * P.γmin * deltaMin P ε) ε / (1 - 2 * C3Const P) +
      C2Const P (P.γincBar * deltaMin P ε) + 2 / (1 - 2 * C3Const P) + 1)

theorem psiConst_def (P : RSDFOParams) (f₀ flow ε : ℝ) :
    psiConst P f₀ flow ε = (1 / (1 + C4Const P)) *
      ((C1Const P + 2) * phiConst P f₀ flow (deltaMin P ε) ε +
        4 * phiConst P f₀ flow (P.γinc⁻¹ * P.γmin * deltaMin P ε) ε / (1 - 2 * C3Const P) +
        C2Const P (P.γincBar * deltaMin P ε) + 2 / (1 - 2 * C3Const P) + 1) := rfl

theorem psiConst_pos {P : RSDFOParams} (hP : P.IsAdmissible) (hC3 : C3Const P < 1 / 2)
    {f₀ flow ε : ℝ} (hf₀ : flow ≤ f₀) (hε : 0 < ε) : 0 < psiConst P f₀ flow ε := by
  rw [psiConst_def]
  have h1C4 : 0 < 1 + C4Const P := by linarith [C4Const_pos hP]
  have h1C3 : 0 < 1 - 2 * C3Const P := by linarith
  have hdm := deltaMin_pos hP hε
  have hdm' : 0 < P.γinc⁻¹ * P.γmin * deltaMin P ε :=
    mul_pos (mul_pos (inv_pos.mpr hP.γinc_pos) hP.γmin_pos) hdm
  have ht1 : 0 ≤ (C1Const P + 2) * phiConst P f₀ flow (deltaMin P ε) ε :=
    mul_nonneg (by linarith [C1Const_pos hP]) (phiConst_nonneg hP hf₀ hdm hε)
  have ht2 : 0 ≤ 4 * phiConst P f₀ flow (P.γinc⁻¹ * P.γmin * deltaMin P ε) ε /
      (1 - 2 * C3Const P) :=
    div_nonneg (mul_nonneg (by norm_num) (phiConst_nonneg hP hf₀ hdm' hε)) h1C3.le
  have ht3 := C2Const_nonneg hP (mul_pos hP.γincBar_pos hdm) (γincBar_mul_deltaMin_le_Δ₀ hP ε)
  have ht4 : 0 < 2 / (1 - 2 * C3Const P) := div_pos two_pos h1C3
  exact mul_pos (one_div_pos.mpr h1C4) (by linarith)

theorem psiConst_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) (hC3 : C3Const P < 1 / 2)
    {f₀ flow ε : ℝ} (hf₀ : flow ≤ f₀) (hε : 0 < ε) : 0 ≤ psiConst P f₀ flow ε :=
  (psiConst_pos hP hC3 hf₀ hε).le

theorem psiConst_antitone {P : RSDFOParams} (hP : P.IsAdmissible) (hC3 : C3Const P < 1 / 2)
    {f₀ flow ε₁ ε₂ : ℝ} (hf₀ : flow ≤ f₀) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    psiConst P f₀ flow ε₂ ≤ psiConst P f₀ flow ε₁ := by
  rw [psiConst_def, psiConst_def]
  have h1C4 : 0 ≤ 1 / (1 + C4Const P) := (one_div_pos.mpr (by linarith [C4Const_pos hP])).le
  have h1C3 : 0 < 1 - 2 * C3Const P := by linarith
  have hε₂ := lt_of_lt_of_le hε₁ hε
  have hdm₁ := deltaMin_pos hP hε₁
  have hdm_mono := deltaMin_mono hP hε
  have hφ₁ := (phiConst_antitone_delta hP hf₀ hdm₁ hdm_mono hε₂).trans
    (phiConst_antitone_eps hP hf₀ hdm₁ hε₁ hε)
  have hdm₁' : 0 < P.γinc⁻¹ * P.γmin * deltaMin P ε₁ :=
    mul_pos (mul_pos (inv_pos.mpr hP.γinc_pos) hP.γmin_pos) hdm₁
  have hφ₂ := (phiConst_antitone_delta hP hf₀ hdm₁'
      (mul_le_mul_of_nonneg_left hdm_mono (mul_pos (inv_pos.mpr hP.γinc_pos) hP.γmin_pos).le)
      hε₂).trans (phiConst_antitone_eps hP hf₀ hdm₁' hε₁ hε)
  have hC2 := C2Const_antitone hP (mul_pos hP.γincBar_pos hdm₁)
    (mul_le_mul_of_nonneg_left hdm_mono hP.γincBar_pos.le)
  refine mul_le_mul_of_nonneg_left ?_ h1C4
  have hc1 : 0 ≤ C1Const P + 2 := by linarith [C1Const_pos hP]
  have hterm1 := mul_le_mul_of_nonneg_left hφ₁ hc1
  have hterm2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hφ₂ (by norm_num : (0 : ℝ) ≤ 4)) h1C3.le
  linarith

/-- Non-vacuity witness: there exists an admissible `RSDFOParams` satisfying both
`P.βF ≤ c2Const P` and `(P.γmin ^ 2)⁻¹ < P.γinc` (hence `C3Const P < 1 / 2`). -/
theorem exists_admissible_rsdfoParams :
    ∃ P : RSDFOParams, P.IsAdmissible ∧ P.βF ≤ c2Const P ∧ (P.γmin ^ 2)⁻¹ < P.γinc := by
  let P : RSDFOParams :=
    { Δ₀ := 1, Δmax := 2, γdec := 1 / 2, γinc := 32, γincBar := 64, εC := 1, μ := 1,
      γC := 1 / 2, βF := 1 / 4, γF := 1 / 2, η₁ := 1 / 4, η₂ := 1 / 2, κef := 1, κeg := 1,
      κH := 1, c₁ := 1 / 2, αQ := 1 / 2 }
  have hP : P.IsAdmissible := by rw [RSDFOParams.isAdmissible_iff]; norm_num [P]
  have hβ : P.βF ≤ c2Const P := by
    have hsq : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact le_trans (by norm_num [P]; linarith) (sqrt_two_sub_one_le_c2Const hP)
  have hγ : (P.γmin ^ 2)⁻¹ < P.γinc := by rw [RSDFOParams.γmin_def]; norm_num [P]
  exact ⟨P, hP, hβ, hγ⟩

end
end ComplexityConstants

end Papers.arxiv_2102_12016
