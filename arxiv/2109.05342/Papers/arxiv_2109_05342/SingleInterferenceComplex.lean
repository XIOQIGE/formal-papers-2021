module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takehiro Kono, Masahiro Yukawa, Tomasz
   Piotrowski, "Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference",
   arXiv:2109.05342 (v1), https://arxiv.org/abs/2109.05342. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05342.SingleInterferenceReal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Closed-Form MSE and Optimal Regularization for Single-Interference Complex Signals

Exact closed-form beamformers, mean squared error (MSE) formulas, optimal Lagrange multiplier
characterizations, and achieved MSE regimes for complex-valued single-interference models from
Kono, Yukawa, and Piotrowski, *Relaxed Zero-Forcing Beamformer under Temporally-Correlated
Interference* (`arXiv:2109.05342v1`), Sections 4.3, 4.4.3, and 4.4.5.

## Main declarations

- **Complex Parameters and Formulas**: `complexDeltaOne`, `complexDeltaTwo`, `complexGamma`,
  `complexOptimalLambda`, `complexRzfMseFormula`.
- **Two-Dimensional Closed Forms (Lemma 3 & Proposition 2)**: `complexTwoDimRzf`,
  `complexTwoDimMmseDr`, `complexTwoDimMvdr`, `complexTwoDimRzf_eq_rzfBeamformerOfLambda`,
  `complexTwoDimMmseDr_eq_mmseDrBeamformer`, `complexTwoDimMvdr_eq_mvdrBeamformer`,
  `complexTwoDimMvdr_eq_sub`.
- **Main Theorems (Theorems 3 & 5, Lemma 3)**: `complexRzfMseFormula_eq_mmseDr_add_sq`,
  `complexRzfMseFormula_isMinOn`, `beamformerMSE_rzf_complex_eq`, `achieved_mse_complex_eq`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 4.3, Theorem 3 (eqs. (26)--(30)): `complexDeltaOne`, `complexDeltaTwo`, `complexGamma`,
  `complexOptimalLambda`, `complexRzfMseFormula`, `complexRzfMseFormula_isMinOn`,
  `beamformerMSE_rzf_complex_eq`.
- Section 4.3, Theorem 5 (eq. (31)): `achieved_mse_complex_eq`.
- Section 4.4.3, Lemma 3 (eqs. (35)--(36)) & Section 4.4.5, Proposition 2 (eq. (37)):
  `complexTwoDimRzf`, `complexTwoDimMmseDr`, `complexTwoDimMvdr`,
  `complexTwoDimRzf_eq_rzfBeamformerOfLambda`, `complexTwoDimMmseDr_eq_mmseDrBeamformer`,
  `complexTwoDimMvdr_eq_mvdrBeamformer`, `complexTwoDimMvdr_eq_sub`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ComplexOrder Topology

namespace Papers.arxiv_2109_05342

section ComplexDefinitions

/-- Real phase-projected parameter `δ₁ = σₙ² tan τ - |c₁| cos τ cos(φ_c + φ_z)` in the complex
single-interference case. -/
noncomputable def complexDeltaOne (σnSq τ c₁Abs ϕc ϕz : ℝ) : ℝ :=
  σnSq * Real.tan τ - c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz)

/-- Definitional equation for `complexDeltaOne`. -/
theorem complexDeltaOne_def (σnSq τ c₁Abs ϕc ϕz : ℝ) :
    complexDeltaOne σnSq τ c₁Abs ϕc ϕz =
      σnSq * Real.tan τ - c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz) :=
  rfl

/-- Complex parameter `δ₂ = σₙ² tan τ - |c₁| cos τ exp(i(φ_c + φ_z))` in the complex
single-interference case. -/
noncomputable def complexDeltaTwo (σnSq τ c₁Abs ϕc ϕz : ℝ) : ℂ :=
  (σnSq * Real.tan τ : ℂ) -
    (c₁Abs * Real.cos τ : ℂ) * Complex.exp (Complex.I * ((ϕc + ϕz : ℝ) : ℂ))

/-- Regime ratio `γ = (δ₁ σₙ² tan τ) / |δ₂|²` for `δ₂ ≠ 0` in the complex single-interference
case. -/
noncomputable def complexGamma (σnSq τ c₁Abs ϕc ϕz : ℝ) : ℝ :=
  complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ /
    Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz)

/-- Definitional equation for `complexGamma`. -/
theorem complexGamma_def (σnSq τ c₁Abs ϕc ϕz : ℝ) :
    complexGamma σnSq τ c₁Abs ϕc ϕz =
      complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ /
        Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) :=
  rfl

/-- Optimal Lagrange multiplier `λ_ε` in the complex single-interference case:
`((σ₁² cos² τ + σₙ²) / cos² τ) * ((1 - γ) / γ)` when `γ ∈ (0, 1)` and `0` otherwise. -/
noncomputable def complexOptimalLambda (σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ) : ℝ :=
  let γ := complexGamma σnSq τ c₁Abs ϕc ϕz
  if γ ∈ Set.Ioo 0 1 then
    (σ₁Sq * Real.cos τ ^ 2 + σnSq) / Real.cos τ ^ 2 * ((1 - γ) / γ)
  else 0

/-- Definitional equation for `complexOptimalLambda`. -/
theorem complexOptimalLambda_def (σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ) :
    complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz =
      let γ := complexGamma σnSq τ c₁Abs ϕc ϕz
      if γ ∈ Set.Ioo 0 1 then
        (σ₁Sq * Real.cos τ ^ 2 + σnSq) / Real.cos τ ^ 2 * ((1 - γ) / γ)
      else 0 :=
  rfl

/-- Closed-form MSE `MSE(λ)` as a function of the Lagrange multiplier `λ` in the complex
single-interference case. -/
noncomputable def complexRzfMseFormula (σ₁Sq σnSq τ c₁Abs ϕc ϕz lam : ℝ) : ℝ :=
  Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
    (singleInterfDenom σ₁Sq σnSq τ lam) ^ 2 -
    2 * σnSq * complexDeltaOne σnSq τ c₁Abs ϕc ϕz * Real.tan τ /
      singleInterfDenom σ₁Sq σnSq τ lam +
    σnSq * (Real.tan τ ^ 2 + 1)

/-- Definitional equation for `complexRzfMseFormula`. -/
theorem complexRzfMseFormula_def (σ₁Sq σnSq τ c₁Abs ϕc ϕz lam : ℝ) :
    complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam =
      Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
        (singleInterfDenom σ₁Sq σnSq τ lam) ^ 2 -
        2 * σnSq * complexDeltaOne σnSq τ c₁Abs ϕc ϕz * Real.tan τ /
          singleInterfDenom σ₁Sq σnSq τ lam +
        σnSq * (Real.tan τ ^ 2 + 1) :=
  rfl

/-- Closed-form 2D complex RZF beamformer `w_RZF(λ)` for `h₀ = [0, 1]ᵀ` and
`h₁ = [cos τ, sin τ exp(i φ_z)]ᵀ`. -/
noncomputable def complexTwoDimRzf (σ₁Sq σnSq τ ϕz c₁Abs ϕc lam : ℝ) :
    EuclideanSpace ℂ (Fin 2) :=
  let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
  let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
  WithLp.toLp 2
    ![-((Real.cos τ : ℂ) * (((σ₁Sq + lam : ℝ) : ℂ) * star z + c₁)) /
      (((σ₁Sq + lam : ℝ) : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)), 1]

/-- Definitional equation for `complexTwoDimRzf`. -/
theorem complexTwoDimRzf_def (σ₁Sq σnSq τ ϕz c₁Abs ϕc lam : ℝ) :
    complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam =
      let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
      let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
      WithLp.toLp 2
        ![-((Real.cos τ : ℂ) * (((σ₁Sq + lam : ℝ) : ℂ) * star z + c₁)) /
          (((σ₁Sq + lam : ℝ) : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)), 1] :=
  rfl

/-- Closed-form 2D complex MMSE-DR beamformer (Proposition 2). -/
noncomputable def complexTwoDimMmseDr (σ₁Sq σnSq τ ϕz : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
  WithLp.toLp 2
    ![-((σ₁Sq : ℂ) * star z * (Real.cos τ : ℂ)) /
      ((σ₁Sq : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)), 1]

/-- Definitional equation for `complexTwoDimMmseDr`. -/
theorem complexTwoDimMmseDr_def (σ₁Sq σnSq τ ϕz : ℝ) :
    complexTwoDimMmseDr σ₁Sq σnSq τ ϕz =
      let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
      WithLp.toLp 2
        ![-((σ₁Sq : ℂ) * star z * (Real.cos τ : ℂ)) /
          ((σ₁Sq : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)), 1] :=
  rfl

/-- Closed-form 2D complex MVDR beamformer (Proposition 2). -/
noncomputable def complexTwoDimMvdr (σ₁Sq σnSq τ ϕz c₁Abs ϕc : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
  let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
  WithLp.toLp 2
    ![-((Real.cos τ : ℂ) * ((σ₁Sq : ℂ) * star z + c₁)) /
      ((σ₁Sq : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)), 1]

/-- Definitional equation for `complexTwoDimMvdr`. -/
theorem complexTwoDimMvdr_def (σ₁Sq σnSq τ ϕz c₁Abs ϕc : ℝ) :
    complexTwoDimMvdr σ₁Sq σnSq τ ϕz c₁Abs ϕc =
      let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
      let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
      WithLp.toLp 2
        ![-((Real.cos τ : ℂ) * ((σ₁Sq : ℂ) * star z + c₁)) /
          ((σ₁Sq : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)), 1] :=
  rfl

/-- Real part of `complexDeltaTwo` equals `complexDeltaOne`. -/
@[simp]
theorem complexDeltaTwo_re (σnSq τ c₁Abs ϕc ϕz : ℝ) :
    (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz).re = complexDeltaOne σnSq τ c₁Abs ϕc ϕz := by
  unfold complexDeltaTwo complexDeltaOne
  rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of `complexDeltaTwo` equals `-|c₁| cos τ sin(φ_c + φ_z)`. -/
@[simp]
theorem complexDeltaTwo_im (σnSq τ c₁Abs ϕc ϕz : ℝ) :
    (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz).im =
      -(c₁Abs * Real.cos τ * Real.sin (ϕc + ϕz)) := by
  unfold complexDeltaTwo
  rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
  simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Decomposition `|δ₂|² = δ₁² + (|c₁| cos τ sin(φ_c + φ_z))²` (eq. (36)). -/
theorem normSq_complexDeltaTwo_eq (σnSq τ c₁Abs ϕc ϕz : ℝ) :
    Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) =
      (complexDeltaOne σnSq τ c₁Abs ϕc ϕz) ^ 2 +
        (c₁Abs * Real.cos τ * Real.sin (ϕc + ϕz)) ^ 2 := by
  rw [Complex.normSq_apply, complexDeltaTwo_re, complexDeltaTwo_im]
  ring

/-- Vanishing of `δ₂` implies vanishing of `δ₁`. -/
theorem complexDeltaOne_eq_zero_of_deltaTwo_eq_zero {σnSq τ c₁Abs ϕc ϕz : ℝ}
    (h : complexDeltaTwo σnSq τ c₁Abs ϕc ϕz = 0) :
    complexDeltaOne σnSq τ c₁Abs ϕc ϕz = 0 := by
  rw [← complexDeltaTwo_re, h, Complex.zero_re]

/-- Difference formula `w_MVDR = w_MMSE-DR - [c₁ cos τ / (σ₁² cos² τ + σₙ²), 0]ᵀ` in 2D complex
coordinates (eq. (37)). -/
theorem complexTwoDimMvdr_eq_sub (σ₁Sq σnSq τ ϕz c₁Abs ϕc : ℝ) :
    let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
    complexTwoDimMvdr σ₁Sq σnSq τ ϕz c₁Abs ϕc =
      complexTwoDimMmseDr σ₁Sq σnSq τ ϕz -
        WithLp.toLp 2
          ![c₁ * (Real.cos τ : ℂ) /
            ((σ₁Sq : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)), 0] := by
  intro c₁
  ext i
  fin_cases i
  · simp only [complexTwoDimMvdr, complexTwoDimMmseDr, PiLp.sub_apply, PiLp.toLp_apply,
      Fin.zero_eta, Matrix.cons_val_zero, c₁]
    ring
  · simp [complexTwoDimMvdr, complexTwoDimMmseDr]

end ComplexDefinitions

section ComplexTwoDimClosedForms

private lemma cos_pos_of_mem_Ico_pi_half {τ : ℝ} (hτ : τ ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < Real.cos τ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩

lemma abs_sin_lt_one_of_mem_Ico_pi_half {τ : ℝ} (hτ : τ ∈ Set.Ico 0 (Real.pi / 2)) :
    |Real.sin τ| < 1 :=
  abs_sin_lt_one_of_mem_Ioo_pi_half ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩

private lemma twoDimComplexCovMatrix_posDef {σ₀Sq σ₁Sq σnSq τ ϕz c₁Abs ϕc : ℝ}
    (hσ₀ : 0 < σ₀Sq) (_hσ₁ : 0 ≤ σ₁Sq) (hσn : 0 < σnSq)
    (hc₁ : c₁Abs ^ 2 ≤ σ₀Sq * σ₁Sq) :
    let h₀ := canonicalTwoDir₀ ℂ
    let h₁ := canonicalTwoDir₁Complex τ ϕz
    let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
    (twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![(σ₁Sq : ℂ)]]) h₀ h₁).PosDef := by
  intro h₀ h₁ c₁
  have hexp : ‖Complex.exp (Complex.I * (ϕc : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I ϕc
  have hc₁_norm : ‖c₁‖ ^ 2 = c₁Abs ^ 2 := by
    simp only [c₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one, sq_abs]
  have hS :
      (sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]])).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b
      · change (starRingEnd ℂ)
            (sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]]) 0 0) =
          sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]]) 0 0
        rw [sourceCovMatrix_zero_zero]
        simp
      · change (starRingEnd ℂ)
            (sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]])
              (Fin.succ 0) 0) =
          sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]])
            0 (Fin.succ 0)
        rw [sourceCovMatrix_succ_zero, sourceCovMatrix_zero_succ]
        rfl
      · change (starRingEnd ℂ)
            (sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]])
              0 (Fin.succ 0)) =
          sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]])
            (Fin.succ 0) 0
        rw [sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero]
        simp
      · change (starRingEnd ℂ)
            (sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]])
              (Fin.succ 0) (Fin.succ 0)) =
          sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![(σ₁Sq : ℂ)]])
            (Fin.succ 0) (Fin.succ 0)
        rw [sourceCovMatrix_succ_succ]
        simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, sourceCovMatrix_zero_zero,
        sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero, sourceCovMatrix_succ_succ,
        Matrix.of_apply, Matrix.cons_val_zero, Pi.star_apply]
      set x₀ : ℂ := x 0
      set x₁ : ℂ := x (Fin.succ 0)
      change (0 : ℂ) ≤ star x₀ * ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) +
        star x₁ * (c₁ * x₀ + (σ₁Sq : ℂ) * x₁)
      have hcc : star c₁ * c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow]
      have hx1c : x₁ * star x₁ = ((‖x₁‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, ← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal]
      have hlin_c : ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) * star ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) =
          ((‖(σ₀Sq : ℂ) * x₀ + star c₁ * x₁‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, ← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal]
      have hid : (σ₀Sq : ℂ) * (star x₀ * ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) +
          star x₁ * (c₁ * x₀ + (σ₁Sq : ℂ) * x₁)) =
          ((‖(σ₀Sq : ℂ) * x₀ + star c₁ * x₁‖ ^ 2 +
            (σ₀Sq * σ₁Sq - ‖c₁‖ ^ 2) * ‖x₁‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [← hlin_c, ← hx1c]
        calc
          (σ₀Sq : ℂ) * (star x₀ * ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) +
              star x₁ * (c₁ * x₀ + (σ₁Sq : ℂ) * x₁))
            = ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) *
                ((σ₀Sq : ℂ) * star x₀ + c₁ * star x₁) +
                ((σ₀Sq : ℂ) * (σ₁Sq : ℂ) - star c₁ * c₁) * (x₁ * star x₁) := by ring
          _ = ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) *
                star ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) +
                ((σ₀Sq : ℂ) * (σ₁Sq : ℂ) - ((‖c₁‖ : ℝ) : ℂ) ^ 2) * (x₁ * star x₁) := by
              simp only [← starRingEnd_apply, map_add, map_mul, Complex.conj_ofReal,
                starRingEnd_self_apply]
              rw [starRingEnd_apply, hcc, Complex.ofReal_pow]
      have hprod_nonneg : (0 : ℂ) ≤ (σ₀Sq : ℂ) * (star x₀ * ((σ₀Sq : ℂ) * x₀ + star c₁ * x₁) +
          star x₁ * (c₁ * x₀ + (σ₁Sq : ℂ) * x₁)) := by
        rw [hid, Complex.nonneg_iff]
        refine ⟨add_nonneg (sq_nonneg _) (mul_nonneg ?_ (sq_nonneg _)), rfl⟩
        rw [hc₁_norm]; linarith
      rw [Complex.nonneg_iff] at hprod_nonneg ⊢
      have hre := hprod_nonneg.1
      have him := hprod_nonneg.2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_im, add_zero] at hre him
      exact ⟨nonneg_of_mul_nonneg_right hre hσ₀,
        ((mul_eq_zero.mp him.symm).resolve_left hσ₀.ne').symm⟩
  have hσnC : (0 : ℂ) < (σnSq : ℂ) := by
    rw [Complex.pos_iff]; exact ⟨hσn, rfl⟩
  exact ((Matrix.PosDef.one (n := Fin 2) (R := ℂ)).smul hσnC).add_mul_posSemidef_mul_conjTranspose
    hS (channelMatrix h₀ (fun _ : Fin 1 => h₁))

/-- Closed-form verification of the 2D complex RZF beamformer `w_RZF(λ)` (Lemma 3, eq. (35)). -/
theorem complexTwoDimRzf_eq_rzfBeamformerOfLambda {σ₀Sq σ₁Sq σnSq τ ϕz c₁Abs ϕc lam : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2))
    (hσ₀ : 0 < σ₀Sq) (hσ₁ : 0 ≤ σ₁Sq) (hσn : 0 < σnSq)
    (hc₁ : c₁Abs ^ 2 ≤ σ₀Sq * σ₁Sq) (hlam : 0 ≤ lam) :
    let h₀ := canonicalTwoDir₀ ℂ
    let h₁ := canonicalTwoDir₁Complex τ ϕz
    let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
    let R₂ := twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![(σ₁Sq : ℂ)]]) h₀ h₁
    rzfBeamformerOfLambda R₂ h₀ (interferenceMatrix (fun _ : Fin 1 => h₁)) lam =
      complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam := by
  intro h₀ h₁ c₁ R₂
  have hcos_pos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ
  have hden_pos : 0 < (σ₁Sq + lam) * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ (σ₁Sq + lam) * Real.cos τ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hdenC : (((σ₁Sq + lam : ℝ) : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  have hR₂_pos : R₂.PosDef := twoDimComplexCovMatrix_posDef hσ₀ hσ₁ hσn hc₁
  let M := rzfRegMatrix R₂ (interferenceMatrix (fun _ : Fin 1 => h₁)) lam
  have hM : M.PosDef := rzfRegMatrix_posDef hR₂_pos _ hlam
  let wStar := complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam
  have hwStar_mem : wStar ∈ DistortionlessSet h₀ := by
    simp [DistortionlessSet_def, wStar, complexTwoDimRzf, h₀, canonicalTwoDir₀_def,
      PiLp.inner_apply]
  have hh₀_ne : h₀ ≠ 0 := fun h => by
    have hnorm : ‖h₀‖ = 1 := norm_canonicalTwoDir₀ ℂ
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hMw0 : (M *ᵥ wStar.ofLp) 0 = 0 := by
    change ((rzfRegMatrix (twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![(σ₁Sq : ℂ)]]) h₀ h₁)
      (interferenceMatrix (fun _ : Fin 1 => h₁)) lam) *ᵥ wStar.ofLp) 0 = 0
    simp only [rzfRegMatrix_def, twoDimSignalCovMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, c₁, h₀, h₁, canonicalTwoDir₀_def,
      canonicalTwoDir₁Complex_def, channelMatrix_zero, channelMatrix_succ,
      sourceCovMatrix_zero_zero, sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero,
      sourceCovMatrix_succ_succ, interferenceMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, wStar, complexTwoDimRzf, PiLp.toLp_apply, ← starRingEnd_apply,
      RCLike.ofReal_eq_complex_ofReal]
    simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.one_apply_ne (by decide : (0 : Fin (1 + 1)) ≠ Fin.succ 0),
      map_zero, map_one, map_mul, Complex.conj_ofReal]
    field_simp [hdenC]
    simp only [Complex.ofReal_add, Complex.ofReal_pow]
    ring
  have horth : ∀ w ∈ DistortionlessSet h₀, ⟪w - wStar, M.toEuclideanLin wStar⟫_ℂ = 0 := by
    intro w hw
    have hstar : (starRingEnd ℂ) (w 1) = 1 := by
      have hmem := (mem_distortionlessSet_iff h₀ w).mp hw
      simp only [h₀, canonicalTwoDir₀_def, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        zero_mul, one_mul, zero_add] at hmem
      exact hmem
    have hw1 : w 1 = 1 := by simpa using congr_arg (starRingEnd ℂ) hstar
    have hwStar1 : wStar 1 = 1 := rfl
    simp only [PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_two, hw1, hwStar1, sub_self,
      RCLike.inner_apply, map_zero, Matrix.toLpLin_apply, hMw0, zero_mul, mul_zero, add_zero]
  obtain ⟨_, hmin₁, _⟩ := posDef_distortionless_isUniqueMinOn hM hh₀_ne
  obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn hM hwStar_mem horth
  exact huniq₂ _ (posDef_distortionless_isUniqueMinOn hM hh₀_ne).1 (hmin₁ hwStar_mem)

/-- Closed-form verification of the 2D complex MMSE-DR beamformer (Proposition 2, eq. (32)). -/
theorem complexTwoDimMmseDr_eq_mmseDrBeamformer {σ₁Sq σnSq τ ϕz : ℝ}
    (_hτ : τ ∈ Set.Ico 0 (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    let h₀ := canonicalTwoDir₀ ℂ
    let h₁ := canonicalTwoDir₁Complex τ ϕz
    let Rtilde₂ := twoDimDistortionlessMseMatrix σnSq h₁ (Matrix.of ![![(σ₁Sq : ℂ)]])
    mmseDrBeamformer Rtilde₂ h₀ = complexTwoDimMmseDr σ₁Sq σnSq τ ϕz := by
  intro h₀ h₁ Rtilde₂
  have hden_pos : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  have hdenC : ((σ₁Sq : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  have hC : (Matrix.of ![![(σ₁Sq : ℂ)]] : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; fin_cases a; fin_cases b; simp, fun x => ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Pi.star_apply]
    have hmul : star (x 0) * ((σ₁Sq : ℂ) * x 0) = ((σ₁Sq * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, ← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [hmul, Complex.nonneg_iff]
    exact ⟨mul_nonneg hσ₁.le (sq_nonneg _), rfl⟩
  have hσnC : (0 : ℂ) < (σnSq : ℂ) := by rw [Complex.pos_iff]; exact ⟨hσn, rfl⟩
  have hRtilde₂ : Rtilde₂.PosDef := by
    dsimp only [Rtilde₂]
    rw [twoDimDistortionlessMseMatrix_def, distortionlessMseMatrix_def]
    exact ((Matrix.PosDef.one (n := Fin 2) (R := ℂ)).smul
      hσnC).add_mul_posSemidef_mul_conjTranspose
      hC.transpose (interferenceMatrix (fun _ : Fin 1 => h₁))
  let wStar := complexTwoDimMmseDr σ₁Sq σnSq τ ϕz
  have hwStar_mem : wStar ∈ DistortionlessSet h₀ := by
    simp [DistortionlessSet_def, wStar, complexTwoDimMmseDr, h₀, canonicalTwoDir₀_def,
      PiLp.inner_apply]
  have hh₀_ne : h₀ ≠ 0 := fun h => by
    have hnorm : ‖h₀‖ = 1 := norm_canonicalTwoDir₀ ℂ
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hRw0 : (Rtilde₂ *ᵥ wStar.ofLp) 0 = 0 := by
    change ((twoDimDistortionlessMseMatrix σnSq h₁ (Matrix.of ![![(σ₁Sq : ℂ)]])) *ᵥ
      wStar.ofLp) 0 = 0
    rw [twoDimDistortionlessMseMatrix_def, distortionlessMseMatrix_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      interferenceMatrix_apply, smul_eq_mul, h₁, canonicalTwoDir₁Complex_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, wStar,
      complexTwoDimMmseDr, PiLp.toLp_apply, ← starRingEnd_apply, map_mul, Complex.conj_ofReal,
      RCLike.ofReal_eq_complex_ofReal]
    field_simp [hdenC]
    simp only [Complex.ofReal_pow]
    ring
  have horth : ∀ w ∈ DistortionlessSet h₀, ⟪w - wStar, Rtilde₂.toEuclideanLin wStar⟫_ℂ = 0 := by
    intro w hw
    have hstar : (starRingEnd ℂ) (w 1) = 1 := by
      have hmem := (mem_distortionlessSet_iff h₀ w).mp hw
      simp only [h₀, canonicalTwoDir₀_def, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        zero_mul, one_mul, zero_add] at hmem
      exact hmem
    have hw1 : w 1 = 1 := by simpa using congr_arg (starRingEnd ℂ) hstar
    have hwStar1 : wStar 1 = 1 := rfl
    simp only [PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_two, hw1, hwStar1, sub_self,
      RCLike.inner_apply, map_zero, Matrix.toLpLin_apply, hRw0, zero_mul, mul_zero, add_zero]
  obtain ⟨_, hmin₁, _⟩ := posDef_distortionless_isUniqueMinOn hRtilde₂ hh₀_ne
  obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn hRtilde₂ hwStar_mem horth
  exact huniq₂ _ (posDef_distortionless_isUniqueMinOn hRtilde₂ hh₀_ne).1 (hmin₁ hwStar_mem)

/-- Closed-form verification of the 2D complex MVDR beamformer (Proposition 2, eq. (33)). -/
theorem complexTwoDimMvdr_eq_mvdrBeamformer {σ₀Sq σ₁Sq σnSq τ ϕz c₁Abs ϕc : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2))
    (hσ₀ : 0 < σ₀Sq) (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq)
    (hc₁ : c₁Abs ^ 2 ≤ σ₀Sq * σ₁Sq) :
    let h₀ := canonicalTwoDir₀ ℂ
    let h₁ := canonicalTwoDir₁Complex τ ϕz
    let c₁ : ℂ := (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ))
    let R₂ := twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![(σ₁Sq : ℂ)]]) h₀ h₁
    mvdrBeamformer R₂ h₀ = complexTwoDimMvdr σ₁Sq σnSq τ ϕz c₁Abs ϕc := by
  have h0 := complexTwoDimRzf_eq_rzfBeamformerOfLambda (ϕz := ϕz) (ϕc := ϕc)
    hτ hσ₀ hσ₁.le hσn hc₁ le_rfl
  simpa only [rzfBeamformerOfLambda_zero, complexTwoDimRzf, add_zero, complexTwoDimMvdr] using h0

end ComplexTwoDimClosedForms

section ComplexMainTheorems

private lemma complexTwoDimRzf_coordZero {σ₁Sq σnSq τ ϕz c₁Abs ϕc lam : ℝ}
    (hcos : Real.cos τ ≠ 0) (hden : singleInterfDenom σ₁Sq σnSq τ lam ≠ 0) :
    (complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam).ofLp 0 =
      -star (Complex.exp (Complex.I * (ϕz : ℂ))) *
        ((Real.tan τ : ℂ) -
          complexDeltaTwo σnSq τ c₁Abs ϕc ϕz / (singleInterfDenom σ₁Sq σnSq τ lam : ℂ)) := by
  set g : ℝ := singleInterfDenom σ₁Sq σnSq τ lam
  set δ₂ : ℂ := complexDeltaTwo σnSq τ c₁Abs ϕc ϕz
  set e_z : ℂ := Complex.exp (Complex.I * (ϕz : ℂ))
  set e_c : ℂ := Complex.exp (Complex.I * (ϕc : ℂ))
  have hdenC : (((σ₁Sq + lam : ℝ) : ℂ) * ((Real.cos τ ^ 2 : ℝ) : ℂ) + (σnSq : ℂ)) = (g : ℂ) := by
    dsimp [g]; rw [singleInterfDenom_def]; push_cast; ring
  have hdenC_ne : (g : ℂ) ≠ 0 := by exact_mod_cast hden
  have hcosC_ne : (Real.cos τ : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hez_star : star e_z = Complex.exp (-Complex.I * (ϕz : ℂ)) := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * (ϕz : ℂ))) =
      Complex.exp (-Complex.I * (ϕz : ℂ))
    rw [← Complex.exp_conj]
    simp [mul_comm]
  have hez_mul_star : e_z * star e_z = 1 := by
    rw [hez_star, ← Complex.exp_add]
    simp
  have hez_ec : e_z * e_c = Complex.exp (Complex.I * ((ϕc + ϕz : ℝ) : ℂ)) := by
    dsimp [e_z, e_c]; rw [← Complex.exp_add]; push_cast; ring_nf
  have htan : (Real.cos τ : ℂ) * (Real.tan τ : ℂ) = (Real.sin τ : ℂ) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp [hcosC_ne]
  have hct : (Real.cos τ : ℂ) ^ 2 * (Real.tan τ : ℂ) = (Real.sin τ : ℂ) * (Real.cos τ : ℂ) := by
    calc
      (Real.cos τ : ℂ) ^ 2 * (Real.tan τ : ℂ)
        = (Real.cos τ : ℂ) * ((Real.cos τ : ℂ) * (Real.tan τ : ℂ)) := by ring
      _ = (Real.cos τ : ℂ) * (Real.sin τ : ℂ) := by rw [htan]
      _ = (Real.sin τ : ℂ) * (Real.cos τ : ℂ) := by ring
  have hkey : (Real.cos τ : ℂ) * (((σ₁Sq + lam : ℝ) : ℂ) * ((Real.sin τ : ℂ) * star e_z) +
      (c₁Abs : ℂ) * e_c) = star e_z * ((g : ℂ) * (Real.tan τ : ℂ) - δ₂) := by
    calc
      (Real.cos τ : ℂ) * (((σ₁Sq + lam : ℝ) : ℂ) * ((Real.sin τ : ℂ) * star e_z) +
          (c₁Abs : ℂ) * e_c)
        = star e_z * (((σ₁Sq + lam : ℝ) : ℂ) * (Real.sin τ : ℂ) * (Real.cos τ : ℂ)) +
            1 * ((c₁Abs : ℂ) * (Real.cos τ : ℂ) * e_c) := by ring
      _ = star e_z * (((σ₁Sq + lam : ℝ) : ℂ) * (Real.sin τ : ℂ) * (Real.cos τ : ℂ)) +
            (e_z * star e_z) * ((c₁Abs : ℂ) * (Real.cos τ : ℂ) * e_c) := by rw [hez_mul_star]
      _ = star e_z * (((σ₁Sq + lam : ℝ) : ℂ) * (Real.sin τ : ℂ) * (Real.cos τ : ℂ) +
            (c₁Abs : ℂ) * (Real.cos τ : ℂ) * (e_z * e_c)) := by ring
      _ = star e_z * ((g : ℂ) * (Real.tan τ : ℂ) - δ₂) := by
          rw [hez_ec]
          dsimp [g, δ₂, complexDeltaTwo]
          rw [singleInterfDenom_def]
          simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
          linear_combination -(starRingEnd ℂ) e_z * ((lam : ℂ) + (σ₁Sq : ℂ)) * hct
  simp only [complexTwoDimRzf, PiLp.toLp_apply, Matrix.cons_val_zero, hdenC]
  rw [star_mul, Complex.star_def, Complex.conj_ofReal,
    mul_comm ((starRingEnd ℂ) (Complex.exp (Complex.I * (ϕz : ℂ)))), ← Complex.star_def]
  change -(↑(Real.cos τ) * (↑(σ₁Sq + lam) * (↑(Real.sin τ) * star e_z) + ↑c₁Abs * e_c)) / ↑g =
    -star e_z * (↑(Real.tan τ) - δ₂ / ↑g)
  rw [hkey]
  field_simp [hdenC_ne]

private lemma complexTwoDimRzf_inner {σ₁Sq σnSq τ ϕz c₁Abs ϕc lam : ℝ}
    (hcos : Real.cos τ ≠ 0) (hden : singleInterfDenom σ₁Sq σnSq τ lam ≠ 0) :
    ⟪canonicalTwoDir₁Complex τ ϕz, complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam⟫_ℂ =
      star (Complex.exp (Complex.I * (ϕz : ℂ))) * (Real.cos τ : ℂ) *
        (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz / (singleInterfDenom σ₁Sq σnSq τ lam : ℂ)) := by
  have hcosC_ne : (Real.cos τ : ℂ) ≠ 0 := by exact_mod_cast hcos
  have htan : (Real.cos τ : ℂ) * (Real.tan τ : ℂ) = (Real.sin τ : ℂ) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp [hcosC_ne]
  have hw0 := complexTwoDimRzf_coordZero (ϕz := ϕz) (c₁Abs := c₁Abs) (ϕc := ϕc) hcos hden
  have hw1 : (complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam).ofLp 1 = 1 := rfl
  simp only [PiLp.inner_apply, Fin.sum_univ_two, canonicalTwoDir₁Complex_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply]
  rw [hw0, hw1]
  set e_z : ℂ := Complex.exp (Complex.I * (ϕz : ℂ))
  set δ₂ : ℂ := complexDeltaTwo σnSq τ c₁Abs ϕc ϕz
  set g : ℝ := singleInterfDenom σ₁Sq σnSq τ lam
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  calc
    -(starRingEnd ℂ) e_z * ((Real.tan τ : ℂ) - δ₂ / (g : ℂ)) * (Real.cos τ : ℂ) +
        1 * ((starRingEnd ℂ) e_z * (Real.sin τ : ℂ))
      = (starRingEnd ℂ) e_z * ((Real.sin τ : ℂ) - (Real.cos τ : ℂ) * (Real.tan τ : ℂ) +
          (Real.cos τ : ℂ) * (δ₂ / (g : ℂ))) := by ring
    _ = (starRingEnd ℂ) e_z * (Real.cos τ : ℂ) * (δ₂ / (g : ℂ)) := by rw [htan]; ring

private lemma complexTwoDimRzf_coordZero_and_inner {σ₁Sq σnSq τ ϕz c₁Abs ϕc lam : ℝ}
    (hcos : Real.cos τ ≠ 0) (hden : singleInterfDenom σ₁Sq σnSq τ lam ≠ 0) :
    ‖(complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam).ofLp 0‖ ^ 2 =
      Real.tan τ ^ 2 -
        2 * complexDeltaOne σnSq τ c₁Abs ϕc ϕz * Real.tan τ / singleInterfDenom σ₁Sq σnSq τ lam +
        Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) /
          singleInterfDenom σ₁Sq σnSq τ lam ^ 2 ∧
    ‖⟪canonicalTwoDir₁Complex τ ϕz,
        complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam⟫_ℂ‖ ^ 2 =
      Real.cos τ ^ 2 * Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) /
        singleInterfDenom σ₁Sq σnSq τ lam ^ 2 := by
  have hez_norm : ‖star (Complex.exp (Complex.I * (ϕz : ℂ)))‖ = 1 := by
    rw [norm_star, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I ϕz
  have hw0 := complexTwoDimRzf_coordZero (ϕz := ϕz) (c₁Abs := c₁Abs) (ϕc := ϕc) hcos hden
  have hinner_w := complexTwoDimRzf_inner (ϕz := ϕz) (c₁Abs := c₁Abs) (ϕc := ϕc) hcos hden
  refine ⟨?_, ?_⟩
  · rw [hw0, norm_mul, norm_neg, hez_norm, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub, Complex.normSq_ofReal, Complex.normSq_div, Complex.normSq_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.div_ofReal_re, complexDeltaTwo_re]
    field_simp [hden]
    ring
  · rw [hinner_w, norm_mul, norm_mul, hez_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← Complex.normSq_eq_norm_sq, sq_abs, Complex.normSq_div, Complex.normSq_ofReal]
    ring

/-- Exact MSE evaluation of the 2D complex RZF beamformer `complexTwoDimRzf` (Lemma 3, eq. (26)).
-/
theorem beamformerMSE_complexTwoDimRzf_eq {σ₁Sq σnSq τ ϕz c₁Abs ϕc lam : ℝ}
    (hcos : Real.cos τ ≠ 0) (hden : singleInterfDenom σ₁Sq σnSq τ lam ≠ 0) :
    beamformerMSE σnSq (fun _ : Fin 1 => canonicalTwoDir₁Complex τ ϕz)
      (Matrix.of ![![(σ₁Sq : ℂ)]]) (complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam) =
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam := by
  obtain ⟨hw0_norm_sq, hinterf_norm_sq⟩ :=
    complexTwoDimRzf_coordZero_and_inner (ϕz := ϕz) (c₁Abs := c₁Abs) (ϕc := ϕc) hcos hden
  rw [beamformerMSE_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
  have hw1 : (complexTwoDimRzf σ₁Sq σnSq τ ϕz c₁Abs ϕc lam).ofLp 1 = 1 := rfl
  rw [hw1, norm_one, one_pow, ← inner_conj_symm, mul_assoc,
    RCLike.conj_mul, norm_inner_symm, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, hw0_norm_sq, hinterf_norm_sq]
  dsimp [complexRzfMseFormula]
  ring

/-- Complete-the-square decomposition of `complexRzfMseFormula` separating `MSE_MMSE-DR`, the
irreducible imaginary phase mismatch penalty, and the quadratic deviation in `δ₁ / g(λ)`. -/
theorem complexRzfMseFormula_eq_mmseDr_add_sq {σ₁Sq σnSq τ c₁Abs ϕc ϕz lam : ℝ}
    (hcos : Real.cos τ ≠ 0) (hden0 : σ₁Sq * Real.cos τ ^ 2 + σnSq ≠ 0)
    (hden : singleInterfDenom σ₁Sq σnSq τ lam ≠ 0) :
    complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam =
      singleInterfMmseDrMse σ₁Sq σnSq τ +
        (c₁Abs * Real.cos τ * Real.sin (ϕc + ϕz)) ^ 2 * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
          (singleInterfDenom σ₁Sq σnSq τ lam) ^ 2 +
        (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
          (complexDeltaOne σnSq τ c₁Abs ϕc ϕz / singleInterfDenom σ₁Sq σnSq τ lam -
            σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq)) ^ 2 := by
  have hden0' : Real.cos τ ^ 2 * σ₁Sq + σnSq ≠ 0 := by rwa [mul_comm]
  unfold complexRzfMseFormula
  rw [singleInterfMmseDrMse_def, normSq_complexDeltaTwo_eq, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  field_simp [hcos, hden, hden0, hden0']
  linear_combination
    (Real.cos τ ^ 2 * σ₁Sq * σnSq) * singleInterfDenom σ₁Sq σnSq τ lam ^ 2 * hsc

/-- Evaluation of `complexRzfMseFormula` at `lam = 0` equals `singleInterfMvdrMse` with
`|c₁|² = c₁Abs²`. -/
theorem complexRzfMseFormula_zero {σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ} (hcos : Real.cos τ ≠ 0)
    (hden0 : σ₁Sq * Real.cos τ ^ 2 + σnSq ≠ 0) :
    complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz 0 =
      singleInterfMvdrMse σ₁Sq σnSq τ (c₁Abs ^ 2) := by
  have hden : singleInterfDenom σ₁Sq σnSq τ 0 = σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    simp [singleInterfDenom_def]
  rw [complexRzfMseFormula_eq_mmseDr_add_sq hcos hden0 (by rwa [hden]), hden]
  unfold complexDeltaOne
  rw [singleInterfMmseDrMse_def, singleInterfMvdrMse_def, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin (ϕc + ϕz) ^ 2 + Real.cos (ϕc + ϕz) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (ϕc + ϕz)
  field_simp [hcos, hden0]
  linear_combination c₁Abs ^ 2 * Real.cos τ ^ 4 * hsc

/-- Limit `lim_{λ → ∞} complexRzfMseFormula(λ) = singleInterfZfMse`. -/
theorem tendsto_complexRzfMseFormula_atTop {σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ} (hcos : Real.cos τ ≠ 0) :
    Tendsto (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz) atTop
      (𝓝 (singleInterfZfMse σnSq τ)) := by
  have hg : Tendsto (singleInterfDenom σ₁Sq σnSq τ) atTop atTop := by
    have hfun : singleInterfDenom σ₁Sq σnSq τ =
        fun lam => Real.cos τ ^ 2 * lam + (σ₁Sq * Real.cos τ ^ 2 + σnSq) := by
      ext lam; rw [singleInterfDenom_def]; ring
    rw [hfun]
    exact (tendsto_id.const_mul_atTop (sq_pos_of_ne_zero hcos)).atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun lam =>
      Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
        (singleInterfDenom σ₁Sq σnSq τ lam) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by simpa only [sq] using hg.atTop_mul_atTop₀ hg)
  have h2 : Tendsto (fun lam =>
      2 * σnSq * complexDeltaOne σnSq τ c₁Abs ϕc ϕz * Real.tan τ /
        singleInterfDenom σ₁Sq σnSq τ lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  unfold complexRzfMseFormula
  rw [singleInterfZfMse_def]
  simpa using (h1.sub h2).add tendsto_const_nhds

/-- Lemma 3 / Theorem 3: exact monotonicity and global minimization of `complexRzfMseFormula`
over `lam ∈ [0, ∞)` across `δ₂ = 0`, `γ ≤ 0`, `γ ≥ 1`, and `γ ∈ (0, 1)`. -/
theorem complexRzfMseFormula_isMinOn {σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    let δ₂ := complexDeltaTwo σnSq τ c₁Abs ϕc ϕz
    let γ := complexGamma σnSq τ c₁Abs ϕc ϕz
    (δ₂ = 0 → ∀ lam : ℝ,
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam = singleInterfZfMse σnSq τ) ∧
    (δ₂ ≠ 0 → γ ≤ 0 →
      StrictAntiOn (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz) (Set.Ici 0) ∧
      ∀ lam ∈ Set.Ici (0 : ℝ),
        singleInterfZfMse σnSq τ < complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam) ∧
    (δ₂ ≠ 0 → 1 ≤ γ →
      StrictMonoOn (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz) (Set.Ici 0) ∧
      complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz = 0 ∧
      IsMinOn (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz) (Set.Ici 0) 0) ∧
    (δ₂ ≠ 0 → γ ∈ Set.Ioo 0 1 →
      0 < complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz ∧
      IsMinOn (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz) (Set.Ici 0)
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) ∧
      ∀ lam ∈ Set.Ici (0 : ℝ),
        lam ≠ complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz →
          complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
            (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) <
          complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam) := by
  intro δ₂ γ
  let δ₁ := complexDeltaOne σnSq τ c₁Abs ϕc ϕz
  have hδ₁_eq : complexDeltaOne σnSq τ c₁Abs ϕc ϕz = δ₁ := rfl
  have hδ₂_eq : complexDeltaTwo σnSq τ c₁Abs ϕc ϕz = δ₂ := rfl
  have hγ_eq : complexGamma σnSq τ c₁Abs ϕc ϕz = γ := rfl
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ
  have hsin_nonneg : 0 ≤ Real.sin τ :=
    Real.sin_nonneg_of_mem_Icc ⟨hτ.1, le_trans (le_of_lt hτ.2) (half_le_self Real.pi_pos.le)⟩
  have htan_nonneg : 0 ≤ Real.tan τ := by
    rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin_nonneg hcos.le
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hδ₂0 lam
    have hδ₁0 : δ₁ = 0 := complexDeltaOne_eq_zero_of_deltaTwo_eq_zero hδ₂0
    simp only [complexRzfMseFormula, singleInterfZfMse_def, hδ₂_eq, hδ₁_eq, hδ₂0, hδ₁0,
      Complex.normSq_zero]
    ring
  · intro hδ₂ne hγle
    have hnsq_pos : 0 < Complex.normSq δ₂ := Complex.normSq_pos.mpr hδ₂ne
    have hcoef : 0 ≤ -(2 * σnSq * δ₁ * Real.tan τ) := by
      rcases eq_or_lt_of_le htan_nonneg with htan0 | htan_pos
      · rw [← htan0]; simp
      · have hprod : δ₁ * σnSq * Real.tan τ ≤ 0 :=
          (div_nonpos_iff.mp hγle).resolve_left (by push Not; intro _; exact hnsq_pos) |>.1
        linarith
    have hanti : StrictAntiOn (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz) (Set.Ici 0) := by
      intro lam₁ hlam₁ lam₂ hlam₂ hlt
      have hg₁ : 0 < singleInterfDenom σ₁Sq σnSq τ lam₁ :=
        singleInterfDenom_pos hσ₁.le hσn hlam₁
      have hg₂ : 0 < singleInterfDenom σ₁Sq σnSq τ lam₂ :=
        singleInterfDenom_pos hσ₁.le hσn hlam₂
      have hglt : singleInterfDenom σ₁Sq σnSq τ lam₁ < singleInterfDenom σ₁Sq σnSq τ lam₂ :=
        singleInterfDenom_strictMono hcos.ne' hlt
      unfold complexRzfMseFormula
      have h1 : Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
          (singleInterfDenom σ₁Sq σnSq τ lam₂) ^ 2 <
          Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
          (singleInterfDenom σ₁Sq σnSq τ lam₁) ^ 2 :=
        div_lt_div_of_pos_left (mul_pos hnsq_pos hden0) (sq_pos_of_pos hg₁)
          (sq_lt_sq.mpr (by rw [abs_of_pos hg₁, abs_of_pos hg₂]; exact hglt))
      have h2 : -(2 * σnSq * δ₁ * Real.tan τ / singleInterfDenom σ₁Sq σnSq τ lam₂) ≤
          -(2 * σnSq * δ₁ * Real.tan τ / singleInterfDenom σ₁Sq σnSq τ lam₁) := by
        rw [← neg_div, ← neg_div]
        exact div_le_div_of_nonneg_left hcoef hg₁ hglt.le
      rw [hδ₁_eq, hδ₂_eq]
      linarith
    refine ⟨hanti, fun lam hlam => ?_⟩
    have htend := tendsto_complexRzfMseFormula_atTop (σ₁Sq := σ₁Sq) (σnSq := σnSq)
      (c₁Abs := c₁Abs) (ϕc := ϕc) (ϕz := ϕz) hcos.ne'
    have hlam_nonneg : (0 : ℝ) ≤ lam := hlam
    have hlam1_mem : lam + 1 ∈ Set.Ici (0 : ℝ) := by
      have : (0 : ℝ) ≤ lam + 1 := by linarith
      exact this
    have hgt : complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz (lam + 1) <
        complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam :=
      hanti hlam hlam1_mem (lt_add_one lam)
    have hle : singleInterfZfMse σnSq τ ≤
        complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz (lam + 1) :=
      le_of_tendsto htend (by
        filter_upwards [eventually_ge_atTop (lam + 1)] with x hx
        rcases eq_or_lt_of_le hx with rfl | hlt'
        · exact le_rfl
        · have hx_mem : x ∈ Set.Ici (0 : ℝ) := by
            have : (0 : ℝ) ≤ x := by linarith
            exact this
          exact (hanti hlam1_mem hx_mem hlt').le)
    linarith
  · intro hδ₂ne hγge1
    have hnsq_pos : 0 < Complex.normSq δ₂ := Complex.normSq_pos.mpr hδ₂ne
    have hγpos : 0 < γ := by linarith
    have hprod_ge : Complex.normSq δ₂ ≤ δ₁ * σnSq * Real.tan τ := by
      simpa using (le_div_iff₀ hnsq_pos).mp hγge1
    have hδ₁_pos : 0 < δ₁ := by
      have hpos_prod : 0 < δ₁ * (σnSq * Real.tan τ) := by linarith
      exact pos_of_mul_pos_left hpos_prod (mul_nonneg hσn.le htan_nonneg)
    have htan_pos : 0 < Real.tan τ := by
      have hpos_prod : 0 < (δ₁ * σnSq) * Real.tan τ := by linarith
      exact pos_of_mul_pos_right hpos_prod (mul_pos hδ₁_pos hσn).le
    have hmono : StrictMonoOn (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz) (Set.Ici 0) := by
      intro lam₁ hlam₁ lam₂ hlam₂ hlt
      have hg₁ : 0 < singleInterfDenom σ₁Sq σnSq τ lam₁ :=
        singleInterfDenom_pos hσ₁.le hσn hlam₁
      have hg₂ : 0 < singleInterfDenom σ₁Sq σnSq τ lam₂ :=
        singleInterfDenom_pos hσ₁.le hσn hlam₂
      have hglt : singleInterfDenom σ₁Sq σnSq τ lam₁ < singleInterfDenom σ₁Sq σnSq τ lam₂ :=
        singleInterfDenom_strictMono hcos.ne' hlt
      have hg0_le : σ₁Sq * Real.cos τ ^ 2 + σnSq ≤ singleInterfDenom σ₁Sq σnSq τ lam₁ := by
        rw [singleInterfDenom_def]
        have : 0 ≤ Real.cos τ ^ 2 * lam₁ := mul_nonneg (sq_nonneg _) hlam₁
        linarith
      unfold complexRzfMseFormula
      have hdiff :
          (Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
            (singleInterfDenom σ₁Sq σnSq τ lam₂) ^ 2 -
            2 * σnSq * δ₁ * Real.tan τ / singleInterfDenom σ₁Sq σnSq τ lam₂ +
            σnSq * (Real.tan τ ^ 2 + 1)) -
          (Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
            (singleInterfDenom σ₁Sq σnSq τ lam₁) ^ 2 -
            2 * σnSq * δ₁ * Real.tan τ / singleInterfDenom σ₁Sq σnSq τ lam₁ +
            σnSq * (Real.tan τ ^ 2 + 1)) =
          (singleInterfDenom σ₁Sq σnSq τ lam₂ - singleInterfDenom σ₁Sq σnSq τ lam₁) *
            (2 * σnSq * δ₁ * Real.tan τ *
              (singleInterfDenom σ₁Sq σnSq τ lam₁ * singleInterfDenom σ₁Sq σnSq τ lam₂) -
              Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
                (singleInterfDenom σ₁Sq σnSq τ lam₁ + singleInterfDenom σ₁Sq σnSq τ lam₂)) /
            ((singleInterfDenom σ₁Sq σnSq τ lam₁) ^ 2 *
              (singleInterfDenom σ₁Sq σnSq τ lam₂) ^ 2) := by
        field_simp [hg₁.ne', hg₂.ne']
        ring
      have hnum_pos : 0 < 2 * σnSq * δ₁ * Real.tan τ *
          (singleInterfDenom σ₁Sq σnSq τ lam₁ * singleInterfDenom σ₁Sq σnSq τ lam₂) -
          Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
            (singleInterfDenom σ₁Sq σnSq τ lam₁ + singleInterfDenom σ₁Sq σnSq τ lam₂) := by
        have h2g : (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
            (singleInterfDenom σ₁Sq σnSq τ lam₁ + singleInterfDenom σ₁Sq σnSq τ lam₂) <
            2 * singleInterfDenom σ₁Sq σnSq τ lam₁ * singleInterfDenom σ₁Sq σnSq τ lam₂ := by
          nlinarith
        have hstep_a : Complex.normSq δ₂ * ((σ₁Sq * Real.cos τ ^ 2 + σnSq) *
            (singleInterfDenom σ₁Sq σnSq τ lam₁ + singleInterfDenom σ₁Sq σnSq τ lam₂)) ≤
            (δ₁ * σnSq * Real.tan τ) * ((σ₁Sq * Real.cos τ ^ 2 + σnSq) *
              (singleInterfDenom σ₁Sq σnSq τ lam₁ + singleInterfDenom σ₁Sq σnSq τ lam₂)) :=
          mul_le_mul_of_nonneg_right hprod_ge (mul_nonneg hden0.le (by linarith))
        have hstep_b : (δ₁ * σnSq * Real.tan τ) * ((σ₁Sq * Real.cos τ ^ 2 + σnSq) *
            (singleInterfDenom σ₁Sq σnSq τ lam₁ + singleInterfDenom σ₁Sq σnSq τ lam₂)) <
            (δ₁ * σnSq * Real.tan τ) * (2 * singleInterfDenom σ₁Sq σnSq τ lam₁ *
              singleInterfDenom σ₁Sq σnSq τ lam₂) :=
          mul_lt_mul_of_pos_left h2g (mul_pos (mul_pos hδ₁_pos hσn) htan_pos)
        linarith
      have hpos_diff : 0 < (singleInterfDenom σ₁Sq σnSq τ lam₂ -
          singleInterfDenom σ₁Sq σnSq τ lam₁) *
          (2 * σnSq * δ₁ * Real.tan τ *
            (singleInterfDenom σ₁Sq σnSq τ lam₁ * singleInterfDenom σ₁Sq σnSq τ lam₂) -
            Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
              (singleInterfDenom σ₁Sq σnSq τ lam₁ + singleInterfDenom σ₁Sq σnSq τ lam₂)) /
          ((singleInterfDenom σ₁Sq σnSq τ lam₁) ^ 2 *
            (singleInterfDenom σ₁Sq σnSq τ lam₂) ^ 2) :=
        div_pos (mul_pos (by linarith) hnum_pos)
          (mul_pos (sq_pos_of_pos hg₁) (sq_pos_of_pos hg₂))
      rw [hδ₁_eq, hδ₂_eq]
      linarith
    have hnot : ¬ (complexGamma σnSq τ c₁Abs ϕc ϕz ∈ Set.Ioo 0 1) := fun h => not_lt_of_ge hγge1 h.2
    have hlam0 : complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz = 0 := by
      simp [complexOptimalLambda, hnot]
    refine ⟨hmono, hlam0, fun lam hlam => ?_⟩
    rcases eq_or_lt_of_le hlam with rfl | hlt
    · exact le_rfl
    · exact (hmono le_rfl hlam hlt).le
  · intro hδ₂ne hγIoo
    have hnsq_pos : 0 < Complex.normSq δ₂ := Complex.normSq_pos.mpr hδ₂ne
    have hγpos : 0 < γ := hγIoo.1
    have hγlt1 : γ < 1 := hγIoo.2
    have hlam_pos : 0 < complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz := by
      simp only [complexOptimalLambda,
        show complexGamma σnSq τ c₁Abs ϕc ϕz ∈ Set.Ioo 0 1 from hγIoo, ↓reduceIte]
      exact mul_pos (div_pos hden0 (sq_pos_of_pos hcos)) (div_pos (by linarith) hγpos)
    have hg_opt : singleInterfDenom σ₁Sq σnSq τ (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) =
        (σ₁Sq * Real.cos τ ^ 2 + σnSq) / γ := by
      simp only [complexOptimalLambda,
        show complexGamma σnSq τ c₁Abs ϕc ϕz ∈ Set.Ioo 0 1 from hγIoo,
        ↓reduceIte, singleInterfDenom_def]
      rw [hγ_eq]
      field_simp [hcos.ne', hγpos.ne']
      ring
    have hdiff_id : ∀ lam : ℝ, 0 ≤ lam →
        complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam -
          complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
            (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) =
          Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
            (1 / singleInterfDenom σ₁Sq σnSq τ lam -
              1 / singleInterfDenom σ₁Sq σnSq τ
                (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz)) ^ 2 := by
      intro lam hlam
      have hg_pos : 0 < singleInterfDenom σ₁Sq σnSq τ lam :=
        singleInterfDenom_pos hσ₁.le hσn hlam
      have hg_opt_pos : 0 < singleInterfDenom σ₁Sq σnSq τ
          (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) :=
        singleInterfDenom_pos hσ₁.le hσn hlam_pos.le
      unfold complexRzfMseFormula
      rw [hg_opt]
      dsimp [γ, complexGamma]
      rw [hδ₁_eq, hδ₂_eq]
      have hnsq_ne : Complex.normSq δ₂ ≠ 0 := hnsq_pos.ne'
      field_simp [hg_pos.ne', hg_opt_pos.ne', hden0.ne', hγpos.ne', hnsq_ne]
      ring
    refine ⟨hlam_pos, fun lam hlam => ?_, fun lam hlam hne => ?_⟩
    · change complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) ≤
        complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam
      have hnonneg : 0 ≤ Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
          (1 / singleInterfDenom σ₁Sq σnSq τ lam -
            1 / singleInterfDenom σ₁Sq σnSq τ
              (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz)) ^ 2 :=
        mul_nonneg (mul_nonneg hnsq_pos.le hden0.le) (sq_nonneg _)
      linarith [hdiff_id lam hlam]
    · have hg_pos : 0 < singleInterfDenom σ₁Sq σnSq τ lam :=
        singleInterfDenom_pos hσ₁.le hσn hlam
      have hg_opt_pos : 0 < singleInterfDenom σ₁Sq σnSq τ
          (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) :=
        singleInterfDenom_pos hσ₁.le hσn hlam_pos.le
      have hg_ne : singleInterfDenom σ₁Sq σnSq τ lam ≠
          singleInterfDenom σ₁Sq σnSq τ (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) :=
        (singleInterfDenom_strictMono hcos.ne').injective.ne hne
      have hsq_pos : 0 < (1 / singleInterfDenom σ₁Sq σnSq τ lam -
          1 / singleInterfDenom σ₁Sq σnSq τ
            (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz)) ^ 2 := by
        refine sq_pos_of_ne_zero fun h0 => hg_ne ?_
        have h1 : 1 / singleInterfDenom σ₁Sq σnSq τ lam =
            1 / singleInterfDenom σ₁Sq σnSq τ (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) :=
          sub_eq_zero.mp h0
        field_simp [hg_pos.ne', hg_opt_pos.ne'] at h1
        exact h1.symm
      have hpos : 0 < Complex.normSq δ₂ * (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
          (1 / singleInterfDenom σ₁Sq σnSq τ lam -
            1 / singleInterfDenom σ₁Sq σnSq τ
              (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz)) ^ 2 :=
        mul_pos (mul_pos hnsq_pos hden0) hsq_pos
      linarith [hdiff_id lam hlam]

/-- Theorem 3 (`theorem:rzf_complex_Nd`): for any `N`-sensor complex single-interference model `m`
with `⟪m.h₀, m.hI 0⟫_ℂ = sin τ * exp(i φ_z)`, `τ ∈ [0, π / 2)`, and
`m.c 0 = |c₁| * exp(i φ_c)`, the MSE of `rzfBeamformerOfLambda` equals `complexRzfMseFormula`
for all `lam ≥ 0`. -/
theorem beamformerMSE_rzf_complex_eq {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    (m : CorrelatedSignalModel ℂ Ω N 1) {σ₁Sq τ ϕz c₁Abs ϕc : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2)) (_hc₁Abs : 0 ≤ c₁Abs)
    (hC : m.C_I = Matrix.of ![![(σ₁Sq : ℂ)]])
    (hz : ⟪m.h₀, m.hI 0⟫_ℂ = (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ)))
    (hc : m.c 0 = (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ)))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    beamformerMSE m.σnSq m.hI m.C_I
      (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) lam) =
      complexRzfMseFormula σ₁Sq m.σnSq τ c₁Abs ϕc ϕz lam := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ
  have hexp_z : ‖Complex.exp (Complex.I * (ϕz : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ϕz
  have hexp_c : ‖Complex.exp (Complex.I * (ϕc : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ϕc
  let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
  have hz_norm : ‖z‖ = |Real.sin τ| := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_z, mul_one]
  have hz_lt : ‖z‖ < 1 := by
    rw [hz_norm]; exact abs_sin_lt_one_of_mem_Ico_pi_half hτ
  have hsqrt : Real.sqrt (1 - ‖z‖ ^ 2) = Real.cos τ := by
    rw [hz_norm, sq_abs]
    have h1 : 1 - Real.sin τ ^ 2 = Real.cos τ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq τ]
    rw [h1, Real.sqrt_sq hcos.le]
  let h₀' := canonicalTwoDir₀ ℂ
  let h₁' : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ), z]
  have hdir1 : h₁' = canonicalTwoDir₁Complex τ ϕz := by
    ext i
    fin_cases i <;>
      simp only [h₁', canonicalTwoDir₁Complex_def, PiLp.toLp_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hsqrt, z]
  have hc₁_norm : ‖m.c 0‖ ^ 2 = c₁Abs ^ 2 := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_c, mul_one, sq_abs]
  have hσ₁_nonneg : 0 ≤ σ₁Sq := by
    have hpsd := m.C_I_posSemidef
    rw [hC, Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have h0 := hpsd.2 ![1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Pi.star_apply, star_one, one_mul, mul_one, Complex.nonneg_iff,
      Complex.ofReal_re] at h0
    exact h0.1
  have hc₁_bound : c₁Abs ^ 2 ≤ m.σ₀Sq * σ₁Sq := by
    have hS := sourceCovMatrix_posSemidef m
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hS
    have hq := hS.2 (Fin.cases (-star (m.c 0)) (fun _ => (m.σ₀Sq : ℂ)))
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.cases_zero, Fin.cases_succ,
      sourceCovMatrix_zero_zero, sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero,
      sourceCovMatrix_succ_succ, hC, Matrix.of_apply, Matrix.cons_val_zero, Pi.star_apply] at hq
    have hcc : star (m.c 0) * m.c 0 = ((‖m.c 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow]
    have hid :
        star (-star (m.c 0)) * ((m.σ₀Sq : ℂ) * (-star (m.c 0)) + star (m.c 0) * (m.σ₀Sq : ℂ)) +
          star (m.σ₀Sq : ℂ) * (m.c 0 * (-star (m.c 0)) + (σ₁Sq : ℂ) * (m.σ₀Sq : ℂ)) =
        ((m.σ₀Sq * (m.σ₀Sq * σ₁Sq - ‖m.c 0‖ ^ 2) : ℝ) : ℂ) := by
      simp only [← starRingEnd_apply, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul]
      calc
        -m.c 0 * ((m.σ₀Sq : ℂ) * -(starRingEnd ℂ) (m.c 0) +
              (starRingEnd ℂ) (m.c 0) * (m.σ₀Sq : ℂ)) +
            (m.σ₀Sq : ℂ) * (m.c 0 * -(starRingEnd ℂ) (m.c 0) + (σ₁Sq : ℂ) * (m.σ₀Sq : ℂ))
          = (m.σ₀Sq : ℂ) *
              ((m.σ₀Sq : ℂ) * (σ₁Sq : ℂ) - (starRingEnd ℂ) (m.c 0) * m.c 0) := by ring
        _ = (m.σ₀Sq : ℂ) * ((m.σ₀Sq : ℂ) * (σ₁Sq : ℂ) - ((‖m.c 0‖ ^ 2 : ℝ) : ℂ)) := by
            rw [starRingEnd_apply, hcc]
    have hq' : 0 ≤ ((m.σ₀Sq * (m.σ₀Sq * σ₁Sq - ‖m.c 0‖ ^ 2) : ℝ) : ℂ) := by
      convert hq using 1
      exact hid.symm
    rw [Complex.nonneg_iff, Complex.ofReal_re] at hq'
    have hsub : 0 ≤ m.σ₀Sq * σ₁Sq - ‖m.c 0‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hq'.1 m.σ₀Sq_pos
    rw [hc₁_norm] at hsub
    linarith
  let R₂ := twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.C_I h₀' h₁'
  have hR₂_pos : R₂.PosDef := by
    have hR₂_eq' : R₂ = twoDimSignalCovMatrix m.σ₀Sq m.σnSq
        ((c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ)))
        (Matrix.of ![![(σ₁Sq : ℂ)]]) (canonicalTwoDir₀ ℂ) (canonicalTwoDir₁Complex τ ϕz) := by
      simp only [R₂, hc, hC, h₀', hdir1]
    rw [hR₂_eq']
    exact twoDimComplexCovMatrix_posDef m.σ₀Sq_pos hσ₁_nonneg m.σnSq_pos hc₁_bound
  have hw_iso := rzfBeamformerOfLambda_eq_twoDimIso m hz hz_lt hlam hR₂_pos rfl
  rw [hw_iso, beamformerMSE_twoDimIso_eq m hz hz_lt]
  change beamformerMSE m.σnSq (fun _ : Fin 1 => h₁') m.C_I
      (rzfBeamformerOfLambda R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁')) lam) = _
  have hw2 : rzfBeamformerOfLambda R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁')) lam =
      complexTwoDimRzf σ₁Sq m.σnSq τ ϕz c₁Abs ϕc lam := by
    have h := complexTwoDimRzf_eq_rzfBeamformerOfLambda (ϕz := ϕz) (ϕc := ϕc)
      hτ m.σ₀Sq_pos hσ₁_nonneg m.σnSq_pos hc₁_bound hlam
    simp only [R₂, hc, hC, h₀', hdir1] at h ⊢
    exact h
  rw [hw2, hdir1, hC]
  exact beamformerMSE_complexTwoDimRzf_eq hcos.ne'
    (singleInterfDenom_pos hσ₁_nonneg m.σnSq_pos hlam).ne'

/-- Theorem 5 (`theorem:complex_mse`): achieved MSE of RZF in the complex single-interference case
across `δ₂ = 0`, `γ ≤ 0`, `γ ∈ (0, 1)`, and `γ ≥ 1` (eq. (31)). -/
theorem achieved_mse_complex_eq {σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    let δ₁ := complexDeltaOne σnSq τ c₁Abs ϕc ϕz
    let δ₂ := complexDeltaTwo σnSq τ c₁Abs ϕc ϕz
    let γ := complexGamma σnSq τ c₁Abs ϕc ϕz
    (δ₂ = 0 → ∀ lam ≥ 0,
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam = singleInterfZfMse σnSq τ ∧
      singleInterfZfMse σnSq τ = singleInterfMvdrMse σ₁Sq σnSq τ (c₁Abs ^ 2)) ∧
    (δ₂ ≠ 0 → γ ∈ Set.Ioo 0 1 →
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) =
        singleInterfMmseDrMse σ₁Sq σnSq τ +
          (1 - δ₁ ^ 2 / Complex.normSq δ₂) *
            (σnSq ^ 2 * Real.tan τ ^ 2 / (σ₁Sq * Real.cos τ ^ 2 + σnSq))) ∧
    (δ₂ ≠ 0 → 1 ≤ γ →
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) =
        singleInterfMvdrMse σ₁Sq σnSq τ (c₁Abs ^ 2)) := by
  intro δ₁ δ₂ γ
  have hδ₁_eq : complexDeltaOne σnSq τ c₁Abs ϕc ϕz = δ₁ := rfl
  have hδ₂_eq : complexDeltaTwo σnSq τ c₁Abs ϕc ϕz = δ₂ := rfl
  have hγ_eq : complexGamma σnSq τ c₁Abs ϕc ϕz = γ := rfl
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  obtain ⟨hcase1, _, hcase2b, _⟩ :=
    complexRzfMseFormula_isMinOn (σ₁Sq := σ₁Sq) hτ hσ₁ hσn
  refine ⟨?_, ?_, ?_⟩
  · intro hδ₂0 lam _
    refine ⟨hcase1 hδ₂0 lam, ?_⟩
    rw [← hcase1 hδ₂0 0, complexRzfMseFormula_zero hcos.ne' hden0.ne']
  · intro hδ₂ne hγIoo
    have hnsq_pos : 0 < Complex.normSq δ₂ := Complex.normSq_pos.mpr hδ₂ne
    have hγpos : 0 < γ := hγIoo.1
    have hg_opt : singleInterfDenom σ₁Sq σnSq τ
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) =
        (σ₁Sq * Real.cos τ ^ 2 + σnSq) / γ := by
      simp only [complexOptimalLambda,
        show complexGamma σnSq τ c₁Abs ϕc ϕz ∈ Set.Ioo 0 1 from hγIoo,
        ↓reduceIte, singleInterfDenom_def]
      rw [hγ_eq]
      field_simp [hcos.ne', hγpos.ne']
      ring
    unfold complexRzfMseFormula
    rw [singleInterfMmseDrMse_def, hg_opt]
    dsimp [γ, complexGamma]
    rw [hδ₁_eq, hδ₂_eq, Real.tan_eq_sin_div_cos]
    have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
    have hnsq_ne : Complex.normSq δ₂ ≠ 0 := hnsq_pos.ne'
    field_simp [hcos.ne', hden0.ne', hnsq_ne, hγpos.ne']
    linear_combination (Complex.normSq δ₂ * σ₁Sq * Real.cos τ ^ 2) * hsc
  · intro hδ₂ne hγge1
    rw [(hcase2b hδ₂ne hγge1).2.1, complexRzfMseFormula_zero hcos.ne' hden0.ne']


end ComplexMainTheorems

end Papers.arxiv_2109_05342
