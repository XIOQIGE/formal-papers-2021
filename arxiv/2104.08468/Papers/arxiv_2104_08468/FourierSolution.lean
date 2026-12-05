module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.BasicEstimates
public import «Papers».arxiv_2104_08468.CharacteristicRoots
public import «Papers».arxiv_2104_08468.LogSobolevSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact Fourier Solution, Pointwise Energy Identity, and Global Energy Inequality

Exact Fourier-space fundamental multipliers `solMult0` and `solMult1`, ODE verification for
`\eqref{Eq5}`/`\eqref{Probl-Fourier}`, low-, middle-, and high-frequency solution representations,
pointwise energy identity `\eqref{Eq8}`, uniform multiplier bounds, spatial-domain solution
`plateSolution`, and the global energy inequality `\eqref{energy}` (`arXiv:2104.08468`).

## Main declarations

- **Fundamental multipliers & ODE**: `solMult0`, `solMult1`, `solMult0Deriv`, `solMult1Deriv`,
  `fourierSol`, `fourierSolDeriv`, `fourierSolDeriv2`, `hasDerivAt_fourierSol`,
  `hasDerivAt_fourierSolDeriv`, `fourierSol_ode`, `fourierSol_eq_lowFreq`,
  `fourierSol_eq_midFreq`, `fourierSol_eq_critFreq`, `fourierSol_eq_highFreq`.
- **Pointwise energy & uniform bounds**: `hasDerivAt_norm_sq_complex`, `pointwiseEnergy`,
  `hasDerivAt_pointwiseEnergy`, `pointwiseEnergy_antitone`, `abs_solMult0_le`, `abs_solMult1_le`,
  `abs_solMult1Deriv_le`, `sqrt_logWeight_mul_abs_solMult1_le`,
  `abs_solMult0Deriv_le_sqrt_logWeight`.
- **Spatial solution & global energy**: `solOp0`, `solOp1`, `plateSolution`,
  `coeFn_paperFourierLp_plateSolution`, `memY_plateSolution`, `plateSolutionDeriv`,
  `coeFn_paperFourierLp_plateSolutionDeriv`, `plateSolutionY1`, `plateEnergy`,
  `plateEnergy_antitone`, `plateEnergy_le_initial`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Energy inequality `\eqref{energy}` (Section 1, lines 120–127): `plateEnergy`,
    `plateEnergy_le_initial`.
  - Fourier-space Cauchy problem `\eqref{Eq5}`/`\eqref{Probl-Fourier}` and pointwise energy
    identity `\eqref{Eq8}` (Section 3, lines 654–669): `fourierSol`, `fourierSol_ode`,
    `pointwiseEnergy`, `hasDerivAt_pointwiseEnergy`.
  - Low-, middle-, and high-frequency solution representations `\eqref{solutionlowfrequency}`,
    line 1118, `\eqref{solutioninhighfrequency}` (Section 4, lines 953–955, 1118, 1176–1178):
    `fourierSol_eq_lowFreq`, `fourierSol_eq_midFreq`, `fourierSol_eq_highFreq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2104_08468

/-! ### Exact Fourier-space fundamental multipliers and pointwise ODE -/

/-- Fundamental multiplier $M_1(t, \xi)$ solving
$(1+w) M_1'' + M_1' + w(1+w) M_1 = 0$, $M_1(0,\xi) = 0$, $M_1'(0,\xi) = 1$. -/
def solMult1 {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ < freqDelta then
    Real.exp (-charA ξ * t) * (Real.sinh (charC ξ * t) / charC ξ)
  else if ‖ξ‖ = freqDelta then
    t * Real.exp (-charA ξ * t)
  else
    Real.exp (-charA ξ * t) * (Real.sin (charB ξ * t) / charB ξ)

/-- Time derivative $M_1'(t, \xi)$ of `solMult1`. -/
def solMult1Deriv {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ < freqDelta then
    Real.exp (-charA ξ * t) * (Real.cosh (charC ξ * t) -
      charA ξ * (Real.sinh (charC ξ * t) / charC ξ))
  else if ‖ξ‖ = freqDelta then
    (1 - charA ξ * t) * Real.exp (-charA ξ * t)
  else
    Real.exp (-charA ξ * t) * (Real.cos (charB ξ * t) -
      charA ξ * (Real.sin (charB ξ * t) / charB ξ))

/-- Fundamental multiplier $M_0(t, \xi) = M_1'(t, \xi) + 2 a(\xi) M_1(t, \xi)$ solving
$(1+w) M_0'' + M_0' + w(1+w) M_0 = 0$, $M_0(0,\xi) = 1$, $M_0'(0,\xi) = 0$. -/
def solMult0 {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  solMult1Deriv t ξ + 2 * charA ξ * solMult1 t ξ

/-- Time derivative $M_0'(t, \xi) = -\log(1+|\xi|^2) M_1(t, \xi)$ of `solMult0`. -/
def solMult0Deriv {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -logWeight ξ * solMult1 t ξ

@[simp, grind =]
theorem solMult1_zero {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : solMult1 0 ξ = 0 := by
  unfold solMult1; split_ifs <;> simp

@[simp, grind =]
theorem solMult1Deriv_zero {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : solMult1Deriv 0 ξ = 1 := by
  unfold solMult1Deriv; split_ifs <;> simp

@[simp, grind =]
theorem solMult0_zero {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : solMult0 0 ξ = 1 := by
  simp [solMult0]

@[simp, grind =]
theorem solMult0Deriv_zero {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : solMult0Deriv 0 ξ = 0 := by
  simp [solMult0Deriv]

/-- Explicit formula for `solMult0` on `‖ξ‖ < freqDelta`. -/
theorem solMult0_of_lt_freqDelta {n : ℕ} {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ < freqDelta) :
    solMult0 t ξ = Real.exp (-charA ξ * t) *
      (Real.cosh (charC ξ * t) + charA ξ * (Real.sinh (charC ξ * t) / charC ξ)) := by
  unfold solMult0 solMult1Deriv solMult1
  simp only [hξ, ↓reduceIte]
  ring

/-- Explicit formula for `solMult1` on `‖ξ‖ < freqDelta`. -/
theorem solMult1_of_lt_freqDelta {n : ℕ} {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ < freqDelta) :
    solMult1 t ξ = Real.exp (-charA ξ * t) * (Real.sinh (charC ξ * t) / charC ξ) := by
  unfold solMult1; simp only [hξ, ↓reduceIte]

/-- Explicit formula for `solMult0` on `‖ξ‖ = freqDelta`. -/
theorem solMult0_of_eq_freqDelta {n : ℕ} {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ = freqDelta) :
    solMult0 t ξ = (1 + charA ξ * t) * Real.exp (-charA ξ * t) := by
  unfold solMult0 solMult1Deriv solMult1
  simp only [hξ, lt_irrefl, ↓reduceIte]
  ring

/-- Explicit formula for `solMult1` on `‖ξ‖ = freqDelta`. -/
theorem solMult1_of_eq_freqDelta {n : ℕ} {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ = freqDelta) :
    solMult1 t ξ = t * Real.exp (-charA ξ * t) := by
  unfold solMult1; simp only [hξ, lt_irrefl, ↓reduceIte]

/-- Explicit formula for `solMult0` on `freqDelta < ‖ξ‖`. -/
theorem solMult0_of_freqDelta_lt {n : ℕ} {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta < ‖ξ‖) :
    solMult0 t ξ = Real.exp (-charA ξ * t) *
      (Real.cos (charB ξ * t) + charA ξ * (Real.sin (charB ξ * t) / charB ξ)) := by
  unfold solMult0 solMult1Deriv solMult1
  have h1 : ¬ ‖ξ‖ < freqDelta := not_lt.2 hξ.le
  have h2 : ‖ξ‖ ≠ freqDelta := hξ.ne'
  simp only [h1, h2, ↓reduceIte]
  ring

/-- Explicit formula for `solMult1` on `freqDelta < ‖ξ‖`. -/
theorem solMult1_of_freqDelta_lt {n : ℕ} {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta < ‖ξ‖) :
    solMult1 t ξ = Real.exp (-charA ξ * t) * (Real.sin (charB ξ * t) / charB ξ) := by
  unfold solMult1
  have h1 : ¬ ‖ξ‖ < freqDelta := not_lt.2 hξ.le
  have h2 : ‖ξ‖ ≠ freqDelta := hξ.ne'
  simp only [h1, h2, ↓reduceIte]

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact h1.exp

private theorem hasDerivAt_sinh_div (c t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.sinh (c * s) / c) (Real.cosh (c * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sinh (c * s) / c) (Real.cosh (c * t) * c / c) t :=
    h1.sinh.div_const c
  rwa [mul_div_cancel_right₀ _ hc] at h2

private theorem hasDerivAt_sin_div (c t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s) / c) (Real.cos (c * t) * c / c) t :=
    h1.sin.div_const c
  rwa [mul_div_cancel_right₀ _ hc] at h2

/-- Time derivative of `solMult1`. -/
theorem hasDerivAt_solMult1 {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ solMult1 s ξ) (solMult1Deriv t ξ) t := by
  by_cases hlt : ‖ξ‖ < freqDelta
  · have hfn : (fun s ↦ solMult1 s ξ) = fun s ↦
        Real.exp (-charA ξ * s) * (Real.sinh (charC ξ * s) / charC ξ) := by
      ext s; exact solMult1_of_lt_freqDelta hlt
    rw [hfn]
    unfold solMult1Deriv
    simp only [hlt, ↓reduceIte]
    have hC : charC ξ ≠ 0 := (charC_pos_of_lt_freqDelta hlt).ne'
    have hd := (hasDerivAt_exp_mul (-charA ξ) t).mul (hasDerivAt_sinh_div (charC ξ) t hC)
    convert hd using 1
    ring
  · by_cases heq : ‖ξ‖ = freqDelta
    · have hfn : (fun s ↦ solMult1 s ξ) = fun s ↦ s * Real.exp (-charA ξ * s) := by
        ext s; exact solMult1_of_eq_freqDelta heq
      rw [hfn]
      unfold solMult1Deriv
      simp only [heq, lt_irrefl, ↓reduceIte]
      have hd : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-charA ξ * s))
          (1 * Real.exp (-charA ξ * t) + t * (Real.exp (-charA ξ * t) * -charA ξ)) t :=
        (hasDerivAt_id t).mul (hasDerivAt_exp_mul (-charA ξ) t)
      convert hd using 1
      ring
    · have hgt : freqDelta < ‖ξ‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      have hfn : (fun s ↦ solMult1 s ξ) = fun s ↦
          Real.exp (-charA ξ * s) * (Real.sin (charB ξ * s) / charB ξ) := by
        ext s; exact solMult1_of_freqDelta_lt hgt
      rw [hfn]
      unfold solMult1Deriv
      simp only [hlt, heq, ↓reduceIte]
      have hB : charB ξ ≠ 0 := (charB_pos_of_freqDelta_lt hgt).ne'
      have hd := (hasDerivAt_exp_mul (-charA ξ) t).mul (hasDerivAt_sin_div (charB ξ) t hB)
      convert hd using 1
      ring

/-- Second time derivative of `solMult1`: `M₁'' = -2 a M₁' - w M₁`. -/
theorem hasDerivAt_solMult1Deriv {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ solMult1Deriv s ξ)
      (-2 * charA ξ * solMult1Deriv t ξ - logWeight ξ * solMult1 t ξ) t := by
  by_cases hlt : ‖ξ‖ < freqDelta
  · have hfn : (fun s ↦ solMult1Deriv s ξ) = fun s ↦ Real.exp (-charA ξ * s) *
        (Real.cosh (charC ξ * s) - charA ξ * (Real.sinh (charC ξ * s) / charC ξ)) := by
      ext s; unfold solMult1Deriv; simp only [hlt, ↓reduceIte]
    rw [hfn]
    have hC : charC ξ ≠ 0 := (charC_pos_of_lt_freqDelta hlt).ne'
    have hdc : HasDerivAt (fun s : ℝ ↦ Real.cosh (charC ξ * s))
        (Real.sinh (charC ξ * t) * charC ξ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ charC ξ * s) (charC ξ) t := by
        simpa using (hasDerivAt_id t).const_mul (charC ξ)
      exact h1.cosh
    have hds : HasDerivAt (fun s : ℝ ↦ charA ξ * (Real.sinh (charC ξ * s) / charC ξ))
        (charA ξ * Real.cosh (charC ξ * t)) t :=
      (hasDerivAt_sinh_div (charC ξ) t hC).const_mul (charA ξ)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-charA ξ * s) *
          (Real.cosh (charC ξ * s) - charA ξ * (Real.sinh (charC ξ * s) / charC ξ)))
        ((Real.exp (-charA ξ * t) * -charA ξ) *
            (Real.cosh (charC ξ * t) - charA ξ * (Real.sinh (charC ξ * t) / charC ξ)) +
          Real.exp (-charA ξ * t) *
            (Real.sinh (charC ξ * t) * charC ξ - charA ξ * Real.cosh (charC ξ * t))) t :=
      (hasDerivAt_exp_mul (-charA ξ) t).mul (hdc.sub hds)
    convert hd using 1
    rw [solMult1_of_lt_freqDelta hlt]
    unfold solMult1Deriv; simp only [hlt, ↓reduceIte]
    rw [← charA_sq_sub_charC_sq hlt.le]
    field_simp [hC]; ring
  · by_cases heq : ‖ξ‖ = freqDelta
    · have hfn : (fun s ↦ solMult1Deriv s ξ) = fun s ↦
          (1 - charA ξ * s) * Real.exp (-charA ξ * s) := by
        ext s; unfold solMult1Deriv; simp only [heq, lt_irrefl, ↓reduceIte]
      rw [hfn]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - charA ξ * s) (0 - charA ξ) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (by simpa using (hasDerivAt_id t).const_mul (charA ξ))
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - charA ξ * s) * Real.exp (-charA ξ * s))
          ((0 - charA ξ) * Real.exp (-charA ξ * t) +
            (1 - charA ξ * t) * (Real.exp (-charA ξ * t) * -charA ξ)) t :=
        hd1.mul (hasDerivAt_exp_mul (-charA ξ) t)
      convert hd using 1
      rw [solMult1_of_eq_freqDelta heq]
      unfold solMult1Deriv; simp only [heq, lt_irrefl, ↓reduceIte]
      rw [← charA_sq_eq_logWeight_of_eq_freqDelta heq]
      ring
    · have hgt : freqDelta < ‖ξ‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      have hfn : (fun s ↦ solMult1Deriv s ξ) = fun s ↦ Real.exp (-charA ξ * s) *
          (Real.cos (charB ξ * s) - charA ξ * (Real.sin (charB ξ * s) / charB ξ)) := by
        ext s; unfold solMult1Deriv; simp only [hlt, heq, ↓reduceIte]
      rw [hfn]
      have hB : charB ξ ≠ 0 := (charB_pos_of_freqDelta_lt hgt).ne'
      have hdc : HasDerivAt (fun s : ℝ ↦ Real.cos (charB ξ * s))
          (-Real.sin (charB ξ * t) * charB ξ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ charB ξ * s) (charB ξ) t := by
          simpa using (hasDerivAt_id t).const_mul (charB ξ)
        exact h1.cos
      have hds : HasDerivAt (fun s : ℝ ↦ charA ξ * (Real.sin (charB ξ * s) / charB ξ))
          (charA ξ * Real.cos (charB ξ * t)) t :=
        (hasDerivAt_sin_div (charB ξ) t hB).const_mul (charA ξ)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-charA ξ * s) *
            (Real.cos (charB ξ * s) - charA ξ * (Real.sin (charB ξ * s) / charB ξ)))
          ((Real.exp (-charA ξ * t) * -charA ξ) *
              (Real.cos (charB ξ * t) - charA ξ * (Real.sin (charB ξ * t) / charB ξ)) +
            Real.exp (-charA ξ * t) *
              (-Real.sin (charB ξ * t) * charB ξ - charA ξ * Real.cos (charB ξ * t))) t :=
        (hasDerivAt_exp_mul (-charA ξ) t).mul (hdc.sub hds)
      convert hd using 1
      rw [solMult1_of_freqDelta_lt hgt]
      unfold solMult1Deriv; simp only [hlt, heq, ↓reduceIte]
      rw [← charA_sq_add_charB_sq hgt.le]
      field_simp [hB]; ring

/-- Time derivative of `solMult0`: `M₀' = -log(1+|ξ|²) M₁`. -/
theorem hasDerivAt_solMult0 {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ solMult0 s ξ) (solMult0Deriv t ξ) t := by
  have hd : HasDerivAt (fun s ↦ solMult0 s ξ)
      ((-2 * charA ξ * solMult1Deriv t ξ - logWeight ξ * solMult1 t ξ) +
        2 * charA ξ * solMult1Deriv t ξ) t :=
    (hasDerivAt_solMult1Deriv t ξ).add ((hasDerivAt_solMult1 t ξ).const_mul (2 * charA ξ))
  convert hd using 1
  unfold solMult0Deriv
  ring

/-- Second time derivative of `solMult0`: `M₀'' = -2 a M₀' - w M₀`. -/
theorem hasDerivAt_solMult0Deriv {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ solMult0Deriv s ξ)
      (-2 * charA ξ * solMult0Deriv t ξ - logWeight ξ * solMult0 t ξ) t := by
  have hd : HasDerivAt (fun s ↦ solMult0Deriv s ξ) (-logWeight ξ * solMult1Deriv t ξ) t :=
    (hasDerivAt_solMult1 t ξ).const_mul (-logWeight ξ)
  convert hd using 1
  unfold solMult0 solMult0Deriv
  ring

/-- Pointwise Fourier-space solution $\hat{u}(t,\xi) = M_0(t,\xi) \hat{u}_0 + M_1(t,\xi) \hat{u}_1$
of `\eqref{Eq5}` / `\eqref{Probl-Fourier}`. -/
def fourierSol {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (solMult0 t ξ : ℂ) * u₀hat + (solMult1 t ξ : ℂ) * u₁hat

/-- Time derivative $\hat{u}_t(t,\xi) = M_0'(t,\xi) \hat{u}_0 + M_1'(t,\xi) \hat{u}_1$
of `fourierSol`. -/
def fourierSolDeriv {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (solMult0Deriv t ξ : ℂ) * u₀hat + (solMult1Deriv t ξ : ℂ) * u₁hat

/-- Second time derivative $\hat{u}_{tt}(t,\xi)$ of `fourierSol`. -/
def fourierSolDeriv2 {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (-2 * (charA ξ : ℂ)) * fourierSolDeriv u₀hat u₁hat t ξ -
    (logWeight ξ : ℂ) * fourierSol u₀hat u₁hat t ξ

@[simp, grind =]
theorem fourierSol_zero {n : ℕ} (u₀hat u₁hat : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSol u₀hat u₁hat 0 ξ = u₀hat := by
  simp [fourierSol]

@[simp, grind =]
theorem fourierSolDeriv_zero {n : ℕ} (u₀hat u₁hat : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSolDeriv u₀hat u₁hat 0 ξ = u₁hat := by
  simp [fourierSolDeriv]

/-- First time derivative of `fourierSol`. -/
theorem hasDerivAt_fourierSol {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ fourierSol u₀hat u₁hat s ξ) (fourierSolDeriv u₀hat u₁hat t ξ) t :=
  (((hasDerivAt_solMult0 t ξ).ofReal_comp).mul_const u₀hat).add
    (((hasDerivAt_solMult1 t ξ).ofReal_comp).mul_const u₁hat)

/-- Second time derivative of `fourierSol`. -/
theorem hasDerivAt_fourierSolDeriv {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ fourierSolDeriv u₀hat u₁hat s ξ)
      (fourierSolDeriv2 u₀hat u₁hat t ξ) t := by
  have hd : HasDerivAt (fun s ↦ fourierSolDeriv u₀hat u₁hat s ξ)
      (((-2 * charA ξ * solMult0Deriv t ξ - logWeight ξ * solMult0 t ξ : ℝ) : ℂ) * u₀hat +
        ((-2 * charA ξ * solMult1Deriv t ξ - logWeight ξ * solMult1 t ξ : ℝ) : ℂ) * u₁hat) t :=
    (((hasDerivAt_solMult0Deriv t ξ).ofReal_comp).mul_const u₀hat).add
      (((hasDerivAt_solMult1Deriv t ξ).ofReal_comp).mul_const u₁hat)
  convert hd using 1
  unfold fourierSolDeriv2 fourierSolDeriv fourierSol
  push_cast
  ring

/-- `fourierSol` solves the Fourier-space ODE `\eqref{Eq5}` / `\eqref{Probl-Fourier}`:
$(1+\log(1+|\xi|^2))\hat{u}_{tt} + \log(1+|\xi|^2)(1+\log(1+|\xi|^2))\hat{u} + \hat{u}_t = 0$. -/
theorem fourierSol_ode {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (shiftedLogWeight ξ : ℂ) * fourierSolDeriv2 u₀hat u₁hat t ξ +
      (logWeight ξ : ℂ) * (shiftedLogWeight ξ : ℂ) * fourierSol u₀hat u₁hat t ξ +
      fourierSolDeriv u₀hat u₁hat t ξ = 0 := by
  unfold fourierSolDeriv2 charA
  have hw : (shiftedLogWeight ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (shiftedLogWeight_pos ξ).ne'
  push_cast
  field_simp [hw]
  ring

/-- Low-frequency exponential representation `\eqref{solutionlowfrequency}` (`main.tex:954`)
for `‖ξ‖ < freqDelta`. -/
theorem fourierSol_eq_lowFreq {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ < freqDelta) :
    fourierSol u₀hat u₁hat t ξ =
      (((charLambdaMinus ξ : ℂ) * u₀hat - u₁hat) /
          ((charLambdaMinus ξ - charLambdaPlus ξ : ℝ) : ℂ)) *
        (Real.exp (t * charLambdaPlus ξ) : ℂ) +
      ((u₁hat - (charLambdaPlus ξ : ℂ) * u₀hat) /
          ((charLambdaMinus ξ - charLambdaPlus ξ : ℝ) : ℂ)) *
        (Real.exp (t * charLambdaMinus ξ) : ℂ) := by
  unfold fourierSol
  rw [solMult0_of_lt_freqDelta hξ, solMult1_of_lt_freqDelta hξ]
  have hC_pos : 0 < charC ξ := charC_pos_of_lt_freqDelta hξ
  have hC : (charC ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC_pos.ne'
  have hdiff_real : charLambdaMinus ξ - charLambdaPlus ξ = -(2 * charC ξ) := by
    rw [charLambdaMinus_eq_neg_sub, charLambdaPlus_eq_neg_add]; ring
  have hexp_p : Real.exp (t * charLambdaPlus ξ) =
      Real.exp (-charA ξ * t) * Real.exp (charC ξ * t) := by
    rw [charLambdaPlus_eq_neg_add, ← Real.exp_add]; congr 1; ring
  have hexp_m : Real.exp (t * charLambdaMinus ξ) =
      Real.exp (-charA ξ * t) * Real.exp (-(charC ξ * t)) := by
    rw [charLambdaMinus_eq_neg_sub, ← Real.exp_add]; congr 1; ring
  rw [hexp_p, hexp_m, hdiff_real, charLambdaPlus_eq_neg_add, charLambdaMinus_eq_neg_sub,
    Real.cosh_eq, Real.sinh_eq]
  push_cast
  field_simp [hC]
  ring

/-- Middle-frequency hyperbolic representation (`main.tex:1118`) for `‖ξ‖ < freqDelta`. -/
theorem fourierSol_eq_midFreq {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ < freqDelta) :
    fourierSol u₀hat u₁hat t ξ =
      (Real.exp (-t / (2 * shiftedLogWeight ξ)) : ℂ) *
        ((Real.cosh (charC ξ * t) : ℂ) * u₀hat +
          ((Real.sinh (charC ξ * t) / (2 * shiftedLogWeight ξ * charC ξ) : ℝ) : ℂ) * u₀hat +
          ((Real.sinh (charC ξ * t) / charC ξ : ℝ) : ℂ) * u₁hat) := by
  unfold fourierSol
  rw [solMult0_of_lt_freqDelta hξ, solMult1_of_lt_freqDelta hξ, charA]
  have heq : -(1 / (2 * shiftedLogWeight ξ)) * t = -t / (2 * shiftedLogWeight ξ) := by ring
  rw [heq]
  have hdiv : 1 / (2 * shiftedLogWeight ξ) * (Real.sinh (charC ξ * t) / charC ξ) =
      Real.sinh (charC ξ * t) / (2 * shiftedLogWeight ξ * charC ξ) := by ring
  rw [hdiv]
  push_cast
  ring

/-- Critically-damped representation at `‖ξ‖ = freqDelta`. -/
theorem fourierSol_eq_critFreq {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = freqDelta) :
    fourierSol u₀hat u₁hat t ξ =
      (Real.exp (-charA ξ * t) : ℂ) *
        (((1 + charA ξ * t : ℝ) : ℂ) * u₀hat + (t : ℂ) * u₁hat) := by
  unfold fourierSol
  rw [solMult0_of_eq_freqDelta hξ, solMult1_of_eq_freqDelta hξ]
  push_cast
  ring

/-- High-frequency oscillatory representation `\eqref{solutioninhighfrequency}` (`main.tex:1177`)
for `freqDelta < ‖ξ‖`. -/
theorem fourierSol_eq_highFreq {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : freqDelta < ‖ξ‖) :
    fourierSol u₀hat u₁hat t ξ =
      (Real.exp (-charA ξ * t) : ℂ) * (Real.cos (charB ξ * t) : ℂ) * u₀hat +
      ((charA ξ / charB ξ : ℝ) : ℂ) * (Real.exp (-charA ξ * t) : ℂ) *
        (Real.sin (charB ξ * t) : ℂ) * u₀hat +
      ((1 / charB ξ : ℝ) : ℂ) * (Real.exp (-charA ξ * t) : ℂ) *
        (Real.sin (charB ξ * t) : ℂ) * u₁hat := by
  unfold fourierSol
  rw [solMult0_of_freqDelta_lt hξ, solMult1_of_freqDelta_lt hξ]
  push_cast
  ring

/-! ### Pointwise energy identity `\eqref{Eq8}` and uniform multiplier bounds -/

/-- Derivative of squared complex norm along a smooth curve `ℝ → ℂ`. -/
theorem hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ ‖z s‖ ^ 2) (2 * (z' * starRingEnd ℂ (z t)).re) t := by
  have hre : HasDerivAt (fun s ↦ (z s).re) z'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him : HasDerivAt (fun s ↦ (z s).im) z'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hsq : (fun s ↦ ‖z s‖ ^ 2) = fun s ↦ (z s).re ^ 2 + (z s).im ^ 2 := by
    ext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq]
  convert (hre.pow 2).add (him.pow 2) using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Pointwise Fourier energy density (`main.tex:667`):
$E_0(t,\xi) = \frac{1}{2}(1+\log(1+|\xi|^2))|\hat{u}_t(t,\xi)|^2
  + \frac{1}{2}\log(1+|\xi|^2)(1+\log(1+|\xi|^2))|\hat{u}(t,\xi)|^2$. -/
def pointwiseEnergy {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  shiftedLogWeight ξ * ‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2 / 2 +
    logWeight ξ * shiftedLogWeight ξ * ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 / 2

theorem pointwiseEnergy_nonneg {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ pointwiseEnergy u₀hat u₁hat t ξ := by
  unfold pointwiseEnergy
  have hw := shiftedLogWeight_pos ξ
  have hl := logWeight_nonneg ξ
  positivity

@[simp, grind =]
theorem pointwiseEnergy_zero {n : ℕ} (u₀hat u₁hat : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    pointwiseEnergy u₀hat u₁hat 0 ξ =
      shiftedLogWeight ξ * ‖u₁hat‖ ^ 2 / 2 +
        logWeight ξ * shiftedLogWeight ξ * ‖u₀hat‖ ^ 2 / 2 := by
  simp [pointwiseEnergy]

/-- Pointwise energy identity `\eqref{Eq8}` (`main.tex:663`):
$\frac{d}{dt} E_0(t,\xi) = -|\hat{u}_t(t,\xi)|^2$. -/
theorem hasDerivAt_pointwiseEnergy {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ pointwiseEnergy u₀hat u₁hat s ξ)
      (-‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2) t := by
  have hd_u := hasDerivAt_norm_sq_complex (hasDerivAt_fourierSol u₀hat u₁hat t ξ)
  have hd_v := hasDerivAt_norm_sq_complex (hasDerivAt_fourierSolDeriv u₀hat u₁hat t ξ)
  have hd : HasDerivAt (fun s ↦ pointwiseEnergy u₀hat u₁hat s ξ)
      (shiftedLogWeight ξ *
          (2 * (fourierSolDeriv2 u₀hat u₁hat t ξ *
            starRingEnd ℂ (fourierSolDeriv u₀hat u₁hat t ξ)).re) / 2 +
        logWeight ξ * shiftedLogWeight ξ *
          (2 * (fourierSolDeriv u₀hat u₁hat t ξ *
            starRingEnd ℂ (fourierSol u₀hat u₁hat t ξ)).re) / 2) t :=
    ((hd_v.const_mul (shiftedLogWeight ξ)).div_const 2).add
      ((hd_u.const_mul (logWeight ξ * shiftedLogWeight ξ)).div_const 2)
  convert hd using 1
  set u := fourierSol u₀hat u₁hat t ξ
  set v := fourierSolDeriv u₀hat u₁hat t ξ
  have h1 : (fourierSolDeriv2 u₀hat u₁hat t ξ * starRingEnd ℂ v).re =
      -2 * charA ξ * ‖v‖ ^ 2 - logWeight ξ * (u * starRingEnd ℂ v).re := by
    unfold fourierSolDeriv2
    have hmul : ((-2 * (charA ξ : ℂ)) * v - (logWeight ξ : ℂ) * u) * starRingEnd ℂ v =
        ((-2 * charA ξ : ℝ) : ℂ) * (v * starRingEnd ℂ v) -
          (logWeight ξ : ℂ) * (u * starRingEnd ℂ v) := by
      push_cast; ring
    rw [hmul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : (v * starRingEnd ℂ u).re = (u * starRingEnd ℂ v).re := by
    have := Complex.conj_re (u * starRingEnd ℂ v)
    rw [map_mul, Complex.conj_conj, mul_comm] at this
    exact this
  have h3 : shiftedLogWeight ξ * (2 * charA ξ) = 1 := by
    unfold charA
    have hw : shiftedLogWeight ξ ≠ 0 := (shiftedLogWeight_pos ξ).ne'
    field_simp [hw]
  rw [h1, h2]
  linear_combination ‖v‖ ^ 2 * h3

/-- `pointwiseEnergy u₀hat u₁hat · ξ` is nonincreasing in time (`main.tex:669`). -/
theorem pointwiseEnergy_antitone {n : ℕ} (u₀hat u₁hat : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun t ↦ pointwiseEnergy u₀hat u₁hat t ξ) := by
  refine antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_pointwiseEnergy u₀hat u₁hat t ξ).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_pointwiseEnergy u₀hat u₁hat t ξ).deriv]
  linarith [sq_nonneg ‖fourierSolDeriv u₀hat u₁hat t ξ‖]

/-- Uniform bound `|solMult1Deriv t ξ| ≤ 1` for `t ≥ 0`. -/
theorem abs_solMult1Deriv_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    |solMult1Deriv t ξ| ≤ 1 := by
  have hE := pointwiseEnergy_antitone (0 : ℂ) (1 : ℂ) ξ ht
  dsimp only at hE
  rw [pointwiseEnergy_zero] at hE
  simp only [pointwiseEnergy, fourierSolDeriv, fourierSol, mul_zero, zero_add, mul_one,
    norm_zero, norm_one, zero_pow two_ne_zero, one_pow, add_zero, zero_div] at hE
  have hw := shiftedLogWeight_pos ξ
  have hhl : 0 ≤ logWeight ξ * shiftedLogWeight ξ * ‖(solMult1 t ξ : ℂ)‖ ^ 2 / 2 := by
    have := logWeight_nonneg ξ; positivity
  have hsq : |solMult1Deriv t ξ| ^ 2 ≤ 1 ^ 2 := by
    have hnorm : ‖(solMult1Deriv t ξ : ℂ)‖ ^ 2 = |solMult1Deriv t ξ| ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hE
    nlinarith
  exact le_of_sq_le_sq hsq zero_le_one

/-- Uniform bound `√(log(1+|ξ|²)) · |solMult1 t ξ| ≤ 1` for `t ≥ 0`. -/
theorem sqrt_logWeight_mul_abs_solMult1_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (logWeight ξ) * |solMult1 t ξ| ≤ 1 := by
  have hE := pointwiseEnergy_antitone (0 : ℂ) (1 : ℂ) ξ ht
  dsimp only at hE
  rw [pointwiseEnergy_zero] at hE
  simp only [pointwiseEnergy, fourierSolDeriv, fourierSol, mul_zero, zero_add, mul_one,
    norm_zero, norm_one, zero_pow two_ne_zero, one_pow, add_zero, zero_div] at hE
  have hw := shiftedLogWeight_pos ξ
  have hsq : (Real.sqrt (logWeight ξ) * |solMult1 t ξ|) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (logWeight_nonneg ξ)]
    have hnorm : ‖(solMult1 t ξ : ℂ)‖ ^ 2 = |solMult1 t ξ| ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hE
    nlinarith [sq_nonneg ‖(solMult1Deriv t ξ : ℂ)‖]
  exact le_of_sq_le_sq hsq zero_le_one

private theorem sinh_mul_div_le_mul_exp {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    Real.sinh (c * t) / c ≤ t * Real.exp (c * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have h1 := sinh_div_le_exp (mul_pos hc ht_pos)
    have heq : Real.sinh (c * t) / c = t * (Real.sinh (c * t) / (c * t)) := by
      field_simp [hc.ne', ht_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left h1 ht_pos.le

/-- Uniform bound `|solMult1 t ξ| ≤ t` for `t ≥ 0`. -/
theorem abs_solMult1_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    |solMult1 t ξ| ≤ t := by
  by_cases hlt : ‖ξ‖ < freqDelta
  · rw [solMult1_of_lt_freqDelta hlt, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hC_pos := charC_pos_of_lt_freqDelta hlt
    have hsinh_nn : 0 ≤ Real.sinh (charC ξ * t) :=
      Real.sinh_nonneg_iff.2 (mul_nonneg hC_pos.le ht)
    rw [abs_of_nonneg (div_nonneg hsinh_nn hC_pos.le)]
    have h1 := sinh_mul_div_le_mul_exp hC_pos ht
    have h2 : Real.exp (-charA ξ * t) * (t * Real.exp (charC ξ * t)) =
        t * Real.exp (-(charA ξ - charC ξ) * t) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have h3 : Real.exp (-(charA ξ - charC ξ) * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [charC_le_charA ξ])
    calc
      Real.exp (-charA ξ * t) * (Real.sinh (charC ξ * t) / charC ξ)
        ≤ Real.exp (-charA ξ * t) * (t * Real.exp (charC ξ * t)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = t * Real.exp (-(charA ξ - charC ξ) * t) := h2
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left h3 ht
      _ = t := mul_one t
  · by_cases heq : ‖ξ‖ = freqDelta
    · rw [solMult1_of_eq_freqDelta heq, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-charA ξ * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [charA_pos ξ])
      nlinarith
    · have hgt : freqDelta < ‖ξ‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      rw [solMult1_of_freqDelta_lt hgt, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
        abs_of_pos (charB_pos_of_freqDelta_lt hgt)]
      have hB_pos := charB_pos_of_freqDelta_lt hgt
      have hsin : |Real.sin (charB ξ * t)| / charB ξ ≤ t := by
        rw [div_le_iff₀ hB_pos]
        calc
          |Real.sin (charB ξ * t)| ≤ |charB ξ * t| := Real.abs_sin_le_abs
          _ = t * charB ξ := by rw [abs_of_nonneg (mul_nonneg hB_pos.le ht), mul_comm]
      have hexp : Real.exp (-charA ξ * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [charA_pos ξ])
      calc
        Real.exp (-charA ξ * t) * (|Real.sin (charB ξ * t)| / charB ξ)
          ≤ 1 * t := mul_le_mul hexp hsin (by positivity) zero_le_one
        _ = t := one_mul t

/-- Uniform bound `|solMult0 t ξ| ≤ 1` for `t ≥ 0`. -/
theorem abs_solMult0_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    |solMult0 t ξ| ≤ 1 := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hlt : ‖(0 : EuclideanSpace ℝ (Fin n))‖ < freqDelta := by
      simpa using freqDelta_pos
    rw [solMult0_of_lt_freqDelta hlt]
    have hA : charA (0 : EuclideanSpace ℝ (Fin n)) = 1 / 2 := by
      simp [charA, shiftedLogWeight_def]
    have hC : charC (0 : EuclideanSpace ℝ (Fin n)) = 1 / 2 := by
      simp [charC, charDisc, logWeight_def, shiftedLogWeight_def]
    rw [hA, hC, Real.cosh_eq, Real.sinh_eq]
    have hval : Real.exp (-(1 / 2) * t) *
        ((Real.exp (1 / 2 * t) + Real.exp (-(1 / 2 * t))) / 2 +
          1 / 2 * ((Real.exp (1 / 2 * t) - Real.exp (-(1 / 2 * t))) / 2 / (1 / 2))) = 1 := by
      have h1 : Real.exp (-(1 / 2) * t) * Real.exp (1 / 2 * t) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination h1
    rw [hval, abs_one]
  · have hE := pointwiseEnergy_antitone (1 : ℂ) (0 : ℂ) ξ ht
    dsimp only at hE
    rw [pointwiseEnergy_zero] at hE
    simp only [pointwiseEnergy, fourierSolDeriv, fourierSol, mul_zero, add_zero, mul_one,
      norm_zero, norm_one, zero_pow two_ne_zero, one_pow, zero_div, zero_add] at hE
    have hw := shiftedLogWeight_pos ξ
    have hl := logWeight_pos hξ
    have hsq : |solMult0 t ξ| ^ 2 ≤ 1 ^ 2 := by
      have hnorm : ‖(solMult0 t ξ : ℂ)‖ ^ 2 = |solMult0 t ξ| ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm] at hE
      have hprod_pos : 0 < logWeight ξ * shiftedLogWeight ξ := mul_pos hl hw
      have h1 : logWeight ξ * shiftedLogWeight ξ * |solMult0 t ξ| ^ 2 ≤
          logWeight ξ * shiftedLogWeight ξ * 1 := by
        nlinarith [sq_nonneg ‖(solMult0Deriv t ξ : ℂ)‖]
      nlinarith
    exact le_of_sq_le_sq hsq zero_le_one

/-- Uniform bound `|solMult0Deriv t ξ| ≤ √(log(1+|ξ|²))` for `t ≥ 0`. -/
theorem abs_solMult0Deriv_le_sqrt_logWeight {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    |solMult0Deriv t ξ| ≤ Real.sqrt (logWeight ξ) := by
  unfold solMult0Deriv
  rw [abs_mul, abs_neg, abs_of_nonneg (logWeight_nonneg ξ)]
  have h1 := sqrt_logWeight_mul_abs_solMult1_le ht ξ
  have h2 : logWeight ξ = Real.sqrt (logWeight ξ) * Real.sqrt (logWeight ξ) :=
    (Real.mul_self_sqrt (logWeight_nonneg ξ)).symm
  calc
    logWeight ξ * |solMult1 t ξ|
      = Real.sqrt (logWeight ξ) * (Real.sqrt (logWeight ξ) * |solMult1 t ξ|) := by
          conv_lhs => rw [h2]; rw [mul_assoc]
    _ ≤ Real.sqrt (logWeight ξ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (logWeight ξ) := mul_one _

/-- Global bound `|solMult1 t ξ| ≤ |t| * exp |t|` valid for all `t : ℝ`. -/
theorem abs_solMult1_le_all {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    |solMult1 t ξ| ≤ |t| * Real.exp |t| := by
  have hexp_a : Real.exp (-charA ξ * t) ≤ Real.exp (|t| / 2) := by
    apply Real.exp_le_exp.2
    have h1 : -charA ξ * t ≤ |charA ξ * t| := by rw [neg_mul]; exact neg_le_abs _
    rw [abs_mul, abs_of_pos (charA_pos ξ)] at h1
    nlinarith [charA_le_half ξ, abs_nonneg t]
  have hexp_sq : Real.exp (|t| / 2) * Real.exp (|t| / 2) = Real.exp |t| := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (|t| / 2) ≤ Real.exp |t| :=
    Real.exp_le_exp.2 (by linarith [abs_nonneg t])
  by_cases hlt : ‖ξ‖ < freqDelta
  · rw [solMult1_of_lt_freqDelta hlt, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hC_pos := charC_pos_of_lt_freqDelta hlt
    have hsinh : |Real.sinh (charC ξ * t) / charC ξ| ≤ |t| * Real.exp (|t| / 2) := by
      rw [abs_div, abs_of_pos hC_pos]
      have h1 : |Real.sinh (charC ξ * t)| = Real.sinh (charC ξ * |t|) := by
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht,
            abs_of_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hC_pos.le ht))]
        · have hneg : charC ξ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC_pos.le ht
          rw [abs_of_nonpos ht, mul_neg, Real.sinh_neg,
            abs_of_nonpos (Real.sinh_nonpos_iff.2 hneg)]
      rw [h1]
      have h2 := sinh_mul_div_le_mul_exp hC_pos (abs_nonneg t)
      have h3 : Real.exp (charC ξ * |t|) ≤ Real.exp (|t| / 2) :=
        Real.exp_le_exp.2 (by nlinarith [charC_le_charA ξ, charA_le_half ξ, abs_nonneg t])
      calc
        Real.sinh (charC ξ * |t|) / charC ξ ≤ |t| * Real.exp (charC ξ * |t|) := h2
        _ ≤ |t| * Real.exp (|t| / 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg t)
    calc
      Real.exp (-charA ξ * t) * |Real.sinh (charC ξ * t) / charC ξ|
        ≤ Real.exp (|t| / 2) * (|t| * Real.exp (|t| / 2)) :=
            mul_le_mul hexp_a hsinh (abs_nonneg _) (Real.exp_pos _).le
      _ = |t| * Real.exp |t| := by rw [mul_left_comm, hexp_sq]
  · by_cases heq : ‖ξ‖ = freqDelta
    · rw [solMult1_of_eq_freqDelta heq, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (le_trans hexp_a hexp_le) (abs_nonneg t)
    · have hgt : freqDelta < ‖ξ‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      rw [solMult1_of_freqDelta_lt hgt, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
        abs_of_pos (charB_pos_of_freqDelta_lt hgt)]
      have hB_pos := charB_pos_of_freqDelta_lt hgt
      have hsin : |Real.sin (charB ξ * t)| / charB ξ ≤ |t| := by
        rw [div_le_iff₀ hB_pos]
        calc
          |Real.sin (charB ξ * t)| ≤ |charB ξ * t| := Real.abs_sin_le_abs
          _ = |t| * charB ξ := by rw [abs_mul, abs_of_pos hB_pos, mul_comm]
      calc
        Real.exp (-charA ξ * t) * (|Real.sin (charB ξ * t)| / charB ξ)
          ≤ Real.exp |t| * |t| :=
              mul_le_mul (le_trans hexp_a hexp_le) hsin (by positivity) (Real.exp_pos _).le
        _ = |t| * Real.exp |t| := mul_comm _ _

/-- Global bound `|solMult1Deriv t ξ| ≤ (1 + |t| / 2) * exp |t|` valid for all `t : ℝ`. -/
theorem abs_solMult1Deriv_le_all {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    |solMult1Deriv t ξ| ≤ (1 + |t| / 2) * Real.exp |t| := by
  have hexp_a : Real.exp (-charA ξ * t) ≤ Real.exp (|t| / 2) := by
    apply Real.exp_le_exp.2
    have h1 : -charA ξ * t ≤ |charA ξ * t| := by rw [neg_mul]; exact neg_le_abs _
    rw [abs_mul, abs_of_pos (charA_pos ξ)] at h1
    nlinarith [charA_le_half ξ, abs_nonneg t]
  have hexp_sq : Real.exp (|t| / 2) * Real.exp (|t| / 2) = Real.exp |t| := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (|t| / 2) ≤ Real.exp |t| :=
    Real.exp_le_exp.2 (by linarith [abs_nonneg t])
  have hM1 := abs_solMult1_le_all t ξ
  by_cases hlt : ‖ξ‖ < freqDelta
  · unfold solMult1Deriv; simp only [hlt, ↓reduceIte]
    have h1 : Real.exp (-charA ξ * t) *
        (Real.cosh (charC ξ * t) - charA ξ * (Real.sinh (charC ξ * t) / charC ξ)) =
        Real.exp (-charA ξ * t) * Real.cosh (charC ξ * t) - charA ξ * solMult1 t ξ := by
      rw [solMult1_of_lt_freqDelta hlt]; ring
    rw [h1]
    have hcosh : |Real.cosh (charC ξ * t)| ≤ Real.exp (|t| / 2) := by
      rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      have hp : Real.exp (charC ξ * t) ≤ Real.exp (|t| / 2) := by
        apply Real.exp_le_exp.2
        have : charC ξ * t ≤ |charC ξ * t| := le_abs_self _
        rw [abs_mul, abs_of_nonneg (charC_nonneg ξ)] at this
        nlinarith [charC_le_charA ξ, charA_le_half ξ, abs_nonneg t]
      have hn : Real.exp (-(charC ξ * t)) ≤ Real.exp (|t| / 2) := by
        apply Real.exp_le_exp.2
        have : -(charC ξ * t) ≤ |charC ξ * t| := neg_le_abs _
        rw [abs_mul, abs_of_nonneg (charC_nonneg ξ)] at this
        nlinarith [charC_le_charA ξ, charA_le_half ξ, abs_nonneg t]
      linarith
    calc
      |Real.exp (-charA ξ * t) * Real.cosh (charC ξ * t) - charA ξ * solMult1 t ξ|
        ≤ |Real.exp (-charA ξ * t) * Real.cosh (charC ξ * t)| + |charA ξ * solMult1 t ξ| :=
            abs_sub _ _
      _ = Real.exp (-charA ξ * t) * |Real.cosh (charC ξ * t)| + charA ξ * |solMult1 t ξ| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (charA_pos ξ)]
      _ ≤ Real.exp (|t| / 2) * Real.exp (|t| / 2) + (1 / 2) * (|t| * Real.exp |t|) :=
            add_le_add
              (mul_le_mul hexp_a hcosh (abs_nonneg _) (Real.exp_pos _).le)
              (mul_le_mul (charA_le_half ξ) hM1 (abs_nonneg _) (by norm_num))
      _ = (1 + |t| / 2) * Real.exp |t| := by rw [hexp_sq]; ring
  · by_cases heq : ‖ξ‖ = freqDelta
    · unfold solMult1Deriv; simp only [heq, lt_irrefl, ↓reduceIte]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |1 - charA ξ * t| ≤ 1 + |t| / 2 := by
        calc
          |1 - charA ξ * t| ≤ |1| + |charA ξ * t| := abs_sub _ _
          _ = 1 + charA ξ * |t| := by rw [abs_one, abs_mul, abs_of_pos (charA_pos ξ)]
          _ ≤ 1 + |t| / 2 := by nlinarith [charA_le_half ξ, abs_nonneg t]
      exact mul_le_mul h1 (le_trans hexp_a hexp_le) (Real.exp_pos _).le (by positivity)
    · have hgt : freqDelta < ‖ξ‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      unfold solMult1Deriv; simp only [hlt, heq, ↓reduceIte]
      have h1 : Real.exp (-charA ξ * t) *
          (Real.cos (charB ξ * t) - charA ξ * (Real.sin (charB ξ * t) / charB ξ)) =
          Real.exp (-charA ξ * t) * Real.cos (charB ξ * t) - charA ξ * solMult1 t ξ := by
        rw [solMult1_of_freqDelta_lt hgt]; ring
      rw [h1]
      calc
        |Real.exp (-charA ξ * t) * Real.cos (charB ξ * t) - charA ξ * solMult1 t ξ|
          ≤ |Real.exp (-charA ξ * t) * Real.cos (charB ξ * t)| + |charA ξ * solMult1 t ξ| :=
              abs_sub _ _
        _ = Real.exp (-charA ξ * t) * |Real.cos (charB ξ * t)| + charA ξ * |solMult1 t ξ| := by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (charA_pos ξ)]
        _ ≤ Real.exp |t| * 1 + (1 / 2) * (|t| * Real.exp |t|) :=
              add_le_add
                (mul_le_mul (le_trans hexp_a hexp_le) (Real.abs_cos_le_one _)
                  (abs_nonneg _) (Real.exp_pos _).le)
                (mul_le_mul (charA_le_half ξ) hM1 (abs_nonneg _) (by norm_num))
        _ = (1 + |t| / 2) * Real.exp |t| := by ring

/-- Global bound `|solMult0 t ξ| ≤ (1 + 3 * |t| / 2) * exp |t|` valid for all `t : ℝ`. -/
theorem abs_solMult0_le_all {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    |solMult0 t ξ| ≤ (1 + 3 * |t| / 2) * Real.exp |t| := by
  unfold solMult0
  have h1 := abs_solMult1Deriv_le_all t ξ
  have h2 := abs_solMult1_le_all t ξ
  have h3 : |2 * charA ξ * solMult1 t ξ| ≤ |t| * Real.exp |t| := by
    rw [abs_mul, abs_of_pos (mul_pos two_pos (charA_pos ξ))]
    calc
      2 * charA ξ * |solMult1 t ξ| ≤ 1 * (|t| * Real.exp |t|) :=
        mul_le_mul (by linarith [charA_le_half ξ]) h2 (abs_nonneg _) zero_le_one
      _ = |t| * Real.exp |t| := one_mul _
  calc
    |solMult1Deriv t ξ + 2 * charA ξ * solMult1 t ξ|
      ≤ |solMult1Deriv t ξ| + |2 * charA ξ * solMult1 t ξ| := abs_add_le _ _
    _ ≤ (1 + |t| / 2) * Real.exp |t| + |t| * Real.exp |t| := add_le_add h1 h3
    _ = (1 + 3 * |t| / 2) * Real.exp |t| := by ring

/-- Measurability of `solMult1 t` in `ξ`. -/
theorem measurable_solMult1 {n : ℕ} (t : ℝ) :
    Measurable (solMult1 (n := n) t) := by
  unfold solMult1
  have hm1 : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ < freqDelta} :=
    measurableSet_lt (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable measurable_const
  have hm2 : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ = freqDelta} :=
    measurableSet_eq_fun (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable
      measurable_const
  have ha := (continuous_charA n).measurable
  have hc := (continuous_charC n).measurable
  have hb := (continuous_charB n).measurable
  refine Measurable.ite hm1 ?_ (Measurable.ite hm2 ?_ ?_)
  · exact ((ha.neg.mul_const t).exp).mul (((hc.mul_const t).sinh).div hc)
  · exact measurable_const.mul ((ha.neg.mul_const t).exp)
  · exact ((ha.neg.mul_const t).exp).mul (((hb.mul_const t).sin).div hb)

/-- Measurability of `solMult1Deriv t` in `ξ`. -/
theorem measurable_solMult1Deriv {n : ℕ} (t : ℝ) :
    Measurable (solMult1Deriv (n := n) t) := by
  unfold solMult1Deriv
  have hm1 : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ < freqDelta} :=
    measurableSet_lt (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable measurable_const
  have hm2 : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ = freqDelta} :=
    measurableSet_eq_fun (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable
      measurable_const
  have ha := (continuous_charA n).measurable
  have hc := (continuous_charC n).measurable
  have hb := (continuous_charB n).measurable
  refine Measurable.ite hm1 ?_ (Measurable.ite hm2 ?_ ?_)
  · exact ((ha.neg.mul_const t).exp).mul
      (((hc.mul_const t).cosh).sub (ha.mul (((hc.mul_const t).sinh).div hc)))
  · exact (measurable_const.sub (ha.mul_const t)).mul ((ha.neg.mul_const t).exp)
  · exact ((ha.neg.mul_const t).exp).mul
      (((hb.mul_const t).cos).sub (ha.mul (((hb.mul_const t).sin).div hb)))

/-- Measurability of `solMult0 t` in `ξ`. -/
theorem measurable_solMult0 {n : ℕ} (t : ℝ) :
    Measurable (solMult0 (n := n) t) :=
  (measurable_solMult1Deriv t).add ((measurable_const.mul (continuous_charA n).measurable).mul
    (measurable_solMult1 t))

/-- Measurability of `solMult0Deriv t` in `ξ`. -/
theorem measurable_solMult0Deriv {n : ℕ} (t : ℝ) :
    Measurable (solMult0Deriv (n := n) t) :=
  ((continuous_logWeight n).measurable.neg).mul (measurable_solMult1 t)

/-! ### Spatial-domain solution `plateSolution` and global energy inequality `\eqref{energy}` -/

/-- Bounded Fourier multiplier operator $u_0 \mapsto \mathcal{F}^{-1}(M_0(t,\xi)\hat{u}_0)$
on $L^2(\mathbb{R}^n)$. -/
def solOp0 {n : ℕ} (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  fourierMulCLM (fun ξ ↦ (solMult0 t ξ : ℂ)) ((1 + 3 * |t| / 2) * Real.exp |t|)
    (by positivity)
    (Complex.continuous_ofReal.measurable.comp (measurable_solMult0 t)).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_solMult0_le_all t ξ)

/-- Bounded Fourier multiplier operator $u_1 \mapsto \mathcal{F}^{-1}(M_1(t,\xi)\hat{u}_1)$
on $L^2(\mathbb{R}^n)$. -/
def solOp1 {n : ℕ} (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  fourierMulCLM (fun ξ ↦ (solMult1 t ξ : ℂ)) (|t| * Real.exp |t|)
    (by positivity)
    (Complex.continuous_ofReal.measurable.comp (measurable_solMult1 t)).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_solMult1_le_all t ξ)

theorem coeFn_paperFourierLp_solOp0 {n : ℕ} (t : ℝ)
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(paperFourierLp n (solOp0 t u₀)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ :=
  coeFn_paperFourierLp_fourierMulCLM (by positivity) _ _ u₀

theorem coeFn_paperFourierLp_solOp1 {n : ℕ} (t : ℝ)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(paperFourierLp n (solOp1 t u₁)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ :=
  coeFn_paperFourierLp_fourierMulCLM (by positivity) _ _ u₁

/-- The exact Fourier-multiplier solution
$u(t, \cdot) = \mathcal{F}^{-1}(M_0(t,\xi)\hat{u}_0(\xi) + M_1(t,\xi)\hat{u}_1(\xi))$
of the Cauchy problem `\eqref{eqn}`--`\eqref{initial}` in $L^2(\mathbb{R}^n)$. -/
def plateSolution {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  solOp0 t u₀ + solOp1 t u₁

/-- Almost-everywhere Fourier transform of `plateSolution u₀ u₁ t`. -/
theorem coeFn_paperFourierLp_plateSolution {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    (⇑(paperFourierLp n (plateSolution u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ fourierSol (paperFourierLp n u₀ ξ) (paperFourierLp n u₁ ξ) t ξ := by
  have hadd : (⇑(paperFourierLp n (plateSolution u₀ u₁ t)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ paperFourierLp n (solOp0 t u₀) ξ + paperFourierLp n (solOp1 t u₁) ξ := by
    unfold plateSolution
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [hadd, coeFn_paperFourierLp_solOp0 t u₀, coeFn_paperFourierLp_solOp1 t u₁]
    with ξ h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- Initial position `plateSolution u₀ u₁ 0 = u₀`. -/
@[simp, grind =]
theorem plateSolution_zero {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    plateSolution u₀ u₁ 0 = u₀ := by
  apply (paperFourierLp n).injective
  apply Lp.ext
  filter_upwards [coeFn_paperFourierLp_plateSolution u₀ u₁ 0] with ξ hξ
  rw [hξ, fourierSol_zero]

/-- `plateSolution` is additive in initial data `(u₀, u₁)`. -/
theorem plateSolution_add {n : ℕ}
    (u₀ v₀ u₁ v₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    plateSolution (u₀ + v₀) (u₁ + v₁) t = plateSolution u₀ u₁ t + plateSolution v₀ v₁ t := by
  unfold plateSolution
  rw [map_add, map_add]
  abel

/-- `plateSolution` is `ℂ`-homogeneous in initial data `(u₀, u₁)`. -/
theorem plateSolution_smul {n : ℕ} (c : ℂ)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    plateSolution (c • u₀) (c • u₁) t = c • plateSolution u₀ u₁ t := by
  unfold plateSolution
  rw [map_smul, map_smul, smul_add]

/-- Regularity preservation: for `t ≥ 0`, if `u₀ ∈ Y^δ` and `u₁ ∈ Y^{δ - 1}`, then
`plateSolution u₀ u₁ t ∈ Y^δ`. -/
theorem memY_plateSolution {n : ℕ} {δ : ℝ} {t : ℝ} (ht : 0 ≤ t)
    {u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀ : MemY δ u₀) (hu₁ : MemY (δ - 1) u₁) :
    MemY δ (plateSolution u₀ u₁ t) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ shiftedLogWeight ξ ^ δ * ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2)
      volume :=
    ((Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
      Or.inl (shiftedLogWeight_pos ξ).ne').aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable (paperFourierLp n (plateSolution u₀ u₁ t))).norm.pow 2)
  set C₁ : ℝ := 2 * (t ^ 2 + 1)
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      2 * (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u₀ ξ‖ ^ 2) +
        C₁ * (shiftedLogWeight ξ ^ (δ - 1) * ‖paperFourierLp n u₁ ξ‖ ^ 2)) :=
    (hu₀.const_mul 2).add (hu₁.const_mul C₁)
  refine hdom.mono' hmeas ?_
  filter_upwards [coeFn_paperFourierLp_plateSolution u₀ u₁ t] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _)
    (sq_nonneg _)), hξ]
  have hw_pos := shiftedLogWeight_pos ξ
  have hw_eq : shiftedLogWeight ξ = 1 + logWeight ξ := by
    rw [shiftedLogWeight_def, logWeight_def]
  have hM0 : ‖(solMult0 t ξ : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_solMult0_le ht ξ, abs_nonneg (solMult0 t ξ)]
  have hM1 : shiftedLogWeight ξ * ‖(solMult1 t ξ : ℂ)‖ ^ 2 ≤ t ^ 2 + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hw_eq, add_mul, one_mul]
    have ha : |solMult1 t ξ| ^ 2 ≤ t ^ 2 := by
      nlinarith [abs_solMult1_le ht ξ, abs_nonneg (solMult1 t ξ)]
    have hb : logWeight ξ * |solMult1 t ξ| ^ 2 ≤ 1 := by
      have hsq := sqrt_logWeight_mul_abs_solMult1_le ht ξ
      have hsq2 : (Real.sqrt (logWeight ξ) * |solMult1 t ξ|) ^ 2 ≤ 1 :=
        pow_le_one₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hsq
      rwa [mul_pow, Real.sq_sqrt (logWeight_nonneg ξ)] at hsq2
    linarith
  have htri : ‖fourierSol (paperFourierLp n u₀ ξ) (paperFourierLp n u₁ ξ) t ξ‖ ^ 2 ≤
      2 * (‖(solMult0 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₀ ξ‖ ^ 2) +
        2 * (‖(solMult1 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by
    unfold fourierSol
    have h1 := norm_add_le ((solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ)
      ((solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ)
    have h2 : (‖(solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ‖ +
        ‖(solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ‖) ^ 2 ≤
        2 * ‖(solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ‖ ^ 2 +
          2 * ‖(solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖(solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ‖ -
        ‖(solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ‖)]
    calc
      ‖(solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ +
          (solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ‖ ^ 2
        ≤ (‖(solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ‖ +
            ‖(solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * ‖(solMult0 t ξ : ℂ) * paperFourierLp n u₀ ξ‖ ^ 2 +
            2 * ‖(solMult1 t ξ : ℂ) * paperFourierLp n u₁ ξ‖ ^ 2 := h2
      _ = 2 * (‖(solMult0 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₀ ξ‖ ^ 2) +
            2 * (‖(solMult1 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by
            rw [norm_mul, norm_mul, mul_pow, mul_pow]
  have hpow : shiftedLogWeight ξ ^ δ = shiftedLogWeight ξ ^ (δ - 1) * shiftedLogWeight ξ := by
    rw [← Real.rpow_add_one hw_pos.ne', sub_add_cancel]
  have h1 : shiftedLogWeight ξ ^ δ * (2 * (‖(solMult0 t ξ : ℂ)‖ ^ 2 *
      ‖paperFourierLp n u₀ ξ‖ ^ 2)) ≤
      2 * (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u₀ ξ‖ ^ 2) := by
    have hnn : 0 ≤ 2 * (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u₀ ξ‖ ^ 2) :=
      mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg hw_pos.le δ) (sq_nonneg _))
    have hmul : shiftedLogWeight ξ ^ δ * (2 * (‖(solMult0 t ξ : ℂ)‖ ^ 2 *
        ‖paperFourierLp n u₀ ξ‖ ^ 2)) =
        ‖(solMult0 t ξ : ℂ)‖ ^ 2 *
          (2 * (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u₀ ξ‖ ^ 2)) := by
      ring
    rw [hmul]
    exact mul_le_of_le_one_left hnn hM0
  have h2 : shiftedLogWeight ξ ^ δ * (2 * (‖(solMult1 t ξ : ℂ)‖ ^ 2 *
      ‖paperFourierLp n u₁ ξ‖ ^ 2)) ≤
      C₁ * (shiftedLogWeight ξ ^ (δ - 1) * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by
    rw [hpow]
    have hmul : shiftedLogWeight ξ ^ (δ - 1) * shiftedLogWeight ξ *
        (2 * (‖(solMult1 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₁ ξ‖ ^ 2)) =
        2 * (shiftedLogWeight ξ * ‖(solMult1 t ξ : ℂ)‖ ^ 2) *
          (shiftedLogWeight ξ ^ (δ - 1) * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith)
      (mul_nonneg (Real.rpow_nonneg hw_pos.le (δ - 1)) (sq_nonneg _))
  calc
    shiftedLogWeight ξ ^ δ *
        ‖fourierSol (paperFourierLp n u₀ ξ) (paperFourierLp n u₁ ξ) t ξ‖ ^ 2
      ≤ shiftedLogWeight ξ ^ δ *
          (2 * (‖(solMult0 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₀ ξ‖ ^ 2) +
            2 * (‖(solMult1 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₁ ξ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hw_pos.le δ)
    _ = shiftedLogWeight ξ ^ δ * (2 * (‖(solMult0 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₀ ξ‖ ^ 2)) +
          shiftedLogWeight ξ ^ δ * (2 * (‖(solMult1 t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₁ ξ‖ ^ 2)) :=
          mul_add _ _ _
    _ ≤ 2 * (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u₀ ξ‖ ^ 2) +
          C₁ * (shiftedLogWeight ξ ^ (δ - 1) * ‖paperFourierLp n u₁ ξ‖ ^ 2) := add_le_add h1 h2

/-- Bounded operator $u_0 \mapsto \mathcal{F}^{-1}(M_0'(t,\xi)\hat{u}_0)$ from $Y^1$ to $L^2$. -/
def solOp0Deriv {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    YSpace n 1 →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  yWeightedMultiplierCLM 1 (fun ξ ↦ (solMult0Deriv t ξ : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_solMult0Deriv t)).aestronglyMeasurable
    1 zero_le_one
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul, ← Real.sqrt_eq_rpow]
      exact le_trans (abs_solMult0Deriv_le_sqrt_logWeight ht ξ)
        (Real.sqrt_le_sqrt (logWeight_le_shiftedLogWeight ξ)))

/-- Bounded operator $u_1 \mapsto \mathcal{F}^{-1}(M_1'(t,\xi)\hat{u}_1)$ on $L^2$. -/
def solOp1Deriv {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  fourierMulCLM (fun ξ ↦ (solMult1Deriv t ξ : ℂ)) 1 zero_le_one
    (Complex.continuous_ofReal.measurable.comp (measurable_solMult1Deriv t)).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_solMult1Deriv_le ht ξ)

/-- Time derivative `u_t(t, ·) ∈ L²(ℝⁿ)` of `plateSolution u₀ u₁` for `u₀ ∈ Y^1`, `u₁ ∈ L²`,
defined for `t ≥ 0`. -/
def plateSolutionDeriv {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  solOp0Deriv ht u₀ + solOp1Deriv ht u₁

/-- Almost-everywhere Fourier transform of `plateSolutionDeriv u₀ u₁ ht`. -/
theorem coeFn_paperFourierLp_plateSolutionDeriv {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(paperFourierLp n (plateSolutionDeriv u₀ u₁ ht)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) t ξ := by
  have hadd : (⇑(paperFourierLp n (plateSolutionDeriv u₀ u₁ ht)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ paperFourierLp n (solOp0Deriv ht u₀) ξ +
        paperFourierLp n (solOp1Deriv ht u₁) ξ := by
    unfold plateSolutionDeriv
    rw [map_add]
    exact Lp.coeFn_add _ _
  have h0 : (⇑(paperFourierLp n (solOp0Deriv ht u₀)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ (solMult0Deriv t ξ : ℂ) * paperFourierLp n u₀.toLp ξ :=
    coeFn_paperFourierLp_yWeightedMultiplierCLM _ zero_le_one _ u₀
  have h1 : (⇑(paperFourierLp n (solOp1Deriv ht u₁)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ (solMult1Deriv t ξ : ℂ) * paperFourierLp n u₁ ξ :=
    coeFn_paperFourierLp_fourierMulCLM zero_le_one _ _ u₁
  filter_upwards [hadd, h0, h1] with ξ ha hb hc
  rw [ha, hb, hc]
  rfl

/-- Initial velocity `plateSolutionDeriv u₀ u₁ le_rfl = u₁`. -/
@[simp, grind =]
theorem plateSolutionDeriv_zero {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    plateSolutionDeriv u₀ u₁ (le_refl 0) = u₁ := by
  apply (paperFourierLp n).injective
  apply Lp.ext
  filter_upwards [coeFn_paperFourierLp_plateSolutionDeriv u₀ u₁ (le_refl 0)] with ξ hξ
  rw [hξ, fourierSolDeriv_zero]

/-- `plateSolution u₀.toLp u₁ t` lies in `YSpace n 1` for `u₀ ∈ Y^1`, `u₁ ∈ L²`, `t ≥ 0`. -/
def plateSolutionY1 {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    YSpace n 1 :=
  ⟨plateSolution u₀.toLp u₁ t, memY_plateSolution ht u₀.memY (by simpa using memY_zero u₁)⟩

@[simp, grind =]
theorem plateSolutionY1_toLp {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (plateSolutionY1 u₀ u₁ ht).toLp = plateSolution u₀.toLp u₁ t :=
  rfl

/-- Total physical energy $E_u(t) = \frac{1}{2}(\|u_t(t)\|_{L^2}^2 + \|L^{1/2} u(t)\|_{L^2}^2)$
from `\eqref{energy}` (`main.tex:126`). -/
def plateEnergy {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) : ℝ :=
  (‖plateSolutionDeriv u₀ u₁ ht‖ ^ 2 +
    ‖logLaplacianSqrt (plateSolutionY1 u₀ u₁ ht)‖ ^ 2) / 2

/-- Initial energy formula `E_u(0) = (‖u₁‖² + ‖L^{1/2} u₀‖²) / 2`. -/
theorem plateEnergy_zero {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    plateEnergy u₀ u₁ (le_refl 0) = (‖u₁‖ ^ 2 + ‖logLaplacianSqrt u₀‖ ^ 2) / 2 := by
  unfold plateEnergy
  have h1 : plateSolutionY1 u₀ u₁ (le_refl 0) = u₀ := YSpace.ext (plateSolution_zero u₀.toLp u₁)
  rw [plateSolutionDeriv_zero, h1]

/-- Energy monotonicity for `plateSolution`: for all `0 ≤ s ≤ t`,
`plateEnergy u₀ u₁ ht ≤ plateEnergy u₀ u₁ hs`. -/
theorem plateEnergy_antitone {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    plateEnergy u₀ u₁ (le_trans hs hst) ≤ plateEnergy u₀ u₁ hs := by
  have ht : 0 ≤ t := le_trans hs hst
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  have hae : ∀ {τ : ℝ} (hτ : 0 ≤ τ),
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖paperFourierLp n (plateSolutionDeriv u₀ u₁ hτ) ξ‖ ^ 2 +
          ‖paperFourierLp n (logLaplacianSqrt (plateSolutionY1 u₀ u₁ hτ)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦
        ‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) τ ξ‖ ^ 2 +
          logWeight ξ *
            ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) τ ξ‖ ^ 2 := by
    intro τ hτ
    filter_upwards [coeFn_paperFourierLp_plateSolutionDeriv u₀ u₁ hτ,
      coeFn_paperFourierLp_logLaplacianSqrt (plateSolutionY1 u₀ u₁ hτ),
      coeFn_paperFourierLp_plateSolution u₀.toLp u₁ τ] with ξ hv hL hu
    rw [plateSolutionY1_toLp] at hL
    rw [hv, hL, hu, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (logWeight_nonneg ξ)]
  have hint : ∀ {τ : ℝ} (hτ : 0 ≤ τ), Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) τ ξ‖ ^ 2 +
        logWeight ξ *
          ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) τ ξ‖ ^ 2) := by
    intro τ hτ
    have h0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖paperFourierLp n (plateSolutionDeriv u₀ u₁ hτ) ξ‖ ^ 2 +
          ‖paperFourierLp n (logLaplacianSqrt (plateSolutionY1 u₀ u₁ hτ)) ξ‖ ^ 2) :=
      (integrable_norm_sq_lp (paperFourierLp n (plateSolutionDeriv u₀ u₁ hτ))).add
        (integrable_norm_sq_lp (paperFourierLp n (logLaplacianSqrt (plateSolutionY1 u₀ u₁ hτ))))
    exact h0.congr (hae hτ)
  have hrep : ∀ {τ : ℝ} (hτ : 0 ≤ τ),
      (2 * Real.pi) ^ n * (2 * plateEnergy u₀ u₁ hτ) =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) τ ξ‖ ^ 2 +
            logWeight ξ *
              ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) τ ξ‖ ^ 2) := by
    intro τ hτ
    unfold plateEnergy
    rw [mul_div_cancel₀ _ two_ne_zero, mul_add, ← integral_norm_sq_paperFourierLp,
      ← integral_norm_sq_paperFourierLp,
      ← integral_add (integrable_norm_sq_lp _) (integrable_norm_sq_lp _)]
    exact integral_congr_ae (hae hτ)
  have hle : (2 * Real.pi) ^ n * (2 * plateEnergy u₀ u₁ ht) ≤
      (2 * Real.pi) ^ n * (2 * plateEnergy u₀ u₁ hs) := by
    rw [hrep ht, hrep hs]
    refine integral_mono (hint ht) (hint hs) fun ξ ↦ ?_
    have hE := pointwiseEnergy_antitone (paperFourierLp n u₀.toLp ξ)
      (paperFourierLp n u₁ ξ) ξ hst
    dsimp only at hE
    have hw : (0 : ℝ) < shiftedLogWeight ξ / 2 := half_pos (shiftedLogWeight_pos ξ)
    have hmul_le : (shiftedLogWeight ξ / 2) *
        (‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) t ξ‖ ^ 2 +
          logWeight ξ *
            ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) t ξ‖ ^ 2) ≤
        (shiftedLogWeight ξ / 2) *
        (‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) s ξ‖ ^ 2 +
          logWeight ξ *
            ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁ ξ) s ξ‖ ^ 2) := by
      unfold pointwiseEnergy at hE
      linarith
    exact le_of_mul_le_mul_left hmul_le hw
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hle hpi) two_pos

/-- **Global energy inequality** `\eqref{energy}` (`main.tex:121-127`):
$E_u(t) \le E_u(0)$ for all $t \ge 0$ and $(u_0, u_1) \in Y^1 \times L^2(\mathbb{R}^n)$. -/
theorem plateEnergy_le_initial {n : ℕ} (u₀ : YSpace n 1)
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    plateEnergy u₀ u₁ ht ≤ plateEnergy u₀ u₁ (le_refl 0) :=
  plateEnergy_antitone u₀ u₁ (le_refl 0) ht

end Papers.arxiv_2104_08468
