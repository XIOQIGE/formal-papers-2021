module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Milano, "Complex Frequency",
   arXiv:2105.07769 (v1), https://arxiv.org/abs/2105.07769, DOI:
   https://doi.org/10.1109/TPWRS.2021.3107501. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2105_07769.ComplexPowerDynamics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Frequency: Special Load/Injection Cases and Decoupled Approximations

This module formalizes the three boundary-condition specializations of Milano's complex-frequency
equations (constant power injection, constant admittance load, and constant current injection),
the current-injection complex frequency analysis of Appendix B, and the decoupled matrix
decompositions ($\mathbf{B}', \mathbf{B}'', \mathbf{G}', \mathbf{G}''$).

## Main declarations

* `Papers.arxiv_2105_07769.constPower_angle_mag_balance` and
  `Papers.arxiv_2105_07769.constPower_complexFreq_eq`: constant complex power injection
  identities $\dot{\bar{s}}_h' = -\dot{\bar{s}}_h''$ and
  $-\bar{s}_{ho} \bar{\eta}_h = \sum_{k=1}^n \bar{s}_{hk} \bar{\eta}_k^*$.
* `Papers.arxiv_2105_07769.constAdmittance_power`,
  `Papers.arxiv_2105_07769.constAdmittance_complexFreq_eq`,
  `Papers.arxiv_2105_07769.constAdmittance_of_angle_mag`, and
  `Papers.arxiv_2105_07769.constAdmittance_divider`: constant admittance load equations and the
  generalized complex frequency divider
  $-(\bar{Y}_{h,\mathrm{tot}})^* v_h^2 \bar{\eta}_h^* =
  \sum_{k \neq h} \bar{s}_{hk} \bar{\eta}_k^*$.
* `Papers.arxiv_2105_07769.hasDerivAt_polarCurrent` and
  `Papers.arxiv_2105_07769.constPowerFactor_current_complexFreq`: current injection complex
  frequency $\bar{\xi}_h = \dot{\imath}_h / \imath_h + \jmath \dot{\beta}_h$ (Appendix B).
* `Papers.arxiv_2105_07769.constComplexCurrent_currentRate_eq`,
  `Papers.arxiv_2105_07769.constComplexCurrent_powerRate_eq`,
  `Papers.arxiv_2105_07769.constMagPowerFactor_current_eq`, and
  `Papers.arxiv_2105_07769.counterexample_eq_iconst4_iconst5`: constant complex current equations,
  the exact complex-frequency balance for constant-magnitude constant-power-factor currents, and a
  two-bus counterexample to the scalar real/imaginary split over complex branch currents.
* `Papers.arxiv_2105_07769.primeMatrix`, `Papers.arxiv_2105_07769.doublePrimeMatrix`,
  `Papers.arxiv_2105_07769.decoupled_angle_power_identities`,
  `Papers.arxiv_2105_07769.decoupled_mag_power_identities`, and
  `Papers.arxiv_2105_07769.counterexample_eq_pdot_app2`: decoupled network operator identities and
  a counterexample to the unnegated conductance sign in `eq:pdot:app2` and `eq:s1`.

## Source correspondence

Formalizes Section III-B (`sub:special`, equations `(42)`–`(57)` / `eq:pconst2`–`eq:iconst5`),
Section III-C (`sub:simple`, equations `(58)`–`(66)` / `eq:shk:app`–`eq:s1`), and Appendix B
(`app:idot`, equations `(84)`–`(85)` / `eq:ihdot`–`eq:psidot`) of Federico Milano,
*Complex Frequency*, `arXiv:2105.07769v1` (`freqcomplex.tex`, lines 1020–1369, 2098–2147).

## Formalization Notes

1. In `freqcomplex.tex` (Section III-B, equations `(56)` / `eq:iconst4` and `(57)` / `eq:iconst5`,
   lines 1212–1233), separating $\dot{\bar{\imath}}_h = \sum_{k=1}^n \bar{\imath}_{hk} (\varrho_k +
   \jmath \omega_k)$ into $\dot{\bar{\imath}}_h = \jmath \sum_k \bar{\imath}_{hk} \omega_k$ and
   $0 = \sum_k \bar{\imath}_{hk} \varrho_k$ treats the branch currents $\bar{\imath}_{hk}$ as real
   scalars; for $\bar{\imath}_{hk} \in \mathbb{C}$, `counterexample_eq_iconst4_iconst5` exhibits a
   two-bus trajectory satisfying all standing assumptions where both `(56)` and `(57)` fail, while
   `constMagPowerFactor_current_eq` proves the exact identity
   $\jmath \omega_h \bar{\imath}_h = \sum_{k=1}^n \bar{\imath}_{hk} \bar{\eta}_k$.
2. In `freqcomplex.tex` (Section III-C, equations `(65)` / `eq:pdot:app2` and `(66)` / `eq:s1`,
   lines 1337–1368), under the flat-start approximation $\bar{s}_{hk} = \bar{Y}_{hk}^* = G_{hk} -
   \jmath B_{hk}$ and $\bar{s}_h = \bar{Y}_{hh}^*$ with $G''_{hh} = -2G_{hh}$ and $G''_{hk} =
   -G_{hk}$ ($k \neq h$), the active radial power-rate component is $\dot{p}_h'' = 2G_{hh}\varrho_h
   + \sum_{k \neq h} G_{hk}\varrho_k = -(\mathbf{G}'' \boldsymbol{\varrho})_h$, so
   $\dot{\bar{\boldsymbol{s}}}'' = -\bar{\mathbf{Y}}''^* \boldsymbol{\varrho}$ rather than
   $\mathbf{G}'' \boldsymbol{\varrho}$ and $\bar{\mathbf{Y}}'' \boldsymbol{\varrho}$.
   `counterexample_eq_pdot_app2` verifies this sign discrepancy and
   `decoupled_mag_power_identities` records the exact identities.
-/

public section

namespace Papers.arxiv_2105_07769

open Complex Real Matrix Finset

/-! ### Constant Power Injection -/

/-- For a constant power injection ($\dot{\bar{s}}_h = 0$), the angular and magnitude power-rate
components cancel: $\dot{\bar{s}}_h' = -\dot{\bar{s}}_h''$. -/
theorem constPower_angle_mag_balance {n : ℕ} {s s' : Fin n → ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ} {ρ ω : Fin n → ℝ} (h : Fin n)
    (hsplit : s' = anglePowerRate s S ω + magPowerRate s S ρ)
    (hconst : s' h = 0) :
    anglePowerRate s S ω h = -magPowerRate s S ρ h ∧
      Complex.I * s h * (ω h : ℂ) - Complex.I * (S *ᵥ fun k ↦ (ω k : ℂ)) h =
        -(s h * (ρ h : ℂ)) - (S *ᵥ fun k ↦ (ρ k : ℂ)) h := by
  have h0 := congr_fun hsplit h
  rw [hconst, Pi.add_apply] at h0
  have h1 : anglePowerRate s S ω h = -magPowerRate s S ρ h := eq_neg_of_add_eq_zero_left h0.symm
  refine ⟨h1, ?_⟩
  rw [anglePowerRate_def, magPowerRate_def] at h1
  simpa [sub_eq_add_neg, add_comm, add_left_comm] using h1

/-- Constant power injection complex frequency equation
$-\bar{s}_{ho} \bar{\eta}_h = \sum_{k=1}^n \bar{s}_{hk} \bar{\eta}_k^*$ when
$\dot{\bar{s}}_h = 0$. -/
theorem constPower_complexFreq_eq {n : ℕ} {s s' η : Fin n → ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ} (h : Fin n)
    (hmaster : s' - hadamardVec s η = S *ᵥ star η)
    (hconst : s' h = 0) :
    -(s h * η h) = ∑ k : Fin n, S h k * star (η k) := by
  have h0 := congr_fun hmaster h
  simp only [Pi.sub_apply, hconst, zero_sub, hadamardVec_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply] at h0
  exact h0

/-! ### Constant Admittance Load -/

/-- Complex power consumption $\bar{s}_h = \bar{v}_h \bar{\imath}_h^* = -\bar{Y}_{ho}^* v_h^2$
of a constant admittance load $\bar{\imath}_h = -\bar{Y}_{ho} \bar{v}_h$. -/
theorem constAdmittance_power (Yho : ℂ) (vh θh : ℝ) :
    polarVoltage vh θh * star (-(Yho * polarVoltage vh θh)) =
      -star Yho * ((vh ^ 2 : ℝ) : ℂ) := by
  have htrig : ((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * Complex.I) *
      ((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * -Complex.I) = 1 := by
    have h1 : ((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * Complex.I) *
        ((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * -Complex.I) =
        ((Real.cos θh ^ 2 + Real.sin θh ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring_nf
      simp [Complex.I_sq]
    rw [h1, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  simp only [polarVoltage_def, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal,
    map_add, map_mul, Complex.conj_I]
  calc (vh : ℂ) * ((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * Complex.I) *
        -(((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * -Complex.I) * (vh : ℂ) *
          starRingEnd ℂ Yho)
      = -starRingEnd ℂ Yho * ((vh : ℂ) * (vh : ℂ)) *
          (((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * Complex.I) *
            ((Real.cos θh : ℂ) + (Real.sin θh : ℂ) * -Complex.I)) := by ring
    _ = -starRingEnd ℂ Yho * ((vh ^ 2 : ℝ) : ℂ) := by
          rw [htrig, mul_one, ← sq, Complex.ofReal_pow]

/-- Constant admittance load complex-frequency balance
$-\bar{Y}_{ho}^* v_h^2 \bar{\eta}_h^* = \sum_{k=1}^n \bar{s}_{hk} \bar{\eta}_k^*$. -/
theorem constAdmittance_complexFreq_eq {n : ℕ} (Yho : ℂ) (vh θh : ℝ)
    {i' η : Fin n → ℂ} {S : Matrix (Fin n) (Fin n) ℂ} (h : Fin n)
    (hi' : i' h = -(Yho * (polarVoltage vh θh * η h)))
    (halt : polarVoltage vh θh * star (i' h) = (S *ᵥ star η) h) :
    -star Yho * ((vh ^ 2 : ℝ) : ℂ) * star (η h) = ∑ k : Fin n, S h k * star (η k) := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply] at halt
  rw [← halt, hi', star_neg, star_mul, star_mul]
  have hp := constAdmittance_power Yho vh θh
  simp only [star_neg, star_mul] at hp
  rw [← hp]
  ring

/-- Recombination of the separate angular-frequency and radial-rate balances of a constant
admittance load into the conjugate complex-frequency balance. -/
theorem constAdmittance_of_angle_mag {n : ℕ} (Yho : ℂ) (vh : ℝ)
    {S : Matrix (Fin n) (Fin n) ℂ} {ρ ω : Fin n → ℝ} (h : Fin n)
    (hang : -star Yho * ((vh ^ 2 : ℝ) : ℂ) * (ω h : ℂ) = ∑ k : Fin n, S h k * (ω k : ℂ))
    (hmag : -star Yho * ((vh ^ 2 : ℝ) : ℂ) * (ρ h : ℂ) = ∑ k : Fin n, S h k * (ρ k : ℂ)) :
    -star Yho * ((vh ^ 2 : ℝ) : ℂ) * star (complexFreq (ρ h) (ω h)) =
      ∑ k : Fin n, S h k * star (complexFreq (ρ k) (ω k)) := by
  simp only [complexFreq_def, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  have h1 : -star Yho * ((vh ^ 2 : ℝ) : ℂ) * ((ρ h : ℂ) + -Complex.I * (ω h : ℂ)) =
      (-star Yho * ((vh ^ 2 : ℝ) : ℂ) * (ρ h : ℂ)) -
        Complex.I * (-star Yho * ((vh ^ 2 : ℝ) : ℂ) * (ω h : ℂ)) := by ring
  simp only [Complex.star_def] at h1 hmag hang
  rw [h1, hmag, hang, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Generalized complex frequency divider formula
$-(\bar{Y}_{h,\mathrm{tot}})^* v_h^2 \bar{\eta}_h^* =
\sum_{k \neq h} \bar{s}_{hk} \bar{\eta}_k^*$ where
$\bar{Y}_{h,\mathrm{tot}} = \bar{Y}_{ho} + \bar{Y}_{hh}$. -/
theorem constAdmittance_divider {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (Yho : ℂ)
    (vh : ℝ) {η : Fin n → ℂ} {S : Matrix (Fin n) (Fin n) ℂ} (h : Fin n)
    (hdiag : S h h = star (Y h h) * ((vh ^ 2 : ℝ) : ℂ))
    (heq : -star Yho * ((vh ^ 2 : ℝ) : ℂ) * star (η h) =
      ∑ k : Fin n, S h k * star (η k)) :
    -star (Yho + Y h h) * ((vh ^ 2 : ℝ) : ℂ) * star (η h) =
      ∑ k ∈ Finset.univ.erase h, S h k * star (η k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), hdiag] at heq
  rw [star_add]
  linear_combination heq

/-! ### Current Injection Complex Frequency -/

/-- Derivative of a polar current injection $\bar{\imath}_h(t) = \imath_h(t) \angle \beta_h(t)$:
$\dot{\bar{\imath}}_h = \bar{\imath}_h \bar{\xi}_h$ with
$\bar{\xi}_h = \dot{\imath}_h / \imath_h + \jmath \dot{\beta}_h$. -/
theorem hasDerivAt_polarCurrent {imag β : ℝ → ℝ} {imag' β' t : ℝ}
    (hi : HasDerivAt imag imag' t) (hβ : HasDerivAt β β' t) (hi0 : imag t ≠ 0) :
    HasDerivAt (fun s ↦ polarVoltage (imag s) (β s))
      (polarVoltage (imag t) (β t) * complexFreqOfDeriv (imag t) imag' β') t :=
  hasDerivAt_polarVoltage hi hβ hi0

/-- For a constant power-factor injection $\beta_h(t) = \theta_h(t) + \varphi_{ho}$ with constant
magnitude ($\dot{\imath}_h = 0$), the current complex frequency reduces to
$\bar{\xi}_h = \jmath \omega_h$; for a constant admittance $\bar{\imath}_h =
-\bar{Y}_{ho} \bar{v}_h$, $\bar{\xi}_h = \bar{\eta}_h$. -/
theorem constPowerFactor_current_complexFreq {v θ : ℝ → ℝ} {v' θ' t : ℝ}
    (hv : HasDerivAt v v' t) (hθ : HasDerivAt θ θ' t) (hv0 : v t ≠ 0)
    (imag₀ φ₀ : ℝ) (hi0 : imag₀ ≠ 0) (Yho : ℂ) :
    HasDerivAt (fun s ↦ polarVoltage imag₀ (θ s + φ₀))
      (polarVoltage imag₀ (θ t + φ₀) * complexFreq 0 θ') t ∧
    HasDerivAt (fun s ↦ -(Yho * polarVoltage (v s) (θ s)))
      (-(Yho * polarVoltage (v t) (θ t)) * complexFreqOfDeriv (v t) v' θ') t := by
  refine ⟨?_, ?_⟩
  · have hβ : HasDerivAt (fun s ↦ θ s + φ₀) θ' t := by
      simpa using hθ.add_const φ₀
    have hc := hasDerivAt_polarCurrent (hasDerivAt_const t imag₀) hβ hi0
    convert hc using 2
    simp [complexFreqOfDeriv_def]
  · have hv' := hasDerivAt_polarVoltage hv hθ hv0
    convert (hv'.const_mul Yho).neg using 1
    ring

/-! ### Constant Current Injection -/

/-- Constant complex current injection ($\dot{\bar{\imath}}_h = 0$):
$0 = \sum_{k=1}^n \bar{\imath}_{hk} \bar{\eta}_k$. -/
theorem constComplexCurrent_currentRate_eq {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v_vec η i' : Fin n → ℂ) (h : Fin n)
    (hi : i' = currentRateMatrix Y v_vec *ᵥ η)
    (hconst : i' h = 0) :
    ∑ k : Fin n, Y h k * v_vec k * η k = 0 := by
  have h0 := congr_fun hi h
  rw [hconst, currentRateMatrix_def, ← Matrix.mulVec_mulVec,
    ← hadamardVec_eq_diagonal_mulVec] at h0
  simpa [Matrix.mulVec, dotProduct, hadamardVec_apply, mul_assoc] using h0.symm

/-- Constant complex current injection ($\dot{\bar{\imath}}_h = 0$):
$0 = \sum_{k=1}^n \bar{s}_{hk} \bar{\eta}_k^*$. -/
theorem constComplexCurrent_powerRate_eq {n : ℕ} {v_vec i' η : Fin n → ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ} (h : Fin n)
    (halt : hadamardVec v_vec (star i') = S *ᵥ star η)
    (hconst : i' h = 0) :
    ∑ k : Fin n, S h k * star (η k) = 0 := by
  have h0 := congr_fun halt h
  simp only [hadamardVec_apply, Pi.star_apply, hconst, star_zero, mul_zero,
    Matrix.mulVec, dotProduct] at h0
  exact h0.symm

/-- Exact current-derivative balance for a constant-magnitude, constant-power-factor current
injection ($\dot{\bar{\imath}}_h = \jmath \omega_h \bar{\imath}_h$):
$\jmath \omega_h \bar{\imath}_h = \sum_{k=1}^n \bar{\imath}_{hk} \bar{\eta}_k$, and for
$\bar{\imath}_h \neq 0$,
$\jmath \omega_h = \sum_{k=1}^n (\bar{\imath}_{hk} / \bar{\imath}_h) \bar{\eta}_k$. -/
theorem constMagPowerFactor_current_eq {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v_vec i' : Fin n → ℂ) (ρ ω : Fin n → ℝ) (h : Fin n) (ih : ℂ)
    (hi : i' = currentRateMatrix Y v_vec *ᵥ fun k ↦ complexFreq (ρ k) (ω k))
    (hpf : i' h = Complex.I * (ω h : ℂ) * ih) :
    Complex.I * (ω h : ℂ) * ih =
      (∑ k : Fin n, Y h k * v_vec k * (ρ k : ℂ)) +
        Complex.I * ∑ k : Fin n, Y h k * v_vec k * (ω k : ℂ) ∧
    (ih ≠ 0 → Complex.I * (ω h : ℂ) =
      ∑ k : Fin n, ((Y h k * v_vec k) / ih) * complexFreq (ρ k) (ω k)) := by
  have h0 := congr_fun hi h
  rw [hpf, currentRateMatrix_def, ← Matrix.mulVec_mulVec,
    ← hadamardVec_eq_diagonal_mulVec] at h0
  simp only [Matrix.mulVec, dotProduct, hadamardVec_apply, complexFreq_def] at h0
  refine ⟨?_, ?_⟩
  · rw [h0, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · intro hih
    calc Complex.I * (ω h : ℂ)
        = (Complex.I * (ω h : ℂ) * ih) / ih := by
          rw [mul_div_cancel_right₀ _ hih]
      _ = (∑ k : Fin n, Y h k * v_vec k * ((ρ k : ℂ) + (ω k : ℂ) * Complex.I)) / ih := by
          rw [h0]
          refine congr_arg (· / ih) (Finset.sum_congr rfl fun k _ ↦ ?_)
          ring
      _ = ∑ k : Fin n, ((Y h k * v_vec k) / ih) * ((ρ k : ℂ) + (ω k : ℂ) * Complex.I) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring

/-- Two-bus counterexample showing that for complex branch currents $\bar{\imath}_{hk} \in
\mathbb{C}$, constant current magnitude $\imath_2 = 1$ and constant power-factor angle
$\varphi_{2o} = -\pi/2$ ($\dot{\imath}_2 = 0$, $\omega_2 = 0$) do not imply
$\sum_{k=1}^2 \bar{\imath}_{2k} \varrho_k = 0$ or
$\omega_2 = \sum_{k=1}^2 (\bar{\imath}_{2k} / \bar{\imath}_2) \omega_k$: with $\bar{Y}_{21} = 1$,
$\bar{Y}_{22} = -1$, $\bar{v}_1(t) = \sqrt{1+t^2}\,e^{\jmath \arctan t} = 1 + \jmath t$, and
$\bar{v}_2(t) = t\,e^{\jmath \pi/2} = \jmath t$ ($t > 0$), we have $\bar{\imath}_2(t) \equiv 1$,
yet at $t = 1$ both quantities are nonzero. -/
theorem counterexample_eq_iconst4_iconst5 :
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 1 then (if j = 0 then 1 else -1) else 0
    let v : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then Real.sqrt (1 + t ^ 2) else t
    let θ : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then Real.arctan t else Real.pi / 2
    let v' : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / Real.sqrt 2 else 1
    let θ' : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let ρ : Fin 2 → ℝ := fun i ↦ v' i / v i 1
    let ω : Fin 2 → ℝ := θ'
    (∀ i, 0 < v i 1) ∧
    (∀ i, HasDerivAt (v i) (v' i) 1) ∧
    (∀ i, HasDerivAt (θ i) (θ' i) 1) ∧
    (∀ t > 0, (Y *ᵥ busVoltage (fun i ↦ v i t) (fun i ↦ θ i t)) 1 = 1) ∧
    (∑ k : Fin 2, Y 1 k * busVoltage (fun i ↦ v i 1) (fun i ↦ θ i 1) k * (ρ k : ℂ)) ≠ 0 ∧
    -(Complex.I * ((ω 1 : ℂ) -
        ∑ k : Fin 2, ((Y 1 k * busVoltage (fun i ↦ v i 1) (fun i ↦ θ i 1) k) / 1) *
          (ω k : ℂ))) ≠ 0 := by
  intro Y v θ v' θ' ρ ω
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hv1_val : v 0 1 = Real.sqrt 2 := by
    simp only [v, ↓reduceIte]
    norm_num
  have hv2_val : v 1 1 = 1 := by simp [v]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 < v 0 1; rw [hv1_val]; positivity
    · change 0 < v 1 1; rw [hv2_val]; norm_num
  · intro i
    fin_cases i
    · change HasDerivAt (v 0) (v' 0) 1
      simp only [v, v', ↓reduceIte]
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * (1 : ℝ)) 1 := by
        simpa using ((hasDerivAt_pow 2 (1 : ℝ)).const_add (1 : ℝ))
      have hpos : (1 : ℝ) + 1 ^ 2 ≠ 0 := by norm_num
      convert (Real.hasDerivAt_sqrt hpos).comp (1 : ℝ) hpoly using 1
      · rfl
      · have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
        rw [h2]
        field_simp [hsq2]
    · change HasDerivAt (v 1) (v' 1) 1
      simp only [v, v', Fin.reduceEq, ↓reduceIte]
      exact hasDerivAt_id 1
  · intro i
    fin_cases i
    · change HasDerivAt (θ 0) (θ' 0) 1
      simp only [θ, θ', ↓reduceIte]
      convert Real.hasDerivAt_arctan 1 using 1
      norm_num
    · change HasDerivAt (θ 1) (θ' 1) 1
      simp only [θ, θ', Fin.reduceEq, ↓reduceIte]
      exact hasDerivAt_const 1 (Real.pi / 2)
  · intro t ht
    simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.reduceEq, ↓reduceIte, busVoltage_apply, polarVoltage_def, v, θ]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hcos : Real.cos (Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) := Real.cos_arctan t
    have hsin : Real.sin (Real.arctan t) = t / Real.sqrt (1 + t ^ 2) := Real.sin_arctan t
    rw [hcos, hsin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply Complex.ext <;> simp
    · field_simp [hsq]
    · field_simp [hsq]
      ring
  · have hθ0 : θ 0 1 = Real.pi / 4 := by simp [θ, Real.arctan_one]
    have hθ1 : θ 1 1 = Real.pi / 2 := by simp [θ]
    simp only [Y, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Fin.reduceEq,
      busVoltage_apply, polarVoltage_def, ρ, v', hv1_val, hv2_val, hθ0, hθ1,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
    intro hcontra
    have hre := congr_arg Complex.re hcontra
    simp at hre
  · have hθ0 : θ 0 1 = Real.pi / 4 := by simp [θ, Real.arctan_one]
    have hθ1 : θ 1 1 = Real.pi / 2 := by simp [θ]
    simp only [Y, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Fin.reduceEq,
      busVoltage_apply, polarVoltage_def, ω, θ', hv1_val, hv2_val, hθ0, hθ1,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two,
      div_one]
    intro hcontra
    have him := congr_arg Complex.im hcontra
    simp at him

/-! ### Decoupled Network Matrix Decompositions -/

/-- Decoupled angle-sensitivity matrix $\mathbf{M}'$ with $M'_{hh} = \sum_{k \neq h} M_{hk}$ and
$M'_{hk} = -M_{hk}$ for $h \neq k$. -/
@[expose] noncomputable def primeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun h k ↦ if h = k then ∑ j ∈ Finset.univ.erase h, M h j else -M h k

/-- Unfolding lemma for `primeMatrix`. -/
theorem primeMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    primeMatrix M =
      Matrix.of fun h k ↦ if h = k then ∑ j ∈ Finset.univ.erase h, M h j else -M h k :=
  rfl

/-- Decoupled magnitude-sensitivity matrix $\mathbf{M}''$ with $M''_{hh} = -2 M_{hh}$ and
$M''_{hk} = -M_{hk}$ for $h \neq k$. -/
@[expose] noncomputable def doublePrimeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun h k ↦ if h = k then -2 * M h h else -M h k

/-- Unfolding lemma for `doublePrimeMatrix`. -/
theorem doublePrimeMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    doublePrimeMatrix M =
      Matrix.of fun h k ↦ if h = k then -2 * M h h else -M h k :=
  rfl

/-- Decoupled angular power-rate identities $\dot{\mathbf{p}}' = \mathbf{B}' \boldsymbol{\omega}$,
$\dot{\mathbf{q}}' = \mathbf{G}' \boldsymbol{\omega}$, and
$\dot{\bar{\boldsymbol{s}}}' = \jmath \bar{\mathbf{Y}}'^* \boldsymbol{\omega}$ under the flat-start
approximation $\bar{s}_{hk} = \bar{Y}_{hk}^* = G_{hk} - \jmath B_{hk}$ and
$\bar{s}_h = \sum_{k=1}^n \bar{Y}_{hk}^*$. -/
theorem decoupled_angle_power_identities {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (ω : Fin n → ℝ) (h : Fin n) :
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (Y i j).re
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (Y i j).im
    let S_app : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ star (Y i j)
    let s_app : Fin n → ℂ := fun i ↦ ∑ k : Fin n, S_app i k
    let Y_prime : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j ↦ (primeMatrix G i j : ℂ) + (primeMatrix B i j : ℂ) * Complex.I
    (anglePowerRate s_app S_app ω h).re = (primeMatrix B *ᵥ ω) h ∧
    (anglePowerRate s_app S_app ω h).im = (primeMatrix G *ᵥ ω) h ∧
    anglePowerRate s_app S_app ω h =
      Complex.I * ((Matrix.of fun i j ↦ star (Y_prime i j)) *ᵥ fun k ↦ (ω k : ℂ)) h := by
  intro G B S_app s_app Y_prime
  have hsum : anglePowerRate s_app S_app ω h =
      Complex.I * ∑ k ∈ Finset.univ.erase h, star (Y h k) * ((ω h : ℂ) - (ω k : ℂ)) := by
    rw [anglePowerRate_apply (fun i ↦ rfl) ω h,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    simp [S_app]
  have hre : (anglePowerRate s_app S_app ω h).re = (primeMatrix B *ᵥ ω) h := by
    rw [hsum, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub, Complex.im_sum]
    rw [Matrix.mulVec, dotProduct, primeMatrix_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    simp only [Matrix.of_apply, ↓reduceIte, B, Finset.sum_mul, one_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : h ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp only [hne, ↓reduceIte, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (anglePowerRate s_app S_app ω h).im = (primeMatrix G *ᵥ ω) h := by
    rw [hsum, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add,
      Complex.re_sum]
    rw [Matrix.mulVec, dotProduct, primeMatrix_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    simp only [Matrix.of_apply, ↓reduceIte, G, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : h ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp only [hne, ↓reduceIte, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨hre, him, ?_⟩
  apply Complex.ext
  · rw [hre, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Y_prime, Complex.im_sum,
      Complex.mul_im, Complex.star_def, map_add, map_mul, Complex.add_im, Complex.neg_im,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im]
    rw [one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · rw [him, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Y_prime, Complex.re_sum,
      Complex.mul_re, Complex.star_def, map_add, map_mul, Complex.add_re, Complex.neg_re,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Decoupled voltage-magnitude power-rate identities
$\dot{\mathbf{q}}'' = \mathbf{B}'' \boldsymbol{\varrho}$,
$\dot{\mathbf{p}}'' = -\mathbf{G}'' \boldsymbol{\varrho}$, and
$\dot{\bar{\boldsymbol{s}}}'' = -\bar{\mathbf{Y}}''^* \boldsymbol{\varrho}$ under
$\bar{s}_{hk} = \bar{Y}_{hk}^*$ and $\bar{s}_h = \bar{Y}_{hh}^*$. -/
theorem decoupled_mag_power_identities {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (ρ : Fin n → ℝ) (h : Fin n) :
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (Y i j).re
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (Y i j).im
    let S_app : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ star (Y i j)
    let s_diag : Fin n → ℂ := fun i ↦ star (Y i i)
    let Y_doublePrime : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j ↦
        (doublePrimeMatrix G i j : ℂ) + (doublePrimeMatrix B i j : ℂ) * Complex.I
    (magPowerRate s_diag S_app ρ h).im = (doublePrimeMatrix B *ᵥ ρ) h ∧
    (magPowerRate s_diag S_app ρ h).re = -(doublePrimeMatrix G *ᵥ ρ) h ∧
    magPowerRate s_diag S_app ρ h =
      -((Matrix.of fun i j ↦ star (Y_doublePrime i j)) *ᵥ fun k ↦ (ρ k : ℂ)) h := by
  intro G B S_app s_diag Y_doublePrime
  have him : (magPowerRate s_diag S_app ρ h).im = (doublePrimeMatrix B *ᵥ ρ) h := by
    simp only [magPowerRate_def, Matrix.mulVec, dotProduct, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.im_sum, doublePrimeMatrix_def,
      Matrix.of_apply, B, S_app, s_diag, Complex.star_def, Complex.conj_im, mul_zero, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    simp only [↓reduceIte]
    have hrest : (∑ k ∈ Finset.univ.erase h, -(Y h k).im * ρ k) =
        ∑ k ∈ Finset.univ.erase h, (if h = k then -2 * (Y h h).im else -(Y h k).im) * ρ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : h ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp [hne]
    rw [hrest]
    ring
  have hre : (magPowerRate s_diag S_app ρ h).re = -(doublePrimeMatrix G *ᵥ ρ) h := by
    simp only [magPowerRate_def, Matrix.mulVec, dotProduct, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, doublePrimeMatrix_def,
      Matrix.of_apply, G, S_app, s_diag, Complex.star_def, Complex.conj_re, mul_zero, sub_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
    simp only [↓reduceIte]
    have hrest : (∑ k ∈ Finset.univ.erase h, (Y h k).re * ρ k) =
        -(∑ k ∈ Finset.univ.erase h,
          (if h = k then -2 * (Y h h).re else -(Y h k).re) * ρ k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : h ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp [hne]
    rw [hrest]
    ring
  refine ⟨him, hre, ?_⟩
  apply Complex.ext
  · rw [hre]
    simp [Matrix.mulVec, dotProduct, Y_doublePrime]
  · rw [him]
    simp [Matrix.mulVec, dotProduct, Y_doublePrime]

/-- Two-bus resistive-network counterexample showing that under $\bar{s}_{hk} = \bar{Y}_{hk}^*$,
$\bar{s}_h = \bar{Y}_{hh}^*$, and $G''_{hh} = -2 G_{hh}$, $G''_{hk} = -G_{hk}$ ($k \neq h$),
neither $\dot{\mathbf{p}}'' = \mathbf{G}'' \boldsymbol{\varrho}$ nor
$\dot{\bar{\boldsymbol{s}}}'' = \bar{\mathbf{Y}}'' \boldsymbol{\varrho}$ holds: for
$\bar{\mathbf{Y}} = \begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}$ and
$\boldsymbol{\varrho} = [1, 0]^T$, we have $\dot{p}_1'' = 2 \neq -2 =
(\mathbf{G}'' \boldsymbol{\varrho})_1$ and $\dot{\bar{s}}_1'' = 2 \neq -2 =
(\bar{\mathbf{Y}}'' \boldsymbol{\varrho})_1$. -/
theorem counterexample_eq_pdot_app2 :
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 1 else -1
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (Y i j).re
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (Y i j).im
    let S_app : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ star (Y i j)
    let s_diag : Fin 2 → ℂ := fun i ↦ star (Y i i)
    let Y_doublePrime : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        (doublePrimeMatrix G i j : ℂ) + (doublePrimeMatrix B i j : ℂ) * Complex.I
    let ρ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (magPowerRate s_diag S_app ρ 0).re ≠ (doublePrimeMatrix G *ᵥ ρ) 0 ∧
    magPowerRate s_diag S_app ρ 0 ≠ (Y_doublePrime *ᵥ fun k ↦ (ρ k : ℂ)) 0 := by
  intro Y G B S_app s_diag Y_doublePrime ρ
  refine ⟨?_, ?_⟩
  · simp [magPowerRate_def, doublePrimeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Y, G, S_app, s_diag, ρ]
    norm_num
  · intro hcontra
    have hre := congr_arg Complex.re hcontra
    simp [magPowerRate_def, doublePrimeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Y, G, B, S_app, s_diag, Y_doublePrime, ρ] at hre
    norm_num at hre

end Papers.arxiv_2105_07769
