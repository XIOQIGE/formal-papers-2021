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

public import Papers.arxiv_2105_07769.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Ring

/-!
# Complex Frequency: Complex Power and Current Differential Equations

This module formalizes the core differential calculus derivations of Milano's complex-frequency
framework: the logarithmic derivative identity for polar Park voltage phasors, the master
differential equation linking complex power rates of change to complex frequencies, the
angle/magnitude splitting of complex power variations, and the equivalent current-injection
formulations.

## Main declarations

* `Papers.arxiv_2105_07769.hasDerivAt_polarVoltage` and
  `Papers.arxiv_2105_07769.hasDerivAt_busVoltage`: the polar voltage derivative identities
  $\dot{\bar{v}}_h = \bar{v}_h \bar{\eta}_h$ and
  $\dot{\bar{\boldsymbol{v}}} = \bar{\boldsymbol{v}} \circ \bar{\boldsymbol{\eta}}$.
* `Papers.arxiv_2105_07769.hasDerivAt_branchPower`,
  `Papers.arxiv_2105_07769.hasDerivAt_busComplexPower`, and
  `Papers.arxiv_2105_07769.busComplexPower_master_eq`: the master complex power differential
  equation $\dot{\bar{\boldsymbol{s}}} - \bar{\boldsymbol{s}} \circ \bar{\boldsymbol{\eta}} =
  \bar{\mathbf{S}} \bar{\boldsymbol{\eta}}^*$.
* `Papers.arxiv_2105_07769.anglePowerRate`, `Papers.arxiv_2105_07769.magPowerRate`,
  `Papers.arxiv_2105_07769.powerRate_split`, `Papers.arxiv_2105_07769.anglePowerRate_apply`,
  and `Papers.arxiv_2105_07769.magPowerRate_apply`: decomposition
  $\dot{\bar{\boldsymbol{s}}} = \dot{\bar{\boldsymbol{s}}}' + \dot{\bar{\boldsymbol{s}}}''$
  into angular-frequency differences $\omega_h - \omega_k$ and radial-rate sums
  $\varrho_h + \varrho_k$.
* `Papers.arxiv_2105_07769.currentRateMatrix`,
  `Papers.arxiv_2105_07769.hasDerivAt_hadamard_conj`,
  `Papers.arxiv_2105_07769.voltage_hadamard_conj_currentRate`,
  `Papers.arxiv_2105_07769.hasDerivAt_busCurrent`, and
  `Papers.arxiv_2105_07769.master_eq_of_currentRate`: equivalent current-derivative formulations
  $\bar{\boldsymbol{v}} \circ \dot{\bar{\boldsymbol{\imath}}}^* =
  \bar{\mathbf{S}} \bar{\boldsymbol{\eta}}^*$ and
  $\dot{\bar{\boldsymbol{\imath}}} = \bar{\mathbf{I}} \bar{\boldsymbol{\eta}}$ and their
  converse equivalence with the master power equation.

## Source correspondence

Formalizes Section III (`sec:derivation`, equations `(30)`–`(32)` / `eq:dsh`–`eq:sdot` and
`(35)`–`(36)` / `eq:sdot2`–`eq:sdot3`), Section III-A (`sub:alternative`, equations `(37)`–`(41)` /
`eq:vdot`–`eq:idot` and the converse derivation), Section IV-A (`sub:ratio`, equation `(67)` /
`eq:sdot2bis`), and Appendix A (`app:vdot`) of Federico Milano, *Complex Frequency*,
`arXiv:2105.07769v1` (`freqcomplex.tex`, lines 803–1005, 1450–1461, 2072–2095).

## Formalization Notes

None for the equations formalized in this module.
-/

public section

namespace Papers.arxiv_2105_07769

open Complex Real Matrix Finset

/-! ### Voltage Time-Derivative Identity -/

private lemma hasDerivAt_unitPhasor {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ (Real.cos (θ s) : ℂ) + (Real.sin (θ s) : ℂ) * Complex.I)
      (((Real.cos (θ t) : ℂ) + (Real.sin (θ t) : ℂ) * Complex.I) * ((θ' : ℂ) * Complex.I)) t := by
  have hcos : HasDerivAt (fun s ↦ (Real.cos (θ s) : ℂ))
      (((-Real.sin (θ t) * θ' : ℝ) : ℂ)) t :=
    (Real.hasDerivAt_cos (θ t) |>.comp t hθ).ofReal_comp
  have hsin : HasDerivAt (fun s ↦ (Real.sin (θ s) : ℂ) * Complex.I)
      (((Real.cos (θ t) * θ' : ℝ) : ℂ) * Complex.I) t :=
    ((Real.hasDerivAt_sin (θ t) |>.comp t hθ).ofReal_comp).mul_const Complex.I
  convert hcos.add hsin using 1
  apply Complex.ext <;> simp

/-- Time derivative of a polar Park voltage $\bar{v}_h(t) = v_h(t)(\cos \theta_h(t) +
\jmath \sin \theta_h(t))$ for $v_h(t) \neq 0$:
$\dot{\bar{v}}_h(t) = \bar{v}_h(t) \bar{\eta}_h(t)$. -/
theorem hasDerivAt_polarVoltage {v θ : ℝ → ℝ} {v' θ' t : ℝ}
    (hv : HasDerivAt v v' t) (hθ : HasDerivAt θ θ' t) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ polarVoltage (v s) (θ s))
      (polarVoltage (v t) (θ t) * complexFreqOfDeriv (v t) v' θ') t := by
  have hvc : HasDerivAt (fun s ↦ (v s : ℂ)) (v' : ℂ) t := hv.ofReal_comp
  have hu := hasDerivAt_unitPhasor hθ
  convert hvc.mul hu using 1
  · rfl
  · rw [polarVoltage_def, complexFreqOfDeriv_def, complexFreq_def]
    have hv_ne : (v t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0
    push_cast
    field_simp [hv_ne]

/-- Characterization of complex frequency as the logarithmic derivative $\bar{\eta}_h =
\dot{\bar{v}}_h / \bar{v}_h$ when $v_h \neq 0$. -/
theorem complexFreqOfDeriv_eq_div {v : ℝ} (hv0 : v ≠ 0) (v' θ' θ : ℝ) :
    complexFreqOfDeriv v v' θ' =
      (polarVoltage v θ * complexFreqOfDeriv v v' θ') / polarVoltage v θ := by
  rw [mul_div_cancel_left₀ _ (polarVoltage_ne_zero hv0 θ)]

/-- Vector form $\dot{\bar{\boldsymbol{v}}}(t) = \bar{\boldsymbol{v}}(t) \circ
\bar{\boldsymbol{\eta}}(t)$ of the bus voltage derivative. -/
theorem hasDerivAt_busVoltage {n : ℕ} {v θ : Fin n → ℝ → ℝ} {v' θ' : Fin n → ℝ} {t : ℝ}
    (hv : ∀ h, HasDerivAt (v h) (v' h) t)
    (hθ : ∀ h, HasDerivAt (θ h) (θ' h) t)
    (hv0 : ∀ h, v h t ≠ 0) :
    HasDerivAt (fun s ↦ busVoltage (fun i ↦ v i s) (fun i ↦ θ i s))
      (hadamardVec (busVoltage (fun i ↦ v i t) (fun i ↦ θ i t))
        (fun i ↦ complexFreqOfDeriv (v i t) (v' i) (θ' i))) t := by
  rw [hasDerivAt_pi]
  intro h
  exact hasDerivAt_polarVoltage (hv h) (hθ h) (hv0 h)

/-! ### Complex Power Time-Derivative Differential Equation -/

/-- Time derivative of a single branch complex power term $\bar{s}_{hk}(t)$ for constant
admittance $\bar{Y}_{hk}$: $\dot{\bar{s}}_{hk} = \bar{s}_{hk} (\bar{\eta}_h + \bar{\eta}_k^*)$. -/
theorem hasDerivAt_branchPower {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    {v θ : Fin n → ℝ → ℝ} {v' θ' : Fin n → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (v i) (v' i) t)
    (hθ : ∀ i, HasDerivAt (θ i) (θ' i) t)
    (hv0 : ∀ i, v i t ≠ 0) (h k : Fin n) :
    HasDerivAt (fun s ↦ branchPower Y (fun i ↦ v i s) (fun i ↦ θ i s) h k)
      (branchPower Y (fun i ↦ v i t) (fun i ↦ θ i t) h k *
        (complexFreqOfDeriv (v h t) (v' h) (θ' h) +
          star (complexFreqOfDeriv (v k t) (v' k) (θ' k)))) t := by
  have hvh := hasDerivAt_polarVoltage (hv h) (hθ h) (hv0 h)
  have hvk := hasDerivAt_polarVoltage (hv k) (hθ k) (hv0 k)
  have hYv : HasDerivAt (fun s ↦ Y h k * polarVoltage (v k s) (θ k s))
      (Y h k * (polarVoltage (v k t) (θ k t) * complexFreqOfDeriv (v k t) (v' k) (θ' k))) t :=
    hvk.const_mul (Y h k)
  have hstar := hYv.star
  convert hvh.mul hstar using 1
  · ext s
    simp only [branchPower_def, busVoltage_apply, star_mul, Pi.mul_apply]
  · simp only [branchPower_def, busVoltage_apply, star_mul]
    ring

/-- Time derivative of bus complex power injection $\bar{s}_h(t)$ for a constant admittance
matrix $\bar{\mathbf{Y}}$:
$\dot{\bar{s}}_h = \bar{s}_h \bar{\eta}_h + \sum_{k=1}^n \bar{s}_{hk} \bar{\eta}_k^*$. -/
theorem hasDerivAt_busComplexPower {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    {v θ : Fin n → ℝ → ℝ} {v' θ' : Fin n → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (v i) (v' i) t)
    (hθ : ∀ i, HasDerivAt (θ i) (θ' i) t)
    (hv0 : ∀ i, v i t ≠ 0) (h : Fin n) :
    HasDerivAt (fun s ↦ busComplexPower Y (fun i ↦ v i s) (fun i ↦ θ i s) h)
      (busComplexPower Y (fun i ↦ v i t) (fun i ↦ θ i t) h *
          complexFreqOfDeriv (v h t) (v' h) (θ' h) +
        ∑ k : Fin n, branchPower Y (fun i ↦ v i t) (fun i ↦ θ i t) h k *
          star (complexFreqOfDeriv (v k t) (v' k) (θ' k))) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ k : Fin n, branchPower Y (fun i ↦ v i s) (fun i ↦ θ i s) h k)
      (∑ k : Fin n, branchPower Y (fun i ↦ v i t) (fun i ↦ θ i t) h k *
        (complexFreqOfDeriv (v h t) (v' h) (θ' h) +
          star (complexFreqOfDeriv (v k t) (v' k) (θ' k)))) t := by
    convert HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      hasDerivAt_branchPower Y hv hθ hv0 h k using 1
    ext s
    simp
  convert hsum using 1
  · ext s
    exact busComplexPower_eq_sum_branchPower Y (fun i ↦ v i s) (fun i ↦ θ i s) h
  · rw [busComplexPower_eq_sum_branchPower, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Master differential equation $\dot{\bar{\boldsymbol{s}}} - \bar{\boldsymbol{s}} \circ
\bar{\boldsymbol{\eta}} = \bar{\mathbf{S}} \, \bar{\boldsymbol{\eta}}^*$ linking complex power
derivatives and complex frequencies. -/
theorem busComplexPower_master_eq {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ v' θ' : Fin n → ℝ) :
    let s := busComplexPower Y v θ
    let S := branchPowerMatrix Y v θ
    let η := fun i ↦ complexFreqOfDeriv (v i) (v' i) (θ' i)
    let s' := fun h ↦ s h * η h + ∑ k : Fin n, branchPower Y v θ h k * star (η k)
    s' - hadamardVec s η = S *ᵥ star η := by
  intro s S η s'
  ext h
  simp only [s', s, S, Pi.sub_apply, hadamardVec_apply, add_sub_cancel_left, Matrix.mulVec,
    dotProduct, branchPowerMatrix_apply, Pi.star_apply]

/-! ### Angle/Magnitude Splitting -/

/-- Angular-frequency component $\dot{\bar{\boldsymbol{s}}}' = \jmath \bar{\boldsymbol{s}} \circ
\boldsymbol{\omega} - \jmath \bar{\mathbf{S}} \boldsymbol{\omega}$ of the complex power rate. -/
@[expose] noncomputable def anglePowerRate {n : ℕ} (s : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ω : Fin n → ℝ) : Fin n → ℂ :=
  fun h ↦ Complex.I * s h * (ω h : ℂ) - Complex.I * (S *ᵥ fun k ↦ (ω k : ℂ)) h

/-- Unfolding lemma for `anglePowerRate`. -/
theorem anglePowerRate_def {n : ℕ} (s : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ω : Fin n → ℝ) :
    anglePowerRate s S ω =
      fun h ↦ Complex.I * s h * (ω h : ℂ) - Complex.I * (S *ᵥ fun k ↦ (ω k : ℂ)) h :=
  rfl

/-- Voltage-magnitude component $\dot{\bar{\boldsymbol{s}}}'' = \bar{\boldsymbol{s}} \circ
\boldsymbol{\varrho} + \bar{\mathbf{S}} \boldsymbol{\varrho}$ of the complex power rate. -/
@[expose] noncomputable def magPowerRate {n : ℕ} (s : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ρ : Fin n → ℝ) : Fin n → ℂ :=
  fun h ↦ s h * (ρ h : ℂ) + (S *ᵥ fun k ↦ (ρ k : ℂ)) h

/-- Unfolding lemma for `magPowerRate`. -/
theorem magPowerRate_def {n : ℕ} (s : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ρ : Fin n → ℝ) :
    magPowerRate s S ρ =
      fun h ↦ s h * (ρ h : ℂ) + (S *ᵥ fun k ↦ (ρ k : ℂ)) h :=
  rfl

/-- Additive decomposition $\dot{\bar{\boldsymbol{s}}} = \dot{\bar{\boldsymbol{s}}}' +
\dot{\bar{\boldsymbol{s}}}''$ of the complex power time derivative into angular-frequency and
radial-rate components. -/
theorem powerRate_split {n : ℕ} {s s' : Fin n → ℂ} {S : Matrix (Fin n) (Fin n) ℂ}
    {ρ ω : Fin n → ℝ}
    (hmaster : s' - hadamardVec s (fun k ↦ complexFreq (ρ k) (ω k)) =
      S *ᵥ star (fun k ↦ complexFreq (ρ k) (ω k))) :
    s' = anglePowerRate s S ω + magPowerRate s S ρ := by
  ext h
  have hh := congr_fun hmaster h
  simp only [Pi.sub_apply, hadamardVec_apply, complexFreq_def, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_add, Complex.star_def, Complex.conj_ofReal, star_mul,
    Complex.conj_I] at hh
  have hs' : s' h = (∑ k : Fin n, S h k * ((ρ k : ℂ) + -Complex.I * (ω k : ℂ))) +
      s h * ((ρ h : ℂ) + (ω h : ℂ) * Complex.I) :=
    eq_add_of_sub_eq hh
  rw [hs', Pi.add_apply, anglePowerRate_def, magPowerRate_def]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have hsum : (∑ k : Fin n, S h k * ((ρ k : ℂ) + -Complex.I * (ω k : ℂ))) =
      (∑ k : Fin n, -(Complex.I * (S h k * (ω k : ℂ)))) + ∑ k : Fin n, S h k * (ρ k : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Pairwise angular-frequency difference form
$\dot{\bar{s}}_h' = \jmath \sum_{k=1}^n \bar{s}_{hk} (\omega_h - \omega_k)$. -/
theorem anglePowerRate_apply {n : ℕ} {s : Fin n → ℂ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hs : ∀ h, s h = ∑ k : Fin n, S h k) (ω : Fin n → ℝ) (h : Fin n) :
    anglePowerRate s S ω h =
      Complex.I * ∑ k : Fin n, S h k * ((ω h : ℂ) - (ω k : ℂ)) := by
  dsimp only [anglePowerRate_def]
  rw [hs h, mul_assoc, Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Pairwise radial-rate sum form
$\dot{\bar{s}}_h'' = \sum_{k=1}^n \bar{s}_{hk} (\varrho_h + \varrho_k)$. -/
theorem magPowerRate_apply {n : ℕ} {s : Fin n → ℂ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hs : ∀ h, s h = ∑ k : Fin n, S h k) (ρ : Fin n → ℝ) (h : Fin n) :
    magPowerRate s S ρ h =
      ∑ k : Fin n, S h k * ((ρ h : ℂ) + (ρ k : ℂ)) := by
  dsimp only [magPowerRate_def]
  rw [hs h, Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Alternative Current Formulations -/

/-- Product rule $\dot{\bar{\boldsymbol{s}}} = \bar{\boldsymbol{s}} \circ
\bar{\boldsymbol{\eta}} + \bar{\boldsymbol{v}} \circ \dot{\bar{\boldsymbol{\imath}}}^*$ when
$\bar{\boldsymbol{s}} = \bar{\boldsymbol{v}} \circ \bar{\boldsymbol{\imath}}^*$ and
$\dot{\bar{\boldsymbol{v}}} = \bar{\boldsymbol{v}} \circ \bar{\boldsymbol{\eta}}$. -/
theorem hasDerivAt_hadamard_conj {n : ℕ} {v_vec i_vec : ℝ → Fin n → ℂ}
    {η i_vec' : Fin n → ℂ} {t : ℝ}
    (hv : HasDerivAt v_vec (hadamardVec (v_vec t) η) t)
    (hi : HasDerivAt i_vec i_vec' t) :
    HasDerivAt (fun s ↦ hadamardVec (v_vec s) (star (i_vec s)))
      (hadamardVec (hadamardVec (v_vec t) (star (i_vec t))) η +
        hadamardVec (v_vec t) (star i_vec')) t := by
  rw [hasDerivAt_pi] at hv hi ⊢
  intro h
  have h1 := (hv h).mul (hi h).star
  convert h1 using 1
  · rfl
  · simp only [hadamardVec_apply, Pi.add_apply, Pi.star_apply]
    ring

/-- Equivalent current-injection form $\bar{\boldsymbol{v}} \circ
\dot{\bar{\boldsymbol{\imath}}}^* = \bar{\mathbf{S}} \, \bar{\boldsymbol{\eta}}^*$. -/
theorem voltage_hadamard_conj_currentRate {n : ℕ} {s s' v i' η : Fin n → ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ}
    (halt : s' = hadamardVec s η + hadamardVec v (star i'))
    (hmaster : s' - hadamardVec s η = S *ᵥ star η) :
    hadamardVec v (star i') = S *ᵥ star η := by
  rw [halt, add_sub_cancel_left] at hmaster
  exact hmaster

/-- Current-rate matrix $\bar{\mathbf{I}} =
\bar{\mathbf{Y}} \, \mathrm{diag}(\bar{\boldsymbol{v}})$. -/
@[expose] noncomputable def currentRateMatrix {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Y * Matrix.diagonal v

/-- Unfolding lemma for `currentRateMatrix`. -/
theorem currentRateMatrix_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    currentRateMatrix Y v = Y * Matrix.diagonal v :=
  rfl

/-- Current time-derivative equation $\dot{\bar{\boldsymbol{\imath}}} = \bar{\mathbf{Y}}
(\bar{\boldsymbol{v}} \circ \bar{\boldsymbol{\eta}}) =
\bar{\mathbf{I}} \, \bar{\boldsymbol{\eta}}$. -/
theorem hasDerivAt_busCurrent {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    {v_vec : ℝ → Fin n → ℂ} {η : Fin n → ℂ} {t : ℝ}
    (hv : HasDerivAt v_vec (hadamardVec (v_vec t) η) t) :
    HasDerivAt (fun s ↦ Y *ᵥ v_vec s) (currentRateMatrix Y (v_vec t) *ᵥ η) t := by
  rw [hasDerivAt_pi] at hv ⊢
  intro h
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin n, Y h k * v_vec s k)
      (∑ k : Fin n, Y h k * (hadamardVec (v_vec t) η k)) t := by
    convert HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hv k).const_mul (Y h k) using 1
    ext s
    simp
  convert hsum using 1
  · rfl
  · rw [currentRateMatrix_def, ← Matrix.mulVec_mulVec, ← hadamardVec_eq_diagonal_mulVec]
    rfl

/-- Converse derivation: $\dot{\bar{\boldsymbol{\imath}}} =
\bar{\mathbf{I}} \, \bar{\boldsymbol{\eta}}$ together with
$\dot{\bar{\boldsymbol{s}}} = \bar{\boldsymbol{s}} \circ \bar{\boldsymbol{\eta}} +
\bar{\boldsymbol{v}} \circ \dot{\bar{\boldsymbol{\imath}}}^*$ implies the master power equation
$\dot{\bar{\boldsymbol{s}}} - \bar{\boldsymbol{s}} \circ \bar{\boldsymbol{\eta}} =
\bar{\mathbf{S}} \, \bar{\boldsymbol{\eta}}^*$. -/
theorem master_eq_of_currentRate {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (η s' i' : Fin n → ℂ)
    (hi : i' = currentRateMatrix Y (busVoltage v θ) *ᵥ η)
    (hs : s' = hadamardVec (busComplexPower Y v θ) η + hadamardVec (busVoltage v θ) (star i')) :
    s' - hadamardVec (busComplexPower Y v θ) η = branchPowerMatrix Y v θ *ᵥ star η := by
  rw [hs, add_sub_cancel_left, hi]
  ext h
  simp only [hadamardVec_apply, Pi.star_apply, currentRateMatrix_def, ← Matrix.mulVec_mulVec,
    ← hadamardVec_eq_diagonal_mulVec, Matrix.mulVec, dotProduct, star_sum, star_mul,
    Finset.mul_sum, branchPowerMatrix_apply, branchPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end Papers.arxiv_2105_07769
