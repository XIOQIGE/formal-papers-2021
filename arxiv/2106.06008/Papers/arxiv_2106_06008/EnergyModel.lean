module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan, "On the
   Bound of Energy Consumption in Cellular IoT Networks", arXiv:2106.06008 (v1),
   https://arxiv.org/abs/2106.06008, DOI: https://doi.org/10.1109/TGCN.2019.2960061. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Link-Level Energy-Consumption Model and Bounds for Cellular IoT Devices

This module formalizes the link-level Shannon energy-consumption model, its Lambert $W$ global
minimization under unrestricted quality-of-service (QoS), derivative stationarity and piecewise
monotonicity, the restricted-QoS energy lower bound, and the concavity erratum for
`arXiv:2106.06008v1`.

## Main declarations

* Model definitions: `shannonTimeOnAir`, `sinrOfReceived`, `receivedPower`, `pathLossFactor`,
  `txEnergy`, `energyConsumption`, `energyOfPower`, `restrictedEnergy`.
* Optimal link parameters: `coeffA1`, `coeffA2`, `optExponent`, `optimalSINR`, `optimalPower`,
  `minEnergy`.
* Equivalences and global optimality: `energyOfPower_eq_energyConsumption`,
  `energyConsumption_eq_coeff`, `sinrOfReceived_optimalPower`, `energyConsumption_optimalSINR`,
  `energyOfPower_optimalPower`, `minEnergy_le_energyConsumption`,
  `energyConsumption_eq_minEnergy_iff`, `minEnergy_le_energyOfPower`,
  `energyOfPower_eq_minEnergy_iff`.
* Stationarity and monotonicity: `hasDerivAt_energyConsumption`,
  `deriv_energyConsumption_eq_zero_iff`, `hasDerivAt_energyOfPower`,
  `deriv_energyOfPower_eq_zero_iff`, `strictAntiOn_energyConsumption_Ioc`,
  `strictMonoOn_energyConsumption_Ici`.
* Restricted QoS, erratum disproof, and witness: `minEnergy_le_restrictedEnergy`,
  `minEnergy_lt_restrictedEnergy`, `not_concaveOn_energyConsumption`,
  `not_concaveOn_energyOfPower`, `energyModel_table1_witness`.

## Source correspondence

* `Energy_Bounds.tex` (`arXiv:2106.06008v1`):
  - ``: `shannonTimeOnAir`, `shannonTimeOnAir_pos`.
  - ``: `sinrOfReceived`, `sinrOfReceived_pos`.
  - ``, line 156: `receivedPower`, `receivedPower_pos`, `pathLossFactor`,
    `pathLossFactor_pos`.
  - ``: `txEnergy`, `txEnergy_pos`.
  - ``: `energyConsumption`, `energyOfPower`,
    `energyOfPower_eq_energyConsumption`.
  - ``, ``: `coeffA1`, `coeffA2`,
    `energyConsumption_eq_coeff`, `hasDerivAt_energyConsumption`,
    `deriv_energyConsumption_eq_zero_iff`, `hasDerivAt_energyOfPower`,
    `deriv_energyOfPower_eq_zero_iff`.
  - ``, ``, ``: `optExponent`,
    `optimalSINR`, `optimalPower`, `minEnergy`, `minEnergy_le_energyConsumption`,
    `energyConsumption_eq_minEnergy_iff`, `minEnergy_le_energyOfPower`,
    `energyOfPower_eq_minEnergy_iff`, `strictAntiOn_energyConsumption_Ioc`,
    `strictMonoOn_energyConsumption_Ici`.
  - ``, line 217: `restrictedEnergy`, `minEnergy_le_restrictedEnergy`,
    `minEnergy_lt_restrictedEnergy`.
  - ``: `energyModel_table1_witness`.

## Formalization Notes

* `Energy_Bounds.tex:178` (`arXiv:2106.06008v1`): states that the energy-consumption function in
  `` is "concave in nature". For all positive parameters, it attains a
  strict global minimum at `` and is not concave on `(0, \infty)`
  (disproved by `not_concaveOn_energyConsumption` and `not_concaveOn_energyOfPower`).
* `Energy_Bounds.tex:215`: justifies `` using `$\gamma_o \ge \gamma^*$`;
  `minEnergy_le_restrictedEnergy` holds for all $\gamma_o > 0$ satisfying the time-on-air bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_06008

open Real Set

/-! ### Link-level energy-consumption definitions -/

/-- Shannon minimum transmission time (time-on-air) for `N_m` bits over bandwidth `B` at SINR
`γ`. -/
def shannonTimeOnAir (N_m B γ : ℝ) : ℝ := N_m / (B * Real.logb 2 (1 + γ))

/-- Definitional unfolding of `shannonTimeOnAir`. -/
theorem shannonTimeOnAir_def (N_m B γ : ℝ) :
    shannonTimeOnAir N_m B γ = N_m / (B * Real.logb 2 (1 + γ)) := by rfl

/-- Time-on-air is positive when message size, bandwidth, and SINR are positive. -/
theorem shannonTimeOnAir_pos {N_m B γ : ℝ} (hNm : 0 < N_m) (hB : 0 < B) (hγ : 0 < γ) :
    0 < shannonTimeOnAir N_m B γ := by
  rw [shannonTimeOnAir_def]
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  positivity

/-- Signal-to-interference-plus-noise ratio `P_r / (P_I + P_N)`. -/
def sinrOfReceived (P_r P_I P_N : ℝ) : ℝ := P_r / (P_I + P_N)

/-- Definitional unfolding of `sinrOfReceived`. -/
theorem sinrOfReceived_def (P_r P_I P_N : ℝ) :
    sinrOfReceived P_r P_I P_N = P_r / (P_I + P_N) := by rfl

/-- SINR is positive when received power and total interference-plus-noise power are positive. -/
theorem sinrOfReceived_pos {P_r P_I P_N : ℝ} (hPr : 0 < P_r) (hPIN : 0 < P_I + P_N) :
    0 < sinrOfReceived P_r P_I P_N := by rw [sinrOfReceived_def]; exact div_pos hPr hPIN

/-- Received power `L * P_t` for path-loss factor `L` and RF transmit power `P_t`. -/
def receivedPower (L P_t : ℝ) : ℝ := L * P_t

/-- Definitional unfolding of `receivedPower`. -/
theorem receivedPower_def (L P_t : ℝ) : receivedPower L P_t = L * P_t := by rfl

/-- Received power is positive when path-loss factor and transmit power are positive. -/
theorem receivedPower_pos {L P_t : ℝ} (hL : 0 < L) (hPt : 0 < P_t) :
    0 < receivedPower L P_t := by rw [receivedPower_def]; exact mul_pos hL hPt

/-- Log-distance path-loss and fading factor `L_o * h * r ^ (-α)`. -/
def pathLossFactor (L_o h r α : ℝ) : ℝ := L_o * h * r ^ (-α)

/-- Definitional unfolding of `pathLossFactor`. -/
theorem pathLossFactor_def (L_o h r α : ℝ) :
    pathLossFactor L_o h r α = L_o * h * r ^ (-α) := by rfl

/-- Path-loss factor is positive when `L_o`, fading `h`, and contact distance `r` are positive. -/
theorem pathLossFactor_pos {L_o h r α : ℝ} (hLo : 0 < L_o) (hh : 0 < h) (hr : 0 < r) :
    0 < pathLossFactor L_o h r α := by
  rw [pathLossFactor_def]; exact mul_pos (mul_pos hLo hh) (Real.rpow_pos_of_pos hr (-α))

/-- Total electrical energy consumed over time-on-air `T_m` for amplifier conversion factor `η`,
overhead power `P_o`, and RF transmit power `P_t`. -/
def txEnergy (η P_o P_t T_m : ℝ) : ℝ := (η * P_t + P_o) * T_m

/-- Definitional unfolding of `txEnergy`. -/
theorem txEnergy_def (η P_o P_t T_m : ℝ) :
    txEnergy η P_o P_t T_m = (η * P_t + P_o) * T_m := by rfl

/-- Transmission energy is positive when `η`, `P_o`, `P_t`, and `T_m` are positive. -/
theorem txEnergy_pos {η P_o P_t T_m : ℝ} (hη : 0 < η) (hPo : 0 < P_o) (hPt : 0 < P_t)
    (hTm : 0 < T_m) : 0 < txEnergy η P_o P_t T_m := by rw [txEnergy_def]; positivity

/-- Link-level total energy consumption as a function of target SINR `γ`. -/
def energyConsumption (N_m B L P_I P_N η P_o γ : ℝ) : ℝ :=
  (η / L * (P_I + P_N) * γ + P_o) * (N_m / (B * Real.logb 2 (1 + γ)))

/-- Definitional unfolding of `energyConsumption`. -/
theorem energyConsumption_def (N_m B L P_I P_N η P_o γ : ℝ) :
    energyConsumption N_m B L P_I P_N η P_o γ =
      (η / L * (P_I + P_N) * γ + P_o) * (N_m / (B * Real.logb 2 (1 + γ))) := by rfl

/-- Link-level energy consumption is positive for positive system parameters and positive SINR. -/
theorem energyConsumption_pos {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) (hγ : 0 < γ) :
    0 < energyConsumption N_m B L P_I P_N η P_o γ := by
  rw [energyConsumption_def]
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  positivity

/-- Link-level energy consumption as a function of RF transmit power `P_t`. -/
def energyOfPower (N_m B L P_I P_N η P_o P_t : ℝ) : ℝ :=
  txEnergy η P_o P_t (shannonTimeOnAir N_m B (sinrOfReceived (receivedPower L P_t) P_I P_N))

/-- Definitional unfolding of `energyOfPower`. -/
theorem energyOfPower_def (N_m B L P_I P_N η P_o P_t : ℝ) :
    energyOfPower N_m B L P_I P_N η P_o P_t =
      txEnergy η P_o P_t
        (shannonTimeOnAir N_m B (sinrOfReceived (receivedPower L P_t) P_I P_N)) := by rfl

/-- Energy consumption as a function of transmit power is positive for positive parameters. -/
theorem energyOfPower_pos {N_m B L P_I P_N η P_o P_t : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) (hPt : 0 < P_t) :
    0 < energyOfPower N_m B L P_I P_N η P_o P_t := by
  rw [energyOfPower_def]
  exact txEnergy_pos hη hPo hPt
    (shannonTimeOnAir_pos hNm hB (sinrOfReceived_pos (receivedPower_pos hL hPt) hPIN))

/-- Auxiliary energy coefficient `A_1 = η * N_m / (B * L) * (P_I + P_N)`. -/
def coeffA1 (N_m B L P_I P_N η : ℝ) : ℝ := η * N_m / (B * L) * (P_I + P_N)

/-- Definitional unfolding of `coeffA1`. -/
theorem coeffA1_def (N_m B L P_I P_N η : ℝ) :
    coeffA1 N_m B L P_I P_N η = η * N_m / (B * L) * (P_I + P_N) := by rfl

/-- The coefficient `coeffA1` is positive for positive system parameters. -/
theorem coeffA1_pos {N_m B L P_I P_N η : ℝ} (hNm : 0 < N_m) (hB : 0 < B) (hL : 0 < L)
    (hPIN : 0 < P_I + P_N) (hη : 0 < η) : 0 < coeffA1 N_m B L P_I P_N η := by
  rw [coeffA1_def]; positivity

/-- Auxiliary overhead energy coefficient `A_2 = N_m * P_o / B`. -/
def coeffA2 (N_m B P_o : ℝ) : ℝ := N_m * P_o / B

/-- Definitional unfolding of `coeffA2`. -/
theorem coeffA2_def (N_m B P_o : ℝ) : coeffA2 N_m B P_o = N_m * P_o / B := by rfl

/-- The coefficient `coeffA2` is positive for positive message size, bandwidth, and `P_o`. -/
theorem coeffA2_pos {N_m B P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B) (hPo : 0 < P_o) :
    0 < coeffA2 N_m B P_o := by rw [coeffA2_def]; positivity

/-- Optimal logarithmic exponent `1 + W_0((A_2 / A_1 - 1) / e)` characterizing `1 + γ^*`. -/
def optExponent (A1 A2 : ℝ) : ℝ := 1 + Real.lambertW ((A2 / A1 - 1) / Real.exp 1)

/-- Definitional unfolding of `optExponent`. -/
theorem optExponent_def (A1 A2 : ℝ) :
    optExponent A1 A2 = 1 + Real.lambertW ((A2 / A1 - 1) / Real.exp 1) := by rfl

private lemma neg_exp_neg_one_lt_optArg {A1 A2 : ℝ} (hA1 : 0 < A1) (hA2 : 0 < A2) :
    -Real.exp (-1) < (A2 / A1 - 1) / Real.exp 1 := by
  have hratio : 0 < A2 / A1 := div_pos hA2 hA1
  rw [Real.exp_neg, neg_eq_neg_one_mul, ← div_eq_mul_inv]
  exact div_lt_div_of_pos_right (by linarith) (Real.exp_pos 1)

/-- For positive coefficients `A1` and `A2`, `optExponent A1 A2` is strictly positive. -/
theorem optExponent_pos {A1 A2 : ℝ} (hA1 : 0 < A1) (hA2 : 0 < A2) : 0 < optExponent A1 A2 := by
  rw [optExponent_def]; linarith [Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_optArg hA1 hA2)]

/-- Optimal SINR `γ^* = exp (optExponent A_1 A_2) - 1` minimizing link-level energy. -/
def optimalSINR (N_m B L P_I P_N η P_o : ℝ) : ℝ :=
  Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) - 1

/-- Definitional unfolding of `optimalSINR`. -/
theorem optimalSINR_def (N_m B L P_I P_N η P_o : ℝ) :
    optimalSINR N_m B L P_I P_N η P_o =
      Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) - 1 := by rfl

/-- The optimal SINR is strictly positive for positive system parameters. -/
theorem optimalSINR_pos {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B) (hL : 0 < L)
    (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    0 < optimalSINR N_m B L P_I P_N η P_o := by
  rw [optimalSINR_def]
  have hu := optExponent_pos (coeffA1_pos hNm hB hL hPIN hη) (coeffA2_pos hNm hB hPo)
  linarith [Real.one_lt_exp_iff.mpr hu]

/-- Optimal RF transmit power `P_t^* = ((P_I + P_N) / L) * γ^*`. -/
def optimalPower (N_m B L P_I P_N η P_o : ℝ) : ℝ :=
  (P_I + P_N) / L * optimalSINR N_m B L P_I P_N η P_o

/-- Definitional unfolding of `optimalPower`. -/
theorem optimalPower_def (N_m B L P_I P_N η P_o : ℝ) :
    optimalPower N_m B L P_I P_N η P_o =
      (P_I + P_N) / L * optimalSINR N_m B L P_I P_N η P_o := by rfl

/-- The optimal transmit power is strictly positive for positive system parameters. -/
theorem optimalPower_pos {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B) (hL : 0 < L)
    (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    0 < optimalPower N_m B L P_I P_N η P_o := by
  rw [optimalPower_def]; exact mul_pos (div_pos hPIN hL) (optimalSINR_pos hNm hB hL hPIN hη hPo)

/-- Closed-form global minimum energy `ε^* = A_1 * ln 2 * exp (optExponent A_1 A_2)`. -/
def minEnergy (N_m B L P_I P_N η P_o : ℝ) : ℝ :=
  coeffA1 N_m B L P_I P_N η * Real.log 2 *
    Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o))

/-- Definitional unfolding of `minEnergy`. -/
theorem minEnergy_def (N_m B L P_I P_N η P_o : ℝ) :
    minEnergy N_m B L P_I P_N η P_o =
      coeffA1 N_m B L P_I P_N η * Real.log 2 *
        Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) := by rfl

/-- The minimum energy consumption is strictly positive for positive system parameters. -/
theorem minEnergy_pos {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B) (hL : 0 < L)
    (hPIN : 0 < P_I + P_N) (hη : 0 < η) : 0 < minEnergy N_m B L P_I P_N η P_o := by
  rw [minEnergy_def]
  exact mul_pos (mul_pos (coeffA1_pos hNm hB hL hPIN hη) (Real.log_pos (by norm_num)))
    (Real.exp_pos _)

/-- Energy consumption under restricted QoS with target SINR `γ_o` and duration `T_m`. -/
def restrictedEnergy (L P_I P_N η P_o γ_o T_m : ℝ) : ℝ :=
  (η / L * (P_I + P_N) * γ_o + P_o) * T_m

/-- Definitional unfolding of `restrictedEnergy`. -/
theorem restrictedEnergy_def (L P_I P_N η P_o γ_o T_m : ℝ) :
    restrictedEnergy L P_I P_N η P_o γ_o T_m = (η / L * (P_I + P_N) * γ_o + P_o) * T_m := by rfl

/-- Restricted-QoS energy is positive when parameters, target SINR, and `T_m` are positive. -/
theorem restrictedEnergy_pos {L P_I P_N η P_o γ_o T_m : ℝ} (hL : 0 < L) (hPIN : 0 < P_I + P_N)
    (hη : 0 < η) (hPo : 0 < P_o) (hγo : 0 < γ_o) (hTm : 0 < T_m) :
    0 < restrictedEnergy L P_I P_N η P_o γ_o T_m := by rw [restrictedEnergy_def]; positivity

/-! ### Algebraic identities and optimal point evaluation -/

/-- Equivalence between `energyOfPower` and `energyConsumption` at
`sinrOfReceived (receivedPower L P_t) P_I P_N`. -/
theorem energyOfPower_eq_energyConsumption {N_m B L P_I P_N η P_o P_t : ℝ} (hL : 0 < L)
    (hPIN : 0 < P_I + P_N) :
    energyOfPower N_m B L P_I P_N η P_o P_t =
      energyConsumption N_m B L P_I P_N η P_o
        (sinrOfReceived (receivedPower L P_t) P_I P_N) := by
  rw [energyOfPower_def, energyConsumption_def, txEnergy_def, shannonTimeOnAir_def,
    sinrOfReceived_def, receivedPower_def]
  have hcoef : η * P_t + P_o = η / L * (P_I + P_N) * (L * P_t / (P_I + P_N)) + P_o := by
    field_simp [hL.ne', hPIN.ne']
  rw [hcoef]

/-- Expresses `energyConsumption` in terms of `coeffA1` and `coeffA2`. -/
theorem energyConsumption_eq_coeff {N_m B L P_I P_N η P_o γ : ℝ} (hB : 0 < B) (hL : 0 < L) :
    energyConsumption N_m B L P_I P_N η P_o γ =
      (coeffA1 N_m B L P_I P_N η * γ + coeffA2 N_m B P_o) / Real.logb 2 (1 + γ) := by
  rw [energyConsumption_def, coeffA1_def, coeffA2_def]; field_simp [hB.ne', hL.ne']

private lemma optExponent_sub_one_mul_exp {A1 A2 : ℝ} (hA1 : 0 < A1) (hA2 : 0 < A2) :
    (optExponent A1 A2 - 1) * Real.exp (optExponent A1 A2) = A2 / A1 - 1 := by
  rw [optExponent_def]
  have hW := Real.lambertW_mul_exp (neg_exp_neg_one_lt_optArg hA1 hA2).le
  have hadd : (1 + Real.lambertW ((A2 / A1 - 1) / Real.exp 1) - 1) *
      Real.exp (1 + Real.lambertW ((A2 / A1 - 1) / Real.exp 1)) =
      (Real.lambertW ((A2 / A1 - 1) / Real.exp 1) *
        Real.exp (Real.lambertW ((A2 / A1 - 1) / Real.exp 1))) * Real.exp 1 := by
    rw [Real.exp_add]; ring
  rw [hadd, hW, div_mul_cancel₀ _ (Real.exp_pos 1).ne']

/-- Evaluating the SINR at the optimal transmit power recovers `optimalSINR`. -/
theorem sinrOfReceived_optimalPower {N_m B L P_I P_N η P_o : ℝ} (hL : 0 < L)
    (hPIN : 0 < P_I + P_N) :
    sinrOfReceived (receivedPower L (optimalPower N_m B L P_I P_N η P_o)) P_I P_N =
      optimalSINR N_m B L P_I P_N η P_o := by
  rw [sinrOfReceived_def, receivedPower_def, optimalPower_def]; field_simp [hL.ne', hPIN.ne']

private lemma energyConsumption_sub_minEnergy_eq {N_m B L P_I P_N η P_o γ : ℝ}
    (hNm : 0 < N_m) (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η)
    (hPo : 0 < P_o) (hγ : 0 < γ) :
    energyConsumption N_m B L P_I P_N η P_o γ - minEnergy N_m B L P_I P_N η P_o =
      coeffA1 N_m B L P_I P_N η * Real.log 2 *
        Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) /
        Real.log (1 + γ) *
        (Real.exp (Real.log (1 + γ) -
          optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) -
          (1 + (Real.log (1 + γ) -
            optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)))) := by
  rw [energyConsumption_eq_coeff hB hL, minEnergy_def, Real.logb, Real.exp_sub]
  set A1 := coeffA1 N_m B L P_I P_N η
  set A2 := coeffA2 N_m B P_o
  set uStar := optExponent A1 A2
  set u := Real.log (1 + γ)
  have hA1 := coeffA1_pos hNm hB hL hPIN hη
  have hA2 := coeffA2_pos hNm hB hPo
  have hu : 0 < u := Real.log_pos (by linarith)
  have hexp_u : Real.exp u = 1 + γ := Real.exp_log (by linarith)
  have hA2_sub : A2 - A1 = A1 * (uStar - 1) * Real.exp uStar := by
    have h := optExponent_sub_one_mul_exp hA1 hA2; field_simp [hA1.ne'] at h ⊢; linarith
  have hγ_eq : γ = Real.exp u - 1 := by linarith
  have hA2_eq : A2 = A1 + A1 * (uStar - 1) * Real.exp uStar := by linarith
  rw [hγ_eq, hA2_eq]
  field_simp [hu.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    (Real.exp_pos uStar).ne']; ring

/-- Evaluating `energyConsumption` at `optimalSINR` yields `minEnergy`. -/
theorem energyConsumption_optimalSINR {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    energyConsumption N_m B L P_I P_N η P_o (optimalSINR N_m B L P_I P_N η P_o) =
      minEnergy N_m B L P_I P_N η P_o := by
  have hsub := energyConsumption_sub_minEnergy_eq hNm hB hL hPIN hη hPo
    (optimalSINR_pos hNm hB hL hPIN hη hPo)
  have hlog_eq : Real.log (1 + optimalSINR N_m B L P_I P_N η P_o) =
      optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o) := by
    rw [optimalSINR_def, add_sub_cancel, Real.log_exp]
  rw [hlog_eq, sub_self, Real.exp_zero] at hsub; linarith

/-- Evaluating `energyOfPower` at `optimalPower` yields `minEnergy`. -/
theorem energyOfPower_optimalPower {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    energyOfPower N_m B L P_I P_N η P_o (optimalPower N_m B L P_I P_N η P_o) =
      minEnergy N_m B L P_I P_N η P_o := by
  rw [energyOfPower_eq_energyConsumption hL hPIN, sinrOfReceived_optimalPower hL hPIN]
  exact energyConsumption_optimalSINR hNm hB hL hPIN hη hPo

/-! ### Global minimum and uniqueness -/

/-- Global lower bound: for positive parameters and every `γ > 0`, `minEnergy` is at most
`energyConsumption ... γ`. -/
theorem minEnergy_le_energyConsumption {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) (hγ : 0 < γ) :
    minEnergy N_m B L P_I P_N η P_o ≤ energyConsumption N_m B L P_I P_N η P_o γ := by
  have hsub := energyConsumption_sub_minEnergy_eq hNm hB hL hPIN hη hPo hγ
  have hmin := minEnergy_pos (P_o := P_o) hNm hB hL hPIN hη
  have hpref : 0 < coeffA1 N_m B L P_I P_N η * Real.log 2 *
      Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) /
      Real.log (1 + γ) := div_pos (by simpa [minEnergy_def] using hmin) (Real.log_pos (by linarith))
  have hexp : 0 ≤ Real.exp (Real.log (1 + γ) -
      optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) -
      (1 + (Real.log (1 + γ) - optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o))) := by
    linarith [Real.add_one_le_exp (Real.log (1 + γ) -
      optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o))]
  linarith [mul_nonneg hpref.le hexp]

private lemma minEnergy_lt_energyConsumption_of_ne {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hγ : 0 < γ) (hne : γ ≠ optimalSINR N_m B L P_I P_N η P_o) :
    minEnergy N_m B L P_I P_N η P_o < energyConsumption N_m B L P_I P_N η P_o γ := by
  have hsub := energyConsumption_sub_minEnergy_eq hNm hB hL hPIN hη hPo hγ
  have hmin := minEnergy_pos (P_o := P_o) hNm hB hL hPIN hη
  have hpref : 0 < coeffA1 N_m B L P_I P_N η * Real.log 2 *
      Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) /
      Real.log (1 + γ) := div_pos (by simpa [minEnergy_def] using hmin) (Real.log_pos (by linarith))
  have hdiff_ne : Real.log (1 + γ) -
      optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o) ≠ 0 := by
    intro heq; apply hne
    have h1 := congrArg Real.exp (sub_eq_zero.mp heq)
    rw [Real.exp_log (by linarith)] at h1; rw [optimalSINR_def]; linarith
  have hexp : 0 < Real.exp (Real.log (1 + γ) -
      optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) -
      (1 + (Real.log (1 + γ) - optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o))) := by
    linarith [Real.add_one_lt_exp hdiff_ne]
  linarith [mul_pos hpref hexp]

/-- Uniqueness of the global minimizer in SINR: for `γ > 0`, `energyConsumption ... γ` equals
`minEnergy` if and only if `γ = optimalSINR`. -/
theorem energyConsumption_eq_minEnergy_iff {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hγ : 0 < γ) :
    energyConsumption N_m B L P_I P_N η P_o γ = minEnergy N_m B L P_I P_N η P_o ↔
      γ = optimalSINR N_m B L P_I P_N η P_o := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ energyConsumption_optimalSINR hNm hB hL hPIN hη hPo⟩
  by_contra hne; linarith [minEnergy_lt_energyConsumption_of_ne hNm hB hL hPIN hη hPo hγ hne]

/-- Global lower bound in transmit power: for positive parameters and `P_t > 0`, `minEnergy` is
at most `energyOfPower ... P_t`. -/
theorem minEnergy_le_energyOfPower {N_m B L P_I P_N η P_o P_t : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) (hPt : 0 < P_t) :
    minEnergy N_m B L P_I P_N η P_o ≤ energyOfPower N_m B L P_I P_N η P_o P_t := by
  rw [energyOfPower_eq_energyConsumption hL hPIN]
  exact minEnergy_le_energyConsumption hNm hB hL hPIN hη hPo
    (sinrOfReceived_pos (receivedPower_pos hL hPt) hPIN)

/-- Uniqueness of the global minimizer in transmit power: for `P_t > 0`, `energyOfPower ... P_t`
equals `minEnergy` if and only if `P_t = optimalPower`. -/
theorem energyOfPower_eq_minEnergy_iff {N_m B L P_I P_N η P_o P_t : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hPt : 0 < P_t) :
    energyOfPower N_m B L P_I P_N η P_o P_t = minEnergy N_m B L P_I P_N η P_o ↔
      P_t = optimalPower N_m B L P_I P_N η P_o := by
  rw [energyOfPower_eq_energyConsumption hL hPIN,
    energyConsumption_eq_minEnergy_iff hNm hB hL hPIN hη hPo
      (sinrOfReceived_pos (receivedPower_pos hL hPt) hPIN),
    sinrOfReceived_def, receivedPower_def, optimalPower_def]
  constructor
  · intro h; field_simp [hL.ne', hPIN.ne'] at h ⊢; exact h
  · intro h; rw [h]; field_simp [hL.ne', hPIN.ne']

/-! ### Derivatives, stationarity, and piecewise monotonicity -/

/-- Exact derivative of `energyConsumption` with respect to SINR `γ > 0`. -/
theorem hasDerivAt_energyConsumption {N_m B L P_I P_N η P_o γ : ℝ} (hB : 0 < B) (hL : 0 < L)
    (hγ : 0 < γ) :
    HasDerivAt (energyConsumption N_m B L P_I P_N η P_o)
      (Real.log 2 *
        (coeffA1 N_m B L P_I P_N η * (1 + γ) * Real.log (1 + γ) -
          (coeffA1 N_m B L P_I P_N η * γ + coeffA2 N_m B P_o)) /
        ((1 + γ) * Real.log (1 + γ) ^ 2)) γ := by
  set A1 := coeffA1 N_m B L P_I P_N η
  set A2 := coeffA2 N_m B P_o
  have h1γ : 0 < 1 + γ := by linarith
  have hlog : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : HasDerivAt (fun x : ℝ ↦ A1 * x + A2) A1 γ := by
    simpa using ((hasDerivAt_id γ).const_mul A1).add_const A2
  have hden : HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + x)) (1 / (1 + γ) / Real.log 2) γ := by
    change HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) / Real.log 2) _ γ
    have harg : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 γ := by simpa using (hasDerivAt_id γ).const_add 1
    simpa using (harg.log h1γ.ne').div_const (Real.log 2)
  have hlogb_ne : Real.logb 2 (1 + γ) ≠ 0 := (Real.logb_pos (by norm_num) (by linarith)).ne'
  have hfun : energyConsumption N_m B L P_I P_N η P_o =
      fun x : ℝ ↦ (A1 * x + A2) / Real.logb 2 (1 + x) :=
    funext fun _ ↦ energyConsumption_eq_coeff hB hL
  rw [hfun]; convert hnum.div hden hlogb_ne using 1
  rw [Real.logb]; field_simp [h1γ.ne', hlog.ne', hlog2.ne']

private lemma deriv_numerator_eq_optArg {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hγ : 0 < γ) :
    coeffA1 N_m B L P_I P_N η * (1 + γ) * Real.log (1 + γ) -
        (coeffA1 N_m B L P_I P_N η * γ + coeffA2 N_m B P_o) =
      coeffA1 N_m B L P_I P_N η * Real.exp 1 *
        ((Real.log (1 + γ) - 1) * Real.exp (Real.log (1 + γ) - 1) -
          (coeffA2 N_m B P_o / coeffA1 N_m B L P_I P_N η - 1) / Real.exp 1) := by
  set A1 := coeffA1 N_m B L P_I P_N η
  set u := Real.log (1 + γ)
  have hA1 : 0 < A1 := coeffA1_pos hNm hB hL hPIN hη
  have h1γ : 1 + γ = Real.exp 1 * Real.exp (u - 1) := by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log (by linarith)]
  have hγ_eq : γ = Real.exp 1 * Real.exp (u - 1) - 1 := by linarith
  calc A1 * (1 + γ) * u - (A1 * γ + coeffA2 N_m B P_o)
      = A1 * (Real.exp 1 * Real.exp (u - 1)) * u -
          (A1 * (Real.exp 1 * Real.exp (u - 1) - 1) + coeffA2 N_m B P_o) := by
        nth_rw 1 [h1γ]; nth_rw 1 [hγ_eq]
    _ = A1 * Real.exp 1 * ((u - 1) * Real.exp (u - 1) -
          (coeffA2 N_m B P_o / A1 - 1) / Real.exp 1) := by
        field_simp [hA1.ne', (Real.exp_pos 1).ne']; ring

private lemma deriv_numerator_sign_lt {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) (hγ : 0 < γ)
    (hlt : γ < optimalSINR N_m B L P_I P_N η P_o) :
    coeffA1 N_m B L P_I P_N η * (1 + γ) * Real.log (1 + γ) -
      (coeffA1 N_m B L P_I P_N η * γ + coeffA2 N_m B P_o) < 0 := by
  rw [deriv_numerator_eq_optArg hNm hB hL hPIN hη hγ]
  set A1 := coeffA1 N_m B L P_I P_N η; set A2 := coeffA2 N_m B P_o; set u := Real.log (1 + γ)
  have hA1 := coeffA1_pos hNm hB hL hPIN hη
  have hA2 := coeffA2_pos hNm hB hPo
  have hu : 0 < u := Real.log_pos (by linarith)
  have h1γ_lt : 1 + γ < Real.exp (optExponent A1 A2) := by rw [optimalSINR_def] at hlt; linarith
  have hu_lt : u < optExponent A1 A2 := by
    have := Real.log_lt_log (by linarith) h1γ_lt; rwa [Real.log_exp] at this
  have hmul_lt : (u - 1) * Real.exp (u - 1) < (A2 / A1 - 1) / Real.exp 1 := by
    by_contra hge; push Not at hge
    have hle := (Real.lambertW_le_iff (neg_exp_neg_one_lt_optArg hA1 hA2).le (by linarith)).mpr hge
    rw [optExponent_def] at hu_lt; linarith
  exact mul_neg_of_pos_of_neg (mul_pos hA1 (Real.exp_pos 1)) (sub_neg.mpr hmul_lt)

private lemma deriv_numerator_sign_gt {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) (hγ : 0 < γ)
    (hgt : optimalSINR N_m B L P_I P_N η P_o < γ) :
    0 < coeffA1 N_m B L P_I P_N η * (1 + γ) * Real.log (1 + γ) -
      (coeffA1 N_m B L P_I P_N η * γ + coeffA2 N_m B P_o) := by
  rw [deriv_numerator_eq_optArg hNm hB hL hPIN hη hγ]
  set A1 := coeffA1 N_m B L P_I P_N η; set A2 := coeffA2 N_m B P_o; set u := Real.log (1 + γ)
  have hA1 := coeffA1_pos hNm hB hL hPIN hη
  have hA2 := coeffA2_pos hNm hB hPo
  have hu : 0 < u := Real.log_pos (by linarith)
  have h1γ_gt : Real.exp (optExponent A1 A2) < 1 + γ := by rw [optimalSINR_def] at hgt; linarith
  have hu_gt : optExponent A1 A2 < u := by
    have := Real.log_lt_log (Real.exp_pos _) h1γ_gt; rwa [Real.log_exp] at this
  have hmul_gt : (A2 / A1 - 1) / Real.exp 1 < (u - 1) * Real.exp (u - 1) := by
    by_contra hle; push Not at hle
    have hge := (Real.le_lambertW_iff (neg_exp_neg_one_lt_optArg hA1 hA2).le (by linarith)).mpr hle
    rw [optExponent_def] at hu_gt; linarith
  exact mul_pos (mul_pos hA1 (Real.exp_pos 1)) (sub_pos.mpr hmul_gt)

/-- First-order stationarity in SINR: for `γ > 0`, the derivative of `energyConsumption` vanishes
if and only if `γ = optimalSINR`. -/
theorem deriv_energyConsumption_eq_zero_iff {N_m B L P_I P_N η P_o γ : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hγ : 0 < γ) :
    deriv (energyConsumption N_m B L P_I P_N η P_o) γ = 0 ↔
      γ = optimalSINR N_m B L P_I P_N η P_o := by
  rw [(hasDerivAt_energyConsumption hB hL hγ).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < (1 + γ) * Real.log (1 + γ) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
  constructor
  · intro hzero
    rcases lt_trichotomy γ (optimalSINR N_m B L P_I P_N η P_o) with hlt | rfl | hgt
    · have := div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hlog2 (deriv_numerator_sign_lt hNm hB hL hPIN hη hPo hγ hlt)) hden
      linarith
    · rfl
    · have := div_pos
        (mul_pos hlog2 (deriv_numerator_sign_gt hNm hB hL hPIN hη hPo hγ hgt)) hden
      linarith
  · rintro rfl
    have hA1 := coeffA1_pos hNm hB hL hPIN hη; have hA2 := coeffA2_pos hNm hB hPo
    have hmul := optExponent_sub_one_mul_exp hA1 hA2
    have h1γ : 1 + optimalSINR N_m B L P_I P_N η P_o =
        Real.exp (optExponent (coeffA1 N_m B L P_I P_N η) (coeffA2 N_m B P_o)) := by
      rw [optimalSINR_def]; ring
    have hnum : coeffA1 N_m B L P_I P_N η * (1 + optimalSINR N_m B L P_I P_N η P_o) *
        Real.log (1 + optimalSINR N_m B L P_I P_N η P_o) -
        (coeffA1 N_m B L P_I P_N η * optimalSINR N_m B L P_I P_N η P_o +
          coeffA2 N_m B P_o) = 0 := by
      rw [h1γ, Real.log_exp, optimalSINR_def]
      field_simp [hA1.ne'] at hmul; linarith
    rw [hnum, mul_zero, zero_div]

/-- Exact derivative of `energyOfPower` with respect to transmit power `P_t > 0`. -/
theorem hasDerivAt_energyOfPower {N_m B L P_I P_N η P_o P_t : ℝ} (hB : 0 < B) (hL : 0 < L)
    (hPIN : 0 < P_I + P_N) (hPt : 0 < P_t) :
    HasDerivAt (energyOfPower N_m B L P_I P_N η P_o)
      ((Real.log 2 *
        (coeffA1 N_m B L P_I P_N η * (1 + sinrOfReceived (receivedPower L P_t) P_I P_N) *
            Real.log (1 + sinrOfReceived (receivedPower L P_t) P_I P_N) -
          (coeffA1 N_m B L P_I P_N η * sinrOfReceived (receivedPower L P_t) P_I P_N +
            coeffA2 N_m B P_o)) /
        ((1 + sinrOfReceived (receivedPower L P_t) P_I P_N) *
          Real.log (1 + sinrOfReceived (receivedPower L P_t) P_I P_N) ^ 2)) *
        (L / (P_I + P_N))) P_t := by
  have hγ := sinrOfReceived_pos (receivedPower_pos hL hPt) hPIN
  have hlin : HasDerivAt (fun p : ℝ ↦ L / (P_I + P_N) * p) (L / (P_I + P_N)) P_t := by
    simpa using (hasDerivAt_id P_t).const_mul (L / (P_I + P_N))
  have hsinr : L / (P_I + P_N) * P_t = sinrOfReceived (receivedPower L P_t) P_I P_N := by
    rw [sinrOfReceived_def, receivedPower_def]; ring
  have hc := hasDerivAt_energyConsumption (N_m := N_m) (P_I := P_I) (P_N := P_N) (η := η)
    (P_o := P_o) hB hL hγ
  rw [← hsinr] at hc
  have hcomp := hc.comp P_t hlin
  have hfun : energyConsumption N_m B L P_I P_N η P_o ∘ HMul.hMul (L / (P_I + P_N)) =
      energyOfPower N_m B L P_I P_N η P_o := by
    ext p; rw [Function.comp_apply, energyOfPower_eq_energyConsumption hL hPIN,
      sinrOfReceived_def, receivedPower_def]; congr 1; ring
  rw [hfun, hsinr] at hcomp; exact hcomp

/-- First-order stationarity in transmit power: for `P_t > 0`, the derivative of `energyOfPower`
vanishes if and only if `P_t = optimalPower`. -/
theorem deriv_energyOfPower_eq_zero_iff {N_m B L P_I P_N η P_o P_t : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hPt : 0 < P_t) :
    deriv (energyOfPower N_m B L P_I P_N η P_o) P_t = 0 ↔
      P_t = optimalPower N_m B L P_I P_N η P_o := by
  have hγ := sinrOfReceived_pos (receivedPower_pos hL hPt) hPIN
  rw [(hasDerivAt_energyOfPower (N_m := N_m) (η := η) (P_o := P_o) hB hL hPIN hPt).deriv,
    ← (hasDerivAt_energyConsumption (N_m := N_m) (P_I := P_I) (P_N := P_N)
      (η := η) (P_o := P_o) hB hL hγ).deriv, mul_eq_zero]
  simp only [(div_pos hL hPIN).ne', or_false]
  rw [deriv_energyConsumption_eq_zero_iff hNm hB hL hPIN hη hPo hγ, sinrOfReceived_def,
    receivedPower_def, optimalPower_def]
  constructor
  · intro h; field_simp [hL.ne', hPIN.ne'] at h ⊢; exact h
  · intro h; rw [h]; field_simp [hL.ne', hPIN.ne']

/-- `energyConsumption` is strictly decreasing in SINR on `(0, optimalSINR]`. -/
theorem strictAntiOn_energyConsumption_Ioc {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    StrictAntiOn (energyConsumption N_m B L P_I P_N η P_o)
      (Set.Ioc 0 (optimalSINR N_m B L P_I P_N η P_o)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 _)
    (fun γ hγ ↦ (hasDerivAt_energyConsumption hB hL hγ.1).continuousAt.continuousWithinAt) ?_
  intro γ hγ; rw [interior_Ioc] at hγ
  rw [(hasDerivAt_energyConsumption hB hL hγ.1).deriv]
  have hnum := deriv_numerator_sign_lt hNm hB hL hPIN hη hPo hγ.1 hγ.2
  have hden : 0 < (1 + γ) * Real.log (1 + γ) ^ 2 :=
    mul_pos (by linarith [hγ.1]) (sq_pos_of_pos (Real.log_pos (by linarith [hγ.1])))
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hnum) hden

/-- `energyConsumption` is strictly increasing in SINR on `[optimalSINR, ∞)`. -/
theorem strictMonoOn_energyConsumption_Ici {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    StrictMonoOn (energyConsumption N_m B L P_I P_N η P_o)
      (Set.Ici (optimalSINR N_m B L P_I P_N η P_o)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · exact fun γ hγ ↦ (hasDerivAt_energyConsumption hB hL
      (lt_of_lt_of_le (optimalSINR_pos hNm hB hL hPIN hη hPo) hγ)).continuousAt.continuousWithinAt
  · intro γ hγ; rw [interior_Ici] at hγ
    have hγ_pos := (optimalSINR_pos hNm hB hL hPIN hη hPo).trans hγ
    rw [(hasDerivAt_energyConsumption hB hL hγ_pos).deriv]
    have hnum := deriv_numerator_sign_gt hNm hB hL hPIN hη hPo hγ_pos hγ
    have hden : 0 < (1 + γ) * Real.log (1 + γ) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
    exact div_pos (mul_pos (Real.log_pos (by norm_num)) hnum) hden

/-! ### Concavity erratum, restricted QoS bound, and Table 1 witness -/

/-- Erratum disproof: for any positive system parameters, `energyConsumption` is not concave on
`(0, ∞)` as a function of SINR `γ`, witnessed by `γ₁ = optimalSINR / 2` and
`γ₂ = 3 * optimalSINR / 2` around midpoint `optimalSINR`. -/
theorem not_concaveOn_energyConsumption {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    ¬ ConcaveOn ℝ (Set.Ioi 0) (energyConsumption N_m B L P_I P_N η P_o) := by
  intro hconc
  set γstar := optimalSINR N_m B L P_I P_N η P_o
  have hγstar := optimalSINR_pos hNm hB hL hPIN hη hPo
  have h1pos : 0 < γstar / 2 := by linarith
  have h2pos : 0 < 3 * γstar / 2 := by linarith
  have hmid : (1 / 2 : ℝ) • (γstar / 2) + (1 / 2 : ℝ) • (3 * γstar / 2) = γstar := by
    simp only [smul_eq_mul]; ring
  have hineq := hconc.2 (Set.mem_Ioi.mpr h1pos) (Set.mem_Ioi.mpr h2pos)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, energyConsumption_optimalSINR hNm hB hL hPIN hη hPo] at hineq
  have hlt1 := minEnergy_lt_energyConsumption_of_ne hNm hB hL hPIN hη hPo h1pos (by linarith)
  have hlt2 := minEnergy_lt_energyConsumption_of_ne hNm hB hL hPIN hη hPo h2pos (by linarith)
  simp only [smul_eq_mul] at hineq; linarith

/-- Erratum disproof in transmit power: for any positive system parameters, `energyOfPower` is
not concave on `(0, ∞)`. -/
theorem not_concaveOn_energyOfPower {N_m B L P_I P_N η P_o : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o) :
    ¬ ConcaveOn ℝ (Set.Ioi 0) (energyOfPower N_m B L P_I P_N η P_o) := by
  intro hconc
  set Pstar := optimalPower N_m B L P_I P_N η P_o
  have hPstar := optimalPower_pos hNm hB hL hPIN hη hPo
  have h1pos : 0 < Pstar / 2 := by linarith
  have h2pos : 0 < 3 * Pstar / 2 := by linarith
  have hmid : (1 / 2 : ℝ) • (Pstar / 2) + (1 / 2 : ℝ) • (3 * Pstar / 2) = Pstar := by
    simp only [smul_eq_mul]; ring
  have hineq := hconc.2 (Set.mem_Ioi.mpr h1pos) (Set.mem_Ioi.mpr h2pos)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, energyOfPower_optimalPower hNm hB hL hPIN hη hPo] at hineq
  have hstrict : ∀ {P : ℝ}, 0 < P → P ≠ Pstar →
      minEnergy N_m B L P_I P_N η P_o < energyOfPower N_m B L P_I P_N η P_o P :=
    fun hP hne ↦ lt_of_le_of_ne (minEnergy_le_energyOfPower hNm hB hL hPIN hη hPo hP)
      (Ne.symm (mt (energyOfPower_eq_minEnergy_iff hNm hB hL hPIN hη hPo hP).mp hne))
  have hlt1 := hstrict h1pos (by linarith)
  have hlt2 := hstrict h2pos (by linarith)
  simp only [smul_eq_mul] at hineq; linarith

/-- Restricted-QoS lower bound: for any positive target SINR `γ_o` and transmission time `T_m`
at least the Shannon time-on-air, `minEnergy ≤ restrictedEnergy`. -/
theorem minEnergy_le_restrictedEnergy {N_m B L P_I P_N η P_o γ_o T_m : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hγo : 0 < γ_o) (hTm : shannonTimeOnAir N_m B γ_o ≤ T_m) :
    minEnergy N_m B L P_I P_N η P_o ≤ restrictedEnergy L P_I P_N η P_o γ_o T_m := by
  have hpow_pos : 0 < η / L * (P_I + P_N) * γ_o + P_o := by positivity
  have hrest : energyConsumption N_m B L P_I P_N η P_o γ_o ≤
      restrictedEnergy L P_I P_N η P_o γ_o T_m := by
    rw [energyConsumption_def, restrictedEnergy_def, ← shannonTimeOnAir_def]
    exact mul_le_mul_of_nonneg_left hTm hpow_pos.le
  exact (minEnergy_le_energyConsumption hNm hB hL hPIN hη hPo hγo).trans hrest

/-- Strict restricted-QoS bound: `minEnergy < restrictedEnergy` whenever either
`γ_o ≠ optimalSINR` or `shannonTimeOnAir N_m B γ_o < T_m`. -/
theorem minEnergy_lt_restrictedEnergy {N_m B L P_I P_N η P_o γ_o T_m : ℝ} (hNm : 0 < N_m)
    (hB : 0 < B) (hL : 0 < L) (hPIN : 0 < P_I + P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hγo : 0 < γ_o) (hTm : shannonTimeOnAir N_m B γ_o ≤ T_m)
    (hstrict : γ_o ≠ optimalSINR N_m B L P_I P_N η P_o ∨ shannonTimeOnAir N_m B γ_o < T_m) :
    minEnergy N_m B L P_I P_N η P_o < restrictedEnergy L P_I P_N η P_o γ_o T_m := by
  have hpow_pos : 0 < η / L * (P_I + P_N) * γ_o + P_o := by positivity
  rcases hstrict with hne | hTm_lt
  · have hrest : energyConsumption N_m B L P_I P_N η P_o γ_o ≤
        restrictedEnergy L P_I P_N η P_o γ_o T_m := by
      rw [energyConsumption_def, restrictedEnergy_def, ← shannonTimeOnAir_def]
      exact mul_le_mul_of_nonneg_left hTm hpow_pos.le
    exact lt_of_lt_of_le (minEnergy_lt_energyConsumption_of_ne hNm hB hL hPIN hη hPo hγo hne) hrest
  · have hrest : energyConsumption N_m B L P_I P_N η P_o γ_o <
        restrictedEnergy L P_I P_N η P_o γ_o T_m := by
      rw [energyConsumption_def, restrictedEnergy_def, ← shannonTimeOnAir_def]
      exact mul_lt_mul_of_pos_left hTm_lt hpow_pos
    exact lt_of_le_of_lt (minEnergy_le_energyConsumption hNm hB hL hPIN hη hPo hγo) hrest

/-- Concrete joint non-vacuity witness using the nominal hardware/channel values
(`N_m = 144`, `B = 125000`, `η = 4`, `P_o = 0.21`, `α = 3.68`) normalized with `L = 1` and
`P_I + P_N = 1`. -/
theorem energyModel_table1_witness :
    0 < pathLossFactor (10 ^ (-26 / 10 : ℝ)) 1 1 (368 / 100) ∧
    0 < optimalSINR 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100) ∧
    0 < optimalPower 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100) ∧
    0 < minEnergy 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100) ∧
    energyConsumption 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100)
      (optimalSINR 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100)) =
      minEnergy 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100) ∧
    ¬ ConcaveOn ℝ (Set.Ioi 0)
      (energyConsumption 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100)) ∧
    minEnergy 144 125000 1 (1 / 2) (1 / 2) 4 (21 / 100) <
      restrictedEnergy 1 (1 / 2) (1 / 2) 4 (21 / 100) 1
        (shannonTimeOnAir 144 125000 1 + 1) := by
  have hNm : (0 : ℝ) < 144 := by norm_num
  have hB : (0 : ℝ) < 125000 := by norm_num
  have hL : (0 : ℝ) < 1 := by norm_num
  have hPIN : (0 : ℝ) < 1 / 2 + 1 / 2 := by norm_num
  have hη : (0 : ℝ) < 4 := by norm_num
  have hPo : (0 : ℝ) < 21 / 100 := by norm_num
  refine ⟨pathLossFactor_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num) (by norm_num),
    optimalSINR_pos hNm hB hL hPIN hη hPo,
    optimalPower_pos hNm hB hL hPIN hη hPo,
    minEnergy_pos hNm hB hL hPIN hη,
    energyConsumption_optimalSINR hNm hB hL hPIN hη hPo,
    not_concaveOn_energyConsumption hNm hB hL hPIN hη hPo,
    minEnergy_lt_restrictedEnergy hNm hB hL hPIN hη hPo (by norm_num) (by linarith)
      (Or.inr (by linarith))⟩

end Papers.arxiv_2106_06008

end

end
