module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaao Song, Laszlo B. Kish, "From cold
   resistor to secure key exchanger", arXiv:2110.01137, https://arxiv.org/abs/2110.01137.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cold Resistor Circuitry and External Noise Scaling

This module formalizes Section 1.1 (Equations (1)–(5)) and Section 2.3 (Equations (20)–(21)) of
Jiaao Song and Laszlo B. Kish, *From cold resistor to secure key exchanger* (`arXiv:2110.01137`).

## Main definitions

- `effectiveNoiseTempFromPSD`: Johnson–Nyquist effective noise temperature `S_u / (4 k R_eff)`
  (Equation (1)).
- `loopGain`: absolute value of the loop amplification `|A₁ A₂|` (Equation (3)).
- `effectiveResistance`: cold-resistor effective output resistance `R₀ / (1 + A_L)` (Equation (4)).
- `effectiveNoiseTemp`: cold-resistor effective noise temperature `T / (1 + A_L)` (Equation (5)).
- `thermalNoisePSD` and `externalNoisePSD`: Johnson thermal noise spectral density `4 k T R` and
  external noise spectral density `4 k T_eff R` (Equations (20) and (21)).
- `ColdResistor`: bundled negative-feedback cold-resistor circuit parameters with positivity and
  negative-feedback (`A₁ A₂ < 0`) invariants.

## Main results

- `loopGain_eq_neg_mul`: under negative feedback `A₁ A₂ < 0`, `A_L = -(A₁ A₂)` (Equation (3)).
- `feedback_output_voltage_iff`: derives the dynamical resistance `R_eff = R₀ / (1 + A_L)` from the
  negative-feedback loop equation `U_B = A₁ (A₂ U_B) + R₀ I` (Equation (4)).
- `effectiveNoiseTemp_from_johnson`: derives `T_eff = T / (1 + A_L)` from Equation (1), Equation
  (4), and negative-feedback noise-voltage reduction (Equation (5)).
- `effectiveResistance_lt` and `effectiveNoiseTemp_lt`: under negative feedback, `R_eff < R₀` and
  `T_eff < T`.
- `exists_externalNoisePSD_gt`: choosing `T_eff` sufficiently large makes external noise dominate
  any parasitic background noise floor (Section 2.3).
-/

public section

namespace Papers.arxiv_2110_01137

/-- Effective noise temperature defined by the Johnson–Nyquist noise formula
`T_eff = S_u / (4 k R_eff)` (Section 1.1, Equation (1)). -/
noncomputable def effectiveNoiseTempFromPSD (Su k Reff : ℝ) : ℝ :=
  Su / (4 * k * Reff)

/-- Absolute value of the feedback loop amplification `A_L = |A₁ A₂|`
(Section 1.1, Equation (3)). -/
noncomputable def loopGain (A1 A2 : ℝ) : ℝ :=
  |A1 * A2|

/-- Effective (dynamical) output resistance of the cold resistor `R_eff = R₀ / (1 + A_L)`
(Section 1.1, Equation (4)). -/
noncomputable def effectiveResistance (R0 A1 A2 : ℝ) : ℝ :=
  R0 / (1 + loopGain A1 A2)

/-- Effective noise temperature of the cold resistor `T_eff = T / (1 + A_L)`
(Section 1.1, Equation (5)). -/
noncomputable def effectiveNoiseTemp (T A1 A2 : ℝ) : ℝ :=
  T / (1 + loopGain A1 A2)

/-- Johnson thermal noise power spectral density `S_{u,th} = 4 k T R`
(Section 2.3, Equation (20)). -/
noncomputable def thermalNoisePSD (k T R : ℝ) : ℝ :=
  4 * k * T * R

/-- External noise generator power spectral density `S_{u,ex} = 4 k T_eff R`
(Section 2.3, Equation (21)). -/
noncomputable def externalNoisePSD (k Teff R : ℝ) : ℝ :=
  4 * k * Teff * R

/-- Output thermal noise power spectral density of the negative-feedback cold resistor,
reduced by `(1 + A_L)²` relative to the open-loop resistor noise `4 k T R₀`. -/
noncomputable def coldResistorOutputPSD (R0 A1 A2 T k : ℝ) : ℝ :=
  thermalNoisePSD k T R0 / (1 + loopGain A1 A2) ^ 2

/-- A negative-feedback cold resistor circuit as depicted in Figure 2 of Section 1.1, consisting of
a serial output resistor `R₀ > 0`, amplifier gains `A₁, A₂` with negative loop amplification
`A₁ A₂ < 0` (Equation (2)), ambient temperature `T > 0`, and Boltzmann constant `k > 0`. -/
@[ext]
structure ColdResistor where
  /-- Resistance of the serial resistor at the output of the first amplifier. -/
  R0 : ℝ
  /-- Gain of the first amplifier. -/
  A1 : ℝ
  /-- Gain of the second (feedback) amplifier. -/
  A2 : ℝ
  /-- Ambient temperature. -/
  T : ℝ
  /-- Boltzmann constant. -/
  k : ℝ
  /-- The serial resistance is positive. -/
  hR0 : 0 < R0
  /-- Negative loop amplification `A₁ A₂ < 0` (Equation (2)). -/
  hNeg : A1 * A2 < 0
  /-- The ambient temperature is positive. -/
  hT : 0 < T
  /-- The Boltzmann constant is positive. -/
  hk : 0 < k

/-- Under negative loop amplification `A₁ A₂ < 0` (Equation (2)), the absolute loop gain equals
`-A₁ A₂` (Section 1.1, Equation (3)). -/
theorem loopGain_eq_neg_mul {A1 A2 : ℝ} (hNeg : A1 * A2 < 0) :
    loopGain A1 A2 = -(A1 * A2) := by
  exact abs_of_neg hNeg

/-- Under negative loop amplification `A₁ A₂ < 0`, the loop gain `A_L` is strictly positive. -/
theorem loopGain_pos {A1 A2 : ℝ} (hNeg : A1 * A2 < 0) :
    0 < loopGain A1 A2 := by
  rw [loopGain_eq_neg_mul hNeg]
  linarith

/-- The negative-feedback factor `1 + A_L` is strictly greater than `1` when `A₁ A₂ < 0`. -/
theorem one_lt_one_add_loopGain {A1 A2 : ℝ} (hNeg : A1 * A2 < 0) :
    1 < 1 + loopGain A1 A2 := by
  linarith [loopGain_pos hNeg]

/-- Under negative feedback `A₁ A₂ < 0`, the denominator `1 - A₁ A₂` equals `1 + A_L`. -/
theorem one_sub_mul_eq_one_add_loopGain {A1 A2 : ℝ} (hNeg : A1 * A2 < 0) :
    1 - A1 * A2 = 1 + loopGain A1 A2 := by
  rw [loopGain_eq_neg_mul hNeg]
  ring

/-- Circuit derivation of Equation (4): in the negative-feedback loop of Figure 2, injecting test
current `I` into output node B yields `U_B = A₁ (A₂ U_B) + R₀ I`, which holds if and only if
`U_B = R_eff * I` with `R_eff = R₀ / (1 + A_L)`. -/
theorem feedback_output_voltage_iff {R0 A1 A2 I UB : ℝ} (hNeg : A1 * A2 < 0) :
    UB = A1 * (A2 * UB) + R0 * I ↔ UB = effectiveResistance R0 A1 A2 * I := by
  have hden : 1 + loopGain A1 A2 ≠ 0 := by linarith [one_lt_one_add_loopGain hNeg]
  have h1 : 1 - A1 * A2 = 1 + loopGain A1 A2 := one_sub_mul_eq_one_add_loopGain hNeg
  constructor
  · intro h
    have hmul : (1 + loopGain A1 A2) * UB = R0 * I := by
      calc
        (1 + loopGain A1 A2) * UB = (1 - A1 * A2) * UB := by rw [h1]
        _ = UB - A1 * (A2 * UB) := by ring
        _ = R0 * I := by linarith
    rw [effectiveResistance]
    field_simp [hden]
    linarith
  · intro h
    rw [effectiveResistance] at h
    have hmul : (1 + loopGain A1 A2) * UB = R0 * I := by
      rw [h]
      field_simp [hden]
    have hsub : UB - A1 * (A2 * UB) = R0 * I := by
      calc
        UB - A1 * (A2 * UB) = (1 - A1 * A2) * UB := by ring
        _ = (1 + loopGain A1 A2) * UB := by rw [h1]
        _ = R0 * I := hmul
    linarith

/-- Circuit derivation of noise-voltage reduction: in Figure 2/Figure 6, the thermal noise voltage
`U_t` of resistor `R₀` appears at output node B as `U_B = U_t / (1 + A_L)`. -/
theorem feedback_noise_voltage_iff {A1 A2 Ut UB : ℝ} (hNeg : A1 * A2 < 0) :
    UB = A1 * (A2 * UB) + Ut ↔ UB = Ut / (1 + loopGain A1 A2) := by
  have hden : 1 + loopGain A1 A2 ≠ 0 := by linarith [one_lt_one_add_loopGain hNeg]
  have h1 : 1 - A1 * A2 = 1 + loopGain A1 A2 := one_sub_mul_eq_one_add_loopGain hNeg
  constructor
  · intro h
    have hmul : (1 + loopGain A1 A2) * UB = Ut := by
      calc
        (1 + loopGain A1 A2) * UB = (1 - A1 * A2) * UB := by rw [h1]
        _ = UB - A1 * (A2 * UB) := by ring
        _ = Ut := by linarith
    field_simp [hden]
    linarith
  · intro h
    have hmul : (1 + loopGain A1 A2) * UB = Ut := by
      rw [h]
      field_simp [hden]
    have hsub : UB - A1 * (A2 * UB) = Ut := by
      calc
        UB - A1 * (A2 * UB) = (1 - A1 * A2) * UB := by ring
        _ = (1 + loopGain A1 A2) * UB := by rw [h1]
        _ = Ut := hmul
    linarith

/-- The effective resistance `R_eff` is strictly positive whenever `R₀ > 0` and `A₁ A₂ < 0`. -/
theorem effectiveResistance_pos {R0 A1 A2 : ℝ} (hR0 : 0 < R0) (hNeg : A1 * A2 < 0) :
    0 < effectiveResistance R0 A1 A2 := by
  rw [effectiveResistance]
  have hden : 0 < 1 + loopGain A1 A2 := by linarith [one_lt_one_add_loopGain hNeg]
  exact div_pos hR0 hden

/-- Negative feedback strictly reduces the dynamical resistance: `R_eff < R₀`
(Section 1.1, Equation (4)). -/
theorem effectiveResistance_lt {R0 A1 A2 : ℝ} (hR0 : 0 < R0) (hNeg : A1 * A2 < 0) :
    effectiveResistance R0 A1 A2 < R0 := by
  rw [effectiveResistance]
  have hgt : 1 < 1 + loopGain A1 A2 := one_lt_one_add_loopGain hNeg
  exact div_lt_self hR0 hgt

/-- Derivation of Equation (5) from Equation (1) and Equation (4): substituting the
feedback-reduced output noise spectral density `S_u = 4 k T R₀ / (1 + A_L)²` and effective
resistance `R_eff = R₀ / (1 + A_L)` into the Johnson–Nyquist formula `T_eff = S_u / (4 k R_eff)`
yields `T_eff = T / (1 + A_L)`. -/
theorem effectiveNoiseTemp_from_johnson {R0 A1 A2 T k : ℝ}
    (hR0 : 0 < R0) (hk : 0 < k) (hNeg : A1 * A2 < 0) :
    effectiveNoiseTempFromPSD (coldResistorOutputPSD R0 A1 A2 T k) k
      (effectiveResistance R0 A1 A2) = effectiveNoiseTemp T A1 A2 := by
  have hden : 1 + loopGain A1 A2 ≠ 0 := by linarith [one_lt_one_add_loopGain hNeg]
  have hR0' : R0 ≠ 0 := ne_of_gt hR0
  have hk' : k ≠ 0 := ne_of_gt hk
  rw [effectiveNoiseTempFromPSD, coldResistorOutputPSD, thermalNoisePSD, effectiveResistance,
    effectiveNoiseTemp]
  field_simp [hden, hR0', hk']

/-- The effective noise temperature `T_eff` is strictly positive whenever `T > 0` and
`A₁ A₂ < 0`. -/
theorem effectiveNoiseTemp_pos {T A1 A2 : ℝ} (hT : 0 < T) (hNeg : A1 * A2 < 0) :
    0 < effectiveNoiseTemp T A1 A2 := by
  rw [effectiveNoiseTemp]
  have hden : 0 < 1 + loopGain A1 A2 := by linarith [one_lt_one_add_loopGain hNeg]
  exact div_pos hT hden

/-- Cooling property of a cold resistor: under negative feedback `A₁ A₂ < 0`, the effective noise
temperature is strictly lower than the ambient temperature `T` (Section 1.1, Equation (5)). -/
theorem effectiveNoiseTemp_lt {T A1 A2 : ℝ} (hT : 0 < T) (hNeg : A1 * A2 < 0) :
    effectiveNoiseTemp T A1 A2 < T := by
  rw [effectiveNoiseTemp]
  exact div_lt_self hT (one_lt_one_add_loopGain hNeg)

/-- The Johnson–Nyquist formula (Equation (1)) recovers the ambient temperature `T` when applied to
the uncooled resistor's thermal noise spectral density `4 k T R` (Equation (20)). -/
theorem effectiveNoiseTempFromPSD_thermalNoisePSD {k T R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    effectiveNoiseTempFromPSD (thermalNoisePSD k T R) k R = T := by
  rw [effectiveNoiseTempFromPSD, thermalNoisePSD]
  have hk' : k ≠ 0 := ne_of_gt hk
  have hR' : R ≠ 0 := ne_of_gt hR
  field_simp [hk', hR']

/-- Scaling law between external and thermal noise generators (Section 2.3, Equations (20)–(21)):
`S_{u,ex} / S_{u,th} = T_eff / T`. -/
theorem externalNoisePSD_div_thermalNoisePSD {k T Teff R : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hR : 0 < R) :
    externalNoisePSD k Teff R / thermalNoisePSD k T R = Teff / T := by
  rw [externalNoisePSD, thermalNoisePSD]
  have hk' : k ≠ 0 := ne_of_gt hk
  have hT' : T ≠ 0 := ne_of_gt hT
  have hR' : R ≠ 0 := ne_of_gt hR
  field_simp [hk', hT', hR']

/-- Higher effective noise temperature `T_eff > T` strictly increases the noise spectral density
(Section 2.3, Equations (20)–(21)). -/
theorem thermalNoisePSD_lt_externalNoisePSD {k T Teff R : ℝ}
    (hk : 0 < k) (hR : 0 < R) (h : T < Teff) :
    thermalNoisePSD k T R < externalNoisePSD k Teff R := by
  rw [thermalNoisePSD, externalNoisePSD]
  have hpos : 0 < 4 * k * R := by positivity
  nlinarith

/-- Eliminating parasitic background noise via external noise generators (Section 2.3, Equation
(21)): for any positive Boltzmann constant `k`, resistance `R`, ambient temperature `T`, and
arbitrary target noise floor `S_floor`, there exists an effective noise temperature `T_eff > T`
with `S_{u,ex} > S_floor`. -/
theorem exists_externalNoisePSD_gt {k T R : ℝ} (hk : 0 < k) (hR : 0 < R) (Sfloor : ℝ) :
    ∃ Teff : ℝ, T < Teff ∧ Sfloor < externalNoisePSD k Teff R := by
  have hpos : 0 < 4 * k * R := by positivity
  refine ⟨max T (Sfloor / (4 * k * R)) + 1, ?_, ?_⟩
  · linarith [le_max_left T (Sfloor / (4 * k * R))]
  · rw [externalNoisePSD]
    have hge : Sfloor / (4 * k * R) ≤ max T (Sfloor / (4 * k * R)) :=
      le_max_right T (Sfloor / (4 * k * R))
    have hmul : Sfloor ≤ 4 * k * R * max T (Sfloor / (4 * k * R)) := by
      have := mul_le_mul_of_nonneg_left hge (le_of_lt hpos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at this
    nlinarith

/-- Bundled cold-resistor summary: every `ColdResistor` satisfies Equation (5) and has strictly
reduced effective resistance and effective noise temperature. -/
theorem ColdResistor.cooling_summary (cr : ColdResistor) :
    effectiveNoiseTempFromPSD (coldResistorOutputPSD cr.R0 cr.A1 cr.A2 cr.T cr.k) cr.k
      (effectiveResistance cr.R0 cr.A1 cr.A2) = effectiveNoiseTemp cr.T cr.A1 cr.A2 ∧
    effectiveResistance cr.R0 cr.A1 cr.A2 < cr.R0 ∧
    effectiveNoiseTemp cr.T cr.A1 cr.A2 < cr.T :=
  ⟨effectiveNoiseTemp_from_johnson cr.hR0 cr.hk cr.hNeg,
   effectiveResistance_lt cr.hR0 cr.hNeg,
   effectiveNoiseTemp_lt cr.hT cr.hNeg⟩

/-- Non-vacuity witness for `ColdResistor` with realistic parameters (`R₀ = 100 Ω`, `A₁ = -9`,
`A₂ = 1`, `T = 300 K`, `k = 1.380649e-23 J/K`), giving `A_L = 9`, `R_eff = 10 Ω`, and
`T_eff = 30 K`. -/
theorem coldResistor_nonvacuous :
    ∃ cr : ColdResistor,
      loopGain cr.A1 cr.A2 = 9 ∧
      effectiveResistance cr.R0 cr.A1 cr.A2 = 10 ∧
      effectiveNoiseTemp cr.T cr.A1 cr.A2 = 30 := by
  refine ⟨⟨100, -9, 1, 300, 1380649 / 10 ^ 29, by norm_num, by norm_num, by norm_num,
    by positivity⟩, ?_, ?_, ?_⟩
  · rw [loopGain_eq_neg_mul (by norm_num)]
    norm_num
  · rw [effectiveResistance, loopGain_eq_neg_mul (by norm_num)]
    norm_num
  · rw [effectiveNoiseTemp, loopGain_eq_neg_mul (by norm_num)]
    norm_num

end Papers.arxiv_2110_01137

end
