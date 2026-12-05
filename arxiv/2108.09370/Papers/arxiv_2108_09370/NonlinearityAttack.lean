module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiana Chamon, Laszlo B. Kish,
   "Nonlinearity Attack against the Kirchhoff-Law-Johnson-Noise (KLJN) Secure Key Exchange
   Protocol", arXiv:2108.09370, https://arxiv.org/abs/2108.09370. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_09370.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Nonlinearity Attack Power-Flow and Total-Distortion Analysis (`arXiv:2108.09370`)

Formalizes the polynomial amplifier nonlinearity model, total distortion formulas, and exact net
power-flow analysis from Section 1.5 (`paper.md:66-76`, Equation (3)), Section 2
(`paper.md:77-99`, Equations (4)-(5)), and Section 3 (`paper.md:112-164`, Figures 3 and 5) of
Chamon and Kish (`arXiv:2108.09370`).

## Main results

* `Papers.arxiv_2108_09370.expected_nonlinearOutput_of_hasLaw` and
  `expected_nonlinearOutput_sq_of_hasLaw`: exact first and second moments of
  `U*(t) = A [U(t) + B U^2(t) + C U^3(t)]` for centered Gaussian thermal noise `U ~ N(0, v)`.
* `Papers.arxiv_2108_09370.effectiveNoiseTemp_high_gt_low`: higher effective mean-square output
  voltage / temperature at Alice's high-resistance end in `HL` for positive nonlinearities
  (Section 2, `paper.md:98`).
* `Papers.arxiv_2108_09370.totalDistortion_of_hasLaw` and `rmsRelativeDistortion_of_hasLaw`:
  exact Gaussian evaluation of Equation (4) (`TD = √(3 B^2 + 15 C^2 v)`) and dimensionless RMS
  relative distortion (`TD_RMS = √(3 B^2 v + 15 C^2 v^2)`), together with the ~1% total distortion
  bounds for the paper's Figure 3 benchmark parameters (`D_2`, `D_3`, `D_{2,3}`).
* `Papers.arxiv_2108_09370.expected_nonlinearWirePower_of_hasLaw` and
  `expected_nonlinearWirePower_noiseLaw`: exact closed-form channel power flow
  `𝔼[P_w] = A^2 κ^2 R_A R_B (R_A - R_B) / (R_A + R_B)^2 * (4 B^2 + 6 C + 15 C^2 κ (R_A + R_B))`.
* `Papers.arxiv_2108_09370.expected_nonlinearWirePower_HL_pos_iff`,
  `expected_nonlinearWirePower_HL_pos_D2`, `expected_nonlinearWirePower_HL_pos_D3`,
  `expected_nonlinearWirePower_HL_pos_D23`, and `expected_nonlinearWirePower_HL_neg_of_neg_cubic`:
  exact directional power-flow theorems for `D_2`, `D_3`, `D_{2,3}`, and negative-coefficient
  reversal (Section 2, `paper.md:94-98`).
* `Papers.arxiv_2108_09370.paper_powerFlow_D2_lt_D3_lt_D23`: analytical ordering
  `0 < 𝔼[P_w]_{HL}^{D_2} < (1/2) 𝔼[P_w]_{HL}^{D_3} < 𝔼[P_w]_{HL}^{D_{2,3}}` at all positive
  effective temperatures `T_eff > 0` (Figure 5, `paper.md:163`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

namespace Papers.arxiv_2108_09370

/-! ### Higher Gaussian moment lemmas via `TauCeti.Probability.Distributions.Gaussian.Moments` -/

/-- Every integer power `x ↦ x ^ k` is integrable under `gaussianReal 0 v`. -/
theorem integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) := by
  cases k with
  | zero => simp
  | succ n =>
    have hmem : MemLp (id : ℝ → ℝ) (n + 1 : ℕ) (gaussianReal 0 v) :=
      memLp_id_gaussianReal ((n + 1 : ℕ) : ℝ≥0)
    have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ (n + 1)) (gaussianReal 0 v) :=
      hmem.integrable_norm_pow (Nat.succ_ne_zero n)
    refine hnorm.mono' (continuous_pow (n + 1)).aestronglyMeasurable ?_
    filter_upwards with x
    simp [Real.norm_eq_abs]

/-- Integrability of `X ^ k` for any centered Gaussian random variable `X ~ N(0, v)`. -/
theorem integrable_pow_of_hasLaw_gaussian_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  have hint : Integrable (fun x : ℝ ↦ x ^ k) (P.map X) := by
    rw [hX.map_eq]
    exact integrable_pow_gaussianReal v k
  exact hint.comp_aemeasurable hX.aemeasurable

/-- All odd moments of `gaussianReal 0 v` vanish. -/
theorem integral_pow_odd_gaussianReal (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂(gaussianReal 0 v) = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v n
  simpa [centralMoment, integral_id_gaussianReal] using h

/-- Even moments of `gaussianReal 0 v`: `∫ x, x^(2n) = v^n * (2n - 1)‼`. -/
theorem integral_pow_even_gaussianReal (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂(gaussianReal 0 v) = (v : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n
  simpa using h

/-- Exact first through sixth moments of a centered Gaussian random variable `X ~ N(0, v)`. -/
theorem integral_pow_one_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h := (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  rw [hX.map_eq] at h
  exact h.trans (integral_id_gaussianReal (μ := (0 : ℝ)) (v := v))

/-- Second moment `𝔼[X^2] = v` for `X ~ N(0, v)`. -/
theorem integral_pow_two_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 2 ∂P = (v : ℝ) := by
  have h := (integral_map hX.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [hX.map_eq, TauCeti.Probability.integral_sq_gaussianReal] at h
  simpa using h

/-- Third moment `𝔼[X^3] = 0` for `X ~ N(0, v)`. -/
theorem integral_pow_three_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 3 ∂P = 0 := by
  have h := (integral_map hX.aemeasurable (continuous_pow 3).aestronglyMeasurable).symm
  rw [hX.map_eq] at h
  exact h.trans (integral_pow_odd_gaussianReal v 1)

/-- Fourth moment `𝔼[X^4] = 3 v^2` for `X ~ N(0, v)`. -/
theorem integral_pow_four_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
  have h := (integral_map hX.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
  rw [hX.map_eq] at h
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  simp only [sub_zero] at h4
  exact h.trans h4

/-- Fifth moment `𝔼[X^5] = 0` for `X ~ N(0, v)`. -/
theorem integral_pow_five_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 5 ∂P = 0 := by
  have h := (integral_map hX.aemeasurable (continuous_pow 5).aestronglyMeasurable).symm
  rw [hX.map_eq] at h
  exact h.trans (integral_pow_odd_gaussianReal v 2)

/-- Sixth moment `𝔼[X^6] = 15 v^3` for `X ~ N(0, v)`. -/
theorem integral_pow_six_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 6 ∂P = 15 * (v : ℝ) ^ 3 := by
  have h := (integral_map hX.aemeasurable (continuous_pow 6).aestronglyMeasurable).symm
  rw [hX.map_eq] at h
  have h6 := integral_pow_even_gaussianReal v 3
  have hdf : (Nat.doubleFactorial (2 * 3 - 1) : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
  rw [hdf] at h6
  linarith [h.trans h6]

/-! ### Moments of the nonlinear amplifier output `U* = A (U + B U^2 + C U^3)` (Equation (3)) -/

/-- Integrability of `nonlinearOutput nl (U ω)` for `U ~ N(0, v)`. -/
theorem integrable_nonlinearOutput_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {v : ℝ≥0} (hU : HasLaw U (gaussianReal 0 v) P) (nl : NonlinearityParams) :
    Integrable (fun ω ↦ nonlinearOutput nl (U ω)) P := by
  have h1 : Integrable (fun ω ↦ U ω) P := by
    simpa using integrable_pow_of_hasLaw_gaussian_zero hU 1
  have h2 : Integrable (fun ω ↦ U ω ^ 2) P := integrable_pow_of_hasLaw_gaussian_zero hU 2
  have h3 : Integrable (fun ω ↦ U ω ^ 3) P := integrable_pow_of_hasLaw_gaussian_zero hU 3
  have heq : (fun ω ↦ nonlinearOutput nl (U ω)) =
      fun ω ↦ nl.gain * U ω + (nl.gain * nl.quadCoeff) * U ω ^ 2 +
        (nl.gain * nl.cubicCoeff) * U ω ^ 3 := by
    ext ω
    rw [nonlinearOutput_eq]
    ring
  rw [heq]
  exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)

/-- Integrability of `(nonlinearOutput nl (U ω)) ^ 2` for `U ~ N(0, v)`. -/
theorem integrable_nonlinearOutput_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {v : ℝ≥0} (hU : HasLaw U (gaussianReal 0 v) P) (nl : NonlinearityParams) :
    Integrable (fun ω ↦ nonlinearOutput nl (U ω) ^ 2) P := by
  have h2 := integrable_pow_of_hasLaw_gaussian_zero hU 2
  have h3 := integrable_pow_of_hasLaw_gaussian_zero hU 3
  have h4 := integrable_pow_of_hasLaw_gaussian_zero hU 4
  have h5 := integrable_pow_of_hasLaw_gaussian_zero hU 5
  have h6 := integrable_pow_of_hasLaw_gaussian_zero hU 6
  have heq : (fun ω ↦ nonlinearOutput nl (U ω) ^ 2) =
      fun ω ↦ nl.gain ^ 2 * U ω ^ 2 +
        (2 * nl.gain ^ 2 * nl.quadCoeff) * U ω ^ 3 +
        (nl.gain ^ 2 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff)) * U ω ^ 4 +
        (2 * nl.gain ^ 2 * nl.quadCoeff * nl.cubicCoeff) * U ω ^ 5 +
        (nl.gain ^ 2 * nl.cubicCoeff ^ 2) * U ω ^ 6 := by
    ext ω
    rw [nonlinearOutput_eq]
    ring
  rw [heq]
  exact ((((h2.const_mul _).add (h3.const_mul _)).add (h4.const_mul _)).add
    (h5.const_mul _)).add (h6.const_mul _)

/-- Mean DC offset of the nonlinear generator output: `𝔼[U*] = A B v` (Equation (3)). -/
theorem expected_nonlinearOutput_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {v : ℝ≥0} (hU : HasLaw U (gaussianReal 0 v) P) (nl : NonlinearityParams) :
    ∫ ω, nonlinearOutput nl (U ω) ∂P = nl.gain * nl.quadCoeff * (v : ℝ) := by
  have h1 : Integrable (fun ω ↦ U ω) P := by
    simpa using integrable_pow_of_hasLaw_gaussian_zero hU 1
  have h2 := integrable_pow_of_hasLaw_gaussian_zero hU 2
  have h3 := integrable_pow_of_hasLaw_gaussian_zero hU 3
  have heq : (fun ω ↦ nonlinearOutput nl (U ω)) =
      fun ω ↦ nl.gain * U ω + (nl.gain * nl.quadCoeff) * U ω ^ 2 +
        (nl.gain * nl.cubicCoeff) * U ω ^ 3 := by
    ext ω
    rw [nonlinearOutput_eq]
    ring
  rw [heq]
  have i1 : Integrable (fun ω ↦ nl.gain * U ω) P := h1.const_mul _
  have i2 : Integrable (fun ω ↦ (nl.gain * nl.quadCoeff) * U ω ^ 2) P := h2.const_mul _
  have i3 : Integrable (fun ω ↦ (nl.gain * nl.cubicCoeff) * U ω ^ 3) P := h3.const_mul _
  have i12 : Integrable (fun ω ↦ nl.gain * U ω + (nl.gain * nl.quadCoeff) * U ω ^ 2) P :=
    i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow_one_of_hasLaw_gaussian hU,
      integral_pow_two_of_hasLaw_gaussian hU,
      integral_pow_three_of_hasLaw_gaussian hU]
  ring

/-- Mean-square output voltage of the nonlinear generator (Equation (3), `paper.md:71,98`):
`𝔼[(U*)^2] = A^2 [v + 3 (B^2 + 2 C) v^2 + 15 C^2 v^3]`. -/
theorem expected_nonlinearOutput_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {v : ℝ≥0} (hU : HasLaw U (gaussianReal 0 v) P) (nl : NonlinearityParams) :
    ∫ ω, nonlinearOutput nl (U ω) ^ 2 ∂P =
      nl.gain ^ 2 * ((v : ℝ) + 3 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff) * (v : ℝ) ^ 2 +
        15 * nl.cubicCoeff ^ 2 * (v : ℝ) ^ 3) := by
  have h2 := integrable_pow_of_hasLaw_gaussian_zero hU 2
  have h3 := integrable_pow_of_hasLaw_gaussian_zero hU 3
  have h4 := integrable_pow_of_hasLaw_gaussian_zero hU 4
  have h5 := integrable_pow_of_hasLaw_gaussian_zero hU 5
  have h6 := integrable_pow_of_hasLaw_gaussian_zero hU 6
  have heq : (fun ω ↦ nonlinearOutput nl (U ω) ^ 2) =
      fun ω ↦ nl.gain ^ 2 * U ω ^ 2 +
        (2 * nl.gain ^ 2 * nl.quadCoeff) * U ω ^ 3 +
        (nl.gain ^ 2 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff)) * U ω ^ 4 +
        (2 * nl.gain ^ 2 * nl.quadCoeff * nl.cubicCoeff) * U ω ^ 5 +
        (nl.gain ^ 2 * nl.cubicCoeff ^ 2) * U ω ^ 6 := by
    ext ω
    rw [nonlinearOutput_eq]
    ring
  rw [heq]
  have i2 : Integrable (fun ω ↦ nl.gain ^ 2 * U ω ^ 2) P := h2.const_mul _
  have i3 : Integrable (fun ω ↦ (2 * nl.gain ^ 2 * nl.quadCoeff) * U ω ^ 3) P := h3.const_mul _
  have i4 : Integrable
      (fun ω ↦ (nl.gain ^ 2 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff)) * U ω ^ 4) P :=
    h4.const_mul _
  have i5 : Integrable
      (fun ω ↦ (2 * nl.gain ^ 2 * nl.quadCoeff * nl.cubicCoeff) * U ω ^ 5) P :=
    h5.const_mul _
  have i6 : Integrable (fun ω ↦ (nl.gain ^ 2 * nl.cubicCoeff ^ 2) * U ω ^ 6) P := h6.const_mul _
  have i23 : Integrable (fun ω ↦ nl.gain ^ 2 * U ω ^ 2 +
      (2 * nl.gain ^ 2 * nl.quadCoeff) * U ω ^ 3) P := i2.add i3
  have i234 : Integrable (fun ω ↦ nl.gain ^ 2 * U ω ^ 2 +
      (2 * nl.gain ^ 2 * nl.quadCoeff) * U ω ^ 3 +
      (nl.gain ^ 2 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff)) * U ω ^ 4) P := i23.add i4
  have i2345 : Integrable (fun ω ↦ nl.gain ^ 2 * U ω ^ 2 +
      (2 * nl.gain ^ 2 * nl.quadCoeff) * U ω ^ 3 +
      (nl.gain ^ 2 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff)) * U ω ^ 4 +
      (2 * nl.gain ^ 2 * nl.quadCoeff * nl.cubicCoeff) * U ω ^ 5) P := i234.add i5
  rw [integral_add i2345 i6, integral_add i234 i5, integral_add i23 i4, integral_add i2 i3,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_pow_two_of_hasLaw_gaussian hU,
      integral_pow_three_of_hasLaw_gaussian hU,
      integral_pow_four_of_hasLaw_gaussian hU,
      integral_pow_five_of_hasLaw_gaussian hU,
      integral_pow_six_of_hasLaw_gaussian hU]
  ring

/-- Effective output noise temperature `T_eff^*(R) = 𝔼[(U_R^*)^2] / (4 k R Δf_B A^2)` of a
resistor `R` driven by a nonlinear amplifier `nl` (Section 2, `paper.md:98`). -/
noncomputable def effectiveNoiseTemp (p : KLJNParams) (nl : NonlinearityParams) (R : ℝ) : ℝ :=
  (∫ x, nonlinearOutput nl x ^ 2 ∂(gaussianReal 0 (p.johnsonVarianceNNReal R))) /
    (4 * p.boltzmann * R * p.bandwidth * nl.gain ^ 2)

/-- Closed-form effective noise temperature under third-order nonlinearity. -/
theorem effectiveNoiseTemp_eq (p : KLJNParams) (nl : NonlinearityParams)
    (hgain : nl.gain ≠ 0) {R : ℝ} (hR : 0 < R) :
    effectiveNoiseTemp p nl R =
      p.tempEff * (1 + 3 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff) * (p.noiseScale * R) +
        15 * nl.cubicCoeff ^ 2 * (p.noiseScale * R) ^ 2) := by
  unfold effectiveNoiseTemp
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (p.johnsonVarianceNNReal R))
      (gaussianReal 0 (p.johnsonVarianceNNReal R)) :=
    ⟨aemeasurable_id, by simp⟩
  have hsq := expected_nonlinearOutput_sq_of_hasLaw hlaw nl
  simp only [id_eq] at hsq
  rw [hsq, p.coe_johnsonVarianceNNReal hR, KLJNParams.johnsonVariance_eq, KLJNParams.noiseScale_eq]
  have hk := p.boltzmann_pos.ne'
  have hf := p.bandwidth_pos.ne'
  have hRne := hR.ne'
  have hAne := pow_ne_zero 2 hgain
  field_simp [hk, hf, hRne, hAne]

/-- Section 2 (`paper.md:98`): when `B^2 + 2 C ≥ 0` and `(B, C) ≠ (0, 0)` (in particular for
positive nonlinear coefficients `B ≥ 0, C ≥ 0` not both zero), the high-resistance end `R_H` has a
strictly higher effective noise temperature than the low-resistance end `R_L`. -/
theorem effectiveNoiseTemp_high_gt_low (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hBC_nonneg : 0 ≤ nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff)
    (hBC_ne : nl.quadCoeff ≠ 0 ∨ nl.cubicCoeff ≠ 0) :
    effectiveNoiseTemp p nl p.resLow < effectiveNoiseTemp p nl p.resHigh := by
  rw [effectiveNoiseTemp_eq p nl hgain p.resLow_pos,
      effectiveNoiseTemp_eq p nl hgain p.resHigh_pos]
  apply mul_lt_mul_of_pos_left _ p.tempEff_pos
  have hdiff : 0 < p.noiseScale * p.resHigh - p.noiseScale * p.resLow := by
    have h := mul_lt_mul_of_pos_left p.resLow_lt_resHigh p.noiseScale_pos
    linarith
  have hsum : 0 < p.noiseScale * p.resHigh + p.noiseScale * p.resLow :=
    add_pos (mul_pos p.noiseScale_pos p.resHigh_pos) (mul_pos p.noiseScale_pos p.resLow_pos)
  have hpos : 0 < 3 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff) +
      15 * nl.cubicCoeff ^ 2 * (p.noiseScale * p.resHigh + p.noiseScale * p.resLow) := by
    rcases hBC_ne with hB | hC
    · by_cases hC0 : nl.cubicCoeff = 0
      · have hB2 : 0 < nl.quadCoeff ^ 2 := sq_pos_of_ne_zero hB
        rw [hC0]
        nlinarith
      · have hC2 : 0 < nl.cubicCoeff ^ 2 := sq_pos_of_ne_zero hC0
        have hterm : 0 < 15 * nl.cubicCoeff ^ 2 *
            (p.noiseScale * p.resHigh + p.noiseScale * p.resLow) := by positivity
        linarith
    · have hC2 : 0 < nl.cubicCoeff ^ 2 := sq_pos_of_ne_zero hC
      have hterm : 0 < 15 * nl.cubicCoeff ^ 2 *
          (p.noiseScale * p.resHigh + p.noiseScale * p.resLow) := by positivity
      linarith
  have hprod : 0 < (p.noiseScale * p.resHigh - p.noiseScale * p.resLow) *
      (3 * (nl.quadCoeff ^ 2 + 2 * nl.cubicCoeff) +
        15 * nl.cubicCoeff ^ 2 * (p.noiseScale * p.resHigh + p.noiseScale * p.resLow)) :=
    mul_pos hdiff hpos
  nlinarith

/-! ### Exact Total Distortion evaluation (Equation (4), `paper.md:82,119`) -/

/-- Exact Gaussian evaluation of literal Equation (4) (`paper.md:82`):
for `U ~ N(0, v)` with `v > 0`, `TD = √(3 B^2 + 15 C^2 v)`. -/
theorem totalDistortion_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hU : HasLaw U (gaussianReal 0 v) P) (nl : NonlinearityParams) :
    totalDistortion P nl U =
      Real.sqrt (3 * nl.quadCoeff ^ 2 + 15 * nl.cubicCoeff ^ 2 * (v : ℝ)) := by
  rw [totalDistortion_eq]
  have h4 : ∫ ω, (nl.quadCoeff * U ω ^ 2) ^ 2 ∂P = 3 * nl.quadCoeff ^ 2 * (v : ℝ) ^ 2 := by
    have heq : (fun ω ↦ (nl.quadCoeff * U ω ^ 2) ^ 2) = fun ω ↦ nl.quadCoeff ^ 2 * U ω ^ 4 := by
      ext ω; ring
    rw [heq, integral_const_mul, integral_pow_four_of_hasLaw_gaussian hU]
    ring
  have h6 : ∫ ω, (nl.cubicCoeff * U ω ^ 3) ^ 2 ∂P = 15 * nl.cubicCoeff ^ 2 * (v : ℝ) ^ 3 := by
    have heq : (fun ω ↦ (nl.cubicCoeff * U ω ^ 3) ^ 2) = fun ω ↦ nl.cubicCoeff ^ 2 * U ω ^ 6 := by
      ext ω; ring
    rw [heq, integral_const_mul, integral_pow_six_of_hasLaw_gaussian hU]
    ring
  rw [h4, h6, integral_pow_two_of_hasLaw_gaussian hU]
  have hfac : 3 * nl.quadCoeff ^ 2 * (v : ℝ) ^ 2 + 15 * nl.cubicCoeff ^ 2 * (v : ℝ) ^ 3 =
      (v : ℝ) ^ 2 * (3 * nl.quadCoeff ^ 2 + 15 * nl.cubicCoeff ^ 2 * (v : ℝ)) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv.le, mul_div_cancel_left₀ _ hv.ne']

/-- Exact Gaussian evaluation of the dimensionless RMS relative nonlinear distortion
`TD_RMS = √(3 B^2 v + 15 C^2 v^2)` for `U ~ N(0, v)` with `v > 0`. -/
theorem rmsRelativeDistortion_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hU : HasLaw U (gaussianReal 0 v) P) (nl : NonlinearityParams) :
    rmsRelativeDistortion P nl U =
      Real.sqrt (3 * nl.quadCoeff ^ 2 * (v : ℝ) + 15 * nl.cubicCoeff ^ 2 * (v : ℝ) ^ 2) := by
  rw [rmsRelativeDistortion_eq]
  have h4 : ∫ ω, (nl.quadCoeff * U ω ^ 2) ^ 2 ∂P = 3 * nl.quadCoeff ^ 2 * (v : ℝ) ^ 2 := by
    have heq : (fun ω ↦ (nl.quadCoeff * U ω ^ 2) ^ 2) = fun ω ↦ nl.quadCoeff ^ 2 * U ω ^ 4 := by
      ext ω; ring
    rw [heq, integral_const_mul, integral_pow_four_of_hasLaw_gaussian hU]
    ring
  have h6 : ∫ ω, (nl.cubicCoeff * U ω ^ 3) ^ 2 ∂P = 15 * nl.cubicCoeff ^ 2 * (v : ℝ) ^ 3 := by
    have heq : (fun ω ↦ (nl.cubicCoeff * U ω ^ 3) ^ 2) = fun ω ↦ nl.cubicCoeff ^ 2 * U ω ^ 6 := by
      ext ω; ring
    rw [heq, integral_const_mul, integral_pow_six_of_hasLaw_gaussian hU]
    ring
  rw [h4, h6, integral_pow_two_of_hasLaw_gaussian hU]
  have hfac : 3 * nl.quadCoeff ^ 2 * (v : ℝ) ^ 2 + 15 * nl.cubicCoeff ^ 2 * (v : ℝ) ^ 3 =
      (v : ℝ) * (3 * nl.quadCoeff ^ 2 * (v : ℝ) + 15 * nl.cubicCoeff ^ 2 * (v : ℝ) ^ 2) := by ring
  rw [hfac, Real.sqrt_mul hv.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hv).ne']

/-- Paper benchmark `D_2` (`B = 6 × 10^(-3)`, `C = 0`, `paper.md:10,119`) yields literal
Equation (4) total distortion `TD ∈ (1.00%, 1.05%)` (≈ 1.04%) on `U_H`. -/
theorem paper_D2_totalDistortion_bounds :
    let μ := gaussianReal 0 (paperParams.johnsonVarianceNNReal paperParams.resHigh)
    (1 : ℝ) / 100 < totalDistortion μ paperD2 id ∧
    totalDistortion μ paperD2 id < 105 / 10000 := by
  intro μ
  have hv : 0 < (paperParams.johnsonVarianceNNReal paperParams.resHigh : ℝ) := by
    rw [paperParams.coe_johnsonVarianceNNReal paperParams.resHigh_pos]
    exact paperParams.johnsonVariance_pos paperParams.resHigh_pos
  have hlaw : HasLaw (id : ℝ → ℝ) μ μ := ⟨aemeasurable_id, by simp⟩
  rw [totalDistortion_of_hasLaw hv hlaw paperD2]
  simp only [paperD2_quadCoeff, paperD2_cubicCoeff]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Paper benchmark `D_3` (`B = 0`, `C = 5 × 10^(-5)`, `paper.md:10,119`) yields literal
Equation (4) total distortion `TD ∈ (1.00%, 1.02%)` (≈ 1.02%) on `U_H`. -/
theorem paper_D3_totalDistortion_bounds :
    let μ := gaussianReal 0 (paperParams.johnsonVarianceNNReal paperParams.resHigh)
    (1 : ℝ) / 100 < totalDistortion μ paperD3 id ∧
    totalDistortion μ paperD3 id < 102 / 10000 := by
  intro μ
  have hv_eq : (paperParams.johnsonVarianceNNReal paperParams.resHigh : ℝ) = 2760 := by
    rw [paperParams.coe_johnsonVarianceNNReal paperParams.resHigh_pos,
        KLJNParams.johnsonVariance_eq, paperParams_noiseScale, paperParams_resHigh]
    norm_num
  have hv : 0 < (paperParams.johnsonVarianceNNReal paperParams.resHigh : ℝ) := by
    rw [hv_eq]; norm_num
  have hlaw : HasLaw (id : ℝ → ℝ) μ μ := ⟨aemeasurable_id, by simp⟩
  rw [totalDistortion_of_hasLaw hv hlaw paperD3, hv_eq]
  simp only [paperD3_quadCoeff, paperD3_cubicCoeff]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Paper benchmark `D_{2,3}` (`B = 10^(-6)`, `C = 5 × 10^(-5)`, `paper.md:10,119`) yields literal
Equation (4) total distortion `TD ∈ (1.00%, 1.02%)` (≈ 1.02%) on `U_H`. -/
theorem paper_D23_totalDistortion_bounds :
    let μ := gaussianReal 0 (paperParams.johnsonVarianceNNReal paperParams.resHigh)
    (1 : ℝ) / 100 < totalDistortion μ paperD23 id ∧
    totalDistortion μ paperD23 id < 102 / 10000 := by
  intro μ
  have hv_eq : (paperParams.johnsonVarianceNNReal paperParams.resHigh : ℝ) = 2760 := by
    rw [paperParams.coe_johnsonVarianceNNReal paperParams.resHigh_pos,
        KLJNParams.johnsonVariance_eq, paperParams_noiseScale, paperParams_resHigh]
    norm_num
  have hv : 0 < (paperParams.johnsonVarianceNNReal paperParams.resHigh : ℝ) := by
    rw [hv_eq]; norm_num
  have hlaw : HasLaw (id : ℝ → ℝ) μ μ := ⟨aemeasurable_id, by simp⟩
  rw [totalDistortion_of_hasLaw hv hlaw paperD23, hv_eq]
  simp only [paperD23_quadCoeff, paperD23_cubicCoeff]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-! ### Exact Net Power Flow Theorem (Section 2, Equation (5), `paper.md:86-98`) -/

/-- Main analytical net power-flow theorem (Section 2, Equations (3) and (5), `paper.md:71,89,98`):
for independent centered Gaussian thermal noise voltages `U_A ~ N(0, κ R_A)` and
`U_B ~ N(0, κ R_B)` passed through identical third-order nonlinear amplifiers
`U* = A (U + B U^2 + C U^3)`, the mean channel power flow from Alice to Bob equals
`A^2 κ^2 R_A R_B (R_A - R_B) / (R_A + R_B)^2 * (4 B^2 + 6 C + 15 C^2 κ (R_A + R_B))`. -/
theorem expected_nonlinearWirePower_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : KLJNParams) (nl : NonlinearityParams) {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    {U_A U_B : Ω → ℝ}
    (hUA : HasLaw U_A (gaussianReal 0 (p.johnsonVarianceNNReal R_A)) P)
    (hUB : HasLaw U_B (gaussianReal 0 (p.johnsonVarianceNNReal R_B)) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, nonlinearWirePower nl R_A R_B (U_A ω) (U_B ω) ∂P =
      nl.gain ^ 2 * p.noiseScale ^ 2 * R_A * R_B * (R_A - R_B) / (R_A + R_B) ^ 2 *
        powerFlowFactor p nl R_A R_B := by
  have hsum : R_A + R_B ≠ 0 := (add_pos hA hB).ne'
  set fA : Ω → ℝ := fun ω ↦ nonlinearOutput nl (U_A ω)
  set fB : Ω → ℝ := fun ω ↦ nonlinearOutput nl (U_B ω)
  have hsqA : Integrable (fun ω ↦ fA ω ^ 2) P := integrable_nonlinearOutput_sq_of_hasLaw hUA nl
  have hsqB : Integrable (fun ω ↦ fB ω ^ 2) P := integrable_nonlinearOutput_sq_of_hasLaw hUB nl
  have h1A : Integrable fA P := integrable_nonlinearOutput_of_hasLaw hUA nl
  have h1B : Integrable fB P := integrable_nonlinearOutput_of_hasLaw hUB nl
  have hind_nl : IndepFun fA fB P :=
    hind.comp (measurable_nonlinearOutput nl) (measurable_nonlinearOutput nl)
  have hAB : Integrable (fun ω ↦ fA ω * fB ω) P := hind_nl.integrable_mul h1A h1B
  have hmul : ∫ ω, fA ω * fB ω ∂P = (∫ ω, fA ω ∂P) * (∫ ω, fB ω ∂P) :=
    hind_nl.integral_fun_mul_eq_mul_integral
      ((measurable_nonlinearOutput nl).comp_aemeasurable hUA.aemeasurable).aestronglyMeasurable
      ((measurable_nonlinearOutput nl).comp_aemeasurable hUB.aemeasurable).aestronglyMeasurable
  have hexp : (fun ω ↦ nonlinearWirePower nl R_A R_B (U_A ω) (U_B ω)) =
      fun ω ↦ (R_B / (R_A + R_B) ^ 2) * fA ω ^ 2 +
        (-R_A / (R_A + R_B) ^ 2) * fB ω ^ 2 +
        ((R_A - R_B) / (R_A + R_B) ^ 2) * (fA ω * fB ω) := by
    ext ω
    rw [nonlinearWirePower_eq, wirePower_eq]
    field_simp [hsum]
    ring
  rw [hexp]
  have i1 : Integrable (fun ω ↦ (R_B / (R_A + R_B) ^ 2) * fA ω ^ 2) P := hsqA.const_mul _
  have i2 : Integrable (fun ω ↦ (-R_A / (R_A + R_B) ^ 2) * fB ω ^ 2) P := hsqB.const_mul _
  have i3 : Integrable (fun ω ↦ ((R_A - R_B) / (R_A + R_B) ^ 2) * (fA ω * fB ω)) P :=
    hAB.const_mul _
  have i12 : Integrable (fun ω ↦ (R_B / (R_A + R_B) ^ 2) * fA ω ^ 2 +
      (-R_A / (R_A + R_B) ^ 2) * fB ω ^ 2) P := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, hmul,
      expected_nonlinearOutput_of_hasLaw hUA nl, expected_nonlinearOutput_of_hasLaw hUB nl,
      expected_nonlinearOutput_sq_of_hasLaw hUA nl, expected_nonlinearOutput_sq_of_hasLaw hUB nl,
      p.coe_johnsonVarianceNNReal hA, p.coe_johnsonVarianceNNReal hB,
      KLJNParams.johnsonVariance_eq, KLJNParams.johnsonVariance_eq, powerFlowFactor_eq]
  field_simp [hsum]
  ring

/-- Canonical `noiseLaw` specialization of the exact net power-flow formula. -/
theorem expected_nonlinearWirePower_noiseLaw (p : KLJNParams) (nl : NonlinearityParams)
    {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) :
    ∫ x, nonlinearWirePower nl R_A R_B x.1 x.2 ∂(noiseLaw p R_A R_B) =
      nl.gain ^ 2 * p.noiseScale ^ 2 * R_A * R_B * (R_A - R_B) / (R_A + R_B) ^ 2 *
        powerFlowFactor p nl R_A R_B := by
  have hUA :
      HasLaw Prod.fst (gaussianReal 0 (p.johnsonVarianceNNReal R_A)) (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hUB :
      HasLaw Prod.snd (gaussianReal 0 (p.johnsonVarianceNNReal R_B)) (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact indepFun_prod measurable_id measurable_id
  exact expected_nonlinearWirePower_of_hasLaw p nl hA hB hUA hUB hind

/-- Antisymmetry of expected power flow between `LH` and `HL`:
`𝔼[P_w]_{LH} = -𝔼[P_w]_{HL}`. -/
theorem expected_nonlinearWirePower_LH_eq_neg_HL (p : KLJNParams) (nl : NonlinearityParams) :
    ∫ x, nonlinearWirePower nl p.resLow p.resHigh x.1 x.2 ∂(noiseLaw p p.resLow p.resHigh) =
      -(∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
        ∂(noiseLaw p p.resHigh p.resLow)) := by
  rw [expected_nonlinearWirePower_noiseLaw p nl p.resLow_pos p.resHigh_pos,
      expected_nonlinearWirePower_noiseLaw p nl p.resHigh_pos p.resLow_pos,
      powerFlowFactor_comm p nl p.resLow p.resHigh]
  ring

/-- In the symmetric insecure bit situations `HH` and `LL` (`R_A = R_B`), the mean net power flow
is identically zero even under arbitrary amplifier nonlinearity. -/
theorem expected_nonlinearWirePower_diag_eq_zero (p : KLJNParams) (nl : NonlinearityParams)
    {R : ℝ} (hR : 0 < R) :
    ∫ x, nonlinearWirePower nl R R x.1 x.2 ∂(noiseLaw p R R) = 0 := by
  rw [expected_nonlinearWirePower_noiseLaw p nl hR hR]
  ring

/-! ### Exact sign characterization and regime theorems (`D_2`, `D_3`, `D_{2,3}`, negative cubic) -/

private lemma hl_prefactor_pos (p : KLJNParams) {nl : NonlinearityParams} (hgain : nl.gain ≠ 0) :
    0 < nl.gain ^ 2 * p.noiseScale ^ 2 * p.resHigh * p.resLow *
      (p.resHigh - p.resLow) / (p.resHigh + p.resLow) ^ 2 := by
  have hA2 : 0 < nl.gain ^ 2 := sq_pos_of_ne_zero hgain
  have hκ2 : 0 < p.noiseScale ^ 2 := sq_pos_of_pos p.noiseScale_pos
  have hH : 0 < p.resHigh := p.resHigh_pos
  have hL : 0 < p.resLow := p.resLow_pos
  have hdiff : 0 < p.resHigh - p.resLow := sub_pos.mpr p.resLow_lt_resHigh
  have hsum2 : 0 < (p.resHigh + p.resLow) ^ 2 := sq_pos_of_pos (add_pos hH hL)
  positivity

/-- Exact positivity criterion for `HL` power flow: when `A ≠ 0`, `𝔼[P_w]_{HL} > 0` iff
`4 B^2 + 6 C + 15 C^2 κ (R_H + R_L) > 0`. -/
theorem expected_nonlinearWirePower_HL_pos_iff (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) :
    0 < ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2 ∂(noiseLaw p p.resHigh p.resLow) ↔
      0 < powerFlowFactor p nl p.resHigh p.resLow := by
  rw [expected_nonlinearWirePower_noiseLaw p nl p.resHigh_pos p.resLow_pos]
  exact mul_pos_iff_of_pos_left (hl_prefactor_pos p hgain)

/-- Exact negativity criterion for `HL` power flow: when `A ≠ 0`, `𝔼[P_w]_{HL} < 0` iff
`4 B^2 + 6 C + 15 C^2 κ (R_H + R_L) < 0`. -/
theorem expected_nonlinearWirePower_HL_neg_iff (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) :
    ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2 ∂(noiseLaw p p.resHigh p.resLow) < 0 ↔
      powerFlowFactor p nl p.resHigh p.resLow < 0 := by
  rw [expected_nonlinearWirePower_noiseLaw p nl p.resHigh_pos p.resLow_pos]
  have hp := hl_prefactor_pos p hgain
  constructor <;> intro h <;> nlinarith

/-- Case `D_2` (Section 2 and Section 3, `paper.md:94-98,114`): for any nonzero second-order
nonlinearity `B ≠ 0` (`C = 0`, `A ≠ 0`), the net power flow is strictly positive in `HL` and
strictly negative in `LH`, regardless of the sign of `B`. -/
theorem expected_nonlinearWirePower_HL_pos_D2 (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hB : nl.quadCoeff ≠ 0) (hC : nl.cubicCoeff = 0) :
    0 < ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2 ∂(noiseLaw p p.resHigh p.resLow) ∧
    ∫ x, nonlinearWirePower nl p.resLow p.resHigh x.1 x.2 ∂(noiseLaw p p.resLow p.resHigh) < 0 := by
  have hfac : 0 < powerFlowFactor p nl p.resHigh p.resLow := by
    rw [powerFlowFactor_eq, hC]
    have hB2 : 0 < nl.quadCoeff ^ 2 := sq_pos_of_ne_zero hB
    linarith
  have hHL := (expected_nonlinearWirePower_HL_pos_iff p hgain).mpr hfac
  refine ⟨hHL, ?_⟩
  rw [expected_nonlinearWirePower_LH_eq_neg_HL]
  linarith

/-- Case `D_3` (Section 2 and Section 3, `paper.md:94-98,115`): for any positive third-order
nonlinearity `C > 0` (`B = 0`, `A ≠ 0`), the net power flow is strictly positive in `HL` and
strictly negative in `LH`. -/
theorem expected_nonlinearWirePower_HL_pos_D3 (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hB : nl.quadCoeff = 0) (hC : 0 < nl.cubicCoeff) :
    0 < ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2 ∂(noiseLaw p p.resHigh p.resLow) ∧
    ∫ x, nonlinearWirePower nl p.resLow p.resHigh x.1 x.2 ∂(noiseLaw p p.resLow p.resHigh) < 0 := by
  have hfac : 0 < powerFlowFactor p nl p.resHigh p.resLow := by
    rw [powerFlowFactor_eq, hB]
    have hsum : 0 < p.resHigh + p.resLow := add_pos p.resHigh_pos p.resLow_pos
    have hκ : 0 < p.noiseScale := p.noiseScale_pos
    positivity
  have hHL := (expected_nonlinearWirePower_HL_pos_iff p hgain).mpr hfac
  refine ⟨hHL, ?_⟩
  rw [expected_nonlinearWirePower_LH_eq_neg_HL]
  linarith

/-- Case `D_{2,3}` (Section 2 and Section 3, `paper.md:94-98,116`): for any combined nonlinearity
with `C ≥ 0` and `(B, C) ≠ (0, 0)` (in particular for positive `B` and `C`), `HL` yields strictly
positive net power flow and `LH` yields strictly negative net power flow. -/
theorem expected_nonlinearWirePower_HL_pos_D23 (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hC_nonneg : 0 ≤ nl.cubicCoeff)
    (hBC : nl.quadCoeff ≠ 0 ∨ nl.cubicCoeff ≠ 0) :
    0 < ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2 ∂(noiseLaw p p.resHigh p.resLow) ∧
    ∫ x, nonlinearWirePower nl p.resLow p.resHigh x.1 x.2 ∂(noiseLaw p p.resLow p.resHigh) < 0 := by
  have hfac : 0 < powerFlowFactor p nl p.resHigh p.resLow := by
    rw [powerFlowFactor_eq]
    have hterm : 0 ≤ 15 * nl.cubicCoeff ^ 2 * p.noiseScale * (p.resHigh + p.resLow) := by
      have hsum : 0 < p.resHigh + p.resLow := add_pos p.resHigh_pos p.resLow_pos
      have hκ : 0 < p.noiseScale := p.noiseScale_pos
      positivity
    rcases hBC with hB | hC
    · have hB2 : 0 < nl.quadCoeff ^ 2 := sq_pos_of_ne_zero hB
      linarith
    · have hCpos : 0 < nl.cubicCoeff := lt_of_le_of_ne hC_nonneg (Ne.symm hC)
      have hB2 : 0 ≤ nl.quadCoeff ^ 2 := sq_nonneg _
      linarith
  have hHL := (expected_nonlinearWirePower_HL_pos_iff p hgain).mpr hfac
  refine ⟨hHL, ?_⟩
  rw [expected_nonlinearWirePower_LH_eq_neg_HL]
  linarith

/-- Negative-coefficient power-flow reversal (Section 2, `paper.md:98`): for pure cubic
nonlinearity `B = 0` with `-2 / (5 κ (R_H + R_L)) < C < 0`, `HL` yields strictly negative net
power flow and `LH` yields strictly positive net power flow (yielding the inverse key under Eve's
positive-power rule). -/
theorem expected_nonlinearWirePower_HL_neg_of_neg_cubic (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hB : nl.quadCoeff = 0) (hC_neg : nl.cubicCoeff < 0)
    (hC_gt : -2 / (5 * p.noiseScale * (p.resHigh + p.resLow)) < nl.cubicCoeff) :
    ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2 ∂(noiseLaw p p.resHigh p.resLow) < 0 ∧
    0 < ∫ x, nonlinearWirePower nl p.resLow p.resHigh x.1 x.2 ∂(noiseLaw p p.resLow p.resHigh) := by
  have hden : 0 < 5 * p.noiseScale * (p.resHigh + p.resLow) := by
    have hsum : 0 < p.resHigh + p.resLow := add_pos p.resHigh_pos p.resLow_pos
    have hκ : 0 < p.noiseScale := p.noiseScale_pos
    positivity
  have hbr : 0 < 2 + 5 * nl.cubicCoeff * p.noiseScale * (p.resHigh + p.resLow) := by
    have h1 : -2 < nl.cubicCoeff * (5 * p.noiseScale * (p.resHigh + p.resLow)) :=
      (div_lt_iff₀ hden).mp hC_gt
    linarith
  have hfac : powerFlowFactor p nl p.resHigh p.resLow < 0 := by
    rw [powerFlowFactor_eq, hB]
    have hrewrite : 4 * (0 : ℝ) ^ 2 + 6 * nl.cubicCoeff +
        15 * nl.cubicCoeff ^ 2 * p.noiseScale * (p.resHigh + p.resLow) =
        3 * nl.cubicCoeff * (2 + 5 * nl.cubicCoeff * p.noiseScale * (p.resHigh + p.resLow)) := by
      ring
    rw [hrewrite]
    exact mul_neg_of_neg_of_pos (by linarith) hbr
  have hHL := (expected_nonlinearWirePower_HL_neg_iff p hgain).mpr hfac
  refine ⟨hHL, ?_⟩
  rw [expected_nonlinearWirePower_LH_eq_neg_HL]
  linarith

/-- Analytical explanation of Figure 5 (`paper.md:163`): for the paper's benchmark parameters
`D_2`, `D_3`, `D_{2,3}` at every positive effective temperature `T > 0`, the expected `HL` net
power flow is strictly ordered `0 < 𝔼[P_w]^{D_2} < (1/2) 𝔼[P_w]^{D_3} < 𝔼[P_w]^{D_{2,3}}`. -/
theorem paper_powerFlow_D2_lt_D3_lt_D23 (T : ℝ) (hT : 0 < T) :
    let p := paperParams.withTemp T hT
    let P_D2 := ∫ x, nonlinearWirePower paperD2 p.resHigh p.resLow x.1 x.2
      ∂(noiseLaw p p.resHigh p.resLow)
    let P_D3 := ∫ x, nonlinearWirePower paperD3 p.resHigh p.resLow x.1 x.2
      ∂(noiseLaw p p.resHigh p.resLow)
    let P_D23 := ∫ x, nonlinearWirePower paperD23 p.resHigh p.resLow x.1 x.2
      ∂(noiseLaw p p.resHigh p.resLow)
    0 < P_D2 ∧ 2 * P_D2 < P_D3 ∧ P_D3 < P_D23 := by
  intro p P_D2 P_D3 P_D23
  have hpref : 0 < p.noiseScale ^ 2 * p.resHigh * p.resLow *
      (p.resHigh - p.resLow) / (p.resHigh + p.resLow) ^ 2 := by
    have h1 := hl_prefactor_pos p (nl := paperD2) (by simp)
    simpa [paperD2_gain] using h1
  have h2 : P_D2 = (p.noiseScale ^ 2 * p.resHigh * p.resLow *
      (p.resHigh - p.resLow) / (p.resHigh + p.resLow) ^ 2) *
      powerFlowFactor p paperD2 p.resHigh p.resLow := by
    dsimp only [P_D2]
    rw [expected_nonlinearWirePower_noiseLaw p paperD2 p.resHigh_pos p.resLow_pos]
    simp [paperD2_gain]
  have h3 : P_D3 = (p.noiseScale ^ 2 * p.resHigh * p.resLow *
      (p.resHigh - p.resLow) / (p.resHigh + p.resLow) ^ 2) *
      powerFlowFactor p paperD3 p.resHigh p.resLow := by
    dsimp only [P_D3]
    rw [expected_nonlinearWirePower_noiseLaw p paperD3 p.resHigh_pos p.resLow_pos]
    simp [paperD3_gain]
  have h23 : P_D23 = (p.noiseScale ^ 2 * p.resHigh * p.resLow *
      (p.resHigh - p.resLow) / (p.resHigh + p.resLow) ^ 2) *
      powerFlowFactor p paperD23 p.resHigh p.resLow := by
    dsimp only [P_D23]
    rw [expected_nonlinearWirePower_noiseLaw p paperD23 p.resHigh_pos p.resLow_pos]
    simp [paperD23_gain]
  have hκsum : 0 < p.noiseScale * (p.resHigh + p.resLow) :=
    mul_pos p.noiseScale_pos (add_pos p.resHigh_pos p.resLow_pos)
  have hf2_pos : 0 < powerFlowFactor p paperD2 p.resHigh p.resLow := by
    rw [powerFlowFactor_eq]
    simp only [paperD2_quadCoeff, paperD2_cubicCoeff]
    norm_num
  have hf2_lt_f3 : 2 * powerFlowFactor p paperD2 p.resHigh p.resLow <
      powerFlowFactor p paperD3 p.resHigh p.resLow := by
    rw [powerFlowFactor_eq, powerFlowFactor_eq]
    simp only [paperD2_quadCoeff, paperD2_cubicCoeff, paperD3_quadCoeff, paperD3_cubicCoeff]
    have htail : 0 < 15 * ((5 : ℝ) / 100000) ^ 2 * p.noiseScale * (p.resHigh + p.resLow) := by
      have hpos : 0 < 15 * ((5 : ℝ) / 100000) ^ 2 := by norm_num
      have := mul_pos hpos hκsum
      linarith
    linarith
  have hf3_lt_f23 : powerFlowFactor p paperD3 p.resHigh p.resLow <
      powerFlowFactor p paperD23 p.resHigh p.resLow := by
    rw [powerFlowFactor_eq, powerFlowFactor_eq]
    simp only [paperD3_quadCoeff, paperD3_cubicCoeff, paperD23_quadCoeff, paperD23_cubicCoeff]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    exact mul_pos hpref hf2_pos
  · rw [h2, h3]
    nlinarith
  · rw [h3, h23]
    exact mul_lt_mul_of_pos_left hf3_lt_f23 hpref

end Papers.arxiv_2108_09370

end
