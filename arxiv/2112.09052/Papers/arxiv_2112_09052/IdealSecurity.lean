module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiana Chamon, "Random Number
   Generator, Zero-Crossing, and Nonlinearity Attacks against the Kirchhoff-Law-Johnson-Noise
   (KLJN) Secure Key Exchange Protocol", arXiv:2112.09052, https://arxiv.org/abs/2112.09052.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2112_09052.Defs

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Johnson Noise, Emulation, and Ideal KLJN Unconditional Security (`arXiv:2112.09052`)

Probabilistic derivation of the Johnson wire mean-square voltage formula (Eq. `\ref{meansquare}`),
thermal-equilibrium zero mean power flow, independence of wire voltage and current, exact
information-theoretic indistinguishability of the `HL` and `LH` secure states under ideal
independent Gaussian thermal noise (Section 1.2, `main.tex:76-117`), and the Gaussian noise
emulation scaling/averaging identities of Section 3.1 (`main.tex:166-190`), proved under standard
Lean axioms.

## Main results

- `Papers.arxiv_2112_09052.wireVoltage_hasLaw` and
  `Papers.arxiv_2112_09052.wireVoltage_second_moment_eq_johnson`: derivation of Eq.
  `\ref{meansquare}` (`E[U_w²] = 4 k T_eff R_p Δf_B`) from Eqs. `\ref{Uw}`, `\ref{Iw}`,
  and `\ref{Rp}`.
- `Papers.arxiv_2112_09052.wireCurrent_hasLaw`: exact Gaussian law of the wire current `I_w`.
- `Papers.arxiv_2112_09052.wireVoltage_wireCurrent_cov_eq_zero` and
  `Papers.arxiv_2112_09052.wirePower_integral_eq_zero`: zero covariance and zero mean power flow
  `E[P_w] = 0` in thermal equilibrium.
- `Papers.arxiv_2112_09052.wireVoltage_indep_wireCurrent` and
  `Papers.arxiv_2112_09052.wire_joint_hasLaw`: independence and exact product Gaussian joint law
  of `(U_w, I_w)`.
- `Papers.arxiv_2112_09052.IsKLJNNoiseProcess.iIndepFun_timeSlices`: mutual independence of the
  `n` Nyquist time slices of the 4-channel noise process.
- `Papers.arxiv_2112_09052.kljn_secure_states_wire_identDistrib` and
  `Papers.arxiv_2112_09052.kljn_secure_states_trace_identDistrib`: exact distributional equality
  of single-sample and `n`-sample wire observables `(U_w, I_w)` under `HL` and `LH` (ideal KLJN
  passive-eavesdropper security, `main.tex:112-116`).
- `Papers.arxiv_2112_09052.ensembleAverage_hasLaw_gaussianReal` and
  `Papers.arxiv_2112_09052.johnsonScale_hasLaw_gaussianReal`: Gaussianity preservation under
  ensemble averaging and RMS Johnson scaling (`main.tex:173, 190`).
-/

public section

namespace Papers.arxiv_2112_09052

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma hasLaw_const_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    HasLaw (fun ω ↦ a * X ω) (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v)) P := by
  refine ⟨(measurable_const_mul a).comp_aemeasurable hX.aemeasurable, ?_⟩
  change P.map ((a * ·) ∘ X) = gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v)
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable hX.aemeasurable,
    hX.map_eq, gaussianReal_map_const_mul, mul_zero]

private lemma hasLaw_linearComb_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {uA uB : Ω → ℝ} {vA vB : ℝ≥0}
    (hA : HasLaw uA (gaussianReal 0 vA) P) (hB : HasLaw uB (gaussianReal 0 vB) P)
    (hind : IndepFun uA uB P) (a b : ℝ) :
    HasLaw (fun ω ↦ a * uA ω + b * uB ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * vA +
        NNReal.mk (b ^ 2) (sq_nonneg b) * vB)) P := by
  have hA' := hasLaw_const_mul_gaussianReal hA a
  have hB' := hasLaw_const_mul_gaussianReal hB b
  have hind' : IndepFun (fun ω ↦ a * uA ω) (fun ω ↦ b * uB ω) P :=
    hind.comp (measurable_const_mul a) (measurable_const_mul b)
  refine ⟨hA'.aemeasurable.add hB'.aemeasurable, ?_⟩
  have hadd := gaussianReal_add_gaussianReal_of_indepFun hind' hA' hB'
  simpa [Pi.add_def, zero_add] using hadd

/-! ### Exact Gaussian Laws of Wire Voltage and Wire Current -/

/-- Under independent centered Gaussian Johnson noise voltages `(U_A, U_B)`, the wire voltage
`U_w = I_w R_B + U_B` follows `N(0, 4 k T_eff R_p Δf_B)` (`main.tex:88-104`,
Eqs. `\ref{Uw}`, `\ref{Iw}`, `\ref{meansquare}`, `\ref{Rp}`). -/
theorem wireVoltage_hasLaw {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit} {s : KLJNState}
    {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    HasLaw (fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω))
      (gaussianReal 0 (wireVoltageVar c s)) P := by
  have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
  set a : ℝ := c.res s.2 / (c.res s.1 + c.res s.2)
  set b : ℝ := c.res s.1 / (c.res s.1 + c.res s.2)
  have hfun : (fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω)) =
      fun ω ↦ a * uA ω + b * uB ω := by
    funext ω
    rw [wireVoltage_eq_weighted_avg hsum]
    simp only [a, b]
    ring
  rw [hfun]
  have hlin := hasLaw_linearComb_gaussianReal h.lawA h.lawB h.indep a b
  have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * c.johnsonVar s.1 +
      NNReal.mk (b ^ 2) (sq_nonneg b) * c.johnsonVar s.2 = wireVoltageVar c s := by
    apply NNReal.eq
    push_cast
    rw [KLJNCircuit.coe_johnsonVar, KLJNCircuit.coe_johnsonVar, coe_wireVoltageVar,
      wireMeanSquareVoltage_eq, KLJNCircuit.johnsonVariance_eq, KLJNCircuit.johnsonVariance_eq,
      parallelResistance_eq]
    simp only [a, b]
    field_simp [hsum]
    ring
  simpa [hvar] using hlin

/-- Under independent centered Gaussian Johnson noise voltages `(U_A, U_B)`, the wire current
`I_w = (U_A - U_B) / (R_A + R_B)` follows `N(0, 4 k T_eff Δf_B / (R_A + R_B))`
(`main.tex:92`). -/
theorem wireCurrent_hasLaw {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit} {s : KLJNState}
    {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    HasLaw (fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω))
      (gaussianReal 0 (wireCurrentVar c s)) P := by
  have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
  set a : ℝ := 1 / (c.res s.1 + c.res s.2)
  set b : ℝ := -(1 / (c.res s.1 + c.res s.2))
  have hfun : (fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)) =
      fun ω ↦ a * uA ω + b * uB ω := by
    funext ω
    rw [wireCurrent_eq]
    simp only [a, b]
    ring
  rw [hfun]
  have hlin := hasLaw_linearComb_gaussianReal h.lawA h.lawB h.indep a b
  have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * c.johnsonVar s.1 +
      NNReal.mk (b ^ 2) (sq_nonneg b) * c.johnsonVar s.2 = wireCurrentVar c s := by
    apply NNReal.eq
    push_cast
    rw [KLJNCircuit.coe_johnsonVar, KLJNCircuit.coe_johnsonVar, coe_wireCurrentVar,
      KLJNCircuit.johnsonVariance_eq, KLJNCircuit.johnsonVariance_eq, KLJNCircuit.johnsonFactor_eq]
    simp only [a, b]
    field_simp [hsum]
  simpa [hvar] using hlin

/-- Zero mean of the wire voltage `E[U_w] = 0`. -/
theorem wireVoltage_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    ∫ ω, wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω) ∂P = 0 := by
  rw [(wireVoltage_hasLaw h).integral_eq, integral_id_gaussianReal]

/-- Zero mean of the wire current `E[I_w] = 0`. -/
theorem wireCurrent_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    ∫ ω, wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω) ∂P = 0 := by
  rw [(wireCurrent_hasLaw h).integral_eq, integral_id_gaussianReal]

/-- Variance of the wire voltage equals `U_{w,eff}² = 4 k T_eff R_p Δf_B`
(`main.tex:98`, Eq. `\ref{meansquare}`). -/
theorem wireVoltage_variance_eq_johnson {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    Var[fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω); P] =
      wireMeanSquareVoltage c s := by
  rw [(wireVoltage_hasLaw h).variance_eq, variance_id_gaussianReal, coe_wireVoltageVar]

/-- Exact second moment derivation of the Johnson formula (Eq. `\ref{meansquare}`, `main.tex:98`):
`E[U_w²] = 4 k T_eff R_p Δf_B`. -/
theorem wireVoltage_second_moment_eq_johnson {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    ∫ ω, (wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω)) ^ 2 ∂P =
      4 * c.boltzmann * c.tempEff * parallelResistance (c.res s.1) (c.res s.2) * c.bandwidth := by
  have hlaw := wireVoltage_hasLaw h
  have hsq : (fun ω ↦ (wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω)) ^ 2) =
      (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω)) := rfl
  rw [hsq, hlaw.integral_comp (by fun_prop), TauCeti.Probability.integral_sq_gaussianReal,
    coe_wireVoltageVar, wireMeanSquareVoltage_eq]
  ring

/-- Variance of the wire current equals `4 k T_eff Δf_B / (R_A + R_B)`. -/
theorem wireCurrent_variance_eq {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    Var[fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω); P] =
      c.johnsonFactor / (c.res s.1 + c.res s.2) := by
  rw [(wireCurrent_hasLaw h).variance_eq, variance_id_gaussianReal, coe_wireCurrentVar]

/-! ### Thermal Equilibrium: Zero Covariance, Zero Mean Power, and `U_w ⟂ I_w` -/

/-- Thermal equilibrium identity: the covariance between instantaneous wire voltage `U_w` and
wire current `I_w` vanishes identically (`cov[U_w, I_w] = 0`). -/
theorem wireVoltage_wireCurrent_cov_eq_zero {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    cov[fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω),
      fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω); P] = 0 := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
  have hmemA : MemLp uA 2 P := h.lawA.hasGaussianLaw.memLp_two
  have hmemB : MemLp uB 2 P := h.lawB.hasGaussianLaw.memLp_two
  set a : ℝ := c.res s.2 / (c.res s.1 + c.res s.2)
  set b : ℝ := c.res s.1 / (c.res s.1 + c.res s.2)
  set d : ℝ := 1 / (c.res s.1 + c.res s.2)
  have hU : (fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω)) =
      (fun ω ↦ a * uA ω) + (fun ω ↦ b * uB ω) := by
    funext ω; rw [Pi.add_apply, wireVoltage_eq_weighted_avg hsum]; simp only [a, b]; ring
  have hI : (fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)) =
      (fun ω ↦ d * uA ω) + (fun ω ↦ (-d) * uB ω) := by
    funext ω; rw [Pi.add_apply, wireCurrent_eq]; simp only [d]; ring
  rw [hU, hI]
  have hma : MemLp (fun ω ↦ a * uA ω) 2 P := hmemA.const_mul a
  have hmb : MemLp (fun ω ↦ b * uB ω) 2 P := hmemB.const_mul b
  have hmdA : MemLp (fun ω ↦ d * uA ω) 2 P := hmemA.const_mul d
  have hmdB : MemLp (fun ω ↦ (-d) * uB ω) 2 P := hmemB.const_mul (-d)
  rw [covariance_add_left hma hmb (hmdA.add hmdB),
    covariance_add_right hma hmdA hmdB,
    covariance_add_right hmb hmdA hmdB,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_self hmemA.aestronglyMeasurable.aemeasurable,
    covariance_self hmemB.aestronglyMeasurable.aemeasurable,
    h.indep.covariance_eq_zero hmemA hmemB,
    h.indep.symm.covariance_eq_zero hmemB hmemA,
    h.lawA.variance_eq, variance_id_gaussianReal, KLJNCircuit.coe_johnsonVar,
    h.lawB.variance_eq, variance_id_gaussianReal, KLJNCircuit.coe_johnsonVar,
    KLJNCircuit.johnsonVariance_eq, KLJNCircuit.johnsonVariance_eq]
  simp only [a, b, d]
  field_simp [hsum]
  ring

/-- Second-Law thermal equilibrium: the expected instantaneous power flow `E[P_w] = E[U_w I_w]`
between Alice and Bob is zero. -/
theorem wirePower_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    ∫ ω, wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω) ∂P = 0 := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hU_mem : MemLp (fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω)) 2 P :=
    (wireVoltage_hasLaw h).hasGaussianLaw.memLp_two
  have hI_mem : MemLp (fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)) 2 P :=
    (wireCurrent_hasLaw h).hasGaussianLaw.memLp_two
  have hcov := wireVoltage_wireCurrent_cov_eq_zero h
  rw [covariance_eq_sub hU_mem hI_mem, wireVoltage_integral_eq_zero h,
    wireCurrent_integral_eq_zero h] at hcov
  have hmul : (fun ω ↦ wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω)) =
      (fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω)) *
        (fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)) := by
    funext ω; exact wirePower_eq_mul _ _ _ _
  rw [hmul]
  linarith

/-- Joint Gaussianity and zero covariance imply that instantaneous wire voltage `U_w` and wire
current `I_w` are statistically independent (`U_w ⟂ I_w`). -/
theorem wireVoltage_indep_wireCurrent {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    IndepFun (fun ω ↦ wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω))
      (fun ω ↦ wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)) P := by
  have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
  have hpair : HasGaussianLaw (fun ω ↦ (uA ω, uB ω)) P :=
    h.indep.hasGaussianLaw h.lawA.hasGaussianLaw h.lawB.hasGaussianLaw
  let a : ℝ := c.res s.2 / (c.res s.1 + c.res s.2)
  let b : ℝ := c.res s.1 / (c.res s.1 + c.res s.2)
  let d : ℝ := 1 / (c.res s.1 + c.res s.2)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (d • ContinuousLinearMap.fst ℝ ℝ ℝ - d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasGaussianLaw (fun ω ↦ L (uA ω, uB ω)) P := hpair.map_fun L
  have hEq : (fun ω ↦ L (uA ω, uB ω)) =
      fun ω ↦ (wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω),
        wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)) := by
    funext ω
    apply Prod.ext
    · change a * uA ω + b * uB ω = _
      rw [wireVoltage_eq_weighted_avg hsum]
      simp only [a, b]
      ring
    · change d * uA ω - d * uB ω = _
      rw [wireCurrent_eq]
      simp only [d]
      ring
  rw [hEq] at hL
  exact hL.indepFun_of_covariance_eq_zero (wireVoltage_wireCurrent_cov_eq_zero h)

/-- Exact product Gaussian joint law of the wire observables `(U_w, I_w)`. -/
theorem wire_joint_hasLaw {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit} {s : KLJNState}
    {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    HasLaw (fun ω ↦ (wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω),
        wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)))
      ((gaussianReal 0 (wireVoltageVar c s)).prod (gaussianReal 0 (wireCurrentVar c s))) P := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hU := wireVoltage_hasLaw h
  have hI := wireCurrent_hasLaw h
  have hind := wireVoltage_indep_wireCurrent h
  refine ⟨hU.aemeasurable.prodMk hI.aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hI.aemeasurable).mp hind,
    hU.map_eq, hI.map_eq]

/-! ### Multi-Sample Time-Slice Independence and Ideal KLJN Security (`main.tex:112-116`) -/

/-- Mutual independence of the `n` Nyquist time slices `j ↦ (ch ↦ u j ch ω)` of a multi-sample
KLJN Gaussian noise process (`main.tex:196`). -/
theorem IsKLJNNoiseProcess.iIndepFun_timeSlices {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {n : ℕ} {P : Measure Ω} {u : Fin n → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c n P u) :
    iIndepFun (fun (j : Fin n) (ω : Ω) (ch : NoiseChannel) ↦ u j ch ω) P := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hmeas_all : ∀ p : Fin n × NoiseChannel, AEMeasurable (fun ω ↦ u p.1 p.2 ω) P :=
    fun p ↦ (h.law p.1 p.2).aemeasurable
  have hmeas_slice : ∀ j : Fin n, AEMeasurable (fun ω (ch : NoiseChannel) ↦ u j ch ω) P :=
    fun j ↦ AEMeasurable.of_eval (fun ch ↦ (h.law j ch).aemeasurable)
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas_slice]
  let μ : Fin n × NoiseChannel → Measure ℝ := fun p ↦ gaussianReal 0 (c.johnsonVar p.2.2)
  have hflat : P.map (fun ω (p : Fin n × NoiseChannel) ↦ u p.1 p.2 ω) = Measure.pi μ := by
    rw [h.indep.map_fun_eq_pi_map hmeas_all]
    congr 1
    funext p
    exact (h.law p.1 p.2).map_eq
  have hslice_map : ∀ j : Fin n,
      P.map (fun ω (ch : NoiseChannel) ↦ u j ch ω) = Measure.pi (fun ch ↦ μ (j, ch)) := by
    intro j
    rw [(h.snapshot j).indep.map_fun_eq_pi_map (fun ch ↦ (h.law j ch).aemeasurable)]
    congr 1
    funext ch
    exact (h.law j ch).map_eq
  have hpi_eq : Measure.pi (fun j : Fin n ↦ P.map (fun ω ch ↦ u j ch ω)) =
      Measure.pi (fun j : Fin n ↦ Measure.pi (fun ch : NoiseChannel ↦ μ (j, ch))) := by
    congr 1; funext j; exact hslice_map j
  rw [hpi_eq]
  let e : (Fin n × NoiseChannel → ℝ) ≃ᵐ (Fin n → NoiseChannel → ℝ) :=
    { toEquiv := Equiv.curry (Fin n) NoiseChannel ℝ
      measurable_toFun := Measurable.of_eval fun j ↦ Measurable.of_eval fun ch ↦
        measurable_pi_apply (j, ch)
      measurable_invFun := Measurable.of_eval fun (p : Fin n × NoiseChannel) ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hcomp : P.map (fun ω (j : Fin n) (ch : NoiseChannel) ↦ u j ch ω) =
      (Measure.pi μ).map e := by
    rw [← hflat, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (AEMeasurable.of_eval hmeas_all)]
    rfl
  rw [hcomp]
  apply e.symm.map_measurableEquiv_injective
  rw [Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
    Measure.map_id]
  refine Measure.pi_eq (μ := μ) fun s hs ↦ ?_
  rw [Measure.map_apply e.symm.measurable (.univ_pi hs)]
  have hpre : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : Fin n ↦ Set.univ.pi (fun ch : NoiseChannel ↦ s (j, ch))) := by
    ext f
    simp [e]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p ↦ μ p (s p)).symm

/-- Exact information-theoretic indistinguishability of the two secure states `HL` and `LH`
for a passive eavesdropper observing `(U_w, I_w)` at a single time step under ideal independent
Gaussian Johnson noise (`main.tex:112-116`, Fig. `\ref{threelevels}`). -/
theorem kljn_secure_states_wire_identDistrib {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) :
    P.map (fun ω ↦ (stateWireVoltage c stateHL (fun ch ↦ u ch ω),
        stateWireCurrent c stateHL (fun ch ↦ u ch ω))) =
      P.map (fun ω ↦ (stateWireVoltage c stateLH (fun ch ↦ u ch ω),
        stateWireCurrent c stateLH (fun ch ↦ u ch ω))) := by
  have hHL := wire_joint_hasLaw (h.pair stateHL)
  have hLH := wire_joint_hasLaw (h.pair stateLH)
  have h1 : P.map (fun ω ↦ (stateWireVoltage c stateHL (fun ch ↦ u ch ω),
      stateWireCurrent c stateHL (fun ch ↦ u ch ω))) =
      (gaussianReal 0 (wireVoltageVar c stateHL)).prod
        (gaussianReal 0 (wireCurrentVar c stateHL)) := by
    simpa [stateWireVoltage_eq, stateWireCurrent_eq] using hHL.map_eq
  have h2 : P.map (fun ω ↦ (stateWireVoltage c stateLH (fun ch ↦ u ch ω),
      stateWireCurrent c stateLH (fun ch ↦ u ch ω))) =
      (gaussianReal 0 (wireVoltageVar c stateLH)).prod
        (gaussianReal 0 (wireCurrentVar c stateLH)) := by
    simpa [stateWireVoltage_eq, stateWireCurrent_eq] using hLH.map_eq
  rw [h1, h2]
  have hvU : wireVoltageVar c stateLH = wireVoltageVar c stateHL :=
    wireVoltageVar_symm c stateHL
  have hvI : wireCurrentVar c stateLH = wireCurrentVar c stateHL :=
    wireCurrentVar_symm c stateHL
  rw [hvU, hvI]

/-- Multi-sample passive-eavesdropper security of ideal KLJN: across `n` independent Nyquist
samples, the joint distribution of the entire wire trajectory `j ↦ (U_w(j), I_w(j))` is
identical under `HL` and `LH` (`main.tex:112-116, 196`). -/
theorem kljn_secure_states_trace_identDistrib {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {n : ℕ} {P : Measure Ω} {u : Fin n → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c n P u) :
    P.map (fun ω (j : Fin n) ↦ (stateWireVoltage c stateHL (fun ch ↦ u j ch ω),
        stateWireCurrent c stateHL (fun ch ↦ u j ch ω))) =
      P.map (fun ω (j : Fin n) ↦ (stateWireVoltage c stateLH (fun ch ↦ u j ch ω),
        stateWireCurrent c stateLH (fun ch ↦ u j ch ω))) := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hstate : ∀ s : KLJNState,
      P.map (fun ω (j : Fin n) ↦ (stateWireVoltage c s (fun ch ↦ u j ch ω),
        stateWireCurrent c s (fun ch ↦ u j ch ω))) =
      Measure.pi (fun _ : Fin n ↦
        (gaussianReal 0 (wireVoltageVar c s)).prod (gaussianReal 0 (wireCurrentVar c s))) := by
    intro s
    have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
    let g : (NoiseChannel → ℝ) → ℝ × ℝ := fun v ↦
      (stateWireVoltage c s v, stateWireCurrent c s v)
    have hg : Measurable g := by
      have h1 : Measurable (fun v : NoiseChannel → ℝ ↦ stateWireVoltage c s v) := by
        have : (fun v : NoiseChannel → ℝ ↦ stateWireVoltage c s v) =
            fun v ↦ (c.res s.2 * v (.alice, s.1) + c.res s.1 * v (.bob, s.2)) /
              (c.res s.1 + c.res s.2) := by
          funext v
          rw [stateWireVoltage_eq, wireVoltage_eq_weighted_avg hsum]
        rw [this]
        fun_prop
      have h2 : Measurable (fun v : NoiseChannel → ℝ ↦ stateWireCurrent c s v) := by
        have : (fun v : NoiseChannel → ℝ ↦ stateWireCurrent c s v) =
            fun v ↦ (v (.alice, s.1) - v (.bob, s.2)) / (c.res s.1 + c.res s.2) := by
          funext v
          rw [stateWireCurrent_eq, wireCurrent_eq]
        rw [this]
        fun_prop
      exact h1.prodMk h2
    have hwire_indep : iIndepFun (fun (j : Fin n) ω ↦
        (stateWireVoltage c s (fun ch ↦ u j ch ω),
          stateWireCurrent c s (fun ch ↦ u j ch ω))) P :=
      h.iIndepFun_timeSlices.comp (fun _ ↦ g) (fun _ ↦ hg)
    have hmeas : ∀ j : Fin n, AEMeasurable (fun ω ↦
        (stateWireVoltage c s (fun ch ↦ u j ch ω),
          stateWireCurrent c s (fun ch ↦ u j ch ω))) P := by
      intro j
      simpa [stateWireVoltage_eq, stateWireCurrent_eq] using
        (wire_joint_hasLaw ((h.snapshot j).pair s)).aemeasurable
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hwire_indep]
    congr 1
    funext j
    simpa [stateWireVoltage_eq, stateWireCurrent_eq] using
      (wire_joint_hasLaw ((h.snapshot j).pair s)).map_eq
  rw [hstate stateHL, hstate stateLH, wireVoltageVar_symm c stateHL, wireCurrentVar_symm c stateHL]

/-! ### Section 3.1: Johnson Noise Emulation (Ensemble Averaging & RMS Scaling) -/

/-- Ensemble averaging of `m ≥ 1` independent centered Gaussian noise series preserves Gaussianity
and divides the variance by `m` (`main.tex:173`, where `m = 10`). -/
theorem ensembleAverage_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {v : ℝ≥0} {X : Fin m → Ω → ℝ}
    (hprob : IsProbabilityMeasure P)
    (hlaw : ∀ i : Fin m, HasLaw (X i) (gaussianReal 0 v) P) (hind : iIndepFun X P) :
    HasLaw (fun ω ↦ (∑ i : Fin m, X i ω) / (m : ℝ)) (gaussianReal 0 (v / (m : ℝ≥0))) P := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hG : HasGaussianLaw (fun ω i ↦ X i ω) P :=
    hind.hasGaussianLaw (fun i ↦ (hlaw i).hasGaussianLaw)
  have hSumG : HasGaussianLaw (fun ω ↦ ∑ i : Fin m, X i ω) P := hG.fun_sum
  have hAvgG : HasGaussianLaw (fun ω ↦ (∑ i : Fin m, X i ω) / (m : ℝ)) P := by
    have hsm := hSumG.fun_smul ((m : ℝ)⁻¹)
    simpa [div_eq_inv_mul, smul_eq_mul] using hsm
  have hmem : ∀ i : Fin m, MemLp (X i) 2 P := fun i ↦ (hlaw i).hasGaussianLaw.memLp_two
  have hint : ∀ i : Fin m, Integrable (X i) P := fun i ↦ (hlaw i).hasGaussianLaw.integrable
  have hmean : ∫ ω, (∑ i : Fin m, X i ω) / (m : ℝ) ∂P = 0 := by
    rw [integral_div, integral_finsetSum _ (fun i _ ↦ hint i)]
    have hzero : ∀ i : Fin m, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
      rw [(hlaw i).integral_eq, integral_id_gaussianReal]
    simp [hzero]
  have hvar_sum : Var[fun ω ↦ ∑ i : Fin m, X i ω; P] = (m : ℝ) * (v : ℝ) := by
    rw [variance_fun_sum hmem]
    have hdiag : ∀ i : Fin m, ∑ j : Fin m, cov[X i, X j; P] = (v : ℝ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hmem i).aestronglyMeasurable.aemeasurable,
          (hlaw i).variance_eq, variance_id_gaussianReal]
      · intro j _ hji
        exact (hind.indepFun hji.symm).covariance_eq_zero (hmem i) (hmem j)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp [hdiag]
  have hvar : Var[fun ω ↦ (∑ i : Fin m, X i ω) / (m : ℝ); P] = (v : ℝ) / (m : ℝ) := by
    have hrew : (fun ω ↦ (∑ i : Fin m, X i ω) / (m : ℝ)) =
        fun ω ↦ (m : ℝ)⁻¹ * (∑ i : Fin m, X i ω) := by
      funext ω; ring
    rw [hrew, variance_const_mul, hvar_sum]
    field_simp [hmR]
  refine ⟨hAvgG.aemeasurable, ?_⟩
  rw [hAvgG.map_eq_gaussianReal, hmean, hvar]
  congr 1
  apply NNReal.eq
  simp [Real.coe_toNNReal _ (div_nonneg v.coe_nonneg (Nat.cast_nonneg m))]

/-- RMS scaling of normalized `N(0, 1)` Gaussian noise by `√(4 k T_eff R Δf_B)` yields physical
Johnson thermal noise `N(0, 4 k T_eff R Δf_B)` (`main.tex:190`). -/
theorem johnsonScale_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (r : ResistorChoice) {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ Real.sqrt (c.johnsonVariance (c.res r)) * Z ω)
      (gaussianReal 0 (c.johnsonVar r)) P := by
  have hmul := hasLaw_const_mul_gaussianReal hZ (Real.sqrt (c.johnsonVariance (c.res r)))
  have hvar : NNReal.mk ((Real.sqrt (c.johnsonVariance (c.res r))) ^ 2) (sq_nonneg _) *
      (1 : ℝ≥0) = c.johnsonVar r := by
    apply NNReal.eq
    push_cast
    rw [mul_one, KLJNCircuit.coe_johnsonVar]
    exact Real.sq_sqrt (le_of_lt (c.johnsonVariance_pos (c.res_pos r)))
  simpa [hvar] using hmul

end Papers.arxiv_2112_09052
