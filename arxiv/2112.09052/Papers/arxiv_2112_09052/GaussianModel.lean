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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2112_09052.BilateralAttack
public import Papers.arxiv_2112_09052.Defs
public import Papers.arxiv_2112_09052.IdealSecurity
public import Papers.arxiv_2112_09052.UnilateralAttack

import Mathlib.Tactic.NormNum

/-!
# Canonical Product-Measure Gaussian KLJN Model and Concrete Witnesses (`arXiv:2112.09052`)

Constructs the canonical product-measure Gaussian probability space for an arbitrary KLJN circuit
`c` and sample count `n` (`Measure.pi` of `ProbabilityTheory.gaussianReal`), proving
unconditional non-vacuity of `IsKLJNNoiseProcess`, `IsKLJNNoiseSnapshot`, and `IsJohnsonNoisePair`
on the Section 3 demonstration circuit (`R_L = 10 kΩ`, `R_H = 100 kΩ`, `T_eff = 10¹⁸ K`,
`Δf_B = 500 Hz`, `n = 100` Nyquist samples = `100 ms`), under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2112_09052.KLJNProcessSpace`: sample space `Fin n × NoiseChannel → ℝ`.
- `Papers.arxiv_2112_09052.canonicalNoiseMeasure`: product Gaussian measure on
  `KLJNProcessSpace n`.
- `Papers.arxiv_2112_09052.canonicalNoiseCoord`: coordinate noise voltage variables.

## Main results

- `Papers.arxiv_2112_09052.canonicalNoise_isKLJNNoiseProcess`: unconditional construction of
  an `IsKLJNNoiseProcess c n` for every `KLJNCircuit` and `n : ℕ`.
- `Papers.arxiv_2112_09052.demo_100ms_kljn_process`: concrete joint non-vacuity and
  instantiation of ideal security, bilateral exact/1-bit attacks, and unilateral Stage-1/Stage-2
  attacks on the Section 3 `100 ms` (`n = 100`) demonstration circuit (`main.tex:190-255`).
- `Papers.arxiv_2112_09052.demo_ensemble_average_10`: concrete instantiation of Section 3.1's
  `10`-series Gaussian ensemble averaging (`main.tex:173`).
-/

public section

namespace Papers.arxiv_2112_09052

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Canonical sample space for `n` discrete Nyquist samples of the four KLJN noise channels. -/
abbrev KLJNProcessSpace (n : ℕ) : Type :=
  Fin n × NoiseChannel → ℝ

/-- Canonical product Gaussian probability measure assigning independent `N(0, 4 k T_eff R Δf_B)`
thermal noise to every `(j, ch) : Fin n × NoiseChannel`. -/
noncomputable def canonicalNoiseMeasure (c : KLJNCircuit) (n : ℕ) :
    Measure (KLJNProcessSpace n) :=
  Measure.pi fun p : Fin n × NoiseChannel ↦ gaussianReal 0 (c.johnsonVar p.2.2)

/-- Coordinate projection returning the instantaneous thermal noise voltage on channel `ch` at
Nyquist sample `j`. -/
def canonicalNoiseCoord (n : ℕ) (j : Fin n) (ch : NoiseChannel)
    (ω : KLJNProcessSpace n) : ℝ :=
  ω (j, ch)

/-- Unconditional construction: for every KLJN circuit `c` and sample count `n`, the canonical
product Gaussian space satisfies `IsKLJNNoiseProcess c n`. -/
theorem canonicalNoise_isKLJNNoiseProcess (c : KLJNCircuit) (n : ℕ) :
    IsKLJNNoiseProcess c n (canonicalNoiseMeasure c n) (canonicalNoiseCoord n) where
  isProb := by
    unfold canonicalNoiseMeasure
    infer_instance
  law j ch := by
    unfold canonicalNoiseMeasure canonicalNoiseCoord
    exact (measurePreserving_eval
      (fun p : Fin n × NoiseChannel ↦ gaussianReal 0 (c.johnsonVar p.2.2)) (j, ch)).hasLaw
  indep := by
    unfold canonicalNoiseMeasure canonicalNoiseCoord
    exact iIndepFun_pi (X := fun (_ : Fin n × NoiseChannel) (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)

/-- Concrete unconditional non-vacuity for `IsKLJNNoiseSnapshot` and `IsJohnsonNoisePair` on the
Section 3.1 demonstration circuit `demoCircuit` (`R_L = 10 kΩ < 100 kΩ = R_H`, `Δf_B = 500 Hz`)
in the `LH` secure configuration (`main.tex:190-255`). -/
theorem demo_snapshot_inhabited :
    IsKLJNNoiseSnapshot demoCircuit (canonicalNoiseMeasure demoCircuit 1)
      (canonicalNoiseCoord 1 0) ∧
      IsJohnsonNoisePair demoCircuit stateLH (canonicalNoiseMeasure demoCircuit 1)
        (canonicalNoiseCoord 1 0 (.alice, .low))
        (canonicalNoiseCoord 1 0 (.bob, .high)) := by
  have hproc := canonicalNoise_isKLJNNoiseProcess demoCircuit 1
  have hsnap := hproc.snapshot 0
  exact ⟨hsnap, hsnap.pair stateLH⟩

/-- Concrete unconditional instantiation on the Section 3 `100 ms` (`n = 100`, `τ = 1 ms`)
demonstration circuit (`main.tex:190-255`), jointly exhibiting:
1. `IsKLJNNoiseProcess demoCircuit 100`,
2. ideal passive-eavesdropper security (`HL` and `LH` have identical `100`-step wire traces),
3. exact `1 / 2¹⁰⁰` survival probability under the 1-bit bilateral attack,
4. probability-`1` single-sample exact bilateral identification and Stage-1 unilateral Alice
   identification, and
5. unbiased empirical `100`-sample mean-square wire voltage estimation for Stage-2 unilateral
   recovery in state `LH`. -/
theorem demo_100ms_kljn_process :
    let P := canonicalNoiseMeasure demoCircuit 100
    let u := canonicalNoiseCoord 100
    IsKLJNNoiseProcess demoCircuit 100 P u ∧
      P.map (fun ω (j : Fin 100) ↦ (stateWireVoltage demoCircuit stateHL (fun ch ↦ u j ch ω),
          stateWireCurrent demoCircuit stateHL (fun ch ↦ u j ch ω))) =
        P.map (fun ω (j : Fin 100) ↦ (stateWireVoltage demoCircuit stateLH (fun ch ↦ u j ch ω),
          stateWireCurrent demoCircuit stateLH (fun ch ↦ u j ch ω))) ∧
      P.real {ω | ∀ j : Fin 100,
          statePowerDirection demoCircuit stateHL (fun ch ↦ u j ch ω) =
            statePowerDirection demoCircuit stateLH (fun ch ↦ u j ch ω)} =
        1 / (2 : ℝ) ^ 100 ∧
      (∀ᵐ ω ∂P,
        eveUnilateralAliceDecision demoCircuit
          (stateWireVoltage demoCircuit stateLH (fun ch ↦ u 0 ch ω))
          (stateWireCurrent demoCircuit stateLH (fun ch ↦ u 0 ch ω))
          (u 0 (.alice, .low) ω) = .low) ∧
      ∫ ω, sampleMeanSquare demoCircuit stateLH u ω ∂P =
        wireMeanSquareVoltage demoCircuit stateLH := by
  have hproc := canonicalNoise_isKLJNNoiseProcess demoCircuit 100
  refine ⟨hproc, kljn_secure_states_trace_identDistrib hproc,
    bilateral_oneBit_survival_prob_toReal hproc,
    unilateral_stage1_identifies_alice_ae (hproc.snapshot 0) stateLH,
    sampleMeanSquare_expectation_eq (by norm_num) hproc stateLH⟩

/-- Concrete unconditional instantiation of Section 3.1's `10`-series Gaussian ensemble averaging
(`main.tex:173`): averaging `10` independent standard `N(0, 1)` series yields `N(0, 1/10)`. -/
theorem demo_ensemble_average_10 :
    HasLaw (fun ω : Fin 10 → ℝ ↦ (∑ i : Fin 10, ω i) / (10 : ℝ))
      (gaussianReal 0 ((1 : ℝ≥0) / (10 : ℝ≥0)))
      (Measure.pi fun _ : Fin 10 ↦ gaussianReal 0 1) := by
  have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 10 ↦ gaussianReal 0 1) := by
    infer_instance
  have hlaw : ∀ i : Fin 10, HasLaw (fun ω : Fin 10 → ℝ ↦ ω i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin 10 ↦ gaussianReal 0 1) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 10 ↦ gaussianReal 0 1) i).hasLaw
  have hind : iIndepFun (fun (i : Fin 10) (ω : Fin 10 → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin 10 ↦ gaussianReal 0 1) :=
    iIndepFun_pi (X := fun (_ : Fin 10) (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  exact ensembleAverage_hasLaw_gaussianReal (by norm_num) hprob hlaw hind

end Papers.arxiv_2112_09052
