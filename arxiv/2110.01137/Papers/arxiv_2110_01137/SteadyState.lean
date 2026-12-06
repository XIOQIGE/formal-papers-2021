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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2110_01137.KLJN

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Analysis of the Expanded Cold-Resistor Key Exchanger

This module formalizes Section 2.1 (Equations (8)–(19)), Section 2.2 (cross-correlation sign
classification and secure/insecure bit situations), and Section 2.4 (algebraic correspondence
with the Pao–Lo key exchanger) of Jiaao Song and Laszlo B. Kish,
*From cold resistor to secure key exchanger* (`arXiv:2110.01137`).

## Main definitions

- `wireVoltageA`, `wireVoltageB`: closed-form steady-state wire voltages (Equations (11)–(12)).
- `gainOfChoice`, `gainPair`: symmetric amplification choice `A_L = -A_H`, `A_H > 0`
  (Section 2.2).
- `steadyStateCrossCorr`, `steadyStateWireVarA`, `steadyStateWireVarB`: steady-state second-order
  statistics for equal uncorrelated noise sources (Equations (17)–(19) with Equation (8)).
- `PaoLoCorrespondence`: algebraic identification between mirror reflectivities / counter-
  propagating signals `(r₁, r₂, V₊, V₋)` and amplifier gains / wire voltages `(A₁, A₂, U_A, U_B)`
  (Section 2.4).

## Main results

- `steadyState_system_iff`: Equations (9)–(10) are equivalent to Equations (11)–(12) whenever
  `1 - A₁ A₂ ≠ 0`.
- `steadyState_no_solution_of_loopGain_eq_one`: at positive-feedback resonance `A₁ A₂ = 1`, no
  steady-state solution exists whenever `u₁ + A₁ u₂ ≠ 0`.
- `meanSq_wireVoltageA`, `meanSq_wireVoltageB`, `crossCorr_wireVoltage`: exact `L²` expectations
  matching Equations (13), (14), and (15).
- `crossCorr_noise_eq_zero`: independence and zero mean imply `⟨U_{t1} U_{t2}⟩ = 0`
  (Equation (16)).
- `meanSq_wireVoltageA_of_indep`, `meanSq_wireVoltageB_of_indep`, `crossCorr_wireVoltage_of_indep`:
  simplified expectations matching Equations (17), (18), and (19).
- `crossCorr_LH_eq_zero`, `crossCorr_HL_eq_zero`, `crossCorr_LL_neg`, `crossCorr_HH_pos`,
  `crossCorr_ordering`: exact sign separation `LL < LH = 0 = HL < HH` and identical wire
  variances in `LH` and `HL` (Section 2.2, Figure 9).
- `alice_unique_decode_of_crossCorr`, `bob_unique_decode_of_crossCorr`: Alice and Bob uniquely
  recover the partner's amplification from their own choice and `⟨U_A U_B⟩`.
-/

public section

namespace Papers.arxiv_2110_01137

open MeasureTheory ProbabilityTheory

/-- Steady-state voltage on wire A (Alice's output to Bob's input):
`U_A = (U_{t1} + A₁ U_{t2}) / (1 - A₁ A₂)` (Section 2.1, Equation (11)). -/
noncomputable def wireVoltageA (A1 A2 u1 u2 : ℝ) : ℝ :=
  (u1 + A1 * u2) / (1 - A1 * A2)

/-- Formula evaluation for `wireVoltageA` (Equation (11)). -/
theorem wireVoltageA_eq_div (A1 A2 u1 u2 : ℝ) :
    wireVoltageA A1 A2 u1 u2 = (u1 + A1 * u2) / (1 - A1 * A2) := by rfl

/-- Steady-state voltage on wire B (Bob's output to Alice's input):
`U_B = (U_{t2} + A₂ U_{t1}) / (1 - A₁ A₂)` (Section 2.1, Equation (12)). -/
noncomputable def wireVoltageB (A1 A2 u1 u2 : ℝ) : ℝ :=
  (u2 + A2 * u1) / (1 - A1 * A2)

/-- Formula evaluation for `wireVoltageB` (Equation (12)). -/
theorem wireVoltageB_eq_div (A1 A2 u1 u2 : ℝ) :
    wireVoltageB A1 A2 u1 u2 = (u2 + A2 * u1) / (1 - A1 * A2) := by rfl

/-- Symmetric amplification choice from `{A_L, A_H}` with `A_L = -A_H` (Section 2.2). -/
def gainOfChoice (AH : ℝ) : Choice → ℝ
  | .low => -AH
  | .high => AH

/-- Evaluation of `gainOfChoice` on `Choice.low` (`A_L = -A_H`). -/
@[simp]
theorem gainOfChoice_low (AH : ℝ) : gainOfChoice AH .low = -AH := by rfl

/-- Evaluation of `gainOfChoice` on `Choice.high` (`A_H`). -/
@[simp]
theorem gainOfChoice_high (AH : ℝ) : gainOfChoice AH .high = AH := by rfl

/-- Pair of amplifications `(A₁, A₂)` determined by a bit situation `s = (a, b)`. -/
def gainPair (AH : ℝ) (s : Situation) : ℝ × ℝ :=
  (gainOfChoice AH s.1, gainOfChoice AH s.2)

/-- Steady-state wire A mean-square voltage under equal uncorrelated noises `σ²`
(Equation (17) with Equation (8)): `(1 + A₁²) σ² / (1 - A₁ A₂)²`. -/
noncomputable def steadyStateWireVarA (A1 A2 σSq : ℝ) : ℝ :=
  (1 + A1 ^ 2) * σSq / (1 - A1 * A2) ^ 2

/-- Steady-state wire B mean-square voltage under equal uncorrelated noises `σ²`
(Equation (18) with Equation (8)): `(1 + A₂²) σ² / (1 - A₁ A₂)²`. -/
noncomputable def steadyStateWireVarB (A1 A2 σSq : ℝ) : ℝ :=
  (1 + A2 ^ 2) * σSq / (1 - A1 * A2) ^ 2

/-- Steady-state wire cross-correlation under equal uncorrelated noises `σ²`
(Equation (19) with Equation (8)): `(A₁ + A₂) σ² / (1 - A₁ A₂)²`. -/
noncomputable def steadyStateCrossCorr (A1 A2 σSq : ℝ) : ℝ :=
  (A1 + A2) * σSq / (1 - A1 * A2) ^ 2

/-- Steady-state wire cross-correlation evaluated at a bit situation `s`. -/
noncomputable def situationCrossCorr (AH σSq : ℝ) (s : Situation) : ℝ :=
  steadyStateCrossCorr (gainOfChoice AH s.1) (gainOfChoice AH s.2) σSq

/-- Steady-state wire A mean-square voltage evaluated at a bit situation `s`. -/
noncomputable def situationWireVarA (AH σSq : ℝ) (s : Situation) : ℝ :=
  steadyStateWireVarA (gainOfChoice AH s.1) (gainOfChoice AH s.2) σSq

/-- Steady-state wire B mean-square voltage evaluated at a bit situation `s`. -/
noncomputable def situationWireVarB (AH σSq : ℝ) (s : Situation) : ℝ :=
  steadyStateWireVarB (gainOfChoice AH s.1) (gainOfChoice AH s.2) σSq

/-- Equivalence between the coupled steady-state feedback Equations (9)–(10) and their explicit
solution Equations (11)–(12), whenever the loop denominator `1 - A₁ A₂` is nonzero. -/
theorem steadyState_system_iff {A1 A2 u1 u2 uA uB : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    (uA = A1 * uB + u1 ∧ uB = A2 * uA + u2) ↔
      (uA = wireVoltageA A1 A2 u1 u2 ∧ uB = wireVoltageB A1 A2 u1 u2) := by
  constructor
  · rintro ⟨hA, hB⟩
    have h1 : (1 - A1 * A2) * uA = u1 + A1 * u2 := by
      calc
        (1 - A1 * A2) * uA = uA - A1 * (A2 * uA) := by ring
        _ = (A1 * uB + u1) - A1 * (uB - u2) := by rw [← hA, hB]; ring
        _ = u1 + A1 * u2 := by ring
    have h2 : (1 - A1 * A2) * uB = u2 + A2 * u1 := by
      calc
        (1 - A1 * A2) * uB = uB - A2 * (A1 * uB) := by ring
        _ = (A2 * uA + u2) - A2 * (uA - u1) := by rw [← hB, hA]; ring
        _ = u2 + A2 * u1 := by ring
    rw [wireVoltageA, wireVoltageB]
    constructor
    · rw [eq_div_iff hden]; linarith
    · rw [eq_div_iff hden]; linarith
  · rintro ⟨hA, hB⟩
    rw [wireVoltageA] at hA
    rw [wireVoltageB] at hB
    constructor
    · rw [hA, hB]
      have hden' : 1 - A2 * A1 ≠ 0 := by rwa [mul_comm]
      field_simp [hden, hden']
      ring
    · rw [hA, hB]
      have hden' : 1 - A2 * A1 ≠ 0 := by rwa [mul_comm]
      field_simp [hden, hden']
      ring

/-- At positive-feedback unit loop gain `A₁ A₂ = 1`, Equations (9)–(10) have no steady-state
solution whenever `u₁ + A₁ u₂ ≠ 0` (reflecting the positive-feedback instability noted in
Section 2.2). -/
theorem steadyState_no_solution_of_loopGain_eq_one {A1 A2 u1 u2 : ℝ}
    (hloop : A1 * A2 = 1) (hnonzero : u1 + A1 * u2 ≠ 0) :
    ¬ ∃ uA uB : ℝ, uA = A1 * uB + u1 ∧ uB = A2 * uA + u2 := by
  rintro ⟨uA, uB, hA, hB⟩
  apply hnonzero
  have h1 : u1 = uA - A1 * uB := by linarith
  have h2 : u2 = uB - A2 * uA := by linarith
  calc
    u1 + A1 * u2 = (uA - A1 * uB) + A1 * (uB - A2 * uA) := by rw [h1, h2]
    _ = (1 - A1 * A2) * uA := by ring
    _ = 0 := by rw [hloop]; ring

/-- Alice–Bob wire-swap symmetry of Equations (11)–(12): swapping `(A₁, A₂)` and `(u₁, u₂)`
swaps `(U_A, U_B)`. -/
theorem wireVoltage_swap (A1 A2 u1 u2 : ℝ) :
    wireVoltageA A2 A1 u2 u1 = wireVoltageB A1 A2 u1 u2 ∧
    wireVoltageB A2 A1 u2 u1 = wireVoltageA A1 A2 u1 u2 := by
  simp only [wireVoltageA, wireVoltageB, mul_comm A2 A1, and_self]

/-- The steady-state wire A voltage inherits `L²` integrability from `U_{t1}` and `U_{t2}`. -/
theorem wireVoltageA_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ) (A1 A2 : ℝ) :
    MemLp (fun ω ↦ wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω)) 2 μ := by
  have heq : (fun ω ↦ wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω)) =
      fun ω ↦ (1 - A1 * A2)⁻¹ * Ut1 ω + (A1 / (1 - A1 * A2)) * Ut2 ω := by
    funext ω
    rw [wireVoltageA]
    ring
  rw [heq]
  exact (h1.const_mul _).add (h2.const_mul _)

/-- The steady-state wire B voltage inherits `L²` integrability from `U_{t1}` and `U_{t2}`. -/
theorem wireVoltageB_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ) (A1 A2 : ℝ) :
    MemLp (fun ω ↦ wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω)) 2 μ := by
  have heq : (fun ω ↦ wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω)) =
      fun ω ↦ (1 - A1 * A2)⁻¹ * Ut2 ω + (A2 / (1 - A1 * A2)) * Ut1 ω := by
    funext ω
    rw [wireVoltageB]
    ring
  rw [heq]
  exact (h2.const_mul _).add (h1.const_mul _)

private theorem integrable_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : Integrable (fun ω ↦ (X ω) ^ 2) μ := by
  have hmul : Integrable (fun ω ↦ X ω * X ω) μ := hX.integrable_mul hX
  simpa only [pow_two] using hmul

private theorem integrable_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ X ω * Y ω) μ :=
  hX.integrable_mul hY

private theorem integral_linear_comb_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (a b c : ℝ) :
    ∫ ω, (a * f ω + b * g ω + c * h ω) ∂μ =
      a * ∫ ω, f ω ∂μ + b * ∫ ω, g ω ∂μ + c * ∫ ω, h ω ∂μ := by
  have h1 : Integrable (fun ω ↦ a * f ω) μ := hf.const_mul a
  have h2 : Integrable (fun ω ↦ b * g ω) μ := hg.const_mul b
  have h3 : Integrable (fun ω ↦ c * h ω) μ := hh.const_mul c
  have h12 : Integrable (fun ω ↦ a * f ω + b * g ω) μ := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- General mean-square voltage on wire A (Section 2.1, Equation (13)):
`⟨U_A²⟩ = (⟨U_{t1}²⟩ + A₁² ⟨U_{t2}²⟩ + 2 A₁ ⟨U_{t1} U_{t2}⟩) / (1 - A₁ A₂)²`. -/
theorem meanSq_wireVoltageA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, (wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 ∂μ =
      (∫ ω, (Ut1 ω) ^ 2 ∂μ + A1 ^ 2 * ∫ ω, (Ut2 ω) ^ 2 ∂μ +
        2 * A1 * ∫ ω, Ut1 ω * Ut2 ω ∂μ) / (1 - A1 * A2) ^ 2 := by
  have hExpand : ∀ ω, (wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 =
      (1 / (1 - A1 * A2) ^ 2) * (Ut1 ω) ^ 2 +
      (A1 ^ 2 / (1 - A1 * A2) ^ 2) * (Ut2 ω) ^ 2 +
      (2 * A1 / (1 - A1 * A2) ^ 2) * (Ut1 ω * Ut2 ω) := by
    intro ω
    rw [wireVoltageA]
    field_simp [hden]
    ring
  simp_rw [hExpand]
  rw [integral_linear_comb_three (integrable_sq_of_memLp h1) (integrable_sq_of_memLp h2)
    (integrable_mul_of_memLp h1 h2)]
  field_simp [hden]

/-- General mean-square voltage on wire B (Section 2.1, Equation (14)):
`⟨U_B²⟩ = (⟨U_{t2}²⟩ + A₂² ⟨U_{t1}²⟩ + 2 A₂ ⟨U_{t1} U_{t2}⟩) / (1 - A₁ A₂)²`. -/
theorem meanSq_wireVoltageB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, (wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 ∂μ =
      (∫ ω, (Ut2 ω) ^ 2 ∂μ + A2 ^ 2 * ∫ ω, (Ut1 ω) ^ 2 ∂μ +
        2 * A2 * ∫ ω, Ut1 ω * Ut2 ω ∂μ) / (1 - A1 * A2) ^ 2 := by
  have hExpand : ∀ ω, (wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 =
      (1 / (1 - A1 * A2) ^ 2) * (Ut2 ω) ^ 2 +
      (A2 ^ 2 / (1 - A1 * A2) ^ 2) * (Ut1 ω) ^ 2 +
      (2 * A2 / (1 - A1 * A2) ^ 2) * (Ut1 ω * Ut2 ω) := by
    intro ω
    rw [wireVoltageB]
    field_simp [hden]
    ring
  simp_rw [hExpand]
  rw [integral_linear_comb_three (integrable_sq_of_memLp h2) (integrable_sq_of_memLp h1)
    (integrable_mul_of_memLp h1 h2)]
  field_simp [hden]

/-- General cross-correlation between wire A and wire B (Section 2.1, Equation (15)):
`⟨U_A U_B⟩ = (A₂ ⟨U_{t1}²⟩ + A₁ ⟨U_{t2}²⟩ + (1 + A₁ A₂) ⟨U_{t1} U_{t2}⟩) / (1 - A₁ A₂)²`. -/
theorem crossCorr_wireVoltage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω) * wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω) ∂μ =
      (A2 * ∫ ω, (Ut1 ω) ^ 2 ∂μ + A1 * ∫ ω, (Ut2 ω) ^ 2 ∂μ +
        (1 + A1 * A2) * ∫ ω, Ut1 ω * Ut2 ω ∂μ) / (1 - A1 * A2) ^ 2 := by
  have hExpand : ∀ ω,
      wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω) * wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω) =
      (A2 / (1 - A1 * A2) ^ 2) * (Ut1 ω) ^ 2 +
      (A1 / (1 - A1 * A2) ^ 2) * (Ut2 ω) ^ 2 +
      ((1 + A1 * A2) / (1 - A1 * A2) ^ 2) * (Ut1 ω * Ut2 ω) := by
    intro ω
    rw [wireVoltageA, wireVoltageB]
    field_simp [hden]
    ring
  simp_rw [hExpand]
  rw [integral_linear_comb_three (integrable_sq_of_memLp h1) (integrable_sq_of_memLp h2)
    (integrable_mul_of_memLp h1 h2)]
  field_simp [hden]

/-- Independence and zero mean of thermal noise voltages imply zero cross-correlation
`⟨U_{t1} U_{t2}⟩ = 0` (Section 2.1, Equation (16)). -/
theorem crossCorr_noise_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hInd : IndepFun Ut1 Ut2 μ)
    (hZero : ∫ ω, Ut1 ω ∂μ = 0 ∨ ∫ ω, Ut2 ω ∂μ = 0) :
    ∫ ω, Ut1 ω * Ut2 ω ∂μ = 0 := by
  rw [hInd.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable]
  rcases hZero with h | h <;> simp [h]

/-- Mean-square wire A voltage for independent zero-mean noise sources
(Section 2.1, Equation (17)). -/
theorem meanSq_wireVoltageA_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hInd : IndepFun Ut1 Ut2 μ)
    (hZero : ∫ ω, Ut1 ω ∂μ = 0 ∨ ∫ ω, Ut2 ω ∂μ = 0)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, (wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 ∂μ =
      (∫ ω, (Ut1 ω) ^ 2 ∂μ + A1 ^ 2 * ∫ ω, (Ut2 ω) ^ 2 ∂μ) / (1 - A1 * A2) ^ 2 := by
  rw [meanSq_wireVoltageA h1 h2 hden, crossCorr_noise_eq_zero h1 h2 hInd hZero, mul_zero,
    add_zero]

/-- Mean-square wire B voltage for independent zero-mean noise sources
(Section 2.1, Equation (18)). -/
theorem meanSq_wireVoltageB_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hInd : IndepFun Ut1 Ut2 μ)
    (hZero : ∫ ω, Ut1 ω ∂μ = 0 ∨ ∫ ω, Ut2 ω ∂μ = 0)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, (wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 ∂μ =
      (∫ ω, (Ut2 ω) ^ 2 ∂μ + A2 ^ 2 * ∫ ω, (Ut1 ω) ^ 2 ∂μ) / (1 - A1 * A2) ^ 2 := by
  rw [meanSq_wireVoltageB h1 h2 hden, crossCorr_noise_eq_zero h1 h2 hInd hZero, mul_zero,
    add_zero]

/-- Cross-correlation between wires A and B for independent zero-mean noise sources
(Section 2.1, Equation (19)). -/
theorem crossCorr_wireVoltage_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hInd : IndepFun Ut1 Ut2 μ)
    (hZero : ∫ ω, Ut1 ω ∂μ = 0 ∨ ∫ ω, Ut2 ω ∂μ = 0)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω) * wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω) ∂μ =
      (A2 * ∫ ω, (Ut1 ω) ^ 2 ∂μ + A1 * ∫ ω, (Ut2 ω) ^ 2 ∂μ) / (1 - A1 * A2) ^ 2 := by
  rw [crossCorr_wireVoltage h1 h2 hden, crossCorr_noise_eq_zero h1 h2 hInd hZero, mul_zero,
    add_zero]

/-- Equal-noise specialization of Equation (17) under Equation (8)
(`⟨U_{t1}²⟩ = ⟨U_{t2}²⟩ = σ²`). -/
theorem meanSq_wireVoltageA_eq_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hInd : IndepFun Ut1 Ut2 μ)
    (hZero : ∫ ω, Ut1 ω ∂μ = 0 ∨ ∫ ω, Ut2 ω ∂μ = 0)
    {σSq : ℝ} (hEq1 : ∫ ω, (Ut1 ω) ^ 2 ∂μ = σSq) (hEq2 : ∫ ω, (Ut2 ω) ^ 2 ∂μ = σSq)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, (wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 ∂μ = steadyStateWireVarA A1 A2 σSq := by
  rw [meanSq_wireVoltageA_of_indep h1 h2 hInd hZero hden, hEq1, hEq2, steadyStateWireVarA]
  ring

/-- Equal-noise specialization of Equation (18) under Equation (8)
(`⟨U_{t1}²⟩ = ⟨U_{t2}²⟩ = σ²`). -/
theorem meanSq_wireVoltageB_eq_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hInd : IndepFun Ut1 Ut2 μ)
    (hZero : ∫ ω, Ut1 ω ∂μ = 0 ∨ ∫ ω, Ut2 ω ∂μ = 0)
    {σSq : ℝ} (hEq1 : ∫ ω, (Ut1 ω) ^ 2 ∂μ = σSq) (hEq2 : ∫ ω, (Ut2 ω) ^ 2 ∂μ = σSq)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, (wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω)) ^ 2 ∂μ = steadyStateWireVarB A1 A2 σSq := by
  rw [meanSq_wireVoltageB_of_indep h1 h2 hInd hZero hden, hEq1, hEq2, steadyStateWireVarB]
  ring

/-- Equal-noise specialization of Equation (19) under Equation (8)
(`⟨U_{t1}²⟩ = ⟨U_{t2}²⟩ = σ²`). -/
theorem crossCorr_wireVoltage_eq_formula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ut1 Ut2 : Ω → ℝ} (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hInd : IndepFun Ut1 Ut2 μ)
    (hZero : ∫ ω, Ut1 ω ∂μ = 0 ∨ ∫ ω, Ut2 ω ∂μ = 0)
    {σSq : ℝ} (hEq1 : ∫ ω, (Ut1 ω) ^ 2 ∂μ = σSq) (hEq2 : ∫ ω, (Ut2 ω) ^ 2 ∂μ = σSq)
    {A1 A2 : ℝ} (hden : 1 - A1 * A2 ≠ 0) :
    ∫ ω, wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω) * wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω) ∂μ =
      steadyStateCrossCorr A1 A2 σSq := by
  rw [crossCorr_wireVoltage_of_indep h1 h2 hInd hZero hden, hEq1, hEq2, steadyStateCrossCorr]
  ring

/-- When both noise voltages have zero mean on a probability space, the wire voltages also have
zero mean, so Mathlib's `ProbabilityTheory.covariance` coincides with the cross-correlation
`⟨U_A U_B⟩`. -/
theorem covariance_wireVoltage_eq_crossCorr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ut1 Ut2 : Ω → ℝ}
    (h1 : MemLp Ut1 2 μ) (h2 : MemLp Ut2 2 μ)
    (hZero1 : ∫ ω, Ut1 ω ∂μ = 0) (hZero2 : ∫ ω, Ut2 ω ∂μ = 0)
    (A1 A2 : ℝ) :
    cov[fun ω ↦ wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω),
        fun ω ↦ wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω); μ] =
      ∫ ω, wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω) * wireVoltageB A1 A2 (Ut1 ω) (Ut2 ω) ∂μ := by
  have hA := wireVoltageA_memLp h1 h2 A1 A2
  have hB := wireVoltageB_memLp h1 h2 A1 A2
  rw [covariance_eq_sub hA hB]
  have hmeanA : ∫ ω, wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω) ∂μ = 0 := by
    have heq : (fun ω ↦ wireVoltageA A1 A2 (Ut1 ω) (Ut2 ω)) =
        fun ω ↦ (1 - A1 * A2)⁻¹ * Ut1 ω + (A1 / (1 - A1 * A2)) * Ut2 ω := by
      funext ω; rw [wireVoltageA]; ring
    rw [heq, integral_add ((h1.integrable one_le_two).const_mul _)
      ((h2.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul,
      hZero1, hZero2]
    ring
  simp [hmeanA]

/-- For symmetric amplifications `A_L = -A_H`, `A_H > 0`, the negative-feedback denominator
`1 - A₁ A₂ = 1 + A_H²` is strictly greater than `1` in both secure situations `LH` and `HL`
(unconditionally, with no `A_H ≠ 1` restriction). -/
theorem one_sub_gain_mul_pos_of_isSecure {AH : ℝ} (hAH : 0 < AH) {s : Situation}
    (hs : s.isSecure = true) :
    1 < 1 - gainOfChoice AH s.1 * gainOfChoice AH s.2 := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> simp_all [gainOfChoice]

/-- Loop amplification sign classification (Section 2.2): `A₁ A₂ = -A_H²` in secure situations
`LH`, `HL` (negative feedback), while `A₁ A₂ = A_H²` in insecure situations `LL`, `HH`
(positive feedback, which can become unstable). -/
theorem loopGain_sign_by_situation (AH : ℝ) (s : Situation) :
    (s.isSecure = true → gainOfChoice AH s.1 * gainOfChoice AH s.2 = -(AH ^ 2)) ∧
    (s.isSecure = false → gainOfChoice AH s.1 * gainOfChoice AH s.2 = AH ^ 2) := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> constructor <;> intro h <;>
    simp_all [gainOfChoice] <;> ring

/-- In `LH`, the steady-state cross-correlation vanishes identically
(Section 2.2, Equation (19)). -/
theorem situationCrossCorr_LH (AH σSq : ℝ) :
    situationCrossCorr AH σSq Situation.LH = 0 := by
  simp [situationCrossCorr, steadyStateCrossCorr, gainOfChoice]

/-- In `HL`, the steady-state cross-correlation vanishes identically
(Section 2.2, Equation (19)). -/
theorem situationCrossCorr_HL (AH σSq : ℝ) :
    situationCrossCorr AH σSq Situation.HL = 0 := by
  simp [situationCrossCorr, steadyStateCrossCorr, gainOfChoice]

/-- In `LH` and `HL`, both wire variances equal `σ² / (1 + A_H²)` unconditionally for all `A_H`
(Equations (17)–(18) with Equation (8)). -/
theorem situationWireVar_secure (AH σSq : ℝ) :
    situationWireVarA AH σSq Situation.LH = σSq / (1 + AH ^ 2) ∧
    situationWireVarA AH σSq Situation.HL = σSq / (1 + AH ^ 2) ∧
    situationWireVarB AH σSq Situation.LH = σSq / (1 + AH ^ 2) ∧
    situationWireVarB AH σSq Situation.HL = σSq / (1 + AH ^ 2) := by
  have hpos : 1 + AH ^ 2 ≠ 0 := by positivity
  simp only [situationWireVarA, situationWireVarB, steadyStateWireVarA, steadyStateWireVarB,
    gainOfChoice]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hpos]; ring)

/-- In `LL`, the steady-state cross-correlation is strictly negative when `A_H > 0`, `A_H ≠ 1`,
and `σ² > 0` (Section 2.2, Figure 9). -/
theorem situationCrossCorr_LL_neg {AH σSq : ℝ} (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) :
    situationCrossCorr AH σSq Situation.LL < 0 := by
  have hden : (1 - (-AH) * (-AH)) ^ 2 > 0 := by
    have h1 : 1 - AH ^ 2 ≠ 0 := by
      intro h0
      have hsq : AH ^ 2 = 1 := by linarith
      have : AH = 1 ∨ AH = -1 := sq_eq_one_iff.mp hsq
      rcases this with rfl | rfl
      · exact hne rfl
      · linarith
    have : 1 - (-AH) * (-AH) = 1 - AH ^ 2 := by ring
    rw [this]
    positivity
  rw [situationCrossCorr, steadyStateCrossCorr, gainOfChoice]
  apply div_neg_of_neg_of_pos _ hden
  nlinarith

/-- In `HH`, the steady-state cross-correlation is strictly positive when `A_H > 0`, `A_H ≠ 1`,
and `σ² > 0` (Section 2.2, Figure 9). -/
theorem situationCrossCorr_HH_pos {AH σSq : ℝ} (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) :
    0 < situationCrossCorr AH σSq Situation.HH := by
  have hden : (1 - AH * AH) ^ 2 > 0 := by
    have h1 : 1 - AH ^ 2 ≠ 0 := by
      intro h0
      have hsq : AH ^ 2 = 1 := by linarith
      have : AH = 1 ∨ AH = -1 := sq_eq_one_iff.mp hsq
      rcases this with rfl | rfl
      · exact hne rfl
      · linarith
    have : 1 - AH * AH = 1 - AH ^ 2 := by ring
    rw [this]
    positivity
  rw [situationCrossCorr, steadyStateCrossCorr, gainOfChoice]
  apply div_pos _ hden
  nlinarith

/-- Complete sign-and-ordering separation of the four bit situations by steady-state
cross-correlation (Section 2.2, Figure 9): `LL < LH = 0 = HL < HH`. -/
theorem situationCrossCorr_ordering {AH σSq : ℝ} (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) :
    situationCrossCorr AH σSq Situation.LL < 0 ∧
    situationCrossCorr AH σSq Situation.LH = 0 ∧
    situationCrossCorr AH σSq Situation.HL = 0 ∧
    0 < situationCrossCorr AH σSq Situation.HH :=
  ⟨situationCrossCorr_LL_neg hAH hne hσ, situationCrossCorr_LH AH σSq,
   situationCrossCorr_HL AH σSq, situationCrossCorr_HH_pos hAH hne hσ⟩

/-- Eve uniquely identifies `LL` by negative cross-correlation (Section 2.2). -/
theorem situation_eq_LL_iff_crossCorr_neg {AH σSq : ℝ}
    (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) (s : Situation) :
    situationCrossCorr AH σSq s < 0 ↔ s = Situation.LL := by
  have ⟨hLL, hLH, hHL, hHH⟩ := situationCrossCorr_ordering hAH hne hσ
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · exact ⟨fun _ ↦ rfl, fun _ ↦ hLL⟩
  · constructor
    · intro h; linarith
    · intro h; cases h
  · constructor
    · intro h; linarith
    · intro h; cases h
  · constructor
    · intro h; linarith
    · intro h; cases h

/-- Eve uniquely identifies `HH` by positive cross-correlation (Section 2.2). -/
theorem situation_eq_HH_iff_crossCorr_pos {AH σSq : ℝ}
    (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) (s : Situation) :
    0 < situationCrossCorr AH σSq s ↔ s = Situation.HH := by
  have ⟨hLL, hLH, hHL, hHH⟩ := situationCrossCorr_ordering hAH hne hσ
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · constructor
    · intro h; linarith
    · intro h; cases h
  · constructor
    · intro h; linarith
    · intro h; cases h
  · constructor
    · intro h; linarith
    · intro h; cases h
  · exact ⟨fun _ ↦ rfl, fun _ ↦ hHH⟩

/-- Zero steady-state cross-correlation characterizes the secure situations `{LH, HL}`
(Section 2.2). -/
theorem situation_isSecure_iff_crossCorr_zero {AH σSq : ℝ}
    (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) (s : Situation) :
    situationCrossCorr AH σSq s = 0 ↔ s.isSecure = true := by
  have ⟨hLL, hLH, hHL, hHH⟩ := situationCrossCorr_ordering hAH hne hσ
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · constructor
    · intro h; linarith
    · intro h; simp at h
  · exact ⟨fun _ ↦ rfl, fun _ ↦ hLH⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ hHL⟩
  · constructor
    · intro h; linarith
    · intro h; simp at h

/-- Alice uniquely determines Bob's amplification choice from her own choice and the observed
steady-state cross-correlation (Section 2.2). -/
theorem alice_unique_decode_of_crossCorr {AH σSq : ℝ}
    (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) (a b₁ b₂ : Choice)
    (heq : situationCrossCorr AH σSq (a, b₁) = situationCrossCorr AH σSq (a, b₂)) :
    b₁ = b₂ := by
  have ⟨hLL, hLH, hHL, hHH⟩ := situationCrossCorr_ordering hAH hne hσ
  cases a <;> cases b₁ <;> cases b₂ <;> first | rfl | linarith

/-- Bob uniquely determines Alice's amplification choice from his own choice and the observed
steady-state cross-correlation (Section 2.2). -/
theorem bob_unique_decode_of_crossCorr {AH σSq : ℝ}
    (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) (a₁ a₂ b : Choice)
    (heq : situationCrossCorr AH σSq (a₁, b) = situationCrossCorr AH σSq (a₂, b)) :
    a₁ = a₂ := by
  have ⟨hLL, hLH, hHL, hHH⟩ := situationCrossCorr_ordering hAH hne hσ
  cases b <;> cases a₁ <;> cases a₂ <;> first | rfl | linarith

/-- Section 2.4 correspondence with the Pao–Lo key exchanger: a mirror-feedback optical loop with
controlled mirror reflectivities `(r₁, r₂)` and counter-propagating signals `(V₊, V₋)` driven by
band-limited stochastic light sources `(S₁, S₂)` satisfies `V₊ = r₁ V₋ + S₁` and
`V₋ = r₂ V₊ + S₂` if and only if `(V₊, V₋)` equals the cold-resistor steady-state wire voltages
`(U_A, U_B)` under the identification `(r₁, r₂, S₁, S₂) ↔ (A₁, A₂, U_{t1}, U_{t2})`. -/
theorem paoLo_correspondence_iff {r1 r2 s1 s2 vPlus vMinus : ℝ} (hden : 1 - r1 * r2 ≠ 0) :
    (vPlus = r1 * vMinus + s1 ∧ vMinus = r2 * vPlus + s2) ↔
      (vPlus = wireVoltageA r1 r2 s1 s2 ∧ vMinus = wireVoltageB r1 r2 s1 s2) :=
  steadyState_system_iff hden

/-- Section 3.1 circuit parameter arithmetic: with resistors `100 Ω` and `500 Ω` and a `50%` duty
cycle clock of period `2.5 ms`, the bit exchange period is `1.25 ms` and the ratio `100 / 500`
equals `1 / 5` (strictly below the positive-feedback instability threshold `1`). -/
theorem circuit_parameters_check :
    (100 : ℝ) / 500 = 1 / 5 ∧ (100 : ℝ) / 500 < 1 ∧ (2.5 : ℝ) / 2 = 1.25 := by
  norm_num

end Papers.arxiv_2110_01137

end
