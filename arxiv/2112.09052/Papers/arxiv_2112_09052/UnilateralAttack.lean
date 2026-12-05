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

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2112_09052.Defs
public import Papers.arxiv_2112_09052.IdealSecurity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Unilateral Parameter Knowledge Attack against KLJN (`arXiv:2112.09052`)

Formalization of the two-stage unilateral compromised-RNG attack in Sections 2.2 and 3.3
(`main.tex:144-162, 239-255`, Eq. `\ref{UA}`), proved under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2112_09052.eveUnilateralAliceDecision`: Eve's Stage-1 decision rule testing
  Hypothesis (i) (`U_w + I_w R_L = U_{L,A}`, Eq. `\ref{UA}`, `main.tex:156-160`).
- `Papers.arxiv_2112_09052.eveUnilateralBobRes` and
  `Papers.arxiv_2112_09052.eveUnilateralBobChoice`: Eve's Stage-2 recovery of Bob's resistor
  from `R_A` and the wire mean-square voltage `U_{w,eff}²` (`main.tex:161, 254`).
- `Papers.arxiv_2112_09052.sampleMeanSquare`: empirical mean-square wire voltage over `N`
  independent Nyquist samples in a bit exchange period.

## Main results

- `Papers.arxiv_2112_09052.unilateral_true_hyp_matches` and
  `Papers.arxiv_2112_09052.unilateral_hyp1_residual_when_alice_high`: exact consistency of the
  true hypothesis and closed-form residual of the false hypothesis (Eq. `\ref{UA}`).
- `Papers.arxiv_2112_09052.unilateral_false_hyp_match_prob_zero` and
  `Papers.arxiv_2112_09052.unilateral_stage1_identifies_alice_ae`: Eve's Stage-1 test recovers
  Alice's resistor choice `R_A` with probability `1` from a single sample.
- `Papers.arxiv_2112_09052.unilateral_bob_unidentifiable_from_snapshot`: for any single wire
  snapshot `(U_w, I_w)` consistent with Alice's `(R_A, U_A)`, both candidate Bob resistors admit
  a unique realizing Bob noise voltage, explaining why Eve needs the bit exchange period
  (`main.tex:40, 265-266`).
- `Papers.arxiv_2112_09052.unilateral_stage2_exact_recovery` and
  `Papers.arxiv_2112_09052.unilateral_full_attack_recovers_state_ae`: exact algebraic Stage-2
  recovery and full state recovery with probability `1`.
- `Papers.arxiv_2112_09052.sampleMeanSquare_expectation_eq`,
  `Papers.arxiv_2112_09052.sampleMeanSquare_variance_eq`,
  `Papers.arxiv_2112_09052.unilateral_stage2_threshold_error_le`, and
  `Papers.arxiv_2112_09052.unilateral_stage2_error_bound_tendsto_zero`: unbiasedness, exact
  `2 (U_{w,eff}²)² / N` variance, and Chebyshev error bound `O(1/N) → 0` for Eve's empirical
  bit-exchange-period decoder of Bob's resistor.
-/

public section

namespace Papers.arxiv_2112_09052

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-! ### Stage 1: Identifying Alice's Resistor via Eq. `\ref{UA}` (`main.tex:146-160`) -/

/-- Eve's Stage-1 hypothesis test (`main.tex:156-160`, Eq. `\ref{UA}`): compute
`U_w + I_w R_L` and compare against the known `U_{L,A}`; if identical, conclude Hypothesis (i)
(`R_L`), otherwise Hypothesis (ii) (`R_H`). -/
noncomputable def eveUnilateralAliceDecision (c : KLJNCircuit) (uW iW uLA : ℝ) : ResistorChoice :=
  if eveHypAliceVoltage uW iW c.resLow = uLA then .low else .high

/-- Exact consistency of the true Alice hypothesis (`main.tex:156-160`, Eq. `\ref{UA}`):
`U_w + I_w R_A = U_A` holds identically for both `R_A = R_L` and `R_A = R_H`. -/
theorem unilateral_true_hyp_matches (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) :
    eveHypAliceVoltage (stateWireVoltage c s u) (stateWireCurrent c s u) (c.res s.1) =
      u (.alice, s.1) := by
  rw [eveHypAliceVoltage_eq, stateWireVoltage_eq, stateWireCurrent_eq]
  exact wireVoltage_add_current_mul_resA (ne_of_gt (c.res_add_pos s.1 s.2)) _ _

/-- When Alice chooses `R_L` (Hypothesis (i)), Eve's Stage-1 test identifies `.low`
deterministically for every noise realization (`main.tex:156-159`). -/
theorem unilateral_stage1_alice_low_exact (c : KLJNCircuit) (rB : ResistorChoice)
    (u : NoiseChannel → ℝ) :
    eveUnilateralAliceDecision c (stateWireVoltage c (.low, rB) u)
      (stateWireCurrent c (.low, rB) u) (u (.alice, .low)) = .low := by
  unfold eveUnilateralAliceDecision
  have hmatch : eveHypAliceVoltage (stateWireVoltage c (.low, rB) u)
      (stateWireCurrent c (.low, rB) u) c.resLow = u (.alice, .low) := by
    simpa [KLJNCircuit.res_low] using unilateral_true_hyp_matches c (.low, rB) u
  simp [hmatch]

/-- Exact algebraic residual of Hypothesis (i) (`R_L`) when Alice actually chose `R_H`:
`(U_w + I_w R_L) - U_{L,A} = ((R_L + R_B) U_{H,A} + (R_H - R_L) U_B) / (R_H + R_B) - U_{L,A}`
(`main.tex:156-160, 249`). -/
theorem unilateral_hyp1_residual_when_alice_high (c : KLJNCircuit) (rB : ResistorChoice)
    (u : NoiseChannel → ℝ) :
    eveHypAliceVoltage (stateWireVoltage c (.high, rB) u)
        (stateWireCurrent c (.high, rB) u) c.resLow - u (.alice, .low) =
      ((c.resLow + c.res rB) * u (.alice, .high) +
        (c.resHigh - c.resLow) * u (.bob, rB)) / (c.resHigh + c.res rB) - u (.alice, .low) := by
  have hsum : c.resHigh + c.res rB ≠ 0 := by
    simpa [KLJNCircuit.res_high] using ne_of_gt (c.res_add_pos .high rB)
  rw [eveHypAliceVoltage_eq, stateWireVoltage_eq, stateWireCurrent_eq]
  simp only [KLJNCircuit.res_high]
  rw [wireVoltage_eq_weighted_avg hsum, wireCurrent_eq]
  field_simp [hsum]
  ring

/-- Exact algebraic residual of Hypothesis (ii) (`R_H`) when Alice actually chose `R_L`:
`(U_w + I_w R_H) - U_{H,A} = ((R_H + R_B) U_{L,A} - (R_H - R_L) U_B) / (R_L + R_B) - U_{H,A}`
(`main.tex:246-252`). -/
theorem unilateral_hyp2_residual_when_alice_low (c : KLJNCircuit) (rB : ResistorChoice)
    (u : NoiseChannel → ℝ) :
    eveHypAliceVoltage (stateWireVoltage c (.low, rB) u)
        (stateWireCurrent c (.low, rB) u) c.resHigh - u (.alice, .high) =
      ((c.resHigh + c.res rB) * u (.alice, .low) -
        (c.resHigh - c.resLow) * u (.bob, rB)) / (c.resLow + c.res rB) - u (.alice, .high) := by
  have hsum : c.resLow + c.res rB ≠ 0 := by
    simpa [KLJNCircuit.res_low] using ne_of_gt (c.res_add_pos .low rB)
  rw [eveHypAliceVoltage_eq, stateWireVoltage_eq, stateWireCurrent_eq]
  simp only [KLJNCircuit.res_low]
  rw [wireVoltage_eq_weighted_avg hsum, wireCurrent_eq]
  field_simp [hsum]
  ring

/-- Under independent Gaussian Johnson noise, Eve's false Alice hypothesis matches the wrong
known generator voltage with probability `0` at any single sample (`main.tex:159, 249`). -/
theorem unilateral_false_hyp_match_prob_zero {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) (s : KLJNState) :
    P {ω | eveHypAliceVoltage (stateWireVoltage c s (fun ch ↦ u ch ω))
        (stateWireCurrent c s (fun ch ↦ u ch ω)) (c.res s.1.other) =
        u (.alice, s.1.other) ω} = 0 := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
  have hne1 : (Party.alice, s.1) ≠ (Party.alice, s.1.other) := by
    intro heq
    exact s.1.other_ne (Prod.mk.inj heq).2.symm
  have hne2 : (Party.bob, s.2) ≠ (Party.alice, s.1.other) := by simp
  have hind : IndepFun (fun ω ↦ (u (.alice, s.1) ω, u (.bob, s.2) ω))
      (u (.alice, s.1.other)) P :=
    h.indep.indepFun_prodMk₀ (fun ch ↦ (h.law ch).aemeasurable)
      (.alice, s.1) (.bob, s.2) (.alice, s.1.other) hne1 hne2
  let f : ℝ × ℝ → ℝ := fun p ↦
    eveHypAliceVoltage (wireVoltage (c.res s.1) (c.res s.2) p.1 p.2)
      (wireCurrent (c.res s.1) (c.res s.2) p.1 p.2) (c.res s.1.other)
  have hf_meas : Measurable f := by
    have heq : f = fun p : ℝ × ℝ ↦
        (c.res s.2 * p.1 + c.res s.1 * p.2) / (c.res s.1 + c.res s.2) +
          (p.1 - p.2) / (c.res s.1 + c.res s.2) * c.res s.1.other := by
      funext p
      simp only [f, eveHypAliceVoltage_eq, wireVoltage_eq_weighted_avg hsum, wireCurrent_eq]
    rw [heq]
    fun_prop
  have hmPair : AEMeasurable (fun ω ↦ (u (.alice, s.1) ω, u (.bob, s.2) ω)) P :=
    (h.law (.alice, s.1)).aemeasurable.prodMk (h.law (.bob, s.2)).aemeasurable
  have hmOther : AEMeasurable (u (.alice, s.1.other)) P :=
    (h.law (.alice, s.1.other)).aemeasurable
  have hjoint : P.map (fun ω ↦ ((u (.alice, s.1) ω, u (.bob, s.2) ω), u (.alice, s.1.other) ω)) =
      (P.map (fun ω ↦ (u (.alice, s.1) ω, u (.bob, s.2) ω))).prod
        (gaussianReal 0 (c.johnsonVar s.1.other)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmPair hmOther).mp hind,
      (h.law (.alice, s.1.other)).map_eq]
  let E : Set ((ℝ × ℝ) × ℝ) := {q | f q.1 = q.2}
  have hE_meas : MeasurableSet E :=
    measurableSet_eq_fun (hf_meas.comp measurable_fst) measurable_snd
  have hpre : {ω | eveHypAliceVoltage (stateWireVoltage c s (fun ch ↦ u ch ω))
        (stateWireCurrent c s (fun ch ↦ u ch ω)) (c.res s.1.other) = u (.alice, s.1.other) ω} =
      (fun ω ↦ ((u (.alice, s.1) ω, u (.bob, s.2) ω), u (.alice, s.1.other) ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, f, stateWireVoltage_eq, stateWireCurrent_eq]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hmPair.prodMk hmOther) hE_meas, hjoint,
    Measure.prod_apply hE_meas]
  have hzero : ∀ p : ℝ × ℝ, gaussianReal 0 (c.johnsonVar s.1.other) (Prod.mk p ⁻¹' E) = 0 := by
    intro p
    have hslice : Prod.mk p ⁻¹' E = {f p} := by
      ext x; simp [E, eq_comm]
    rw [hslice]
    exact gaussianReal_absolutelyContinuous 0 (c.johnsonVar_ne_zero s.1.other)
      (Real.volume_singleton (a := f p))
  simp [hzero]

/-- Almost-sure Stage-1 recovery of Alice's resistor choice `R_A` from a single sample
(`main.tex:156-160, 249`). -/
theorem unilateral_stage1_identifies_alice_ae {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) (s : KLJNState) :
    ∀ᵐ ω ∂P,
      eveUnilateralAliceDecision c (stateWireVoltage c s (fun ch ↦ u ch ω))
        (stateWireCurrent c s (fun ch ↦ u ch ω)) (u (.alice, .low) ω) = s.1 := by
  rcases s with ⟨rA, rB⟩
  cases rA
  · exact Eventually.of_forall fun ω ↦ unilateral_stage1_alice_low_exact c rB (fun ch ↦ u ch ω)
  · have hfalse : P {ω | eveHypAliceVoltage (stateWireVoltage c (.high, rB) (fun ch ↦ u ch ω))
        (stateWireCurrent c (.high, rB) (fun ch ↦ u ch ω)) c.resLow =
        u (.alice, .low) ω} = 0 := by
      simpa [ResistorChoice.other_high, KLJNCircuit.res_low] using
        unilateral_false_hyp_match_prob_zero h (.high, rB)
    have hae : ∀ᵐ ω ∂P,
        eveHypAliceVoltage (stateWireVoltage c (.high, rB) (fun ch ↦ u ch ω))
          (stateWireCurrent c (.high, rB) (fun ch ↦ u ch ω)) c.resLow ≠
          u (.alice, .low) ω := by
      rw [ae_iff]
      simpa [not_not] using hfalse
    exact hae.mono fun ω hω ↦ by
      unfold eveUnilateralAliceDecision
      simp [hω]

/-! ### Instantaneous Unidentifiability of Bob's Resistor (`main.tex:40, 265-266`) -/

/-- Instantaneous unidentifiability of Bob's resistor under unilateral knowledge: given any
Alice resistor `R_A`, Alice noise voltage `U_A`, and observed wire pair `(U_w, I_w)` satisfying
`U_w + I_w R_A = U_A`, BOTH candidate Bob resistors `rB ∈ {R_L, R_H}` admit a unique Bob noise
voltage `U_B = U_w - I_w R_B` that produces the exact same `(U_w, I_w)`. Thus Eve cannot deduce
`R_B` algebraically from instantaneous wire measurements and must use the bit exchange period
(`main.tex:40, 161, 265-266`). -/
theorem unilateral_bob_unidentifiable_from_snapshot (c : KLJNCircuit) (rA : ResistorChoice)
    (uA uW iW : ℝ) (hA : uW + iW * c.res rA = uA) (rB : ResistorChoice) :
    ∃! uB : ℝ,
      wireVoltage (c.res rA) (c.res rB) uA uB = uW ∧
        wireCurrent (c.res rA) (c.res rB) uA uB = iW := by
  have hsum : c.res rA + c.res rB ≠ 0 := ne_of_gt (c.res_add_pos rA rB)
  refine ⟨uW - iW * c.res rB, ?_, ?_⟩
  · have hi : wireCurrent (c.res rA) (c.res rB) uA (uW - iW * c.res rB) = iW := by
      rw [wireCurrent_eq, ← hA]
      field_simp [hsum]
      ring
    refine ⟨?_, hi⟩
    rw [wireVoltage_eq, hi]
    ring
  · intro uB ⟨hu, hi⟩
    rw [wireVoltage_eq, hi] at hu
    linarith

/-! ### Stage 2: Exact Recovery of Bob's Resistor from `U_{w,eff}²` (`main.tex:161, 254`) -/

/-- Eve's Stage-2 algebraic recovery of Bob's resistance `R_B` from Alice's recovered resistor
`rA` and the wire mean-square voltage `U_{w,eff}²` via Eqs. `\ref{meansquare}` and `\ref{Rp}`
(`main.tex:161, 254`). -/
noncomputable def eveUnilateralBobRes (c : KLJNCircuit) (rA : ResistorChoice) (uWms : ℝ) : ℝ :=
  eveRecoverBobRes (c.res rA) (eveRecoverParallelRes c uWms)

/-- Eve's Stage-2 midpoint threshold classifier for Bob's binary resistor choice `rB` given `rA`
and an observed/estimated wire mean-square voltage `uWms`. -/
noncomputable def eveUnilateralBobChoice (c : KLJNCircuit) (rA : ResistorChoice)
    (uWms : ℝ) : ResistorChoice :=
  if uWms < (wireMeanSquareVoltage c (rA, .low) + wireMeanSquareVoltage c (rA, .high)) / 2 then
    .low
  else
    .high

/-- Strict positive gap between Bob's two possible wire mean-square voltage levels once Alice's
resistor `rA` is known: `U_{w,eff}²(rA, L) < U_{w,eff}²(rA, H)`. -/
theorem unilateral_stage2_level_lt (c : KLJNCircuit) (rA : ResistorChoice) :
    wireMeanSquareVoltage c (rA, .low) < wireMeanSquareVoltage c (rA, .high) := by
  obtain ⟨h1, h2, h3⟩ := wireMeanSquareVoltage_three_levels c
  cases rA
  · exact h1
  · exact h3

/-- Exact Stage-2 algebraic recovery: given Alice's resistor `s.1` and the exact mean-square wire
voltage `U_{w,eff}²(s)`, Eve recovers `R_B = c.res s.2` (`main.tex:161, 254`). -/
theorem unilateral_stage2_exact_recovery (c : KLJNCircuit) (s : KLJNState) :
    eveUnilateralBobRes c s.1 (wireMeanSquareVoltage c s) = c.res s.2 :=
  alice_recovers_bob_from_wireMeanSquareVoltage c s

/-- Exact Stage-2 threshold classification at the true mean-square wire voltage. -/
theorem unilateral_stage2_threshold_exact (c : KLJNCircuit) (s : KLJNState) :
    eveUnilateralBobChoice c s.1 (wireMeanSquareVoltage c s) = s.2 := by
  have hlt := unilateral_stage2_level_lt c s.1
  rcases s with ⟨rA, rB⟩
  cases rB
  · unfold eveUnilateralBobChoice
    have : wireMeanSquareVoltage c (rA, .low) <
        (wireMeanSquareVoltage c (rA, .low) + wireMeanSquareVoltage c (rA, .high)) / 2 := by
      linarith
    simp [this]
  · unfold eveUnilateralBobChoice
    have : ¬ wireMeanSquareVoltage c (rA, .high) <
        (wireMeanSquareVoltage c (rA, .low) + wireMeanSquareVoltage c (rA, .high)) / 2 := by
      linarith
    simp [this]

/-- Full two-stage unilateral attack soundness (`main.tex:146-162, 241-255`): combining Stage 1
(single-sample Eq. `\ref{UA}`) and Stage 2 (`U_{w,eff}²`) recovers the exact resistor state
`s = (R_A, R_B)` — and hence cracks the secure bit in `HL`/`LH` — with probability `1`. -/
theorem unilateral_full_attack_recovers_state_ae {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) (s : KLJNState) :
    ∀ᵐ ω ∂P,
      let rA := eveUnilateralAliceDecision c (stateWireVoltage c s (fun ch ↦ u ch ω))
        (stateWireCurrent c s (fun ch ↦ u ch ω)) (u (.alice, .low) ω)
      (rA, eveUnilateralBobChoice c rA (wireMeanSquareVoltage c s)) = s ∧
        eveUnilateralBobRes c rA (wireMeanSquareVoltage c s) = c.res s.2 := by
  refine (unilateral_stage1_identifies_alice_ae h s).mono fun ω hω ↦ ?_
  dsimp only
  rw [hω]
  exact ⟨Prod.ext rfl (unilateral_stage2_threshold_exact c s),
    unilateral_stage2_exact_recovery c s⟩

/-! ### Finite-Sample Bit-Exchange-Period Statistical Recovery (`main.tex:161, 254, 265`) -/

/-- Empirical mean-square wire voltage over `N` Nyquist samples in a bit exchange period:
`V̂_N = (1 / N) ∑_{j=0}^{N-1} U_w(j)²`. -/
noncomputable def sampleMeanSquare {Ω : Type*} (c : KLJNCircuit) (s : KLJNState) {N : ℕ}
    (u : Fin N → NoiseChannel → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j : Fin N, (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2) / (N : ℝ)

private lemma memLp_sq_two_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    MemLp (fun ω ↦ X ω ^ 2) 2 P := by
  have hX4 : MemLp X 4 P := hX.hasGaussianLaw.memLp (p := 4) (by norm_num)
  have hHolder : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
    refine ⟨?_⟩
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  simpa [Pi.mul_def, sq] using hX4.mul hX4

/-- Exact variance of the square of a centered Gaussian random variable `X ~ N(0, v)`:
`Var[X²] = 2 v²`. -/
theorem gaussianReal_sq_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hprob : IsProbabilityMeasure P)
    (hX : HasLaw X (gaussianReal 0 v) P) :
    Var[fun ω ↦ X ω ^ 2; P] = 2 * (v : ℝ) ^ 2 := by
  have hmem2 : MemLp (fun ω ↦ X ω ^ 2) 2 P := memLp_sq_two_of_gaussianReal hX
  rw [variance_eq_sub hmem2]
  have hsq2 : ((fun ω ↦ X ω ^ 2) ^ 2) = (fun x : ℝ ↦ (x - 0) ^ 4) ∘ X := by
    funext ω; simp only [Pi.pow_apply, Function.comp_apply, sub_zero]; ring
  have hsq1 : (fun ω ↦ X ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X := rfl
  rw [hsq2, hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v,
    hsq1, hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal 0 v]
  ring

/-- Unbiasedness of the empirical mean-square wire voltage over `N ≥ 1` Nyquist samples:
`E[V̂_N] = U_{w,eff}²`. -/
theorem sampleMeanSquare_expectation_eq {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {N : ℕ} (hN : 0 < N) {P : Measure Ω} {u : Fin N → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c N P u) (s : KLJNState) :
    ∫ ω, sampleMeanSquare c s u ω ∂P = wireMeanSquareVoltage c s := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hint : ∀ j : Fin N,
      Integrable (fun ω ↦ (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2) P := by
    intro j
    have hlaw : HasLaw (fun ω ↦ stateWireVoltage c s (fun ch ↦ u j ch ω))
        (gaussianReal 0 (wireVoltageVar c s)) P := by
      simpa [stateWireVoltage_eq] using wireVoltage_hasLaw ((h.snapshot j).pair s)
    exact (memLp_sq_two_of_gaussianReal hlaw).integrable one_le_two
  have hmean_j : ∀ j : Fin N,
      ∫ ω, (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2 ∂P = wireMeanSquareVoltage c s := by
    intro j
    have hsec := wireVoltage_second_moment_eq_johnson ((h.snapshot j).pair s)
    rw [wireMeanSquareVoltage_eq]
    simpa [stateWireVoltage_eq] using hsec
  unfold sampleMeanSquare
  rw [integral_div, integral_finsetSum _ (fun j _ ↦ hint j)]
  simp only [hmean_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNR]

/-- Exact variance of the empirical mean-square wire voltage over `N ≥ 1` independent Nyquist
samples: `Var[V̂_N] = 2 (U_{w,eff}²)² / N`. -/
theorem sampleMeanSquare_variance_eq {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {N : ℕ} (hN : 0 < N) {P : Measure Ω} {u : Fin N → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c N P u) (s : KLJNState) :
    Var[sampleMeanSquare c s u; P] = 2 * (wireMeanSquareVoltage c s) ^ 2 / (N : ℝ) := by
  have hprob : IsProbabilityMeasure P := h.isProb
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
  let Y : Fin N → Ω → ℝ := fun j ω ↦ (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2
  have hlawY_base : ∀ j : Fin N,
      HasLaw (fun ω ↦ stateWireVoltage c s (fun ch ↦ u j ch ω))
        (gaussianReal 0 (wireVoltageVar c s)) P := by
    intro j
    simpa [stateWireVoltage_eq] using wireVoltage_hasLaw ((h.snapshot j).pair s)
  have hmemY : ∀ j : Fin N, MemLp (Y j) 2 P :=
    fun j ↦ memLp_sq_two_of_gaussianReal (hlawY_base j)
  have hindY : iIndepFun Y P := by
    let g : (NoiseChannel → ℝ) → ℝ := fun v ↦ (stateWireVoltage c s v) ^ 2
    have hg : Measurable g := by
      have heq : g = fun v : NoiseChannel → ℝ ↦
          ((c.res s.2 * v (.alice, s.1) + c.res s.1 * v (.bob, s.2)) /
            (c.res s.1 + c.res s.2)) ^ 2 := by
        funext v
        simp only [g, stateWireVoltage_eq, wireVoltage_eq_weighted_avg hsum]
      rw [heq]
      fun_prop
    exact h.iIndepFun_timeSlices.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hvar_sum : Var[fun ω ↦ ∑ j : Fin N, Y j ω; P] =
      (N : ℝ) * (2 * (wireMeanSquareVoltage c s) ^ 2) := by
    rw [variance_fun_sum hmemY]
    have hdiag : ∀ i : Fin N, ∑ j : Fin N, cov[Y i, Y j; P] =
        2 * (wireMeanSquareVoltage c s) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hmemY i).aestronglyMeasurable.aemeasurable]
        simpa [Y, coe_wireVoltageVar] using gaussianReal_sq_variance hprob (hlawY_base i)
      · intro j _ hji
        exact (hindY.indepFun hji.symm).covariance_eq_zero (hmemY i) (hmemY j)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp [hdiag]
  have hrew : sampleMeanSquare c s u = fun ω ↦ (N : ℝ)⁻¹ * (∑ j : Fin N, Y j ω) := by
    funext ω
    unfold sampleMeanSquare
    simp only [Y, div_eq_inv_mul]
  rw [hrew, variance_const_mul, hvar_sum]
  field_simp [hNR]

/-- Finite-sample Chebyshev misclassification bound for Stage 2 of the unilateral attack over a
bit exchange period of `N ≥ 1` independent Nyquist samples (`main.tex:161, 254, 265`):
`P(eveUnilateralBobChoice ≠ s.2) ≤ 8 (U_{w,eff}²(s))² / (N δ²)`, where
`δ = U_{w,eff}²(s.1, H) - U_{w,eff}²(s.1, L) > 0`. -/
theorem unilateral_stage2_threshold_error_le {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {N : ℕ} (hN : 0 < N) {P : Measure Ω} {u : Fin N → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c N P u) (s : KLJNState) :
    P {ω | eveUnilateralBobChoice c s.1 (sampleMeanSquare c s u ω) ≠ s.2} ≤
      ENNReal.ofReal (8 * (wireMeanSquareVoltage c s) ^ 2 /
        ((N : ℝ) * (wireMeanSquareVoltage c (s.1, .high) -
          wireMeanSquareVoltage c (s.1, .low)) ^ 2)) := by
  have hprob : IsProbabilityMeasure P := h.isProb
  set δ : ℝ := wireMeanSquareVoltage c (s.1, .high) - wireMeanSquareVoltage c (s.1, .low)
  have hδ_pos : 0 < δ := sub_pos.mpr (unilateral_stage2_level_lt c s.1)
  have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
  have hmem : MemLp (sampleMeanSquare c s u) 2 P := by
    have hmem_j : ∀ j : Fin N,
        MemLp (fun ω ↦ (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2) 2 P := by
      intro j
      have hlaw : HasLaw (fun ω ↦ stateWireVoltage c s (fun ch ↦ u j ch ω))
          (gaussianReal 0 (wireVoltageVar c s)) P := by
        simpa [stateWireVoltage_eq] using wireVoltage_hasLaw ((h.snapshot j).pair s)
      exact memLp_sq_two_of_gaussianReal hlaw
    have hsum_mem : MemLp (fun ω ↦ ∑ j : Fin N,
        (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2) 2 P := by
      classical
      have hgen : ∀ t : Finset (Fin N), MemLp (fun ω ↦ ∑ j ∈ t,
          (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2) 2 P := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp
        | insert a t ha ih =>
          simpa [Finset.sum_insert ha, Pi.add_def] using (hmem_j a).add ih
      exact hgen Finset.univ
    have hrew : sampleMeanSquare c s u =
        fun ω ↦ (N : ℝ)⁻¹ * (∑ j : Fin N, (stateWireVoltage c s (fun ch ↦ u j ch ω)) ^ 2) := by
      funext ω; unfold sampleMeanSquare; rw [div_eq_inv_mul]
    rw [hrew]
    exact hsum_mem.const_mul (N : ℝ)⁻¹
  have hsub : {ω | eveUnilateralBobChoice c s.1 (sampleMeanSquare c s u ω) ≠ s.2} ⊆
      {ω | δ / 2 ≤ |sampleMeanSquare c s u ω - ∫ ω', sampleMeanSquare c s u ω' ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sampleMeanSquare_expectation_eq hN h s]
    rcases s with ⟨rA, rB⟩
    cases rB
    · unfold eveUnilateralBobChoice at hω
      have hge : (wireMeanSquareVoltage c (rA, .low) + wireMeanSquareVoltage c (rA, .high)) / 2 ≤
          sampleMeanSquare c (rA, .low) u ω := by
        by_contra hlt
        push Not at hlt
        simp [hlt] at hω
      have hdiff : δ / 2 ≤ sampleMeanSquare c (rA, .low) u ω -
          wireMeanSquareVoltage c (rA, .low) := by
        simp only [δ]
        linarith
      exact le_trans hdiff (le_abs_self _)
    · unfold eveUnilateralBobChoice at hω
      have hlt : sampleMeanSquare c (rA, .high) u ω <
          (wireMeanSquareVoltage c (rA, .low) + wireMeanSquareVoltage c (rA, .high)) / 2 := by
        by_contra hge
        simp [hge] at hω
      have hdiff : δ / 2 ≤ -(sampleMeanSquare c (rA, .high) u ω -
          wireMeanSquareVoltage c (rA, .high)) := by
        simp only [δ]
        linarith
      exact le_trans hdiff (neg_le_abs _)
  have hcheb := meas_ge_le_variance_div_sq hmem hhalf_pos
  have halg : Var[sampleMeanSquare c s u; P] / (δ / 2) ^ 2 =
      8 * (wireMeanSquareVoltage c s) ^ 2 / ((N : ℝ) * δ ^ 2) := by
    rw [sampleMeanSquare_variance_eq hN h s]
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hδne : δ ≠ 0 := ne_of_gt hδ_pos
    field_simp [hNR, hδne]
    ring
  calc
    P {ω | eveUnilateralBobChoice c s.1 (sampleMeanSquare c s u ω) ≠ s.2}
        ≤ P {ω | δ / 2 ≤ |sampleMeanSquare c s u ω - ∫ ω', sampleMeanSquare c s u ω' ∂P|} :=
      measure_mono hsub
    _ ≤ ENNReal.ofReal (Var[sampleMeanSquare c s u; P] / (δ / 2) ^ 2) := hcheb
    _ = ENNReal.ofReal (8 * (wireMeanSquareVoltage c s) ^ 2 / ((N : ℝ) * δ ^ 2)) := by rw [halg]

/-- As the number `N` of Nyquist samples in the bit exchange period grows, Eve's Stage-2
Chebyshev misclassification bound converges to `0` (`main.tex:161, 254, 265`). -/
theorem unilateral_stage2_error_bound_tendsto_zero (c : KLJNCircuit) (s : KLJNState) :
    Tendsto (fun N : ℕ ↦ 8 * (wireMeanSquareVoltage c s) ^ 2 /
      ((N : ℝ) * (wireMeanSquareVoltage c (s.1, .high) -
        wireMeanSquareVoltage c (s.1, .low)) ^ 2)) atTop (𝓝 0) := by
  set C : ℝ := 8 * (wireMeanSquareVoltage c s) ^ 2 /
    (wireMeanSquareVoltage c (s.1, .high) - wireMeanSquareVoltage c (s.1, .low)) ^ 2
  have hrew : (fun N : ℕ ↦ 8 * (wireMeanSquareVoltage c s) ^ 2 /
      ((N : ℝ) * (wireMeanSquareVoltage c (s.1, .high) -
        wireMeanSquareVoltage c (s.1, .low)) ^ 2)) =
      fun N : ℕ ↦ C * ((N : ℝ)⁻¹) := by
    funext N
    simp only [C, div_eq_mul_inv, mul_inv]
    ring
  rw [hrew]
  simpa using tendsto_const_nhds.mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

end Papers.arxiv_2112_09052
