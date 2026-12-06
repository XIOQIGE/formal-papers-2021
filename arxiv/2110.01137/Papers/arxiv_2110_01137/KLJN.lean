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

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2110_01137.ColdResistor

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core KLJN Key Distribution Scheme

This module formalizes Section 1.3 (Equations (6)–(7)) of Jiaao Song and Laszlo B. Kish,
*From cold resistor to secure key exchanger* (`arXiv:2110.01137`), together with the discrete
two-choice bit-situation types (`Choice`, `Situation`) shared with the cold-resistor key exchanger
in Section 2.

## Main definitions

- `Choice`: Alice's or Bob's binary choice (`low` for `L`, `high` for `H`).
- `Situation`: pair of choices `Choice × Choice` representing `LL`, `LH`, `HL`, and `HH`.
- `Situation.isSecure`, `Situation.swap`, `Situation.keyBit`: secure-bit classification,
  Alice–Bob symmetry swap, and the agreed truth table (`LH ↦ false`, `HL ↦ true`).
- `parallelResistance`: parallel resistor combination `R_p = R_A R_B / (R_A + R_B)` (Equation (7)).
- `kljnMeanSqVoltage`: KLJN wire mean-square voltage `4 k T_eff R_p Δf_B` (Equation (6)).
- `kljnWireVoltage`: Kirchhoff voltage divider `(R_B U_A + R_A U_B) / (R_A + R_B)`.

## Main results

- `kljn_meanSq_from_kirchhoff`: derives Equation (6) from Kirchhoff's law on a probability space
  with independent zero-mean Johnson noise voltages `U_A`, `U_B`.
- `kljnMeanSqVoltage_ordering`: for `0 < R_L < R_H`, establishes the strict separation
  `⟨U_w²⟩_LL < ⟨U_w²⟩_LH = ⟨U_w²⟩_HL < ⟨U_w²⟩_HH` (Figure 5).
- `kljn_alice_unique_decode`, `kljn_bob_unique_decode`: Alice and Bob each uniquely determine the
  partner's resistor from their own choice and the wire mean-square voltage.
- `kljn_eve_ambiguous_iff`: Eve identifies `LL` and `HH` uniquely, while `LH` and `HL` produce
  identical mean-square voltage.
- `kljn_mutualInfo_eq_zero`, `kljn_secureKey_entropy`: conditioned on secure situations, the
  shared key bit has 1 bit of Shannon entropy and zero mutual information with Eve's mean-square
  voltage observation.
-/

public section

namespace Papers.arxiv_2110_01137

open MeasureTheory ProbabilityTheory

/-- One party's binary circuit setting: low (`L`) or high (`H`), representing resistor choice
`{R_L, R_H}` in Section 1.3 and amplification choice `{A_L, A_H}` in Section 2.2. -/
inductive Choice : Type
  /-- Low setting (`R_L` in KLJN; `A_L < 0` in the cold-resistor key exchanger). -/
  | low
  /-- High setting (`R_H` in KLJN; `A_H > 0` in the cold-resistor key exchanger). -/
  | high
  deriving DecidableEq, Repr

/-- `Fintype` instance on the two-element type `Choice`. -/
instance Choice.instFintype : Fintype Choice where
  elems := {.low, .high}
  complete x := by cases x <;> simp

/-- `Choice` is nonempty. -/
instance Choice.instNonempty : Nonempty Choice := ⟨.low⟩

/-- The cardinality of `Choice` is `2`. -/
@[simp]
theorem Choice.card_eq_two : Fintype.card Choice = 2 := rfl

/-- Flips `low` and `high`. -/
@[expose]
def Choice.flip : Choice → Choice
  | .low => .high
  | .high => .low

/-- Flipping `Choice.low` yields `Choice.high`. -/
@[simp]
theorem Choice.flip_low : Choice.flip .low = .high := rfl

/-- Flipping `Choice.high` yields `Choice.low`. -/
@[simp]
theorem Choice.flip_high : Choice.flip .high = .low := rfl

/-- Flipping `Choice` twice is the identity. -/
@[simp]
theorem Choice.flip_flip (c : Choice) : c.flip.flip = c := by
  cases c <;> rfl

/-- Flipping a `Choice` always produces a distinct value. -/
theorem Choice.flip_ne (c : Choice) : c.flip ≠ c := by
  cases c <;> decide

/-- A two-party bit situation `(a, b)` where `a` is Alice's choice and `b` is Bob's choice:
`LL = (low, low)`, `LH = (low, high)`, `HL = (high, low)`, `HH = (high, high)`. -/
abbrev Situation : Type := Choice × Choice

/-- The `LL` situation (both Alice and Bob choose low). -/
abbrev Situation.LL : Situation := (.low, .low)

/-- The `LH` situation (Alice chooses low, Bob chooses high). -/
abbrev Situation.LH : Situation := (.low, .high)

/-- The `HL` situation (Alice chooses high, Bob chooses low). -/
abbrev Situation.HL : Situation := (.high, .low)

/-- The `HH` situation (both Alice and Bob choose high). -/
abbrev Situation.HH : Situation := (.high, .high)

/-- A bit situation is secure (`LH` or `HL`) when Alice and Bob make opposite choices
(Sections 1.3 and 2.2). -/
@[expose]
def Situation.isSecure (s : Situation) : Bool :=
  decide (s.1 ≠ s.2)

/-- `LL` is insecure. -/
@[simp]
theorem Situation.isSecure_low_low : Situation.isSecure (.low, .low) = false := rfl

/-- `LH` is secure. -/
@[simp]
theorem Situation.isSecure_low_high : Situation.isSecure (.low, .high) = true := rfl

/-- `HL` is secure. -/
@[simp]
theorem Situation.isSecure_high_low : Situation.isSecure (.high, .low) = true := rfl

/-- `HH` is insecure. -/
@[simp]
theorem Situation.isSecure_high_high : Situation.isSecure (.high, .high) = false := rfl

/-- Swapping Alice's and Bob's roles exchanges `LH` and `HL` while fixing `LL` and `HH`
(Section 3.3 wire-swap symmetry). -/
@[expose]
def Situation.swap (s : Situation) : Situation :=
  (s.2, s.1)

/-- Swapping a pair `(a, b)` yields `(b, a)`. -/
@[simp]
theorem Situation.swap_pair (a b : Choice) : Situation.swap (a, b) = (b, a) := rfl

/-- Agreed truth table for secure situations (Sections 1.3 and 2.2): `LH` maps to key bit `0`
(`false`) and `HL` maps to key bit `1` (`true`). -/
@[expose]
def Situation.keyBit (s : Situation) : Bool :=
  decide (s.1 = .high)

/-- `keyBit` on `(low, b)` is `false`. -/
@[simp]
theorem Situation.keyBit_low (b : Choice) : Situation.keyBit (.low, b) = false := rfl

/-- `keyBit` on `(high, b)` is `true`. -/
@[simp]
theorem Situation.keyBit_high (b : Choice) : Situation.keyBit (.high, b) = true := rfl

/-- `Situation.swap` is an involution. -/
@[simp]
theorem Situation.swap_swap (s : Situation) : s.swap.swap = s := by
  cases s; rfl

/-- Swapping Alice and Bob preserves security of a bit situation. -/
@[simp]
theorem Situation.isSecure_swap (s : Situation) : s.swap.isSecure = s.isSecure := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- Characterization of secure situations: `s.isSecure = true` iff `s = LH ∨ s = HL`. -/
theorem Situation.isSecure_iff (s : Situation) :
    s.isSecure = true ↔ s = Situation.LH ∨ s = Situation.HL := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- Characterization of insecure situations: `s.isSecure = false` iff `s = LL ∨ s = HH`. -/
theorem Situation.not_isSecure_iff (s : Situation) :
    s.isSecure = false ↔ s = Situation.LL ∨ s = Situation.HH := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- On secure situations, swapping Alice and Bob negates the shared key bit. -/
theorem Situation.keyBit_swap_of_isSecure {s : Situation} (hs : s.isSecure = true) :
    s.swap.keyBit = !s.keyBit := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> simp_all [Situation.isSecure, Situation.swap, Situation.keyBit]

/-- In a secure situation, Bob can compute the same shared key bit from his own choice `b` alone
by inverting it (`LH ↦ false`, `HL ↦ true`). -/
theorem Situation.bob_keyBit_eq {s : Situation} (hs : s.isSecure = true) :
    decide (s.2 = .low) = s.keyBit := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> simp_all [Situation.isSecure, Situation.keyBit]

/-- Parallel combination resistance `R_p = R_A R_B / (R_A + R_B)` (Section 1.3, Equation (7)). -/
noncomputable def parallelResistance (RA RB : ℝ) : ℝ :=
  RA * RB / (RA + RB)

/-- Resistance value selected by a `Choice` given low and high resistances `R_L` and `R_H`. -/
def resistorOfChoice (RL RH : ℝ) : Choice → ℝ
  | .low => RL
  | .high => RH

/-- Mean-square voltage on the KLJN wire `⟨U_w²⟩ = 4 k T_eff R_p Δf_B`
(Section 1.3, Equation (6)). -/
noncomputable def kljnMeanSqVoltage (k Teff dfB RA RB : ℝ) : ℝ :=
  4 * k * Teff * parallelResistance RA RB * dfB

/-- Mean-square KLJN wire voltage evaluated at a bit situation `(a, b)`. -/
noncomputable def kljnSituationVoltage (k Teff dfB RL RH : ℝ) (s : Situation) : ℝ :=
  kljnMeanSqVoltage k Teff dfB (resistorOfChoice RL RH s.1) (resistorOfChoice RL RH s.2)

/-- Instantaneous Kirchhoff voltage-divider wire voltage `(R_B U_A + R_A U_B) / (R_A + R_B)`
generated by thermal noise sources `U_A` (in series with `R_A`) and `U_B` (in series with `R_B`). -/
noncomputable def kljnWireVoltage (RA RB uA uB : ℝ) : ℝ :=
  (RB * uA + RA * uB) / (RA + RB)

/-- Parallel resistance is symmetric in Alice's and Bob's resistors. -/
theorem parallelResistance_comm (RA RB : ℝ) :
    parallelResistance RA RB = parallelResistance RB RA := by
  rw [parallelResistance, parallelResistance, mul_comm, add_comm]

/-- Equal resistors in parallel yield half their resistance: `R_p(R, R) = R / 2`. -/
theorem parallelResistance_self {R : ℝ} (hR : 0 < R) :
    parallelResistance R R = R / 2 := by
  rw [parallelResistance]
  have hR' : R ≠ 0 := ne_of_gt hR
  field_simp [hR']
  ring

/-- Strict ordering of parallel resistances for `0 < R_L < R_H`:
`R_p(R_L, R_L) < R_p(R_L, R_H) = R_p(R_H, R_L) < R_p(R_H, R_H)`. -/
theorem parallelResistance_ordering {RL RH : ℝ} (hRL : 0 < RL) (hLH : RL < RH) :
    parallelResistance RL RL < parallelResistance RL RH ∧
    parallelResistance RL RH = parallelResistance RH RL ∧
    parallelResistance RL RH < parallelResistance RH RH := by
  have hRH : 0 < RH := lt_trans hRL hLH
  have hsum : 0 < RL + RH := by linarith
  refine ⟨?_, parallelResistance_comm RL RH, ?_⟩
  · rw [parallelResistance_self hRL, parallelResistance]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hsum]
    nlinarith
  · rw [parallelResistance_self hRH, parallelResistance]
    rw [div_lt_div_iff₀ hsum (by norm_num : (0 : ℝ) < 2)]
    nlinarith

/-- Kirchhoff-law derivation of Equation (6): on a measure space `(Ω, μ)`, if `U_A` and `U_B`
are independent zero-mean `L²` thermal noise voltages with mean-square values
`4 k T_eff R_A Δf_B` and `4 k T_eff R_B Δf_B`, then the wire voltage
`U_w = (R_B U_A + R_A U_B) / (R_A + R_B)` has mean-square value
`⟨U_w²⟩ = 4 k T_eff R_p Δf_B`. -/
theorem kljn_meanSq_from_kirchhoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {UA UB : Ω → ℝ}
    (hA : MemLp UA 2 μ) (hB : MemLp UB 2 μ) (hInd : IndepFun UA UB μ)
    (hZeroA : ∫ ω, UA ω ∂μ = 0)
    {k Teff dfB RA RB : ℝ} (hRA : 0 < RA) (hRB : 0 < RB)
    (hVarA : ∫ ω, (UA ω) ^ 2 ∂μ = 4 * k * Teff * RA * dfB)
    (hVarB : ∫ ω, (UB ω) ^ 2 ∂μ = 4 * k * Teff * RB * dfB) :
    ∫ ω, (kljnWireVoltage RA RB (UA ω) (UB ω)) ^ 2 ∂μ =
      kljnMeanSqVoltage k Teff dfB RA RB := by
  have hsum : RA + RB ≠ 0 := by linarith
  have hA2 : Integrable (fun ω ↦ (UA ω) ^ 2) μ := by
    have hmul : Integrable (fun ω ↦ UA ω * UA ω) μ := hA.integrable_mul hA
    simpa only [pow_two] using hmul
  have hB2 : Integrable (fun ω ↦ (UB ω) ^ 2) μ := by
    have hmul : Integrable (fun ω ↦ UB ω * UB ω) μ := hB.integrable_mul hB
    simpa only [pow_two] using hmul
  have hAB : Integrable (fun ω ↦ UA ω * UB ω) μ := hA.integrable_mul hB
  have hCross : ∫ ω, UA ω * UB ω ∂μ = 0 := by
    rw [hInd.integral_fun_mul_eq_mul_integral hA.aestronglyMeasurable hB.aestronglyMeasurable,
      hZeroA, zero_mul]
  have hExpand : ∀ ω, (kljnWireVoltage RA RB (UA ω) (UB ω)) ^ 2 =
      (RB / (RA + RB)) ^ 2 * (UA ω) ^ 2 + (RA / (RA + RB)) ^ 2 * (UB ω) ^ 2 +
      (2 * RA * RB / (RA + RB) ^ 2) * (UA ω * UB ω) := by
    intro ω
    rw [kljnWireVoltage]
    field_simp [hsum]
    ring
  have hT1 : Integrable (fun ω ↦ (RB / (RA + RB)) ^ 2 * (UA ω) ^ 2) μ := hA2.const_mul _
  have hT2 : Integrable (fun ω ↦ (RA / (RA + RB)) ^ 2 * (UB ω) ^ 2) μ := hB2.const_mul _
  have hT3 : Integrable (fun ω ↦ (2 * RA * RB / (RA + RB) ^ 2) * (UA ω * UB ω)) μ :=
    hAB.const_mul _
  have hT12 : Integrable (fun ω ↦ (RB / (RA + RB)) ^ 2 * (UA ω) ^ 2 +
      (RA / (RA + RB)) ^ 2 * (UB ω) ^ 2) μ := hT1.add hT2
  simp_rw [hExpand]
  rw [integral_add hT12 hT3, integral_add hT1 hT2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hVarA, hVarB, hCross, mul_zero, add_zero]
  rw [kljnMeanSqVoltage, parallelResistance]
  field_simp [hsum]
  ring

/-- Strict voltage separation of the four KLJN resistor combinations (Section 1.3, Figure 5):
`⟨U_w²⟩_LL < ⟨U_w²⟩_LH = ⟨U_w²⟩_HL < ⟨U_w²⟩_HH`. -/
theorem kljnSituationVoltage_ordering {k Teff dfB RL RH : ℝ}
    (hk : 0 < k) (hT : 0 < Teff) (hdf : 0 < dfB) (hRL : 0 < RL) (hLH : RL < RH) :
    kljnSituationVoltage k Teff dfB RL RH Situation.LL <
      kljnSituationVoltage k Teff dfB RL RH Situation.LH ∧
    kljnSituationVoltage k Teff dfB RL RH Situation.LH =
      kljnSituationVoltage k Teff dfB RL RH Situation.HL ∧
    kljnSituationVoltage k Teff dfB RL RH Situation.LH <
      kljnSituationVoltage k Teff dfB RL RH Situation.HH := by
  have hord := parallelResistance_ordering hRL hLH
  have hpos : 0 < 4 * k * Teff * dfB := by positivity
  simp only [kljnSituationVoltage, kljnMeanSqVoltage, resistorOfChoice]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hord.1]
  · rw [hord.2.1]
  · nlinarith [hord.2.2]

/-- In KLJN, `LL` is uniquely identified by its mean-square wire voltage (Section 1.3). -/
theorem kljn_eq_LL_iff {k Teff dfB RL RH : ℝ}
    (hk : 0 < k) (hT : 0 < Teff) (hdf : 0 < dfB) (hRL : 0 < RL) (hLH : RL < RH)
    (s : Situation) :
    kljnSituationVoltage k Teff dfB RL RH s =
      kljnSituationVoltage k Teff dfB RL RH Situation.LL ↔ s = Situation.LL := by
  have ⟨h1, h2, h3⟩ := kljnSituationVoltage_ordering hk hT hdf hRL hLH
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · constructor
    · intro heq; linarith
    · intro h; cases h
  · constructor
    · intro heq; linarith
    · intro h; cases h
  · constructor
    · intro heq; linarith
    · intro h; cases h

/-- In KLJN, `HH` is uniquely identified by its mean-square wire voltage (Section 1.3). -/
theorem kljn_eq_HH_iff {k Teff dfB RL RH : ℝ}
    (hk : 0 < k) (hT : 0 < Teff) (hdf : 0 < dfB) (hRL : 0 < RL) (hLH : RL < RH)
    (s : Situation) :
    kljnSituationVoltage k Teff dfB RL RH s =
      kljnSituationVoltage k Teff dfB RL RH Situation.HH ↔ s = Situation.HH := by
  have ⟨h1, h2, h3⟩ := kljnSituationVoltage_ordering hk hT hdf hRL hLH
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · constructor
    · intro heq; linarith
    · intro h; cases h
  · constructor
    · intro heq; linarith
    · intro h; cases h
  · constructor
    · intro heq; linarith
    · intro h; cases h
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Eve's ambiguity on secure KLJN situations (Section 1.3): a situation produces the secure
mean-square voltage if and only if it is `LH` or `HL`. -/
theorem kljn_eq_secure_voltage_iff {k Teff dfB RL RH : ℝ}
    (hk : 0 < k) (hT : 0 < Teff) (hdf : 0 < dfB) (hRL : 0 < RL) (hLH : RL < RH)
    (s : Situation) :
    kljnSituationVoltage k Teff dfB RL RH s =
      kljnSituationVoltage k Teff dfB RL RH Situation.LH ↔ s.isSecure = true := by
  have ⟨h1, h2, h3⟩ := kljnSituationVoltage_ordering hk hT hdf hRL hLH
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · constructor
    · intro heq; linarith
    · intro h; simp [Situation.isSecure] at h
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ h2.symm⟩
  · constructor
    · intro heq; linarith
    · intro h; simp [Situation.isSecure] at h

/-- Alice uniquely determines Bob's resistor from her own choice and the KLJN mean-square wire
voltage (Section 1.3). -/
theorem kljn_alice_unique_decode {k Teff dfB RL RH : ℝ}
    (hk : 0 < k) (hT : 0 < Teff) (hdf : 0 < dfB) (hRL : 0 < RL) (hLH : RL < RH)
    (a b₁ b₂ : Choice)
    (heq : kljnSituationVoltage k Teff dfB RL RH (a, b₁) =
      kljnSituationVoltage k Teff dfB RL RH (a, b₂)) :
    b₁ = b₂ := by
  have ⟨h1, h2, h3⟩ := kljnSituationVoltage_ordering hk hT hdf hRL hLH
  cases a <;> cases b₁ <;> cases b₂ <;> first | rfl | linarith

/-- Bob uniquely determines Alice's resistor from his own choice and the KLJN mean-square wire
voltage (Section 1.3). -/
theorem kljn_bob_unique_decode {k Teff dfB RL RH : ℝ}
    (hk : 0 < k) (hT : 0 < Teff) (hdf : 0 < dfB) (hRL : 0 < RL) (hLH : RL < RH)
    (a₁ a₂ b : Choice)
    (heq : kljnSituationVoltage k Teff dfB RL RH (a₁, b) =
      kljnSituationVoltage k Teff dfB RL RH (a₂, b)) :
    a₁ = a₂ := by
  have ⟨h1, h2, h3⟩ := kljnSituationVoltage_ordering hk hT hdf hRL hLH
  cases b <;> cases a₁ <;> cases a₂ <;> first | rfl | linarith

/-- Uniform distribution over the two secure situations `{LH, HL}` (obtained by discarding `LL`
and `HH`). -/
noncomputable def secureSituationPMF : PMF Situation :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b ↦
    if b then Situation.HL else Situation.LH

/-- Characterization of `secureSituationPMF` as the pushforward of a uniform coin onto
`{LH, HL}`. -/
theorem secureSituationPMF_eq :
    secureSituationPMF =
      (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b ↦
        if b then Situation.HL else Situation.LH := by
  rfl

/-- Conditioned on a secure situation (`LH` or `HL`), the extracted shared key bit is uniformly
distributed over `Bool`. -/
theorem secureSituationPMF_map_keyBit :
    secureSituationPMF.map Situation.keyBit = Cslib.Probability.PMF.uniformOfFintype Bool := by
  rw [secureSituationPMF, PMF.map_comp]
  have hcomp :
      Situation.keyBit ∘ (fun b : Bool ↦ if b then Situation.HL else Situation.LH) = id := by
    funext b
    cases b <;> rfl
  rw [hcomp, PMF.map_id]

/-- Every secure KLJN (or cold-resistor) bit exchange produces 1 full bit of Shannon entropy. -/
theorem entropy_secureKeyBit :
    Cslib.Probability.PMF.entropy (secureSituationPMF.map Situation.keyBit) = 1 := by
  rw [secureSituationPMF_map_keyBit, Cslib.Probability.PMF.entropy_uniform]
  norm_num

/-- Eve's finite KLJN observable voltage level: `low` (`LL`), `mid` (`LH`/`HL`), or `high`
(`HH`). -/
inductive KLJNVoltageLevel : Type
  /-- Distinct low level corresponding to `LL`. -/
  | low
  /-- Shared middle level corresponding to `LH` and `HL`. -/
  | mid
  /-- Distinct high level corresponding to `HH`. -/
  | high
  deriving DecidableEq, Repr

/-- `Fintype` instance on `KLJNVoltageLevel`. -/
instance KLJNVoltageLevel.instFintype : Fintype KLJNVoltageLevel where
  elems := {.low, .mid, .high}
  complete x := by cases x <;> simp

/-- Maps each KLJN situation to its observable voltage level (matching the strict ordering in
`kljnSituationVoltage_ordering`). -/
def kljnVoltageLevel : Situation → KLJNVoltageLevel
  | (.low, .low) => .low
  | (.low, .high) => .mid
  | (.high, .low) => .mid
  | (.high, .high) => .high

/-- In secure KLJN rounds, the shared key bit and Eve's observable voltage level have zero mutual
information (Section 1.3 unconditional security). -/
theorem kljn_mutualInfo_eq_zero :
    Cslib.Probability.PMF.mutualInfo
      (secureSituationPMF.map fun s ↦ (s.keyBit, kljnVoltageLevel s)) = 0 := by
  rw [Cslib.Probability.PMF.mutualInfo_map]
  have hconst : ∀ s ∈ secureSituationPMF.support, kljnVoltageLevel s = KLJNVoltageLevel.mid := by
    intro s hs
    rw [secureSituationPMF, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨b, _, rfl⟩
    cases b <;> rfl
  have hlevel : secureSituationPMF.map kljnVoltageLevel = PMF.pure KLJNVoltageLevel.mid := by
    rw [secureSituationPMF, PMF.map_comp]
    have hfn : kljnVoltageLevel ∘ (fun b : Bool ↦ if b then Situation.HL else Situation.LH) =
        Function.const Bool KLJNVoltageLevel.mid := by
      funext b
      cases b <;> rfl
    rw [hfn, PMF.map_const]
  have hpair : Cslib.Probability.PMF.entropy
      (secureSituationPMF.map fun s ↦ (s.keyBit, kljnVoltageLevel s)) =
      Cslib.Probability.PMF.entropy (secureSituationPMF.map Situation.keyBit) := by
    refine Cslib.Probability.PMF.entropy_map_eq_of_comp secureSituationPMF
      (e := fun k : Bool ↦ (k, KLJNVoltageLevel.mid))
      (fun _ _ h ↦ (Prod.mk.inj h).1) ?_
    intro s hs
    simp [hconst s hs]
  rw [hlevel, Cslib.Probability.PMF.entropy_pure, hpair]
  ring

end Papers.arxiv_2110_01137

end
