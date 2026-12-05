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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# KLJN Circuit Model and Nonlinearity Attack Definitions (`arXiv:2108.09370`)

Core definitions for the Kirchhoff-Law-Johnson-Noise (KLJN) secure key exchange circuit,
polynomial amplifier nonlinearity, total distortion, and Eve's channel power-flow attack from
Chamon and Kish, *"Nonlinearity Attack against the Kirchhoff-Law-Johnson-Noise (KLJN) Secure Key
Exchange Protocol"* (`arXiv:2108.09370`, `paper.md`).

## Main definitions

* `Papers.arxiv_2108_09370.ResistorChoice` and `BitSituation`: Alice's and Bob's resistor
  selections (`HH`, `LL`, `LH`, `HL`, Section 1.4).
* `Papers.arxiv_2108_09370.KLJNParams`: physical parameters (`k`, `T_eff`, `Δf_B`, `R_L < R_H`)
  and derived Johnson thermal noise scale `noiseScale`.
* `Papers.arxiv_2108_09370.NonlinearityParams` and `nonlinearOutput`: third-order Taylor
  amplifier model `U*(t) = A [U(t) + B U^2(t) + C U^3(t)]` (Equation (3), Section 1.5).
* `Papers.arxiv_2108_09370.parallelResistance`, `wireCurrent`, `wireVoltage`, `wirePower`:
  Kirchhoff's-law channel quantities (Equations (2) and (5), Sections 1.4 and 2).
* `Papers.arxiv_2108_09370.noiseLaw`, `idealWireLaw`, `nonlinearWireLaw`, `sampleLaw`:
  canonical Gaussian noise and wire-observable probability measures on `ℝ × ℝ` and `Fin γ → ℝ × ℝ`.
* `Papers.arxiv_2108_09370.totalDistortion` and `rmsRelativeDistortion`: literal Equation (4)
  total distortion and dimensionless RMS relative nonlinear distortion.
* `Papers.arxiv_2108_09370.eveCorrectProb` and `eveBitError`: Eve's power-flow guessing
  probability `p` and bit error `ε = 1 - p` (Equation (6), Section 3).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

namespace Papers.arxiv_2108_09370

/-- Each communicating party in the KLJN protocol selects either the low resistor `R_L` or the
high resistor `R_H` (Section 1.4, `paper.md:35-43`). -/
inductive ResistorChoice : Type
  /-- Low-resistance choice `R_L`. -/
  | low
  /-- High-resistance choice `R_H`. -/
  | high
  deriving DecidableEq, Repr

/-- A bit situation `(a, b)` specifies Alice's resistor choice `a` and Bob's resistor choice `b`
(Section 1.4, `paper.md:56`). -/
abbrev BitSituation : Type := ResistorChoice × ResistorChoice

/-- The insecure high-high bit situation `HH` (`paper.md:56`). -/
def bitHH : BitSituation := (.high, .high)

/-- The insecure low-low bit situation `LL` (`paper.md:56`). -/
def bitLL : BitSituation := (.low, .low)

/-- The secure low-high bit situation `LH` (`paper.md:56`). -/
def bitLH : BitSituation := (.low, .high)

/-- The secure high-low bit situation `HL` (`paper.md:56`). -/
def bitHL : BitSituation := (.high, .low)

@[simp] theorem bitHH_fst : bitHH.1 = .high := by unfold bitHH; rfl
@[simp] theorem bitHH_snd : bitHH.2 = .high := by unfold bitHH; rfl
@[simp] theorem bitLL_fst : bitLL.1 = .low := by unfold bitLL; rfl
@[simp] theorem bitLL_snd : bitLL.2 = .low := by unfold bitLL; rfl
@[simp] theorem bitLH_fst : bitLH.1 = .low := by unfold bitLH; rfl
@[simp] theorem bitLH_snd : bitLH.2 = .high := by unfold bitLH; rfl
@[simp] theorem bitHL_fst : bitHL.1 = .high := by unfold bitHL; rfl
@[simp] theorem bitHL_snd : bitHL.2 = .low := by unfold bitHL; rfl

/-- Physical parameters of a KLJN key exchange loop (Section 1.4, `paper.md:35-55`): Boltzmann
constant `k > 0`, publicly-agreed effective temperature `T_eff > 0`, noise bandwidth `Δf_B > 0`,
and identical resistor pairs `0 < R_L < R_H`. -/
@[ext]
structure KLJNParams where
  /-- Boltzmann constant `k` (`paper.md:49`). -/
  boltzmann : ℝ
  /-- Publicly-agreed effective temperature `T_eff` (`paper.md:49`). -/
  tempEff : ℝ
  /-- Noise bandwidth `Δf_B` of the thermal noise generators (`paper.md:55`). -/
  bandwidth : ℝ
  /-- Low resistor value `R_L` (`paper.md:35`). -/
  resLow : ℝ
  /-- High resistor value `R_H` (`paper.md:35`). -/
  resHigh : ℝ
  /-- Positivity of the Boltzmann constant. -/
  boltzmann_pos : 0 < boltzmann
  /-- Positivity of the effective temperature. -/
  tempEff_pos : 0 < tempEff
  /-- Positivity of the noise bandwidth. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of the low resistor value. -/
  resLow_pos : 0 < resLow
  /-- Ordering `R_L < R_H` (`paper.md:35`). -/
  resLow_lt_resHigh : resLow < resHigh

namespace KLJNParams

/-- Positivity of the high resistor value `R_H`. -/
theorem resHigh_pos (p : KLJNParams) : 0 < p.resHigh :=
  p.resLow_pos.trans p.resLow_lt_resHigh

/-- The thermal-noise variance factor `κ = 4 k T_eff Δf_B` from Equation (1) (`paper.md:46`). -/
def noiseScale (p : KLJNParams) : ℝ :=
  4 * p.boltzmann * p.tempEff * p.bandwidth

/-- Explicit formula for `noiseScale`. -/
theorem noiseScale_eq (p : KLJNParams) :
    p.noiseScale = 4 * p.boltzmann * p.tempEff * p.bandwidth := by
  rfl

/-- Positivity of the thermal-noise variance factor `κ = 4 k T_eff Δf_B`. -/
theorem noiseScale_pos (p : KLJNParams) : 0 < p.noiseScale := by
  rw [noiseScale_eq]
  have hk := p.boltzmann_pos
  have hT := p.tempEff_pos
  have hf := p.bandwidth_pos
  positivity

/-- Nonnegativity of `noiseScale`. -/
theorem noiseScale_nonneg (p : KLJNParams) : 0 ≤ p.noiseScale :=
  p.noiseScale_pos.le

/-- The resistor value selected by a `ResistorChoice`. -/
def resistorOf (p : KLJNParams) : ResistorChoice → ℝ
  | .low => p.resLow
  | .high => p.resHigh

@[simp]
theorem resistorOf_low (p : KLJNParams) : p.resistorOf .low = p.resLow := by
  unfold resistorOf; rfl

@[simp]
theorem resistorOf_high (p : KLJNParams) : p.resistorOf .high = p.resHigh := by
  unfold resistorOf; rfl

/-- Every selected resistor value is strictly positive. -/
theorem resistorOf_pos (p : KLJNParams) (c : ResistorChoice) : 0 < p.resistorOf c := by
  cases c
  · simp [p.resLow_pos]
  · simp [p.resHigh_pos]

/-- The Johnson thermal noise variance `4 k T_eff R Δf_B` of a resistor `R` (`paper.md:46`). -/
def johnsonVariance (p : KLJNParams) (R : ℝ) : ℝ :=
  p.noiseScale * R

/-- Explicit formula for `johnsonVariance`. -/
theorem johnsonVariance_eq (p : KLJNParams) (R : ℝ) :
    p.johnsonVariance R = p.noiseScale * R := by
  rfl

/-- The Johnson thermal noise variance as a nonnegative real for `gaussianReal`. -/
noncomputable def johnsonVarianceNNReal (p : KLJNParams) (R : ℝ) : ℝ≥0 :=
  (p.johnsonVariance R).toNNReal

/-- Positivity of `johnsonVariance` for any positive resistance `R > 0`. -/
theorem johnsonVariance_pos (p : KLJNParams) {R : ℝ} (hR : 0 < R) :
    0 < p.johnsonVariance R :=
  mul_pos p.noiseScale_pos hR

/-- Coercion of `johnsonVarianceNNReal` to `ℝ` for positive resistance `R > 0`. -/
theorem coe_johnsonVarianceNNReal (p : KLJNParams) {R : ℝ} (hR : 0 < R) :
    (p.johnsonVarianceNNReal R : ℝ) = p.johnsonVariance R :=
  Real.coe_toNNReal _ (p.johnsonVariance_pos hR).le

/-- Nonvanishing of `johnsonVarianceNNReal` for positive resistance `R > 0`. -/
theorem johnsonVarianceNNReal_ne_zero (p : KLJNParams) {R : ℝ} (hR : 0 < R) :
    p.johnsonVarianceNNReal R ≠ 0 := by
  intro h
  have h0 : (p.johnsonVarianceNNReal R : ℝ) = 0 := by simp [h]
  rw [p.coe_johnsonVarianceNNReal hR] at h0
  exact (p.johnsonVariance_pos hR).ne' h0

/-- Replace the effective temperature `T_eff` while keeping `k`, `Δf_B`, `R_L`, `R_H` fixed
(Section 1.5 and Section 3, `paper.md:75,153`). -/
def withTemp (p : KLJNParams) (T : ℝ) (hT : 0 < T) : KLJNParams where
  boltzmann := p.boltzmann
  tempEff := T
  bandwidth := p.bandwidth
  resLow := p.resLow
  resHigh := p.resHigh
  boltzmann_pos := p.boltzmann_pos
  tempEff_pos := hT
  bandwidth_pos := p.bandwidth_pos
  resLow_pos := p.resLow_pos
  resLow_lt_resHigh := p.resLow_lt_resHigh

@[simp]
theorem withTemp_tempEff (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).tempEff = T := by
  unfold withTemp; rfl

@[simp]
theorem withTemp_resLow (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).resLow = p.resLow := by
  unfold withTemp; rfl

@[simp]
theorem withTemp_resHigh (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).resHigh = p.resHigh := by
  unfold withTemp; rfl

@[simp]
theorem withTemp_boltzmann (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).boltzmann = p.boltzmann := by
  unfold withTemp; rfl

@[simp]
theorem withTemp_bandwidth (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).bandwidth = p.bandwidth := by
  unfold withTemp; rfl

/-- `noiseScale` scales linearly in the effective temperature `T`. -/
theorem noiseScale_withTemp (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).noiseScale = 4 * p.boltzmann * T * p.bandwidth := by
  rw [noiseScale_eq, withTemp_boltzmann, withTemp_tempEff, withTemp_bandwidth]

end KLJNParams

/-- Polynomial amplifier nonlinearity parameters `(A, B, C)` in the Taylor approximation
`U*(t) = A [U(t) + B U^2(t) + C U^3(t)]` (Equation (3), `paper.md:71,79`). -/
@[ext]
structure NonlinearityParams where
  /-- Linear amplification `A`. -/
  gain : ℝ
  /-- Second-order nonlinearity coefficient `B`. -/
  quadCoeff : ℝ
  /-- Third-order nonlinearity coefficient `C`. -/
  cubicCoeff : ℝ

namespace NonlinearityParams

/-- Ideal (linear) amplifier with amplification `A` and `B = C = 0` (`paper.md:112`). -/
def ideal (A : ℝ) : NonlinearityParams :=
  ⟨A, 0, 0⟩

/-- Pure second-order nonlinearity regime `D_2` with `C = 0` (`paper.md:114`). -/
def orderTwo (A B : ℝ) : NonlinearityParams :=
  ⟨A, B, 0⟩

/-- Pure third-order nonlinearity regime `D_3` with `B = 0` (`paper.md:115`). -/
def orderThree (A C : ℝ) : NonlinearityParams :=
  ⟨A, 0, C⟩

@[simp] theorem ideal_gain (A : ℝ) : (ideal A).gain = A := by unfold ideal; rfl
@[simp] theorem ideal_quadCoeff (A : ℝ) : (ideal A).quadCoeff = 0 := by unfold ideal; rfl
@[simp] theorem ideal_cubicCoeff (A : ℝ) : (ideal A).cubicCoeff = 0 := by unfold ideal; rfl
@[simp] theorem orderTwo_gain (A B : ℝ) : (orderTwo A B).gain = A := by unfold orderTwo; rfl
@[simp] theorem orderTwo_quadCoeff (A B : ℝ) : (orderTwo A B).quadCoeff = B := by
  unfold orderTwo; rfl
@[simp] theorem orderTwo_cubicCoeff (A B : ℝ) : (orderTwo A B).cubicCoeff = 0 := by
  unfold orderTwo; rfl
@[simp] theorem orderThree_gain (A C : ℝ) : (orderThree A C).gain = A := by unfold orderThree; rfl
@[simp] theorem orderThree_quadCoeff (A C : ℝ) : (orderThree A C).quadCoeff = 0 := by
  unfold orderThree; rfl
@[simp] theorem orderThree_cubicCoeff (A C : ℝ) : (orderThree A C).cubicCoeff = C := by
  unfold orderThree; rfl

end NonlinearityParams

/-- Output voltage `U*(t) = A [U(t) + B U^2(t) + C U^3(t)]` of a nonlinear noise generator
(Equation (3), `paper.md:71,79`). -/
def nonlinearOutput (nl : NonlinearityParams) (u : ℝ) : ℝ :=
  nl.gain * (u + nl.quadCoeff * u ^ 2 + nl.cubicCoeff * u ^ 3)

/-- Explicit formula for `nonlinearOutput`. -/
theorem nonlinearOutput_eq (nl : NonlinearityParams) (u : ℝ) :
    nonlinearOutput nl u = nl.gain * (u + nl.quadCoeff * u ^ 2 + nl.cubicCoeff * u ^ 3) := by
  rfl

/-- Continuity of the polynomial transfer function `nonlinearOutput`. -/
@[fun_prop]
theorem continuous_nonlinearOutput (nl : NonlinearityParams) :
    Continuous (nonlinearOutput nl) := by
  unfold nonlinearOutput
  fun_prop

/-- Measurability of `nonlinearOutput`. -/
@[fun_prop]
theorem measurable_nonlinearOutput (nl : NonlinearityParams) :
    Measurable (nonlinearOutput nl) :=
  (continuous_nonlinearOutput nl).measurable

/-- In the linear regime `B = C = 0`, `nonlinearOutput` reduces to `u ↦ A * u`. -/
theorem nonlinearOutput_linear {nl : NonlinearityParams}
    (hB : nl.quadCoeff = 0) (hC : nl.cubicCoeff = 0) (u : ℝ) :
    nonlinearOutput nl u = nl.gain * u := by
  rw [nonlinearOutput_eq, hB, hC]
  ring

/-- Parallel resultant resistance `R_p = R_A R_B / (R_A + R_B)` (Equation (2), `paper.md:52`). -/
noncomputable def parallelResistance (R_A R_B : ℝ) : ℝ :=
  R_A * R_B / (R_A + R_B)

/-- Explicit formula for `parallelResistance`. -/
theorem parallelResistance_eq (R_A R_B : ℝ) :
    parallelResistance R_A R_B = R_A * R_B / (R_A + R_B) := by
  rfl

/-- Symmetry of parallel resistance: `R_p(R_A, R_B) = R_p(R_B, R_A)`. -/
theorem parallelResistance_comm (R_A R_B : ℝ) :
    parallelResistance R_A R_B = parallelResistance R_B R_A := by
  rw [parallelResistance_eq, parallelResistance_eq]
  ring

/-- Equal parallel resistors halve the resistance: `R_p(R, R) = R / 2` for `R ≠ 0`. -/
theorem parallelResistance_self {R : ℝ} (hR : R ≠ 0) :
    parallelResistance R R = R / 2 := by
  rw [parallelResistance_eq]
  have h2 : R + R ≠ 0 := by
    intro h
    apply hR
    linarith
  field_simp [h2]
  ring

/-- Parallel resistance of two positive resistors is positive. -/
theorem parallelResistance_pos {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) :
    0 < parallelResistance R_A R_B := by
  rw [parallelResistance_eq]
  positivity

/-- Strict monotonicity of the three parallel resistance levels for `0 < R_L < R_H`:
`R_p(R_L, R_L) < R_p(R_L, R_H)`. -/
theorem parallelResistance_LL_lt_LH {R_L R_H : ℝ} (hL : 0 < R_L) (hLH : R_L < R_H) :
    parallelResistance R_L R_L < parallelResistance R_L R_H := by
  rw [parallelResistance_eq, parallelResistance_eq]
  have hH : 0 < R_H := hL.trans hLH
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hsq : 0 < R_L ^ 2 * (R_H - R_L) := mul_pos (sq_pos_of_pos hL) (sub_pos.mpr hLH)
  linarith

/-- Strict monotonicity of the three parallel resistance levels for `0 < R_L < R_H`:
`R_p(R_L, R_H) < R_p(R_H, R_H)`. -/
theorem parallelResistance_LH_lt_HH {R_L R_H : ℝ} (hL : 0 < R_L) (hLH : R_L < R_H) :
    parallelResistance R_L R_H < parallelResistance R_H R_H := by
  rw [parallelResistance_eq, parallelResistance_eq]
  have hH : 0 < R_H := hL.trans hLH
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hsq : 0 < R_H ^ 2 * (R_H - R_L) := mul_pos (sq_pos_of_pos hH) (sub_pos.mpr hLH)
  linarith

/-- Ideal mean-square wire voltage `U_w^2 = 4 k T_eff R_p Δf_B` (Equation (1), `paper.md:46`). -/
noncomputable def idealMeanSquareVoltage (p : KLJNParams) (s : BitSituation) : ℝ :=
  p.noiseScale * parallelResistance (p.resistorOf s.1) (p.resistorOf s.2)

/-- Explicit formula for `idealMeanSquareVoltage`. -/
theorem idealMeanSquareVoltage_eq (p : KLJNParams) (s : BitSituation) :
    idealMeanSquareVoltage p s =
      p.noiseScale * parallelResistance (p.resistorOf s.1) (p.resistorOf s.2) := by
  rfl

/-- Effective (RMS) wire voltage `U_w = √(4 k T_eff R_p Δf_B)` (`paper.md:46,153`). -/
noncomputable def idealEffectiveVoltage (p : KLJNParams) (s : BitSituation) : ℝ :=
  Real.sqrt (idealMeanSquareVoltage p s)

/-- Explicit formula for `idealEffectiveVoltage`. -/
theorem idealEffectiveVoltage_eq (p : KLJNParams) (s : BitSituation) :
    idealEffectiveVoltage p s = Real.sqrt (idealMeanSquareVoltage p s) := by
  rfl

/-- Positivity of the ideal mean-square wire voltage for every bit situation. -/
theorem idealMeanSquareVoltage_pos (p : KLJNParams) (s : BitSituation) :
    0 < idealMeanSquareVoltage p s :=
  mul_pos p.noiseScale_pos
    (parallelResistance_pos (p.resistorOf_pos s.1) (p.resistorOf_pos s.2))

/-- Positivity of the effective wire voltage for every bit situation. -/
theorem idealEffectiveVoltage_pos (p : KLJNParams) (s : BitSituation) :
    0 < idealEffectiveVoltage p s :=
  Real.sqrt_pos.mpr (idealMeanSquareVoltage_pos p s)

/-- Instantaneous wire current `I_w = (u_A - u_B) / (R_A + R_B)` from Alice to Bob by Kirchhoff's
and Ohm's laws (Figure 1, `paper.md:35,89`). -/
noncomputable def wireCurrent (R_A R_B u_A u_B : ℝ) : ℝ :=
  (u_A - u_B) / (R_A + R_B)

/-- Explicit formula for `wireCurrent`. -/
theorem wireCurrent_eq (R_A R_B u_A u_B : ℝ) :
    wireCurrent R_A R_B u_A u_B = (u_A - u_B) / (R_A + R_B) := by
  rfl

/-- Instantaneous wire voltage `U_w = (R_B u_A + R_A u_B) / (R_A + R_B)` by Kirchhoff's and Ohm's
laws (Figure 1, `paper.md:35`). -/
noncomputable def wireVoltage (R_A R_B u_A u_B : ℝ) : ℝ :=
  (R_B * u_A + R_A * u_B) / (R_A + R_B)

/-- Explicit formula for `wireVoltage`. -/
theorem wireVoltage_eq (R_A R_B u_A u_B : ℝ) :
    wireVoltage R_A R_B u_A u_B = (R_B * u_A + R_A * u_B) / (R_A + R_B) := by
  rfl

/-- Instantaneous net power flow `P_w = I_w U_w` from Alice to Bob (Equation (5), `paper.md:89`). -/
noncomputable def wirePower (R_A R_B u_A u_B : ℝ) : ℝ :=
  wireCurrent R_A R_B u_A u_B * wireVoltage R_A R_B u_A u_B

/-- Product form of instantaneous power flow `P_w = I_w U_w`. -/
theorem wirePower_eq_mul (R_A R_B u_A u_B : ℝ) :
    wirePower R_A R_B u_A u_B =
      wireCurrent R_A R_B u_A u_B * wireVoltage R_A R_B u_A u_B := by
  rfl

/-- Kirchhoff's voltage law on Alice's branch: `U_w = u_A - R_A I_w`. -/
theorem wireVoltage_eq_alice_sub {R_A R_B : ℝ} (hsum : R_A + R_B ≠ 0) (u_A u_B : ℝ) :
    wireVoltage R_A R_B u_A u_B = u_A - R_A * wireCurrent R_A R_B u_A u_B := by
  rw [wireVoltage_eq, wireCurrent_eq]
  field_simp [hsum]
  ring

/-- Kirchhoff's voltage law on Bob's branch: `U_w = u_B + R_B I_w`. -/
theorem wireVoltage_eq_bob_add {R_A R_B : ℝ} (hsum : R_A + R_B ≠ 0) (u_A u_B : ℝ) :
    wireVoltage R_A R_B u_A u_B = u_B + R_B * wireCurrent R_A R_B u_A u_B := by
  rw [wireVoltage_eq, wireCurrent_eq]
  field_simp [hsum]
  ring

/-- Uniqueness of the Kirchhoff loop solution: any `(U_w, I_w)` satisfying Ohm's law on both
Alice's and Bob's branches equals `(wireVoltage, wireCurrent)`. -/
theorem kirchhoff_solution_unique {R_A R_B u_A u_B U_w I_w : ℝ} (hsum : R_A + R_B ≠ 0)
    (hA : U_w = u_A - R_A * I_w) (hB : U_w = u_B + R_B * I_w) :
    U_w = wireVoltage R_A R_B u_A u_B ∧ I_w = wireCurrent R_A R_B u_A u_B := by
  have hI : I_w = wireCurrent R_A R_B u_A u_B := by
    rw [wireCurrent_eq, eq_div_iff hsum]
    linarith
  refine ⟨?_, hI⟩
  rw [hA, hI, ← wireVoltage_eq_alice_sub hsum]

/-- Expanded algebraic form of instantaneous power flow `P_w = I_w U_w`. -/
theorem wirePower_eq (R_A R_B u_A u_B : ℝ) :
    wirePower R_A R_B u_A u_B =
      (R_B * u_A ^ 2 - R_A * u_B ^ 2 + (R_A - R_B) * (u_A * u_B)) / (R_A + R_B) ^ 2 := by
  rw [wirePower_eq_mul, wireCurrent_eq, wireVoltage_eq, div_mul_div_comm, ← sq]
  congr 1
  ring

/-- Swapping Alice and Bob preserves the wire voltage. -/
theorem wireVoltage_swap (R_A R_B u_A u_B : ℝ) :
    wireVoltage R_B R_A u_B u_A = wireVoltage R_A R_B u_A u_B := by
  rw [wireVoltage_eq, wireVoltage_eq]
  ring

/-- Swapping Alice and Bob negates the wire current directed from Alice to Bob. -/
theorem wireCurrent_swap (R_A R_B u_A u_B : ℝ) :
    wireCurrent R_B R_A u_B u_A = -wireCurrent R_A R_B u_A u_B := by
  rw [wireCurrent_eq, wireCurrent_eq]
  ring

/-- Swapping Alice and Bob negates the net power flow from Alice to Bob. -/
theorem wirePower_swap (R_A R_B u_A u_B : ℝ) :
    wirePower R_B R_A u_B u_A = -wirePower R_A R_B u_A u_B := by
  rw [wirePower_eq_mul, wirePower_eq_mul, wireCurrent_swap, wireVoltage_swap]
  ring

/-- Wire voltage when both generators have nonlinear transfer function `nl`. -/
noncomputable def nonlinearWireVoltage (nl : NonlinearityParams) (R_A R_B u_A u_B : ℝ) : ℝ :=
  wireVoltage R_A R_B (nonlinearOutput nl u_A) (nonlinearOutput nl u_B)

/-- Explicit formula for `nonlinearWireVoltage`. -/
theorem nonlinearWireVoltage_eq (nl : NonlinearityParams) (R_A R_B u_A u_B : ℝ) :
    nonlinearWireVoltage nl R_A R_B u_A u_B =
      wireVoltage R_A R_B (nonlinearOutput nl u_A) (nonlinearOutput nl u_B) := by
  rfl

/-- Wire current when both generators have nonlinear transfer function `nl`. -/
noncomputable def nonlinearWireCurrent (nl : NonlinearityParams) (R_A R_B u_A u_B : ℝ) : ℝ :=
  wireCurrent R_A R_B (nonlinearOutput nl u_A) (nonlinearOutput nl u_B)

/-- Explicit formula for `nonlinearWireCurrent`. -/
theorem nonlinearWireCurrent_eq (nl : NonlinearityParams) (R_A R_B u_A u_B : ℝ) :
    nonlinearWireCurrent nl R_A R_B u_A u_B =
      wireCurrent R_A R_B (nonlinearOutput nl u_A) (nonlinearOutput nl u_B) := by
  rfl

/-- Instantaneous channel power flow from Alice to Bob under nonlinear generators `nl`
(Equations (3) and (5), `paper.md:71,89`). -/
noncomputable def nonlinearWirePower (nl : NonlinearityParams) (R_A R_B u_A u_B : ℝ) : ℝ :=
  wirePower R_A R_B (nonlinearOutput nl u_A) (nonlinearOutput nl u_B)

/-- Explicit formula for `nonlinearWirePower`. -/
theorem nonlinearWirePower_eq (nl : NonlinearityParams) (R_A R_B u_A u_B : ℝ) :
    nonlinearWirePower nl R_A R_B u_A u_B =
      wirePower R_A R_B (nonlinearOutput nl u_A) (nonlinearOutput nl u_B) := by
  rfl

/-- Continuity of `(u_A, u_B) ↦ nonlinearWirePower nl R_A R_B u_A u_B`. -/
@[fun_prop]
theorem continuous_nonlinearWirePower (nl : NonlinearityParams) (R_A R_B : ℝ) :
    Continuous (fun x : ℝ × ℝ ↦ nonlinearWirePower nl R_A R_B x.1 x.2) := by
  unfold nonlinearWirePower wirePower wireCurrent wireVoltage
  fun_prop

/-- Measurability of `(u_A, u_B) ↦ nonlinearWirePower nl R_A R_B u_A u_B`. -/
@[fun_prop]
theorem measurable_nonlinearWirePower (nl : NonlinearityParams) (R_A R_B : ℝ) :
    Measurable (fun x : ℝ × ℝ ↦ nonlinearWirePower nl R_A R_B x.1 x.2) :=
  (continuous_nonlinearWirePower nl R_A R_B).measurable

/-- Swapping Alice and Bob negates the nonlinear instantaneous power flow. -/
theorem nonlinearWirePower_swap (nl : NonlinearityParams) (R_A R_B u_A u_B : ℝ) :
    nonlinearWirePower nl R_B R_A u_B u_A = -nonlinearWirePower nl R_A R_B u_A u_B :=
  wirePower_swap R_A R_B (nonlinearOutput nl u_A) (nonlinearOutput nl u_B)

/-- The algebraic power-flow sign factor `4 B^2 + 6 C + 15 C^2 κ (R_A + R_B)` governing the sign
and magnitude of `𝔼[P_w]` under third-order polynomial nonlinearity. -/
def powerFlowFactor (p : KLJNParams) (nl : NonlinearityParams) (R_A R_B : ℝ) : ℝ :=
  4 * nl.quadCoeff ^ 2 + 6 * nl.cubicCoeff +
    15 * nl.cubicCoeff ^ 2 * p.noiseScale * (R_A + R_B)

/-- Explicit formula for `powerFlowFactor`. -/
theorem powerFlowFactor_eq (p : KLJNParams) (nl : NonlinearityParams) (R_A R_B : ℝ) :
    powerFlowFactor p nl R_A R_B =
      4 * nl.quadCoeff ^ 2 + 6 * nl.cubicCoeff +
        15 * nl.cubicCoeff ^ 2 * p.noiseScale * (R_A + R_B) := by
  rfl

/-- Symmetry of `powerFlowFactor` in the resistor pair `(R_A, R_B)`. -/
theorem powerFlowFactor_comm (p : KLJNParams) (nl : NonlinearityParams) (R_A R_B : ℝ) :
    powerFlowFactor p nl R_A R_B = powerFlowFactor p nl R_B R_A := by
  rw [powerFlowFactor_eq, powerFlowFactor_eq]
  ring

/-- Canonical joint probability measure on `ℝ × ℝ` of Alice's and Bob's independent centered
Gaussian thermal noise voltages `(U_A, U_B)` with variances `4 k T_eff R_A Δf_B` and
`4 k T_eff R_B Δf_B`. -/
noncomputable def noiseLaw (p : KLJNParams) (R_A R_B : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (p.johnsonVarianceNNReal R_A)).prod
    (gaussianReal 0 (p.johnsonVarianceNNReal R_B))

/-- Product-measure formula for `noiseLaw`. -/
theorem noiseLaw_eq (p : KLJNParams) (R_A R_B : ℝ) :
    noiseLaw p R_A R_B =
      (gaussianReal 0 (p.johnsonVarianceNNReal R_A)).prod
        (gaussianReal 0 (p.johnsonVarianceNNReal R_B)) := by
  rfl

instance instIsProbabilityMeasureNoiseLaw (p : KLJNParams) (R_A R_B : ℝ) :
    IsProbabilityMeasure (noiseLaw p R_A R_B) := by
  rw [noiseLaw_eq]
  infer_instance

/-- Continuous linear map `(u_A, u_B) ↦ (U_w, I_w)` for the ideal linear KLJN circuit. -/
noncomputable def wireObservableCLM (R_A R_B : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let c : ℝ := (R_A + R_B)⁻¹
  ((c * R_B) • ContinuousLinearMap.fst ℝ ℝ ℝ + (c * R_A) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Action of `wireObservableCLM` on `(u_A, u_B)`. -/
theorem wireObservableCLM_apply (R_A R_B : ℝ) (x : ℝ × ℝ) :
    wireObservableCLM R_A R_B x = (wireVoltage R_A R_B x.1 x.2, wireCurrent R_A R_B x.1 x.2) := by
  unfold wireObservableCLM wireVoltage wireCurrent
  ext <;> simp <;> ring

/-- Pushforward probability law of the ideal channel observables `(U_w, I_w)` on `ℝ × ℝ`. -/
noncomputable def idealWireLaw (p : KLJNParams) (R_A R_B : ℝ) : Measure (ℝ × ℝ) :=
  (noiseLaw p R_A R_B).map (wireObservableCLM R_A R_B)

/-- Pushforward formula for `idealWireLaw`. -/
theorem idealWireLaw_eq (p : KLJNParams) (R_A R_B : ℝ) :
    idealWireLaw p R_A R_B = (noiseLaw p R_A R_B).map (wireObservableCLM R_A R_B) := by
  rfl

/-- Channel observable map `(u_A, u_B) ↦ (U_w, I_w)` under amplifier nonlinearity `nl`. -/
noncomputable def nonlinearWireMap (nl : NonlinearityParams) (R_A R_B : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (nonlinearWireVoltage nl R_A R_B x.1 x.2, nonlinearWireCurrent nl R_A R_B x.1 x.2)

/-- Explicit formula for `nonlinearWireMap`. -/
theorem nonlinearWireMap_eq (nl : NonlinearityParams) (R_A R_B : ℝ) (x : ℝ × ℝ) :
    nonlinearWireMap nl R_A R_B x =
      (nonlinearWireVoltage nl R_A R_B x.1 x.2, nonlinearWireCurrent nl R_A R_B x.1 x.2) := by
  rfl

/-- Continuity of `nonlinearWireMap`. -/
@[fun_prop]
theorem continuous_nonlinearWireMap (nl : NonlinearityParams) (R_A R_B : ℝ) :
    Continuous (nonlinearWireMap nl R_A R_B) := by
  unfold nonlinearWireMap nonlinearWireVoltage nonlinearWireCurrent wireVoltage wireCurrent
  fun_prop

/-- Measurability of `nonlinearWireMap`. -/
@[fun_prop]
theorem measurable_nonlinearWireMap (nl : NonlinearityParams) (R_A R_B : ℝ) :
    Measurable (nonlinearWireMap nl R_A R_B) :=
  (continuous_nonlinearWireMap nl R_A R_B).measurable

/-- Pushforward probability law of `(U_w, I_w)` under nonlinear amplifiers `nl`. -/
noncomputable def nonlinearWireLaw (p : KLJNParams) (nl : NonlinearityParams)
    (R_A R_B : ℝ) : Measure (ℝ × ℝ) :=
  (noiseLaw p R_A R_B).map (nonlinearWireMap nl R_A R_B)

/-- Pushforward formula for `nonlinearWireLaw`. -/
theorem nonlinearWireLaw_eq (p : KLJNParams) (nl : NonlinearityParams) (R_A R_B : ℝ) :
    nonlinearWireLaw p nl R_A R_B = (noiseLaw p R_A R_B).map (nonlinearWireMap nl R_A R_B) := by
  rfl

/-- Product probability measure on `Fin γ → ℝ × ℝ` of `γ` independent identically distributed
noise realizations `(U_{A,i}, U_{B,i})` (Section 3, `paper.md:106-130`). -/
noncomputable def sampleLaw (p : KLJNParams) (R_A R_B : ℝ) (γ : ℕ) :
    Measure (Fin γ → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin γ ↦ noiseLaw p R_A R_B)

/-- Product-measure formula for `sampleLaw`. -/
theorem sampleLaw_eq (p : KLJNParams) (R_A R_B : ℝ) (γ : ℕ) :
    sampleLaw p R_A R_B γ = Measure.pi (fun _ : Fin γ ↦ noiseLaw p R_A R_B) := by
  rfl

instance instIsProbabilityMeasureSampleLaw (p : KLJNParams) (R_A R_B : ℝ) (γ : ℕ) :
    IsProbabilityMeasure (sampleLaw p R_A R_B γ) := by
  rw [sampleLaw_eq]
  infer_instance

/-- Time-averaged channel power `⟨P_w⟩_γ = (1/γ) ∑_{i < γ} P_{w,i}` measured by Eve over `γ`
samples (Section 3, `paper.md:106,130`). -/
noncomputable def sampleAvgPower (nl : NonlinearityParams) (R_A R_B : ℝ) {γ : ℕ}
    (ω : Fin γ → ℝ × ℝ) : ℝ :=
  (∑ i : Fin γ, nonlinearWirePower nl R_A R_B (ω i).1 (ω i).2) / (γ : ℝ)

/-- Explicit formula for `sampleAvgPower`. -/
theorem sampleAvgPower_eq (nl : NonlinearityParams) (R_A R_B : ℝ) {γ : ℕ}
    (ω : Fin γ → ℝ × ℝ) :
    sampleAvgPower nl R_A R_B ω =
      (∑ i : Fin γ, nonlinearWirePower nl R_A R_B (ω i).1 (ω i).2) / (γ : ℝ) := by
  rfl

/-- Measurability of `sampleAvgPower`. -/
@[fun_prop]
theorem measurable_sampleAvgPower (nl : NonlinearityParams) (R_A R_B : ℝ) (γ : ℕ) :
    Measurable (sampleAvgPower nl R_A R_B (γ := γ)) := by
  unfold sampleAvgPower
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (measurable_nonlinearWirePower nl R_A R_B).comp (measurable_pi_apply i)

/-- Eve's conditional probability of correctly guessing `HL` via the rule `⟨P_w⟩_γ > 0`
(Section 2, `paper.md:94`; Section 3, `paper.md:107`). -/
noncomputable def eveCorrectProbHL (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) : ℝ :=
  (sampleLaw p p.resHigh p.resLow γ).real
    {ω | 0 < sampleAvgPower nl p.resHigh p.resLow ω}

/-- Explicit formula for `eveCorrectProbHL`. -/
theorem eveCorrectProbHL_eq (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    eveCorrectProbHL p nl γ =
      (sampleLaw p p.resHigh p.resLow γ).real
        {ω | 0 < sampleAvgPower nl p.resHigh p.resLow ω} := by
  rfl

/-- Eve's conditional probability of correctly guessing `LH` via the rule `⟨P_w⟩_γ < 0`
(Section 2, `paper.md:95`; Section 3, `paper.md:108`). -/
noncomputable def eveCorrectProbLH (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) : ℝ :=
  (sampleLaw p p.resLow p.resHigh γ).real
    {ω | sampleAvgPower nl p.resLow p.resHigh ω < 0}

/-- Explicit formula for `eveCorrectProbLH`. -/
theorem eveCorrectProbLH_eq (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    eveCorrectProbLH p nl γ =
      (sampleLaw p p.resLow p.resHigh γ).real
        {ω | sampleAvgPower nl p.resLow p.resHigh ω < 0} := by
  rfl

/-- Eve's overall probability `p` of correctly guessing the secure bit (`HL` vs `LH` with equal
prior probabilities, Section 3, `paper.md:130`). -/
noncomputable def eveCorrectProb (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) : ℝ :=
  (eveCorrectProbHL p nl γ + eveCorrectProbLH p nl γ) / 2

/-- Explicit formula for `eveCorrectProb`. -/
theorem eveCorrectProb_eq (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    eveCorrectProb p nl γ = (eveCorrectProbHL p nl γ + eveCorrectProbLH p nl γ) / 2 := by
  rfl

/-- Eve's bit error probability `ε = 1 - p` (Equation (6), `paper.md:158`). -/
noncomputable def eveBitError (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) : ℝ :=
  1 - eveCorrectProb p nl γ

/-- Explicit formula for `eveBitError` (Equation (6), `paper.md:158`). -/
theorem eveBitError_eq (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    eveBitError p nl γ = 1 - eveCorrectProb p nl γ := by
  rfl

/-- Literal Equation (4) total distortion
`TD = √(⟨[B U^2]^2⟩ + ⟨[C U^3]^2⟩) / ⟨U^2⟩` (`paper.md:82`). -/
noncomputable def totalDistortion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (nl : NonlinearityParams) (U : Ω → ℝ) : ℝ :=
  Real.sqrt ((∫ ω, (nl.quadCoeff * U ω ^ 2) ^ 2 ∂μ) +
      (∫ ω, (nl.cubicCoeff * U ω ^ 3) ^ 2 ∂μ)) / (∫ ω, U ω ^ 2 ∂μ)

/-- Explicit formula for `totalDistortion`. -/
theorem totalDistortion_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (nl : NonlinearityParams) (U : Ω → ℝ) :
    totalDistortion μ nl U =
      Real.sqrt ((∫ ω, (nl.quadCoeff * U ω ^ 2) ^ 2 ∂μ) +
          (∫ ω, (nl.cubicCoeff * U ω ^ 3) ^ 2 ∂μ)) / (∫ ω, U ω ^ 2 ∂μ) := by
  rfl

/-- Dimensionless RMS relative nonlinear distortion
`TD_RMS = √(⟨[B U^2]^2⟩ + ⟨[C U^3]^2⟩) / √⟨U^2⟩`, measuring the ratio of RMS nonlinear
components to RMS linear input voltage (Section 1.5, `paper.md:75`). -/
noncomputable def rmsRelativeDistortion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (nl : NonlinearityParams) (U : Ω → ℝ) : ℝ :=
  Real.sqrt ((∫ ω, (nl.quadCoeff * U ω ^ 2) ^ 2 ∂μ) +
      (∫ ω, (nl.cubicCoeff * U ω ^ 3) ^ 2 ∂μ)) / Real.sqrt (∫ ω, U ω ^ 2 ∂μ)

/-- Explicit formula for `rmsRelativeDistortion`. -/
theorem rmsRelativeDistortion_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (nl : NonlinearityParams) (U : Ω → ℝ) :
    rmsRelativeDistortion μ nl U =
      Real.sqrt ((∫ ω, (nl.quadCoeff * U ω ^ 2) ^ 2 ∂μ) +
          (∫ ω, (nl.cubicCoeff * U ω ^ 3) ^ 2 ∂μ)) / Real.sqrt (∫ ω, U ω ^ 2 ∂μ) := by
  rfl

/-- Physical benchmark parameters from Section 3 (`paper.md:49,119`):
`k = 1.38 × 10^(-23)`, `T_eff = 10^18`, `Δf_B = 500`, `R_L = 10^4`, `R_H = 10^5`. -/
noncomputable def paperParams : KLJNParams where
  boltzmann := (138 : ℝ) / 10 ^ 25
  tempEff := (10 : ℝ) ^ 18
  bandwidth := 500
  resLow := 10000
  resHigh := 100000
  boltzmann_pos := by positivity
  tempEff_pos := by positivity
  bandwidth_pos := by positivity
  resLow_pos := by positivity
  resLow_lt_resHigh := by norm_num

/-- Noise scale `κ = 4 k T_eff Δf_B = 69 / 2500 = 0.0276` for the Section 3 benchmark
parameters (`paper.md:49,119`). -/
theorem paperParams_noiseScale : paperParams.noiseScale = 69 / 2500 := by
  unfold paperParams KLJNParams.noiseScale
  norm_num

/-- Benchmark low resistor `R_L = 10^4` (`paper.md:119`). -/
theorem paperParams_resLow : paperParams.resLow = 10000 := by
  unfold paperParams; rfl

/-- Benchmark high resistor `R_H = 10^5` (`paper.md:119`). -/
theorem paperParams_resHigh : paperParams.resHigh = 100000 := by
  unfold paperParams; rfl

/-- Benchmark second-order nonlinearity `D_2` from Figure 3 (`paper.md:119`):
`A = 1`, `B = 6 × 10^(-3)`, `C = 0`. -/
noncomputable def paperD2 : NonlinearityParams :=
  NonlinearityParams.orderTwo 1 ((6 : ℝ) / 1000)

/-- Benchmark third-order nonlinearity `D_3` from Figure 3 (`paper.md:119`):
`A = 1`, `B = 0`, `C = 5 × 10^(-5)`. -/
noncomputable def paperD3 : NonlinearityParams :=
  NonlinearityParams.orderThree 1 ((5 : ℝ) / 100000)

/-- Benchmark combined second- and third-order nonlinearity `D_{2,3}` from Figure 3
(`paper.md:119`): `A = 1`, `B = 10^(-6)`, `C = 5 × 10^(-5)`. -/
noncomputable def paperD23 : NonlinearityParams :=
  ⟨1, (1 : ℝ) / 1000000, (5 : ℝ) / 100000⟩

@[simp] theorem paperD2_gain : paperD2.gain = 1 := by unfold paperD2; simp
@[simp] theorem paperD2_quadCoeff : paperD2.quadCoeff = 6 / 1000 := by unfold paperD2; simp
@[simp] theorem paperD2_cubicCoeff : paperD2.cubicCoeff = 0 := by unfold paperD2; simp

@[simp] theorem paperD3_gain : paperD3.gain = 1 := by unfold paperD3; simp
@[simp] theorem paperD3_quadCoeff : paperD3.quadCoeff = 0 := by unfold paperD3; simp
@[simp] theorem paperD3_cubicCoeff : paperD3.cubicCoeff = 5 / 100000 := by unfold paperD3; simp

@[simp] theorem paperD23_gain : paperD23.gain = 1 := by unfold paperD23; rfl
@[simp] theorem paperD23_quadCoeff : paperD23.quadCoeff = 1 / 1000000 := by unfold paperD23; rfl
@[simp] theorem paperD23_cubicCoeff : paperD23.cubicCoeff = 5 / 100000 := by unfold paperD23; rfl

end Papers.arxiv_2108_09370

end
