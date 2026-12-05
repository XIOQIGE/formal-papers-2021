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

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Circuit Algebra for KLJN RNG Attacks (`arXiv:2112.09052`)

Core mathematical definitions and algebraic identities for the Kirchhoff-Law-Johnson-Noise (KLJN)
secure key exchange protocol and the bilateral/unilateral compromised-RNG attacks of Chamon,
Ferdous, and Kish (`main.tex`, `arXiv:2112.09052`), proved under
standard Lean axioms.

## Main definitions

- `Papers.arxiv_2112_09052.symmetricCipher`: deterministic symmetric-key cipher recalling
  `Cslib.Crypto.Cipher.ofPure` (Eqs. `\ref{ciphertext}` and `\ref{plaintext}`).
- `Papers.arxiv_2112_09052.oneTimePad` and `Papers.arxiv_2112_09052.oneTimePadCipher`:
  One-Time Pad recalling `Cslib.Crypto.Protocols.PerfectSecrecy.otp` and
  `Cslib.Crypto.Cipher.otpCipher` (Section 1.1).
- `Papers.arxiv_2112_09052.ResistorChoice`, `Papers.arxiv_2112_09052.Party`,
  `Papers.arxiv_2112_09052.KLJNState`, `Papers.arxiv_2112_09052.NoiseChannel`:
  finite combinatorial carriers for the four resistor configurations (`HH`, `LL`, `HL`, `LH`) and
  four thermal noise sources.
- `Papers.arxiv_2112_09052.KLJNCircuit`: physical KLJN circuit parameters (`R_L < R_H`,
  Boltzmann constant `k`, effective temperature `T_eff`, bandwidth `Δf_B`), together with
  `demoCircuit` for the Section 3.1 numerical values.
- `Papers.arxiv_2112_09052.wireCurrent`, `Papers.arxiv_2112_09052.wireVoltage`,
  `Papers.arxiv_2112_09052.parallelResistance`, `Papers.arxiv_2112_09052.wireMeanSquareVoltage`,
  `Papers.arxiv_2112_09052.wirePower`, `Papers.arxiv_2112_09052.powerDirection`,
  `Papers.arxiv_2112_09052.eveHypAliceVoltage`, `Papers.arxiv_2112_09052.eveRecoverParallelRes`,
  `Papers.arxiv_2112_09052.eveRecoverBobRes`: circuit equations (Eqs. `\ref{Uw}`, `\ref{Iw}`,
  `\ref{meansquare}`, `\ref{Rp}`, `\ref{Pw}`, `\ref{UA}`, `\ref{Nyquist}`).
- `Papers.arxiv_2112_09052.IsJohnsonNoisePair`,
  `Papers.arxiv_2112_09052.IsKLJNNoiseSnapshot`,
  `Papers.arxiv_2112_09052.IsKLJNNoiseProcess`: Gaussian Johnson-noise probability models.

## Main results

- `Papers.arxiv_2112_09052.wireVoltage_eq_weighted_avg` and
  `Papers.arxiv_2112_09052.wireVoltage_add_current_mul_resA`: Kirchhoff loop identities.
- `Papers.arxiv_2112_09052.wireMeanSquareVoltage_three_levels`: strict separation of the three
  mean-square voltage levels (`LL < LH = HL < HH`, Fig. `\ref{threelevels}`).
- `Papers.arxiv_2112_09052.alice_recovers_bob_from_wireMeanSquareVoltage` and
  `Papers.arxiv_2112_09052.bob_recovers_alice_from_wireMeanSquareVoltage`: unique bit decoding
  for Alice and Bob from the wire mean-square voltage.
- `Papers.arxiv_2112_09052.demoCircuit_nyquistTimeStep`: `τ = 10⁻³ s` for `Δf_B = 500 Hz`
  (Eq. `\ref{Nyquist}`).
-/

public section

namespace Papers.arxiv_2112_09052

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Section 1.1: Symmetric-Key Cryptography and One-Time Pad -/

/-- A deterministic symmetric-key cipher `(enc, dec)` corresponding to `C = C(P, K)` and
`P = C⁻¹[C(P, K), K]` (`main.tex:62-70`, Eqs. `\ref{ciphertext}` and `\ref{plaintext}`),
realized directly as `Cslib.Crypto.Cipher.ofPure`. -/
abbrev symmetricCipher {K P C : Type} (enc : K → P → C) (dec : K → C → P) :
    Cslib.Crypto.Cipher K P C :=
  Cslib.Crypto.Cipher.ofPure enc dec

/-- Correctness of a deterministic symmetric-key cipher follows from the inversion law
`P = C⁻¹[C(P, K), K]` (`main.tex:69`, Eq. `\ref{plaintext}`), recalling
`Cslib.Crypto.Cipher.ofPure_correct`. -/
theorem symmetricCipher_correct {K P C : Type} (enc : K → P → C) (dec : K → C → P)
    (h : ∀ k p, dec k (enc k p) = p) : (symmetricCipher enc dec).Correct :=
  Cslib.Crypto.Cipher.ofPure_correct enc dec h

/-- The `l`-bit One-Time Pad encryption scheme (`main.tex:72`), recalling
`Cslib.Crypto.Protocols.PerfectSecrecy.otp`. -/
noncomputable abbrev oneTimePad (l : ℕ) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp l

/-- Perfect secrecy of the `l`-bit One-Time Pad (`main.tex:72`), recalling
`Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`. -/
theorem oneTimePad_perfectlySecret (l : ℕ) : (oneTimePad l).PerfectlySecret :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret l

/-- The `l`-bit One-Time Pad as a `Cslib.Crypto.Cipher` (`main.tex:72`), recalling
`Cslib.Crypto.Cipher.otpCipher`. -/
abbrev oneTimePadCipher (l : ℕ) : Cslib.Crypto.Cipher (BitVec l) (BitVec l) (BitVec l) :=
  Cslib.Crypto.Cipher.otpCipher l

/-- Correctness of the `l`-bit One-Time Pad cipher (`main.tex:72`), recalling
`Cslib.Crypto.Cipher.otpCipher_correct`. -/
theorem oneTimePadCipher_correct (l : ℕ) : (oneTimePadCipher l).Correct :=
  Cslib.Crypto.Cipher.otpCipher_correct l

/-- Zero one-time distinguishing advantage of the `l`-bit One-Time Pad (`main.tex:72`), recalling
`Cslib.Crypto.Cipher.advantage_oneTimeExperiment_otpCipher`. -/
theorem oneTimePadCipher_advantage_eq_zero {σ : Type} (l : ℕ)
    (valid : BitVec l → BitVec l → Bool)
    (A : Cslib.Crypto.TwoStage Unit (Cslib.Crypto.MessagePair (BitVec l)) (BitVec l) Bool σ) :
    Cslib.Crypto.Experiment.advantage
      ((oneTimePadCipher l).oneTimeExperiment (Cslib.ProbComp.uniform (BitVec l)) valid A false)
      ((oneTimePadCipher l).oneTimeExperiment (Cslib.ProbComp.uniform (BitVec l)) valid A true) =
      0 :=
  Cslib.Crypto.Cipher.advantage_oneTimeExperiment_otpCipher l valid A

/-! ### Section 1.2: KLJN Parties, Resistor Choices, States, and Circuit Parameters -/

/-- Communicating party in the KLJN wire protocol: Alice or Bob (`main.tex:81`). -/
inductive Party : Type
  | alice
  | bob
  deriving DecidableEq, Repr

instance instFintypeParty : Fintype Party where
  elems := {.alice, .bob}
  complete x := by cases x <;> simp

/-- Binary resistor selection available to each party: low (`R_L`) or high (`R_H`)
(`main.tex:81-83`). -/
inductive ResistorChoice : Type
  | low
  | high
  deriving DecidableEq, Repr

instance instFintypeResistorChoice : Fintype ResistorChoice where
  elems := {.low, .high}
  complete x := by cases x <;> simp

/-- The opposite resistor choice (`low ↔ high`). -/
def ResistorChoice.other : ResistorChoice → ResistorChoice
  | .low => .high
  | .high => .low

@[simp]
theorem ResistorChoice.other_low : ResistorChoice.low.other = .high := by rfl

@[simp]
theorem ResistorChoice.other_high : ResistorChoice.high.other = .low := by rfl

@[simp]
theorem ResistorChoice.other_other (r : ResistorChoice) : r.other.other = r := by
  cases r <;> rfl

theorem ResistorChoice.other_ne (r : ResistorChoice) : r.other ≠ r := by
  cases r <;> decide

/-- A joint resistance configuration `(R_A, R_B)` formed by Alice and Bob during a bit exchange
period (`main.tex:109`). -/
abbrev KLJNState : Type := ResistorChoice × ResistorChoice

/-- Identifier of one of the four independent thermal noise generators
`U_{L,A}, U_{H,A}, U_{L,B}, U_{H,B}` (`main.tex:81-83`). -/
abbrev NoiseChannel : Type := Party × ResistorChoice

/-- The `HH` resistance configuration (`R_A = R_H`, `R_B = R_H`). -/
abbrev stateHH : KLJNState := (.high, .high)

/-- The `LL` resistance configuration (`R_A = R_L`, `R_B = R_L`). -/
abbrev stateLL : KLJNState := (.low, .low)

/-- The `HL` secure resistance configuration (`R_A = R_H`, `R_B = R_L`). -/
abbrev stateHL : KLJNState := (.high, .low)

/-- The `LH` secure resistance configuration (`R_A = R_L`, `R_B = R_H`). -/
abbrev stateLH : KLJNState := (.low, .high)

/-- Whether a KLJN resistance configuration represents a secure bit exchange (`HL` or `LH`)
rather than a discarded insecure state (`HH` or `LL`) (`main.tex:112-114`). -/
def isSecureState (s : KLJNState) : Bool := decide (s.1 ≠ s.2)

@[simp]
theorem isSecureState_HH : isSecureState stateHH = false := by rfl

@[simp]
theorem isSecureState_LL : isSecureState stateLL = false := by rfl

@[simp]
theorem isSecureState_HL : isSecureState stateHL = true := by rfl

@[simp]
theorem isSecureState_LH : isSecureState stateLH = true := by rfl

theorem isSecureState_eq_true_iff (s : KLJNState) :
    isSecureState s = true ↔ s = stateHL ∨ s = stateLH := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> simp [isSecureState]

/-- The exchanged key bit for secure states (`some true` for `HL`, `some false` for `LH`) and
`none` for discarded insecure states (`HH`, `LL`) (`main.tex:114`). -/
def secureBit : KLJNState → Option Bool
  | (.high, .low) => some true
  | (.low, .high) => some false
  | (.high, .high) => none
  | (.low, .low) => none

@[simp]
theorem secureBit_HH : secureBit stateHH = none := by rfl

@[simp]
theorem secureBit_LL : secureBit stateLL = none := by rfl

@[simp]
theorem secureBit_HL : secureBit stateHL = some true := by rfl

@[simp]
theorem secureBit_LH : secureBit stateLH = some false := by rfl

/-- Physical parameters of an ideal KLJN key exchange circuit (`main.tex:81-107`):
distinct positive resistors `R_L < R_H`, Boltzmann constant `k > 0`, effective noise temperature
`T_eff > 0`, and cable bandwidth `Δf_B > 0`. -/
@[ext]
structure KLJNCircuit : Type where
  /-- Low resistor value `R_L` (in Ω). -/
  resLow : ℝ
  /-- High resistor value `R_H` (in Ω). -/
  resHigh : ℝ
  /-- Boltzmann constant `k` (in J/K). -/
  boltzmann : ℝ
  /-- Publicly agreed effective noise temperature `T_eff` (in K). -/
  tempEff : ℝ
  /-- Bandwidth `Δf_B` of the cable (in Hz). -/
  bandwidth : ℝ
  /-- Positivity of `R_L`. -/
  resLow_pos : 0 < resLow
  /-- Ordering `R_L < R_H` (`main.tex:81`). -/
  resLow_lt_resHigh : resLow < resHigh
  /-- Positivity of the Boltzmann constant `k`. -/
  boltzmann_pos : 0 < boltzmann
  /-- Positivity of the effective temperature `T_eff`. -/
  tempEff_pos : 0 < tempEff
  /-- Positivity of the cable bandwidth `Δf_B`. -/
  bandwidth_pos : 0 < bandwidth

namespace KLJNCircuit

/-- Positivity of the high resistor `R_H`. -/
theorem resHigh_pos (c : KLJNCircuit) : 0 < c.resHigh :=
  lt_trans c.resLow_pos c.resLow_lt_resHigh

/-- Physical resistance value `R_L` or `R_H` associated with a binary resistor choice. -/
def res (c : KLJNCircuit) : ResistorChoice → ℝ
  | .low => c.resLow
  | .high => c.resHigh

@[simp]
theorem res_low (c : KLJNCircuit) : c.res .low = c.resLow := by rfl

@[simp]
theorem res_high (c : KLJNCircuit) : c.res .high = c.resHigh := by rfl

theorem res_pos (c : KLJNCircuit) (r : ResistorChoice) : 0 < c.res r := by
  cases r
  · exact c.resLow_pos
  · exact c.resHigh_pos

theorem res_ne_zero (c : KLJNCircuit) (r : ResistorChoice) : c.res r ≠ 0 :=
  ne_of_gt (c.res_pos r)

theorem res_add_pos (c : KLJNCircuit) (r₁ r₂ : ResistorChoice) : 0 < c.res r₁ + c.res r₂ :=
  add_pos (c.res_pos r₁) (c.res_pos r₂)

theorem res_injective (c : KLJNCircuit) : Function.Injective c.res := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂
  · rfl
  · exact absurd h (ne_of_lt c.resLow_lt_resHigh)
  · exact absurd h (ne_of_gt c.resLow_lt_resHigh)
  · rfl

/-- The common Johnson–Nyquist prefactor `4 k T_eff Δf_B` appearing in Eq. `\ref{meansquare}`
(`main.tex:98`). -/
def johnsonFactor (c : KLJNCircuit) : ℝ :=
  4 * c.boltzmann * c.tempEff * c.bandwidth

theorem johnsonFactor_eq (c : KLJNCircuit) :
    c.johnsonFactor = 4 * c.boltzmann * c.tempEff * c.bandwidth := by rfl

theorem johnsonFactor_pos (c : KLJNCircuit) : 0 < c.johnsonFactor := by
  unfold johnsonFactor
  have hk := c.boltzmann_pos
  have hT := c.tempEff_pos
  have hf := c.bandwidth_pos
  positivity

theorem johnsonFactor_ne_zero (c : KLJNCircuit) : c.johnsonFactor ≠ 0 :=
  ne_of_gt c.johnsonFactor_pos

/-- Johnson thermal noise mean-square voltage `4 k T_eff R Δf_B` for a resistance `R`
(`main.tex:98`, Eq. `\ref{meansquare}`). -/
def johnsonVariance (c : KLJNCircuit) (r : ℝ) : ℝ :=
  c.johnsonFactor * r

theorem johnsonVariance_eq (c : KLJNCircuit) (r : ℝ) :
    c.johnsonVariance r = 4 * c.boltzmann * c.tempEff * r * c.bandwidth := by
  unfold johnsonVariance johnsonFactor
  ring

theorem johnsonVariance_pos (c : KLJNCircuit) {r : ℝ} (hr : 0 < r) :
    0 < c.johnsonVariance r :=
  mul_pos c.johnsonFactor_pos hr

/-- Nonnegative Johnson noise variance `4 k T_eff R Δf_B : ℝ≥0` of resistor choice `r`, used as
the variance parameter of `ProbabilityTheory.gaussianReal`. -/
def johnsonVar (c : KLJNCircuit) (r : ResistorChoice) : ℝ≥0 :=
  ⟨c.johnsonVariance (c.res r), le_of_lt (c.johnsonVariance_pos (c.res_pos r))⟩

@[simp]
theorem coe_johnsonVar (c : KLJNCircuit) (r : ResistorChoice) :
    (c.johnsonVar r : ℝ) = c.johnsonVariance (c.res r) := by rfl

theorem johnsonVar_ne_zero (c : KLJNCircuit) (r : ResistorChoice) : c.johnsonVar r ≠ 0 := by
  intro h
  have h0 : (c.johnsonVar r : ℝ) = 0 := by rw [h]; rfl
  exact ne_of_gt (c.johnsonVariance_pos (c.res_pos r)) h0

theorem johnsonVar_pos (c : KLJNCircuit) (r : ResistorChoice) : 0 < c.johnsonVar r :=
  pos_iff_ne_zero.mpr (c.johnsonVar_ne_zero r)

/-- Nyquist sampling time step `τ = 1 / (2 Δf_B)` (`main.tex:193`, Eq. `\ref{Nyquist}`). -/
noncomputable def nyquistTimeStep (c : KLJNCircuit) : ℝ :=
  1 / (2 * c.bandwidth)

theorem nyquistTimeStep_eq (c : KLJNCircuit) :
    c.nyquistTimeStep = 1 / (2 * c.bandwidth) := by rfl

theorem nyquistTimeStep_pos (c : KLJNCircuit) : 0 < c.nyquistTimeStep := by
  unfold nyquistTimeStep
  have hf := c.bandwidth_pos
  positivity

end KLJNCircuit

/-- The demonstration KLJN circuit parameters from Section 3.1 (`main.tex:101, 190-196`):
`R_L = 10 kΩ`, `R_H = 100 kΩ`, `k = 1.38 × 10⁻²³ J/K`, `T_eff = 10¹⁸ K`, `Δf_B = 500 Hz`. -/
noncomputable def demoCircuit : KLJNCircuit where
  resLow := 10 ^ 4
  resHigh := 10 ^ 5
  boltzmann := (138 : ℝ) / (10 ^ 25 : ℝ)
  tempEff := 10 ^ 18
  bandwidth := 500
  resLow_pos := by norm_num
  resLow_lt_resHigh := by norm_num
  boltzmann_pos := by norm_num
  tempEff_pos := by norm_num
  bandwidth_pos := by norm_num

@[simp]
theorem demoCircuit_resLow : demoCircuit.resLow = 10 ^ 4 := by rfl

@[simp]
theorem demoCircuit_resHigh : demoCircuit.resHigh = 10 ^ 5 := by rfl

@[simp]
theorem demoCircuit_boltzmann : demoCircuit.boltzmann = (138 : ℝ) / (10 ^ 25 : ℝ) := by rfl

@[simp]
theorem demoCircuit_tempEff : demoCircuit.tempEff = 10 ^ 18 := by rfl

@[simp]
theorem demoCircuit_bandwidth : demoCircuit.bandwidth = 500 := by rfl

/-- For `Δf_B = 500 Hz`, the Nyquist sampling time step is `τ = 10⁻³ s`
(`main.tex:193-196`, Eq. `\ref{Nyquist}`). -/
theorem demoCircuit_nyquistTimeStep : demoCircuit.nyquistTimeStep = (1 : ℝ) / 1000 := by
  rw [KLJNCircuit.nyquistTimeStep_eq, demoCircuit_bandwidth]
  norm_num

/-! ### Circuit Equations (`main.tex:87-106, 136-162`) -/

/-- Instantaneous wire current `I_w = (U_A - U_B) / (R_A + R_B)` (`main.tex:92`, Eq. `\ref{Iw}`). -/
noncomputable def wireCurrent (rA rB uA uB : ℝ) : ℝ :=
  (uA - uB) / (rA + rB)

/-- Instantaneous wire voltage `U_w = I_w R_B + U_B` (`main.tex:88`, Eq. `\ref{Uw}`). -/
noncomputable def wireVoltage (rA rB uA uB : ℝ) : ℝ :=
  wireCurrent rA rB uA uB * rB + uB

/-- Parallel combination of Alice's and Bob's chosen resistors `R_p = R_A R_B / (R_A + R_B)`
(`main.tex:104`, Eq. `\ref{Rp}`). -/
noncomputable def parallelResistance (rA rB : ℝ) : ℝ :=
  (rA * rB) / (rA + rB)

/-- Mean-square wire voltage `U_{w,eff}² = 4 k T_eff R_p Δf_B` given by the Johnson formula
(`main.tex:98`, Eq. `\ref{meansquare}`). -/
noncomputable def wireMeanSquareVoltage (c : KLJNCircuit) (s : KLJNState) : ℝ :=
  c.johnsonVariance (parallelResistance (c.res s.1) (c.res s.2))

/-- Instantaneous power flow from Alice to Bob `P_w = U_w I_w` (`main.tex:137`, Eq. `\ref{Pw}`). -/
noncomputable def wirePower (rA rB uA uB : ℝ) : ℝ :=
  wireVoltage rA rB uA uB * wireCurrent rA rB uA uB

/-- Single-bit power-flow direction measurement: `true` if power flows from Alice to Bob
(`P_w > 0`) and `false` otherwise (`main.tex:142, 205`). -/
noncomputable def powerDirection (p : ℝ) : Bool :=
  decide (0 < p)

/-- Signed single-bit power-flow value: `+1` if power is delivered from Alice to Bob (`P_w > 0`),
`-1` in the opposite case (`main.tex:205`). -/
noncomputable def powerSign (p : ℝ) : ℝ :=
  if 0 < p then 1 else -1

/-- Eve's unilateral hypothetical Alice voltage `U_A = U_w + I_w R` for candidate resistance `R`
(`main.tex:156`, Eq. `\ref{UA}`). -/
def eveHypAliceVoltage (uW iW r : ℝ) : ℝ :=
  uW + iW * r

/-- Eve's recovery of parallel resistance `R_p` from measured mean-square wire voltage via
Eq. `\ref{meansquare}` (`main.tex:161, 254`). -/
noncomputable def eveRecoverParallelRes (c : KLJNCircuit) (uWms : ℝ) : ℝ :=
  uWms / c.johnsonFactor

/-- Eve's recovery of Bob's resistance `R_B` from `R_A` and `R_p` via Eq. `\ref{Rp}`
(`main.tex:161, 254`). -/
noncomputable def eveRecoverBobRes (rA rP : ℝ) : ℝ :=
  (rA * rP) / (rA - rP)

/-- Wire current formula `I_w = (U_A - U_B) / (R_A + R_B)` (`main.tex:92`). -/
theorem wireCurrent_eq (rA rB uA uB : ℝ) :
    wireCurrent rA rB uA uB = (uA - uB) / (rA + rB) := by rfl

/-- Wire voltage formula `U_w = I_w R_B + U_B` (`main.tex:88`). -/
theorem wireVoltage_eq (rA rB uA uB : ℝ) :
    wireVoltage rA rB uA uB = wireCurrent rA rB uA uB * rB + uB := by rfl

/-- Wire power formula `P_w = U_w I_w` (`main.tex:137`). -/
theorem wirePower_eq_mul (rA rB uA uB : ℝ) :
    wirePower rA rB uA uB = wireVoltage rA rB uA uB * wireCurrent rA rB uA uB := by rfl

/-- Parallel resistance formula `R_p = R_A R_B / (R_A + R_B)` (`main.tex:104`). -/
theorem parallelResistance_eq (rA rB : ℝ) :
    parallelResistance rA rB = (rA * rB) / (rA + rB) := by rfl

/-- Wire mean-square voltage formula `U_{w,eff}² = 4 k T_eff R_p Δf_B` (`main.tex:98`). -/
theorem wireMeanSquareVoltage_eq (c : KLJNCircuit) (s : KLJNState) :
    wireMeanSquareVoltage c s =
      4 * c.boltzmann * c.tempEff * parallelResistance (c.res s.1) (c.res s.2) * c.bandwidth :=
  c.johnsonVariance_eq _

theorem powerDirection_eq_true_iff (p : ℝ) : powerDirection p = true ↔ 0 < p := by
  simp [powerDirection]

theorem powerDirection_eq_false_iff (p : ℝ) : powerDirection p = false ↔ p ≤ 0 := by
  simp [powerDirection]

theorem powerSign_eq_one_iff (p : ℝ) : powerSign p = 1 ↔ 0 < p := by
  unfold powerSign
  split_ifs with h
  · simp [h]
  · norm_num [h]

theorem powerSign_eq_neg_one_iff (p : ℝ) : powerSign p = -1 ↔ p ≤ 0 := by
  unfold powerSign
  split_ifs with h
  · constructor
    · intro h1; norm_num at h1
    · intro hle; linarith
  · simp [not_lt.mp h]

theorem eveHypAliceVoltage_eq (uW iW r : ℝ) : eveHypAliceVoltage uW iW r = uW + iW * r := by rfl

/-- Symmetric weighted-average form of wire voltage `U_w = (R_B U_A + R_A U_B) / (R_A + R_B)`,
derived from Eqs. `\ref{Uw}` and `\ref{Iw}` (`main.tex:88-92`). -/
theorem wireVoltage_eq_weighted_avg {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    wireVoltage rA rB uA uB = (rB * uA + rA * uB) / (rA + rB) := by
  unfold wireVoltage wireCurrent
  field_simp [hsum]
  ring

/-- Kirchhoff's voltage law on Alice's side: `U_w + I_w R_A = U_A`, justifying Eq. `\ref{UA}`
(`main.tex:88-92, 156`). -/
theorem wireVoltage_add_current_mul_resA {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    wireVoltage rA rB uA uB + wireCurrent rA rB uA uB * rA = uA := by
  unfold wireVoltage wireCurrent
  field_simp [hsum]
  ring

/-- Explicit rational expression for instantaneous wire power flow
`P_w = (R_B U_A + R_A U_B)(U_A - U_B) / (R_A + R_B)²` (`main.tex:88-92, 137`). -/
theorem wirePower_eq_ratio {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    wirePower rA rB uA uB = ((rB * uA + rA * uB) * (uA - uB)) / (rA + rB) ^ 2 := by
  rw [wirePower_eq_mul, wireVoltage_eq_weighted_avg hsum, wireCurrent_eq, div_mul_div_comm, sq]

/-- For equal resistors `R_A = R_B = R > 0`, instantaneous wire power simplifies to
`P_w = (U_A² - U_B²) / (4 R)`. -/
theorem wirePower_eq_diag {r : ℝ} (hr : r ≠ 0) (uA uB : ℝ) :
    wirePower r r uA uB = (uA ^ 2 - uB ^ 2) / (4 * r) := by
  have hsum : r + r ≠ 0 := by
    intro h
    apply hr
    linarith
  rw [wirePower_eq_ratio hsum]
  field_simp [hr, hsum]
  ring

/-- Parallel resistance is symmetric in Alice's and Bob's resistors (`main.tex:104`). -/
theorem parallelResistance_comm (rA rB : ℝ) :
    parallelResistance rA rB = parallelResistance rB rA := by
  unfold parallelResistance
  ring

theorem parallelResistance_pos {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    0 < parallelResistance rA rB := by
  unfold parallelResistance
  positivity

theorem parallelResistance_lt_left {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    parallelResistance rA rB < rA := by
  unfold parallelResistance
  rw [div_lt_iff₀ (add_pos hrA hrB)]
  nlinarith

theorem parallelResistance_lt_right {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    parallelResistance rA rB < rB := by
  rw [parallelResistance_comm]
  exact parallelResistance_lt_left hrB hrA

/-- Equal-resistor parallel resistance is `R / 2`. -/
theorem parallelResistance_self {r : ℝ} (hr : r ≠ 0) : parallelResistance r r = r / 2 := by
  unfold parallelResistance
  have h2 : r + r ≠ 0 := by
    intro h
    exact hr (by linarith)
  field_simp [hr, h2]
  ring

/-- Strict monotonicity of `R_p(rA, ·)` on `(0, ∞)`. -/
theorem parallelResistance_strictMono_right {rA rB₁ rB₂ : ℝ}
    (hrA : 0 < rA) (hrB₁ : 0 < rB₁) (hrB₂ : 0 < rB₂) (hlt : rB₁ < rB₂) :
    parallelResistance rA rB₁ < parallelResistance rA rB₂ := by
  unfold parallelResistance
  rw [div_lt_div_iff₀ (add_pos hrA hrB₁) (add_pos hrA hrB₂)]
  nlinarith [sq_pos_of_pos hrA]

/-- Strict separation of the three parallel resistance levels for `0 < R_L < R_H`:
`R_p(L, L) < R_p(L, H) = R_p(H, L) < R_p(H, H)` (`main.tex:104-114`). -/
theorem parallelResistance_three_levels (c : KLJNCircuit) :
    parallelResistance c.resLow c.resLow < parallelResistance c.resLow c.resHigh ∧
      parallelResistance c.resLow c.resHigh = parallelResistance c.resHigh c.resLow ∧
      parallelResistance c.resHigh c.resLow < parallelResistance c.resHigh c.resHigh := by
  refine ⟨?_, parallelResistance_comm _ _, ?_⟩
  · exact parallelResistance_strictMono_right c.resLow_pos c.resLow_pos c.resHigh_pos
      c.resLow_lt_resHigh
  · exact parallelResistance_strictMono_right c.resHigh_pos c.resLow_pos c.resHigh_pos
      c.resLow_lt_resHigh

/-- Exact separation of the three mean-square wire voltage levels (`main.tex:109-114`,
Fig. `\ref{threelevels}`):
`U_{w,eff}²(LL) < U_{w,eff}²(LH) = U_{w,eff}²(HL) < U_{w,eff}²(HH)`. -/
theorem wireMeanSquareVoltage_three_levels (c : KLJNCircuit) :
    wireMeanSquareVoltage c stateLL < wireMeanSquareVoltage c stateLH ∧
      wireMeanSquareVoltage c stateLH = wireMeanSquareVoltage c stateHL ∧
      wireMeanSquareVoltage c stateHL < wireMeanSquareVoltage c stateHH := by
  obtain ⟨h1, h2, h3⟩ := parallelResistance_three_levels c
  have hf := c.johnsonFactor_pos
  unfold wireMeanSquareVoltage KLJNCircuit.johnsonVariance
  refine ⟨mul_lt_mul_of_pos_left h1 hf, ?_, mul_lt_mul_of_pos_left h3 hf⟩
  simp only [KLJNCircuit.res_low, KLJNCircuit.res_high, h2]

/-- The `LL` mean-square wire voltage uniquely identifies the insecure state `LL`
(`main.tex:112-114`). -/
theorem state_eq_LL_of_wireMeanSquareVoltage_eq (c : KLJNCircuit) {s : KLJNState}
    (h : wireMeanSquareVoltage c s = wireMeanSquareVoltage c stateLL) : s = stateLL := by
  obtain ⟨h1, h2, h3⟩ := wireMeanSquareVoltage_three_levels c
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · rfl
  · linarith
  · linarith
  · linarith

/-- The `HH` mean-square wire voltage uniquely identifies the insecure state `HH`
(`main.tex:112-114`). -/
theorem state_eq_HH_of_wireMeanSquareVoltage_eq (c : KLJNCircuit) {s : KLJNState}
    (h : wireMeanSquareVoltage c s = wireMeanSquareVoltage c stateHH) : s = stateHH := by
  obtain ⟨h1, h2, h3⟩ := wireMeanSquareVoltage_three_levels c
  rcases s with ⟨a, b⟩
  cases a <;> cases b
  · linarith
  · linarith
  · linarith
  · rfl

/-- Exact algebraic inversion of Eq. `\ref{Rp}`: given `R_A > 0` and `R_p = R_A R_B / (R_A + R_B)`
with `R_B > 0`, `R_B = R_A R_p / (R_A - R_p)` (`main.tex:161, 254`). -/
theorem eveRecoverBobRes_parallelResistance {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    eveRecoverBobRes rA (parallelResistance rA rB) = rB := by
  have hsum : rA + rB ≠ 0 := ne_of_gt (add_pos hrA hrB)
  have hdiff : rA - parallelResistance rA rB ≠ 0 :=
    ne_of_gt (sub_pos.mpr (parallelResistance_lt_left hrA hrB))
  unfold eveRecoverBobRes parallelResistance at *
  field_simp [hsum, hdiff, ne_of_gt hrA]
  ring

/-- Exact recovery of parallel resistance from mean-square wire voltage via Eq. `\ref{meansquare}`
(`main.tex:98, 161`). -/
theorem eveRecoverParallelRes_wireMeanSquareVoltage (c : KLJNCircuit) (s : KLJNState) :
    eveRecoverParallelRes c (wireMeanSquareVoltage c s) =
      parallelResistance (c.res s.1) (c.res s.2) := by
  unfold eveRecoverParallelRes wireMeanSquareVoltage KLJNCircuit.johnsonVariance
  exact mul_div_cancel_left₀ _ c.johnsonFactor_ne_zero

/-- Knowing her own resistor `R_A` and the wire mean-square voltage `U_{w,eff}²`, Alice uniquely
recovers Bob's resistor `R_B` (`main.tex:114, 161`). -/
theorem alice_recovers_bob_from_wireMeanSquareVoltage (c : KLJNCircuit) (s : KLJNState) :
    eveRecoverBobRes (c.res s.1) (eveRecoverParallelRes c (wireMeanSquareVoltage c s)) =
      c.res s.2 := by
  rw [eveRecoverParallelRes_wireMeanSquareVoltage]
  exact eveRecoverBobRes_parallelResistance (c.res_pos s.1) (c.res_pos s.2)

/-- Knowing his own resistor `R_B` and the wire mean-square voltage `U_{w,eff}²`, Bob uniquely
recovers Alice's resistor `R_A` (`main.tex:114`). -/
theorem bob_recovers_alice_from_wireMeanSquareVoltage (c : KLJNCircuit) (s : KLJNState) :
    eveRecoverBobRes (c.res s.2) (eveRecoverParallelRes c (wireMeanSquareVoltage c s)) =
      c.res s.1 := by
  rw [eveRecoverParallelRes_wireMeanSquareVoltage, parallelResistance_comm]
  exact eveRecoverBobRes_parallelResistance (c.res_pos s.2) (c.res_pos s.1)

/-- Numerical parallel resistances for the Section 3.1 demonstration circuit
(`R_L = 10 kΩ`, `R_H = 100 kΩ`): `R_p(LL) = 5 kΩ`, `R_p(LH) = 100/11 kΩ`, `R_p(HH) = 50 kΩ`. -/
theorem demoCircuit_parallelResistances :
    parallelResistance demoCircuit.resLow demoCircuit.resLow = 5000 ∧
      parallelResistance demoCircuit.resLow demoCircuit.resHigh = (10 ^ 5 : ℝ) / 11 ∧
      parallelResistance demoCircuit.resHigh demoCircuit.resHigh = 50000 := by
  unfold parallelResistance demoCircuit
  norm_num

/-! ### State Observables and Gaussian Johnson-Noise Models -/

/-- Wire current generated by a 4-channel noise realization `u` in resistor state `s`. -/
noncomputable def stateWireCurrent (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) : ℝ :=
  wireCurrent (c.res s.1) (c.res s.2) (u (.alice, s.1)) (u (.bob, s.2))

/-- Wire voltage generated by a 4-channel noise realization `u` in resistor state `s`. -/
noncomputable def stateWireVoltage (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) : ℝ :=
  wireVoltage (c.res s.1) (c.res s.2) (u (.alice, s.1)) (u (.bob, s.2))

/-- Instantaneous wire power flow generated by a 4-channel noise realization `u` in state `s`. -/
noncomputable def stateWirePower (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) : ℝ :=
  wirePower (c.res s.1) (c.res s.2) (u (.alice, s.1)) (u (.bob, s.2))

/-- Single-bit power-flow direction generated by a 4-channel noise realization `u` in state `s`. -/
noncomputable def statePowerDirection (c : KLJNCircuit) (s : KLJNState)
    (u : NoiseChannel → ℝ) : Bool :=
  powerDirection (stateWirePower c s u)

theorem stateWireCurrent_eq (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) :
    stateWireCurrent c s u =
      wireCurrent (c.res s.1) (c.res s.2) (u (.alice, s.1)) (u (.bob, s.2)) := by rfl

theorem stateWireVoltage_eq (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) :
    stateWireVoltage c s u =
      wireVoltage (c.res s.1) (c.res s.2) (u (.alice, s.1)) (u (.bob, s.2)) := by rfl

theorem stateWirePower_eq (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) :
    stateWirePower c s u =
      wirePower (c.res s.1) (c.res s.2) (u (.alice, s.1)) (u (.bob, s.2)) := by rfl

theorem statePowerDirection_eq (c : KLJNCircuit) (s : KLJNState) (u : NoiseChannel → ℝ) :
    statePowerDirection c s u = powerDirection (stateWirePower c s u) := by rfl

/-- Nonnegative Johnson wire voltage variance `U_{w,eff}² : ℝ≥0` in state `s`. -/
noncomputable def wireVoltageVar (c : KLJNCircuit) (s : KLJNState) : ℝ≥0 :=
  ⟨wireMeanSquareVoltage c s,
    le_of_lt (c.johnsonVariance_pos (parallelResistance_pos (c.res_pos s.1) (c.res_pos s.2)))⟩

@[simp]
theorem coe_wireVoltageVar (c : KLJNCircuit) (s : KLJNState) :
    (wireVoltageVar c s : ℝ) = wireMeanSquareVoltage c s := by rfl

theorem wireVoltageVar_ne_zero (c : KLJNCircuit) (s : KLJNState) :
    wireVoltageVar c s ≠ 0 := by
  intro h
  have h0 : (wireVoltageVar c s : ℝ) = 0 := by rw [h]; rfl
  exact ne_of_gt
    (c.johnsonVariance_pos (parallelResistance_pos (c.res_pos s.1) (c.res_pos s.2))) h0

theorem wireVoltageVar_symm (c : KLJNCircuit) (s : KLJNState) :
    wireVoltageVar c (s.2, s.1) = wireVoltageVar c s := by
  ext
  simp [coe_wireVoltageVar, wireMeanSquareVoltage, parallelResistance_comm]

/-- Nonnegative wire current variance `4 k T_eff Δf_B / (R_A + R_B) : ℝ≥0` in state `s`. -/
noncomputable def wireCurrentVar (c : KLJNCircuit) (s : KLJNState) : ℝ≥0 :=
  ⟨c.johnsonFactor / (c.res s.1 + c.res s.2),
    le_of_lt (div_pos c.johnsonFactor_pos (c.res_add_pos s.1 s.2))⟩

@[simp]
theorem coe_wireCurrentVar (c : KLJNCircuit) (s : KLJNState) :
    (wireCurrentVar c s : ℝ) = c.johnsonFactor / (c.res s.1 + c.res s.2) := by rfl

theorem wireCurrentVar_ne_zero (c : KLJNCircuit) (s : KLJNState) :
    wireCurrentVar c s ≠ 0 := by
  intro h
  have h0 : (wireCurrentVar c s : ℝ) = 0 := by rw [h]; rfl
  exact ne_of_gt (div_pos c.johnsonFactor_pos (c.res_add_pos s.1 s.2)) h0

theorem wireCurrentVar_symm (c : KLJNCircuit) (s : KLJNState) :
    wireCurrentVar c (s.2, s.1) = wireCurrentVar c s := by
  ext
  simp [coe_wireCurrentVar, add_comm]

/-- Independent centered Gaussian Johnson thermal noise voltages `(U_A, U_B)` for a single
resistance configuration `s = (R_A, R_B)` (`main.tex:81-99, 190`). -/
structure IsJohnsonNoisePair {Ω : Type*} [MeasurableSpace Ω] (c : KLJNCircuit)
    (s : KLJNState) (P : Measure Ω) (uA uB : Ω → ℝ) : Prop where
  /-- Ambient measure `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Alice's source noise follows `N(0, 4 k T_eff R_A Δf_B)`. -/
  lawA : HasLaw uA (gaussianReal 0 (c.johnsonVar s.1)) P
  /-- Bob's source noise follows `N(0, 4 k T_eff R_B Δf_B)`. -/
  lawB : HasLaw uB (gaussianReal 0 (c.johnsonVar s.2)) P
  /-- Alice's and Bob's thermal noise voltages are statistically independent. -/
  indep : IndepFun uA uB P

/-- Single-time snapshot of all four mutually independent Gaussian Johnson noise sources
`U_{L,A}, U_{H,A}, U_{L,B}, U_{H,B}` (`main.tex:81-83, 134, 190`). -/
structure IsKLJNNoiseSnapshot {Ω : Type*} [MeasurableSpace Ω] (c : KLJNCircuit)
    (P : Measure Ω) (u : NoiseChannel → Ω → ℝ) : Prop where
  /-- Ambient measure `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Each resistor noise generator follows `N(0, 4 k T_eff R Δf_B)`. -/
  law : ∀ ch : NoiseChannel, HasLaw (u ch) (gaussianReal 0 (c.johnsonVar ch.2)) P
  /-- The four noise generators are mutually independent. -/
  indep : iIndepFun u P

/-- Extracting the active Alice–Bob Johnson noise pair for configuration `s` from a 4-channel
snapshot. -/
theorem IsKLJNNoiseSnapshot.pair {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) (s : KLJNState) :
    IsJohnsonNoisePair c s P (u (.alice, s.1)) (u (.bob, s.2)) where
  isProb := h.isProb
  lawA := h.law (.alice, s.1)
  lawB := h.law (.bob, s.2)
  indep := h.indep.indepFun (by simp)

/-- Discrete-time sequence of `n` statistically independent Nyquist samples of the four ideal
band-limited white Gaussian Johnson noise generators (`main.tex:193-196, 210-224`). -/
structure IsKLJNNoiseProcess {Ω : Type*} [MeasurableSpace Ω] (c : KLJNCircuit)
    (n : ℕ) (P : Measure Ω) (u : Fin n → NoiseChannel → Ω → ℝ) : Prop where
  /-- Ambient measure `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- At each Nyquist sample `j`, each noise channel follows `N(0, 4 k T_eff R Δf_B)`. -/
  law : ∀ (j : Fin n) (ch : NoiseChannel),
    HasLaw (u j ch) (gaussianReal 0 (c.johnsonVar ch.2)) P
  /-- All `4n` noise samples across channels and Nyquist steps are mutually independent. -/
  indep : iIndepFun (fun (p : Fin n × NoiseChannel) ω ↦ u p.1 p.2 ω) P

/-- Restricting a multi-sample KLJN noise process to a single Nyquist time index `j`. -/
theorem IsKLJNNoiseProcess.snapshot {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {n : ℕ} {P : Measure Ω} {u : Fin n → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c n P u) (j : Fin n) :
    IsKLJNNoiseSnapshot c P (u j) where
  isProb := h.isProb
  law := h.law j
  indep := by
    have hinj : Function.Injective (fun ch : NoiseChannel ↦ (j, ch)) :=
      fun _ _ heq ↦ (Prod.mk.inj heq).2
    exact h.indep.precomp (g := fun ch : NoiseChannel ↦ (j, ch)) hinj

end Papers.arxiv_2112_09052
