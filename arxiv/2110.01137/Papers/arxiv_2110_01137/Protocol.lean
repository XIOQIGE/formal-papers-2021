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
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Papers.arxiv_2110_01137.SteadyState

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steady-State Key Exchange Protocol, Key Rate, and Unconditional Security

This module formalizes the key exchange protocol of Section 2.2 of Jiaao Song and Laszlo B. Kish,
*From cold resistor to secure key exchanger* (`arXiv:2110.01137`), connecting it to the upstream
`Cslib` / `CslibFrontier` discrete information-theoretic and key-exchange frameworks
(`Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.mutualInfo`,
`Cslib.Probability.PMF.instMetricSpace`, and `Cslib.Crypto.KeyExchange`).

## Main definitions

- `CrossCorrSign`: qualitative cross-correlation sign class (`neg`, `zero`, `pos`) corresponding
  to `LL`, `{LH, HL}`, and `HH` (Section 2.2, Figure 9).
- `bepSituationPMF`: uniform distribution over the four independent Alice/Bob amplification choices
  in one bit exchange period (BEP).
- `aliceDecodePartner`, `bobDecodePartner`: Alice's and Bob's exact partner-decoding rules from
  their own amplification choice and the observed cross-correlation sign.
- `coldResistorKeyExchange`: `n`-bit steady-state key exchange protocol instantiated as a
  `Cslib.Crypto.KeyExchange`.

## Main results

- `crossCorrSign_matches_formula`: `crossCorrSignOfSituation` agrees with the exact sign of
  `situationCrossCorr AH σSq s` whenever `0 < AH`, `AH ≠ 1`, and `0 < σSq`.
- `prob_secure_bep` and `prob_discard_bep`: on average half of all BEPs yield a shared secure bit
  (`LH` or `HL`) and half (`LL` or `HH`) are discarded (Section 2.2).
- `aliceDecodePartner_correct`, `bobDecodePartner_correct`, `alice_bob_keyBit_agree`: honest
  parties uniquely decode each other's amplification and agree on the shared key bit.
- `coldResistor_mutualInfo_eq_zero`, `coldResistor_conditionalEntropy_eq_one`,
  `coldResistor_statDist_eq_zero`: zero mutual information, 1 full bit of conditional entropy for
  Eve, and zero statistical distance between `LH` and `HL` steady-state observations.
- `coldResistorKeyExchange_correct`, `coldResistorKeyExchange_realView_eq_idealView`,
  `coldResistorKeyExchange_unconditional_advantage_zero`, `coldResistorKeyExchange_eavSecureBits`:
  exact correctness, identical real and ideal views, zero advantage against all computationally
  unbounded eavesdroppers, and `EavSecureBits` security.
-/

public section

namespace Papers.arxiv_2110_01137

open Cslib.Crypto Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

/-- Qualitative sign class of the steady-state cross-correlation `⟨U_A U_B⟩` measured on the
wires (Section 2.2, Figure 9). -/
inductive CrossCorrSign : Type
  /-- Strictly negative cross-correlation (`LL`). -/
  | neg
  /-- Vanishing cross-correlation (`LH` or `HL`). -/
  | zero
  /-- Strictly positive cross-correlation (`HH`). -/
  | pos
  deriving DecidableEq, Repr

/-- `Fintype` instance on `CrossCorrSign`. -/
instance CrossCorrSign.instFintype : Fintype CrossCorrSign where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

/-- Prefix-free bitstring encoding of `CrossCorrSign` into `List Bool`. -/
def encCrossCorrSign : CrossCorrSign ↪ List Bool where
  toFun
    | .neg => [false, false]
    | .zero => [false, true]
    | .pos => [true, false]
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all

/-- Steady-state cross-correlation sign determined by a bit situation `(a, b)`. -/
@[expose]
def crossCorrSignOfSituation : Situation → CrossCorrSign
  | (.low, .low) => .neg
  | (.low, .high) => .zero
  | (.high, .low) => .zero
  | (.high, .high) => .pos

/-- Cross-correlation sign for `LL`. -/
@[simp]
theorem crossCorrSignOfSituation_low_low :
    crossCorrSignOfSituation (.low, .low) = .neg := rfl

/-- Cross-correlation sign for `LH`. -/
@[simp]
theorem crossCorrSignOfSituation_low_high :
    crossCorrSignOfSituation (.low, .high) = .zero := rfl

/-- Cross-correlation sign for `HL`. -/
@[simp]
theorem crossCorrSignOfSituation_high_low :
    crossCorrSignOfSituation (.high, .low) = .zero := rfl

/-- Cross-correlation sign for `HH`. -/
@[simp]
theorem crossCorrSignOfSituation_high_high :
    crossCorrSignOfSituation (.high, .high) = .pos := rfl

/-- Agreement between `crossCorrSignOfSituation` and the exact real-valued cross-correlation
`situationCrossCorr` (Equations (8) and (19), Section 2.2). -/
theorem crossCorrSign_matches_formula {AH σSq : ℝ}
    (hAH : 0 < AH) (hne : AH ≠ 1) (hσ : 0 < σSq) (s : Situation) :
    (crossCorrSignOfSituation s = .neg ↔ situationCrossCorr AH σSq s < 0) ∧
    (crossCorrSignOfSituation s = .zero ↔ situationCrossCorr AH σSq s = 0) ∧
    (crossCorrSignOfSituation s = .pos ↔ 0 < situationCrossCorr AH σSq s) := by
  rw [situation_eq_LL_iff_crossCorr_neg hAH hne hσ s,
    situation_isSecure_iff_crossCorr_zero hAH hne hσ s,
    situation_eq_HH_iff_crossCorr_pos hAH hne hσ s]
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- Uniform independent Alice/Bob amplification distribution for one bit exchange period (BEP). -/
noncomputable def bepSituationPMF : PMF Situation :=
  Cslib.Probability.PMF.uniformOfFintype Situation

/-- Independent uniform choices by Alice and Bob yield `bepSituationPMF`. -/
theorem bepSituationPMF_eq_indep :
    ((Cslib.Probability.PMF.uniformOfFintype Choice).bind fun a ↦
      (Cslib.Probability.PMF.uniformOfFintype Choice).map fun b ↦ (a, b)) =
      bepSituationPMF := by
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_map]
  exact PMF.map_id _

/-- Exactly half of all BEPs yield a shared secure bit (`LH` or `HL`) (Section 2.2: "On the
average, every second clock period yield a shared secure bit"). -/
theorem prob_secure_bep :
    (bepSituationPMF.toOuterMeasure {s : Situation | s.isSecure = true}).toReal = 1 / 2 := by
  rw [bepSituationPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hfilt : (Finset.univ.filter (fun s : Situation ↦ s.isSecure = true)).card = 2 := by
    decide
  have hcard : Fintype.card Situation = 4 := by decide
  rw [hfilt, hcard]
  norm_num

/-- Exactly half of all BEPs produce insecure bit situations (`LL` or `HH`) and are discarded
(Section 2.2). -/
theorem prob_discard_bep :
    (bepSituationPMF.toOuterMeasure {s : Situation | s.isSecure = false}).toReal = 1 / 2 := by
  rw [bepSituationPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hfilt : (Finset.univ.filter (fun s : Situation ↦ s.isSecure = false)).card = 2 := by
    decide
  have hcard : Fintype.card Situation = 4 := by decide
  rw [hfilt, hcard]
  norm_num

/-- Alice's partner-amplification decoder from her own choice `a` and the observed cross-correlation
sign (Section 2.2 protocol). -/
@[expose]
def aliceDecodePartner (a : Choice) : CrossCorrSign → Choice
  | .neg => .low
  | .zero => a.flip
  | .pos => .high

/-- Bob's partner-amplification decoder from his own choice `b` and the observed cross-correlation
sign (Section 2.2 protocol). -/
@[expose]
def bobDecodePartner (b : Choice) : CrossCorrSign → Choice
  | .neg => .low
  | .zero => b.flip
  | .pos => .high

/-- Bob's partner decoder on `.neg`. -/
@[simp]
theorem bobDecodePartner_neg (b : Choice) : bobDecodePartner b .neg = .low := rfl

/-- Bob's partner decoder on `.zero`. -/
@[simp]
theorem bobDecodePartner_zero (b : Choice) : bobDecodePartner b .zero = b.flip := rfl

/-- Bob's partner decoder on `.pos`. -/
@[simp]
theorem bobDecodePartner_pos (b : Choice) : bobDecodePartner b .pos = .high := rfl

/-- Alice always recovers Bob's exact amplification choice from her own choice and the observed
cross-correlation sign. -/
theorem aliceDecodePartner_correct (s : Situation) :
    aliceDecodePartner s.1 (crossCorrSignOfSituation s) = s.2 := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- Bob always recovers Alice's exact amplification choice from his own choice and the observed
cross-correlation sign. -/
theorem bobDecodePartner_correct (s : Situation) :
    bobDecodePartner s.2 (crossCorrSignOfSituation s) = s.1 := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- On every bit situation, Alice and Bob reconstruct the exact same situation `(a, b)`, and hence
extract the identical shared key bit from the agreed truth table. -/
theorem alice_bob_keyBit_agree (s : Situation) :
    Situation.keyBit (s.1, aliceDecodePartner s.1 (crossCorrSignOfSituation s)) = s.keyBit ∧
    Situation.keyBit (bobDecodePartner s.2 (crossCorrSignOfSituation s), s.2) = s.keyBit := by
  rw [aliceDecodePartner_correct, bobDecodePartner_correct]
  exact ⟨rfl, rfl⟩

/-- In secure rounds (`LH` or `HL`), the mutual information between the shared key bit and Eve's
steady-state cross-correlation sign is identically zero (Section 2.2 unconditional security). -/
theorem coldResistor_mutualInfo_eq_zero :
    Cslib.Probability.PMF.mutualInfo
      (secureSituationPMF.map fun s ↦ (s.keyBit, crossCorrSignOfSituation s)) = 0 := by
  rw [Cslib.Probability.PMF.mutualInfo_map]
  have hconst : ∀ s ∈ secureSituationPMF.support,
      crossCorrSignOfSituation s = CrossCorrSign.zero := by
    intro s hs
    rw [secureSituationPMF_eq, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨b, _, rfl⟩
    cases b <;> rfl
  have hsgn : secureSituationPMF.map crossCorrSignOfSituation = PMF.pure CrossCorrSign.zero := by
    rw [secureSituationPMF_eq, PMF.map_comp]
    have hfn :
        crossCorrSignOfSituation ∘ (fun b : Bool ↦ if b then Situation.HL else Situation.LH) =
        Function.const Bool CrossCorrSign.zero := by
      funext b
      cases b <;> rfl
    rw [hfn, PMF.map_const]
  have hpair : Cslib.Probability.PMF.entropy
      (secureSituationPMF.map fun s ↦ (s.keyBit, crossCorrSignOfSituation s)) =
      Cslib.Probability.PMF.entropy (secureSituationPMF.map Situation.keyBit) := by
    refine Cslib.Probability.PMF.entropy_map_eq_of_comp secureSituationPMF
      (e := fun k : Bool ↦ (k, CrossCorrSign.zero))
      (fun _ _ h ↦ (Prod.mk.inj h).1) ?_
    intro s hs
    simp [hconst s hs]
  rw [hsgn, Cslib.Probability.PMF.entropy_pure, hpair]
  ring

/-- In secure rounds (`LH` or `HL`), Eve's conditional entropy about the shared key bit given her
steady-state observation equals `1` full bit (complete uncertainty, contrasting with the transient
vulnerability of Section 3.3). -/
theorem coldResistor_conditionalEntropy_eq_one :
    Cslib.Probability.PMF.conditionalEntropy
      (secureSituationPMF.map fun s ↦ (crossCorrSignOfSituation s, s.keyBit)) = 1 := by
  have hconst :
      (secureSituationPMF.map fun s ↦ (crossCorrSignOfSituation s, s.keyBit)) =
      (secureSituationPMF.map Situation.keyBit).map (CrossCorrSign.zero, ·) := by
    rw [secureSituationPMF_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext b
    cases b <;> rfl
  rw [hconst, Cslib.Probability.PMF.conditionalEntropy_map_const, entropy_secureKeyBit]

/-- Zero statistical distance (`Cslib.Probability.StatisticalDistance`) between Eve's steady-state
cross-correlation observations under `LH` and `HL`. -/
theorem coldResistor_statDist_eq_zero :
    dist (PMF.pure (crossCorrSignOfSituation Situation.LH))
      (PMF.pure (crossCorrSignOfSituation Situation.HL)) = 0 := by
  simp [crossCorrSignOfSituation]

/-- Converts a list of secret bits into the corresponding sequence of secure situations
(`false ↦ LH`, `true ↦ HL`). -/
def situationsOfBits (bits : List Bool) : List Situation :=
  bits.map fun b ↦ if b then Situation.HL else Situation.LH

/-- `situationsOfBits` on the empty list. -/
@[simp]
theorem situationsOfBits_nil : situationsOfBits [] = [] := by rfl

/-- `situationsOfBits` on a cons list. -/
@[simp]
theorem situationsOfBits_cons (b : Bool) (bs : List Bool) :
    situationsOfBits (b :: bs) =
      (if b then Situation.HL else Situation.LH) :: situationsOfBits bs := by
  rfl

/-- Builds the `Cslib.Crypto.KeyExchange.Outcome` from a list of secure bit situations using
Alice's and Bob's decoding rules and Eve's steady-state cross-correlation sign transcript. -/
def outcomeOfSituations (sits : List Situation) :
    KeyExchange.Outcome (List CrossCorrSign) (fun _ ↦ List Bool) where
  transcript := sits.map crossCorrSignOfSituation
  aliceKey := sits.map fun s ↦
    Situation.keyBit (s.1, aliceDecodePartner s.1 (crossCorrSignOfSituation s))
  bobKey := sits.map fun s ↦
    Situation.keyBit (bobDecodePartner s.2 (crossCorrSignOfSituation s), s.2)

/-- Honest execution distribution of `n` kept secure rounds of the steady-state cold-resistor
key exchanger, drawing `n` independent uniform secure situations. -/
noncomputable def coldResistorExecute (n : ℕ) :
    PMF (KeyExchange.Outcome (List CrossCorrSign) (fun _ ↦ List Bool)) :=
  (Cslib.BitString.uniformList n).map (fun bits ↦ outcomeOfSituations (situationsOfBits bits))

/-- The `n`-bit steady-state cold-resistor key exchange protocol packaged as a
`Cslib.Crypto.KeyExchange`. -/
noncomputable def coldResistorKeyExchange :
    KeyExchange (List CrossCorrSign) (fun _ ↦ List Bool) where
  execute := coldResistorExecute

private theorem outcomeOfSituations_situationsOfBits (bits : List Bool) :
    outcomeOfSituations (situationsOfBits bits) =
      { transcript := List.replicate bits.length CrossCorrSign.zero
        aliceKey := bits
        bobKey := bits } := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;>
      simpa [outcomeOfSituations, List.replicate_succ] using ih

/-- Correctness of the steady-state cold-resistor key exchange protocol: Alice and Bob output the
exact same `n`-bit key on every honest execution (Section 2.2). -/
theorem coldResistorKeyExchange_correct : coldResistorKeyExchange.Correct := by
  intro n outcome hout
  change outcome ∈ (coldResistorExecute n).support at hout
  rw [coldResistorExecute, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨bits, _, rfl⟩
  rw [outcomeOfSituations_situationsOfBits]

/-- Exact equality of real and ideal views (`Cslib.Crypto.KeyExchange`): in the steady-state limit,
the transcript is identically `List.replicate n CrossCorrSign.zero`, independent of the uniformly
random `n`-bit key. -/
theorem coldResistorKeyExchange_realView_eq_idealView (n : ℕ) :
    KeyExchange.realView (coldResistorKeyExchange.execute n) =
      KeyExchange.idealView (fun _ ↦ Cslib.BitString.uniformList n)
        (coldResistorKeyExchange.execute n) := by
  have hReal :
      KeyExchange.realView (coldResistorKeyExchange.execute n) =
      (Cslib.BitString.uniformList n).map
        (fun k ↦ (⟨List.replicate n CrossCorrSign.zero, k⟩ :
          KeyExchange.View (List CrossCorrSign) (fun _ ↦ List Bool))) := by
    simp only [KeyExchange.realView, coldResistorKeyExchange, coldResistorExecute,
      Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun bits hbits ↦ ?_
    have hlen : bits.length = n := Cslib.BitString.length_of_mem_support_uniformList hbits
    simp [outcomeOfSituations_situationsOfBits, hlen]
  have hIdeal :
      KeyExchange.idealView (fun _ ↦ Cslib.BitString.uniformList n)
        (coldResistorKeyExchange.execute n) =
      (Cslib.BitString.uniformList n).map
        (fun k ↦ (⟨List.replicate n CrossCorrSign.zero, k⟩ :
          KeyExchange.View (List CrossCorrSign) (fun _ ↦ List Bool))) := by
    simp only [KeyExchange.idealView, coldResistorKeyExchange, coldResistorExecute,
      Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.bind_map, Function.comp_def]
    have hconst :
        ((Cslib.BitString.uniformList n).bind fun bits ↦
          (Cslib.BitString.uniformList n).bind fun key ↦
            PMF.pure (⟨(outcomeOfSituations (situationsOfBits bits)).transcript, key⟩ :
              KeyExchange.View (List CrossCorrSign) (fun _ ↦ List Bool))) =
        ((Cslib.BitString.uniformList n).bind fun _ ↦
          (Cslib.BitString.uniformList n).map fun key ↦
            (⟨List.replicate n CrossCorrSign.zero, key⟩ :
              KeyExchange.View (List CrossCorrSign) (fun _ ↦ List Bool))) := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun bits hbits ↦ ?_
      have hlen : bits.length = n := Cslib.BitString.length_of_mem_support_uniformList hbits
      rw [← PMF.bind_pure_comp]
      simp [outcomeOfSituations_situationsOfBits, hlen, Function.comp_def]
    rw [hconst, PMF.bind_const]
  rw [hReal, hIdeal]

/-- Unconditional (information-theoretic) security against arbitrary computationally unbounded
eavesdroppers (Section 1.2.1 and Section 2.2): every eavesdropper has advantage identically `0`
between the real and ideal games at every key length `n`. -/
theorem coldResistorKeyExchange_unconditional_advantage_zero
    (adversary : KeyExchange.Eavesdropper (List CrossCorrSign) (fun _ ↦ List Bool)) (n : ℕ) :
    Game.advantage
      (coldResistorKeyExchange.realGame adversary n)
      (coldResistorKeyExchange.idealGame (fun k _ ↦ Cslib.BitString.uniformList k) adversary n) =
      0 := by
  simp only [KeyExchange.realGame, KeyExchange.idealGame,
    coldResistorKeyExchange_realView_eq_idealView, Game.advantage_self]

/-- In particular, the steady-state cold-resistor key exchanger satisfies `Cslib.Crypto.KeyExchange`
`EavSecureBits` security. -/
theorem coldResistorKeyExchange_eavSecureBits :
    coldResistorKeyExchange.EavSecureBits (Turing.MultiTapeTM.encList encCrossCorrSign) := by
  have heq :
      coldResistorKeyExchange.realGame =
      coldResistorKeyExchange.idealGame (fun n _ ↦ Cslib.BitString.uniformList n) := by
    funext adversary n
    simp only [KeyExchange.realGame, KeyExchange.idealGame,
      coldResistorKeyExchange_realView_eq_idealView]
  rw [KeyExchange.EavSecureBits, KeyExchange.EavSecure, heq]
  exact Game.Indistinguishable.refl _ _

end Papers.arxiv_2110_01137

end
