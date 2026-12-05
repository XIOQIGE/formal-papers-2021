module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2021_94.CodingConcentration
public import Papers.lipics_icalp_2021_94.StreamLoop
public import Papers.lipics_icalp_2021_94.StringIsolation
public import Papers.lipics_icalp_2021_94.Defs
public import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Universal Coding Decoder and Polynomial-Time Randomized Encoder

This module constructs the fixed universal streaming decoder `codingDecoderDesc` and the
polynomial-time randomized encoder `codingEncoder` underlying the Efficient Coding Theorem
(Theorems 1 and 16 of Lu and Oliveira, ICALP 2021), and proves the exact trace theorem
connecting `codingDecoderDesc` to `t = 64 · 2^ℓ · ℓ` sequential prefix-coupled doubling-search
trials (`iterateStopping`).

## Main definitions

* `Papers.lipics_icalp_2021_94.codingProbExp`: canonical integer exponent
  `max 1 (Nat.clog 2 ⌈1 / δ⌉₊)` satisfying `2 ^ (-ℓ) ≤ δ`.
* `Papers.lipics_icalp_2021_94.codingProgram`: program assembled by the coding theorem.
* `Papers.lipics_icalp_2021_94.codingEncoder`: randomized polynomial-time encoder mapping
  `(((code_A, m), ℓ), x)` to a candidate `rKt` encoding of `x` without knowing `T(m)`.

## Main results

* `Papers.lipics_icalp_2021_94.isPPTOn_codingEncoder`: `codingEncoder` runs in randomized
  polynomial time `poly(|code_A|, log m, |x|, ℓ)`.
* `Papers.lipics_icalp_2021_94.codingDecoder_run_eq`: exact evaluation of `codingDecoderDesc`
  on any coin tape `r` of sufficient length.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped ENNReal

/-! ### Universal Decoder State, Step Function, and Finalizer -/

/-- Parameter tuple `(((code_A, m), (ℓ, n)), (u, h))` carried inside a coding-theorem program. -/
abbrev CodingParams : Type :=
  (((List Bool × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool))

/-- Binary encoding of `CodingParams`. -/
abbrev encCodingParams : CodingParams ↪ List Bool :=
  encPair (encPair (encPair encBits encNat) (encPair encNat encNat))
    (encPair encBits encBits)

/-- Upper bound on the bit length of `encCodingParams` from component lengths. -/
theorem length_encCodingParams_eq (code_A u h : List Bool) (m ℓ n : ℕ) :
    (encCodingParams (((code_A, m), (ℓ, n)), (u, h))).length ≤
      8 * code_A.length + 4 * (encNat m).length + 4 * (encNat ℓ).length +
      2 * (encNat n).length + 2 * u.length + h.length + 20 := by
  simp only [encCodingParams, length_encPair, encBits_apply]
  omega

private def codingParamsDecoder : Decoder encCodingParams :=
  Decoder.pair
    (Decoder.pair (Decoder.pair Decoder.bits Decoder.nat) (Decoder.pair Decoder.nat Decoder.nat))
    (Decoder.pair Decoder.bits Decoder.bits)

/-- Unary loop counters `(((m_u, ℓ_u), (pow_u, n_u)), (i_u, s_u))` for the streaming decoder. -/
abbrev CodingCounters : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))

/-- Binary encoding of `CodingCounters`. -/
abbrev encCodingCounters : CodingCounters ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary encUnary)

private def codingCountersDecoder : Decoder encCodingCounters :=
  Decoder.pair
    (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
      (Decoder.pair Decoder.unary Decoder.unary))
    (Decoder.pair Decoder.unary Decoder.unary)

/-- Internal state of the universal coding-theorem streaming decoder. -/
abbrev CodingState : Type :=
  CodingParams × (CodingCounters × (List Bool × List (List Bool)))

/-- Binary encoding of `CodingState`. -/
abbrev encCodingState : CodingState ↪ List Bool :=
  encPair encCodingParams (encPair encCodingCounters (encPair encBits (encList encBits)))

private def codingStateDecoder : Decoder encCodingState :=
  Decoder.pair codingParamsDecoder
    (Decoder.pair codingCountersDecoder (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))

private def initCodingState (params : CodingParams) : CodingState :=
  (params, (((((0, 0), (1, 0)), (0, 1)), ([], []))))

private def codingStateHalts (st : CodingState) : Bool :=
  let m := st.1.1.1.2
  let ℓ := st.1.1.2.1
  let n := st.1.1.2.2
  let m_u := st.2.1.1.1.1
  let ℓ_u := st.2.1.1.1.2
  let pow_u := st.2.1.1.2.1
  let n_u := st.2.1.1.2.2
  let i_u := st.2.1.2.1
  if decide (m_u < m) then false
  else if decide (ℓ_u < ℓ) then false
  else if decide (n_u < n) then false
  else decide (64 * pow_u * ℓ_u ≤ i_u)

private def codingStateNext (st : CodingState) (b : Bool) : CodingState :=
  let params := st.1
  let code_A := params.1.1.1
  let m := params.1.1.2
  let ℓ := params.1.2.1
  let n := params.1.2.2
  let m_u := st.2.1.1.1.1
  let ℓ_u := st.2.1.1.1.2
  let pow_u := st.2.1.1.2.1
  let n_u := st.2.1.1.2.2
  let i_u := st.2.1.2.1
  let s_u := st.2.1.2.2
  let r_buf := st.2.2.1
  let samples := st.2.2.2
  if decide (m_u < m) then
    (params, (((((m_u + 1, ℓ_u), (pow_u, n_u)), (i_u, s_u)), (r_buf, samples))))
  else if decide (ℓ_u < ℓ) then
    (params, (((((m_u, ℓ_u + 1), (pow_u + pow_u, n_u)), (i_u, s_u)), (r_buf, samples))))
  else if decide (n_u < n) then
    (params, (((((m_u, ℓ_u), (pow_u, n_u + 1)), (i_u, s_u)), (r_buf, samples))))
  else
    let r' := r_buf ++ (if b then [true] else [false])
    if decide (r'.length < s_u) then
      (params, (((((m_u, ℓ_u), (pow_u, n_u)), (i_u, s_u)), (r', samples))))
    else
      let sim := Universal.universal (decodeDesc code_A, (frame (encUnary m_u) ++ r').map eBit, s_u)
      if sim.2 then
        (params, (((((m_u, ℓ_u), (pow_u, n_u)), (i_u + 1, 1)),
          ([], (sim.1.map (· != 0)) :: samples))))
      else
        (params, (((((m_u, ℓ_u), (pow_u, n_u)), (i_u, s_u + s_u)), (r', samples))))

private def codingStepFn (raw : List Bool) : List Bool :=
  let len := raw.length
  let b := raw.getD (len - 1) false
  let body := raw.take (len - 1)
  let tag := body.getD 0 false
  let payload := body.drop 1
  if tag then
    let st := codingStateDecoder.decode payload
    if codingStateHalts st then []
    else true :: encCodingState (codingStateNext st b)
  else
    true :: encCodingState (initCodingState (codingParamsDecoder.decode payload))

/-- Finalizer extracting the unique frequent length-`n` sample matching hash `h`. -/
def codingFinish (st : CodingState) : List Bool :=
  let n_u := st.2.1.1.2.2
  let ℓ_u := st.2.1.1.1.2
  let u := st.1.2.1
  let h := st.1.2.2
  let samples := st.2.2.2
  let code_H := isolationCircuitCode n_u u
  let test (y : List Bool) : Bool :=
    if decide (y.length = n_u) then
      if decide (32 * ℓ_u ≤ samples.count y) then
        decide (evalCircuitOutputs code_H y = h)
      else false
    else false
  (samples.find? test).getD []

private def codingFinFn (raw : List Bool) : List Bool :=
  let body := raw.take (raw.length - 1)
  codingFinish (codingStateDecoder.decode (body.drop 1))

/-! ### Polynomial-Time Certificates for `codingStepFn` and `codingFinFn` -/

private theorem computableInPolyTime_codingStateHalts :
    ComputableInPolyTime codingStateHalts encCodingState encBool := by
  have hp := ComputableInPolyTime.fst encCodingParams
    (encPair encCodingCounters (encPair encBits (encList encBits)))
  have hrest := ComputableInPolyTime.snd encCodingParams
    (encPair encCodingCounters (encPair encBits (encList encBits)))
  have hc := (ComputableInPolyTime.fst encCodingCounters
    (encPair encBits (encList encBits))).comp hrest
  have hp1 := (ComputableInPolyTime.fst (encPair (encPair encBits encNat) (encPair encNat encNat))
    (encPair encBits encBits)).comp hp
  have hm : ComputableInPolyTime (fun st : CodingState => st.1.1.1.2) encCodingState encNat :=
    (ComputableInPolyTime.snd encBits encNat).comp
      ((ComputableInPolyTime.fst (encPair encBits encNat) (encPair encNat encNat)).comp hp1)
  have hℓn := (ComputableInPolyTime.snd (encPair encBits encNat) (encPair encNat encNat)).comp hp1
  have hℓ : ComputableInPolyTime (fun st : CodingState => st.1.1.2.1) encCodingState encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hℓn
  have hn : ComputableInPolyTime (fun st : CodingState => st.1.1.2.2) encCodingState encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hℓn
  have hc1 := (ComputableInPolyTime.fst (encPair (encPair encUnary encUnary)
    (encPair encUnary encUnary)) (encPair encUnary encUnary)).comp hc
  have hc2 := (ComputableInPolyTime.snd (encPair (encPair encUnary encUnary)
    (encPair encUnary encUnary)) (encPair encUnary encUnary)).comp hc
  have hm_u : ComputableInPolyTime (fun st : CodingState => st.2.1.1.1.1) encCodingState encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hℓ_u : ComputableInPolyTime (fun st : CodingState => st.2.1.1.1.2) encCodingState encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hpow_u : ComputableInPolyTime (fun st : CodingState => st.2.1.1.2.1)
      encCodingState encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hn_u : ComputableInPolyTime (fun st : CodingState => st.2.1.1.2.2) encCodingState encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hi_u : ComputableInPolyTime (fun st : CodingState => st.2.1.2.1) encCodingState encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hc2
  have hcm := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hm_u) hm
  have hcℓ := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hℓ_u) hℓ
  have hcn := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hn_u) hn
  have h64 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 64).prod hpow_u)
  have hthresh := ComputableInPolyTime.unary_mul.comp (h64.prod hℓ_u)
  have hci := ComputableInPolyTime.unary_le' hthresh hi_u
  exact ComputableInPolyTime.ite' hcm (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' hcℓ (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite' hcn (ComputableInPolyTime.const false) hci))

private theorem computableInPolyTime_codingStateNext :
    ComputableInPolyTime (fun p : CodingState × Bool => codingStateNext p.1 p.2)
      (encPair encCodingState encBool) encCodingState := by
  let encIn := encPair encCodingState encBool
  have hst := ComputableInPolyTime.fst encCodingState encBool
  have hb := ComputableInPolyTime.snd encCodingState encBool
  have hp := (ComputableInPolyTime.fst encCodingParams
    (encPair encCodingCounters (encPair encBits (encList encBits)))).comp hst
  have hrest := (ComputableInPolyTime.snd encCodingParams
    (encPair encCodingCounters (encPair encBits (encList encBits)))).comp hst
  have hc := (ComputableInPolyTime.fst encCodingCounters
    (encPair encBits (encList encBits))).comp hrest
  have hbufs := (ComputableInPolyTime.snd encCodingCounters
    (encPair encBits (encList encBits))).comp hrest
  have hr_buf := (ComputableInPolyTime.fst encBits (encList encBits)).comp hbufs
  have hsamples := (ComputableInPolyTime.snd encBits (encList encBits)).comp hbufs
  have hp1 := (ComputableInPolyTime.fst (encPair (encPair encBits encNat) (encPair encNat encNat))
    (encPair encBits encBits)).comp hp
  have hcode_A : ComputableInPolyTime (fun p : CodingState × Bool => p.1.1.1.1.1) encIn encBits :=
    (ComputableInPolyTime.fst encBits encNat).comp
      ((ComputableInPolyTime.fst (encPair encBits encNat) (encPair encNat encNat)).comp hp1)
  have hm : ComputableInPolyTime (fun p : CodingState × Bool => p.1.1.1.1.2) encIn encNat :=
    (ComputableInPolyTime.snd encBits encNat).comp
      ((ComputableInPolyTime.fst (encPair encBits encNat) (encPair encNat encNat)).comp hp1)
  have hℓn := (ComputableInPolyTime.snd (encPair encBits encNat) (encPair encNat encNat)).comp hp1
  have hℓ : ComputableInPolyTime (fun p : CodingState × Bool => p.1.1.1.2.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hℓn
  have hn : ComputableInPolyTime (fun p : CodingState × Bool => p.1.1.1.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hℓn
  have hc1 := (ComputableInPolyTime.fst (encPair (encPair encUnary encUnary)
    (encPair encUnary encUnary)) (encPair encUnary encUnary)).comp hc
  have hc2 := (ComputableInPolyTime.snd (encPair (encPair encUnary encUnary)
    (encPair encUnary encUnary)) (encPair encUnary encUnary)).comp hc
  have hm_u : ComputableInPolyTime (fun p : CodingState × Bool => p.1.2.1.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hℓ_u : ComputableInPolyTime (fun p : CodingState × Bool => p.1.2.1.1.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hpow_u : ComputableInPolyTime (fun p : CodingState × Bool => p.1.2.1.1.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hn_u : ComputableInPolyTime (fun p : CodingState × Bool => p.1.2.1.1.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hi_u : ComputableInPolyTime (fun p : CodingState × Bool => p.1.2.1.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hc2
  have hs_u : ComputableInPolyTime (fun p : CodingState × Bool => p.1.2.1.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hc2
  have hcm := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hm_u) hm
  have hcℓ := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hℓ_u) hℓ
  have hcn := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hn_u) hn
  have hbr1 : ComputableInPolyTime (fun p : CodingState × Bool =>
      (p.1.1, (((((p.1.2.1.1.1.1 + 1, p.1.2.1.1.1.2), (p.1.2.1.1.2.1, p.1.2.1.1.2.2)),
        (p.1.2.1.2.1, p.1.2.1.2.2)), (p.1.2.2.1, p.1.2.2.2))))) encIn encCodingState :=
    hp.prod ((((ComputableInPolyTime.unary_add' hm_u (ComputableInPolyTime.const 1)).prod hℓ_u).prod
      (hpow_u.prod hn_u)).prod (hi_u.prod hs_u) |>.prod (hr_buf.prod hsamples))
  have hbr2 : ComputableInPolyTime (fun p : CodingState × Bool =>
      (p.1.1, (((((p.1.2.1.1.1.1, p.1.2.1.1.1.2 + 1),
        (p.1.2.1.1.2.1 + p.1.2.1.1.2.1, p.1.2.1.1.2.2)),
        (p.1.2.1.2.1, p.1.2.1.2.2)), (p.1.2.2.1, p.1.2.2.2))))) encIn encCodingState :=
    hp.prod (((hm_u.prod (ComputableInPolyTime.unary_add' hℓ_u (ComputableInPolyTime.const 1))).prod
      ((ComputableInPolyTime.unary_add' hpow_u hpow_u).prod hn_u)).prod
      (hi_u.prod hs_u) |>.prod (hr_buf.prod hsamples))
  have hbr3 : ComputableInPolyTime (fun p : CodingState × Bool =>
      (p.1.1, (((((p.1.2.1.1.1.1, p.1.2.1.1.1.2), (p.1.2.1.1.2.1, p.1.2.1.1.2.2 + 1)),
        (p.1.2.1.2.1, p.1.2.1.2.2)), (p.1.2.2.1, p.1.2.2.2))))) encIn encCodingState :=
    hp.prod (((hm_u.prod hℓ_u).prod
      (hpow_u.prod (ComputableInPolyTime.unary_add' hn_u (ComputableInPolyTime.const 1)))).prod
      (hi_u.prod hs_u) |>.prod (hr_buf.prod hsamples))
  have hbit : ComputableInPolyTime (fun p : CodingState × Bool =>
      if p.2 then [true] else [false]) encIn encBits :=
    ComputableInPolyTime.ite' hb (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.const [false])
  have hr' : ComputableInPolyTime (fun p : CodingState × Bool =>
      p.1.2.2.1 ++ (if p.2 then [true] else [false])) encIn encBits :=
    ComputableInPolyTime.bitsAppend hr_buf hbit
  have hr'_len : ComputableInPolyTime (fun p : CodingState × Bool =>
      (p.1.2.2.1 ++ (if p.2 then [true] else [false])).length) encIn encUnary :=
    Decoder.unary.computableInPolyTime.comp hr'
  have hcr : ComputableInPolyTime (fun p : CodingState × Bool =>
      decide ((p.1.2.2.1 ++ (if p.2 then [true] else [false])).length < p.1.2.1.2.2))
      encIn encBool :=
    ComputableInPolyTime.unary_lt.comp (hr'_len.prod hs_u)
  have hbr4a : ComputableInPolyTime (fun p : CodingState × Bool =>
      (p.1.1, (((((p.1.2.1.1.1.1, p.1.2.1.1.1.2), (p.1.2.1.1.2.1, p.1.2.1.1.2.2)),
        (p.1.2.1.2.1, p.1.2.1.2.2)),
        (p.1.2.2.1 ++ (if p.2 then [true] else [false]), p.1.2.2.2))))) encIn encCodingState :=
    hp.prod ((((hm_u.prod hℓ_u).prod (hpow_u.prod hn_u)).prod (hi_u.prod hs_u)).prod
      (hr'.prod hsamples))
  have hm_u_bits : ComputableInPolyTime (fun p : CodingState × Bool => encUnary p.1.2.1.1.1.1)
      encIn encBits := hm_u.of_enc_eq fun _ => rfl
  have hframe_m : ComputableInPolyTime (fun p : CodingState × Bool =>
      frame (encUnary p.1.2.1.1.1.1)) encIn encBits :=
    computableInPolyTime_frame.comp hm_u_bits
  have hinp_bits : ComputableInPolyTime (fun p : CodingState × Bool =>
      frame (encUnary p.1.2.1.1.1.1) ++ (p.1.2.2.1 ++ (if p.2 then [true] else [false])))
      encIn encBits :=
    ComputableInPolyTime.bitsAppend hframe_m hr'
  have hsim : ComputableInPolyTime (fun p : CodingState × Bool =>
      Universal.universal (decodeDesc p.1.1.1.1.1,
        (frame (encUnary p.1.2.1.1.1.1) ++
          (p.1.2.2.1 ++ (if p.2 then [true] else [false]))).map eBit,
        p.1.2.1.2.2)) encIn eOut :=
    computableInPolyTime_universal.comp
      ((computableInPolyTime_decodeDesc.comp hcode_A).prod
        ((computableInPolyTime_map_eBit.comp hinp_bits).prod hs_u))
  have hsim1 := (ComputableInPolyTime.fst (encList encUnary) encBool).comp hsim
  have hsim2 := (ComputableInPolyTime.snd (encList encUnary) encBool).comp hsim
  have hout_bits : ComputableInPolyTime (fun p : CodingState × Bool =>
      (Universal.universal (decodeDesc p.1.1.1.1.1,
        (frame (encUnary p.1.2.1.1.1.1) ++
          (p.1.2.2.1 ++ (if p.2 then [true] else [false]))).map eBit,
        p.1.2.1.2.2)).1.map (· != 0)) encIn encBits :=
    computableInPolyTime_map_ne_zero.comp hsim1
  have hbr4b1 : ComputableInPolyTime (fun p : CodingState × Bool =>
      (p.1.1, (((((p.1.2.1.1.1.1, p.1.2.1.1.1.2), (p.1.2.1.1.2.1, p.1.2.1.1.2.2)),
        (p.1.2.1.2.1 + 1, 1)),
        ([], ((Universal.universal (decodeDesc p.1.1.1.1.1,
          (frame (encUnary p.1.2.1.1.1.1) ++
            (p.1.2.2.1 ++ (if p.2 then [true] else [false]))).map eBit,
          p.1.2.1.2.2)).1.map (· != 0)) :: p.1.2.2.2))))) encIn encCodingState :=
    hp.prod ((((hm_u.prod hℓ_u).prod (hpow_u.prod hn_u)).prod
      ((ComputableInPolyTime.unary_add' hi_u (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.const 1))).prod
      ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.cons' hout_bits hsamples)))
  have hbr4b2 : ComputableInPolyTime (fun p : CodingState × Bool =>
      (p.1.1, (((((p.1.2.1.1.1.1, p.1.2.1.1.1.2), (p.1.2.1.1.2.1, p.1.2.1.1.2.2)),
        (p.1.2.1.2.1, p.1.2.1.2.2 + p.1.2.1.2.2)),
        (p.1.2.2.1 ++ (if p.2 then [true] else [false]), p.1.2.2.2))))) encIn encCodingState :=
    hp.prod ((((hm_u.prod hℓ_u).prod (hpow_u.prod hn_u)).prod
      (hi_u.prod (ComputableInPolyTime.unary_add' hs_u hs_u))).prod (hr'.prod hsamples))
  exact ComputableInPolyTime.ite' hcm hbr1
    (ComputableInPolyTime.ite' hcℓ hbr2
      (ComputableInPolyTime.ite' hcn hbr3
        (ComputableInPolyTime.ite' hcr hbr4a
          (ComputableInPolyTime.ite' hsim2 hbr4b1 hbr4b2))))

private theorem computableInPolyTime_codingStepFn :
    ComputableInPolyTime codingStepFn encBits encBits := by
  have hid : ComputableInPolyTime (fun raw : List Bool => raw) encBits encBits :=
    ComputableInPolyTime.id'
  have hlen : ComputableInPolyTime (fun raw : List Bool => raw.length) encBits encUnary :=
    Decoder.unary.computableInPolyTime
  have hlen1 : ComputableInPolyTime (fun raw : List Bool => raw.length - 1) encBits encUnary :=
    ComputableInPolyTime.unary_sub.comp (hlen.prod (ComputableInPolyTime.const 1))
  have hb : ComputableInPolyTime (fun raw : List Bool => raw.getD (raw.length - 1) false)
      encBits encBool :=
    ComputableInPolyTime.bitsGetDWithInput hid hlen1 false
  have hbody : ComputableInPolyTime (fun raw : List Bool => raw.take (raw.length - 1))
      encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput hid hlen1
  have htag : ComputableInPolyTime (fun raw : List Bool => (raw.take (raw.length - 1)).getD 0 false)
      encBits encBool :=
    ComputableInPolyTime.bitsGetDWithInput hbody (ComputableInPolyTime.const 0) false
  have hpay : ComputableInPolyTime (fun raw : List Bool => (raw.take (raw.length - 1)).drop 1)
      encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput hbody (ComputableInPolyTime.const 1)
  have hst : ComputableInPolyTime
      (fun raw : List Bool => codingStateDecoder.decode ((raw.take (raw.length - 1)).drop 1))
      encBits encCodingState :=
    codingStateDecoder.computableInPolyTime.comp hpay
  have hhalts := computableInPolyTime_codingStateHalts.comp hst
  have hnext_st : ComputableInPolyTime (fun raw : List Bool =>
      encCodingState (codingStateNext
        (codingStateDecoder.decode ((raw.take (raw.length - 1)).drop 1))
        (raw.getD (raw.length - 1) false))) encBits encBits :=
    (computableInPolyTime_codingStateNext.comp (hst.prod hb)).of_enc_eq fun _ => rfl
  have hnext_tagged := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hnext_st
  have hpar := codingParamsDecoder.computableInPolyTime.comp hpay
  have hinit_st : ComputableInPolyTime (fun raw : List Bool =>
      encCodingState (initCodingState
        (codingParamsDecoder.decode ((raw.take (raw.length - 1)).drop 1)))) encBits encBits := by
    have hc0 : ComputableInPolyTime (fun _ : List Bool =>
        ((((0, 0), (1, 0)), (0, 1)) : CodingCounters)) encBits encCodingCounters :=
      ComputableInPolyTime.const _
    have hbuf0 : ComputableInPolyTime (fun _ : List Bool =>
        (([], []) : List Bool × List (List Bool))) encBits (encPair encBits (encList encBits)) :=
      ComputableInPolyTime.const _
    exact (hpar.prod (hc0.prod hbuf0)).of_enc_eq fun _ => rfl
  have hinit_tagged := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hinit_st
  exact ComputableInPolyTime.ite' htag
    (ComputableInPolyTime.ite' hhalts (ComputableInPolyTime.const []) hnext_tagged)
    hinit_tagged

private theorem computableInPolyTime_codingFinish :
    ComputableInPolyTime codingFinish encCodingState encBits := by
  have hp := ComputableInPolyTime.fst encCodingParams
    (encPair encCodingCounters (encPair encBits (encList encBits)))
  have hrest := ComputableInPolyTime.snd encCodingParams
    (encPair encCodingCounters (encPair encBits (encList encBits)))
  have hc := (ComputableInPolyTime.fst encCodingCounters
    (encPair encBits (encList encBits))).comp hrest
  have hbufs := (ComputableInPolyTime.snd encCodingCounters
    (encPair encBits (encList encBits))).comp hrest
  have hsamples : ComputableInPolyTime (fun st : CodingState => st.2.2.2)
      encCodingState (encList encBits) :=
    (ComputableInPolyTime.snd encBits (encList encBits)).comp hbufs
  have hc1 := (ComputableInPolyTime.fst (encPair (encPair encUnary encUnary)
    (encPair encUnary encUnary)) (encPair encUnary encUnary)).comp hc
  have hℓ_u : ComputableInPolyTime (fun st : CodingState => st.2.1.1.1.2) encCodingState encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have hn_u : ComputableInPolyTime (fun st : CodingState => st.2.1.1.2.2) encCodingState encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hc1)
  have huh := (ComputableInPolyTime.snd (encPair (encPair encBits encNat) (encPair encNat encNat))
    (encPair encBits encBits)).comp hp
  have hu : ComputableInPolyTime (fun st : CodingState => st.1.2.1) encCodingState encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp huh
  have hh : ComputableInPolyTime (fun st : CodingState => st.1.2.2) encCodingState encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp huh
  have hcode : ComputableInPolyTime (fun st : CodingState =>
      isolationCircuitCode st.2.1.1.2.2 st.1.2.1) encCodingState Boolean.encCode :=
    computableInPolyTime_isolationCircuitCode.comp (hn_u.prod hu)
  have htest : ComputableInPolyTime (fun p : CodingState × List Bool =>
      if decide (p.2.length = p.1.2.1.1.2.2) then
        if decide (32 * p.1.2.1.1.1.2 ≤ p.1.2.2.2.count p.2) then
          decide (evalCircuitOutputs (isolationCircuitCode p.1.2.1.1.2.2 p.1.1.2.1) p.2 =
            p.1.1.2.2)
        else false
      else false) (encPair encCodingState encBits) encBool := by
    have hp1 := ComputableInPolyTime.fst encCodingState encBits
    have hy := ComputableInPolyTime.snd encCodingState encBits
    have hylen := Decoder.unary.computableInPolyTime.comp hy
    have hc1 := ComputableInPolyTime.decide_eq' hylen (hn_u.comp hp1)
    have h32 := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 32).prod (hℓ_u.comp hp1))
    have hcnt := ComputableInPolyTime.countWithInput (hsamples.comp hp1) hy
    have hc2 := ComputableInPolyTime.unary_le' h32 hcnt
    have heval := computableInPolyTime_evalCircuitOutputs (hcode.comp hp1) hy
    have hc3 := ComputableInPolyTime.decide_eq' heval (hh.comp hp1)
    exact ComputableInPolyTime.ite' hc1
      (ComputableInPolyTime.ite' hc2 hc3 (ComputableInPolyTime.const false))
      (ComputableInPolyTime.const false)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (st : CodingState) (y : List Bool) =>
      if decide (y.length = st.2.1.1.2.2) then
        if decide (32 * st.2.1.1.1.2 ≤ st.2.2.2.count y) then
          decide (evalCircuitOutputs (isolationCircuitCode st.2.1.1.2.2 st.1.2.1) y = st.1.2.2)
        else false
      else false) hsamples htest
  exact (ComputableInPolyTime.optionGetD encBits).comp
    (hfind.prod (ComputableInPolyTime.const []))

private theorem computableInPolyTime_codingFinFn :
    ComputableInPolyTime codingFinFn encBits encBits := by
  have hid : ComputableInPolyTime (fun raw : List Bool => raw) encBits encBits :=
    ComputableInPolyTime.id'
  have hlen1 : ComputableInPolyTime (fun raw : List Bool => raw.length - 1) encBits encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (Decoder.unary.computableInPolyTime.prod (ComputableInPolyTime.const 1))
  have hbody := ComputableInPolyTime.bitsTakeWithInput hid hlen1
  have hpay := ComputableInPolyTime.bitsDropWithInput hbody (ComputableInPolyTime.const 1)
  exact computableInPolyTime_codingFinish.comp (codingStateDecoder.computableInPolyTime.comp hpay)

/-! ### Universal Coding Decoder and Polynomial-Time Randomized Encoder -/

/-- One fixed universal streaming decoder compiled from `(codingStepFn, codingFinFn)`. -/
noncomputable def codingDecoderDesc : Desc :=
  (exists_streamUntilBlank_desc computableInPolyTime_codingStepFn
    computableInPolyTime_codingFinFn).choose

/-- Polynomial time constant for `codingDecoderDesc`. -/
noncomputable def codingDecC : ℕ :=
  (exists_streamUntilBlank_desc computableInPolyTime_codingStepFn
    computableInPolyTime_codingFinFn).choose_spec.choose

/-- Polynomial time degree for `codingDecoderDesc`. -/
noncomputable def codingDecD : ℕ :=
  (exists_streamUntilBlank_desc computableInPolyTime_codingStepFn
    computableInPolyTime_codingFinFn).choose_spec.choose_spec.choose

theorem codingDecC_pos : 1 ≤ codingDecC :=
  (exists_streamUntilBlank_desc computableInPolyTime_codingStepFn
    computableInPolyTime_codingFinFn).choose_spec.choose_spec.choose_spec.1

theorem codingDecD_pos : 1 ≤ codingDecD :=
  (exists_streamUntilBlank_desc computableInPolyTime_codingStepFn
    computableInPolyTime_codingFinFn).choose_spec.choose_spec.choose_spec.2.1

private theorem codingDecoder_spec :
    ∀ (w r : List Bool) (R M : ℕ) (st : ℕ → List Bool),
      st 0 = w →
      ∀ (hR_lt : R < r.length),
      (∀ j (hj : j < R),
        st (j + 1) = codingStepFn (st j ++ [r[j]'(by omega)]) ∧ st (j + 1) ≠ []) →
      codingStepFn (st R ++ [r[R]'hR_lt]) = [] →
      (∀ j ≤ R, (st j).length ≤ M) →
      ∀ T : ℕ, codingDecC * (R + 1) * (M + 1) ^ codingDecD ≤ T →
        universalRTMRunFor (frame (eDesc codingDecoderDesc) ++ w) T r =
          some (codingFinFn (st R ++ [r[R]'hR_lt])) :=
  (exists_streamUntilBlank_desc computableInPolyTime_codingStepFn
    computableInPolyTime_codingFinFn).choose_spec.choose_spec.choose_spec.2.2

/-- Canonical integer exponent `ℓ = max 1 ⌈log₂ ⌈1 / δ⌉⌉` so that `2^{-ℓ} ≤ δ` and `1 ≤ ℓ`. -/
noncomputable def codingProbExp (δ : ℝ) : ℕ := max 1 (Nat.clog 2 ⌈1 / δ⌉₊)

theorem codingProbExp_pos (δ : ℝ) : 1 ≤ codingProbExp δ := le_max_left _ _

theorem codingProbExp_le {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) (h : ⌈1 / δ⌉₊ ≤ 2 ^ k) :
    codingProbExp δ ≤ k :=
  max_le hk (Nat.clog_le_of_le_pow h)

theorem codingProbExp_two_pow_neg (e : ℕ) (he : 1 ≤ e) :
    codingProbExp ((2 : ℝ) ^ (-(e : ℤ))) = e := by
  unfold codingProbExp
  have h1 : 1 / (2 : ℝ) ^ (-(e : ℤ)) = ((2 ^ e : ℕ) : ℝ) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_inv]; push_cast; rfl
  rw [h1, Nat.ceil_natCast, Nat.clog_pow 2 e (by omega)]
  exact max_eq_right he

theorem two_pow_neg_codingProbExp_le {δ : ℝ} (hδ : 0 < δ) :
    (2 : ℝ) ^ (-(codingProbExp δ : ℤ)) ≤ δ := by
  have h1 : (⌈1 / δ⌉₊ : ℕ) ≤ 2 ^ codingProbExp δ := by
    calc ⌈1 / δ⌉₊ ≤ 2 ^ Nat.clog 2 ⌈1 / δ⌉₊ := Nat.le_pow_clog (by omega) _
      _ ≤ 2 ^ codingProbExp δ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h2 : (1 / δ : ℝ) ≤ (2 : ℝ) ^ codingProbExp δ := by
    calc (1 / δ : ℝ) ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((2 ^ codingProbExp δ : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ codingProbExp δ := by push_cast; rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ codingProbExp δ := by positivity
  rw [zpow_neg, zpow_natCast, ← one_div, div_le_iff₀ hpos]
  have hmul := (div_le_iff₀ hδ).mp h2
  linarith

/-- Program emitted by the coding theorem for parameters `(code_A, m, ℓ, n, u, h)`. -/
noncomputable def codingProgram (code_A : List Bool) (m ℓ n : ℕ) (u h : List Bool) : List Bool :=
  frame (eDesc codingDecoderDesc) ++ (false :: encCodingParams (((code_A, m), (ℓ, n)), (u, h)))

/-- Deterministic assembly of the coding program from `(((code_A, m), ℓ), x)` and seed `u`. -/
noncomputable def codingEncoderDet (inp : (((List Bool × ℕ) × ℕ) × List Bool) × List Bool) :
    List Bool :=
  let code_A := inp.1.1.1.1
  let m := inp.1.1.1.2
  let ℓ := inp.1.1.2
  let x := inp.1.2
  let u := inp.2
  let h := evalCircuitOutputs (isolationCircuitCode x.length u) x
  codingProgram code_A m ℓ x.length u h

/-- **Efficient randomized coding encoder**: given `(((code_A, m), ℓ), x)` (with `m` in binary,
`ℓ` in unary, and NO running-time bound `T(m)`), samples `u ~ {0, 1}^{isoSeedLenPow2 |x| ℓ}` and
outputs `codingProgram code_A m ℓ |x| u (H_u(x))`. -/
noncomputable def codingEncoder (inp : ((List Bool × ℕ) × ℕ) × List Bool) :
    ProbComp (List Bool) :=
  (fun u => codingEncoderDet (inp, u)) <$>
    BitString.sampleList (isoSeedLenPow2 inp.2.length inp.1.2)

/-- Input encoding for `codingEncoder`: `code_A` raw, `m` binary, `ℓ` unary (`≈ log(1/δ)`),
`x` raw — length is `O(|code_A| + log m + ℓ + |x|)`. -/
abbrev encCodingEncoderInput : (((List Bool × ℕ) × ℕ) × List Bool) ↪ List Bool :=
  encPair (encPair (encPair encBits encNat) encUnary) encBits

/-- `codingEncoder` runs in randomized polynomial time `poly(|code_A|, log m, |x|, ℓ)`. -/
theorem isPPTOn_codingEncoder :
    IsPPTOn encCodingEncoderInput encBits codingEncoder := by
  have hx : ComputableInPolyTime (fun a : ((List Bool × ℕ) × ℕ) × List Bool => a.2)
      encCodingEncoderInput encBits :=
    ComputableInPolyTime.snd (encPair (encPair encBits encNat) encUnary) encBits
  have hx_len : ComputableInPolyTime (fun a : ((List Bool × ℕ) × ℕ) × List Bool => a.2.length)
      encCodingEncoderInput encUnary :=
    Decoder.unary.computableInPolyTime.comp hx
  have hℓ : ComputableInPolyTime (fun a : ((List Bool × ℕ) × ℕ) × List Bool => a.1.2)
      encCodingEncoderInput encUnary :=
    (ComputableInPolyTime.snd (encPair encBits encNat) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encPair encBits encNat) encUnary) encBits)
  have hcount : ComputableInPolyTime
      (fun a : ((List Bool × ℕ) × ℕ) × List Bool => isoSeedLenPow2 a.2.length a.1.2)
      encCodingEncoderInput encUnary :=
    computableInPolyTime_isoSeedLenPow2.comp (hx_len.prod hℓ)
  have hdet : ComputableInPolyTime codingEncoderDet
      (encPair encCodingEncoderInput encBits) encBits := by
    let encIn := encPair encCodingEncoderInput encBits
    have ha := ComputableInPolyTime.fst encCodingEncoderInput encBits
    have hu := ComputableInPolyTime.snd encCodingEncoderInput encBits
    have ha1 := (ComputableInPolyTime.fst (encPair (encPair encBits encNat) encUnary)
      encBits).comp ha
    have hcm := (ComputableInPolyTime.fst (encPair encBits encNat) encUnary).comp ha1
    have hℓ_u := (ComputableInPolyTime.snd (encPair encBits encNat) encUnary).comp ha1
    have hx' := (ComputableInPolyTime.snd (encPair (encPair encBits encNat) encUnary)
      encBits).comp ha
    have hx_len' := Decoder.unary.computableInPolyTime.comp hx'
    have hℓ_bin := computableInPolyTime_unaryToBinary.comp hℓ_u
    have hn_bin := computableInPolyTime_unaryToBinary.comp hx_len'
    have hcirc := computableInPolyTime_isolationCircuitCode.comp (hx_len'.prod hu)
    have hh := computableInPolyTime_evalCircuitOutputs hcirc hx'
    have hpar : ComputableInPolyTime (fun p : (((List Bool × ℕ) × ℕ) × List Bool) × List Bool =>
        encCodingParams
          (((p.1.1.1.1, p.1.1.1.2), (p.1.1.2, p.1.2.length)),
            (p.2, evalCircuitOutputs (isolationCircuitCode p.1.2.length p.2) p.1.2)))
        encIn encBits :=
      ((hcm.prod (hℓ_bin.prod hn_bin)).prod (hu.prod hh)).of_enc_eq fun _ => rfl
    have htagged := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hpar
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.const (frame (eDesc codingDecoderDesc))) htagged
  exact IsPPTOn.of_seeded hcount hdet

/-! ### Prefix-Coupled Doubling Search and Trace Analysis -/

/-- Whether simulating `d` on `1^m` with `2^e` prefix coins halts within `2^e` steps. -/
def trialHaltedAt (d : Desc) (m : ℕ) (c : List Bool) (e : ℕ) : Bool :=
  (Universal.universal (d, (frame (encUnary m) ++ c.take (2 ^ e)).map eBit, 2 ^ e)).2

/-- Smallest exponent `e ≤ K` at which `trialHaltedAt d m c e` holds, defaulting to `K`. -/
def trialStopExp (d : Desc) (m K : ℕ) (c : List Bool) : ℕ :=
  ((List.range (K + 1)).find? (trialHaltedAt d m c)).getD K

/-- Stopping time `2 ^ trialStopExp d m K c` of one doubling-search sampler trial. -/
def trialStopTime (d : Desc) (m K : ℕ) (c : List Bool) : ℕ :=
  2 ^ trialStopExp d m K c

/-- Output bit string produced by one doubling-search sampler trial at `trialStopTime`. -/
def trialStopOut (d : Desc) (m K : ℕ) (c : List Bool) : List Bool :=
  (Universal.universal (d, (frame (encUnary m) ++ c.take (trialStopTime d m K c)).map eBit,
    trialStopTime d m K c)).1.map (· != 0)

theorem trialStopExp_le (d : Desc) (m K : ℕ) (c : List Bool) :
    trialStopExp d m K c ≤ K := by
  unfold trialStopExp
  cases h : (List.range (K + 1)).find? (trialHaltedAt d m c) with
  | none => simp
  | some e =>
    have hmem := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hmem
    simp; omega

theorem trialStopTime_le (d : Desc) (m K : ℕ) (c : List Bool) :
    trialStopTime d m K c ≤ 2 ^ K :=
  Nat.pow_le_pow_right (by omega) (trialStopExp_le d m K c)

private lemma trialHaltedAt_of_lt_stopExp {d : Desc} {m K : ℕ} {c : List Bool} {e : ℕ}
    (he : e < trialStopExp d m K c) : trialHaltedAt d m c e = false := by
  unfold trialStopExp at he
  cases h : (List.range (K + 1)).find? (trialHaltedAt d m c) with
  | none =>
    rw [h] at he
    simp only [Option.getD_none] at he
    have hfalse := List.find?_eq_none.mp h e (List.mem_range.mpr (by omega))
    simpa using hfalse
  | some e₀ =>
    rw [h] at he
    simp only [Option.getD_some] at he
    obtain ⟨_, as, bs, hrange, hnot⟩ := List.find?_eq_some_iff_append.mp h
    have he₀_lt : e₀ < K + 1 := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have has_len : as.length = e₀ := by
      have hlt : as.length < K + 1 := by
        have := congrArg List.length hrange
        simp only [List.length_range, List.length_append, List.length_cons] at this
        omega
      have hidx : (List.range (K + 1))[as.length]? = some e₀ := by
        rw [hrange, List.getElem?_append_right le_rfl]
        simp
      rw [List.getElem?_range hlt] at hidx
      exact Option.some.inj hidx
    have he_eq : as[e]'(by omega) = e := by
      have h1 : (List.range (K + 1))[e]? = some e := List.getElem?_range (by omega)
      rw [hrange, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    have he_mem : e ∈ as := by
      rw [← he_eq]
      exact List.getElem_mem _
    exact by simpa using hnot e he_mem

private lemma trialHaltedAt_stopExp {d : Desc} {m K : ℕ} {c : List Bool}
    (hK : trialHaltedAt d m c K = true) :
    trialHaltedAt d m c (trialStopExp d m K c) = true := by
  unfold trialStopExp
  cases h : (List.range (K + 1)).find? (trialHaltedAt d m c) with
  | none => simpa using hK
  | some e => simpa using List.find?_some h

theorem trialStop_prefix (d : Desc) (m K : ℕ) (c c' : List Bool)
    (_hc : c.length = 2 ^ K) (_hc' : c'.length = 2 ^ K)
    (htake : c'.take (trialStopTime d m K c) = c.take (trialStopTime d m K c)) :
    trialStopTime d m K c' = trialStopTime d m K c ∧
    trialStopOut d m K c' = trialStopOut d m K c := by
  set e₀ := trialStopExp d m K c
  have heq_lt : ∀ e ≤ e₀, trialHaltedAt d m c' e = trialHaltedAt d m c e := by
    intro e he
    have hpow : 2 ^ e ≤ 2 ^ e₀ := Nat.pow_le_pow_right (by omega) he
    have ht : c'.take (2 ^ e) = c.take (2 ^ e) := by
      have := congrArg (List.take (2 ^ e)) htake
      simpa [trialStopTime, e₀, List.take_take, Nat.min_eq_left hpow] using this
    simp [trialHaltedAt, ht]
  have hexp : trialStopExp d m K c' = e₀ := by
    unfold trialStopExp
    cases h : (List.range (K + 1)).find? (trialHaltedAt d m c) with
    | none =>
      have he₀K : e₀ = K := by simp [e₀, trialStopExp, h]
      have hnone : (List.range (K + 1)).find? (trialHaltedAt d m c') = none := by
        rw [List.find?_eq_none]
        intro e he
        have heK : e ≤ e₀ := by rw [he₀K]; have := List.mem_range.mp he; omega
        rw [heq_lt e heK]
        exact List.find?_eq_none.mp h e he
      simp [hnone, he₀K]
    | some e₁ =>
      have he₀_eq : e₀ = e₁ := by simp [e₀, trialStopExp, h]
      have hsome : (List.range (K + 1)).find? (trialHaltedAt d m c') = some e₁ := by
        rw [List.find?_eq_some_iff_append]
        obtain ⟨h1, as, bs, hrange, hnot⟩ := List.find?_eq_some_iff_append.mp h
        refine ⟨by rw [heq_lt e₁ (by omega)]; exact h1, as, bs, hrange, fun a ha => ?_⟩
        have he₁_lt : e₁ < K + 1 := List.mem_range.mp (List.mem_of_find?_eq_some h)
        have has_len : as.length = e₁ := by
          have hlt : as.length < K + 1 := by
            have := congrArg List.length hrange
            simp only [List.length_range, List.length_append, List.length_cons] at this
            omega
          have hidx : (List.range (K + 1))[as.length]? = some e₁ := by
            rw [hrange, List.getElem?_append_right le_rfl]; simp
          rw [List.getElem?_range hlt] at hidx
          exact Option.some.inj hidx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        have h1' : (List.range (K + 1))[i]? = some i := List.getElem?_range (by omega)
        rw [hrange, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at h1'
        have has_i : as[i] = i := Option.some.inj h1'
        rw [heq_lt as[i] (by omega)]
        exact hnot as[i] ha
      simp [hsome, he₀_eq]
  have htime : trialStopTime d m K c' = trialStopTime d m K c := by
    simp [trialStopTime, hexp, e₀]
  refine ⟨htime, ?_⟩
  simp only [trialStopOut, htime, htake]

theorem trialStop_ptm_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (m T : ℕ)
    (hhalt : ∀ final ∈ (ProbComp.eval
      (M.runClosedConfigFrom T (M.initialConfig (encUnary m)))).support, final.tapes.state = none)
    (c : List Bool) (hc : c.length = 2 ^ Nat.clog 2 (3 * m + 4 + T)) :
    trialHaltedAt (ptmToFramedDesc M) m c (Nat.clog 2 (3 * m + 4 + T)) = true ∧
    trialStopOut (ptmToFramedDesc M) m (Nat.clog 2 (3 * m + 4 + T)) c =
      M.runClosedCoins (c.take T) (encUnary m) := by
  set K := Nat.clog 2 (3 * m + 4 + T)
  set S := 2 ^ K
  have hS_ge : 3 * m + 4 + T ≤ S := Nat.le_pow_clog (by omega) _
  have hT_le : T ≤ c.length := by omega
  have hrun0 := runFrom_ptmToFramedTM M (encUnary m) c hT_le
  have hlen_u : (encUnary m).length = m := by simp
  rw [hlen_u] at hrun0
  have hptm_halt : (M.runClosedConfigFromCoins (c.take T)
      (M.initialConfig (encUnary m))).tapes.state = none := by
    have hmem := M.runClosedConfigFromCoins_mem_support (c.take T) (M.initialConfig (encUnary m))
    rw [List.length_take, Nat.min_eq_left hT_le] at hmem
    exact hhalt _ hmem
  have hbase_halt : ((ptmToFramedTM M).runFrom
      ((ptmToFramedTM M).initCfg (frame (encUnary m) ++ c)) (3 * m + 4 + T)).state.isNone =
      true := by
    rw [hrun0.2, hptm_halt]; rfl
  have hbase_out : ((ptmToFramedTM M).runFrom
      ((ptmToFramedTM M).initCfg (frame (encUnary m) ++ c)) (3 * m + 4 + T)).output =
      M.runClosedCoins (c.take T) (encUnary m) := hrun0.1
  have hrunS : (ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg (frame (encUnary m) ++ c)) S =
      (ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg (frame (encUnary m) ++ c))
        (3 * m + 4 + T) :=
    MultiTapeTM.runFrom_eq_of_halt _ _ hS_ge (by simpa using hbase_halt)
  have hsimS : Universal.universal
      (ptmToFramedDesc M, (frame (encUnary m) ++ c).map eBit, S) =
      ((M.runClosedCoins (c.take T) (encUnary m)).map eBit, true) := by
    change Universal.simulate (ptmToFramedDesc M) ((frame (encUnary m) ++ c).map eBit) S = _
    rw [simulate_ptmToFramedDesc, hrunS, hbase_out, hbase_halt]
  have htakeS : c.take S = c := List.take_of_length_le (by omega)
  have hK : trialHaltedAt (ptmToFramedDesc M) m c K = true := by
    change (Universal.universal
      (ptmToFramedDesc M, (frame (encUnary m) ++ c.take S).map eBit, S)).2 = true
    rw [htakeS, hsimS]
  refine ⟨hK, ?_⟩
  set t₀ := trialStopTime (ptmToFramedDesc M) m K c
  have ht₀_le : t₀ ≤ S := trialStopTime_le _ _ _ _
  have htake_inp :
      ((frame (encUnary m) ++ c.take t₀).map eBit).take (t₀ + 1) =
      ((frame (encUnary m) ++ c).map eBit).take (t₀ + 1) := by
    rw [← List.map_take, ← List.map_take]
    congr 1
    rw [List.take_append, List.take_append]
    have hfl : 1 ≤ (frame (encUnary m)).length := by rw [length_frame]; omega
    have hsub : t₀ + 1 - (frame (encUnary m)).length ≤ t₀ := by omega
    rw [List.take_take, Nat.min_eq_left hsub]
  have heq_t₀ : Universal.universal
      (ptmToFramedDesc M, (frame (encUnary m) ++ c.take t₀).map eBit, t₀) =
      Universal.universal (ptmToFramedDesc M, (frame (encUnary m) ++ c).map eBit, t₀) :=
    simulate_eq_of_take_eq _ htake_inp
  have hhalt_t₀ : (Universal.universal
      (ptmToFramedDesc M, (frame (encUnary m) ++ c).map eBit, t₀)).2 = true := by
    rw [← heq_t₀]
    exact trialHaltedAt_stopExp hK
  have heq_S : Universal.universal
      (ptmToFramedDesc M, (frame (encUnary m) ++ c).map eBit, t₀) =
      Universal.universal (ptmToFramedDesc M, (frame (encUnary m) ++ c).map eBit, S) :=
    (simulate_eq_of_halted ht₀_le hhalt_t₀).symm
  unfold trialStopOut
  rw [heq_t₀, heq_S, hsimS, map_ne_zero_map_eBit]

/-! ### State Size Bounds and Full Trace Theorem for `codingStepFn` -/

private lemma length_encList_bits_le (L : List (List Bool)) (B : ℕ)
    (hB : ∀ y ∈ L, y.length ≤ B) :
    (encList encBits L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
    have hy : y.length ≤ B := hB y (by simp)
    have hys : (encList encBits ys).length ≤ ys.length * (2 * B + 1) :=
      ih fun z hz => hB z (by simp [hz])
    have hmul : (ys.length + 1) * (2 * B + 1) = ys.length * (2 * B + 1) + (2 * B + 1) := by ring
    omega

private lemma length_encCodingState_le (st : CodingState)
    (P m ℓ pow_m n t S : ℕ)
    (hP : (encCodingParams st.1).length ≤ P)
    (hm : st.2.1.1.1.1 ≤ m) (hℓ : st.2.1.1.1.2 ≤ ℓ)
    (hpow : st.2.1.1.2.1 ≤ pow_m) (hn : st.2.1.1.2.2 ≤ n)
    (hi : st.2.1.2.1 ≤ t) (hs : st.2.1.2.2 ≤ S)
    (hr : st.2.2.1.length ≤ S)
    (hsl : st.2.2.2.length ≤ t)
    (hsy : ∀ y ∈ st.2.2.2, y.length ≤ S) :
    (true :: encCodingState st).length ≤
      2 * P + 16 * (m + ℓ + pow_m + n + t + S) + 2 * S + t * (2 * S + 1) + 50 := by
  have hsamples := length_encList_bits_le st.2.2.2 S hsy
  have hsamples' : (encList encBits st.2.2.2).length ≤ t * (2 * S + 1) :=
    hsamples.trans (Nat.mul_le_mul_right _ hsl)
  have hinner : (encPair encCodingCounters (encPair encBits (encList encBits)) st.2).length ≤
      16 * (m + ℓ + pow_m + n + t + S) + 2 * S + t * (2 * S + 1) + 45 := by
    simp only [encCodingCounters, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply]
    omega
  rw [List.length_cons]
  change (encPair encCodingParams
    (encPair encCodingCounters (encPair encBits (encList encBits))) st).length + 1 ≤ _
  rw [length_encPair]
  omega

private lemma codingStepFn_init (params : CodingParams) (b : Bool) :
    codingStepFn ((false :: encCodingParams params) ++ [b]) =
      true :: encCodingState (initCodingState params) := by
  unfold codingStepFn
  dsimp only
  have hlen : ((false :: encCodingParams params) ++ [b]).length - 1 =
      (false :: encCodingParams params).length := by
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [hlen, List.take_left]
  simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons,
    List.drop_zero, codingParamsDecoder.decode_enc]

private lemma codingStepFn_state (st : CodingState) (b : Bool) :
    codingStepFn ((true :: encCodingState st) ++ [b]) =
      if codingStateHalts st then []
      else true :: encCodingState (codingStateNext st b) := by
  unfold codingStepFn
  dsimp only
  have hlen : ((true :: encCodingState st) ++ [b]).length - 1 =
      (true :: encCodingState st).length := by
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have hget : ((true :: encCodingState st) ++ [b]).getD
      ((true :: encCodingState st).length) false = b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  rw [hlen, hget, List.take_left]
  simp only [List.getD_cons_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
    codingStateDecoder.decode_enc]

private lemma codingFinFn_state (st : CodingState) (b : Bool) :
    codingFinFn ((true :: encCodingState st) ++ [b]) = codingFinish st := by
  unfold codingFinFn
  dsimp only
  have hlen : ((true :: encCodingState st) ++ [b]).length - 1 =
      (true :: encCodingState st).length := by
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [hlen, List.take_left]
  simp only [List.drop_succ_cons, List.drop_zero, codingStateDecoder.decode_enc]

/-- One doubling-search trial trace for the `Nat.rec` state sequence of `codingStepFn`. -/
private lemma coding_trial_trace (params : CodingParams)
    (r : List Bool) (M_max : ℕ)
    (K : ℕ) (hK_halt : ∀ c : List Bool, c.length = 2 ^ K →
      trialHaltedAt (decodeDesc params.1.1.1) params.1.1.2 c K = true)
    (st : ℕ → List Bool)
    (hst_rec : ∀ j (hj : j < r.length), st (j + 1) = codingStepFn (st j ++ [r[j]'hj]))
    (pos i_u : ℕ) (samples : List (List Bool))
    (hpos : pos + 2 ^ K ≤ r.length)
    (hi_lt : i_u < 64 * 2 ^ params.1.2.1 * params.1.2.1)
    (hst_pos : st pos = true :: encCodingState
      (params, (((((params.1.1.2, params.1.2.1), (2 ^ params.1.2.1, params.1.2.2)),
        (i_u, 1)), ([], samples)))))
    (hlen_bound : ∀ s_u (r_buf : List Bool), s_u ≤ 2 ^ K → r_buf.length ≤ 2 ^ K →
      (true :: encCodingState
        (params, (((((params.1.1.2, params.1.2.1), (2 ^ params.1.2.1, params.1.2.2)),
          (i_u, s_u)), (r_buf, samples))))).length ≤ M_max) :
    let d := decodeDesc params.1.1.1
    let m := params.1.1.2
    let c := (r.drop pos).take (2 ^ K)
    let k_stop := trialStopTime d m K c
    let y_out := trialStopOut d m K c
    st (pos + k_stop) = true :: encCodingState
      (params, (((((m, params.1.2.1), (2 ^ params.1.2.1, params.1.2.2)),
        (i_u + 1, 1)), ([], y_out :: samples)))) ∧
    (∀ j, pos ≤ j → j < pos + k_stop → st (j + 1) ≠ [] ∧ (st j).length ≤ M_max) := by
  set d := decodeDesc params.1.1.1
  set m := params.1.1.2
  set ℓ := params.1.2.1
  set n := params.1.2.2
  set S := 2 ^ K
  set c := (r.drop pos).take S
  set e₀ := trialStopExp d m K c
  have hS_pos : 1 ≤ S := Nat.one_le_two_pow
  have hc_len : c.length = S := by
    simp only [c, List.length_take, List.length_drop]; omega
  have he₀_le : e₀ ≤ K := trialStopExp_le d m K c
  have hpow_e₀ : 2 ^ e₀ ≤ S := Nat.pow_le_pow_right (by omega) he₀_le
  have hnot_halt : ∀ (s_u : ℕ) (r_buf : List Bool),
      codingStateHalts (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, s_u)), (r_buf, samples)))) =
        false := by
    intro s_u r_buf
    unfold codingStateHalts
    have h4 : ¬ 64 * 2 ^ ℓ * ℓ ≤ i_u := by omega
    simp [h4]
  have hbit_eq : ∀ b : Bool, (if b then [true] else [false]) = [b] := fun b => by cases b <;> rfl
  have hc_get : ∀ j (hj : j < S), r[pos + j]'(by omega) = c[j]'(by omega) := by
    intro j hj
    simp only [c, List.getElem_take, List.getElem_drop]
  -- Helper: evaluate `codingStateNext` in Phase 1 cleanly without unfolding `Universal.universal`.
  have hnext_append : ∀ (s_u : ℕ) (r_buf : List Bool) (b : Bool),
      (r_buf ++ [b]).length < s_u →
      codingStateNext (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, s_u)), (r_buf, samples)))) b =
        (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, s_u)), (r_buf ++ [b], samples)))) := by
    intro s_u r_buf b hlt
    unfold codingStateNext
    dsimp only
    simp only [m, ℓ, n, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte, hbit_eq,
      decide_eq_true hlt]
  have hnext_sim : ∀ (s_u : ℕ) (r_buf : List Bool) (b : Bool),
      ¬ (r_buf ++ [b]).length < s_u →
      codingStateNext (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, s_u)), (r_buf, samples)))) b =
        let sim := Universal.universal (d, (frame (encUnary m) ++ (r_buf ++ [b])).map eBit, s_u)
        if sim.2 then
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u + 1, 1)),
            ([], (sim.1.map (· != 0)) :: samples))))
        else
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, s_u + s_u)), (r_buf ++ [b], samples)))) := by
    intro s_u r_buf b hnlt
    unfold codingStateNext
    dsimp only
    simp only [m, ℓ, n, d, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte, hbit_eq,
      decide_eq_false hnlt]
  -- Fill helper: advance `2 ^ e - L` steps from `(2 ^ e, c.take L)` at `pos + L`.
  have hfill : ∀ (e : ℕ) (he : e ≤ e₀) (L : ℕ) (hL : L < 2 ^ e),
      st (pos + L) = true :: encCodingState
        (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, 2 ^ e)), (c.take L, samples)))) →
      (∀ t (ht : t < 2 ^ e - L),
        st (pos + L + t) = true :: encCodingState
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, 2 ^ e)), (c.take (L + t), samples)))) ∧
        (t + 1 < 2 ^ e - L → st (pos + L + t + 1) ≠ [])) := by
    intro e he L hL hstL t ht
    induction t with
    | zero =>
      refine ⟨by simpa using hstL, fun _ => ?_⟩
      have hlt_r : pos + L < r.length := by
        have : 2 ^ e ≤ S := Nat.pow_le_pow_right (by omega) (he.trans he₀_le); omega
      rw [hst_rec (pos + L) hlt_r, hstL, codingStepFn_state, hnot_halt]
      simp
    | succ t ih =>
      obtain ⟨hprev, _⟩ := ih (by omega)
      have hpow_le : 2 ^ e ≤ S := Nat.pow_le_pow_right (by omega) (he.trans he₀_le)
      have hlt_r : pos + L + t < r.length := by omega
      have htake_len : (c.take (L + t) ++ [r[pos + L + t]'hlt_r]).length < 2 ^ e := by
        simp only [List.length_append, List.length_take, List.length_singleton, hc_len]
        omega
      have htake_eq : c.take (L + t) ++ [r[pos + L + t]'hlt_r] = c.take (L + (t + 1)) := by
        have hr_eq : r[pos + L + t]'hlt_r = c[L + t]'(by omega) := by
          simpa only [Nat.add_assoc] using hc_get (L + t) (by omega)
        rw [hr_eq, show L + (t + 1) = (L + t) + 1 by omega,
          List.take_succ_eq_append_getElem (by omega)]
      have hstep : st (pos + L + (t + 1)) = true :: encCodingState
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, 2 ^ e)), (c.take (L + (t + 1)), samples)))) := by
        rw [show pos + L + (t + 1) = (pos + L + t) + 1 by omega, hst_rec _ hlt_r, hprev,
          codingStepFn_state, hnot_halt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hnext_append _ _ _ htake_len, htake_eq]
      refine ⟨hstep, fun _ => ?_⟩
      have hlt_r' : pos + L + (t + 1) < r.length := by omega
      rw [hst_rec _ hlt_r', hstep, codingStepFn_state, hnot_halt]
      simp
  -- Reach `pos + 2 ^ e` with `(2 ^ (e + 1), c.take (2 ^ e))` for every `e < e₀`.
  have hreach_lt : ∀ e (he : e < e₀),
      st (pos + 2 ^ e) = true :: encCodingState
        (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, 2 ^ (e + 1))), (c.take (2 ^ e), samples)))) ∧
      (∀ j, pos ≤ j → j < pos + 2 ^ e → st (j + 1) ≠ [] ∧ (st j).length ≤ M_max) := by
    intro e
    induction e with
    | zero =>
      intro he0
      have hlt_r : pos < r.length := by omega
      have htake1 : ([] : List Bool) ++ [r[pos]'hlt_r] = c.take 1 := by
        have hr0 : r[pos]'hlt_r = c[0]'(by omega) := by simpa using hc_get 0 (by omega)
        rw [List.nil_append, hr0, List.take_succ_eq_append_getElem (by omega)]; simp
      have hsim_f : (Universal.universal
          (d, (frame (encUnary m) ++ c.take 1).map eBit, 1)).2 = false := by
        simpa only [trialHaltedAt, pow_zero] using trialHaltedAt_of_lt_stopExp he0
      have hstep : st (pos + 1) = true :: encCodingState
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, 2)), (c.take 1, samples)))) := by
        rw [hst_rec pos hlt_r, hst_pos, codingStepFn_state, hnot_halt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hnext_sim 1 [] (r[pos]'hlt_r) (by simp), htake1]
        dsimp only
        rw [hsim_f]
        rfl
      refine ⟨by simpa using hstep, fun j hj1 hj2 => ?_⟩
      have hjeq : j = pos := by omega
      subst hjeq
      exact ⟨by rw [hstep]; simp, by rw [hst_pos]; exact hlen_bound 1 [] hS_pos (by simp)⟩
    | succ e ih =>
      intro he_lt
      obtain ⟨hprev, hprev_ok⟩ := ih (by omega)
      have hpow_le : 2 ^ (e + 1) ≤ S := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_pos : 0 < 2 ^ e := Nat.two_pow_pos e
      have hfill_e := hfill (e + 1) (by omega) (2 ^ e) (by rw [pow_succ]; omega) hprev
      have hlast_idx : 2 ^ e - 1 < 2 ^ (e + 1) - 2 ^ e := by rw [pow_succ]; omega
      have hbefore := (hfill_e (2 ^ e - 1) hlast_idx).1
      have hpos_eq : pos + 2 ^ e + (2 ^ e - 1) + 1 = pos + 2 ^ (e + 1) := by rw [pow_succ]; omega
      have hlt_r : pos + 2 ^ e + (2 ^ e - 1) < r.length := by omega
      have htake_eq : c.take (2 ^ e + (2 ^ e - 1)) ++ [r[pos + 2 ^ e + (2 ^ e - 1)]'hlt_r] =
          c.take (2 ^ (e + 1)) := by
        have hr_eq : r[pos + 2 ^ e + (2 ^ e - 1)]'hlt_r = c[2 ^ e + (2 ^ e - 1)]'(by omega) := by
          simpa only [Nat.add_assoc] using hc_get (2 ^ e + (2 ^ e - 1)) (by omega)
        rw [hr_eq, show 2 ^ (e + 1) = (2 ^ e + (2 ^ e - 1)) + 1 by rw [pow_succ]; omega,
          List.take_succ_eq_append_getElem (by omega)]
      have hnlt : ¬ (c.take (2 ^ e + (2 ^ e - 1)) ++ [r[pos + 2 ^ e + (2 ^ e - 1)]'hlt_r]).length <
          2 ^ (e + 1) := by
        rw [htake_eq, List.length_take, hc_len]; omega
      have hsim_f : (Universal.universal
          (d, (frame (encUnary m) ++ c.take (2 ^ (e + 1))).map eBit, 2 ^ (e + 1))).2 = false :=
        trialHaltedAt_of_lt_stopExp he_lt
      have hdbl : 2 ^ (e + 1) + 2 ^ (e + 1) = 2 ^ (e + 2) := by rw [pow_succ]; ring
      have hstep : st (pos + 2 ^ (e + 1)) = true :: encCodingState
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u, 2 ^ (e + 2))),
            (c.take (2 ^ (e + 1)), samples)))) := by
        rw [← hpos_eq, hst_rec _ hlt_r, hbefore, codingStepFn_state, hnot_halt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hnext_sim _ _ _ hnlt, htake_eq]
        dsimp only
        rw [hsim_f, hdbl]
        rfl
      refine ⟨hstep, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j < pos + 2 ^ e
      · exact hprev_ok j hj1 hjm
      · set t := j - (pos + 2 ^ e)
        have ht_lt : t < 2 ^ (e + 1) - 2 ^ e := by rw [pow_succ]; omega
        have hj_eq : j = pos + 2 ^ e + t := by omega
        obtain ⟨hstj, hne_lt⟩ := hfill_e t ht_lt
        have hlen_j : (st j).length ≤ M_max := by
          rw [hj_eq, hstj]
          exact hlen_bound (2 ^ (e + 1)) (c.take (2 ^ e + t)) hpow_le
            (by simp [hc_len])
        refine ⟨?_, hlen_j⟩
        by_cases hlast : t + 1 < 2 ^ (e + 1) - 2 ^ e
        · rw [hj_eq]; exact hne_lt hlast
        · have hj1_eq : j + 1 = pos + 2 ^ (e + 1) := by rw [pow_succ]; omega
          rw [hj1_eq, hstep]; simp
  -- Final step at `e = e₀` where `trialHaltedAt d m c e₀ = true`.
  have hsim_t : (Universal.universal
      (d, (frame (encUnary m) ++ c.take (2 ^ e₀)).map eBit, 2 ^ e₀)).2 = true :=
    trialHaltedAt_stopExp (hK_halt c hc_len)
  cases he₀ : e₀ with
  | zero =>
    have hlt_r : pos < r.length := by omega
    have htake1 : ([] : List Bool) ++ [r[pos]'hlt_r] = c.take 1 := by
      have hr0 : r[pos]'hlt_r = c[0]'(by omega) := by simpa using hc_get 0 (by omega)
      rw [List.nil_append, hr0, List.take_succ_eq_append_getElem (by omega)]; simp
    have hsim_t0 : (Universal.universal (d, (frame (encUnary m) ++ c.take 1).map eBit, 1)).2 =
        true := by simpa [he₀] using hsim_t
    have hout0 : (Universal.universal (d, (frame (encUnary m) ++ c.take 1).map eBit, 1)).1.map
        (· != 0) = trialStopOut d m K c := by
      simp [trialStopOut, trialStopTime, e₀, he₀, d, m]
    have hstep : st (pos + 1) = true :: encCodingState
        (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u + 1, 1)),
          ([], trialStopOut d m K c :: samples)))) := by
      rw [hst_rec pos hlt_r, hst_pos, codingStepFn_state, hnot_halt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hnext_sim 1 [] (r[pos]'hlt_r) (by simp), htake1]
      dsimp only
      rw [hsim_t0, hout0]
      rfl
    have hkt : trialStopTime d m K c = 1 := by simp [trialStopTime, e₀, he₀]
    refine ⟨by simpa [hkt] using hstep, fun j hj1 hj2 => ?_⟩
    have hjeq : j = pos := by omega
    subst hjeq
    exact ⟨by rw [hstep]; simp, by rw [hst_pos]; exact hlen_bound 1 [] hS_pos (by simp)⟩
  | succ e =>
    obtain ⟨hprev, hprev_ok⟩ := hreach_lt e (by omega)
    have hpow_le : 2 ^ (e + 1) ≤ S := by simpa [he₀] using hpow_e₀
    have hpow_pos : 0 < 2 ^ e := Nat.two_pow_pos e
    have hfill_e := hfill (e + 1) (by omega) (2 ^ e) (by rw [pow_succ]; omega) hprev
    have hlast_idx : 2 ^ e - 1 < 2 ^ (e + 1) - 2 ^ e := by rw [pow_succ]; omega
    have hbefore := (hfill_e (2 ^ e - 1) hlast_idx).1
    have hpos_eq : pos + 2 ^ e + (2 ^ e - 1) + 1 = pos + 2 ^ (e + 1) := by rw [pow_succ]; omega
    have hlt_r : pos + 2 ^ e + (2 ^ e - 1) < r.length := by omega
    have hkt : trialStopTime d m K c = 2 ^ (e + 1) := by simp [trialStopTime, e₀, he₀]
    have htake_eq : c.take (2 ^ e + (2 ^ e - 1)) ++ [r[pos + 2 ^ e + (2 ^ e - 1)]'hlt_r] =
        c.take (2 ^ (e + 1)) := by
      have hr_eq : r[pos + 2 ^ e + (2 ^ e - 1)]'hlt_r = c[2 ^ e + (2 ^ e - 1)]'(by omega) := by
        simpa only [Nat.add_assoc] using hc_get (2 ^ e + (2 ^ e - 1)) (by omega)
      rw [hr_eq, show 2 ^ (e + 1) = (2 ^ e + (2 ^ e - 1)) + 1 by rw [pow_succ]; omega,
        List.take_succ_eq_append_getElem (by omega)]
    have hnlt : ¬ (c.take (2 ^ e + (2 ^ e - 1)) ++ [r[pos + 2 ^ e + (2 ^ e - 1)]'hlt_r]).length <
        2 ^ (e + 1) := by
      rw [htake_eq, List.length_take, hc_len]; omega
    have hsim_te : (Universal.universal
        (d, (frame (encUnary m) ++ c.take (2 ^ (e + 1))).map eBit, 2 ^ (e + 1))).2 = true := by
      simpa [he₀] using hsim_t
    have houte : (Universal.universal
        (d, (frame (encUnary m) ++ c.take (2 ^ (e + 1))).map eBit, 2 ^ (e + 1))).1.map (· != 0) =
        trialStopOut d m K c := by
      simp [trialStopOut, trialStopTime, e₀, he₀, d, m]
    have hstep : st (pos + 2 ^ (e + 1)) = true :: encCodingState
        (params, (((((m, ℓ), (2 ^ ℓ, n)), (i_u + 1, 1)),
          ([], trialStopOut d m K c :: samples)))) := by
      rw [← hpos_eq, hst_rec _ hlt_r, hbefore, codingStepFn_state, hnot_halt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hnext_sim _ _ _ hnlt, htake_eq]
      dsimp only
      rw [hsim_te, houte]
      rfl
    refine ⟨by simpa [hkt] using hstep, fun j hj1 hj2 => ?_⟩
    rw [hkt] at hj2
    by_cases hjm : j < pos + 2 ^ e
    · exact hprev_ok j hj1 hjm
    · set t := j - (pos + 2 ^ e)
      have ht_lt : t < 2 ^ (e + 1) - 2 ^ e := by rw [pow_succ]; omega
      have hj_eq : j = pos + 2 ^ e + t := by omega
      obtain ⟨hstj, hne_lt⟩ := hfill_e t ht_lt
      have hlen_j : (st j).length ≤ M_max := by
        rw [hj_eq, hstj]
        exact hlen_bound (2 ^ (e + 1)) (c.take (2 ^ e + t)) hpow_le
          (by simp [hc_len])
      refine ⟨?_, hlen_j⟩
      by_cases hlast : t + 1 < 2 ^ (e + 1) - 2 ^ e
      · rw [hj_eq]; exact hne_lt hlast
      · have hj1_eq : j + 1 = pos + 2 ^ (e + 1) := by rw [pow_succ]; omega
        rw [hj1_eq, hstep]; simp

/-- Full decoder evaluation on any coin tape `r` of length `T_dec`: `codingDecoderDesc` outputs
`codingFinish` on the exact sample list `iterateStopping` of `t = 64 · 2^ℓ · ℓ` trials after
discarding the `1 + m + ℓ + n` deterministic Phase-0 coins. -/
theorem codingDecoder_run_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (m ℓ n T : ℕ) (u h : List Bool)
    (hhalt : ∀ final ∈ (ProbComp.eval
      (M.runClosedConfigFrom T (M.initialConfig (encUnary m)))).support, final.tapes.state = none) :
    let params : CodingParams := (((ptmToFramedCode M, m), (ℓ, n)), (u, h))
    let K := Nat.clog 2 (3 * m + 4 + T)
    let S := 2 ^ K
    let t := codingSampleCount ℓ
    let P0 := 1 + m + ℓ + n
    let R_max := P0 + t * S
    let M_max := 2 * (encCodingParams params).length +
      16 * (m + ℓ + 2 ^ ℓ + n + t + S) + 2 * S + t * (2 * S + 1) + 50
    let T_dec := codingDecC * (R_max + 1) * (M_max + 1) ^ codingDecD
    P0 + t * S < T_dec ∧
    ∀ r : List Bool, r.length = T_dec →
      universalRTMRunFor (codingProgram (ptmToFramedCode M) m ℓ n u h) T_dec r =
        some (codingFinish
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (t, 1)),
            ([], (iterateStopping S (trialStopOut (ptmToFramedDesc M) m K)
              (trialStopTime (ptmToFramedDesc M) m K) t (r.drop P0)).reverse))))) := by
  intro params K S t P0 R_max M_max T_dec
  have hC1 : 1 ≤ codingDecC := codingDecC_pos
  have hD1 : 1 ≤ codingDecD := codingDecD_pos
  have hMD : 1 ≤ (M_max + 1) ^ codingDecD := Nat.one_le_pow _ _ (by omega)
  have hT_gt : P0 + t * S < T_dec := by
    have h1 : R_max + 1 ≤ codingDecC * (R_max + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : codingDecC * (R_max + 1) ≤ codingDecC * (R_max + 1) * (M_max + 1) ^ codingDecD :=
      Nat.le_mul_of_pos_right _ hMD
    dsimp only [T_dec, R_max] at *
    omega
  refine ⟨hT_gt, fun r hr => ?_⟩
  set w : List Bool := false :: encCodingParams params
  let st : ℕ → List Bool := Nat.rec w (fun j cur => codingStepFn (cur ++ [r.getD j false]))
  have hst_rec : ∀ j (hj : j < r.length), st (j + 1) = codingStepFn (st j ++ [r[j]'hj]) := by
    intro j hj
    change codingStepFn (st j ++ [r.getD j false]) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hw_len : w.length ≤ M_max := by simp [w, M_max]; omega
  have hlen_st : ∀ m_u ℓ_u pow_u n_u i_u s_u (r_buf : List Bool) (samples : List (List Bool)),
      m_u ≤ m → ℓ_u ≤ ℓ → pow_u ≤ 2 ^ ℓ → n_u ≤ n → i_u ≤ t → s_u ≤ S →
      r_buf.length ≤ S → samples.length ≤ t → (∀ y ∈ samples, y.length ≤ S) →
      (true :: encCodingState
        (params, (((((m_u, ℓ_u), (pow_u, n_u)), (i_u, s_u)), (r_buf, samples))))).length ≤ M_max :=
    fun _ _ _ _ _ _ _ _ hm hℓ hpow hn hi hs hr' hsl hsy =>
      length_encCodingState_le _ (encCodingParams params).length m ℓ (2 ^ ℓ) n t S
        le_rfl hm hℓ hpow hn hi hs hr' hsl hsy
  have hS_pos : 1 ≤ S := Nat.one_le_two_pow
  -- Round 0: unpack initial tag `false → true`.
  have hst1 : st 1 = true :: encCodingState (initCodingState params) := by
    change st (0 + 1) = _
    rw [hst_rec 0 (by omega)]; exact codingStepFn_init params _
  -- Phase 0a: increment `m_u` from `0` to `m`.
  have hph0a : ∀ a ≤ m,
      st (1 + a) = true :: encCodingState
        (params, (((((a, 0), (1, 0)), (0, 1)), ([], [])))) ∧
      (∀ j, 1 ≤ j → j < 1 + a → st (j + 1) ≠ [] ∧ (st j).length ≤ M_max) := by
    intro a
    induction a with
    | zero => intro _; exact ⟨hst1, fun j h1 h2 => by omega⟩
    | succ a ih =>
      intro ha
      obtain ⟨hprev, hok⟩ := ih (by omega)
      have hlt : 1 + a < r.length := by omega
      have hstep : st (1 + (a + 1)) = true :: encCodingState
          (params, (((((a + 1, 0), (1, 0)), (0, 1)), ([], [])))) := by
        rw [show 1 + (a + 1) = (1 + a) + 1 by omega, hst_rec _ hlt, hprev, codingStepFn_state]
        have hlt_a : a < m := by omega
        simp [codingStateHalts, codingStateNext, params, hlt_a]
      refine ⟨hstep, fun j h1 h2 => ?_⟩
      by_cases hja : j < 1 + a
      · exact hok j h1 hja
      · have hjeq : j = 1 + a := by omega
        subst hjeq
        refine ⟨by rw [show 1 + a + 1 = 1 + (a + 1) by omega, hstep]; simp, ?_⟩
        rw [hprev]
        exact hlen_st a 0 1 0 0 1 [] [] (by omega) (by omega)
          Nat.one_le_two_pow (by omega) (by omega) hS_pos (by simp) (by simp) (by simp)
  -- Phase 0b: increment `ℓ_u` from `0` to `ℓ` and double `pow_u` from `1` to `2 ^ ℓ`.
  have hph0b : ∀ a ≤ ℓ,
      st (1 + m + a) = true :: encCodingState
        (params, (((((m, a), (2 ^ a, 0)), (0, 1)), ([], [])))) ∧
      (∀ j, 1 + m ≤ j → j < 1 + m + a → st (j + 1) ≠ [] ∧ (st j).length ≤ M_max) := by
    intro a
    induction a with
    | zero => intro _; exact ⟨(hph0a m le_rfl).1, fun j h1 h2 => by omega⟩
    | succ a ih =>
      intro ha
      obtain ⟨hprev, hok⟩ := ih (by omega)
      have hlt : 1 + m + a < r.length := by omega
      have hstep : st (1 + m + (a + 1)) = true :: encCodingState
          (params, (((((m, a + 1), (2 ^ (a + 1), 0)), (0, 1)), ([], [])))) := by
        rw [show 1 + m + (a + 1) = (1 + m + a) + 1 by omega, hst_rec _ hlt, hprev,
          codingStepFn_state]
        have hlt_a : a < ℓ := by omega
        have hdbl : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ]; ring
        simp [codingStateHalts, codingStateNext, params, hlt_a, hdbl]
      refine ⟨hstep, fun j h1 h2 => ?_⟩
      by_cases hja : j < 1 + m + a
      · exact hok j h1 hja
      · have hjeq : j = 1 + m + a := by omega
        subst hjeq
        refine ⟨by rw [show 1 + m + a + 1 = 1 + m + (a + 1) by omega, hstep]; simp, ?_⟩
        rw [hprev]
        exact hlen_st m a (2 ^ a) 0 0 1 [] [] le_rfl (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega)) (by omega) (by omega) hS_pos
          (by simp) (by simp) (by simp)
  -- Phase 0c: increment `n_u` from `0` to `n`.
  have hph0c : ∀ a ≤ n,
      st (1 + m + ℓ + a) = true :: encCodingState
        (params, (((((m, ℓ), (2 ^ ℓ, a)), (0, 1)), ([], [])))) ∧
      (∀ j, 1 + m + ℓ ≤ j → j < 1 + m + ℓ + a → st (j + 1) ≠ [] ∧ (st j).length ≤ M_max) := by
    intro a
    induction a with
    | zero => intro _; exact ⟨(hph0b ℓ le_rfl).1, fun j h1 h2 => by omega⟩
    | succ a ih =>
      intro ha
      obtain ⟨hprev, hok⟩ := ih (by omega)
      have hlt : 1 + m + ℓ + a < r.length := by omega
      have hstep : st (1 + m + ℓ + (a + 1)) = true :: encCodingState
          (params, (((((m, ℓ), (2 ^ ℓ, a + 1)), (0, 1)), ([], [])))) := by
        rw [show 1 + m + ℓ + (a + 1) = (1 + m + ℓ + a) + 1 by omega, hst_rec _ hlt, hprev,
          codingStepFn_state]
        have hlt_a : a < n := by omega
        simp [codingStateHalts, codingStateNext, params, hlt_a]
      refine ⟨hstep, fun j h1 h2 => ?_⟩
      by_cases hja : j < 1 + m + ℓ + a
      · exact hok j h1 hja
      · have hjeq : j = 1 + m + ℓ + a := by omega
        subst hjeq
        refine ⟨by rw [show 1 + m + ℓ + a + 1 = 1 + m + ℓ + (a + 1) by omega, hstep]; simp, ?_⟩
        rw [hprev]
        exact hlen_st m ℓ (2 ^ ℓ) a 0 1 [] [] le_rfl le_rfl le_rfl
          (by omega) (by omega) hS_pos (by simp) (by simp) (by simp)
  -- Phase 1: run `t` sequential doubling-search trials.
  have hd_eq : decodeDesc params.1.1.1 = ptmToFramedDesc M :=
    decodeDesc_eDesc (ptmToFramedDesc M)
  have hK_halt : ∀ c : List Bool, c.length = S →
      trialHaltedAt (decodeDesc params.1.1.1) params.1.1.2 c K = true := by
    intro c hc
    rw [hd_eq]
    exact (trialStop_ptm_eq M m T hhalt c hc).1
  have hmain : ∀ (remTrials : ℕ), ∀ (i : ℕ) (pos_off : ℕ) (samples : List (List Bool)),
      i + remTrials = t →
      pos_off + remTrials * S ≤ P0 + t * S →
      samples.length = i →
      (∀ y ∈ samples, y.length ≤ S) →
      st pos_off = true :: encCodingState
        (params, (((((m, ℓ), (2 ^ ℓ, n)), (i, 1)), ([], samples)))) →
      ∃ R : ℕ, pos_off ≤ R ∧ R ≤ P0 + t * S ∧
        st R = true :: encCodingState
          (params, (((((m, ℓ), (2 ^ ℓ, n)), (t, 1)),
            ([], (iterateStopping S (trialStopOut (ptmToFramedDesc M) m K)
              (trialStopTime (ptmToFramedDesc M) m K) remTrials (r.drop pos_off)).reverse ++
              samples)))) ∧
        (∀ j', pos_off ≤ j' → j' < R → st (j' + 1) ≠ [] ∧ (st j').length ≤ M_max) := by
    intro remTrials
    induction remTrials with
    | zero =>
      intro i pos_off samples hit hpos_le _ _ hst_p
      have hi_eq : i = t := by omega
      subst hi_eq
      exact ⟨pos_off, le_rfl, by omega, by simpa only [iterateStopping_zero, List.reverse_nil,
        List.nil_append] using hst_p, fun _ h1 h2 => by omega⟩
    | succ remTrials ih =>
      intro i pos_off samples hit hpos_le hsl hsy hst_p
      have hi_lt : i < 64 * 2 ^ ℓ * ℓ := by
        dsimp only [t] at hit
        rw [codingSampleCount_eq_mul] at hit
        omega
      have hpos_S : pos_off + S ≤ r.length := by
        have : S ≤ (remTrials + 1) * S := by nlinarith
        omega
      have htrial := coding_trial_trace params r M_max K hK_halt st hst_rec pos_off i samples
        hpos_S hi_lt hst_p (fun s_u r_buf hs hr' =>
          hlen_st m ℓ (2 ^ ℓ) n i s_u r_buf samples le_rfl le_rfl le_rfl le_rfl
            (by omega) hs hr' (by omega) hsy)
      dsimp only at htrial
      rw [hd_eq] at htrial
      set c := (r.drop pos_off).take S
      set k_stop := trialStopTime (ptmToFramedDesc M) m K c
      set y_out := trialStopOut (ptmToFramedDesc M) m K c
      have hk_le : k_stop ≤ S := trialStopTime_le _ _ _ _
      have hy_len : y_out.length ≤ S := by
        unfold y_out trialStopOut
        rw [List.length_map]
        exact (length_simulate_le _ _ k_stop).trans hk_le
      have hpos_next : pos_off + k_stop + remTrials * S ≤ P0 + t * S := by
        have : (remTrials + 1) * S = S + remTrials * S := by ring
        omega
      obtain ⟨R, hR1, hR2, hstR, hokR⟩ := ih (i + 1) (pos_off + k_stop) (y_out :: samples)
        (by omega) hpos_next (by simp [hsl])
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy' <;> [exact hy_len; exact hsy y hy'])
        htrial.1
      refine ⟨R, by omega, hR2, ?_, fun j' hj1 hj2 => ?_⟩
      · have hiter_eq :
            (iterateStopping S (trialStopOut (ptmToFramedDesc M) m K)
              (trialStopTime (ptmToFramedDesc M) m K) (remTrials + 1) (r.drop pos_off)).reverse ++
              samples =
            (iterateStopping S (trialStopOut (ptmToFramedDesc M) m K)
              (trialStopTime (ptmToFramedDesc M) m K) remTrials
              (r.drop (pos_off + k_stop))).reverse ++ (y_out :: samples) := by
          simp only [iterateStopping_succ, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.drop_drop, c, k_stop, y_out]
        rw [hiter_eq]
        exact hstR
      · by_cases hjk : j' < pos_off + k_stop
        · exact htrial.2 j' hj1 hjk
        · exact hokR j' (by omega) hj2
  obtain ⟨R, hR_ge, hR_le, hstR, hok_ph1⟩ :=
    hmain t 0 P0 [] (by omega) le_rfl rfl (by simp) (hph0c n le_rfl).1
  simp only [List.append_nil] at hstR
  have hR_lt : R < r.length := by omega
  have hstep_ok : ∀ j (hj : j < R),
      st (j + 1) = codingStepFn (st j ++ [r[j]'(by omega)]) ∧ st (j + 1) ≠ [] := by
    intro j hj
    refine ⟨hst_rec j (by omega), ?_⟩
    by_cases h0 : j = 0
    · subst h0; rw [show (0 + 1 : ℕ) = 1 from rfl, hst1]; simp
    · by_cases ha : j < 1 + m
      · exact ((hph0a m le_rfl).2 j (by omega) ha).1
      · by_cases hb : j < 1 + m + ℓ
        · exact ((hph0b ℓ le_rfl).2 j (by omega) hb).1
        · by_cases hc : j < P0
          · exact ((hph0c n le_rfl).2 j (by omega) hc).1
          · exact (hok_ph1 j (by omega) hj).1
  have hlen_all : ∀ j ≤ R, (st j).length ≤ M_max := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; exact hw_len
    · by_cases ha : j < 1 + m
      · exact ((hph0a m le_rfl).2 j (by omega) ha).2
      · by_cases hb : j < 1 + m + ℓ
        · exact ((hph0b ℓ le_rfl).2 j (by omega) hb).2
        · by_cases hc : j < P0
          · exact ((hph0c n le_rfl).2 j (by omega) hc).2
          · by_cases hlt : j < R
            · exact (hok_ph1 j (by omega) hlt).2
            · have hjeq : j = R := by omega
              subst hjeq
              rw [hstR]
              have hiter_len : ∀ q (rem' : List Bool),
                  (iterateStopping S (trialStopOut (ptmToFramedDesc M) m K)
                    (trialStopTime (ptmToFramedDesc M) m K) q rem').length = q := by
                intro q; induction q with
                | zero => intro _; simp [iterateStopping_zero]
                | succ q ih => intro _; simp [iterateStopping_succ, ih]
              have hiter_mem : ∀ q (rem' : List Bool) y,
                  y ∈ iterateStopping S (trialStopOut (ptmToFramedDesc M) m K)
                    (trialStopTime (ptmToFramedDesc M) m K) q rem' → y.length ≤ S := by
                intro q; induction q with
                | zero => intro _ _ hy; simp [iterateStopping_zero] at hy
                | succ q ih =>
                  intro rem' y hy
                  simp only [iterateStopping_succ, List.mem_cons] at hy
                  rcases hy with rfl | hy'
                  · unfold trialStopOut
                    rw [List.length_map]
                    exact (length_simulate_le _ _ _).trans (trialStopTime_le _ _ _ _)
                  · exact ih _ _ hy'
              exact hlen_st m ℓ (2 ^ ℓ) n t 1 [] _ le_rfl le_rfl le_rfl le_rfl le_rfl hS_pos
                (by simp) (by rw [List.length_reverse, hiter_len])
                (fun y hy => hiter_mem t _ y (List.mem_reverse.mp hy))
  have hstop : codingStepFn (st R ++ [r[R]'hR_lt]) = [] := by
    rw [hstR, codingStepFn_state]
    have hhalts_true : codingStateHalts
        (params, (((((m, ℓ), (2 ^ ℓ, n)), (t, 1)),
          ([], (iterateStopping S (trialStopOut (ptmToFramedDesc M) m K)
            (trialStopTime (ptmToFramedDesc M) m K) t (r.drop P0)).reverse)))) = true := by
      unfold codingStateHalts
      have h4 : 64 * 2 ^ ℓ * ℓ ≤ t := le_rfl
      simp [params, h4]
    simp [hhalts_true]
  have hT_le : codingDecC * (R + 1) * (M_max + 1) ^ codingDecD ≤ T_dec := by
    dsimp only [T_dec]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hrun := codingDecoder_spec w r R M_max st rfl hR_lt hstep_ok hstop hlen_all T_dec hT_le
  rw [hstR, codingFinFn_state] at hrun
  exact hrun

theorem codingFinish_eq (st : CodingState) :
    codingFinish st =
      (st.2.2.2.find? fun y =>
        if decide (y.length = st.2.1.1.2.2) then
          if decide (32 * st.2.1.1.1.2 ≤ st.2.2.2.count y) then
            decide (evalCircuitOutputs (isolationCircuitCode st.2.1.1.2.2 st.1.2.1) y = st.1.2.2)
          else false
        else false).getD [] := by rfl

theorem codingProgram_eq (code_A : List Bool) (m ℓ n : ℕ) (u h : List Bool) :
    codingProgram code_A m ℓ n u h =
      frame (eDesc codingDecoderDesc) ++
        (false :: encCodingParams (((code_A, m), (ℓ, n)), (u, h))) := by rfl

theorem codingEncoderDet_eq (code_A : List Bool) (m ℓ : ℕ) (x u : List Bool) :
    codingEncoderDet ((((code_A, m), ℓ), x), u) =
      codingProgram code_A m ℓ x.length u
        (evalCircuitOutputs (isolationCircuitCode x.length u) x) := by rfl

theorem eval_codingEncoder (inp : ((List Bool × ℕ) × ℕ) × List Bool) :
    ProbComp.eval (codingEncoder inp) =
      (BitString.uniformList (isoSeedLenPow2 inp.2.length inp.1.2)).map
        (fun u => codingEncoderDet (inp, u)) := by
  rw [codingEncoder, ProbComp.eval_map, BitString.eval_sampleList]

end Papers.lipics_icalp_2021_94
