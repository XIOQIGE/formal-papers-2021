module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.Defs
public import Papers.lipics_itcs_2021_29.MajorityAmp
public import Papers.lipics_itcs_2021_29.AIOWFToOWFDef
public import CslibFrontier.Probability.BitString.LinearHash

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PolyTime

/-!
# Universal Extrapolation Construction for Theorem 11

Given an auxiliary-input generator `G` with linear stretch `ℓ(n) > (1 + ε) · n`, a positive
polynomial `p`, and a nonadaptive black-box reduction `R` from `L` to `(1 - 1/p)`-avoiding `G`,
this module constructs:

1. The universal-extrapolation auxiliary-input function `UEData.ueAIF : AuxInputFunction`,
   which hashes preimages of `R_amp`'s query sampler via binary linear hashing
   (`LinearHash.wordHash`).
2. The nonadaptive black-box reduction `UEData.ueReduction` from `L` to inverting `UEData.ueAIF`,
   handling small-`n` queries by exact brute-force enumeration and large-`n` queries by
   nonadaptively estimating `log₂ |S_z|` and `log₂ |S_{z, y}|` in parallel.
3. The exact distribution identity `UEData.ueReduction_eval_eq`, showing that running
   `UEData.ueReduction` with oracle `O` has the exact law of running `R_amp` with the
   single-query simulator `UEData.simQuery O x`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal

/-! ### Auxiliary encoding/decoding and elementary helpers -/

/-- Total polynomial-time decoder for `(x, (b, k))` encoded as an auxiliary input. -/
@[expose] def ueAuxDecoder : Decoder (encPair encBits (encPair encBool encUnary)) :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bool Decoder.unary)

/-- Encode `(x, b, k)` as an auxiliary input word for the universal-extrapolation AIF. -/
@[expose] def ueAuxEncode (x : List Bool) (b : Bool) (k : ℕ) : List Bool :=
  encPair encBits (encPair encBool encUnary) (x, (b, k))

/-- Encode `(val, H, u)` padded with trailing `false` bits to exact length `outLen`. -/
@[expose] def ueOutEncode (outLen : ℕ) (val H u : List Bool) : List Bool :=
  let core := encPair encBits (encPair encBits encBits) (val, (H, u))
  encPair encBits encBits (core, List.replicate (outLen - (2 * core.length + 1)) false)

theorem ueAuxDecoder_encode (x : List Bool) (b : Bool) (k : ℕ) :
    ueAuxDecoder.decode (ueAuxEncode x b k) = (x, (b, k)) :=
  ueAuxDecoder.decode_enc (x, (b, k))

theorem length_fst_ueAuxDecoder_le (z : List Bool) :
    (ueAuxDecoder.decode z).1.length ≤ z.length :=
  length_unframe_le z

theorem length_ueAuxEncode_ge (x : List Bool) (b : Bool) (k : ℕ) :
    x.length ≤ (ueAuxEncode x b k).length := by
  have h := length_fst_ueAuxDecoder_le (ueAuxEncode x b k)
  rwa [ueAuxDecoder_encode] at h

theorem length_ueOutEncode {outLen : ℕ} {val H u : List Bool}
    (h : 2 * (encPair encBits (encPair encBits encBits) (val, (H, u))).length + 1 ≤ outLen) :
    (ueOutEncode outLen val H u).length = outLen := by
  rw [ueOutEncode, length_encPair]
  simp only [encBits_apply, List.length_replicate]
  omega

theorem ueOutEncode_injective {outLen : ℕ} {val₁ H₁ u₁ val₂ H₂ u₂ : List Bool}
    (heq : ueOutEncode outLen val₁ H₁ u₁ = ueOutEncode outLen val₂ H₂ u₂) :
    val₁ = val₂ ∧ H₁ = H₂ ∧ u₁ = u₂ := by
  have hunf := congrArg unframe heq
  simp only [ueOutEncode, unframe_encPair_encBits] at hunf
  have hinj := (encPair encBits (encPair encBits encBits)).injective hunf
  exact ⟨congrArg Prod.fst hinj, congrArg (fun p => p.2.1) hinj, congrArg (fun p => p.2.2) hinj⟩

private theorem ue_length_encPair_bits (a b : List Bool) :
    (encPair encBits encBits (a, b)).length = 2 * a.length + 1 + b.length := by
  simp

/-! ### Bundled parameters for the universal extrapolation reduction -/

/-- Parameters bundling `G`, `p`, `R`, the linear stretch constant `cε`, and polynomial query
and input-length bounds. -/
structure UEData (G : AuxInputFunction) (p : Polynomial ℕ)
    (R : NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool) where
  /-- Integer stretch inverse constant satisfying `n ≤ cε * (ℓ - n)`. -/
  cε : ℕ
  /-- `cε ≥ 1`. -/
  hcε_pos : 1 ≤ cε
  /-- Linear stretch gap bound: `n(|z|) ≤ cε * (ℓ(|z|) - n(|z|))`. -/
  hcε_stretch : ∀ k, G.inputLen k ≤ cε * (G.outputLen k - G.inputLen k)
  /-- Strict stretch `n(|z|) < ℓ(|z|)`. -/
  hstrict : ∀ k, G.inputLen k < G.outputLen k
  /-- Positivity of `p`. -/
  hp : ∀ n, 0 < p.eval n
  /-- Polynomial bound on query count and encoded query length of `R` (at least `2`). -/
  qB : Polynomial ℕ
  /-- `qB.eval m ≥ 2` for all `m`. -/
  hqB_ge2 : ∀ m, 2 ≤ qB.eval m
  /-- Query count and encoded query length bound for `R`. -/
  hqB : ∀ x r, r.length = R.coinPoly.eval x.length →
    (R.queryGen (x, r)).length ≤ qB.eval x.length ∧
    ∀ q ∈ R.queryGen (x, r), (encPair encBits encBits q).length ≤ qB.eval x.length
  /-- Polynomial upper bound on `G.inputLen`. -/
  sG : Polynomial ℕ
  /-- `G.inputLen k ≤ sG.eval k`. -/
  hsG : ∀ k, G.inputLen k ≤ sG.eval k

namespace UEData

variable {G : AuxInputFunction} {p : Polynomial ℕ}
variable {R : NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool}

/-- Parallel majority-amplified reduction with error at most `1 / 64`. -/
@[expose] noncomputable def R_amp (D : UEData G p R) :
    NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool :=
  R.majorityAmp ([], []) D.qB

theorem R_amp_eq (D : UEData G p R) : D.R_amp = R.majorityAmp ([], []) D.qB := rfl

/-- Coin length of `R_amp` on inputs of length `m`. -/
@[expose] noncomputable def cLen (D : UEData G p R) (m : ℕ) : ℕ := D.R_amp.coinPoly.eval m

theorem cLen_eq (D : UEData G p R) (m : ℕ) : D.cLen m = D.R_amp.coinPoly.eval m := rfl

/-- Exact query count of `R_amp` on inputs of length `m`. -/
@[expose] noncomputable def Q0 (D : UEData G p R) (m : ℕ) : ℕ := majorityReps * D.qB.eval m

theorem Q0_eq (D : UEData G p R) (m : ℕ) : D.Q0 m = majorityReps * D.qB.eval m := rfl

/-- Strict query-count upper bound `Q0 m + 1 ≥ 1`. -/
@[expose] noncomputable def Q (D : UEData G p R) (m : ℕ) : ℕ := D.Q0 m + 1

theorem Q_eq (D : UEData G p R) (m : ℕ) : D.Q m = D.Q0 m + 1 := rfl

/-- Bit-width for indexing queries of `R_amp`. -/
@[expose] noncomputable def tLen (D : UEData G p R) (m : ℕ) : ℕ := Nat.clog 2 (D.Q m)

theorem tLen_eq (D : UEData G p R) (m : ℕ) : D.tLen m = Nat.clog 2 (D.Q m) := rfl

/-- Power-of-two padded query table size `M m = 2 ^ tLen m`. -/
@[expose] noncomputable def M (D : UEData G p R) (m : ℕ) : ℕ := 2 ^ D.tLen m

theorem M_eq (D : UEData G p R) (m : ℕ) : D.M m = 2 ^ D.tLen m := rfl

/-- Seed length `W m = cLen m + tLen m` for sampling a random query of `R_amp`. -/
@[expose] noncomputable def W (D : UEData G p R) (m : ℕ) : ℕ := D.cLen m + D.tLen m

theorem W_eq (D : UEData G p R) (m : ℕ) : D.W m = D.cLen m + D.tLen m := rfl

/-- Monotone polynomial upper bound on `W m`. -/
@[expose] noncomputable def W_poly (D : UEData G p R) : Polynomial ℕ :=
  D.R_amp.coinPoly + Polynomial.C majorityReps * D.qB + 1

/-- Parallel Hoeffding trial count per `(b, k)` hash level. -/
@[expose] noncomputable def T (D : UEData G p R) (m : ℕ) : ℕ := 8 * (11 + D.tLen m + D.W m)

theorem T_eq (D : UEData G p R) (m : ℕ) : D.T m = 8 * (11 + D.tLen m + D.W m) := rfl

/-- Coin block size per `(b, k, j)` trial (`k * W + k ≤ W * W + W`). -/
@[expose] noncomputable def B (D : UEData G p R) (m : ℕ) : ℕ := D.W m * D.W m + D.W m

theorem B_eq (D : UEData G p R) (m : ℕ) : D.B m = D.W m * D.W m + D.W m := rfl

/-- Total queries per `R_amp` query: `2 * (W m + 1) * T m`. -/
@[expose] noncomputable def perQ (D : UEData G p R) (m : ℕ) : ℕ := 2 * (D.W m + 1) * D.T m

theorem perQ_eq (D : UEData G p R) (m : ℕ) : D.perQ m = 2 * (D.W m + 1) * D.T m := rfl

/-- Total coins per `R_amp` query: `perQ m * B m`. -/
@[expose] noncomputable def coinsPerQ (D : UEData G p R) (m : ℕ) : ℕ := D.perQ m * D.B m

theorem coinsPerQ_eq (D : UEData G p R) (m : ℕ) : D.coinsPerQ m = D.perQ m * D.B m := rfl

/-- Small-gap threshold separating brute-force enumeration from universal extrapolation. -/
@[expose] noncomputable def thresh (D : UEData G p R) (m n : ℕ) : ℕ :=
  24 + D.tLen m + Nat.log 2 (p.eval n) + 1

theorem thresh_eq (D : UEData G p R) (m n : ℕ) :
    D.thresh m n = 24 + D.tLen m + Nat.log 2 (p.eval n) + 1 := rfl

/-- Test whether auxiliary input `z` falls in the small-gap brute-force regime. -/
@[expose] noncomputable def isSmall (D : UEData G p R) (m : ℕ) (z : List Bool) : Bool :=
  decide (G.outputLen z.length - G.inputLen z.length ≤ D.thresh m (G.inputLen z.length))

theorem isSmall_eq (D : UEData G p R) (m : ℕ) (z : List Bool) :
    D.isSmall m z =
      decide (G.outputLen z.length - G.inputLen z.length ≤ D.thresh m (G.inputLen z.length)) :=
  rfl

/-- Clamped brute-force input length: `G.inputLen z.length` in the small-gap regime on valid
query lengths, and `0` otherwise. -/
@[expose] noncomputable def smallN (D : UEData G p R) (x z : List Bool) : ℕ :=
  if D.isSmall x.length z && decide (z.length ≤ D.qB.eval x.length) then G.inputLen z.length else 0

theorem smallN_eq (D : UEData G p R) (x z : List Bool) :
    D.smallN x z =
      if D.isSmall x.length z && decide (z.length ≤ D.qB.eval x.length) then
        G.inputLen z.length
      else 0 := rfl

theorem Q_pos (D : UEData G p R) (m : ℕ) : 0 < D.Q m := by simp [Q]

theorem Q_le_M (D : UEData G p R) (m : ℕ) : D.Q m ≤ D.M m :=
  Nat.le_pow_clog (by decide) (D.Q m)

theorem M_pos (D : UEData G p R) (m : ℕ) : 0 < D.M m := Nat.two_pow_pos _

theorem M_le_two_Q (D : UEData G p R) (m : ℕ) : D.M m ≤ 2 * D.Q m := by
  unfold M tLen
  by_cases h1 : D.Q m ≤ 1
  · have hclog : Nat.clog 2 (D.Q m) = 0 := Nat.clog_of_right_le_one h1 2
    rw [hclog, pow_zero]
    have := D.Q_pos m
    omega
  · have hge2 : 1 < D.Q m := by omega
    have hpos : 0 < Nat.clog 2 (D.Q m) := Nat.clog_pos (by decide : 1 < 2) hge2
    have hlt : 2 ^ (Nat.clog 2 (D.Q m) - 1) < D.Q m :=
      Nat.pow_pred_clog_lt_self 2 hge2
    have hpow : 2 ^ Nat.clog 2 (D.Q m) = 2 * 2 ^ (Nat.clog 2 (D.Q m) - 1) := by
      have : Nat.clog 2 (D.Q m) = (Nat.clog 2 (D.Q m) - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega

theorem tLen_le_Q (D : UEData G p R) (m : ℕ) : D.tLen m ≤ D.Q m := by
  unfold tLen
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact Nat.lt_two_pow_self.le

theorem W_le_W_poly (D : UEData G p R) (m : ℕ) : D.W m ≤ D.W_poly.eval m := by
  have ht := D.tLen_le_Q m
  simp only [W, cLen, W_poly, Q, Q0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one] at ht ⊢
  omega

theorem W_mono (D : UEData G p R) : Monotone D.W := by
  intro a b hab
  have hc : D.cLen a ≤ D.cLen b := s2_poly_eval_mono hab
  have hQ : D.Q a ≤ D.Q b := by
    simp only [Q, Q0]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (s2_poly_eval_mono hab)) 1
  exact Nat.add_le_add hc (Nat.clog_mono_right 2 hQ)

theorem R_amp_queryGen_length (D : UEData G p R) {x r : List Bool}
    (hr : r.length = D.cLen x.length) :
    (D.R_amp.queryGen (x, r)).length = D.Q0 x.length :=
  R.majorityAmp_queryLen ([], []) D.qB (fun u v hv => (D.hqB u v hv).1) x r hr

theorem R_amp_queryGen_mem_enc_le (D : UEData G p R) {x r : List Bool}
    (hr : r.length = D.cLen x.length) {q : List Bool × List Bool}
    (hq : q ∈ D.R_amp.queryGen (x, r)) :
    (encPair encBits encBits q).length ≤ D.qB.eval x.length := by
  rw [R_amp, R.majorityAmp_queryGen] at hq
  simp only [majorityQueryGen_eq, List.mem_flatMap, List.mem_append, List.mem_replicate] at hq
  have hr' : r.length = majorityReps * R.coinPoly.eval x.length := by
    simpa [cLen, R_amp, R.majorityAmp_coinPoly] using hr
  rcases hq with ⟨t, ht, hq | ⟨_, rfl⟩⟩
  · rw [List.mem_range] at ht
    have hrt : ((r.drop (t * R.coinPoly.eval x.length)).take (R.coinPoly.eval x.length)).length =
        R.coinPoly.eval x.length := by
      rw [List.length_take, List.length_drop, hr']
      have h1 : (t + 1) * R.coinPoly.eval x.length ≤ majorityReps * R.coinPoly.eval x.length :=
        Nat.mul_le_mul_right _ ht
      have h2 : (t + 1) * R.coinPoly.eval x.length =
          t * R.coinPoly.eval x.length + R.coinPoly.eval x.length := Nat.succ_mul _ _
      omega
    exact (D.hqB x _ hrt).2 q hq
  · have h2 := D.hqB_ge2 x.length
    simp only [length_encPair, encBits_apply, List.length_nil]
    omega

/-! ### Query sampler `pickQuery` and universal-extrapolation AIF `ueAIF` -/

/-- Sample one query of `R_amp` from `w = (r, jBits)` of length `W |x|`, padding indices
`j ≥ Q0 |x|` with `([], [])`. -/
@[expose] noncomputable def pickQuery (D : UEData G p R) (x w : List Bool) :
    List Bool × List Bool :=
  let r := w.take (D.cLen x.length)
  let j := ofBits (w.drop (D.cLen x.length))
  (D.R_amp.queryGen (x, r)).getD j ([], [])

theorem pickQuery_eq (D : UEData G p R) (x w : List Bool) :
    D.pickQuery x w =
      (D.R_amp.queryGen (x, w.take (D.cLen x.length))).getD
        (ofBits (w.drop (D.cLen x.length))) ([], []) := rfl

/-- Extract either `z` (`b = false`) or `encPair (z, y)` (`b = true`) from a query `q = (z, y)`. -/
@[expose] def valOf (b : Bool) (q : List Bool × List Bool) : List Bool :=
  if b then encPair encBits encBits q else q.1

theorem valOf_eq (b : Bool) (q : List Bool × List Bool) :
    valOf b q = if b then encPair encBits encBits q else q.1 := rfl

/-- Value produced by `pickQuery` for selector `b ∈ {false, true}`. -/
@[expose] noncomputable def gVal (D : UEData G p R) (b : Bool) (x w : List Bool) : List Bool :=
  valOf b (D.pickQuery x w)

theorem gVal_eq (D : UEData G p R) (b : Bool) (x w : List Bool) :
    D.gVal b x w = valOf b (D.pickQuery x w) := rfl

theorem length_pickQuery_enc_le (D : UEData G p R) (x w : List Bool)
    (hw : D.cLen x.length ≤ w.length) :
    (encPair encBits encBits (D.pickQuery x w)).length ≤ D.qB.eval x.length := by
  unfold pickQuery
  set r := w.take (D.cLen x.length)
  have hr : r.length = D.cLen x.length := by simp [r, hw]
  set qs := D.R_amp.queryGen (x, r)
  set j := ofBits (w.drop (D.cLen x.length))
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < qs.length
  · rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact D.R_amp_queryGen_mem_enc_le hr (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
    have h2 := D.hqB_ge2 x.length
    simp only [length_encPair, encBits_apply, List.length_nil]
    omega

theorem length_valOf_le (b : Bool) {q : List Bool × List Bool} {m : ℕ}
    (hq : (encPair encBits encBits q).length ≤ m) :
    (valOf b q).length ≤ m := by
  cases b
  · simp only [valOf, Bool.false_eq_true, ↓reduceIte]
    rw [ue_length_encPair_bits] at hq
    omega
  · simpa [valOf] using hq

/-- Input-length polynomial for `ueAIF`: `m + W_poly(m) + W_poly(m)^2`. -/
@[expose] noncomputable def inPoly (D : UEData G p R) : Polynomial ℕ :=
  Polynomial.X + D.W_poly + D.W_poly ^ 2

theorem inPoly_eq (D : UEData G p R) :
    D.inPoly = Polynomial.X + D.W_poly + D.W_poly ^ 2 := rfl

/-- Output-length polynomial for `ueAIF`. -/
@[expose] noncomputable def outPoly (D : UEData G p R) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 4 * D.qB + Polynomial.C 4 * D.W_poly ^ 2 +
    Polynomial.C 2 * D.W_poly + Polynomial.C 16

theorem inPoly_ge_W (D : UEData G p R) {m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) (hk : k ≤ D.W m₁) :
    D.W m₁ + k * D.W m₁ ≤ D.inPoly.eval m₂ := by
  have hW : D.W m₁ ≤ D.W_poly.eval m₂ := (D.W_mono hm).trans (D.W_le_W_poly m₂)
  have hsq : k * D.W m₁ ≤ D.W_poly.eval m₂ ^ 2 := by
    calc k * D.W m₁ ≤ D.W m₁ * D.W m₁ := Nat.mul_le_mul_right _ hk
      _ ≤ D.W_poly.eval m₂ * D.W_poly.eval m₂ := Nat.mul_le_mul hW hW
      _ = D.W_poly.eval m₂ ^ 2 := (sq _).symm
  simp only [inPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
  omega

/-- Evaluation of the universal-extrapolation auxiliary-input function `f_UE`. -/
@[expose] noncomputable def ueEval (D : UEData G p R) (z inp : List Bool) : List Bool :=
  let dec := ueAuxDecoder.decode z
  let x := dec.1
  let b := dec.2.1
  let k := min dec.2.2 (D.W x.length)
  let wLen := D.W x.length
  let w := inp.take wLen
  let H := (inp.drop wLen).take (k * wLen)
  let u := LinearHash.wordHash k H w
  let val := D.gVal b x w
  ueOutEncode (D.outPoly.eval z.length) val H u

theorem ueEval_eq (D : UEData G p R) (z inp : List Bool) :
    D.ueEval z inp =
      let dec := ueAuxDecoder.decode z
      let x := dec.1
      let wLen := D.W x.length
      let k := min dec.2.2 wLen
      let w := inp.take wLen
      let H := (inp.drop wLen).take (k * wLen)
      ueOutEncode (D.outPoly.eval z.length) (D.gVal dec.2.1 x w) H (LinearHash.wordHash k H w) :=
  rfl

theorem ueEval_length (D : UEData G p R) (z inp : List Bool)
    (hinp : inp.length = D.inPoly.eval z.length) :
    (D.ueEval z inp).length = D.outPoly.eval z.length := by
  unfold ueEval
  dsimp only
  set dec := ueAuxDecoder.decode z
  set x := dec.1
  set b := dec.2.1
  set k := min dec.2.2 (D.W x.length)
  set wLen := D.W x.length
  set w := inp.take wLen
  set H := (inp.drop wLen).take (k * wLen)
  set u := LinearHash.wordHash k H w
  set val := D.gVal b x w
  have hxle : x.length ≤ z.length := length_fst_ueAuxDecoder_le z
  have hk : k ≤ D.W x.length := Nat.min_le_right _ _
  have hWin : wLen + k * wLen ≤ inp.length := by
    rw [hinp]; exact D.inPoly_ge_W hxle hk
  have hwLen : w.length = wLen := by simp [w]; omega
  have hHLen : H.length = k * wLen := by simp [H]; omega
  have huLen : u.length = k := LinearHash.length_wordHash k H w
  have hcLe : D.cLen x.length ≤ w.length := by rw [hwLen]; exact Nat.le_add_right _ _
  have hvalLe : val.length ≤ D.qB.eval z.length :=
    (length_valOf_le b (D.length_pickQuery_enc_le x w hcLe)).trans (s2_poly_eval_mono hxle)
  have hWle : wLen ≤ D.W_poly.eval z.length :=
    (D.W_mono hxle).trans (D.W_le_W_poly z.length)
  have hkWle : k * wLen ≤ D.W_poly.eval z.length ^ 2 := by
    calc k * wLen ≤ wLen * wLen := Nat.mul_le_mul_right _ hk
      _ ≤ D.W_poly.eval z.length * D.W_poly.eval z.length := Nat.mul_le_mul hWle hWle
      _ = D.W_poly.eval z.length ^ 2 := (sq _).symm
  have hkle : k ≤ D.W_poly.eval z.length := hk.trans hWle
  apply length_ueOutEncode
  simp only [length_encPair, encBits_apply, outPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  omega

/-! ### Polynomial-time certificates for parameters and `ueEval` -/

private theorem ue_poly_cLen (D : UEData G p R) :
    ComputableInPolyTime D.cLen encUnary encUnary :=
  ComputableInPolyTime.unary_eval D.R_amp.coinPoly

private theorem ue_poly_Q (D : UEData G p R) :
    ComputableInPolyTime D.Q encUnary encUnary := by
  have h := ComputableInPolyTime.unary_eval (Polynomial.C majorityReps * D.qB + 1)
  convert h using 1; funext m; simp [Q, Q0]

private theorem ue_poly_tLen (D : UEData G p R) :
    ComputableInPolyTime D.tLen encUnary encUnary :=
  (ComputableInPolyTime.unary_clog_const 2).comp D.ue_poly_Q

private theorem ue_poly_W (D : UEData G p R) :
    ComputableInPolyTime D.W encUnary encUnary :=
  ComputableInPolyTime.unary_add.comp (D.ue_poly_cLen.prod D.ue_poly_tLen)

private theorem ue_poly_T (D : UEData G p R) :
    ComputableInPolyTime D.T encUnary encUnary := by
  have h1 := D.ue_poly_tLen
  have h2 := D.ue_poly_W
  unfold T
  fun_prop

private theorem ue_poly_B (D : UEData G p R) :
    ComputableInPolyTime D.B encUnary encUnary := by
  have hW := D.ue_poly_W
  unfold B
  fun_prop

private theorem ue_poly_perQ (D : UEData G p R) :
    ComputableInPolyTime D.perQ encUnary encUnary := by
  have hW := D.ue_poly_W
  have hT := D.ue_poly_T
  unfold perQ
  fun_prop

private theorem ue_poly_coinsPerQ (D : UEData G p R) :
    ComputableInPolyTime D.coinsPerQ encUnary encUnary := by
  have hP := D.ue_poly_perQ
  have hB := D.ue_poly_B
  unfold coinsPerQ
  fun_prop

private theorem poly_ueOutEncode :
    ComputableInPolyTime
      (fun a : ℕ × List Bool × List Bool × List Bool => ueOutEncode a.1 a.2.1 a.2.2.1 a.2.2.2)
      (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits := by
  let encIn := encPair encUnary (encPair encBits (encPair encBits encBits))
  have hcore : ComputableInPolyTime
      (fun a : ℕ × List Bool × List Bool × List Bool =>
        encPair encBits (encPair encBits encBits) (a.2.1, (a.2.2.1, a.2.2.2)))
      encIn encBits :=
    (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encBits encBits))).of_enc_eq
      (encD := encBits) fun _ => rfl
  have hpad : ComputableInPolyTime
      (fun a : ℕ × List Bool × List Bool × List Bool =>
        List.replicate (a.1 -
          (2 * (encPair encBits (encPair encBits encBits) (a.2.1, (a.2.2.1, a.2.2.2))).length +
            1)) false) encIn encBits := by
    have hfst : ComputableInPolyTime (fun a : ℕ × List Bool × List Bool × List Bool => a.1)
        encIn encUnary := ComputableInPolyTime.fst encUnary _
    have hlen : ComputableInPolyTime
        (fun a : ℕ × List Bool × List Bool × List Bool =>
          (encPair encBits (encPair encBits encBits) (a.2.1, (a.2.2.1, a.2.2.2))).length)
        encIn encUnary := by fun_prop
    have hdiff : ComputableInPolyTime
        (fun a : ℕ × List Bool × List Bool × List Bool =>
          a.1 - (2 * (encPair encBits (encPair encBits encBits)
            (a.2.1, (a.2.2.1, a.2.2.2))).length + 1)) encIn encUnary := by fun_prop
    exact (ComputableInPolyTime.bitsReplicate false).comp hdiff
  exact (hcore.prod hpad).of_enc_eq (encD := encBits) fun _ => rfl

private theorem poly_valOf :
    ComputableInPolyTime (fun a : Bool × (List Bool × List Bool) => valOf a.1 a.2)
      (encPair encBool (encPair encBits encBits)) encBits := by
  have hb : ComputableInPolyTime (fun a : Bool × (List Bool × List Bool) => a.1)
      (encPair encBool (encPair encBits encBits)) encBool := ComputableInPolyTime.fst encBool _
  have ht : ComputableInPolyTime
      (fun a : Bool × (List Bool × List Bool) => encPair encBits encBits a.2)
      (encPair encBool (encPair encBits encBits)) encBits :=
    (ComputableInPolyTime.snd encBool (encPair encBits encBits)).of_enc_eq
      (encD := encBits) fun _ => rfl
  have hf : ComputableInPolyTime (fun a : Bool × (List Bool × List Bool) => a.2.1)
      (encPair encBool (encPair encBits encBits)) encBits := by fun_prop
  simpa only [valOf] using ComputableInPolyTime.ite hb ht hf

theorem ueEval_polyTime (D : UEData G p R) :
    ComputableInPolyTime (fun q : List Bool × List Bool => D.ueEval q.1 q.2)
      (encPair encBits encBits) encBits := by
  have hdec := ueAuxDecoder.computableInPolyTime
  have hcLen := D.ue_poly_cLen
  have hQ := D.ue_poly_Q
  have hW := D.ue_poly_W
  have hR := D.R_amp.queryGen_polyTime
  have houtP := ComputableInPolyTime.unary_eval D.outPoly
  have hx : ComputableInPolyTime (fun q : List Bool × List Bool => (ueAuxDecoder.decode q.1).1)
      (encPair encBits encBits) encBits := by fun_prop
  have hb : ComputableInPolyTime (fun q : List Bool × List Bool => (ueAuxDecoder.decode q.1).2.1)
      (encPair encBits encBits) encBool := by fun_prop
  have hk : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        min (ueAuxDecoder.decode q.1).2.2 (D.W (ueAuxDecoder.decode q.1).1.length))
      (encPair encBits encBits) encUnary := by
    have hkRaw : ComputableInPolyTime
        (fun q : List Bool × List Bool => (ueAuxDecoder.decode q.1).2.2)
        (encPair encBits encBits) encUnary := by fun_prop
    have hwLen : ComputableInPolyTime
        (fun q : List Bool × List Bool => D.W (ueAuxDecoder.decode q.1).1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    exact (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_le.comp (hkRaw.prod hwLen)) hkRaw hwLen).of_enc_eq
      fun q => congrArg encUnary (by simp [min_def])
  have hw : ComputableInPolyTime
      (fun q : List Bool × List Bool => q.2.take (D.W (ueAuxDecoder.decode q.1).1.length))
      (encPair encBits encBits) encBits := by fun_prop
  have hH : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        (q.2.drop (D.W (ueAuxDecoder.decode q.1).1.length)).take
          (min (ueAuxDecoder.decode q.1).2.2 (D.W (ueAuxDecoder.decode q.1).1.length) *
            D.W (ueAuxDecoder.decode q.1).1.length))
      (encPair encBits encBits) encBits := by fun_prop
  have hu : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        LinearHash.wordHash
          (min (ueAuxDecoder.decode q.1).2.2 (D.W (ueAuxDecoder.decode q.1).1.length))
          ((q.2.drop (D.W (ueAuxDecoder.decode q.1).1.length)).take
            (min (ueAuxDecoder.decode q.1).2.2 (D.W (ueAuxDecoder.decode q.1).1.length) *
              D.W (ueAuxDecoder.decode q.1).1.length))
          (q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)))
      (encPair encBits encBits) encBits :=
    LinearHash.computableInPolyTime_wordHash hk hH hw
  have hjUnary : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        ofBits ((q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)).drop
          (D.cLen (ueAuxDecoder.decode q.1).1.length)))
      (encPair encBits encBits) encUnary := by
    have hjNat : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          ofBits ((q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)).drop
            (D.cLen (ueAuxDecoder.decode q.1).1.length)))
        (encPair encBits encBits) encNat := by fun_prop
    have hcap : ComputableInPolyTime
        (fun q : List Bool × List Bool => 2 * D.Q (ueAuxDecoder.decode q.1).1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    refine (ComputableInPolyTime.binary_min_unary' hcap hjNat).of_enc_eq fun q =>
      congrArg encUnary ?_
    have hlt : ∀ bs : List Bool, ofBits bs < 2 ^ bs.length := by
      intro bs
      induction bs with
      | nil => simp [ofBits]
      | cons b bs ih =>
        simp only [ofBits, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
        cases b <;> simp [Nat.bit] <;> omega
    have hlt' := hlt ((q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)).drop
      (D.cLen (ueAuxDecoder.decode q.1).1.length))
    have hlen : ((q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)).drop
        (D.cLen (ueAuxDecoder.decode q.1).1.length)).length ≤
        D.tLen (ueAuxDecoder.decode q.1).1.length := by simp [W]; omega
    have h1 : ofBits ((q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)).drop
        (D.cLen (ueAuxDecoder.decode q.1).1.length)) ≤
        2 * D.Q (ueAuxDecoder.decode q.1).1.length :=
      ((lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by decide) hlen)).le).trans
        (D.M_le_two_Q _)
    exact (Nat.min_eq_right h1).symm
  have hqs : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        D.R_amp.queryGen ((ueAuxDecoder.decode q.1).1,
          (q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)).take
            (D.cLen (ueAuxDecoder.decode q.1).1.length)))
      (encPair encBits encBits) (encList (encPair encBits encBits)) := by fun_prop
  have hpick : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        D.pickQuery (ueAuxDecoder.decode q.1).1
          (q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)))
      (encPair encBits encBits) (encPair encBits encBits) := by
    have hget : ComputableInPolyTime
        (fun p : List (List Bool × List Bool) × ℕ => p.1.getD p.2 ([], []))
        (encPair (encList (encPair encBits encBits)) encUnary) (encPair encBits encBits) :=
      ComputableInPolyTime.listGetD ([], [])
    simpa only [Function.comp_def, pickQuery] using hget.comp (hqs.prod hjUnary)
  have hval : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        D.gVal (ueAuxDecoder.decode q.1).2.1 (ueAuxDecoder.decode q.1).1
          (q.2.take (D.W (ueAuxDecoder.decode q.1).1.length)))
      (encPair encBits encBits) encBits :=
    poly_valOf.comp (hb.prod hpick)
  have houtLen : ComputableInPolyTime
      (fun q : List Bool × List Bool => D.outPoly.eval q.1.length)
      (encPair encBits encBits) encUnary := by fun_prop
  simpa only [ueEval, Function.comp_def] using
    poly_ueOutEncode.comp (houtLen.prod (hval.prod (hH.prod hu)))

/-- The universal-extrapolation auxiliary-input function `f_UE`. -/
@[expose] noncomputable def ueAIF (D : UEData G p R) : AuxInputFunction where
  inputLen := fun m => D.inPoly.eval m
  outputLen := fun m => D.outPoly.eval m
  eval := D.ueEval
  polyTime := D.ueEval_polyTime
  inputLen_poly := ComputableInPolyTime.unary_eval D.inPoly
  outputLen_poly := ComputableInPolyTime.unary_eval D.outPoly
  inputLen_polyRelated := ⟨1, 1, fun k => by
    simp only [inPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow, pow_one,
      one_mul]
    omega⟩
  outputLen_polyRelated := ⟨1, 1, fun k => by
    simp only [outPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, pow_one, one_mul]
    omega⟩
  inputLen_mono := fun _ _ h => s2_poly_eval_mono h
  outputLen_mono := fun _ _ h => s2_poly_eval_mono h
  length_eval := D.ueEval_length

theorem ueAIF_eq (D : UEData G p R) :
    D.ueAIF.eval = D.ueEval ∧ D.ueAIF.inputLen = fun m => D.inPoly.eval m :=
  ⟨rfl, rfl⟩

/-! ### Nonadaptive reduction `ueReduction` from `L` to inverting `ueAIF` -/

/-- Build the `perQ |x|` parallel oracle queries to `ueAIF` for a single `R_amp` query `q`
using coin block `block` of length `coinsPerQ |x|`. -/
@[expose] noncomputable def ueQueriesForOne (D : UEData G p R) (x : List Bool)
    (q : List Bool × List Bool) (block : List Bool) : List (List Bool × List Bool) :=
  let wLen := D.W x.length
  let tCnt := D.T x.length
  let bLen := D.B x.length
  [false, true].flatMap fun b =>
    let val := valOf b q
    (List.range (wLen + 1)).flatMap fun k =>
      let aux := ueAuxEncode x b k
      let outLen := D.outPoly.eval aux.length
      (List.range tCnt).map fun j =>
        let idx := ((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j
        let seg := (block.drop (idx * bLen)).take bLen
        let H := seg.take (k * wLen)
        let u := (seg.drop (k * wLen)).take k
        (aux, ueOutEncode outLen val H u)

theorem ueQueriesForOne_eq (D : UEData G p R) (x : List Bool)
    (q : List Bool × List Bool) (block : List Bool) :
    D.ueQueriesForOne x q block =
      let wLen := D.W x.length
      let tCnt := D.T x.length
      let bLen := D.B x.length
      [false, true].flatMap fun b =>
        let val := valOf b q
        (List.range (wLen + 1)).flatMap fun k =>
          let aux := ueAuxEncode x b k
          let outLen := D.outPoly.eval aux.length
          (List.range tCnt).map fun j =>
            let idx := ((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j
            let seg := (block.drop (idx * bLen)).take bLen
            let H := seg.take (k * wLen)
            let u := (seg.drop (k * wLen)).take k
            (aux, ueOutEncode outLen val H u) := rfl

theorem length_ueQueriesForOne (D : UEData G p R) (x : List Bool) (q : List Bool × List Bool)
    (block : List Bool) :
    (D.ueQueriesForOne x q block).length = D.perQ x.length := by
  simp only [ueQueriesForOne, perQ, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- Check whether `ans` is a valid `ueAIF` preimage of `(aux, target)`. -/
@[expose] noncomputable def ueCheckInv (D : UEData G p R) (aux target ans : List Bool) : Bool :=
  decide (ans.length = D.inPoly.eval aux.length) && decide (D.ueEval aux ans == target)

theorem ueCheckInv_eq (D : UEData G p R) (aux target ans : List Bool) :
    D.ueCheckInv aux target ans =
      (decide (ans.length = D.inPoly.eval aux.length) && decide (D.ueEval aux ans == target)) :=
  rfl

/-- Given a block of `perQ |x|` oracle answers and the same `block` of coins for one `R_amp` query
`q = (z, y)`, compute the estimated log-preimage-size `hat_k(b)` as the largest `k ∈ {0, ..., W}`
whose empirical inversion count satisfies `3 * T ≤ 8 * hits`. -/
@[expose] noncomputable def ueHatK (D : UEData G p R) (x : List Bool) (q : List Bool × List Bool)
    (block : List Bool) (ans : List (List Bool)) (b : Bool) : ℕ :=
  let wLen := D.W x.length
  let tCnt := D.T x.length
  let bLen := D.B x.length
  let val := valOf b q
  (((List.range (wLen + 1)).filter fun k =>
    let aux := ueAuxEncode x b k
    let outLen := D.outPoly.eval aux.length
    let hits := ((List.range tCnt).filter fun j =>
      let idx := ((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j
      let seg := (block.drop (idx * bLen)).take bLen
      let H := seg.take (k * wLen)
      let u := (seg.drop (k * wLen)).take k
      D.ueCheckInv aux (ueOutEncode outLen val H u) (ans.getD idx [])).length
    decide (3 * tCnt ≤ 8 * hits)).reverse).getD 0 0

theorem ueHatK_eq (D : UEData G p R) (x : List Bool) (q : List Bool × List Bool)
    (block : List Bool) (ans : List (List Bool)) (b : Bool) :
    D.ueHatK x q block ans b =
      let wLen := D.W x.length
      let tCnt := D.T x.length
      let bLen := D.B x.length
      let val := valOf b q
      (((List.range (wLen + 1)).filter fun k =>
        let aux := ueAuxEncode x b k
        let outLen := D.outPoly.eval aux.length
        let hits := ((List.range tCnt).filter fun j =>
          let idx := ((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j
          let seg := (block.drop (idx * bLen)).take bLen
          let H := seg.take (k * wLen)
          let u := (seg.drop (k * wLen)).take k
          D.ueCheckInv aux (ueOutEncode outLen val H u) (ans.getD idx [])).length
        decide (3 * tCnt ≤ 8 * hits)).reverse).getD 0 0 := rfl

/-- Simulated avoider answer for a single `R_amp` query `q = (z, y)` from its `block` of coins
and `perQ |x|` oracle answers `ans`. -/
@[expose] noncomputable def ueSimOne (D : UEData G p R) (x : List Bool) (q : List Bool × List Bool)
    (block : List Bool) (ans : List (List Bool)) : Bool :=
  if D.isSmall x.length q.1 && decide (q.1.length ≤ D.qB.eval x.length) then
    decide (((BitString.enumList (D.smallN x q.1)).filter fun s =>
      decide (G.eval q.1 s == q.2)).length = 0)
  else
    let k0 := D.ueHatK x q block ans false
    let k1 := D.ueHatK x q block ans true
    decide (k1 + G.inputLen q.1.length + D.tLen x.length + 15 < k0)

theorem ueSimOne_eq (D : UEData G p R) (x : List Bool) (q : List Bool × List Bool)
    (block : List Bool) (ans : List (List Bool)) :
    D.ueSimOne x q block ans =
      if D.isSmall x.length q.1 && decide (q.1.length ≤ D.qB.eval x.length) then
        decide (((BitString.enumList (D.smallN x q.1)).filter fun s =>
          decide (G.eval q.1 s == q.2)).length = 0)
      else
        let k0 := D.ueHatK x q block ans false
        let k1 := D.ueHatK x q block ans true
        decide (k1 + G.inputLen q.1.length + D.tLen x.length + 15 < k0) := rfl

/-- Coin polynomial for `ueReduction`. -/
@[expose] noncomputable def ueCoinPoly (D : UEData G p R) : Polynomial ℕ :=
  let q0P := Polynomial.C majorityReps * D.qB
  let tP := Polynomial.C 8 * (Polynomial.C 11 + (q0P + 1) + D.W_poly)
  D.R_amp.coinPoly + q0P * (Polynomial.C 2 * (D.W_poly + 1) * tP * (D.W_poly ^ 2 + D.W_poly))

theorem ueCoinPoly_ge (D : UEData G p R) (m : ℕ) :
    D.cLen m + D.Q0 m * D.coinsPerQ m ≤ D.ueCoinPoly.eval m := by
  have ht : D.tLen m ≤ D.Q m := D.tLen_le_Q m
  have hW : D.W m ≤ D.W_poly.eval m := D.W_le_W_poly m
  have hT : D.T m ≤ 8 * (11 + (majorityReps * D.qB.eval m + 1) + D.W_poly.eval m) := by
    simp only [T, Q, Q0] at ht ⊢
    omega
  have hB : D.B m ≤ D.W_poly.eval m ^ 2 + D.W_poly.eval m := by
    simp only [B, sq]
    exact Nat.add_le_add (Nat.mul_le_mul hW hW) hW
  have hperQ : D.perQ m ≤
      2 * (D.W_poly.eval m + 1) *
        (8 * (11 + (majorityReps * D.qB.eval m + 1) + D.W_poly.eval m)) := by
    simp only [perQ]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hW 1)) hT
  have hcpq : D.coinsPerQ m ≤
      2 * (D.W_poly.eval m + 1) *
        (8 * (11 + (majorityReps * D.qB.eval m + 1) + D.W_poly.eval m)) *
        (D.W_poly.eval m ^ 2 + D.W_poly.eval m) :=
    Nat.mul_le_mul hperQ hB
  simp only [ueCoinPoly, cLen, Q0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_pow]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcpq) _

/-- Query generator of the nonadaptive reduction `ueReduction`. -/
@[expose] noncomputable def ueQueryGen (D : UEData G p R) (xr : List Bool × List Bool) :
    List (List Bool × List Bool) :=
  let x := xr.1
  let rMain := xr.2.take (D.cLen x.length)
  let rSim := xr.2.drop (D.cLen x.length)
  let qs := D.R_amp.queryGen (x, rMain)
  let cBlock := D.coinsPerQ x.length
  qs.zipIdx.flatMap fun (q, i) =>
    D.ueQueriesForOne x q ((rSim.drop (i * cBlock)).take cBlock)

/-- Combiner of the nonadaptive reduction `ueReduction`. -/
@[expose] noncomputable def ueCombine (D : UEData G p R)
    (pIn : (List Bool × List Bool) × List (List Bool)) : Bool :=
  let x := pIn.1.1
  let rMain := pIn.1.2.take (D.cLen x.length)
  let rSim := pIn.1.2.drop (D.cLen x.length)
  let qs := D.R_amp.queryGen (x, rMain)
  let cBlock := D.coinsPerQ x.length
  let qCnt := D.perQ x.length
  let simAns := qs.zipIdx.map fun (q, i) =>
    D.ueSimOne x q ((rSim.drop (i * cBlock)).take cBlock)
      ((pIn.2.drop (i * qCnt)).take qCnt)
  D.R_amp.combine ((x, rMain), simAns)

/-! ### Polynomial-time certificates for `ueQueryGen` and `ueCombine` -/

private theorem two_pow_smallN_le (D : UEData G p R) (x z : List Bool) :
    2 ^ D.smallN x z ≤
      (2 ^ 25 * (2 * (majorityReps * D.qB.eval x.length + 1)) *
        p.eval (D.sG.eval (D.qB.eval x.length))) ^ D.cε := by
  unfold smallN
  split_ifs with h
  · simp only [Bool.and_eq_true, isSmall, decide_eq_true_eq] at h
    rcases h with ⟨hgap, hzle⟩
    have hn_le : G.inputLen z.length ≤ D.cε * (G.outputLen z.length - G.inputLen z.length) :=
      D.hcε_stretch z.length
    have hpow1 : 2 ^ G.inputLen z.length ≤
        (2 ^ (G.outputLen z.length - G.inputLen z.length)) ^ D.cε := by
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) hn_le
    have hlog : 2 ^ Nat.log 2 (p.eval (G.inputLen z.length)) ≤
        p.eval (G.inputLen z.length) :=
      Nat.pow_log_le_self 2 (D.hp _).ne'
    have hpow2 : 2 ^ (G.outputLen z.length - G.inputLen z.length) ≤
        2 ^ 25 * D.M x.length * p.eval (G.inputLen z.length) := by
      calc 2 ^ (G.outputLen z.length - G.inputLen z.length)
          ≤ 2 ^ D.thresh x.length (G.inputLen z.length) := Nat.pow_le_pow_right (by decide) hgap
        _ = 2 ^ 25 * 2 ^ D.tLen x.length * 2 ^ Nat.log 2 (p.eval (G.inputLen z.length)) := by
            simp only [thresh]; rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ 25 * D.M x.length * p.eval (G.inputLen z.length) :=
            Nat.mul_le_mul_left _ hlog
    have hMle : D.M x.length ≤ 2 * (majorityReps * D.qB.eval x.length + 1) := by
      simpa [Q, Q0] using D.M_le_two_Q x.length
    have hple : p.eval (G.inputLen z.length) ≤ p.eval (D.sG.eval (D.qB.eval x.length)) := by
      apply s2_poly_eval_mono
      exact (G.inputLen_mono hzle).trans (D.hsG _)
    have hbase : 2 ^ (G.outputLen z.length - G.inputLen z.length) ≤
        2 ^ 25 * (2 * (majorityReps * D.qB.eval x.length + 1)) *
          p.eval (D.sG.eval (D.qB.eval x.length)) :=
      hpow2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hMle) hple)
    exact hpow1.trans (Nat.pow_le_pow_left hbase D.cε)
  · simp only [pow_zero]
    exact Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (D.hp _))

private theorem poly_ueAuxEncode :
    ComputableInPolyTime (fun a : List Bool × Bool × ℕ => ueAuxEncode a.1 a.2.1 a.2.2)
      (encPair encBits (encPair encBool encUnary)) encBits :=
  (ComputableInPolyTime.id' (encIn := encPair encBits (encPair encBool encUnary))).of_enc_eq
    (encD := encBits) fun _ => rfl

/-- Single oracle query to `ueAIF` at slot `(b, k, j)` extracted from coin block `block`. -/
@[expose] noncomputable def ueQueryAt (D : UEData G p R) (x : List Bool)
    (q : List Bool × List Bool) (block : List Bool) (b : Bool) (k j : ℕ) :
    List Bool × List Bool :=
  let wLen := D.W x.length
  let tCnt := D.T x.length
  let bLen := D.B x.length
  let aux := ueAuxEncode x b k
  let outLen := D.outPoly.eval aux.length
  let idx := ((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j
  let seg := (block.drop (idx * bLen)).take bLen
  let H := seg.take (k * wLen)
  let u := (seg.drop (k * wLen)).take k
  (aux, ueOutEncode outLen (valOf b q) H u)

theorem ueQueryAt_eq (D : UEData G p R) (x : List Bool)
    (q : List Bool × List Bool) (block : List Bool) (b : Bool) (k j : ℕ) :
    D.ueQueryAt x q block b k j =
      let wLen := D.W x.length
      let tCnt := D.T x.length
      let bLen := D.B x.length
      let aux := ueAuxEncode x b k
      let outLen := D.outPoly.eval aux.length
      let idx := ((if b then 1 else 0) * (wLen + 1) + k) * tCnt + j
      let seg := (block.drop (idx * bLen)).take bLen
      let H := seg.take (k * wLen)
      let u := (seg.drop (k * wLen)).take k
      (aux, ueOutEncode outLen (valOf b q) H u) := rfl

private theorem ueQueryAt_polyTime (D : UEData G p R) :
    ComputableInPolyTime
      (fun s : (List Bool × (List Bool × List Bool) × List Bool) × (Bool × ℕ × ℕ) =>
        D.ueQueryAt s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2.1 s.2.2.2)
      (encPair (encPair encBits (encPair (encPair encBits encBits) encBits))
        (encPair encBool (encPair encUnary encUnary)))
      (encPair encBits encBits) := by
  have hW := D.ue_poly_W
  have hT := D.ue_poly_T
  have hB := D.ue_poly_B
  have houtP := ComputableInPolyTime.unary_eval D.outPoly
  have haux := poly_ueAuxEncode
  have hval := poly_valOf
  have hout := poly_ueOutEncode
  let encS := encPair (encPair encBits (encPair (encPair encBits encBits) encBits))
    (encPair encBool (encPair encUnary encUnary))
  have hauxS : ComputableInPolyTime
      (fun s : (List Bool × (List Bool × List Bool) × List Bool) × (Bool × ℕ × ℕ) =>
        ueAuxEncode s.1.1 s.2.1 s.2.2.1) encS encBits := by fun_prop
  have houtLenS : ComputableInPolyTime
      (fun s : (List Bool × (List Bool × List Bool) × List Bool) × (Bool × ℕ × ℕ) =>
        D.outPoly.eval (ueAuxEncode s.1.1 s.2.1 s.2.2.1).length) encS encUnary := by fun_prop
  have hvalS : ComputableInPolyTime
      (fun s : (List Bool × (List Bool × List Bool) × List Bool) × (Bool × ℕ × ℕ) =>
        valOf s.2.1 s.1.2.1) encS encBits := by fun_prop
  have hsegS : ComputableInPolyTime
      (fun s : (List Bool × (List Bool × List Bool) × List Bool) × (Bool × ℕ × ℕ) =>
        (s.1.2.2.drop ((((if s.2.1 then 1 else 0) * (D.W s.1.1.length + 1) + s.2.2.1) *
          D.T s.1.1.length + s.2.2.2) * D.B s.1.1.length)).take (D.B s.1.1.length))
      encS encBits := by fun_prop
  have hHS : ComputableInPolyTime
      (fun s : (List Bool × (List Bool × List Bool) × List Bool) × (Bool × ℕ × ℕ) =>
        ((s.1.2.2.drop ((((if s.2.1 then 1 else 0) * (D.W s.1.1.length + 1) + s.2.2.1) *
          D.T s.1.1.length + s.2.2.2) * D.B s.1.1.length)).take (D.B s.1.1.length)).take
          (s.2.2.1 * D.W s.1.1.length))
      encS encBits := by fun_prop
  have huS : ComputableInPolyTime
      (fun s : (List Bool × (List Bool × List Bool) × List Bool) × (Bool × ℕ × ℕ) =>
        (((s.1.2.2.drop ((((if s.2.1 then 1 else 0) * (D.W s.1.1.length + 1) + s.2.2.1) *
          D.T s.1.1.length + s.2.2.2) * D.B s.1.1.length)).take (D.B s.1.1.length)).drop
          (s.2.2.1 * D.W s.1.1.length)).take s.2.2.1)
      encS encBits := by fun_prop
  have houtS := hout.comp (houtLenS.prod (hvalS.prod (hHS.prod huS)))
  exact (hauxS.prod houtS).of_enc_eq fun _ => rfl

private theorem ueQueriesForOne_polyTime (D : UEData G p R) :
    ComputableInPolyTime
      (fun a : List Bool × (List Bool × List Bool) × List Bool =>
        D.ueQueriesForOne a.1 a.2.1 a.2.2)
      (encPair encBits (encPair (encPair encBits encBits) encBits))
      (encList (encPair encBits encBits)) := by
  let encA := encPair encBits (encPair (encPair encBits encBits) encBits)
  have hW := D.ue_poly_W
  have hT := D.ue_poly_T
  have hqAt := D.ueQueryAt_polyTime
  have hforB : ∀ b : Bool, ComputableInPolyTime
      (fun a : List Bool × (List Bool × List Bool) × List Bool =>
        (List.range (D.W a.1.length + 1)).flatMap fun k =>
          (List.range (D.T a.1.length)).map fun j => D.ueQueryAt a.1 a.2.1 a.2.2 b k j)
      encA (encList (encPair encBits encBits)) := by
    intro b
    have hstepJ : ComputableInPolyTime
        (fun p : ((List Bool × (List Bool × List Bool) × List Bool) × ℕ) × ℕ =>
          D.ueQueryAt p.1.1.1 p.1.1.2.1 p.1.1.2.2 b p.1.2 p.2)
        (encPair (encPair encA encUnary) encUnary) (encPair encBits encBits) := by
      have harg : ComputableInPolyTime
          (fun p : ((List Bool × (List Bool × List Bool) × List Bool) × ℕ) × ℕ =>
            (p.1.1, (b, (p.1.2, p.2))))
          (encPair (encPair encA encUnary) encUnary)
          (encPair encA (encPair encBool (encPair encUnary encUnary))) := by fun_prop
      exact (hqAt.comp harg).of_enc_eq fun _ => rfl
    have hmapJ : ComputableInPolyTime
        (fun p : (List Bool × (List Bool × List Bool) × List Bool) × ℕ =>
          (List.range (D.T p.1.1.length)).map fun j =>
            D.ueQueryAt p.1.1 p.1.2.1 p.1.2.2 b p.2 j)
        (encPair encA encUnary) (encList (encPair encBits encBits)) :=
      ComputableInPolyTime.mapWith hstepJ ComputableInPolyTime.id' (by fun_prop)
    exact ComputableInPolyTime.flatMapWith hmapJ ComputableInPolyTime.id' (by fun_prop)
  have happ := (ComputableInPolyTime.listAppend (enc := encPair encBits encBits)).comp
    ((hforB false).prod (hforB true))
  exact happ.of_enc_eq fun _ => by
    simp [ueQueriesForOne, ueQueryAt, List.flatMap_cons, List.flatMap_nil]

theorem ueQueryGen_polyTime (D : UEData G p R) :
    ComputableInPolyTime D.ueQueryGen (encPair encBits encBits)
      (encList (encPair encBits encBits)) := by
  have hcLen := D.ue_poly_cLen
  have hcBlk := D.ue_poly_coinsPerQ
  have hR := D.R_amp.queryGen_polyTime
  have hQ1 := D.ueQueriesForOne_polyTime
  unfold ueQueryGen
  fun_prop

private theorem ueHatK_polyTime (D : UEData G p R) (b : Bool) :
    ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        D.ueHatK a.1.1 a.1.2 a.2.1 a.2.2 b)
      (encPair (encPair encBits (encPair encBits encBits)) (encPair encBits (encList encBits)))
      encUnary := by
  let encA := encPair (encPair encBits (encPair encBits encBits))
    (encPair encBits (encList encBits))
  have hW := D.ue_poly_W
  have hT := D.ue_poly_T
  have hinP := ComputableInPolyTime.unary_eval D.inPoly
  have hev := D.ueEval_polyTime
  have hqAt := D.ueQueryAt_polyTime
  have hchk : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => D.ueCheckInv t.1 t.2.1 t.2.2)
      (encPair encBits (encPair encBits encBits)) encBool := by
    unfold ueCheckInv
    fun_prop
  have htestJ : ComputableInPolyTime
      (fun s : (((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) × ℕ) ×
          ℕ =>
        let a := s.1.1
        let k := s.1.2
        let j := s.2
        let qPair := D.ueQueryAt a.1.1 a.1.2 a.2.1 b k j
        let idx := ((if b then 1 else 0) * (D.W a.1.1.length + 1) + k) * D.T a.1.1.length + j
        D.ueCheckInv qPair.1 qPair.2 (a.2.2.getD idx []))
      (encPair (encPair encA encUnary) encUnary) encBool := by
    let encS := encPair (encPair encA encUnary) encUnary
    have hqArg : ComputableInPolyTime
        (fun s : (((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) × ℕ) ×
            ℕ => ((s.1.1.1.1, (s.1.1.1.2, s.1.1.2.1)), (b, (s.1.2, s.2))))
        encS (encPair (encPair encBits (encPair (encPair encBits encBits) encBits))
          (encPair encBool (encPair encUnary encUnary))) := by fun_prop
    have hqP := hqAt.comp hqArg
    have hidx : ComputableInPolyTime
        (fun s : (((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) × ℕ) ×
            ℕ => ((if b then 1 else 0) * (D.W s.1.1.1.1.length + 1) + s.1.2) *
          D.T s.1.1.1.1.length + s.2) encS encUnary := by fun_prop
    have hans : ComputableInPolyTime
        (fun s : (((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) × ℕ) ×
            ℕ => s.1.1.2.2.getD
          (((if b then 1 else 0) * (D.W s.1.1.1.1.length + 1) + s.1.2) *
            D.T s.1.1.1.1.length + s.2) []) encS encBits :=
      (ComputableInPolyTime.listGetD (encA := encBits) []).comp ((by fun_prop :
        ComputableInPolyTime
          (fun s : (((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) ×
            ℕ) × ℕ => s.1.1.2.2) encS (encList encBits)).prod hidx)
    exact (hchk.comp ((hqP.fst').prod ((hqP.snd').prod hans))).of_enc_eq fun _ => rfl
  have hgoodK : ComputableInPolyTime
      (fun p : ((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) × ℕ =>
        let a := p.1
        let k := p.2
        let hits := ((List.range (D.T a.1.1.length)).filter fun j =>
          let qPair := D.ueQueryAt a.1.1 a.1.2 a.2.1 b k j
          let idx := ((if b then 1 else 0) * (D.W a.1.1.length + 1) + k) * D.T a.1.1.length + j
          D.ueCheckInv qPair.1 qPair.2 (a.2.2.getD idx [])).length
        decide (3 * D.T a.1.1.length ≤ 8 * hits))
      (encPair encA encUnary) encBool := by
    have hrange : ComputableInPolyTime
        (fun p : ((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) × ℕ =>
          List.range (D.T p.1.1.1.length))
        (encPair encA encUnary) (encList encUnary) := by fun_prop
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (p : ((List Bool × (List Bool × List Bool)) ×
            (List Bool × List (List Bool))) × ℕ) (j : ℕ) =>
        let a := p.1
        let k := p.2
        let qPair := D.ueQueryAt a.1.1 a.1.2 a.2.1 b k j
        let idx := ((if b then 1 else 0) * (D.W a.1.1.length + 1) + k) * D.T a.1.1.length + j
        D.ueCheckInv qPair.1 qPair.2 (a.2.2.getD idx []))
      hrange htestJ
    have hhits := (ComputableInPolyTime.length encUnary).comp hfilt
    have h3t : ComputableInPolyTime
        (fun p : ((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) × ℕ =>
          3 * D.T p.1.1.1.length) (encPair encA encUnary) encUnary := by fun_prop
    have h8h := (ComputableInPolyTime.const 8).unary_mul' hhits
    exact (ComputableInPolyTime.unary_le.comp (h3t.prod h8h)).of_enc_eq fun _ => rfl
  have hrangeK : ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        List.range (D.W a.1.1.length + 1)) encA (encList encUnary) := by fun_prop
  have hfiltK := ComputableInPolyTime.filterWithInput
    (test := fun (a : (List Bool × (List Bool × List Bool)) ×
          (List Bool × List (List Bool))) (k : ℕ) =>
      let hits := ((List.range (D.T a.1.1.length)).filter fun j =>
        let qPair := D.ueQueryAt a.1.1 a.1.2 a.2.1 b k j
        let idx := ((if b then 1 else 0) * (D.W a.1.1.length + 1) + k) * D.T a.1.1.length + j
        D.ueCheckInv qPair.1 qPair.2 (a.2.2.getD idx [])).length
      decide (3 * D.T a.1.1.length ≤ 8 * hits))
    hrangeK hgoodK
  have hrev := (ComputableInPolyTime.listReverse (enc := encUnary)).comp hfiltK
  have hget := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
    (hrev.prod (ComputableInPolyTime.const 0))
  exact hget.of_enc_eq fun _ => by simp [ueHatK, ueQueryAt]

private theorem ueSimOne_polyTime (D : UEData G p R) :
    ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        D.ueSimOne a.1.1 a.1.2 a.2.1 a.2.2)
      (encPair (encPair encBits (encPair encBits encBits)) (encPair encBits (encList encBits)))
      encBool := by
  let encA := encPair (encPair encBits (encPair encBits encBits))
    (encPair encBits (encList encBits))
  have htLen := D.ue_poly_tLen
  have hinG := G.inputLen_poly
  have houtG := G.outputLen_poly
  have hGev := G.polyTime
  have hpEval := ComputableInPolyTime.unary_eval p
  have hqBEval := ComputableInPolyTime.unary_eval D.qB
  have hk0 := D.ueHatK_polyTime false
  have hk1 := D.ueHatK_polyTime true
  have hcond : ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        D.isSmall a.1.1.length a.1.2.1 && decide (a.1.2.1.length ≤ D.qB.eval a.1.1.length))
      encA encBool := by
    unfold isSmall thresh
    fun_prop
  have hsmallN : ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        D.smallN a.1.1 a.1.2.1) encA encUnary := by
    unfold smallN
    exact ComputableInPolyTime.ite hcond (by fun_prop) (ComputableInPolyTime.const 0)
  have henum : ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        BitString.enumList (D.smallN a.1.1 a.1.2.1)) encA (encList encBits) := by
    apply ComputableInPolyTime.bitsEnumList_of_polyBounded hsmallN
    let Bpoly : Polynomial ℕ :=
      (Polynomial.C (2 ^ 25) * (Polynomial.C 2 * (Polynomial.C majorityReps * D.qB + 1)) *
        (p.comp (D.sG.comp D.qB))) ^ D.cε
    refine ⟨fun n => Bpoly.eval n, by fun_prop, fun a => ?_⟩
    have h1 := D.two_pow_smallN_le a.1.1 a.1.2.1
    have hx_le_enc : a.1.1.length ≤ (encA a).length := by
      simp only [encA, length_encPair, encBits_apply]
      omega
    have h2 := s2_poly_eval_mono (q := Bpoly) hx_le_enc
    have heqB : Bpoly.eval a.1.1.length =
        (2 ^ 25 * (2 * (majorityReps * D.qB.eval a.1.1.length + 1)) *
          p.eval (D.sG.eval (D.qB.eval a.1.1.length))) ^ D.cε := by
      simp [Bpoly, Polynomial.eval_comp]
    rw [heqB] at h2
    exact h1.trans h2
  have hsmallBranch : ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        decide (((BitString.enumList (D.smallN a.1.1 a.1.2.1)).filter fun s =>
          decide (G.eval a.1.2.1 s == a.1.2.2)).length = 0)) encA encBool := by
    have htestS : ComputableInPolyTime
        (fun p : ((List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool))) ×
            List Bool => decide (G.eval p.1.1.2.1 p.2 == p.1.1.2.2))
        (encPair encA encBits) encBool := by fun_prop
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)))
          (s : List Bool) => decide (G.eval a.1.2.1 s == a.1.2.2)) henum htestS
    have hlen := (ComputableInPolyTime.length encBits).comp hfilt
    exact (ComputableInPolyTime.unary_le.comp (hlen.prod (ComputableInPolyTime.const 0))).of_enc_eq
      fun _ => congrArg encBool (by simp)
  have hbigBranch : ComputableInPolyTime
      (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
        decide (D.ueHatK a.1.1 a.1.2 a.2.1 a.2.2 true + G.inputLen a.1.2.1.length +
          D.tLen a.1.1.length + 15 < D.ueHatK a.1.1 a.1.2 a.2.1 a.2.2 false)) encA encBool := by
    have hnG : ComputableInPolyTime
        (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
          G.inputLen a.1.2.1.length) encA encUnary := by fun_prop
    have htL : ComputableInPolyTime
        (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
          D.tLen a.1.1.length) encA encUnary := by fun_prop
    have hlhs : ComputableInPolyTime
        (fun a : (List Bool × (List Bool × List Bool)) × (List Bool × List (List Bool)) =>
          D.ueHatK a.1.1 a.1.2 a.2.1 a.2.2 true + G.inputLen a.1.2.1.length +
            D.tLen a.1.1.length + 15) encA encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hk1.prod hnG)).prod htL)).prod
          (ComputableInPolyTime.const 15))
    exact ComputableInPolyTime.unary_lt' hlhs hk0
  simpa only [ueSimOne] using ComputableInPolyTime.ite hcond hsmallBranch hbigBranch

theorem ueCombine_polyTime (D : UEData G p R) :
    ComputableInPolyTime D.ueCombine
      (encPair (encPair encBits encBits) (encList encBits)) encBool := by
  have hcLen := D.ue_poly_cLen
  have hcBlk := D.ue_poly_coinsPerQ
  have hqCnt := D.ue_poly_perQ
  have hR := D.R_amp.queryGen_polyTime
  have hC := D.R_amp.combine_polyTime
  have hS := D.ueSimOne_polyTime
  let encIn := encPair (encPair encBits encBits) (encList encBits)
  let encEl := encPair (encPair encBits encBits) encUnary
  let encS := encPair (encPair encBits (encPair encBits encBits))
    (encPair encBits (encList encBits))
  have harg : ComputableInPolyTime
      (fun s : ((List Bool × List Bool) × List (List Bool)) ×
          ((List Bool × List Bool) × ℕ) =>
        ((s.1.1.1, s.2.1),
         (((s.1.1.2.drop (D.cLen s.1.1.1.length)).drop
            (s.2.2 * D.coinsPerQ s.1.1.1.length)).take (D.coinsPerQ s.1.1.1.length),
          (s.1.2.drop (s.2.2 * D.perQ s.1.1.1.length)).take (D.perQ s.1.1.1.length))))
      (encPair encIn encEl) encS := by fun_prop
  have hstep : ComputableInPolyTime
      (fun s : ((List Bool × List Bool) × List (List Bool)) ×
          ((List Bool × List Bool) × ℕ) =>
        D.ueSimOne s.1.1.1 s.2.1
          (((s.1.1.2.drop (D.cLen s.1.1.1.length)).drop
            (s.2.2 * D.coinsPerQ s.1.1.1.length)).take (D.coinsPerQ s.1.1.1.length))
          ((s.1.2.drop (s.2.2 * D.perQ s.1.1.1.length)).take (D.perQ s.1.1.1.length)))
      (encPair encIn encEl) encBool :=
    (hS.comp harg).of_enc_eq fun _ => rfl
  have hzip : ComputableInPolyTime
      (fun pIn : (List Bool × List Bool) × List (List Bool) =>
        (D.R_amp.queryGen (pIn.1.1, pIn.1.2.take (D.cLen pIn.1.1.length))).zipIdx)
      encIn (encList encEl) := by fun_prop
  have hmap : ComputableInPolyTime
      (fun pIn : (List Bool × List Bool) × List (List Bool) =>
        (D.R_amp.queryGen (pIn.1.1, pIn.1.2.take (D.cLen pIn.1.1.length))).zipIdx.map
          fun (q, i) =>
            D.ueSimOne pIn.1.1 q
              (((pIn.1.2.drop (D.cLen pIn.1.1.length)).drop
                (i * D.coinsPerQ pIn.1.1.length)).take (D.coinsPerQ pIn.1.1.length))
              ((pIn.2.drop (i * D.perQ pIn.1.1.length)).take (D.perQ pIn.1.1.length)))
      encIn (encList encBool) :=
    ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hzip
  have hmain : ComputableInPolyTime
      (fun pIn : (List Bool × List Bool) × List (List Bool) =>
        (pIn.1.1, pIn.1.2.take (D.cLen pIn.1.1.length)))
      encIn (encPair encBits encBits) := by fun_prop
  exact (hC.comp (hmain.prod hmap)).of_enc_eq fun _ => rfl

/-- The nonadaptive black-box reduction from `L` to inverting `ueAIF`. -/
@[expose] noncomputable def ueReduction (D : UEData G p R) :
    NonadaptiveOraclePPT (List Bool × List Bool) (List Bool)
      (encPair encBits encBits) encBits where
  coinPoly := D.ueCoinPoly
  queryGen := D.ueQueryGen
  combine := D.ueCombine
  queryGen_polyTime := D.ueQueryGen_polyTime
  combine_polyTime := D.ueCombine_polyTime

/-! ### Single-query simulator law and exact equivalence `ueReduction.eval = R_amp.eval simQuery` -/

/-- Exact single-query simulator distribution induced by `ueReduction` on query `q` with oracle
`O`. -/
@[expose] noncomputable def simQuery (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool)
    (q : List Bool × List Bool) : PMF Bool :=
  (uniformList (D.coinsPerQ x.length)).bind fun block =>
    (sampleAnswers O (D.ueQueriesForOne x q block)).map fun ans =>
      D.ueSimOne x q block ans

theorem simQuery_eq (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool)
    (q : List Bool × List Bool) :
    D.simQuery O x q =
      (uniformList (D.coinsPerQ x.length)).bind fun block =>
        (sampleAnswers O (D.ueQueriesForOne x q block)).map fun ans =>
          D.ueSimOne x q block ans := rfl

private theorem slice_append_left_any {γ : Type} {a b : List γ} {i len : ℕ}
    (h : i + len ≤ a.length) :
    ((a ++ b).drop i).take len = (a.drop i).take len := by
  rw [List.drop_append]
  have h2 : len ≤ (a.drop i).length := by rw [List.length_drop]; omega
  rw [List.take_append_of_le_length h2]

/-- Abstract parallel simulation law for fixed-width independent query/answer blocks. -/
private theorem parallel_sim_list_law {α β γ δ : Type} (cB qC : ℕ)
    (qGen : α → List Bool → List β) (hqLen : ∀ q blk, (qGen q blk).length = qC)
    (simOne : α → List Bool → List γ → δ) (O : β → PMF γ) (qs : List α) :
    (uniformList (qs.length * cB)).bind (fun rSim =>
      (sampleAnswers O (qs.zipIdx.flatMap fun p =>
        qGen p.1 ((rSim.drop (p.2 * cB)).take cB))).map fun ans =>
        qs.zipIdx.map fun p =>
          simOne p.1 ((rSim.drop (p.2 * cB)).take cB) ((ans.drop (p.2 * qC)).take qC)) =
    sampleAnswers (fun q => (uniformList cB).bind fun blk =>
      (sampleAnswers O (qGen q blk)).map fun ans => simOne q blk ans) qs := by
  induction qs using List.reverseRecOn with
  | nil =>
    have hconst : (fun _ : List γ => ([] : List δ)) = Function.const _ [] := rfl
    simp [sampleAnswers_nil, hconst]
  | append_singleton qs q ih =>
    have hlen : (qs ++ [q]).length * cB = qs.length * cB + cB := by
      simp [Nat.add_mul]
    rw [hlen, uniformList_add]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hstep :
        (uniformList (qs.length * cB)).bind (fun rf =>
          (uniformList cB).bind fun rl =>
            (sampleAnswers O ((qs ++ [q]).zipIdx.flatMap fun p =>
              qGen p.1 (((rf ++ rl).drop (p.2 * cB)).take cB))).map fun ans =>
              (qs ++ [q]).zipIdx.map fun p =>
                simOne p.1 (((rf ++ rl).drop (p.2 * cB)).take cB)
                  ((ans.drop (p.2 * qC)).take qC)) =
        ((uniformList (qs.length * cB)).bind fun rf =>
          (sampleAnswers O (qs.zipIdx.flatMap fun p =>
            qGen p.1 ((rf.drop (p.2 * cB)).take cB))).map fun af =>
            qs.zipIdx.map fun p =>
              simOne p.1 ((rf.drop (p.2 * cB)).take cB)
                ((af.drop (p.2 * qC)).take qC)).bind fun prev =>
          ((uniformList cB).bind fun blk =>
            (sampleAnswers O (qGen q blk)).map fun ans => simOne q blk ans).map
            fun last => prev ++ [last] := by
      simp only [PMF.bind_bind]
      refine s2_bind_congr_support _ _ _ fun rf hrf => ?_
      have hrfLen : rf.length = qs.length * cB := length_of_mem_support_uniformList hrf
      have hfrontLen : (qs.zipIdx.flatMap fun p =>
          qGen p.1 ((rf.drop (p.2 * cB)).take cB)).length = qs.length * qC := by
        rw [List.length_flatMap]
        have hm : ∀ p ∈ qs.zipIdx, (qGen p.1 ((rf.drop (p.2 * cB)).take cB)).length = qC :=
          fun p _ => hqLen p.1 _
        rw [List.map_congr_left hm]
        simp
      rw [PMF.bind_map]
      simp only [Function.comp_def, PMF.map_bind, PMF.map_comp]
      rw [PMF.bind_comm (sampleAnswers O _)]
      refine s2_bind_congr_support _ _ _ fun rl hrl => ?_
      have hrlLen : rl.length = cB := length_of_mem_support_uniformList hrl
      have hzipSplit : (qs ++ [q]).zipIdx = qs.zipIdx ++ [(q, qs.length)] := by
        simp [List.zipIdx_append]
      have hqSplit :
          ((qs ++ [q]).zipIdx.flatMap fun p => qGen p.1 (((rf ++ rl).drop (p.2 * cB)).take cB)) =
          (qs.zipIdx.flatMap fun p => qGen p.1 ((rf.drop (p.2 * cB)).take cB)) ++
          qGen q rl := by
        rw [hzipSplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        congr 1
        · refine List.flatMap_congr fun p hp => ?_
          have hp2 : p.2 < qs.length := by have := List.mem_zipIdx hp; omega
          have hle : p.2 * cB + cB ≤ rf.length := by
            rw [hrfLen]
            have h1 : (p.2 + 1) * cB ≤ qs.length * cB := Nat.mul_le_mul_right cB hp2
            have h2 : (p.2 + 1) * cB = p.2 * cB + cB := Nat.succ_mul _ _
            omega
          rw [slice_append_left_any hle]
        · rw [← hrfLen, List.drop_left, ← hrlLen, List.take_length]
      rw [hqSplit, sampleAnswers_append, PMF.map_bind]
      refine s2_bind_congr_support _ _ _ fun af haf => ?_
      have hafLen : af.length = qs.length * qC := by
        rw [length_of_mem_support_sampleAnswers O _ haf, hfrontLen]
      rw [PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun al hal => ?_
      have halLen : al.length = qC := by
        rw [length_of_mem_support_sampleAnswers O _ hal, hqLen]
      simp only [Function.comp_def, hzipSplit, List.map_append, List.map_cons, List.map_nil]
      congr 1
      · refine List.map_congr_left fun p hp => ?_
        have hp2 : p.2 < qs.length := by have := List.mem_zipIdx hp; omega
        have hleR : p.2 * cB + cB ≤ rf.length := by
          rw [hrfLen]
          have h1 : (p.2 + 1) * cB ≤ qs.length * cB := Nat.mul_le_mul_right cB hp2
          have h2 : (p.2 + 1) * cB = p.2 * cB + cB := Nat.succ_mul _ _
          omega
        have hleA : p.2 * qC + qC ≤ af.length := by
          rw [hafLen]
          have h1 : (p.2 + 1) * qC ≤ qs.length * qC := Nat.mul_le_mul_right qC hp2
          have h2 : (p.2 + 1) * qC = p.2 * qC + qC := Nat.succ_mul _ _
          omega
        rw [slice_append_left_any hleR, slice_append_left_any hleA]
      · have hlastR : ((rf ++ rl).drop (qs.length * cB)).take cB = rl := by
          rw [← hrfLen, List.drop_left, ← hrlLen, List.take_length]
        have hlastA : ((af ++ al).drop (qs.length * qC)).take qC = al := by
          rw [← hafLen, List.drop_left, ← halLen, List.take_length]
        rw [hlastR, hlastA]
    rw [hstep, ih, sampleAnswers_append]
    refine s2_bind_congr_support _ _ _ fun prev _ => ?_
    simp only [sampleAnswers_cons, sampleAnswers_nil, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl

private theorem parallel_reduction_eval_eq {α β γ δ : Type} (cM q0 cB qC cTot : ℕ)
    (hle : cM + q0 * cB ≤ cTot) (mainQ : List Bool → List α)
    (hmainLen : ∀ r, r.length = cM → (mainQ r).length = q0)
    (mainComb : List Bool → List δ → Bool)
    (qGen : α → List Bool → List β) (hqLen : ∀ q blk, (qGen q blk).length = qC)
    (simOne : α → List Bool → List γ → δ) (O : β → PMF γ) :
    (uniformList cTot).bind (fun rAll =>
      let rMain := rAll.take cM
      let rSim := rAll.drop cM
      let qs := mainQ rMain
      (sampleAnswers O (qs.zipIdx.flatMap fun p =>
        qGen p.1 ((rSim.drop (p.2 * cB)).take cB))).map fun ans =>
        mainComb rMain (qs.zipIdx.map fun p =>
          simOne p.1 ((rSim.drop (p.2 * cB)).take cB) ((ans.drop (p.2 * qC)).take qC))) =
    (uniformList cM).bind fun rMain =>
      (sampleAnswers (fun q => (uniformList cB).bind fun blk =>
        (sampleAnswers O (qGen q blk)).map fun ans => simOne q blk ans) (mainQ rMain)).map
        fun simAns => mainComb rMain simAns := by
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hle
  rw [hextra, uniformList_add, uniformList_add]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine s2_bind_congr_support _ _ _ fun rMain hrMain => ?_
  have hrMainLen : rMain.length = cM := length_of_mem_support_uniformList hrMain
  have hqsLen : (mainQ rMain).length = q0 := hmainLen rMain hrMainLen
  have hdropExtra :
      (uniformList (q0 * cB)).bind (fun rSim =>
        (uniformList extra).bind fun rTail =>
          (sampleAnswers O ((mainQ (((rMain ++ rSim) ++ rTail).take cM)).zipIdx.flatMap fun p =>
            qGen p.1 (((((rMain ++ rSim) ++ rTail).drop cM).drop (p.2 * cB)).take cB))).map
            fun ans =>
              mainComb (((rMain ++ rSim) ++ rTail).take cM)
                ((mainQ (((rMain ++ rSim) ++ rTail).take cM)).zipIdx.map fun p =>
                  simOne p.1 (((((rMain ++ rSim) ++ rTail).drop cM).drop (p.2 * cB)).take cB)
                    ((ans.drop (p.2 * qC)).take qC))) =
      (uniformList (q0 * cB)).bind fun rSim =>
        (sampleAnswers O ((mainQ rMain).zipIdx.flatMap fun p =>
          qGen p.1 ((rSim.drop (p.2 * cB)).take cB))).map fun ans =>
          mainComb rMain ((mainQ rMain).zipIdx.map fun p =>
            simOne p.1 ((rSim.drop (p.2 * cB)).take cB) ((ans.drop (p.2 * qC)).take qC)) := by
    refine s2_bind_congr_support _ _ _ fun rSim hrSim => ?_
    have hrSimLen : rSim.length = q0 * cB := length_of_mem_support_uniformList hrSim
    have hconst : ∀ rTail ∈ (uniformList extra).support,
        (sampleAnswers O ((mainQ (((rMain ++ rSim) ++ rTail).take cM)).zipIdx.flatMap fun p =>
          qGen p.1 (((((rMain ++ rSim) ++ rTail).drop cM).drop (p.2 * cB)).take cB))).map
          (fun ans =>
            mainComb (((rMain ++ rSim) ++ rTail).take cM)
              ((mainQ (((rMain ++ rSim) ++ rTail).take cM)).zipIdx.map fun p =>
                simOne p.1 (((((rMain ++ rSim) ++ rTail).drop cM).drop (p.2 * cB)).take cB)
                  ((ans.drop (p.2 * qC)).take qC))) =
        (sampleAnswers O ((mainQ rMain).zipIdx.flatMap fun p =>
          qGen p.1 ((rSim.drop (p.2 * cB)).take cB))).map fun ans =>
          mainComb rMain ((mainQ rMain).zipIdx.map fun p =>
            simOne p.1 ((rSim.drop (p.2 * cB)).take cB) ((ans.drop (p.2 * qC)).take qC)) := by
      intro rTail _
      have htakeM : ((rMain ++ rSim) ++ rTail).take cM = rMain := by
        rw [List.append_assoc, ← hrMainLen, List.take_left]
      have hdropM : ((rMain ++ rSim) ++ rTail).drop cM = rSim ++ rTail := by
        rw [List.append_assoc, ← hrMainLen, List.drop_left]
      rw [htakeM, hdropM]
      have hslice : ∀ p ∈ (mainQ rMain).zipIdx,
          ((rSim ++ rTail).drop (p.2 * cB)).take cB = (rSim.drop (p.2 * cB)).take cB := by
        intro p hp
        have hp2 : p.2 < q0 := by have := List.mem_zipIdx hp; omega
        have hle' : p.2 * cB + cB ≤ rSim.length := by
          rw [hrSimLen]
          have h1 : (p.2 + 1) * cB ≤ q0 * cB := Nat.mul_le_mul_right _ hp2
          have h2 : (p.2 + 1) * cB = p.2 * cB + cB := Nat.succ_mul _ _
          omega
        exact slice_append_left_any hle'
      have hqEq :
          ((mainQ rMain).zipIdx.flatMap fun p =>
            qGen p.1 (((rSim ++ rTail).drop (p.2 * cB)).take cB)) =
          ((mainQ rMain).zipIdx.flatMap fun p => qGen p.1 ((rSim.drop (p.2 * cB)).take cB)) :=
        List.flatMap_congr fun p hp => by rw [hslice p hp]
      rw [hqEq]
      congr 1; funext ans
      congr 1
      exact List.map_congr_left fun p hp => by rw [hslice p hp]
    rw [s2_bind_congr_support _ _ _ hconst, PMF.bind_const]
  rw [hdropExtra]
  have hlaw := parallel_sim_list_law cB qC qGen hqLen simOne O (mainQ rMain)
  rw [hqsLen] at hlaw
  have hmap := congrArg (PMF.map (mainComb rMain)) hlaw
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap

/-- Running `ueReduction` with oracle `O` has the exact same output distribution as running
`R_amp` with the single-query simulator `simQuery O x`. -/
theorem ueReduction_eval_eq (D : UEData G p R)
    (O : List Bool × List Bool → PMF (List Bool)) (x : List Bool) :
    D.ueReduction.eval O x = D.R_amp.eval (D.simQuery O x) x := by
  have h := parallel_reduction_eval_eq (D.cLen x.length) (D.Q0 x.length) (D.coinsPerQ x.length)
    (D.perQ x.length) (D.ueCoinPoly.eval x.length) (D.ueCoinPoly_ge x.length)
    (fun r => D.R_amp.queryGen (x, r)) (fun r hr => D.R_amp_queryGen_length hr)
    (fun r ans => D.R_amp.combine ((x, r), ans))
    (D.ueQueriesForOne x) (D.length_ueQueriesForOne x) (D.ueSimOne x) O
  exact h

end UEData

end Papers.lipics_itcs_2021_29
