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

public import CslibFrontier.Computability.Complexity.Classes.IP.Games
public import Papers.lipics_itcs_2021_29.HeavyLight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private-Coin 4-Message Protocol Definition and Polynomial-Time Certificates

Defines the 4-message private-coin verifier `(protoShape, protoRho, protoMsg, protoDec)` for `Lᶜ`
given a nonadaptive PPT reduction `R₀` from `L` to `(3/4)`-avoiding `hsgEval G`, together with
structural slicing lemmas and plain polynomial-time certificates for `protoMsg` and `protoDec`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.BitString Cslib.BitString.LinearHash Cslib.Complexity Turing.MultiTapeTM

/-! ### Fixed-width encoding of `Option (List Bool)` -/

/-- Fixed-width encoding of an optional bitstring of length at most `qN` into exactly `2 * qN + 1`
bits: `none` maps to all `false`, while `some y` maps to `true` followed by unary length of
`y.take qN` in `qN` bits and `y.take qN` right-padded with `false` to `qN` bits. -/
@[expose] def encodeOptBits (qN : ℕ) : Option (List Bool) → List Bool
  | none => List.replicate (2 * qN + 1) false
  | some y =>
    let y' := y.take qN
    true :: (List.replicate y'.length true ++ List.replicate (qN - y'.length) false ++
      y' ++ List.replicate (qN - y'.length) false)

theorem length_encodeOptBits (qN : ℕ) (o : Option (List Bool)) :
    (encodeOptBits qN o).length = 2 * qN + 1 := by
  cases o with
  | none => simp [encodeOptBits]
  | some y =>
    have hle : (y.take qN).length ≤ qN := by simp
    simp only [encodeOptBits, List.length_cons, List.length_append, List.length_replicate]
    omega

theorem encodeOptBits_injective (qN : ℕ) {o₁ o₂ : Option (List Bool)}
    (h₁ : ∀ y, o₁ = some y → y.length ≤ qN) (h₂ : ∀ y, o₂ = some y → y.length ≤ qN)
    (heq : encodeOptBits qN o₁ = encodeOptBits qN o₂) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some y₂ =>
      simp only [encodeOptBits, List.replicate_succ] at heq
      exact absurd (List.cons.inj heq).1 Bool.false_ne_true
  | some y₁ =>
    cases o₂ with
    | none =>
      simp only [encodeOptBits, List.replicate_succ] at heq
      exact absurd (List.cons.inj heq).1.symm Bool.false_ne_true
    | some y₂ =>
      have hy₁ : y₁.take qN = y₁ := List.take_of_length_le (h₁ y₁ rfl)
      have hy₂ : y₂.take qN = y₂ := List.take_of_length_le (h₂ y₂ rfl)
      simp only [encodeOptBits, hy₁, hy₂] at heq
      have htail := (List.cons.inj heq).2
      have hlen_prefix :
          (List.replicate y₁.length true ++ List.replicate (qN - y₁.length) false).length
          = qN := by simp; have := h₁ y₁ rfl; omega
      have hlen_prefix2 :
          (List.replicate y₂.length true ++ List.replicate (qN - y₂.length) false).length
          = qN := by simp; have := h₂ y₂ rfl; omega
      have htail_assoc :
          (List.replicate y₁.length true ++ List.replicate (qN - y₁.length) false) ++
            (y₁ ++ List.replicate (qN - y₁.length) false) =
          (List.replicate y₂.length true ++ List.replicate (qN - y₂.length) false) ++
            (y₂ ++ List.replicate (qN - y₂.length) false) := by
        simpa only [List.append_assoc] using htail
      have hrep_eq : List.replicate y₁.length true ++ List.replicate (qN - y₁.length) false =
          List.replicate y₂.length true ++ List.replicate (qN - y₂.length) false := by
        have htake := congrArg (List.take qN) htail_assoc
        rwa [List.take_left' hlen_prefix, List.take_left' hlen_prefix2] at htake
      have hlen_eq : y₁.length = y₂.length := by
        have hc := congrArg (List.count true) hrep_eq
        simp only [List.count_append, List.count_replicate, BEq.rfl, ↓reduceIte] at hc
        simpa using hc
      have hpad_eq : y₁ ++ List.replicate (qN - y₁.length) false =
          y₂ ++ List.replicate (qN - y₂.length) false := by
        have hdrop := congrArg (List.drop qN) htail_assoc
        rwa [List.drop_left' hlen_prefix, List.drop_left' hlen_prefix2] at hdrop
      have hy_eq : y₁ = y₂ := by
        have ht1 := congrArg (List.take y₁.length) hpad_eq
        rw [List.take_left' rfl, hlen_eq, List.take_left' rfl] at ht1
        exact ht1
      rw [hy_eq]

theorem computableInPolyTime_encodeOptBits :
    ComputableInPolyTime (fun p : ℕ × Option (List Bool) => encodeOptBits p.1 p.2)
      (encPair encUnary (encOption encBits)) encBits := by
  let encIn := encPair encUnary (encOption encBits)
  have hqN := ComputableInPolyTime.fst encUnary (encOption encBits)
  have ho := ComputableInPolyTime.snd encUnary (encOption encBits)
  have hisSome : ComputableInPolyTime (fun p : ℕ × Option (List Bool) => p.2.isSome)
      encIn encBool := (by fun_prop : ComputableInPolyTime (fun o : Option (List Bool) => o.isSome)
      (encOption encBits) encBool).comp ho
  have hgetD : ComputableInPolyTime (fun p : ℕ × Option (List Bool) => p.2.getD [])
      encIn encBits := (by fun_prop : ComputableInPolyTime (fun o : Option (List Bool) => o.getD [])
      (encOption encBits) encBits).comp ho
  have hy' := ComputableInPolyTime.bitsTakeWithInput hgetD hqN
  have hylen := (ComputableInPolyTime.length encBool).comp hy'
  have hdiff := ComputableInPolyTime.unary_sub' hqN hylen
  have hrepT : ComputableInPolyTime (fun p : ℕ × Option (List Bool) =>
      List.replicate ((p.2.getD []).take p.1).length true) encIn encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp hylen
  have hrepF : ComputableInPolyTime (fun p : ℕ × Option (List Bool) =>
      List.replicate (p.1 - ((p.2.getD []).take p.1).length) false) encIn encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hdiff
  have hnoneBits : ComputableInPolyTime (fun p : ℕ × Option (List Bool) =>
      List.replicate (2 * p.1 + 1) false) encIn encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_succ.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hqN))
  have hsomeBits : ComputableInPolyTime (fun p : ℕ × Option (List Bool) =>
      true :: (List.replicate ((p.2.getD []).take p.1).length true ++
        List.replicate (p.1 - ((p.2.getD []).take p.1).length) false ++
        (p.2.getD []).take p.1 ++
        List.replicate (p.1 - ((p.2.getD []).take p.1).length) false)) encIn encBits := by
    have h1 := ComputableInPolyTime.bitsAppend hrepT hrepF
    have h2 := ComputableInPolyTime.bitsAppend h1 hy'
    have h3 := ComputableInPolyTime.bitsAppend h2 hrepF
    exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) h3).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.ite hisSome hsomeBits hnoneBits).of_enc_eq fun p => by
    rcases p with ⟨qN, _ | y⟩ <;> rfl

/-! ### Protocol Polynomial Schedule -/

namespace CollapseParams

variable (P : CollapseParams)

/-- Upper bound on the SLB hash bit-width for `(s, j)` queries. -/
@[expose] noncomputable def H1Poly : Polynomial ℕ :=
  P.mPoly * (P.bKPoly + 1 + P.DPoly) + Polynomial.C 5

/-- Upper bound on the SLB hash bit-width for secret `z_t` queries. -/
@[expose] noncomputable def H2Poly : Polynomial ℕ :=
  Polynomial.C 5 * P.mPoly * P.DPoly + 1

/-- Common upper bound on both SLB hash bit-widths. -/
@[expose] noncomputable def HmaxPoly : Polynomial ℕ := P.H1Poly + P.H2Poly

/-- Common witness stride for both SLB tests (`5 * m * DPoly`). -/
@[expose] noncomputable def witStridePoly : Polynomial ℕ :=
  Polynomial.C 5 * P.mPoly * P.DPoly

/-- Common seed stride for both SLB tests (`Hmax * witStride + Hmax`). -/
@[expose] noncomputable def seedStridePoly : Polynomial ℕ :=
  P.HmaxPoly * P.witStridePoly + P.HmaxPoly

/-- Seed block size per SLB instance (`2 * RSlbPoly * seedStridePoly`). -/
@[expose] noncomputable def slbSeedSlotPoly : Polynomial ℕ :=
  Polynomial.C 2 * P.RSlbPoly * P.seedStridePoly

theorem slbSeedSlotPoly_eq :
    P.slbSeedSlotPoly = Polynomial.C 2 * P.RSlbPoly * P.seedStridePoly := rfl

/-- Witness block size per SLB instance (`2 * RSlbPoly * witStridePoly`). -/
@[expose] noncomputable def slbWitSlotPoly : Polynomial ℕ :=
  Polynomial.C 2 * P.RSlbPoly * P.witStridePoly

theorem slbWitSlotPoly_eq :
    P.slbWitSlotPoly = Polynomial.C 2 * P.RSlbPoly * P.witStridePoly := rfl

/-- Total number of SLB instances (`S * qNum + T`). -/
@[expose] noncomputable def numSLBPoly : Polynomial ℕ := P.SPoly * P.qNumPoly + P.TPoly

theorem numSLBPoly_eq : P.numSLBPoly = P.SPoly * P.qNumPoly + P.TPoly := rfl

/-- Upper bound on the product affine hash output length `M_hash`. -/
@[expose] noncomputable def MubPoly : Polynomial ℕ := P.TPoly * P.DPoly + P.TPoly + Polynomial.C 12

/-- Polynomial cap for brute-force `decideImageTiny` (`4000 * Qub * (q₀ + 1)`). -/
@[expose] noncomputable def tinyCapPoly : Polynomial ℕ :=
  Polynomial.C 4000 * P.QubPoly * (P.q₀ + 1)

/-- Width of each fixed-width encoded `z_t` in Move 1 (`2 * q₀ + 1`). -/
@[expose] noncomputable def zSlotPoly : Polynomial ℕ := Polynomial.C 2 * P.q₀ + 1

theorem zSlotPoly_eq : P.zSlotPoly = Polynomial.C 2 * P.q₀ + 1 := rfl

/-- Coin block 1 length (`c_u`). -/
@[expose] noncomputable def lenU : Polynomial ℕ := P.bKPoly

theorem lenU_eq : P.lenU = P.bKPoly := rfl

/-- Coin block 2 length (`c_r`). -/
@[expose] noncomputable def lenR : Polynomial ℕ := P.SPoly * P.cRPoly

theorem lenR_eq : P.lenR = P.SPoly * P.cRPoly := rfl

/-- Coin block 3 length (`c_w`). -/
@[expose] noncomputable def lenW : Polynomial ℕ := P.TPoly * P.DPoly

theorem lenW_eq : P.lenW = P.TPoly * P.DPoly := rfl

/-- Coin block 4 length (`c_slb`). -/
@[expose] noncomputable def lenSLB : Polynomial ℕ := P.numSLBPoly * P.slbSeedSlotPoly

theorem lenSLB_eq : P.lenSLB = P.numSLBPoly * P.slbSeedSlotPoly := rfl

/-- Coin block 5 length (`c_hash`). -/
@[expose] noncomputable def lenHash : Polynomial ℕ :=
  P.MubPoly * (P.TPoly * P.DPoly) + P.MubPoly

theorem lenHash_eq : P.lenHash = P.MubPoly * (P.TPoly * P.DPoly) + P.MubPoly := rfl

/-- Total private-coin length `ρ(N)`. -/
@[expose] noncomputable def protoRho : Polynomial ℕ :=
  P.lenU + P.lenR + P.lenW + P.lenSLB + P.lenHash

theorem protoRho_eq : P.protoRho = P.lenU + P.lenR + P.lenW + P.lenSLB + P.lenHash := rfl

/-- Move 1 length (Verifier): `c_u ++ c_r ++ enc(z_0..z_{T-1})`. -/
@[expose] noncomputable def msg1Len : Polynomial ℕ := P.lenU + P.lenR + P.TPoly * P.zSlotPoly

theorem msg1Len_eq : P.msg1Len = P.lenU + P.lenR + P.TPoly * P.zSlotPoly := rfl

/-- Move 2 length (Prover): `a_{s, j}` bits + unary `b_t` blocks. -/
@[expose] noncomputable def msg2Len : Polynomial ℕ :=
  P.SPoly * P.qNumPoly + P.TPoly * (P.mPoly * P.DPoly)

theorem msg2Len_eq : P.msg2Len = P.SPoly * P.qNumPoly + P.TPoly * (P.mPoly * P.DPoly) := rfl

/-- Move 3 length (Verifier): `c_slb ++ c_hash ++ padded(hVal)`. -/
@[expose] noncomputable def msg3Len : Polynomial ℕ := P.lenSLB + P.lenHash + P.MubPoly

theorem msg3Len_eq : P.msg3Len = P.lenSLB + P.lenHash + P.MubPoly := rfl

/-- Move 4 length (Prover): SLB witness blocks + `W'`. -/
@[expose] noncomputable def msg4Len : Polynomial ℕ := P.numSLBPoly * P.slbWitSlotPoly + P.lenW

theorem msg4Len_eq : P.msg4Len = P.numSLBPoly * P.slbWitSlotPoly + P.lenW := rfl

/-- 4-message game shape `[V, P, V, P]`. -/
@[expose] noncomputable def protoShape : List (IPMove × Polynomial ℕ) :=
  [(.verifier, P.msg1Len), (.prover, P.msg2Len), (.verifier, P.msg3Len), (.prover, P.msg4Len)]

theorem theta_le_m_mul_bK_add_one (N u : ℕ) (hu : u < P.K N) :
    P.theta N u ≤ P.mPoly.eval N * (P.bK N + 1) := by
  rw [theta_eq]
  refine Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr ?_
  have hbase : P.K N + u ≤ 2 ^ (P.bK N + 1) := by
    simp only [K_eq, pow_succ] at hu ⊢; omega
  calc (P.K N + u) ^ P.mPoly.eval N
      ≤ (2 ^ (P.bK N + 1)) ^ P.mPoly.eval N := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (P.mPoly.eval N * (P.bK N + 1)) := by rw [← pow_mul, mul_comm]

theorem hExp1_le_Hmax (N u shift : ℕ) (hu : u < P.K N) :
    (P.theta N u + P.mPoly.eval N * P.D N + 4) - shift ≤ P.HmaxPoly.eval N := by
  have ht := P.theta_le_m_mul_bK_add_one N u hu
  have hbK := P.bK_le_bKPoly N
  have hD := P.D_le_DPoly N
  have h1 : P.mPoly.eval N * (P.bK N + 1) ≤ P.mPoly.eval N * (P.bKPoly.eval N + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : P.mPoly.eval N * P.D N ≤ P.mPoly.eval N * P.DPoly.eval N :=
    Nat.mul_le_mul_left _ hD
  have hsub : (P.theta N u + P.mPoly.eval N * P.D N + 4) - shift ≤
      P.theta N u + P.mPoly.eval N * P.D N + 4 := Nat.sub_le _ _
  have hH1 : P.theta N u + P.mPoly.eval N * P.D N + 4 ≤ P.H1Poly.eval N := by
    simp only [H1Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one]
    nlinarith
  have hH1le : P.H1Poly.eval N ≤ P.HmaxPoly.eval N := by
    simp only [HmaxPoly, Polynomial.eval_add]; omega
  exact hsub.trans (hH1.trans hH1le)

theorem hExp2_le_Hmax (N b : ℕ) (hb : b ≤ P.mPoly.eval N * P.D N) :
    5 * b - 2 ≤ P.HmaxPoly.eval N := by
  have hD := P.D_le_DPoly N
  have h5 : 5 * b ≤ 5 * P.mPoly.eval N * P.DPoly.eval N := by
    have : P.mPoly.eval N * P.D N ≤ P.mPoly.eval N * P.DPoly.eval N :=
      Nat.mul_le_mul_left _ hD
    nlinarith
  simp only [HmaxPoly, H2Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  omega

theorem witStride_ge_m (N : ℕ) : P.mPoly.eval N * P.D N ≤ P.witStridePoly.eval N := by
  have hD := P.D_le_DPoly N
  simp only [witStridePoly, Polynomial.eval_mul, Polynomial.eval_C]
  nlinarith

theorem witStride_ge_5m (N : ℕ) : 5 * P.mPoly.eval N * P.D N ≤ P.witStridePoly.eval N := by
  have hD := P.D_le_DPoly N
  simp only [witStridePoly, Polynomial.eval_mul, Polynomial.eval_C]
  nlinarith

theorem seedStride_ge {N h k : ℕ} (hh : h ≤ P.HmaxPoly.eval N)
    (hk : k * P.D N ≤ P.witStridePoly.eval N) :
    h * (k * P.D N) + h ≤ P.seedStridePoly.eval N := by
  simp only [seedStridePoly, Polynomial.eval_add, Polynomial.eval_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hh hk) hh

theorem numSLB_le_slbSlots (N : ℕ) : P.numSLBPoly.eval N ≤ P.slbSlotsPoly.eval N := by
  simp only [numSLBPoly, slbSlotsPoly_eq, qPoly_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one]
  nlinarith

theorem two_pow_Mtiny_le_tinyCap (N : ℕ) : 2 ^ P.Mtiny N ≤ P.tinyCapPoly.eval N := by
  have hB := P.B_le N
  simp only [Mtiny_eq, pow_succ, B_eq, tinyCapPoly, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_one] at hB ⊢
  nlinarith

theorem Mhash_le_Mub (N sumB : ℕ) (hsum : sumB ≤ P.TPoly.eval N * (P.mPoly.eval N * P.D N)) :
    (sumB + P.TPoly.eval N) / P.mPoly.eval N + 12 ≤ P.MubPoly.eval N := by
  have hm := P.mPoly_pos N
  have hD := P.D_le_DPoly N
  have hdiv : (sumB + P.TPoly.eval N) / P.mPoly.eval N ≤
      P.TPoly.eval N * P.D N + P.TPoly.eval N := by
    refine Nat.div_le_of_le_mul ?_
    have hT : P.TPoly.eval N ≤ P.mPoly.eval N * P.TPoly.eval N :=
      Nat.le_mul_of_pos_left _ hm
    nlinarith
  have hTD : P.TPoly.eval N * P.D N ≤ P.TPoly.eval N * P.DPoly.eval N :=
    Nat.mul_le_mul_left _ hD
  simp only [MubPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

end CollapseParams

/-! ### Verifier Message & Decision Functions -/

section Protocol

variable (G : AuxInputFunction)
variable (R₀ : NonadaptiveOraclePPT (List Bool) Bool encBits encBool)
variable (q₀ : Polynomial ℕ)

/-- Extract the `c_u` block from private coins `c`. -/
@[expose] noncomputable def coinU (N : ℕ) (c : List Bool) : List Bool :=
  let P := paramsOf R₀ q₀
  c.take (P.lenU.eval N)

theorem coinU_eq (N : ℕ) (c : List Bool) :
    coinU R₀ q₀ N c = c.take ((paramsOf R₀ q₀).lenU.eval N) := rfl

/-- Extract the `c_r` block from private coins `c`. -/
@[expose] noncomputable def coinR (N : ℕ) (c : List Bool) : List Bool :=
  let P := paramsOf R₀ q₀
  (c.drop (P.lenU.eval N)).take (P.lenR.eval N)

theorem coinR_eq (N : ℕ) (c : List Bool) :
    coinR R₀ q₀ N c =
      (c.drop ((paramsOf R₀ q₀).lenU.eval N)).take ((paramsOf R₀ q₀).lenR.eval N) := rfl

/-- Extract the `c_w` block from private coins `c`. -/
@[expose] noncomputable def coinW (N : ℕ) (c : List Bool) : List Bool :=
  let P := paramsOf R₀ q₀
  (c.drop (P.lenU.eval N + P.lenR.eval N)).take (P.lenW.eval N)

theorem coinW_eq (N : ℕ) (c : List Bool) :
    coinW R₀ q₀ N c =
      (c.drop ((paramsOf R₀ q₀).lenU.eval N + (paramsOf R₀ q₀).lenR.eval N)).take
        ((paramsOf R₀ q₀).lenW.eval N) := rfl

/-- Extract the `c_slb` block from private coins `c`. -/
@[expose] noncomputable def coinSLB (N : ℕ) (c : List Bool) : List Bool :=
  let P := paramsOf R₀ q₀
  (c.drop (P.lenU.eval N + P.lenR.eval N + P.lenW.eval N)).take (P.lenSLB.eval N)

theorem coinSLB_eq (N : ℕ) (c : List Bool) :
    coinSLB R₀ q₀ N c =
      (c.drop ((paramsOf R₀ q₀).lenU.eval N + (paramsOf R₀ q₀).lenR.eval N +
        (paramsOf R₀ q₀).lenW.eval N)).take ((paramsOf R₀ q₀).lenSLB.eval N) := rfl

/-- Extract the `c_hash` block from private coins `c`. -/
@[expose] noncomputable def coinHash (N : ℕ) (c : List Bool) : List Bool :=
  let P := paramsOf R₀ q₀
  (c.drop (P.lenU.eval N + P.lenR.eval N + P.lenW.eval N + P.lenSLB.eval N)).take
    (P.lenHash.eval N)

theorem coinHash_eq (N : ℕ) (c : List Bool) :
    coinHash R₀ q₀ N c =
      (c.drop ((paramsOf R₀ q₀).lenU.eval N + (paramsOf R₀ q₀).lenR.eval N +
        (paramsOf R₀ q₀).lenW.eval N + (paramsOf R₀ q₀).lenSLB.eval N)).take
        ((paramsOf R₀ q₀).lenHash.eval N) := rfl

/-- Threshold shift `u = binaryValue (c_u.take (bK N)) < K N`. -/
@[expose] noncomputable def extractU (N : ℕ) (c_u : List Bool) : ℕ :=
  let P := paramsOf R₀ q₀
  BitString.binaryValue (c_u.take (P.bK N))

theorem extractU_eq (N : ℕ) (c_u : List Bool) :
    extractU R₀ q₀ N c_u = BitString.binaryValue (c_u.take ((paramsOf R₀ q₀).bK N)) := rfl

/-- Secret concatenated seed word `W_sec = c_w.take (T * D)`. -/
@[expose] noncomputable def secretW (N : ℕ) (c_w : List Bool) : List Bool :=
  let P := paramsOf R₀ q₀
  c_w.take (P.TPoly.eval N * P.D N)

theorem secretW_eq (N : ℕ) (c_w : List Bool) :
    secretW R₀ q₀ N c_w =
      c_w.take ((paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N) := rfl

/-- The `t`-th secret seed `w_t = listRow D t W_sec`. -/
@[expose] noncomputable def secretWt (N : ℕ) (c_w : List Bool) (t : ℕ) : List Bool :=
  let P := paramsOf R₀ q₀
  listRow (P.D N) t (secretW R₀ q₀ N c_w)

theorem secretWt_eq (N : ℕ) (c_w : List Bool) (t : ℕ) :
    secretWt R₀ q₀ N c_w t =
      listRow ((paramsOf R₀ q₀).D N) t (secretW R₀ q₀ N c_w) := rfl

/-- Decode the `t`-th unary claim `b_t ∈ [0, m * D]` from prover Move 2 `m₂`. -/
@[expose] noncomputable def decodeBt (N : ℕ) (m₂ : List Bool) (t : ℕ) : ℕ :=
  let P := paramsOf R₀ q₀
  let off := P.SPoly.eval N * P.qNumPoly.eval N
  let rowW := P.mPoly.eval N * P.DPoly.eval N
  min (P.mPoly.eval N * P.D N) ((listRow rowW t (m₂.drop off)).count true)

theorem decodeBt_eq (N : ℕ) (m₂ : List Bool) (t : ℕ) :
    decodeBt R₀ q₀ N m₂ t =
      let P := paramsOf R₀ q₀
      let off := P.SPoly.eval N * P.qNumPoly.eval N
      let rowW := P.mPoly.eval N * P.DPoly.eval N
      min (P.mPoly.eval N * P.D N) ((listRow rowW t (m₂.drop off)).count true) := rfl

/-- Product affine hash output length `M_hash = (∑_t b_t + T) / m + 12`. -/
@[expose] noncomputable def computeMhash (N : ℕ) (m₂ : List Bool) : ℕ :=
  let P := paramsOf R₀ q₀
  let T := P.TPoly.eval N
  let sumB := ((List.range T).map fun t => decodeBt R₀ q₀ N m₂ t).sum
  (sumB + T) / P.mPoly.eval N + 12

theorem computeMhash_eq (N : ℕ) (m₂ : List Bool) :
    computeMhash R₀ q₀ N m₂ =
      let P := paramsOf R₀ q₀
      let T := P.TPoly.eval N
      let sumB := ((List.range T).map fun t => decodeBt R₀ q₀ N m₂ t).sum
      (sumB + T) / P.mPoly.eval N + 12 := rfl

/-- Boolean indicator `c_t` computed from `(u, b_t, z_t)` for the counting test. -/
@[expose] noncomputable def ctOf (x : List Bool) (u b : ℕ) (z : Option (List Bool)) : Bool :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let m := P.mPoly.eval N
  match z with
  | none => false
  | some y =>
    match findK G y with
    | none => false
    | some k =>
      if isTiny G R₀ q₀ N k then false
      else decide (P.theta N u + m * P.D N < b + m * (P.bK N + P.bB N + hsgInputLen G k))

theorem ctOf_eq (x : List Bool) (u b : ℕ) (z : Option (List Bool)) :
    ctOf G R₀ q₀ x u b z =
      let P := paramsOf R₀ q₀
      let N := x.length
      let m := P.mPoly.eval N
      match z with
      | none => false
      | some y =>
        match findK G y with
        | none => false
        | some k =>
          if isTiny G R₀ q₀ N k then false
          else decide (P.theta N u + m * P.D N < b + m * (P.bK N + P.bB N + hsgInputLen G k)) :=
  rfl

/-- Verifier message function `protoMsg (x, c, j, p)`:
* At `j = 0` (Move 1): sends `c_u ++ c_r ++ enc(z_0..z_{T-1})`.
* At `j = 2` (Move 3): sends `c_slb ++ c_hash ++ padded(wordAffineHash M_hash c_hash W_sec)`. -/
@[expose] noncomputable def protoMsg (inp : List Bool × List Bool × ℕ × List Bool) : List Bool :=
  let x := inp.1
  let c := inp.2.1
  let j := inp.2.2.1
  let p := inp.2.2.2
  let P := paramsOf R₀ q₀
  let N := x.length
  let c_u := coinU R₀ q₀ N c
  let c_r := coinR R₀ q₀ N c
  let c_w := coinW R₀ q₀ N c
  let c_slb := coinSLB R₀ q₀ N c
  let c_hash := coinHash R₀ q₀ N c
  if j = 0 then
    let encZ := ((List.range (P.TPoly.eval N)).map fun t =>
      encodeOptBits (q₀.eval N) (emit R₀ q₀ x (secretWt R₀ q₀ N c_w t))).flatten
    c_u ++ c_r ++ encZ
  else
    let m₂ := (p.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
    let M_hash := computeMhash R₀ q₀ N m₂
    let hVal := wordAffineHash M_hash c_hash (secretW R₀ q₀ N c_w)
    c_slb ++ c_hash ++ listRow (P.MubPoly.eval N) 0 hVal

theorem protoMsg_eq (inp : List Bool × List Bool × ℕ × List Bool) :
    protoMsg R₀ q₀ inp =
      let x := inp.1
      let c := inp.2.1
      let j := inp.2.2.1
      let p := inp.2.2.2
      let P := paramsOf R₀ q₀
      let N := x.length
      let c_u := coinU R₀ q₀ N c
      let c_r := coinR R₀ q₀ N c
      let c_w := coinW R₀ q₀ N c
      let c_slb := coinSLB R₀ q₀ N c
      let c_hash := coinHash R₀ q₀ N c
      if j = 0 then
        let encZ := ((List.range (P.TPoly.eval N)).map fun t =>
          encodeOptBits (q₀.eval N) (emit R₀ q₀ x (secretWt R₀ q₀ N c_w t))).flatten
        c_u ++ c_r ++ encZ
      else
        let m₂ := (p.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
        let M_hash := computeMhash R₀ q₀ N m₂
        let hVal := wordAffineHash M_hash c_hash (secretW R₀ q₀ N c_w)
        c_slb ++ c_hash ++ listRow (P.MubPoly.eval N) 0 hVal := rfl

/-- Effective oracle bit for run `s`, query slot `j` in `protoDec`: uses exact `decideImageTiny`
for tiny `k`, `true` when `findK = none`, and `!a_{s, j}` for non-tiny `k`. -/
@[expose] noncomputable def effectiveAns (x : List Bool) (aBit : Bool) (y : List Bool) : Bool :=
  let P := paramsOf R₀ q₀
  let N := x.length
  match findK G y with
  | none => true
  | some k =>
    if isTiny G R₀ q₀ N k then
      !(decideImageTiny G (P.tinyCapPoly.eval N) k y)
    else
      !aBit

theorem effectiveAns_eq (x : List Bool) (aBit : Bool) (y : List Bool) :
    effectiveAns G R₀ q₀ x aBit y =
      let P := paramsOf R₀ q₀
      let N := x.length
      match findK G y with
      | none => true
      | some k =>
        if isTiny G R₀ q₀ N k then
          !(decideImageTiny G (P.tinyCapPoly.eval N) k y)
        else
          !aBit := rfl

/-- Single SLB check for query slot `(s, j)` when `a_{s, j} = true`. -/
@[expose] noncomputable def checkSlot1 (x c_r c_slb m₂ m₄ : List Bool) (u s j : ℕ) : Bool :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let qNum := P.qNumPoly.eval N
  let slot := s * qNum + j
  if m₂.getD slot false then
    match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s c_r) j with
    | none => false
    | some y =>
      match findK G y with
      | none => false
      | some k =>
        if isTiny G R₀ q₀ N k then false
        else
          let m := P.mPoly.eval N
          let D := P.D N
          let hExp := (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
          let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot c_slb
          let witBlk := listRow (P.slbWitSlotPoly.eval N) slot m₄
          slbPowerAmplified (P.RSlb N) m D hExp (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) (fun w => decide (emit R₀ q₀ x w = some y)) seedBlk witBlk
  else true

theorem checkSlot1_eq (x c_r c_slb m₂ m₄ : List Bool) (u s j : ℕ) :
    checkSlot1 G R₀ q₀ x c_r c_slb m₂ m₄ u s j =
      let P := paramsOf R₀ q₀
      let N := x.length
      let qNum := P.qNumPoly.eval N
      let slot := s * qNum + j
      if m₂.getD slot false then
        match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s c_r) j with
        | none => false
        | some y =>
          match findK G y with
          | none => false
          | some k =>
            if isTiny G R₀ q₀ N k then false
            else
              let m := P.mPoly.eval N
              let D := P.D N
              let hExp := (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
              let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot c_slb
              let witBlk := listRow (P.slbWitSlotPoly.eval N) slot m₄
              slbPowerAmplified (P.RSlb N) m D hExp (P.seedStridePoly.eval N)
                (P.witStridePoly.eval N) (fun w => decide (emit R₀ q₀ x w = some y))
                seedBlk witBlk
      else true := rfl

/-- Single SLB check for secret query `t` when `b_t > 0`. -/
@[expose] noncomputable def checkSlot2 (x c_w c_slb m₂ m₄ : List Bool) (t : ℕ) : Bool :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let b_t := decodeBt R₀ q₀ N m₂ t
  if b_t = 0 then true
  else
    let m := P.mPoly.eval N
    let D := P.D N
    let z_t := emit R₀ q₀ x (secretWt R₀ q₀ N c_w t)
    let slot := P.SPoly.eval N * P.qNumPoly.eval N + t
    let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot c_slb
    let witBlk := listRow (P.slbWitSlotPoly.eval N) slot m₄
    slbPowerAmplified (P.RSlb N) (5 * m) D (5 * b_t - 2) (P.seedStridePoly.eval N)
      (P.witStridePoly.eval N) (fun w => decide (emit R₀ q₀ x w = z_t)) seedBlk witBlk

theorem checkSlot2_eq (x c_w c_slb m₂ m₄ : List Bool) (t : ℕ) :
    checkSlot2 R₀ q₀ x c_w c_slb m₂ m₄ t =
      let P := paramsOf R₀ q₀
      let N := x.length
      let b_t := decodeBt R₀ q₀ N m₂ t
      if b_t = 0 then true
      else
        let m := P.mPoly.eval N
        let D := P.D N
        let z_t := emit R₀ q₀ x (secretWt R₀ q₀ N c_w t)
        let slot := P.SPoly.eval N * P.qNumPoly.eval N + t
        let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot c_slb
        let witBlk := listRow (P.slbWitSlotPoly.eval N) slot m₄
        slbPowerAmplified (P.RSlb N) (5 * m) D (5 * b_t - 2) (P.seedStridePoly.eval N)
          (P.witStridePoly.eval N) (fun w => decide (emit R₀ q₀ x w = z_t)) seedBlk witBlk := rfl

/-- Evaluate amplified run `s` using the verifier's `effectiveAns` and prover's `a_{s, j}` bits. -/
@[expose] noncomputable def evalRunProto (x c_r m₂ : List Bool) (s : ℕ) : Bool :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let r_s := listRow (P.cRPoly.eval N) s c_r
  let qNum := P.qNumPoly.eval N
  let qN := q₀.eval N
  let c₀ := R₀.coinPoly.eval N
  decide (42 < (List.range 84).countP fun rep =>
    let r₀ := listRow c₀ rep r_s
    let qs := R₀.queryGen (x, r₀)
    let ans := qs.zipIdx.map fun (y, idx) =>
      let j := rep * qN + idx
      effectiveAns G R₀ q₀ x (m₂.getD (s * qNum + j) false) y
    R₀.combine ((x, r₀), ans))

theorem evalRunProto_eq (x c_r m₂ : List Bool) (s : ℕ) :
    evalRunProto G R₀ q₀ x c_r m₂ s =
      let P := paramsOf R₀ q₀
      let N := x.length
      let r_s := listRow (P.cRPoly.eval N) s c_r
      let qNum := P.qNumPoly.eval N
      let qN := q₀.eval N
      let c₀ := R₀.coinPoly.eval N
      decide (42 < (List.range 84).countP fun rep =>
        let r₀ := listRow c₀ rep r_s
        let qs := R₀.queryGen (x, r₀)
        let ans := qs.zipIdx.map fun (y, idx) =>
          let j := rep * qN + idx
          effectiveAns G R₀ q₀ x (m₂.getD (s * qNum + j) false) y
        R₀.combine ((x, r₀), ans)) := rfl

/-- Complete verifier decision predicate `protoDec (x, c, tr)` for `Lᶜ`. -/
@[expose] noncomputable def protoDec (inp : List Bool × List Bool × List Bool) : Bool :=
  let x := inp.1
  let c := inp.2.1
  let tr := inp.2.2
  let P := paramsOf R₀ q₀
  let N := x.length
  let c_u := coinU R₀ q₀ N c
  let c_r := coinR R₀ q₀ N c
  let c_w := coinW R₀ q₀ N c
  let c_slb := coinSLB R₀ q₀ N c
  let u := extractU R₀ q₀ N c_u
  let m₂ := (tr.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
  let m₄ := (tr.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take
    (P.msg4Len.eval N)
  let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N
  let T := P.TPoly.eval N
  let okSLB1 := (List.range S).all fun s =>
    (List.range qNum).all fun j => checkSlot1 G R₀ q₀ x c_r c_slb m₂ m₄ u s j
  let okSLB2 := (List.range T).all fun t => checkSlot2 R₀ q₀ x c_w c_slb m₂ m₄ t
  let W_claim := (m₄.drop (P.numSLBPoly.eval N * P.slbWitSlotPoly.eval N)).take (T * P.D N)
  let okW := decide (W_claim = secretW R₀ q₀ N c_w)
  let sumA := ((List.range (S * qNum)).countP fun idx => m₂.getD idx false)
  let sumC := (List.range T).countP fun t =>
    ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ t) (emit R₀ q₀ x (secretWt R₀ q₀ N c_w t))
  let okCount := decide (100 * S * P.Qpow N * sumC ≤ 100 * T * sumA + 4 * S * T)
  let falseRuns := (List.range S).countP fun s => !(evalRunProto G R₀ q₀ x c_r m₂ s)
  let okDec := decide (S ≤ 2 * falseRuns)
  okSLB1 && okSLB2 && okW && okCount && okDec

theorem protoDec_eq (inp : List Bool × List Bool × List Bool) :
    protoDec G R₀ q₀ inp =
      let x := inp.1
      let c := inp.2.1
      let tr := inp.2.2
      let P := paramsOf R₀ q₀
      let N := x.length
      let c_u := coinU R₀ q₀ N c
      let c_r := coinR R₀ q₀ N c
      let c_w := coinW R₀ q₀ N c
      let c_slb := coinSLB R₀ q₀ N c
      let u := extractU R₀ q₀ N c_u
      let m₂ := (tr.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
      let m₄ := (tr.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take
        (P.msg4Len.eval N)
      let S := P.SPoly.eval N
      let qNum := P.qNumPoly.eval N
      let T := P.TPoly.eval N
      let okSLB1 := (List.range S).all fun s =>
        (List.range qNum).all fun j => checkSlot1 G R₀ q₀ x c_r c_slb m₂ m₄ u s j
      let okSLB2 := (List.range T).all fun t => checkSlot2 R₀ q₀ x c_w c_slb m₂ m₄ t
      let W_claim := (m₄.drop (P.numSLBPoly.eval N * P.slbWitSlotPoly.eval N)).take (T * P.D N)
      let okW := decide (W_claim = secretW R₀ q₀ N c_w)
      let sumA := ((List.range (S * qNum)).countP fun idx => m₂.getD idx false)
      let sumC := (List.range T).countP fun t =>
        ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ t) (emit R₀ q₀ x (secretWt R₀ q₀ N c_w t))
      let okCount := decide (100 * S * P.Qpow N * sumC ≤ 100 * T * sumA + 4 * S * T)
      let falseRuns := (List.range S).countP fun s => !(evalRunProto G R₀ q₀ x c_r m₂ s)
      let okDec := decide (S ≤ 2 * falseRuns)
      okSLB1 && okSLB2 && okW && okCount && okDec := rfl

/-! ### Structural Run Lemma -/

/-- Explicit 4-message expansion of `IPGame.run` on `protoShape`. -/
theorem protoRun_eq (x c : List Bool) (P_prov : ℕ → List Bool → List Bool) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let m₁ := List.ofFn (BitString.ofList (P.msg1Len.eval N) (protoMsg R₀ q₀ (x, c, 0, [])))
    let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (P_prov 1 m₁))
    let m₃ := List.ofFn (BitString.ofList (P.msg3Len.eval N) (protoMsg R₀ q₀ (x, c, 2, m₁ ++ m₂)))
    let m₄ := List.ofFn (BitString.ofList (P.msg4Len.eval N) (P_prov 3 (m₁ ++ m₂ ++ m₃)))
    IPGame.run (fun j p => protoMsg R₀ q₀ (x, c, j, p)) P_prov
      (IPGame.evalShape P.protoShape N) 0 [] = m₁ ++ m₂ ++ m₃ ++ m₄ := by
  simp only [CollapseParams.protoShape, IPGame.evalShape, List.map_cons, List.map_nil,
    IPGame.run, List.nil_append, List.append_nil, List.append_assoc]

/-! ### Polynomial-Time Certificates for `protoMsg` and `protoDec` -/

private theorem computableInPolyTime_Qpow (P : CollapseParams) :
    ComputableInPolyTime P.Qpow encUnary encUnary := by
  have hbq := P.computableInPolyTime_bq
  have hQub := ComputableInPolyTime.unary_eval P.QubPoly
  have hbin : ComputableInPolyTime P.Qpow encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hbq
  exact (ComputableInPolyTime.binary_min_unary' hQub hbin).of_enc_eq fun N => by
    simp [Nat.min_eq_right (P.Qpow_le_Qub N)]

private theorem computableInPolyTime_extractU :
    ComputableInPolyTime (fun p : ℕ × List Bool => extractU R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  let P := paramsOf R₀ q₀
  have hN := ComputableInPolyTime.fst encUnary encBits
  have hcu := ComputableInPolyTime.snd encUnary encBits
  have hbK := P.computableInPolyTime_bK.comp hN
  have hKub := (ComputableInPolyTime.unary_eval P.KubPoly).comp hN
  have htake := ComputableInPolyTime.bitsTakeWithInput hcu hbK
  have hbb := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hKub htake
  exact hbb.of_enc_eq fun p => by
    dsimp only [extractU, P, Function.comp_apply]
    rw [BitString.boundedBinaryValue_eq]
    have hlt : BitString.binaryValue (p.2.take (P.bK p.1)) < 2 ^ P.bK p.1 := by
      have h1 := BitString.binaryValue_lt_two_pow (p.2.take (P.bK p.1))
      have h2 : (p.2.take (P.bK p.1)).length ≤ P.bK p.1 := List.length_take_le _ _
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
    have hKle := P.K_le_Kub p.1
    change encUnary (BitString.binaryValue (p.2.take (P.bK p.1))) =
      encUnary (min (P.KubPoly.eval p.1) (BitString.binaryValue (p.2.take (P.bK p.1))))
    rw [Nat.min_eq_right (le_trans hlt.le hKle)]

private theorem computableInPolyTime_decodeBt :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => decodeBt R₀ q₀ p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encUnary := by
  let P := paramsOf R₀ q₀
  let encIn := encPair (encPair encUnary encBits) encUnary
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
  have ht := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
  have hN := (ComputableInPolyTime.fst encUnary encBits).comp hp1
  have hm2 := (ComputableInPolyTime.snd encUnary encBits).comp hp1
  have hoff := ComputableInPolyTime.unary_mul'
    ((ComputableInPolyTime.unary_eval P.SPoly).comp hN)
    ((ComputableInPolyTime.unary_eval P.qNumPoly).comp hN)
  have hrowW := ComputableInPolyTime.unary_mul'
    ((ComputableInPolyTime.unary_eval P.mPoly).comp hN)
    ((ComputableInPolyTime.unary_eval P.DPoly).comp hN)
  have hcap := ComputableInPolyTime.unary_mul'
    ((ComputableInPolyTime.unary_eval P.mPoly).comp hN)
    (P.computableInPolyTime_D.comp hN)
  have hdrop := ComputableInPolyTime.bitsDropWithInput hm2 hoff
  have hrow := ComputableInPolyTime.bitsRowWithInput hrowW ht hdrop
  have hcnt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (listRow (P.mPoly.eval p.1.1 * P.DPoly.eval p.1.1) p.2
          (p.1.2.drop (P.SPoly.eval p.1.1 * P.qNumPoly.eval p.1.1))).count true)
      encIn encUnary :=
    ComputableInPolyTime.bitsCountWithInput hrow (ComputableInPolyTime.const true)
  have hle := ComputableInPolyTime.unary_le' hcap hcnt
  exact (ComputableInPolyTime.ite hle hcap hcnt).of_enc_eq fun p => congrArg encUnary <| by
    dsimp only [decodeBt, P, Function.comp_apply]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      exact Nat.min_eq_left h
    · simp only [decide_eq_true_eq] at h
      exact Nat.min_eq_right (le_of_not_ge h)

private theorem computableInPolyTime_computeMhash :
    ComputableInPolyTime (fun p : ℕ × List Bool => computeMhash R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  let P := paramsOf R₀ q₀
  have hN := ComputableInPolyTime.fst encUnary encBits
  have hT := (ComputableInPolyTime.unary_eval P.TPoly).comp hN
  have hm := (ComputableInPolyTime.unary_eval P.mPoly).comp hN
  have hDPoly := (ComputableInPolyTime.unary_eval P.DPoly).comp hN
  have hrange := ComputableInPolyTime.range.comp hT
  have hbtBin : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => decodeBt R₀ q₀ p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_decodeBt R₀ q₀)
  have hlist := ComputableInPolyTime.mapWith hbtBin ComputableInPolyTime.id' hrange
  have hsumBin := ComputableInPolyTime.binary_sum.comp hlist
  have hcap := ComputableInPolyTime.unary_mul' hT (ComputableInPolyTime.unary_mul' hm hDPoly)
  have hsum : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((List.range (P.TPoly.eval p.1)).map fun t => decodeBt R₀ q₀ p.1 p.2 t).sum)
      (encPair encUnary encBits) encUnary :=
    (ComputableInPolyTime.binary_min_unary' hcap hsumBin).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      have hle : ((List.range (P.TPoly.eval p.1)).map fun t => decodeBt R₀ q₀ p.1 p.2 t).sum ≤
          P.TPoly.eval p.1 * (P.mPoly.eval p.1 * P.DPoly.eval p.1) := by
        calc ((List.range (P.TPoly.eval p.1)).map fun t => decodeBt R₀ q₀ p.1 p.2 t).sum
            ≤ ((List.range (P.TPoly.eval p.1)).map fun _ =>
                P.mPoly.eval p.1 * P.DPoly.eval p.1).sum := by
              refine List.sum_le_sum fun t _ => ?_
              have h1 : decodeBt R₀ q₀ p.1 p.2 t ≤ P.mPoly.eval p.1 * P.D p.1 := Nat.min_le_left _ _
              exact h1.trans (Nat.mul_le_mul_left _ (P.D_le_DPoly p.1))
          _ = P.TPoly.eval p.1 * (P.mPoly.eval p.1 * P.DPoly.eval p.1) := by
              simp [List.sum_replicate]
      rw [Nat.min_eq_right hle]
  have hdiv := ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_add' hsum hT) hm
  exact ComputableInPolyTime.unary_add' hdiv (ComputableInPolyTime.const 12)

private theorem computableInPolyTime_coinSlices :
    ComputableInPolyTime (fun p : ℕ × List Bool => coinU R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => coinR R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => coinW R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => coinSLB R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => coinHash R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let P := paramsOf R₀ q₀
  have hN := ComputableInPolyTime.fst encUnary encBits
  have hc := ComputableInPolyTime.snd encUnary encBits
  have hU := (ComputableInPolyTime.unary_eval P.lenU).comp hN
  have hR := (ComputableInPolyTime.unary_eval P.lenR).comp hN
  have hW := (ComputableInPolyTime.unary_eval P.lenW).comp hN
  have hS := (ComputableInPolyTime.unary_eval P.lenSLB).comp hN
  have hH := (ComputableInPolyTime.unary_eval P.lenHash).comp hN
  refine ⟨ComputableInPolyTime.bitsTakeWithInput hc hU,
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hc hU) hR,
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hc (ComputableInPolyTime.unary_add' hU hR)) hW,
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hc
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hU hR) hW)) hS,
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hc
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hU hR) hW) hS)) hH⟩

private theorem computableInPolyTime_secretW :
    ComputableInPolyTime (fun p : ℕ × List Bool => secretW R₀ q₀ p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let P := paramsOf R₀ q₀
  have hN := ComputableInPolyTime.fst encUnary encBits
  have hcw := ComputableInPolyTime.snd encUnary encBits
  exact ComputableInPolyTime.bitsTakeWithInput hcw
    (ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.unary_eval P.TPoly).comp hN) (P.computableInPolyTime_D.comp hN))

private theorem computableInPolyTime_secretWt :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => secretWt R₀ q₀ p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encBits := by
  let P := paramsOf R₀ q₀
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
  have ht := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
  have hN := (ComputableInPolyTime.fst encUnary encBits).comp hp1
  exact ComputableInPolyTime.bitsRowWithInput (P.computableInPolyTime_D.comp hN) ht
    ((computableInPolyTime_secretW R₀ q₀).comp hp1)

theorem computableInPolyTime_protoMsg :
    ComputableInPolyTime (protoMsg R₀ q₀) (IPGame.encMsgInput encBits) encBits := by
  let P := paramsOf R₀ q₀
  let encIn := IPGame.encMsgInput encBits
  have hx := ComputableInPolyTime.fst encBits (encPair encBits (encPair encUnary encBits))
  have hrest := ComputableInPolyTime.snd encBits (encPair encBits (encPair encUnary encBits))
  have hc := (ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp hrest
  have hjp := (ComputableInPolyTime.snd encBits (encPair encUnary encBits)).comp hrest
  have hj := (ComputableInPolyTime.fst encUnary encBits).comp hjp
  have hp := (ComputableInPolyTime.snd encUnary encBits).comp hjp
  have hN := (ComputableInPolyTime.length encBool).comp hx
  have hNc := hN.prod hc
  obtain ⟨hcu, hcr, hcw, hcslb, hchash⟩ := computableInPolyTime_coinSlices R₀ q₀
  have hcu' := hcu.comp hNc
  have hcr' := hcr.comp hNc
  have hcw' := hcw.comp hNc
  have hcslb' := hcslb.comp hNc
  have hchash' := hchash.comp hNc
  have hj0 := ComputableInPolyTime.unary_eq' hj (ComputableInPolyTime.const 0)
  have hbranch0 : ComputableInPolyTime
      (fun inp : List Bool × List Bool × ℕ × List Bool =>
        let N := inp.1.length
        coinU R₀ q₀ N inp.2.1 ++ coinR R₀ q₀ N inp.2.1 ++
          ((List.range (P.TPoly.eval N)).map fun t =>
            encodeOptBits (q₀.eval N)
              (emit R₀ q₀ inp.1 (secretWt R₀ q₀ N (coinW R₀ q₀ N inp.2.1) t))).flatten)
      encIn encBits := by
    have hrange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.unary_eval P.TPoly).comp hN)
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × List Bool × ℕ × List Bool) × ℕ =>
          encodeOptBits (q₀.eval q.1.1.length)
            (emit R₀ q₀ q.1.1 (secretWt R₀ q₀ q.1.1.length (coinW R₀ q₀ q.1.1.length q.1.2.1) q.2)))
        (encPair encIn encUnary) encBits := by
      have hq1 := ComputableInPolyTime.fst encIn encUnary
      have ht := ComputableInPolyTime.snd encIn encUnary
      have hqN := ((ComputableInPolyTime.unary_eval q₀).comp hN).comp hq1
      have hwt := (computableInPolyTime_secretWt R₀ q₀).comp
        (((hN.comp hq1).prod (hcw'.comp hq1)).prod ht)
      have hem := (computableInPolyTime_emit R₀ q₀).comp ((hx.comp hq1).prod hwt)
      exact computableInPolyTime_encodeOptBits.comp (hqN.prod hem)
    have hmap := ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hrange
    have hflat := ComputableInPolyTime.bitsFlatten hmap
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hcu' hcr') hflat
  have hbranch1 : ComputableInPolyTime
      (fun inp : List Bool × List Bool × ℕ × List Bool =>
        let N := inp.1.length
        let m₂ := (inp.2.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
        let M_hash := computeMhash R₀ q₀ N m₂
        let hVal := wordAffineHash M_hash (coinHash R₀ q₀ N inp.2.1)
          (secretW R₀ q₀ N (coinW R₀ q₀ N inp.2.1))
        coinSLB R₀ q₀ N inp.2.1 ++ coinHash R₀ q₀ N inp.2.1 ++
          listRow (P.MubPoly.eval N) 0 hVal)
      encIn encBits := by
    have hm2 := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hp
        ((ComputableInPolyTime.unary_eval P.msg1Len).comp hN))
      ((ComputableInPolyTime.unary_eval P.msg2Len).comp hN)
    have hM := (computableInPolyTime_computeMhash R₀ q₀).comp (hN.prod hm2)
    have hWsec := (computableInPolyTime_secretW R₀ q₀).comp (hN.prod hcw')
    have hhVal := computableInPolyTime_wordAffineHash hM hchash' hWsec
    have hpad := ComputableInPolyTime.bitsRowWithInput
      ((ComputableInPolyTime.unary_eval P.MubPoly).comp hN)
      (ComputableInPolyTime.const 0) hhVal
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hcslb' hchash') hpad
  exact (ComputableInPolyTime.ite hj0 hbranch0 hbranch1).of_enc_eq fun inp => by
    dsimp only [protoMsg, P, Function.comp_apply]
    by_cases h0 : inp.2.2.1 = 0 <;> simp [h0]

private theorem computableInPolyTime_ctOf :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ × ℕ) × Option (List Bool) => ctOf G R₀ q₀ p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encBits (encPair encUnary encUnary)) (encOption encBits)) encBool := by
  let P := paramsOf R₀ q₀
  let encIn := encPair (encPair encBits (encPair encUnary encUnary)) (encOption encBits)
  have hp1 := ComputableInPolyTime.fst (encPair encBits (encPair encUnary encUnary))
    (encOption encBits)
  have hz := ComputableInPolyTime.snd (encPair encBits (encPair encUnary encUnary))
    (encOption encBits)
  have hx := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hp1
  have hub := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hp1
  have hu := (ComputableInPolyTime.fst encUnary encUnary).comp hub
  have hb := (ComputableInPolyTime.snd encUnary encUnary).comp hub
  have hN := (ComputableInPolyTime.length encBool).comp hx
  have hzSome : ComputableInPolyTime
      (fun p : (List Bool × ℕ × ℕ) × Option (List Bool) => p.2.isSome)
      encIn encBool := (by fun_prop : ComputableInPolyTime (fun o : Option (List Bool) => o.isSome)
      (encOption encBits) encBool).comp hz
  have hy : ComputableInPolyTime (fun p : (List Bool × ℕ × ℕ) × Option (List Bool) => p.2.getD [])
      encIn encBits := (by fun_prop : ComputableInPolyTime (fun o : Option (List Bool) => o.getD [])
      (encOption encBits) encBits).comp hz
  have hfkSome := (computableInPolyTime_findK G).2.comp hy
  have hk := (computableInPolyTime_findK G).1.comp hy
  have hMk := (hsgInputLen_polyTime G).comp hk
  have hMtiny := P.computableInPolyTime_Mtiny.comp hN
  have hnotTiny := ComputableInPolyTime.unary_lt' hMtiny hMk
  have hm := (ComputableInPolyTime.unary_eval P.mPoly).comp hN
  have hD := P.computableInPolyTime_D.comp hN
  have hbK := P.computableInPolyTime_bK.comp hN
  have hbB := P.computableInPolyTime_bB.comp hN
  have htheta := P.computableInPolyTime_theta.comp (hN.prod hu)
  have hlhs := ComputableInPolyTime.unary_add' htheta (ComputableInPolyTime.unary_mul' hm hD)
  have hrhs := ComputableInPolyTime.unary_add' hb
    (ComputableInPolyTime.unary_mul' hm
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbK hbB) hMk))
  have hlt := ComputableInPolyTime.unary_lt' hlhs hrhs
  have hall := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hzSome hfkSome)
    (ComputableInPolyTime.bool_and' hnotTiny hlt)
  exact hall.of_enc_eq fun p => congrArg encBool <| by
    rcases p with ⟨⟨x, u, b⟩, _ | y⟩
    · simp [ctOf]
    · dsimp only [ctOf, P, Function.comp_apply]
      cases hfk : findK G y with
      | none => simp [hfk]
      | some k =>
        simp only [isTiny_eq]
        by_cases ht : hsgInputLen G k ≤ (paramsOf R₀ q₀).Mtiny x.length
        · have hnot : ¬ ((paramsOf R₀ q₀).Mtiny x.length < hsgInputLen G k) := by omega
          simp [hfk, ht, hnot]
        · have hgt : (paramsOf R₀ q₀).Mtiny x.length < hsgInputLen G k := by omega
          simp [hfk, ht, hgt]

private theorem computableInPolyTime_effectiveAns :
    ComputableInPolyTime
      (fun p : (List Bool × Bool) × List Bool => effectiveAns G R₀ q₀ p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBool) encBits) encBool := by
  let P := paramsOf R₀ q₀
  let encIn := encPair (encPair encBits encBool) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encBool) encBits
  have hy := ComputableInPolyTime.snd (encPair encBits encBool) encBits
  have hx := (ComputableInPolyTime.fst encBits encBool).comp hp1
  have ha := (ComputableInPolyTime.snd encBits encBool).comp hp1
  have hN := (ComputableInPolyTime.length encBool).comp hx
  have hfkSome := (computableInPolyTime_findK G).2.comp hy
  have hk := (computableInPolyTime_findK G).1.comp hy
  have hMk := (hsgInputLen_polyTime G).comp hk
  have hMtiny := P.computableInPolyTime_Mtiny.comp hN
  have htiny := ComputableInPolyTime.unary_le' hMk hMtiny
  have hcap := (ComputableInPolyTime.unary_eval P.tinyCapPoly).comp hN
  have htinyAns := ComputableInPolyTime.bool_not.comp
    ((computableInPolyTime_decideImageTiny G).comp ((hcap.prod hk).prod hy))
  have hnonTinyAns := ComputableInPolyTime.bool_not.comp ha
  have hsome := ComputableInPolyTime.ite htiny htinyAns hnonTinyAns
  exact (ComputableInPolyTime.ite hfkSome hsome (ComputableInPolyTime.const true)).of_enc_eq
    fun p => congrArg encBool <| Bool.eq_iff_iff.mpr <| by
      rcases p with ⟨⟨x, aBit⟩, y⟩
      simp only [effectiveAns, P, Function.comp_apply, isTiny_eq]
      split_ifs with h1 h2
      · rcases hfk : findK G y with _ | k
        · simp [hfk] at h1
        · simp only [hfk, Option.getD_some, decide_eq_true_eq] at h2 ⊢
          simp [h2]
      · rcases hfk : findK G y with _ | k
        · simp [hfk] at h1
        · simp only [hfk, Option.getD_some, decide_eq_true_eq] at h2 ⊢
          simp [h2]
      · rcases hfk : findK G y with _ | k
        · simp
        · simp [hfk] at h1

private theorem computableInPolyTime_checkSlot1 :
    ComputableInPolyTime
      (fun p : ((((List Bool × List Bool) × (List Bool × List Bool)) ×
          (List Bool × ℕ)) × (ℕ × ℕ)) =>
        checkSlot1 G R₀ q₀ p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair
        (encPair (encPair (encPair encBits encBits) (encPair encBits encBits))
          (encPair encBits encUnary))
        (encPair encUnary encUnary))
      encBool := by
  let P := paramsOf R₀ q₀
  let encA := encPair (encPair encBits encBits) (encPair encBits encBits)
  let encB := encPair encBits encUnary
  let encL := encPair encA encB
  let encR := encPair encUnary encUnary
  let encIn := encPair encL encR
  have hL := ComputableInPolyTime.fst encL encR
  have hR := ComputableInPolyTime.snd encL encR
  have hA := (ComputableInPolyTime.fst encA encB).comp hL
  have hB := (ComputableInPolyTime.snd encA encB).comp hL
  have hxcr := (ComputableInPolyTime.fst (encPair encBits encBits)
    (encPair encBits encBits)).comp hA
  have hslbm2 := (ComputableInPolyTime.snd (encPair encBits encBits)
    (encPair encBits encBits)).comp hA
  have hx := (ComputableInPolyTime.fst encBits encBits).comp hxcr
  have hcr := (ComputableInPolyTime.snd encBits encBits).comp hxcr
  have hcslb := (ComputableInPolyTime.fst encBits encBits).comp hslbm2
  have hm2 := (ComputableInPolyTime.snd encBits encBits).comp hslbm2
  have hm4 := (ComputableInPolyTime.fst encBits encUnary).comp hB
  have hu := (ComputableInPolyTime.snd encBits encUnary).comp hB
  have hs := (ComputableInPolyTime.fst encUnary encUnary).comp hR
  have hj := (ComputableInPolyTime.snd encUnary encUnary).comp hR
  have hN := (ComputableInPolyTime.length encBool).comp hx
  have hqNum := (ComputableInPolyTime.unary_eval P.qNumPoly).comp hN
  have hslot := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hs hqNum) hj
  have haBit : ComputableInPolyTime
      (fun p => p.1.1.2.2.getD (p.2.1 * P.qNumPoly.eval p.1.1.1.1.length + p.2.2) false)
      encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hm2 hslot false
  have hrs := ComputableInPolyTime.bitsRowWithInput
    ((ComputableInPolyTime.unary_eval P.cRPoly).comp hN) hs hcr
  have hqOpt := (computableInPolyTime_queryAt R₀ q₀).comp ((hx.prod hrs).prod hj)
  have hqSome := (by fun_prop : ComputableInPolyTime (fun o : Option (List Bool) => o.isSome)
      (encOption encBits) encBool).comp hqOpt
  have hy := (by fun_prop : ComputableInPolyTime (fun o : Option (List Bool) => o.getD [])
      (encOption encBits) encBits).comp hqOpt
  have hfkSome := (computableInPolyTime_findK G).2.comp hy
  have hk := (computableInPolyTime_findK G).1.comp hy
  have hMk := (hsgInputLen_polyTime G).comp hk
  have hnotTiny := ComputableInPolyTime.unary_lt' (P.computableInPolyTime_Mtiny.comp hN) hMk
  have hm := (ComputableInPolyTime.unary_eval P.mPoly).comp hN
  have hD := P.computableInPolyTime_D.comp hN
  have hRSlb := P.computableInPolyTime_RSlb.comp hN
  have hss := (ComputableInPolyTime.unary_eval P.seedStridePoly).comp hN
  have hws := (ComputableInPolyTime.unary_eval P.witStridePoly).comp hN
  have htheta := P.computableInPolyTime_theta.comp (hN.prod hu)
  have hshift := ComputableInPolyTime.unary_mul' hm
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (P.computableInPolyTime_bK.comp hN)
        (P.computableInPolyTime_bB.comp hN)) hMk)
  have hhExp := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' htheta (ComputableInPolyTime.unary_mul' hm hD))
      (ComputableInPolyTime.const 4)) hshift
  have hseedBlk := ComputableInPolyTime.bitsRowWithInput
    ((ComputableInPolyTime.unary_eval P.slbSeedSlotPoly).comp hN) hslot hcslb
  have hwitBlk := ComputableInPolyTime.bitsRowWithInput
    ((ComputableInPolyTime.unary_eval P.slbWitSlotPoly).comp hN) hslot hm4
  have hmem : ComputableInPolyTime
      (fun q : _ × List Bool =>
        decide (emit R₀ q₀ q.1.1.1.1.1 q.2 =
          some ((queryAt R₀ q₀ q.1.1.1.1.1
            (listRow (P.cRPoly.eval q.1.1.1.1.1.length) q.1.2.1 q.1.1.1.1.2) q.1.2.2).getD [])))
      (encPair encIn encBits) encBool := by
    have hq1 := ComputableInPolyTime.fst encIn encBits
    have hw := ComputableInPolyTime.snd encIn encBits
    have hem := (computableInPolyTime_emit R₀ q₀).comp ((hx.comp hq1).prod hw)
    have hsomeY : ComputableInPolyTime (fun q : _ × List Bool =>
        some ((queryAt R₀ q₀ q.1.1.1.1.1
          (listRow (P.cRPoly.eval q.1.1.1.1.1.length) q.1.2.1 q.1.1.1.1.2) q.1.2.2).getD []))
        (encPair encIn encBits) (encOption encBits) :=
      (by fun_prop : ComputableInPolyTime (some : List Bool → Option (List Bool))
        encBits (encOption encBits)).comp (hy.comp hq1)
    exact ComputableInPolyTime.decide_eq' hem hsomeY
  have hslb := computableInPolyTime_slbPowerAmplified hRSlb hm hD hhExp hss hws
    hseedBlk hwitBlk hmem
  have hchecks := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hqSome hfkSome)
    (ComputableInPolyTime.bool_and' hnotTiny hslb)
  exact (ComputableInPolyTime.ite haBit hchecks (ComputableInPolyTime.const true)).of_enc_eq
    fun p => congrArg encBool <| Bool.eq_iff_iff.mpr <| by
      simp only [checkSlot1, P, Function.comp_apply, isTiny_eq]
      split_ifs with ha
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        by_cases hq : queryAt R₀ q₀ p.1.1.1.1
            (listRow ((paramsOf R₀ q₀).cRPoly.eval p.1.1.1.1.length) p.2.1 p.1.1.1.2) p.2.2 = none
        · simp [hq]
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hq
          simp only [hy, Option.isSome_some, Option.getD_some, true_and]
          by_cases hfk : findK G y = none
          · simp [hfk]
          · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hfk
            simp only [hk, Option.isSome_some, Option.getD_some, true_and]
            split_ifs with ht
            · constructor
              · intro h; cases h
              · intro ⟨hgt, _⟩; omega
            · have hgt : (paramsOf R₀ q₀).Mtiny p.1.1.1.1.length < hsgInputLen G k := by omega
              simp only [hgt, true_and]
      · rfl

private theorem computableInPolyTime_checkSlot2 :
    ComputableInPolyTime
      (fun p : ((((List Bool × List Bool) × (List Bool × List Bool)) × List Bool) × ℕ) =>
        checkSlot2 R₀ q₀ p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair
        (encPair (encPair (encPair encBits encBits) (encPair encBits encBits)) encBits)
        encUnary)
      encBool := by
  let P := paramsOf R₀ q₀
  let encA := encPair (encPair encBits encBits) (encPair encBits encBits)
  let encL := encPair encA encBits
  let encIn := encPair encL encUnary
  have hL := ComputableInPolyTime.fst encL encUnary
  have ht := ComputableInPolyTime.snd encL encUnary
  have hA := (ComputableInPolyTime.fst encA encBits).comp hL
  have hm4 := (ComputableInPolyTime.snd encA encBits).comp hL
  have hxcw := (ComputableInPolyTime.fst (encPair encBits encBits)
    (encPair encBits encBits)).comp hA
  have hslbm2 := (ComputableInPolyTime.snd (encPair encBits encBits)
    (encPair encBits encBits)).comp hA
  have hx := (ComputableInPolyTime.fst encBits encBits).comp hxcw
  have hcw := (ComputableInPolyTime.snd encBits encBits).comp hxcw
  have hcslb := (ComputableInPolyTime.fst encBits encBits).comp hslbm2
  have hm2 := (ComputableInPolyTime.snd encBits encBits).comp hslbm2
  have hN := (ComputableInPolyTime.length encBool).comp hx
  have hbt := (computableInPolyTime_decodeBt R₀ q₀).comp ((hN.prod hm2).prod ht)
  have hbt0 := ComputableInPolyTime.unary_eq' hbt (ComputableInPolyTime.const 0)
  have hm := (ComputableInPolyTime.unary_eval P.mPoly).comp hN
  have h5m := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hm
  have hD := P.computableInPolyTime_D.comp hN
  have hh2 := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hbt)
    (ComputableInPolyTime.const 2)
  have hRSlb := P.computableInPolyTime_RSlb.comp hN
  have hss := (ComputableInPolyTime.unary_eval P.seedStridePoly).comp hN
  have hws := (ComputableInPolyTime.unary_eval P.witStridePoly).comp hN
  have hslot := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.unary_eval P.SPoly).comp hN)
      ((ComputableInPolyTime.unary_eval P.qNumPoly).comp hN)) ht
  have hseedBlk := ComputableInPolyTime.bitsRowWithInput
    ((ComputableInPolyTime.unary_eval P.slbSeedSlotPoly).comp hN) hslot hcslb
  have hwitBlk := ComputableInPolyTime.bitsRowWithInput
    ((ComputableInPolyTime.unary_eval P.slbWitSlotPoly).comp hN) hslot hm4
  have hzt := (computableInPolyTime_emit R₀ q₀).comp
    (hx.prod ((computableInPolyTime_secretWt R₀ q₀).comp ((hN.prod hcw).prod ht)))
  have hmem : ComputableInPolyTime
      (fun q : _ × List Bool =>
        decide (emit R₀ q₀ q.1.1.1.1.1 q.2 =
          emit R₀ q₀ q.1.1.1.1.1 (secretWt R₀ q₀ q.1.1.1.1.1.length q.1.1.1.1.2 q.1.2)))
      (encPair encIn encBits) encBool := by
    have hq1 := ComputableInPolyTime.fst encIn encBits
    have hw := ComputableInPolyTime.snd encIn encBits
    exact ComputableInPolyTime.decide_eq'
      ((computableInPolyTime_emit R₀ q₀).comp ((hx.comp hq1).prod hw)) (hzt.comp hq1)
  have hslb := computableInPolyTime_slbPowerAmplified hRSlb h5m hD hh2 hss hws
    hseedBlk hwitBlk hmem
  exact (ComputableInPolyTime.ite hbt0 (ComputableInPolyTime.const true) hslb).of_enc_eq fun p => by
    dsimp only [checkSlot2, P, Function.comp_apply]
    by_cases h0 : decodeBt R₀ q₀ p.1.1.1.1.length p.1.1.2.2 p.2 = 0 <;> simp [h0]

private theorem computableInPolyTime_evalRunProto :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × ℕ =>
        evalRunProto G R₀ q₀ p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encBool := by
  let P := paramsOf R₀ q₀
  let encL := encPair (encPair encBits encBits) encBits
  let encIn := encPair encL encUnary
  have hL := ComputableInPolyTime.fst encL encUnary
  have hs := ComputableInPolyTime.snd encL encUnary
  have hxcr := (ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp hL
  have hm2 := (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp hL
  have hx := (ComputableInPolyTime.fst encBits encBits).comp hxcr
  have hcr := (ComputableInPolyTime.snd encBits encBits).comp hxcr
  have hN := (ComputableInPolyTime.length encBool).comp hx
  have hstep : ComputableInPolyTime
      (fun q : (((List Bool × List Bool) × List Bool) × ℕ) × ℕ =>
        let x := q.1.1.1.1
        let c_r := q.1.1.1.2
        let m₂ := q.1.1.2
        let s := q.1.2
        let rep := q.2
        let N := x.length
        let r_s := listRow (P.cRPoly.eval N) s c_r
        let r₀ := listRow (R₀.coinPoly.eval N) rep r_s
        let qs := R₀.queryGen (x, r₀)
        let ans := qs.zipIdx.map fun (y, idx) =>
          effectiveAns G R₀ q₀ x (m₂.getD (s * P.qNumPoly.eval N + (rep * q₀.eval N + idx)) false) y
        R₀.combine ((x, r₀), ans))
      (encPair encIn encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst encIn encUnary
    have hrep := ComputableInPolyTime.snd encIn encUnary
    have hx' := hx.comp hq1
    have hcr' := hcr.comp hq1
    have hm2' := hm2.comp hq1
    have hs' := hs.comp hq1
    have hN' := hN.comp hq1
    have hrs := ComputableInPolyTime.bitsRowWithInput
      ((ComputableInPolyTime.unary_eval P.cRPoly).comp hN') hs' hcr'
    have hr0 := ComputableInPolyTime.bitsRowWithInput
      ((ComputableInPolyTime.unary_eval R₀.coinPoly).comp hN') hrep hrs
    have hqs := R₀.queryGen_polyTime.comp (hx'.prod hr0)
    have hzip := (ComputableInPolyTime.zipIdx encBits).comp hqs
    have hansStep : ComputableInPolyTime
        (fun w : ((((List Bool × List Bool) × List Bool) × ℕ) × ℕ) × (List Bool × ℕ) =>
          effectiveAns G R₀ q₀ w.1.1.1.1.1
            (w.1.1.1.2.getD (w.1.1.2 * P.qNumPoly.eval w.1.1.1.1.1.length +
              (w.1.2 * q₀.eval w.1.1.1.1.1.length + w.2.2)) false) w.2.1)
        (encPair (encPair encIn encUnary) (encPair encBits encUnary)) encBool := by
      have hw1 := ComputableInPolyTime.fst (encPair encIn encUnary) (encPair encBits encUnary)
      have hw2 := ComputableInPolyTime.snd (encPair encIn encUnary) (encPair encBits encUnary)
      have hy := (ComputableInPolyTime.fst encBits encUnary).comp hw2
      have hidx := (ComputableInPolyTime.snd encBits encUnary).comp hw2
      have hqNum := ((ComputableInPolyTime.unary_eval P.qNumPoly).comp hN').comp hw1
      have hqN := ((ComputableInPolyTime.unary_eval q₀).comp hN').comp hw1
      have hpos := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hs'.comp hw1) hqNum)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (hrep.comp hw1) hqN) hidx)
      have haBit := ComputableInPolyTime.bitsGetDWithInput (hm2'.comp hw1) hpos false
      exact (computableInPolyTime_effectiveAns G R₀ q₀).comp (((hx'.comp hw1).prod haBit).prod hy)
    have hans := ComputableInPolyTime.mapWith hansStep ComputableInPolyTime.id' hzip
    exact R₀.combine_polyTime.comp ((hx'.prod hr0).prod hans)
  have hcnt := ComputableInPolyTime.countPWith hstep ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.const 84))
  exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 42) hcnt

theorem computableInPolyTime_protoDec :
    ComputableInPolyTime (protoDec G R₀ q₀) (IPGame.encDecInput encBits) encBool := by
  let P := paramsOf R₀ q₀
  let encIn := IPGame.encDecInput encBits
  have hx := ComputableInPolyTime.fst encBits (encPair encBits encBits)
  have hct := ComputableInPolyTime.snd encBits (encPair encBits encBits)
  have hc := (ComputableInPolyTime.fst encBits encBits).comp hct
  have htr := (ComputableInPolyTime.snd encBits encBits).comp hct
  have hN := (ComputableInPolyTime.length encBool).comp hx
  have hNc := hN.prod hc
  obtain ⟨hcu, hcr, hcw, hcslb, _⟩ := computableInPolyTime_coinSlices R₀ q₀
  have hcu' := hcu.comp hNc
  have hcr' := hcr.comp hNc
  have hcw' := hcw.comp hNc
  have hcslb' := hcslb.comp hNc
  have hu := (computableInPolyTime_extractU R₀ q₀).comp (hN.prod hcu')
  have hm1L := (ComputableInPolyTime.unary_eval P.msg1Len).comp hN
  have hm2L := (ComputableInPolyTime.unary_eval P.msg2Len).comp hN
  have hm3L := (ComputableInPolyTime.unary_eval P.msg3Len).comp hN
  have hm4L := (ComputableInPolyTime.unary_eval P.msg4Len).comp hN
  have hm2 := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput htr hm1L) hm2L
  have hm4 := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput htr
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hm1L hm2L) hm3L)) hm4L
  have hS := (ComputableInPolyTime.unary_eval P.SPoly).comp hN
  have hqNum := (ComputableInPolyTime.unary_eval P.qNumPoly).comp hN
  have hT := (ComputableInPolyTime.unary_eval P.TPoly).comp hN
  have hD := P.computableInPolyTime_D.comp hN
  have hokSLB1 : ComputableInPolyTime
      (fun inp : List Bool × List Bool × List Bool =>
        let N := inp.1.length
        let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
        let m₄ := (inp.2.2.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take
          (P.msg4Len.eval N)
        (List.range (P.SPoly.eval N)).all fun s =>
          (List.range (P.qNumPoly.eval N)).all fun j =>
            checkSlot1 G R₀ q₀ inp.1 (coinR R₀ q₀ N inp.2.1) (coinSLB R₀ q₀ N inp.2.1) m₂ m₄
              (extractU R₀ q₀ N (coinU R₀ q₀ N inp.2.1)) s j)
      encIn encBool := by
    have hinner : ComputableInPolyTime
        (fun q : (List Bool × List Bool × List Bool) × ℕ =>
          let N := q.1.1.length
          let m₂ := (q.1.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
          let m₄ := (q.1.2.2.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take
            (P.msg4Len.eval N)
          (List.range (P.qNumPoly.eval N)).all fun j =>
            checkSlot1 G R₀ q₀ q.1.1 (coinR R₀ q₀ N q.1.2.1) (coinSLB R₀ q₀ N q.1.2.1) m₂ m₄
              (extractU R₀ q₀ N (coinU R₀ q₀ N q.1.2.1)) q.2 j)
        (encPair encIn encUnary) encBool := by
      have hq1 := ComputableInPolyTime.fst encIn encUnary
      have hstep : ComputableInPolyTime
          (fun w : ((List Bool × List Bool × List Bool) × ℕ) × ℕ =>
            let inp := w.1.1
            let N := inp.1.length
            let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
            let m₄ := (inp.2.2.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take
              (P.msg4Len.eval N)
            checkSlot1 G R₀ q₀ inp.1 (coinR R₀ q₀ N inp.2.1) (coinSLB R₀ q₀ N inp.2.1) m₂ m₄
              (extractU R₀ q₀ N (coinU R₀ q₀ N inp.2.1)) w.1.2 w.2)
          (encPair (encPair encIn encUnary) encUnary) encBool := by
        have hw1 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
        have hj := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
        have hinp := hq1.comp hw1
        have hs := (ComputableInPolyTime.snd encIn encUnary).comp hw1
        exact (computableInPolyTime_checkSlot1 G R₀ q₀).comp
          (((((hx.comp hinp).prod (hcr'.comp hinp)).prod
              ((hcslb'.comp hinp).prod (hm2.comp hinp))).prod
            ((hm4.comp hinp).prod (hu.comp hinp))).prod (hs.prod hj))
      exact ComputableInPolyTime.allWith hstep ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (hqNum.comp hq1))
    exact ComputableInPolyTime.allWith hinner ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hS)
  have hokSLB2 : ComputableInPolyTime
      (fun inp : List Bool × List Bool × List Bool =>
        let N := inp.1.length
        let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
        let m₄ := (inp.2.2.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take
          (P.msg4Len.eval N)
        (List.range (P.TPoly.eval N)).all fun t =>
          checkSlot2 R₀ q₀ inp.1 (coinW R₀ q₀ N inp.2.1) (coinSLB R₀ q₀ N inp.2.1) m₂ m₄ t)
      encIn encBool := by
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × List Bool × List Bool) × ℕ =>
          let inp := q.1
          let N := inp.1.length
          let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
          let m₄ := (inp.2.2.drop (P.msg1Len.eval N + P.msg2Len.eval N + P.msg3Len.eval N)).take
            (P.msg4Len.eval N)
          checkSlot2 R₀ q₀ inp.1 (coinW R₀ q₀ N inp.2.1) (coinSLB R₀ q₀ N inp.2.1) m₂ m₄ q.2)
        (encPair encIn encUnary) encBool := by
      have hq1 := ComputableInPolyTime.fst encIn encUnary
      have ht := ComputableInPolyTime.snd encIn encUnary
      exact (computableInPolyTime_checkSlot2 R₀ q₀).comp
        (((((hx.comp hq1).prod (hcw'.comp hq1)).prod
            ((hcslb'.comp hq1).prod (hm2.comp hq1))).prod (hm4.comp hq1)).prod ht)
    exact ComputableInPolyTime.allWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hT)
  have hokW := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hm4
        (ComputableInPolyTime.unary_mul'
          ((ComputableInPolyTime.unary_eval P.numSLBPoly).comp hN)
          ((ComputableInPolyTime.unary_eval P.slbWitSlotPoly).comp hN)))
      (ComputableInPolyTime.unary_mul' hT hD))
    ((computableInPolyTime_secretW R₀ q₀).comp (hN.prod hcw'))
  have hsumA : ComputableInPolyTime
      (fun inp : List Bool × List Bool × List Bool =>
        let N := inp.1.length
        let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
        (List.range (P.SPoly.eval N * P.qNumPoly.eval N)).countP fun idx => m₂.getD idx false)
      encIn encUnary := by
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × List Bool × List Bool) × ℕ =>
          let N := q.1.1.length
          let m₂ := (q.1.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
          m₂.getD q.2 false)
        (encPair encIn encUnary) encBool := by
      have hq1 := ComputableInPolyTime.fst encIn encUnary
      have hidx := ComputableInPolyTime.snd encIn encUnary
      exact ComputableInPolyTime.bitsGetDWithInput (hm2.comp hq1) hidx false
    exact ComputableInPolyTime.countPWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_mul' hS hqNum))
  have hsumC : ComputableInPolyTime
      (fun inp : List Bool × List Bool × List Bool =>
        let N := inp.1.length
        let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
        (List.range (P.TPoly.eval N)).countP fun t =>
          ctOf G R₀ q₀ inp.1 (extractU R₀ q₀ N (coinU R₀ q₀ N inp.2.1))
            (decodeBt R₀ q₀ N m₂ t)
            (emit R₀ q₀ inp.1 (secretWt R₀ q₀ N (coinW R₀ q₀ N inp.2.1) t)))
      encIn encUnary := by
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × List Bool × List Bool) × ℕ =>
          let inp := q.1
          let N := inp.1.length
          let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
          ctOf G R₀ q₀ inp.1 (extractU R₀ q₀ N (coinU R₀ q₀ N inp.2.1))
            (decodeBt R₀ q₀ N m₂ q.2)
            (emit R₀ q₀ inp.1 (secretWt R₀ q₀ N (coinW R₀ q₀ N inp.2.1) q.2)))
        (encPair encIn encUnary) encBool := by
      have hq1 := ComputableInPolyTime.fst encIn encUnary
      have ht := ComputableInPolyTime.snd encIn encUnary
      have hbt := (computableInPolyTime_decodeBt R₀ q₀).comp
        (((hN.comp hq1).prod (hm2.comp hq1)).prod ht)
      have hzt := (computableInPolyTime_emit R₀ q₀).comp
        ((hx.comp hq1).prod ((computableInPolyTime_secretWt R₀ q₀).comp
          (((hN.comp hq1).prod (hcw'.comp hq1)).prod ht)))
      exact (computableInPolyTime_ctOf G R₀ q₀).comp
        (((hx.comp hq1).prod ((hu.comp hq1).prod hbt)).prod hzt)
    exact ComputableInPolyTime.countPWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hT)
  have hQpow := (computableInPolyTime_Qpow P).comp hN
  have hokCount := ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 100) hS) hQpow) hsumC)
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 100) hT) hsumA)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hS) hT))
  have hfalseRuns : ComputableInPolyTime
      (fun inp : List Bool × List Bool × List Bool =>
        let N := inp.1.length
        let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
        (List.range (P.SPoly.eval N)).countP fun s =>
          !(evalRunProto G R₀ q₀ inp.1 (coinR R₀ q₀ N inp.2.1) m₂ s))
      encIn encUnary := by
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × List Bool × List Bool) × ℕ =>
          let inp := q.1
          let N := inp.1.length
          let m₂ := (inp.2.2.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
          !(evalRunProto G R₀ q₀ inp.1 (coinR R₀ q₀ N inp.2.1) m₂ q.2))
        (encPair encIn encUnary) encBool := by
      have hq1 := ComputableInPolyTime.fst encIn encUnary
      have hs := ComputableInPolyTime.snd encIn encUnary
      exact ComputableInPolyTime.bool_not.comp
        ((computableInPolyTime_evalRunProto G R₀ q₀).comp
          ((((hx.comp hq1).prod (hcr'.comp hq1)).prod (hm2.comp hq1)).prod hs))
    exact ComputableInPolyTime.countPWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hS)
  have hokDec := ComputableInPolyTime.unary_le' hS
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hfalseRuns)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hokSLB1 hokSLB2) hokW) hokCount) hokDec

end Protocol

end Papers.lipics_itcs_2021_29
