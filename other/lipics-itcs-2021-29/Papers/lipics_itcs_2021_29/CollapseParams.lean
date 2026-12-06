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

public import Papers.lipics_itcs_2021_29.CollapseCore
public import Papers.lipics_itcs_2021_29.StretchHSG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parameters and Tiny-Scale Image Decision for the Collapse Protocol

Explicit polynomial and logarithmic parameter schedule (`CollapseParams`) plus polynomial-time
parameter inversion (`findK`) and brute-force `ImageLang G` decision (`decideImageTiny`) for tiny
HSG scales.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Protocol Parameters -/

/-- Explicit polynomial and logarithmic parameters derived from a reduction `R₀` and its query
bound polynomial `q₀`. -/
structure CollapseParams where
  /-- Coin polynomial of the base reduction `R₀`. -/
  c₀ : Polynomial ℕ
  /-- Query count & query length bound polynomial of `R₀`. -/
  q₀ : Polynomial ℕ

namespace CollapseParams

variable (P : CollapseParams)

/-- Coin length of the 84-fold amplified reduction: `84 * c₀`. -/
@[expose] noncomputable def cRPoly : Polynomial ℕ := Polynomial.C 84 * P.c₀

theorem cRPoly_eq : P.cRPoly = Polynomial.C 84 * P.c₀ := rfl

/-- Number of query slots in the 84-fold amplified reduction: `84 * q₀`. -/
@[expose] noncomputable def qNumPoly : Polynomial ℕ := Polynomial.C 84 * P.q₀

theorem qNumPoly_eq : P.qNumPoly = Polynomial.C 84 * P.q₀ := rfl

/-- Strict upper bound on `qNumPoly`: `84 * q₀ + 1`. -/
@[expose] noncomputable def qPoly : Polynomial ℕ := P.qNumPoly + 1

theorem qPoly_eq : P.qPoly = P.qNumPoly + 1 := rfl

/-- Bit-width for indexing a query slot: `⌊log₂(qPoly N)⌋ + 1`. -/
@[expose] noncomputable def bq (N : ℕ) : ℕ := Nat.log 2 (P.qPoly.eval N) + 1

/-- Exact power of two `2 ^ bq N` satisfying `qPoly N < Qpow N ≤ 2 * qPoly N`. -/
@[expose] noncomputable def Qpow (N : ℕ) : ℕ := 2 ^ P.bq N

theorem Qpow_eq (N : ℕ) : P.Qpow N = 2 ^ P.bq N := rfl

/-- Polynomial upper bound `2 * qPoly` on `Qpow N`. -/
@[expose] noncomputable def QubPoly : Polynomial ℕ := Polynomial.C 2 * P.qPoly

theorem QubPoly_eq : P.QubPoly = Polynomial.C 2 * P.qPoly := rfl

/-- Bit-width `D N = cR N + bq N` of a single query-emission seed `w = (r, j_bits)`. -/
@[expose] noncomputable def D (N : ℕ) : ℕ := P.cRPoly.eval N + P.bq N

theorem D_eq (N : ℕ) : P.D N = P.cRPoly.eval N + P.bq N := rfl

/-- Polynomial upper bound on `D N`. -/
@[expose] noncomputable def DPoly : Polynomial ℕ := P.cRPoly + P.qPoly + 1

/-- Bit-width `bB N` of the light-image slack `B = 2 ^ bB`. -/
@[expose] noncomputable def bB (N : ℕ) : ℕ :=
  Nat.log 2 (1000 * P.QubPoly.eval N * (P.q₀.eval N + 1)) + 1

/-- Power-of-two light-image slack `B N = 2 ^ bB N`. -/
@[expose] noncomputable def B (N : ℕ) : ℕ := 2 ^ P.bB N

theorem B_eq (N : ℕ) : P.B N = 2 ^ P.bB N := rfl

/-- Threshold `M_tiny N = bB N + 1` separating tiny `k` (brute-forced in P) from non-tiny `k`. -/
@[expose] noncomputable def Mtiny (N : ℕ) : ℕ := P.bB N + 1

theorem Mtiny_eq (N : ℕ) : P.Mtiny N = P.bB N + 1 := rfl

/-- Polynomial lower bound on `K = 2 ^ bK`: `2000000 * QubPoly`. -/
@[expose] noncomputable def KPoly : Polynomial ℕ := Polynomial.C 2000000 * P.QubPoly

theorem KPoly_eq : P.KPoly = Polynomial.C 2000000 * P.QubPoly := rfl

/-- Bit-width `bK N` of the threshold offset `u : BitString (bK N)`. -/
@[expose] noncomputable def bK (N : ℕ) : ℕ := Nat.log 2 (P.KPoly.eval N) + 1

/-- Number of threshold steps `K N = 2 ^ bK N`. -/
@[expose] noncomputable def K (N : ℕ) : ℕ := 2 ^ P.bK N

theorem K_eq (N : ℕ) : P.K N = 2 ^ P.bK N := rfl

/-- Polynomial upper bound on `bK N`. -/
@[expose] noncomputable def bKPoly : Polynomial ℕ := P.KPoly + 1

/-- Polynomial upper bound on `K N`. -/
@[expose] noncomputable def KubPoly : Polynomial ℕ := Polynomial.C 2 * P.KPoly

/-- Inverse approximation slack `δ⁻¹ = 200 * QubPoly`. -/
@[expose] noncomputable def deltaInvPoly : Polynomial ℕ := Polynomial.C 200 * P.QubPoly

theorem deltaInvPoly_eq : P.deltaInvPoly = Polynomial.C 200 * P.QubPoly := rfl

/-- Multiplicative gap exponent `L_gap = 4 * δ⁻¹` (`≥ 800 * Qpow`). -/
@[expose] noncomputable def LgapPoly : Polynomial ℕ := Polynomial.C 4 * P.deltaInvPoly

theorem LgapPoly_eq : P.LgapPoly = Polynomial.C 4 * P.deltaInvPoly := rfl

/-- Power exponent `m = 2 * KubPoly * LgapPoly` (`≥ 2 * K * L_gap`). -/
@[expose] noncomputable def mPoly : Polynomial ℕ := Polynomial.C 2 * P.KubPoly * P.LgapPoly

/-- Number of real runs `S = 500000 * QubPoly ^ 2`. -/
@[expose] noncomputable def SPoly : Polynomial ℕ := Polynomial.C 500000 * P.QubPoly ^ 2

theorem SPoly_eq : P.SPoly = Polynomial.C 500000 * P.QubPoly ^ 2 := rfl

/-- Number of secret single queries `T = 100 * deltaInvPoly ^ 2 + 22 * mPoly`. -/
@[expose] noncomputable def TPoly : Polynomial ℕ :=
  Polynomial.C 100 * P.deltaInvPoly ^ 2 + Polynomial.C 22 * P.mPoly

theorem TPoly_eq : P.TPoly = Polynomial.C 100 * P.deltaInvPoly ^ 2 + Polynomial.C 22 * P.mPoly :=
  rfl

/-- Upper bound on the total number of SLB slots `S * qPoly + T + 1`. -/
@[expose] noncomputable def slbSlotsPoly : Polynomial ℕ := P.SPoly * P.qPoly + P.TPoly + 1

theorem slbSlotsPoly_eq : P.slbSlotsPoly = P.SPoly * P.qPoly + P.TPoly + 1 := rfl

/-- Error exponent `e_slb N` for each amplified SLB test (`2 ^ e_slb > 1000 * slbSlots`). -/
@[expose] noncomputable def eSlb (N : ℕ) : ℕ := Nat.log 2 (1000 * P.slbSlotsPoly.eval N) + 1

/-- Repetition parameter `R_slb N = 6 * e_slb N` (`2 * R_slb` hashes per SLB test). -/
@[expose] noncomputable def RSlb (N : ℕ) : ℕ := 6 * P.eSlb N

/-- Polynomial upper bound on `R_slb N`. -/
@[expose] noncomputable def RSlbPoly : Polynomial ℕ :=
  Polynomial.C 6 * (Polynomial.C 1000 * P.slbSlotsPoly + 1)

theorem RSlbPoly_eq :
    P.RSlbPoly = Polynomial.C 6 * (Polynomial.C 1000 * P.slbSlotsPoly + 1) := rfl

/-- Integer ceiling log `θ(N, u) = ⌈log₂ ((K N + u) ^ m N)⌉`. -/
@[expose] noncomputable def theta (N u : ℕ) : ℕ := Nat.clog 2 ((P.K N + u) ^ P.mPoly.eval N)

theorem theta_eq (N u : ℕ) : P.theta N u = Nat.clog 2 ((P.K N + u) ^ P.mPoly.eval N) := rfl

theorem qPoly_pos (N : ℕ) : 0 < P.qPoly.eval N := by simp [qPoly]

theorem qNum_lt_Qpow (N : ℕ) : P.qNumPoly.eval N < P.Qpow N := by
  have hlt : P.qPoly.eval N < 2 ^ (Nat.log 2 (P.qPoly.eval N) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  simp only [Qpow, bq, qPoly, Polynomial.eval_add, Polynomial.eval_one] at hlt ⊢
  omega

theorem Qpow_le_Qub (N : ℕ) : P.Qpow N ≤ P.QubPoly.eval N := by
  have hle : 2 ^ Nat.log 2 (P.qPoly.eval N) ≤ P.qPoly.eval N :=
    Nat.pow_log_le_self 2 (P.qPoly_pos N).ne'
  simp only [Qpow, bq, QubPoly, Polynomial.eval_mul, Polynomial.eval_C, pow_succ]
  omega

theorem bq_le_qPoly_add_one (N : ℕ) : P.bq N ≤ P.qPoly.eval N + 1 := by
  have := Nat.log_le_self 2 (P.qPoly.eval N)
  simp only [bq]; omega

theorem D_le_DPoly (N : ℕ) : P.D N ≤ P.DPoly.eval N := by
  have := P.bq_le_qPoly_add_one N
  simp only [D, DPoly, Polynomial.eval_add, Polynomial.eval_one]; omega

theorem B_gt (N : ℕ) : 1000 * P.QubPoly.eval N * (P.q₀.eval N + 1) < P.B N :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem B_le (N : ℕ) : P.B N ≤ 2 * (1000 * P.QubPoly.eval N * (P.q₀.eval N + 1)) := by
  have hpos : 0 < 1000 * P.QubPoly.eval N * (P.q₀.eval N + 1) := by
    have := P.qPoly_pos N
    simp only [QubPoly, Polynomial.eval_mul, Polynomial.eval_C]
    positivity
  have hle : 2 ^ Nat.log 2 (1000 * P.QubPoly.eval N * (P.q₀.eval N + 1)) ≤
      1000 * P.QubPoly.eval N * (P.q₀.eval N + 1) :=
    Nat.pow_log_le_self 2 hpos.ne'
  simp only [B, bB, pow_succ]
  omega

theorem K_gt (N : ℕ) : P.KPoly.eval N < P.K N :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem K_le_Kub (N : ℕ) : P.K N ≤ P.KubPoly.eval N := by
  have hpos : 0 < P.KPoly.eval N := by
    have := P.qPoly_pos N
    simp only [KPoly, QubPoly, Polynomial.eval_mul, Polynomial.eval_C]
    positivity
  have hle := Nat.pow_log_le_self 2 hpos.ne'
  simp only [K, bK, KubPoly, Polynomial.eval_mul, Polynomial.eval_C, pow_succ]
  omega

theorem bK_le_bKPoly (N : ℕ) : P.bK N ≤ P.bKPoly.eval N := by
  have := Nat.log_le_self 2 (P.KPoly.eval N)
  simp only [bK, bKPoly, Polynomial.eval_add, Polynomial.eval_one]
  omega

theorem two_mul_K_mul_Lgap_le_m (N : ℕ) :
    2 * P.K N * P.LgapPoly.eval N ≤ P.mPoly.eval N := by
  have hK := P.K_le_Kub N
  simp only [mPoly, Polynomial.eval_mul, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hK)

theorem Lgap_ge (N : ℕ) : 800 * P.Qpow N ≤ P.LgapPoly.eval N := by
  have hQ := P.Qpow_le_Qub N
  simp only [LgapPoly, deltaInvPoly, Polynomial.eval_mul, Polynomial.eval_C]
  omega

theorem mPoly_pos (N : ℕ) : 0 < P.mPoly.eval N := by
  have h1 : 1 ≤ P.Qpow N := Nat.one_le_pow _ _ (by decide)
  have h2 := P.Lgap_ge N
  have h3 : 1 ≤ P.K N := Nat.one_le_pow _ _ (by decide)
  have h4 := P.two_mul_K_mul_Lgap_le_m N
  nlinarith

theorem SPoly_pos (N : ℕ) : 0 < P.SPoly.eval N := by
  have := P.qPoly_pos N
  simp only [SPoly, QubPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
  positivity

theorem TPoly_pos (N : ℕ) : 0 < P.TPoly.eval N := by
  have := P.mPoly_pos N
  simp only [TPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

theorem eSlb_pow_gt (N : ℕ) : 1000 * P.slbSlotsPoly.eval N < 2 ^ P.eSlb N :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem RSlb_le_RSlbPoly (N : ℕ) : P.RSlb N ≤ P.RSlbPoly.eval N := by
  have := Nat.log_le_self 2 (1000 * P.slbSlotsPoly.eval N)
  simp only [RSlb, eSlb, RSlbPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_one]
  omega

theorem computableInPolyTime_bq : ComputableInPolyTime P.bq encUnary encUnary := by
  unfold bq
  exact ComputableInPolyTime.unary_succ.comp
    (ComputableInPolyTime.unary_log_two.comp (ComputableInPolyTime.unary_eval P.qPoly))

theorem computableInPolyTime_D : ComputableInPolyTime P.D encUnary encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_eval P.cRPoly) P.computableInPolyTime_bq

theorem computableInPolyTime_bB : ComputableInPolyTime P.bB encUnary encUnary := by
  unfold bB
  have harg : ComputableInPolyTime
      (fun N => 1000 * P.QubPoly.eval N * (P.q₀.eval N + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 1000)
        (ComputableInPolyTime.unary_eval P.QubPoly))
      (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.unary_eval P.q₀))
  exact ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.unary_log_two.comp harg)

theorem computableInPolyTime_Mtiny : ComputableInPolyTime P.Mtiny encUnary encUnary :=
  ComputableInPolyTime.unary_succ.comp P.computableInPolyTime_bB

theorem computableInPolyTime_bK : ComputableInPolyTime P.bK encUnary encUnary := by
  unfold bK
  exact ComputableInPolyTime.unary_succ.comp
    (ComputableInPolyTime.unary_log_two.comp (ComputableInPolyTime.unary_eval P.KPoly))

theorem computableInPolyTime_eSlb : ComputableInPolyTime P.eSlb encUnary encUnary := by
  unfold eSlb
  exact ComputableInPolyTime.unary_succ.comp
    (ComputableInPolyTime.unary_log_two.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 1000)
        (ComputableInPolyTime.unary_eval P.slbSlotsPoly)))

theorem computableInPolyTime_RSlb : ComputableInPolyTime P.RSlb encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) P.computableInPolyTime_eSlb

theorem computableInPolyTime_theta :
    ComputableInPolyTime (fun p : ℕ × ℕ => P.theta p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h1 := ComputableInPolyTime.fst encUnary encUnary
  have h2 := ComputableInPolyTime.snd encUnary encUnary
  have hK : ComputableInPolyTime (fun p : ℕ × ℕ => P.K p.1) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (P.computableInPolyTime_bK.comp h1)
  have hu : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp h2
  have hbase := ComputableInPolyTime.binary_add' hK hu
  have hexp := (ComputableInPolyTime.unary_eval P.mPoly).comp h1
  exact ComputableInPolyTime.binary_clog_two.comp (ComputableInPolyTime.binary_pow' hbase hexp)

end CollapseParams

/-! ### Finding `k` and Tiny Brute-Force Image Decision -/

/-- Find the unique `k` such that `hsgOutputLen G k = y.length`, if one exists. -/
@[expose] def findK (G : AuxInputFunction) (y : List Bool) : Option ℕ :=
  (List.range (y.length + 1)).find? fun k => decide (hsgOutputLen G k = y.length)

theorem findK_eq_some_iff (G : AuxInputFunction) (y : List Bool) (k : ℕ) :
    findK G y = some k ↔ hsgOutputLen G k = y.length := by
  constructor
  · intro h
    have hp := List.find?_some h
    simpa only [decide_eq_true_eq] using hp
  · intro h
    have hk_lt : k < y.length + 1 := by
      have hge := hsgOutputLen_ge G k
      have hin : k ≤ hsgInputLen G k := by simp [hsgInputLen_eq]
      omega
    have hmem : k ∈ List.range (y.length + 1) := List.mem_range.mpr hk_lt
    cases hfind : findK G y with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind k hmem
      simp [h] at hnone
    | some k' =>
      have hk'eq : hsgOutputLen G k' = y.length := by
        have hp := List.find?_some hfind
        simpa only [decide_eq_true_eq] using hp
      have heq : k' = k := (hsgOutputLen_strictMono G).injective (hk'eq.trans h.symm)
      rw [heq]

theorem findK_hsgEval (G : AuxInputFunction) (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (k : ℕ) (seed : List Bool) (hseed : seed.length = hsgInputLen G k) :
    findK G (hsgEval G k seed) = some k :=
  (findK_eq_some_iff G _ k).mpr (hsgEval_length G hstretch k seed hseed).symm

/-- Deterministic brute-force decision of `y ∈ ImageLang G` for tiny `k`
(`hsgInputLen G k ≤ Mtiny`), capped by `cap` iterations so it always runs in polynomial time. -/
@[expose] def decideImageTiny (G : AuxInputFunction) (cap k : ℕ) (y : List Bool) : Bool :=
  let M := hsgInputLen G k
  (List.range (min cap (2 ^ M))).any fun idx =>
    decide (hsgEval G k (BitString.binaryWord M idx) = y)

theorem decideImageTiny_eq_true_iff (G : AuxInputFunction) {cap k : ℕ} {y : List Bool}
    (hy : hsgOutputLen G k = y.length) (hcap : 2 ^ hsgInputLen G k ≤ cap) :
    decideImageTiny G cap k y = true ↔ y ∈ ImageLang G := by
  simp only [decideImageTiny, Nat.min_eq_right hcap, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨idx, hidx, heq⟩
    exact ⟨k, hy.symm, BitString.binaryWord (hsgInputLen G k) idx,
      BitString.length_binaryWord hidx, heq⟩
  · rintro ⟨k', hy', seed, hseed, heq⟩
    have hkk : k' = k := (hsgOutputLen_strictMono G).injective (hy'.symm.trans hy.symm)
    subst hkk
    have hlt : BitString.binaryValue seed < 2 ^ hsgInputLen G k' := by
      rw [← hseed]
      exact BitString.binaryValue_lt_two_pow seed
    refine ⟨BitString.binaryValue seed, hlt, ?_⟩
    have hw : BitString.binaryWord (hsgInputLen G k') (BitString.binaryValue seed) = seed :=
      BitString.binaryValue_injective_of_length_eq
        ((BitString.length_binaryWord hlt).trans hseed.symm)
        (BitString.binaryValue_binaryWord _ _)
    rw [hw, heq]

theorem computableInPolyTime_findK (G : AuxInputFunction) :
    ComputableInPolyTime (fun y : List Bool => (findK G y).getD 0) encBits encUnary ∧
    ComputableInPolyTime (fun y : List Bool => (findK G y).isSome) encBits encBool := by
  have hrange : ComputableInPolyTime (fun y : List Bool => List.range (y.length + 1))
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.length encBool))
  have htest : ComputableInPolyTime
      (fun p : List Bool × ℕ => decide (hsgOutputLen G p.2 = p.1.length))
      (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.unary_eq'
      ((hsgOutputLen_polyTime G).comp (ComputableInPolyTime.snd encBits encUnary))
      ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.fst encBits encUnary))
  have hfind := ComputableInPolyTime.findWith htest ComputableInPolyTime.id' hrange
  constructor
  · have hgetD : ComputableInPolyTime (fun o : Option ℕ => o.getD 0)
        (encOption encUnary) encUnary := by fun_prop
    exact hgetD.comp hfind
  · have hisSome : ComputableInPolyTime (fun o : Option ℕ => o.isSome)
        (encOption encUnary) encBool := by fun_prop
    exact hisSome.comp hfind

theorem computableInPolyTime_decideImageTiny (G : AuxInputFunction) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => decideImageTiny G p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBool := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encBits
  have hy := ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  have hcap := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
  have hM := (hsgInputLen_polyTime G).comp hk
  have hbound : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => min p.1.1 (2 ^ hsgInputLen G p.1.2))
      encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hcap
      (ComputableInPolyTime.binary_two_pow.comp hM)
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => List.range (min p.1.1 (2 ^ hsgInputLen G p.1.2)))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hbound
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
        decide (hsgEval G q.1.1.2 (BitString.binaryWord (hsgInputLen G q.1.1.2) q.2) = q.1.2))
      (encPair encIn encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst encIn encUnary
    have hidx := ComputableInPolyTime.snd encIn encUnary
    have hk' := hk.comp hq1
    have hM' := hM.comp hq1
    have hy' := hy.comp hq1
    have hseed := binaryWord_polyTime hM' (ComputableInPolyTime.unary_to_binary.comp hidx)
    have hev := (hsgEval_polyTime G).comp (hk'.prod hseed)
    exact ComputableInPolyTime.decide_eq' hev hy'
  exact ComputableInPolyTime.anyWith hstep ComputableInPolyTime.id' hrange

end Papers.lipics_itcs_2021_29
