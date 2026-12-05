module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Thoi Minh Nguyen, "0",
   arXiv:2104.12255, https://arxiv.org/abs/2104.12255. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.Signature.Aggregate
public import Papers.arxiv_2104_12255.CslibBridge
public import Papers.arxiv_2104_12255.Defs
public import Papers.arxiv_2104_12255.SplittingZero
public import Papers.arxiv_2104_12255.ZeroBugs
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses and Appendix BLS12-381 Verifications

Provides unconditional non-degenerate intended-domain witnesses for all main theorems in
`Defs.lean`, `ZeroBugs.lean`, `SplittingZero.lean`, and `CslibBridge.lean`, together with exact
verification of the BLS12-381 32-byte keys and Section 5 proof-of-concept parameters from the
Appendix (`main.tex:213–411`) of Quan Thoi Minh Nguyen, *"0"* (`arXiv:2104.12255`).

## Main definitions

* `Papers.arxiv_2104_12255.ffPairing11`: concrete prime-order (`r = 11`) bilinear pairing
  `ZMod 11 × ZMod 11 → (ZMod 23)ˣ` taking values directly in the multiplicative group of the finite
  field `𝔽₂₃` (`main.tex:64–68`).
* `Papers.arxiv_2104_12255.bls12381Order`, `fromBEBytes`, `appendixX1Bytes`,
  `appendixX2Bytes`, `appendixX3Bytes`, `appendixSec5Sk0`, `appendixSec5Sk1`, `appendixSec5Sk2`:
  verbatim BLS12-381 subgroup order and secret keys from the Appendix (`main.tex:245–259, 384–390`).

## Main results

* `witness_rogue_and_zero_key_pyEcc`: unconditional witness for the rogue public-key attack,
  zero-key universal verification, and concrete `py_ecc` `[64, 0, …, 0]` bypass.
* `witness_splitting_zero_and_protocol`: unconditional witness for PoP `AggregateVerify`
  equivocation, `Cslib.Crypto.AggregateSignature.sbAsigWin = true`, reordered non-zero prefix
  sums, `FastAggregateVerify` dilemma, key-binding attack, and Section 5 protocol equivocation.
* `witness_cslib_pairingGroupFamily`: unconditional witness on `zmodPairingGroupFamily` at prime
  order `11` for all `Cslib.Crypto.PairingGroupFamily` and `blsTypedROMScheme` theorems.
* `appendix_bls12381_key_bounds`, `appendix_bls12381_keys_zmod`, `appendixSec5_keys_zmod`,
  `appendix_blst_splitting_zero_attack`, `appendix_sec5_protocol_equivocation`: exact
  verification of the Appendix BLS12-381 keys.
-/

public section

namespace Papers.arxiv_2104_12255

open Cslib.Crypto

/-! ### Concrete Prime-Order Finite-Field Bilinear Pairing (`r = 11`, target `𝔽₂₃ˣ`) -/

section ConcreteFiniteFieldWitness

private theorem prime_eleven : Nat.Prime 11 := by decide

/-- Concrete `Fact (Nat.Prime 11)` instance scoped to this module's witness. -/
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨prime_eleven⟩

/-- Element `2 ∈ (ZMod 23)ˣ` of exact multiplicative order `11` (`2¹¹ = 2048 ≡ 1 (mod 23)`). -/
def ffUnit23 : (ZMod 23)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

private theorem ffUnit23_pow_eleven : ffUnit23 ^ 11 = 1 := by
  ext
  change ((2 : ZMod 23) ^ 11) = 1
  decide

private theorem ffUnit23_pow_mod (n : ℕ) : ffUnit23 ^ (n % 11) = ffUnit23 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 11]
  rw [pow_add, pow_mul, ffUnit23_pow_eleven, one_pow, one_mul]

private theorem ffUnit23_ne_one : ffUnit23 ≠ 1 := by
  intro h
  have hv : ((2 : ZMod 23)) = 1 := by
    simpa only [Units.ext_iff, ffUnit23, ZMod.coe_unitOfCoprime, Units.val_one, Nat.cast_ofNat]
      using h
  exact absurd hv (by decide)

/-- Concrete non-degenerate prime-order (`r = 11`) bilinear pairing
`e : ZMod 11 × ZMod 11 → (ZMod 23)ˣ` sending `(a, b) ↦ 2^(a * b)` inside the finite field `𝔽₂₃`
(`main.tex:64–68`). -/
def ffPairing11 :
    BilinearPairing 11 (ZMod 11) (ZMod 11) (ZMod 23)ˣ where
  gen₁ := 1
  gen₂ := 1
  gen₁_surjective x := ⟨x, by simp only [smul_eq_mul, mul_one]⟩
  gen₂_surjective y := ⟨y, by simp only [smul_eq_mul, mul_one]⟩
  bilin :=
    { toFun := fun a ↦
        { toFun := fun b ↦ Additive.ofMul (ffUnit23 ^ (a * b).val)
          map_zero' := by simp only [mul_zero, ZMod.val_zero, pow_zero]; rfl
          map_add' := fun b₁ b₂ ↦ by
            change Additive.ofMul (ffUnit23 ^ (a * (b₁ + b₂)).val) =
              Additive.ofMul (ffUnit23 ^ (a * b₁).val * ffUnit23 ^ (a * b₂).val)
            rw [mul_add, ZMod.val_add, ffUnit23_pow_mod, pow_add] }
      map_zero' := by
        ext b
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_mul, ZMod.val_zero, pow_zero,
          AddMonoidHom.zero_apply]
        rfl
      map_add' := fun a₁ a₂ ↦ by
        ext b
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, toMul_ofMul,
          toMul_add, Units.val_mul, add_mul, ZMod.val_add, ffUnit23_pow_mod, pow_add] }
  nondegenerate := by
    simpa only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, mul_one, ZMod.val_one, pow_one]
      using ffUnit23_ne_one

/-- Concrete hash function `H : Fin 5 → ZMod 11` with non-zero distinct outputs on `0, 1, 2, 3, 4`.
-/
def demoHash11 (m : Fin 5) : ZMod 11 :=
  (m.val + 1 : ZMod 11)

/-- Concrete PoP hash function `H' : ZMod 11 → ZMod 11` domain-separated from `demoHash11`. -/
def demoPopHash11 (X : ZMod 11) : ZMod 11 :=
  X + 1

/-- Concrete 48-byte decoder modeling `py_ecc`'s non-canonical infinity-bit acceptance
(`main.tex:136, 227`). -/
def pyEccDemoDecode11 (bs : List UInt8) : Option (ZMod 11) :=
  if pyEccIsInfinityEncoding bs 48 then some 0
  else if bs.length = 48 then some 1
  else none

/-- **Unconditional non-vacuity witness for Sections 2–3**: demonstrates the rogue public-key
attack (`x₁ = 5, x₂ = 2`), zero-key universal verification, and concrete `py_ecc`
`[64, 0, …, 0]` bypass on `ffPairing11` (target `𝔽₂₃ˣ`). -/
theorem witness_rogue_and_zero_key_pyEcc :
    ffPairing11.aggregateVerifyPoP demoHash11
        [ffPairing11.publicKey 5, ffPairing11.publicKey 2 - ffPairing11.publicKey 5]
        [(0 : Fin 5), (0 : Fin 5)] (blsSign demoHash11 (2 : ZMod 11) (0 : Fin 5)) ∧
      ffPairing11.fastAggregateVerifyRFC demoHash11
        [ffPairing11.publicKey 5, ffPairing11.publicKey 2 - ffPairing11.publicKey 5]
        (0 : Fin 5) (blsSign demoHash11 (2 : ZMod 11) (0 : Fin 5)) ∧
      (ffPairing11.verifyRaw demoHash11 0 (1 : Fin 5) 0 ∧
        ffPairing11.verifyRaw demoHash11 0 (2 : Fin 5) 0) ∧
      keyValidateBytesNaive pyEccDemoDecode11 pyEccCanonicalZeroBytes pyEccExploitZeroBytes ∧
      (∀ m : Fin 5, verifyBytesNaive ffPairing11 demoHash11 pyEccDemoDecode11
        pyEccCanonicalZeroBytes pyEccExploitZeroBytes m 0) ∧
      ¬ keyValidateDecodeFirst pyEccDemoDecode11 pyEccExploitZeroBytes := by
  have hx5 : (5 : ZMod 11) ≠ 0 := by decide
  have hx2 : (2 : ZMod 11) ≠ 0 := by decide
  have hne : (2 : ZMod 11) ≠ 5 := by decide
  have hrogue := ffPairing11.rogue_public_key_attack demoHash11 5 2 (0 : Fin 5)
  have hrogueFast := ffPairing11.rogue_public_key_attack_fast demoHash11 hx5 hx2 hne (0 : Fin 5)
  have hzero := zero_key_breaks_message_binding ffPairing11 demoHash11 (1 : Fin 5) (2 : Fin 5)
  have hpy := pyEcc_exploit_bypasses_naive_check ffPairing11 demoHash11 demoPopHash11
    pyEccDemoDecode11 fun bs hbs ↦ by simp only [pyEccDemoDecode11, hbs, ↓reduceIte]
  exact ⟨hrogue.2 hx5 hne, hrogueFast, hzero, hpy.1, hpy.2.1, hpy.2.2.2⟩

/-- **Unconditional non-vacuity witness for Sections 4–5**: demonstrates on `ffPairing11` (target
`𝔽₂₃ˣ`) with non-zero keys `x₁ = 2, x₂ = -2 = 9, x₃ = 5` and distinct messages `1 ≠ 2` (honest
message `0`) that splitting-zero passes `KeyValidate` & `PopVerify`, wins `sbAsigWin`, bypasses
all intermediate-zero checks when reordered (`2 · 2 + 5 · 1 = 9 ≠ 0 (mod 11)`), triggers both
horns of the `FastAggregateVerify` dilemma, breaks RFC v4 key binding while preserving message
binding, and executes the Section 5 protocol equivocation across 3 distinct blocks
`1, 2, 3 : Fin 5`. -/
theorem witness_splitting_zero_and_protocol :
    (ffPairing11.aggregateVerifyPoP demoHash11
        [ffPairing11.publicKey 2, ffPairing11.publicKey (-2), ffPairing11.publicKey 5]
        [(1 : Fin 5), (1 : Fin 5), (0 : Fin 5)]
        (blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5)) ∧
      ffPairing11.aggregateVerifyPoP demoHash11
        [ffPairing11.publicKey 2, ffPairing11.publicKey (-2), ffPairing11.publicKey 5]
        [(2 : Fin 5), (2 : Fin 5), (0 : Fin 5)]
        (blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5)) ∧
      AggregateSignature.sbAsigWin true true
        [ffPairing11.publicKey 2, ffPairing11.publicKey (-2), ffPairing11.publicKey 5]
        [(1 : Fin 5), (1 : Fin 5), (0 : Fin 5)]
        [ffPairing11.publicKey 2, ffPairing11.publicKey (-2), ffPairing11.publicKey 5]
        [(2 : Fin 5), (2 : Fin 5), (0 : Fin 5)] = true) ∧
      (blsSign demoHash11 (2 : ZMod 11) (1 : Fin 5) ≠ 0 ∧
        blsSign demoHash11 (2 : ZMod 11) (1 : Fin 5) +
          blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5) ≠ 0 ∧
        blsSign demoHash11 (2 : ZMod 11) (1 : Fin 5) +
          blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5) +
          blsSign demoHash11 (-2 : ZMod 11) (1 : Fin 5) ≠ 0) ∧
      ((¬ ffPairing11.fastAggregateVerifyRFC demoHash11
            [ffPairing11.publicKey 2, ffPairing11.publicKey (-2)] (1 : Fin 5) 0 ∧
          ffPairing11.aggregateVerifyPoP demoHash11
            [ffPairing11.publicKey 2, ffPairing11.publicKey (-2)]
            [(1 : Fin 5), (1 : Fin 5)] 0) ∧
        (ffPairing11.fastAggregateVerifyUnchecked demoHash11
            [ffPairing11.publicKey 2, ffPairing11.publicKey (-2)] (1 : Fin 5) 0 ∧
          ffPairing11.fastAggregateVerifyUnchecked demoHash11
            [ffPairing11.publicKey 2, ffPairing11.publicKey (-2)] (2 : Fin 5) 0)) ∧
      (ffPairing11.fastAggregateVerifyRFC demoHash11
          [ffPairing11.publicKey 5] (0 : Fin 5)
          (blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5)) ∧
        ffPairing11.fastAggregateVerifyRFC demoHash11
          [ffPairing11.publicKey 2, ffPairing11.publicKey 5, ffPairing11.publicKey (-2)]
          (0 : Fin 5) (blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5)) ∧
        AggregateSignature.sbAsigWin true true
          [ffPairing11.publicKey 5] [(0 : Fin 5)]
          [ffPairing11.publicKey 2, ffPairing11.publicKey 5, ffPairing11.publicKey (-2)]
          [(0 : Fin 5), (0 : Fin 5), (0 : Fin 5)] = true) ∧
      ∀ j : Fin 3, ffPairing11.aggregateVerifyPoP demoHash11
        [ffPairing11.publicKey 2, ffPairing11.publicKey (-2), ffPairing11.publicKey 5]
        [j.succ.castSucc, j.succ.castSucc, (0 : Fin 5)]
        (blsAggregate [blsSign demoHash11 (2 : ZMod 11) (0 : Fin 5),
          blsSign demoHash11 (-2 : ZMod 11) (0 : Fin 5),
          blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5)]) := by
  have hx2 : (2 : ZMod 11) ≠ 0 := by decide
  have hx5 : (5 : ZMod 11) ≠ 0 := by decide
  have hm12 : (1 : Fin 5) ≠ (2 : Fin 5) := by decide
  have hH1 : demoHash11 (1 : Fin 5) ≠ 0 := by decide
  have hH0 : demoHash11 (0 : Fin 5) ≠ 0 := by decide
  have hpk13 : (2 : ZMod 11) + 5 ≠ 0 := by decide
  have hsig13 : blsSign demoHash11 (2 : ZMod 11) (1 : Fin 5) +
      blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5) ≠ 0 := by
    have h1 : blsSign demoHash11 (2 : ZMod 11) (1 : Fin 5) =
        ((2 : ZMod 11) * (2 : ZMod 11)) • (1 : ZMod 11) :=
      blsSign_of_hash_smul demoHash11 2 2 (1 : Fin 5) 1 (by decide)
    have h2 : blsSign demoHash11 (5 : ZMod 11) (0 : Fin 5) =
        ((5 : ZMod 11) * (1 : ZMod 11)) • (1 : ZMod 11) :=
      blsSign_of_hash_smul demoHash11 5 1 (0 : Fin 5) 1 (by decide)
    rw [h1, h2]
    decide
  have hsb := splitting_zero_wins_sbAsigWin ffPairing11 demoHash11 hx2 hx5 (0 : Fin 5)
    (1 : Fin 5) (2 : Fin 5) hm12
  have hpref := splitting_zero_reordered_nonzero_prefixes ffPairing11 demoHash11 hx2 hx5
    hH1 hH0 hpk13 hsig13
  have hdil := fastAggregateVerify_dilemma ffPairing11 demoHash11 hx2 (1 : Fin 5) (2 : Fin 5)
  have hkb := fastAggregateVerify_key_binding_wins_sbAsigWin ffPairing11 demoHash11 hx2 hx5
    (0 : Fin 5)
  have hprot := protocol_equivocation_attack ffPairing11 demoHash11 demoPopHash11 hx2 hx5
    (0 : Fin 5) (fun j : Fin 3 ↦ j.succ.castSucc)
  exact ⟨hsb, ⟨hpref.1, hpref.2.1, hpref.2.2.1⟩, hdil, hkb, hprot.2.2.2.2⟩

/-- Concrete prime parameter `q = 11` for `zmodPairingGroupFamily`. -/
def primeDesc11 : zmodPairingGroupFamily.G₀.Desc :=
  ⟨11, prime_eleven⟩

/-- The group order of `primeDesc11` in `zmodPairingGroupFamily` is `11`. -/
theorem primeDesc11_order : zmodPairingGroupFamily.G₀.order primeDesc11 = 11 := by
  rfl

/-- **Unconditional non-vacuity witness on `Cslib.Crypto.PairingGroupFamily`**: instantiates
`zmodPairingGroupFamily` at `primeDesc11` (`q = 11`) to witness both the `blsTypedROMScheme`
zero-key bug and the `sbAsigWin` splitting-zero attack. -/
theorem witness_cslib_pairingGroupFamily :
    ((0 : zmodPairingGroupFamily.G₁.Carrier primeDesc11),
        (0 : ZMod (zmodPairingGroupFamily.G₀.order primeDesc11))) ∈
        (zmodPairingGroupFamily.blsTypedROMScheme primeDesc11).keyGen.support ∧
      AggregateSignature.sbAsigWin true true
        [(BilinearPairing.ofPairingGroupFamily zmodPairingGroupFamily primeDesc11).publicKey 2,
          (BilinearPairing.ofPairingGroupFamily zmodPairingGroupFamily primeDesc11).publicKey (-2),
          (BilinearPairing.ofPairingGroupFamily zmodPairingGroupFamily primeDesc11).publicKey 5]
        [[false], [false], []]
        [(BilinearPairing.ofPairingGroupFamily zmodPairingGroupFamily primeDesc11).publicKey 2,
          (BilinearPairing.ofPairingGroupFamily zmodPairingGroupFamily primeDesc11).publicKey (-2),
          (BilinearPairing.ofPairingGroupFamily zmodPairingGroupFamily primeDesc11).publicKey 5]
        [[true], [true], []] = true := by
  have hx2 : (2 : ZMod (zmodPairingGroupFamily.G₀.order primeDesc11)) ≠ 0 := by decide
  have hx5 : (5 : ZMod (zmodPairingGroupFamily.G₀.order primeDesc11)) ≠ 0 := by decide
  have hm : ([false] : List Bool) ≠ [true] := by decide
  have hzero := blsTypedROMScheme_zero_key_mem_support zmodPairingGroupFamily primeDesc11
  have hsb := (pairingGroupFamily_splitting_zero_wins_sbAsigWin zmodPairingGroupFamily primeDesc11
    (fun bs ↦ ((bs.length + 1 : ℕ) : ZMod 11)) hx2 hx5 [] [false] [true] hm).2.2
  exact ⟨hzero, hsb⟩

end ConcreteFiniteFieldWitness

/-! ### Appendix: Exact BLS12-381 Subgroup Order and Proof-of-Concept Keys -/

section AppendixBLS12381

/-- Prime subgroup order `r` of BLS12-381
(`0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`), quoted verbatim in the
Section 5 Appendix PoC (`main.tex:384–385`). -/
def bls12381Order : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- Big-endian unsigned integer deserialization of a byte list (`main.tex:254–261`). -/
def fromBEBytes (bs : List UInt8) : ℕ :=
  bs.foldl (fun acc b ↦ acc * 256 + b.toNat) 0

/-- Verbatim 32-byte attacker secret key `x1_bytes` from the `blst`, `herumi`, and `milagro_bls`
Appendix PoCs (`main.tex:254–256, 283–285, 324–326, 357–359`). -/
def appendixX1Bytes : List UInt8 :=
  [99, 64, 58, 175, 15, 139, 113, 184, 37, 222, 127, 204, 233, 209, 34, 8,
   61, 27, 85, 251, 68, 31, 255, 214, 8, 189, 190, 71, 198, 16, 210, 91]

/-- Verbatim 32-byte colluding attacker secret key `x2_bytes` from the `blst`, `herumi`, and
`milagro_bls` Appendix PoCs (`main.tex:257–259, 286–288, 327–329, 360–362`). -/
def appendixX2Bytes : List UInt8 :=
  [16, 173, 108, 164, 26, 18, 11, 144, 13, 91, 88, 59, 31, 208, 181, 253,
   22, 162, 78, 7, 187, 222, 92, 40, 247, 66, 65, 183, 57, 239, 45, 166]

/-- Verbatim 32-byte honest user secret key `x3_bytes` from the `blst` Appendix PoC
(`main.tex:245–246`). -/
def appendixX3Bytes : List UInt8 :=
  [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7,
   0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]

/-- Exact big-endian verification of the Appendix splitting-zero keys (`main.tex:252–261`):
`fromBEBytes x1_bytes + fromBEBytes x2_bytes = bls12381Order`, and all three keys `x1, x2, x3`
lie strictly between `0` and `bls12381Order`. -/
theorem appendix_bls12381_key_bounds :
    fromBEBytes appendixX1Bytes + fromBEBytes appendixX2Bytes = bls12381Order ∧
      0 < fromBEBytes appendixX1Bytes ∧ fromBEBytes appendixX1Bytes < bls12381Order ∧
      0 < fromBEBytes appendixX2Bytes ∧ fromBEBytes appendixX2Bytes < bls12381Order ∧
      0 < fromBEBytes appendixX3Bytes ∧ fromBEBytes appendixX3Bytes < bls12381Order := by
  norm_num [fromBEBytes, appendixX1Bytes, appendixX2Bytes, appendixX3Bytes, bls12381Order]

private theorem natCast_zmod_ne_zero_of_pos_lt {n k : ℕ} (hpos : 0 < k) (hlt : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h
  exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hpos hdvd)

/-- Modular arithmetic properties of the Appendix `blst`/`herumi`/`milagro_bls` keys in
`ZMod bls12381Order`: `x1, x2, x3 ≠ 0`, `x2 = -x1`, `x1 + x2 = 0`, and `x1 + x3 ≠ 0`. -/
theorem appendix_bls12381_keys_zmod :
    ((fromBEBytes appendixX1Bytes : ZMod bls12381Order) ≠ 0) ∧
      ((fromBEBytes appendixX2Bytes : ZMod bls12381Order) ≠ 0) ∧
      ((fromBEBytes appendixX3Bytes : ZMod bls12381Order) ≠ 0) ∧
      ((fromBEBytes appendixX2Bytes : ZMod bls12381Order) =
        -(fromBEBytes appendixX1Bytes : ZMod bls12381Order)) ∧
      ((fromBEBytes appendixX1Bytes : ZMod bls12381Order) +
        (fromBEBytes appendixX2Bytes : ZMod bls12381Order) = 0) ∧
      ((fromBEBytes appendixX1Bytes : ZMod bls12381Order) +
        (fromBEBytes appendixX3Bytes : ZMod bls12381Order) ≠ 0) := by
  have hb := appendix_bls12381_key_bounds
  have hsum : (fromBEBytes appendixX1Bytes : ZMod bls12381Order) +
      (fromBEBytes appendixX2Bytes : ZMod bls12381Order) = 0 := by
    rw [← Nat.cast_add, hb.1, ZMod.natCast_self]
  have h13_bounds : 0 < fromBEBytes appendixX1Bytes + fromBEBytes appendixX3Bytes ∧
      fromBEBytes appendixX1Bytes + fromBEBytes appendixX3Bytes < bls12381Order := by
    norm_num [fromBEBytes, appendixX1Bytes, appendixX3Bytes, bls12381Order]
  refine ⟨natCast_zmod_ne_zero_of_pos_lt hb.2.1 hb.2.2.1,
    natCast_zmod_ne_zero_of_pos_lt hb.2.2.2.1 hb.2.2.2.2.1,
    natCast_zmod_ne_zero_of_pos_lt hb.2.2.2.2.2.1 hb.2.2.2.2.2.2,
    eq_neg_of_add_eq_zero_right hsum, hsum, ?_⟩
  rw [← Nat.cast_add]
  exact natCast_zmod_ne_zero_of_pos_lt h13_bounds.1 h13_bounds.2

/-- **Verification of the Appendix `blst` reordered splitting-zero attack** (`main.tex:243–273`):
on any `BilinearPairing r` of BLS12-381 order `r = bls12381Order`, the verbatim Appendix keys
`x1_bytes, x2_bytes, x3_bytes` verify `aggregateVerifyPoP [X₁, X₃, X₂] [m, m₃, m] σ₃` for every
message `m` (matching `TestSplittingZeroAttack`). -/
theorem appendix_blst_splitting_zero_attack {r : ℕ} {G₁ G₂ GT M : Type*}
    [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
    [Module (ZMod r) G₁] [Module (ZMod r) G₂] (hr : r = bls12381Order)
    (e : BilinearPairing r G₁ G₂ GT) (H : M → G₂) (m₃ m : M) :
    e.aggregateVerifyPoP H
      [e.publicKey (fromBEBytes appendixX1Bytes),
        e.publicKey (fromBEBytes appendixX3Bytes),
        e.publicKey (fromBEBytes appendixX2Bytes)]
      [m, m₃, m]
      (blsSign H (fromBEBytes appendixX3Bytes : ZMod r) m₃) := by
  subst hr
  have hk := appendix_bls12381_keys_zmod
  rw [hk.2.2.2.1]
  exact splitting_zero_reordered_aggregateVerifyPoP e H hk.1 hk.2.2.1 m₃ m

/-- Verbatim Section 5 Appendix PoC secret key `sk0 = 123456789` (`main.tex:387`). -/
def appendixSec5Sk0 : ℕ := 123456789

/-- Colluding partner secret key `sk1 = curve_order - sk0` (`main.tex:388`). -/
def appendixSec5Sk1 : ℕ := bls12381Order - appendixSec5Sk0

/-- Honest proposer secret key `sk2 = 1234` (`main.tex:389`). -/
def appendixSec5Sk2 : ℕ := 1234

/-- Modular arithmetic verification of the Section 5 Appendix PoC keys (`main.tex:384–390`). -/
theorem appendixSec5_keys_zmod :
    ((appendixSec5Sk0 : ZMod bls12381Order) ≠ 0) ∧
      ((appendixSec5Sk1 : ZMod bls12381Order) ≠ 0) ∧
      ((appendixSec5Sk2 : ZMod bls12381Order) ≠ 0) ∧
      ((appendixSec5Sk1 : ZMod bls12381Order) = -(appendixSec5Sk0 : ZMod bls12381Order)) ∧
      ((appendixSec5Sk0 : ZMod bls12381Order) + (appendixSec5Sk1 : ZMod bls12381Order) = 0) := by
  have hb : appendixSec5Sk0 + appendixSec5Sk1 = bls12381Order ∧
      0 < appendixSec5Sk0 ∧ appendixSec5Sk0 < bls12381Order ∧
      0 < appendixSec5Sk1 ∧ appendixSec5Sk1 < bls12381Order ∧
      0 < appendixSec5Sk2 ∧ appendixSec5Sk2 < bls12381Order := by
    norm_num [appendixSec5Sk0, appendixSec5Sk1, appendixSec5Sk2, bls12381Order]
  have hsum : (appendixSec5Sk0 : ZMod bls12381Order) +
      (appendixSec5Sk1 : ZMod bls12381Order) = 0 := by
    rw [← Nat.cast_add, hb.1, ZMod.natCast_self]
  exact ⟨natCast_zmod_ne_zero_of_pos_lt hb.2.1 hb.2.2.1,
    natCast_zmod_ne_zero_of_pos_lt hb.2.2.2.1 hb.2.2.2.2.1,
    natCast_zmod_ne_zero_of_pos_lt hb.2.2.2.2.2.1 hb.2.2.2.2.2.2,
    eq_neg_of_add_eq_zero_right hsum, hsum⟩

/-- **Verification of the Section 5 Appendix PoC** (`main.tex:382–411`): with `sk0 = 123456789`,
`sk1 = curve_order - sk0`, `sk2 = 1234`, aggregating one signature per key on `blk0` produces a
single `agg_sig` accepted on `[blk1, blk1, blk0]`, `[blk2, blk2, blk0]`, and
`[blk3, blk3, blk0]` simultaneously. -/
theorem appendix_sec5_protocol_equivocation {r : ℕ} {G₁ G₂ GT M : Type*}
    [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
    [Module (ZMod r) G₁] [Module (ZMod r) G₂] (hr : r = bls12381Order)
    (e : BilinearPairing r G₁ G₂ GT) (H : M → G₂) (H' : G₁ → G₂)
    (blk0 blk1 blk2 blk3 : M) :
    e.aggregateVerifyPoP H
        [e.publicKey appendixSec5Sk0, e.publicKey appendixSec5Sk1, e.publicKey appendixSec5Sk2]
        [blk1, blk1, blk0]
        (blsAggregate [blsSign H (appendixSec5Sk0 : ZMod r) blk0,
          blsSign H (appendixSec5Sk1 : ZMod r) blk0,
          blsSign H (appendixSec5Sk2 : ZMod r) blk0]) ∧
      e.aggregateVerifyPoP H
        [e.publicKey appendixSec5Sk0, e.publicKey appendixSec5Sk1, e.publicKey appendixSec5Sk2]
        [blk2, blk2, blk0]
        (blsAggregate [blsSign H (appendixSec5Sk0 : ZMod r) blk0,
          blsSign H (appendixSec5Sk1 : ZMod r) blk0,
          blsSign H (appendixSec5Sk2 : ZMod r) blk0]) ∧
      e.aggregateVerifyPoP H
        [e.publicKey appendixSec5Sk0, e.publicKey appendixSec5Sk1, e.publicKey appendixSec5Sk2]
        [blk3, blk3, blk0]
        (blsAggregate [blsSign H (appendixSec5Sk0 : ZMod r) blk0,
          blsSign H (appendixSec5Sk1 : ZMod r) blk0,
          blsSign H (appendixSec5Sk2 : ZMod r) blk0]) := by
  subst hr
  have hk := appendixSec5_keys_zmod
  rw [hk.2.2.2.1]
  have hprot := protocol_equivocation_attack e H H' hk.1 hk.2.2.1 blk0
    (fun j : Fin 3 ↦ match j with | 0 => blk1 | 1 => blk2 | 2 => blk3)
  exact ⟨hprot.2.2.2.2 0, hprot.2.2.2.2 1, hprot.2.2.2.2 2⟩

end AppendixBLS12381

end Papers.arxiv_2104_12255
