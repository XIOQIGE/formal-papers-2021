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
public import Papers.arxiv_2104_12255.Defs
public import Papers.arxiv_2104_12255.SplittingZero
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Bridge to `CslibFrontier` Pairing Groups, Typed BLS, and Strong Binding

Connects the algebraic formalization of Quan Thoi Minh Nguyen, *"0"* (`arXiv:2104.12255`) directly
to the upstream `CslibFrontier` cryptographic carriers:

* `Cslib.Crypto.PairingGroupFamily` (`CslibFrontier.Crypto.Computational.Pairing`),
* `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme`
  (`CslibFrontier.Crypto.Computational.Pairing.BLS`),
* `Cslib.Crypto.AggregateSignature.sbAsigWin`
  (`CslibFrontier.Crypto.Computational.Signature.Aggregate`).

## Main definitions

* `Papers.arxiv_2104_12255.BilinearPairing.ofPairingGroupFamily`: canonical conversion from any
  `P : Cslib.Crypto.PairingGroupFamily` and parameters `d : P.G₀.Desc` into a `BilinearPairing`.
* `Papers.arxiv_2104_12255.zmodPrimeOrderGroupFamily`,
  `Papers.arxiv_2104_12255.zmodPairingGroupFamily`: concrete polynomial-time
  `Cslib.Crypto.PairingGroupFamily` over prime-order `ZMod q` groups, witnessing non-vacuity of
  every `PairingGroupFamily` theorem.

## Main results

* `blsTypedROMScheme_correct_recall`, `blsTypedROMScheme_unique_recall`: 1:1 recalls of upstream
  `CslibFrontier` BLS correctness and uniqueness theorems (`main.tex:70–75`).
* `blsTypedROMScheme_zero_key_mem_support`, `blsTypedROMScheme_zero_key_verifies_every_hash`:
  direct demonstration of the Section 3 zero-key bug (`main.tex:105–109`) on the upstream
  `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme`.
* `pairingGroupFamily_splitting_zero_wins_sbAsigWin`,
  `pairingGroupFamily_fastAggregateVerify_dilemma`,
  `pairingGroupFamily_fastAggregateVerify_key_binding_wins_sbAsigWin`: Sections 4–4.1 attacks
  instantiated directly on any `Cslib.Crypto.PairingGroupFamily`.
-/

public section

namespace Papers.arxiv_2104_12255

open Cslib.Crypto Turing.MultiTapeTM

section PairingGroupFamilyBridge

/-- Every `P : Cslib.Crypto.PairingGroupFamily` at parameters `d : P.G₀.Desc` canonically induces
a `BilinearPairing` with public-key group `G₁ = P.G₁.Carrier d`, signature/hash group
`G₂ = P.G₀.Carrier d`, and multiplicative target group `GT = Multiplicative (P.GT.Carrier d)`
(`main.tex:64–75`). -/
def BilinearPairing.ofPairingGroupFamily (P : PairingGroupFamily) (d : P.G₀.Desc) :
    BilinearPairing (P.G₀.order d) (P.G₁.Carrier d) (P.G₀.Carrier d)
      (Multiplicative (P.GT.Carrier d)) where
  gen₁ := P.G₁.generator d
  gen₂ := P.G₀.generator d
  gen₁_surjective := P.G₁.toFamily.smul_generator_surjective d
  gen₂_surjective := P.G₀.smul_generator_surjective d
  bilin :=
    { toFun := fun X ↦
        { toFun := fun Q ↦ Additive.ofMul (Multiplicative.ofAdd (P.pair d Q X))
          map_zero' := by simp only [map_zero, LinearMap.zero_apply]; rfl
          map_add' := fun Q₁ Q₂ ↦ by simp only [map_add, LinearMap.add_apply]; rfl }
      map_zero' := by
        ext Q
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, AddMonoidHom.zero_apply]
        rfl
      map_add' := fun X₁ X₂ ↦ by
        ext Q
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, AddMonoidHom.add_apply]
        rfl }
  nondegenerate := by
    intro h
    apply P.pair_generator_ne_zero (d := d)
    have h' := congrArg Multiplicative.toAdd h
    simpa only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, toAdd_ofAdd, toAdd_one] using h'

/-- Evaluating `ofPairingGroupFamily` agrees with `P.pair d` (with swapped source arguments and
multiplicative target notation). -/
@[simp]
theorem BilinearPairing.ofPairingGroupFamily_pair (P : PairingGroupFamily) (d : P.G₀.Desc)
    (X : P.G₁.Carrier d) (Q : P.G₀.Carrier d) :
    (BilinearPairing.ofPairingGroupFamily P d).pair X Q =
      Multiplicative.ofAdd (P.pair d Q X) := by
  rw [BilinearPairing.pair_eq_toMul_bilin]
  rfl

/-- 1:1 recall of BLS single-signature correctness (`main.tex:73–74`) from
`CslibFrontier.Crypto.Computational.Pairing.BLS`. -/
theorem blsTypedROMScheme_correct_recall (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    (P.blsTypedROMScheme d).Correct :=
  P.blsTypedROMScheme_correct d

/-- 1:1 recall of BLS signature uniqueness from `CslibFrontier.Crypto.Computational.Pairing.BLS`. -/
theorem blsTypedROMScheme_unique_recall (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₁.Carrier d) (h σ₁ σ₂ : P.G₀.Carrier d)
    (h₁ : P.pair d h u = P.pair d σ₁ (P.G₁.generator d))
    (h₂ : P.pair d h u = P.pair d σ₂ (P.G₁.generator d)) :
    σ₁ = σ₂ :=
  P.blsTypedROMScheme_unique d u h σ₁ σ₂ h₁ h₂

/-- **Section 3 zero-key bug on upstream `CslibFrontier` `blsTypedROMScheme`**
(`main.tex:105–109`): `(0, 0)` lies in the support of `(P.blsTypedROMScheme d).keyGen`. -/
theorem blsTypedROMScheme_zero_key_mem_support (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ((0 : P.G₁.Carrier d), (0 : ZMod (P.G₀.order d))) ∈ (P.blsTypedROMScheme d).keyGen.support := by
  simp only [PairingGroupFamily.blsTypedROMScheme, PMF.mem_support_map_iff]
  refine ⟨0, ?_, by simp only [zero_smul]⟩
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- **Section 3 universal zero-key verification on upstream `CslibFrontier` `blsTypedROMScheme`**
(`main.tex:105–109`): under `u = 0` and `σ = 0`, the verification equation of
`P.blsTypedROMScheme d` evaluates to `true` for every hash point `h : P.G₀.Carrier d`. -/
theorem blsTypedROMScheme_zero_key_verifies_every_hash (P : PairingGroupFamily) (d : P.G₀.Desc)
    (h : P.G₀.Carrier d) :
    decide (P.pair d h (0 : P.G₁.Carrier d) = P.pair d (0 : P.G₀.Carrier d) (P.G₁.generator d)) =
      true := by
  simp only [map_zero, LinearMap.zero_apply, decide_true]

/-- **Section 4 splitting-zero attack and Boneh–Shoup Strong Binding failure on any
`Cslib.Crypto.PairingGroupFamily`** (`main.tex:148–164`): for any non-zero `x₁, x₃` and distinct
messages `m₁ ≠ m₂`, the splitting-zero attack passes `aggregateVerifyPoP` on both message vectors
and wins `Cslib.Crypto.AggregateSignature.sbAsigWin`. -/
theorem pairingGroupFamily_splitting_zero_wins_sbAsigWin (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H : List Bool → P.G₀.Carrier d) {x₁ x₃ : ZMod (P.G₀.order d)} (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (m₃ m₁ m₂ : List Bool) (hm : m₁ ≠ m₂) :
    (BilinearPairing.ofPairingGroupFamily P d).aggregateVerifyPoP H
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁),
          (BilinearPairing.ofPairingGroupFamily P d).publicKey x₃]
        [m₁, m₁, m₃] (blsSign H x₃ m₃) ∧
      (BilinearPairing.ofPairingGroupFamily P d).aggregateVerifyPoP H
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁),
          (BilinearPairing.ofPairingGroupFamily P d).publicKey x₃]
        [m₂, m₂, m₃] (blsSign H x₃ m₃) ∧
      AggregateSignature.sbAsigWin true true
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁),
          (BilinearPairing.ofPairingGroupFamily P d).publicKey x₃] [m₁, m₁, m₃]
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁),
          (BilinearPairing.ofPairingGroupFamily P d).publicKey x₃] [m₂, m₂, m₃] = true :=
  splitting_zero_wins_sbAsigWin (BilinearPairing.ofPairingGroupFamily P d) H hx₁ hx₃ m₃ m₁ m₂ hm

/-- **Section 4.1 `FastAggregateVerify` dilemma on any `Cslib.Crypto.PairingGroupFamily`**
(`main.tex:180–183`). -/
theorem pairingGroupFamily_fastAggregateVerify_dilemma (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H : List Bool → P.G₀.Carrier d) {x₁ : ZMod (P.G₀.order d)} (hx₁ : x₁ ≠ 0)
    (m₁ m₂ : List Bool) :
    (¬ (BilinearPairing.ofPairingGroupFamily P d).fastAggregateVerifyRFC H
          [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
            (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁)] m₁ 0 ∧
        (BilinearPairing.ofPairingGroupFamily P d).aggregateVerifyPoP H
          [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
            (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁)] [m₁, m₁] 0) ∧
      ((BilinearPairing.ofPairingGroupFamily P d).fastAggregateVerifyUnchecked H
          [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
            (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁)] m₁ 0 ∧
        (BilinearPairing.ofPairingGroupFamily P d).fastAggregateVerifyUnchecked H
          [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
            (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁)] m₂ 0) :=
  fastAggregateVerify_dilemma (BilinearPairing.ofPairingGroupFamily P d) H hx₁ m₁ m₂

/-- **Section 4.1 key-binding attack winning `sbAsigWin` on any
`Cslib.Crypto.PairingGroupFamily`** (`main.tex:185`). -/
theorem pairingGroupFamily_fastAggregateVerify_key_binding_wins_sbAsigWin
    (P : PairingGroupFamily) (d : P.G₀.Desc) (H : List Bool → P.G₀.Carrier d)
    {x₁ x : ZMod (P.G₀.order d)} (hx₁ : x₁ ≠ 0) (hx : x ≠ 0) (m' : List Bool) :
    (BilinearPairing.ofPairingGroupFamily P d).fastAggregateVerifyRFC H
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x] m' (blsSign H x m') ∧
      (BilinearPairing.ofPairingGroupFamily P d).fastAggregateVerifyRFC H
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey x,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁)] m'
        (blsSign H x m') ∧
      AggregateSignature.sbAsigWin true true
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x] [m']
        [(BilinearPairing.ofPairingGroupFamily P d).publicKey x₁,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey x,
          (BilinearPairing.ofPairingGroupFamily P d).publicKey (-x₁)] [m', m', m'] = true :=
  fastAggregateVerify_key_binding_wins_sbAsigWin
    (BilinearPairing.ofPairingGroupFamily P d) H hx₁ hx m'

end PairingGroupFamilyBridge

/-! ### Concrete `Cslib.Crypto.PairingGroupFamily` Inhabitant -/

section ConcretePairingGroupFamily

/-- Prime-order parameter descriptor `{ q : ℕ // q.Prime }` for the additive `ZMod q` pairing
group family. -/
abbrev PrimeDesc : Type := { q : ℕ // q.Prime }

/-- Binary encoding of a prime parameter `d : PrimeDesc`. -/
@[expose] def encPrimeDesc : PrimeDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

/-- Forgetting the primality proof in `PrimeDesc` is computable in polynomial time. -/
theorem computableInPolyTime_primeDesc_val :
    ComputableInPolyTime (Subtype.val : PrimeDesc → ℕ) encPrimeDesc encNat :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Addition of encoded `ZMod q` elements modulo `q`. -/
@[expose] def zmodAddEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (d, x, y) => ((ofBits x + ofBits y) % d.val).bits

/-- Scalar multiplication of an encoded `ZMod q` element by a natural number modulo `q`. -/
@[expose] def zmodSmulEncoded : PrimeDesc × ℕ × List Bool → List Bool
  | (d, a, x) => ((a * ofBits x) % d.val).bits

/-- Bilinear pairing of two encoded `ZMod q` elements via multiplication modulo `q`. -/
@[expose] def zmodPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (d, x, y) => ((ofBits x * ofBits y) % d.val).bits

/-- Modular addition on encoded `ZMod q` elements is computable in polynomial time. -/
theorem zmodAddEncoded_polyTime :
    ComputableInPolyTime zmodAddEncoded (encDescBitsPair encPrimeDesc) encBits := by
  change ComputableInPolyTime (fun p ↦ zmodAddEncoded p) _ _
  have hval := computableInPolyTime_primeDesc_val
  have hleft : ComputableInPolyTime
      (fun p : PrimeDesc × List Bool × List Bool ↦ ofBits p.2.1 + ofBits p.2.2)
      (encDescBitsPair encPrimeDesc) encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop)
  simpa only [zmodAddEncoded, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod' (input := encDescBitsPair encPrimeDesc)
      (left := fun p ↦ ofBits p.2.1 + ofBits p.2.2) (right := fun p ↦ p.1.val)
      hleft (by fun_prop)).encoding_comp

/-- Modular scalar multiplication on encoded `ZMod q` elements is computable in polynomial time. -/
theorem zmodSmulEncoded_polyTime :
    ComputableInPolyTime zmodSmulEncoded
      (encPair encPrimeDesc (encPair encNat encBits)) encBits := by
  change ComputableInPolyTime (fun p ↦ zmodSmulEncoded p) _ _
  have hval := computableInPolyTime_primeDesc_val
  have hleft : ComputableInPolyTime
      (fun p : PrimeDesc × ℕ × List Bool ↦ p.2.1 * ofBits p.2.2)
      (encPair encPrimeDesc (encPair encNat encBits)) encNat :=
    ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop)
  simpa only [zmodSmulEncoded, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod'
      (input := encPair encPrimeDesc (encPair encNat encBits))
      (left := fun p ↦ p.2.1 * ofBits p.2.2) (right := fun p ↦ p.1.val)
      hleft (by fun_prop)).encoding_comp

/-- Modular multiplication pairing on encoded `ZMod q` elements is computable in polynomial time.
-/
theorem zmodPairEncoded_polyTime :
    ComputableInPolyTime zmodPairEncoded (encDescBitsPair encPrimeDesc) encBits := by
  change ComputableInPolyTime (fun p ↦ zmodPairEncoded p) _ _
  have hval := computableInPolyTime_primeDesc_val
  have hleft : ComputableInPolyTime
      (fun p : PrimeDesc × List Bool × List Bool ↦ ofBits p.2.1 * ofBits p.2.2)
      (encDescBitsPair encPrimeDesc) encNat :=
    ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop)
  simpa only [zmodPairEncoded, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod' (input := encDescBitsPair encPrimeDesc)
      (left := fun p ↦ ofBits p.2.1 * ofBits p.2.2) (right := fun p ↦ p.1.val)
      hleft (by fun_prop)).encoding_comp

/-- Concrete `Cslib.Crypto.PrimeOrderGroupFamily` with carrier `ZMod q` (additive group of prime
order `q`), generator `1`, and binary modular arithmetic. -/
@[expose] def zmodPrimeOrderGroupFamily : PrimeOrderGroupFamily where
  Desc := PrimeDesc
  encDesc := encPrimeDesc
  order d := d.val
  prime_order d := d.property
  Carrier d := ZMod d.val
  generator d := (1 : ZMod d.val)
  card_carrier d := Nat.card_zmod d.val
  generator_ne_zero d := by
    have : Fact d.val.Prime := ⟨d.property⟩
    exact one_ne_zero
  encode d x := x.val.bits
  encode_injective d x y h := by
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    exact ZMod.val_injective d.val (encNat.injective h)
  add := zmodAddEncoded
  add_encode d x y := by
    simp only [zmodAddEncoded, ofBits_bits]
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    rw [ZMod.val_add]
  smul := zmodSmulEncoded
  smul_encode d a x := by
    simp only [zmodSmulEncoded, ofBits_bits, smul_eq_mul]
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := computableInPolyTime_primeDesc_val
  computableInPolyTime_generator := by
    have hconst : ComputableInPolyTime (fun _ : PrimeDesc ↦ (1 : ℕ)) encPrimeDesc encNat := by
      fun_prop
    have h1 : ∀ d : PrimeDesc, ((1 : ZMod d.val).val).bits = (1 : ℕ).bits := fun d ↦ by
      have : NeZero d.val := ⟨d.property.ne_zero⟩
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt d.property.one_lt]
    simpa only [encNat_apply, Function.comp_def, h1] using hconst.encoding_comp
  computableInPolyTime_add := zmodAddEncoded_polyTime
  computableInPolyTime_smul := zmodSmulEncoded_polyTime

/-- Concrete `Cslib.Crypto.PairingGroupFamily` over prime-order `ZMod q` groups with bilinear
multiplication pairing `(a, b) ↦ a * b`, providing an unconditional non-vacuity witness for every
theorem parameterized by `P : Cslib.Crypto.PairingGroupFamily`. -/
@[expose] def zmodPairingGroupFamily : PairingGroupFamily where
  G₀ := zmodPrimeOrderGroupFamily
  G₁ := zmodPrimeOrderGroupFamily.self
  GT := zmodPrimeOrderGroupFamily.self
  pair d := LinearMap.mul (ZMod d.val) (ZMod d.val)
  pair_generator d := by
    change (1 : ZMod d.val) * (1 : ZMod d.val) = (1 : ZMod d.val)
    exact mul_one 1
  pairEncoded := zmodPairEncoded
  pairEncoded_encode d u v := by
    let u' : ZMod d.val := u
    let v' : ZMod d.val := v
    change ((ofBits u'.val.bits * ofBits v'.val.bits) % d.val).bits = (u' * v').val.bits
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    rw [ofBits_bits, ofBits_bits, ZMod.val_mul]
  computableInPolyTime_pairEncoded := zmodPairEncoded_polyTime

end ConcretePairingGroupFamily

end Papers.arxiv_2104_12255
