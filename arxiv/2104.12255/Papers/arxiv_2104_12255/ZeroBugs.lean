module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Thoi Minh Nguyen, "0",
   arXiv:2104.12255, https://arxiv.org/abs/2104.12255. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12255.Defs

/-!
# Section 3: Zero Public Key and Non-Canonical Decoding Bugs

Formalization of Section 3 (`main.tex:103–145`) and the `ethereum/py_ecc` byte-decoding exploit in
the Appendix (`main.tex:216–231`) of Quan Thoi Minh Nguyen, *"0"* (`arXiv:2104.12255`).

## Main definitions

* `Papers.arxiv_2104_12255.keyValidateBytesNaive`, `verifyBytesNaive`, `popVerifyBytesNaive`:
  byte-level zero-key validation comparing raw bytes against a single canonical encoding `z₀`
  (modeling `py_ecc`'s `is_Z1_pubkey` check against `[192, 0, …, 0]`; `main.tex:136`).
* `Papers.arxiv_2104_12255.keyValidateDecodeFirst`, `verifyDecodeFirst`: safer decode-then-check
  validation decoding bytes to group coordinates before checking `X ≠ 0` (`main.tex:138–142`).
* `Papers.arxiv_2104_12255.pyEccCanonicalZeroBytes`, `pyEccExploitZeroBytes`,
  `pyEccExploitSigBytes`, `pyEccIsInfinityEncoding`: concrete 48-byte/96-byte BLS12-381 encodings
  from `main.tex:136, 227–230`.

## Main results

* `zero_key_universal_verify`, `zero_key_breaks_message_binding`, `zero_key_popVerifyRaw`: the
  zero public key `X = 0` and zero signature `σ = 0` verify every message `m` and pass unvalidated
  `PopVerify` (`main.tex:105–109, 229–230`).
* `noncanonical_zero_encoding_bypass`: any non-canonical byte string `b ≠ z₀` decoding to `0`
  bypasses byte-level `KeyValidate`, verifies every message `m`, and passes `PopVerify`
  (`main.tex:134–137`).
* `decode_first_rejects_all_zero_encodings`, `verifyDecodeFirst_message_binding`: decoding before
  checking `X ≠ 0` rejects every zero encoding and restores single-signature message binding up to
  hash collisions (`main.tex:138–142`).
* `pyEcc_exploit_bypasses_naive_check`: concrete `py_ecc` bypass using `[64, 0, …, 0]` (`b"@" +
  b"\x00" * 47`) against the `[192, 0, …, 0]` check (`main.tex:136, 227–230`).
-/

public section

namespace Papers.arxiv_2104_12255

universe u₁ u₂ uT uM uB

section ZeroKey

variable {r : ℕ} {G₁ : Type u₁} {G₂ : Type u₂} {GT : Type uT} {M : Type uM}
  [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  [Module (ZMod r) G₁] [Module (ZMod r) G₂]

/-- **Zero key universal verification** (`main.tex:105–109`): for secret key `x = 0`, the derived
public key is `0`, the signature on any message is `0`, and `e(P₁, 0) = 1 = e(0, H(m))`, so
unvalidated BLS verification accepts `(0, m, 0)` for every message `m`. -/
theorem zero_key_universal_verify (e : BilinearPairing r G₁ G₂ GT) (H : M → G₂) (m : M) :
    e.publicKey 0 = 0 ∧ blsSign (r := r) H 0 m = 0 ∧ e.verifyRaw H 0 m 0 := by
  refine ⟨e.publicKey_zero, blsSign_zero H m, ?_⟩
  rw [e.verifyRaw_iff, e.pair_zero_right, e.pair_zero_left]

/-- Without `KeyValidate`, the zero key-signature pair `(0, 0)` breaks single-signature message
binding for any pair of messages `m₁, m₂` (`main.tex:105–110, 144`). -/
theorem zero_key_breaks_message_binding (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (m₁ m₂ : M) :
    e.verifyRaw H 0 m₁ 0 ∧ e.verifyRaw H 0 m₂ 0 :=
  ⟨(zero_key_universal_verify e H m₁).2.2, (zero_key_universal_verify e H m₂).2.2⟩

/-- Without `KeyValidate`, `(0, 0)` also passes raw `PopVerify` (`main.tex:230`). -/
theorem zero_key_popVerifyRaw (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂) :
    e.popVerifyRaw H' 0 0 := by
  rw [e.popVerifyRaw_iff, e.pair_zero_left, e.pair_zero_right]

end ZeroKey

section RepresentationGap

variable {r : ℕ} {G₁ : Type u₁} {G₂ : Type u₂} {GT : Type uT} {M : Type uM} {Bytes : Type uB}
  [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  [Module (ZMod r) G₁] [Module (ZMod r) G₂]

/-- Naive byte-level `KeyValidate` (`main.tex:136`): checks only that the byte array `b` differs
from one designated canonical zero encoding `z₀` and decodes to some point in `G₁`. -/
def keyValidateBytesNaive (decode : Bytes → Option G₁) (z₀ b : Bytes) : Prop :=
  b ≠ z₀ ∧ (decode b).isSome = true

/-- Single-signature verification using naive byte-level `KeyValidate` (`main.tex:134–137`). -/
def verifyBytesNaive (e : BilinearPairing r G₁ G₂ GT) (H : M → G₂)
    (decode : Bytes → Option G₁) (z₀ b : Bytes) (m : M) (σ : G₂) : Prop :=
  keyValidateBytesNaive decode z₀ b ∧ ∃ X : G₁, decode b = some X ∧ e.verifyRaw H X m σ

/-- Proof-of-possession verification using naive byte-level `KeyValidate` (`main.tex:230`). -/
def popVerifyBytesNaive (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂)
    (decode : Bytes → Option G₁) (z₀ b : Bytes) (Y : G₂) : Prop :=
  keyValidateBytesNaive decode z₀ b ∧ ∃ X : G₁, decode b = some X ∧ e.popVerifyRaw H' X Y

/-- Safer decode-then-check `KeyValidate` (`main.tex:138–142`): decode `b` to coordinate form
`X ∈ G₁` first, then check `X ≠ 0`. -/
def keyValidateDecodeFirst (decode : Bytes → Option G₁) (b : Bytes) : Prop :=
  ∃ X : G₁, decode b = some X ∧ X ≠ 0

/-- Single-signature verification using decode-then-check `KeyValidate` (`main.tex:138–142`). -/
def verifyDecodeFirst (e : BilinearPairing r G₁ G₂ GT) (H : M → G₂)
    (decode : Bytes → Option G₁) (b : Bytes) (m : M) (σ : G₂) : Prop :=
  ∃ X : G₁, decode b = some X ∧ e.verify H X m σ

/-- **Non-canonical zero-encoding bypass** (`main.tex:134–137, 229–230`): whenever a byte array
`b ≠ z₀` decodes to the identity point `0 ∈ G₁`, `b` bypasses `keyValidateBytesNaive`, verifies
signature `0` on every message `m`, and passes `popVerifyBytesNaive` with proof `0`. -/
theorem noncanonical_zero_encoding_bypass (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (H' : G₁ → G₂) (decode : Bytes → Option G₁)
    {z₀ b : Bytes} (hne : b ≠ z₀) (hdec : decode b = some 0) :
    keyValidateBytesNaive decode z₀ b ∧
      (∀ m : M, verifyBytesNaive e H decode z₀ b m 0) ∧
      popVerifyBytesNaive e H' decode z₀ b 0 := by
  have hkv : keyValidateBytesNaive decode z₀ b := ⟨hne, by rw [hdec]; rfl⟩
  refine ⟨hkv, fun m ↦ ⟨hkv, 0, hdec, (zero_key_universal_verify e H m).2.2⟩,
    ⟨hkv, 0, hdec, zero_key_popVerifyRaw e H'⟩⟩

/-- **Decode-first validation rejects every zero encoding** (`main.tex:138–142`): any byte array
decoding to `0` fails `keyValidateDecodeFirst` and cannot verify any signature, regardless of
whether it equals `z₀`. -/
theorem decode_first_rejects_all_zero_encodings (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (decode : Bytes → Option G₁) {b : Bytes} (hdec : decode b = some 0) :
    ¬ keyValidateDecodeFirst decode b ∧ ∀ m σ, ¬ verifyDecodeFirst e H decode b m σ := by
  constructor
  · rintro ⟨X, hX, hne⟩
    rw [hdec] at hX
    exact hne (Option.some.inj hX).symm
  · rintro m σ ⟨X, hX, hv⟩
    rw [e.verify_iff, keyValidate_iff] at hv
    rw [hdec] at hX
    exact hv.1 (Option.some.inj hX).symm

/-- Decode-first single-signature verification restores message binding up to hash collisions
(`main.tex:138–142, 148`). -/
theorem verifyDecodeFirst_message_binding (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (decode : Bytes → Option G₁) {b : Bytes} {m₁ m₂ : M} {σ : G₂}
    (h₁ : verifyDecodeFirst e H decode b m₁ σ) (h₂ : verifyDecodeFirst e H decode b m₂ σ) :
    H m₁ = H m₂ := by
  rcases h₁ with ⟨X₁, hdec₁, hv₁⟩
  rcases h₂ with ⟨X₂, hdec₂, hv₂⟩
  rw [hdec₁] at hdec₂
  obtain rfl : X₁ = X₂ := Option.some.inj hdec₂
  exact e.verify_message_binding H hv₁ hv₂

end RepresentationGap

section PyEccConcrete

variable {r : ℕ} {G₁ : Type u₁} {G₂ : Type u₂} {GT : Type uT} {M : Type uM}
  [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  [Module (ZMod r) G₁] [Module (ZMod r) G₂]

/-- Canonical BLS12-381 compressed point-at-infinity public key `[192, 0, …, 0]` (48 bytes;
`0xc0 = 0x80 | 0x40`, compression and infinity flags both set; `main.tex:136`). -/
def pyEccCanonicalZeroBytes : List UInt8 :=
  (192 : UInt8) :: List.replicate 47 (0 : UInt8)

/-- Non-canonical BLS12-381 zero public key `[64, 0, …, 0]` (`b"@" + b"\x00" * 47`, 48 bytes;
`0x40` infinity flag set without compression flag; `main.tex:136, 227`). -/
def pyEccExploitZeroBytes : List UInt8 :=
  (64 : UInt8) :: List.replicate 47 (0 : UInt8)

/-- Non-canonical 96-byte zero signature `b"@" + b"\x00" * 95` (`main.tex:228`). -/
def pyEccExploitSigBytes : List UInt8 :=
  (64 : UInt8) :: List.replicate 95 (0 : UInt8)

/-- Predicate capturing BLS12-381 encodings of the point at infinity of byte length `len` whose
leading byte has the infinity bit (`0x40 = 64`) set and whose remaining bytes are all zero
(`main.tex:136`). -/
def pyEccIsInfinityEncoding (bs : List UInt8) (len : ℕ) : Bool :=
  match bs with
  | [] => false
  | b0 :: rest => (bs.length == len) && ((b0 &&& (64 : UInt8)) != 0) && rest.all (· == 0)

/-- Concrete `py_ecc` byte-array properties (`main.tex:136, 227–230`): `[64, 0, …, 0]` has length
48, differs from `[192, 0, …, 0]`, and both satisfy `pyEccIsInfinityEncoding · 48`. -/
theorem pyEcc_zero_bytes_properties :
    pyEccExploitZeroBytes ≠ pyEccCanonicalZeroBytes ∧
      pyEccCanonicalZeroBytes.length = 48 ∧
      pyEccExploitZeroBytes.length = 48 ∧
      pyEccExploitSigBytes.length = 96 ∧
      pyEccIsInfinityEncoding pyEccCanonicalZeroBytes 48 = true ∧
      pyEccIsInfinityEncoding pyEccExploitZeroBytes 48 = true ∧
      pyEccIsInfinityEncoding pyEccExploitSigBytes 96 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Concrete `py_ecc` zero-key bypass** (`main.tex:136, 227–230`): for any decoder `decode` that
maps every 48-byte infinity encoding to `some 0`, `pyEccExploitZeroBytes` (`[64, 0, …, 0]`)
bypasses the naive `[192, 0, …, 0]` byte check, verifies signature `0` for every message `m`, and
passes `PopVerify`, whereas decode-first validation rejects it. -/
theorem pyEcc_exploit_bypasses_naive_check (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (H' : G₁ → G₂) (decode : List UInt8 → Option G₁)
    (hinf : ∀ bs, pyEccIsInfinityEncoding bs 48 = true → decode bs = some 0) :
    keyValidateBytesNaive decode pyEccCanonicalZeroBytes pyEccExploitZeroBytes ∧
      (∀ m : M, verifyBytesNaive e H decode pyEccCanonicalZeroBytes pyEccExploitZeroBytes m 0) ∧
      popVerifyBytesNaive e H' decode pyEccCanonicalZeroBytes pyEccExploitZeroBytes 0 ∧
      ¬ keyValidateDecodeFirst decode pyEccExploitZeroBytes := by
  have hprops := pyEcc_zero_bytes_properties
  have hdec : decode pyEccExploitZeroBytes = some 0 := hinf _ hprops.2.2.2.2.2.1
  have hbyp := noncanonical_zero_encoding_bypass e H H' decode hprops.1 hdec
  have hrej := (decode_first_rejects_all_zero_encodings e H decode hdec).1
  exact ⟨hbyp.1, hbyp.2.1, hbyp.2.2, hrej⟩

end PyEccConcrete

end Papers.arxiv_2104_12255
