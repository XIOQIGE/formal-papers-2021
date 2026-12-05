/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph J. Kearney, Carlos A. Perez-Delgado,
   "Vulnerability of Blockchain Technologies to Quantum Attacks", arXiv:2105.01815,
   https://arxiv.org/abs/2105.01815v1, DOI: https://doi.org/10.1016/j.array.2021.100065. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Crypto.Computational.RSATrapdoor
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quantum Discrete-Logarithm and Factoring Attacks on Blockchain Signatures

Formalizes the cryptographic signature schemes and Shor-algorithm key-recovery / universal-forgery
attacks analyzed in Joseph J. Kearney and Carlos A. Perez-Delgado, *Vulnerability of Blockchain
Technologies to Quantum Attacks* (`arXiv:2105.01815`, Sections 2.1–2.2 and 5.1–5.5):

* **ECDSA (Bitcoin, Ethereum, Litecoin; `main.tex:162, 168–174, 186, 190, 202, 206`)**: models
  signing $S = k^{-1}(h(m) + d_A \cdot R) \bmod p$ over any `Cslib.Crypto.PrimeOrderGroupFamily`,
  proves verification correctness, Ethereum public-key recovery (`main.tex:186`) and its
  uniqueness, universal forgery from a discrete-logarithm oracle, full Ethereum account takeover
  from a single outgoing transaction (`main.tex:190, 304`), and classical nonce-reuse key recovery.
* **EdDSA (ZCash and Monero; `main.tex:220, 230, 247–255, 287`)**: models ZCash's EdDSA signing
  $R = rB$, $S = (r + H(R, A, M)a) \bmod \mathcal{L}$, proves verification correctness and
  universal forgery from a discrete-logarithm oracle, and characterizes the parenthesization
  discrepancy in `main.tex:220` (`s = (r + H(R, K, m)) · k` vs. `s = r + H(R, K, m) · k`).
* **RSA factoring key recovery (`main.tex:61, 84–86`)**: proves over `Cslib.Crypto.RSADesc` that
  any prime factorization $p \cdot q = N$ of the RSA modulus recovers a valid decryption exponent
  inverting `Cslib.Crypto.rsaEval` on every $x < N$.

## Main definitions

* `Papers.«arxiv-2105.01815».IsDLogOracle`: exact discrete-logarithm solver on a prime-order group.
* `Papers.«arxiv-2105.01815».EcdsaSignature`, `ecdsaSign`, `ecdsaVerifyPoint`, `EcdsaVerify`,
  `ecdsaRecoverPubKey`: ECDSA signing, verification, and Ethereum public-key recovery.
* `Papers.«arxiv-2105.01815».EddsaSignature`, `eddsaSign`, `EddsaVerify`: EdDSA signing and
  verification.
* `Papers.«arxiv-2105.01815».moneroLiteralEddsaS`: literal `main.tex:220` formula.
* `Papers.«arxiv-2105.01815».rsaRecoverPrivateExp`: RSA private exponent computed from factors.

## Main results

* `Papers.«arxiv-2105.01815».ecdsaVerify_ecdsaSign`: ECDSA verification correctness.
* `Papers.«arxiv-2105.01815».ethereum_publicKeyRecovery`, `ethereum_publicKeyRecovery_unique`:
  exactness and uniqueness of Ethereum public-key recovery.
* `Papers.«arxiv-2105.01815».ecdsa_dlog_universal_forgery`: Shor DL oracle breaks ECDSA.
* `Papers.«arxiv-2105.01815».ethereum_account_takeover_from_single_tx`: account takeover from one
  signed outgoing Ethereum transaction.
* `Papers.«arxiv-2105.01815».eddsaVerify_eddsaSign`, `eddsa_dlog_universal_forgery`: EdDSA
  correctness and universal forgery under a DL oracle.
* `Papers.«arxiv-2105.01815».monero_eddsa_literal_verify_iff`: exact failure characterization for
  the literal formula at `main.tex:220`.
* `Papers.«arxiv-2105.01815».rsa_factoring_key_recovery`: prime factorization breaks RSA inversion.
-/

namespace Papers.arxiv_2105_01815

open Cslib.Crypto

/-! ### Discrete-Logarithm Oracle over Prime-Order Groups -/

/-- An exact discrete-logarithm oracle on the prime-order group `F.Carrier d` (modeling a quantum
attacker running Shor's discrete-logarithm algorithm, `main.tex:84, 168`). -/
def IsDLogOracle (F : PrimeOrderGroupFamily) (d : F.Desc)
    (oracle : F.Carrier d → ZMod (F.order d)) : Prop :=
  ∀ Q : F.Carrier d, oracle Q • F.generator d = Q

/-- Characterization of `IsDLogOracle` without unfolding across module boundaries. -/
theorem isDLogOracle_iff {F : PrimeOrderGroupFamily} {d : F.Desc}
    {oracle : F.Carrier d → ZMod (F.order d)} :
    IsDLogOracle F d oracle ↔ ∀ Q : F.Carrier d, oracle Q • F.generator d = Q :=
  Iff.rfl

/-- A discrete-logarithm oracle recovers the exact unique private key from any public key
`sk • g` (`main.tex:168, 170`). -/
theorem dlogOracle_smul_generator {F : PrimeOrderGroupFamily} {d : F.Desc}
    {oracle : F.Carrier d → ZMod (F.order d)} (hO : IsDLogOracle F d oracle)
    (sk : ZMod (F.order d)) :
    oracle (sk • F.generator d) = sk :=
  F.smul_generator_injective d (hO (sk • F.generator d))

/-! ### ECDSA (Bitcoin, Ethereum, Litecoin) and Ethereum Public-Key Recovery -/

/-- An ECDSA signature pair `(r, s)` in `ZMod q` (corresponding to `(R, S)` in `main.tex:162`). -/
@[ext]
structure EcdsaSignature (q : ℕ) where
  /-- The `x`-coordinate projection `R` of the ephemeral public key `k • G`. -/
  r : ZMod q
  /-- The scalar signature component `S = k⁻¹ (H(m) + sk · R) mod q`. -/
  s : ZMod q

/-- ECDSA signing equation (`main.tex:162`): given coordinate projection `xCoord`, private key `sk`,
ephemeral nonce `k`, and message digest `msgHash`, produces `(R, S)` with
`R = xCoord (k • G)` and `S = k⁻¹ * (msgHash + sk * R)`. -/
def ecdsaSign (F : PrimeOrderGroupFamily) (d : F.Desc)
    (xCoord : F.Carrier d → ZMod (F.order d))
    (sk k msgHash : ZMod (F.order d)) : EcdsaSignature (F.order d) where
  r := xCoord (k • F.generator d)
  s := k⁻¹ * (msgHash + sk * xCoord (k • F.generator d))

@[simp]
theorem ecdsaSign_r (F : PrimeOrderGroupFamily) (d : F.Desc)
    (xCoord : F.Carrier d → ZMod (F.order d)) (sk k msgHash : ZMod (F.order d)) :
    (ecdsaSign F d xCoord sk k msgHash).r = xCoord (k • F.generator d) := by
  rfl

@[simp]
theorem ecdsaSign_s (F : PrimeOrderGroupFamily) (d : F.Desc)
    (xCoord : F.Carrier d → ZMod (F.order d)) (sk k msgHash : ZMod (F.order d)) :
    (ecdsaSign F d xCoord sk k msgHash).s =
      k⁻¹ * (msgHash + sk * xCoord (k • F.generator d)) := by
  rfl

/-- ECDSA verification point $u_1 \cdot G + u_2 \cdot Q_A$ where $u_1 = H(m) S^{-1}$ and
$u_2 = R S^{-1}$ (`main.tex:162`). -/
def ecdsaVerifyPoint (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk : F.Carrier d) (msgHash : ZMod (F.order d))
    (sig : EcdsaSignature (F.order d)) : F.Carrier d :=
  (msgHash * sig.s⁻¹) • F.generator d + (sig.r * sig.s⁻¹) • pk

/-- ECDSA verification predicate (`main.tex:162`): `r ≠ 0`, `s ≠ 0`, and the `x`-coordinate of the
reconstructed verification point equals `r`. -/
def EcdsaVerify (F : PrimeOrderGroupFamily) (d : F.Desc)
    (xCoord : F.Carrier d → ZMod (F.order d)) (pk : F.Carrier d)
    (msgHash : ZMod (F.order d)) (sig : EcdsaSignature (F.order d)) : Prop :=
  sig.r ≠ 0 ∧ sig.s ≠ 0 ∧ xCoord (ecdsaVerifyPoint F d pk msgHash sig) = sig.r

/-- Ethereum public-key recovery map (`main.tex:186`): reconstructs the signer's public key
$Q_A = R^{-1}(S \cdot K - H(m) \cdot G)$ from the ephemeral point $K$ and signature `(R, S)`. -/
def ecdsaRecoverPubKey (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (msgHash : ZMod (F.order d))
    (sig : EcdsaSignature (F.order d)) : F.Carrier d :=
  sig.r⁻¹ • (sig.s • K - msgHash • F.generator d)

/-- The ECDSA verification point of an honest signature equals the ephemeral public key `k • G`
(`main.tex:162`). -/
theorem ecdsaVerifyPoint_ecdsaSign {F : PrimeOrderGroupFamily} {d : F.Desc}
    (xCoord : F.Carrier d → ZMod (F.order d)) {sk k msgHash : ZMod (F.order d)}
    (hk : k ≠ 0) (hs : (ecdsaSign F d xCoord sk k msgHash).s ≠ 0) :
    ecdsaVerifyPoint F d (sk • F.generator d) msgHash
      (ecdsaSign F d xCoord sk k msgHash) = k • F.generator d := by
  set sig := ecdsaSign F d xCoord sk k msgHash
  have hscalar : msgHash * sig.s⁻¹ + sig.r * sig.s⁻¹ * sk = k := by
    have hks : k * sig.s = msgHash + sk * sig.r := by
      simp only [sig, ecdsaSign_s, ecdsaSign_r]
      rw [mul_inv_cancel_left₀ hk]
    have hmul : (msgHash + sk * sig.r) * sig.s⁻¹ = k := by
      rw [← hks, mul_inv_cancel_right₀ hs]
    linear_combination hmul
  unfold ecdsaVerifyPoint
  rw [smul_smul, ← add_smul, hscalar]

/-- **ECDSA verification correctness (`main.tex:162`)**: an honestly generated ECDSA signature with
nonzero nonce `k` and nonzero components `(r, s)` verifies against `sk • G`. -/
theorem ecdsaVerify_ecdsaSign {F : PrimeOrderGroupFamily} {d : F.Desc}
    (xCoord : F.Carrier d → ZMod (F.order d)) {sk k msgHash : ZMod (F.order d)}
    (hk : k ≠ 0) (hr : xCoord (k • F.generator d) ≠ 0)
    (hs : (ecdsaSign F d xCoord sk k msgHash).s ≠ 0) :
    EcdsaVerify F d xCoord (sk • F.generator d) msgHash
      (ecdsaSign F d xCoord sk k msgHash) :=
  ⟨hr, hs, by rw [ecdsaVerifyPoint_ecdsaSign xCoord hk hs]; rfl⟩

/-- **Ethereum public-key recovery (`main.tex:186`)**: given the ephemeral point `K = k • G` and a
valid ECDSA signature with `k ≠ 0` and `r ≠ 0`, `ecdsaRecoverPubKey` recovers the exact signing
public key `sk • G`. -/
theorem ethereum_publicKeyRecovery {F : PrimeOrderGroupFamily} {d : F.Desc}
    (xCoord : F.Carrier d → ZMod (F.order d)) {sk k msgHash : ZMod (F.order d)}
    (hk : k ≠ 0) (hr : xCoord (k • F.generator d) ≠ 0) :
    ecdsaRecoverPubKey F d (k • F.generator d) msgHash
      (ecdsaSign F d xCoord sk k msgHash) = sk • F.generator d := by
  unfold ecdsaRecoverPubKey
  simp only [ecdsaSign_r, ecdsaSign_s, smul_smul, ← sub_smul]
  congr 1
  have h1 : k⁻¹ * (msgHash + sk * xCoord (k • F.generator d)) * k =
      msgHash + sk * xCoord (k • F.generator d) := by
    rw [mul_comm (k⁻¹), mul_assoc, inv_mul_cancel₀ hk, mul_one]
  rw [h1, add_sub_cancel_left, mul_comm sk, inv_mul_cancel_left₀ hr]

/-- **Uniqueness of Ethereum public-key recovery (`main.tex:186`)**: if `r ≠ 0`, `s ≠ 0`, and
`ecdsaVerifyPoint F d pk msgHash sig = K`, then `pk` is uniquely determined as
`ecdsaRecoverPubKey F d K msgHash sig`. -/
theorem ethereum_publicKeyRecovery_unique {F : PrimeOrderGroupFamily} {d : F.Desc}
    {pk K : F.Carrier d} {msgHash : ZMod (F.order d)} {sig : EcdsaSignature (F.order d)}
    (hr : sig.r ≠ 0) (hs : sig.s ≠ 0)
    (hpt : ecdsaVerifyPoint F d pk msgHash sig = K) :
    pk = ecdsaRecoverPubKey F d K msgHash sig := by
  unfold ecdsaRecoverPubKey
  rw [← hpt, ecdsaVerifyPoint, smul_add, smul_smul, smul_smul]
  have h1 : sig.s * (msgHash * sig.s⁻¹) = msgHash := by
    rw [mul_comm msgHash, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have h2 : sig.s * (sig.r * sig.s⁻¹) = sig.r := by
    rw [mul_comm sig.r, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [h1, h2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- **Quantum discrete-logarithm universal forgery on ECDSA (`main.tex:168–174, 206`)**: given a
discrete-logarithm oracle and any public key `pk` (e.g., revealed in a pending Bitcoin/Litecoin
transaction or early P2PK output), an attacker recovers the private key `oracle pk` and forges a
valid ECDSA signature on any target message digest `msgHash'`. -/
theorem ecdsa_dlog_universal_forgery {F : PrimeOrderGroupFamily} {d : F.Desc}
    (xCoord : F.Carrier d → ZMod (F.order d))
    {oracle : F.Carrier d → ZMod (F.order d)} (hO : IsDLogOracle F d oracle)
    (pk : F.Carrier d) (msgHash' k' : ZMod (F.order d))
    (hk' : k' ≠ 0) (hr' : xCoord (k' • F.generator d) ≠ 0)
    (hs' : (ecdsaSign F d xCoord (oracle pk) k' msgHash').s ≠ 0) :
    EcdsaVerify F d xCoord pk msgHash'
      (ecdsaSign F d xCoord (oracle pk) k' msgHash') := by
  have hpk : oracle pk • F.generator d = pk := hO pk
  simpa only [hpk] using ecdsaVerify_ecdsaSign xCoord (sk := oracle pk) hk' hr' hs'

/-- **Ethereum account takeover from a single outgoing transaction (`main.tex:186, 190, 304`)**:
given only a single signed outgoing transaction `(K, msgHash, sig)` verifying under an account's
(unrevealed) public key `pk` with verification point `K`, composing Ethereum public-key recovery
with a quantum discrete-logarithm oracle recovers the account's exact private key and forges valid
ECDSA signatures on any subsequent transaction `msgHash'`. -/
theorem ethereum_account_takeover_from_single_tx {F : PrimeOrderGroupFamily} {d : F.Desc}
    (xCoord : F.Carrier d → ZMod (F.order d))
    {oracle : F.Carrier d → ZMod (F.order d)} (hO : IsDLogOracle F d oracle)
    {pk K : F.Carrier d} {msgHash : ZMod (F.order d)} {sig : EcdsaSignature (F.order d)}
    (hver : EcdsaVerify F d xCoord pk msgHash sig)
    (hpt : ecdsaVerifyPoint F d pk msgHash sig = K)
    (msgHash' k' : ZMod (F.order d))
    (hk' : k' ≠ 0) (hr' : xCoord (k' • F.generator d) ≠ 0)
    (hs' : (ecdsaSign F d xCoord
        (oracle (ecdsaRecoverPubKey F d K msgHash sig)) k' msgHash').s ≠ 0) :
    let recoveredSk := oracle (ecdsaRecoverPubKey F d K msgHash sig)
    recoveredSk • F.generator d = pk ∧
      EcdsaVerify F d xCoord pk msgHash' (ecdsaSign F d xCoord recoveredSk k' msgHash') := by
  have hrec : ecdsaRecoverPubKey F d K msgHash sig = pk :=
    (ethereum_publicKeyRecovery_unique hver.1 hver.2.1 hpt).symm
  dsimp only
  rw [hrec]
  exact ⟨hO pk, ecdsa_dlog_universal_forgery xCoord hO pk msgHash' k' hk' hr'
    (by simpa only [hrec] using hs')⟩

/-- Classical ECDSA ephemeral-nonce reuse vulnerability: signing two distinct message digests
`m₁ ≠ m₂` with the same nonce `k ≠ 0` and nonzero `r` directly reveals both `k` and `sk`. -/
theorem ecdsa_nonce_reuse_key_recovery {F : PrimeOrderGroupFamily} {d : F.Desc}
    (xCoord : F.Carrier d → ZMod (F.order d)) {sk k m₁ m₂ : ZMod (F.order d)}
    (hk : k ≠ 0) (hr : xCoord (k • F.generator d) ≠ 0) (hm : m₁ ≠ m₂) :
    let sig₁ := ecdsaSign F d xCoord sk k m₁
    let sig₂ := ecdsaSign F d xCoord sk k m₂
    sig₁.s ≠ sig₂.s ∧
      (m₁ - m₂) * (sig₁.s - sig₂.s)⁻¹ = k ∧
      (sig₁.s * ((m₁ - m₂) * (sig₁.s - sig₂.s)⁻¹) - m₁) * sig₁.r⁻¹ = sk := by
  simp only [ecdsaSign_r, ecdsaSign_s]
  set r := xCoord (k • F.generator d)
  set s₁ := k⁻¹ * (m₁ + sk * r)
  set s₂ := k⁻¹ * (m₂ + sk * r)
  have hdiff : s₁ - s₂ = k⁻¹ * (m₁ - m₂) := by
    simp only [s₁, s₂]; ring
  have hsne : s₁ ≠ s₂ := by
    intro heq
    have h0 : k⁻¹ * (m₁ - m₂) = 0 := by rw [← hdiff, heq, sub_self]
    rcases mul_eq_zero.mp h0 with hk0 | hm0
    · exact hk (inv_eq_zero.mp hk0)
    · exact hm (sub_eq_zero.mp hm0)
  have hk_rec : (m₁ - m₂) * (s₁ - s₂)⁻¹ = k := by
    rw [hdiff, mul_inv, inv_inv, mul_comm k, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hm), one_mul]
  refine ⟨hsne, hk_rec, ?_⟩
  rw [hk_rec]
  have hsk : s₁ * k = m₁ + sk * r := by
    simp only [s₁]
    rw [mul_comm (k⁻¹), mul_assoc, inv_mul_cancel₀ hk, mul_one]
  rw [hsk, add_sub_cancel_left, mul_inv_cancel_right₀ hr]

/-! ### EdDSA (ZCash and Monero) and `main.tex:220` Formula Analysis -/

/-- An EdDSA signature pair `(R, s)` over a prime-order group `F.Carrier d`
(`main.tex:220, 247–255`). -/
@[ext]
structure EddsaSignature (F : PrimeOrderGroupFamily) (d : F.Desc) where
  /-- Commitment point `R = r • B`. -/
  R : F.Carrier d
  /-- Scalar response `S = (r + H(R, A, M) · a) mod L`. -/
  s : ZMod (F.order d)

/-- Standard EdDSA signing algorithm as stated for ZCash (`main.tex:247–255`):
$A = aB$, $r = H_1(a, M)$, $R = rB$, $S = (r + H_2(R, A, M) \cdot a) \bmod \mathcal{L}$. -/
def eddsaSign {Msg : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (H₁ : ZMod (F.order d) → Msg → ZMod (F.order d))
    (H₂ : F.Carrier d → F.Carrier d → Msg → ZMod (F.order d))
    (sk : ZMod (F.order d)) (m : Msg) : EddsaSignature F d :=
  let A := sk • F.generator d
  let r := H₁ sk m
  let R := r • F.generator d
  ⟨R, r + H₂ R A m * sk⟩

/-- Standard EdDSA verification equation (`main.tex:247–255`):
$S \cdot B = R + H_2(R, A, M) \cdot A$. -/
def EddsaVerify {Msg : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (H₂ : F.Carrier d → F.Carrier d → Msg → ZMod (F.order d))
    (pk : F.Carrier d) (m : Msg) (sig : EddsaSignature F d) : Prop :=
  sig.s • F.generator d = sig.R + H₂ sig.R pk m • pk

/-- **EdDSA verification correctness (`main.tex:247–255`)**: every signature produced by
`eddsaSign` verifies under the public key `sk • B`. -/
theorem eddsaVerify_eddsaSign {Msg : Type*} {F : PrimeOrderGroupFamily} {d : F.Desc}
    (H₁ : ZMod (F.order d) → Msg → ZMod (F.order d))
    (H₂ : F.Carrier d → F.Carrier d → Msg → ZMod (F.order d))
    (sk : ZMod (F.order d)) (m : Msg) :
    EddsaVerify F d H₂ (sk • F.generator d) m (eddsaSign F d H₁ H₂ sk m) := by
  simp only [EddsaVerify, eddsaSign, add_smul, mul_smul]

/-- **Quantum discrete-logarithm universal forgery on EdDSA (`main.tex:230, 287`)**: given a
discrete-logarithm oracle and any public key `pk`, an attacker recovers the private key
`oracle pk` and forges a valid EdDSA signature on any message `m'`. -/
theorem eddsa_dlog_universal_forgery {Msg : Type*} {F : PrimeOrderGroupFamily} {d : F.Desc}
    (H₁ : ZMod (F.order d) → Msg → ZMod (F.order d))
    (H₂ : F.Carrier d → F.Carrier d → Msg → ZMod (F.order d))
    {oracle : F.Carrier d → ZMod (F.order d)} (hO : IsDLogOracle F d oracle)
    (pk : F.Carrier d) (m' : Msg) :
    EddsaVerify F d H₂ pk m' (eddsaSign F d H₁ H₂ (oracle pk) m') := by
  have hpk : oracle pk • F.generator d = pk := hO pk
  simpa only [hpk] using eddsaVerify_eddsaSign H₁ H₂ (oracle pk) m'

/-- The literal scalar component $s = (r + c) \cdot k$ written in the Monero subsection
(`main.tex:220`), where parentheses wrap `r + H(R, K, m)` instead of `H(R, K, m) · k` (contrast
ZCash at `main.tex:255`). -/
def moneroLiteralEddsaS {q : ℕ} (r c sk : ZMod q) : ZMod q :=
  (r + c) * sk

/-- **Formalization note on Monero's literal EdDSA equation (`main.tex:220`)**: under
$R = r \cdot G$ and $K = k \cdot G$, the literal formula $s = (r + c) \cdot k$ satisfies the
standard EdDSA verification equation $s \cdot G = R + c \cdot K$ if and only if $r = 0$ or
$k = 1 \pmod q$. -/
theorem monero_eddsa_literal_verify_iff {F : PrimeOrderGroupFamily} {d : F.Desc}
    (r c sk : ZMod (F.order d)) :
    moneroLiteralEddsaS r c sk • F.generator d =
        r • F.generator d + c • (sk • F.generator d) ↔
      r = 0 ∨ sk = 1 := by
  rw [smul_smul, ← add_smul, (F.smul_generator_injective d).eq_iff]
  unfold moneroLiteralEddsaS
  constructor
  · intro h
    have hfac : r * (sk - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hr | hsk
    · exact Or.inl hr
    · exact Or.inr (sub_eq_zero.mp hsk)
  · rintro (rfl | rfl) <;> ring

/-- Whenever $r \neq 0$ and $k \neq 1 \pmod q$, the literal parenthesization in `main.tex:220`
fails standard EdDSA verification. -/
theorem monero_eddsa_literal_formula_fails_verify {F : PrimeOrderGroupFamily} {d : F.Desc}
    {r c sk : ZMod (F.order d)} (hr : r ≠ 0) (hsk : sk ≠ 1) :
    moneroLiteralEddsaS r c sk • F.generator d ≠
      r • F.generator d + c • (sk • F.generator d) := by
  intro h
  rcases (monero_eddsa_literal_verify_iff r c sk).mp h with rfl | rfl
  · exact hr rfl
  · exact hsk rfl

/-! ### RSA Factoring Key-Recovery Attack (`main.tex:61, 84–86`) -/

/-- Private decryption exponent computed from prime factors `(p, q)` and public exponent `e`:
the canonical representative in `[0, (p - 1)(q - 1))` of `e⁻¹ mod (p - 1)(q - 1)`. -/
def rsaRecoverPrivateExp (p q e : ℕ) : ℕ :=
  ZMod.val ((e : ZMod ((p - 1) * (q - 1)))⁻¹)

/-- Any nontrivial factorization `p * q = desc.modulus` with `p` prime yields the exact Euler
totient `(p - 1) * (q - 1) = desc.totient`. -/
theorem rsa_totient_eq_of_prime_mul {desc : RSADesc} {p q : ℕ}
    (hp : p.Prime) (hmul : p * q = desc.modulus) :
    (p - 1) * (q - 1) = desc.totient := by
  have hdvd : p ∣ desc.p * desc.q := ⟨q, hmul.symm⟩
  rcases hp.dvd_mul.mp hdvd with hpp | hpq
  · have hpeq : p = desc.p := (desc.hp.eq_one_or_self_of_dvd p hpp).resolve_left hp.ne_one
    have hqeq : q = desc.q :=
      Nat.eq_of_mul_eq_mul_left desc.hp.pos (by simpa only [hpeq, RSADesc.modulus] using hmul)
    rw [hpeq, hqeq]
  · have hpeq : p = desc.q := (desc.hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    have hqeq : q = desc.p := Nat.eq_of_mul_eq_mul_left desc.hq.pos
      (by simpa only [hpeq, RSADesc.modulus, mul_comm desc.p desc.q] using hmul)
    rw [hpeq, hqeq, RSADesc.totient, mul_comm]

/-- **Shor factoring breaks RSA completely (`main.tex:61, 84–86`)**: given any prime factor `p`
with `p * q = desc.publicKey.N` of the RSA modulus, computing `d' = rsaRecoverPrivateExp p q e`
yields a valid decryption exponent inverting `rsaEval desc.publicKey.N desc.publicKey.e` on every
residue `x < desc.publicKey.N`. -/
theorem rsa_factoring_key_recovery (desc : RSADesc) {p q : ℕ}
    (hp : p.Prime) (hmul : p * q = desc.publicKey.N) :
    ∀ x : ℕ, x < desc.publicKey.N →
      rsaInvert desc.publicKey.N (rsaRecoverPrivateExp p q desc.publicKey.e)
        (rsaEval desc.publicKey.N desc.publicKey.e x) = x := by
  have htot : (p - 1) * (q - 1) = desc.totient := rsa_totient_eq_of_prime_mul hp hmul
  have htot_pos : 0 < (p - 1) * (q - 1) := by
    rw [htot]; exact lt_trans Nat.zero_lt_one desc.totient_gt_one
  have : NeZero ((p - 1) * (q - 1)) := ⟨htot_pos.ne'⟩
  have hcop : Nat.Coprime desc.e ((p - 1) * (q - 1)) := htot ▸ desc.he
  have hed' : desc.e * rsaRecoverPrivateExp p q desc.e ≡ 1 [MOD desc.totient] := by
    rw [← htot, ← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul, Nat.cast_one, rsaRecoverPrivateExp, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit (desc.e : ZMod ((p - 1) * (q - 1)))
      ((ZMod.isUnit_iff_coprime desc.e ((p - 1) * (q - 1))).mpr hcop)
  let desc' : RSADesc := {
    p := desc.p
    q := desc.q
    e := desc.e
    d := rsaRecoverPrivateExp p q desc.e
    hp := desc.hp
    hq := desc.hq
    hpq := desc.hpq
    he := desc.he
    hed := hed'
  }
  intro x hx
  exact rsaInvert_rsaEval desc' hx

end Papers.arxiv_2105_01815
