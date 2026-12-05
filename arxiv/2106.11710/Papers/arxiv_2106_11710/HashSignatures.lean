module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Hattenbach, "Quantum-resistant
   digital signatures schemes for low-power IoT", arXiv:2106.11710,
   https://arxiv.org/abs/2106.11710. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.MerkleSignature
public import CslibFrontier.Crypto.Computational.MerkleSignature.Security
public import CslibFrontier.Crypto.Computational.MerkleTree
public import CslibFrontier.Crypto.Computational.OneTimeSignature.ContainmentFree
public import CslibFrontier.Crypto.Computational.OneTimeSignature.DominationFree
public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.PublicKeyFromSignature
public import CslibFrontier.Crypto.Primitives.SLHDSA.XMSS.PublicKeyFromSignature

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hash-Based Digital Signatures: Lamport, Winternitz, Merkle, and XMSS (§2.1, §3.5.1)

Formalizes the hash-based signature schemes, constructions, and numbered Algorithms 1–3 from
Sections 2.1 (`main.tex:77-93`) and 3.5.1 (`main.tex:230-307`) of Hannes Hattenbach,
*Quantum-resistant digital signatures schemes for low-power IoT* (`arXiv:2106.11710`):

- **Signature scheme interfaces** (`main.tex:92`): recalls `Cslib.Crypto.SignatureScheme`
  (`{GEN, SIGN, VER}`) and `Cslib.Crypto.Signature.IndexedScheme` (multi-time stateful/indexed
  schemes).
- **Lamport One-Time Signature (OTS)** (`main.tex:232-242, 249`): recalls the computational
  construction and one-time EUF-CMA proof from
  `CslibFrontier.Crypto.Computational.OneWayToSignature`, and formalizes the combinatorial `n`-bit
  digest construction (`LamportSecretKey`, `LamportPublicKey`, completeness, exact key/signature
  size, and why signing two distinct digests reveals a complementary secret pair enabling forgery).
- **Zero-only checksum OTS and Winternitz OTS (WOTS)** (`main.tex:243-247`): recalls
  containment-free checksum encoding (`Cslib.Crypto.OneTimeSignature.optSet_containmentFree`),
  domination-free Winternitz base-`(d+1)` digit encoding
  (`Cslib.Crypto.OneTimeSignature.winternitzDigits_dominationFree`), and SLH-DSA WOTS public-key
  recovery (`Cslib.Crypto.SLHDSA.WOTS.wotsPkFromSig`), alongside a combinatorial WOTS hash-chain
  scheme proving completeness, public-key recovery, and immunity to forward-hash chain forging.
- **Merkle Signature Scheme (Algorithms 1–3, `main.tex:254-288`) & XMSS (`main.tex:295-306`)**:
  recalls `Cslib.Crypto.MerkleSignature.{keyGen,sign,verify,verify_sign}`, path length
  `merklePath_length_eq_clog`, indexed/counter EUF-CMA security (`indexedEUFCMA_merkle`,
  `exists_counterEUFCMA`), and SLH-DSA XMSS (`xmssPkFromSig`), and formalizes exact binary Merkle
  trees of depth `m` (`2 ^ m` leaves, path length `m`, total node count
  `2 ^ (m + 1) - 1 < 2 * 2 ^ m` justifying the factor-2 storage overhead at `main.tex:293`,
  deterministic PRG leaf generation at `main.tex:296-298`, and subtree-root caching halving leaf
  recomputation at `main.tex:300`).
- **Formalization note on Algorithm 3 Step 2 (`main.tex:282`)**: proves
  `literal_merkleVer_step2_fails_for_lamport`, showing that hashing a Lamport OTS signature `Sᵢ`
  directly cannot yield a message-independent leaf public key `k_pub^i`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_11710

/-! ### §2.1 Signature Scheme Interfaces (`main.tex:92`) -/

/-- A digital signature scheme `{GEN, SIGN, VER}` (`main.tex:92`), recalled from
`Cslib.Crypto.SignatureScheme`. -/
public abbrev DigitalSignatureScheme := Cslib.Crypto.SignatureScheme

/-- A bounded multi-time (stateful/indexed) signature scheme (`main.tex:252, 305-306`),
recalled from `Cslib.Crypto.Signature.IndexedScheme`. -/
public abbrev MultiTimeSignatureScheme := Cslib.Crypto.Signature.IndexedScheme

/-! ### §3.5.1 Lamport One-Time Signature Scheme (`main.tex:232-242, 249`) -/

/-- Computational Lamport OTS key generation (`main.tex:233-239`), recalled from `CslibFrontier`. -/
public noncomputable abbrev lamportCompKeyGen := Cslib.Crypto.lamportKeyGen

/-- Computational Lamport OTS signing (`main.tex:241`), recalled from `CslibFrontier`. -/
public abbrev lamportCompSign := Cslib.Crypto.lamportSign

/-- Computational Lamport OTS verification (`main.tex:241`), recalled from `CslibFrontier`. -/
public abbrev lamportCompVerify := Cslib.Crypto.lamportVerify

/-- Computational Lamport OTS as a `SignatureScheme` (`main.tex:232-242`). -/
public noncomputable abbrev lamportCompScheme := Cslib.Crypto.lamportScheme

/-- **Completeness of computational Lamport OTS** (`main.tex:241`), recalled from
`Cslib.Crypto.lamportVerify_lamportSign`. -/
public theorem lamportComp_verify_sign (f : List Bool → List Bool) (n : ℕ)
    (keys : List Bool × List Bool)
    (hkeys : keys ∈ (Cslib.ProbComp.eval (lamportCompKeyGen f n)).support)
    (msg : List Bool) (hmsg : msg.length = n) (sig : List Bool)
    (hsig : sig ∈ (Cslib.ProbComp.eval (lamportCompSign keys.2 msg)).support) :
    lamportCompVerify f keys.1 msg sig = true :=
  Cslib.Crypto.lamportVerify_lamportSign f n keys hkeys msg hmsg sig hsig

/-- **One-time EUF-CMA security of Lamport OTS from any one-way function** (`main.tex:231-236`),
recalled from `Cslib.Crypto.OneWayOn.oneTimeEUFCMA_lamport`. -/
public theorem lamportComp_oneTimeEUFCMA {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (hf : Cslib.Crypto.OneWayOn f valid)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true) :
    (lamportCompScheme f hf.polyTime).OneTimeEUFCMA :=
  hf.oneTimeEUFCMA_lamport hvalid

/-- **Existence of one-time signatures from any one-way function** (`main.tex:231-232`),
recalled from `Cslib.Crypto.OneWay.exists_oneTimeSignature`. -/
public theorem exists_oneTimeSignature_of_oneWay {f : List Bool → List Bool}
    (hf : Cslib.Crypto.OneWay f) :
    ∃ S : DigitalSignatureScheme, S.OneTimeEUFCMA :=
  hf.exists_oneTimeSignature

/-- Secret key of the combinatorial Lamport OTS for an `n`-bit message digest (`main.tex:233-234`):
two secrets `(S_{k,0}, S_{k,1})` for each bit position `k : Fin n` (`2n` secret values total; see
`README.md` `## Formalization Notes` regarding the source indexing `0..n` vs. `Fin n`). -/
@[ext]
public structure LamportSecretKey (α : Type*) (n : ℕ) where
  /-- Secret preimage `S_{k,0}` associated with bit value `false` (`0`) at position `k`. -/
  zeroKey : Fin n → α
  /-- Secret preimage `S_{k,1}` associated with bit value `true` (`1`) at position `k`. -/
  oneKey : Fin n → α

/-- Public key of the combinatorial Lamport OTS for an `n`-bit message digest (`main.tex:237-239`):
the hashed pairs `(h(S_{k,0}), h(S_{k,1}))` for each bit position `k : Fin n`. -/
@[ext]
public structure LamportPublicKey (β : Type*) (n : ℕ) where
  /-- Public hash `h(S_{k,0})` for bit `false` (`0`) at position `k`. -/
  zeroHash : Fin n → β
  /-- Public hash `h(S_{k,1})` for bit `true` (`1`) at position `k`. -/
  oneHash : Fin n → β

/-- Generate the Lamport public key by applying a one-way function `h` to every secret
(`main.tex:237-239`). -/
public def lamportGenPublic {α β : Type*} {n : ℕ} (h : α → β)
    (sk : LamportSecretKey α n) : LamportPublicKey β n where
  zeroHash k := h (sk.zeroKey k)
  oneHash k := h (sk.oneKey k)

/-- Sign an `n`-bit digest `d : Fin n → Bool` by publishing `S_{k, d k}` at each position `k`
(`main.tex:241`). -/
public def lamportSignDigest {α : Type*} {n : ℕ} (sk : LamportSecretKey α n)
    (d : Fin n → Bool) : Fin n → α :=
  fun k ↦ bif d k then sk.oneKey k else sk.zeroKey k

/-- Verify a Lamport signature `sig : Fin n → α` against public key `pk` and digest `d` by checking
`h (sig k) = pk_{k, d k}` for every bit position `k` (`main.tex:241`). -/
public def lamportVerifyDigest {α β : Type*} {n : ℕ} (h : α → β)
    (pk : LamportPublicKey β n) (d : Fin n → Bool) (sig : Fin n → α) : Prop :=
  ∀ k : Fin n, h (sig k) = bif d k then pk.oneHash k else pk.zeroHash k

/-- **Completeness of combinatorial Lamport OTS** (`main.tex:241`): every signature generated by
`lamportSignDigest` passes `lamportVerifyDigest` under `lamportGenPublic h sk`. -/
public theorem lamportVerifyDigest_sign {α β : Type*} {n : ℕ} (h : α → β)
    (sk : LamportSecretKey α n) (d : Fin n → Bool) :
    lamportVerifyDigest h (lamportGenPublic h sk) d (lamportSignDigest sk d) := by
  intro k
  cases hd : d k <;> simp [lamportGenPublic, lamportSignDigest, hd]

/-- **One-time limitation of Lamport OTS** (`main.tex:249`): signing two distinct digests
`d₁ ≠ d₂` reveals both secrets `S_{k,0}` and `S_{k,1}` at some bit position `k`, and allows any
observer with those two signatures to forge a valid signature on every digest `d₃` agreeing
pointwise with either `d₁` or `d₂`. -/
public theorem lamport_two_signatures_forge {α β : Type*} {n : ℕ} (h : α → β)
    (sk : LamportSecretKey α n) {d₁ d₂ : Fin n → Bool} (hne : d₁ ≠ d₂) :
    (∃ k : Fin n, d₁ k ≠ d₂ k ∧
      (lamportSignDigest sk d₁ k = sk.zeroKey k ∧ lamportSignDigest sk d₂ k = sk.oneKey k ∨
       lamportSignDigest sk d₁ k = sk.oneKey k ∧ lamportSignDigest sk d₂ k = sk.zeroKey k)) ∧
    ∀ d₃ : Fin n → Bool, (∀ k, d₃ k = d₁ k ∨ d₃ k = d₂ k) →
      ∃ sig₃ : Fin n → α,
        (∀ k, sig₃ k = lamportSignDigest sk d₁ k ∨ sig₃ k = lamportSignDigest sk d₂ k) ∧
        lamportVerifyDigest h (lamportGenPublic h sk) d₃ sig₃ := by
  constructor
  · by_contra hno
    apply hne
    funext k
    by_contra hdk
    cases hd1 : d₁ k <;> cases hd2 : d₂ k
    · exact hdk (hd1.trans hd2.symm)
    · exact hno ⟨k, hdk, Or.inl ⟨by simp [lamportSignDigest, hd1],
        by simp [lamportSignDigest, hd2]⟩⟩
    · exact hno ⟨k, hdk, Or.inr ⟨by simp [lamportSignDigest, hd1],
        by simp [lamportSignDigest, hd2]⟩⟩
    · exact hdk (hd1.trans hd2.symm)
  · intro d₃ hagree
    let sig₃ : Fin n → α := fun k ↦
      if d₃ k = d₁ k then lamportSignDigest sk d₁ k else lamportSignDigest sk d₂ k
    refine ⟨sig₃, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : d₃ k = d₁ k
      · exact Or.inl (by simp [sig₃, hk])
      · exact Or.inr (by simp [sig₃, hk])
    · by_cases hk : d₃ k = d₁ k
      · simp only [sig₃, hk, ↓reduceIte]
        exact lamportVerifyDigest_sign h sk d₁ k
      · have hk2 : d₃ k = d₂ k := (hagree k).resolve_left hk
        simp only [sig₃, hk, ↓reduceIte]
        rw [hk2]
        exact lamportVerifyDigest_sign h sk d₂ k

/-! ### §3.5.1 Zero-Only Checksum OTS & Winternitz OTS (`main.tex:243-247`) -/

/-- Checksum-augmented subset encoding (`main.tex:243`), recalled from
`Cslib.Crypto.OneTimeSignature.optSet`: halves key and average signature size while preventing
bit-flip forgeries via a zero-count checksum. -/
public abbrev zeroChecksumEncoding (v w : ℕ) :=
  Cslib.Crypto.OneTimeSignature.optSet v w

/-- **Anti-forgery (containment-freeness) of the zero-count checksum encoding** (`main.tex:243`):
if `v < 2 ^ w`, no distinct `v`-bit message has its checksum-augmented signing set contained in
another's, so flipping bits without inverting hashes cannot forge a signature. -/
public theorem zeroChecksumEncoding_containmentFree {v w : ℕ} (hv : v < 2 ^ w) :
    Cslib.Crypto.OneTimeSignature.ContainmentFree (zeroChecksumEncoding v w) :=
  Cslib.Crypto.OneTimeSignature.optSet_containmentFree hv

/-- Winternitz base-`(d + 1)` message-plus-checksum digit encoding (`main.tex:246`), recalled
from `Cslib.Crypto.OneTimeSignature.winternitzDigits`. -/
public abbrev winternitzDigits := Cslib.Crypto.OneTimeSignature.winternitzDigits

/-- **Domination-freeness of Winternitz digit+checksum encoding** (`main.tex:246`):
for an injective digest map `f : M → ℕ` bounded by `(d + 1) ^ n₀` and checksum width `n₁`
satisfying `d * n₀ < (d + 1) ^ n₁`, no distinct message dominates another coordinatewise. -/
public theorem winternitzDigits_dominationFree {M : Type*} {d n₀ n₁ : ℕ} {f : M → ℕ}
    (hf_inj : Function.Injective f) (hf_bound : ∀ m, f m < (d + 1) ^ n₀)
    (hn₁ : d * n₀ < (d + 1) ^ n₁) :
    Cslib.Crypto.OneTimeSignature.DominationFree (fun m ↦ winternitzDigits d n₀ n₁ (f m)) :=
  Cslib.Crypto.OneTimeSignature.winternitzDigits_dominationFree hf_inj hf_bound hn₁

/-- Iterated hash chain `h^[k] x` used in Winternitz OTS (`main.tex:246`). -/
public def wotsChain {α : Type*} (h : α → α) (k : ℕ) (x : α) : α :=
  h^[k] x

/-- Winternitz OTS public key obtained by hashing each of the `L` secret chain starts `d` times
(`main.tex:246`). -/
public def wotsPublicKey {α : Type*} {L : ℕ} (h : α → α) (d : ℕ) (sk : Fin L → α) : Fin L → α :=
  fun i ↦ wotsChain h d (sk i)

/-- Winternitz OTS signing: hash secret `sk i` according to digit `digits i : Fin (d + 1)`
(`main.tex:246`). -/
public def wotsSign {α : Type*} {L d : ℕ} (h : α → α) (sk : Fin L → α)
    (digits : Fin L → Fin (d + 1)) : Fin L → α :=
  fun i ↦ wotsChain h (digits i).val (sk i)

/-- Recover the Winternitz OTS public key from a signature `sig` and message digits `digits` by
completing the remaining `d - (digits i).val` hash iterations at each chain (`main.tex:246`). -/
public def wotsRecoverPublicKey {α : Type*} {L d : ℕ} (h : α → α) (sig : Fin L → α)
    (digits : Fin L → Fin (d + 1)) : Fin L → α :=
  fun i ↦ wotsChain h (d - (digits i).val) (sig i)

/-- **Completeness and public-key recovery of Winternitz OTS** (`main.tex:246`): completing each
hash chain of an honest WOTS signature reconstructs `wotsPublicKey h d sk` identically. -/
public theorem wotsRecoverPublicKey_sign {α : Type*} {L d : ℕ} (h : α → α)
    (sk : Fin L → α) (digits : Fin L → Fin (d + 1)) :
    wotsRecoverPublicKey h (wotsSign h sk digits) digits = wotsPublicKey h d sk := by
  funext i
  simp only [wotsRecoverPublicKey, wotsSign, wotsPublicKey, wotsChain]
  rw [← Function.iterate_add_apply]
  have hle : (digits i).val ≤ d := Nat.lt_succ_iff.mp (digits i).isLt
  rw [Nat.sub_add_cancel hle]

/-- **Immunity of domination-free WOTS to forward-hash chain forgery** (`main.tex:243, 246`):
under any domination-free digit map `P` (such as `winternitzDigits`), for any two distinct
messages `m₁ ≠ m₂`, there exists a chain position `i` where `P m₂ i < P m₁ i`, so an adversary
cannot obtain the chain depth for `m₂` from the signature on `m₁` by forward hash evaluations
alone. -/
public theorem wots_no_forward_forgery_of_dominationFree {M : Type*} {L d : ℕ}
    {P : M → Fin L → Fin (d + 1)} (hP : Cslib.Crypto.OneTimeSignature.DominationFree P)
    {m₁ m₂ : M} (hne : m₁ ≠ m₂) :
    ∃ i : Fin L, (P m₂ i).val < (P m₁ i).val ∧
      ∀ δ : ℕ, (P m₁ i).val + δ ≠ (P m₂ i).val := by
  have hnotle : ¬ P m₁ ≤ P m₂ := hP hne
  have hex : ∃ i : Fin L, ¬ (P m₁ i ≤ P m₂ i) := by
    by_contra hall
    push Not at hall
    exact hnotle hall
  obtain ⟨i, hi⟩ := hex
  have hlt : (P m₂ i).val < (P m₁ i).val := Nat.lt_of_not_ge hi
  exact ⟨i, hlt, fun δ ↦ by omega⟩

/-- SLH-DSA WOTS+ public-key recovery from signature and message digest (`main.tex:246, 303`),
recalled from `Cslib.Crypto.SLHDSA.WOTS.wotsPkFromSig`. -/
public abbrev slhdsaWotsPkFromSig := Cslib.Crypto.SLHDSA.WOTS.wotsPkFromSig

/-! ### §3.5.1 Merkle Signature Scheme (Algorithms 1–3) & XMSS (`main.tex:254-306`) -/

/-- **Algorithm 1 (`Merkle gen v1`, `main.tex:258-267`)**: computational Merkle key generation
building a root public key over `2 ^ depth n` one-time keypairs, recalled from `CslibFrontier`. -/
public noncomputable abbrev merkleCompKeyGen := Cslib.Crypto.MerkleSignature.keyGen

/-- **Algorithm 2 (`Merkle sig v1`, `main.tex:269-276`)**: computational Merkle signing
outputting the OTS signature together with the leaf verification key and `depth n` sibling hashes,
recalled from `CslibFrontier`. -/
public abbrev merkleCompSign := Cslib.Crypto.MerkleSignature.sign

/-- **Repaired Algorithm 3 (`Merkle ver v1`, `main.tex:278-287`)**: computational Merkle
verification checking both the OTS signature against the leaf verification key and the
authentication path against the root hash, recalled from `CslibFrontier`. -/
public abbrev merkleCompVerify := Cslib.Crypto.MerkleSignature.verify

/-- **Completeness of the computational Merkle Signature Scheme** (Algorithms 1–3,
`main.tex:258-287`), recalled from `Cslib.Crypto.MerkleSignature.verify_sign`. -/
public theorem merkleComp_verify_sign {S : DigitalSignatureScheme}
    {H : List Bool → List Bool → List Bool} {depth : ℕ → ℕ}
    (hlen : ∀ k m, (H k m).length = k.length) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (Cslib.ProbComp.eval (merkleCompKeyGen S H depth n)).support)
    {u : ℕ} (hu : u < 2 ^ depth n) (msg sig : List Bool)
    (hsig : sig ∈ (Cslib.ProbComp.eval (merkleCompSign S H keys.2 u msg)).support) :
    merkleCompVerify S H depth keys.1 u msg sig = true :=
  Cslib.Crypto.MerkleSignature.verify_sign hlen n keys hkeys hu msg sig hsig

/-- **Indexed multi-time EUF-CMA security of Merkle Signatures** (`main.tex:254-288, 306`):
if `S` is one-time EUF-CMA secure and `H` is collision resistant, the Merkle signature scheme of
capacity `2 ^ depth n` is indexed EUF-CMA secure (`CslibFrontier`). -/
public theorem merkleComp_indexedEUFCMA {S : DigitalSignatureScheme} (hS : S.OneTimeEUFCMA)
    {H : List Bool → List Bool → List Bool} (hcr : Cslib.Crypto.CollisionResistant H)
    (hH : Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List Bool ↦ H p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ k m, (H k m).length = k.length) {depth : ℕ → ℕ}
    (hcap : Turing.MultiTapeTM.ComputableInPolyTime (fun n ↦ 2 ^ depth n)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    (Cslib.Crypto.MerkleSignature.scheme S H depth hH hlen hcap).IndexedEUFCMA :=
  hS.indexedEUFCMA_merkle hcr hH hlen hcap

/-- **Stateful counter-indexed multi-time signature scheme from one-way functions and
collision-resistant hashing** (`main.tex:254-288, 305-306`), recalled from
`Cslib.Crypto.OneWay.exists_counterEUFCMA`. -/
public theorem exists_merkle_counterEUFCMA {f : List Bool → List Bool}
    (hf : Cslib.Crypto.OneWay f) {H : List Bool → List Bool → List Bool}
    (hH : Cslib.Crypto.HashFamily H) {depth : ℕ → ℕ}
    (hcap : Turing.MultiTapeTM.ComputableInPolyTime (fun n ↦ 2 ^ depth n)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    ∃ S : Cslib.Crypto.IndexedSignatureScheme,
      (∀ n, S.capacity n = 2 ^ depth n) ∧ S.CounterEUFCMA :=
  hf.exists_counterEUFCMA hH hcap

/-- **Authentication path length equals `⌈log₂ n⌉`** (`main.tex:255, 274, 285`), recalled from
`Cslib.Crypto.length_merklePath`. -/
public theorem merklePath_length_eq_clog (H : List Bool → List Bool → List Bool)
    (k : List Bool) (leaves : List (List Bool)) (i : ℕ) :
    (Cslib.Crypto.merklePath H k leaves i).length = Nat.clog 2 leaves.length :=
  Cslib.Crypto.length_merklePath (H := H) (k := k) leaves i

/-- XMSS root recovery from signature and WOTS+ chain recovery (`main.tex:303`), recalled from
`Cslib.Crypto.SLHDSA.XMSS.xmssPkFromSig`. -/
public abbrev xmssPkFromSig := Cslib.Crypto.SLHDSA.XMSS.xmssPkFromSig

/-! #### Explicit Binary Merkle Tree Combinatorics, Storage Factor, PRG & Caching -/

/-- Left half of `2 ^ (m + 1)` leaves (`i < 2 ^ m`). -/
public def merkleLeftLeaves {α : Type*} {m : ℕ} (leaves : Fin (2 ^ (m + 1)) → α) :
    Fin (2 ^ m) → α :=
  fun i ↦ leaves ⟨i.val, by
    have hi : i.val < 2 ^ m := i.isLt
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    omega⟩

/-- Right half of `2 ^ (m + 1)` leaves (`2 ^ m + i`). -/
public def merkleRightLeaves {α : Type*} {m : ℕ} (leaves : Fin (2 ^ (m + 1)) → α) :
    Fin (2 ^ m) → α :=
  fun i ↦ leaves ⟨2 ^ m + i.val, by
    have hi : i.val < 2 ^ m := i.isLt
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    omega⟩

private lemma right_index_lt {m : ℕ} (i : Fin (2 ^ (m + 1))) : i.val - 2 ^ m < 2 ^ m := by
  have hi : i.val < 2 ^ (m + 1) := i.isLt
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  omega

/-- Root hash of a complete binary Merkle tree of depth `m` over `2 ^ m` leaf hashes
(Algorithm 1 steps 3–4, `main.tex:263-264`). -/
public def merkleTreeRoot {α : Type*} (compress : α → α → α) :
    (m : ℕ) → (Fin (2 ^ m) → α) → α
  | 0, leaves => leaves ⟨0, by decide⟩
  | m + 1, leaves =>
    compress (merkleTreeRoot compress m (merkleLeftLeaves leaves))
      (merkleTreeRoot compress m (merkleRightLeaves leaves))

/-- Authentication path of exact length `m` for leaf `i : Fin (2 ^ m)`
(Algorithm 2 step 3, `main.tex:274`): entry `0` is the sibling at the bottom level and entry
`m - 1` is the sibling child of the root. -/
public def merkleAuthPath {α : Type*} (compress : α → α → α) :
    (m : ℕ) → (Fin (2 ^ m) → α) → Fin (2 ^ m) → Fin m → α
  | 0, _, _, j => j.elim0
  | m + 1, leaves, i, j =>
    if hlt : i.val < 2 ^ m then
      Fin.lastCases (merkleTreeRoot compress m (merkleRightLeaves leaves))
        (fun j' ↦ merkleAuthPath compress m (merkleLeftLeaves leaves) ⟨i.val, hlt⟩ j') j
    else
      Fin.lastCases (merkleTreeRoot compress m (merkleLeftLeaves leaves))
        (fun j' ↦ merkleAuthPath compress m (merkleRightLeaves leaves)
          ⟨i.val - 2 ^ m, right_index_lt i⟩ j') j

/-- Reconstruct the Merkle root hash from a leaf value `leaf`, its index `i : Fin (2 ^ m)`, and
its `m` sibling hashes `path : Fin m → α` (Algorithm 3 steps 3–5, `main.tex:283-285`). -/
public def merkleReconstructRoot {α : Type*} (compress : α → α → α) :
    (m : ℕ) → α → Fin (2 ^ m) → (Fin m → α) → α
  | 0, leaf, _, _ => leaf
  | m + 1, leaf, i, path =>
    if hlt : i.val < 2 ^ m then
      compress
        (merkleReconstructRoot compress m leaf ⟨i.val, hlt⟩ (fun j ↦ path j.castSucc))
        (path (Fin.last m))
    else
      compress
        (path (Fin.last m))
        (merkleReconstructRoot compress m leaf
          ⟨i.val - 2 ^ m, right_index_lt i⟩
          (fun j ↦ path j.castSucc))

/-- **Exact completeness of binary Merkle authentication paths** (Algorithms 1–3,
`main.tex:258-287`): for any compression function `compress`, depth `m`, leaves, and leaf index
`i : Fin (2 ^ m)`, reconstructing from `leaves i` and the `m` sibling hashes reproduces the root
hash identically. -/
public theorem merkleReconstructRoot_authPath {α : Type*} (compress : α → α → α) :
    ∀ (m : ℕ) (leaves : Fin (2 ^ m) → α) (i : Fin (2 ^ m)),
      merkleReconstructRoot compress m (leaves i) i (merkleAuthPath compress m leaves i) =
        merkleTreeRoot compress m leaves
  | 0, leaves, i => by
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    rfl
  | m + 1, leaves, i => by
    simp only [merkleReconstructRoot, merkleAuthPath, merkleTreeRoot]
    split_ifs with hlt
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      have hleaf : leaves i = merkleLeftLeaves leaves ⟨i.val, hlt⟩ := rfl
      rw [hleaf, merkleReconstructRoot_authPath compress m (merkleLeftLeaves leaves) ⟨i.val, hlt⟩]
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      have hi_eq : 2 ^ m + (i.val - 2 ^ m) = i.val := by omega
      have hleaf : leaves i =
          merkleRightLeaves leaves ⟨i.val - 2 ^ m, right_index_lt i⟩ := by
        simp only [merkleRightLeaves]
        congr 1
        exact Fin.ext hi_eq.symm
      rw [hleaf, merkleReconstructRoot_authPath compress m (merkleRightLeaves leaves)]

/-- Total number of nodes (leaves plus internal hashes) in a complete binary Merkle tree of depth
`m` (`main.tex:293`). -/
public def merkleNodeCount (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), 2 ^ k

/-- Exact closed form: a complete binary Merkle tree of depth `m` has `2 ^ (m + 1) - 1` nodes. -/
public theorem merkleNodeCount_eq (m : ℕ) : merkleNodeCount m = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    unfold merkleNodeCount at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ (2 : ℕ) (m + 1)]
    omega

/-- **Factor-2 storage bound for caching all Merkle tree hashes** (`main.tex:293`): storing all
internal tree hashes together with the `2 ^ m` leaf hashes requires `2 ^ (m + 1) - 1 < 2 * 2 ^ m`
hash entries total (strictly less than twice the leaf count). -/
public theorem merkleNodeCount_lt_two_mul_leaves (m : ℕ) :
    merkleNodeCount m < 2 * 2 ^ m := by
  rw [merkleNodeCount_eq, pow_succ]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  omega

/-- **XMSS PRG leaf regeneration** (`main.tex:296-298`): generating the `2 ^ m` private keys on the
fly from a compact seed and leaf index `i ↦ prg seed i` produces the exact same Merkle root hash
as pre-generating and storing all `2 ^ m` private keys. -/
public theorem merkleTreeRoot_prg_eq {S K α : Type*} (compress : α → α → α)
    (leafHash : K → α) (prg : S → ℕ → K) (seed : S) (m : ℕ)
    (storedKeys : Fin (2 ^ m) → K) (hstored : ∀ i, storedKeys i = prg seed i.val) :
    merkleTreeRoot compress m (fun i ↦ leafHash (prg seed i.val)) =
      merkleTreeRoot compress m (fun i ↦ leafHash (storedKeys i)) := by
  congr 1
  funext i
  rw [hstored i]

/-- **Subtree caching halves leaf recomputation** (`main.tex:300`): for any tree of depth
`m + 1`, caching the sibling root at depth `m` (`merkleRightLeaves` when `i < 2 ^ m`, or
`merkleLeftLeaves` when `2 ^ m ≤ i`) means computing the Merkle root from leaf `i` needs only the
`2 ^ m` leaves in the active half-tree (`2 * 2 ^ m = 2 ^ (m + 1)`). -/
public theorem merkle_cached_subtree_halves_leaves {α : Type*} (compress : α → α → α)
    (m : ℕ) (leaves : Fin (2 ^ (m + 1)) → α) (i : Fin (2 ^ (m + 1))) :
    2 * 2 ^ m = 2 ^ (m + 1) ∧
      (i.val < 2 ^ m →
        merkleTreeRoot compress (m + 1) leaves =
          compress (merkleTreeRoot compress m (merkleLeftLeaves leaves))
            (merkleAuthPath compress (m + 1) leaves i (Fin.last m))) ∧
      (2 ^ m ≤ i.val →
        merkleTreeRoot compress (m + 1) leaves =
          compress (merkleAuthPath compress (m + 1) leaves i (Fin.last m))
            (merkleTreeRoot compress m (merkleRightLeaves leaves))) := by
  refine ⟨by rw [pow_succ]; ring, fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · simp [merkleTreeRoot, merkleAuthPath, hlt]
  · have hnlt : ¬ i.val < 2 ^ m := by omega
    simp [merkleTreeRoot, merkleAuthPath, hnlt]

/-! #### Formalization Note Counterexample: Algorithm 3 Step 2 (`main.tex:282`) -/

/-- **Counterexample to literal Algorithm 3 Step 2 (`main.tex:282`) for Lamport OTS**:
Algorithm 3 step 2 instructs the verifier to *"hash `Sᵢ` to generate `k_pub^i`"*. However, in
Lamport OTS (`main.tex:233-242`), a signature `Sᵢ` depends on the message digest `Mᵢ` and reveals
only half the private key. Whenever `n ≥ 1`, `sk.zeroKey ⟨0, hn⟩ ≠ sk.oneKey ⟨0, hn⟩`, and the
leaf hash is injective, two distinct digests signed under the *same* one-time keypair produce
distinct hashes `leafHash S₁ ≠ leafHash S₂`. Hence hashing `Sᵢ` alone cannot recover a single
message-independent leaf public key `k_pub^i`. (By contrast, `merkleCompVerify` includes the OTS
public key in the signature, and `wotsRecoverPublicKey` / `slhdsaWotsPkFromSig` recovers the OTS
public key using both `Sᵢ` and the message digest.) -/
public theorem literal_merkleVer_step2_fails_for_lamport {α β γ : Type*} {n : ℕ} (hn : 0 < n)
    (h : α → β) (sk : LamportSecretKey α n) (hsep : sk.zeroKey ⟨0, hn⟩ ≠ sk.oneKey ⟨0, hn⟩)
    (leafHash : (Fin n → α) → γ) (hinj : Function.Injective leafHash) :
    ∃ d₁ d₂ : Fin n → Bool,
      lamportVerifyDigest h (lamportGenPublic h sk) d₁ (lamportSignDigest sk d₁) ∧
      lamportVerifyDigest h (lamportGenPublic h sk) d₂ (lamportSignDigest sk d₂) ∧
      leafHash (lamportSignDigest sk d₁) ≠ leafHash (lamportSignDigest sk d₂) := by
  refine ⟨fun _ ↦ false, fun _ ↦ true,
    lamportVerifyDigest_sign h sk _, lamportVerifyDigest_sign h sk _, ?_⟩
  intro heq
  have hsig := hinj heq
  have h0 := congrFun hsig ⟨0, hn⟩
  simp only [lamportSignDigest, Bool.cond_false, Bool.cond_true] at h0
  exact hsep h0

/-! #### Concrete Non-Vacuity Witnesses -/

/-- Concrete non-degenerate witness (`n = 2` bit digests, `m = 2` / 4-leaf Merkle tree) showing
Lamport completeness, WOTS recovery, and binary Merkle path reconstruction are jointly inhabited
on concrete data. -/
public theorem hash_signatures_nonvacuity_witness :
    (∃ sk : LamportSecretKey ℕ 2,
      lamportVerifyDigest (fun x ↦ x + 1) (lamportGenPublic (fun x ↦ x + 1) sk)
        (fun i ↦ i.val == 0) (lamportSignDigest sk (fun i ↦ i.val == 0))) ∧
    (∃ (sk : Fin 3 → ℕ) (digits : Fin 3 → Fin 4),
      wotsRecoverPublicKey (fun x ↦ x + 1) (wotsSign (fun x ↦ x + 1) sk digits) digits =
        wotsPublicKey (fun x ↦ x + 1) 3 sk) ∧
    (merkleReconstructRoot (fun a b : ℕ ↦ 3 * a + 5 * b + 1) 2
      ((fun i : Fin (2 ^ 2) ↦ i.val + 1) ⟨2, by decide⟩) ⟨2, by decide⟩
      (merkleAuthPath (fun a b : ℕ ↦ 3 * a + 5 * b + 1) 2
        (fun i : Fin (2 ^ 2) ↦ i.val + 1) ⟨2, by decide⟩) =
      merkleTreeRoot (fun a b : ℕ ↦ 3 * a + 5 * b + 1) 2
        (fun i : Fin (2 ^ 2) ↦ i.val + 1)) := by
  refine ⟨⟨⟨fun i ↦ 2 * i.val, fun i ↦ 2 * i.val + 1⟩,
      lamportVerifyDigest_sign _ _ _⟩,
    ⟨fun i ↦ i.val, fun i ↦ ⟨i.val, by omega⟩, wotsRecoverPublicKey_sign _ _ _⟩,
    merkleReconstructRoot_authPath (fun a b : ℕ ↦ 3 * a + 5 * b + 1) 2
      (fun i : Fin (2 ^ 2) ↦ i.val + 1) ⟨2, by decide⟩⟩

end Papers.arxiv_2106_11710

end
