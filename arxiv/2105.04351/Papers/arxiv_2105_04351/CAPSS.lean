module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivas Vivek, "Attacks on a
   Privacy-Preserving Publish-Subscribe System and a Ride-Hailing Service", arXiv:2105.04351,
   https://arxiv.org/abs/2105.04351. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04351.ModifiedPaillier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attack on the Privacy-Preserving CA-PSS Scheme

Formalization of Section 3 (`sec:capss`) of Srinivas Vivek, *"Attacks on a Privacy-Preserving
Publish-Subscribe System and a Ride-Hailing Service"* (`arXiv:2105.04351`), analyzing the
privacy-preserving context-aware publish-subscribe system (PP-CA-PSS) of Nabeel et al. (2013).

## Main definitions

* `Papers.arxiv_2105_04351.CAPSSContext`: a context `C_i = (λ_i, μ_i, t_i, r_i)` with its
  modified Paillier key pair and blinding base `g ∈ (ZMod (N_i ^ 2))ˣ`.
* `Papers.arxiv_2105_04351.SubscriberParams`, `Papers.arxiv_2105_04351.PublisherParams`:
  registration tuples issued by the context manager with independent ciphertext randomnesses.
* `Papers.arxiv_2105_04351.CAPSSContext.blindNotification`, `blindSubscription`,
  `brokerMatchDiff`: notification blinding (`eq:not`), subscription blinding (`eq:sub`), and
  broker matching (`eq:randdiff`).
* `Papers.arxiv_2105_04351.recoverBlindFromSubscriber`, `recoverBlindFromPublisher`,
  `brokerDecryptSubscription`, `brokerRecoverSubscription`, `brokerRecoverSubscriptionNat`:
  computable attack algorithms.

## Main results

* `Papers.arxiv_2105_04351.lemma_blind_subscriber`, `lemma_inv_blind_subscriber`,
  `lemma_blind_publisher` (`lem:blind`): any registered subscriber or publisher efficiently
  recovers the blinding factor `g ^ t_i` (and `g ^ (-t_i)`).
* `Papers.arxiv_2105_04351.cor_broker_decrypt`, `cor_broker`, `cor_broker_bounded_nat`,
  `cor_broker_of_lt_min_primes` (`cor:broker`): a broker colluding with any subscriber unmasks
  and decrypts `x'` to `-r_i * x`, recovering `x` across all of `ZMod N_i` when `IsUnit r_i`
  and recovering exact `x : ℕ` for any `r_i ≠ 0` when `x < N_i / gcd(r_i, N_i)` (in particular
  for all `x < min p q`).
* `Papers.arxiv_2105_04351.capss_r_eq_zero_collision`, `capss_nonunit_r_collision`: sharpness
  counterexamples showing why recovery of `x` requires `r_i ≠ 0` (and `IsUnit r_i` on full
  `ZMod N_i`).
-/

public section

namespace Papers.arxiv_2105_04351

/-! ### Section 3.1: PP-CA-PSS Context, Registration, Blinding, and Matching -/

/-- A PP-CA-PSS context `C_i = (λ_i, μ_i, t_i, r_i)` together with its modified Paillier
key pair (with modulus `N_i = p_i * q_i`) and blinding base `g ∈ (ZMod (N_i ^ 2))ˣ`
(Section 3.1). -/
@[ext]
structure CAPSSContext where
  /-- Modified Paillier key pair for context `C_i`. -/
  kp : ModifiedPaillierKeyPair
  /-- Blinding base `g ∈ (ZMod (N_i ^ 2))ˣ`. -/
  g : (ZMod (kp.N ^ 2))ˣ
  /-- Secret context blinding exponent `t_i ∈ ZMod N_i`. -/
  t : ZMod kp.N
  /-- Context scaling parameter `r_i ∈ ZMod N_i`. -/
  r : ZMod kp.N

/-- Registration parameters `(E'(-r_i), E'(-1), g^(-t_i) * E'(-r_i))` sent to a subscriber in a
context with modulus `N` (Section 3.1). -/
@[ext]
structure SubscriberParams (N : ℕ) where
  /-- Ciphertext `E'(-r_i)`. -/
  encNegR : (ZMod (N ^ 2))ˣ
  /-- Ciphertext `E'(-1)`. -/
  encNegOne : (ZMod (N ^ 2))ˣ
  /-- Blinded ciphertext `g^(-t_i) * E'(-r_i)`. -/
  blindedEncNegR : (ZMod (N ^ 2))ˣ

/-- Registration parameters `(E'(r_i), E'(1), g^(t_i) * E'(r_i))` sent to a publisher in a
context with modulus `N` (Section 3.1). -/
@[ext]
structure PublisherParams (N : ℕ) where
  /-- Ciphertext `E'(r_i)`. -/
  encR : (ZMod (N ^ 2))ˣ
  /-- Ciphertext `E'(1)`. -/
  encOne : (ZMod (N ^ 2))ˣ
  /-- Blinded ciphertext `g^(t_i) * E'(r_i)`. -/
  blindedEncR : (ZMod (N ^ 2))ˣ

namespace CAPSSContext

/-- The context blinding factor `g ^ t_i ∈ (ZMod (N_i ^ 2))ˣ`. -/
def blindFactor (ctx : CAPSSContext) : (ZMod (ctx.kp.N ^ 2))ˣ :=
  ctx.g ^ ctx.t.val

/-- Subscriber registration (Section 3.1), allowing independent randomnesses `ρ₁, ρ₂, ρ₃` for
each modified Paillier encryption. -/
def registerSubscriber (ctx : CAPSSContext) (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) :
    SubscriberParams ctx.kp.N where
  encNegR := ctx.kp.encrypt (-ctx.r) ρ₁
  encNegOne := ctx.kp.encrypt (-1) ρ₂
  blindedEncNegR := ctx.blindFactor⁻¹ * ctx.kp.encrypt (-ctx.r) ρ₃

/-- Publisher registration (Section 3.1), allowing independent randomnesses `ρ₁, ρ₂, ρ₃` for
each modified Paillier encryption. -/
def registerPublisher (ctx : CAPSSContext) (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) :
    PublisherParams ctx.kp.N where
  encR := ctx.kp.encrypt ctx.r ρ₁
  encOne := ctx.kp.encrypt 1 ρ₂
  blindedEncR := ctx.blindFactor * ctx.kp.encrypt ctx.r ρ₃

/-- Blinded notification `v' = g^(t_i) * E'(r_i) * E'(r_i * (v - 1)) * E'(r_v)` (`eq:not`). -/
def blindNotification (ctx : CAPSSContext) (v rv : ZMod ctx.kp.N)
    (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) : (ZMod (ctx.kp.N ^ 2))ˣ :=
  ctx.blindFactor * ctx.kp.encrypt ctx.r ρ₁ *
    ctx.kp.encrypt (ctx.r * (v - 1)) ρ₂ * ctx.kp.encrypt rv ρ₃

/-- Blinded subscription `x' = g^(-t_i) * E'(-r_i) * E'(r_i * (1 - x))` (`eq:sub`). -/
def blindSubscription (ctx : CAPSSContext) (x : ZMod ctx.kp.N)
    (ρ₁ ρ₂ : (ZMod ctx.kp.N)ˣ) : (ZMod (ctx.kp.N ^ 2))ˣ :=
  ctx.blindFactor⁻¹ * ctx.kp.encrypt (-ctx.r) ρ₁ * ctx.kp.encrypt (ctx.r * (1 - x)) ρ₂

/-- Verification of the second equality of `eq:not`:
`v' = g^(t_i) * E'(r_i * v + r_v)`. -/
theorem blindNotification_eq (ctx : CAPSSContext) (v rv : ZMod ctx.kp.N)
    (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) :
    ctx.blindNotification v rv ρ₁ ρ₂ ρ₃ =
      ctx.blindFactor * ctx.kp.encrypt (ctx.r * v + rv) (ρ₁ * ρ₂ * ρ₃) := by
  unfold blindNotification
  rw [mul_assoc, mul_assoc, ← encrypt_add, ← encrypt_add]
  congr 1
  rw [← mul_assoc ρ₁ ρ₂ ρ₃]
  congr 1
  ring

/-- Verification of the second equality of `eq:sub`:
`x' = g^(-t_i) * E'(-r_i * x)`. -/
theorem blindSubscription_eq (ctx : CAPSSContext) (x : ZMod ctx.kp.N)
    (ρ₁ ρ₂ : (ZMod ctx.kp.N)ˣ) :
    ctx.blindSubscription x ρ₁ ρ₂ =
      ctx.blindFactor⁻¹ * ctx.kp.encrypt (-ctx.r * x) (ρ₁ * ρ₂) := by
  unfold blindSubscription
  rw [mul_assoc, ← encrypt_add]
  congr 2
  ring

/-- Homomorphic construction of a blinded subscription directly from subscriber registration
parameters: `sp.blindedEncNegR * sp.encNegR ^ ((x.val : ℤ) - 1) = g^(-t_i) * E'(-r_i * x)`. -/
theorem blindSubscription_from_subscriberParams (ctx : CAPSSContext) (x : ZMod ctx.kp.N)
    (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod ctx.kp.N)ˣ) :
    let sp := ctx.registerSubscriber ρ₁ ρ₂ ρ₃
    sp.blindedEncNegR * sp.encNegR ^ ((x.val : ℤ) - 1) = ctx.blindSubscription x ρ₄ ρ₅ := by
  have : NeZero ctx.kp.N := ctx.kp.neZero_N
  simp only [registerSubscriber, blindSubscription_eq]
  rw [mul_assoc, cor_encm, cor_encm, cor_encm, ← forge_mul_int, ← forge_add]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

end CAPSSContext

/-- Public decryption of `E'(-r_i)` by a subscriber to recover `r_i` (Section 3.1). -/
def subscriberRecoverR (pk : ModifiedPaillierPublicKey) (sp : SubscriberParams pk.N) :
    ZMod pk.N :=
  -decrypt pk sp.encNegR

/-- A registered subscriber recovers the context parameter `r_i` via `D'(E'(-r_i))`
(Section 3.1). -/
theorem subscriberRecoverR_eq (ctx : CAPSSContext) (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) :
    subscriberRecoverR ctx.kp.pk (ctx.registerSubscriber ρ₁ ρ₂ ρ₃) = ctx.r := by
  unfold subscriberRecoverR CAPSSContext.registerSubscriber
  simp only [decrypt_encrypt, neg_neg]

/-- Broker matching difference `d' = D'(x' * v')` (`eq:randdiff`). -/
def brokerMatchDiff (pk : ModifiedPaillierPublicKey) (x' v' : (ZMod (pk.N ^ 2))ˣ) :
    ZMod pk.N :=
  decrypt pk ((x' * v' : (ZMod (pk.N ^ 2))ˣ) : ZMod (pk.N ^ 2))

/-- Verification of `eq:randdiff`: `D'(x' * v') = r_i * (v - x) + r_v` in `ZMod N_i`. -/
theorem brokerMatchDiff_eq (ctx : CAPSSContext) (x v rv : ZMod ctx.kp.N)
    (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod ctx.kp.N)ˣ) :
    brokerMatchDiff ctx.kp.pk (ctx.blindSubscription x ρ₁ ρ₂)
        (ctx.blindNotification v rv ρ₃ ρ₄ ρ₅) =
      ctx.r * (v - x) + rv := by
  unfold brokerMatchDiff
  rw [ctx.blindSubscription_eq, ctx.blindNotification_eq]
  have hcancel :
      (ctx.blindFactor⁻¹ * ctx.kp.encrypt (-ctx.r * x) (ρ₁ * ρ₂)) *
        (ctx.blindFactor * ctx.kp.encrypt (ctx.r * v + rv) (ρ₃ * ρ₄ * ρ₅)) =
      ctx.kp.encrypt (ctx.r * (v - x) + rv) ((ρ₁ * ρ₂) * (ρ₃ * ρ₄ * ρ₅)) := by
    calc
      (ctx.blindFactor⁻¹ * ctx.kp.encrypt (-ctx.r * x) (ρ₁ * ρ₂)) *
          (ctx.blindFactor * ctx.kp.encrypt (ctx.r * v + rv) (ρ₃ * ρ₄ * ρ₅))
          = (ctx.blindFactor⁻¹ * ctx.blindFactor) *
              (ctx.kp.encrypt (-ctx.r * x) (ρ₁ * ρ₂) *
                ctx.kp.encrypt (ctx.r * v + rv) (ρ₃ * ρ₄ * ρ₅)) := by
            exact mul_mul_mul_comm _ _ _ _
      _ = ctx.kp.encrypt (-ctx.r * x + (ctx.r * v + rv)) ((ρ₁ * ρ₂) * (ρ₃ * ρ₄ * ρ₅)) := by
            rw [inv_mul_cancel, one_mul, ← encrypt_add]
      _ = ctx.kp.encrypt (ctx.r * (v - x) + rv) ((ρ₁ * ρ₂) * (ρ₃ * ρ₄ * ρ₅)) := by
            congr 1
            ring
  rw [hcancel, decrypt_encrypt]

/-- Threshold matching correctness (Section 3.1): when `r_v` satisfies the notification blinding
range condition for `0 ≤ x < 2^ℓ`, the broker's test `d'.val ≤ N_i / 2` decides `x ≤ v`. -/
theorem brokerMatch_decide_iff (ctx : CAPSSContext) {ℓ v x : ℕ}
    (rv : ZMod ctx.kp.N) (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod ctx.kp.N)ˣ)
    (hx : x < 2 ^ ℓ)
    (hlo : ∀ y ≤ v, (ctx.r * ((v : ZMod ctx.kp.N) - y) + rv).val ≤ ctx.kp.N / 2)
    (hhi : ∀ y, v < y → y < 2 ^ ℓ →
      ctx.kp.N / 2 < (ctx.r * ((v : ZMod ctx.kp.N) - y) + rv).val) :
    (brokerMatchDiff ctx.kp.pk (ctx.blindSubscription (x : ZMod ctx.kp.N) ρ₁ ρ₂)
      (ctx.blindNotification (v : ZMod ctx.kp.N) rv ρ₃ ρ₄ ρ₅)).val ≤ ctx.kp.N / 2 ↔
      x ≤ v := by
  rw [brokerMatchDiff_eq]
  constructor
  · intro hle
    by_contra hgt
    have hlt : v < x := Nat.lt_of_not_ge hgt
    exact not_lt_of_ge hle (hhi x hlt hx)
  · intro hle
    exact hlo x hle

/-! ### Section 3.2: Attack on PP-CA-PSS (`lem:blind`, `cor:broker`) -/

/-- Computable recovery of `g^(-t_i)` by a registered subscriber: divide `g^(-t_i) * E'(-r_i)`
by `E'(-r_i)` (proof of Lemma 3, `lem:blind`). -/
def recoverInvBlindFromSubscriber {N : ℕ} (sp : SubscriberParams N) : (ZMod (N ^ 2))ˣ :=
  sp.blindedEncNegR * sp.encNegR⁻¹

/-- Computable recovery of `g^(t_i)` by a registered subscriber (Lemma 3, `lem:blind`). -/
def recoverBlindFromSubscriber {N : ℕ} (sp : SubscriberParams N) : (ZMod (N ^ 2))ˣ :=
  (recoverInvBlindFromSubscriber sp)⁻¹

/-- Computable recovery of `g^(t_i)` by a registered publisher: divide `g^(t_i) * E'(r_i)` by
`E'(r_i)` (Lemma 3, `lem:blind`). -/
def recoverBlindFromPublisher {N : ℕ} (pp : PublisherParams N) : (ZMod (N ^ 2))ˣ :=
  pp.blindedEncR * pp.encR⁻¹

/-- **Lemma 3 (`lem:blind`, subscriber inverse blind)**: A registered subscriber recovers
`g^(-t_i)` from its registration tuple regardless of the registration randomnesses. -/
theorem lemma_inv_blind_subscriber (ctx : CAPSSContext) (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) :
    recoverInvBlindFromSubscriber (ctx.registerSubscriber ρ₁ ρ₂ ρ₃) = ctx.blindFactor⁻¹ := by
  unfold recoverInvBlindFromSubscriber CAPSSContext.registerSubscriber
  dsimp only
  rw [lemma_det ctx.kp (-ctx.r) ρ₃ ρ₁, mul_inv_cancel_right]

/-- **Lemma 3 (`lem:blind`, subscriber)**: Within a context `C_i`, any registered subscriber
efficiently computes `g^(t_i)`. -/
theorem lemma_blind_subscriber (ctx : CAPSSContext) (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) :
    recoverBlindFromSubscriber (ctx.registerSubscriber ρ₁ ρ₂ ρ₃) = ctx.blindFactor := by
  unfold recoverBlindFromSubscriber
  rw [lemma_inv_blind_subscriber, inv_inv]

/-- **Lemma 3 (`lem:blind`, publisher)**: Within a context `C_i`, any registered publisher
efficiently computes `g^(t_i)`. -/
theorem lemma_blind_publisher (ctx : CAPSSContext) (ρ₁ ρ₂ ρ₃ : (ZMod ctx.kp.N)ˣ) :
    recoverBlindFromPublisher (ctx.registerPublisher ρ₁ ρ₂ ρ₃) = ctx.blindFactor := by
  unfold recoverBlindFromPublisher CAPSSContext.registerPublisher
  dsimp only
  rw [lemma_det ctx.kp ctx.r ρ₃ ρ₁, mul_inv_cancel_right]

/-- Unmasking and decrypting a blinded subscription `x'` by a broker colluding with a subscriber
(Corollary 2, `cor:broker`), yielding `-r_i * x ∈ ZMod N_i`. -/
def brokerDecryptSubscription (pk : ModifiedPaillierPublicKey) (sp : SubscriberParams pk.N)
    (x' : (ZMod (pk.N ^ 2))ˣ) : ZMod pk.N :=
  decrypt pk ((recoverBlindFromSubscriber sp * x' : (ZMod (pk.N ^ 2))ˣ) : ZMod (pk.N ^ 2))

/-- Full recovery of a subscription `x ∈ ZMod N_i` by a broker colluding with a subscriber
(Corollary 2, `cor:broker`), using `r_i` recovered from `sp`. -/
def brokerRecoverSubscription (pk : ModifiedPaillierPublicKey) (sp : SubscriberParams pk.N)
    (x' : (ZMod (pk.N ^ 2))ˣ) : ZMod pk.N :=
  (-subscriberRecoverR pk sp)⁻¹ * brokerDecryptSubscription pk sp x'

/-- Bounded natural-number recovery of a subscription `x : ℕ` by a broker colluding with a
subscriber when `r_i ≠ 0` is not necessarily a unit in `ZMod N_i`, dividing out
`d = gcd(r_i, N_i)` and inverting modulo `N_i / d`. -/
def brokerRecoverSubscriptionNat (pk : ModifiedPaillierPublicKey) (sp : SubscriberParams pk.N)
    (x' : (ZMod (pk.N ^ 2))ˣ) : ℕ :=
  let rVal := (subscriberRecoverR pk sp).val
  let d := Nat.gcd rVal pk.N
  let m := pk.N / d
  let rxVal := (-brokerDecryptSubscription pk sp x').val
  ((((rVal / d : ℕ) : ZMod m)⁻¹ * ((rxVal / d : ℕ) : ZMod m)).val)

/-- **Corollary 2 (`cor:broker`, unmasking and decryption step)**: Without any restriction on
`r_i ∈ ZMod N_i`, a broker colluding with a subscriber unmasks `x'` and decrypts it to
`-r_i * x ∈ ZMod N_i`. -/
theorem cor_broker_decrypt (ctx : CAPSSContext) (x : ZMod ctx.kp.N)
    (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod ctx.kp.N)ˣ) :
    brokerDecryptSubscription ctx.kp.pk (ctx.registerSubscriber ρ₁ ρ₂ ρ₃)
        (ctx.blindSubscription x ρ₄ ρ₅) =
      -ctx.r * x := by
  unfold brokerDecryptSubscription
  rw [lemma_blind_subscriber, ctx.blindSubscription_eq, ← mul_assoc, mul_inv_cancel, one_mul,
    decrypt_encrypt]

/-- **Corollary 2 (`cor:broker`, exact recovery for unit `r_i`)**: When `r_i ∈ (ZMod N_i)ˣ`,
a broker colluding with any subscriber efficiently recovers the exact subscription
`x ∈ ZMod N_i` from its blinded subscription `x'`. -/
theorem cor_broker (ctx : CAPSSContext) (hr : IsUnit ctx.r) (x : ZMod ctx.kp.N)
    (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod ctx.kp.N)ˣ) :
    brokerRecoverSubscription ctx.kp.pk (ctx.registerSubscriber ρ₁ ρ₂ ρ₃)
        (ctx.blindSubscription x ρ₄ ρ₅) = x := by
  unfold brokerRecoverSubscription
  rw [subscriberRecoverR_eq, cor_broker_decrypt, ← mul_assoc,
    ZMod.inv_mul_of_unit _ hr.neg, one_mul]

/-- **Corollary 2 (`cor:broker`, bounded recovery for any nonzero `r_i`)**: Even when `r_i ≠ 0`
is not invertible modulo `N_i`, a colluding broker recovers any natural-number subscription
`x < N_i / gcd(r_i.val, N_i)`. -/
theorem cor_broker_bounded_nat (ctx : CAPSSContext) (hr : ctx.r ≠ 0) {x : ℕ}
    (hx : x < ctx.kp.N / Nat.gcd ctx.r.val ctx.kp.N)
    (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod ctx.kp.N)ˣ) :
    brokerRecoverSubscriptionNat ctx.kp.pk (ctx.registerSubscriber ρ₁ ρ₂ ρ₃)
        (ctx.blindSubscription (x : ZMod ctx.kp.N) ρ₄ ρ₅) = x := by
  have : NeZero ctx.kp.N := ctx.kp.neZero_N
  unfold brokerRecoverSubscriptionNat
  rw [subscriberRecoverR_eq, cor_broker_decrypt]
  dsimp only
  set rVal := ctx.r.val
  set d := Nat.gcd rVal ctx.kp.N
  set m := ctx.kp.N / d
  have hrPos : 0 < rVal := Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero ctx.r).mp h))
  have hrLt : rVal < ctx.kp.N := ZMod.val_lt ctx.r
  have hdPos : 0 < d := Nat.gcd_pos_of_pos_left ctx.kp.N hrPos
  have hdDvdR : d ∣ rVal := Nat.gcd_dvd_left rVal ctx.kp.N
  have hdDvdN : d ∣ ctx.kp.N := Nat.gcd_dvd_right rVal ctx.kp.N
  have hdLtN : d < ctx.kp.N := lt_of_le_of_lt (Nat.le_of_dvd hrPos hdDvdR) hrLt
  have hmPos : 0 < m := Nat.div_pos hdLtN.le hdPos
  have : NeZero m := ⟨hmPos.ne'⟩
  have hrEq : rVal = d * (rVal / d) := (Nat.mul_div_cancel' hdDvdR).symm
  have hNEq : ctx.kp.N = d * m := (Nat.mul_div_cancel' hdDvdN).symm
  have hrx : (-(-ctx.r * (x : ZMod ctx.kp.N))).val = (rVal * x) % ctx.kp.N := by
    have hsimp : -(-ctx.r * (x : ZMod ctx.kp.N)) = ctx.r * (x : ZMod ctx.kp.N) := by ring
    rw [hsimp, ← ZMod.natCast_zmod_val ctx.r, ← Nat.cast_mul, ZMod.val_natCast]
  have hdiv : (-(-ctx.r * (x : ZMod ctx.kp.N))).val / d = ((rVal / d) * x) % m := by
    rw [hrx]
    conv_lhs => rw [hrEq, hNEq, mul_assoc, Nat.mul_mod_mul_left]
    exact Nat.mul_div_cancel_left _ hdPos
  rw [hdiv]
  have hcop : Nat.Coprime (rVal / d) m := Nat.coprime_div_gcd_div_gcd hdPos
  have hu : IsUnit ((rVal / d : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hcast : ((((rVal / d) * x) % m : ℕ) : ZMod m) =
      ((rVal / d : ℕ) : ZMod m) * (x : ZMod m) := by
    rw [ZMod.natCast_mod, Nat.cast_mul]
  rw [hcast, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul, ZMod.val_natCast_of_lt hx]

/-- **Corollary 2 (`cor:broker`, prime-bound recovery)**: For any nonzero `r_i ∈ ZMod (p * q)`
and any subscription `x < min p q`, the colluding broker recovers `x` exactly. -/
theorem cor_broker_of_lt_min_primes (ctx : CAPSSContext) (hr : ctx.r ≠ 0) {x : ℕ}
    (hx : x < min ctx.kp.p ctx.kp.q) (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod ctx.kp.N)ˣ) :
    brokerRecoverSubscriptionNat ctx.kp.pk (ctx.registerSubscriber ρ₁ ρ₂ ρ₃)
        (ctx.blindSubscription (x : ZMod ctx.kp.N) ρ₄ ρ₅) = x := by
  have : NeZero ctx.kp.N := ctx.kp.neZero_N
  apply cor_broker_bounded_nat ctx hr _ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅
  set d := Nat.gcd ctx.r.val ctx.kp.N
  set m := ctx.kp.N / d
  have hrPos : 0 < ctx.r.val := Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero ctx.r).mp h))
  have hdPos : 0 < d := Nat.gcd_pos_of_pos_left ctx.kp.N hrPos
  have hdLtN : d < ctx.kp.N :=
    lt_of_le_of_lt (Nat.le_of_dvd hrPos (Nat.gcd_dvd_left _ _)) (ZMod.val_lt ctx.r)
  have hmGt1 : 1 < m := by
    have hEq : d * m = ctx.kp.N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    nlinarith
  have hmDvd : m ∣ ctx.kp.p * ctx.kp.q :=
    ⟨d, by
      rw [mul_comm m d]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right ctx.r.val ctx.kp.N)).symm⟩
  have hminPrime : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  have hminDvdPQ : Nat.minFac m ∣ ctx.kp.p * ctx.kp.q := dvd_trans (Nat.minFac_dvd m) hmDvd
  have hle : min ctx.kp.p ctx.kp.q ≤ m := by
    have hminLe : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
    rcases hminPrime.dvd_mul.mp hminDvdPQ with hp | hq
    · have hEq : Nat.minFac m = ctx.kp.p :=
        (ctx.kp.hp.eq_one_or_self_of_dvd _ hp).resolve_left hminPrime.ne_one
      exact le_trans (min_le_left _ _) (hEq ▸ hminLe)
    · have hEq : Nat.minFac m = ctx.kp.q :=
        (ctx.kp.hq.eq_one_or_self_of_dvd _ hq).resolve_left hminPrime.ne_one
      exact le_trans (min_le_right _ _) (hEq ▸ hminLe)
  exact lt_of_lt_of_le hx hle

/-! ### Sharpness Counterexamples for `r_i` in Corollary 2 -/

/-- When `r_i = 0 ∈ ZMod N_i`, every subscription produces the identical blinded ciphertext
`g^(-t_i) * E'(0)`; in particular `0 ≠ 1` in `ZMod N_i` cannot be distinguished from `x'`. -/
theorem capss_r_eq_zero_collision (ctx : CAPSSContext) (hr : ctx.r = 0)
    (x₁ x₂ : ZMod ctx.kp.N) (ρ₁ ρ₂ ρ₃ ρ₄ : (ZMod ctx.kp.N)ˣ) :
    ctx.blindSubscription x₁ ρ₁ ρ₂ = ctx.blindSubscription x₂ ρ₃ ρ₄ := by
  rw [ctx.blindSubscription_eq, ctx.blindSubscription_eq, hr]
  simp only [neg_zero, zero_mul]
  rw [lemma_det ctx.kp 0 (ρ₁ * ρ₂) (ρ₃ * ρ₄)]

/-- When `r_i = p ∈ ZMod (p * q)` (a nonzero non-unit), the distinct subscriptions `0` and `q`
in `ZMod N_i` produce identical blinded ciphertexts. -/
theorem capss_nonunit_r_collision (ctx : CAPSSContext)
    (hr : ctx.r = (ctx.kp.p : ZMod ctx.kp.N)) (ρ₁ ρ₂ ρ₃ ρ₄ : (ZMod ctx.kp.N)ˣ) :
    ctx.r ≠ 0 ∧ (0 : ZMod ctx.kp.N) ≠ (ctx.kp.q : ZMod ctx.kp.N) ∧
      ctx.blindSubscription 0 ρ₁ ρ₂ =
        ctx.blindSubscription (ctx.kp.q : ZMod ctx.kp.N) ρ₃ ρ₄ := by
  have : NeZero ctx.kp.N := ctx.kp.neZero_N
  have hpPos : 0 < ctx.kp.p := ctx.kp.hp.pos
  have hqPos : 0 < ctx.kp.q := ctx.kp.hq.pos
  have hpLt : ctx.kp.p < ctx.kp.N := by
    change ctx.kp.p < ctx.kp.p * ctx.kp.q
    nlinarith [ctx.kp.hq.two_le]
  have hqLt : ctx.kp.q < ctx.kp.N := by
    change ctx.kp.q < ctx.kp.p * ctx.kp.q
    nlinarith [ctx.kp.hp.two_le]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [hr] at h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hpLt, ZMod.val_zero] at hval
    omega
  · intro h0
    have hval := congrArg ZMod.val h0.symm
    rw [ZMod.val_natCast_of_lt hqLt, ZMod.val_zero] at hval
    omega
  · rw [ctx.blindSubscription_eq, ctx.blindSubscription_eq, hr]
    have hpq : (-(ctx.kp.p : ZMod ctx.kp.N)) * (ctx.kp.q : ZMod ctx.kp.N) = 0 := by
      rw [neg_mul, ← Nat.cast_mul]
      change -(ctx.kp.N : ZMod ctx.kp.N) = 0
      simp
    rw [mul_zero, hpq, lemma_det ctx.kp 0 (ρ₁ * ρ₂) (ρ₃ * ρ₄)]

end Papers.arxiv_2105_04351
