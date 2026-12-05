module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Zahhafi, Omar Khadir, "A DSA-like
   digital signature protocol", arXiv:2101.09494, https://arxiv.org/abs/2101.09494. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# Core Definitions for the Zahhafi–Khadir DSA-Like Digital Signature Protocol

Core cryptographic structures, modular-division operations, signing procedures, and verification
predicates from Leila Zahhafi and Omar Khadir, *"A DSA-like digital signature protocol"*
(`arXiv:2101.09494`, Sections 2–3).

## Main definitions

* `Papers.arxiv_2101_09494.modDiv`: modular quotient `a / b mod q` computed canonically via
  `((a : ZMod q) * (b : ZMod q)⁻¹).val`.
* `Papers.arxiv_2101_09494.PublicKey`, `Papers.arxiv_2101_09494.KeyPair`,
  `Papers.arxiv_2101_09494.KeyPair.ofPrimitiveRoot`: domain parameters `(p, q, α, y)` and secret
  key `x` from Sections 2.1, 3.1, and 3.6.
* `Papers.arxiv_2101_09494.DSASignature`, `Papers.arxiv_2101_09494.dsaSign`,
  `Papers.arxiv_2101_09494.dsaVerifyValue`, `Papers.arxiv_2101_09494.DSAVerifies`: standard
  DSA signing and verification (Sections 2.2–2.3).
* `Papers.arxiv_2101_09494.Signature`, `Papers.arxiv_2101_09494.signTriple`,
  `Papers.arxiv_2101_09494.verifyU1`, `Papers.arxiv_2101_09494.verifyU2`,
  `Papers.arxiv_2101_09494.verifyU3`, `Papers.arxiv_2101_09494.verifyValue`,
  `Papers.arxiv_2101_09494.Verifies`: the proposed 3-parameter signature scheme
  (Sections 3.2–3.3, eqs. (1)–(2)).
* `Papers.arxiv_2101_09494.GenSignature`, `Papers.arxiv_2101_09494.genSignPrefix`,
  `Papers.arxiv_2101_09494.genSignLast`, `Papers.arxiv_2101_09494.signGenTuple`,
  `Papers.arxiv_2101_09494.genVerifyValue`, `Papers.arxiv_2101_09494.GenVerifies`:
  the generalized `(n + 1)`-tuple signature scheme (Section 3.6, eqs. (5)–(7)).
-/

public section

namespace Papers.arxiv_2101_09494

/-! ### Modular Arithmetic Helpers -/

/-- Canonical modular quotient `a / b mod q`, defined as `((a : ZMod q) * (b : ZMod q)⁻¹).val`. -/
@[expose] def modDiv (q a b : ℕ) : ℕ :=
  ((a : ZMod q) * (b : ZMod q)⁻¹).val

/-- `modDiv q a b` is strictly less than `q` whenever `0 < q`. -/
theorem modDiv_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) : modDiv q a b < q := by
  have : NeZero q := ⟨hq.ne'⟩
  exact ZMod.val_lt _

/-- Casting `modDiv q a b` to `ZMod q` yields `(a : ZMod q) * (b : ZMod q)⁻¹`. -/
theorem natCast_modDiv {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (modDiv q a b : ZMod q) = (a : ZMod q) * (b : ZMod q)⁻¹ := by
  have : NeZero q := ⟨hq.ne'⟩
  exact ZMod.natCast_zmod_val _

/-- For prime `q` and `(b : ZMod q) ≠ 0`, `modDiv q a b * b ≡ a [MOD q]`. -/
theorem natCast_modDiv_mul {q : ℕ} (hq : q.Prime) (a : ℕ) {b : ℕ}
    (hb : (b : ZMod q) ≠ 0) :
    (modDiv q a b : ZMod q) * (b : ZMod q) = (a : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [natCast_modDiv hq.pos, mul_assoc, inv_mul_cancel₀ hb, mul_one]

/-- Reducing the numerator modulo `q` leaves `modDiv q a b` unchanged. -/
theorem modDiv_mod_left (q a b : ℕ) : modDiv q (a % q) b = modDiv q a b := by
  simp only [modDiv, ZMod.natCast_mod]

/-- Explicit evaluation of `modDiv q a b` from a modular inverse witness `b * c ≡ 1 [MOD q]`. -/
theorem modDiv_eq_of_mul_eq_one {q : ℕ} (hq : 0 < q) (a b c : ℕ)
    (hbc : (b : ZMod q) * (c : ZMod q) = 1) :
    modDiv q a b = (a * c) % q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hinv : (b : ZMod q)⁻¹ = (c : ZMod q) :=
    ZMod.inv_eq_of_mul_eq_one q (b : ZMod q) (c : ZMod q) hbc
  rw [modDiv, hinv, ← Nat.cast_mul, ZMod.val_natCast]

/-- For prime `q` and `(b : ZMod q) ≠ 0`, `modDiv q a b = 0` iff `(a : ZMod q) = 0`. -/
theorem modDiv_eq_zero_iff {q : ℕ} (hq : q.Prime) (a : ℕ) {b : ℕ}
    (hb : (b : ZMod q) ≠ 0) :
    modDiv q a b = 0 ↔ (a : ZMod q) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [modDiv, ZMod.val_eq_zero, mul_eq_zero, inv_eq_zero, or_iff_left hb]

/-- For any element `a` of a monoid with `a ^ q = 1`, powers depend only on the exponent
modulo `q`. -/
theorem pow_eq_pow_of_zmod_eq {M : Type*} [Monoid M] {a : M} {q : ℕ}
    (ha : a ^ q = 1) {e₁ e₂ : ℕ} (he : (e₁ : ZMod q) = (e₂ : ZMod q)) :
    a ^ e₁ = a ^ e₂ := by
  have hmod : e₁ % q = e₂ % q := (ZMod.natCast_eq_natCast_iff' e₁ e₂ q).mp he
  have hpow : ∀ n : ℕ, a ^ (n % q) = a ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, ha, one_pow, one_mul]
  rw [← hpow e₁, hmod, hpow e₂]

/-- For a prime `q` and `0 < b < q`, `(b : ZMod q) ≠ 0`. -/
theorem natCast_ne_zero_of_pos_of_lt {q b : ℕ} (hb_pos : 0 < b) (hb_lt : b < q) :
    (b : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ b := (ZMod.natCast_eq_zero_iff b q).mp h
  have := Nat.le_of_dvd hb_pos hdvd
  omega

/-! ### Keys and Domain Parameters (Sections 2.1, 3.1, 3.6) -/

/-- Public key `(p, q, α, y)` for DSA and the Zahhafi–Khadir DSA-like signature protocols
(`main.tex:148-156`, `194-203`, `411-415`): primes `p, q` with `q ∣ p - 1`, an element
`α ∈ {1, ..., p - 1}` generating the order-`q` subgroup of `(ℤ/pℤ)ˣ`, and a public key element
`y ∈ {1, ..., p - 1}`. -/
@[ext] structure PublicKey where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Prime subgroup order `q` dividing `p - 1`. -/
  q : ℕ
  /-- Generator `α` of the unique order-`q` subgroup of `(ℤ/pℤ)ˣ`. -/
  alpha : ℕ
  /-- Public key element `y ∈ {1, ..., p - 1}`. -/
  y : ℕ
  /-- `p` is prime. -/
  prime_p : p.Prime
  /-- `q` is prime. -/
  prime_q : q.Prime
  /-- `q` divides `p - 1`. -/
  q_dvd_pred_p : q ∣ p - 1
  /-- Positivity `0 < α`. -/
  alpha_pos : 0 < alpha
  /-- Range bound `α < p`. -/
  alpha_lt : alpha < p
  /-- `α` has exact multiplicative order `q` in `ZMod p`. -/
  orderOf_alpha : orderOf (alpha : ZMod p) = q
  /-- Positivity `0 < y`. -/
  y_pos : 0 < y
  /-- Range bound `y < p`. -/
  y_lt : y < p

/-- Alice's key pair `(p, q, α, y, x)` extending `PublicKey` with her secret exponent
`x ∈ {1, ..., q - 1}` satisfying `y = α^x mod p` (`main.tex:154-156`, `200-203`, `413-415`). -/
@[ext] structure KeyPair extends PublicKey where
  /-- Alice's secret key `x ∈ {1, ..., q - 1}`. -/
  x : ℕ
  /-- Lower bound `1 ≤ x`. -/
  x_pos : 1 ≤ x
  /-- Upper bound `x < q`. -/
  x_lt : x < q
  /-- Public key relation `y = α^x mod p`. -/
  y_eq : y = alpha ^ x % p

/-- The prime modulus `p` of a `PublicKey` is positive. -/
theorem PublicKey.p_pos (pk : PublicKey) : 0 < pk.p :=
  pk.prime_p.pos

/-- The prime subgroup order `q` of a `PublicKey` is positive. -/
theorem PublicKey.q_pos (pk : PublicKey) : 0 < pk.q :=
  pk.prime_q.pos

/-- `(pk.alpha : ZMod pk.p) ≠ 0`. -/
theorem PublicKey.alpha_cast_ne_zero (pk : PublicKey) : (pk.alpha : ZMod pk.p) ≠ 0 :=
  natCast_ne_zero_of_pos_of_lt pk.alpha_pos pk.alpha_lt

/-- `(pk.y : ZMod pk.p) ≠ 0`. -/
theorem PublicKey.y_cast_ne_zero (pk : PublicKey) : (pk.y : ZMod pk.p) ≠ 0 :=
  natCast_ne_zero_of_pos_of_lt pk.y_pos pk.y_lt

/-- `(pk.alpha : ZMod pk.p) ^ pk.q = 1`. -/
theorem PublicKey.alpha_pow_q (pk : PublicKey) : (pk.alpha : ZMod pk.p) ^ pk.q = 1 := by
  rw [← pk.orderOf_alpha]
  exact pow_orderOf_eq_one _

/-- `(pk.alpha : ZMod pk.p) ≠ 1`. -/
theorem PublicKey.alpha_cast_ne_one (pk : PublicKey) : (pk.alpha : ZMod pk.p) ≠ 1 := by
  intro h
  have hord := pk.orderOf_alpha
  rw [h, orderOf_one] at hord
  have := pk.prime_q.one_lt
  omega

/-- Every power `pk.alpha ^ k % pk.p` is strictly positive. -/
theorem PublicKey.alpha_pow_mod_p_pos (pk : PublicKey) (k : ℕ) :
    0 < pk.alpha ^ k % pk.p := by
  have : Fact pk.p.Prime := ⟨pk.prime_p⟩
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hcast : ((pk.alpha ^ k % pk.p : ℕ) : ZMod pk.p) = 0 := by
    rw [h0, Nat.cast_zero]
  rw [ZMod.natCast_mod, Nat.cast_pow] at hcast
  exact pow_ne_zero k pk.alpha_cast_ne_zero hcast

/-- Every power `pk.alpha ^ k % pk.p` is strictly less than `pk.p`. -/
theorem PublicKey.alpha_pow_mod_p_lt (pk : PublicKey) (k : ℕ) :
    pk.alpha ^ k % pk.p < pk.p :=
  Nat.mod_lt _ pk.p_pos

/-- `(pk.alpha : ZMod pk.p) ^ e₁ = (pk.alpha : ZMod pk.p) ^ e₂` whenever `e₁ ≡ e₂ [MOD pk.q]`. -/
theorem PublicKey.alpha_pow_eq_of_zmod_eq (pk : PublicKey) {e₁ e₂ : ℕ}
    (he : (e₁ : ZMod pk.q) = (e₂ : ZMod pk.q)) :
    (pk.alpha : ZMod pk.p) ^ e₁ = (pk.alpha : ZMod pk.p) ^ e₂ :=
  pow_eq_pow_of_zmod_eq pk.alpha_pow_q he

/-- Powers of `pk.alpha` modulo `pk.p` are injective on exponents `< pk.q`. -/
theorem PublicKey.alpha_pow_injective (pk : PublicKey) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < pk.q) (hk₂ : k₂ < pk.q)
    (heq : (pk.alpha : ZMod pk.p) ^ k₁ = (pk.alpha : ZMod pk.p) ^ k₂) : k₁ = k₂ := by
  have : Fact pk.p.Prime := ⟨pk.prime_p⟩
  have haux : ∀ {a b : ℕ}, a ≤ b → b < pk.q →
      (pk.alpha : ZMod pk.p) ^ a = (pk.alpha : ZMod pk.p) ^ b → a = b := by
    intro a b hab hb he
    have hmul : (pk.alpha : ZMod pk.p) ^ a * 1 =
        (pk.alpha : ZMod pk.p) ^ a * (pk.alpha : ZMod pk.p) ^ (b - a) := by
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hab, he]
    have hpow1 : (pk.alpha : ZMod pk.p) ^ (b - a) = 1 :=
      (mul_left_cancel₀ (pow_ne_zero a pk.alpha_cast_ne_zero) hmul).symm
    have hdvd : pk.q ∣ b - a := by
      rw [← pk.orderOf_alpha]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total k₁ k₂ with hle | hle
  · exact haux hle hk₂ heq
  · exact (haux hle hk₁ heq.symm).symm

/-- Casting `kp.y` to `ZMod kp.p` equals `(kp.alpha : ZMod kp.p) ^ kp.x`. -/
theorem KeyPair.y_cast (kp : KeyPair) :
    (kp.y : ZMod kp.p) = (kp.alpha : ZMod kp.p) ^ kp.x := by
  rw [kp.y_eq, ZMod.natCast_mod, Nat.cast_pow]

/-- `(kp.y : ZMod kp.p) ^ kp.q = 1`. -/
theorem KeyPair.y_pow_q (kp : KeyPair) : (kp.y : ZMod kp.p) ^ kp.q = 1 := by
  rw [kp.y_cast, ← pow_mul, mul_comm, pow_mul, kp.toPublicKey.alpha_pow_q, one_pow]

/-- `(kp.x : ZMod kp.q) ≠ 0`. -/
theorem KeyPair.x_cast_ne_zero (kp : KeyPair) : (kp.x : ZMod kp.q) ≠ 0 :=
  natCast_ne_zero_of_pos_of_lt (by have := kp.x_pos; omega) kp.x_lt

/-- Key production from a primitive root `g` modulo `p` (Sections 2.1 and 3.1,
`main.tex:149-156`, `196-203`): setting `α = g^((p - 1) / q) mod p` and `y = α^x mod p` produces a
valid `KeyPair` whose `α` has exact multiplicative order `q` in `ZMod p`. -/
def KeyPair.ofPrimitiveRoot {p q g x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hx_pos : 1 ≤ x) (hx_lt : x < q) : KeyPair :=
  let m := (p - 1) / q
  let alpha := g ^ m % p
  let y := alpha ^ x % p
  have hord : orderOf (alpha : ZMod p) = q := by
    have hmq : m * q = p - 1 := Nat.div_mul_cancel hdvd
    have hm_pos : 0 < m := by
      refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
      rw [hm0, zero_mul] at hmq
      have := hp.one_lt
      omega
    have hcast : (alpha : ZMod p) = (g : ZMod p) ^ m := by
      dsimp only [alpha]
      rw [ZMod.natCast_mod, Nat.cast_pow]
    rw [hcast]
    refine (orderOf_eq_iff hq.pos).mpr ⟨?_, fun k hk_lt hk_pos hk1 ↦ ?_⟩
    · rw [← pow_mul, hmq, ← hg]
      exact pow_orderOf_eq_one _
    · rw [← pow_mul] at hk1
      have hdvd_mk : p - 1 ∣ m * k := by
        rw [← hg]
        exact orderOf_dvd_iff_pow_eq_one.mpr hk1
      have := Nat.le_of_dvd (Nat.mul_pos hm_pos hk_pos) hdvd_mk
      have := Nat.mul_lt_mul_of_pos_left hk_lt hm_pos
      omega
  have halpha_ne : (alpha : ZMod p) ≠ 0 := by
    have : Fact p.Prime := ⟨hp⟩
    intro h0
    have hpow : (alpha : ZMod p) ^ q = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    rw [h0, zero_pow hq.ne_zero] at hpow
    exact zero_ne_one hpow
  have halpha_pos : 0 < alpha := by
    refine Nat.pos_of_ne_zero fun h0 ↦ halpha_ne ?_
    rw [h0, Nat.cast_zero]
  have hy_pos : 0 < y := by
    have : Fact p.Prime := ⟨hp⟩
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hcast : (y : ZMod p) = 0 := by
      rw [h0, Nat.cast_zero]
    dsimp only [y] at hcast
    rw [ZMod.natCast_mod, Nat.cast_pow] at hcast
    exact pow_ne_zero x halpha_ne hcast
  { p := p
    q := q
    alpha := alpha
    y := y
    prime_p := hp
    prime_q := hq
    q_dvd_pred_p := hdvd
    alpha_pos := halpha_pos
    alpha_lt := Nat.mod_lt _ hp.pos
    orderOf_alpha := hord
    y_pos := hy_pos
    y_lt := Nat.mod_lt _ hp.pos
    x := x
    x_pos := hx_pos
    x_lt := hx_lt
    y_eq := rfl }

/-- Modulus `p` of `KeyPair.ofPrimitiveRoot`. -/
@[simp] theorem KeyPair.ofPrimitiveRoot_p {p q g x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hx_pos : 1 ≤ x) (hx_lt : x < q) :
    (KeyPair.ofPrimitiveRoot hp hq hdvd hg hx_pos hx_lt).p = p := by
  unfold KeyPair.ofPrimitiveRoot
  rfl

/-- Subgroup order `q` of `KeyPair.ofPrimitiveRoot`. -/
@[simp] theorem KeyPair.ofPrimitiveRoot_q {p q g x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hx_pos : 1 ≤ x) (hx_lt : x < q) :
    (KeyPair.ofPrimitiveRoot hp hq hdvd hg hx_pos hx_lt).q = q := by
  unfold KeyPair.ofPrimitiveRoot
  rfl

/-- Generator `α = g^((p - 1) / q) mod p` of `KeyPair.ofPrimitiveRoot`. -/
@[simp] theorem KeyPair.ofPrimitiveRoot_alpha {p q g x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hx_pos : 1 ≤ x) (hx_lt : x < q) :
    (KeyPair.ofPrimitiveRoot hp hq hdvd hg hx_pos hx_lt).alpha =
      g ^ ((p - 1) / q) % p := by
  unfold KeyPair.ofPrimitiveRoot
  rfl

/-- Secret key `x` of `KeyPair.ofPrimitiveRoot`. -/
@[simp] theorem KeyPair.ofPrimitiveRoot_x {p q g x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hx_pos : 1 ≤ x) (hx_lt : x < q) :
    (KeyPair.ofPrimitiveRoot hp hq hdvd hg hx_pos hx_lt).x = x := by
  unfold KeyPair.ofPrimitiveRoot
  rfl

/-- Public key `y = α^x mod p` of `KeyPair.ofPrimitiveRoot`. -/
@[simp] theorem KeyPair.ofPrimitiveRoot_y {p q g x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hx_pos : 1 ≤ x) (hx_lt : x < q) :
    (KeyPair.ofPrimitiveRoot hp hq hdvd hg hx_pos hx_lt).y =
      (g ^ ((p - 1) / q) % p) ^ x % p := by
  unfold KeyPair.ofPrimitiveRoot
  rfl

/-! ### Standard DSA Protocol (Section 2) -/

/-- A standard DSA signature pair `(r, s)` (Section 2.2, `main.tex:163-165`). -/
@[ext] structure DSASignature where
  /-- First signature component `r = (α^k mod p) mod q`. -/
  r : ℕ
  /-- Second signature component `s = (h(m) + x * r) / k mod q`. -/
  s : ℕ

/-- Range condition `0 < r < q` and `0 < s < q` for a standard DSA signature. -/
@[expose] def DSASignature.InRange (pk : PublicKey) (sig : DSASignature) : Prop :=
  0 < sig.r ∧ sig.r < pk.q ∧ 0 < sig.s ∧ sig.s < pk.q

/-- Standard DSA signature generation from message hash `hm` and nonce `k`
(Section 2.2, `main.tex:161-165`). -/
@[expose] def dsaSign (kp : KeyPair) (hm k : ℕ) : DSASignature :=
  let r := (kp.alpha ^ k % kp.p) % kp.q
  let s := modDiv kp.q (hm + kp.x * r) k
  ⟨r, s⟩

/-- Standard DSA verification value `v = ((α^{u₁} * y^{u₂}) mod p) mod q` where
`u₁ = h(m) / s mod q` and `u₂ = r / s mod q` (Section 2.3, `main.tex:169-172`). -/
@[expose] def dsaVerifyValue (pk : PublicKey) (hm : ℕ) (sig : DSASignature) : ℕ :=
  let u1 := modDiv pk.q hm sig.s
  let u2 := modDiv pk.q sig.r sig.s
  ((pk.alpha ^ u1 * pk.y ^ u2) % pk.p) % pk.q

/-- Standard DSA signature acceptance predicate: `sig` is in range and `v = r`
(Section 2.3, `main.tex:172-173`). -/
@[expose] def DSAVerifies (pk : PublicKey) (hm : ℕ) (sig : DSASignature) : Prop :=
  sig.InRange pk ∧ dsaVerifyValue pk hm sig = sig.r

/-- First component `r` of `dsaSign kp hm k`. -/
theorem dsaSign_r (kp : KeyPair) (hm k : ℕ) :
    (dsaSign kp hm k).r = (kp.alpha ^ k % kp.p) % kp.q := rfl

/-- Second component `s` of `dsaSign kp hm k`. -/
theorem dsaSign_s (kp : KeyPair) (hm k : ℕ) :
    (dsaSign kp hm k).s = modDiv kp.q (hm + kp.x * (dsaSign kp hm k).r) k := rfl

/-! ### Proposed 3-Parameter DSA-Like Protocol (Sections 3.2–3.3) -/

/-- A 3-parameter signature triple `(r, s, t)` in the Zahhafi–Khadir DSA-like protocol
(Section 3.2, `main.tex:212-216`). -/
@[ext] structure Signature where
  /-- First signature component `r ∈ {1, ..., p - 1}`. -/
  r : ℕ
  /-- Second signature component `s ∈ {1, ..., q - 1}`. -/
  s : ℕ
  /-- Third signature component `t ∈ {1, ..., q - 1}`. -/
  t : ℕ

/-- Range condition `0 < r < p` and `0 < s, t < q` (`main.tex:216`, `240`). -/
@[expose] def Signature.InRange (pk : PublicKey) (sig : Signature) : Prop :=
  0 < sig.r ∧ sig.r < pk.p ∧ 0 < sig.s ∧ sig.s < pk.q ∧ 0 < sig.t ∧ sig.t < pk.q

/-- First verifier exponent `u₁ = h(m) / t mod q` (Section 3.3, Step 3, `main.tex:242`). -/
@[expose] def verifyU1 (pk : PublicKey) (hm : ℕ) (sig : Signature) : ℕ :=
  modDiv pk.q hm sig.t

/-- Second verifier exponent `u₂ = (r mod q) / t mod q` (Section 3.3, Step 3, `main.tex:243`). -/
@[expose] def verifyU2 (pk : PublicKey) (sig : Signature) : ℕ :=
  modDiv pk.q (sig.r % pk.q) sig.t

/-- Third verifier exponent `u₃ = s / t mod q` (Section 3.3, Step 3, `main.tex:244-245`). -/
@[expose] def verifyU3 (pk : PublicKey) (sig : Signature) : ℕ :=
  modDiv pk.q sig.s sig.t

/-- Verifier check value `v = ((α^{u₁} * y^{u₂} * r^{u₃}) mod p) mod q`
(Section 3.3, Step 4, `main.tex:246-247`). -/
@[expose] def verifyValue (pk : PublicKey) (hm : ℕ) (sig : Signature) : ℕ :=
  let u1 := verifyU1 pk hm sig
  let u2 := verifyU2 pk sig
  let u3 := verifyU3 pk sig
  ((pk.alpha ^ u1 * pk.y ^ u2 * sig.r ^ u3) % pk.p) % pk.q

/-- Bob's signature acceptance predicate for `(r, s, t)` on message hash `hm`
(Sections 3.2–3.3, eq. (1), `main.tex:212-216`, `237-250`): `0 < r < p`, `0 < s, t < q`, and
`v = s`. -/
@[expose] def Verifies (pk : PublicKey) (hm : ℕ) (sig : Signature) : Prop :=
  sig.InRange pk ∧ verifyValue pk hm sig = sig.s

/-- Alice's signing construction from nonces `(k, l)` (Section 3.2, Theorem 1 proof, eq. (2),
`main.tex:222-230`): `r = α^k mod p`, `s = (α^l mod p) mod q`, and
`t = (h(m) + x * r + k * s) / l mod q`. -/
@[expose] def signTriple (kp : KeyPair) (hm k l : ℕ) : Signature :=
  let r := kp.alpha ^ k % kp.p
  let s := (kp.alpha ^ l % kp.p) % kp.q
  let t := modDiv kp.q (hm + kp.x * r + k * s) l
  ⟨r, s, t⟩

/-- `verifyU1` expressed via `modDiv`. -/
theorem verifyU1_eq_modDiv (pk : PublicKey) (hm : ℕ) (sig : Signature) :
    verifyU1 pk hm sig = modDiv pk.q hm sig.t := rfl

/-- `verifyU2` simplifies modulo `q` to `modDiv pk.q sig.r sig.t`. -/
theorem verifyU2_eq_modDiv (pk : PublicKey) (sig : Signature) :
    verifyU2 pk sig = modDiv pk.q sig.r sig.t :=
  modDiv_mod_left pk.q sig.r sig.t

/-- `verifyU3` expressed via `modDiv`. -/
theorem verifyU3_eq_modDiv (pk : PublicKey) (sig : Signature) :
    verifyU3 pk sig = modDiv pk.q sig.s sig.t := rfl

/-- Explicit formula for `verifyValue`. -/
theorem verifyValue_eq (pk : PublicKey) (hm : ℕ) (sig : Signature) :
    verifyValue pk hm sig =
      ((pk.alpha ^ verifyU1 pk hm sig * pk.y ^ verifyU2 pk sig *
        sig.r ^ verifyU3 pk sig) % pk.p) % pk.q := rfl

/-- First component `r = α^k mod p` of `signTriple kp hm k l`. -/
theorem signTriple_r (kp : KeyPair) (hm k l : ℕ) :
    (signTriple kp hm k l).r = kp.alpha ^ k % kp.p := rfl

/-- Second component `s = (α^l mod p) mod q` of `signTriple kp hm k l`. -/
theorem signTriple_s (kp : KeyPair) (hm k l : ℕ) :
    (signTriple kp hm k l).s = (kp.alpha ^ l % kp.p) % kp.q := rfl

/-- Third component `t = (h(m) + x * r + k * s) / l mod q` of `signTriple kp hm k l`. -/
theorem signTriple_t (kp : KeyPair) (hm k l : ℕ) :
    (signTriple kp hm k l).t =
      modDiv kp.q (hm + kp.x * (signTriple kp hm k l).r + k * (signTriple kp hm k l).s) l := rfl

/-! ### Generalized `(n + 1)`-Tuple Protocol (Section 3.6) -/

/-- An `(n + 1)`-tuple signature `(r₁, ..., r_n, r_{n+1})` for the generalized protocol of
Section 3.6 (`main.tex:417-427`), indexed by `Fin (n + 1)` so `r ⟨0, _⟩ = r₁`, ...,
`r ⟨n - 1, _⟩ = r_n`, and `r ⟨n, _⟩ = r_{n+1}`. -/
@[ext] structure GenSignature (n : ℕ) where
  /-- The `(n + 1)` signature parameters `(r₁, ..., r_{n+1})`. -/
  r : Fin (n + 1) → ℕ

/-- Range condition (6) of Section 3.6 (`main.tex:424-426`):
`0 < r₁, ..., r_{n-1} < p` and `0 < r_n, r_{n+1} < q`. -/
@[expose] def GenSignature.InRange (pk : PublicKey) {n : ℕ}
    (sig : GenSignature n) : Prop :=
  (∀ i : Fin (n - 1), 0 < sig.r ⟨i.val, by omega⟩ ∧ sig.r ⟨i.val, by omega⟩ < pk.p) ∧
    0 < sig.r ⟨n - 1, by omega⟩ ∧ sig.r ⟨n - 1, by omega⟩ < pk.q ∧
    0 < sig.r ⟨n, by omega⟩ ∧ sig.r ⟨n, by omega⟩ < pk.q

/-- First `n` components `(r₁, ..., r_{n-1}, r_n)` generated from nonces `k : Fin n → ℕ` in
Section 3.6 (`main.tex:436-437`): `rᵢ = α^{kᵢ} mod p` for `1 ≤ i ≤ n - 1` and
`r_n = (α^{k_n} mod p) mod q`. -/
@[expose] def genSignPrefix (pk : PublicKey) (n : ℕ) (k : Fin n → ℕ) (j : Fin n) : ℕ :=
  if j.val < n - 1 then
    pk.alpha ^ (k j) % pk.p
  else
    (pk.alpha ^ (k j) % pk.p) % pk.q

/-- Final component `r_{n+1}` in Section 3.6, eq. (7) (`main.tex:450-451`; duplicate eq. (6) label
in source): `r_{n+1} = (h(m) + x * r₁ + ∑_{i=1}^{n-1} kᵢ * r_{i+1}) / k_n mod q`. -/
@[expose] def genSignLast (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ)
    (k : Fin n → ℕ) : ℕ :=
  let rPref := genSignPrefix kp.toPublicKey n k
  let num := hm + kp.x * rPref ⟨0, by omega⟩ +
    ∑ i : Fin (n - 1), k ⟨i.val, by omega⟩ * rPref ⟨i.val + 1, by omega⟩
  modDiv kp.q num (k ⟨n - 1, by omega⟩)

/-- Alice's `(n + 1)`-tuple signature `(r₁, ..., r_n, r_{n+1})` from nonces `k : Fin n → ℕ`
(Section 3.6, Theorem 2 proof, `main.tex:433-453`). -/
@[expose] def signGenTuple (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ)
    (k : Fin n → ℕ) : GenSignature n where
  r j :=
    if hj : j.val < n then
      genSignPrefix kp.toPublicKey n k ⟨j.val, hj⟩
    else
      genSignLast kp hn hm k

/-- Verifier check value for eq. (5) of Section 3.6 (`main.tex:417-422`):
`((α^{h(m)/r_{n+1}} * y^{r₁/r_{n+1}} * ∏_{i=1}^{n-1} rᵢ^{r_{i+1}/r_{n+1}}) mod p) mod q`. -/
@[expose] def genVerifyValue (pk : PublicKey) {n : ℕ} (hm : ℕ)
    (sig : GenSignature n) : ℕ :=
  let rLast := sig.r ⟨n, by omega⟩
  let u0 := modDiv pk.q hm rLast
  let u1 := modDiv pk.q (sig.r ⟨0, by omega⟩) rLast
  let prodPart := ∏ i : Fin (n - 1),
    (sig.r ⟨i.val, by omega⟩) ^ (modDiv pk.q (sig.r ⟨i.val + 1, by omega⟩) rLast)
  ((pk.alpha ^ u0 * pk.y ^ u1 * prodPart) % pk.p) % pk.q

/-- Acceptance predicate for the generalized `(n + 1)`-tuple protocol of Section 3.6
(eqs. (5)–(6), `main.tex:417-427`, `454-457`). -/
@[expose] def GenVerifies (pk : PublicKey) {n : ℕ} (hm : ℕ)
    (sig : GenSignature n) : Prop :=
  sig.InRange pk ∧ genVerifyValue pk hm sig = sig.r ⟨n - 1, by omega⟩

/-- Evaluation of `genSignPrefix` on indices `j < n - 1`. -/
theorem genSignPrefix_lt (pk : PublicKey) {n : ℕ} (k : Fin n → ℕ) (j : Fin n)
    (hj : j.val < n - 1) :
    genSignPrefix pk n k j = pk.alpha ^ (k j) % pk.p := by
  dsimp only [genSignPrefix]
  rw [ite_eq_left hj]

/-- Evaluation of `genSignPrefix` on the final index `j = n - 1`. -/
theorem genSignPrefix_last (pk : PublicKey) {n : ℕ} (k : Fin n → ℕ) (j : Fin n)
    (hj : ¬ j.val < n - 1) :
    genSignPrefix pk n k j = (pk.alpha ^ (k j) % pk.p) % pk.q := by
  dsimp only [genSignPrefix]
  rw [ite_eq_right hj]

/-- Explicit formula for `genSignLast`. -/
theorem genSignLast_eq (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) (k : Fin n → ℕ) :
    genSignLast kp hn hm k =
      modDiv kp.q
        (hm + kp.x * genSignPrefix kp.toPublicKey n k ⟨0, by omega⟩ +
          ∑ i : Fin (n - 1),
            k ⟨i.val, by omega⟩ * genSignPrefix kp.toPublicKey n k ⟨i.val + 1, by omega⟩)
        (k ⟨n - 1, by omega⟩) := rfl

/-- For `i : Fin (n - 1)`, the `i`-th entry of `signGenTuple kp hn hm k` is
`kp.alpha ^ (k ⟨i.val, _⟩) % kp.p`. -/
theorem signGenTuple_r_lt (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) (k : Fin n → ℕ)
    (i : Fin (n - 1)) :
    (signGenTuple kp hn hm k).r ⟨i.val, by omega⟩ =
      kp.alpha ^ (k ⟨i.val, by omega⟩) % kp.p := by
  dsimp only [signGenTuple]
  rw [dite_eq_left (by omega), genSignPrefix_lt _ _ _ i.isLt]

/-- The penultimate entry `r_n` of `signGenTuple kp hn hm k` is
`(kp.alpha ^ (k ⟨n - 1, _⟩) % kp.p) % kp.q`. -/
theorem signGenTuple_r_penult (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) (k : Fin n → ℕ) :
    (signGenTuple kp hn hm k).r ⟨n - 1, by omega⟩ =
      (kp.alpha ^ (k ⟨n - 1, by omega⟩) % kp.p) % kp.q := by
  dsimp only [signGenTuple]
  rw [dite_eq_left (by omega), genSignPrefix_last _ _ _ (lt_irrefl (n - 1))]

/-- The final entry `r_{n+1}` of `signGenTuple kp hn hm k` is `genSignLast kp hn hm k`. -/
theorem signGenTuple_r_last (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) (k : Fin n → ℕ) :
    (signGenTuple kp hn hm k).r ⟨n, by omega⟩ = genSignLast kp hn hm k := by
  dsimp only [signGenTuple]
  rw [dite_eq_right (lt_irrefl n)]

/-- For any `j : Fin n`, the `j`-th entry of `signGenTuple kp hn hm k` equals
`genSignPrefix kp.toPublicKey n k j`. -/
theorem signGenTuple_r_prefix (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) (k : Fin n → ℕ)
    (j : Fin n) :
    (signGenTuple kp hn hm k).r ⟨j.val, by omega⟩ = genSignPrefix kp.toPublicKey n k j := by
  dsimp only [signGenTuple]
  rw [dite_eq_left j.isLt]

/-- Explicit formula for `genVerifyValue`. -/
theorem genVerifyValue_eq (pk : PublicKey) {n : ℕ} (hm : ℕ)
    (sig : GenSignature n) :
    genVerifyValue pk hm sig =
      ((pk.alpha ^ modDiv pk.q hm (sig.r ⟨n, by omega⟩) *
        pk.y ^ modDiv pk.q (sig.r ⟨0, by omega⟩) (sig.r ⟨n, by omega⟩) *
        ∏ i : Fin (n - 1),
          (sig.r ⟨i.val, by omega⟩) ^
            modDiv pk.q (sig.r ⟨i.val + 1, by omega⟩) (sig.r ⟨n, by omega⟩)) % pk.p) % pk.q := rfl

end Papers.arxiv_2101_09494
