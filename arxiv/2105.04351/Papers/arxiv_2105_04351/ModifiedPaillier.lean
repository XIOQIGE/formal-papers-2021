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

public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cryptanalysis of the Modified Paillier Cryptosystem

Formalization of Section 2 (`sec:modified`) of Srinivas Vivek, *"Attacks on a Privacy-Preserving
Publish-Subscribe System and a Ride-Hailing Service"* (`arXiv:2105.04351`).

## Main definitions

* `Papers.arxiv_2105_04351.ModifiedPaillierPublicKey`: the public key `PK' = (N, g_p, μ)`.
* `Papers.arxiv_2105_04351.ModifiedPaillierKeyPair`: full key-generation output `(p, q, g_p)`
  satisfying the check `gcd(L(g_p ^ λ mod N^2), N) = 1` with `N = p * q`, `λ = lcm(p - 1, q - 1)`,
  and `μ = L(g_p ^ λ mod N^2)⁻¹ mod N`.
* `Papers.arxiv_2105_04351.ModifiedPaillierKeyPair.encrypt`: encryption
  `E'(m, r, SK') = g_p^(m * λ) * r^(N * λ) mod N^2` (`eq:enc`).
* `Papers.arxiv_2105_04351.decrypt`: decryption `D'(c, PK') = L(c mod N^2) * μ mod N` (`eq:dec`).
* `Papers.arxiv_2105_04351.forgeBase` and `Papers.arxiv_2105_04351.forge`: computable
  public-key forgery computing `g_p ^ λ mod N^2` and `E'(m)` solely from `PK'`.

## Main results

* `Papers.arxiv_2105_04351.lemma_det` (`lem:det`): ciphertexts are deterministic (independent
  of the randomness `r`).
* `Papers.arxiv_2105_04351.lemma_gpl_val` and `Papers.arxiv_2105_04351.lemma_gpl` (`lem:gpl`):
  `g_p ^ λ mod N^2 = N * (μ⁻¹ mod N) + 1`.
* `Papers.arxiv_2105_04351.cor_encm` and `Papers.arxiv_2105_04351.cor_encm_zmod` (`cor:encm`):
  `E'(m) = (N * (μ⁻¹ mod N) + 1) ^ m mod N^2`, enabling universal public-key ciphertext forgery.
* `Papers.arxiv_2105_04351.decrypt_encrypt`, `encrypt_add`, `encrypt_mul_nat`,
  `encrypt_mul_int`: decryption correctness and additive homomorphic laws.
-/

public section

namespace Papers.arxiv_2105_04351

open Cslib.Crypto.Paillier

/-! ### Carmichael Function and Square-Modulus Lemmas -/

/-- For any prime `p` (including `p = 2`), the Carmichael function of `p ^ 2` is `p * (p - 1)`. -/
theorem carmichael_prime_sq {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.carmichael (p ^ 2) = p * (p - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [ArithmeticFunction.carmichael_two_pow_of_le_two (le_refl 2)]
    rfl
  · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 hp hp2,
      Nat.totient_prime_pow hp (by omega : 0 < 2)]
    simp

/-- For distinct primes `p` and `q`, `λ((p * q)^2)` divides `(p * q) * lcm(p - 1, q - 1)`. -/
theorem carmichael_sq_dvd_mul_lcm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ArithmeticFunction.carmichael ((p * q) ^ 2) ∣ (p * q) * Nat.lcm (p - 1) (q - 1) := by
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) := ((Nat.coprime_primes hp hq).mpr hne).pow 2 2
  rw [mul_pow, ArithmeticFunction.carmichael_mul hcop, carmichael_prime_sq hp,
    carmichael_prime_sq hq]
  exact Nat.lcm_dvd
    (mul_dvd_mul (dvd_mul_right p q) (Nat.dvd_lcm_left (p - 1) (q - 1)))
    (mul_dvd_mul (dvd_mul_left q p) (Nat.dvd_lcm_right (p - 1) (q - 1)))

/-- For distinct primes `p, q` and `N = p * q`, `λ = lcm(p - 1, q - 1)`, every unit modulo `N^2`
satisfies `u ^ (N * λ) = 1`. -/
theorem unit_pow_mul_lcm_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (u : (ZMod ((p * q) ^ 2))ˣ) :
    u ^ ((p * q) * Nat.lcm (p - 1) (q - 1)) = 1 := by
  obtain ⟨k, hk⟩ := carmichael_sq_dvd_mul_lcm hp hq hne
  rw [hk, pow_mul, ArithmeticFunction.pow_carmichael, one_pow]

/-- The natural-number Paillier `L`-function `L(x) = (x - 1) / N` evaluated on the least
nonnegative representative of `x ∈ ZMod (N ^ 2)` (`eq:l`). -/
def paillierL (N : ℕ) (x : ZMod (N ^ 2)) : ℕ := (x.val - 1) / N

/-- Explicit quotient formula `L(x) = (x.val - 1) / N` (`eq:l`). -/
theorem paillierL_eq (N : ℕ) (x : ZMod (N ^ 2)) : paillierL N x = (x.val - 1) / N := by
  unfold paillierL
  rfl

/-- `paillierL N x` is strictly smaller than `N` whenever `0 < N`. -/
theorem paillierL_lt {N : ℕ} (hN : 0 < N) (x : ZMod (N ^ 2)) : paillierL N x < N := by
  have : NeZero (N ^ 2) := ⟨pow_ne_zero 2 hN.ne'⟩
  have hx : x.val < N * N := by
    rw [← sq]
    exact ZMod.val_lt x
  exact Nat.div_lt_of_lt_mul (lt_of_le_of_lt (Nat.sub_le _ _) hx)

/-- `paillierL` agrees with `Cslib.Crypto.Paillier.logOneAdd` modulo `N`. -/
theorem natCast_paillierL (N : ℕ) (x : ZMod (N ^ 2)) :
    (paillierL N x : ZMod N) = logOneAdd N x := by
  unfold paillierL logOneAdd
  rfl

/-- The canonical representative `(logOneAdd N x).val` equals `paillierL N x` for `0 < N`. -/
theorem val_logOneAdd {N : ℕ} (hN : 0 < N) (x : ZMod (N ^ 2)) :
    (logOneAdd N x).val = paillierL N x := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [← natCast_paillierL, ZMod.val_natCast_of_lt (paillierL_lt hN x)]

/-- If `x ∈ ZMod (N ^ 2)` reduces to `1` modulo `N` (with `1 < N`), then its least representative
equals `N * paillierL N x + 1`. -/
theorem val_eq_mul_paillierL_add_one {N : ℕ} (hN : 1 < N) {x : ZMod (N ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self N two_ne_zero) (ZMod N) x = 1) :
    x.val = N * paillierL N x + 1 := by
  have : NeZero N := ⟨by omega⟩
  have hcast : (x.val : ZMod N) = (1 : ℕ) := by
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, Nat.cast_one] using hx
  have hmod : x.val % N = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' x.val 1 N).mp hcast
    rwa [Nat.mod_eq_of_lt hN] at h
  have h1 : 1 ≤ x.val := by
    by_contra hlt
    have hz : x.val = 0 := by omega
    rw [hz, Nat.zero_mod] at hmod
    exact Nat.zero_ne_one hmod
  have hsub : (x.val - 1) % N = 0 := by
    have hdiv := Nat.div_add_mod x.val N
    rw [hmod] at hdiv
    have hEq : x.val - 1 = N * (x.val / N) := by omega
    rw [hEq, Nat.mul_mod_right]
  have hmul : N * ((x.val - 1) / N) = x.val - 1 := by
    have h := Nat.div_add_mod (x.val - 1) N
    omega
  unfold paillierL
  omega

/-- If `x ∈ ZMod (N ^ 2)` reduces to `1` modulo `N` (with `1 < N`), then
`x = 1 + (paillierL N x) * N` in `ZMod (N ^ 2)`. -/
theorem eq_one_add_paillierL_mul {N : ℕ} (hN : 1 < N) {x : ZMod (N ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self N two_ne_zero) (ZMod N) x = 1) :
    x = 1 + (paillierL N x : ZMod (N ^ 2)) * N := by
  have : NeZero (N ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  calc
    x = (x.val : ZMod (N ^ 2)) := (ZMod.natCast_zmod_val x).symm
    _ = ((N * paillierL N x + 1 : ℕ) : ZMod (N ^ 2)) := by
      rw [val_eq_mul_paillierL_add_one hN hx]
    _ = 1 + (paillierL N x : ZMod (N ^ 2)) * N := by
      push_cast
      ring

/-- Any unit `u ∈ (ZMod (N ^ 2))ˣ` whose reduction modulo `N` is `1` equals
`oneAddUnit N ^ paillierL N u`. -/
theorem unit_eq_oneAddUnit_pow_paillierL {N : ℕ} (hN : 1 < N) (u : (ZMod (N ^ 2))ˣ)
    (hu : ZMod.castHom (dvd_pow_self N two_ne_zero) (ZMod N) (u : ZMod (N ^ 2)) = 1) :
    have : NeZero N := ⟨by omega⟩
    u = oneAddUnit N ^ paillierL N (u : ZMod (N ^ 2)) := by
  have : NeZero N := ⟨by omega⟩
  ext
  rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow]
  exact eq_one_add_paillierL_mul hN hu

/-! ### Modified Paillier Public Key, Key Pair, Encryption, and Decryption -/

/-- The public key `PK' = (N, g_p, μ)` of the modified Paillier cryptosystem (Section 2.1). -/
@[ext]
structure ModifiedPaillierPublicKey where
  /-- The RSA modulus `N = p * q` (strictly greater than `1`). -/
  N : ℕ
  /-- Positivity bound `1 < N`. -/
  one_lt_N : 1 < N
  /-- The base `g_p ∈ (ZMod (N ^ 2))ˣ`. -/
  gP : (ZMod (N ^ 2))ˣ
  /-- The public decryption parameter `μ ∈ ZMod N`. -/
  mu : ZMod N

/-- A valid key-generation output of the modified Paillier cryptosystem (Section 2.1): distinct
primes `p ≠ q`, modulus `N = p * q`, Carmichael exponent `λ = lcm(p - 1, q - 1)`, and base
`g_p ∈ (ZMod (N ^ 2))ˣ` satisfying `gcd(L(g_p ^ λ mod N^2), N) = 1`. -/
@[ext]
structure ModifiedPaillierKeyPair where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness `p ≠ q`. -/
  hne : p ≠ q
  /-- Base `g_p ∈ (ZMod ((p * q) ^ 2))ˣ`. -/
  gP : (ZMod ((p * q) ^ 2))ˣ
  /-- Key-generation check `gcd(L(g_p ^ λ mod N^2), N) = 1`. -/
  hcop : Nat.Coprime
    (paillierL (p * q) ((gP ^ Nat.lcm (p - 1) (q - 1) : (ZMod ((p * q) ^ 2))ˣ) :
      ZMod ((p * q) ^ 2))) (p * q)

namespace ModifiedPaillierKeyPair

/-- The RSA modulus `N = p * q`. -/
abbrev N (kp : ModifiedPaillierKeyPair) : ℕ := kp.p * kp.q

/-- The secret Carmichael exponent `λ = lcm(p - 1, q - 1)`. -/
abbrev lambda (kp : ModifiedPaillierKeyPair) : ℕ := Nat.lcm (kp.p - 1) (kp.q - 1)

/-- The secret encryption key `SK' = λ`. -/
abbrev sk (kp : ModifiedPaillierKeyPair) : ℕ := kp.lambda

/-- `N = p * q ≥ 6 > 1` for distinct primes `p ≠ q`. -/
theorem six_le_N (kp : ModifiedPaillierKeyPair) : 6 ≤ kp.N := by
  have hp2 := kp.hp.two_le
  have hq2 := kp.hq.two_le
  rcases lt_or_gt_of_ne kp.hne with hlt | hgt <;>
    (change 6 ≤ kp.p * kp.q; nlinarith)

/-- `1 < N`. -/
theorem one_lt_N (kp : ModifiedPaillierKeyPair) : 1 < kp.N :=
  lt_of_lt_of_le (by omega) kp.six_le_N

/-- `0 < N`. -/
theorem N_pos (kp : ModifiedPaillierKeyPair) : 0 < kp.N :=
  lt_trans zero_lt_one kp.one_lt_N

/-- `NeZero kp.N`. -/
theorem neZero_N (kp : ModifiedPaillierKeyPair) : NeZero kp.N := ⟨kp.N_pos.ne'⟩

/-- `λ = lcm(p - 1, q - 1)` equals the Carmichael function `ArithmeticFunction.carmichael N`. -/
theorem lambda_eq_carmichael (kp : ModifiedPaillierKeyPair) :
    kp.lambda = ArithmeticFunction.carmichael kp.N := by
  have hcop : Nat.Coprime kp.p kp.q := (Nat.coprime_primes kp.hp kp.hq).mpr kp.hne
  rw [ArithmeticFunction.carmichael_mul hcop,
    ArithmeticFunction.carmichael_of_prime kp.hp,
    ArithmeticFunction.carmichael_of_prime kp.hq]

/-- `0 < λ`. -/
theorem lambda_pos (kp : ModifiedPaillierKeyPair) : 0 < kp.lambda := by
  have hp1 : 0 < kp.p - 1 := Nat.sub_pos_of_lt kp.hp.one_lt
  have hq1 : 0 < kp.q - 1 := Nat.sub_pos_of_lt kp.hq.one_lt
  exact Nat.lcm_pos hp1 hq1

/-- Every unit modulo `N^2` reduces to `1` modulo `N` upon raising to `λ`. -/
theorem castHom_unit_pow_lambda (kp : ModifiedPaillierKeyPair) (u : (ZMod (kp.N ^ 2))ˣ) :
    ZMod.castHom (dvd_pow_self kp.N two_ne_zero) (ZMod kp.N)
      ((u ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) = 1 := by
  have hmap : ZMod.castHom (dvd_pow_self kp.N two_ne_zero) (ZMod kp.N)
      ((u ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) =
      ((ZMod.unitsMap (dvd_pow_self kp.N two_ne_zero) u ^ kp.lambda : (ZMod kp.N)ˣ) :
        ZMod kp.N) := by
    simp [Units.val_pow_eq_pow_val, ZMod.unitsMap_val]
  rw [hmap, kp.lambda_eq_carmichael, ArithmeticFunction.pow_carmichael, Units.val_one]

/-- The public parameter `μ = L(g_p ^ λ mod N^2)⁻¹ mod N` (`eq:mu`). -/
def mu (kp : ModifiedPaillierKeyPair) : ZMod kp.N :=
  (logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)))⁻¹

/-- `L(g_p ^ λ mod N^2)` is a unit in `ZMod N`. -/
theorem isUnit_logOneAdd_gP_pow_lambda (kp : ModifiedPaillierKeyPair) :
    IsUnit (logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2))) := by
  have : NeZero kp.N := kp.neZero_N
  rw [← natCast_paillierL]
  exact (ZMod.isUnit_iff_coprime _ _).mpr kp.hcop

/-- `L(g_p ^ λ mod N^2) * μ = 1` in `ZMod N`. -/
theorem logOneAdd_gP_pow_lambda_mul_mu (kp : ModifiedPaillierKeyPair) :
    logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) * kp.mu = 1 :=
  ZMod.mul_inv_of_unit _ kp.isUnit_logOneAdd_gP_pow_lambda

/-- `μ * L(g_p ^ λ mod N^2) = 1` in `ZMod N`. -/
theorem mu_mul_logOneAdd_gP_pow_lambda (kp : ModifiedPaillierKeyPair) :
    kp.mu * logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) = 1 := by
  rw [mul_comm]
  exact kp.logOneAdd_gP_pow_lambda_mul_mu

/-- `μ` is a unit in `ZMod N`. -/
theorem isUnit_mu (kp : ModifiedPaillierKeyPair) : IsUnit kp.mu :=
  isUnit_iff_exists_inv.mpr ⟨_, kp.mu_mul_logOneAdd_gP_pow_lambda⟩

/-- `μ⁻¹ = L(g_p ^ λ mod N^2)` in `ZMod N`. -/
theorem mu_inv_eq_logOneAdd (kp : ModifiedPaillierKeyPair) :
    kp.mu⁻¹ = logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) := by
  have hmul : kp.mu * kp.mu⁻¹ = 1 := ZMod.mul_inv_of_unit _ kp.isUnit_mu
  calc
    kp.mu⁻¹ = (logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) *
        kp.mu) * kp.mu⁻¹ := by
      rw [kp.logOneAdd_gP_pow_lambda_mul_mu, one_mul]
    _ = logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) *
        (kp.mu * kp.mu⁻¹) := by
      rw [mul_assoc]
    _ = logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) := by
      rw [hmul, mul_one]

/-- The least nonnegative representative of `μ⁻¹ mod N` equals `L(g_p ^ λ mod N^2)`. -/
theorem val_mu_inv_eq_paillierL (kp : ModifiedPaillierKeyPair) :
    kp.mu⁻¹.val =
      paillierL kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) := by
  rw [kp.mu_inv_eq_logOneAdd, val_logOneAdd kp.N_pos]

/-- `1 ≤ L(g_p ^ λ mod N^2) < N` (used in the proof of Lemma 2, `lem:gpl`). -/
theorem paillierL_gP_pow_lambda_bounds (kp : ModifiedPaillierKeyPair) :
    1 ≤ paillierL kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) ∧
      paillierL kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) < kp.N := by
  refine ⟨?_, paillierL_lt kp.N_pos _⟩
  by_contra hlt
  have hz : paillierL kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) = 0 := by
    omega
  have hcop : kp.N = 1 := by
    simpa only [hz, Nat.coprime_zero_left] using kp.hcop
  have := kp.one_lt_N
  omega

/-- The key-generation condition `gcd(L(g_p ^ λ mod N^2), N) = 1` ensures that the order of
`g_p` in `(ZMod (N ^ 2))ˣ` is a multiple of `N` (Section 2.1). -/
theorem N_dvd_orderOf_gP (kp : ModifiedPaillierKeyPair) : kp.N ∣ orderOf kp.gP := by
  have : NeZero kp.N := kp.neZero_N
  have hpow : kp.gP ^ kp.lambda =
      oneAddUnit kp.N ^
        paillierL kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) :=
    unit_eq_oneAddUnit_pow_paillierL kp.one_lt_N (kp.gP ^ kp.lambda)
      (kp.castHom_unit_pow_lambda kp.gP)
  have hord1 : orderOf (oneAddUnit kp.N) = kp.N := by
    rw [← orderOf_units, coe_oneAddUnit]
    exact ZMod.orderOf_one_add_natCast kp.N_pos
  have hordL : orderOf (kp.gP ^ kp.lambda) = kp.N := by
    rw [hpow, orderOf_pow, hord1, kp.hcop.symm.gcd_eq_one, Nat.div_one]
  rw [← hordL]
  exact orderOf_pow_dvd kp.lambda

/-- The public key `PK' = (N, g_p, μ)` derived from a key pair. -/
abbrev pk (kp : ModifiedPaillierKeyPair) : ModifiedPaillierPublicKey :=
  ⟨kp.N, kp.one_lt_N, kp.gP, kp.mu⟩

/-- Modified Paillier encryption `E'(m, r, SK') = g_p^(m * λ) * r^(N * λ) mod N^2` (`eq:enc`). -/
def encrypt (kp : ModifiedPaillierKeyPair) (m : ZMod kp.N) (r : (ZMod kp.N)ˣ) :
    (ZMod (kp.N ^ 2))ˣ :=
  kp.gP ^ (m.val * kp.lambda) * (liftUnit kp.N r) ^ (kp.N * kp.lambda)

end ModifiedPaillierKeyPair

/-- Modified Paillier decryption `D'(c, PK') = L(c mod N^2) * μ mod N` (`eq:dec`). -/
def decrypt (pk : ModifiedPaillierPublicKey) (c : ZMod (pk.N ^ 2)) : ZMod pk.N :=
  logOneAdd pk.N c * pk.mu

/-- Public-key computation of the base `g_p ^ λ mod N^2` as a unit in `(ZMod (N ^ 2))ˣ`
(Lemma 2, `lem:gpl`): `(1 + N) ^ (μ⁻¹ mod N) = N * (μ⁻¹ mod N) + 1`. -/
def forgeBase (pk : ModifiedPaillierPublicKey) : (ZMod (pk.N ^ 2))ˣ :=
  have : NeZero pk.N := ⟨by have := pk.one_lt_N; omega⟩
  oneAddUnit pk.N ^ pk.mu⁻¹.val

/-- Public-key forgery of the modified Paillier ciphertext `E'(m)` from `PK'` alone
(Corollary 1, `cor:encm`): `(N * (μ⁻¹ mod N) + 1) ^ m mod N^2`. -/
def forge (pk : ModifiedPaillierPublicKey) (m : ZMod pk.N) : (ZMod (pk.N ^ 2))ˣ :=
  forgeBase pk ^ m.val

/-- Unit-group formula for `forgeBase pk` in terms of `Cslib.Crypto.Paillier.oneAddUnit`. -/
theorem forgeBase_eq_oneAddUnit_pow (pk : ModifiedPaillierPublicKey) :
    have : NeZero pk.N := ⟨by have := pk.one_lt_N; omega⟩
    forgeBase pk = oneAddUnit pk.N ^ pk.mu⁻¹.val := by
  unfold forgeBase
  rfl

/-- `forge pk m` is the `m.val`-th power of `forgeBase pk`. -/
theorem forge_eq_forgeBase_pow (pk : ModifiedPaillierPublicKey) (m : ZMod pk.N) :
    forge pk m = forgeBase pk ^ m.val := by
  unfold forge
  rfl

/-- `forgeBase pk` evaluates to `N * (μ⁻¹ mod N) + 1` in `ZMod (N ^ 2)`. -/
theorem coe_forgeBase (pk : ModifiedPaillierPublicKey) :
    ((forgeBase pk : (ZMod (pk.N ^ 2))ˣ) : ZMod (pk.N ^ 2)) =
      (pk.N : ZMod (pk.N ^ 2)) * (pk.mu⁻¹.val : ZMod (pk.N ^ 2)) + 1 := by
  have : NeZero pk.N := ⟨by have := pk.one_lt_N; omega⟩
  unfold forgeBase
  rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow]
  ring

/-- `forgeBase pk` has `N`-th power equal to `1`. -/
theorem forgeBase_pow_N (pk : ModifiedPaillierPublicKey) :
    forgeBase pk ^ pk.N = 1 := by
  have : NeZero pk.N := ⟨by have := pk.one_lt_N; omega⟩
  unfold forgeBase
  rw [← pow_mul, mul_comm pk.mu⁻¹.val pk.N, pow_mul]
  have h1 : oneAddUnit pk.N ^ pk.N = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow_self, Units.val_one]
  rw [h1, one_pow]

/-- `forge pk m` evaluates to `(N * (μ⁻¹ mod N) + 1) ^ m` in `ZMod (N ^ 2)`. -/
theorem coe_forge (pk : ModifiedPaillierPublicKey) (m : ZMod pk.N) :
    ((forge pk m : (ZMod (pk.N ^ 2))ˣ) : ZMod (pk.N ^ 2)) =
      ((pk.N : ZMod (pk.N ^ 2)) * (pk.mu⁻¹.val : ZMod (pk.N ^ 2)) + 1) ^ m.val := by
  unfold forge
  rw [Units.val_pow_eq_pow_val, coe_forgeBase]

/-- `forge pk` is additively homomorphic in `m : ZMod pk.N`. -/
theorem forge_add (pk : ModifiedPaillierPublicKey) (m₁ m₂ : ZMod pk.N) :
    forge pk (m₁ + m₂) = forge pk m₁ * forge pk m₂ := by
  have : NeZero pk.N := ⟨by have := pk.one_lt_N; omega⟩
  unfold forge
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (forgeBase_pow_N pk)]

/-- `forge pk 0 = 1`. -/
@[simp]
theorem forge_zero (pk : ModifiedPaillierPublicKey) : forge pk 0 = 1 := by
  unfold forge
  simp

/-- `forge pk (m₁ * (k : ZMod pk.N)) = forge pk m₁ ^ k` for `k : ℕ`. -/
theorem forge_mul_nat (pk : ModifiedPaillierPublicKey) (m : ZMod pk.N) (k : ℕ) :
    forge pk (m * k) = forge pk m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, forge_add, ih, pow_succ (forge pk m) k]

/-- `forge pk (-m) = (forge pk m)⁻¹`. -/
theorem forge_neg (pk : ModifiedPaillierPublicKey) (m : ZMod pk.N) :
    forge pk (-m) = (forge pk m)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← forge_add, neg_add_cancel, forge_zero]

/-- `forge pk (m * (k : ZMod pk.N)) = forge pk m ^ k` for `k : ℤ`. -/
theorem forge_mul_int (pk : ModifiedPaillierPublicKey) (m : ZMod pk.N) (k : ℤ) :
    forge pk (m * k) = forge pk m ^ k := by
  cases k with
  | ofNat n =>
    simp [forge_mul_nat]
  | negSucc n =>
    rw [Int.cast_negSucc, mul_neg, forge_neg, zpow_negSucc, ← forge_mul_nat]

/-! ### Section 2.2: Cryptanalysis Results (`lem:det`, `lem:gpl`, `cor:encm`) -/

/-- The blinding factor `r ^ (N * λ)` in `E'(m, r, SK')` is always `1` modulo `N^2`
(proof of Lemma 1, `lem:det`). -/
theorem rand_pow_mul_lambda_eq_one (kp : ModifiedPaillierKeyPair) (r : (ZMod kp.N)ˣ) :
    (liftUnit kp.N r) ^ (kp.N * kp.lambda) = 1 :=
  unit_pow_mul_lcm_eq_one kp.hp kp.hq kp.hne (liftUnit kp.N r)

/-- Every ciphertext equals `(g_p ^ λ) ^ m` independently of `r` (proof of Lemma 1, `lem:det`). -/
theorem encrypt_eq_gP_pow_lambda_pow (kp : ModifiedPaillierKeyPair)
    (m : ZMod kp.N) (r : (ZMod kp.N)ˣ) :
    kp.encrypt m r = (kp.gP ^ kp.lambda) ^ m.val := by
  unfold ModifiedPaillierKeyPair.encrypt
  rw [rand_pow_mul_lambda_eq_one, mul_one, ← pow_mul, mul_comm m.val kp.lambda]

/-- **Lemma 1 (`lem:det`)**: The ciphertexts of the modified Paillier cryptosystem (`eq:enc`)
are deterministic — they are independent of the randomness `r ∈ (ZMod N)ˣ`. -/
theorem lemma_det (kp : ModifiedPaillierKeyPair) (m : ZMod kp.N) (r₁ r₂ : (ZMod kp.N)ˣ) :
    kp.encrypt m r₁ = kp.encrypt m r₂ := by
  rw [encrypt_eq_gP_pow_lambda_pow, encrypt_eq_gP_pow_lambda_pow]

/-- `g_p ^ λ` equals the public-key-computable unit `forgeBase kp.pk` in `(ZMod (N ^ 2))ˣ`. -/
theorem gP_pow_lambda_eq_forgeBase (kp : ModifiedPaillierKeyPair) :
    kp.gP ^ kp.lambda = forgeBase kp.pk := by
  have : NeZero kp.N := kp.neZero_N
  have h1 := unit_eq_oneAddUnit_pow_paillierL kp.one_lt_N (kp.gP ^ kp.lambda)
    (kp.castHom_unit_pow_lambda kp.gP)
  rw [← kp.val_mu_inv_eq_paillierL] at h1
  exact h1

/-- **Lemma 2 (`lem:gpl`, exact integer form)**:
`g_p ^ λ mod N^2 = N * (μ⁻¹ mod N) + 1`, as an exact equality of least nonnegative
representatives in `ℕ`. -/
theorem lemma_gpl_val (kp : ModifiedPaillierKeyPair) :
    ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)).val =
      kp.N * kp.mu⁻¹.val + 1 := by
  rw [val_eq_mul_paillierL_add_one kp.one_lt_N (kp.castHom_unit_pow_lambda kp.gP),
    kp.val_mu_inv_eq_paillierL]

/-- **Lemma 2 (`lem:gpl`, modular form)**:
`g_p ^ λ = N * (μ⁻¹ mod N) + 1` in `ZMod (N ^ 2)`. -/
theorem lemma_gpl (kp : ModifiedPaillierKeyPair) :
    ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) =
      (kp.N : ZMod (kp.N ^ 2)) * (kp.mu⁻¹.val : ZMod (kp.N ^ 2)) + 1 := by
  rw [gP_pow_lambda_eq_forgeBase, coe_forgeBase]

/-- **Corollary 1 (`cor:encm`, unit-group form)**: Every modified Paillier ciphertext `E'(m, r)`
equals the public-key forgery `forge kp.pk m` computed solely from `PK' = (N, g_p, μ)`. -/
theorem cor_encm (kp : ModifiedPaillierKeyPair) (m : ZMod kp.N) (r : (ZMod kp.N)ˣ) :
    kp.encrypt m r = forge kp.pk m := by
  rw [encrypt_eq_gP_pow_lambda_pow, gP_pow_lambda_eq_forgeBase]
  rfl

/-- **Corollary 1 (`cor:encm`, modular form)**:
`E'(m) = (N * (μ⁻¹ mod N) + 1) ^ m` in `ZMod (N ^ 2)`. -/
theorem cor_encm_zmod (kp : ModifiedPaillierKeyPair) (m : ZMod kp.N) (r : (ZMod kp.N)ˣ) :
    ((kp.encrypt m r : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) =
      ((kp.N : ZMod (kp.N ^ 2)) * (kp.mu⁻¹.val : ZMod (kp.N ^ 2)) + 1) ^ m.val := by
  rw [cor_encm, coe_forge]

/-- Integer-exponent form of encryption (valid for negative exponents such as `E'(-1)` and
`E'(-r_i)`): `g_p ^ (m * λ) * r ^ (N * λ) = E'(m mod N, r)`. -/
theorem encrypt_intCast (kp : ModifiedPaillierKeyPair) (m : ℤ) (r : (ZMod kp.N)ˣ) :
    kp.encrypt (m : ZMod kp.N) r =
      kp.gP ^ (m * (kp.lambda : ℤ)) * (liftUnit kp.N r) ^ (kp.N * kp.lambda) := by
  rw [cor_encm, rand_pow_mul_lambda_eq_one, mul_one, mul_comm m (kp.lambda : ℤ), zpow_mul,
    zpow_natCast, gP_pow_lambda_eq_forgeBase]
  have h1 : forge kp.pk (1 : ZMod kp.N) = forgeBase kp.pk := by
    have : NeZero kp.N := kp.neZero_N
    have : Fact (1 < kp.N) := ⟨kp.one_lt_N⟩
    unfold forge
    change forgeBase kp.pk ^ (1 : ZMod kp.N).val = forgeBase kp.pk
    rw [ZMod.val_one, pow_one]
  calc
    forge kp.pk (m : ZMod kp.N) = forge kp.pk ((1 : ZMod kp.N) * (m : ZMod kp.N)) := by
      rw [one_mul]
    _ = forge kp.pk (1 : ZMod kp.N) ^ m := forge_mul_int kp.pk 1 m
    _ = forgeBase kp.pk ^ m := by rw [h1]

/-! ### Decryption Correctness and Additive Homomorphism (Section 2.1) -/

/-- Decryption of a forged ciphertext `forge kp.pk m` recovers `m`. -/
theorem decrypt_forge (kp : ModifiedPaillierKeyPair) (m : ZMod kp.N) :
    decrypt kp.pk ((forge kp.pk m : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) = m := by
  have : NeZero kp.N := kp.neZero_N
  have hval : ((forge kp.pk m : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) =
      1 + ((kp.mu⁻¹.val * m.val : ℕ) : ZMod (kp.N ^ 2)) * kp.N := by
    unfold forge forgeBase
    rw [← pow_mul, Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow]
  unfold decrypt
  rw [hval, logOneAdd_one_add_natCast_mul kp.one_lt_N]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, kp.mu_inv_eq_logOneAdd]
  calc
    logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) * m * kp.mu
        = m * (logOneAdd kp.N ((kp.gP ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) *
            kp.mu) := by ring
    _ = m * 1 := by rw [kp.logOneAdd_gP_pow_lambda_mul_mu]
    _ = m := mul_one m

/-- **Decryption correctness** (Section 2.1, `eq:dec`): `D'(E'(m, r, SK'), PK') = m`. -/
theorem decrypt_encrypt (kp : ModifiedPaillierKeyPair) (m : ZMod kp.N) (r : (ZMod kp.N)ˣ) :
    decrypt kp.pk ((kp.encrypt m r : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2)) = m := by
  rw [cor_encm, decrypt_forge]

/-- **Additive homomorphism** (Section 2.1):
`E'(m₁ + m₂, r₁ * r₂) = E'(m₁, r₁) * E'(m₂, r₂)`. -/
theorem encrypt_add (kp : ModifiedPaillierKeyPair) (m₁ m₂ : ZMod kp.N) (r₁ r₂ : (ZMod kp.N)ˣ) :
    kp.encrypt (m₁ + m₂) (r₁ * r₂) = kp.encrypt m₁ r₁ * kp.encrypt m₂ r₂ := by
  rw [cor_encm, cor_encm, cor_encm, forge_add]

/-- **Scalar multiplication homomorphism (natural exponent)** (Section 2.1):
`E'(m₁ * m₂, r₁ ^ m₂) = E'(m₁, r₁) ^ m₂`. -/
theorem encrypt_mul_nat (kp : ModifiedPaillierKeyPair) (m₁ : ZMod kp.N) (m₂ : ℕ)
    (r₁ : (ZMod kp.N)ˣ) :
    kp.encrypt (m₁ * m₂) (r₁ ^ m₂) = kp.encrypt m₁ r₁ ^ m₂ := by
  rw [cor_encm, cor_encm, forge_mul_nat]

/-- **Scalar multiplication homomorphism (integer exponent)**:
`E'(m₁ * m₂, r₁ ^ m₂) = E'(m₁, r₁) ^ m₂`. -/
theorem encrypt_mul_int (kp : ModifiedPaillierKeyPair) (m₁ : ZMod kp.N) (m₂ : ℤ)
    (r₁ : (ZMod kp.N)ˣ) :
    kp.encrypt (m₁ * m₂) (r₁ ^ m₂) = kp.encrypt m₁ r₁ ^ m₂ := by
  rw [cor_encm, cor_encm, forge_mul_int]

/-- **Negation homomorphism**: `E'(-m, r⁻¹) = (E'(m, r))⁻¹`. -/
theorem encrypt_neg (kp : ModifiedPaillierKeyPair) (m : ZMod kp.N) (r : (ZMod kp.N)ˣ) :
    kp.encrypt (-m) r⁻¹ = (kp.encrypt m r)⁻¹ := by
  rw [cor_encm, cor_encm, forge_neg]

/-! ### Canonical Key-Pair Constructor -/

/-- Canonical construction of a `ModifiedPaillierKeyPair` using `g_p = 1 + N` whenever
`gcd(lcm(p - 1, q - 1), p * q) = 1` (for instance, for any distinct odd primes of equal bit
length via `Cslib.Crypto.Paillier.coprime_totient`). -/
def ModifiedPaillierKeyPair.mkOneAdd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcop : Nat.Coprime (Nat.lcm (p - 1) (q - 1)) (p * q)) : ModifiedPaillierKeyPair where
  p := p
  q := q
  hp := hp
  hq := hq
  hne := hne
  gP :=
    have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    oneAddUnit (p * q)
  hcop := by
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have h1N : 1 < p * q := by nlinarith
    have hpos : 0 < p * q := lt_trans zero_lt_one h1N
    have : NeZero (p * q) := ⟨hpos.ne'⟩
    have hpow : ((oneAddUnit (p * q) ^ Nat.lcm (p - 1) (q - 1) : (ZMod ((p * q) ^ 2))ˣ) :
        ZMod ((p * q) ^ 2)) =
        1 + ((Nat.lcm (p - 1) (q - 1) : ℕ) : ZMod ((p * q) ^ 2)) * (p * q : ℕ) := by
      rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow]
    have hL : paillierL (p * q)
        ((oneAddUnit (p * q) ^ Nat.lcm (p - 1) (q - 1) : (ZMod ((p * q) ^ 2))ˣ) :
          ZMod ((p * q) ^ 2)) =
        Nat.lcm (p - 1) (q - 1) % (p * q) := by
      rw [← val_logOneAdd hpos, hpow, logOneAdd_one_add_natCast_mul h1N, ZMod.val_natCast]
    rw [hL, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one

end Papers.arxiv_2105_04351
